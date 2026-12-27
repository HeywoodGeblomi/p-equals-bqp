import MatchgateCore
import CutwidthUniform

/-!
# P-Uniform Matchgate / Free-Fermion Simulation (MatchgateUniform)

This module compiles any canonical matchgate / free-fermion quantum circuit family
f : QuantumFamily into an oblivious P-uniform polynomial-size classical Boolean circuit
family fun n => compileMatchgate (f n) using the exact m x m integer Majorana
covariance-matrix simulator from MatchgateCore.
-/

namespace PvsBQP
namespace MatchgateUniform

open PvsBQP
open PvsBQP.MatchgateCore
open PvsBQP.CutwidthCore
open PvsBQP.CutwidthUniform
open PvsBQP.StabRankCore
open PvsBQP.StabRankUniform
open PvsBQP.TableauToffoliCore
open PvsBQP.InterferenceAttack
open PvsBQP.FinalInterferenceAttack
open LHC

/-! ## 1. Matchgate Circuit Families & Oblivious Wire Layout -/

/-- A quantum circuit family is a canonical matchgate family if every circuit in it
    is a valid canonical matchgate circuit (MatchgateCore.IsMatchgateCircuit). -/
def IsMatchgateFamily (f : QuantumFamily) : Prop :=
  ∀ n, IsMatchgateCircuit (f n)

section MatchgateLayout

variable {n : Nat} (c : QuantumCircuit n)

/-- Total number of qubits m = n + c.ancillas. -/
def Mmg : Nat := n + c.ancillas

/-- Number of raw gates L = c.gates.length. -/
def Lmg : Nat := c.gates.length

/-- Signed two's-complement bit-width B = 6 * L + 5. -/
def Bmg : Nat := 6 * Lmg c + 5

/-- Carry-scratch width for one addSubG (Bmg c) call. -/
def Cmg : Nat := 4 * Bmg c + 1

/-- Number of entries in the m x m covariance matrix. -/
def CELLSmg : Nat := Mmg c * Mmg c

/-- Number of bit-wires in one m x m covariance matrix. -/
def TBYTESmg : Nat := CELLSmg c * Bmg c

/-- Per-cell scratch for one Householder pass:
    4 B-bit temporaries (2*x, s01, s23, s0123) + 5 C-bit carry blocks. -/
def PSCRmg : Nat := 4 * Bmg c + 5 * Cmg c

/-- Wire stride per matchgate operation step:
    tab t + midScr t + mid t + outScr t. -/
def STRIDEmg : Nat :=
  TBYTESmg c + CELLSmg c * PSCRmg c + TBYTESmg c + CELLSmg c * PSCRmg c

/-- Base wire of the m x m covariance matrix before step t
    (wires 0 .. Bmg c - 1 are reserved as a permanent all-zero B-bit register). -/
def mgTabBase (t : Nat) : Nat := Bmg c + t * STRIDEmg c

/-- Scratch base for the left pass of step t. -/
def mgMidScr (t : Nat) : Nat := mgTabBase c t + TBYTESmg c

/-- Intermediate matrix base (after left pass of mgHouse4) at step t. -/
def mgMidBase (t : Nat) : Nat := mgMidScr c t + CELLSmg c * PSCRmg c

/-- Scratch base for the right pass of step t. -/
def mgOutScr (t : Nat) : Nat := mgMidBase c t + TBYTESmg c

/-- Classical output wire (holds the sign bit of matchgateDiag). -/
def OUTmg : Nat := mgTabBase c (Lmg c) + TBYTESmg c

/-- Total classical ancilla wires of compileMatchgate c. -/
def Amg : Nat := OUTmg c + 1

/-- Total classical wires of compileMatchgate c. -/
def Wmg : Nat := n + Amg c

/-- Bit offset of entry (a, b) inside an m x m covariance matrix. -/
def mgCellOff (a b : Nat) : Nat := (a * Mmg c + b) * Bmg c

theorem mgTabBase_succ (t : Nat) :
    mgOutScr c t + CELLSmg c * PSCRmg c = mgTabBase c (t + 1) := by
  unfold mgOutScr mgMidBase mgMidScr mgTabBase STRIDEmg
  rw [Nat.succ_mul]; omega

/-- Init-stage gates for cell (a, b). -/
def mgInitCellNG (a b : Nat) : List NG :=
  let dst := mgTabBase c 0 + mgCellOff c a b
  if a = b then
    notG dst ++
    (if a < c.ancillas then []
     else (List.range (Bmg c - 1)).flatMap fun k =>
       copyG (Amg c + (a - c.ancillas)) (dst + (k + 1)))
  else []

/-- Init-stage gates for the entire m x m initial covariance matrix. -/
def mgInitStageNG : List NG :=
  (List.range (Mmg c)).flatMap fun a =>
    (List.range (Mmg c)).flatMap fun b =>
      mgInitCellNG c a b

/-- Left-pass Householder cell (a, b): computes house4Left j M a b from src into dst. -/
def mgHouse4LeftCellNG (j : Nat) (srcBase dstBase scrBase : Nat) (a b : Nat) : List NG :=
  let B := Bmg c
  let C := Cmg c
  let cellSrc := srcBase + mgCellOff c a b
  let cellDst := dstBase + mgCellOff c a b
  let sb := scrBase + (a * Mmg c + b) * PSCRmg c
  let twoX := sb
  let s01 := sb + B
  let s23 := sb + 2 * B
  let s0123 := sb + 3 * B
  let car0 := sb + 4 * B
  let car1 := car0 + C
  let car2 := car1 + C
  let car3 := car2 + C
  let car4 := car3 + C
  if j ≤ a ∧ a ≤ j + 3 then
    addSubG B false cellSrc cellSrc twoX car0 ++
    addSubG B false (srcBase + mgCellOff c j b) (srcBase + mgCellOff c (j + 1) b) s01 car1 ++
    addSubG B false (srcBase + mgCellOff c (j + 2) b) (srcBase + mgCellOff c (j + 3) b) s23 car2 ++
    addSubG B false s01 s23 s0123 car3 ++
    addSubG B true twoX s0123 cellDst car4
  else
    addSubG B false cellSrc cellSrc cellDst car0

/-- Right-pass Householder cell (a, b): computes house4Right j L a b from src into dst. -/
def mgHouse4RightCellNG (j : Nat) (srcBase dstBase scrBase : Nat) (a b : Nat) : List NG :=
  let B := Bmg c
  let C := Cmg c
  let cellSrc := srcBase + mgCellOff c a b
  let cellDst := dstBase + mgCellOff c a b
  let sb := scrBase + (a * Mmg c + b) * PSCRmg c
  let twoX := sb
  let s01 := sb + B
  let s23 := sb + 2 * B
  let s0123 := sb + 3 * B
  let car0 := sb + 4 * B
  let car1 := car0 + C
  let car2 := car1 + C
  let car3 := car2 + C
  let car4 := car3 + C
  if j ≤ b ∧ b ≤ j + 3 then
    addSubG B false cellSrc cellSrc twoX car0 ++
    addSubG B false (srcBase + mgCellOff c a j) (srcBase + mgCellOff c a (j + 1)) s01 car1 ++
    addSubG B false (srcBase + mgCellOff c a (j + 2)) (srcBase + mgCellOff c a (j + 3)) s23 car2 ++
    addSubG B false s01 s23 s0123 car3 ++
    addSubG B true twoX s0123 cellDst car4
  else
    addSubG B false cellSrc cellSrc cellDst car0

/-- Swap two indices u, v : Nat on x : Nat. -/
def swap2Nat (u v x : Nat) : Nat :=
  if x = u then v else if x = v then u else x

/-- Gates for a single matchgate operation op at step t, mapping mgTabBase c t
    to mgTabBase c (t + 1). -/
def mgOpStageNG (t : Nat) (op : MatchgateOp (Mmg c)) : List NG :=
  let B := Bmg c
  let src := mgTabBase c t
  let dst := mgTabBase c (t + 1)
  let midScr := mgMidScr c t
  let mid := mgMidBase c t
  let outScr := mgOutScr c t
  match op with
  | .mgX j =>
    (List.range (Mmg c)).flatMap fun a =>
      (List.range (Mmg c)).flatMap fun b =>
        let cellSrc := src + mgCellOff c a b
        let cellDst := dst + mgCellOff c a b
        let car := midScr + (a * Mmg c + b) * PSCRmg c
        if (decide (j.val < a) != decide (j.val ≤ b)) then
          addSubG B true 0 cellSrc cellDst car
        else
          copyRegG B cellSrc cellDst
  | .mgZ j =>
    (List.range (Mmg c)).flatMap fun a =>
      (List.range (Mmg c)).flatMap fun b =>
        let cellSrc := src + mgCellOff c a b
        let cellDst := dst + mgCellOff c a b
        let car := midScr + (a * Mmg c + b) * PSCRmg c
        if (decide (a = j.val) != decide (b = j.val)) then
          addSubG B true 0 cellSrc cellDst car
        else
          copyRegG B cellSrc cellDst
  | .mgGHH j _ =>
    (List.range (Mmg c)).flatMap fun a =>
      (List.range (Mmg c)).flatMap fun b =>
        let a' := swap2Nat j.val (j.val + 1) a
        let cellSrc := src + mgCellOff c a' b
        let cellDst := dst + mgCellOff c a b
        let car := midScr + (a * Mmg c + b) * PSCRmg c
        if b = j.val then
          addSubG B true 0 cellSrc cellDst car
        else
          copyRegG B cellSrc cellDst
  | .mgFSWAP j _ =>
    (List.range (Mmg c)).flatMap fun a =>
      (List.range (Mmg c)).flatMap fun b =>
        let a' := swap2Nat j.val (j.val + 1) a
        let b' := swap2Nat j.val (j.val + 1) b
        copyRegG B (src + mgCellOff c a' b') (dst + mgCellOff c a b)
  | .mgHouse4 j _ =>
    ((List.range (Mmg c)).flatMap fun a =>
      (List.range (Mmg c)).flatMap fun b =>
        mgHouse4LeftCellNG c j.val src mid midScr a b) ++
    ((List.range (Mmg c)).flatMap fun a =>
      (List.range (Mmg c)).flatMap fun b =>
        mgHouse4RightCellNG c j.val mid dst outScr a b)

/-- Sequential op-stage gates for a parsed list of matchgate ops starting at step t. -/
def mgAllOpsNG : Nat → List (MatchgateOp (Mmg c)) → List NG
  | _, [] => []
  | t, op :: rest => mgOpStageNG c t op ++ mgAllOpsNG (t + 1) rest

/-- Final single-wire copy of the sign bit of matchgateDiag to OUTmg c. -/
def mgFinalNG (T : Nat) : List NG :=
  copyG (mgTabBase c T + mgCellOff c c.output.val c.output.val + (Bmg c - 1)) (OUTmg c)

/-- Complete NG gate list for compileMatchgate c. -/
def compileMatchgateNG : List NG :=
  let ops := parseMatchgate c.gates
  mgInitStageNG c ++ mgAllOpsNG c 0 ops ++ mgFinalNG c ops.length

/-- Oblivious polynomial-size classical Boolean circuit simulating c via exact
    Majorana covariance-matrix evolution. -/
def compileMatchgate : ClassicalCircuit n where
  ancillas := Amg c
  gates := (compileMatchgateNG c).filterMap (NG.toCG (Wmg c))
  output := ⟨OUTmg c, by unfold Amg; omega⟩

end MatchgateLayout

/-! ## 2. Exact Correctness & Polynomial-Size Bounds -/

private theorem toTC_neg1_testBit {B j : Nat} (hj : j < B) :
    (toTC B (-1)).testBit j = true := by
  have hval : toTC B (-1) = 2 ^ B - 1 := by
    unfold toTC
    have hge : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
    have hmod : (-1 : Int) % ((2 ^ B : Nat) : Int) = ((2 ^ B - 1 : Nat) : Int) := by
      have h1 : (-1 : Int) = ((2 ^ B - 1 : Nat) : Int) + (-1 : Int) * ((2 ^ B : Nat) : Int) := by omega
      rw [h1, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; exact Int.toNat_natCast _
  rw [hval]
  have hpow : ∀ k i : Nat, i < k → (2 ^ k - 1).testBit i = true := by
    intro k; induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      cases i with
      | zero =>
        rw [Nat.testBit_zero]
        have hge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have h2 : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [Nat.pow_succ]; omega
        rw [h2]; simp
      | succ i' =>
        rw [Nat.testBit_succ]
        have hge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by rw [Nat.pow_succ]; omega
        rw [hdiv]; exact ih i' (by omega)
  exact hpow B j hj

private theorem toTC_one_testBit {B j : Nat} (hB : 1 ≤ B) :
    (toTC B 1).testBit j = decide (j = 0) := by
  rw [toTC_one hB]
  cases j with
  | zero => rfl
  | succ j' => simp [Nat.testBit_succ]

private theorem toTC_signBit {B : Nat} (hB : 1 ≤ B) (v : Int) (hv : v.natAbs < 2 ^ (B - 1)) :
    (toTC B v).testBit (B - 1) = decide (v < 0) := by
  have hpowB : 2 ^ B = 2 * 2 ^ (B - 1) := by
    conv => lhs; rw [show B = (B - 1) + 1 by omega]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hhalf_pos : 0 < 2 ^ (B - 1) := Nat.pow_pos (by decide)
  by_cases hneg : v < 0
  · simp only [hneg, decide_true]
    have hval : toTC B v = 2 ^ B - v.natAbs := by
      unfold toTC
      have h1 : v = ((2 ^ B - v.natAbs : Nat) : Int) + (-1 : Int) * ((2 ^ B : Nat) : Int) := by omega
      conv => lhs; rw [h1]
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      exact Int.toNat_natCast _
    rw [hval, Nat.testBit]
    have hdiv : (2 ^ B - v.natAbs) / 2 ^ (B - 1) = 1 := by
      have hge : 2 ^ (B - 1) ≤ 2 ^ B - v.natAbs := by omega
      have h1 : 2 ^ (B - 1) / 2 ^ (B - 1) ≤ (2 ^ B - v.natAbs) / 2 ^ (B - 1) := Nat.div_le_div_right hge
      rw [Nat.div_self hhalf_pos] at h1
      have h2 : (2 ^ B - v.natAbs) / 2 ^ (B - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    rw [Nat.shiftRight_eq_div_pow, hdiv]; rfl
  · simp only [hneg, decide_false]
    have hval : toTC B v = v.natAbs := by
      unfold toTC
      have h1 : v = (v.natAbs : Int) := by omega
      conv => lhs; rw [h1]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      exact Int.toNat_natCast _
    rw [hval, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hv]; rfl

private theorem mgCellIdx_lt {n : Nat} (c : QuantumCircuit n) {a b : Nat}
    (ha : a < Mmg c) (hb : b < Mmg c) :
    a * Mmg c + b < CELLSmg c := by
  unfold CELLSmg
  have h1 : (a + 1) * Mmg c ≤ Mmg c * Mmg c := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at h1; omega

private theorem mgCellOff_lt_TBYTES {n : Nat} (c : QuantumCircuit n) {a b : Nat}
    (ha : a < Mmg c) (hb : b < Mmg c) :
    mgCellOff c a b + Bmg c ≤ TBYTESmg c := by
  unfold mgCellOff TBYTESmg
  have h1 : a * Mmg c + b + 1 ≤ CELLSmg c := mgCellIdx_lt c ha hb
  calc (a * Mmg c + b) * Bmg c + Bmg c = (a * Mmg c + b + 1) * Bmg c := by rw [Nat.succ_mul]
    _ ≤ CELLSmg c * Bmg c := Nat.mul_le_mul_right _ h1

private theorem mgCellOff_disj {n : Nat} (c : QuantumCircuit n) {a1 b1 a2 b2 : Nat}
    (hb1 : b1 < Mmg c) (hb2 : b2 < Mmg c) (hne : a1 ≠ a2 ∨ b1 ≠ b2) :
    mgCellOff c a1 b1 + Bmg c ≤ mgCellOff c a2 b2 ∨
    mgCellOff c a2 b2 + Bmg c ≤ mgCellOff c a1 b1 := by
  have hidx : a1 * Mmg c + b1 ≠ a2 * Mmg c + b2 := by
    intro heq
    by_cases ha : a1 = a2
    · subst ha; rcases hne with h | h
      · exact h rfl
      · omega
    · rcases Nat.lt_or_gt_of_ne ha with hlt | hgt
      · have h1 : (a1 + 1) * Mmg c ≤ a2 * Mmg c := Nat.mul_le_mul_right _ hlt
        rw [Nat.succ_mul] at h1; omega
      · have h1 : (a2 + 1) * Mmg c ≤ a1 * Mmg c := Nat.mul_le_mul_right _ hgt
        rw [Nat.succ_mul] at h1; omega
  unfold mgCellOff
  rcases Nat.lt_or_gt_of_ne hidx with hlt | hgt
  · left
    calc (a1 * Mmg c + b1) * Bmg c + Bmg c = (a1 * Mmg c + b1 + 1) * Bmg c := by rw [Nat.succ_mul]
      _ ≤ (a2 * Mmg c + b2) * Bmg c := Nat.mul_le_mul_right _ hlt
  · right
    calc (a2 * Mmg c + b2) * Bmg c + Bmg c = (a2 * Mmg c + b2 + 1) * Bmg c := by rw [Nat.succ_mul]
      _ ≤ (a1 * Mmg c + b1) * Bmg c := Nat.mul_le_mul_right _ hgt

private theorem mgScr_disj {n : Nat} (c : QuantumCircuit n) {a1 b1 a2 b2 : Nat}
    (hb1 : b1 < Mmg c) (hb2 : b2 < Mmg c) (hne : a1 ≠ a2 ∨ b1 ≠ b2) :
    (a1 * Mmg c + b1) * PSCRmg c + PSCRmg c ≤ (a2 * Mmg c + b2) * PSCRmg c ∨
    (a2 * Mmg c + b2) * PSCRmg c + PSCRmg c ≤ (a1 * Mmg c + b1) * PSCRmg c := by
  have hidx : a1 * Mmg c + b1 ≠ a2 * Mmg c + b2 := by
    intro heq
    by_cases ha : a1 = a2
    · subst ha; rcases hne with h | h
      · exact h rfl
      · omega
    · rcases Nat.lt_or_gt_of_ne ha with hlt | hgt
      · have h1 : (a1 + 1) * Mmg c ≤ a2 * Mmg c := Nat.mul_le_mul_right _ hlt
        rw [Nat.succ_mul] at h1; omega
      · have h1 : (a2 + 1) * Mmg c ≤ a1 * Mmg c := Nat.mul_le_mul_right _ hgt
        rw [Nat.succ_mul] at h1; omega
  rcases Nat.lt_or_gt_of_ne hidx with hlt | hgt
  · left
    calc (a1 * Mmg c + b1) * PSCRmg c + PSCRmg c = (a1 * Mmg c + b1 + 1) * PSCRmg c := by rw [Nat.succ_mul]
      _ ≤ (a2 * Mmg c + b2) * PSCRmg c := Nat.mul_le_mul_right _ hlt
  · right
    calc (a2 * Mmg c + b2) * PSCRmg c + PSCRmg c = (a2 * Mmg c + b2 + 1) * PSCRmg c := by rw [Nat.succ_mul]
      _ ≤ (a1 * Mmg c + b1) * PSCRmg c := Nat.mul_le_mul_right _ hgt

private theorem mgTabBase_le_OUT {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t ≤ Lmg c) :
    mgTabBase c t + TBYTESmg c ≤ OUTmg c := by
  unfold OUTmg mgTabBase
  have := Nat.mul_le_mul_right (STRIDEmg c) ht
  omega

private theorem mgTabBase_succ_le_OUT {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t < Lmg c) :
    mgTabBase c (t + 1) + TBYTESmg c ≤ OUTmg c :=
  mgTabBase_le_OUT c ht

private theorem padZeros_get_eq {n anc : Nat} (x : Bits n) (i : Fin (n + anc)) :
    (x.padZeros anc).get i =
      if hi : i.val < anc then false else x.get ⟨i.val - anc, by omega⟩ := by
  induction anc with
  | zero =>
    have hi : ¬ (i.val < 0) := by omega
    simp only [hi, ↓reduceDIte, Bits.padZeros, Nat.sub_zero]
    rfl
  | succ k ih =>
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero => rfl
      | succ iv' =>
        show (Bits.cons false (x.padZeros k)).get ⟨iv' + 1, hiv⟩ = _
        simp only [Bits.get]
        have h := ih ⟨iv', by omega⟩
        rw [h]
        by_cases hk : iv' < k
        · have hk1 : iv' + 1 < k + 1 := by omega
          simp [hk, hk1]
        · have hk1 : ¬ (iv' + 1 < k + 1) := by omega
          simp only [hk, hk1, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega

private theorem swap2Nat_eq {m : Nat} (u v x : Fin m) :
    swap2Nat u.val v.val x.val = (swap2 u v x).val := by
  unfold swap2Nat swap2
  by_cases h1 : x = u
  · subst h1; simp
  · have h1' : x.val ≠ u.val := fun h => h1 (Fin.ext h)
    by_cases h2 : x = v
    · subst h2; simp [h1, h1']
    · have h2' : x.val ≠ v.val := fun h => h2 (Fin.ext h)
      simp [h1, h1', h2, h2']

private theorem grid_loop_inv {W M : Nat} (f : Nat → Nat → List NG)
    (Inv : Nat → Nat → Env → Prop) (e0 : Env)
    (h0 : Inv 0 0 e0)
    (hstep : ∀ a b e, a < M → b < M → Inv a b e → Inv a (b + 1) (runN W (f a b) e))
    (hrow : ∀ a e, a < M → Inv a M e → Inv (a + 1) 0 e) :
    Inv M 0 (runN W ((List.range M).flatMap fun a => (List.range M).flatMap fun b => f a b) e0) := by
  apply loop_inv (fun a => (List.range M).flatMap fun b => f a b) (fun a e => Inv a 0 e) M e0 h0
  intro a e ha hInv
  have hinner := loop_inv (fun b => f a b) (fun b e => Inv a b e) M e hInv
    (fun b eb hb hIb => hstep a b eb ha hb hIb)
  exact hrow a _ ha hinner

/-- Exact specification of mgInitStageNG. -/
theorem mgInitStageNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n) (e : Env)
    (hZeroAnc : ∀ i < Amg c, e i = false)
    (hIn : ∀ j (hj : j < n), e (Amg c + j) = x.get ⟨j, hj⟩) :
    let e' := runN (Wmg c) (mgInitStageNG c) e
    (∀ a b : Fin (Mmg c), ∀ k < Bmg c,
      e' (mgTabBase c 0 + mgCellOff c a.val b.val + k) =
        (toTC (Bmg c) (initCovMat (Mmg c) (x.padZeros c.ancillas) a b)).testBit k) ∧
    (∀ i, ¬(mgTabBase c 0 ≤ i ∧ i < mgTabBase c 0 + TBYTESmg c) → e' i = e i) := by
  have hBge1 : 1 ≤ Bmg c := by unfold Bmg; omega
  have hTab0_lt : mgTabBase c 0 + TBYTESmg c ≤ Amg c := by
    have := mgTabBase_le_OUT c (Nat.zero_le (Lmg c)); unfold Amg; omega
  let Inv (a b : Nat) (ek : Env) : Prop :=
    (∀ a0 b0 : Fin (Mmg c), (a0.val < a ∨ (a0.val = a ∧ b0.val < b)) → ∀ k < Bmg c,
      ek (mgTabBase c 0 + mgCellOff c a0.val b0.val + k) =
        (toTC (Bmg c) (initCovMat (Mmg c) (x.padZeros c.ancillas) a0 b0)).testBit k) ∧
    (∀ a0 b0 : Fin (Mmg c), ¬(a0.val < a ∨ (a0.val = a ∧ b0.val < b)) → ∀ k < Bmg c,
      ek (mgTabBase c 0 + mgCellOff c a0.val b0.val + k) = false) ∧
    (∀ i, ¬(mgTabBase c 0 ≤ i ∧ i < mgTabBase c 0 + TBYTESmg c) → ek i = e i)
  have hInv0 : Inv 0 0 e := by
    refine ⟨fun a0 b0 h => by omega, fun a0 b0 _ k hk => ?_, fun _ _ => rfl⟩
    apply hZeroAnc
    have := mgCellOff_lt_TBYTES c a0.isLt b0.isLt; omega
  have hres := grid_loop_inv (W := Wmg c) (M := Mmg c) (mgInitCellNG c) Inv e hInv0
    (fun a b ek ha hb hInv => by
      rcases hInv with ⟨hDone, hTodo, hFrame⟩
      have hz : ek 0 = false := by
        rw [hFrame 0 (by unfold mgTabBase Bmg; omega)]
        exact hZeroAnc 0 (by unfold Amg OUTmg mgTabBase Bmg; omega)
      have hdst_lt : mgTabBase c 0 + mgCellOff c a b + Bmg c ≤ mgTabBase c 0 + TBYTESmg c := by
        have := mgCellOff_lt_TBYTES c ha hb; omega
      have hdst_pos : 0 < mgTabBase c 0 + mgCellOff c a b := by unfold mgTabBase Bmg; omega
      have hdst_W : mgTabBase c 0 + mgCellOff c a b + Bmg c ≤ Wmg c := by unfold Wmg; omega
      have hcur0 : ∀ k < Bmg c, ek (mgTabBase c 0 + mgCellOff c a b + k) = false :=
        hTodo ⟨a, ha⟩ ⟨b, hb⟩ (by dsimp; omega)
      have hcell :
          (∀ k < Bmg c, runN (Wmg c) (mgInitCellNG c a b) ek (mgTabBase c 0 + mgCellOff c a b + k) =
            (toTC (Bmg c) (initCovMat (Mmg c) (x.padZeros c.ancillas) ⟨a, ha⟩ ⟨b, hb⟩)).testBit k) ∧
          (∀ i, ¬(mgTabBase c 0 + mgCellOff c a b ≤ i ∧ i < mgTabBase c 0 + mgCellOff c a b + Bmg c) →
            runN (Wmg c) (mgInitCellNG c a b) ek i = ek i) := by
        unfold mgInitCellNG
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, runN_append]
          let dst := mgTabBase c 0 + mgCellOff c a a
          let e1 := runN (Wmg c) (notG dst) ek
          have he1 : ∀ i, e1 i = if i = dst then true else ek i := fun i => by
            dsimp only [e1]
            rw [notG_run ek hz (by dsimp [dst]; omega) (by dsimp [dst]; omega) i]
            by_cases hi : i = dst
            · subst hi; have h0 := hcur0 0 (by omega); simp [dst] at h0 ⊢; exact h0
            · simp [hi]
          have hinit_val : initCovMat (Mmg c) (x.padZeros c.ancillas) ⟨a, ha⟩ ⟨a, ha⟩ =
              if (x.padZeros c.ancillas).get ⟨a, ha⟩ then -1 else 1 := by
            simp only [initCovMat, ↓reduceIte]; rfl
          have hinit_val' : initCovMat (Mmg c) (x.padZeros c.ancillas) ⟨a, ha⟩ ⟨a, hb⟩ =
              if (x.padZeros c.ancillas).get ⟨a, ha⟩ then -1 else 1 := hinit_val
          rw [hinit_val', padZeros_get_eq]
          by_cases hanc : a < c.ancillas
          · simp only [hanc, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, runN_nil]
            refine ⟨fun k hk => ?_, fun i hi => ?_⟩
            · change e1 (dst + k) = _
              rw [he1, toTC_one_testBit hBge1]
              cases k with
              | zero => simp [dst]
              | succ k' =>
                have hne : dst + (k' + 1) ≠ dst := by omega
                simp only [hne, ↓reduceIte, Nat.succ_ne_zero, decide_false]
                exact hcur0 (k' + 1) hk
            · change e1 i = ek i
              rw [he1]; simp [show i ≠ dst by dsimp [dst]; omega]
          · simp only [hanc, ↓reduceDIte, ↓reduceIte]
            have hbi : a - c.ancillas < n := by unfold Mmg at ha; omega
            let inW := Amg c + (a - c.ancillas)
            have hinW_val : e1 inW = x.get ⟨a - c.ancillas, hbi⟩ := by
              rw [he1]
              have hne : inW ≠ dst := by dsimp [inW, dst]; omega
              simp only [hne, ↓reduceIte]
              rw [hFrame inW (by dsimp [inW]; omega)]
              exact hIn (a - c.ancillas) hbi
            let LoopInv (r : Nat) (er : Env) : Prop :=
              er 0 = false ∧
              er dst = true ∧
              (∀ k < r, er (dst + (k + 1)) = x.get ⟨a - c.ancillas, hbi⟩) ∧
              (∀ i, ¬(dst + 1 ≤ i ∧ i < dst + 1 + r) → er i = e1 i)
            have hL0 : LoopInv 0 e1 := ⟨by rw [he1]; simp [show (0 : Nat) ≠ dst by omega, hz],
              by rw [he1]; simp, fun _ hk => by omega, fun _ _ => rfl⟩
            have hLoop := loop_inv (W := Wmg c) (fun k => copyG inW (dst + (k + 1))) LoopInv (Bmg c - 1) e1 hL0
              (fun k ek' hk hLk => by
                rcases hLk with ⟨hzk', hdstk, hprev, hfrk⟩
                have hin_eq : ek' inW = x.get ⟨a - c.ancillas, hbi⟩ := by
                  rw [hfrk inW (by dsimp [inW, dst]; omega), hinW_val]
                have hdst_cur : ek' (dst + (k + 1)) = false := by
                  rw [hfrk (dst + (k + 1)) (by omega), he1]
                  simp [dst, hcur0 (k + 1) (by omega)]
                have hcp := copyG_run (W := Wmg c) (a := inW) (t := dst + (k + 1)) ek' hzk'
                  (by dsimp only [inW]; unfold Wmg; omega)
                  (by dsimp only [dst] at hdst_W ⊢; omega)
                  (by dsimp only [inW, dst] at *; omega)
                  (by dsimp only [dst]; omega)
                refine ⟨by rw [hcp]; simp [show (0 : Nat) ≠ dst + (k + 1) by omega, hzk'],
                  by rw [hcp]; simp [hdstk],
                  fun j hj => ?_, fun i hi => ?_⟩
                · rw [hcp]
                  by_cases hjk : j = k
                  · subst hjk; simp only [↓reduceIte, hdst_cur, hin_eq, Bool.false_xor]
                  · have hne : dst + (j + 1) ≠ dst + (k + 1) := by omega
                    simp only [hne, ↓reduceIte]; exact hprev j (by omega)
                · rw [hcp]
                  have hne : i ≠ dst + (k + 1) := by omega
                  simp only [hne, ↓reduceIte]; exact hfrk i (by omega))
            rcases hLoop with ⟨_, hdstF, hbitsF, hfrF⟩
            refine ⟨fun k hk => ?_, fun i hi => ?_⟩
            · cases hx : x.get ⟨a - c.ancillas, hbi⟩
              · simp only [Bool.false_eq_true, ↓reduceIte, toTC_one_testBit hBge1]
                cases k with
                | zero => exact hdstF
                | succ k' =>
                  have := hbitsF k' (by omega); rw [hx] at this; exact this
              · simp only [↓reduceIte, toTC_neg1_testBit hk]
                cases k with
                | zero => exact hdstF
                | succ k' =>
                  have := hbitsF k' (by omega); rw [hx] at this; exact this
            · rw [hfrF i (by dsimp [dst]; omega), he1]; simp [show i ≠ dst by dsimp [dst]; omega]
        · simp only [hab, ↓reduceIte, runN_nil]
          refine ⟨fun k hk => ?_, fun _ _ => trivial⟩
          have hne : (⟨a, ha⟩ : Fin (Mmg c)) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Fin.val h)
          have h0 : initCovMat (Mmg c) (x.padZeros c.ancillas) ⟨a, ha⟩ ⟨b, hb⟩ = 0 := by simp [initCovMat, hne]
          rw [h0, toTC_zero, Nat.zero_testBit]; exact hcur0 k hk
      refine ⟨fun a0 b0 h0 k hk => ?_, fun a0 b0 h0 k hk => ?_, fun i hi => ?_⟩
      · by_cases heq : a0.val = a ∧ b0.val = b
        · have ha0 : a0 = ⟨a, ha⟩ := Fin.ext heq.1
          have hb0 : b0 = ⟨b, hb⟩ := Fin.ext heq.2
          subst ha0; subst hb0; exact hcell.1 k hk
        · have hne : a0.val ≠ a ∨ b0.val ≠ b := by omega
          have hdisj := mgCellOff_disj c b0.isLt hb hne
          rw [hcell.2 _ (by omega)]
          exact hDone a0 b0 (by omega) k hk
      · have hne : a0.val ≠ a ∨ b0.val ≠ b := by omega
        have hdisj := mgCellOff_disj c b0.isLt hb hne
        rw [hcell.2 _ (by omega)]
        exact hTodo a0 b0 (by omega) k hk
      · rw [hcell.2 i (by omega)]; exact hFrame i hi)
    (fun a ek ha hInv => by
      rcases hInv with ⟨hDone, hTodo, hFrame⟩
      refine ⟨fun a0 b0 h0 => hDone a0 b0 (by have := b0.isLt; omega),
              fun a0 b0 h0 => hTodo a0 b0 (by have := b0.isLt; omega), hFrame⟩)
  exact ⟨fun a b => hres.1 a b (Or.inl a.isLt), hres.2.2⟩

private theorem mgHouse4LeftStage_spec {n : Nat} (c : QuantumCircuit n)
    (j : Fin (Mmg c)) (hj : 0 < j.val ∧ j.val + 3 < Mmg c)
    (srcBase dstBase scrBase : Nat) (M : Fin (Mmg c) → Fin (Mmg c) → Int) (e : Env)
    (hz : e 0 = false)
    (hsrc_W : srcBase + TBYTESmg c ≤ Wmg c)
    (hdst_W : dstBase + TBYTESmg c ≤ Wmg c)
    (hscr_W : scrBase + CELLSmg c * PSCRmg c ≤ Wmg c)
    (h0dst : 0 < dstBase) (h0scr : 0 < scrBase)
    (hsrc_dst : srcBase + TBYTESmg c ≤ dstBase ∨ dstBase + TBYTESmg c ≤ srcBase)
    (hsrc_scr : srcBase + TBYTESmg c ≤ scrBase ∨ scrBase + CELLSmg c * PSCRmg c ≤ srcBase)
    (hdst_scr : dstBase + TBYTESmg c ≤ scrBase ∨ scrBase + CELLSmg c * PSCRmg c ≤ dstBase)
    (heSrc : ∀ a b : Fin (Mmg c), ∀ k < Bmg c, e (srcBase + mgCellOff c a.val b.val + k) = (toTC (Bmg c) (M a b)).testBit k)
    (heDst : ∀ i, dstBase ≤ i → i < dstBase + TBYTESmg c → e i = false)
    (heScr : ∀ i, scrBase ≤ i → i < scrBase + CELLSmg c * PSCRmg c → e i = false) :
    let e' := runN (Wmg c) ((List.range (Mmg c)).flatMap fun a => (List.range (Mmg c)).flatMap fun b =>
      mgHouse4LeftCellNG c j.val srcBase dstBase scrBase a b) e
    (∀ a b : Fin (Mmg c), ∀ k < Bmg c,
      e' (dstBase + mgCellOff c a.val b.val + k) =
        (toTC (Bmg c) (house4Left j hj.2 M a b)).testBit k) ∧
    (∀ i, ¬(dstBase ≤ i ∧ i < dstBase + TBYTESmg c) →
          ¬(scrBase ≤ i ∧ i < scrBase + CELLSmg c * PSCRmg c) → e' i = e i) := by
  let Inv (a b : Nat) (ek : Env) : Prop :=
    (∀ a0 b0 : Fin (Mmg c), (a0.val < a ∨ (a0.val = a ∧ b0.val < b)) → ∀ k < Bmg c,
      ek (dstBase + mgCellOff c a0.val b0.val + k) =
        (toTC (Bmg c) (house4Left j hj.2 M a0 b0)).testBit k) ∧
    (∀ a0 b0 : Fin (Mmg c), ¬(a0.val < a ∨ (a0.val = a ∧ b0.val < b)) → ∀ k < Bmg c,
      ek (dstBase + mgCellOff c a0.val b0.val + k) = false) ∧
    (∀ a0 b0 : Fin (Mmg c), ¬(a0.val < a ∨ (a0.val = a ∧ b0.val < b)) → ∀ k < PSCRmg c,
      ek (scrBase + (a0.val * Mmg c + b0.val) * PSCRmg c + k) = false) ∧
    (∀ i, ¬(dstBase ≤ i ∧ i < dstBase + TBYTESmg c) →
          ¬(scrBase ≤ i ∧ i < scrBase + CELLSmg c * PSCRmg c) → ek i = e i)
  have hInv0 : Inv 0 0 e := by
    refine ⟨fun _ _ h => by omega, fun a0 b0 _ k hk => heDst _ (by omega) (by have := mgCellOff_lt_TBYTES c a0.isLt b0.isLt; omega),
      fun a0 b0 _ k hk => heScr _ (by omega) (by
        have h1 : (a0.val * Mmg c + b0.val + 1) * PSCRmg c ≤ CELLSmg c * PSCRmg c :=
          Nat.mul_le_mul_right _ (mgCellIdx_lt c a0.isLt b0.isLt)
        rw [Nat.succ_mul] at h1; omega),
      fun _ _ _ => rfl⟩
  have hres := grid_loop_inv (W := Wmg c) (M := Mmg c)
    (mgHouse4LeftCellNG c j.val srcBase dstBase scrBase) Inv e hInv0
    (fun a b ek ha hb hInv => by
      rcases hInv with ⟨hDone, hTodoD, hTodoS, hFrame⟩
      have hzk : ek 0 = false := by rw [hFrame 0 (by omega) (by omega)]; exact hz
      have hsrc_ek : ∀ p q : Fin (Mmg c), ∀ k < Bmg c,
          ek (srcBase + mgCellOff c p.val q.val + k) = (toTC (Bmg c) (M p q)).testBit k := by
        intro p q k hk
        have := mgCellOff_lt_TBYTES c p.isLt q.isLt
        rw [hFrame _ (by omega) (by omega)]; exact heSrc p q k hk
      let B := Bmg c
      let C := Cmg c
      let cellSrc := srcBase + mgCellOff c a b
      let cellDst := dstBase + mgCellOff c a b
      let sb := scrBase + (a * Mmg c + b) * PSCRmg c
      have hcellDst_lt : cellDst + B ≤ dstBase + TBYTESmg c := by
        have := mgCellOff_lt_TBYTES c ha hb; dsimp [cellDst, B]; omega
      have hcellSrc_lt : cellSrc + B ≤ srcBase + TBYTESmg c := by
        have := mgCellOff_lt_TBYTES c ha hb; dsimp [cellSrc, B]; omega
      have hsb_lt : sb + PSCRmg c ≤ scrBase + CELLSmg c * PSCRmg c := by
        have h1 : (a * Mmg c + b + 1) * PSCRmg c ≤ CELLSmg c * PSCRmg c :=
          Nat.mul_le_mul_right _ (mgCellIdx_lt c ha hb)
        rw [Nat.succ_mul] at h1; dsimp [sb]; omega
      have hPSCR_eq : PSCRmg c = 4 * B + 5 * C := rfl
      have hC_eq : C = 4 * B + 1 := rfl
      have hd0 : ∀ k < B, ek (cellDst + k) = false := hTodoD ⟨a, ha⟩ ⟨b, hb⟩ (by dsimp; omega)
      have hs0 : ∀ k < PSCRmg c, ek (sb + k) = false := hTodoS ⟨a, ha⟩ ⟨b, hb⟩ (by dsimp; omega)
      have hcell :
          (∀ k < B, runN (Wmg c) (mgHouse4LeftCellNG c j.val srcBase dstBase scrBase a b) ek (cellDst + k) =
            (toTC B (house4Left j hj.2 M ⟨a, ha⟩ ⟨b, hb⟩)).testBit k) ∧
          (∀ i, ¬(cellDst ≤ i ∧ i < cellDst + B) → ¬(sb ≤ i ∧ i < sb + PSCRmg c) →
            runN (Wmg c) (mgHouse4LeftCellNG c j.val srcBase dstBase scrBase a b) ek i = ek i) := by
        unfold mgHouse4LeftCellNG house4Left
        by_cases hin : j.val ≤ a ∧ a ≤ j.val + 3
        · simp only [hin, and_self, ↓reduceIte, runN_append]
          let twoX := sb
          let s01 := sb + B
          let s23 := sb + 2 * B
          let s0123 := sb + 3 * B
          let car0 := sb + 4 * B
          let car1 := car0 + C
          let car2 := car1 + C
          let car3 := car2 + C
          let car4 := car3 + C
          have h0 := addSubG_spec (W := Wmg c) (B := B) false cellSrc cellSrc twoX car0
            (M ⟨a, ha⟩ ⟨b, hb⟩) (M ⟨a, ha⟩ ⟨b, hb⟩) ek hzk
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (hsrc_ek ⟨a, ha⟩ ⟨b, hb⟩) (hsrc_ek ⟨a, ha⟩ ⟨b, hb⟩)
            (fun k hk => hs0 k (by omega)) (fun k hk => by simpa [car0, Nat.add_assoc] using hs0 (4 * B + k) (by omega))
          let e1 := runN (Wmg c) (addSubG B false cellSrc cellSrc twoX car0) ek
          have he1_src : ∀ p q : Fin (Mmg c), ∀ k < B, e1 (srcBase + mgCellOff c p.val q.val + k) = (toTC B (M p q)).testBit k := fun p q k hk => by
            have := mgCellOff_lt_TBYTES c p.isLt q.isLt
            dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; exact hsrc_ek p q k hk
          have h1 := addSubG_spec (W := Wmg c) (B := B) false
            (srcBase + mgCellOff c j.val b) (srcBase + mgCellOff c (j.val + 1) b) s01 car1
            (M j ⟨b, hb⟩) (M ⟨j.val + 1, by omega⟩ ⟨b, hb⟩) e1
            (by dsimp only [e1]; rw [h0.2 0 (by omega) (by omega)]; exact hzk)
            (by have := mgCellOff_lt_TBYTES c j.isLt hb; omega)
            (by have := mgCellOff_lt_TBYTES c (show j.val + 1 < Mmg c by omega) hb; omega)
            (by omega) (by omega) (by omega) (by omega)
            (by have := mgCellOff_lt_TBYTES c j.isLt hb; omega)
            (by have := mgCellOff_lt_TBYTES c (show j.val + 1 < Mmg c by omega) hb; omega)
            (by have := mgCellOff_lt_TBYTES c j.isLt hb; omega)
            (by have := mgCellOff_lt_TBYTES c (show j.val + 1 < Mmg c by omega) hb; omega)
            (by omega)
            (he1_src j ⟨b, hb⟩) (he1_src ⟨j.val + 1, by omega⟩ ⟨b, hb⟩)
            (fun k hk => by dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; simpa [s01, Nat.add_assoc] using hs0 (B + k) (by omega))
            (fun k hk => by dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; simpa [car1, car0, Nat.add_assoc] using hs0 (4 * B + C + k) (by omega))
          let e2 := runN (Wmg c) (addSubG B false (srcBase + mgCellOff c j.val b) (srcBase + mgCellOff c (j.val + 1) b) s01 car1) e1
          have he2_src : ∀ p q : Fin (Mmg c), ∀ k < B, e2 (srcBase + mgCellOff c p.val q.val + k) = (toTC B (M p q)).testBit k := fun p q k hk => by
            have := mgCellOff_lt_TBYTES c p.isLt q.isLt
            dsimp only [e2, e1]; rw [h1.2 _ (by omega) (by omega)]; exact he1_src p q k hk
          have h2 := addSubG_spec (W := Wmg c) (B := B) false
            (srcBase + mgCellOff c (j.val + 2) b) (srcBase + mgCellOff c (j.val + 3) b) s23 car2
            (M ⟨j.val + 2, by omega⟩ ⟨b, hb⟩) (M ⟨j.val + 3, by omega⟩ ⟨b, hb⟩) e2
            (by dsimp only [e2]; rw [h1.2 0 (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 0 (by omega) (by omega)]; exact hzk)
            (by have := mgCellOff_lt_TBYTES c (show j.val + 2 < Mmg c by omega) hb; omega)
            (by have := mgCellOff_lt_TBYTES c (show j.val + 3 < Mmg c by omega) hb; omega)
            (by omega) (by omega) (by omega) (by omega)
            (by have := mgCellOff_lt_TBYTES c (show j.val + 2 < Mmg c by omega) hb; omega)
            (by have := mgCellOff_lt_TBYTES c (show j.val + 3 < Mmg c by omega) hb; omega)
            (by have := mgCellOff_lt_TBYTES c (show j.val + 2 < Mmg c by omega) hb; omega)
            (by have := mgCellOff_lt_TBYTES c (show j.val + 3 < Mmg c by omega) hb; omega)
            (by omega)
            (he2_src ⟨j.val + 2, by omega⟩ ⟨b, hb⟩) (he2_src ⟨j.val + 3, by omega⟩ ⟨b, hb⟩)
            (fun k hk => by dsimp only [e2]; rw [h1.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; simpa [s23, Nat.add_assoc] using hs0 (2 * B + k) (by omega))
            (fun k hk => by dsimp only [e2]; rw [h1.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; have hidx : car2 + k = sb + (4 * B + 2 * C + k) := (by dsimp [car2, car1, car0]; omega); rw [hidx]; exact hs0 (4 * B + 2 * C + k) (by omega))
          let e3 := runN (Wmg c) (addSubG B false (srcBase + mgCellOff c (j.val + 2) b) (srcBase + mgCellOff c (j.val + 3) b) s23 car2) e2
          have h3 := addSubG_spec (W := Wmg c) (B := B) false s01 s23 s0123 car3
            (M j ⟨b, hb⟩ + M ⟨j.val + 1, by omega⟩ ⟨b, hb⟩)
            (M ⟨j.val + 2, by omega⟩ ⟨b, hb⟩ + M ⟨j.val + 3, by omega⟩ ⟨b, hb⟩) e3
            (by dsimp only [e3]; rw [h2.2 0 (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 0 (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 0 (by omega) (by omega)]; exact hzk)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (fun k hk => by dsimp only [e3, e2, e1]; rw [h2.2 _ (by omega) (by omega)]; exact h1.1 k hk)
            (fun k hk => h2.1 k hk)
            (fun k hk => by dsimp only [e3]; rw [h2.2 _ (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; simpa [s0123, Nat.add_assoc] using hs0 (3 * B + k) (by omega))
            (fun k hk => by dsimp only [e3]; rw [h2.2 _ (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; have hidx : car3 + k = sb + (4 * B + 3 * C + k) := (by dsimp [car3, car2, car1, car0]; omega); rw [hidx]; exact hs0 (4 * B + 3 * C + k) (by omega))
          let e4 := runN (Wmg c) (addSubG B false s01 s23 s0123 car3) e3
          have h4 := addSubG_spec (W := Wmg c) (B := B) true twoX s0123 cellDst car4
            (M ⟨a, ha⟩ ⟨b, hb⟩ + M ⟨a, ha⟩ ⟨b, hb⟩)
            ((M j ⟨b, hb⟩ + M ⟨j.val + 1, by omega⟩ ⟨b, hb⟩) +
             (M ⟨j.val + 2, by omega⟩ ⟨b, hb⟩ + M ⟨j.val + 3, by omega⟩ ⟨b, hb⟩)) e4
            (by dsimp only [e4]; rw [h3.2 0 (by omega) (by omega)]; dsimp only [e3]; rw [h2.2 0 (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 0 (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 0 (by omega) (by omega)]; exact hzk)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (fun k hk => by dsimp only [e4]; rw [h3.2 _ (by omega) (by omega)]; dsimp only [e3]; rw [h2.2 _ (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 _ (by omega) (by omega)]; exact h0.1 k hk)
            (fun k hk => h3.1 k hk)
            (fun k hk => by dsimp only [e4]; rw [h3.2 _ (by omega) (by omega)]; dsimp only [e3]; rw [h2.2 _ (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; exact hd0 k hk)
            (fun k hk => by dsimp only [e4]; rw [h3.2 _ (by omega) (by omega)]; dsimp only [e3]; rw [h2.2 _ (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; have hidx : car4 + k = sb + (4 * B + 4 * C + k) := (by dsimp [car4, car3, car2, car1, car0]; omega); rw [hidx]; exact hs0 (4 * B + 4 * C + k) (by omega))
          refine ⟨fun k hk => ?_, fun i hid his => ?_⟩
          · have hk4 := h4.1 k hk
            simp only [↓reduceIte] at hk4
            have harith : (M ⟨a, ha⟩ ⟨b, hb⟩ + M ⟨a, ha⟩ ⟨b, hb⟩) -
                ((M j ⟨b, hb⟩ + M ⟨j.val + 1, by omega⟩ ⟨b, hb⟩) +
                 (M ⟨j.val + 2, by omega⟩ ⟨b, hb⟩ + M ⟨j.val + 3, by omega⟩ ⟨b, hb⟩)) =
                2 * M ⟨a, ha⟩ ⟨b, hb⟩ -
                (M j ⟨b, hb⟩ + M ⟨j.val + 1, by omega⟩ ⟨b, hb⟩ +
                 M ⟨j.val + 2, by omega⟩ ⟨b, hb⟩ + M ⟨j.val + 3, by omega⟩ ⟨b, hb⟩) := by omega
            rw [← harith]; exact hk4
          · rw [h4.2 i hid (by omega)]; dsimp only [e4]; rw [h3.2 i (by omega) (by omega)]; dsimp only [e3]; rw [h2.2 i (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 i (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 i (by omega) (by omega)]
        · simp only [hin, ↓reduceIte]
          have h0 := addSubG_spec (W := Wmg c) (B := B) false cellSrc cellSrc cellDst (sb + 4 * B)
            (M ⟨a, ha⟩ ⟨b, hb⟩) (M ⟨a, ha⟩ ⟨b, hb⟩) ek hzk
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (hsrc_ek ⟨a, ha⟩ ⟨b, hb⟩) (hsrc_ek ⟨a, ha⟩ ⟨b, hb⟩)
            hd0 (fun k hk => by simpa [Nat.add_assoc] using hs0 (4 * B + k) (by omega))
          refine ⟨fun k hk => ?_, fun i hid his => h0.2 i hid (by omega)⟩
          have hk0 := h0.1 k hk
          simp only [Bool.false_eq_true, ↓reduceIte] at hk0
          have h2m : M ⟨a, ha⟩ ⟨b, hb⟩ + M ⟨a, ha⟩ ⟨b, hb⟩ = 2 * M ⟨a, ha⟩ ⟨b, hb⟩ := by omega
          rw [← h2m]; exact hk0
      refine ⟨fun a0 b0 h0 k hk => ?_, fun a0 b0 h0 k hk => ?_, fun a0 b0 h0 k hk => ?_, fun i hid his => ?_⟩
      · by_cases heq : a0.val = a ∧ b0.val = b
        · have ha0 : a0 = ⟨a, ha⟩ := Fin.ext heq.1
          have hb0 : b0 = ⟨b, hb⟩ := Fin.ext heq.2
          subst ha0; subst hb0; exact hcell.1 k hk
        · have hne : a0.val ≠ a ∨ b0.val ≠ b := by omega
          have hdisjD := mgCellOff_disj c b0.isLt hb hne
          have := mgCellOff_lt_TBYTES c a0.isLt b0.isLt
          rw [hcell.2 _ (by dsimp [cellDst, B]; omega) (by omega)]
          exact hDone a0 b0 (by omega) k hk
      · have hne : a0.val ≠ a ∨ b0.val ≠ b := by omega
        have hdisjD := mgCellOff_disj c b0.isLt hb hne
        have := mgCellOff_lt_TBYTES c a0.isLt b0.isLt
        rw [hcell.2 _ (by omega) (by omega)]
        exact hTodoD a0 b0 (by omega) k hk
      · have hne : a0.val ≠ a ∨ b0.val ≠ b := by omega
        have hdisjS := mgScr_disj c b0.isLt hb hne
        have h1 : (a0.val * Mmg c + b0.val + 1) * PSCRmg c ≤ CELLSmg c * PSCRmg c :=
          Nat.mul_le_mul_right _ (mgCellIdx_lt c a0.isLt b0.isLt)
        rw [Nat.succ_mul] at h1
        rw [hcell.2 _ (by omega) (by omega)]
        exact hTodoS a0 b0 (by omega) k hk
      · rw [hcell.2 i (by omega) (by omega)]; exact hFrame i hid his)
    (fun a ek ha hInv => by
      rcases hInv with ⟨h1, h2, h3, h4⟩
      exact ⟨fun a0 b0 h => h1 a0 b0 (by have := b0.isLt; omega),
             fun a0 b0 h => h2 a0 b0 (by have := b0.isLt; omega),
             fun a0 b0 h => h3 a0 b0 (by have := b0.isLt; omega), h4⟩)
  exact ⟨fun a b => hres.1 a b (Or.inl a.isLt), hres.2.2.2⟩

private theorem mgHouse4RightStage_spec {n : Nat} (c : QuantumCircuit n)
    (j : Fin (Mmg c)) (hj : 0 < j.val ∧ j.val + 3 < Mmg c)
    (srcBase dstBase scrBase : Nat) (L : Fin (Mmg c) → Fin (Mmg c) → Int) (e : Env)
    (hz : e 0 = false)
    (hsrc_W : srcBase + TBYTESmg c ≤ Wmg c)
    (hdst_W : dstBase + TBYTESmg c ≤ Wmg c)
    (hscr_W : scrBase + CELLSmg c * PSCRmg c ≤ Wmg c)
    (h0dst : 0 < dstBase) (h0scr : 0 < scrBase)
    (hsrc_dst : srcBase + TBYTESmg c ≤ dstBase ∨ dstBase + TBYTESmg c ≤ srcBase)
    (hsrc_scr : srcBase + TBYTESmg c ≤ scrBase ∨ scrBase + CELLSmg c * PSCRmg c ≤ srcBase)
    (hdst_scr : dstBase + TBYTESmg c ≤ scrBase ∨ scrBase + CELLSmg c * PSCRmg c ≤ dstBase)
    (heSrc : ∀ a b : Fin (Mmg c), ∀ k < Bmg c, e (srcBase + mgCellOff c a.val b.val + k) = (toTC (Bmg c) (L a b)).testBit k)
    (heDst : ∀ i, dstBase ≤ i → i < dstBase + TBYTESmg c → e i = false)
    (heScr : ∀ i, scrBase ≤ i → i < scrBase + CELLSmg c * PSCRmg c → e i = false) :
    let e' := runN (Wmg c) ((List.range (Mmg c)).flatMap fun a => (List.range (Mmg c)).flatMap fun b =>
      mgHouse4RightCellNG c j.val srcBase dstBase scrBase a b) e
    (∀ a b : Fin (Mmg c), ∀ k < Bmg c,
      e' (dstBase + mgCellOff c a.val b.val + k) =
        (toTC (Bmg c) (house4Right j hj.2 L a b)).testBit k) ∧
    (∀ i, ¬(dstBase ≤ i ∧ i < dstBase + TBYTESmg c) →
          ¬(scrBase ≤ i ∧ i < scrBase + CELLSmg c * PSCRmg c) → e' i = e i) := by
  let Inv (a b : Nat) (ek : Env) : Prop :=
    (∀ a0 b0 : Fin (Mmg c), (a0.val < a ∨ (a0.val = a ∧ b0.val < b)) → ∀ k < Bmg c,
      ek (dstBase + mgCellOff c a0.val b0.val + k) =
        (toTC (Bmg c) (house4Right j hj.2 L a0 b0)).testBit k) ∧
    (∀ a0 b0 : Fin (Mmg c), ¬(a0.val < a ∨ (a0.val = a ∧ b0.val < b)) → ∀ k < Bmg c,
      ek (dstBase + mgCellOff c a0.val b0.val + k) = false) ∧
    (∀ a0 b0 : Fin (Mmg c), ¬(a0.val < a ∨ (a0.val = a ∧ b0.val < b)) → ∀ k < PSCRmg c,
      ek (scrBase + (a0.val * Mmg c + b0.val) * PSCRmg c + k) = false) ∧
    (∀ i, ¬(dstBase ≤ i ∧ i < dstBase + TBYTESmg c) →
          ¬(scrBase ≤ i ∧ i < scrBase + CELLSmg c * PSCRmg c) → ek i = e i)
  have hInv0 : Inv 0 0 e := by
    refine ⟨fun _ _ h => by omega, fun a0 b0 _ k hk => heDst _ (by omega) (by have := mgCellOff_lt_TBYTES c a0.isLt b0.isLt; omega),
      fun a0 b0 _ k hk => heScr _ (by omega) (by
        have h1 : (a0.val * Mmg c + b0.val + 1) * PSCRmg c ≤ CELLSmg c * PSCRmg c :=
          Nat.mul_le_mul_right _ (mgCellIdx_lt c a0.isLt b0.isLt)
        rw [Nat.succ_mul] at h1; omega),
      fun _ _ _ => rfl⟩
  have hres := grid_loop_inv (W := Wmg c) (M := Mmg c)
    (mgHouse4RightCellNG c j.val srcBase dstBase scrBase) Inv e hInv0
    (fun a b ek ha hb hInv => by
      rcases hInv with ⟨hDone, hTodoD, hTodoS, hFrame⟩
      have hzk : ek 0 = false := by rw [hFrame 0 (by omega) (by omega)]; exact hz
      have hsrc_ek : ∀ p q : Fin (Mmg c), ∀ k < Bmg c,
          ek (srcBase + mgCellOff c p.val q.val + k) = (toTC (Bmg c) (L p q)).testBit k := by
        intro p q k hk
        have := mgCellOff_lt_TBYTES c p.isLt q.isLt
        rw [hFrame _ (by omega) (by omega)]; exact heSrc p q k hk
      let B := Bmg c
      let C := Cmg c
      let cellSrc := srcBase + mgCellOff c a b
      let cellDst := dstBase + mgCellOff c a b
      let sb := scrBase + (a * Mmg c + b) * PSCRmg c
      have hcellDst_lt : cellDst + B ≤ dstBase + TBYTESmg c := by
        have := mgCellOff_lt_TBYTES c ha hb; dsimp [cellDst, B]; omega
      have hcellSrc_lt : cellSrc + B ≤ srcBase + TBYTESmg c := by
        have := mgCellOff_lt_TBYTES c ha hb; dsimp [cellSrc, B]; omega
      have hsb_lt : sb + PSCRmg c ≤ scrBase + CELLSmg c * PSCRmg c := by
        have h1 : (a * Mmg c + b + 1) * PSCRmg c ≤ CELLSmg c * PSCRmg c :=
          Nat.mul_le_mul_right _ (mgCellIdx_lt c ha hb)
        rw [Nat.succ_mul] at h1; dsimp [sb]; omega
      have hPSCR_eq : PSCRmg c = 4 * B + 5 * C := rfl
      have hC_eq : C = 4 * B + 1 := rfl
      have hd0 : ∀ k < B, ek (cellDst + k) = false := hTodoD ⟨a, ha⟩ ⟨b, hb⟩ (by dsimp; omega)
      have hs0 : ∀ k < PSCRmg c, ek (sb + k) = false := hTodoS ⟨a, ha⟩ ⟨b, hb⟩ (by dsimp; omega)
      have hcell :
          (∀ k < B, runN (Wmg c) (mgHouse4RightCellNG c j.val srcBase dstBase scrBase a b) ek (cellDst + k) =
            (toTC B (house4Right j hj.2 L ⟨a, ha⟩ ⟨b, hb⟩)).testBit k) ∧
          (∀ i, ¬(cellDst ≤ i ∧ i < cellDst + B) → ¬(sb ≤ i ∧ i < sb + PSCRmg c) →
            runN (Wmg c) (mgHouse4RightCellNG c j.val srcBase dstBase scrBase a b) ek i = ek i) := by
        unfold mgHouse4RightCellNG house4Right
        by_cases hin : j.val ≤ b ∧ b ≤ j.val + 3
        · simp only [hin, and_self, ↓reduceIte, runN_append]
          let twoX := sb
          let s01 := sb + B
          let s23 := sb + 2 * B
          let s0123 := sb + 3 * B
          let car0 := sb + 4 * B
          let car1 := car0 + C
          let car2 := car1 + C
          let car3 := car2 + C
          let car4 := car3 + C
          have h0 := addSubG_spec (W := Wmg c) (B := B) false cellSrc cellSrc twoX car0
            (L ⟨a, ha⟩ ⟨b, hb⟩) (L ⟨a, ha⟩ ⟨b, hb⟩) ek hzk
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (hsrc_ek ⟨a, ha⟩ ⟨b, hb⟩) (hsrc_ek ⟨a, ha⟩ ⟨b, hb⟩)
            (fun k hk => hs0 k (by omega)) (fun k hk => by simpa [car0, Nat.add_assoc] using hs0 (4 * B + k) (by omega))
          let e1 := runN (Wmg c) (addSubG B false cellSrc cellSrc twoX car0) ek
          have he1_src : ∀ p q : Fin (Mmg c), ∀ k < B, e1 (srcBase + mgCellOff c p.val q.val + k) = (toTC B (L p q)).testBit k := fun p q k hk => by
            have := mgCellOff_lt_TBYTES c p.isLt q.isLt
            dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; exact hsrc_ek p q k hk
          have h1 := addSubG_spec (W := Wmg c) (B := B) false
            (srcBase + mgCellOff c a j.val) (srcBase + mgCellOff c a (j.val + 1)) s01 car1
            (L ⟨a, ha⟩ j) (L ⟨a, ha⟩ ⟨j.val + 1, by omega⟩) e1
            (by dsimp only [e1]; rw [h0.2 0 (by omega) (by omega)]; exact hzk)
            (by have := mgCellOff_lt_TBYTES c ha j.isLt; omega)
            (by have := mgCellOff_lt_TBYTES c ha (show j.val + 1 < Mmg c by omega); omega)
            (by omega) (by omega) (by omega) (by omega)
            (by have := mgCellOff_lt_TBYTES c ha j.isLt; omega)
            (by have := mgCellOff_lt_TBYTES c ha (show j.val + 1 < Mmg c by omega); omega)
            (by have := mgCellOff_lt_TBYTES c ha j.isLt; omega)
            (by have := mgCellOff_lt_TBYTES c ha (show j.val + 1 < Mmg c by omega); omega)
            (by omega)
            (he1_src ⟨a, ha⟩ j) (he1_src ⟨a, ha⟩ ⟨j.val + 1, by omega⟩)
            (fun k hk => by dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; simpa [s01, Nat.add_assoc] using hs0 (B + k) (by omega))
            (fun k hk => by dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; simpa [car1, car0, Nat.add_assoc] using hs0 (4 * B + C + k) (by omega))
          let e2 := runN (Wmg c) (addSubG B false (srcBase + mgCellOff c a j.val) (srcBase + mgCellOff c a (j.val + 1)) s01 car1) e1
          have he2_src : ∀ p q : Fin (Mmg c), ∀ k < B, e2 (srcBase + mgCellOff c p.val q.val + k) = (toTC B (L p q)).testBit k := fun p q k hk => by
            have := mgCellOff_lt_TBYTES c p.isLt q.isLt
            dsimp only [e2, e1]; rw [h1.2 _ (by omega) (by omega)]; exact he1_src p q k hk
          have h2 := addSubG_spec (W := Wmg c) (B := B) false
            (srcBase + mgCellOff c a (j.val + 2)) (srcBase + mgCellOff c a (j.val + 3)) s23 car2
            (L ⟨a, ha⟩ ⟨j.val + 2, by omega⟩) (L ⟨a, ha⟩ ⟨j.val + 3, by omega⟩) e2
            (by dsimp only [e2]; rw [h1.2 0 (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 0 (by omega) (by omega)]; exact hzk)
            (by have := mgCellOff_lt_TBYTES c ha (show j.val + 2 < Mmg c by omega); omega)
            (by have := mgCellOff_lt_TBYTES c ha (show j.val + 3 < Mmg c by omega); omega)
            (by omega) (by omega) (by omega) (by omega)
            (by have := mgCellOff_lt_TBYTES c ha (show j.val + 2 < Mmg c by omega); omega)
            (by have := mgCellOff_lt_TBYTES c ha (show j.val + 3 < Mmg c by omega); omega)
            (by have := mgCellOff_lt_TBYTES c ha (show j.val + 2 < Mmg c by omega); omega)
            (by have := mgCellOff_lt_TBYTES c ha (show j.val + 3 < Mmg c by omega); omega)
            (by omega)
            (he2_src ⟨a, ha⟩ ⟨j.val + 2, by omega⟩) (he2_src ⟨a, ha⟩ ⟨j.val + 3, by omega⟩)
            (fun k hk => by dsimp only [e2]; rw [h1.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; simpa [s23, Nat.add_assoc] using hs0 (2 * B + k) (by omega))
            (fun k hk => by dsimp only [e2]; rw [h1.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; have hidx : car2 + k = sb + (4 * B + 2 * C + k) := (by dsimp [car2, car1, car0]; omega); rw [hidx]; exact hs0 (4 * B + 2 * C + k) (by omega))
          let e3 := runN (Wmg c) (addSubG B false (srcBase + mgCellOff c a (j.val + 2)) (srcBase + mgCellOff c a (j.val + 3)) s23 car2) e2
          have h3 := addSubG_spec (W := Wmg c) (B := B) false s01 s23 s0123 car3
            (L ⟨a, ha⟩ j + L ⟨a, ha⟩ ⟨j.val + 1, by omega⟩)
            (L ⟨a, ha⟩ ⟨j.val + 2, by omega⟩ + L ⟨a, ha⟩ ⟨j.val + 3, by omega⟩) e3
            (by dsimp only [e3]; rw [h2.2 0 (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 0 (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 0 (by omega) (by omega)]; exact hzk)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (fun k hk => by dsimp only [e3, e2, e1]; rw [h2.2 _ (by omega) (by omega)]; exact h1.1 k hk)
            (fun k hk => h2.1 k hk)
            (fun k hk => by dsimp only [e3]; rw [h2.2 _ (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; simpa [s0123, Nat.add_assoc] using hs0 (3 * B + k) (by omega))
            (fun k hk => by dsimp only [e3]; rw [h2.2 _ (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; have hidx : car3 + k = sb + (4 * B + 3 * C + k) := (by dsimp [car3, car2, car1, car0]; omega); rw [hidx]; exact hs0 (4 * B + 3 * C + k) (by omega))
          let e4 := runN (Wmg c) (addSubG B false s01 s23 s0123 car3) e3
          have h4 := addSubG_spec (W := Wmg c) (B := B) true twoX s0123 cellDst car4
            (L ⟨a, ha⟩ ⟨b, hb⟩ + L ⟨a, ha⟩ ⟨b, hb⟩)
            ((L ⟨a, ha⟩ j + L ⟨a, ha⟩ ⟨j.val + 1, by omega⟩) +
             (L ⟨a, ha⟩ ⟨j.val + 2, by omega⟩ + L ⟨a, ha⟩ ⟨j.val + 3, by omega⟩)) e4
            (by dsimp only [e4]; rw [h3.2 0 (by omega) (by omega)]; dsimp only [e3]; rw [h2.2 0 (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 0 (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 0 (by omega) (by omega)]; exact hzk)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (fun k hk => by dsimp only [e4]; rw [h3.2 _ (by omega) (by omega)]; dsimp only [e3]; rw [h2.2 _ (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 _ (by omega) (by omega)]; exact h0.1 k hk)
            (fun k hk => h3.1 k hk)
            (fun k hk => by dsimp only [e4]; rw [h3.2 _ (by omega) (by omega)]; dsimp only [e3]; rw [h2.2 _ (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; exact hd0 k hk)
            (fun k hk => by dsimp only [e4]; rw [h3.2 _ (by omega) (by omega)]; dsimp only [e3]; rw [h2.2 _ (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 _ (by omega) (by omega)]; have hidx : car4 + k = sb + (4 * B + 4 * C + k) := (by dsimp [car4, car3, car2, car1, car0]; omega); rw [hidx]; exact hs0 (4 * B + 4 * C + k) (by omega))
          refine ⟨fun k hk => ?_, fun i hid his => ?_⟩
          · have hk4 := h4.1 k hk
            simp only [↓reduceIte] at hk4
            have harith : (L ⟨a, ha⟩ ⟨b, hb⟩ + L ⟨a, ha⟩ ⟨b, hb⟩) -
                ((L ⟨a, ha⟩ j + L ⟨a, ha⟩ ⟨j.val + 1, by omega⟩) +
                 (L ⟨a, ha⟩ ⟨j.val + 2, by omega⟩ + L ⟨a, ha⟩ ⟨j.val + 3, by omega⟩)) =
                2 * L ⟨a, ha⟩ ⟨b, hb⟩ -
                (L ⟨a, ha⟩ j + L ⟨a, ha⟩ ⟨j.val + 1, by omega⟩ +
                 L ⟨a, ha⟩ ⟨j.val + 2, by omega⟩ + L ⟨a, ha⟩ ⟨j.val + 3, by omega⟩) := by omega
            rw [← harith]; exact hk4
          · rw [h4.2 i hid (by omega)]; dsimp only [e4]; rw [h3.2 i (by omega) (by omega)]; dsimp only [e3]; rw [h2.2 i (by omega) (by omega)]; dsimp only [e2]; rw [h1.2 i (by omega) (by omega)]; dsimp only [e1]; rw [h0.2 i (by omega) (by omega)]
        · simp only [hin, ↓reduceIte]
          have h0 := addSubG_spec (W := Wmg c) (B := B) false cellSrc cellSrc cellDst (sb + 4 * B)
            (L ⟨a, ha⟩ ⟨b, hb⟩) (L ⟨a, ha⟩ ⟨b, hb⟩) ek hzk
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (hsrc_ek ⟨a, ha⟩ ⟨b, hb⟩) (hsrc_ek ⟨a, ha⟩ ⟨b, hb⟩)
            hd0 (fun k hk => by simpa [Nat.add_assoc] using hs0 (4 * B + k) (by omega))
          refine ⟨fun k hk => ?_, fun i hid his => h0.2 i hid (by omega)⟩
          have hk0 := h0.1 k hk
          simp only [Bool.false_eq_true, ↓reduceIte] at hk0
          have h2m : L ⟨a, ha⟩ ⟨b, hb⟩ + L ⟨a, ha⟩ ⟨b, hb⟩ = 2 * L ⟨a, ha⟩ ⟨b, hb⟩ := by omega
          rw [← h2m]; exact hk0
      refine ⟨fun a0 b0 h0 k hk => ?_, fun a0 b0 h0 k hk => ?_, fun a0 b0 h0 k hk => ?_, fun i hid his => ?_⟩
      · by_cases heq : a0.val = a ∧ b0.val = b
        · have ha0 : a0 = ⟨a, ha⟩ := Fin.ext heq.1
          have hb0 : b0 = ⟨b, hb⟩ := Fin.ext heq.2
          subst ha0; subst hb0; exact hcell.1 k hk
        · have hne : a0.val ≠ a ∨ b0.val ≠ b := by omega
          have hdisjD := mgCellOff_disj c b0.isLt hb hne
          have := mgCellOff_lt_TBYTES c a0.isLt b0.isLt
          rw [hcell.2 _ (by dsimp [cellDst, B]; omega) (by omega)]
          exact hDone a0 b0 (by omega) k hk
      · have hne : a0.val ≠ a ∨ b0.val ≠ b := by omega
        have hdisjD := mgCellOff_disj c b0.isLt hb hne
        have := mgCellOff_lt_TBYTES c a0.isLt b0.isLt
        rw [hcell.2 _ (by omega) (by omega)]
        exact hTodoD a0 b0 (by omega) k hk
      · have hne : a0.val ≠ a ∨ b0.val ≠ b := by omega
        have hdisjS := mgScr_disj c b0.isLt hb hne
        have h1 : (a0.val * Mmg c + b0.val + 1) * PSCRmg c ≤ CELLSmg c * PSCRmg c :=
          Nat.mul_le_mul_right _ (mgCellIdx_lt c a0.isLt b0.isLt)
        rw [Nat.succ_mul] at h1
        rw [hcell.2 _ (by omega) (by omega)]
        exact hTodoS a0 b0 (by omega) k hk
      · rw [hcell.2 i (by omega) (by omega)]; exact hFrame i hid his)
    (fun a ek ha hInv => by
      rcases hInv with ⟨h1, h2, h3, h4⟩
      exact ⟨fun a0 b0 h => h1 a0 b0 (by have := b0.isLt; omega),
             fun a0 b0 h => h2 a0 b0 (by have := b0.isLt; omega),
             fun a0 b0 h => h3 a0 b0 (by have := b0.isLt; omega), h4⟩)
  exact ⟨fun a b => hres.1 a b (Or.inl a.isLt), hres.2.2.2⟩

private theorem mgPermSignStage_spec {n : Nat} (c : QuantumCircuit n)
    (t : Nat) (ht : t < Lmg c) (M : Fin (Mmg c) → Fin (Mmg c) → Int) (e : Env)
    (rowMap colMap : Fin (Mmg c) → Fin (Mmg c))
    (negFlag : Nat → Nat → Bool)
    (hZeroReg : ∀ k < Bmg c, e k = false)
    (heSrc : ∀ a b : Fin (Mmg c), ∀ k < Bmg c,
      e (mgTabBase c t + mgCellOff c a.val b.val + k) = (toTC (Bmg c) (M a b)).testBit k)
    (hZeroFresh : ∀ i, mgMidScr c t ≤ i → i < mgTabBase c (t + 1) + TBYTESmg c → e i = false)
    (cellNG : Nat → Nat → List NG)
    (hcellNG : ∀ a b (ha : a < Mmg c) (hb : b < Mmg c),
      cellNG a b =
        if negFlag a b then
          addSubG (Bmg c) true 0 (mgTabBase c t + mgCellOff c (rowMap ⟨a, ha⟩).val (colMap ⟨b, hb⟩).val)
            (mgTabBase c (t + 1) + mgCellOff c a b) (mgMidScr c t + (a * Mmg c + b) * PSCRmg c)
        else
          copyRegG (Bmg c) (mgTabBase c t + mgCellOff c (rowMap ⟨a, ha⟩).val (colMap ⟨b, hb⟩).val)
            (mgTabBase c (t + 1) + mgCellOff c a b)) :
    let e' := runN (Wmg c) ((List.range (Mmg c)).flatMap fun a => (List.range (Mmg c)).flatMap fun b => cellNG a b) e
    (∀ a b : Fin (Mmg c), ∀ k < Bmg c,
      e' (mgTabBase c (t + 1) + mgCellOff c a.val b.val + k) =
        (toTC (Bmg c) ((if negFlag a.val b.val then (-1 : Int) else 1) * M (rowMap a) (colMap b))).testBit k) ∧
    (∀ i, ¬(mgMidScr c t ≤ i ∧ i < mgTabBase c (t + 1) + TBYTESmg c) → e' i = e i) := by
  have hEnd_W : mgTabBase c (t + 1) + TBYTESmg c ≤ Wmg c := by
    have := mgTabBase_succ_le_OUT c ht; unfold Wmg Amg; omega
  have hMidScr_le : mgMidScr c t + CELLSmg c * PSCRmg c ≤ mgTabBase c (t + 1) := by
    rw [← mgTabBase_succ c t]; unfold mgOutScr mgMidBase; omega
  have hSrc_le : mgTabBase c t + TBYTESmg c = mgMidScr c t := rfl
  let Inv (a b : Nat) (ek : Env) : Prop :=
    (∀ a0 b0 : Fin (Mmg c), (a0.val < a ∨ (a0.val = a ∧ b0.val < b)) → ∀ k < Bmg c,
      ek (mgTabBase c (t + 1) + mgCellOff c a0.val b0.val + k) =
        (toTC (Bmg c) ((if negFlag a0.val b0.val then (-1 : Int) else 1) * M (rowMap a0) (colMap b0))).testBit k) ∧
    (∀ a0 b0 : Fin (Mmg c), ¬(a0.val < a ∨ (a0.val = a ∧ b0.val < b)) → ∀ k < Bmg c,
      ek (mgTabBase c (t + 1) + mgCellOff c a0.val b0.val + k) = false) ∧
    (∀ a0 b0 : Fin (Mmg c), ¬(a0.val < a ∨ (a0.val = a ∧ b0.val < b)) → ∀ k < PSCRmg c,
      ek (mgMidScr c t + (a0.val * Mmg c + b0.val) * PSCRmg c + k) = false) ∧
    (∀ i, ¬(mgMidScr c t ≤ i ∧ i < mgTabBase c (t + 1) + TBYTESmg c) → ek i = e i)
  have hInv0 : Inv 0 0 e := by
    refine ⟨fun _ _ h => by omega,
      fun a0 b0 _ k hk => hZeroFresh _ (by omega) (by have := mgCellOff_lt_TBYTES c a0.isLt b0.isLt; omega),
      fun a0 b0 _ k hk => hZeroFresh _ (by omega) (by
        have h1 : (a0.val * Mmg c + b0.val + 1) * PSCRmg c ≤ CELLSmg c * PSCRmg c :=
          Nat.mul_le_mul_right _ (mgCellIdx_lt c a0.isLt b0.isLt)
        rw [Nat.succ_mul] at h1; omega),
      fun _ _ => rfl⟩
  have hres := grid_loop_inv (W := Wmg c) (M := Mmg c) cellNG Inv e hInv0
    (fun a b ek ha hb hInv => by
      rcases hInv with ⟨hDone, hTodoD, hTodoS, hFrame⟩
      have hBpos : 0 < Bmg c := by unfold Bmg; omega
      have hzk : ek 0 = false := by
        rw [hFrame 0 (by unfold mgMidScr mgTabBase Bmg; omega)]
        exact hZeroReg 0 hBpos
      let B := Bmg c
      let cellSrc := mgTabBase c t + mgCellOff c (rowMap ⟨a, ha⟩).val (colMap ⟨b, hb⟩).val
      let cellDst := mgTabBase c (t + 1) + mgCellOff c a b
      let car := mgMidScr c t + (a * Mmg c + b) * PSCRmg c
      have hsrc_lt : cellSrc + B ≤ mgMidScr c t := by
        have := mgCellOff_lt_TBYTES c (rowMap ⟨a, ha⟩).isLt (colMap ⟨b, hb⟩).isLt
        dsimp [cellSrc, B]; omega
      have hdst_lt : cellDst + B ≤ mgTabBase c (t + 1) + TBYTESmg c := by
        have := mgCellOff_lt_TBYTES c ha hb; dsimp [cellDst, B]; omega
      have hcar_lt : car + PSCRmg c ≤ mgTabBase c (t + 1) := by
        have h1 : (a * Mmg c + b + 1) * PSCRmg c ≤ CELLSmg c * PSCRmg c :=
          Nat.mul_le_mul_right _ (mgCellIdx_lt c ha hb)
        rw [Nat.succ_mul] at h1; dsimp [car]; omega
      have hC_le : 4 * B + 1 ≤ PSCRmg c := by unfold PSCRmg Cmg; omega
      have hsrc_ek : ∀ k < B, ek (cellSrc + k) = (toTC B (M (rowMap ⟨a, ha⟩) (colMap ⟨b, hb⟩))).testBit k := fun k hk => by
        rw [hFrame _ (by omega)]; exact heSrc (rowMap ⟨a, ha⟩) (colMap ⟨b, hb⟩) k hk
      have hd0 : ∀ k < B, ek (cellDst + k) = false := hTodoD ⟨a, ha⟩ ⟨b, hb⟩ (by dsimp; omega)
      have hs0 : ∀ k < PSCRmg c, ek (car + k) = false := hTodoS ⟨a, ha⟩ ⟨b, hb⟩ (by dsimp; omega)
      have hcell :
          (∀ k < B, runN (Wmg c) (cellNG a b) ek (cellDst + k) =
            (toTC B ((if negFlag a b then (-1 : Int) else 1) * M (rowMap ⟨a, ha⟩) (colMap ⟨b, hb⟩))).testBit k) ∧
          (∀ i, ¬(cellDst ≤ i ∧ i < cellDst + B) → ¬(car ≤ i ∧ i < car + PSCRmg c) →
            runN (Wmg c) (cellNG a b) ek i = ek i) := by
        rw [hcellNG a b ha hb]
        by_cases hneg : negFlag a b = true
        · simp only [hneg, ↓reduceIte]
          have hsub := addSubG_spec (W := Wmg c) (B := B) true 0 cellSrc cellDst car
            0 (M (rowMap ⟨a, ha⟩) (colMap ⟨b, hb⟩)) ek hzk
            (by change 0 + Bmg c ≤ Wmg c; unfold Wmg Amg OUTmg mgTabBase; omega) (by omega) (by omega) (by unfold PSCRmg Cmg at hcar_lt; omega)
            (by dsimp [cellDst]; unfold mgTabBase Bmg; omega) (by dsimp [car]; unfold mgMidScr mgTabBase Bmg; omega)
            (by dsimp only [cellDst, B]; unfold mgTabBase; omega) (by omega)
            (by dsimp [car]; unfold mgMidScr mgTabBase Bmg; omega) (by omega) (by omega)
            (fun k hk => by
              rw [Nat.zero_add, hFrame k (by unfold mgMidScr mgTabBase; omega), hZeroReg k hk, toTC_zero]; simp)
            hsrc_ek hd0 (fun k hk => hs0 k (by unfold PSCRmg Cmg; omega))
          refine ⟨fun k hk => ?_, fun i hid his => hsub.2 i hid (by unfold PSCRmg Cmg at his; omega)⟩
          have hk0 := hsub.1 k hk
          simp only [↓reduceIte] at hk0
          have hm : (0 : Int) - M (rowMap ⟨a, ha⟩) (colMap ⟨b, hb⟩) = (-1 : Int) * M (rowMap ⟨a, ha⟩) (colMap ⟨b, hb⟩) := by omega
          rw [← hm]; exact hk0
        · have hnegF : negFlag a b = false := by cases h : negFlag a b <;> simp_all
          simp only [hnegF, Bool.false_eq_true, ↓reduceIte]
          have hcp := copyRegG_spec (W := Wmg c) (B := B) (src := cellSrc) (dst := cellDst) ek hzk
            (by omega) (by omega) (by dsimp [cellDst]; unfold mgTabBase Bmg; omega)
            (by omega) hd0
          refine ⟨fun k hk => ?_, fun i hid _ => hcp.2 i hid⟩
          rw [hcp.1 k hk, hsrc_ek k hk]; simp [Int.one_mul]
      refine ⟨fun a0 b0 h0 k hk => ?_, fun a0 b0 h0 k hk => ?_, fun a0 b0 h0 k hk => ?_, fun i hi => ?_⟩
      · by_cases heq : a0.val = a ∧ b0.val = b
        · have ha0 : a0 = ⟨a, ha⟩ := Fin.ext heq.1
          have hb0 : b0 = ⟨b, hb⟩ := Fin.ext heq.2
          subst ha0; subst hb0; exact hcell.1 k hk
        · have hne : a0.val ≠ a ∨ b0.val ≠ b := by omega
          have hdisjD := mgCellOff_disj c b0.isLt hb hne
          have := mgCellOff_lt_TBYTES c a0.isLt b0.isLt
          rw [hcell.2 _ (by dsimp [cellDst, B]; omega) (by omega)]
          exact hDone a0 b0 (by omega) k hk
      · have hne : a0.val ≠ a ∨ b0.val ≠ b := by omega
        have hdisjD := mgCellOff_disj c b0.isLt hb hne
        rw [hcell.2 _ (by omega) (by omega)]
        exact hTodoD a0 b0 (by omega) k hk
      · have hne : a0.val ≠ a ∨ b0.val ≠ b := by omega
        have hdisjS := mgScr_disj c b0.isLt hb hne
        have h1 : (a0.val * Mmg c + b0.val + 1) * PSCRmg c ≤ CELLSmg c * PSCRmg c :=
          Nat.mul_le_mul_right _ (mgCellIdx_lt c a0.isLt b0.isLt)
        rw [Nat.succ_mul] at h1
        rw [hcell.2 _ (by omega) (by omega)]
        exact hTodoS a0 b0 (by omega) k hk
      · rw [hcell.2 i (by omega) (by omega)]; exact hFrame i hi)
    (fun a ek ha hInv => by
      rcases hInv with ⟨h1, h2, h3, h4⟩
      exact ⟨fun a0 b0 h => h1 a0 b0 (by have := b0.isLt; omega),
             fun a0 b0 h => h2 a0 b0 (by have := b0.isLt; omega),
             fun a0 b0 h => h3 a0 b0 (by have := b0.isLt; omega), h4⟩)
  exact ⟨fun a b => hres.1 a b (Or.inl a.isLt), hres.2.2.2⟩

/-- Exact specification of mgOpStageNG. -/
theorem mgOpStageNG_spec {n : Nat} (c : QuantumCircuit n)
    (t : Nat) (ht : t < Lmg c) (op : MatchgateOp (Mmg c))
    (M : Fin (Mmg c) → Fin (Mmg c) → Int) (e : Env)
    (hZeroReg : ∀ k < Bmg c, e k = false)
    (heSrc : ∀ a b : Fin (Mmg c), ∀ k < Bmg c,
      e (mgTabBase c t + mgCellOff c a.val b.val + k) = (toTC (Bmg c) (M a b)).testBit k)
    (hZeroFresh : ∀ i, mgMidScr c t ≤ i → i < mgTabBase c (t + 1) + TBYTESmg c → e i = false) :
    let e' := runN (Wmg c) (mgOpStageNG c t op) e
    (∀ a b : Fin (Mmg c), ∀ k < Bmg c,
      e' (mgTabBase c (t + 1) + mgCellOff c a.val b.val + k) =
        (toTC (Bmg c) (stepCovMat op M a b)).testBit k) ∧
    (∀ i, ¬(mgMidScr c t ≤ i ∧ i < mgTabBase c (t + 1) + TBYTESmg c) → e' i = e i) := by
  cases op with
  | mgX j =>
    unfold mgOpStageNG; dsimp only
    have h := mgPermSignStage_spec c t ht M e id id
      (fun a b => decide (j.val < a) != decide (j.val ≤ b))
      hZeroReg heSrc hZeroFresh _ (fun a b _ _ => by dsimp [id])
    refine ⟨fun a b k hk => ?_, h.2⟩
    rw [h.1 a b k hk]
    congr 2; unfold stepCovMat
    by_cases h1 : j.val < a.val <;> by_cases h2 : j.val ≤ b.val <;> simp [h1, h2]
  | mgZ j =>
    unfold mgOpStageNG; dsimp only
    have h := mgPermSignStage_spec c t ht M e id id
      (fun a b => decide (a = j.val) != decide (b = j.val))
      hZeroReg heSrc hZeroFresh _ (fun a b _ _ => by dsimp [id])
    refine ⟨fun a b k hk => ?_, h.2⟩
    rw [h.1 a b k hk]
    congr 2; unfold stepCovMat
    by_cases h1 : a = j <;> by_cases h2 : b = j
    · subst h1; subst h2; simp
    · subst h1; have h2' : b.val ≠ a.val := fun he => h2 (Fin.ext he); simp [h2, h2']
    · subst h2; have h1' : a.val ≠ b.val := fun he => h1 (Fin.ext he); simp [h1, h1']
    · have h1' : a.val ≠ j.val := fun he => h1 (Fin.ext he)
      have h2' : b.val ≠ j.val := fun he => h2 (Fin.ext he)
      simp [h1, h2, h1', h2']
  | mgGHH j hj =>
    unfold mgOpStageNG; dsimp only
    let j1 : Fin (Mmg c) := ⟨j.val + 1, hj⟩
    have h := mgPermSignStage_spec c t ht M e (swap2 j j1) id
      (fun _ b => decide (b = j.val))
      hZeroReg heSrc hZeroFresh
      (fun a b => if b = j.val then addSubG (Bmg c) true 0 (mgTabBase c t + mgCellOff c (swap2Nat j.val (j.val + 1) a) b) (mgTabBase c (t + 1) + mgCellOff c a b) (mgMidScr c t + (a * Mmg c + b) * PSCRmg c) else copyRegG (Bmg c) (mgTabBase c t + mgCellOff c (swap2Nat j.val (j.val + 1) a) b) (mgTabBase c (t + 1) + mgCellOff c a b))
      (fun a b ha hb => by
        simp only [id, decide_eq_true_eq]
        rw [← swap2Nat_eq j j1 ⟨a, ha⟩])
    refine ⟨fun a b k hk => ?_, h.2⟩
    rw [h.1 a b k hk]
    congr 2; unfold stepCovMat
    by_cases hb : b = j
    · subst hb; simp [j1]
    · have hb' : b.val ≠ j.val := fun he => hb (Fin.ext he); simp [hb, hb', j1]
  | mgFSWAP j hj =>
    unfold mgOpStageNG; dsimp only
    let j1 : Fin (Mmg c) := ⟨j.val + 1, hj⟩
    have h := mgPermSignStage_spec c t ht M e (swap2 j j1) (swap2 j j1)
      (fun _ _ => false)
      hZeroReg heSrc hZeroFresh
      (fun a b => copyRegG (Bmg c) (mgTabBase c t + mgCellOff c (swap2Nat j.val (j.val + 1) a) (swap2Nat j.val (j.val + 1) b)) (mgTabBase c (t + 1) + mgCellOff c a b))
      (fun a b ha hb => by
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← swap2Nat_eq j j1 ⟨a, ha⟩, ← swap2Nat_eq j j1 ⟨b, hb⟩])
    refine ⟨fun a b k hk => ?_, h.2⟩
    rw [h.1 a b k hk]
    simp [stepCovMat, j1]
  | mgHouse4 j hj =>
    unfold mgOpStageNG
    rw [runN_append]
    have hEnd_W : mgTabBase c (t + 1) + TBYTESmg c ≤ Wmg c := by
      have := mgTabBase_succ_le_OUT c ht; unfold Wmg Amg; omega
    have hMid_le : mgMidBase c t + TBYTESmg c = mgOutScr c t := rfl
    have hOutScr_le : mgOutScr c t + CELLSmg c * PSCRmg c = mgTabBase c (t + 1) := mgTabBase_succ c t
    have hMidScr_le : mgMidScr c t + CELLSmg c * PSCRmg c = mgMidBase c t := rfl
    have hSrc_le : mgTabBase c t + TBYTESmg c = mgMidScr c t := rfl
    have hBpos : 0 < Bmg c := by unfold Bmg; omega
    have hz : e 0 = false := hZeroReg 0 hBpos
    have hL := mgHouse4LeftStage_spec c j hj (mgTabBase c t) (mgMidBase c t) (mgMidScr c t) M e hz
      (by omega) (by omega) (by omega)
      (by unfold mgMidBase mgMidScr mgTabBase Bmg; omega)
      (by unfold mgMidScr mgTabBase Bmg; omega)
      (by omega) (by omega) (by omega)
      heSrc
      (fun i h1 h2 => hZeroFresh i (by omega) (by omega))
      (fun i h1 h2 => hZeroFresh i (by omega) (by omega))
    let eMid := runN (Wmg c) ((List.range (Mmg c)).flatMap fun a => (List.range (Mmg c)).flatMap fun b =>
      mgHouse4LeftCellNG c j.val (mgTabBase c t) (mgMidBase c t) (mgMidScr c t) a b) e
    have hzMid : eMid 0 = false := by dsimp only [eMid]; rw [hL.2 0 (by unfold mgMidBase mgMidScr mgTabBase Bmg; omega) (by unfold mgMidScr mgTabBase Bmg; omega)]; exact hz
    have hR := mgHouse4RightStage_spec c j hj (mgMidBase c t) (mgTabBase c (t + 1)) (mgOutScr c t)
      (house4Left j hj.2 M) eMid hzMid
      (by omega) (by omega) (by omega)
      (by unfold mgTabBase Bmg; omega)
      (by unfold mgOutScr mgMidBase mgMidScr mgTabBase Bmg; omega)
      (by omega) (by omega) (by omega)
      hL.1
      (fun i h1 h2 => by dsimp only [eMid]; rw [hL.2 i (by omega) (by omega)]; exact hZeroFresh i (by omega) (by omega))
      (fun i h1 h2 => by dsimp only [eMid]; rw [hL.2 i (by omega) (by omega)]; exact hZeroFresh i (by omega) (by omega))
    refine ⟨fun a b k hk => ?_, fun i hi => ?_⟩
    · exact hR.1 a b k hk
    · rw [hR.2 i (by omega) (by omega)]; dsimp only [eMid]; rw [hL.2 i (by omega) (by omega)]

/-- Exact specification of mgAllOpsNG (frames outside [mgMidScr t, OUTmg c)). -/
theorem mgAllOpsNG_spec {n : Nat} (c : QuantumCircuit n) :
    ∀ (ops : List (MatchgateOp (Mmg c))) (t : Nat), t + ops.length ≤ Lmg c →
      ∀ (M : Fin (Mmg c) → Fin (Mmg c) → Int) (e : Env),
      (∀ k < Bmg c, e k = false) →
      (∀ a b : Fin (Mmg c), ∀ k < Bmg c,
        e (mgTabBase c t + mgCellOff c a.val b.val + k) = (toTC (Bmg c) (M a b)).testBit k) →
      (∀ i, mgMidScr c t ≤ i → i < OUTmg c → e i = false) →
      let e' := runN (Wmg c) (mgAllOpsNG c t ops) e
      (∀ a b : Fin (Mmg c), ∀ k < Bmg c,
        e' (mgTabBase c (t + ops.length) + mgCellOff c a.val b.val + k) =
          (toTC (Bmg c) (runCovMat ops M a b)).testBit k) ∧
      (∀ i, ¬(mgMidScr c t ≤ i ∧ i < OUTmg c) → e' i = e i) := by
  intro ops
  induction ops with
  | nil =>
    intro t _ M e _ heSrc _
    simp only [mgAllOpsNG, runN_nil, List.length_nil, Nat.add_zero, runCovMat, List.foldl_nil]
    exact ⟨heSrc, fun _ _ => trivial⟩
  | cons op rest ih =>
    intro t ht M e hZeroReg heSrc hZeroFresh
    simp only [List.length_cons] at ht
    simp only [mgAllOpsNG, runN_append, List.length_cons]
    change (∀ a b : Fin (Mmg c), ∀ k < Bmg c,
      runN (Wmg c) (mgAllOpsNG c (t + 1) rest) (runN (Wmg c) (mgOpStageNG c t op) e)
        (mgTabBase c (t + (rest.length + 1)) + mgCellOff c a.val b.val + k) =
        (toTC (Bmg c) (runCovMat rest (stepCovMat op M) a b)).testBit k) ∧ _
    have ht1 : t < Lmg c := by omega
    have hEnd_OUT : mgTabBase c (t + 1) + TBYTESmg c ≤ OUTmg c := mgTabBase_succ_le_OUT c ht1
    have hstep := mgOpStageNG_spec c t ht1 op M e hZeroReg heSrc
      (fun i h1 h2 => hZeroFresh i h1 (by omega))
    let e1 := runN (Wmg c) (mgOpStageNG c t op) e
    have hZeroReg1 : ∀ k < Bmg c, e1 k = false := fun k hk => by
      dsimp only [e1]; rw [hstep.2 k (by unfold mgMidScr mgTabBase; omega)]; exact hZeroReg k hk
    have hZeroFresh1 : ∀ i, mgMidScr c (t + 1) ≤ i → i < OUTmg c → e1 i = false := fun i h1 h2 => by
      have hge : mgTabBase c (t + 1) + TBYTESmg c = mgMidScr c (t + 1) := rfl
      dsimp only [e1]; rw [hstep.2 i (by omega)]; exact hZeroFresh i (by
        have : mgMidScr c t ≤ mgTabBase c (t + 1) := by
          rw [← mgTabBase_succ c t]; unfold mgOutScr mgMidBase; omega
        omega) h2
    have hrest := ih (t + 1) (by omega) (stepCovMat op M) e1 hZeroReg1 hstep.1 hZeroFresh1
    have hidx : t + 1 + rest.length = t + (rest.length + 1) := by omega
    rw [hidx] at hrest
    refine ⟨hrest.1, fun i hi => ?_⟩
    have hge : mgMidScr c t ≤ mgMidScr c (t + 1) := by
      unfold mgMidScr
      have : mgTabBase c t ≤ mgTabBase c (t + 1) := by
        unfold mgTabBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ t)) _
      omega
    rw [hrest.2 i (by omega)]; dsimp only [e1]; rw [hstep.2 i (by omega)]

private theorem opsHouse4Count_le_length {m : Nat} (ops : List (MatchgateOp m)) :
    opsHouse4Count ops ≤ ops.length := by
  induction ops with
  | nil => simp [opsHouse4Count]
  | cons op r ih =>
    simp only [opsHouse4Count, List.length_cons]
    cases op <;> simp [opIsHouse4] <;> omega

/-- **EXACT COMPILER CORRECTNESS.** -/
theorem compileMatchgate_correct {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    evalClassical (compileMatchgate c) x = matchgateSimAccept c (parseMatchgate c.gates) x := by
  let ops := parseMatchgate c.gates
  have hTle : ops.length ≤ Lmg c := parseMatchgate_length_le c.gates
  have hrun : evalClassical (compileMatchgate c) x =
      runN (Wmg c) (compileMatchgateNG c) (envOf (x.padZeros (Amg c))) (OUTmg c) := by
    unfold evalClassical compileMatchgate
    have hbr := envOf_bridge (W := Wmg c) (compileMatchgateNG c) (x.padZeros (Amg c))
    have hout : OUTmg c < Wmg c := by unfold Wmg Amg; omega
    have h1 := congrFun hbr (OUTmg c)
    simp only [envOf, dite_eq_left hout] at h1
    exact h1
  rw [hrun]
  unfold compileMatchgateNG
  rw [runN_append, runN_append]
  let e0 := envOf (x.padZeros (Amg c))
  have hZeroAnc : ∀ i < Amg c, e0 i = false := fun i hi => by
    dsimp [e0]; unfold envOf
    simp only [show i < n + Amg c by omega, ↓reduceDIte]
    rw [padZeros_get_eq]; simp [hi]
  have hIn : ∀ j (hj : j < n), e0 (Amg c + j) = x.get ⟨j, hj⟩ := fun j hj => by
    dsimp [e0]; unfold envOf
    simp only [show Amg c + j < n + Amg c by omega, ↓reduceDIte]
    rw [padZeros_get_eq]
    have hnot : ¬ (Amg c + j < Amg c) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  have hInit := mgInitStageNG_spec c x e0 hZeroAnc hIn
  let e1 := runN (Wmg c) (mgInitStageNG c) e0
  have hZeroReg1 : ∀ k < Bmg c, e1 k = false := fun k hk => by
    dsimp only [e1]; rw [hInit.2 k (by unfold mgTabBase; omega)]
    exact hZeroAnc k (by unfold Amg OUTmg mgTabBase; omega)
  have hZeroFresh1 : ∀ i, mgMidScr c 0 ≤ i → i < OUTmg c → e1 i = false := fun i h1 h2 => by
    have : mgTabBase c 0 + TBYTESmg c = mgMidScr c 0 := rfl
    dsimp only [e1]; rw [hInit.2 i (by omega)]; exact hZeroAnc i (by unfold Amg; omega)
  have hAll := mgAllOpsNG_spec c ops 0 (by rw [Nat.zero_add]; exact hTle)
    (initCovMat (Mmg c) (x.padZeros c.ancillas)) e1 hZeroReg1 hInit.1 hZeroFresh1
  let e2 := runN (Wmg c) (mgAllOpsNG c 0 ops) e1
  have hz2 : e2 0 = false := by
    dsimp only [e2]; rw [hAll.2 0 (by unfold mgMidScr mgTabBase Bmg; omega)]
    exact hZeroReg1 0 (by unfold Bmg; omega)
  have hout0 : e2 (OUTmg c) = false := by
    dsimp only [e2]; rw [hAll.2 (OUTmg c) (by omega)]; dsimp only [e1]; rw [hInit.2 (OUTmg c) (by have := mgTabBase_le_OUT c (Nat.zero_le (Lmg c)); omega)]
    exact hZeroAnc (OUTmg c) (by unfold Amg; omega)
  let srcBit := mgTabBase c ops.length + mgCellOff c c.output.val c.output.val + (Bmg c - 1)
  have hsrc_lt_OUT : srcBit < OUTmg c := by
    have h1 := mgTabBase_le_OUT c hTle
    have h2 := mgCellOff_lt_TBYTES c c.output.isLt c.output.isLt
    have hB : 1 ≤ Bmg c := by unfold Bmg; omega
    dsimp only [srcBit]; omega
  have hOUT_lt_W : OUTmg c < Wmg c := by unfold Wmg Amg; omega
  have hOUT_pos : 0 < OUTmg c := by unfold OUTmg mgTabBase Bmg; omega
  change runN (Wmg c) (copyG srcBit (OUTmg c)) e2 (OUTmg c) = _
  rw [copyG_run (W := Wmg c) e2 hz2 (by omega) hOUT_lt_W (by omega) hOUT_pos]
  simp only [↓reduceIte, hout0, Bool.false_bne]
  have hbit := hAll.1 c.output c.output (Bmg c - 1) (by unfold Bmg; omega)
  simp only [Nat.zero_add] at hbit
  change e2 srcBit = matchgateSimAccept c ops x
  dsimp only [e2, srcBit]; exact hbit.trans (by
    unfold matchgateSimAccept matchgateDiag
    have hmag : (runCovMat ops (initCovMat (Mmg c) (x.padZeros c.ancillas)) c.output c.output).natAbs < 2 ^ (Bmg c - 1) := by
      have h1 := runCovMat_init_natAbs_le ops (x.padZeros c.ancillas) c.output c.output
      have h2 : opsHouse4Count ops ≤ Lmg c := Nat.le_trans (opsHouse4Count_le_length ops) hTle
      have h64 : 64 ^ opsHouse4Count ops = 2 ^ (6 * opsHouse4Count ops) := by
        have : (64 : Nat) = 2 ^ 6 := by decide
        rw [this, ← Nat.pow_mul]
      rw [h64] at h1
      have hlt : 2 ^ (6 * opsHouse4Count ops) < 2 ^ (Bmg c - 1) := by
        apply Nat.pow_lt_pow_right (by decide)
        unfold Bmg; omega
      exact Nat.lt_of_le_of_lt h1 hlt
    exact toTC_signBit (by unfold Bmg; omega) _ hmag)

/-! ### Polynomial Size Bound: compileMatchgate_size_poly -/

private theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (K : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ K) : (l.flatMap f).length ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Nat.succ_mul]; omega

theorem mgOpStageNG_length_le {n : Nat} (c : QuantumCircuit n) (t : Nat) (op : MatchgateOp (Mmg c)) :
    (mgOpStageNG c t op).length ≤ CELLSmg c * (200 * Bmg c + 10) := by
  have hB : 1 ≤ Bmg c := by unfold Bmg; omega
  have h2d : ∀ (f : Nat → Nat → List NG) (K : Nat),
      (∀ a b, (f a b).length ≤ K) →
      (((List.range (Mmg c)).flatMap fun a => (List.range (Mmg c)).flatMap fun b => f a b).length) ≤ CELLSmg c * K := by
    intro f K hf
    calc (((List.range (Mmg c)).flatMap fun a => (List.range (Mmg c)).flatMap fun b => f a b).length)
        ≤ (List.range (Mmg c)).length * (Mmg c * K) := by
          apply flatMap_length_le
          intro a _
          have h1 := flatMap_length_le (List.range (Mmg c)) (f a) K (fun b _ => hf a b)
          simpa [List.length_range] using h1
      _ = CELLSmg c * K := by rw [List.length_range, ← Nat.mul_assoc]; rfl
  cases op with
  | mgX j =>
    apply Nat.le_trans (h2d _ (19 * Bmg c + 1) (fun a b => by
      dsimp only
      cases (decide (j.val < a) != decide (j.val ≤ b))
      · simp only [Bool.false_eq_true, ↓reduceIte, copyRegG_length]; omega
      · simp only [↓reduceIte]; exact addSubG_length (Bmg c) true _ _ _ _))
    exact Nat.mul_le_mul_left _ (by omega)
  | mgZ j =>
    apply Nat.le_trans (h2d _ (19 * Bmg c + 1) (fun a b => by
      dsimp only
      cases (decide (a = j.val) != decide (b = j.val))
      · simp only [Bool.false_eq_true, ↓reduceIte, copyRegG_length]; omega
      · simp only [↓reduceIte]; exact addSubG_length (Bmg c) true _ _ _ _))
    exact Nat.mul_le_mul_left _ (by omega)
  | mgGHH j _ =>
    apply Nat.le_trans (h2d _ (19 * Bmg c + 1) (fun a b => by
      dsimp only
      by_cases h : b = j.val
      · simp only [h, ↓reduceIte]; exact addSubG_length (Bmg c) true _ _ _ _
      · simp only [h, ↓reduceIte, copyRegG_length]; omega))
    exact Nat.mul_le_mul_left _ (by omega)
  | mgFSWAP j _ =>
    apply Nat.le_trans (h2d _ (2 * Bmg c) (fun a b => by dsimp only; rw [copyRegG_length]; exact Nat.le_refl _))
    exact Nat.mul_le_mul_left _ (by omega)
  | mgHouse4 j _ =>
    unfold mgOpStageNG
    rw [List.length_append]
    have hcellL : ∀ a b, (mgHouse4LeftCellNG c j.val (mgTabBase c t) (mgMidBase c t) (mgMidScr c t) a b).length ≤ 100 * Bmg c + 5 := by
      intro a b; unfold mgHouse4LeftCellNG
      by_cases h : j.val ≤ a ∧ a ≤ j.val + 3
      · simp only [h, and_self, ↓reduceIte, List.length_append]
        have h0 := addSubG_length (Bmg c) false (mgTabBase c t + mgCellOff c a b) (mgTabBase c t + mgCellOff c a b)
          (mgMidScr c t + (a * Mmg c + b) * PSCRmg c) (mgMidScr c t + (a * Mmg c + b) * PSCRmg c + 4 * Bmg c)
        have h1 := addSubG_length (Bmg c) false (mgTabBase c t + mgCellOff c j.val b) (mgTabBase c t + mgCellOff c (j.val + 1) b)
          (mgMidScr c t + (a * Mmg c + b) * PSCRmg c + Bmg c) (mgMidScr c t + (a * Mmg c + b) * PSCRmg c + 4 * Bmg c + Cmg c)
        have h2 := addSubG_length (Bmg c) false (mgTabBase c t + mgCellOff c (j.val + 2) b) (mgTabBase c t + mgCellOff c (j.val + 3) b)
          (mgMidScr c t + (a * Mmg c + b) * PSCRmg c + 2 * Bmg c) (mgMidScr c t + (a * Mmg c + b) * PSCRmg c + 4 * Bmg c + Cmg c + Cmg c)
        have h3 := addSubG_length (Bmg c) false (mgMidScr c t + (a * Mmg c + b) * PSCRmg c + Bmg c) (mgMidScr c t + (a * Mmg c + b) * PSCRmg c + 2 * Bmg c)
          (mgMidScr c t + (a * Mmg c + b) * PSCRmg c + 3 * Bmg c) (mgMidScr c t + (a * Mmg c + b) * PSCRmg c + 4 * Bmg c + Cmg c + Cmg c + Cmg c)
        have h4 := addSubG_length (Bmg c) true (mgMidScr c t + (a * Mmg c + b) * PSCRmg c) (mgMidScr c t + (a * Mmg c + b) * PSCRmg c + 3 * Bmg c)
          (mgMidBase c t + mgCellOff c a b) (mgMidScr c t + (a * Mmg c + b) * PSCRmg c + 4 * Bmg c + Cmg c + Cmg c + Cmg c + Cmg c)
        omega
      · simp only [h, ↓reduceIte]
        have h0 := addSubG_length (Bmg c) false (mgTabBase c t + mgCellOff c a b) (mgTabBase c t + mgCellOff c a b)
          (mgMidBase c t + mgCellOff c a b) (mgMidScr c t + (a * Mmg c + b) * PSCRmg c + 4 * Bmg c)
        omega
    have hcellR : ∀ a b, (mgHouse4RightCellNG c j.val (mgMidBase c t) (mgTabBase c (t + 1)) (mgOutScr c t) a b).length ≤ 100 * Bmg c + 5 := by
      intro a b; unfold mgHouse4RightCellNG
      by_cases h : j.val ≤ b ∧ b ≤ j.val + 3
      · simp only [h, and_self, ↓reduceIte, List.length_append]
        have h0 := addSubG_length (Bmg c) false (mgMidBase c t + mgCellOff c a b) (mgMidBase c t + mgCellOff c a b)
          (mgOutScr c t + (a * Mmg c + b) * PSCRmg c) (mgOutScr c t + (a * Mmg c + b) * PSCRmg c + 4 * Bmg c)
        have h1 := addSubG_length (Bmg c) false (mgMidBase c t + mgCellOff c a j.val) (mgMidBase c t + mgCellOff c a (j.val + 1))
          (mgOutScr c t + (a * Mmg c + b) * PSCRmg c + Bmg c) (mgOutScr c t + (a * Mmg c + b) * PSCRmg c + 4 * Bmg c + Cmg c)
        have h2 := addSubG_length (Bmg c) false (mgMidBase c t + mgCellOff c a (j.val + 2)) (mgMidBase c t + mgCellOff c a (j.val + 3))
          (mgOutScr c t + (a * Mmg c + b) * PSCRmg c + 2 * Bmg c) (mgOutScr c t + (a * Mmg c + b) * PSCRmg c + 4 * Bmg c + Cmg c + Cmg c)
        have h3 := addSubG_length (Bmg c) false (mgOutScr c t + (a * Mmg c + b) * PSCRmg c + Bmg c) (mgOutScr c t + (a * Mmg c + b) * PSCRmg c + 2 * Bmg c)
          (mgOutScr c t + (a * Mmg c + b) * PSCRmg c + 3 * Bmg c) (mgOutScr c t + (a * Mmg c + b) * PSCRmg c + 4 * Bmg c + Cmg c + Cmg c + Cmg c)
        have h4 := addSubG_length (Bmg c) true (mgOutScr c t + (a * Mmg c + b) * PSCRmg c) (mgOutScr c t + (a * Mmg c + b) * PSCRmg c + 3 * Bmg c)
          (mgTabBase c (t + 1) + mgCellOff c a b) (mgOutScr c t + (a * Mmg c + b) * PSCRmg c + 4 * Bmg c + Cmg c + Cmg c + Cmg c + Cmg c)
        omega
      · simp only [h, ↓reduceIte]
        have h0 := addSubG_length (Bmg c) false (mgMidBase c t + mgCellOff c a b) (mgMidBase c t + mgCellOff c a b)
          (mgTabBase c (t + 1) + mgCellOff c a b) (mgOutScr c t + (a * Mmg c + b) * PSCRmg c + 4 * Bmg c)
        omega
    have hL := h2d _ (100 * Bmg c + 5) hcellL
    have hR := h2d _ (100 * Bmg c + 5) hcellR
    have hsum := Nat.add_le_add hL hR
    rw [← Nat.mul_add] at hsum
    exact Nat.le_trans hsum (Nat.mul_le_mul_left _ (by omega))

theorem compileMatchgateNG_length_le {n : Nat} (c : QuantumCircuit n) :
    (compileMatchgateNG c).length ≤
      CELLSmg c * (2 * Bmg c + 1) + Lmg c * (CELLSmg c * (200 * Bmg c + 10)) + 2 := by
  unfold compileMatchgateNG; dsimp only
  rw [List.length_append, List.length_append]
  have hInit : (mgInitStageNG c).length ≤ CELLSmg c * (2 * Bmg c + 1) := by
    unfold mgInitStageNG
    have hcell : ∀ a b, (mgInitCellNG c a b).length ≤ 2 * Bmg c + 1 := by
      intro a b; unfold mgInitCellNG
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, List.length_append, notG, List.length_cons, List.length_nil]
        by_cases hanc : b < c.ancillas
        · simp [hanc]
        · simp only [hanc, ↓reduceIte]
          have hfm := flatMap_length_le (List.range (Bmg c - 1))
            (fun k => copyG (Amg c + (b - c.ancillas)) (mgTabBase c 0 + mgCellOff c b b + (k + 1))) 2
            (fun _ _ => by simp [copyG])
          rw [List.length_range] at hfm; omega
      · simp [hab]
    have h1 := flatMap_length_le (List.range (Mmg c))
      (fun a => (List.range (Mmg c)).flatMap fun b => mgInitCellNG c a b)
      (Mmg c * (2 * Bmg c + 1))
      (fun a _ => by
        have h2 := flatMap_length_le (List.range (Mmg c)) (fun b => mgInitCellNG c a b) (2 * Bmg c + 1) (fun b _ => hcell a b)
        rw [List.length_range] at h2; exact h2)
    rw [List.length_range, ← Nat.mul_assoc] at h1
    exact h1
  have hAll : ∀ (ops : List (MatchgateOp (Mmg c))) (t : Nat),
      (mgAllOpsNG c t ops).length ≤ ops.length * (CELLSmg c * (200 * Bmg c + 10)) := by
    intro ops; induction ops with
    | nil => intro t; simp [mgAllOpsNG]
    | cons op r ih =>
      intro t
      simp only [mgAllOpsNG, List.length_append, List.length_cons]
      have h1 := mgOpStageNG_length_le c t op
      have h2 := ih (t + 1)
      rw [Nat.succ_mul]; omega
  have hOps := Nat.le_trans (hAll (parseMatchgate c.gates) 0)
    (Nat.mul_le_mul_right _ (parseMatchgate_length_le c.gates))
  have hFin : (mgFinalNG c (parseMatchgate c.gates).length).length = 2 := rfl
  exact Nat.add_le_add (Nat.add_le_add hInit hOps) (Nat.le_of_eq hFin)

/-- **POLYNOMIAL SIZE BOUND.**
    compileMatchgate preserves polynomial ancilla and gate counts on every polynomial-size
    quantum circuit family. -/
theorem compileMatchgate_size_poly (f : QuantumFamily)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PolyBounded (fun n => (compileMatchgate (f n)).ancillas) ∧
    PolyBounded (fun n => (compileMatchgate (f n)).gates.length) := by
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hM : PolyBounded (fun n => Mmg (f n)) := PolyBounded.add hn hAnc
  have hL : PolyBounded (fun n => Lmg (f n)) := hGates
  have hB : PolyBounded (fun n => Bmg (f n)) :=
    PolyBounded.add (PolyBounded.scale 6 hL) (PolyBounded.const 5)
  have hC : PolyBounded (fun n => Cmg (f n)) :=
    PolyBounded.add (PolyBounded.scale 4 hB) (PolyBounded.const 1)
  have hCELLS : PolyBounded (fun n => CELLSmg (f n)) := PolyBounded.mul hM hM
  have hTBYTES : PolyBounded (fun n => TBYTESmg (f n)) := PolyBounded.mul hCELLS hB
  have hPSCR : PolyBounded (fun n => PSCRmg (f n)) :=
    PolyBounded.add (PolyBounded.scale 4 hB) (PolyBounded.scale 5 hC)
  have hSTRIDE : PolyBounded (fun n => STRIDEmg (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add hTBYTES (PolyBounded.mul hCELLS hPSCR)) hTBYTES)
      (PolyBounded.mul hCELLS hPSCR)
  have hA : PolyBounded (fun n => Amg (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add hB (PolyBounded.mul hL hSTRIDE)) hTBYTES)
      (PolyBounded.const 1)
  refine ⟨hA, ?_⟩
  have hNG : PolyBounded (fun n => (compileMatchgateNG (f n)).length) :=
    PolyBounded.mono (fun n => compileMatchgateNG_length_le (f n))
      (PolyBounded.add
        (PolyBounded.add
          (PolyBounded.mul hCELLS (PolyBounded.add (PolyBounded.scale 2 hB) (PolyBounded.const 1)))
          (PolyBounded.mul hL (PolyBounded.mul hCELLS (PolyBounded.add (PolyBounded.scale 200 hB) (PolyBounded.const 10)))))
        (PolyBounded.const 2))
  exact PolyBounded.mono (fun n => List.length_filterMap_le _ _) hNG



/-! ## 3. P-Uniform `RM.Stmt NR` Emitter for `compileMatchgate` -/

section MatchgateEmitter

open RM CliffordUniform LogToffoliUniform CutwidthUniform

/-- Global layout register state for `compileMatchgate`. -/
def MGG {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  fun r =>
    match r.val with
    | 0 => n
    | 1 => c.ancillas
    | 2 => c.output.val
    | 4 => Mmg c
    | 5 => Lmg c
    | 6 => Bmg c
    | 7 => Cmg c
    | 10 => CELLSmg c
    | 11 => TBYTESmg c
    | 12 => STRIDEmg c
    | 13 => Amg c
    | 14 => Wmg c
    | 15 => OUTmg c
    | 17 => PSCRmg c
    | _ => 0

private theorem MGG_hi {n : Nat} (c : QuantumCircuit n) (r : Rg) (h : 18 ≤ r.val) : MGG c r = 0 := by
  unfold MGG
  rcases r with ⟨v, hv⟩
  dsimp only at h ⊢
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => omega
  | _ + 18 => rfl

private theorem MGG_clean {n : Nat} (c : QuantumCircuit n) : Clean (MGG c) :=
  fun s hs => MGG_hi c s (by revert s; decide)

@[simp] private theorem MGG_N {n : Nat} (c : QuantumCircuit n) : MGG c rN = n := rfl
@[simp] private theorem MGG_ANC {n : Nat} (c : QuantumCircuit n) : MGG c rANC = c.ancillas := rfl
@[simp] private theorem MGG_OQ {n : Nat} (c : QuantumCircuit n) : MGG c rOQ = c.output.val := rfl
@[simp] private theorem MGG_M {n : Nat} (c : QuantumCircuit n) : MGG c rM = Mmg c := rfl
@[simp] private theorem MGG_L {n : Nat} (c : QuantumCircuit n) : MGG c cwL = Lmg c := rfl
@[simp] private theorem MGG_B {n : Nat} (c : QuantumCircuit n) : MGG c cwB = Bmg c := rfl
@[simp] private theorem MGG_C {n : Nat} (c : QuantumCircuit n) : MGG c cwC = Cmg c := rfl
@[simp] private theorem MGG_CELLS {n : Nat} (c : QuantumCircuit n) : MGG c cwCELLS = CELLSmg c := rfl
@[simp] private theorem MGG_TBYTES {n : Nat} (c : QuantumCircuit n) : MGG c cwTBYTES = TBYTESmg c := rfl
@[simp] private theorem MGG_STRIDE {n : Nat} (c : QuantumCircuit n) : MGG c cwSTRIDE = STRIDEmg c := rfl
@[simp] private theorem MGG_A {n : Nat} (c : QuantumCircuit n) : MGG c cwA = Amg c := rfl
@[simp] private theorem MGG_W {n : Nat} (c : QuantumCircuit n) : MGG c rW = Wmg c := rfl
@[simp] private theorem MGG_OUT {n : Nat} (c : QuantumCircuit n) : MGG c cwOUT = OUTmg c := rfl
@[simp] private theorem MGG_PSCR {n : Nat} (c : QuantumCircuit n) : MGG c cwGSCR = PSCRmg c := rfl

private theorem MGG_le {n : Nat} (c : QuantumCircuit n) (r : Rg) :
    MGG c r ≤ 60 * (n + c.ancillas + Amg c + c.gates.length + 10) := by
  have hB : Bmg c ≤ Amg c := by unfold Amg OUTmg mgTabBase; omega
  have hC : Cmg c ≤ 4 * Bmg c + 1 := by unfold Cmg; omega
  have hPSCR : PSCRmg c ≤ 24 * Bmg c + 5 := by unfold PSCRmg Cmg; omega
  have hTB : TBYTESmg c ≤ Amg c := by unfold Amg OUTmg mgTabBase; omega
  have hCL : CELLSmg c ≤ TBYTESmg c := by
    unfold TBYTESmg
    have hB1 : 1 ≤ Bmg c := by unfold Bmg; omega
    calc CELLSmg c = CELLSmg c * 1 := (Nat.mul_one _).symm
      _ ≤ CELLSmg c * Bmg c := Nat.mul_le_mul_left _ hB1
  have hM : Mmg c = n + c.ancillas := rfl
  have hL : Lmg c = c.gates.length := rfl
  have hO : c.output.val < Mmg c := c.output.isLt
  have hOUT : OUTmg c ≤ Amg c := by unfold Amg; omega
  have hW : Wmg c = n + Amg c := by unfold Wmg; omega
  have hSTR : STRIDEmg c ≤ 52 * Amg c + 100 := by
    by_cases hL0 : Lmg c = 0
    · have hBeq : Bmg c = 5 := by unfold Bmg; omega
      have hPeq : PSCRmg c = 125 := by unfold PSCRmg Cmg; omega
      have hTBeq : TBYTESmg c = CELLSmg c * 5 := by unfold TBYTESmg; rw [hBeq]
      unfold STRIDEmg; rw [hPeq]; omega
    · unfold Amg OUTmg mgTabBase
      have : 1 * STRIDEmg c ≤ Lmg c * STRIDEmg c := Nat.mul_le_mul_right _ (by omega)
      omega
  rcases r with ⟨v, hv⟩
  unfold MGG
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => simp only; omega
  | _ + 18 => simp only; omega

/-- Phase 1A: read `ancillas`, `output`, compute `M`, and count `L = c.gates.length`. -/
def mgReadHdr : Stmt NR :=
  .seq (readN rANC)
    (.seq (readN rOQ)
      (.seq (setE rM (.add (.reg rN) (.reg rANC)))
        (scan (.inc cwL) (.inc cwL) (.inc cwL) (.inc cwL))))

private def mgBase0 {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rM (Mmg c)) cwL (Lmg c)

private theorem mgReadHdr_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w mgReadHdr (init0 n) 0 (mgBase0 c) w.length (cb B 6000 3) [] := by
  intro w
  have hc0 : Clean (init0 n) := fun s hs => by
    unfold init0
    have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
    simp [this]
  have hz0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have h1 := readN_spec (w := w) B rANC (by decide) (init0 n) hc0 (hz0 rANC (by decide)) []
    (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) c.ancillas
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by omega)
  let p1 := (encodeNat c.ancillas ++ [OutSym.sep]).length
  rw [show ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 = p1 by simp [p1]] at h1
  let ρ1 := setR (init0 n) rANC c.ancillas
  have hc1 : Clean ρ1 := hc0.setR rANC (by decide) _
  have h2 := readN_spec (w := w) B rOQ (by decide) ρ1 hc1
    (by simp (disch := decide) only [ρ1, setR_other]; exact hz0 rOQ (by decide))
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by have := c.output.isLt; omega)
  let ph := (encodeHeader c.ancillas c.output.val).length
  rw [show p1 + (encodeNat c.output.val).length + 1 = ph by simp [ph, p1, encodeHeader]; omega] at h2
  let ρ2 := setR ρ1 rOQ c.output.val
  have hc2 : Clean ρ2 := hc1.setR rOQ (by decide) _
  have h3 := setE_to (w := w) B rM (by decide) (.add (.reg rN) (.reg rANC)) (by decide) ρ2 ph hc2
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, setR_other, setR_same]; unfold init0; simp; omega)
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rM (by decide))
    (Mmg c) (by simp (disch := decide) only [Ex.eval, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  let ρ3 := setR ρ2 rM (Mmg c)
  have hc3 : Clean ρ3 := hc2.setR rM (by decide) _
  let St : Nat → Regs NR := fun k => setR ρ3 cwL k
  let nx : QGate (n + c.ancillas) → Nat → Nat := fun _ k => k + 1
  have hFold : ∀ (gs : List (QGate (n + c.ancillas))) (k : Nat),
      scanFold nx gs k = k + gs.length := by
    intro gs; induction gs with
    | nil => intro k; simp [scanFold]
    | cons _ rest ih => intro k; simp [scanFold, nx, ih]; omega
  have hStC : ∀ k, Clean (St k) := fun k => hc3.setR _ (by decide) _
  have hSt0 : ∀ k, St k rFL = 0 ∧ St k rG1 = 0 ∧ St k rG2 = 0 ∧ St k rG3 = 0 := fun k =>
    ⟨by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rFL (by decide),
     by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rG1 (by decide),
     by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rG2 (by decide),
     by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rG3 (by decide)⟩
  have hScan := scan_spec (w := w) (m := n + c.ancillas) B 10 2 (by decide)
    (.inc cwL) (.inc cwL) (.inc cwL) (.inc cwL)
    St nx (fun _ _ => []) hStC hSt0 (by omega) (fun _ _ => True)
    (fun _ _ _ _ => trivial)
    (fun _ k a p _ => by
      let τ := setR (setR (St k) rFL 1) rG3 a.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) = setR (setR (St (nx (.x a) k)) rFL 1) rG3 a.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ hf, setR_other _ _ hl]
      rw [hEq] at h; exact h.mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega))
    (fun _ k a b hne p _ => by
      let τ := setR (setR (setR (St k) rFL 1) rG1 a.val) rG3 b.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) = setR (setR (setR (St (nx (.cnot a b hne) k)) rFL 1) rG1 a.val) rG3 b.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h1 : u = rG1; · subst h1; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ h1, setR_other _ _ hf, setR_other _ _ hl]
      rw [hEq] at h; exact h.mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega))
    (fun _ k a b d h12 h13 p _ => by
      let τ := setR (setR (setR (setR (St k) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) = setR (setR (setR (setR (St (nx (.toffoli a b d h12 h13) k)) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h2 : u = rG2; · subst h2; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h1 : u = rG1; · subst h1; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ hf, setR_other _ _ hl]
      rw [hEq] at h; exact h.mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega))
    (fun _ k a p _ => by
      let τ := setR (setR (St k) rFL 1) rG3 a.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) = setR (setR (St (nx (.h a) k)) rFL 1) rG3 a.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ hf, setR_other _ _ hl]
      rw [hEq] at h; exact h.mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega))
    c.gates 0 (encodeHeader c.ancillas c.output.val)
    (by simp [w, encodeQuantumCircuit]) (by omega) trivial
  have hst0 : St 0 = ρ3 := setR_of_eq _ _ _ (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hz0 cwL (by decide))
  rw [hst0, hFold, Nat.zero_add] at hScan
  have hout0 : scanOut (fun _ _ => []) nx c.gates 0 = [] := by
    have : ∀ gs k, scanOut (fun _ _ => []) nx gs k = [] := by
      intro gs; induction gs with
      | nil => intro _; rfl
      | cons _ r ih => intro k; simp [scanOut, ih]
    exact this c.gates 0
  rw [hout0] at hScan
  refine ((h1.seq (h2.seq (h3.seq hScan))).mono ?_).out (by simp)
  have h1c := cb_d (B := B) (c := 200) (d := 2) (d' := 3) (by decide)
  have h3c := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
  change cb B 200 2 + (cb B 200 2 + (cb B 620 2 + cb B 910 3)) ≤ cb B 6000 3
  unfold cb at *; omega

/-- Phase 1B: compute all Matchgate layout constants from `(rN, rANC, rOQ, rM, cwL)`. -/
def mgLayout : Stmt NR :=
  .seq (setE cwB (.add (.mul (.const 6) (.reg cwL)) (.const 5)))
    (.seq (setE cwC (.add (.mul (.const 4) (.reg cwB)) (.const 1)))
      (.seq (setE cwCELLS (.mul (.reg rM) (.reg rM)))
        (.seq (setE cwTBYTES (.mul (.reg cwCELLS) (.reg cwB)))
          (.seq (setE cwGSCR (.add (.mul (.const 4) (.reg cwB)) (.mul (.const 5) (.reg cwC))))
            (.seq (setE cwSTRIDE (.add (.mul (.const 2) (.reg cwTBYTES)) (.mul (.const 2) (.mul (.reg cwCELLS) (.reg cwGSCR)))))
              (.seq (setE cwOUT (.add (.add (.reg cwB) (.mul (.reg cwL) (.reg cwSTRIDE))) (.reg cwTBYTES)))
                (.seq (setE cwA (.add (.reg cwOUT) (.const 1)))
                  (setE rW (.add (.reg rN) (.reg cwA))))))))))

def mgSetup : Stmt NR := .seq mgReadHdr mgLayout

private theorem mgLayout_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) mgLayout (mgBase0 c) p (MGG c) p (cb B 6000 2) [] := by
  have hz0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have hle : ∀ r : Rg, MGG c r ≤ 60 * (n + c.ancillas + Amg c + c.gates.length + 10) := MGG_le c
  have hN_le : n ≤ B := by omega
  have hM_le : Mmg c ≤ B := by unfold Mmg; omega
  have hL_le : Lmg c ≤ B := by unfold Lmg; omega
  have hB_le : Bmg c ≤ B := by have := hle cwB; rw [MGG_B] at this; omega
  have hC_le : Cmg c ≤ B := by have := hle cwC; rw [MGG_C] at this; omega
  have hCL_le : CELLSmg c ≤ B := by have := hle cwCELLS; rw [MGG_CELLS] at this; omega
  have hTB_le : TBYTESmg c ≤ B := by have := hle cwTBYTES; rw [MGG_TBYTES] at this; omega
  have hPS_le : PSCRmg c ≤ B := by have := hle cwGSCR; rw [MGG_PSCR] at this; omega
  have hSTR_le : STRIDEmg c ≤ B := by have := hle cwSTRIDE; rw [MGG_STRIDE] at this; omega
  have hOUT_le : OUTmg c ≤ B := by have := hle cwOUT; rw [MGG_OUT] at this; omega
  have hA_le : Amg c ≤ B := by have := hle cwA; rw [MGG_A] at this; omega
  have hW_le : Wmg c ≤ B := by have := hle rW; rw [MGG_W] at this; omega
  have hCLPS_le : CELLSmg c * PSCRmg c ≤ B := by
    have : 2 * (CELLSmg c * PSCRmg c) ≤ STRIDEmg c := by unfold STRIDEmg; omega
    omega
  have hLSTR_le : Lmg c * STRIDEmg c ≤ B := by
    have : Lmg c * STRIDEmg c ≤ OUTmg c := by unfold OUTmg mgTabBase; omega
    omega
  have hc0 : Clean (mgBase0 c) := by
    have hinit : Clean (init0 n) := fun s hs => by
      unfold init0
      have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
      simp [this]
    exact (((hinit.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  let ρ0 := mgBase0 c
  have s1 := setE_to (w := encodeQuantumCircuit c) B cwB (by decide)
    (.add (.mul (.const 6) (.reg cwL)) (.const 5)) (by decide) ρ0 p hc0
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ0, mgBase0, setR_same]; unfold Bmg at hB_le; omega)
    (by simp (disch := decide) only [ρ0, mgBase0, setR_other]; exact hz0 cwB (by decide)) (Bmg c)
    (by simp (disch := decide) only [Ex.eval, ρ0, mgBase0, setR_same]; rfl)
    (by simp [Ex.cc, Ex.dd])
  let ρ1 := setR ρ0 cwB (Bmg c)
  have hc1 : Clean ρ1 := hc0.setR cwB (by decide) _
  have s2 := setE_to (w := encodeQuantumCircuit c) B cwC (by decide)
    (.add (.mul (.const 4) (.reg cwB)) (.const 1)) (by decide) ρ1 p hc1
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, setR_same]; unfold Cmg at hC_le; omega)
    (by simp (disch := decide) only [ρ1, ρ0, mgBase0, setR_other]; exact hz0 cwC (by decide)) (Cmg c)
    (by simp (disch := decide) only [Ex.eval, ρ1, setR_same]; rfl)
    (by simp [Ex.cc, Ex.dd])
  let ρ2 := setR ρ1 cwC (Cmg c)
  have hc2 : Clean ρ2 := hc1.setR cwC (by decide) _
  have s3 := setE_to (w := encodeQuantumCircuit c) B cwCELLS (by decide)
    (.mul (.reg rM) (.reg rM)) (by decide) ρ2 p hc2
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, ρ0, mgBase0, setR_other, setR_same]; exact ⟨hCL_le, hM_le, hM_le⟩)
    (by simp (disch := decide) only [ρ2, ρ1, ρ0, mgBase0, setR_other]; exact hz0 cwCELLS (by decide)) (CELLSmg c)
    (by simp (disch := decide) only [Ex.eval, ρ2, ρ1, ρ0, mgBase0, setR_other, setR_same]; rfl)
    (by simp [Ex.cc, Ex.dd])
  let ρ3 := setR ρ2 cwCELLS (CELLSmg c)
  have hc3 : Clean ρ3 := hc2.setR cwCELLS (by decide) _
  have s4 := setE_to (w := encodeQuantumCircuit c) B cwTBYTES (by decide)
    (.mul (.reg cwCELLS) (.reg cwB)) (by decide) ρ3 p hc3
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ3, ρ2, ρ1, setR_other, setR_same]; exact ⟨hTB_le, hCL_le, hB_le⟩)
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, mgBase0, setR_other]; exact hz0 cwTBYTES (by decide)) (TBYTESmg c)
    (by simp (disch := decide) only [Ex.eval, ρ3, ρ2, ρ1, setR_other, setR_same]; rfl)
    (by simp [Ex.cc, Ex.dd])
  let ρ4 := setR ρ3 cwTBYTES (TBYTESmg c)
  have hc4 : Clean ρ4 := hc3.setR cwTBYTES (by decide) _
  have s5 := setE_to (w := encodeQuantumCircuit c) B cwGSCR (by decide)
    (.add (.mul (.const 4) (.reg cwB)) (.mul (.const 5) (.reg cwC))) (by decide) ρ4 p hc4
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; unfold PSCRmg at hPS_le; omega)
    (by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, ρ0, mgBase0, setR_other]; exact hz0 cwGSCR (by decide)) (PSCRmg c)
    (by simp (disch := decide) only [Ex.eval, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; rfl)
    (by simp [Ex.cc, Ex.dd])
  let ρ5 := setR ρ4 cwGSCR (PSCRmg c)
  have hc5 : Clean ρ5 := hc4.setR cwGSCR (by decide) _
  have s6 := setE_to (w := encodeQuantumCircuit c) B cwSTRIDE (by decide)
    (.add (.mul (.const 2) (.reg cwTBYTES)) (.mul (.const 2) (.mul (.reg cwCELLS) (.reg cwGSCR)))) (by decide) ρ5 p hc5
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ5, ρ4, ρ3, setR_other, setR_same]; unfold STRIDEmg at hSTR_le; omega)
    (by simp (disch := decide) only [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, mgBase0, setR_other]; exact hz0 cwSTRIDE (by decide)) (STRIDEmg c)
    (by simp (disch := decide) only [Ex.eval, ρ5, ρ4, ρ3, setR_other, setR_same]; unfold STRIDEmg; omega)
    (by simp [Ex.cc, Ex.dd])
  let ρ6 := setR ρ5 cwSTRIDE (STRIDEmg c)
  have hc6 : Clean ρ6 := hc5.setR cwSTRIDE (by decide) _
  have s7 := setE_to (w := encodeQuantumCircuit c) B cwOUT (by decide)
    (.add (.add (.reg cwB) (.mul (.reg cwL) (.reg cwSTRIDE))) (.reg cwTBYTES)) (by decide) ρ6 p hc6
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, mgBase0, setR_other, setR_same]; unfold OUTmg mgTabBase at hOUT_le; omega)
    (by simp (disch := decide) only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, mgBase0, setR_other]; exact hz0 cwOUT (by decide)) (OUTmg c)
    (by simp (disch := decide) only [Ex.eval, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, mgBase0, setR_other, setR_same]; rfl)
    (by simp [Ex.cc, Ex.dd])
  let ρ7 := setR ρ6 cwOUT (OUTmg c)
  have hc7 : Clean ρ7 := hc6.setR cwOUT (by decide) _
  have s8 := setE_to (w := encodeQuantumCircuit c) B cwA (by decide)
    (.add (.reg cwOUT) (.const 1)) (by decide) ρ7 p hc7
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ7, setR_same]; unfold Amg at hA_le; omega)
    (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, mgBase0, setR_other]; exact hz0 cwA (by decide)) (Amg c)
    (by simp (disch := decide) only [Ex.eval, ρ7, setR_same]; rfl)
    (by simp [Ex.cc, Ex.dd])
  let ρ8 := setR ρ7 cwA (Amg c)
  have hc8 : Clean ρ8 := hc7.setR cwA (by decide) _
  have s9 := setE_to (w := encodeQuantumCircuit c) B rW (by decide)
    (.add (.reg rN) (.reg cwA)) (by decide) ρ8 p hc8
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, mgBase0, setR_other, setR_same]; unfold init0; simp; unfold Wmg at hW_le; omega)
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, mgBase0, setR_other]; exact hz0 rW (by decide)) (Wmg c)
    (by simp (disch := decide) only [Ex.eval, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, mgBase0, setR_other, setR_same]; unfold init0; simp; rfl)
    (by simp [Ex.cc, Ex.dd])
  have hFin : setR ρ8 rW (Wmg c) = MGG c := by
    funext r
    rcases r with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 =>
      simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, mgBase0, MGG, setR, init0, Fin.ext_iff]
    | k + 18 =>
      simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, mgBase0, MGG, setR, init0, Fin.ext_iff]
  rw [hFin] at s9
  refine ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq s9)))))))).mono ?_).out (by simp)
  unfold cb at *; omega

theorem mgSetup_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) mgSetup (init0 n) 0 (MGG c) (encodeQuantumCircuit c).length
      (cb B 12000 3) [] := by
  have h1 := mgReadHdr_spec c B hB
  have h2 := mgLayout_spec c B (encodeQuantumCircuit c).length hB
  have h2d := cb_d (B := B) (c := 6000) (d := 2) (d' := 3) (by decide)
  refine ((h1.seq h2).mono ?_).out (by simp)
  unfold cb at *; omega

/-- Phase 2: emit the classical circuit header `encodeHeader (Amg c) (OUTmg c)`. -/
def mgHeader : Stmt NR := cwHeader

theorem mgHeader_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) mgHeader (MGG c) p (MGG c) p (cb B 4000 2)
      (encodeHeader (Amg c) (OUTmg c)) := by
  have hz := MGG_clean c
  have hOUT_le : OUTmg c ≤ Amg c := by unfold Amg; omega
  have e1 := emitN_spec (w := encodeQuantumCircuit c) B cwA (by decide) (by decide) (MGG c) p
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (by rw [MGG_A]; omega)
  have e2 := Runs.emit (w := encodeQuantumCircuit c) .sep (MGG c) p
  have e3 := emitN_spec (w := encodeQuantumCircuit c) B cwOUT (by decide) (by decide) (MGG c) p
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (by rw [MGG_OUT]; omega)
  have e4 := Runs.emit (w := encodeQuantumCircuit c) .sep (MGG c) p
  exact ((e1.seq (e2.seq (e3.seq e4))).mono (by
    have h1 := le_cb B 10 2
    have hd1 := cb_d (B := B) (c := 1) (d := 1) (d' := 2) (by decide)
    unfold cb at *; omega)).out (by simp [MGG_A, MGG_OUT, encodeHeader])

/-- Phase 3: emit `mgInitStageNG c`. -/
def mgInitCell : Stmt NR :=
  ifE (cwDiff cwAIdx cwBIdx)
    (.seq (setE cwX1 (.add (.reg cwB) (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwAIdx)) (.reg cwB))))
      (.seq (notM (.reg cwX1))
        (.seq (ifE (.sub (.reg rANC) (.reg cwAIdx))
          (loopE cwQ2 cwQ3 (.sub (.reg cwB) (.const 1))
            (copyM (.add (.reg cwA) (.sub (.reg cwAIdx) (.reg rANC)))
                   (.add (.reg cwX1) (.add (.reg cwQ2) (.const 1)))))
          .skip)
          (clear cwX1))))
    .skip

def mgInitStage : Stmt NR :=
  loopE cwAIdx cwAC (.reg rM) (loopE cwBIdx cwBC (.reg rM) mgInitCell)

theorem mgInitStage_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) mgInitStage (MGG c) p (MGG c) p (cb B 50000 5)
      (E (Wmg c) (mgInitStageNG c)) := by
  have hM_le : Mmg c ≤ B := by unfold Mmg; omega
  have hB_le : Bmg c ≤ B := by have := MGG_le c cwB; rw [MGG_B] at this; omega
  have hCL_le : CELLSmg c ≤ B := by have := MGG_le c cwCELLS; rw [MGG_CELLS] at this; omega
  have hTB_B_le : TBYTESmg c + Bmg c ≤ Amg c := by unfold Amg OUTmg mgTabBase; omega
  have hTB_le : TBYTESmg c ≤ B := by omega
  have hA_le : Amg c ≤ B := by omega
  have hW_le : Wmg c ≤ B := by unfold Wmg; omega
  have hOuter := loopE_spec (w := encodeQuantumCircuit c) B cwAIdx cwAC (by decide) (by decide) (by decide)
    (.reg rM) (by decide) (loopE cwBIdx cwBC (.reg rM) mgInitCell)
    (MGG c) p (MGG_clean c) (MGG_hi c cwAIdx (by decide)) (MGG_hi c cwAC (by decide))
    (by simp [Ex.AllLe, MGG_M, hM_le]) 48000 4 (by decide)
    (fun a => E (Wmg c) ((List.range (Mmg c)).flatMap fun b => mgInitCellNG c a b))
    (fun a ha => by
      simp only [Ex.eval, MGG_M] at ha
      let ρa := setR (setR (MGG c) cwAIdx a) cwAC (Mmg c - a)
      have hcρa : Clean ρa := ((MGG_clean c).setR cwAIdx (by decide) _).setR cwAC (by decide) _
      have hInner := loopE_spec (w := encodeQuantumCircuit c) B cwBIdx cwBC (by decide) (by decide) (by decide)
        (.reg rM) (by decide) mgInitCell
        ρa p hcρa
        (by simp (disch := decide) only [ρa, setR_other]; exact MGG_hi c cwBIdx (by decide))
        (by simp (disch := decide) only [ρa, setR_other]; exact MGG_hi c cwBC (by decide))
        (by simp (disch := decide) only [Ex.AllLe, ρa, setR_other, MGG_M]; exact hM_le)
        46000 3 (by decide)
        (fun b => E (Wmg c) (mgInitCellNG c a b))
        (fun b hb => by
          simp (disch := decide) only [Ex.eval, ρa, setR_other, MGG_M] at hb
          let ρ := setR (setR ρa cwBIdx b) cwBC (Mmg c - b)
          have hcρ : Clean ρ := (hcρa.setR cwBIdx (by decide) _).setR cwBC (by decide) _
          have hρA : ρ cwAIdx = a := by simp (disch := decide) only [ρ, ρa, setR_other, setR_same]
          have hρB : ρ cwBIdx = b := by simp (disch := decide) only [ρ, setR_other, setR_same]
          have hρM : ρ rM = Mmg c := by simp (disch := decide) only [ρ, ρa, setR_other, MGG_M]
          have hρBm : ρ cwB = Bmg c := by simp (disch := decide) only [ρ, ρa, setR_other, MGG_B]
          have hρAnc : ρ rANC = c.ancillas := by simp (disch := decide) only [ρ, ρa, setR_other, MGG_ANC]
          have hρAm : ρ cwA = Amg c := by simp (disch := decide) only [ρ, ρa, setR_other, MGG_A]
          have hρW : ρ rW = Wmg c := by simp (disch := decide) only [ρ, ρa, setR_other, MGG_W]
          have hif := ifE_spec (w := encodeQuantumCircuit c) B (cwDiff cwAIdx cwBIdx)
            (.seq (setE cwX1 (.add (.reg cwB) (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwAIdx)) (.reg cwB))))
              (.seq (notM (.reg cwX1))
                (.seq (ifE (.sub (.reg rANC) (.reg cwAIdx))
                  (loopE cwQ2 cwQ3 (.sub (.reg cwB) (.const 1))
                    (copyM (.add (.reg cwA) (.sub (.reg cwAIdx) (.reg rANC)))
                           (.add (.reg cwX1) (.add (.reg cwQ2) (.const 1)))))
                  .skip)
                  (clear cwX1))))
            .skip ρ ρ p p (cb B 42000 3) (E (Wmg c) (mgInitCellNG c a b))
            (hcρ rCF (by decide)) hcρ.tz (by decide) (by decide)
            (by simp [cwDiff, Ex.AllLe, Ex.eval, hρA, hρB]; omega)
            (fun hdiff0 => by
              have hab : a = b := by simp [cwDiff, Ex.eval, hρA, hρB] at hdiff0; omega
              let dst := mgTabBase c 0 + mgCellOff c a a
              have hdst_le : dst + Bmg c ≤ TBYTESmg c + Bmg c := by
                have := mgCellOff_lt_TBYTES c ha ha
                dsimp only [dst]; unfold mgTabBase; omega
              have hcell_le : a * Mmg c + a < CELLSmg c := by
                unfold CELLSmg
                calc a * Mmg c + a < a * Mmg c + Mmg c := Nat.add_lt_add_left ha _
                  _ = (a + 1) * Mmg c := by rw [Nat.succ_mul]
                  _ ≤ Mmg c * Mmg c := Nat.mul_le_mul_right _ ha
              have haM_le : a * Mmg c ≤ CELLSmg c := by omega
              have hdst_B : dst + Bmg c ≤ B := by omega
              have hset := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide)
                (.add (.reg cwB) (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwAIdx)) (.reg cwB)))
                (by decide) ρ p hcρ
                (by simp only [Ex.AllLe, Ex.eval, hρA, hρM, hρBm]
                    have : (a * Mmg c + a) * Bmg c ≤ TBYTESmg c := by
                      unfold TBYTESmg; exact Nat.mul_le_mul_right _ (by omega)
                    omega)
                (by simp (disch := decide) only [ρ, ρa, setR_other]; exact MGG_hi c cwX1 (by decide)) dst
                (by simp only [Ex.eval, hρA, hρM, hρBm]; dsimp only [dst]; unfold mgTabBase mgCellOff; omega)
                (by simp [Ex.cc, Ex.dd])
              let ρ1 := setR ρ cwX1 dst
              have hcρ1 : Clean ρ1 := hcρ.setR cwX1 (by decide) _
              have hnot := notM_spec (w := encodeQuantumCircuit c) B (.reg cwX1) (by decide)
                ρ1 p hcρ1 (by simp [Ex.AllLe, ρ1, setR_same]; omega)
                (by simp (disch := decide) only [Ex.eval, ρ1, setR_same, setR_other, hρW]; unfold Wmg Amg OUTmg mgTabBase at *; omega)
              have hifAnc := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg rANC) (.reg cwAIdx))
                (loopE cwQ2 cwQ3 (.sub (.reg cwB) (.const 1))
                  (copyM (.add (.reg cwA) (.sub (.reg cwAIdx) (.reg rANC)))
                         (.add (.reg cwX1) (.add (.reg cwQ2) (.const 1)))))
                .skip ρ1 ρ1 p p (cb B 30000 3)
                (E (Wmg c) (if a < c.ancillas then [] else
                  (List.range (Bmg c - 1)).flatMap fun k => copyG (Amg c + (a - c.ancillas)) (dst + (k + 1))))
                (hcρ1 rCF (by decide)) hcρ1.tz (by decide) (by decide)
                (by simp (disch := decide) only [Ex.AllLe, ρ1, setR_other, hρAnc, hρA]; omega)
                (fun hsub0 => by
                  have hge : ¬(a < c.ancillas) := by
                    simp (disch := decide) only [Ex.eval, ρ1, setR_other, hρAnc, hρA] at hsub0; omega
                  simp only [hge, ↓reduceIte]
                  have hLp := loopE_spec (w := encodeQuantumCircuit c) B cwQ2 cwQ3 (by decide) (by decide) (by decide)
                    (.sub (.reg cwB) (.const 1)) (by decide)
                    (copyM (.add (.reg cwA) (.sub (.reg cwAIdx) (.reg rANC)))
                           (.add (.reg cwX1) (.add (.reg cwQ2) (.const 1))))
                    ρ1 p hcρ1
                    (by simp (disch := decide) only [ρ1, ρ, ρa, setR_other]; exact MGG_hi c cwQ2 (by decide))
                    (by simp (disch := decide) only [ρ1, ρ, ρa, setR_other]; exact MGG_hi c cwQ3 (by decide))
                    (by simp (disch := decide) only [Ex.AllLe, ρ1, setR_other, hρBm]; omega)
                    28000 2 (by decide)
                    (fun k => E (Wmg c) (copyG (Amg c + (a - c.ancillas)) (dst + (k + 1))))
                    (fun k hk => by
                      simp (disch := decide) only [Ex.eval, ρ1, setR_other, hρBm] at hk
                      let ρk := setR (setR ρ1 cwQ2 k) cwQ3 (Bmg c - 1 - k)
                      have hcρk : Clean ρk := (hcρ1.setR cwQ2 (by decide) _).setR cwQ3 (by decide) _
                      have hcp := copyM_spec (w := encodeQuantumCircuit c) B
                        (.add (.reg cwA) (.sub (.reg cwAIdx) (.reg rANC)))
                        (.add (.reg cwX1) (.add (.reg cwQ2) (.const 1)))
                        (by decide) (by decide) ρk p hcρk
                        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρk, ρ1, setR_other, hρAm, hρA, hρAnc]; unfold Mmg at ha; unfold Wmg at hW_le; omega)
                        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρk, ρ1, setR_other, setR_same]; omega)
                        (by simp (disch := decide) only [Ex.eval, ρk, ρ1, setR_other, setR_same, hρAm, hρA, hρAnc, hρW]; unfold Mmg at ha; unfold Wmg Amg OUTmg mgTabBase at *; omega)
                      refine (hcp.mono ?_).out (by
                        simp (disch := decide) only [Ex.eval, ρk, ρ1, setR_other, setR_same, hρAm, hρA, hρAnc, hρW])
                      unfold cb at *; omega)
                  refine (hLp.mono ?_).out (by
                    simp (disch := decide) only [Ex.eval, ρ1, setR_other, hρBm, E_flatMap])
                  exact cb_c (by decide))
                (fun hsubnz => by
                  have hlt : a < c.ancillas := by
                    simp (disch := decide) only [Ex.eval, ρ1, setR_other, hρAnc, hρA] at hsubnz; omega
                  simp only [hlt, ↓reduceIte, E_nil]
                  exact (Runs.skip ρ1 p).mono (Nat.zero_le _))
              have hcl := clear_spec (w := encodeQuantumCircuit c) cwX1 ρ1 p
              have hclEq : setR ρ1 cwX1 0 = ρ := by
                simp only [ρ1, setR_setR]
                exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ, ρa, setR_other]; exact MGG_hi c cwX1 (by decide))
              rw [hclEq] at hcl
              refine ((hset.seq (hnot.seq (hifAnc.seq hcl))).mono ?_).out (by
                subst hab
                simp (disch := decide) only [mgInitCellNG, ↓reduceIte, E_append, Ex.eval, ρ1, setR_same, setR_other, hρW,
                  List.nil_append, List.append_nil, dst])
              have h1 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
              have h2 := cb_d (B := B) (c := 3000) (d := 2) (d' := 3) (by decide)
              have h3 : 6 * ρ1 cwX1 + 2 ≤ cb B 10 3 := by
                have : ρ1 cwX1 = dst := by simp [ρ1, setR_same]
                rw [this]
                exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega))
                  (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
              have h4 : cb B ((Ex.reg rANC).sub (Ex.reg cwAIdx)).cc ((Ex.reg rANC).sub (Ex.reg cwAIdx)).dd ≤ cb B 200 3 := by
                simp only [Ex.cc, Ex.dd]
                exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
              have h5 : 6 * B + 6 ≤ cb B 12 3 :=
                Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
              unfold cb at *; omega)
            (fun hdiffnz => by
              have hne : a ≠ b := by simp [cwDiff, Ex.eval, hρA, hρB] at hdiffnz; omega
              simp only [mgInitCellNG, hne, ↓reduceIte, E_nil]
              exact (Runs.skip ρ p).mono (Nat.zero_le _))
          exact hif.mono (by
            have h1 : cb B (cwDiff cwAIdx cwBIdx).cc (cwDiff cwAIdx cwBIdx).dd ≤ cb B 200 3 := by
              simp only [cwDiff, Ex.cc, Ex.dd]
              exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have h2 : 6 * B + 6 ≤ cb B 12 3 :=
              Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
            unfold cb at *; omega))
      refine (hInner.mono ?_).out (by
        simp (disch := decide) only [Ex.eval, ρa, setR_other, MGG_M, E_flatMap])
      exact cb_c (by decide))
  refine (hOuter.mono ?_).out (by
    simp only [Ex.eval, MGG_M, mgInitStageNG, E_flatMap])
  exact cb_c (by decide)

/-- Phase 5: emit `mgFinalNG c opsLen` given `cwTB = opsLen` (and clear `cwTB`). -/
def mgFinalStage : Stmt NR :=
  .seq (setE cwX1 (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE)))
                               (.mul (.add (.mul (.reg rOQ) (.reg rM)) (.reg rOQ)) (.reg cwB)))
                         (.sub (.reg cwB) (.const 1))))
    (.seq (copyM (.reg cwX1) (.reg cwOUT))
      (.seq (clear cwX1) (clear cwTB)))

theorem mgFinalStage_spec {n : Nat} (c : QuantumCircuit n) (opsLen B p : Nat)
    (hOps : opsLen ≤ Lmg c)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) mgFinalStage (setR (MGG c) cwTB opsLen) p (MGG c) p
      (cb B 8000 2) (E (Wmg c) (mgFinalNG c opsLen)) := by
  let ρ0 := setR (MGG c) cwTB opsLen
  have hc0 : Clean ρ0 := (MGG_clean c).setR cwTB (by decide) _
  let srcBit := mgTabBase c opsLen + mgCellOff c c.output.val c.output.val + (Bmg c - 1)
  have hsrc_lt : srcBit < OUTmg c := by
    have h1 := mgTabBase_le_OUT c hOps
    have h2 := mgCellOff_lt_TBYTES c c.output.isLt c.output.isLt
    have hB1 : 1 ≤ Bmg c := by unfold Bmg; omega
    dsimp only [srcBit]; omega
  have hsrc_B : srcBit ≤ B := by unfold Amg at hB; omega
  have hOQ_M : c.output.val * Mmg c + c.output.val < CELLSmg c := by
    have ho := c.output.isLt
    unfold CELLSmg
    calc c.output.val * Mmg c + c.output.val < c.output.val * Mmg c + Mmg c := Nat.add_lt_add_left ho _
      _ = (c.output.val + 1) * Mmg c := by rw [Nat.succ_mul]
      _ ≤ Mmg c * Mmg c := Nat.mul_le_mul_right _ ho
  have hTB_le : TBYTESmg c ≤ B := by have := MGG_le c cwTBYTES; rw [MGG_TBYTES] at this; omega
  have hSTR_le : STRIDEmg c ≤ B := by have := MGG_le c cwSTRIDE; rw [MGG_STRIDE] at this; omega
  have hB_le : Bmg c ≤ B := by have := MGG_le c cwB; rw [MGG_B] at this; omega
  have hCL_le : CELLSmg c ≤ B := by have := MGG_le c cwCELLS; rw [MGG_CELLS] at this; omega
  have hM_le : Mmg c ≤ B := by unfold Mmg; omega
  have h1 := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide)
    (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE)))
                (.mul (.add (.mul (.reg rOQ) (.reg rM)) (.reg rOQ)) (.reg cwB)))
          (.sub (.reg cwB) (.const 1)))
    (by decide) ρ0 p hc0
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ0, setR_other, setR_same, MGG_B, MGG_STRIDE, MGG_OQ, MGG_M]
        have h1' : opsLen * STRIDEmg c ≤ OUTmg c := by
          have := mgTabBase_le_OUT c hOps; unfold mgTabBase at this; omega
        have h2' : (c.output.val * Mmg c + c.output.val) * Bmg c ≤ TBYTESmg c := by
          unfold TBYTESmg; exact Nat.mul_le_mul_right _ (by omega)
        have hOQ_le : c.output.val < Mmg c := c.output.isLt
        unfold Amg at hB
        dsimp only [srcBit] at hsrc_B; unfold mgTabBase mgCellOff at hsrc_B
        unfold Lmg at hOps
        omega)
    (by simp (disch := decide) only [ρ0, setR_other]; exact MGG_hi c cwX1 (by decide)) srcBit
    (by simp (disch := decide) only [Ex.eval, ρ0, setR_other, setR_same, MGG_B, MGG_STRIDE, MGG_OQ, MGG_M]
        dsimp only [srcBit]; unfold mgTabBase mgCellOff; omega)
    (by simp [Ex.cc, Ex.dd])
  let ρ1 := setR ρ0 cwX1 srcBit
  have hc1 : Clean ρ1 := hc0.setR cwX1 (by decide) _
  have h2 := copyM_spec (w := encodeQuantumCircuit c) B (.reg cwX1) (.reg cwOUT) (by decide) (by decide)
    ρ1 p hc1 (by simp [Ex.AllLe, ρ1, setR_same]; omega)
    (by simp (disch := decide) only [Ex.AllLe, ρ1, ρ0, setR_other, MGG_OUT]; unfold Amg at hB; omega)
    (by simp (disch := decide) only [Ex.eval, ρ1, ρ0, setR_other, setR_same, MGG_OUT, MGG_W]; unfold Wmg Amg at *; omega)
  have h3 := clear_spec (w := encodeQuantumCircuit c) cwX1 ρ1 p
  have h3Eq : setR ρ1 cwX1 0 = ρ0 := by
    simp only [ρ1, setR_setR]; exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ0, setR_other]; exact MGG_hi c cwX1 (by decide))
  rw [h3Eq] at h3
  have h4 := clear_spec (w := encodeQuantumCircuit c) cwTB ρ0 p
  have h4Eq : setR ρ0 cwTB 0 = MGG c := by
    simp only [ρ0, setR_setR]; exact setR_of_eq _ _ _ (MGG_hi c cwTB (by decide))
  rw [h4Eq] at h4
  refine ((h1.seq (h2.seq (h3.seq h4))).mono ?_).out (by
    simp (disch := decide) only [Ex.eval, ρ1, ρ0, setR_other, setR_same, MGG_OUT, MGG_W, mgFinalNG,
      List.nil_append, List.append_nil, srcBit])
  have hc3 : 6 * ρ1 cwX1 + 2 ≤ cb B 10 2 := by
    have : ρ1 cwX1 = srcBit := by simp [ρ1, setR_same]
    rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 hsrc_B) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hc4 : 6 * ρ0 cwTB + 2 ≤ cb B 10 2 := by
    have : ρ0 cwTB = opsLen := by simp [ρ0, setR_same]
    rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by unfold Lmg at hOps; omega))
      (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

/-- Context invariant for per-operation Matchgate emitters: layout registers match `MGG c`,
    `cwTB = t < Lmg c`, `cwDW = j < Mmg c`, and all cell-level scratch registers are zero. -/
private structure MgCtx {n : Nat} (c : QuantumCircuit n) (σ : Regs NR) : Prop where
  clean : Clean σ
  rM : σ rM = Mmg c
  cwB : σ cwB = Bmg c
  cwC : σ cwC = Cmg c
  cwCELLS : σ cwCELLS = CELLSmg c
  cwTBYTES : σ cwTBYTES = TBYTESmg c
  cwSTRIDE : σ cwSTRIDE = STRIDEmg c
  cwGSCR : σ cwGSCR = PSCRmg c
  rW : σ rW = Wmg c
  zAIdx : σ cwAIdx = 0
  zAC : σ cwAC = 0
  zBIdx : σ cwBIdx = 0
  zBC : σ cwBC = 0
  zW : σ cwW = 0
  zWC : σ cwWC = 0
  zX1 : σ cwX1 = 0
  zX2 : σ cwX2 = 0
  zX3 : σ cwX3 = 0
  zX4 : σ cwX4 = 0
  zX5 : σ cwX5 = 0
  zQ1 : σ cwQ1 = 0
  zQ2 : σ cwQ2 = 0
  zQ3 : σ cwQ3 = 0
  zQ4 : σ cwQ4 = 0
  zQ5 : σ cwQ5 = 0

/-- Common upper bounds on Matchgate layout quantities from `hB`. -/
private theorem mg_bounds {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Mmg c ≤ B ∧ Bmg c ≤ B ∧ Cmg c ≤ B ∧ CELLSmg c ≤ B ∧ TBYTESmg c ≤ B ∧
    PSCRmg c ≤ B ∧ STRIDEmg c ≤ B ∧ OUTmg c ≤ B ∧ Amg c ≤ B ∧ Wmg c ≤ B := by
  have hle := MGG_le c
  have hB' : Bmg c ≤ B := by have := hle cwB; rw [MGG_B] at this; omega
  have hC' : Cmg c ≤ B := by have := hle cwC; rw [MGG_C] at this; omega
  have hCL' : CELLSmg c ≤ B := by have := hle cwCELLS; rw [MGG_CELLS] at this; omega
  have hTB' : TBYTESmg c ≤ B := by have := hle cwTBYTES; rw [MGG_TBYTES] at this; omega
  have hPS' : PSCRmg c ≤ B := by have := hle cwGSCR; rw [MGG_PSCR] at this; omega
  have hSTR' : STRIDEmg c ≤ B := by have := hle cwSTRIDE; rw [MGG_STRIDE] at this; omega
  have hOUT' : OUTmg c ≤ B := by have := hle cwOUT; rw [MGG_OUT] at this; omega
  have hA' : Amg c ≤ B := by have := hle cwA; rw [MGG_A] at this; omega
  have hW' : Wmg c ≤ B := by have := hle rW; rw [MGG_W] at this; omega
  exact ⟨by unfold Mmg; omega, hB', hC', hCL', hTB', hPS', hSTR', hOUT', hA', hW'⟩

private theorem mgTab_step_le_OUT {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t < Lmg c) :
    mgTabBase c t + STRIDEmg c ≤ OUTmg c := by
  unfold OUTmg mgTabBase
  have h1 : (t + 1) * STRIDEmg c ≤ Lmg c * STRIDEmg c := Nat.mul_le_mul_right _ ht
  rw [Nat.succ_mul] at h1
  omega

/-- Emit `addSubG B true 0 (σ cwX1) (σ cwX2) (σ cwX3)` using `cwQ5` as temporary 1 and `cwQ1 = 0`. -/
def mgEmitNeg : Stmt NR :=
  .seq (.inc cwQ5) (.seq (cwEmitAddSub cwQ5 cwQ1 cwX1 cwX2 cwX3) (.dec cwQ5))

private theorem mgEmitNeg_spec {w : List OutSym} (B : Nat) (σ : Regs NR) (p : Nat)
    (hc : Clean σ) (hQ1 : σ cwQ1 = 0) (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0)
    (hQ4 : σ cwQ4 = 0) (hQ5 : σ cwQ5 = 0) (hBB : σ cwB ≤ B)
    (hB1 : 1 ≤ B)
    (hbd : 3 * (σ cwX1 + σ cwX2 + σ cwX3 + 5 * σ cwB + 10) + σ rW + 10 ≤ B) :
    Runs w mgEmitNeg σ p σ p (cb B 66000 3)
      (E (σ rW) (addSubG (σ cwB) true 0 (σ cwX1) (σ cwX2) (σ cwX3))) := by
  have h1 : Runs w (.inc cwQ5) σ p (setR σ cwQ5 1) p 1 [] := by
    have hi : Runs w (.inc cwQ5) σ p (setR σ cwQ5 (σ cwQ5 + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwQ5 σ p⟩
    simpa [hQ5] using hi
  let σ1 := setR σ cwQ5 1
  have hc1 : Clean σ1 := hc.setR cwQ5 (by decide) 1
  have h2 := cwEmitAddSub_spec (w := w) B cwQ5 cwQ1 cwX1 cwX2 cwX3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    σ1 p hc1
    (by simp (disch := decide) only [σ1, setR_other, hQ2])
    (by simp (disch := decide) only [σ1, setR_other, hQ3])
    (by simp (disch := decide) only [σ1, setR_other, hQ4])
    (by simp [σ1, setR_same]; omega)
    (by simp (disch := decide) only [σ1, setR_other]; exact hBB)
    (by simp (disch := decide) only [σ1, setR_other, hQ1]; omega)
  have h3 : Runs w (.dec cwQ5) σ1 p σ p 2 [] := by
    have hd : Runs w (.dec cwQ5) σ1 p (setR σ1 cwQ5 (σ1 cwQ5 - 1)) p 2 [] := ⟨2, Nat.le_refl _, Exec.dec cwQ5 σ1 p⟩
    have heq : setR σ1 cwQ5 (σ1 cwQ5 - 1) = σ := by
      simp only [σ1, setR_same, setR_setR]; exact setR_of_eq _ _ _ hQ5
    rwa [heq] at hd
  refine ((h1.seq (h2.seq h3)).mono ?_).out (by
    simp (disch := decide) only [σ1, setR_other, setR_same, hQ1, List.nil_append, List.append_nil]; rfl)
  have hle1 : 1 ≤ cb B 1 3 := le_cb B 1 3
  unfold cb at *; omega

/-- Set `rOut` (initially 0) to `swap2Nat (σ cwDW) (σ cwDW + 1) (σ rIdx)`. -/
def mgSetSwap2 (rIdx rOut : Rg) : Stmt NR :=
  ifE (cwDiff rIdx cwDW)
    (setE rOut (.add (.reg cwDW) (.const 1)))
    (ifE (.add (.sub (.reg rIdx) (.add (.reg cwDW) (.const 1)))
               (.sub (.add (.reg cwDW) (.const 1)) (.reg rIdx)))
      (setE rOut (.reg cwDW))
      (setE rOut (.reg rIdx)))

private theorem mg_not_mem_cf_tmps {r : Rg} (h : r ∉ scratch) : r ∉ rCF :: tmps := by
  intro hm; apply h
  have hall : ∀ u : Rg, u ∈ rCF :: tmps → u ∈ scratch := by decide
  exact hall r hm

private theorem mgSetSwap2_spec {w : List OutSym} (B : Nat) (rIdx rOut : Rg)
    (hI : rIdx ∉ scratch) (hO : rOut ∉ scratch)
    (σ : Regs NR) (p : Nat) (hc : Clean σ) (hO0 : σ rOut = 0)
    (hIB : σ rIdx ≤ B) (hJB : σ cwDW + 1 ≤ B) :
    Runs w (mgSetSwap2 rIdx rOut) σ p (setR σ rOut (swap2Nat (σ cwDW) (σ cwDW + 1) (σ rIdx))) p
      (cb B 2500 2) [] := by
  let e1 := cwDiff rIdx cwDW
  let e2 := Ex.add (.sub (.reg rIdx) (.add (.reg cwDW) (.const 1)))
                   (.sub (.add (.reg cwDW) (.const 1)) (.reg rIdx))
  have hg1 : Good e1 := ⟨fun u hu => by
      simp [e1, cwDiff, Ex.regs] at hu
      rcases hu with (rfl | rfl) | (rfl | rfl) <;> first | exact hI | decide,
    by simp [e1, cwDiff, Ex.need]⟩
  have hg2 : Good e2 := ⟨fun u hu => by
      simp [e2, Ex.regs] at hu
      rcases hu with (rfl | rfl) | (rfl | rfl) <;> first | exact hI | decide,
    by simp [e2, Ex.need]⟩
  have hif := ifE_spec (w := w) B e1
    (setE rOut (.add (.reg cwDW) (.const 1)))
    (ifE e2 (setE rOut (.reg cwDW)) (setE rOut (.reg rIdx)))
    σ (setR σ rOut (swap2Nat (σ cwDW) (σ cwDW + 1) (σ rIdx))) p p (cb B 1600 2) []
    (hc rCF (by decide)) hc.tz
    (fun u hu => by simp [e1, cwDiff, Ex.regs] at hu; rcases hu with (rfl | rfl) | (rfl | rfl) <;> first | exact mg_not_mem_cf_tmps hI | decide)
    hg1.2
    (by simp [e1, cwDiff, Ex.AllLe, Ex.eval]; omega)
    (fun hz => by
      have heq : σ rIdx = σ cwDW := by simp [e1, cwDiff, Ex.eval] at hz; omega
      have hsw : swap2Nat (σ cwDW) (σ cwDW + 1) (σ rIdx) = σ cwDW + 1 := by simp [swap2Nat, heq]
      rw [hsw]
      have hs := setE_to (w := w) B rOut hO (.add (.reg cwDW) (.const 1)) (by decide) σ p hc
        (by simp [Ex.AllLe, Ex.eval]; omega) hO0 (σ cwDW + 1) (by simp [Ex.eval]) (by simp [Ex.cc, Ex.dd])
      exact hs.mono (cb_c (by decide)))
    (fun hnz => by
      have hne1 : σ rIdx ≠ σ cwDW := by simp [e1, cwDiff, Ex.eval] at hnz; omega
      have hif2 := ifE_spec (w := w) B e2
        (setE rOut (.reg cwDW)) (setE rOut (.reg rIdx))
        σ (setR σ rOut (swap2Nat (σ cwDW) (σ cwDW + 1) (σ rIdx))) p p (cb B 700 2) []
        (hc rCF (by decide)) hc.tz
        (fun u hu => by simp [e2, Ex.regs] at hu; rcases hu with (rfl | rfl) | (rfl | rfl) <;> first | exact mg_not_mem_cf_tmps hI | decide)
        hg2.2
        (by simp [e2, Ex.AllLe, Ex.eval]; omega)
        (fun hz2 => by
          have heq2 : σ rIdx = σ cwDW + 1 := by simp [e2, Ex.eval] at hz2; omega
          have hsw : swap2Nat (σ cwDW) (σ cwDW + 1) (σ rIdx) = σ cwDW := by simp [swap2Nat, heq2]
          rw [hsw]
          have hs := setE_to (w := w) B rOut hO (.reg cwDW) (by decide) σ p hc
            (by simp [Ex.AllLe]; omega) hO0 (σ cwDW) (by simp [Ex.eval]) (by simp [Ex.cc, Ex.dd])
          exact hs.mono (cb_c (by decide)))
        (fun hnz2 => by
          have hne2 : σ rIdx ≠ σ cwDW + 1 := by simp [e2, Ex.eval] at hnz2; omega
          have hsw : swap2Nat (σ cwDW) (σ cwDW + 1) (σ rIdx) = σ rIdx := by simp [swap2Nat, hne1, hne2]
          rw [hsw]
          have hs := setE_to (w := w) B rOut hO (.reg rIdx)
            ⟨fun u hu => by simp [Ex.regs] at hu; subst hu; exact hI, by simp [Ex.need]⟩ σ p hc
            (by simp [Ex.AllLe]; omega) hO0 (σ rIdx) (by simp [Ex.eval]) (by simp [Ex.cc, Ex.dd])
          exact hs.mono (cb_c (by decide)))
      exact hif2.mono (by
        have hcc : cb B e2.cc e2.dd ≤ cb B 400 2 := by
          simp only [e2, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        have hlin : 6 * B + 6 ≤ cb B 12 2 :=
          Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        unfold cb at *; omega))
  exact hif.mono (by
    have hcc : cb B e1.cc e1.dd ≤ cb B 400 2 := by
      simp only [e1, cwDiff, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hlin : 6 * B + 6 ≤ cb B 12 2 :=
      Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega)

/-- Cell emitter for `.mgX`: given `cwTB = t`, `cwDW = j`, `cwAIdx = a`, `cwBIdx = b`. -/
def mgOpXCell : Stmt NR :=
  .seq (setE cwX1 (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE)))
                        (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwB))))
    (.seq (setE cwX2 (.add (.reg cwX1) (.reg cwSTRIDE)))
      (.seq (setE cwX3 (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwTBYTES))
                             (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwGSCR))))
        (.seq (ifE (.sub (.reg cwAIdx) (.reg cwDW))
                (ifE (.sub (.add (.reg cwBIdx) (.const 1)) (.reg cwDW))
                  (cwEmitCopyReg cwX1 cwX2) mgEmitNeg)
                (ifE (.sub (.add (.reg cwBIdx) (.const 1)) (.reg cwDW))
                  mgEmitNeg (cwEmitCopyReg cwX1 cwX2)))
          (.seq (clear cwX3) (.seq (clear cwX2) (clear cwX1))))))

def mgOpX : Stmt NR :=
  loopE cwAIdx cwAC (.reg rM) (loopE cwBIdx cwBC (.reg rM) mgOpXCell)

theorem mgOpX_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat) (σ : Regs NR)
    (hctx : MgCtx c σ) (ht : σ cwTB < Lmg c) (hj : σ cwDW < Mmg c)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) mgOpX σ p σ p (cb B 90000 5)
      (E (Wmg c) (mgOpStageNG c (σ cwTB) (.mgX ⟨σ cwDW, hj⟩))) := by
  obtain ⟨hM_le, hB_le, hC_le, hCL_le, hTB_le, hPS_le, hSTR_le, hOUT_le, hA_le, hW_le⟩ := mg_bounds c B hB
  let t := σ cwTB; let j := σ cwDW
  have ht_le : t ≤ B := by unfold Lmg at ht; omega
  have hj_le : j ≤ B := by omega
  have htab_le : mgTabBase c t + STRIDEmg c ≤ OUTmg c := mgTab_step_le_OUT c ht
  have hOuter := loopE_spec (w := encodeQuantumCircuit c) B cwAIdx cwAC (by decide) (by decide) (by decide)
    (.reg rM) (by decide) (loopE cwBIdx cwBC (.reg rM) mgOpXCell)
    σ p hctx.clean hctx.zAIdx hctx.zAC (by simp [Ex.AllLe, hctx.rM, hM_le])
    85000 4 (by decide)
    (fun a => E (Wmg c) ((List.range (Mmg c)).flatMap fun b =>
      let cellSrc := mgTabBase c t + mgCellOff c a b
      let cellDst := mgTabBase c (t + 1) + mgCellOff c a b
      let car := mgMidScr c t + (a * Mmg c + b) * PSCRmg c
      if (decide (j < a) != decide (j ≤ b)) then addSubG (Bmg c) true 0 cellSrc cellDst car
      else copyRegG (Bmg c) cellSrc cellDst))
    (fun a ha => by
      simp only [Ex.eval, hctx.rM] at ha ⊢
      let σa := setR (setR σ cwAIdx a) cwAC (Mmg c - a)
      have hcσa : Clean σa := (hctx.clean.setR cwAIdx (by decide) _).setR cwAC (by decide) _
      have hInner := loopE_spec (w := encodeQuantumCircuit c) B cwBIdx cwBC (by decide) (by decide) (by decide)
        (.reg rM) (by decide) mgOpXCell
        σa p hcσa
        (by simp (disch := decide) only [σa, setR_other, hctx.zBIdx])
        (by simp (disch := decide) only [σa, setR_other, hctx.zBC])
        (by simp (disch := decide) only [Ex.AllLe, σa, setR_other, hctx.rM]; exact hM_le)
        80000 3 (by decide)
        (fun b => E (Wmg c) (
          let cellSrc := mgTabBase c t + mgCellOff c a b
          let cellDst := mgTabBase c (t + 1) + mgCellOff c a b
          let car := mgMidScr c t + (a * Mmg c + b) * PSCRmg c
          if (decide (j < a) != decide (j ≤ b)) then addSubG (Bmg c) true 0 cellSrc cellDst car
          else copyRegG (Bmg c) cellSrc cellDst))
        (fun b hb => by
          simp (disch := decide) only [Ex.eval, σa, setR_other, hctx.rM] at hb ⊢
          let ρ := setR (setR σa cwBIdx b) cwBC (Mmg c - b)
          have hcρ : Clean ρ := (hcσa.setR cwBIdx (by decide) _).setR cwBC (by decide) _
          have hρA : ρ cwAIdx = a := by simp (disch := decide) only [ρ, σa, setR_other, setR_same]
          have hρB : ρ cwBIdx = b := by simp (disch := decide) only [ρ, setR_other, setR_same]
          have hρM : ρ rM = Mmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.rM]
          have hρBm : ρ cwB = Bmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.cwB]
          have hρTB : ρ cwTB = t := by simp (disch := decide) only [ρ, σa, setR_other]; rfl
          have hρDW : ρ cwDW = j := by simp (disch := decide) only [ρ, σa, setR_other]; rfl
          have hρSTR : ρ cwSTRIDE = STRIDEmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.cwSTRIDE]
          have hρTBY : ρ cwTBYTES = TBYTESmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.cwTBYTES]
          have hρPS : ρ cwGSCR = PSCRmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.cwGSCR]
          have hρW : ρ rW = Wmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.rW]
          have hcell_lt : a * Mmg c + b < CELLSmg c := by
            unfold CELLSmg
            calc a * Mmg c + b < a * Mmg c + Mmg c := Nat.add_lt_add_left hb _
              _ = (a + 1) * Mmg c := by rw [Nat.succ_mul]
              _ ≤ Mmg c * Mmg c := Nat.mul_le_mul_right _ ha
          have hoff_lt : mgCellOff c a b + Bmg c ≤ TBYTESmg c := mgCellOff_lt_TBYTES c ha hb
          have hscr_lt : (a * Mmg c + b) * PSCRmg c + PSCRmg c ≤ CELLSmg c * PSCRmg c := by
            have := Nat.mul_le_mul_right (PSCRmg c) hcell_lt
            rwa [Nat.succ_mul] at this
          let cSrc := mgTabBase c t + mgCellOff c a b
          let cDst := mgTabBase c (t + 1) + mgCellOff c a b
          let cCar := mgMidScr c t + (a * Mmg c + b) * PSCRmg c
          have hcSrc_le : cSrc + Bmg c ≤ OUTmg c := by
            dsimp only [cSrc]; have : TBYTESmg c ≤ STRIDEmg c := by unfold STRIDEmg; omega
            omega
          have hcDst_le : cDst + Bmg c ≤ OUTmg c := by
            dsimp only [cDst]
            have h1 : mgTabBase c (t + 1) ≤ mgTabBase c (Lmg c) := by
              unfold mgTabBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
            unfold OUTmg at *; omega
          have hcCar_le : cCar + PSCRmg c ≤ OUTmg c := by
            dsimp only [cCar]; unfold mgMidScr STRIDEmg at *; omega
          have hs1 := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide)
            (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE)))
                  (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwB)))
            (by decide) ρ p hcρ
            (by simp only [Ex.AllLe, Ex.eval, hρBm, hρTB, hρSTR, hρA, hρM, hρB]
                have h1 : t * STRIDEmg c ≤ OUTmg c := by unfold mgTabBase at htab_le; omega
                have h2 : (a * Mmg c + b) * Bmg c ≤ TBYTESmg c := by unfold mgCellOff at hoff_lt; omega
                dsimp only [cSrc] at hcSrc_le; unfold mgTabBase mgCellOff at hcSrc_le
                omega)
            (by simp (disch := decide) only [ρ, σa, setR_other, hctx.zX1]) cSrc
            (by simp only [Ex.eval, hρBm, hρTB, hρSTR, hρA, hρM, hρB]; rfl)
            (by simp [Ex.cc, Ex.dd])
          let ρ1 := setR ρ cwX1 cSrc
          have hc1 : Clean ρ1 := hcρ.setR cwX1 (by decide) _
          have hs2 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide)
            (.add (.reg cwX1) (.reg cwSTRIDE)) (by decide) ρ1 p hc1
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, setR_same, setR_other, hρSTR]
                have : cSrc + STRIDEmg c = cDst := by dsimp only [cSrc, cDst]; rw [show mgTabBase c (t + 1) = mgTabBase c t + STRIDEmg c by unfold mgTabBase; rw [Nat.succ_mul]; omega]; omega
                omega)
            (by simp (disch := decide) only [ρ1, ρ, σa, setR_other, hctx.zX2]) cDst
            (by simp (disch := decide) only [Ex.eval, ρ1, setR_same, setR_other, hρSTR]
                dsimp only [cSrc, cDst]; rw [show mgTabBase c (t + 1) = mgTabBase c t + STRIDEmg c by unfold mgTabBase; rw [Nat.succ_mul]; omega]; omega)
            (by simp [Ex.cc, Ex.dd])
          let ρ2 := setR ρ1 cwX2 cDst
          have hc2 : Clean ρ2 := hc1.setR cwX2 (by decide) _
          have hs3 := setE_to (w := encodeQuantumCircuit c) B cwX3 (by decide)
            (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwTBYTES))
                  (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwGSCR)))
            (by decide) ρ2 p hc2
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, setR_other, hρBm, hρTB, hρSTR, hρTBY, hρA, hρM, hρB, hρPS]
                have h1 : t * STRIDEmg c ≤ OUTmg c := by unfold mgTabBase at htab_le; omega
                have h2 : (a * Mmg c + b) * PSCRmg c ≤ STRIDEmg c := by unfold STRIDEmg; omega
                dsimp only [cCar] at hcCar_le; unfold mgMidScr mgTabBase at hcCar_le
                omega)
            (by simp (disch := decide) only [ρ2, ρ1, ρ, σa, setR_other, hctx.zX3]) cCar
            (by simp (disch := decide) only [Ex.eval, ρ2, ρ1, setR_other, hρBm, hρTB, hρSTR, hρTBY, hρA, hρM, hρB, hρPS]; rfl)
            (by simp [Ex.cc, Ex.dd])
          let ρ3 := setR ρ2 cwX3 cCar
          have hc3 : Clean ρ3 := hc2.setR cwX3 (by decide) _
          have hCopy : Runs (encodeQuantumCircuit c) (cwEmitCopyReg cwX1 cwX2) ρ3 p ρ3 p (cb B 66000 3)
              (E (Wmg c) (copyRegG (Bmg c) cSrc cDst)) := by
            have h := cwEmitCopyReg_spec (w := encodeQuantumCircuit c) B cwX1 cwX2
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ3 p hc3
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, σa, setR_other, hctx.zQ2])
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, σa, setR_other, hctx.zQ3])
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hρBm]; exact hB_le)
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same, hρBm, hρW]; unfold Wmg Amg at *; omega)
            refine (h.mono (cb_c (by decide))).out (by
              simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same, hρBm, hρW])
          have hNeg : Runs (encodeQuantumCircuit c) mgEmitNeg ρ3 p ρ3 p (cb B 66000 3)
              (E (Wmg c) (addSubG (Bmg c) true 0 cSrc cDst cCar)) := by
            have h := mgEmitNeg_spec (w := encodeQuantumCircuit c) B ρ3 p hc3
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, σa, setR_other, hctx.zQ1])
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, σa, setR_other, hctx.zQ2])
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, σa, setR_other, hctx.zQ3])
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, σa, setR_other, hctx.zQ4])
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, σa, setR_other, hctx.zQ5])
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hρBm]; exact hB_le)
              (by omega)
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same, hρBm, hρW]
                  have hB_le_A : Bmg c ≤ Amg c := by unfold Amg OUTmg mgTabBase; omega
                  unfold Wmg Amg at *; omega)
            exact h.out (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same, hρBm, hρW])
          have hBranch := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg cwAIdx) (.reg cwDW))
            (ifE (.sub (.add (.reg cwBIdx) (.const 1)) (.reg cwDW)) (cwEmitCopyReg cwX1 cwX2) mgEmitNeg)
            (ifE (.sub (.add (.reg cwBIdx) (.const 1)) (.reg cwDW)) mgEmitNeg (cwEmitCopyReg cwX1 cwX2))
            ρ3 ρ3 p p (cb B 68000 3)
            (E (Wmg c) (if (decide (j < a) != decide (j ≤ b)) then addSubG (Bmg c) true 0 cSrc cDst cCar
                        else copyRegG (Bmg c) cSrc cDst))
            (hc3 rCF (by decide)) hc3.tz (by decide) (by decide)
            (by simp (disch := decide) only [Ex.AllLe, ρ3, ρ2, ρ1, setR_other, hρA, hρDW]; omega)
            (fun hz1 => by
              have hja : ¬(j < a) := by
                simp (disch := decide) only [Ex.eval, ρ3, ρ2, ρ1, setR_other, hρA, hρDW] at hz1; omega
              have hinner := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.add (.reg cwBIdx) (.const 1)) (.reg cwDW))
                (cwEmitCopyReg cwX1 cwX2) mgEmitNeg ρ3 ρ3 p p (cb B 66000 3)
                (E (Wmg c) (if (decide (j < a) != decide (j ≤ b)) then addSubG (Bmg c) true 0 cSrc cDst cCar
                            else copyRegG (Bmg c) cSrc cDst))
                (hc3 rCF (by decide)) hc3.tz (by decide) (by decide)
                (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ3, ρ2, ρ1, setR_other, hρB, hρDW]; omega)
                (fun hz2 => by
                  have hjb : ¬(j ≤ b) := by
                    simp (disch := decide) only [Ex.eval, ρ3, ρ2, ρ1, setR_other, hρB, hρDW] at hz2; omega
                  simpa [hja, hjb] using hCopy)
                (fun hnz2 => by
                  have hjb : j ≤ b := by
                    simp (disch := decide) only [Ex.eval, ρ3, ρ2, ρ1, setR_other, hρB, hρDW] at hnz2; omega
                  simpa [hja, hjb] using hNeg)
              exact hinner.mono (by
                have hcc : cb B ((Ex.reg cwBIdx).add (.const 1) |>.sub (.reg cwDW)).cc
                    ((Ex.reg cwBIdx).add (.const 1) |>.sub (.reg cwDW)).dd ≤ cb B 400 3 := by
                  simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                have hlin : 6 * B + 6 ≤ cb B 12 3 :=
                  Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                unfold cb at *; omega))
            (fun hnz1 => by
              have hja : j < a := by
                simp (disch := decide) only [Ex.eval, ρ3, ρ2, ρ1, setR_other, hρA, hρDW] at hnz1; omega
              have hinner := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.add (.reg cwBIdx) (.const 1)) (.reg cwDW))
                mgEmitNeg (cwEmitCopyReg cwX1 cwX2) ρ3 ρ3 p p (cb B 66000 3)
                (E (Wmg c) (if (decide (j < a) != decide (j ≤ b)) then addSubG (Bmg c) true 0 cSrc cDst cCar
                            else copyRegG (Bmg c) cSrc cDst))
                (hc3 rCF (by decide)) hc3.tz (by decide) (by decide)
                (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ3, ρ2, ρ1, setR_other, hρB, hρDW]; omega)
                (fun hz2 => by
                  have hjb : ¬(j ≤ b) := by
                    simp (disch := decide) only [Ex.eval, ρ3, ρ2, ρ1, setR_other, hρB, hρDW] at hz2; omega
                  simpa [hja, hjb] using hNeg)
                (fun hnz2 => by
                  have hjb : j ≤ b := by
                    simp (disch := decide) only [Ex.eval, ρ3, ρ2, ρ1, setR_other, hρB, hρDW] at hnz2; omega
                  simpa [hja, hjb] using hCopy)
              exact hinner.mono (by
                have hcc : cb B ((Ex.reg cwBIdx).add (.const 1) |>.sub (.reg cwDW)).cc
                    ((Ex.reg cwBIdx).add (.const 1) |>.sub (.reg cwDW)).dd ≤ cb B 400 3 := by
                  simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                have hlin : 6 * B + 6 ≤ cb B 12 3 :=
                  Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                unfold cb at *; omega))
          have hcl3 := clear_spec (w := encodeQuantumCircuit c) cwX3 ρ3 p
          have hcl3Eq : setR ρ3 cwX3 0 = ρ2 := by
            simp only [ρ3, setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ2, ρ1, ρ, σa, setR_other, hctx.zX3])
          rw [hcl3Eq] at hcl3
          have hcl2 := clear_spec (w := encodeQuantumCircuit c) cwX2 ρ2 p
          have hcl2Eq : setR ρ2 cwX2 0 = ρ1 := by
            simp only [ρ2, setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ1, ρ, σa, setR_other, hctx.zX2])
          rw [hcl2Eq] at hcl2
          have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwX1 ρ1 p
          have hcl1Eq : setR ρ1 cwX1 0 = ρ := by
            simp only [ρ1, setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ, σa, setR_other, hctx.zX1])
          rw [hcl1Eq] at hcl1
          refine ((hs1.seq (hs2.seq (hs3.seq (hBranch.seq (hcl3.seq (hcl2.seq hcl1)))))).mono ?_).out (by simp only [List.nil_append, List.append_nil]; rfl)
          have h620 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
          have hcc : cb B ((Ex.reg cwAIdx).sub (.reg cwDW)).cc ((Ex.reg cwAIdx).sub (.reg cwDW)).dd ≤ cb B 400 3 := by
            simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
          have hlin : 6 * B + 6 ≤ cb B 12 3 :=
            Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have hc3' : 6 * ρ3 cwX3 + 2 ≤ cb B 10 3 := by
            have : ρ3 cwX3 = cCar := by simp [ρ3, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have hc2' : 6 * ρ2 cwX2 + 2 ≤ cb B 10 3 := by
            have : ρ2 cwX2 = cDst := by simp [ρ2, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have hc1' : 6 * ρ1 cwX1 + 2 ≤ cb B 10 3 := by
            have : ρ1 cwX1 = cSrc := by simp [ρ1, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          unfold cb at *; omega)
      refine (hInner.mono ?_).out (by
        simp (disch := decide) only [Ex.eval, σa, setR_other, hctx.rM, E_flatMap])
      exact cb_c (by decide))
  refine (hOuter.mono ?_).out (by
    simp only [Ex.eval, hctx.rM, mgOpStageNG, E_flatMap, t, j])
  exact cb_c (by decide)

/-- Cell emitter for `.mgZ`: given `cwTB = t`, `cwDW = j`, `cwAIdx = a`, `cwBIdx = b`. -/
def mgOpZCell : Stmt NR :=
  .seq (setE cwX1 (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE)))
                        (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwB))))
    (.seq (setE cwX2 (.add (.reg cwX1) (.reg cwSTRIDE)))
      (.seq (setE cwX3 (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwTBYTES))
                             (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwGSCR))))
        (.seq (ifE (cwDiff cwAIdx cwDW)
                (ifE (cwDiff cwBIdx cwDW) (cwEmitCopyReg cwX1 cwX2) mgEmitNeg)
                (ifE (cwDiff cwBIdx cwDW) mgEmitNeg (cwEmitCopyReg cwX1 cwX2)))
          (.seq (clear cwX3) (.seq (clear cwX2) (clear cwX1))))))

def mgOpZ : Stmt NR :=
  loopE cwAIdx cwAC (.reg rM) (loopE cwBIdx cwBC (.reg rM) mgOpZCell)

theorem mgOpZ_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat) (σ : Regs NR)
    (hctx : MgCtx c σ) (ht : σ cwTB < Lmg c) (hj : σ cwDW < Mmg c)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) mgOpZ σ p σ p (cb B 90000 5)
      (E (Wmg c) (mgOpStageNG c (σ cwTB) (.mgZ ⟨σ cwDW, hj⟩))) := by
  obtain ⟨hM_le, hB_le, hC_le, hCL_le, hTB_le, hPS_le, hSTR_le, hOUT_le, hA_le, hW_le⟩ := mg_bounds c B hB
  let t := σ cwTB; let j := σ cwDW
  have ht_le : t ≤ B := by unfold Lmg at ht; omega
  have hj_le : j ≤ B := by omega
  have htab_le : mgTabBase c t + STRIDEmg c ≤ OUTmg c := mgTab_step_le_OUT c ht
  have hOuter := loopE_spec (w := encodeQuantumCircuit c) B cwAIdx cwAC (by decide) (by decide) (by decide)
    (.reg rM) (by decide) (loopE cwBIdx cwBC (.reg rM) mgOpZCell)
    σ p hctx.clean hctx.zAIdx hctx.zAC (by simp [Ex.AllLe, hctx.rM, hM_le])
    85000 4 (by decide)
    (fun a => E (Wmg c) ((List.range (Mmg c)).flatMap fun b =>
      let cellSrc := mgTabBase c t + mgCellOff c a b
      let cellDst := mgTabBase c (t + 1) + mgCellOff c a b
      let car := mgMidScr c t + (a * Mmg c + b) * PSCRmg c
      if (decide (a = j) != decide (b = j)) then addSubG (Bmg c) true 0 cellSrc cellDst car
      else copyRegG (Bmg c) cellSrc cellDst))
    (fun a ha => by
      simp only [Ex.eval, hctx.rM] at ha ⊢
      let σa := setR (setR σ cwAIdx a) cwAC (Mmg c - a)
      have hcσa : Clean σa := (hctx.clean.setR cwAIdx (by decide) _).setR cwAC (by decide) _
      have hInner := loopE_spec (w := encodeQuantumCircuit c) B cwBIdx cwBC (by decide) (by decide) (by decide)
        (.reg rM) (by decide) mgOpZCell
        σa p hcσa
        (by simp (disch := decide) only [σa, setR_other, hctx.zBIdx])
        (by simp (disch := decide) only [σa, setR_other, hctx.zBC])
        (by simp (disch := decide) only [Ex.AllLe, σa, setR_other, hctx.rM]; exact hM_le)
        80000 3 (by decide)
        (fun b => E (Wmg c) (
          let cellSrc := mgTabBase c t + mgCellOff c a b
          let cellDst := mgTabBase c (t + 1) + mgCellOff c a b
          let car := mgMidScr c t + (a * Mmg c + b) * PSCRmg c
          if (decide (a = j) != decide (b = j)) then addSubG (Bmg c) true 0 cellSrc cellDst car
          else copyRegG (Bmg c) cellSrc cellDst))
        (fun b hb => by
          simp (disch := decide) only [Ex.eval, σa, setR_other, hctx.rM] at hb ⊢
          let ρ := setR (setR σa cwBIdx b) cwBC (Mmg c - b)
          have hcρ : Clean ρ := (hcσa.setR cwBIdx (by decide) _).setR cwBC (by decide) _
          have hρA : ρ cwAIdx = a := by simp (disch := decide) only [ρ, σa, setR_other, setR_same]
          have hρB : ρ cwBIdx = b := by simp (disch := decide) only [ρ, setR_other, setR_same]
          have hρM : ρ rM = Mmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.rM]
          have hρBm : ρ cwB = Bmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.cwB]
          have hρTB : ρ cwTB = t := by simp (disch := decide) only [ρ, σa, setR_other]; rfl
          have hρDW : ρ cwDW = j := by simp (disch := decide) only [ρ, σa, setR_other]; rfl
          have hρSTR : ρ cwSTRIDE = STRIDEmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.cwSTRIDE]
          have hρTBY : ρ cwTBYTES = TBYTESmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.cwTBYTES]
          have hρPS : ρ cwGSCR = PSCRmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.cwGSCR]
          have hρW : ρ rW = Wmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.rW]
          have hcell_lt : a * Mmg c + b < CELLSmg c := by
            unfold CELLSmg
            calc a * Mmg c + b < a * Mmg c + Mmg c := Nat.add_lt_add_left hb _
              _ = (a + 1) * Mmg c := by rw [Nat.succ_mul]
              _ ≤ Mmg c * Mmg c := Nat.mul_le_mul_right _ ha
          have hoff_lt : mgCellOff c a b + Bmg c ≤ TBYTESmg c := mgCellOff_lt_TBYTES c ha hb
          have hscr_lt : (a * Mmg c + b) * PSCRmg c + PSCRmg c ≤ CELLSmg c * PSCRmg c := by
            have := Nat.mul_le_mul_right (PSCRmg c) hcell_lt
            rwa [Nat.succ_mul] at this
          let cSrc := mgTabBase c t + mgCellOff c a b
          let cDst := mgTabBase c (t + 1) + mgCellOff c a b
          let cCar := mgMidScr c t + (a * Mmg c + b) * PSCRmg c
          have hcSrc_le : cSrc + Bmg c ≤ OUTmg c := by
            dsimp only [cSrc]; have : TBYTESmg c ≤ STRIDEmg c := by unfold STRIDEmg; omega
            omega
          have hcDst_le : cDst + Bmg c ≤ OUTmg c := by
            dsimp only [cDst]
            have h1 : mgTabBase c (t + 1) ≤ mgTabBase c (Lmg c) := by
              unfold mgTabBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
            unfold OUTmg at *; omega
          have hcCar_le : cCar + PSCRmg c ≤ OUTmg c := by
            dsimp only [cCar]; unfold mgMidScr STRIDEmg at *; omega
          have hs1 := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide)
            (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE)))
                  (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwB)))
            (by decide) ρ p hcρ
            (by simp only [Ex.AllLe, Ex.eval, hρBm, hρTB, hρSTR, hρA, hρM, hρB]
                have h1 : t * STRIDEmg c ≤ OUTmg c := by unfold mgTabBase at htab_le; omega
                have h2 : (a * Mmg c + b) * Bmg c ≤ TBYTESmg c := by unfold mgCellOff at hoff_lt; omega
                dsimp only [cSrc] at hcSrc_le; unfold mgTabBase mgCellOff at hcSrc_le
                omega)
            (by simp (disch := decide) only [ρ, σa, setR_other, hctx.zX1]) cSrc
            (by simp only [Ex.eval, hρBm, hρTB, hρSTR, hρA, hρM, hρB]; rfl)
            (by simp [Ex.cc, Ex.dd])
          let ρ1 := setR ρ cwX1 cSrc
          have hc1 : Clean ρ1 := hcρ.setR cwX1 (by decide) _
          have hs2 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide)
            (.add (.reg cwX1) (.reg cwSTRIDE)) (by decide) ρ1 p hc1
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, setR_same, setR_other, hρSTR]
                have : cSrc + STRIDEmg c = cDst := by dsimp only [cSrc, cDst]; rw [show mgTabBase c (t + 1) = mgTabBase c t + STRIDEmg c by unfold mgTabBase; rw [Nat.succ_mul]; omega]; omega
                omega)
            (by simp (disch := decide) only [ρ1, ρ, σa, setR_other, hctx.zX2]) cDst
            (by simp (disch := decide) only [Ex.eval, ρ1, setR_same, setR_other, hρSTR]
                dsimp only [cSrc, cDst]; rw [show mgTabBase c (t + 1) = mgTabBase c t + STRIDEmg c by unfold mgTabBase; rw [Nat.succ_mul]; omega]; omega)
            (by simp [Ex.cc, Ex.dd])
          let ρ2 := setR ρ1 cwX2 cDst
          have hc2 : Clean ρ2 := hc1.setR cwX2 (by decide) _
          have hs3 := setE_to (w := encodeQuantumCircuit c) B cwX3 (by decide)
            (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwTBYTES))
                  (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwGSCR)))
            (by decide) ρ2 p hc2
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, setR_other, hρBm, hρTB, hρSTR, hρTBY, hρA, hρM, hρB, hρPS]
                have h1 : t * STRIDEmg c ≤ OUTmg c := by unfold mgTabBase at htab_le; omega
                have h2 : (a * Mmg c + b) * PSCRmg c ≤ STRIDEmg c := by unfold STRIDEmg; omega
                dsimp only [cCar] at hcCar_le; unfold mgMidScr mgTabBase at hcCar_le
                omega)
            (by simp (disch := decide) only [ρ2, ρ1, ρ, σa, setR_other, hctx.zX3]) cCar
            (by simp (disch := decide) only [Ex.eval, ρ2, ρ1, setR_other, hρBm, hρTB, hρSTR, hρTBY, hρA, hρM, hρB, hρPS]; rfl)
            (by simp [Ex.cc, Ex.dd])
          let ρ3 := setR ρ2 cwX3 cCar
          have hc3 : Clean ρ3 := hc2.setR cwX3 (by decide) _
          have hCopy : Runs (encodeQuantumCircuit c) (cwEmitCopyReg cwX1 cwX2) ρ3 p ρ3 p (cb B 66000 3)
              (E (Wmg c) (copyRegG (Bmg c) cSrc cDst)) := by
            have h := cwEmitCopyReg_spec (w := encodeQuantumCircuit c) B cwX1 cwX2
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ3 p hc3
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, σa, setR_other, hctx.zQ2])
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, σa, setR_other, hctx.zQ3])
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hρBm]; exact hB_le)
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same, hρBm, hρW]; unfold Wmg Amg at *; omega)
            refine (h.mono (cb_c (by decide))).out (by
              simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same, hρBm, hρW])
          have hNeg : Runs (encodeQuantumCircuit c) mgEmitNeg ρ3 p ρ3 p (cb B 66000 3)
              (E (Wmg c) (addSubG (Bmg c) true 0 cSrc cDst cCar)) := by
            have h := mgEmitNeg_spec (w := encodeQuantumCircuit c) B ρ3 p hc3
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, σa, setR_other, hctx.zQ1])
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, σa, setR_other, hctx.zQ2])
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, σa, setR_other, hctx.zQ3])
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, σa, setR_other, hctx.zQ4])
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, σa, setR_other, hctx.zQ5])
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hρBm]; exact hB_le)
              (by omega)
              (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same, hρBm, hρW]
                  have hB_le_A : Bmg c ≤ Amg c := by unfold Amg OUTmg mgTabBase; omega
                  unfold Wmg Amg at *; omega)
            exact h.out (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same, hρBm, hρW])
          have hBranch := ifE_spec (w := encodeQuantumCircuit c) B (cwDiff cwAIdx cwDW)
            (ifE (cwDiff cwBIdx cwDW) (cwEmitCopyReg cwX1 cwX2) mgEmitNeg)
            (ifE (cwDiff cwBIdx cwDW) mgEmitNeg (cwEmitCopyReg cwX1 cwX2))
            ρ3 ρ3 p p (cb B 68000 3)
            (E (Wmg c) (if (decide (a = j) != decide (b = j)) then addSubG (Bmg c) true 0 cSrc cDst cCar
                        else copyRegG (Bmg c) cSrc cDst))
            (hc3 rCF (by decide)) hc3.tz (by decide) (by decide)
            (by simp (disch := decide) only [cwDiff, Ex.AllLe, Ex.eval, ρ3, ρ2, ρ1, setR_other, hρA, hρDW]; omega)
            (fun hz1 => by
              have haj : a = j := by
                simp (disch := decide) only [cwDiff, Ex.eval, ρ3, ρ2, ρ1, setR_other, hρA, hρDW] at hz1; omega
              have hinner := ifE_spec (w := encodeQuantumCircuit c) B (cwDiff cwBIdx cwDW)
                (cwEmitCopyReg cwX1 cwX2) mgEmitNeg ρ3 ρ3 p p (cb B 66000 3)
                (E (Wmg c) (if (decide (a = j) != decide (b = j)) then addSubG (Bmg c) true 0 cSrc cDst cCar
                            else copyRegG (Bmg c) cSrc cDst))
                (hc3 rCF (by decide)) hc3.tz (by decide) (by decide)
                (by simp (disch := decide) only [cwDiff, Ex.AllLe, Ex.eval, ρ3, ρ2, ρ1, setR_other, hρB, hρDW]; omega)
                (fun hz2 => by
                  have hbj : b = j := by
                    simp (disch := decide) only [cwDiff, Ex.eval, ρ3, ρ2, ρ1, setR_other, hρB, hρDW] at hz2; omega
                  simpa [haj, hbj] using hCopy)
                (fun hnz2 => by
                  have hbj : b ≠ j := by
                    simp (disch := decide) only [cwDiff, Ex.eval, ρ3, ρ2, ρ1, setR_other, hρB, hρDW] at hnz2; omega
                  simpa [haj, hbj] using hNeg)
              exact hinner.mono (by
                have hcc : cb B (cwDiff cwBIdx cwDW).cc (cwDiff cwBIdx cwDW).dd ≤ cb B 400 3 := by
                  simp only [cwDiff, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                have hlin : 6 * B + 6 ≤ cb B 12 3 :=
                  Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                unfold cb at *; omega))
            (fun hnz1 => by
              have haj : a ≠ j := by
                simp (disch := decide) only [cwDiff, Ex.eval, ρ3, ρ2, ρ1, setR_other, hρA, hρDW] at hnz1; omega
              have hinner := ifE_spec (w := encodeQuantumCircuit c) B (cwDiff cwBIdx cwDW)
                mgEmitNeg (cwEmitCopyReg cwX1 cwX2) ρ3 ρ3 p p (cb B 66000 3)
                (E (Wmg c) (if (decide (a = j) != decide (b = j)) then addSubG (Bmg c) true 0 cSrc cDst cCar
                            else copyRegG (Bmg c) cSrc cDst))
                (hc3 rCF (by decide)) hc3.tz (by decide) (by decide)
                (by simp (disch := decide) only [cwDiff, Ex.AllLe, Ex.eval, ρ3, ρ2, ρ1, setR_other, hρB, hρDW]; omega)
                (fun hz2 => by
                  have hbj : b = j := by
                    simp (disch := decide) only [cwDiff, Ex.eval, ρ3, ρ2, ρ1, setR_other, hρB, hρDW] at hz2; omega
                  simpa [haj, hbj] using hNeg)
                (fun hnz2 => by
                  have hbj : b ≠ j := by
                    simp (disch := decide) only [cwDiff, Ex.eval, ρ3, ρ2, ρ1, setR_other, hρB, hρDW] at hnz2; omega
                  simpa [haj, hbj] using hCopy)
              exact hinner.mono (by
                have hcc : cb B (cwDiff cwBIdx cwDW).cc (cwDiff cwBIdx cwDW).dd ≤ cb B 400 3 := by
                  simp only [cwDiff, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                have hlin : 6 * B + 6 ≤ cb B 12 3 :=
                  Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                unfold cb at *; omega))
          have hcl3 := clear_spec (w := encodeQuantumCircuit c) cwX3 ρ3 p
          have hcl3Eq : setR ρ3 cwX3 0 = ρ2 := by
            simp only [ρ3, setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ2, ρ1, ρ, σa, setR_other, hctx.zX3])
          rw [hcl3Eq] at hcl3
          have hcl2 := clear_spec (w := encodeQuantumCircuit c) cwX2 ρ2 p
          have hcl2Eq : setR ρ2 cwX2 0 = ρ1 := by
            simp only [ρ2, setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ1, ρ, σa, setR_other, hctx.zX2])
          rw [hcl2Eq] at hcl2
          have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwX1 ρ1 p
          have hcl1Eq : setR ρ1 cwX1 0 = ρ := by
            simp only [ρ1, setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ, σa, setR_other, hctx.zX1])
          rw [hcl1Eq] at hcl1
          refine ((hs1.seq (hs2.seq (hs3.seq (hBranch.seq (hcl3.seq (hcl2.seq hcl1)))))).mono ?_).out (by simp only [List.nil_append, List.append_nil]; rfl)
          have h620 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
          have hcc : cb B (cwDiff cwAIdx cwDW).cc (cwDiff cwAIdx cwDW).dd ≤ cb B 400 3 := by
            simp only [cwDiff, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
          have hlin : 6 * B + 6 ≤ cb B 12 3 :=
            Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have hc3' : 6 * ρ3 cwX3 + 2 ≤ cb B 10 3 := by
            have : ρ3 cwX3 = cCar := by simp [ρ3, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have hc2' : 6 * ρ2 cwX2 + 2 ≤ cb B 10 3 := by
            have : ρ2 cwX2 = cDst := by simp [ρ2, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have hc1' : 6 * ρ1 cwX1 + 2 ≤ cb B 10 3 := by
            have : ρ1 cwX1 = cSrc := by simp [ρ1, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          unfold cb at *; omega)
      refine (hInner.mono ?_).out (by
        simp (disch := decide) only [Ex.eval, σa, setR_other, hctx.rM, E_flatMap])
      exact cb_c (by decide))
  refine (hOuter.mono ?_).out (by
    simp only [Ex.eval, hctx.rM, mgOpStageNG, E_flatMap, t, j])
  exact cb_c (by decide)

/-- Cell emitter for `.mgGHH`: swaps row `j ↔ j+1` via `cwW` and negates column `b = j`. -/
def mgOpGHHCell : Stmt NR :=
  .seq (mgSetSwap2 cwAIdx cwW)
    (.seq (setE cwX1 (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE)))
                          (.mul (.add (.mul (.reg cwW) (.reg rM)) (.reg cwBIdx)) (.reg cwB))))
      (.seq (setE cwX2 (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwSTRIDE))
                            (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwB))))
        (.seq (setE cwX3 (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwTBYTES))
                               (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwGSCR))))
          (.seq (ifE (cwDiff cwBIdx cwDW) mgEmitNeg (cwEmitCopyReg cwX1 cwX2))
            (.seq (clear cwX3) (.seq (clear cwX2) (.seq (clear cwX1) (clear cwW))))))))

def mgOpGHH : Stmt NR :=
  loopE cwAIdx cwAC (.reg rM) (loopE cwBIdx cwBC (.reg rM) mgOpGHHCell)

theorem mgOpGHH_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat) (σ : Regs NR)
    (hctx : MgCtx c σ) (ht : σ cwTB < Lmg c) (hj : σ cwDW + 1 < Mmg c)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) mgOpGHH σ p σ p (cb B 90000 5)
      (E (Wmg c) (mgOpStageNG c (σ cwTB) (.mgGHH ⟨σ cwDW, by omega⟩ hj))) := by
  obtain ⟨hM_le, hB_le, hC_le, hCL_le, hTB_le, hPS_le, hSTR_le, hOUT_le, hA_le, hW_le⟩ := mg_bounds c B hB
  let t := σ cwTB; let j := σ cwDW
  have ht_le : t ≤ B := by unfold Lmg at ht; omega
  have hj_le : j + 1 ≤ B := by omega
  have htab_le : mgTabBase c t + STRIDEmg c ≤ OUTmg c := mgTab_step_le_OUT c ht
  have hOuter := loopE_spec (w := encodeQuantumCircuit c) B cwAIdx cwAC (by decide) (by decide) (by decide)
    (.reg rM) (by decide) (loopE cwBIdx cwBC (.reg rM) mgOpGHHCell)
    σ p hctx.clean hctx.zAIdx hctx.zAC (by simp [Ex.AllLe, hctx.rM, hM_le])
    85000 4 (by decide)
    (fun a => E (Wmg c) ((List.range (Mmg c)).flatMap fun b =>
      let a' := swap2Nat j (j + 1) a
      let cellSrc := mgTabBase c t + mgCellOff c a' b
      let cellDst := mgTabBase c (t + 1) + mgCellOff c a b
      let car := mgMidScr c t + (a * Mmg c + b) * PSCRmg c
      if b = j then addSubG (Bmg c) true 0 cellSrc cellDst car
      else copyRegG (Bmg c) cellSrc cellDst))
    (fun a ha => by
      simp only [Ex.eval, hctx.rM] at ha ⊢
      let σa := setR (setR σ cwAIdx a) cwAC (Mmg c - a)
      have hcσa : Clean σa := (hctx.clean.setR cwAIdx (by decide) _).setR cwAC (by decide) _
      have hInner := loopE_spec (w := encodeQuantumCircuit c) B cwBIdx cwBC (by decide) (by decide) (by decide)
        (.reg rM) (by decide) mgOpGHHCell
        σa p hcσa
        (by simp (disch := decide) only [σa, setR_other, hctx.zBIdx])
        (by simp (disch := decide) only [σa, setR_other, hctx.zBC])
        (by simp (disch := decide) only [Ex.AllLe, σa, setR_other, hctx.rM]; exact hM_le)
        80000 3 (by decide)
        (fun b => E (Wmg c) (
          let a' := swap2Nat j (j + 1) a
          let cellSrc := mgTabBase c t + mgCellOff c a' b
          let cellDst := mgTabBase c (t + 1) + mgCellOff c a b
          let car := mgMidScr c t + (a * Mmg c + b) * PSCRmg c
          if b = j then addSubG (Bmg c) true 0 cellSrc cellDst car
          else copyRegG (Bmg c) cellSrc cellDst))
        (fun b hb => by
          simp (disch := decide) only [Ex.eval, σa, setR_other, hctx.rM] at hb ⊢
          let ρ := setR (setR σa cwBIdx b) cwBC (Mmg c - b)
          have hcρ : Clean ρ := (hcσa.setR cwBIdx (by decide) _).setR cwBC (by decide) _
          have hρA : ρ cwAIdx = a := by simp (disch := decide) only [ρ, σa, setR_other, setR_same]
          have hρB : ρ cwBIdx = b := by simp (disch := decide) only [ρ, setR_other, setR_same]
          have hρM : ρ rM = Mmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.rM]
          have hρBm : ρ cwB = Bmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.cwB]
          have hρTB : ρ cwTB = t := by simp (disch := decide) only [ρ, σa, setR_other]; rfl
          have hρDW : ρ cwDW = j := by simp (disch := decide) only [ρ, σa, setR_other]; rfl
          have hρSTR : ρ cwSTRIDE = STRIDEmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.cwSTRIDE]
          have hρTBY : ρ cwTBYTES = TBYTESmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.cwTBYTES]
          have hρPS : ρ cwGSCR = PSCRmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.cwGSCR]
          have hρW : ρ rW = Wmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.rW]
          let a' := swap2Nat j (j + 1) a
          have ha'_lt : a' < Mmg c := by
            dsimp only [a', swap2Nat]; split; · omega
            · split <;> omega
          have hcell_lt : a * Mmg c + b < CELLSmg c := by
            unfold CELLSmg
            calc a * Mmg c + b < a * Mmg c + Mmg c := Nat.add_lt_add_left hb _
              _ = (a + 1) * Mmg c := by rw [Nat.succ_mul]
              _ ≤ Mmg c * Mmg c := Nat.mul_le_mul_right _ ha
          have hcell'_lt : a' * Mmg c + b < CELLSmg c := by
            unfold CELLSmg
            calc a' * Mmg c + b < a' * Mmg c + Mmg c := Nat.add_lt_add_left hb _
              _ = (a' + 1) * Mmg c := by rw [Nat.succ_mul]
              _ ≤ Mmg c * Mmg c := Nat.mul_le_mul_right _ ha'_lt
          have hoff_lt : mgCellOff c a b + Bmg c ≤ TBYTESmg c := mgCellOff_lt_TBYTES c ha hb
          have hoff'_lt : mgCellOff c a' b + Bmg c ≤ TBYTESmg c := mgCellOff_lt_TBYTES c ha'_lt hb
          have hscr_lt : (a * Mmg c + b) * PSCRmg c + PSCRmg c ≤ CELLSmg c * PSCRmg c := by
            have := Nat.mul_le_mul_right (PSCRmg c) hcell_lt
            rwa [Nat.succ_mul] at this
          let cSrc := mgTabBase c t + mgCellOff c a' b
          let cDst := mgTabBase c (t + 1) + mgCellOff c a b
          let cCar := mgMidScr c t + (a * Mmg c + b) * PSCRmg c
          have hcSrc_le : cSrc + Bmg c ≤ OUTmg c := by
            dsimp only [cSrc]; have : TBYTESmg c ≤ STRIDEmg c := by unfold STRIDEmg; omega
            omega
          have hcDst_le : cDst + Bmg c ≤ OUTmg c := by
            dsimp only [cDst]
            have h1 : mgTabBase c (t + 1) ≤ mgTabBase c (Lmg c) := by
              unfold mgTabBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
            unfold OUTmg at *; omega
          have hcCar_le : cCar + PSCRmg c ≤ OUTmg c := by
            dsimp only [cCar]; unfold mgMidScr STRIDEmg at *; omega
          have hsw := mgSetSwap2_spec (w := encodeQuantumCircuit c) B cwAIdx cwW
            (by decide) (by decide) ρ p hcρ
            (by simp (disch := decide) only [ρ, σa, setR_other, hctx.zW])
            (by rw [hρA]; omega) (by rw [hρDW]; omega)
          rw [hρA, hρDW] at hsw
          let ρ0 := setR ρ cwW a'
          have hc0 : Clean ρ0 := hcρ.setR cwW (by decide) _
          have hs1 := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide)
            (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE)))
                  (.mul (.add (.mul (.reg cwW) (.reg rM)) (.reg cwBIdx)) (.reg cwB)))
            (by decide) ρ0 p hc0
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ0, setR_same, setR_other, hρBm, hρTB, hρSTR, hρM, hρB]
                have h1 : t * STRIDEmg c ≤ OUTmg c := by unfold mgTabBase at htab_le; omega
                have h2 : (a' * Mmg c + b) * Bmg c ≤ TBYTESmg c := by unfold mgCellOff at hoff'_lt; omega
                dsimp only [cSrc] at hcSrc_le; unfold mgTabBase mgCellOff at hcSrc_le
                omega)
            (by simp (disch := decide) only [ρ0, ρ, σa, setR_other, hctx.zX1]) cSrc
            (by simp (disch := decide) only [Ex.eval, ρ0, setR_same, setR_other, hρBm, hρTB, hρSTR, hρM, hρB]; rfl)
            (by simp [Ex.cc, Ex.dd])
          let ρ1 := setR ρ0 cwX1 cSrc
          have hc1 : Clean ρ1 := hc0.setR cwX1 (by decide) _
          have hs2 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide)
            (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwSTRIDE))
                  (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwB)))
            (by decide) ρ1 p hc1
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, ρ0, setR_other, hρBm, hρTB, hρSTR, hρA, hρM, hρB]
                have h1 : t * STRIDEmg c ≤ OUTmg c := by unfold mgTabBase at htab_le; omega
                have h2 : (a * Mmg c + b) * Bmg c ≤ TBYTESmg c := by unfold mgCellOff at hoff_lt; omega
                dsimp only [cDst] at hcDst_le; rw [show mgTabBase c (t + 1) = mgTabBase c t + STRIDEmg c by unfold mgTabBase; rw [Nat.succ_mul]; omega] at hcDst_le; unfold mgTabBase mgCellOff at hcDst_le
                omega)
            (by simp (disch := decide) only [ρ1, ρ0, ρ, σa, setR_other, hctx.zX2]) cDst
            (by simp (disch := decide) only [Ex.eval, ρ1, ρ0, setR_other, hρBm, hρTB, hρSTR, hρA, hρM, hρB]
                dsimp only [cDst]; rw [show mgTabBase c (t + 1) = mgTabBase c t + STRIDEmg c by unfold mgTabBase; rw [Nat.succ_mul]; omega]; unfold mgTabBase mgCellOff; omega)
            (by simp [Ex.cc, Ex.dd])
          let ρ2 := setR ρ1 cwX2 cDst
          have hc2 : Clean ρ2 := hc1.setR cwX2 (by decide) _
          have hs3 := setE_to (w := encodeQuantumCircuit c) B cwX3 (by decide)
            (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwTBYTES))
                  (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwGSCR)))
            (by decide) ρ2 p hc2
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, ρ0, setR_other, hρBm, hρTB, hρSTR, hρTBY, hρA, hρM, hρB, hρPS]
                have h1 : t * STRIDEmg c ≤ OUTmg c := by unfold mgTabBase at htab_le; omega
                have h2 : (a * Mmg c + b) * PSCRmg c ≤ STRIDEmg c := by unfold STRIDEmg; omega
                dsimp only [cCar] at hcCar_le; unfold mgMidScr mgTabBase at hcCar_le
                omega)
            (by simp (disch := decide) only [ρ2, ρ1, ρ0, ρ, σa, setR_other, hctx.zX3]) cCar
            (by simp (disch := decide) only [Ex.eval, ρ2, ρ1, ρ0, setR_other, hρBm, hρTB, hρSTR, hρTBY, hρA, hρM, hρB, hρPS]; rfl)
            (by simp [Ex.cc, Ex.dd])
          let ρ3 := setR ρ2 cwX3 cCar
          have hc3 : Clean ρ3 := hc2.setR cwX3 (by decide) _
          have hBranch := ifE_spec (w := encodeQuantumCircuit c) B (cwDiff cwBIdx cwDW)
            mgEmitNeg (cwEmitCopyReg cwX1 cwX2) ρ3 ρ3 p p (cb B 66000 3)
            (E (Wmg c) (if b = j then addSubG (Bmg c) true 0 cSrc cDst cCar
                        else copyRegG (Bmg c) cSrc cDst))
            (hc3 rCF (by decide)) hc3.tz (by decide) (by decide)
            (by simp (disch := decide) only [cwDiff, Ex.AllLe, Ex.eval, ρ3, ρ2, ρ1, ρ0, setR_other, hρB, hρDW]; omega)
            (fun hz => by
              have hbj : b = j := by
                simp (disch := decide) only [cwDiff, Ex.eval, ρ3, ρ2, ρ1, ρ0, setR_other, hρB, hρDW] at hz; omega
              simp only [hbj, ↓reduceIte]
              have h := mgEmitNeg_spec (w := encodeQuantumCircuit c) B ρ3 p hc3
                (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, ρ, σa, setR_other, hctx.zQ1])
                (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, ρ, σa, setR_other, hctx.zQ2])
                (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, ρ, σa, setR_other, hctx.zQ3])
                (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, ρ, σa, setR_other, hctx.zQ4])
                (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, ρ, σa, setR_other, hctx.zQ5])
                (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other, hρBm]; exact hB_le)
                (by omega)
                (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hρBm, hρW]
                    have hB_le_A : Bmg c ≤ Amg c := by unfold Amg OUTmg mgTabBase; omega
                    unfold Wmg Amg at *; omega)
              exact h.out (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hρBm, hρW]))
            (fun hnz => by
              have hbj : b ≠ j := by
                simp (disch := decide) only [cwDiff, Ex.eval, ρ3, ρ2, ρ1, ρ0, setR_other, hρB, hρDW] at hnz; omega
              simp only [hbj, ↓reduceIte]
              have h := cwEmitCopyReg_spec (w := encodeQuantumCircuit c) B cwX1 cwX2
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ3 p hc3
                (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, ρ, σa, setR_other, hctx.zQ2])
                (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, ρ, σa, setR_other, hctx.zQ3])
                (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other, hρBm]; exact hB_le)
                (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hρBm, hρW]; unfold Wmg Amg at *; omega)
              refine (h.mono (cb_c (by decide))).out (by
                simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hρBm, hρW]))
          have hcl3 := clear_spec (w := encodeQuantumCircuit c) cwX3 ρ3 p
          have hcl3Eq : setR ρ3 cwX3 0 = ρ2 := by
            simp only [ρ3, setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ2, ρ1, ρ0, ρ, σa, setR_other, hctx.zX3])
          rw [hcl3Eq] at hcl3
          have hcl2 := clear_spec (w := encodeQuantumCircuit c) cwX2 ρ2 p
          have hcl2Eq : setR ρ2 cwX2 0 = ρ1 := by
            simp only [ρ2, setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ1, ρ0, ρ, σa, setR_other, hctx.zX2])
          rw [hcl2Eq] at hcl2
          have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwX1 ρ1 p
          have hcl1Eq : setR ρ1 cwX1 0 = ρ0 := by
            simp only [ρ1, setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ0, ρ, σa, setR_other, hctx.zX1])
          rw [hcl1Eq] at hcl1
          have hcl0 := clear_spec (w := encodeQuantumCircuit c) cwW ρ0 p
          have hcl0Eq : setR ρ0 cwW 0 = ρ := by
            simp only [ρ0, setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ, σa, setR_other, hctx.zW])
          rw [hcl0Eq] at hcl0
          refine ((hsw.seq (hs1.seq (hs2.seq (hs3.seq (hBranch.seq (hcl3.seq (hcl2.seq (hcl1.seq hcl0)))))))).mono ?_).out (by simp only [List.nil_append, List.append_nil]; rfl)
          have h2500 := cb_d (B := B) (c := 2500) (d := 2) (d' := 3) (by decide)
          have h620 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
          have hcc : cb B (cwDiff cwBIdx cwDW).cc (cwDiff cwBIdx cwDW).dd ≤ cb B 400 3 := by
            simp only [cwDiff, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
          have hlin : 6 * B + 6 ≤ cb B 12 3 :=
            Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have hc3' : 6 * ρ3 cwX3 + 2 ≤ cb B 10 3 := by
            have : ρ3 cwX3 = cCar := by simp [ρ3, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have hc2' : 6 * ρ2 cwX2 + 2 ≤ cb B 10 3 := by
            have : ρ2 cwX2 = cDst := by simp [ρ2, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have hc1' : 6 * ρ1 cwX1 + 2 ≤ cb B 10 3 := by
            have : ρ1 cwX1 = cSrc := by simp [ρ1, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have hc0' : 6 * ρ0 cwW + 2 ≤ cb B 10 3 := by
            have : ρ0 cwW = a' := by simp [ρ0, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          unfold cb at *; omega)
      refine (hInner.mono ?_).out (by
        simp (disch := decide) only [Ex.eval, σa, setR_other, hctx.rM, E_flatMap])
      exact cb_c (by decide))
  refine (hOuter.mono ?_).out (by
    simp only [Ex.eval, hctx.rM, mgOpStageNG, E_flatMap, t, j])
  exact cb_c (by decide)

/-- Cell emitter for `.mgFSWAP`: swaps both row `a` and column `b` across `j ↔ j+1`. -/
def mgOpFSWAPCell : Stmt NR :=
  .seq (mgSetSwap2 cwAIdx cwW)
    (.seq (mgSetSwap2 cwBIdx cwWC)
      (.seq (setE cwX1 (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE)))
                            (.mul (.add (.mul (.reg cwW) (.reg rM)) (.reg cwWC)) (.reg cwB))))
        (.seq (setE cwX2 (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwSTRIDE))
                              (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwB))))
          (.seq (cwEmitCopyReg cwX1 cwX2)
            (.seq (clear cwX2) (.seq (clear cwX1) (.seq (clear cwWC) (clear cwW))))))))

def mgOpFSWAP : Stmt NR :=
  loopE cwAIdx cwAC (.reg rM) (loopE cwBIdx cwBC (.reg rM) mgOpFSWAPCell)

theorem mgOpFSWAP_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat) (σ : Regs NR)
    (hctx : MgCtx c σ) (ht : σ cwTB < Lmg c) (hj : σ cwDW + 1 < Mmg c)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) mgOpFSWAP σ p σ p (cb B 90000 5)
      (E (Wmg c) (mgOpStageNG c (σ cwTB) (.mgFSWAP ⟨σ cwDW, by omega⟩ hj))) := by
  obtain ⟨hM_le, hB_le, hC_le, hCL_le, hTB_le, hPS_le, hSTR_le, hOUT_le, hA_le, hW_le⟩ := mg_bounds c B hB
  let t := σ cwTB; let j := σ cwDW
  have ht_le : t ≤ B := by unfold Lmg at ht; omega
  have hj_le : j + 1 ≤ B := by omega
  have htab_le : mgTabBase c t + STRIDEmg c ≤ OUTmg c := mgTab_step_le_OUT c ht
  have hOuter := loopE_spec (w := encodeQuantumCircuit c) B cwAIdx cwAC (by decide) (by decide) (by decide)
    (.reg rM) (by decide) (loopE cwBIdx cwBC (.reg rM) mgOpFSWAPCell)
    σ p hctx.clean hctx.zAIdx hctx.zAC (by simp [Ex.AllLe, hctx.rM, hM_le])
    85000 4 (by decide)
    (fun a => E (Wmg c) ((List.range (Mmg c)).flatMap fun b =>
      let a' := swap2Nat j (j + 1) a
      let b' := swap2Nat j (j + 1) b
      copyRegG (Bmg c) (mgTabBase c t + mgCellOff c a' b') (mgTabBase c (t + 1) + mgCellOff c a b)))
    (fun a ha => by
      simp only [Ex.eval, hctx.rM] at ha ⊢
      let σa := setR (setR σ cwAIdx a) cwAC (Mmg c - a)
      have hcσa : Clean σa := (hctx.clean.setR cwAIdx (by decide) _).setR cwAC (by decide) _
      have hInner := loopE_spec (w := encodeQuantumCircuit c) B cwBIdx cwBC (by decide) (by decide) (by decide)
        (.reg rM) (by decide) mgOpFSWAPCell
        σa p hcσa
        (by simp (disch := decide) only [σa, setR_other, hctx.zBIdx])
        (by simp (disch := decide) only [σa, setR_other, hctx.zBC])
        (by simp (disch := decide) only [Ex.AllLe, σa, setR_other, hctx.rM]; exact hM_le)
        80000 3 (by decide)
        (fun b => E (Wmg c) (
          let a' := swap2Nat j (j + 1) a
          let b' := swap2Nat j (j + 1) b
          copyRegG (Bmg c) (mgTabBase c t + mgCellOff c a' b') (mgTabBase c (t + 1) + mgCellOff c a b)))
        (fun b hb => by
          simp (disch := decide) only [Ex.eval, σa, setR_other, hctx.rM] at hb ⊢
          let ρ := setR (setR σa cwBIdx b) cwBC (Mmg c - b)
          have hcρ : Clean ρ := (hcσa.setR cwBIdx (by decide) _).setR cwBC (by decide) _
          have hρA : ρ cwAIdx = a := by simp (disch := decide) only [ρ, σa, setR_other, setR_same]
          have hρB : ρ cwBIdx = b := by simp (disch := decide) only [ρ, setR_other, setR_same]
          have hρM : ρ rM = Mmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.rM]
          have hρBm : ρ cwB = Bmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.cwB]
          have hρTB : ρ cwTB = t := by simp (disch := decide) only [ρ, σa, setR_other]; rfl
          have hρDW : ρ cwDW = j := by simp (disch := decide) only [ρ, σa, setR_other]; rfl
          have hρSTR : ρ cwSTRIDE = STRIDEmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.cwSTRIDE]
          have hρW : ρ rW = Wmg c := by simp (disch := decide) only [ρ, σa, setR_other, hctx.rW]
          let a' := swap2Nat j (j + 1) a
          let b' := swap2Nat j (j + 1) b
          have ha'_lt : a' < Mmg c := by
            dsimp only [a', swap2Nat]; split; · omega
            · split <;> omega
          have hb'_lt : b' < Mmg c := by
            dsimp only [b', swap2Nat]; split; · omega
            · split <;> omega
          have hcell_lt : a * Mmg c + b < CELLSmg c := by
            unfold CELLSmg
            calc a * Mmg c + b < a * Mmg c + Mmg c := Nat.add_lt_add_left hb _
              _ = (a + 1) * Mmg c := by rw [Nat.succ_mul]
              _ ≤ Mmg c * Mmg c := Nat.mul_le_mul_right _ ha
          have hcell'_lt : a' * Mmg c + b' < CELLSmg c := by
            unfold CELLSmg
            calc a' * Mmg c + b' < a' * Mmg c + Mmg c := Nat.add_lt_add_left hb'_lt _
              _ = (a' + 1) * Mmg c := by rw [Nat.succ_mul]
              _ ≤ Mmg c * Mmg c := Nat.mul_le_mul_right _ ha'_lt
          have hoff_lt : mgCellOff c a b + Bmg c ≤ TBYTESmg c := mgCellOff_lt_TBYTES c ha hb
          have hoff'_lt : mgCellOff c a' b' + Bmg c ≤ TBYTESmg c := mgCellOff_lt_TBYTES c ha'_lt hb'_lt
          let cSrc := mgTabBase c t + mgCellOff c a' b'
          let cDst := mgTabBase c (t + 1) + mgCellOff c a b
          have hcSrc_le : cSrc + Bmg c ≤ OUTmg c := by
            dsimp only [cSrc]; have : TBYTESmg c ≤ STRIDEmg c := by unfold STRIDEmg; omega
            omega
          have hcDst_le : cDst + Bmg c ≤ OUTmg c := by
            dsimp only [cDst]
            have h1 : mgTabBase c (t + 1) ≤ mgTabBase c (Lmg c) := by
              unfold mgTabBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
            unfold OUTmg at *; omega
          have hsw1 := mgSetSwap2_spec (w := encodeQuantumCircuit c) B cwAIdx cwW
            (by decide) (by decide) ρ p hcρ
            (by simp (disch := decide) only [ρ, σa, setR_other, hctx.zW])
            (by rw [hρA]; omega) (by rw [hρDW]; omega)
          rw [hρA, hρDW] at hsw1
          let ρ0 := setR ρ cwW a'
          have hc0 : Clean ρ0 := hcρ.setR cwW (by decide) _
          have hsw2 := mgSetSwap2_spec (w := encodeQuantumCircuit c) B cwBIdx cwWC
            (by decide) (by decide) ρ0 p hc0
            (by simp (disch := decide) only [ρ0, ρ, σa, setR_other, hctx.zWC])
            (by simp (disch := decide) only [ρ0, setR_other, hρB]; omega)
            (by simp (disch := decide) only [ρ0, setR_other, hρDW]; omega)
          simp (disch := decide) only [ρ0, setR_other, hρB, hρDW] at hsw2
          let ρ0' := setR ρ0 cwWC b'
          have hc0' : Clean ρ0' := hc0.setR cwWC (by decide) _
          have hs1 := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide)
            (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE)))
                  (.mul (.add (.mul (.reg cwW) (.reg rM)) (.reg cwWC)) (.reg cwB)))
            (by decide) ρ0' p hc0'
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ0', ρ0, setR_same, setR_other, hρBm, hρTB, hρSTR, hρM]
                have h1 : t * STRIDEmg c ≤ OUTmg c := by unfold mgTabBase at htab_le; omega
                have h2 : (a' * Mmg c + b') * Bmg c ≤ TBYTESmg c := by unfold mgCellOff at hoff'_lt; omega
                dsimp only [cSrc] at hcSrc_le; unfold mgTabBase mgCellOff at hcSrc_le
                omega)
            (by simp (disch := decide) only [ρ0', ρ0, ρ, σa, setR_other, hctx.zX1]) cSrc
            (by simp (disch := decide) only [Ex.eval, ρ0', ρ0, setR_same, setR_other, hρBm, hρTB, hρSTR, hρM]; rfl)
            (by simp [Ex.cc, Ex.dd])
          let ρ1 := setR ρ0' cwX1 cSrc
          have hc1 : Clean ρ1 := hc0'.setR cwX1 (by decide) _
          have hs2 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide)
            (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwSTRIDE))
                  (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwB)))
            (by decide) ρ1 p hc1
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, ρ0', ρ0, setR_other, hρBm, hρTB, hρSTR, hρA, hρM, hρB]
                have h1 : t * STRIDEmg c ≤ OUTmg c := by unfold mgTabBase at htab_le; omega
                have h2 : (a * Mmg c + b) * Bmg c ≤ TBYTESmg c := by unfold mgCellOff at hoff_lt; omega
                dsimp only [cDst] at hcDst_le; rw [show mgTabBase c (t + 1) = mgTabBase c t + STRIDEmg c by unfold mgTabBase; rw [Nat.succ_mul]; omega] at hcDst_le; unfold mgTabBase mgCellOff at hcDst_le
                omega)
            (by simp (disch := decide) only [ρ1, ρ0', ρ0, ρ, σa, setR_other, hctx.zX2]) cDst
            (by simp (disch := decide) only [Ex.eval, ρ1, ρ0', ρ0, setR_other, hρBm, hρTB, hρSTR, hρA, hρM, hρB]
                dsimp only [cDst]; rw [show mgTabBase c (t + 1) = mgTabBase c t + STRIDEmg c by unfold mgTabBase; rw [Nat.succ_mul]; omega]; unfold mgTabBase mgCellOff; omega)
            (by simp [Ex.cc, Ex.dd])
          let ρ2 := setR ρ1 cwX2 cDst
          have hc2 : Clean ρ2 := hc1.setR cwX2 (by decide) _
          have hcp := cwEmitCopyReg_spec (w := encodeQuantumCircuit c) B cwX1 cwX2
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 p hc2
            (by simp (disch := decide) only [ρ2, ρ1, ρ0', ρ0, ρ, σa, setR_other, hctx.zQ2])
            (by simp (disch := decide) only [ρ2, ρ1, ρ0', ρ0, ρ, σa, setR_other, hctx.zQ3])
            (by simp (disch := decide) only [ρ2, ρ1, ρ0', ρ0, setR_other, hρBm]; exact hB_le)
            (by simp (disch := decide) only [ρ2, ρ1, ρ0', ρ0, setR_other, setR_same, hρBm, hρW]; unfold Wmg Amg at *; omega)
          have hcl2 := clear_spec (w := encodeQuantumCircuit c) cwX2 ρ2 p
          have hcl2Eq : setR ρ2 cwX2 0 = ρ1 := by
            simp only [ρ2, setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ1, ρ0', ρ0, ρ, σa, setR_other, hctx.zX2])
          rw [hcl2Eq] at hcl2
          have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwX1 ρ1 p
          have hcl1Eq : setR ρ1 cwX1 0 = ρ0' := by
            simp only [ρ1, setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ0', ρ0, ρ, σa, setR_other, hctx.zX1])
          rw [hcl1Eq] at hcl1
          have hcl0' := clear_spec (w := encodeQuantumCircuit c) cwWC ρ0' p
          have hcl0'Eq : setR ρ0' cwWC 0 = ρ0 := by
            simp only [ρ0', setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ0, ρ, σa, setR_other, hctx.zWC])
          rw [hcl0'Eq] at hcl0'
          have hcl0 := clear_spec (w := encodeQuantumCircuit c) cwW ρ0 p
          have hcl0Eq : setR ρ0 cwW 0 = ρ := by
            simp only [ρ0, setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ, σa, setR_other, hctx.zW])
          rw [hcl0Eq] at hcl0
          refine ((hsw1.seq (hsw2.seq (hs1.seq (hs2.seq (hcp.seq (hcl2.seq (hcl1.seq (hcl0'.seq hcl0)))))))).mono ?_).out (by
            simp (disch := decide) only [ρ2, ρ1, ρ0', ρ0, setR_other, setR_same, hρBm, hρW,
              List.nil_append, List.append_nil]; rfl)
          have h2500 := cb_d (B := B) (c := 2500) (d := 2) (d' := 3) (by decide)
          have h620 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
          have hc2' : 6 * ρ2 cwX2 + 2 ≤ cb B 10 3 := by
            have : ρ2 cwX2 = cDst := by simp [ρ2, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have hc1' : 6 * ρ1 cwX1 + 2 ≤ cb B 10 3 := by
            have : ρ1 cwX1 = cSrc := by simp [ρ1, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have hc0'' : 6 * ρ0' cwWC + 2 ≤ cb B 10 3 := by
            have : ρ0' cwWC = b' := by simp [ρ0', setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have hc0' : 6 * ρ0 cwW + 2 ≤ cb B 10 3 := by
            have : ρ0 cwW = a' := by simp [ρ0, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          unfold cb at *; omega)
      refine (hInner.mono ?_).out (by
        simp (disch := decide) only [Ex.eval, σa, setR_other, hctx.rM, E_flatMap])
      exact cb_c (by decide))
  refine (hOuter.mono ?_).out (by
    simp only [Ex.eval, hctx.rM, mgOpStageNG, E_flatMap, t, j])
  exact cb_c (by decide)

private theorem ex_eval_congr {e : Ex NR} {σ₁ σ₂ : Regs NR}
    (h : ∀ r ∈ e.regs, σ₁ r = σ₂ r) : e.eval σ₁ = e.eval σ₂ := by
  induction e with
  | const k => rfl
  | reg r => exact h r (by simp [Ex.regs])
  | add a b iha ihb =>
    simp only [Ex.eval]
    rw [iha (fun r hr => h r (by simp [Ex.regs, hr])), ihb (fun r hr => h r (by simp [Ex.regs, hr]))]
  | sub a b iha ihb =>
    simp only [Ex.eval]
    rw [iha (fun r hr => h r (by simp [Ex.regs, hr])), ihb (fun r hr => h r (by simp [Ex.regs, hr]))]
  | mul a b iha ihb =>
    simp only [Ex.eval]
    rw [iha (fun r hr => h r (by simp [Ex.regs, hr])), ihb (fun r hr => h r (by simp [Ex.regs, hr]))]

private theorem ex_allLe_congr {e : Ex NR} {σ₁ σ₂ : Regs NR} {B : Nat}
    (h : ∀ r ∈ e.regs, σ₁ r = σ₂ r) : e.AllLe σ₁ B ↔ e.AllLe σ₂ B := by
  induction e with
  | const k => simp [Ex.AllLe]
  | reg r => simp [Ex.AllLe, h r (by simp [Ex.regs])]
  | add a b iha ihb =>
    have ha : ∀ r ∈ a.regs, σ₁ r = σ₂ r := fun r hr => h r (by simp [Ex.regs, hr])
    have hb : ∀ r ∈ b.regs, σ₁ r = σ₂ r := fun r hr => h r (by simp [Ex.regs, hr])
    simp only [Ex.AllLe, ex_eval_congr ha, ex_eval_congr hb, iha ha, ihb hb]
  | sub a b iha ihb =>
    have ha : ∀ r ∈ a.regs, σ₁ r = σ₂ r := fun r hr => h r (by simp [Ex.regs, hr])
    have hb : ∀ r ∈ b.regs, σ₁ r = σ₂ r := fun r hr => h r (by simp [Ex.regs, hr])
    simp only [Ex.AllLe, iha ha, ihb hb]
  | mul a b iha ihb =>
    have ha : ∀ r ∈ a.regs, σ₁ r = σ₂ r := fun r hr => h r (by simp [Ex.regs, hr])
    have hb : ∀ r ∈ b.regs, σ₁ r = σ₂ r := fun r hr => h r (by simp [Ex.regs, hr])
    simp only [Ex.AllLe, ex_eval_congr ha, ex_eval_congr hb, iha ha, ihb hb]

/-- Reusable helper: evaluate `(eX, eY, eOut, eCar)` into `(cwX1, cwX2, cwX3, cwX4)`,
    emit `addSubG B sub`, and clear `(cwX4, cwX3, cwX2, cwX1)`. -/
def mgEmitAddSubEx (sub : Bool) (eX eY eOut eCar : Ex NR) : Stmt NR :=
  .seq (setE cwX1 eX)
    (.seq (setE cwX2 eY)
      (.seq (setE cwX3 eOut)
        (.seq (setE cwX4 eCar)
          (.seq (if sub then .seq (.inc cwQ1) (.seq (cwEmitAddSub cwQ1 cwX1 cwX2 cwX3 cwX4) (.dec cwQ1))
                 else cwEmitAddSub cwQ1 cwX1 cwX2 cwX3 cwX4)
            (.seq (clear cwX4) (.seq (clear cwX3) (.seq (clear cwX2) (clear cwX1))))))))

private theorem mgEmitAddSubEx_spec {w : List OutSym} (B : Nat) (sub : Bool)
    (eX eY eOut eCar : Ex NR)
    (hgX : Good eX) (hgY : Good eY) (hgO : Good eOut) (hgC : Good eCar)
    (hdY : cwX1 ∉ eY.regs)
    (hdO : cwX1 ∉ eOut.regs ∧ cwX2 ∉ eOut.regs)
    (hdC : cwX1 ∉ eCar.regs ∧ cwX2 ∉ eCar.regs ∧ cwX3 ∉ eCar.regs)
    (hccX : eX.cc + 20 ≤ 600 ∧ eX.dd ≤ 2) (hccY : eY.cc + 20 ≤ 600 ∧ eY.dd ≤ 2)
    (hccO : eOut.cc + 20 ≤ 600 ∧ eOut.dd ≤ 2) (hccC : eCar.cc + 20 ≤ 600 ∧ eCar.dd ≤ 2)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hz1 : σ cwX1 = 0) (hz2 : σ cwX2 = 0) (hz3 : σ cwX3 = 0) (hz4 : σ cwX4 = 0)
    (hQ1 : σ cwQ1 = 0) (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0) (hQ4 : σ cwQ4 = 0)
    (hB1 : 1 ≤ B) (hBB : σ cwB ≤ B)
    (haX : eX.AllLe σ B) (haY : eY.AllLe σ B) (haO : eOut.AllLe σ B) (haC : eCar.AllLe σ B)
    (hbd : 3 * (eX.eval σ + eY.eval σ + eOut.eval σ + eCar.eval σ + 5 * σ cwB + 10) + σ rW + 10 ≤ B) :
    Runs w (mgEmitAddSubEx sub eX eY eOut eCar) σ p σ p (cb B 70000 3)
      (E (σ rW) (addSubG (σ cwB) sub (eX.eval σ) (eY.eval σ) (eOut.eval σ) (eCar.eval σ))) := by
  let vX := eX.eval σ; let vY := eY.eval σ; let vO := eOut.eval σ; let vC := eCar.eval σ
  have hs1 := setE_to (w := w) B cwX1 (by decide) eX hgX σ p hc haX hz1 vX rfl hccX
  let σ1 := setR σ cwX1 vX
  have hc1 : Clean σ1 := hc.setR cwX1 (by decide) _
  have heqY : ∀ r ∈ eY.regs, σ1 r = σ r := fun r hr => setR_other _ _ (fun h => hdY (h ▸ hr))
  have hs2 := setE_to (w := w) B cwX2 (by decide) eY hgY σ1 p hc1
    ((ex_allLe_congr heqY).mpr haY)
    (by simp (disch := decide) only [σ1, setR_other, hz2]) vY (ex_eval_congr heqY) hccY
  let σ2 := setR σ1 cwX2 vY
  have hc2 : Clean σ2 := hc1.setR cwX2 (by decide) _
  have heqO : ∀ r ∈ eOut.regs, σ2 r = σ r := fun r hr => by
    have h1 : r ≠ cwX1 := fun h => hdO.1 (h ▸ hr)
    have h2 : r ≠ cwX2 := fun h => hdO.2 (h ▸ hr)
    simp [σ2, σ1, setR_other _ _ h2, setR_other _ _ h1]
  have hs3 := setE_to (w := w) B cwX3 (by decide) eOut hgO σ2 p hc2
    ((ex_allLe_congr heqO).mpr haO)
    (by simp (disch := decide) only [σ2, σ1, setR_other, hz3]) vO (ex_eval_congr heqO) hccO
  let σ3 := setR σ2 cwX3 vO
  have hc3 : Clean σ3 := hc2.setR cwX3 (by decide) _
  have heqC : ∀ r ∈ eCar.regs, σ3 r = σ r := fun r hr => by
    have h1 : r ≠ cwX1 := fun h => hdC.1 (h ▸ hr)
    have h2 : r ≠ cwX2 := fun h => hdC.2.1 (h ▸ hr)
    have h3 : r ≠ cwX3 := fun h => hdC.2.2 (h ▸ hr)
    simp [σ3, σ2, σ1, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
  have hs4 := setE_to (w := w) B cwX4 (by decide) eCar hgC σ3 p hc3
    ((ex_allLe_congr heqC).mpr haC)
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hz4]) vC (ex_eval_congr heqC) hccC
  let σ4 := setR σ3 cwX4 vC
  have hc4 : Clean σ4 := hc3.setR cwX4 (by decide) _
  have hMid : Runs w (if sub then .seq (.inc cwQ1) (.seq (cwEmitAddSub cwQ1 cwX1 cwX2 cwX3 cwX4) (.dec cwQ1))
                      else cwEmitAddSub cwQ1 cwX1 cwX2 cwX3 cwX4)
      σ4 p σ4 p (cb B 66000 3) (E (σ rW) (addSubG (σ cwB) sub vX vY vO vC)) := by
    cases sub with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := cwEmitAddSub_spec (w := w) B cwQ1 cwX1 cwX2 cwX3 cwX4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        σ4 p hc4
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ2])
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ3])
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ4])
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ1]; omega)
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other]; exact hBB)
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same]; exact hbd)
      refine (h.mono (cb_c (by decide))).out (by
        simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same, hQ1]; rfl)
    | true =>
      simp only [↓reduceIte]
      have hi : Runs w (.inc cwQ1) σ4 p (setR σ4 cwQ1 1) p 1 [] := by
        have h : Runs w (.inc cwQ1) σ4 p (setR σ4 cwQ1 (σ4 cwQ1 + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwQ1 σ4 p⟩
        simpa (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ1] using h
      let σ5 := setR σ4 cwQ1 1
      have hc5 : Clean σ5 := hc4.setR cwQ1 (by decide) 1
      have h := cwEmitAddSub_spec (w := w) B cwQ1 cwX1 cwX2 cwX3 cwX4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        σ5 p hc5
        (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hQ2])
        (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hQ3])
        (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hQ4])
        (by simp [σ5, setR_same]; omega)
        (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other]; exact hBB)
        (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same]; exact hbd)
      have hd : Runs w (.dec cwQ1) σ5 p σ4 p 2 [] := by
        have h' : Runs w (.dec cwQ1) σ5 p (setR σ5 cwQ1 (σ5 cwQ1 - 1)) p 2 [] := ⟨2, Nat.le_refl _, Exec.dec cwQ1 σ5 p⟩
        have heq : setR σ5 cwQ1 (σ5 cwQ1 - 1) = σ4 := by
          simp only [σ5, setR_same, setR_setR]
          exact setR_of_eq _ _ _ (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ1])
        rwa [heq] at h'
      refine ((hi.seq (h.seq hd)).mono ?_).out (by
        simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same,
          List.nil_append, List.append_nil]; rfl)
      have h1 : 1 ≤ cb B 1 3 := le_cb B 1 3
      unfold cb at *; omega
  have hcl4 := clear_spec (w := w) cwX4 σ4 p
  have hcl4Eq : setR σ4 cwX4 0 = σ3 := by
    simp only [σ4, setR_setR]; exact setR_of_eq _ _ _ (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hz4])
  rw [hcl4Eq] at hcl4
  have hcl3 := clear_spec (w := w) cwX3 σ3 p
  have hcl3Eq : setR σ3 cwX3 0 = σ2 := by
    simp only [σ3, setR_setR]; exact setR_of_eq _ _ _ (by simp (disch := decide) only [σ2, σ1, setR_other, hz3])
  rw [hcl3Eq] at hcl3
  have hcl2 := clear_spec (w := w) cwX2 σ2 p
  have hcl2Eq : setR σ2 cwX2 0 = σ1 := by
    simp only [σ2, setR_setR]; exact setR_of_eq _ _ _ (by simp (disch := decide) only [σ1, setR_other, hz2])
  rw [hcl2Eq] at hcl2
  have hcl1 := clear_spec (w := w) cwX1 σ1 p
  have hcl1Eq : setR σ1 cwX1 0 = σ := by
    simp only [σ1, setR_setR]; exact setR_of_eq _ _ _ hz1
  rw [hcl1Eq] at hcl1
  refine ((hs1.seq (hs2.seq (hs3.seq (hs4.seq (hMid.seq (hcl4.seq (hcl3.seq (hcl2.seq hcl1)))))))).mono ?_).out (by
    simp only [List.nil_append, List.append_nil]; rfl)
  have h620 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
  have hc4' : 6 * σ4 cwX4 + 2 ≤ cb B 10 3 := by
    have : σ4 cwX4 = vC := by simp [σ4, setR_same]
    rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hc3' : 6 * σ3 cwX3 + 2 ≤ cb B 10 3 := by
    have : σ3 cwX3 = vO := by simp [σ3, setR_same]
    rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hc2' : 6 * σ2 cwX2 + 2 ≤ cb B 10 3 := by
    have : σ2 cwX2 = vY := by simp [σ2, setR_same]
    rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hc1' : 6 * σ1 cwX1 + 2 ≤ cb B 10 3 := by
    have : σ1 cwX1 = vX := by simp [σ1, setR_same]
    rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

/-- Cell emitter for `mgHouse4LeftCellNG`. -/
def mgHouse4LeftCell : Stmt NR :=
  let eSrc := Ex.add (.reg cwW) (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwB))
  let eDst := Ex.add (.reg cwWC) (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwB))
  let eSb  := Ex.add (.reg cwQ5) (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwGSCR))
  let eTwoX  := Ex.reg cwX5
  let eS01   := Ex.add (.reg cwX5) (.reg cwB)
  let eS23   := Ex.add (.reg cwX5) (.mul (.const 2) (.reg cwB))
  let eS0123 := Ex.add (.reg cwX5) (.mul (.const 3) (.reg cwB))
  let eCar0  := Ex.add (.reg cwX5) (.mul (.const 4) (.reg cwB))
  let eCar1  := Ex.add eCar0 (.reg cwC)
  let eCar2  := Ex.add eCar0 (.mul (.const 2) (.reg cwC))
  let eCar3  := Ex.add eCar0 (.mul (.const 3) (.reg cwC))
  let eCar4  := Ex.add eCar0 (.mul (.const 4) (.reg cwC))
  let eRow (off : Nat) := Ex.add (.reg cwW) (.mul (.add (.mul (.add (.reg cwDW) (.const off)) (.reg rM)) (.reg cwBIdx)) (.reg cwB))
  .seq (setE cwX5 eSb)
    (.seq (ifE (.add (.sub (.reg cwDW) (.reg cwAIdx)) (.sub (.reg cwAIdx) (.add (.reg cwDW) (.const 3))))
            (.seq (mgEmitAddSubEx false eSrc eSrc eTwoX eCar0)
              (.seq (mgEmitAddSubEx false (eRow 0) (eRow 1) eS01 eCar1)
                (.seq (mgEmitAddSubEx false (eRow 2) (eRow 3) eS23 eCar2)
                  (.seq (mgEmitAddSubEx false eS01 eS23 eS0123 eCar3)
                    (mgEmitAddSubEx true eTwoX eS0123 eDst eCar4)))))
            (mgEmitAddSubEx false eSrc eSrc eDst eCar0))
      (clear cwX5))

/-- Cell emitter for `mgHouse4RightCellNG`. -/
def mgHouse4RightCell : Stmt NR :=
  let eSrc := Ex.add (.reg cwW) (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwB))
  let eDst := Ex.add (.reg cwWC) (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwB))
  let eSb  := Ex.add (.reg cwQ5) (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwGSCR))
  let eTwoX  := Ex.reg cwX5
  let eS01   := Ex.add (.reg cwX5) (.reg cwB)
  let eS23   := Ex.add (.reg cwX5) (.mul (.const 2) (.reg cwB))
  let eS0123 := Ex.add (.reg cwX5) (.mul (.const 3) (.reg cwB))
  let eCar0  := Ex.add (.reg cwX5) (.mul (.const 4) (.reg cwB))
  let eCar1  := Ex.add eCar0 (.reg cwC)
  let eCar2  := Ex.add eCar0 (.mul (.const 2) (.reg cwC))
  let eCar3  := Ex.add eCar0 (.mul (.const 3) (.reg cwC))
  let eCar4  := Ex.add eCar0 (.mul (.const 4) (.reg cwC))
  let eCol (off : Nat) := Ex.add (.reg cwW) (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.add (.reg cwDW) (.const off))) (.reg cwB))
  .seq (setE cwX5 eSb)
    (.seq (ifE (.add (.sub (.reg cwDW) (.reg cwBIdx)) (.sub (.reg cwBIdx) (.add (.reg cwDW) (.const 3))))
            (.seq (mgEmitAddSubEx false eSrc eSrc eTwoX eCar0)
              (.seq (mgEmitAddSubEx false (eCol 0) (eCol 1) eS01 eCar1)
                (.seq (mgEmitAddSubEx false (eCol 2) (eCol 3) eS23 eCar2)
                  (.seq (mgEmitAddSubEx false eS01 eS23 eS0123 eCar3)
                    (mgEmitAddSubEx true eTwoX eS0123 eDst eCar4)))))
            (mgEmitAddSubEx false eSrc eSrc eDst eCar0))
      (clear cwX5))

/-- Full 2-pass emitter for `.mgHouse4`: Left pass (`src → mid`), then Right pass (`mid → dst`). -/
def mgOpHouse4 : Stmt NR :=
  let eTab := Ex.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))
  let eMidScr := Ex.add eTab (.reg cwTBYTES)
  let eMid := Ex.add eMidScr (.mul (.reg cwCELLS) (.reg cwGSCR))
  let eOutScr := Ex.add eMid (.reg cwTBYTES)
  let eDst := Ex.add eTab (.reg cwSTRIDE)
  .seq (setE cwW eTab)
    (.seq (setE cwWC eMid)
      (.seq (setE cwQ5 eMidScr)
        (.seq (loopE cwAIdx cwAC (.reg rM) (loopE cwBIdx cwBC (.reg rM) mgHouse4LeftCell))
          (.seq (clear cwQ5)
            (.seq (clear cwWC)
              (.seq (clear cwW)
                (.seq (setE cwW eMid)
                  (.seq (setE cwWC eDst)
                    (.seq (setE cwQ5 eOutScr)
                      (.seq (loopE cwAIdx cwAC (.reg rM) (loopE cwBIdx cwBC (.reg rM) mgHouse4RightCell))
                        (.seq (clear cwQ5) (.seq (clear cwWC) (clear cwW)))))))))))))

private theorem mgHouse4Pass_spec {n : Nat} (c : QuantumCircuit n) (isLeft : Bool)
    (srcBase dstBase scrBase B p : Nat) (σ : Regs NR)
    (hc : Clean σ)
    (hM : σ rM = Mmg c) (hBm : σ cwB = Bmg c) (hC : σ cwC = Cmg c)
    (hPS : σ cwGSCR = PSCRmg c) (hW : σ rW = Wmg c)
    (hSrc : σ cwW = srcBase) (hDst : σ cwWC = dstBase) (hScr : σ cwQ5 = scrBase)
    (zA : σ cwAIdx = 0) (zAC : σ cwAC = 0) (zB : σ cwBIdx = 0) (zBC : σ cwBC = 0)
    (zX1 : σ cwX1 = 0) (zX2 : σ cwX2 = 0) (zX3 : σ cwX3 = 0) (zX4 : σ cwX4 = 0) (zX5 : σ cwX5 = 0)
    (zQ1 : σ cwQ1 = 0) (zQ2 : σ cwQ2 = 0) (zQ3 : σ cwQ3 = 0) (zQ4 : σ cwQ4 = 0)
    (hj : σ cwDW + 3 < Mmg c)
    (hSrc_le : srcBase + TBYTESmg c ≤ OUTmg c)
    (hDst_le : dstBase + TBYTESmg c ≤ OUTmg c)
    (hScr_le : scrBase + CELLSmg c * PSCRmg c ≤ OUTmg c)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c)
      (loopE cwAIdx cwAC (.reg rM) (loopE cwBIdx cwBC (.reg rM)
        (if isLeft then mgHouse4LeftCell else mgHouse4RightCell)))
      σ p σ p (cb B 400000 5)
      (E (Wmg c) ((List.range (Mmg c)).flatMap fun a =>
        (List.range (Mmg c)).flatMap fun b =>
          if isLeft then mgHouse4LeftCellNG c (σ cwDW) srcBase dstBase scrBase a b
          else mgHouse4RightCellNG c (σ cwDW) srcBase dstBase scrBase a b)) := by
  obtain ⟨hM_le, hB_le, hC_le, hCL_le, hTB_le, hPS_le, hSTR_le, hOUT_le, hA_le, hW_le⟩ := mg_bounds c B hB
  let j := σ cwDW
  have hj_le : j + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hC_lt_PS : 4 * Bmg c + 5 * Cmg c = PSCRmg c := rfl
  have hB_le_A : Bmg c ≤ Amg c := by unfold Amg OUTmg mgTabBase; omega
  have hOuter := loopE_spec (w := encodeQuantumCircuit c) B cwAIdx cwAC (by decide) (by decide) (by decide)
    (.reg rM) (by decide) (loopE cwBIdx cwBC (.reg rM) (if isLeft then mgHouse4LeftCell else mgHouse4RightCell))
    σ p hc zA zAC (by simp [Ex.AllLe, hM, hM_le])
    390000 4 (by decide)
    (fun a => E (Wmg c) ((List.range (Mmg c)).flatMap fun b =>
      if isLeft then mgHouse4LeftCellNG c j srcBase dstBase scrBase a b
      else mgHouse4RightCellNG c j srcBase dstBase scrBase a b))
    (fun a ha => by
      simp only [Ex.eval, hM] at ha ⊢
      let σa := setR (setR σ cwAIdx a) cwAC (Mmg c - a)
      have hcσa : Clean σa := (hc.setR cwAIdx (by decide) _).setR cwAC (by decide) _
      have hInner := loopE_spec (w := encodeQuantumCircuit c) B cwBIdx cwBC (by decide) (by decide) (by decide)
        (.reg rM) (by decide) (if isLeft then mgHouse4LeftCell else mgHouse4RightCell)
        σa p hcσa
        (by simp (disch := decide) only [σa, setR_other, zB])
        (by simp (disch := decide) only [σa, setR_other, zBC])
        (by simp (disch := decide) only [Ex.AllLe, σa, setR_other, hM]; exact hM_le)
        380000 3 (by decide)
        (fun b => E (Wmg c) (
          if isLeft then mgHouse4LeftCellNG c j srcBase dstBase scrBase a b
          else mgHouse4RightCellNG c j srcBase dstBase scrBase a b))
        (fun b hb => by
          simp (disch := decide) only [Ex.eval, σa, setR_other, hM] at hb ⊢
          let ρ := setR (setR σa cwBIdx b) cwBC (Mmg c - b)
          have hcρ : Clean ρ := (hcσa.setR cwBIdx (by decide) _).setR cwBC (by decide) _
          have hρA : ρ cwAIdx = a := by simp (disch := decide) only [ρ, σa, setR_other, setR_same]
          have hρB : ρ cwBIdx = b := by simp (disch := decide) only [ρ, setR_other, setR_same]
          have hρM : ρ rM = Mmg c := by simp (disch := decide) only [ρ, σa, setR_other, hM]
          have hρBm : ρ cwB = Bmg c := by simp (disch := decide) only [ρ, σa, setR_other, hBm]
          have hρC : ρ cwC = Cmg c := by simp (disch := decide) only [ρ, σa, setR_other, hC]
          have hρPS : ρ cwGSCR = PSCRmg c := by simp (disch := decide) only [ρ, σa, setR_other, hPS]
          have hρW : ρ rW = Wmg c := by simp (disch := decide) only [ρ, σa, setR_other, hW]
          have hρSrc : ρ cwW = srcBase := by simp (disch := decide) only [ρ, σa, setR_other, hSrc]
          have hρDst : ρ cwWC = dstBase := by simp (disch := decide) only [ρ, σa, setR_other, hDst]
          have hρScr : ρ cwQ5 = scrBase := by simp (disch := decide) only [ρ, σa, setR_other, hScr]
          have hρDW : ρ cwDW = j := by simp (disch := decide) only [ρ, σa, setR_other]; rfl
          have hcell_lt : a * Mmg c + b < CELLSmg c := by
            unfold CELLSmg
            calc a * Mmg c + b < a * Mmg c + Mmg c := Nat.add_lt_add_left hb _
              _ = (a + 1) * Mmg c := by rw [Nat.succ_mul]
              _ ≤ Mmg c * Mmg c := Nat.mul_le_mul_right _ ha
          have hoff_lt : mgCellOff c a b + Bmg c ≤ TBYTESmg c := mgCellOff_lt_TBYTES c ha hb
          have hscr_lt : (a * Mmg c + b) * PSCRmg c + PSCRmg c ≤ CELLSmg c * PSCRmg c := by
            have := Nat.mul_le_mul_right (PSCRmg c) hcell_lt
            rwa [Nat.succ_mul] at this
          let sb := scrBase + (a * Mmg c + b) * PSCRmg c
          have hsb_le : sb + PSCRmg c ≤ OUTmg c := by dsimp only [sb]; omega
          have hsSb := setE_to (w := encodeQuantumCircuit c) B cwX5 (by decide)
            (.add (.reg cwQ5) (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwGSCR)))
            (by decide) ρ p hcρ
            (by simp only [Ex.AllLe, Ex.eval, hρScr, hρA, hρM, hρB, hρPS]
                have : (a * Mmg c + b) * PSCRmg c ≤ OUTmg c := by omega
                dsimp only [sb] at hsb_le; omega)
            (by simp (disch := decide) only [ρ, σa, setR_other, zX5]) sb
            (by simp only [Ex.eval, hρScr, hρA, hρM, hρB, hρPS]; rfl)
            (by simp [Ex.cc, Ex.dd])
          let ρ1 := setR ρ cwX5 sb
          have hc1 : Clean ρ1 := hcρ.setR cwX5 (by decide) _
          have hcl5 := clear_spec (w := encodeQuantumCircuit c) cwX5 ρ1 p
          have hcl5Eq : setR ρ1 cwX5 0 = ρ := by
            simp only [ρ1, setR_setR]
            exact setR_of_eq _ _ _ (by simp (disch := decide) only [ρ, σa, setR_other, zX5])
          rw [hcl5Eq] at hcl5
          have hcl5_le : 6 * ρ1 cwX5 + 2 ≤ cb B 10 3 := by
            have : ρ1 cwX5 = sb := by simp [ρ1, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have h620 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
          let eSrc := Ex.add (.reg cwW) (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwB))
          let eDst := Ex.add (.reg cwWC) (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.reg cwBIdx)) (.reg cwB))
          let eTwoX  := Ex.reg cwX5
          let eS01   := Ex.add (.reg cwX5) (.reg cwB)
          let eS23   := Ex.add (.reg cwX5) (.mul (.const 2) (.reg cwB))
          let eS0123 := Ex.add (.reg cwX5) (.mul (.const 3) (.reg cwB))
          let eCar0  := Ex.add (.reg cwX5) (.mul (.const 4) (.reg cwB))
          let eCar1  := Ex.add eCar0 (.reg cwC)
          let eCar2  := Ex.add eCar0 (.mul (.const 2) (.reg cwC))
          let eCar3  := Ex.add eCar0 (.mul (.const 3) (.reg cwC))
          let eCar4  := Ex.add eCar0 (.mul (.const 4) (.reg cwC))
          have h1000 : ∀ (eX eY eO eC : Ex NR),
              Good eX → Good eY → Good eO → Good eC →
              cwX1 ∉ eY.regs → (cwX1 ∉ eO.regs ∧ cwX2 ∉ eO.regs) →
              (cwX1 ∉ eC.regs ∧ cwX2 ∉ eC.regs ∧ cwX3 ∉ eC.regs) →
              (eX.cc + 20 ≤ 600 ∧ eX.dd ≤ 2) → (eY.cc + 20 ≤ 600 ∧ eY.dd ≤ 2) →
              (eO.cc + 20 ≤ 600 ∧ eO.dd ≤ 2) → (eC.cc + 20 ≤ 600 ∧ eC.dd ≤ 2) →
              eX.AllLe ρ1 B → eY.AllLe ρ1 B → eO.AllLe ρ1 B → eC.AllLe ρ1 B →
              eX.eval ρ1 ≤ OUTmg c → eY.eval ρ1 ≤ OUTmg c → eO.eval ρ1 ≤ OUTmg c → eC.eval ρ1 ≤ OUTmg c →
              ∀ sub : Bool,
              Runs (encodeQuantumCircuit c) (mgEmitAddSubEx sub eX eY eO eC) ρ1 p ρ1 p (cb B 70000 3)
                (E (Wmg c) (addSubG (Bmg c) sub (eX.eval ρ1) (eY.eval ρ1) (eO.eval ρ1) (eC.eval ρ1))) := by
            intro eX eY eO eC hgX hgY hgO hgC hdY hdO hdC hcX hcY hcO hcC haX haY haO haC hx hy ho hcr sub
            have h := mgEmitAddSubEx_spec (w := encodeQuantumCircuit c) B sub eX eY eO eC
              hgX hgY hgO hgC hdY hdO hdC hcX hcY hcO hcC ρ1 p hc1
              (by simp (disch := decide) only [ρ1, ρ, σa, setR_other, zX1])
              (by simp (disch := decide) only [ρ1, ρ, σa, setR_other, zX2])
              (by simp (disch := decide) only [ρ1, ρ, σa, setR_other, zX3])
              (by simp (disch := decide) only [ρ1, ρ, σa, setR_other, zX4])
              (by simp (disch := decide) only [ρ1, ρ, σa, setR_other, zQ1])
              (by simp (disch := decide) only [ρ1, ρ, σa, setR_other, zQ2])
              (by simp (disch := decide) only [ρ1, ρ, σa, setR_other, zQ3])
              (by simp (disch := decide) only [ρ1, ρ, σa, setR_other, zQ4])
              hB1 (by simp (disch := decide) only [ρ1, setR_other, hρBm]; exact hB_le)
              haX haY haO haC
              (by have hBρ1 : ρ1 cwB = Bmg c := by simp (disch := decide) only [ρ1, setR_other, hρBm]
                  have hWρ1 : ρ1 rW = Wmg c := by simp (disch := decide) only [ρ1, setR_other, hρW]
                  rw [hBρ1, hWρ1]; unfold Wmg Amg at *; omega)
            exact h.out (by simp (disch := decide) only [ρ1, setR_other, hρBm, hρW])
          have hAllSrc : eSrc.AllLe ρ1 B := by
            simp (disch := decide) only [eSrc, Ex.AllLe, Ex.eval, ρ1, setR_other, hρSrc, hρA, hρM, hρB, hρBm]
            have : (a * Mmg c + b) * Bmg c ≤ TBYTESmg c := by unfold mgCellOff at hoff_lt; omega
            omega
          have hAllDst : eDst.AllLe ρ1 B := by
            simp (disch := decide) only [eDst, Ex.AllLe, Ex.eval, ρ1, setR_other, hρDst, hρA, hρM, hρB, hρBm]
            have : (a * Mmg c + b) * Bmg c ≤ TBYTESmg c := by unfold mgCellOff at hoff_lt; omega
            omega
          have hSrcLe : eSrc.eval ρ1 ≤ OUTmg c := by
            simp (disch := decide) only [eSrc, Ex.eval, ρ1, setR_other, hρSrc, hρA, hρM, hρB, hρBm]
            unfold mgCellOff at hoff_lt; omega
          have hDstLe : eDst.eval ρ1 ≤ OUTmg c := by
            simp (disch := decide) only [eDst, Ex.eval, ρ1, setR_other, hρDst, hρA, hρM, hρB, hρBm]
            unfold mgCellOff at hoff_lt; omega
          have hAllTwoX : eTwoX.AllLe ρ1 B := by simp [eTwoX, Ex.AllLe, ρ1, setR_same]; omega
          have hAllS01 : eS01.AllLe ρ1 B := by
            simp (disch := decide) only [eS01, Ex.AllLe, Ex.eval, ρ1, setR_same, setR_other, hρBm]; omega
          have hAllS23 : eS23.AllLe ρ1 B := by
            simp (disch := decide) only [eS23, Ex.AllLe, Ex.eval, ρ1, setR_same, setR_other, hρBm]; omega
          have hAllS0123 : eS0123.AllLe ρ1 B := by
            simp (disch := decide) only [eS0123, Ex.AllLe, Ex.eval, ρ1, setR_same, setR_other, hρBm]; omega
          have hAllCar0 : eCar0.AllLe ρ1 B := by
            simp (disch := decide) only [eCar0, Ex.AllLe, Ex.eval, ρ1, setR_same, setR_other, hρBm]; omega
          have hAllCar1 : eCar1.AllLe ρ1 B := by
            simp (disch := decide) only [eCar1, eCar0, Ex.AllLe, Ex.eval, ρ1, setR_same, setR_other, hρBm, hρC]; omega
          have hAllCar2 : eCar2.AllLe ρ1 B := by
            simp (disch := decide) only [eCar2, eCar0, Ex.AllLe, Ex.eval, ρ1, setR_same, setR_other, hρBm, hρC]; omega
          have hAllCar3 : eCar3.AllLe ρ1 B := by
            simp (disch := decide) only [eCar3, eCar0, Ex.AllLe, Ex.eval, ρ1, setR_same, setR_other, hρBm, hρC]; omega
          have hAllCar4 : eCar4.AllLe ρ1 B := by
            simp (disch := decide) only [eCar4, eCar0, Ex.AllLe, Ex.eval, ρ1, setR_same, setR_other, hρBm, hρC]; omega
          have hTwoXLe : eTwoX.eval ρ1 ≤ OUTmg c := by simp [eTwoX, Ex.eval, ρ1, setR_same]; omega
          have hS01Le : eS01.eval ρ1 ≤ OUTmg c := by
            simp (disch := decide) only [eS01, Ex.eval, ρ1, setR_same, setR_other, hρBm]; omega
          have hS23Le : eS23.eval ρ1 ≤ OUTmg c := by
            simp (disch := decide) only [eS23, Ex.eval, ρ1, setR_same, setR_other, hρBm]; omega
          have hS0123Le : eS0123.eval ρ1 ≤ OUTmg c := by
            simp (disch := decide) only [eS0123, Ex.eval, ρ1, setR_same, setR_other, hρBm]; omega
          have hCar0Le : eCar0.eval ρ1 ≤ OUTmg c := by
            simp (disch := decide) only [eCar0, Ex.eval, ρ1, setR_same, setR_other, hρBm]; omega
          have hCar1Le : eCar1.eval ρ1 ≤ OUTmg c := by
            simp (disch := decide) only [eCar1, eCar0, Ex.eval, ρ1, setR_same, setR_other, hρBm, hρC]; omega
          have hCar2Le : eCar2.eval ρ1 ≤ OUTmg c := by
            simp (disch := decide) only [eCar2, eCar0, Ex.eval, ρ1, setR_same, setR_other, hρBm, hρC]; omega
          have hCar3Le : eCar3.eval ρ1 ≤ OUTmg c := by
            simp (disch := decide) only [eCar3, eCar0, Ex.eval, ρ1, setR_same, setR_other, hρBm, hρC]; omega
          have hCar4Le : eCar4.eval ρ1 ≤ OUTmg c := by
            simp (disch := decide) only [eCar4, eCar0, Ex.eval, ρ1, setR_same, setR_other, hρBm, hρC]; omega
          cases isLeft with
          | true =>
            simp only [↓reduceIte]
            let eRow (off : Nat) := Ex.add (.reg cwW) (.mul (.add (.mul (.add (.reg cwDW) (.const off)) (.reg rM)) (.reg cwBIdx)) (.reg cwB))
            have hAllRow : ∀ off ≤ 3, (eRow off).AllLe ρ1 B := by
              intro off hoff
              have hjoff : j + off < Mmg c := by omega
              have hcl' : (j + off) * Mmg c + b < CELLSmg c := by
                unfold CELLSmg
                calc (j + off) * Mmg c + b < (j + off) * Mmg c + Mmg c := Nat.add_lt_add_left hb _
                  _ = (j + off + 1) * Mmg c := by rw [Nat.succ_mul]
                  _ ≤ Mmg c * Mmg c := Nat.mul_le_mul_right _ hjoff
              have hoff' := mgCellOff_lt_TBYTES c hjoff hb
              simp (disch := decide) only [eRow, Ex.AllLe, Ex.eval, ρ1, setR_other, hρSrc, hρDW, hρM, hρB, hρBm]
              unfold mgCellOff at hoff'; omega
            have hRowLe : ∀ off ≤ 3, (eRow off).eval ρ1 ≤ OUTmg c := by
              intro off hoff
              have hoff' := mgCellOff_lt_TBYTES c (show j + off < Mmg c by omega) hb
              simp (disch := decide) only [eRow, Ex.eval, ρ1, setR_other, hρSrc, hρDW, hρM, hρB, hρBm]
              unfold mgCellOff at hoff'; omega
            have hIf := ifE_spec (w := encodeQuantumCircuit c) B
              (.add (.sub (.reg cwDW) (.reg cwAIdx)) (.sub (.reg cwAIdx) (.add (.reg cwDW) (.const 3))))
              (.seq (mgEmitAddSubEx false eSrc eSrc eTwoX eCar0)
                (.seq (mgEmitAddSubEx false (eRow 0) (eRow 1) eS01 eCar1)
                  (.seq (mgEmitAddSubEx false (eRow 2) (eRow 3) eS23 eCar2)
                    (.seq (mgEmitAddSubEx false eS01 eS23 eS0123 eCar3)
                      (mgEmitAddSubEx true eTwoX eS0123 eDst eCar4)))))
              (mgEmitAddSubEx false eSrc eSrc eDst eCar0)
              ρ1 ρ1 p p (cb B 360000 3)
              (E (Wmg c) (mgHouse4LeftCellNG c j srcBase dstBase scrBase a b))
              (hc1 rCF (by decide)) hc1.tz (by decide) (by decide)
              (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, setR_other, hρDW, hρA]; omega)
              (fun hz => by
                have hin : j ≤ a ∧ a ≤ j + 3 := by
                  simp (disch := decide) only [Ex.eval, ρ1, setR_other, hρDW, hρA] at hz; omega
                have h1 := h1000 eSrc eSrc eTwoX eCar0 (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  hAllSrc hAllSrc hAllTwoX hAllCar0 hSrcLe hSrcLe hTwoXLe hCar0Le false
                have h2 := h1000 (eRow 0) (eRow 1) eS01 eCar1 (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (hAllRow 0 (by omega)) (hAllRow 1 (by omega)) hAllS01 hAllCar1
                  (hRowLe 0 (by omega)) (hRowLe 1 (by omega)) hS01Le hCar1Le false
                have h3 := h1000 (eRow 2) (eRow 3) eS23 eCar2 (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (hAllRow 2 (by omega)) (hAllRow 3 (by omega)) hAllS23 hAllCar2
                  (hRowLe 2 (by omega)) (hRowLe 3 (by omega)) hS23Le hCar2Le false
                have h4 := h1000 eS01 eS23 eS0123 eCar3 (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  hAllS01 hAllS23 hAllS0123 hAllCar3 hS01Le hS23Le hS0123Le hCar3Le false
                have h5 := h1000 eTwoX eS0123 eDst eCar4 (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  hAllTwoX hAllS0123 hAllDst hAllCar4 hTwoXLe hS0123Le hDstLe hCar4Le true
                refine ((h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono ?_).out ?_
                · unfold cb at *; omega
                · have he1 : sb + 4 * Bmg c + 2 * Cmg c = sb + 4 * Bmg c + Cmg c + Cmg c := by omega
                  have he2 : sb + 4 * Bmg c + 3 * Cmg c = sb + 4 * Bmg c + Cmg c + Cmg c + Cmg c := by omega
                  have he3 : sb + 4 * Bmg c + 4 * Cmg c = sb + 4 * Bmg c + Cmg c + Cmg c + Cmg c + Cmg c := by omega
                  simp (disch := decide) only [mgHouse4LeftCellNG, hin, and_self, ↓reduceIte, E_append,
                    eSrc, eDst, eTwoX, eS01, eS23, eS0123, eCar0, eCar1, eCar2, eCar3, eCar4, eRow,
                    Ex.eval, ρ1, setR_same, setR_other, hρSrc, hρDst, hρA, hρM, hρB, hρBm, hρC, hρDW,
                    List.append_assoc, Nat.add_zero, he1, he2, he3, mgCellOff]; rfl)
              (fun hnz => by
                have hout : ¬(j ≤ a ∧ a ≤ j + 3) := by
                  simp (disch := decide) only [Ex.eval, ρ1, setR_other, hρDW, hρA] at hnz; omega
                have h1 := h1000 eSrc eSrc eDst eCar0 (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  hAllSrc hAllSrc hAllDst hAllCar0 hSrcLe hSrcLe hDstLe hCar0Le false
                refine (h1.mono (cb_c (by decide))).out ?_
                simp (disch := decide) only [mgHouse4LeftCellNG, hout, ↓reduceIte,
                  eSrc, eDst, eCar0, Ex.eval, ρ1, setR_same, setR_other, hρSrc, hρDst, hρA, hρM, hρB, hρBm, sb, mgCellOff])
            refine ((hsSb.seq (hIf.seq hcl5)).mono ?_).out (by simp only [List.nil_append, List.append_nil])
            have hcc : cb B ((Ex.reg cwDW).sub (.reg cwAIdx) |>.add ((Ex.reg cwAIdx).sub ((Ex.reg cwDW).add (.const 3)))).cc
                ((Ex.reg cwDW).sub (.reg cwAIdx) |>.add ((Ex.reg cwAIdx).sub ((Ex.reg cwDW).add (.const 3)))).dd ≤ cb B 400 3 := by
              simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have hlin : 6 * B + 6 ≤ cb B 12 3 :=
              Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
            unfold cb at *; omega
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            let eCol (off : Nat) := Ex.add (.reg cwW) (.mul (.add (.mul (.reg cwAIdx) (.reg rM)) (.add (.reg cwDW) (.const off))) (.reg cwB))
            have hAllCol : ∀ off ≤ 3, (eCol off).AllLe ρ1 B := by
              intro off hoff
              have hjoff : j + off < Mmg c := by omega
              have hcl' : a * Mmg c + (j + off) < CELLSmg c := by
                unfold CELLSmg
                calc a * Mmg c + (j + off) < a * Mmg c + Mmg c := Nat.add_lt_add_left hjoff _
                  _ = (a + 1) * Mmg c := by rw [Nat.succ_mul]
                  _ ≤ Mmg c * Mmg c := Nat.mul_le_mul_right _ ha
              have hoff' := mgCellOff_lt_TBYTES c ha hjoff
              simp (disch := decide) only [eCol, Ex.AllLe, Ex.eval, ρ1, setR_other, hρSrc, hρDW, hρM, hρA, hρBm]
              unfold mgCellOff at hoff'; omega
            have hColLe : ∀ off ≤ 3, (eCol off).eval ρ1 ≤ OUTmg c := by
              intro off hoff
              have hoff' := mgCellOff_lt_TBYTES c ha (show j + off < Mmg c by omega)
              simp (disch := decide) only [eCol, Ex.eval, ρ1, setR_other, hρSrc, hρDW, hρM, hρA, hρBm]
              unfold mgCellOff at hoff'; omega
            have hIf := ifE_spec (w := encodeQuantumCircuit c) B
              (.add (.sub (.reg cwDW) (.reg cwBIdx)) (.sub (.reg cwBIdx) (.add (.reg cwDW) (.const 3))))
              (.seq (mgEmitAddSubEx false eSrc eSrc eTwoX eCar0)
                (.seq (mgEmitAddSubEx false (eCol 0) (eCol 1) eS01 eCar1)
                  (.seq (mgEmitAddSubEx false (eCol 2) (eCol 3) eS23 eCar2)
                    (.seq (mgEmitAddSubEx false eS01 eS23 eS0123 eCar3)
                      (mgEmitAddSubEx true eTwoX eS0123 eDst eCar4)))))
              (mgEmitAddSubEx false eSrc eSrc eDst eCar0)
              ρ1 ρ1 p p (cb B 360000 3)
              (E (Wmg c) (mgHouse4RightCellNG c j srcBase dstBase scrBase a b))
              (hc1 rCF (by decide)) hc1.tz (by decide) (by decide)
              (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, setR_other, hρDW, hρB]; omega)
              (fun hz => by
                have hin : j ≤ b ∧ b ≤ j + 3 := by
                  simp (disch := decide) only [Ex.eval, ρ1, setR_other, hρDW, hρB] at hz; omega
                have h1 := h1000 eSrc eSrc eTwoX eCar0 (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  hAllSrc hAllSrc hAllTwoX hAllCar0 hSrcLe hSrcLe hTwoXLe hCar0Le false
                have h2 := h1000 (eCol 0) (eCol 1) eS01 eCar1 (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (hAllCol 0 (by omega)) (hAllCol 1 (by omega)) hAllS01 hAllCar1
                  (hColLe 0 (by omega)) (hColLe 1 (by omega)) hS01Le hCar1Le false
                have h3 := h1000 (eCol 2) (eCol 3) eS23 eCar2 (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (hAllCol 2 (by omega)) (hAllCol 3 (by omega)) hAllS23 hAllCar2
                  (hColLe 2 (by omega)) (hColLe 3 (by omega)) hS23Le hCar2Le false
                have h4 := h1000 eS01 eS23 eS0123 eCar3 (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  hAllS01 hAllS23 hAllS0123 hAllCar3 hS01Le hS23Le hS0123Le hCar3Le false
                have h5 := h1000 eTwoX eS0123 eDst eCar4 (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  hAllTwoX hAllS0123 hAllDst hAllCar4 hTwoXLe hS0123Le hDstLe hCar4Le true
                refine ((h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono ?_).out ?_
                · unfold cb at *; omega
                · have he1 : sb + 4 * Bmg c + 2 * Cmg c = sb + 4 * Bmg c + Cmg c + Cmg c := by omega
                  have he2 : sb + 4 * Bmg c + 3 * Cmg c = sb + 4 * Bmg c + Cmg c + Cmg c + Cmg c := by omega
                  have he3 : sb + 4 * Bmg c + 4 * Cmg c = sb + 4 * Bmg c + Cmg c + Cmg c + Cmg c + Cmg c := by omega
                  simp (disch := decide) only [mgHouse4RightCellNG, hin, and_self, ↓reduceIte, E_append,
                    eSrc, eDst, eTwoX, eS01, eS23, eS0123, eCar0, eCar1, eCar2, eCar3, eCar4, eCol,
                    Ex.eval, ρ1, setR_same, setR_other, hρSrc, hρDst, hρA, hρM, hρB, hρBm, hρC, hρDW,
                    List.append_assoc, Nat.add_zero, he1, he2, he3, mgCellOff]; rfl)
              (fun hnz => by
                have hout : ¬(j ≤ b ∧ b ≤ j + 3) := by
                  simp (disch := decide) only [Ex.eval, ρ1, setR_other, hρDW, hρB] at hnz; omega
                have h1 := h1000 eSrc eSrc eDst eCar0 (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  hAllSrc hAllSrc hAllDst hAllCar0 hSrcLe hSrcLe hDstLe hCar0Le false
                refine (h1.mono (cb_c (by decide))).out ?_
                simp (disch := decide) only [mgHouse4RightCellNG, hout, ↓reduceIte,
                  eSrc, eDst, eCar0, Ex.eval, ρ1, setR_same, setR_other, hρSrc, hρDst, hρA, hρM, hρB, hρBm, sb, mgCellOff])
            refine ((hsSb.seq (hIf.seq hcl5)).mono ?_).out (by simp only [List.nil_append, List.append_nil])
            have hcc : cb B ((Ex.reg cwDW).sub (.reg cwBIdx) |>.add ((Ex.reg cwBIdx).sub ((Ex.reg cwDW).add (.const 3)))).cc
                ((Ex.reg cwDW).sub (.reg cwBIdx) |>.add ((Ex.reg cwBIdx).sub ((Ex.reg cwDW).add (.const 3)))).dd ≤ cb B 400 3 := by
              simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have hlin : 6 * B + 6 ≤ cb B 12 3 :=
              Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
            unfold cb at *; omega)
      refine (hInner.mono ?_).out (by
        simp (disch := decide) only [Ex.eval, σa, setR_other, hM, E_flatMap])
      exact cb_c (by decide))
  refine (hOuter.mono ?_).out (by
    simp only [Ex.eval, hM, E_flatMap, j])
  exact cb_c (by decide)

theorem mgOpHouse4_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat) (σ : Regs NR)
    (hctx : MgCtx c σ) (ht : σ cwTB < Lmg c) (hj : 0 < σ cwDW ∧ σ cwDW + 3 < Mmg c)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) mgOpHouse4 σ p σ p (cb B 820000 5)
      (E (Wmg c) (mgOpStageNG c (σ cwTB) (.mgHouse4 ⟨σ cwDW, by omega⟩ hj))) := by
  obtain ⟨hM_le, hB_le, hC_le, hCL_le, hTB_le, hPS_le, hSTR_le, hOUT_le, hA_le, hW_le⟩ := mg_bounds c B hB
  let t := σ cwTB
  have hσTB : σ cwTB = t := rfl
  have ht_le : t ≤ B := by unfold Lmg at ht; omega
  have htab_le : mgTabBase c t + STRIDEmg c ≤ OUTmg c := mgTab_step_le_OUT c ht
  have htab1_le : mgTabBase c (t + 1) + TBYTESmg c ≤ OUTmg c := by
    have h1 : mgTabBase c (t + 1) ≤ mgTabBase c (Lmg c) := by
      unfold mgTabBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
    unfold OUTmg at *; omega
  have hCLPS : CELLSmg c * PSCRmg c ≤ STRIDEmg c := by unfold STRIDEmg; omega
  have hmidScr_le : mgMidScr c t + CELLSmg c * PSCRmg c ≤ OUTmg c := by
    unfold mgMidScr STRIDEmg at *; omega
  have hmid_le : mgMidBase c t + TBYTESmg c ≤ OUTmg c := by
    unfold mgMidBase mgMidScr STRIDEmg at *; omega
  have houtScr_le : mgOutScr c t + CELLSmg c * PSCRmg c ≤ OUTmg c := by
    unfold mgOutScr mgMidBase mgMidScr STRIDEmg at *; omega
  have htSTR_le : t * STRIDEmg c ≤ OUTmg c := by unfold mgTabBase at htab_le; omega
  have s1 := setE_to (w := encodeQuantumCircuit c) B cwW (by decide)
    (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (by decide) σ p hctx.clean
    (by simp only [Ex.AllLe, Ex.eval, hσTB, hctx.cwB, hctx.cwSTRIDE]; unfold mgTabBase at htab_le; omega)
    hctx.zW (mgTabBase c t) (by simp only [Ex.eval, hctx.cwB, hctx.cwSTRIDE]; rfl) (by simp [Ex.cc, Ex.dd])
  let σ1 := setR σ cwW (mgTabBase c t)
  have hc1 : Clean σ1 := hctx.clean.setR cwW (by decide) _
  have s2 := setE_to (w := encodeQuantumCircuit c) B cwWC (by decide)
    (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwTBYTES)) (.mul (.reg cwCELLS) (.reg cwGSCR)))
    (by decide) σ1 p hc1
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ1, setR_other, hσTB, hctx.cwB, hctx.cwSTRIDE, hctx.cwTBYTES, hctx.cwCELLS, hctx.cwGSCR]
        unfold mgMidBase at hmid_le; unfold mgMidScr mgTabBase at hmid_le hmidScr_le; omega)
    (by simp (disch := decide) only [σ1, setR_other, hctx.zWC]) (mgMidBase c t)
    (by simp (disch := decide) only [Ex.eval, σ1, setR_other, hctx.cwB, hctx.cwSTRIDE, hctx.cwTBYTES, hctx.cwCELLS, hctx.cwGSCR]; rfl)
    (by simp [Ex.cc, Ex.dd])
  let σ2 := setR σ1 cwWC (mgMidBase c t)
  have hc2 : Clean σ2 := hc1.setR cwWC (by decide) _
  have s3 := setE_to (w := encodeQuantumCircuit c) B cwQ5 (by decide)
    (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwTBYTES))
    (by decide) σ2 p hc2
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ2, σ1, setR_other, hσTB, hctx.cwB, hctx.cwSTRIDE, hctx.cwTBYTES]
        unfold mgMidScr mgTabBase at hmidScr_le; omega)
    (by simp (disch := decide) only [σ2, σ1, setR_other, hctx.zQ5]) (mgMidScr c t)
    (by simp (disch := decide) only [Ex.eval, σ2, σ1, setR_other, hctx.cwB, hctx.cwSTRIDE, hctx.cwTBYTES]; rfl)
    (by simp [Ex.cc, Ex.dd])
  let σ3 := setR σ2 cwQ5 (mgMidScr c t)
  have hc3 : Clean σ3 := hc2.setR cwQ5 (by decide) _
  have hLeft := mgHouse4Pass_spec c true (mgTabBase c t) (mgMidBase c t) (mgMidScr c t) B p σ3 hc3
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.rM])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.cwB])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.cwC])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.cwGSCR])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.rW])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same])
    (by simp (disch := decide) only [σ3, σ2, setR_other, setR_same])
    (by simp [σ3, setR_same])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.zAIdx])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.zAC])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.zBIdx])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.zBC])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.zX1])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.zX2])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.zX3])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.zX4])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.zX5])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.zQ1])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.zQ2])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.zQ3])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hctx.zQ4])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other]; exact hj.2)
    (by have : TBYTESmg c ≤ STRIDEmg c := by unfold STRIDEmg; omega
        omega)
    hmid_le hmidScr_le hB
  simp only [↓reduceIte] at hLeft
  have hcl3 := clear_spec (w := encodeQuantumCircuit c) cwQ5 σ3 p
  have hcl3Eq : setR σ3 cwQ5 0 = σ2 := by
    simp only [σ3, setR_setR]; exact setR_of_eq _ _ _ (by simp (disch := decide) only [σ2, σ1, setR_other, hctx.zQ5])
  rw [hcl3Eq] at hcl3
  have hcl2 := clear_spec (w := encodeQuantumCircuit c) cwWC σ2 p
  have hcl2Eq : setR σ2 cwWC 0 = σ1 := by
    simp only [σ2, setR_setR]; exact setR_of_eq _ _ _ (by simp (disch := decide) only [σ1, setR_other, hctx.zWC])
  rw [hcl2Eq] at hcl2
  have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwW σ1 p
  have hcl1Eq : setR σ1 cwW 0 = σ := by
    simp only [σ1, setR_setR]; exact setR_of_eq _ _ _ hctx.zW
  rw [hcl1Eq] at hcl1
  have r1 := setE_to (w := encodeQuantumCircuit c) B cwW (by decide)
    (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwTBYTES)) (.mul (.reg cwCELLS) (.reg cwGSCR)))
    (by decide) σ p hctx.clean
    (by simp only [Ex.AllLe, Ex.eval, hσTB, hctx.cwB, hctx.cwSTRIDE, hctx.cwTBYTES, hctx.cwCELLS, hctx.cwGSCR]
        unfold mgMidBase at hmid_le; unfold mgMidScr mgTabBase at hmid_le hmidScr_le; omega)
    hctx.zW (mgMidBase c t)
    (by simp only [Ex.eval, hctx.cwB, hctx.cwSTRIDE, hctx.cwTBYTES, hctx.cwCELLS, hctx.cwGSCR]; rfl)
    (by simp [Ex.cc, Ex.dd])
  let τ1 := setR σ cwW (mgMidBase c t)
  have hτ1 : Clean τ1 := hctx.clean.setR cwW (by decide) _
  have r2 := setE_to (w := encodeQuantumCircuit c) B cwWC (by decide)
    (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwSTRIDE))
    (by decide) τ1 p hτ1
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ1, setR_other, hσTB, hctx.cwB, hctx.cwSTRIDE]
        unfold mgTabBase at htab_le; omega)
    (by simp (disch := decide) only [τ1, setR_other, hctx.zWC]) (mgTabBase c (t + 1))
    (by simp (disch := decide) only [Ex.eval, τ1, setR_other, hσTB, hctx.cwB, hctx.cwSTRIDE]
        unfold mgTabBase; rw [Nat.succ_mul]; omega)
    (by simp [Ex.cc, Ex.dd])
  let τ2 := setR τ1 cwWC (mgTabBase c (t + 1))
  have hτ2 : Clean τ2 := hτ1.setR cwWC (by decide) _
  have r3 := setE_to (w := encodeQuantumCircuit c) B cwQ5 (by decide)
    (.add (.add (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwTBYTES)) (.mul (.reg cwCELLS) (.reg cwGSCR))) (.reg cwTBYTES))
    (by decide) τ2 p hτ2
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ2, τ1, setR_other, hσTB, hctx.cwB, hctx.cwSTRIDE, hctx.cwTBYTES, hctx.cwCELLS, hctx.cwGSCR]
        unfold mgOutScr at houtScr_le; unfold mgMidBase at houtScr_le hmid_le; unfold mgMidScr mgTabBase at houtScr_le hmid_le hmidScr_le; omega)
    (by simp (disch := decide) only [τ2, τ1, setR_other, hctx.zQ5]) (mgOutScr c t)
    (by simp (disch := decide) only [Ex.eval, τ2, τ1, setR_other, hctx.cwB, hctx.cwSTRIDE, hctx.cwTBYTES, hctx.cwCELLS, hctx.cwGSCR]; rfl)
    (by simp [Ex.cc, Ex.dd])
  let τ3 := setR τ2 cwQ5 (mgOutScr c t)
  have hτ3 : Clean τ3 := hτ2.setR cwQ5 (by decide) _
  have hRight := mgHouse4Pass_spec c false (mgMidBase c t) (mgTabBase c (t + 1)) (mgOutScr c t) B p τ3 hτ3
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.rM])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.cwB])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.cwC])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.cwGSCR])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.rW])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, setR_same])
    (by simp (disch := decide) only [τ3, τ2, setR_other, setR_same])
    (by simp [τ3, setR_same])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.zAIdx])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.zAC])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.zBIdx])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.zBC])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.zX1])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.zX2])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.zX3])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.zX4])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.zX5])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.zQ1])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.zQ2])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.zQ3])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx.zQ4])
    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other]; exact hj.2)
    hmid_le htab1_le houtScr_le hB
  simp only [Bool.false_eq_true, ↓reduceIte] at hRight
  have hrcl3 := clear_spec (w := encodeQuantumCircuit c) cwQ5 τ3 p
  have hrcl3Eq : setR τ3 cwQ5 0 = τ2 := by
    simp only [τ3, setR_setR]; exact setR_of_eq _ _ _ (by simp (disch := decide) only [τ2, τ1, setR_other, hctx.zQ5])
  rw [hrcl3Eq] at hrcl3
  have hrcl2 := clear_spec (w := encodeQuantumCircuit c) cwWC τ2 p
  have hrcl2Eq : setR τ2 cwWC 0 = τ1 := by
    simp only [τ2, setR_setR]; exact setR_of_eq _ _ _ (by simp (disch := decide) only [τ1, setR_other, hctx.zWC])
  rw [hrcl2Eq] at hrcl2
  have hrcl1 := clear_spec (w := encodeQuantumCircuit c) cwW τ1 p
  have hrcl1Eq : setR τ1 cwW 0 = σ := by
    simp only [τ1, setR_setR]; exact setR_of_eq _ _ _ hctx.zW
  rw [hrcl1Eq] at hrcl1
  have h620 := cb_d (B := B) (c := 620) (d := 2) (d' := 5) (by decide)
  have hcl_le : ∀ v ≤ OUTmg c, 6 * v + 2 ≤ cb B 10 5 := fun v hv =>
    Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hPass2 := (r1.seq (r2.seq (r3.seq (hRight.seq (hrcl3.seq (hrcl2.seq hrcl1)))))).mono (C' := cb B 410000 5) (by
    have h4 := hcl_le (τ3 cwQ5) (by simp [τ3, setR_same]; omega)
    have h5 := hcl_le (τ2 cwWC) (by simp [τ2, setR_same]; omega)
    have h6 := hcl_le (τ1 cwW) (by simp [τ1, setR_same]; omega)
    unfold cb at *; omega)
  refine ((s1.seq (s2.seq (s3.seq (hLeft.seq (hcl3.seq (hcl2.seq (hcl1.seq hPass2))))))).mono (C' := cb B 820000 5) (by
    have h1 := hcl_le (σ3 cwQ5) (by simp [σ3, setR_same]; omega)
    have h2 := hcl_le (σ2 cwWC) (by simp [σ2, setR_same]; omega)
    have h3 := hcl_le (σ1 cwW) (by simp [σ1, setR_same]; omega)
    unfold cb at *; omega)).out (by
      have hσ3DW : σ3 cwDW = σ cwDW := by simp (disch := decide) only [σ3, σ2, σ1, setR_other]
      have hτ3DW : τ3 cwDW = σ cwDW := by simp (disch := decide) only [τ3, τ2, τ1, setR_other]
      simp only [hσ3DW, hτ3DW, mgOpStageNG, E_append, List.nil_append, List.append_nil, t])

/-! ### Phase 4: Single-pass FSM parser & op-stage emitter `mgAllOps` -/

private abbrev MgFsmState := Nat × Nat × Nat × Nat

private def mgFsmNx (m : Nat) (g : QGate m) (st : MgFsmState) : MgFsmState :=
  let (mode, skip, savedJ, t) := st
  match mode with
  | 0 =>
    match g with
    | .x _ => (0, 0, 0, t + 1)
    | .h j => (1, 0, j.val, t)
    | .cnot j _ _ => (3, 0, j.val, t)
    | .toffoli _ _ _ _ _ => (6, 0, 0, t)
  | 1 => (2, 0, savedJ, t)
  | 2 => (0, 0, 0, t + 1)
  | 3 =>
    match g with
    | .h _ => (4, 0, savedJ, t)
    | .cnot c2 _ _ =>
      if c2.val = savedJ + 1 then
        if savedJ + 1 < m then (5, 4, 0, t + 1) else (6, 0, 0, t)
      else
        if 0 < savedJ ∧ savedJ + 3 < m then (5, 113, 0, t + 1) else (6, 0, 0, t)
    | _ => (6, 0, 0, t)
  | 4 =>
    if savedJ + 1 < m then (0, 0, 0, t + 1) else (6, 0, 0, t)
  | 5 =>
    if skip - 1 = 0 then (0, 0, 0, t) else (5, skip - 1, 0, t)
  | _ => (mode, skip, savedJ, t)

private def mgFsmOut {n : Nat} (c : QuantumCircuit n) (g : QGate (Mmg c)) (st : MgFsmState) : List OutSym :=
  let (mode, _, savedJ, t) := st
  match mode with
  | 0 =>
    match g with
    | .x j => E (Wmg c) (mgOpStageNG c t (.mgX j))
    | _ => []
  | 2 =>
    if h : savedJ < Mmg c then E (Wmg c) (mgOpStageNG c t (.mgZ ⟨savedJ, h⟩)) else []
  | 3 =>
    match g with
    | .cnot c2 _ _ =>
      if c2.val = savedJ + 1 then
        if hj : savedJ + 1 < Mmg c then E (Wmg c) (mgOpStageNG c t (.mgFSWAP ⟨savedJ, by omega⟩ hj)) else []
      else
        if hj : 0 < savedJ ∧ savedJ + 3 < Mmg c then E (Wmg c) (mgOpStageNG c t (.mgHouse4 ⟨savedJ, by omega⟩ hj)) else []
    | _ => []
  | 4 =>
    if hj : savedJ + 1 < Mmg c then E (Wmg c) (mgOpStageNG c t (.mgGHH ⟨savedJ, by omega⟩ hj)) else []
  | _ => []

private theorem mgFsm_skip {n : Nat} (c : QuantumCircuit n) (k : Nat) :
    ∀ (gs : List (QGate (Mmg c))) (t : Nat),
      scanOut (mgFsmOut c) (mgFsmNx (Mmg c)) gs (5, k + 1, 0, t) =
        scanOut (mgFsmOut c) (mgFsmNx (Mmg c)) (gs.drop (k + 1)) (0, 0, 0, t) ∧
      (scanFold (mgFsmNx (Mmg c)) gs (5, k + 1, 0, t)).2.2.2 =
        (scanFold (mgFsmNx (Mmg c)) (gs.drop (k + 1)) (0, 0, 0, t)).2.2.2 := by
  induction k with
  | zero =>
    intro gs t
    cases gs with
    | nil => simp [scanOut, scanFold]
    | cons g r => simp [scanOut, scanFold, mgFsmOut, mgFsmNx]
  | succ k ih =>
    intro gs t
    cases gs with
    | nil => simp [scanOut, scanFold]
    | cons g r =>
      simp only [scanOut, scanFold, mgFsmOut, mgFsmNx, List.drop_succ_cons]
      have hne : k + 1 + 1 - 1 ≠ 0 := by omega
      have heq : k + 1 + 1 - 1 = k + 1 := by omega
      simp only [heq]
      exact ih r t

private theorem mgFsm_dead {n : Nat} (c : QuantumCircuit n) :
    ∀ (gs : List (QGate (Mmg c))) (t : Nat),
      scanOut (mgFsmOut c) (mgFsmNx (Mmg c)) gs (6, 0, 0, t) = [] ∧
      (scanFold (mgFsmNx (Mmg c)) gs (6, 0, 0, t)).2.2.2 = t := by
  intro gs
  induction gs with
  | nil => intro t; simp [scanOut, scanFold]
  | cons g r ih => intro t; simp [scanOut, scanFold, mgFsmOut, mgFsmNx, ih t]

private theorem mgFsm_eq_parse {n : Nat} (c : QuantumCircuit n) (fuel : Nat) :
    ∀ (gs : List (QGate (Mmg c))) (t : Nat), gs.length ≤ fuel →
      scanOut (mgFsmOut c) (mgFsmNx (Mmg c)) gs (0, 0, 0, t) =
        E (Wmg c) (mgAllOpsNG c t (parseMatchgateFuel fuel gs)) ∧
      (scanFold (mgFsmNx (Mmg c)) gs (0, 0, 0, t)).2.2.2 =
        t + (parseMatchgateFuel fuel gs).length := by
  induction fuel with
  | zero =>
    intro gs t hle
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [scanOut, scanFold, parseMatchgateFuel, mgAllOpsNG]
  | succ f ih =>
    intro gs t hle
    cases gs with
    | nil => simp [scanOut, scanFold, parseMatchgateFuel, mgAllOpsNG]
    | cons g1 r1 =>
      cases g1 with
      | x j =>
        have hlen : r1.length ≤ f := by simp at hle; omega
        obtain ⟨ho, hf⟩ := ih r1 (t + 1) hlen
        simp only [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG, E_append,
          List.length_cons, ho, hf]
        exact ⟨trivial, by omega⟩
      | toffoli a b d h1 h2 =>
        obtain ⟨ho, hf⟩ := mgFsm_dead c r1 t
        simp [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG, ho, hf]
      | h j =>
        cases r1 with
        | nil => simp [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG]
        | cons g2 r2 =>
          cases r2 with
          | nil => simp [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG]
          | cons g3 rest =>
            have hlen : rest.length ≤ f := by simp at hle; omega
            obtain ⟨ho, hf⟩ := ih rest (t + 1) hlen
            simp only [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG, E_append,
              j.isLt, ↓reduceDIte, List.nil_append, List.length_cons, ho, hf]
            exact ⟨trivial, by omega⟩
      | cnot j b hne =>
        cases r1 with
        | nil => simp [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG]
        | cons g2 r2 =>
          cases g2 with
          | x _ =>
            obtain ⟨ho, hf⟩ := mgFsm_dead c r2 t
            simp [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG, ho, hf]
          | toffoli _ _ _ _ _ =>
            obtain ⟨ho, hf⟩ := mgFsm_dead c r2 t
            simp [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG, ho, hf]
          | h _ =>
            cases r2 with
            | nil => simp [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG]
            | cons g3 rest =>
              by_cases hj : j.val + 1 < Mmg c
              · have hlen : rest.length ≤ f := by simp at hle; omega
                obtain ⟨ho, hf⟩ := ih rest (t + 1) hlen
                simp only [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG, E_append,
                  hj, ↓reduceDIte, ↓reduceIte, List.nil_append, List.length_cons, ho, hf]
                exact ⟨trivial, by omega⟩
              · obtain ⟨ho, hf⟩ := mgFsm_dead c rest t
                simp [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG, hj, ho, hf]
          | cnot c2 t2 hne2 =>
            by_cases hc : c2.val = j.val + 1
            · by_cases hj : j.val + 1 < Mmg c
              · have hdrop : (QGate.cnot j b hne :: QGate.cnot c2 t2 hne2 :: r2).drop 6 = r2.drop 4 := rfl
                have hlen : (r2.drop 4).length ≤ f := by
                  have := List.length_drop (i := 4) (l := r2); simp at hle; omega
                obtain ⟨hs1, hs2⟩ := mgFsm_skip c 3 r2 (t + 1)
                obtain ⟨ho, hf⟩ := ih (r2.drop 4) (t + 1) hlen
                simp only [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG, E_append,
                  hc, hj, ↓reduceIte, ↓reduceDIte, List.nil_append, List.length_cons, hdrop, hs1, hs2, ho, hf]
                exact ⟨trivial, by omega⟩
              · obtain ⟨ho, hf⟩ := mgFsm_dead c r2 t
                simp [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG, hc, hj, ho, hf]
            · by_cases hj : 0 < j.val ∧ j.val + 3 < Mmg c
              · have hdrop : (QGate.cnot j b hne :: QGate.cnot c2 t2 hne2 :: r2).drop 115 = r2.drop 113 := rfl
                have hlen : (r2.drop 113).length ≤ f := by
                  have := List.length_drop (i := 113) (l := r2); simp at hle; omega
                obtain ⟨hs1, hs2⟩ := mgFsm_skip c 112 r2 (t + 1)
                obtain ⟨ho, hf⟩ := ih (r2.drop 113) (t + 1) hlen
                simp only [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG, E_append,
                  hc, hj, and_self, ↓reduceIte, ↓reduceDIte, List.nil_append, List.length_cons, hdrop, hs1, hs2, ho, hf]
                exact ⟨trivial, by omega⟩
              · obtain ⟨ho, hf⟩ := mgFsm_dead c r2 t
                simp [scanOut, scanFold, mgFsmOut, mgFsmNx, parseMatchgateFuel, mgAllOpsNG, hc, hj, ho, hf]

private def mgFsmInv {n : Nat} (c : QuantumCircuit n) (rem : List (QGate (Mmg c))) (st : MgFsmState) : Prop :=
  st.1 ≤ 6 ∧ st.2.1 ≤ 113 ∧ (st.2.2.1 < Mmg c ∨ st.2.2.1 = 0) ∧
  (st.1 ∈ [1, 2, 3, 4] → st.2.2.1 < Mmg c) ∧
  (st.1 = 5 → 0 < st.2.1) ∧
  (st.1 ∉ [1, 2, 3, 4] → st.2.2.1 = 0) ∧
  (st.1 ≠ 5 → st.2.1 = 0) ∧
  st.2.2.2 + rem.length ≤ Lmg c

private theorem mgFsmInv_step {n : Nat} (c : QuantumCircuit n) (g : QGate (Mmg c))
    (rem : List (QGate (Mmg c))) (st : MgFsmState)
    (h : mgFsmInv c (g :: rem) st) : mgFsmInv c rem (mgFsmNx (Mmg c) g st) := by
  rcases st with ⟨mode, skip, savedJ, t⟩
  rcases h with ⟨hm, hsk, hj0, hjm, hskp, hjz, hskz, ht⟩
  dsimp only at hm hsk hj0 hjm hskp hjz hskz ht
  simp only [List.length_cons] at ht
  match mode with
  | 0 =>
    cases g with
    | x _ =>
      simp only [mgFsmNx]; dsimp only [mgFsmInv]
      exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, fun _ => rfl, by omega⟩
    | h j =>
      simp only [mgFsmNx]; dsimp only [mgFsmInv]
      exact ⟨by omega, by omega, Or.inl j.isLt, fun _ => j.isLt, by omega, by simp, fun _ => rfl, by omega⟩
    | cnot j _ _ =>
      simp only [mgFsmNx]; dsimp only [mgFsmInv]
      exact ⟨by omega, by omega, Or.inl j.isLt, fun _ => j.isLt, by omega, by simp, fun _ => rfl, by omega⟩
    | toffoli _ _ _ _ _ =>
      simp only [mgFsmNx]; dsimp only [mgFsmInv]
      exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, fun _ => rfl, by omega⟩
  | 1 =>
    have hjlt : savedJ < Mmg c := hjm (by simp)
    simp only [mgFsmNx]; dsimp only [mgFsmInv]
    exact ⟨by omega, by omega, Or.inl hjlt, fun _ => hjlt, by omega, by simp, fun _ => rfl, by omega⟩
  | 2 =>
    simp only [mgFsmNx]; dsimp only [mgFsmInv]
    exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, fun _ => rfl, by omega⟩
  | 3 =>
    have hjlt : savedJ < Mmg c := hjm (by simp)
    cases g with
    | h _ =>
      simp only [mgFsmNx]; dsimp only [mgFsmInv]
      exact ⟨by omega, by omega, Or.inl hjlt, fun _ => hjlt, by omega, by simp, fun _ => rfl, by omega⟩
    | x _ =>
      simp only [mgFsmNx]; dsimp only [mgFsmInv]
      exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, fun _ => rfl, by omega⟩
    | toffoli _ _ _ _ _ =>
      simp only [mgFsmNx]; dsimp only [mgFsmInv]
      exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, fun _ => rfl, by omega⟩
    | cnot c2 _ _ =>
      simp only [mgFsmNx]
      split
      · split
        · dsimp only [mgFsmInv]; exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, by omega, by omega⟩
        · dsimp only [mgFsmInv]; exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, fun _ => rfl, by omega⟩
      · split
        · dsimp only [mgFsmInv]; exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, by omega, by omega⟩
        · dsimp only [mgFsmInv]; exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, fun _ => rfl, by omega⟩
  | 4 =>
    simp only [mgFsmNx]
    split
    · dsimp only [mgFsmInv]; exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, fun _ => rfl, by omega⟩
    · dsimp only [mgFsmInv]; exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, fun _ => rfl, by omega⟩
  | 5 =>
    simp only [mgFsmNx]
    have hpos : 0 < skip := hskp rfl
    split
    · dsimp only [mgFsmInv]; exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, fun _ => rfl, by omega⟩
    · dsimp only [mgFsmInv]; exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, by omega, by omega⟩
  | m + 6 =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [mgFsmNx]; dsimp only [mgFsmInv]
    exact ⟨by omega, by omega, hj0, hjm, hskp, hjz, hskz, by omega⟩

private def mgFsmReg {n : Nat} (c : QuantumCircuit n) (st : MgFsmState) : Regs NR :=
  setR (setR (setR (setR (MGG c) cwT st.1) cwTC st.2.1) cwDW st.2.2.1) cwTB st.2.2.2

private theorem mgFsmReg_ext {n : Nat} (c : QuantumCircuit n)
    (a1 b1 c1 d1 a2 b2 c2 d2 : Nat) (r : Rg)
    (ha : r = cwT → a1 = a2) (hb : r = cwTC → b1 = b2)
    (hc : r = cwDW → c1 = c2) (hd : r = cwTB → d1 = d2) :
    mgFsmReg c (a1, b1, c1, d1) r = mgFsmReg c (a2, b2, c2, d2) r := by
  by_cases eTB : r = cwTB; · subst eTB; simp [mgFsmReg, hd rfl]
  by_cases eDW : r = cwDW; · subst eDW; simp (disch := decide) only [mgFsmReg, setR_same, setR_other, hc rfl]
  by_cases eTC : r = cwTC; · subst eTC; simp (disch := decide) only [mgFsmReg, setR_same, setR_other, hb rfl]
  by_cases eT : r = cwT; · subst eT; simp (disch := decide) only [mgFsmReg, setR_same, setR_other, ha rfl]
  simp only [mgFsmReg, setR_other _ _ eTB, setR_other _ _ eDW, setR_other _ _ eTC, setR_other _ _ eT]

/-- Shared FSM step dispatcher: handles modes `1, 2, 4, 5, 6` uniformly and dispatches
    modes `0` and `3` to the gate-specific handlers `onMode0` and `onMode3`. -/
def mgStep (onMode0 onMode3 : Stmt NR) : Stmt NR :=
  ifE (.reg cwT) onMode0
    (ifE (.sub (.reg cwT) (.const 1)) (.inc cwT)
      (ifE (.sub (.reg cwT) (.const 2))
        (.seq mgOpZ (.seq (.inc cwTB) (.seq (clear cwDW) (.seq (.dec cwT) (.dec cwT)))))
        (ifE (.sub (.reg cwT) (.const 3)) onMode3
          (ifE (.sub (.reg cwT) (.const 4))
            (ifE (.sub (.reg rM) (.add (.reg cwDW) (.const 1)))
              (.seq (clear cwDW) (.seq (.inc cwT) (.inc cwT)))
              (.seq mgOpGHH (.seq (.inc cwTB) (.seq (clear cwDW) (clear cwT)))))
            (ifE (.sub (.reg cwT) (.const 5))
              (.seq (.dec cwTC) (ifE (.reg cwTC) (clear cwT) .skip))
              .skip)))))

private def mgStepX : Stmt NR :=
  mgStep
    (.seq (setE cwDW (.reg rG3)) (.seq mgOpX (.seq (.inc cwTB) (clear cwDW))))
    (.seq (clear cwDW) (.seq (.inc cwT) (.seq (.inc cwT) (.inc cwT))))

private def mgStepH : Stmt NR :=
  mgStep
    (.seq (setE cwDW (.reg rG3)) (.inc cwT))
    (.inc cwT)

private def mgStepT : Stmt NR :=
  mgStep
    (setE cwT (.const 6))
    (.seq (clear cwDW) (.seq (.inc cwT) (.seq (.inc cwT) (.inc cwT))))

private def mgStepC : Stmt NR :=
  mgStep
    (.seq (setE cwDW (.reg rG1)) (.seq (.inc cwT) (.seq (.inc cwT) (.inc cwT))))
    (ifE (.add (.sub (.reg rG1) (.add (.reg cwDW) (.const 1)))
               (.sub (.add (.reg cwDW) (.const 1)) (.reg rG1)))
      (ifE (.sub (.reg rM) (.add (.reg cwDW) (.const 1)))
        (.seq (clear cwDW) (.seq (.inc cwT) (.seq (.inc cwT) (.inc cwT))))
        (.seq mgOpFSWAP (.seq (.inc cwTB) (.seq (clear cwDW) (.seq (.inc cwT) (.seq (.inc cwT) (setE cwTC (.const 4))))))))
      (ifE (.reg cwDW)
        (.seq (clear cwDW) (.seq (.inc cwT) (.seq (.inc cwT) (.inc cwT))))
        (ifE (.sub (.reg rM) (.add (.reg cwDW) (.const 3)))
          (.seq (clear cwDW) (.seq (.inc cwT) (.seq (.inc cwT) (.inc cwT))))
          (.seq mgOpHouse4 (.seq (.inc cwTB) (.seq (clear cwDW) (.seq (.inc cwT) (.seq (.inc cwT) (setE cwTC (.const 113))))))))))

/-- Phase 4: rewind past header, run single-pass FSM `scan`, and clear `cwT, cwTC, cwDW`
    leaving `cwTB = (parseMatchgate c.gates).length`. -/
def mgAllOps : Stmt NR :=
  .seq .rewind
    (.seq (readN cwX1)
      (.seq (clear cwX1)
        (.seq (readN cwX1)
          (.seq (clear cwX1)
            (.seq (scan mgStepX mgStepC mgStepT mgStepH)
              (.seq (clear cwT) (.seq (clear cwTC) (clear cwDW))))))))

private theorem mgFsm_ctx {n : Nat} (c : QuantumCircuit n) (σ : Regs NR)
    (hEq : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 →
      r ≠ cwT → r ≠ cwTC → r ≠ cwDW → r ≠ cwTB → σ r = MGG c r) :
    MgCtx c σ := by
  have h1 : ∀ r : Rg, r.val ≤ 17 → σ r = MGG c r := fun r hr =>
    hEq r (by intro h; subst h; revert hr; decide) (by intro h; subst h; revert hr; decide)
          (by intro h; subst h; revert hr; decide) (by intro h; subst h; revert hr; decide)
          (by intro h; subst h; revert hr; decide) (by intro h; subst h; revert hr; decide)
          (by intro h; subst h; revert hr; decide) (by intro h; subst h; revert hr; decide)
  have hclean : Clean σ := fun s hs => by
    have hns : s ≠ rFL ∧ s ≠ rG1 ∧ s ≠ rG2 ∧ s ≠ rG3 ∧
               s ≠ cwT ∧ s ≠ cwTC ∧ s ≠ cwDW ∧ s ≠ cwTB := by
      revert s hs; decide
    rw [hEq s hns.1 hns.2.1 hns.2.2.1 hns.2.2.2.1 hns.2.2.2.2.1 hns.2.2.2.2.2.1 hns.2.2.2.2.2.2.1 hns.2.2.2.2.2.2.2]
    exact MGG_clean c s hs
  refine ⟨hclean, h1 rM (by decide), h1 cwB (by decide), h1 cwC (by decide),
    h1 cwCELLS (by decide), h1 cwTBYTES (by decide), h1 cwSTRIDE (by decide),
    h1 cwGSCR (by decide), h1 rW (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [hEq _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact MGG_hi c _ (by decide)

private theorem mgStep_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (g : QGate (Mmg c)) (rem : List (QGate (Mmg c))) (st : MgFsmState)
    (onMode0 onMode3 : Stmt NR) (τ τ' : Regs NR)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B)
    (hInv : mgFsmInv c (g :: rem) st)
    (hτ : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ r = mgFsmReg c st r)
    (hτ' : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ' r = mgFsmReg c (mgFsmNx (Mmg c) g st) r)
    (hScanEq : τ' rFL = τ rFL ∧ τ' rG1 = τ rG1 ∧ τ' rG2 = τ rG2 ∧ τ' rG3 = τ rG3)
    (hM0 : st.1 = 0 → Runs (encodeQuantumCircuit c) onMode0 τ p τ' p (cb B 850000 5) (mgFsmOut c g st))
    (hM3 : st.1 = 3 → Runs (encodeQuantumCircuit c) onMode3 τ p τ' p (cb B 850000 5) (mgFsmOut c g st)) :
    Runs (encodeQuantumCircuit c) (mgStep onMode0 onMode3) τ p τ' p (cb B 900000 5) (mgFsmOut c g st) := by
  obtain ⟨hM_le, hB_le, _, _, _, _, _, _, _, _⟩ := mg_bounds c B hB
  rcases st with ⟨mode, skip, savedJ, t⟩
  rcases hInv with ⟨hm, hsk, hj0, hjm, hskp, hjz, hskz, ht⟩
  simp only [List.length_cons] at ht
  have hctx : MgCtx c τ := mgFsm_ctx c τ (fun r h1 h2 h3 h4 h5 h6 h7 h8 => by
    rw [hτ r h1 h2 h3 h4]; unfold mgFsmReg; simp [setR_other _ _ h5, setR_other _ _ h6, setR_other _ _ h7, setR_other _ _ h8])
  have hτT : τ cwT = mode := by rw [hτ cwT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [mgFsmReg, setR_other, setR_same]
  have hτTC : τ cwTC = skip := by rw [hτ cwTC (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [mgFsmReg, setR_other, setR_same]
  have hτDW : τ cwDW = savedJ := by rw [hτ cwDW (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [mgFsmReg, setR_other, setR_same]
  have hτTB : τ cwTB = t := by rw [hτ cwTB (by decide) (by decide) (by decide) (by decide)]; simp only [mgFsmReg, setR_same]
  have hExt : ∀ σ : Regs NR,
      (∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → σ r = mgFsmReg c (mgFsmNx (Mmg c) g (mode, skip, savedJ, t)) r) →
      σ rFL = τ rFL → σ rG1 = τ rG1 → σ rG2 = τ rG2 → σ rG3 = τ rG3 → σ = τ' := by
    intro σ h1 hf h1' h2' h3'
    funext r
    by_cases e1 : r = rFL; · subst e1; rw [hf, hScanEq.1]
    by_cases e2 : r = rG1; · subst e2; rw [h1', hScanEq.2.1]
    by_cases e3 : r = rG2; · subst e3; rw [h2', hScanEq.2.2.1]
    by_cases e4 : r = rG3; · subst e4; rw [h3', hScanEq.2.2.2]
    rw [h1 r e1 e2 e3 e4, hτ' r e1 e2 e3 e4]
  have hlin5 : 6 * B + 6 ≤ cb B 12 5 :=
    Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have h1le5 : 1 ≤ cb B 1 5 := le_cb B 1 5
  have hcc5 : ∀ e : Ex NR, e.cc ≤ 400 → e.dd ≤ 2 → cb B e.cc e.dd ≤ cb B 400 5 := fun e hc hd =>
    Nat.le_trans (cb_c hc) (cb_d (by omega))
  -- Dispatch on mode = 0
  refine (ifE_spec (w := encodeQuantumCircuit c) B (.reg cwT) onMode0 _ τ τ' p p (cb B 890000 5)
    (mgFsmOut c g (mode, skip, savedJ, t)) (hctx.clean rCF (by decide)) hctx.clean.tz (by decide) (by decide)
    (by simp [Ex.AllLe, hτT]; omega)
    (fun hz => by simp [Ex.eval, hτT] at hz; exact (hM0 hz).mono (cb_c (by decide)))
    (fun hnz0 => by
      have hm0 : mode ≠ 0 := by simp [Ex.eval, hτT] at hnz0; omega
      refine (ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg cwT) (.const 1)) (.inc cwT) _ τ τ' p p (cb B 880000 5)
        (mgFsmOut c g (mode, skip, savedJ, t)) (hctx.clean rCF (by decide)) hctx.clean.tz (by decide) (by decide)
        (by simp [Ex.AllLe, hτT]; omega)
        (fun hz1 => by
          have hm1 : mode = 1 := by simp [Ex.eval, hτT] at hz1; omega
          subst hm1
          have hi : Runs (encodeQuantumCircuit c) (.inc cwT) τ p (setR τ cwT (τ cwT + 1)) p 1 [] :=
            ⟨1, Nat.le_refl _, Exec.inc cwT τ p⟩
          have hEq : setR τ cwT (τ cwT + 1) = τ' := hExt _ (fun r e1 e2 e3 e4 => by
            by_cases eT : r = cwT
            · subst eT; simp (disch := decide) only [setR_same, hτT, mgFsmReg, mgFsmNx, setR_other]
            · rw [setR_other _ _ eT, hτ r e1 e2 e3 e4]; exact mgFsmReg_ext c _ _ _ _ _ _ _ _ r (fun h => absurd h eT) (fun _ => hskz (by simp)) (fun _ => rfl) (fun _ => rfl))
            (by simp (disch := decide) only [setR_other]) (by simp (disch := decide) only [setR_other])
            (by simp (disch := decide) only [setR_other]) (by simp (disch := decide) only [setR_other])
          rw [hEq] at hi
          exact (hi.mono (by unfold cb at *; omega)).out (by simp [mgFsmOut]))
        (fun hnz1 => by
          have hm1 : mode ≠ 1 := by simp [Ex.eval, hτT] at hnz1; omega
          refine (ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg cwT) (.const 2))
            (.seq mgOpZ (.seq (.inc cwTB) (.seq (clear cwDW) (.seq (.dec cwT) (.dec cwT))))) _
            τ τ' p p (cb B 870000 5) (mgFsmOut c g (mode, skip, savedJ, t))
            (hctx.clean rCF (by decide)) hctx.clean.tz (by decide) (by decide)
            (by simp [Ex.AllLe, hτT]; omega)
            (fun hz2 => by
              have hm2 : mode = 2 := by simp [Ex.eval, hτT] at hz2; omega
              subst hm2
              have hjlt : savedJ < Mmg c := hjm (by simp)
              have hop := mgOpZ_spec c B p τ hctx (by rw [hτTB]; omega) (by rw [hτDW]; exact hjlt) hB
              have hi : Runs (encodeQuantumCircuit c) (.inc cwTB) τ p (setR τ cwTB (t + 1)) p 1 [] := by
                have h : Runs (encodeQuantumCircuit c) (.inc cwTB) τ p (setR τ cwTB (τ cwTB + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwTB τ p⟩
                rwa [hτTB] at h
              let τ1 := setR τ cwTB (t + 1)
              have hcl := clear_spec (w := encodeQuantumCircuit c) cwDW τ1 p
              let τ2 := setR τ1 cwDW 0
              have hd1 : Runs (encodeQuantumCircuit c) (.dec cwT) τ2 p (setR τ2 cwT 1) p 2 [] := by
                have h : Runs (encodeQuantumCircuit c) (.dec cwT) τ2 p (setR τ2 cwT (τ2 cwT - 1)) p 2 [] := ⟨2, Nat.le_refl _, Exec.dec cwT τ2 p⟩
                have hT2 : τ2 cwT = 2 := by simp (disch := decide) only [τ2, τ1, setR_other, hτT]
                simpa [hT2] using h
              let τ3 := setR τ2 cwT 1
              have hd2 : Runs (encodeQuantumCircuit c) (.dec cwT) τ3 p (setR τ3 cwT 0) p 2 [] := by
                have h : Runs (encodeQuantumCircuit c) (.dec cwT) τ3 p (setR τ3 cwT (τ3 cwT - 1)) p 2 [] := ⟨2, Nat.le_refl _, Exec.dec cwT τ3 p⟩
                simpa [τ3, setR_same] using h
              have hEq : setR τ3 cwT 0 = τ' := hExt _ (fun r e1 e2 e3 e4 => by
                by_cases eT : r = cwT; · subst eT; simp (disch := decide) only [setR_same, mgFsmReg, mgFsmNx, setR_other]
                by_cases eDW : r = cwDW; · subst eDW; simp (disch := decide) only [τ3, τ2, setR_other, setR_same, mgFsmReg, mgFsmNx]
                by_cases eTB : r = cwTB; · subst eTB; simp (disch := decide) only [τ3, τ2, τ1, setR_other, setR_same, mgFsmReg, mgFsmNx]
                simp only [τ3, τ2, τ1, setR_other _ _ eT, setR_other _ _ eDW, setR_other _ _ eTB, hτ r e1 e2 e3 e4, mgFsmNx]
                exact mgFsmReg_ext c _ _ _ _ _ _ _ _ r (fun h => absurd h eT) (fun _ => hskz (by simp)) (fun h => absurd h eDW) (fun h => absurd h eTB))
                (by simp (disch := decide) only [τ3, τ2, τ1, setR_other])
                (by simp (disch := decide) only [τ3, τ2, τ1, setR_other])
                (by simp (disch := decide) only [τ3, τ2, τ1, setR_other])
                (by simp (disch := decide) only [τ3, τ2, τ1, setR_other])
              rw [hEq] at hd2
              refine ((hop.seq (hi.seq (hcl.seq (hd1.seq hd2)))).mono ?_).out (by
                simp only [mgFsmOut, hjlt, ↓reduceDIte, hτTB, hτDW, List.append_nil])
              have hcl_le : 6 * τ1 cwDW + 2 ≤ cb B 10 5 := by
                have : τ1 cwDW = savedJ := by simp (disch := decide) only [τ1, setR_other, hτDW]
                rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
              unfold cb at *; omega)
            (fun hnz2 => by
              have hm2 : mode ≠ 2 := by simp [Ex.eval, hτT] at hnz2; omega
              refine (ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg cwT) (.const 3)) onMode3 _
                τ τ' p p (cb B 860000 5) (mgFsmOut c g (mode, skip, savedJ, t))
                (hctx.clean rCF (by decide)) hctx.clean.tz (by decide) (by decide)
                (by simp [Ex.AllLe, hτT]; omega)
                (fun hz3 => by
                  have hm3 : mode = 3 := by simp [Ex.eval, hτT] at hz3; omega
                  exact (hM3 hm3).mono (cb_c (by decide)))
                (fun hnz3 => by
                  have hm3 : mode ≠ 3 := by simp [Ex.eval, hτT] at hnz3; omega
                  refine (ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg cwT) (.const 4))
                    (ifE (.sub (.reg rM) (.add (.reg cwDW) (.const 1)))
                      (.seq (clear cwDW) (.seq (.inc cwT) (.inc cwT)))
                      (.seq mgOpGHH (.seq (.inc cwTB) (.seq (clear cwDW) (clear cwT)))))
                    (ifE (.sub (.reg cwT) (.const 5))
                      (.seq (.dec cwTC) (ifE (.reg cwTC) (clear cwT) .skip))
                      .skip)
                    τ τ' p p (cb B 200000 5) (mgFsmOut c g (mode, skip, savedJ, t))
                    (hctx.clean rCF (by decide)) hctx.clean.tz (by decide) (by decide)
                    (by simp [Ex.AllLe, hτT]; omega)
                    (fun hz4 => by
                      have hm4 : mode = 4 := by simp [Ex.eval, hτT] at hz4; omega
                      subst hm4
                      have hjlt : savedJ < Mmg c := hjm (by simp)
                      refine (ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg rM) (.add (.reg cwDW) (.const 1)))
                        (.seq (clear cwDW) (.seq (.inc cwT) (.inc cwT)))
                        (.seq mgOpGHH (.seq (.inc cwTB) (.seq (clear cwDW) (clear cwT))))
                        τ τ' p p (cb B 150000 5) (mgFsmOut c g (4, skip, savedJ, t))
                        (hctx.clean rCF (by decide)) hctx.clean.tz (by decide) (by decide)
                        (by simp [Ex.AllLe, Ex.eval, hctx.rM, hτDW]; omega)
                        (fun hzM => by
                          have hnot : ¬(savedJ + 1 < Mmg c) := by simp [Ex.eval, hctx.rM, hτDW] at hzM; omega
                          have hcl := clear_spec (w := encodeQuantumCircuit c) cwDW τ p
                          let τ1 := setR τ cwDW 0
                          have hi1 : Runs (encodeQuantumCircuit c) (.inc cwT) τ1 p (setR τ1 cwT 5) p 1 [] := by
                            have h : Runs (encodeQuantumCircuit c) (.inc cwT) τ1 p (setR τ1 cwT (τ1 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ1 p⟩
                            have hT1 : τ1 cwT = 4 := by simp (disch := decide) only [τ1, setR_other, hτT]
                            simpa [hT1] using h
                          let τ2 := setR τ1 cwT 5
                          have hi2 : Runs (encodeQuantumCircuit c) (.inc cwT) τ2 p (setR τ2 cwT 6) p 1 [] := by
                            have h : Runs (encodeQuantumCircuit c) (.inc cwT) τ2 p (setR τ2 cwT (τ2 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ2 p⟩
                            simpa [τ2, setR_same] using h
                          have hEq : setR τ2 cwT 6 = τ' := hExt _ (fun r e1 e2 e3 e4 => by
                            have hsk0 : skip = 0 := hskz (by simp)
                            by_cases eT : r = cwT; · subst eT; simp (disch := decide) only [setR_same, mgFsmReg, mgFsmNx, hnot, ↓reduceIte, setR_other]
                            by_cases eDW : r = cwDW; · subst eDW; simp (disch := decide) only [τ2, τ1, setR_other, setR_same, mgFsmReg, mgFsmNx, hnot, ↓reduceIte]
                            simp only [τ2, τ1, setR_other _ _ eT, setR_other _ _ eDW, hτ r e1 e2 e3 e4, mgFsmNx, hnot, ↓reduceIte]
                            exact mgFsmReg_ext c _ _ _ _ _ _ _ _ r (fun h => absurd h eT) (fun _ => hsk0) (fun h => absurd h eDW) (fun _ => rfl))
                            (by simp (disch := decide) only [τ2, τ1, setR_other])
                            (by simp (disch := decide) only [τ2, τ1, setR_other])
                            (by simp (disch := decide) only [τ2, τ1, setR_other])
                            (by simp (disch := decide) only [τ2, τ1, setR_other])
                          rw [hEq] at hi2
                          refine ((hcl.seq (hi1.seq hi2)).mono ?_).out (by simp [mgFsmOut, hnot])
                          have hcl_le : 6 * τ cwDW + 2 ≤ cb B 10 5 := by
                            rw [hτDW]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                          unfold cb at *; omega)
                        (fun hnzM => by
                          have hj1 : savedJ + 1 < Mmg c := by simp [Ex.eval, hctx.rM, hτDW] at hnzM; omega
                          have hop := mgOpGHH_spec c B p τ hctx (by rw [hτTB]; omega) (by rw [hτDW]; exact hj1) hB
                          have hi : Runs (encodeQuantumCircuit c) (.inc cwTB) τ p (setR τ cwTB (t + 1)) p 1 [] := by
                            have h : Runs (encodeQuantumCircuit c) (.inc cwTB) τ p (setR τ cwTB (τ cwTB + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwTB τ p⟩
                            rwa [hτTB] at h
                          let τ1 := setR τ cwTB (t + 1)
                          have hclD := clear_spec (w := encodeQuantumCircuit c) cwDW τ1 p
                          let τ2 := setR τ1 cwDW 0
                          have hclT := clear_spec (w := encodeQuantumCircuit c) cwT τ2 p
                          have hEq : setR τ2 cwT 0 = τ' := hExt _ (fun r e1 e2 e3 e4 => by
                            have hsk0 : skip = 0 := hskz (by simp)
                            by_cases eT : r = cwT; · subst eT; simp (disch := decide) only [setR_same, mgFsmReg, mgFsmNx, hj1, ↓reduceIte, setR_other]
                            by_cases eDW : r = cwDW; · subst eDW; simp (disch := decide) only [τ2, τ1, setR_other, setR_same, mgFsmReg, mgFsmNx, hj1, ↓reduceIte]
                            by_cases eTB : r = cwTB; · subst eTB; simp (disch := decide) only [τ2, τ1, setR_other, setR_same, mgFsmReg, mgFsmNx, hj1, ↓reduceIte]
                            simp only [τ2, τ1, setR_other _ _ eT, setR_other _ _ eDW, setR_other _ _ eTB, hτ r e1 e2 e3 e4, mgFsmNx, hj1, ↓reduceIte]
                            exact mgFsmReg_ext c _ _ _ _ _ _ _ _ r (fun h => absurd h eT) (fun _ => hsk0) (fun h => absurd h eDW) (fun h => absurd h eTB))
                            (by simp (disch := decide) only [τ2, τ1, setR_other])
                            (by simp (disch := decide) only [τ2, τ1, setR_other])
                            (by simp (disch := decide) only [τ2, τ1, setR_other])
                            (by simp (disch := decide) only [τ2, τ1, setR_other])
                          rw [hEq] at hclT
                          refine ((hop.seq (hi.seq (hclD.seq hclT))).mono ?_).out (by
                            simp only [mgFsmOut, hj1, ↓reduceDIte, hτTB, hτDW, List.append_nil])
                          have hcD : 6 * τ1 cwDW + 2 ≤ cb B 10 5 := by
                            have : τ1 cwDW = savedJ := by simp (disch := decide) only [τ1, setR_other, hτDW]
                            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                          have hcT : 6 * τ2 cwT + 2 ≤ cb B 10 5 := by
                            have : τ2 cwT = 4 := by simp (disch := decide) only [τ2, τ1, setR_other, hτT]
                            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                          unfold cb at *; omega)).mono (by
                        have hcc := hcc5 (.sub (.reg rM) (.add (.reg cwDW) (.const 1))) (by decide) (by decide)
                        unfold cb at *; omega))
                    (fun hnz4 => by
                      have hm4 : mode ≠ 4 := by simp [Ex.eval, hτT] at hnz4; omega
                      refine (ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg cwT) (.const 5))
                        (.seq (.dec cwTC) (ifE (.reg cwTC) (clear cwT) .skip)) .skip
                        τ τ' p p (cb B 10000 5) (mgFsmOut c g (mode, skip, savedJ, t))
                        (hctx.clean rCF (by decide)) hctx.clean.tz (by decide) (by decide)
                        (by simp [Ex.AllLe, hτT]; omega)
                        (fun hz5 => by
                          have hm5 : mode = 5 := by simp [Ex.eval, hτT] at hz5; omega
                          subst hm5
                          have hdw0 : savedJ = 0 := hjz (by simp)
                          have hd : Runs (encodeQuantumCircuit c) (.dec cwTC) τ p (setR τ cwTC (skip - 1)) p 2 [] := by
                            have h : Runs (encodeQuantumCircuit c) (.dec cwTC) τ p (setR τ cwTC (τ cwTC - 1)) p 2 [] := ⟨2, Nat.le_refl _, Exec.dec cwTC τ p⟩
                            rwa [hτTC] at h
                          let τ1 := setR τ cwTC (skip - 1)
                          have hc1 : Clean τ1 := hctx.clean.setR cwTC (by decide) _
                          have hif0 := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwTC) (clear cwT) .skip
                            τ1 τ' p p (cb B 100 5) [] (hc1 rCF (by decide)) hc1.tz (by decide) (by decide)
                            (by simp [Ex.AllLe, τ1, setR_same]; dsimp only at hsk; omega)
                            (fun hsk0 => by
                              have hs0 : skip - 1 = 0 := by simp [Ex.eval, τ1, setR_same] at hsk0; exact hsk0
                              have hcl := clear_spec (w := encodeQuantumCircuit c) cwT τ1 p
                              have hEq : setR τ1 cwT 0 = τ' := hExt _ (fun r e1 e2 e3 e4 => by
                                by_cases eT : r = cwT; · subst eT; simp (disch := decide) only [setR_same, mgFsmReg, mgFsmNx, hs0, ↓reduceIte, setR_other]
                                by_cases eTC : r = cwTC; · subst eTC; simp (disch := decide) only [τ1, setR_other, setR_same, mgFsmReg, mgFsmNx, hs0, ↓reduceIte]
                                simp only [τ1, setR_other _ _ eT, setR_other _ _ eTC, hτ r e1 e2 e3 e4, mgFsmNx, hs0, ↓reduceIte]
                                exact mgFsmReg_ext c _ _ _ _ _ _ _ _ r (fun h => absurd h eT) (fun h => absurd h eTC) (fun _ => hdw0) (fun _ => rfl))
                                (by simp (disch := decide) only [τ1, setR_other])
                                (by simp (disch := decide) only [τ1, setR_other])
                                (by simp (disch := decide) only [τ1, setR_other])
                                (by simp (disch := decide) only [τ1, setR_other])
                              rw [hEq] at hcl
                              refine hcl.mono ?_
                              have hT1 : τ1 cwT = 5 := by simp (disch := decide) only [τ1, setR_other, hτT]
                              rw [hT1]
                              exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
                            (fun hsknz => by
                              have hsne : skip - 1 ≠ 0 := by simp [Ex.eval, τ1, setR_same] at hsknz; exact hsknz
                              have hEq : τ1 = τ' := hExt _ (fun r e1 e2 e3 e4 => by
                                by_cases eTC : r = cwTC; · subst eTC; simp (disch := decide) only [τ1, setR_same, mgFsmReg, mgFsmNx, hsne, ↓reduceIte, setR_other]
                                simp only [τ1, setR_other _ _ eTC, hτ r e1 e2 e3 e4, mgFsmNx, hsne, ↓reduceIte]
                                exact mgFsmReg_ext c _ _ _ _ _ _ _ _ r (fun _ => rfl) (fun h => absurd h eTC) (fun _ => hdw0) (fun _ => rfl))
                                (by simp (disch := decide) only [τ1, setR_other])
                                (by simp (disch := decide) only [τ1, setR_other])
                                (by simp (disch := decide) only [τ1, setR_other])
                                (by simp (disch := decide) only [τ1, setR_other])
                              rw [hEq]
                              exact (Runs.skip τ' p).mono (Nat.zero_le _))
                          refine ((hd.seq hif0).mono ?_).out (by simp [mgFsmOut])
                          have hcc := hcc5 (.reg cwTC) (by decide) (by decide)
                          unfold cb at *; omega)
                        (fun hnz5 => by
                          have hm6 : mode = 6 := by simp [Ex.eval, hτT] at hnz5; omega
                          subst hm6
                          have hEq : τ = τ' := hExt _ (fun r e1 e2 e3 e4 => by
                            rw [hτ r e1 e2 e3 e4]; simp [mgFsmReg, mgFsmNx]) rfl rfl rfl rfl
                          rw [hEq]
                          exact ((Runs.skip τ' p).mono (Nat.zero_le _)).out (by simp [mgFsmOut]))).mono (by
                        have hcc := hcc5 (.sub (.reg cwT) (.const 5)) (by decide) (by decide)
                        unfold cb at *; omega))).mono (by
                    have hcc := hcc5 (.sub (.reg cwT) (.const 4)) (by decide) (by decide)
                    unfold cb at *; omega))).mono (by
                have hcc := hcc5 (.sub (.reg cwT) (.const 3)) (by decide) (by decide)
                unfold cb at *; omega))).mono (by
            have hcc := hcc5 (.sub (.reg cwT) (.const 2)) (by decide) (by decide)
            unfold cb at *; omega))).mono (by
        have hcc := hcc5 (.sub (.reg cwT) (.const 1)) (by decide) (by decide)
        unfold cb at *; omega))).mono (by
    have hcc := hcc5 (.reg cwT) (by decide) (by decide)
    unfold cb at *; omega)

theorem mgAllOps_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat) (hp : p ≤ (encodeQuantumCircuit c).length)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w mgAllOps (MGG c) p (setR (MGG c) cwTB (parseMatchgate c.gates).length) w.length
      (cb B 950000 6) (E (Wmg c) (mgAllOpsNG c 0 (parseMatchgate c.gates))) := by
  intro w
  obtain ⟨hM_le, hB_le, _, _, _, _, _, _, _, _⟩ := mg_bounds c B hB
  have hrew := Runs.rewind (w := w) (MGG c) p
  have hr1 := readN_spec (w := w) B cwX1 (by decide) (MGG c) (MGG_clean c) (MGG_hi c cwX1 (by decide)) []
    (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) c.ancillas
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by omega)
  let p1 := (encodeNat c.ancillas ++ [OutSym.sep]).length
  rw [show ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 = p1 by simp [p1]] at hr1
  have hcl1 := clear_spec (w := w) cwX1 (setR (MGG c) cwX1 c.ancillas) p1
  have hcl1Eq : setR (setR (MGG c) cwX1 c.ancillas) cwX1 0 = MGG c := by
    simp only [setR_setR]; exact setR_of_eq _ _ _ (MGG_hi c cwX1 (by decide))
  rw [hcl1Eq] at hcl1
  have hr2 := readN_spec (w := w) B cwX1 (by decide) (MGG c) (MGG_clean c) (MGG_hi c cwX1 (by decide))
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by have := c.output.isLt; unfold Mmg at this; omega)
  let ph := (encodeHeader c.ancillas c.output.val).length
  rw [show p1 + (encodeNat c.output.val).length + 1 = ph by simp [ph, p1, encodeHeader]; omega] at hr2
  have hcl2 := clear_spec (w := w) cwX1 (setR (MGG c) cwX1 c.output.val) ph
  have hcl2Eq : setR (setR (MGG c) cwX1 c.output.val) cwX1 0 = MGG c := by
    simp only [setR_setR]; exact setR_of_eq _ _ _ (MGG_hi c cwX1 (by decide))
  rw [hcl2Eq] at hcl2
  have hStC : ∀ st, Clean (mgFsmReg c st) := fun st =>
    ((((MGG_clean c).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hSt0 : ∀ st, mgFsmReg c st rFL = 0 ∧ mgFsmReg c st rG1 = 0 ∧ mgFsmReg c st rG2 = 0 ∧ mgFsmReg c st rG3 = 0 := fun st =>
    ⟨by simp (disch := decide) only [mgFsmReg, setR_other]; exact MGG_hi c rFL (by decide),
     by simp (disch := decide) only [mgFsmReg, setR_other]; exact MGG_hi c rG1 (by decide),
     by simp (disch := decide) only [mgFsmReg, setR_other]; exact MGG_hi c rG2 (by decide),
     by simp (disch := decide) only [mgFsmReg, setR_other]; exact MGG_hi c rG3 (by decide)⟩
  have h1le5 : 1 ≤ cb B 1 5 := le_cb B 1 5
  have h620_5 := cb_d (B := B) (c := 620) (d := 2) (d' := 5) (by decide)
  have hlin5 : 6 * B + 6 ≤ cb B 12 5 :=
    Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hScan := scan_spec (w := w) (m := Mmg c) B 900000 5 (by decide)
    mgStepX mgStepC mgStepT mgStepH
    (mgFsmReg c) (mgFsmNx (Mmg c)) (mgFsmOut c) hStC hSt0 (by unfold Mmg; omega)
    (mgFsmInv c) (fun g rem st h => mgFsmInv_step c g rem st h)
    -- X gate
    (fun rem st a p hInv => by
      let τ := setR (setR (mgFsmReg c st) rFL 1) rG3 a.val
      let τ' := setR (setR (mgFsmReg c (mgFsmNx (Mmg c) (.x a) st)) rFL 1) rG3 a.val
      refine mgStep_spec c B p (.x a) rem st _ _ τ τ' hB hInv
        (fun r h1 _ _ h4 => by simp [τ, setR_other _ _ h1, setR_other _ _ h4])
        (fun r h1 _ _ h4 => by simp [τ', setR_other _ _ h1, setR_other _ _ h4])
        ⟨by simp (disch := decide) only [τ, τ', setR_other, setR_same],
         by simp (disch := decide) only [τ, τ', setR_other]; exact (hSt0 _).2.1.trans (hSt0 _).2.1.symm,
         by simp (disch := decide) only [τ, τ', setR_other]; exact (hSt0 _).2.2.1.trans (hSt0 _).2.2.1.symm,
         by simp (disch := decide) only [τ, τ', setR_same]⟩
        (fun hm0 => by
          rcases st with ⟨mode, skip, savedJ, t⟩
          dsimp only at hm0; subst hm0
          rcases hInv with ⟨_, _, _, _, _, hjz, hskz, ht⟩
          have hdw0 : savedJ = 0 := hjz (by simp)
          have hsk0 : skip = 0 := hskz (by simp)
          subst hdw0; subst hsk0
          have hcτ : Clean τ := ((hStC _).setR _ (by decide) _).setR _ (by decide) _
          have hs := setE_to (w := w) B cwDW (by decide) (.reg rG3) (by decide) τ p hcτ
            (by simp (disch := decide) only [Ex.AllLe, τ, setR_same]; have := a.isLt; omega)
            (by simp (disch := decide) only [τ, setR_other, mgFsmReg, setR_same]) a.val
            (by simp [Ex.eval, τ, setR_same]) (by simp [Ex.cc, Ex.dd])
          let τ1 := setR τ cwDW a.val
          have hctx1 : MgCtx c τ1 := mgFsm_ctx c τ1 (fun r e1 e2 e3 e4 e5 e6 e7 e8 => by
            simp [τ1, τ, mgFsmReg, setR_other _ _ e1, setR_other _ _ e4, setR_other _ _ e5,
              setR_other _ _ e6, setR_other _ _ e7, setR_other _ _ e8])
          have hop := mgOpX_spec c B p τ1 hctx1
            (by simp (disch := decide) only [τ1, τ, setR_other, mgFsmReg, setR_same]; dsimp only at ht; simp only [List.length_cons] at ht; omega)
            (by simp [τ1, setR_same]) hB
          have hi : Runs w (.inc cwTB) τ1 p (setR τ1 cwTB (t + 1)) p 1 [] := by
            have h : Runs w (.inc cwTB) τ1 p (setR τ1 cwTB (τ1 cwTB + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwTB τ1 p⟩
            have hTB : τ1 cwTB = t := by simp (disch := decide) only [τ1, τ, setR_other, mgFsmReg, setR_same]
            rwa [hTB] at h
          let τ2 := setR τ1 cwTB (t + 1)
          have hcl := clear_spec (w := w) cwDW τ2 p
          have hEq : setR τ2 cwDW 0 = τ' := by
            funext r
            by_cases e3 : r = rG3; · subst e3; simp (disch := decide) only [τ2, τ1, τ, τ', setR_other, setR_same]
            by_cases ef : r = rFL; · subst ef; simp (disch := decide) only [τ2, τ1, τ, τ', setR_other, setR_same]
            by_cases edw : r = cwDW; · subst edw; simp (disch := decide) only [τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx]
            by_cases etb : r = cwTB; · subst etb; simp (disch := decide) only [τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx]
            simp [τ2, τ1, τ, τ', setR_other _ _ e3, setR_other _ _ ef, setR_other _ _ edw, setR_other _ _ etb, mgFsmReg, mgFsmNx]
          rw [hEq] at hcl
          refine ((hs.seq (hop.seq (hi.seq hcl))).mono ?_).out (by
            have hTB : τ1 cwTB = t := by simp (disch := decide) only [τ1, τ, setR_other, mgFsmReg, setR_same]
            have hDW : τ1 cwDW = a.val := by simp [τ1, setR_same]
            simp only [mgFsmOut, hTB, hDW, List.nil_append, List.append_nil])
          have hcDW : 6 * τ2 cwDW + 2 ≤ cb B 10 5 := by
            have : τ2 cwDW = a.val := by simp (disch := decide) only [τ2, τ1, setR_other, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by have := a.isLt; omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          unfold cb at *; omega)
        (fun hm3 => by
          rcases st with ⟨mode, skip, savedJ, t⟩
          dsimp only at hm3; subst hm3
          rcases hInv with ⟨_, _, _, hjm, _, _, hskz, _⟩
          have hjlt : savedJ < Mmg c := hjm (by simp)
          have hsk0 : skip = 0 := hskz (by simp)
          subst hsk0
          have hcl := clear_spec (w := w) cwDW τ p
          let τ1 := setR τ cwDW 0
          have hi1 : Runs w (.inc cwT) τ1 p (setR τ1 cwT 4) p 1 [] := by
            have h : Runs w (.inc cwT) τ1 p (setR τ1 cwT (τ1 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ1 p⟩
            have hT : τ1 cwT = 3 := by simp (disch := decide) only [τ1, τ, setR_other, mgFsmReg, setR_same]
            simpa [hT] using h
          let τ2 := setR τ1 cwT 4
          have hi2 : Runs w (.inc cwT) τ2 p (setR τ2 cwT 5) p 1 [] := by
            have h : Runs w (.inc cwT) τ2 p (setR τ2 cwT (τ2 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ2 p⟩
            simpa [τ2, setR_same] using h
          let τ3 := setR τ2 cwT 5
          have hi3 : Runs w (.inc cwT) τ3 p (setR τ3 cwT 6) p 1 [] := by
            have h : Runs w (.inc cwT) τ3 p (setR τ3 cwT (τ3 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ3 p⟩
            simpa [τ3, setR_same] using h
          have hEq : setR τ3 cwT 6 = τ' := by
            funext r
            by_cases e3 : r = rG3; · subst e3; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same]
            by_cases ef : r = rFL; · subst ef; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same]
            by_cases eT : r = cwT; · subst eT; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx]
            by_cases eDW : r = cwDW; · subst eDW; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx]
            simp only [τ3, τ2, τ1, τ, τ', setR_other _ _ e3, setR_other _ _ ef, setR_other _ _ eT, setR_other _ _ eDW, mgFsmNx]; exact mgFsmReg_ext c _ _ _ _ _ _ _ _ r (fun h => absurd h eT) (fun _ => rfl) (fun h => absurd h eDW) (fun _ => rfl)
          rw [hEq] at hi3
          refine ((hcl.seq (hi1.seq (hi2.seq hi3))).mono ?_).out (by simp [mgFsmOut])
          have hcDW : 6 * τ cwDW + 2 ≤ cb B 10 5 := by
            have : τ cwDW = savedJ := by simp (disch := decide) only [τ, setR_other, mgFsmReg, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          unfold cb at *; omega))
    -- CNOT gate
    (fun rem st a b hne p hInv => by
      let τ := setR (setR (setR (mgFsmReg c st) rFL 1) rG1 a.val) rG3 b.val
      let τ' := setR (setR (setR (mgFsmReg c (mgFsmNx (Mmg c) (.cnot a b hne) st)) rFL 1) rG1 a.val) rG3 b.val
      refine mgStep_spec c B p (.cnot a b hne) rem st _ _ τ τ' hB hInv
        (fun r h1 h2 _ h4 => by simp [τ, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h4])
        (fun r h1 h2 _ h4 => by simp [τ', setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h4])
        ⟨by simp (disch := decide) only [τ, τ', setR_other, setR_same],
         by simp (disch := decide) only [τ, τ', setR_other, setR_same],
         by simp (disch := decide) only [τ, τ', setR_other]; exact (hSt0 _).2.2.1.trans (hSt0 _).2.2.1.symm,
         by simp (disch := decide) only [τ, τ', setR_same]⟩
        (fun hm0 => by
          rcases st with ⟨mode, skip, savedJ, t⟩
          dsimp only at hm0; subst hm0
          rcases hInv with ⟨_, _, _, _, _, hjz, hskz, _⟩
          have hdw0 : savedJ = 0 := hjz (by simp)
          have hsk0 : skip = 0 := hskz (by simp)
          subst hdw0; subst hsk0
          have hcτ : Clean τ := (((hStC _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
          have hs := setE_to (w := w) B cwDW (by decide) (.reg rG1) (by decide) τ p hcτ
            (by simp (disch := decide) only [Ex.AllLe, τ, setR_other, setR_same]; have := a.isLt; omega)
            (by simp (disch := decide) only [τ, setR_other, mgFsmReg, setR_same]) a.val
            (by simp (disch := decide) only [Ex.eval, τ, setR_other, setR_same]) (by simp [Ex.cc, Ex.dd])
          let τ1 := setR τ cwDW a.val
          have hi1 : Runs w (.inc cwT) τ1 p (setR τ1 cwT 1) p 1 [] := by
            have h : Runs w (.inc cwT) τ1 p (setR τ1 cwT (τ1 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ1 p⟩
            have hT : τ1 cwT = 0 := by simp (disch := decide) only [τ1, τ, setR_other, mgFsmReg, setR_same]
            simpa [hT] using h
          let τ2 := setR τ1 cwT 1
          have hi2 : Runs w (.inc cwT) τ2 p (setR τ2 cwT 2) p 1 [] := by
            have h : Runs w (.inc cwT) τ2 p (setR τ2 cwT (τ2 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ2 p⟩
            simpa [τ2, setR_same] using h
          let τ3 := setR τ2 cwT 2
          have hi3 : Runs w (.inc cwT) τ3 p (setR τ3 cwT 3) p 1 [] := by
            have h : Runs w (.inc cwT) τ3 p (setR τ3 cwT (τ3 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ3 p⟩
            simpa [τ3, setR_same] using h
          have hEq : setR τ3 cwT 3 = τ' := by
            funext r
            by_cases e3 : r = rG3; · subst e3; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same]
            by_cases e1 : r = rG1; · subst e1; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same]
            by_cases ef : r = rFL; · subst ef; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same]
            by_cases eT : r = cwT; · subst eT; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx]
            by_cases eDW : r = cwDW; · subst eDW; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx]
            simp only [τ3, τ2, τ1, τ, τ', setR_other _ _ e3, setR_other _ _ e1, setR_other _ _ ef, setR_other _ _ eT, setR_other _ _ eDW, mgFsmNx]
            exact mgFsmReg_ext c _ _ _ _ _ _ _ _ r (fun h => absurd h eT) (fun _ => rfl) (fun h => absurd h eDW) (fun _ => rfl)
          rw [hEq] at hi3
          refine ((hs.seq (hi1.seq (hi2.seq hi3))).mono ?_).out (by simp [mgFsmOut])
          unfold cb at *; omega)
        (fun hm3 => by
          rcases st with ⟨mode, skip, savedJ, t⟩
          dsimp only at hm3; subst hm3
          rcases hInv with ⟨_, _, _, hjm, _, _, hskz, ht⟩
          have hjlt : savedJ < Mmg c := hjm (by simp)
          have hsk0 : skip = 0 := hskz (by simp)
          subst hsk0
          have hcτ : Clean τ := (((hStC _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
          have hctxτ : MgCtx c τ := mgFsm_ctx c τ (fun r e1 e2 e3 e4 e5 e6 e7 e8 => by
            simp [τ, mgFsmReg, setR_other _ _ e1, setR_other _ _ e2, setR_other _ _ e4,
              setR_other _ _ e5, setR_other _ _ e6, setR_other _ _ e7, setR_other _ _ e8])
          have hτG1 : τ rG1 = a.val := by simp (disch := decide) only [τ, setR_other, setR_same]
          have hτDW : τ cwDW = savedJ := by simp (disch := decide) only [τ, setR_other, mgFsmReg, setR_same]
          have hτT : τ cwT = 3 := by simp (disch := decide) only [τ, setR_other, mgFsmReg, setR_same]
          have hτTB : τ cwTB = t := by simp (disch := decide) only [τ, setR_other, mgFsmReg, setR_same]
          have hτTC : τ cwTC = 0 := by simp (disch := decide) only [τ, setR_other, mgFsmReg, setR_same]
          have hKill : ∀ (hd : mgFsmNx (Mmg c) (.cnot a b hne) (3, 0, savedJ, t) = (6, 0, 0, t)),
              Runs w (.seq (clear cwDW) (.seq (.inc cwT) (.seq (.inc cwT) (.inc cwT)))) τ p τ' p (cb B 100 5) [] := by
            intro hd
            have hcl := clear_spec (w := w) cwDW τ p
            let τ1 := setR τ cwDW 0
            have hi1 : Runs w (.inc cwT) τ1 p (setR τ1 cwT 4) p 1 [] := by
              have h : Runs w (.inc cwT) τ1 p (setR τ1 cwT (τ1 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ1 p⟩
              have hT : τ1 cwT = 3 := by simp (disch := decide) only [τ1, setR_other, hτT]
              simpa [hT] using h
            let τ2 := setR τ1 cwT 4
            have hi2 : Runs w (.inc cwT) τ2 p (setR τ2 cwT 5) p 1 [] := by
              have h : Runs w (.inc cwT) τ2 p (setR τ2 cwT (τ2 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ2 p⟩
              simpa [τ2, setR_same] using h
            let τ3 := setR τ2 cwT 5
            have hi3 : Runs w (.inc cwT) τ3 p (setR τ3 cwT 6) p 1 [] := by
              have h : Runs w (.inc cwT) τ3 p (setR τ3 cwT (τ3 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ3 p⟩
              simpa [τ3, setR_same] using h
            have hEq : setR τ3 cwT 6 = τ' := by
              funext r; dsimp only [τ']; rw [hd]
              by_cases e3 : r = rG3; · subst e3; simp (disch := decide) only [τ3, τ2, τ1, τ, setR_other, setR_same]
              by_cases e1 : r = rG1; · subst e1; simp (disch := decide) only [τ3, τ2, τ1, τ, setR_other, setR_same]
              by_cases ef : r = rFL; · subst ef; simp (disch := decide) only [τ3, τ2, τ1, τ, setR_other, setR_same]
              by_cases eT : r = cwT; · subst eT; simp (disch := decide) only [τ3, τ2, τ1, τ, setR_other, setR_same, mgFsmReg]
              by_cases eDW : r = cwDW; · subst eDW; simp (disch := decide) only [τ3, τ2, τ1, τ, setR_other, setR_same, mgFsmReg]
              simp only [τ3, τ2, τ1, τ, setR_other _ _ e3, setR_other _ _ e1, setR_other _ _ ef, setR_other _ _ eT, setR_other _ _ eDW]
              exact mgFsmReg_ext c _ _ _ _ _ _ _ _ r (fun h => absurd h eT) (fun _ => rfl) (fun h => absurd h eDW) (fun _ => rfl)
            rw [hEq] at hi3
            refine ((hcl.seq (hi1.seq (hi2.seq hi3))).mono ?_).out (by simp)
            have hcDW : 6 * τ cwDW + 2 ≤ cb B 10 5 := by
              rw [hτDW]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
            unfold cb at *; omega
          refine (ifE_spec (w := w) B
            (.add (.sub (.reg rG1) (.add (.reg cwDW) (.const 1))) (.sub (.add (.reg cwDW) (.const 1)) (.reg rG1)))
            _ _ τ τ' p p (cb B 840000 5) (mgFsmOut c (.cnot a b hne) (3, 0, savedJ, t))
            (hcτ rCF (by decide)) hcτ.tz (by decide) (by decide)
            (by simp [Ex.AllLe, Ex.eval, hτG1, hτDW]; have := a.isLt; omega)
            (fun hzEq => by
              have hc : a.val = savedJ + 1 := by simp [Ex.eval, hτG1, hτDW] at hzEq; omega
              refine (ifE_spec (w := w) B (.sub (.reg rM) (.add (.reg cwDW) (.const 1)))
                _ _ τ τ' p p (cb B 100000 5) (mgFsmOut c (.cnot a b hne) (3, 0, savedJ, t))
                (hcτ rCF (by decide)) hcτ.tz (by decide) (by decide)
                (by simp [Ex.AllLe, Ex.eval, hctxτ.rM, hτDW]; omega)
                (fun hzM => by
                  have hnot : ¬(savedJ + 1 < Mmg c) := by simp [Ex.eval, hctxτ.rM, hτDW] at hzM; omega
                  exact ((hKill (by simp [mgFsmNx, hc, hnot])).mono (cb_c (by decide))).out (by simp [mgFsmOut, hc, hnot]))
                (fun hnzM => by
                  have hj1 : savedJ + 1 < Mmg c := by simp [Ex.eval, hctxτ.rM, hτDW] at hnzM; omega
                  have hop := mgOpFSWAP_spec c B p τ hctxτ (by rw [hτTB]; simp at ht; omega) (by rw [hτDW]; exact hj1) hB
                  have hi : Runs w (.inc cwTB) τ p (setR τ cwTB (t + 1)) p 1 [] := by
                    have h : Runs w (.inc cwTB) τ p (setR τ cwTB (τ cwTB + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwTB τ p⟩
                    rwa [hτTB] at h
                  let τ1 := setR τ cwTB (t + 1)
                  have hcl := clear_spec (w := w) cwDW τ1 p
                  let τ2 := setR τ1 cwDW 0
                  have hi1 : Runs w (.inc cwT) τ2 p (setR τ2 cwT 4) p 1 [] := by
                    have h : Runs w (.inc cwT) τ2 p (setR τ2 cwT (τ2 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ2 p⟩
                    have hT : τ2 cwT = 3 := by simp (disch := decide) only [τ2, τ1, setR_other, hτT]
                    simpa [hT] using h
                  let τ3 := setR τ2 cwT 4
                  have hi2 : Runs w (.inc cwT) τ3 p (setR τ3 cwT 5) p 1 [] := by
                    have h : Runs w (.inc cwT) τ3 p (setR τ3 cwT (τ3 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ3 p⟩
                    simpa [τ3, setR_same] using h
                  let τ4 := setR τ3 cwT 5
                  have hc4 : Clean τ4 := (((hcτ.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
                  have hs4 := setE_to (w := w) B cwTC (by decide) (.const 4) (by decide) τ4 p hc4
                    (by simp [Ex.AllLe]; omega)
                    (by simp (disch := decide) only [τ4, τ3, τ2, τ1, setR_other, hτTC]) 4 rfl (by simp [Ex.cc, Ex.dd])
                  have hEq : setR τ4 cwTC 4 = τ' := by
                    funext r
                    by_cases e3 : r = rG3; · subst e3; simp (disch := decide) only [τ4, τ3, τ2, τ1, τ, τ', setR_other, setR_same]
                    by_cases e1 : r = rG1; · subst e1; simp (disch := decide) only [τ4, τ3, τ2, τ1, τ, τ', setR_other, setR_same]
                    by_cases ef : r = rFL; · subst ef; simp (disch := decide) only [τ4, τ3, τ2, τ1, τ, τ', setR_other, setR_same]
                    by_cases eTC : r = cwTC; · subst eTC; simp (disch := decide) only [τ4, τ3, τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx, hc, hj1, ↓reduceIte]
                    by_cases eT : r = cwT; · subst eT; simp (disch := decide) only [τ4, τ3, τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx, hc, hj1, ↓reduceIte]
                    by_cases eDW : r = cwDW; · subst eDW; simp (disch := decide) only [τ4, τ3, τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx, hc, hj1, ↓reduceIte]
                    by_cases eTB : r = cwTB; · subst eTB; simp (disch := decide) only [τ4, τ3, τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx, hc, hj1, ↓reduceIte]
                    simp [τ4, τ3, τ2, τ1, τ, τ', setR_other _ _ e3, setR_other _ _ e1, setR_other _ _ ef,
                      setR_other _ _ eTC, setR_other _ _ eT, setR_other _ _ eDW, setR_other _ _ eTB, mgFsmReg, mgFsmNx, hc, hj1]
                  rw [hEq] at hs4
                  refine ((hop.seq (hi.seq (hcl.seq (hi1.seq (hi2.seq hs4))))).mono ?_).out (by
                    simp only [mgFsmOut, hc, hj1, ↓reduceIte, ↓reduceDIte, hτTB, hτDW, List.append_nil])
                  have hcDW : 6 * τ1 cwDW + 2 ≤ cb B 10 5 := by
                    have : τ1 cwDW = savedJ := by simp (disch := decide) only [τ1, setR_other, hτDW]
                    rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                  unfold cb at *; omega)).mono (by
                have hcc : cb B ((Ex.reg rM).sub ((Ex.reg cwDW).add (.const 1))).cc
                    ((Ex.reg rM).sub ((Ex.reg cwDW).add (.const 1))).dd ≤ cb B 400 5 := by
                  simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                unfold cb at *; omega))
            (fun hnzEq => by
              have hc : a.val ≠ savedJ + 1 := by simp [Ex.eval, hτG1, hτDW] at hnzEq; omega
              refine (ifE_spec (w := w) B (.reg cwDW) _ _ τ τ' p p (cb B 830000 5)
                (mgFsmOut c (.cnot a b hne) (3, 0, savedJ, t))
                (hcτ rCF (by decide)) hcτ.tz (by decide) (by decide)
                (by simp [Ex.AllLe, hτDW]; omega)
                (fun hzJ => by
                  have hj0 : ¬(0 < savedJ ∧ savedJ + 3 < Mmg c) := by simp [Ex.eval, hτDW] at hzJ; omega
                  exact ((hKill (by simp [mgFsmNx, hc, hj0])).mono (cb_c (by decide))).out (by simp [mgFsmOut, hc, hj0]))
                (fun hnzJ => by
                  have hjpos : 0 < savedJ := by simp [Ex.eval, hτDW] at hnzJ; omega
                  refine (ifE_spec (w := w) B (.sub (.reg rM) (.add (.reg cwDW) (.const 3))) _ _ τ τ' p p (cb B 825000 5)
                    (mgFsmOut c (.cnot a b hne) (3, 0, savedJ, t))
                    (hcτ rCF (by decide)) hcτ.tz (by decide) (by decide)
                    (by have : Mmg c + 3 ≤ B := by unfold Mmg; omega
                        simp [Ex.AllLe, Ex.eval, hctxτ.rM, hτDW]; omega)
                    (fun hzM => by
                      have hnot : ¬(0 < savedJ ∧ savedJ + 3 < Mmg c) := by simp [Ex.eval, hctxτ.rM, hτDW] at hzM; omega
                      exact ((hKill (by simp [mgFsmNx, hc, hnot])).mono (cb_c (by decide))).out (by simp [mgFsmOut, hc, hnot]))
                    (fun hnzM => by
                      have hj3 : 0 < savedJ ∧ savedJ + 3 < Mmg c := ⟨hjpos, by simp [Ex.eval, hctxτ.rM, hτDW] at hnzM; omega⟩
                      have hop := mgOpHouse4_spec c B p τ hctxτ (by rw [hτTB]; simp at ht; omega) (by rw [hτDW]; exact hj3) hB
                      have hi : Runs w (.inc cwTB) τ p (setR τ cwTB (t + 1)) p 1 [] := by
                        have h : Runs w (.inc cwTB) τ p (setR τ cwTB (τ cwTB + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwTB τ p⟩
                        rwa [hτTB] at h
                      let τ1 := setR τ cwTB (t + 1)
                      have hcl := clear_spec (w := w) cwDW τ1 p
                      let τ2 := setR τ1 cwDW 0
                      have hi1 : Runs w (.inc cwT) τ2 p (setR τ2 cwT 4) p 1 [] := by
                        have h : Runs w (.inc cwT) τ2 p (setR τ2 cwT (τ2 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ2 p⟩
                        have hT : τ2 cwT = 3 := by simp (disch := decide) only [τ2, τ1, setR_other, hτT]
                        simpa [hT] using h
                      let τ3 := setR τ2 cwT 4
                      have hi2 : Runs w (.inc cwT) τ3 p (setR τ3 cwT 5) p 1 [] := by
                        have h : Runs w (.inc cwT) τ3 p (setR τ3 cwT (τ3 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ3 p⟩
                        simpa [τ3, setR_same] using h
                      let τ4 := setR τ3 cwT 5
                      have hc4 : Clean τ4 := (((hcτ.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
                      have hs4 := setE_to (w := w) B cwTC (by decide) (.const 113) (by decide) τ4 p hc4
                        (by simp [Ex.AllLe]; omega)
                        (by simp (disch := decide) only [τ4, τ3, τ2, τ1, setR_other, hτTC]) 113 rfl (by simp [Ex.cc, Ex.dd])
                      have hEq : setR τ4 cwTC 113 = τ' := by
                        funext r
                        by_cases e3 : r = rG3; · subst e3; simp (disch := decide) only [τ4, τ3, τ2, τ1, τ, τ', setR_other, setR_same]
                        by_cases e1 : r = rG1; · subst e1; simp (disch := decide) only [τ4, τ3, τ2, τ1, τ, τ', setR_other, setR_same]
                        by_cases ef : r = rFL; · subst ef; simp (disch := decide) only [τ4, τ3, τ2, τ1, τ, τ', setR_other, setR_same]
                        by_cases eTC : r = cwTC; · subst eTC; simp (disch := decide) only [τ4, τ3, τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx, hc, hj3, and_self, ↓reduceIte]
                        by_cases eT : r = cwT; · subst eT; simp (disch := decide) only [τ4, τ3, τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx, hc, hj3, and_self, ↓reduceIte]
                        by_cases eDW : r = cwDW; · subst eDW; simp (disch := decide) only [τ4, τ3, τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx, hc, hj3, and_self, ↓reduceIte]
                        by_cases eTB : r = cwTB; · subst eTB; simp (disch := decide) only [τ4, τ3, τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx, hc, hj3, and_self, ↓reduceIte]
                        simp [τ4, τ3, τ2, τ1, τ, τ', setR_other _ _ e3, setR_other _ _ e1, setR_other _ _ ef,
                          setR_other _ _ eTC, setR_other _ _ eT, setR_other _ _ eDW, setR_other _ _ eTB, mgFsmReg, mgFsmNx, hc, hj3]
                      rw [hEq] at hs4
                      refine ((hop.seq (hi.seq (hcl.seq (hi1.seq (hi2.seq hs4))))).mono ?_).out (by
                        simp only [mgFsmOut, hc, hj3, and_self, ↓reduceIte, ↓reduceDIte, hτTB, hτDW, List.append_nil])
                      have hcDW : 6 * τ1 cwDW + 2 ≤ cb B 10 5 := by
                        have : τ1 cwDW = savedJ := by simp (disch := decide) only [τ1, setR_other, hτDW]
                        rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                      unfold cb at *; omega)).mono (by
                    have hcc : cb B ((Ex.reg rM).sub ((Ex.reg cwDW).add (.const 3))).cc
                        ((Ex.reg rM).sub ((Ex.reg cwDW).add (.const 3))).dd ≤ cb B 400 5 := by
                      simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                    unfold cb at *; omega))).mono (by
                have hcc : cb B (Ex.reg cwDW).cc (Ex.reg cwDW).dd ≤ cb B 400 5 := by
                  simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                unfold cb at *; omega))).mono (by
            have hcc : cb B (((Ex.reg rG1).sub ((Ex.reg cwDW).add (.const 1))).add (((Ex.reg cwDW).add (.const 1)).sub (.reg rG1))).cc
                (((Ex.reg rG1).sub ((Ex.reg cwDW).add (.const 1))).add (((Ex.reg cwDW).add (.const 1)).sub (.reg rG1))).dd ≤ cb B 400 5 := by
              simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            unfold cb at *; omega)))
    -- Toffoli gate
    (fun rem st a b d h1 h2 p hInv => by
      let τ := setR (setR (setR (setR (mgFsmReg c st) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val
      let τ' := setR (setR (setR (setR (mgFsmReg c (mgFsmNx (Mmg c) (.toffoli a b d h1 h2) st)) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val
      refine mgStep_spec c B p (.toffoli a b d h1 h2) rem st _ _ τ τ' hB hInv
        (fun r e1 e2 e3 e4 => by simp [τ, setR_other _ _ e1, setR_other _ _ e2, setR_other _ _ e3, setR_other _ _ e4])
        (fun r e1 e2 e3 e4 => by simp [τ', setR_other _ _ e1, setR_other _ _ e2, setR_other _ _ e3, setR_other _ _ e4])
        ⟨by simp (disch := decide) only [τ, τ', setR_other, setR_same],
         by simp (disch := decide) only [τ, τ', setR_other, setR_same],
         by simp (disch := decide) only [τ, τ', setR_other, setR_same],
         by simp (disch := decide) only [τ, τ', setR_same]⟩
        (fun hm0 => by
          rcases st with ⟨mode, skip, savedJ, t⟩
          dsimp only at hm0; subst hm0
          rcases hInv with ⟨_, _, _, _, _, hjz, hskz, _⟩
          have hdw0 : savedJ = 0 := hjz (by simp)
          have hsk0 : skip = 0 := hskz (by simp)
          subst hdw0; subst hsk0
          have hcτ : Clean τ := ((((hStC _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
          have hs := setE_to (w := w) B cwT (by decide) (.const 6) (by decide) τ p hcτ
            (by simp [Ex.AllLe]; omega)
            (by simp (disch := decide) only [τ, setR_other, mgFsmReg, setR_same]) 6 rfl (by simp [Ex.cc, Ex.dd])
          have hEq : setR τ cwT 6 = τ' := by
            funext r
            by_cases e3 : r = rG3; · subst e3; simp (disch := decide) only [τ, τ', setR_other, setR_same]
            by_cases e2 : r = rG2; · subst e2; simp (disch := decide) only [τ, τ', setR_other, setR_same]
            by_cases e1 : r = rG1; · subst e1; simp (disch := decide) only [τ, τ', setR_other, setR_same]
            by_cases ef : r = rFL; · subst ef; simp (disch := decide) only [τ, τ', setR_other, setR_same]
            by_cases eT : r = cwT; · subst eT; simp (disch := decide) only [τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx]
            simp only [τ, τ', setR_other _ _ e3, setR_other _ _ e2, setR_other _ _ e1, setR_other _ _ ef, setR_other _ _ eT, mgFsmNx]
            exact mgFsmReg_ext c _ _ _ _ _ _ _ _ r (fun h => absurd h eT) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          rw [hEq] at hs
          exact (hs.mono (by unfold cb at *; omega)).out (by simp [mgFsmOut]))
        (fun hm3 => by
          rcases st with ⟨mode, skip, savedJ, t⟩
          dsimp only at hm3; subst hm3
          rcases hInv with ⟨_, _, _, hjm, _, _, hskz, _⟩
          have hjlt : savedJ < Mmg c := hjm (by simp)
          have hsk0 : skip = 0 := hskz (by simp)
          subst hsk0
          have hcl := clear_spec (w := w) cwDW τ p
          let τ1 := setR τ cwDW 0
          have hi1 : Runs w (.inc cwT) τ1 p (setR τ1 cwT 4) p 1 [] := by
            have h : Runs w (.inc cwT) τ1 p (setR τ1 cwT (τ1 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ1 p⟩
            have hT : τ1 cwT = 3 := by simp (disch := decide) only [τ1, τ, setR_other, mgFsmReg, setR_same]
            simpa [hT] using h
          let τ2 := setR τ1 cwT 4
          have hi2 : Runs w (.inc cwT) τ2 p (setR τ2 cwT 5) p 1 [] := by
            have h : Runs w (.inc cwT) τ2 p (setR τ2 cwT (τ2 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ2 p⟩
            simpa [τ2, setR_same] using h
          let τ3 := setR τ2 cwT 5
          have hi3 : Runs w (.inc cwT) τ3 p (setR τ3 cwT 6) p 1 [] := by
            have h : Runs w (.inc cwT) τ3 p (setR τ3 cwT (τ3 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ3 p⟩
            simpa [τ3, setR_same] using h
          have hEq : setR τ3 cwT 6 = τ' := by
            funext r
            by_cases e3 : r = rG3; · subst e3; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same]
            by_cases e2 : r = rG2; · subst e2; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same]
            by_cases e1 : r = rG1; · subst e1; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same]
            by_cases ef : r = rFL; · subst ef; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same]
            by_cases eT : r = cwT; · subst eT; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx]
            by_cases eDW : r = cwDW; · subst eDW; simp (disch := decide) only [τ3, τ2, τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx]
            simp only [τ3, τ2, τ1, τ, τ', setR_other _ _ e3, setR_other _ _ e2, setR_other _ _ e1, setR_other _ _ ef, setR_other _ _ eT, setR_other _ _ eDW, mgFsmNx]
            exact mgFsmReg_ext c _ _ _ _ _ _ _ _ r (fun h => absurd h eT) (fun _ => rfl) (fun h => absurd h eDW) (fun _ => rfl)
          rw [hEq] at hi3
          refine ((hcl.seq (hi1.seq (hi2.seq hi3))).mono ?_).out (by simp [mgFsmOut])
          have hcDW : 6 * τ cwDW + 2 ≤ cb B 10 5 := by
            have : τ cwDW = savedJ := by simp (disch := decide) only [τ, setR_other, mgFsmReg, setR_same]
            rw [this]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          unfold cb at *; omega))
    -- Hadamard gate
    (fun rem st a p hInv => by
      let τ := setR (setR (mgFsmReg c st) rFL 1) rG3 a.val
      let τ' := setR (setR (mgFsmReg c (mgFsmNx (Mmg c) (.h a) st)) rFL 1) rG3 a.val
      refine mgStep_spec c B p (.h a) rem st _ _ τ τ' hB hInv
        (fun r h1 _ _ h4 => by simp [τ, setR_other _ _ h1, setR_other _ _ h4])
        (fun r h1 _ _ h4 => by simp [τ', setR_other _ _ h1, setR_other _ _ h4])
        ⟨by simp (disch := decide) only [τ, τ', setR_other, setR_same],
         by simp (disch := decide) only [τ, τ', setR_other]; exact (hSt0 _).2.1.trans (hSt0 _).2.1.symm,
         by simp (disch := decide) only [τ, τ', setR_other]; exact (hSt0 _).2.2.1.trans (hSt0 _).2.2.1.symm,
         by simp (disch := decide) only [τ, τ', setR_same]⟩
        (fun hm0 => by
          rcases st with ⟨mode, skip, savedJ, t⟩
          dsimp only at hm0; subst hm0
          rcases hInv with ⟨_, _, _, _, _, hjz, hskz, _⟩
          have hdw0 : savedJ = 0 := hjz (by simp)
          have hsk0 : skip = 0 := hskz (by simp)
          subst hdw0; subst hsk0
          have hcτ : Clean τ := ((hStC _).setR _ (by decide) _).setR _ (by decide) _
          have hs := setE_to (w := w) B cwDW (by decide) (.reg rG3) (by decide) τ p hcτ
            (by simp (disch := decide) only [Ex.AllLe, τ, setR_same]; have := a.isLt; omega)
            (by simp (disch := decide) only [τ, setR_other, mgFsmReg, setR_same]) a.val
            (by simp [Ex.eval, τ, setR_same]) (by simp [Ex.cc, Ex.dd])
          let τ1 := setR τ cwDW a.val
          have hi : Runs w (.inc cwT) τ1 p (setR τ1 cwT 1) p 1 [] := by
            have h : Runs w (.inc cwT) τ1 p (setR τ1 cwT (τ1 cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ1 p⟩
            have hT : τ1 cwT = 0 := by simp (disch := decide) only [τ1, τ, setR_other, mgFsmReg, setR_same]
            simpa [hT] using h
          have hEq : setR τ1 cwT 1 = τ' := by
            funext r
            by_cases e3 : r = rG3; · subst e3; simp (disch := decide) only [τ1, τ, τ', setR_other, setR_same]
            by_cases ef : r = rFL; · subst ef; simp (disch := decide) only [τ1, τ, τ', setR_other, setR_same]
            by_cases eT : r = cwT; · subst eT; simp (disch := decide) only [τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx]
            by_cases eDW : r = cwDW; · subst eDW; simp (disch := decide) only [τ1, τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx]
            simp only [τ1, τ, τ', setR_other _ _ e3, setR_other _ _ ef, setR_other _ _ eT, setR_other _ _ eDW, mgFsmNx]; exact mgFsmReg_ext c _ _ _ _ _ _ _ _ r (fun h => absurd h eT) (fun _ => rfl) (fun h => absurd h eDW) (fun _ => rfl)
          rw [hEq] at hi
          refine ((hs.seq hi).mono ?_).out (by simp [mgFsmOut])
          unfold cb at *; omega)
        (fun hm3 => by
          rcases st with ⟨mode, skip, savedJ, t⟩
          dsimp only at hm3; subst hm3
          rcases hInv with ⟨_, _, _, _, _, _, hskz, _⟩
          have hsk0 : skip = 0 := hskz (by simp)
          subst hsk0
          have hi : Runs w (.inc cwT) τ p (setR τ cwT 4) p 1 [] := by
            have h : Runs w (.inc cwT) τ p (setR τ cwT (τ cwT + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwT τ p⟩
            have hT : τ cwT = 3 := by simp (disch := decide) only [τ, setR_other, mgFsmReg, setR_same]
            simpa [hT] using h
          have hEq : setR τ cwT 4 = τ' := by
            funext r
            by_cases e3 : r = rG3; · subst e3; simp (disch := decide) only [τ, τ', setR_other, setR_same]
            by_cases ef : r = rFL; · subst ef; simp (disch := decide) only [τ, τ', setR_other, setR_same]
            by_cases eT : r = cwT; · subst eT; simp (disch := decide) only [τ, τ', setR_other, setR_same, mgFsmReg, mgFsmNx]
            simp only [τ, τ', setR_other _ _ e3, setR_other _ _ ef, setR_other _ _ eT, mgFsmNx]; exact mgFsmReg_ext c _ _ _ _ _ _ _ _ r (fun h => absurd h eT) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          rw [hEq] at hi
          exact (hi.mono (by unfold cb at *; omega)).out (by simp [mgFsmOut])))
    c.gates (0, 0, 0, 0) (encodeHeader c.ancillas c.output.val)
    (by simp [w, encodeQuantumCircuit]; rfl) (by dsimp only [Mmg]; omega)
    (by unfold mgFsmInv Lmg; dsimp only [Mmg]; exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, fun _ => rfl, by simp⟩)
  have hInitSt : mgFsmReg c (0, 0, 0, 0) = MGG c := by
    funext r
    by_cases e1 : r = cwTB; · subst e1; simp [mgFsmReg, MGG_hi c cwTB (by decide)]
    by_cases e2 : r = cwDW; · subst e2; simp (disch := decide) only [mgFsmReg, setR_other, setR_same]; exact (MGG_hi c cwDW (by decide)).symm
    by_cases e3 : r = cwTC; · subst e3; simp (disch := decide) only [mgFsmReg, setR_other, setR_same]; exact (MGG_hi c cwTC (by decide)).symm
    by_cases e4 : r = cwT; · subst e4; simp (disch := decide) only [mgFsmReg, setR_other, setR_same]; exact (MGG_hi c cwT (by decide)).symm
    simp [mgFsmReg, setR_other _ _ e1, setR_other _ _ e2, setR_other _ _ e3, setR_other _ _ e4]
  rw [hInitSt] at hScan
  let stEnd := scanFold (mgFsmNx (Mmg c)) c.gates (0, 0, 0, 0)
  have hEndInv : mgFsmInv c [] stEnd := by
    have : ∀ (gs : List (QGate (Mmg c))) (st : MgFsmState),
        mgFsmInv c gs st → mgFsmInv c [] (scanFold (mgFsmNx (Mmg c)) gs st) := by
      intro gs; induction gs with
      | nil => intro st h; exact h
      | cons g r ih => intro st h; exact ih _ (mgFsmInv_step c g r st h)
    exact this c.gates (0, 0, 0, 0)
      (by unfold mgFsmInv Lmg; dsimp only [Mmg]; exact ⟨by omega, by omega, Or.inr rfl, by simp, by omega, fun _ => rfl, fun _ => rfl, by simp⟩)
  obtain ⟨hOutEq, hTEq⟩ := mgFsm_eq_parse c c.gates.length c.gates 0 (Nat.le_refl _)
  simp only [Nat.zero_add] at hTEq
  have hclT := clear_spec (w := w) cwT (mgFsmReg c stEnd) w.length
  let σ1 := setR (mgFsmReg c stEnd) cwT 0
  have hclTC := clear_spec (w := w) cwTC σ1 w.length
  let σ2 := setR σ1 cwTC 0
  have hclDW := clear_spec (w := w) cwDW σ2 w.length
  have hFin : setR σ2 cwDW 0 = setR (MGG c) cwTB (parseMatchgate c.gates).length := by
    funext r
    by_cases e1 : r = cwDW; · subst e1; simp (disch := decide) only [setR_same, setR_other]; exact (MGG_hi c cwDW (by decide)).symm
    by_cases e2 : r = cwTC; · subst e2; simp (disch := decide) only [σ2, setR_other, setR_same]; exact (MGG_hi c cwTC (by decide)).symm
    by_cases e3 : r = cwT; · subst e3; simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; exact (MGG_hi c cwT (by decide)).symm
    by_cases e4 : r = cwTB
    · subst e4
      simp (disch := decide) only [σ2, σ1, mgFsmReg, setR_other, setR_same]
      exact hTEq
    simp [σ2, σ1, mgFsmReg, setR_other _ _ e1, setR_other _ _ e2, setR_other _ _ e3, setR_other _ _ e4]
  rw [hFin] at hclDW
  refine ((hrew.seq (hr1.seq (hcl1.seq (hr2.seq (hcl2.seq (hScan.seq (hclT.seq (hclTC.seq hclDW)))))))).mono ?_).out (by
    simp only [hOutEq, parseMatchgate, List.nil_append, List.append_nil]; rfl)
  have h200 := cb_d (B := B) (c := 200) (d := 2) (d' := 6) (by decide)
  have h1le6 : 1 ≤ cb B 1 6 := le_cb B 1 6
  have hcl_le : ∀ v ≤ B, 6 * v + 2 ≤ cb B 10 6 := fun v hv =>
    Nat.le_trans (cb_lin (B := B) 6 2 hv) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hc1 := hcl_le (setR (MGG c) cwX1 c.ancillas cwX1) (by simp [setR_same]; omega)
  have hc2 := hcl_le (setR (MGG c) cwX1 c.output.val cwX1) (by simp [setR_same]; have := c.output.isLt; unfold Mmg at this; omega)
  have hcT := hcl_le (mgFsmReg c stEnd cwT) (by simp (disch := decide) only [mgFsmReg, setR_other, setR_same]; have := hEndInv.1; omega)
  have hcTC := hcl_le (σ1 cwTC) (by simp (disch := decide) only [σ1, mgFsmReg, setR_other, setR_same]; have := hEndInv.2.1; omega)
  have hcDW := hcl_le (σ2 cwDW) (by simp (disch := decide) only [σ2, σ1, mgFsmReg, setR_other, setR_same]; rcases hEndInv.2.2.1 with h | h <;> omega)
  have hpB : p ≤ B := by omega
  have hB6 : B + 1 ≤ (B + 1) ^ 6 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 6); simpa using this
  have hcb6 : cb B (900000 + 900) (5 + 1) = cb B 900900 6 := rfl
  change p + 2 + (cb B 200 2 + (6 * _ + 2 + (cb B 200 2 + (6 * _ + 2 + (cb B (900000 + 900) (5 + 1) + (6 * _ + 2 + (6 * _ + 2 + (6 * _ + 2)))))))) ≤ cb B 950000 6
  rw [hcb6]; unfold cb at *; omega

/-- **The full P-uniform register-machine emitter for `compileMatchgate`.** -/
def mgEmitter : Stmt NR :=
  .seq .rewind (.seq mgSetup (.seq mgHeader (.seq mgInitStage (.seq mgAllOps mgFinalStage))))

/-- **FULL EMITTER SPECIFICATION.** `mgEmitter` computes `encodeClassicalCircuit (compileMatchgate c)`
    from `encodeQuantumCircuit c` in `O(B^6)` register-machine steps. -/
theorem mgEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w mgEmitter (init0 n) w.length (MGG c) w.length (cb B 1100000 6)
      (encodeClassicalCircuit (compileMatchgate c)) := by
  intro w
  have s0 := Runs.rewind (w := w) (init0 n) w.length
  have s1 := mgSetup_spec c B hB
  have s2 := mgHeader_spec c B w.length hB
  have s3 := mgInitStage_spec c B w.length hB
  have s4 := mgAllOps_spec c B w.length (Nat.le_refl _) hB
  have s5 := mgFinalStage_spec c (parseMatchgate c.gates).length B w.length
    (parseMatchgate_length_le c.gates) hB
  refine ((s0.seq (s1.seq (s2.seq (s3.seq (s4.seq s5))))).mono ?_).out ?_
  · have a0 : 1 ≤ cb B 1 6 := le_cb B 1 6
    have hwB : w.length ≤ B := by dsimp only [w]; omega
    have hB6 : B + 1 ≤ (B + 1) ^ 6 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 6); simpa using this
    have a1 := cb_d (B := B) (c := 12000) (d := 3) (d' := 6) (by decide)
    have a2 := cb_d (B := B) (c := 4000) (d := 2) (d' := 6) (by decide)
    have a3 := cb_d (B := B) (c := 50000) (d := 5) (d' := 6) (by decide)
    have a5 := cb_d (B := B) (c := 8000) (d := 2) (d' := 6) (by decide)
    unfold cb at *; omega
  · show [] ++ ([] ++ (encodeHeader (Amg c) (OUTmg c) ++ (E (Wmg c) (mgInitStageNG c) ++
        (E (Wmg c) (mgAllOpsNG c 0 (parseMatchgate c.gates)) ++
         E (Wmg c) (mgFinalNG c (parseMatchgate c.gates).length))))) =
        encodeHeader (Amg c) (OUTmg c) ++ E (Wmg c) (compileMatchgateNG c)
    simp only [compileMatchgateNG, E_append, List.nil_append, List.append_assoc]; rfl

end MatchgateEmitter

/-! ## 4. Top-Level P-Uniformity & `UniformP` Inclusion -/

private theorem PolyBounded.pow6 {f : Nat → Nat} (hf : PolyBounded f) :
    PolyBounded (fun n => f n ^ 6) := by
  have h2 := PolyBounded.mul hf hf
  have h4 := CliffordUniform.PolyBounded.pow4 hf
  have h6 := PolyBounded.mul h4 h2
  exact PolyBounded.mono (fun n => by
    show f n ^ 6 ≤ f n ^ 4 * (f n * f n)
    have : f n ^ 6 = f n ^ 4 * f n ^ 2 := by rw [← Nat.pow_add]
    rw [this, Nat.pow_two]; exact Nat.le_refl _) h6

/-- **PROVED.** `compileMatchgate` preserves P-uniformity on every polynomial-size
    quantum circuit family. -/
theorem compileMatchgate_pUniform (f : QuantumFamily) (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformClassical (fun n => compileMatchgate (f n)) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hA : PolyBounded (fun n => Amg (f n)) :=
    (compileMatchgate_size_poly f hAnc hGates).1
  let Bf : Nat → Nat := fun n => 100 * (n + (f n).ancillas + Amg (f n) + (f n).gates.length + Lb n + 100)
  have hBf1 : PolyBounded (fun n => Bf n + 1) :=
    PolyBounded.add
      (PolyBounded.scale 100 (PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.add
        (PolyBounded.add hn hAnc) hA) hGates) hLb) (PolyBounded.const 100)))
      (PolyBounded.const 1)
  have hcost : PolyBounded (fun n => RM.cb (Bf n) 1100000 6) :=
    PolyBounded.mono (fun n => Nat.le_refl _) (PolyBounded.scale 1100000 (PolyBounded.pow6 hBf1))
  unfold PUniformClassical
  refine RM.polyTime_compose hU mgEmitter
    (fun n => encodeClassicalCircuit (compileMatchgate (f n))) _ hcost ?_
  intro n
  obtain ⟨cost, hle, hexec⟩ :=
    mgEmitter_spec (f n) (Bf n) (by have := hlen n; dsimp only [Bf]; omega)
  exact ⟨MGG (f n), _, cost, hle, hexec⟩

/-- **PROVED (unconditional).** Every language decided by a P-uniform polynomial-size
    matchgate / free-fermion quantum circuit family belongs to `UniformP`. -/
theorem matchgate_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hMG : IsMatchgateFamily f) :
    UniformP L := by
  have hSize := compileMatchgate_size_poly f hAnc hGates
  refine ⟨fun n => compileMatchgate (f n),
    compileMatchgate_pUniform f hU hAnc hGates,
    hSize.1, hSize.2, ?_⟩
  intro x
  have hcorr := compileMatchgate_correct (f x.length) (Bits.ofList x)
  obtain ⟨ops, hgates, hinv⟩ := hMG x.length
  have hparse : parseMatchgate (f x.length).gates = ops := by
    rw [hgates, parseMatchgate_opsGates]
  constructor
  · intro hL
    rw [hcorr, hparse]
    exact MatchgateCore.matchgateSimAccept_of_accepts (f x.length) ops hgates hinv (Bits.ofList x) ((hDec x).1 hL)
  · intro ha
    apply Classical.byContradiction
    intro hn
    have hf := MatchgateCore.matchgateSimAccept_false_of_rejects (f x.length) ops hgates hinv (Bits.ofList x) ((hDec x).2 hn)
    rw [hcorr, hparse, hf] at ha; cases ha

/-- **PROVED (composed with `normalizeConeTableau`).** Every language decided by a P-uniform
    polynomial-size quantum circuit family whose `normalizeConeTableau` normal form is a
    matchgate circuit family belongs to `UniformP`. -/
theorem normalizeConeTableau_matchgate_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hMG : IsMatchgateFamily (fun n => normalizeConeTableau (f n))) :
    UniformP L := by
  refine matchgate_in_uniformP
    (TableauToffoliUniform.normalizeConeTableau_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => TableauToffoliCore.normalizeConeTableau_gates_le (f n)) hGates)
    (TableauToffoliCore.normalizeConeTableau_decides hDec)
    hMG

/-! ## 5. Strict Separation Witness Escaping Both `StabRank` and `Cutwidth` -/

/-- Canonical `mgHouse4` operation on wires `1, 2, 3, 4` (with clean ancilla `0`). -/
def mgWitnessH4 (n : Nat) : MatchgateOp (n + 6) :=
  .mgHouse4 ⟨1, by omega⟩ ⟨by show 0 < 1; omega, by show 1 + 3 < n + 6; omega⟩

/-- Sweep of `mgX` gates touching all `n` input wires `6 .. n + 5`. -/
def mgTouchInputs (n : Nat) : List (MatchgateOp (n + 6)) :=
  (List.finRange n).map (fun i => .mgX ⟨i.val + 6, by omega⟩)

/-- Canonical matchgate operation sequence for the dual separation witness:
    1. `mgX 5` sets the untouched output ancilla `5` to `|1⟩`.
    2. `mgTouchInputs n` opens all `n` input wires `6 .. n + 5`.
    3. `mgZ 1` places a Hadamard before the non-Clifford block.
    4. `n + 2` copies of `mgWitnessH4 n` force exponential `stabRankDecomp` branching
       (`≥ 2 ^ (n + 2)`), linear Hadamards, linear Toffolis, and linear post-H Toffolis.
    5. A second `mgTouchInputs n` keeps all `n` input wires live across the middle cut,
       forcing `n ≤ cutwidth`. -/
def mgWitnessOps (n : Nat) : List (MatchgateOp (n + 6)) :=
  [.mgX ⟨5, by omega⟩] ++ mgTouchInputs n ++
  [.mgZ ⟨1, by omega⟩] ++
  List.replicate (n + 2) (mgWitnessH4 n) ++
  mgTouchInputs n

/-- Matchgate witness family escaping both `StabRank` and `Cutwidth`. -/
def matchgateWitnessFamily : QuantumFamily := fun n =>
  { ancillas := 6
    gates := opsGates (mgWitnessOps n)
    output := ⟨5, by omega⟩ }

/-- Language decided by `matchgateWitnessFamily` (all-accept). -/
def matchgateWitnessLang : Language := fun _ => True

private theorem opsGates_append {m : Nat} (l1 l2 : List (MatchgateOp m)) :
    opsGates (l1 ++ l2) = opsGates l1 ++ opsGates l2 := by
  induction l1 with
  | nil => rfl
  | cons op rest ih => simp [opsGates, ih, List.append_assoc]

private theorem opsPreservesFirst_append {m : Nat} (l1 l2 : List (MatchgateOp m)) :
    opsPreservesFirst (l1 ++ l2) = (opsPreservesFirst l1 && opsPreservesFirst l2) := by
  induction l1 with
  | nil => simp [opsPreservesFirst]
  | cons op rest ih => simp [opsPreservesFirst, ih, Bool.and_assoc]

private theorem opsPreservesFirst_touchInputs (n : Nat) :
    opsPreservesFirst (mgTouchInputs n) = true := by
  suffices ∀ (l : List (Fin n)),
      opsPreservesFirst (l.map (fun i => MatchgateOp.mgX (⟨i.val + 6, by omega⟩ : Fin (n + 6)))) = true from
    this (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [opsPreservesFirst, opPreservesFirst, ih]

private theorem opsPreservesFirst_replicate_house4 (n k : Nat) :
    opsPreservesFirst (List.replicate k (mgWitnessH4 n)) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    simp only [opsPreservesFirst, mgWitnessH4, opPreservesFirst, Bool.true_and]
    exact ih

/-- `matchgateWitnessFamily` is a canonical matchgate family. -/
theorem matchgateWitnessFamily_isMatchgate : IsMatchgateFamily matchgateWitnessFamily := by
  intro n
  refine ⟨mgWitnessOps n, rfl, fun _ => ⟨by show 0 < 6; decide, ?_⟩⟩
  change opsPreservesFirst (mgWitnessOps n) = true
  simp only [mgWitnessOps, opsPreservesFirst_append, opsPreservesFirst, opPreservesFirst,
    opsPreservesFirst_touchInputs, opsPreservesFirst_replicate_house4, Bool.and_true]
  rfl

private theorem opsGates_touchInputs (n : Nat) :
    opsGates (mgTouchInputs n) =
      (List.finRange n).map (fun i => QGate.x (⟨i.val + 6, by omega⟩ : Fin (n + 6))) := by
  suffices ∀ (l : List (Fin n)),
      opsGates (l.map (fun i => MatchgateOp.mgX (⟨i.val + 6, by omega⟩ : Fin (n + 6)))) =
        l.map (fun i => QGate.x (⟨i.val + 6, by omega⟩ : Fin (n + 6))) from
    this (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [opsGates, opGates, ih]

private theorem opsGates_replicate_house4_len (n k : Nat) :
    (opsGates (List.replicate k (mgWitnessH4 n))).length = 115 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, opsGates, List.length_append, ih]
    simp only [mgWitnessH4, opGates, house4Gates, List.length_map]
    have hlen : house4Gates5.length = 115 := by decide
    rw [hlen]; omega

private theorem hCount_append {m : Nat} (l1 l2 : List (QGate m)) :
    hCount (l1 ++ l2) = hCount l1 + hCount l2 := by
  induction l1 with
  | nil => simp [hCount]
  | cons g rest ih =>
    cases g <;> simp only [List.cons_append, hCount, ih] <;> omega

private theorem toffoliCount_append {m : Nat} (l1 l2 : List (QGate m)) :
    toffoliCount (l1 ++ l2) = toffoliCount l1 + toffoliCount l2 := by
  induction l1 with
  | nil => simp [toffoliCount]
  | cons g rest ih =>
    cases g <;> simp only [List.cons_append, toffoliCount, ih] <;> omega

private theorem hCountOn_append {m : Nat} (w : Fin m) (l1 l2 : List (QGate m)) :
    hCountOn w (l1 ++ l2) = hCountOn w l1 + hCountOn w l2 := by
  induction l1 with
  | nil => simp [hCountOn]
  | cons g rest ih =>
    cases g <;> simp only [List.cons_append, hCountOn, ih] <;> omega

private theorem hCount_liftGate5 {m : Nat} (f : Fin 5 → Fin m)
    (hf : ∀ i j : Fin 5, i ≠ j → f i ≠ f j) (gs : List (QGate 5)) :
    hCount (gs.map (liftGate5 f hf)) = hCount gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    cases g <;> simp [liftGate5, hCount, ih]

private theorem toffoliCount_liftGate5 {m : Nat} (f : Fin 5 → Fin m)
    (hf : ∀ i j : Fin 5, i ≠ j → f i ≠ f j) (gs : List (QGate 5)) :
    toffoliCount (gs.map (liftGate5 f hf)) = toffoliCount gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    cases g <;> simp [liftGate5, toffoliCount, ih]

private theorem hCount_touchInputs (n : Nat) :
    hCount (opsGates (mgTouchInputs n)) = 0 := by
  rw [opsGates_touchInputs]
  suffices ∀ (l : List (Fin n)),
      hCount (l.map (fun i => QGate.x (⟨i.val + 6, by omega⟩ : Fin (n + 6)))) = 0 from
    this (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [hCount, ih]

private theorem toffoliCount_touchInputs (n : Nat) :
    toffoliCount (opsGates (mgTouchInputs n)) = 0 := by
  rw [opsGates_touchInputs]
  suffices ∀ (l : List (Fin n)),
      toffoliCount (l.map (fun i => QGate.x (⟨i.val + 6, by omega⟩ : Fin (n + 6)))) = 0 from
    this (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [toffoliCount, ih]

private theorem hCount_replicate_house4 (n k : Nat) :
    hCount (opsGates (List.replicate k (mgWitnessH4 n))) = hCount house4Gates5 * k := by
  induction k with
  | zero => simp [opsGates, hCount]
  | succ k ih =>
    rw [List.replicate_succ, opsGates, hCount_append, ih]
    simp only [mgWitnessH4, opGates, house4Gates, hCount_liftGate5]
    rw [Nat.mul_succ, Nat.add_comm]

private theorem toffoliCount_replicate_house4 (n k : Nat) :
    toffoliCount (opsGates (List.replicate k (mgWitnessH4 n))) = toffoliCount house4Gates5 * k := by
  induction k with
  | zero => simp [opsGates, toffoliCount]
  | succ k ih =>
    rw [List.replicate_succ, opsGates, toffoliCount_append, ih]
    simp only [mgWitnessH4, opGates, house4Gates, toffoliCount_liftGate5]
    rw [Nat.mul_succ, Nat.add_comm]

private theorem splitAtFirstH_append_of_hCount_zero {m : Nat} (pre post : List (QGate m))
    (h0 : hCount pre = 0) :
    (splitAtFirstH (pre ++ post)).2 = (splitAtFirstH post).2 := by
  induction pre with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | h _ => simp [hCount] at h0
    | x _ | cnot _ _ _ | toffoli _ _ _ _ _ =>
      simp only [List.cons_append, splitAtFirstH]
      exact ih (by simpa [hCount] using h0)

/-- Exact gate, Hadamard, Toffoli, and post-Hadamard Toffoli counts of `matchgateWitnessFamily`. -/
theorem matchgateWitnessFamily_counts (n : Nat) :
    (matchgateWitnessFamily n).gates.length = 115 * (n + 2) + 2 * n + 4 ∧
    hCount (matchgateWitnessFamily n).gates ≥ 14 * (n + 2) ∧
    toffoliCount (matchgateWitnessFamily n).gates ≥ 14 * (n + 2) ∧
    postHToffoliCount (matchgateWitnessFamily n) ≥ 14 * (n + 2) := by
  have hH5 : hCount house4Gates5 = 14 := by decide
  have hT5 : toffoliCount house4Gates5 ≥ 14 := by decide
  have hgates : opsGates (mgWitnessOps n) =
      ((QGate.x ⟨5, by omega⟩ :: opsGates (mgTouchInputs n)) ++
       ([QGate.h ⟨1, by omega⟩, QGate.x ⟨1, by omega⟩, QGate.h ⟨1, by omega⟩] ++
        (opsGates (List.replicate (n + 2) (mgWitnessH4 n)) ++
         opsGates (mgTouchInputs n)))) := by
    simp [mgWitnessOps, opsGates_append, opsGates, opGates, List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (opsGates (mgWitnessOps n)).length = _
    rw [hgates]
    simp only [List.length_append, List.length_cons, List.length_nil, opsGates_touchInputs,
      List.length_map, List.length_finRange, opsGates_replicate_house4_len]
    omega
  · change hCount (opsGates (mgWitnessOps n)) ≥ _
    rw [hgates]
    simp only [hCount_append, hCount, hCount_touchInputs, hCount_replicate_house4, hH5]
    omega
  · change toffoliCount (opsGates (mgWitnessOps n)) ≥ _
    rw [hgates]
    simp only [toffoliCount_append, toffoliCount, toffoliCount_touchInputs,
      toffoliCount_replicate_house4]
    have := Nat.mul_le_mul_right (n + 2) hT5
    omega
  · change toffoliCount (splitAtFirstH (opsGates (mgWitnessOps n))).2 ≥ _
    rw [hgates, splitAtFirstH_append_of_hCount_zero _ _ (by simp [hCount, hCount_touchInputs])]
    simp only [List.cons_append, splitAtFirstH, toffoliCount,
      toffoliCount_append, toffoliCount_replicate_house4, toffoliCount_touchInputs]
    have := Nat.mul_le_mul_right (n + 2) hT5
    omega

theorem matchgateWitnessFamily_poly :
    PolyBounded (fun n => (matchgateWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (matchgateWitnessFamily n).gates.length) := by
  refine ⟨PolyBounded.const 6, ⟨300, 1, fun n => ?_⟩⟩
  show (matchgateWitnessFamily n).gates.length ≤ 300 * (n + 1) ^ 1
  rw [(matchgateWitnessFamily_counts n).1, Nat.pow_one]
  omega

/-- Linear cutwidth lower bound: all `n` input wires `6 .. n + 5` are simultaneously active
    at cut `t = n + 1`. -/
theorem matchgateWitnessFamily_cutwidth_ge (n : Nat) :
    n ≤ cutwidth (matchgateWitnessFamily n) := by
  let c : QuantumCircuit n := matchgateWitnessFamily n
  have hgates : opsGates (mgWitnessOps n) =
      (QGate.x ⟨5, by omega⟩ :: opsGates (mgTouchInputs n)) ++
      ([QGate.h ⟨1, by omega⟩, QGate.x ⟨1, by omega⟩, QGate.h ⟨1, by omega⟩] ++
       opsGates (List.replicate (n + 2) (mgWitnessH4 n)) ++
       opsGates (mgTouchInputs n)) := by
    simp [mgWitnessOps, opsGates_append, opsGates, opGates, List.append_assoc]
  have hpreLen : (QGate.x ⟨5, by omega⟩ :: opsGates (mgTouchInputs n)).length = n + 1 := by
    simp [opsGates_touchInputs]
  have ht_le : n + 1 ≤ c.gates.length := by
    rw [(matchgateWitnessFamily_counts n).1]; omega
  have htake : (opsGates (mgWitnessOps n)).take (n + 1) = QGate.x ⟨5, by omega⟩ :: opsGates (mgTouchInputs n) := by
    rw [hgates, ← hpreLen, List.take_left]
  have hdrop : (opsGates (mgWitnessOps n)).drop (n + 1) =
      [QGate.h ⟨1, by omega⟩, QGate.x ⟨1, by omega⟩, QGate.h ⟨1, by omega⟩] ++
       opsGates (List.replicate (n + 2) (mgWitnessH4 n)) ++
       opsGates (mgTouchInputs n) := by
    rw [hgates, ← hpreLen, List.drop_left]
  let fS : Fin n → Fin (n + 6) := fun i => ⟨i.val + 6, by omega⟩
  have hfS_inj : ∀ a b : Fin n, fS a = fS b → a = b := by
    intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp [fS] at this; omega)
  let S : List (Fin (n + 6)) := (List.finRange n).map fS
  have hS_nodup : S.Nodup := by
    suffices ∀ (l : List (Fin n)), l.Nodup → (l.map fS).Nodup from this _ (List.nodup_finRange n)
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hl.2⟩
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hmem
      exact hl.1 (hfS_inj y x hxy ▸ hy)
  have hS_len : S.length = n := by simp [S]
  have htouch : ∀ i : Fin n,
      gatesTouch (fS i) (opsGates (mgTouchInputs n)) = true := by
    intro i
    rw [opsGates_touchInputs]
    unfold gatesTouch
    refine List.any_eq_true.mpr ⟨.x (fS i), ?_, by simp [CutwidthCore.gateTouches]⟩
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hsub : ∀ w ∈ S, w ∈ activeFrontier c (n + 1) := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    have hmem : activePred c (n + 1) (fS i) = true := by
      change (gatesTouch (fS i) ((opsGates (mgWitnessOps n)).take (n + 1)) &&
        (gatesTouch (fS i) ((opsGates (mgWitnessOps n)).drop (n + 1)) ||
          decide (fS i = (⟨5, by omega⟩ : Fin (n + 6))))) = true
      rw [htake, hdrop, gatesTouch_cons, gatesTouch_append, gatesTouch_append, htouch i]
      simp
    exact (mem_activeFrontier c (n + 1) (fS i)).mpr hmem
  have hle : n ≤ (activeFrontier c (n + 1)).length :=
    Nat.le_trans (Nat.le_of_eq hS_len.symm) (List.Nodup.length_le_of_subset hS_nodup hsub)
  exact Nat.le_trans hle (activeFrontier_le_cutwidth c ht_le)

private theorem mg_not_log (g : Nat → Nat) (hg : ∀ n, n ≤ g n) :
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
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.succ_mul, Nat.mul_succ]; omega
      have hlin : 2 * (k + 4) + 1 ≤ (k + 4) * (k + 4) := by
        have := Nat.mul_le_mul_right (k + 4) (show 4 ≤ k + 4 by omega); omega
      rw [hp, he]; omega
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

/-- `matchgateWitnessFamily` escapes `LogCutwidth`. -/
theorem matchgateWitnessFamily_not_logCutwidth : ¬ LogCutwidth matchgateWitnessFamily :=
  mg_not_log _ matchgateWitnessFamily_cutwidth_ge

private theorem hCountOn_touchInputs (n : Nat) (w : Fin (n + 6)) :
    hCountOn w (opsGates (mgTouchInputs n)) = 0 := by
  rw [opsGates_touchInputs]
  suffices ∀ (l : List (Fin n)),
      hCountOn w (l.map (fun i => QGate.x (⟨i.val + 6, by omega⟩ : Fin (n + 6)))) = 0 from
    this (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [hCountOn, ih]

private theorem hCountOn_liftGate5_even {m : Nat} (f : Fin 5 → Fin m)
    (hf : ∀ i j : Fin 5, i ≠ j → f i ≠ f j) (w : Fin m) (gs : List (QGate 5))
    (heven : ∀ u : Fin 5, hCountOn u gs % 2 = 0) :
    hCountOn w (gs.map (liftGate5 f hf)) % 2 = 0 := by
  by_cases hmem : ∃ u : Fin 5, f u = w
  · obtain ⟨u, rfl⟩ := hmem
    have heq : ∀ l : List (QGate 5), hCountOn (f u) (l.map (liftGate5 f hf)) = hCountOn u l := by
      intro l
      induction l with
      | nil => rfl
      | cons g rest ih =>
        cases g with
        | h t =>
          simp only [List.map_cons, liftGate5, hCountOn, ih]
          by_cases htu : t = u
          · subst htu; simp
          · have hne : f t ≠ f u := hf t u htu
            simp [htu, hne]
        | x _ | cnot _ _ _ | toffoli _ _ _ _ _ =>
          simp [liftGate5, hCountOn, ih]
    rw [heq]; exact heven u
  · have hzero : ∀ l : List (QGate 5), hCountOn w (l.map (liftGate5 f hf)) = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons g rest ih =>
        cases g with
        | h t =>
          have hne : f t ≠ w := fun h => hmem ⟨t, h⟩
          simp [liftGate5, hCountOn, hne, ih]
        | x _ | cnot _ _ _ | toffoli _ _ _ _ _ =>
          simp [liftGate5, hCountOn, ih]
    rw [hzero]

private theorem hCountOn_house4Gates5_even :
    ∀ u : Fin 5, hCountOn u house4Gates5 % 2 = 0 := by
  decide

private theorem hCountOn_replicate_house4_even (n k : Nat) (w : Fin (n + 6)) :
    hCountOn w (opsGates (List.replicate k (mgWitnessH4 n))) % 2 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, opsGates, hCountOn_append]
    have h1 : hCountOn w (opGates (mgWitnessH4 n)) % 2 = 0 :=
      hCountOn_liftGate5_even
        (house4Wires (m := n + 6) ⟨1, by omega⟩ ⟨by show 0 < 1; omega, by show 1 + 3 < n + 6; omega⟩)
        (house4Wires_inj _ _) w house4Gates5 hCountOn_house4Gates5_even
    omega

/-- Every wire in `matchgateWitnessFamily n` has an even Hadamard count, so no wire is
    a safe stabilizer split wire (`hCountOn w = 1`). -/
theorem matchgateWitnessFamily_safeSplitWires (n : Nat) :
    safeSplitWires (matchgateWitnessFamily n) = [] := by
  unfold safeSplitWires
  apply List.filter_eq_nil_iff.mpr
  intro w _ hboth
  have hs := ((Bool.and_eq_true _ _).mp hboth).1
  unfold isSafeSplitWire at hs
  have h1_raw := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hs).1).2
  let w' : Fin (n + 6) := w
  have h1 : hCountOn w' (opsGates (mgWitnessOps n)) = 1 := h1_raw
  have hgates : opsGates (mgWitnessOps n) =
      (QGate.x ⟨5, by omega⟩ :: opsGates (mgTouchInputs n)) ++
      ([QGate.h ⟨1, by omega⟩, QGate.x ⟨1, by omega⟩, QGate.h ⟨1, by omega⟩] ++
       (opsGates (List.replicate (n + 2) (mgWitnessH4 n)) ++
        opsGates (mgTouchInputs n))) := by
    simp [mgWitnessOps, opsGates_append, opsGates, opGates, List.append_assoc]
  rw [hgates] at h1
  simp only [hCountOn_append, hCountOn, hCountOn_touchInputs] at h1
  have heven := hCountOn_replicate_house4_even n (n + 2) w'
  split at h1 <;> omega

/-- `matchgateWitnessFamily` escapes `LogStabSplit`. -/
theorem matchgateWitnessFamily_not_logStabSplit : ¬ LogStabSplit matchgateWitnessFamily := by
  intro h
  have hb := h.2 0 (matchgateWitnessFamily 0) (by
    rw [matchgateWitnessFamily_safeSplitWires]
    simp [condBranches, condGatesBranches])
  have ht := (matchgateWitnessFamily_counts 0).2.2.1
  omega

private theorem stepBranch_length_ge_one {m : Nat} (g : QGate m) (br : StabBranch m) :
    1 ≤ (StabRankCore.stepBranch g br).length := by
  cases g with
  | x _ | cnot _ _ _ | h _ => simp [StabRankCore.stepBranch]
  | toffoli a b t ha hb =>
    simp only [StabRankCore.stepBranch]
    cases br.zKnown a with
    | none =>
      cases br.zKnown b with
      | none => simp
      | some vb => cases vb <;> simp
    | some va =>
      cases va with
      | false => simp
      | true =>
        cases br.zKnown b with
        | none => simp
        | some vb => cases vb <;> simp

private theorem flatMap_length_ge {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ l, k ≤ (f x).length) : k * l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem stabRankLoop_append {m : Nat} (l1 l2 : List (QGate m)) (bs : List (StabBranch m)) :
    stabRankLoop (l1 ++ l2) bs = stabRankLoop l2 (stabRankLoop l1 bs) := by
  induction l1 generalizing bs with
  | nil => rfl
  | cons g rest ih => exact ih _

private theorem stabRankLoop_length_ge {m : Nat} (gs : List (QGate m)) (bs : List (StabBranch m)) :
    bs.length ≤ (stabRankLoop gs bs).length := by
  induction gs generalizing bs with
  | nil => exact Nat.le_refl _
  | cons g rest ih =>
    refine Nat.le_trans ?_ (ih _)
    have h := flatMap_length_ge bs (StabRankCore.stepBranch g) 1 (fun br _ => stepBranch_length_ge_one g br)
    simpa using h

private theorem updateZKnown_cnot_preserves_none {m : Nat} (c t : Fin m) (hct : c ≠ t)
    (z : Fin m → Option Bool) (w : Fin m) (hw : z w = none) :
    updateZKnown (.cnot c t hct) z w = none := by
  simp only [updateZKnown]
  by_cases hwt : w = t
  · subst hwt; simp only [↓reduceIte, hw]
    cases z c with
    | none => rfl
    | some vc => cases vc <;> rfl
  · simp [hwt, hw]

private theorem stepBranch_preserves_none {m : Nat} (g : QGate m) (w : Fin m)
    (hnot : match g with | .toffoli a _ _ _ _ => a ≠ w | _ => True)
    (br : StabBranch m) (hw : br.zKnown w = none) :
    ∀ br' ∈ StabRankCore.stepBranch g br, br'.zKnown w = none := by
  cases g with
  | x t =>
    intro br' hbr'; simp only [StabRankCore.stepBranch, List.mem_singleton] at hbr'
    subst hbr'; simp only [updateZKnown]
    by_cases hwt : w = t
    · subst hwt; simp [hw]
    · simp [hwt, hw]
  | h t =>
    intro br' hbr'; simp only [StabRankCore.stepBranch, List.mem_singleton] at hbr'
    subst hbr'; simp only [updateZKnown]
    by_cases hwt : w = t <;> simp [hwt, hw]
  | cnot c t hct =>
    intro br' hbr'; simp only [StabRankCore.stepBranch, List.mem_singleton] at hbr'
    subst hbr'; exact updateZKnown_cnot_preserves_none c t hct br.zKnown w hw
  | toffoli a b t ha hb =>
    dsimp only at hnot
    intro br' hbr'
    simp only [StabRankCore.stepBranch] at hbr'
    cases hza : br.zKnown a with
    | none =>
      rw [hza] at hbr'
      cases hzb : br.zKnown b with
      | none =>
        rw [hzb] at hbr'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr'
        rcases hbr' with rfl | rfl
        · simp [setZKnown, Ne.symm hnot, hw]
        · exact updateZKnown_cnot_preserves_none b t hb _ w (by simp [setZKnown, Ne.symm hnot, hw])
      | some vb =>
        rw [hzb] at hbr'
        cases vb with
        | false =>
          simp only [List.mem_singleton] at hbr'; subst hbr'; exact hw
        | true =>
          simp only [List.mem_singleton] at hbr'; subst hbr'
          exact updateZKnown_cnot_preserves_none a t ha br.zKnown w hw
    | some va =>
      rw [hza] at hbr'
      cases va with
      | false =>
        simp only [List.mem_singleton] at hbr'; subst hbr'; exact hw
      | true =>
        cases hzb : br.zKnown b with
        | none =>
          rw [hzb] at hbr'
          simp only [List.mem_singleton] at hbr'; subst hbr'
          exact updateZKnown_cnot_preserves_none b t hb br.zKnown w hw
        | some vb =>
          rw [hzb] at hbr'
          cases vb with
          | false =>
            simp only [List.mem_singleton] at hbr'; subst hbr'; exact hw
          | true =>
            simp only [List.mem_singleton] at hbr'; subst hbr'
            exact updateZKnown_cnot_preserves_none b t hb br.zKnown w hw

private theorem flatMap_preserves_none {m : Nat} (g : QGate m) (w : Fin m)
    (hnot : match g with | .toffoli a _ _ _ _ => a ≠ w | _ => True)
    (bs : List (StabBranch m)) (h : ∀ br ∈ bs, br.zKnown w = none) :
    ∀ br' ∈ bs.flatMap (StabRankCore.stepBranch g), br'.zKnown w = none := by
  intro br' hbr'
  obtain ⟨br, hbr, hmem⟩ := List.mem_flatMap.mp hbr'
  exact stepBranch_preserves_none g w hnot br (h br hbr) br' hmem

private theorem flatMap_h_sets_none {m : Nat} (w : Fin m) (bs : List (StabBranch m)) :
    ∀ br' ∈ bs.flatMap (StabRankCore.stepBranch (.h w)), br'.zKnown w = none := by
  intro br' hbr'
  obtain ⟨br, _, hmem⟩ := List.mem_flatMap.mp hbr'
  simp only [StabRankCore.stepBranch, List.mem_singleton] at hmem
  subst hmem; simp [updateZKnown]

private def sGates5Pre : List (QGate 5) :=
  [ .h ⟨3, by decide⟩
  , .x ⟨3, by decide⟩
  , .cnot ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
  , .cnot ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  , .toffoli ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)
  , .cnot ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
  , .toffoli ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) ]

private def sGates5Mid : List (QGate 5) :=
  [ .h ⟨3, by decide⟩
  , .h ⟨2, by decide⟩
  , .x ⟨2, by decide⟩
  , .toffoli ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
  , .h ⟨2, by decide⟩
  , .h ⟨1, by decide⟩
  , .x ⟨1, by decide⟩
  , .cnot ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  , .h ⟨1, by decide⟩
  , .cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  , .cnot ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  , .x ⟨3, by decide⟩
  , .toffoli ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide) ]

private def sGates5Post : List (QGate 5) :=
  [ .x ⟨3, by decide⟩
  , .cnot ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)
  , .x ⟨3, by decide⟩
  , .toffoli ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide)
  , .x ⟨3, by decide⟩
  , .cnot ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  , .cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) ]

private theorem sGates5_split : sGates5 = sGates5Pre ++ sGates5Mid ++ sGates5Post := rfl

/-- Each `mgHouse4` operation at least doubles the adaptive stabilizer-rank branch count. -/
private theorem stabRankLoop_house4_double {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (bs : List (StabBranch m)) :
    2 * bs.length ≤ (stabRankLoop (house4Gates j hj) bs).length := by
  let f := house4Wires j hj
  let hf := house4Wires_inj j hj
  have hsplit : house4Gates j hj =
      (pAllGates5 ++ ch02Gates5 ++ sGates5Pre).map (liftGate5 f hf) ++
      sGates5Mid.map (liftGate5 f hf) ++
      (sGates5Post ++ ch02Gates5 ++ pAllGates5.reverse).map (liftGate5 f hf) := by
    simp only [house4Gates, house4Gates5, sGates5_split, List.map_append, List.append_assoc]; rfl
  rw [hsplit, stabRankLoop_append, stabRankLoop_append]
  refine Nat.le_trans ?_ (stabRankLoop_length_ge _ _)
  let bs0 := stabRankLoop ((pAllGates5 ++ ch02Gates5 ++ sGates5Pre).map (liftGate5 f hf)) bs
  have hbs0 : bs.length ≤ bs0.length := stabRankLoop_length_ge _ _
  refine Nat.le_trans (Nat.mul_le_mul_left 2 hbs0) ?_
  have h03 : f ⟨0, by decide⟩ ≠ f ⟨3, by decide⟩ := hf ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
  simp only [sGates5Mid, List.map_cons, List.map_nil, liftGate5, stabRankLoop]
  set b1 := bs0.flatMap (StabRankCore.stepBranch (.h (f ⟨3, by decide⟩)))
  have h1_3 : ∀ br ∈ b1, br.zKnown (f ⟨3, by decide⟩) = none := flatMap_h_sets_none _ _
  set b2 := b1.flatMap (StabRankCore.stepBranch (.h (f ⟨2, by decide⟩)))
  have h2_3 := flatMap_preserves_none (.h (f ⟨2, by decide⟩)) _ trivial _ h1_3
  set b3 := b2.flatMap (StabRankCore.stepBranch (.x (f ⟨2, by decide⟩)))
  have h3_3 := flatMap_preserves_none (.x (f ⟨2, by decide⟩)) _ trivial _ h2_3
  set b4 := b3.flatMap (StabRankCore.stepBranch (.toffoli (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (f ⟨2, by decide⟩) (hf _ _ (by decide)) (hf _ _ (by decide))))
  have h4_3 := flatMap_preserves_none (.toffoli (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (f ⟨2, by decide⟩) (hf _ _ (by decide)) (hf _ _ (by decide))) _ h03 _ h3_3
  set b5 := b4.flatMap (StabRankCore.stepBranch (.h (f ⟨2, by decide⟩)))
  have h5_3 := flatMap_preserves_none (.h (f ⟨2, by decide⟩)) _ trivial _ h4_3
  have h5_2 : ∀ br ∈ b5, br.zKnown (f ⟨2, by decide⟩) = none := flatMap_h_sets_none _ _
  set b6 := b5.flatMap (StabRankCore.stepBranch (.h (f ⟨1, by decide⟩)))
  have h6_3 := flatMap_preserves_none (.h (f ⟨1, by decide⟩)) _ trivial _ h5_3
  have h6_2 := flatMap_preserves_none (.h (f ⟨1, by decide⟩)) _ trivial _ h5_2
  set b7 := b6.flatMap (StabRankCore.stepBranch (.x (f ⟨1, by decide⟩)))
  have h7_3 := flatMap_preserves_none (.x (f ⟨1, by decide⟩)) _ trivial _ h6_3
  have h7_2 := flatMap_preserves_none (.x (f ⟨1, by decide⟩)) _ trivial _ h6_2
  set b8 := b7.flatMap (StabRankCore.stepBranch (.cnot (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (hf _ _ (by decide))))
  have h8_3 := flatMap_preserves_none (.cnot (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (hf _ _ (by decide))) _ trivial _ h7_3
  have h8_2 := flatMap_preserves_none (.cnot (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (hf _ _ (by decide))) _ trivial _ h7_2
  set b9 := b8.flatMap (StabRankCore.stepBranch (.h (f ⟨1, by decide⟩)))
  have h9_3 := flatMap_preserves_none (.h (f ⟨1, by decide⟩)) _ trivial _ h8_3
  have h9_2 := flatMap_preserves_none (.h (f ⟨1, by decide⟩)) _ trivial _ h8_2
  set b10 := b9.flatMap (StabRankCore.stepBranch (.cnot (f ⟨0, by decide⟩) (f ⟨2, by decide⟩) (hf _ _ (by decide))))
  have h10_3 := flatMap_preserves_none (.cnot (f ⟨0, by decide⟩) (f ⟨2, by decide⟩) (hf _ _ (by decide))) _ trivial _ h9_3
  have h10_2 := flatMap_preserves_none (.cnot (f ⟨0, by decide⟩) (f ⟨2, by decide⟩) (hf _ _ (by decide))) _ trivial _ h9_2
  set b11 := b10.flatMap (StabRankCore.stepBranch (.cnot (f ⟨1, by decide⟩) (f ⟨3, by decide⟩) (hf _ _ (by decide))))
  have h11_3 := flatMap_preserves_none (.cnot (f ⟨1, by decide⟩) (f ⟨3, by decide⟩) (hf _ _ (by decide))) _ trivial _ h10_3
  have h11_2 := flatMap_preserves_none (.cnot (f ⟨1, by decide⟩) (f ⟨3, by decide⟩) (hf _ _ (by decide))) _ trivial _ h10_2
  set b12 := b11.flatMap (StabRankCore.stepBranch (.x (f ⟨3, by decide⟩)))
  have h12_3 := flatMap_preserves_none (.x (f ⟨3, by decide⟩)) _ trivial _ h11_3
  have h12_2 := flatMap_preserves_none (.x (f ⟨3, by decide⟩)) _ trivial _ h11_2
  have hb12_ge : bs0.length ≤ b12.length := by
    have step : ∀ (g : QGate m) (l : List (StabBranch m)),
        l.length ≤ (l.flatMap (StabRankCore.stepBranch g)).length := fun g l => by
      simpa using flatMap_length_ge l (StabRankCore.stepBranch g) 1 (fun br _ => stepBranch_length_ge_one g br)
    exact Nat.le_trans (step _ _) (Nat.le_trans (step _ _) (Nat.le_trans (step _ _)
      (Nat.le_trans (step _ _) (Nat.le_trans (step _ _) (Nat.le_trans (step _ _)
      (Nat.le_trans (step _ _) (Nat.le_trans (step _ _) (Nat.le_trans (step _ _)
      (Nat.le_trans (step _ _) (Nat.le_trans (step _ _) (step _ _)))))))))))
  have hdouble : 2 * b12.length ≤
      (b12.flatMap (StabRankCore.stepBranch (.toffoli (f ⟨2, by decide⟩) (f ⟨3, by decide⟩) (f ⟨4, by decide⟩) (hf _ _ (by decide)) (hf _ _ (by decide))))).length := by
    apply flatMap_length_ge
    intro br hbr
    have hz2 : br.zKnown (f ⟨2, by decide⟩) = none := h12_2 br hbr
    have hz3 : br.zKnown (f ⟨3, by decide⟩) = none := h12_3 br hbr
    simp only [StabRankCore.stepBranch, hz2, hz3]; exact Nat.le_refl 2
  exact Nat.le_trans (Nat.mul_le_mul_left 2 hb12_ge) hdouble

/-- Exponential stabilizer-rank lower bound: `2 ^ (n + 2) ≤ (stabRankDecomp (matchgateWitnessFamily n)).length`. -/
theorem matchgateWitnessFamily_stabRank_ge (n : Nat) :
    2 ^ (n + 2) ≤ (stabRankDecomp (matchgateWitnessFamily n)).length := by
  have hrep : ∀ k (bs : List (StabBranch (n + 6))),
      2 ^ k * bs.length ≤
        (stabRankLoop (opsGates (List.replicate k (mgWitnessH4 n))) bs).length := by
    intro k
    induction k with
    | zero => intro bs; simp [opsGates, stabRankLoop]
    | succ k ih =>
      intro bs
      rw [List.replicate_succ]
      simp only [opsGates, mgWitnessH4, opGates, stabRankLoop_append]
      have h1 := stabRankLoop_house4_double (m := n + 6) ⟨1, by omega⟩ ⟨by show 0 < 1; omega, by show 1 + 3 < n + 6; omega⟩ bs
      have h2 := ih (stabRankLoop (house4Gates ⟨1, by omega⟩ ⟨by show 0 < 1; omega, by show 1 + 3 < n + 6; omega⟩) bs)
      have h3 : 2 ^ k * (2 * bs.length) ≤
          2 ^ k * (stabRankLoop (house4Gates ⟨1, by omega⟩ ⟨by show 0 < 1; omega, by show 1 + 3 < n + 6; omega⟩) bs).length :=
        Nat.mul_le_mul_left _ h1
      rw [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.le_trans h3 h2
  change 2 ^ (n + 2) ≤ (stabRankLoop (opsGates (mgWitnessOps n)) [{ steps := [], zKnown := initZKnown 6 }]).length
  have hgates : opsGates (mgWitnessOps n) =
      (opsGates ([.mgX ⟨5, by omega⟩] ++ mgTouchInputs n ++ [.mgZ ⟨1, by omega⟩])) ++
      opsGates (List.replicate (n + 2) (mgWitnessH4 n)) ++
      opsGates (mgTouchInputs n) := by
    simp only [mgWitnessOps, opsGates_append]
  rw [hgates, stabRankLoop_append, stabRankLoop_append]
  refine Nat.le_trans ?_ (stabRankLoop_length_ge _ _)
  let bsPre := stabRankLoop (opsGates ([.mgX ⟨5, by omega⟩] ++ mgTouchInputs n ++ [.mgZ ⟨1, by omega⟩]))
    [{ steps := [], zKnown := initZKnown 6 }]
  have hpre : 1 ≤ bsPre.length := stabRankLoop_length_ge _ [{ steps := [], zKnown := initZKnown 6 }]
  have hmid := hrep (n + 2) bsPre
  have hpow : 2 ^ (n + 2) ≤ 2 ^ (n + 2) * bsPre.length := by
    simpa using Nat.mul_le_mul_left (2 ^ (n + 2)) hpre
  exact Nat.le_trans hpow hmid

private theorem evalQGates_preserves_zKnown_of_untouched {m : Nat} (o : Fin m) (v : Bool)
    (gs : List (QGate m)) (huntouched : ∀ g ∈ gs, CutwidthCore.gateTouches o g = false)
    (z : Fin m → Option Bool) (st : QState m)
    (hs : ZKnownSound z st) (hz : z o = some v) :
    ∃ z', ZKnownSound z' (evalQGates gs st) ∧ z' o = some v := by
  induction gs generalizing z st with
  | nil => exact ⟨z, hs, hz⟩
  | cons g rest ih =>
    have hg : CutwidthCore.gateTouches o g = false := huntouched g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ rest, CutwidthCore.gateTouches o g' = false :=
      fun g' hg' => huntouched g' (List.mem_cons_of_mem _ hg')
    have hs1 := updateZKnown_sound hs g
    have hz1 : updateZKnown g z o = some v := by
      cases g with
      | x t =>
        simp only [CutwidthCore.gateTouches, decide_eq_false_iff_not] at hg
        simp [updateZKnown, hg, hz]
      | h t =>
        simp only [CutwidthCore.gateTouches, decide_eq_false_iff_not] at hg
        simp [updateZKnown, hg, hz]
      | cnot c t hct =>
        simp only [CutwidthCore.gateTouches, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hg
        simp [updateZKnown, hg.2, hz]
      | toffoli c1 c2 t h1 h2 =>
        simp only [CutwidthCore.gateTouches, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hg
        simp [updateZKnown, hg.2, hz]
    exact ih hrest (updateZKnown g z) (applyQGate g st) hs1 hz1

private theorem mgRun_norm {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    stateNormSq (runQuantum c x) = 2 ^ (runQuantum c x).hadamards :=
  evalQGates_norm_preserving _ _ (by rw [stateNormSq_basisState]; rfl)

/-- `matchgateWitnessFamily` decides the all-accept language with probability `1`. -/
theorem matchgateWitnessFamily_decides :
    DecidesQuantum matchgateWitnessFamily matchgateWitnessLang := by
  intro x
  constructor
  · intro _
    let n := x.length
    let o : Fin (n + 6) := ⟨5, by omega⟩
    let rest := opsGates (mgTouchInputs n ++ [.mgZ ⟨1, by omega⟩] ++
      List.replicate (n + 2) (mgWitnessH4 n) ++ mgTouchInputs n)
    have hgates : opsGates (mgWitnessOps n) = QGate.x o :: rest := by
      simp [mgWitnessOps, rest, opsGates_append, opsGates, opGates, List.append_assoc, o]
    have huntouched : ∀ g ∈ rest, CutwidthCore.gateTouches o g = false := by
      intro g hg
      simp only [rest, opsGates_append, List.mem_append] at hg
      have htouchIn : ∀ g' ∈ opsGates (mgTouchInputs n), CutwidthCore.gateTouches o g' = false := by
        intro g' hg'
        rw [opsGates_touchInputs] at hg'
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg'
        simp [CutwidthCore.gateTouches, o, Fin.ext_iff]
      have hhouse : ∀ g' ∈ house4Gates (m := n + 6) ⟨1, by omega⟩ ⟨by show 0 < 1; omega, by show 1 + 3 < n + 6; omega⟩,
          CutwidthCore.gateTouches o g' = false := by
        intro g' hg'
        obtain ⟨g5, _, rfl⟩ := List.mem_map.mp hg'
        have hne : ∀ u : Fin 5, o ≠ house4Wires (m := n + 6) ⟨1, by omega⟩ ⟨by show 0 < 1; omega, by show 1 + 3 < n + 6; omega⟩ u := by
          intro u heq
          have hv := congrArg Fin.val heq
          match u with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
            simp only [o, house4Wires] at hv; omega
        cases g5 with
        | x t => simp only [liftGate5, CutwidthCore.gateTouches, decide_eq_false_iff_not]; exact hne t
        | h t => simp only [liftGate5, CutwidthCore.gateTouches, decide_eq_false_iff_not]; exact hne t
        | cnot c t _ =>
          simp only [liftGate5, CutwidthCore.gateTouches, Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨hne c, hne t⟩
        | toffoli c1 c2 t _ _ =>
          simp only [liftGate5, CutwidthCore.gateTouches, Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨⟨hne c1, hne c2⟩, hne t⟩
      have hrep : ∀ k, ∀ g' ∈ opsGates (List.replicate k (mgWitnessH4 n)),
          CutwidthCore.gateTouches o g' = false := by
        intro k
        induction k with
        | zero => intro g' hg'; simp [opsGates] at hg'
        | succ k ih =>
          intro g' hg'
          rw [List.replicate_succ] at hg'
          simp only [opsGates, mgWitnessH4, opGates, List.mem_append] at hg'
          rcases hg' with h1 | h2
          · exact hhouse g' h1
          · exact ih g' h2
      rcases hg with ((h1 | h2) | h3) | h4
      · exact htouchIn g h1
      · simp only [opsGates, opGates, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl <;>
          simp [CutwidthCore.gateTouches, o, Fin.ext_iff]
      · exact hrep (n + 2) g h3
      · exact htouchIn g h4
    let st0 := basisState ((Bits.ofList x).padZeros 6)
    have hs0 : ZKnownSound (initZKnown 6) st0 := initZKnown_sound (Bits.ofList x)
    have hs1 := updateZKnown_sound hs0 (.x o)
    have hz1 : updateZKnown (.x o) (initZKnown (m := n + 6) 6) o = some true := by
      simp [updateZKnown, initZKnown, o]
    obtain ⟨z, hz, hzo⟩ := evalQGates_preserves_zKnown_of_untouched o true rest huntouched _ _ hs1 hz1
    let stF : QState (n + 6) := runQuantum (matchgateWitnessFamily n) (Bits.ofList x)
    have hfinal : ZKnownSound z stF := by
      show ZKnownSound z (evalQGates (opsGates (mgWitnessOps n)) st0)
      rw [hgates]; exact hz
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
      mgRun_norm (matchgateWitnessFamily n) (Bits.ofList x)
    change 3 * acceptWeight stF o ≥ 2 * 2 ^ stF.hadamards
    rw [hsum, hnorm]; omega
  · intro h; exact False.elim (h trivial)

/-- **DUAL STRICT SEPARATION (PROVED).**
    `matchgateWitnessFamily` is a polynomial-size canonical matchgate family deciding
    `matchgateWitnessLang`, yet it simultaneously escapes:
    - `LogHadamard`, `LogToffoli`, `SplitLogToffoli`, `LogStabSplit`, with exponential
      adaptive stabilizer-rank decomposition (`≥ 2 ^ (n + 2)` branches), AND
    - `LogCutwidth`, with linear cutwidth (`≥ n`). -/
theorem matchgateWitnessFamily_strict_separation :
    PolyBounded (fun n => (matchgateWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (matchgateWitnessFamily n).gates.length) ∧
    DecidesQuantum matchgateWitnessFamily matchgateWitnessLang ∧
    IsMatchgateFamily matchgateWitnessFamily ∧
    ¬ LogHadamard matchgateWitnessFamily ∧
    ¬ LogToffoli matchgateWitnessFamily ∧
    ¬ SplitLogToffoli matchgateWitnessFamily ∧
    ¬ LogStabSplit matchgateWitnessFamily ∧
    ¬ LogCutwidth matchgateWitnessFamily ∧
    (∀ n, n ≤ cutwidth (matchgateWitnessFamily n)) ∧
    (∀ n, 2 ^ (n + 2) ≤ (stabRankDecomp (matchgateWitnessFamily n)).length) := by
  refine ⟨matchgateWitnessFamily_poly.1, matchgateWitnessFamily_poly.2,
    matchgateWitnessFamily_decides, matchgateWitnessFamily_isMatchgate, ?_, ?_, ?_,
    matchgateWitnessFamily_not_logStabSplit, matchgateWitnessFamily_not_logCutwidth,
    matchgateWitnessFamily_cutwidth_ge, matchgateWitnessFamily_stabRank_ge⟩
  · exact mg_not_log _ (fun n => by have := (matchgateWitnessFamily_counts n).2.1; omega)
  · exact mg_not_log _ (fun n => by have := (matchgateWitnessFamily_counts n).2.2.1; omega)
  · exact mg_not_log _ (fun n => by have := (matchgateWitnessFamily_counts n).2.2.2; omega)

/-! ## 6. Tightened Open Residual: `MatchgateCoreCompressionOpen` -/

/-- **OPEN RESIDUAL.**
    Every P-uniform poly-size quantum family whose `normalizeConeTableau` normal form
    still fails `SplitLogToffoli`, `LogHadamard`, `LogStabSplit`, `LogCutwidth`, AND
    `IsMatchgateFamily` can be compressed to a P-uniform poly-size `SplitLogToffoli`
    family deciding the same language.
    This proposition is not proved here; `P_eq_BQP_uniform` remains honestly open. -/
def MatchgateCoreCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ SplitLogToffoli (fun n => normalizeConeTableau (f n)) →
    ¬ LogHadamard (fun n => normalizeConeTableau (f n)) →
    ¬ LogStabSplit (fun n => normalizeConeTableau (f n)) →
    ¬ LogCutwidth (fun n => normalizeConeTableau (f n)) →
    ¬ IsMatchgateFamily (fun n => normalizeConeTableau (f n)) →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

/-- **EXACT BICONDITIONAL (PROVED).**
    `MatchgateCoreCompressionOpen ↔ CutwidthCoreCompressionOpen`. -/
theorem matchgateCoreCompression_iff_cutwidthCoreCompression :
    MatchgateCoreCompressionOpen ↔ CutwidthCoreCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut
    by_cases hMG : IsMatchgateFamily (fun n => normalizeConeTableau (f n))
    · obtain ⟨g, hU, hA, hG, hD, hH⟩ :=
        uniformP_hfree_family
          (normalizeConeTableau_matchgate_in_uniformP hunif hanc hsz hdec hMG)
      exact ⟨g, hU, hA, hG, hD, splitLogToffoli_of_hFree hH⟩
    · exact hCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG
  · intro hCut L f hunif hanc hsz hdec hSplit hLogH hLogS hLogC _
    exact hCut L f hunif hanc hsz hdec hSplit hLogH hLogS hLogC

/-- **EXACT BICONDITIONAL (PROVED).**
    `MatchgateCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem matchgateCoreCompression_iff_P_eq_BQP :
    MatchgateCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  matchgateCoreCompression_iff_cutwidthCoreCompression.trans
    cutwidthCoreCompression_iff_P_eq_BQP

end MatchgateUniform
