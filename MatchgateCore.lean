import CutwidthCore

/-!
# Matchgates / Free-Fermion Exact Majorana Covariance-Matrix Simulation (`MatchgateCore`)

This module develops the exact Valiant–Terhal–DiVincenzo fermionic Gaussian / matchgate
simulation theory for `PvsBQP.QuantumCircuit` in exact integer arithmetic.

## Main definitions and results
1. **Jordan–Wigner Majorana operators & integer covariance matrix (`jwSign`, `applyA`, `applyB`, `covMat`):**
   For any real state `st : QState m`, the `m × m` integer covariance matrix
   `covMat st a b = ⟨st | A_a B_b | st⟩` satisfies `covMat st out out + 2 * acceptWeight st out = totalWeight st`.
2. **Canonical matchgate block repertoire (`MatchgateOp`, `opGates`, `stepCovMat`):**
   - `mgX j`: single-qubit `X j`
   - `mgZ j`: single-qubit `Z j = H j · X j · H j`
   - `mgGHH j`: nearest-neighbor 2-qubit matchgate `G(H, H) = CNOT(j, j+1) · H j · CNOT(j, j+1)`
   - `mgFSWAP j`: nearest-neighbor 2-qubit fermionic swap `fSWAP = CZ · SWAP`
   - `mgHouse4 j`: exact 115-gate non-Clifford 4-qubit fermionic Gaussian Householder gate
     `U = (v · A)(v · B)` on `(j, j+1, j+2, j+3)` with clean scratch ancilla `0`, whose Majorana
     action is the exact dyadic `SO(4)` reflection `P = Q = (1/2)(2I - J_4)`.
3. **Exact integer covariance evolution, magnitude bound, & BQP decision equivalence:**
   `runCovMat_eq_covMat`, `runCovMat_natAbs_le`, `matchgateSimAccept_iff_accepts`,
   `matchgateSimAccept_false_of_rejects`.
-/

namespace PvsBQP
namespace MatchgateCore

/-! ## 1. Signed Basis Sums, Jordan–Wigner Signs, & Majorana Covariance Matrix -/

/-- Exact signed sum over all `2^m` computational basis states. -/
def sumOverInt : (m : Nat) → (Bits m → Int) → Int
  | 0, f => f .nil
  | m + 1, f =>
    sumOverInt m (fun bs => f (.cons false bs)) +
    sumOverInt m (fun bs => f (.cons true bs))

theorem sumOverInt_zero {m : Nat} : sumOverInt m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumOverInt, ih]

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

theorem sumOverInt_mul_left {m : Nat} (c : Int) (f : Bits m → Int) :
    sumOverInt m (fun bs => c * f bs) = c * sumOverInt m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverInt, ih, Int.mul_add]

theorem sumOverInt_congr {m : Nat} {f g : Bits m → Int} (h : ∀ bs, f bs = g bs) :
    sumOverInt m f = sumOverInt m g := by
  have : f = g := funext h
  rw [this]

theorem sumOverInt_ofNat {m : Nat} (f : Bits m → Nat) :
    sumOverInt m (fun bs => (f bs : Int)) = (sumOver m f : Int) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverInt, sumOver, ih, Int.natCast_add]

theorem sumOverInt_ite_eq {m : Nat} (target : Bits m) (v : Int) :
    sumOverInt m (fun bs => if bs = target then v else 0) = v := by
  induction target with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [sumOverInt, Bits.cons.injEq, true_and, Bool.true_eq_false, false_and,
        ↓reduceIte, sumOverInt_zero, Int.add_zero, ih]
    | true =>
      simp only [sumOverInt, Bits.cons.injEq, Bool.false_eq_true, false_and, true_and,
        ↓reduceIte, sumOverInt_zero, Int.zero_add, ih]

/-- Flipping coordinate `i` is a bijection on `Bits m`, so `sumOverInt` is flip-invariant. -/
theorem sumOverInt_flip {m : Nat} (i : Fin m) (f : Bits m → Int) :
    sumOverInt m (fun bs => f (bs.flip i)) = sumOverInt m f := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i with
    | mk idx hidx =>
      cases idx with
      | zero =>
        simp only [sumOverInt, Bits.flip, Bits.get, Bits.set, Bool.not_false, Bool.not_true]
        omega
      | succ k =>
        simp only [sumOverInt]
        have h1 := ih ⟨k, Nat.lt_of_succ_lt_succ hidx⟩ (fun bs => f (.cons false bs))
        have h2 := ih ⟨k, Nat.lt_of_succ_lt_succ hidx⟩ (fun bs => f (.cons true bs))
        have hf : ∀ (b : Bool) (bs : Bits m),
            (Bits.cons b bs).flip ⟨k + 1, hidx⟩ = Bits.cons b (bs.flip ⟨k, Nat.lt_of_succ_lt_succ hidx⟩) := by
          intro b bs; rfl
        simp only [hf, h1, h2]

/-- Swapping two distinct coordinates `i, j` is an involution on `Bits m`. -/
def bitsSwap {m : Nat} (i j : Fin m) (bs : Bits m) : Bits m :=
  (bs.set i (bs.get j)).set j (bs.get i)

theorem bitsSwap_self {m : Nat} {i j : Fin m} (hij : i ≠ j) (bs : Bits m) :
    bitsSwap i j (bitsSwap i j bs) = bs := by
  unfold bitsSwap
  rw [Bits.get_set_same, Bits.get_set_ne _ (Ne.symm hij), Bits.get_set_same]
  have hcomm : ∀ {m : Nat} {i j : Fin m}, i ≠ j → ∀ (s : Bits m) (v w : Bool),
      (s.set j v).set i w = (s.set i w).set j v := by
    intro m'
    induction m' with
    | zero => intro i; exact Fin.elim0 i
    | succ m' ih =>
      intro i j hne s v w
      cases s with
      | cons b rest =>
        cases i with | mk ii hi =>
        cases j with | mk jj hj =>
        cases ii with
        | zero =>
          cases jj with
          | zero => exact absurd rfl hne
          | succ _ => rfl
        | succ ii' =>
          cases jj with
          | zero => rfl
          | succ jj' =>
            simp only [Bits.set]
            congr 1
            exact ih (fun h => hne (by cases h; rfl)) rest v w
  rw [hcomm hij, Bits.set_set_same, Bits.set_set_same, Bits.set_get, Bits.set_get]

/-- CNOT involution on `Bits m`: flip `t` when `c` is `true`. -/
def bitsCNOT {m : Nat} (c t : Fin m) (bs : Bits m) : Bits m :=
  if bs.get c then bs.flip t else bs

theorem sumOverInt_cnot {m : Nat} {c t : Fin m} (hct : c ≠ t) (f : Bits m → Int) :
    sumOverInt m (fun bs => f (bitsCNOT c t bs)) = sumOverInt m f := by
  induction m with
  | zero => exact Fin.elim0 c
  | succ m ih =>
    cases c with | mk ci hci =>
    cases t with | mk ti hti =>
    cases ci with
    | zero =>
      cases ti with
      | zero => exact absurd rfl hct
      | succ tk =>
        simp only [sumOverInt, bitsCNOT, Bits.get, Bool.false_eq_true, ↓reduceIte]
        have hf : ∀ bs : Bits m,
            (Bits.cons true bs).flip ⟨tk + 1, hti⟩ = Bits.cons true (bs.flip ⟨tk, Nat.lt_of_succ_lt_succ hti⟩) :=
          fun _ => rfl
        simp only [hf]
        rw [sumOverInt_flip ⟨tk, Nat.lt_of_succ_lt_succ hti⟩ (fun bs => f (.cons true bs))]
    | succ ck =>
      cases ti with
      | zero =>
        simp only [sumOverInt]
        have hsum : ∀ bs : Bits m,
            f (bitsCNOT ⟨ck + 1, hci⟩ ⟨0, hti⟩ (.cons false bs)) +
            f (bitsCNOT ⟨ck + 1, hci⟩ ⟨0, hti⟩ (.cons true bs)) =
            f (.cons false bs) + f (.cons true bs) := by
          intro bs
          unfold bitsCNOT
          have hg0 : (Bits.cons false bs).get ⟨ck + 1, hci⟩ = bs.get ⟨ck, Nat.lt_of_succ_lt_succ hci⟩ := rfl
          have hg1 : (Bits.cons true bs).get ⟨ck + 1, hci⟩ = bs.get ⟨ck, Nat.lt_of_succ_lt_succ hci⟩ := rfl
          rw [hg0, hg1]
          cases bs.get ⟨ck, Nat.lt_of_succ_lt_succ hci⟩
          · simp
          · simp only [↓reduceIte, Bits.flip, Bits.get, Bits.set, Bool.not_false, Bool.not_true]
            omega
        rw [← sumOverInt_add, sumOverInt_congr hsum, sumOverInt_add]
      | succ tk =>
        simp only [sumOverInt]
        have hne : (⟨ck, Nat.lt_of_succ_lt_succ hci⟩ : Fin m) ≠ ⟨tk, Nat.lt_of_succ_lt_succ hti⟩ :=
          fun h => hct (by cases h; rfl)
        have h1 : ∀ (b : Bool) (bs : Bits m),
            bitsCNOT ⟨ck + 1, hci⟩ ⟨tk + 1, hti⟩ (.cons b bs) =
            .cons b (bitsCNOT ⟨ck, Nat.lt_of_succ_lt_succ hci⟩ ⟨tk, Nat.lt_of_succ_lt_succ hti⟩ bs) := by
          intro b bs
          unfold bitsCNOT
          cases hgb : bs.get ⟨ck, Nat.lt_of_succ_lt_succ hci⟩ <;> simp [Bits.get, Bits.flip, Bits.set, hgb]
        simp only [h1]
        rw [ih hne (fun bs => f (.cons false bs)), ih hne (fun bs => f (.cons true bs))]

/-- Jordan–Wigner prefix parity sign `∏_{k < j} (-1)^{bs.get k}`. -/
def jwSign : {m : Nat} → Fin m → Bits m → Int
  | _ + 1, ⟨0, _⟩, .cons _ _ => 1
  | _ + 1, ⟨k + 1, h⟩, .cons b rest =>
    (if b then -1 else 1) * jwSign ⟨k, Nat.lt_of_succ_lt_succ h⟩ rest

theorem jwSign_sq {m : Nat} (j : Fin m) (bs : Bits m) :
    jwSign j bs * jwSign j bs = 1 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases bs with
    | cons b rest =>
      cases j with
      | mk idx hidx =>
        cases idx with
        | zero => rfl
        | succ k =>
          simp only [jwSign]
          have h1 := ih ⟨k, Nat.lt_of_succ_lt_succ hidx⟩ rest
          cases b <;> simp [Int.neg_mul, Int.mul_neg, h1]

theorem jwSign_set {m : Nat} (j k : Fin m) (bs : Bits m) (v : Bool) :
    jwSign j (bs.set k v) =
      if k.val < j.val then
        (if bs.get k = v then 1 else -1) * jwSign j bs
      else
        jwSign j bs := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases bs with
    | cons b rest =>
      cases j with | mk ji hj =>
      cases k with | mk ki hk =>
      cases ji with
      | zero =>
        cases ki <;> rfl
      | succ ji' =>
        cases ki with
        | zero =>
          simp only [jwSign, Bits.set, Bits.get, Nat.zero_lt_succ, ↓reduceIte]
          cases b <;> cases v <;> simp
        | succ ki' =>
          simp only [jwSign, Bits.set, Bits.get]
          have hih := ih ⟨ji', Nat.lt_of_succ_lt_succ hj⟩ ⟨ki', Nat.lt_of_succ_lt_succ hk⟩ rest
          rw [hih]
          by_cases hlt : ki' < ji'
          · have hlt' : ki' + 1 < ji' + 1 := Nat.succ_lt_succ hlt
            simp only [hlt, hlt', ↓reduceIte]
            cases b <;> by_cases hv : rest.get ⟨ki', Nat.lt_of_succ_lt_succ hk⟩ = v <;>
              simp [hv]
          · have hlt' : ¬ (ki' + 1 < ji' + 1) := by omega
            simp [hlt, hlt']

theorem jwSign_flip {m : Nat} (j k : Fin m) (bs : Bits m) :
    jwSign j (bs.flip k) = if k.val < j.val then -jwSign j bs else jwSign j bs := by
  unfold Bits.flip
  rw [jwSign_set]
  by_cases h : k.val < j.val
  · simp only [h, ↓reduceIte]
    cases bs.get k <;> simp
  · simp [h]

theorem jwSign_flip_self {m : Nat} (j : Fin m) (bs : Bits m) :
    jwSign j (bs.flip j) = jwSign j bs := by
  rw [jwSign_flip]; simp

/-- Even Majorana operator `A_j = Z_0 ⋯ Z_{j-1} X_j` applied to `st`. -/
def applyA {m : Nat} (j : Fin m) (st : QState m) (bs : Bits m) : Int :=
  jwSign j bs * st.amp (bs.flip j)

/-- Odd Majorana operator `B_j = Z_0 ⋯ Z_{j-1} (X_j Z_j)` applied to `st`. -/
def applyB {m : Nat} (j : Fin m) (st : QState m) (bs : Bits m) : Int :=
  jwSign j bs * (if bs.get j then 1 else -1) * st.amp (bs.flip j)

/-- Exact integer Majorana covariance matrix `covMat st a b = ⟨st | A_a B_b | st⟩`. -/
def covMat {m : Nat} (st : QState m) (a b : Fin m) : Int :=
  sumOverInt m (fun bs => applyA a st bs * applyB b st bs)

theorem covMat_basisState {m : Nat} (s : Bits m) (a b : Fin m) :
    covMat (basisState s) a b = if a = b then (if s.get a then -1 else 1) else 0 := by
  unfold covMat applyA applyB basisState
  have hterm : ∀ bs : Bits m,
      jwSign a bs * (if bs.flip a = s then (1 : Int) else 0) *
        (jwSign b bs * (if bs.get b then 1 else -1) * (if bs.flip b = s then 1 else 0)) =
      if bs = s.flip a then
        (if a = b then (if s.get a then -1 else 1) else 0)
      else 0 := by
    intro bs
    by_cases ha : bs = s.flip a
    · subst ha
      have hfa : (s.flip a).flip a = s := Bits.flip_flip s a
      simp only [hfa, ↓reduceIte, Int.mul_one]
      by_cases hab : a = b
      · subst hab
        simp only [hfa, ↓reduceIte, Int.mul_one]
        have hget : (s.flip a).get a = !(s.get a) := by
          unfold Bits.flip; rw [Bits.get_set_same]
        rw [hget]
        have hsq := jwSign_sq a (s.flip a)
        cases s.get a <;> simp [Int.mul_neg, hsq]
      · have hfb : (s.flip a).flip b ≠ s := by
          intro heq
          have h1 := congrArg (fun x => x.get a) heq
          have h2 : ((s.flip a).flip b).get a = !(s.get a) := by
            unfold Bits.flip
            rw [Bits.get_set_ne _ (Ne.symm hab), Bits.get_set_same]
          rw [h2] at h1
          cases hga : s.get a <;> simp [hga] at h1
        simp [hab, hfb]
    · have hfa : bs.flip a ≠ s := by
        intro heq
        apply ha
        rw [← heq, Bits.flip_flip]
      simp [ha, hfa]
  rw [sumOverInt_congr hterm, sumOverInt_ite_eq]

/-- Total squared amplitude `∑_bs |amp bs|^2`. -/
def totalWeight {m : Nat} (st : QState m) : Nat :=
  sumOver m (fun bs => (st.amp bs).natAbs ^ 2)

private theorem int_sq_eq_natAbs_sq (x : Int) : x * x = ((x.natAbs ^ 2 : Nat) : Int) := by
  have h1 : x * x = (x.natAbs : Int) * (x.natAbs : Int) := by
    cases x with
    | ofNat n => rfl
    | negSucc n =>
      have : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [this, Int.neg_mul_neg]; rfl
  rw [h1, Nat.pow_two, Int.natCast_mul]

/-- Exact diagonal identity: `covMat st out out + 2 * acceptWeight st out = totalWeight st`. -/
theorem covMat_diag_eq {m : Nat} (st : QState m) (out : Fin m) :
    covMat st out out + 2 * (acceptWeight st out : Int) = (totalWeight st : Int) := by
  unfold covMat acceptWeight totalWeight
  rw [← sumOverInt_flip out]
  have h1 : ∀ bs : Bits m,
      applyA out st (bs.flip out) * applyB out st (bs.flip out) =
      (if bs.get out then -(((st.amp bs).natAbs ^ 2 : Nat) : Int) else (((st.amp bs).natAbs ^ 2 : Nat) : Int)) := by
    intro bs
    unfold applyA applyB
    rw [Bits.flip_flip]
    have hget : (bs.flip out).get out = !(bs.get out) := by
      unfold Bits.flip; rw [Bits.get_set_same]
    rw [hget]
    have hsq := jwSign_sq out (bs.flip out)
    have ha := int_sq_eq_natAbs_sq (st.amp bs)
    cases bs.get out with
    | false =>
      have : jwSign out (bs.flip out) * st.amp bs *
          (jwSign out (bs.flip out) * 1 * st.amp bs) =
          (jwSign out (bs.flip out) * jwSign out (bs.flip out)) * (st.amp bs * st.amp bs) := by
        simp [Int.mul_assoc, Int.mul_left_comm]
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, this, hsq, Int.one_mul, ha]
    | true =>
      have : jwSign out (bs.flip out) * st.amp bs *
          (jwSign out (bs.flip out) * (-1) * st.amp bs) =
          -((jwSign out (bs.flip out) * jwSign out (bs.flip out)) * (st.amp bs * st.amp bs)) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_neg, Int.neg_mul]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, this, hsq, Int.one_mul, ha]
  rw [sumOverInt_congr h1, ← sumOverInt_ofNat, ← sumOverInt_ofNat, ← sumOverInt_mul_left,
      ← sumOverInt_add]
  apply sumOverInt_congr
  intro bs
  cases bs.get out <;> simp <;> omega

/-- Unitarity preserves `totalWeight` scaled by `2^hadamards`. -/
theorem totalWeight_applyQGate {m : Nat} (g : QGate m) (st : QState m) :
    totalWeight (applyQGate g st) =
      (match g with | .h _ => 2 | _ => 1) * totalWeight st := by
  have hcast : ∀ (a b : Nat), (a : Int) = (b : Int) → a = b := fun _ _ h => Int.ofNat.inj h
  apply hcast
  unfold totalWeight
  rw [← sumOverInt_ofNat, Int.natCast_mul, ← sumOverInt_ofNat, ← sumOverInt_mul_left]
  cases g with
  | x t =>
    simp only [applyQGate, Int.natCast_one, Int.one_mul]
    rw [← sumOverInt_flip t]
    apply sumOverInt_congr; intro bs; rw [Bits.flip_flip]
  | cnot c t hct =>
    simp only [applyQGate, Int.natCast_one, Int.one_mul]
    have hEq : (fun bs : Bits m => (((if bs.get c then st.amp (bs.flip t) else st.amp bs).natAbs ^ 2 : Nat) : Int)) =
        (fun bs : Bits m => (((st.amp (bitsCNOT c t bs)).natAbs ^ 2 : Nat) : Int)) := by
      funext bs; unfold bitsCNOT; cases bs.get c <;> rfl
    rw [hEq]; exact sumOverInt_cnot hct (fun bs => (((st.amp bs).natAbs ^ 2 : Nat) : Int))
  | toffoli c1 c2 t h1 h2 =>
    simp only [applyQGate, Int.natCast_one, Int.one_mul]
    -- Toffoli is an involution on Bits m, same proof via sumOverInt_flip on t!
    have hpair : ∀ bs : Bits m,
        (((if bs.get c1 && bs.get c2 then st.amp (bs.flip t) else st.amp bs).natAbs ^ 2 : Nat) : Int) +
        (((if (bs.flip t).get c1 && (bs.flip t).get c2 then st.amp ((bs.flip t).flip t) else st.amp (bs.flip t)).natAbs ^ 2 : Nat) : Int) =
        (((st.amp bs).natAbs ^ 2 : Nat) : Int) + (((st.amp (bs.flip t)).natAbs ^ 2 : Nat) : Int) := by
      intro bs
      have g1 : (bs.flip t).get c1 = bs.get c1 := by
        unfold Bits.flip; exact Bits.get_set_ne bs (Ne.symm h1) _
      have g2 : (bs.flip t).get c2 = bs.get c2 := by
        unfold Bits.flip; exact Bits.get_set_ne bs (Ne.symm h2) _
      rw [g1, g2, Bits.flip_flip]
      cases bs.get c1 <;> cases bs.get c2 <;> simp <;> omega
    have h2sum : 2 * sumOverInt m (fun bs =>
          (((if bs.get c1 && bs.get c2 then st.amp (bs.flip t) else st.amp bs).natAbs ^ 2 : Nat) : Int)) =
        2 * sumOverInt m (fun bs => (((st.amp bs).natAbs ^ 2 : Nat) : Int)) := by
      have hL : 2 * sumOverInt m (fun bs =>
            (((if bs.get c1 && bs.get c2 then st.amp (bs.flip t) else st.amp bs).natAbs ^ 2 : Nat) : Int)) =
          sumOverInt m (fun bs =>
            (((if bs.get c1 && bs.get c2 then st.amp (bs.flip t) else st.amp bs).natAbs ^ 2 : Nat) : Int) +
            (((if (bs.flip t).get c1 && (bs.flip t).get c2 then st.amp ((bs.flip t).flip t) else st.amp (bs.flip t)).natAbs ^ 2 : Nat) : Int)) := by
        rw [sumOverInt_add, sumOverInt_flip t (fun bs => (((if bs.get c1 && bs.get c2 then st.amp (bs.flip t) else st.amp bs).natAbs ^ 2 : Nat) : Int))]; omega
      have hR : 2 * sumOverInt m (fun bs => (((st.amp bs).natAbs ^ 2 : Nat) : Int)) =
          sumOverInt m (fun bs =>
            (((st.amp bs).natAbs ^ 2 : Nat) : Int) + (((st.amp (bs.flip t)).natAbs ^ 2 : Nat) : Int)) := by
        rw [sumOverInt_add, sumOverInt_flip t (fun bs => (((st.amp bs).natAbs ^ 2 : Nat) : Int))]; omega
      rw [hL, hR, sumOverInt_congr hpair]
    omega
  | h t =>
    simp only [applyQGate]
    have hpair : ∀ bs : Bits m,
        (((if bs.get t then st.amp (bs.set t false) - st.amp (bs.set t true)
           else st.amp (bs.set t false) + st.amp (bs.set t true)).natAbs ^ 2 : Nat) : Int) +
        (((if (bs.flip t).get t then st.amp ((bs.flip t).set t false) - st.amp ((bs.flip t).set t true)
           else st.amp ((bs.flip t).set t false) + st.amp ((bs.flip t).set t true)).natAbs ^ 2 : Nat) : Int) =
        2 * (((st.amp bs).natAbs ^ 2 : Nat) : Int) + 2 * (((st.amp (bs.flip t)).natAbs ^ 2 : Nat) : Int) := by
      intro bs
      have hget : (bs.flip t).get t = !(bs.get t) := by unfold Bits.flip; rw [Bits.get_set_same]
      have hs0 : (bs.flip t).set t false = bs.set t false := by unfold Bits.flip; rw [Bits.set_set_same]
      have hs1 : (bs.flip t).set t true = bs.set t true := by unfold Bits.flip; rw [Bits.set_set_same]
      rw [hget, hs0, hs1]
      have hsq : ∀ x : Int, ((x.natAbs ^ 2 : Nat) : Int) = x * x := fun x => (int_sq_eq_natAbs_sq x).symm
      simp only [hsq]
      cases hbt : bs.get t with
      | false =>
        have h0 : bs.set t false = bs := by rw [← hbt, Bits.set_get]
        have h1 : bs.set t true = bs.flip t := by unfold Bits.flip; rw [hbt]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, h0, h1]
        have : ∀ a b : Int, (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a) + 2 * (b * b) := by
          intro a b
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have : b * a = a * b := Int.mul_comm b a
          omega
        exact this _ _
      | true =>
        have h1 : bs.set t true = bs := by rw [← hbt, Bits.set_get]
        have h0 : bs.set t false = bs.flip t := by unfold Bits.flip; rw [hbt]; rfl
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, h0, h1]
        have : ∀ a b : Int, (a - b) * (a - b) + (a + b) * (a + b) = 2 * (b * b) + 2 * (a * a) := by
          intro a b
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have : b * a = a * b := Int.mul_comm b a
          omega
        exact this _ _
    have h2L : 2 * sumOverInt m (fun bs =>
          (((if bs.get t then st.amp (bs.set t false) - st.amp (bs.set t true)
             else st.amp (bs.set t false) + st.amp (bs.set t true)).natAbs ^ 2 : Nat) : Int)) =
        sumOverInt m (fun bs =>
          (((if bs.get t then st.amp (bs.set t false) - st.amp (bs.set t true)
             else st.amp (bs.set t false) + st.amp (bs.set t true)).natAbs ^ 2 : Nat) : Int) +
          (((if (bs.flip t).get t then st.amp ((bs.flip t).set t false) - st.amp ((bs.flip t).set t true)
             else st.amp ((bs.flip t).set t false) + st.amp ((bs.flip t).set t true)).natAbs ^ 2 : Nat) : Int)) := by
      rw [sumOverInt_add, sumOverInt_flip t (fun bs => (((if bs.get t then st.amp (bs.set t false) - st.amp (bs.set t true) else st.amp (bs.set t false) + st.amp (bs.set t true)).natAbs ^ 2 : Nat) : Int))]; omega
    have h2R : 2 * (2 * sumOverInt m (fun bs => (((st.amp bs).natAbs ^ 2 : Nat) : Int))) =
        sumOverInt m (fun bs =>
          2 * (((st.amp bs).natAbs ^ 2 : Nat) : Int) + 2 * (((st.amp (bs.flip t)).natAbs ^ 2 : Nat) : Int)) := by
      rw [sumOverInt_add, sumOverInt_mul_left, sumOverInt_mul_left,
          sumOverInt_flip t (fun bs => (((st.amp bs).natAbs ^ 2 : Nat) : Int))]
      omega
    have hEq := sumOverInt_congr hpair
    rw [← h2L, ← h2R] at hEq
    rw [sumOverInt_mul_left]
    change sumOverInt m (fun bs =>
      (((if bs.get t = true then st.amp (bs.set t false) - st.amp (bs.set t true)
         else st.amp (bs.set t false) + st.amp (bs.set t true)).natAbs ^ 2 : Nat) : Int)) =
      2 * sumOverInt m (fun bs => (((st.amp bs).natAbs ^ 2 : Nat) : Int))
    omega

theorem totalWeight_basisState {m : Nat} (s : Bits m) :
    totalWeight (basisState s) = 1 := by
  unfold totalWeight basisState
  have h : (fun bs : Bits m => ((if bs = s then (1 : Int) else 0).natAbs ^ 2)) =
      (fun bs : Bits m => if bs = s then 1 else 0) := by
    funext bs; by_cases hb : bs = s <;> simp [hb]
  rw [h, sumOver_ite_eq]

theorem totalWeight_evalQGates {m : Nat} (gs : List (QGate m)) (st : QState m) :
    totalWeight (evalQGates gs st) * 2 ^ st.hadamards =
    totalWeight st * 2 ^ (evalQGates gs st).hadamards := by
  induction gs generalizing st with
  | nil => simp [evalQGates]
  | cons g rest ih =>
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    have hih := ih (applyQGate g st)
    rw [totalWeight_applyQGate] at hih
    cases g with
    | x t => simpa [applyQGate] using hih
    | cnot c t h => simpa [applyQGate] using hih
    | toffoli c1 c2 t h1 h2 => simpa [applyQGate] using hih
    | h t =>
      simp only [applyQGate, Nat.pow_succ] at hih
      have h1 : totalWeight (evalQGates rest (applyQGate (.h t) st)) * (2 ^ st.hadamards * 2) =
          (2 * totalWeight st) * 2 ^ (evalQGates rest (applyQGate (.h t) st)).hadamards := hih
      have h2 : 2 * (totalWeight (evalQGates rest (applyQGate (.h t) st)) * 2 ^ st.hadamards) =
          2 * (totalWeight st * 2 ^ (evalQGates rest (applyQGate (.h t) st)).hadamards) := by
        calc 2 * (totalWeight (evalQGates rest (applyQGate (.h t) st)) * 2 ^ st.hadamards)
            = totalWeight (evalQGates rest (applyQGate (.h t) st)) * (2 ^ st.hadamards * 2) := by
              rw [Nat.mul_comm 2, Nat.mul_assoc]
          _ = (2 * totalWeight st) * 2 ^ (evalQGates rest (applyQGate (.h t) st)).hadamards := h1
          _ = 2 * (totalWeight st * 2 ^ (evalQGates rest (applyQGate (.h t) st)).hadamards) := by
              rw [Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left (by decide) h2

theorem totalWeight_runQuantum {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    totalWeight (runQuantum c x) = 2 ^ (runQuantum c x).hadamards := by
  have h := totalWeight_evalQGates c.gates (basisState (x.padZeros c.ancillas))
  rw [totalWeight_basisState] at h
  simpa [runQuantum, basisState] using h

/-! ## 2. Canonical Matchgate Operations (`MatchgateOp`) & Exact Evolution for `mgX, mgZ, mgGHH, mgFSWAP` -/

/-- Swap two indices `u, v : Fin m`. -/
def swap2 {m : Nat} (u v x : Fin m) : Fin m :=
  if x = u then v else if x = v then u else x

theorem swap2_invol {m : Nat} (u v x : Fin m) : swap2 u v (swap2 u v x) = x := by
  unfold swap2
  by_cases hu : x = u
  · subst hu; by_cases huv : x = v <;> simp [huv]
  · by_cases hv : x = v
    · subst hv; simp [hu]
    · simp [hu, hv]

/-- Helper for `Fin m` inequality from `Nat` inequality. -/
theorem finNe {m : Nat} {i j : Nat} (hi : i < m) (hj : j < m) (h : i ≠ j) :
    (⟨i, hi⟩ : Fin m) ≠ ⟨j, hj⟩ :=
  fun heq => h (congrArg Fin.val heq)

/-- Lift a 5-qubit gate to 5 distinct wires `(w0, w1, w2, w3, w4)` in `Fin m`. -/
def liftGate5 {m : Nat} (w : Fin 5 → Fin m)
    (hinj : ∀ i j : Fin 5, i ≠ j → w i ≠ w j) : QGate 5 → QGate m
  | .x t => .x (w t)
  | .cnot c t h => .cnot (w c) (w t) (hinj c t h)
  | .toffoli c1 c2 t h1 h2 => .toffoli (w c1) (w c2) (w t) (hinj c1 t h1) (hinj c2 t h2)
  | .h t => .h (w t)

/-- Exact 5-qubit gate list for `P_all` (22 gates, 0 Hadamards) on data wires `0..3` and ancilla `4`. -/
def pAllGates5 : List (QGate 5) :=
  [ .cnot ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  , .cnot ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
  , .x ⟨1, by decide⟩
  , .toffoli ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide)
  , .x ⟨1, by decide⟩
  , .cnot ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  , .toffoli ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
  , .cnot ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  , .x ⟨1, by decide⟩
  , .toffoli ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide)
  , .x ⟨1, by decide⟩
  , .cnot ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  , .cnot ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  , .x ⟨2, by decide⟩
  , .toffoli ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide)
  , .x ⟨2, by decide⟩
  , .cnot ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)
  , .x ⟨2, by decide⟩
  , .toffoli ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide)
  , .x ⟨2, by decide⟩
  , .cnot ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  , .cnot ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) ]

/-- Exact 5-qubit gate list for `CH02` (22 gates, 4 Hadamards) on data wires `0..3` and ancilla `4`. -/
def ch02Gates5 : List (QGate 5) :=
  [ .cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  , .h ⟨0, by decide⟩
  , .x ⟨1, by decide⟩
  , .x ⟨3, by decide⟩
  , .toffoli ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide)
  , .x ⟨1, by decide⟩
  , .x ⟨3, by decide⟩
  , .x ⟨4, by decide⟩
  , .cnot ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  , .toffoli ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
  , .cnot ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  , .h ⟨2, by decide⟩
  , .toffoli ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
  , .h ⟨2, by decide⟩
  , .x ⟨4, by decide⟩
  , .x ⟨1, by decide⟩
  , .x ⟨3, by decide⟩
  , .toffoli ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide)
  , .x ⟨1, by decide⟩
  , .x ⟨3, by decide⟩
  , .h ⟨0, by decide⟩
  , .cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) ]

/-- Exact 5-qubit gate list for `S` (27 gates, 6 Hadamards) on data wires `0..3` and ancilla `4`. -/
def sGates5 : List (QGate 5) :=
  [ .h ⟨3, by decide⟩
  , .x ⟨3, by decide⟩
  , .cnot ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
  , .cnot ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  , .toffoli ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)
  , .cnot ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
  , .toffoli ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)
  , .h ⟨3, by decide⟩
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
  , .toffoli ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide)
  , .x ⟨3, by decide⟩
  , .cnot ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)
  , .x ⟨3, by decide⟩
  , .toffoli ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide)
  , .x ⟨3, by decide⟩
  , .cnot ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  , .cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) ]

/-- Exact 115-gate 5-qubit circuit implementing the non-Clifford fermionic Gaussian Householder
    unitary `U = (v · A)(v · B)` on wires `0..3` using clean scratch ancilla `4`. -/
def house4Gates5 : List (QGate 5) :=
  pAllGates5 ++ ch02Gates5 ++ sGates5 ++ ch02Gates5 ++ pAllGates5.reverse

/-- Wire embedding for `mgHouse4 j` on `(j, j+1, j+2, j+3; m-1)` with `j + 4 < m`. -/
def house4Wires {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m) : Fin 5 → Fin m
  | ⟨0, _⟩ => j
  | ⟨1, _⟩ => ⟨j.val + 1, by omega⟩
  | ⟨2, _⟩ => ⟨j.val + 2, by omega⟩
  | ⟨3, _⟩ => ⟨j.val + 3, by omega⟩
  | ⟨4, _⟩ => ⟨0, by omega⟩

theorem house4Wires_inj {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m) :
    ∀ a b : Fin 5, a ≠ b → house4Wires j hj a ≠ house4Wires j hj b := by
  intro ⟨av, ha⟩ ⟨bv, hb⟩ hab heq
  apply hab
  have hval := congrArg Fin.val heq
  have hval_eq : av = bv := by
    match av, bv with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 2 | 1, 3 | 1, 4
    | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 4
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 => simp only [house4Wires] at hval; omega
  subst hval_eq; rfl

/-- Lifted 115-gate `mgHouse4` circuit on wires `(j, j+1, j+2, j+3)` with scratch ancilla `m - 1`. -/
def house4Gates {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m) : List (QGate m) :=
  house4Gates5.map (liftGate5 (house4Wires j hj) (house4Wires_inj j hj))

/-- Canonical matchgate / free-fermion operation repertoire on `m` qubits. -/
inductive MatchgateOp (m : Nat) where
  | mgX (j : Fin m)
  | mgZ (j : Fin m)
  | mgGHH (j : Fin m) (hj : j.val + 1 < m)
  | mgFSWAP (j : Fin m) (hj : j.val + 1 < m)
  | mgHouse4 (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)

/-- Exact `PvsBQP.QGate` expansion of each `MatchgateOp`. -/
def opGates {m : Nat} : MatchgateOp m → List (QGate m)
  | .mgX j => [.x j]
  | .mgZ j => [.h j, .x j, .h j]
  | .mgGHH j hj =>
    let j1 : Fin m := ⟨j.val + 1, hj⟩
    [.cnot j j1 (finNe j.isLt hj (by omega)), .h j, .cnot j j1 (finNe j.isLt hj (by omega))]
  | .mgFSWAP j hj =>
    let j1 : Fin m := ⟨j.val + 1, hj⟩
    let hne : j ≠ j1 := finNe j.isLt hj (by omega)
    let hne' : j1 ≠ j := Ne.symm hne
    [.cnot j j1 hne, .cnot j1 j hne', .cnot j j1 hne, .h j1, .cnot j j1 hne, .h j1]
  | .mgHouse4 j hj => house4Gates j hj

/-- Number of Hadamard gates in `opGates op`. -/
def opHCount {m : Nat} : MatchgateOp m → Nat
  | .mgX _ => 0
  | .mgZ _ => 2
  | .mgGHH _ _ => 1
  | .mgFSWAP _ _ => 2
  | .mgHouse4 _ _ => 14

/-- Number of `mgHouse4` scale increments (`0` or `1`). -/
def opIsHouse4 {m : Nat} : MatchgateOp m → Nat
  | .mgHouse4 _ _ => 1
  | _ => 0

/-- Left pass of `mgHouse4`: `L(a, b) = (2P · M)(a, b)`. -/
def house4Left {m : Nat} (j : Fin m) (hj : j.val + 3 < m)
    (M : Fin m → Fin m → Int) (a b : Fin m) : Int :=
  if j.val ≤ a.val ∧ a.val ≤ j.val + 3 then
    2 * M a b - (M j b + M ⟨j.val + 1, by omega⟩ b + M ⟨j.val + 2, by omega⟩ b + M ⟨j.val + 3, by omega⟩ b)
  else
    2 * M a b

/-- Right pass of `mgHouse4`: `M'(a, b) = (L · 2Pᵀ)(a, b)`. -/
def house4Right {m : Nat} (j : Fin m) (hj : j.val + 3 < m)
    (L : Fin m → Fin m → Int) (a b : Fin m) : Int :=
  if j.val ≤ b.val ∧ b.val ≤ j.val + 3 then
    2 * L a b - (L a j + L a ⟨j.val + 1, by omega⟩ + L a ⟨j.val + 2, by omega⟩ + L a ⟨j.val + 3, by omega⟩)
  else
    2 * L a b

/-- Exact integer covariance-matrix update for a single `MatchgateOp`. -/
def stepCovMat {m : Nat} (op : MatchgateOp m) (M : Fin m → Fin m → Int) (a b : Fin m) : Int :=
  match op with
  | .mgX j =>
    (if j.val < a.val then -1 else 1) * (if j.val ≤ b.val then -1 else 1) * M a b
  | .mgZ j =>
    (if a = j then -1 else 1) * (if b = j then -1 else 1) * M a b
  | .mgGHH j hj =>
    let j1 : Fin m := ⟨j.val + 1, hj⟩
    (if b = j then -1 else 1) * M (swap2 j j1 a) b
  | .mgFSWAP j hj =>
    let j1 : Fin m := ⟨j.val + 1, hj⟩
    M (swap2 j j1 a) (swap2 j j1 b)
  | .mgHouse4 j hj =>
    house4Right j (by omega) (house4Left j (by omega) M) a b

/-! ### Exact evolution theorems for `mgX`, `mgZ`, `mgGHH`, `mgFSWAP` -/

private theorem flip_comm {m : Nat} (i j : Fin m) (bs : Bits m) :
    (bs.flip i).flip j = (bs.flip j).flip i := by
  by_cases h : i = j
  · subst h; rfl
  · have hcomm : ∀ {m : Nat} {i j : Fin m}, i ≠ j → ∀ (s : Bits m) (v w : Bool),
        (s.set j v).set i w = (s.set i w).set j v := by
      intro m'
      induction m' with
      | zero => intro i; exact Fin.elim0 i
      | succ m' ih =>
        intro i j hne s v w
        cases s with
        | cons b rest =>
          cases i with | mk ii hi =>
          cases j with | mk jj hj =>
          cases ii with
          | zero => cases jj with | zero => exact absurd rfl hne | succ _ => rfl
          | succ ii' =>
            cases jj with
            | zero => rfl
            | succ jj' =>
              simp only [Bits.set]; congr 1; exact ih (fun h => hne (by cases h; rfl)) rest v w
    unfold Bits.flip
    rw [Bits.get_set_ne _ (Ne.symm h), Bits.get_set_ne _ h, hcomm (Ne.symm h)]

theorem covMat_mgX {m : Nat} (j : Fin m) (st : QState m) (a b : Fin m) :
    covMat (evalQGates (opGates (.mgX j)) st) a b = stepCovMat (.mgX j) (covMat st) a b := by
  simp only [opGates, evalQGates, List.foldl_cons, List.foldl_nil, stepCovMat]
  unfold covMat
  rw [← sumOverInt_flip j, ← sumOverInt_mul_left]
  apply sumOverInt_congr
  intro bs
  unfold applyA applyB applyQGate
  simp only [flip_comm _ j, Bits.flip_flip, jwSign_flip _ j]
  have hgb : (bs.flip j).get b = if b = j then !(bs.get b) else bs.get b := by
    by_cases h : b = j
    · subst h; simp only [↓reduceIte]; unfold Bits.flip; rw [Bits.get_set_same]
    · simp only [h, ↓reduceIte]; unfold Bits.flip; exact Bits.get_set_ne bs (Ne.symm h) _
  rw [hgb]
  by_cases ha : j.val < a.val <;> by_cases hb : j.val < b.val <;> by_cases hbj : b = j
  · subst hbj; omega
  · have hble : j.val ≤ b.val := Nat.le_of_lt hb
    simp [ha, hb, hbj, hble, Int.neg_mul, Int.mul_neg]
  · subst hbj; cases bs.get b <;> simp [ha, hb, Int.neg_mul, Int.mul_neg]
  · have hble : ¬ (j.val ≤ b.val) := by intro h; apply hbj; apply Fin.ext; omega
    simp [ha, hb, hbj, hble, Int.neg_mul]
  · subst hbj; omega
  · have hble : j.val ≤ b.val := Nat.le_of_lt hb
    simp [ha, hb, hbj, hble, Int.neg_mul, Int.mul_neg]
  · subst hbj; cases bs.get b <;> simp [ha, hb, Int.neg_mul, Int.mul_neg]
  · have hble : ¬ (j.val ≤ b.val) := by intro h; apply hbj; apply Fin.ext; omega
    simp [ha, hb, hbj, hble]

theorem evalQGates_mgZ_amp {m : Nat} (j : Fin m) (st : QState m) (bs : Bits m) :
    (evalQGates (opGates (.mgZ j)) st).amp bs =
      2 * (if bs.get j then -1 else 1) * st.amp bs := by
  simp only [opGates, evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]
  have hff0 : (bs.flip j).set j false = bs.set j false := by unfold Bits.flip; rw [Bits.set_set_same]
  have hff1 : (bs.flip j).set j true = bs.set j true := by unfold Bits.flip; rw [Bits.set_set_same]
  have hf0 : (bs.set j false).flip j = bs.set j true := by
    unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same]; rfl
  have hf1 : (bs.set j true).flip j = bs.set j false := by
    unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same]; rfl
  have hfg : (bs.flip j).get j = !(bs.get j) := by unfold Bits.flip; rw [Bits.get_set_same]
  cases hbj : bs.get j with
  | false =>
    have hb0 : bs.set j false = bs := by rw [← hbj, Bits.set_get]
    simp only [hbj, Bool.false_eq_true, ↓reduceIte, hf1, hff0, hff1, hfg, Bool.not_false, hb0]
    omega
  | true =>
    have hb1 : bs.set j true = bs := by rw [← hbj, Bits.set_get]
    simp only [hbj, ↓reduceIte, hf0, hff0, hff1, hfg, Bool.not_true, Bool.false_eq_true, hb1]
    omega

theorem covMat_mgZ {m : Nat} (j : Fin m) (st : QState m) (a b : Fin m) :
    covMat (evalQGates (opGates (.mgZ j)) st) a b = 4 * stepCovMat (.mgZ j) (covMat st) a b := by
  simp only [stepCovMat]
  unfold covMat
  rw [← sumOverInt_mul_left, ← sumOverInt_mul_left]
  apply sumOverInt_congr
  intro bs
  unfold applyA applyB
  rw [evalQGates_mgZ_amp, evalQGates_mgZ_amp]
  have hga : (bs.flip a).get j = if a = j then !(bs.get j) else bs.get j := by
    by_cases h : a = j
    · subst h; simp only [↓reduceIte]; unfold Bits.flip; rw [Bits.get_set_same]
    · simp only [h, ↓reduceIte]; unfold Bits.flip; exact Bits.get_set_ne bs h _
  have hgb : (bs.flip b).get j = if b = j then !(bs.get j) else bs.get j := by
    by_cases h : b = j
    · subst h; simp only [↓reduceIte]; unfold Bits.flip; rw [Bits.get_set_same]
    · simp only [h, ↓reduceIte]; unfold Bits.flip; exact Bits.get_set_ne bs h _
  rw [hga, hgb]
  have hscale : ∀ (s1 s2 x y : Int), (x * (2 * s1 * y)) = 2 * s1 * (x * y) := by
    intro s1 s2 x y; rw [Int.mul_left_comm, Int.mul_assoc]
  have hmul : ∀ (s1 s2 u v : Int), (2 * s1 * u) * (2 * s2 * v) = 4 * (s1 * s2 * (u * v)) := by
    intro s1 s2 u v
    calc (2 * s1 * u) * (2 * s2 * v)
        = (2 * 2) * (s1 * s2 * (u * v)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = 4 * (s1 * s2 * (u * v)) := rfl
  have hrewrite :
      (jwSign a bs * (2 * (if (if a = j then !bs.get j else bs.get j) then -1 else 1) * st.amp (bs.flip a))) *
      (jwSign b bs * (if bs.get b then 1 else -1) *
        (2 * (if (if b = j then !bs.get j else bs.get j) then -1 else 1) * st.amp (bs.flip b))) =
      4 * ((if (if a = j then !bs.get j else bs.get j) then (-1 : Int) else 1) *
           (if (if b = j then !bs.get j else bs.get j) then (-1 : Int) else 1) *
           ((jwSign a bs * st.amp (bs.flip a)) * (jwSign b bs * (if bs.get b then 1 else -1) * st.amp (bs.flip b)))) := by
    rw [hscale _ 0, hscale _ 0, hmul]
  rw [hrewrite]
  by_cases ha : a = j <;> by_cases hb : b = j <;> cases bs.get j <;> simp [ha, hb]

/-! ### Unitarity of `innerInt` under `evalVec` -/

/-- Exact integer inner product on `Bits m → Int`. -/
def innerInt {m : Nat} (f g : Bits m → Int) : Int :=
  sumOverInt m (fun bs => f bs * g bs)

/-- Linear action of a gate list on an amplitude function `Bits m → Int`. -/
def evalVec {m : Nat} (gs : List (QGate m)) (f : Bits m → Int) : Bits m → Int :=
  (evalQGates gs { amp := f, hadamards := 0 }).amp

theorem evalVec_eq_amp {m : Nat} (gs : List (QGate m)) (st : QState m) :
    (evalQGates gs st).amp = evalVec gs st.amp := by
  have h : ∀ (gs : List (QGate m)) (s1 s2 : QState m),
      s1.amp = s2.amp → (evalQGates gs s1).amp = (evalQGates gs s2).amp := by
    intro gs
    induction gs with
    | nil => intro s1 s2 h; exact h
    | cons g rest ih =>
      intro s1 s2 h
      apply ih
      cases g <;> simp [applyQGate, h]
  exact h gs st { amp := st.amp, hadamards := 0 } rfl

theorem evalVec_add {m : Nat} (gs : List (QGate m)) (f g : Bits m → Int) (bs : Bits m) :
    evalVec gs (fun s => f s + g s) bs = evalVec gs f bs + evalVec gs g bs := by
  have hstep : ∀ (q : QGate m) (f g : Bits m → Int) (bs : Bits m),
      (applyQGate q { amp := fun s => f s + g s, hadamards := 0 }).amp bs =
      (applyQGate q { amp := f, hadamards := 0 }).amp bs +
      (applyQGate q { amp := g, hadamards := 0 }).amp bs := by
    intro q f g bs
    cases q with
    | x t => rfl
    | cnot c t _ => simp only [applyQGate]; cases bs.get c <;> rfl
    | toffoli c1 c2 t _ _ => simp only [applyQGate]; cases bs.get c1 <;> cases bs.get c2 <;> rfl
    | h t => simp only [applyQGate]; cases bs.get t <;> simp <;> omega
  induction gs generalizing f g with
  | nil => rfl
  | cons q rest ih =>
    change (evalQGates rest (applyQGate q { amp := fun s => f s + g s, hadamards := 0 })).amp bs =
      (evalQGates rest (applyQGate q { amp := f, hadamards := 0 })).amp bs +
      (evalQGates rest (applyQGate q { amp := g, hadamards := 0 })).amp bs
    rw [evalVec_eq_amp rest, evalVec_eq_amp rest, evalVec_eq_amp rest]
    have hfun : (applyQGate q { amp := fun s => f s + g s, hadamards := 0 }).amp =
        fun s => (applyQGate q { amp := f, hadamards := 0 }).amp s +
                 (applyQGate q { amp := g, hadamards := 0 }).amp s :=
      funext (hstep q f g)
    rw [hfun]
    exact ih _ _

theorem evalVec_sub {m : Nat} (gs : List (QGate m)) (f g : Bits m → Int) (bs : Bits m) :
    evalVec gs (fun s => f s - g s) bs = evalVec gs f bs - evalVec gs g bs := by
  have hstep : ∀ (q : QGate m) (f g : Bits m → Int) (bs : Bits m),
      (applyQGate q { amp := fun s => f s - g s, hadamards := 0 }).amp bs =
      (applyQGate q { amp := f, hadamards := 0 }).amp bs -
      (applyQGate q { amp := g, hadamards := 0 }).amp bs := by
    intro q f g bs
    cases q with
    | x t => rfl
    | cnot c t _ => simp only [applyQGate]; cases bs.get c <;> rfl
    | toffoli c1 c2 t _ _ => simp only [applyQGate]; cases bs.get c1 <;> cases bs.get c2 <;> rfl
    | h t => simp only [applyQGate]; cases bs.get t <;> simp <;> omega
  induction gs generalizing f g with
  | nil => rfl
  | cons q rest ih =>
    change (evalQGates rest (applyQGate q { amp := fun s => f s - g s, hadamards := 0 })).amp bs =
      (evalQGates rest (applyQGate q { amp := f, hadamards := 0 })).amp bs -
      (evalQGates rest (applyQGate q { amp := g, hadamards := 0 })).amp bs
    rw [evalVec_eq_amp rest, evalVec_eq_amp rest, evalVec_eq_amp rest]
    have hfun : (applyQGate q { amp := fun s => f s - g s, hadamards := 0 }).amp =
        fun s => (applyQGate q { amp := f, hadamards := 0 }).amp s -
                 (applyQGate q { amp := g, hadamards := 0 }).amp s :=
      funext (hstep q f g)
    rw [hfun]
    exact ih _ _

theorem evalVec_smul {m : Nat} (gs : List (QGate m)) (c : Int) (f : Bits m → Int) (bs : Bits m) :
    evalVec gs (fun s => c * f s) bs = c * evalVec gs f bs := by
  have hstep : ∀ (q : QGate m) (f : Bits m → Int) (bs : Bits m),
      (applyQGate q { amp := fun s => c * f s, hadamards := 0 }).amp bs =
      c * (applyQGate q { amp := f, hadamards := 0 }).amp bs := by
    intro q f bs
    cases q with
    | x t => rfl
    | cnot c' t _ => simp only [applyQGate]; cases bs.get c' <;> rfl
    | toffoli c1 c2 t _ _ => simp only [applyQGate]; cases bs.get c1 <;> cases bs.get c2 <;> rfl
    | h t => simp only [applyQGate]; cases bs.get t <;> simp [Int.mul_add, Int.mul_sub]
  induction gs generalizing f with
  | nil => rfl
  | cons q rest ih =>
    change (evalQGates rest (applyQGate q { amp := fun s => c * f s, hadamards := 0 })).amp bs =
      c * (evalQGates rest (applyQGate q { amp := f, hadamards := 0 })).amp bs
    rw [evalVec_eq_amp rest, evalVec_eq_amp rest]
    have hfun : (applyQGate q { amp := fun s => c * f s, hadamards := 0 }).amp =
        fun s => c * (applyQGate q { amp := f, hadamards := 0 }).amp s :=
      funext (hstep q f)
    rw [hfun]
    exact ih _

theorem innerInt_applyQGate {m : Nat} (q : QGate m) (f g : Bits m → Int) :
    innerInt (applyQGate q { amp := f, hadamards := 0 }).amp
             (applyQGate q { amp := g, hadamards := 0 }).amp =
    (match q with | .h _ => 2 | _ => 1) * innerInt f g := by
  unfold innerInt
  cases q with
  | x t =>
    simp only [applyQGate, Int.one_mul]
    exact sumOverInt_flip t (fun bs => f bs * g bs)
  | cnot c t hct =>
    simp only [applyQGate, Int.one_mul]
    have hEq : (fun bs : Bits m =>
        (if bs.get c then f (bs.flip t) else f bs) * (if bs.get c then g (bs.flip t) else g bs)) =
        (fun bs : Bits m => f (bitsCNOT c t bs) * g (bitsCNOT c t bs)) := by
      funext bs; unfold bitsCNOT; cases bs.get c <;> rfl
    rw [hEq]
    exact sumOverInt_cnot hct (fun bs => f bs * g bs)
  | toffoli c1 c2 t h1 h2 =>
    simp only [applyQGate, Int.one_mul]
    have hpair : ∀ bs : Bits m,
        (if bs.get c1 && bs.get c2 then f (bs.flip t) else f bs) *
        (if bs.get c1 && bs.get c2 then g (bs.flip t) else g bs) +
        (if (bs.flip t).get c1 && (bs.flip t).get c2 then f ((bs.flip t).flip t) else f (bs.flip t)) *
        (if (bs.flip t).get c1 && (bs.flip t).get c2 then g ((bs.flip t).flip t) else g (bs.flip t)) =
        f bs * g bs + f (bs.flip t) * g (bs.flip t) := by
      intro bs
      have g1 : (bs.flip t).get c1 = bs.get c1 := by unfold Bits.flip; exact Bits.get_set_ne bs (Ne.symm h1) _
      have g2 : (bs.flip t).get c2 = bs.get c2 := by unfold Bits.flip; exact Bits.get_set_ne bs (Ne.symm h2) _
      rw [g1, g2, Bits.flip_flip]
      cases bs.get c1 <;> cases bs.get c2 <;> simp <;> omega
    have hL : 2 * sumOverInt m (fun bs =>
        (if bs.get c1 && bs.get c2 then f (bs.flip t) else f bs) *
        (if bs.get c1 && bs.get c2 then g (bs.flip t) else g bs)) =
      sumOverInt m (fun bs =>
        (if bs.get c1 && bs.get c2 then f (bs.flip t) else f bs) *
        (if bs.get c1 && bs.get c2 then g (bs.flip t) else g bs) +
        (if (bs.flip t).get c1 && (bs.flip t).get c2 then f ((bs.flip t).flip t) else f (bs.flip t)) *
        (if (bs.flip t).get c1 && (bs.flip t).get c2 then g ((bs.flip t).flip t) else g (bs.flip t))) := by
      rw [sumOverInt_add, sumOverInt_flip t (fun bs =>
        (if bs.get c1 && bs.get c2 then f (bs.flip t) else f bs) *
        (if bs.get c1 && bs.get c2 then g (bs.flip t) else g bs))]
      omega
    have hR : 2 * sumOverInt m (fun bs => f bs * g bs) =
        sumOverInt m (fun bs => f bs * g bs + f (bs.flip t) * g (bs.flip t)) := by
      rw [sumOverInt_add, sumOverInt_flip t (fun bs => f bs * g bs)]; omega
    have hEq := sumOverInt_congr hpair
    rw [← hL, ← hR] at hEq
    omega
  | h t =>
    simp only [applyQGate]
    have hpair : ∀ bs : Bits m,
        (if bs.get t then f (bs.set t false) - f (bs.set t true) else f (bs.set t false) + f (bs.set t true)) *
        (if bs.get t then g (bs.set t false) - g (bs.set t true) else g (bs.set t false) + g (bs.set t true)) +
        (if (bs.flip t).get t then f ((bs.flip t).set t false) - f ((bs.flip t).set t true) else f ((bs.flip t).set t false) + f ((bs.flip t).set t true)) *
        (if (bs.flip t).get t then g ((bs.flip t).set t false) - g ((bs.flip t).set t true) else g ((bs.flip t).set t false) + g ((bs.flip t).set t true)) =
        2 * (f bs * g bs) + 2 * (f (bs.flip t) * g (bs.flip t)) := by
      intro bs
      have hget : (bs.flip t).get t = !(bs.get t) := by unfold Bits.flip; rw [Bits.get_set_same]
      have hs0 : (bs.flip t).set t false = bs.set t false := by unfold Bits.flip; rw [Bits.set_set_same]
      have hs1 : (bs.flip t).set t true = bs.set t true := by unfold Bits.flip; rw [Bits.set_set_same]
      rw [hget, hs0, hs1]
      cases hbt : bs.get t with
      | false =>
        have h0 : bs.set t false = bs := by rw [← hbt, Bits.set_get]
        have h1 : bs.set t true = bs.flip t := by unfold Bits.flip; rw [hbt]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, h0, h1]
        have : ∀ a b c d : Int, (a + b) * (c + d) + (a - b) * (c - d) = 2 * (a * c) + 2 * (b * d) := by
          intro a b c d
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        exact this _ _ _ _
      | true =>
        have h1 : bs.set t true = bs := by rw [← hbt, Bits.set_get]
        have h0 : bs.set t false = bs.flip t := by unfold Bits.flip; rw [hbt]; rfl
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, h0, h1]
        have : ∀ a b c d : Int, (a - b) * (c - d) + (a + b) * (c + d) = 2 * (b * d) + 2 * (a * c) := by
          intro a b c d
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        exact this _ _ _ _
    have hL : 2 * sumOverInt m (fun bs =>
        (if bs.get t then f (bs.set t false) - f (bs.set t true) else f (bs.set t false) + f (bs.set t true)) *
        (if bs.get t then g (bs.set t false) - g (bs.set t true) else g (bs.set t false) + g (bs.set t true))) =
      sumOverInt m (fun bs =>
        (if bs.get t then f (bs.set t false) - f (bs.set t true) else f (bs.set t false) + f (bs.set t true)) *
        (if bs.get t then g (bs.set t false) - g (bs.set t true) else g (bs.set t false) + g (bs.set t true)) +
        (if (bs.flip t).get t then f ((bs.flip t).set t false) - f ((bs.flip t).set t true) else f ((bs.flip t).set t false) + f ((bs.flip t).set t true)) *
        (if (bs.flip t).get t then g ((bs.flip t).set t false) - g ((bs.flip t).set t true) else g ((bs.flip t).set t false) + g ((bs.flip t).set t true))) := by
      rw [sumOverInt_add, sumOverInt_flip t (fun bs =>
        (if bs.get t then f (bs.set t false) - f (bs.set t true) else f (bs.set t false) + f (bs.set t true)) *
        (if bs.get t then g (bs.set t false) - g (bs.set t true) else g (bs.set t false) + g (bs.set t true)))]
      omega
    have hR : 2 * (2 * sumOverInt m (fun bs => f bs * g bs)) =
        sumOverInt m (fun bs => 2 * (f bs * g bs) + 2 * (f (bs.flip t) * g (bs.flip t))) := by
      rw [sumOverInt_add, sumOverInt_mul_left, sumOverInt_mul_left,
          sumOverInt_flip t (fun bs => f bs * g bs)]
      omega
    have hEq := sumOverInt_congr hpair
    rw [← hL, ← hR] at hEq
    omega

theorem innerInt_evalVec {m : Nat} (gs : List (QGate m)) (f g : Bits m → Int) :
    innerInt (evalVec gs f) (evalVec gs g) = ((2 ^ hCount gs : Nat) : Int) * innerInt f g := by
  induction gs generalizing f g with
  | nil => simp [evalVec, evalQGates, hCount]
  | cons q rest ih =>
    change innerInt (evalQGates rest (applyQGate q { amp := f, hadamards := 0 })).amp
                    (evalQGates rest (applyQGate q { amp := g, hadamards := 0 })).amp = _
    rw [evalVec_eq_amp rest, evalVec_eq_amp rest, ih, innerInt_applyQGate]
    cases q with
    | x _ | cnot _ _ _ | toffoli _ _ _ _ _ => simp [hCount]
    | h _ =>
      simp only [hCount, Nat.pow_succ, Int.natCast_mul]
      rw [Int.mul_assoc]; rfl

/-! ### Exact evolution for `mgGHH` and `mgFSWAP` via `innerInt_evalVec` -/

private theorem bits_set_comm {m : Nat} {u w : Fin m} (huw : u ≠ w)
    (x : Bits m) (a b : Bool) : (x.set u a).set w b = (x.set w b).set u a := by
  induction x with
  | nil => exact Fin.elim0 u
  | cons hd tl ih =>
    cases u with | mk ui hui =>
    cases w with | mk wi hwi =>
    cases ui with
    | zero => cases wi with | zero => exact absurd rfl huw | succ _ => rfl
    | succ ui' =>
      cases wi with
      | zero => rfl
      | succ wi' =>
        simp only [Bits.set]; congr 1
        exact ih (fun h => huw (by cases h; rfl))

private theorem jwSign_succ {m : Nat} (j : Fin m) (hj : j.val + 1 < m) (bs : Bits m) :
    jwSign ⟨j.val + 1, hj⟩ bs = (if bs.get j then -1 else 1) * jwSign j bs := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases bs with
    | cons b rest =>
      cases j with
      | mk ji hji =>
        cases ji with
        | zero =>
          cases rest with
          | nil => omega
          | cons b' rest' => cases b <;> rfl
        | succ k =>
          simp only [jwSign, Bits.get]
          have hih := ih ⟨k, Nat.lt_of_succ_lt_succ hji⟩ (Nat.lt_of_succ_lt_succ hj) rest
          rw [hih, Int.mul_left_comm]

theorem evalQGates_mgGHH_amp {m : Nat} (j : Fin m) (hj : j.val + 1 < m)
    (st : QState m) (bs : Bits m) :
    (evalQGates (opGates (.mgGHH j hj)) st).amp bs =
      if bs.get j then
        st.amp ((bs.flip j).flip ⟨j.val + 1, hj⟩) - st.amp bs
      else
        st.amp bs + st.amp ((bs.flip j).flip ⟨j.val + 1, hj⟩) := by
  let j1 : Fin m := ⟨j.val + 1, hj⟩
  have hne : j ≠ j1 := finNe j.isLt hj (by omega)
  simp only [opGates, evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]
  have hgj1 : (bs.flip j1).get j = bs.get j := by
    unfold Bits.flip; exact Bits.get_set_ne bs (Ne.symm hne) _
  have hset_flip : ∀ (s : Bits m) (v : Bool), (s.flip j1).set j v = (s.set j v).flip j1 := by
    intro s v
    unfold Bits.flip
    rw [Bits.get_set_ne s hne]
    exact bits_set_comm (Ne.symm hne) s _ v
  cases hbj : bs.get j with
  | false =>
    have hb0 : bs.set j false = bs := by rw [← hbj, Bits.set_get]
    have hb1 : bs.set j true = bs.flip j := by unfold Bits.flip; rw [hbj]; rfl
    have hgf : (bs.flip j).get j = true := by unfold Bits.flip; rw [Bits.get_set_same, hbj]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hb0, hb1, hbj, hgf]
  | true =>
    have hb1 : bs.set j true = bs := by rw [← hbj, Bits.set_get]
    have hb0 : bs.set j false = bs.flip j := by unfold Bits.flip; rw [hbj]; rfl
    have hgf : ((bs.flip j).flip ⟨j.val + 1, hj⟩).get j = false := by
      unfold Bits.flip; rw [Bits.get_set_ne _ (Ne.symm hne), Bits.get_set_same, hbj]; rfl
    have hgt : (bs.flip ⟨j.val + 1, hj⟩).get j = true := by rw [hgj1, hbj]
    have hsf0 : (bs.flip ⟨j.val + 1, hj⟩).set j false = (bs.set j false).flip ⟨j.val + 1, hj⟩ := hset_flip bs false
    have hsf1 : (bs.flip ⟨j.val + 1, hj⟩).set j true = (bs.set j true).flip ⟨j.val + 1, hj⟩ := hset_flip bs true
    simp only [↓reduceIte, hgt, hsf0, hsf1, hb0, hb1, hgf, Bool.false_eq_true, Bits.flip_flip]

theorem covMat_mgGHH {m : Nat} (j : Fin m) (hj : j.val + 1 < m)
    (st : QState m) (a b : Fin m) :
    covMat (evalQGates (opGates (.mgGHH j hj)) st) a b =
      2 * stepCovMat (.mgGHH j hj) (covMat st) a b := by
  let j1 : Fin m := ⟨j.val + 1, hj⟩
  have hne : j ≠ j1 := finNe j.isLt hj (by omega)
  let gs := opGates (.mgGHH j hj)
  have hA : applyA a (evalQGates gs st) = evalVec gs (applyA (swap2 j j1 a) st) := by
    funext bs
    unfold applyA evalVec
    rw [evalQGates_mgGHH_amp, evalQGates_mgGHH_amp]; dsimp only
    have hff_jw : ∀ (k : Fin m) (s : Bits m),
        jwSign k ((s.flip j).flip j1) = if k = j1 then -jwSign k s else jwSign k s := by
      intro k s; rw [jwSign_flip, jwSign_flip]
      by_cases hk1 : j1.val < k.val
      · have hk0 : j.val < k.val := by dsimp [j1] at hk1; omega
        have hne1 : k ≠ j1 := fun h => by subst h; omega
        simp [hk0, hk1, hne1, Int.neg_neg]
      · by_cases hk0 : j.val < k.val
        · have heq1 : k = j1 := by apply Fin.ext; dsimp [j1] at hk1 ⊢; omega
          subst heq1
          simp only [hk0, hk1, ↓reduceIte]
        · have hne1 : k ≠ j1 := fun h => by subst h; dsimp [j1] at hk0; omega
          simp only [hk0, hk1, hne1, ↓reduceIte]
    by_cases haj : a = j
    · subst haj
      have hsw : swap2 a j1 a = j1 := by simp [swap2]
      rw [hsw, jwSign_succ a hj bs]
      have hgj : (bs.flip a).get a = !(bs.get a) := by unfold Bits.flip; rw [Bits.get_set_same]
      have hff : ((bs.flip a).flip a).flip j1 = bs.flip j1 := by rw [Bits.flip_flip]
      have hff2 : ((bs.flip a).flip j1).flip j1 = bs.flip a := by rw [Bits.flip_flip]
      change jwSign a bs * (if (bs.flip a).get a then st.amp (((bs.flip a).flip a).flip j1) - st.amp (bs.flip a)
        else st.amp (bs.flip a) + st.amp (((bs.flip a).flip a).flip j1)) =
        if bs.get a then jwSign j1 ((bs.flip a).flip j1) * st.amp (((bs.flip a).flip j1).flip j1) -
          (if bs.get a then -1 else 1) * jwSign a bs * st.amp (bs.flip j1)
        else (if bs.get a then -1 else 1) * jwSign a bs * st.amp (bs.flip j1) +
          jwSign j1 ((bs.flip a).flip j1) * st.amp (((bs.flip a).flip j1).flip j1)
      rw [hgj, hff, hff2, hff_jw j1 bs]
      have hjw : jwSign j1 bs = (if bs.get a then -1 else 1) * jwSign a bs := jwSign_succ a hj bs
      simp only [↓reduceIte, hjw]
      cases bs.get a <;> simp [Int.mul_add, Int.mul_sub, Int.neg_mul] <;> omega
    · by_cases haj1 : a = j1
      · subst haj1
        have hsw : swap2 j j1 j1 = j := by simp [swap2, Ne.symm hne]
        rw [hsw, jwSign_succ j hj bs]
        have hgj : (bs.flip j1).get j = bs.get j := by unfold Bits.flip; exact Bits.get_set_ne bs (Ne.symm hne) _
        have hff : ((bs.flip j1).flip j).flip j1 = bs.flip j := by rw [flip_comm j1 j, Bits.flip_flip]
        have hff2 : ((bs.flip j).flip j1).flip j = bs.flip j1 := by rw [flip_comm j j1, Bits.flip_flip]
        change (if bs.get j then -1 else 1) * jwSign j bs *
          (if (bs.flip j1).get j then st.amp (((bs.flip j1).flip j).flip j1) - st.amp (bs.flip j1)
           else st.amp (bs.flip j1) + st.amp (((bs.flip j1).flip j).flip j1)) =
          if bs.get j then jwSign j ((bs.flip j).flip j1) * st.amp (((bs.flip j).flip j1).flip j) - jwSign j bs * st.amp (bs.flip j)
          else jwSign j bs * st.amp (bs.flip j) + jwSign j ((bs.flip j).flip j1) * st.amp (((bs.flip j).flip j1).flip j)
        rw [hgj, hff, hff2, hff_jw j bs]
        simp only [hne, ↓reduceIte]
        cases bs.get j <;> simp [Int.mul_add, Int.mul_sub, Int.neg_mul] <;> omega
      · have hsw : swap2 j j1 a = a := by simp [swap2, haj, haj1]
        rw [hsw]
        have hgj : (bs.flip a).get j = bs.get j := by unfold Bits.flip; exact Bits.get_set_ne bs haj _
        have hfc : ((bs.flip a).flip j).flip j1 = ((bs.flip j).flip j1).flip a := by
          rw [flip_comm a j, flip_comm a j1]
        change jwSign a bs * (if (bs.flip a).get j then st.amp (((bs.flip a).flip j).flip j1) - st.amp (bs.flip a)
          else st.amp (bs.flip a) + st.amp (((bs.flip a).flip j).flip j1)) =
          if bs.get j then jwSign a ((bs.flip j).flip j1) * st.amp (((bs.flip j).flip j1).flip a) - jwSign a bs * st.amp (bs.flip a)
          else jwSign a bs * st.amp (bs.flip a) + jwSign a ((bs.flip j).flip j1) * st.amp (((bs.flip j).flip j1).flip a)
        rw [hgj, hfc, hff_jw a bs]
        simp only [haj1, ↓reduceIte]
        cases bs.get j <;> simp [Int.mul_add, Int.mul_sub]
  have hB : applyB b (evalQGates gs st) =
      fun bs => (if b = j then -1 else 1) * evalVec gs (applyB b st) bs := by
    funext bs
    unfold applyB evalVec
    rw [evalQGates_mgGHH_amp, evalQGates_mgGHH_amp]; dsimp only
    have hff_jw : ∀ (k : Fin m) (s : Bits m),
        jwSign k ((s.flip j).flip j1) = if k = j1 then -jwSign k s else jwSign k s := by
      intro k s; rw [jwSign_flip, jwSign_flip]
      by_cases hk1 : j1.val < k.val
      · have hk0 : j.val < k.val := by dsimp [j1] at hk1; omega
        have hne1 : k ≠ j1 := fun h => by subst h; omega
        simp [hk0, hk1, hne1, Int.neg_neg]
      · by_cases hk0 : j.val < k.val
        · have heq1 : k = j1 := by apply Fin.ext; dsimp [j1] at hk1 ⊢; omega
          subst heq1
          simp only [hk0, hk1, ↓reduceIte]
        · have hne1 : k ≠ j1 := fun h => by subst h; dsimp [j1] at hk0; omega
          simp only [hk0, hk1, hne1, ↓reduceIte]
    have hff_get : ∀ (k : Fin m) (s : Bits m),
        ((s.flip j).flip j1).get k = if k = j ∨ k = j1 then !(s.get k) else s.get k := by
      intro k s
      by_cases hkj : k = j
      · subst hkj; simp only [true_or, ↓reduceIte]; unfold Bits.flip
        rw [Bits.get_set_ne _ (Ne.symm hne), Bits.get_set_same]
      · by_cases hkj1 : k = j1
        · subst hkj1; simp only [or_true, ↓reduceIte]; unfold Bits.flip
          rw [Bits.get_set_same, Bits.get_set_ne _ hne]
        · simp only [hkj, hkj1, or_self, ↓reduceIte]; unfold Bits.flip
          rw [Bits.get_set_ne _ (Ne.symm hkj1), Bits.get_set_ne _ (Ne.symm hkj)]
    by_cases hbj : b = j
    · subst hbj
      have hgj : (bs.flip b).get b = !(bs.get b) := by unfold Bits.flip; rw [Bits.get_set_same]
      have hfc : ((bs.flip b).flip b).flip j1 = ((bs.flip b).flip j1).flip b := by
        rw [Bits.flip_flip, flip_comm b j1, Bits.flip_flip]
      change jwSign b bs * (if bs.get b then 1 else -1) *
        (if (bs.flip b).get b then st.amp (((bs.flip b).flip b).flip j1) - st.amp (bs.flip b)
         else st.amp (bs.flip b) + st.amp (((bs.flip b).flip b).flip j1)) =
        (if b = b then (-1 : Int) else 1) *
        (if bs.get b then
          jwSign b ((bs.flip b).flip j1) * (if ((bs.flip b).flip j1).get b then 1 else -1) * st.amp (((bs.flip b).flip j1).flip b) -
          jwSign b bs * (if bs.get b then 1 else -1) * st.amp (bs.flip b)
         else
          jwSign b bs * (if bs.get b then 1 else -1) * st.amp (bs.flip b) +
          jwSign b ((bs.flip b).flip j1) * (if ((bs.flip b).flip j1).get b then 1 else -1) * st.amp (((bs.flip b).flip j1).flip b))
      rw [hgj, hfc, hff_jw b bs, hff_get b bs]
      simp only [↓reduceIte, hne, true_or]
      cases bs.get b <;> simp [Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg] <;> omega
    · by_cases hbj1 : b = j1
      · subst hbj1
        have hgj : (bs.flip j1).get j = bs.get j := by unfold Bits.flip; exact Bits.get_set_ne bs (Ne.symm hne) _
        have hfc : ((bs.flip j1).flip j).flip j1 = ((bs.flip j).flip j1).flip j1 := by
          rw [flip_comm j1 j]
        change jwSign j1 bs * (if bs.get j1 then 1 else -1) *
          (if (bs.flip j1).get j then st.amp (((bs.flip j1).flip j).flip j1) - st.amp (bs.flip j1)
           else st.amp (bs.flip j1) + st.amp (((bs.flip j1).flip j).flip j1)) =
          (if j1 = j then (-1 : Int) else 1) *
          (if bs.get j then
            jwSign j1 ((bs.flip j).flip j1) * (if ((bs.flip j).flip j1).get j1 then 1 else -1) * st.amp (((bs.flip j).flip j1).flip j1) -
            jwSign j1 bs * (if bs.get j1 then 1 else -1) * st.amp (bs.flip j1)
           else
            jwSign j1 bs * (if bs.get j1 then 1 else -1) * st.amp (bs.flip j1) +
            jwSign j1 ((bs.flip j).flip j1) * (if ((bs.flip j).flip j1).get j1 then 1 else -1) * st.amp (((bs.flip j).flip j1).flip j1))
        rw [hgj, hfc, hff_jw j1 bs, hff_get j1 bs]
        simp only [hbj, ↓reduceIte, or_true]
        cases bs.get j <;> cases bs.get j1 <;>
          simp [Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg] <;> omega
      · have hgj : (bs.flip b).get j = bs.get j := by unfold Bits.flip; exact Bits.get_set_ne bs hbj _
        have hfc : ((bs.flip b).flip j).flip j1 = ((bs.flip j).flip j1).flip b := by
          rw [flip_comm b j, flip_comm b j1]
        change jwSign b bs * (if bs.get b then 1 else -1) *
          (if (bs.flip b).get j then st.amp (((bs.flip b).flip j).flip j1) - st.amp (bs.flip b)
           else st.amp (bs.flip b) + st.amp (((bs.flip b).flip j).flip j1)) =
          (if b = j then (-1 : Int) else 1) *
          (if bs.get j then
            jwSign b ((bs.flip j).flip j1) * (if ((bs.flip j).flip j1).get b then 1 else -1) * st.amp (((bs.flip j).flip j1).flip b) -
            jwSign b bs * (if bs.get b then 1 else -1) * st.amp (bs.flip b)
           else
            jwSign b bs * (if bs.get b then 1 else -1) * st.amp (bs.flip b) +
            jwSign b ((bs.flip j).flip j1) * (if ((bs.flip j).flip j1).get b then 1 else -1) * st.amp (((bs.flip j).flip j1).flip b))
        rw [hgj, hfc, hff_jw b bs, hff_get b bs]
        simp only [hbj, hbj1, ↓reduceIte, or_self]
        cases bs.get j <;> simp [Int.mul_add, Int.mul_sub]
  unfold covMat
  change innerInt (applyA a (evalQGates gs st)) (applyB b (evalQGates gs st)) =
    2 * stepCovMat (.mgGHH j hj) (covMat st) a b
  rw [hA, hB]
  unfold innerInt
  have hpull : (fun bs : Bits m =>
      evalVec gs (applyA (swap2 j j1 a) st) bs *
      ((if b = j then (-1 : Int) else 1) * evalVec gs (applyB b st) bs)) =
      (fun bs : Bits m =>
        (if b = j then (-1 : Int) else 1) *
        (evalVec gs (applyA (swap2 j j1 a) st) bs * evalVec gs (applyB b st) bs)) := by
    funext bs; rw [Int.mul_left_comm]
  rw [hpull, sumOverInt_mul_left]
  change (if b = j then (-1 : Int) else 1) *
      innerInt (evalVec gs (applyA (swap2 j j1 a) st)) (evalVec gs (applyB b st)) = _
  rw [innerInt_evalVec]
  have hh : hCount gs = 1 := rfl
  rw [hh]
  simp only [stepCovMat, covMat, innerInt]
  rw [Int.mul_left_comm]
  rfl

theorem evalQGates_mgFSWAP_amp {m : Nat} (j : Fin m) (hj : j.val + 1 < m)
    (st : QState m) (bs : Bits m) :
    (evalQGates (opGates (.mgFSWAP j hj)) st).amp bs =
      2 * (if bs.get j && bs.get ⟨j.val + 1, hj⟩ then -1 else 1) *
        st.amp (bitsSwap j ⟨j.val + 1, hj⟩ bs) := by
  let j1 : Fin m := ⟨j.val + 1, hj⟩
  have hne : j ≠ j1 := finNe j.isLt hj (by omega)
  have hne' : j1 ≠ j := Ne.symm hne
  let gSwap : List (QGate m) := [.cnot j j1 hne, .cnot j1 j hne', .cnot j j1 hne]
  let gCZ : List (QGate m) := [.h j1, .cnot j j1 hne, .h j1]
  have hsplit : evalQGates (opGates (.mgFSWAP j hj)) st = evalQGates gCZ (evalQGates gSwap st) := by
    simp [opGates, evalQGates, gSwap, gCZ, j1]
  rw [hsplit]
  have hsw : ∀ s : Bits m, (evalQGates gSwap st).amp s = st.amp (bitsSwap j j1 s) := by
    intro s
    simp only [gSwap, evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]
    unfold bitsSwap
    cases h0 : s.get j <;> cases h1 : s.get j1
    · have hs0 : s.set j false = s := by rw [← h0, Bits.set_get]
      have hs1 : s.set j1 false = s := by rw [← h1, Bits.set_get]
      simp [hs0, hs1]
    · have hfl : (s.flip j).get j = true := by unfold Bits.flip; rw [Bits.get_set_same, h0]; rfl
      have hfl1 : (s.flip j).get j1 = true := by unfold Bits.flip; rw [Bits.get_set_ne _ hne, h1]
      have heq : (s.flip j).flip j1 = (s.set j true).set j1 false := by
        have h1' : (s.flip j).set j1 (!((s.flip j).get j1)) = (s.set j true).set j1 false := by
          rw [hfl1]; unfold Bits.flip; rw [h0]; rfl
        exact h1'
      simp [hfl, heq]
    · have hfl1 : (s.flip j1).get j1 = true := by unfold Bits.flip; rw [Bits.get_set_same, h1]; rfl
      have hfl0 : (s.flip j1).get j = true := by unfold Bits.flip; rw [Bits.get_set_ne _ hne', h0]
      have heq : (s.flip j1).flip j = (s.set j false).set j1 true := by
        have h1' : (s.flip j1).set j (!((s.flip j1).get j)) = (s.set j false).set j1 true := by
          rw [hfl0]; unfold Bits.flip; rw [h1, bits_set_comm hne']; rfl
        exact h1'
      have hfl0' : ((s.set j false).set j1 true).get j = false := by
        rw [Bits.get_set_ne _ hne', Bits.get_set_same]
      simp [hfl1, heq, hfl0']
    · have hfl1 : (s.flip j1).get j1 = false := by unfold Bits.flip; rw [Bits.get_set_same, h1]; rfl
      have hfl0 : (s.flip j1).get j = true := by unfold Bits.flip; rw [Bits.get_set_ne _ hne', h0]
      have hs0 : s.set j true = s := by rw [← h0, Bits.set_get]
      have hs1 : s.set j1 true = s := by rw [← h1, Bits.set_get]
      simp [hfl1, hfl0, Bits.flip_flip, hs0, hs1]
  have hcz : ∀ (st0 : QState m) (s : Bits m),
      (evalQGates gCZ st0).amp s = 2 * (if s.get j && s.get j1 then -1 else 1) * st0.amp s := by
    intro st0 s
    simp only [gCZ, evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]
    have hgj0 : (s.set j1 false).get j = s.get j := Bits.get_set_ne s hne' false
    have hgj1 : (s.set j1 true).get j = s.get j := Bits.get_set_ne s hne' true
    have hf0 : (s.set j1 false).flip j1 = s.set j1 true := by unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same]; rfl
    have hf1 : (s.set j1 true).flip j1 = s.set j1 false := by unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same]; rfl
    have hs00 : (s.set j1 false).set j1 false = s.set j1 false := Bits.set_set_same _ _ _ _
    have hs01 : (s.set j1 false).set j1 true = s.set j1 true := Bits.set_set_same _ _ _ _
    have hs10 : (s.set j1 true).set j1 false = s.set j1 false := Bits.set_set_same _ _ _ _
    have hs11 : (s.set j1 true).set j1 true = s.set j1 true := Bits.set_set_same _ _ _ _
    cases h0 : s.get j <;> cases h1 : s.get j1
    · have hb : s.set j1 false = s := by rw [← h1, Bits.set_get]
      simp only [hgj0, hgj1, h0, Bool.false_eq_true, ↓reduceIte, Bits.get_set_same, hs00, hs01, hs10, hs11, Bool.false_and]
      rw [hb]; omega
    · have hb : s.set j1 true = s := by rw [← h1, Bits.set_get]
      simp only [hgj0, hgj1, h0, Bool.false_eq_true, ↓reduceIte, Bits.get_set_same, hs00, hs01, hs10, hs11, Bool.false_and]
      rw [hb]; omega
    · have hb : s.set j1 false = s := by rw [← h1, Bits.set_get]
      simp only [Bool.false_eq_true, ↓reduceIte, hgj0, hgj1, h0, hf0, hf1, Bits.get_set_same, hs00, hs01, hs10, hs11, Bool.and_false]
      rw [hb]; omega
    · have hb : s.set j1 true = s := by rw [← h1, Bits.set_get]
      simp only [Bool.false_eq_true, ↓reduceIte, hgj0, hgj1, h0, hf0, hf1, Bits.get_set_same, hs00, hs01, hs10, hs11, Bool.and_self]
      rw [hb]; omega
  rw [hcz, hsw]

theorem covMat_mgFSWAP {m : Nat} (j : Fin m) (hj : j.val + 1 < m)
    (st : QState m) (a b : Fin m) :
    covMat (evalQGates (opGates (.mgFSWAP j hj)) st) a b =
      4 * stepCovMat (.mgFSWAP j hj) (covMat st) a b := by
  let j1 : Fin m := ⟨j.val + 1, hj⟩
  have hne : j ≠ j1 := finNe j.isLt hj (by omega)
  let gs := opGates (.mgFSWAP j hj)
  have hsw_get : ∀ (k : Fin m) (s : Bits m), (bitsSwap j j1 s).get k = s.get (swap2 j j1 k) := by
    intro k s; unfold bitsSwap swap2
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte]; rw [Bits.get_set_ne _ (Ne.symm hne), Bits.get_set_same]
    · by_cases hkj1 : k = j1
      · subst hkj1; simp only [hkj, ↓reduceIte]; rw [Bits.get_set_same]
      · simp only [hkj, hkj1, ↓reduceIte]; rw [Bits.get_set_ne _ (Ne.symm hkj1), Bits.get_set_ne _ (Ne.symm hkj)]
  have hsw_flip : ∀ (k : Fin m) (s : Bits m),
      bitsSwap j j1 (s.flip k) = (bitsSwap j j1 s).flip (swap2 j j1 k) := by
    intro k s
    have hbit : ∀ i : Fin m, (bitsSwap j j1 (s.flip k)).get i = ((bitsSwap j j1 s).flip (swap2 j j1 k)).get i := by
      intro i
      rw [hsw_get]
      by_cases hi : i = swap2 j j1 k
      · subst hi
        rw [swap2_invol]
        unfold Bits.flip
        rw [Bits.get_set_same, Bits.get_set_same, hsw_get, swap2_invol]
      · have hi' : swap2 j j1 i ≠ k := fun h => hi (by rw [← h, swap2_invol])
        unfold Bits.flip
        rw [Bits.get_set_ne _ (Ne.symm hi'), Bits.get_set_ne _ (Ne.symm hi), hsw_get]
    -- Extensionality on Bits m
    have hext : ∀ {m : Nat} (x y : Bits m), (∀ i, x.get i = y.get i) → x = y := by
      intro m'
      induction m' with
      | zero => intro x y _; cases x; cases y; rfl
      | succ m' ih =>
        intro x y h
        cases x with | cons bx rx =>
        cases y with | cons by_ ry =>
        have h0 : bx = by_ := h ⟨0, Nat.zero_lt_succ _⟩
        subst h0
        congr 1
        exact ih rx ry (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    exact hext _ _ hbit
  have hsw_jw : ∀ (k : Fin m) (s : Bits m),
      jwSign (swap2 j j1 k) (bitsSwap j j1 s) =
        (if k = j then (if s.get j1 then -1 else 1)
         else if k = j1 then (if s.get j then -1 else 1)
         else 1) * jwSign k s := by
    intro k s
    unfold bitsSwap
    by_cases hkj : k = j
    · subst hkj
      have hsw : swap2 k j1 k = j1 := by simp [swap2]
      rw [hsw, jwSign_succ k hj, Bits.get_set_ne _ (Ne.symm hne), Bits.get_set_same]
      rw [jwSign_set, jwSign_set]
      have hlt1 : ¬ (j1.val < k.val) := by dsimp [j1]; omega
      have hlt0 : ¬ (k.val < k.val) := by omega
      simp [hlt1, hlt0]
    · by_cases hkj1 : k = j1
      · subst hkj1
        have hsw : swap2 j j1 j1 = j := by simp [swap2, Ne.symm hne]
        rw [hsw, jwSign_succ j hj]
        rw [jwSign_set, jwSign_set]
        have hlt1 : ¬ (j1.val < j.val) := by dsimp [j1]; omega
        have hlt0 : ¬ (j.val < j.val) := by omega
        simp only [hkj, ↓reduceIte, hlt1, hlt0]
        cases s.get j <;> simp
      · have hsw : swap2 j j1 k = k := by simp [swap2, hkj, hkj1]
        rw [hsw, jwSign_set, jwSign_set]
        by_cases hk1 : j1.val < k.val
        · have hk0 : j.val < k.val := by dsimp [j1] at hk1; omega
          simp only [hkj, hkj1, ↓reduceIte, hk1, hk0, Bits.get_set_ne _ hne, Int.one_mul]
          cases s.get j <;> cases s.get j1 <;> simp
        · have hk0 : ¬ (j.val < k.val) := by
            intro h; apply hkj1; apply Fin.ext; dsimp [j1] at hk1 ⊢; omega
          simp [hkj, hkj1, hk1, hk0]
  have hA : applyA a (evalQGates gs st) = evalVec gs (applyA (swap2 j j1 a) st) := by
    funext bs
    unfold applyA evalVec
    rw [evalQGates_mgFSWAP_amp, evalQGates_mgFSWAP_amp]; dsimp only
    change jwSign a bs * (2 * (if (bs.flip a).get j && (bs.flip a).get j1 then -1 else 1) * st.amp (bitsSwap j j1 (bs.flip a))) =
      2 * (if bs.get j && bs.get j1 then -1 else 1) * (jwSign (swap2 j j1 a) (bitsSwap j j1 bs) * st.amp ((bitsSwap j j1 bs).flip (swap2 j j1 a)))
    rw [hsw_flip, hsw_jw]
    have hgj : (bs.flip a).get j = if a = j then !(bs.get j) else bs.get j := by
      by_cases h : a = j
      · subst h; simp only [↓reduceIte]; unfold Bits.flip; rw [Bits.get_set_same]
      · simp only [h, ↓reduceIte]; unfold Bits.flip; exact Bits.get_set_ne bs h _
    have hgj1 : (bs.flip a).get j1 = if a = j1 then !(bs.get j1) else bs.get j1 := by
      by_cases h : a = j1
      · subst h; simp only [↓reduceIte]; unfold Bits.flip; rw [Bits.get_set_same]
      · simp only [h, ↓reduceIte]; unfold Bits.flip; exact Bits.get_set_ne bs h _
    rw [hgj, hgj1]
    by_cases haj : a = j
    · subst haj; simp only [↓reduceIte, hne]
      cases bs.get a <;> cases bs.get j1 <;> simp [Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
    · by_cases haj1 : a = j1
      · subst haj1; simp only [haj, ↓reduceIte]
        cases bs.get j <;> cases bs.get j1 <;> simp [Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
      · simp only [haj, haj1, ↓reduceIte, Int.one_mul]
        cases bs.get j <;> cases bs.get j1 <;> simp [Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  have hB : applyB b (evalQGates gs st) = evalVec gs (applyB (swap2 j j1 b) st) := by
    funext bs
    unfold applyB evalVec
    rw [evalQGates_mgFSWAP_amp, evalQGates_mgFSWAP_amp]; dsimp only
    change jwSign b bs * (if bs.get b then 1 else -1) *
      (2 * (if (bs.flip b).get j && (bs.flip b).get j1 then -1 else 1) * st.amp (bitsSwap j j1 (bs.flip b))) =
      2 * (if bs.get j && bs.get j1 then -1 else 1) *
      (jwSign (swap2 j j1 b) (bitsSwap j j1 bs) * (if (bitsSwap j j1 bs).get (swap2 j j1 b) then 1 else -1) *
        st.amp ((bitsSwap j j1 bs).flip (swap2 j j1 b)))
    rw [hsw_flip, hsw_jw, hsw_get, swap2_invol]
    have hgj : (bs.flip b).get j = if b = j then !(bs.get j) else bs.get j := by
      by_cases h : b = j
      · subst h; simp only [↓reduceIte]; unfold Bits.flip; rw [Bits.get_set_same]
      · simp only [h, ↓reduceIte]; unfold Bits.flip; exact Bits.get_set_ne bs h _
    have hgj1 : (bs.flip b).get j1 = if b = j1 then !(bs.get j1) else bs.get j1 := by
      by_cases h : b = j1
      · subst h; simp only [↓reduceIte]; unfold Bits.flip; rw [Bits.get_set_same]
      · simp only [h, ↓reduceIte]; unfold Bits.flip; exact Bits.get_set_ne bs h _
    rw [hgj, hgj1]
    by_cases hbj : b = j
    · subst hbj; simp only [↓reduceIte, hne]
      cases bs.get b <;> cases bs.get j1 <;> simp [Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
    · by_cases hbj1 : b = j1
      · subst hbj1; simp only [hbj, ↓reduceIte]
        cases bs.get j <;> cases bs.get j1 <;> simp [Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
      · simp only [hbj, hbj1, ↓reduceIte, Int.one_mul]
        cases bs.get j <;> cases bs.get j1 <;> simp [Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  unfold covMat
  change innerInt (applyA a (evalQGates gs st)) (applyB b (evalQGates gs st)) =
    4 * stepCovMat (.mgFSWAP j hj) (covMat st) a b
  rw [hA, hB, innerInt_evalVec]
  have hh : hCount gs = 2 := rfl
  rw [hh]
  rfl

/-! ## 3. Exact Non-Clifford 4-Qubit Fermionic Gaussian Gate (`mgHouse4`) -/

/-- Extract 5 bits at wires `w 0, ..., w 4` from `bs : Bits m`. -/
def extract5 {m : Nat} (w : Fin 5 → Fin m) (bs : Bits m) : Bits 5 :=
  .cons (bs.get (w ⟨0, by decide⟩))
    (.cons (bs.get (w ⟨1, by decide⟩))
      (.cons (bs.get (w ⟨2, by decide⟩))
        (.cons (bs.get (w ⟨3, by decide⟩))
          (.cons (bs.get (w ⟨4, by decide⟩)) .nil))))

/-- Write 5 bits `v : Bits 5` into wires `w 0, ..., w 4` of `bs : Bits m`. -/
def write5 {m : Nat} (w : Fin 5 → Fin m) (bs : Bits m) (v : Bits 5) : Bits m :=
  let b0 := bs.set (w ⟨0, by decide⟩) (v.get ⟨0, by decide⟩)
  let b1 := b0.set (w ⟨1, by decide⟩) (v.get ⟨1, by decide⟩)
  let b2 := b1.set (w ⟨2, by decide⟩) (v.get ⟨2, by decide⟩)
  let b3 := b2.set (w ⟨3, by decide⟩) (v.get ⟨3, by decide⟩)
  b3.set (w ⟨4, by decide⟩) (v.get ⟨4, by decide⟩)

theorem write5_extract5 {m : Nat} (w : Fin 5 → Fin m) (bs : Bits m) :
    write5 w bs (extract5 w bs) = bs := by
  unfold write5 extract5
  have g0 : (Bits.cons (bs.get (w ⟨0, by decide⟩)) (Bits.cons (bs.get (w ⟨1, by decide⟩)) (Bits.cons (bs.get (w ⟨2, by decide⟩)) (Bits.cons (bs.get (w ⟨3, by decide⟩)) (Bits.cons (bs.get (w ⟨4, by decide⟩)) .nil))))).get ⟨0, by decide⟩ = bs.get (w ⟨0, by decide⟩) := rfl
  have g1 : (Bits.cons (bs.get (w ⟨0, by decide⟩)) (Bits.cons (bs.get (w ⟨1, by decide⟩)) (Bits.cons (bs.get (w ⟨2, by decide⟩)) (Bits.cons (bs.get (w ⟨3, by decide⟩)) (Bits.cons (bs.get (w ⟨4, by decide⟩)) .nil))))).get ⟨1, by decide⟩ = bs.get (w ⟨1, by decide⟩) := rfl
  have g2 : (Bits.cons (bs.get (w ⟨0, by decide⟩)) (Bits.cons (bs.get (w ⟨1, by decide⟩)) (Bits.cons (bs.get (w ⟨2, by decide⟩)) (Bits.cons (bs.get (w ⟨3, by decide⟩)) (Bits.cons (bs.get (w ⟨4, by decide⟩)) .nil))))).get ⟨2, by decide⟩ = bs.get (w ⟨2, by decide⟩) := rfl
  have g3 : (Bits.cons (bs.get (w ⟨0, by decide⟩)) (Bits.cons (bs.get (w ⟨1, by decide⟩)) (Bits.cons (bs.get (w ⟨2, by decide⟩)) (Bits.cons (bs.get (w ⟨3, by decide⟩)) (Bits.cons (bs.get (w ⟨4, by decide⟩)) .nil))))).get ⟨3, by decide⟩ = bs.get (w ⟨3, by decide⟩) := rfl
  have g4 : (Bits.cons (bs.get (w ⟨0, by decide⟩)) (Bits.cons (bs.get (w ⟨1, by decide⟩)) (Bits.cons (bs.get (w ⟨2, by decide⟩)) (Bits.cons (bs.get (w ⟨3, by decide⟩)) (Bits.cons (bs.get (w ⟨4, by decide⟩)) .nil))))).get ⟨4, by decide⟩ = bs.get (w ⟨4, by decide⟩) := rfl
  dsimp only; rw [g0, g1, g2, g3, g4, Bits.set_get, Bits.set_get, Bits.set_get, Bits.set_get, Bits.set_get]

theorem write5_get_in {m : Nat} (w : Fin 5 → Fin m)
    (hinj : ∀ a b : Fin 5, a ≠ b → w a ≠ w b) (bs : Bits m) (v : Bits 5) (k : Fin 5) :
    (write5 w bs v).get (w k) = v.get k := by
  unfold write5
  rcases k with ⟨kv, hk⟩
  match kv with
  | 0 =>
    rw [Bits.get_set_ne _ (hinj ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)),
        Bits.get_set_ne _ (hinj ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)),
        Bits.get_set_ne _ (hinj ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)),
        Bits.get_set_ne _ (hinj ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)),
        Bits.get_set_same]
  | 1 =>
    rw [Bits.get_set_ne _ (hinj ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)),
        Bits.get_set_ne _ (hinj ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)),
        Bits.get_set_ne _ (hinj ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)),
        Bits.get_set_same]
  | 2 =>
    rw [Bits.get_set_ne _ (hinj ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)),
        Bits.get_set_ne _ (hinj ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)),
        Bits.get_set_same]
  | 3 =>
    rw [Bits.get_set_ne _ (hinj ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide)),
        Bits.get_set_same]
  | 4 =>
    rw [Bits.get_set_same]

theorem write5_get_out {m : Nat} (w : Fin 5 → Fin m) (bs : Bits m) (v : Bits 5)
    (u : Fin m) (hu : ∀ k : Fin 5, w k ≠ u) :
    (write5 w bs v).get u = bs.get u := by
  unfold write5
  rw [Bits.get_set_ne _ (hu ⟨4, by decide⟩), Bits.get_set_ne _ (hu ⟨3, by decide⟩),
      Bits.get_set_ne _ (hu ⟨2, by decide⟩), Bits.get_set_ne _ (hu ⟨1, by decide⟩),
      Bits.get_set_ne _ (hu ⟨0, by decide⟩)]

private theorem bits_ext {m : Nat} {x y : Bits m} (h : ∀ i : Fin m, x.get i = y.get i) : x = y := by
  induction x with
  | nil => cases y; rfl
  | cons bx rx ih =>
    cases y with
    | cons by_ ry =>
      have h0 : bx = by_ := h ⟨0, Nat.zero_lt_succ _⟩
      subst h0
      congr 1
      exact ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem write5_set {m : Nat} (w : Fin 5 → Fin m)
    (hinj : ∀ a b : Fin 5, a ≠ b → w a ≠ w b) (bs : Bits m) (v : Bits 5) (k : Fin 5) (b : Bool) :
    (write5 w bs v).set (w k) b = write5 w bs (v.set k b) := by
  apply bits_ext
  intro u
  by_cases h0 : u = w ⟨0, by decide⟩
  · subst h0; rw [write5_get_in w hinj]
    by_cases hk : k = ⟨0, by decide⟩
    · subst hk; rw [Bits.get_set_same, Bits.get_set_same]
    · rw [Bits.get_set_ne _ (hinj _ _ hk), write5_get_in w hinj, Bits.get_set_ne _ hk]
  · by_cases h1 : u = w ⟨1, by decide⟩
    · subst h1; rw [write5_get_in w hinj]
      by_cases hk : k = ⟨1, by decide⟩
      · subst hk; rw [Bits.get_set_same, Bits.get_set_same]
      · rw [Bits.get_set_ne _ (hinj _ _ hk), write5_get_in w hinj, Bits.get_set_ne _ hk]
    · by_cases h2 : u = w ⟨2, by decide⟩
      · subst h2; rw [write5_get_in w hinj]
        by_cases hk : k = ⟨2, by decide⟩
        · subst hk; rw [Bits.get_set_same, Bits.get_set_same]
        · rw [Bits.get_set_ne _ (hinj _ _ hk), write5_get_in w hinj, Bits.get_set_ne _ hk]
      · by_cases h3 : u = w ⟨3, by decide⟩
        · subst h3; rw [write5_get_in w hinj]
          by_cases hk : k = ⟨3, by decide⟩
          · subst hk; rw [Bits.get_set_same, Bits.get_set_same]
          · rw [Bits.get_set_ne _ (hinj _ _ hk), write5_get_in w hinj, Bits.get_set_ne _ hk]
        · by_cases h4 : u = w ⟨4, by decide⟩
          · subst h4; rw [write5_get_in w hinj]
            by_cases hk : k = ⟨4, by decide⟩
            · subst hk; rw [Bits.get_set_same, Bits.get_set_same]
            · rw [Bits.get_set_ne _ (hinj _ _ hk), write5_get_in w hinj, Bits.get_set_ne _ hk]
          · have hu : ∀ i : Fin 5, w i ≠ u := by
              intro ⟨iv, hi⟩ heq
              match iv with
              | 0 => exact h0 heq.symm
              | 1 => exact h1 heq.symm
              | 2 => exact h2 heq.symm
              | 3 => exact h3 heq.symm
              | 4 => exact h4 heq.symm
            rw [Bits.get_set_ne _ (hu k), write5_get_out w bs _ u hu, write5_get_out w bs _ u hu]

theorem write5_flip {m : Nat} (w : Fin 5 → Fin m)
    (hinj : ∀ a b : Fin 5, a ≠ b → w a ≠ w b) (bs : Bits m) (v : Bits 5) (k : Fin 5) :
    (write5 w bs v).flip (w k) = write5 w bs (v.flip k) := by
  unfold Bits.flip
  rw [write5_get_in w hinj, write5_set w hinj]

theorem write5_write5 {m : Nat} (w : Fin 5 → Fin m)
    (hinj : ∀ a b : Fin 5, a ≠ b → w a ≠ w b) (bs : Bits m) (u v : Bits 5) :
    write5 w (write5 w bs u) v = write5 w bs v := by
  apply bits_ext
  intro x
  by_cases h0 : x = w ⟨0, by decide⟩
  · subst h0; rw [write5_get_in w hinj, write5_get_in w hinj]
  · by_cases h1 : x = w ⟨1, by decide⟩
    · subst h1; rw [write5_get_in w hinj, write5_get_in w hinj]
    · by_cases h2 : x = w ⟨2, by decide⟩
      · subst h2; rw [write5_get_in w hinj, write5_get_in w hinj]
      · by_cases h3 : x = w ⟨3, by decide⟩
        · subst h3; rw [write5_get_in w hinj, write5_get_in w hinj]
        · by_cases h4 : x = w ⟨4, by decide⟩
          · subst h4; rw [write5_get_in w hinj, write5_get_in w hinj]
          · have hx : ∀ i : Fin 5, w i ≠ x := by
              intro ⟨iv, hi⟩ heq
              match iv with
              | 0 => exact h0 heq.symm
              | 1 => exact h1 heq.symm
              | 2 => exact h2 heq.symm
              | 3 => exact h3 heq.symm
              | 4 => exact h4 heq.symm
            rw [write5_get_out w _ _ x hx, write5_get_out w _ _ x hx, write5_get_out w _ _ x hx]

theorem evalVec_lift5_aux {m : Nat} (w : Fin 5 → Fin m)
    (hinj : ∀ a b : Fin 5, a ≠ b → w a ≠ w b)
    (gs5 : List (QGate 5)) (f : Bits m → Int) (bs : Bits m) (v : Bits 5) :
    evalVec (gs5.map (liftGate5 w hinj)) f (write5 w bs v) =
    evalVec gs5 (fun u => f (write5 w bs u)) v := by
  induction gs5 generalizing f v with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.map_cons]
    change (evalQGates (rest.map (liftGate5 w hinj))
      (applyQGate (liftGate5 w hinj q) { amp := f, hadamards := 0 })).amp (write5 w bs v) =
      (evalQGates rest (applyQGate q { amp := fun u => f (write5 w bs u), hadamards := 0 })).amp v
    rw [evalVec_eq_amp (rest.map (liftGate5 w hinj)), evalVec_eq_amp rest, ih]
    have hfun : (fun u : Bits 5 => (applyQGate (liftGate5 w hinj q) { amp := f, hadamards := 0 }).amp (write5 w bs u)) =
        (applyQGate q { amp := fun u => f (write5 w bs u), hadamards := 0 }).amp := by
      funext u
      cases q with
      | x t => simp only [liftGate5, applyQGate, write5_flip w hinj]
      | cnot c t h => simp only [liftGate5, applyQGate, write5_get_in w hinj, write5_flip w hinj]
      | toffoli c1 c2 t h1 h2 => simp only [liftGate5, applyQGate, write5_get_in w hinj, write5_flip w hinj]
      | h t => simp only [liftGate5, applyQGate, write5_get_in w hinj, write5_set w hinj]
    rw [hfun]

/-- **5-QUBIT LOCALITY THEOREM.**
    Any lifted 5-qubit gate list acts on `bs : Bits m` purely through the 5-bit slice at `w 0..4`. -/
theorem evalVec_lift5 {m : Nat} (w : Fin 5 → Fin m)
    (hinj : ∀ a b : Fin 5, a ≠ b → w a ≠ w b)
    (gs5 : List (QGate 5)) (f : Bits m → Int) (bs : Bits m) :
    evalVec (gs5.map (liftGate5 w hinj)) f bs =
    evalVec gs5 (fun u => f (write5 w bs u)) (extract5 w bs) := by
  have h := evalVec_lift5_aux w hinj gs5 f bs (extract5 w bs)
  rw [write5_extract5] at h
  exact h

/-! ### Memoized 32-element evaluator for `Bits 5` & exact verification of `house4Gates5` -/

def bits5ToNat : Bits 5 → Nat
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 .nil)))) =>
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0)

def natToBits5 (k : Nat) : Bits 5 :=
  .cons (k.testBit 0)
    (.cons (k.testBit 1)
      (.cons (k.testBit 2)
        (.cons (k.testBit 3)
          (.cons (k.testBit 4) .nil))))

theorem bits5ToNat_lt (v : Bits 5) : bits5ToNat v < 32 := by
  rcases v with ⟨⟩
  rename_i b0 v1; rcases v1 with ⟨⟩
  rename_i b1 v2; rcases v2 with ⟨⟩
  rename_i b2 v3; rcases v3 with ⟨⟩
  rename_i b3 v4; rcases v4 with ⟨⟩
  rename_i b4 v5; cases v5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

theorem natToBits5_bits5ToNat (v : Bits 5) : natToBits5 (bits5ToNat v) = v := by
  rcases v with ⟨⟩
  rename_i b0 v1; rcases v1 with ⟨⟩
  rename_i b1 v2; rcases v2 with ⟨⟩
  rename_i b2 v3; rcases v3 with ⟨⟩
  rename_i b3 v4; rcases v4 with ⟨⟩
  rename_i b4 v5; cases v5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

theorem bits5ToNat_natToBits5 : ∀ k : Fin 32, bits5ToNat (natToBits5 k.val) = k.val := by
  decide


/-! ### Fast H-free permutation & `H · perm · H` diagonal lemmas on `Bits 5` -/

def isHFree5 : List (QGate 5) → Bool
  | [] => true
  | .h _ :: _ => false
  | _ :: rest => isHFree5 rest

def permGate5 (q : QGate 5) (v : Bits 5) : Bits 5 :=
  match q with
  | .x t => v.flip t
  | .cnot c t _ => if v.get c then v.flip t else v
  | .toffoli c1 c2 t _ _ => if v.get c1 && v.get c2 then v.flip t else v
  | .h _ => v

def permGates5 (gs : List (QGate 5)) (v : Bits 5) : Bits 5 :=
  gs.foldr permGate5 v

theorem evalVec_append {m : Nat} (g1 g2 : List (QGate m)) (f : Bits m → Int) :
    evalVec (g1 ++ g2) f = evalVec g2 (evalVec g1 f) := by
  funext bs
  unfold evalVec
  rw [evalQGates, List.foldl_append]
  change (evalQGates g2 (evalQGates g1 { amp := f, hadamards := 0 })).amp bs = _
  rw [evalVec_eq_amp g2]
  rfl

theorem evalVec_hFree5 (gs : List (QGate 5)) (hf : isHFree5 gs = true)
    (f : Bits 5 → Int) (v : Bits 5) :
    evalVec gs f v = f (permGates5 gs v) := by
  induction gs generalizing f with
  | nil => rfl
  | cons q rest ih =>
    cases q with
    | h _ => simp [isHFree5] at hf
    | x t =>
      have hrest : isHFree5 rest = true := hf
      change (evalQGates rest (applyQGate (.x t) { amp := f, hadamards := 0 })).amp v = _
      rw [evalVec_eq_amp rest, ih hrest]
      rfl
    | cnot c t h =>
      have hrest : isHFree5 rest = true := hf
      change (evalQGates rest (applyQGate (.cnot c t h) { amp := f, hadamards := 0 })).amp v = _
      rw [evalVec_eq_amp rest, ih hrest]
      simp only [applyQGate, permGates5, List.foldr_cons, permGate5]
      cases (List.foldr permGate5 v rest).get c <;> rfl
    | toffoli c1 c2 t h1 h2 =>
      have hrest : isHFree5 rest = true := hf
      change (evalQGates rest (applyQGate (.toffoli c1 c2 t h1 h2) { amp := f, hadamards := 0 })).amp v = _
      rw [evalVec_eq_amp rest, ih hrest]
      simp only [applyQGate, permGates5, List.foldr_cons, permGate5]
      cases ((List.foldr permGate5 v rest).get c1 && (List.foldr permGate5 v rest).get c2) <;> rfl

/-- General `H t · (controlled-X t) · H t = 2 * (controlled-Z t)` lemma on `Bits 5`. -/
theorem evalVec_diagH5 (t : Fin 5) (gs : List (QGate 5)) (hf : isHFree5 gs = true)
    (p : Bits 5 → Bool)
    (hperm : ∀ v : Bits 5, permGates5 gs v = if p v then v.flip t else v)
    (hp : ∀ v : Bits 5, p (v.flip t) = p v)
    (f : Bits 5 → Int) (v : Bits 5) :
    evalVec ([.h t] ++ gs ++ [.h t]) f v = 2 * (if p v && v.get t then -1 else 1) * f v := by
  rw [evalVec_append, evalVec_append]
  have hH : ∀ (g : Bits 5 → Int) (u : Bits 5),
      evalVec [.h t] g u =
        if u.get t then g (u.set t false) - g (u.set t true)
        else g (u.set t false) + g (u.set t true) := fun _ _ => rfl
  rw [hH]
  rw [evalVec_hFree5 gs hf, evalVec_hFree5 gs hf, hperm, hperm, hH, hH]
  have hp0 : p (v.set t false) = p v := by
    cases hvt : v.get t
    · have : v.set t false = v := by rw [← hvt, Bits.set_get]
      rw [this]
    · have : v.set t false = v.flip t := by unfold Bits.flip; rw [hvt]; rfl
      rw [this, hp]
  have hp1 : p (v.set t true) = p v := by
    cases hvt : v.get t
    · have : v.set t true = v.flip t := by unfold Bits.flip; rw [hvt]; rfl
      rw [this, hp]
    · have : v.set t true = v := by rw [← hvt, Bits.set_get]
      rw [this]
  have hf0 : (v.set t false).flip t = v.set t true := by
    unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same]; rfl
  have hf1 : (v.set t true).flip t = v.set t false := by
    unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same]; rfl
  have hs00 : (v.set t false).set t false = v.set t false := Bits.set_set_same _ _ _ _
  have hs01 : (v.set t false).set t true = v.set t true := Bits.set_set_same _ _ _ _
  have hs10 : (v.set t true).set t false = v.set t false := Bits.set_set_same _ _ _ _
  have hs11 : (v.set t true).set t true = v.set t true := Bits.set_set_same _ _ _ _
  rw [hp0, hp1]
  cases hpv : p v <;> cases hvt : v.get t
  · have hb : v.set t false = v := by rw [← hvt, Bits.set_get]
    simp only [Bool.false_eq_true, ↓reduceIte, Bits.get_set_same, hs00, hs01, hs10, hs11, Bool.false_and]
    rw [hb]; omega
  · have hb : v.set t true = v := by rw [← hvt, Bits.set_get]
    simp only [Bool.false_eq_true, ↓reduceIte, Bits.get_set_same, hs00, hs01, hs10, hs11, Bool.false_and]
    rw [hb]; omega
  · have hb : v.set t false = v := by rw [← hvt, Bits.set_get]
    simp only [Bool.false_eq_true, ↓reduceIte, hf0, hf1, Bits.get_set_same, hs00, hs01, hs10, hs11, Bool.and_false]
    rw [hb]; omega
  · have hb : v.set t true = v := by rw [← hvt, Bits.set_get]
    simp only [Bool.false_eq_true, ↓reduceIte, hf0, hf1, Bits.get_set_same, hs00, hs01, hs10, hs11, Bool.and_self]
    rw [hb]; omega

/-- Exact 16×16 integer matrix `2 * U` for `mgHouse4`. -/
def house4Rows : Array (Array Int) := #[
  #[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, -1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  #[0, -1, 1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  #[0, -1, -1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 1, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 1, -1, 0],
  #[0, -1, -1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, -1, 0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 1, 0],
  #[0, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1, -1, 0],
  #[0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, -1, -1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2]
]

def house4Mat (y x : Nat) : Int :=
  (house4Rows.getD y #[]).getD x 0

def pAllRows : Array (Array Int) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def ch02Rows : Array (Array Int) := #[
  #[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 2, -2, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 2, 2, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 2, -2, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 2, -2, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 2, -2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, -2, -2, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, -2, 2, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, -2, -2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, -2, 2]
]

def sRows : Array (Array Int) := #[
  #[8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  #[0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0],
  #[0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0],
  #[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0],
  #[0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]
]

def pAllMat (y x : Nat) : Int := (pAllRows.getD y #[]).getD x 0
def ch02Mat (y x : Nat) : Int := (ch02Rows.getD y #[]).getD x 0
def sMat (y x : Nat) : Int := (sRows.getD y #[]).getD x 0

/-- Sum of `f 0 + f 1 + ... + f 15`. -/
def sum16 (f : Nat → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
  f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15

theorem sum16_add (f g : Nat → Int) :
    sum16 (fun x => f x + g x) = sum16 f + sum16 g := by
  unfold sum16; dsimp only; omega

theorem sum16_sub (f g : Nat → Int) :
    sum16 (fun x => f x - g x) = sum16 f - sum16 g := by
  unfold sum16; dsimp only; omega

theorem sum16_mul_left (c : Int) (f : Nat → Int) :
    sum16 (fun x => c * f x) = c * sum16 f := by
  unfold sum16; simp only [Int.mul_add]

theorem sum16_congr {f g : Nat → Int} (h : ∀ x < 16, f x = g x) :
    sum16 f = sum16 g := by
  unfold sum16
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
      h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide),
      h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)]

/-- Support condition on `Bits 5`: zero whenever ancilla bit 4 is `true`. -/
def ZeroAnc4 (f : Bits 5 → Int) : Prop :=
  ∀ v : Bits 5, v.get ⟨4, by decide⟩ = true → f v = 0

private theorem bits5ToNat_ge16_iff (v : Bits 5) :
    16 ≤ bits5ToNat v ↔ v.get ⟨4, by decide⟩ = true := by
  rcases v with ⟨⟩; rename_i b0 v1
  rcases v1 with ⟨⟩; rename_i b1 v2
  rcases v2 with ⟨⟩; rename_i b2 v3
  rcases v3 with ⟨⟩; rename_i b3 v4
  rcases v4 with ⟨⟩; rename_i b4 v5; cases v5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private theorem bits5_eq_natToBits5_lt16 {f : Bits 5 → Int} (hf : ZeroAnc4 f) (v : Bits 5) :
    f v = if bits5ToNat v < 16 then f (natToBits5 (bits5ToNat v)) else 0 := by
  by_cases h : bits5ToNat v < 16
  · simp [h, natToBits5_bits5ToNat]
  · simp only [h, ↓reduceIte]
    exact hf v ((bits5ToNat_ge16_iff v).mp (by omega))

private theorem sum16_ite_eq (k : Nat) (hk : k < 16) (v : Int) :
    sum16 (fun x => if x = k then v else 0) = v := by
  unfold sum16
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    dsimp only; omega
  | _ + 16 => omega


private theorem permGates5_append (gs1 gs2 : List (QGate 5)) (v : Bits 5) :
    permGates5 (gs1 ++ gs2) v = permGates5 gs1 (permGates5 gs2 v) :=
  List.foldr_append

private def pAllATab (y : Nat) : Nat :=
  match y with
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | 4 => 12
  | 5 => 15
  | 6 => 14
  | 7 => 13
  | 8 => 8
  | 9 => 4
  | 10 => 10
  | 11 => 9
  | 12 => 11
  | 13 => 7
  | 14 => 6
  | 15 => 5
  | 16 => 16
  | 17 => 28
  | 18 => 18
  | 19 => 30
  | 20 => 19
  | 21 => 31
  | 22 => 17
  | 23 => 29
  | 24 => 24
  | 25 => 27
  | 26 => 26
  | 27 => 22
  | 28 => 20
  | 29 => 23
  | 30 => 25
  | 31 => 21
  | _ => 0

private def pAllBTab (y : Nat) : Nat :=
  match y with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 8
  | 7 => 9
  | 8 => 6
  | 9 => 7
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 13
  | 14 => 14
  | 15 => 15
  | 16 => 30
  | 17 => 31
  | 18 => 28
  | 19 => 29
  | 20 => 26
  | 21 => 27
  | 22 => 22
  | 23 => 23
  | 24 => 24
  | 25 => 25
  | 26 => 20
  | 27 => 21
  | 28 => 18
  | 29 => 19
  | 30 => 16
  | 31 => 17
  | _ => 0

private def pAllARevTab (y : Nat) : Nat :=
  match y with
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | 4 => 9
  | 5 => 15
  | 6 => 14
  | 7 => 13
  | 8 => 8
  | 9 => 11
  | 10 => 10
  | 11 => 12
  | 12 => 4
  | 13 => 7
  | 14 => 6
  | 15 => 5
  | 16 => 16
  | 17 => 22
  | 18 => 18
  | 19 => 20
  | 20 => 28
  | 21 => 31
  | 22 => 27
  | 23 => 29
  | 24 => 24
  | 25 => 30
  | 26 => 26
  | 27 => 25
  | 28 => 17
  | 29 => 23
  | 30 => 19
  | 31 => 21
  | _ => 0

private def pAllBRevTab (y : Nat) : Nat :=
  match y with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 8
  | 7 => 9
  | 8 => 6
  | 9 => 7
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 13
  | 14 => 14
  | 15 => 15
  | 16 => 30
  | 17 => 31
  | 18 => 28
  | 19 => 29
  | 20 => 26
  | 21 => 27
  | 22 => 22
  | 23 => 23
  | 24 => 24
  | 25 => 25
  | 26 => 20
  | 27 => 21
  | 28 => 18
  | 29 => 19
  | 30 => 16
  | 31 => 17
  | _ => 0

private theorem permGates5_pAllA :
    ∀ y : Fin 32, permGates5 (pAllGates5.take 11) (natToBits5 y.val) = natToBits5 (pAllATab y.val) := by
  decide

private theorem permGates5_pAllB :
    ∀ y : Fin 32, permGates5 (pAllGates5.drop 11) (natToBits5 y.val) = natToBits5 (pAllBTab y.val) := by
  decide

private theorem permGates5_pAllARev :
    ∀ y : Fin 32, permGates5 (pAllGates5.take 11).reverse (natToBits5 y.val) = natToBits5 (pAllARevTab y.val) := by
  decide

private theorem permGates5_pAllBRev :
    ∀ y : Fin 32, permGates5 (pAllGates5.drop 11).reverse (natToBits5 y.val) = natToBits5 (pAllBRevTab y.val) := by
  decide

private theorem permGates5_pAllGates5 (v : Bits 5) :
    permGates5 pAllGates5 v = natToBits5 (pAllATab (pAllBTab (bits5ToNat v))) := by
  have hsplit : pAllGates5 = pAllGates5.take 11 ++ pAllGates5.drop 11 := rfl
  have hB := permGates5_pAllB ⟨bits5ToNat v, bits5ToNat_lt v⟩
  rw [natToBits5_bits5ToNat] at hB
  rw [hsplit, permGates5_append, hB]
  have hlt : pAllBTab (bits5ToNat v) < 32 := by
    have h : ∀ y : Fin 32, pAllBTab y.val < 32 := by decide
    exact h ⟨bits5ToNat v, bits5ToNat_lt v⟩
  exact permGates5_pAllA ⟨pAllBTab (bits5ToNat v), hlt⟩

private theorem permGates5_pAllRevGates5 (v : Bits 5) :
    permGates5 pAllGates5.reverse v = natToBits5 (pAllBRevTab (pAllARevTab (bits5ToNat v))) := by
  have hsplit : pAllGates5.reverse = (pAllGates5.drop 11).reverse ++ (pAllGates5.take 11).reverse := rfl
  have hA := permGates5_pAllARev ⟨bits5ToNat v, bits5ToNat_lt v⟩
  rw [natToBits5_bits5ToNat] at hA
  rw [hsplit, permGates5_append, hA]
  have hlt : pAllARevTab (bits5ToNat v) < 32 := by
    have h : ∀ y : Fin 32, pAllARevTab y.val < 32 := by decide
    exact h ⟨bits5ToNat v, bits5ToNat_lt v⟩
  exact permGates5_pAllBRev ⟨pAllARevTab (bits5ToNat v), hlt⟩

/-- Action of `pAllGates5` on any `ZeroAnc4` vector. -/
theorem evalVec_pAllGates5 (f : Bits 5 → Int) (hf : ZeroAnc4 f) (v : Bits 5) :
    evalVec pAllGates5 f v =
      if bits5ToNat v < 16 then sum16 (fun x => pAllMat (bits5ToNat v) x * f (natToBits5 x)) else 0 := by
  rw [evalVec_hFree5 pAllGates5 (by decide), permGates5_pAllGates5]
  have hcheck : ∀ y : Fin 32,
      let p := pAllATab (pAllBTab y.val)
      (16 ≤ p ∧ p < 32 ∧ 16 ≤ y.val) ∨
      (y.val < 16 ∧ p < 16 ∧ ∀ x : Fin 16, pAllMat y.val x.val = if x.val = p then 1 else 0) := by
    decide
  have hy := hcheck ⟨bits5ToNat v, bits5ToNat_lt v⟩
  dsimp only at hy
  rcases hy with ⟨h1, hlt, h2⟩ | ⟨h1, h2, h3⟩
  · have hnot : ¬ (bits5ToNat v < 16) := by omega
    simp only [hnot, ↓reduceIte]
    have hge : 16 ≤ bits5ToNat (natToBits5 (pAllATab (pAllBTab (bits5ToNat v)))) := by
      have h : ∀ k : Fin 32, bits5ToNat (natToBits5 k.val) = k.val := by decide
      rw [h ⟨pAllATab (pAllBTab (bits5ToNat v)), hlt⟩]; exact h1
    exact hf _ ((bits5ToNat_ge16_iff _).mp hge)
  · simp only [h1, ↓reduceIte]
    have hcongr : ∀ x < 16, pAllMat (bits5ToNat v) x * f (natToBits5 x) =
        if x = pAllATab (pAllBTab (bits5ToNat v)) then f (natToBits5 (pAllATab (pAllBTab (bits5ToNat v)))) else 0 := by
      intro x hx
      rw [h3 ⟨x, hx⟩]
      by_cases hxe : x = pAllATab (pAllBTab (bits5ToNat v))
      · subst hxe; simp
      · simp [hxe]
    rw [sum16_congr hcongr, sum16_ite_eq _ h2]

/-- Action of `pAllGates5.reverse` on any `ZeroAnc4` vector. -/
theorem evalVec_pAllRevGates5 (f : Bits 5 → Int) (hf : ZeroAnc4 f) (v : Bits 5) :
    evalVec pAllGates5.reverse f v =
      if bits5ToNat v < 16 then sum16 (fun x => pAllMat x (bits5ToNat v) * f (natToBits5 x)) else 0 := by
  rw [evalVec_hFree5 pAllGates5.reverse (by decide), permGates5_pAllRevGates5]
  have hcheck : ∀ y : Fin 32,
      let p := pAllBRevTab (pAllARevTab y.val)
      (16 ≤ p ∧ p < 32 ∧ 16 ≤ y.val) ∨
      (y.val < 16 ∧ p < 16 ∧ ∀ x : Fin 16, pAllMat x.val y.val = if x.val = p then 1 else 0) := by
    decide
  have hy := hcheck ⟨bits5ToNat v, bits5ToNat_lt v⟩
  dsimp only at hy
  rcases hy with ⟨h1, hlt, h2⟩ | ⟨h1, h2, h3⟩
  · have hnot : ¬ (bits5ToNat v < 16) := by omega
    simp only [hnot, ↓reduceIte]
    have hge : 16 ≤ bits5ToNat (natToBits5 (pAllBRevTab (pAllARevTab (bits5ToNat v)))) := by
      have h : ∀ k : Fin 32, bits5ToNat (natToBits5 k.val) = k.val := by decide
      rw [h ⟨pAllBRevTab (pAllARevTab (bits5ToNat v)), hlt⟩]; exact h1
    exact hf _ ((bits5ToNat_ge16_iff _).mp hge)
  · simp only [h1, ↓reduceIte]
    have hcongr : ∀ x < 16, pAllMat x (bits5ToNat v) * f (natToBits5 x) =
        if x = pAllBRevTab (pAllARevTab (bits5ToNat v)) then f (natToBits5 (pAllBRevTab (pAllARevTab (bits5ToNat v)))) else 0 := by
      intro x hx
      rw [h3 ⟨x, hx⟩]
      by_cases hxe : x = pAllBRevTab (pAllARevTab (bits5ToNat v))
      · subst hxe; simp
      · simp [hxe]
    rw [sum16_congr hcongr, sum16_ite_eq _ h2]

/-- Action of `sGates5` on any `ZeroAnc4` vector (via 3 applications of `evalVec_diagH5` + H-free tail). -/
theorem evalVec_sGates5 (f : Bits 5 → Int) (hf : ZeroAnc4 f) (v : Bits 5) :
    evalVec sGates5 f v =
      if bits5ToNat v < 16 then sum16 (fun x => sMat (bits5ToNat v) x * f (natToBits5 x)) else 0 := by
  let g3 : List (QGate 5) :=
    [ .x ⟨3, by decide⟩, .cnot ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide),
      .cnot ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide),
      .toffoli ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide),
      .cnot ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide),
      .toffoli ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) ]
  let g2 : List (QGate 5) :=
    [ .x ⟨2, by decide⟩, .toffoli ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) ]
  let g1 : List (QGate 5) :=
    [ .x ⟨1, by decide⟩, .cnot ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ]
  let gSwap : List (QGate 5) :=
    [ .cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide),
      .cnot ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide),
      .x ⟨3, by decide⟩,
      .toffoli ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide),
      .x ⟨3, by decide⟩,
      .cnot ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide),
      .x ⟨3, by decide⟩,
      .toffoli ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide),
      .x ⟨3, by decide⟩,
      .cnot ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide),
      .cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) ]
  let b3 : List (QGate 5) := [.h ⟨3, by decide⟩] ++ g3 ++ [.h ⟨3, by decide⟩]
  let b2 : List (QGate 5) := [.h ⟨2, by decide⟩] ++ g2 ++ [.h ⟨2, by decide⟩]
  let b1 : List (QGate 5) := [.h ⟨1, by decide⟩] ++ g1 ++ [.h ⟨1, by decide⟩]
  have hsplit : sGates5 = ((b3 ++ b2) ++ b1) ++ gSwap := rfl
  let p3 : Bits 5 → Bool := fun u =>
    let b0 := u.get ⟨0, by decide⟩; let b1 := u.get ⟨1, by decide⟩; let b2 := u.get ⟨2, by decide⟩
    !(b0 ^^ b1 ^^ (b0 && b1) ^^ b2 ^^ (b0 && b2))
  let p2 : Bits 5 → Bool := fun u => !(u.get ⟨0, by decide⟩ && u.get ⟨1, by decide⟩)
  let p1 : Bits 5 → Bool := fun u => !(u.get ⟨0, by decide⟩)
  have hp3_perm : ∀ u : Bits 5, permGates5 g3 u = if p3 u then u.flip ⟨3, by decide⟩ else u := by
    intro u; rw [← natToBits5_bits5ToNat u]
    have h : ∀ k : Fin 32, permGates5 g3 (natToBits5 k.val) = if p3 (natToBits5 k.val) then (natToBits5 k.val).flip ⟨3, by decide⟩ else natToBits5 k.val := by decide
    exact h ⟨bits5ToNat u, bits5ToNat_lt u⟩
  have hp3_inv : ∀ u : Bits 5, p3 (u.flip ⟨3, by decide⟩) = p3 u := by
    intro u; rw [← natToBits5_bits5ToNat u]
    have h : ∀ k : Fin 32, p3 ((natToBits5 k.val).flip ⟨3, by decide⟩) = p3 (natToBits5 k.val) := by decide
    exact h ⟨bits5ToNat u, bits5ToNat_lt u⟩
  have hp2_perm : ∀ u : Bits 5, permGates5 g2 u = if p2 u then u.flip ⟨2, by decide⟩ else u := by
    intro u; rw [← natToBits5_bits5ToNat u]
    have h : ∀ k : Fin 32, permGates5 g2 (natToBits5 k.val) = if p2 (natToBits5 k.val) then (natToBits5 k.val).flip ⟨2, by decide⟩ else natToBits5 k.val := by decide
    exact h ⟨bits5ToNat u, bits5ToNat_lt u⟩
  have hp2_inv : ∀ u : Bits 5, p2 (u.flip ⟨2, by decide⟩) = p2 u := by
    intro u; rw [← natToBits5_bits5ToNat u]
    have h : ∀ k : Fin 32, p2 ((natToBits5 k.val).flip ⟨2, by decide⟩) = p2 (natToBits5 k.val) := by decide
    exact h ⟨bits5ToNat u, bits5ToNat_lt u⟩
  have hp1_perm : ∀ u : Bits 5, permGates5 g1 u = if p1 u then u.flip ⟨1, by decide⟩ else u := by
    intro u; rw [← natToBits5_bits5ToNat u]
    have h : ∀ k : Fin 32, permGates5 g1 (natToBits5 k.val) = if p1 (natToBits5 k.val) then (natToBits5 k.val).flip ⟨1, by decide⟩ else natToBits5 k.val := by decide
    exact h ⟨bits5ToNat u, bits5ToNat_lt u⟩
  have hp1_inv : ∀ u : Bits 5, p1 (u.flip ⟨1, by decide⟩) = p1 u := by
    intro u; rw [← natToBits5_bits5ToNat u]
    have h : ∀ k : Fin 32, p1 ((natToBits5 k.val).flip ⟨1, by decide⟩) = p1 (natToBits5 k.val) := by decide
    exact h ⟨bits5ToNat u, bits5ToNat_lt u⟩
  rw [hsplit, evalVec_append _ gSwap, evalVec_append _ b1, evalVec_append b3 b2,
      evalVec_hFree5 gSwap (by decide)]
  dsimp only [b1, b2, b3]
  rw [evalVec_diagH5 ⟨1, by decide⟩ g1 (by decide) p1 hp1_perm hp1_inv]
  rw [evalVec_diagH5 ⟨2, by decide⟩ g2 (by decide) p2 hp2_perm hp2_inv]
  rw [evalVec_diagH5 ⟨3, by decide⟩ g3 (by decide) p3 hp3_perm hp3_inv]
  let u := permGates5 gSwap v
  let sgn : Bits 5 → Int := fun w =>
    (if p1 w && w.get ⟨1, by decide⟩ then (-1 : Int) else 1) *
    (if p2 w && w.get ⟨2, by decide⟩ then (-1 : Int) else 1) *
    (if p3 w && w.get ⟨3, by decide⟩ then (-1 : Int) else 1)
  have hcheck : ∀ y : Fin 32,
      let w := permGates5 gSwap (natToBits5 y.val)
      let p := bits5ToNat w
      (16 ≤ p ∧ 16 ≤ y.val) ∨
      (y.val < 16 ∧ p < 16 ∧ ∀ x : Fin 16, sMat y.val x.val = if x.val = p then 8 * sgn w else 0) := by
    decide
  have hy := hcheck ⟨bits5ToNat v, bits5ToNat_lt v⟩
  dsimp only at hy
  rw [natToBits5_bits5ToNat] at hy
  have hmul : 2 * (if p1 u && u.get ⟨1, by decide⟩ then (-1 : Int) else 1) *
      (2 * (if p2 u && u.get ⟨2, by decide⟩ then (-1 : Int) else 1) *
        (2 * (if p3 u && u.get ⟨3, by decide⟩ then (-1 : Int) else 1) * f u)) =
      (8 * sgn u) * f u := by
    dsimp only [sgn]
    cases (p1 u && u.get ⟨1, by decide⟩) <;> cases (p2 u && u.get ⟨2, by decide⟩) <;>
      cases (p3 u && u.get ⟨3, by decide⟩) <;> simp <;> omega
  rw [hmul]
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have hnot : ¬ (bits5ToNat v < 16) := by omega
    simp only [hnot, ↓reduceIte]
    rw [hf u ((bits5ToNat_ge16_iff u).mp h1), Int.mul_zero]
  · simp only [h1, ↓reduceIte]
    have hcongr : ∀ x < 16, sMat (bits5ToNat v) x * f (natToBits5 x) =
        if x = bits5ToNat u then (8 * sgn u) * f u else 0 := by
      intro x hx
      rw [h3 ⟨x, hx⟩]
      by_cases hxe : x = bits5ToNat u
      · subst hxe; simp [u, natToBits5_bits5ToNat]
      · simp [u, hxe]
    rw [sum16_congr hcongr, sum16_ite_eq _ h2]

/-- Action of `ch02Gates5` on any `ZeroAnc4` vector (via 1 `evalVec_diagH5` + 2 outer Hadamards). -/
theorem evalVec_ch02Gates5 (f : Bits 5 → Int) (hf : ZeroAnc4 f) (v : Bits 5) :
    evalVec ch02Gates5 f v =
      if bits5ToNat v < 16 then sum16 (fun x => ch02Mat (bits5ToNat v) x * f (natToBits5 x)) else 0 := by
  let gA : List (QGate 5) :=
    [ .x ⟨1, by decide⟩, .x ⟨3, by decide⟩,
      .toffoli ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide),
      .x ⟨1, by decide⟩, .x ⟨3, by decide⟩, .x ⟨4, by decide⟩,
      .cnot ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide),
      .toffoli ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide),
      .cnot ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) ]
  let gCCZ : List (QGate 5) :=
    [ .toffoli ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) ]
  let gB : List (QGate 5) :=
    [ .x ⟨4, by decide⟩, .x ⟨1, by decide⟩, .x ⟨3, by decide⟩,
      .toffoli ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide),
      .x ⟨1, by decide⟩, .x ⟨3, by decide⟩ ]
  let pre : List (QGate 5) := [.cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)] ++ [.h ⟨0, by decide⟩]
  let mid : List (QGate 5) := gA ++ ([.h ⟨2, by decide⟩] ++ gCCZ ++ [.h ⟨2, by decide⟩]) ++ gB
  let post : List (QGate 5) := [.h ⟨0, by decide⟩] ++ [.cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)]
  have hsplit : ch02Gates5 = (pre ++ mid) ++ post := rfl
  let pCCZ : Bits 5 → Bool := fun u => u.get ⟨4, by decide⟩ && u.get ⟨0, by decide⟩
  have hp_perm : ∀ u : Bits 5, permGates5 gCCZ u = if pCCZ u then u.flip ⟨2, by decide⟩ else u := by
    intro u; rfl
  have hp_inv : ∀ u : Bits 5, pCCZ (u.flip ⟨2, by decide⟩) = pCCZ u := by
    intro u; rw [← natToBits5_bits5ToNat u]
    have h : ∀ k : Fin 32, pCCZ ((natToBits5 k.val).flip ⟨2, by decide⟩) = pCCZ (natToBits5 k.val) := by decide
    exact h ⟨bits5ToNat u, bits5ToNat_lt u⟩
  -- Simplify the middle block M = gA ++ CCZ ++ gB to a pure signed permutation (with factor 2)!
  have hMid : ∀ (g : Bits 5 → Int) (u : Bits 5),
      evalVec (gA ++ ([.h ⟨2, by decide⟩] ++ gCCZ ++ [.h ⟨2, by decide⟩]) ++ gB) g u =
      2 * (if pCCZ (permGates5 gB u) && (permGates5 gB u).get ⟨2, by decide⟩ then -1 else 1) *
        g (permGates5 gA (permGates5 gB u)) := by
    intro g u
    rw [evalVec_append, evalVec_append, evalVec_hFree5 gB (by decide),
        evalVec_diagH5 ⟨2, by decide⟩ gCCZ (by decide) pCCZ hp_perm hp_inv,
        evalVec_hFree5 gA (by decide)]
  rw [hsplit, evalVec_append _ post, evalVec_append pre mid]
  dsimp only [post, pre, mid]
  rw [evalVec_append [.h ⟨0, by decide⟩] [.cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)],
      evalVec_hFree5 [.cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)] (by decide)]
  have hH0 : ∀ (g : Bits 5 → Int) (u : Bits 5),
      evalVec [.h ⟨0, by decide⟩] g u =
        if u.get ⟨0, by decide⟩ then g (u.set ⟨0, by decide⟩ false) - g (u.set ⟨0, by decide⟩ true)
        else g (u.set ⟨0, by decide⟩ false) + g (u.set ⟨0, by decide⟩ true) := fun _ _ => rfl
  rw [hH0, hMid, hMid, evalVec_append [.cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)] [.h ⟨0, by decide⟩],
      hH0, hH0,
      evalVec_hFree5 [.cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)] (by decide),
      evalVec_hFree5 [.cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)] (by decide),
      evalVec_hFree5 [.cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)] (by decide),
      evalVec_hFree5 [.cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)] (by decide)]
  -- Now LHS is a 4-term linear combination of f evaluated at 4 concrete Bits 5 positions!
  let w := permGates5 [.cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)] v
  let u0 := w.set ⟨0, by decide⟩ false
  let u1 := w.set ⟨0, by decide⟩ true
  let s0 : Int := 2 * (if pCCZ (permGates5 gB u0) && (permGates5 gB u0).get ⟨2, by decide⟩ then -1 else 1)
  let s1 : Int := 2 * (if pCCZ (permGates5 gB u1) && (permGates5 gB u1).get ⟨2, by decide⟩ then -1 else 1)
  let m0 := permGates5 gA (permGates5 gB u0)
  let m1 := permGates5 gA (permGates5 gB u1)
  let cx := permGates5 [.cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)]
  let c00 : Int := s0
  let c01 : Int := if m0.get ⟨0, by decide⟩ then -s0 else s0
  let c10 : Int := if w.get ⟨0, by decide⟩ then -s1 else s1
  let c11 : Int := (if w.get ⟨0, by decide⟩ then -1 else 1) * (if m1.get ⟨0, by decide⟩ then -s1 else s1)
  let k00 := bits5ToNat (cx (m0.set ⟨0, by decide⟩ false))
  let k01 := bits5ToNat (cx (m0.set ⟨0, by decide⟩ true))
  let k10 := bits5ToNat (cx (m1.set ⟨0, by decide⟩ false))
  let k11 := bits5ToNat (cx (m1.set ⟨0, by decide⟩ true))
  have hLHS :
      (if w.get ⟨0, by decide⟩ = true then
        s0 * (if m0.get ⟨0, by decide⟩ = true then f (cx (m0.set ⟨0, by decide⟩ false)) - f (cx (m0.set ⟨0, by decide⟩ true))
              else f (cx (m0.set ⟨0, by decide⟩ false)) + f (cx (m0.set ⟨0, by decide⟩ true))) -
        s1 * (if m1.get ⟨0, by decide⟩ = true then f (cx (m1.set ⟨0, by decide⟩ false)) - f (cx (m1.set ⟨0, by decide⟩ true))
              else f (cx (m1.set ⟨0, by decide⟩ false)) + f (cx (m1.set ⟨0, by decide⟩ true)))
      else
        s0 * (if m0.get ⟨0, by decide⟩ = true then f (cx (m0.set ⟨0, by decide⟩ false)) - f (cx (m0.set ⟨0, by decide⟩ true))
              else f (cx (m0.set ⟨0, by decide⟩ false)) + f (cx (m0.set ⟨0, by decide⟩ true))) +
        s1 * (if m1.get ⟨0, by decide⟩ = true then f (cx (m1.set ⟨0, by decide⟩ false)) - f (cx (m1.set ⟨0, by decide⟩ true))
              else f (cx (m1.set ⟨0, by decide⟩ false)) + f (cx (m1.set ⟨0, by decide⟩ true)))) =
      c00 * f (cx (m0.set ⟨0, by decide⟩ false)) + c01 * f (cx (m0.set ⟨0, by decide⟩ true)) +
      c10 * f (cx (m1.set ⟨0, by decide⟩ false)) + c11 * f (cx (m1.set ⟨0, by decide⟩ true)) := by
    dsimp only [c00, c01, c10, c11]
    cases w.get ⟨0, by decide⟩ <;> cases m0.get ⟨0, by decide⟩ <;> cases m1.get ⟨0, by decide⟩ <;>
      simp [Int.mul_add, Int.mul_sub, Int.neg_mul] <;> omega
  change (if w.get ⟨0, by decide⟩ = true then _ else _) = _
  rw [hLHS]
  -- Define concrete coefficient sum for each x < 16 and verify it equals ch02Mat y x (and 0 for y ≥ 16)!
  let coeff (y x : Nat) : Int :=
    let vy := natToBits5 y
    let wy := permGates5 [.cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)] vy
    let u0y := wy.set ⟨0, by decide⟩ false
    let u1y := wy.set ⟨0, by decide⟩ true
    let s0y : Int := 2 * (if pCCZ (permGates5 gB u0y) && (permGates5 gB u0y).get ⟨2, by decide⟩ then -1 else 1)
    let s1y : Int := 2 * (if pCCZ (permGates5 gB u1y) && (permGates5 gB u1y).get ⟨2, by decide⟩ then -1 else 1)
    let m0y := permGates5 gA (permGates5 gB u0y)
    let m1y := permGates5 gA (permGates5 gB u1y)
    let c00y : Int := s0y
    let c01y : Int := if m0y.get ⟨0, by decide⟩ then -s0y else s0y
    let c10y : Int := if wy.get ⟨0, by decide⟩ then -s1y else s1y
    let c11y : Int := (if wy.get ⟨0, by decide⟩ then -1 else 1) * (if m1y.get ⟨0, by decide⟩ then -s1y else s1y)
    (if bits5ToNat (cx (m0y.set ⟨0, by decide⟩ false)) = x then c00y else 0) +
    (if bits5ToNat (cx (m0y.set ⟨0, by decide⟩ true)) = x then c01y else 0) +
    (if bits5ToNat (cx (m1y.set ⟨0, by decide⟩ false)) = x then c10y else 0) +
    (if bits5ToNat (cx (m1y.set ⟨0, by decide⟩ true)) = x then c11y else 0)
  have hcheck : ∀ (y : Fin 32) (x : Fin 16),
      coeff y.val x.val = if y.val < 16 then ch02Mat y.val x.val else 0 := by
    decide
  have hsum4 :
      c00 * f (cx (m0.set ⟨0, by decide⟩ false)) + c01 * f (cx (m0.set ⟨0, by decide⟩ true)) +
      c10 * f (cx (m1.set ⟨0, by decide⟩ false)) + c11 * f (cx (m1.set ⟨0, by decide⟩ true)) =
      sum16 (fun x => coeff (bits5ToNat v) x * f (natToBits5 x)) := by
    have ht : ∀ (c : Int) (z : Bits 5),
        c * f z = sum16 (fun x => (if bits5ToNat z = x then c else 0) * f (natToBits5 x)) := by
      intro c z
      by_cases hz : bits5ToNat z < 16
      · have hcongr : ∀ x < 16, (if bits5ToNat z = x then c else 0) * f (natToBits5 x) =
            if x = bits5ToNat z then c * f z else 0 := by
          intro x _
          by_cases hxz : x = bits5ToNat z
          · subst hxz; simp [natToBits5_bits5ToNat]
          · have hne : bits5ToNat z ≠ x := Ne.symm hxz
            simp [hxz, hne]
        rw [sum16_congr hcongr, sum16_ite_eq _ hz]
      · have hfz : f z = 0 := hf z ((bits5ToNat_ge16_iff z).mp (by omega))
        rw [hfz, Int.mul_zero]
        have hcongr : ∀ x < 16, (if bits5ToNat z = x then c else 0) * f (natToBits5 x) = 0 := by
          intro x hx
          have hne : bits5ToNat z ≠ x := by omega
          simp [hne]
        rw [sum16_congr hcongr]; rfl
    rw [ht c00, ht c01, ht c10, ht c11, ← sum16_add, ← sum16_add, ← sum16_add]
    apply sum16_congr; intro x _
    dsimp only [coeff, w, u0, u1, s0, s1, m0, m1, c00, c01, c10, c11]
    rw [natToBits5_bits5ToNat]
    simp only [Int.add_mul]
  rw [hsum4]
  by_cases hv : bits5ToNat v < 16
  · simp only [hv, ↓reduceIte]
    apply sum16_congr; intro x hx
    rw [hcheck ⟨bits5ToNat v, bits5ToNat_lt v⟩ ⟨x, hx⟩]; simp [hv]
  · simp only [hv, ↓reduceIte]
    have hcongr : ∀ x < 16, coeff (bits5ToNat v) x * f (natToBits5 x) = 0 := by
      intro x hx
      rw [hcheck ⟨bits5ToNat v, bits5ToNat_lt v⟩ ⟨x, hx⟩]; simp [hv]
    rw [sum16_congr hcongr]; rfl

/-- Matrix product `P_all^T · CH02 · S · CH02 · P_all = 64 * house4Mat`. -/
theorem house4_mat_compose :
    ∀ (y x : Fin 16),
      sum16 (fun a => pAllMat a y.val *
        sum16 (fun b => ch02Mat a b *
          sum16 (fun c => sMat b c *
            sum16 (fun d => ch02Mat c d * pAllMat d x.val)))) =
      64 * house4Mat y.val x.val := by
  decide

/-- **EXACT 5-QUBIT ACTION OF ALL 115 GATES OF `house4Gates5`** on any `ZeroAnc4` vector! -/
theorem evalVec_house4Gates5 (f : Bits 5 → Int) (hf : ZeroAnc4 f) (v : Bits 5) :
    evalVec house4Gates5 f v =
      if bits5ToNat v < 16 then
        64 * sum16 (fun x => house4Mat (bits5ToNat v) x * f (natToBits5 x))
      else 0 := by
  have hsplit : house4Gates5 =
      pAllGates5 ++ ch02Gates5 ++ sGates5 ++ ch02Gates5 ++ pAllGates5.reverse := rfl
  have hZero : ∀ (M : Nat → Nat → Int) (g : Bits 5 → Int),
      ZeroAnc4 (fun u => if bits5ToNat u < 16 then sum16 (fun x => M (bits5ToNat u) x * g (natToBits5 x)) else 0) := by
    intro M g u hu
    have hge := (bits5ToNat_ge16_iff u).mpr hu
    have hnot : ¬ (bits5ToNat u < 16) := by omega
    simp [hnot]
  have h1 : evalVec pAllGates5 f = fun u =>
      if bits5ToNat u < 16 then sum16 (fun x => pAllMat (bits5ToNat u) x * f (natToBits5 x)) else 0 :=
    funext (evalVec_pAllGates5 f hf)
  have h2 : evalVec ch02Gates5 (evalVec pAllGates5 f) = fun u =>
      if bits5ToNat u < 16 then sum16 (fun x => ch02Mat (bits5ToNat u) x * (evalVec pAllGates5 f) (natToBits5 x)) else 0 :=
    funext (evalVec_ch02Gates5 _ (h1 ▸ hZero _ _))
  have h3 : evalVec sGates5 (evalVec ch02Gates5 (evalVec pAllGates5 f)) = fun u =>
      if bits5ToNat u < 16 then sum16 (fun x => sMat (bits5ToNat u) x * (evalVec ch02Gates5 (evalVec pAllGates5 f)) (natToBits5 x)) else 0 :=
    funext (evalVec_sGates5 _ (h2 ▸ hZero _ _))
  have h4 : evalVec ch02Gates5 (evalVec sGates5 (evalVec ch02Gates5 (evalVec pAllGates5 f))) = fun u =>
      if bits5ToNat u < 16 then sum16 (fun x => ch02Mat (bits5ToNat u) x * (evalVec sGates5 (evalVec ch02Gates5 (evalVec pAllGates5 f))) (natToBits5 x)) else 0 :=
    funext (evalVec_ch02Gates5 _ (h3 ▸ hZero _ _))
  rw [hsplit, evalVec_append, evalVec_append, evalVec_append, evalVec_append,
      evalVec_pAllRevGates5 _ (h4 ▸ hZero _ _)]
  by_cases hv : bits5ToNat v < 16
  · simp only [hv, ↓reduceIte]
    -- Expand the 4 nested sum16s using bits5ToNat_natToBits5 and house4_mat_compose!
    have hlt16 : ∀ k < 16, bits5ToNat (natToBits5 k) = k :=
      fun k hk => bits5ToNat_natToBits5 ⟨k, by omega⟩
    have hinner : ∀ a < 16,
        pAllMat a (bits5ToNat v) * (evalVec ch02Gates5 (evalVec sGates5 (evalVec ch02Gates5 (evalVec pAllGates5 f)))) (natToBits5 a) =
        sum16 (fun x => (pAllMat a (bits5ToNat v) *
          sum16 (fun b => ch02Mat a b *
            sum16 (fun c => sMat b c *
              sum16 (fun d => ch02Mat c d * pAllMat d x)))) * f (natToBits5 x)) := by
      intro a ha
      rw [h4]; dsimp only; rw [hlt16 a ha]; simp only [ha, ↓reduceIte]
      have hb : ∀ b < 16,
          ch02Mat a b * (evalVec sGates5 (evalVec ch02Gates5 (evalVec pAllGates5 f))) (natToBits5 b) =
          sum16 (fun x => (ch02Mat a b *
            sum16 (fun c => sMat b c *
              sum16 (fun d => ch02Mat c d * pAllMat d x))) * f (natToBits5 x)) := by
        intro b hb_lt
        rw [h3]; dsimp only; rw [hlt16 b hb_lt]; simp only [hb_lt, ↓reduceIte]
        have hc : ∀ c < 16,
            sMat b c * (evalVec ch02Gates5 (evalVec pAllGates5 f)) (natToBits5 c) =
            sum16 (fun x => (sMat b c *
              sum16 (fun d => ch02Mat c d * pAllMat d x)) * f (natToBits5 x)) := by
          intro c hc_lt
          rw [h2]; dsimp only; rw [hlt16 c hc_lt]; simp only [hc_lt, ↓reduceIte]
          have hd : ∀ d < 16,
              ch02Mat c d * (evalVec pAllGates5 f) (natToBits5 d) =
              sum16 (fun x => (ch02Mat c d * pAllMat d x) * f (natToBits5 x)) := by
            intro d hd_lt
            rw [h1]; dsimp only; rw [hlt16 d hd_lt]; simp only [hd_lt, ↓reduceIte, ← sum16_mul_left]
            apply sum16_congr; intro x _; rw [Int.mul_assoc]
          rw [sum16_congr hd]
          -- Swap sum16 d and sum16 x
          have hswap : ∀ (F : Nat → Nat → Int),
              sum16 (fun d => sum16 (fun x => F d x)) = sum16 (fun x => sum16 (fun d => F d x)) := by
            intro F; unfold sum16; dsimp only; omega
          rw [hswap, ← sum16_mul_left]
          apply sum16_congr; intro x _
          have hpull : ∀ (g : Nat → Int) (k : Int), sum16 (fun d => g d * k) = sum16 g * k := by
            intro g k; unfold sum16; simp only [Int.add_mul]
          rw [hpull, ← Int.mul_assoc]
        rw [sum16_congr hc]
        have hswap : ∀ (F : Nat → Nat → Int),
            sum16 (fun c => sum16 (fun x => F c x)) = sum16 (fun x => sum16 (fun c => F c x)) := by
          intro F; unfold sum16; dsimp only; omega
        rw [hswap, ← sum16_mul_left]
        apply sum16_congr; intro x _
        have hpull : ∀ (g : Nat → Int) (k : Int), sum16 (fun c => g c * k) = sum16 g * k := by
          intro g k; unfold sum16; simp only [Int.add_mul]
        rw [hpull, ← Int.mul_assoc]
      rw [sum16_congr hb]
      have hswap : ∀ (F : Nat → Nat → Int),
          sum16 (fun b => sum16 (fun x => F b x)) = sum16 (fun x => sum16 (fun b => F b x)) := by
        intro F; unfold sum16; dsimp only; omega
      rw [hswap, ← sum16_mul_left]
      apply sum16_congr; intro x _
      have hpull : ∀ (g : Nat → Int) (k : Int), sum16 (fun b => g b * k) = sum16 g * k := by
        intro g k; unfold sum16; simp only [Int.add_mul]
      rw [hpull, ← Int.mul_assoc]
    rw [sum16_congr hinner]
    have hswap : ∀ (F : Nat → Nat → Int),
        sum16 (fun a => sum16 (fun x => F a x)) = sum16 (fun x => sum16 (fun a => F a x)) := by
      intro F; unfold sum16; dsimp only; omega
    rw [hswap, ← sum16_mul_left]
    apply sum16_congr; intro x hx
    have hpull : ∀ (g : Nat → Int) (k : Int), sum16 (fun a => g a * k) = sum16 g * k := by
      intro g k; unfold sum16; simp only [Int.add_mul]
    rw [hpull, house4_mat_compose ⟨bits5ToNat v, hv⟩ ⟨x, hx⟩, Int.mul_assoc]
  · simp only [hv, ↓reduceIte]

/-- Parity of the 4-bit index `x < 16`. -/
def parity4 (x : Nat) : Bool :=
  x.testBit 0 ^^ x.testBit 1 ^^ x.testBit 2 ^^ x.testBit 3

/-- `house4Mat` strictly preserves 4-qubit parity! -/
theorem house4Mat_parity :
    ∀ (y x : Fin 16), house4Mat y.val x.val ≠ 0 → parity4 y.val = parity4 x.val := by
  decide

/-- 4-bit Jordan–Wigner sign for `k : Fin 4`. -/
def jw4 (k : Fin 4) (x : Nat) : Int :=
  let s0 : Int := if 0 < k.val && x.testBit 0 then -1 else 1
  let s1 : Int := if 1 < k.val && x.testBit 1 then -1 else 1
  let s2 : Int := if 2 < k.val && x.testBit 2 then -1 else 1
  s0 * s1 * s2

/-- Exact `4 × 4` Majorana `A_k` commutation for `house4Mat`:
    `2 * (A_k · house4Mat) = house4Mat · (2 * A_k - (A_0 + A_1 + A_2 + A_3))`. -/
theorem house4Mat_comm_A :
    ∀ (k : Fin 4) (y x : Fin 16),
      2 * (jw4 k y.val * house4Mat (y.val ^^^ (1 <<< k.val)) x.val) =
      2 * (house4Mat y.val (x.val ^^^ (1 <<< k.val)) * jw4 k (x.val ^^^ (1 <<< k.val))) -
        (house4Mat y.val (x.val ^^^ 1) * jw4 ⟨0, by decide⟩ (x.val ^^^ 1) +
         house4Mat y.val (x.val ^^^ 2) * jw4 ⟨1, by decide⟩ (x.val ^^^ 2) +
         house4Mat y.val (x.val ^^^ 4) * jw4 ⟨2, by decide⟩ (x.val ^^^ 4) +
         house4Mat y.val (x.val ^^^ 8) * jw4 ⟨3, by decide⟩ (x.val ^^^ 8)) := by
  decide

/-- Exact `4 × 4` Majorana `B_k` commutation for `house4Mat`:
    `2 * (B_k · house4Mat) = house4Mat · (2 * B_k - (B_0 + B_1 + B_2 + B_3))`. -/
theorem house4Mat_comm_B :
    ∀ (k : Fin 4) (y x : Fin 16),
      let sB := fun (i : Fin 4) (z : Nat) => jw4 i z * (if z.testBit i.val then 1 else -1)
      2 * (sB k y.val * house4Mat (y.val ^^^ (1 <<< k.val)) x.val) =
      2 * (house4Mat y.val (x.val ^^^ (1 <<< k.val)) * sB k (x.val ^^^ (1 <<< k.val))) -
        (house4Mat y.val (x.val ^^^ 1) * sB ⟨0, by decide⟩ (x.val ^^^ 1) +
         house4Mat y.val (x.val ^^^ 2) * sB ⟨1, by decide⟩ (x.val ^^^ 2) +
         house4Mat y.val (x.val ^^^ 4) * sB ⟨2, by decide⟩ (x.val ^^^ 4) +
         house4Mat y.val (x.val ^^^ 8) * sB ⟨3, by decide⟩ (x.val ^^^ 8)) := by
  decide


/-! ### Section 3b: Lifting evalVec_house4Gates5 to m qubits (covMat_mgHouse4) -/

private theorem bits_get_flip_eq {m : Nat} (bs : Bits m) (i : Fin m) :
    (bs.flip i).get i = !(bs.get i) := by
  unfold Bits.flip; rw [Bits.get_set_same]

private theorem bits_get_flip_ne {m : Nat} (bs : Bits m) (i j : Fin m) (h : j ≠ i) :
    (bs.flip i).get j = bs.get j := by
  unfold Bits.flip; exact Bits.get_set_ne bs h.symm _

private theorem jwSign_step {m : Nat} (k : Nat) (hk : k + 1 < m) (bs : Bits m) :
    jwSign ⟨k + 1, hk⟩ bs = (if bs.get ⟨k, by omega⟩ then -1 else 1) * jwSign ⟨k, by omega⟩ bs :=
  jwSign_succ ⟨k, by omega⟩ hk bs

private theorem bits_get_flip {m : Nat} (bs : Bits m) (i j : Fin m) :
    (bs.flip i).get j = if j = i then !(bs.get j) else bs.get j := by
  by_cases h : j = i
  · subst h; simp [bits_get_flip_eq]
  · simp [h, bits_get_flip_ne bs i j h]

/-- A vector f : Bits m -> Int vanishes whenever the scratch ancilla wire m - 1 is true. -/
def ZeroOnFirst {m : Nat} (f : Bits m → Int) : Prop :=
  ∀ (hm : 0 < m) (bs : Bits m), bs.get ⟨0, by omega⟩ = true → f bs = 0

/-- jwSign is invariant under modifying any wire q >= a. -/
theorem jwSign_set_ge {m : Nat} (a q : Fin m) (h : a.val ≤ q.val) (bs : Bits m) (b : Bool) :
    jwSign a (bs.set q b) = jwSign a bs := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    cases bs with
    | cons x rest =>
      cases a with
      | mk av ha =>
        cases q with
        | mk qv hq =>
          dsimp at h
          cases av with
          | zero => cases qv <;> rfl
          | succ ak =>
            cases qv with
            | zero => omega
            | succ qk =>
              simp only [Bits.set, jwSign]
              rw [ih ⟨ak, Nat.lt_of_succ_lt_succ ha⟩ ⟨qk, Nat.lt_of_succ_lt_succ hq⟩ (by dsimp; omega) rest]

/-- Modifying a wire q < a multiplies jwSign a by 1 if b = bs.get q else -1. -/
theorem jwSign_set_lt {m : Nat} (a q : Fin m) (h : q.val < a.val) (bs : Bits m) (b : Bool) :
    jwSign a (bs.set q b) = (if b = bs.get q then 1 else -1) * jwSign a bs := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    cases bs with
    | cons x rest =>
      cases a with
      | mk av ha =>
        cases q with
        | mk qv hq =>
          dsimp at h
          cases av with
          | zero => omega
          | succ ak =>
            cases qv with
            | zero =>
              simp only [Bits.set, Bits.get, jwSign]
              cases x <;> cases b <;> simp
            | succ qk =>
              simp only [Bits.set, Bits.get, jwSign]
              rw [ih ⟨ak, Nat.lt_of_succ_lt_succ ha⟩ ⟨qk, Nat.lt_of_succ_lt_succ hq⟩ (by dsimp; omega) rest]
              rw [← Int.mul_assoc, Int.mul_comm (if x = true then (-1 : Int) else 1), Int.mul_assoc]

/-- Exact action of house4Gates j hj on any ZeroOnFirst vector f : Bits m -> Int. -/
theorem evalVec_house4Gates {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (f : Bits m → Int) (hf : ZeroOnFirst f) (bs : Bits m) :
    evalVec (house4Gates j hj) f bs =
      if bs.get ⟨0, by omega⟩ = false then
        sum16 (fun x =>
          64 * house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x *
            f (write5 (house4Wires j hj) bs (natToBits5 x)))
      else 0 := by
  unfold house4Gates
  rw [evalVec_lift5 (house4Wires j hj) (house4Wires_inj j hj) house4Gates5 f bs]
  have hf4 : ZeroAnc4 (fun v => f (write5 (house4Wires j hj) bs v)) := by
    intro v hv
    apply hf (by omega)
    have hget := write5_get_in (house4Wires j hj) (house4Wires_inj j hj) bs v ⟨4, by decide⟩
    simp only [house4Wires] at hget
    rw [hget, hv]
  rw [evalVec_house4Gates5 _ hf4]
  have hbit4 : (extract5 (house4Wires j hj) bs).get ⟨4, by decide⟩ = bs.get ⟨0, by omega⟩ := rfl
  by_cases hanc : bs.get ⟨0, by omega⟩ = false
  · have hlt : bits5ToNat (extract5 (house4Wires j hj) bs) < 16 :=
      match Nat.lt_or_ge (bits5ToNat (extract5 (house4Wires j hj) bs)) 16 with
      | Or.inl h => h
      | Or.inr h16 => by
        have ht := (bits5ToNat_ge16_iff _).mp h16
        rw [hbit4, hanc] at ht
        cases ht
    simp only [hanc, hlt, ↓reduceIte]
    rw [← sum16_mul_left]
    apply sum16_congr; intro x _
    rw [Int.mul_assoc]
  · have ht : bs.get ⟨0, by omega⟩ = true := by cases h : bs.get ⟨0, by omega⟩ <;> simp_all
    have hge : 16 ≤ bits5ToNat (extract5 (house4Wires j hj) bs) :=
      (bits5ToNat_ge16_iff _).mpr (by rw [hbit4, ht])
    have hnot : ¬ (bits5ToNat (extract5 (house4Wires j hj) bs) < 16) := by omega
    simp only [ht, hnot, ↓reduceIte]; rfl

theorem zeroOnFirst_house4Gates {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    {f : Bits m → Int} (hf : ZeroOnFirst f) :
    ZeroOnFirst (evalVec (house4Gates j hj) f) := by
  intro hm bs hbs
  rw [evalVec_house4Gates j hj f hf bs, hbs]
  rfl

private theorem extract5_flip_out {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (a : Fin m) (ha : (a.val < j.val ∨ j.val + 3 < a.val) ∧ 0 < a.val) (bs : Bits m) :
    extract5 (house4Wires j hj) (bs.flip a) = extract5 (house4Wires j hj) bs := by
  have hget : ∀ k : Fin 5, (bs.flip a).get (house4Wires j hj k) = bs.get (house4Wires j hj k) := by
    intro ⟨kv, hk⟩
    have hne : house4Wires j hj ⟨kv, hk⟩ ≠ a := by
      intro heq
      have hv := congrArg Fin.val heq
      match kv with
      | 0 | 1 | 2 | 3 | 4 => simp only [house4Wires] at hv; omega
    exact bits_get_flip_ne bs a (house4Wires j hj ⟨kv, hk⟩) hne
  simp only [extract5, hget ⟨0, by decide⟩, hget ⟨1, by decide⟩, hget ⟨2, by decide⟩,
    hget ⟨3, by decide⟩, hget ⟨4, by decide⟩]

private theorem write5_flip_out {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (a : Fin m) (ha : (a.val < j.val ∨ j.val + 3 < a.val) ∧ 0 < a.val)
    (bs : Bits m) (u : Bits 5) :
    write5 (house4Wires j hj) (bs.flip a) u = (write5 (house4Wires j hj) bs u).flip a := by
  have hset_flip : ∀ (q : Fin m) (hq : q ≠ a) (s : Bits m) (b : Bool),
      (s.flip a).set q b = (s.set q b).flip a := by
    intro q hq s b
    apply bits_ext; intro i
    by_cases hiq : i = q
    · subst hiq
      rw [Bits.get_set_same, bits_get_flip_ne _ _ _ hq, Bits.get_set_same]
    · rw [Bits.get_set_ne _ (Ne.symm hiq)]
      by_cases hia : i = a
      · subst hia
        rw [bits_get_flip_eq, bits_get_flip_eq, Bits.get_set_ne _ (Ne.symm hiq)]
      · rw [bits_get_flip_ne _ _ _ hia, bits_get_flip_ne _ _ _ hia, Bits.get_set_ne _ (Ne.symm hiq)]
  have hne : ∀ k : Fin 5, house4Wires j hj k ≠ a := by
    intro ⟨kv, hk⟩ heq
    have hv := congrArg Fin.val heq
    match kv with
    | 0 | 1 | 2 | 3 | 4 => simp only [house4Wires] at hv; omega
  simp only [write5]
  rw [hset_flip _ (hne ⟨0, by decide⟩), hset_flip _ (hne ⟨1, by decide⟩),
      hset_flip _ (hne ⟨2, by decide⟩), hset_flip _ (hne ⟨3, by decide⟩),
      hset_flip _ (hne ⟨4, by decide⟩)]

private theorem natToBits5_get4_false (x : Nat) (hx : x < 16) :
    (natToBits5 x).get ⟨4, by decide⟩ = false := by
  have h : ∀ u : Fin 16, (natToBits5 u.val).get ⟨4, by decide⟩ = false := by decide
  exact h ⟨x, hx⟩

private theorem jwSign_write5_le {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (a : Fin m) (ha0 : 0 < a.val) (ha : a.val ≤ j.val) (bs : Bits m)
    (hanc : bs.get ⟨0, by omega⟩ = false) (x : Nat) (hx : x < 16) :
    jwSign a (write5 (house4Wires j hj) bs (natToBits5 x)) = jwSign a bs := by
  simp only [write5, house4Wires]
  have hget0 : (((((bs.set j ((natToBits5 x).get ⟨0, by decide⟩)).set ⟨j.val + 1, by omega⟩ ((natToBits5 x).get ⟨1, by decide⟩)).set ⟨j.val + 2, by omega⟩ ((natToBits5 x).get ⟨2, by decide⟩)).set ⟨j.val + 3, by omega⟩ ((natToBits5 x).get ⟨3, by decide⟩))).get ⟨0, by omega⟩ = false := by
    rw [Bits.get_set_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Bits.get_set_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Bits.get_set_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Bits.get_set_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        hanc]
  rw [jwSign_set_lt a ⟨0, by omega⟩ (by dsimp; omega), hget0, natToBits5_get4_false x hx]
  simp only [↓reduceIte, Int.one_mul]
  rw [jwSign_set_ge a ⟨j.val + 3, by omega⟩ (by dsimp; omega),
      jwSign_set_ge a ⟨j.val + 2, by omega⟩ (by dsimp; omega),
      jwSign_set_ge a ⟨j.val + 1, by omega⟩ (by dsimp; omega),
      jwSign_set_ge a j ha]

private theorem jwSign_write5_gt {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (a : Fin m) (ha1 : j.val + 3 < a.val) (ha2 : 0 < a.val)
    (bs : Bits m) (hanc : bs.get ⟨0, by omega⟩ = false) (x : Nat) (hx : x < 16)
    (hpar : parity4 (bits5ToNat (extract5 (house4Wires j hj) bs)) = parity4 x) :
    jwSign a (write5 (house4Wires j hj) bs (natToBits5 x)) = jwSign a bs := by
  simp only [write5, house4Wires]
  have hget0 : (((((bs.set j ((natToBits5 x).get ⟨0, by decide⟩)).set ⟨j.val + 1, by omega⟩ ((natToBits5 x).get ⟨1, by decide⟩)).set ⟨j.val + 2, by omega⟩ ((natToBits5 x).get ⟨2, by decide⟩)).set ⟨j.val + 3, by omega⟩ ((natToBits5 x).get ⟨3, by decide⟩))).get ⟨0, by omega⟩ = false := by
    rw [Bits.get_set_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Bits.get_set_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Bits.get_set_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Bits.get_set_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        hanc]
  rw [jwSign_set_lt a ⟨0, by omega⟩ (by dsimp; omega), hget0, natToBits5_get4_false x hx]
  simp only [↓reduceIte, Int.one_mul]
  have hget3 : ((((bs.set j ((natToBits5 x).get ⟨0, by decide⟩)).set ⟨j.val + 1, by omega⟩ ((natToBits5 x).get ⟨1, by decide⟩)).set ⟨j.val + 2, by omega⟩ ((natToBits5 x).get ⟨2, by decide⟩))).get ⟨j.val + 3, by omega⟩ = bs.get ⟨j.val + 3, by omega⟩ := by
    rw [Bits.get_set_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Bits.get_set_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Bits.get_set_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  have hget2 : (((bs.set j ((natToBits5 x).get ⟨0, by decide⟩)).set ⟨j.val + 1, by omega⟩ ((natToBits5 x).get ⟨1, by decide⟩))).get ⟨j.val + 2, by omega⟩ = bs.get ⟨j.val + 2, by omega⟩ := by
    rw [Bits.get_set_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Bits.get_set_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  have hget1 : (bs.set j ((natToBits5 x).get ⟨0, by decide⟩)).get ⟨j.val + 1, by omega⟩ = bs.get ⟨j.val + 1, by omega⟩ := by
    rw [Bits.get_set_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  rw [jwSign_set_lt a ⟨j.val + 3, by omega⟩ (by dsimp; omega), hget3,
      jwSign_set_lt a ⟨j.val + 2, by omega⟩ (by dsimp; omega), hget2,
      jwSign_set_lt a ⟨j.val + 1, by omega⟩ (by dsimp; omega), hget1,
      jwSign_set_lt a j (by omega)]
  have hprod :
      (if (natToBits5 x).get ⟨3, by decide⟩ = bs.get ⟨j.val + 3, by omega⟩ then (1 : Int) else -1) *
      ((if (natToBits5 x).get ⟨2, by decide⟩ = bs.get ⟨j.val + 2, by omega⟩ then (1 : Int) else -1) *
      ((if (natToBits5 x).get ⟨1, by decide⟩ = bs.get ⟨j.val + 1, by omega⟩ then (1 : Int) else -1) *
       (if (natToBits5 x).get ⟨0, by decide⟩ = bs.get j then (1 : Int) else -1))) = 1 := by
    have hbits : ∀ (b0 b1 b2 b3 : Bool) (u : Fin 16),
        parity4 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)) = parity4 u.val →
        (if (natToBits5 u.val).get ⟨3, by decide⟩ = b3 then (1 : Int) else -1) *
        ((if (natToBits5 u.val).get ⟨2, by decide⟩ = b2 then (1 : Int) else -1) *
        ((if (natToBits5 u.val).get ⟨1, by decide⟩ = b1 then (1 : Int) else -1) *
         (if (natToBits5 u.val).get ⟨0, by decide⟩ = b0 then (1 : Int) else -1))) = 1 := by
      decide
    have hpar' : parity4 ((if bs.get j then 1 else 0) + (if bs.get ⟨j.val + 1, by omega⟩ then 2 else 0) +
        (if bs.get ⟨j.val + 2, by omega⟩ then 4 else 0) + (if bs.get ⟨j.val + 3, by omega⟩ then 8 else 0)) = parity4 x := by
      have hmod : ∀ (b0 b1 b2 b3 b4 : Bool),
          parity4 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0)) =
          parity4 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)) := by
        decide
      have h0 := hmod (bs.get j) (bs.get ⟨j.val + 1, by omega⟩) (bs.get ⟨j.val + 2, by omega⟩)
        (bs.get ⟨j.val + 3, by omega⟩) (bs.get ⟨0, by omega⟩)
      simpa only [extract5, bits5ToNat, Bits.get, house4Wires] using h0.symm.trans hpar
    exact hbits (bs.get j) (bs.get ⟨j.val + 1, by omega⟩) (bs.get ⟨j.val + 2, by omega⟩)
      (bs.get ⟨j.val + 3, by omega⟩) ⟨x, hx⟩ hpar'
  rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
  have hre : ∀ (p q r s t : Int), p * (q * (r * s)) = 1 → p * q * r * s * t = t := by
    intro p q r s t h
    calc p * q * r * s * t = (p * (q * (r * s))) * t := by simp only [Int.mul_assoc]
    _ = 1 * t := by rw [h]
    _ = t := Int.one_mul t
  exact hre _ _ _ _ _ hprod

private theorem jwSign_add_k {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (k : Fin 4) (bs : Bits m) :
    jwSign ⟨j.val + k.val, by omega⟩ bs =
      jwSign j bs * jw4 k (bits5ToNat (extract5 (house4Wires j hj) bs)) := by
  have h4 : ∀ (k : Fin 4) (b0 b1 b2 b3 b4 : Bool),
      jw4 k ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0)) =
      match k.val with
      | 0 => 1
      | 1 => if b0 then -1 else 1
      | 2 => (if b0 then -1 else 1) * (if b1 then -1 else 1)
      | _ => (if b0 then -1 else 1) * (if b1 then -1 else 1) * (if b2 then -1 else 1) := by
    decide
  have hkw := h4 k (bs.get j) (bs.get ⟨j.val + 1, by omega⟩) (bs.get ⟨j.val + 2, by omega⟩)
    (bs.get ⟨j.val + 3, by omega⟩) (bs.get ⟨0, by omega⟩)
  change jwSign ⟨j.val + k.val, by omega⟩ bs =
    jwSign j bs * jw4 k ((if bs.get j then 1 else 0) + (if bs.get ⟨j.val + 1, by omega⟩ then 2 else 0) +
      (if bs.get ⟨j.val + 2, by omega⟩ then 4 else 0) + (if bs.get ⟨j.val + 3, by omega⟩ then 8 else 0) +
      (if bs.get ⟨0, by omega⟩ then 16 else 0))
  rw [hkw]
  rcases k with ⟨kv, hk⟩
  match kv with
  | 0 => simp [Int.mul_one]
  | 1 =>
    dsimp only
    rw [jwSign_step j.val (by omega) bs, Int.mul_comm]; rfl
  | 2 =>
    dsimp only
    rw [jwSign_step (j.val + 1) (by omega) bs, jwSign_step j.val (by omega) bs]
    change (if bs.get ⟨j.val + 1, by omega⟩ = true then (-1 : Int) else 1) *
        ((if bs.get j = true then (-1 : Int) else 1) * jwSign j bs) =
      jwSign j bs * ((if bs.get j = true then (-1 : Int) else 1) *
        (if bs.get ⟨j.val + 1, by omega⟩ = true then (-1 : Int) else 1))
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  | 3 =>
    dsimp only
    rw [jwSign_step (j.val + 2) (by omega) bs, jwSign_step (j.val + 1) (by omega) bs,
        jwSign_step j.val (by omega) bs]
    change (if bs.get ⟨j.val + 2, by omega⟩ = true then (-1 : Int) else 1) *
        ((if bs.get ⟨j.val + 1, by omega⟩ = true then (-1 : Int) else 1) *
         ((if bs.get j = true then (-1 : Int) else 1) * jwSign j bs)) =
      jwSign j bs * (((if bs.get j = true then (-1 : Int) else 1) *
        (if bs.get ⟨j.val + 1, by omega⟩ = true then (-1 : Int) else 1)) *
        (if bs.get ⟨j.val + 2, by omega⟩ = true then (-1 : Int) else 1))
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- Linear combination of applyA for the left Householder pass. -/
def house4LinA {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m) (a : Fin m) (f : Bits m → Int) (bs : Bits m) : Int :=
  if j.val ≤ a.val ∧ a.val ≤ j.val + 3 then
    2 * (jwSign a bs * f (bs.flip a)) -
      (jwSign j bs * f (bs.flip j) +
       jwSign ⟨j.val + 1, by omega⟩ bs * f (bs.flip ⟨j.val + 1, by omega⟩) +
       jwSign ⟨j.val + 2, by omega⟩ bs * f (bs.flip ⟨j.val + 2, by omega⟩) +
       jwSign ⟨j.val + 3, by omega⟩ bs * f (bs.flip ⟨j.val + 3, by omega⟩))
  else
    2 * (jwSign a bs * f (bs.flip a))

/-- Linear combination of applyB for the right Householder pass. -/
def house4LinB {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m) (b : Fin m) (f : Bits m → Int) (bs : Bits m) : Int :=
  if j.val ≤ b.val ∧ b.val ≤ j.val + 3 then
    2 * (jwSign b bs * (if bs.get b then 1 else -1) * f (bs.flip b)) -
      (jwSign j bs * (if bs.get j then 1 else -1) * f (bs.flip j) +
       jwSign ⟨j.val + 1, by omega⟩ bs * (if bs.get ⟨j.val + 1, by omega⟩ then 1 else -1) * f (bs.flip ⟨j.val + 1, by omega⟩) +
       jwSign ⟨j.val + 2, by omega⟩ bs * (if bs.get ⟨j.val + 2, by omega⟩ then 1 else -1) * f (bs.flip ⟨j.val + 2, by omega⟩) +
       jwSign ⟨j.val + 3, by omega⟩ bs * (if bs.get ⟨j.val + 3, by omega⟩ then 1 else -1) * f (bs.flip ⟨j.val + 3, by omega⟩))
  else
    2 * (jwSign b bs * (if bs.get b then 1 else -1) * f (bs.flip b))

private theorem zeroOnFirst_house4LinA {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (a : Fin m) (ha : 0 < a.val) {f : Bits m → Int} (hf : ZeroOnFirst f) :
    ZeroOnFirst (house4LinA j hj a f) := by
  intro hm bs hbs
  have hflip : ∀ (q : Fin m), 0 < q.val → f (bs.flip q) = 0 := by
    intro q hq
    apply hf hm
    rw [bits_get_flip_ne bs q ⟨0, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    exact hbs
  unfold house4LinA
  by_cases hin : j.val ≤ a.val ∧ a.val ≤ j.val + 3 <;>
    simp [hin, hflip a ha, hflip j (by omega), hflip ⟨j.val + 1, by omega⟩ (by dsimp; omega),
      hflip ⟨j.val + 2, by omega⟩ (by dsimp; omega), hflip ⟨j.val + 3, by omega⟩ (by dsimp; omega)]

private theorem zeroOnFirst_house4LinB {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (b : Fin m) (hb : 0 < b.val) {f : Bits m → Int} (hf : ZeroOnFirst f) :
    ZeroOnFirst (house4LinB j hj b f) := by
  intro hm bs hbs
  have hflip : ∀ (q : Fin m), 0 < q.val → f (bs.flip q) = 0 := by
    intro q hq
    apply hf hm
    rw [bits_get_flip_ne bs q ⟨0, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    exact hbs
  unfold house4LinB
  by_cases hin : j.val ≤ b.val ∧ b.val ≤ j.val + 3 <;>
    simp [hin, hflip b hb, hflip j (by omega), hflip ⟨j.val + 1, by omega⟩ (by dsimp; omega),
      hflip ⟨j.val + 2, by omega⟩ (by dsimp; omega), hflip ⟨j.val + 3, by omega⟩ (by dsimp; omega)]

private theorem bits5ToNat_extract5_flip_k {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (k : Fin 4) (bs : Bits m) :
    bits5ToNat (extract5 (house4Wires j hj) (bs.flip ⟨j.val + k.val, by omega⟩)) =
      bits5ToNat (extract5 (house4Wires j hj) bs) ^^^ (1 <<< k.val) := by
  have h4 : ∀ (k : Fin 4) (b0 b1 b2 b3 b4 : Bool),
      let z := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0)
      (match k.val with
       | 0 => (if !b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0)
       | 1 => (if b0 then 1 else 0) + (if !b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0)
       | 2 => (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if !b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0)
       | _ => (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if !b3 then 8 else 0) + (if b4 then 16 else 0)) =
      z ^^^ (1 <<< k.val) := by
    decide
  have hk := h4 k (bs.get j) (bs.get ⟨j.val + 1, by omega⟩) (bs.get ⟨j.val + 2, by omega⟩)
    (bs.get ⟨j.val + 3, by omega⟩) (bs.get ⟨0, by omega⟩)
  dsimp only at hk
  rcases k with ⟨kv, hkv⟩
  match kv with
  | 0 | 1 | 2 | 3 =>
    simp only [extract5, bits5ToNat, house4Wires]
    rw [bits_get_flip, bits_get_flip, bits_get_flip, bits_get_flip, bits_get_flip]
    simp only [Fin.ext_iff]
    simpa [Nat.add_zero, show ¬(j.val = j.val + 1) by omega, show ¬(j.val = j.val + 2) by omega,
      show ¬(j.val = j.val + 3) by omega, show ¬(j.val + 1 = j.val) by omega,
      show ¬(j.val + 1 = j.val + 2) by omega, show ¬(j.val + 1 = j.val + 3) by omega,
      show ¬(j.val + 2 = j.val) by omega, show ¬(j.val + 2 = j.val + 1) by omega,
      show ¬(j.val + 2 = j.val + 3) by omega, show ¬(j.val + 3 = j.val) by omega,
      show ¬(j.val + 3 = j.val + 1) by omega, show ¬(j.val + 3 = j.val + 2) by omega,
      show ¬(0 = j.val) by omega, show ¬(0 = j.val + 1) by omega,
      show ¬(0 = j.val + 2) by omega, show ¬(0 = j.val + 3) by omega] using hk

private theorem write5_flip_k {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (k : Fin 4) (bs : Bits m) (x : Nat) (hx : x < 16) :
    (write5 (house4Wires j hj) bs (natToBits5 x)).flip ⟨j.val + k.val, by omega⟩ =
      write5 (house4Wires j hj) bs (natToBits5 (x ^^^ (1 <<< k.val))) := by
  have hbit : ∀ (k : Fin 4) (x : Fin 16) (i : Fin 5),
      (natToBits5 (x.val ^^^ (1 <<< k.val))).get i =
        if i.val = k.val then !(natToBits5 x.val).get i else (natToBits5 x.val).get i := by
    decide
  apply bits_ext; intro q
  by_cases hq : ∃ i : Fin 5, q = house4Wires j hj i
  · rcases hq with ⟨i, rfl⟩
    rw [write5_get_in _ (house4Wires_inj j hj), bits_get_flip, write5_get_in _ (house4Wires_inj j hj),
        hbit k ⟨x, hx⟩ i]
    have heq_iff : (house4Wires j hj i = ⟨j.val + k.val, by omega⟩) ↔ i.val = k.val := by
      rcases i with ⟨iv, hi⟩; rcases k with ⟨kv, hk⟩
      simp only [Fin.ext_iff]
      match iv, kv with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => simp [house4Wires]
      | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3
      | 3, 0 | 3, 1 | 3, 2 | 4, 0 | 4, 1 | 4, 2 | 4, 3 => simp only [house4Wires]; omega
    by_cases hik : i.val = k.val
    · simp [heq_iff.mpr hik, hik]
    · simp [mt heq_iff.mp hik, hik]
  · have hno : ∀ i : Fin 5, house4Wires j hj i ≠ q := fun i h => hq ⟨i, h.symm⟩
    have hneq : q ≠ ⟨j.val + k.val, by omega⟩ := by
      have hwk : (⟨j.val + k.val, by omega⟩ : Fin m) = house4Wires j hj ⟨k.val, by omega⟩ := by
        rcases k with ⟨kv, hk⟩; match kv with | 0 | 1 | 2 | 3 => simp [house4Wires]
      rw [hwk]; exact (hno ⟨k.val, by omega⟩).symm
    rw [bits_get_flip_ne _ _ _ hneq, write5_get_out _ _ _ _ hno, write5_get_out _ _ _ _ hno]

private theorem write5_flip_in {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (k : Fin 4) (bs : Bits m) (u : Bits 5) :
    write5 (house4Wires j hj) (bs.flip ⟨j.val + k.val, by have := k.isLt; omega⟩) u =
      write5 (house4Wires j hj) bs u := by
  apply bits_ext; intro q
  by_cases hq : ∃ i : Fin 5, q = house4Wires j hj i
  · rcases hq with ⟨i, rfl⟩
    rw [write5_get_in _ (house4Wires_inj j hj), write5_get_in _ (house4Wires_inj j hj)]
  · have hno : ∀ i : Fin 5, house4Wires j hj i ≠ q := fun i h => hq ⟨i, h.symm⟩
    have hneq : q ≠ ⟨j.val + k.val, by have := k.isLt; omega⟩ := by
      have hwk : (⟨j.val + k.val, by have := k.isLt; omega⟩ : Fin m) = house4Wires j hj ⟨k.val, by have := k.isLt; omega⟩ := by
        rcases k with ⟨kv, hk⟩; match kv with | 0 | 1 | 2 | 3 => simp [house4Wires]
      rw [hwk]; exact (hno ⟨k.val, by have := k.isLt; omega⟩).symm
    rw [write5_get_out _ _ _ _ hno, write5_get_out _ _ _ _ hno, bits_get_flip_ne _ _ _ hneq]

private theorem sum16_xor (k : Fin 4) (g : Nat → Int) :
    sum16 (fun x => g (x ^^^ (1 <<< k.val))) = sum16 g := by
  rcases k with ⟨kv, hk⟩
  match kv with
  | 0 | 1 | 2 | 3 => unfold sum16; simp only [Nat.reduceShiftLeft, Nat.reduceXor]; omega

/-- Majorana A_a commutation with house4Gates for any a < m - 1. -/
theorem applyA_house4Gates {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (a : Fin m) (ha : 0 < a.val) (f : Bits m → Int) (hf : ZeroOnFirst f) (bs : Bits m) :
    2 * (jwSign a bs * evalVec (house4Gates j hj) f (bs.flip a)) =
      evalVec (house4Gates j hj) (house4LinA j hj a f) bs := by
  rw [evalVec_house4Gates j hj f hf (bs.flip a),
      evalVec_house4Gates j hj _ (zeroOnFirst_house4LinA j hj a ha hf) bs]
  have hanc_eq : (bs.flip a).get ⟨0, by omega⟩ = bs.get ⟨0, by omega⟩ :=
    bits_get_flip_ne bs a ⟨0, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  rw [hanc_eq]
  by_cases hanc : bs.get ⟨0, by omega⟩ = false
  · simp only [hanc, ↓reduceIte]
    by_cases hin : j.val ≤ a.val ∧ a.val ≤ j.val + 3
    · obtain ⟨k, ha_eq⟩ : ∃ k : Fin 4, a = ⟨j.val + k.val, by have := k.isLt; omega⟩ :=
        ⟨⟨a.val - j.val, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [ha_eq]
      have hy_lt : bits5ToNat (extract5 (house4Wires j hj) bs) < 16 :=
        match Nat.lt_or_ge (bits5ToNat (extract5 (house4Wires j hj) bs)) 16 with
        | Or.inl h => h
        | Or.inr h16 => by
          have ht := (bits5ToNat_ge16_iff _).mp h16
          have hbit4 : (extract5 (house4Wires j hj) bs).get ⟨4, by decide⟩ = bs.get ⟨0, by omega⟩ := rfl
          rw [hbit4, hanc] at ht; cases ht
      rw [bits5ToNat_extract5_flip_k j hj k bs, jwSign_add_k j hj k bs]
      rw [Int.mul_assoc, ← sum16_mul_left, ← sum16_mul_left, ← sum16_mul_left]
      have hlin : ∀ x < 16,
          (64 : Int) * house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x *
            house4LinA j hj ⟨j.val + k.val, by omega⟩ f (write5 (house4Wires j hj) bs (natToBits5 x)) =
          (64 : Int) * jwSign j bs *
            ((2 : Int) * (house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x * jw4 k x) *
                f (write5 (house4Wires j hj) bs (natToBits5 (x ^^^ (1 <<< k.val)))) -
             (house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x * jw4 ⟨0, by decide⟩ x *
                f (write5 (house4Wires j hj) bs (natToBits5 (x ^^^ 1))) +
              house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x * jw4 ⟨1, by decide⟩ x *
                f (write5 (house4Wires j hj) bs (natToBits5 (x ^^^ 2))) +
              house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x * jw4 ⟨2, by decide⟩ x *
                f (write5 (house4Wires j hj) bs (natToBits5 (x ^^^ 4))) +
              house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x * jw4 ⟨3, by decide⟩ x *
                f (write5 (house4Wires j hj) bs (natToBits5 (x ^^^ 8))))) := by
        intro x hx
        have hex : bits5ToNat (extract5 (house4Wires j hj) (write5 (house4Wires j hj) bs (natToBits5 x))) = x := by
          have h1 : extract5 (house4Wires j hj) (write5 (house4Wires j hj) bs (natToBits5 x)) = natToBits5 x := by
            simp only [extract5, write5_get_in _ (house4Wires_inj j hj)]
            exact bits_ext (fun ⟨i, hi⟩ => by match i with | 0 | 1 | 2 | 3 | 4 => rfl)
          rw [h1]
          have h2 : ∀ u : Fin 16, bits5ToNat (natToBits5 u.val) = u.val := by decide
          exact h2 ⟨x, hx⟩
        unfold house4LinA
        have hin' : j.val ≤ (⟨j.val + k.val, by omega⟩ : Fin m).val ∧
            (⟨j.val + k.val, by omega⟩ : Fin m).val ≤ j.val + 3 := by dsimp; omega
        simp only [hin', and_self, ↓reduceIte]
        rw [jwSign_add_k j hj k, hex,
            jwSign_write5_le j hj j hj.1 (Nat.le_refl _) bs hanc x hx,
            write5_flip_k j hj k bs x hx]
        have h0 := jwSign_add_k j hj ⟨0, by decide⟩ (write5 (house4Wires j hj) bs (natToBits5 x))
        have h1 := jwSign_add_k j hj ⟨1, by decide⟩ (write5 (house4Wires j hj) bs (natToBits5 x))
        have h2 := jwSign_add_k j hj ⟨2, by decide⟩ (write5 (house4Wires j hj) bs (natToBits5 x))
        have h3 := jwSign_add_k j hj ⟨3, by decide⟩ (write5 (house4Wires j hj) bs (natToBits5 x))
        rw [hex, jwSign_write5_le j hj j hj.1 (Nat.le_refl _) bs hanc x hx] at h0 h1 h2 h3
        have hf0 := write5_flip_k j hj ⟨0, by decide⟩ bs x hx
        have hf1 := write5_flip_k j hj ⟨1, by decide⟩ bs x hx
        have hf2 := write5_flip_k j hj ⟨2, by decide⟩ bs x hx
        have hf3 := write5_flip_k j hj ⟨3, by decide⟩ bs x hx
        simp only [Nat.add_zero] at h0 hf0
        rw [h1, h2, h3, hf0, hf1, hf2, hf3]
        have hjw0 : jw4 ⟨0, by decide⟩ x = 1 := rfl
        rw [hjw0, Int.mul_one]
        have hring : ∀ (M J a1 a2 a3 ak f0 f1 f2 f3 fk : Int),
            64 * M * (2 * (J * ak * fk) - (J * f0 + J * a1 * f1 + J * a2 * f2 + J * a3 * f3)) =
            64 * J * (2 * (M * ak) * fk - (M * f0 + M * a1 * f1 + M * a2 * f2 + M * a3 * f3)) := by
          intro M J a1 a2 a3 ak f0 f1 f2 f3 fk
          simp only [Int.mul_sub, Int.mul_add, Int.mul_assoc, Int.mul_left_comm]
        exact hring _ _ _ _ _ _ _ _ _ _ _
      rw [sum16_congr hlin]
      have hrhs_xor : ∀ (g0 g1 g2 g3 gk : Nat → Int),
          sum16 (fun x => (64 : Int) * jwSign j bs * (gk x - (g0 x + g1 x + g2 x + g3 x))) =
          sum16 (fun x => (64 : Int) * jwSign j bs *
            (gk (x ^^^ (1 <<< k.val)) -
              (g0 (x ^^^ 1) + g1 (x ^^^ 2) + g2 (x ^^^ 4) + g3 (x ^^^ 8)))) := by
        intro g0 g1 g2 g3 gk
        have hsplit : ∀ (u0 u1 u2 u3 uk : Nat → Int),
            sum16 (fun x => (64 : Int) * jwSign j bs * (uk x - (u0 x + u1 x + u2 x + u3 x))) =
            (64 : Int) * jwSign j bs * (sum16 uk - (sum16 u0 + sum16 u1 + sum16 u2 + sum16 u3)) := by
          intro u0 u1 u2 u3 uk; unfold sum16; simp only [Int.mul_sub, Int.mul_add]; omega
        rw [hsplit, hsplit, ← sum16_xor k gk, ← sum16_xor ⟨0, by decide⟩ g0,
            ← sum16_xor ⟨1, by decide⟩ g1, ← sum16_xor ⟨2, by decide⟩ g2,
            ← sum16_xor ⟨3, by decide⟩ g3]
        rfl
      rw [hrhs_xor]
      have hxor_inv : ∀ (i : Fin 4) (x : Fin 16), (x.val ^^^ (1 <<< i.val)) ^^^ (1 <<< i.val) = x.val := by decide
      apply sum16_congr; intro x hx
      rw [write5_flip_in j hj k bs (natToBits5 x)]
      have hx0 : (x ^^^ 1) ^^^ 1 = x := hxor_inv ⟨0, by decide⟩ ⟨x, hx⟩
      have hx1 : (x ^^^ 2) ^^^ 2 = x := hxor_inv ⟨1, by decide⟩ ⟨x, hx⟩
      have hx2 : (x ^^^ 4) ^^^ 4 = x := hxor_inv ⟨2, by decide⟩ ⟨x, hx⟩
      have hx3 : (x ^^^ 8) ^^^ 8 = x := hxor_inv ⟨3, by decide⟩ ⟨x, hx⟩
      have hxk : (x ^^^ (1 <<< k.val)) ^^^ (1 <<< k.val) = x := hxor_inv k ⟨x, hx⟩
      rw [hx0, hx1, hx2, hx3, hxk]
      have hcomm := house4Mat_comm_A k ⟨bits5ToNat (extract5 (house4Wires j hj) bs), hy_lt⟩ ⟨x, hx⟩
      dsimp only at hcomm
      have hstep :
          (2 : Int) * (jwSign j bs * (jw4 k (bits5ToNat (extract5 (house4Wires j hj) bs)) *
            ((64 : Int) * house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs) ^^^ (1 <<< k.val)) x *
              f (write5 (house4Wires j hj) bs (natToBits5 x))))) =
          (64 : Int) * jwSign j bs *
            ((2 : Int) * (jw4 k (bits5ToNat (extract5 (house4Wires j hj) bs)) *
              house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs) ^^^ (1 <<< k.val)) x)) *
            f (write5 (house4Wires j hj) bs (natToBits5 x)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      have hcomm' : (2 : Int) * (jw4 k (bits5ToNat (extract5 (house4Wires j hj) bs)) *
          house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs) ^^^ (1 <<< k.val)) x) =
        (2 : Int) * (house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) (x ^^^ (1 <<< k.val)) *
          jw4 k (x ^^^ (1 <<< k.val))) -
        (house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) (x ^^^ 1) * jw4 ⟨0, by decide⟩ (x ^^^ 1) +
         house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) (x ^^^ 2) * jw4 ⟨1, by decide⟩ (x ^^^ 2) +
         house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) (x ^^^ 4) * jw4 ⟨2, by decide⟩ (x ^^^ 4) +
         house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) (x ^^^ 8) * jw4 ⟨3, by decide⟩ (x ^^^ 8)) := hcomm
      rw [hstep, hcomm']
      have hfin : ∀ (J A B C D E F : Int),
          (64 : Int) * J * ((2 : Int) * A - (B + C + D + E)) * F =
          (64 : Int) * J * ((2 : Int) * A * F - (B * F + C * F + D * F + E * F)) := by
        intro J A B C D E F
        simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul, Int.mul_assoc, Int.mul_left_comm]
      exact hfin _ _ _ _ _ _ _
    · have ha_out : (a.val < j.val ∨ j.val + 3 < a.val) ∧ 0 < a.val := by omega
      rw [extract5_flip_out j hj a ha_out bs, ← sum16_mul_left, ← sum16_mul_left]
      apply sum16_congr; intro x hx
      rw [write5_flip_out j hj a ha_out bs (natToBits5 x)]
      unfold house4LinA
      simp only [hin, ↓reduceIte]
      by_cases hM : house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x = 0
      · simp [hM]
      · have hjw : jwSign a (write5 (house4Wires j hj) bs (natToBits5 x)) = jwSign a bs := by
          rcases ha_out.1 with hlt | hgt
          · exact jwSign_write5_le j hj a ha (by omega) bs hanc x hx
          · have hy_lt : bits5ToNat (extract5 (house4Wires j hj) bs) < 16 :=
              match Nat.lt_or_ge (bits5ToNat (extract5 (house4Wires j hj) bs)) 16 with
              | Or.inl h => h
              | Or.inr h16 => by
                have ht := (bits5ToNat_ge16_iff _).mp h16
                have hbit4 : (extract5 (house4Wires j hj) bs).get ⟨4, by decide⟩ = bs.get ⟨0, by omega⟩ := rfl
                rw [hbit4, hanc] at ht; cases ht
            have hpar := house4Mat_parity ⟨bits5ToNat (extract5 (house4Wires j hj) bs), hy_lt⟩ ⟨x, hx⟩ hM
            exact jwSign_write5_gt j hj a hgt ha bs hanc x hx hpar
        rw [hjw]
        simp only [Int.mul_assoc, Int.mul_left_comm]
  · simp [hanc]

/-- Majorana B_b commutation with house4Gates for any b < m - 1. -/
theorem applyB_house4Gates {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (b : Fin m) (hb : 0 < b.val) (f : Bits m → Int) (hf : ZeroOnFirst f) (bs : Bits m) :
    2 * (jwSign b bs * (if bs.get b then 1 else -1) * evalVec (house4Gates j hj) f (bs.flip b)) =
      evalVec (house4Gates j hj) (house4LinB j hj b f) bs := by
  rw [evalVec_house4Gates j hj f hf (bs.flip b),
      evalVec_house4Gates j hj _ (zeroOnFirst_house4LinB j hj b hb hf) bs]
  have hanc_eq : (bs.flip b).get ⟨0, by omega⟩ = bs.get ⟨0, by omega⟩ :=
    bits_get_flip_ne bs b ⟨0, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  rw [hanc_eq]
  by_cases hanc : bs.get ⟨0, by omega⟩ = false
  · simp only [hanc, ↓reduceIte]
    by_cases hin : j.val ≤ b.val ∧ b.val ≤ j.val + 3
    · obtain ⟨k, hb_eq⟩ : ∃ k : Fin 4, b = ⟨j.val + k.val, by have := k.isLt; omega⟩ :=
        ⟨⟨b.val - j.val, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hb_eq]
      have hy_lt : bits5ToNat (extract5 (house4Wires j hj) bs) < 16 :=
        match Nat.lt_or_ge (bits5ToNat (extract5 (house4Wires j hj) bs)) 16 with
        | Or.inl h => h
        | Or.inr h16 => by
          have ht := (bits5ToNat_ge16_iff _).mp h16
          have hbit4 : (extract5 (house4Wires j hj) bs).get ⟨4, by decide⟩ = bs.get ⟨0, by omega⟩ := rfl
          rw [hbit4, hanc] at ht; cases ht
      have htest : ∀ (i : Fin 4) (s : Bits m),
          (bits5ToNat (extract5 (house4Wires j hj) s)).testBit i.val = s.get ⟨j.val + i.val, by omega⟩ := by
        intro i s
        have h4 : ∀ (i : Fin 4) (b0 b1 b2 b3 b4 : Bool),
            ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0)).testBit i.val =
            match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3 := by decide
        have hi := h4 i (s.get j) (s.get ⟨j.val + 1, by omega⟩) (s.get ⟨j.val + 2, by omega⟩)
          (s.get ⟨j.val + 3, by omega⟩) (s.get ⟨0, by omega⟩)
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 | 1 | 2 | 3 => simpa [extract5, bits5ToNat, house4Wires, Bits.get] using hi
      rw [bits5ToNat_extract5_flip_k j hj k bs, jwSign_add_k j hj k bs, ← htest k bs]
      rw [Int.mul_assoc, Int.mul_assoc, ← sum16_mul_left, ← sum16_mul_left, ← sum16_mul_left, ← sum16_mul_left]
      let sB : Fin 4 → Nat → Int := fun i z => jw4 i z * (if z.testBit i.val then 1 else -1)
      have hlin : ∀ x < 16,
          (64 : Int) * house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x *
            house4LinB j hj ⟨j.val + k.val, by omega⟩ f (write5 (house4Wires j hj) bs (natToBits5 x)) =
          (64 : Int) * jwSign j bs *
            ((2 : Int) * (house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x * sB k x) *
                f (write5 (house4Wires j hj) bs (natToBits5 (x ^^^ (1 <<< k.val)))) -
             (house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x * sB ⟨0, by decide⟩ x *
                f (write5 (house4Wires j hj) bs (natToBits5 (x ^^^ 1))) +
              house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x * sB ⟨1, by decide⟩ x *
                f (write5 (house4Wires j hj) bs (natToBits5 (x ^^^ 2))) +
              house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x * sB ⟨2, by decide⟩ x *
                f (write5 (house4Wires j hj) bs (natToBits5 (x ^^^ 4))) +
              house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x * sB ⟨3, by decide⟩ x *
                f (write5 (house4Wires j hj) bs (natToBits5 (x ^^^ 8))))) := by
        intro x hx
        have hex : bits5ToNat (extract5 (house4Wires j hj) (write5 (house4Wires j hj) bs (natToBits5 x))) = x := by
          have h1 : extract5 (house4Wires j hj) (write5 (house4Wires j hj) bs (natToBits5 x)) = natToBits5 x := by
            simp only [extract5, write5_get_in _ (house4Wires_inj j hj)]
            exact bits_ext (fun ⟨i, hi⟩ => by match i with | 0 | 1 | 2 | 3 | 4 => rfl)
          rw [h1]
          have h2 : ∀ u : Fin 16, bits5ToNat (natToBits5 u.val) = u.val := by decide
          exact h2 ⟨x, hx⟩
        unfold house4LinB
        have hin' : j.val ≤ (⟨j.val + k.val, by omega⟩ : Fin m).val ∧
            (⟨j.val + k.val, by omega⟩ : Fin m).val ≤ j.val + 3 := by dsimp; omega
        simp only [hin', and_self, ↓reduceIte]
        have htk := htest k (write5 (house4Wires j hj) bs (natToBits5 x))
        have ht0 := htest ⟨0, by decide⟩ (write5 (house4Wires j hj) bs (natToBits5 x))
        have ht1 := htest ⟨1, by decide⟩ (write5 (house4Wires j hj) bs (natToBits5 x))
        have ht2 := htest ⟨2, by decide⟩ (write5 (house4Wires j hj) bs (natToBits5 x))
        have ht3 := htest ⟨3, by decide⟩ (write5 (house4Wires j hj) bs (natToBits5 x))
        rw [hex] at htk ht0 ht1 ht2 ht3
        simp only [Nat.add_zero] at ht0
        rw [← htk, ← ht0, ← ht1, ← ht2, ← ht3]
        have h0 := jwSign_add_k j hj ⟨0, by decide⟩ (write5 (house4Wires j hj) bs (natToBits5 x))
        have h1 := jwSign_add_k j hj ⟨1, by decide⟩ (write5 (house4Wires j hj) bs (natToBits5 x))
        have h2 := jwSign_add_k j hj ⟨2, by decide⟩ (write5 (house4Wires j hj) bs (natToBits5 x))
        have h3 := jwSign_add_k j hj ⟨3, by decide⟩ (write5 (house4Wires j hj) bs (natToBits5 x))
        have hk' := jwSign_add_k j hj k (write5 (house4Wires j hj) bs (natToBits5 x))
        rw [hex, jwSign_write5_le j hj j hj.1 (Nat.le_refl _) bs hanc x hx] at h0 h1 h2 h3 hk'
        have hf0 := write5_flip_k j hj ⟨0, by decide⟩ bs x hx
        have hf1 := write5_flip_k j hj ⟨1, by decide⟩ bs x hx
        have hf2 := write5_flip_k j hj ⟨2, by decide⟩ bs x hx
        have hf3 := write5_flip_k j hj ⟨3, by decide⟩ bs x hx
        have hfk := write5_flip_k j hj k bs x hx
        simp only [Nat.add_zero] at h0 hf0
        rw [hk', h0, h1, h2, h3, hfk, hf0, hf1, hf2, hf3]
        dsimp only [sB]
        have hring : ∀ (M J a0 a1 a2 a3 ak t0 t1 t2 t3 tk f0 f1 f2 f3 fk : Int),
            64 * M * (2 * (J * ak * tk * fk) - (J * a0 * t0 * f0 + J * a1 * t1 * f1 + J * a2 * t2 * f2 + J * a3 * t3 * f3)) =
            64 * J * (2 * (M * (ak * tk)) * fk - (M * (a0 * t0) * f0 + M * (a1 * t1) * f1 + M * (a2 * t2) * f2 + M * (a3 * t3) * f3)) := by
          intro M J a0 a1 a2 a3 ak t0 t1 t2 t3 tk f0 f1 f2 f3 fk
          simp only [Int.mul_sub, Int.mul_add, Int.mul_assoc, Int.mul_left_comm]
        exact hring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [sum16_congr hlin]
      have hrhs_xor : ∀ (g0 g1 g2 g3 gk : Nat → Int),
          sum16 (fun x => (64 : Int) * jwSign j bs * (gk x - (g0 x + g1 x + g2 x + g3 x))) =
          sum16 (fun x => (64 : Int) * jwSign j bs *
            (gk (x ^^^ (1 <<< k.val)) -
              (g0 (x ^^^ 1) + g1 (x ^^^ 2) + g2 (x ^^^ 4) + g3 (x ^^^ 8)))) := by
        intro g0 g1 g2 g3 gk
        have hsplit : ∀ (u0 u1 u2 u3 uk : Nat → Int),
            sum16 (fun x => (64 : Int) * jwSign j bs * (uk x - (u0 x + u1 x + u2 x + u3 x))) =
            (64 : Int) * jwSign j bs * (sum16 uk - (sum16 u0 + sum16 u1 + sum16 u2 + sum16 u3)) := by
          intro u0 u1 u2 u3 uk; unfold sum16; simp only [Int.mul_sub, Int.mul_add]; omega
        rw [hsplit, hsplit, ← sum16_xor k gk, ← sum16_xor ⟨0, by decide⟩ g0,
            ← sum16_xor ⟨1, by decide⟩ g1, ← sum16_xor ⟨2, by decide⟩ g2,
            ← sum16_xor ⟨3, by decide⟩ g3]
        rfl
      rw [hrhs_xor]
      have hxor_inv : ∀ (i : Fin 4) (x : Fin 16), (x.val ^^^ (1 <<< i.val)) ^^^ (1 <<< i.val) = x.val := by decide
      apply sum16_congr; intro x hx
      rw [write5_flip_in j hj k bs (natToBits5 x)]
      have hx0 : (x ^^^ 1) ^^^ 1 = x := hxor_inv ⟨0, by decide⟩ ⟨x, hx⟩
      have hx1 : (x ^^^ 2) ^^^ 2 = x := hxor_inv ⟨1, by decide⟩ ⟨x, hx⟩
      have hx2 : (x ^^^ 4) ^^^ 4 = x := hxor_inv ⟨2, by decide⟩ ⟨x, hx⟩
      have hx3 : (x ^^^ 8) ^^^ 8 = x := hxor_inv ⟨3, by decide⟩ ⟨x, hx⟩
      have hxk : (x ^^^ (1 <<< k.val)) ^^^ (1 <<< k.val) = x := hxor_inv k ⟨x, hx⟩
      rw [hx0, hx1, hx2, hx3, hxk]
      have hcomm := house4Mat_comm_B k ⟨bits5ToNat (extract5 (house4Wires j hj) bs), hy_lt⟩ ⟨x, hx⟩
      dsimp only at hcomm
      have hstep :
          (2 : Int) * (jwSign j bs * (jw4 k (bits5ToNat (extract5 (house4Wires j hj) bs)) *
            ((if (bits5ToNat (extract5 (house4Wires j hj) bs)).testBit k.val = true then (1 : Int) else -1) *
            ((64 : Int) * house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs) ^^^ (1 <<< k.val)) x *
              f (write5 (house4Wires j hj) bs (natToBits5 x)))))) =
          (64 : Int) * jwSign j bs *
            ((2 : Int) * (sB k (bits5ToNat (extract5 (house4Wires j hj) bs)) *
              house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs) ^^^ (1 <<< k.val)) x)) *
            f (write5 (house4Wires j hj) bs (natToBits5 x)) := by
        dsimp only [sB]; simp only [Int.mul_assoc, Int.mul_left_comm]
      have hcomm' : (2 : Int) * (sB k (bits5ToNat (extract5 (house4Wires j hj) bs)) *
          house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs) ^^^ (1 <<< k.val)) x) =
        (2 : Int) * (house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) (x ^^^ (1 <<< k.val)) *
          sB k (x ^^^ (1 <<< k.val))) -
        (house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) (x ^^^ 1) * sB ⟨0, by decide⟩ (x ^^^ 1) +
         house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) (x ^^^ 2) * sB ⟨1, by decide⟩ (x ^^^ 2) +
         house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) (x ^^^ 4) * sB ⟨2, by decide⟩ (x ^^^ 4) +
         house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) (x ^^^ 8) * sB ⟨3, by decide⟩ (x ^^^ 8)) := hcomm
      rw [hstep, hcomm']
      have hfin : ∀ (J A B C D E F : Int),
          (64 : Int) * J * ((2 : Int) * A - (B + C + D + E)) * F =
          (64 : Int) * J * ((2 : Int) * A * F - (B * F + C * F + D * F + E * F)) := by
        intro J A B C D E F
        simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul, Int.mul_assoc, Int.mul_left_comm]
      exact hfin _ _ _ _ _ _ _
    · have hb_out : (b.val < j.val ∨ j.val + 3 < b.val) ∧ 0 < b.val := by omega
      rw [extract5_flip_out j hj b hb_out bs, ← sum16_mul_left, ← sum16_mul_left]
      apply sum16_congr; intro x hx
      rw [write5_flip_out j hj b hb_out bs (natToBits5 x)]
      unfold house4LinB
      simp only [hin, ↓reduceIte]
      have hgetb : (write5 (house4Wires j hj) bs (natToBits5 x)).get b = bs.get b := by
        apply write5_get_out
        intro ⟨iv, hi⟩ heq
        have hv := congrArg Fin.val heq
        match iv with
        | 0 | 1 | 2 | 3 | 4 => simp only [house4Wires] at hv; omega
      rw [hgetb]
      by_cases hM : house4Mat (bits5ToNat (extract5 (house4Wires j hj) bs)) x = 0
      · simp [hM]
      · have hjw : jwSign b (write5 (house4Wires j hj) bs (natToBits5 x)) = jwSign b bs := by
          rcases hb_out.1 with hlt | hgt
          · exact jwSign_write5_le j hj b hb (by omega) bs hanc x hx
          · have hy_lt : bits5ToNat (extract5 (house4Wires j hj) bs) < 16 :=
              match Nat.lt_or_ge (bits5ToNat (extract5 (house4Wires j hj) bs)) 16 with
              | Or.inl h => h
              | Or.inr h16 => by
                have ht := (bits5ToNat_ge16_iff _).mp h16
                have hbit4 : (extract5 (house4Wires j hj) bs).get ⟨4, by decide⟩ = bs.get ⟨0, by omega⟩ := rfl
                rw [hbit4, hanc] at ht; cases ht
            have hpar := house4Mat_parity ⟨bits5ToNat (extract5 (house4Wires j hj) bs), hy_lt⟩ ⟨x, hx⟩ hM
            exact jwSign_write5_gt j hj b hgt hb bs hanc x hx hpar
        rw [hjw]
        simp only [Int.mul_assoc, Int.mul_left_comm]
  · simp [hanc]

/-- Exact Hadamard count of house4Gates. -/
theorem hCount_house4Gates {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m) :
    hCount (house4Gates j hj) = 14 := by
  have hmap : ∀ (gs : List (QGate 5)),
      hCount (gs.map (liftGate5 (house4Wires j hj) (house4Wires_inj j hj))) = hCount gs := by
    intro gs; induction gs with
    | nil => rfl
    | cons g rest ih => cases g <;> simp [hCount, liftGate5, ih]
  rw [house4Gates, hmap]
  have happ : ∀ (l1 l2 : List (QGate 5)), hCount (l1 ++ l2) = hCount l1 + hCount l2 := by
    intro l1 l2; induction l1 with
    | nil => simp [hCount]
    | cons g r ih => cases g <;> simp [hCount, ih] <;> omega
  have hrev : ∀ (l : List (QGate 5)), hCount l.reverse = hCount l := by
    intro l; induction l with
    | nil => rfl
    | cons g r ih =>
      rw [List.reverse_cons, happ, ih]
      cases g <;> simp [hCount] <;> omega
  rw [house4Gates5, happ, happ, happ, happ, hrev]
  have hp : hCount pAllGates5 = 0 := rfl
  have hc : hCount ch02Gates5 = 4 := rfl
  have hs : hCount sGates5 = 6 := rfl
  rw [hp, hc, hs]

/-- Exact covariance-matrix evolution for mgHouse4:
    4 * covMat (evalQGates (opGates (.mgHouse4 j hj)) st) a b =
      2^14 * stepCovMat (.mgHouse4 j hj) (covMat st) a b. -/
theorem covMat_mgHouse4 {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m)
    (st : QState m) (hst : ZeroOnFirst st.amp) (a b : Fin m) :
    4 * covMat (evalQGates (opGates (.mgHouse4 j hj)) st) a b =
      ((2 ^ opHCount (.mgHouse4 j hj) : Nat) : Int) * stepCovMat (.mgHouse4 j hj) (covMat st) a b := by
  have hamp : (evalQGates (opGates (.mgHouse4 j hj)) st).amp = evalVec (house4Gates j hj) st.amp :=
    evalVec_eq_amp (house4Gates j hj) st
  have hlast_out : ZeroOnFirst (evalVec (house4Gates j hj) st.amp) := zeroOnFirst_house4Gates j hj hst
  have hcross_ab : ∀ (f : Bits m → Int), ZeroOnFirst f →
      ∀ (p q : Fin m), p.val = 0 → 0 < q.val →
      innerInt (fun bs => jwSign p bs * f (bs.flip p))
               (fun bs => jwSign q bs * (if bs.get q then 1 else -1) * f (bs.flip q)) = 0 := by
    intro f hf p q hp hq
    unfold innerInt
    have h0 : ∀ bs : Bits m,
        (jwSign p bs * f (bs.flip p)) * (jwSign q bs * (if bs.get q then 1 else -1) * f (bs.flip q)) = 0 := by
      intro bs
      by_cases hbit : bs.get ⟨0, by omega⟩ = true
      · have hf2 : f (bs.flip q) = 0 := by
          apply hf (by omega)
          rw [bits_get_flip_ne bs q ⟨0, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          exact hbit
        simp [hf2]
      · have hfalse : bs.get ⟨0, by omega⟩ = false := by cases h : bs.get ⟨0, by omega⟩ <;> simp_all
        have hf1 : f (bs.flip p) = 0 := by
          apply hf (by omega)
          have hpeq : (⟨0, by omega⟩ : Fin m) = p := Fin.ext (by dsimp; omega)
          rw [hpeq, bits_get_flip_eq, ← hpeq, hfalse]; rfl
        simp [hf1]
    have hsum0 : ∀ {k : Nat} (g : Bits k → Int), (∀ x, g x = 0) → sumOverInt k g = 0 := by
      intro k; induction k with
      | zero => intro g hg; exact hg .nil
      | succ k ih => intro g hg; simp [sumOverInt, ih _ (fun x => hg _)]
    exact hsum0 _ h0
  have hcross_ba : ∀ (f : Bits m → Int), ZeroOnFirst f →
      ∀ (p q : Fin m), 0 < p.val → q.val = 0 →
      innerInt (fun bs => jwSign p bs * f (bs.flip p))
               (fun bs => jwSign q bs * (if bs.get q then 1 else -1) * f (bs.flip q)) = 0 := by
    intro f hf p q hp hq
    unfold innerInt
    have h0 : ∀ bs : Bits m,
        (jwSign p bs * f (bs.flip p)) * (jwSign q bs * (if bs.get q then 1 else -1) * f (bs.flip q)) = 0 := by
      intro bs
      by_cases hbit : bs.get ⟨0, by omega⟩ = true
      · have hf1 : f (bs.flip p) = 0 := by
          apply hf (by omega)
          rw [bits_get_flip_ne bs p ⟨0, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          exact hbit
        simp [hf1]
      · have hfalse : bs.get ⟨0, by omega⟩ = false := by cases h : bs.get ⟨0, by omega⟩ <;> simp_all
        have hf2 : f (bs.flip q) = 0 := by
          apply hf (by omega)
          have hqeq : (⟨0, by omega⟩ : Fin m) = q := Fin.ext (by dsimp; omega)
          rw [hqeq, bits_get_flip_eq, ← hqeq, hfalse]; rfl
        simp [hf2]
    have hsum0 : ∀ {k : Nat} (g : Bits k → Int), (∀ x, g x = 0) → sumOverInt k g = 0 := by
      intro k; induction k with
      | zero => intro g hg; exact hg .nil
      | succ k ih => intro g hg; simp [sumOverInt, ih _ (fun x => hg _)]
    exact hsum0 _ h0
  by_cases ha : 0 < a.val
  · by_cases hb : 0 < b.val
    · have h4cov : 4 * covMat (evalQGates (opGates (.mgHouse4 j hj)) st) a b =
          innerInt (fun bs => 2 * (jwSign a bs * evalVec (house4Gates j hj) st.amp (bs.flip a)))
                   (fun bs => 2 * (jwSign b bs * (if bs.get b then 1 else -1) * evalVec (house4Gates j hj) st.amp (bs.flip b))) := by
        unfold covMat innerInt applyA applyB
        rw [hamp, ← sumOverInt_mul_left]
        apply sumOverInt_congr; intro bs; dsimp only
        have h4 : ∀ (u v : Int), (2 * u) * (2 * v) = 4 * (u * v) := by
          intro u v
          calc (2 * u) * (2 * v) = (2 * 2) * (u * v) := by simp only [Int.mul_assoc, Int.mul_left_comm]
            _ = 4 * (u * v) := rfl
        exact (h4 _ _).symm
      rw [h4cov]
      have heqA : (fun bs => 2 * (jwSign a bs * evalVec (house4Gates j hj) st.amp (bs.flip a))) =
          evalVec (house4Gates j hj) (house4LinA j hj a st.amp) :=
        funext (applyA_house4Gates j hj a ha st.amp hst)
      have heqB : (fun bs => 2 * (jwSign b bs * (if bs.get b then 1 else -1) * evalVec (house4Gates j hj) st.amp (bs.flip b))) =
          evalVec (house4Gates j hj) (house4LinB j hj b st.amp) :=
        funext (applyB_house4Gates j hj b hb st.amp hst)
      rw [heqA, heqB, innerInt_evalVec, hCount_house4Gates j hj]
      change ((2 ^ 14 : Nat) : Int) * innerInt (house4LinA j hj a st.amp) (house4LinB j hj b st.amp) =
        ((2 ^ 14 : Nat) : Int) * house4Right j (by omega) (house4Left j (by omega) (covMat st)) a b
      congr 1
      have hlin_in : ∀ (p : Fin m) (q : Fin m),
          innerInt (fun bs => jwSign p bs * st.amp (bs.flip p))
                   (fun bs => jwSign q bs * (if bs.get q then 1 else -1) * st.amp (bs.flip q)) =
          covMat st p q := fun _ _ => rfl
      have haddL : ∀ (f1 f2 g : Bits m → Int), innerInt (fun x => f1 x + f2 x) g = innerInt f1 g + innerInt f2 g := by
        intro f1 f2 g; unfold innerInt
        rw [← sumOverInt_add]; apply sumOverInt_congr; intro bs; rw [Int.add_mul]
      have hsubL : ∀ (f1 f2 g : Bits m → Int), innerInt (fun x => f1 x - f2 x) g = innerInt f1 g - innerInt f2 g := by
        intro f1 f2 g; unfold innerInt
        rw [← sumOverInt_sub]; apply sumOverInt_congr; intro bs; rw [Int.sub_mul]
      have hsmulL : ∀ (c : Int) (f g : Bits m → Int), innerInt (fun x => c * f x) g = c * innerInt f g := by
        intro c f g; unfold innerInt
        rw [← sumOverInt_mul_left]; apply sumOverInt_congr; intro bs; rw [Int.mul_assoc]
      have haddR : ∀ (f g1 g2 : Bits m → Int), innerInt f (fun x => g1 x + g2 x) = innerInt f g1 + innerInt f g2 := by
        intro f g1 g2; unfold innerInt
        rw [← sumOverInt_add]; apply sumOverInt_congr; intro bs; rw [Int.mul_add]
      have hsubR : ∀ (f g1 g2 : Bits m → Int), innerInt f (fun x => g1 x - g2 x) = innerInt f g1 - innerInt f g2 := by
        intro f g1 g2; unfold innerInt
        rw [← sumOverInt_sub]; apply sumOverInt_congr; intro bs; rw [Int.mul_sub]
      have hsmulR : ∀ (c : Int) (f g : Bits m → Int), innerInt f (fun x => c * g x) = c * innerInt f g := by
        intro c f g; unfold innerInt
        rw [← sumOverInt_mul_left]; apply sumOverInt_congr; intro bs; rw [Int.mul_left_comm]
      have hleft : ∀ (q : Fin m),
          innerInt (house4LinA j hj a st.amp) (fun bs => jwSign q bs * (if bs.get q then 1 else -1) * st.amp (bs.flip q)) =
          house4Left j (by omega) (covMat st) a q := by
        intro q
        unfold house4LinA house4Left
        by_cases hina : j.val ≤ a.val ∧ a.val ≤ j.val + 3
        · simp only [hina, and_self, ↓reduceIte]
          rw [hsubL, hsmulL, haddL, haddL, haddL, hlin_in, hlin_in, hlin_in, hlin_in, hlin_in]
        · simp only [hina, ↓reduceIte]
          rw [hsmulL, hlin_in]
      unfold house4LinB house4Right
      by_cases hinb : j.val ≤ b.val ∧ b.val ≤ j.val + 3
      · simp only [hinb, and_self, ↓reduceIte]
        rw [hsubR, hsmulR, haddR, haddR, haddR, hleft, hleft, hleft, hleft, hleft]
      · simp only [hinb, ↓reduceIte]
        rw [hsmulR, hleft]
    · have hb_eq : b.val = 0 := by omega
      have hlhs : covMat (evalQGates (opGates (.mgHouse4 j hj)) st) a b = 0 := by
        unfold covMat applyA applyB; rw [hamp]
        exact hcross_ba _ hlast_out a b ha hb_eq
      have hrhs : stepCovMat (.mgHouse4 j hj) (covMat st) a b = 0 := by
        unfold stepCovMat house4Right house4Left
        have hnb : ¬ (j.val ≤ b.val ∧ b.val ≤ j.val + 3) := by omega
        simp only [hnb, ↓reduceIte]
        have hz : ∀ p : Fin m, 0 < p.val → covMat st p b = 0 := fun p hp =>
          hcross_ba st.amp hst p b hp hb_eq
        by_cases hina : j.val ≤ a.val ∧ a.val ≤ j.val + 3 <;>
          simp [hina, hz a ha, hz j (by omega), hz ⟨j.val + 1, by omega⟩ (by dsimp; omega),
            hz ⟨j.val + 2, by omega⟩ (by dsimp; omega), hz ⟨j.val + 3, by omega⟩ (by dsimp; omega)]
      rw [hlhs, hrhs]; simp
  · have ha_eq : a.val = 0 := by omega
    by_cases hb : 0 < b.val
    · have hlhs : covMat (evalQGates (opGates (.mgHouse4 j hj)) st) a b = 0 := by
        unfold covMat applyA applyB; rw [hamp]
        exact hcross_ab _ hlast_out a b ha_eq hb
      have hrhs : stepCovMat (.mgHouse4 j hj) (covMat st) a b = 0 := by
        unfold stepCovMat house4Right house4Left
        have hna : ¬ (j.val ≤ a.val ∧ a.val ≤ j.val + 3) := by omega
        simp only [hna, ↓reduceIte]
        have hz : ∀ q : Fin m, 0 < q.val → covMat st a q = 0 := fun q hq =>
          hcross_ab st.amp hst a q ha_eq hq
        by_cases hinb : j.val ≤ b.val ∧ b.val ≤ j.val + 3 <;>
          simp [hinb, hz b hb, hz j (by omega), hz ⟨j.val + 1, by omega⟩ (by dsimp; omega),
            hz ⟨j.val + 2, by omega⟩ (by dsimp; omega), hz ⟨j.val + 3, by omega⟩ (by dsimp; omega)]
      rw [hlhs, hrhs]; simp
    · have hb_eq : b.val = 0 := by omega
      have hdiag : ∀ (f : Bits m → Int), ZeroOnFirst f →
          innerInt (fun bs => jwSign a bs * f (bs.flip a))
                   (fun bs => jwSign b bs * (if bs.get b then 1 else -1) * f (bs.flip b)) =
          innerInt f f := by
        intro f hf
        have hab : a = b := Fin.ext (by omega)
        subst hab
        unfold innerInt
        rw [← sumOverInt_flip (f := fun bs => (jwSign a bs * f (bs.flip a)) * (jwSign a bs * (if bs.get a then 1 else -1) * f (bs.flip a))) a]
        apply sumOverInt_congr; intro bs
        have hsq := jwSign_sq a (bs.flip a)
        rw [Bits.flip_flip, bits_get_flip_eq]
        by_cases hbit : bs.get a = true
        · have hf0 : f bs = 0 := hf (by omega) bs (by
            have : (⟨0, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
            rw [this]; exact hbit)
          simp [hf0]
        · have hfalse : bs.get a = false := by cases h : bs.get a <;> simp_all
          simp only [hfalse, Bool.not_false, ↓reduceIte, Int.mul_one]
          calc jwSign a (bs.flip a) * f bs * (jwSign a (bs.flip a) * f bs)
              = (jwSign a (bs.flip a) * jwSign a (bs.flip a)) * (f bs * f bs) := by simp only [Int.mul_assoc, Int.mul_left_comm]
            _ = 1 * (f bs * f bs) := by rw [hsq]
            _ = f bs * f bs := Int.one_mul _
      have hlhs : covMat (evalQGates (opGates (.mgHouse4 j hj)) st) a b =
          innerInt (evalVec (house4Gates j hj) st.amp) (evalVec (house4Gates j hj) st.amp) := by
        unfold covMat applyA applyB; rw [hamp]
        exact hdiag _ hlast_out
      have hst_diag : covMat st a b = innerInt st.amp st.amp := hdiag st.amp hst
      have hrhs : stepCovMat (.mgHouse4 j hj) (covMat st) a b = 4 * covMat st a b := by
        unfold stepCovMat house4Right house4Left
        have hna : ¬ (j.val ≤ a.val ∧ a.val ≤ j.val + 3) := by omega
        have hnb : ¬ (j.val ≤ b.val ∧ b.val ≤ j.val + 3) := by omega
        simp only [hna, hnb, ↓reduceIte]; omega
      rw [hlhs, hrhs, hst_diag, innerInt_evalVec, hCount_house4Gates j hj]
      change 4 * (((2 ^ 14 : Nat) : Int) * innerInt st.amp st.amp) =
        ((2 ^ 14 : Nat) : Int) * (4 * innerInt st.amp st.amp)
      omega

/-! ## 4. Multi-Step Covariance Simulator, Magnitude Bound, Parser, & BQP Equivalence -/

/-- Concatenated `QGate` list for a sequence of `MatchgateOp`s. -/
def opsGates {m : Nat} : List (MatchgateOp m) → List (QGate m)
  | [] => []
  | op :: rest => opGates op ++ opsGates rest

/-- Total Hadamard count of a `MatchgateOp` list. -/
def opsHCount {m : Nat} : List (MatchgateOp m) → Nat
  | [] => 0
  | op :: rest => opHCount op + opsHCount rest

/-- Total number of `mgHouse4` operations in a `MatchgateOp` list. -/
def opsHouse4Count {m : Nat} : List (MatchgateOp m) → Nat
  | [] => 0
  | op :: rest => opIsHouse4 op + opsHouse4Count rest

/-- Whether a `MatchgateOp` leaves the last wire `m - 1` untouched (or uses it as clean ancilla). -/
def opPreservesFirst {m : Nat} : MatchgateOp m → Bool
  | .mgX j => decide (0 < j.val)
  | .mgZ j => decide (0 < j.val)
  | .mgGHH j _ => decide (0 < j.val)
  | .mgFSWAP j _ => decide (0 < j.val)
  | .mgHouse4 _ _ => true

/-- Whether every op in a list preserves `ZeroOnFirst`. -/
def opsPreservesFirst {m : Nat} : List (MatchgateOp m) → Bool
  | [] => true
  | op :: rest => opPreservesFirst op && opsPreservesFirst rest

/-- Initial `m × m` Majorana covariance matrix of computational basis state `s`. -/
def initCovMat (m : Nat) (s : Bits m) (a b : Fin m) : Int :=
  if a = b then (if s.get a then -1 else 1) else 0

/-- Exact multi-step integer covariance-matrix simulator. -/
def runCovMat {m : Nat} (ops : List (MatchgateOp m)) (M : Fin m → Fin m → Int) :
    Fin m → Fin m → Int :=
  ops.foldl (fun cur op => stepCovMat op cur) M

theorem evalQGates_append {m : Nat} (g1 g2 : List (QGate m)) (st : QState m) :
    evalQGates (g1 ++ g2) st = evalQGates g2 (evalQGates g1 st) := by
  unfold evalQGates
  exact List.foldl_append

theorem hCount_append {m : Nat} (g1 g2 : List (QGate m)) :
    hCount (g1 ++ g2) = hCount g1 + hCount g2 := by
  induction g1 with
  | nil => simp [hCount]
  | cons g r ih => cases g <;> simp [hCount, ih] <;> omega

theorem hCount_opGates {m : Nat} (op : MatchgateOp m) :
    hCount (opGates op) = opHCount op := by
  cases op with
  | mgX j => rfl
  | mgZ j => rfl
  | mgGHH j hj => rfl
  | mgFSWAP j hj => rfl
  | mgHouse4 j hj => exact hCount_house4Gates j hj

theorem hCount_opsGates {m : Nat} (ops : List (MatchgateOp m)) :
    hCount (opsGates ops) = opsHCount ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [opsGates, opsHCount, hCount_append, hCount_opGates, ih]

theorem house4Gates_length {m : Nat} (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m) :
    (house4Gates j hj).length = 115 := by
  unfold house4Gates
  rw [List.length_map]
  have h5 : house4Gates5.length = 115 := by
    simp only [house4Gates5, List.length_append, List.length_reverse]
    have hp : pAllGates5.length = 22 := rfl
    have hc : ch02Gates5.length = 22 := rfl
    have hs : sGates5.length = 27 := rfl
    omega
  exact h5

theorem opGates_length_pos {m : Nat} (op : MatchgateOp m) :
    0 < (opGates op).length := by
  cases op with
  | mgX _ => simp [opGates]
  | mgZ _ => simp [opGates]
  | mgGHH _ _ => simp [opGates]
  | mgFSWAP _ _ => simp [opGates]
  | mgHouse4 j hj => rw [opGates, house4Gates_length]; omega

theorem opsGates_length_ge {m : Nat} (ops : List (MatchgateOp m)) :
    ops.length ≤ (opsGates ops).length := by
  induction ops with
  | nil => simp [opsGates]
  | cons op rest ih =>
    simp only [opsGates, List.length_cons, List.length_append]
    have hpos := opGates_length_pos op
    omega

theorem stepCovMat_smul {m : Nat} (op : MatchgateOp m) (c : Int)
    (M : Fin m → Fin m → Int) (a b : Fin m) :
    stepCovMat op (fun x y => c * M x y) a b = c * stepCovMat op M a b := by
  cases op with
  | mgX j =>
    simp only [stepCovMat, Int.mul_assoc, Int.mul_left_comm]
  | mgZ j =>
    simp only [stepCovMat, Int.mul_assoc, Int.mul_left_comm]
  | mgGHH j hj =>
    simp only [stepCovMat, Int.mul_left_comm]
  | mgFSWAP j hj =>
    rfl
  | mgHouse4 j hj =>
    simp only [stepCovMat]
    have hL : ∀ p q, house4Left j (by omega) (fun x y => c * M x y) p q =
        c * house4Left j (by omega) M p q := by
      intro p q; unfold house4Left
      by_cases h : j.val ≤ p.val ∧ p.val ≤ j.val + 3
      · simp only [h, and_self, ↓reduceIte, Int.mul_sub, Int.mul_add, Int.mul_left_comm]
      · simp only [h, ↓reduceIte, Int.mul_left_comm]
    unfold house4Right
    by_cases h : j.val ≤ b.val ∧ b.val ≤ j.val + 3
    · simp only [h, and_self, ↓reduceIte, hL, Int.mul_sub, Int.mul_add, Int.mul_left_comm]
    · simp only [h, ↓reduceIte, hL, Int.mul_left_comm]

theorem runCovMat_smul {m : Nat} (ops : List (MatchgateOp m)) (c : Int)
    (M : Fin m → Fin m → Int) (a b : Fin m) :
    runCovMat ops (fun x y => c * M x y) a b = c * runCovMat ops M a b := by
  induction ops generalizing M with
  | nil => rfl
  | cons op rest ih =>
    simp only [runCovMat, List.foldl_cons]
    have hfun : stepCovMat op (fun x y => c * M x y) = (fun x y => c * stepCovMat op M x y) := by
      funext x y; exact stepCovMat_smul op c M x y
    rw [hfun]
    exact ih (stepCovMat op M)

theorem zeroOnFirst_basisState_padZeros {n anc : Nat} (hanc : 0 < anc) (x : Bits n) :
    ZeroOnFirst (basisState (x.padZeros anc)).amp := by
  intro hm bs hbs
  unfold basisState
  have hget : (x.padZeros anc).get ⟨0, by omega⟩ = false := by
    cases anc with
    | zero => omega
    | succ anc' => rfl
  have hne : bs ≠ x.padZeros anc := by
    intro heq; rw [heq, hget] at hbs; cases hbs
  simp [hne]

theorem zeroOnFirst_opGates {m : Nat} (op : MatchgateOp m) (hp : opPreservesFirst op = true)
    (st : QState m) (hst : ZeroOnFirst st.amp) :
    ZeroOnFirst (evalQGates (opGates op) st).amp := by
  cases op with
  | mgX j =>
    have hj : 0 < j.val := of_decide_eq_true hp
    intro hm bs hbs
    simp only [opGates, evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]
    apply hst hm
    rw [bits_get_flip_ne bs j ⟨0, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    exact hbs
  | mgZ j =>
    have hj : 0 < j.val := of_decide_eq_true hp
    intro hm bs hbs
    rw [evalQGates_mgZ_amp]
    have h0 := hst hm bs hbs
    simp [h0]
  | mgGHH j hj' =>
    have hj : 0 < j.val := of_decide_eq_true hp
    intro hm bs hbs
    rw [evalQGates_mgGHH_amp]
    have hne0 : (⟨0, by omega⟩ : Fin m) ≠ j := by intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hne1 : (⟨0, by omega⟩ : Fin m) ≠ ⟨j.val + 1, hj'⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h0 := hst hm bs hbs
    have h1 : st.amp ((bs.flip j).flip ⟨j.val + 1, hj'⟩) = 0 := by
      apply hst hm
      rw [bits_get_flip_ne _ _ _ hne1, bits_get_flip_ne _ _ _ hne0]; exact hbs
    by_cases hb : bs.get j = false <;> simp [hb, h0, h1]
  | mgFSWAP j hj' =>
    have hj : 0 < j.val := of_decide_eq_true hp
    intro hm bs hbs
    rw [evalQGates_mgFSWAP_amp]
    have hne0 : (⟨0, by omega⟩ : Fin m) ≠ j := by intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hne1 : (⟨0, by omega⟩ : Fin m) ≠ ⟨j.val + 1, hj'⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h0 : st.amp (bitsSwap j ⟨j.val + 1, hj'⟩ bs) = 0 := by
      apply hst hm
      unfold bitsSwap
      rw [Bits.get_set_ne _ hne1.symm, Bits.get_set_ne _ hne0.symm]; exact hbs
    simp [h0]
  | mgHouse4 j hj =>
    have hamp := evalVec_eq_amp (house4Gates j hj) st
    change ZeroOnFirst (evalQGates (house4Gates j hj) st).amp
    rw [hamp]
    exact zeroOnFirst_house4Gates j hj hst

/-- Unified exact single-step covariance-matrix evolution for every `MatchgateOp`. -/
theorem covMat_step {m : Nat} (op : MatchgateOp m) (st : QState m)
    (hst : opIsHouse4 op = 1 → ZeroOnFirst st.amp) (a b : Fin m) :
    ((4 ^ opIsHouse4 op : Nat) : Int) * covMat (evalQGates (opGates op) st) a b =
      ((2 ^ opHCount op : Nat) : Int) * stepCovMat op (covMat st) a b := by
  cases op with
  | mgX j =>
    change (1 : Int) * covMat (evalQGates (opGates (.mgX j)) st) a b = (1 : Int) * stepCovMat (.mgX j) (covMat st) a b
    rw [Int.one_mul, Int.one_mul]; exact covMat_mgX j st a b
  | mgZ j =>
    change (1 : Int) * covMat (evalQGates (opGates (.mgZ j)) st) a b = (4 : Int) * stepCovMat (.mgZ j) (covMat st) a b
    rw [Int.one_mul]; exact covMat_mgZ j st a b
  | mgGHH j hj =>
    change (1 : Int) * covMat (evalQGates (opGates (.mgGHH j hj)) st) a b = (2 : Int) * stepCovMat (.mgGHH j hj) (covMat st) a b
    rw [Int.one_mul]; exact covMat_mgGHH j hj st a b
  | mgFSWAP j hj =>
    change (1 : Int) * covMat (evalQGates (opGates (.mgFSWAP j hj)) st) a b = (4 : Int) * stepCovMat (.mgFSWAP j hj) (covMat st) a b
    rw [Int.one_mul]; exact covMat_mgFSWAP j hj st a b
  | mgHouse4 j hj =>
    exact covMat_mgHouse4 j hj st (hst rfl) a b

/-- **EXACT MULTI-STEP COVARIANCE EVOLUTION.**
    For any list of matchgate operations `ops` (with `ZeroOnFirst` whenever `ops` contains `mgHouse4`),
    `4^(opsHouse4Count ops) * covMat (evalQGates (opsGates ops) st) a b = 2^(opsHCount ops) * runCovMat ops (covMat st) a b`. -/
theorem runCovMat_eq_covMat {m : Nat} (ops : List (MatchgateOp m)) (st : QState m)
    (hvalid : 0 < opsHouse4Count ops → ZeroOnFirst st.amp ∧ opsPreservesFirst ops = true)
    (a b : Fin m) :
    ((4 ^ opsHouse4Count ops : Nat) : Int) * covMat (evalQGates (opsGates ops) st) a b =
      ((2 ^ opsHCount ops : Nat) : Int) * runCovMat ops (covMat st) a b := by
  induction ops generalizing st with
  | nil =>
    change (1 : Int) * covMat st a b = (1 : Int) * covMat st a b; rfl
  | cons op rest ih =>
    simp only [opsGates, opsHCount, opsHouse4Count, runCovMat, List.foldl_cons]
    rw [evalQGates_append]
    have hvalid_rest : 0 < opsHouse4Count rest →
        ZeroOnFirst (evalQGates (opGates op) st).amp ∧ opsPreservesFirst rest = true := by
      intro hpos
      have ⟨hst0, hpres⟩ := hvalid (by simp only [opsHouse4Count]; omega)
      simp only [opsPreservesFirst, Bool.and_eq_true] at hpres
      exact ⟨zeroOnFirst_opGates op hpres.1 st hst0, hpres.2⟩
    have hstep_valid : opIsHouse4 op = 1 → ZeroOnFirst st.amp := by
      intro h1; exact (hvalid (by simp only [opsHouse4Count]; omega)).1
    have hih := ih (evalQGates (opGates op) st) hvalid_rest
    have hcov_op : covMat (evalQGates (opGates op) st) =
        fun x y => covMat (evalQGates (opGates op) st) x y := rfl
    have h1 : ((4 ^ opIsHouse4 op : Nat) : Int) *
        (((4 ^ opsHouse4Count rest : Nat) : Int) *
          covMat (evalQGates (opsGates rest) (evalQGates (opGates op) st)) a b) =
        ((4 ^ opIsHouse4 op : Nat) : Int) *
          (((2 ^ opsHCount rest : Nat) : Int) *
            runCovMat rest (covMat (evalQGates (opGates op) st)) a b) := by
      rw [hih]
    have hmul4 : ((4 ^ (opIsHouse4 op + opsHouse4Count rest) : Nat) : Int) =
        ((4 ^ opIsHouse4 op : Nat) : Int) * ((4 ^ opsHouse4Count rest : Nat) : Int) := by
      rw [Nat.pow_add, Int.natCast_mul]
    have hmul2 : ((2 ^ (opHCount op + opsHCount rest) : Nat) : Int) =
        ((2 ^ opHCount op : Nat) : Int) * ((2 ^ opsHCount rest : Nat) : Int) := by
      rw [Nat.pow_add, Int.natCast_mul]
    rw [hmul4, Int.mul_assoc, h1, Int.mul_left_comm]
    rw [← runCovMat_smul rest ((4 ^ opIsHouse4 op : Nat) : Int)]
    have hfun : (fun x y => ((4 ^ opIsHouse4 op : Nat) : Int) * covMat (evalQGates (opGates op) st) x y) =
        (fun x y => ((2 ^ opHCount op : Nat) : Int) * stepCovMat op (covMat st) x y) := by
      funext x y; exact covMat_step op st hstep_valid x y
    rw [hfun, runCovMat_smul, hmul2]
    simp only [Int.mul_assoc, Int.mul_left_comm]; rfl

/-- Single-step exact magnitude bound on `stepCovMat`. -/
theorem stepCovMat_natAbs_le {m : Nat} (op : MatchgateOp m) (M : Fin m → Fin m → Int) (B : Nat)
    (hB : ∀ x y, (M x y).natAbs ≤ B) (a b : Fin m) :
    (stepCovMat op M a b).natAbs ≤ 64 ^ opIsHouse4 op * B := by
  cases op with
  | mgX j =>
    simp only [stepCovMat, opIsHouse4, Nat.pow_zero, Nat.one_mul]
    by_cases h1 : j.val < a.val <;> by_cases h2 : j.val ≤ b.val <;> simp [h1, h2, Int.natAbs_neg, hB a b]
  | mgZ j =>
    simp only [stepCovMat, opIsHouse4, Nat.pow_zero, Nat.one_mul]
    by_cases h1 : a = j <;> by_cases h2 : b = j <;> simp [h1, h2, Int.natAbs_neg, hB _ _]
  | mgGHH j hj =>
    simp only [stepCovMat, opIsHouse4, Nat.pow_zero, Nat.one_mul]
    by_cases h1 : b = j <;> simp [h1, hB]
  | mgFSWAP j hj =>
    simp only [stepCovMat, opIsHouse4, Nat.pow_zero, Nat.one_mul]
    exact hB _ _
  | mgHouse4 j hj =>
    simp only [stepCovMat, opIsHouse4, Nat.pow_one]
    have hL : ∀ p q, (house4Left j (by omega) M p q).natAbs ≤ 6 * B := by
      intro p q; unfold house4Left
      have hp := hB p q; have h0 := hB j q
      have h1 := hB ⟨j.val + 1, by omega⟩ q
      have h2 := hB ⟨j.val + 2, by omega⟩ q
      have h3 := hB ⟨j.val + 3, by omega⟩ q
      by_cases h : j.val ≤ p.val ∧ p.val ≤ j.val + 3
      · simp only [h, and_self, ↓reduceIte]; omega
      · simp only [h, ↓reduceIte]; omega
    unfold house4Right
    have hb := hL a b; have h0 := hL a j
    have h1 := hL a ⟨j.val + 1, by omega⟩
    have h2 := hL a ⟨j.val + 2, by omega⟩
    have h3 := hL a ⟨j.val + 3, by omega⟩
    by_cases h : j.val ≤ b.val ∧ b.val ≤ j.val + 3
    · simp only [h, and_self, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega

/-- **EXACT INTEGER MAGNITUDE BOUND.**
    Every entry of `runCovMat ops (initCovMat m s)` has `natAbs ≤ 64 ^ (opsHouse4Count ops)`. -/
theorem runCovMat_natAbs_le {m : Nat} (ops : List (MatchgateOp m)) (M : Fin m → Fin m → Int) (B : Nat)
    (hB : ∀ x y, (M x y).natAbs ≤ B) (a b : Fin m) :
    (runCovMat ops M a b).natAbs ≤ 64 ^ opsHouse4Count ops * B := by
  induction ops generalizing M B with
  | nil => simp [runCovMat, opsHouse4Count]; exact hB a b
  | cons op rest ih =>
    simp only [runCovMat, List.foldl_cons, opsHouse4Count]
    have hstep : ∀ x y, (stepCovMat op M x y).natAbs ≤ 64 ^ opIsHouse4 op * B :=
      stepCovMat_natAbs_le op M B hB
    have hle := ih (stepCovMat op M) (64 ^ opIsHouse4 op * B) hstep
    rw [Nat.pow_add]
    calc (runCovMat rest (stepCovMat op M) a b).natAbs
        ≤ 64 ^ opsHouse4Count rest * (64 ^ opIsHouse4 op * B) := hle
      _ = 64 ^ opIsHouse4 op * 64 ^ opsHouse4Count rest * B := by
        rw [Nat.mul_left_comm, Nat.mul_assoc]

theorem initCovMat_natAbs_le (m : Nat) (s : Bits m) (a b : Fin m) :
    (initCovMat m s a b).natAbs ≤ 1 := by
  unfold initCovMat
  by_cases h : a = b
  · simp only [h, ↓reduceIte]; cases s.get a <;> omega
  · simp [h]

theorem runCovMat_init_natAbs_le {m : Nat} (ops : List (MatchgateOp m)) (s : Bits m) (a b : Fin m) :
    (runCovMat ops (initCovMat m s) a b).natAbs ≤ 64 ^ opsHouse4Count ops := by
  have h := runCovMat_natAbs_le ops (initCovMat m s) 1 (initCovMat_natAbs_le m s) a b
  simpa using h

/-- Fuel-indexed deterministic 2-gate-lookahead parser for canonical matchgate circuits. -/
def parseMatchgateFuel {m : Nat} : Nat → List (QGate m) → List (MatchgateOp m)
  | 0, _ => []
  | fuel + 1, gs =>
    match gs with
    | .x j :: rest => .mgX j :: parseMatchgateFuel fuel rest
    | .h j :: _ :: _ :: rest => .mgZ j :: parseMatchgateFuel fuel rest
    | .cnot j _ _ :: .h _ :: _ :: rest =>
      if hj : j.val + 1 < m then .mgGHH j hj :: parseMatchgateFuel fuel rest else []
    | .cnot j _ _ :: .cnot c2 _ _ :: _ =>
      if c2.val = j.val + 1 then
        if hj : j.val + 1 < m then .mgFSWAP j hj :: parseMatchgateFuel fuel (gs.drop 6) else []
      else
        if hj : 0 < j.val ∧ j.val + 3 < m then .mgHouse4 j hj :: parseMatchgateFuel fuel (gs.drop 115) else []
    | _ => []

/-- Canonical 2-gate-lookahead matchgate parser. -/
def parseMatchgate {m : Nat} (gs : List (QGate m)) : List (MatchgateOp m) :=
  parseMatchgateFuel gs.length gs

theorem parseMatchgateFuel_length_le {m : Nat} (fuel : Nat) (gs : List (QGate m)) :
    (parseMatchgateFuel fuel gs).length ≤ fuel := by
  induction fuel generalizing gs with
  | zero => simp [parseMatchgateFuel]
  | succ f ih =>
    unfold parseMatchgateFuel
    cases gs with
    | nil => simp
    | cons g1 r1 =>
      cases g1 with
      | x j => simp only [List.length_cons]; exact Nat.succ_le_succ (ih r1)
      | h j =>
        cases r1 with
        | nil => simp
        | cons g2 r2 =>
          cases r2 with
          | nil => simp
          | cons g3 r3 => simp only [List.length_cons]; exact Nat.succ_le_succ (ih r3)
      | toffoli _ _ _ _ _ => simp
      | cnot j t _ =>
        cases r1 with
        | nil => simp
        | cons g2 r2 =>
          cases g2 with
          | h _ =>
            cases r2 with
            | nil => simp
            | cons g3 r3 =>
              by_cases hj : j.val + 1 < m
              · simp only [hj, ↓reduceDIte, List.length_cons]; exact Nat.succ_le_succ (ih r3)
              · simp [hj]
          | cnot c2 _ _ =>
            by_cases hc : c2.val = j.val + 1
            · by_cases hj : j.val + 1 < m
              · simp only [hc, hj, ↓reduceIte, ↓reduceDIte, List.length_cons]
                exact Nat.succ_le_succ (ih _)
              · simp [hc, hj]
            · by_cases hj : 0 < j.val ∧ j.val + 3 < m
              · simp only [hc, hj, and_self, ↓reduceIte, ↓reduceDIte, List.length_cons]
                exact Nat.succ_le_succ (ih _)
              · simp [hc, hj]
          | x _ => simp
          | toffoli _ _ _ _ _ => simp

theorem parseMatchgate_length_le {m : Nat} (gs : List (QGate m)) :
    (parseMatchgate gs).length ≤ gs.length :=
  parseMatchgateFuel_length_le gs.length gs

private theorem drop_append_eq {α : Type} (l1 l2 : List α) :
    (l1 ++ l2).drop l1.length = l2 := by
  induction l1 with
  | nil => simp
  | cons x r ih => simp [ih]

theorem parseMatchgateFuel_opsGates {m : Nat} (ops : List (MatchgateOp m)) (fuel : Nat)
    (hfuel : ops.length ≤ fuel) :
    parseMatchgateFuel fuel (opsGates ops) = ops := by
  induction ops generalizing fuel with
  | nil =>
    cases fuel <;> rfl
  | cons op rest ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have hf : rest.length ≤ f := by simp at hfuel; omega
      cases op with
      | mgX j =>
        simp only [opsGates, opGates, List.cons_append, List.nil_append, parseMatchgateFuel]
        rw [ih f hf]
      | mgZ j =>
        simp only [opsGates, opGates, List.cons_append, List.nil_append, parseMatchgateFuel]
        rw [ih f hf]
      | mgGHH j hj =>
        simp only [opsGates, opGates, List.cons_append, List.nil_append, parseMatchgateFuel, hj, ↓reduceDIte]
        rw [ih f hf]
      | mgFSWAP j hj =>
        have hdrop : (opGates (.mgFSWAP j hj) ++ opsGates rest).drop 6 = opsGates rest := by
          have hlen : (opGates (.mgFSWAP j hj)).length = 6 := rfl
          rw [← hlen]; exact drop_append_eq _ _
        simp only [opsGates, opGates, List.cons_append, List.nil_append, parseMatchgateFuel, hj, ↓reduceIte, ↓reduceDIte]
        change MatchgateOp.mgFSWAP j hj :: parseMatchgateFuel f ((opGates (.mgFSWAP j hj) ++ opsGates rest).drop 6) =
          MatchgateOp.mgFSWAP j hj :: rest
        rw [hdrop, ih f hf]
      | mgHouse4 j hj =>
        have hdrop : (house4Gates j hj ++ opsGates rest).drop 115 = opsGates rest := by
          have hlen := house4Gates_length j hj
          rw [← hlen]; exact drop_append_eq _ _
        have hfirst : ∃ r, house4Gates j hj =
            .cnot j ⟨j.val + 1, by omega⟩ (house4Wires_inj j hj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) ::
            .cnot ⟨j.val + 2, by omega⟩ ⟨j.val + 3, by omega⟩ (house4Wires_inj j hj ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)) :: r := by
          refine ⟨(pAllGates5.drop 2 ++ ch02Gates5 ++ sGates5 ++ ch02Gates5 ++ pAllGates5.reverse).map
            (liftGate5 (house4Wires j hj) (house4Wires_inj j hj)), ?_⟩
          rfl
        rcases hfirst with ⟨r, hr⟩
        have hne : ¬ ((⟨j.val + 2, by omega⟩ : Fin m).val = j.val + 1) := by dsimp; omega
        change parseMatchgateFuel (f + 1) (house4Gates j hj ++ opsGates rest) = .mgHouse4 j hj :: rest
        have hstep : parseMatchgateFuel (f + 1) (house4Gates j hj ++ opsGates rest) =
            .mgHouse4 j hj :: parseMatchgateFuel f ((house4Gates j hj ++ opsGates rest).drop 115) := by
          conv => lhs; rw [hr]
          simp only [List.cons_append, parseMatchgateFuel, hne, hj, and_self, ↓reduceIte, ↓reduceDIte]
          rw [← List.cons_append, ← List.cons_append, ← hr]
        rw [hstep, hdrop, ih f hf]

theorem parseMatchgate_opsGates {m : Nat} (ops : List (MatchgateOp m)) :
    parseMatchgate (opsGates ops) = ops :=
  parseMatchgateFuel_opsGates ops (opsGates ops).length (opsGates_length_ge ops)

/-- Predicate asserting that a `QuantumCircuit n` is a valid canonical matchgate circuit. -/
def IsMatchgateCircuit {n : Nat} (c : QuantumCircuit n) : Prop :=
  ∃ ops : List (MatchgateOp (n + c.ancillas)),
    c.gates = opsGates ops ∧
    (0 < opsHouse4Count ops → 0 < c.ancillas ∧ opsPreservesFirst ops = true)

/-- Exact output-wire diagonal entry of the integer covariance matrix. -/
def matchgateDiag {n : Nat} (c : QuantumCircuit n)
    (ops : List (MatchgateOp (n + c.ancillas))) (x : Bits n) : Int :=
  runCovMat ops (initCovMat (n + c.ancillas) (x.padZeros c.ancillas)) c.output c.output

/-- Exact classical BQP decision predicate from the Majorana covariance diagonal:
    accepts iff `matchgateDiag c ops x < 0` (corresponding to acceptance probability `> 1/2`). -/
def matchgateSimAccept {n : Nat} (c : QuantumCircuit n)
    (ops : List (MatchgateOp (n + c.ancillas))) (x : Bits n) : Bool :=
  decide (matchgateDiag c ops x < 0)

/-- **EXACT ACCEPTANCE-WEIGHT IDENTITY.**
    `2 * 4^(opsHouse4Count ops) * acceptWeight (runQuantum c x) c.output =
      2^(hCount c.gates) * (4^(opsHouse4Count ops) - matchgateDiag c ops x)`. -/
private theorem hadamards_evalQGates {m : Nat} (gs : List (QGate m)) (st : QState m) :
    (evalQGates gs st).hadamards = st.hadamards + hCount gs := by
  induction gs generalizing st with
  | nil => simp [evalQGates, hCount]
  | cons g r ih =>
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    rw [ih (applyQGate g st)]
    cases g <;> simp [applyQGate, hCount] <;> omega

theorem hadamards_runQuantum {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (runQuantum c x).hadamards = hCount c.gates := by
  unfold runQuantum
  rw [hadamards_evalQGates]
  simp [basisState]

theorem matchgateAcceptWeight_eq {n : Nat} (c : QuantumCircuit n)
    (ops : List (MatchgateOp (n + c.ancillas)))
    (hgates : c.gates = opsGates ops)
    (hanc : 0 < opsHouse4Count ops → 0 < c.ancillas ∧ opsPreservesFirst ops = true)
    (x : Bits n) :
    2 * ((4 ^ opsHouse4Count ops : Nat) : Int) * (acceptWeight (runQuantum c x) c.output : Int) =
      ((2 ^ hCount c.gates : Nat) : Int) *
        (((4 ^ opsHouse4Count ops : Nat) : Int) - matchgateDiag c ops x) := by
  have hdiag := covMat_diag_eq (runQuantum c x) c.output
  have htot := totalWeight_runQuantum c x
  have hcov_init : covMat (basisState (x.padZeros c.ancillas)) = initCovMat (n + c.ancillas) (x.padZeros c.ancillas) := by
    funext a b; exact covMat_basisState (x.padZeros c.ancillas) a b
  have hvalid : 0 < opsHouse4Count ops →
      ZeroOnFirst (basisState (x.padZeros c.ancillas)).amp ∧ opsPreservesFirst ops = true := by
    intro hpos
    have ⟨ha, hp⟩ := hanc hpos
    exact ⟨zeroOnFirst_basisState_padZeros ha x, hp⟩
  have hrun := runCovMat_eq_covMat ops (basisState (x.padZeros c.ancillas)) hvalid c.output c.output
  rw [hcov_init] at hrun
  have hrc : runQuantum c x = evalQGates (opsGates ops) (basisState (x.padZeros c.ancillas)) := by
    unfold runQuantum; rw [hgates]
  rw [← hrc] at hrun
  have hhc : hCount c.gates = opsHCount ops := by rw [hgates, hCount_opsGates]
  rw [htot, hadamards_runQuantum, hhc] at hdiag
  rw [hhc]
  unfold matchgateDiag
  have hscale : ((4 ^ opsHouse4Count ops : Nat) : Int) *
      (covMat (runQuantum c x) c.output c.output +
        2 * (acceptWeight (runQuantum c x) c.output : Int)) =
      ((4 ^ opsHouse4Count ops : Nat) : Int) * ((2 ^ opsHCount ops : Nat) : Int) := by
    rw [hdiag]
  rw [Int.mul_add, hrun] at hscale
  have hsub : 2 * ((4 ^ opsHouse4Count ops : Nat) : Int) * (acceptWeight (runQuantum c x) c.output : Int) =
      ((4 ^ opsHouse4Count ops : Nat) : Int) * (2 * (acceptWeight (runQuantum c x) c.output : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [hsub]
  rw [Int.mul_sub, Int.mul_comm ((2 ^ opsHCount ops : Nat) : Int) ((4 ^ opsHouse4Count ops : Nat) : Int)]
  omega

/-- Exact BQP soundness for accepting inputs. -/
theorem matchgateSimAccept_of_accepts {n : Nat} (c : QuantumCircuit n)
    (ops : List (MatchgateOp (n + c.ancillas)))
    (hgates : c.gates = opsGates ops)
    (hanc : 0 < opsHouse4Count ops → 0 < c.ancillas ∧ opsPreservesFirst ops = true)
    (x : Bits n) (hacc : accepts (runQuantum c x) c.output) :
    matchgateSimAccept c ops x = true := by
  unfold matchgateSimAccept
  rw [decide_eq_true_iff]
  have heq := matchgateAcceptWeight_eq c ops hgates hanc x
  have h3 : (3 : Int) * (acceptWeight (runQuantum c x) c.output : Int) ≥
      (2 : Int) * ((2 ^ hCount c.gates : Nat) : Int) := by
    unfold accepts at hacc
    rw [hadamards_runQuantum] at hacc
    omega
  have h4pos : (0 : Int) < ((4 ^ opsHouse4Count ops : Nat) : Int) := by
    have : 0 < 4 ^ opsHouse4Count ops := Nat.pow_pos (by decide)
    omega
  have h2pos : (0 : Int) < ((2 ^ hCount c.gates : Nat) : Int) := by
    have : 0 < 2 ^ hCount c.gates := Nat.pow_pos (by decide)
    omega
  have hmul : (3 : Int) * (2 * ((4 ^ opsHouse4Count ops : Nat) : Int) *
      (acceptWeight (runQuantum c x) c.output : Int)) ≥
      (4 : Int) * ((4 ^ opsHouse4Count ops : Nat) : Int) * ((2 ^ hCount c.gates : Nat) : Int) := by
    have hdiff : (0 : Int) ≤ (2 * ((4 ^ opsHouse4Count ops : Nat) : Int)) *
        ((3 : Int) * (acceptWeight (runQuantum c x) c.output : Int) -
          (2 : Int) * ((2 ^ hCount c.gates : Nat) : Int)) :=
      Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at hdiff
    have hl : 2 * ((4 ^ opsHouse4Count ops : Nat) : Int) *
        (3 * (acceptWeight (runQuantum c x) c.output : Int)) =
        3 * (2 * ((4 ^ opsHouse4Count ops : Nat) : Int) *
          (acceptWeight (runQuantum c x) c.output : Int)) := by
      simp only [Int.mul_left_comm]
    have hr : 2 * ((4 ^ opsHouse4Count ops : Nat) : Int) *
        (2 * ((2 ^ hCount c.gates : Nat) : Int)) =
        4 * ((4 ^ opsHouse4Count ops : Nat) : Int) * ((2 ^ hCount c.gates : Nat) : Int) := by
      calc 2 * ((4 ^ opsHouse4Count ops : Nat) : Int) * (2 * ((2 ^ hCount c.gates : Nat) : Int))
          = (2 * 2) * (((4 ^ opsHouse4Count ops : Nat) : Int) * ((2 ^ hCount c.gates : Nat) : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
        _ = 4 * ((4 ^ opsHouse4Count ops : Nat) : Int) * ((2 ^ hCount c.gates : Nat) : Int) := by
            change 4 * (((4 ^ opsHouse4Count ops : Nat) : Int) * ((2 ^ hCount c.gates : Nat) : Int)) = _
            rw [Int.mul_assoc]
    omega
  rw [heq] at hmul
  have hfac : ((2 ^ hCount c.gates : Nat) : Int) *
      (3 * (((4 ^ opsHouse4Count ops : Nat) : Int) - matchgateDiag c ops x) -
        4 * ((4 ^ opsHouse4Count ops : Nat) : Int)) ≥ 0 := by
    rw [Int.mul_sub]
    have hl : ((2 ^ hCount c.gates : Nat) : Int) *
        (3 * (((4 ^ opsHouse4Count ops : Nat) : Int) - matchgateDiag c ops x)) =
        3 * (((2 ^ hCount c.gates : Nat) : Int) *
          (((4 ^ opsHouse4Count ops : Nat) : Int) - matchgateDiag c ops x)) := by
      simp only [Int.mul_left_comm]
    have hr : ((2 ^ hCount c.gates : Nat) : Int) * (4 * ((4 ^ opsHouse4Count ops : Nat) : Int)) =
        4 * ((4 ^ opsHouse4Count ops : Nat) : Int) * ((2 ^ hCount c.gates : Nat) : Int) := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    omega
  have hge0 : 3 * (((4 ^ opsHouse4Count ops : Nat) : Int) - matchgateDiag c ops x) -
      4 * ((4 ^ opsHouse4Count ops : Nat) : Int) ≥ 0 := by
    by_cases hlt : 3 * (((4 ^ opsHouse4Count ops : Nat) : Int) - matchgateDiag c ops x) -
        4 * ((4 ^ opsHouse4Count ops : Nat) : Int) < 0
    · have hneg := Int.mul_neg_of_pos_of_neg h2pos hlt; omega
    · omega
  omega

/-- Exact BQP soundness for rejecting inputs. -/
theorem matchgateSimAccept_false_of_rejects {n : Nat} (c : QuantumCircuit n)
    (ops : List (MatchgateOp (n + c.ancillas)))
    (hgates : c.gates = opsGates ops)
    (hanc : 0 < opsHouse4Count ops → 0 < c.ancillas ∧ opsPreservesFirst ops = true)
    (x : Bits n) (hrej : rejects (runQuantum c x) c.output) :
    matchgateSimAccept c ops x = false := by
  unfold matchgateSimAccept
  rw [decide_eq_false_iff_not]
  have heq := matchgateAcceptWeight_eq c ops hgates hanc x
  have h3 : (3 : Int) * (acceptWeight (runQuantum c x) c.output : Int) ≤
      ((2 ^ hCount c.gates : Nat) : Int) := by
    unfold rejects at hrej
    rw [hadamards_runQuantum] at hrej
    omega
  have h4pos : (0 : Int) < ((4 ^ opsHouse4Count ops : Nat) : Int) := by
    have : 0 < 4 ^ opsHouse4Count ops := Nat.pow_pos (by decide)
    omega
  have h2pos : (0 : Int) < ((2 ^ hCount c.gates : Nat) : Int) := by
    have : 0 < 2 ^ hCount c.gates := Nat.pow_pos (by decide)
    omega
  have hmul : (3 : Int) * (2 * ((4 ^ opsHouse4Count ops : Nat) : Int) *
      (acceptWeight (runQuantum c x) c.output : Int)) ≤
      (2 : Int) * ((4 ^ opsHouse4Count ops : Nat) : Int) * ((2 ^ hCount c.gates : Nat) : Int) := by
    have hdiff : (0 : Int) ≤ (2 * ((4 ^ opsHouse4Count ops : Nat) : Int)) *
        (((2 ^ hCount c.gates : Nat) : Int) -
          (3 : Int) * (acceptWeight (runQuantum c x) c.output : Int)) :=
      Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at hdiff
    have hl : 2 * ((4 ^ opsHouse4Count ops : Nat) : Int) *
        (3 * (acceptWeight (runQuantum c x) c.output : Int)) =
        3 * (2 * ((4 ^ opsHouse4Count ops : Nat) : Int) *
          (acceptWeight (runQuantum c x) c.output : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    omega
  rw [heq] at hmul
  have hfac : ((2 ^ hCount c.gates : Nat) : Int) *
      (2 * ((4 ^ opsHouse4Count ops : Nat) : Int) -
        3 * (((4 ^ opsHouse4Count ops : Nat) : Int) - matchgateDiag c ops x)) ≥ 0 := by
    rw [Int.mul_sub]
    have hl : ((2 ^ hCount c.gates : Nat) : Int) *
        (3 * (((4 ^ opsHouse4Count ops : Nat) : Int) - matchgateDiag c ops x)) =
        3 * (((2 ^ hCount c.gates : Nat) : Int) *
          (((4 ^ opsHouse4Count ops : Nat) : Int) - matchgateDiag c ops x)) := by
      simp only [Int.mul_left_comm]
    have hr : ((2 ^ hCount c.gates : Nat) : Int) * (2 * ((4 ^ opsHouse4Count ops : Nat) : Int)) =
        2 * ((4 ^ opsHouse4Count ops : Nat) : Int) * ((2 ^ hCount c.gates : Nat) : Int) := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    omega
  have hge0 : 2 * ((4 ^ opsHouse4Count ops : Nat) : Int) -
      3 * (((4 ^ opsHouse4Count ops : Nat) : Int) - matchgateDiag c ops x) ≥ 0 := by
    by_cases hlt : 2 * ((4 ^ opsHouse4Count ops : Nat) : Int) -
        3 * (((4 ^ opsHouse4Count ops : Nat) : Int) - matchgateDiag c ops x) < 0
    · have hneg := Int.mul_neg_of_pos_of_neg h2pos hlt; omega
    · omega
  omega

/-- Exact BQP decision equivalence for any bounded-error matchgate circuit. -/
theorem matchgateSimAccept_iff_accepts {n : Nat} (c : QuantumCircuit n)
    (ops : List (MatchgateOp (n + c.ancillas)))
    (hgates : c.gates = opsGates ops)
    (hanc : 0 < opsHouse4Count ops → 0 < c.ancillas ∧ opsPreservesFirst ops = true)
    (x : Bits n) (hpromise : accepts (runQuantum c x) c.output ∨ rejects (runQuantum c x) c.output) :
    matchgateSimAccept c ops x = true ↔ accepts (runQuantum c x) c.output := by
  constructor
  · intro hsim
    cases hpromise with
    | inl hacc => exact hacc
    | inr hrej =>
      have hf := matchgateSimAccept_false_of_rejects c ops hgates hanc x hrej
      rw [hf] at hsim; cases hsim
  · exact matchgateSimAccept_of_accepts c ops hgates hanc x

end MatchgateCore
end PvsBQP
