import MatchgateCore

/-!
# Permutation-Invariant / Dicke Subspace Exact Simulation (`SymSubspaceCore`)

This module develops exact integer classical simulation of permutation-invariant quantum circuits
in `PvsBQP.QuantumCircuit` via `S_m` / `S_w × S_{m-w}` Dicke-sector reduction and the exact
integer Krawtchouk transform.

## Main definitions and results
1. **Hamming weight & Dicke-sector invariants (`hammingWeight`, `IsSymVec`, `IsBiSymVec`):**
   - Pure 1D Dicke subspace `IsSymVec` of dimension `m + 1` on `S_m`-symmetric states.
   - Exact 2D bi-symmetric Dicke subspace `IsBiSymVec` of dimension `(w + 1) × (m - w + 1)`
     supporting arbitrary computational-basis inputs `x : Bits n` with Hamming weight `w`.
2. **Canonical permutation-invariant operations (`SymOp`, `SymOp.gates`, `opsGates`):**
   - `symAllX`: global `X^{⊗ m}` (`m` gates)
   - `symAllZ`: global `Z^{⊗ m}` via `H·X·H` (`3m` gates, exact `2^m` scaling canceled)
   - `symAllH`: global `H^{⊗ m}` (`m` gates) via the zero-multiplication `krawStep` recurrence
     and closed-form integer Krawtchouk transform `krawtchouk`
   - `symAllCZ`: all-pairs `CZ(i, j)` (`3·C(m, 2)` gates, exact `2^{C(m,2)}` scaling canceled)
   - `symAllCCZ`: all-triples `CCZ(i, j, l)` (`3·C(m, 3)` gates, `Ω(m^3)` non-Clifford `Toffoli`
     gates, exact `2^{C(m,3)}` scaling canceled)
3. **Parser, exact simulator, magnitude bound, & BQP decision equivalence:**
   - `parseSymOps`, `parseSymOpsOpt`, `parseSymOps_opsGates`, `parseSymOpsOpt_opsGates`
   - `runSymOps`, `runSymOps_eq_evalVec`, `acceptWeight_of_isSymVec`, `runSymOps_natAbs_le`
   - `symSubspaceSimAccept_of_accepts`, `symSubspaceSimAccept_false_of_rejects`,
     `symSubspaceSimAccept_iff_accepts`.
-/

namespace PvsBQP
namespace SymSubspaceCore

open PvsBQP
open PvsBQP.MatchgateCore

/-! ## 1. Binomial Coefficients, `choose2`, `choose3`, & Ordered Tuples -/

/-- Exact binomial coefficient `C(n, k)` by Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_gt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom, ih, binom_gt (Nat.lt_succ_self n)]

theorem binom_le_pow2 (n k : Nat) : binom n k ≤ 2 ^ n := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [binom]
      exact Nat.one_le_pow (n + 1) 2 (by decide)
    | succ k =>
      simp only [binom, Nat.pow_succ]
      have h1 := ih k
      have h2 := ih (k + 1)
      omega

/-- Sum of `f k` over `k = 0, 1, ..., n`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n + 1, f => sumNat n f + f (n + 1)

/-- Signed sum of `f k` over `k = 0, 1, ..., n`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | n + 1, f => sumInt n f + f (n + 1)

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ k, k ≤ n → f k = g k) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (n + 1) (Nat.le_refl _)]

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun k => f k + g k) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih]; omega

theorem sumNat_mul_left (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun k => c * f k) = c * sumNat n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_zero (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, ih]

theorem sumNat_le {n : Nat} {f g : Nat → Nat} (h : ∀ k, k ≤ n → f k ≤ g k) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumNat]
    have h1 := ih (fun k hk => h k (Nat.le_succ_of_le hk))
    have h2 := h (n + 1) (Nat.le_refl _)
    omega

theorem sumNat_binom (n : Nat) : sumNat n (fun k => binom n k) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hshift : ∀ r : Nat, sumNat (r + 1) (fun k => binom (n + 1) k) =
        sumNat r (fun k => binom n k) + sumNat (r + 1) (fun k => binom n k) := by
      intro r
      induction r with
      | zero => simp [sumNat, binom]
      | succ r ihr =>
        simp only [sumNat] at ihr ⊢
        have hb : binom (n + 1) (r + 1 + 1) = binom n (r + 1) + binom n (r + 1 + 1) := rfl
        rw [hb]; omega
    have h1 := hshift n
    have hgt : binom n (n + 1) = 0 := binom_gt (Nat.lt_succ_self n)
    rw [h1]
    rw [ih]
    simp only [sumNat, hgt, Nat.add_zero, Nat.pow_succ]
    omega

theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ k, k ≤ n → f k = g k) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (n + 1) (Nat.le_refl _)]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun k => f k + g k) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih]; omega

theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun k => f k - g k) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih]; omega

theorem sumInt_succ_shift (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun k => f (k + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt] at ih ⊢
    omega

/-- `choose2 n = n * (n - 1) / 2`. -/
def choose2 : Nat → Nat
  | 0 => 0
  | n + 1 => choose2 n + n

/-- `choose3 n = n * (n - 1) * (n - 2) / 6`. -/
def choose3 : Nat → Nat
  | 0 => 0
  | n + 1 => choose3 n + choose2 n

theorem choose2_eq (n : Nat) : 2 * choose2 n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose2, Nat.mul_add]
    rw [ih]
    cases n with
    | zero => rfl
    | succ k =>
      simp only [Nat.succ_sub_one]
      calc (k + 1) * k + 2 * (k + 1) = (k + 1) * k + (k + 1) * 2 := by rw [Nat.mul_comm 2 (k + 1)]
        _ = (k + 1) * (k + 2) := (Nat.mul_add (k + 1) k 2).symm
        _ = (k + 2) * (k + 1) := Nat.mul_comm _ _

theorem choose2_eq_div (n : Nat) : choose2 n = n * (n - 1) / 2 := by
  have h := choose2_eq n
  omega

theorem choose3_eq (n : Nat) : 6 * choose3 n = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose3, Nat.mul_add]
    rw [ih]
    have h2 := choose2_eq n
    have h3 : 6 * choose2 n = 3 * (n * (n - 1)) := by omega
    rw [h3]
    cases n with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ j =>
        simp only [Nat.succ_sub_one]
        have hsub : j + 1 + 1 - 2 = j := by omega
        have hsub2 : j + 1 + 1 + 1 - 2 = j + 1 := by omega
        rw [hsub, hsub2]
        calc (j + 2) * (j + 1) * j + 3 * ((j + 2) * (j + 1))
            = (j + 2) * (j + 1) * j + (j + 2) * (j + 1) * 3 := by rw [Nat.mul_comm 3 _]
          _ = (j + 2) * (j + 1) * (j + 3) := (Nat.mul_add _ j 3).symm
          _ = (j + 3) * ((j + 2) * (j + 1)) := Nat.mul_comm _ _
          _ = (j + 3) * (j + 2) * (j + 1) := (Nat.mul_assoc _ _ _).symm

theorem choose3_eq_div (n : Nat) : choose3 n = n * (n - 1) * (n - 2) / 6 := by
  have h := choose3_eq n
  omega

theorem choose2_le (n : Nat) : choose2 n ≤ n * n := by
  have h := choose2_eq n
  have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  omega

theorem choose3_le (n : Nat) : choose3 n ≤ n * n * n := by
  have h := choose3_eq n
  have h1 : n * (n - 1) * (n - 2) ≤ n * n * n :=
    Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 2)
  omega

/-- All ordered pairs `(a, b)` with `a` appearing strictly before `b` in `l`. -/
def orderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: rest => rest.map (fun b => (a, b)) ++ orderedPairs rest

/-- All ordered triples `(a, b, c)` with `a, b, c` appearing in strict order in `l`. -/
def orderedTriples {α : Type} : List α → List (α × α × α)
  | [] => []
  | a :: rest => (orderedPairs rest).map (fun p => (a, p.1, p.2)) ++ orderedTriples rest

theorem orderedPairs_length {α : Type} (l : List α) :
    (orderedPairs l).length = choose2 l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [orderedPairs, List.length_append, List.length_map, List.length_cons, choose2, ih]
    omega

theorem orderedTriples_length {α : Type} (l : List α) :
    (orderedTriples l).length = choose3 l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [orderedTriples, List.length_append, List.length_map, List.length_cons,
      orderedPairs_length, choose3, ih]
    omega

theorem orderedPairs_countP {α : Type} (p : α → Bool) (l : List α) :
    (orderedPairs l).countP (fun x => p x.1 && p x.2) = choose2 (l.countP p) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [orderedPairs, List.countP_append, List.countP_map, List.countP_cons, ih]
    cases hpa : p a with
    | false =>
      have hz : ∀ r : List α, r.countP ((fun x => p x.1 && p x.2) ∘ fun b => (a, b)) = 0 := by
        intro r; induction r with
        | nil => rfl
        | cons _ rs ihr => simp only [List.countP_cons, Function.comp, hpa, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ihr
      rw [hz rest]; simp
    | true =>
      have ht : ∀ r : List α, r.countP ((fun x => p x.1 && p x.2) ∘ fun b => (a, b)) = r.countP p := by
        intro r; induction r with
        | nil => rfl
        | cons _ rs ihr => simp only [List.countP_cons, Function.comp, hpa, Bool.true_and]; rw [ihr]
      rw [ht rest]; simp [choose2]; omega

theorem orderedTriples_countP {α : Type} (p : α → Bool) (l : List α) :
    (orderedTriples l).countP (fun x => p x.1 && p x.2.1 && p x.2.2) = choose3 (l.countP p) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [orderedTriples, List.countP_append, List.countP_map, List.countP_cons, ih]
    cases hpa : p a with
    | false =>
      have hz : (orderedPairs rest).countP ((fun x => p x.1 && p x.2.1 && p x.2.2) ∘ fun q => (a, q.1, q.2)) = 0 := by
        induction (orderedPairs rest) with
        | nil => rfl
        | cons _ r ihr => simp only [List.countP_cons, Function.comp, hpa, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ihr
      rw [hz]; simp
    | true =>
      have ht : (orderedPairs rest).countP ((fun x => p x.1 && p x.2.1 && p x.2.2) ∘ fun q => (a, q.1, q.2)) =
          (orderedPairs rest).countP (fun q => p q.1 && p q.2) := by
        induction (orderedPairs rest) with
        | nil => rfl
        | cons q r ihr =>
          simp only [List.countP_cons, Function.comp, hpa, Bool.true_and]
          rw [ihr]
      rw [ht, orderedPairs_countP p rest]; simp [choose3]; omega

theorem orderedPairs_mem_ne {α : Type} {l : List α} (hnd : l.Nodup) {a b : α}
    (hmem : (a, b) ∈ orderedPairs l) : a ≠ b := by
  induction l with
  | nil => simp [orderedPairs] at hmem
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [orderedPairs, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨y, hy, heq⟩ | hrest
    · cases heq
      intro hxy; subst hxy; exact hnd.1 hy
    · exact ih hnd.2 hrest

theorem orderedTriples_mem_ne {α : Type} {l : List α} (hnd : l.Nodup) {a b c : α}
    (hmem : (a, b, c) ∈ orderedTriples l) : a ≠ c ∧ b ≠ c := by
  induction l with
  | nil => simp [orderedTriples] at hmem
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [orderedTriples, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨q, hq, heq⟩ | hrest
    · cases heq
      have hbc : q.1 ≠ q.2 := orderedPairs_mem_ne hnd.2 hq
      have hmem2 : ∀ {r : List α} {u v : α}, (u, v) ∈ orderedPairs r → v ∈ r := by
        intro r
        induction r with
        | nil => intro _ _ h; simp [orderedPairs] at h
        | cons y rs ihr =>
          intro u v h
          simp only [orderedPairs, List.mem_append, List.mem_map] at h
          rcases h with ⟨w, hw, he⟩ | h2
          · cases he; exact List.mem_cons_of_mem y hw
          · exact List.mem_cons_of_mem y (ihr h2)
      have hac : a ≠ q.2 := by
        intro hxc; subst hxc; exact hnd.1 (hmem2 hq)
      exact ⟨hac, hbc⟩
    · exact ih hnd.2 hrest

/-! ## 2. Hamming Weight & Symmetric / Bi-Symmetric State Invariants -/

/-- Exact Hamming weight (number of `true` bits) of a bitvector `bs : Bits m`. -/
def hammingWeight : {m : Nat} → Bits m → Nat
  | 0, .nil => 0
  | _ + 1, .cons b rest => (if b then 1 else 0) + hammingWeight rest

theorem hammingWeight_le {m : Nat} (bs : Bits m) : hammingWeight bs ≤ m := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons b rest ih =>
    simp only [hammingWeight]
    cases b <;> simp <;> omega

/-- Number of positions `i` where `s.get i = true` and `bs.get i = true`. -/
def hwOn : {m : Nat} → Bits m → Bits m → Nat
  | 0, .nil, .nil => 0
  | _ + 1, .cons sb srest, .cons b brest =>
    (if sb && b then 1 else 0) + hwOn srest brest

/-- Number of positions `i` where `s.get i = false` and `bs.get i = true`. -/
def hwOff : {m : Nat} → Bits m → Bits m → Nat
  | 0, .nil, .nil => 0
  | _ + 1, .cons sb srest, .cons b brest =>
    (if !sb && b then 1 else 0) + hwOff srest brest

theorem hwOn_add_hwOff {m : Nat} (s bs : Bits m) :
    hwOn s bs + hwOff s bs = hammingWeight bs := by
  induction s with
  | nil => cases bs; rfl
  | cons sb srest ih =>
    cases bs with
    | cons b brest =>
      simp only [hwOn, hwOff, hammingWeight]
      have h := ih brest
      cases sb <;> cases b <;> simp <;> omega

theorem hwOn_le {m : Nat} (s bs : Bits m) : hwOn s bs ≤ hammingWeight s := by
  induction s with
  | nil => cases bs; exact Nat.le_refl 0
  | cons sb srest ih =>
    cases bs with
    | cons b brest =>
      simp only [hwOn, hammingWeight]
      have h := ih brest
      cases sb <;> cases b <;> simp <;> omega

theorem hwOff_le {m : Nat} (s bs : Bits m) : hwOff s bs ≤ m - hammingWeight s := by
  induction s with
  | nil => cases bs; exact Nat.le_refl 0
  | cons sb srest ih =>
    cases bs with
    | cons b brest =>
      simp only [hwOff, hammingWeight]
      have h := ih brest
      have hle := hammingWeight_le srest
      cases sb <;> cases b <;> simp <;> omega

theorem hwOn_eq_and_hwOff_eq_zero_iff {m : Nat} (s bs : Bits m) :
    (hwOn s bs = hammingWeight s ∧ hwOff s bs = 0) ↔ bs = s := by
  induction s with
  | nil =>
    cases bs
    simp [hwOn, hwOff, hammingWeight]
  | cons sb srest ih =>
    cases bs with
    | cons b brest =>
      simp only [hwOn, hwOff, hammingWeight]
      have hle := hwOn_le srest brest
      have hih := ih brest
      constructor
      · intro ⟨h1, h2⟩
        cases sb <;> cases b <;> simp at h1 h2 ⊢
        · exact hih.mp ⟨h1, h2⟩
        · omega
        · exact hih.mp ⟨by omega, h2⟩
      · intro heq
        cases heq
        have ⟨ha, hb⟩ := hih.mpr rfl
        cases sb <;> simp_all

theorem hammingWeight_eq_countP {m : Nat} (bs : Bits m) :
    (List.finRange m).countP (fun i => bs.get i) = hammingWeight bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [List.finRange_succ, List.countP_cons, List.countP_map]
    have hcomp : (fun i => (Bits.cons b rest).get i) ∘ Fin.succ = fun i => rest.get i := by
      funext i; rfl
    rw [hcomp, ih]
    have h0 : (Bits.cons b rest).get 0 = b := rfl
    rw [h0]
    simp only [hammingWeight]
    cases b <;> simp <;> omega

/-- Bitwise complement of `bs : Bits m`. -/
def flipAll : {m : Nat} → Bits m → Bits m
  | 0, .nil => .nil
  | _ + 1, .cons b rest => .cons (!b) (flipAll rest)

theorem hwOn_flipAll {m : Nat} (s bs : Bits m) :
    hwOn s (flipAll bs) = hammingWeight s - hwOn s bs := by
  induction s with
  | nil => cases bs; rfl
  | cons sb srest ih =>
    cases bs with
    | cons b brest =>
      simp only [flipAll, hwOn, hammingWeight]
      have h := ih brest
      have hle := hwOn_le srest brest
      cases sb <;> cases b <;> simp <;> omega

theorem hwOff_flipAll {m : Nat} (s bs : Bits m) :
    hwOff s (flipAll bs) = (m - hammingWeight s) - hwOff s bs := by
  induction s with
  | nil => cases bs; rfl
  | cons sb srest ih =>
    cases bs with
    | cons b brest =>
      simp only [flipAll, hwOff, hammingWeight]
      have h := ih brest
      have hle := hwOff_le srest brest
      have hws := hammingWeight_le srest
      cases sb <;> cases b <;> simp <;> omega

theorem hammingWeight_padZeros {n : Nat} (x : Bits n) (k : Nat) :
    hammingWeight (x.padZeros k) = hammingWeight x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Bits.padZeros, hammingWeight, ih]

/-- Pure 1D `S_m`-symmetric state invariant: `v bs` depends only on `hammingWeight bs`. -/
def IsSymVec (m : Nat) (v : Bits m → Int) (d : Fin (m + 1) → Int) : Prop :=
  ∀ bs : Bits m, v bs = d ⟨hammingWeight bs, Nat.lt_succ_of_le (hammingWeight_le bs)⟩

/-- Exact 2D `S_w × S_{m-w}` bi-symmetric state invariant relative to reference string `s`. -/
def IsBiSymVec {m : Nat} (s : Bits m) (v : Bits m → Int) (D : Nat → Nat → Int) : Prop :=
  ∀ bs : Bits m, v bs = D (hwOn s bs) (hwOff s bs)

/-- Initial bi-symmetric table for `basisState s` with `w = hammingWeight s`. -/
def initBiTable (w : Nat) : Nat → Nat → Int :=
  fun a b => if a = w ∧ b = 0 then 1 else 0

theorem isBiSymVec_basisState {m : Nat} (s : Bits m) :
    IsBiSymVec s (basisState s).amp (initBiTable (hammingWeight s)) := by
  intro bs
  simp only [basisState, initBiTable]
  by_cases h : bs = s
  · have ⟨h1, h2⟩ := (hwOn_eq_and_hwOff_eq_zero_iff s bs).mpr h
    rw [h1, h2]
    simp [h]
  · have hne : ¬ (hwOn s bs = hammingWeight s ∧ hwOff s bs = 0) :=
      fun h' => h ((hwOn_eq_and_hwOff_eq_zero_iff s bs).mp h')
    simp [h, hne]

/-- Construct a bitvector of length `m` with exact Hamming weight `k ≤ m`. -/
def bitsOfWeight : (m k : Nat) → Bits m
  | 0, _ => .nil
  | m + 1, 0 => .cons false (bitsOfWeight m 0)
  | m + 1, k + 1 => .cons true (bitsOfWeight m k)

theorem hammingWeight_bitsOfWeight (m k : Nat) (hk : k ≤ m) :
    hammingWeight (bitsOfWeight m k) = k := by
  induction m generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ m ih =>
    cases k with
    | zero => simp [bitsOfWeight, hammingWeight, ih 0 (Nat.zero_le m)]
    | succ k => simp [bitsOfWeight, hammingWeight, ih k (by omega)]; omega

/-! ## 3. Canonical Permutation-Invariant Operations (`SymOp`) -/

/-- Canonical permutation-invariant quantum operations on `m` qubits. -/
inductive SymOp (m : Nat) where
  | symAllX
  | symAllZ
  | symAllH
  | symAllCZ
  | symAllCCZ
  deriving DecidableEq

/-- Gate list implementing `SymOp m` in the universal `{X, CNOT, Toffoli, H}` gate set. -/
def SymOp.gates {m : Nat} : SymOp m → List (QGate m)
  | .symAllX => (List.finRange m).map QGate.x
  | .symAllZ => (List.finRange m).flatMap fun i => [.h i, .x i, .h i]
  | .symAllH => (List.finRange m).map QGate.h
  | .symAllCZ =>
    (orderedPairs (List.finRange m)).attach.flatMap fun ⟨p, hp⟩ =>
      have hne : p.1 ≠ p.2 := orderedPairs_mem_ne (List.nodup_finRange m) hp
      [.h p.2, .cnot p.1 p.2 hne, .h p.2]
  | .symAllCCZ =>
    (orderedTriples (List.finRange m)).attach.flatMap fun ⟨t, ht⟩ =>
      have hne := orderedTriples_mem_ne (List.nodup_finRange m) ht
      [.h t.2.2, .toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, .h t.2.2]

/-- Flat gate list of a sequence of `SymOp`s. -/
def opsGates {m : Nat} (ops : List (SymOp m)) : List (QGate m) :=
  ops.flatMap SymOp.gates

/-- Nonemptiness / domain validity of a `SymOp m` (guarantees prefix-free parsing). -/
def ValidSymOp (m : Nat) : SymOp m → Prop
  | .symAllX => 2 ≤ m
  | .symAllZ => 2 ≤ m
  | .symAllH => 2 ≤ m
  | .symAllCZ => 2 ≤ m
  | .symAllCCZ => 3 ≤ m

def ValidSymOps (m : Nat) (ops : List (SymOp m)) : Prop :=
  ∀ op, op ∈ ops → ValidSymOp m op

/-- Exact gate count of a `SymOp m`. -/
def SymOp.gateCount (m : Nat) : SymOp m → Nat
  | .symAllX => m
  | .symAllZ => 3 * m
  | .symAllH => m
  | .symAllCZ => 3 * choose2 m
  | .symAllCCZ => 3 * choose3 m

/-- Exact power-of-2 scaling exponent stripped from `SymOp m` (canceling `2 * scaleExp` Hadamards). -/
def SymOp.scaleExp (m : Nat) : SymOp m → Nat
  | .symAllX => 0
  | .symAllZ => m
  | .symAllH => 0
  | .symAllCZ => choose2 m
  | .symAllCCZ => choose3 m

def opsScaleExp (m : Nat) : List (SymOp m) → Nat
  | [] => 0
  | op :: rest => op.scaleExp m + opsScaleExp m rest

/-- Number of `symAllH` operations in `ops`. -/
def opsHCount {m : Nat} : List (SymOp m) → Nat
  | [] => 0
  | .symAllH :: rest => 1 + opsHCount rest
  | _ :: rest => opsHCount rest

private theorem flatMap_const_len {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ l, (f x).length = k) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx)), Nat.mul_succ]
    omega

theorem SymOp.gates_length {m : Nat} (op : SymOp m) :
    op.gates.length = op.gateCount m := by
  cases op with
  | symAllX => simp [SymOp.gates, SymOp.gateCount]
  | symAllZ =>
    simp only [SymOp.gates, SymOp.gateCount]
    rw [flatMap_const_len _ _ 3 (fun _ _ => rfl), List.length_finRange]
  | symAllH => simp [SymOp.gates, SymOp.gateCount]
  | symAllCZ =>
    simp only [SymOp.gates, SymOp.gateCount]
    rw [flatMap_const_len _ _ 3 (fun _ _ => rfl), List.length_attach,
      orderedPairs_length, List.length_finRange]
  | symAllCCZ =>
    simp only [SymOp.gates, SymOp.gateCount]
    rw [flatMap_const_len _ _ 3 (fun _ _ => rfl), List.length_attach,
      orderedTriples_length, List.length_finRange]

theorem hCount_append {m : Nat} (l1 l2 : List (QGate m)) :
    hCount (l1 ++ l2) = hCount l1 + hCount l2 := by
  induction l1 with
  | nil => simp [hCount]
  | cons g r ih =>
    cases g <;> simp [hCount, ih] <;> omega

private theorem hCount_flatMap_const {m : Nat} {α : Type} (l : List α) (f : α → List (QGate m))
    (k : Nat) (h : ∀ x ∈ l, hCount (f x) = k) :
    hCount (l.flatMap f) = k * l.length := by
  induction l with
  | nil => simp [hCount]
  | cons a r ih =>
    simp only [List.flatMap_cons, hCount_append, List.length_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx)), Nat.mul_succ]
    omega

theorem SymOp.hCount_gates {m : Nat} (op : SymOp m) :
    hCount op.gates = 2 * op.scaleExp m + (if op = .symAllH then m else 0) := by
  cases op with
  | symAllX =>
    simp only [SymOp.gates, SymOp.scaleExp, reduceCtorEq, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
    induction (List.finRange m) with
    | nil => rfl
    | cons _ r ih => simp [hCount, ih]
  | symAllZ =>
    simp only [SymOp.gates, SymOp.scaleExp, reduceCtorEq, ↓reduceIte, Nat.add_zero]
    rw [hCount_flatMap_const _ _ 2 (fun _ _ => rfl), List.length_finRange]
  | symAllH =>
    simp only [SymOp.gates, SymOp.scaleExp, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
    have h1 : ∀ l : List (Fin m), hCount (l.map QGate.h) = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ r ih => simp [hCount, ih]
    rw [h1, List.length_finRange]
  | symAllCZ =>
    simp only [SymOp.gates, SymOp.scaleExp, reduceCtorEq, ↓reduceIte, Nat.add_zero]
    rw [hCount_flatMap_const _ _ 2 (fun _ _ => rfl), List.length_attach,
      orderedPairs_length, List.length_finRange]
  | symAllCCZ =>
    simp only [SymOp.gates, SymOp.scaleExp, reduceCtorEq, ↓reduceIte, Nat.add_zero]
    rw [hCount_flatMap_const _ _ 2 (fun _ _ => rfl), List.length_attach,
      orderedTriples_length, List.length_finRange]

theorem hCount_opsGates {m : Nat} (ops : List (SymOp m)) :
    hCount (opsGates ops) = 2 * opsScaleExp m ops + m * opsHCount ops := by
  induction ops with
  | nil => simp [opsGates, hCount, opsScaleExp, opsHCount]
  | cons op rest ih =>
    simp only [opsGates, List.flatMap_cons, hCount_append, opsScaleExp, SymOp.hCount_gates]
    change 2 * op.scaleExp m + (if op = .symAllH then m else 0) + hCount (opsGates rest) = _
    rw [ih]
    cases op <;> simp [opsHCount, Nat.mul_add] <;> omega

theorem m_mul_opsHCount_le {m : Nat} (ops : List (SymOp m)) :
    m * opsHCount ops ≤ (opsGates ops).length := by
  induction ops with
  | nil => simp [opsGates, opsHCount]
  | cons op rest ih =>
    simp only [opsGates, List.flatMap_cons, List.length_append, SymOp.gates_length]
    change m * opsHCount (op :: rest) ≤ op.gateCount m + (opsGates rest).length
    cases op <;> simp only [opsHCount, SymOp.gateCount, Nat.mul_add] <;> omega

theorem opsGates_length_ge {m : Nat} (ops : List (SymOp m)) (hv : ValidSymOps m ops) :
    ops.length ≤ (opsGates ops).length := by
  induction ops with
  | nil => simp [opsGates]
  | cons op rest ih =>
    have hop := hv op (List.mem_cons_self ..)
    have hrest := ih (fun o ho => hv o (List.mem_cons_of_mem op ho))
    simp only [opsGates, List.flatMap_cons, List.length_append, List.length_cons, SymOp.gates_length]
    have hpos : 1 ≤ op.gateCount m := by
      cases op with
      | symAllX => unfold ValidSymOp at hop; simp [SymOp.gateCount]; omega
      | symAllZ => unfold ValidSymOp at hop; simp [SymOp.gateCount]; omega
      | symAllH => unfold ValidSymOp at hop; simp [SymOp.gateCount]; omega
      | symAllCZ =>
        unfold ValidSymOp at hop
        simp only [SymOp.gateCount]
        have : 1 ≤ choose2 m := by
          cases m with | zero => omega | succ m' => cases m' with | zero => omega | succ k => simp [choose2]; omega
        omega
      | symAllCCZ =>
        unfold ValidSymOp at hop
        simp only [SymOp.gateCount]
        have : 1 ≤ choose3 m := by
          cases m with
          | zero => omega
          | succ m1 => cases m1 with
            | zero => omega
            | succ m2 => cases m2 with
              | zero => omega
              | succ k => simp [choose3, choose2]; omega
        omega
    change rest.length + 1 ≤ op.gateCount m + (opsGates rest).length
    omega

/-! ## 4. Exact Action of `SymOp` on State Vectors & Krawtchouk Transform -/

theorem evalQGates_append {m : Nat} (g1 g2 : List (QGate m)) (st : QState m) :
    evalQGates (g1 ++ g2) st = evalQGates g2 (evalQGates g1 st) := by
  simp [evalQGates, List.foldl_append]

private theorem applyQGate_zBlock {m : Nat} (t : Fin m) (st : QState m) :
    (evalQGates [.h t, .x t, .h t] st).amp =
      fun bs => 2 * (if bs.get t then -1 else 1) * st.amp bs := by
  funext bs
  simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate,
    Bits.get_set_same, Bits.set_set_same, Bits.flip]
  cases h : bs.get t with
  | false =>
    have hs : bs.set t false = bs := by rw [← h, Bits.set_get]
    simp [hs]; omega
  | true =>
    have hs : bs.set t true = bs := by rw [← h, Bits.set_get]
    simp [hs]; omega

private theorem applyQGate_czBlock {m : Nat} (c t : Fin m) (hne : c ≠ t) (st : QState m) :
    (evalQGates [.h t, .cnot c t hne, .h t] st).amp =
      fun bs => 2 * (if bs.get c && bs.get t then -1 else 1) * st.amp bs := by
  funext bs
  simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate,
    Bits.get_set_ne _ hne.symm, Bits.get_set_same, Bits.set_set_same, Bits.flip]
  cases hc : bs.get c <;> cases ht : bs.get t
  · have hs : bs.set t false = bs := by rw [← ht, Bits.set_get]
    simp [hs]; omega
  · have hs : bs.set t true = bs := by rw [← ht, Bits.set_get]
    simp [hs]; omega
  · have hs : bs.set t false = bs := by rw [← ht, Bits.set_get]
    simp [hs]; omega
  · have hs : bs.set t true = bs := by rw [← ht, Bits.set_get]
    simp [hs]; omega

private theorem applyQGate_cczBlock {m : Nat} (c1 c2 t : Fin m) (h1 : c1 ≠ t) (h2 : c2 ≠ t)
    (st : QState m) :
    (evalQGates [.h t, .toffoli c1 c2 t h1 h2, .h t] st).amp =
      fun bs => 2 * (if bs.get c1 && bs.get c2 && bs.get t then -1 else 1) * st.amp bs := by
  funext bs
  simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate,
    Bits.get_set_ne _ h1.symm, Bits.get_set_ne _ h2.symm,
    Bits.get_set_same, Bits.set_set_same, Bits.flip]
  cases hc1 : bs.get c1 <;> cases hc2 : bs.get c2 <;> cases ht : bs.get t
  · have hs : bs.set t false = bs := by rw [← ht, Bits.set_get]
    simp [hs]; omega
  · have hs : bs.set t true = bs := by rw [← ht, Bits.set_get]
    simp [hs]; omega
  · have hs : bs.set t false = bs := by rw [← ht, Bits.set_get]
    simp [hs]; omega
  · have hs : bs.set t true = bs := by rw [← ht, Bits.set_get]
    simp [hs]; omega
  · have hs : bs.set t false = bs := by rw [← ht, Bits.set_get]
    simp [hs]; omega
  · have hs : bs.set t true = bs := by rw [← ht, Bits.set_get]
    simp [hs]; omega
  · have hs : bs.set t false = bs := by rw [← ht, Bits.set_get]
    simp [hs]; omega
  · have hs : bs.set t true = bs := by rw [← ht, Bits.set_get]
    simp [hs]; omega

/-- Sign `(-1)^k` as an `Int`. -/
def signInt (k : Nat) : Int :=
  if k % 2 = 1 then -1 else 1

theorem signInt_add (a b : Nat) : signInt (a + b) = signInt a * signInt b := by
  unfold signInt
  have : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [this, ha, hb]

private theorem evalQGates_diagBlocks {m : Nat} {α : Type}
    (l : List α) (blk : α → List (QGate m)) (pred : α → Bits m → Bool)
    (hblk : ∀ x ∈ l, ∀ st : QState m,
      (evalQGates (blk x) st).amp = fun bs => 2 * (if pred x bs then -1 else 1) * st.amp bs)
    (st : QState m) (bs : Bits m) :
    (evalQGates (l.flatMap blk) st).amp bs =
      ((2 ^ l.length : Nat) : Int) * signInt (l.countP (fun x => pred x bs)) * st.amp bs := by
  induction l generalizing st with
  | nil => simp [evalQGates, signInt]
  | cons a r ih =>
    simp only [List.flatMap_cons, evalQGates_append, List.length_cons, List.countP_cons]
    rw [ih (fun x hx => hblk x (List.mem_cons_of_mem a hx)) (evalQGates (blk a) st)]
    rw [hblk a (List.mem_cons_self ..) st]
    have hpow : ((2 ^ (r.length + 1) : Nat) : Int) = ((2 ^ r.length : Nat) : Int) * 2 := by
      rw [Nat.pow_succ]; push_cast; rfl
    cases hp : pred a bs with
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hpow]
      rw [Int.mul_one]
      ac_rfl
    | true =>
      simp only [hp, ↓reduceIte, hpow, signInt_add]
      have hs1 : signInt 1 = -1 := rfl
      rw [hs1]
      ac_rfl

theorem evalQGates_symAllZ {m : Nat} (st : QState m) (bs : Bits m) :
    (evalQGates (SymOp.symAllZ.gates) st).amp bs =
      ((2 ^ m : Nat) : Int) * signInt (hammingWeight bs) * st.amp bs := by
  have h := evalQGates_diagBlocks (List.finRange m) (fun i => [.h i, .x i, .h i])
    (fun i bs => bs.get i) (fun i _ s => applyQGate_zBlock i s) st bs
  simpa [SymOp.gates, List.length_finRange, hammingWeight_eq_countP] using h

theorem evalQGates_symAllCZ {m : Nat} (st : QState m) (bs : Bits m) :
    (evalQGates (SymOp.symAllCZ.gates) st).amp bs =
      ((2 ^ choose2 m : Nat) : Int) * signInt (choose2 (hammingWeight bs)) * st.amp bs := by
  have h := evalQGates_diagBlocks (orderedPairs (List.finRange m)).attach
    (fun p =>
      have hne : p.1.1 ≠ p.1.2 := orderedPairs_mem_ne (List.nodup_finRange m) p.2
      [.h p.1.2, .cnot p.1.1 p.1.2 hne, .h p.1.2])
    (fun p bs => bs.get p.1.1 && bs.get p.1.2)
    (fun p _ s => applyQGate_czBlock p.1.1 p.1.2 (orderedPairs_mem_ne (List.nodup_finRange m) p.2) s)
    st bs
  have hlen : (orderedPairs (List.finRange m)).attach.length = choose2 m := by
    rw [List.length_attach, orderedPairs_length, List.length_finRange]
  have hcnt : (orderedPairs (List.finRange m)).attach.countP (fun p => bs.get p.1.1 && bs.get p.1.2) =
      choose2 (hammingWeight bs) := by
    have h1 : ∀ {α : Type} (l : List α) (f : α → Bool),
        l.attach.countP (fun x => f x.1) = l.countP f := by
      intro α l f
      have hm : l.attach.map Subtype.val = l := by simp
      conv => rhs; rw [← hm]
      rw [List.countP_map]; rfl
    rw [h1 (orderedPairs (List.finRange m)) (fun p => bs.get p.1 && bs.get p.2)]
    rw [orderedPairs_countP (fun i => bs.get i) (List.finRange m), hammingWeight_eq_countP]
  simpa [SymOp.gates, hlen, hcnt] using h

theorem evalQGates_symAllCCZ {m : Nat} (st : QState m) (bs : Bits m) :
    (evalQGates (SymOp.symAllCCZ.gates) st).amp bs =
      ((2 ^ choose3 m : Nat) : Int) * signInt (choose3 (hammingWeight bs)) * st.amp bs := by
  have h := evalQGates_diagBlocks (orderedTriples (List.finRange m)).attach
    (fun t =>
      have hne := orderedTriples_mem_ne (List.nodup_finRange m) t.2
      [.h t.1.2.2, .toffoli t.1.1 t.1.2.1 t.1.2.2 hne.1 hne.2, .h t.1.2.2])
    (fun t bs => bs.get t.1.1 && bs.get t.1.2.1 && bs.get t.1.2.2)
    (fun t _ s =>
      have hne := orderedTriples_mem_ne (List.nodup_finRange m) t.2
      applyQGate_cczBlock t.1.1 t.1.2.1 t.1.2.2 hne.1 hne.2 s)
    st bs
  have hlen : (orderedTriples (List.finRange m)).attach.length = choose3 m := by
    rw [List.length_attach, orderedTriples_length, List.length_finRange]
  have hcnt : (orderedTriples (List.finRange m)).attach.countP
        (fun t => bs.get t.1.1 && bs.get t.1.2.1 && bs.get t.1.2.2) =
      choose3 (hammingWeight bs) := by
    have h1 : ∀ {α : Type} (l : List α) (f : α → Bool),
        l.attach.countP (fun x => f x.1) = l.countP f := by
      intro α l f
      have hm : l.attach.map Subtype.val = l := by simp
      conv => rhs; rw [← hm]
      rw [List.countP_map]; rfl
    rw [h1 (orderedTriples (List.finRange m)) (fun t => bs.get t.1 && bs.get t.2.1 && bs.get t.2.2)]
    rw [orderedTriples_countP (fun i => bs.get i) (List.finRange m), hammingWeight_eq_countP]
  simpa [SymOp.gates, hlen, hcnt] using h

private theorem Bits.set_set_comm {m : Nat} (bs : Bits m) {i j : Fin m} (hne : i ≠ j)
    (u v : Bool) : (bs.set i u).set j v = (bs.set j v).set i u := by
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
          | zero => exact False.elim (hne rfl)
          | succ _ => rfl
        | succ k =>
          cases j' with
          | zero => rfl
          | succ l =>
            have hne' : (⟨k, Nat.lt_of_succ_lt_succ hi⟩ : Fin _) ≠ ⟨l, Nat.lt_of_succ_lt_succ hj⟩ := by
              intro h; apply hne; cases h; rfl
            simp only [Bits.set, ih hne']

private theorem evalQGates_xList {m : Nat} (l : List (Fin m)) (st : QState m) (bs : Bits m) :
    (evalQGates (l.map QGate.x) st).amp bs = st.amp (l.foldl Bits.flip bs) := by
  induction l generalizing st bs with
  | nil => rfl
  | cons i r ih =>
    simp only [List.map_cons, evalQGates, List.foldl_cons] at ih ⊢
    rw [ih (applyQGate (.x i) st) bs]
    -- wait: foldl flips in order i then r, so we need foldl on r starting from bs.flip i = (foldl r bs).flip i!
    have hcomm : ∀ (l' : List (Fin m)) (j : Fin m) (b : Bits m),
        (l'.foldl Bits.flip b).flip j = l'.foldl Bits.flip (b.flip j) := by
      intro l'
      induction l' with
      | nil => intro _ _; rfl
      | cons k ks ihk =>
        intro j b
        simp only [List.foldl_cons]
        rw [ihk j (b.flip k)]
        congr 1
        by_cases hkj : k = j
        · subst hkj; rfl
        · unfold Bits.flip
          rw [Bits.get_set_ne b (Ne.symm hkj), Bits.get_set_ne b hkj, Bits.set_set_comm b hkj]
    exact congrArg st.amp (hcomm r i bs)

private theorem flipAll_eq_foldl {m : Nat} (bs : Bits m) :
    (List.finRange m).foldl Bits.flip bs = flipAll bs := by
  induction bs with
  | nil => rfl
  | @cons k b rest ih =>
    rw [List.finRange_succ, List.foldl_cons]
    have h0 : Bits.flip (.cons b rest) 0 = .cons (!b) rest := rfl
    rw [h0]
    have hmap : ∀ (l : List (Fin k)) (c : Bool) (r : Bits k),
        (l.map Fin.succ).foldl Bits.flip (.cons c r) = .cons c (l.foldl Bits.flip r) := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons j js ihj =>
        intro c r
        simp only [List.map_cons, List.foldl_cons]
        have hf : Bits.flip (.cons c r) (Fin.succ j) = .cons c (Bits.flip r j) := rfl
        rw [hf, ihj]
    rw [hmap, ih]
    rfl

theorem evalQGates_symAllX {m : Nat} (st : QState m) (bs : Bits m) :
    (evalQGates (SymOp.symAllX.gates) st).amp bs = st.amp (flipAll bs) := by
  rw [SymOp.gates, evalQGates_xList, flipAll_eq_foldl]

/-! ### Exact Zero-Multiplication Krawtchouk Recurrence & Closed-Form Polynomial -/

/-- One single-wire Hadamard step on a partially-Hadamarded symmetric table `g p q`. -/
def krawStep (r : Nat) (g : Nat → Nat → Int) : Nat → Nat → Int :=
  fun p q =>
    if p ≤ r then g p q + g p (q + 1)
    else if p = r + 1 then g r q - g r (q + 1)
    else 0

/-- Iterate `krawStep` starting from step index `r` for `k` steps. -/
def krawIterFrom : Nat → Nat → (Nat → Nat → Int) → Nat → Nat → Int
  | _, 0, g => g
  | r, k + 1, g => krawIterFrom (r + 1) k (krawStep r g)

/-- Exact 1D Krawtchouk transform of `f : Nat → Int` on `n` qubits, computed using ONLY
    additions and subtractions via `krawIterFrom`. -/
def krawTransform (n : Nat) (f : Nat → Int) : Nat → Int :=
  fun p => krawIterFrom 0 n (fun a b => if a = 0 then f b else 0) p 0

/-- Balanced-difference invariant preserved by `krawStep`. -/
def KrawBalanced (r : Nat) (g : Nat → Nat → Int) : Prop :=
  ∀ p q, p < r → g p q - g p (q + 1) = g (p + 1) q + g (p + 1) (q + 1)

theorem krawBalanced_zero (g : Nat → Nat → Int) : KrawBalanced 0 g := by
  intro p _ hp; omega

theorem krawBalanced_step {r : Nat} {g : Nat → Nat → Int} (h : KrawBalanced r g) :
    KrawBalanced (r + 1) (krawStep r g) := by
  intro p q hp
  unfold krawStep
  by_cases hpr : p < r
  · have hp1 : p + 1 ≤ r := hpr
    have hp0 : p ≤ r := Nat.le_of_lt hpr
    simp only [hp0, hp1, ↓reduceIte]
    have h1 := h p q hpr
    have h2 := h p (q + 1) hpr
    omega
  · have hpeq : p = r := by omega
    subst hpeq
    have hle : p ≤ p := Nat.le_refl p
    have hgt : ¬ (p + 1 ≤ p) := by omega
    simp only [hle, hgt, ↓reduceIte]
    omega

/-- Exact integer Krawtchouk coefficient `K(n, k, j) = ∑_{t=0}^j (-1)^t C(k, t) C(n - k, j - t)`,
    giving the exact coefficient of `d[j]` in `(H^{⊗ n} d)[k]`. -/
def krawtchouk (n k j : Nat) : Int :=
  sumInt j fun t =>
    signInt t * ((binom k t * binom (n - k) (j - t) : Nat) : Int)

theorem krawStep_natAbs_le {r M : Nat} {g : Nat → Nat → Int}
    (h : ∀ p q, (g p q).natAbs ≤ M) (p q : Nat) :
    (krawStep r g p q).natAbs ≤ 2 * M := by
  unfold krawStep
  split
  · have h1 := h p q; have h2 := h p (q + 1); omega
  · split
    · have h1 := h r q; have h2 := h r (q + 1); omega
    · omega

theorem krawIterFrom_natAbs_le (r k M : Nat) (g : Nat → Nat → Int)
    (h : ∀ p q, (g p q).natAbs ≤ M) (p q : Nat) :
    (krawIterFrom r k g p q).natAbs ≤ 2 ^ k * M := by
  induction k generalizing r M g p q with
  | zero => simpa [krawIterFrom] using h p q
  | succ k ih =>
    have h1 := ih (r + 1) (2 * M) (krawStep r g) (krawStep_natAbs_le h) p q
    rw [Nat.pow_succ]
    calc (krawIterFrom (r + 1) k (krawStep r g) p q).natAbs ≤ 2 ^ k * (2 * M) := h1
      _ = 2 ^ k * 2 * M := (Nat.mul_assoc _ _ _).symm

theorem krawTransform_natAbs_le (n M : Nat) (f : Nat → Int)
    (h : ∀ j, (f j).natAbs ≤ M) (p : Nat) :
    (krawTransform n f p).natAbs ≤ 2 ^ n * M := by
  apply krawIterFrom_natAbs_le
  intro a b
  split
  · exact h b
  · omega



private theorem applyQGate_h_comm {m : Nat} (i j : Fin m) (st : QState m) :
    applyQGate (.h i) (applyQGate (.h j) st) = applyQGate (.h j) (applyQGate (.h i) st) := by
  by_cases hne : i = j
  · subst hne; rfl
  · cases st with
    | mk amp h =>
      simp only [applyQGate, QState.mk.injEq, and_true]
      funext bs
      simp only [Bits.get_set_ne bs hne, Bits.get_set_ne bs (Ne.symm hne),
        Bits.set_set_comm bs hne]
      cases bs.get i <;> cases bs.get j <;> simp <;> omega

private theorem evalQGates_hList_perm {m : Nat} {l1 l2 : List (Fin m)} (hp : l1.Perm l2)
    (st : QState m) :
    evalQGates (l1.map QGate.h) st = evalQGates (l2.map QGate.h) st := by
  induction hp generalizing st with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, evalQGates, List.foldl_cons] at ih ⊢
    exact ih (applyQGate (.h x) st)
  | swap x y l =>
    simp only [List.map_cons, evalQGates, List.foldl_cons]
    rw [applyQGate_h_comm y x st]
  | trans _ _ ih1 ih2 =>
    rw [ih1 st, ih2 st]

private def countOn {m : Nat} (l : List (Fin m)) (bs : Bits m) : Nat :=
  l.countP (fun i => bs.get i)

private theorem countOn_le {m : Nat} (l : List (Fin m)) (bs : Bits m) :
    countOn l bs ≤ l.length :=
  List.countP_le_length

private theorem countOn_set_not_mem {m : Nat} {l : List (Fin m)} {t : Fin m} (hnot : t ∉ l)
    (bs : Bits m) (v : Bool) :
    countOn l (bs.set t v) = countOn l bs := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    have hne : t ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hr : t ∉ r := fun h => hnot (List.mem_cons_of_mem a h)
    simp only [countOn, List.countP_cons, Bits.get_set_ne bs hne v]
    have := ih hr
    simp only [countOn] at this
    rw [this]

private theorem evalQGates_hList_krawGen {m : Nat}
    (suf pre : List (Fin m))
    (hnd : (pre ++ suf).Nodup)
    (st0 : QState m) (g : Nat → Nat → Int)
    (hbal : KrawBalanced pre.length g)
    (hst : ∀ bs, st0.amp bs = g (countOn pre bs) (countOn suf bs)) :
    ∀ bs, (evalQGates (suf.map QGate.h) st0).amp bs =
      krawIterFrom pre.length suf.length g (countOn pre bs + countOn suf bs) 0 := by
  induction suf generalizing pre st0 g with
  | nil =>
    intro bs
    simp only [List.map_nil, evalQGates, List.foldl_nil, List.length_nil, krawIterFrom,
      countOn, List.countP_nil, Nat.add_zero]
    exact hst bs
  | cons t rest ih =>
    intro bs
    simp only [List.map_cons, evalQGates, List.foldl_cons, List.length_cons, krawIterFrom]
    have hperm : (pre ++ t :: rest).Perm ((t :: pre) ++ rest) :=
      List.perm_middle (l₁ := pre) (l₂ := rest) (a := t)
    have hnd' : ((t :: pre) ++ rest).Nodup := hperm.nodup_iff.mp hnd
    have ht_not_pre : t ∉ pre := by
      have h1 : t ∉ pre ++ rest := (List.nodup_cons.mp hnd').1
      exact fun h => h1 (List.mem_append_left rest h)
    have ht_not_rest : t ∉ rest := by
      have h1 : t ∉ pre ++ rest := (List.nodup_cons.mp hnd').1
      exact fun h => h1 (List.mem_append_right pre h)
    have hst1 : ∀ bs', (applyQGate (.h t) st0).amp bs' =
        krawStep pre.length g (countOn (t :: pre) bs') (countOn rest bs') := by
      intro bs'
      simp only [applyQGate]
      have hpre_f : countOn pre (bs'.set t false) = countOn pre bs' :=
        countOn_set_not_mem ht_not_pre bs' false
      have hpre_t : countOn pre (bs'.set t true) = countOn pre bs' :=
        countOn_set_not_mem ht_not_pre bs' true
      have hrest_f : countOn rest (bs'.set t false) = countOn rest bs' :=
        countOn_set_not_mem ht_not_rest bs' false
      have hrest_t : countOn rest (bs'.set t true) = countOn rest bs' :=
        countOn_set_not_mem ht_not_rest bs' true
      have hsuf_f : countOn (t :: rest) (bs'.set t false) = countOn rest bs' := by
        simp only [countOn, List.countP_cons, Bits.get_set_same, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero]
        exact hrest_f
      have hsuf_t : countOn (t :: rest) (bs'.set t true) = countOn rest bs' + 1 := by
        simp only [countOn, List.countP_cons, Bits.get_set_same, ↓reduceIte]
        exact congrArg (· + 1) hrest_t
      rw [hst (bs'.set t false), hst (bs'.set t true), hpre_f, hpre_t, hsuf_f, hsuf_t]
      have hple : countOn pre bs' ≤ pre.length := countOn_le pre bs'
      cases htval : bs'.get t with
      | false =>
        have htp : countOn (t :: pre) bs' = countOn pre bs' := by
          simp [countOn, htval]
        rw [htp]
        simp [krawStep, hple]
      | true =>
        have htp : countOn (t :: pre) bs' = countOn pre bs' + 1 := by
          simp [countOn, htval]
        rw [htp]
        by_cases hlt : countOn pre bs' < pre.length
        · have hle1 : countOn pre bs' + 1 ≤ pre.length := hlt
          simp only [krawStep, hle1, ↓reduceIte]
          exact hbal (countOn pre bs') (countOn rest bs') hlt
        · have heq : countOn pre bs' = pre.length := by omega
          rw [heq]
          have hgt : ¬ (pre.length + 1 ≤ pre.length) := by omega
          simp [krawStep, hgt]
    have hrec := ih (t :: pre) hnd' (applyQGate (.h t) st0) (krawStep pre.length g)
      (krawBalanced_step hbal) hst1 bs
    have hsum : countOn (t :: pre) bs + countOn rest bs =
        countOn pre bs + countOn (t :: rest) bs := by
      simp only [countOn, List.countP_cons]
      cases bs.get t <;> simp <;> omega
    change (evalQGates (rest.map QGate.h) (applyQGate (.h t) st0)).amp bs = _
    rw [hrec]
    simp only [List.length_cons, hsum]

private theorem evalQGates_hList_kraw {m : Nat} (l : List (Fin m)) (hnd : l.Nodup)
    (aux : Bits m → Nat) (haux : ∀ i ∈ l, ∀ bs v, aux (bs.set i v) = aux bs)
    (st : QState m) (f : Nat → Nat → Int)
    (hst : ∀ bs, st.amp bs = f (countOn l bs) (aux bs)) :
    ∀ bs, (evalQGates (l.map QGate.h) st).amp bs =
      krawTransform l.length (fun q => f q (aux bs)) (countOn l bs) := by
  intro bs0
  let k0 := aux bs0
  let stK : QState m := { amp := fun bs => f (countOn l bs) k0, hadamards := st.hadamards }
  have hagree : ∀ (l' : List (Fin m)) (s1 s2 : QState m),
      (∀ i ∈ l', ∀ bs v, aux (bs.set i v) = aux bs) →
      (∀ bs, aux bs = k0 → s1.amp bs = s2.amp bs) →
      ∀ bs, aux bs = k0 →
        (evalQGates (l'.map QGate.h) s1).amp bs = (evalQGates (l'.map QGate.h) s2).amp bs := by
    intro l'
    induction l' with
    | nil => intro s1 s2 _ heq bs hax; exact heq bs hax
    | cons i r ihr =>
      intro s1 s2 haxl heq bs hax
      simp only [List.map_cons, evalQGates, List.foldl_cons]
      apply ihr (applyQGate (.h i) s1) (applyQGate (.h i) s2)
        (fun j hj => haxl j (List.mem_cons_of_mem i hj))
      · intro bs' hax'
        simp only [applyQGate]
        have hf : aux (bs'.set i false) = k0 := by
          rw [haxl i (List.mem_cons_self ..) bs' false, hax']
        have ht : aux (bs'.set i true) = k0 := by
          rw [haxl i (List.mem_cons_self ..) bs' true, hax']
        rw [heq _ hf, heq _ ht]
      · exact hax
  rw [hagree l st stK haux (fun bs hax => by rw [hst bs, hax]) bs0 rfl]
  have hgen := evalQGates_hList_krawGen l [] (by simpa using hnd) stK
    (fun a b => if a = 0 then f b k0 else 0) (krawBalanced_zero _)
    (fun bs => by simp [stK, countOn]) bs0
  simpa [krawTransform, countOn] using hgen

/-- Exact 2D Krawtchouk step for `symAllH` on a bi-symmetric table `D a b` with `w` ones in `s`. -/
def biKrawTransform (m w : Nat) (D : Nat → Nat → Int) : Nat → Nat → Int :=
  let D1 : Nat → Nat → Int := fun a b => krawTransform w (fun a' => D a' b) a
  fun a b => krawTransform (m - w) (fun b' => D1 a b') b

private theorem countOn_filter_eq_hwOn {m : Nat} (s bs : Bits m) :
    countOn ((List.finRange m).filter (fun i => s.get i)) bs = hwOn s bs := by
  induction s with
  | nil => cases bs; rfl
  | cons sb srest ih =>
    cases bs with
    | cons b brest =>
      rw [List.finRange_succ, List.filter_cons]
      have hmap : ((List.finRange _).map Fin.succ).filter (fun i => (Bits.cons sb srest).get i) =
          ((List.finRange _).filter (fun i => srest.get i)).map Fin.succ := by
        rw [List.filter_map]; rfl
      have h0s : (Bits.cons sb srest).get 0 = sb := rfl
      have h0b : (Bits.cons b brest).get 0 = b := rfl
      rw [h0s]
      cases sb with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hmap, countOn, List.countP_map, hwOn,
          Bool.false_and, Nat.zero_add]
        exact ih brest
      | true =>
        simp only [↓reduceIte, hmap, countOn, List.countP_cons, List.countP_map, hwOn,
          Bool.true_and, h0b]
        have hcomp : (fun i => (Bits.cons b brest).get i) ∘ Fin.succ = fun i => brest.get i := by
          funext i; rfl
        rw [hcomp]
        have h := ih brest
        simp only [countOn] at h
        rw [h]
        cases b <;> simp <;> omega

private theorem countOn_filter_eq_hwOff {m : Nat} (s bs : Bits m) :
    countOn ((List.finRange m).filter (fun i => !s.get i)) bs = hwOff s bs := by
  induction s with
  | nil => cases bs; rfl
  | cons sb srest ih =>
    cases bs with
    | cons b brest =>
      rw [List.finRange_succ, List.filter_cons]
      have hmap : ((List.finRange _).map Fin.succ).filter (fun i => !(Bits.cons sb srest).get i) =
          ((List.finRange _).filter (fun i => !srest.get i)).map Fin.succ := by
        rw [List.filter_map]; rfl
      have h0s : (Bits.cons sb srest).get 0 = sb := rfl
      have h0b : (Bits.cons b brest).get 0 = b := rfl
      rw [h0s]
      cases sb with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmap, countOn,
          List.countP_map, hwOff, Bool.false_and, Nat.zero_add]
        exact ih brest
      | false =>
        simp only [Bool.not_false, ↓reduceIte, hmap, countOn, List.countP_cons,
          List.countP_map, hwOff, Bool.true_and, h0b]
        have hcomp : (fun i => (Bits.cons b brest).get i) ∘ Fin.succ = fun i => brest.get i := by
          funext i; rfl
        rw [hcomp]
        have h := ih brest
        simp only [countOn] at h
        rw [h]
        cases b <;> simp <;> omega

private theorem length_filter_get {m : Nat} (s : Bits m) :
    ((List.finRange m).filter (fun i => s.get i)).length = hammingWeight s := by
  rw [← List.countP_eq_length_filter, hammingWeight_eq_countP]

private theorem length_filter_not_get {m : Nat} (s : Bits m) :
    ((List.finRange m).filter (fun i => !s.get i)).length = m - hammingWeight s := by
  have h1 : ∀ (l : List (Fin m)),
      (l.filter (fun i => s.get i)).length + (l.filter (fun i => !s.get i)).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a r ih =>
      simp only [List.filter_cons, List.length_cons]
      cases s.get a <;> simp <;> omega
  have h2 := h1 (List.finRange m)
  rw [length_filter_get, List.length_finRange] at h2
  omega

private theorem perm_filter_partition {α : Type} (p : α → Bool) (l : List α) :
    l.Perm (l.filter p ++ l.filter (fun x => !p x)) := by
  induction l with
  | nil => exact List.Perm.nil
  | cons a r ih =>
    simp only [List.filter_cons]
    cases p a with
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons a
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons a).trans List.perm_middle.symm

theorem evalQGates_symAllH_biSym {m : Nat} (s : Bits m) (st : QState m) (D : Nat → Nat → Int)
    (hD : IsBiSymVec s st.amp D) :
    IsBiSymVec s (evalQGates SymOp.symAllH.gates st).amp
      (biKrawTransform m (hammingWeight s) D) := by
  let lOn := (List.finRange m).filter (fun i => s.get i)
  let lOff := (List.finRange m).filter (fun i => !s.get i)
  have hperm : (List.finRange m).Perm (lOn ++ lOff) := perm_filter_partition (fun i => s.get i) _
  have hndOn : lOn.Nodup := (List.nodup_finRange m).filter _
  have hndOff : lOff.Nodup := (List.nodup_finRange m).filter _
  have hlenOn : lOn.length = hammingWeight s := length_filter_get s
  have hlenOff : lOff.length = m - hammingWeight s := length_filter_not_get s
  intro bs
  rw [SymOp.gates, evalQGates_hList_perm hperm st, List.map_append, evalQGates_append]
  have hstep1 : ∀ bs', (evalQGates (lOn.map QGate.h) st).amp bs' =
      krawTransform (hammingWeight s) (fun a' => D a' (hwOff s bs')) (hwOn s bs') := by
    intro bs'
    have haux : ∀ i ∈ lOn, ∀ b v, hwOff s (b.set i v) = hwOff s b := by
      intro i hi b v
      rw [← countOn_filter_eq_hwOff, ← countOn_filter_eq_hwOff]
      apply countOn_set_not_mem
      intro hmem
      have h1 : s.get i = true := (List.mem_filter.mp hi).2
      have h2 : !s.get i = true := (List.mem_filter.mp hmem).2
      simp [h1] at h2
    have h := evalQGates_hList_kraw lOn hndOn (hwOff s) haux st D
      (fun b => by rw [countOn_filter_eq_hwOn]; exact hD b) bs'
    rw [hlenOn, countOn_filter_eq_hwOn] at h
    exact h
  have haux2 : ∀ i ∈ lOff, ∀ b v, hwOn s (b.set i v) = hwOn s b := by
    intro i hi b v
    rw [← countOn_filter_eq_hwOn, ← countOn_filter_eq_hwOn]
    apply countOn_set_not_mem
    intro hmem
    have h1 : !s.get i = true := (List.mem_filter.mp hi).2
    have h2 : s.get i = true := (List.mem_filter.mp hmem).2
    simp [h2] at h1
  let D1 : Nat → Nat → Int := fun a b => krawTransform (hammingWeight s) (fun a' => D a' b) a
  have hstep2 := evalQGates_hList_kraw lOff hndOff (hwOn s) haux2
    (evalQGates (lOn.map QGate.h) st) (fun b a => D1 a b)
    (fun b => by rw [countOn_filter_eq_hwOff]; exact hstep1 b) bs
  rw [hlenOff, countOn_filter_eq_hwOff] at hstep2
  exact hstep2

/-- Pascal recurrence for `krawtchouk` when adding a `false` bit to `bs`. -/
private theorem krawtchouk_succ_same {m k j : Nat} (hk : k ≤ m) :
    krawtchouk (m + 1) k (j + 1) = krawtchouk m k (j + 1) + krawtchouk m k j := by
  unfold krawtchouk
  have hsub : m + 1 - k = (m - k) + 1 := by omega
  rw [hsub]
  rw [sumInt_congr (n := j + 1) (g := fun t =>
    signInt t * ((binom k t * binom (m - k) (j + 1 - t) : Nat) : Int) +
    (if t ≤ j then signInt t * ((binom k t * binom (m - k) (j - t) : Nat) : Int) else 0))]
  · rw [sumInt_add]
    congr 1
    simp only [sumInt, Nat.not_le.mpr (Nat.lt_succ_self j), ↓reduceIte, Int.add_zero]
    exact sumInt_congr (fun t ht => by simp [ht])
  · intro t ht
    by_cases hlt : t ≤ j
    · have h1 : j + 1 - t = (j - t) + 1 := by omega
      rw [h1, binom]
      simp only [hlt, ↓reduceIte]
      push_cast
      rw [Int.mul_add, Int.mul_add, Int.add_comm]
    · have heq : t = j + 1 := by omega
      subst heq
      simp only [Nat.sub_self, binom_zero_right, Nat.not_le.mpr (Nat.lt_succ_self j), ↓reduceIte,
        Int.add_zero]

/-- Pascal recurrence for `krawtchouk` when adding a `true` bit to `bs`. -/
private theorem krawtchouk_succ_succ {m k j : Nat} (hk : k ≤ m) :
    krawtchouk (m + 1) (k + 1) (j + 1) = krawtchouk m k (j + 1) - krawtchouk m k j := by
  unfold krawtchouk
  have hsub : m + 1 - (k + 1) = m - k := by omega
  rw [hsub]
  rw [sumInt_succ_shift j, sumInt_succ_shift j]
  simp only [Nat.sub_zero, binom_zero_right]
  have htail : sumInt j (fun t =>
        signInt (t + 1) * ((binom (k + 1) (t + 1) * binom (m - k) (j + 1 - (t + 1)) : Nat) : Int)) =
      sumInt j (fun t =>
        signInt (t + 1) * ((binom k (t + 1) * binom (m - k) (j - t) : Nat) : Int)) -
      sumInt j (fun t =>
        signInt t * ((binom k t * binom (m - k) (j - t) : Nat) : Int)) := by
    rw [← sumInt_sub]
    apply sumInt_congr
    intro t _
    have hs : signInt (t + 1) = - signInt t := by
      unfold signInt
      have : (t + 1) % 2 = (t % 2 + 1) % 2 := Nat.add_mod t 1 2
      have h0 : t % 2 = 0 ∨ t % 2 = 1 := by omega
      rcases h0 with h0 | h0 <;> simp [this, h0]
    simp only [binom, Nat.succ_sub_succ_eq_sub]
    push_cast
    rw [Int.add_mul, Int.mul_add, hs]
    have hneg : ∀ (x y : Int), (-x) * y = -(x * y) := Int.neg_mul
    rw [hneg, hneg]
    omega
  rw [htail]
  have htail2 : sumInt j (fun t =>
        signInt (t + 1) * ((binom k (t + 1) * binom (m - k) (j + 1 - (t + 1)) : Nat) : Int)) =
      sumInt j (fun t =>
        signInt (t + 1) * ((binom k (t + 1) * binom (m - k) (j - t) : Nat) : Int)) := by
    apply sumInt_congr
    intro t _
    simp [Nat.succ_sub_succ_eq_sub]
  rw [htail2]
  omega


private theorem sumInt_recombine_add (m : Nat) (c g : Nat → Int) :
    sumInt m (fun j => c j * g j) + sumInt m (fun j => c j * g (j + 1)) =
      c 0 * g 0 + sumInt m (fun j => (c (j + 1) + c j) * g (j + 1)) - c (m + 1) * g (m + 1) := by
  induction m with
  | zero => simp [sumInt, Int.add_mul]; omega
  | succ m ih =>
    simp only [sumInt] at ih ⊢
    have hmul : (c (m + 1 + 1) + c (m + 1)) * g (m + 1 + 1) =
        c (m + 1 + 1) * g (m + 1 + 1) + c (m + 1) * g (m + 1 + 1) := Int.add_mul ..
    omega

private theorem sumInt_recombine_sub (m : Nat) (c g : Nat → Int) :
    sumInt m (fun j => c j * g j) - sumInt m (fun j => c j * g (j + 1)) =
      c 0 * g 0 + sumInt m (fun j => (c (j + 1) - c j) * g (j + 1)) - c (m + 1) * g (m + 1) := by
  induction m with
  | zero => simp [sumInt, Int.sub_mul]; omega
  | succ m ih =>
    simp only [sumInt] at ih ⊢
    have hmul : (c (m + 1 + 1) - c (m + 1)) * g (m + 1 + 1) =
        c (m + 1 + 1) * g (m + 1 + 1) - c (m + 1) * g (m + 1 + 1) := Int.sub_mul ..
    omega

/-- **1D KRAWTCHOUK IDENTITY (PROVED).**
    The zero-multiplication `krawTransform n f k` equals the exact Krawtchouk polynomial sum
    `∑_{j=0}^n krawtchouk n k j * f j`. -/
theorem krawTransform_eq_krawtchouk (n : Nat) (f : Nat → Int) (k : Nat) (hk : k ≤ n) :
    krawTransform n f k = sumInt n fun j => krawtchouk n k j * f j := by
  have hH : ∀ (m : Nat) (g : Nat → Int) (bs : Bits m),
      (evalQGates (SymOp.symAllH.gates) { amp := fun b => g (hammingWeight b), hadamards := 0 }).amp bs =
        sumInt m fun j => krawtchouk m (hammingWeight bs) j * g j := by
    intro m
    induction m with
    | zero =>
      intro g bs
      cases bs
      simp [SymOp.gates, evalQGates, sumInt, krawtchouk, hammingWeight, signInt, binom]
    | succ m ih =>
      intro g bs
      cases bs with
      | cons b0 brest =>
        have hsplit : (SymOp.symAllH (m := m + 1)).gates =
            QGate.h ⟨0, Nat.zero_lt_succ m⟩ :: (List.finRange m).map (fun i => QGate.h i.succ) := by
          simp [SymOp.gates, List.finRange_succ, List.map_map, Function.comp]
        rw [hsplit]
        simp only [evalQGates, List.foldl_cons]
        have htail : ∀ (st : QState (m + 1)) (h0 : Bool → Bits m → Int),
            (∀ b r, st.amp (.cons b r) = h0 b r) →
            ∀ b r, (evalQGates ((List.finRange m).map (fun i => QGate.h i.succ)) st).amp (.cons b r) =
              (evalQGates (SymOp.symAllH (m := m)).gates { amp := h0 b, hadamards := 0 }).amp r := by
          intro st h0 hst
          have hl : ∀ (l : List (Fin m)) (s1 : QState (m + 1)) (s2 : Bool → QState m),
              (∀ b r, s1.amp (.cons b r) = (s2 b).amp r) →
              ∀ b r, (evalQGates (l.map (fun i => QGate.h i.succ)) s1).amp (.cons b r) =
                (evalQGates (l.map QGate.h) (s2 b)).amp r := by
            intro l
            induction l with
            | nil => intro s1 s2 hs b r; exact hs b r
            | cons j js ihj =>
              intro s1 s2 hs b r
              simp only [List.map_cons, evalQGates, List.foldl_cons]
              apply ihj (applyQGate (.h j.succ) s1) (fun c => applyQGate (.h j) (s2 c))
              intro c r'
              simp only [applyQGate]
              have hg : (Bits.cons c r').get j.succ = r'.get j := rfl
              have hsf : (Bits.cons c r').set j.succ false = .cons c (r'.set j false) := rfl
              have hst' : (Bits.cons c r').set j.succ true = .cons c (r'.set j true) := rfl
              rw [hg, hsf, hst']
              cases r'.get j <;> simp [hs]
          exact hl (List.finRange m) st (fun b => { amp := h0 b, hadamards := 0 }) hst
        let st1 := applyQGate (.h ⟨0, Nat.zero_lt_succ m⟩)
          { amp := fun b => g (hammingWeight b), hadamards := 0 }
        have hst1 : ∀ b (r : Bits m), st1.amp (.cons b r) =
            if b then g (hammingWeight r) - g (hammingWeight r + 1)
            else g (hammingWeight r) + g (hammingWeight r + 1) := by
          intro b r
          have hg : (Bits.cons b r).get ⟨0, Nat.zero_lt_succ m⟩ = b := rfl
          have hsf : (Bits.cons b r).set ⟨0, Nat.zero_lt_succ m⟩ false = .cons false r := rfl
          have hst' : (Bits.cons b r).set ⟨0, Nat.zero_lt_succ m⟩ true = .cons true r := rfl
          simp only [st1, applyQGate, hg, hsf, hst', hammingWeight]
          cases b <;> simp [Nat.add_comm]
        change (evalQGates ((List.finRange m).map (fun i => QGate.h i.succ)) st1).amp (.cons b0 brest) = _
        rw [htail st1 (fun b r =>
          if b then g (hammingWeight r) - g (hammingWeight r + 1)
          else g (hammingWeight r) + g (hammingWeight r + 1)) hst1 b0 brest]
        rw [ih (fun q => if b0 then g q - g (q + 1) else g q + g (q + 1)) brest]
        let k := hammingWeight brest
        have hkle : k ≤ m := hammingWeight_le brest
        have hk0 : ∀ n' k', krawtchouk n' k' 0 = 1 := fun n' k' => by
          simp [krawtchouk, sumInt, signInt, binom]
        have hk_gt : ∀ n' k' j', n' < j' → k' ≤ n' → krawtchouk n' k' j' = 0 := by
          intro n' k' j' hgt hk'
          unfold krawtchouk
          have hz : ∀ r, r ≤ j' → (∀ t, t ≤ r →
              signInt t * ((binom k' t * binom (n' - k') (j' - t) : Nat) : Int) = 0) →
              sumInt r (fun t => signInt t * ((binom k' t * binom (n' - k') (j' - t) : Nat) : Int)) = 0 := by
            intro r
            induction r with
            | zero => intro _ h0; exact h0 0 (Nat.le_refl 0)
            | succ r ihr =>
              intro hr h0
              simp only [sumInt]
              rw [ihr (by omega) (fun t ht => h0 t (Nat.le_succ_of_le ht)), h0 (r + 1) (Nat.le_refl _)]
              rfl
          apply hz j' (Nat.le_refl j')
          intro t _
          by_cases htk : k' < t
          · rw [binom_gt htk]; simp
          · have hgt2 : n' - k' < j' - t := by omega
            rw [binom_gt hgt2]; simp
        have hzero : krawtchouk m k (m + 1) = 0 := hk_gt m k (m + 1) (Nat.lt_succ_self m) hkle
        cases b0 with
        | false =>
          have hhw : hammingWeight (Bits.cons false brest) = k := by simp [hammingWeight, k]
          rw [hhw]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 : sumInt m (fun j => krawtchouk m k j * (g j + g (j + 1))) =
              sumInt m (fun j => krawtchouk m k j * g j) +
              sumInt m (fun j => krawtchouk m k j * g (j + 1)) := by
            rw [← sumInt_add]; apply sumInt_congr; intro j _; rw [Int.mul_add]
          rw [h1, sumInt_recombine_add, hzero, Int.zero_mul, Int.sub_zero,
            sumInt_succ_shift m (fun j => krawtchouk (m + 1) k j * g j), hk0, hk0]
          congr 1
          apply sumInt_congr
          intro j _
          rw [krawtchouk_succ_same hkle]
        | true =>
          have hhw : hammingWeight (Bits.cons true brest) = k + 1 := by simp [hammingWeight, k]; omega
          rw [hhw]
          simp only [↓reduceIte]
          have h1 : sumInt m (fun j => krawtchouk m k j * (g j - g (j + 1))) =
              sumInt m (fun j => krawtchouk m k j * g j) -
              sumInt m (fun j => krawtchouk m k j * g (j + 1)) := by
            rw [← sumInt_sub]; apply sumInt_congr; intro j _; rw [Int.mul_sub]
          rw [h1, sumInt_recombine_sub, hzero, Int.zero_mul, Int.sub_zero,
            sumInt_succ_shift m (fun j => krawtchouk (m + 1) (k + 1) j * g j), hk0, hk0]
          congr 1
          apply sumInt_congr
          intro j _
          rw [krawtchouk_succ_succ hkle]
  let z : Bits n := bitsOfWeight n 0
  have hzw : hammingWeight z = 0 := hammingWeight_bitsOfWeight n 0 (Nat.zero_le n)
  have hbi := evalQGates_symAllH_biSym z
    { amp := fun b => f (hammingWeight b), hadamards := 0 }
    (fun _ b => f b)
    (fun bs => by
      have h1 : hwOn z bs = 0 := by have := hwOn_le z bs; omega
      have h2 := hwOn_add_hwOff z bs
      have h3 : hwOff z bs = hammingWeight bs := by omega
      simp [h3])
    (bitsOfWeight n k)
  have h1 : hwOn z (bitsOfWeight n k) = 0 := by have := hwOn_le z (bitsOfWeight n k); omega
  have h2 : hwOff z (bitsOfWeight n k) = k := by
    have ha := hwOn_add_hwOff z (bitsOfWeight n k)
    rw [hammingWeight_bitsOfWeight n k hk] at ha
    omega
  rw [hzw, h1, h2] at hbi
  simp only [biKrawTransform, krawTransform, krawIterFrom, Nat.sub_zero, ↓reduceIte] at hbi
  have hH' := hH n f (bitsOfWeight n k)
  rw [hammingWeight_bitsOfWeight n k hk] at hH'
  unfold krawTransform
  rw [← hbi, hH']

/-- **1D DICKE-SUBSPACE HADAMARD THEOREM (PROVED).** -/
theorem evalVec_symAllH {m : Nat} (st : QState m) (d : Fin (m + 1) → Int)
    (hd : IsSymVec m st.amp d) :
    IsSymVec m (evalQGates SymOp.symAllH.gates st).amp
      (fun k => sumInt m fun j =>
        if hj : j ≤ m then krawtchouk m k.val j * d ⟨j, Nat.lt_succ_of_le hj⟩ else 0) := by
  let f : Nat → Int := fun j => if hj : j ≤ m then d ⟨j, Nat.lt_succ_of_le hj⟩ else 0
  let z : Bits m := bitsOfWeight m 0
  have hzw : hammingWeight z = 0 := hammingWeight_bitsOfWeight m 0 (Nat.zero_le m)
  have hbi := evalQGates_symAllH_biSym z st (fun _ b => f b) (fun bs => by
    have h1 : hwOn z bs = 0 := by have := hwOn_le z bs; omega
    have h2 := hwOn_add_hwOff z bs
    have h3 : hwOff z bs = hammingWeight bs := by omega
    rw [h3, hd bs]
    simp [f, hammingWeight_le bs])
  intro bs
  have h := hbi bs
  have h1 : hwOn z bs = 0 := by have := hwOn_le z bs; omega
  have h2 : hwOff z bs = hammingWeight bs := by have := hwOn_add_hwOff z bs; omega
  rw [hzw, h1, h2] at h
  simp only [biKrawTransform, krawTransform, krawIterFrom, Nat.sub_zero, ↓reduceIte] at h
  rw [h]
  have hkt := krawTransform_eq_krawtchouk m f (hammingWeight bs) (hammingWeight_le bs)
  unfold krawTransform at hkt
  rw [hkt]
  apply sumInt_congr
  intro j hj
  simp [f, hj]

/-! ## 5. Exact Binomial Acceptance-Weight Identities -/

private theorem sumNat_pascal (n : Nat) (g : Nat → Nat) :
    sumNat n (fun i => binom n i * g i) + sumNat n (fun i => binom n i * g (i + 1)) =
      sumNat (n + 1) (fun i => binom (n + 1) i * g i) := by
  have haux : ∀ r, r ≤ n →
      sumNat r (fun i => binom n i * g i) + sumNat r (fun i => binom n i * g (i + 1)) +
        binom n (r + 1) * g (r + 1) =
      sumNat (r + 1) (fun i => binom (n + 1) i * g i) := by
    intro r
    induction r with
    | zero => intro _; simp [sumNat, binom, Nat.add_mul]; omega
    | succ r ihr =>
      intro hr
      have hprev := ihr (by omega)
      simp only [sumNat] at hprev ⊢
      have hb : binom (n + 1) (r + 1 + 1) * g (r + 1 + 1) =
          binom n (r + 1) * g (r + 1 + 1) + binom n (r + 1 + 1) * g (r + 1 + 1) := by
        have h1 : binom (n + 1) (r + 1 + 1) = binom n (r + 1) + binom n (r + 1 + 1) := rfl
        rw [h1, Nat.add_mul]
      omega
  have h := haux n (Nat.le_refl n)
  rw [binom_gt (Nat.lt_succ_self n), Nat.zero_mul, Nat.add_zero] at h
  exact h

private theorem sumNat_shift_zero (r : Nat) (g : Nat → Nat) :
    sumNat (r + 1) (fun i => if i = 0 then 0 else g (i - 1)) = sumNat r g := by
  induction r with
  | zero => simp [sumNat]
  | succ r ihr =>
    change sumNat (r + 1) (fun i => if i = 0 then 0 else g (i - 1)) +
      (if r + 2 = 0 then 0 else g (r + 2 - 1)) = sumNat r g + g (r + 1)
    rw [ihr]; simp

/-- Exact sum over all `2^m` basis states of a bi-symmetric function `f (hwOn s bs) (hwOff s bs)`. -/
theorem sumOver_biSym {m : Nat} (s : Bits m) (f : Nat → Nat → Nat) :
    sumOver m (fun bs => f (hwOn s bs) (hwOff s bs)) =
      sumNat (hammingWeight s) fun a =>
        sumNat (m - hammingWeight s) fun b =>
          binom (hammingWeight s) a * binom (m - hammingWeight s) b * f a b := by
  induction s generalizing f with
  | nil => simp [sumOver, sumNat, hammingWeight, hwOn, hwOff, binom]
  | @cons m' sb srest ih =>
    simp only [sumOver, hwOn, hwOff]
    have hws := hammingWeight_le srest
    cases sb with
    | false =>
      have hhw : hammingWeight (.cons false srest) = hammingWeight srest := by simp [hammingWeight]
      have hsub : m' + 1 - hammingWeight srest = (m' - hammingWeight srest) + 1 := by omega
      rw [hhw, hsub]
      have h0 : sumOver m' (fun bs => f (0 + hwOn srest bs) (0 + hwOff srest bs)) =
          sumNat (hammingWeight srest) fun a =>
            sumNat (m' - hammingWeight srest) fun b =>
              binom (hammingWeight srest) a * binom (m' - hammingWeight srest) b * f a b := by
        simpa using ih (fun a b => f a b)
      have h1 : sumOver m' (fun bs => f (0 + hwOn srest bs) (1 + hwOff srest bs)) =
          sumNat (hammingWeight srest) fun a =>
            sumNat (m' - hammingWeight srest) fun b =>
              binom (hammingWeight srest) a * binom (m' - hammingWeight srest) b * f a (b + 1) := by
        simpa [Nat.add_comm 1] using ih (fun a b => f a (b + 1))
      simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [h0, h1, ← sumNat_add]
      apply sumNat_congr
      intro a _
      have h2 := sumNat_pascal (m' - hammingWeight srest) (fun b => f a b)
      have h3 : sumNat (m' - hammingWeight srest)
            (fun b => binom (hammingWeight srest) a * binom (m' - hammingWeight srest) b * f a b) =
          binom (hammingWeight srest) a *
            sumNat (m' - hammingWeight srest) (fun b => binom (m' - hammingWeight srest) b * f a b) := by
        rw [← sumNat_mul_left]; apply sumNat_congr; intro b _; rw [Nat.mul_assoc]
      have h4 : sumNat (m' - hammingWeight srest)
            (fun b => binom (hammingWeight srest) a * binom (m' - hammingWeight srest) b * f a (b + 1)) =
          binom (hammingWeight srest) a *
            sumNat (m' - hammingWeight srest) (fun b => binom (m' - hammingWeight srest) b * f a (b + 1)) := by
        rw [← sumNat_mul_left]; apply sumNat_congr; intro b _; rw [Nat.mul_assoc]
      have h5 : sumNat (m' - hammingWeight srest + 1)
            (fun b => binom (hammingWeight srest) a * binom (m' - hammingWeight srest + 1) b * f a b) =
          binom (hammingWeight srest) a *
            sumNat (m' - hammingWeight srest + 1) (fun b => binom (m' - hammingWeight srest + 1) b * f a b) := by
        rw [← sumNat_mul_left]; apply sumNat_congr; intro b _; rw [Nat.mul_assoc]
      rw [h3, h4, h5, ← Nat.mul_add, h2]
    | true =>
      have hhw : hammingWeight (.cons true srest) = hammingWeight srest + 1 := by
        simp [hammingWeight]; omega
      have hsub : m' + 1 - (hammingWeight srest + 1) = m' - hammingWeight srest := by omega
      rw [hhw, hsub]
      have h0 : sumOver m' (fun bs => f (0 + hwOn srest bs) (0 + hwOff srest bs)) =
          sumNat (hammingWeight srest) fun a =>
            sumNat (m' - hammingWeight srest) fun b =>
              binom (hammingWeight srest) a * binom (m' - hammingWeight srest) b * f a b := by
        simpa using ih (fun a b => f a b)
      have h1 : sumOver m' (fun bs => f (1 + hwOn srest bs) (0 + hwOff srest bs)) =
          sumNat (hammingWeight srest) fun a =>
            sumNat (m' - hammingWeight srest) fun b =>
              binom (hammingWeight srest) a * binom (m' - hammingWeight srest) b * f (a + 1) b := by
        simpa [Nat.add_comm 1] using ih (fun a b => f (a + 1) b)
      simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [h0, h1]
      have houter := sumNat_pascal
      let g : Nat → Nat := fun a =>
        sumNat (m' - hammingWeight srest) (fun b => binom (m' - hammingWeight srest) b * f a b)
      have ha0 : sumNat (hammingWeight srest) (fun a =>
            sumNat (m' - hammingWeight srest) (fun b =>
              binom (hammingWeight srest) a * binom (m' - hammingWeight srest) b * f a b)) =
          sumNat (hammingWeight srest) (fun a => binom (hammingWeight srest) a * g a) := by
        apply sumNat_congr; intro a _
        rw [← sumNat_mul_left]; apply sumNat_congr; intro b _; rw [Nat.mul_assoc]
      have ha1 : sumNat (hammingWeight srest) (fun a =>
            sumNat (m' - hammingWeight srest) (fun b =>
              binom (hammingWeight srest) a * binom (m' - hammingWeight srest) b * f (a + 1) b)) =
          sumNat (hammingWeight srest) (fun a => binom (hammingWeight srest) a * g (a + 1)) := by
        apply sumNat_congr; intro a _
        rw [← sumNat_mul_left]; apply sumNat_congr; intro b _; rw [Nat.mul_assoc]
      have ha2 : sumNat (hammingWeight srest + 1) (fun a =>
            sumNat (m' - hammingWeight srest) (fun b =>
              binom (hammingWeight srest + 1) a * binom (m' - hammingWeight srest) b * f a b)) =
          sumNat (hammingWeight srest + 1) (fun a => binom (hammingWeight srest + 1) a * g a) := by
        apply sumNat_congr; intro a _
        rw [← sumNat_mul_left]; apply sumNat_congr; intro b _; rw [Nat.mul_assoc]
      rw [ha0, ha1, ha2, houter]

/-- Exact acceptance-weight formula for a bi-symmetric table `D` with `w = hammingWeight s`
    and output reference bit `bOut = s.get out`. -/
def symAcceptWeight (m w : Nat) (bOut : Bool) (D : Nat → Nat → Int) : Nat :=
  if bOut then
    sumNat w fun a =>
      if a = 0 then 0
      else sumNat (m - w) fun b =>
        binom (w - 1) (a - 1) * binom (m - w) b * (D a b).natAbs ^ 2
  else
    sumNat w fun a =>
      sumNat (m - w) fun b =>
        if b = 0 then 0
        else binom w a * binom (m - w - 1) (b - 1) * (D a b).natAbs ^ 2

/-- Exact `acceptWeight` identity for any bi-symmetric state `IsBiSymVec s st.amp D` and any `out : Fin m`. -/
theorem acceptWeight_of_isBiSymVec {m : Nat} (s : Bits m) (st : QState m) (D : Nat → Nat → Int)
    (hD : IsBiSymVec s st.amp D) (out : Fin m) :
    acceptWeight st out = symAcceptWeight m (hammingWeight s) (s.get out) D := by
  have hgen : ∀ (m : Nat) (s : Bits m) (out : Fin m) (f : Nat → Nat → Nat),
      sumOver m (fun bs => if bs.get out then f (hwOn s bs) (hwOff s bs) else 0) =
        if s.get out then
          sumNat (hammingWeight s) fun a =>
            if a = 0 then 0
            else sumNat (m - hammingWeight s) fun b =>
              binom (hammingWeight s - 1) (a - 1) * binom (m - hammingWeight s) b * f a b
        else
          sumNat (hammingWeight s) fun a =>
            sumNat (m - hammingWeight s) fun b =>
              if b = 0 then 0
              else binom (hammingWeight s) a * binom (m - hammingWeight s - 1) (b - 1) * f a b := by
    intro m s
    induction s with
    | nil => intro out; exact Fin.elim0 out
    | @cons m' sb srest ih =>
      intro out f
      cases out with
      | mk idx hidx =>
        cases idx with
        | zero =>
          simp only [sumOver, Bits.get, Bool.false_eq_true, ↓reduceIte, sumOver_zero, Nat.zero_add,
            hwOn, hwOff]
          have hws := hammingWeight_le srest
          cases sb with
          | true =>
            have hhw : hammingWeight (.cons true srest) = hammingWeight srest + 1 := by
              simp [hammingWeight]; omega
            have hsub : m' + 1 - (hammingWeight srest + 1) = m' - hammingWeight srest := by omega
            simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              hhw, hsub, Nat.succ_sub_one]
            have hsum := sumOver_biSym srest (fun a b => f (a + 1) b)
            have hsum' : sumOver m' (fun bs => f (1 + hwOn srest bs) (0 + hwOff srest bs)) =
                sumNat (hammingWeight srest) fun a =>
                  sumNat (m' - hammingWeight srest) fun b =>
                    binom (hammingWeight srest) a * binom (m' - hammingWeight srest) b * f (a + 1) b := by
              simpa [Nat.add_comm 1] using hsum
            rw [hsum']
            rw [← sumNat_shift_zero (hammingWeight srest) (fun a =>
              sumNat (m' - hammingWeight srest) fun b =>
                binom (hammingWeight srest) a * binom (m' - hammingWeight srest) b * f (a + 1) b)]
            apply sumNat_congr; intro a _
            cases a with | zero => rfl | succ a' => rfl
          | false =>
            have hhw : hammingWeight (.cons false srest) = hammingWeight srest := by
              simp [hammingWeight]
            have hsub : m' + 1 - hammingWeight srest = (m' - hammingWeight srest) + 1 := by omega
            simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
              hhw, hsub, Nat.succ_sub_one]
            have hsum := sumOver_biSym srest (fun a b => f a (b + 1))
            have hsum' : sumOver m' (fun bs => f (0 + hwOn srest bs) (1 + hwOff srest bs)) =
                sumNat (hammingWeight srest) fun a =>
                  sumNat (m' - hammingWeight srest) fun b =>
                    binom (hammingWeight srest) a * binom (m' - hammingWeight srest) b * f a (b + 1) := by
              simpa [Nat.add_comm 1] using hsum
            rw [hsum']
            apply sumNat_congr
            intro a _
            rw [← sumNat_shift_zero (m' - hammingWeight srest) (fun b =>
              binom (hammingWeight srest) a * binom (m' - hammingWeight srest) b * f a (b + 1))]
            apply sumNat_congr; intro b _
            cases b with | zero => rfl | succ b' => rfl
        | succ k =>
          let out' : Fin _ := ⟨k, Nat.lt_of_succ_lt_succ hidx⟩
          have hget_cons : ∀ b (bs : Bits _), (Bits.cons b bs).get ⟨k + 1, hidx⟩ = bs.get out' :=
            fun _ _ => rfl
          simp only [sumOver, hget_cons, hwOn, hwOff]
          have hws := hammingWeight_le srest
          have hih0 := ih out' (fun a b => f a b)
          have hih_a := ih out' (fun a b => f (a + 1) b)
          have hih_b := ih out' (fun a b => f a (b + 1))
          have hpas := sumNat_pascal
          have hpas1 : ∀ (n : Nat) (g : Nat → Nat), 1 ≤ n →
              sumNat n (fun i => if i = 0 then 0 else binom (n - 1) (i - 1) * g i) +
              sumNat n (fun i => if i = 0 then 0 else binom (n - 1) (i - 1) * g (i + 1)) =
                sumNat (n + 1) (fun i => if i = 0 then 0 else binom n (i - 1) * g i) := by
            intro n g hn
            obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
            have hshift : ∀ r (h : Nat → Nat),
                sumNat (r + 1) (fun i => if i = 0 then 0 else h (i - 1)) = sumNat r h := by
              intro r h
              induction r with
              | zero => simp [sumNat]
              | succ r ihr =>
                change sumNat (r + 1) (fun i => if i = 0 then 0 else h (i - 1)) +
                    (if r + 2 = 0 then 0 else h (r + 2 - 1)) = sumNat r h + h (r + 1)
                rw [ihr]; simp
            rw [Nat.succ_sub_one]
            have hL1 : sumNat (n' + 1) (fun i => if i = 0 then 0 else binom n' (i - 1) * g i) =
                sumNat n' (fun i => binom n' i * g (i + 1)) := by
              have h := hshift n' (fun i => binom n' i * g (i + 1))
              rw [← h]; apply sumNat_congr; intro i _
              cases i with | zero => rfl | succ i' => rfl
            have hL2 : sumNat (n' + 1) (fun i => if i = 0 then 0 else binom n' (i - 1) * g (i + 1)) =
                sumNat n' (fun i => binom n' i * g (i + 2)) := by
              have h := hshift n' (fun i => binom n' i * g (i + 2))
              rw [← h]; apply sumNat_congr; intro i _
              cases i with | zero => rfl | succ i' => rfl
            have hR1 : sumNat (n' + 2) (fun i => if i = 0 then 0 else binom (n' + 1) (i - 1) * g i) =
                sumNat (n' + 1) (fun i => binom (n' + 1) i * g (i + 1)) := by
              have h := hshift (n' + 1) (fun i => binom (n' + 1) i * g (i + 1))
              rw [← h]; apply sumNat_congr; intro i _
              cases i with | zero => rfl | succ i' => rfl
            rw [hL1, hL2, hR1]
            exact hpas n' (fun i => g (i + 1))
          have hws_pos : srest.get out' = true → 1 ≤ hammingWeight srest := by
            intro ht
            have hc := hammingWeight_eq_countP srest
            have hpos : 0 < (List.finRange _).countP (fun i => srest.get i) :=
              List.countP_pos_iff.mpr ⟨out', List.mem_finRange out', ht⟩
            omega
          have hws_lt : srest.get out' = false → 1 ≤ m' - hammingWeight srest := by
            intro hf
            have hlen := length_filter_not_get srest
            have hmem : out' ∈ (List.finRange _).filter (fun i => !srest.get i) :=
              List.mem_filter.mpr ⟨List.mem_finRange out', by simp [hf]⟩
            have hpos : 0 < ((List.finRange _).filter (fun i => !srest.get i)).length :=
              List.length_pos_of_mem hmem
            omega
          cases sb with
          | false =>
            have hhw : hammingWeight (.cons false srest) = hammingWeight srest := by simp [hammingWeight]
            have hsub : m' + 1 - hammingWeight srest = (m' - hammingWeight srest) + 1 := by omega
            simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
              Nat.zero_add, hhw, hsub]
            have h1 : sumOver m' (fun bs => if bs.get out' then f (hwOn srest bs) (1 + hwOff srest bs) else 0) =
                sumOver m' (fun bs => if bs.get out' then f (hwOn srest bs) (hwOff srest bs + 1) else 0) := by
              apply sumOver_congr; intro bs; rw [Nat.add_comm 1]
            rw [h1, hih0, hih_b]
            cases hout : srest.get out' with
            | true =>
              simp only [↓reduceIte, ← sumNat_add]
              apply sumNat_congr; intro a _
              split
              · rfl
              · have hL : sumNat (m' - hammingWeight srest) (fun b =>
                      binom (hammingWeight srest - 1) (a - 1) * binom (m' - hammingWeight srest) b * f a b) =
                    binom (hammingWeight srest - 1) (a - 1) *
                      sumNat (m' - hammingWeight srest) (fun b => binom (m' - hammingWeight srest) b * f a b) := by
                  rw [← sumNat_mul_left]; apply sumNat_congr; intro b _; rw [Nat.mul_assoc]
                have hR : sumNat (m' - hammingWeight srest) (fun b =>
                      binom (hammingWeight srest - 1) (a - 1) * binom (m' - hammingWeight srest) b * f a (b + 1)) =
                    binom (hammingWeight srest - 1) (a - 1) *
                      sumNat (m' - hammingWeight srest) (fun b => binom (m' - hammingWeight srest) b * f a (b + 1)) := by
                  rw [← sumNat_mul_left]; apply sumNat_congr; intro b _; rw [Nat.mul_assoc]
                have hT : sumNat (m' - hammingWeight srest + 1) (fun b =>
                      binom (hammingWeight srest - 1) (a - 1) * binom (m' - hammingWeight srest + 1) b * f a b) =
                    binom (hammingWeight srest - 1) (a - 1) *
                      sumNat (m' - hammingWeight srest + 1) (fun b => binom (m' - hammingWeight srest + 1) b * f a b) := by
                  rw [← sumNat_mul_left]; apply sumNat_congr; intro b _; rw [Nat.mul_assoc]
                rw [hL, hR, hT, ← Nat.mul_add, hpas]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.succ_sub_one, ← sumNat_add]
              apply sumNat_congr; intro a _
              have hL : sumNat (m' - hammingWeight srest) (fun b =>
                    if b = 0 then 0 else binom (hammingWeight srest) a * binom (m' - hammingWeight srest - 1) (b - 1) * f a b) =
                  binom (hammingWeight srest) a *
                    sumNat (m' - hammingWeight srest) (fun b =>
                      if b = 0 then 0 else binom (m' - hammingWeight srest - 1) (b - 1) * f a b) := by
                rw [← sumNat_mul_left]; apply sumNat_congr; intro b _
                split <;> simp [Nat.mul_assoc]
              have hR : sumNat (m' - hammingWeight srest) (fun b =>
                    if b = 0 then 0 else binom (hammingWeight srest) a * binom (m' - hammingWeight srest - 1) (b - 1) * f a (b + 1)) =
                  binom (hammingWeight srest) a *
                    sumNat (m' - hammingWeight srest) (fun b =>
                      if b = 0 then 0 else binom (m' - hammingWeight srest - 1) (b - 1) * f a (b + 1)) := by
                rw [← sumNat_mul_left]; apply sumNat_congr; intro b _
                split <;> simp [Nat.mul_assoc]
              have hT : sumNat (m' - hammingWeight srest + 1) (fun b =>
                    if b = 0 then 0 else binom (hammingWeight srest) a * binom (m' - hammingWeight srest) (b - 1) * f a b) =
                  binom (hammingWeight srest) a *
                    sumNat (m' - hammingWeight srest + 1) (fun b =>
                      if b = 0 then 0 else binom (m' - hammingWeight srest) (b - 1) * f a b) := by
                rw [← sumNat_mul_left]; apply sumNat_congr; intro b _
                split <;> simp [Nat.mul_assoc]
              rw [sumNat_add, hL, hR, hT, ← Nat.mul_add]
              congr 1
              exact hpas1 (m' - hammingWeight srest) (fun b => f a b) (hws_lt hout)
          | true =>
            have hhw : hammingWeight (.cons true srest) = hammingWeight srest + 1 := by
              simp [hammingWeight]; omega
            have hsub : m' + 1 - (hammingWeight srest + 1) = m' - hammingWeight srest := by omega
            simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              Nat.zero_add, hhw, hsub]
            have h1 : sumOver m' (fun bs => if bs.get out' then f (1 + hwOn srest bs) (hwOff srest bs) else 0) =
                sumOver m' (fun bs => if bs.get out' then f (hwOn srest bs + 1) (hwOff srest bs) else 0) := by
              apply sumOver_congr; intro bs; rw [Nat.add_comm 1]
            rw [h1, hih0, hih_a]
            cases hout : srest.get out' with
            | true =>
              simp only [↓reduceIte, Nat.succ_sub_one]
              let g : Nat → Nat := fun a =>
                sumNat (m' - hammingWeight srest) (fun b => binom (m' - hammingWeight srest) b * f a b)
              have hL : sumNat (hammingWeight srest) (fun a =>
                    if a = 0 then 0 else sumNat (m' - hammingWeight srest) (fun b =>
                      binom (hammingWeight srest - 1) (a - 1) * binom (m' - hammingWeight srest) b * f a b)) =
                  sumNat (hammingWeight srest) (fun a =>
                    if a = 0 then 0 else binom (hammingWeight srest - 1) (a - 1) * g a) := by
                apply sumNat_congr; intro a _; split
                · rfl
                · rw [← sumNat_mul_left]; apply sumNat_congr; intro b _; rw [Nat.mul_assoc]
              have hR : sumNat (hammingWeight srest) (fun a =>
                    if a = 0 then 0 else sumNat (m' - hammingWeight srest) (fun b =>
                      binom (hammingWeight srest - 1) (a - 1) * binom (m' - hammingWeight srest) b * f (a + 1) b)) =
                  sumNat (hammingWeight srest) (fun a =>
                    if a = 0 then 0 else binom (hammingWeight srest - 1) (a - 1) * g (a + 1)) := by
                apply sumNat_congr; intro a _; split
                · rfl
                · rw [← sumNat_mul_left]; apply sumNat_congr; intro b _; rw [Nat.mul_assoc]
              have hT : sumNat (hammingWeight srest + 1) (fun a =>
                    if a = 0 then 0 else sumNat (m' - hammingWeight srest) (fun b =>
                      binom (hammingWeight srest) (a - 1) * binom (m' - hammingWeight srest) b * f a b)) =
                  sumNat (hammingWeight srest + 1) (fun a =>
                    if a = 0 then 0 else binom (hammingWeight srest) (a - 1) * g a) := by
                apply sumNat_congr; intro a _; split
                · rfl
                · rw [← sumNat_mul_left]; apply sumNat_congr; intro b _; rw [Nat.mul_assoc]
              rw [hL, hR, hT, hpas1 _ _ (hws_pos hout)]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              let g : Nat → Nat := fun a =>
                sumNat (m' - hammingWeight srest) (fun b =>
                  if b = 0 then 0 else binom (m' - hammingWeight srest - 1) (b - 1) * f a b)
              have hL : sumNat (hammingWeight srest) (fun a =>
                    sumNat (m' - hammingWeight srest) (fun b =>
                      if b = 0 then 0 else binom (hammingWeight srest) a * binom (m' - hammingWeight srest - 1) (b - 1) * f a b)) =
                  sumNat (hammingWeight srest) (fun a => binom (hammingWeight srest) a * g a) := by
                apply sumNat_congr; intro a _
                rw [← sumNat_mul_left]; apply sumNat_congr; intro b _
                split <;> simp [Nat.mul_assoc]
              have hR : sumNat (hammingWeight srest) (fun a =>
                    sumNat (m' - hammingWeight srest) (fun b =>
                      if b = 0 then 0 else binom (hammingWeight srest) a * binom (m' - hammingWeight srest - 1) (b - 1) * f (a + 1) b)) =
                  sumNat (hammingWeight srest) (fun a => binom (hammingWeight srest) a * g (a + 1)) := by
                apply sumNat_congr; intro a _
                rw [← sumNat_mul_left]; apply sumNat_congr; intro b _
                split <;> simp [Nat.mul_assoc]
              have hT : sumNat (hammingWeight srest + 1) (fun a =>
                    sumNat (m' - hammingWeight srest) (fun b =>
                      if b = 0 then 0 else binom (hammingWeight srest + 1) a * binom (m' - hammingWeight srest - 1) (b - 1) * f a b)) =
                  sumNat (hammingWeight srest + 1) (fun a => binom (hammingWeight srest + 1) a * g a) := by
                apply sumNat_congr; intro a _
                rw [← sumNat_mul_left]; apply sumNat_congr; intro b _
                split <;> simp [Nat.mul_assoc]
              rw [hL, hR, hT, hpas]
  unfold acceptWeight symAcceptWeight
  have hrew : sumOver m (fun bs => if bs.get out then (st.amp bs).natAbs ^ 2 else 0) =
      sumOver m (fun bs => if bs.get out then (D (hwOn s bs) (hwOff s bs)).natAbs ^ 2 else 0) := by
    apply sumOver_congr; intro bs; rw [hD bs]
  rw [hrew]
  exact hgen m s out (fun a b => (D a b).natAbs ^ 2)

/-- **1D DICKE-SUBSPACE ACCEPTANCE-WEIGHT IDENTITY (PROVED).**
    For any `m ≥ 1` and `S_m`-symmetric state `IsSymVec m st.amp d`,
    `acceptWeight st out = ∑_{k=1}^m C(m - 1, k - 1) * d[k]^2`. -/
theorem acceptWeight_of_isSymVec {m : Nat} (st : QState m) (d : Fin (m + 1) → Int)
    (hd : IsSymVec m st.amp d) (out : Fin m) :
    acceptWeight st out =
      sumNat m fun k =>
        if hk : 1 ≤ k ∧ k ≤ m then
          binom (m - 1) (k - 1) * (d ⟨k, Nat.lt_succ_of_le hk.2⟩).natAbs ^ 2
        else 0 := by
  let z : Bits m := bitsOfWeight m 0
  have hzw : hammingWeight z = 0 := hammingWeight_bitsOfWeight m 0 (Nat.zero_le m)
  have hzget : z.get out = false := by
    have hz : ∀ (r : Nat) (i : Fin r), (bitsOfWeight r 0).get i = false := by
      intro r
      induction r with
      | zero => intro i; exact Fin.elim0 i
      | succ r ihr =>
        intro i; cases i with | mk idx hidx =>
          cases idx with
          | zero => rfl
          | succ k => exact ihr ⟨k, Nat.lt_of_succ_lt_succ hidx⟩
    exact hz m out
  let D : Nat → Nat → Int := fun _ k => if hk : k ≤ m then d ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have hbi : IsBiSymVec z st.amp D := by
    intro bs
    have h1 : hwOn z bs = 0 := by have := hwOn_le z bs; omega
    have h2 : hwOff z bs = hammingWeight bs := by have := hwOn_add_hwOff z bs; omega
    rw [h2, hd bs]
    simp [D, hammingWeight_le bs]
  rw [acceptWeight_of_isBiSymVec z st D hbi out]
  simp only [symAcceptWeight, hzget, hzw, Bool.false_eq_true, ↓reduceIte, sumNat, binom,
    Nat.one_mul, Nat.sub_zero]
  apply sumNat_congr
  intro k hk
  cases k with
  | zero => simp
  | succ k' =>
    have h1 : 1 ≤ k' + 1 ∧ k' + 1 ≤ m := ⟨by omega, hk⟩
    simp [D, h1]

/-! ## 6. Deterministic Prefix-Free Parser (`parseSymOps` & `parseSymOpsOpt`) -/

/-- Fuel-indexed deterministic 2-gate-lookahead parser for canonical `SymOp` circuits. -/
def parseSymOpsFuel (m : Nat) : Nat → List (QGate m) → List (SymOp m)
  | 0, _ => []
  | fuel + 1, gs =>
    match gs with
    | .x _ :: _ =>
      if 2 ≤ m then .symAllX :: parseSymOpsFuel m fuel (gs.drop m) else []
    | .h _ :: .x _ :: _ =>
      if 2 ≤ m then .symAllZ :: parseSymOpsFuel m fuel (gs.drop (3 * m)) else []
    | .h _ :: .cnot _ _ _ :: _ =>
      if 2 ≤ m then .symAllCZ :: parseSymOpsFuel m fuel (gs.drop (3 * choose2 m)) else []
    | .h _ :: .toffoli _ _ _ _ _ :: _ =>
      if 3 ≤ m then .symAllCCZ :: parseSymOpsFuel m fuel (gs.drop (3 * choose3 m)) else []
    | .h _ :: _ =>
      if 2 ≤ m then .symAllH :: parseSymOpsFuel m fuel (gs.drop m) else []
    | _ => []

/-- Canonical 2-gate-lookahead parser for permutation-invariant circuits. -/
def parseSymOps {m : Nat} (gs : List (QGate m)) : List (SymOp m) :=
  parseSymOpsFuel m gs.length gs

private def qgateBEq {m : Nat} : QGate m → QGate m → Bool
  | .x t1, .x t2 => decide (t1 = t2)
  | .cnot c1 t1 _, .cnot c2 t2 _ => decide (c1 = c2 ∧ t1 = t2)
  | .toffoli a1 b1 t1 _ _, .toffoli a2 b2 t2 _ _ => decide (a1 = a2 ∧ b1 = b2 ∧ t1 = t2)
  | .h t1, .h t2 => decide (t1 = t2)
  | _, _ => false

private theorem qgateBEq_eq_true_iff {m : Nat} (g1 g2 : QGate m) :
    qgateBEq g1 g2 = true ↔ g1 = g2 := by
  cases g1 <;> cases g2 <;> simp [qgateBEq]

private def qgateListBEq {m : Nat} : List (QGate m) → List (QGate m) → Bool
  | [], [] => true
  | a :: r1, b :: r2 => qgateBEq a b && qgateListBEq r1 r2
  | _, _ => false

private theorem qgateListBEq_eq_true_iff {m : Nat} (l1 l2 : List (QGate m)) :
    qgateListBEq l1 l2 = true ↔ l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp [qgateListBEq]
  | cons a r1 ih =>
    cases l2 with
    | nil => simp [qgateListBEq]
    | cons b r2 => simp [qgateListBEq, qgateBEq_eq_true_iff, ih]

/-- Strict `Option` parser verifying exact gate-list equality `opsGates ops = gs`. -/
def parseSymOpsOpt {m : Nat} (gs : List (QGate m)) : Option (List (SymOp m)) :=
  let ops := parseSymOps gs
  if qgateListBEq (opsGates ops) gs then some ops else none

private theorem drop_append_eq {α : Type} (l1 l2 : List α) :
    (l1 ++ l2).drop l1.length = l2 := by
  induction l1 with
  | nil => simp
  | cons _ r ih => simp [ih]

theorem parseSymOpsFuel_length_le (m fuel : Nat) (gs : List (QGate m)) :
    (parseSymOpsFuel m fuel gs).length ≤ fuel := by
  induction fuel generalizing gs with
  | zero => simp [parseSymOpsFuel]
  | succ f ih =>
    unfold parseSymOpsFuel
    cases gs with
    | nil => simp
    | cons g1 r1 =>
      cases g1 with
      | x _ =>
        dsimp only
        split
        · simp only [List.length_cons]; exact Nat.succ_le_succ (ih _)
        · simp
      | cnot _ _ _ => simp
      | toffoli _ _ _ _ _ => simp
      | h _ =>
        cases r1 with
        | nil =>
          dsimp only
          split
          · simp only [List.length_cons]; exact Nat.succ_le_succ (ih _)
          · simp
        | cons g2 r2 =>
          cases g2 <;>
          · dsimp only
            split
            · simp only [List.length_cons]; exact Nat.succ_le_succ (ih _)
            · simp

theorem parseSymOps_length_le {m : Nat} (gs : List (QGate m)) :
    (parseSymOps gs).length ≤ gs.length :=
  parseSymOpsFuel_length_le m gs.length gs

private theorem finRange_first {m : Nat} (hm : 1 ≤ m) :
    ∃ r, List.finRange m = ⟨0, hm⟩ :: r := by
  cases m with
  | zero => omega
  | succ k => exact ⟨(List.finRange k).map Fin.succ, List.finRange_succ⟩

private theorem finRange_first2 {m : Nat} (hm : 2 ≤ m) :
    ∃ r, List.finRange m = ⟨0, by omega⟩ :: ⟨1, hm⟩ :: r := by
  cases m with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ j =>
      refine ⟨((List.finRange j).map Fin.succ).map Fin.succ, ?_⟩
      rw [List.finRange_succ, List.finRange_succ, List.map_cons]
      rfl

private theorem finRange_first3 {m : Nat} (hm : 3 ≤ m) :
    ∃ r, List.finRange m = ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: ⟨2, hm⟩ :: r := by
  cases m with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ j =>
      cases j with
      | zero => omega
      | succ l =>
        refine ⟨(((List.finRange l).map Fin.succ).map Fin.succ).map Fin.succ, ?_⟩
        rw [List.finRange_succ, List.finRange_succ, List.finRange_succ, List.map_cons, List.map_cons,
          List.map_cons]
        rfl

theorem parseSymOpsFuel_opsGates {m : Nat} (ops : List (SymOp m)) (hv : ValidSymOps m ops)
    (fuel : Nat) (hf : ops.length ≤ fuel) :
    parseSymOpsFuel m fuel (opsGates ops) = ops := by
  induction ops generalizing fuel with
  | nil =>
    cases fuel <;> rfl
  | cons op rest ih =>
    cases fuel with
    | zero => simp at hf
    | succ f =>
      have hf' : rest.length ≤ f := by simp at hf; omega
      have hop : ValidSymOp m op := hv op (List.mem_cons_self ..)
      have hrest : ValidSymOps m rest := fun o ho => hv o (List.mem_cons_of_mem op ho)
      have hdrop : (op.gates ++ opsGates rest).drop (op.gateCount m) = opsGates rest := by
        rw [← op.gates_length]; exact drop_append_eq _ _
      change parseSymOpsFuel m (f + 1) (op.gates ++ opsGates rest) = op :: rest
      cases op with
      | symAllX =>
        unfold ValidSymOp at hop
        have hm1 : 1 ≤ m := by omega
        obtain ⟨r, hr⟩ := finRange_first hm1
        have hfirst : ∃ r', (SymOp.symAllX (m := m)).gates = QGate.x ⟨0, hm1⟩ :: r' := by
          refine ⟨r.map QGate.x, ?_⟩
          simp [SymOp.gates, hr]
        rcases hfirst with ⟨r', hr'⟩
        have hstep : parseSymOpsFuel m (f + 1) ((SymOp.symAllX (m := m)).gates ++ opsGates rest) =
            .symAllX :: parseSymOpsFuel m f (((SymOp.symAllX (m := m)).gates ++ opsGates rest).drop m) := by
          conv => lhs; rw [hr']
          simp only [List.cons_append, parseSymOpsFuel, hop, ↓reduceIte]
          rw [← List.cons_append, ← hr']
        rw [hstep]; dsimp only [SymOp.gateCount] at hdrop; rw [hdrop, ih hrest f hf']
      | symAllZ =>
        unfold ValidSymOp at hop
        have hm1 : 1 ≤ m := by omega
        obtain ⟨r, hr⟩ := finRange_first hm1
        have hfirst : ∃ r', (SymOp.symAllZ (m := m)).gates = QGate.h ⟨0, hm1⟩ :: QGate.x ⟨0, hm1⟩ :: r' := by
          refine ⟨QGate.h ⟨0, hm1⟩ :: r.flatMap (fun i => [.h i, .x i, .h i]), ?_⟩
          simp [SymOp.gates, hr]
        rcases hfirst with ⟨r', hr'⟩
        have hstep : parseSymOpsFuel m (f + 1) ((SymOp.symAllZ (m := m)).gates ++ opsGates rest) =
            .symAllZ :: parseSymOpsFuel m f (((SymOp.symAllZ (m := m)).gates ++ opsGates rest).drop (3 * m)) := by
          conv => lhs; rw [hr']
          simp only [List.cons_append, parseSymOpsFuel, hop, ↓reduceIte]
          rw [← List.cons_append, ← List.cons_append, ← hr']
        rw [hstep]; dsimp only [SymOp.gateCount] at hdrop; rw [hdrop, ih hrest f hf']
      | symAllH =>
        unfold ValidSymOp at hop
        obtain ⟨r, hr⟩ := finRange_first2 hop
        have hfirst : ∃ r', (SymOp.symAllH (m := m)).gates = QGate.h ⟨0, by omega⟩ :: QGate.h ⟨1, hop⟩ :: r' := by
          refine ⟨r.map QGate.h, ?_⟩
          simp [SymOp.gates, hr]
        rcases hfirst with ⟨r', hr'⟩
        have hstep : parseSymOpsFuel m (f + 1) ((SymOp.symAllH (m := m)).gates ++ opsGates rest) =
            .symAllH :: parseSymOpsFuel m f (((SymOp.symAllH (m := m)).gates ++ opsGates rest).drop m) := by
          conv => lhs; rw [hr']
          simp only [List.cons_append, parseSymOpsFuel, hop, ↓reduceIte]
          rw [← List.cons_append, ← List.cons_append, ← hr']
        rw [hstep]; dsimp only [SymOp.gateCount] at hdrop; rw [hdrop, ih hrest f hf']
      | symAllCZ =>
        unfold ValidSymOp at hop
        obtain ⟨r, hr⟩ := finRange_first2 hop
        have hfirst : ∃ (h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, hop⟩) (r' : List (QGate m)),
            (SymOp.symAllCZ (m := m)).gates = QGate.h ⟨1, hop⟩ :: QGate.cnot ⟨0, by omega⟩ ⟨1, hop⟩ h01 :: r' := by
          have hp : ∃ p0, orderedPairs (List.finRange m) = (⟨0, by omega⟩, ⟨1, hop⟩) :: p0 := by
            rw [hr]; exact ⟨_, rfl⟩
          rcases hp with ⟨p0, hp0⟩
          cases h : (orderedPairs (List.finRange m)).attach with
          | nil =>
            have := congrArg List.length h
            rw [List.length_attach, hp0] at this; simp at this
          | cons a r'' =>
            have hm : (a :: r'').map Subtype.val = (⟨0, by omega⟩, ⟨1, hop⟩) :: p0 := by
              have h1 : (orderedPairs (List.finRange m)).attach.map Subtype.val = orderedPairs (List.finRange m) := by
                rw [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_id']
              rw [← h, h1, hp0]
            simp only [List.map_cons, List.cons.injEq] at hm
            have ha1 : a.1 = (⟨0, by omega⟩, ⟨1, hop⟩) := hm.1
            have hne := orderedPairs_mem_ne (List.nodup_finRange m) a.2
            have hne' : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, hop⟩ := by intro heq; cases heq
            refine ⟨hne', QGate.h ⟨1, hop⟩ :: r''.flatMap (fun ⟨p, hp⟩ =>
              [.h p.2, .cnot p.1 p.2 (orderedPairs_mem_ne (List.nodup_finRange m) hp), .h p.2]), ?_⟩
            unfold SymOp.gates
            rw [h, List.flatMap_cons]
            cases a with
            | mk ap hap =>
              dsimp at ha1
              subst ha1
              rfl
        rcases hfirst with ⟨h01, r', hr'⟩
        have hstep : parseSymOpsFuel m (f + 1) ((SymOp.symAllCZ (m := m)).gates ++ opsGates rest) =
            .symAllCZ :: parseSymOpsFuel m f (((SymOp.symAllCZ (m := m)).gates ++ opsGates rest).drop (3 * choose2 m)) := by
          conv => lhs; rw [hr']
          simp only [List.cons_append, parseSymOpsFuel, hop, ↓reduceIte]
          rw [← List.cons_append, ← List.cons_append, ← hr']
        rw [hstep]; dsimp only [SymOp.gateCount] at hdrop; rw [hdrop, ih hrest f hf']
      | symAllCCZ =>
        unfold ValidSymOp at hop
        obtain ⟨r, hr⟩ := finRange_first3 hop
        have hfirst : ∃ (h02 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, hop⟩) (h12 : (⟨1, by omega⟩ : Fin m) ≠ ⟨2, hop⟩)
            (r' : List (QGate m)),
            (SymOp.symAllCCZ (m := m)).gates = QGate.h ⟨2, hop⟩ :: QGate.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, hop⟩ h02 h12 :: r' := by
          have ht : ∃ t0, orderedTriples (List.finRange m) = (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, hop⟩) :: t0 := by
            rw [hr]; exact ⟨_, rfl⟩
          rcases ht with ⟨t0, ht0⟩
          cases h : (orderedTriples (List.finRange m)).attach with
          | nil =>
            have := congrArg List.length h
            rw [List.length_attach, ht0] at this; simp at this
          | cons a r'' =>
            have hm : (a :: r'').map Subtype.val = (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, hop⟩) :: t0 := by
              have h1 : (orderedTriples (List.finRange m)).attach.map Subtype.val = orderedTriples (List.finRange m) := by
                rw [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_id']
              rw [← h, h1, ht0]
            simp only [List.map_cons, List.cons.injEq] at hm
            have ha1 : a.1 = (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, hop⟩) := hm.1
            have hne := orderedTriples_mem_ne (List.nodup_finRange m) a.2
            have h02 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, hop⟩ := by intro heq; cases heq
            have h12 : (⟨1, by omega⟩ : Fin m) ≠ ⟨2, hop⟩ := by intro heq; cases heq
            refine ⟨h02, h12, QGate.h ⟨2, hop⟩ :: r''.flatMap (fun ⟨t, ht⟩ =>
              have hnet := orderedTriples_mem_ne (List.nodup_finRange m) ht
              [.h t.2.2, .toffoli t.1 t.2.1 t.2.2 hnet.1 hnet.2, .h t.2.2]), ?_⟩
            unfold SymOp.gates
            rw [h, List.flatMap_cons]
            cases a with
            | mk atp hatp =>
              dsimp at ha1
              subst ha1
              rfl
        rcases hfirst with ⟨h02, h12, r', hr'⟩
        have hstep : parseSymOpsFuel m (f + 1) ((SymOp.symAllCCZ (m := m)).gates ++ opsGates rest) =
            .symAllCCZ :: parseSymOpsFuel m f (((SymOp.symAllCCZ (m := m)).gates ++ opsGates rest).drop (3 * choose3 m)) := by
          conv => lhs; rw [hr']
          simp only [List.cons_append, parseSymOpsFuel, hop, ↓reduceIte]
          rw [← List.cons_append, ← List.cons_append, ← hr']
        rw [hstep]; dsimp only [SymOp.gateCount] at hdrop; rw [hdrop, ih hrest f hf']

theorem parseSymOps_opsGates {m : Nat} (ops : List (SymOp m)) (hv : ValidSymOps m ops) :
    parseSymOps (opsGates ops) = ops :=
  parseSymOpsFuel_opsGates ops hv (opsGates ops).length (opsGates_length_ge ops hv)

theorem parseSymOpsOpt_opsGates {m : Nat} (ops : List (SymOp m)) (hv : ValidSymOps m ops) :
    parseSymOpsOpt (opsGates ops) = some ops := by
  unfold parseSymOpsOpt
  rw [parseSymOps_opsGates ops hv]
  have heq : qgateListBEq (opsGates ops) (opsGates ops) = true :=
    (qgateListBEq_eq_true_iff _ _).mpr rfl
  simp [heq]

/-! ## 7. Exact Normalized Bi-Symmetric Simulator, Bit-Width Bound, & BQP Equivalence -/

/-- One normalized step of a `SymOp m` on a bi-symmetric table `D a b` (with `w` ones in `s`). -/
def stepBiTable (m w : Nat) (op : SymOp m) (D : Nat → Nat → Int) : Nat → Nat → Int :=
  match op with
  | .symAllX => fun a b => D (w - a) ((m - w) - b)
  | .symAllZ => fun a b => signInt (a + b) * D a b
  | .symAllH => biKrawTransform m w D
  | .symAllCZ => fun a b => signInt (choose2 (a + b)) * D a b
  | .symAllCCZ => fun a b => signInt (choose3 (a + b)) * D a b

/-- Run a sequence of `SymOp m` operations on an initial bi-symmetric table `D`. -/
def runSymOpsFrom (m w : Nat) : List (SymOp m) → (Nat → Nat → Int) → Nat → Nat → Int
  | [], D => D
  | op :: rest, D => runSymOpsFrom m w rest (stepBiTable m w op D)

/-- Exact bi-symmetric Dicke simulator starting from `initBiTable w`. -/
def runSymOps (m w : Nat) (ops : List (SymOp m)) : Nat → Nat → Int :=
  runSymOpsFrom m w ops (initBiTable w)

private theorem evalQGates_scale {m : Nat} (gs : List (QGate m)) (c : Int) (st : QState m) :
    (evalQGates gs { amp := fun bs => c * st.amp bs, hadamards := st.hadamards }).amp =
      fun bs => c * (evalQGates gs st).amp bs := by
  induction gs generalizing st with
  | nil => rfl
  | cons g r ih =>
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    have h1 : applyQGate g { amp := fun bs => c * st.amp bs, hadamards := st.hadamards } =
        { amp := fun bs => c * (applyQGate g st).amp bs, hadamards := (applyQGate g st).hadamards } := by
      cases g with
      | x t => rfl
      | cnot ctrl t _ =>
        simp only [applyQGate, QState.mk.injEq, and_true]
        funext bs; cases bs.get ctrl <;> rfl
      | toffoli c1 c2 t _ _ =>
        simp only [applyQGate, QState.mk.injEq, and_true]
        funext bs; cases bs.get c1 && bs.get c2 <;> rfl
      | h t =>
        simp only [applyQGate, QState.mk.injEq, and_true]
        funext bs; cases bs.get t <;> simp [Int.mul_add, Int.mul_sub]
    rw [h1]
    exact ih (applyQGate g st)

theorem stepBiTable_eq_evalVec {m : Nat} (s : Bits m) (op : SymOp m) (st : QState m)
    (D : Nat → Nat → Int) (hD : IsBiSymVec s st.amp D) :
    ∀ bs, (evalQGates op.gates st).amp bs =
      ((2 ^ op.scaleExp m : Nat) : Int) *
        stepBiTable m (hammingWeight s) op D (hwOn s bs) (hwOff s bs) := by
  intro bs
  cases op with
  | symAllX =>
    simp only [SymOp.scaleExp, Nat.pow_zero, stepBiTable]; change _ = (1 : Int) * _; rw [Int.one_mul]
    rw [evalQGates_symAllX, hD (flipAll bs), hwOn_flipAll, hwOff_flipAll]
  | symAllZ =>
    simp only [SymOp.scaleExp, stepBiTable]
    rw [evalQGates_symAllZ, hD bs, ← hwOn_add_hwOff s bs, Int.mul_assoc]
  | symAllH =>
    simp only [SymOp.scaleExp, Nat.pow_zero, stepBiTable]; change _ = (1 : Int) * _; rw [Int.one_mul]
    exact evalQGates_symAllH_biSym s st D hD bs
  | symAllCZ =>
    simp only [SymOp.scaleExp, stepBiTable]
    rw [evalQGates_symAllCZ, hD bs, ← hwOn_add_hwOff s bs, Int.mul_assoc]
  | symAllCCZ =>
    simp only [SymOp.scaleExp, stepBiTable]
    rw [evalQGates_symAllCCZ, hD bs, ← hwOn_add_hwOff s bs, Int.mul_assoc]

theorem runSymOpsFrom_eq_evalVec {m : Nat} (s : Bits m) (ops : List (SymOp m)) (st : QState m)
    (D : Nat → Nat → Int) (hD : IsBiSymVec s st.amp D) :
    ∀ bs, (evalQGates (opsGates ops) st).amp bs =
      ((2 ^ opsScaleExp m ops : Nat) : Int) *
        runSymOpsFrom m (hammingWeight s) ops D (hwOn s bs) (hwOff s bs) := by
  induction ops generalizing st D with
  | nil =>
    intro bs
    simp [opsGates, evalQGates, opsScaleExp, runSymOpsFrom, hD bs]
  | cons op rest ih =>
    intro bs
    simp only [opsGates, List.flatMap_cons, evalQGates_append, opsScaleExp, runSymOpsFrom]
    let st1 := evalQGates op.gates st
    let D1 := stepBiTable m (hammingWeight s) op D
    let st1' : QState m := { amp := fun b => D1 (hwOn s b) (hwOff s b), hadamards := st1.hadamards }
    have hst1 : st1 = QState.mk (fun b => ((2 ^ op.scaleExp m : Nat) : Int) * st1'.amp b) st1'.hadamards := by
      cases h : st1 with
      | mk amp hd =>
        simp only [st1', h, QState.mk.injEq, and_true]
        funext b
        have hstep := stepBiTable_eq_evalVec s op st D hD b
        have hamp : st1.amp b = amp b := by rw [h]
        rw [← hamp]; exact hstep
    change (evalQGates (opsGates rest) st1).amp bs = _
    rw [hst1, evalQGates_scale]
    dsimp only
    rw [ih st1' D1 (fun _ => rfl) bs]
    rw [Nat.pow_add]
    push_cast
    rw [Int.mul_assoc]

/-- **EXACT SIMULATION THEOREM (PROVED).**
    `runSymOps` matches `evalQGates (opsGates ops) (basisState s)` up to the exact canceled
    scalar `2 ^ opsScaleExp m ops`. -/
theorem runSymOps_eq_evalVec {m : Nat} (s : Bits m) (ops : List (SymOp m)) (bs : Bits m) :
    (evalQGates (opsGates ops) (basisState s)).amp bs =
      ((2 ^ opsScaleExp m ops : Nat) : Int) *
        runSymOps m (hammingWeight s) ops (hwOn s bs) (hwOff s bs) :=
  runSymOpsFrom_eq_evalVec s ops (basisState s) (initBiTable (hammingWeight s))
    (isBiSymVec_basisState s) bs

/-- Exact magnitude bound on `stepBiTable`. -/
theorem stepBiTable_natAbs_le {m w M : Nat} (hw : w ≤ m) (op : SymOp m) (D : Nat → Nat → Int)
    (hD : ∀ a b, (D a b).natAbs ≤ M) (a b : Nat) :
    (stepBiTable m w op D a b).natAbs ≤ (if op = .symAllH then 2 ^ m else 1) * M := by
  cases op with
  | symAllX => simpa [stepBiTable] using hD (w - a) (m - w - b)
  | symAllZ =>
    simp only [stepBiTable, reduceCtorEq, ↓reduceIte, Nat.one_mul, signInt]
    split <;> simpa using hD a b
  | symAllCZ =>
    simp only [stepBiTable, reduceCtorEq, ↓reduceIte, Nat.one_mul, signInt]
    split <;> simpa using hD a b
  | symAllCCZ =>
    simp only [stepBiTable, reduceCtorEq, ↓reduceIte, Nat.one_mul, signInt]
    split <;> simpa using hD a b
  | symAllH =>
    simp only [stepBiTable, biKrawTransform, ↓reduceIte]
    have h1 : ∀ a' b', (krawTransform w (fun x => D x b') a').natAbs ≤ 2 ^ w * M := fun a' b' =>
      krawTransform_natAbs_le w M (fun x => D x b') (fun x => hD x b') a'
    have h2 := krawTransform_natAbs_le (m - w) (2 ^ w * M)
      (fun b' => krawTransform w (fun x => D x b') a) (fun b' => h1 a b') b
    calc (krawTransform (m - w) (fun b' => krawTransform w (fun x => D x b') a) b).natAbs
        ≤ 2 ^ (m - w) * (2 ^ w * M) := h2
      _ = (2 ^ (m - w) * 2 ^ w) * M := (Nat.mul_assoc _ _ _).symm
      _ = 2 ^ ((m - w) + w) * M := by rw [← Nat.pow_add]
      _ = 2 ^ m * M := by rw [Nat.sub_add_cancel hw]

theorem runSymOpsFrom_natAbs_le {m w M : Nat} (hw : w ≤ m) (ops : List (SymOp m))
    (D : Nat → Nat → Int) (hD : ∀ a b, (D a b).natAbs ≤ M) (a b : Nat) :
    (runSymOpsFrom m w ops D a b).natAbs ≤ 2 ^ (m * opsHCount ops) * M := by
  induction ops generalizing M D with
  | nil => simpa [runSymOpsFrom, opsHCount] using hD a b
  | cons op rest ih =>
    simp only [runSymOpsFrom]
    have hstep := stepBiTable_natAbs_le hw op D hD
    have hrec := ih (M := (if op = .symAllH then 2 ^ m else 1) * M) (stepBiTable m w op D) hstep
    cases op with
    | symAllH =>
      simp only [opsHCount, ↓reduceIte, Nat.mul_add, Nat.mul_one, Nat.pow_add] at hrec ⊢
      calc (runSymOpsFrom m w rest (stepBiTable m w .symAllH D) a b).natAbs
          ≤ 2 ^ (m * opsHCount rest) * (2 ^ m * M) := hrec
        _ = (2 ^ m * 2 ^ (m * opsHCount rest)) * M := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (m * opsHCount rest)) (2 ^ m)]
    | symAllX => simpa [opsHCount] using hrec
    | symAllZ => simpa [opsHCount] using hrec
    | symAllCZ => simpa [opsHCount] using hrec
    | symAllCCZ => simpa [opsHCount] using hrec

/-- **POLYNOMIAL BIT-WIDTH BOUND (PROVED).**
    Every entry of `runSymOps m w ops` satisfies `|D a b| ≤ 2 ^ (m * opsHCount ops) ≤ 2 ^ L`. -/
theorem runSymOps_natAbs_le {m w : Nat} (hw : w ≤ m) (ops : List (SymOp m)) (a b : Nat) :
    (runSymOps m w ops a b).natAbs ≤ 2 ^ (m * opsHCount ops) := by
  have hinit : ∀ x y, (initBiTable w x y).natAbs ≤ 1 := by
    intro x y; unfold initBiTable; split <;> decide
  have h := runSymOpsFrom_natAbs_le hw ops (initBiTable w) hinit a b
  simpa [runSymOps] using h

/-- Upper bound on `symAcceptWeight`: at most `2 ^ (m + 2 * m * opsHCount ops)`. -/
theorem symAcceptWeight_le {m w : Nat} (hw : w ≤ m) (bOut : Bool) (ops : List (SymOp m)) :
    symAcceptWeight m w bOut (runSymOps m w ops) ≤ 2 ^ m * (2 ^ (m * opsHCount ops)) ^ 2 := by
  let M := 2 ^ (m * opsHCount ops)
  have hD : ∀ a b, (runSymOps m w ops a b).natAbs ^ 2 ≤ M ^ 2 := fun a b =>
    Nat.pow_le_pow_left (runSymOps_natAbs_le hw ops a b) 2
  unfold symAcceptWeight
  cases bOut with
  | true =>
    simp only [↓reduceIte]
    have h1 : sumNat w (fun a => if a = 0 then 0 else
        sumNat (m - w) (fun b => binom (w - 1) (a - 1) * binom (m - w) b * (runSymOps m w ops a b).natAbs ^ 2)) ≤
        sumNat w (fun a => binom w a * (sumNat (m - w) (fun b => binom (m - w) b) * M ^ 2)) := by
      apply sumNat_le; intro a ha
      cases a with
      | zero => simp
      | succ a' =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hbn : binom (w - 1) a' ≤ binom w (a' + 1) := by
          cases w with
          | zero => omega
          | succ w' => simp [binom]
        have hinner : sumNat (m - w) (fun b => binom (w - 1) a' * binom (m - w) b * (runSymOps m w ops (a' + 1) b).natAbs ^ 2) ≤
            binom (w - 1) a' * (sumNat (m - w) (fun b => binom (m - w) b) * M ^ 2) := by
          have hR : sumNat (m - w) (fun b => binom (w - 1) a' * binom (m - w) b * M ^ 2) =
              binom (w - 1) a' * (sumNat (m - w) (fun b => binom (m - w) b) * M ^ 2) := by
            rw [← Nat.mul_assoc, Nat.mul_comm _ (M ^ 2), ← sumNat_mul_left, ← sumNat_mul_left]
            apply sumNat_congr; intro b _; ac_rfl
          rw [← hR]
          apply sumNat_le; intro b _
          exact Nat.mul_le_mul_left _ (hD (a' + 1) b)
        exact Nat.le_trans hinner (Nat.mul_le_mul_right _ hbn)
    have h2 : sumNat w (fun a => binom w a * (sumNat (m - w) (fun b => binom (m - w) b) * M ^ 2)) =
        2 ^ m * M ^ 2 := by
      rw [sumNat_binom (m - w)]
      have : sumNat w (fun a => binom w a * (2 ^ (m - w) * M ^ 2)) =
          (2 ^ (m - w) * M ^ 2) * sumNat w (fun a => binom w a) := by
        rw [← sumNat_mul_left]; apply sumNat_congr; intro a _; exact Nat.mul_comm _ _
      rw [this, sumNat_binom w]
      calc 2 ^ (m - w) * M ^ 2 * 2 ^ w = (2 ^ w * 2 ^ (m - w)) * M ^ 2 := by ac_rfl
        _ = 2 ^ (w + (m - w)) * M ^ 2 := by rw [← Nat.pow_add]
        _ = 2 ^ m * M ^ 2 := by rw [Nat.add_sub_cancel' hw]
    exact h2 ▸ h1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : sumNat w (fun a => sumNat (m - w) (fun b => if b = 0 then 0 else
        binom w a * binom (m - w - 1) (b - 1) * (runSymOps m w ops a b).natAbs ^ 2)) ≤
        sumNat w (fun a => binom w a * (sumNat (m - w) (fun b => binom (m - w) b) * M ^ 2)) := by
      apply sumNat_le; intro a ha
      have hR : binom w a * (sumNat (m - w) (fun b => binom (m - w) b) * M ^ 2) =
          sumNat (m - w) (fun b => binom w a * binom (m - w) b * M ^ 2) := by
        rw [← Nat.mul_assoc, Nat.mul_comm _ (M ^ 2), ← sumNat_mul_left, ← sumNat_mul_left]
        apply sumNat_congr; intro b _; ac_rfl
      rw [hR]
      apply sumNat_le; intro b hb
      cases b with
      | zero => simp
      | succ b' =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hbn : binom (m - w - 1) b' ≤ binom (m - w) (b' + 1) := by
          cases hmw : m - w with
          | zero => omega
          | succ r => simp [binom]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hbn) (hD a (b' + 1))
    have h2 : sumNat w (fun a => binom w a * (sumNat (m - w) (fun b => binom (m - w) b) * M ^ 2)) =
        2 ^ m * M ^ 2 := by
      rw [sumNat_binom (m - w)]
      have : sumNat w (fun a => binom w a * (2 ^ (m - w) * M ^ 2)) =
          (2 ^ (m - w) * M ^ 2) * sumNat w (fun a => binom w a) := by
        rw [← sumNat_mul_left]; apply sumNat_congr; intro a _; exact Nat.mul_comm _ _
      rw [this, sumNat_binom w]
      calc 2 ^ (m - w) * M ^ 2 * 2 ^ w = (2 ^ w * 2 ^ (m - w)) * M ^ 2 := by ac_rfl
        _ = 2 ^ (w + (m - w)) * M ^ 2 := by rw [← Nat.pow_add]
        _ = 2 ^ m * M ^ 2 := by rw [Nat.add_sub_cancel' hw]
    exact h2 ▸ h1

/-- Predicate asserting that `c : QuantumCircuit n` is a valid canonical permutation-invariant
    (Dicke-subspace) circuit. -/
def IsSymSubspaceCircuit {n : Nat} (c : QuantumCircuit n) : Prop :=
  ∃ ops : List (SymOp (n + c.ancillas)),
    c.gates = opsGates ops ∧ ValidSymOps (n + c.ancillas) ops

/-- Exact classical BQP decision predicate from `symAcceptWeight`:
    accepts iff `3 * symAcceptWeight ≥ 2 * 2^(m * opsHCount ops)` (probability `≥ 2/3`). -/
def symSubspaceSimAccept {n : Nat} (c : QuantumCircuit n)
    (ops : List (SymOp (n + c.ancillas))) (x : Bits n) : Bool :=
  let m := n + c.ancillas
  let s := x.padZeros c.ancillas
  let w := hammingWeight s
  decide (3 * symAcceptWeight m w (s.get c.output) (runSymOps m w ops) ≥
    2 * 2 ^ (m * opsHCount ops))

theorem acceptWeight_runQuantum_sym {n : Nat} (c : QuantumCircuit n)
    (ops : List (SymOp (n + c.ancillas))) (hgates : c.gates = opsGates ops) (x : Bits n) :
    acceptWeight (runQuantum c x) c.output =
      4 ^ opsScaleExp (n + c.ancillas) ops *
        symAcceptWeight (n + c.ancillas) (hammingWeight (x.padZeros c.ancillas))
          ((x.padZeros c.ancillas).get c.output)
          (runSymOps (n + c.ancillas) (hammingWeight (x.padZeros c.ancillas)) ops) := by
  let m := n + c.ancillas
  let s := x.padZeros c.ancillas
  let D := runSymOps m (hammingWeight s) ops
  let sc := 2 ^ opsScaleExp m ops
  have hrc : runQuantum c x = evalQGates (opsGates ops) (basisState s) := by
    unfold runQuantum; rw [hgates]
  rw [hrc]
  have hbi : IsBiSymVec s (evalQGates (opsGates ops) (basisState s)).amp (fun a b => (sc : Int) * D a b) :=
    runSymOps_eq_evalVec s ops
  rw [acceptWeight_of_isBiSymVec s _ (fun a b => (sc : Int) * D a b) hbi c.output]
  have hsc2 : sc ^ 2 = 4 ^ opsScaleExp m ops := by
    show (2 ^ opsScaleExp m ops) ^ 2 = 4 ^ opsScaleExp m ops
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  have hnatAbs : ∀ a b, ((sc : Int) * D a b).natAbs ^ 2 = 4 ^ opsScaleExp m ops * (D a b).natAbs ^ 2 := by
    intro a b
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_pow, hsc2]
  unfold symAcceptWeight
  cases s.get c.output with
  | true =>
    simp only [↓reduceIte]
    rw [← sumNat_mul_left]
    apply sumNat_congr; intro a _
    split
    · simp
    · rw [← sumNat_mul_left]
      apply sumNat_congr; intro b _
      rw [hnatAbs a b]; ac_rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← sumNat_mul_left]
    apply sumNat_congr; intro a _
    rw [← sumNat_mul_left]
    apply sumNat_congr; intro b _
    split
    · simp
    · rw [hnatAbs a b]; ac_rfl

/-- **EXACT BQP DECISION EQUIVALENCE (PROVED).** -/
theorem symSubspaceSimAccept_iff_accepts {n : Nat} (c : QuantumCircuit n)
    (ops : List (SymOp (n + c.ancillas))) (hgates : c.gates = opsGates ops) (x : Bits n) :
    symSubspaceSimAccept c ops x = true ↔ accepts (runQuantum c x) c.output := by
  unfold symSubspaceSimAccept accepts
  rw [acceptWeight_runQuantum_sym c ops hgates x, hadamards_runQuantum c x, hgates, hCount_opsGates]
  have hpow : 2 ^ (2 * opsScaleExp (n + c.ancillas) ops + (n + c.ancillas) * opsHCount ops) =
      4 ^ opsScaleExp (n + c.ancillas) ops * 2 ^ ((n + c.ancillas) * opsHCount ops) := by
    rw [Nat.pow_add, Nat.pow_mul]
  rw [hpow]
  have hpos : 0 < 4 ^ opsScaleExp (n + c.ancillas) ops := Nat.pow_pos (by decide)
  simp only [decide_eq_true_eq]
  let sc := 4 ^ opsScaleExp (n + c.ancillas) ops
  let A := symAcceptWeight (n + c.ancillas) (hammingWeight (x.padZeros c.ancillas))
      ((x.padZeros c.ancillas).get c.output)
      (runSymOps (n + c.ancillas) (hammingWeight (x.padZeros c.ancillas)) ops)
  let H := 2 ^ ((n + c.ancillas) * opsHCount ops)
  have hL : 2 * (sc * H) = sc * (2 * H) := by ac_rfl
  have hR : 3 * (sc * A) = sc * (3 * A) := by ac_rfl
  change 3 * A ≥ 2 * H ↔ 3 * (sc * A) ≥ 2 * (sc * H)
  rw [hL, hR]
  constructor
  · intro h; exact Nat.mul_le_mul_left sc h
  · intro h; exact Nat.le_of_mul_le_mul_left h hpos

theorem symSubspaceSimAccept_of_accepts {n : Nat} (c : QuantumCircuit n)
    (ops : List (SymOp (n + c.ancillas))) (hgates : c.gates = opsGates ops) (x : Bits n)
    (h : accepts (runQuantum c x) c.output) :
    symSubspaceSimAccept c ops x = true :=
  (symSubspaceSimAccept_iff_accepts c ops hgates x).mpr h

theorem symSubspaceSimAccept_false_of_rejects {n : Nat} (c : QuantumCircuit n)
    (ops : List (SymOp (n + c.ancillas))) (hgates : c.gates = opsGates ops) (x : Bits n)
    (h : rejects (runQuantum c x) c.output) :
    symSubspaceSimAccept c ops x = false := by
  cases ha : symSubspaceSimAccept c ops x with
  | false => rfl
  | true =>
    have hacc : accepts (runQuantum c x) c.output :=
      (symSubspaceSimAccept_iff_accepts c ops hgates x).mp ha
    unfold accepts at hacc
    unfold rejects at h
    have hpos : 0 < 2 ^ (runQuantum c x).hadamards := Nat.pow_pos (by decide)
    omega

end SymSubspaceCore
end PvsBQP
