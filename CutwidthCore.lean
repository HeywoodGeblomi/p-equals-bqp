import StabRankCore

/-!
# Bounded-Cutwidth Exact Reduced-Density-Matrix Contraction (`CutwidthCore`)

This module develops the exact Markov–Shi bounded-cutwidth tensor-network contraction
theory for `PvsBQP.QuantumCircuit`.

## Main definitions and results
1. **Canonical active & working frontiers (`activeFrontier`, `workFrontier`, `cutwidth`):**
   At each gate index `t`, `activeFrontier c t` is the sorted deduplicated list of wires
   touched in `c.gates.take t` that are still needed in `c.gates.drop t` or equal to `c.output`,
   and `workFrontier c t = activeFrontier c t ∪ gateWires c.gates[t]`.
   `cutwidth c` is `max_{t < L} (workFrontier c t).length`.
2. **Exact integer-scaled reduced density matrix (`redDMOfState`, `dmIntro`, `dmGate`, `dmTrace`, `dmRunAt`):**
   At every step `t ≤ c.gates.length`, `dmRunAt c x t a b` equals the exact integer reduced
   density matrix `redDMOfState (evalQGates (c.gates.take t) (basisState (x.padZeros c.ancillas))) (activeFrontier c t) a b`
   (`dmRunAt_eq_redDMOfState`).
3. **Exact final readout & BQP decision equivalence:**
   `cutwidthAcceptWeight_eq`, `cutwidthSimAccept_iff_accepts`, `cutwidthSimAccept_false_of_rejects`.
4. **Exact integer magnitude bound:**
   Every entry of `dmRunAt c x t`, `dmIntro`, and `dmGate` has `natAbs ≤ 2 ^ hCount c.gates`
   (`dmRunAt_natAbs_le`, `dmIntro_natAbs_le`, `dmGate_natAbs_le`), ensuring polynomial bit-width
   exact two's-complement arithmetic in `CutwidthUniform`.
-/

namespace PvsBQP
namespace CutwidthCore

/-! ## 1. Bitwise & List-Index Helpers -/

/-- Set or clear bit `j` of natural number `a` to `v : Bool`. -/
def setBitVal (a j : Nat) (v : Bool) : Nat :=
  if v then a ||| (1 <<< j) else a &&& (a ^^^ (1 <<< j))

/-- Flip bit `j` of natural number `a`. -/
def flipBit (a j : Nat) : Nat :=
  a ^^^ (1 <<< j)

private theorem testBit_one_shiftLeft (j k : Nat) :
    (1 <<< j).testBit k = decide (k = j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k = j
  · subst h; simp
  · by_cases hlt : j ≤ k
    · have hpos : 0 < k - j := by omega
      have htb : (1 : Nat).testBit (k - j) = false := by
        cases hm : k - j with
        | zero => omega
        | succ r =>
          have h0 : 1 >>> (r + 1) = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
          simp [Nat.testBit, h0]
      simp [h, hlt, htb]
    · simp [h, hlt]

private theorem get_flip_ne {m : Nat} (bs : Bits m) {i j : Fin m} (h : i ≠ j) :
    (bs.flip j).get i = bs.get i :=
  Bits.get_set_ne bs (Ne.symm h) _

theorem testBit_flipBit (a j k : Nat) :
    (flipBit a j).testBit k = if k = j then !(a.testBit k) else a.testBit k := by
  unfold flipBit
  rw [Nat.testBit_xor, testBit_one_shiftLeft]
  by_cases h : k = j
  · subst h; simp
  · simp [h]

theorem flipBit_lt {a j k : Nat} (ha : a < 2 ^ k) (hj : j < k) :
    flipBit a j < 2 ^ k := by
  unfold flipBit
  exact Nat.xor_lt_two_pow ha (Nat.shiftLeft_eq 1 j ▸ by
    rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hj)

theorem testBit_setBitVal (a j k : Nat) (v : Bool) :
    (setBitVal a j v).testBit k = if k = j then v else a.testBit k := by
  unfold setBitVal
  cases v
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_and, Nat.testBit_xor,
      testBit_one_shiftLeft]
    by_cases h : k = j
    · subst h; cases a.testBit k <;> simp
    · cases a.testBit k <;> simp [h]
  · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft]
    by_cases h : k = j
    · subst h; simp
    · simp [h]

theorem setBitVal_lt {a j k : Nat} (ha : a < 2 ^ k) (hj : j < k) (v : Bool) :
    setBitVal a j v < 2 ^ k := by
  unfold setBitVal
  cases v
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.lt_of_le_of_lt Nat.and_le_left ha
  · simp only [↓reduceIte]
    exact Nat.or_lt_two_pow ha (Nat.shiftLeft_eq 1 j ▸ by
      rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hj)

/-- 0-based index of `w` in `S`, or `S.length` if absent. -/
def idxOf {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | x :: xs, w => if x = w then 0 else idxOf xs w + 1

theorem idxOf_lt_length {α : Type} [DecidableEq α] {S : List α} {w : α} (h : w ∈ S) :
    idxOf S w < S.length := by
  induction S with
  | nil => simp at h
  | cons x xs ih =>
    simp only [idxOf, List.length_cons]
    by_cases hx : x = w
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have hmem : w ∈ xs := by
        simp only [List.mem_cons] at h
        rcases h with rfl | h'
        · exact absurd rfl hx
        · exact h'
      have := ih hmem
      omega

theorem getElem_idxOf {α : Type} [DecidableEq α] {S : List α} {w : α} (h : w ∈ S) :
    S[idxOf S w]'(idxOf_lt_length h) = w := by
  induction S with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x = w
    · subst hx; simp [idxOf]
    · have hmem : w ∈ xs := by
        simp only [List.mem_cons] at h
        rcases h with rfl | h'
        · exact absurd rfl hx
        · exact h'
      have hidx : idxOf (x :: xs) w = idxOf xs w + 1 := by simp [idxOf, hx]
      simp only [hidx, List.getElem_cons_succ]
      exact ih hmem

theorem idxOf_getElem {α : Type} [DecidableEq α] {S : List α} (hnd : S.Nodup)
    {j : Nat} (hj : j < S.length) :
    idxOf S S[j] = j := by
  induction S generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases j with
    | zero => simp [idxOf]
    | succ k =>
      simp only [List.getElem_cons_succ, idxOf]
      have hne : x ≠ xs[k]'(Nat.lt_of_succ_lt_succ hj) :=
        fun heq => hnd.1 (heq ▸ List.getElem_mem _)
      simp only [hne, ↓reduceIte]
      rw [ih hnd.2 (Nat.lt_of_succ_lt_succ hj)]

/-! ## 2. Wire Touching, Active/Working Frontiers, and `cutwidth` -/

/-- Whether gate `g` touches wire `w`. -/
def gateTouches {m : Nat} (w : Fin m) : QGate m → Bool
  | .x t => decide (w = t)
  | .cnot c t _ => decide (w = c) || decide (w = t)
  | .toffoli c1 c2 t _ _ => decide (w = c1) || decide (w = c2) || decide (w = t)
  | .h t => decide (w = t)

/-- Whether any gate in `gs` touches wire `w`. -/
def gatesTouch {m : Nat} (w : Fin m) (gs : List (QGate m)) : Bool :=
  gs.any (gateTouches w)

theorem gatesTouch_nil {m : Nat} (w : Fin m) : gatesTouch w [] = false := rfl

theorem gatesTouch_cons {m : Nat} (w : Fin m) (g : QGate m) (gs : List (QGate m)) :
    gatesTouch w (g :: gs) = (gateTouches w g || gatesTouch w gs) := rfl

theorem gatesTouch_append {m : Nat} (w : Fin m) (l1 l2 : List (QGate m)) :
    gatesTouch w (l1 ++ l2) = (gatesTouch w l1 || gatesTouch w l2) := by
  simp [gatesTouch, List.any_append]

/-- Active frontier predicate at cut `t`: touched before `t`, and still needed at/after `t`
    (or equal to `c.output`). -/
def activePred {n : Nat} (c : QuantumCircuit n) (t : Nat) (w : Fin (n + c.ancillas)) : Bool :=
  gatesTouch w (c.gates.take t) && (gatesTouch w (c.gates.drop t) || decide (w = c.output))

/-- Working frontier predicate at gate step `t`: active at cut `t` or touched by `c.gates[t]`. -/
def workPred {n : Nat} (c : QuantumCircuit n) (t : Nat) (w : Fin (n + c.ancillas)) : Bool :=
  activePred c t w || match c.gates[t]? with | some g => gateTouches w g | none => false

/-- Canonical sorted deduplicated active frontier at cut `t`. -/
def activeFrontier {n : Nat} (c : QuantumCircuit n) (t : Nat) : List (Fin (n + c.ancillas)) :=
  (List.finRange (n + c.ancillas)).filter (activePred c t)

/-- Canonical sorted deduplicated working frontier at gate step `t`. -/
def workFrontier {n : Nat} (c : QuantumCircuit n) (t : Nat) : List (Fin (n + c.ancillas)) :=
  (List.finRange (n + c.ancillas)).filter (workPred c t)

/-- Cutwidth of circuit `c`: maximum working frontier size over all gate steps `t < c.gates.length`. -/
def cutwidth {n : Nat} (c : QuantumCircuit n) : Nat :=
  (List.range c.gates.length).foldl (fun acc t => max acc (workFrontier c t).length) 0

theorem activeFrontier_nodup {n : Nat} (c : QuantumCircuit n) (t : Nat) :
    (activeFrontier c t).Nodup :=
  (List.nodup_finRange _).filter _

theorem workFrontier_nodup {n : Nat} (c : QuantumCircuit n) (t : Nat) :
    (workFrontier c t).Nodup :=
  (List.nodup_finRange _).filter _

theorem mem_activeFrontier {n : Nat} (c : QuantumCircuit n) (t : Nat)
    (w : Fin (n + c.ancillas)) :
    w ∈ activeFrontier c t ↔ activePred c t w = true := by
  simp [activeFrontier, List.mem_filter, List.mem_finRange]

theorem mem_workFrontier {n : Nat} (c : QuantumCircuit n) (t : Nat)
    (w : Fin (n + c.ancillas)) :
    w ∈ workFrontier c t ↔ workPred c t w = true := by
  simp [workFrontier, List.mem_filter, List.mem_finRange]

theorem activeFrontier_zero {n : Nat} (c : QuantumCircuit n) :
    activeFrontier c 0 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  rw [mem_activeFrontier] at hw
  simp [activePred, gatesTouch] at hw

theorem activeFrontier_sub_workFrontier {n : Nat} (c : QuantumCircuit n) (t : Nat)
    (w : Fin (n + c.ancillas)) (h : w ∈ activeFrontier c t) :
    w ∈ workFrontier c t := by
  rw [mem_activeFrontier] at h
  rw [mem_workFrontier, workPred, h]
  rfl

theorem gateTouches_mem_workFrontier {n : Nat} (c : QuantumCircuit n) {t : Nat}
    (ht : t < c.gates.length) (w : Fin (n + c.ancillas))
    (hg : gateTouches w c.gates[t] = true) :
    w ∈ workFrontier c t := by
  rw [mem_workFrontier, workPred]
  rw [List.getElem?_eq_getElem ht]
  simp [hg]

private theorem take_succ_eq {α : Type} (l : List α) {t : Nat} (ht : t < l.length) :
    l.take (t + 1) = l.take t ++ [l[t]] := by
  induction l generalizing t with
  | nil => simp at ht
  | cons x xs ih =>
    cases t with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      congr 1
      exact ih (Nat.lt_of_succ_lt_succ ht)

private theorem drop_eq_cons_drop_succ {α : Type} (l : List α) {t : Nat} (ht : t < l.length) :
    l.drop t = l[t] :: l.drop (t + 1) := by
  induction l generalizing t with
  | nil => simp at ht
  | cons x xs ih =>
    cases t with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ ht)

theorem activeFrontier_succ_sub_workFrontier {n : Nat} (c : QuantumCircuit n) {t : Nat}
    (ht : t < c.gates.length) (w : Fin (n + c.ancillas))
    (h : w ∈ activeFrontier c (t + 1)) :
    w ∈ workFrontier c t := by
  rw [mem_activeFrontier, activePred] at h
  rw [mem_workFrontier, workPred, activePred, List.getElem?_eq_getElem ht]
  rw [take_succ_eq c.gates ht, gatesTouch_append] at h
  rw [drop_eq_cons_drop_succ c.gates ht, gatesTouch_cons]
  simp only [gatesTouch, List.any_cons, List.any_nil, Bool.or_false,
    Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  rcases h with ⟨h1 | h2, h3⟩
  · left; refine ⟨h1, ?_⟩
    rcases h3 with h3a | h3b
    · exact Or.inl (Or.inr h3a)
    · exact Or.inr h3b
  · right; exact h2

theorem workFrontier_not_active_untouched {n : Nat} (c : QuantumCircuit n) {t : Nat}
    (ht : t < c.gates.length) (w : Fin (n + c.ancillas))
    (hw : w ∈ workFrontier c t) (hna : w ∉ activeFrontier c t) :
    gatesTouch w (c.gates.take t) = false := by
  rw [mem_workFrontier, workPred, List.getElem?_eq_getElem ht] at hw
  rw [mem_activeFrontier] at hna
  cases hact : activePred c t w
  · simp only [hact, Bool.false_or] at hw
    cases htb : gatesTouch w (c.gates.take t)
    · rfl
    · exfalso
      apply hna
      rw [activePred, htb, drop_eq_cons_drop_succ c.gates ht, gatesTouch_cons, hw]
      rfl
  · exact absurd hact hna

private theorem foldl_max_ge_init (l : List Nat) (f : Nat → Nat) (init : Nat) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init (f x)) (ih _)

private theorem foldl_max_ge_mem (l : List Nat) (f : Nat → Nat) (init : Nat) {t : Nat}
    (ht : t ∈ l) :
    f t ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => simp at ht
  | cons x xs ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at ht
    rcases ht with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init (f t)) (foldl_max_ge_init xs f _)
    · exact ih _ hmem

theorem workFrontier_le_cutwidth {n : Nat} (c : QuantumCircuit n) {t : Nat}
    (ht : t < c.gates.length) :
    (workFrontier c t).length ≤ cutwidth c := by
  unfold cutwidth
  exact foldl_max_ge_mem (List.range c.gates.length) (fun k => (workFrontier c k).length) 0
    (List.mem_range.mpr ht)

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx : x ∈ l2 := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ y ∈ xs, y ∈ l2.erase x := by
      intro y hy
      have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
      exact List.mem_erase_of_ne hne |>.mpr (hsub y (List.mem_cons_of_mem x hy))
    have h1 := ih hnd.2 hsub'
    have h2 : (l2.erase x).length + 1 = l2.length := by
      rw [List.length_erase_of_mem hx]
      have hpos : 0 < l2.length := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

theorem activeFrontier_le_cutwidth {n : Nat} (c : QuantumCircuit n) {t : Nat}
    (ht : t ≤ c.gates.length) :
    (activeFrontier c t).length ≤ cutwidth c := by
  cases t with
  | zero =>
    rw [activeFrontier_zero]; simp
  | succ k =>
    have hk : k < c.gates.length := Nat.lt_of_succ_le ht
    exact Nat.le_trans
      (length_le_of_nodup_subset (activeFrontier_nodup c (k + 1))
        (fun w hw => activeFrontier_succ_sub_workFrontier c hk w hw))
      (workFrontier_le_cutwidth c hk)

theorem cutwidth_le_of_forall {n : Nat} (c : QuantumCircuit n) (K : Nat)
    (h : ∀ t, t < c.gates.length → (workFrontier c t).length ≤ K) :
    cutwidth c ≤ K := by
  unfold cutwidth
  suffices ∀ (l : List Nat) (acc : Nat), acc ≤ K → (∀ t ∈ l, (workFrontier c t).length ≤ K) →
      l.foldl (fun a t => max a (workFrontier c t).length) acc ≤ K by
    exact this (List.range c.gates.length) 0 (Nat.zero_le _) (fun t ht => h t (List.mem_range.mp ht))
  intro l
  induction l with
  | nil => intro acc hacc _; exact hacc
  | cons x xs ih =>
    intro acc hacc hall
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨hacc, hall x (List.mem_cons_self ..)⟩
    · intro t ht; exact hall t (List.mem_cons_of_mem x ht)

theorem activeFrontier_end_touched {n : Nat} (c : QuantumCircuit n)
    (ht : gatesTouch c.output c.gates = true) :
    activeFrontier c c.gates.length = [c.output] := by
  have hmem : ∀ w : Fin (n + c.ancillas), w ∈ activeFrontier c c.gates.length ↔ w = c.output := by
    intro w
    rw [mem_activeFrontier, activePred, List.take_length, List.drop_length, gatesTouch_nil]
    simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨_, heq⟩; exact heq
    · intro heq; subst heq; exact ⟨ht, rfl⟩
  have hnd := activeFrontier_nodup c c.gates.length
  cases hl : activeFrontier c c.gates.length with
  | nil =>
    have := (hmem c.output).mpr rfl
    rw [hl] at this; simp at this
  | cons x xs =>
    have hx : x = c.output := (hmem x).mp (hl ▸ List.mem_cons_self ..)
    subst hx
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy : y = c.output := (hmem y).mp (hl ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
      subst hy
      rw [hl, List.nodup_cons] at hnd
      exact absurd (List.mem_cons_self ..) hnd.1

theorem activeFrontier_end_untouched {n : Nat} (c : QuantumCircuit n)
    (ht : gatesTouch c.output c.gates = false) :
    activeFrontier c c.gates.length = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  rw [mem_activeFrontier, activePred, List.take_length, List.drop_length, gatesTouch_nil] at hw
  simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨h1, rfl⟩
  rw [ht] at h1; exact Bool.false_ne_true h1

/-! ## 3. `sumOverInt` & Untouched-Wire Quantum State Invariant -/

/-- Sum of an `Int`-valued function over all `m`-bit computational basis states. -/
def sumOverInt : (m : Nat) → (Bits m → Int) → Int
  | 0, f => f .nil
  | m + 1, f => sumOverInt m (fun bs => f (.cons false bs)) + sumOverInt m (fun bs => f (.cons true bs))

theorem sumOverInt_congr {m : Nat} {f g : Bits m → Int} (h : ∀ bs, f bs = g bs) :
    sumOverInt m f = sumOverInt m g := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
    simp only [sumOverInt]
    rw [ih (fun bs => h (.cons false bs)), ih (fun bs => h (.cons true bs))]

theorem sumOverInt_zero (m : Nat) : sumOverInt m (fun _ => 0) = 0 := by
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

theorem sumOverInt_mul_left {m : Nat} (c : Int) (f : Bits m → Int) :
    sumOverInt m (fun bs => c * f bs) = c * sumOverInt m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverInt, ih]
    rw [Int.mul_add]

theorem sumOverInt_ofNat {m : Nat} (f : Bits m → Nat) :
    sumOverInt m (fun bs => (f bs : Int)) = (sumOver m f : Int) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverInt, sumOver, ih, Int.natCast_add]

theorem sumOverInt_natAbs_le {m : Nat} (f : Bits m → Int) :
    (sumOverInt m f).natAbs ≤ sumOver m (fun bs => (f bs).natAbs) := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    simp only [sumOverInt, sumOver]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (ih _) (ih _))

theorem sumOverInt_flip {m : Nat} (t : Fin m) (f : Bits m → Int) :
    sumOverInt m (fun bs => f (bs.flip t)) = sumOverInt m f := by
  induction m with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    cases t with
    | mk idx h =>
      cases idx with
      | zero =>
        simp only [sumOverInt, Bits.flip, Bits.get, Bits.set, Bool.not_false, Bool.not_true]
        omega
      | succ k =>
        simp only [sumOverInt]
        have h1 : ∀ b (bs : Bits m),
            (Bits.cons b bs).flip ⟨k + 1, h⟩ = Bits.cons b (bs.flip ⟨k, Nat.lt_of_succ_lt_succ h⟩) := by
          intro b bs; rfl
        simp only [h1]
        rw [ih ⟨k, Nat.lt_of_succ_lt_succ h⟩ (fun bs => f (.cons false bs)),
            ih ⟨k, Nat.lt_of_succ_lt_succ h⟩ (fun bs => f (.cons true bs))]

theorem sumOverInt_set_bit {m : Nat} (t : Fin m) (v v' : Bool) (f : Bits m → Int) :
    sumOverInt m (fun bs => if bs.get t = v then f (bs.set t v') else 0) =
    sumOverInt m (fun bs => if bs.get t = v' then f bs else 0) := by
  by_cases hv : v = v'
  · subst hv
    apply sumOverInt_congr; intro bs
    by_cases hb : bs.get t = v
    · simp only [hb, ↓reduceIte]; rw [← hb, Bits.set_get]
    · simp [hb]
  · rw [← sumOverInt_flip t (fun bs => if bs.get t = v' then f bs else 0)]
    apply sumOverInt_congr; intro bs
    rw [Bits.get_flip]
    cases v <;> cases v' <;> cases hb : bs.get t <;> simp_all [Bits.flip]

theorem sumOverInt_cnot {m : Nat} (c t : Fin m) (hct : c ≠ t) (f : Bits m → Int) :
    sumOverInt m (fun bs => f (if bs.get c then bs.flip t else bs)) = sumOverInt m f := by
  have split : ∀ g : Bits m → Int,
      sumOverInt m g =
        sumOverInt m (fun bs => if bs.get c then g bs else 0) +
        sumOverInt m (fun bs => if bs.get c then 0 else g bs) := by
    intro g
    rw [← sumOverInt_add]
    apply sumOverInt_congr; intro bs; cases bs.get c <;> simp
  rw [split (fun bs => f (if bs.get c then bs.flip t else bs)), split f]
  congr 1
  · rw [← sumOverInt_flip t (fun bs => if bs.get c then f bs else 0)]
    apply sumOverInt_congr; intro bs
    rw [get_flip_ne bs hct]
    cases bs.get c <;> simp
  · apply sumOverInt_congr; intro bs; cases bs.get c <;> simp

theorem sumOverInt_toffoli {m : Nat} (c1 c2 t : Fin m) (h1 : c1 ≠ t) (h2 : c2 ≠ t)
    (f : Bits m → Int) :
    sumOverInt m (fun bs => f (if bs.get c1 && bs.get c2 then bs.flip t else bs)) =
    sumOverInt m f := by
  have split : ∀ g : Bits m → Int,
      sumOverInt m g =
        sumOverInt m (fun bs => if bs.get c1 && bs.get c2 then g bs else 0) +
        sumOverInt m (fun bs => if bs.get c1 && bs.get c2 then 0 else g bs) := by
    intro g
    rw [← sumOverInt_add]
    apply sumOverInt_congr; intro bs; cases bs.get c1 && bs.get c2 <;> simp
  rw [split (fun bs => f (if bs.get c1 && bs.get c2 then bs.flip t else bs)), split f]
  congr 1
  · rw [← sumOverInt_flip t (fun bs => if bs.get c1 && bs.get c2 then f bs else 0)]
    apply sumOverInt_congr; intro bs
    rw [get_flip_ne bs h1, get_flip_ne bs h2]
    cases bs.get c1 && bs.get c2 <;> simp
  · apply sumOverInt_congr; intro bs; cases bs.get c1 && bs.get c2 <;> simp

theorem sumOverInt_eq_single {m : Nat} (s : Bits m) (v : Int) :
    sumOverInt m (fun bs => if bs = s then v else 0) = v := by
  induction m with
  | zero =>
    cases s; simp [sumOverInt]
  | succ m ih =>
    cases s with
    | cons b rest =>
      simp only [sumOverInt]
      cases b
      · have h1 : sumOverInt m (fun bs => if Bits.cons true bs = Bits.cons false rest then v else 0) = 0 := by
          exact (sumOverInt_congr (fun bs => by simp)).trans (sumOverInt_zero m)
        have h2 : sumOverInt m (fun bs => if Bits.cons false bs = Bits.cons false rest then v else 0) =
            sumOverInt m (fun bs => if bs = rest then v else 0) := by
          apply sumOverInt_congr; intro bs; simp
        rw [h1, h2, ih rest]; simp
      · have h1 : sumOverInt m (fun bs => if Bits.cons false bs = Bits.cons true rest then v else 0) = 0 := by
          exact (sumOverInt_congr (fun bs => by simp)).trans (sumOverInt_zero m)
        have h2 : sumOverInt m (fun bs => if Bits.cons true bs = Bits.cons true rest then v else 0) =
            sumOverInt m (fun bs => if bs = rest then v else 0) := by
          apply sumOverInt_congr; intro bs; simp
        rw [h1, h2, ih rest]; simp

theorem sumOverInt_list_sum {m : Nat} (l : List Nat) (f : Nat → Bits m → Int) :
    (l.map (fun a => sumOverInt m (fun bs => f a bs))).sum =
    sumOverInt m (fun bs => (l.map (fun a => f a bs)).sum) := by
  induction l with
  | nil => simp [sumOverInt_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← sumOverInt_add]

/-- A gate that does not touch wire `w` preserves the untouched-wire support invariant. -/
theorem applyQGate_untouched {m : Nat} (g : QGate m) (st : QState m) (w : Fin m) (val : Bool)
    (hg : gateTouches w g = false)
    (hst : ∀ bs, bs.get w ≠ val → st.amp bs = 0) :
    ∀ bs, bs.get w ≠ val → (applyQGate g st).amp bs = 0 := by
  intro bs hne
  cases g with
  | x t =>
    simp only [gateTouches, decide_eq_false_iff_not] at hg
    simp only [applyQGate]
    exact hst _ (by rw [get_flip_ne bs hg]; exact hne)
  | cnot c t hct =>
    simp only [gateTouches, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hg
    simp only [applyQGate]
    cases bs.get c
    · exact hst bs hne
    · exact hst _ (by rw [get_flip_ne bs hg.2]; exact hne)
  | toffoli c1 c2 t h1 h2 =>
    simp only [gateTouches, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hg
    simp only [applyQGate]
    cases bs.get c1 && bs.get c2
    · exact hst bs hne
    · exact hst _ (by rw [get_flip_ne bs hg.2]; exact hne)
  | h t =>
    simp only [gateTouches, decide_eq_false_iff_not] at hg
    simp only [applyQGate]
    have h0 := hst (bs.set t false) (by rw [Bits.get_set_ne bs (Ne.symm hg)]; exact hne)
    have h1 := hst (bs.set t true) (by rw [Bits.get_set_ne bs (Ne.symm hg)]; exact hne)
    cases bs.get t <;> simp [h0, h1]

theorem evalQGates_untouched {m : Nat} (gs : List (QGate m)) (init : Bits m) (w : Fin m)
    (hg : gatesTouch w gs = false) :
    ∀ bs, bs.get w ≠ init.get w → (evalQGates gs (basisState init)).amp bs = 0 := by
  suffices ∀ (gs : List (QGate m)) (st : QState m),
      gatesTouch w gs = false →
      (∀ bs, bs.get w ≠ init.get w → st.amp bs = 0) →
      ∀ bs, bs.get w ≠ init.get w → (evalQGates gs st).amp bs = 0 by
    exact this gs (basisState init) hg (fun bs hne => by
      simp only [basisState]
      have hne' : bs ≠ init := fun heq => hne (heq ▸ rfl)
      simp [hne'])
  intro gs
  induction gs with
  | nil => intro st _ hst; exact hst
  | cons g rest ih =>
    intro st hg hst
    simp only [gatesTouch_cons, Bool.or_eq_false_iff] at hg
    exact ih (applyQGate g st) hg.2 (applyQGate_untouched g st w (init.get w) hg.1 hst)

/-! ## 4. `matchesList`, `setList`, `extractBits`, `projBits`, `replaceBits` -/

def matchesListAux {m : Nat} : List (Fin m) → Nat → Nat → Bits m → Bool
  | [], _, _, _ => true
  | w :: rest, j, a, bs => (bs.get w == a.testBit j) && matchesListAux rest (j + 1) a bs

/-- Whether `bs` agrees with bit-vector `a` on every wire in `S`. -/
def matchesList {m : Nat} (S : List (Fin m)) (a : Nat) (bs : Bits m) : Bool :=
  matchesListAux S 0 a bs

theorem matchesListAux_eq_true {m : Nat} (S : List (Fin m)) (j0 a : Nat) (bs : Bits m) :
    matchesListAux S j0 a bs = true ↔
      ∀ (j : Nat) (hj : j < S.length), bs.get S[j] = a.testBit (j0 + j) := by
  induction S generalizing j0 with
  | nil => simp [matchesListAux]
  | cons w rest ih =>
    simp only [matchesListAux, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · intro ⟨h0, hrest⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ k =>
        have hk : k < rest.length := Nat.lt_of_succ_lt_succ hj
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrest k hk
    · intro hall
      refine ⟨by simpa using hall 0 (Nat.zero_lt_succ _), fun k hk => ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hall (k + 1) (Nat.succ_lt_succ hk)

theorem matchesList_eq_true {m : Nat} (S : List (Fin m)) (a : Nat) (bs : Bits m) :
    matchesList S a bs = true ↔
      ∀ (j : Nat) (hj : j < S.length), bs.get S[j] = a.testBit j := by
  simpa [matchesList] using matchesListAux_eq_true S 0 a bs

def setListAux {m : Nat} : List (Fin m) → Nat → Nat → Bits m → Bits m
  | [], _, _, bs => bs
  | w :: rest, j, b, bs => setListAux rest (j + 1) b (bs.set w (b.testBit j))

/-- Overwrite the wires in `S` of `bs` with the bits of `b`, leaving all other wires unchanged. -/
def setList {m : Nat} (S : List (Fin m)) (b : Nat) (bs : Bits m) : Bits m :=
  setListAux S 0 b bs

theorem get_setListAux_not_mem {m : Nat} (S : List (Fin m)) (j0 b : Nat) (bs : Bits m)
    {u : Fin m} (hu : u ∉ S) :
    (setListAux S j0 b bs).get u = bs.get u := by
  induction S generalizing j0 bs with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.mem_cons, not_or] at hu
    simp only [setListAux]
    rw [ih (j0 + 1) _ hu.2, Bits.get_set_ne bs (Ne.symm hu.1)]

theorem get_setList_not_mem {m : Nat} (S : List (Fin m)) (b : Nat) (bs : Bits m)
    {u : Fin m} (hu : u ∉ S) :
    (setList S b bs).get u = bs.get u :=
  get_setListAux_not_mem S 0 b bs hu

theorem get_setListAux_mem {m : Nat} (S : List (Fin m)) (hnd : S.Nodup) (j0 b : Nat) (bs : Bits m)
    {j : Nat} (hj : j < S.length) :
    (setListAux S j0 b bs).get S[j] = b.testBit (j0 + j) := by
  induction S generalizing j0 bs j with
  | nil => simp at hj
  | cons w rest ih =>
    rw [List.nodup_cons] at hnd
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, setListAux, Nat.add_zero]
      rw [get_setListAux_not_mem rest (j0 + 1) b _ hnd.1, Bits.get_set_same]
    | succ k =>
      simp only [List.getElem_cons_succ, setListAux]
      rw [ih hnd.2 (j0 + 1) _ (Nat.lt_of_succ_lt_succ hj)]
      congr 1; omega

theorem get_setList_mem {m : Nat} (S : List (Fin m)) (hnd : S.Nodup) (b : Nat) (bs : Bits m)
    {j : Nat} (hj : j < S.length) :
    (setList S b bs).get S[j] = b.testBit j := by
  simpa [setList] using get_setListAux_mem S hnd 0 b bs hj

theorem Bits.ext_get {m : Nat} {bs1 bs2 : Bits m} (h : ∀ i : Fin m, bs1.get i = bs2.get i) :
    bs1 = bs2 := by
  induction bs1 with
  | nil => cases bs2; rfl
  | cons b1 r1 ih =>
    cases bs2 with
    | cons b2 r2 =>
      have hb : b1 = b2 := h ⟨0, Nat.zero_lt_succ _⟩
      subst hb
      congr 1
      exact ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem setList_self {m : Nat} (S : List (Fin m)) (hnd : S.Nodup) (a : Nat) (bs : Bits m)
    (hm : matchesList S a bs = true) :
    setList S a bs = bs := by
  rw [matchesList_eq_true] at hm
  apply Bits.ext_get; intro u
  by_cases hu : u ∈ S
  · have hidx := idxOf_lt_length hu
    have hget := getElem_idxOf hu
    have h1 := get_setList_mem S hnd a bs hidx
    rw [hget] at h1
    rw [h1, ← hm (idxOf S u) hidx, hget]
  · exact get_setList_not_mem S a bs hu

theorem setList_flip_mem {m : Nat} (S : List (Fin m)) (hnd : S.Nodup) (b : Nat) (bs : Bits m)
    {j : Nat} (hj : j < S.length) :
    (setList S b bs).flip S[j] = setList S (flipBit b j) bs := by
  apply Bits.ext_get; intro u
  by_cases hu : u ∈ S
  · have hidx := idxOf_lt_length hu
    have hget := getElem_idxOf hu
    rw [← hget, get_setList_mem S hnd (flipBit b j) bs hidx, testBit_flipBit]
    by_cases heq : idxOf S u = j
    · subst heq
      rw [hget, ite_eq_left rfl, Bits.get_flip, ← hget, get_setList_mem S hnd b bs hidx]
      simp [idxOf_getElem hnd hidx]
    · have hne : S[idxOf S u] ≠ S[j] := by
        intro hEq
        have := idxOf_getElem hnd hidx
        rw [hEq, idxOf_getElem hnd hj] at this
        exact heq this.symm
      rw [ite_eq_right heq, get_flip_ne _ hne, get_setList_mem S hnd b bs hidx]
  · have hne : u ≠ S[j] := fun heq => hu (heq ▸ List.getElem_mem hj)
    rw [get_flip_ne _ hne, get_setList_not_mem S b bs hu, get_setList_not_mem S _ bs hu]

theorem setList_of_flip_mem {m : Nat} (S : List (Fin m)) (hnd : S.Nodup) (b : Nat) (bs : Bits m)
    {w : Fin m} (hw : w ∈ S) :
    setList S b (bs.flip w) = setList S b bs := by
  apply Bits.ext_get; intro u
  by_cases hu : u ∈ S
  · have hidx := idxOf_lt_length hu
    have hget := getElem_idxOf hu
    rw [← hget, get_setList_mem S hnd b _ hidx, get_setList_mem S hnd b _ hidx]
  · have hne : u ≠ w := fun heq => hu (heq ▸ hw)
    rw [get_setList_not_mem S b _ hu, get_setList_not_mem S b _ hu, get_flip_ne bs hne]

theorem setList_set_mem {m : Nat} (S : List (Fin m)) (hnd : S.Nodup) (b : Nat) (bs : Bits m)
    {j : Nat} (hj : j < S.length) (v : Bool) :
    (setList S b bs).set S[j] v = setList S (setBitVal b j v) bs := by
  apply Bits.ext_get; intro u
  by_cases hu : u ∈ S
  · have hidx := idxOf_lt_length hu
    have hget := getElem_idxOf hu
    rw [← hget, get_setList_mem S hnd (setBitVal b j v) bs hidx, testBit_setBitVal]
    by_cases heq : idxOf S u = j
    · subst heq
      rw [hget, ite_eq_left rfl, Bits.get_set_same]
    · have hne : S[j] ≠ S[idxOf S u] := by
        intro hEq
        have := idxOf_getElem hnd hidx
        rw [← hEq, idxOf_getElem hnd hj] at this
        exact heq this.symm
      rw [ite_eq_right heq, Bits.get_set_ne _ hne, get_setList_mem S hnd b bs hidx]
  · have hne : S[j] ≠ u := fun heq => hu (heq ▸ List.getElem_mem hj)
    rw [Bits.get_set_ne _ hne, get_setList_not_mem S b bs hu, get_setList_not_mem S _ bs hu]

theorem setList_of_set_mem {m : Nat} (S : List (Fin m)) (hnd : S.Nodup) (b : Nat) (bs : Bits m)
    {w : Fin m} (hw : w ∈ S) (v : Bool) :
    setList S b (bs.set w v) = setList S b bs := by
  apply Bits.ext_get; intro u
  by_cases hu : u ∈ S
  · have hidx := idxOf_lt_length hu
    have hget := getElem_idxOf hu
    rw [← hget, get_setList_mem S hnd b _ hidx, get_setList_mem S hnd b _ hidx]
  · have hne : w ≠ u := fun heq => hu (heq ▸ hw)
    rw [get_setList_not_mem S b _ hu, get_setList_not_mem S b _ hu, Bits.get_set_ne bs hne]

/-- Extract the `S.length`-bit natural number encoding `bs` on the wires of `S`. -/
def extractBitsAux {m : Nat} : List (Fin m) → Nat → Bits m → Nat
  | [], _, _ => 0
  | w :: rest, j, bs => (if bs.get w then 1 <<< j else 0) ||| extractBitsAux rest (j + 1) bs

def extractBits {m : Nat} (S : List (Fin m)) (bs : Bits m) : Nat :=
  extractBitsAux S 0 bs

theorem testBit_extractBitsAux {m : Nat} (S : List (Fin m)) (j0 : Nat) (bs : Bits m) (k : Nat) :
    (extractBitsAux S j0 bs).testBit k =
      if h : j0 ≤ k ∧ k - j0 < S.length then bs.get S[k - j0] else false := by
  induction S generalizing j0 with
  | nil => simp [extractBitsAux]
  | cons w rest ih =>
    simp only [extractBitsAux, Nat.testBit_or, ih]
    by_cases hkj : k = j0
    · subst hkj
      have hsub : ¬(k + 1 ≤ k ∧ k - (k + 1) < rest.length) := by omega
      have hlt : k ≤ k ∧ k - k < rest.length + 1 := by simp
      simp only [hsub, ↓reduceDIte, Bool.or_false, hlt, List.length_cons, Nat.sub_self,
        List.getElem_cons_zero]
      cases bs.get w
      · simp
      · simp
    · have h1 : (if bs.get w then 1 <<< j0 else 0).testBit k = false := by
        cases bs.get w
        · simp
        · simp only [↓reduceIte, testBit_one_shiftLeft, decide_eq_false_iff_not]; exact hkj
      rw [h1, Bool.false_or]
      by_cases hlt : j0 + 1 ≤ k ∧ k - (j0 + 1) < rest.length
      · have hlt' : j0 ≤ k ∧ k - j0 < (w :: rest).length := by simp; omega
        rw [dite_eq_left hlt, dite_eq_left hlt']
        have heq : k - j0 = (k - (j0 + 1)) + 1 := by omega
        simp only [heq, List.getElem_cons_succ]
      · have hlt' : ¬(j0 ≤ k ∧ k - j0 < (w :: rest).length) := by simp; omega
        rw [dite_eq_right hlt, dite_eq_right hlt']

theorem testBit_extractBits {m : Nat} (S : List (Fin m)) (bs : Bits m) (k : Nat) :
    (extractBits S bs).testBit k = if h : k < S.length then bs.get S[k] else false := by
  simpa [extractBits] using testBit_extractBitsAux S 0 bs k

theorem extractBits_lt {m : Nat} (S : List (Fin m)) (bs : Bits m) :
    extractBits S bs < 2 ^ S.length := by
  suffices ∀ (S : List (Fin m)) (j0 : Nat), extractBitsAux S j0 bs < 2 ^ (j0 + S.length) by
    simpa [extractBits] using this S 0
  intro S
  induction S with
  | nil => intro j0; simp [extractBitsAux]; exact Nat.one_le_pow _ _ (by decide)
  | cons w rest ih =>
    intro j0
    simp only [extractBitsAux, List.length_cons]
    have hpow : j0 + (rest.length + 1) = (j0 + 1) + rest.length := by omega
    rw [hpow]
    apply Nat.or_lt_two_pow
    · cases bs.get w
      · simp; exact Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow _ _ (by decide)))
      · simp only [↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
    · exact ih (j0 + 1)

theorem matchesList_iff_eq_extractBits {m : Nat} (S : List (Fin m)) {a : Nat}
    (ha : a < 2 ^ S.length) (bs : Bits m) :
    matchesList S a bs = true ↔ a = extractBits S bs := by
  rw [matchesList_eq_true]
  constructor
  · intro hm
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_extractBits]
    by_cases hk : k < S.length
    · rw [dite_eq_left hk, hm k hk]
    · rw [dite_eq_right hk]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))
  · intro heq j hj
    rw [heq, testBit_extractBits, dite_eq_left hj]

/-- Project an index `a` on `W` down to an index on `S ⊆ W`. -/
def projBitsAux {m : Nat} (W : List (Fin m)) (a : Nat) : List (Fin m) → Nat → Nat
  | [], _ => 0
  | w :: rest, j =>
    (if a.testBit (idxOf W w) then 1 <<< j else 0) ||| projBitsAux W a rest (j + 1)

def projBits {m : Nat} (S W : List (Fin m)) (a : Nat) : Nat :=
  projBitsAux W a S 0

theorem testBit_projBitsAux {m : Nat} (W : List (Fin m)) (a : Nat) (S : List (Fin m)) (j0 k : Nat) :
    (projBitsAux W a S j0).testBit k =
      if h : j0 ≤ k ∧ k - j0 < S.length then a.testBit (idxOf W S[k - j0]) else false := by
  induction S generalizing j0 with
  | nil => simp [projBitsAux]
  | cons w rest ih =>
    simp only [projBitsAux, Nat.testBit_or, ih]
    by_cases hkj : k = j0
    · subst hkj
      have hsub : ¬(k + 1 ≤ k ∧ k - (k + 1) < rest.length) := by omega
      have hlt : k ≤ k ∧ k - k < rest.length + 1 := by simp
      simp only [hsub, ↓reduceDIte, Bool.or_false, hlt, List.length_cons, Nat.sub_self,
        List.getElem_cons_zero]
      cases a.testBit (idxOf W w)
      · simp
      · simp
    · have h1 : (if a.testBit (idxOf W w) then 1 <<< j0 else 0).testBit k = false := by
        cases a.testBit (idxOf W w)
        · simp
        · simp only [↓reduceIte, testBit_one_shiftLeft, decide_eq_false_iff_not]; exact hkj
      rw [h1, Bool.false_or]
      by_cases hlt : j0 + 1 ≤ k ∧ k - (j0 + 1) < rest.length
      · have hlt' : j0 ≤ k ∧ k - j0 < (w :: rest).length := by simp; omega
        rw [dite_eq_left hlt, dite_eq_left hlt']
        have heq : k - j0 = (k - (j0 + 1)) + 1 := by omega
        simp only [heq, List.getElem_cons_succ]
      · have hlt' : ¬(j0 ≤ k ∧ k - j0 < (w :: rest).length) := by simp; omega
        rw [dite_eq_right hlt, dite_eq_right hlt']

theorem testBit_projBits {m : Nat} (S W : List (Fin m)) (a k : Nat) :
    (projBits S W a).testBit k =
      if h : k < S.length then a.testBit (idxOf W S[k]) else false := by
  simpa [projBits] using testBit_projBitsAux W a S 0 k

theorem projBits_lt {m : Nat} (S W : List (Fin m)) (a : Nat) :
    projBits S W a < 2 ^ S.length := by
  suffices ∀ (S : List (Fin m)) (j0 : Nat), projBitsAux W a S j0 < 2 ^ (j0 + S.length) by
    simpa [projBits] using this S 0
  intro S
  induction S with
  | nil => intro j0; simp [projBitsAux]; exact Nat.one_le_pow _ _ (by decide)
  | cons w rest ih =>
    intro j0
    simp only [projBitsAux, List.length_cons]
    have hpow : j0 + (rest.length + 1) = (j0 + 1) + rest.length := by omega
    rw [hpow]
    apply Nat.or_lt_two_pow
    · cases a.testBit (idxOf W w)
      · simp; exact Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow _ _ (by decide)))
      · simp only [↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
    · exact ih (j0 + 1)

theorem projBits_extractBits {m : Nat} {S W : List (Fin m)} (hsub : ∀ w ∈ S, w ∈ W)
    (bs : Bits m) :
    projBits S W (extractBits W bs) = extractBits S bs := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_projBits, testBit_extractBits]
  by_cases hk : k < S.length
  · rw [dite_eq_left hk, dite_eq_left hk, testBit_extractBits]
    have hmem : S[k] ∈ W := hsub S[k] (List.getElem_mem hk)
    rw [dite_eq_left (idxOf_lt_length hmem), getElem_idxOf hmem]
  · rw [dite_eq_right hk, dite_eq_right hk]

/-- Replace the bits of `a` (indexed by `W`) at positions in `S` with the bits of `b'` (indexed by `S`). -/
def replaceBitsAux {m : Nat} (W : List (Fin m)) (b' : Nat) : List (Fin m) → Nat → Nat → Nat
  | [], _, acc => acc
  | w :: rest, j, acc => replaceBitsAux W b' rest (j + 1) (setBitVal acc (idxOf W w) (b'.testBit j))

def replaceBits {m : Nat} (S W : List (Fin m)) (a b' : Nat) : Nat :=
  replaceBitsAux W b' S 0 a

theorem testBit_replaceBitsAux_not_mem {m : Nat} (W : List (Fin m)) (b' : Nat)
    (S : List (Fin m)) (j0 acc k : Nat)
    (hk : ∀ w ∈ S, k ≠ idxOf W w) :
    (replaceBitsAux W b' S j0 acc).testBit k = acc.testBit k := by
  induction S generalizing j0 acc with
  | nil => rfl
  | cons w rest ih =>
    simp only [replaceBitsAux]
    rw [ih (j0 + 1) _ (fun u hu => hk u (List.mem_cons_of_mem w hu)),
        testBit_setBitVal, ite_eq_right (hk w (List.mem_cons_self ..))]

theorem testBit_replaceBitsAux_mem {m : Nat} {S W : List (Fin m)} (hsub : ∀ w ∈ S, w ∈ W)
    (hndS : S.Nodup) (b' : Nat) (j0 acc : Nat)
    {j : Nat} (hj : j < S.length) :
    (replaceBitsAux W b' S j0 acc).testBit (idxOf W S[j]) = b'.testBit (j0 + j) := by
  induction S generalizing j0 acc j with
  | nil => simp at hj
  | cons w rest ih =>
    rw [List.nodup_cons] at hndS
    have hwW : w ∈ W := hsub w (List.mem_cons_self ..)
    have hsubR : ∀ u ∈ rest, u ∈ W := fun u hu => hsub u (List.mem_cons_of_mem w hu)
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, replaceBitsAux, Nat.add_zero]
      rw [testBit_replaceBitsAux_not_mem W b' rest (j0 + 1) _ _ (fun u hu heq => by
            have huW : u ∈ W := hsubR u hu
            have h1 := getElem_idxOf hwW
            have h2 := getElem_idxOf huW
            have hwu : w = u := by rw [← h1, ← h2]; congr 1
            exact hndS.1 (hwu ▸ hu)),
          testBit_setBitVal, ite_eq_left rfl]
    | succ k =>
      simp only [List.getElem_cons_succ, replaceBitsAux]
      rw [ih hsubR hndS.2 (j0 + 1) _ (Nat.lt_of_succ_lt_succ hj)]
      congr 1; omega

theorem replaceBits_lt {m : Nat} {S W : List (Fin m)} (hsub : ∀ w ∈ S, w ∈ W)
    {a : Nat} (ha : a < 2 ^ W.length) (b' : Nat) :
    replaceBits S W a b' < 2 ^ W.length := by
  suffices ∀ (S : List (Fin m)) (j0 acc : Nat), (∀ w ∈ S, w ∈ W) → acc < 2 ^ W.length →
      replaceBitsAux W b' S j0 acc < 2 ^ W.length by
    exact this S 0 a hsub ha
  intro S
  induction S with
  | nil => intro _ _ _ hacc; exact hacc
  | cons w rest ih =>
    intro j0 acc hsub' hacc
    simp only [replaceBitsAux]
    exact ih (j0 + 1) _ (fun u hu => hsub' u (List.mem_cons_of_mem w hu))
      (setBitVal_lt hacc (idxOf_lt_length (hsub' w (List.mem_cons_self ..))) _)

theorem setList_replaceBits {m : Nat} {S W : List (Fin m)} (hndS : S.Nodup) (hndW : W.Nodup)
    (hsub : ∀ w ∈ S, w ∈ W) (b' : Nat) (bs : Bits m) :
    setList W (replaceBits S W (extractBits W bs) b') bs = setList S b' bs := by
  apply Bits.ext_get; intro u
  by_cases huS : u ∈ S
  · have huW : u ∈ W := hsub u huS
    have hjS := idxOf_lt_length huS
    have hjW := idxOf_lt_length huW
    have hgetS := getElem_idxOf huS
    have hgetW := getElem_idxOf huW
    have hL := get_setList_mem W hndW (replaceBits S W (extractBits W bs) b') bs hjW
    rw [hgetW] at hL
    have hR := get_setList_mem S hndS b' bs hjS
    rw [hgetS] at hR
    rw [hL, hR]
    have h1 := testBit_replaceBitsAux_mem hsub hndS b' 0 (extractBits W bs) hjS
    rw [hgetS, Nat.zero_add] at h1
    exact h1
  · rw [get_setList_not_mem S b' bs huS]
    by_cases huW : u ∈ W
    · have hjW := idxOf_lt_length huW
      have hgetW := getElem_idxOf huW
      rw [← hgetW, get_setList_mem W hndW _ bs hjW]
      rw [replaceBits, testBit_replaceBitsAux_not_mem W b' S 0 (extractBits W bs) (idxOf W u)
            (fun w hw heq => by
              have hwW := hsub w hw
              have h1 := getElem_idxOf huW
              have h2 := getElem_idxOf hwW
              have : u = w := by rw [← h1, ← h2]; congr 1
              exact huS (this ▸ hw))]
      rw [testBit_extractBits, dite_eq_left hjW, hgetW]
    · exact get_setList_not_mem W _ bs huW

/-! ## 5. Exact Reduced Density Matrix `redDMOfState` & Executable Contraction `RedDM` -/

/-- Exact integer-scaled reduced density matrix of `st` on wire list `S`. -/
def redDMOfState {m : Nat} (st : QState m) (S : List (Fin m)) (a b : Nat) : Int :=
  sumOverInt m fun bs =>
    if matchesList S a bs then st.amp bs * st.amp (setList S b bs) else 0

/-- Executable reduced density matrix table (indexed by `a, b < 2 ^ |S|`). -/
abbrev RedDM := Nat → Nat → Int

/-- Check whether `a` and `b` (indexed by `W`) agree with `init` on every newly introduced wire `W[j] ∉ S`. -/
def introMatchAux {m : Nat} (init : Bits m) (S : List (Fin m)) (a b : Nat) :
    List (Fin m) → Nat → Bool
  | [], _ => true
  | w :: rest, j =>
    (if w ∈ S then true else (a.testBit j == init.get w) && (b.testBit j == init.get w)) &&
    introMatchAux init S a b rest (j + 1)

def introMatch {m : Nat} (init : Bits m) (S W : List (Fin m)) (a b : Nat) : Bool :=
  introMatchAux init S a b W 0

theorem introMatchAux_eq_true {m : Nat} (init : Bits m) (S : List (Fin m)) (a b : Nat)
    (W : List (Fin m)) (j0 : Nat) :
    introMatchAux init S a b W j0 = true ↔
      ∀ (j : Nat) (hj : j < W.length), W[j] ∉ S →
        a.testBit (j0 + j) = init.get W[j] ∧ b.testBit (j0 + j) = init.get W[j] := by
  induction W generalizing j0 with
  | nil => simp [introMatchAux]
  | cons w rest ih =>
    simp only [introMatchAux, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h0, hrest⟩ j hj hnot
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hnot ⊢
        simp only [hnot, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h0
        simpa using h0
      | succ k =>
        have hk : k < rest.length := Nat.lt_of_succ_lt_succ hj
        simp only [List.getElem_cons_succ] at hnot ⊢
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrest k hk hnot
    · intro hall
      refine ⟨?_, fun k hk hnot => ?_⟩
      · by_cases hw : w ∈ S
        · simp [hw]
        · simp only [hw, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
          simpa using hall 0 (Nat.zero_lt_succ _) hw
      · simpa [Nat.add_assoc, Nat.add_comm 1 k] using hall (k + 1) (Nat.succ_lt_succ hk) hnot

theorem introMatch_eq_true {m : Nat} (init : Bits m) (S W : List (Fin m)) (a b : Nat) :
    introMatch init S W a b = true ↔
      ∀ (j : Nat) (hj : j < W.length), W[j] ∉ S →
        a.testBit j = init.get W[j] ∧ b.testBit j = init.get W[j] := by
  simpa [introMatch] using introMatchAux_eq_true init S a b W 0

/-- Step 1: Introduce newly-touched wires `W \ S` in their pure initial basis state `init`. -/
def dmIntro {m : Nat} (init : Bits m) (S W : List (Fin m)) (ρ : RedDM) : RedDM :=
  fun a b => if introMatch init S W a b then ρ (projBits S W a) (projBits S W b) else 0

/-- Step 2: Conjugate `ρ` by gate `g` acting on wires in `W`. -/
def dmGate {m : Nat} (W : List (Fin m)) (g : QGate m) (ρ : RedDM) : RedDM :=
  match g with
  | .x t =>
    let it := idxOf W t
    fun a b => ρ (flipBit a it) (flipBit b it)
  | .cnot c t _ =>
    let ic := idxOf W c
    let it := idxOf W t
    fun a b =>
      let fa := if a.testBit ic then flipBit a it else a
      let fb := if b.testBit ic then flipBit b it else b
      ρ fa fb
  | .toffoli c1 c2 t _ _ =>
    let ic1 := idxOf W c1
    let ic2 := idxOf W c2
    let it := idxOf W t
    fun a b =>
      let fa := if a.testBit ic1 && a.testBit ic2 then flipBit a it else a
      let fb := if b.testBit ic1 && b.testBit ic2 then flipBit b it else b
      ρ fa fb
  | .h t =>
    let it := idxOf W t
    fun a b =>
      let a0 := setBitVal a it false
      let a1 := setBitVal a it true
      let b0 := setBitVal b it false
      let b1 := setBitVal b it true
      let sa : Int := if a.testBit it then -1 else 1
      let sb : Int := if b.testBit it then -1 else 1
      ρ a0 b0 + sb * ρ a0 b1 + sa * ρ a1 b0 + sa * sb * ρ a1 b1

/-- Step 3: Partial trace (contract) finished wires `W \ S'`. -/
def dmTrace {m : Nat} (W S' : List (Fin m)) (ρ : RedDM) : RedDM :=
  fun a' b' =>
    ((List.range (2 ^ W.length)).map fun a =>
      if projBits S' W a == a' then ρ a (replaceBits S' W a b') else 0).sum

/-- Initial 1×1 reduced density matrix on the empty frontier `[]`. -/
def dmInit : RedDM :=
  fun a b => if a == 0 && b == 0 then 1 else 0

/-- One full contraction step for gate `t` of circuit `c`. -/
def dmStep {n : Nat} (c : QuantumCircuit n) (x : Bits n) (t : Nat) (ρ : RedDM) : RedDM :=
  match c.gates[t]? with
  | none => ρ
  | some g =>
    let S := activeFrontier c t
    let W := workFrontier c t
    let S' := activeFrontier c (t + 1)
    dmTrace W S' (dmGate W g (dmIntro (x.padZeros c.ancillas) S W ρ))

/-- Reduced density matrix after simulating the first `t` gates of `c` on input `x`. -/
def dmRunAt {n : Nat} (c : QuantumCircuit n) (x : Bits n) : Nat → RedDM
  | 0 => dmInit
  | t + 1 => dmStep c x t (dmRunAt c x t)

/-- Exact integer acceptance weight computed by bounded-cutwidth contraction. -/
def cutwidthAcceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) : Int :=
  if gatesTouch c.output c.gates then
    dmRunAt c x c.gates.length 1 1
  else if (x.padZeros c.ancillas).get c.output then
    ((2 ^ hCount c.gates : Nat) : Int)
  else
    0

/-- Exact BQP acceptance decision computed by bounded-cutwidth contraction. -/
def cutwidthSimAccept {n : Nat} (c : QuantumCircuit n) (x : Bits n) : Bool :=
  decide (3 * cutwidthAcceptWeight c x ≥ 2 * ((2 ^ hCount c.gates : Nat) : Int))

/-! ## 6. Exact Step-Preservation Proofs -/

theorem dmInit_eq_redDMOfState {m : Nat} (init : Bits m) :
    dmInit 0 0 = redDMOfState (basisState init) [] 0 0 := by
  simp only [dmInit, redDMOfState, matchesList, matchesListAux, setList, setListAux, ↓reduceIte,
    basisState, beq_self_eq_true, Bool.and_self]
  have h1 : (fun bs : Bits m => (if bs = init then (1 : Int) else 0) * (if bs = init then (1 : Int) else 0)) =
      (fun bs => if bs = init then (1 : Int) else 0) := by
    funext bs; by_cases h : bs = init <;> simp [h]
  rw [h1, sumOverInt_eq_single]

theorem dmIntro_eq_redDMOfState {m : Nat} (st : QState m) (init : Bits m)
    (S W : List (Fin m)) (hndS : S.Nodup) (hndW : W.Nodup)
    (hsub : ∀ w ∈ S, w ∈ W)
    (hunt : ∀ w ∈ W, w ∉ S → ∀ bs, bs.get w ≠ init.get w → st.amp bs = 0)
    (ρ : RedDM)
    (hρ : ∀ a' b', a' < 2 ^ S.length → b' < 2 ^ S.length → ρ a' b' = redDMOfState st S a' b')
    (a b : Nat) :
    dmIntro init S W ρ a b = redDMOfState st W a b := by
  unfold dmIntro
  by_cases him : introMatch init S W a b = true
  · simp only [him, ↓reduceIte]
    rw [introMatch_eq_true] at him
    rw [hρ _ _ (projBits_lt S W a) (projBits_lt S W b)]
    unfold redDMOfState
    apply sumOverInt_congr; intro bs
    by_cases hzero : ∃ w ∈ W, w ∉ S ∧ bs.get w ≠ init.get w
    · rcases hzero with ⟨w, hwW, hwS, hne⟩
      have hamp : st.amp bs = 0 := hunt w hwW hwS bs hne
      have hnotW : matchesList W a bs = false := by
        cases h : matchesList W a bs
        · rfl
        · exfalso
          rw [matchesList_eq_true] at h
          have hj := idxOf_lt_length hwW
          have hget := getElem_idxOf hwW
          have hm := h (idxOf W w) hj
          have hi := (him (idxOf W w) hj (by rw [hget]; exact hwS)).1
          rw [hget] at hm hi
          exact hne (hm.trans hi)
      simp [hamp, hnotW]
    · have hzero' : ∀ w ∈ W, w ∉ S → bs.get w = init.get w := fun w hwW hwS =>
        Classical.byContradiction (fun hne => hzero ⟨w, hwW, hwS, hne⟩)
      have hiff : matchesList S (projBits S W a) bs = true ↔ matchesList W a bs = true := by
        rw [matchesList_eq_true, matchesList_eq_true]
        constructor
        · intro hS j hj
          by_cases hwS : W[j] ∈ S
          · have hk := idxOf_lt_length hwS
            have hgetS := getElem_idxOf hwS
            have h1 := hS (idxOf S W[j]) hk
            rw [hgetS, testBit_projBits, dite_eq_left hk, hgetS, idxOf_getElem hndW hj] at h1
            exact h1
          · have h1 := hzero' W[j] (List.getElem_mem hj) hwS
            have h2 := (him j hj hwS).1
            exact h1.trans h2.symm
        · intro hW j hj
          have hwW : S[j] ∈ W := hsub S[j] (List.getElem_mem hj)
          rw [testBit_projBits, dite_eq_left hj]
          have h1 := hW (idxOf W S[j]) (idxOf_lt_length hwW)
          rw [getElem_idxOf hwW] at h1
          exact h1
      have hset : setList S (projBits S W b) bs = setList W b bs := by
        apply Bits.ext_get; intro u
        by_cases huS : u ∈ S
        · have huW := hsub u huS
          have hkS := idxOf_lt_length huS
          have hkW := idxOf_lt_length huW
          have hgetS := getElem_idxOf huS
          have hgetW := getElem_idxOf huW
          have hL := get_setList_mem S hndS (projBits S W b) bs hkS
          rw [hgetS, testBit_projBits, dite_eq_left hkS, hgetS] at hL
          have hR := get_setList_mem W hndW b bs hkW
          rw [hgetW] at hR
          rw [hL, hR]
        · rw [get_setList_not_mem S _ bs huS]
          by_cases huW : u ∈ W
          · have hkW := idxOf_lt_length huW
            have hgetW := getElem_idxOf huW
            have hR := get_setList_mem W hndW b bs hkW
            rw [hgetW] at hR
            rw [hR]
            have h1 := hzero' u huW huS
            have h2 := (him (idxOf W u) hkW (by rw [hgetW]; exact huS)).2
            rw [hgetW] at h2
            exact h1.trans h2.symm
          · rw [get_setList_not_mem W _ bs huW]
      by_cases hm : matchesList W a bs = true
      · have hmS : matchesList S (projBits S W a) bs = true := hiff.mpr hm
        simp [hm, hmS, hset]
      · have hmS : matchesList S (projBits S W a) bs = false := by
          cases h : matchesList S (projBits S W a) bs
          · rfl
          · exact absurd (hiff.mp h) hm
        simp [hm, hmS]
  · simp only [him]
    symm; unfold redDMOfState
    refine (sumOverInt_congr ?_).trans (sumOverInt_zero m)
    intro bs
    by_cases hm : matchesList W a bs = true
    · simp only [hm, ↓reduceIte]
      have hbad : ∃ (j : Nat) (hj : j < W.length), W[j] ∉ S ∧
          (a.testBit j ≠ init.get W[j] ∨ b.testBit j ≠ init.get W[j]) :=
        Classical.byContradiction fun hall => him ((introMatch_eq_true init S W a b).mpr
          fun j hj hnot =>
            ⟨Classical.byContradiction fun hne => hall ⟨j, hj, hnot, Or.inl hne⟩,
             Classical.byContradiction fun hne => hall ⟨j, hj, hnot, Or.inr hne⟩⟩)
      rcases hbad with ⟨j, hj, hnot, ha | hb⟩
      · rw [matchesList_eq_true] at hm
        have hamp : st.amp bs = 0 :=
          hunt W[j] (List.getElem_mem hj) hnot bs (by rw [hm j hj]; exact ha)
        simp [hamp]
      · have hamp : st.amp (setList W b bs) = 0 :=
          hunt W[j] (List.getElem_mem hj) hnot (setList W b bs)
            (by rw [get_setList_mem W hndW b bs hj]; exact hb)
        simp [hamp]
    · simp [hm]

theorem dmGate_eq_redDMOfState {m : Nat} (st : QState m) (W : List (Fin m)) (hndW : W.Nodup)
    (g : QGate m) (hg : ∀ w, gateTouches w g = true → w ∈ W)
    (ρ : RedDM)
    (hρ : ∀ a b, a < 2 ^ W.length → b < 2 ^ W.length → ρ a b = redDMOfState st W a b)
    {a b : Nat} (ha : a < 2 ^ W.length) (hb : b < 2 ^ W.length) :
    dmGate W g ρ a b = redDMOfState (applyQGate g st) W a b := by
  cases g with
  | x t =>
    have htW : t ∈ W := hg t (by simp [gateTouches])
    have hit := idxOf_lt_length htW
    have hget := getElem_idxOf htW
    simp only [dmGate]
    rw [hρ _ _ (flipBit_lt ha hit) (flipBit_lt hb hit)]
    unfold redDMOfState
    rw [← sumOverInt_flip t]
    apply sumOverInt_congr; intro bs
    simp only [applyQGate]
    have hm : matchesList W (flipBit a (idxOf W t)) (bs.flip t) = matchesList W a bs := by
      apply Bool.eq_iff_iff.mpr
      rw [matchesList_eq_true, matchesList_eq_true]
      constructor
      · intro h j hj
        have h1 := h j hj
        rw [testBit_flipBit] at h1
        by_cases hjeq : j = idxOf W t
        · subst hjeq; rw [hget, Bits.get_flip, ite_eq_left rfl] at h1
          cases hbt : bs.get t <;> cases ha' : a.testBit (idxOf W t) <;> simp_all
        · have hne : W[j] ≠ t := fun heq => hjeq (by rw [← heq, idxOf_getElem hndW hj])
          rw [get_flip_ne bs hne, ite_eq_right hjeq] at h1
          exact h1
      · intro h j hj
        rw [testBit_flipBit]
        by_cases hjeq : j = idxOf W t
        · subst hjeq; rw [hget, Bits.get_flip, ite_eq_left rfl]; have h1 := h (idxOf W t) hj; rw [hget] at h1; rw [h1]; simp
        · have hne : W[j] ≠ t := fun heq => hjeq (by rw [← heq, idxOf_getElem hndW hj])
          rw [get_flip_ne bs hne, ite_eq_right hjeq]
          exact h j hj
    rw [hm]
    by_cases hma : matchesList W a bs = true
    · simp only [hma, ↓reduceIte]
      rw [setList_of_flip_mem W hndW _ bs htW, ← setList_flip_mem W hndW b bs hit, hget]
    · simp [hma]
  | cnot c t hct =>
    have hcW : c ∈ W := hg c (by simp [gateTouches])
    have htW : t ∈ W := hg t (by simp [gateTouches])
    have hic := idxOf_lt_length hcW
    have hit := idxOf_lt_length htW
    have hgetC := getElem_idxOf hcW
    have hgetT := getElem_idxOf htW
    simp only [dmGate]
    have hfa : (if a.testBit (idxOf W c) then flipBit a (idxOf W t) else a) < 2 ^ W.length := by
      cases a.testBit (idxOf W c) <;> simp [ha, flipBit_lt ha hit]
    have hfb : (if b.testBit (idxOf W c) then flipBit b (idxOf W t) else b) < 2 ^ W.length := by
      cases b.testBit (idxOf W c) <;> simp [hb, flipBit_lt hb hit]
    rw [hρ _ _ hfa hfb]
    unfold redDMOfState
    rw [← sumOverInt_cnot c t hct]
    apply sumOverInt_congr; intro bs
    simp only [applyQGate]
    have hcb : (if bs.get c then bs.flip t else bs).get c = bs.get c := by
      cases hbc : bs.get c <;> simp [get_flip_ne bs hct, hbc]
    have hm : matchesList W (if a.testBit (idxOf W c) then flipBit a (idxOf W t) else a)
        (if bs.get c then bs.flip t else bs) = matchesList W a bs := by
      apply Bool.eq_iff_iff.mpr
      rw [matchesList_eq_true, matchesList_eq_true]
      constructor
      · intro h
        have hcc : bs.get c = a.testBit (idxOf W c) := by
          have h1 := h (idxOf W c) hic
          rw [hgetC, hcb] at h1
          have hne : idxOf W c ≠ idxOf W t := fun heq => hct (by rw [← hgetC, ← hgetT]; congr 1)
          cases haC : a.testBit (idxOf W c) <;> simp [haC, testBit_flipBit, hne] at h1 ⊢ <;> exact h1
        intro j hj
        have h1 := h j hj
        cases haC : a.testBit (idxOf W c)
        · have hbc : bs.get c = false := hcc.trans haC
          rw [haC, hbc] at h1
          simpa using h1
        · have hbc : bs.get c = true := hcc.trans haC
          rw [haC, hbc] at h1
          simp only [↓reduceIte, testBit_flipBit] at h1
          by_cases hjeq : j = idxOf W t
          · subst hjeq; rw [hgetT, Bits.get_flip, ite_eq_left rfl] at h1
            cases hbt : bs.get t <;> cases hat : a.testBit (idxOf W t) <;> simp_all
          · have hne : W[j] ≠ t := fun heq => hjeq (by rw [← heq, idxOf_getElem hndW hj])
            rw [get_flip_ne bs hne, ite_eq_right hjeq] at h1
            exact h1
      · intro h j hj
        have hcc : bs.get c = a.testBit (idxOf W c) := by simpa [hgetC] using h (idxOf W c) hic
        cases haC : a.testBit (idxOf W c)
        · have hbc : bs.get c = false := hcc.trans haC
          simp only [hbc, Bool.false_eq_true, ↓reduceIte]
          exact h j hj
        · have hbc : bs.get c = true := hcc.trans haC
          simp only [hbc, ↓reduceIte, testBit_flipBit]
          by_cases hjeq : j = idxOf W t
          · subst hjeq; rw [hgetT, Bits.get_flip, ite_eq_left rfl]; have h1 := h (idxOf W t) hj; rw [hgetT] at h1; rw [h1]; simp
          · have hne : W[j] ≠ t := fun heq => hjeq (by rw [← heq, idxOf_getElem hndW hj])
            rw [get_flip_ne bs hne, ite_eq_right hjeq]
            exact h j hj
    rw [hm]
    by_cases hma : matchesList W a bs = true
    · simp only [hma, ↓reduceIte]
      have hbc : (setList W b bs).get c = b.testBit (idxOf W c) := by
        simpa [hgetC] using get_setList_mem W hndW b bs hic
      have hsetbs : setList W (if b.testBit (idxOf W c) then flipBit b (idxOf W t) else b)
          (if bs.get c then bs.flip t else bs) =
          setList W (if b.testBit (idxOf W c) then flipBit b (idxOf W t) else b) bs := by
        cases bs.get c
        · rfl
        · exact setList_of_flip_mem W hndW _ bs htW
      rw [hsetbs, hbc]
      cases b.testBit (idxOf W c)
      · simp only [Bool.false_eq_true, ↓reduceIte]; cases bs.get c <;> rfl
      · simp only [↓reduceIte]
        have hsf := setList_flip_mem W hndW b bs hit
        rw [hgetT] at hsf
        rw [← hsf]; cases bs.get c <;> rfl
    · simp [hma]
  | toffoli c1 c2 t h1t h2t =>
    have hc1W : c1 ∈ W := hg c1 (by simp [gateTouches])
    have hc2W : c2 ∈ W := hg c2 (by simp [gateTouches])
    have htW : t ∈ W := hg t (by simp [gateTouches])
    have hic1 := idxOf_lt_length hc1W
    have hic2 := idxOf_lt_length hc2W
    have hit := idxOf_lt_length htW
    have hgetC1 := getElem_idxOf hc1W
    have hgetC2 := getElem_idxOf hc2W
    have hgetT := getElem_idxOf htW
    simp only [dmGate]
    have hfa : (if a.testBit (idxOf W c1) && a.testBit (idxOf W c2) then flipBit a (idxOf W t) else a) < 2 ^ W.length := by
      cases a.testBit (idxOf W c1) && a.testBit (idxOf W c2) <;> simp [ha, flipBit_lt ha hit]
    have hfb : (if b.testBit (idxOf W c1) && b.testBit (idxOf W c2) then flipBit b (idxOf W t) else b) < 2 ^ W.length := by
      cases b.testBit (idxOf W c1) && b.testBit (idxOf W c2) <;> simp [hb, flipBit_lt hb hit]
    rw [hρ _ _ hfa hfb]
    unfold redDMOfState
    rw [← sumOverInt_toffoli c1 c2 t h1t h2t]
    apply sumOverInt_congr; intro bs
    simp only [applyQGate]
    have hcb1 : (if bs.get c1 && bs.get c2 then bs.flip t else bs).get c1 = bs.get c1 := by
      cases bs.get c1 && bs.get c2 <;> simp [get_flip_ne bs h1t]
    have hcb2 : (if bs.get c1 && bs.get c2 then bs.flip t else bs).get c2 = bs.get c2 := by
      cases bs.get c1 && bs.get c2 <;> simp [get_flip_ne bs h2t]
    have hm : matchesList W
        (if a.testBit (idxOf W c1) && a.testBit (idxOf W c2) then flipBit a (idxOf W t) else a)
        (if bs.get c1 && bs.get c2 then bs.flip t else bs) = matchesList W a bs := by
      apply Bool.eq_iff_iff.mpr
      rw [matchesList_eq_true, matchesList_eq_true]
      constructor
      · intro h
        have hne1 : idxOf W c1 ≠ idxOf W t := fun heq => h1t (by rw [← hgetC1, ← hgetT]; congr 1)
        have hne2 : idxOf W c2 ≠ idxOf W t := fun heq => h2t (by rw [← hgetC2, ← hgetT]; congr 1)
        have hc1 : bs.get c1 = a.testBit (idxOf W c1) := by
          have h1 := h (idxOf W c1) hic1
          rw [hgetC1, hcb1] at h1
          cases ha12 : a.testBit (idxOf W c1) && a.testBit (idxOf W c2) <;>
            simp [ha12, testBit_flipBit, hne1] at h1 ⊢ <;> exact h1
        have hc2 : bs.get c2 = a.testBit (idxOf W c2) := by
          have h2 := h (idxOf W c2) hic2
          rw [hgetC2, hcb2] at h2
          cases ha12 : a.testBit (idxOf W c1) && a.testBit (idxOf W c2) <;>
            simp [ha12, testBit_flipBit, hne2] at h2 ⊢ <;> exact h2
        intro j hj
        have h1 := h j hj
        cases ha12 : a.testBit (idxOf W c1) && a.testBit (idxOf W c2)
        · have hb12 : (bs.get c1 && bs.get c2) = false := by rw [hc1, hc2]; exact ha12
          rw [ha12, hb12] at h1
          simpa using h1
        · have hb12 : (bs.get c1 && bs.get c2) = true := by rw [hc1, hc2]; exact ha12
          rw [ha12, hb12] at h1
          simp only [↓reduceIte, testBit_flipBit] at h1
          by_cases hjeq : j = idxOf W t
          · subst hjeq; rw [hgetT, Bits.get_flip, ite_eq_left rfl] at h1
            cases hbt : bs.get t <;> cases hat : a.testBit (idxOf W t) <;> simp_all
          · have hne : W[j] ≠ t := fun heq => hjeq (by rw [← heq, idxOf_getElem hndW hj])
            rw [get_flip_ne bs hne, ite_eq_right hjeq] at h1
            exact h1
      · intro h j hj
        have hc1 : bs.get c1 = a.testBit (idxOf W c1) := by simpa [hgetC1] using h (idxOf W c1) hic1
        have hc2 : bs.get c2 = a.testBit (idxOf W c2) := by simpa [hgetC2] using h (idxOf W c2) hic2
        cases ha12 : a.testBit (idxOf W c1) && a.testBit (idxOf W c2)
        · have hb12 : (bs.get c1 && bs.get c2) = false := by rw [hc1, hc2]; exact ha12
          simp only [hb12, Bool.false_eq_true, ↓reduceIte]
          exact h j hj
        · have hb12 : (bs.get c1 && bs.get c2) = true := by rw [hc1, hc2]; exact ha12
          simp only [hb12, ↓reduceIte, testBit_flipBit]
          by_cases hjeq : j = idxOf W t
          · subst hjeq; rw [hgetT, Bits.get_flip, ite_eq_left rfl]; have h1 := h (idxOf W t) hj; rw [hgetT] at h1; rw [h1]; simp
          · have hne : W[j] ≠ t := fun heq => hjeq (by rw [← heq, idxOf_getElem hndW hj])
            rw [get_flip_ne bs hne, ite_eq_right hjeq]
            exact h j hj
    rw [hm]
    by_cases hma : matchesList W a bs = true
    · simp only [hma, ↓reduceIte]
      have hbc1 : (setList W b bs).get c1 = b.testBit (idxOf W c1) := by
        simpa [hgetC1] using get_setList_mem W hndW b bs hic1
      have hbc2 : (setList W b bs).get c2 = b.testBit (idxOf W c2) := by
        simpa [hgetC2] using get_setList_mem W hndW b bs hic2
      have hsetbs : setList W
          (if b.testBit (idxOf W c1) && b.testBit (idxOf W c2) then flipBit b (idxOf W t) else b)
          (if bs.get c1 && bs.get c2 then bs.flip t else bs) =
          setList W
          (if b.testBit (idxOf W c1) && b.testBit (idxOf W c2) then flipBit b (idxOf W t) else b) bs := by
        cases bs.get c1 && bs.get c2
        · rfl
        · exact setList_of_flip_mem W hndW _ bs htW
      rw [hsetbs, hbc1, hbc2]
      cases b.testBit (idxOf W c1) && b.testBit (idxOf W c2)
      · simp only [Bool.false_eq_true, ↓reduceIte]; cases bs.get c1 && bs.get c2 <;> rfl
      · simp only [↓reduceIte]
        have hsf := setList_flip_mem W hndW b bs hit
        rw [hgetT] at hsf
        rw [← hsf]; cases bs.get c1 && bs.get c2 <;> rfl
    · simp [hma]
  | h t =>
    have htW : t ∈ W := hg t (by simp [gateTouches])
    have hit := idxOf_lt_length htW
    have hgetT := getElem_idxOf htW
    simp only [dmGate]
    rw [hρ _ _ (setBitVal_lt ha hit false) (setBitVal_lt hb hit false),
        hρ _ _ (setBitVal_lt ha hit false) (setBitVal_lt hb hit true),
        hρ _ _ (setBitVal_lt ha hit true) (setBitVal_lt hb hit false),
        hρ _ _ (setBitVal_lt ha hit true) (setBitVal_lt hb hit true)]
    have hterm : ∀ (va vb : Bool),
        redDMOfState st W (setBitVal a (idxOf W t) va) (setBitVal b (idxOf W t) vb) =
        sumOverInt m fun bs =>
          if matchesList W a bs then
            st.amp (bs.set t va) * st.amp ((setList W b bs).set t vb)
          else 0 := by
      intro va vb
      unfold redDMOfState
      have hsplit : ∀ (v : Bool) (x : Nat) (g : Bits m → Int),
          sumOverInt m (fun bs => if matchesList W (setBitVal x (idxOf W t) v) bs then g bs else 0) =
          sumOverInt m (fun bs => if bs.get t = v then
            (if matchesList W (setBitVal x (idxOf W t) v) bs then g bs else 0) else 0) := by
        intro v x g
        apply sumOverInt_congr; intro bs
        by_cases hm : matchesList W (setBitVal x (idxOf W t) v) bs = true
        · have ht_eq : bs.get t = v := by
            rw [matchesList_eq_true] at hm
            have := hm (idxOf W t) hit
            rw [hgetT, testBit_setBitVal, ite_eq_left rfl] at this
            exact this
          simp [hm, ht_eq]
        · by_cases ht_eq : bs.get t = v <;> simp [hm, ht_eq]
      rw [hsplit va a]
      rw [← sumOverInt_set_bit t (a.testBit (idxOf W t)) va]
      apply sumOverInt_congr; intro bs
      have hm_iff : (bs.get t = a.testBit (idxOf W t) ∧
          matchesList W (setBitVal a (idxOf W t) va) (bs.set t va) = true) ↔
          matchesList W a bs = true := by
        rw [matchesList_eq_true, matchesList_eq_true]
        constructor
        · intro ⟨hbt, hset⟩ j hj
          by_cases hjeq : j = idxOf W t
          · subst hjeq; rw [hgetT]; exact hbt
          · have hne : t ≠ W[j] := fun heq => hjeq (by rw [heq, idxOf_getElem hndW hj])
            have h1 := hset j hj
            rw [Bits.get_set_ne bs hne, testBit_setBitVal, ite_eq_right hjeq] at h1
            exact h1
        · intro hm
          refine ⟨by simpa [hgetT] using hm (idxOf W t) hit, fun j hj => ?_⟩
          rw [testBit_setBitVal]
          by_cases hjeq : j = idxOf W t
          · subst hjeq; rw [hgetT, Bits.get_set_same, ite_eq_left rfl]
          · have hne : t ≠ W[j] := fun heq => hjeq (by rw [heq, idxOf_getElem hndW hj])
            rw [Bits.get_set_ne bs hne, ite_eq_right hjeq]
            exact hm j hj
      by_cases hma : matchesList W a bs = true
      · have ⟨hbt, hmset⟩ := hm_iff.mpr hma
        simp only [hbt, hmset, hma, ↓reduceIte]
        rw [setList_of_set_mem W hndW _ bs htW va, ← setList_set_mem W hndW b bs hit vb, hgetT]
      · simp only [hma, Bool.false_eq_true, ↓reduceIte]
        by_cases hbt : bs.get t = a.testBit (idxOf W t)
        · have hnot : matchesList W (setBitVal a (idxOf W t) va) (bs.set t va) = false := by
            cases h : matchesList W (setBitVal a (idxOf W t) va) (bs.set t va)
            · rfl
            · exact absurd (hm_iff.mp ⟨hbt, h⟩) hma
          simp [hbt, hnot]
        · simp [hbt]
    rw [hterm false false, hterm false true, hterm true false, hterm true true]
    rw [← sumOverInt_mul_left, ← sumOverInt_mul_left, ← sumOverInt_mul_left,
        ← sumOverInt_add, ← sumOverInt_add, ← sumOverInt_add]
    unfold redDMOfState
    apply sumOverInt_congr; intro bs
    by_cases hma : matchesList W a bs = true
    · simp only [hma, ↓reduceIte, applyQGate]
      have hat : bs.get t = a.testBit (idxOf W t) := by
        rw [matchesList_eq_true] at hma
        simpa [hgetT] using hma (idxOf W t) hit
      have hbt : (setList W b bs).get t = b.testBit (idxOf W t) := by
        simpa [hgetT] using get_setList_mem W hndW b bs hit
      rw [hat, hbt]
      generalize st.amp (bs.set t false) = u0
      generalize st.amp (bs.set t true) = u1
      generalize st.amp ((setList W b bs).set t false) = v0
      generalize st.amp ((setList W b bs).set t true) = v1
      cases a.testBit (idxOf W t) <;> cases b.testBit (idxOf W t) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.neg_mul, Int.mul_neg,
          Int.neg_neg, Int.add_mul, Int.mul_add, Int.sub_eq_add_neg] <;> omega
    · simp [hma]

theorem dmTrace_eq_redDMOfState {m : Nat} (st : QState m) (W S' : List (Fin m))
    (hndW : W.Nodup) (hndS' : S'.Nodup) (hsub : ∀ w ∈ S', w ∈ W)
    (ρ : RedDM)
    (hρ : ∀ a b, a < 2 ^ W.length → b < 2 ^ W.length → ρ a b = redDMOfState st W a b)
    {a' b' : Nat} (ha' : a' < 2 ^ S'.length) (_hb' : b' < 2 ^ S'.length) :
    dmTrace W S' ρ a' b' = redDMOfState st S' a' b' := by
  unfold dmTrace
  have hmap :
      ((List.range (2 ^ W.length)).map fun a =>
        if projBits S' W a == a' then ρ a (replaceBits S' W a b') else 0) =
      ((List.range (2 ^ W.length)).map fun a =>
        sumOverInt m fun bs =>
          if projBits S' W a == a' then
            if matchesList W a bs then st.amp bs * st.amp (setList W (replaceBits S' W a b') bs) else 0
          else 0) := by
    apply List.map_congr_left; intro a ha
    have haLt : a < 2 ^ W.length := List.mem_range.mp ha
    by_cases hp : (projBits S' W a == a') = true
    · simp only [hp, ↓reduceIte]
      exact hρ a (replaceBits S' W a b') haLt (replaceBits_lt hsub haLt b')
    · simp [hp, sumOverInt_zero]
  rw [hmap, sumOverInt_list_sum]
  unfold redDMOfState
  apply sumOverInt_congr; intro bs
  have hsingle : ∀ (l : List Nat) (k : Nat) (f : Nat → Int),
      l.Nodup → k ∈ l → (∀ a ∈ l, a ≠ k → f a = 0) →
      (l.map f).sum = f k := by
    intro l k f hnd hk hzero
    induction l with
    | nil => simp at hk
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hxk : x = k
      · subst hxk
        have hxs : (xs.map f).sum = 0 := by
          have h0 : xs.map f = xs.map (fun _ => (0 : Int)) :=
            List.map_congr_left (fun a ha => hzero a (List.mem_cons_of_mem x ha) (fun heq => hnd.1 (heq ▸ ha)))
          rw [h0]
          clear h0 ih hzero hk hnd
          induction xs with
          | nil => rfl
          | cons _ t ih' => simp [ih']
        omega
      · have hkx : k ∈ xs := by
          simp only [List.mem_cons] at hk
          rcases hk with rfl | h'
          · exact absurd rfl hxk
          · exact h'
        rw [hzero x (List.mem_cons_self ..) hxk, Int.zero_add]
        exact ih hnd.2 hkx (fun a ha => hzero a (List.mem_cons_of_mem x ha))
  rw [hsingle (List.range (2 ^ W.length)) (extractBits W bs) _
        List.nodup_range (List.mem_range.mpr (extractBits_lt W bs))
        (fun a ha hne => by
          have haLt := List.mem_range.mp ha
          have hmf : matchesList W a bs = false := by
            cases h : matchesList W a bs
            · rfl
            · exact absurd ((matchesList_iff_eq_extractBits W haLt bs).mp h) hne
          simp [hmf])]
  have hmW : matchesList W (extractBits W bs) bs = true :=
    (matchesList_iff_eq_extractBits W (extractBits_lt W bs) bs).mpr rfl
  simp only [hmW, ↓reduceIte, projBits_extractBits hsub bs,
    setList_replaceBits hndS' hndW hsub b' bs]
  by_cases hmS' : matchesList S' a' bs = true
  · have heq : extractBits S' bs = a' :=
      ((matchesList_iff_eq_extractBits S' ha' bs).mp hmS').symm
    simp [hmS', heq]
  · have hne : extractBits S' bs ≠ a' :=
      fun heq => hmS' ((matchesList_iff_eq_extractBits S' ha' bs).mpr heq.symm)
    simp [hmS', hne]

/-- **MAIN EXACTNESS THEOREM.** At every cut `t ≤ c.gates.length`, `dmRunAt c x t` equals
    the exact integer-scaled reduced density matrix of the quantum state after `c.gates.take t`. -/
theorem dmRunAt_eq_redDMOfState {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    ∀ t ≤ c.gates.length, ∀ a b,
      a < 2 ^ (activeFrontier c t).length →
      b < 2 ^ (activeFrontier c t).length →
      dmRunAt c x t a b =
        redDMOfState (evalQGates (c.gates.take t) (basisState (x.padZeros c.ancillas)))
          (activeFrontier c t) a b := by
  intro t
  induction t with
  | zero =>
    intro _ a b ha hb
    rw [activeFrontier_zero] at ha hb ⊢
    simp only [List.length_nil, Nat.pow_zero, Nat.lt_one_iff] at ha hb
    subst ha hb
    simpa [dmRunAt, evalQGates] using dmInit_eq_redDMOfState (x.padZeros c.ancillas)
  | succ t ih =>
    intro ht a' b' ha' hb'
    have htLt : t < c.gates.length := Nat.lt_of_succ_le ht
    have hprev := ih (Nat.le_of_lt htLt)
    simp only [dmRunAt, dmStep, List.getElem?_eq_getElem htLt]
    rw [take_succ_eq c.gates htLt]
    have heval : evalQGates (c.gates.take t ++ [c.gates[t]]) (basisState (x.padZeros c.ancillas)) =
        applyQGate c.gates[t] (evalQGates (c.gates.take t) (basisState (x.padZeros c.ancillas))) := by
      unfold evalQGates; rw [List.foldl_append]; rfl
    rw [heval]
    let st := evalQGates (c.gates.take t) (basisState (x.padZeros c.ancillas))
    have hIntro : ∀ a b, a < 2 ^ (workFrontier c t).length → b < 2 ^ (workFrontier c t).length →
        dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t) a b =
          redDMOfState st (workFrontier c t) a b := fun a b _ _ =>
      dmIntro_eq_redDMOfState st (x.padZeros c.ancillas)
        (activeFrontier c t) (workFrontier c t)
        (activeFrontier_nodup c t) (workFrontier_nodup c t)
        (fun w hw => activeFrontier_sub_workFrontier c t w hw)
        (fun w hw hna => evalQGates_untouched (c.gates.take t) (x.padZeros c.ancillas) w
          (workFrontier_not_active_untouched c htLt w hw hna))
        (dmRunAt c x t) hprev a b
    have hGate : ∀ a b, a < 2 ^ (workFrontier c t).length → b < 2 ^ (workFrontier c t).length →
        dmGate (workFrontier c t) c.gates[t]
          (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t)) a b =
          redDMOfState (applyQGate c.gates[t] st) (workFrontier c t) a b := fun a b ha hb =>
      dmGate_eq_redDMOfState st (workFrontier c t) (workFrontier_nodup c t)
        c.gates[t] (fun w hgt => gateTouches_mem_workFrontier c htLt w hgt)
        _ hIntro ha hb
    exact dmTrace_eq_redDMOfState (applyQGate c.gates[t] st)
      (workFrontier c t) (activeFrontier c (t + 1))
      (workFrontier_nodup c t) (activeFrontier_nodup c (t + 1))
      (fun w hw => activeFrontier_succ_sub_workFrontier c htLt w hw)
      _ hGate ha' hb'

/-! ## 7. Exact Readout, Decision Equivalence & Norm-Square Bounds -/

theorem cutwidthAcceptWeight_eq {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    cutwidthAcceptWeight c x = (acceptWeight (runQuantum c x) c.output : Int) := by
  unfold cutwidthAcceptWeight
  by_cases ht : gatesTouch c.output c.gates = true
  · simp only [ht, ↓reduceIte]
    have hS := activeFrontier_end_touched c ht
    have h1 : 1 < 2 ^ (activeFrontier c c.gates.length).length := by rw [hS]; simp
    rw [dmRunAt_eq_redDMOfState c x c.gates.length (Nat.le_refl _) 1 1 h1 h1, hS, List.take_length]
    unfold redDMOfState acceptWeight runQuantum
    rw [← sumOverInt_ofNat]
    apply sumOverInt_congr; intro bs
    simp only [matchesList, matchesListAux, setList, setListAux, Bool.and_true]
    have hbit : (1 : Nat).testBit 0 = true := rfl
    rw [hbit]
    cases hget : bs.get c.output
    · simp
    · simp only [beq_self_eq_true, ↓reduceIte]
      rw [← hget, Bits.set_get]
      have hsq : ∀ z : Int, z * z = ((z.natAbs ^ 2 : Nat) : Int) := by
        intro z
        rw [Nat.pow_two, Int.natCast_mul]
        exact (Int.natAbs_mul_self' z).symm
      exact hsq _
  · simp only [ht]
    have htf : gatesTouch c.output c.gates = false := by
      cases h : gatesTouch c.output c.gates <;> simp_all
    have hunt := evalQGates_untouched c.gates (x.padZeros c.ancillas) c.output htf
    unfold acceptWeight runQuantum
    have hnorm : stateNormSq (evalQGates c.gates (basisState (x.padZeros c.ancillas))) =
        2 ^ hCount c.gates := by
      rw [evalQGates_stateNormSq]
      have hb : stateNormSq (basisState (x.padZeros c.ancillas)) = 1 := by
        unfold stateNormSq basisState
        have hcongr : sumOver (n + c.ancillas)
            (fun bs => (if bs = x.padZeros c.ancillas then (1 : Int) else 0).natAbs ^ 2) =
            sumOver (n + c.ancillas) (fun bs => if bs = x.padZeros c.ancillas then 1 else 0) := by
          apply sumOver_congr; intro bs; by_cases h : bs = x.padZeros c.ancillas <;> simp [h]
        rw [hcongr]
        have hsingle : ∀ (m : Nat) (s : Bits m), sumOver m (fun bs => if bs = s then 1 else 0) = 1 := by
          intro m s
          have := sumOverInt_eq_single s 1
          have h2 : sumOverInt m (fun bs => ((if bs = s then (1 : Nat) else 0 : Nat) : Int)) =
              sumOverInt m (fun bs => if bs = s then (1 : Int) else 0) := by
            apply sumOverInt_congr; intro bs; by_cases h : bs = s <;> simp [h]
          rw [sumOverInt_ofNat] at h2
          omega
        exact hsingle _ _
      rw [hb, Nat.mul_one]
    cases hinit : (x.padZeros c.ancillas).get c.output
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : sumOver (n + c.ancillas) (fun bs =>
          if bs.get c.output = true then ((evalQGates c.gates (basisState (x.padZeros c.ancillas))).amp bs).natAbs ^ 2 else 0) =
          sumOver (n + c.ancillas) (fun _ => 0) := by
        apply sumOver_congr; intro bs
        cases hbo : bs.get c.output
        · rfl
        · have hne : bs.get c.output ≠ (x.padZeros c.ancillas).get c.output := by rw [hbo, hinit]; decide
          simp [hunt bs hne]
      rw [h0]
      have hsz : ∀ m, sumOver m (fun _ => 0) = 0 := by
        intro m; induction m with | zero => rfl | succ m ih => simp [sumOver, ih]
      rw [hsz]; rfl
    · simp only [↓reduceIte]
      have hall : sumOver (n + c.ancillas) (fun bs =>
          if bs.get c.output = true then ((evalQGates c.gates (basisState (x.padZeros c.ancillas))).amp bs).natAbs ^ 2 else 0) =
          stateNormSq (evalQGates c.gates (basisState (x.padZeros c.ancillas))) := by
        unfold stateNormSq
        apply sumOver_congr; intro bs
        cases hbo : bs.get c.output
        · have hne : bs.get c.output ≠ (x.padZeros c.ancillas).get c.output := by rw [hbo, hinit]; decide
          simp [hunt bs hne]
        · rfl
      show ((2 ^ hCount c.gates : Nat) : Int) = (sumOver (n + c.ancillas) (fun bs => if bs.get c.output = true then ((evalQGates c.gates (basisState (x.padZeros c.ancillas))).amp bs).natAbs ^ 2 else 0) : Int)
      rw [hall, hnorm]

theorem cutwidthSimAccept_iff_accepts {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    cutwidthSimAccept c x = true ↔ accepts (runQuantum c x) c.output := by
  unfold cutwidthSimAccept accepts
  rw [cutwidthAcceptWeight_eq]
  have hh : (runQuantum c x).hadamards = hCount c.gates := by
    unfold runQuantum
    exact evalQGates_hadamards c.gates (basisState (x.padZeros c.ancillas)) |>.trans (by simp [basisState])
  rw [hh]
  simp only [decide_eq_true_eq]
  omega

theorem cutwidthSimAccept_false_of_rejects {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (hrej : rejects (runQuantum c x) c.output) :
    cutwidthSimAccept c x = false := by
  cases h : cutwidthSimAccept c x
  · rfl
  · exfalso
    have hacc := (cutwidthSimAccept_iff_accepts c x).mp h
    unfold accepts at hacc; unfold rejects at hrej
    have hpos : 0 < 2 ^ (runQuantum c x).hadamards :=
      Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow _ _ (by decide)))
    omega

/-- Exact norm-square bound: every entry of `redDMOfState st S` has `natAbs ≤ stateNormSq st`. -/
theorem redDMOfState_natAbs_le {m : Nat} (st : QState m) (S : List (Fin m)) (hnd : S.Nodup)
    (a b : Nat) :
    (redDMOfState st S a b).natAbs ≤ stateNormSq st := by
  unfold redDMOfState stateNormSq
  have h1 := sumOverInt_natAbs_le (fun bs =>
    if matchesList S a bs then st.amp bs * st.amp (setList S b bs) else 0)
  have h2 : 2 * sumOver m (fun bs =>
      (if matchesList S a bs then st.amp bs * st.amp (setList S b bs) else 0).natAbs) ≤
      sumOver m (fun bs => if matchesList S a bs then (st.amp bs).natAbs ^ 2 else 0) +
      sumOver m (fun bs => if matchesList S a bs then (st.amp (setList S b bs)).natAbs ^ 2 else 0) := by
    have hmul2 : ∀ (k : Nat) (f : Bits k → Nat), 2 * sumOver k f = sumOver k (fun bs => 2 * f bs) := by
      intro k f; induction k with
      | zero => rfl
      | succ k ih => simp only [sumOver, ih, Nat.mul_add]
    have hadd : ∀ (k : Nat) (f g : Bits k → Nat),
        sumOver k f + sumOver k g = sumOver k (fun bs => f bs + g bs) := by
      intro k; induction k with
      | zero => intro f g; rfl
      | succ k ih =>
        intro f g
        simp only [sumOver, ← ih]
        omega
    have hle : ∀ (k : Nat) (f g : Bits k → Nat), (∀ bs, f bs ≤ g bs) → sumOver k f ≤ sumOver k g := by
      intro k f g hfg; induction k with
      | zero => exact hfg .nil
      | succ k ih =>
        simp only [sumOver]
        exact Nat.add_le_add (ih _ _ (fun bs => hfg _)) (ih _ _ (fun bs => hfg _))
    rw [hmul2, hadd]
    apply hle; intro bs
    by_cases hm : matchesList S a bs = true
    · simp only [hm, ↓reduceIte, Int.natAbs_mul]
      let u := (st.amp bs).natAbs
      let v := (st.amp (setList S b bs)).natAbs
      have : 2 * (u * v) ≤ u ^ 2 + v ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]
        by_cases huv : u ≤ v
        · have : (v - u) * (v - u) ≥ 0 := Nat.zero_le _
          have hsub : v = u + (v - u) := (Nat.add_sub_cancel' huv).symm
          rw [hsub]
          have h1 : (u + (v - u)) * (u + (v - u)) = u * u + 2 * (u * (v - u)) + (v - u) * (v - u) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (v - u) u]; omega
          have h2 : 2 * (u * (u + (v - u))) = 2 * (u * u) + 2 * (u * (v - u)) := by
            rw [Nat.mul_add, Nat.mul_add]
          rw [h1, h2]; omega
        · have hvu : v ≤ u := Nat.le_of_lt (Nat.lt_of_not_ge huv)
          have hsub : u = v + (u - v) := (Nat.add_sub_cancel' hvu).symm
          rw [hsub]
          have h1 : (v + (u - v)) * (v + (u - v)) = v * v + 2 * (v * (u - v)) + (u - v) * (u - v) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (u - v) v]; omega
          have h2 : 2 * ((v + (u - v)) * v) = 2 * (v * v) + 2 * (v * (u - v)) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm (u - v) v]
          rw [h1, h2]; omega
      exact this
    · simp [hm]
  have hle_sum : ∀ (k : Nat) (f g : Bits k → Nat), (∀ bs, f bs ≤ g bs) → sumOver k f ≤ sumOver k g := by
    intro k f g hfg; induction k with
    | zero => exact hfg .nil
    | succ k ih =>
      simp only [sumOver]
      exact Nat.add_le_add (ih _ _ (fun bs => hfg _)) (ih _ _ (fun bs => hfg _))
  have hfirst : sumOver m (fun bs => if matchesList S a bs then (st.amp bs).natAbs ^ 2 else 0) ≤
      sumOver m (fun bs => (st.amp bs).natAbs ^ 2) :=
    hle_sum m _ _ (fun bs => by by_cases hm : matchesList S a bs = true <;> simp [hm])
  have hsecond : sumOver m (fun bs => if matchesList S a bs then (st.amp (setList S b bs)).natAbs ^ 2 else 0) ≤
      sumOver m (fun bs => (st.amp bs).natAbs ^ 2) := by
    -- Bijection `bs ↦ setList S b bs` maps `{bs | matchesList S a bs}` into `{bs | matchesList S b bs}`
    -- via flipping wires where `a` and `b` differ.
    suffices ∀ (T : List (Fin m)), T.Nodup → ∀ (a b : Nat),
        sumOver m (fun bs => if matchesList T a bs then (st.amp (setList T b bs)).natAbs ^ 2 else 0) =
        sumOver m (fun bs => if matchesList T b bs then (st.amp bs).natAbs ^ 2 else 0) by
      rw [this S hnd a b]
      exact hle_sum m _ _ (fun bs => by by_cases hm : matchesList S b bs = true <;> simp [hm])
    intro T hndT a0 b0
    -- Use `sumOverInt_ofNat` and prove by induction on `T` (flipping each wire where `a` and `b` differ).
    have hint : ∀ (T : List (Fin m)) (j0 : Nat), T.Nodup → ∀ (f : Bits m → Int),
        sumOverInt m (fun bs => if matchesListAux T j0 a0 bs then f (setListAux T j0 b0 bs) else 0) =
        sumOverInt m (fun bs => if matchesListAux T j0 b0 bs then f bs else 0) := by
      intro T
      induction T with
      | nil => intro _ _ _; rfl
      | cons w rest ih =>
        intro j0 hnd' f
        rw [List.nodup_cons] at hnd'
        simp only [matchesListAux, setListAux]
        have hstep : ∀ (g : Bits m → Int),
            sumOverInt m (fun bs =>
              if (bs.get w == a0.testBit j0) && matchesListAux rest (j0 + 1) a0 bs then
                g (bs.set w (b0.testBit j0))
              else 0) =
            sumOverInt m (fun bs =>
              if (bs.get w == b0.testBit j0) && matchesListAux rest (j0 + 1) a0 bs then g bs else 0) := by
          intro g
          have h1 : sumOverInt m (fun bs =>
              if (bs.get w == a0.testBit j0) && matchesListAux rest (j0 + 1) a0 bs then
                g (bs.set w (b0.testBit j0))
              else 0) =
              sumOverInt m (fun bs =>
                if bs.get w = a0.testBit j0 then
                  (fun bs' => if matchesListAux rest (j0 + 1) a0 bs' then g bs' else 0) (bs.set w (b0.testBit j0))
                else 0) := by
            apply sumOverInt_congr; intro bs
            have hrm : matchesListAux rest (j0 + 1) a0 (bs.set w (b0.testBit j0)) =
                matchesListAux rest (j0 + 1) a0 bs := by
              apply Bool.eq_iff_iff.mpr
              rw [matchesListAux_eq_true, matchesListAux_eq_true]
              constructor <;> intro h j hj
              · have hne : w ≠ rest[j] := fun heq => hnd'.1 (heq ▸ List.getElem_mem hj)
                simpa [Bits.get_set_ne bs hne] using h j hj
              · have hne : w ≠ rest[j] := fun heq => hnd'.1 (heq ▸ List.getElem_mem hj)
                rw [Bits.get_set_ne bs hne]; exact h j hj
            by_cases hbw : bs.get w = a0.testBit j0 <;> simp [hbw, hrm]
          rw [h1, sumOverInt_set_bit w (a0.testBit j0) (b0.testBit j0) (fun bs' => if matchesListAux rest (j0 + 1) a0 bs' then g bs' else 0)]
          apply sumOverInt_congr; intro bs
          by_cases hbw : bs.get w = b0.testBit j0 <;> simp [hbw]
        refine (hstep (fun bs' => f (setListAux rest (j0 + 1) b0 bs'))).trans ?_
        have h2 : sumOverInt m (fun bs =>
            if (bs.get w == b0.testBit j0) && matchesListAux rest (j0 + 1) a0 bs then
              f (setListAux rest (j0 + 1) b0 bs)
            else 0) =
            sumOverInt m (fun bs =>
              if matchesListAux rest (j0 + 1) a0 bs then
                (fun bs' => if bs'.get w = b0.testBit j0 then f bs' else 0) (setListAux rest (j0 + 1) b0 bs)
              else 0) := by
          apply sumOverInt_congr; intro bs
          dsimp only
          rw [get_setListAux_not_mem rest (j0 + 1) b0 bs hnd'.1]
          by_cases hbw : bs.get w = b0.testBit j0 <;>
            by_cases hm : matchesListAux rest (j0 + 1) a0 bs = true <;> simp [hbw, hm]
        refine h2.trans ((ih (j0 + 1) hnd'.2 (fun bs' => if bs'.get w = b0.testBit j0 then f bs' else 0)).trans ?_)
        apply sumOverInt_congr; intro bs
        by_cases hbw : bs.get w = b0.testBit j0 <;>
          by_cases hm : matchesListAux rest (j0 + 1) b0 bs = true <;> simp [hbw, hm]
    have hEq : sumOverInt m (fun bs =>
        if matchesList T a0 bs then (((st.amp (setList T b0 bs)).natAbs ^ 2 : Nat) : Int) else 0) =
        sumOverInt m (fun bs =>
        if matchesList T b0 bs then (((st.amp bs).natAbs ^ 2 : Nat) : Int) else 0) :=
      hint T 0 hndT (fun bs => (((st.amp bs).natAbs ^ 2 : Nat) : Int))
    have hL : sumOverInt m (fun bs =>
        if matchesList T a0 bs then (((st.amp (setList T b0 bs)).natAbs ^ 2 : Nat) : Int) else 0) =
        (sumOver m (fun bs => if matchesList T a0 bs then (st.amp (setList T b0 bs)).natAbs ^ 2 else 0) : Int) := by
      rw [← sumOverInt_ofNat]; apply sumOverInt_congr; intro bs
      by_cases hm : matchesList T a0 bs = true <;> simp [hm]
    have hR : sumOverInt m (fun bs =>
        if matchesList T b0 bs then (((st.amp bs).natAbs ^ 2 : Nat) : Int) else 0) =
        (sumOver m (fun bs => if matchesList T b0 bs then (st.amp bs).natAbs ^ 2 else 0) : Int) := by
      rw [← sumOverInt_ofNat]; apply sumOverInt_congr; intro bs
      by_cases hm : matchesList T b0 bs = true <;> simp [hm]
    rw [hL, hR] at hEq
    exact Int.ofNat.inj hEq
  omega

private theorem hCount_take_le {m : Nat} (gs : List (QGate m)) (t : Nat) :
    hCount (gs.take t) ≤ hCount gs := by
  have h : gs = gs.take t ++ gs.drop t := (List.take_append_drop t gs).symm
  have hadd : ∀ l1 l2 : List (QGate m), hCount (l1 ++ l2) = hCount l1 + hCount l2 := by
    intro l1 l2; induction l1 with
    | nil => simp [hCount]
    | cons g r ih => cases g <;> simp [hCount, ih] <;> omega
  have hle : hCount (gs.take t) ≤ hCount (gs.take t) + hCount (gs.drop t) := Nat.le_add_right _ _
  rw [← hadd, ← h] at hle
  exact hle

theorem stateNormSq_evalQGates_basisState {m : Nat} (gs : List (QGate m)) (init : Bits m) :
    stateNormSq (evalQGates gs (basisState init)) = 2 ^ hCount gs := by
  rw [evalQGates_stateNormSq]
  have hb : stateNormSq (basisState init) = 1 := by
    unfold stateNormSq basisState
    have h1 : sumOver m (fun bs => (if bs = init then (1 : Int) else 0).natAbs ^ 2) =
        sumOver m (fun bs => if bs = init then 1 else 0) := by
      apply sumOver_congr; intro bs; by_cases h : bs = init <;> simp [h]
    rw [h1]
    have h2 := sumOverInt_eq_single init 1
    have h3 : sumOverInt m (fun bs => ((if bs = init then (1 : Nat) else 0 : Nat) : Int)) =
        sumOverInt m (fun bs => if bs = init then (1 : Int) else 0) := by
      apply sumOverInt_congr; intro bs; by_cases h : bs = init <;> simp [h]
    rw [sumOverInt_ofNat] at h3
    omega
  rw [hb, Nat.mul_one]

/-- **EXACT INTEGER MAGNITUDE BOUND.** Every entry of `dmRunAt c x t` has
    `natAbs ≤ 2 ^ hCount c.gates`. -/
theorem dmRunAt_natAbs_le {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    {t : Nat} (ht : t ≤ c.gates.length)
    {a b : Nat} (ha : a < 2 ^ (activeFrontier c t).length)
    (hb : b < 2 ^ (activeFrontier c t).length) :
    (dmRunAt c x t a b).natAbs ≤ 2 ^ hCount c.gates := by
  rw [dmRunAt_eq_redDMOfState c x t ht a b ha hb]
  exact Nat.le_trans
    (redDMOfState_natAbs_le _ _ (activeFrontier_nodup c t) a b)
    (by rw [stateNormSq_evalQGates_basisState]
        exact Nat.pow_le_pow_right (by decide) (hCount_take_le c.gates t))

theorem dmIntro_natAbs_le {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    {t : Nat} (ht : t < c.gates.length)
    (a b : Nat) :
    (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t) a b).natAbs ≤
      2 ^ hCount c.gates := by
  unfold dmIntro
  by_cases him : introMatch (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) a b = true
  · simp only [him, ↓reduceIte]
    exact dmRunAt_natAbs_le c x (Nat.le_of_lt ht) (projBits_lt _ _ a) (projBits_lt _ _ b)
  · simp [him]

theorem dmGate_natAbs_le {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    {t : Nat} (ht : t < c.gates.length)
    {a b : Nat} (ha : a < 2 ^ (workFrontier c t).length)
    (hb : b < 2 ^ (workFrontier c t).length) :
    (dmGate (workFrontier c t) c.gates[t]
      (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t)) a b).natAbs ≤
      2 ^ hCount c.gates := by
  let st := evalQGates (c.gates.take t) (basisState (x.padZeros c.ancillas))
  have hIntro : ∀ a0 b0, a0 < 2 ^ (workFrontier c t).length → b0 < 2 ^ (workFrontier c t).length →
      dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t) a0 b0 =
        redDMOfState st (workFrontier c t) a0 b0 := fun a0 b0 _ _ =>
    dmIntro_eq_redDMOfState st (x.padZeros c.ancillas)
      (activeFrontier c t) (workFrontier c t)
      (activeFrontier_nodup c t) (workFrontier_nodup c t)
      (fun w hw => activeFrontier_sub_workFrontier c t w hw)
      (fun w hw hna => evalQGates_untouched (c.gates.take t) (x.padZeros c.ancillas) w
        (workFrontier_not_active_untouched c ht w hw hna))
      (dmRunAt c x t) (dmRunAt_eq_redDMOfState c x t (Nat.le_of_lt ht)) a0 b0
  rw [dmGate_eq_redDMOfState st (workFrontier c t) (workFrontier_nodup c t)
        c.gates[t] (fun w hgt => gateTouches_mem_workFrontier c ht w hgt) _ hIntro ha hb]
  have heval : applyQGate c.gates[t] st =
      evalQGates (c.gates.take (t + 1)) (basisState (x.padZeros c.ancillas)) := by
    rw [take_succ_eq c.gates ht]; unfold evalQGates; rw [List.foldl_append]; rfl
  rw [heval]
  exact Nat.le_trans
    (redDMOfState_natAbs_le _ _ (workFrontier_nodup c t) a b)
    (by rw [stateNormSq_evalQGates_basisState]
        exact Nat.pow_le_pow_right (by decide) (hCount_take_le c.gates (t + 1)))

end CutwidthCore
end PvsBQP
