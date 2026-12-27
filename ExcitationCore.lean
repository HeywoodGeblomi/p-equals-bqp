import PvsBQP

/-!
# Bounded-Excitation / Hamming-Weight-`≤ 2` Subspace Simulation (`ExcitationCore`)

This module formalizes exact classical simulation of `m`-qubit quantum circuits whose
evolution stays inside the `O(m²)`-dimensional bounded-excitation (Hamming-distance-`≤ 2`)
subspace around the initial computational basis state `s₀ = x.padZeros c.ancillas`:

  `W₂(s₀) = { bs : Bits m | hammingDist s₀ bs ≤ 2 }`.

## Supported canonical gate blocks (`ExcOp m`)
- `ExcOp.z q` = `[.h q, .x q, .h q]`: arbitrary single-qubit `Z` phase on any wire;
- `ExcOp.cz a b h` = `[.h b, .cnot a b h, .h b]`: arbitrary asymmetric 2-qubit `CZ` phase;
- `ExcOp.ccz a b c h1 h2` = `[.h c, .toffoli a b c h1 h2, .h c]`: arbitrary asymmetric non-local
  3-qubit `CCZ` phase across any triple of wires (input or ancilla);
- `ExcOp.swap a b h` = `[.cnot a b h, .cnot b a (Ne.symm h), .cnot a b h]`: ancilla-wire `SWAP`
  (`a.val < c.ancillas ∧ b.val < c.ancillas`) preserving Hamming distance from `s₀` for every
  input `x : Bits n`;
- `ExcOp.h q` = `[.h q]`: single-qubit Hadamard on statically tracked active excitation modes
  (`ExcTrack`), keeping the state strictly inside `W₂(s₀)`.

## Main results
- `parseExcOps_opsGates`: deterministic prefix-free parser inverting `opsGates`;
- `evalExcOps_correct`: exact agreement between `evalExcOps` on `ExcState m` (`1 + m + m²`
  integer amplitudes) and `evalQGates` on `QState m` (`2^m` amplitudes);
- `excAcceptWeight_eq`: exact equality between `O(m²)` `excAcceptWeight` and `acceptWeight`;
- `excState_amp_bound`: exact `2 ^ (opsHCount ops)` magnitude bound on every amplitude;
- `excitationSimAccept_iff_accepts`: exact BQP acceptance equivalence.
-/

namespace PvsBQP
namespace ExcitationCore

open PvsBQP

/-! ## 1. Bit-Vector Flip, Swap & Hamming-Distance Lemmas -/

/-- Exact Hamming distance between two `m`-bit vectors. -/
def hammingDist : {m : Nat} → Bits m → Bits m → Nat
  | 0, .nil, .nil => 0
  | _ + 1, .cons a ar, .cons b br =>
    (if a = b then 0 else 1) + hammingDist ar br

theorem hammingDist_self {m : Nat} (s : Bits m) : hammingDist s s = 0 := by
  induction s with
  | nil => rfl
  | cons b rest ih => simp [hammingDist, ih]

theorem hammingDist_comm {m : Nat} (a b : Bits m) : hammingDist a b = hammingDist b a := by
  induction a with
  | nil => cases b; rfl
  | cons x xr ih =>
    cases b with
    | cons y yr =>
      simp only [hammingDist, ih]
      by_cases h : x = y
      · subst h; simp
      · have h2 : y ≠ x := Ne.symm h
        simp [h, h2]

theorem hammingDist_eq_zero_iff {m : Nat} (a b : Bits m) :
    hammingDist a b = 0 ↔ a = b := by
  constructor
  · induction a with
    | nil => cases b; intro _; rfl
    | cons x xr ih =>
      cases b with
      | cons y yr =>
        intro h
        simp only [hammingDist] at h
        have h1 : (if x = y then 0 else 1) = 0 := by omega
        have h2 : hammingDist xr yr = 0 := by omega
        have hxy : x = y := by
          by_cases h' : x = y
          · exact h'
          · simp [h'] at h1
        rw [hxy, ih yr h2]
  · intro h; subst h; exact hammingDist_self a

theorem Bits.get_flip_same {m : Nat} (bs : Bits m) (i : Fin m) :
    (bs.flip i).get i = !(bs.get i) := by
  unfold Bits.flip
  exact Bits.get_set_same bs i (!(bs.get i))

theorem Bits.get_flip_ne {m : Nat} (bs : Bits m) {i j : Fin m} (h : i ≠ j) :
    (bs.flip i).get j = bs.get j := by
  unfold Bits.flip
  exact Bits.get_set_ne bs h (!(bs.get i))

theorem Bits.ext {m : Nat} {a b : Bits m} (h : ∀ i : Fin m, a.get i = b.get i) : a = b := by
  induction a with
  | nil => cases b; rfl
  | cons x xr ih =>
    cases b with
    | cons y yr =>
      have h0 : x = y := h ⟨0, Nat.zero_lt_succ _⟩
      have hr : xr = yr := ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      rw [h0, hr]

theorem Bits.flip_comm {m : Nat} (bs : Bits m) (i j : Fin m) :
    (bs.flip i).flip j = (bs.flip j).flip i := by
  apply Bits.ext
  intro k
  by_cases hki : i = k
  · subst hki
    by_cases hij : i = j
    · subst hij; rfl
    · rw [Bits.get_flip_ne _ (Ne.symm hij), Bits.get_flip_same,
          Bits.get_flip_same, Bits.get_flip_ne _ (Ne.symm hij)]
  · by_cases hkj : j = k
    · subst hkj
      rw [Bits.get_flip_same, Bits.get_flip_ne _ hki,
          Bits.get_flip_ne _ hki, Bits.get_flip_same]
    · rw [Bits.get_flip_ne _ hkj, Bits.get_flip_ne _ hki,
          Bits.get_flip_ne _ hki, Bits.get_flip_ne _ hkj]

theorem Bits.flip_ne_self {m : Nat} (bs : Bits m) (i : Fin m) : bs.flip i ≠ bs := by
  intro h
  have hg := congrArg (fun u => u.get i) h
  rw [Bits.get_flip_same] at hg
  cases hb : bs.get i <;> simp [hb] at hg

theorem Bits.flip_inj_idx {m : Nat} (bs : Bits m) {i j : Fin m}
    (h : bs.flip i = bs.flip j) : i = j := by
  apply Classical.byContradiction
  intro hne
  have hg := congrArg (fun u => u.get i) h
  rw [Bits.get_flip_same, Bits.get_flip_ne _ (Ne.symm hne)] at hg
  cases hb : bs.get i <;> simp [hb] at hg

theorem Bits.flip2_ne_self {m : Nat} (bs : Bits m) {i j : Fin m} (hij : i ≠ j) :
    (bs.flip i).flip j ≠ bs := by
  intro h
  have h2 : bs.flip i = bs.flip j := by
    calc bs.flip i = ((bs.flip i).flip j).flip j := (Bits.flip_flip _ _).symm
      _ = bs.flip j := by rw [h]
  exact hij (Bits.flip_inj_idx bs h2)

theorem Bits.flip2_ne_flip1 {m : Nat} (bs : Bits m) {i j k : Fin m} (hij : i ≠ j) :
    (bs.flip i).flip j ≠ bs.flip k := by
  intro h
  by_cases hki : k = i
  · subst hki
    have h2 : bs.flip j = bs := by
      have h3 := congrArg (fun u => u.flip k) h
      rw [Bits.flip_comm (bs.flip k) j k, Bits.flip_flip] at h3
      exact h3
    exact Bits.flip_ne_self bs j h2
  · by_cases hkj : k = j
    · subst hkj
      have h2 : bs.flip i = bs := by
        have h3 := congrArg (fun u => u.flip k) h
        rw [Bits.flip_flip, Bits.flip_flip] at h3
        exact h3
      exact Bits.flip_ne_self bs i h2
    · have hg := congrArg (fun u => u.get k) h
      rw [Bits.get_flip_ne _ (Ne.symm hkj), Bits.get_flip_ne _ (Ne.symm hki),
          Bits.get_flip_same] at hg
      cases hb : bs.get k <;> simp [hb] at hg

theorem Bits.flip2_inj {m : Nat} (bs : Bits m) {i j p q : Fin m}
    (hij : i.val < j.val) (hpq : p.val < q.val)
    (h : (bs.flip i).flip j = (bs.flip p).flip q) : i = p ∧ j = q := by
  have hne_ij : i ≠ j := fun e => by subst e; omega
  have hi_mem : i = p ∨ i = q := by
    apply Classical.byContradiction
    intro hnot
    have hip : i ≠ p := fun e => hnot (Or.inl e)
    have hiq : i ≠ q := fun e => hnot (Or.inr e)
    have hg := congrArg (fun u => u.get i) h
    rw [Bits.get_flip_ne _ (Ne.symm hne_ij), Bits.get_flip_same,
        Bits.get_flip_ne _ (Ne.symm hiq), Bits.get_flip_ne _ (Ne.symm hip)] at hg
    cases hb : bs.get i <;> simp [hb] at hg
  have hj_mem : j = p ∨ j = q := by
    apply Classical.byContradiction
    intro hnot
    have hjp : j ≠ p := fun e => hnot (Or.inl e)
    have hjq : j ≠ q := fun e => hnot (Or.inr e)
    have hg := congrArg (fun u => u.get j) h
    rw [Bits.get_flip_same, Bits.get_flip_ne _ hne_ij, Bits.get_flip_ne _ (Ne.symm hjq),
        Bits.get_flip_ne _ (Ne.symm hjp)] at hg
    cases hb : bs.get j <;> simp [hb] at hg
  rcases hi_mem with rfl | rfl
  · rcases hj_mem with hjp | rfl
    · exact False.elim (hne_ij hjp.symm)
    · exact ⟨rfl, rfl⟩
  · rcases hj_mem with rfl | hjq
    · omega
    · exact False.elim (hne_ij hjq.symm)

theorem hammingDist_flip_right {m : Nat} (a b : Bits m) (i : Fin m) :
    hammingDist a (b.flip i) =
      if a.get i = b.get i then hammingDist a b + 1 else hammingDist a b - 1 := by
  induction a with
  | nil => exact Fin.elim0 i
  | cons x xr ih =>
    cases b with
    | cons y yr =>
      cases i with
      | mk idx hlt =>
        cases idx with
        | zero =>
          simp only [Bits.flip, Bits.set, Bits.get, hammingDist]
          cases x <;> cases y <;> simp <;> omega
        | succ k =>
          have hk : k < _ := Nat.lt_of_succ_lt_succ hlt
          have ihk := ih yr ⟨k, hk⟩
          simp only [Bits.flip, Bits.set, Bits.get, hammingDist] at ihk ⊢
          by_cases hxy : x = y
          · subst hxy; simp [ihk]
          · by_cases hget : xr.get ⟨k, hk⟩ = yr.get ⟨k, hk⟩
            · simp [hxy, hget, ihk]; omega
            · have hpos : 1 ≤ hammingDist xr yr := by
                apply Classical.byContradiction
                intro h0
                have hzero : hammingDist xr yr = 0 := by omega
                have heq := (hammingDist_eq_zero_iff xr yr).mp hzero
                rw [heq] at hget
                exact hget rfl
              simp [hxy, hget, ihk]; omega

theorem hammingDist_flip_self {m : Nat} (s : Bits m) (i : Fin m) :
    hammingDist s (s.flip i) = 1 := by
  rw [hammingDist_flip_right]
  simp [hammingDist_self]

theorem hammingDist_flip2_self {m : Nat} (s : Bits m) {i j : Fin m} (hij : i ≠ j) :
    hammingDist s ((s.flip i).flip j) = 2 := by
  rw [hammingDist_flip_right, Bits.get_flip_ne s hij]
  simp [hammingDist_flip_self]

theorem hammingDist_eq_one_exists {m : Nat} (a b : Bits m) (h : hammingDist a b = 1) :
    ∃ i : Fin m, b = a.flip i := by
  induction a with
  | nil => cases b; simp [hammingDist] at h
  | cons x xr ih =>
    cases b with
    | cons y yr =>
      simp only [hammingDist] at h
      by_cases hxy : x = y
      · subst hxy
        simp only [ite_true, Nat.zero_add] at h
        obtain ⟨i, hi⟩ := ih yr h
        refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ?_⟩
        rw [hi]; rfl
      · simp only [hxy, ite_false] at h
        have hr0 : hammingDist xr yr = 0 := by omega
        have hyr : xr = yr := (hammingDist_eq_zero_iff xr yr).mp hr0
        refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩
        rw [← hyr]
        cases x <;> cases y <;> first | exact False.elim (hxy rfl) | rfl

theorem hammingDist_eq_two_exists {m : Nat} (a b : Bits m) (h : hammingDist a b = 2) :
    ∃ i j : Fin m, i.val < j.val ∧ b = (a.flip i).flip j := by
  induction a with
  | nil => cases b; simp [hammingDist] at h
  | cons x xr ih =>
    cases b with
    | cons y yr =>
      simp only [hammingDist] at h
      by_cases hxy : x = y
      · subst hxy
        simp only [ite_true, Nat.zero_add] at h
        obtain ⟨i, j, hij, hbij⟩ := ih yr h
        refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩,
          Nat.succ_lt_succ hij, ?_⟩
        rw [hbij]; rfl
      · simp only [hxy, ite_false] at h
        have hr1 : hammingDist xr yr = 1 := by omega
        obtain ⟨j, hj⟩ := hammingDist_eq_one_exists xr yr hr1
        refine ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩,
          Nat.zero_lt_succ _, ?_⟩
        rw [hj]
        cases x <;> cases y <;> first | exact False.elim (hxy rfl) | rfl

/-- Transposition of two wire indices `a, b : Fin m`. -/
def swapFin {m : Nat} (a b i : Fin m) : Fin m :=
  if i = a then b else if i = b then a else i

theorem swapFin_invol {m : Nat} (a b i : Fin m) : swapFin a b (swapFin a b i) = i := by
  unfold swapFin
  by_cases ha : i = a
  · subst ha; by_cases hab : i = b <;> simp [hab]
  · by_cases hb : i = b
    · subst hb; simp [ha]
    · simp [ha, hb]

theorem swapFin_inj {m : Nat} (a b : Fin m) {i j : Fin m}
    (h : swapFin a b i = swapFin a b j) : i = j := by
  have h2 := congrArg (swapFin a b) h
  rw [swapFin_invol, swapFin_invol] at h2
  exact h2

/-- Bit-vector wire swap at positions `a, b : Fin m`. -/
def swapBits {m : Nat} (bs : Bits m) (a b : Fin m) : Bits m :=
  (bs.set a (bs.get b)).set b (bs.get a)

theorem swapBits_get {m : Nat} (bs : Bits m) (a b k : Fin m) :
    (swapBits bs a b).get k = bs.get (swapFin a b k) := by
  unfold swapBits swapFin
  by_cases hkb : k = b
  · subst hkb
    rw [Bits.get_set_same]
    by_cases hba : k = a
    · subst hba; simp
    · simp [hba]
  · rw [Bits.get_set_ne _ (Ne.symm hkb)]
    by_cases hka : k = a
    · subst hka; rw [Bits.get_set_same]; simp
    · rw [Bits.get_set_ne _ (Ne.symm hka)]; simp [hka, hkb]

theorem swapBits_self_of_eq {m : Nat} (bs : Bits m) (a b : Fin m)
    (heq : bs.get a = bs.get b) : swapBits bs a b = bs := by
  apply Bits.ext; intro k
  rw [swapBits_get]; unfold swapFin
  by_cases ha : k = a
  · subst ha; simp [heq]
  · by_cases hb : k = b
    · subst hb; simp [ha, heq]
    · simp [ha, hb]

theorem swapBits_flip {m : Nat} (bs : Bits m) (a b i : Fin m) :
    swapBits (bs.flip i) a b = (swapBits bs a b).flip (swapFin a b i) := by
  apply Bits.ext; intro k
  rw [swapBits_get]
  by_cases hk : swapFin a b i = k
  · subst hk
    rw [swapFin_invol, Bits.get_flip_same, Bits.get_flip_same, swapBits_get, swapFin_invol]
  · have hk' : i ≠ swapFin a b k := fun e => hk (by rw [e, swapFin_invol])
    rw [Bits.get_flip_ne _ hk', Bits.get_flip_ne _ hk, swapBits_get]

theorem hammingDist_swap {m : Nat} (s₀ bs : Bits m) (a b : Fin m)
    (heq : s₀.get a = s₀.get b) :
    hammingDist s₀ (swapBits bs a b) = hammingDist s₀ bs := by
  by_cases hab : a = b
  · subst hab
    rw [swapBits_self_of_eq bs a a rfl]
  · by_cases hba : bs.get a = bs.get b
    · rw [swapBits_self_of_eq bs a b hba]
    · have hswap_eq : swapBits bs a b = (bs.flip a).flip b := by
        apply Bits.ext; intro k
        rw [swapBits_get]; unfold swapFin
        by_cases hka : k = a
        · subst hka
          rw [Bits.get_flip_ne _ (Ne.symm hab), Bits.get_flip_same]
          cases h1 : bs.get k <;> cases h2 : bs.get b <;> simp_all
        · by_cases hkb : k = b
          · subst hkb
            rw [Bits.get_flip_same, Bits.get_flip_ne _ hab]
            cases h1 : bs.get a <;> cases h2 : bs.get k <;> simp_all
          · rw [Bits.get_flip_ne _ (Ne.symm hkb), Bits.get_flip_ne _ (Ne.symm hka)]
            simp [hka, hkb]
      rw [hswap_eq, hammingDist_flip_right, Bits.get_flip_ne _ hab, hammingDist_flip_right]
      by_cases hsa : s₀.get a = bs.get a
      · have hsb : s₀.get b ≠ bs.get b := by rw [← heq, hsa]; exact hba
        simp [hsa, hsb]
      · have hsb : s₀.get b = bs.get b := by
          cases h1 : s₀.get a <;> cases h2 : bs.get a <;> cases h3 : bs.get b <;> simp_all
        have hpos : 1 ≤ hammingDist s₀ bs := by
          apply Classical.byContradiction
          intro h0
          have hz : hammingDist s₀ bs = 0 := by omega
          have heq' := (hammingDist_eq_zero_iff s₀ bs).mp hz
          rw [heq'] at hsa; exact hsa rfl
        simp [hsa, hsb]; omega

theorem Bits.padZeros_get_anc {n a : Nat} (x : Bits n) (i : Fin (n + a)) (h : i.val < a) :
    (x.padZeros a).get i = false := by
  induction a with
  | zero => omega
  | succ a ih =>
    cases i with
    | mk idx hlt =>
      cases idx with
      | zero => rfl
      | succ k =>
        exact ih ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ (Nat.lt_of_succ_lt_succ h)

theorem Bits.padZeros_get_in {n a : Nat} (x : Bits n) (i : Fin (n + a)) (h : a ≤ i.val) :
    (x.padZeros a).get i = x.get ⟨i.val - a, by omega⟩ := by
  induction a with
  | zero => simp [Bits.padZeros]
  | succ a ih =>
    cases i with
    | mk idx hlt =>
      cases idx with
      | zero => simp at h
      | succ k =>
        have hk : a ≤ k := Nat.le_of_succ_le_succ h
        have hres := ih ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ hk
        simpa [Bits.padZeros, Bits.get, Nat.succ_sub_succ] using hres

/-! ## 2. Exact Gate-Block Semantics in `PvsBQP.evalQGates` -/

theorem evalQGates_z {m : Nat} (q : Fin m) (st : QState m) :
    evalQGates [.h q, .x q, .h q] st =
      { amp := fun bs => if bs.get q then -(2 * st.amp bs) else 2 * st.amp bs
        hadamards := st.hadamards + 2 } := by
  simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate, QState.mk.injEq]
  refine ⟨?_, trivial⟩
  funext bs
  have h1 : (bs.set q false).flip q = bs.set q true := by
    unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same]; rfl
  have h2 : (bs.set q true).flip q = bs.set q false := by
    unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same]; rfl
  simp only [Bits.get_set_same, h1, h2, Bits.set_set_same]
  cases hq : bs.get q
  · have hbs : bs.set q false = bs := by rw [← hq, Bits.set_get]
    simp [hbs]; omega
  · have hbs : bs.set q true = bs := by rw [← hq, Bits.set_get]
    simp [hbs]; omega

theorem evalQGates_cz {m : Nat} (a b : Fin m) (h : a ≠ b) (st : QState m) :
    evalQGates [.h b, .cnot a b h, .h b] st =
      { amp := fun bs => if bs.get a && bs.get b then -(2 * st.amp bs) else 2 * st.amp bs
        hadamards := st.hadamards + 2 } := by
  simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate, QState.mk.injEq]
  refine ⟨?_, trivial⟩
  funext bs
  have hga0 : (bs.set b false).get a = bs.get a := Bits.get_set_ne bs (Ne.symm h) false
  have hga1 : (bs.set b true).get a = bs.get a := Bits.get_set_ne bs (Ne.symm h) true
  have h1 : (bs.set b false).flip b = bs.set b true := by
    unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same]; rfl
  have h2 : (bs.set b true).flip b = bs.set b false := by
    unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same]; rfl
  simp only [hga0, hga1, Bits.get_set_same, h1, h2, Bits.set_set_same]
  cases ha : bs.get a <;> cases hb : bs.get b
  · have hbs : bs.set b false = bs := by rw [← hb, Bits.set_get]
    simp [hbs]; omega
  · have hbs : bs.set b true = bs := by rw [← hb, Bits.set_get]
    simp [hbs]; omega
  · have hbs : bs.set b false = bs := by rw [← hb, Bits.set_get]
    simp [hbs]; omega
  · have hbs : bs.set b true = bs := by rw [← hb, Bits.set_get]
    simp [hbs]; omega

theorem evalQGates_ccz {m : Nat} (a b c : Fin m) (h1 : a ≠ c) (h2 : b ≠ c) (st : QState m) :
    evalQGates [.h c, .toffoli a b c h1 h2, .h c] st =
      { amp := fun bs =>
          if bs.get a && bs.get b && bs.get c then -(2 * st.amp bs) else 2 * st.amp bs
        hadamards := st.hadamards + 2 } := by
  simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate, QState.mk.injEq]
  refine ⟨?_, trivial⟩
  funext bs
  have hga0 : (bs.set c false).get a = bs.get a := Bits.get_set_ne bs (Ne.symm h1) false
  have hga1 : (bs.set c true).get a = bs.get a := Bits.get_set_ne bs (Ne.symm h1) true
  have hgb0 : (bs.set c false).get b = bs.get b := Bits.get_set_ne bs (Ne.symm h2) false
  have hgb1 : (bs.set c true).get b = bs.get b := Bits.get_set_ne bs (Ne.symm h2) true
  have hf1 : (bs.set c false).flip c = bs.set c true := by
    unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same]; rfl
  have hf2 : (bs.set c true).flip c = bs.set c false := by
    unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same]; rfl
  simp only [hga0, hga1, hgb0, hgb1, Bits.get_set_same, hf1, hf2, Bits.set_set_same]
  cases hc : bs.get c with
  | false =>
    have hbs : bs.set c false = bs := by rw [← hc, Bits.set_get]
    cases ha : bs.get a <;> cases hb : bs.get b <;> (simp [hbs]; omega)
  | true =>
    have hbs : bs.set c true = bs := by rw [← hc, Bits.set_get]
    cases ha : bs.get a <;> cases hb : bs.get b <;> (simp [hbs]; omega)

theorem evalQGates_swap {m : Nat} (a b : Fin m) (h : a ≠ b) (st : QState m) :
    evalQGates [.cnot a b h, .cnot b a (Ne.symm h), .cnot a b h] st =
      { amp := fun bs => st.amp (swapBits bs a b)
        hadamards := st.hadamards } := by
  simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate, QState.mk.injEq, and_true]
  funext bs
  have hfa : ∀ u : Bits m, (u.flip b).get a = u.get a := fun u => Bits.get_flip_ne u (Ne.symm h)
  have hfb : ∀ u : Bits m, (u.flip a).get b = u.get b := fun u => Bits.get_flip_ne u h
  cases ha : bs.get a <;> cases hb : bs.get b
  · have hsw : swapBits bs a b = bs := swapBits_self_of_eq bs a b (by rw [ha, hb])
    simp [hsw]
  · have hsw : swapBits bs a b = (bs.flip a).flip b := by
      apply Bits.ext; intro k
      rw [swapBits_get]; unfold swapFin
      by_cases hka : k = a
      · subst hka; rw [Bits.get_flip_ne _ (Ne.symm h), Bits.get_flip_same]; simp [ha, hb]
      · by_cases hkb : k = b
        · subst hkb; rw [Bits.get_flip_same, Bits.get_flip_ne _ h]; simp [ha, hb, hka]
        · rw [Bits.get_flip_ne _ (Ne.symm hkb), Bits.get_flip_ne _ (Ne.symm hka)]; simp [hka, hkb]
    simp [ha, Bits.get_flip_same, hsw]
  · have hsw : swapBits bs a b = (bs.flip b).flip a := by
      apply Bits.ext; intro k
      rw [swapBits_get]; unfold swapFin
      by_cases hka : k = a
      · subst hka; rw [Bits.get_flip_same, Bits.get_flip_ne _ (Ne.symm h)]; simp [ha, hb]
      · by_cases hkb : k = b
        · subst hkb; rw [Bits.get_flip_ne _ h, Bits.get_flip_same]; simp [ha, hb, hka]
        · rw [Bits.get_flip_ne _ (Ne.symm hka), Bits.get_flip_ne _ (Ne.symm hkb)]; simp [hka, hkb]
    simp [ha, hb, hfa, Bits.get_flip_same, hsw]
  · have hsw : swapBits bs a b = bs := swapBits_self_of_eq bs a b (by rw [ha, hb])
    simp [ha, hb, hfa, Bits.get_flip_same, Bits.flip_flip, hsw]

theorem applyQGate_h_flip {m : Nat} (q : Fin m) (st : QState m) (bs : Bits m) :
    (applyQGate (.h q) st).amp bs =
      if bs.get q then st.amp (bs.flip q) - st.amp bs else st.amp bs + st.amp (bs.flip q) := by
  simp only [applyQGate]
  cases hq : bs.get q
  · have h0 : bs.set q false = bs := by rw [← hq, Bits.set_get]
    have h1 : bs.set q true = bs.flip q := by unfold Bits.flip; rw [hq]; rfl
    simp [h0, h1]
  · have h0 : bs.set q false = bs.flip q := by unfold Bits.flip; rw [hq]; rfl
    have h1 : bs.set q true = bs := by rw [← hq, Bits.set_get]
    simp [h0, h1]

/-! ## 3. Canonical Bounded-Excitation Gate Blocks (`ExcOp`) & Prefix-Free Parser -/

/-- Canonical bounded-excitation gate blocks over `m` qubits. -/
inductive ExcOp (m : Nat) where
  | z (q : Fin m)
  | cz (a b : Fin m) (h : a ≠ b)
  | ccz (a b c : Fin m) (h1 : a ≠ c) (h2 : b ≠ c)
  | swap (a b : Fin m) (h : a ≠ b)
  | h (q : Fin m)
  deriving DecidableEq

/-- Expand a canonical `ExcOp m` into raw `QGate m` gates. -/
def ExcOp.gates {m : Nat} : ExcOp m → List (QGate m)
  | .z q => [.h q, .x q, .h q]
  | .cz a b hab => [.h b, .cnot a b hab, .h b]
  | .ccz a b c h1 h2 => [.h c, .toffoli a b c h1 h2, .h c]
  | .swap a b hab => [.cnot a b hab, .cnot b a (Ne.symm hab), .cnot a b hab]
  | .h q => [.h q]

/-- Number of raw `H` gates in a canonical `ExcOp m`. -/
def ExcOp.hCount {m : Nat} : ExcOp m → Nat
  | .z _ => 2
  | .cz _ _ _ => 2
  | .ccz _ _ _ _ _ => 2
  | .swap _ _ _ => 0
  | .h _ => 1

/-- Expand a list of canonical `ExcOp m` into raw `QGate m` gates. -/
def opsGates {m : Nat} : List (ExcOp m) → List (QGate m)
  | [] => []
  | op :: rest => op.gates ++ opsGates rest

/-- Total number of raw `H` gates in `ops`. -/
def opsHCount {m : Nat} : List (ExcOp m) → Nat
  | [] => 0
  | op :: rest => op.hCount + opsHCount rest

theorem opsGates_append {m : Nat} (l1 l2 : List (ExcOp m)) :
    opsGates (l1 ++ l2) = opsGates l1 ++ opsGates l2 := by
  induction l1 with
  | nil => rfl
  | cons op rest ih => simp [opsGates, ih, List.append_assoc]

theorem opsHCount_append {m : Nat} (l1 l2 : List (ExcOp m)) :
    opsHCount (l1 ++ l2) = opsHCount l1 + opsHCount l2 := by
  induction l1 with
  | nil => simp [opsHCount]
  | cons op rest ih => simp [opsHCount, ih, Nat.add_assoc]

theorem opsHCount_le_opsGates_length {m : Nat} (ops : List (ExcOp m)) :
    opsHCount ops ≤ (opsGates ops).length := by
  induction ops with
  | nil => simp [opsHCount, opsGates]
  | cons op rest ih =>
    simp only [opsHCount, opsGates, List.length_append]
    cases op <;> simp [ExcOp.hCount, ExcOp.gates] <;> omega

theorem ops_length_le_opsGates_length {m : Nat} (ops : List (ExcOp m)) :
    ops.length ≤ (opsGates ops).length := by
  induction ops with
  | nil => simp [opsGates]
  | cons op rest ih =>
    simp only [List.length_cons, opsGates, List.length_append]
    cases op <;> simp [ExcOp.gates] <;> omega

/-- Fuel-bounded greedy prefix-free parser from raw `List (QGate m)` to `Option (List (ExcOp m))`. -/
def parseExcOpsFuel {m : Nat} : Nat → List (QGate m) → Option (List (ExcOp m))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, gs =>
    match gs with
    | .h q1 :: .x q2 :: .h q3 :: rest =>
      if q1 = q2 ∧ q2 = q3 then
        (parseExcOpsFuel fuel rest).map (ExcOp.z q1 :: ·)
      else none
    | .h b1 :: .cnot a b2 h :: .h b3 :: rest =>
      if b1 = b2 ∧ b2 = b3 then
        (parseExcOpsFuel fuel rest).map (ExcOp.cz a b2 h :: ·)
      else none
    | .h c1 :: .toffoli a b c2 h1 h2 :: .h c3 :: rest =>
      if c1 = c2 ∧ c2 = c3 then
        (parseExcOpsFuel fuel rest).map (ExcOp.ccz a b c2 h1 h2 :: ·)
      else none
    | .cnot a1 b1 h1 :: .cnot b2 a2 _ :: .cnot a3 b3 _ :: rest =>
      if a1 = a2 ∧ a2 = a3 ∧ b1 = b2 ∧ b2 = b3 then
        (parseExcOpsFuel fuel rest).map (ExcOp.swap a1 b1 h1 :: ·)
      else none
    | .h q :: rest =>
      (parseExcOpsFuel fuel rest).map (ExcOp.h q :: ·)
    | _ => none

/-- Deterministic parser from raw `QGate m` list to `Option (List (ExcOp m))`. -/
def parseExcOpsOpt {m : Nat} (gs : List (QGate m)) : Option (List (ExcOp m)) :=
  parseExcOpsFuel gs.length gs

/-- Total parser returning `[]` on non-canonical gate lists. -/
def parseExcOps {m : Nat} (gs : List (QGate m)) : List (ExcOp m) :=
  (parseExcOpsOpt gs).getD []

private theorem opsGates_head_not_x {m : Nat} (ops : List (ExcOp m)) (q : Fin m)
    (rest : List (QGate m)) : opsGates ops ≠ .x q :: rest := by
  cases ops with
  | nil => simp [opsGates]
  | cons op tl => cases op <;> simp [opsGates, ExcOp.gates]

private theorem opsGates_head_not_toffoli {m : Nat} (ops : List (ExcOp m))
    (a b c : Fin m) (h1 : a ≠ c) (h2 : b ≠ c) (rest : List (QGate m)) :
    opsGates ops ≠ .toffoli a b c h1 h2 :: rest := by
  cases ops with
  | nil => simp [opsGates]
  | cons op tl => cases op <;> simp [opsGates, ExcOp.gates]

private theorem opsGates_head_not_cnot_h {m : Nat} (ops : List (ExcOp m))
    (a b q : Fin m) (h : a ≠ b) (rest : List (QGate m)) :
    opsGates ops ≠ .cnot a b h :: .h q :: rest := by
  cases ops with
  | nil => simp [opsGates]
  | cons op tl => cases op <;> simp [opsGates, ExcOp.gates]

theorem parseExcOpsFuel_opsGates {m : Nat} (ops : List (ExcOp m)) :
    ∀ fuel, (opsGates ops).length ≤ fuel → parseExcOpsFuel fuel (opsGates ops) = some ops := by
  induction ops with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons op rest ih =>
    intro fuel hfuel
    cases fuel with
    | zero =>
      cases op <;> simp [opsGates, ExcOp.gates] at hfuel
    | succ f =>
      cases op with
      | z q =>
        simp only [opsGates, ExcOp.gates, List.cons_append, List.nil_append, List.length_cons] at hfuel ⊢
        simp only [parseExcOpsFuel, and_self, ite_true]
        rw [ih f (by omega)]; rfl
      | cz a b h =>
        simp only [opsGates, ExcOp.gates, List.cons_append, List.nil_append, List.length_cons] at hfuel ⊢
        simp only [parseExcOpsFuel, and_self, ite_true]
        rw [ih f (by omega)]; rfl
      | ccz a b c h1 h2 =>
        simp only [opsGates, ExcOp.gates, List.cons_append, List.nil_append, List.length_cons] at hfuel ⊢
        simp only [parseExcOpsFuel, and_self, ite_true]
        rw [ih f (by omega)]; rfl
      | swap a b h =>
        simp only [opsGates, ExcOp.gates, List.cons_append, List.nil_append, List.length_cons] at hfuel ⊢
        simp only [parseExcOpsFuel, and_self, ite_true]
        rw [ih f (by omega)]; rfl
      | h q =>
        simp only [opsGates, ExcOp.gates, List.cons_append, List.nil_append, List.length_cons] at hfuel ⊢
        cases hrest : opsGates rest with
        | nil =>
          have hih := ih f (by omega)
          rw [hrest] at hih
          simp only [parseExcOpsFuel] at hih ⊢
          rw [hih]; rfl
        | cons g1 tl1 =>
          cases g1 with
          | x q2 => exact False.elim (opsGates_head_not_x rest q2 tl1 hrest)
          | toffoli a b c h1 h2 => exact False.elim (opsGates_head_not_toffoli rest a b c h1 h2 tl1 hrest)
          | h q2 =>
            simp only [parseExcOpsFuel]
            have hih := ih f (by omega)
            rw [hrest] at hih
            rw [hih]; rfl
          | cnot a b h =>
            cases tl1 with
            | nil =>
              simp only [parseExcOpsFuel]
              have hih := ih f (by omega)
              rw [hrest] at hih
              rw [hih]; rfl
            | cons g2 tl2 =>
              cases g2 with
              | h q2 => exact False.elim (opsGates_head_not_cnot_h rest a b q2 h tl2 hrest)
              | x _ | cnot _ _ _ | toffoli _ _ _ _ _ =>
                simp only [parseExcOpsFuel]
                have hih := ih f (by omega)
                rw [hrest] at hih
                rw [hih]; rfl

theorem parseExcOpsOpt_opsGates {m : Nat} (ops : List (ExcOp m)) :
    parseExcOpsOpt (opsGates ops) = some ops :=
  parseExcOpsFuel_opsGates ops (opsGates ops).length (Nat.le_refl _)

theorem parseExcOps_opsGates {m : Nat} (ops : List (ExcOp m)) :
    parseExcOps (opsGates ops) = ops := by
  simp [parseExcOps, parseExcOpsOpt_opsGates]

private theorem option_map_eq_some {α β : Type} {o : Option α} {f : α → β} {b : β}
    (h : o.map f = some b) : ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => simp at h
  | some a =>
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨a, rfl, h⟩

theorem parseExcOpsFuel_sound {m : Nat} :
    ∀ fuel (gs : List (QGate m)) (ops : List (ExcOp m)),
      parseExcOpsFuel fuel gs = some ops → opsGates ops = gs := by
  intro fuel
  induction fuel with
  | zero =>
    intro gs ops h
    cases gs with
    | nil =>
      simp only [parseExcOpsFuel, Option.some.injEq] at h
      subst h; rfl
    | cons _ _ => simp [parseExcOpsFuel] at h
  | succ f ih =>
    intro gs ops h
    cases gs with
    | nil =>
      simp only [parseExcOpsFuel, Option.some.injEq] at h
      subst h; rfl
    | cons g1 tl1 =>
      cases g1 with
      | x _ => simp [parseExcOpsFuel] at h
      | toffoli _ _ _ _ _ => simp [parseExcOpsFuel] at h
      | cnot a1 b1 h1 =>
        cases tl1 with
        | nil => simp [parseExcOpsFuel] at h
        | cons g2 tl2 =>
          cases g2 with
          | cnot b2 a2 h2 =>
            cases tl2 with
            | nil => simp [parseExcOpsFuel] at h
            | cons g3 tl3 =>
              cases g3 with
              | cnot a3 b3 h3 =>
                simp only [parseExcOpsFuel] at h
                split at h
                · rename_i heq
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
                  obtain ⟨ops', hr, rfl⟩ := option_map_eq_some h
                  simp [opsGates, ExcOp.gates, ih tl3 ops' hr]
                · simp at h
              | _ => simp [parseExcOpsFuel] at h
          | _ => simp [parseExcOpsFuel] at h
      | h q1 =>
        cases tl1 with
        | nil =>
          simp only [parseExcOpsFuel] at h
          obtain ⟨ops', hr, rfl⟩ := option_map_eq_some h
          simp only [Option.some.injEq] at hr; subst hr
          rfl
        | cons g2 tl2 =>
          cases g2 with
          | x q2 =>
            cases tl2 with
            | nil =>
              simp only [parseExcOpsFuel] at h
              obtain ⟨ops', hr, rfl⟩ := option_map_eq_some h
              simp [opsGates, ExcOp.gates, ih _ ops' hr]
            | cons g3 tl3 =>
              cases g3 with
              | h q3 =>
                simp only [parseExcOpsFuel] at h
                split at h
                · rename_i heq
                  obtain ⟨rfl, rfl⟩ := heq
                  obtain ⟨ops', hr, rfl⟩ := option_map_eq_some h
                  simp [opsGates, ExcOp.gates, ih tl3 ops' hr]
                · simp at h
              | x _ | cnot _ _ _ | toffoli _ _ _ _ _ =>
                simp only [parseExcOpsFuel] at h
                obtain ⟨ops', hr, rfl⟩ := option_map_eq_some h
                simp [opsGates, ExcOp.gates, ih _ ops' hr]
          | cnot a b2 h2 =>
            cases tl2 with
            | nil =>
              simp only [parseExcOpsFuel] at h
              obtain ⟨ops', hr, rfl⟩ := option_map_eq_some h
              simp [opsGates, ExcOp.gates, ih _ ops' hr]
            | cons g3 tl3 =>
              cases g3 with
              | h b3 =>
                simp only [parseExcOpsFuel] at h
                split at h
                · rename_i heq
                  obtain ⟨rfl, rfl⟩ := heq
                  obtain ⟨ops', hr, rfl⟩ := option_map_eq_some h
                  simp [opsGates, ExcOp.gates, ih tl3 ops' hr]
                · simp at h
              | x _ | cnot _ _ _ | toffoli _ _ _ _ _ =>
                simp only [parseExcOpsFuel] at h
                obtain ⟨ops', hr, rfl⟩ := option_map_eq_some h
                simp [opsGates, ExcOp.gates, ih _ ops' hr]
          | toffoli a b c2 h1 h2 =>
            cases tl2 with
            | nil =>
              simp only [parseExcOpsFuel] at h
              obtain ⟨ops', hr, rfl⟩ := option_map_eq_some h
              simp [opsGates, ExcOp.gates, ih _ ops' hr]
            | cons g3 tl3 =>
              cases g3 with
              | h c3 =>
                simp only [parseExcOpsFuel] at h
                split at h
                · rename_i heq
                  obtain ⟨rfl, rfl⟩ := heq
                  obtain ⟨ops', hr, rfl⟩ := option_map_eq_some h
                  simp [opsGates, ExcOp.gates, ih tl3 ops' hr]
                · simp at h
              | x _ | cnot _ _ _ | toffoli _ _ _ _ _ =>
                simp only [parseExcOpsFuel] at h
                obtain ⟨ops', hr, rfl⟩ := option_map_eq_some h
                simp [opsGates, ExcOp.gates, ih _ ops' hr]
          | h q2 =>
            simp only [parseExcOpsFuel] at h
            obtain ⟨ops', hr, rfl⟩ := option_map_eq_some h
            simp [opsGates, ExcOp.gates, ih _ ops' hr]

/-! ## 4. Static Active-Mode Tracker (`ExcTrack`) & Valid Circuits -/

/-- Static tracker of which excitation modes are active inside `W₂(s₀)`. -/
inductive ExcTrack (m : Nat) where
  | empty
  | one (p : Fin m)
  | two (p q : Fin m)
  deriving DecidableEq

/-- Single-op static transition for `ExcTrack`. `anc` is `c.ancillas`. -/
def excTrackStep (anc : Nat) {m : Nat} (tr : ExcTrack m) (op : ExcOp m) : Option (ExcTrack m) :=
  match op with
  | .z _ | .cz _ _ _ | .ccz _ _ _ _ _ => some tr
  | .swap a b _ =>
    if a.val < anc ∧ b.val < anc then
      match tr with
      | .empty => some .empty
      | .one p => some (.one (swapFin a b p))
      | .two p q => some (.two (swapFin a b p) (swapFin a b q))
    else none
  | .h q =>
    match tr with
    | .empty => some (.one q)
    | .one p => if p = q then some (.one p) else some (.two p q)
    | .two p r => if q = p ∨ q = r then some (.two p r) else none

/-- Validate a sequence of `ExcOp m` starting from `tr`. -/
def excTrackRun (anc : Nat) {m : Nat} : ExcTrack m → List (ExcOp m) → Option (ExcTrack m)
  | tr, [] => some tr
  | tr, op :: rest =>
    match excTrackStep anc tr op with
    | some tr' => excTrackRun anc tr' rest
    | none => none

/-- A list of `ExcOp m` is valid for `anc` ancillas if `excTrackRun anc .empty ops` succeeds. -/
def ValidExcOps (anc : Nat) {m : Nat} (ops : List (ExcOp m)) : Prop :=
  (excTrackRun anc .empty ops).isSome = true

/-- Predicate asserting that `c : QuantumCircuit n` is a valid canonical bounded-excitation
    (`≤ 2`) subspace circuit. -/
def IsExcitationCircuit {n : Nat} (c : QuantumCircuit n) : Prop :=
  ∃ ops : List (ExcOp (n + c.ancillas)),
    c.gates = opsGates ops ∧ ValidExcOps c.ancillas ops

/-! ## 5. Exact `O(m²)` Bounded-Excitation Subspace State & Evaluator -/

/-- Exact integer statevector on the `O(m²)` Hamming-distance-`≤ 2` subspace `W₂(s₀)`.
    - `amp0`: amplitude of `|s₀⟩`;
    - `amp1 i`: amplitude of `|s₀.flip i⟩`;
    - `amp2 i j`: amplitude of `|(s₀.flip i).flip j⟩` for `i.val < j.val` (and `0` for `i.val ≥ j.val`). -/
structure ExcState (m : Nat) where
  amp0 : Int
  amp1 : Fin m → Int
  amp2 : Fin m → Fin m → Int
  hadamards : Nat

/-- Initial bounded-excitation state representing `|s₀⟩`. -/
def excInit (m : Nat) : ExcState m where
  amp0 := 1
  amp1 := fun _ => 0
  amp2 := fun _ _ => 0
  hadamards := 0

/-- Bit value of `|s₀.flip i⟩` at wire `q`. -/
def bit1 {m : Nat} (s₀ : Bits m) (i q : Fin m) : Bool :=
  xor (s₀.get q) (decide (i = q))

/-- Bit value of `|(s₀.flip i).flip j⟩` (`i ≠ j`) at wire `q`. -/
def bit2 {m : Nat} (s₀ : Bits m) (i j q : Fin m) : Bool :=
  xor (s₀.get q) (decide (i = q) || decide (j = q))

theorem bit1_eq_get {m : Nat} (s₀ : Bits m) (i q : Fin m) :
    bit1 s₀ i q = (s₀.flip i).get q := by
  unfold bit1
  by_cases h : i = q
  · subst h; rw [Bits.get_flip_same]; cases s₀.get i <;> simp
  · rw [Bits.get_flip_ne _ h]; simp [h]

theorem bit2_eq_get {m : Nat} (s₀ : Bits m) {i j : Fin m} (hij : i ≠ j) (q : Fin m) :
    bit2 s₀ i j q = ((s₀.flip i).flip j).get q := by
  unfold bit2
  by_cases hi : i = q
  · subst hi
    rw [Bits.get_flip_ne _ (Ne.symm hij), Bits.get_flip_same]
    cases s₀.get i <;> simp
  · by_cases hj : j = q
    · subst hj
      rw [Bits.get_flip_same, Bits.get_flip_ne _ hi]
      cases s₀.get j <;> simp [hi]
    · rw [Bits.get_flip_ne _ hj, Bits.get_flip_ne _ hi]
      simp [hi, hj]

/-- Lookup `amp2` on an unordered distinct pair `{i, j}`. -/
def getAmp2 {m : Nat} (st : ExcState m) (i j : Fin m) : Int :=
  if i.val < j.val then st.amp2 i j
  else if j.val < i.val then st.amp2 j i
  else 0

/-- Apply one canonical `ExcOp m` directly on the `O(m²)` bounded-excitation state. -/
def applyExcOp {m : Nat} (s₀ : Bits m) (op : ExcOp m) (st : ExcState m) : ExcState m :=
  match op with
  | .z q =>
    { amp0 := if s₀.get q then -(2 * st.amp0) else 2 * st.amp0
      amp1 := fun i => if bit1 s₀ i q then -(2 * st.amp1 i) else 2 * st.amp1 i
      amp2 := fun i j =>
        if i.val < j.val then
          if bit2 s₀ i j q then -(2 * st.amp2 i j) else 2 * st.amp2 i j
        else 0
      hadamards := st.hadamards + 2 }
  | .cz a b _ =>
    { amp0 := if s₀.get a && s₀.get b then -(2 * st.amp0) else 2 * st.amp0
      amp1 := fun i =>
        if bit1 s₀ i a && bit1 s₀ i b then -(2 * st.amp1 i) else 2 * st.amp1 i
      amp2 := fun i j =>
        if i.val < j.val then
          if bit2 s₀ i j a && bit2 s₀ i j b then -(2 * st.amp2 i j) else 2 * st.amp2 i j
        else 0
      hadamards := st.hadamards + 2 }
  | .ccz a b c _ _ =>
    { amp0 := if s₀.get a && s₀.get b && s₀.get c then -(2 * st.amp0) else 2 * st.amp0
      amp1 := fun i =>
        if bit1 s₀ i a && bit1 s₀ i b && bit1 s₀ i c then -(2 * st.amp1 i) else 2 * st.amp1 i
      amp2 := fun i j =>
        if i.val < j.val then
          if bit2 s₀ i j a && bit2 s₀ i j b && bit2 s₀ i j c then
            -(2 * st.amp2 i j)
          else 2 * st.amp2 i j
        else 0
      hadamards := st.hadamards + 2 }
  | .swap a b _ =>
    { amp0 := st.amp0
      amp1 := fun i => st.amp1 (swapFin a b i)
      amp2 := fun i j =>
        if i.val < j.val then getAmp2 st (swapFin a b i) (swapFin a b j) else 0
      hadamards := st.hadamards }
  | .h q =>
    { amp0 := if s₀.get q then st.amp1 q - st.amp0 else st.amp0 + st.amp1 q
      amp1 := fun i =>
        let partner := if i = q then st.amp0 else getAmp2 st i q
        if bit1 s₀ i q then partner - st.amp1 i else st.amp1 i + partner
      amp2 := fun i j =>
        if i.val < j.val then
          let partner := if i = q then st.amp1 j else if j = q then st.amp1 i else 0
          if bit2 s₀ i j q then partner - st.amp2 i j else st.amp2 i j + partner
        else 0
      hadamards := st.hadamards + 1 }

/-- Evaluate a list of `ExcOp m` on `ExcState m`. -/
def evalExcOps {m : Nat} (s₀ : Bits m) (ops : List (ExcOp m)) (st : ExcState m) : ExcState m :=
  ops.foldl (fun acc op => applyExcOp s₀ op acc) st

/-! ## 6. Exact Invariant & Simulation Soundness -/

/-- Exact agreement between `est : ExcState m` and `qst : QState m`, together with
    support confinement to `W₂(s₀)` and `ExcTrack` active-mode confinement. -/
def ExcInv {m : Nat} (s₀ : Bits m) (tr : ExcTrack m) (est : ExcState m) (qst : QState m) : Prop :=
  est.hadamards = qst.hadamards ∧
  est.amp0 = qst.amp s₀ ∧
  (∀ i : Fin m, est.amp1 i = qst.amp (s₀.flip i)) ∧
  (∀ i j : Fin m, i.val < j.val → est.amp2 i j = qst.amp ((s₀.flip i).flip j)) ∧
  (∀ i j : Fin m, ¬ (i.val < j.val) → est.amp2 i j = 0) ∧
  (∀ bs : Bits m, 2 < hammingDist s₀ bs → qst.amp bs = 0) ∧
  (match tr with
   | .empty =>
     (∀ i : Fin m, qst.amp (s₀.flip i) = 0) ∧
     (∀ i j : Fin m, i.val < j.val → qst.amp ((s₀.flip i).flip j) = 0)
   | .one p =>
     (∀ i : Fin m, i ≠ p → qst.amp (s₀.flip i) = 0) ∧
     (∀ i j : Fin m, i.val < j.val → qst.amp ((s₀.flip i).flip j) = 0)
   | .two p r =>
     (∀ i : Fin m, i ≠ p → i ≠ r → qst.amp (s₀.flip i) = 0) ∧
     (∀ i j : Fin m, i.val < j.val → ¬ ((i = p ∧ j = r) ∨ (i = r ∧ j = p)) →
       qst.amp ((s₀.flip i).flip j) = 0))

theorem excInv_init {m : Nat} (s₀ : Bits m) :
    ExcInv s₀ .empty (excInit m) (basisState s₀) := by
  refine ⟨rfl, by simp [excInit, basisState], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [excInit, basisState, Bits.flip_ne_self]
  · intro i j hij
    have hne : i ≠ j := fun e => by subst e; omega
    simp [excInit, basisState, Bits.flip2_ne_self s₀ hne]
  · intro i j _; rfl
  · intro bs hbs
    have hne : bs ≠ s₀ := by
      intro h; subst h; rw [hammingDist_self] at hbs; omega
    simp [basisState, hne]
  · intro i; simp [basisState, Bits.flip_ne_self]
  · intro i j hij
    have hne : i ≠ j := fun e => by subst e; omega
    simp [basisState, Bits.flip2_ne_self s₀ hne]

private theorem getAmp2_eq_qst {m : Nat} {s₀ : Bits m} {tr : ExcTrack m}
    {est : ExcState m} {qst : QState m} (hinv : ExcInv s₀ tr est qst)
    {i j : Fin m} (hij : i ≠ j) :
    getAmp2 est i j = qst.amp ((s₀.flip i).flip j) := by
  unfold getAmp2
  by_cases hlt : i.val < j.val
  · simp [hlt, hinv.2.2.2.1 i j hlt]
  · have hgt : j.val < i.val := by
      have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
      omega
    simp [hlt, hgt, hinv.2.2.2.1 j i hgt, Bits.flip_comm]

theorem applyExcOp_step {n anc : Nat} (x : Bits n)
    {tr tr' : ExcTrack (n + anc)} {op : ExcOp (n + anc)}
    {est : ExcState (n + anc)} {qst : QState (n + anc)}
    (hstep : excTrackStep anc tr op = some tr')
    (hinv : ExcInv (x.padZeros anc) tr est qst) :
    ExcInv (x.padZeros anc) tr' (applyExcOp (x.padZeros anc) op est)
      (evalQGates op.gates qst) := by
  let s₀ := x.padZeros anc
  change ExcInv s₀ tr est qst at hinv
  change ExcInv s₀ tr' (applyExcOp s₀ op est) (evalQGates op.gates qst)
  obtain ⟨hH, h0, h1, h2, h2z, hsupp, htr⟩ := hinv
  cases op with
  | z q =>
    simp only [excTrackStep, Option.some.injEq] at hstep; subst hstep
    simp only [ExcInv, ExcOp.gates, evalQGates_z, applyExcOp]
    refine ⟨by omega, by simp [h0], ?_, ?_, ?_, ?_, ?_⟩
    · intro i; simp [bit1_eq_get, h1]
    · intro i j hij
      have hne : i ≠ j := fun e => by subst e; omega
      simp [hij, bit2_eq_get s₀ hne, h2 i j hij]
    · intro i j hij; simp [hij]
    · intro bs hbs; simp [hsupp bs hbs]
    · cases tr with
      | empty =>
        exact ⟨fun i => by simp [htr.1 i], fun i j hij => by simp [htr.2 i j hij]⟩
      | one p =>
        exact ⟨fun i hi => by simp [htr.1 i hi], fun i j hij => by simp [htr.2 i j hij]⟩
      | two p r =>
        exact ⟨fun i hip hir => by simp [htr.1 i hip hir],
               fun i j hij hnot => by simp [htr.2 i j hij hnot]⟩
  | cz a b hab =>
    simp only [excTrackStep, Option.some.injEq] at hstep; subst hstep
    simp only [ExcInv, ExcOp.gates, evalQGates_cz, applyExcOp]
    refine ⟨by omega, by simp [h0], ?_, ?_, ?_, ?_, ?_⟩
    · intro i; simp [bit1_eq_get, h1]
    · intro i j hij
      have hne : i ≠ j := fun e => by subst e; omega
      simp [hij, bit2_eq_get s₀ hne, h2 i j hij]
    · intro i j hij; simp [hij]
    · intro bs hbs; simp [hsupp bs hbs]
    · cases tr with
      | empty =>
        exact ⟨fun i => by simp [htr.1 i], fun i j hij => by simp [htr.2 i j hij]⟩
      | one p =>
        exact ⟨fun i hi => by simp [htr.1 i hi], fun i j hij => by simp [htr.2 i j hij]⟩
      | two p r =>
        exact ⟨fun i hip hir => by simp [htr.1 i hip hir],
               fun i j hij hnot => by simp [htr.2 i j hij hnot]⟩
  | ccz a b c h1c h2c =>
    simp only [excTrackStep, Option.some.injEq] at hstep; subst hstep
    simp only [ExcInv, ExcOp.gates, evalQGates_ccz, applyExcOp]
    refine ⟨by omega, by simp [h0], ?_, ?_, ?_, ?_, ?_⟩
    · intro i; simp [bit1_eq_get, h1]
    · intro i j hij
      have hne : i ≠ j := fun e => by subst e; omega
      simp [hij, bit2_eq_get s₀ hne, h2 i j hij]
    · intro i j hij; simp [hij]
    · intro bs hbs; simp [hsupp bs hbs]
    · cases tr with
      | empty =>
        exact ⟨fun i => by simp [htr.1 i], fun i j hij => by simp [htr.2 i j hij]⟩
      | one p =>
        exact ⟨fun i hi => by simp [htr.1 i hi], fun i j hij => by simp [htr.2 i j hij]⟩
      | two p r =>
        exact ⟨fun i hip hir => by simp [htr.1 i hip hir],
               fun i j hij hnot => by simp [htr.2 i j hij hnot]⟩
  | swap a b hab =>
    simp only [excTrackStep] at hstep
    split at hstep
    · rename_i hanc
      have hsEq : s₀.get a = s₀.get b := by
        rw [Bits.padZeros_get_anc x a hanc.1, Bits.padZeros_get_anc x b hanc.2]
      have hsSwap : swapBits s₀ a b = s₀ := swapBits_self_of_eq s₀ a b hsEq
      have hinv_full : ExcInv s₀ tr est qst := ⟨hH, h0, h1, h2, h2z, hsupp, htr⟩
      simp only [ExcInv, ExcOp.gates, evalQGates_swap, applyExcOp]
      have hswap1 : ∀ i, swapBits (s₀.flip i) a b = s₀.flip (swapFin a b i) := fun i => by
        rw [swapBits_flip, hsSwap]
      have hswap2 : ∀ i j, swapBits ((s₀.flip i).flip j) a b =
          (s₀.flip (swapFin a b i)).flip (swapFin a b j) := fun i j => by
        rw [swapBits_flip, swapBits_flip, hsSwap]
      refine ⟨hH, by rw [hsSwap, h0], ?_, ?_, ?_, ?_, ?_⟩
      · intro i; rw [hswap1, h1]
      · intro i j hij
        have hne : i ≠ j := fun e => by subst e; omega
        have hne' : swapFin a b i ≠ swapFin a b j := fun e => hne (swapFin_inj a b e)
        simp only [hij, ite_true]
        rw [hswap2, getAmp2_eq_qst hinv_full hne']
      · intro i j hij; simp [hij]
      · intro bs hbs
        apply hsupp (swapBits bs a b)
        rw [hammingDist_swap s₀ bs a b hsEq]
        exact hbs
      · cases tr with
        | empty =>
          simp only [Option.some.injEq] at hstep; subst hstep
          refine ⟨fun i => by rw [hswap1]; exact htr.1 _, fun i j hij => ?_⟩
          rw [hswap2]
          have hne : swapFin a b i ≠ swapFin a b j := fun e => by
            have := swapFin_inj a b e; subst this; omega
          by_cases hlt : (swapFin a b i).val < (swapFin a b j).val
          · exact htr.2 _ _ hlt
          · have hgt : (swapFin a b j).val < (swapFin a b i).val := by
              have : (swapFin a b i).val ≠ (swapFin a b j).val := fun e => hne (Fin.ext e)
              omega
            rw [Bits.flip_comm]; exact htr.2 _ _ hgt
        | one p =>
          simp only [Option.some.injEq] at hstep; subst hstep
          refine ⟨fun i hi => ?_, fun i j hij => ?_⟩
          · rw [hswap1]
            apply htr.1
            intro heq
            apply hi
            have := congrArg (swapFin a b) heq
            rw [swapFin_invol] at this; exact this
          · rw [hswap2]
            have hne : swapFin a b i ≠ swapFin a b j := fun e => by
              have := swapFin_inj a b e; subst this; omega
            by_cases hlt : (swapFin a b i).val < (swapFin a b j).val
            · exact htr.2 _ _ hlt
            · have hgt : (swapFin a b j).val < (swapFin a b i).val := by
                have : (swapFin a b i).val ≠ (swapFin a b j).val := fun e => hne (Fin.ext e)
                omega
              rw [Bits.flip_comm]; exact htr.2 _ _ hgt
        | two p r =>
          simp only [Option.some.injEq] at hstep; subst hstep
          refine ⟨fun i hip hir => ?_, fun i j hij hnot => ?_⟩
          · rw [hswap1]
            apply htr.1
            · intro e; apply hip; have := congrArg (swapFin a b) e; rw [swapFin_invol] at this; exact this
            · intro e; apply hir; have := congrArg (swapFin a b) e; rw [swapFin_invol] at this; exact this
          · rw [hswap2]
            have hne : swapFin a b i ≠ swapFin a b j := fun e => by
              have := swapFin_inj a b e; subst this; omega
            have hnot' : ¬ ((swapFin a b i = p ∧ swapFin a b j = r) ∨
                            (swapFin a b i = r ∧ swapFin a b j = p)) := by
              intro hor; apply hnot
              rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · left
                have e1' := congrArg (swapFin a b) e1; rw [swapFin_invol] at e1'
                have e2' := congrArg (swapFin a b) e2; rw [swapFin_invol] at e2'
                exact ⟨e1', e2'⟩
              · right
                have e1' := congrArg (swapFin a b) e1; rw [swapFin_invol] at e1'
                have e2' := congrArg (swapFin a b) e2; rw [swapFin_invol] at e2'
                exact ⟨e1', e2'⟩
            by_cases hlt : (swapFin a b i).val < (swapFin a b j).val
            · exact htr.2 _ _ hlt hnot'
            · have hgt : (swapFin a b j).val < (swapFin a b i).val := by
                have : (swapFin a b i).val ≠ (swapFin a b j).val := fun e => hne (Fin.ext e)
                omega
              rw [Bits.flip_comm]
              apply htr.2 _ _ hgt
              intro hor; apply hnot'
              rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · exact Or.inr ⟨e2, e1⟩
              · exact Or.inl ⟨e2, e1⟩
    · simp at hstep
  | h q =>
    have hinv_full : ExcInv s₀ tr est qst := ⟨hH, h0, h1, h2, h2z, hsupp, htr⟩
    have hzero2 : ∀ i j : Fin (n + anc), i.val < j.val → i ≠ q → j ≠ q →
        qst.amp ((s₀.flip i).flip j) = 0 := by
      intro i j hij hiq hjq
      cases tr with
      | empty => exact htr.2 i j hij
      | one p => exact htr.2 i j hij
      | two p r =>
        simp only [excTrackStep] at hstep
        split at hstep
        · rename_i hqr
          apply htr.2 i j hij
          intro hor
          rcases hqr with rfl | rfl
          · rcases hor with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact hiq rfl
            · exact hjq rfl
          · rcases hor with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact hjq rfl
            · exact hiq rfl
        · simp at hstep
    simp only [ExcInv, ExcOp.gates, evalQGates, List.foldl_cons, List.foldl_nil, applyExcOp]
    refine ⟨by simp [applyQGate, hH], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [applyQGate_h_flip, h0, h1 q]
    · intro i
      rw [applyQGate_h_flip, ← bit1_eq_get, h1 i]
      by_cases hiq : i = q
      · subst hiq; simp [Bits.flip_flip, h0]
      · simp [hiq, getAmp2_eq_qst hinv_full hiq]
    · intro i j hij
      have hne : i ≠ j := fun e => by subst e; omega
      simp only [hij, ite_true]
      rw [applyQGate_h_flip, ← bit2_eq_get s₀ hne, h2 i j hij]
      by_cases hiq : i = q
      · subst hiq
        have hfl : ((s₀.flip i).flip j).flip i = s₀.flip j := by
          rw [Bits.flip_comm (s₀.flip i) j i, Bits.flip_flip]
        simp [hfl, h1 j]
      · by_cases hjq : j = q
        · subst hjq
          have hfl : ((s₀.flip i).flip j).flip j = s₀.flip i := Bits.flip_flip _ _
          simp [hiq, hfl, h1 i]
        · have hd3 : 2 < hammingDist s₀ (((s₀.flip i).flip j).flip q) := by
            rw [hammingDist_flip_right, Bits.get_flip_ne _ hjq, Bits.get_flip_ne _ hiq]
            simp [hammingDist_flip2_self s₀ hne]
          simp [hiq, hjq, hsupp _ hd3]
    · intro i j hij; simp [hij]
    · intro bs hbs
      rw [applyQGate_h_flip]
      have hz1 : qst.amp bs = 0 := hsupp bs hbs
      have hz2 : qst.amp (bs.flip q) = 0 := by
        by_cases hd : 2 < hammingDist s₀ (bs.flip q)
        · exact hsupp _ hd
        · have hd2 : hammingDist s₀ (bs.flip q) = 2 := by
            rw [hammingDist_flip_right] at hd ⊢
            by_cases hget : s₀.get q = bs.get q <;> simp [hget] at hd ⊢ <;> omega
          obtain ⟨i, j, hij, hbij⟩ := hammingDist_eq_two_exists s₀ (bs.flip q) hd2
          have hiq : i ≠ q := by
            intro heq; subst heq
            have hfl : bs = s₀.flip j := by
              have h3 := congrArg (fun u => u.flip i) hbij
              rw [Bits.flip_flip, Bits.flip_comm (s₀.flip i) j i, Bits.flip_flip] at h3
              exact h3
            rw [hfl, hammingDist_flip_self] at hbs; omega
          have hjq : j ≠ q := by
            intro heq; subst heq
            have hfl : bs = s₀.flip i := by
              have h3 := congrArg (fun u => u.flip j) hbij
              rw [Bits.flip_flip, Bits.flip_flip] at h3
              exact h3
            rw [hfl, hammingDist_flip_self] at hbs; omega
          rw [hbij]; exact hzero2 i j hij hiq hjq
      simp [hz1, hz2]
    · cases tr with
      | empty =>
        simp only [excTrackStep, Option.some.injEq] at hstep; subst hstep
        refine ⟨fun i hiq => ?_, fun i j hij => ?_⟩
        · rw [applyQGate_h_flip]
          have hz1 := htr.1 i
          have hz2 : qst.amp ((s₀.flip i).flip q) = 0 := by
            by_cases hlt : i.val < q.val
            · exact htr.2 i q hlt
            · have hgt : q.val < i.val := by
                have : i.val ≠ q.val := fun e => hiq (Fin.ext e); omega
              rw [Bits.flip_comm]; exact htr.2 q i hgt
          simp [hz1, hz2]
        · rw [applyQGate_h_flip]
          have hz1 := htr.2 i j hij
          have hz2 : qst.amp (((s₀.flip i).flip j).flip q) = 0 := by
            by_cases hiq : i = q
            · subst hiq
              rw [Bits.flip_comm (s₀.flip i) j i, Bits.flip_flip]; exact htr.1 j
            · by_cases hjq : j = q
              · subst hjq; rw [Bits.flip_flip]; exact htr.1 i
              · apply hsupp
                have hne : i ≠ j := fun e => by subst e; omega
                rw [hammingDist_flip_right, Bits.get_flip_ne _ hjq, Bits.get_flip_ne _ hiq]
                simp [hammingDist_flip2_self s₀ hne]
          simp [hz1, hz2]
      | one p =>
        simp only [excTrackStep] at hstep
        split at hstep
        · rename_i hpq; subst hpq
          simp only [Option.some.injEq] at hstep; subst hstep
          refine ⟨fun i hip => ?_, fun i j hij => ?_⟩
          · rw [applyQGate_h_flip]
            have hz1 := htr.1 i hip
            have hz2 : qst.amp ((s₀.flip i).flip p) = 0 := by
              by_cases hlt : i.val < p.val
              · exact htr.2 i p hlt
              · have hgt : p.val < i.val := by
                  have : i.val ≠ p.val := fun e => hip (Fin.ext e); omega
                rw [Bits.flip_comm]; exact htr.2 p i hgt
            simp [hz1, hz2]
          · rw [applyQGate_h_flip]
            have hz1 := htr.2 i j hij
            have hz2 : qst.amp (((s₀.flip i).flip j).flip p) = 0 := by
              have hne : i ≠ j := fun e => by subst e; omega
              by_cases hip : i = p
              · subst hip
                rw [Bits.flip_comm (s₀.flip i) j i, Bits.flip_flip]
                exact htr.1 j (Ne.symm hne)
              · by_cases hjp : j = p
                · subst hjp; rw [Bits.flip_flip]; exact htr.1 i hne
                · apply hsupp
                  rw [hammingDist_flip_right, Bits.get_flip_ne _ hjp, Bits.get_flip_ne _ hip]
                  simp [hammingDist_flip2_self s₀ hne]
            simp [hz1, hz2]
        · rename_i hpq
          simp only [Option.some.injEq] at hstep; subst hstep
          refine ⟨fun i hip hiq => ?_, fun i j hij hnot => ?_⟩
          · rw [applyQGate_h_flip]
            have hz1 := htr.1 i hip
            have hz2 : qst.amp ((s₀.flip i).flip q) = 0 := by
              by_cases hlt : i.val < q.val
              · exact htr.2 i q hlt
              · have hgt : q.val < i.val := by
                  have : i.val ≠ q.val := fun e => hiq (Fin.ext e); omega
                rw [Bits.flip_comm]; exact htr.2 q i hgt
            simp [hz1, hz2]
          · rw [applyQGate_h_flip]
            have hz1 := htr.2 i j hij
            have hz2 : qst.amp (((s₀.flip i).flip j).flip q) = 0 := by
              have hne : i ≠ j := fun e => by subst e; omega
              by_cases hiq : i = q
              · subst hiq
                rw [Bits.flip_comm (s₀.flip i) j i, Bits.flip_flip]
                exact htr.1 j (fun e => hnot (Or.inr ⟨rfl, e⟩))
              · by_cases hjq : j = q
                · subst hjq
                  rw [Bits.flip_flip]
                  exact htr.1 i (fun e => hnot (Or.inl ⟨e, rfl⟩))
                · apply hsupp
                  rw [hammingDist_flip_right, Bits.get_flip_ne _ hjq, Bits.get_flip_ne _ hiq]
                  simp [hammingDist_flip2_self s₀ hne]
            simp [hz1, hz2]
      | two p r =>
        simp only [excTrackStep] at hstep
        split at hstep
        · rename_i hqr
          simp only [Option.some.injEq] at hstep; subst hstep
          refine ⟨fun i hip hir => ?_, fun i j hij hnot => ?_⟩
          · rw [applyQGate_h_flip]
            have hz1 := htr.1 i hip hir
            have hiq : i ≠ q := by rcases hqr with rfl | rfl; exact hip; exact hir
            have hz2 : qst.amp ((s₀.flip i).flip q) = 0 := by
              have hnot' : ¬ ((i = p ∧ q = r) ∨ (i = r ∧ q = p)) := by
                intro hor; rcases hor with ⟨e, _⟩ | ⟨e, _⟩
                · exact hip e
                · exact hir e
              by_cases hlt : i.val < q.val
              · exact htr.2 i q hlt hnot'
              · have hgt : q.val < i.val := by
                  have : i.val ≠ q.val := fun e => hiq (Fin.ext e); omega
                rw [Bits.flip_comm]
                apply htr.2 q i hgt
                intro hor; apply hnot'
                rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
                · exact Or.inr ⟨e2, e1⟩
                · exact Or.inl ⟨e2, e1⟩
            simp [hz1, hz2]
          · rw [applyQGate_h_flip]
            have hz1 := htr.2 i j hij hnot
            have hz2 : qst.amp (((s₀.flip i).flip j).flip q) = 0 := by
              have hne : i ≠ j := fun e => by subst e; omega
              by_cases hiq : i = q
              · subst hiq
                rw [Bits.flip_comm (s₀.flip i) j i, Bits.flip_flip]
                rcases hqr with rfl | rfl
                · apply htr.1 j (Ne.symm hne) (fun e => hnot (Or.inl ⟨rfl, e⟩))
                · apply htr.1 j (fun e => hnot (Or.inr ⟨rfl, e⟩)) (Ne.symm hne)
              · by_cases hjq : j = q
                · subst hjq
                  rw [Bits.flip_flip]
                  rcases hqr with rfl | rfl
                  · apply htr.1 i hne (fun e => hnot (Or.inr ⟨e, rfl⟩))
                  · apply htr.1 i (fun e => hnot (Or.inl ⟨e, rfl⟩)) hne
                · apply hsupp
                  rw [hammingDist_flip_right, Bits.get_flip_ne _ hjq, Bits.get_flip_ne _ hiq]
                  simp [hammingDist_flip2_self s₀ hne]
            simp [hz1, hz2]
        · simp at hstep

theorem evalExcOps_correct {n anc : Nat} (x : Bits n) (ops : List (ExcOp (n + anc)))
    {tr tr' : ExcTrack (n + anc)}
    {est : ExcState (n + anc)} {qst : QState (n + anc)}
    (hrun : excTrackRun anc tr ops = some tr')
    (hinv : ExcInv (x.padZeros anc) tr est qst) :
    ExcInv (x.padZeros anc) tr' (evalExcOps (x.padZeros anc) ops est)
      (evalQGates (opsGates ops) qst) := by
  induction ops generalizing tr est qst with
  | nil =>
    simp only [excTrackRun, Option.some.injEq] at hrun; subst hrun
    exact hinv
  | cons op rest ih =>
    simp only [excTrackRun] at hrun
    cases hst : excTrackStep anc tr op with
    | none => simp [hst] at hrun
    | some tr1 =>
      simp only [hst] at hrun
      simp only [evalExcOps, List.foldl_cons, opsGates]
      have hfold : evalQGates (op.gates ++ opsGates rest) qst =
          evalQGates (opsGates rest) (evalQGates op.gates qst) := by
        simp [evalQGates, List.foldl_append]
      rw [hfold]
      exact ih hrun (applyExcOp_step x hst hinv)

/-! ## 7. Exact `O(m²)` Acceptance Weight & Magnitude Bounds -/

/-- Exact `O(m²)` acceptance weight computed directly from `ExcState m`. -/
def excAcceptWeight {m : Nat} (s₀ : Bits m) (out : Fin m) (st : ExcState m) : Nat :=
  (if s₀.get out then st.amp0.natAbs ^ 2 else 0) +
  (List.finRange m).foldl
    (fun acc i => acc + if bit1 s₀ i out then (st.amp1 i).natAbs ^ 2 else 0) 0 +
  (List.finRange m).foldl
    (fun acc i =>
      (List.finRange m).foldl
        (fun acc2 j =>
          acc2 + if i.val < j.val ∧ bit2 s₀ i j out then (st.amp2 i j).natAbs ^ 2 else 0)
        acc) 0

private theorem sumOver_add {m : Nat} (f g : Bits m → Nat) :
    sumOver m (fun bs => f bs + g bs) = sumOver m f + sumOver m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOver, ih]
    omega

private theorem sumOver_congr {m : Nat} {f g : Bits m → Nat} (h : ∀ bs, f bs = g bs) :
    sumOver m f = sumOver m g := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
    simp only [sumOver]
    rw [ih (fun bs => h (.cons false bs)), ih (fun bs => h (.cons true bs))]

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a r ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

private theorem sumOver_foldl {α : Type} {m : Nat} (l : List α) (F : α → Bits m → Nat) :
    sumOver m (fun bs => l.foldl (fun acc x => acc + F x bs) 0) =
      l.foldl (fun acc x => acc + sumOver m (F x)) 0 := by
  induction l with
  | nil => simp [sumOver_zero]
  | cons a r ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    have h1 : (fun bs => r.foldl (fun acc x => acc + F x bs) (F a bs)) =
        (fun bs => F a bs + r.foldl (fun acc x => acc + F x bs) 0) := by
      funext bs; exact foldl_add_shift r (fun x => F x bs) (F a bs)
    rw [h1, sumOver_add, ih, foldl_add_shift r (fun x => sumOver m (F x)) (sumOver m (F a))]

private theorem foldl_ite_unique {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (P : α → Prop) [DecidablePred P] [Decidable (∃ a, P a)] (v : Nat) :
    (∀ a, P a → a ∈ l) →
    (∀ a b, P a → P b → a = b) →
    l.foldl (fun acc x => acc + if P x then v else 0) 0 =
      if ∃ a, P a then v else 0 := by
  intro hmem huniq
  by_cases hex : ∃ a, P a
  · obtain ⟨a, ha⟩ := hex
    simp only [show ∃ a, P a from ⟨a, ha⟩, ite_true]
    have hamem : a ∈ l := hmem a ha
    clear hmem
    induction l with
    | nil => cases hamem
    | cons x r ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift]
      have hnd' := List.nodup_cons.mp hnd
      by_cases hxa : x = a
      · subst hxa
        simp only [ha, ite_true]
        have hzero : r.foldl (fun acc y => acc + if P y then v else 0) 0 = 0 := by
          have hnx : x ∉ r := hnd'.1
          clear ih hnd hnd' hamem
          induction r with
          | nil => rfl
          | cons y yr ihy =>
            simp only [List.foldl_cons, Nat.zero_add]
            have hny : ¬ P y := fun hpy => hnx (by rw [huniq y x hpy ha]; exact List.mem_cons_self ..)
            simp only [hny, ite_false]
            exact ihy (fun hmemx => hnx (List.mem_cons_of_mem y hmemx))
        rw [hzero]; omega
      · have hnx : ¬ P x := fun hpx => hxa (huniq x a hpx ha)
        simp only [hnx, ite_false, Nat.zero_add]
        have har : a ∈ r := by
          rcases List.mem_cons.mp hamem with rfl | hr
          · exact False.elim (hxa rfl)
          · exact hr
        exact ih hnd'.2 har
  · simp only [hex, ite_false]
    clear hmem huniq hnd
    induction l with
    | nil => rfl
    | cons x r ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      have hnx : ¬ P x := fun hpx => hex ⟨x, hpx⟩
      simp only [hnx, ite_false]
      exact ih

theorem excAcceptWeight_eq {m : Nat} (s₀ : Bits m) (out : Fin m)
    {tr : ExcTrack m} {est : ExcState m} {qst : QState m}
    (hinv : ExcInv s₀ tr est qst) :
    excAcceptWeight s₀ out est = acceptWeight qst out := by
  obtain ⟨_, h0, h1, h2, _, hsupp, _⟩ := hinv
  let f : Bits m → Nat := fun bs => if bs.get out then (qst.amp bs).natAbs ^ 2 else 0
  have hpoint : ∀ bs : Bits m,
      f bs =
        (if bs = s₀ then f s₀ else 0) +
        (List.finRange m).foldl (fun acc i => acc + if bs = s₀.flip i then f (s₀.flip i) else 0) 0 +
        (List.finRange m).foldl (fun acc i =>
          acc + (List.finRange m).foldl (fun acc2 j =>
            acc2 + if i.val < j.val ∧ bs = (s₀.flip i).flip j then f ((s₀.flip i).flip j) else 0) 0) 0 := by
    intro bs
    have h1eq : (List.finRange m).foldl (fun acc i => acc + if bs = s₀.flip i then f (s₀.flip i) else 0) 0 =
        if ∃ i, bs = s₀.flip i then f bs else 0 := by
      have hcongr : (List.finRange m).foldl (fun acc i => acc + if bs = s₀.flip i then f (s₀.flip i) else 0) 0 =
          (List.finRange m).foldl (fun acc i => acc + if bs = s₀.flip i then f bs else 0) 0 := by
        congr 1; funext acc i; split <;> rename_i heq
        · rw [heq]
        · rfl
      rw [hcongr]
      exact foldl_ite_unique (List.finRange m) (List.nodup_finRange m)
        (fun i => bs = s₀.flip i) (f bs)
        (fun i _ => List.mem_finRange i)
        (fun i j hi hj => Bits.flip_inj_idx s₀ (hi.symm.trans hj))
    have h2eq : (List.finRange m).foldl (fun acc i =>
          acc + (List.finRange m).foldl (fun acc2 j =>
            acc2 + if i.val < j.val ∧ bs = (s₀.flip i).flip j then f ((s₀.flip i).flip j) else 0) 0) 0 =
        if ∃ i j : Fin m, i.val < j.val ∧ bs = (s₀.flip i).flip j then f bs else 0 := by
      have hinner : ∀ i : Fin m,
          (List.finRange m).foldl (fun acc2 j =>
            acc2 + if i.val < j.val ∧ bs = (s₀.flip i).flip j then f ((s₀.flip i).flip j) else 0) 0 =
          if ∃ j : Fin m, i.val < j.val ∧ bs = (s₀.flip i).flip j then f bs else 0 := by
        intro i
        have hc : (List.finRange m).foldl (fun acc2 j =>
              acc2 + if i.val < j.val ∧ bs = (s₀.flip i).flip j then f ((s₀.flip i).flip j) else 0) 0 =
            (List.finRange m).foldl (fun acc2 j =>
              acc2 + if i.val < j.val ∧ bs = (s₀.flip i).flip j then f bs else 0) 0 := by
          congr 1; funext acc2 j; split <;> rename_i heq
          · rw [heq.2]
          · rfl
        rw [hc]
        exact foldl_ite_unique (List.finRange m) (List.nodup_finRange m)
          (fun j => i.val < j.val ∧ bs = (s₀.flip i).flip j) (f bs)
          (fun j _ => List.mem_finRange j)
          (fun j1 j2 h1' h2' => (Bits.flip2_inj s₀ h1'.1 h2'.1 (h1'.2.symm.trans h2'.2)).2)
      have houter : (List.finRange m).foldl (fun acc i =>
            acc + (List.finRange m).foldl (fun acc2 j =>
              acc2 + if i.val < j.val ∧ bs = (s₀.flip i).flip j then f ((s₀.flip i).flip j) else 0) 0) 0 =
          (List.finRange m).foldl (fun acc i =>
            acc + if ∃ j : Fin m, i.val < j.val ∧ bs = (s₀.flip i).flip j then f bs else 0) 0 := by
        congr 1; funext acc i; rw [hinner i]
      rw [houter]
      exact foldl_ite_unique (List.finRange m) (List.nodup_finRange m)
        (fun i => ∃ j : Fin m, i.val < j.val ∧ bs = (s₀.flip i).flip j) (f bs)
        (fun i _ => List.mem_finRange i)
        (fun i1 i2 ⟨j1, hj1, he1⟩ ⟨j2, hj2, he2⟩ =>
          (Bits.flip2_inj s₀ hj1 hj2 (he1.symm.trans he2)).1)
    rw [h1eq, h2eq]
    cases hd : hammingDist s₀ bs with
    | zero =>
      have hbs : bs = s₀ := ((hammingDist_eq_zero_iff s₀ bs).mp hd).symm
      rw [hbs]
      have hn1 : ¬ ∃ i : Fin m, s₀ = s₀.flip i := fun ⟨i, hi⟩ => Bits.flip_ne_self s₀ i hi.symm
      have hn2 : ¬ ∃ i j : Fin m, i.val < j.val ∧ s₀ = (s₀.flip i).flip j :=
        fun ⟨i, j, hij, h⟩ => Bits.flip2_ne_self s₀ (fun e => by subst e; omega) (Eq.symm h)
      simp [hn1, hn2]
    | succ d1 =>
      cases d1 with
      | zero =>
        obtain ⟨i, rfl⟩ := hammingDist_eq_one_exists s₀ bs hd
        have hn0 : s₀.flip i ≠ s₀ := Bits.flip_ne_self s₀ i
        have hex1 : ∃ k : Fin m, s₀.flip i = s₀.flip k := ⟨i, rfl⟩
        have hn2 : ¬ ∃ p q : Fin m, p.val < q.val ∧ s₀.flip i = (s₀.flip p).flip q :=
          fun ⟨p, q, hpq, h⟩ => Bits.flip2_ne_flip1 s₀ (fun e => by subst e; omega) (Eq.symm h)
        simp [hn0, hex1, hn2]
      | succ d2 =>
        cases d2 with
        | zero =>
          obtain ⟨i, j, hij, rfl⟩ := hammingDist_eq_two_exists s₀ bs hd
          have hne : i ≠ j := fun e => by subst e; omega
          have hn0 : (s₀.flip i).flip j ≠ s₀ := Bits.flip2_ne_self s₀ hne
          have hn1 : ¬ ∃ k : Fin m, (s₀.flip i).flip j = s₀.flip k :=
            fun ⟨k, hk⟩ => Bits.flip2_ne_flip1 s₀ hne hk
          have hex2 : ∃ p q : Fin m, p.val < q.val ∧ (s₀.flip i).flip j = (s₀.flip p).flip q :=
            ⟨i, j, hij, rfl⟩
          simp [hn0, hn1, hex2]
        | succ _ =>
          have hgt : 2 < hammingDist s₀ bs := by omega
          have hfz : f bs = 0 := by simp [f, hsupp bs hgt]
          have hn0 : bs ≠ s₀ := fun e => by subst e; rw [hammingDist_self] at hgt; omega
          have hn1 : ¬ ∃ i : Fin m, bs = s₀.flip i := fun ⟨i, hi⟩ => by
            subst hi; rw [hammingDist_flip_self] at hgt; omega
          have hn2 : ¬ ∃ i j : Fin m, i.val < j.val ∧ bs = (s₀.flip i).flip j :=
            fun ⟨i, j, hij, h⟩ => by
              subst h
              rw [hammingDist_flip2_self s₀ (fun e => by subst e; omega)] at hgt; omega
          simp [hfz, hn0, hn1, hn2]
  have hsum : acceptWeight qst out =
      f s₀ +
      (List.finRange m).foldl (fun acc i => acc + f (s₀.flip i)) 0 +
      (List.finRange m).foldl (fun acc i =>
        acc + (List.finRange m).foldl (fun acc2 j =>
          acc2 + if i.val < j.val then f ((s₀.flip i).flip j) else 0) 0) 0 := by
    unfold acceptWeight
    rw [sumOver_congr hpoint, sumOver_add, sumOver_add, sumOver_ite_eq]
    rw [sumOver_foldl]
    have hfold1 : (List.finRange m).foldl (fun acc i =>
          acc + sumOver m (fun bs => if bs = s₀.flip i then f (s₀.flip i) else 0)) 0 =
        (List.finRange m).foldl (fun acc i => acc + f (s₀.flip i)) 0 := by
      congr 1; funext acc i; rw [sumOver_ite_eq]
    rw [hfold1, sumOver_foldl]
    have hfold2 : (List.finRange m).foldl (fun acc i =>
          acc + sumOver m (fun bs => (List.finRange m).foldl (fun acc2 j =>
            acc2 + if i.val < j.val ∧ bs = (s₀.flip i).flip j then f ((s₀.flip i).flip j) else 0) 0)) 0 =
        (List.finRange m).foldl (fun acc i =>
          acc + (List.finRange m).foldl (fun acc2 j =>
            acc2 + if i.val < j.val then f ((s₀.flip i).flip j) else 0) 0) 0 := by
      congr 1; funext acc i; congr 1
      rw [sumOver_foldl]
      congr 1; funext acc2 j; congr 1
      by_cases hij : i.val < j.val
      · simp [hij, sumOver_ite_eq]
      · simp [hij, sumOver_zero]
    rw [hfold2]
  rw [hsum]
  unfold excAcceptWeight
  have heq0 : (if s₀.get out then est.amp0.natAbs ^ 2 else 0) = f s₀ := by
    simp [f, h0]
  have heq1 : (List.finRange m).foldl
        (fun acc i => acc + if bit1 s₀ i out then (est.amp1 i).natAbs ^ 2 else 0) 0 =
      (List.finRange m).foldl (fun acc i => acc + f (s₀.flip i)) 0 := by
    congr 1; funext acc i; simp [f, bit1_eq_get, h1 i]
  have heq2 : (List.finRange m).foldl
        (fun acc i =>
          (List.finRange m).foldl
            (fun acc2 j =>
              acc2 + if i.val < j.val ∧ bit2 s₀ i j out then (est.amp2 i j).natAbs ^ 2 else 0)
            acc) 0 =
      (List.finRange m).foldl (fun acc i =>
        acc + (List.finRange m).foldl (fun acc2 j =>
          acc2 + if i.val < j.val then f ((s₀.flip i).flip j) else 0) 0) 0 := by
    have hshift : ∀ (l : List (Fin m)) (init : Nat),
        l.foldl (fun acc i =>
          (List.finRange m).foldl (fun acc2 j =>
            acc2 + if i.val < j.val ∧ bit2 s₀ i j out then (est.amp2 i j).natAbs ^ 2 else 0) acc) init =
        l.foldl (fun acc i =>
          acc + (List.finRange m).foldl (fun acc2 j =>
            acc2 + if i.val < j.val then f ((s₀.flip i).flip j) else 0) 0) init := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons i r ih =>
        intro init
        simp only [List.foldl_cons]
        rw [foldl_add_shift]
        have hinner : (List.finRange m).foldl (fun acc2 j =>
              acc2 + if i.val < j.val ∧ bit2 s₀ i j out then (est.amp2 i j).natAbs ^ 2 else 0) 0 =
            (List.finRange m).foldl (fun acc2 j =>
              acc2 + if i.val < j.val then f ((s₀.flip i).flip j) else 0) 0 := by
          congr 1; funext acc2 j; congr 1
          by_cases hij : i.val < j.val
          · have hne : i ≠ j := fun e => by subst e; omega
            simp [f, hij, bit2_eq_get s₀ hne, h2 i j hij]
          · simp [hij]
        rw [hinner, ih]
    exact hshift (List.finRange m) 0
  rw [heq0, heq1, heq2]

/-- Uniform amplitude magnitude bound on `ExcState m`. -/
def ExcBounded {m : Nat} (M : Nat) (st : ExcState m) : Prop :=
  st.amp0.natAbs ≤ M ∧
  (∀ i : Fin m, (st.amp1 i).natAbs ≤ M) ∧
  (∀ i j : Fin m, (st.amp2 i j).natAbs ≤ M)

theorem applyExcOp_bounded {m : Nat} (s₀ : Bits m) (op : ExcOp m)
    {M : Nat} {st : ExcState m} (hb : ExcBounded M st) :
    ExcBounded (2 ^ op.hCount * M) (applyExcOp s₀ op st) := by
  obtain ⟨h0, h1, h2⟩ := hb
  have hget2 : ∀ i j, (getAmp2 st i j).natAbs ≤ M := fun i j => by
    unfold getAmp2; split
    · exact h2 i j
    · split
      · exact h2 j i
      · simp
  cases op with
  | z q =>
    simp only [applyExcOp, ExcOp.hCount, ExcBounded]
    refine ⟨?_, ?_, ?_⟩
    · split <;> omega
    · intro i; have := h1 i; split <;> omega
    · intro i j; have := h2 i j; split
      · split <;> omega
      · simp
  | cz a b _ =>
    simp only [applyExcOp, ExcOp.hCount, ExcBounded]
    refine ⟨?_, ?_, ?_⟩
    · split <;> omega
    · intro i; have := h1 i; split <;> omega
    · intro i j; have := h2 i j; split
      · split <;> omega
      · simp
  | ccz a b c _ _ =>
    simp only [applyExcOp, ExcOp.hCount, ExcBounded]
    refine ⟨?_, ?_, ?_⟩
    · split <;> omega
    · intro i; have := h1 i; split <;> omega
    · intro i j; have := h2 i j; split
      · split <;> omega
      · simp
  | swap a b _ =>
    simp only [applyExcOp, ExcOp.hCount, ExcBounded, Nat.pow_zero, Nat.one_mul]
    refine ⟨h0, fun i => h1 _, fun i j => ?_⟩
    split
    · exact hget2 _ _
    · simp
  | h q =>
    simp only [applyExcOp, ExcOp.hCount, ExcBounded, Nat.pow_one]
    refine ⟨?_, ?_, ?_⟩
    · have := h1 q; split <;> omega
    · intro i
      have hi := h1 i
      have hp : (if i = q then st.amp0 else getAmp2 st i q).natAbs ≤ M := by
        split
        · exact h0
        · exact hget2 i q
      split <;> omega
    · intro i j
      split
      · have hij := h2 i j
        have hp : (if i = q then st.amp1 j else if j = q then st.amp1 i else 0).natAbs ≤ M := by
          split
          · exact h1 j
          · split
            · exact h1 i
            · simp
        split <;> omega
      · simp

theorem evalExcOps_bounded {m : Nat} (s₀ : Bits m) (ops : List (ExcOp m))
    {M : Nat} {st : ExcState m} (hb : ExcBounded M st) :
    ExcBounded (2 ^ opsHCount ops * M) (evalExcOps s₀ ops st) := by
  induction ops generalizing M st with
  | nil => simpa [opsHCount, evalExcOps] using hb
  | cons op rest ih =>
    simp only [opsHCount, evalExcOps, List.foldl_cons]
    have h1 := applyExcOp_bounded s₀ op hb
    have h2 := ih h1
    have hpow : 2 ^ (op.hCount + opsHCount rest) * M =
        2 ^ opsHCount rest * (2 ^ op.hCount * M) := by
      rw [Nat.pow_add, Nat.mul_comm (2 ^ op.hCount), Nat.mul_assoc]
    rwa [hpow]

theorem excState_amp_bound {m : Nat} (s₀ : Bits m) (ops : List (ExcOp m)) :
    ExcBounded (2 ^ opsHCount ops) (evalExcOps s₀ ops (excInit m)) := by
  have hinit : ExcBounded 1 (excInit m) := ⟨by simp [excInit], fun _ => by simp [excInit],
    fun _ _ => by simp [excInit]⟩
  simpa [Nat.mul_one] using evalExcOps_bounded s₀ ops hinit

theorem evalExcOps_hadamards {m : Nat} (s₀ : Bits m) (ops : List (ExcOp m)) (st : ExcState m) :
    (evalExcOps s₀ ops st).hadamards = st.hadamards + opsHCount ops := by
  induction ops generalizing st with
  | nil => simp [evalExcOps, opsHCount]
  | cons op rest ih =>
    simp only [evalExcOps, List.foldl_cons, opsHCount]
    change (evalExcOps s₀ rest (applyExcOp s₀ op st)).hadamards = _
    rw [ih]
    cases op <;> simp [applyExcOp, ExcOp.hCount] <;> omega

theorem excAcceptWeight_bound {m : Nat} (s₀ : Bits m) (out : Fin m)
    {M : Nat} {st : ExcState m} (hb : ExcBounded M st) :
    excAcceptWeight s₀ out st ≤ (1 + m + m * m) * M ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := hb
  have hsq : ∀ a b : Nat, a ≤ b → a ^ 2 ≤ b ^ 2 := fun a b h => by
    rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul h h
  have hb0 : (if s₀.get out then st.amp0.natAbs ^ 2 else 0) ≤ M ^ 2 := by
    split
    · exact hsq _ _ h0
    · exact Nat.zero_le _
  have hfold_le : ∀ {α : Type} (l : List α) (g : α → Nat) (K : Nat),
      (∀ x ∈ l, g x ≤ K) → l.foldl (fun acc x => acc + g x) 0 ≤ l.length * K := by
    intro α l g K hg
    induction l with
    | nil => simp
    | cons a r ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons, Nat.succ_mul]
      rw [foldl_add_shift]
      have ha := hg a (List.mem_cons_self ..)
      have hr := ih (fun x hx => hg x (List.mem_cons_of_mem a hx))
      omega
  have hb1 : (List.finRange m).foldl
        (fun acc i => acc + if bit1 s₀ i out then (st.amp1 i).natAbs ^ 2 else 0) 0 ≤ m * M ^ 2 := by
    have h := hfold_le (List.finRange m)
      (fun i => if bit1 s₀ i out then (st.amp1 i).natAbs ^ 2 else 0) (M ^ 2)
      (fun i _ => by split; exact hsq _ _ (h1 i); exact Nat.zero_le _)
    simpa [List.length_finRange] using h
  have hb2 : (List.finRange m).foldl
        (fun acc i =>
          (List.finRange m).foldl
            (fun acc2 j =>
              acc2 + if i.val < j.val ∧ bit2 s₀ i j out then (st.amp2 i j).natAbs ^ 2 else 0)
            acc) 0 ≤ m * m * M ^ 2 := by
    have hshift : ∀ (l : List (Fin m)) (init : Nat),
        l.foldl (fun acc i =>
          (List.finRange m).foldl (fun acc2 j =>
            acc2 + if i.val < j.val ∧ bit2 s₀ i j out then (st.amp2 i j).natAbs ^ 2 else 0) acc) init ≤
        init + l.length * (m * M ^ 2) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons i r ih =>
        intro init
        simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
        rw [foldl_add_shift]
        have hinner : (List.finRange m).foldl (fun acc2 j =>
              acc2 + if i.val < j.val ∧ bit2 s₀ i j out then (st.amp2 i j).natAbs ^ 2 else 0) 0 ≤ m * M ^ 2 := by
          have h := hfold_le (List.finRange m)
            (fun j => if i.val < j.val ∧ bit2 s₀ i j out then (st.amp2 i j).natAbs ^ 2 else 0) (M ^ 2)
            (fun j _ => by split; exact hsq _ _ (h2 i j); exact Nat.zero_le _)
          simpa [List.length_finRange] using h
        have hr := ih (init + (List.finRange m).foldl (fun acc2 j =>
            acc2 + if i.val < j.val ∧ bit2 s₀ i j out then (st.amp2 i j).natAbs ^ 2 else 0) 0)
        omega
    have h := hshift (List.finRange m) 0
    simp only [List.length_finRange, Nat.zero_add, ← Nat.mul_assoc] at h
    exact h
  unfold excAcceptWeight
  have hdist : (1 + m + m * m) * M ^ 2 = M ^ 2 + m * M ^ 2 + m * m * M ^ 2 := by
    simp [Nat.add_mul]
  omega

/-! ## 8. Exact Classical BQP Decision Equivalence -/

/-- Classical BQP acceptance predicate computed by the `O(m²)` bounded-excitation simulator. -/
def excitationSimAccept {n : Nat} (c : QuantumCircuit n) (x : Bits n) : Bool :=
  let ops := parseExcOps c.gates
  let st := evalExcOps (x.padZeros c.ancillas) ops (excInit (n + c.ancillas))
  decide (3 * excAcceptWeight (x.padZeros c.ancillas) c.output st ≥ 2 * (2 ^ opsHCount ops))

/-- **MAIN CORE THEOREM (PROVED, ZERO `sorry`).**
    For any valid canonical bounded-excitation circuit `c : QuantumCircuit n` and any input
    `x : Bits n`, the `O(m²)` simulator `excitationSimAccept c x` agrees exactly with
    `PvsBQP.accepts (runQuantum c x) c.output`. -/
theorem excitationSimAccept_iff_accepts {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (hExc : IsExcitationCircuit c) :
    excitationSimAccept c x = true ↔ accepts (runQuantum c x) c.output := by
  obtain ⟨ops, hgates, hvalid⟩ := hExc
  unfold ValidExcOps at hvalid
  cases hrun : excTrackRun c.ancillas .empty ops with
  | none => simp [hrun] at hvalid
  | some tr' =>
    have hinv := evalExcOps_correct x ops hrun (excInv_init (x.padZeros c.ancillas))
    have hparse : parseExcOps c.gates = ops := by
      rw [hgates]; exact parseExcOps_opsGates ops
    have hwt := excAcceptWeight_eq (x.padZeros c.ancillas) c.output hinv
    have hhad : (evalQGates (opsGates ops) (basisState (x.padZeros c.ancillas))).hadamards =
        opsHCount ops := by
      rw [← hinv.1, evalExcOps_hadamards]; simp [excInit]
    unfold excitationSimAccept accepts runQuantum
    dsimp only
    rw [hparse, hgates, hwt, hhad]
    simp

end PvsBQP.ExcitationCore
