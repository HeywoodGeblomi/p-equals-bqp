import PropZXCore
import CliffordUniformCore

/-!
# Live Stabilizer-Tableau-Guided Toffoli Elimination (`tableauElim`)

Runs an exact live symplectic stabilizer-tableau pass across the Clifford prefix of a
`QuantumCircuit n`, detecting both single-qubit (`±Z_c`, `+X_t`) and **entangled multi-qubit**
(`±Z_{c₁} Z_{c₂}`) Pauli stabilizer constraints on every `Toffoli(a, b, t)`:

- `+Z_a` or `+Z_b` stabilizes the prefix state ⇒ drop `Toffoli(a, b, t)` (exact identity);
- `-Z_a Z_b` stabilizes the prefix state (entangled anti-correlated controls, e.g.
  `(|01⟩ + |10⟩)/√2`) ⇒ drop `Toffoli(a, b, t)` (exact identity);
- `+X_t` stabilizes the prefix state ⇒ drop `Toffoli(a, b, t)` (exact identity);
- `-Z_a` stabilizes the prefix state ⇒ reduce `Toffoli(a, b, t)` to `CNOT(b, t)` (Clifford!);
- `-Z_b` stabilizes the prefix state ⇒ reduce `Toffoli(a, b, t)` to `CNOT(a, t)` (Clifford!);
- `+Z_a Z_b` stabilizes the prefix state (entangled correlated controls, e.g. Bell state
  `(|00⟩ + |11⟩)/√2`) ⇒ reduce `Toffoli(a, b, t)` to `CNOT(a, t)` (Clifford!);
- otherwise ⇒ keep `Toffoli(a, b, t)` and emit the remaining suffix unchanged.

Because every reduced gate is Clifford (`CNOT`) or dropped, the live stabilizer state stays
100% exact across chains of entangled Toffolis!

We prove:
1. Exact equivalence between the Heisenberg stabilizer-membership oracle `queryStab` and the
   Aaronson–Gottesman symplectic `Tableau m` (`evalTableau` in `CliffordSimulation.lean`).
2. Exact state-vector preservation `tableauElim_runQuantum` (not even a global sign flip),
   giving `tableauElim_gates_le`, `tableauElim_hadamards`, `tableauElim_acceptWeight`,
   `tableauElim_accepts_iff`, and `tableauElim_decides`.
3. Composed normalizers `reduceTableauCascade` and `normalizeConeTableau` with full size,
   acceptance-weight, and decision preservation.
-/

namespace PvsBQP
namespace TableauToffoliCore

open PvsBQP.CliffordUniform
open PvsBQP.SparseHadamardAttack
open PvsBQP.InterferenceAttack
open PvsBQP.FinalInterferenceAttack
open PvsBQP.PropZXCore

/-! ## 1. Pauli Probes & Input-Independent Stabilizer-Tableau Oracle -/

/-- Single-qubit Pauli `X_t`. -/
def pauliX {m : Nat} (t : Fin m) : Pauli m where
  x := fun i => decide (i = t)
  z := fun _ => false
  sign := false

/-- Two-qubit Pauli `Z_a Z_b` (reduces to `I` when `a = b`). -/
def pauliZZ {m : Nat} (a b : Fin m) : Pauli m where
  x := fun _ => false
  z := fun i => xor (decide (i = a)) (decide (i = b))
  sign := false

/-- Outcome of an input-independent stabilizer-membership query for Pauli `p`. -/
inductive StabQuery where
  | plus    -- `+p` stabilizes `|ψ_x⟩` for every input `x : Bits n`
  | minus   -- `-p` stabilizes `|ψ_x⟩` for every input `x : Bits n`
  | unknown -- not guaranteed input-independently
  deriving DecidableEq, Repr

/-- `q` has no `X` support anywhere and `Z` support only on ancilla wires `i < anc`. -/
def isAncillaOnlyZ {m : Nat} (anc : Nat) (q : Pauli m) : Bool :=
  (List.finRange m).all fun i =>
    !q.x i && (decide (i.val < anc) || !q.z i)

/-- Input-independent stabilizer-membership oracle via Heisenberg backward conjugation
    (proved below to match exact Aaronson–Gottesman symplectic `Tableau` membership). -/
def queryStab {m : Nat} (anc : Nat) (acc : List (QGate m)) (p : Pauli m) : StabQuery :=
  let q := backConj acc p
  if isAncillaOnlyZ anc q then
    if q.sign then .minus else .plus
  else .unknown

theorem isAncillaOnlyZ_spec {m : Nat} {anc : Nat} {q : Pauli m}
    (h : isAncillaOnlyZ anc q = true) (i : Fin m) :
    q.x i = false ∧ (anc ≤ i.val → q.z i = false) := by
  unfold isAncillaOnlyZ at h
  rw [List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hi
  refine ⟨hi.1, fun hge => ?_⟩
  rcases hi.2 with hlt | hz
  · omega
  · exact hz

theorem padZeros_get_lt {n : Nat} (x : Bits n) (anc : Nat) (i : Fin (n + anc))
    (hi : i.val < anc) : (x.padZeros anc).get i = false := by
  induction anc with
  | zero => omega
  | succ k ih =>
    cases i with
    | mk idx hlt =>
      cases idx with
      | zero => rfl
      | succ j =>
        exact ih ⟨j, Nat.lt_of_succ_lt_succ hlt⟩ (Nat.lt_of_succ_lt_succ hi)

theorem bitDot_eq_false_of_ancillaOnlyZ {n anc : Nat} (x : Bits n) {q : Pauli (n + anc)}
    (hq : isAncillaOnlyZ anc q = true) :
    bitDot q.z (x.padZeros anc).get = false := by
  unfold bitDot
  rw [xorFin_congr (g := fun _ => false) (fun i => by
    by_cases hi : i.val < anc
    · rw [padZeros_get_lt x anc i hi, Bool.and_false]
    · have hz := (isAncillaOnlyZ_spec hq i).2 (by omega)
      rw [hz, Bool.false_and])]
  exact xorFin_false (n + anc)

theorem stabilizes_basisState_of_ancillaOnlyZ {n anc : Nat} (x : Bits n) {q : Pauli (n + anc)}
    (hq : isAncillaOnlyZ anc q = true) :
    Stabilizes { q with sign := false } (basisState (x.padZeros anc)) := by
  unfold Stabilizes
  funext bs
  simp only [applyPauli]
  have hx : xorBits bs q.x = bs := by
    apply Bits.ext
    intro i
    rw [xorBits_get, (isAncillaOnlyZ_spec hq i).1, Bool.xor_false]
  rw [hx]
  unfold basisState
  simp only
  by_cases hbs : bs = x.padZeros anc
  · subst hbs
    simp only [↓reduceIte]
    rw [bitDot_eq_false_of_ancillaOnlyZ x hq]
    simp [sgn_false]
  · simp only [hbs, ↓reduceIte, Int.mul_zero]

theorem queryStab_sound_plus {n anc : Nat} {acc : List (QGate (n + anc))} {p : Pauli (n + anc)}
    (ht : toffoliCount acc = 0) (hq : queryStab anc acc p = .plus) (x : Bits n) :
    Stabilizes p (evalQGates acc (basisState (x.padZeros anc))) := by
  dsimp only [queryStab] at hq
  split at hq
  · rename_i hanc
    split at hq
    · cases hq
    · rename_i hsign
      have hsf : (backConj acc p).sign = false := by
        cases h : (backConj acc p).sign
        · rfl
        · exact absurd h hsign
      have hstab0 : Stabilizes (backConj acc p) (basisState (x.padZeros anc)) := by
        have h0 := stabilizes_basisState_of_ancillaOnlyZ x hanc
        have heq : ({ backConj acc p with sign := false } : Pauli (n + anc)) = backConj acc p := by
          cases hq' : backConj acc p with
          | mk px pz ps =>
            rw [hq'] at hsf
            simp only at hsf
            subst hsf; rfl
        rwa [heq] at h0
      have hf := stabilizes_evalQGates acc ht (backConj acc p) (basisState (x.padZeros anc)) hstab0
      rwa [fwdConj_backConj] at hf
  · cases hq

theorem queryStab_sound_minus {n anc : Nat} {acc : List (QGate (n + anc))} {p : Pauli (n + anc)}
    (ht : toffoliCount acc = 0) (hq : queryStab anc acc p = .minus) (x : Bits n) :
    Stabilizes { p with sign := !p.sign } (evalQGates acc (basisState (x.padZeros anc))) := by
  dsimp only [queryStab] at hq
  split at hq
  · rename_i hanc
    split at hq
    · rename_i hsign
      have hstab0 := stabilizes_basisState_of_ancillaOnlyZ x hanc
      have hq' : ({ backConj acc p with sign := false } : Pauli (n + anc)) =
          { backConj acc p with sign := xor (backConj acc p).sign true } := by
        rw [hsign]; rfl
      rw [hq'] at hstab0
      have hf := stabilizes_evalQGates acc ht _ (basisState (x.padZeros anc)) hstab0
      rw [fwdConj_xorSign, fwdConj_backConj] at hf
      have hxs : xor p.sign true = !p.sign := by cases p.sign <;> rfl
      rwa [hxs] at hf
    · cases hq
  · cases hq

/-! ## 2. Exact Equivalence with Aaronson–Gottesman Symplectic `Tableau` -/

theorem evalTableau_stab_eq_fwdConj {m : Nat} (gs : List (QGate m)) (t : Tableau m) (j : Fin m) :
    (evalTableau gs t).stab j = fwdConj gs (t.stab j) := by
  induction gs generalizing t with
  | nil => rfl
  | cons g rest ih =>
    simp only [evalTableau, fwdConj, List.foldl_cons] at ih ⊢
    rw [ih, updateTableauGate_stab]

theorem evalTableau_destab_eq_fwdConj {m : Nat} (gs : List (QGate m)) (t : Tableau m) (j : Fin m) :
    (evalTableau gs t).destab j = fwdConj gs (t.destab j) := by
  induction gs generalizing t with
  | nil => rfl
  | cons g rest ih =>
    simp only [evalTableau, fwdConj, List.foldl_cons] at ih ⊢
    rw [ih, updateTableauGate_destab]

theorem symp_evalTableau_stab {m : Nat} (gs : List (QGate m)) (s : Bits m) (p : Pauli m) (j : Fin m) :
    symp p ((evalTableau gs (initTableau s)).stab j) = (backConj gs p).x j := by
  rw [evalTableau_stab_eq_fwdConj]
  have hsym : symp p (fwdConj gs ((initTableau s).stab j)) =
      symp (backConj gs p) ((initTableau s).stab j) := by
    have := symp_fwdConj gs (backConj gs p) ((initTableau s).stab j)
    rwa [fwdConj_backConj] at this
  rw [hsym, initTableau_stab]
  unfold symp
  simp only [bitDot_false_right, Bool.xor_false]
  have hcomm : (fun i : Fin m => decide (j = i)) = (fun i : Fin m => decide (i = j)) := by
    funext i; by_cases h : i = j <;> simp [h, Ne.symm]
  rw [hcomm, bitDot_single_right]

theorem symp_evalTableau_destab {m : Nat} (gs : List (QGate m)) (s : Bits m) (p : Pauli m) (j : Fin m) :
    symp p ((evalTableau gs (initTableau s)).destab j) = (backConj gs p).z j := by
  rw [evalTableau_destab_eq_fwdConj]
  have hsym : symp p (fwdConj gs ((initTableau s).destab j)) =
      symp (backConj gs p) ((initTableau s).destab j) := by
    have := symp_fwdConj gs (backConj gs p) ((initTableau s).destab j)
    rwa [fwdConj_backConj] at this
  rw [hsym, initTableau_destab]
  unfold symp
  simp only [bitDot_false_right, Bool.false_xor]
  have hcomm : (fun i : Fin m => decide (j = i)) = (fun i : Fin m => decide (i = j)) := by
    funext i; by_cases h : i = j <;> simp [h, Ne.symm]
  rw [hcomm, bitDot_single_right]

/-- Exact symplectic-tableau characterization of `isAncillaOnlyZ anc (backConj gs p)`:
    `p` commutes with all `m` tableau stabilizers and its unique destabilizer-inner-product
    expansion uses only ancilla stabilizer rows `j < anc`. -/
theorem isAncillaOnlyZ_backConj_iff_tableau {m : Nat} (anc : Nat) (gs : List (QGate m))
    (s : Bits m) (p : Pauli m) :
    isAncillaOnlyZ anc (backConj gs p) = true ↔
    (∀ j : Fin m, symp p ((evalTableau gs (initTableau s)).stab j) = false) ∧
    (∀ j : Fin m, symp p ((evalTableau gs (initTableau s)).destab j) = true → j.val < anc) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · rw [symp_evalTableau_stab]; exact (isAncillaOnlyZ_spec h j).1
    · rw [symp_evalTableau_destab] at hj
      rcases Nat.lt_or_ge j.val anc with hlt | hge
      · exact hlt
      · have hz := (isAncillaOnlyZ_spec h j).2 hge
        rw [hz] at hj; cases hj
  · rintro ⟨hstab, hdestab⟩
    unfold isAncillaOnlyZ
    rw [List.all_eq_true]
    intro j _
    have hx : (backConj gs p).x j = false := by
      rw [← symp_evalTableau_stab gs s p j]; exact hstab j
    simp only [hx, Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    by_cases hz : (backConj gs p).z j = true
    · left
      rw [← symp_evalTableau_destab gs s p j] at hz
      exact hdestab j hz
    · right
      cases h : (backConj gs p).z j
      · rfl
      · exact absurd h hz

/-! ## 3. Exact Toffoli Reduction Lemmas under Stabilizer Constraints -/

private theorem amp_eq_zero_of_neg {v : Int} (h : -v = v) : v = 0 := by omega

private theorem stab_pauliZ_plus_zero {m : Nat} {a : Fin m} {st : QState m}
    (h : Stabilizes (pauliZ a) st) (bs : Bits m) (ha : bs.get a = true) :
    st.amp bs = 0 := by
  have h1 := congrFun h bs
  simp only [applyPauli, pauliZ, xorBits_false, Bool.false_xor, bitDot_single_left, ha, sgn_true] at h1
  omega

private theorem stab_pauliZ_minus_zero {m : Nat} {a : Fin m} {st : QState m}
    (h : Stabilizes { pauliZ a with sign := true } st) (bs : Bits m) (ha : bs.get a = false) :
    st.amp bs = 0 := by
  have h1 := congrFun h bs
  simp only [applyPauli, pauliZ, xorBits_false, bitDot_single_left, ha, Bool.xor_false, sgn_true] at h1
  omega

private theorem bitDot_pauliZZ {m : Nat} (a b : Fin m) (bs : Bits m) :
    bitDot (pauliZZ a b).z bs.get = xor (bs.get a) (bs.get b) := by
  simp only [pauliZZ]
  rw [bitDot_xor_left, bitDot_single_left, bitDot_single_left]

private theorem stab_pauliZZ_minus_zero {m : Nat} {a b : Fin m} {st : QState m}
    (h : Stabilizes { pauliZZ a b with sign := true } st) (bs : Bits m)
    (ha : bs.get a = true) (hb : bs.get b = true) :
    st.amp bs = 0 := by
  have h1 := congrFun h bs
  simp only [applyPauli] at h1
  have hx : xorBits bs (pauliZZ a b).x = bs := xorBits_false bs
  rw [hx, bitDot_pauliZZ, ha, hb] at h1
  simp only [Bool.xor_self, Bool.xor_false, sgn_true] at h1
  omega

private theorem stab_pauliZZ_plus_zero {m : Nat} {a b : Fin m} {st : QState m}
    (h : Stabilizes (pauliZZ a b) st) (bs : Bits m) (hne : bs.get a ≠ bs.get b) :
    st.amp bs = 0 := by
  have h1 := congrFun h bs
  simp only [applyPauli] at h1
  have hx : xorBits bs (pauliZZ a b).x = bs := xorBits_false bs
  rw [hx, bitDot_pauliZZ] at h1
  have hxor : xor (bs.get a) (bs.get b) = true := by
    cases ha : bs.get a <;> cases hb : bs.get b <;> simp [ha, hb] at hne ⊢
  simp only [pauliZZ, Bool.false_xor, hxor, sgn_true] at h1
  omega

private theorem stab_pauliX_plus_flip {m : Nat} {t : Fin m} {st : QState m}
    (h : Stabilizes (pauliX t) st) (bs : Bits m) :
    st.amp (bs.flip t) = st.amp bs := by
  have h1 := congrFun h bs
  simp only [applyPauli, pauliX, bitDot_false_left, Bool.xor_false, sgn_false, Int.one_mul] at h1
  have hflip : xorBits bs (fun i => decide (i = t)) = bs.flip t := by
    apply Bits.ext
    intro i
    rw [xorBits_get, Bits.get_flip]
    by_cases hi : i = t
    · subst hi; simp
    · simp [hi]
  rwa [hflip] at h1

theorem applyQGate_toffoli_of_stab_Z_a {m : Nat} {a b t : Fin m} (ha : a ≠ t) (hb : b ≠ t)
    {st : QState m} (h : Stabilizes (pauliZ a) st) :
    applyQGate (.toffoli a b t ha hb) st = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    by_cases hga : bs.get a = true
    · have hfl : (bs.flip t).get a = true := by rw [Bits.get_flip]; simp [ha]; exact hga
      have h0 : amp bs = 0 := stab_pauliZ_plus_zero h bs hga
      have h1 : amp (bs.flip t) = 0 := stab_pauliZ_plus_zero h (bs.flip t) hfl
      cases bs.get b <;> simp [hga, h0, h1]
    · have hga' : bs.get a = false := by cases h' : bs.get a <;> simp [h'] at hga ⊢
      simp [hga']

theorem applyQGate_toffoli_of_stab_Z_b {m : Nat} {a b t : Fin m} (ha : a ≠ t) (hb : b ≠ t)
    {st : QState m} (h : Stabilizes (pauliZ b) st) :
    applyQGate (.toffoli a b t ha hb) st = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    by_cases hgb : bs.get b = true
    · have hfl : (bs.flip t).get b = true := by rw [Bits.get_flip]; simp [hb]; exact hgb
      have h0 : amp bs = 0 := stab_pauliZ_plus_zero h bs hgb
      have h1 : amp (bs.flip t) = 0 := stab_pauliZ_plus_zero h (bs.flip t) hfl
      cases bs.get a <;> simp [hgb, h0, h1]
    · have hgb' : bs.get b = false := by cases h' : bs.get b <;> simp [h'] at hgb ⊢
      simp [hgb']

theorem applyQGate_toffoli_of_stab_neg_ZZ {m : Nat} {a b t : Fin m} (ha : a ≠ t) (hb : b ≠ t)
    {st : QState m} (h : Stabilizes { pauliZZ a b with sign := true } st) :
    applyQGate (.toffoli a b t ha hb) st = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    cases hga : bs.get a <;> cases hgb : bs.get b
    · simp
    · simp
    · simp
    · simp only [Bool.and_self, ↓reduceIte]
      have hfla : (bs.flip t).get a = true := by rw [Bits.get_flip]; simp [ha]; exact hga
      have hflb : (bs.flip t).get b = true := by rw [Bits.get_flip]; simp [hb]; exact hgb
      have h0 : amp bs = 0 := stab_pauliZZ_minus_zero h bs hga hgb
      have h1 : amp (bs.flip t) = 0 := stab_pauliZZ_minus_zero h (bs.flip t) hfla hflb
      rw [h0, h1]

theorem applyQGate_toffoli_of_stab_pos_X_t {m : Nat} {a b t : Fin m} (ha : a ≠ t) (hb : b ≠ t)
    {st : QState m} (h : Stabilizes (pauliX t) st) :
    applyQGate (.toffoli a b t ha hb) st = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    split
    · exact stab_pauliX_plus_flip h bs
    · rfl

theorem applyQGate_toffoli_of_stab_neg_Z_a {m : Nat} {a b t : Fin m} (ha : a ≠ t) (hb : b ≠ t)
    {st : QState m} (h : Stabilizes { pauliZ a with sign := true } st) :
    applyQGate (.toffoli a b t ha hb) st = applyQGate (.cnot b t hb) st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    cases hga : bs.get a
    · have hfl : (bs.flip t).get a = false := by rw [Bits.get_flip]; simp [ha]; exact hga
      have h0 : amp bs = 0 := stab_pauliZ_minus_zero h bs hga
      have h1 : amp (bs.flip t) = 0 := stab_pauliZ_minus_zero h (bs.flip t) hfl
      cases bs.get b <;> simp [h0, h1]
    · simp

theorem applyQGate_toffoli_of_stab_neg_Z_b {m : Nat} {a b t : Fin m} (ha : a ≠ t) (hb : b ≠ t)
    {st : QState m} (h : Stabilizes { pauliZ b with sign := true } st) :
    applyQGate (.toffoli a b t ha hb) st = applyQGate (.cnot a t ha) st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    cases hgb : bs.get b
    · have hfl : (bs.flip t).get b = false := by rw [Bits.get_flip]; simp [hb]; exact hgb
      have h0 : amp bs = 0 := stab_pauliZ_minus_zero h bs hgb
      have h1 : amp (bs.flip t) = 0 := stab_pauliZ_minus_zero h (bs.flip t) hfl
      cases bs.get a <;> simp [h0, h1]
    · simp

theorem applyQGate_toffoli_of_stab_pos_ZZ {m : Nat} {a b t : Fin m} (ha : a ≠ t) (hb : b ≠ t)
    {st : QState m} (h : Stabilizes (pauliZZ a b) st) :
    applyQGate (.toffoli a b t ha hb) st = applyQGate (.cnot a t ha) st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    cases hga : bs.get a <;> cases hgb : bs.get b
    · simp
    · simp
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hne : bs.get a ≠ bs.get b := by rw [hga, hgb]; decide
      have hflne : (bs.flip t).get a ≠ (bs.flip t).get b := by
        rw [Bits.get_flip, Bits.get_flip]; simp [ha, hb, hne]
      have h0 : amp bs = 0 := stab_pauliZZ_plus_zero h bs hne
      have h1 : amp (bs.flip t) = 0 := stab_pauliZZ_plus_zero h (bs.flip t) hflne
      rw [h0, h1]
    · simp

/-! ## 4. Live Stabilizer-Tableau-Guided Toffoli Elimination (`tableauElim`) -/

/-- Action taken on a `Toffoli(a, b, t)` gate during the live stabilizer-tableau pass. -/
inductive ToffoliAction where
  | drop    -- exact identity (drop gate, stay in stabilizer mode)
  | toCnotA -- exact `CNOT(a, t)` (emit `CNOT a t`, stay in stabilizer mode)
  | toCnotB -- exact `CNOT(b, t)` (emit `CNOT b t`, stay in stabilizer mode)
  | keep    -- unreduced non-Clifford Toffoli (emit and switch to passthrough mode)
  deriving DecidableEq, Repr

/-- Deterministic stabilizer-oracle decision for `Toffoli(a, b, t)`. -/
def decideToffoliAction {m : Nat} (anc : Nat) (acc : List (QGate m)) (a b t : Fin m) :
    ToffoliAction :=
  let qZa := queryStab anc acc (pauliZ a)
  let qZb := queryStab anc acc (pauliZ b)
  let qZZ := queryStab anc acc (pauliZZ a b)
  let qXt := queryStab anc acc (pauliX t)
  if qZa = .plus then .drop
  else if qZb = .plus then .drop
  else if qZZ = .minus then .drop
  else if qXt = .plus then .drop
  else if qZa = .minus then .toCnotB
  else if qZb = .minus then .toCnotA
  else if qZZ = .plus then .toCnotA
  else .keep

/-- Forward pass over `gs` maintaining the emitted Toffoli-free Clifford prefix `acc`. -/
def tableauElimLoop {m : Nat} (anc : Nat) (acc : List (QGate m)) : List (QGate m) → List (QGate m)
  | [] => []
  | .x t :: rest => .x t :: tableauElimLoop anc (acc ++ [.x t]) rest
  | .h t :: rest => .h t :: tableauElimLoop anc (acc ++ [.h t]) rest
  | .cnot c t h :: rest => .cnot c t h :: tableauElimLoop anc (acc ++ [.cnot c t h]) rest
  | .toffoli a b t ha hb :: rest =>
    match decideToffoliAction anc acc a b t with
    | .drop => tableauElimLoop anc acc rest
    | .toCnotA => .cnot a t ha :: tableauElimLoop anc (acc ++ [.cnot a t ha]) rest
    | .toCnotB => .cnot b t hb :: tableauElimLoop anc (acc ++ [.cnot b t hb]) rest
    | .keep => .toffoli a b t ha hb :: rest

def tableauElimGates {m : Nat} (anc : Nat) (gs : List (QGate m)) : List (QGate m) :=
  tableauElimLoop anc [] gs

def tableauElim {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n where
  ancillas := c.ancillas
  gates := tableauElimGates c.ancillas c.gates
  output := c.output

theorem toffoliCount_append {m : Nat} (l1 l2 : List (QGate m)) :
    toffoliCount (l1 ++ l2) = toffoliCount l1 + toffoliCount l2 := by
  induction l1 with
  | nil => simp [toffoliCount]
  | cons g rest ih =>
    cases g <;> simp [toffoliCount, ih] <;> omega

theorem tableauElimLoop_length_le {m : Nat} (anc : Nat) (acc gs : List (QGate m)) :
    (tableauElimLoop anc acc gs).length ≤ gs.length := by
  induction gs generalizing acc with
  | nil => simp [tableauElimLoop]
  | cons g rest ih =>
    cases g with
    | x t => simp [tableauElimLoop]; exact ih _
    | h t => simp [tableauElimLoop]; exact ih _
    | cnot c t h => simp [tableauElimLoop]; exact ih _
    | toffoli a b t ha hb =>
      simp only [tableauElimLoop]
      cases decideToffoliAction anc acc a b t with
      | drop => exact Nat.le_trans (ih acc) (Nat.le_succ _)
      | toCnotA => simp only [List.length_cons]; exact Nat.succ_le_succ (ih _)
      | toCnotB => simp only [List.length_cons]; exact Nat.succ_le_succ (ih _)
      | keep => exact Nat.le_refl _

theorem tableauElim_gates_le {n : Nat} (c : QuantumCircuit n) :
    (tableauElim c).gates.length ≤ c.gates.length :=
  tableauElimLoop_length_le c.ancillas [] c.gates

theorem evalQGates_append {m : Nat} (l1 l2 : List (QGate m)) (st : QState m) :
    evalQGates (l1 ++ l2) st = evalQGates l2 (evalQGates l1 st) := by
  simp [evalQGates, List.foldl_append]

theorem tableauElimLoop_evalQGates {n anc : Nat} (x : Bits n)
    (acc gs : List (QGate (n + anc))) (ht : toffoliCount acc = 0) :
    evalQGates (tableauElimLoop anc acc gs) (evalQGates acc (basisState (x.padZeros anc))) =
    evalQGates gs (evalQGates acc (basisState (x.padZeros anc))) := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | x t =>
      simp only [tableauElimLoop, evalQGates, List.foldl_cons]
      have hacc : evalQGates (acc ++ [.x t]) (basisState (x.padZeros anc)) =
          applyQGate (.x t) (evalQGates acc (basisState (x.padZeros anc))) := by
        rw [evalQGates_append]; rfl
      have ht' : toffoliCount (acc ++ [.x t]) = 0 := by
        rw [toffoliCount_append, ht]; rfl
      have h1 := ih (acc ++ [.x t]) ht'
      rw [hacc] at h1
      exact h1
    | h t =>
      simp only [tableauElimLoop, evalQGates, List.foldl_cons]
      have hacc : evalQGates (acc ++ [.h t]) (basisState (x.padZeros anc)) =
          applyQGate (.h t) (evalQGates acc (basisState (x.padZeros anc))) := by
        rw [evalQGates_append]; rfl
      have ht' : toffoliCount (acc ++ [.h t]) = 0 := by
        rw [toffoliCount_append, ht]; rfl
      have h1 := ih (acc ++ [.h t]) ht'
      rw [hacc] at h1
      exact h1
    | cnot c t h =>
      simp only [tableauElimLoop, evalQGates, List.foldl_cons]
      have hacc : evalQGates (acc ++ [.cnot c t h]) (basisState (x.padZeros anc)) =
          applyQGate (.cnot c t h) (evalQGates acc (basisState (x.padZeros anc))) := by
        rw [evalQGates_append]; rfl
      have ht' : toffoliCount (acc ++ [.cnot c t h]) = 0 := by
        rw [toffoliCount_append, ht]; rfl
      have h1 := ih (acc ++ [.cnot c t h]) ht'
      rw [hacc] at h1
      exact h1
    | toffoli a b t ha hb =>
      let st := evalQGates acc (basisState (x.padZeros anc))
      show evalQGates (tableauElimLoop anc acc (.toffoli a b t ha hb :: rest)) st =
        evalQGates (.toffoli a b t ha hb :: rest) st
      unfold tableauElimLoop
      unfold decideToffoliAction
      by_cases hZaP : queryStab anc acc (pauliZ a) = .plus
      · simp only [hZaP, ↓reduceIte]
        have hstep : applyQGate (.toffoli a b t ha hb) st = st :=
          applyQGate_toffoli_of_stab_Z_a ha hb (queryStab_sound_plus ht hZaP x)
        show evalQGates (tableauElimLoop anc acc rest) st =
          evalQGates rest (applyQGate (.toffoli a b t ha hb) st)
        rw [hstep]
        exact ih acc ht
      · simp only [hZaP, ↓reduceIte]
        by_cases hZbP : queryStab anc acc (pauliZ b) = .plus
        · simp only [hZbP, ↓reduceIte]
          have hstep : applyQGate (.toffoli a b t ha hb) st = st :=
            applyQGate_toffoli_of_stab_Z_b ha hb (queryStab_sound_plus ht hZbP x)
          show evalQGates (tableauElimLoop anc acc rest) st =
            evalQGates rest (applyQGate (.toffoli a b t ha hb) st)
          rw [hstep]
          exact ih acc ht
        · simp only [hZbP, ↓reduceIte]
          by_cases hZZM : queryStab anc acc (pauliZZ a b) = .minus
          · simp only [hZZM, ↓reduceIte]
            have hstM : Stabilizes { pauliZZ a b with sign := true } st := by
              have := queryStab_sound_minus ht hZZM x
              simpa [pauliZZ] using this
            have hstep : applyQGate (.toffoli a b t ha hb) st = st :=
              applyQGate_toffoli_of_stab_neg_ZZ ha hb hstM
            show evalQGates (tableauElimLoop anc acc rest) st =
              evalQGates rest (applyQGate (.toffoli a b t ha hb) st)
            rw [hstep]
            exact ih acc ht
          · simp only [hZZM, ↓reduceIte]
            by_cases hXtP : queryStab anc acc (pauliX t) = .plus
            · simp only [hXtP, ↓reduceIte]
              have hstep : applyQGate (.toffoli a b t ha hb) st = st :=
                applyQGate_toffoli_of_stab_pos_X_t ha hb (queryStab_sound_plus ht hXtP x)
              show evalQGates (tableauElimLoop anc acc rest) st =
                evalQGates rest (applyQGate (.toffoli a b t ha hb) st)
              rw [hstep]
              exact ih acc ht
            · simp only [hXtP, ↓reduceIte]
              by_cases hZaM : queryStab anc acc (pauliZ a) = .minus
              · simp only [hZaM, ↓reduceIte]
                have hstM : Stabilizes { pauliZ a with sign := true } st := by
                  have := queryStab_sound_minus ht hZaM x
                  simpa [pauliZ] using this
                have hstep : applyQGate (.toffoli a b t ha hb) st = applyQGate (.cnot b t hb) st :=
                  applyQGate_toffoli_of_stab_neg_Z_a ha hb hstM
                have hacc : evalQGates (acc ++ [.cnot b t hb]) (basisState (x.padZeros anc)) =
                    applyQGate (.cnot b t hb) st := by
                  rw [evalQGates_append]; rfl
                have ht' : toffoliCount (acc ++ [.cnot b t hb]) = 0 := by
                  rw [toffoliCount_append, ht]; rfl
                show evalQGates (tableauElimLoop anc (acc ++ [.cnot b t hb]) rest)
                    (applyQGate (.cnot b t hb) st) =
                  evalQGates rest (applyQGate (.toffoli a b t ha hb) st)
                rw [hstep, ← hacc]
                exact ih (acc ++ [.cnot b t hb]) ht'
              · simp only [hZaM, ↓reduceIte]
                by_cases hZbM : queryStab anc acc (pauliZ b) = .minus
                · simp only [hZbM, ↓reduceIte]
                  have hstM : Stabilizes { pauliZ b with sign := true } st := by
                    have := queryStab_sound_minus ht hZbM x
                    simpa [pauliZ] using this
                  have hstep : applyQGate (.toffoli a b t ha hb) st = applyQGate (.cnot a t ha) st :=
                    applyQGate_toffoli_of_stab_neg_Z_b ha hb hstM
                  have hacc : evalQGates (acc ++ [.cnot a t ha]) (basisState (x.padZeros anc)) =
                      applyQGate (.cnot a t ha) st := by
                    rw [evalQGates_append]; rfl
                  have ht' : toffoliCount (acc ++ [.cnot a t ha]) = 0 := by
                    rw [toffoliCount_append, ht]; rfl
                  show evalQGates (tableauElimLoop anc (acc ++ [.cnot a t ha]) rest)
                      (applyQGate (.cnot a t ha) st) =
                    evalQGates rest (applyQGate (.toffoli a b t ha hb) st)
                  rw [hstep, ← hacc]
                  exact ih (acc ++ [.cnot a t ha]) ht'
                · simp only [hZbM, ↓reduceIte]
                  by_cases hZZP : queryStab anc acc (pauliZZ a b) = .plus
                  · simp only [hZZP, ↓reduceIte]
                    have hstep : applyQGate (.toffoli a b t ha hb) st = applyQGate (.cnot a t ha) st :=
                      applyQGate_toffoli_of_stab_pos_ZZ ha hb (queryStab_sound_plus ht hZZP x)
                    have hacc : evalQGates (acc ++ [.cnot a t ha]) (basisState (x.padZeros anc)) =
                        applyQGate (.cnot a t ha) st := by
                      rw [evalQGates_append]; rfl
                    have ht' : toffoliCount (acc ++ [.cnot a t ha]) = 0 := by
                      rw [toffoliCount_append, ht]; rfl
                    show evalQGates (tableauElimLoop anc (acc ++ [.cnot a t ha]) rest)
                        (applyQGate (.cnot a t ha) st) =
                      evalQGates rest (applyQGate (.toffoli a b t ha hb) st)
                    rw [hstep, ← hacc]
                    exact ih (acc ++ [.cnot a t ha]) ht'
                  · simp only [hZZP, ↓reduceIte]

theorem tableauElim_runQuantum {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    runQuantum (tableauElim c) x = runQuantum c x :=
  tableauElimLoop_evalQGates x [] c.gates rfl

theorem tableauElim_hadamards {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (runQuantum (tableauElim c) x).hadamards = (runQuantum c x).hadamards := by
  rw [tableauElim_runQuantum]

theorem tableauElim_acceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (tableauElim c) x) (tableauElim c).output =
    acceptWeight (runQuantum c x) c.output := by
  rw [tableauElim_runQuantum]; rfl

theorem tableauElim_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (tableauElim c) x) (tableauElim c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (tableauElim c) x) (tableauElim c).output ↔
      rejects (runQuantum c x) c.output) := by
  unfold accepts rejects
  rw [tableauElim_acceptWeight, tableauElim_hadamards]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem tableauElim_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => tableauElim (f n)) L := by
  intro x
  have h1 := tableauElim_accepts_iff (f x.length) (Bits.ofList x)
  have h2 := hD x
  exact ⟨fun hL => h1.1.mpr (h2.1 hL), fun hL => h1.2.mpr (h2.2 hL)⟩

/-! ## 5. Composed Normalizers: `reduceTableauCascade` and `normalizeConeTableau` -/

def reduceTableauCascade {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  reduceZXCascade (tableauElim c)

def normalizeConeTableau {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  normalizeConeZX (tableauElim c)

theorem reduceTableauCascade_gates_le {n : Nat} (c : QuantumCircuit n) :
    (reduceTableauCascade c).gates.length ≤ c.gates.length :=
  Nat.le_trans (reduceZXCascade_gates_le (tableauElim c)) (tableauElim_gates_le c)

theorem reduceTableauCascade_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (reduceTableauCascade c) x) (reduceTableauCascade c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (reduceTableauCascade c) x) (reduceTableauCascade c).output ↔
      rejects (runQuantum c x) c.output) := by
  have h1 := reduceZXCascade_accepts_iff (tableauElim c) x
  have h2 := tableauElim_accepts_iff c x
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem reduceTableauCascade_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => reduceTableauCascade (f n)) L :=
  reduceZXCascade_decides (tableauElim_decides hD)

theorem normalizeConeTableau_gates_le {n : Nat} (c : QuantumCircuit n) :
    (normalizeConeTableau c).gates.length ≤ c.gates.length :=
  Nat.le_trans (normalizeConeZX_gates_le (tableauElim c)) (tableauElim_gates_le c)

theorem normalizeConeTableau_acceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (normalizeConeTableau c) x) (normalizeConeTableau c).output *
      2 ^ (runQuantum (reduceTableauCascade c) x).hadamards =
    acceptWeight (runQuantum (reduceTableauCascade c) x) (reduceTableauCascade c).output *
      2 ^ (runQuantum (normalizeConeTableau c) x).hadamards :=
  normalizeConeZX_acceptWeight (tableauElim c) x

theorem normalizeConeTableau_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (normalizeConeTableau c) x) (normalizeConeTableau c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (normalizeConeTableau c) x) (normalizeConeTableau c).output ↔
      rejects (runQuantum c x) c.output) := by
  have h1 := normalizeConeZX_accepts_iff (tableauElim c) x
  have h2 := tableauElim_accepts_iff c x
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem normalizeConeTableau_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => normalizeConeTableau (f n)) L :=
  normalizeConeZX_decides (tableauElim_decides hD)

end TableauToffoliCore
end PvsBQP
