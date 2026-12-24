import Stage4PolySize

/-!
# Stage 4: Register-Sourced `N` in `baseSelectCircuitNA` and `kRunCircuitNA`

Lifts `Stage4PolySize.ctrlUICRegNA j w` (which reads BOTH modulus `N` from `icNr w` and
base `a` from `icAb w` with zero classical `loadG`) through `Kitaev.buildK`,
`Stage4BaseSelect.baseSelectCircuit`, and `Stage4KRun.kRunCircuit`.

## Proved here (zero `sorry`, standard axioms only)

### 1. Pure `X`-gate conjugation and disjoint-wire commutation
* `applyQGate_x_involutive`, `applyQGate_x_comm` — single `X`-gate self-inversion and
  commutation with any gate on disjoint wires.
* `evalQGates_xList_cancel_right`, `evalQGates_xList_cancel_left`,
  `evalQGates_xList_comm` — list-level cancellation and commutation for `X`-only subcircuits.
* `jointWeightA_evalQGates_xList` — `jointWeightA` is invariant under `X`-only gates on
  wires outside the `n` measurement prefix and outside the `icAb w` base register.

### 2. Exact conjugation of `testGates` and `buildK` by `loadNrQ N w`
* `ctrlUICReg_eq_wrap_NA` — `ctrlUICReg N j w = loadNrQ N w ++ ctrlUICRegNA j w ++ (loadNrQ N w).reverse`.
* `testGates_conj_NA`, `buildK_conj_NA` — conjugating `buildK (ctrlUICRegNA)` by the lifted
  `icNr w` loader reproduces `buildK (ctrlUICReg N)` identically on every quantum state.

### 3. Classical-`N`-free `baseSelectCircuitNA` and `kRunCircuitNA`
* `baseSelectCircuitNA w L S` — depends ONLY on `(w, L, S)` (zero classical `N`, zero
  classical `a`).
* `kRunCircuitNA w L S K` — `K` packed independent copies, depending ONLY on `(w, L, S, K)`.
* `baseSelectStateNA_eq` — exact state conjugation to `baseSelectState N w S` at `L = numLevels N`.
* `jointLawANA_eq`, `stage4_random_base_single_run_NA` — exact single-run Born-rule
  equivalence and `≥ (5 / 24) / (log2 N + 1)` factoring probability.
* `kJointLawNA_eq`, `stage4_krunNA_amplified_factoring` — exact `K`-run product Born-rule
  equivalence and `≥ 2 / 3` amplified factoring probability with zero classical `N`.
* `baseSelectCircuitNA_length_poly`, `kRunCircuitNA_length_poly`,
  `baseSelectCircuitNA_countH`, `kRunCircuitNA_countH` — polynomial gate bounds and exact
  Hadamard counts independent of `N`.

Nothing here claims `P = BQP` or closes `FactoringInUniformBQPOpen` yet.
-/

namespace PvsBQP
namespace Stage4
namespace BaseSelectNA

open RealEnc Kitaev Lean.Grind Analytic Arith PolySize

/-! ## 1. Pure `X`-gate lists, self-inversion, and disjoint-wire commutation -/

/-- Wire-touch predicate for a single `QGate m`. -/
def touchesWire {m : Nat} (i : Fin m) : QGate m → Prop
  | .x t => i = t
  | .cnot c t _ => i = c ∨ i = t
  | .toffoli c1 c2 t _ _ => i = c1 ∨ i = c2 ∨ i = t
  | .h t => i = t

/-- Predicate: a gate is an `X` gate on a wire index satisfying `P`. -/
def isXIn {m : Nat} (P : Nat → Prop) : QGate m → Prop
  | .x t => P t.val
  | _ => False

private theorem evalQGates_cons {m : Nat} (g : QGate m) (gs : List (QGate m)) (st : QState m) :
    evalQGates (g :: gs) st = evalQGates gs (applyQGate g st) := rfl

private theorem bits_ext_get {m : Nat} : ∀ {a b : Bits m}, (∀ i : Fin m, a.get i = b.get i) → a = b
  | .nil, .nil, _ => rfl
  | .cons x xs, .cons y ys, h => by
    have h0 : x = y := h 0
    have htl : xs = ys := bits_ext_get (fun i => h i.succ)
    subst h0; subst htl; rfl

private theorem bits_get_flip_ne {m : Nat} (bs : Bits m) {i j : Fin m} (h : i ≠ j) :
    (bs.flip i).get j = bs.get j := by
  unfold Bits.flip
  exact Bits.get_set_ne bs h !(bs.get i)

private theorem bits_set_comm {m : Nat} (bs : Bits m) {i j : Fin m} (h : i ≠ j) (b1 b2 : Bool) :
    (bs.set i b1).set j b2 = (bs.set j b2).set i b1 := by
  apply bits_ext_get
  intro k
  by_cases hki : k = i
  · subst hki
    rw [Bits.get_set_ne _ h.symm, Bits.get_set_same, Bits.get_set_same]
  · by_cases hkj : k = j
    · subst hkj
      rw [Bits.get_set_same, Bits.get_set_ne _ h, Bits.get_set_same]
    · rw [Bits.get_set_ne _ (Ne.symm hkj), Bits.get_set_ne _ (Ne.symm hki),
          Bits.get_set_ne _ (Ne.symm hki), Bits.get_set_ne _ (Ne.symm hkj)]

private theorem bits_flip_comm {m : Nat} (bs : Bits m) {i j : Fin m} (h : i ≠ j) :
    (bs.flip i).flip j = (bs.flip j).flip i := by
  unfold Bits.flip
  rw [Bits.get_set_ne bs h, Bits.get_set_ne bs h.symm]
  exact bits_set_comm bs h _ _

private theorem bits_flip_set_comm {m : Nat} (bs : Bits m) {i j : Fin m} (h : i ≠ j) (b : Bool) :
    (bs.set j b).flip i = (bs.flip i).set j b := by
  unfold Bits.flip
  rw [Bits.get_set_ne bs h.symm]
  exact bits_set_comm bs h.symm _ _

theorem applyQGate_x_involutive {m : Nat} (i : Fin m) (st : QState m) :
    applyQGate (.x i) (applyQGate (.x i) st) = st := by
  apply QState.ext'
  · intro bs
    simp only [applyQGate, Bits.flip_flip]
  · rfl

theorem applyQGate_x_comm {m : Nat} (i : Fin m) (g : QGate m)
    (hdisj : ¬ touchesWire i g) (st : QState m) :
    applyQGate g (applyQGate (.x i) st) = applyQGate (.x i) (applyQGate g st) := by
  cases g with
  | x t =>
    have hne : i ≠ t := hdisj
    apply QState.ext'
    · intro bs
      simp only [applyQGate, bits_flip_comm bs hne]
    · rfl
  | cnot c t hct =>
    have hic : i ≠ c := fun h => hdisj (Or.inl h)
    have hit : i ≠ t := fun h => hdisj (Or.inr h)
    apply QState.ext'
    · intro bs
      simp only [applyQGate, bits_get_flip_ne bs hic, bits_flip_comm bs hit]
    · rfl
  | toffoli c1 c2 t h1 h2 =>
    have hi1 : i ≠ c1 := fun h => hdisj (Or.inl h)
    have hi2 : i ≠ c2 := fun h => hdisj (Or.inr (Or.inl h))
    have hit : i ≠ t := fun h => hdisj (Or.inr (Or.inr h))
    apply QState.ext'
    · intro bs
      simp only [applyQGate, bits_get_flip_ne bs hi1, bits_get_flip_ne bs hi2, bits_flip_comm bs hit]
    · rfl
  | h t =>
    have hit : i ≠ t := hdisj
    apply QState.ext'
    · intro bs
      simp only [applyQGate, bits_get_flip_ne bs hit, bits_flip_set_comm bs hit]
    · rfl

theorem evalQGates_xList_cancel_right {m : Nat} {P : Nat → Prop} :
    ∀ (lx : List (QGate m)), (∀ g ∈ lx, isXIn P g) → ∀ st : QState m,
      evalQGates lx.reverse (evalQGates lx st) = st
  | [], _, _ => rfl
  | g :: lx, hP, st => by
    have hg : isXIn P g := hP g List.mem_cons_self
    have hlx : ∀ g' ∈ lx, isXIn P g' := fun g' h => hP g' (List.mem_cons_of_mem _ h)
    cases g with
    | x t =>
      rw [evalQGates_cons, List.reverse_cons, evalQGates_append,
          evalQGates_xList_cancel_right lx hlx (applyQGate (.x t) st)]
      exact applyQGate_x_involutive t st
    | cnot _ _ _ => exact False.elim hg
    | toffoli _ _ _ _ _ => exact False.elim hg
    | h _ => exact False.elim hg

theorem evalQGates_xList_cancel_left {m : Nat} {P : Nat → Prop} (lx : List (QGate m))
    (hP : ∀ g ∈ lx, isXIn P g) (st : QState m) :
    evalQGates lx (evalQGates lx.reverse st) = st := by
  have hrev : ∀ g ∈ lx.reverse, isXIn P g := fun g hg => hP g (List.mem_reverse.mp hg)
  simpa [List.reverse_reverse] using evalQGates_xList_cancel_right lx.reverse hrev st

theorem evalQGates_xList_hadamards {m : Nat} {P : Nat → Prop} :
    ∀ (lx : List (QGate m)), (∀ g ∈ lx, isXIn P g) → ∀ st : QState m,
      (evalQGates lx st).hadamards = st.hadamards
  | [], _, _ => rfl
  | g :: lx, hP, st => by
    have hg : isXIn P g := hP g List.mem_cons_self
    have hlx : ∀ g' ∈ lx, isXIn P g' := fun g' h => hP g' (List.mem_cons_of_mem _ h)
    cases g with
    | x t =>
      rw [evalQGates_cons]
      exact evalQGates_xList_hadamards lx hlx (applyQGate (.x t) st)
    | cnot _ _ _ => exact False.elim hg
    | toffoli _ _ _ _ _ => exact False.elim hg
    | h _ => exact False.elim hg

theorem evalQGates_xList_comm {m : Nat} {P : Nat → Prop}
    (lx gs : List (QGate m))
    (hP : ∀ g ∈ lx, isXIn P g)
    (hdisj : ∀ g ∈ gs, ∀ i : Fin m, P i.val → ¬ touchesWire i g) :
    ∀ st : QState m,
      evalQGates gs (evalQGates lx st) = evalQGates lx (evalQGates gs st) := by
  have hsingle : ∀ (i : Fin m), P i.val → ∀ (gs' : List (QGate m)),
      (∀ g ∈ gs', ∀ j : Fin m, P j.val → ¬ touchesWire j g) →
      ∀ st : QState m,
        evalQGates gs' (applyQGate (.x i) st) = applyQGate (.x i) (evalQGates gs' st) := by
    intro i hi gs'
    induction gs' with
    | nil => intro _ _; rfl
    | cons g rest ih =>
      intro hd st
      rw [evalQGates_cons, evalQGates_cons, applyQGate_x_comm i g (hd g List.mem_cons_self i hi) st]
      exact ih (fun g' hg' => hd g' (List.mem_cons_of_mem _ hg')) (applyQGate g st)
  induction lx with
  | nil => intro _; rfl
  | cons gx rest ih =>
    intro st
    have hgx := hP gx List.mem_cons_self
    have hrest : ∀ g' ∈ rest, isXIn P g' := fun g' h => hP g' (List.mem_cons_of_mem _ h)
    cases gx with
    | x t =>
      rw [evalQGates_cons, evalQGates_cons, ih hrest (applyQGate (.x t) st), hsingle t hgx gs hdisj st]
    | cnot _ _ _ => exact False.elim hgx
    | toffoli _ _ _ _ _ => exact False.elim hgx
    | h _ => exact False.elim hgx

/-! ## 2. Wire-index lemmas for `liftGate`, `liftN`, `swapGates`, `hadamardA` -/

private theorem isXIn_liftGate {m : Nat} {P : Nat → Prop} {g : QGate m} (h : isXIn P g) :
    isXIn (fun k => 1 ≤ k ∧ P (k - 1)) (liftGate g) := by
  cases g with
  | x t =>
    simp only [isXIn] at h
    exact ⟨Nat.succ_pos t.val, by simpa [Fin.val_succ] using h⟩
  | cnot _ _ _ => exact False.elim h
  | toffoli _ _ _ _ _ => exact False.elim h
  | h _ => exact False.elim h

private theorem isXIn_liftN {m : Nat} {P : Nat → Prop} :
    ∀ (n : Nat) {g : QGate m}, isXIn P g →
      isXIn (fun k => n ≤ k ∧ P (k - n)) (liftN n g)
  | 0, g, h => by
    cases g with
    | x t =>
      simp only [isXIn] at h
      exact ⟨Nat.zero_le _, by simpa using h⟩
    | cnot _ _ _ => exact False.elim h
    | toffoli _ _ _ _ _ => exact False.elim h
    | h _ => exact False.elim h
  | n + 1, g, h => by
    have ih := isXIn_liftN n h
    cases hg : liftN n g with
    | x t =>
      rw [hg] at ih
      simp only [liftN, hg, liftGate, isXIn, Fin.val_succ] at ih ⊢
      exact ⟨by omega, by simpa [show t.val + 1 - (n + 1) = t.val - n by omega] using ih.2⟩
    | cnot _ _ _ => rw [hg] at ih; exact False.elim ih
    | toffoli _ _ _ _ _ => rw [hg] at ih; exact False.elim ih
    | h _ => rw [hg] at ih; exact False.elim ih

private theorem wIdx_val (m : Nat) : ∀ n : Nat, (wIdx m n).val = n + 1
  | 0 => rfl
  | n + 1 => by simp [wIdx, wIdx_val m n]

private theorem evalQGates_map_liftGate_conj {m : Nat}
    (lx gs1 gs2 : List (QGate m))
    (hconj : ∀ st : QState m, evalQGates gs1 st = evalQGates lx.reverse (evalQGates gs2 (evalQGates lx st))) :
    ∀ st : QState (m + 1),
      evalQGates (gs1.map liftGate) st =
        evalQGates (lx.map liftGate).reverse
          (evalQGates (gs2.map liftGate) (evalQGates (lx.map liftGate) st)) := by
  have henc : ∀ (gs : List (QGate m)) (st : QState (m + 1)),
      evalQGates (gs.map liftGate) st =
        encode (evalC gs ⟨fun x => st.amp (.cons false x),
                          fun x => st.amp (.cons true x), st.hadamards⟩) := by
    intro gs st
    have hst : st = encode ⟨fun x => st.amp (.cons false x),
                             fun x => st.amp (.cons true x), st.hadamards⟩ := by
      apply QState.ext'
      · intro bs; cases bs with
        | cons b x => cases b <;> rfl
      · rfl
    rw [hst]
    exact evalQGates_lift gs _
  intro st
  rw [← List.map_reverse]
  have h1 := henc gs1 st
  have h2 := henc lx st
  have h3 := henc gs2 (evalQGates (lx.map liftGate) st)
  have h4 := henc lx.reverse (evalQGates (gs2.map liftGate) (evalQGates (lx.map liftGate) st))
  rw [h1, h4, h3, h2]
  have henc_h : ∀ φ : CState m, (encode φ).hadamards = φ.hadamards := fun _ => rfl
  simp only [encode_amp_false, encode_amp_true, henc_h]
  congr 1
  let ψ : CState m := ⟨fun x => st.amp (.cons false x),
                        fun x => st.amp (.cons true x), st.hadamards⟩
  have hη : ∀ φ : CState m, (⟨fun x => φ.re x, fun x => φ.im x, φ.hadamards⟩ : CState m) = φ :=
    fun _ => rfl
  simp only [hη]
  have hre : ∀ (gs : List (QGate m)) (φ : CState m),
      (evalC gs φ).re = (evalQGates gs ⟨φ.re, φ.hadamards⟩).amp ∧
      (evalC gs φ).im = (evalQGates gs ⟨φ.im, φ.hadamards⟩).amp ∧
      (evalC gs φ).hadamards = (evalQGates gs ⟨φ.re, φ.hadamards⟩).hadamards := by
    intro gs φ
    obtain ⟨p1, p2⟩ := evalC_parts gs φ
    exact ⟨(congrArg QState.amp p1).symm, (congrArg QState.amp p2).symm,
           (congrArg QState.hadamards p1).symm⟩
  apply CState.ext'
  · intro x
    have a1 := hre gs1 ψ
    have a2 := hre lx ψ
    have a3 := hre gs2 (evalC lx ψ)
    have a4 := hre lx.reverse (evalC gs2 (evalC lx ψ))
    rw [a1.1, a4.1]
    have e2 : (⟨(evalC lx ψ).re, (evalC lx ψ).hadamards⟩ : QState m) =
        evalQGates lx ⟨ψ.re, ψ.hadamards⟩ := QState.ext' (fun b => congrFun a2.1 b) a2.2.2
    have e3 : (⟨(evalC gs2 (evalC lx ψ)).re, (evalC gs2 (evalC lx ψ)).hadamards⟩ : QState m) =
        evalQGates gs2 (evalQGates lx ⟨ψ.re, ψ.hadamards⟩) := by
      apply QState.ext'
      · intro b; rw [a3.1, e2]
      · rw [a3.2.2, e2]
    rw [e3, ← hconj ⟨ψ.re, ψ.hadamards⟩]
  · intro x
    have a1 := hre gs1 ψ
    have a2 := hre lx ψ
    have a3 := hre gs2 (evalC lx ψ)
    have a4 := hre lx.reverse (evalC gs2 (evalC lx ψ))
    rw [a1.2.1, a4.2.1]
    have hhad : ∀ (gs : List (QGate m)) (φ : CState m),
        (evalC gs φ).hadamards = (evalQGates gs ⟨φ.im, φ.hadamards⟩).hadamards := by
      intro gs φ; exact (congrArg QState.hadamards (evalC_parts gs φ).2).symm
    have e2 : (⟨(evalC lx ψ).im, (evalC lx ψ).hadamards⟩ : QState m) =
        evalQGates lx ⟨ψ.im, ψ.hadamards⟩ := QState.ext' (fun b => congrFun a2.2.1 b) (hhad lx ψ)
    have e3 : (⟨(evalC gs2 (evalC lx ψ)).im, (evalC gs2 (evalC lx ψ)).hadamards⟩ : QState m) =
        evalQGates gs2 (evalQGates lx ⟨ψ.im, ψ.hadamards⟩) := by
      apply QState.ext'
      · intro b; rw [a3.2.1, e2]
      · rw [hhad, e2]
    rw [e3, ← hconj ⟨ψ.im, ψ.hadamards⟩]
  · have a1 := hre gs1 ψ
    have a2 := hre lx ψ
    have a3 := hre gs2 (evalC lx ψ)
    have a4 := hre lx.reverse (evalC gs2 (evalC lx ψ))
    rw [a1.2.2, a4.2.2]
    have e2 : (⟨(evalC lx ψ).re, (evalC lx ψ).hadamards⟩ : QState m) =
        evalQGates lx ⟨ψ.re, ψ.hadamards⟩ := QState.ext' (fun b => congrFun a2.1 b) a2.2.2
    have e3 : (⟨(evalC gs2 (evalC lx ψ)).re, (evalC gs2 (evalC lx ψ)).hadamards⟩ : QState m) =
        evalQGates gs2 (evalQGates lx ⟨ψ.re, ψ.hadamards⟩) := by
      apply QState.ext'
      · intro b; rw [a3.1, e2]
      · rw [a3.2.2, e2]
    rw [e3, ← hconj ⟨ψ.re, ψ.hadamards⟩]

private theorem evalQGates_map_liftN_conj {m : Nat} (lx gs1 gs2 : List (QGate m))
    (hconj : ∀ st : QState m, evalQGates gs1 st = evalQGates lx.reverse (evalQGates gs2 (evalQGates lx st))) :
    ∀ (n : Nat) (st : QState (m + n)),
      evalQGates (gs1.map (liftN n)) st =
        evalQGates (lx.map (liftN n)).reverse
          (evalQGates (gs2.map (liftN n)) (evalQGates (lx.map (liftN n)) st))
  | 0, st => by
    have hm : ∀ gs : List (QGate m), gs.map (liftN 0) = gs := fun gs => by
      induction gs with
      | nil => rfl
      | cons g rest ih => simp [liftN]
    rw [hm, hm, hm]
    exact hconj st
  | n + 1, st => by
    have hm : ∀ gs : List (QGate m), gs.map (liftN (n + 1)) = (gs.map (liftN n)).map liftGate :=
      fun gs => by rw [List.map_map]; rfl
    rw [hm gs1, hm gs2, hm lx]
    exact evalQGates_map_liftGate_conj (lx.map (liftN n)) (gs1.map (liftN n)) (gs2.map (liftN n))
      (evalQGates_map_liftN_conj lx gs1 gs2 hconj n) st

/-! ## 3. `loadNrQ N w` and conjugation of `testGates` and `buildK` -/

/-- Compiled `X`-gate loader for `N` into `icNr w` on `w + kIC w + 1` wires. -/
def loadNrQ (N w : Nat) : List (QGate (w + kIC w + 1)) :=
  compile (w + kIC w + 1) (loadG (icNr w) N (w + 1))

private theorem compile_loadG_isXIn (m : Nat) :
    ∀ (b V len : Nat), b + len ≤ m →
      ∀ g ∈ compile m (loadG b V len), isXIn (fun i => b ≤ i ∧ i < b + len) g
  | _, _, 0, _, _, hg => by simp [loadG, compile] at hg
  | b, V, len + 1, hbm, g, hg => by
    simp only [loadG, compile, List.flatMap_append, List.mem_append] at hg
    rcases hg with h1 | h2
    · cases hb : natBit V 0
      · simp [hb] at h1
      · simp only [hb, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          AG.toQ] at h1
        have hlt : b < m := by omega
        simp only [hlt, ↓reduceDIte, List.mem_singleton] at h1
        subst h1
        simp only [isXIn]
        exact ⟨Nat.le_refl b, by omega⟩
    · have ih := compile_loadG_isXIn m (b + 1) (V / 2) len (by omega) g h2
      cases g with
      | x t =>
        simp only [isXIn] at ih ⊢
        omega
      | cnot _ _ _ => exact False.elim ih
      | toffoli _ _ _ _ _ => exact False.elim ih
      | h _ => exact False.elim ih

theorem loadNrQ_isXIn (N w : Nat) :
    ∀ g ∈ loadNrQ N w, isXIn (fun i => icNr w ≤ i ∧ i < icNr w + (w + 1)) g := by
  have hle : icNr w + (w + 1) ≤ w + kIC w + 1 := by
    have := ic_Nr_end_le_kIC w; omega
  exact compile_loadG_isXIn (w + kIC w + 1) (icNr w) N (w + 1) hle

private theorem compile_loadG_reverse (m : Nat) :
    ∀ (b V len : Nat), b + len ≤ m →
      compile m (loadG b V len).reverse = (compile m (loadG b V len)).reverse
  | _, _, 0, _ => rfl
  | b, V, len + 1, hbm => by
    simp only [loadG, List.reverse_append, compile, List.flatMap_append]
    have ih := compile_loadG_reverse m (b + 1) (V / 2) len (by omega)
    unfold compile at ih
    rw [ih]
    cases natBit V 0
    · simp
    · simp only [↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, AG.toQ]
      have hlt : b < m := by omega
      simp [hlt]

theorem ctrlUICReg_eq_wrap_NA (N j w : Nat) :
    ctrlUICReg N j w = loadNrQ N w ++ ctrlUICRegNA j w ++ (loadNrQ N w).reverse := by
  unfold ctrlUICReg ctrlUICRegNA loadNrQ
  rw [mulLICReg_eq_wrap_NA]
  simp only [compile, List.flatMap_append]
  have hrev := compile_loadG_reverse (w + kIC w + 1) (icNr w) N (w + 1)
    (by have := ic_Nr_end_le_kIC w; omega)
  unfold compile at hrev
  rw [hrev]

theorem testGates_conj_NA (N w : Nat) (t : Nat × Bool) (st : QState ((w + kIC w) + 1 + 1)) :
    evalQGates (testGates (fun K => ctrlUICReg N (Nat.log2 K) w) t) st =
      evalQGates ((loadNrQ N w).map liftGate).reverse
        (evalQGates (testGates (fun K => ctrlUICRegNA (Nat.log2 K) w) t)
          (evalQGates ((loadNrQ N w).map liftGate) st)) := by
  set L := (loadNrQ N w).map liftGate
  have hL_isX : ∀ g ∈ L, isXIn (fun k => 2 ≤ k) g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    have h0 := loadNrQ_isXIn N w g0 hg0
    cases g0 with
    | x u =>
      simp only [liftGate, isXIn, Fin.val_succ] at h0 ⊢
      have : icNr w = 1 := rfl
      omega
    | cnot _ _ _ => exact False.elim h0
    | toffoli _ _ _ _ _ => exact False.elim h0
    | h _ => exact False.elim h0
  have hcomm_lt2 : ∀ (gs : List (QGate ((w + kIC w) + 1 + 1))),
      (∀ g ∈ gs, ∀ i : Fin ((w + kIC w) + 1 + 1), 2 ≤ i.val → ¬ touchesWire i g) →
      ∀ s, evalQGates gs (evalQGates L s) = evalQGates L (evalQGates gs s) :=
    fun gs hgs s => evalQGates_xList_comm L gs hL_isX hgs s
  have hwrap : ((ctrlUICReg N (Nat.log2 t.1) w).map liftGate) =
      L ++ ((ctrlUICRegNA (Nat.log2 t.1) w).map liftGate) ++ L.reverse := by
    rw [ctrlUICReg_eq_wrap_NA, List.map_append, List.map_append, List.map_reverse]
  have hH1 : ∀ g ∈ ([liftGate (hC (w + kIC w))] : List (QGate ((w + kIC w) + 1 + 1))),
      ∀ i : Fin ((w + kIC w) + 1 + 1), 2 ≤ i.val → ¬ touchesWire i g := by
    intro g hg i hi ht
    simp only [List.mem_singleton] at hg; subst hg
    simp only [hC, liftGate, touchesWire] at ht
    have : i.val = 1 := by rw [ht]; rfl
    omega
  cases hb : t.2 with
  | false =>
    simp only [testGates, hb, Bool.false_eq_true, ↓reduceIte, cosTest,
      List.map_append, List.map_cons, List.map_nil]
    rw [hwrap]
    simp only [evalQGates_append]
    rw [← hcomm_lt2 [liftGate (hC (w + kIC w))] hH1 st]
    have hcomm_rev : ∀ s,
        evalQGates [liftGate (hC (w + kIC w))] (evalQGates L.reverse s) =
          evalQGates L.reverse (evalQGates [liftGate (hC (w + kIC w))] s) :=
      fun s => evalQGates_xList_comm L.reverse [liftGate (hC (w + kIC w))]
        (fun g hg => hL_isX g (List.mem_reverse.mp hg)) hH1 s
    rw [hcomm_rev]
  | true =>
    simp only [testGates, hb, ↓reduceIte, sinTest]
    rw [hwrap]
    simp only [evalQGates_append]
    have hpre : ∀ g ∈ ([liftGate (hC (w + kIC w))] ++ cSdag (0 : Fin (w + kIC w + 1))),
        ∀ i : Fin ((w + kIC w) + 1 + 1), 2 ≤ i.val → ¬ touchesWire i g := by
      intro g hg i hi ht
      simp only [List.mem_append, cSdag, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · simp only [hC, liftGate, touchesWire] at ht
        have : i.val = 1 := by rw [ht]; rfl
        omega
      · simp only [touchesWire] at ht
        rcases ht with rfl | rfl <;> simp at hi
      · simp only [touchesWire] at ht; subst ht; simp at hi
      · simp only [touchesWire] at ht
        rcases ht with rfl | rfl <;> simp at hi
      · simp only [touchesWire] at ht; subst ht; simp at hi
    have hpre_eq : evalQGates (cSdag (0 : Fin (w + kIC w + 1)))
          (evalQGates [liftGate (hC (w + kIC w))] (evalQGates L st)) =
        evalQGates L (evalQGates (cSdag (0 : Fin (w + kIC w + 1)))
          (evalQGates [liftGate (hC (w + kIC w))] st)) := by
      have hc := hcomm_lt2 ([liftGate (hC (w + kIC w))] ++ cSdag (0 : Fin (w + kIC w + 1))) hpre st
      simpa only [evalQGates_append] using hc
    rw [← hpre_eq]
    have hcomm_rev : ∀ s,
        evalQGates [liftGate (hC (w + kIC w))] (evalQGates L.reverse s) =
          evalQGates L.reverse (evalQGates [liftGate (hC (w + kIC w))] s) :=
      fun s => evalQGates_xList_comm L.reverse [liftGate (hC (w + kIC w))]
        (fun g hg => hL_isX g (List.mem_reverse.mp hg)) hH1 s
    rw [hcomm_rev]

/-- `loadNrQ N w` lifted past the imaginary wire `I` and the `n` measurement wires. -/
def loadNrLifted (N w n : Nat) : List (QGate ((w + kIC w) + 1 + 1 + n)) :=
  ((loadNrQ N w).map liftGate).map (liftN n)

private theorem loadNrLifted_isXIn (N w n : Nat) :
    ∀ g ∈ loadNrLifted N w n,
      isXIn (fun k => n + 1 + icNr w ≤ k ∧ k < n + 1 + icNr w + (w + 1)) g := by
  intro g hg
  obtain ⟨g1, hg1, rfl⟩ := List.mem_map.mp hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg1
  have h0 := loadNrQ_isXIn N w g0 hg0
  have h1 := isXIn_liftGate h0
  have h2 := isXIn_liftN n h1
  cases h : liftN n (liftGate g0) with
  | x t =>
    rw [h] at h2
    simp only [isXIn] at h2 ⊢
    omega
  | cnot _ _ _ => rw [h] at h2; exact False.elim h2
  | toffoli _ _ _ _ _ => rw [h] at h2; exact False.elim h2
  | h _ => rw [h] at h2; exact False.elim h2

private theorem loadNrLifted_succ (N w n : Nat) :
    loadNrLifted N w (n + 1) = (loadNrLifted N w n).map liftGate := by
  simp only [loadNrLifted, List.map_map]
  rfl

theorem buildK_conj_NA (N w : Nat) :
    ∀ (ts : List (Nat × Bool)) (st : QState ((w + kIC w) + 1 + 1 + ts.length)),
      evalQGates (buildK (fun K => ctrlUICReg N (Nat.log2 K) w) ts) st =
        evalQGates (loadNrLifted N w ts.length).reverse
          (evalQGates (buildK (fun K => ctrlUICRegNA (Nat.log2 K) w) ts)
            (evalQGates (loadNrLifted N w ts.length) st))
  | [], st => by
    simp only [buildK, evalQGates, List.foldl_nil]
    exact (evalQGates_xList_cancel_right (loadNrLifted N w 0) (loadNrLifted_isXIn N w 0) st).symm
  | t :: ts, st => by
    simp only [buildK, List.length_cons, evalQGates_append]
    -- Step 1: conjugate `testGates` lifted by `ts.length + 1`
    have hstep1 := evalQGates_map_liftN_conj ((loadNrQ N w).map liftGate)
      (testGates (fun K => ctrlUICReg N (Nat.log2 K) w) t)
      (testGates (fun K => ctrlUICRegNA (Nat.log2 K) w) t)
      (testGates_conj_NA N w t) (ts.length + 1) st
    change evalQGates (List.map (liftN (ts.length + 1)) (testGates (fun K => ctrlUICReg N (Nat.log2 K) w) t)) st =
      evalQGates (loadNrLifted N w (ts.length + 1)).reverse
        (evalQGates (List.map (liftN (ts.length + 1)) (testGates (fun K => ctrlUICRegNA (Nat.log2 K) w) t))
          (evalQGates (loadNrLifted N w (ts.length + 1)) st)) at hstep1
    rw [hstep1]
    -- Step 2: commute `swapGates` past `(loadNrLifted N w (ts.length + 1)).reverse`
    have hswap_disj : ∀ g ∈ swapGates (w + kIC w) ts.length,
        ∀ i : Fin ((w + kIC w) + 1 + 1 + (ts.length + 1)),
          (ts.length + 1 + 1 + icNr w ≤ i.val ∧ i.val < ts.length + 1 + 1 + icNr w + (w + 1)) →
          ¬ touchesWire i g := by
      intro g hg i hi ht
      simp only [swapGates, List.mem_cons, List.not_mem_nil, or_false] at hg
      have hNr : icNr w = 1 := rfl
      have hw : (wIdx (w + kIC w) ts.length).succ.val = ts.length + 2 := by
        simp [Fin.val_succ, wIdx_val]
      rcases hg with rfl | rfl
      · simp only [touchesWire] at ht
        rcases ht with rfl | rfl
        · omega
        · simp only [Fin.val_zero] at hi; omega
      · simp only [touchesWire] at ht
        rcases ht with rfl | rfl
        · simp only [Fin.val_zero] at hi; omega
        · omega
    have hL_rev_isX : ∀ g ∈ (loadNrLifted N w (ts.length + 1)).reverse,
        isXIn (fun k => ts.length + 1 + 1 + icNr w ≤ k ∧ k < ts.length + 1 + 1 + icNr w + (w + 1)) g :=
      fun g hg => loadNrLifted_isXIn N w (ts.length + 1) g (List.mem_reverse.mp hg)
    rw [evalQGates_xList_comm (loadNrLifted N w (ts.length + 1)).reverse
      (swapGates (w + kIC w) ts.length) hL_rev_isX hswap_disj]
    -- Step 3: conjugate the recursive `(buildK ... ts).map liftGate`
    have hstep3 := evalQGates_map_liftGate_conj (loadNrLifted N w ts.length)
      (buildK (fun K => ctrlUICReg N (Nat.log2 K) w) ts)
      (buildK (fun K => ctrlUICRegNA (Nat.log2 K) w) ts)
      (buildK_conj_NA N w ts)
    rw [← loadNrLifted_succ N w ts.length] at hstep3
    rw [hstep3]
    -- Cancel inner `loadNrLifted` and `(loadNrLifted).reverse`
    rw [evalQGates_xList_cancel_left (loadNrLifted N w (ts.length + 1))
      (loadNrLifted_isXIn N w (ts.length + 1))]

/-! ## 4. Commutation with `hadamardA` and invariance of `jointWeightA` -/

private theorem hadamardAAux_disj_Nr (w n : Nat) :
    ∀ (k : Nat) (hk : k ≤ w) (g : QGate ((w + kIC w) + 1 + 1 + n)),
      g ∈ hadamardAAux w n k hk →
      ∀ i : Fin ((w + kIC w) + 1 + 1 + n),
        (n + 1 + icNr w ≤ i.val ∧ i.val < n + 1 + icNr w + (w + 1)) →
        ¬ touchesWire i g
  | 0, _, _, hg, _, _, _ => by simp [hadamardAAux] at hg
  | k + 1, hk, g, hg, i, hi, ht => by
    simp only [hadamardAAux, List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    · exact hadamardAAux_disj_Nr w n k (by omega) g h1 i hi ht
    · simp only [touchesWire] at ht
      have hval : i.val = n + 1 + icAb w + k := by rw [ht]; rfl
      have hle := ic_Nr_end_le_Ab w
      omega

theorem hadamardA_comm_loadNrLifted (N w n : Nat) (st : QState ((w + kIC w) + 1 + 1 + n)) :
    evalQGates (hadamardA w n) (evalQGates (loadNrLifted N w n) st) =
      evalQGates (loadNrLifted N w n) (evalQGates (hadamardA w n) st) :=
  evalQGates_xList_comm (loadNrLifted N w n) (hadamardA w n)
    (loadNrLifted_isXIn N w n)
    (fun g hg => hadamardAAux_disj_Nr w n w (Nat.le_refl w) g hg) st

private theorem sumOver_flip {M : Nat} :
    ∀ (t : Fin M) (f : Bits M → Nat),
      sumOver M (fun x => f (x.flip t)) = sumOver M f := by
  induction M with
  | zero => intro t; exact Fin.elim0 t
  | succ M ih =>
    intro t f
    cases t using Fin.cases with
    | zero =>
      simp only [sumOver, flip_cons_zero]
      exact Nat.add_comm _ _
    | succ t' =>
      simp only [sumOver, flip_cons_succ]
      rw [ih t' (fun rest => f (.cons false rest)), ih t' (fun rest => f (.cons true rest))]

private theorem withPrefix_flip_ge {k : Nat} :
    ∀ (os : List Bool) (n : Nat) (x : Bits k) (t : Fin (k + n)) (hge : n ≤ t.val),
      (withPrefix os n x).flip t = withPrefix os n (x.flip ⟨t.val - n, by omega⟩)
  | _, 0, x, t, _ => by
    simp only [withPrefix, Nat.sub_zero]
    exact congrArg x.flip (Fin.ext rfl)
  | [], n + 1, x, t, hge => by
    cases t using Fin.cases with
    | zero => exact absurd hge (by simp)
    | succ t' =>
      simp only [withPrefix, flip_cons_succ]
      congr 1
      have hge' : n ≤ t'.val := by simp [Fin.val_succ] at hge; omega
      have hsub : (t'.succ.val - (n + 1)) = t'.val - n := by simp [Fin.val_succ]
      simpa [hsub] using withPrefix_flip_ge [] n x t' hge'
  | o :: os, n + 1, x, t, hge => by
    cases t using Fin.cases with
    | zero => exact absurd hge (by simp)
    | succ t' =>
      simp only [withPrefix, flip_cons_succ]
      congr 1
      have hge' : n ≤ t'.val := by simp [Fin.val_succ] at hge; omega
      have hsub : (t'.succ.val - (n + 1)) = t'.val - n := by simp [Fin.val_succ]
      simpa [hsub] using withPrefix_flip_ge os n x t' hge'

theorem jointWeightA_evalQGates_xList (w n a : Nat) (os : List Bool)
    (lx : List (QGate ((w + kIC w) + 1 + 1 + n)))
    (hP : ∀ g ∈ lx, isXIn (fun k => n + 1 + icNr w ≤ k ∧ k < n + 1 + icNr w + (w + 1)) g) :
    ∀ st : QState ((w + kIC w) + 1 + 1 + n),
      jointWeightA w n a os (evalQGates lx st) = jointWeightA w n a os st := by
  induction lx with
  | nil => intro _; rfl
  | cons g rest ih =>
    intro st
    have hg := hP g List.mem_cons_self
    have hrest : ∀ g' ∈ rest, isXIn (fun k => n + 1 + icNr w ≤ k ∧ k < n + 1 + icNr w + (w + 1)) g' :=
      fun g' h => hP g' (List.mem_cons_of_mem _ h)
    cases g with
    | x t =>
      rw [evalQGates_cons, ih hrest (applyQGate (.x t) st)]
      unfold jointWeightA
      have hge : n ≤ t.val := by simp only [isXIn] at hg; omega
      set t' : Fin ((w + kIC w) + 1 + 1) := ⟨t.val - n, by omega⟩
      have hrew : ∀ x : Bits ((w + kIC w) + 1 + 1),
          (if inBranchA w n a (withPrefix os n x) then
            ((applyQGate (.x t) st).amp (withPrefix os n x)).natAbs ^ 2 else 0) =
          (if inBranchA w n a (withPrefix os n (x.flip t')) then
            (st.amp (withPrefix os n (x.flip t'))).natAbs ^ 2 else 0) := by
        intro x
        simp only [applyQGate, withPrefix_flip_ge os n x t hge]
        have hbr : inBranchA w n a (withPrefix os n (x.flip t')) ↔
            inBranchA w n a (withPrefix os n x) := by
          rw [← withPrefix_flip_ge os n x t hge]
          have hdisj : ¬ (n + 1 + icAb w ≤ t.val ∧ t.val < n + 1 + icAb w + w) := by
            have := ic_Nr_end_le_Ab w
            simp only [isXIn] at hg
            omega
          exact inBranchA_set_outside hdisj (withPrefix os n x) !( (withPrefix os n x).get t )
        simp only [hbr, t']
      calc sumOver ((w + kIC w) + 1 + 1)
            (fun x => if inBranchA w n a (withPrefix os n x) then
              ((applyQGate (.x t) st).amp (withPrefix os n x)).natAbs ^ 2 else 0)
          = sumOver ((w + kIC w) + 1 + 1)
              (fun x => if inBranchA w n a (withPrefix os n (x.flip t')) then
                (st.amp (withPrefix os n (x.flip t'))).natAbs ^ 2 else 0) :=
            sumOver_congr hrew
        _ = sumOver ((w + kIC w) + 1 + 1)
              (fun x => if inBranchA w n a (withPrefix os n x) then
                (st.amp (withPrefix os n x)).natAbs ^ 2 else 0) :=
            sumOver_flip t' (fun x => if inBranchA w n a (withPrefix os n x) then
              (st.amp (withPrefix os n x)).natAbs ^ 2 else 0)
    | cnot _ _ _ => exact False.elim hg
    | toffoli _ _ _ _ _ => exact False.elim hg
    | h _ => exact False.elim hg

/-! ## 5. Classical-`N`-free `baseSelectCircuitNA` and `kRunCircuitNA` -/

/-- Single-run wire count for `baseSelectCircuitNA w L S` (independent of classical `N`). -/
abbrev step1WiresNA (w L S : Nat) : Nat :=
  (w + kIC w) + 1 + 1 + (kitSched S L).length

/-- **Classical-`N`-free Stage 4 Step 1 circuit:** Hadamard superposition on `icAb w` followed by
    `buildK` with register-sourced `ctrlUICRegNA`. Depends ONLY on `(w, L, S)`. -/
def baseSelectCircuitNA (w L S : Nat) : List (QGate (step1WiresNA w L S)) :=
  hadamardA w (kitSched S L).length ++
    buildK (fun K => ctrlUICRegNA (Nat.log2 K) w) (kitSched S L)

/-- Initial computational basis state for `baseSelectCircuitNA`: `|N⟩` pre-loaded in `icNr w`,
    `|0⟩` in `icAb w`, `|1⟩` in `icData w`, `|0⟩` everywhere else. -/
def baseSelectInitNA (N w n : Nat) : QState ((w + kIC w) + 1 + 1 + n) :=
  evalQGates (loadNrLifted N w n) (baseSelectInit w n)

/-- Final quantum state of `baseSelectCircuitNA w L S` starting from `baseSelectInitNA`. -/
def baseSelectStateNA (N w L S : Nat) : QState (step1WiresNA w L S) :=
  evalQGates (baseSelectCircuitNA w L S) (baseSelectInitNA N w (kitSched S L).length)

/-- **PROVED.** Exact state conjugation: running classical-`N`-free `baseSelectCircuitNA`
    from `|N⟩`-loaded `baseSelectInitNA` yields `loadNrLifted` applied to `baseSelectState`. -/
theorem baseSelectStateNA_eq (N w S : Nat) :
    baseSelectStateNA N w (numLevels N) S =
      evalQGates (loadNrLifted N w (kitSched S (numLevels N)).length) (baseSelectState N w S) := by
  unfold baseSelectStateNA baseSelectCircuitNA baseSelectInitNA baseSelectState baseSelectCircuit
  simp only [evalQGates_append]
  rw [hadamardA_comm_loadNrLifted N w (kitSched S (numLevels N)).length (baseSelectInit w _)]
  have hb := buildK_conj_NA N w (kitSched S (numLevels N))
    (evalQGates (hadamardA w (kitSched S (numLevels N)).length) (baseSelectInit w _))
  rw [hb, evalQGates_xList_cancel_left (loadNrLifted N w (kitSched S (numLevels N)).length)
    (loadNrLifted_isXIn N w _)]

theorem jointWeightA_baseSelectStateNA (N w S a : Nat) (os : List Bool) :
    jointWeightA w (kitSched S (numLevels N)).length a os (baseSelectStateNA N w (numLevels N) S) =
      jointWeightA w (kitSched S (numLevels N)).length a os (baseSelectState N w S) := by
  rw [baseSelectStateNA_eq]
  exact jointWeightA_evalQGates_xList w (kitSched S (numLevels N)).length a os
    (loadNrLifted N w _) (loadNrLifted_isXIn N w _) (baseSelectState N w S)

theorem baseSelectStateNA_hadamards (N w S : Nat) :
    (baseSelectStateNA N w (numLevels N) S).hadamards = (baseSelectState N w S).hadamards := by
  rw [baseSelectStateNA_eq]
  exact evalQGates_xList_hadamards (loadNrLifted N w _) (loadNrLifted_isXIn N w _) _

/-- **Classical-`N`-free Stage 4 Step 2 packed circuit:** `K` independent copies of
    `baseSelectCircuitNA w L S`. Depends ONLY on `(w, L, S, K)` (zero classical `N`,
    zero classical `a`, zero classical random tape). -/
def kRunCircuitNA (w L S K : Nat) : List (QGate (step1WiresNA w L S * K)) :=
  packCircuit (baseSelectCircuitNA w L S) K

/-- Initial computational basis state for `kRunCircuitNA`: `K` copies with `|N⟩` in each `icNr w`. -/
def kRunInitNA (N w L S K : Nat) : QState (step1WiresNA w L S * K) :=
  packState (baseSelectInitNA N w (kitSched S L).length) K

/-- Final quantum state of `kRunCircuitNA w L S K`. -/
def kRunStateNA (N w L S K : Nat) : QState (step1WiresNA w L S * K) :=
  evalQGates (kRunCircuitNA w L S K) (kRunInitNA N w L S K)

theorem kRunStateNA_eq_pack (N w L S K : Nat) :
    kRunStateNA N w L S K = packState (baseSelectStateNA N w L S) K :=
  evalQGates_packCircuit _ _ K

theorem kJointWeight_kRunStateNA (N w S K : Nat) (runs : List (Nat × List Bool))
    (hruns : runs.length = K) :
    kJointWeight N w S K runs (kRunStateNA N w (numLevels N) S K) =
      kJointWeight N w S K runs (kRunState N w S K) := by
  rw [kRunStateNA_eq_pack, kRunState_eq_pack,
      kJointWeight_packState N w S (baseSelectStateNA N w (numLevels N) S) K runs hruns,
      kJointWeight_packState N w S (baseSelectState N w S) K runs hruns]
  congr 1
  apply List.map_congr_left
  intro r _
  exact jointWeightA_baseSelectStateNA N w S r.1 r.2

theorem kRunStateNA_hadamards (N w S K : Nat) :
    (kRunStateNA N w (numLevels N) S K).hadamards = (kRunState N w S K).hadamards := by
  rw [kRunStateNA_eq_pack, kRunState_eq_pack, packState_hadamards, packState_hadamards,
      baseSelectStateNA_hadamards]

/-! ## 6. Ordered-field probability laws and `≥ 2/3` amplified factoring for `kRunCircuitNA` -/

/-- Single-run joint probability law of `baseSelectCircuitNA`. -/
noncomputable def jointLawANA {F : Type} [Field F] (N w S a : Nat) (os : List Bool) : F :=
  letI := Semiring.natCast (α := F)
  ((jointWeightA w (kitSched S (numLevels N)).length a os (baseSelectStateNA N w (numLevels N) S) : Nat) : F) /
    ((2 ^ (baseSelectStateNA N w (numLevels N) S).hadamards : Nat) : F)

theorem jointLawANA_eq {F : Type} [Field F] (N w S a : Nat) (os : List Bool) :
    jointLawANA (F := F) N w S a os = jointLawA (F := F) N w S a os := by
  unfold jointLawANA jointLawA
  rw [jointWeightA_baseSelectStateNA, baseSelectStateNA_hadamards]

/-- `K`-run joint probability law of `kRunCircuitNA`. -/
noncomputable def kJointLawNA {F : Type} [Field F] (N w S K : Nat)
    (runs : List (Nat × List Bool)) : F :=
  letI := Semiring.natCast (α := F)
  ((kJointWeight N w S K runs (kRunStateNA N w (numLevels N) S K) : Nat) : F) /
    ((2 ^ (kRunStateNA N w (numLevels N) S K).hadamards : Nat) : F)

theorem kJointLawNA_eq {F : Type} [Field F] (N w S K : Nat) (runs : List (Nat × List Bool))
    (hruns : runs.length = K) :
    kJointLawNA (F := F) N w S K runs = kJointLaw (F := F) N w S K runs := by
  unfold kJointLawNA kJointLaw
  rw [kJointWeight_kRunStateNA N w S K runs hruns, kRunStateNA_hadamards]

section ProbNA
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

private theorem kRunSum_congr_local (w n : Nat) :
    ∀ (K : Nat) (f g : List (Nat × List Bool) → F),
      (∀ runs, runs.length = K → f runs = g runs) →
      kRunSum w n K f = kRunSum w n K g
  | 0, _, _, h => h [] rfl
  | K + 1, f, g, h => by
    simp only [kRunSum]
    apply fsum_congr; intro a _
    apply ssum_congr; intro os _
    exact kRunSum_congr_local w n K _ _ (fun runs hl => h ((a, os) :: runs) (by simp [hl]))

/-- **PROVED.** Single-run factoring probability for classical-`N`-free `baseSelectCircuitNA`. -/
theorem stage4_random_base_single_run_NA (T : TrigModel F) {N m n w : Nat}
    (hNeq : N = m * n) (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime m n)
    (hNw : N ≤ 2 ^ w) (hTight : 2 ^ (w - 1) < N)
    (S μ : Nat) (hL : 24 * numLevels N ≤ 2 ^ μ) (hS : 256 * μ ≤ S) :
    ((5 / 24 : F) / ((Nat.log2 N + 1 : Nat) : F)) ≤
      fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
        jointLawANA (F := F) N w S a os * ind (FactorSuccess T N S a os))) (2 ^ w) ∧
    ∀ a os, FactorSuccess T N S a os → ∃ g, 2 ≤ g ∧ g < N ∧ g ∣ N := by
  have h := stage4_random_base_single_run (F := F) T hNeq hm hn hcop hNw hTight S μ hL hS
  refine ⟨?_, h.2⟩
  have heq : fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
        jointLawANA (F := F) N w S a os * ind (FactorSuccess T N S a os))) (2 ^ w) =
      fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
        jointLawA (F := F) N w S a os * ind (FactorSuccess T N S a os))) (2 ^ w) := by
    apply fsum_congr; intro a _
    apply ssum_congr; intro os _
    rw [jointLawANA_eq]
  rw [heq]
  exact h.1

/-- **PROVED.** `≥ 2/3` amplified factoring success for the single packed, classical-`N`-free,
    classical-`a`-free circuit `kRunCircuitNA w (numLevels N) S (10 * (Nat.log2 N + 1))`. -/
theorem stage4_krunNA_amplified_factoring (T : TrigModel F) {N m n w : Nat}
    (hNeq : N = m * n) (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime m n)
    (hNw : N ≤ 2 ^ w) (hTight : 2 ^ (w - 1) < N)
    (S μ : Nat) (hL : 24 * numLevels N ≤ 2 ^ μ) (hS : 256 * μ ≤ S) :
    let K := 10 * (Nat.log2 N + 1)
    (2 / 3 : F) ≤
      kRunSum w (kitSched S (numLevels N)).length K (fun runs =>
        kJointLawNA (F := F) N w S K runs *
        ind (∃ r ∈ runs, FactorSuccess T N S r.1 r.2)) ∧
    ∀ runs : List (Nat × List Bool), (∃ r ∈ runs, FactorSuccess T N S r.1 r.2) →
      ∃ g, 2 ≤ g ∧ g < N ∧ g ∣ N := by
  have h := stage4_krun_amplified_factoring (F := F) T hNeq hm hn hcop hNw hTight S μ hL hS
  refine ⟨?_, h.2⟩
  set K := 10 * (Nat.log2 N + 1)
  have heq : kRunSum w (kitSched S (numLevels N)).length K (fun runs =>
        kJointLawNA (F := F) N w S K runs *
        ind (∃ r ∈ runs, FactorSuccess T N S r.1 r.2)) =
      kRunSum w (kitSched S (numLevels N)).length K (fun runs =>
        kJointLaw (F := F) N w S K runs *
        ind (∃ r ∈ runs, FactorSuccess T N S r.1 r.2)) := by
    apply kRunSum_congr_local; intro runs hl
    rw [kJointLawNA_eq N w S K runs hl]
  rw [heq]
  exact h.1

end ProbNA

/-! ## 7. Polynomial gate bounds and exact Hadamard counts for `baseSelectCircuitNA` / `kRunCircuitNA` -/

private theorem countH_append_local {m : Nat} (a b : List (QGate m)) :
    countH (a ++ b) = countH a + countH b := by
  induction a with
  | nil => simp [countH]
  | cons g rest ih =>
    cases g <;> simp [countH, ih, Nat.add_assoc]

private theorem countH_map_liftGate_local {m : Nat} (gs : List (QGate m)) :
    countH (gs.map liftGate) = countH gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    cases g <;> simp [liftGate, countH, isH, ih]

private theorem countH_map_liftN_local {m : Nat} :
    ∀ (n : Nat) (gs : List (QGate m)), countH (gs.map (liftN n)) = countH gs
  | 0, gs => by
    have : gs.map (liftN 0) = gs := by
      induction gs with
      | nil => rfl
      | cons g rest ih => simp [liftN]
    rw [this]
  | n + 1, gs => by
    have : gs.map (liftN (n + 1)) = (gs.map (liftN n)).map liftGate := by
      rw [List.map_map]; rfl
    rw [this, countH_map_liftGate_local, countH_map_liftN_local n gs]

private theorem baseSelectCircuitNA_length_le_orig (N w S : Nat) :
    (baseSelectCircuitNA w (numLevels N) S).length ≤ (baseSelectCircuit N w S).length := by
  have hbuild : ∀ (ts : List (Nat × Bool)),
      (buildK (fun K => ctrlUICRegNA (Nat.log2 K) w) ts).length ≤
      (buildK (fun K => ctrlUICReg N (Nat.log2 K) w) ts).length := by
    intro ts
    induction ts with
    | nil => exact Nat.le_refl 0
    | cons t ts ih =>
      simp only [buildK, List.length_append, List.length_map]
      have htest : (testGates (fun K => ctrlUICRegNA (Nat.log2 K) w) t).length ≤
          (testGates (fun K => ctrlUICReg N (Nat.log2 K) w) t).length := by
        have hc : (ctrlUICRegNA (Nat.log2 t.1) w).length ≤ (ctrlUICReg N (Nat.log2 t.1) w).length := by
          rw [ctrlUICReg_eq_wrap_NA]; simp only [List.length_append]; omega
        unfold testGates
        cases t.2 <;> simp [cosTest, sinTest] <;> omega
      omega
  unfold baseSelectCircuitNA baseSelectCircuit
  simp only [List.length_append]
  exact Nat.add_le_add_left (hbuild _) _

theorem baseSelectCircuitNA_length_poly (N w S : Nat) (hNw : N ≤ 2 ^ w) :
    (baseSelectCircuitNA w (numLevels N) S).length ≤ w + 9732 * S * (w + 1) ^ 4 :=
  Nat.le_trans (baseSelectCircuitNA_length_le_orig N w S) (baseSelectCircuit_length_poly N w S hNw)

theorem kRunCircuitNA_length_poly (N w S K : Nat) (hNw : N ≤ 2 ^ w) :
    (kRunCircuitNA w (numLevels N) S K).length ≤ K * (w + 9732 * S * (w + 1) ^ 4) := by
  have hpack : ∀ {m : Nat} (gs1 gs2 : List (QGate m)), gs1.length ≤ gs2.length →
      ∀ K : Nat, (packCircuit gs1 K).length ≤ (packCircuit gs2 K).length := by
    intro m gs1 gs2 h K
    induction K with
    | zero => exact Nat.le_refl 0
    | succ K ih =>
      simp only [packCircuit, List.length_append, List.length_map]
      omega
  exact Nat.le_trans (hpack _ _ (baseSelectCircuitNA_length_le_orig N w S) K)
    (kRunCircuit_length_poly N w S K hNw)

theorem baseSelectCircuitNA_countH (w L S : Nat) :
    countH (baseSelectCircuitNA w L S) = w + 6 * L * S := by
  have h0 : ∀ j : Nat, countH (ctrlUICRegNA j w) = 0 := fun j => ctrlUICRegNA_countH j w
  have hcount : countH (buildK (fun K => ctrlUICRegNA (Nat.log2 K) w) (kitSched S L)) = 6 * L * S := by
    have hbuild : ∀ (ts : List (Nat × Bool)),
        countH (buildK (fun K => ctrlUICRegNA (Nat.log2 K) w) ts) =
        ts.foldl (fun acc p => acc + if p.2 then 4 else 2) 0 := by
      intro ts
      have hfold : ∀ (ts : List (Nat × Bool)) (init : Nat),
          ts.foldl (fun acc p => acc + if p.2 then 4 else 2) init =
          init + ts.foldl (fun acc p => acc + if p.2 then 4 else 2) 0 := by
        intro ts; induction ts with
        | nil => intro init; simp
        | cons t ts ih =>
          intro init; simp only [List.foldl_cons, Nat.zero_add]
          rw [ih, ih (if t.2 then 4 else 2)]; omega
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        simp only [buildK, countH_append_local, countH_map_liftN_local, countH_map_liftGate_local]
        have hsw : countH (swapGates (w + kIC w) ts.length) = 0 := rfl
        have ht : countH (testGates (fun K => ctrlUICRegNA (Nat.log2 K) w) t) =
            if t.2 then 4 else 2 := by
          unfold testGates
          cases t.2
          · simp only [Bool.false_eq_true, ↓reduceIte, cosTest, countH_map_liftGate_local,
              countH_append_local, h0]; rfl
          · simp only [↓reduceIte, sinTest, countH_append_local, countH_map_liftGate_local, h0]; rfl
        rw [hsw, ht, ih]
        simp only [List.foldl_cons, Nat.zero_add]
        rw [hfold ts (if t.2 then 4 else 2)]; omega
    have hfold_add : ∀ (l1 l2 : List (Nat × Bool)) (init : Nat),
        (l1 ++ l2).foldl (fun acc p => acc + if p.2 then 4 else 2) init =
        l1.foldl (fun acc p => acc + if p.2 then 4 else 2) init +
        l2.foldl (fun acc p => acc + if p.2 then 4 else 2) 0 := by
      intro l1 l2
      induction l1 with
      | nil =>
        intro init; simp
        have : ∀ (l : List (Nat × Bool)) (a : Nat),
            l.foldl (fun acc p => acc + if p.2 then 4 else 2) a =
            a + l.foldl (fun acc p => acc + if p.2 then 4 else 2) 0 := by
          intro l; induction l with
          | nil => intro a; simp
          | cons x xs ihx =>
            intro a; simp only [List.foldl_cons, Nat.zero_add]
            rw [ihx, ihx (if x.2 then 4 else 2)]; omega
        exact this l2 init
      | cons x xs ih =>
        intro init; simp only [List.cons_append, List.foldl_cons]; exact ih _
    have hrep : ∀ (k : Nat) (t : Nat × Bool),
        (List.replicate k t).foldl (fun acc p => acc + if p.2 then 4 else 2) 0 =
        k * (if t.2 then 4 else 2) := by
      intro k t; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, show t :: List.replicate k t = [t] ++ List.replicate k t from rfl,
            hfold_add, ih]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hsched : ∀ (bl : List (Nat × Bool)),
        (schedTs S bl).foldl (fun acc p => acc + if p.2 then 4 else 2) 0 =
        S * bl.foldl (fun acc p => acc + if p.2 then 4 else 2) 0 := by
      intro bl; induction bl with
      | nil => rfl
      | cons t bl ih =>
        simp only [schedTs]
        rw [hfold_add, hrep, ih]
        have h1 : (t :: bl).foldl (fun acc p => acc + if p.2 then 4 else 2) 0 =
            (if t.2 then 4 else 2) + bl.foldl (fun acc p => acc + if p.2 then 4 else 2) 0 := by
          have := hfold_add [t] bl 0; simpa using this
        rw [h1, Nat.mul_add]
    have hblocks : ∀ (j n : Nat),
        (kitBlocks j n).foldl (fun acc p => acc + if p.2 then 4 else 2) 0 = 6 * n := by
      intro j n; induction n generalizing j with
      | zero => rfl
      | succ n ih =>
        simp only [kitBlocks]
        rw [show (2 ^ j, false) :: (2 ^ j, true) :: kitBlocks (j + 1) n =
            [(2 ^ j, false), (2 ^ j, true)] ++ kitBlocks (j + 1) n from rfl, hfold_add, ih (j + 1)]
        simp; omega
    unfold kitSched
    rw [hbuild, hsched, hblocks, Nat.mul_comm]
  unfold baseSelectCircuitNA
  rw [countH_append_local, hcount]
  have hH : ∀ (k : Nat) (hk : k ≤ w), countH (hadamardAAux w (kitSched S L).length k hk) = k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; simp only [hadamardAAux, countH_append_local, ih (by omega)]; rfl
  rw [hadamardA, hH w (Nat.le_refl w)]

theorem kRunCircuitNA_countH (w L S K : Nat) :
    countH (kRunCircuitNA w L S K) = K * (w + 6 * L * S) := by
  unfold kRunCircuitNA
  rw [packCircuit_countH, baseSelectCircuitNA_countH]

end BaseSelectNA
end Stage4
end PvsBQP
