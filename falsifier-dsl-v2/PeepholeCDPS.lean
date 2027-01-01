import CommNormCDPS

/-!
# PeepholeCDPS: a bounded-window exact-identity normalizer in front of `commNormalizeGenFam` / `maxCDPS`

`CommNormCDPS.lean` placed a commutation-aware pair-cancellation pass (`commCancel`) in front of
`maxCDPS` and exhibited `conjRejectWitness`: an exact `n`-bit parity circuit padded with the
non-commuting conjugation identities
- `H 0; CNOT 0 1; X 0; CNOT 0 1; X 0; X 1; H 0` (7 gates on 2 constant wires), and
- `Toffoli 1 2 0; X 1; Toffoli 1 2 0; X 1; CNOT 2 0` (5 gates on 3 constant wires).

Because neither adjacent cancellation nor commuting-gate slides can remove a single gate from
these gadgets, `commUnionCDPS` still rejects `conjRejectWitness`.

This file adds a **bounded-window peephole identity normalizer** (`peephole maxWin maxWires`,
instantiated at `maxWin = 7`, `maxWires = 3`) and composes it with `commNormalizeGenFam` in
front of `maxCDPS`:

1. **Exact local simulator (`BitTree`, `evalQGatesTree`, `isLocalIdentity`):**
   Evaluates any local gate list `gs : List (QGate p)` over all `2^p` computational basis states
   using an eager binary-tree representation of exact integer amplitudes (`BitTree p`), supporting
   all four gates (`X`, `CNOT`, `Toffoli`, `H`) and exact dyadic `H`-rescaling (`scalePow2 k`
   with `2 * k = countH gs`). By linearity of `evalQGates`, passing on all `2^p` basis states
   implies `evalQGates gs st = scalePow2 (countH gs / 2) st` for every `st : QState p`.
2. **Slice-lifting lemma (`patch`, `sliceState`, `evalQGates_map_of_isLocalIdentity`):**
   Lifts any local `p`-qubit identity along an injective wire embedding `emb : Fin p → Fin m`
   to an unconditional `m`-qubit identity on `QState m`.
3. **All-register-size window checker (`isIdentityWindow`, `peephole`):**
   For a contiguous window of at most `maxWin` gates whose wires are all syntactically `.const`
   (at most `maxWires` distinct wires, sorted as `ws`), checks `isLocalIdentity` on every
   non-empty prefix `ws.take p` (`1 ≤ p ≤ ws.length`). Since the active wires `< m` in a
   strictly increasing list always form a prefix, this certifies that the window evaluates to
   `scalePow2 k` for **every** register size `m : Nat` unconditionally.
4. **Semantic preservation (`peepholeGenFam_inducedLang_iff`):**
   Proves `(peepholeGenFam d).inducedLang x ↔ d.inducedLang x` for every `d : GenFam` and
   `x : List Bool`, and likewise for `peepholeNormGenFam := commNormalizeGenFam ∘ peepholeGenFam`.
5. **Normalized CDPS (`peepholeCDPS`, `peepUnionCDPS`):**
   - `peepholeCDPS` runs `maxCDPS` on `commNormalizeGenFam (peepholeGenFam d)`, inheriting
     soundness and both-ways completeness on its fragment with no bounded-error promise.
   - `peepUnionCDPS := CDPS.union commUnionCDPS peepholeCDPS` conservatively extends
     `commUnionCDPS` (`peepUnion_extends_commUnion`) and **strictly** extends it
     (`peepUnionCDPS_strictly_extends_commUnionCDPS`): `conjRejectWitness` is now accepted by
     `rfl` (`peepUnionCDPS_accepts_conjRejectWitness`).
6. **Honest next horizon (`wideWindowRejectWitness`) and ladder remark:**
   Any fixed window bound `(maxWin, maxWires)` leaves larger-window (or symbolic-wire) identities
   untouched: `wideWindowRejectWitness` pads exact `n`-bit parity with a 10-gate `H`-conjugation
   identity and a 9-gate `Toffoli` identity (both exceeding `maxWin = 7`). Neither `peephole 7 3`
   nor `commCancel` removes a gate, so `peepUnionCDPS` rejects it while it remains exact parity
   in `UniformP` (`not_peepUnionCDPS_rejectImpliesNotUniformP`). Informally, this sits on an
   unbounded syntactic ladder where each fixed-window normalizer can be escaped by a wider or
   longer identity gadget (no formal impossibility theorem is claimed here).

**Caveat:** Completeness of `peepholeCDPS` and `peepUnionCDPS` is per fragment (the preimage of
`maxCDPS.fragment` under the normalizer). A `false` verdict means only that the circuit family
falls outside this normalized union, **never** that its language is outside `UniformP`, and the
`P` vs `BQP` question remains completely open.
-/

namespace PvsBQP
namespace FalsifierDSL

private theorem qstate_ext {m : Nat} {a b : QState m}
    (ha : a.amp = b.amp) (hh : a.hadamards = b.hadamards) : a = b := by
  cases a; cases b; simp_all

/-! ## 1. Eager binary-tree representation of exact local `p`-qubit amplitudes -/

/-- Complete binary tree of depth `p` storing `2^p` exact integer amplitudes.
    Evaluating `applyQGate` via `BitTree.ofFn` eagerly memoizes amplitudes at every gate,
    avoiding exponential blowup from Hadamard branching during kernel reduction. -/
inductive BitTree : Nat → Type where
  | leaf : Int → BitTree 0
  | node : BitTree n → BitTree n → BitTree (n + 1)
  deriving DecidableEq

def BitTree.get : {p : Nat} → BitTree p → Bits p → Int
  | 0, .leaf v, .nil => v
  | _ + 1, .node l _, .cons false bs => l.get bs
  | _ + 1, .node _ r, .cons true bs => r.get bs

def BitTree.ofFn : {p : Nat} → (Bits p → Int) → BitTree p
  | 0, f => .leaf (f .nil)
  | _ + 1, f =>
    .node (BitTree.ofFn (fun bs => f (.cons false bs)))
          (BitTree.ofFn (fun bs => f (.cons true bs)))

theorem BitTree.get_ofFn {p : Nat} (f : Bits p → Int) (bs : Bits p) :
    (BitTree.ofFn f).get bs = f bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [BitTree.ofFn, BitTree.get, ih]

def applyQGateTree {p : Nat} (g : QGate p) (t : BitTree p) : BitTree p :=
  BitTree.ofFn (fun bs => (applyQGate g { amp := t.get, hadamards := 0 }).amp bs)

def evalQGatesTree {p : Nat} (gs : List (QGate p)) (t : BitTree p) : BitTree p :=
  gs.foldl (fun acc g => applyQGateTree g acc) t

private theorem applyQGate_amp_eq {p : Nat} (g : QGate p) {st1 st2 : QState p}
    (h : st1.amp = st2.amp) :
    (applyQGate g st1).amp = (applyQGate g st2).amp := by
  cases g <;> simp [applyQGate, h]

theorem evalQGatesTree_get {p : Nat} (gs : List (QGate p)) (st : QState p) :
    ∀ bs : Bits p, (evalQGatesTree gs (BitTree.ofFn st.amp)).get bs = (evalQGates gs st).amp bs := by
  induction gs generalizing st with
  | nil =>
    intro bs
    simp [evalQGatesTree, evalQGates, BitTree.get_ofFn]
  | cons g gs ih =>
    intro bs
    simp only [evalQGatesTree, evalQGates, List.foldl_cons]
    have hstep : applyQGateTree g (BitTree.ofFn st.amp) = BitTree.ofFn (applyQGate g st).amp := by
      unfold applyQGateTree
      congr 1
      funext u
      have hamp : (BitTree.ofFn st.amp).get = st.amp := funext (BitTree.get_ofFn st.amp)
      exact congrFun (applyQGate_amp_eq g hamp) u
    rw [hstep]
    exact ih (applyQGate g st) bs

/-- Count Hadamard gates in a local gate list. -/
def countH {p : Nat} : List (QGate p) → Nat
  | [] => 0
  | .h _ :: gs => countH gs + 1
  | _ :: gs => countH gs

private theorem applyQGate_hadamards {p : Nat} (g : QGate p) (st : QState p) :
    (applyQGate g st).hadamards = st.hadamards + (match g with | .h _ => 1 | _ => 0) := by
  cases g <;> simp [applyQGate]

theorem evalQGates_hadamards {p : Nat} (gs : List (QGate p)) (st : QState p) :
    (evalQGates gs st).hadamards = st.hadamards + countH gs := by
  induction gs generalizing st with
  | nil => simp [evalQGates, countH]
  | cons g gs ih =>
    simp only [evalQGates, List.foldl_cons]
    rw [show List.foldl (fun acc g => applyQGate g acc) (applyQGate g st) gs =
      evalQGates gs (applyQGate g st) from rfl, ih, applyQGate_hadamards]
    cases g <;> simp [countH] <;> omega

/-- Complete enumeration of all `2^p` computational basis states. -/
def allBits : (p : Nat) → List (Bits p)
  | 0 => [.nil]
  | p + 1 => (allBits p).map (.cons false) ++ (allBits p).map (.cons true)

theorem mem_allBits {p : Nat} (bs : Bits p) : bs ∈ allBits p := by
  induction bs with
  | nil => simp [allBits]
  | cons b rest ih =>
    cases b <;> simp [allBits, ih]

/-- Decidable exact-identity check on a local `p`-qubit circuit: checks that the number of
    Hadamards is even (`2 * k`) and that every computational basis state maps to
    `scalePow2 k (basisState s)`. -/
def isLocalIdentity {p : Nat} (gs : List (QGate p)) : Bool :=
  let h := countH gs
  (h % 2 == 0) &&
    (allBits p).all fun s =>
      evalQGatesTree gs (BitTree.ofFn (basisState s).amp) ==
        BitTree.ofFn (scalePow2 (h / 2) (basisState s)).amp

/-! ## 2. Linearity on `QState p` and soundness of `isLocalIdentity` -/

/-- Exact integer sum over all `2^p` basis states. -/
def sumOverInt : (p : Nat) → (Bits p → Int) → Int
  | 0, f => f .nil
  | p + 1, f =>
    sumOverInt p (fun bs => f (.cons false bs)) +
    sumOverInt p (fun bs => f (.cons true bs))

private theorem sumOverInt_congr {p : Nat} {f g : Bits p → Int} (h : ∀ bs, f bs = g bs) :
    sumOverInt p f = sumOverInt p g := by
  induction p with
  | zero => exact h .nil
  | succ p ih =>
    simp only [sumOverInt]
    rw [ih (fun bs => h (.cons false bs)), ih (fun bs => h (.cons true bs))]

private theorem sumOverInt_zero {p : Nat} : sumOverInt p (fun _ => 0) = 0 := by
  induction p with
  | zero => rfl
  | succ p ih => simp [sumOverInt, ih]

private theorem sumOverInt_add {p : Nat} (f g : Bits p → Int) :
    sumOverInt p (fun bs => f bs + g bs) = sumOverInt p f + sumOverInt p g := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [sumOverInt, ih]
    omega

private theorem sumOverInt_sub {p : Nat} (f g : Bits p → Int) :
    sumOverInt p (fun bs => f bs - g bs) = sumOverInt p f - sumOverInt p g := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [sumOverInt, ih]
    omega

private theorem sumOverInt_delta {p : Nat} (u : Bits p) (f : Bits p → Int) (c : Int) :
    sumOverInt p (fun s => f s * (if u = s then c else 0)) = f u * c := by
  induction u with
  | nil => simp [sumOverInt]
  | cons b rest ih =>
    cases b
    · simp only [sumOverInt]
      have h1 : sumOverInt _ (fun s => f (.cons false s) * (if Bits.cons false rest = Bits.cons false s then c else 0)) =
          f (.cons false rest) * c := by
        simpa using ih (fun s => f (.cons false s))
      have h2 : sumOverInt _ (fun s => f (.cons true s) * (if Bits.cons false rest = Bits.cons true s then c else 0)) = 0 := by
        rw [sumOverInt_congr (g := fun _ => 0) (fun s => by simp), sumOverInt_zero]
      rw [h1, h2, Int.add_zero]
    · simp only [sumOverInt]
      have h1 : sumOverInt _ (fun s => f (.cons false s) * (if Bits.cons true rest = Bits.cons false s then c else 0)) = 0 := by
        rw [sumOverInt_congr (g := fun _ => 0) (fun s => by simp), sumOverInt_zero]
      have h2 : sumOverInt _ (fun s => f (.cons true s) * (if Bits.cons true rest = Bits.cons true s then c else 0)) =
          f (.cons true rest) * c := by
        simpa using ih (fun s => f (.cons true s))
      rw [h1, h2, Int.zero_add]

private theorem applyQGate_linear {p : Nat} (g : QGate p)
    (c : Bits p → Int) (f : Bits p → QState p) (st : QState p)
    (h : ∀ u, st.amp u = sumOverInt p (fun s => c s * (f s).amp u)) :
    ∀ u, (applyQGate g st).amp u = sumOverInt p (fun s => c s * (applyQGate g (f s)).amp u) := by
  intro u
  cases g with
  | x t =>
    simp only [applyQGate]
    exact h (u.flip t)
  | cnot ctrl t hct =>
    simp only [applyQGate]
    cases u.get ctrl <;> simp [h]
  | toffoli c1 c2 t h1 h2 =>
    simp only [applyQGate]
    cases (u.get c1 && u.get c2) <;> simp [h]
  | h t =>
    simp only [applyQGate]
    cases ht : u.get t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h (u.set t false), h (u.set t true), ← sumOverInt_add]
      exact sumOverInt_congr (fun s => by rw [Int.mul_add])
    · simp only [↓reduceIte]
      rw [h (u.set t false), h (u.set t true), ← sumOverInt_sub]
      exact sumOverInt_congr (fun s => by rw [Int.mul_sub])

private theorem evalQGates_linear {p : Nat} (gs : List (QGate p))
    (c : Bits p → Int) (f : Bits p → QState p) (st : QState p)
    (h : ∀ u, st.amp u = sumOverInt p (fun s => c s * (f s).amp u)) :
    ∀ u, (evalQGates gs st).amp u = sumOverInt p (fun s => c s * (evalQGates gs (f s)).amp u) := by
  induction gs generalizing f st with
  | nil =>
    simpa [evalQGates] using h
  | cons g gs ih =>
    intro u
    simp only [evalQGates, List.foldl_cons]
    exact ih (fun s => applyQGate g (f s)) (applyQGate g st)
      (applyQGate_linear g c f st h) u

/-- Soundness of `isLocalIdentity`: if the local check returns `true`, then `evalQGates gs`
    equals `scalePow2 (countH gs / 2)` on every `p`-qubit state. -/
theorem isLocalIdentity_sound {p : Nat} {gs : List (QGate p)}
    (h : isLocalIdentity gs = true) :
    ∀ st : QState p, evalQGates gs st = scalePow2 (countH gs / 2) st := by
  simp only [isLocalIdentity, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨heven, hbasis⟩ := h
  have hcount : countH gs = 2 * (countH gs / 2) := by omega
  have hbasis_amp : ∀ s u : Bits p,
      (evalQGates gs (basisState s)).amp u =
        (scalePow2 (countH gs / 2) (basisState s)).amp u := by
    intro s u
    have hs := hbasis s (mem_allBits s)
    rw [← evalQGatesTree_get gs (basisState s) u, hs, BitTree.get_ofFn]
  intro st
  apply qstate_ext
  · funext u
    have hexp : ∀ v : Bits p,
        st.amp v = sumOverInt p (fun s => st.amp s * (basisState s).amp v) := by
      intro v
      have hd1 := sumOverInt_delta v st.amp 1
      simpa [basisState, Int.mul_one] using hd1.symm
    rw [evalQGates_linear gs st.amp basisState st hexp u]
    have hsub :
        sumOverInt p (fun s => st.amp s * (evalQGates gs (basisState s)).amp u) =
        sumOverInt p (fun s => st.amp s * (if u = s then (2 : Int) ^ (countH gs / 2) else 0)) := by
      apply sumOverInt_congr
      intro s
      rw [hbasis_amp s u]
      simp only [scalePow2, basisState]
      split <;> simp
    rw [hsub, sumOverInt_delta, Int.mul_comm]
    rfl
  · simp only [scalePow2]
    rw [evalQGates_hadamards]
    omega

/-! ## 3. Slice-lifting lemma: local `p`-qubit identity lifts to embedded `m`-qubit identity -/

private theorem Bits.ext {m : Nat} {a b : Bits m} (h : ∀ i : Fin m, a.get i = b.get i) : a = b := by
  induction a with
  | nil =>
    cases b
    rfl
  | cons x xs ih =>
    cases b with
    | cons y ys =>
      have h0 : x = y := h ⟨0, Nat.zero_lt_succ _⟩
      have hrest : xs = ys := ih (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      rw [h0, hrest]

def bitsOfFn : {p : Nat} → (Fin p → Bool) → Bits p
  | 0, _ => .nil
  | _ + 1, f => .cons (f ⟨0, Nat.zero_lt_succ _⟩) (bitsOfFn (fun i => f i.succ))

theorem Bits.get_ofFn {p : Nat} (f : Fin p → Bool) (i : Fin p) :
    (bitsOfFn f).get i = f i := by
  induction p with
  | zero => exact Fin.elim0 i
  | succ p ih =>
    cases i with
    | mk idx hidx =>
      cases idx with
      | zero => rfl
      | succ k => exact ih (fun j => f j.succ) ⟨k, Nat.lt_of_succ_lt_succ hidx⟩

/-- Lift a local `QGate p` along an injective wire embedding `emb : Fin p → Fin m`. -/
def mapQGate {p m : Nat} (emb : Fin p → Fin m) (hinj : Function.Injective emb) :
    QGate p → QGate m
  | .x t => .x (emb t)
  | .cnot c t h => .cnot (emb c) (emb t) (fun heq => h (hinj heq))
  | .toffoli c1 c2 t h1 h2 =>
    .toffoli (emb c1) (emb c2) (emb t) (fun heq => h1 (hinj heq)) (fun heq => h2 (hinj heq))
  | .h t => .h (emb t)

/-- Overwrite the first `k` embedded wires of `bs : Bits m` with the corresponding bits of `u : Bits p`. -/
def patchAux {p m : Nat} (emb : Fin p → Fin m) :
    (k : Nat) → k ≤ p → Bits m → Bits p → Bits m
  | 0, _, bs, _ => bs
  | k + 1, hk, bs, u =>
    (patchAux emb k (Nat.le_of_succ_le hk) bs u).set (emb ⟨k, hk⟩) (u.get ⟨k, hk⟩)

def patch {p m : Nat} (emb : Fin p → Fin m) (bs : Bits m) (u : Bits p) : Bits m :=
  patchAux emb p (Nat.le_refl p) bs u

def extract {p m : Nat} (emb : Fin p → Fin m) (bs : Bits m) : Bits p :=
  bitsOfFn (fun j => bs.get (emb j))

private theorem patchAux_get_lt {p m : Nat} (emb : Fin p → Fin m)
    (hinj : Function.Injective emb) (k : Nat) (hk : k ≤ p) (bs : Bits m) (u : Bits p)
    (j : Fin p) (hj : j.1 < k) :
    (patchAux emb k hk bs u).get (emb j) = u.get j := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [patchAux]
    by_cases hjk : j.1 = k
    · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjk
      rw [hj_eq, Bits.get_set_same]
    · have hne : emb ⟨k, hk⟩ ≠ emb j := fun heq => hjk (congrArg Fin.val (hinj heq)).symm
      rw [Bits.get_set_ne _ hne, ih (Nat.le_of_succ_le hk) (by omega)]

private theorem patchAux_get_other {p m : Nat} (emb : Fin p → Fin m)
    (k : Nat) (hk : k ≤ p) (bs : Bits m) (u : Bits p)
    (w : Fin m) (hw : ∀ j : Fin p, j.1 < k → emb j ≠ w) :
    (patchAux emb k hk bs u).get w = bs.get w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [patchAux]
    have hne : emb ⟨k, hk⟩ ≠ w := hw ⟨k, hk⟩ (Nat.lt_succ_self k)
    rw [Bits.get_set_ne _ hne, ih (Nat.le_of_succ_le hk) (fun j hj => hw j (Nat.lt_succ_of_lt hj))]

private theorem patch_get_emb {p m : Nat} (emb : Fin p → Fin m)
    (hinj : Function.Injective emb) (bs : Bits m) (u : Bits p) (j : Fin p) :
    (patch emb bs u).get (emb j) = u.get j :=
  patchAux_get_lt emb hinj p (Nat.le_refl p) bs u j j.2

private theorem patch_get_other {p m : Nat} (emb : Fin p → Fin m)
    (bs : Bits m) (u : Bits p) (w : Fin m) (hw : ∀ j : Fin p, emb j ≠ w) :
    (patch emb bs u).get w = bs.get w :=
  patchAux_get_other emb p (Nat.le_refl p) bs u w (fun j _ => hw j)

private theorem patch_set_emb {p m : Nat} (emb : Fin p → Fin m)
    (hinj : Function.Injective emb) (bs : Bits m) (u : Bits p) (j : Fin p) (v : Bool) :
    (patch emb bs u).set (emb j) v = patch emb bs (u.set j v) := by
  apply Bits.ext
  intro w
  by_cases hmem : ∃ j' : Fin p, emb j' = w
  · obtain ⟨j', rfl⟩ := hmem
    by_cases hjj' : j = j'
    · subst hjj'
      rw [Bits.get_set_same, patch_get_emb emb hinj, Bits.get_set_same]
    · have hne : emb j ≠ emb j' := fun heq => hjj' (hinj heq)
      rw [Bits.get_set_ne _ hne, patch_get_emb emb hinj, patch_get_emb emb hinj,
        Bits.get_set_ne _ hjj']
  · have hw : ∀ j' : Fin p, emb j' ≠ w := fun j' heq => hmem ⟨j', heq⟩
    rw [Bits.get_set_ne _ (hw j), patch_get_other emb bs u w hw,
      patch_get_other emb bs (u.set j v) w hw]

private theorem patch_flip_emb {p m : Nat} (emb : Fin p → Fin m)
    (hinj : Function.Injective emb) (bs : Bits m) (u : Bits p) (j : Fin p) :
    (patch emb bs u).flip (emb j) = patch emb bs (u.flip j) := by
  unfold Bits.flip
  rw [patch_get_emb emb hinj, patch_set_emb emb hinj]

private theorem patch_extract {p m : Nat} (emb : Fin p → Fin m)
    (hinj : Function.Injective emb) (bs : Bits m) :
    patch emb bs (extract emb bs) = bs := by
  apply Bits.ext
  intro w
  by_cases hmem : ∃ j : Fin p, emb j = w
  · obtain ⟨j, rfl⟩ := hmem
    rw [patch_get_emb emb hinj, extract, Bits.get_ofFn]
  · exact patch_get_other emb bs _ w (fun j heq => hmem ⟨j, heq⟩)

/-- Slice a global `QState m` at background basis state `bs : Bits m` along `emb`. -/
def sliceState {p m : Nat} (emb : Fin p → Fin m) (bs : Bits m) (st : QState m) : QState p where
  amp := fun u => st.amp (patch emb bs u)
  hadamards := st.hadamards

private theorem sliceState_applyQGate {p m : Nat} (emb : Fin p → Fin m)
    (hinj : Function.Injective emb) (bs : Bits m) (g : QGate p) (st : QState m) :
    sliceState emb bs (applyQGate (mapQGate emb hinj g) st) =
      applyQGate g (sliceState emb bs st) := by
  cases g with
  | x t =>
    simp only [sliceState, mapQGate, applyQGate, QState.mk.injEq, and_true]
    funext u
    rw [patch_flip_emb emb hinj]
  | cnot c t hct =>
    simp only [sliceState, mapQGate, applyQGate, QState.mk.injEq, and_true]
    funext u
    rw [patch_get_emb emb hinj, patch_flip_emb emb hinj]
  | toffoli c1 c2 t h1 h2 =>
    simp only [sliceState, mapQGate, applyQGate, QState.mk.injEq, and_true]
    funext u
    rw [patch_get_emb emb hinj, patch_get_emb emb hinj, patch_flip_emb emb hinj]
  | h t =>
    simp only [sliceState, mapQGate, applyQGate, QState.mk.injEq, and_true]
    funext u
    rw [patch_get_emb emb hinj, patch_set_emb emb hinj, patch_set_emb emb hinj]

private theorem sliceState_evalQGates {p m : Nat} (emb : Fin p → Fin m)
    (hinj : Function.Injective emb) (bs : Bits m) (gs : List (QGate p)) (st : QState m) :
    sliceState emb bs (evalQGates (gs.map (mapQGate emb hinj)) st) =
      evalQGates gs (sliceState emb bs st) := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, evalQGates, List.foldl_cons]
    exact (ih (applyQGate (mapQGate emb hinj g) st)).trans
      (by rw [sliceState_applyQGate emb hinj bs g st]; rfl)

private def allFalse : (m : Nat) → Bits m
  | 0 => .nil
  | m + 1 => .cons false (allFalse m)

/-- **Slice-lifting theorem:** any local `p`-qubit identity certified by `isLocalIdentity`
    lifts along any injective wire embedding `emb : Fin p → Fin m` to an exact `scalePow2`
    identity on `QState m`. -/
theorem evalQGates_map_of_isLocalIdentity {p m : Nat} (emb : Fin p → Fin m)
    (hinj : Function.Injective emb) {gs : List (QGate p)}
    (hid : isLocalIdentity gs = true) (st : QState m) :
    evalQGates (gs.map (mapQGate emb hinj)) st = scalePow2 (countH gs / 2) st := by
  have hlocal := isLocalIdentity_sound hid
  apply qstate_ext
  · funext bs
    have hslice := congrArg QState.amp (sliceState_evalQGates emb hinj bs gs st)
    have hloc := congrArg QState.amp (hlocal (sliceState emb bs st))
    have h1 := congrFun (hslice.trans hloc) (extract emb bs)
    simp only [sliceState, scalePow2, patch_extract emb hinj] at h1
    exact h1
  · have hslice := congrArg QState.hadamards
      (sliceState_evalQGates emb hinj (allFalse m) gs st)
    have hloc := congrArg QState.hadamards (hlocal (sliceState emb (allFalse m) st))
    exact hslice.trans hloc

/-! ## 4. Sorted constant wire collection, translation, and all-`m` window checker -/

/-- Insert `a` into a strictly increasing list, deduplicating if already present. -/
def insertSorted (a : Nat) : List Nat → List Nat
  | [] => [a]
  | x :: xs =>
    if a < x then a :: x :: xs
    else if a == x then x :: xs
    else x :: insertSorted a xs

private theorem mem_insertSorted (a x : Nat) (ws : List Nat) :
    x ∈ insertSorted a ws ↔ x = a ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    by_cases hlt : a < y
    · simp [hlt]
    · by_cases heq : a = y
      · subst heq
        simp only [hlt, ↓reduceIte, beq_self_eq_true, List.mem_cons]
        constructor
        · intro h; rcases h with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · intro h; rcases h with rfl | rfl | h
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr h
      · have hbeq : (a == y) = false := beq_false_of_ne heq
        simp only [hlt, hbeq, ↓reduceIte, Bool.false_eq_true, List.mem_cons, ih]
        constructor
        · intro h; rcases h with rfl | rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · intro h; rcases h with rfl | rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

private theorem insertSorted_pairwise (a : Nat) {ws : List Nat} (hp : ws.Pairwise (· < ·)) :
    (insertSorted a ws).Pairwise (· < ·) := by
  induction ws with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hp
    simp only [insertSorted]
    by_cases hlt : a < y
    · simp only [hlt, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, hp.1, hp.2⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hlt
      · exact Nat.lt_trans hlt (hp.1 z hz)
    · by_cases heq : a = y
      · subst heq
        simp only [hlt, ↓reduceIte, beq_self_eq_true, List.pairwise_cons]
        exact hp
      · have hbeq : (a == y) = false := beq_false_of_ne heq
        have hgt : y < a := by omega
        simp only [hlt, hbeq, ↓reduceIte, Bool.false_eq_true, List.pairwise_cons]
        refine ⟨?_, ih hp.2⟩
        intro z hz
        rw [mem_insertSorted] at hz
        rcases hz with rfl | hz
        · exact hgt
        · exact hp.1 z hz

/-- Extract constant wire indices of a `RawGateGen`, or `none` if any wire is symbolic. -/
def gateConstWires? : RawGateGen → Option (List Nat)
  | .x (.const t) => some [t]
  | .h (.const t) => some [t]
  | .cnot (.const c) (.const t) => some [c, t]
  | .toffoli (.const c1) (.const c2) (.const t) => some [c1, c2, t]
  | _ => none

/-- Collect all constant wire indices of a window into a strictly increasing deduplicated list,
    returning `none` if any gate touches a symbolic wire. -/
def windowConstWires? : List RawGateGen → Option (List Nat)
  | [] => some []
  | g :: gs =>
    match gateConstWires? g, windowConstWires? gs with
    | some wsg, some ws => some (wsg.foldl (fun acc a => insertSorted a acc) ws)
    | _, _ => none

private theorem foldl_insertSorted_pairwise (xs ws : List Nat) (hp : ws.Pairwise (· < ·)) :
    (xs.foldl (fun acc a => insertSorted a acc) ws).Pairwise (· < ·) := by
  induction xs generalizing ws with
  | nil => exact hp
  | cons x xs ih => exact ih (insertSorted x ws) (insertSorted_pairwise x hp)

private theorem mem_foldl_insertSorted (xs ws : List Nat) (a : Nat) :
    a ∈ xs.foldl (fun acc b => insertSorted b acc) ws ↔ a ∈ xs ∨ a ∈ ws := by
  induction xs generalizing ws with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, mem_insertSorted, List.mem_cons]
    constructor
    · intro h; rcases h with h | rfl | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr h
    · intro h; rcases h with (rfl | h) | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

private theorem windowConstWires?_sound {win : List RawGateGen} {ws : List Nat}
    (h : windowConstWires? win = some ws) :
    ws.Pairwise (· < ·) ∧
      ∀ g ∈ win, ∃ wsg, gateConstWires? g = some wsg ∧ ∀ a ∈ wsg, a ∈ ws := by
  induction win generalizing ws with
  | nil =>
    simp only [windowConstWires?, Option.some.injEq] at h
    subst h
    exact ⟨List.Pairwise.nil, fun _ hg => nomatch hg⟩
  | cons g gs ih =>
    simp only [windowConstWires?] at h
    cases hg : gateConstWires? g with
    | none => simp [hg] at h
    | some wsg =>
      cases hgs : windowConstWires? gs with
      | none => simp [hg, hgs] at h
      | some ws' =>
        simp only [hg, hgs, Option.some.injEq] at h
        subst h
        obtain ⟨hp', hall'⟩ := ih hgs
        refine ⟨foldl_insertSorted_pairwise wsg ws' hp', ?_⟩
        intro g' hg'
        simp only [List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · exact ⟨wsg, hg, fun a ha => (mem_foldl_insertSorted wsg ws' a).2 (Or.inl ha)⟩
        · obtain ⟨wsg', hwsg', hmem'⟩ := hall' g' hg'
          exact ⟨wsg', hwsg', fun a ha => (mem_foldl_insertSorted wsg ws' a).2 (Or.inr (hmem' a ha))⟩

/-- Find the index of `a` in `ws` as a `Fin ws.length`. -/
def indexOfFin (a : Nat) : (ws : List Nat) → Option (Fin ws.length)
  | [] => none
  | x :: xs =>
    if a == x then some ⟨0, Nat.zero_lt_succ _⟩
    else (indexOfFin a xs).map Fin.succ

private theorem indexOfFin_some {a : Nat} {ws : List Nat} {j : Fin ws.length}
    (h : indexOfFin a ws = some j) : ws[j] = a := by
  induction ws with
  | nil => exact Fin.elim0 j
  | cons x xs ih =>
    simp only [indexOfFin] at h
    by_cases heq : a = x
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      rfl
    · have hbeq : (a == x) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      cases hj : indexOfFin a xs with
      | none => simp [hj] at h
      | some j' =>
        simp only [hj, Option.map_some, Option.some.injEq] at h
        subst h
        exact ih hj

private theorem indexOfFin_none {a : Nat} {ws : List Nat} (h : indexOfFin a ws = none) :
    a ∉ ws := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    simp only [indexOfFin] at h
    by_cases heq : a = x
    · subst heq
      simp at h
    · have hbeq : (a == x) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at h
      simp [heq, ih h]

/-- Translate a constant-wire `RawGateGen` into local `QGate active.length` over `active`.
    Any gate touching a wire outside `active` (or with control = target) emits `[]`, matching
    `RawGateGen.emit` exactly. -/
def translateGate (active : List Nat) : RawGateGen → List (QGate active.length)
  | .x (.const t) =>
    match indexOfFin t active with
    | some jt => [.x jt]
    | none => []
  | .h (.const t) =>
    match indexOfFin t active with
    | some jt => [.h jt]
    | none => []
  | .cnot (.const c) (.const t) =>
    match indexOfFin c active, indexOfFin t active with
    | some jc, some jt => if h : jc ≠ jt then [.cnot jc jt h] else []
    | _, _ => []
  | .toffoli (.const c1) (.const c2) (.const t) =>
    match indexOfFin c1 active, indexOfFin c2 active, indexOfFin t active with
    | some j1, some j2, some jt =>
      if h : j1 ≠ jt ∧ j2 ≠ jt then [.toffoli j1 j2 jt h.1 h.2] else []
    | _, _, _ => []
  | _ => []

private theorem pairwise_lt_getElem_inj {ws : List Nat} (hp : ws.Pairwise (· < ·))
    {i j : Fin ws.length} (h : ws[i] = ws[j]) : i = j := by
  simp only [Fin.getElem_fin] at h
  rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · have := List.pairwise_iff_getElem.1 hp i.1 j.1 i.2 j.2 hlt
    omega
  · exact Fin.ext heq
  · have := List.pairwise_iff_getElem.1 hp j.1 i.1 j.2 i.2 hgt
    omega

private theorem filter_lt_eq_take {ws : List Nat} (hp : ws.Pairwise (· < ·)) (m : Nat) :
    ws.filter (· < m) = ws.take (ws.filter (· < m)).length := by
  induction ws with
  | nil => rfl
  | cons a rest ih =>
    rw [List.pairwise_cons] at hp
    by_cases ha : a < m
    · simp only [List.filter_cons, decide_eq_true ha, ↓reduceIte, List.length_cons, List.take_succ_cons]
      exact congrArg (a :: ·) (ih hp.2)
    · have hrest : rest.filter (· < m) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have hab := hp.1 b hb
        simp only [decide_eq_true_eq]
        omega
      simp [ha, hrest]

private theorem emit_eq_map_translateGate {m : Nat} (i : Nat)
    {active : List Nat} (hp : active.Pairwise (· < ·))
    (hlt : ∀ a ∈ active, a < m)
    {g : RawGateGen} {wsg : List Nat}
    (hg : gateConstWires? g = some wsg)
    (hcov : ∀ a ∈ wsg, a < m → a ∈ active) :
    let emb : Fin active.length → Fin m := fun j => ⟨active[j], hlt active[j] (List.getElem_mem j.2)⟩
    let hinj : Function.Injective emb := fun _ _ h =>
      pairwise_lt_getElem_inj hp (congrArg Fin.val h)
    g.emit (m := m) i = (translateGate active g).map (mapQGate emb hinj) := by
  intro emb hinj
  have hwire : ∀ a ∈ wsg,
      match indexOfFin a active with
      | some j => finWire m a = some (emb j)
      | none => finWire m a = none := by
    intro a ha
    cases hj : indexOfFin a active with
    | some j =>
      have hval : active[j] = a := indexOfFin_some hj
      have ham : a < m := hval ▸ hlt active[j] (List.getElem_mem j.2)
      simp only [finWire, ham, ↓reduceDIte, Option.some.injEq]
      exact Fin.ext hval.symm
    | none =>
      have hnot : a ∉ active := indexOfFin_none hj
      have hge : ¬ (a < m) := fun ham => hnot (hcov a ha ham)
      simp [finWire, hge]
  cases g with
  | x e =>
    cases e with
    | const t =>
      simp only [gateConstWires?, Option.some.injEq] at hg
      subst hg
      have ht := hwire t (by simp)
      simp only [RawGateGen.emit, WireExpr.eval, translateGate]
      cases hj : indexOfFin t active with
      | none => rw [hj] at ht; simp [ht]
      | some jt => rw [hj] at ht; simp [ht, mapQGate]
    | _ => simp [gateConstWires?] at hg
  | h e =>
    cases e with
    | const t =>
      simp only [gateConstWires?, Option.some.injEq] at hg
      subst hg
      have ht := hwire t (by simp)
      simp only [RawGateGen.emit, WireExpr.eval, translateGate]
      cases hj : indexOfFin t active with
      | none => rw [hj] at ht; simp [ht]
      | some jt => rw [hj] at ht; simp [ht, mapQGate]
    | _ => simp [gateConstWires?] at hg
  | cnot ec et =>
    cases ec with
    | const c =>
      cases et with
      | const t =>
        simp only [gateConstWires?, Option.some.injEq] at hg
        subst hg
        have hc := hwire c (by simp)
        have ht := hwire t (by simp)
        simp only [RawGateGen.emit, WireExpr.eval, translateGate]
        cases hjc : indexOfFin c active with
        | none => rw [hjc] at hc; simp [hc]
        | some jc =>
          cases hjt : indexOfFin t active with
          | none => rw [hjc] at hc; rw [hjt] at ht; simp [hc, ht]
          | some jt =>
            rw [hjc] at hc; rw [hjt] at ht
            simp only [hc, ht]
            by_cases hne : jc ≠ jt
            · have hne' : emb jc ≠ emb jt := fun heq => hne (hinj heq)
              simp [hne, hne', mapQGate]
            · have hne' : ¬ (emb jc ≠ emb jt) := fun h' => hne (fun heq => h' (congrArg emb heq))
              simp [hne, hne']
      | _ => simp [gateConstWires?] at hg
    | _ => simp [gateConstWires?] at hg
  | toffoli ec1 ec2 et =>
    cases ec1 with
    | const c1 =>
      cases ec2 with
      | const c2 =>
        cases et with
        | const t =>
          simp only [gateConstWires?, Option.some.injEq] at hg
          subst hg
          have hc1 := hwire c1 (by simp)
          have hc2 := hwire c2 (by simp)
          have ht := hwire t (by simp)
          simp only [RawGateGen.emit, WireExpr.eval, translateGate]
          cases hj1 : indexOfFin c1 active with
          | none => rw [hj1] at hc1; simp [hc1]
          | some j1 =>
            cases hj2 : indexOfFin c2 active with
            | none => rw [hj1] at hc1; rw [hj2] at hc2; simp [hc1, hc2]
            | some j2 =>
              cases hjt : indexOfFin t active with
              | none => rw [hj1] at hc1; rw [hj2] at hc2; rw [hjt] at ht; simp [hc1, hc2, ht]
              | some jt =>
                rw [hj1] at hc1; rw [hj2] at hc2; rw [hjt] at ht
                simp only [hc1, hc2, ht]
                by_cases hne : j1 ≠ jt ∧ j2 ≠ jt
                · have hne' : emb j1 ≠ emb jt ∧ emb j2 ≠ emb jt :=
                    ⟨fun heq => hne.1 (hinj heq), fun heq => hne.2 (hinj heq)⟩
                  simp [hne, hne', mapQGate]
                · have hne' : ¬ (emb j1 ≠ emb jt ∧ emb j2 ≠ emb jt) := fun ⟨h1, h2⟩ =>
                    hne ⟨fun heq => h1 (congrArg emb heq), fun heq => h2 (congrArg emb heq)⟩
                  simp [hne, hne']
        | _ => simp [gateConstWires?] at hg
      | _ => simp [gateConstWires?] at hg
    | _ => simp [gateConstWires?] at hg

/-- Decidable check that a contiguous window of constant-wire gates (over at most `maxWires`
    distinct wires) evaluates to `scalePow2 k` for every register size `m : Nat`. -/
def isIdentityWindow (maxWires : Nat) (win : List RawGateGen) : Bool :=
  match windowConstWires? win with
  | none => false
  | some ws =>
    (ws.length ≤ maxWires) &&
    (List.range ws.length).all fun idx =>
      let active := ws.take (idx + 1)
      isLocalIdentity (win.flatMap (translateGate active))

private theorem flatMap_emit_eq_map_flatMap {m : Nat} (i : Nat)
    {active : List Nat} (hp : active.Pairwise (· < ·))
    (hlt : ∀ a ∈ active, a < m)
    {win : List RawGateGen}
    (hall : ∀ g ∈ win, ∃ wsg, gateConstWires? g = some wsg ∧ ∀ a ∈ wsg, a < m → a ∈ active) :
    let emb : Fin active.length → Fin m := fun j => ⟨active[j], hlt active[j] (List.getElem_mem j.2)⟩
    let hinj : Function.Injective emb := fun _ _ h =>
      pairwise_lt_getElem_inj hp (congrArg Fin.val h)
    win.flatMap (RawGateGen.emit (m := m) i) =
      (win.flatMap (translateGate active)).map (mapQGate emb hinj) := by
  intro emb hinj
  induction win with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.map_append]
    obtain ⟨wsg, hg, hcov⟩ := hall g (by simp)
    have hhead := emit_eq_map_translateGate (m := m) i hp hlt hg hcov
    have htail := ih (fun g' hg' => hall g' (by simp [hg']))
    rw [hhead, htail]

/-- Soundness of `isIdentityWindow`: for **every** `m : Nat` and iteration `i : Nat`,
    an accepted window evaluates to `scalePow2 k` for some `k : Nat`. -/
theorem isIdentityWindow_sound {maxWires : Nat} {win : List RawGateGen}
    (h : isIdentityWindow maxWires win = true) (m i : Nat) :
    ∃ k : Nat, ∀ st : QState m,
      evalQGates (win.flatMap (RawGateGen.emit (m := m) i)) st = scalePow2 k st := by
  simp only [isIdentityWindow] at h
  cases hws : windowConstWires? win with
  | none => simp [hws] at h
  | some ws =>
    simp only [hws, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨_, hall_pref⟩ := h
    obtain ⟨hp_ws, hall_g⟩ := windowConstWires?_sound hws
    let active := ws.filter (· < m)
    have hactive_eq : active = ws.take active.length := filter_lt_eq_take hp_ws m
    have hp_active : active.Pairwise (· < ·) := hp_ws.filter _
    have hlt_active : ∀ a ∈ active, a < m := by
      intro a ha
      exact of_decide_eq_true (List.mem_filter.1 ha).2
    have hcov_win : ∀ g ∈ win,
        ∃ wsg, gateConstWires? g = some wsg ∧ ∀ a ∈ wsg, a < m → a ∈ active := by
      intro g hg
      obtain ⟨wsg, hwsg, hmem⟩ := hall_g g hg
      exact ⟨wsg, hwsg, fun a ha ham => List.mem_filter.2 ⟨hmem a ha, decide_eq_true ham⟩⟩
    cases hlen : active.length with
    | zero =>
      have hempty : active = [] := List.eq_nil_of_length_eq_zero hlen
      have hflat : win.flatMap (RawGateGen.emit (m := m) i) = [] := by
        rw [flatMap_emit_eq_map_flatMap (m := m) i hp_active hlt_active hcov_win]
        have htr : ∀ g ∈ win, translateGate active g = [] := by
          intro g _
          rw [hempty]
          cases g with
          | x e => cases e <;> rfl
          | h e => cases e <;> rfl
          | cnot ec et => cases ec <;> cases et <;> rfl
          | toffoli ec1 ec2 et => cases ec1 <;> cases ec2 <;> cases et <;> rfl
        have hnil : win.flatMap (translateGate active) = [] := by
          rw [List.flatMap_eq_nil_iff]
          exact htr
        rw [hnil, List.map_nil]
      refine ⟨0, fun st => ?_⟩
      rw [hflat, evalQGates, List.foldl_nil, scalePow2_zero]
    | succ p =>
      have hp_lt : p < ws.length := by
        have hle : active.length ≤ ws.length := List.length_filter_le _ _
        omega
      have hid_take : isLocalIdentity (win.flatMap (translateGate (ws.take (p + 1)))) = true :=
        hall_pref p hp_lt
      have hact : active = ws.take (p + 1) := by rw [← hlen]; exact hactive_eq
      have hid : isLocalIdentity (win.flatMap (translateGate active)) = true := by
        rw [hact]
        exact hid_take
      refine ⟨countH (win.flatMap (translateGate active)) / 2, fun st => ?_⟩
      rw [flatMap_emit_eq_map_flatMap (m := m) i hp_active hlt_active hcov_win]
      exact evalQGates_map_of_isLocalIdentity _ _ hid st

/-! ## 5. Bounded-window peephole normalizer (`peephole`, `peepholeGenFam`) -/

/-- Search prefix lengths `L, L-1, ..., 1` for the longest identity window starting at the head. -/
def findIdentityPrefix (maxWires : Nat) (gs : List RawGateGen) : Nat → Option Nat
  | 0 => none
  | L + 1 =>
    if isIdentityWindow maxWires (gs.take (L + 1)) then some (L + 1)
    else findIdentityPrefix maxWires gs L

private theorem findIdentityPrefix_sound {maxWires : Nat} {gs : List RawGateGen} {n L : Nat}
    (h : findIdentityPrefix maxWires gs n = some L) :
    1 ≤ L ∧ L ≤ n ∧ isIdentityWindow maxWires (gs.take L) = true := by
  induction n with
  | zero => simp [findIdentityPrefix] at h
  | succ n ih =>
    simp only [findIdentityPrefix] at h
    split at h
    · rename_i hid
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨Nat.succ_pos _, Nat.le_refl _, hid⟩
    · obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨h1, Nat.le_succ_of_le h2, h3⟩

/-- Structurally recursive left-to-right peephole pass (kernel `rfl`-friendly): deletes contiguous
    identity windows of length `≤ maxWin` over at most `maxWires` constant wires. -/
def peepholeAux (maxWin maxWires : Nat) : Nat → List RawGateGen → List RawGateGen
  | 0, gs => gs
  | _ + 1, [] => []
  | fuel + 1, g :: gs =>
    let full := g :: gs
    match findIdentityPrefix maxWires full (min maxWin full.length) with
    | some L => peepholeAux maxWin maxWires fuel (full.drop L)
    | none => g :: peepholeAux maxWin maxWires fuel gs

def peephole (maxWin maxWires : Nat) (gs : List RawGateGen) : List RawGateGen :=
  peepholeAux maxWin maxWires gs.length gs

/-- Default peephole window bounds: up to `7` gates over at most `3` constant wires. -/
def peepholeBody (body : List RawGateGen) : List RawGateGen :=
  peephole 7 3 body

def peepholeGenBlock : GenBlock → GenBlock
  | .matchgateLoop iters ops => .matchgateLoop iters ops
  | .windowedLoop iters stride window body => .windowedLoop iters stride window (peepholeBody body)
  | .stabSplitLoop iters splitWires body => .stabSplitLoop iters splitWires (peepholeBody body)
  | .symSeq ops => .symSeq ops
  | .excSeq ops => .excSeq ops
  | .rawLoop iters body => .rawLoop iters (peepholeBody body)

def peepholeGenFam (d : GenFam) : GenFam :=
  { d with blocks := d.blocks.map peepholeGenBlock }

/-! ## 6. Semantic preservation of `peephole` and `peepholeGenFam` -/

private theorem evalQGates_append_peep {m : Nat} (a b : List (QGate m)) (st : QState m) :
    evalQGates (a ++ b) st = evalQGates b (evalQGates a st) := by
  simp [evalQGates, List.foldl_append]

private theorem peepholeAux_eval {m : Nat} (i : Nat) (maxWin maxWires : Nat) :
    ∀ (fuel : Nat) (body : List RawGateGen),
      ∃ k : Nat, ∀ st : QState m,
        evalQGates (body.flatMap (RawGateGen.emit (m := m) i)) st =
          scalePow2 k (evalQGates ((peepholeAux maxWin maxWires fuel body).flatMap (RawGateGen.emit (m := m) i)) st)
  | 0, body => ⟨0, fun st => (scalePow2_zero _).symm⟩
  | _ + 1, [] => ⟨0, fun st => (scalePow2_zero _).symm⟩
  | fuel + 1, g :: gs => by
    simp only [peepholeAux]
    cases hfind : findIdentityPrefix maxWires (g :: gs) (min maxWin (g :: gs).length) with
    | some L =>
      obtain ⟨_, _, hid⟩ := findIdentityPrefix_sound hfind
      obtain ⟨k1, hk1⟩ := isIdentityWindow_sound hid m i
      obtain ⟨k2, hk2⟩ := peepholeAux_eval i maxWin maxWires fuel ((g :: gs).drop L)
      refine ⟨k2 + k1, fun st => ?_⟩
      have hsplit : (g :: gs) = (g :: gs).take L ++ (g :: gs).drop L :=
        (List.take_append_drop L (g :: gs)).symm
      rw [hsplit, List.flatMap_append, evalQGates_append_peep, hk1,
        evalQGates_scalePow2, ← hsplit]
      -- Note: RHS has `drop L`, LHS has `evalQGates (drop L) st`
      have hdrop := hk2 st
      rw [hdrop, scalePow2_add, Nat.add_comm k1 k2]
    | none =>
      obtain ⟨k, hk⟩ := peepholeAux_eval i maxWin maxWires fuel gs
      refine ⟨k, fun st => ?_⟩
      simp only [List.flatMap_cons, evalQGates_append_peep]
      exact hk (evalQGates (g.emit (m := m) i) st)

theorem peephole_eval {m : Nat} (i : Nat) (maxWin maxWires : Nat) (body : List RawGateGen) :
    ∃ k : Nat, ∀ st : QState m,
      evalQGates (body.flatMap (RawGateGen.emit (m := m) i)) st =
        scalePow2 k (evalQGates ((peephole maxWin maxWires body).flatMap (RawGateGen.emit (m := m) i)) st) :=
  peepholeAux_eval i maxWin maxWires body.length body

private theorem evalQGates_flatMap_scalePow2_peep {α : Type} {m : Nat}
    (f g : α → List (QGate m))
    (hfg : ∀ a, ∃ k : Nat, ∀ st : QState m, evalQGates (f a) st = scalePow2 k (evalQGates (g a) st))
    (xs : List α) :
    ∃ k : Nat, ∀ st : QState m,
      evalQGates (xs.flatMap f) st = scalePow2 k (evalQGates (xs.flatMap g) st) := by
  induction xs with
  | nil => exact ⟨0, fun st => (scalePow2_zero st).symm⟩
  | cons x xs ih =>
    obtain ⟨k1, hk1⟩ := hfg x
    obtain ⟨k2, hk2⟩ := ih
    refine ⟨k1 + k2, fun st => ?_⟩
    simp only [List.flatMap_cons, evalQGates_append_peep]
    rw [hk1, evalQGates_scalePow2, hk2, scalePow2_add]

theorem peepholeGenBlock_eval {m : Nat} (n : Nat) (b : GenBlock) :
    ∃ k : Nat, ∀ st : QState m,
      evalQGates (b.emit (m := m) n) st =
        scalePow2 k (evalQGates ((peepholeGenBlock b).emit (m := m) n) st) := by
  cases b with
  | matchgateLoop iters ops => exact ⟨0, fun st => (scalePow2_zero _).symm⟩
  | symSeq ops => exact ⟨0, fun st => (scalePow2_zero _).symm⟩
  | excSeq ops => exact ⟨0, fun st => (scalePow2_zero _).symm⟩
  | windowedLoop iters stride window body =>
    simp only [peepholeGenBlock, GenBlock.emit]
    exact evalQGates_flatMap_scalePow2_peep
      (fun i => body.flatMap (RawGateGen.emit (m := m) i))
      (fun i => (peepholeBody body).flatMap (RawGateGen.emit (m := m) i))
      (fun i => peephole_eval i 7 3 body)
      (List.range (iters.eval n))
  | rawLoop iters body =>
    simp only [peepholeGenBlock, GenBlock.emit]
    exact evalQGates_flatMap_scalePow2_peep
      (fun i => body.flatMap (RawGateGen.emit (m := m) i))
      (fun i => (peepholeBody body).flatMap (RawGateGen.emit (m := m) i))
      (fun i => peephole_eval i 7 3 body)
      (List.range (iters.eval n))
  | stabSplitLoop iters splitWires body =>
    simp only [peepholeGenBlock, GenBlock.emit]
    obtain ⟨k, hk⟩ := evalQGates_flatMap_scalePow2_peep
      (fun i => body.flatMap (RawGateGen.emit (m := m) i))
      (fun i => (peepholeBody body).flatMap (RawGateGen.emit (m := m) i))
      (fun i => peephole_eval i 7 3 body)
      (List.range (iters.eval n))
    refine ⟨k, fun st => ?_⟩
    simp only [evalQGates_append_peep]
    exact hk _

theorem peepholeGenFam_runQuantum (d : GenFam) (n : Nat) :
    ∃ k : Nat, ∀ x : Bits n,
      runQuantum (d.eval n) x = scalePow2 k (runQuantum ((peepholeGenFam d).eval n) x) := by
  have hanc : (peepholeGenFam d).actualAncillas n = d.actualAncillas n := rfl
  obtain ⟨k, hk⟩ := evalQGates_flatMap_scalePow2_peep
    (m := n + d.actualAncillas n)
    (fun b => b.emit (m := n + d.actualAncillas n) n)
    (fun b => (peepholeGenBlock b).emit (m := n + d.actualAncillas n) n)
    (fun b => peepholeGenBlock_eval n b)
    d.blocks
  refine ⟨k, fun x => ?_⟩
  show evalQGates (d.blocks.flatMap (fun b => b.emit (m := n + d.actualAncillas n) n))
      (basisState (x.padZeros (d.actualAncillas n))) =
    scalePow2 k (evalQGates ((d.blocks.map peepholeGenBlock).flatMap
      (fun b => b.emit (m := n + d.actualAncillas n) n))
      (basisState (x.padZeros (d.actualAncillas n))))
  rw [List.flatMap_map]
  exact hk _

/-- **Semantic preservation:** `peepholeGenFam` preserves the induced language of every `GenFam`. -/
theorem peepholeGenFam_inducedLang_iff (d : GenFam) (x : List Bool) :
    (peepholeGenFam d).inducedLang x ↔ d.inducedLang x := by
  change accepts (runQuantum ((peepholeGenFam d).eval x.length) (Bits.ofList x))
      ((peepholeGenFam d).eval x.length).output ↔
    accepts (runQuantum (d.eval x.length) (Bits.ofList x))
      (d.eval x.length).output
  obtain ⟨k, hk⟩ := peepholeGenFam_runQuantum d x.length
  have hrun := hk (Bits.ofList x)
  have hout : ((peepholeGenFam d).eval x.length).output = (d.eval x.length).output := rfl
  rw [hout, hrun]
  exact (accepts_scalePow2 k
    (runQuantum ((peepholeGenFam d).eval x.length) (Bits.ofList x))
    (d.eval x.length).output).symm

/-- Combined normalizer: bounded-window peephole deletion followed by commutation-aware cancellation. -/
def peepholeNormGenFam (d : GenFam) : GenFam :=
  commNormalizeGenFam (peepholeGenFam d)

theorem peepholeNormGenFam_inducedLang_iff (d : GenFam) (x : List Bool) :
    (peepholeNormGenFam d).inducedLang x ↔ d.inducedLang x :=
  (commNormalizeGenFam_inducedLang_iff (peepholeGenFam d) x).trans
    (peepholeGenFam_inducedLang_iff d x)

/-! ## 7. `peepholeCDPS` and `peepUnionCDPS` -/

/-- `maxCDPS` preceded by `commNormalizeGenFam ∘ peepholeGenFam`. -/
def peepholeCDPS : CDPS where
  decide := fun d => maxCDPS.decide (peepholeNormGenFam d)
  fragment := fun d => maxCDPS.fragment (peepholeNormGenFam d)
  threshold := (2, 3)
  decide_iff_fragment := fun d => maxCDPS.decide_iff_fragment (peepholeNormGenFam d)
  sound := fun d h =>
    uniformP_of_iff (maxCDPS.sound (peepholeNormGenFam d) h) (peepholeNormGenFam_inducedLang_iff d)
  bothWays := fun d hd => by
    have hdec : maxCDPS.decide (peepholeNormGenFam d) = true :=
      (maxCDPS.decide_iff_fragment (peepholeNormGenFam d)).2 hd
    exact ⟨fun h => uniformP_of_iff (maxCDPS.sound (peepholeNormGenFam d) h)
      (peepholeNormGenFam_inducedLang_iff d), fun _ => hdec⟩
  threshold_eq := rfl

theorem peepholeCDPS_sound (d : GenFam) (h : peepholeCDPS.decide d = true) :
    UniformP d.inducedLang :=
  peepholeCDPS.sound d h

theorem peepholeCDPS_decides_uniformP_both_ways (d : GenFam) (hd : peepholeCDPS.fragment d) :
    peepholeCDPS.decide d = true ↔ UniformP d.inducedLang :=
  peepholeCDPS.bothWays d hd

/-- Conservative union of `commUnionCDPS` and `peepholeCDPS`. -/
def peepUnionCDPS : CDPS :=
  CDPS.union commUnionCDPS peepholeCDPS

theorem peepUnionCDPS_sound (d : GenFam) (h : peepUnionCDPS.decide d = true) :
    UniformP d.inducedLang :=
  peepUnionCDPS.sound d h

theorem peepUnionCDPS_decides_uniformP_both_ways (d : GenFam) (hd : peepUnionCDPS.fragment d) :
    peepUnionCDPS.decide d = true ↔ UniformP d.inducedLang :=
  peepUnionCDPS.bothWays d hd

/-- `peepUnionCDPS` conservatively extends `commUnionCDPS`. -/
theorem peepUnion_extends_commUnion (d : GenFam) (h : commUnionCDPS.decide d = true) :
    peepUnionCDPS.decide d = true := by
  simp [peepUnionCDPS, CDPS.union, h]

/-! ## 8. Payoff: `conjRejectWitness` is now accepted, proving strictness -/

/-- `peepholeGenFam` deletes both non-commuting conjugation gadgets of `conjRejectWitness`,
    yielding `parityCleanFam` by `rfl`. -/
theorem peepholeGenFam_conjRejectWitness :
    peepholeGenFam conjRejectWitness = parityCleanFam := rfl

/-- `peepholeCDPS` accepts `conjRejectWitness` by `rfl`. -/
theorem peepholeCDPS_accepts_conjRejectWitness :
    peepholeCDPS.decide conjRejectWitness = true := rfl

/-- `peepUnionCDPS` accepts `conjRejectWitness` by `rfl`. -/
theorem peepUnionCDPS_accepts_conjRejectWitness :
    peepUnionCDPS.decide conjRejectWitness = true := rfl

/-- **PROVED:** `peepUnionCDPS` strictly extends `commUnionCDPS`, witnessed by
    `conjRejectWitness`. -/
theorem peepUnionCDPS_strictly_extends_commUnionCDPS :
    (∀ d : GenFam, commUnionCDPS.decide d = true → peepUnionCDPS.decide d = true) ∧
      (∃ d : GenFam, commUnionCDPS.decide d = false ∧ peepUnionCDPS.decide d = true) :=
  ⟨peepUnion_extends_commUnion,
    ⟨conjRejectWitness, commUnionCDPS_rejects_conjRejectWitness,
      peepUnionCDPS_accepts_conjRejectWitness⟩⟩

/-! ## 9. Honest next horizon: wider-window conjugation escapes `peepUnionCDPS` -/

private def wideWindowBody : List RawGateGen := [
  .cnot (.loopPlus 3) (.const 0),
  -- 10-gate H-conjugation identity (> maxWin = 7):
  -- CNOT 1 2; CNOT 0 1; X 0; CNOT 0 1; CNOT 1 2 = X 0; X 1; X 2
  .h (.const 0),
  .cnot (.const 1) (.const 2),
  .cnot (.const 0) (.const 1),
  .x (.const 0),
  .cnot (.const 0) (.const 1),
  .cnot (.const 1) (.const 2),
  .x (.const 0),
  .x (.const 1),
  .x (.const 2),
  .h (.const 0),
  -- 9-gate Toffoli identity (> maxWin = 7):
  -- Toffoli 1 2 0; X 1; X 2; Toffoli 1 2 0; X 1; X 2 = CNOT 1 0; CNOT 2 0; X 0
  .toffoli (.const 1) (.const 2) (.const 0),
  .x (.const 1),
  .x (.const 2),
  .toffoli (.const 1) (.const 2) (.const 0),
  .x (.const 1),
  .x (.const 2),
  .cnot (.const 1) (.const 0),
  .cnot (.const 2) (.const 0),
  .x (.const 0)
]

/-- Nontrivial `UniformP` witness (exact `n`-bit parity) that escapes `peepUnionCDPS`:
    both identity gadgets exceed the peephole window bound `maxWin = 7` (10 gates and 9 gates),
    and no contiguous subwindow of length `≤ 7` is the identity. Neither `peephole 7 3` nor
    `commCancel` removes a single gate. -/
def wideWindowRejectWitness : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 3 }
  outputExpr := .const 0
  globalWires := []
  blocks := [
    .rawLoop { coeff := 1, degree := 1, minConst := 0 } wideWindowBody
  ]
}

/-- `peepholeGenFam` leaves `wideWindowRejectWitness` completely unchanged. -/
theorem peepholeGenFam_wideWindowRejectWitness :
    peepholeGenFam wideWindowRejectWitness = wideWindowRejectWitness := rfl

/-- `peepholeNormGenFam` leaves `wideWindowRejectWitness` completely unchanged. -/
theorem peepholeNormGenFam_wideWindowRejectWitness :
    peepholeNormGenFam wideWindowRejectWitness = wideWindowRejectWitness := rfl

/-- `peepUnionCDPS` rejects `wideWindowRejectWitness`. -/
theorem peepUnionCDPS_rejects_wideWindowRejectWitness :
    peepUnionCDPS.decide wideWindowRejectWitness = false := rfl

private def wideHGadget3 : List (QGate 3) := [
  .h (0 : Fin 3),
  .cnot (1 : Fin 3) (2 : Fin 3) (by decide),
  .cnot (0 : Fin 3) (1 : Fin 3) (by decide),
  .x (0 : Fin 3),
  .cnot (0 : Fin 3) (1 : Fin 3) (by decide),
  .cnot (1 : Fin 3) (2 : Fin 3) (by decide),
  .x (0 : Fin 3),
  .x (1 : Fin 3),
  .x (2 : Fin 3),
  .h (0 : Fin 3)
]

private def wideToffoliGadget3 : List (QGate 3) := [
  .toffoli (1 : Fin 3) (2 : Fin 3) (0 : Fin 3) (by decide) (by decide),
  .x (1 : Fin 3),
  .x (2 : Fin 3),
  .toffoli (1 : Fin 3) (2 : Fin 3) (0 : Fin 3) (by decide) (by decide),
  .x (1 : Fin 3),
  .x (2 : Fin 3),
  .cnot (1 : Fin 3) (0 : Fin 3) (by decide),
  .cnot (2 : Fin 3) (0 : Fin 3) (by decide),
  .x (0 : Fin 3)
]

private theorem wide_h_gadget_local_id : isLocalIdentity wideHGadget3 = true := rfl

private theorem wide_toffoli_gadget_local_id : isLocalIdentity wideToffoliGadget3 = true := rfl

private theorem wideWindowBody_eval {m : Nat} (hm : 3 ≤ m) (i : Nat) (st : QState m) :
    evalQGates (wideWindowBody.flatMap (RawGateGen.emit (m := m) i)) st =
      scalePow2 1 (evalQGates (([.cnot (.loopPlus 3) (.const 0)] : List RawGateGen).flatMap
        (RawGateGen.emit (m := m) i)) st) := by
  let emb : Fin 3 → Fin m := fun j => ⟨j.1, by omega⟩
  have hinj : Function.Injective emb := fun a b h =>
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have h1 := evalQGates_map_of_isLocalIdentity emb hinj wide_h_gadget_local_id
  have h2 := evalQGates_map_of_isLocalIdentity emb hinj wide_toffoli_gadget_local_id
  have hfin0 : finWire m 0 = some (emb (0 : Fin 3)) := by simp [finWire, emb, show 0 < m by omega]
  have hfin1 : finWire m 1 = some (emb (1 : Fin 3)) := by simp [finWire, emb, show 1 < m by omega]
  have hfin2 : finWire m 2 = some (emb (2 : Fin 3)) := by simp [finWire, emb, show 2 < m by omega]
  have hsplit : wideWindowBody =
      [.cnot (.loopPlus 3) (.const 0)] ++
      [.h (.const 0), .cnot (.const 1) (.const 2), .cnot (.const 0) (.const 1), .x (.const 0),
       .cnot (.const 0) (.const 1), .cnot (.const 1) (.const 2), .x (.const 0), .x (.const 1),
       .x (.const 2), .h (.const 0)] ++
      [.toffoli (.const 1) (.const 2) (.const 0), .x (.const 1), .x (.const 2),
       .toffoli (.const 1) (.const 2) (.const 0), .x (.const 1), .x (.const 2),
       .cnot (.const 1) (.const 0), .cnot (.const 2) (.const 0), .x (.const 0)] := rfl
  rw [hsplit, List.flatMap_append, List.flatMap_append, evalQGates_append_peep, evalQGates_append_peep]
  have hg1 :
      ([.h (.const 0), .cnot (.const 1) (.const 2), .cnot (.const 0) (.const 1), .x (.const 0),
        .cnot (.const 0) (.const 1), .cnot (.const 1) (.const 2), .x (.const 0), .x (.const 1),
        .x (.const 2), .h (.const 0)] : List RawGateGen).flatMap (RawGateGen.emit (m := m) i) =
      wideHGadget3.map (mapQGate emb hinj) := by
    simp [wideHGadget3, RawGateGen.emit, WireExpr.eval, hfin0, hfin1, hfin2, mapQGate, emb]
  have hg2 :
      ([.toffoli (.const 1) (.const 2) (.const 0), .x (.const 1), .x (.const 2),
        .toffoli (.const 1) (.const 2) (.const 0), .x (.const 1), .x (.const 2),
        .cnot (.const 1) (.const 0), .cnot (.const 2) (.const 0), .x (.const 0)] : List RawGateGen).flatMap
        (RawGateGen.emit (m := m) i) =
      wideToffoliGadget3.map (mapQGate emb hinj) := by
    simp [wideToffoliGadget3, RawGateGen.emit, WireExpr.eval, hfin0, hfin1, hfin2, mapQGate, emb]
  rw [hg1, h1, hg2, h2, scalePow2_add]
  rfl

private theorem wideWindowLoop_eval {m : Nat} (hm : 3 ≤ m) (is : List Nat) (st : QState m) :
    evalQGates (is.flatMap fun i => wideWindowBody.flatMap (RawGateGen.emit (m := m) i)) st =
      scalePow2 is.length
        (evalQGates (is.flatMap fun i =>
          ([.cnot (.loopPlus 3) (.const 0)] : List RawGateGen).flatMap (RawGateGen.emit (m := m) i)) st) := by
  induction is generalizing st with
  | nil => simp [evalQGates, scalePow2_zero]
  | cons i rest ih =>
    simp only [List.flatMap_cons, List.length_cons, evalQGates_append_peep]
    rw [wideWindowBody_eval hm i st, evalQGates_scalePow2, ih, scalePow2_add]
    congr 1
    · omega
    · simp [evalQGates]

private theorem wideWindowRejectWitness_anc (n : Nat) :
    wideWindowRejectWitness.actualAncillas n = 3 := by
  simp [GenFam.actualAncillas, wideWindowRejectWitness, PolySpec.eval]

theorem wideWindowRejectWitness_runQuantum (n : Nat) (x : Bits n) :
    runQuantum (wideWindowRejectWitness.eval n) x =
      scalePow2 (n + 1) (runQuantum (parityCleanFam.eval n) x) := by
  have hm : 3 ≤ n + wideWindowRejectWitness.actualAncillas n := by
    rw [wideWindowRejectWitness_anc]; omega
  have hgs : (wideWindowRejectWitness.eval n).gates =
      ((List.range (n + 1)).flatMap fun i =>
        wideWindowBody.flatMap (RawGateGen.emit (m := n + wideWindowRejectWitness.actualAncillas n) i)) := by
    simp [GenFam.eval, wideWindowRejectWitness, GenBlock.emit, PolySpec.eval, wideWindowBody]
  have hgc : (parityCleanFam.eval n).gates =
      ((List.range (n + 1)).flatMap fun i =>
        ([.cnot (.loopPlus 3) (.const 0)] : List RawGateGen).flatMap
          (RawGateGen.emit (m := n + parityCleanFam.actualAncillas n) i)) := by
    simp [GenFam.eval, parityCleanFam, GenBlock.emit, PolySpec.eval]
  show evalQGates (wideWindowRejectWitness.eval n).gates
      (basisState (x.padZeros (wideWindowRejectWitness.actualAncillas n))) =
    scalePow2 (n + 1) (evalQGates (parityCleanFam.eval n).gates
      (basisState (x.padZeros (parityCleanFam.actualAncillas n))))
  rw [hgs, hgc]
  have h := wideWindowLoop_eval hm (List.range (n + 1))
    (basisState (x.padZeros (wideWindowRejectWitness.actualAncillas n)))
  rw [List.length_range] at h
  exact h

theorem wideWindowRejectWitness_inducedLang_iff_clean (x : List Bool) :
    wideWindowRejectWitness.inducedLang x ↔ parityCleanFam.inducedLang x := by
  change accepts (runQuantum (wideWindowRejectWitness.eval x.length) (Bits.ofList x))
      (wideWindowRejectWitness.eval x.length).output ↔
    accepts (runQuantum (parityCleanFam.eval x.length) (Bits.ofList x))
      (parityCleanFam.eval x.length).output
  have hout : (wideWindowRejectWitness.eval x.length).output =
      (parityCleanFam.eval x.length).output := rfl
  rw [hout, wideWindowRejectWitness_runQuantum]
  exact accepts_scalePow2 (x.length + 1)
    (runQuantum (parityCleanFam.eval x.length) (Bits.ofList x))
    (parityCleanFam.eval x.length).output

theorem wideWindowRejectWitness_inducedLang_iff_parity (x : List Bool) :
    wideWindowRejectWitness.inducedLang x ↔ x.foldl xor false = true :=
  (wideWindowRejectWitness_inducedLang_iff_clean x).trans
    (parityCleanFam_inducedLang_iff_parity x)

theorem wideWindowRejectWitness_in_uniformP :
    UniformP wideWindowRejectWitness.inducedLang := by
  have hclean : UniformP parityCleanFam.inducedLang :=
    hFreeCDPS.sound parityCleanFam hFreeCDPS_accepts_parityCleanFam
  exact uniformP_of_iff hclean (fun x => (wideWindowRejectWitness_inducedLang_iff_clean x).symm)

theorem wideWindowRejectWitness_nontrivial_at_length (n : Nat) (hn : 1 ≤ n) :
    ∃ x y : List Bool, x.length = n ∧ y.length = n ∧
      wideWindowRejectWitness.inducedLang x ∧ ¬ wideWindowRejectWitness.inducedLang y := by
  obtain ⟨x, y, hx, hy, hax, hny⟩ := strongRejectWitness_nontrivial_at_length n hn
  refine ⟨x, y, hx, hy, ?_, ?_⟩
  · rw [wideWindowRejectWitness_inducedLang_iff_clean, ← strongRejectWitness_inducedLang_iff_clean]
    exact hax
  · rw [wideWindowRejectWitness_inducedLang_iff_clean, ← strongRejectWitness_inducedLang_iff_clean]
    exact hny

theorem wideWindowRejectWitness_nontrivial :
    (∃ x, wideWindowRejectWitness.inducedLang x) ∧ (∃ y, ¬ wideWindowRejectWitness.inducedLang y) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := strongRejectWitness_nontrivial
  refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩
  · rw [wideWindowRejectWitness_inducedLang_iff_clean, ← strongRejectWitness_inducedLang_iff_clean]
    exact hx
  · rw [wideWindowRejectWitness_inducedLang_iff_clean, ← strongRejectWitness_inducedLang_iff_clean]
    exact hy

/-- **PROVED:** even after adding the bounded-window peephole normalizer, the forbidden inference
    "reject ⇒ not in `UniformP`" remains false for `peepUnionCDPS`, witnessed by the
    nontrivial exact-parity family `wideWindowRejectWitness`. -/
theorem not_peepUnionCDPS_rejectImpliesNotUniformP :
    ¬ RejectImpliesNotUniformP peepUnionCDPS := by
  intro h
  exact h wideWindowRejectWitness peepUnionCDPS_rejects_wideWindowRejectWitness
    wideWindowRejectWitness_in_uniformP

#print axioms isLocalIdentity_sound
#print axioms evalQGates_map_of_isLocalIdentity
#print axioms isIdentityWindow_sound
#print axioms peepholeGenFam_inducedLang_iff
#print axioms peepholeNormGenFam_inducedLang_iff
#print axioms peepholeCDPS_sound
#print axioms peepholeCDPS_decides_uniformP_both_ways
#print axioms peepUnionCDPS_sound
#print axioms peepUnionCDPS_decides_uniformP_both_ways
#print axioms peepUnion_extends_commUnion
#print axioms peepUnionCDPS_accepts_conjRejectWitness
#print axioms peepUnionCDPS_strictly_extends_commUnionCDPS
#print axioms wideWindowRejectWitness_in_uniformP
#print axioms wideWindowRejectWitness_inducedLang_iff_parity
#print axioms wideWindowRejectWitness_nontrivial_at_length
#print axioms not_peepUnionCDPS_rejectImpliesNotUniformP

end FalsifierDSL
end PvsBQP
