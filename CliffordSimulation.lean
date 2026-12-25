import ClassicalSimulation

/-!
# Gottesman–Knill classical simulation of Toffoli-free `{X, CNOT, H}` circuits

What is proved here (core Lean 4.35.0 only, zero `sorry`, standard axioms):

* `toffoliCount`: counts `.toffoli` gates in a `List (QGate m)` (matching `hCount`).
* `Pauli m`: real Pauli strings in `Z^z X^x` ordering with a `±1` sign bit — no complex
  numbers or `i` factors are needed because every gate in `{X, CNOT, H}` conjugates
  real `Z^z X^x` operators to real `Z^z X^x` operators.
* `Tableau m`: Aaronson–Gottesman symplectic `2m × 2m` boolean `X/Z` matrix plus `2m` sign
  bits (rows `0 .. m - 1` are destabilizers, rows `m .. 2m - 1` are stabilizers).
* `cliffordSimAccept`: polynomial-time classical decision procedure for Toffoli-free circuits
  using the stabilizer tableau (output probability is always in `{0, 1/2, 1}`, so `accepts`
  holds iff the output qubit is deterministically `1`).
* `cliffordSimAccept_iff`: for every Toffoli-free circuit `c`,
  `cliffordSimAccept c x = true ↔ accepts (runQuantum c x) c.output`.
* `cliffordSimCost`, `cliffordSimCost_le`, `cliffordSimCost_poly`: explicit polynomial
  cost bound `≤ 8 · (n + ancillas + 1)^2 · (|gates| + 1)`, yielding `PolyBounded` cost for
  any polynomial-size circuit family (regardless of Hadamard count).
* `toffoliFree_bqp_classical`: every `BQP` language decided by a Toffoli-free family is
  decided by `cliffordSimAccept` with polynomial `cliffordSimCost`.
-/

namespace PvsBQP

/-! ## 1. Toffoli gate count -/

/-- Number of Toffoli gates in a gate list (matching `DeferredMeasurement.hCount`). -/
def toffoliCount {m : Nat} : List (QGate m) → Nat
  | [] => 0
  | .toffoli _ _ _ _ _ :: gs => toffoliCount gs + 1
  | _ :: gs => toffoliCount gs

/-! ## 2. Boolean linear algebra over `Fin m` and `Bits m` -/

/-- Sign factor `(-1)^b ∈ {+1, -1}`. -/
def sgn (b : Bool) : Int :=
  if b then -1 else 1

theorem sgn_false : sgn false = 1 := rfl
theorem sgn_true : sgn true = -1 := rfl

theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> rfl

theorem sgn_mul_self (a : Bool) : sgn a * sgn a = 1 := by
  cases a <;> rfl

/-- XOR-sum of a boolean function over `Fin m`. -/
def xorFin : (m : Nat) → (Fin m → Bool) → Bool
  | 0, _ => false
  | m + 1, f => xor (f 0) (xorFin m (fun i => f i.succ))

theorem xorFin_congr {m : Nat} {f g : Fin m → Bool} (h : ∀ i, f i = g i) :
    xorFin m f = xorFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xorFin]
    rw [h 0, ih (fun i => h i.succ)]

theorem xorFin_false (m : Nat) : xorFin m (fun _ => false) = false := by
  induction m with
  | zero => rfl
  | succ m ih => simp [xorFin, ih]

theorem xorFin_xor {m : Nat} (f g : Fin m → Bool) :
    xorFin m (fun i => xor (f i) (g i)) = xor (xorFin m f) (xorFin m g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xorFin]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    cases f 0 <;> cases g 0 <;> cases xorFin m (fun i => f i.succ) <;>
      cases xorFin m (fun i => g i.succ) <;> rfl

theorem xorFin_single {m : Nat} (j : Fin m) (b : Bool) :
    xorFin m (fun i => if i = j then b else false) = b := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [xorFin, ↓reduceIte]
      have h0 : xorFin m (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then b else false) =
          false := by
        rw [xorFin_congr (g := fun _ => false) (fun i => by simp [Fin.succ_ne_zero])]
        exact xorFin_false m
      rw [h0, Bool.xor_false]
    | succ j =>
      simp only [xorFin, (Fin.succ_ne_zero j).symm, ↓reduceIte, Bool.false_xor]
      have h1 : (fun i : Fin m => if i.succ = j.succ then b else false) =
          (fun i : Fin m => if i = j then b else false) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · have : i.succ ≠ j.succ := fun e => hij (Fin.succ_inj.mp e)
          simp [hij, this]
      rw [h1, ih j]

theorem xorFin_update {m : Nat} (f : Fin m → Bool) (j : Fin m) (v : Bool) :
    xorFin m (fun i => if i = j then v else f i) = xor (xor (xorFin m f) (f j)) v := by
  have h : (fun i => if i = j then v else f i) =
      (fun i => xor (f i) (if i = j then xor (f j) v else false)) := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      cases f i <;> cases v <;> rfl
    · simp [hij]
  rw [h, xorFin_xor, xorFin_single]
  cases xorFin m f <;> cases f j <;> cases v <;> rfl

/-- `𝔽₂` dot product of two boolean vectors of length `m`. -/
def bitDot {m : Nat} (u v : Fin m → Bool) : Bool :=
  xorFin m (fun i => u i && v i)

theorem bitDot_comm {m : Nat} (u v : Fin m → Bool) : bitDot u v = bitDot v u :=
  xorFin_congr (fun i => Bool.and_comm (u i) (v i))

theorem bitDot_xor_left {m : Nat} (u1 u2 v : Fin m → Bool) :
    bitDot (fun i => xor (u1 i) (u2 i)) v = xor (bitDot u1 v) (bitDot u2 v) := by
  unfold bitDot
  rw [← xorFin_xor]
  exact xorFin_congr (fun i => by dsimp only; cases u1 i <;> cases u2 i <;> cases v i <;> rfl)

theorem bitDot_xor_right {m : Nat} (u v1 v2 : Fin m → Bool) :
    bitDot u (fun i => xor (v1 i) (v2 i)) = xor (bitDot u v1) (bitDot u v2) := by
  rw [bitDot_comm, bitDot_xor_left, bitDot_comm, bitDot_comm v2 u]

theorem bitDot_false_left {m : Nat} (v : Fin m → Bool) :
    bitDot (fun _ => false) v = false := by
  unfold bitDot
  simpa using xorFin_false m

theorem bitDot_false_right {m : Nat} (u : Fin m → Bool) :
    bitDot u (fun _ => false) = false := by
  rw [bitDot_comm]
  exact bitDot_false_left u

theorem bitDot_single_left {m : Nat} (j : Fin m) (v : Fin m → Bool) :
    bitDot (fun i => decide (i = j)) v = v j := by
  unfold bitDot
  have h : (fun i => decide (i = j) && v i) = (fun i => if i = j then v j else false) := by
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h, xorFin_single]

theorem bitDot_single_right {m : Nat} (u : Fin m → Bool) (j : Fin m) :
    bitDot u (fun i => decide (i = j)) = u j := by
  rw [bitDot_comm]
  exact bitDot_single_left j u

/-- Extensionality for `Bits m`. -/
theorem Bits.ext {m : Nat} {a b : Bits m} (h : ∀ i : Fin m, a.get i = b.get i) : a = b := by
  induction a with
  | nil =>
    cases b
    rfl
  | cons x xs ih =>
    cases b with
    | cons y ys =>
      have h0 : x = y := h 0
      have hrest : xs = ys := ih (fun i => h i.succ)
      rw [h0, hrest]

/-- Bitwise XOR of a computational basis state `bs` with a boolean mask `x`. -/
def xorBits : {m : Nat} → Bits m → (Fin m → Bool) → Bits m
  | 0, .nil, _ => .nil
  | _ + 1, .cons b rest, x => .cons (xor b (x 0)) (xorBits rest (fun i => x i.succ))

theorem xorBits_get {m : Nat} (bs : Bits m) (x : Fin m → Bool) (i : Fin m) :
    (xorBits bs x).get i = xor (bs.get i) (x i) := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons b rest ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (fun k => x k.succ) j

theorem xorBits_xorBits {m : Nat} (bs : Bits m) (x y : Fin m → Bool) :
    xorBits (xorBits bs x) y = xorBits bs (fun i => xor (x i) (y i)) := by
  apply Bits.ext
  intro i
  rw [xorBits_get, xorBits_get, xorBits_get, Bool.xor_assoc]

theorem xorBits_false {m : Nat} (bs : Bits m) :
    xorBits bs (fun _ => false) = bs := by
  apply Bits.ext
  intro i
  rw [xorBits_get, Bool.xor_false]

theorem sumOver_xorBits {m : Nat} (x : Fin m → Bool) (f : Bits m → Nat) :
    sumOver m (fun bs => f (xorBits bs x)) = sumOver m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOver, xorBits]
    cases hx : x 0 with
    | false =>
      simp only [Bool.xor_false]
      rw [ih (fun i => x i.succ) (fun bs => f (.cons false bs)),
          ih (fun i => x i.succ) (fun bs => f (.cons true bs))]
    | true =>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_true]
      rw [ih (fun i => x i.succ) (fun bs => f (.cons true bs)),
          ih (fun i => x i.succ) (fun bs => f (.cons false bs)),
          Nat.add_comm]

theorem Bits.get_flip {m : Nat} (bs : Bits m) (t i : Fin m) :
    (bs.flip t).get i = if i = t then !(bs.get t) else bs.get i := by
  by_cases h : i = t
  · subst h
    simp [Bits.flip, Bits.get_set_same]
  · simp [Bits.flip, Bits.get_set_ne bs (Ne.symm h), h]

theorem cnotBit_get {m : Nat} (c t : Fin m) (bs : Bits m) (i : Fin m) :
    (cnotBit c t bs).get i = if i = t then xor (bs.get t) (bs.get c) else bs.get i := by
  unfold cnotBit
  cases hc : bs.get c with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    by_cases hi : i = t
    · subst hi; simp
    · simp [hi]
  | true =>
    simp only [↓reduceIte, Bool.xor_true]
    exact Bits.get_flip bs t i

/-! ## 3. Real Pauli operators in `Z^z X^x` ordering -/

/-- A real Pauli operator `(-1)^sign · Z^z X^x` on `m` qubits. -/
structure Pauli (m : Nat) where
  x : Fin m → Bool
  z : Fin m → Bool
  sign : Bool

/-- Identity Pauli operator `I`. -/
def pauliId {m : Nat} : Pauli m where
  x := fun _ => false
  z := fun _ => false
  sign := false

/-- Single-qubit Pauli `Z_out`. -/
def pauliZ {m : Nat} (out : Fin m) : Pauli m where
  x := fun _ => false
  z := fun i => decide (i = out)
  sign := false

/-- Product of two Pauli operators in `Z^z X^x` ordering:
    `(Z^{z_1} X^{x_1})(Z^{z_2} X^{x_2}) = (-1)^{z_2 · x_1} Z^{z_1 ⊕ z_2} X^{x_1 ⊕ x_2}`. -/
def pauliMul {m : Nat} (p q : Pauli m) : Pauli m where
  x := fun i => xor (p.x i) (q.x i)
  z := fun i => xor (p.z i) (q.z i)
  sign := xor (xor p.sign q.sign) (bitDot q.z p.x)

/-- Symplectic inner product `⟨p, q⟩ = (p.x · q.z) ⊕ (p.z · q.x)`. -/
def symp {m : Nat} (p q : Pauli m) : Bool :=
  xor (bitDot p.x q.z) (bitDot p.z q.x)

theorem symp_comm {m : Nat} (p q : Pauli m) : symp p q = symp q p := by
  unfold symp
  rw [bitDot_comm p.x q.z, bitDot_comm p.z q.x, Bool.xor_comm]

/-- Action of `(-1)^p.sign · Z^{p.z} X^{p.x}` on an amplitude function `Bits m → Int`. -/
def applyPauli {m : Nat} (p : Pauli m) (f : Bits m → Int) : Bits m → Int :=
  fun bs => sgn (xor p.sign (bitDot p.z bs.get)) * f (xorBits bs p.x)

theorem applyPauli_id {m : Nat} (f : Bits m → Int) :
    applyPauli pauliId f = f := by
  funext bs
  simp [applyPauli, pauliId, bitDot_false_left, sgn_false, xorBits_false]

theorem applyPauli_mul {m : Nat} (p q : Pauli m) (f : Bits m → Int) :
    applyPauli p (applyPauli q f) = applyPauli (pauliMul p q) f := by
  funext bs
  simp only [applyPauli, pauliMul]
  rw [xorBits_xorBits]
  have hget : (xorBits bs p.x).get = fun i => xor (bs.get i) (p.x i) :=
    funext (xorBits_get bs p.x)
  rw [hget, bitDot_xor_right, bitDot_xor_left]
  rw [← Int.mul_assoc, ← sgn_xor]
  congr 2
  cases p.sign <;> cases q.sign <;> cases bitDot p.z bs.get <;>
    cases bitDot q.z bs.get <;> cases bitDot q.z p.x <;> rfl

/-- `p` stabilizes the quantum state `st` (i.e. `P |ψ⟩ = |ψ⟩`). -/
def Stabilizes {m : Nat} (p : Pauli m) (st : QState m) : Prop :=
  applyPauli p st.amp = st.amp

theorem stabilizes_id {m : Nat} (st : QState m) : Stabilizes pauliId st :=
  applyPauli_id st.amp

theorem stabilizes_mul {m : Nat} {p q : Pauli m} {st : QState m}
    (hp : Stabilizes p st) (hq : Stabilizes q st) :
    Stabilizes (pauliMul p q) st := by
  unfold Stabilizes at *
  rw [← applyPauli_mul, hq, hp]

/-! ## 4. Clifford conjugation for `{X, CNOT, H}` -/

/-- Conjugate a Pauli operator by a gate `g ∈ {X, CNOT, H}` (identity on `.toffoli`). -/
def conjGate {m : Nat} (g : QGate m) (p : Pauli m) : Pauli m :=
  match g with
  | .x t =>
    { x := p.x
      z := p.z
      sign := xor p.sign (p.z t) }
  | .cnot c t _ =>
    { x := fun i => if i = t then xor (p.x t) (p.x c) else p.x i
      z := fun i => if i = c then xor (p.z c) (p.z t) else p.z i
      sign := p.sign }
  | .h t =>
    { x := fun i => if i = t then p.z t else p.x i
      z := fun i => if i = t then p.x t else p.z i
      sign := xor p.sign (p.x t && p.z t) }
  | .toffoli _ _ _ _ _ => p

/-- Amplitude action of a single gate `g`. -/
def gateAmp {m : Nat} (g : QGate m) (f : Bits m → Int) : Bits m → Int :=
  (applyQGate g ⟨f, 0⟩).amp

theorem applyQGate_amp_eq {m : Nat} (g : QGate m) (st : QState m) :
    (applyQGate g st).amp = gateAmp g st.amp := by
  cases g <;> rfl

theorem bitDot_flip_right {m : Nat} (u : Fin m → Bool) (bs : Bits m) (t : Fin m) :
    bitDot u (bs.flip t).get = xor (bitDot u bs.get) (u t) := by
  unfold bitDot
  have h : (fun i => u i && (bs.flip t).get i) =
      (fun i => if i = t then u t && !(bs.get t) else u i && bs.get i) := by
    funext i
    rw [Bits.get_flip]
    by_cases hi : i = t
    · subst hi; simp
    · simp [hi]
  rw [h, xorFin_update]
  cases xorFin m (fun i => u i && bs.get i) <;> cases u t <;> cases bs.get t <;> rfl

theorem bitDot_cnot_right {m : Nat} (u : Fin m → Bool) (c t : Fin m) (bs : Bits m) :
    bitDot u (cnotBit c t bs).get =
      bitDot (fun i => if i = c then xor (u c) (u t) else u i) bs.get := by
  unfold bitDot
  have h1 : (fun i => u i && (cnotBit c t bs).get i) =
      (fun i => if i = t then u t && xor (bs.get t) (bs.get c) else u i && bs.get i) := by
    funext i
    rw [cnotBit_get c t bs i]
    by_cases hi : i = t
    · subst hi; simp
    · simp [hi]
  have h2 : (fun i => (if i = c then xor (u c) (u t) else u i) && bs.get i) =
      (fun i => if i = c then xor (u c) (u t) && bs.get c else u i && bs.get i) := by
    funext i
    by_cases hi : i = c
    · subst hi; simp
    · simp [hi]
  rw [h1, h2, xorFin_update, xorFin_update]
  cases xorFin m (fun i => u i && bs.get i) <;>
    cases u c <;> cases u t <;> cases bs.get c <;> cases bs.get t <;> rfl

theorem bitDot_set_right {m : Nat} (u : Fin m → Bool) (bs : Bits m) (t : Fin m) (v : Bool) :
    bitDot u (bs.set t v).get =
      xor (xor (bitDot u bs.get) (u t && bs.get t)) (u t && v) := by
  unfold bitDot
  have h : (fun i => u i && (bs.set t v).get i) =
      (fun i => if i = t then u t && v else u i && bs.get i) := by
    funext i
    by_cases hi : i = t
    · subst hi; simp [Bits.get_set_same]
    · simp [Bits.get_set_ne bs (Ne.symm hi), hi]
  rw [h, xorFin_update]

theorem conjGate_applyPauli {m : Nat} (g : QGate m) (hg : toffoliCount [g] = 0)
    (p : Pauli m) (f : Bits m → Int) :
    applyPauli (conjGate g p) (gateAmp g f) = gateAmp g (applyPauli p f) := by
  cases g with
  | toffoli _ _ _ _ _ => simp [toffoliCount] at hg
  | x t =>
    funext bs
    simp only [conjGate, applyPauli, gateAmp, applyQGate]
    rw [bitDot_flip_right]
    have hbits : (xorBits bs p.x).flip t = xorBits (bs.flip t) p.x := by
      apply Bits.ext; intro i
      simp only [Bits.get_flip, xorBits_get]
      by_cases hi : i = t
      · subst hi
        simp only [↓reduceIte]
        cases bs.get i <;> cases p.x i <;> rfl
      · simp [hi]
    rw [hbits]
    congr 2
    cases p.sign <;> cases p.z t <;> cases bitDot p.z bs.get <;> rfl
  | cnot c t hct =>
    funext bs
    have hgate : ∀ (g' : Bits m → Int) (v : Bits m),
        gateAmp (.cnot c t hct) g' v = g' (cnotBit c t v) := by
      intro g' v
      simp only [gateAmp, applyQGate, cnotBit]
      cases v.get c <;> rfl
    rw [hgate (applyPauli p f)]
    simp only [applyPauli, conjGate, hgate f]
    rw [bitDot_cnot_right p.z c t bs]
    have hbits : cnotBit c t (xorBits bs (fun i => if i = t then xor (p.x t) (p.x c) else p.x i)) =
        xorBits (cnotBit c t bs) p.x := by
      apply Bits.ext; intro i
      simp only [cnotBit_get, xorBits_get]
      by_cases hi : i = t
      · subst hi
        simp only [↓reduceIte, hct]
        cases bs.get i <;> cases bs.get c <;> cases p.x i <;> cases p.x c <;> rfl
      · simp [hi]
    rw [hbits]
  | h t =>
    funext bs
    have hh : ∀ (g' : Bits m → Int) (v : Bits m),
        gateAmp (.h t) g' v = g' (v.set t false) + sgn (v.get t) * g' (v.set t true) := by
      intro g' v
      simp only [gateAmp, applyQGate]
      cases v.get t <;> simp [sgn] <;> omega
    rw [hh (applyPauli p f)]
    simp only [applyPauli, conjGate, hh f]
    let pz' : Fin m → Bool := fun i => if i = t then p.x t else p.z i
    let px' : Fin m → Bool := fun i => if i = t then p.z t else p.x i
    let R : Bool := xor (bitDot p.z bs.get) (p.z t && bs.get t)
    have hR' : bitDot pz' bs.get = xor R (p.x t && bs.get t) := by
      unfold R pz' bitDot
      have hsub : (fun i => (if i = t then p.x t else p.z i) && bs.get i) =
          (fun i => if i = t then p.x t && bs.get t else p.z i && bs.get i) := by
        funext i; by_cases hi : i = t <;> simp [hi]
      rw [hsub, xorFin_update]
    have hdot0 : bitDot p.z (bs.set t false).get = R := by
      rw [bitDot_set_right]; simp [R]
    have hdot1 : bitDot p.z (bs.set t true).get = xor R (p.z t) := by
      rw [bitDot_set_right]; simp [R]
    have hget_t : (xorBits bs px').get t = xor (bs.get t) (p.z t) := by
      rw [xorBits_get]; simp [px']
    let v0 : Bits m := (xorBits bs p.x).set t false
    let v1 : Bits m := (xorBits bs p.x).set t true
    have hv0 : (xorBits bs px').set t false = v0 := by
      apply Bits.ext; intro i
      by_cases hi : i = t
      · subst hi; simp [v0, Bits.get_set_same]
      · simp [v0, Bits.get_set_ne _ (Ne.symm hi), xorBits_get, px', hi]
    have hv1 : (xorBits bs px').set t true = v1 := by
      apply Bits.ext; intro i
      by_cases hi : i = t
      · subst hi; simp [v1, Bits.get_set_same]
      · simp [v1, Bits.get_set_ne _ (Ne.symm hi), xorBits_get, px', hi]
    have h0eq : xorBits (bs.set t false) p.x = if p.x t then v1 else v0 := by
      apply Bits.ext; intro i
      rw [xorBits_get]
      by_cases hi : i = t
      · subst hi
        rw [Bits.get_set_same]
        cases p.x i <;> simp [v0, v1, Bits.get_set_same]
      · rw [Bits.get_set_ne _ (Ne.symm hi)]
        cases p.x t <;> simp [v0, v1, Bits.get_set_ne _ (Ne.symm hi), xorBits_get]
    have h1eq : xorBits (bs.set t true) p.x = if p.x t then v0 else v1 := by
      apply Bits.ext; intro i
      rw [xorBits_get]
      by_cases hi : i = t
      · subst hi
        rw [Bits.get_set_same]
        cases p.x i <;> simp [v0, v1, Bits.get_set_same]
      · rw [Bits.get_set_ne _ (Ne.symm hi)]
        cases p.x t <;> simp [v0, v1, Bits.get_set_ne _ (Ne.symm hi), xorBits_get]
    change sgn (xor (xor p.sign (p.x t && p.z t)) (bitDot pz' bs.get)) *
        (f ((xorBits bs px').set t false) +
          sgn ((xorBits bs px').get t) * f ((xorBits bs px').set t true)) =
      sgn (xor p.sign (bitDot p.z (bs.set t false).get)) * f (xorBits (bs.set t false) p.x) +
        sgn (bs.get t) *
          (sgn (xor p.sign (bitDot p.z (bs.set t true).get)) * f (xorBits (bs.set t true) p.x))
    rw [hR', hdot0, hdot1, hget_t, hv0, hv1, h0eq, h1eq]
    cases p.sign <;> cases R <;> cases p.x t <;> cases p.z t <;> cases bs.get t <;>
      simp [sgn] <;> omega

theorem stabilizes_applyQGate {m : Nat} (g : QGate m) (hg : toffoliCount [g] = 0)
    (p : Pauli m) (st : QState m) (hp : Stabilizes p st) :
    Stabilizes (conjGate g p) (applyQGate g st) := by
  unfold Stabilizes at *
  rw [applyQGate_amp_eq, conjGate_applyPauli g hg p st.amp, hp]

/-- Symplectic inner product is preserved by every Clifford gate `g ∈ {X, CNOT, H}`. -/
theorem symp_conjGate {m : Nat} (g : QGate m) (p q : Pauli m) :
    symp (conjGate g p) (conjGate g q) = symp p q := by
  cases g with
  | toffoli _ _ _ _ _ => rfl
  | x t => rfl
  | h t =>
    unfold symp bitDot
    dsimp only [conjGate]
    have h1 : xorFin m (fun i => (if i = t then p.z t else p.x i) && (if i = t then q.x t else q.z i)) =
        xor (xor (xorFin m (fun i => p.x i && q.z i)) (p.x t && q.z t)) (p.z t && q.x t) := by
      have heq : (fun i => (if i = t then p.z t else p.x i) && (if i = t then q.x t else q.z i)) =
          (fun i => if i = t then p.z t && q.x t else p.x i && q.z i) := by
        funext i; by_cases hi : i = t <;> simp [hi]
      rw [heq, xorFin_update]
    have h2 : xorFin m (fun i => (if i = t then p.x t else p.z i) && (if i = t then q.z t else q.x i)) =
        xor (xor (xorFin m (fun i => p.z i && q.x i)) (p.z t && q.x t)) (p.x t && q.z t) := by
      have heq : (fun i => (if i = t then p.x t else p.z i) && (if i = t then q.z t else q.x i)) =
          (fun i => if i = t then p.x t && q.z t else p.z i && q.x i) := by
        funext i; by_cases hi : i = t <;> simp [hi]
      rw [heq, xorFin_update]
    rw [h1, h2]
    cases xorFin m (fun i => p.x i && q.z i) <;> cases xorFin m (fun i => p.z i && q.x i) <;>
      cases p.x t <;> cases p.z t <;> cases q.x t <;> cases q.z t <;> rfl
  | cnot c t hct =>
    unfold symp
    dsimp only [conjGate]
    have hdot : ∀ (a b : Fin m → Bool),
        bitDot (fun i => if i = t then xor (a t) (a c) else a i)
               (fun i => if i = c then xor (b c) (b t) else b i) = bitDot a b := by
      intro a b
      unfold bitDot
      have hsub1 : (fun i => (if i = t then xor (a t) (a c) else a i) &&
          (if i = c then xor (b c) (b t) else b i)) =
          (fun i => if i = t then xor (a t) (a c) && b t else
            (if i = c then a c && xor (b c) (b t) else a i && b i)) := by
        funext i
        by_cases hit : i = t
        · subst hit; simp [hct.symm]
        · by_cases hic : i = c
          · subst hic; simp [hct]
          · simp [hit, hic]
      rw [hsub1, xorFin_update]
      simp only [hct.symm, ↓reduceIte]
      rw [xorFin_update]
      cases xorFin m (fun i => a i && b i) <;>
        cases a c <;> cases a t <;> cases b c <;> cases b t <;> rfl
    rw [hdot p.x q.z, bitDot_comm (fun i => if i = c then xor (p.z c) (p.z t) else p.z i),
        hdot q.x p.z, bitDot_comm q.x p.z]

/-- `conjGate g` is involutive on the `(x, z)` symplectic part for all `g`. -/
theorem conjGate_invol_x {m : Nat} (g : QGate m) (p : Pauli m) (i : Fin m) :
    (conjGate g (conjGate g p)).x i = p.x i := by
  cases g with
  | toffoli _ _ _ _ _ => rfl
  | x t => rfl
  | h t =>
    simp only [conjGate]
    by_cases hi : i = t <;> simp [hi]
  | cnot c t hct =>
    simp only [conjGate]
    by_cases hi : i = t
    · subst hi
      simp only [↓reduceIte, hct, ↓reduceIte]
      cases p.x i <;> cases p.x c <;> rfl
    · simp [hi]

theorem conjGate_invol_z {m : Nat} (g : QGate m) (p : Pauli m) (i : Fin m) :
    (conjGate g (conjGate g p)).z i = p.z i := by
  cases g with
  | toffoli _ _ _ _ _ => rfl
  | x t => rfl
  | h t =>
    simp only [conjGate]
    by_cases hi : i = t <;> simp [hi]
  | cnot c t hct =>
    simp only [conjGate]
    by_cases hi : i = c
    · subst hi
      simp only [↓reduceIte, hct.symm, ↓reduceIte]
      cases p.z i <;> cases p.z t <;> rfl
    · simp [hi]

/-! ## 5. Stabilizer tableau and symplectic basis invariant -/

/-- Aaronson–Gottesman stabilizer tableau for `m` qubits:
    a `2m × 2m` boolean `X/Z` matrix plus `2m` sign bits.
    Rows `0 .. m - 1` are destabilizers; rows `m .. 2m - 1` are stabilizers. -/
structure Tableau (m : Nat) where
  x : Fin (2 * m) → Fin m → Bool
  z : Fin (2 * m) → Fin m → Bool
  sign : Fin (2 * m) → Bool

def Tableau.row {m : Nat} (t : Tableau m) (r : Fin (2 * m)) : Pauli m where
  x := t.x r
  z := t.z r
  sign := t.sign r

def Tableau.destab {m : Nat} (t : Tableau m) (i : Fin m) : Pauli m :=
  t.row ⟨i.val, by omega⟩

def Tableau.stab {m : Nat} (t : Tableau m) (i : Fin m) : Pauli m :=
  t.row ⟨m + i.val, by omega⟩

/-- Initial tableau for computational basis state `|s⟩`:
    `D_i = X_i`, `S_i = (-1)^{s_i} Z_i`. -/
def initTableau {m : Nat} (s : Bits m) : Tableau m where
  x := fun r j => if r.val < m then decide (r.val = j.val) else false
  z := fun r j => if r.val < m then false else decide (r.val - m = j.val)
  sign := fun r => if h : r.val < m then false else s.get ⟨r.val - m, by omega⟩

/-- Update all `2m` rows of a tableau by conjugating with `g`. -/
def updateTableauGate {m : Nat} (g : QGate m) (t : Tableau m) : Tableau m where
  x := fun r => (conjGate g (t.row r)).x
  z := fun r => (conjGate g (t.row r)).z
  sign := fun r => (conjGate g (t.row r)).sign

theorem updateTableauGate_destab {m : Nat} (g : QGate m) (t : Tableau m) (i : Fin m) :
    (updateTableauGate g t).destab i = conjGate g (t.destab i) := rfl

theorem updateTableauGate_stab {m : Nat} (g : QGate m) (t : Tableau m) (i : Fin m) :
    (updateTableauGate g t).stab i = conjGate g (t.stab i) := rfl

/-- Evaluate a gate list on a tableau. -/
def evalTableau {m : Nat} (gs : List (QGate m)) (t : Tableau m) : Tableau m :=
  gs.foldl (fun acc g => updateTableauGate g acc) t

/-- Symplectic dual-basis invariant: every Pauli `v`'s `(x, z)` vector is uniquely
    reconstructed from its symplectic inner products with the tableau's stabilizers and
    destabilizers. -/
def IsSympBasis {m : Nat} (t : Tableau m) : Prop :=
  ∀ (v : Pauli m) (i : Fin m),
    v.x i = xor (xorFin m (fun j => symp v (t.stab j) && (t.destab j).x i))
                (xorFin m (fun j => symp v (t.destab j) && (t.stab j).x i)) ∧
    v.z i = xor (xorFin m (fun j => symp v (t.stab j) && (t.destab j).z i))
                (xorFin m (fun j => symp v (t.destab j) && (t.stab j).z i))

theorem initTableau_destab {m : Nat} (s : Bits m) (j : Fin m) :
    (initTableau s).destab j =
      { x := fun i => decide (j = i), z := fun _ => false, sign := false } := by
  simp only [Tableau.destab, Tableau.row, initTableau]
  have hj : j.val < m := j.isLt
  simp only [hj, ↓reduceIte, ↓reduceDIte]
  congr 1

theorem initTableau_stab {m : Nat} (s : Bits m) (j : Fin m) :
    (initTableau s).stab j =
      { x := fun _ => false, z := fun i => decide (j = i), sign := s.get j } := by
  simp only [Tableau.stab, Tableau.row, initTableau]
  have hj : ¬ (m + j.val < m) := by omega
  simp only [hj, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]
  congr 1

theorem initTableau_isSympBasis {m : Nat} (s : Bits m) :
    IsSympBasis (initTableau s) := by
  intro v i
  have hsymp_s : ∀ j : Fin m, symp v ((initTableau s).stab j) = v.x j := by
    intro j
    rw [initTableau_stab]
    unfold symp
    simp only [bitDot_false_right, Bool.xor_false]
    have hcomm : (fun k => decide (j = k)) = (fun k => decide (k = j)) := by
      funext k
      by_cases h : k = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hcomm, bitDot_single_right]
  have hsymp_d : ∀ j : Fin m, symp v ((initTableau s).destab j) = v.z j := by
    intro j
    rw [initTableau_destab]
    unfold symp
    simp only [bitDot_false_right, Bool.false_xor]
    have hcomm : (fun k => decide (j = k)) = (fun k => decide (k = j)) := by
      funext k
      by_cases h : k = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hcomm, bitDot_single_right]
  constructor
  · have h1 : (fun j => symp v ((initTableau s).stab j) && ((initTableau s).destab j).x i) =
        (fun j => if j = i then v.x i else false) := by
      funext j
      rw [hsymp_s, initTableau_destab]
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    have h2 : (fun j => symp v ((initTableau s).destab j) && ((initTableau s).stab j).x i) =
        (fun _ => false) := by
      funext j
      rw [initTableau_stab]; simp
    rw [h1, h2, xorFin_single, xorFin_false, Bool.xor_false]
  · have h1 : (fun j => symp v ((initTableau s).stab j) && ((initTableau s).destab j).z i) =
        (fun _ => false) := by
      funext j
      rw [initTableau_destab]; simp
    have h2 : (fun j => symp v ((initTableau s).destab j) && ((initTableau s).stab j).z i) =
        (fun j => if j = i then v.z i else false) := by
      funext j
      rw [hsymp_d, initTableau_stab]
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [h1, h2, xorFin_false, xorFin_single, Bool.false_xor]

/-- `updateTableauGate g` preserves `IsSympBasis` for every gate `g`. -/
theorem updateTableauGate_isSympBasis {m : Nat} (g : QGate m) (t : Tableau m)
    (ht : IsSympBasis t) : IsSympBasis (updateTableauGate g t) := by
  intro v i
  let u := conjGate g v
  have hsymp_s : ∀ j, symp v ((updateTableauGate g t).stab j) = symp u (t.stab j) := by
    intro j
    rw [updateTableauGate_stab]
    have h := symp_conjGate g u (t.stab j)
    have hxz : symp (conjGate g u) (conjGate g (t.stab j)) = symp v (conjGate g (t.stab j)) := by
      unfold symp
      have hx : (conjGate g u).x = v.x := funext (conjGate_invol_x g v)
      have hz : (conjGate g u).z = v.z := funext (conjGate_invol_z g v)
      rw [hx, hz]
    rw [← hxz, h]
  have hsymp_d : ∀ j, symp v ((updateTableauGate g t).destab j) = symp u (t.destab j) := by
    intro j
    rw [updateTableauGate_destab]
    have h := symp_conjGate g u (t.destab j)
    have hxz : symp (conjGate g u) (conjGate g (t.destab j)) = symp v (conjGate g (t.destab j)) := by
      unfold symp
      have hx : (conjGate g u).x = v.x := funext (conjGate_invol_x g v)
      have hz : (conjGate g u).z = v.z := funext (conjGate_invol_z g v)
      rw [hx, hz]
    rw [← hxz, h]
  simp only [hsymp_s, hsymp_d]
  cases g with
  | toffoli _ _ _ _ _ =>
    exact ht v i
  | x q =>
    exact ht u i
  | h q =>
    by_cases hi : i = q
    · subst hi
      have hvx : v.x i = u.z i := by simp [u, conjGate]
      have hvz : v.z i = u.x i := by simp [u, conjGate]
      have hux := (ht u i).1
      have huz := (ht u i).2
      simp only [updateTableauGate_destab, updateTableauGate_stab, conjGate, ↓reduceIte]
      exact ⟨hvx.trans huz, hvz.trans hux⟩
    · have hvx : v.x i = u.x i := by simp [u, conjGate, hi]
      have hvz : v.z i = u.z i := by simp [u, conjGate, hi]
      have hux := (ht u i).1
      have huz := (ht u i).2
      simp only [updateTableauGate_destab, updateTableauGate_stab, conjGate, hi, ↓reduceIte]
      exact ⟨hvx.trans hux, hvz.trans huz⟩
  | cnot c q hcq =>
    constructor
    · by_cases hi : i = q
      · subst hi
        have hq := (ht u i).1
        have hc := (ht u c).1
        have hux_q : u.x i = xor (v.x i) (v.x c) := by simp [u, conjGate]
        have hux_c : u.x c = v.x c := by simp [u, conjGate, hcq]
        have hvx : v.x i = xor (u.x i) (u.x c) := by
          rw [hux_q, hux_c]; cases v.x i <;> cases v.x c <;> rfl
        rw [hvx, hq, hc]
        simp only [updateTableauGate_destab, updateTableauGate_stab, conjGate, ↓reduceIte]
        have hlin1 : xorFin m (fun j => symp u (t.stab j) && xor ((t.destab j).x i) ((t.destab j).x c)) =
            xor (xorFin m (fun j => symp u (t.stab j) && (t.destab j).x i))
                (xorFin m (fun j => symp u (t.stab j) && (t.destab j).x c)) := by
          rw [← xorFin_xor]
          exact xorFin_congr (fun j => by cases symp u (t.stab j) <;> cases (t.destab j).x i <;> cases (t.destab j).x c <;> rfl)
        have hlin2 : xorFin m (fun j => symp u (t.destab j) && xor ((t.stab j).x i) ((t.stab j).x c)) =
            xor (xorFin m (fun j => symp u (t.destab j) && (t.stab j).x i))
                (xorFin m (fun j => symp u (t.destab j) && (t.stab j).x c)) := by
          rw [← xorFin_xor]
          exact xorFin_congr (fun j => by cases symp u (t.destab j) <;> cases (t.stab j).x i <;> cases (t.stab j).x c <;> rfl)
        rw [hlin1, hlin2]
        cases xorFin m (fun j => symp u (t.stab j) && (t.destab j).x i) <;>
          cases xorFin m (fun j => symp u (t.destab j) && (t.stab j).x i) <;>
          cases xorFin m (fun j => symp u (t.stab j) && (t.destab j).x c) <;>
          cases xorFin m (fun j => symp u (t.destab j) && (t.stab j).x c) <;> rfl
      · have hux : u.x i = v.x i := by simp [u, conjGate, hi]
        rw [← hux]
        simp only [updateTableauGate_destab, updateTableauGate_stab, conjGate, hi, ↓reduceIte]
        exact (ht u i).1
    · by_cases hi : i = c
      · subst hi
        have hc := (ht u i).2
        have hq := (ht u q).2
        have huz_c : u.z i = xor (v.z i) (v.z q) := by simp [u, conjGate]
        have huz_q : u.z q = v.z q := by simp [u, conjGate, hcq.symm]
        have hvz : v.z i = xor (u.z i) (u.z q) := by
          rw [huz_c, huz_q]; cases v.z i <;> cases v.z q <;> rfl
        rw [hvz, hc, hq]
        simp only [updateTableauGate_destab, updateTableauGate_stab, conjGate, ↓reduceIte]
        have hlin1 : xorFin m (fun j => symp u (t.stab j) && xor ((t.destab j).z i) ((t.destab j).z q)) =
            xor (xorFin m (fun j => symp u (t.stab j) && (t.destab j).z i))
                (xorFin m (fun j => symp u (t.stab j) && (t.destab j).z q)) := by
          rw [← xorFin_xor]
          exact xorFin_congr (fun j => by cases symp u (t.stab j) <;> cases (t.destab j).z i <;> cases (t.destab j).z q <;> rfl)
        have hlin2 : xorFin m (fun j => symp u (t.destab j) && xor ((t.stab j).z i) ((t.stab j).z q)) =
            xor (xorFin m (fun j => symp u (t.destab j) && (t.stab j).z i))
                (xorFin m (fun j => symp u (t.destab j) && (t.stab j).z q)) := by
          rw [← xorFin_xor]
          exact xorFin_congr (fun j => by cases symp u (t.destab j) <;> cases (t.stab j).z i <;> cases (t.stab j).z q <;> rfl)
        rw [hlin1, hlin2]
        cases xorFin m (fun j => symp u (t.stab j) && (t.destab j).z i) <;>
          cases xorFin m (fun j => symp u (t.destab j) && (t.stab j).z i) <;>
          cases xorFin m (fun j => symp u (t.stab j) && (t.destab j).z q) <;>
          cases xorFin m (fun j => symp u (t.destab j) && (t.stab j).z q) <;> rfl
      · have huz : u.z i = v.z i := by simp [u, conjGate, hi]
        rw [← huz]
        simp only [updateTableauGate_destab, updateTableauGate_stab, conjGate, hi, ↓reduceIte]
        exact (ht u i).2

/-- Combined tableau invariant: symplectic dual basis + every stabilizer row stabilizes `st`. -/
def TableauInv {m : Nat} (t : Tableau m) (st : QState m) : Prop :=
  IsSympBasis t ∧ ∀ i : Fin m, Stabilizes (t.stab i) st

theorem initTableau_inv {m : Nat} (s : Bits m) :
    TableauInv (initTableau s) (basisState s) := by
  refine ⟨initTableau_isSympBasis s, fun i => ?_⟩
  unfold Stabilizes
  rw [initTableau_stab]
  funext bs
  simp only [applyPauli, basisState, xorBits_false]
  have hdot : bitDot (fun k => decide (i = k)) bs.get = bs.get i := by
    have hcomm : (fun k => decide (i = k)) = (fun k => decide (k = i)) := by
      funext k
      by_cases h : k = i
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hcomm, bitDot_single_left]
  rw [hdot]
  by_cases h : bs = s
  · subst h
    simp [sgn]
  · simp [h]

theorem evalTableau_inv {m : Nat} (gs : List (QGate m)) :
    ∀ (t : Tableau m) (st : QState m),
      toffoliCount gs = 0 →
      TableauInv t st →
      TableauInv (evalTableau gs t) (evalQGates gs st) := by
  induction gs with
  | nil =>
    intro t st _ hinv
    exact hinv
  | cons g gs ih =>
    intro t st ht hinv
    have hgt : toffoliCount [g] = 0 ∧ toffoliCount gs = 0 := by
      cases g <;> simp [toffoliCount] at ht ⊢
      all_goals exact ht
    simp only [evalTableau, evalQGates, List.foldl_cons]
    apply ih (updateTableauGate g t) (applyQGate g st) hgt.2
    refine ⟨updateTableauGate_isSympBasis g t hinv.1, fun i => ?_⟩
    rw [updateTableauGate_stab]
    exact stabilizes_applyQGate g hgt.1 (t.stab i) st (hinv.2 i)

/-! ## 6. Stabilizer product and classical decision procedure -/

/-- Product of the masked stabilizer rows `∏_{j : mask j} S_j`. -/
def prodStabs {m : Nat} (t : Tableau m) (mask : Fin m → Bool) : Pauli m :=
  (List.finRange m).foldl (fun acc j => if mask j then pauliMul acc (t.stab j) else acc) pauliId

/-- Helper: folding a product over a list of indices stabilizes `st`. -/
theorem foldl_prodStabs_stabilizes {m : Nat} (t : Tableau m) (mask : Fin m → Bool) (st : QState m)
    (hS : ∀ j : Fin m, Stabilizes (t.stab j) st) :
    ∀ (l : List (Fin m)) (acc : Pauli m),
      Stabilizes acc st →
      Stabilizes (l.foldl (fun a j => if mask j then pauliMul a (t.stab j) else a) acc) st := by
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons j js ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    cases mask j
    · exact hacc
    · exact stabilizes_mul hacc (hS j)

theorem prodStabs_stabilizes {m : Nat} (t : Tableau m) (mask : Fin m → Bool) (st : QState m)
    (hS : ∀ j : Fin m, Stabilizes (t.stab j) st) :
    Stabilizes (prodStabs t mask) st :=
  foldl_prodStabs_stabilizes t mask st hS (List.finRange m) pauliId (stabilizes_id st)

/-- Helper: `(List.finRange m).foldl` XORs over `Fin m` match `xorFin m`. -/
theorem foldl_xor_finRange {m : Nat} (f : Fin m → Bool) :
    ∀ (init : Bool),
      (List.finRange m).foldl (fun acc j => xor acc (f j)) init = xor init (xorFin m f) := by
  induction m with
  | zero =>
    intro init
    simp [xorFin]
  | succ m ih =>
    intro init
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
    simp only [xorFin]
    rw [ih (fun j => f j.succ) (xor init (f 0)), Bool.xor_assoc]

theorem foldl_prodStabs_x {m : Nat} (t : Tableau m) (mask : Fin m → Bool) (i : Fin m) :
    ∀ (l : List (Fin m)) (acc : Pauli m),
      (l.foldl (fun a j => if mask j then pauliMul a (t.stab j) else a) acc).x i =
      l.foldl (fun b j => xor b (mask j && (t.stab j).x i)) (acc.x i) := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons j js ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    cases mask j <;> simp [pauliMul]

theorem foldl_prodStabs_z {m : Nat} (t : Tableau m) (mask : Fin m → Bool) (i : Fin m) :
    ∀ (l : List (Fin m)) (acc : Pauli m),
      (l.foldl (fun a j => if mask j then pauliMul a (t.stab j) else a) acc).z i =
      l.foldl (fun b j => xor b (mask j && (t.stab j).z i)) (acc.z i) := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons j js ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    cases mask j <;> simp [pauliMul]

theorem prodStabs_x {m : Nat} (t : Tableau m) (mask : Fin m → Bool) (i : Fin m) :
    (prodStabs t mask).x i = xorFin m (fun j => mask j && (t.stab j).x i) := by
  unfold prodStabs
  rw [foldl_prodStabs_x, foldl_xor_finRange]
  simp [pauliId]

theorem prodStabs_z {m : Nat} (t : Tableau m) (mask : Fin m → Bool) (i : Fin m) :
    (prodStabs t mask).z i = xorFin m (fun j => mask j && (t.stab j).z i) := by
  unfold prodStabs
  rw [foldl_prodStabs_z, foldl_xor_finRange]
  simp [pauliId]

/-- Gottesman–Knill classical simulator for a Toffoli-free quantum circuit.
    Returns `true` iff the final state has deterministic output `1` (hence `accepts`). -/
def cliffordSimAccept {n : Nat} (c : QuantumCircuit n) (x : Bits n) : Bool :=
  let m := n + c.ancillas
  let t := evalTableau c.gates (initTableau (x.padZeros c.ancillas))
  if (List.finRange m).any (fun j => (t.stab j).x c.output) then
    false
  else
    (prodStabs t (fun j => (t.destab j).x c.output)).sign

theorem stateNormSq_runQuantum {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    stateNormSq (runQuantum c x) = 2 ^ (runQuantum c x).hadamards := by
  unfold runQuantum
  rw [evalQGates_stateNormSq, evalQGates_hadamards]
  have h0 : (basisState (x.padZeros c.ancillas)).hadamards = 0 := rfl
  have hnorm : stateNormSq (basisState (x.padZeros c.ancillas)) = 1 := by
    unfold stateNormSq basisState
    have hfun : (fun bs : Bits (n + c.ancillas) =>
        (if bs = x.padZeros c.ancillas then (1 : Int) else 0).natAbs ^ 2) =
        (fun bs => if bs = x.padZeros c.ancillas then 1 else 0) := by
      funext bs
      by_cases h : bs = x.padZeros c.ancillas <;> simp [h]
    rw [hfun, sumOver_ite_eq]
  rw [h0, hnorm, Nat.zero_add, Nat.mul_one]

/-- **Gottesman–Knill correctness theorem**: for every Toffoli-free circuit `c`,
    `cliffordSimAccept c x = true` iff `c` accepts `x`. -/
theorem cliffordSimAccept_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (ht : toffoliCount c.gates = 0) :
    cliffordSimAccept c x = true ↔ accepts (runQuantum c x) c.output := by
  let m := n + c.ancillas
  let st := runQuantum c x
  let t := evalTableau c.gates (initTableau (x.padZeros c.ancillas))
  have hinv : TableauInv t st :=
    evalTableau_inv c.gates (initTableau (x.padZeros c.ancillas))
      (basisState (x.padZeros c.ancillas)) ht (initTableau_inv (x.padZeros c.ancillas))
  have hNorm : stateNormSq st = 2 ^ st.hadamards := stateNormSq_runQuantum c x
  have hPowPos : 0 < 2 ^ st.hadamards := Nat.two_pow_pos _
  change (if (List.finRange m).any (fun j => (t.stab j).x c.output) then false
          else (prodStabs t (fun j => (t.destab j).x c.output)).sign) = true ↔
         accepts st c.output
  cases hany : (List.finRange m).any (fun j => (t.stab j).x c.output) with
  | true =>
    -- Case 1: some stabilizer S_j anticommutes with Z_out, so output probability is 1/2.
    simp only [↓reduceIte, Bool.false_eq_true, false_iff]
    rw [List.any_eq_true] at hany
    obtain ⟨j, _, hjx⟩ := hany
    let p := t.stab j
    have hpStab : Stabilizes p st := hinv.2 j
    have hsq : ∀ bs : Bits m, (st.amp (xorBits bs p.x)).natAbs ^ 2 = (st.amp bs).natAbs ^ 2 := by
      intro bs
      have h1 : applyPauli p st.amp bs = st.amp bs := congrFun hpStab bs
      simp only [applyPauli] at h1
      rw [← h1]
      cases xor p.sign (bitDot p.z bs.get) <;> simp [sgn]
    have hflip : acceptWeight st c.output =
        sumOver m (fun bs => if !(bs.get c.output) then (st.amp bs).natAbs ^ 2 else 0) := by
      unfold acceptWeight
      rw [← sumOver_xorBits p.x (fun bs => if bs.get c.output then (st.amp bs).natAbs ^ 2 else 0)]
      apply sumOver_congr
      intro bs
      rw [xorBits_get, hjx, Bool.xor_true, hsq bs]
    have htwo : 2 * acceptWeight st c.output = stateNormSq st := by
      have hsum : acceptWeight st c.output + acceptWeight st c.output = stateNormSq st := by
        calc acceptWeight st c.output + acceptWeight st c.output
            = acceptWeight st c.output +
              sumOver m (fun bs => if !(bs.get c.output) then (st.amp bs).natAbs ^ 2 else 0) :=
                congrArg (acceptWeight st c.output + ·) hflip
          _ = sumOver m (fun bs =>
                (if bs.get c.output then (st.amp bs).natAbs ^ 2 else 0) +
                (if !(bs.get c.output) then (st.amp bs).natAbs ^ 2 else 0)) := (sumOver_add _ _).symm
          _ = stateNormSq st := by
                unfold stateNormSq
                apply sumOver_congr
                intro bs
                cases bs.get c.output <;> simp
      omega
    unfold accepts
    rw [hNorm] at htwo
    omega
  | false =>
    -- Case 2: all stabilizers commute with Z_out; prodStabs gives ±Z_out.
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hall : ∀ j : Fin m, (t.stab j).x c.output = false := by
      intro j
      cases hx : (t.stab j).x c.output with
      | false => rfl
      | true =>
        have htrue : (List.finRange m).any (fun k => (t.stab k).x c.output) = true := by
          rw [List.any_eq_true]
          exact ⟨j, List.mem_finRange j, hx⟩
        rw [htrue] at hany
        exact Bool.noConfusion hany
    let mask : Fin m → Bool := fun j => (t.destab j).x c.output
    let P : Pauli m := prodStabs t mask
    have hPStab : Stabilizes P st := prodStabs_stabilizes t mask st hinv.2
    -- Show P.x = 0 and P.z = δ_{c.output} using IsSympBasis on pauliZ c.output
    have hsympZ_s : ∀ j : Fin m, symp (pauliZ c.output) (t.stab j) = false := by
      intro j
      unfold symp pauliZ
      rw [bitDot_false_left, Bool.false_xor, bitDot_single_left, hall j]
    have hsympZ_d : ∀ j : Fin m, symp (pauliZ c.output) (t.destab j) = mask j := by
      intro j
      unfold symp pauliZ mask
      rw [bitDot_false_left, Bool.false_xor, bitDot_single_left]
    have hPx : P.x = fun _ => false := by
      funext i
      have hbasis := (hinv.1 (pauliZ c.output) i).1
      simp only [hsympZ_s, hsympZ_d, Bool.false_and, xorFin_false, Bool.false_xor] at hbasis
      simp only [pauliZ] at hbasis
      rw [prodStabs_x, ← hbasis]
    have hPz : P.z = fun i => decide (i = c.output) := by
      funext i
      have hbasis := (hinv.1 (pauliZ c.output) i).2
      simp only [hsympZ_s, hsympZ_d, Bool.false_and, xorFin_false, Bool.false_xor] at hbasis
      simp only [pauliZ] at hbasis
      rw [prodStabs_z, ← hbasis]
    have hamp : ∀ bs : Bits m, st.amp bs = sgn (xor P.sign (bs.get c.output)) * st.amp bs := by
      intro bs
      have h1 : applyPauli P st.amp bs = st.amp bs := congrFun hPStab bs
      simp only [applyPauli, hPx, hPz, xorBits_false] at h1
      rw [bitDot_single_left] at h1
      exact h1.symm
    change P.sign = true ↔ accepts st c.output
    cases hPs : P.sign with
    | true =>
      -- P = -Z_out stabilizes st ⇒ amp bs = 0 whenever bs.get c.output = false ⇒ acceptWeight = 2^h
      simp only [true_iff]
      have hzero : ∀ bs : Bits m, bs.get c.output = false → st.amp bs = 0 := by
        intro bs hbf
        have h1 := hamp bs
        rw [hPs, hbf] at h1
        simp [sgn] at h1
        omega
      have hw : acceptWeight st c.output = stateNormSq st := by
        unfold acceptWeight stateNormSq
        apply sumOver_congr
        intro bs
        cases hbo : bs.get c.output with
        | true => simp
        | false => simp [hzero bs hbo]
      unfold accepts
      rw [hw, hNorm]
      omega
    | false =>
      -- P = +Z_out stabilizes st ⇒ amp bs = 0 whenever bs.get c.output = true ⇒ acceptWeight = 0
      simp only [Bool.false_eq_true, false_iff]
      have hzero : ∀ bs : Bits m, bs.get c.output = true → st.amp bs = 0 := by
        intro bs hbt
        have h1 := hamp bs
        rw [hPs, hbt] at h1
        simp [sgn] at h1
        omega
      have hw : acceptWeight st c.output = 0 := by
        unfold acceptWeight
        calc sumOver m (fun bs => if bs.get c.output then (st.amp bs).natAbs ^ 2 else 0)
            = sumOver m (fun _ => 0) := by
                apply sumOver_congr
                intro bs
                cases hbo : bs.get c.output with
                | false => simp
                | true => simp [hzero bs hbo]
          _ = 0 := sumOver_zero
      unfold accepts
      rw [hw]
      omega

/-! ## 7. Polynomial cost model and `toffoliFree_bqp_classical` -/

/-- Explicit elementary bit-operation cost model for `cliffordSimAccept`:
    * `initTableau`: `(2 * m) * (2 * m + 1)` entries initialized,
    * `evalTableau`: `|gates|` updates across `2 * m` rows,
    * output check + `prodStabs`: `m` checks plus at most `m` Pauli products of cost `3 * m`. -/
def cliffordSimCost {n : Nat} (c : QuantumCircuit n) : Nat :=
  let m := n + c.ancillas
  (2 * m) * (2 * m + 1) + c.gates.length * (2 * m) + m + m * (3 * m)

/-- Explicit polynomial upper bound on `cliffordSimCost`. -/
theorem cliffordSimCost_le {n : Nat} (c : QuantumCircuit n) :
    cliffordSimCost c ≤ 8 * (n + c.ancillas + 1) ^ 2 * (c.gates.length + 1) := by
  let m := n + c.ancillas
  let g := c.gates.length
  change (2 * m) * (2 * m + 1) + g * (2 * m) + m + m * (3 * m) ≤ 8 * (m + 1) ^ 2 * (g + 1)
  have h1 : (m + 1) ^ 2 = m * m + 2 * m + 1 := by
    rw [Nat.pow_two]; grind
  rw [h1]
  have h2 : 8 * (m * m + 2 * m + 1) * (g + 1) =
      8 * (m * m * g) + 16 * (m * g) + 8 * g + 8 * (m * m) + 16 * m + 8 := by
    grind
  rw [h2]
  have h3 : 2 * m * (2 * m + 1) + g * (2 * m) + m + m * (3 * m) =
      7 * (m * m) + 3 * m + 2 * (m * g) := by
    grind
  rw [h3]
  omega

/-- **Polynomial simulation cost**: every polynomial-size quantum circuit family has
    `PolyBounded` `cliffordSimCost` (independent of Hadamard count). -/
theorem cliffordSimCost_poly {f : QuantumFamily}
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PolyBounded (fun n => cliffordSimCost (f n)) := by
  apply PolyBounded.mono (fun n => cliffordSimCost_le (f n))
  have hm : PolyBounded (fun n => n + (f n).ancillas + 1) :=
    PolyBounded.add
      (PolyBounded.add
        (PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1))
        hAnc)
      (PolyBounded.const 1)
  have hm2 : PolyBounded (fun n => (n + (f n).ancillas + 1) ^ 2) := by
    have hmul := PolyBounded.mul hm hm
    exact PolyBounded.mono (fun n => by rw [Nat.pow_two]; exact Nat.le_refl _) hmul
  exact PolyBounded.mul
    (PolyBounded.scale 8 hm2)
    (PolyBounded.add hGates (PolyBounded.const 1))

/-- **Toffoli-free BQP is classically simulable in polynomial time**: every `BQP U`
    language decided by a Toffoli-free `{X, CNOT, H}` circuit family is decided by
    `cliffordSimAccept` with polynomial `cliffordSimCost`. -/
theorem toffoliFree_bqp_classical {U : Uniformity} {L : Language} {f : QuantumFamily}
    (_hU : U.quantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hT : ∀ n, toffoliCount (f n).gates = 0) :
    (∀ x : List Bool, L x ↔ cliffordSimAccept (f x.length) (Bits.ofList x) = true) ∧
    PolyBounded (fun n => cliffordSimCost (f n)) := by
  refine ⟨fun x => ?_, cliffordSimCost_poly hAnc hGates⟩
  rw [cliffordSimAccept_iff (f x.length) (Bits.ofList x) (hT x.length)]
  constructor
  · exact (hDec x).1
  · intro ha
    apply Classical.byContradiction
    intro hn
    exact accepts_not_rejects _ _ ha ((hDec x).2 hn)

end PvsBQP
