import DeferredMeasurement

/-!
# Stage 3, piece 1: exact one-qubit real encoding of complex amplitudes

The circuit model of `PvsBQP.lean` has integer (real, dyadic) amplitudes only.  We encode a
complex state `ψ = x + i·y` on `m` wires into a real state on `m + 1` wires by adding one
global wire `I` (wire `0`, the head bit of `Bits (m+1)`), initialised to `|0⟩_I`:

  `Φ(ψ) = x ⊗ |0⟩_I + y ⊗ |1⟩_I`.

Proved here (all exact, over `Int`, no axioms beyond the standard three):

* `applyQGate_lift` / `evalQGates_lift` — every real gate (`X`, `CNOT`, `Toffoli`, `H`)
  acting on non-`I` wires commutes with `Φ`: it acts independently on the `|0⟩_I` and
  `|1⟩_I` blocks (`applyC` = apply the real gate to `x` and to `y`).
* `applyC_mulI` — those gates are `ℂ`-linear (commute with multiplication by `i`).
* `eval_cSdag` — the 4-gate gadget `[CNOT c I, H I, CNOT c I, H I]` is exactly a
  controlled-`S†`: identity on `c = 0` and multiplication by `-i` on `c = 1`
  (`x|0⟩+y|1⟩ ↦ y|0⟩ - x|1⟩`).  The two Hadamards scale integer amplitudes by `2` and
  `hadamards` by `2`, so the represented amplitudes `amp / (√2)^hadamards` are unchanged.
* `acceptWeight_encode` / `stateNormSq_encode` — the norm/weight bridge: tracing out `I`,
  the integer acceptance weight of `Φ(ψ)` on a non-`I` output wire equals
  `Σ_{b : out = 1} (x_b² + y_b²) = ‖Π_out ψ‖²_ℂ`.

`PvsBQP.lean` is not modified.
-/

namespace PvsBQP
namespace RealEnc

/-! ### `Bits` on a `cons` and a successor index -/

theorem get_cons_succ {m : Nat} (b : Bool) (bs : Bits m) (i : Fin m) :
    (Bits.cons b bs).get i.succ = bs.get i := by
  cases i; rfl

theorem set_cons_succ {m : Nat} (b : Bool) (bs : Bits m) (i : Fin m) (v : Bool) :
    (Bits.cons b bs).set i.succ v = .cons b (bs.set i v) := by
  cases i; rfl

theorem flip_cons_succ {m : Nat} (b : Bool) (bs : Bits m) (i : Fin m) :
    (Bits.cons b bs).flip i.succ = .cons b (bs.flip i) := by
  unfold Bits.flip; rw [get_cons_succ, set_cons_succ]

theorem get_cons_zero {m : Nat} (b : Bool) (bs : Bits m) :
    (Bits.cons b bs).get 0 = b := rfl

theorem set_cons_zero {m : Nat} (b : Bool) (bs : Bits m) (v : Bool) :
    (Bits.cons b bs).set 0 v = .cons v bs := rfl

theorem flip_cons_zero {m : Nat} (b : Bool) (bs : Bits m) :
    (Bits.cons b bs).flip 0 = .cons (!b) bs := rfl

/-! ### Complex states and the encoding `Φ` -/

/-- A complex state `x + i·y` with exact amplitudes `(x bs + i·y bs) / (√2)^hadamards`. -/
structure CState (m : Nat) where
  re : Bits m → Int
  im : Bits m → Int
  hadamards : Nat

/-- The global imaginary wire `I` is wire `0` of the encoded register. -/
def wireI (m : Nat) : Fin (m + 1) := 0

/-- `Φ(ψ) = x ⊗ |0⟩_I + y ⊗ |1⟩_I`. -/
def encode {m : Nat} (ψ : CState m) : QState (m + 1) where
  amp := fun bs => match bs with
    | .cons false b => ψ.re b
    | .cons true b => ψ.im b
  hadamards := ψ.hadamards

@[simp] theorem encode_amp_false {m : Nat} (ψ : CState m) (b : Bits m) :
    (encode ψ).amp (.cons false b) = ψ.re b := rfl

@[simp] theorem encode_amp_true {m : Nat} (ψ : CState m) (b : Bits m) :
    (encode ψ).amp (.cons true b) = ψ.im b := rfl

/-- Embedding a real basis state: `Φ(|s⟩) = |0⟩_I ⊗ |s⟩`. -/
def CState.basis {m : Nat} (s : Bits m) : CState m where
  re := (basisState s).amp
  im := fun _ => 0
  hadamards := 0

theorem encode_basis {m : Nat} (s : Bits m) :
    encode (CState.basis s) = basisState (.cons false s) := by
  apply QState.ext'
  · intro bs
    cases bs with
    | cons b rest =>
      cases b <;> simp [encode, CState.basis, basisState]
  · rfl

/-- Multiplication by `i`: `x + iy ↦ -y + ix`. -/
def CState.mulI {m : Nat} (ψ : CState m) : CState m where
  re := fun b => - ψ.im b
  im := ψ.re
  hadamards := ψ.hadamards

/-- Multiplication by `-i`: `x + iy ↦ y - ix`. -/
def CState.mulNegI {m : Nat} (ψ : CState m) : CState m where
  re := ψ.im
  im := fun b => - ψ.re b
  hadamards := ψ.hadamards

/-! ### Real gates on non-`I` wires -/

/-- Shift a gate on `m` wires to the non-`I` wires `1..m` of the encoded register. -/
def liftGate {m : Nat} : QGate m → QGate (m + 1)
  | .x t => .x t.succ
  | .cnot c t h => .cnot c.succ t.succ (fun e => h (Fin.succ_inj.mp e))
  | .toffoli c1 c2 t h1 h2 =>
      .toffoli c1.succ c2.succ t.succ (fun e => h1 (Fin.succ_inj.mp e))
        (fun e => h2 (Fin.succ_inj.mp e))
  | .h t => .h t.succ

/-- A real gate applied blockwise to `x` and to `y`. -/
def applyC {m : Nat} (g : QGate m) (ψ : CState m) : CState m where
  re := (applyQGate g ⟨ψ.re, ψ.hadamards⟩).amp
  im := (applyQGate g ⟨ψ.im, ψ.hadamards⟩).amp
  hadamards := (applyQGate g ⟨ψ.re, ψ.hadamards⟩).hadamards

def evalC {m : Nat} (gs : List (QGate m)) (ψ : CState m) : CState m :=
  gs.foldl (fun acc g => applyC g acc) ψ

/-- Real gates on non-`I` wires commute with `Φ`. -/
theorem applyQGate_lift {m : Nat} (g : QGate m) (ψ : CState m) :
    applyQGate (liftGate g) (encode ψ) = encode (applyC g ψ) := by
  apply QState.ext'
  · intro bs
    cases bs with
    | cons b rest =>
      cases g <;> cases b <;>
        simp only [applyQGate, liftGate, applyC, flip_cons_succ, get_cons_succ, set_cons_succ,
          encode_amp_false, encode_amp_true] <;> split <;> rfl
  · cases g <;> rfl

theorem evalQGates_lift {m : Nat} (gs : List (QGate m)) :
    ∀ (ψ : CState m), evalQGates (gs.map liftGate) (encode ψ) = encode (evalC gs ψ) := by
  induction gs with
  | nil => intro ψ; rfl
  | cons g gs ih =>
    intro ψ
    simp only [List.map_cons, evalQGates, evalC, List.foldl_cons] at ih ⊢
    rw [applyQGate_lift]
    exact ih _

/-- Real gates are `ℂ`-linear: they commute with multiplication by `i`. -/
theorem applyC_mulI {m : Nat} (g : QGate m) (ψ : CState m) :
    applyC g ψ.mulI = (applyC g ψ).mulI := by
  cases g <;> simp only [applyC, CState.mulI, applyQGate, CState.mk.injEq] <;>
    refine ⟨?_, ?_, ?_⟩ <;> (try trivial) <;> (try rfl) <;> funext bs <;> (try split) <;> omega

/-! ### Exact controlled-`S†` -/

theorem zero_ne_succ {m : Nat} (c : Fin m) : c.succ ≠ (0 : Fin (m + 1)) :=
  Fin.succ_ne_zero c

/-- `cSdag c = [CNOT c I, H I, CNOT c I, H I]` with control `c` a non-`I` wire. -/
def cSdag {m : Nat} (c : Fin m) : List (QGate (m + 1)) :=
  [.cnot c.succ 0 (zero_ne_succ c), .h 0, .cnot c.succ 0 (zero_ne_succ c), .h 0]

/-- The result of `cSdag c`: `2·ψ` where `c = 0` and `2·(-i ψ)` where `c = 1`, at two extra
    Hadamards (so the represented amplitudes are exactly `ψ` resp. `-iψ`). -/
def cSdagC {m : Nat} (c : Fin m) (ψ : CState m) : CState m where
  re := fun b => if b.get c then 2 * ψ.im b else 2 * ψ.re b
  im := fun b => if b.get c then -(2 * ψ.re b) else 2 * ψ.im b
  hadamards := ψ.hadamards + 2

theorem eval_cSdag {m : Nat} (c : Fin m) (ψ : CState m) :
    evalQGates (cSdag c) (encode ψ) = encode (cSdagC c ψ) := by
  apply QState.ext'
  · intro bs
    cases bs with
    | cons b rest =>
      cases hc : rest.get c <;> cases b <;>
        simp [evalQGates, cSdag, cSdagC, applyQGate, get_cons_succ, set_cons_zero,
          get_cons_zero, hc, Bits.flip] <;> omega
  · rfl

/-- On the `c = 1` sector `cSdag` is exactly multiplication by `-i` (up to the exact scale `2`
    compensated by the two extra Hadamards); on `c = 0` it is the identity. -/
theorem cSdagC_spec {m : Nat} (c : Fin m) (ψ : CState m) (b : Bits m) :
    ((cSdagC c ψ).re b = if b.get c then 2 * ψ.mulNegI.re b else 2 * ψ.re b) ∧
    ((cSdagC c ψ).im b = if b.get c then 2 * ψ.mulNegI.im b else 2 * ψ.im b) ∧
    (cSdagC c ψ).hadamards = ψ.hadamards + 2 := by
  refine ⟨?_, ?_, rfl⟩ <;> cases h : b.get c <;> simp [cSdagC, CState.mulNegI, h] <;> omega

theorem cSdag_hCount {m : Nat} (c : Fin m) : hCount (cSdag c) = 2 := rfl

/-! ### Norm / weight bridge -/

/-- Exact complex squared modulus `|x + iy|² = x² + y²`. -/
def cNormSq (x y : Int) : Nat := x.natAbs ^ 2 + y.natAbs ^ 2

/-- `‖Π_out ψ‖²_ℂ` (unnormalized; divide by `2^hadamards`). -/
def cAcceptWeight {m : Nat} (ψ : CState m) (out : Fin m) : Nat :=
  sumOver m (fun b => if b.get out then cNormSq (ψ.re b) (ψ.im b) else 0)

def cNormSqState {m : Nat} (ψ : CState m) : Nat :=
  sumOver m (fun b => cNormSq (ψ.re b) (ψ.im b))

/-- Tracing out `I`: `‖Π_b Φ(ψ)‖² = ‖Π_b x‖² + ‖Π_b y‖² = ‖Π_b ψ‖²_ℂ`. -/
theorem acceptWeight_encode {m : Nat} (ψ : CState m) (out : Fin m) :
    acceptWeight (encode ψ) out.succ = cAcceptWeight ψ out := by
  unfold acceptWeight cAcceptWeight
  simp only [sumOver, get_cons_succ, encode_amp_false, encode_amp_true]
  rw [← sumOver_add]
  apply sumOver_congr
  intro b
  cases b.get out <;> simp [cNormSq]

/-- The same split as real and imaginary parts. -/
theorem acceptWeight_encode_split {m : Nat} (ψ : CState m) (out : Fin m) :
    acceptWeight (encode ψ) out.succ =
      acceptWeight ⟨ψ.re, ψ.hadamards⟩ out + acceptWeight ⟨ψ.im, ψ.hadamards⟩ out := by
  unfold acceptWeight
  simp only [sumOver, get_cons_succ, encode_amp_false, encode_amp_true]

theorem stateNormSq_encode {m : Nat} (ψ : CState m) :
    stateNormSq (encode ψ) = cNormSqState ψ := by
  unfold stateNormSq cNormSqState
  simp only [sumOver, encode_amp_false, encode_amp_true]
  rw [← sumOver_add]
  rfl

/-- `hadamards` bookkeeping of `evalC`. -/
theorem evalC_hadamards {m : Nat} (gs : List (QGate m)) :
    ∀ (ψ : CState m), (evalC gs ψ).hadamards = ψ.hadamards + hCount gs := by
  induction gs with
  | nil => intro ψ; rfl
  | cons g gs ih =>
    intro ψ
    simp only [evalC, List.foldl_cons] at ih ⊢
    rw [ih]
    cases g <;> simp [applyC, applyQGate, hCount] <;> omega

/-- Acceptance criterion of `PvsBQP.lean` on an encoded state, read off in complex terms:
    `accepts (Φ ψ) out.succ ↔ 3·‖Π_out ψ‖²_ℂ ≥ 2·2^h`. -/
theorem accepts_encode_iff {m : Nat} (ψ : CState m) (out : Fin m) :
    accepts (encode ψ) out.succ ↔ 3 * cAcceptWeight ψ out ≥ 2 * 2 ^ ψ.hadamards := by
  unfold accepts
  rw [acceptWeight_encode]
  rfl

end RealEnc
end PvsBQP
