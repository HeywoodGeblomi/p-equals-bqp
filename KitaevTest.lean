import RealEncoding
import ShorAnalytic

/-!
# Stage 3, piece 3: Hadamard tests (cos-test and sin-test) for an abstract controlled-`U`

Register layout.  A complex state on `m + 1` wires (`CState (m+1)`, see `RealEncoding`) whose
head wire (index `0`) is the test's control `c` and whose remaining `m` wires are the data
register.  In the encoded real register `Φ` adds the global imaginary wire `I` in front, so the
control is wire `1` and the data register is wires `2..m+1`.

`U` is ABSTRACT: a map `πinv : Bits m → Bits m` (the inverse permutation, `(U f)(x) = f(πinv x)`)
together with ANY gate list `gs` that implements controlled-`U` exactly
(`ImplementsCtrl gs πinv`).  Stage 4 must supply `gs` for `U_a^{2^j}` (modular
exponentiation); nothing here depends on it.

PROVED (exact, integer amplitudes, standard axioms only):

* `cosTest_eval` — `[H c] ++ gs ++ [H c]` maps `|0⟩_c ⊗ f` to
  `|0⟩_c ⊗ (f + Uf) + |1⟩_c ⊗ (f - Uf)` at `+2` Hadamards.
* `sinTest_eval` — on the encoded register, `[H c] ++ cS† c I ++ gs ++ [H c]` maps
  `Φ(|0⟩_c ⊗ f)` to `Φ(|0⟩_c ⊗ 2(f - i Uf) + |1⟩_c ⊗ 2(f + i Uf))` at `+4` Hadamards.
* `cosTest_weight_one` / `sinTest_weight_one` — the exact integer acceptance weight of
  outcome `c = 1` (through the norm bridge `acceptWeight_encode`): `Σ_x |f x - (Uf) x|²`,
  resp. `Σ_x |2 f x - 2(-i)(Uf) x|² = 4‖f - (-i)Uf‖²`.
* `cosTest_total` — normalisation: weight(`c=0`) + weight(`c=1`) = `4‖f‖²`
  (uses that an exact controlled-permutation circuit is norm preserving).

Hence `Pr[c = 1] = ‖f - Uf‖² / (4‖f‖²) = (1 - Re⟨f, Uf⟩/‖f‖²)/2` for the cos-test, which for an
eigenvector `Uψ_s = ω_r^s ψ_s` is `(1 - cos(2π s/r))/2`.

OPEN (stated below as `Prop`s, NOT assumed anywhere):

* `KitaevCompositionOpen` — composing `2LS` such tests on fresh control wires `c_{j,k}` over
  one shared data register: by deferred measurement (`acceptWeight_eval_eq_sumBranches`) the
  weight of a joint control outcome equals the squared norm of the data state obtained by
  applying the per-test branch maps `testStep` in sequence.  Left open: the wire/index plumbing
  for an arbitrary number of fresh controls (each test lives on a different subregister
  of one big `Bits`), not any mathematical difficulty.
* `KitaevJointLawOpen` — the Fourier step: for `U` of order `r` on the orbit of `x₁`, that
  squared norm equals `(1/r)·Σ_{s<r} Π_i Bern_i(o_i)` with `Bern` parameters
  `(1 ± cos(2π 2^j s/r))/2`, `(1 ± sin(2π 2^j s/r))/2`.  Left open: needs the eigenvector
  decomposition of `|x₁⟩` over `Cx F` (orthogonality is proved in `ShorAnalytic`, but the
  linear algebra over the orbit is not; the real field itself is now available as `CReal`,
  `trig_model_exists` being proved in `CReal.lean`).
-/

namespace PvsBQP
namespace Kitaev

open RealEnc

/-! ### Basic `CState` plumbing -/

theorem CState.ext' {m : Nat} {ψ φ : CState m} (h1 : ∀ b, ψ.re b = φ.re b)
    (h2 : ∀ b, ψ.im b = φ.im b) (h3 : ψ.hadamards = φ.hadamards) : ψ = φ := by
  cases ψ; cases φ
  simp only at h1 h2 h3
  have e1 := funext h1
  have e2 := funext h2
  subst e1 e2 h3
  rfl

theorem evalC_append {m : Nat} (gs hs : List (QGate m)) (ψ : CState m) :
    evalC (gs ++ hs) ψ = evalC hs (evalC gs ψ) := by
  simp [evalC, List.foldl_append]

theorem evalQGates_append {m : Nat} (gs hs : List (QGate m)) (s : QState m) :
    evalQGates (gs ++ hs) s = evalQGates hs (evalQGates gs s) := by
  simp [evalQGates, List.foldl_append]

theorem hCount_map_lift {m : Nat} (gs : List (QGate m)) : hCount (gs.map liftGate) = hCount gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [hCount, liftGate, ih]

/-- Build a control-plus-data state from its two control branches. -/
def ctrlState {m : Nat} (f0 f1 : CState m) (h : Nat) : CState (m + 1) where
  re := fun bs => match bs with
    | .cons false x => f0.re x
    | .cons true x => f1.re x
  im := fun bs => match bs with
    | .cons false x => f0.im x
    | .cons true x => f1.im x
  hadamards := h

/-- The zero data state. -/
def zeroC {m : Nat} : CState m := ⟨fun _ => 0, fun _ => 0, 0⟩

/-- `U f` for the abstract permutation (`(Uf)(x) = f(πinv x)`). -/
def applyU {m : Nat} (πinv : Bits m → Bits m) (f : CState m) : CState m :=
  ⟨fun x => f.re (πinv x), fun x => f.im (πinv x), f.hadamards⟩

def addC {m : Nat} (f g : CState m) : CState m :=
  ⟨fun x => f.re x + g.re x, fun x => f.im x + g.im x, f.hadamards⟩

def subC {m : Nat} (f g : CState m) : CState m :=
  ⟨fun x => f.re x - g.re x, fun x => f.im x - g.im x, f.hadamards⟩

def smul2 {m : Nat} (f : CState m) : CState m :=
  ⟨fun x => 2 * f.re x, fun x => 2 * f.im x, f.hadamards⟩

/-- Controlled-`U` on a control-plus-data state (control = head wire). -/
def ctrlPerm {m : Nat} (πinv : Bits m → Bits m) (ψ : CState (m + 1)) : CState (m + 1) where
  re := fun bs => match bs with
    | .cons false x => ψ.re (.cons false x)
    | .cons true x => ψ.re (.cons true (πinv x))
  im := fun bs => match bs with
    | .cons false x => ψ.im (.cons false x)
    | .cons true x => ψ.im (.cons true (πinv x))
  hadamards := ψ.hadamards

/-- `gs` is an exact circuit for controlled-`U` (control = head wire). -/
def ImplementsCtrl {m : Nat} (gs : List (QGate (m + 1))) (πinv : Bits m → Bits m) : Prop :=
  ∀ ψ : CState (m + 1), evalC gs ψ = ctrlPerm πinv ψ

/-- Hadamard on the control wire. -/
def hC (m : Nat) : QGate (m + 1) := .h 0

theorem applyC_hC {m : Nat} (ψ : CState (m + 1)) :
    applyC (hC m) ψ =
      ⟨fun bs => match bs with
        | .cons false x => ψ.re (.cons false x) + ψ.re (.cons true x)
        | .cons true x => ψ.re (.cons false x) - ψ.re (.cons true x),
       fun bs => match bs with
        | .cons false x => ψ.im (.cons false x) + ψ.im (.cons true x)
        | .cons true x => ψ.im (.cons false x) - ψ.im (.cons true x),
       ψ.hadamards + 1⟩ := by
  apply CState.ext'
  · intro bs; cases bs with | cons b x => cases b <;> rfl
  · intro bs; cases bs with | cons b x => cases b <;> rfl
  · rfl

/-! ### The cos-test -/

/-- `[H c] ++ gs ++ [H c]`. -/
def cosTest {m : Nat} (gs : List (QGate (m + 1))) : List (QGate (m + 1)) :=
  [hC m] ++ gs ++ [hC m]

theorem cosTest_eval {m : Nat} {gs : List (QGate (m + 1))} {πinv : Bits m → Bits m}
    (hU : ImplementsCtrl gs πinv) (f : CState m) :
    evalC (cosTest gs) (ctrlState f zeroC f.hadamards) =
      ctrlState (addC f (applyU πinv f)) (subC f (applyU πinv f)) (f.hadamards + 2) := by
  simp only [cosTest, evalC_append]
  have e1 : evalC [hC m] (ctrlState f zeroC f.hadamards) = applyC (hC m) (ctrlState f zeroC f.hadamards) := rfl
  rw [e1, hU]
  show applyC (hC m) _ = _
  rw [applyC_hC, applyC_hC]
  apply CState.ext'
  · intro bs; cases bs with
    | cons b x => cases b <;> simp [ctrlPerm, ctrlState, zeroC, addC, subC, applyU]
  · intro bs; cases bs with
    | cons b x => cases b <;> simp [ctrlPerm, ctrlState, zeroC, addC, subC, applyU]
  · rfl

/-! ### The sin-test (on the encoded register) -/

/-- `-i · g`. -/
def mulNegIC {m : Nat} (g : CState m) : CState m := g.mulNegI

/-- `[H c] ++ cS†(c, I) ++ gs ++ [H c]`, on the encoded register. -/
def sinTest {m : Nat} (gs : List (QGate (m + 1))) : List (QGate (m + 2)) :=
  [liftGate (hC m)] ++ cSdag (0 : Fin (m + 1)) ++ gs.map liftGate ++ [liftGate (hC m)]

theorem cSdagC_ctrl {m : Nat} (f0 f1 : CState m) (h : Nat) :
    cSdagC (0 : Fin (m + 1)) (ctrlState f0 f1 h) =
      ctrlState (smul2 f0) (smul2 (mulNegIC f1)) (h + 2) := by
  apply CState.ext'
  · intro bs; cases bs with
    | cons b x => cases b <;> simp [cSdagC, ctrlState, smul2, mulNegIC, CState.mulNegI, get_cons_zero] <;> omega
  · intro bs; cases bs with
    | cons b x => cases b <;> simp [cSdagC, ctrlState, smul2, mulNegIC, CState.mulNegI, get_cons_zero] <;> omega
  · rfl

theorem sinTest_eval {m : Nat} {gs : List (QGate (m + 1))} {πinv : Bits m → Bits m}
    (hU : ImplementsCtrl gs πinv) (f : CState m) :
    evalQGates (sinTest gs) (encode (ctrlState f zeroC f.hadamards)) =
      encode (ctrlState (addC (smul2 f) (smul2 (mulNegIC (applyU πinv f))))
        (subC (smul2 f) (smul2 (mulNegIC (applyU πinv f)))) (f.hadamards + 4)) := by
  simp only [sinTest, evalQGates_append]
  have e1 : evalQGates [liftGate (hC m)] (encode (ctrlState f zeroC f.hadamards)) =
      encode (applyC (hC m) (ctrlState f zeroC f.hadamards)) := by
    simp only [evalQGates, List.foldl_cons, List.foldl_nil]; exact applyQGate_lift _ _
  rw [e1, eval_cSdag, evalQGates_lift, hU]
  have e2 : ∀ ψ : CState (m + 1), evalQGates [liftGate (hC m)] (encode ψ) =
      encode (applyC (hC m) ψ) := fun ψ => by
    simp only [evalQGates, List.foldl_cons, List.foldl_nil]; exact applyQGate_lift _ _
  rw [e2]
  congr 1
  rw [applyC_hC]
  have hmid : cSdagC (0 : Fin (m + 1)) (applyC (hC m) (ctrlState f zeroC f.hadamards)) =
      ctrlState (smul2 f) (smul2 (mulNegIC f)) (f.hadamards + 3) := by
    rw [applyC_hC]
    have : (⟨fun bs => match bs with
        | .cons false x => (ctrlState f zeroC f.hadamards).re (.cons false x) +
            (ctrlState f zeroC f.hadamards).re (.cons true x)
        | .cons true x => (ctrlState f zeroC f.hadamards).re (.cons false x) -
            (ctrlState f zeroC f.hadamards).re (.cons true x),
       fun bs => match bs with
        | .cons false x => (ctrlState f zeroC f.hadamards).im (.cons false x) +
            (ctrlState f zeroC f.hadamards).im (.cons true x)
        | .cons true x => (ctrlState f zeroC f.hadamards).im (.cons false x) -
            (ctrlState f zeroC f.hadamards).im (.cons true x),
       (ctrlState f zeroC f.hadamards).hadamards + 1⟩ : CState (m + 1)) =
        ctrlState f f (f.hadamards + 1) := by
      apply CState.ext'
      · intro bs; cases bs with
        | cons b x => cases b <;> simp [ctrlState, zeroC]
      · intro bs; cases bs with
        | cons b x => cases b <;> simp [ctrlState, zeroC]
      · rfl
    rw [this, cSdagC_ctrl]
  rw [hmid]
  apply CState.ext'
  · intro bs; cases bs with
    | cons b x =>
      cases b <;> simp [ctrlPerm, ctrlState, addC, subC, smul2, mulNegIC, CState.mulNegI,
        applyU] <;> omega
  · intro bs; cases bs with
    | cons b x =>
      cases b <;> simp [ctrlPerm, ctrlState, addC, subC, smul2, mulNegIC, CState.mulNegI,
        applyU] <;> omega
  · rfl

/-! ### Outcome weights -/

/-- Exact weight of outcome `c = 1` of a control-plus-data state. -/
theorem cAcceptWeight_ctrl_one {m : Nat} (f0 f1 : CState m) (h : Nat) :
    cAcceptWeight (ctrlState f0 f1 h) 0 = cNormSqState f1 := by
  unfold cAcceptWeight cNormSqState
  simp only [sumOver]
  have h0 : sumOver m (fun b => if (Bits.cons false b).get 0 then
      cNormSq ((ctrlState f0 f1 h).re (.cons false b)) ((ctrlState f0 f1 h).im (.cons false b))
      else 0) = 0 := by
    show sumOver m (fun _ => 0) = 0
    exact sumOver_zero
  rw [h0, Nat.zero_add]
  rfl

theorem cNormSqState_ctrl {m : Nat} (f0 f1 : CState m) (h : Nat) :
    cNormSqState (ctrlState f0 f1 h) = cNormSqState f0 + cNormSqState f1 := by
  unfold cNormSqState; simp only [sumOver]; rfl

/-- Cos-test, outcome `c = 1`: the integer acceptance weight on the encoded register is
    `Σ_x |f x - (Uf) x|²` (divide by `2^(h+2)` for the probability). -/
theorem cosTest_weight_one {m : Nat} {gs : List (QGate (m + 1))} {πinv : Bits m → Bits m}
    (hU : ImplementsCtrl gs πinv) (f : CState m) :
    acceptWeight (encode (evalC (cosTest gs) (ctrlState f zeroC f.hadamards))) (0 : Fin (m + 1)).succ =
      cNormSqState (subC f (applyU πinv f)) := by
  rw [acceptWeight_encode, cosTest_eval hU, cAcceptWeight_ctrl_one]

/-- Sin-test, outcome `c = 1`: weight `Σ_x |2 f x - 2 (-i)(Uf) x|²`, i.e. `4‖f - (-i)Uf‖²`. -/
theorem sinTest_weight_one {m : Nat} {gs : List (QGate (m + 1))} {πinv : Bits m → Bits m}
    (hU : ImplementsCtrl gs πinv) (f : CState m) :
    acceptWeight (evalQGates (sinTest gs) (encode (ctrlState f zeroC f.hadamards)))
        (0 : Fin (m + 1)).succ =
      cNormSqState (subC (smul2 f) (smul2 (mulNegIC (applyU πinv f)))) := by
  rw [sinTest_eval hU, acceptWeight_encode, cAcceptWeight_ctrl_one]

/-! ### Normalisation (unitarity of the abstract controlled-`U`) -/

theorem evalC_norm_lift {m : Nat} (gs : List (QGate m)) (ψ : CState m) :
    cNormSqState (evalC gs ψ) = 2 ^ hCount gs * cNormSqState ψ := by
  rw [← stateNormSq_encode, ← stateNormSq_encode, ← evalQGates_lift,
    evalQGates_stateNormSq, hCount_map_lift]

/-- An exact controlled-permutation circuit is Hadamard-free in effect and norm preserving, so
    `‖Uf‖ = ‖f‖`. -/
theorem applyU_norm {m : Nat} {gs : List (QGate (m + 1))} {πinv : Bits m → Bits m}
    (hU : ImplementsCtrl gs πinv) (f : CState m) :
    cNormSqState (applyU πinv f) = cNormSqState f := by
  have h := evalC_norm_lift gs (ctrlState zeroC f 0)
  have hh := evalC_hadamards gs (ctrlState zeroC f 0)
  rw [hU] at h hh
  have h0 : hCount gs = 0 := by
    have : (ctrlPerm πinv (ctrlState zeroC f 0)).hadamards = 0 := rfl
    omega
  rw [h0, Nat.pow_zero, Nat.one_mul] at h
  have e : ctrlPerm πinv (ctrlState zeroC f 0) = ctrlState zeroC (applyU πinv f) 0 := by
    apply CState.ext'
    · intro bs; cases bs with | cons b x => cases b <;> rfl
    · intro bs; cases bs with | cons b x => cases b <;> rfl
    · rfl
  rw [e, cNormSqState_ctrl, cNormSqState_ctrl] at h
  have hz : cNormSqState (zeroC : CState m) = 0 := by
    unfold cNormSqState; exact sumOver_zero
  omega

theorem cNormSq_parallelogram (a b c d : Int) :
    cNormSq (a + b) (c + d) + cNormSq (a - b) (c - d) = 2 * cNormSq a c + 2 * cNormSq b d := by
  unfold cNormSq
  have h1 := parallelogram_natAbs a b
  have h2 := parallelogram_natAbs c d
  omega

/-- Cos-test normalisation: weight(`c=0`) + weight(`c=1`) `= 4 ‖f‖²`, matching
    `2^(h+2) · (‖f‖²/2^h)`. -/
theorem cosTest_total {m : Nat} {gs : List (QGate (m + 1))} {πinv : Bits m → Bits m}
    (hU : ImplementsCtrl gs πinv) (f : CState m) :
    cNormSqState (addC f (applyU πinv f)) + cNormSqState (subC f (applyU πinv f)) =
      4 * cNormSqState f := by
  have hn := applyU_norm hU f
  unfold cNormSqState at hn ⊢
  rw [← sumOver_add]
  have : (fun b => cNormSq ((addC f (applyU πinv f)).re b) ((addC f (applyU πinv f)).im b) +
      cNormSq ((subC f (applyU πinv f)).re b) ((subC f (applyU πinv f)).im b)) =
      (fun b => 2 * cNormSq (f.re b) (f.im b) +
        2 * cNormSq ((applyU πinv f).re b) ((applyU πinv f).im b)) := by
    funext b
    exact cNormSq_parallelogram _ _ _ _
  rw [this, sumOver_add, sumOver_mul_left, sumOver_mul_left, hn]
  omega

/-! ### Branch semantics of a sequence of tests, and the OPEN joint-law statements -/

/-- `U^k f` (`k`-fold application of the abstract permutation). -/
def applyUPow {m : Nat} (πinv : Bits m → Bits m) : Nat → CState m → CState m
  | 0, f => f
  | k + 1, f => applyU πinv (applyUPow πinv k f)

/-- Unnormalised post-measurement data state after one test with control outcome `o`:
    cos-test `f ± U^k f` (`+2` Hadamards), sin-test `2f ± 2(-i)U^k f` (`+4` Hadamards),
    `+` for outcome `0`, `-` for outcome `1`;
    this is exactly the branch computed by `cosTest_eval` / `sinTest_eval`. -/
def testStep {m : Nat} (πinv : Bits m → Bits m) (k : Nat) (isSin o : Bool) (f : CState m) :
    CState m :=
  let g := applyUPow πinv k f
  match isSin, o with
  | false, false => { addC f g with hadamards := f.hadamards + 2 }
  | false, true => { subC f g with hadamards := f.hadamards + 2 }
  | true, false => { addC (smul2 f) (smul2 (mulNegIC g)) with hadamards := f.hadamards + 4 }
  | true, true => { subC (smul2 f) (smul2 (mulNegIC g)) with hadamards := f.hadamards + 4 }

/-- Branch state after a whole list of tests `(k_i, isSin_i)` with outcomes `o_i`. -/
def branchState {m : Nat} (πinv : Bits m → Bits m) :
    List (Nat × Bool) → List Bool → CState m → CState m
  | (k, isSin) :: ts, o :: os, f => branchState πinv ts os (testStep πinv k isSin o f)
  | _, _, f => f

/-- The Kitaev test schedule: for `j < L`, `S` cos-tests then `S` sin-tests with `k = 2^j`. -/
def kitaevSchedule (L S : Nat) : List (Nat × Bool) :=
  (List.range L).flatMap fun j =>
    (List.replicate S (2 ^ j, false)) ++ (List.replicate S (2 ^ j, true))

/-- OPEN (`kitaev_composition`), a SPECIFICATION for a circuit builder still to be written: a circuit running the schedule on fresh control wires (one per
    test) over one shared data register, with the controlled-`U^k` circuits supplied by `gsOf`,
    has, for each joint control outcome, acceptance-branch weight equal to
    `cNormSqState (branchState ...)`.  Stated abstractly over the circuit builder `build`
    (which Stage 4 / a later stage must define): the Prop says the builder is correct. -/
def KitaevCompositionOpen {m : Nat} (πinv : Bits m → Bits m)
    (ts : List (Nat × Bool)) (M : Nat) (build : List (QGate M))
    (inputOf : CState m → QState M) (branchWeight : List Bool → QState M → Nat) : Prop :=
  ∀ (os : List Bool), os.length = ts.length → ∀ f : CState m,
    branchWeight os (evalQGates build (inputOf f)) = cNormSqState (branchState πinv ts os f)

section JointLaw
open Lean.Grind Analytic
attribute [local instance] Semiring.natCast Ring.intCast

/-- Product of Bernoulli likelihoods for eigenphase `s/r`: cos-test with outcome `o` has
    `Pr[o] = (1 + (-1)^o cos(2π k s/r))/2`, sin-test `(1 + (-1)^o sin(2π k s/r))/2`
    (outcome `o = 1` ↔ the `f - U^k f` branch for the cos-test, sign conventions as in
    `testStep`). -/
def bernProd {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
    [OrderedRing F] (T : TrigModel F) (r s : Nat) : List (Nat × Bool) → List Bool → F
  | (k, isSin) :: ts, o :: os =>
    let θ : Rat := ((k * s : Nat) : Rat) / (r : Rat)
    let v : F := if isSin then T.sinT θ else T.cosT θ
    let p : F := if o then (1 - v) / 2 else (1 + v) / 2
    p * bernProd T r s ts os
  | _, _ => 1

/-- OPEN (`kitaev_joint_law`): for `U` of order `r` on the orbit of `x₁`, starting from the
    basis state `|x₁⟩` (complex encoding, `hadamards = 0`), the normalised branch weight of
    every outcome string is the uniform mixture over `s < r` of independent Bernoulli draws.
    (Sign conventions for the sin-tests follow `testStep`.) -/
def KitaevJointLawOpen (F : Type) [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F] : Prop :=
  ∀ (T : TrigModel F) (m : Nat) (πinv : Bits m → Bits m) (x₁ : Bits m) (r : Nat),
    (∀ x y, πinv x = πinv y → x = y) → 0 < r →
    (∀ k, 0 < k → k < r → (Nat.repeat πinv k x₁) ≠ x₁) → Nat.repeat πinv r x₁ = x₁ →
    ∀ (ts : List (Nat × Bool)) (os : List Bool), os.length = ts.length →
      let f := CState.basis x₁
      let b := branchState πinv ts os f
      (cNormSqState b : F) / ((2 ^ b.hadamards : Nat) : F) =
        (1 / (r : F)) * ((List.range r).map fun s => bernProd T r s ts os).foldl (· + ·) 0

end JointLaw

end Kitaev
end PvsBQP
