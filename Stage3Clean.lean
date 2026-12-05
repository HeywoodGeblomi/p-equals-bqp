import Stage4Interface

/-!
# Stage 3 restated against an orbit-restricted, clean-ancilla controlled-`U` interface

Fixes the vacuity flaw recorded in `Stage4Interface.lean`: the old hypothesis
`∀ j, ImplementsCtrl (ctrlU a j) (mulInvPerm N a j w)` asks for an exact controlled permutation
of ALL `2^(w+1)` basis states, which `X`/`CNOT`/`Toffoli` cannot give when that permutation is
odd (e.g. `N = 21`, `a = 11`).  Kitaev's algorithm only ever feeds the circuits states supported
on the orbit of `|1⟩`, so the spec is weakened to exactly that.

PROVED (no `sorry`, no new axiom; every theorem `⊆ {propext, Classical.choice, Quot.sound}`):

* Part A — `ImplementsCtrlOn gs πinv Off` (controlled-`U` correct on states vanishing on
  `Off`); `cosTest_eval_on`, `sinTest_eval_on`, `testGates_eval_on`, `buildK_amp_on`,
  `kitaev_composition_on`: the per-test composition only needs each test circuit to agree with
  `πinv^k` on the ORBIT of `x₁` (`OffOrb`); the orbit-support invariant is threaded through the
  branches with `onOrbit_testStep`.
* Part B — `kitaev_single_run_on`, `kitaev_single_run_56_on`.
* Part C — `implementsCtrlOn_of_forward`: an `H`-free circuit whose FORWARD bit action is right
  on the supported inputs implements controlled-`U` there (no condition elsewhere, so ANY global
  parity).  Part C2 — `CleanCtrlSpec πinv x₁ r K gs` (orbit-indexed clean spec:
  `p_i ↦ p_i` under control 0, `p_{i+K} ↦ p_i` under control 1) and
  `implementsCtrlOn_of_clean`.
* Part D — `padMap` (act on the data, leave `k` leading ancillas alone), `ModMulCleanSpec N a w k
  j gs` (on `|c, 0^k, a^i mod N⟩`, `i < ord a N`: control 0 identity, control 1
  `↦ |1, 0^k, a^(i+2^j) mod N⟩`; ancillas start and end `0`; nothing required elsewhere),
  `modMul_to_clean`, and **`stage3_single_run_clean`** (same conclusion as
  `stage3_single_run`, input `|0^k, 1⟩`).
* Part E — `law_mass_on`, `runLawClean`, **`stage3_amplified_clean`** (same conclusion as
  `stage3_amplified`).

Non-vacuity: `Stage3CleanWitness.lean` gives explicit circuits meeting `ModMulCleanSpec 21 11 5 6
j` for every `j` and instantiates `stage3_amplified_clean` unconditionally at `N = 21`.

NOT done here: polynomial-size modular multipliers for general `N` (`ModMulCircuitOpen`), the
uniform family, packing of runs, the end-to-end factoring theorem.  Nothing here proves `P = BQP`.
-/

namespace PvsBQP
namespace Stage4

open RealEnc Kitaev Lean.Grind Analytic

/-! ### Part A: controlled-`U` specified only on a support set -/

/-- `ψ` (control wire + data) vanishes on every data value in `Off`. -/
def SuppOff {m : Nat} (Off : Bits m → Prop) (ψ : CState (m + 1)) : Prop :=
  ∀ b x, Off x → ψ.re (.cons b x) = 0 ∧ ψ.im (.cons b x) = 0

/-- `gs` implements controlled-`U` (`U f = f ∘ πinv`) on every state whose data support avoids
    `Off`.  Nothing is required of `gs` on other states. -/
def ImplementsCtrlOn {m : Nat} (gs : List (QGate (m + 1))) (πinv : Bits m → Bits m)
    (Off : Bits m → Prop) : Prop :=
  ∀ ψ : CState (m + 1), SuppOff Off ψ → evalC gs ψ = ctrlPerm πinv ψ

theorem implementsCtrlOn_of_global {m : Nat} {gs : List (QGate (m + 1))} {πinv : Bits m → Bits m}
    (Off : Bits m → Prop) (h : ImplementsCtrl gs πinv) : ImplementsCtrlOn gs πinv Off :=
  fun ψ _ => h ψ

/-- Data values off the `πinv`-orbit `{orb πinv x₁ j : j < r}`. -/
def OffOrb {m : Nat} (πinv : Bits m → Bits m) (x₁ : Bits m) (r : Nat) (x : Bits m) : Prop :=
  ∀ j, j < r → x ≠ orb πinv x₁ j

theorem cosTest_eval_on {m : Nat} {gs : List (QGate (m + 1))} {πinv : Bits m → Bits m}
    {Off : Bits m → Prop} (hU : ImplementsCtrlOn gs πinv Off) (f : CState m)
    (hf : ∀ x, Off x → f.re x = 0 ∧ f.im x = 0) :
    evalC (cosTest gs) (ctrlState f zeroC f.hadamards) =
      ctrlState (addC f (applyU πinv f)) (subC f (applyU πinv f)) (f.hadamards + 2) := by
  simp only [cosTest, evalC_append]
  have e1 : evalC [hC m] (ctrlState f zeroC f.hadamards) =
      applyC (hC m) (ctrlState f zeroC f.hadamards) := rfl
  have hs : SuppOff Off (applyC (hC m) (ctrlState f zeroC f.hadamards)) := by
    intro b x hx
    obtain ⟨h1, h2⟩ := hf x hx
    rw [applyC_hC]
    cases b <;> simp [ctrlState, zeroC, h1, h2]
  rw [e1, hU _ hs]
  show applyC (hC m) _ = _
  rw [applyC_hC, applyC_hC]
  apply CState.ext'
  · intro bs; cases bs with
    | cons b x => cases b <;> simp [ctrlPerm, ctrlState, zeroC, addC, subC, applyU]
  · intro bs; cases bs with
    | cons b x => cases b <;> simp [ctrlPerm, ctrlState, zeroC, addC, subC, applyU]
  · rfl

theorem sinTest_eval_on {m : Nat} {gs : List (QGate (m + 1))} {πinv : Bits m → Bits m}
    {Off : Bits m → Prop} (hU : ImplementsCtrlOn gs πinv Off) (f : CState m)
    (hf : ∀ x, Off x → f.re x = 0 ∧ f.im x = 0) :
    evalQGates (sinTest gs) (encode (ctrlState f zeroC f.hadamards)) =
      encode (ctrlState (addC (smul2 f) (smul2 (mulNegIC (applyU πinv f))))
        (subC (smul2 f) (smul2 (mulNegIC (applyU πinv f)))) (f.hadamards + 4)) := by
  simp only [sinTest, evalQGates_append]
  have e1 : evalQGates [liftGate (hC m)] (encode (ctrlState f zeroC f.hadamards)) =
      encode (applyC (hC m) (ctrlState f zeroC f.hadamards)) := by
    simp only [evalQGates, List.foldl_cons, List.foldl_nil]; exact applyQGate_lift _ _
  have hmid : cSdagC (0 : Fin (m + 1)) (applyC (hC m) (ctrlState f zeroC f.hadamards)) =
      ctrlState (smul2 f) (smul2 (mulNegIC f)) (f.hadamards + 3) := by
    have : applyC (hC m) (ctrlState f zeroC f.hadamards) = ctrlState f f (f.hadamards + 1) := by
      rw [applyC_hC]
      apply CState.ext'
      · intro bs; cases bs with
        | cons b x => cases b <;> simp [ctrlState, zeroC]
      · intro bs; cases bs with
        | cons b x => cases b <;> simp [ctrlState, zeroC]
      · rfl
    rw [this, cSdagC_ctrl]
  have hs : SuppOff Off (ctrlState (smul2 f) (smul2 (mulNegIC f)) (f.hadamards + 3)) := by
    intro b x hx
    obtain ⟨h1, h2⟩ := hf x hx
    cases b <;> simp [ctrlState, smul2, mulNegIC, CState.mulNegI, h1, h2]
  rw [e1, eval_cSdag, evalQGates_lift, hmid, hU _ hs]
  have e2 : ∀ ψ : CState (m + 1), evalQGates [liftGate (hC m)] (encode ψ) =
      encode (applyC (hC m) ψ) := fun ψ => by
    simp only [evalQGates, List.foldl_cons, List.foldl_nil]; exact applyQGate_lift _ _
  rw [e2]
  congr 1
  rw [applyC_hC]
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

theorem testGates_eval_on {m : Nat} {gsOf : Nat → List (QGate (m + 1))} {πinv : Bits m → Bits m}
    {Off : Bits m → Prop} (t : Nat × Bool) (hU : ImplementsCtrlOn (gsOf t.1) (powInv πinv t.1) Off)
    (f : CState m) (hf : ∀ x, Off x → f.re x = 0 ∧ f.im x = 0) :
    evalQGates (testGates gsOf t) (encode (ctrlState f zeroC f.hadamards)) =
      encode (ctrlState (testStep πinv t.1 t.2 false f) (testStep πinv t.1 t.2 true f)
        (testStep πinv t.1 t.2 false f).hadamards) := by
  obtain ⟨k, isSin⟩ := t
  cases isSin with
  | false =>
    simp only [testGates, Bool.false_eq_true, ↓reduceIte]
    rw [evalQGates_lift, cosTest_eval_on hU f hf]
    congr 1
    apply CState.ext'
    · intro bs; cases bs with
      | cons b x => cases b <;> simp [ctrlState, testStep, applyUPow_eq]
    · intro bs; cases bs with
      | cons b x => cases b <;> simp [ctrlState, testStep, applyUPow_eq]
    · rfl
  | true =>
    simp only [testGates, ↓reduceIte]
    rw [sinTest_eval_on hU f hf]
    congr 1
    apply CState.ext'
    · intro bs; cases bs with
      | cons b x => cases b <;> simp [ctrlState, testStep, applyUPow_eq]
    · intro bs; cases bs with
      | cons b x => cases b <;> simp [ctrlState, testStep, applyUPow_eq]
    · rfl

/-- `buildK_amp` with per-test circuits that are only correct on the `πinv`-orbit of `x₁`
    (`ImplementsCtrlOn … (OffOrb πinv x₁ r)`), for an input supported on that orbit.  The
    invariant "every branch state is supported on the orbit" is threaded with
    `onOrbit_testStep`. -/
theorem buildK_amp_on {m : Nat} (gsOf : Nat → List (QGate (m + 1))) (πinv : Bits m → Bits m)
    (x₁ : Bits m) {r : Nat} (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r)
    (hper : Nat.repeat πinv r x₁ = x₁) :
    ∀ (ts : List (Nat × Bool)),
    (∀ p ∈ ts, ImplementsCtrlOn (gsOf p.1) (powInv πinv p.1) (OffOrb πinv x₁ r)) →
    ∀ (os : List Bool), os.length = ts.length → ∀ (f : CState m), OnOrbit πinv x₁ r f →
      (∀ x, (evalQGates (buildK gsOf ts) (inputK ts.length f)).amp (withPrefix os ts.length x) =
        (encode (ctrlState (branchState πinv ts os f) zeroC
          (branchState πinv ts os f).hadamards)).amp x) ∧
      (evalQGates (buildK gsOf ts) (inputK ts.length f)).hadamards =
        (branchState πinv ts os f).hadamards
  | [], _, os, hl, f, _ => by
    have : os = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    exact ⟨fun x => rfl, rfl⟩
  | t :: ts, hU, os, hl, f, hf => by
    cases os with
    | nil => simp at hl
    | cons o os =>
      have hl' : os.length = ts.length := by simpa using hl
      have hUt := hU t (List.mem_cons_self ..)
      have hUs : ∀ p ∈ ts, ImplementsCtrlOn (gsOf p.1) (powInv πinv p.1) (OffOrb πinv x₁ r) :=
        fun p hp => hU p (List.mem_cons_of_mem _ hp)
      let g0 := testStep πinv t.1 t.2 false f
      let g1 := testStep πinv t.1 t.2 true f
      have hg0 : OnOrbit πinv x₁ r g0 := onOrbit_testStep πinv x₁ hinj hr0 hper t.1 t.2 false hf
      have hg1o : OnOrbit πinv x₁ r g1 := onOrbit_testStep πinv x₁ hinj hr0 hper t.1 t.2 true hf
      have hg1 : g1.hadamards = g0.hadamards := testStep_hadamards πinv t.1 t.2 true f
      have s1 : evalQGates ((testGates gsOf t).map (liftN (ts.length + 1)))
          (inputK (ts.length + 1) f) =
          padState (ts.length + 1) (encode (ctrlState g0 g1 g0.hadamards)) := by
        unfold inputK
        rw [evalQGates_liftN, testGates_eval_on t hUt f hf]
      have s2 := swap_eval g0 g1 g0.hadamards ts.length
      have E : evalQGates (buildK gsOf (t :: ts)) (inputK (t :: ts).length f) =
          encode (evalC (buildK gsOf ts)
            ⟨(padState ts.length (encode (ctrlState g0 zeroC g0.hadamards))).amp,
             (padState ts.length (encode (ctrlState g1 zeroC g0.hadamards))).amp,
             g0.hadamards⟩) := by
        show evalQGates ((testGates gsOf t).map (liftN (ts.length + 1)) ++ swapGates m ts.length ++
          (buildK gsOf ts).map liftGate) (inputK (ts.length + 1) f) = _
        rw [evalQGates_append, evalQGates_append, s1, s2, evalQGates_lift]
      obtain ⟨p1, p2⟩ := evalC_parts (buildK gsOf ts)
        ⟨(padState ts.length (encode (ctrlState g0 zeroC g0.hadamards))).amp,
         (padState ts.length (encode (ctrlState g1 zeroC g0.hadamards))).amp, g0.hadamards⟩
      simp only at p1 p2
      have q0 : (⟨(padState ts.length (encode (ctrlState g0 zeroC g0.hadamards))).amp,
          g0.hadamards⟩ : QState _) = inputK ts.length g0 := by
        unfold inputK
        exact QState.ext' (fun _ => rfl)
          (padState_hadamards (encode (ctrlState g0 zeroC g0.hadamards)) ts.length).symm
      have q1 : (⟨(padState ts.length (encode (ctrlState g1 zeroC g0.hadamards))).amp,
          g0.hadamards⟩ : QState _) = inputK ts.length g1 := by
        unfold inputK; rw [hg1]
        exact QState.ext' (fun _ => rfl)
          (padState_hadamards (encode (ctrlState g1 zeroC g0.hadamards)) ts.length).symm
      rw [q0] at p1
      rw [q1] at p2
      have ih0 := buildK_amp_on gsOf πinv x₁ hinj hr0 hper ts hUs os hl' g0 hg0
      have ih1 := buildK_amp_on gsOf πinv x₁ hinj hr0 hper ts hUs os hl' g1 hg1o
      have hb : branchState πinv (t :: ts) (o :: os) f =
          branchState πinv ts os (testStep πinv t.1 t.2 o f) := rfl
      rw [E, hb]
      cases o with
      | false =>
        refine ⟨fun x => ?_, ?_⟩
        · show (evalC (buildK gsOf ts) _).re (withPrefix os ts.length x) = _
          have := congrArg QState.amp p1; simp only at this
          rw [← this]; exact ih0.1 x
        · show (evalC (buildK gsOf ts) _).hadamards = _
          have := congrArg QState.hadamards p1; simp only at this
          rw [← this]; exact ih0.2
      | true =>
        refine ⟨fun x => ?_, ?_⟩
        · show (evalC (buildK gsOf ts) _).im (withPrefix os ts.length x) = _
          have := congrArg QState.amp p2; simp only at this
          rw [← this]; exact ih1.1 x
        · show (evalC (buildK gsOf ts) _).hadamards = _
          have := congrArg QState.hadamards p2; simp only at this
          rw [← this]; exact ih1.2

/-- Orbit-restricted Kitaev composition: on an orbit-supported input, the joint control
    outcome `os` has weight `‖branchState πinv ts os f‖²` (cf. `kitaev_composition`). -/
theorem kitaev_composition_on {m : Nat} (gsOf : Nat → List (QGate (m + 1)))
    (πinv : Bits m → Bits m) (x₁ : Bits m) {r : Nat} (hinj : ∀ x y, πinv x = πinv y → x = y)
    (hr0 : 0 < r) (hper : Nat.repeat πinv r x₁ = x₁) (ts : List (Nat × Bool))
    (hU : ∀ p ∈ ts, ImplementsCtrlOn (gsOf p.1) (powInv πinv p.1) (OffOrb πinv x₁ r))
    (os : List Bool) (hl : os.length = ts.length) (f : CState m) (hf : OnOrbit πinv x₁ r f) :
    branchWeightK ts.length os (evalQGates (buildK gsOf ts) (inputK ts.length f)) =
      cNormSqState (branchState πinv ts os f) ∧
    (evalQGates (buildK gsOf ts) (inputK ts.length f)).hadamards =
      (branchState πinv ts os f).hadamards := by
  have hb := buildK_amp_on gsOf πinv x₁ hinj hr0 hper ts hU os hl f hf
  refine ⟨?_, hb.2⟩
  unfold branchWeightK
  rw [← weight_encode_ctrl_zero (branchState πinv ts os f) (branchState πinv ts os f).hadamards]
  apply sumOver_congr
  intro x
  rw [hb.1 x]

/-! ### Part C: a classical (bit-level) sufficient condition for `ImplementsCtrlOn` -/

theorem forward_pullback {m : Nat} : ∀ (gs : List (QGate m)) (bs : Bits m),
    forward gs (pullback gs bs) = bs
  | [], _ => rfl
  | g :: gs, bs => by
    show forward gs (gbit g (gbit g (pullback gs bs))) = bs
    rw [gbit_invol, forward_pullback gs]

/-- **Orbit-restricted controlled-`U` from a classical bit statement (proved).**  An `H`-free
    `gs` implements controlled-`U` on states supported off `Off` as soon as its FORWARD bit
    action is right on the supported inputs only: control `0` fixed, `|1, πinv x⟩ ↦ |1, x⟩`;
    where the support (complement of `Off`) is closed under `πinv` in both directions.
    Nothing is required on unsupported inputs, so (unlike `implementsCtrl_of_forward`) the
    permutation `gs` realises globally can have ANY parity. -/
theorem implementsCtrlOn_of_forward {m : Nat} (gs : List (QGate (m + 1)))
    (πinv : Bits m → Bits m) (Off : Bits m → Prop) (hH : HFree gs)
    (h0 : ∀ x, ¬ Off x → forward gs (.cons false x) = .cons false x)
    (h1 : ∀ x, ¬ Off x → forward gs (.cons true (πinv x)) = .cons true x)
    (hback : ∀ x, Off x → Off (πinv x))
    (hsurj : ∀ y, ¬ Off y → ∃ x, ¬ Off x ∧ πinv x = y) : ImplementsCtrlOn gs πinv Off := by
  intro ψ hψ
  have p0 : ∀ x, ¬ Off x → pullback gs (.cons false x) = .cons false x := fun x hx => by
    conv => lhs; rw [← h0 x hx]
    exact pullback_forward gs _
  have p1 : ∀ x, ¬ Off x → pullback gs (.cons true x) = .cons true (πinv x) := fun x hx => by
    conv => lhs; rw [← h1 x hx]
    exact pullback_forward gs _
  have pz : ∀ b x, Off x → ψ.re (pullback gs (.cons b x)) = 0 ∧
      ψ.im (pullback gs (.cons b x)) = 0 := by
    intro b x hx
    generalize hz : pullback gs (.cons b x) = z
    cases z with
    | cons c y =>
      by_cases hy : Off y
      · exact hψ c y hy
      · exfalso
        have hf : forward gs (.cons c y) = .cons b x := by
          rw [← hz]; exact forward_pullback gs _
        cases c with
        | false =>
          rw [h0 y hy] at hf
          cases hf; exact hy hx
        | true =>
          obtain ⟨x', hx', e⟩ := hsurj y hy
          rw [← e, h1 x' hx'] at hf
          cases hf; exact hx' hx
  rw [evalC_perm gs hH]
  apply CState.ext'
  · intro bs; cases bs with
    | cons b x =>
      by_cases hx : Off x
      · rw [(pz b x hx).1]
        cases b
        · exact ((hψ false x hx).1).symm
        · exact ((hψ true (πinv x) (hback x hx)).1).symm
      · cases b
        · show ψ.re (pullback gs _) = ψ.re _; rw [p0 x hx]
        · show ψ.re (pullback gs _) = ψ.re _; rw [p1 x hx]
  · intro bs; cases bs with
    | cons b x =>
      by_cases hx : Off x
      · rw [(pz b x hx).2]
        cases b
        · exact ((hψ false x hx).2).symm
        · exact ((hψ true (πinv x) (hback x hx)).2).symm
      · cases b
        · show ψ.im (pullback gs _) = ψ.im _; rw [p0 x hx]
        · show ψ.im (pullback gs _) = ψ.im _; rw [p1 x hx]
  · rfl

/-! ### Part C2: the clean-ancilla spec, indexed along the orbit -/

theorem repeat_mul_period {m : Nat} (πinv : Bits m → Bits m) (x₁ : Bits m) {r : Nat}
    (hper : Nat.repeat πinv r x₁ = x₁) : ∀ q, Nat.repeat πinv (q * r) x₁ = x₁
  | 0 => by rw [Nat.zero_mul]; rfl
  | q + 1 => by
    rw [Nat.succ_mul, repeat_add πinv x₁ r (q * r), hper, repeat_mul_period πinv x₁ hper q]

theorem orb_add_mul {m : Nat} (πinv : Bits m → Bits m) (x₁ : Bits m) {r : Nat}
    (hper : Nat.repeat πinv r x₁ = x₁) (i q : Nat) : orb πinv x₁ (i + q * r) = orb πinv x₁ i := by
  unfold orb; rw [repeat_add πinv x₁ (q * r) i, repeat_mul_period πinv x₁ hper q]

theorem orb_mod {m : Nat} (πinv : Bits m → Bits m) (x₁ : Bits m) {r : Nat}
    (hper : Nat.repeat πinv r x₁ = x₁) (n : Nat) : orb πinv x₁ n = orb πinv x₁ (n % r) := by
  conv => lhs; rw [← Nat.mod_add_div n r, Nat.mul_comm]
  exact orb_add_mul πinv x₁ hper _ _

theorem orb_onOrbit {m : Nat} (πinv : Bits m → Bits m) (x₁ : Bits m) {r : Nat} (hr0 : 0 < r)
    (hper : Nat.repeat πinv r x₁ = x₁) (n : Nat) : ¬ OffOrb πinv x₁ r (orb πinv x₁ n) :=
  fun h => h (n % r) (Nat.mod_lt n hr0) (orb_mod πinv x₁ hper n)

theorem not_offOrb {m : Nat} {πinv : Bits m → Bits m} {x₁ : Bits m} {r : Nat} {x : Bits m}
    (h : ¬ OffOrb πinv x₁ r x) : ∃ j, j < r ∧ x = orb πinv x₁ j :=
  Classical.byContradiction fun hn => h fun j hj e => hn ⟨j, hj, e⟩

theorem powInv_orb {m : Nat} (πinv : Bits m → Bits m) (x₁ : Bits m) (K i : Nat) :
    powInv πinv K (orb πinv x₁ i) = orb πinv x₁ (i + K) := by
  unfold orb
  rw [← repeat_eq_powInv, Nat.add_comm, repeat_add πinv x₁ i K]

theorem onOrbit_of_powInv {m : Nat} (πinv : Bits m → Bits m) (x₁ : Bits m) {r : Nat}
    (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r) (hper : Nat.repeat πinv r x₁ = x₁) :
    ∀ (K : Nat) (x : Bits m), ¬ OffOrb πinv x₁ r (powInv πinv K x) → ¬ OffOrb πinv x₁ r x
  | 0, _, h => h
  | K + 1, x, h => by
    have h' := onOrbit_of_powInv πinv x₁ hinj hr0 hper K (πinv x) h
    obtain ⟨j, hj, e⟩ := not_offOrb h'
    obtain ⟨j', hj', e'⟩ := orbit_back πinv x₁ hinj hr0 hper hj e
    exact fun hoff => hoff j' hj' e'

/-- **Clean controlled-`U^K` spec along the orbit.**  `gs` is a reversible (`H`-free) circuit
    on control + data(+ancilla) wires whose classical action is prescribed ONLY on the orbit
    points `p_i = orb πinv x₁ i` (`i < r`): control `0` leaves `p_i` fixed, control `1` sends
    `p_{i+K} ↦ p_i` (i.e. applies `U^K`, `U = πinv⁻¹`).  For the padded modular multiplier the
    orbit points have all ancillas `0` (`ModMulCleanSpec` below), so this says: ancillas start
    and end in `|0^k⟩`, and nothing is required on any other input. -/
def CleanCtrlSpec {m : Nat} (πinv : Bits m → Bits m) (x₁ : Bits m) (r K : Nat)
    (gs : List (QGate (m + 1))) : Prop :=
  HFree gs ∧ ∀ i, i < r →
    forward gs (.cons false (orb πinv x₁ i)) = .cons false (orb πinv x₁ i) ∧
    forward gs (.cons true (orb πinv x₁ (i + K))) = .cons true (orb πinv x₁ i)

/-- `CleanCtrlSpec` gives exactly what the orbit-restricted Kitaev composition consumes. -/
theorem implementsCtrlOn_of_clean {m : Nat} (πinv : Bits m → Bits m) (x₁ : Bits m) {r : Nat}
    (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r) (hper : Nat.repeat πinv r x₁ = x₁)
    (K : Nat) (gs : List (QGate (m + 1))) (h : CleanCtrlSpec πinv x₁ r K gs) :
    ImplementsCtrlOn gs (powInv πinv K) (OffOrb πinv x₁ r) := by
  obtain ⟨hH, hs⟩ := h
  apply implementsCtrlOn_of_forward gs _ _ hH
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := not_offOrb hx
    exact (hs i hi).1
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := not_offOrb hx
    rw [powInv_orb]; exact (hs i hi).2
  · intro x hx
    exact Classical.byContradiction fun hn => onOrbit_of_powInv πinv x₁ hinj hr0 hper K x hn hx
  · intro y hy
    obtain ⟨i, _, rfl⟩ := not_offOrb hy
    refine ⟨orb πinv x₁ (i + (r - 1) * K), orb_onOrbit πinv x₁ hr0 hper _, ?_⟩
    rw [powInv_orb]
    have : i + (r - 1) * K + K = i + K * r := by
      have e : (r - 1) * K + K = r * K := by
        conv => rhs; rw [show r = (r - 1) + 1 by omega]
        rw [Nat.succ_mul]
      rw [Nat.add_assoc, e, Nat.mul_comm]
    rw [this, orb_add_mul πinv x₁ hper]

/-! ### Part B: the abstract single Kitaev run against orbit-restricted circuits -/

section RunOn
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **`kitaev_single_run`, with per-test circuits required to be correct only on the orbit of
    `x₁`** (`ImplementsCtrlOn … (OffOrb πinv x₁ r)`), the strictly weaker hypothesis. -/
theorem kitaev_single_run_on (T : TrigModel F) {m : Nat} (gsOf : Nat → List (QGate (m + 1)))
    (πinv : Bits m → Bits m) (x₁ : Bits m) (r : Nat)
    (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r)
    (hord : ∀ k, 0 < k → k < r → Nat.repeat πinv k x₁ ≠ x₁) (hrep : Nat.repeat πinv r x₁ = x₁)
    (S L : Nat) (hU : ∀ p ∈ kitSched S L, ImplementsCtrlOn (gsOf p.1) (powInv πinv p.1) (OffOrb πinv x₁ r)) :
    (1 / (r : F)) * fsum (fun s => (ind (0 < s ∧ Nat.gcd s r = 1) : F)) r *
        (1 - ((2 * L : Nat) : F) * (2 * (255 / 256 : F) ^ S)) ≤
      ssum (kitSched S L).length (fun os =>
        ((branchWeightK (kitSched S L).length os
            (evalQGates (buildK gsOf (kitSched S L))
              (inputK (kitSched S L).length (CState.basis x₁))) : Nat) : F) /
          (((2 ^ (evalQGates (buildK gsOf (kitSched S L))
              (inputK (kitSched S L).length (CState.basis x₁))).hadamards : Nat)) : F) *
        ind (KitSuccess T r S L os)) := by
  generalize hts : kitSched S L = ts at hU ⊢
  have hcomp := fun os hl => kitaev_composition_on gsOf πinv x₁ hinj hr0 hrep ts hU os hl
    (CState.basis x₁) (onOrbit_basis πinv x₁ hr0)
  -- per-string probability = uniform mixture of Bernoulli products
  rw [ssum_congr ts.length _ (fun os => (1 / (r : F)) *
      fsum (fun s => bernProd T r s ts os * ind (KitSuccess T r S L os)) r) (fun os hl => by
    rw [(hcomp os hl).1, (hcomp os hl).2]
    have hJ : (cNormSqState (branchState πinv ts os (CState.basis x₁)) : F) /
        ((2 ^ (branchState πinv ts os (CState.basis x₁)).hadamards : Nat) : F) =
        (1 / (r : F)) * ((List.range r).map fun s => bernProd T r s ts os).foldl (· + ·) 0 :=
      kitaev_joint_law T m πinv x₁ r hinj hr0 hord hrep ts os hl
    rw [hJ, foldl_range_eq, fsum_mul_right]; grind)]
  rw [ssum_mul_left, ssum_fsum]
  have hr : (0 : F) ≤ 1 / (r : F) := by
    have : (0 : F) < (r : F) := OrderedRing.pos_natCast_of_pos r hr0
    have := (Field.IsOrdered.inv_pos_iff (a := (r : F))).mpr this
    rw [Field.div_eq_mul_inv (α := F)]; grind
  rw [Semiring.mul_assoc, ← fsum_mul_right]
  apply OrderedRing.mul_le_mul_of_nonneg_left _ hr
  apply fsum_le_F
  intro s _
  by_cases hc : 0 < s ∧ Nat.gcd s r = 1
  · have hs : s < r := by
      apply Classical.byContradiction; intro hsr
      have : s = r ∨ r < s := by omega
      rcases this with h | h
      · subst h; rw [Nat.gcd_self] at hc; omega
      · omega
    rw [ind_pos hc, Semiring.one_mul]
    have hm := allGood_mass T r s S (kitBlocks 0 L)
    rw [kitBlocks_length] at hm
    subst hts
    refine Std.le_trans hm (ssum_le _ _ _ (fun os _ => ?_))
    apply OrderedRing.mul_le_mul_of_nonneg_left _ (bernProd_nonneg T r s _ _)
    exact ind_mono (fun hA => ⟨s, hc.1, hs, hc.2, hA⟩)
  · rw [ind_neg hc, Semiring.zero_mul]
    exact ssum_nonneg _ _ (fun os _ =>
      OrderedRing.mul_nonneg (bernProd_nonneg T r s _ _) (ind_nonneg _))

/-- The same bound with the Hoeffding shot count: `24 L ≤ 2^μ`, `S ≥ 256 μ` gives
    `Pr[success] ≥ (5/6) · #{0 < s < r, gcd(s,r) = 1} / r`. -/
theorem kitaev_single_run_56_on (T : TrigModel F) {m : Nat} (gsOf : Nat → List (QGate (m + 1)))
    (πinv : Bits m → Bits m) (x₁ : Bits m) (r : Nat)
    (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r)
    (hord : ∀ k, 0 < k → k < r → Nat.repeat πinv k x₁ ≠ x₁) (hrep : Nat.repeat πinv r x₁ = x₁)
    (S L μ : Nat) (hL : 24 * L ≤ 2 ^ μ) (hS : 256 * μ ≤ S)
    (hU : ∀ p ∈ kitSched S L, ImplementsCtrlOn (gsOf p.1) (powInv πinv p.1) (OffOrb πinv x₁ r)) :
    (5 / 6 : F) * ((1 / (r : F)) * fsum (fun s => (ind (0 < s ∧ Nat.gcd s r = 1) : F)) r) ≤
      ssum (kitSched S L).length (fun os =>
        ((branchWeightK (kitSched S L).length os
            (evalQGates (buildK gsOf (kitSched S L))
              (inputK (kitSched S L).length (CState.basis x₁))) : Nat) : F) /
          (((2 ^ (evalQGates (buildK gsOf (kitSched S L))
              (inputK (kitSched S L).length (CState.basis x₁))).hadamards : Nat)) : F) *
        ind (KitSuccess T r S L os)) := by
  have h := kitaev_single_run_on T gsOf πinv x₁ r hinj hr0 hord hrep S L hU
  have hu := union_bound_hoeffding (F := F) L μ S hL hS
  have hX : (0 : F) ≤ (1 / (r : F)) * fsum (fun s => (ind (0 < s ∧ Nat.gcd s r = 1) : F)) r := by
    have : (0 : F) < (r : F) := OrderedRing.pos_natCast_of_pos r hr0
    have := (Field.IsOrdered.inv_pos_iff (a := (r : F))).mpr this
    refine OrderedRing.mul_nonneg ?_ ?_
    · rw [Field.div_eq_mul_inv (α := F)]; grind
    · have := fsum_le_F (f := fun _ => (0 : F))
        (g := fun s => (ind (0 < s ∧ Nat.gcd s r = 1) : F)) (n := r) (fun j _ => ind_nonneg _)
      rwa [fsum_zero] at this
  have h56 : (5 / 6 : F) ≤ 1 - ((2 * L : Nat) : F) * (2 * (255 / 256 : F) ^ S) := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left h56 hX
  refine Std.le_trans ?_ (Std.le_trans this h)
  grind

end RunOn

/-! ### Part D: the padded modular multiplier, and Stage 3 re-proved against the clean spec -/

/-- Extend `π : Bits w → Bits w` to `Bits (w + k)` by acting on the trailing `w` data wires and
    leaving the `k` leading (ancilla) wires alone. -/
def padMap {w : Nat} : (k : Nat) → (Bits w → Bits w) → Bits (w + k) → Bits (w + k)
  | 0, π => π
  | k + 1, π => fun bs => match bs with
    | .cons b rest => .cons b (padMap k π rest)

theorem padMap_padZeros {w : Nat} (π : Bits w → Bits w) : ∀ (k : Nat) (x : Bits w),
    padMap k π (x.padZeros k) = (π x).padZeros k
  | 0, _ => rfl
  | k + 1, x => by
    show Bits.cons false (padMap k π (x.padZeros k)) = Bits.cons false ((π x).padZeros k)
    rw [padMap_padZeros π k x]

theorem padMap_inj {w : Nat} {π : Bits w → Bits w} (h : ∀ x y, π x = π y → x = y) :
    ∀ (k : Nat) (x y : Bits (w + k)), padMap k π x = padMap k π y → x = y
  | 0, x, y, e => h x y e
  | k + 1, .cons b x, .cons c y, e => by
    simp only [padMap, Bits.cons.injEq] at e
    rw [e.1, padMap_inj h k x y e.2]

theorem padZeros_inj {w : Nat} : ∀ (k : Nat) (x y : Bits w), x.padZeros k = y.padZeros k → x = y
  | 0, _, _, e => e
  | k + 1, x, y, e => by
    simp only [Bits.padZeros, Bits.cons.injEq, true_and] at e
    exact padZeros_inj k x y e

theorem repeat_padMap {w : Nat} (π : Bits w → Bits w) (k : Nat) (x : Bits w) : ∀ n : Nat,
    Nat.repeat (padMap k π) n (x.padZeros k) = (Nat.repeat π n x).padZeros k
  | 0 => rfl
  | n + 1 => by
    show padMap k π (Nat.repeat (padMap k π) n (x.padZeros k)) = (π (Nat.repeat π n x)).padZeros k
    rw [repeat_padMap π k x n, padMap_padZeros]

theorem pow_mod_reduce {a N r : Nat} (hN : 2 ≤ N) (hr : a ^ r % N = 1) (e : Nat) :
    a ^ e % N = a ^ (e % r) % N := by
  conv => lhs; rw [← Nat.mod_add_div e r, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (a ^ r),
    hr, Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mul_one, Nat.mod_mod]

/-- **The clean-ancilla spec for the controlled modular multiplier `U_a^{2^j}`.**  On data width
    `w` plus `k` workspace ancillas (leading wires, `Bits.padZeros`), `gs` is reversible
    (`H`-free) and, for every orbit value `a^i mod N` (`i < ord a N`) with ALL ancillas `0`:
    control `0` is the identity, and control `1` maps `|1, 0^k, a^i mod N⟩ ↦
    |1, 0^k, a^(i + 2^j) mod N⟩`.  Ancillas therefore start and end in `|0^k⟩`.  NOTHING is
    required on any other input (other data values, dirty ancillas), so the global permutation
    may have any parity. -/
def ModMulCleanSpec (N a w k j : Nat) (gs : List (QGate (w + k + 1))) : Prop :=
  HFree gs ∧ ∀ i, i < ord a N →
    forward gs (.cons false ((natBits w (a ^ i % N)).padZeros k)) =
        .cons false ((natBits w (a ^ i % N)).padZeros k) ∧
    forward gs (.cons true ((natBits w (a ^ i % N)).padZeros k)) =
        .cons true ((natBits w (a ^ (i + 2 ^ j) % N)).padZeros k)

theorem orb_padded {N a w : Nat} (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w) (k i : Nat) :
    orb (padMap k (mulInvPerm N a 0 w)) ((natBits w 1).padZeros k) i =
      (natBits w (a ^ ((ord a N - 1) * i) % N)).padZeros k := by
  unfold orb
  rw [repeat_padMap, mulInv_orbit hN hNw, ← Nat.pow_mul]

theorem modMul_to_clean {N a w k j : Nat} (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w) (hcop : Nat.Coprime a N)
    (gs : List (QGate (w + k + 1))) (h : ModMulCleanSpec N a w k j gs) :
    CleanCtrlSpec (padMap k (mulInvPerm N a 0 w)) ((natBits w 1).padZeros k) (ord a N) (2 ^ j) gs := by
  obtain ⟨o1, _, o3, _⟩ := ord_spec hN hcop
  obtain ⟨hH, hs⟩ := h
  refine ⟨hH, fun i _ => ?_⟩
  generalize hr : ord a N = r at o1 o3 hs
  have hred := pow_mod_reduce hN o3
  rw [orb_padded hN hNw, orb_padded hN hNw, hr]
  have hi0 : ((r - 1) * i) % r < r := Nat.mod_lt _ (by omega)
  have hi1 : ((r - 1) * (i + 2 ^ j)) % r < r := Nat.mod_lt _ (by omega)
  refine ⟨?_, ?_⟩
  · rw [hred ((r - 1) * i)]; exact (hs _ hi0).1
  · rw [hred ((r - 1) * (i + 2 ^ j)), (hs _ hi1).2, hred (_ + 2 ^ j), hred ((r - 1) * i)]
    congr 4
    rw [Nat.mod_add_mod, Nat.mul_add, Nat.add_assoc]
    have e : (r - 1) * 2 ^ j + 2 ^ j = 2 ^ j * r := by
      conv => rhs; rw [show r = (r - 1) + 1 by omega]
      rw [Nat.mul_succ, Nat.mul_comm]
    rw [e, Nat.add_mul_mod_self_right]

section CleanRun
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **Stage 3 single run, re-proved against the clean-ancilla spec (proved).**  Same
    conclusion as `stage3_single_run`, on the padded register `|0^k, 1⟩`, for ANY circuits
    `ctrlU j` meeting `ModMulCleanSpec N a w k j` (correct only on the orbit of `1`, with clean
    ancillas).  Unlike the hypothesis of `stage3_single_run`, this one is satisfiable when the
    global permutation is odd (see `cleanWitness21` below for `N = 21`, `a = 11`). -/
theorem stage3_single_run_clean (T : TrigModel F) {N a w k : Nat} (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w)
    (hg : IsGoodBase N a) (ctrlU : Nat → List (QGate (w + k + 1)))
    (hU : ∀ j, j < numLevels N → ModMulCleanSpec N a w k j (ctrlU j))
    (S μ : Nat) (hL : 24 * numLevels N ≤ 2 ^ μ) (hS : 256 * μ ≤ S) :
    (5 / 6 : F) * ((1 / (ord a N : F)) *
        fsum (fun s => (ind (0 < s ∧ Nat.gcd s (ord a N) = 1) : F)) (ord a N)) ≤
      ssum (kitSched S (numLevels N)).length (fun os =>
        ((branchWeightK (kitSched S (numLevels N)).length os
            (evalQGates (buildK (fun K => ctrlU (Nat.log2 K)) (kitSched S (numLevels N)))
              (inputK (kitSched S (numLevels N)).length
                (CState.basis ((natBits w 1).padZeros k)))) : Nat) : F) /
          (((2 ^ (evalQGates (buildK (fun K => ctrlU (Nat.log2 K)) (kitSched S (numLevels N)))
              (inputK (kitSched S (numLevels N)).length
                (CState.basis ((natBits w 1).padZeros k)))).hadamards : Nat)) : F) *
        ind (KitSuccess T (ord a N) S (numLevels N) os)) ∧
    ∀ os, KitSuccess T (ord a N) S (numLevels N) os →
      ∃ s p q : Nat, 0 < s ∧ s < ord a N ∧ Nat.gcd s (ord a N) = 1 ∧ 0 < q ∧ p < q ∧
        (p : Rat) / q = decode (numLevels N) (estsOf S (numLevels N) os) -
          (decode (numLevels N) (estsOf S (numLevels N) os)).floor ∧
        IsConvergent p q s (ord a N) ∧
        (2 ≤ Nat.gcd (a ^ (ord a N / 2) - 1) N ∧ Nat.gcd (a ^ (ord a N / 2) - 1) N < N ∧
          Nat.gcd (a ^ (ord a N / 2) - 1) N ∣ N) := by
  have hcop : Nat.Coprime a N := hg.1
  obtain ⟨o1, _, _, _⟩ := ord_spec hN hcop
  have hS0 : 0 < S := by
    have : 1 ≤ μ := by
      apply Classical.byContradiction; intro h0
      have : μ = 0 := by omega
      subst this; unfold numLevels at hL; simp at hL; omega
    omega
  have hord := mulInv_order hN hNw hcop
  have hinj := padMap_inj (mulInvPerm_inj hN hNw hcop) k
  have hrep : Nat.repeat (padMap k (mulInvPerm N a 0 w)) (ord a N) ((natBits w 1).padZeros k) =
      (natBits w 1).padZeros k := by rw [repeat_padMap, hord.2]
  have hord' : ∀ n, 0 < n → n < ord a N →
      Nat.repeat (padMap k (mulInvPerm N a 0 w)) n ((natBits w 1).padZeros k) ≠
        (natBits w 1).padZeros k := by
    intro n h0 h1 e
    rw [repeat_padMap] at e
    exact hord.1 n h0 h1 (padZeros_inj k _ _ e)
  refine ⟨kitaev_single_run_56_on T (fun K => ctrlU (Nat.log2 K)) (padMap k (mulInvPerm N a 0 w))
    ((natBits w 1).padZeros k) (ord a N) hinj o1 hord' hrep S (numLevels N) μ hL hS
    (fun p hp => ?_), fun os h => kitSuccess_factor T hN hg S hS0 os h⟩
  obtain ⟨j, hj, _, hjlt⟩ := mem_kitBlocks_level 0 _ p (mem_schedTs S _ p hp)
  show ImplementsCtrlOn (ctrlU (Nat.log2 p.1)) (powInv (padMap k (mulInvPerm N a 0 w)) p.1) _
  rw [hj, Nat.log2_two_pow]
  exact implementsCtrlOn_of_clean _ _ hinj o1 hrep (2 ^ j) _
    (modMul_to_clean hN hNw hcop _ (hU j (by omega)))

end CleanRun

/-! ### Part E: amplification against the clean spec -/

/-- Outcome law of one `stage3_single_run_clean` circuit (normalised branch weight). -/
noncomputable def runLawClean {F : Type} [Field F] (N w k S : Nat)
    (ctrlU : Nat → List (QGate (w + k + 1))) (os : List Bool) : F :=
  letI := Semiring.natCast (α := F)
  ((branchWeightK (kitSched S (numLevels N)).length os
      (evalQGates (buildK (fun K => ctrlU (Nat.log2 K)) (kitSched S (numLevels N)))
        (inputK (kitSched S (numLevels N)).length
          (CState.basis ((natBits w 1).padZeros k)))) : Nat) : F) /
    (((2 ^ (evalQGates (buildK (fun K => ctrlU (Nat.log2 K)) (kitSched S (numLevels N)))
        (inputK (kitSched S (numLevels N)).length
          (CState.basis ((natBits w 1).padZeros k)))).hadamards : Nat)) : F)

section CleanAmp
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

theorem law_eq_on (T : TrigModel F) {m : Nat} (gsOf : Nat → List (QGate (m + 1)))
    (πinv : Bits m → Bits m) (x₁ : Bits m) (r : Nat)
    (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r)
    (hord : ∀ k, 0 < k → k < r → Nat.repeat πinv k x₁ ≠ x₁) (hrep : Nat.repeat πinv r x₁ = x₁)
    (ts : List (Nat × Bool)) (hU : ∀ p ∈ ts, ImplementsCtrlOn (gsOf p.1) (powInv πinv p.1) (OffOrb πinv x₁ r))
    (os : List Bool) (hl : os.length = ts.length) :
    ((branchWeightK ts.length os
        (evalQGates (buildK gsOf ts) (inputK ts.length (CState.basis x₁))) : Nat) : F) /
      (((2 ^ (evalQGates (buildK gsOf ts) (inputK ts.length (CState.basis x₁))).hadamards : Nat))
        : F) = (1 / (r : F)) * fsum (fun s => bernProd T r s ts os) r := by
  have hc := kitaev_composition_on gsOf πinv x₁ hinj hr0 hrep ts hU os hl (CState.basis x₁)
    (onOrbit_basis πinv x₁ hr0)
  rw [hc.1, hc.2]
  have hJ : (cNormSqState (branchState πinv ts os (CState.basis x₁)) : F) /
      ((2 ^ (branchState πinv ts os (CState.basis x₁)).hadamards : Nat) : F) =
      (1 / (r : F)) * ((List.range r).map fun s => bernProd T r s ts os).foldl (· + ·) 0 :=
    kitaev_joint_law T m πinv x₁ r hinj hr0 hord hrep ts os hl
  rw [hJ, foldl_range_eq]

/-- **Total mass `1` (proved), orbit-restricted circuits.** -/
theorem law_mass_on (T : TrigModel F) {m : Nat} (gsOf : Nat → List (QGate (m + 1)))
    (πinv : Bits m → Bits m) (x₁ : Bits m) (r : Nat)
    (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r)
    (hord : ∀ k, 0 < k → k < r → Nat.repeat πinv k x₁ ≠ x₁) (hrep : Nat.repeat πinv r x₁ = x₁)
    (ts : List (Nat × Bool)) (hU : ∀ p ∈ ts, ImplementsCtrlOn (gsOf p.1) (powInv πinv p.1) (OffOrb πinv x₁ r)) :
    ssum ts.length (fun os =>
      ((branchWeightK ts.length os
        (evalQGates (buildK gsOf ts) (inputK ts.length (CState.basis x₁))) : Nat) : F) /
      (((2 ^ (evalQGates (buildK gsOf ts) (inputK ts.length (CState.basis x₁))).hadamards : Nat))
        : F)) = 1 := by
  rw [ssum_congr ts.length _ _ (fun os hl =>
    law_eq_on T gsOf πinv x₁ r hinj hr0 hord hrep ts hU os hl), ssum_mul_left, ssum_fsum,
    fsum_congr (g := fun _ => (1 : F)) (fun s _ => ssum_bern_one T r s ts), fsum_one]
  have := inv_pos_of_nat (F := F) hr0
  have h0 : (r : F) ≠ 0 := by
    have := OrderedRing.pos_natCast_of_pos (R := F) r hr0; grind
  rw [Field.div_eq_mul_inv (α := F)]
  have := Field.inv_mul_cancel h0
  grind

/-- **`stage3_amplified`, re-proved against the clean-ancilla spec (proved).**
    `K = 3 (log₂ N + 1)` independent runs of the `stage3_single_run_clean` circuit, `S = 256 (log₂(24 L) + 1)` shots per test: some run lands in
    `KitSuccess` with probability `≥ 2/3`. -/
theorem stage3_amplified_clean (T : TrigModel F) {N a w k : Nat} (hN : 2 ≤ N)
    (hNw : N ≤ 2 ^ w) (hg : IsGoodBase N a) (ctrlU : Nat → List (QGate (w + k + 1)))
    (hU : ∀ j, j < numLevels N → ModMulCleanSpec N a w k j (ctrlU j)) :
    ∃ S K : Nat, K ≤ 3 * (Nat.log2 N + 1) ∧ S ≤ 256 * (Nat.log2 (24 * numLevels N) + 1) ∧
      (2 / 3 : F) ≤ kssum (kitSched S (numLevels N)).length K (fun oss =>
        (oss.map (runLawClean (F := F) N w k S ctrlU)).foldl (· * ·) 1 *
          ind (∃ os ∈ oss, KitSuccess T (ord a N) S (numLevels N) os)) := by
  refine ⟨256 * (Nat.log2 (24 * numLevels N) + 1), 3 * (Nat.log2 N + 1), Nat.le_refl _,
    Nat.le_refl _, ?_⟩
  generalize hμ : Nat.log2 (24 * numLevels N) + 1 = μ
  have hL : 24 * numLevels N ≤ 2 ^ μ := by
    rw [← hμ]; exact Nat.le_of_lt Nat.lt_log2_self
  generalize hS : 256 * μ = S
  generalize hK : 3 * (Nat.log2 N + 1) = K
  have hcop : Nat.Coprime a N := hg.1
  obtain ⟨o1, oN, _, _⟩ := ord_spec hN hcop
  have hord := mulInv_order hN hNw hcop
  have hinj := padMap_inj (mulInvPerm_inj hN hNw hcop) k
  have hrep : Nat.repeat (padMap k (mulInvPerm N a 0 w)) (ord a N) ((natBits w 1).padZeros k) =
      (natBits w 1).padZeros k := by rw [repeat_padMap, hord.2]
  have hord' : ∀ n, 0 < n → n < ord a N →
      Nat.repeat (padMap k (mulInvPerm N a 0 w)) n ((natBits w 1).padZeros k) ≠
        (natBits w 1).padZeros k := by
    intro n h0 h1 e
    rw [repeat_padMap] at e
    exact hord.1 n h0 h1 (padZeros_inj k _ _ e)
  have hU' : ∀ p ∈ kitSched S (numLevels N),
      ImplementsCtrlOn ((fun K => ctrlU (Nat.log2 K)) p.1)
        (powInv (padMap k (mulInvPerm N a 0 w)) p.1)
        (OffOrb (padMap k (mulInvPerm N a 0 w)) ((natBits w 1).padZeros k) (ord a N)) := by
    intro p hp
    obtain ⟨j, hj, _, hjlt⟩ := mem_kitBlocks_level 0 _ p (mem_schedTs S _ p hp)
    show ImplementsCtrlOn (ctrlU (Nat.log2 p.1)) (powInv (padMap k (mulInvPerm N a 0 w)) p.1) _
    rw [hj, Nat.log2_two_pow]
    exact implementsCtrlOn_of_clean _ _ hinj o1 hrep (2 ^ j) _
      (modMul_to_clean hN hNw hcop _ (hU j (by omega)))
  have hmass : ssum (kitSched S (numLevels N)).length (runLawClean (F := F) N w k S ctrlU) = 1 :=
    law_mass_on T _ _ _ _ hinj o1 hord' hrep _ hU'
  rw [kssum_some_success _ _ _ hmass K]
  -- single-run success probability
  generalize hp : ssum (kitSched S (numLevels N)).length (fun os =>
    runLawClean (F := F) N w k S ctrlU os * ind (KitSuccess T (ord a N) S (numLevels N) os)) = p
  have h1 := (stage3_single_run_clean T hN hNw hg ctrlU hU S μ hL (by omega)).1
  have h1' : (5 / 6 : F) * ((1 / (ord a N : F)) *
      fsum (fun s => (ind (0 < s ∧ Nat.gcd s (ord a N) = 1) : F)) (ord a N)) ≤ p := by
    rw [← hp]; exact h1
  rw [fsum_ind_cast] at h1'
  generalize hc : Totient.cnt (fun s => decide (0 < s ∧ Nat.gcd s (ord a N) = 1)) (ord a N) = c
    at h1'
  have hr2 : 2 ≤ ord a N := by have := hg.2.1; omega
  have hcd := coprime_density (ord a N) hr2
  rw [Totient.filter_length_eq, hc] at hcd
  have hcr : c ≤ ord a N := hc ▸ Totient.cnt_le _ _
  have hlog : Nat.log2 (ord a N) ≤ Nat.log2 N :=
    (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) oN)
  have h3 : 3 * ord a N ≤ K * c := by
    rw [← hK]
    have := Nat.mul_le_mul_right c (by omega : Nat.log2 (ord a N) + 1 ≤ Nat.log2 N + 1)
    have := Nat.mul_le_mul_left 3 (Nat.le_trans hcd this)
    rw [Nat.mul_assoc]; exact this
  -- move to `F`
  have h3F : 3 * (ord a N : F) ≤ (K : F) * (c : F) := by
    have := OrderedRing.natCast_le_natCast_of_le (R := F) _ _ h3
    rw [Semiring.natCast_mul, Semiring.natCast_mul] at this
    rwa [show ((3 : Nat) : F) = 3 from Semiring.natCast_eq_ofNat 3] at this
  have hcrF : (c : F) ≤ (ord a N : F) := OrderedRing.natCast_le_natCast_of_le _ _ hcr
  have hRpos : (0 : F) < (ord a N : F) := OrderedRing.pos_natCast_of_pos _ (by omega)
  have hRinv := inv_pos_of_nat (F := F) (r := ord a N) (by omega)
  have hRR : (ord a N : F)⁻¹ * (ord a N : F) = 1 := Field.inv_mul_cancel (by grind)
  have hc0 : (0 : F) ≤ (c : F) := OrderedRing.natCast_nonneg
  generalize hx : (5 / 6 : F) * ((1 / (ord a N : F)) * (c : F)) = x at h1'
  rw [show (1 / (ord a N : F)) = (ord a N : F)⁻¹ from by
    rw [Field.div_eq_mul_inv (α := F), Semiring.one_mul]] at hx
  have hx0 : 0 ≤ x := by
    rw [← hx]; exact OrderedRing.mul_nonneg (by grind) (OrderedRing.mul_nonneg (by grind) hc0)
  have hx1 : x ≤ 1 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hcrF (Std.le_of_lt hRinv)
    rw [← hx]; grind
  have hKx : 2 ≤ (K : F) * x := by
    have := OrderedRing.mul_le_mul_of_nonneg_left h3F (Std.le_of_lt hRinv)
    rw [← hx]
    have e : (ord a N : F)⁻¹ * (3 * (ord a N : F)) = 3 := by grind
    rw [e] at this
    grind
  have hamp := amplify_arith hx0 hx1 K hKx
  -- `p ≤ 1`
  have hp1 : p ≤ 1 := by
    rw [← hp, ← hmass]
    refine ssum_le _ _ _ (fun os _ => ?_)
    have h0 : (0 : F) ≤ runLawClean (F := F) N w k S ctrlU os := law_nonneg _ _
    have := OrderedRing.mul_le_mul_of_nonneg_left (ind_le_one (F := F)
      (KitSuccess T (ord a N) S (numLevels N) os)) h0
    grind
  have hpow : (1 - p) ^ K ≤ (1 - x) ^ K := hpow_le_pow (by grind) (by grind) K
  grind

end CleanAmp

/-- OPEN (Stage 4 item 1, arithmetic half; moved from `Stage4Interface.lean`, restated against
    `ModMulCleanSpec`).  Polynomial-size clean-ancilla controlled modular multipliers for all
    `N`, `a`, `j`.  (For a UNIFORM family the circuit must read `N` and `a` from input registers;
    this is the weaker hard-coded version.)  Unused: nothing assumes it. -/
def ModMulCircuitOpen : Prop :=
  ∃ (k : Nat → Nat) (ctrlU : (N a j w : Nat) → List (QGate (w + k w + 1))) (c d : Nat),
    ∀ N a j w, 2 ≤ N → N ≤ 2 ^ w → Nat.Coprime a N →
      (ctrlU N a j w).length ≤ c * (w + j + 1) ^ d ∧
      ModMulCleanSpec N a w (k w) j (ctrlU N a j w)

end Stage4
end PvsBQP
