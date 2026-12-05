import KitaevTest

/-!
# Stage 3: the multi-control Kitaev circuit builder, and `KitaevCompositionOpen` (proved)

Register layout (`Bits (m + 1 + 1 + n)`, head wires first):

  `c₀ c₁ … c_{n-1} | I | w | data (m wires)`

* `c_i` — one fresh control wire per test (all initialised to `|0⟩`), recording the outcome
  of test `i`;
* `I` — the global imaginary wire of the real encoding (`RealEncoding`);
* `w` — a single WORKING control wire, adjacent to the data register, on which every
  single-control test (`cosTest` / `sinTest` from `KitaevTest`, i.e. Hadamards, the exact
  controlled-`S†` gadget `cSdag`, and the supplied controlled-`U^k` circuit) is run;
* after test `i`, two CNOTs (`w → c_i`, then `c_i → w`) move the outcome qubit from `w`
  into the fresh wire `c_i` and reset `w` to `|0⟩` exactly (because `c_i` was `|0⟩`).

So the circuit for the schedule `t₀ :: ts` is
  `(test t₀ on I w data, lifted past all control wires) ++ swap(w, c₀) ++ (circuit for ts,
  lifted past c₀)`  — `buildK`.  Every gate is an `X`/`CNOT`/`Toffoli`/`H` of `PvsBQP.lean`.

PROVED (`buildK_amp`, `kitaev_composition`): for every outcome string `os`, the amplitude of
the final state at `c = os` (any `I, w, data`) equals the encoded branch state
`Φ(|0⟩_w ⊗ branchState πinv ts os f)`; hence the weight of outcome `os` (summed over
`I, w, data`) is `cNormSqState (branchState πinv ts os f)`, which is exactly
`KitaevCompositionOpen πinv ts _ (buildK gsOf ts) (inputK ts.length) (branchWeightK ts.length)`,
given exact controlled-`U^k` circuits `gsOf k` (`ImplementsCtrl (gsOf k) (powInv πinv k)`).
The total Hadamard count equals `(branchState πinv ts os f).hadamards` for every `os`
(`buildK_hadamards`), so `branchWeight / 2^hadamards` is the outcome probability.
-/

namespace PvsBQP
namespace Kitaev

open RealEnc

/-! ### Plumbing: `evalC` on real/imaginary parts, zero states, padding -/

theorem applyQGate_hadamards_indep {m : Nat} (g : QGate m) (a b : Bits m → Int) (h : Nat) :
    (applyQGate g ⟨a, h⟩).hadamards = (applyQGate g ⟨b, h⟩).hadamards := by
  cases g <;> rfl

theorem evalC_parts {m : Nat} (gs : List (QGate m)) : ∀ ψ : CState m,
    evalQGates gs ⟨ψ.re, ψ.hadamards⟩ = ⟨(evalC gs ψ).re, (evalC gs ψ).hadamards⟩ ∧
    evalQGates gs ⟨ψ.im, ψ.hadamards⟩ = ⟨(evalC gs ψ).im, (evalC gs ψ).hadamards⟩ := by
  induction gs with
  | nil => intro ψ; exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    intro ψ
    have e1 : applyQGate g ⟨ψ.re, ψ.hadamards⟩ =
        ⟨(applyC g ψ).re, (applyC g ψ).hadamards⟩ := rfl
    have e2 : applyQGate g ⟨ψ.im, ψ.hadamards⟩ =
        ⟨(applyC g ψ).im, (applyC g ψ).hadamards⟩ :=
      QState.ext' (fun _ => rfl) (applyQGate_hadamards_indep g _ _ _)
    have := ih (applyC g ψ)
    simp only [evalQGates, evalC, List.foldl_cons] at this ⊢
    rw [e1, e2]
    exact this

theorem applyQGate_zero {m : Nat} (g : QGate m) (h : Nat) :
    (applyQGate g ⟨fun _ => 0, h⟩).amp = fun _ => 0 := by
  funext bs; cases g <;> simp [applyQGate]

theorem evalQGates_zero {m : Nat} (gs : List (QGate m)) : ∀ h : Nat,
    (evalQGates gs ⟨fun _ => 0, h⟩).amp = fun _ => 0 := by
  induction gs with
  | nil => intro h; rfl
  | cons g gs ih =>
    intro h
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    have : applyQGate g ⟨fun _ => 0, h⟩ = ⟨fun _ => 0, (applyQGate g ⟨fun _ => 0, h⟩).hadamards⟩ :=
      QState.ext' (fun bs => by rw [applyQGate_zero]) rfl
    rw [this]; exact ih _

/-- `|0…0⟩ ⊗ φ` on `n` extra head wires. -/
def padState {k : Nat} : (n : Nat) → QState k → QState (k + n)
  | 0, φ => φ
  | n + 1, φ => encode ⟨(padState n φ).amp, fun _ => 0, φ.hadamards⟩

theorem padState_hadamards {k : Nat} (φ : QState k) : ∀ n, (padState n φ).hadamards = φ.hadamards
  | 0 => rfl
  | _ + 1 => rfl

/-- A gate on the last `k` wires, lifted past `n` head wires. -/
def liftN {k : Nat} : (n : Nat) → QGate k → QGate (k + n)
  | 0, g => g
  | n + 1, g => liftGate (liftN n g)

theorem evalQGates_liftN {k : Nat} (gs : List (QGate k)) : ∀ (n : Nat) (φ : QState k),
    evalQGates (gs.map (liftN n)) (padState n φ) = padState n (evalQGates gs φ)
  | 0, φ => by
    have : gs.map (liftN 0) = gs := by
      induction gs with
      | nil => rfl
      | cons g gs ih => simp only [List.map_cons, ih]; rfl
    rw [this]; rfl
  | n + 1, φ => by
    have hm : gs.map (liftN (n + 1)) = (gs.map (liftN n)).map liftGate := by
      rw [List.map_map]; rfl
    rw [hm]
    show evalQGates _ (encode _) = encode _
    rw [evalQGates_lift]
    congr 1
    have ih := evalQGates_liftN gs n φ
    have hp := evalC_parts (gs.map (liftN n))
      ⟨(padState n φ).amp, fun _ => 0, φ.hadamards⟩
    obtain ⟨p1, p2⟩ := hp
    simp only at p1 p2
    have hφ : (⟨(padState n φ).amp, φ.hadamards⟩ : QState (k + n)) = padState n φ :=
      QState.ext' (fun _ => rfl) (padState_hadamards φ n).symm
    rw [hφ, ih] at p1
    have z := evalQGates_zero (gs.map (liftN n)) φ.hadamards
    rw [p2] at z
    apply CState.ext'
    · intro b; have := congrArg QState.amp p1; simp only at this; exact (congrFun this b).symm
    · intro b; have := congrFun z b; simp only at this; exact this
    · have := congrArg QState.hadamards p1; simp only at this
      show _ = (evalQGates gs φ).hadamards
      exact this.symm.trans (padState_hadamards _ _)

/-! ### Moving the outcome from the working wire `w` into a fresh control wire -/

/-- Index of the working wire `w` in `Bits (m + 1 + 1 + n)`. -/
def wIdx (m : Nat) : (n : Nat) → Fin (m + 1 + 1 + n)
  | 0 => (0 : Fin (m + 1)).succ
  | n + 1 => (wIdx m n).succ

/-- `CNOT(w → c)`, `CNOT(c → w)` with `c` the head wire: since `c = |0⟩`, this swaps `w` and
    `c` and leaves `w = |0⟩`. -/
def swapGates (m n : Nat) : List (QGate (m + 1 + 1 + (n + 1))) :=
  [.cnot (wIdx m n).succ 0 (Fin.succ_ne_zero _), .cnot 0 (wIdx m n).succ (Fin.succ_ne_zero _).symm]

theorem pad_split {m : Nat} (f0 f1 : CState m) (h : Nat) : ∀ (n : Nat) (rest : Bits (m + 1 + 1 + n)),
    ((if rest.get (wIdx m n) then 0 else (padState n (encode (ctrlState f0 f1 h))).amp rest) =
      (padState n (encode (ctrlState f0 zeroC h))).amp rest) ∧
    ((if rest.get (wIdx m n) then 0 else
        (padState n (encode (ctrlState f0 f1 h))).amp (rest.flip (wIdx m n))) =
      (padState n (encode (ctrlState f1 zeroC h))).amp rest)
  | 0, rest => by
    cases rest with
    | cons i r1 =>
      cases r1 with
      | cons w x =>
        simp only [wIdx, padState, get_cons_succ, flip_cons_succ, get_cons_zero, flip_cons_zero]
        cases i <;> cases w <;> simp [encode, ctrlState, zeroC]
  | n + 1, rest => by
    cases rest with
    | cons b r1 =>
      have ih := pad_split f0 f1 h n r1
      simp only [wIdx, get_cons_succ, flip_cons_succ]
      cases b with
      | false => exact ih
      | true => simp [padState, encode]

theorem swap_eval {m : Nat} (f0 f1 : CState m) (h n : Nat) :
    evalQGates (swapGates m n) (padState (n + 1) (encode (ctrlState f0 f1 h))) =
      encode ⟨(padState n (encode (ctrlState f0 zeroC h))).amp,
        (padState n (encode (ctrlState f1 zeroC h))).amp, h⟩ := by
  apply QState.ext'
  · intro bs
    cases bs with
    | cons b rest =>
      have hs := pad_split f0 f1 h n rest
      cases b with
      | false =>
        simp only [swapGates, evalQGates, List.foldl_cons, List.foldl_nil, applyQGate,
          get_cons_zero, get_cons_succ, flip_cons_zero, flip_cons_succ]
        simp only [Bool.false_eq_true, ↓reduceIte, encode_amp_false]
        rw [← hs.1]
        cases rest.get (wIdx m n) <;> simp [padState, encode]
      | true =>
        simp only [swapGates, evalQGates, List.foldl_cons, List.foldl_nil, applyQGate,
          get_cons_zero, get_cons_succ, flip_cons_zero, flip_cons_succ]
        simp only [↓reduceIte, encode_amp_true]
        rw [← hs.2]
        have hg : (rest.flip (wIdx m n)).get (wIdx m n) = !rest.get (wIdx m n) := by
          unfold Bits.flip; rw [Bits.get_set_same]
        rw [hg]
        cases rest.get (wIdx m n) <;> simp [padState, encode]
  · rfl

/-! ### One test on the working wire -/

/-- `U^k` as an inverse permutation: `(U^k f)(x) = f(πinv^k x)`. -/
def powInv {m : Nat} (πinv : Bits m → Bits m) : Nat → Bits m → Bits m
  | 0 => fun x => x
  | k + 1 => fun x => powInv πinv k (πinv x)

theorem applyUPow_eq {m : Nat} (πinv : Bits m → Bits m) : ∀ (k : Nat) (f : CState m),
    applyUPow πinv k f = applyU (powInv πinv k) f
  | 0, f => rfl
  | k + 1, f => by
    show applyU πinv (applyUPow πinv k f) = _
    rw [applyUPow_eq πinv k f]; rfl

/-- One test `(k, isSin)` on the encoded `(w, data)` register, using the supplied
    controlled-`U^k` circuit `gsOf k`. -/
def testGates {m : Nat} (gsOf : Nat → List (QGate (m + 1))) (t : Nat × Bool) :
    List (QGate (m + 1 + 1)) :=
  if t.2 then sinTest (gsOf t.1) else (cosTest (gsOf t.1)).map liftGate

theorem testStep_hadamards {m : Nat} (πinv : Bits m → Bits m) (k : Nat) (isSin o : Bool)
    (f : CState m) : (testStep πinv k isSin o f).hadamards =
      (testStep πinv k isSin false f).hadamards := by
  cases isSin <;> cases o <;> rfl

theorem testGates_eval {m : Nat} {gsOf : Nat → List (QGate (m + 1))} {πinv : Bits m → Bits m}
    (t : Nat × Bool) (hU : ImplementsCtrl (gsOf t.1) (powInv πinv t.1)) (f : CState m) :
    evalQGates (testGates gsOf t) (encode (ctrlState f zeroC f.hadamards)) =
      encode (ctrlState (testStep πinv t.1 t.2 false f) (testStep πinv t.1 t.2 true f)
        (testStep πinv t.1 t.2 false f).hadamards) := by
  obtain ⟨k, isSin⟩ := t
  cases isSin with
  | false =>
    simp only [testGates, Bool.false_eq_true, ↓reduceIte]
    rw [evalQGates_lift, cosTest_eval hU]
    congr 1
    apply CState.ext'
    · intro bs; cases bs with
      | cons b x => cases b <;> simp [ctrlState, testStep, applyUPow_eq]
    · intro bs; cases bs with
      | cons b x => cases b <;> simp [ctrlState, testStep, applyUPow_eq]
    · rfl
  | true =>
    simp only [testGates, ↓reduceIte]
    rw [sinTest_eval hU]
    congr 1
    apply CState.ext'
    · intro bs; cases bs with
      | cons b x => cases b <;> simp [ctrlState, testStep, applyUPow_eq]
    · intro bs; cases bs with
      | cons b x => cases b <;> simp [ctrlState, testStep, applyUPow_eq]
    · rfl

/-! ### The builder -/

/-- The multi-control Kitaev circuit for the test list `ts`, on `Bits (m + 1 + 1 + ts.length)`. -/
def buildK {m : Nat} (gsOf : Nat → List (QGate (m + 1))) :
    (ts : List (Nat × Bool)) → List (QGate (m + 1 + 1 + ts.length))
  | [] => []
  | t :: ts =>
    (testGates gsOf t).map (liftN (ts.length + 1)) ++ swapGates m ts.length ++
      (buildK gsOf ts).map liftGate

/-- Input: all control wires `|0⟩`, `I = |0⟩` (complex encoding of `f`), `w = |0⟩`. -/
def inputK {m : Nat} (n : Nat) (f : CState m) : QState (m + 1 + 1 + n) :=
  padState n (encode (ctrlState f zeroC f.hadamards))

/-- Basis state with control bits `os` (padded with `false`) in front of `x`. -/
def withPrefix {k : Nat} : List Bool → (n : Nat) → Bits k → Bits (k + n)
  | _, 0, x => x
  | [], n + 1, x => .cons false (withPrefix [] n x)
  | o :: os, n + 1, x => .cons o (withPrefix os n x)

/-- Weight of the joint control outcome `os`: summed over `I`, `w` and the data register. -/
def branchWeightK {m : Nat} (n : Nat) (os : List Bool) (st : QState (m + 1 + 1 + n)) : Nat :=
  sumOver (m + 1 + 1) (fun x => (st.amp (withPrefix os n x)).natAbs ^ 2)

theorem buildK_amp {m : Nat} (gsOf : Nat → List (QGate (m + 1))) (πinv : Bits m → Bits m) :
    ∀ (ts : List (Nat × Bool)), (∀ p ∈ ts, ImplementsCtrl (gsOf p.1) (powInv πinv p.1)) →
    ∀ (os : List Bool), os.length = ts.length → ∀ (f : CState m),
      (∀ x, (evalQGates (buildK gsOf ts) (inputK ts.length f)).amp (withPrefix os ts.length x) =
        (encode (ctrlState (branchState πinv ts os f) zeroC
          (branchState πinv ts os f).hadamards)).amp x) ∧
      (evalQGates (buildK gsOf ts) (inputK ts.length f)).hadamards =
        (branchState πinv ts os f).hadamards
  | [], _, os, hl, f => by
    have : os = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    exact ⟨fun x => rfl, rfl⟩
  | t :: ts, hU, os, hl, f => by
    cases os with
    | nil => simp at hl
    | cons o os =>
      have hl' : os.length = ts.length := by simpa using hl
      have hUt := hU t (List.mem_cons_self ..)
      have hUs : ∀ p ∈ ts, ImplementsCtrl (gsOf p.1) (powInv πinv p.1) :=
        fun p hp => hU p (List.mem_cons_of_mem _ hp)
      let g0 := testStep πinv t.1 t.2 false f
      let g1 := testStep πinv t.1 t.2 true f
      have hg1 : g1.hadamards = g0.hadamards := testStep_hadamards πinv t.1 t.2 true f
      have s1 : evalQGates ((testGates gsOf t).map (liftN (ts.length + 1)))
          (inputK (ts.length + 1) f) =
          padState (ts.length + 1) (encode (ctrlState g0 g1 g0.hadamards)) := by
        unfold inputK
        rw [evalQGates_liftN, testGates_eval t hUt]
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
      have ih0 := buildK_amp gsOf πinv ts hUs os hl' g0
      have ih1 := buildK_amp gsOf πinv ts hUs os hl' g1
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

theorem weight_encode_ctrl_zero {m : Nat} (g : CState m) (h : Nat) :
    sumOver (m + 1 + 1) (fun x => ((encode (ctrlState g zeroC h)).amp x).natAbs ^ 2) =
      cNormSqState g := by
  have e := stateNormSq_encode (ctrlState g zeroC h)
  unfold stateNormSq at e
  rw [e, cNormSqState_ctrl]
  have hz : cNormSqState (zeroC : CState m) = 0 := by
    unfold cNormSqState; exact sumOver_zero
  rw [hz, Nat.add_zero]

/-- `KitaevCompositionOpen` holds for the concrete builder `buildK` (CLOSED). -/
theorem kitaev_composition {m : Nat} (gsOf : Nat → List (QGate (m + 1)))
    (πinv : Bits m → Bits m) (ts : List (Nat × Bool))
    (hU : ∀ p ∈ ts, ImplementsCtrl (gsOf p.1) (powInv πinv p.1)) :
    KitaevCompositionOpen πinv ts (m + 1 + 1 + ts.length) (buildK gsOf ts) (inputK ts.length)
      (branchWeightK ts.length) := by
  intro os hl f
  unfold branchWeightK
  rw [← weight_encode_ctrl_zero (branchState πinv ts os f) (branchState πinv ts os f).hadamards]
  apply sumOver_congr
  intro x
  rw [(buildK_amp gsOf πinv ts hU os hl f).1 x]

/-- The total Hadamard count of the composed circuit is that of every branch state, so
    `branchWeightK os / 2^hadamards` is the probability of outcome `os`. -/
theorem buildK_hadamards {m : Nat} (gsOf : Nat → List (QGate (m + 1)))
    (πinv : Bits m → Bits m) (ts : List (Nat × Bool))
    (hU : ∀ p ∈ ts, ImplementsCtrl (gsOf p.1) (powInv πinv p.1)) (os : List Bool)
    (hl : os.length = ts.length) (f : CState m) :
    (evalQGates (buildK gsOf ts) (inputK ts.length f)).hadamards =
      (branchState πinv ts os f).hadamards :=
  (buildK_amp gsOf πinv ts hU os hl f).2

end Kitaev
end PvsBQP
