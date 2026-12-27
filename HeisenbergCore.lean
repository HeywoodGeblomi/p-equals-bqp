import SymSubspaceCore

/-!
# Heisenberg-Picture Sparse Pauli Propagation (`HeisenbergCore`)

This module develops exact integer **Heisenberg-picture sparse Pauli propagation** for arbitrary
quantum circuits in `PvsBQP.QuantumCircuit` over the universal gate set `{X, CNOT, Toffoli, H}`.

## Main definitions and results
1. **Exact commuting-Toffoli detection & zero-split backward propagation:**
   - `toffoliCommutesPauli a b t p`: exact predicate `!p.x a && !p.x b && !p.z t`, under which
     `Toffoli(a, b, t)` commutes identically with Pauli `p` (`pauliExp_toffoli_of_commutes`).
   - `isActiveToffoli g obs`: detects whether `g` is a non-degenerate `Toffoli(a, b, t)` (`a ≠ b`)
     that fails to commute with at least one Pauli term in `obs`.
   - `heisenbergStep`, `heisenbergProp`, `heisenbergActiveSplits`: backward-propagates `Z_out`
     through `c.gates` with **0 splitting** on all Clifford gates (`X`, `CNOT`, `H`), all
     degenerate Toffolis (`a = b`), and all commuting Toffolis (`toffoliCommutesPauli = true`),
     paying a `4×` term split and `2×` dyadic scale increment **only** on active non-commuting
     Toffolis along the backward trajectory.
2. **Exact expectation-value invariance, sparsity & magnitude bounds, and BQP equivalence:**
   - `obsExp_heisenbergStep`, `obsExp_heisenbergProp`
   - `heisenbergProp_length_le`, `heisenbergProp_L1_le`, `heisenbergProp_coeff_le`,
     `heisenbergActiveSplits_le_toffoliCount`
   - `heisenbergSimExp`, `heisenbergSimAccept`, `heisenbergSimExp_eq`
   - `heisenbergSimAccept_iff_accepts`, `heisenbergSimAccept_of_accepts`,
     `heisenbergSimAccept_false_of_rejects`.
3. **Exact commuting-Toffoli pruning & fixed-stride mask-only tracker:**
   - `heisenbergPrune`: strips every commuting Toffoli (and replaces `a = b` Toffolis with
     `CNOT a t`), preserving `ancillas`, `output`, `hCount`, exact `acceptWeight`, and
     `DecidesQuantum`, while reducing `toffoliCount` to `heisenbergActiveSplits c`.
   - `PauliMask`, `toffoliDelta4`, `heisenbergMaskPrune`: sign-free, weight-free, fixed-stride
     `4×` mask-only pruning tracker proved identical to `heisenbergPrune`
     (`heisenbergMaskPrune_eq_heisenbergPrune`), ready for P-uniform `BitArrayRM` execution in
     `HeisenbergUniform`.
-/

namespace PvsBQP
namespace HeisenbergCore

open PvsBQP
open PvsBQP.CliffordUniform

/-! ## 1. Commuting Toffoli Detection & Zero-Split Single-Gate Identities -/

/-- Exact commutation predicate for `Toffoli(a, b, t)` and Pauli operator `p`:
    `Toffoli(a, b, t)` commutes with `p` whenever `p` has no `X` on either control
    and no `Z` on the target. -/
def toffoliCommutesPauli {m : Nat} (a b t : Fin m) (p : Pauli m) : Bool :=
  !p.x a && !p.x b && !p.z t

theorem toffoliCommutesPauli_iff {m : Nat} (a b t : Fin m) (p : Pauli m) :
    toffoliCommutesPauli a b t p = true ↔
      p.x a = false ∧ p.x b = false ∧ p.z t = false := by
  unfold toffoliCommutesPauli
  cases p.x a <;> cases p.x b <;> cases p.z t <;> simp

/-- Exact zero-split Heisenberg identity for a commuting `Toffoli(a, b, t)` (`a ≠ b`). -/
theorem pauliExp_toffoli_of_commutes {m : Nat} (a b t : Fin m)
    (ha : a ≠ t) (hb : b ≠ t) (hab : a ≠ b) (p : Pauli m)
    (hcomm : toffoliCommutesPauli a b t p = true) (f : Bits m → Int) :
    pauliExp p (gateAmp (.toffoli a b t ha hb) f) = pauliExp p f := by
  obtain ⟨hxa, hxb, hzt⟩ := (toffoliCommutesPauli_iff a b t p).mp hcomm
  have hbr := pauliExp_conjGateBranch (.toffoli a b t ha hb) p f
  simp only [gateScaleT, gateScaleH, conjGateBranch, hab, ↓reduceIte,
    hxa, hxb, hzt, toffoliDelta, List.map_cons, List.map_nil, obsExp, Int.one_mul, Int.add_zero] at hbr
  have hp : (applyToffoliDelta a b t p (2, false, false, false)).2 = p := by
    cases p with
    | mk px pz ps =>
      simp only [applyToffoliDelta, Bool.xor_false]
      congr 1
      · funext i; by_cases hi : i = t <;> simp [hi]
      · funext i
        by_cases hia : i = a
        · simp [hia]
        · by_cases hib : i = b <;> simp [hia, hib, hab.symm]
  rw [hp] at hbr
  change 2 * pauliExp p (gateAmp (.toffoli a b t ha hb) f) = 2 * pauliExp p f at hbr
  omega

/-- Exact zero-split Heisenberg identity for a degenerate `Toffoli(a, a, t)` (= `CNOT(a, t)`). -/
theorem pauliExp_toffoli_eq_cnot {m : Nat} (a t : Fin m)
    (ha : a ≠ t) (hb : a ≠ t) (p : Pauli m) (f : Bits m → Int) :
    pauliExp p (gateAmp (.toffoli a a t ha hb) f) = pauliExp (conjGate (.cnot a t ha) p) f := by
  have hbr := pauliExp_conjGateBranch (.toffoli a a t ha hb) p f
  simp only [gateScaleT, gateScaleH, conjGateBranch, ↓reduceIte, obsExp, Int.one_mul, Int.add_zero] at hbr
  omega

/-- Exact zero-split conjugation of a single Pauli through a non-splitting gate. -/
def heisenbergCliffordStep {m : Nat} (g : QGate m) (p : Pauli m) : Pauli m :=
  match g with
  | .x t => conjGate (.x t) p
  | .cnot c t h => conjGate (.cnot c t h) p
  | .h t => conjGate (.h t) p
  | .toffoli a b t ha _ =>
    if a = b then conjGate (.cnot a t ha) p else p

/-- Whether gate `g` is a non-degenerate `Toffoli(a, b, t)` that fails to commute with
    at least one Pauli term in `obs`. -/
def isActiveToffoli {m : Nat} (g : QGate m) (obs : PauliObs m) : Bool :=
  match g with
  | .toffoli a b t _ _ =>
    !decide (a = b) && obs.any (fun term => !toffoliCommutesPauli a b t term.2)
  | _ => false

/-- Single-gate sparse Heisenberg propagation step returning `(updatedObs, splitInc)`
    with `splitInc ∈ {0, 1}`. -/
def heisenbergStep {m : Nat} (g : QGate m) (obs : PauliObs m) : PauliObs m × Nat :=
  if isActiveToffoli g obs then
    (conjObsGate g obs, 1)
  else
    (obs.map (fun term => (term.1, heisenbergCliffordStep g term.2)), 0)

/-- Multi-gate backward sparse Heisenberg propagation returning `(finalObs, activeSplits)`. -/
def heisenbergProp {m : Nat} : List (QGate m) → PauliObs m → PauliObs m × Nat
  | [], obs => (obs, 0)
  | g :: rest, obs =>
    let (obs1, s1) := heisenbergProp rest obs
    let (obs2, s2) := heisenbergStep g obs1
    (obs2, s1 + s2)

/-- Exact count of active (non-commuting) Toffoli splits along the backward Heisenberg
    propagation of `Z_{c.output}` through `c.gates`. -/
def heisenbergActiveSplits {n : Nat} (c : QuantumCircuit n) : Nat :=
  (heisenbergProp c.gates [(1, pauliZ c.output)]).2

/-! ## 2. Exact Heisenberg Expectation-Value Invariance -/

private theorem obsExp_map_cliffordStep {m : Nat} (g : QGate m) (obs : PauliObs m)
    (hina : isActiveToffoli g obs = false) (f : Bits m → Int) :
    obsExp obs (gateAmp g f) =
      gateScaleH g * obsExp (obs.map (fun term => (term.1, heisenbergCliffordStep g term.2))) f := by
  induction obs with
  | nil => simp [obsExp]
  | cons term rest ih =>
    rcases term with ⟨w, p⟩
    have hina_rest : isActiveToffoli g rest = false := by
      cases g with
      | x _ | cnot _ _ _ | h _ => rfl
      | toffoli a b t ha hb =>
        simp only [isActiveToffoli, List.any_cons, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hina ⊢
        rcases hina with h1 | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
    simp only [List.map_cons, obsExp]
    rw [ih hina_rest]
    have hterm : pauliExp p (gateAmp g f) = gateScaleH g * pauliExp (heisenbergCliffordStep g p) f := by
      cases g with
      | x t =>
        have h := pauliExp_conjGateBranch (.x t) p f
        simp only [gateScaleT, gateScaleH, conjGateBranch, obsExp, Int.one_mul, Int.add_zero] at h
        simpa [heisenbergCliffordStep, gateScaleH] using h
      | cnot c t hct =>
        have h := pauliExp_conjGateBranch (.cnot c t hct) p f
        simp only [gateScaleT, gateScaleH, conjGateBranch, obsExp, Int.one_mul, Int.add_zero] at h
        simpa [heisenbergCliffordStep, gateScaleH] using h
      | h t =>
        have h := pauliExp_conjGateBranch (.h t) p f
        simp only [gateScaleT, gateScaleH, conjGateBranch, obsExp, Int.one_mul, Int.add_zero] at h
        simpa [heisenbergCliffordStep, gateScaleH] using h
      | toffoli a b t ha hb =>
        simp only [gateScaleH, Int.one_mul, heisenbergCliffordStep]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          exact pauliExp_toffoli_eq_cnot a t ha hb p f
        · simp only [hab, ↓reduceIte]
          simp only [isActiveToffoli, hab, decide_false, Bool.not_false, Bool.true_and,
            List.any_cons, Bool.or_eq_false_iff, Bool.not_eq_false'] at hina
          exact pauliExp_toffoli_of_commutes a b t ha hb hab p hina.1 f
    rw [hterm]
    grind

/-- **Single-gate exact sparse Heisenberg expectation identity.** -/
theorem obsExp_heisenbergStep {m : Nat} (g : QGate m) (obs : PauliObs m) (f : Bits m → Int) :
    ((2 ^ (heisenbergStep g obs).2 : Nat) : Int) * obsExp obs (gateAmp g f) =
    gateScaleH g * obsExp (heisenbergStep g obs).1 f := by
  unfold heisenbergStep
  cases hact : isActiveToffoli g obs with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_zero]
    change (1 : Int) * _ = _
    rw [Int.one_mul]
    exact obsExp_map_cliffordStep g obs hact f
  | true =>
    simp only [↓reduceIte, Nat.pow_one]
    cases g with
    | x _ | cnot _ _ _ | h _ => simp [isActiveToffoli] at hact
    | toffoli a b t ha hb =>
      have h := obsExp_conjObsGate (.toffoli a b t ha hb) obs f
      simpa [gateScaleT, gateScaleH] using h

/-- **Multi-gate exact sparse Heisenberg expectation identity.** -/
theorem obsExp_heisenbergProp {m : Nat} (gs : List (QGate m)) (obs : PauliObs m) (st : QState m) :
    ((2 ^ (heisenbergProp gs obs).2 : Nat) : Int) * obsExp obs (evalQGates gs st).amp =
    ((2 ^ hCount gs : Nat) : Int) * obsExp (heisenbergProp gs obs).1 st.amp := by
  induction gs generalizing st with
  | nil =>
    simp [heisenbergProp, evalQGates, hCount]
  | cons g rest ih =>
    simp only [evalQGates, List.foldl_cons, heisenbergProp]
    have hih := ih (applyQGate g st)
    rw [applyQGate_amp_eq] at hih
    have hstep := obsExp_heisenbergStep g (heisenbergProp rest obs).1 st.amp
    have hpow : ((2 ^ ((heisenbergProp rest obs).2 + (heisenbergStep g (heisenbergProp rest obs).1).2) : Nat) : Int) =
        ((2 ^ (heisenbergStep g (heisenbergProp rest obs).1).2 : Nat) : Int) *
        ((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) := by
      rw [Nat.pow_add, Int.natCast_mul, Int.mul_comm]
    rw [hpow]
    cases g with
    | x t =>
      simp only [hCount, gateScaleH, Int.one_mul] at hstep ⊢
      calc ((2 ^ (heisenbergStep (.x t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
              ((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
              obsExp obs (evalQGates rest (applyQGate (.x t) st)).amp
          = ((2 ^ (heisenbergStep (.x t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
              (((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
                obsExp obs (evalQGates rest (applyQGate (.x t) st)).amp) := by grind
        _ = ((2 ^ (heisenbergStep (.x t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
              (((2 ^ hCount rest : Nat) : Int) *
                obsExp (heisenbergProp rest obs).1 (gateAmp (.x t) st.amp)) := by rw [hih]
        _ = ((2 ^ hCount rest : Nat) : Int) *
              (((2 ^ (heisenbergStep (.x t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                obsExp (heisenbergProp rest obs).1 (gateAmp (.x t) st.amp)) := by grind
        _ = ((2 ^ hCount rest : Nat) : Int) *
              obsExp (heisenbergStep (.x t) (heisenbergProp rest obs).1).1 st.amp := by rw [hstep]
    | cnot c t hct =>
      simp only [hCount, gateScaleH, Int.one_mul] at hstep ⊢
      calc ((2 ^ (heisenbergStep (.cnot c t hct) (heisenbergProp rest obs).1).2 : Nat) : Int) *
              ((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
              obsExp obs (evalQGates rest (applyQGate (.cnot c t hct) st)).amp
          = ((2 ^ (heisenbergStep (.cnot c t hct) (heisenbergProp rest obs).1).2 : Nat) : Int) *
              (((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
                obsExp obs (evalQGates rest (applyQGate (.cnot c t hct) st)).amp) := by grind
        _ = ((2 ^ (heisenbergStep (.cnot c t hct) (heisenbergProp rest obs).1).2 : Nat) : Int) *
              (((2 ^ hCount rest : Nat) : Int) *
                obsExp (heisenbergProp rest obs).1 (gateAmp (.cnot c t hct) st.amp)) := by rw [hih]
        _ = ((2 ^ hCount rest : Nat) : Int) *
              (((2 ^ (heisenbergStep (.cnot c t hct) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                obsExp (heisenbergProp rest obs).1 (gateAmp (.cnot c t hct) st.amp)) := by grind
        _ = ((2 ^ hCount rest : Nat) : Int) *
              obsExp (heisenbergStep (.cnot c t hct) (heisenbergProp rest obs).1).1 st.amp := by rw [hstep]
    | toffoli a b t ha hb =>
      simp only [hCount, gateScaleH, Int.one_mul] at hstep ⊢
      calc ((2 ^ (heisenbergStep (.toffoli a b t ha hb) (heisenbergProp rest obs).1).2 : Nat) : Int) *
              ((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
              obsExp obs (evalQGates rest (applyQGate (.toffoli a b t ha hb) st)).amp
          = ((2 ^ (heisenbergStep (.toffoli a b t ha hb) (heisenbergProp rest obs).1).2 : Nat) : Int) *
              (((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
                obsExp obs (evalQGates rest (applyQGate (.toffoli a b t ha hb) st)).amp) := by grind
        _ = ((2 ^ (heisenbergStep (.toffoli a b t ha hb) (heisenbergProp rest obs).1).2 : Nat) : Int) *
              (((2 ^ hCount rest : Nat) : Int) *
                obsExp (heisenbergProp rest obs).1 (gateAmp (.toffoli a b t ha hb) st.amp)) := by rw [hih]
        _ = ((2 ^ hCount rest : Nat) : Int) *
              (((2 ^ (heisenbergStep (.toffoli a b t ha hb) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                obsExp (heisenbergProp rest obs).1 (gateAmp (.toffoli a b t ha hb) st.amp)) := by grind
        _ = ((2 ^ hCount rest : Nat) : Int) *
              obsExp (heisenbergStep (.toffoli a b t ha hb) (heisenbergProp rest obs).1).1 st.amp := by rw [hstep]
    | h t =>
      simp only [hCount, Nat.pow_succ, Int.natCast_mul, gateScaleH] at hstep ⊢
      calc ((2 ^ (heisenbergStep (.h t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
              ((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
              obsExp obs (evalQGates rest (applyQGate (.h t) st)).amp
          = ((2 ^ (heisenbergStep (.h t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
              (((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
                obsExp obs (evalQGates rest (applyQGate (.h t) st)).amp) := by grind
        _ = ((2 ^ (heisenbergStep (.h t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
              (((2 ^ hCount rest : Nat) : Int) *
                obsExp (heisenbergProp rest obs).1 (gateAmp (.h t) st.amp)) := by rw [hih]
        _ = ((2 ^ hCount rest : Nat) : Int) *
              (((2 ^ (heisenbergStep (.h t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                obsExp (heisenbergProp rest obs).1 (gateAmp (.h t) st.amp)) := by grind
        _ = ((2 ^ hCount rest : Nat) : Int) *
              (2 * obsExp (heisenbergStep (.h t) (heisenbergProp rest obs).1).1 st.amp) := by rw [hstep]
        _ = (((2 ^ hCount rest : Nat) : Int) * 2) *
              obsExp (heisenbergStep (.h t) (heisenbergProp rest obs).1).1 st.amp := by grind

/-! ## 3. Sparsity, L1-Norm, Coefficient Magnitude & Split-Count Bounds -/

theorem heisenbergStep_length_le {m : Nat} (g : QGate m) (obs : PauliObs m) :
    (heisenbergStep g obs).1.length ≤ obs.length * 4 ^ (heisenbergStep g obs).2 := by
  unfold heisenbergStep
  cases hact : isActiveToffoli g obs with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, Nat.pow_zero, Nat.mul_one]
    exact Nat.le_refl _
  | true =>
    simp only [↓reduceIte, Nat.pow_one]
    have h := conjObsGate_length_le g obs
    cases g with
    | x _ | cnot _ _ _ | h _ => simp [isActiveToffoli] at hact
    | toffoli a b t ha hb =>
      simpa [gateBranchFactor, Nat.mul_comm] using h

/-- **Exact sparsity bound**: the number of propagated Pauli terms is at most `|obs| · 4^s`
    where `s` is the active split count. -/
theorem heisenbergProp_length_le {m : Nat} (gs : List (QGate m)) (obs : PauliObs m) :
    (heisenbergProp gs obs).1.length ≤ obs.length * 4 ^ (heisenbergProp gs obs).2 := by
  induction gs with
  | nil => simp [heisenbergProp]
  | cons g rest ih =>
    simp only [heisenbergProp]
    have hstep := heisenbergStep_length_le g (heisenbergProp rest obs).1
    calc (heisenbergStep g (heisenbergProp rest obs).1).1.length
        ≤ (heisenbergProp rest obs).1.length *
            4 ^ (heisenbergStep g (heisenbergProp rest obs).1).2 := hstep
      _ ≤ (obs.length * 4 ^ (heisenbergProp rest obs).2) *
            4 ^ (heisenbergStep g (heisenbergProp rest obs).1).2 :=
          Nat.mul_le_mul_right _ ih
      _ = obs.length * 4 ^ ((heisenbergProp rest obs).2 +
            (heisenbergStep g (heisenbergProp rest obs).1).2) := by
          rw [Nat.pow_add, Nat.mul_assoc]

theorem heisenbergStep_L1_le {m : Nat} (g : QGate m) (obs : PauliObs m) :
    obsL1 (heisenbergStep g obs).1 ≤ obsL1 obs * 4 ^ (heisenbergStep g obs).2 := by
  unfold heisenbergStep
  cases hact : isActiveToffoli g obs with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
    have hmap : ∀ (l : PauliObs m),
        obsL1 (l.map (fun term => (term.1, heisenbergCliffordStep g term.2))) = obsL1 l := by
      intro l
      induction l with
      | nil => rfl
      | cons term r ih =>
        rcases term with ⟨w, p⟩
        simp [obsL1, ih]
    rw [hmap]
    exact Nat.le_refl _
  | true =>
    simp only [↓reduceIte, Nat.pow_one]
    have h := conjObsGate_L1_le g obs
    cases g with
    | x _ | cnot _ _ _ | h _ => simp [isActiveToffoli] at hact
    | toffoli a b t ha hb =>
      simpa [gateBranchFactor, Nat.mul_comm] using h

/-- **Exact L1 coefficient bound**: the sum of absolute weights is at most `obsL1 obs · 4^s`. -/
theorem heisenbergProp_L1_le {m : Nat} (gs : List (QGate m)) (obs : PauliObs m) :
    obsL1 (heisenbergProp gs obs).1 ≤ obsL1 obs * 4 ^ (heisenbergProp gs obs).2 := by
  induction gs with
  | nil => simp [heisenbergProp]
  | cons g rest ih =>
    simp only [heisenbergProp]
    have hstep := heisenbergStep_L1_le g (heisenbergProp rest obs).1
    calc obsL1 (heisenbergStep g (heisenbergProp rest obs).1).1
        ≤ obsL1 (heisenbergProp rest obs).1 *
            4 ^ (heisenbergStep g (heisenbergProp rest obs).1).2 := hstep
      _ ≤ (obsL1 obs * 4 ^ (heisenbergProp rest obs).2) *
            4 ^ (heisenbergStep g (heisenbergProp rest obs).1).2 :=
          Nat.mul_le_mul_right _ ih
      _ = obsL1 obs * 4 ^ ((heisenbergProp rest obs).2 +
            (heisenbergStep g (heisenbergProp rest obs).1).2) := by
          rw [Nat.pow_add, Nat.mul_assoc]

/-- **Per-term coefficient magnitude bound**: every term `(w, p)` in `heisenbergProp gs [(1, p0)]`
    has `|w| ≤ 4^s`. -/
theorem heisenbergProp_coeff_le {m : Nat} (gs : List (QGate m)) (p0 : Pauli m)
    {w : Int} {p : Pauli m} (hmem : (w, p) ∈ (heisenbergProp gs [(1, p0)]).1) :
    w.natAbs ≤ 4 ^ (heisenbergProp gs [(1, p0)]).2 := by
  have hle_L1 : ∀ (l : PauliObs m), (w, p) ∈ l → w.natAbs ≤ obsL1 l := by
    intro l hm
    induction l with
    | nil => cases hm
    | cons hd tl ih =>
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · simp only [obsL1]; omega
      · have := ih hm; simp only [obsL1]; omega
  have h1 := hle_L1 _ hmem
  have h2 := heisenbergProp_L1_le gs [(1, p0)]
  simp only [obsL1, Int.natAbs_one, Nat.add_zero, Nat.one_mul] at h2
  exact Nat.le_trans h1 h2

/-- Active Heisenberg splits never exceed the raw Toffoli count. -/
theorem heisenbergActiveSplits_le_toffoliCount {n : Nat} (c : QuantumCircuit n) :
    heisenbergActiveSplits c ≤ toffoliCount c.gates := by
  unfold heisenbergActiveSplits
  suffices h : ∀ (gs : List (QGate (n + c.ancillas))) (obs : PauliObs (n + c.ancillas)),
      (heisenbergProp gs obs).2 ≤ toffoliCount gs from h c.gates _
  intro gs obs
  induction gs with
  | nil => simp [heisenbergProp, toffoliCount]
  | cons g rest ih =>
    simp only [heisenbergProp]
    cases g with
    | x _ | cnot _ _ _ | h _ =>
      simp only [heisenbergStep, isActiveToffoli, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, toffoliCount]
      exact ih
    | toffoli a b t ha hb =>
      simp only [toffoliCount]
      have hs : (heisenbergStep (.toffoli a b t ha hb) (heisenbergProp rest obs).1).2 ≤ 1 := by
        unfold heisenbergStep
        cases isActiveToffoli (.toffoli a b t ha hb) (heisenbergProp rest obs).1 <;> simp
      omega

/-! ## 4. Exact Heisenberg Simulator & BQP Decision Equivalence -/

/-- Scaled sparse Heisenberg expectation `2^s · ⟨x, 0^a | U† Z_out U | x, 0^a⟩ / 2^h`. -/
def heisenbergSimExp {n : Nat} (c : QuantumCircuit n) (x : Bits n) : Int :=
  evalObsBasis (heisenbergProp c.gates [(1, pauliZ c.output)]).1 (x.padZeros c.ancillas)

/-- Exact BQP decision predicate from sparse Heisenberg Pauli propagation. -/
def heisenbergSimAccept {n : Nat} (c : QuantumCircuit n) (x : Bits n) : Bool :=
  decide (3 * heisenbergSimExp c x ≤ -((2 ^ heisenbergActiveSplits c : Nat) : Int))

/-- **Exact acceptance-weight identity** connecting `heisenbergSimExp c x` to
    `acceptWeight (runQuantum c x) c.output`. -/
theorem heisenbergSimExp_eq {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    ((2 ^ hCount c.gates : Nat) : Int) * heisenbergSimExp c x =
    ((2 ^ heisenbergActiveSplits c : Nat) : Int) *
      (((2 ^ hCount c.gates : Nat) : Int) - 2 * (acceptWeight (runQuantum c x) c.output : Int)) := by
  unfold heisenbergSimExp heisenbergActiveSplits
  rw [evalObsBasis_eq_obsExp]
  have h := obsExp_heisenbergProp c.gates [(1, pauliZ c.output)] (basisState (x.padZeros c.ancillas))
  simp only [obsExp, Int.one_mul, Int.add_zero] at h
  change ((2 ^ (heisenbergProp c.gates [(1, pauliZ c.output)]).2 : Nat) : Int) *
        pauliExp (pauliZ c.output) (runQuantum c x).amp =
      ((2 ^ hCount c.gates : Nat) : Int) *
        obsExp (heisenbergProp c.gates [(1, pauliZ c.output)]).1 (basisState (x.padZeros c.ancillas)).amp at h
  rw [pauliExp_pauliZ, stateNormSq_runQuantum, runQuantum_hadamards_eq_hCount] at h
  exact h.symm

/-- **Unconditional exact BQP acceptance equivalence**: holds for EVERY `QuantumCircuit n`. -/
theorem heisenbergSimAccept_iff_accepts {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    heisenbergSimAccept c x = true ↔ accepts (runQuantum c x) c.output := by
  unfold heisenbergSimAccept accepts
  rw [decide_eq_true_iff, runQuantum_hadamards_eq_hCount]
  have hEq := heisenbergSimExp_eq c x
  have h2h : (0 : Int) < ((2 ^ hCount c.gates : Nat) : Int) := by
    have := Nat.two_pow_pos (hCount c.gates); omega
  have h2s : (0 : Int) < ((2 ^ heisenbergActiveSplits c : Nat) : Int) := by
    have := Nat.two_pow_pos (heisenbergActiveSplits c); omega
  constructor
  · intro hle
    have hmul : ((2 ^ hCount c.gates : Nat) : Int) * (3 * heisenbergSimExp c x) ≤
        ((2 ^ hCount c.gates : Nat) : Int) * (-((2 ^ heisenbergActiveSplits c : Nat) : Int)) :=
      Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt h2h)
    have h1 : 3 * (((2 ^ hCount c.gates : Nat) : Int) * heisenbergSimExp c x) ≤
        -(((2 ^ hCount c.gates : Nat) : Int) * ((2 ^ heisenbergActiveSplits c : Nat) : Int)) := by
      grind
    rw [hEq] at h1
    have h2 : ((2 ^ heisenbergActiveSplits c : Nat) : Int) *
        (3 * (((2 ^ hCount c.gates : Nat) : Int) - 2 * (acceptWeight (runQuantum c x) c.output : Int))) ≤
        ((2 ^ heisenbergActiveSplits c : Nat) : Int) * (-((2 ^ hCount c.gates : Nat) : Int)) := by
      grind
    have h3 : 3 * (((2 ^ hCount c.gates : Nat) : Int) - 2 * (acceptWeight (runQuantum c x) c.output : Int)) ≤
        -((2 ^ hCount c.gates : Nat) : Int) :=
      Int.le_of_mul_le_mul_left h2 h2s
    omega
  · intro hacc
    have h3 : 3 * (((2 ^ hCount c.gates : Nat) : Int) - 2 * (acceptWeight (runQuantum c x) c.output : Int)) ≤
        -((2 ^ hCount c.gates : Nat) : Int) := by
      omega
    have h2 : ((2 ^ heisenbergActiveSplits c : Nat) : Int) *
        (3 * (((2 ^ hCount c.gates : Nat) : Int) - 2 * (acceptWeight (runQuantum c x) c.output : Int))) ≤
        ((2 ^ heisenbergActiveSplits c : Nat) : Int) * (-((2 ^ hCount c.gates : Nat) : Int)) :=
      Int.mul_le_mul_of_nonneg_left h3 (Int.le_of_lt h2s)
    have h1 : 3 * (((2 ^ heisenbergActiveSplits c : Nat) : Int) *
        (((2 ^ hCount c.gates : Nat) : Int) - 2 * (acceptWeight (runQuantum c x) c.output : Int))) ≤
        -(((2 ^ hCount c.gates : Nat) : Int) * ((2 ^ heisenbergActiveSplits c : Nat) : Int)) := by
      grind
    rw [← hEq] at h1
    have hmul : ((2 ^ hCount c.gates : Nat) : Int) * (3 * heisenbergSimExp c x) ≤
        ((2 ^ hCount c.gates : Nat) : Int) * (-((2 ^ heisenbergActiveSplits c : Nat) : Int)) := by
      grind
    exact Int.le_of_mul_le_mul_left hmul h2h

theorem heisenbergSimAccept_of_accepts {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (hacc : accepts (runQuantum c x) c.output) :
    heisenbergSimAccept c x = true :=
  (heisenbergSimAccept_iff_accepts c x).mpr hacc

theorem heisenbergSimAccept_false_of_rejects {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (hrej : rejects (runQuantum c x) c.output) :
    heisenbergSimAccept c x = false := by
  cases h : heisenbergSimAccept c x with
  | false => rfl
  | true =>
    have hacc := (heisenbergSimAccept_iff_accepts c x).mp h
    unfold accepts at hacc
    unfold rejects at hrej
    have hpos := Nat.two_pow_pos (runQuantum c x).hadamards
    omega

/-! ## 5. Exact Commuting-Toffoli Pruning (`heisenbergPrune`) -/

/-- Backward pruning pass that drops every commuting `Toffoli(a, b, t)` (`a ≠ b`) and
    replaces degenerate `Toffoli(a, a, t)` with `CNOT(a, t)`, while tracking the exact
    sparse Heisenberg observable. -/
def heisenbergPruneAux {m : Nat} : List (QGate m) → PauliObs m → List (QGate m) × PauliObs m × Nat
  | [], obs => ([], obs, 0)
  | g :: rest, obs =>
    let (gs', obs1, s1) := heisenbergPruneAux rest obs
    let (obs2, s2) := heisenbergStep g obs1
    match g with
    | .toffoli a b t ha _ =>
      if a = b then
        (.cnot a t ha :: gs', obs2, s1 + s2)
      else if isActiveToffoli g obs1 then
        (g :: gs', obs2, s1 + s2)
      else
        (gs', obs2, s1 + s2)
    | _ => (g :: gs', obs2, s1 + s2)

theorem heisenbergPruneAux_snd {m : Nat} (gs : List (QGate m)) (obs : PauliObs m) :
    (heisenbergPruneAux gs obs).2 = heisenbergProp gs obs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have h1 : (heisenbergPruneAux rest obs).2.1 = (heisenbergProp rest obs).1 := congrArg Prod.fst ih
    have h2 : (heisenbergPruneAux rest obs).2.2 = (heisenbergProp rest obs).2 := congrArg Prod.snd ih
    cases g with
    | x _ | cnot _ _ _ | h _ =>
      simp only [heisenbergPruneAux, heisenbergProp, h1, h2]
    | toffoli a b t ha hb =>
      simp only [heisenbergPruneAux, heisenbergProp, h1, h2]
      by_cases hab : a = b
      · simp [hab]
      · simp only [hab, ↓reduceIte]
        split <;> rfl

/-- Heisenberg-pruned circuit: identical `ancillas` and `output`, with every commuting
    Toffoli removed and every degenerate `Toffoli(a, a, t)` lowered to `CNOT(a, t)`. -/
def heisenbergPrune {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n where
  ancillas := c.ancillas
  gates := (heisenbergPruneAux c.gates [(1, pauliZ c.output)]).1
  output := c.output

theorem heisenbergPruneAux_gates_le {m : Nat} (gs : List (QGate m)) (obs : PauliObs m) :
    (heisenbergPruneAux gs obs).1.length ≤ gs.length := by
  induction gs with
  | nil => simp [heisenbergPruneAux]
  | cons g rest ih =>
    cases g with
    | x _ | cnot _ _ _ | h _ => simp [heisenbergPruneAux]; omega
    | toffoli a b t ha hb =>
      simp only [heisenbergPruneAux]
      by_cases hab : a = b
      · simp [hab]; omega
      · simp only [hab, ↓reduceIte]
        split <;> (simp; omega)

theorem heisenbergPrune_gates_le {n : Nat} (c : QuantumCircuit n) :
    (heisenbergPrune c).gates.length ≤ c.gates.length :=
  heisenbergPruneAux_gates_le c.gates _

theorem heisenbergPruneAux_hCount {m : Nat} (gs : List (QGate m)) (obs : PauliObs m) :
    hCount (heisenbergPruneAux gs obs).1 = hCount gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | x _ | cnot _ _ _ | h _ => simp [heisenbergPruneAux, hCount, ih]
    | toffoli a b t ha hb =>
      simp only [heisenbergPruneAux]
      by_cases hab : a = b
      · simp [hab, hCount, ih]
      · simp only [hab, ↓reduceIte]
        split <;> simp [hCount, ih]

theorem heisenbergPrune_hCount {n : Nat} (c : QuantumCircuit n) :
    hCount (heisenbergPrune c).gates = hCount c.gates :=
  heisenbergPruneAux_hCount c.gates _

theorem heisenbergPruneAux_toffoliCount {m : Nat} (gs : List (QGate m)) (obs : PauliObs m) :
    toffoliCount (heisenbergPruneAux gs obs).1 = (heisenbergProp gs obs).2 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have h1 : (heisenbergPruneAux rest obs).2.1 = (heisenbergProp rest obs).1 :=
      congrArg Prod.fst (heisenbergPruneAux_snd rest obs)
    cases g with
    | x _ | cnot _ _ _ | h _ =>
      simp only [heisenbergPruneAux, heisenbergProp, h1, toffoliCount, heisenbergStep,
        isActiveToffoli, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih
    | toffoli a b t ha hb =>
      simp only [heisenbergPruneAux, heisenbergProp, h1]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, toffoliCount, heisenbergStep, isActiveToffoli,
          decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih
      · simp only [hab, ↓reduceIte]
        cases hact : isActiveToffoli (.toffoli a b t ha hb) (heisenbergProp rest obs).1 with
        | true =>
          simp only [↓reduceIte, toffoliCount, heisenbergStep, hact]
          omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, heisenbergStep, hact, Nat.add_zero]
          exact ih
/-- **Exact Toffoli-count reduction**: `heisenbergPrune c` has **exactly**
    `heisenbergActiveSplits c` Toffolis remaining. -/
theorem heisenbergPrune_toffoliCount {n : Nat} (c : QuantumCircuit n) :
    toffoliCount (heisenbergPrune c).gates = heisenbergActiveSplits c :=
  heisenbergPruneAux_toffoliCount c.gates _

/-- Exact observable-expectation preservation between `gs` and `(heisenbergPruneAux gs obs).1`. -/
theorem obsExp_heisenbergPruneAux_eq {m : Nat} (gs : List (QGate m)) (obs : PauliObs m) (st : QState m) :
    obsExp obs (evalQGates (heisenbergPruneAux gs obs).1 st).amp =
    obsExp obs (evalQGates gs st).amp := by
  have h2 : ((2 ^ (heisenbergProp gs obs).2 : Nat) : Int) *
      obsExp obs (evalQGates (heisenbergPruneAux gs obs).1 st).amp =
      ((2 ^ hCount gs : Nat) : Int) * obsExp (heisenbergProp gs obs).1 st.amp := by
    induction gs generalizing st with
    | nil => simp [heisenbergPruneAux, heisenbergProp, evalQGates, hCount]
    | cons g rest ih =>
      have hfst : (heisenbergPruneAux rest obs).2.1 = (heisenbergProp rest obs).1 :=
        congrArg Prod.fst (heisenbergPruneAux_snd rest obs)
      have hstep := obsExp_heisenbergStep g (heisenbergProp rest obs).1 st.amp
      have hpow : ((2 ^ ((heisenbergProp rest obs).2 + (heisenbergStep g (heisenbergProp rest obs).1).2) : Nat) : Int) =
          ((2 ^ (heisenbergStep g (heisenbergProp rest obs).1).2 : Nat) : Int) *
          ((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) := by
        rw [Nat.pow_add, Int.natCast_mul, Int.mul_comm]
      cases g with
      | x t =>
        simp only [heisenbergPruneAux, heisenbergProp, hfst, evalQGates, List.foldl_cons, hCount, gateScaleH, Int.one_mul] at hstep hpow ⊢
        rw [hpow]
        have hih := ih (applyQGate (.x t) st)
        rw [applyQGate_amp_eq] at hih
        calc ((2 ^ (heisenbergStep (.x t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                ((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
                obsExp obs (evalQGates (heisenbergPruneAux rest obs).1 (applyQGate (.x t) st)).amp
            = ((2 ^ (heisenbergStep (.x t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                (((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
                  obsExp obs (evalQGates (heisenbergPruneAux rest obs).1 (applyQGate (.x t) st)).amp) := by grind
          _ = ((2 ^ (heisenbergStep (.x t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                (((2 ^ hCount rest : Nat) : Int) *
                  obsExp (heisenbergProp rest obs).1 (gateAmp (.x t) st.amp)) := by rw [hih]
          _ = ((2 ^ hCount rest : Nat) : Int) *
                (((2 ^ (heisenbergStep (.x t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                  obsExp (heisenbergProp rest obs).1 (gateAmp (.x t) st.amp)) := by grind
          _ = ((2 ^ hCount rest : Nat) : Int) *
                obsExp (heisenbergStep (.x t) (heisenbergProp rest obs).1).1 st.amp := by rw [hstep]
      | cnot c t hct =>
        simp only [heisenbergPruneAux, heisenbergProp, hfst, evalQGates, List.foldl_cons, hCount, gateScaleH, Int.one_mul] at hstep hpow ⊢
        rw [hpow]
        have hih := ih (applyQGate (.cnot c t hct) st)
        rw [applyQGate_amp_eq] at hih
        calc ((2 ^ (heisenbergStep (.cnot c t hct) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                ((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
                obsExp obs (evalQGates (heisenbergPruneAux rest obs).1 (applyQGate (.cnot c t hct) st)).amp
            = ((2 ^ (heisenbergStep (.cnot c t hct) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                (((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
                  obsExp obs (evalQGates (heisenbergPruneAux rest obs).1 (applyQGate (.cnot c t hct) st)).amp) := by grind
          _ = ((2 ^ (heisenbergStep (.cnot c t hct) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                (((2 ^ hCount rest : Nat) : Int) *
                  obsExp (heisenbergProp rest obs).1 (gateAmp (.cnot c t hct) st.amp)) := by rw [hih]
          _ = ((2 ^ hCount rest : Nat) : Int) *
                (((2 ^ (heisenbergStep (.cnot c t hct) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                  obsExp (heisenbergProp rest obs).1 (gateAmp (.cnot c t hct) st.amp)) := by grind
          _ = ((2 ^ hCount rest : Nat) : Int) *
                obsExp (heisenbergStep (.cnot c t hct) (heisenbergProp rest obs).1).1 st.amp := by rw [hstep]
      | h t =>
        simp only [heisenbergPruneAux, heisenbergProp, hfst, evalQGates, List.foldl_cons, hCount, Nat.pow_succ, Int.natCast_mul, gateScaleH] at hstep hpow ⊢
        rw [hpow]
        have hih := ih (applyQGate (.h t) st)
        rw [applyQGate_amp_eq] at hih
        calc ((2 ^ (heisenbergStep (.h t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                ((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
                obsExp obs (evalQGates (heisenbergPruneAux rest obs).1 (applyQGate (.h t) st)).amp
            = ((2 ^ (heisenbergStep (.h t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                (((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
                  obsExp obs (evalQGates (heisenbergPruneAux rest obs).1 (applyQGate (.h t) st)).amp) := by grind
          _ = ((2 ^ (heisenbergStep (.h t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                (((2 ^ hCount rest : Nat) : Int) *
                  obsExp (heisenbergProp rest obs).1 (gateAmp (.h t) st.amp)) := by rw [hih]
          _ = ((2 ^ hCount rest : Nat) : Int) *
                (((2 ^ (heisenbergStep (.h t) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                  obsExp (heisenbergProp rest obs).1 (gateAmp (.h t) st.amp)) := by grind
          _ = ((2 ^ hCount rest : Nat) : Int) *
                (2 * obsExp (heisenbergStep (.h t) (heisenbergProp rest obs).1).1 st.amp) := by rw [hstep]
          _ = (((2 ^ hCount rest : Nat) : Int) * 2) *
                obsExp (heisenbergStep (.h t) (heisenbergProp rest obs).1).1 st.amp := by grind
      | toffoli a b t ha hb =>
        simp only [heisenbergPruneAux, heisenbergProp, hfst] at hstep hpow ⊢
        rw [hpow]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, evalQGates, List.foldl_cons, hCount, gateScaleH, Int.one_mul] at hstep ⊢
          have hih := ih (applyQGate (.cnot a t ha) st)
          rw [applyQGate_amp_eq] at hih
          have hga : gateAmp (.cnot a t ha) st.amp = gateAmp (.toffoli a a t ha hb) st.amp := by
            funext bs; simp only [gateAmp, applyQGate, Bool.and_self]
          rw [hga] at hih
          calc ((2 ^ (heisenbergStep (.toffoli a a t ha hb) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                  ((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
                  obsExp obs (evalQGates (heisenbergPruneAux rest obs).1 (applyQGate (.cnot a t ha) st)).amp
              = ((2 ^ (heisenbergStep (.toffoli a a t ha hb) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                  (((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
                    obsExp obs (evalQGates (heisenbergPruneAux rest obs).1 (applyQGate (.cnot a t ha) st)).amp) := by grind
            _ = ((2 ^ (heisenbergStep (.toffoli a a t ha hb) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                  (((2 ^ hCount rest : Nat) : Int) *
                    obsExp (heisenbergProp rest obs).1 (gateAmp (.toffoli a a t ha hb) st.amp)) := by rw [hih]
            _ = ((2 ^ hCount rest : Nat) : Int) *
                  (((2 ^ (heisenbergStep (.toffoli a a t ha hb) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                    obsExp (heisenbergProp rest obs).1 (gateAmp (.toffoli a a t ha hb) st.amp)) := by grind
            _ = ((2 ^ hCount rest : Nat) : Int) *
                  obsExp (heisenbergStep (.toffoli a a t ha hb) (heisenbergProp rest obs).1).1 st.amp := by rw [hstep]
        · simp only [hab, ↓reduceIte]
          cases hact : isActiveToffoli (.toffoli a b t ha hb) (heisenbergProp rest obs).1 with
          | true =>
            simp only [↓reduceIte, evalQGates, List.foldl_cons, hCount, gateScaleH, Int.one_mul] at hstep ⊢
            have hih := ih (applyQGate (.toffoli a b t ha hb) st)
            rw [applyQGate_amp_eq] at hih
            calc ((2 ^ (heisenbergStep (.toffoli a b t ha hb) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                    ((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
                    obsExp obs (evalQGates (heisenbergPruneAux rest obs).1 (applyQGate (.toffoli a b t ha hb) st)).amp
                = ((2 ^ (heisenbergStep (.toffoli a b t ha hb) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                    (((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) *
                      obsExp obs (evalQGates (heisenbergPruneAux rest obs).1 (applyQGate (.toffoli a b t ha hb) st)).amp) := by grind
              _ = ((2 ^ (heisenbergStep (.toffoli a b t ha hb) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                    (((2 ^ hCount rest : Nat) : Int) *
                      obsExp (heisenbergProp rest obs).1 (gateAmp (.toffoli a b t ha hb) st.amp)) := by rw [hih]
              _ = ((2 ^ hCount rest : Nat) : Int) *
                    (((2 ^ (heisenbergStep (.toffoli a b t ha hb) (heisenbergProp rest obs).1).2 : Nat) : Int) *
                      obsExp (heisenbergProp rest obs).1 (gateAmp (.toffoli a b t ha hb) st.amp)) := by grind
              _ = ((2 ^ hCount rest : Nat) : Int) *
                    obsExp (heisenbergStep (.toffoli a b t ha hb) (heisenbergProp rest obs).1).1 st.amp := by rw [hstep]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hCount]
            have hstep_eq : heisenbergStep (.toffoli a b t ha hb) (heisenbergProp rest obs).1 =
                ((heisenbergProp rest obs).1, 0) := by
              unfold heisenbergStep
              simp only [hact, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
              have hmap : ∀ (l : PauliObs m),
                  l.map (fun term => (term.1, heisenbergCliffordStep (.toffoli a b t ha hb) term.2)) = l := by
                intro l
                induction l with
                | nil => rfl
                | cons hd tl iht =>
                  rcases hd with ⟨w, p⟩
                  simp [heisenbergCliffordStep, hab]
              exact hmap _
            rw [hstep_eq]
            simp only [Nat.pow_zero]
            have h1 : ((1 : Nat) : Int) * ((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) =
                ((2 ^ (heisenbergProp rest obs).2 : Nat) : Int) := Int.one_mul _
            rw [h1]
            exact ih st
  have h2s : ((2 ^ (heisenbergProp gs obs).2 : Nat) : Int) ≠ 0 := by
    have := Nat.two_pow_pos (heisenbergProp gs obs).2; omega
  have h1 := obsExp_heisenbergProp gs obs st
  exact Int.eq_of_mul_eq_mul_left h2s (h2.trans h1.symm)

theorem heisenbergPrune_acceptWeight_eq {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (heisenbergPrune c) x) (heisenbergPrune c).output =
    acceptWeight (runQuantum c x) c.output := by
  have hobs := obsExp_heisenbergPruneAux_eq c.gates [(1, pauliZ c.output)] (basisState (x.padZeros c.ancillas))
  simp only [obsExp, Int.one_mul, Int.add_zero] at hobs
  have hL : pauliExp (pauliZ (heisenbergPrune c).output) (runQuantum (heisenbergPrune c) x).amp =
      ((2 ^ hCount c.gates : Nat) : Int) -
      2 * (acceptWeight (runQuantum (heisenbergPrune c) x) (heisenbergPrune c).output : Int) := by
    rw [pauliExp_pauliZ, stateNormSq_runQuantum, runQuantum_hadamards_eq_hCount, heisenbergPrune_hCount]
  have hR : pauliExp (pauliZ c.output) (runQuantum c x).amp =
      ((2 ^ hCount c.gates : Nat) : Int) -
      2 * (acceptWeight (runQuantum c x) c.output : Int) := by
    rw [pauliExp_pauliZ, stateNormSq_runQuantum, runQuantum_hadamards_eq_hCount]
  have hobs' : pauliExp (pauliZ (heisenbergPrune c).output) (runQuantum (heisenbergPrune c) x).amp =
      pauliExp (pauliZ c.output) (runQuantum c x).amp := hobs
  rw [hL, hR] at hobs'
  omega

theorem heisenbergPrune_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    accepts (runQuantum (heisenbergPrune c) x) (heisenbergPrune c).output ↔
    accepts (runQuantum c x) c.output := by
  unfold accepts
  rw [heisenbergPrune_acceptWeight_eq, runQuantum_hadamards_eq_hCount,
    runQuantum_hadamards_eq_hCount, heisenbergPrune_hCount]

theorem heisenbergPrune_rejects_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    rejects (runQuantum (heisenbergPrune c) x) (heisenbergPrune c).output ↔
    rejects (runQuantum c x) c.output := by
  unfold rejects
  rw [heisenbergPrune_acceptWeight_eq, runQuantum_hadamards_eq_hCount,
    runQuantum_hadamards_eq_hCount, heisenbergPrune_hCount]

theorem heisenbergPrune_decides {L : Language} {f : QuantumFamily} (hDec : DecidesQuantum f L) :
    DecidesQuantum (fun n => heisenbergPrune (f n)) L := by
  intro x
  constructor
  · intro hL; exact (heisenbergPrune_accepts_iff (f x.length) (Bits.ofList x)).mpr ((hDec x).1 hL)
  · intro hn; exact (heisenbergPrune_rejects_iff (f x.length) (Bits.ofList x)).mpr ((hDec x).2 hn)

/-! ## 6. Fixed-Stride Sign-Free Mask-Only Tracker (`PauliMask`, `toffoliDelta4`, `heisenbergMaskPrune`) -/

/-- Sign-free, weight-free Pauli support mask `(x, z)` on `m` qubits. -/
structure PauliMask (m : Nat) where
  x : Fin m → Bool
  z : Fin m → Bool

/-- Extract the support mask of a `Pauli m`. -/
def pauliToMask {m : Nat} (p : Pauli m) : PauliMask m := ⟨p.x, p.z⟩

/-- Commutation predicate on a support mask. -/
def toffoliCommutesMask {m : Nat} (a b t : Fin m) (mk : PauliMask m) : Bool :=
  !mk.x a && !mk.x b && !mk.z t

/-- Exact fixed-4-entry Toffoli mask delta table:
    for `(false, false, false)` it emits 4 identical copies of `(false, false, false)`,
    and for the other 7 cases it emits the exact 4 `(dxt, dza, dzb)` deltas of `toffoliDelta`. -/
def toffoliDelta4 (xa xb zt : Bool) : List (Bool × Bool × Bool) :=
  match xa, xb, zt with
  | false, false, false =>
      [(false, false, false), (false, false, false),
       (false, false, false), (false, false, false)]
  | false, false, true  =>
      [(false, false, false), (false, true, false),
       (false, false, true),  (false, true, true)]
  | false, true,  false =>
      [(false, false, false), (false, true, false),
       (true, false, false),  (true, true, false)]
  | false, true,  true  =>
      [(false, false, false), (false, true, false),
       (true, false, true),   (true, true, true)]
  | true,  false, false =>
      [(false, false, false), (false, false, true),
       (true, false, false),  (true, false, true)]
  | true,  false, true  =>
      [(false, false, false), (false, false, true),
       (true, true, false),   (true, true, true)]
  | true,  true,  false =>
      [(false, false, false), (false, true, true),
       (true, false, false),  (true, true, true)]
  | true,  true,  true  =>
      [(false, false, false), (false, true, true),
       (true, true, false),   (true, false, true)]

theorem toffoliDelta4_length (xa xb zt : Bool) :
    (toffoliDelta4 xa xb zt).length = 4 := by
  cases xa <;> cases xb <;> cases zt <;> rfl

/-- Apply a `(dxt, dza, dzb)` delta to a `PauliMask m`. -/
def applyMaskDelta {m : Nat} (a b t : Fin m) (mk : PauliMask m)
    (d : Bool × Bool × Bool) : PauliMask m where
  x := fun i => if i = t then xor (mk.x t) d.1 else mk.x i
  z := fun i => if i = a then xor (mk.z a) d.2.1
                else if i = b then xor (mk.z b) d.2.2
                else mk.z i

/-- Non-splitting mask update for Clifford / degenerate-Toffoli / commuting-Toffoli gates. -/
def heisenbergMaskCliffordStep {m : Nat} (g : QGate m) (mk : PauliMask m) : PauliMask m :=
  match g with
  | .x _ => mk
  | .cnot c t _ =>
    { x := fun i => if i = t then xor (mk.x t) (mk.x c) else mk.x i
      z := fun i => if i = c then xor (mk.z c) (mk.z t) else mk.z i }
  | .h t =>
    { x := fun i => if i = t then mk.z t else mk.x i
      z := fun i => if i = t then mk.x t else mk.z i }
  | .toffoli a b t _ _ =>
    if a = b then
      { x := fun i => if i = t then xor (mk.x t) (mk.x a) else mk.x i
        z := fun i => if i = a then xor (mk.z a) (mk.z t) else mk.z i }
    else mk

/-- Active-Toffoli check on a mask list. -/
def isActiveToffoliMask {m : Nat} (g : QGate m) (ms : List (PauliMask m)) : Bool :=
  match g with
  | .toffoli a b t _ _ =>
    !decide (a = b) && ms.any (fun mk => !toffoliCommutesMask a b t mk)
  | _ => false

/-- Fixed-stride mask-list update for gate `g`:
    either keeps length unchanged (non-splitting) or multiplies length by **exactly 4**
    (active Toffoli split). -/
def heisenbergMaskStep {m : Nat} (g : QGate m) (ms : List (PauliMask m)) : List (PauliMask m) :=
  if isActiveToffoliMask g ms then
    match g with
    | .toffoli a b t _ _ =>
      ms.flatMap (fun mk => (toffoliDelta4 (mk.x a) (mk.x b) (mk.z t)).map (applyMaskDelta a b t mk))
    | _ => ms.map (heisenbergMaskCliffordStep g)
  else
    ms.map (heisenbergMaskCliffordStep g)

/-- Mask-only backward pruning pass. -/
def heisenbergMaskPruneAux {m : Nat} : List (QGate m) → List (PauliMask m) → List (QGate m) × List (PauliMask m)
  | [], ms => ([], ms)
  | g :: rest, ms =>
    let (gs', ms1) := heisenbergMaskPruneAux rest ms
    let ms2 := heisenbergMaskStep g ms1
    match g with
    | .toffoli a b t ha _ =>
      if a = b then (.cnot a t ha :: gs', ms2)
      else if isActiveToffoliMask g ms1 then (g :: gs', ms2)
      else (gs', ms2)
    | _ => (g :: gs', ms2)

/-- Mask-only pruned circuit. -/
def heisenbergMaskPrune {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n where
  ancillas := c.ancillas
  gates := (heisenbergMaskPruneAux c.gates [pauliToMask (pauliZ c.output)]).1
  output := c.output

/-- Two mask lists are set-equivalent if they contain the exact same masks (ignoring duplicates). -/
def MaskSetEq {m : Nat} (ms : List (PauliMask m)) (obs : PauliObs m) : Prop :=
  ∀ mk : PauliMask m, mk ∈ ms ↔ ∃ term ∈ obs, pauliToMask term.2 = mk

private theorem pauliToMask_cliffordStep {m : Nat} (g : QGate m) (p : Pauli m) :
    pauliToMask (heisenbergCliffordStep g p) = heisenbergMaskCliffordStep g (pauliToMask p) := by
  cases g with
  | x t => rfl
  | cnot c t hct => rfl
  | h t => rfl
  | toffoli a b t ha hb =>
    simp only [heisenbergCliffordStep, heisenbergMaskCliffordStep]
    split <;> rfl

private theorem isActiveToffoliMask_eq {m : Nat} (g : QGate m)
    {ms : List (PauliMask m)} {obs : PauliObs m} (heq : MaskSetEq ms obs) :
    isActiveToffoliMask g ms = isActiveToffoli g obs := by
  cases g with
  | x _ | cnot _ _ _ | h _ => rfl
  | toffoli a b t ha hb =>
    simp only [isActiveToffoliMask, isActiveToffoli]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨mk, hmk, hnc⟩
      obtain ⟨term, hterm, rfl⟩ := (heq mk).mp hmk
      exact ⟨term, hterm, hnc⟩
    · rintro ⟨term, hterm, hnc⟩
      exact ⟨pauliToMask term.2, (heq (pauliToMask term.2)).mpr ⟨term, hterm, rfl⟩, hnc⟩

private theorem toffoliDelta4_mem_iff (xa xb zt : Bool) (d : Bool × Bool × Bool) :
    d ∈ toffoliDelta4 xa xb zt ↔ ∃ w : Int, (w, d) ∈ toffoliDelta xa xb zt := by
  cases xa <;> cases xb <;> cases zt <;> rcases d with ⟨d1, d2, d3⟩ <;>
    cases d1 <;> cases d2 <;> cases d3 <;> simp [toffoliDelta4, toffoliDelta]

private theorem maskSetEq_step {m : Nat} (g : QGate m)
    {ms : List (PauliMask m)} {obs : PauliObs m} (heq : MaskSetEq ms obs) :
    MaskSetEq (heisenbergMaskStep g ms) (heisenbergStep g obs).1 := by
  have hact := isActiveToffoliMask_eq g heq
  unfold heisenbergStep heisenbergMaskStep
  rw [hact]
  cases h : isActiveToffoli g obs with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro mk
    simp only [List.mem_map]
    constructor
    · rintro ⟨mk0, hmk0, rfl⟩
      obtain ⟨term, hterm, rfl⟩ := (heq mk0).mp hmk0
      exact ⟨(term.1, heisenbergCliffordStep g term.2), ⟨term, hterm, rfl⟩, pauliToMask_cliffordStep g term.2⟩
    · rintro ⟨t1, ⟨term, hterm, rfl⟩, rfl⟩
      exact ⟨pauliToMask term.2, (heq _).mpr ⟨term, hterm, rfl⟩, (pauliToMask_cliffordStep g term.2).symm⟩
  | true =>
    cases g with
    | x _ | cnot _ _ _ | h _ => simp [isActiveToffoli] at h
    | toffoli a b t ha hb =>
      have hab : a ≠ b := by
        simp only [isActiveToffoli, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h.1
      simp only [↓reduceIte]
      intro mk
      simp only [List.mem_flatMap, List.mem_map, conjObsGate, conjGateBranch, hab, ↓reduceIte]
      constructor
      · rintro ⟨mk0, hmk0, d, hd, rfl⟩
        obtain ⟨term, hterm, rfl⟩ := (heq mk0).mp hmk0
        obtain ⟨w0, hw0⟩ := (toffoliDelta4_mem_iff (term.2.x a) (term.2.x b) (term.2.z t) d).mp hd
        refine ⟨(term.1 * (applyToffoliDelta a b t term.2 (w0, d)).1,
                 (applyToffoliDelta a b t term.2 (w0, d)).2),
          ⟨term, hterm, applyToffoliDelta a b t term.2 (w0, d), ⟨(w0, d), hw0, rfl⟩, rfl⟩, ?_⟩
        rfl
      · rintro ⟨t1, ⟨term, hterm, r, ⟨⟨w0, d⟩, hw0, rfl⟩, rfl⟩, rfl⟩
        refine ⟨pauliToMask term.2, (heq _).mpr ⟨term, hterm, rfl⟩, d,
          (toffoliDelta4_mem_iff (term.2.x a) (term.2.x b) (term.2.z t) d).mpr ⟨w0, hw0⟩, rfl⟩

/-- **Exact equivalence of fixed-stride mask-only pruning and full sparse Heisenberg pruning.** -/
theorem heisenbergMaskPruneAux_eq {m : Nat} (gs : List (QGate m))
    {ms : List (PauliMask m)} {obs : PauliObs m} (heq : MaskSetEq ms obs) :
    (heisenbergMaskPruneAux gs ms).1 = (heisenbergPruneAux gs obs).1 ∧
    MaskSetEq (heisenbergMaskPruneAux gs ms).2 (heisenbergPruneAux gs obs).2.1 := by
  induction gs with
  | nil =>
    exact ⟨rfl, heq⟩
  | cons g rest ih =>
    rcases ih with ⟨hgs, hms⟩
    have hact := isActiveToffoliMask_eq g hms
    have hstep := maskSetEq_step g hms
    cases g with
    | x _ | cnot _ _ _ | h _ =>
      simp only [heisenbergMaskPruneAux, heisenbergPruneAux]
      exact ⟨by rw [hgs], hstep⟩
    | toffoli a b t ha hb =>
      simp only [heisenbergMaskPruneAux, heisenbergPruneAux]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]
        exact ⟨by rw [hgs], by simpa [hab] using hstep⟩
      · simp only [hab, ↓reduceIte, hact]
        cases isActiveToffoli (.toffoli a b t ha hb) (heisenbergPruneAux rest obs).2.1 <;>
          exact ⟨by simp [hgs], hstep⟩

theorem heisenbergMaskPrune_eq_heisenbergPrune {n : Nat} (c : QuantumCircuit n) :
    heisenbergMaskPrune c = heisenbergPrune c := by
  unfold heisenbergMaskPrune heisenbergPrune
  have heq0 : MaskSetEq [pauliToMask (pauliZ c.output)] [(1, pauliZ c.output)] := by
    intro mk
    simp only [List.mem_singleton]
    constructor
    · intro h; exact ⟨(1, pauliZ c.output), rfl, h.symm⟩
    · rintro ⟨_, rfl, rfl⟩; rfl
  have h := (heisenbergMaskPruneAux_eq c.gates heq0).1
  congr 1

end PvsBQP.HeisenbergCore
