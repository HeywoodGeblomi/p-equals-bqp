import TableauToffoliCore
import PropZXUniform

/-!
# Unconditional P-Uniformity of `tableauElim` & `normalizeConeTableau`, Entangled Strict Separation & Tightened Residual

1. **`BitArrayRM` emitter (`tableauElimEmitter`)** proving `tableauElim_pUniform`:
   - Bit-array `0` stores a 2-bit action log per processed gate `j < k` (`orig | dropped | toCnotA | toCnotB`).
   - Bit-array `1` stores versioned `(2 * m + 1)`-bit Pauli frames `(x, z, sign)` for exact
     Heisenberg backward conjugation `backConj` over the emitted Clifford prefix.
2. **Composed P-uniformity & `UniformP` theorems** for `reduceTableauCascade` and
   `normalizeConeTableau`.
3. **Entangled strict-separation witness (`coneTableauWitnessFamily`)** proving
   `coneTableauWitnessFamily_strict_separation`: uses entangled anti-correlated Bell-pair controls
   `(|01⟩ + |10⟩)/√2` (stabilized by `-Z_{a0} Z_{a1}`) to defeat `LogHadamard`, `LogToffoli`,
   `SplitLogToffoli`, and ALL post-`normalizeConeH`, post-`normalizeConeHT`,
   post-`normalizeConeBasisHT`, post-`normalizeConeCommute`, post-`normalizeConeCascade`,
   post-`normalizeConePlus`, AND post-`normalizeConeZX` bounds simultaneously, while collapsing
   to `[.x a2]` (`0` Toffolis, `0` Hadamards) under `normalizeConeTableau` and landing in `UniformP`.
4. **Tightened irreducible open residual (`NormalizedConeTableauCoreCompressionOpen`)** and its
   exact biconditionals with `NormalizedConeZXCoreCompressionOpen`,
   `InterleavedInterferenceCompressionOpen`, and `P_eq_BQP_uniform`.
-/

namespace PvsBQP
namespace TableauToffoliUniform

open RM ReduceHUniform BitArrayRM CliffordUniform
open SparseHadamardAttack InterferenceAttack FinalInterferenceAttack
open ElimZeroCtrlUniform CancelAdjTUniform NormalizeConeHTUniform PropBasisCore PropBasisUniform
open CommuteCancelCore CommuteCancelUniform CascadeCore CascadeUniform
open PropPlusCore PropPlusUniform PropZXCore PropZXUniform TableauToffoliCore

/-! ## 1. Registers, Action-Log Invariant & Pauli-Frame Invariant -/

abbrev rTM      : Rg := 1
abbrev rTStride : Rg := 2
abbrev rTFrame  : Rg := 3
abbrev rTNext   : Rg := 4
abbrev rTK      : Rg := 5
abbrev rTPass   : Rg := 6
abbrev rTA      : Rg := 7
abbrev rTB      : Rg := 8
abbrev rTT      : Rg := 9
abbrev rTAct    : Rg := 10
abbrev rQRes    : Rg := 11
abbrev rQZa     : Rg := 12
abbrev rQZb     : Rg := 13
abbrev rQZZ     : Rg := 14
abbrev rQXt     : Rg := 15
abbrev rBJ      : Rg := 16
abbrev rBI      : Rg := 17
abbrev rBL      : Rg := 18
abbrev rIdxA    : Rg := 19
abbrev rIdxB    : Rg := 40
abbrev rIdxC    : Rg := 41
abbrev rIdxD    : Rg := 42
abbrev rQOk     : Rg := 43
abbrev rFlagT   : Rg := 59
abbrev rFlagF   : Rg := 60

@[simp] private theorem val_rTM      : rTM.val = 1 := rfl
@[simp] private theorem val_rTStride : rTStride.val = 2 := rfl
@[simp] private theorem val_rTFrame  : rTFrame.val = 3 := rfl
@[simp] private theorem val_rTNext   : rTNext.val = 4 := rfl
@[simp] private theorem val_rTK      : rTK.val = 5 := rfl
@[simp] private theorem val_rTPass   : rTPass.val = 6 := rfl
@[simp] private theorem val_rTA      : rTA.val = 7 := rfl
@[simp] private theorem val_rTB      : rTB.val = 8 := rfl
@[simp] private theorem val_rTT      : rTT.val = 9 := rfl
@[simp] private theorem val_rTAct    : rTAct.val = 10 := rfl
@[simp] private theorem val_rQRes    : rQRes.val = 11 := rfl
@[simp] private theorem val_rQZa     : rQZa.val = 12 := rfl
@[simp] private theorem val_rQZb     : rQZb.val = 13 := rfl
@[simp] private theorem val_rQZZ     : rQZZ.val = 14 := rfl
@[simp] private theorem val_rQXt     : rQXt.val = 15 := rfl
@[simp] private theorem val_rBJ      : rBJ.val = 16 := rfl
@[simp] private theorem val_rBI      : rBI.val = 17 := rfl
@[simp] private theorem val_rBL      : rBL.val = 18 := rfl
@[simp] private theorem val_rIdxA    : rIdxA.val = 19 := rfl
@[simp] private theorem val_rIdxB    : rIdxB.val = 40 := rfl
@[simp] private theorem val_rIdxC    : rIdxC.val = 41 := rfl
@[simp] private theorem val_rIdxD    : rIdxD.val = 42 := rfl
@[simp] private theorem val_rQOk     : rQOk.val = 43 := rfl
@[simp] private theorem val_rFlagT   : rFlagT.val = 59 := rfl
@[simp] private theorem val_rFlagF   : rFlagF.val = 60 := rfl
@[simp] private theorem val_rCAnc'   : rCAnc.val = 44 := rfl
@[simp] private theorem val_rCOut'   : rCOut.val = 45 := rfl
@[simp] private theorem val_rCL'     : rCL.val = 46 := rfl
@[simp] private theorem val_rCL2'    : rCL2.val = 47 := rfl
@[simp] private theorem val_rCPos'   : rCPos.val = 48 := rfl
@[simp] private theorem val_rCIdx'   : rCIdx.val = 49 := rfl
@[simp] private theorem val_rCKnd'   : rCKnd.val = 50 := rfl
@[simp] private theorem val_rCW1'    : rCW1.val = 51 := rfl
@[simp] private theorem val_rCW2'    : rCW2.val = 52 := rfl
@[simp] private theorem val_rCWT'    : rCWT.val = 53 := rfl
@[simp] private theorem val_rCTmp'   : rCTmp.val = 54 := rfl

/-- 2-bit action recorded in Array `0` for each processed gate `j < k`. -/
inductive GateLog where
  | orig    -- (false, false): original gate `j` (Clifford)
  | dropped -- (true, false): Toffoli dropped
  | toCnotA -- (false, true): Toffoli reduced to `CNOT a t`
  | toCnotB -- (true, true): Toffoli reduced to `CNOT b t`
  deriving DecidableEq, Repr

def GateLog.b0 : GateLog → Bool
  | .orig => false
  | .dropped => true
  | .toCnotA => false
  | .toCnotB => true

def GateLog.b1 : GateLog → Bool
  | .orig => false
  | .dropped => false
  | .toCnotA => true
  | .toCnotB => true

/-- Effective Clifford gate emitted at position `j` according to `log j`, or `none` if dropped. -/
def effectiveGate {m : Nat} (g : QGate m) (lg : GateLog) : Option (QGate m) :=
  match lg, g with
  | .dropped, _ => none
  | .toCnotA, .toffoli a _ t ha _ => some (.cnot a t ha)
  | .toCnotB, .toffoli _ b t _ hb => some (.cnot b t hb)
  | _, g => some g

/-- Array `0` invariant: stores `log j` at `(2 * j, 2 * j + 1)` for all `j < k`,
    and is `false` everywhere at `idx ≥ 2 * k`. -/
def LogInv (k : Nat) (log : Nat → GateLog) (A : Arrs) : Prop :=
  (∀ j, j < k → A 0 (2 * j) = (log j).b0 ∧ A 0 (2 * j + 1) = (log j).b1) ∧
  (∀ idx, 2 * k ≤ idx → A 0 idx = false)

/-- Reconstruct the emitted Clifford prefix from `gs` and `log` over indices `0 .. k - 1`. -/
def emittedOfLog {m : Nat} (gs : List (QGate m)) (log : Nat → GateLog) : Nat → List (QGate m)
  | 0 => []
  | k + 1 =>
    emittedOfLog gs log k ++
    match gs[k]? with
    | none => []
    | some g =>
      match effectiveGate g (log k) with
      | none => []
      | some g' => [g']

theorem logInv_init : LogInv 0 (fun _ => .orig) arrs0 :=
  ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩

theorem logInv_setArr1 {k : Nat} {log : Nat → GateLog} {A : Arrs}
    (h : LogInv k log A) (idx : Nat) :
    LogInv k log (setArr A 1 idx) :=
  ⟨fun j hj => by
    have := h.1 j hj
    simp only [setArr, show (0 : Fin 2) ≠ 1 from by decide, false_and, ↓reduceIte]
    exact this,
   fun i hi => by
    simp only [setArr, show (0 : Fin 2) ≠ 1 from by decide, false_and, ↓reduceIte]
    exact h.2 i hi⟩

def updLog (log : Nat → GateLog) (k : Nat) (v : GateLog) : Nat → GateLog :=
  fun j => if j = k then v else log j

theorem emittedOfLog_updLog_ge {m : Nat} (gs : List (QGate m)) (log : Nat → GateLog)
    (k : Nat) (v : GateLog) :
    ∀ j, j ≤ k → emittedOfLog gs (updLog log k v) j = emittedOfLog gs log j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hle
    have hne : j ≠ k := by omega
    simp only [emittedOfLog, ih (by omega), updLog, hne, ↓reduceIte]

theorem logInv_step_orig {k : Nat} {log : Nat → GateLog} {A : Arrs}
    (h : LogInv k log A) :
    LogInv (k + 1) (updLog log k .orig) A := by
  refine ⟨fun j hj => ?_, fun idx hi => h.2 idx (by omega)⟩
  by_cases hjk : j = k
  · subst hjk
    simp only [updLog, ↓reduceIte, GateLog.b0, GateLog.b1]
    exact ⟨h.2 (2 * j) (by omega), h.2 (2 * j + 1) (by omega)⟩
  · simp only [updLog, hjk, ↓reduceIte]
    exact h.1 j (by omega)

theorem logInv_step_drop {k : Nat} {log : Nat → GateLog} {A : Arrs}
    (h : LogInv k log A) :
    LogInv (k + 1) (updLog log k .dropped) (setArr A 0 (2 * k)) := by
  refine ⟨fun j hj => ?_, fun idx hi => ?_⟩
  · by_cases hjk : j = k
    · subst hjk
      simp only [updLog, ↓reduceIte, GateLog.b0, GateLog.b1, setArr, true_and]
      have hne : 2 * j + 1 ≠ 2 * j := by omega
      simp only [hne, ↓reduceIte]
      exact h.2 (2 * j + 1) (by omega)
    · simp only [updLog, hjk, ↓reduceIte, setArr, true_and]
      have h1 : 2 * j ≠ 2 * k := by omega
      have h2 : 2 * j + 1 ≠ 2 * k := by omega
      simp only [h1, h2, ↓reduceIte]
      exact h.1 j (by omega)
  · simp only [setArr, true_and]
    have hne : idx ≠ 2 * k := by omega
    simp only [hne, ↓reduceIte]
    exact h.2 idx (by omega)

theorem logInv_step_toCnotA {k : Nat} {log : Nat → GateLog} {A : Arrs}
    (h : LogInv k log A) :
    LogInv (k + 1) (updLog log k .toCnotA) (setArr A 0 (2 * k + 1)) := by
  refine ⟨fun j hj => ?_, fun idx hi => ?_⟩
  · by_cases hjk : j = k
    · subst hjk
      simp only [updLog, ↓reduceIte, GateLog.b0, GateLog.b1, setArr, true_and]
      have hne : 2 * j ≠ 2 * j + 1 := by omega
      simp only [hne, ↓reduceIte]
      exact ⟨h.2 (2 * j) (by omega), trivial⟩
    · simp only [updLog, hjk, ↓reduceIte, setArr, true_and]
      have h1 : 2 * j ≠ 2 * k + 1 := by omega
      have h2 : 2 * j + 1 ≠ 2 * k + 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      exact h.1 j (by omega)
  · simp only [setArr, true_and]
    have hne : idx ≠ 2 * k + 1 := by omega
    simp only [hne, ↓reduceIte]
    exact h.2 idx (by omega)

theorem logInv_step_toCnotB {k : Nat} {log : Nat → GateLog} {A : Arrs}
    (h : LogInv k log A) :
    LogInv (k + 1) (updLog log k .toCnotB) (setArr (setArr A 0 (2 * k)) 0 (2 * k + 1)) := by
  refine ⟨fun j hj => ?_, fun idx hi => ?_⟩
  · by_cases hjk : j = k
    · subst hjk
      simp only [updLog, ↓reduceIte, GateLog.b0, GateLog.b1, setArr, true_and]
      have hne : 2 * j ≠ 2 * j + 1 := by omega
      simp
    · simp only [updLog, hjk, ↓reduceIte, setArr, true_and]
      have h1 : 2 * j ≠ 2 * k + 1 := by omega
      have h2 : 2 * j ≠ 2 * k := by omega
      have h3 : 2 * j + 1 ≠ 2 * k + 1 := by omega
      have h4 : 2 * j + 1 ≠ 2 * k := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]
      exact h.1 j (by omega)
  · simp only [setArr, true_and]
    have h1 : idx ≠ 2 * k + 1 := by omega
    have h2 : idx ≠ 2 * k := by omega
    simp only [h1, h2, ↓reduceIte]
    exact h.2 idx (by omega)

/-- Array `1` is completely `false` at all indices `≥ F`. -/
def FreshFrom (F : Nat) (A : Arrs) : Prop :=
  ∀ idx, F ≤ idx → A 1 idx = false

theorem freshFrom_init : FreshFrom 0 arrs0 := fun _ _ => rfl

theorem freshFrom_mono {F1 F2 : Nat} {A : Arrs} (h : FreshFrom F1 A) (hle : F1 ≤ F2) :
    FreshFrom F2 A := fun idx hi => h idx (Nat.le_trans hle hi)

theorem freshFrom_setArr0 {F : Nat} {A : Arrs} (h : FreshFrom F A) (idx : Nat) :
    FreshFrom F (setArr A 0 idx) := fun i hi => by
  simp only [setArr, show (1 : Fin 2) ≠ 0 from by decide, false_and, ↓reduceIte]
  exact h i hi

theorem freshFrom_setArr1_lt {F idx : Nat} {A : Arrs} (h : FreshFrom F A) (hlt : idx < F) :
    FreshFrom F (setArr A 1 idx) := fun i hi => by
  have hne : i ≠ idx := by omega
  simp only [setArr, true_and, hne, ↓reduceIte]
  exact h i hi

/-- Frame `F` in Array `1` encodes `p : Pauli m` at `[F, F + 2*m + 1)`,
    and all indices `≥ F + (2 * m + 1)` are fresh (`false`). -/
def PauliAt (m F : Nat) (p : Pauli m) (A : Arrs) : Prop :=
  (∀ i : Fin m, A 1 (F + i.val) = p.x i) ∧
  (∀ i : Fin m, A 1 (F + m + i.val) = p.z i) ∧
  A 1 (F + 2 * m) = p.sign ∧
  FreshFrom (F + (2 * m + 1)) A

theorem pauliAt_setArr1_ge {m F idx : Nat} {p : Pauli m} {A : Arrs}
    (hp : PauliAt m F p A) (hge : F + (2 * m + 1) ≤ idx) :
    (∀ i : Fin m, setArr A 1 idx 1 (F + i.val) = p.x i) ∧
    (∀ i : Fin m, setArr A 1 idx 1 (F + m + i.val) = p.z i) ∧
    setArr A 1 idx 1 (F + 2 * m) = p.sign := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · have hne : F + i.val ≠ idx := by omega
    simp only [setArr, true_and, hne, ↓reduceIte]; exact hp.1 i
  · have hne : F + m + i.val ≠ idx := by omega
    simp only [setArr, true_and, hne, ↓reduceIte]; exact hp.2.1 i
  · have hne : F + 2 * m ≠ idx := by omega
    simp only [setArr, true_and, hne, ↓reduceIte]; exact hp.2.2.1

/-! ## 2. Primitive Bit-Array Operations on Array `1` -/

/-- Copy bit `A 1 (ρ rSrc)` into fresh bit `A 1 (ρ rDst)`. -/
def copyBit1 (rSrc rDst : Rg) : ArrStmt NR :=
  .ifBit 1 rSrc (.setBit 1 rDst) (.base .skip)

/-- Write `xor (A 1 (ρ rA)) (A 1 (ρ rB))` into fresh bit `A 1 (ρ rDst)`. -/
def xorBit1 (rA rB rDst : Rg) : ArrStmt NR :=
  .ifBit 1 rA
    (.ifBit 1 rB (.base .skip) (.setBit 1 rDst))
    (.ifBit 1 rB (.setBit 1 rDst) (.base .skip))

/-- Write `xor (A 1 (ρ rS)) (A 1 (ρ rX) && A 1 (ρ rZ))` into fresh bit `A 1 (ρ rDst)`. -/
def xorAndBit1 (rS rX rZ rDst : Rg) : ArrStmt NR :=
  .ifBit 1 rX
    (.ifBit 1 rZ
      (.ifBit 1 rS (.base .skip) (.setBit 1 rDst))
      (copyBit1 rS rDst))
    (copyBit1 rS rDst)

/-- Conditional write of `b` into fresh bit `A 1 idx`. -/
def setArr1If (A : Arrs) (idx : Nat) (b : Bool) : Arrs :=
  if b then setArr A 1 idx else A

theorem setArr1If_get_self {A : Arrs} {idx : Nat} (hf : A 1 idx = false) (b : Bool) :
    setArr1If A idx b 1 idx = b := by
  cases b <;> simp [setArr1If, setArr, hf]

theorem setArr1If_get_ne {A : Arrs} {idx j : Nat} (hne : j ≠ idx) (b : Bool) :
    setArr1If A idx b 1 j = A 1 j := by
  cases b <;> simp [setArr1If, setArr, hne]

theorem setArr1If_arr0 {A : Arrs} {idx j : Nat} (b : Bool) :
    setArr1If A idx b 0 j = A 0 j := by
  cases b <;> simp [setArr1If, setArr]

theorem logInv_setArr1If {k : Nat} {log : Nat → GateLog} {A : Arrs}
    (h : LogInv k log A) (idx : Nat) (b : Bool) :
    LogInv k log (setArr1If A idx b) := by
  cases b
  · exact h
  · exact logInv_setArr1 h idx

theorem freshFrom_setArr1If_lt {F idx : Nat} {A : Arrs}
    (h : FreshFrom F A) (hlt : idx < F) (b : Bool) :
    FreshFrom F (setArr1If A idx b) := by
  cases b
  · exact h
  · exact freshFrom_setArr1_lt h hlt

theorem copyBit1_spec {w : List OutSym} (rSrc rDst : Rg) (ρ : Regs NR) (p : Nat) (A : Arrs) :
    ArrRuns w (copyBit1 rSrc rDst) ρ p A ρ p
      (setArr1If A (ρ rDst) (A 1 (ρ rSrc)))
      (2 * ρ rSrc + 2 * ρ rDst + 10) [] := by
  unfold copyBit1
  cases hb : A 1 (ρ rSrc) with
  | true =>
    refine ⟨2 * ρ rSrc + 3 + (2 * ρ rDst + 3), by omega, ?_⟩
    simpa [setArr1If, hb] using ArrExec.ifBitT hb (ArrExec.setBit (w := w) (arr := 1) (r := rDst))
  | false =>
    refine ⟨2 * ρ rSrc + 3 + (0 + 1), by omega, ?_⟩
    simpa [setArr1If, hb] using ArrExec.ifBitF hb (ArrExec.base (Exec.skip (w := w) ρ p))

theorem xorBit1_spec {w : List OutSym} (rA rB rDst : Rg) (ρ : Regs NR) (p : Nat) (A : Arrs) :
    ArrRuns w (xorBit1 rA rB rDst) ρ p A ρ p
      (setArr1If A (ρ rDst) (xor (A 1 (ρ rA)) (A 1 (ρ rB))))
      (2 * ρ rA + 2 * ρ rB + 2 * ρ rDst + 16) [] := by
  unfold xorBit1
  cases ha : A 1 (ρ rA) <;> cases hb : A 1 (ρ rB)
  · refine ⟨2 * ρ rA + 3 + (2 * ρ rB + 3 + (0 + 1) + 1), by omega, ?_⟩
    simpa [setArr1If, ha, hb] using ArrExec.ifBitF ha (ArrExec.ifBitF hb (ArrExec.base (Exec.skip (w := w) ρ p)))
  · refine ⟨2 * ρ rA + 3 + (2 * ρ rB + 3 + (2 * ρ rDst + 3) + 1), by omega, ?_⟩
    simpa [setArr1If, ha, hb] using ArrExec.ifBitF ha (ArrExec.ifBitT hb (ArrExec.setBit (w := w) (arr := 1) (r := rDst)))
  · refine ⟨2 * ρ rA + 3 + (2 * ρ rB + 3 + (2 * ρ rDst + 3 + 1)), by omega, ?_⟩
    simpa [setArr1If, ha, hb] using ArrExec.ifBitT ha (ArrExec.ifBitF hb (ArrExec.setBit (w := w) (arr := 1) (r := rDst)))
  · refine ⟨2 * ρ rA + 3 + (2 * ρ rB + 3 + 0), by omega, ?_⟩
    simpa [setArr1If, ha, hb] using ArrExec.ifBitT ha (ArrExec.ifBitT hb (ArrExec.base (Exec.skip (w := w) ρ p)))

theorem xorAndBit1_spec {w : List OutSym} (rS rX rZ rDst : Rg) (ρ : Regs NR) (p : Nat) (A : Arrs) :
    ArrRuns w (xorAndBit1 rS rX rZ rDst) ρ p A ρ p
      (setArr1If A (ρ rDst) (xor (A 1 (ρ rS)) (A 1 (ρ rX) && A 1 (ρ rZ))))
      (2 * ρ rS + 2 * ρ rX + 2 * ρ rZ + 2 * ρ rDst + 24) [] := by
  unfold xorAndBit1
  cases hx : A 1 (ρ rX) with
  | false =>
    obtain ⟨c, hc, he⟩ := copyBit1_spec (w := w) rS rDst ρ p A
    refine ⟨2 * ρ rX + 3 + (c + 1), by omega, ?_⟩
    simpa [hx] using ArrExec.ifBitF hx he
  | true =>
    cases hz : A 1 (ρ rZ) with
    | false =>
      obtain ⟨c, hc, he⟩ := copyBit1_spec (w := w) rS rDst ρ p A
      refine ⟨2 * ρ rX + 3 + (2 * ρ rZ + 3 + (c + 1)), by omega, ?_⟩
      simpa [hx, hz] using ArrExec.ifBitT hx (ArrExec.ifBitF hz he)
    | true =>
      cases hs : A 1 (ρ rS) with
      | false =>
        refine ⟨2 * ρ rX + 3 + (2 * ρ rZ + 3 + (2 * ρ rS + 3 + (2 * ρ rDst + 3 + 1))), by omega, ?_⟩
        simpa [setArr1If, hx, hz, hs] using
          ArrExec.ifBitT hx (ArrExec.ifBitT hz (ArrExec.ifBitF hs (ArrExec.setBit (w := w) (arr := 1) (r := rDst))))
      | true =>
        refine ⟨2 * ρ rX + 3 + (2 * ρ rZ + 3 + (2 * ρ rS + 3 + 0)), by omega, ?_⟩
        simpa [setArr1If, hx, hz, hs] using
          ArrExec.ifBitT hx (ArrExec.ifBitT hz (ArrExec.ifBitT hs (ArrExec.base (Exec.skip (w := w) ρ p))))

/-! ## 3. Structured Control & Single-Gate `conjGate` Steps on Array `1` -/

private theorem ArrRuns.out' {k : Nat} {w : List OutSym} {s : ArrStmt k} {ρ ρ' : Regs k}
    {p p' b : Nat} {A A' : Arrs} {o1 o2 : List OutSym}
    (h : ArrRuns w s ρ p A ρ' p' A' b o1) (heq : o1 = o2) :
    ArrRuns w s ρ p A ρ' p' A' b o2 := heq ▸ h

private theorem setE_arr {w : List OutSym} (B : Nat) (r : Rg) (hr : r ∉ scratch)
    (e : Ex NR) (hg : Good e) (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hc : Clean ρ) (hl : e.AllLe ρ B) (hrB : ρ r ≤ B) (v : Nat) (hv : e.eval ρ = v)
    (hcost : e.cc + 20 ≤ 600 ∧ e.dd ≤ 2) :
    ArrRuns w (.base (setE r e)) ρ p A (setR ρ r v) p A (cb B 600 2) [] := by
  have h := setE_spec (w := w) B r hr e hg ρ p hc hl hrB
  rw [hv] at h
  have hdd : max e.dd 1 ≤ 2 := by omega
  exact ArrRuns.of_base A (h.mono (Nat.le_trans (cb_c hcost.1) (cb_d hdd)))

/-- Branch on `ρ r1 = ρ r2` in `ArrStmt`, using `rFlagT` and `rFlagF` (both `0` before/after). -/
def ifEqArr (r1 r2 : Rg) (sThen sElse : ArrStmt NR) : ArrStmt NR :=
  .seq (.base (ifE (eqE r1 r2) (.inc rFlagT) (.inc rFlagF)))
    (.seq (.whileDec rFlagT sThen) (.whileDec rFlagF sElse))

theorem ifEqArr_spec {w : List OutSym} (B C : Nat) (r1 r2 : Rg)
    (h1 : r1 ∉ scratch) (h2 : r2 ∉ scratch)
    (sThen sElse : ArrStmt NR) (ρ ρ' : Regs NR) (p p' : Nat) (A A' : Arrs) (o : List OutSym)
    (hc : Clean ρ) (h1B : ρ r1 ≤ B) (h2B : ρ r2 ≤ B)
    (hfT : ρ rFlagT = 0) (hfF : ρ rFlagF = 0)
    (hfT' : ρ' rFlagT = 0) (hfF' : ρ' rFlagF = 0)
    (hBranch : if ρ r1 = ρ r2 then ArrRuns w sThen ρ p A ρ' p' A' C o
               else ArrRuns w sElse ρ p A ρ' p' A' C o) :
    ArrRuns w (ifEqArr r1 r2 sThen sElse) ρ p A ρ' p' A' (cb B 250 2 + C + 12) o := by
  unfold ifEqArr
  have hg := eqE_good r1 r2 h1 h2
  have hcc : (eqE r1 r2).cc ≤ 200 := by simp [eqE, Ex.cc]
  have hdd : (eqE r1 r2).dd ≤ 2 := by simp [eqE, Ex.dd]
  have hcb_le : cb B (eqE r1 r2).cc (eqE r1 r2).dd + (6 * B + 6 + 1) ≤ cb B 250 2 := by
    have h1' := cb_c (B := B) (d := (eqE r1 r2).dd) hcc
    have h2' := cb_d (B := B) (c := 200) hdd
    have hB1 : B + 1 ≤ (B + 1) ^ 2 := by
      calc B + 1 = (B + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (B + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold cb at h1' h2' ⊢
    omega
  by_cases heq : ρ r1 = ρ r2
  · have hz : (eqE r1 r2).eval ρ = 0 := (eqE_eq_zero_iff r1 r2 ρ).mpr heq
    have hInc : Runs w (.inc rFlagT) ρ p (setR ρ rFlagT 1) p 1 [] := by
      have h := Runs.inc (w := w) rFlagT ρ p; rw [hfT] at h; exact h
    have hIf : ArrRuns w (.base (ifE (eqE r1 r2) (.inc rFlagT) (.inc rFlagF)))
        ρ p A (setR ρ rFlagT 1) p A (cb B 250 2) [] :=
      ArrRuns.of_base A ((ifE_spec (w := w) B (eqE r1 r2) (.inc rFlagT) (.inc rFlagF)
        ρ (setR ρ rFlagT 1) p p 1 [] (hc _ (by decide)) hc.tz
        (hg.out _ (by decide) _ tmps_sub) hg.2 (eqE_allLe r1 r2 ρ B h1B h2B)
        (fun _ => hInc) (fun hne => absurd hz hne)).mono hcb_le)
    simp only [heq, ↓reduceIte] at hBranch
    obtain ⟨c_, hc_, he_⟩ := hBranch
    have hWT : ArrRuns w (.whileDec rFlagT sThen) (setR ρ rFlagT 1) p A ρ' p' A' (C + 5) o := by
      refine ⟨2 + c_ + 1 + 2, by omega, ?_⟩
      have hst : setR (setR ρ rFlagT 1) rFlagT 0 = ρ := by
        rw [setR_setR, setR_of_eq ρ rFlagT 0 hfT]
      have hbr : ArrExec w sThen (setR (setR ρ rFlagT 1) rFlagT 0) p A ρ' p' A' c_ o := by rwa [hst]
      simpa using ArrExec.whileDecS (r := rFlagT) (v := 0) (by simp [setR_same]) hbr
        (ArrExec.whileDecZ hfT')
    have hWF : ArrRuns w (.whileDec rFlagF sElse) ρ' p' A' ρ' p' A' 2 [] :=
      ⟨2, Nat.le_refl _, ArrExec.whileDecZ hfF'⟩
    exact ArrRuns.out' ((hIf.seq (hWT.seq hWF)).mono (by omega)) (by simp)
  · have hnz : (eqE r1 r2).eval ρ ≠ 0 := fun h0 => heq ((eqE_eq_zero_iff r1 r2 ρ).mp h0)
    have hInc : Runs w (.inc rFlagF) ρ p (setR ρ rFlagF 1) p 1 [] := by
      have h := Runs.inc (w := w) rFlagF ρ p; rw [hfF] at h; exact h
    have hIf : ArrRuns w (.base (ifE (eqE r1 r2) (.inc rFlagT) (.inc rFlagF)))
        ρ p A (setR ρ rFlagF 1) p A (cb B 250 2) [] :=
      ArrRuns.of_base A ((ifE_spec (w := w) B (eqE r1 r2) (.inc rFlagT) (.inc rFlagF)
        ρ (setR ρ rFlagF 1) p p 1 [] (hc _ (by decide)) hc.tz
        (hg.out _ (by decide) _ tmps_sub) hg.2 (eqE_allLe r1 r2 ρ B h1B h2B)
        (fun hz' => absurd hz' hnz) (fun _ => hInc)).mono hcb_le)
    simp only [heq, ↓reduceIte] at hBranch
    obtain ⟨c_, hc_, he_⟩ := hBranch
    have hWT : ArrRuns w (.whileDec rFlagT sThen) (setR ρ rFlagF 1) p A (setR ρ rFlagF 1) p A 2 [] :=
      ⟨2, Nat.le_refl _, ArrExec.whileDecZ (by simp [setR, Fin.ext_iff, hfT])⟩
    have hWF : ArrRuns w (.whileDec rFlagF sElse) (setR ρ rFlagF 1) p A ρ' p' A' (C + 5) o := by
      refine ⟨2 + c_ + 1 + 2, by omega, ?_⟩
      have hst : setR (setR ρ rFlagF 1) rFlagF 0 = ρ := by
        rw [setR_setR, setR_of_eq ρ rFlagF 0 hfF]
      have hbr : ArrExec w sElse (setR (setR ρ rFlagF 1) rFlagF 0) p A ρ' p' A' c_ o := by rwa [hst]
      simpa using ArrExec.whileDecS (r := rFlagF) (v := 0) (by simp [setR_same]) hbr
        (ArrExec.whileDecZ hfF')
    exact ArrRuns.out' ((hIf.seq (hWT.seq hWF)).mono (by omega)) (by simp)

/-- Branch on `ρ r = 0` in `ArrStmt`, using `rFlagT` and `rFlagF` (both `0` before/after). -/
def ifZArr (r : Rg) (sZero sNZ : ArrStmt NR) : ArrStmt NR :=
  .seq (.base (.ifZ r (.inc rFlagT) (.inc rFlagF)))
    (.seq (.whileDec rFlagT sZero) (.whileDec rFlagF sNZ))

theorem ifZArr_spec {w : List OutSym} (C : Nat) (r : Rg)
    (sZero sNZ : ArrStmt NR) (ρ ρ' : Regs NR) (p p' : Nat) (A A' : Arrs) (o : List OutSym)
    (hfT : ρ rFlagT = 0) (hfF : ρ rFlagF = 0)
    (hfT' : ρ' rFlagT = 0) (hfF' : ρ' rFlagF = 0)
    (hBranch : if ρ r = 0 then ArrRuns w sZero ρ p A ρ' p' A' C o
               else ArrRuns w sNZ ρ p A ρ' p' A' C o) :
    ArrRuns w (ifZArr r sZero sNZ) ρ p A ρ' p' A' (C + 15) o := by
  unfold ifZArr
  by_cases hz : ρ r = 0
  · have hInc : Runs w (.inc rFlagT) ρ p (setR ρ rFlagT 1) p 1 [] := by
      have h := Runs.inc (w := w) rFlagT ρ p; rw [hfT] at h; exact h
    obtain ⟨ci, hci, hei⟩ := hInc
    have hIf : ArrRuns w (.base (.ifZ r (.inc rFlagT) (.inc rFlagF)))
        ρ p A (setR ρ rFlagT 1) p A 5 [] :=
      ArrRuns.of_base A ((Runs.ifZT (b := .inc rFlagF) hz ⟨ci, hci, hei⟩).mono (by omega))
    simp only [hz, ↓reduceIte] at hBranch
    obtain ⟨c_, hc_, he_⟩ := hBranch
    have hWT : ArrRuns w (.whileDec rFlagT sZero) (setR ρ rFlagT 1) p A ρ' p' A' (C + 5) o := by
      refine ⟨2 + c_ + 1 + 2, by omega, ?_⟩
      have hst : setR (setR ρ rFlagT 1) rFlagT 0 = ρ := by
        rw [setR_setR, setR_of_eq ρ rFlagT 0 hfT]
      have hbr : ArrExec w sZero (setR (setR ρ rFlagT 1) rFlagT 0) p A ρ' p' A' c_ o := by rwa [hst]
      simpa using ArrExec.whileDecS (r := rFlagT) (v := 0) (by simp [setR_same]) hbr
        (ArrExec.whileDecZ hfT')
    have hWF : ArrRuns w (.whileDec rFlagF sNZ) ρ' p' A' ρ' p' A' 2 [] :=
      ⟨2, Nat.le_refl _, ArrExec.whileDecZ hfF'⟩
    exact ArrRuns.out' ((hIf.seq (hWT.seq hWF)).mono (by omega)) (by simp)
  · have hInc : Runs w (.inc rFlagF) ρ p (setR ρ rFlagF 1) p 1 [] := by
      have h := Runs.inc (w := w) rFlagF ρ p; rw [hfF] at h; exact h
    obtain ⟨ci, hci, hei⟩ := hInc
    have hIf : ArrRuns w (.base (.ifZ r (.inc rFlagT) (.inc rFlagF)))
        ρ p A (setR ρ rFlagF 1) p A 5 [] :=
      ArrRuns.of_base A ((Runs.ifZF (a := .inc rFlagT) hz ⟨ci, hci, hei⟩).mono (by omega))
    simp only [hz, ↓reduceIte] at hBranch
    obtain ⟨c_, hc_, he_⟩ := hBranch
    have hWT : ArrRuns w (.whileDec rFlagT sZero) (setR ρ rFlagF 1) p A (setR ρ rFlagF 1) p A 2 [] :=
      ⟨2, Nat.le_refl _, ArrExec.whileDecZ (by simp [setR, Fin.ext_iff, hfT])⟩
    have hWF : ArrRuns w (.whileDec rFlagF sNZ) (setR ρ rFlagF 1) p A ρ' p' A' (C + 5) o := by
      refine ⟨2 + c_ + 1 + 2, by omega, ?_⟩
      have hst : setR (setR ρ rFlagF 1) rFlagF 0 = ρ := by
        rw [setR_setR, setR_of_eq ρ rFlagF 0 hfF]
      have hbr : ArrExec w sNZ (setR (setR ρ rFlagF 1) rFlagF 0) p A ρ' p' A' c_ o := by rwa [hst]
      simpa using ArrExec.whileDecS (r := rFlagF) (v := 0) (by simp [setR_same]) hbr
        (ArrExec.whileDecZ hfF')
    exact ArrRuns.out' ((hIf.seq (hWT.seq hWF)).mono (by omega)) (by simp)

/-- Partial frame invariant during the `i = 0 .. m - 1` copy/update loop into fresh frame `F'`. -/
def PartialFrame (m F F' k : Nat) (p : Pauli m) (xFn zFn : Fin m → Bool) (A : Arrs) : Prop :=
  F' = F + (2 * m + 1) ∧
  (∀ i : Fin m, A 1 (F + i.val) = p.x i) ∧
  (∀ i : Fin m, A 1 (F + m + i.val) = p.z i) ∧
  A 1 (F + 2 * m) = p.sign ∧
  (∀ i : Fin m, i.val < k → A 1 (F' + i.val) = xFn i) ∧
  (∀ i : Fin m, i.val < k → A 1 (F' + m + i.val) = zFn i) ∧
  (∀ i : Fin m, k ≤ i.val → A 1 (F' + i.val) = false) ∧
  (∀ i : Fin m, k ≤ i.val → A 1 (F' + m + i.val) = false) ∧
  A 1 (F' + 2 * m) = false ∧
  FreshFrom (F' + (2 * m + 1)) A

theorem partialFrame_init {m F : Nat} {p : Pauli m} {A : Arrs}
    (hp : PauliAt m F p A) (xFn zFn : Fin m → Bool) :
    PartialFrame m F (F + (2 * m + 1)) 0 p xFn zFn A :=
  ⟨rfl, hp.1, hp.2.1, hp.2.2.1,
   fun _ h => absurd h (Nat.not_lt_zero _),
   fun _ h => absurd h (Nat.not_lt_zero _),
   fun i _ => hp.2.2.2 _ (by omega),
   fun i _ => hp.2.2.2 _ (by omega),
   hp.2.2.2 _ (by omega),
   freshFrom_mono hp.2.2.2 (by omega)⟩

theorem partialFrame_step {m F F' k : Nat} {p : Pauli m} {xFn zFn : Fin m → Bool} {A : Arrs}
    (h : PartialFrame m F F' k p xFn zFn A) (hk : k < m) :
    let A1 := setArr1If A (F' + k) (xFn ⟨k, hk⟩)
    let A2 := setArr1If A1 (F' + m + k) (zFn ⟨k, hk⟩)
    PartialFrame m F F' (k + 1) p xFn zFn A2 := by
  rcases h with ⟨hF', hpx, hpz, hps, hdx, hdz, hfx, hfz, hfs, hfr⟩
  dsimp only
  have h1 : ∀ j, j ≠ F' + k → j ≠ F' + m + k →
      setArr1If (setArr1If A (F' + k) (xFn ⟨k, hk⟩)) (F' + m + k) (zFn ⟨k, hk⟩) 1 j = A 1 j := by
    intro j hn1 hn2
    rw [setArr1If_get_ne hn2, setArr1If_get_ne hn1]
  refine ⟨hF',
    fun i => by rw [h1 _ (by omega) (by omega)]; exact hpx i,
    fun i => by rw [h1 _ (by omega) (by omega)]; exact hpz i,
    by rw [h1 _ (by omega) (by omega)]; exact hps,
    fun i hi => ?_,
    fun i hi => ?_,
    fun i hi => by rw [h1 _ (by omega) (by omega)]; exact hfx i (by omega),
    fun i hi => by rw [h1 _ (by omega) (by omega)]; exact hfz i (by omega),
    by rw [h1 _ (by omega) (by omega)]; exact hfs,
    freshFrom_setArr1If_lt (freshFrom_setArr1If_lt hfr (by omega) _) (by omega) _⟩
  · by_cases hik : i.val = k
    · have hi' : i = ⟨k, hk⟩ := Fin.ext hik
      subst hi'
      rw [setArr1If_get_ne (by omega), setArr1If_get_self (hfx ⟨k, hk⟩ (Nat.le_refl k))]
    · rw [h1 _ (by omega) (by omega)]; exact hdx i (by omega)
  · by_cases hik : i.val = k
    · have hi' : i = ⟨k, hk⟩ := Fin.ext hik
      subst hi'
      have hf1 : setArr1If A (F' + k) (xFn ⟨k, hk⟩) 1 (F' + m + k) = false := by
        rw [setArr1If_get_ne (by omega)]; exact hfz ⟨k, hk⟩ (Nat.le_refl k)
      rw [setArr1If_get_self hf1]
    · rw [h1 _ (by omega) (by omega)]; exact hdz i (by omega)

theorem partialFrame_finish {m F F' : Nat} {p : Pauli m} {xFn zFn : Fin m → Bool}
    {sVal : Bool} {A : Arrs}
    (h : PartialFrame m F F' m p xFn zFn A) :
    PauliAt m F' ⟨xFn, zFn, sVal⟩ (setArr1If A (F' + 2 * m) sVal) := by
  rcases h with ⟨hF', _, _, _, hdx, hdz, _, _, hfs, hfr⟩
  refine ⟨fun i => by rw [setArr1If_get_ne (by omega)]; exact hdx i i.isLt,
          fun i => by rw [setArr1If_get_ne (by omega)]; exact hdz i i.isLt,
          setArr1If_get_self hfs sVal,
          freshFrom_setArr1If_lt hfr (by omega) sVal⟩

/-- Helper expressions for Array-`1` Pauli-frame addressing. -/
def eF_i  : Ex NR := .add (.reg rTFrame) (.reg rBI)
def eN_i  : Ex NR := .add (.reg rTNext) (.reg rBI)
def eF_mi : Ex NR := .add (.add (.reg rTFrame) (.reg rTM)) (.reg rBI)
def eN_mi : Ex NR := .add (.add (.reg rTNext) (.reg rTM)) (.reg rBI)
def eF_2m : Ex NR := .add (.reg rTFrame) (.mul (.const 2) (.reg rTM))
def eN_2m : Ex NR := .add (.reg rTNext) (.mul (.const 2) (.reg rTM))
def eF_t  : Ex NR := .add (.reg rTFrame) (.reg rCWT)
def eF_mt : Ex NR := .add (.add (.reg rTFrame) (.reg rTM)) (.reg rCWT)
def eF_c  : Ex NR := .add (.reg rTFrame) (.reg rCW1)
def eF_mc : Ex NR := .add (.add (.reg rTFrame) (.reg rTM)) (.reg rCW1)
def eF_next : Ex NR := .add (.reg rTFrame) (.reg rTStride)

/-- Apply `conjGate (.x t)` from frame `rTFrame` into fresh frame `rTNext = rTFrame + rTStride`,
    then advance `rTFrame := rTNext`. -/
def conjXStmt : ArrStmt NR :=
  let body : ArrStmt NR :=
    .seq (.base (.seq (setE rIdxA eF_i) (setE rIdxB eN_i)))
      (.seq (copyBit1 rIdxA rIdxB)
        (.seq (.base (.seq (setE rIdxA eF_mi) (setE rIdxB eN_mi)))
          (.seq (copyBit1 rIdxA rIdxB) (.base (.inc rBI)))))
  .seq (.base (.seq (setE rTNext eF_next) (.seq (clear rBI) (setE rBL (.reg rTM)))))
    (.seq (.whileDec rBL body)
      (.seq (.base (.seq (setE rIdxA eF_2m) (.seq (setE rIdxB eF_mt) (setE rIdxC eN_2m))))
        (.seq (xorBit1 rIdxA rIdxB rIdxC)
          (.base (.seq (setE rTFrame (.reg rTNext)) (clear rBI))))))

/-- Apply `conjGate (.h t)` from frame `rTFrame` into fresh frame `rTNext`,
    then advance `rTFrame := rTNext`. -/
def conjHStmt : ArrStmt NR :=
  let swapBody : ArrStmt NR :=
    .seq (.seq (.base (.seq (setE rIdxA eF_mi) (setE rIdxB eN_i))) (copyBit1 rIdxA rIdxB))
      (.seq (.base (.seq (setE rIdxA eF_i) (setE rIdxB eN_mi))) (copyBit1 rIdxA rIdxB))
  let copyBody : ArrStmt NR :=
    .seq (.seq (.base (.seq (setE rIdxA eF_i) (setE rIdxB eN_i))) (copyBit1 rIdxA rIdxB))
      (.seq (.base (.seq (setE rIdxA eF_mi) (setE rIdxB eN_mi))) (copyBit1 rIdxA rIdxB))
  let body : ArrStmt NR :=
    .seq (ifEqArr rBI rCWT swapBody copyBody) (.base (.inc rBI))
  .seq (.base (.seq (setE rTNext eF_next) (.seq (clear rBI) (setE rBL (.reg rTM)))))
    (.seq (.whileDec rBL body)
      (.seq (.base (.seq (setE rIdxA eF_2m)
              (.seq (setE rIdxB eF_t) (.seq (setE rIdxC eF_mt) (setE rIdxD eN_2m)))))
        (.seq (xorAndBit1 rIdxA rIdxB rIdxC rIdxD)
          (.base (.seq (setE rTFrame (.reg rTNext)) (clear rBI))))))

/-- Apply `conjGate (.cnot c t)` from frame `rTFrame` into fresh frame `rTNext`,
    then advance `rTFrame := rTNext`. -/
def conjCNOTStmt : ArrStmt NR :=
  let xXor : ArrStmt NR :=
    .seq (.base (.seq (setE rIdxA eF_t) (.seq (setE rIdxB eF_c) (setE rIdxC eN_i))))
      (xorBit1 rIdxA rIdxB rIdxC)
  let xCopy : ArrStmt NR :=
    .seq (.base (.seq (setE rIdxA eF_i) (setE rIdxB eN_i)))
      (copyBit1 rIdxA rIdxB)
  let zXor : ArrStmt NR :=
    .seq (.base (.seq (setE rIdxA eF_mc) (.seq (setE rIdxB eF_mt) (setE rIdxC eN_mi))))
      (xorBit1 rIdxA rIdxB rIdxC)
  let zCopy : ArrStmt NR :=
    .seq (.base (.seq (setE rIdxA eF_mi) (setE rIdxB eN_mi)))
      (copyBit1 rIdxA rIdxB)
  let body : ArrStmt NR :=
    .seq (ifEqArr rBI rCWT xXor xCopy)
      (.seq (ifEqArr rBI rCW1 zXor zCopy) (.base (.inc rBI)))
  .seq (.base (.seq (setE rTNext eF_next) (.seq (clear rBI) (setE rBL (.reg rTM)))))
    (.seq (.whileDec rBL body)
      (.seq (.seq (.base (.seq (setE rIdxA eF_2m) (setE rIdxB eN_2m)))
        (copyBit1 rIdxA rIdxB))
        (.base (.seq (setE rTFrame (.reg rTNext)) (clear rBI)))))


/-! ## 4. Specifications of `conjXStmt`, `conjHStmt`, `conjCNOTStmt` -/

def ConjRegs : List Rg := [rTFrame, rTNext, rBI, rBL, rIdxA, rIdxB, rIdxC, rIdxD]

def AgreeExcept (S : List Rg) (ρ₁ ρ₂ : Regs NR) : Prop :=
  ∀ r, r ∉ S → ρ₂ r = ρ₁ r

theorem agreeExcept_refl (S : List Rg) (ρ : Regs NR) : AgreeExcept S ρ ρ :=
  fun _ _ => rfl

theorem agreeExcept_trans {S : List Rg} {ρ₁ ρ₂ ρ₃ : Regs NR}
    (h1 : AgreeExcept S ρ₁ ρ₂) (h2 : AgreeExcept S ρ₂ ρ₃) : AgreeExcept S ρ₁ ρ₃ :=
  fun r hr => (h2 r hr).trans (h1 r hr)

theorem agreeExcept_setR {S : List Rg} {ρ : Regs NR} {r : Rg} (hr : r ∈ S) (v : Nat) :
    AgreeExcept S ρ (setR ρ r v) :=
  fun _ hx => setR_other ρ v (fun h => hx (h ▸ hr))

theorem clean_of_agreeExcept {S : List Rg} {ρ₁ ρ₂ : Regs NR}
    (hc : Clean ρ₁) (hdisj : ∀ s ∈ scratch, s ∉ S) (ha : AgreeExcept S ρ₁ ρ₂) :
    Clean ρ₂ :=
  fun s hs => (ha s (hdisj s hs)).trans (hc s hs)

private theorem conjRegs_disj_scratch : ∀ s ∈ scratch, s ∉ ConjRegs := by decide

/-- Register invariant for the `conj*Stmt` helpers. -/
def ConjBound (BF : Nat) (ρ : Regs NR) : Prop :=
  Clean ρ ∧ ρ rFlagT = 0 ∧ ρ rFlagF = 0 ∧
  (∀ r ∈ ConjRegs, ρ r ≤ BF)

theorem conjBound_setR {BF : Nat} {ρ : Regs NR} (hb : ConjBound BF ρ)
    {r : Rg} (hr : r ∈ ConjRegs) {v : Nat} (hv : v ≤ BF) :
    ConjBound BF (setR ρ r v) := by
  have hns : r ∉ scratch := fun hs => conjRegs_disj_scratch r hs hr
  have hnt : r ≠ rFlagT := by intro h; subst h; exact absurd hr (by decide)
  have hnf : r ≠ rFlagF := by intro h; subst h; exact absurd hr (by decide)
  refine ⟨hb.1.setR r hns v, ?_, ?_, fun x hx => ?_⟩
  · simp [setR, hnt.symm, hb.2.1]
  · simp [setR, hnf.symm, hb.2.2.1]
  · by_cases hxr : x = r
    · subst hxr; simp [setR, hv]
    · simp [setR, hxr, hb.2.2.2 x hx]

/-- Generic `m`-iteration loop lemma for `whileDec rBL body` building `PartialFrame`. -/
theorem partialFrame_loop_spec {w : List OutSym} (BF Cstep m F : Nat)
    (ρ0 : Regs NR) (p : Pauli m) (xFn zFn : Fin m → Bool)
    (body : ArrStmt NR)
    (hStep : ∀ (k : Nat) (ρ : Regs NR) (pos : Nat) (A : Arrs),
      k < m →
      AgreeExcept ConjRegs ρ0 ρ →
      ConjBound BF ρ →
      ρ rTM = m → ρ rTFrame = F → ρ rTNext = F + (2 * m + 1) → ρ rBI = k →
      PartialFrame m F (F + (2 * m + 1)) k p xFn zFn A →
      ∃ ρ' A',
        AgreeExcept ConjRegs ρ ρ' ∧
        ConjBound BF ρ' ∧
        ρ' rTFrame = F ∧ ρ' rTNext = F + (2 * m + 1) ∧ ρ' rBI = k + 1 ∧ ρ' rBL = ρ rBL ∧
        (∀ j, A' 0 j = A 0 j) ∧
        PartialFrame m F (F + (2 * m + 1)) (k + 1) p xFn zFn A' ∧
        ArrRuns w body ρ pos A ρ' pos A' Cstep []) :
    ∀ (rem k : Nat) (ρ : Regs NR) (pos : Nat) (A : Arrs),
      k + rem = m →
      AgreeExcept ConjRegs ρ0 ρ →
      ConjBound BF ρ →
      ρ rTM = m → ρ rTFrame = F → ρ rTNext = F + (2 * m + 1) →
      ρ rBI = k → ρ rBL = rem →
      PartialFrame m F (F + (2 * m + 1)) k p xFn zFn A →
      ∃ ρ' A',
        AgreeExcept ConjRegs ρ ρ' ∧
        ConjBound BF ρ' ∧
        ρ' rTFrame = F ∧ ρ' rTNext = F + (2 * m + 1) ∧ ρ' rBI = m ∧ ρ' rBL = 0 ∧
        (∀ j, A' 0 j = A 0 j) ∧
        PartialFrame m F (F + (2 * m + 1)) m p xFn zFn A' ∧
        ArrRuns w (.whileDec rBL body) ρ pos A ρ' pos A' (rem * (Cstep + 3) + 2) [] := by
  intro rem
  induction rem with
  | zero =>
    intro k ρ pos A hkm _ hb hm hF hN hI hL hPF
    have hkm' : k = m := by omega
    subst hkm'
    exact ⟨ρ, A, agreeExcept_refl _ _, hb, hF, hN, hI, hL, fun _ => rfl, hPF,
      ⟨2, by omega, ArrExec.whileDecZ hL⟩⟩
  | succ rem ih =>
    intro k ρ pos A hkm hAg0 hb hm hF hN hI hL hPF
    let ρ1 := setR ρ rBL rem
    have hbl_le : rem ≤ BF := Nat.le_trans (by omega) (hb.2.2.2 rBL (by decide))
    have hb1 : ConjBound BF ρ1 := conjBound_setR hb (by decide) hbl_le
    have hAg1 : AgreeExcept ConjRegs ρ ρ1 := agreeExcept_setR (by decide) rem
    have hm1 : ρ1 rTM = m := (hAg1 rTM (by decide)).trans hm
    have hF1 : ρ1 rTFrame = F := by simp [ρ1, setR, Fin.ext_iff, hF]
    have hN1 : ρ1 rTNext = F + (2 * m + 1) := by simp [ρ1, setR, Fin.ext_iff, hN]
    have hI1 : ρ1 rBI = k := by simp [ρ1, setR, Fin.ext_iff, hI]
    have hL1 : ρ1 rBL = rem := setR_same ρ rBL rem
    have hAg01 : AgreeExcept ConjRegs ρ0 ρ1 := agreeExcept_trans hAg0 hAg1
    obtain ⟨ρ2, A2, hAg2, hb2, hF2, hN2, hI2, hL2, hA02, hPF2, hRun2⟩ :=
      hStep k ρ1 pos A (by omega) hAg01 hb1 hm1 hF1 hN1 hI1 hPF
    rw [hL1] at hL2
    have hm2 : ρ2 rTM = m := (hAg2 rTM (by decide)).trans hm1
    obtain ⟨ρ3, A3, hAg3, hb3, hF3, hN3, hI3, hL3, hA03, hPF3, hRun3⟩ :=
      ih (k + 1) ρ2 pos A2 (by omega) (agreeExcept_trans hAg01 hAg2) hb2 hm2 hF2 hN2 hI2 hL2 hPF2
    obtain ⟨c2, hc2, he2⟩ := hRun2
    obtain ⟨c3, hc3, he3⟩ := hRun3
    refine ⟨ρ3, A3, agreeExcept_trans (agreeExcept_trans hAg1 hAg2) hAg3, hb3, hF3, hN3, hI3, hL3,
      fun j => (hA03 j).trans (hA02 j), hPF3,
      ⟨2 + c2 + 1 + c3, ?_, ?_⟩⟩
    · have : (rem + 1) * (Cstep + 3) + 2 = rem * (Cstep + 3) + (Cstep + 3) + 2 := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · simpa using ArrExec.whileDecS hL he2 he3

private theorem good_eF_i : Good eF_i := ⟨by intro r hr; simp [eF_i, Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by decide⟩
private theorem good_eN_i : Good eN_i := ⟨by intro r hr; simp [eN_i, Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by decide⟩
private theorem good_eF_mi : Good eF_mi := ⟨by intro r hr; simp [eF_mi, Ex.regs] at hr; rcases hr with rfl | rfl | rfl <;> decide, by decide⟩
private theorem good_eN_mi : Good eN_mi := ⟨by intro r hr; simp [eN_mi, Ex.regs] at hr; rcases hr with rfl | rfl | rfl <;> decide, by decide⟩
private theorem good_eF_2m : Good eF_2m := ⟨by intro r hr; simp [eF_2m, Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by decide⟩
private theorem good_eN_2m : Good eN_2m := ⟨by intro r hr; simp [eN_2m, Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by decide⟩
private theorem good_eF_t : Good eF_t := ⟨by intro r hr; simp [eF_t, Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by decide⟩
private theorem good_eF_mt : Good eF_mt := ⟨by intro r hr; simp [eF_mt, Ex.regs] at hr; rcases hr with rfl | rfl | rfl <;> decide, by decide⟩
private theorem good_eF_c : Good eF_c := ⟨by intro r hr; simp [eF_c, Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by decide⟩
private theorem good_eF_mc : Good eF_mc := ⟨by intro r hr; simp [eF_mc, Ex.regs] at hr; rcases hr with rfl | rfl | rfl <;> decide, by decide⟩
private theorem good_eF_next : Good eF_next := ⟨by intro r hr; simp [eF_next, Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by decide⟩

private theorem setE_reg_arr {w : List OutSym} (BF : Nat) (r src : Rg)
    (hr : r ∉ scratch) (hsrc : src ∉ scratch) (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hc : Clean ρ) (hsB : ρ src ≤ BF) (hrB : ρ r ≤ BF) :
    ArrRuns w (.base (setE r (.reg src))) ρ pos A (setR ρ r (ρ src)) pos A (cb BF 600 2) [] :=
  setE_arr BF r hr (.reg src) ⟨fun x hx => by simp [Ex.regs] at hx; subst hx; exact hsrc, by simp [Ex.need]⟩
    ρ pos A hc (by simp [Ex.AllLe]; exact hsB) hrB (ρ src) rfl ⟨by simp [Ex.cc], by simp [Ex.dd]⟩

/-- Common setup `setE rTNext eF_next; clear rBI; setE rBL (.reg rTM)` for all three `conj*` stmts. -/
private theorem conjSetup_spec {w : List OutSym} (BF m F : Nat) (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hb : ConjBound BF ρ) (hm : ρ rTM = m) (hSt : ρ rTStride = 2 * m + 1)
    (hF : ρ rTFrame = F) (hBF : F + 4 * m + 10 ≤ BF) :
    ∃ ρ1,
      AgreeExcept ConjRegs ρ ρ1 ∧ ConjBound BF ρ1 ∧
      ρ1 rTFrame = F ∧ ρ1 rTNext = F + (2 * m + 1) ∧ ρ1 rBI = 0 ∧ ρ1 rBL = m ∧
      ArrRuns w (.base (.seq (setE rTNext eF_next) (.seq (clear rBI) (setE rBL (.reg rTM)))))
        ρ pos A ρ1 pos A (cb BF 1300 2) [] := by
  have r1 := setE_arr (w := w) BF rTNext (by decide) eF_next good_eF_next ρ pos A hb.1
    (by simp [eF_next, Ex.AllLe, Ex.eval, hF, hSt]; omega) (hb.2.2.2 rTNext (by decide))
    (F + (2 * m + 1)) (by simp [eF_next, Ex.eval, hF, hSt]) ⟨by decide, by decide⟩
  let ρa := setR ρ rTNext (F + (2 * m + 1))
  have hba : ConjBound BF ρa := conjBound_setR hb (by decide) (by omega)
  have r2 : ArrRuns w (.base (clear rBI)) ρa pos A (setR ρa rBI 0) pos A (10 * BF + 10) [] :=
    ArrRuns.of_base A ((clear_spec (w := w) rBI ρa pos).mono (by
      have := hba.2.2.2 rBI (by decide); omega))
  let ρb := setR ρa rBI 0
  have hbb : ConjBound BF ρb := conjBound_setR hba (by decide) (Nat.zero_le _)
  have hmb : ρb rTM = m := by simp [ρb, ρa, setR, Fin.ext_iff, hm]
  have r3 := setE_reg_arr (w := w) BF rBL rTM (by decide) (by decide) ρb pos A hbb.1
    (by omega) (hbb.2.2.2 rBL (by decide))
  rw [hmb] at r3
  let ρ1 := setR ρb rBL m
  have hb1 : ConjBound BF ρ1 := conjBound_setR hbb (by decide) (by omega)
  have hAg : AgreeExcept ConjRegs ρ ρ1 :=
    agreeExcept_trans (agreeExcept_setR (by decide) _)
      (agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_setR (by decide) _))
  refine ⟨ρ1, hAg, hb1, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ρ1, ρb, ρa, setR, Fin.ext_iff, hF]
  · simp [ρ1, ρb, ρa, setR, Fin.ext_iff]
  · simp [ρ1, ρb, ρa, setR, Fin.ext_iff]
  · dsimp [ρ1]; rw [setR_same]
  · obtain ⟨c1, hc1, he1⟩ := r1
    obtain ⟨c2, hc2, he2⟩ := r2
    obtain ⟨c3, hc3, he3⟩ := r3
    cases he1 with | base he1 =>
    cases he2 with | base he2 =>
    cases he3 with | base he3 =>
    have hSeq := Exec.seq he1 (Exec.seq he2 he3)
    refine ArrRuns.out' (ArrRuns.of_base A ⟨c1 + (c2 + c3), ?_, hSeq⟩) (by simp)
    unfold cb at hc1 hc3 ⊢
    have hB1 : BF + 1 ≤ (BF + 1) ^ 2 := by
      calc BF + 1 = (BF + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (BF + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Common finish `setE rTFrame (.reg rTNext); clear rBI` for all three `conj*` stmts. -/
private theorem conjFinish_spec {w : List OutSym} (BF m F : Nat) (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hb : ConjBound BF ρ) (hN : ρ rTNext = F + (2 * m + 1)) (hBF : F + 4 * m + 10 ≤ BF) :
    ∃ ρ',
      AgreeExcept ConjRegs ρ ρ' ∧ ConjBound BF ρ' ∧
      ρ' rTFrame = F + (2 * m + 1) ∧ ρ' rBI = 0 ∧
      ArrRuns w (.base (.seq (setE rTFrame (.reg rTNext)) (clear rBI)))
        ρ pos A ρ' pos A (cb BF 700 2) [] := by
  have r1 := setE_reg_arr (w := w) BF rTFrame rTNext (by decide) (by decide) ρ pos A hb.1
    (by omega) (hb.2.2.2 rTFrame (by decide))
  rw [hN] at r1
  let ρa := setR ρ rTFrame (F + (2 * m + 1))
  have hba : ConjBound BF ρa := conjBound_setR hb (by decide) (by omega)
  have r2 : ArrRuns w (.base (clear rBI)) ρa pos A (setR ρa rBI 0) pos A (10 * BF + 10) [] :=
    ArrRuns.of_base A ((clear_spec (w := w) rBI ρa pos).mono (by
      have := hba.2.2.2 rBI (by decide); omega))
  let ρ' := setR ρa rBI 0
  have hb' : ConjBound BF ρ' := conjBound_setR hba (by decide) (Nat.zero_le _)
  refine ⟨ρ', agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_setR (by decide) _),
    hb', ?_, setR_same _ _ _, ?_⟩
  · simp [ρ', ρa, setR, Fin.ext_iff]
  · obtain ⟨c1, hc1, he1⟩ := r1
    obtain ⟨c2, hc2, he2⟩ := r2
    cases he1 with | base he1 =>
    cases he2 with | base he2 =>
    refine ArrRuns.out' (ArrRuns.of_base A ⟨c1 + c2, ?_, Exec.seq he1 he2⟩) (by simp)
    unfold cb at hc1 ⊢
    have : BF + 1 ≤ (BF + 1) ^ 2 := by
      calc BF + 1 = (BF + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (BF + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem conjXStmt_spec {w : List OutSym} (BF m F : Nat) (t : Fin m) (p : Pauli m)
    (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hb : ConjBound BF ρ) (hm : ρ rTM = m) (hSt : ρ rTStride = 2 * m + 1)
    (hF : ρ rTFrame = F) (ht : ρ rCWT = t.val) (hP : PauliAt m F p A)
    (hBF : F + 4 * m + 10 ≤ BF) :
    ∃ ρ' A',
      AgreeExcept ConjRegs ρ ρ' ∧ ConjBound BF ρ' ∧
      ρ' rTFrame = F + (2 * m + 1) ∧
      (∀ j, A' 0 j = A 0 j) ∧
      PauliAt m (F + (2 * m + 1)) (conjGate (.x t) p) A' ∧
      ArrRuns w conjXStmt ρ pos A ρ' pos A' ((m + 2) * cb BF 3000 2) [] := by
  unfold conjXStmt
  obtain ⟨ρ1, hAg1, hb1, hF1, hN1, hI1, hL1, hRun1⟩ := conjSetup_spec (w := w) BF m F ρ pos A hb hm hSt hF hBF
  have hm1 : ρ1 rTM = m := (hAg1 rTM (by decide)).trans hm
  have ht1 : ρ1 rCWT = t.val := (hAg1 rCWT (by decide)).trans ht
  have hStep : ∀ (k : Nat) (ρs : Regs NR) (ps : Nat) (As : Arrs),
      k < m → AgreeExcept ConjRegs ρ1 ρs → ConjBound BF ρs →
      ρs rTM = m → ρs rTFrame = F → ρs rTNext = F + (2 * m + 1) → ρs rBI = k →
      PartialFrame m F (F + (2 * m + 1)) k p p.x p.z As →
      ∃ ρs' As',
        AgreeExcept ConjRegs ρs ρs' ∧ ConjBound BF ρs' ∧
        ρs' rTFrame = F ∧ ρs' rTNext = F + (2 * m + 1) ∧ ρs' rBI = k + 1 ∧ ρs' rBL = ρs rBL ∧
        (∀ j, As' 0 j = As 0 j) ∧
        PartialFrame m F (F + (2 * m + 1)) (k + 1) p p.x p.z As' ∧
        ArrRuns w (.seq (.base (.seq (setE rIdxA eF_i) (setE rIdxB eN_i)))
          (.seq (copyBit1 rIdxA rIdxB)
            (.seq (.base (.seq (setE rIdxA eF_mi) (setE rIdxB eN_mi)))
              (.seq (copyBit1 rIdxA rIdxB) (.base (.inc rBI))))))
          ρs ps As ρs' ps As' (cb BF 2600 2) [] := by
    intro k ρs ps As hk _ hbs hms hFs hNs hIs hPF
    have rA1 := setE_arr (w := w) BF rIdxA (by decide) eF_i good_eF_i ρs ps As hbs.1
      (by simp [eF_i, Ex.AllLe, Ex.eval, hFs, hIs]; omega) (hbs.2.2.2 rIdxA (by decide))
      (F + k) (by simp [eF_i, Ex.eval, hFs, hIs]) ⟨by decide, by decide⟩
    let ρa := setR ρs rIdxA (F + k)
    have hba : ConjBound BF ρa := conjBound_setR hbs (by decide) (by omega)
    have rB1 := setE_arr (w := w) BF rIdxB (by decide) eN_i good_eN_i ρa ps As hba.1
      (by dsimp [ρa]; simp [eN_i, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hNs, hIs]; omega)
      (hba.2.2.2 rIdxB (by decide)) (F + (2 * m + 1) + k)
      (by dsimp [ρa]; simp [eN_i, Ex.eval, setR, Fin.ext_iff, hNs, hIs]) ⟨by decide, by decide⟩
    let ρb := setR ρa rIdxB (F + (2 * m + 1) + k)
    have hbb : ConjBound BF ρb := conjBound_setR hba (by decide) (by omega)
    have rC1 := copyBit1_spec (w := w) rIdxA rIdxB ρb ps As
    have hA1v : ρb rIdxA = F + k := by simp [ρb, ρa, setR, Fin.ext_iff]
    have hB1v : ρb rIdxB = F + (2 * m + 1) + k := setR_same _ _ _
    have hAs1 : As 1 (F + k) = p.x ⟨k, hk⟩ := hPF.2.1 ⟨k, hk⟩
    rw [hA1v, hB1v, hAs1] at rC1
    let As1 := setArr1If As (F + (2 * m + 1) + k) (p.x ⟨k, hk⟩)
    have rA2 := setE_arr (w := w) BF rIdxA (by decide) eF_mi good_eF_mi ρb ps As1 hbb.1
      (by dsimp [ρb, ρa]; simp [eF_mi, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hFs, hms, hIs]; omega)
      (hbb.2.2.2 rIdxA (by decide)) (F + m + k)
      (by dsimp [ρb, ρa]; simp [eF_mi, Ex.eval, setR, Fin.ext_iff, hFs, hms, hIs]) ⟨by decide, by decide⟩
    let ρc := setR ρb rIdxA (F + m + k)
    have hbc : ConjBound BF ρc := conjBound_setR hbb (by decide) (by omega)
    have rB2 := setE_arr (w := w) BF rIdxB (by decide) eN_mi good_eN_mi ρc ps As1 hbc.1
      (by dsimp [ρc, ρb, ρa]; simp [eN_mi, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hNs, hms, hIs]; omega)
      (hbc.2.2.2 rIdxB (by decide)) (F + (2 * m + 1) + m + k)
      (by dsimp [ρc, ρb, ρa]; simp [eN_mi, Ex.eval, setR, Fin.ext_iff, hNs, hms, hIs]) ⟨by decide, by decide⟩
    let ρd := setR ρc rIdxB (F + (2 * m + 1) + m + k)
    have hbd : ConjBound BF ρd := conjBound_setR hbc (by decide) (by omega)
    have rC2 := copyBit1_spec (w := w) rIdxA rIdxB ρd ps As1
    have hA2v : ρd rIdxA = F + m + k := by simp [ρd, ρc, setR, Fin.ext_iff]
    have hB2v : ρd rIdxB = F + (2 * m + 1) + m + k := setR_same _ _ _
    have hAs2 : As1 1 (F + m + k) = p.z ⟨k, hk⟩ := by
      dsimp [As1]; rw [setArr1If_get_ne (by omega)]; exact hPF.2.2.1 ⟨k, hk⟩
    rw [hA2v, hB2v, hAs2] at rC2
    let As2 := setArr1If As1 (F + (2 * m + 1) + m + k) (p.z ⟨k, hk⟩)
    have rInc : ArrRuns w (.base (.inc rBI)) ρd ps As2 (setR ρd rBI (k + 1)) ps As2 1 [] := by
      have h := Runs.inc (w := w) rBI ρd ps
      have hId : ρd rBI = k := by simp [ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hIs]
      rw [hId] at h; exact ArrRuns.of_base As2 h
    let ρe := setR ρd rBI (k + 1)
    have hbe : ConjBound BF ρe := conjBound_setR hbd (by decide) (by omega)
    have hAg : AgreeExcept ConjRegs ρs ρe :=
      agreeExcept_trans (agreeExcept_setR (by decide) _)
        (agreeExcept_trans (agreeExcept_setR (by decide) _)
          (agreeExcept_trans (agreeExcept_setR (by decide) _)
            (agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_setR (by decide) _))))
    have hBase1 : ArrRuns w (.base (.seq (setE rIdxA eF_i) (setE rIdxB eN_i))) ρs ps As ρb ps As (cb BF 1200 2) [] := by
      obtain ⟨c1, hc1, he1⟩ := rA1; obtain ⟨c2, hc2, he2⟩ := rB1
      cases he1 with | base he1 => cases he2 with | base he2 =>
      exact ArrRuns.out' (ArrRuns.of_base As ⟨c1 + c2, by unfold cb at hc1 hc2 ⊢; omega, Exec.seq he1 he2⟩) (by simp)
    have hBase2 : ArrRuns w (.base (.seq (setE rIdxA eF_mi) (setE rIdxB eN_mi))) ρb ps As1 ρd ps As1 (cb BF 1200 2) [] := by
      obtain ⟨c1, hc1, he1⟩ := rA2; obtain ⟨c2, hc2, he2⟩ := rB2
      cases he1 with | base he1 => cases he2 with | base he2 =>
      exact ArrRuns.out' (ArrRuns.of_base As1 ⟨c1 + c2, by unfold cb at hc1 hc2 ⊢; omega, Exec.seq he1 he2⟩) (by simp)
    refine ⟨ρe, As2, hAg, hbe, ?_, ?_, setR_same _ _ _, ?_, fun j => by dsimp [As2, As1]; rw [setArr1If_arr0, setArr1If_arr0],
      partialFrame_step hPF hk, ?_⟩
    · simp [ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hFs]
    · simp [ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hNs]
    · simp [ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff]
    · have hAll := hBase1.seq (rC1.seq (hBase2.seq (rC2.seq rInc)))
      refine ArrRuns.out' (hAll.mono ?_) (by simp)
      unfold cb
      have : BF + 1 ≤ (BF + 1) ^ 2 := by
        calc BF + 1 = (BF + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (BF + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  obtain ⟨ρ2, A2, hAg2, hb2, hF2, hN2, _, _, hA02, hPF2, hLoop⟩ :=
    partialFrame_loop_spec BF (cb BF 2600 2) m F ρ1 p p.x p.z _ hStep m 0 ρ1 pos A
      (Nat.zero_add m) (agreeExcept_refl _ _) hb1 hm1 hF1 hN1 hI1 hL1 (partialFrame_init hP p.x p.z)
  have hm2 : ρ2 rTM = m := (hAg2 rTM (by decide)).trans hm1
  have ht2 : ρ2 rCWT = t.val := (hAg2 rCWT (by decide)).trans ht1
  -- Sign update: xor (A2 1 (F + 2*m)) (A2 1 (F + m + t)) -> A2 1 (F' + 2*m)
  have rSA := setE_arr (w := w) BF rIdxA (by decide) eF_2m good_eF_2m ρ2 pos A2 hb2.1
    (by simp [eF_2m, Ex.AllLe, Ex.eval, hF2, hm2]; omega) (hb2.2.2.2 rIdxA (by decide))
    (F + 2 * m) (by simp [eF_2m, Ex.eval, hF2, hm2]) ⟨by decide, by decide⟩
  let ρ2a := setR ρ2 rIdxA (F + 2 * m)
  have hb2a : ConjBound BF ρ2a := conjBound_setR hb2 (by decide) (by omega)
  have rSB := setE_arr (w := w) BF rIdxB (by decide) eF_mt good_eF_mt ρ2a pos A2 hb2a.1
    (by dsimp [ρ2a]; simp [eF_mt, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hF2, hm2, ht2]; omega)
    (hb2a.2.2.2 rIdxB (by decide)) (F + m + t.val)
    (by dsimp [ρ2a]; simp [eF_mt, Ex.eval, setR, Fin.ext_iff, hF2, hm2, ht2]) ⟨by decide, by decide⟩
  let ρ2b := setR ρ2a rIdxB (F + m + t.val)
  have hb2b : ConjBound BF ρ2b := conjBound_setR hb2a (by decide) (by omega)
  have rSC := setE_arr (w := w) BF rIdxC (by decide) eN_2m good_eN_2m ρ2b pos A2 hb2b.1
    (by dsimp [ρ2b, ρ2a]; simp [eN_2m, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hN2, hm2]; omega)
    (hb2b.2.2.2 rIdxC (by decide)) (F + (2 * m + 1) + 2 * m)
    (by dsimp [ρ2b, ρ2a]; simp [eN_2m, Ex.eval, setR, Fin.ext_iff, hN2, hm2]) ⟨by decide, by decide⟩
  let ρ2c := setR ρ2b rIdxC (F + (2 * m + 1) + 2 * m)
  have hb2c : ConjBound BF ρ2c := conjBound_setR hb2b (by decide) (by omega)
  have rBaseS : ArrRuns w (.base (.seq (setE rIdxA eF_2m) (.seq (setE rIdxB eF_mt) (setE rIdxC eN_2m))))
      ρ2 pos A2 ρ2c pos A2 (cb BF 1800 2) [] := by
    obtain ⟨c1, hc1, he1⟩ := rSA; obtain ⟨c2, hc2, he2⟩ := rSB; obtain ⟨c3, hc3, he3⟩ := rSC
    cases he1 with | base he1 => cases he2 with | base he2 => cases he3 with | base he3 =>
    exact ArrRuns.out' (ArrRuns.of_base A2 ⟨c1 + (c2 + c3), by unfold cb at hc1 hc2 hc3 ⊢; omega,
      Exec.seq he1 (Exec.seq he2 he3)⟩) (by simp)
  have rXor := xorBit1_spec (w := w) rIdxA rIdxB rIdxC ρ2c pos A2
  have hAv : ρ2c rIdxA = F + 2 * m := by simp [ρ2c, ρ2b, ρ2a, setR, Fin.ext_iff]
  have hBv : ρ2c rIdxB = F + m + t.val := by simp [ρ2c, ρ2b, setR, Fin.ext_iff]
  have hCv : ρ2c rIdxC = F + (2 * m + 1) + 2 * m := setR_same _ _ _
  have hS1 : A2 1 (F + 2 * m) = p.sign := hPF2.2.2.2.1
  have hS2 : A2 1 (F + m + t.val) = p.z t := hPF2.2.2.1 t
  rw [hAv, hBv, hCv, hS1, hS2] at rXor
  let A3 := setArr1If A2 (F + (2 * m + 1) + 2 * m) (xor p.sign (p.z t))
  have hN2c : ρ2c rTNext = F + (2 * m + 1) := by simp [ρ2c, ρ2b, ρ2a, setR, Fin.ext_iff, hN2]
  obtain ⟨ρ3, hAg3, hb3, hF3, _, hFin⟩ := conjFinish_spec (w := w) BF m F ρ2c pos A3 hb2c hN2c hBF
  have hAgAll : AgreeExcept ConjRegs ρ ρ3 :=
    agreeExcept_trans hAg1 (agreeExcept_trans hAg2
      (agreeExcept_trans (agreeExcept_setR (by decide) _)
        (agreeExcept_trans (agreeExcept_setR (by decide) _)
          (agreeExcept_trans (agreeExcept_setR (by decide) _) hAg3))))
  refine ⟨ρ3, A3, hAgAll, hb3, hF3, fun j => by dsimp [A3]; rw [setArr1If_arr0]; exact hA02 j,
    partialFrame_finish hPF2, ?_⟩
  have hAll := hRun1.seq (hLoop.seq (rBaseS.seq (rXor.seq hFin)))
  refine ArrRuns.out' (hAll.mono ?_) (by simp)
  have hB1 : BF + 1 ≤ (BF + 1) ^ 2 := by
    calc BF + 1 = (BF + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (BF + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
  have hStepLe : m * (cb BF 2600 2 + 3) + 2 ≤ m * cb BF 3000 2 + 2 := by
    have : cb BF 2600 2 + 3 ≤ cb BF 3000 2 := by unfold cb; omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_left m this) 2
  have hMul : (m + 2) * cb BF 3000 2 = m * cb BF 3000 2 + 2 * cb BF 3000 2 := by
    rw [Nat.add_mul]
  rw [hMul]
  have hRest : cb BF 1300 2 + 2 + cb BF 1800 2 + (2 * (F + 2 * m) + 2 * (F + m + t.val) + 2 * (F + (2 * m + 1) + 2 * m) + 16) + cb BF 700 2 ≤ 2 * cb BF 3000 2 := by
    unfold cb; omega
  omega

private theorem copyPair1_spec {w : List OutSym} (BF : Nat) (e1 e2 : Ex NR)
    (hg1 : Good e1) (hg2 : Good e2)
    (hc1 : e1.cc + 20 ≤ 600 ∧ e1.dd ≤ 2) (hc2 : e2.cc + 20 ≤ 600 ∧ e2.dd ≤ 2)
    (ρ : Regs NR) (pos : Nat) (A : Arrs) (hb : ConjBound BF ρ)
    (v1 v2 : Nat) (hl1 : e1.AllLe ρ BF) (he1 : e1.eval ρ = v1) (hv1 : v1 ≤ BF)
    (hl2 : e2.AllLe (setR ρ rIdxA v1) BF) (he2 : e2.eval (setR ρ rIdxA v1) = v2) (hv2 : v2 ≤ BF) :
    ∃ ρ',
      AgreeExcept ConjRegs ρ ρ' ∧ ConjBound BF ρ' ∧
      ρ' rTFrame = ρ rTFrame ∧ ρ' rTNext = ρ rTNext ∧ ρ' rBI = ρ rBI ∧ ρ' rBL = ρ rBL ∧
      ArrRuns w (.seq (.base (.seq (setE rIdxA e1) (setE rIdxB e2))) (copyBit1 rIdxA rIdxB))
        ρ pos A ρ' pos (setArr1If A v2 (A 1 v1)) (cb BF 1250 2) [] := by
  have rA := setE_arr (w := w) BF rIdxA (by decide) e1 hg1 ρ pos A hb.1 hl1
    (hb.2.2.2 rIdxA (by decide)) v1 he1 hc1
  let ρa := setR ρ rIdxA v1
  have hba : ConjBound BF ρa := conjBound_setR hb (by decide) hv1
  have rB := setE_arr (w := w) BF rIdxB (by decide) e2 hg2 ρa pos A hba.1 hl2
    (hba.2.2.2 rIdxB (by decide)) v2 he2 hc2
  let ρb := setR ρa rIdxB v2
  have hbb : ConjBound BF ρb := conjBound_setR hba (by decide) hv2
  have rC := copyBit1_spec (w := w) rIdxA rIdxB ρb pos A
  have hAv : ρb rIdxA = v1 := by simp [ρb, ρa, setR, Fin.ext_iff]
  have hBv : ρb rIdxB = v2 := setR_same _ _ _
  rw [hAv, hBv] at rC
  have hBase : ArrRuns w (.base (.seq (setE rIdxA e1) (setE rIdxB e2))) ρ pos A ρb pos A (cb BF 1200 2) [] := by
    obtain ⟨c1, hc1', he1'⟩ := rA; obtain ⟨c2, hc2', he2'⟩ := rB
    cases he1' with | base he1' => cases he2' with | base he2' =>
    exact ArrRuns.out' (ArrRuns.of_base A ⟨c1 + c2, by unfold cb at hc1' hc2' ⊢; omega, Exec.seq he1' he2'⟩) (by simp)
  refine ⟨ρb, agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_setR (by decide) _), hbb,
    by simp [ρb, ρa, setR, Fin.ext_iff], by simp [ρb, ρa, setR, Fin.ext_iff],
    by simp [ρb, ρa, setR, Fin.ext_iff], by simp [ρb, ρa, setR, Fin.ext_iff],
    ArrRuns.out' ((hBase.seq rC).mono ?_) (by simp)⟩
  have hB1 : BF + 1 ≤ (BF + 1) ^ 2 := by
    calc BF + 1 = (BF + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (BF + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold cb; omega

private theorem xorPair1_spec {w : List OutSym} (BF : Nat) (e1 e2 e3 : Ex NR)
    (hg1 : Good e1) (hg2 : Good e2) (hg3 : Good e3)
    (hc1 : e1.cc + 20 ≤ 600 ∧ e1.dd ≤ 2) (hc2 : e2.cc + 20 ≤ 600 ∧ e2.dd ≤ 2)
    (hc3 : e3.cc + 20 ≤ 600 ∧ e3.dd ≤ 2)
    (ρ : Regs NR) (pos : Nat) (A : Arrs) (hb : ConjBound BF ρ)
    (v1 v2 v3 : Nat)
    (hl1 : e1.AllLe ρ BF) (he1 : e1.eval ρ = v1) (hv1 : v1 ≤ BF)
    (hl2 : e2.AllLe (setR ρ rIdxA v1) BF) (he2 : e2.eval (setR ρ rIdxA v1) = v2) (hv2 : v2 ≤ BF)
    (hl3 : e3.AllLe (setR (setR ρ rIdxA v1) rIdxB v2) BF)
    (he3 : e3.eval (setR (setR ρ rIdxA v1) rIdxB v2) = v3) (hv3 : v3 ≤ BF) :
    ∃ ρ',
      AgreeExcept ConjRegs ρ ρ' ∧ ConjBound BF ρ' ∧
      ρ' rTFrame = ρ rTFrame ∧ ρ' rTNext = ρ rTNext ∧ ρ' rBI = ρ rBI ∧ ρ' rBL = ρ rBL ∧
      ArrRuns w (.seq (.base (.seq (setE rIdxA e1) (.seq (setE rIdxB e2) (setE rIdxC e3))))
          (xorBit1 rIdxA rIdxB rIdxC))
        ρ pos A ρ' pos (setArr1If A v3 (xor (A 1 v1) (A 1 v2))) (cb BF 1850 2) [] := by
  have rA := setE_arr (w := w) BF rIdxA (by decide) e1 hg1 ρ pos A hb.1 hl1
    (hb.2.2.2 rIdxA (by decide)) v1 he1 hc1
  let ρa := setR ρ rIdxA v1
  have hba : ConjBound BF ρa := conjBound_setR hb (by decide) hv1
  have rB := setE_arr (w := w) BF rIdxB (by decide) e2 hg2 ρa pos A hba.1 hl2
    (hba.2.2.2 rIdxB (by decide)) v2 he2 hc2
  let ρb := setR ρa rIdxB v2
  have hbb : ConjBound BF ρb := conjBound_setR hba (by decide) hv2
  have rC := setE_arr (w := w) BF rIdxC (by decide) e3 hg3 ρb pos A hbb.1 hl3
    (hbb.2.2.2 rIdxC (by decide)) v3 he3 hc3
  let ρc := setR ρb rIdxC v3
  have hbc : ConjBound BF ρc := conjBound_setR hbb (by decide) hv3
  have rX := xorBit1_spec (w := w) rIdxA rIdxB rIdxC ρc pos A
  have hAv : ρc rIdxA = v1 := by simp [ρc, ρb, ρa, setR, Fin.ext_iff]
  have hBv : ρc rIdxB = v2 := by simp [ρc, ρb, setR, Fin.ext_iff]
  have hCv : ρc rIdxC = v3 := setR_same _ _ _
  rw [hAv, hBv, hCv] at rX
  have hBase : ArrRuns w (.base (.seq (setE rIdxA e1) (.seq (setE rIdxB e2) (setE rIdxC e3))))
      ρ pos A ρc pos A (cb BF 1800 2) [] := by
    obtain ⟨c1, hc1', he1'⟩ := rA; obtain ⟨c2, hc2', he2'⟩ := rB; obtain ⟨c3, hc3', he3'⟩ := rC
    cases he1' with | base he1' => cases he2' with | base he2' => cases he3' with | base he3' =>
    exact ArrRuns.out' (ArrRuns.of_base A ⟨c1 + (c2 + c3), by unfold cb at hc1' hc2' hc3' ⊢; omega,
      Exec.seq he1' (Exec.seq he2' he3')⟩) (by simp)
  refine ⟨ρc, agreeExcept_trans (agreeExcept_setR (by decide) _)
      (agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_setR (by decide) _)), hbc,
    by simp [ρc, ρb, ρa, setR, Fin.ext_iff], by simp [ρc, ρb, ρa, setR, Fin.ext_iff],
    by simp [ρc, ρb, ρa, setR, Fin.ext_iff], by simp [ρc, ρb, ρa, setR, Fin.ext_iff],
    ArrRuns.out' ((hBase.seq rX).mono ?_) (by simp)⟩
  have hB1 : BF + 1 ≤ (BF + 1) ^ 2 := by
    calc BF + 1 = (BF + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (BF + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold cb; omega

private def conjHBody : ArrStmt NR :=
  let swapBody : ArrStmt NR :=
    .seq (.seq (.base (.seq (setE rIdxA eF_mi) (setE rIdxB eN_i))) (copyBit1 rIdxA rIdxB))
      (.seq (.base (.seq (setE rIdxA eF_i) (setE rIdxB eN_mi))) (copyBit1 rIdxA rIdxB))
  let copyBody : ArrStmt NR :=
    .seq (.seq (.base (.seq (setE rIdxA eF_i) (setE rIdxB eN_i))) (copyBit1 rIdxA rIdxB))
      (.seq (.base (.seq (setE rIdxA eF_mi) (setE rIdxB eN_mi))) (copyBit1 rIdxA rIdxB))
  .seq (ifEqArr rBI rCWT swapBody copyBody) (.base (.inc rBI))

private theorem conjHStep_spec {w : List OutSym} (BF m F : Nat) (t : Fin m) (p : Pauli m)
    (k : Nat) (ρs : Regs NR) (ps : Nat) (As : Arrs)
    (hk : k < m) (hbs : ConjBound BF ρs)
    (hms : ρs rTM = m) (hFs : ρs rTFrame = F) (hNs : ρs rTNext = F + (2 * m + 1))
    (hIs : ρs rBI = k) (hts : ρs rCWT = t.val)
    (hBF : F + 4 * m + 10 ≤ BF)
    (hPF : PartialFrame m F (F + (2 * m + 1)) k p
      (fun i => if i = t then p.z t else p.x i)
      (fun i => if i = t then p.x t else p.z i) As) :
    ∃ ρs' As',
      AgreeExcept ConjRegs ρs ρs' ∧ ConjBound BF ρs' ∧
      ρs' rTFrame = F ∧ ρs' rTNext = F + (2 * m + 1) ∧ ρs' rBI = k + 1 ∧ ρs' rBL = ρs rBL ∧
      (∀ j, As' 0 j = As 0 j) ∧
      PartialFrame m F (F + (2 * m + 1)) (k + 1) p
        (fun i => if i = t then p.z t else p.x i)
        (fun i => if i = t then p.x t else p.z i) As' ∧
      ArrRuns w conjHBody ρs ps As ρs' ps As' (cb BF 3500 2) [] := by
  let xFn : Fin m → Bool := fun i => if i = t then p.z t else p.x i
  let zFn : Fin m → Bool := fun i => if i = t then p.x t else p.z i
  let As1 := setArr1If As (F + (2 * m + 1) + k) (xFn ⟨k, hk⟩)
  let As2 := setArr1If As1 (F + (2 * m + 1) + m + k) (zFn ⟨k, hk⟩)
  have hBranch : ∃ ρb,
      AgreeExcept ConjRegs ρs ρb ∧ ConjBound BF ρb ∧
      ρb rTFrame = F ∧ ρb rTNext = F + (2 * m + 1) ∧ ρb rBI = k ∧ ρb rBL = ρs rBL ∧
      ArrRuns w (ifEqArr rBI rCWT
          (.seq (.seq (.base (.seq (setE rIdxA eF_mi) (setE rIdxB eN_i))) (copyBit1 rIdxA rIdxB))
            (.seq (.base (.seq (setE rIdxA eF_i) (setE rIdxB eN_mi))) (copyBit1 rIdxA rIdxB)))
          (.seq (.seq (.base (.seq (setE rIdxA eF_i) (setE rIdxB eN_i))) (copyBit1 rIdxA rIdxB))
            (.seq (.base (.seq (setE rIdxA eF_mi) (setE rIdxB eN_mi))) (copyBit1 rIdxA rIdxB))))
        ρs ps As ρb ps As2 (cb BF 3000 2) [] := by
    by_cases hkt : k = t.val
    · have hkf : (⟨k, hk⟩ : Fin m) = t := Fin.ext hkt
      have hx : As 1 (F + m + k) = xFn ⟨k, hk⟩ := by
        rw [hPF.2.2.1 ⟨k, hk⟩]; simp [xFn, hkf]
      have hz : As1 1 (F + k) = zFn ⟨k, hk⟩ := by
        dsimp [As1]; rw [setArr1If_get_ne (by omega), hPF.2.1 ⟨k, hk⟩]; simp [zFn, hkf]
      obtain ⟨ρa, hAga, hba, hFa, hNa, hIa, hLa, rP1⟩ := copyPair1_spec (w := w) BF eF_mi eN_i
        good_eF_mi good_eN_i ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ρs ps As hbs
        (F + m + k) (F + (2 * m + 1) + k)
        (by simp [eF_mi, Ex.AllLe, Ex.eval, hFs, hms, hIs]; omega) (by simp [eF_mi, Ex.eval, hFs, hms, hIs]) (by omega)
        (by simp [eN_i, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hNs, hIs]; omega)
        (by simp [eN_i, Ex.eval, setR, Fin.ext_iff, hNs, hIs]) (by omega)
      rw [hx] at rP1
      have hma : ρa rTM = m := (hAga rTM (by decide)).trans hms
      rw [hFs] at hFa; rw [hNs] at hNa; rw [hIs] at hIa
      obtain ⟨ρb, hAgb, hbb, hFb, hNb, hIb, hLb, rP2⟩ := copyPair1_spec (w := w) BF eF_i eN_mi
        good_eF_i good_eN_mi ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ρa ps As1 hba
        (F + k) (F + (2 * m + 1) + m + k)
        (by simp [eF_i, Ex.AllLe, Ex.eval, hFa, hIa]; omega) (by simp [eF_i, Ex.eval, hFa, hIa]) (by omega)
        (by simp [eN_mi, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hNa, hma, hIa]; omega)
        (by simp [eN_mi, Ex.eval, setR, Fin.ext_iff, hNa, hma, hIa]) (by omega)
      rw [hz] at rP2
      rw [hFa] at hFb; rw [hNa] at hNb; rw [hIa] at hIb; rw [hLa] at hLb
      refine ⟨ρb, agreeExcept_trans hAga hAgb, hbb, hFb, hNb, hIb, hLb,
        (ifEqArr_spec (w := w) BF (cb BF 2500 2) rBI rCWT (by decide) (by decide) _ _
          ρs ρb ps ps As As2 [] hbs.1 (by omega) (by omega) hbs.2.1 hbs.2.2.1 hbb.2.1 hbb.2.2.1
          (by simp only [hIs, hts, hkt, ↓reduceIte]; exact ArrRuns.out' ((rP1.seq rP2).mono (by unfold cb; omega)) (by simp))).mono ?_⟩
      unfold cb; have := one_le_pw BF 2; omega
    · have hkf : (⟨k, hk⟩ : Fin m) ≠ t := fun h => hkt (congrArg Fin.val h)
      have hx : As 1 (F + k) = xFn ⟨k, hk⟩ := by
        rw [hPF.2.1 ⟨k, hk⟩]; simp [xFn, hkf]
      have hz : As1 1 (F + m + k) = zFn ⟨k, hk⟩ := by
        dsimp [As1]; rw [setArr1If_get_ne (by omega), hPF.2.2.1 ⟨k, hk⟩]; simp [zFn, hkf]
      obtain ⟨ρa, hAga, hba, hFa, hNa, hIa, hLa, rP1⟩ := copyPair1_spec (w := w) BF eF_i eN_i
        good_eF_i good_eN_i ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ρs ps As hbs
        (F + k) (F + (2 * m + 1) + k)
        (by simp [eF_i, Ex.AllLe, Ex.eval, hFs, hIs]; omega) (by simp [eF_i, Ex.eval, hFs, hIs]) (by omega)
        (by simp [eN_i, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hNs, hIs]; omega)
        (by simp [eN_i, Ex.eval, setR, Fin.ext_iff, hNs, hIs]) (by omega)
      rw [hx] at rP1
      have hma : ρa rTM = m := (hAga rTM (by decide)).trans hms
      rw [hFs] at hFa; rw [hNs] at hNa; rw [hIs] at hIa
      obtain ⟨ρb, hAgb, hbb, hFb, hNb, hIb, hLb, rP2⟩ := copyPair1_spec (w := w) BF eF_mi eN_mi
        good_eF_mi good_eN_mi ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ρa ps As1 hba
        (F + m + k) (F + (2 * m + 1) + m + k)
        (by simp [eF_mi, Ex.AllLe, Ex.eval, hFa, hma, hIa]; omega) (by simp [eF_mi, Ex.eval, hFa, hma, hIa]) (by omega)
        (by simp [eN_mi, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hNa, hma, hIa]; omega)
        (by simp [eN_mi, Ex.eval, setR, Fin.ext_iff, hNa, hma, hIa]) (by omega)
      rw [hz] at rP2
      rw [hFa] at hFb; rw [hNa] at hNb; rw [hIa] at hIb; rw [hLa] at hLb
      refine ⟨ρb, agreeExcept_trans hAga hAgb, hbb, hFb, hNb, hIb, hLb,
        (ifEqArr_spec (w := w) BF (cb BF 2500 2) rBI rCWT (by decide) (by decide) _ _
          ρs ρb ps ps As As2 [] hbs.1 (by omega) (by omega) hbs.2.1 hbs.2.2.1 hbb.2.1 hbb.2.2.1
          (by simp only [hIs, hts, hkt, ↓reduceIte]; exact ArrRuns.out' ((rP1.seq rP2).mono (by unfold cb; omega)) (by simp))).mono ?_⟩
      unfold cb; have := one_le_pw BF 2; omega
  obtain ⟨ρb, hAgb, hbb, hFb, hNb, hIb, hLb, rBr⟩ := hBranch
  have rInc : ArrRuns w (.base (.inc rBI)) ρb ps As2 (setR ρb rBI (k + 1)) ps As2 1 [] := by
    have h := Runs.inc (w := w) rBI ρb ps; rw [hIb] at h; exact ArrRuns.of_base As2 h
  let ρc := setR ρb rBI (k + 1)
  have hbc : ConjBound BF ρc := conjBound_setR hbb (by decide) (by omega)
  refine ⟨ρc, As2, agreeExcept_trans hAgb (agreeExcept_setR (by decide) _), hbc,
    by simp [ρc, setR, Fin.ext_iff, hFb], by simp [ρc, setR, Fin.ext_iff, hNb], setR_same _ _ _,
    by simp [ρc, setR, Fin.ext_iff, hLb],
    fun j => by dsimp [As2, As1]; rw [setArr1If_arr0, setArr1If_arr0],
    partialFrame_step hPF hk,
    ArrRuns.out' ((rBr.seq rInc).mono (by unfold cb; have := one_le_pw BF 2; omega)) (by simp)⟩

theorem conjHStmt_spec {w : List OutSym} (BF m F : Nat) (t : Fin m) (p : Pauli m)
    (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hb : ConjBound BF ρ) (hm : ρ rTM = m) (hSt : ρ rTStride = 2 * m + 1)
    (hF : ρ rTFrame = F) (ht : ρ rCWT = t.val) (hP : PauliAt m F p A)
    (hBF : F + 4 * m + 10 ≤ BF) :
    ∃ ρ' A',
      AgreeExcept ConjRegs ρ ρ' ∧ ConjBound BF ρ' ∧
      ρ' rTFrame = F + (2 * m + 1) ∧
      (∀ j, A' 0 j = A 0 j) ∧
      PauliAt m (F + (2 * m + 1)) (conjGate (.h t) p) A' ∧
      ArrRuns w conjHStmt ρ pos A ρ' pos A' ((m + 2) * cb BF 4000 2) [] := by
  let xFn : Fin m → Bool := fun i => if i = t then p.z t else p.x i
  let zFn : Fin m → Bool := fun i => if i = t then p.x t else p.z i
  obtain ⟨ρ1, hAg1, hb1, hF1, hN1, hI1, hL1, hRun1⟩ := conjSetup_spec (w := w) BF m F ρ pos A hb hm hSt hF hBF
  have hm1 : ρ1 rTM = m := (hAg1 rTM (by decide)).trans hm
  have ht1 : ρ1 rCWT = t.val := (hAg1 rCWT (by decide)).trans ht
  obtain ⟨ρ2, A2, hAg2, hb2, hF2, hN2, _, _, hA02, hPF2, hLoop⟩ :=
    partialFrame_loop_spec BF (cb BF 3500 2) m F ρ1 p xFn zFn conjHBody
      (fun k ρs ps As hk hAgs hbs hms hFs hNs hIs hPF =>
        conjHStep_spec BF m F t p k ρs ps As hk hbs hms hFs hNs hIs
          ((hAgs rCWT (by decide)).trans ht1) hBF hPF)
      m 0 ρ1 pos A (Nat.zero_add m) (agreeExcept_refl _ _) hb1 hm1 hF1 hN1 hI1 hL1
      (partialFrame_init hP xFn zFn)
  have hm2 : ρ2 rTM = m := (hAg2 rTM (by decide)).trans hm1
  have ht2 : ρ2 rCWT = t.val := (hAg2 rCWT (by decide)).trans ht1
  have rSA := setE_arr (w := w) BF rIdxA (by decide) eF_2m good_eF_2m ρ2 pos A2 hb2.1
    (by simp [eF_2m, Ex.AllLe, Ex.eval, hF2, hm2]; omega) (hb2.2.2.2 rIdxA (by decide))
    (F + 2 * m) (by simp [eF_2m, Ex.eval, hF2, hm2]) ⟨by decide, by decide⟩
  let ρ2a := setR ρ2 rIdxA (F + 2 * m)
  have hb2a : ConjBound BF ρ2a := conjBound_setR hb2 (by decide) (by omega)
  have rSB := setE_arr (w := w) BF rIdxB (by decide) eF_t good_eF_t ρ2a pos A2 hb2a.1
    (by simp [ρ2a, eF_t, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hF2, ht2]; omega)
    (hb2a.2.2.2 rIdxB (by decide)) (F + t.val)
    (by simp [ρ2a, eF_t, Ex.eval, setR, Fin.ext_iff, hF2, ht2]) ⟨by decide, by decide⟩
  let ρ2b := setR ρ2a rIdxB (F + t.val)
  have hb2b : ConjBound BF ρ2b := conjBound_setR hb2a (by decide) (by omega)
  have rSC := setE_arr (w := w) BF rIdxC (by decide) eF_mt good_eF_mt ρ2b pos A2 hb2b.1
    (by simp [ρ2b, ρ2a, eF_mt, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hF2, hm2, ht2]; omega)
    (hb2b.2.2.2 rIdxC (by decide)) (F + m + t.val)
    (by simp [ρ2b, ρ2a, eF_mt, Ex.eval, setR, Fin.ext_iff, hF2, hm2, ht2]) ⟨by decide, by decide⟩
  let ρ2c := setR ρ2b rIdxC (F + m + t.val)
  have hb2c : ConjBound BF ρ2c := conjBound_setR hb2b (by decide) (by omega)
  have rSD := setE_arr (w := w) BF rIdxD (by decide) eN_2m good_eN_2m ρ2c pos A2 hb2c.1
    (by simp [ρ2c, ρ2b, ρ2a, eN_2m, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hN2, hm2]; omega)
    (hb2c.2.2.2 rIdxD (by decide)) (F + (2 * m + 1) + 2 * m)
    (by simp [ρ2c, ρ2b, ρ2a, eN_2m, Ex.eval, setR, Fin.ext_iff, hN2, hm2]) ⟨by decide, by decide⟩
  let ρ2d := setR ρ2c rIdxD (F + (2 * m + 1) + 2 * m)
  have hb2d : ConjBound BF ρ2d := conjBound_setR hb2c (by decide) (by omega)
  have rBaseS : ArrRuns w (.base (.seq (setE rIdxA eF_2m)
      (.seq (setE rIdxB eF_t) (.seq (setE rIdxC eF_mt) (setE rIdxD eN_2m)))))
      ρ2 pos A2 ρ2d pos A2 (cb BF 2400 2) [] := by
    obtain ⟨c1, hc1, he1⟩ := rSA; obtain ⟨c2, hc2, he2⟩ := rSB
    obtain ⟨c3, hc3, he3⟩ := rSC; obtain ⟨c4, hc4, he4⟩ := rSD
    cases he1 with | base he1 => cases he2 with | base he2 =>
    cases he3 with | base he3 => cases he4 with | base he4 =>
    exact ArrRuns.out' (ArrRuns.of_base A2 ⟨c1 + (c2 + (c3 + c4)), by unfold cb at hc1 hc2 hc3 hc4 ⊢; omega,
      Exec.seq he1 (Exec.seq he2 (Exec.seq he3 he4))⟩) (by simp)
  have rXA := xorAndBit1_spec (w := w) rIdxA rIdxB rIdxC rIdxD ρ2d pos A2
  have hAv : ρ2d rIdxA = F + 2 * m := by simp [ρ2d, ρ2c, ρ2b, ρ2a, setR, Fin.ext_iff]
  have hBv : ρ2d rIdxB = F + t.val := by simp [ρ2d, ρ2c, ρ2b, setR, Fin.ext_iff]
  have hCv : ρ2d rIdxC = F + m + t.val := by simp [ρ2d, ρ2c, setR, Fin.ext_iff]
  have hDv : ρ2d rIdxD = F + (2 * m + 1) + 2 * m := setR_same _ _ _
  rw [hAv, hBv, hCv, hDv, hPF2.2.2.2.1, hPF2.2.1 t, hPF2.2.2.1 t] at rXA
  let A3 := setArr1If A2 (F + (2 * m + 1) + 2 * m) (xor p.sign (p.x t && p.z t))
  have hN2d : ρ2d rTNext = F + (2 * m + 1) := by simp [ρ2d, ρ2c, ρ2b, ρ2a, setR, Fin.ext_iff, hN2]
  obtain ⟨ρ3, hAg3, hb3, hF3, _, hFin⟩ := conjFinish_spec (w := w) BF m F ρ2d pos A3 hb2d hN2d hBF
  have hAgAll : AgreeExcept ConjRegs ρ ρ3 :=
    agreeExcept_trans hAg1 (agreeExcept_trans hAg2
      (agreeExcept_trans (agreeExcept_setR (by decide) _)
        (agreeExcept_trans (agreeExcept_setR (by decide) _)
          (agreeExcept_trans (agreeExcept_setR (by decide) _)
            (agreeExcept_trans (agreeExcept_setR (by decide) _) hAg3)))))
  refine ⟨ρ3, A3, hAgAll, hb3, hF3, fun j => by dsimp [A3]; rw [setArr1If_arr0]; exact hA02 j,
    partialFrame_finish hPF2, ?_⟩
  have hAll := hRun1.seq (hLoop.seq (rBaseS.seq (rXA.seq hFin)))
  refine ArrRuns.out' (hAll.mono ?_) (by simp)
  have hB1 : BF + 1 ≤ (BF + 1) ^ 2 := by
    calc BF + 1 = (BF + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (BF + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
  have hStepLe : m * (cb BF 3500 2 + 3) + 2 ≤ m * cb BF 4000 2 + 2 := by
    have : cb BF 3500 2 + 3 ≤ cb BF 4000 2 := by unfold cb; omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_left m this) 2
  have hMul : (m + 2) * cb BF 4000 2 = m * cb BF 4000 2 + 2 * cb BF 4000 2 := by rw [Nat.add_mul]
  rw [hMul]
  have hRest : cb BF 1300 2 + 2 + cb BF 2400 2 +
      (2 * (F + 2 * m) + 2 * (F + t.val) + 2 * (F + m + t.val) + 2 * (F + (2 * m + 1) + 2 * m) + 24) +
      cb BF 700 2 ≤ 2 * cb BF 4000 2 := by unfold cb; omega
  omega

private def conjCNOTBody : ArrStmt NR :=
  let xXor : ArrStmt NR :=
    .seq (.base (.seq (setE rIdxA eF_t) (.seq (setE rIdxB eF_c) (setE rIdxC eN_i))))
      (xorBit1 rIdxA rIdxB rIdxC)
  let xCopy : ArrStmt NR :=
    .seq (.base (.seq (setE rIdxA eF_i) (setE rIdxB eN_i)))
      (copyBit1 rIdxA rIdxB)
  let zXor : ArrStmt NR :=
    .seq (.base (.seq (setE rIdxA eF_mc) (.seq (setE rIdxB eF_mt) (setE rIdxC eN_mi))))
      (xorBit1 rIdxA rIdxB rIdxC)
  let zCopy : ArrStmt NR :=
    .seq (.base (.seq (setE rIdxA eF_mi) (setE rIdxB eN_mi)))
      (copyBit1 rIdxA rIdxB)
  .seq (ifEqArr rBI rCWT xXor xCopy)
    (.seq (ifEqArr rBI rCW1 zXor zCopy) (.base (.inc rBI)))

private theorem conjCNOTStep_spec {w : List OutSym} (BF m F : Nat) (c t : Fin m) (p : Pauli m)
    (k : Nat) (ρs : Regs NR) (ps : Nat) (As : Arrs)
    (hk : k < m) (hbs : ConjBound BF ρs)
    (hms : ρs rTM = m) (hFs : ρs rTFrame = F) (hNs : ρs rTNext = F + (2 * m + 1))
    (hIs : ρs rBI = k) (hcs : ρs rCW1 = c.val) (hts : ρs rCWT = t.val)
    (hBF : F + 4 * m + 10 ≤ BF)
    (hPF : PartialFrame m F (F + (2 * m + 1)) k p
      (fun i => if i = t then xor (p.x t) (p.x c) else p.x i)
      (fun i => if i = c then xor (p.z c) (p.z t) else p.z i) As) :
    ∃ ρs' As',
      AgreeExcept ConjRegs ρs ρs' ∧ ConjBound BF ρs' ∧
      ρs' rTFrame = F ∧ ρs' rTNext = F + (2 * m + 1) ∧ ρs' rBI = k + 1 ∧ ρs' rBL = ρs rBL ∧
      (∀ j, As' 0 j = As 0 j) ∧
      PartialFrame m F (F + (2 * m + 1)) (k + 1) p
        (fun i => if i = t then xor (p.x t) (p.x c) else p.x i)
        (fun i => if i = c then xor (p.z c) (p.z t) else p.z i) As' ∧
      ArrRuns w conjCNOTBody ρs ps As ρs' ps As' (cb BF 4500 2) [] := by
  let xFn : Fin m → Bool := fun i => if i = t then xor (p.x t) (p.x c) else p.x i
  let zFn : Fin m → Bool := fun i => if i = c then xor (p.z c) (p.z t) else p.z i
  let As1 := setArr1If As (F + (2 * m + 1) + k) (xFn ⟨k, hk⟩)
  let As2 := setArr1If As1 (F + (2 * m + 1) + m + k) (zFn ⟨k, hk⟩)
  have hBr1 : ∃ ρa,
      AgreeExcept ConjRegs ρs ρa ∧ ConjBound BF ρa ∧
      ρa rTFrame = F ∧ ρa rTNext = F + (2 * m + 1) ∧ ρa rBI = k ∧ ρa rBL = ρs rBL ∧
      ArrRuns w (ifEqArr rBI rCWT
          (.seq (.base (.seq (setE rIdxA eF_t) (.seq (setE rIdxB eF_c) (setE rIdxC eN_i))))
            (xorBit1 rIdxA rIdxB rIdxC))
          (.seq (.base (.seq (setE rIdxA eF_i) (setE rIdxB eN_i)))
            (copyBit1 rIdxA rIdxB)))
        ρs ps As ρa ps As1 (cb BF 2200 2) [] := by
    by_cases hkt : k = t.val
    · have hkf : (⟨k, hk⟩ : Fin m) = t := Fin.ext hkt
      have hx : xor (As 1 (F + t.val)) (As 1 (F + c.val)) = xFn ⟨k, hk⟩ := by
        rw [hPF.2.1 t, hPF.2.1 c]; simp [xFn, hkf]
      obtain ⟨ρa, hAga, hba, hFa, hNa, hIa, hLa, rX⟩ := xorPair1_spec (w := w) BF eF_t eF_c eN_i
        good_eF_t good_eF_c good_eN_i ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
        ρs ps As hbs (F + t.val) (F + c.val) (F + (2 * m + 1) + k)
        (by simp [eF_t, Ex.AllLe, Ex.eval, hFs, hts]; omega) (by simp [eF_t, Ex.eval, hFs, hts]) (by omega)
        (by simp [eF_c, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hFs, hcs]; omega)
        (by simp [eF_c, Ex.eval, setR, Fin.ext_iff, hFs, hcs]) (by omega)
        (by simp [eN_i, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hNs, hIs]; omega)
        (by simp [eN_i, Ex.eval, setR, Fin.ext_iff, hNs, hIs]) (by omega)
      rw [hx] at rX; rw [hFs] at hFa; rw [hNs] at hNa; rw [hIs] at hIa
      exact ⟨ρa, hAga, hba, hFa, hNa, hIa, hLa,
        (ifEqArr_spec (w := w) BF (cb BF 1850 2) rBI rCWT (by decide) (by decide) _ _
          ρs ρa ps ps As As1 [] hbs.1 (by omega) (by omega) hbs.2.1 hbs.2.2.1 hba.2.1 hba.2.2.1
          (by simp only [hIs, hts, hkt, ↓reduceIte]; exact rX)).mono (by unfold cb; have := one_le_pw BF 2; omega)⟩
    · have hkf : (⟨k, hk⟩ : Fin m) ≠ t := fun h => hkt (congrArg Fin.val h)
      have hx : As 1 (F + k) = xFn ⟨k, hk⟩ := by rw [hPF.2.1 ⟨k, hk⟩]; simp [xFn, hkf]
      obtain ⟨ρa, hAga, hba, hFa, hNa, hIa, hLa, rC⟩ := copyPair1_spec (w := w) BF eF_i eN_i
        good_eF_i good_eN_i ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ρs ps As hbs
        (F + k) (F + (2 * m + 1) + k)
        (by simp [eF_i, Ex.AllLe, Ex.eval, hFs, hIs]; omega) (by simp [eF_i, Ex.eval, hFs, hIs]) (by omega)
        (by simp [eN_i, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hNs, hIs]; omega)
        (by simp [eN_i, Ex.eval, setR, Fin.ext_iff, hNs, hIs]) (by omega)
      rw [hx] at rC; rw [hFs] at hFa; rw [hNs] at hNa; rw [hIs] at hIa
      exact ⟨ρa, hAga, hba, hFa, hNa, hIa, hLa,
        (ifEqArr_spec (w := w) BF (cb BF 1850 2) rBI rCWT (by decide) (by decide) _ _
          ρs ρa ps ps As As1 [] hbs.1 (by omega) (by omega) hbs.2.1 hbs.2.2.1 hba.2.1 hba.2.2.1
          (by simp only [hIs, hts, hkt, ↓reduceIte]; exact rC.mono (by unfold cb; omega))).mono (by unfold cb; have := one_le_pw BF 2; omega)⟩
  obtain ⟨ρa, hAga, hba, hFa, hNa, hIa, hLa, rBr1⟩ := hBr1
  have hma : ρa rTM = m := (hAga rTM (by decide)).trans hms
  have hca : ρa rCW1 = c.val := (hAga rCW1 (by decide)).trans hcs
  have hta : ρa rCWT = t.val := (hAga rCWT (by decide)).trans hts
  have hBr2 : ∃ ρb,
      AgreeExcept ConjRegs ρa ρb ∧ ConjBound BF ρb ∧
      ρb rTFrame = F ∧ ρb rTNext = F + (2 * m + 1) ∧ ρb rBI = k ∧ ρb rBL = ρs rBL ∧
      ArrRuns w (ifEqArr rBI rCW1
          (.seq (.base (.seq (setE rIdxA eF_mc) (.seq (setE rIdxB eF_mt) (setE rIdxC eN_mi))))
            (xorBit1 rIdxA rIdxB rIdxC))
          (.seq (.base (.seq (setE rIdxA eF_mi) (setE rIdxB eN_mi)))
            (copyBit1 rIdxA rIdxB)))
        ρa ps As1 ρb ps As2 (cb BF 2200 2) [] := by
    by_cases hkc : k = c.val
    · have hkf : (⟨k, hk⟩ : Fin m) = c := Fin.ext hkc
      have hz : xor (As1 1 (F + m + c.val)) (As1 1 (F + m + t.val)) = zFn ⟨k, hk⟩ := by
        dsimp [As1]; rw [setArr1If_get_ne (by omega), setArr1If_get_ne (by omega),
          hPF.2.2.1 c, hPF.2.2.1 t]; simp [zFn, hkf]
      obtain ⟨ρb, hAgb, hbb, hFb, hNb, hIb, hLb, rX⟩ := xorPair1_spec (w := w) BF eF_mc eF_mt eN_mi
        good_eF_mc good_eF_mt good_eN_mi ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
        ρa ps As1 hba (F + m + c.val) (F + m + t.val) (F + (2 * m + 1) + m + k)
        (by simp [eF_mc, Ex.AllLe, Ex.eval, hFa, hma, hca]; omega) (by simp [eF_mc, Ex.eval, hFa, hma, hca]) (by omega)
        (by simp [eF_mt, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hFa, hma, hta]; omega)
        (by simp [eF_mt, Ex.eval, setR, Fin.ext_iff, hFa, hma, hta]) (by omega)
        (by simp [eN_mi, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hNa, hma, hIa]; omega)
        (by simp [eN_mi, Ex.eval, setR, Fin.ext_iff, hNa, hma, hIa]) (by omega)
      rw [hz] at rX; rw [hFa] at hFb; rw [hNa] at hNb; rw [hIa] at hIb; rw [hLa] at hLb
      exact ⟨ρb, hAgb, hbb, hFb, hNb, hIb, hLb,
        (ifEqArr_spec (w := w) BF (cb BF 1850 2) rBI rCW1 (by decide) (by decide) _ _
          ρa ρb ps ps As1 As2 [] hba.1 (by omega) (by omega) hba.2.1 hba.2.2.1 hbb.2.1 hbb.2.2.1
          (by simp only [hIa, hca, hkc, ↓reduceIte]; exact rX)).mono (by unfold cb; have := one_le_pw BF 2; omega)⟩
    · have hkf : (⟨k, hk⟩ : Fin m) ≠ c := fun h => hkc (congrArg Fin.val h)
      have hz : As1 1 (F + m + k) = zFn ⟨k, hk⟩ := by
        dsimp [As1]; rw [setArr1If_get_ne (by omega), hPF.2.2.1 ⟨k, hk⟩]; simp [zFn, hkf]
      obtain ⟨ρb, hAgb, hbb, hFb, hNb, hIb, hLb, rC⟩ := copyPair1_spec (w := w) BF eF_mi eN_mi
        good_eF_mi good_eN_mi ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ρa ps As1 hba
        (F + m + k) (F + (2 * m + 1) + m + k)
        (by simp [eF_mi, Ex.AllLe, Ex.eval, hFa, hma, hIa]; omega) (by simp [eF_mi, Ex.eval, hFa, hma, hIa]) (by omega)
        (by simp [eN_mi, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hNa, hma, hIa]; omega)
        (by simp [eN_mi, Ex.eval, setR, Fin.ext_iff, hNa, hma, hIa]) (by omega)
      rw [hz] at rC; rw [hFa] at hFb; rw [hNa] at hNb; rw [hIa] at hIb; rw [hLa] at hLb
      exact ⟨ρb, hAgb, hbb, hFb, hNb, hIb, hLb,
        (ifEqArr_spec (w := w) BF (cb BF 1850 2) rBI rCW1 (by decide) (by decide) _ _
          ρa ρb ps ps As1 As2 [] hba.1 (by omega) (by omega) hba.2.1 hba.2.2.1 hbb.2.1 hbb.2.2.1
          (by simp only [hIa, hca, hkc, ↓reduceIte]; exact rC.mono (by unfold cb; omega))).mono (by unfold cb; have := one_le_pw BF 2; omega)⟩
  obtain ⟨ρb, hAgb, hbb, hFb, hNb, hIb, hLb, rBr2⟩ := hBr2
  have rInc : ArrRuns w (.base (.inc rBI)) ρb ps As2 (setR ρb rBI (k + 1)) ps As2 1 [] := by
    have h := Runs.inc (w := w) rBI ρb ps; rw [hIb] at h; exact ArrRuns.of_base As2 h
  let ρc := setR ρb rBI (k + 1)
  have hbc : ConjBound BF ρc := conjBound_setR hbb (by decide) (by omega)
  refine ⟨ρc, As2, agreeExcept_trans hAga (agreeExcept_trans hAgb (agreeExcept_setR (by decide) _)), hbc,
    by simp [ρc, setR, Fin.ext_iff, hFb], by simp [ρc, setR, Fin.ext_iff, hNb], setR_same _ _ _,
    by simp [ρc, setR, Fin.ext_iff, hLb],
    fun j => by dsimp [As2, As1]; rw [setArr1If_arr0, setArr1If_arr0],
    partialFrame_step hPF hk,
    ArrRuns.out' ((rBr1.seq (rBr2.seq rInc)).mono (by unfold cb; have := one_le_pw BF 2; omega)) (by simp)⟩

theorem conjCNOTStmt_spec {w : List OutSym} (BF m F : Nat) (c t : Fin m) (hct : c ≠ t) (p : Pauli m)
    (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hb : ConjBound BF ρ) (hm : ρ rTM = m) (hSt : ρ rTStride = 2 * m + 1)
    (hF : ρ rTFrame = F) (hcw : ρ rCW1 = c.val) (htw : ρ rCWT = t.val) (hP : PauliAt m F p A)
    (hBF : F + 4 * m + 10 ≤ BF) :
    ∃ ρ' A',
      AgreeExcept ConjRegs ρ ρ' ∧ ConjBound BF ρ' ∧
      ρ' rTFrame = F + (2 * m + 1) ∧
      (∀ j, A' 0 j = A 0 j) ∧
      PauliAt m (F + (2 * m + 1)) (conjGate (.cnot c t hct) p) A' ∧
      ArrRuns w conjCNOTStmt ρ pos A ρ' pos A' ((m + 2) * cb BF 5000 2) [] := by
  let xFn : Fin m → Bool := fun i => if i = t then xor (p.x t) (p.x c) else p.x i
  let zFn : Fin m → Bool := fun i => if i = c then xor (p.z c) (p.z t) else p.z i
  obtain ⟨ρ1, hAg1, hb1, hF1, hN1, hI1, hL1, hRun1⟩ := conjSetup_spec (w := w) BF m F ρ pos A hb hm hSt hF hBF
  have hm1 : ρ1 rTM = m := (hAg1 rTM (by decide)).trans hm
  have hc1 : ρ1 rCW1 = c.val := (hAg1 rCW1 (by decide)).trans hcw
  have ht1 : ρ1 rCWT = t.val := (hAg1 rCWT (by decide)).trans htw
  obtain ⟨ρ2, A2, hAg2, hb2, hF2, hN2, _, _, hA02, hPF2, hLoop⟩ :=
    partialFrame_loop_spec BF (cb BF 4500 2) m F ρ1 p xFn zFn conjCNOTBody
      (fun k ρs ps As hk hAgs hbs hms hFs hNs hIs hPF =>
        conjCNOTStep_spec BF m F c t p k ρs ps As hk hbs hms hFs hNs hIs
          ((hAgs rCW1 (by decide)).trans hc1) ((hAgs rCWT (by decide)).trans ht1) hBF hPF)
      m 0 ρ1 pos A (Nat.zero_add m) (agreeExcept_refl _ _) hb1 hm1 hF1 hN1 hI1 hL1
      (partialFrame_init hP xFn zFn)
  have hm2 : ρ2 rTM = m := (hAg2 rTM (by decide)).trans hm1
  obtain ⟨ρ2b, hAg2b, hb2b, _, hN2b, _, _, rSign⟩ := copyPair1_spec (w := w) BF eF_2m eN_2m
    good_eF_2m good_eN_2m ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ρ2 pos A2 hb2
    (F + 2 * m) (F + (2 * m + 1) + 2 * m)
    (by simp [eF_2m, Ex.AllLe, Ex.eval, hF2, hm2]; omega) (by simp [eF_2m, Ex.eval, hF2, hm2]) (by omega)
    (by simp [eN_2m, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hN2, hm2]; omega)
    (by simp [eN_2m, Ex.eval, setR, Fin.ext_iff, hN2, hm2]) (by omega)
  rw [hPF2.2.2.2.1] at rSign
  rw [hN2] at hN2b
  let A3 := setArr1If A2 (F + (2 * m + 1) + 2 * m) p.sign
  obtain ⟨ρ3, hAg3, hb3, hF3, _, hFin⟩ := conjFinish_spec (w := w) BF m F ρ2b pos A3 hb2b hN2b hBF
  refine ⟨ρ3, A3, agreeExcept_trans hAg1 (agreeExcept_trans hAg2 (agreeExcept_trans hAg2b hAg3)),
    hb3, hF3, fun j => by dsimp [A3]; rw [setArr1If_arr0]; exact hA02 j,
    partialFrame_finish hPF2, ?_⟩
  have hAll := hRun1.seq (hLoop.seq (rSign.seq hFin))
  refine ArrRuns.out' (hAll.mono ?_) (by simp)
  have hStepLe : m * (cb BF 4500 2 + 3) + 2 ≤ m * cb BF 5000 2 + 2 := by
    have : cb BF 4500 2 + 3 ≤ cb BF 5000 2 := by unfold cb; have := one_le_pw BF 2; omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_left m this) 2
  have hMul : (m + 2) * cb BF 5000 2 = m * cb BF 5000 2 + 2 * cb BF 5000 2 := by rw [Nat.add_mul]
  rw [hMul]
  have hRest : cb BF 1300 2 + 2 + cb BF 1250 2 + cb BF 700 2 ≤ 2 * cb BF 5000 2 := by
    unfold cb; have := one_le_pw BF 2; omega
  omega


/-! ## 5. Backward Conjugation Loop, `checkAncillaZStmt` & `queryStabStmt` -/

def QueryRegs : List Rg :=
  [rTFrame, rTNext, rBI, rBL, rIdxA, rIdxB, rIdxC, rIdxD,
   rBJ, rQOk, rQRes, rCIdx, rCKnd, rCW1, rCW2, rCWT]

private theorem conjRegs_sub_queryRegs : ∀ r ∈ ConjRegs, r ∈ QueryRegs := by decide
private theorem queryRegs_disj_scratch : ∀ s ∈ scratch, s ∉ QueryRegs := by decide

theorem agreeExcept_mono {S1 S2 : List Rg} {ρ1 ρ2 : Regs NR}
    (hsub : ∀ r ∈ S1, r ∈ S2) (ha : AgreeExcept S1 ρ1 ρ2) : AgreeExcept S2 ρ1 ρ2 :=
  fun r hr => ha r (fun h1 => hr (hsub r h1))

/-- Full register invariant for `backConjLoopStmt` and `queryStabStmt`. -/
def QueryBound (B BF : Nat) (ρ : Regs NR) : Prop :=
  ConjBound BF ρ ∧
  ρ rFL = 0 ∧ ρ rG1 = 0 ∧ ρ rG2 = 0 ∧ ρ rG3 = 0 ∧ ρ rCPos = 0 ∧ ρ rCTmp = 0 ∧
  ρ rCIdx ≤ B ∧ ρ rCKnd ≤ B ∧ ρ rCW1 ≤ B ∧ ρ rCW2 ≤ B ∧ ρ rCWT ≤ B ∧
  ρ rBJ ≤ B ∧ ρ rQOk ≤ B ∧ ρ rQRes ≤ B

theorem queryBound_of_conj {B BF : Nat} {ρ1 ρ2 : Regs NR}
    (hq : QueryBound B BF ρ1) (ha : AgreeExcept ConjRegs ρ1 ρ2) (hb2 : ConjBound BF ρ2) :
    QueryBound B BF ρ2 := by
  refine ⟨hb2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [ha _ (by decide)]; exact hq.2.1)
    | (rw [ha _ (by decide)]; exact hq.2.2.1)
    | (rw [ha _ (by decide)]; exact hq.2.2.2.1)
    | (rw [ha _ (by decide)]; exact hq.2.2.2.2.1)
    | (rw [ha _ (by decide)]; exact hq.2.2.2.2.2.1)
    | (rw [ha _ (by decide)]; exact hq.2.2.2.2.2.2.1)
    | (rw [ha _ (by decide)]; exact hq.2.2.2.2.2.2.2.1)
    | (rw [ha _ (by decide)]; exact hq.2.2.2.2.2.2.2.2.1)
    | (rw [ha _ (by decide)]; exact hq.2.2.2.2.2.2.2.2.2.1)
    | (rw [ha _ (by decide)]; exact hq.2.2.2.2.2.2.2.2.2.2.1)
    | (rw [ha _ (by decide)]; exact hq.2.2.2.2.2.2.2.2.2.2.2.1)
    | (rw [ha _ (by decide)]; exact hq.2.2.2.2.2.2.2.2.2.2.2.2.1)
    | (rw [ha _ (by decide)]; exact hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    | (rw [ha _ (by decide)]; exact hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem backConj_append_singleton {m : Nat} (gs : List (QGate m)) (g : QGate m) (p : Pauli m) :
    backConj (gs ++ [g]) p = backConj gs (conjGate g p) := by
  simp [backConj, List.reverse_append]

/-- Dispatch `conjGate` on fetched gate `(rCKnd, rCW1, rCWT)` assuming `rCKnd ∈ {0, 1, 3}`. -/
def conjOrigStmt : ArrStmt NR :=
  ifZArr rCKnd conjXStmt
    (.seq (.base (.dec rCKnd))
      (ifZArr rCKnd (.seq (.base (.inc rCKnd)) conjCNOTStmt)
        (.seq (.base (.inc rCKnd)) conjHStmt)))

/-- One backward step for gate index `j = ρ rBJ`: fetch gate `j`, read 2-bit action in Array `0`,
    and apply `conjGate` of the effective Clifford gate (or skip if dropped). -/
def backConjStepStmt : ArrStmt NR :=
  let e2j  : Ex NR := .mul (.const 2) (.reg rBJ)
  let e2j1 : Ex NR := .add (.mul (.const 2) (.reg rBJ)) (.const 1)
  .seq (.base (setE rCIdx (.reg rBJ)))
    (.seq (.base fetchGateStmt)
      (.seq (.base (.seq (setE rIdxA e2j) (setE rIdxB e2j1)))
        (.ifBit 0 rIdxA
          (.ifBit 0 rIdxB
            (.seq (.base (setE rCW1 (.reg rCW2))) conjCNOTStmt)
            (.base .skip))
          (.ifBit 0 rIdxB
            conjCNOTStmt
            conjOrigStmt))))

/-- Run `backConj` over the emitted Clifford prefix of indices `0 .. k - 1` (where `k = ρ rTK`). -/
def backConjLoopStmt : ArrStmt NR :=
  .seq (.base (setE rBJ (.reg rTK))) (.whileDec rBJ backConjStepStmt)

/-- `ValidLog gs log k`: every `j < k` with `log j = .orig` has a non-Toffoli gate `gs[j]`,
    and every `j < k` with `log j ∈ {.toCnotA, .toCnotB}` has a Toffoli gate `gs[j]`. -/
def ValidLog {m : Nat} (gs : List (QGate m)) (log : Nat → GateLog) (k : Nat) : Prop :=
  ∀ j (_ : j < k) (hjg : j < gs.length),
    match log j, gs[j]'hjg with
    | .orig, .toffoli _ _ _ _ _ => False
    | .toCnotA, .toffoli _ _ _ _ _ => True
    | .toCnotB, .toffoli _ _ _ _ _ => True
    | .toCnotA, _ => False
    | .toCnotB, _ => False
    | _, _ => True

private theorem good_e2j : Good (.mul (.const 2) (.reg rBJ)) :=
  ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by decide⟩

private theorem good_e2j1 : Good (.add (.mul (.const 2) (.reg rBJ)) (.const 1)) :=
  ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by decide⟩

theorem conjOrigStmt_spec {w : List OutSym} {m : Nat} (B BF F : Nat) (g : QGate m)
    (hg : toffoliCount [g] = 0) (p : Pauli m)
    (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hq : QueryBound B BF ρ) (hm : ρ rTM = m) (hSt : ρ rTStride = 2 * m + 1)
    (hF : ρ rTFrame = F) (hK : ρ rCKnd = gateKind g) (h1 : ρ rCW1 = gateW1 g)
    (hT : ρ rCWT = gateWT g) (hP : PauliAt m F p A) (hBF : F + 4 * m + 10 ≤ BF) :
    ∃ ρ' A',
      AgreeExcept ConjRegs ρ ρ' ∧ QueryBound B BF ρ' ∧
      ρ' rTFrame = F + (2 * m + 1) ∧
      (∀ j, A' 0 j = A 0 j) ∧
      PauliAt m (F + (2 * m + 1)) (conjGate g p) A' ∧
      ArrRuns w conjOrigStmt ρ pos A ρ' pos A' ((m + 2) * cb BF 5000 2 + 40) [] := by
  unfold conjOrigStmt
  cases g with
  | toffoli _ _ _ _ _ => simp [toffoliCount] at hg
  | x t =>
    simp only [gateKind, gateWT] at hK hT
    obtain ⟨ρ', A', hAg, hb', hF', hA0, hP', hRun⟩ :=
      conjXStmt_spec (w := w) BF m F t p ρ pos A hq.1 hm hSt hF hT hP hBF
    refine ⟨ρ', A', hAg, queryBound_of_conj hq hAg hb', hF', hA0, hP',
      (ifZArr_spec (w := w) ((m + 2) * cb BF 5000 2) rCKnd conjXStmt _
        ρ ρ' pos pos A A' [] hq.1.2.1 hq.1.2.2.1 hb'.2.1 hb'.2.2.1
        (by simp only [hK, ↓reduceIte]; exact hRun.mono (Nat.mul_le_mul_left _ (cb_c (show 3000 ≤ 5000 by omega))))).mono (by omega)⟩
  | cnot c t hct =>
    simp only [gateKind, gateW1, gateWT] at hK h1 hT
    have rDec : ArrRuns w (.base (.dec rCKnd)) ρ pos A (setR ρ rCKnd 0) pos A 2 [] := by
      have h := Runs.dec (w := w) rCKnd ρ pos; rw [hK] at h; exact ArrRuns.of_base A h
    let ρ1 := setR ρ rCKnd 0
    have rInc : ArrRuns w (.base (.inc rCKnd)) ρ1 pos A ρ pos A 1 [] := by
      have h := Runs.inc (w := w) rCKnd ρ1 pos
      rw [show ρ1 rCKnd = 0 from setR_same _ _ _,
          show setR ρ1 rCKnd 1 = ρ by dsimp [ρ1]; rw [setR_setR, setR_of_eq ρ rCKnd 1 hK]] at h
      exact ArrRuns.of_base A h
    obtain ⟨ρ', A', hAg, hb', hF', hA0, hP', hRun⟩ :=
      conjCNOTStmt_spec (w := w) BF m F c t hct p ρ pos A hq.1 hm hSt hF h1 hT hP hBF
    have hInner := ifZArr_spec (w := w) ((m + 2) * cb BF 5000 2 + 1) rCKnd
      (.seq (.base (.inc rCKnd)) conjCNOTStmt) (.seq (.base (.inc rCKnd)) conjHStmt)
      ρ1 ρ' pos pos A A' [] (by simp [ρ1, setR, Fin.ext_iff, hq.1.2.1])
      (by simp [ρ1, setR, Fin.ext_iff, hq.1.2.2.1]) hb'.2.1 hb'.2.2.1
      (by simp only [show ρ1 rCKnd = 0 from setR_same _ _ _, ↓reduceIte]
          exact ArrRuns.out' ((rInc.seq hRun).mono (by omega)) (by simp))
    exact ⟨ρ', A', hAg, queryBound_of_conj hq hAg hb', hF', hA0, hP',
      (ifZArr_spec (w := w) ((m + 2) * cb BF 5000 2 + 20) rCKnd conjXStmt _
        ρ ρ' pos pos A A' [] hq.1.2.1 hq.1.2.2.1 hb'.2.1 hb'.2.2.1
        (by simp only [hK, show (1 : Nat) ≠ 0 from by decide, ↓reduceIte]
            exact ArrRuns.out' ((rDec.seq hInner).mono (by omega)) (by simp))).mono (by omega)⟩
  | h t =>
    simp only [gateKind, gateWT] at hK hT
    have rDec : ArrRuns w (.base (.dec rCKnd)) ρ pos A (setR ρ rCKnd 2) pos A 2 [] := by
      have h := Runs.dec (w := w) rCKnd ρ pos; rw [hK] at h; exact ArrRuns.of_base A h
    let ρ1 := setR ρ rCKnd 2
    have rInc : ArrRuns w (.base (.inc rCKnd)) ρ1 pos A ρ pos A 1 [] := by
      have h := Runs.inc (w := w) rCKnd ρ1 pos
      rw [show ρ1 rCKnd = 2 from setR_same _ _ _,
          show setR ρ1 rCKnd 3 = ρ by dsimp [ρ1]; rw [setR_setR, setR_of_eq ρ rCKnd 3 hK]] at h
      exact ArrRuns.of_base A h
    obtain ⟨ρ', A', hAg, hb', hF', hA0, hP', hRun⟩ :=
      conjHStmt_spec (w := w) BF m F t p ρ pos A hq.1 hm hSt hF hT hP hBF
    have hInner := ifZArr_spec (w := w) ((m + 2) * cb BF 5000 2 + 1) rCKnd
      (.seq (.base (.inc rCKnd)) conjCNOTStmt) (.seq (.base (.inc rCKnd)) conjHStmt)
      ρ1 ρ' pos pos A A' [] (by simp [ρ1, setR, Fin.ext_iff, hq.1.2.1])
      (by simp [ρ1, setR, Fin.ext_iff, hq.1.2.2.1]) hb'.2.1 hb'.2.2.1
      (by simp only [show ρ1 rCKnd = 2 from setR_same _ _ _, show (2 : Nat) ≠ 0 from by decide, ↓reduceIte]
          exact ArrRuns.out' ((rInc.seq (hRun.mono (Nat.mul_le_mul_left _ (cb_c (show 4000 ≤ 5000 by omega))))).mono (by omega)) (by simp))
    exact ⟨ρ', A', hAg, queryBound_of_conj hq hAg hb', hF', hA0, hP',
      (ifZArr_spec (w := w) ((m + 2) * cb BF 5000 2 + 20) rCKnd conjXStmt _
        ρ ρ' pos pos A A' [] hq.1.2.1 hq.1.2.2.1 hb'.2.1 hb'.2.2.1
        (by simp only [hK, show (3 : Nat) ≠ 0 from by decide, ↓reduceIte]
            exact ArrRuns.out' ((rDec.seq hInner).mono (by omega)) (by simp))).mono (by omega)⟩

theorem backConjStepStmt_spec {n : Nat} (c : QuantumCircuit n) (B BF F k j : Nat)
    (log : Nat → GateLog) (p : Pauli (n + c.ancillas))
    (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B)
    (hBBF : 2 * B + 2 ≤ BF) (hBF : F + 4 * (n + c.ancillas) + 10 ≤ BF)
    (hjk : j < k) (hklen : k ≤ c.gates.length)
    (hValid : ValidLog c.gates log k) (hLog : LogInv k log A)
    (hq : QueryBound B BF ρ) (hpB : pos ≤ B)
    (hm : ρ rTM = n + c.ancillas) (hSt : ρ rTStride = 2 * (n + c.ancillas) + 1)
    (hF : ρ rTFrame = F) (hj : ρ rBJ = j) (hP : PauliAt (n + c.ancillas) F p A) :
    let g := c.gates[j]'(Nat.lt_of_lt_of_le hjk hklen)
    let p' := match effectiveGate g (log j) with | none => p | some g' => conjGate g' p
    let F' := match effectiveGate g (log j) with | none => F | some _ => F + (2 * (n + c.ancillas) + 1)
    ∃ ρ' A',
      AgreeExcept QueryRegs ρ ρ' ∧ QueryBound B BF ρ' ∧
      ρ' rTFrame = F' ∧ ρ' rBJ = j ∧
      (∀ idx, A' 0 idx = A 0 idx) ∧
      PauliAt (n + c.ancillas) F' p' A' ∧
      ArrRuns (encodeQuantumCircuit c) backConjStepStmt ρ pos A
        ρ' (encodeQuantumCircuit c).length A'
        ((n + c.ancillas + 4) * cb BF 6000 3) [] := by
  intro g p' F'
  have hjlen : j < c.gates.length := Nat.lt_of_lt_of_le hjk hklen
  let m := n + c.ancillas
  unfold backConjStepStmt
  -- 1. setE rCIdx (.reg rBJ)
  have rSetIdx := setE_reg_arr (w := encodeQuantumCircuit c) B rCIdx rBJ (by decide) (by decide)
    ρ pos A hq.1.1 hq.2.2.2.2.2.2.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.2.1
  rw [hj] at rSetIdx
  let ρ1 := setR ρ rCIdx j
  have hAg01 : AgreeExcept QueryRegs ρ ρ1 := agreeExcept_setR (by decide) j
  -- 2. fetchGateStmt
  have rFetch : ArrRuns (encodeQuantumCircuit c) (.base fetchGateStmt) ρ1 pos A
      (setR (setR (setR (setR ρ1 rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g))
      (encodeQuantumCircuit c).length A (cb B 6000 3) [] := by
    have h := fetchGateStmt_spec c B ρ1 pos
      (hq.1.1.setR rCIdx (by decide) j)
      (by simp [ρ1, setR, Fin.ext_iff, hq.2.1])
      (by simp [ρ1, setR, Fin.ext_iff, hq.2.2.1])
      (by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.1])
      (by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.1])
      (by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.1])
      (by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.1])
      (by dsimp [ρ1]; rw [setR_same]; exact hjlen) hpB
      (by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.1])
      (by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.1])
      (by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.1])
      (by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.2.1]) hB
    simpa [ρ1, setR_same, g] using ArrRuns.of_base A h
  let ρ2 := setR (setR (setR (setR ρ1 rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g)
  have hAg12 : AgreeExcept QueryRegs ρ1 ρ2 :=
    agreeExcept_trans (agreeExcept_setR (by decide) _)
      (agreeExcept_trans (agreeExcept_setR (by decide) _)
        (agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_setR (by decide) _)))
  have hAg02 : AgreeExcept QueryRegs ρ ρ2 := agreeExcept_trans hAg01 hAg12
  have hClean2 : Clean ρ2 := clean_of_agreeExcept hq.1.1 queryRegs_disj_scratch hAg02
  have hKndLe : gateKind g ≤ B := by cases g <;> simp [gateKind] <;> omega
  have hW1Le : gateW1 g ≤ B := Nat.le_trans (Nat.le_of_lt (gateW1_lt g)) (by omega)
  have hW2Le : gateW2 g ≤ B := Nat.le_trans (Nat.le_of_lt (gateW2_lt g)) (by omega)
  have hWTLe : gateWT g ≤ B := Nat.le_trans (Nat.le_of_lt (gateWT_lt g)) (by omega)
  have hq2 : QueryBound B BF ρ2 := by
    refine ⟨⟨hClean2, by simp [ρ2, ρ1, setR, Fin.ext_iff, hq.1.2.1],
      by simp [ρ2, ρ1, setR, Fin.ext_iff, hq.1.2.2.1], fun r hr => ?_⟩,
      by simp [ρ2, ρ1, setR, Fin.ext_iff, hq.2.1],
      by simp [ρ2, ρ1, setR, Fin.ext_iff, hq.2.2.1],
      by simp [ρ2, ρ1, setR, Fin.ext_iff, hq.2.2.2.1],
      by simp [ρ2, ρ1, setR, Fin.ext_iff, hq.2.2.2.2.1],
      by simp [ρ2, ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.1],
      by simp [ρ2, ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.1],
      by simp [ρ2, ρ1, setR, Fin.ext_iff]; omega,
      by simp [ρ2, ρ1, setR, Fin.ext_iff, hKndLe],
      by simp [ρ2, ρ1, setR, Fin.ext_iff, hW1Le],
      by simp [ρ2, ρ1, setR, Fin.ext_iff, hW2Le],
      by simp [ρ2, hWTLe],
      by simp [ρ2, ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.2.2.1],
      by simp [ρ2, ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
      by simp [ρ2, ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
    have hnot : r ≠ rCIdx ∧ r ≠ rCKnd ∧ r ≠ rCW1 ∧ r ≠ rCW2 ∧ r ≠ rCWT := by
      revert r hr; decide
    simp only [ρ2, ρ1, setR, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2, ↓reduceIte]
    exact hq.1.2.2.2 r hr
  -- 3. Set rIdxA := 2*j, rIdxB := 2*j + 1
  have hj2 : ρ2 rBJ = j := by simp [ρ2, ρ1, setR, Fin.ext_iff, hj]
  have rSetA := setE_arr (w := encodeQuantumCircuit c) BF rIdxA (by decide)
    (.mul (.const 2) (.reg rBJ)) good_e2j ρ2 (encodeQuantumCircuit c).length A hq2.1.1
    (by simp [Ex.AllLe, Ex.eval, hj2]; omega) (hq2.1.2.2.2 rIdxA (by decide))
    (2 * j) (by simp [Ex.eval, hj2]) ⟨by decide, by decide⟩
  let ρ3a := setR ρ2 rIdxA (2 * j)
  have hq3a : QueryBound B BF ρ3a :=
    queryBound_of_conj hq2 (agreeExcept_setR (by decide) _) (conjBound_setR hq2.1 (by decide) (by omega))
  have rSetB := setE_arr (w := encodeQuantumCircuit c) BF rIdxB (by decide)
    (.add (.mul (.const 2) (.reg rBJ)) (.const 1)) good_e2j1 ρ3a (encodeQuantumCircuit c).length A hq3a.1.1
    (by simp [ρ3a, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hj2]; omega) (hq3a.1.2.2.2 rIdxB (by decide))
    (2 * j + 1) (by simp [ρ3a, Ex.eval, setR, Fin.ext_iff, hj2]) ⟨by decide, by decide⟩
  let ρ3 := setR ρ3a rIdxB (2 * j + 1)
  have hq3 : QueryBound B BF ρ3 :=
    queryBound_of_conj hq3a (agreeExcept_setR (by decide) _) (conjBound_setR hq3a.1 (by decide) (by omega))
  have hAg03 : AgreeExcept QueryRegs ρ ρ3 :=
    agreeExcept_trans hAg02 (agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_setR (by decide) _))
  have rBaseAB : ArrRuns (encodeQuantumCircuit c)
      (.base (.seq (setE rIdxA (.mul (.const 2) (.reg rBJ)))
        (setE rIdxB (.add (.mul (.const 2) (.reg rBJ)) (.const 1)))))
      ρ2 (encodeQuantumCircuit c).length A ρ3 (encodeQuantumCircuit c).length A (cb BF 1200 2) [] := by
    obtain ⟨c1, hc1, he1⟩ := rSetA; obtain ⟨c2, hc2, he2⟩ := rSetB
    cases he1 with | base he1 => cases he2 with | base he2 =>
    exact ArrRuns.out' (ArrRuns.of_base A ⟨c1 + c2, by unfold cb at hc1 hc2 ⊢; omega, Exec.seq he1 he2⟩) (by simp)
  have hA3v : ρ3 rIdxA = 2 * j := by simp [ρ3, ρ3a, setR, Fin.ext_iff]
  have hB3v : ρ3 rIdxB = 2 * j + 1 := setR_same _ _ _
  have hm3 : ρ3 rTM = m := (hAg03 rTM (by decide)).trans hm
  have hSt3 : ρ3 rTStride = 2 * m + 1 := (hAg03 rTStride (by decide)).trans hSt
  have hF3 : ρ3 rTFrame = F := by simp [ρ3, ρ3a, ρ2, ρ1, setR, Fin.ext_iff, hF]
  have hj3 : ρ3 rBJ = j := by simp [ρ3, ρ3a, setR, Fin.ext_iff, hj2]
  have hK3 : ρ3 rCKnd = gateKind g := by simp [ρ3, ρ3a, ρ2, setR, Fin.ext_iff]
  have h13 : ρ3 rCW1 = gateW1 g := by simp [ρ3, ρ3a, ρ2, setR, Fin.ext_iff]
  have h23 : ρ3 rCW2 = gateW2 g := by simp [ρ3, ρ3a, ρ2, setR, Fin.ext_iff]
  have hT3 : ρ3 rCWT = gateWT g := by simp [ρ3, ρ3a, ρ2, setR, Fin.ext_iff]
  have hLogj := hLog.1 j hjk
  have hValj := hValid j hjk hjlen
  -- 4. Dispatch on log j
  have hDisp : ∃ ρ' A',
      AgreeExcept QueryRegs ρ3 ρ' ∧ QueryBound B BF ρ' ∧
      ρ' rTFrame = F' ∧ ρ' rBJ = j ∧
      (∀ idx, A' 0 idx = A 0 idx) ∧
      PauliAt m F' p' A' ∧
      ArrRuns (encodeQuantumCircuit c)
        (.ifBit 0 rIdxA
          (.ifBit 0 rIdxB (.seq (.base (setE rCW1 (.reg rCW2))) conjCNOTStmt) (.base .skip))
          (.ifBit 0 rIdxB conjCNOTStmt conjOrigStmt))
        ρ3 (encodeQuantumCircuit c).length A ρ' (encodeQuantumCircuit c).length A'
        ((m + 2) * cb BF 5000 2 + cb BF 700 2 + 10 * BF + 60) [] := by
    cases hlj : log j with
    | dropped =>
      rw [hlj] at hLogj
      have hb0 : A 0 (ρ3 rIdxA) = true := by rw [hA3v]; exact hLogj.1
      have hb1 : A 0 (ρ3 rIdxB) = false := by rw [hB3v]; exact hLogj.2
      have hp' : p' = p := by simp [p', effectiveGate, hlj]
      have hF' : F' = F := by simp [F', effectiveGate, hlj]
      rw [hp', hF']
      refine ⟨ρ3, A, agreeExcept_refl _ _, hq3, hF3, hj3, fun _ => rfl, hP,
        ⟨2 * (2 * j) + 3 + (2 * (2 * j + 1) + 3 + (0 + 1)), by omega, ?_⟩⟩
      simpa [hA3v, hB3v] using ArrExec.ifBitT hb0 (ArrExec.ifBitF hb1 (ArrExec.base (Exec.skip ρ3 _)))
    | orig =>
      rw [hlj] at hLogj hValj
      have htof : toffoliCount [g] = 0 := by
        cases hg' : g with
        | toffoli _ _ _ _ _ => have hgg : c.gates[j]'hjlen = _ := hg'; rw [hgg] at hValj; exact False.elim hValj
        | x _ => rfl
        | h _ => rfl
        | cnot _ _ _ => rfl
      have hb0 : A 0 (ρ3 rIdxA) = false := by rw [hA3v]; exact hLogj.1
      have hb1 : A 0 (ρ3 rIdxB) = false := by rw [hB3v]; exact hLogj.2
      have hp' : p' = conjGate g p := by simp [p', effectiveGate, hlj]
      have hF' : F' = F + (2 * m + 1) := by simp [F', m, effectiveGate, hlj]
      rw [hp', hF']
      obtain ⟨ρ', A', hAg, hq', hFr', hA0, hP', hRun⟩ :=
        conjOrigStmt_spec (w := encodeQuantumCircuit c) B BF F g htof p ρ3
          (encodeQuantumCircuit c).length A hq3 hm3 hSt3 hF3 hK3 h13 hT3 hP hBF
      obtain ⟨cr, hcr, her⟩ := hRun
      refine ⟨ρ', A', agreeExcept_mono conjRegs_sub_queryRegs hAg, hq', hFr',
        (hAg rBJ (by decide)).trans hj3, hA0, hP',
        ⟨2 * (2 * j) + 3 + (2 * (2 * j + 1) + 3 + (cr + 1) + 1), by dsimp [m] at hcr ⊢; omega, ?_⟩⟩
      simpa [hA3v, hB3v] using ArrExec.ifBitF hb0 (ArrExec.ifBitF hb1 her)
    | toCnotA =>
      rw [hlj] at hLogj hValj
      cases hg' : g with
      | x _ => have hgg : c.gates[j]'hjlen = _ := hg'; rw [hgg] at hValj; exact False.elim hValj
      | h _ => have hgg : c.gates[j]'hjlen = _ := hg'; rw [hgg] at hValj; exact False.elim hValj
      | cnot _ _ _ => have hgg : c.gates[j]'hjlen = _ := hg'; rw [hgg] at hValj; exact False.elim hValj
      | toffoli a b t ha hb =>
        have hb0 : A 0 (ρ3 rIdxA) = false := by rw [hA3v]; exact hLogj.1
        have hb1 : A 0 (ρ3 rIdxB) = true := by rw [hB3v]; exact hLogj.2
        have hp' : p' = conjGate (.cnot a t ha) p := by simp [p', effectiveGate, hlj, hg']
        have hF' : F' = F + (2 * m + 1) := by simp [F', m, effectiveGate, hlj, hg']
        rw [hp', hF']
        rw [hg'] at h13 hT3; simp only [gateW1, gateWT] at h13 hT3
        obtain ⟨ρ', A', hAg, hb', hFr', hA0, hP', hRun⟩ :=
          conjCNOTStmt_spec (w := encodeQuantumCircuit c) BF m F a t ha p ρ3
            (encodeQuantumCircuit c).length A hq3.1 hm3 hSt3 hF3 h13 hT3 hP hBF
        obtain ⟨cr, hcr, her⟩ := hRun
        refine ⟨ρ', A', agreeExcept_mono conjRegs_sub_queryRegs hAg,
          queryBound_of_conj hq3 hAg hb', hFr', (hAg rBJ (by decide)).trans hj3, hA0, hP',
          ⟨2 * (2 * j) + 3 + (2 * (2 * j + 1) + 3 + cr + 1), by omega, ?_⟩⟩
        simpa [hA3v, hB3v] using ArrExec.ifBitF hb0 (ArrExec.ifBitT hb1 her)
    | toCnotB =>
      rw [hlj] at hLogj hValj
      cases hg' : g with
      | x _ => have hgg : c.gates[j]'hjlen = _ := hg'; rw [hgg] at hValj; exact False.elim hValj
      | h _ => have hgg : c.gates[j]'hjlen = _ := hg'; rw [hgg] at hValj; exact False.elim hValj
      | cnot _ _ _ => have hgg : c.gates[j]'hjlen = _ := hg'; rw [hgg] at hValj; exact False.elim hValj
      | toffoli a b t ha hb =>
        have hb0 : A 0 (ρ3 rIdxA) = true := by rw [hA3v]; exact hLogj.1
        have hb1 : A 0 (ρ3 rIdxB) = true := by rw [hB3v]; exact hLogj.2
        have hp' : p' = conjGate (.cnot b t hb) p := by simp [p', effectiveGate, hlj, hg']
        have hF' : F' = F + (2 * m + 1) := by simp [F', m, effectiveGate, hlj, hg']
        rw [hp', hF']
        rw [hg'] at h23 hT3; simp only [gateW2, gateWT] at h23 hT3
        have rMove := setE_reg_arr (w := encodeQuantumCircuit c) BF rCW1 rCW2 (by decide) (by decide)
          ρ3 (encodeQuantumCircuit c).length A hq3.1.1 (by have := hq3.2.2.2.2.2.2.2.2.2.2.1; omega)
          (by have := hq3.2.2.2.2.2.2.2.2.2.1; omega)
        rw [h23] at rMove
        let ρ4 := setR ρ3 rCW1 b.val
        have hq4 : QueryBound B BF ρ4 := by
          refine ⟨⟨hq3.1.1.setR rCW1 (by decide) b.val,
            by simp [ρ4, setR, Fin.ext_iff, hq3.1.2.1],
            by simp [ρ4, setR, Fin.ext_iff, hq3.1.2.2.1],
            fun r hr => by
              have hne : r ≠ rCW1 := by revert r hr; decide
              simp [ρ4, setR, hne]; exact hq3.1.2.2.2 r hr⟩,
            by simp [ρ4, setR, Fin.ext_iff, hq3.2.1],
            by simp [ρ4, setR, Fin.ext_iff, hq3.2.2.1],
            by simp [ρ4, setR, Fin.ext_iff, hq3.2.2.2.1],
            by simp [ρ4, setR, Fin.ext_iff, hq3.2.2.2.2.1],
            by simp [ρ4, setR, Fin.ext_iff, hq3.2.2.2.2.2.1],
            by simp [ρ4, setR, Fin.ext_iff, hq3.2.2.2.2.2.2.1],
            by simp [ρ4, setR, Fin.ext_iff, hq3.2.2.2.2.2.2.2.1],
            by simp [ρ4, setR, Fin.ext_iff, hq3.2.2.2.2.2.2.2.2.1],
            by dsimp [ρ4]; rw [setR_same]; omega,
            by simp [ρ4, setR, Fin.ext_iff, hq3.2.2.2.2.2.2.2.2.2.2.1],
            by simp [ρ4, setR, Fin.ext_iff, hq3.2.2.2.2.2.2.2.2.2.2.2.1],
            by simp [ρ4, setR, Fin.ext_iff, hq3.2.2.2.2.2.2.2.2.2.2.2.2.1],
            by simp [ρ4, setR, Fin.ext_iff, hq3.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
            by simp [ρ4, setR, Fin.ext_iff, hq3.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
        obtain ⟨ρ', A', hAg, hb', hFr', hA0, hP', hRun⟩ :=
          conjCNOTStmt_spec (w := encodeQuantumCircuit c) BF m F b t hb p ρ4
            (encodeQuantumCircuit c).length A hq4.1
            (by simp [ρ4, setR, Fin.ext_iff, hm3]) (by simp [ρ4, setR, Fin.ext_iff, hSt3])
            (by simp [ρ4, setR, Fin.ext_iff, hF3]) (setR_same _ _ _)
            (by simp [ρ4, setR, Fin.ext_iff, hT3]) hP hBF
        obtain ⟨cr, hcr, her⟩ := rMove.seq hRun
        refine ⟨ρ', A', agreeExcept_trans (agreeExcept_setR (by decide) _)
            (agreeExcept_mono conjRegs_sub_queryRegs hAg),
          queryBound_of_conj hq4 hAg hb', hFr',
          (hAg rBJ (by decide)).trans (by simp [ρ4, setR, Fin.ext_iff, hj3]), hA0, hP',
          ⟨2 * (2 * j) + 3 + (2 * (2 * j + 1) + 3 + cr), by unfold cb at hcr ⊢; omega, ?_⟩⟩
        simpa [hA3v, hB3v] using ArrExec.ifBitT hb0 (ArrExec.ifBitT hb1 her)
  obtain ⟨ρ', A', hAg3', hq', hFr', hj', hA0', hP', rDisp⟩ := hDisp
  refine ⟨ρ', A', agreeExcept_trans hAg03 hAg3', hq', hFr', hj', hA0', hP', ?_⟩
  have hAll := rSetIdx.seq (rFetch.seq (rBaseAB.seq rDisp))
  refine ArrRuns.out' (hAll.mono ?_) (by simp)
  have hcbB2 : cb B 600 2 ≤ cb BF 600 3 := by
    have h1 := cb_d (B := B) (c := 600) (show 2 ≤ 3 by omega)
    have h2 : cb B 600 3 ≤ cb BF 600 3 := by
      unfold cb; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    exact Nat.le_trans h1 h2
  have hcbB3 : cb B 6000 3 ≤ cb BF 6000 3 := by
    unfold cb; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  have hcb23 : ∀ c', cb BF c' 2 ≤ cb BF c' 3 := fun c' => cb_d (show 2 ≤ 3 by omega)
  have hB1 : BF + 1 ≤ (BF + 1) ^ 3 := by
    calc BF + 1 = (BF + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (BF + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hMul1 : (m + 2) * cb BF 5000 2 ≤ (m + 2) * cb BF 6000 3 :=
    Nat.mul_le_mul_left _ (Nat.le_trans (hcb23 5000) (cb_c (by omega)))
  have hMul2 : (m + 4) * cb BF 6000 3 = (m + 2) * cb BF 6000 3 + 2 * cb BF 6000 3 := by
    rw [show m + 4 = (m + 2) + 2 from by omega, Nat.add_mul]
  have h1200 := hcb23 1200
  have h700 := hcb23 700
  have hExtra : cb BF 600 3 + cb BF 6000 3 + cb BF 1200 3 + cb BF 700 3 + 10 * BF + 60 ≤
      2 * cb BF 6000 3 := by unfold cb; omega
  rw [hMul2]; omega

theorem backConjLoopStmt_spec {n : Nat} (c : QuantumCircuit n) (B BF F0 k : Nat)
    (log : Nat → GateLog) (p : Pauli (n + c.ancillas))
    (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B)
    (hBBF : 2 * B + 2 ≤ BF)
    (hBF : F0 + (k + 2) * (2 * (n + c.ancillas) + 1) + 10 ≤ BF)
    (hklen : k ≤ c.gates.length)
    (hValid : ValidLog c.gates log k) (hLog : LogInv k log A)
    (hq : QueryBound B BF ρ) (hpB : pos ≤ B)
    (hm : ρ rTM = n + c.ancillas) (hSt : ρ rTStride = 2 * (n + c.ancillas) + 1)
    (hF : ρ rTFrame = F0) (hK : ρ rTK = k) (hP : PauliAt (n + c.ancillas) F0 p A) :
    ∃ F' ρ' A',
      F' ≤ F0 + k * (2 * (n + c.ancillas) + 1) ∧
      AgreeExcept QueryRegs ρ ρ' ∧ QueryBound B BF ρ' ∧
      ρ' rTFrame = F' ∧
      (∀ idx, A' 0 idx = A 0 idx) ∧
      PauliAt (n + c.ancillas) F' (backConj (emittedOfLog c.gates log k) p) A' ∧
      ArrRuns (encodeQuantumCircuit c) backConjLoopStmt ρ pos A
        ρ' (if k = 0 then pos else (encodeQuantumCircuit c).length) A'
        ((k + 1) * ((n + c.ancillas + 4) * cb BF 6000 3 + 10) + cb B 600 2) [] := by
  have hLoop : ∀ (j : Nat) (Fj : Nat) (pj : Pauli (n + c.ancillas)) (ρj : Regs NR) (posj : Nat) (Aj : Arrs),
      j ≤ k →
      Fj + (j + 2) * (2 * (n + c.ancillas) + 1) + 10 ≤ BF →
      LogInv k log Aj →
      QueryBound B BF ρj → posj ≤ B →
      ρj rTM = n + c.ancillas → ρj rTStride = 2 * (n + c.ancillas) + 1 → ρj rTFrame = Fj → ρj rBJ = j →
      PauliAt (n + c.ancillas) Fj pj Aj →
      ∃ F' ρ' A',
        F' ≤ Fj + j * (2 * (n + c.ancillas) + 1) ∧
        AgreeExcept QueryRegs ρj ρ' ∧ QueryBound B BF ρ' ∧
        ρ' rTFrame = F' ∧
        (∀ idx, A' 0 idx = Aj 0 idx) ∧
        PauliAt (n + c.ancillas) F' (backConj (emittedOfLog c.gates log j) pj) A' ∧
        ArrRuns (encodeQuantumCircuit c) (.whileDec rBJ backConjStepStmt) ρj posj Aj
          ρ' (if j = 0 then posj else (encodeQuantumCircuit c).length) A'
          (j * ((n + c.ancillas + 4) * cb BF 6000 3 + 10) + 2) [] := by
    intro j
    induction j with
    | zero =>
      intro Fj pj ρj posj Aj _ _ _ hqj _ _ _ hFj hBj hPj
      refine ⟨Fj, ρj, Aj, by omega, agreeExcept_refl _ _, hqj, hFj, fun _ => rfl, hPj,
        ⟨2, by omega, ArrExec.whileDecZ hBj⟩⟩
    | succ j ih =>
      intro Fj pj ρj posj Aj hjk hBFj hLogj hqj hposj hmj hStj hFj hBj hPj
      let ρ1 := setR ρj rBJ j
      have hAg01 : AgreeExcept QueryRegs ρj ρ1 := agreeExcept_setR (by decide) j
      have hq1 : QueryBound B BF ρ1 := by
        refine ⟨⟨hqj.1.1.setR rBJ (by decide) j,
          by simp [ρ1, setR, Fin.ext_iff, hqj.1.2.1],
          by simp [ρ1, setR, Fin.ext_iff, hqj.1.2.2.1],
          fun r hr => by
            have hne : r ≠ rBJ := by revert r hr; decide
            simp [ρ1, setR, hne]; exact hqj.1.2.2.2 r hr⟩,
          by simp [ρ1, setR, Fin.ext_iff, hqj.2.1],
          by simp [ρ1, setR, Fin.ext_iff, hqj.2.2.1],
          by simp [ρ1, setR, Fin.ext_iff, hqj.2.2.2.1],
          by simp [ρ1, setR, Fin.ext_iff, hqj.2.2.2.2.1],
          by simp [ρ1, setR, Fin.ext_iff, hqj.2.2.2.2.2.1],
          by simp [ρ1, setR, Fin.ext_iff, hqj.2.2.2.2.2.2.1],
          by simp [ρ1, setR, Fin.ext_iff, hqj.2.2.2.2.2.2.2.1],
          by simp [ρ1, setR, Fin.ext_iff, hqj.2.2.2.2.2.2.2.2.1],
          by simp [ρ1, setR, Fin.ext_iff, hqj.2.2.2.2.2.2.2.2.2.1],
          by simp [ρ1, setR, Fin.ext_iff, hqj.2.2.2.2.2.2.2.2.2.2.1],
          by simp [ρ1, setR, Fin.ext_iff, hqj.2.2.2.2.2.2.2.2.2.2.2.1],
          by dsimp [ρ1]; rw [setR_same]; omega,
          by simp [ρ1, setR, Fin.ext_iff, hqj.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
          by simp [ρ1, setR, Fin.ext_iff, hqj.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
      have hBFstep : Fj + 4 * (n + c.ancillas) + 10 ≤ BF := by
        have h1 : 2 * (2 * (n + c.ancillas) + 1) ≤ (j + 1 + 2) * (2 * (n + c.ancillas) + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨ρ2, A2, hAg12, hq2, hF2, hB2, hA02, hP2, hRun2⟩ :=
        backConjStepStmt_spec c B BF Fj k j log pj ρ1 posj Aj hB hBBF hBFstep
          (by omega) hklen hValid hLogj hq1 hposj
          (by simp [ρ1, setR, Fin.ext_iff, hmj]) (by simp [ρ1, setR, Fin.ext_iff, hStj])
          (by simp [ρ1, setR, Fin.ext_iff, hFj]) (setR_same _ _ _) hPj
      let g := c.gates[j]'(Nat.lt_of_lt_of_le (by omega) hklen)
      let p2 := match effectiveGate g (log j) with | none => pj | some g' => conjGate g' pj
      let F2 := match effectiveGate g (log j) with | none => Fj | some _ => Fj + (2 * (n + c.ancillas) + 1)
      have hF2le : F2 ≤ Fj + (2 * (n + c.ancillas) + 1) := by dsimp only [F2]; cases effectiveGate g (log j) <;> (first | exact Nat.le_add_right _ _ | exact Nat.le_refl _)
      have hBF2 : F2 + (j + 2) * (2 * (n + c.ancillas) + 1) + 10 ≤ BF := by
        have : (j + 1 + 2) * (2 * (n + c.ancillas) + 1) = (j + 2) * (2 * (n + c.ancillas) + 1) + (2 * (n + c.ancillas) + 1) := by
          rw [show j + 1 + 2 = (j + 2) + 1 from by omega, Nat.add_mul, Nat.one_mul]
        omega
      have hLog2 : LogInv k log A2 :=
        ⟨fun i hi => by rw [hA02, hA02]; exact hLogj.1 i hi,
         fun i hi => by rw [hA02]; exact hLogj.2 i hi⟩
      have hAg02 : AgreeExcept QueryRegs ρj ρ2 := agreeExcept_trans hAg01 hAg12
      obtain ⟨F', ρ', A', hF'le, hAg2', hq', hFr', hA0', hP', hRun3⟩ :=
        ih F2 p2 ρ2 (encodeQuantumCircuit c).length A2 (by omega) hBF2 hLog2 hq2 (by omega)
          ((hAg02 rTM (by decide)).trans hmj) ((hAg02 rTStride (by decide)).trans hStj)
          hF2 hB2 hP2
      have hEm : backConj (emittedOfLog c.gates log (j + 1)) pj =
          backConj (emittedOfLog c.gates log j) p2 := by
        have hjlt : j < c.gates.length := Nat.lt_of_lt_of_le (by omega) hklen
        simp only [emittedOfLog, List.getElem?_eq_getElem hjlt]
        dsimp only [p2, g]
        cases effectiveGate (c.gates[j]'hjlt) (log j) with
        | none => simp
        | some g' => rw [backConj_append_singleton]
      have hpos_eq : (if j = 0 then (encodeQuantumCircuit c).length else (encodeQuantumCircuit c).length) =
          (encodeQuantumCircuit c).length := by split <;> rfl
      rw [hpos_eq] at hRun3
      rw [← hEm] at hP'
      obtain ⟨c2, hc2, he2⟩ := hRun2
      obtain ⟨c3, hc3, he3⟩ := hRun3
      refine ⟨F', ρ', A', ?_, agreeExcept_trans hAg02 hAg2', hq', hFr',
        fun i => (hA0' i).trans (hA02 i), hP', ?_⟩
      · have : (j + 1) * (2 * (n + c.ancillas) + 1) = j * (2 * (n + c.ancillas) + 1) + (2 * (n + c.ancillas) + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · refine ⟨2 + c2 + 1 + c3, ?_, ?_⟩
        · have : (j + 1) * ((n + c.ancillas + 4) * cb BF 6000 3 + 10) =
              j * ((n + c.ancillas + 4) * cb BF 6000 3 + 10) + ((n + c.ancillas + 4) * cb BF 6000 3 + 10) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        · simpa using ArrExec.whileDecS hBj he2 he3
  -- Setup: setE rBJ (.reg rTK)
  unfold backConjLoopStmt
  have rSet := setE_reg_arr (w := encodeQuantumCircuit c) B rBJ rTK (by decide) (by decide)
    ρ pos A hq.1.1 (by omega) hq.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hK] at rSet
  let ρ1 := setR ρ rBJ k
  have hAg01 : AgreeExcept QueryRegs ρ ρ1 := agreeExcept_setR (by decide) k
  have hq1 : QueryBound B BF ρ1 := by
    refine ⟨⟨hq.1.1.setR rBJ (by decide) k,
      by simp [ρ1, setR, Fin.ext_iff, hq.1.2.1],
      by simp [ρ1, setR, Fin.ext_iff, hq.1.2.2.1],
      fun r hr => by
        have hne : r ≠ rBJ := by revert r hr; decide
        simp [ρ1, setR, hne]; exact hq.1.2.2.2 r hr⟩,
      by simp [ρ1, setR, Fin.ext_iff, hq.2.1],
      by simp [ρ1, setR, Fin.ext_iff, hq.2.2.1],
      by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.1],
      by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.1],
      by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.1],
      by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.1],
      by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.1],
      by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.1],
      by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.1],
      by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.1],
      by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.2.1],
      by dsimp [ρ1]; rw [setR_same]; omega,
      by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
      by simp [ρ1, setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
  obtain ⟨F', ρ', A', hF'le, hAg1', hq', hFr', hA0', hP', hRunL⟩ :=
    hLoop k F0 p ρ1 pos A (Nat.le_refl k) hBF hLog hq1 hpB
      (by simp [ρ1, setR, Fin.ext_iff, hm]) (by simp [ρ1, setR, Fin.ext_iff, hSt])
      (by simp [ρ1, setR, Fin.ext_iff, hF]) (setR_same _ _ _) hP
  refine ⟨F', ρ', A', hF'le, agreeExcept_trans hAg01 hAg1', hq', hFr', hA0', hP',
    ArrRuns.out' ((rSet.seq hRunL).mono ?_) (by simp)⟩
  have : (k + 1) * ((n + c.ancillas + 4) * cb BF 6000 3 + 10) =
      k * ((n + c.ancillas + 4) * cb BF 6000 3 + 10) + ((n + c.ancillas + 4) * cb BF 6000 3 + 10) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega


/-! ## 6. `checkAncillaZStmt`, Probe Initializers, `queryStabStmt` & `decideToffoliStmt` -/

def stabQueryCode : StabQuery → Nat
  | .plus => 0
  | .minus => 1
  | .unknown => 2

def toffoliActionCode : ToffoliAction → Nat
  | .drop => 0
  | .toCnotA => 1
  | .toCnotB => 2
  | .keep => 3

/-- Prefix predicate for `isAncillaOnlyZ anc q` over wires `0 .. k - 1`. -/
def isAncOnlyZPrefix {m : Nat} (anc : Nat) (q : Pauli m) (k : Nat) : Bool :=
  (List.finRange m).all fun i =>
    !decide (i.val < k) || (!q.x i && (decide (i.val < anc) || !q.z i))

theorem isAncOnlyZPrefix_zero {m : Nat} (anc : Nat) (q : Pauli m) :
    isAncOnlyZPrefix anc q 0 = true := by
  unfold isAncOnlyZPrefix; rw [List.all_eq_true]; intro i _; simp

theorem isAncOnlyZPrefix_full {m : Nat} (anc : Nat) (q : Pauli m) :
    isAncOnlyZPrefix anc q m = isAncillaOnlyZ anc q := by
  unfold isAncOnlyZPrefix isAncillaOnlyZ
  congr 1; funext i; simp [i.isLt]

theorem isAncOnlyZPrefix_succ {m : Nat} (anc : Nat) (q : Pauli m) (k : Nat) (hk : k < m) :
    isAncOnlyZPrefix anc q (k + 1) =
      (isAncOnlyZPrefix anc q k && (!q.x ⟨k, hk⟩ && (decide (k < anc) || !q.z ⟨k, hk⟩))) := by
  cases h : isAncOnlyZPrefix anc q (k + 1)
  · symm
    cases h1 : isAncOnlyZPrefix anc q k
    · rfl
    · simp only [Bool.true_and]
      cases h2 : (!q.x ⟨k, hk⟩ && (decide (k < anc) || !q.z ⟨k, hk⟩))
      · rfl
      · exfalso
        have hall : isAncOnlyZPrefix anc q (k + 1) = true := by
          unfold isAncOnlyZPrefix; rw [List.all_eq_true]
          intro i _
          by_cases hik : i.val = k
          · have hi : i = ⟨k, hk⟩ := Fin.ext hik; subst hi; simp [h2]
          · by_cases hlt : i.val < k
            · unfold isAncOnlyZPrefix at h1; rw [List.all_eq_true] at h1
              have := h1 i (List.mem_finRange i)
              simp only [hlt, decide_true, Bool.not_true, Bool.false_or] at this
              simp [this]
            · have hge : ¬ (i.val < k + 1) := by omega
              simp [hge]
        rw [hall] at h; cases h
  · symm
    unfold isAncOnlyZPrefix at h; rw [List.all_eq_true] at h
    have hk' := h ⟨k, hk⟩ (List.mem_finRange ⟨k, hk⟩)
    simp only [Nat.lt_succ_self, decide_true, Bool.not_true, Bool.false_or] at hk'
    have hprev : isAncOnlyZPrefix anc q k = true := by
      unfold isAncOnlyZPrefix; rw [List.all_eq_true]
      intro i _
      by_cases hlt : i.val < k
      · have hi := h i (List.mem_finRange i)
        have hlt1 : i.val < k + 1 := by omega
        simp only [hlt1, decide_true, Bool.not_true, Bool.false_or] at hi
        simp [hi]
      · simp [hlt]
    rw [hprev, hk']; rfl

private def checkAncStepBody : ArrStmt NR :=
  let eSub : Ex NR := .sub (.reg rCAnc) (.reg rBI)
  .seq (.base (.seq (setE rIdxA eF_i) (.seq (setE rIdxB eF_mi) (setE rIdxC eSub))))
    (.seq (.ifBit 1 rIdxA (.base (clear rQOk)) (.base .skip))
      (.seq (ifZArr rIdxC (.ifBit 1 rIdxB (.base (clear rQOk)) (.base .skip)) (.base .skip))
        (.base (.inc rBI))))

/-- Check `isAncillaOnlyZ anc q` and `q.sign` on frame `rTFrame`, store `stabQueryCode` in `rQRes`,
    and advance `rTFrame := rTFrame + rTStride`. -/
def checkAncillaZStmt : ArrStmt NR :=
  .seq (.base (.seq (setE rQOk (.const 1)) (.seq (clear rBI) (setE rBL (.reg rTM)))))
    (.seq (.whileDec rBL checkAncStepBody)
      (.seq (ifZArr rQOk
          (.base (setE rQRes (.const 2)))
          (.seq (.base (setE rIdxA eF_2m))
            (.ifBit 1 rIdxA (.base (setE rQRes (.const 1))) (.base (clear rQRes)))))
        (.base (.seq (setE rTNext eF_next) (.seq (setE rTFrame (.reg rTNext)) (clear rBI))))))

private theorem good_eSub : Good (.sub (.reg rCAnc) (.reg rBI)) :=
  ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by decide⟩

private theorem queryBound_setR_qok {B BF : Nat} {ρ : Regs NR} (hq : QueryBound B BF ρ)
    {v : Nat} (hv : v ≤ B) : QueryBound B BF (setR ρ rQOk v) := by
  refine ⟨⟨hq.1.1.setR rQOk (by decide) v,
    by simp [setR, Fin.ext_iff, hq.1.2.1], by simp [setR, Fin.ext_iff, hq.1.2.2.1],
    fun r hr => by
      have hne : r ≠ rQOk := by revert r hr; decide
      simp [setR, hne]; exact hq.1.2.2.2 r hr⟩,
    by simp [setR, Fin.ext_iff, hq.2.1], by simp [setR, Fin.ext_iff, hq.2.2.1],
    by simp [setR, Fin.ext_iff, hq.2.2.2.1], by simp [setR, Fin.ext_iff, hq.2.2.2.2.1],
    by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.1], by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.1],
    by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.1], by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.1],
    by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.1], by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.1],
    by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.2.1], by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.2.2.1],
    by rw [setR_same]; exact hv, by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩

private theorem queryBound_setR_qres {B BF : Nat} {ρ : Regs NR} (hq : QueryBound B BF ρ)
    {v : Nat} (hv : v ≤ B) : QueryBound B BF (setR ρ rQRes v) := by
  refine ⟨⟨hq.1.1.setR rQRes (by decide) v,
    by simp [setR, Fin.ext_iff, hq.1.2.1], by simp [setR, Fin.ext_iff, hq.1.2.2.1],
    fun r hr => by
      have hne : r ≠ rQRes := by revert r hr; decide
      simp [setR, hne]; exact hq.1.2.2.2 r hr⟩,
    by simp [setR, Fin.ext_iff, hq.2.1], by simp [setR, Fin.ext_iff, hq.2.2.1],
    by simp [setR, Fin.ext_iff, hq.2.2.2.1], by simp [setR, Fin.ext_iff, hq.2.2.2.2.1],
    by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.1], by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.1],
    by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.1], by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.1],
    by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.1], by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.1],
    by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.2.1], by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.2.2.1],
    by simp [setR, Fin.ext_iff, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1], by rw [setR_same]; exact hv⟩

theorem checkAncillaZStmt_spec {w : List OutSym} {m : Nat} (B BF F anc : Nat) (q : Pauli m)
    (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hB : m + anc + 10 ≤ B) (hBBF : 2 * B + 2 ≤ BF) (hBF : F + 4 * m + 10 ≤ BF)
    (hq : QueryBound B BF ρ) (hm : ρ rTM = m) (hSt : ρ rTStride = 2 * m + 1)
    (hAnc : ρ rCAnc = anc) (hF : ρ rTFrame = F) (hP : PauliAt m F q A) :
    ∃ ρ',
      AgreeExcept QueryRegs ρ ρ' ∧ QueryBound B BF ρ' ∧
      ρ' rTFrame = F + (2 * m + 1) ∧
      ρ' rQRes = stabQueryCode (if isAncillaOnlyZ anc q then if q.sign then .minus else .plus else .unknown) ∧
      ArrRuns w checkAncillaZStmt ρ pos A ρ' pos A ((m + 2) * cb BF 3000 2) [] := by
  -- Loop lemma
  have hLoop : ∀ (rem k : Nat) (ρs : Regs NR),
      k + rem = m →
      QueryBound B BF ρs →
      ρs rTM = m → ρs rCAnc = anc → ρs rTFrame = F →
      ρs rBI = k → ρs rBL = rem →
      ρs rQOk = (if isAncOnlyZPrefix anc q k then 1 else 0) →
      ∃ ρe,
        AgreeExcept QueryRegs ρs ρe ∧ QueryBound B BF ρe ∧
        ρe rTFrame = F ∧ ρe rQOk = (if isAncOnlyZPrefix anc q m then 1 else 0) ∧
        ArrRuns w (.whileDec rBL checkAncStepBody) ρs pos A ρe pos A (rem * cb BF 2500 2 + 2) [] := by
    intro rem
    induction rem with
    | zero =>
      intro k ρs hkm hqs _ _ hFs _ hLs hOk
      have hk : k = m := by omega
      subst hk
      exact ⟨ρs, agreeExcept_refl _ _, hqs, hFs, hOk, ⟨2, by omega, ArrExec.whileDecZ hLs⟩⟩
    | succ rem ih =>
      intro k ρs hkm hqs hms hAncs hFs hIs hLs hOk
      have hk : k < m := by omega
      let ρ1 := setR ρs rBL rem
      have hq1 : QueryBound B BF ρ1 :=
        queryBound_of_conj hqs (agreeExcept_setR (by decide) _)
          (conjBound_setR hqs.1 (by decide) (by omega))
      have hF1 : ρ1 rTFrame = F := by simp [ρ1, setR, Fin.ext_iff, hFs]
      have hm1 : ρ1 rTM = m := by simp [ρ1, setR, Fin.ext_iff, hms]
      have hA1 : ρ1 rCAnc = anc := by simp [ρ1, setR, Fin.ext_iff, hAncs]
      have hI1 : ρ1 rBI = k := by simp [ρ1, setR, Fin.ext_iff, hIs]
      have hOk1 : ρ1 rQOk = (if isAncOnlyZPrefix anc q k then 1 else 0) := by simp [ρ1, setR, Fin.ext_iff, hOk]
      -- Set rIdxA := F+k, rIdxB := F+m+k, rIdxC := anc - k
      have rA := setE_arr (w := w) BF rIdxA (by decide) eF_i good_eF_i ρ1 pos A hq1.1.1
        (by simp [eF_i, Ex.AllLe, Ex.eval, hF1, hI1]; omega) (hq1.1.2.2.2 rIdxA (by decide))
        (F + k) (by simp [eF_i, Ex.eval, hF1, hI1]) ⟨by decide, by decide⟩
      let ρ2a := setR ρ1 rIdxA (F + k)
      have hq2a : QueryBound B BF ρ2a := queryBound_of_conj hq1 (agreeExcept_setR (by decide) _) (conjBound_setR hq1.1 (by decide) (by omega))
      have rB := setE_arr (w := w) BF rIdxB (by decide) eF_mi good_eF_mi ρ2a pos A hq2a.1.1
        (by simp [ρ2a, eF_mi, Ex.AllLe, Ex.eval, setR, Fin.ext_iff, hF1, hm1, hI1]; omega)
        (hq2a.1.2.2.2 rIdxB (by decide)) (F + m + k)
        (by simp [ρ2a, eF_mi, Ex.eval, setR, Fin.ext_iff, hF1, hm1, hI1]) ⟨by decide, by decide⟩
      let ρ2b := setR ρ2a rIdxB (F + m + k)
      have hq2b : QueryBound B BF ρ2b := queryBound_of_conj hq2a (agreeExcept_setR (by decide) _) (conjBound_setR hq2a.1 (by decide) (by omega))
      have rC := setE_arr (w := w) BF rIdxC (by decide) (.sub (.reg rCAnc) (.reg rBI)) good_eSub ρ2b pos A hq2b.1.1
        (by simp [ρ2b, ρ2a, Ex.AllLe, setR, Fin.ext_iff, hA1, hI1]; omega)
        (hq2b.1.2.2.2 rIdxC (by decide)) (anc - k)
        (by simp [ρ2b, ρ2a, Ex.eval, setR, Fin.ext_iff, hA1, hI1]) ⟨by decide, by decide⟩
      let ρ2 := setR ρ2b rIdxC (anc - k)
      have hq2 : QueryBound B BF ρ2 := queryBound_of_conj hq2b (agreeExcept_setR (by decide) _) (conjBound_setR hq2b.1 (by decide) (by omega))
      have rBase : ArrRuns w (.base (.seq (setE rIdxA eF_i) (.seq (setE rIdxB eF_mi) (setE rIdxC (.sub (.reg rCAnc) (.reg rBI))))))
          ρ1 pos A ρ2 pos A (cb BF 1800 2) [] := by
        obtain ⟨c1, hc1, he1⟩ := rA; obtain ⟨c2, hc2, he2⟩ := rB; obtain ⟨c3, hc3, he3⟩ := rC
        cases he1 with | base he1 => cases he2 with | base he2 => cases he3 with | base he3 =>
        exact ArrRuns.out' (ArrRuns.of_base A ⟨c1 + (c2 + c3), by unfold cb at hc1 hc2 hc3 ⊢; omega,
          Exec.seq he1 (Exec.seq he2 he3)⟩) (by simp)
      -- Check A 1 (F + k) = q.x ⟨k, hk⟩
      have hA2v : ρ2 rIdxA = F + k := by simp [ρ2, ρ2b, ρ2a, setR, Fin.ext_iff]
      have hB2v : ρ2 rIdxB = F + m + k := by simp [ρ2, ρ2b, setR, Fin.ext_iff]
      have hC2v : ρ2 rIdxC = anc - k := setR_same _ _ _
      have hOk2 : ρ2 rQOk = (if isAncOnlyZPrefix anc q k then 1 else 0) := by
        simp [ρ2, ρ2b, ρ2a, setR, Fin.ext_iff, hOk1]
      let ok1 : Bool := isAncOnlyZPrefix anc q k && !q.x ⟨k, hk⟩
      let ρ3 := if q.x ⟨k, hk⟩ then setR ρ2 rQOk 0 else ρ2
      have hOk3 : ρ3 rQOk = (if ok1 then 1 else 0) := by
        by_cases hxq : q.x ⟨k, hk⟩ = true <;> simp [ρ3, ok1, hxq, hOk2]
      have hq3 : QueryBound B BF ρ3 := by
        dsimp [ρ3]; cases q.x ⟨k, hk⟩
        · exact hq2
        · exact queryBound_setR_qok hq2 (Nat.zero_le _)
      have hAg23 : AgreeExcept QueryRegs ρ2 ρ3 := by
        dsimp [ρ3]; cases q.x ⟨k, hk⟩
        · exact agreeExcept_refl _ _
        · exact agreeExcept_setR (by decide) 0
      have rChkX : ArrRuns w (.ifBit 1 rIdxA (.base (clear rQOk)) (.base .skip))
          ρ2 pos A ρ3 pos A (2 * (F + k) + 10 * B + 20) [] := by
        have hqx : A 1 (ρ2 rIdxA) = q.x ⟨k, hk⟩ := by rw [hA2v]; exact hP.1 ⟨k, hk⟩
        cases hqxv : q.x ⟨k, hk⟩ with
        | true =>
          have ht : A 1 (ρ2 rIdxA) = true := hqx.trans hqxv
          have hc := clear_spec (w := w) rQOk ρ2 pos
          obtain ⟨cc, hcc, hec⟩ := hc
          refine ⟨2 * ρ2 rIdxA + 3 + cc, ?_, ?_⟩
          · rw [hA2v]; have := hq2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
          · simpa [ρ3, hqxv] using ArrExec.ifBitT ht (ArrExec.base hec)
        | false =>
          have hf : A 1 (ρ2 rIdxA) = false := hqx.trans hqxv
          refine ⟨2 * ρ2 rIdxA + 3 + (0 + 1), by rw [hA2v]; omega, ?_⟩
          simpa [ρ3, hqxv] using ArrExec.ifBitF hf (ArrExec.base (Exec.skip ρ2 pos))
      -- Check if anc - k = 0 (i.e. anc ≤ k) and A 1 (F + m + k) = q.z ⟨k, hk⟩
      have hB3v : ρ3 rIdxB = F + m + k := by
        dsimp [ρ3]; cases q.x ⟨k, hk⟩ <;> simp [setR, Fin.ext_iff, hB2v]
      have hC3v : ρ3 rIdxC = anc - k := by
        dsimp [ρ3]; cases q.x ⟨k, hk⟩ <;> simp [setR, Fin.ext_iff, hC2v]
      let ρ4 := if anc - k = 0 ∧ q.z ⟨k, hk⟩ = true then setR ρ3 rQOk 0 else ρ3
      have hOk4 : ρ4 rQOk = (if isAncOnlyZPrefix anc q (k + 1) then 1 else 0) := by
        rw [isAncOnlyZPrefix_succ anc q k hk]
        dsimp [ρ4]
        by_cases hlt : k < anc
        · have hnz : anc - k ≠ 0 := by omega
          simp [hlt, hnz, hOk3, ok1]
        · have hz : anc - k = 0 := by omega
          cases hzv : q.z ⟨k, hk⟩ <;> simp [hlt, hz, hOk3, ok1, setR]
      have hq4 : QueryBound B BF ρ4 := by
        dsimp [ρ4]; split
        · exact queryBound_setR_qok hq3 (Nat.zero_le _)
        · exact hq3
      have hAg34 : AgreeExcept QueryRegs ρ3 ρ4 := by
        dsimp [ρ4]; split
        · exact agreeExcept_setR (by decide) 0
        · exact agreeExcept_refl _ _
      have rChkZ : ArrRuns w (ifZArr rIdxC (.ifBit 1 rIdxB (.base (clear rQOk)) (.base .skip)) (.base .skip))
          ρ3 pos A ρ4 pos A (2 * (F + m + k) + 10 * B + 40) [] := by
        refine (ifZArr_spec (w := w) (2 * (F + m + k) + 10 * B + 20) rIdxC _ _
          ρ3 ρ4 pos pos A A [] hq3.1.2.1 hq3.1.2.2.1 hq4.1.2.1 hq4.1.2.2.1 ?_).mono (by omega)
        by_cases hcz : ρ3 rIdxC = 0
        · simp only [hcz, ↓reduceIte]
          have hcz' : anc - k = 0 := hC3v ▸ hcz
          have hqz : A 1 (ρ3 rIdxB) = q.z ⟨k, hk⟩ := by rw [hB3v]; exact hP.2.1 ⟨k, hk⟩
          cases hqzv : q.z ⟨k, hk⟩ with
          | true =>
            have ht : A 1 (ρ3 rIdxB) = true := hqz.trans hqzv
            obtain ⟨cc, hcc, hec⟩ := clear_spec (w := w) rQOk ρ3 pos
            refine ⟨2 * ρ3 rIdxB + 3 + cc, ?_, ?_⟩
            · rw [hB3v]; have := hq3.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
            · simpa [ρ4, hcz', hqzv] using ArrExec.ifBitT ht (ArrExec.base hec)
          | false =>
            have hf : A 1 (ρ3 rIdxB) = false := hqz.trans hqzv
            refine ⟨2 * ρ3 rIdxB + 3 + (0 + 1), by rw [hB3v]; omega, ?_⟩
            simpa [ρ4, hcz', hqzv] using ArrExec.ifBitF hf (ArrExec.base (Exec.skip ρ3 pos))
        · simp only [hcz, ↓reduceIte]
          have hcz' : anc - k ≠ 0 := fun h => hcz (hC3v.trans h)
          have h4eq : ρ4 = ρ3 := by simp [ρ4, hcz']
          rw [h4eq]
          exact ⟨0, by omega, ArrExec.base (Exec.skip ρ3 pos)⟩
      -- Inc rBI
      have hI4 : ρ4 rBI = k := by
        dsimp [ρ4, ρ3]; split <;> (try cases q.x ⟨k, hk⟩) <;> simp [ρ2, ρ2b, ρ2a, setR, Fin.ext_iff, hI1]
      have rInc : ArrRuns w (.base (.inc rBI)) ρ4 pos A (setR ρ4 rBI (k + 1)) pos A 1 [] := by
        have h := Runs.inc (w := w) rBI ρ4 pos; rw [hI4] at h; exact ArrRuns.of_base A h
      let ρ5 := setR ρ4 rBI (k + 1)
      have hq5 : QueryBound B BF ρ5 := queryBound_of_conj hq4 (agreeExcept_setR (by decide) _) (conjBound_setR hq4.1 (by decide) (by omega))
      have hAg15 : AgreeExcept QueryRegs ρ1 ρ5 :=
        agreeExcept_trans (agreeExcept_setR (by decide) _)
          (agreeExcept_trans (agreeExcept_setR (by decide) _)
            (agreeExcept_trans (agreeExcept_setR (by decide) _)
              (agreeExcept_trans hAg23 (agreeExcept_trans hAg34 (agreeExcept_setR (by decide) _)))))
      have hStepRun : ArrRuns w checkAncStepBody ρ1 pos A ρ5 pos A (cb BF 2400 2) [] := by
        have hAll := rBase.seq (rChkX.seq (rChkZ.seq rInc))
        refine ArrRuns.out' (hAll.mono ?_) (by simp)
        have hB1 : BF + 1 ≤ (BF + 1) ^ 2 := by
          calc BF + 1 = (BF + 1) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (BF + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
        unfold cb; omega
      have hF5 : ρ5 rTFrame = F := by
        dsimp [ρ5, ρ4, ρ3]; split <;> (try cases q.x ⟨k, hk⟩) <;> simp [ρ2, ρ2b, ρ2a, setR, Fin.ext_iff, hF1]
      have hL5 : ρ5 rBL = rem := by
        dsimp [ρ5, ρ4, ρ3]; split <;> (try cases q.x ⟨k, hk⟩) <;> simp [ρ2, ρ2b, ρ2a, ρ1, setR, Fin.ext_iff]
      have hOk5 : ρ5 rQOk = (if isAncOnlyZPrefix anc q (k + 1) then 1 else 0) := by
        simp [ρ5, setR, Fin.ext_iff, hOk4]
      obtain ⟨ρe, hAg5e, hqe, hFe, hOke, hRest⟩ :=
        ih (k + 1) ρ5 (by omega) hq5
          ((hAg15 rTM (by decide)).trans hm1) ((hAg15 rCAnc (by decide)).trans hA1)
          hF5 (setR_same _ _ _) hL5 hOk5
      obtain ⟨cs, hcs, hes⟩ := hStepRun
      obtain ⟨cr, hcr, her⟩ := hRest
      refine ⟨ρe, agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_trans hAg15 hAg5e),
        hqe, hFe, hOke, ⟨2 + cs + 1 + cr, ?_, ?_⟩⟩
      · have h1 : (rem + 1) * cb BF 2500 2 = rem * cb BF 2500 2 + cb BF 2500 2 := by
          rw [Nat.add_mul, Nat.one_mul]
        have h2 : cb BF 2400 2 + 3 ≤ cb BF 2500 2 := by unfold cb; have := one_le_pw BF 2; omega
        omega
      · simpa using ArrExec.whileDecS hLs hes her
  -- Full checkAncillaZStmt
  unfold checkAncillaZStmt
  -- Setup: rQOk := 1, clear rBI, rBL := rTM
  have rOk := setE_arr (w := w) BF rQOk (by decide) (.const 1) ⟨by simp [Ex.regs], by decide⟩
    ρ pos A hq.1.1 (by simp [Ex.AllLe]; omega) (by have := hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
    1 rfl ⟨by decide, by decide⟩
  let ρ1a := setR ρ rQOk 1
  have hq1a : QueryBound B BF ρ1a := queryBound_setR_qok hq (by omega)
  have rClr : ArrRuns w (.base (clear rBI)) ρ1a pos A (setR ρ1a rBI 0) pos A (10 * BF + 10) [] :=
    ArrRuns.of_base A ((clear_spec (w := w) rBI ρ1a pos).mono (by have := hq1a.1.2.2.2 rBI (by decide); omega))
  let ρ1b := setR ρ1a rBI 0
  have hq1b : QueryBound B BF ρ1b := queryBound_of_conj hq1a (agreeExcept_setR (by decide) _) (conjBound_setR hq1a.1 (by decide) (Nat.zero_le _))
  have hm1b : ρ1b rTM = m := by simp [ρ1b, ρ1a, setR, Fin.ext_iff, hm]
  have rSetBL := setE_reg_arr (w := w) BF rBL rTM (by decide) (by decide) ρ1b pos A hq1b.1.1
    (by omega) (hq1b.1.2.2.2 rBL (by decide))
  rw [hm1b] at rSetBL
  let ρ1 := setR ρ1b rBL m
  have hq1 : QueryBound B BF ρ1 := queryBound_of_conj hq1b (agreeExcept_setR (by decide) _) (conjBound_setR hq1b.1 (by decide) (by omega))
  have hAg01 : AgreeExcept QueryRegs ρ ρ1 :=
    agreeExcept_trans (agreeExcept_setR (by decide) _)
      (agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_setR (by decide) _))
  have rSetup : ArrRuns w (.base (.seq (setE rQOk (.const 1)) (.seq (clear rBI) (setE rBL (.reg rTM)))))
      ρ pos A ρ1 pos A (cb BF 1300 2) [] := by
    obtain ⟨c1, hc1, he1⟩ := rOk; obtain ⟨c2, hc2, he2⟩ := rClr; obtain ⟨c3, hc3, he3⟩ := rSetBL
    cases he1 with | base he1 => cases he2 with | base he2 => cases he3 with | base he3 =>
    refine ArrRuns.out' (ArrRuns.of_base A ⟨c1 + (c2 + c3), ?_, Exec.seq he1 (Exec.seq he2 he3)⟩) (by simp)
    have hB1 : BF + 1 ≤ (BF + 1) ^ 2 := by
      calc BF + 1 = (BF + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (BF + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold cb at hc1 hc3 ⊢; omega
  obtain ⟨ρ2, hAg12, hq2, hF2, hOk2, rLoop⟩ :=
    hLoop m 0 ρ1 (Nat.zero_add m) hq1
      (by simp [ρ1, ρ1b, ρ1a, setR, Fin.ext_iff, hm])
      (by simp [ρ1, ρ1b, ρ1a, setR, Fin.ext_iff, hAnc])
      (by simp [ρ1, ρ1b, ρ1a, setR, Fin.ext_iff, hF])
      (by simp [ρ1, ρ1b, setR, Fin.ext_iff]) (setR_same _ _ _)
      (by rw [isAncOnlyZPrefix_zero]; simp [ρ1, ρ1b, ρ1a, setR, Fin.ext_iff])
  rw [isAncOnlyZPrefix_full] at hOk2
  -- Compute rQRes from rQOk and A 1 (F + 2*m)
  let resCode := stabQueryCode (if isAncillaOnlyZ anc q then if q.sign then .minus else .plus else .unknown)
  have hResBranch : ∃ ρ3,
      AgreeExcept QueryRegs ρ2 ρ3 ∧ QueryBound B BF ρ3 ∧
      ρ3 rTFrame = F ∧ ρ3 rQRes = resCode ∧
      ArrRuns w (ifZArr rQOk
          (.base (setE rQRes (.const 2)))
          (.seq (.base (setE rIdxA eF_2m))
            (.ifBit 1 rIdxA (.base (setE rQRes (.const 1))) (.base (clear rQRes)))))
        ρ2 pos A ρ3 pos A (cb BF 1300 2) [] := by
    cases hiz : isAncillaOnlyZ anc q with
    | false =>
      rw [hiz] at hOk2; simp only [Bool.false_eq_true, ↓reduceIte] at hOk2
      have r2 := setE_arr (w := w) BF rQRes (by decide) (.const 2) ⟨by simp [Ex.regs], by decide⟩
        ρ2 pos A hq2.1.1 (by simp [Ex.AllLe]; omega) (by have := hq2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega)
        2 rfl ⟨by decide, by decide⟩
      let ρ3 := setR ρ2 rQRes 2
      have hq3 : QueryBound B BF ρ3 := queryBound_setR_qres hq2 (by omega)
      refine ⟨ρ3, agreeExcept_setR (by decide) 2, hq3, by simp [ρ3, setR, Fin.ext_iff, hF2],
        by simp [ρ3, resCode, hiz, stabQueryCode],
        (ifZArr_spec (w := w) (cb BF 1250 2) rQOk _ _ ρ2 ρ3 pos pos A A []
          hq2.1.2.1 hq2.1.2.2.1 hq3.1.2.1 hq3.1.2.2.1
          (by simp only [hOk2, ↓reduceIte]; exact r2.mono (cb_c (by omega)))).mono (by unfold cb; have := one_le_pw BF 2; omega)⟩
    | true =>
      rw [hiz] at hOk2; simp only [↓reduceIte] at hOk2
      have hm2 : ρ2 rTM = m := (hAg12 rTM (by decide)).trans (by simp [ρ1, ρ1b, ρ1a, setR, Fin.ext_iff, hm])
      have rIdx := setE_arr (w := w) BF rIdxA (by decide) eF_2m good_eF_2m ρ2 pos A hq2.1.1
        (by simp [eF_2m, Ex.AllLe, Ex.eval, hF2, hm2]; omega) (hq2.1.2.2.2 rIdxA (by decide))
        (F + 2 * m) (by simp [eF_2m, Ex.eval, hF2, hm2]) ⟨by decide, by decide⟩
      let ρ2a := setR ρ2 rIdxA (F + 2 * m)
      have hq2a : QueryBound B BF ρ2a := queryBound_of_conj hq2 (agreeExcept_setR (by decide) _) (conjBound_setR hq2.1 (by decide) (by omega))
      have hSign : A 1 (ρ2a rIdxA) = q.sign := by dsimp [ρ2a]; rw [setR_same]; exact hP.2.2.1
      cases hqs : q.sign with
      | true =>
        have r1 := setE_arr (w := w) BF rQRes (by decide) (.const 1) ⟨by simp [Ex.regs], by decide⟩
          ρ2a pos A hq2a.1.1 (by simp [Ex.AllLe]; omega) (by have := hq2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega)
          1 rfl ⟨by decide, by decide⟩
        obtain ⟨c1, hc1, he1⟩ := r1
        let ρ3 := setR ρ2a rQRes 1
        have hq3 : QueryBound B BF ρ3 := queryBound_setR_qres hq2a (by omega)
        have rBit : ArrRuns w (.ifBit 1 rIdxA (.base (setE rQRes (.const 1))) (.base (clear rQRes)))
            ρ2a pos A ρ3 pos A (2 * (F + 2 * m) + 3 + cb BF 600 2) [] :=
          ⟨2 * ρ2a rIdxA + 3 + c1, by dsimp [ρ2a]; rw [setR_same]; omega, ArrExec.ifBitT (hSign.trans hqs) he1⟩
        refine ⟨ρ3, agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_setR (by decide) _), hq3,
          by simp [ρ3, ρ2a, setR, Fin.ext_iff, hF2], by simp [ρ3, resCode, hiz, hqs, stabQueryCode],
          (ifZArr_spec (w := w) (cb BF 1250 2) rQOk _ _ ρ2 ρ3 pos pos A A []
            hq2.1.2.1 hq2.1.2.2.1 hq3.1.2.1 hq3.1.2.2.1
            (by simp only [hOk2, show (1 : Nat) ≠ 0 from by decide, ↓reduceIte]
                refine ArrRuns.out' ((rIdx.seq rBit).mono ?_) (by simp)
                have hB1 : BF + 1 ≤ (BF + 1) ^ 2 := by
                  calc BF + 1 = (BF + 1) ^ 1 := (Nat.pow_one _).symm
                    _ ≤ (BF + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
                unfold cb; omega)).mono (by unfold cb; have := one_le_pw BF 2; omega)⟩
      | false =>
        obtain ⟨cc, hcc, hec⟩ := clear_spec (w := w) rQRes ρ2a pos
        let ρ3 := setR ρ2a rQRes 0
        have hq3 : QueryBound B BF ρ3 := queryBound_setR_qres hq2a (Nat.zero_le _)
        have rBit : ArrRuns w (.ifBit 1 rIdxA (.base (setE rQRes (.const 1))) (.base (clear rQRes)))
            ρ2a pos A ρ3 pos A (2 * (F + 2 * m) + 10 * B + 20) [] :=
          ⟨2 * ρ2a rIdxA + 3 + (cc + 1), by dsimp [ρ2a]; rw [setR_same]; have := hq2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega,
            ArrExec.ifBitF (hSign.trans hqs) (ArrExec.base hec)⟩
        refine ⟨ρ3, agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_setR (by decide) _), hq3,
          by simp [ρ3, ρ2a, setR, Fin.ext_iff, hF2], by simp [ρ3, resCode, hiz, hqs, stabQueryCode],
          (ifZArr_spec (w := w) (cb BF 1250 2) rQOk _ _ ρ2 ρ3 pos pos A A []
            hq2.1.2.1 hq2.1.2.2.1 hq3.1.2.1 hq3.1.2.2.1
            (by simp only [hOk2, show (1 : Nat) ≠ 0 from by decide, ↓reduceIte]
                refine ArrRuns.out' ((rIdx.seq rBit).mono ?_) (by simp)
                have hB1 : BF + 1 ≤ (BF + 1) ^ 2 := by
                  calc BF + 1 = (BF + 1) ^ 1 := (Nat.pow_one _).symm
                    _ ≤ (BF + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
                unfold cb; omega)).mono (by unfold cb; have := one_le_pw BF 2; omega)⟩
  obtain ⟨ρ3, hAg23, hq3, hF3, hRes3, rRes⟩ := hResBranch
  -- Advance rTFrame := F + (2 * m + 1)
  have hSt3 : ρ3 rTStride = 2 * m + 1 :=
    (hAg23 rTStride (by decide)).trans ((hAg12 rTStride (by decide)).trans ((hAg01 rTStride (by decide)).trans hSt))
  have rNx := setE_arr (w := w) BF rTNext (by decide) eF_next good_eF_next ρ3 pos A hq3.1.1
    (by simp [eF_next, Ex.AllLe, Ex.eval, hF3, hSt3]; omega) (hq3.1.2.2.2 rTNext (by decide))
    (F + (2 * m + 1)) (by simp [eF_next, Ex.eval, hF3, hSt3]) ⟨by decide, by decide⟩
  let ρ3a := setR ρ3 rTNext (F + (2 * m + 1))
  have hq3a : QueryBound B BF ρ3a := queryBound_of_conj hq3 (agreeExcept_setR (by decide) _) (conjBound_setR hq3.1 (by decide) (by omega))
  obtain ⟨ρ4, hAg34, hb4, hF4, _, rFin⟩ :=
    conjFinish_spec (w := w) BF m F ρ3a pos A hq3a.1 (setR_same _ _ _) hBF
  have rAdv : ArrRuns w (.base (.seq (setE rTNext eF_next) (.seq (setE rTFrame (.reg rTNext)) (clear rBI))))
      ρ3 pos A ρ4 pos A (cb BF 1300 2) [] := by
    obtain ⟨c1, hc1, he1⟩ := rNx; obtain ⟨c2, hc2, he2⟩ := rFin
    cases he1 with | base he1 => cases he2 with | base he2 =>
    exact ArrRuns.out' (ArrRuns.of_base A ⟨c1 + c2, by unfold cb at hc1 hc2 ⊢; omega, Exec.seq he1 he2⟩) (by simp)
  have hAgAll := agreeExcept_trans hAg01 (agreeExcept_trans hAg12 (agreeExcept_trans hAg23
    (agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_mono conjRegs_sub_queryRegs hAg34))))
  refine ⟨ρ4, hAgAll, queryBound_of_conj hq3a hAg34 hb4, hF4,
    (hAg34 rQRes (by decide)).trans (by simp [ρ3a, setR, Fin.ext_iff, hRes3, resCode]), ?_⟩
  have hAll := rSetup.seq (rLoop.seq (rRes.seq rAdv))
  refine ArrRuns.out' (hAll.mono ?_) (by simp)
  have hMul : (m + 2) * cb BF 3000 2 = m * cb BF 3000 2 + 2 * cb BF 3000 2 := by rw [Nat.add_mul]
  have hL : m * cb BF 2500 2 + 2 ≤ m * cb BF 3000 2 + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left m (cb_c (by omega))) 2
  have hR : cb BF 1300 2 + 2 + cb BF 1300 2 + cb BF 1300 2 ≤ 2 * cb BF 3000 2 := by
    unfold cb; have := one_le_pw BF 2; omega
  rw [hMul]; omega

/-! ### Probe initializers, full stabilizer queries, and `decideToffoliStmt` -/

def initProbeZStmt (rWire : Rg) : ArrStmt NR :=
  .seq (.base (setE rIdxA (.add (.reg rTFrame) (.add (.reg rTM) (.reg rWire)))))
    (.setBit 1 rIdxA)

def initProbeXStmt (rWire : Rg) : ArrStmt NR :=
  .seq (.base (setE rIdxA (.add (.reg rTFrame) (.reg rWire))))
    (.setBit 1 rIdxA)

def initProbeZZStmt (rW1 rW2 : Rg) : ArrStmt NR :=
  ifEqArr rW1 rW2 (.base .skip) (.seq (initProbeZStmt rW1) (initProbeZStmt rW2))

theorem initProbeZStmt_spec {w : List OutSym} {m : Nat} (B BF F : Nat)
    (rWire : Rg) (hrW : rWire ∉ scratch) (hrW_ne : rWire ≠ rIdxA)
    (q : Fin m) (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hBF : F + 2 * m + 10 ≤ BF)
    (hq : QueryBound B BF ρ) (hm : ρ rTM = m) (hF : ρ rTFrame = F) (hW : ρ rWire = q.val)
    (hFresh : FreshFrom F A) :
    ∃ ρ' A',
      AgreeExcept [rIdxA] ρ ρ' ∧ QueryBound B BF ρ' ∧
      (∀ idx, A' 0 idx = A 0 idx) ∧
      PauliAt m F (pauliZ q) A' ∧
      ArrRuns w (initProbeZStmt rWire) ρ pos A ρ' pos A' (cb BF 1300 2) [] := by
  let e : Ex NR := .add (.reg rTFrame) (.add (.reg rTM) (.reg rWire))
  have hg : Good e := ⟨fun r hr => by
    simp only [e, Ex.regs, List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · decide
    · decide
    · exact hrW, by simp [e, Ex.need]⟩
  have hle : e.AllLe ρ BF := by
    simp only [e, Ex.AllLe, Ex.eval, hF, hm, hW]
    have := q.isLt
    exact ⟨by omega, by omega, ⟨by omega, by omega, by omega⟩⟩
  have hev : e.eval ρ = F + m + q.val := by
    simp only [e, Ex.eval, hF, hm, hW]; omega
  let ρ1 := setR ρ rIdxA (F + m + q.val)
  have r1 : ArrRuns w (.base (setE rIdxA e)) ρ pos A ρ1 pos A (cb BF 600 2) [] :=
    setE_arr BF rIdxA (by decide) e hg ρ pos A hq.1.1 hle (hq.1.2.2.2 rIdxA (by decide))
      (F + m + q.val) hev ⟨by simp [e, Ex.cc], by simp [e, Ex.dd]⟩
  let A' := setArr A 1 (F + m + q.val)
  have h1val : ρ1 rIdxA = F + m + q.val := by simp [ρ1]
  have r2 : ArrRuns w (.setBit 1 rIdxA) ρ1 pos A ρ1 pos A' (2 * (F + m + q.val) + 3) [] :=
    ⟨2 * ρ1 rIdxA + 3, by rw [h1val]; exact Nat.le_refl _, by simpa [A', h1val] using ArrExec.setBit (w := w) (arr := 1) (r := rIdxA) (ρ := ρ1) (p := pos) (A := A)⟩
  have hb1 : ConjBound BF ρ1 := conjBound_setR hq.1 (by decide) (by have := q.isLt; omega)
  have hAg1 : AgreeExcept [rIdxA] ρ ρ1 := agreeExcept_setR (by simp) _
  have hq1 : QueryBound B BF ρ1 :=
    queryBound_of_conj hq (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg1) hb1
  refine ⟨ρ1, A', hAg1, hq1, fun idx => by simp [A', setArr], ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      simp only [A', setArr, pauliZ]
      have hne : F + i.val ≠ F + m + q.val := by have := i.isLt; omega
      simp [hne, hFresh (F + i.val) (by omega)]
    · intro i
      simp only [A', setArr, pauliZ]
      by_cases hi : i = q
      · subst hi; simp
      · have hne : i.val ≠ q.val := fun h => hi (Fin.ext h)
        simp [hi, hne, hFresh (F + m + i.val) (by omega)]
    · simp only [A', setArr, pauliZ]
      have hne : F + 2 * m ≠ F + m + q.val := by have := q.isLt; omega
      simp [hne, hFresh (F + 2 * m) (by omega)]
    · intro idx hidx
      simp only [A', setArr]
      have hne : idx ≠ F + m + q.val := by have := q.isLt; omega
      simp [hne, hFresh idx (by omega)]
  · refine ArrRuns.out' ((r1.seq r2).mono ?_) (by simp)
    unfold cb; have := one_le_pw BF 2; have := q.isLt
    have hBF1 : BF + 1 ≤ (BF + 1) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_self (BF + 1)
    omega

theorem initProbeXStmt_spec {w : List OutSym} {m : Nat} (B BF F : Nat)
    (rWire : Rg) (hrW : rWire ∉ scratch) (hrW_ne : rWire ≠ rIdxA)
    (q : Fin m) (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hBF : F + 2 * m + 10 ≤ BF)
    (hq : QueryBound B BF ρ) (hF : ρ rTFrame = F) (hW : ρ rWire = q.val)
    (hFresh : FreshFrom F A) :
    ∃ ρ' A',
      AgreeExcept [rIdxA] ρ ρ' ∧ QueryBound B BF ρ' ∧
      (∀ idx, A' 0 idx = A 0 idx) ∧
      PauliAt m F (pauliX q) A' ∧
      ArrRuns w (initProbeXStmt rWire) ρ pos A ρ' pos A' (cb BF 1300 2) [] := by
  let e : Ex NR := .add (.reg rTFrame) (.reg rWire)
  have hg : Good e := ⟨fun r hr => by
    simp only [e, Ex.regs, List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl
    · decide
    · exact hrW, by simp [e, Ex.need]⟩
  have hle : e.AllLe ρ BF := by
    simp only [e, Ex.AllLe, Ex.eval, hF, hW]
    have := q.isLt
    exact ⟨by omega, by omega, by omega⟩
  have hev : e.eval ρ = F + q.val := by
    simp only [e, Ex.eval, hF, hW]
  let ρ1 := setR ρ rIdxA (F + q.val)
  have r1 : ArrRuns w (.base (setE rIdxA e)) ρ pos A ρ1 pos A (cb BF 600 2) [] :=
    setE_arr BF rIdxA (by decide) e hg ρ pos A hq.1.1 hle (hq.1.2.2.2 rIdxA (by decide))
      (F + q.val) hev ⟨by simp [e, Ex.cc], by simp [e, Ex.dd]⟩
  let A' := setArr A 1 (F + q.val)
  have h1val : ρ1 rIdxA = F + q.val := by simp [ρ1]
  have r2 : ArrRuns w (.setBit 1 rIdxA) ρ1 pos A ρ1 pos A' (2 * (F + q.val) + 3) [] :=
    ⟨2 * ρ1 rIdxA + 3, by rw [h1val]; exact Nat.le_refl _, by simpa [A', h1val] using ArrExec.setBit (w := w) (arr := 1) (r := rIdxA) (ρ := ρ1) (p := pos) (A := A)⟩
  have hb1 : ConjBound BF ρ1 := conjBound_setR hq.1 (by decide) (by have := q.isLt; omega)
  have hAg1 : AgreeExcept [rIdxA] ρ ρ1 := agreeExcept_setR (by simp) _
  have hq1 : QueryBound B BF ρ1 :=
    queryBound_of_conj hq (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg1) hb1
  refine ⟨ρ1, A', hAg1, hq1, fun idx => by simp [A', setArr], ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      simp only [A', setArr, pauliX]
      by_cases hi : i = q
      · subst hi; simp
      · have hne : i.val ≠ q.val := fun h => hi (Fin.ext h)
        simp [hi, hne, hFresh (F + i.val) (by omega)]
    · intro i
      simp only [A', setArr, pauliX]
      have hne : F + m + i.val ≠ F + q.val := by have := q.isLt; omega
      simp [hne, hFresh (F + m + i.val) (by omega)]
    · simp only [A', setArr, pauliX]
      have hne : 2 * m ≠ q.val := by have := q.isLt; omega
      simp [hne, hFresh (F + 2 * m) (by omega)]
    · intro idx hidx
      simp only [A', setArr]
      have hne : idx ≠ F + q.val := by have := q.isLt; omega
      simp [hne, hFresh idx (by omega)]
  · refine ArrRuns.out' ((r1.seq r2).mono ?_) (by simp)
    unfold cb; have := one_le_pw BF 2; have := q.isLt
    have hBF1 : BF + 1 ≤ (BF + 1) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_self (BF + 1)
    omega

theorem initProbeZZStmt_spec {w : List OutSym} {m : Nat} (B BF F : Nat)
    (rW1 rW2 : Rg) (hr1 : rW1 ∉ scratch) (hr2 : rW2 ∉ scratch)
    (hr1_ne : rW1 ≠ rIdxA) (hr2_ne : rW2 ≠ rIdxA)
    (a b : Fin m) (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hBF : F + 2 * m + 10 ≤ BF)
    (hq : QueryBound B BF ρ) (hm : ρ rTM = m) (hF : ρ rTFrame = F)
    (h1 : ρ rW1 = a.val) (h2 : ρ rW2 = b.val)
    (hFresh : FreshFrom F A) :
    ∃ ρ' A',
      AgreeExcept [rIdxA] ρ ρ' ∧ QueryBound B BF ρ' ∧
      (∀ idx, A' 0 idx = A 0 idx) ∧
      PauliAt m F (pauliZZ a b) A' ∧
      ArrRuns w (initProbeZZStmt rW1 rW2) ρ pos A ρ' pos A' (cb BF 3400 2) [] := by
  by_cases hab : a = b
  · subst hab
    have hP0 : PauliAt m F (pauliZZ a a) A := by
      refine ⟨fun i => by simp [pauliZZ, hFresh (F + i.val) (by omega)],
        fun i => by simp [pauliZZ, hFresh (F + m + i.val) (by omega)],
        by simp [pauliZZ, hFresh (F + 2 * m) (by omega)],
        freshFrom_mono hFresh (by omega)⟩
    have rSkip : ArrRuns w (.base .skip) ρ pos A ρ pos A (cb BF 2600 2) [] :=
      ⟨0, Nat.zero_le _, ArrExec.base (Exec.skip ρ pos)⟩
    have rIf := ifEqArr_spec BF (cb BF 2600 2) rW1 rW2 hr1 hr2
      (.base .skip) (.seq (initProbeZStmt rW1) (initProbeZStmt rW2))
      ρ ρ pos pos A A [] hq.1.1 (by have := a.isLt; omega) (by have := a.isLt; omega)
      hq.1.2.1 hq.1.2.2.1 hq.1.2.1 hq.1.2.2.1 (by simp [h1, h2]; exact rSkip)
    refine ⟨ρ, A, agreeExcept_refl _ _, hq, fun _ => rfl, hP0, ?_⟩
    exact rIf.mono (by unfold cb; have := one_le_pw BF 2; omega)
  · obtain ⟨ρ1, A1, hAg1, hq1, hA10, hP1, r1⟩ :=
      initProbeZStmt_spec (w := w) B BF F rW1 hr1 hr1_ne a ρ pos A hBF hq hm hF h1 hFresh
    let e : Ex NR := .add (.reg rTFrame) (.add (.reg rTM) (.reg rW2))
    have hg : Good e := ⟨fun r hr => by
      simp only [e, Ex.regs, List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · decide
      · decide
      · exact hr2, by simp [e, Ex.need]⟩
    have hF1 : ρ1 rTFrame = F := (hAg1 rTFrame (by decide)).trans hF
    have hm1 : ρ1 rTM = m := (hAg1 rTM (by decide)).trans hm
    have h21 : ρ1 rW2 = b.val := (hAg1 rW2 (by simp [hr2_ne])).trans h2
    have hle : e.AllLe ρ1 BF := by
      simp only [e, Ex.AllLe, Ex.eval, hF1, hm1, h21]
      have := b.isLt
      exact ⟨by omega, by omega, ⟨by omega, by omega, by omega⟩⟩
    have hev : e.eval ρ1 = F + m + b.val := by
      simp only [e, Ex.eval, hF1, hm1, h21]; omega
    let ρ2 := setR ρ1 rIdxA (F + m + b.val)
    have r2a : ArrRuns w (.base (setE rIdxA e)) ρ1 pos A1 ρ2 pos A1 (cb BF 600 2) [] :=
      setE_arr BF rIdxA (by decide) e hg ρ1 pos A1 hq1.1.1 hle (hq1.1.2.2.2 rIdxA (by decide))
        (F + m + b.val) hev ⟨by simp [e, Ex.cc], by simp [e, Ex.dd]⟩
    let A2 := setArr A1 1 (F + m + b.val)
    have h2val : ρ2 rIdxA = F + m + b.val := by simp [ρ2]
    have r2b : ArrRuns w (.setBit 1 rIdxA) ρ2 pos A1 ρ2 pos A2 (2 * (F + m + b.val) + 3) [] :=
      ⟨2 * ρ2 rIdxA + 3, by rw [h2val]; exact Nat.le_refl _, by simpa [A2, h2val] using ArrExec.setBit (w := w) (arr := 1) (r := rIdxA) (ρ := ρ2) (p := pos) (A := A1)⟩
    have hb2 : ConjBound BF ρ2 := conjBound_setR hq1.1 (by decide) (by have := b.isLt; omega)
    have hAg12 : AgreeExcept [rIdxA] ρ1 ρ2 := agreeExcept_setR (by simp) _
    have hq2 : QueryBound B BF ρ2 :=
      queryBound_of_conj hq1 (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg12) hb2
    have rBody : ArrRuns w (.seq (initProbeZStmt rW1) (initProbeZStmt rW2)) ρ pos A ρ2 pos A2 (cb BF 2600 2) [] := by
      refine ArrRuns.out' ((r1.seq (r2a.seq r2b)).mono ?_) (by simp)
      unfold cb; have := one_le_pw BF 2; have := b.isLt
      have hBF1 : BF + 1 ≤ (BF + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_self (BF + 1)
      omega
    have hneVal : ρ rW1 ≠ ρ rW2 := by rw [h1, h2]; intro h; exact hab (Fin.ext h)
    have rIf := ifEqArr_spec BF (cb BF 2600 2) rW1 rW2 hr1 hr2
      (.base .skip) (.seq (initProbeZStmt rW1) (initProbeZStmt rW2))
      ρ ρ2 pos pos A A2 [] hq.1.1 (by have := a.isLt; omega) (by have := b.isLt; omega)
      hq.1.2.1 hq.1.2.2.1 hq2.1.2.1 hq2.1.2.2.1 (by simp [hneVal]; exact rBody)
    refine ⟨ρ2, A2, agreeExcept_trans hAg1 hAg12, hq2,
      fun idx => by simp [A2, setArr, hA10], ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        simp only [A2, setArr, pauliZZ]
        have hne : F + i.val ≠ F + m + b.val := by have := i.isLt; omega
        simp [hne, hP1.1 i, pauliZ]
      · intro i
        simp only [A2, setArr, pauliZZ]
        by_cases hib : i = b
        · subst hib; simp [Ne.symm hab]
        · have hne : i.val ≠ b.val := fun h => hib (Fin.ext h)
          simp [hib, hne, hP1.2.1 i, pauliZ]
      · simp only [A2, setArr, pauliZZ]
        have hne : F + 2 * m ≠ F + m + b.val := by have := b.isLt; omega
        simp [hne, hP1.2.2.1, pauliZ]
      · intro idx hidx
        simp only [A2, setArr]
        have hne : idx ≠ F + m + b.val := by have := b.isLt; omega
        simp [hne, hP1.2.2.2 idx hidx]
    · exact rIf.mono (by unfold cb; have := one_le_pw BF 2; omega)

def queryZStmt (rWire : Rg) : ArrStmt NR :=
  .seq (initProbeZStmt rWire) (.seq backConjLoopStmt checkAncillaZStmt)

def queryXStmt (rWire : Rg) : ArrStmt NR :=
  .seq (initProbeXStmt rWire) (.seq backConjLoopStmt checkAncillaZStmt)

def queryZZStmt (rW1 rW2 : Rg) : ArrStmt NR :=
  .seq (initProbeZZStmt rW1 rW2) (.seq backConjLoopStmt checkAncillaZStmt)

theorem queryAfterInit_spec {n : Nat} (c : QuantumCircuit n) (B BF F0 k : Nat)
    (log : Nat → GateLog) (p : Pauli (n + c.ancillas))
    (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hB : n + 2 * c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B)
    (hBBF : 2 * B + 2 ≤ BF)
    (hBF : F0 + (k + 3) * (2 * (n + c.ancillas) + 1) + 10 ≤ BF)
    (hklen : k ≤ c.gates.length)
    (hValid : ValidLog c.gates log k) (hLog : LogInv k log A)
    (hq : QueryBound B BF ρ) (hpB : pos ≤ B)
    (hm : ρ rTM = n + c.ancillas) (hSt : ρ rTStride = 2 * (n + c.ancillas) + 1)
    (hAnc : ρ rCAnc = c.ancillas) (hF : ρ rTFrame = F0) (hK : ρ rTK = k)
    (hP : PauliAt (n + c.ancillas) F0 p A) :
    ∃ F' ρ' A',
      F' ≤ F0 + (k + 1) * (2 * (n + c.ancillas) + 1) ∧
      AgreeExcept QueryRegs ρ ρ' ∧ QueryBound B BF ρ' ∧
      ρ' rTFrame = F' ∧
      ρ' rQRes = stabQueryCode (queryStab c.ancillas (emittedOfLog c.gates log k) p) ∧
      (∀ idx, A' 0 idx = A 0 idx) ∧
      FreshFrom F' A' ∧
      ArrRuns (encodeQuantumCircuit c) (.seq backConjLoopStmt checkAncillaZStmt) ρ pos A
        ρ' (if k = 0 then pos else (encodeQuantumCircuit c).length) A'
        ((k + 2) * ((n + c.ancillas + 4) * cb BF 6000 3 + 10) + cb B 600 2) [] := by
  have hBF1 : F0 + (k + 2) * (2 * (n + c.ancillas) + 1) + 10 ≤ BF := by
    have : (k + 2) * (2 * (n + c.ancillas) + 1) ≤ (k + 3) * (2 * (n + c.ancillas) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨F1, ρ1, A1, hF1le, hAg1, hq1, hF1, hA10, hP1, r1⟩ :=
    backConjLoopStmt_spec c B BF F0 k log p ρ pos A (by omega) hBBF hBF1 hklen hValid hLog hq hpB hm hSt hF hK hP
  have hBF2 : F1 + 4 * (n + c.ancillas) + 10 ≤ BF := by
    have h1 : F1 + 4 * (n + c.ancillas) + 10 ≤ F0 + k * (2 * (n + c.ancillas) + 1) + 4 * (n + c.ancillas) + 10 := by omega
    have h2 : k * (2 * (n + c.ancillas) + 1) + 4 * (n + c.ancillas) ≤ (k + 3) * (2 * (n + c.ancillas) + 1) := by
      rw [Nat.add_mul, Nat.mul_add]; omega
    omega
  have hm1 : ρ1 rTM = n + c.ancillas := (hAg1 rTM (by decide)).trans hm
  have hSt1 : ρ1 rTStride = 2 * (n + c.ancillas) + 1 := (hAg1 rTStride (by decide)).trans hSt
  have hAnc1 : ρ1 rCAnc = c.ancillas := (hAg1 rCAnc (by decide)).trans hAnc
  obtain ⟨ρ2, hAg2, hq2, hF2, hRes2, r2⟩ :=
    checkAncillaZStmt_spec (w := encodeQuantumCircuit c) B BF F1 c.ancillas
      (backConj (emittedOfLog c.gates log k) p) ρ1
      (if k = 0 then pos else (encodeQuantumCircuit c).length) A1
      (by omega) hBBF hBF2 hq1 hm1 hSt1 hAnc1 hF1 hP1
  refine ⟨F1 + (2 * (n + c.ancillas) + 1), ρ2, A1, ?_,
    agreeExcept_trans hAg1 hAg2, hq2, hF2, hRes2, hA10, hP1.2.2.2, ?_⟩
  · rw [Nat.add_mul]; omega
  · refine ArrRuns.out' ((r1.seq r2).mono ?_) (by simp)
    have hcb : cb BF 3000 2 ≤ cb BF 6000 3 :=
      Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
    have hStep : (n + c.ancillas + 2) * cb BF 3000 2 ≤ (n + c.ancillas + 4) * cb BF 6000 3 + 10 := by
      have := Nat.mul_le_mul (show n + c.ancillas + 2 ≤ n + c.ancillas + 4 by omega) hcb
      omega
    have hMul : (k + 2) * ((n + c.ancillas + 4) * cb BF 6000 3 + 10) =
        (k + 1) * ((n + c.ancillas + 4) * cb BF 6000 3 + 10) +
        ((n + c.ancillas + 4) * cb BF 6000 3 + 10) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
    omega

/-! ### `computeToffoliActionStmt` and `decideToffoliStmt` -/

def ifEq1Arr (rTest : Rg) (sThen : ArrStmt NR) : ArrStmt NR :=
  .seq (.base (setE rIdxA (.sub (.reg rTest) (.const 1))))
    (ifZArr rTest (.base .skip) (ifZArr rIdxA sThen (.base .skip)))

private theorem queryBound_setOutside {B BF : Nat} {ρ : Regs NR} (r : Rg) (v : Nat)
    (hrS : r ∉ scratch) (hrC : r ∉ ConjRegs) (hrQ : r ∉ QueryRegs)
    (hrF : r ≠ rFlagT ∧ r ≠ rFlagF)
    (hrZero : r ≠ rFL ∧ r ≠ rG1 ∧ r ≠ rG2 ∧ r ≠ rG3 ∧ r ≠ rCPos ∧ r ≠ rCTmp)
    (hq : QueryBound B BF ρ) :
    QueryBound B BF (setR ρ r v) := by
  have hClean : Clean (setR ρ r v) := fun s hs => by
    have hne : s ≠ r := fun h => hrS (h ▸ hs)
    simp [setR, hne, hq.1.1 s hs]
  have hb : ConjBound BF (setR ρ r v) :=
    ⟨hClean, by simp [setR, hrF.1.symm, hq.1.2.1], by simp [setR, hrF.2.symm, hq.1.2.2.1],
     fun s hs => by
       have hne : s ≠ r := fun h => hrC (h ▸ hs)
       simp [setR, hne]; exact hq.1.2.2.2 s hs⟩
  have hAg : AgreeExcept [r] ρ (setR ρ r v) := agreeExcept_setR (by simp) _
  have hNotMem : ∀ s, s ∈ QueryRegs → s ≠ r := fun s hs h => hrQ (h ▸ hs)
  refine ⟨hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [setR, hrZero.1.symm, hq.2.1]
  · simp [setR, hrZero.2.1.symm, hq.2.2.1]
  · simp [setR, hrZero.2.2.1.symm, hq.2.2.2.1]
  · simp [setR, hrZero.2.2.2.1.symm, hq.2.2.2.2.1]
  · simp [setR, hrZero.2.2.2.2.1.symm, hq.2.2.2.2.2.1]
  · simp [setR, hrZero.2.2.2.2.2.symm, hq.2.2.2.2.2.2.1]
  · simp [setR, hNotMem rCIdx (by decide), hq.2.2.2.2.2.2.2.1]
  · simp [setR, hNotMem rCKnd (by decide), hq.2.2.2.2.2.2.2.2.1]
  · simp [setR, hNotMem rCW1 (by decide), hq.2.2.2.2.2.2.2.2.2.1]
  · simp [setR, hNotMem rCW2 (by decide), hq.2.2.2.2.2.2.2.2.2.2.1]
  · simp [setR, hNotMem rCWT (by decide), hq.2.2.2.2.2.2.2.2.2.2.2.1]
  · simp [setR, hNotMem rBJ (by decide), hq.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · simp [setR, hNotMem rQOk (by decide), hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · simp [setR, hNotMem rQRes (by decide), hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

theorem ifEq0_setAct_spec {w : List OutSym} (B BF : Nat) (rTest : Rg) (v : Nat)
    (hv : v ≤ 3) (hBF : 10 ≤ BF)
    (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hq : QueryBound B BF ρ) (hActB : ρ rTAct ≤ BF) :
    ∃ ρ',
      AgreeExcept [rTAct] ρ ρ' ∧ QueryBound B BF ρ' ∧ ρ' rTAct ≤ BF ∧
      ρ' rTAct = (if ρ rTest = 0 then v else ρ rTAct) ∧
      ArrRuns w (ifZArr rTest (.base (setE rTAct (.const v))) (.base .skip))
        ρ pos A ρ' pos A (cb BF 650 2) [] := by
  by_cases hz : ρ rTest = 0
  · let ρ' := setR ρ rTAct v
    have hq' : QueryBound B BF ρ' :=
      queryBound_setOutside rTAct v (by decide) (by decide) (by decide) (by decide) (by decide) hq
    have rSet : ArrRuns w (.base (setE rTAct (.const v))) ρ pos A ρ' pos A (cb BF 600 2) [] :=
      setE_arr BF rTAct (by decide) (.const v) ⟨fun _ h => by simp [Ex.regs] at h, by simp [Ex.need]⟩
        ρ pos A hq.1.1 (by simp [Ex.AllLe]; omega) hActB v rfl
        ⟨by simp [Ex.cc]; omega, by simp [Ex.dd]⟩
    refine ⟨ρ', agreeExcept_setR (by simp) _, hq', by simp [ρ']; omega, by simp [ρ', hz], ?_⟩
    have rIf := ifZArr_spec (cb BF 600 2) rTest (.base (setE rTAct (.const v))) (.base .skip)
      ρ ρ' pos pos A A [] hq.1.2.1 hq.1.2.2.1 hq'.1.2.1 hq'.1.2.2.1 (by simp [hz]; exact rSet)
    exact rIf.mono (by unfold cb; have := one_le_pw BF 2; omega)
  · refine ⟨ρ, agreeExcept_refl _ _, hq, hActB, by simp [hz], ?_⟩
    have rSkip : ArrRuns w (.base .skip) ρ pos A ρ pos A (cb BF 600 2) [] :=
      ⟨0, Nat.zero_le _, ArrExec.base (Exec.skip ρ pos)⟩
    have rIf := ifZArr_spec (cb BF 600 2) rTest (.base (setE rTAct (.const v))) (.base .skip)
      ρ ρ pos pos A A [] hq.1.2.1 hq.1.2.2.1 hq.1.2.1 hq.1.2.2.1 (by simp [hz]; exact rSkip)
    exact rIf.mono (by unfold cb; have := one_le_pw BF 2; omega)

theorem ifEq1_setAct_spec {w : List OutSym} (B BF : Nat) (rTest : Rg) (hrT : rTest ∉ scratch)
    (hrT_ne : rTest ≠ rIdxA) (v : Nat) (hv : v ≤ 3) (hBF : 10 ≤ BF)
    (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hq : QueryBound B BF ρ) (hTB : ρ rTest ≤ BF) (hActB : ρ rTAct ≤ BF) :
    ∃ ρ',
      AgreeExcept [rIdxA, rTAct] ρ ρ' ∧ QueryBound B BF ρ' ∧ ρ' rTAct ≤ BF ∧
      ρ' rTAct = (if ρ rTest = 1 then v else ρ rTAct) ∧
      ArrRuns w (ifEq1Arr rTest (.base (setE rTAct (.const v))))
        ρ pos A ρ' pos A (cb BF 1300 2) [] := by
  let e : Ex NR := .sub (.reg rTest) (.const 1)
  have hg : Good e := ⟨fun r hr => by
    simp only [e, Ex.regs, List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | h
    · exact hrT
    · simp at h, by simp [e, Ex.need]⟩
  have hle : e.AllLe ρ BF := by
    simp only [e, Ex.AllLe]; exact ⟨hTB, by omega⟩
  let ρ1 := setR ρ rIdxA (ρ rTest - 1)
  have r1 : ArrRuns w (.base (setE rIdxA e)) ρ pos A ρ1 pos A (cb BF 600 2) [] :=
    setE_arr BF rIdxA (by decide) e hg ρ pos A hq.1.1 hle (hq.1.2.2.2 rIdxA (by decide))
      (ρ rTest - 1) (by simp [e, Ex.eval]) ⟨by simp [e, Ex.cc], by simp [e, Ex.dd]⟩
  have hb1 : ConjBound BF ρ1 := conjBound_setR hq.1 (by decide) (by omega)
  have hAg1 : AgreeExcept [rIdxA, rTAct] ρ ρ1 := agreeExcept_setR (by simp) _
  have hq1 : QueryBound B BF ρ1 :=
    queryBound_of_conj hq (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide)
      (agreeExcept_setR (by simp : rIdxA ∈ [rIdxA]) _)) hb1
  have hT1 : ρ1 rTest = ρ rTest := by simp [ρ1, setR, hrT_ne]
  have hA1 : ρ1 rIdxA = ρ rTest - 1 := by simp [ρ1]
  have hAct1 : ρ1 rTAct = ρ rTAct := by simp [ρ1, setR, Fin.ext_iff]
  by_cases h0 : ρ rTest = 0
  · refine ⟨ρ1, hAg1, hq1, by rw [hAct1]; exact hActB, by simp [h0, hAct1], ?_⟩
    have rSkip : ArrRuns w (.base .skip) ρ1 pos A ρ1 pos A (cb BF 650 2) [] :=
      ⟨0, Nat.zero_le _, ArrExec.base (Exec.skip ρ1 pos)⟩
    have rIf := ifZArr_spec (cb BF 650 2) rTest (.base .skip)
      (ifZArr rIdxA (.base (setE rTAct (.const v))) (.base .skip))
      ρ1 ρ1 pos pos A A [] hq1.1.2.1 hq1.1.2.2.1 hq1.1.2.1 hq1.1.2.2.1 (by simp [hT1, h0]; exact rSkip)
    exact ArrRuns.out' ((r1.seq rIf).mono (by unfold cb; have := one_le_pw BF 2; omega)) (by simp)
  · obtain ⟨ρ2, hAg2, hq2, hActB2, hAct2, rInner⟩ :=
      ifEq0_setAct_spec (w := w) B BF rIdxA v hv hBF ρ1 pos A hq1 (by rw [hAct1]; exact hActB)
    have hEq1 : (ρ1 rIdxA = 0) ↔ (ρ rTest = 1) := by rw [hA1]; omega
    have hAct2' : ρ2 rTAct = (if ρ rTest = 1 then v else ρ rTAct) := by
      rw [hAct2, hAct1]; by_cases h1 : ρ rTest = 1
      · simp [h1, hEq1.mpr h1]
      · simp [h1, mt hEq1.mp h1]
    have rIf := ifZArr_spec (cb BF 650 2) rTest (.base .skip)
      (ifZArr rIdxA (.base (setE rTAct (.const v))) (.base .skip))
      ρ1 ρ2 pos pos A A [] hq1.1.2.1 hq1.1.2.2.1 hq2.1.2.1 hq2.1.2.2.1 (by simp [hT1, h0]; exact rInner)
    refine ⟨ρ2, agreeExcept_trans hAg1 (agreeExcept_mono (by intro r hr; simp at hr ⊢; right; exact hr) hAg2),
      hq2, hActB2, hAct2', ArrRuns.out' ((r1.seq rIf).mono (by unfold cb; have := one_le_pw BF 2; omega)) (by simp)⟩

def computeToffoliActionStmt : ArrStmt NR :=
  .seq (.base (setE rTAct (.const 3)))
  (.seq (ifZArr rQZZ (.base (setE rTAct (.const 1))) (.base .skip))
  (.seq (ifEq1Arr rQZb (.base (setE rTAct (.const 1))))
  (.seq (ifEq1Arr rQZa (.base (setE rTAct (.const 2))))
  (.seq (ifZArr rQXt (.base (setE rTAct (.const 0))) (.base .skip))
  (.seq (ifEq1Arr rQZZ (.base (setE rTAct (.const 0))))
  (.seq (ifZArr rQZb (.base (setE rTAct (.const 0))) (.base .skip))
        (ifZArr rQZa (.base (setE rTAct (.const 0))) (.base .skip))))))))

def decideToffoliPure (qZa qZb qZZ qXt : StabQuery) : ToffoliAction :=
  if qZa = .plus then .drop
  else if qZb = .plus then .drop
  else if qZZ = .minus then .drop
  else if qXt = .plus then .drop
  else if qZa = .minus then .toCnotB
  else if qZb = .minus then .toCnotA
  else if qZZ = .plus then .toCnotA
  else .keep

theorem computeToffoliActionStmt_spec {w : List OutSym} (B BF : Nat)
    (qZa qZb qZZ qXt : StabQuery) (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hBF : 10 ≤ BF) (hq : QueryBound B BF ρ) (hActB : ρ rTAct ≤ BF)
    (hZa : ρ rQZa = stabQueryCode qZa) (hZb : ρ rQZb = stabQueryCode qZb)
    (hZZ : ρ rQZZ = stabQueryCode qZZ) (hXt : ρ rQXt = stabQueryCode qXt) :
    ∃ ρ',
      AgreeExcept [rIdxA, rTAct] ρ ρ' ∧ QueryBound B BF ρ' ∧ ρ' rTAct ≤ BF ∧
      ρ' rTAct = toffoliActionCode (decideToffoliPure qZa qZb qZZ qXt) ∧
      ArrRuns w computeToffoliActionStmt ρ pos A ρ' pos A (cb BF 8000 2) [] := by
  have hCodeLe : ∀ q : StabQuery, stabQueryCode q ≤ 2 := by intro q; cases q <;> decide
  let ρ0 := setR ρ rTAct 3
  have hq0 : QueryBound B BF ρ0 :=
    queryBound_setOutside rTAct 3 (by decide) (by decide) (by decide) (by decide) (by decide) hq
  have hAct0 : ρ0 rTAct ≤ BF := by simp [ρ0]; omega
  have r0 : ArrRuns w (.base (setE rTAct (.const 3))) ρ pos A ρ0 pos A (cb BF 600 2) [] :=
    setE_arr BF rTAct (by decide) (.const 3) ⟨fun _ h => by simp [Ex.regs] at h, by simp [Ex.need]⟩
      ρ pos A hq.1.1 (by simp [Ex.AllLe]; omega) hActB 3 rfl
      ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hAg0 : AgreeExcept [rIdxA, rTAct] ρ ρ0 := agreeExcept_setR (by simp) _
  obtain ⟨ρ1, hAg1, hq1, hActB1, hAct1, r1⟩ :=
    ifEq0_setAct_spec (w := w) B BF rQZZ 1 (by omega) hBF ρ0 pos A hq0 hAct0
  have lift : ∀ {r1 r2}, AgreeExcept [rTAct] r1 r2 → AgreeExcept [rIdxA, rTAct] r1 r2 :=
    fun h => agreeExcept_mono (by intro r hr; simp at hr ⊢; right; exact hr) h
  have hAg01 := agreeExcept_trans hAg0 (lift hAg1)
  obtain ⟨ρ2, hAg2, hq2, hActB2, hAct2, r2⟩ :=
    ifEq1_setAct_spec (w := w) B BF rQZb (by decide) (by decide) 1 (by omega) hBF ρ1 pos A hq1
      (by rw [hAg01 rQZb (by decide), hZb]; have := hCodeLe qZb; omega) hActB1
  have hAg02 := agreeExcept_trans hAg01 hAg2
  obtain ⟨ρ3, hAg3, hq3, hActB3, hAct3, r3⟩ :=
    ifEq1_setAct_spec (w := w) B BF rQZa (by decide) (by decide) 2 (by omega) hBF ρ2 pos A hq2
      (by rw [hAg02 rQZa (by decide), hZa]; have := hCodeLe qZa; omega) hActB2
  have hAg03 := agreeExcept_trans hAg02 hAg3
  obtain ⟨ρ4, hAg4, hq4, hActB4, hAct4, r4⟩ :=
    ifEq0_setAct_spec (w := w) B BF rQXt 0 (by omega) hBF ρ3 pos A hq3 hActB3
  have hAg04 := agreeExcept_trans hAg03 (lift hAg4)
  obtain ⟨ρ5, hAg5, hq5, hActB5, hAct5, r5⟩ :=
    ifEq1_setAct_spec (w := w) B BF rQZZ (by decide) (by decide) 0 (by omega) hBF ρ4 pos A hq4
      (by rw [hAg04 rQZZ (by decide), hZZ]; have := hCodeLe qZZ; omega) hActB4
  have hAg05 := agreeExcept_trans hAg04 hAg5
  obtain ⟨ρ6, hAg6, hq6, hActB6, hAct6, r6⟩ :=
    ifEq0_setAct_spec (w := w) B BF rQZb 0 (by omega) hBF ρ5 pos A hq5 hActB5
  have hAg06 := agreeExcept_trans hAg05 (lift hAg6)
  obtain ⟨ρ7, hAg7, hq7, hActB7, hAct7, r7⟩ :=
    ifEq0_setAct_spec (w := w) B BF rQZa 0 (by omega) hBF ρ6 pos A hq6 hActB6
  have hAg07 := agreeExcept_trans hAg06 (lift hAg7)
  refine ⟨ρ7, hAg07, hq7, hActB7, ?_, ?_⟩
  · rw [hAct7, hAct6, hAct5, hAct4, hAct3, hAct2, hAct1]
    rw [hAg06 rQZa (by decide), hAg05 rQZb (by decide), hAg04 rQZZ (by decide),
        hAg03 rQXt (by decide), hAg02 rQZa (by decide), hAg01 rQZb (by decide),
        hAg0 rQZZ (by decide)]
    have h0A : ρ0 rTAct = 3 := by simp [ρ0]
    rw [h0A, hZa, hZb, hZZ, hXt]
    cases qZa <;> cases qZb <;> cases qZZ <;> cases qXt <;> rfl
  · have rAll := r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7))))))
    refine ArrRuns.out' (rAll.mono ?_) (by simp)
    unfold cb; have := one_le_pw BF 2; omega

def DecideRegs : List Rg :=
  rTAct :: rQZa :: rQZb :: rQZZ :: rQXt :: QueryRegs

def decideToffoliStmt : ArrStmt NR :=
  .seq (queryZStmt rTA)
  (.seq (.base (setE rQZa (.reg rQRes)))
  (.seq (queryZStmt rTB)
  (.seq (.base (setE rQZb (.reg rQRes)))
  (.seq (queryZZStmt rTA rTB)
  (.seq (.base (setE rQZZ (.reg rQRes)))
  (.seq (queryXStmt rTT)
  (.seq (.base (setE rQXt (.reg rQRes)))
        computeToffoliActionStmt)))))))

theorem decideToffoliStmt_spec {n : Nat} (c : QuantumCircuit n) (B BF F0 k : Nat)
    (log : Nat → GateLog) (a b t : Fin (n + c.ancillas))
    (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hB : n + 2 * c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B)
    (hBBF : 2 * B + 2 ≤ BF)
    (hBF : F0 + 4 * (k + 3) * (2 * (n + c.ancillas) + 1) + 10 ≤ BF)
    (hklen : k ≤ c.gates.length)
    (hValid : ValidLog c.gates log k) (hLog : LogInv k log A)
    (hq : QueryBound B BF ρ) (hpB : pos ≤ B)
    (hActB : ρ rTAct ≤ BF) (hZaB : ρ rQZa ≤ BF) (hZbB : ρ rQZb ≤ BF)
    (hZZB : ρ rQZZ ≤ BF) (hXtB : ρ rQXt ≤ BF)
    (hm : ρ rTM = n + c.ancillas) (hSt : ρ rTStride = 2 * (n + c.ancillas) + 1)
    (hAnc : ρ rCAnc = c.ancillas) (hF : ρ rTFrame = F0) (hK : ρ rTK = k)
    (hA : ρ rTA = a.val) (hB' : ρ rTB = b.val) (hT : ρ rTT = t.val)
    (hFresh : FreshFrom F0 A) :
    ∃ F' ρ' A',
      F' ≤ F0 + 4 * (k + 1) * (2 * (n + c.ancillas) + 1) ∧
      AgreeExcept DecideRegs ρ ρ' ∧ QueryBound B BF ρ' ∧
      ρ' rTAct ≤ BF ∧ ρ' rQZa ≤ BF ∧ ρ' rQZb ≤ BF ∧ ρ' rQZZ ≤ BF ∧ ρ' rQXt ≤ BF ∧
      ρ' rTFrame = F' ∧
      ρ' rTAct = toffoliActionCode (decideToffoliAction c.ancillas (emittedOfLog c.gates log k) a b t) ∧
      (∀ idx, A' 0 idx = A 0 idx) ∧
      FreshFrom F' A' ∧
      ArrRuns (encodeQuantumCircuit c) decideToffoliStmt ρ pos A
        ρ' (if k = 0 then pos else (encodeQuantumCircuit c).length) A'
        (4 * ((k + 2) * ((n + c.ancillas + 4) * cb BF 6000 3 + 10) + cb B 600 2 + cb BF 4000 2) + cb BF 8000 2) [] := by
  set m := n + c.ancillas
  set S := 2 * m + 1
  set p1 := if k = 0 then pos else (encodeQuantumCircuit c).length
  have hp1B : p1 ≤ B := by dsimp [p1]; split <;> omega
  have hLogPres : ∀ {A' : Arrs}, (∀ idx, A' 0 idx = A 0 idx) → LogInv k log A' := by
    intro A' h0; exact ⟨fun j hj => by rw [h0, h0]; exact hLog.1 j hj, fun idx hi => by rw [h0]; exact hLog.2 idx hi⟩
  have hCodeLe : ∀ q : StabQuery, stabQueryCode q ≤ 2 := by intro q; cases q <;> decide
  -- 1. queryZStmt rTA -> rQZa
  have hBF_1a : F0 + 2 * m + 10 ≤ BF := by
    have hS : S ≤ 4 * (k + 3) * S := Nat.le_mul_of_pos_left S (by omega)
    have hS2 : 2 * m ≤ S := by dsimp [S]; omega
    omega
  obtain ⟨ρ01, A01, hAg01, hq01, hA01, hP01, r01⟩ :=
    initProbeZStmt_spec (w := encodeQuantumCircuit c) B BF F0 rTA (by decide) (by decide) a ρ pos A
      hBF_1a hq hm hF hA hFresh
  obtain ⟨F1, ρ1, A1, hF1le, hAg1, hq1, hF1, hRes1, hA10, hFr1, r1⟩ :=
    queryAfterInit_spec c B BF F0 k log (pauliZ a) ρ01 pos A01 hB hBBF
      (by have h4 : 4 * (k + 3) * S = 4 * ((k + 3) * S) := Nat.mul_assoc 4 (k + 3) S
          have hS : (k + 3) * (2 * (n + c.ancillas) + 1) = (k + 3) * S := rfl
          omega) hklen hValid (hLogPres hA01) hq01 hpB
      ((hAg01 rTM (by decide)).trans hm) ((hAg01 rTStride (by decide)).trans hSt)
      ((hAg01 rCAnc (by decide)).trans hAnc) ((hAg01 rTFrame (by decide)).trans hF)
      ((hAg01 rTK (by decide)).trans hK) hP01
  let ρ1a := setR ρ1 rQZa (ρ1 rQRes)
  have hq1a : QueryBound B BF ρ1a :=
    queryBound_setOutside rQZa (ρ1 rQRes) (by decide) (by decide) (by decide) (by decide) (by decide) hq1
  have r1a : ArrRuns (encodeQuantumCircuit c) (.base (setE rQZa (.reg rQRes))) ρ1 p1 A1 ρ1a p1 A1 (cb BF 600 2) [] :=
    setE_reg_arr BF rQZa rQRes (by decide) (by decide) ρ1 p1 A1 hq1.1.1
      (by have := hq1.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega)
      (by rw [hAg1 rQZa (by decide), hAg01 rQZa (by decide)]; exact hZaB)
  have hA10' : ∀ idx, A1 0 idx = A 0 idx := fun idx => (hA10 idx).trans (hA01 idx)
  have hD1 : AgreeExcept DecideRegs ρ ρ1a :=
    agreeExcept_trans (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg01)
      (agreeExcept_trans (agreeExcept_mono (by intro r hr; simp [DecideRegs, hr]) hAg1)
        (agreeExcept_setR (by decide) _))
  -- 2. queryZStmt rTB -> rQZb
  have hBF_2a : F1 + 2 * m + 10 ≤ BF := by
    have h1 : (k + 2) * S ≤ 4 * (k + 3) * S := Nat.mul_le_mul_right S (by omega)
    have h2 : (k + 2) * S = (k + 1) * S + S := by rw [show k + 2 = (k + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
    have hF1' : F1 ≤ F0 + (k + 1) * S := hF1le
    have hS2 : 2 * m ≤ S := by dsimp [S]; omega
    omega
  obtain ⟨ρ12, A12, hAg12, hq12, hA12, hP12, r12⟩ :=
    initProbeZStmt_spec (w := encodeQuantumCircuit c) B BF F1 rTB (by decide) (by decide) b ρ1a p1 A1
      hBF_2a hq1a ((hD1 rTM (by decide)).trans hm) (by simp [ρ1a, setR, Fin.ext_iff, hF1])
      ((hD1 rTB (by decide)).trans hB') hFr1
  obtain ⟨F2, ρ2, A2, hF2le, hAg2, hq2, hF2, hRes2, hA20, hFr2, r2⟩ :=
    queryAfterInit_spec c B BF F1 k log (pauliZ b) ρ12 p1 A12 hB hBBF
      (by have h1 : (k + 1) * S ≤ (k + 3) * S := Nat.mul_le_mul_right S (by omega)
          have h3 : 4 * ((k + 3) * S) = 4 * (k + 3) * S := (Nat.mul_assoc 4 (k + 3) S).symm
          have hF1' : F1 ≤ F0 + (k + 1) * S := hF1le
          have hS : (k + 3) * (2 * (n + c.ancillas) + 1) = (k + 3) * S := rfl
          omega) hklen hValid (hLogPres (fun idx => (hA12 idx).trans (hA10' idx))) hq12 hp1B
      ((hAg12 rTM (by decide)).trans ((hD1 rTM (by decide)).trans hm))
      ((hAg12 rTStride (by decide)).trans ((hD1 rTStride (by decide)).trans hSt))
      ((hAg12 rCAnc (by decide)).trans ((hD1 rCAnc (by decide)).trans hAnc))
      ((hAg12 rTFrame (by decide)).trans (by simp [ρ1a, setR, Fin.ext_iff, hF1]))
      ((hAg12 rTK (by decide)).trans ((hD1 rTK (by decide)).trans hK)) hP12
  have hp2 : (if k = 0 then p1 else (encodeQuantumCircuit c).length) = p1 := by dsimp [p1]; split <;> rfl
  rw [hp2] at r2
  let ρ2a := setR ρ2 rQZb (ρ2 rQRes)
  have hq2a : QueryBound B BF ρ2a :=
    queryBound_setOutside rQZb (ρ2 rQRes) (by decide) (by decide) (by decide) (by decide) (by decide) hq2
  have r2a : ArrRuns (encodeQuantumCircuit c) (.base (setE rQZb (.reg rQRes))) ρ2 p1 A2 ρ2a p1 A2 (cb BF 600 2) [] :=
    setE_reg_arr BF rQZb rQRes (by decide) (by decide) ρ2 p1 A2 hq2.1.1
      (by have := hq2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega)
      (by rw [hAg2 rQZb (by decide), hAg12 rQZb (by decide)]; simp [ρ1a, setR, Fin.ext_iff, hAg1 rQZb (by decide), hAg01 rQZb (by decide)]; exact hZbB)
  have hA20' : ∀ idx, A2 0 idx = A 0 idx := fun idx => (hA20 idx).trans ((hA12 idx).trans (hA10' idx))
  have hD2 : AgreeExcept DecideRegs ρ1a ρ2a :=
    agreeExcept_trans (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg12)
      (agreeExcept_trans (agreeExcept_mono (by intro r hr; simp [DecideRegs, hr]) hAg2)
        (agreeExcept_setR (by decide) _))
  have hD02 := agreeExcept_trans hD1 hD2
  -- 3. queryZZStmt rTA rTB -> rQZZ
  have hBF_3a : F2 + 2 * m + 10 ≤ BF := by
    have h1 : (k + 1) * S ≤ (k + 3) * S := Nat.mul_le_mul_right S (by omega)
    have h2 : S ≤ (k + 3) * S := Nat.le_mul_of_pos_left S (by omega)
    have h3 : 4 * (k + 3) * S = 4 * ((k + 3) * S) := Nat.mul_assoc 4 (k + 3) S
    have hF1' : F1 ≤ F0 + (k + 1) * S := hF1le
    have hF2' : F2 ≤ F1 + (k + 1) * S := hF2le
    have hS' : 2 * m ≤ S := by dsimp [S]; omega
    omega
  obtain ⟨ρ23, A23, hAg23, hq23, hA23, hP23, r23⟩ :=
    initProbeZZStmt_spec (w := encodeQuantumCircuit c) B BF F2 rTA rTB (by decide) (by decide)
      (by decide) (by decide) a b ρ2a p1 A2
      hBF_3a hq2a ((hD02 rTM (by decide)).trans hm) (by simp [ρ2a, setR, Fin.ext_iff, hF2])
      ((hD02 rTA (by decide)).trans hA) ((hD02 rTB (by decide)).trans hB') hFr2
  obtain ⟨F3, ρ3, A3, hF3le, hAg3, hq3, hF3, hRes3, hA30, hFr3, r3⟩ :=
    queryAfterInit_spec c B BF F2 k log (pauliZZ a b) ρ23 p1 A23 hB hBBF
      (by have h1 : (k + 1) * S ≤ (k + 3) * S := Nat.mul_le_mul_right S (by omega)
          have h3 : 4 * (k + 3) * S = 4 * ((k + 3) * S) := Nat.mul_assoc 4 (k + 3) S
          have hF1' : F1 ≤ F0 + (k + 1) * S := hF1le
          have hF2' : F2 ≤ F1 + (k + 1) * S := hF2le
          have hS : (k + 3) * (2 * (n + c.ancillas) + 1) = (k + 3) * S := rfl
          omega) hklen hValid (hLogPres (fun idx => (hA23 idx).trans (hA20' idx))) hq23 hp1B
      ((hAg23 rTM (by decide)).trans ((hD02 rTM (by decide)).trans hm))
      ((hAg23 rTStride (by decide)).trans ((hD02 rTStride (by decide)).trans hSt))
      ((hAg23 rCAnc (by decide)).trans ((hD02 rCAnc (by decide)).trans hAnc))
      ((hAg23 rTFrame (by decide)).trans (by simp [ρ2a, setR, Fin.ext_iff, hF2]))
      ((hAg23 rTK (by decide)).trans ((hD02 rTK (by decide)).trans hK)) hP23
  rw [hp2] at r3
  let ρ3a := setR ρ3 rQZZ (ρ3 rQRes)
  have hq3a : QueryBound B BF ρ3a :=
    queryBound_setOutside rQZZ (ρ3 rQRes) (by decide) (by decide) (by decide) (by decide) (by decide) hq3
  have r3a : ArrRuns (encodeQuantumCircuit c) (.base (setE rQZZ (.reg rQRes))) ρ3 p1 A3 ρ3a p1 A3 (cb BF 600 2) [] :=
    setE_reg_arr BF rQZZ rQRes (by decide) (by decide) ρ3 p1 A3 hq3.1.1
      (by have := hq3.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega)
      (by rw [hAg3 rQZZ (by decide), hAg23 rQZZ (by decide)]; simp [ρ2a, setR, Fin.ext_iff, hAg2 rQZZ (by decide), hAg12 rQZZ (by decide), ρ1a, hAg1 rQZZ (by decide), hAg01 rQZZ (by decide)]; exact hZZB)
  have hA30' : ∀ idx, A3 0 idx = A 0 idx := fun idx => (hA30 idx).trans ((hA23 idx).trans (hA20' idx))
  have hD3 : AgreeExcept DecideRegs ρ2a ρ3a :=
    agreeExcept_trans (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg23)
      (agreeExcept_trans (agreeExcept_mono (by intro r hr; simp [DecideRegs, hr]) hAg3)
        (agreeExcept_setR (by decide) _))
  have hD03 := agreeExcept_trans hD02 hD3
  -- 4. queryXStmt rTT -> rQXt
  have hBF_4a : F3 + 2 * m + 10 ≤ BF := by
    have h1 : (k + 1) * S ≤ (k + 3) * S := Nat.mul_le_mul_right S (by omega)
    have h2 : S ≤ (k + 3) * S := Nat.le_mul_of_pos_left S (by omega)
    have h3 : 4 * (k + 3) * S = 4 * ((k + 3) * S) := Nat.mul_assoc 4 (k + 3) S
    have hF1' : F1 ≤ F0 + (k + 1) * S := hF1le
    have hF2' : F2 ≤ F1 + (k + 1) * S := hF2le
    have hF3' : F3 ≤ F2 + (k + 1) * S := hF3le
    have hS' : 2 * m ≤ S := by dsimp [S]; omega
    omega
  obtain ⟨ρ34, A34, hAg34, hq34, hA34, hP34, r34⟩ :=
    initProbeXStmt_spec (w := encodeQuantumCircuit c) B BF F3 rTT (by decide) (by decide) t ρ3a p1 A3
      hBF_4a hq3a (by simp [ρ3a, setR, Fin.ext_iff, hF3]) ((hD03 rTT (by decide)).trans hT) hFr3
  obtain ⟨F4, ρ4, A4, hF4le, hAg4, hq4, hF4, hRes4, hA40, hFr4, r4⟩ :=
    queryAfterInit_spec c B BF F3 k log (pauliX t) ρ34 p1 A34 hB hBBF
      (by have h1 : (k + 1) * S ≤ (k + 3) * S := Nat.mul_le_mul_right S (by omega)
          have h3 : 4 * (k + 3) * S = 4 * ((k + 3) * S) := Nat.mul_assoc 4 (k + 3) S
          have hF1' : F1 ≤ F0 + (k + 1) * S := hF1le
          have hF2' : F2 ≤ F1 + (k + 1) * S := hF2le
          have hF3' : F3 ≤ F2 + (k + 1) * S := hF3le
          have hS : (k + 3) * (2 * (n + c.ancillas) + 1) = (k + 3) * S := rfl
          omega) hklen hValid (hLogPres (fun idx => (hA34 idx).trans (hA30' idx))) hq34 hp1B
      ((hAg34 rTM (by decide)).trans ((hD03 rTM (by decide)).trans hm))
      ((hAg34 rTStride (by decide)).trans ((hD03 rTStride (by decide)).trans hSt))
      ((hAg34 rCAnc (by decide)).trans ((hD03 rCAnc (by decide)).trans hAnc))
      ((hAg34 rTFrame (by decide)).trans (by simp [ρ3a, setR, Fin.ext_iff, hF3]))
      ((hAg34 rTK (by decide)).trans ((hD03 rTK (by decide)).trans hK)) hP34
  rw [hp2] at r4
  let ρ4a := setR ρ4 rQXt (ρ4 rQRes)
  have hq4a : QueryBound B BF ρ4a :=
    queryBound_setOutside rQXt (ρ4 rQRes) (by decide) (by decide) (by decide) (by decide) (by decide) hq4
  have r4a : ArrRuns (encodeQuantumCircuit c) (.base (setE rQXt (.reg rQRes))) ρ4 p1 A4 ρ4a p1 A4 (cb BF 600 2) [] :=
    setE_reg_arr BF rQXt rQRes (by decide) (by decide) ρ4 p1 A4 hq4.1.1
      (by have := hq4.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega)
      (by rw [hAg4 rQXt (by decide), hAg34 rQXt (by decide)]; simp [ρ3a, setR, Fin.ext_iff, hAg3 rQXt (by decide), hAg23 rQXt (by decide), ρ2a, hAg2 rQXt (by decide), hAg12 rQXt (by decide), ρ1a, hAg1 rQXt (by decide), hAg01 rQXt (by decide)]; exact hXtB)
  have hA40' : ∀ idx, A4 0 idx = A 0 idx := fun idx => (hA40 idx).trans ((hA34 idx).trans (hA30' idx))
  have hD4 : AgreeExcept DecideRegs ρ3a ρ4a :=
    agreeExcept_trans (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg34)
      (agreeExcept_trans (agreeExcept_mono (by intro r hr; simp [DecideRegs, hr]) hAg4)
        (agreeExcept_setR (by decide) _))
  have hD04 := agreeExcept_trans hD03 hD4
  -- 5. computeToffoliActionStmt
  have hZa : ρ4a rQZa = stabQueryCode (queryStab c.ancillas (emittedOfLog c.gates log k) (pauliZ a)) := by
    have h4 : ρ4a rQZa = ρ3a rQZa := by simp [ρ4a, setR, Fin.ext_iff, hAg4 rQZa (by decide), hAg34 rQZa (by decide)]
    have h3 : ρ3a rQZa = ρ2a rQZa := by simp [ρ3a, setR, Fin.ext_iff, hAg3 rQZa (by decide), hAg23 rQZa (by decide)]
    have h2 : ρ2a rQZa = ρ1a rQZa := by simp [ρ2a, setR, Fin.ext_iff, hAg2 rQZa (by decide), hAg12 rQZa (by decide)]
    rw [h4, h3, h2]; simp [ρ1a, hRes1]
  have hZb : ρ4a rQZb = stabQueryCode (queryStab c.ancillas (emittedOfLog c.gates log k) (pauliZ b)) := by
    have h4 : ρ4a rQZb = ρ3a rQZb := by simp [ρ4a, setR, Fin.ext_iff, hAg4 rQZb (by decide), hAg34 rQZb (by decide)]
    have h3 : ρ3a rQZb = ρ2a rQZb := by simp [ρ3a, setR, Fin.ext_iff, hAg3 rQZb (by decide), hAg23 rQZb (by decide)]
    rw [h4, h3]; simp [ρ2a, hRes2]
  have hZZ : ρ4a rQZZ = stabQueryCode (queryStab c.ancillas (emittedOfLog c.gates log k) (pauliZZ a b)) := by
    have h4 : ρ4a rQZZ = ρ3a rQZZ := by simp [ρ4a, setR, Fin.ext_iff, hAg4 rQZZ (by decide), hAg34 rQZZ (by decide)]
    rw [h4]; simp [ρ3a, hRes3]
  have hXt : ρ4a rQXt = stabQueryCode (queryStab c.ancillas (emittedOfLog c.gates log k) (pauliX t)) := by
    simp [ρ4a, hRes4]
  have hAct4a : ρ4a rTAct ≤ BF := by
    have : ρ4a rTAct = ρ rTAct := by
      simp [ρ4a, setR, Fin.ext_iff, hAg4 rTAct (by decide), hAg34 rTAct (by decide),
            ρ3a, hAg3 rTAct (by decide), hAg23 rTAct (by decide),
            ρ2a, hAg2 rTAct (by decide), hAg12 rTAct (by decide),
            ρ1a, hAg1 rTAct (by decide), hAg01 rTAct (by decide)]
    rw [this]; exact hActB
  obtain ⟨ρ5, hAg5, hq5, hActB5, hAct5, r5⟩ :=
    computeToffoliActionStmt_spec (w := encodeQuantumCircuit c) B BF _ _ _ _ ρ4a p1 A4
      (by omega) hq4a hAct4a hZa hZb hZZ hXt
  have hD05 : AgreeExcept DecideRegs ρ ρ5 :=
    agreeExcept_trans hD04 (agreeExcept_mono (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide) hAg5)
  have hF4all : F4 ≤ F0 + 4 * (k + 1) * (2 * (n + c.ancillas) + 1) := by
    have h4 : 4 * (k + 1) * (2 * (n + c.ancillas) + 1) = 4 * ((k + 1) * (2 * (n + c.ancillas) + 1)) := Nat.mul_assoc _ _ _
    omega
  refine ⟨F4, ρ5, A4, hF4all, hD05, hq5, hActB5,
    by rw [hAg5 rQZa (by decide), hZa]; have := hCodeLe (queryStab c.ancillas (emittedOfLog c.gates log k) (pauliZ a)); omega,
    by rw [hAg5 rQZb (by decide), hZb]; have := hCodeLe (queryStab c.ancillas (emittedOfLog c.gates log k) (pauliZ b)); omega,
    by rw [hAg5 rQZZ (by decide), hZZ]; have := hCodeLe (queryStab c.ancillas (emittedOfLog c.gates log k) (pauliZZ a b)); omega,
    by rw [hAg5 rQXt (by decide), hXt]; have := hCodeLe (queryStab c.ancillas (emittedOfLog c.gates log k) (pauliX t)); omega,
    (hAg5 rTFrame (by decide)).trans (by simp [ρ4a, setR, Fin.ext_iff, hF4]), hAct5, hA40', hFr4, ?_⟩
  have rAll := (r01.seq r1).seq (r1a.seq ((r12.seq r2).seq (r2a.seq ((r23.seq r3).seq (r3a.seq ((r34.seq r4).seq (r4a.seq r5)))))))
  refine ArrRuns.out' (rAll.mono ?_) (by simp)
  have h13 : cb BF 1300 2 + cb BF 600 2 ≤ cb BF 4000 2 := by unfold cb; have := one_le_pw BF 2; omega
  have h26 : cb BF 3400 2 + cb BF 600 2 ≤ cb BF 4000 2 := by unfold cb; have := one_le_pw BF 2; omega
  dsimp [m]
  omega

/-! ## 7. Single-Pass `BitArrayRM` Emitter (`tableauElimEmitter`) & `tableauElim_pUniform` -/

/-- Dispatch on `rTAct ∈ {0, 1, 2, 3}` for a Toffoli gate at index `rTK`:
    - `0` (`.drop`): mark `A 0 (2*k) := true`, emit nothing.
    - `1` (`.toCnotA`): mark `A 0 (2*k+1) := true`, emit `CNOT(rTA, rTT)`.
    - `2` (`.toCnotB`): mark `A 0 (2*k) := true` & `A 0 (2*k+1) := true`, emit `CNOT(rTB, rTT)`.
    - `3` (`.keep`): increment `rTPass`, emit `Toffoli(rTA, rTB, rTT)`. -/
def tableauToffoliActStmt : ArrStmt NR :=
  ifZArr rTAct
    (.seq (.base (setE rIdxA (.add (.reg rTK) (.reg rTK)))) (.setBit 0 rIdxA))
    (.seq (.base (.dec rTAct))
      (ifZArr rTAct
        (.seq (.base (setE rIdxA (.add (.add (.reg rTK) (.reg rTK)) (.const 1))))
          (.seq (.setBit 0 rIdxA) (.base (emitQCNOT rTA rTT))))
        (.seq (.base (.dec rTAct))
          (ifZArr rTAct
            (.seq (.base (setE rIdxA (.add (.reg rTK) (.reg rTK))))
              (.seq (.setBit 0 rIdxA)
                (.seq (.base (.inc rIdxA))
                  (.seq (.setBit 0 rIdxA) (.base (emitQCNOT rTB rTT))))))
            (.seq (.base (.inc rTPass)) (.base (emitQToffoli rTA rTB rTT)))))))

def tableauHandleToffoli : ArrStmt NR :=
  .seq (.base (setE rTA (.reg rCW1)))
  (.seq (.base (setE rTB (.reg rCW2)))
  (.seq (.base (setE rTT (.reg rCWT)))
  (.seq decideToffoliStmt tableauToffoliActStmt)))

def tableauActiveBranch : ArrStmt NR :=
  .seq (.base (setE rIdxA (.const 2)))
    (ifEqArr rCKnd rIdxA tableauHandleToffoli (.base emitFetchedGateClean))

def tableauStepBody : ArrStmt NR :=
  .seq (.base (setE rCIdx (.reg rTK)))
    (.seq (.base fetchGateStmt)
      (.seq (ifZArr rTPass tableauActiveBranch (.base emitFetchedGateClean))
        (.base (.inc rTK))))

def tableauElimEmitter : ArrStmt NR :=
  .seq (.base (readHdr rCAnc rCOut))
    (.seq (.base (emitQHeader rCAnc rCOut))
      (.seq (.base countGatesStmt)
        (.seq (.base (setE rTM (.add (.reg rN) (.reg rCAnc))))
          (.seq (.base (setE rTStride (.add (.add (.reg rTM) (.reg rTM)) (.const 1))))
            (.whileDec rCL tableauStepBody)))))

/-- Registers that `tableauStepBody` may modify (everything else is preserved). -/
def StepRegs : List Rg :=
  rTK :: rTPass :: rTA :: rTB :: rTT :: DecideRegs

/-- Register bound invariant maintained across `tableauStepBody` iterations. -/
def StepBound (B BF : Nat) (ρ : Regs NR) : Prop :=
  QueryBound B BF ρ ∧
  ρ rTAct ≤ BF ∧ ρ rQZa ≤ BF ∧ ρ rQZb ≤ BF ∧ ρ rQZZ ≤ BF ∧ ρ rQXt ≤ BF ∧
  ρ rTA ≤ B ∧ ρ rTB ≤ B ∧ ρ rTT ≤ B

private theorem stepBound_of_query {B BF : Nat} {ρ1 ρ2 : Regs NR}
    (hs : StepBound B BF ρ1) (ha : AgreeExcept QueryRegs ρ1 ρ2) (hq2 : QueryBound B BF ρ2) :
    StepBound B BF ρ2 := by
  refine ⟨hq2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha rTAct (by decide)]; exact hs.2.1
  · rw [ha rQZa (by decide)]; exact hs.2.2.1
  · rw [ha rQZb (by decide)]; exact hs.2.2.2.1
  · rw [ha rQZZ (by decide)]; exact hs.2.2.2.2.1
  · rw [ha rQXt (by decide)]; exact hs.2.2.2.2.2.1
  · rw [ha rTA (by decide)]; exact hs.2.2.2.2.2.2.1
  · rw [ha rTB (by decide)]; exact hs.2.2.2.2.2.2.2.1
  · rw [ha rTT (by decide)]; exact hs.2.2.2.2.2.2.2.2

private theorem logInv_setDrop {k : Nat} {log : Nat → GateLog} {A : Arrs}
    (hLog : LogInv k log A) :
    LogInv (k + 1) (updLog log k .dropped) (setArr A 0 (2 * k)) := by
  refine ⟨fun j hj => ?_, fun idx hidx => ?_⟩
  · by_cases hjk : j = k
    · subst hjk
      simp only [updLog, ↓reduceIte, GateLog.b0, GateLog.b1, setArr]
      constructor
      · simp
      · simp [hLog.2 (2 * j + 1) (by omega)]
    · have hjlt : j < k := by omega
      have hne0 : 2 * j ≠ 2 * k := by omega
      have hne1 : 2 * j + 1 ≠ 2 * k := by omega
      simp only [updLog, hjk, ↓reduceIte, setArr, hne0, hne1, and_false, ↓reduceIte]
      exact hLog.1 j hjlt
  · have hne : idx ≠ 2 * k := by omega
    simp only [setArr, hne, and_false, ↓reduceIte]
    exact hLog.2 idx (by omega)

private theorem logInv_setCnotA {k : Nat} {log : Nat → GateLog} {A : Arrs}
    (hLog : LogInv k log A) :
    LogInv (k + 1) (updLog log k .toCnotA) (setArr A 0 (2 * k + 1)) := by
  refine ⟨fun j hj => ?_, fun idx hidx => ?_⟩
  · by_cases hjk : j = k
    · subst hjk
      simp only [updLog, ↓reduceIte, GateLog.b0, GateLog.b1, setArr]
      constructor
      · simp [hLog.2 (2 * j) (by omega)]
      · simp
    · have hjlt : j < k := by omega
      have hne0 : 2 * j ≠ 2 * k + 1 := by omega
      have hne1 : 2 * j + 1 ≠ 2 * k + 1 := by omega
      simp only [updLog, hjk, ↓reduceIte, setArr, hne0, hne1, and_false, ↓reduceIte]
      exact hLog.1 j hjlt
  · have hne : idx ≠ 2 * k + 1 := by omega
    simp only [setArr, hne, and_false, ↓reduceIte]
    exact hLog.2 idx (by omega)

private theorem logInv_setCnotB {k : Nat} {log : Nat → GateLog} {A : Arrs}
    (hLog : LogInv k log A) :
    LogInv (k + 1) (updLog log k .toCnotB) (setArr (setArr A 0 (2 * k)) 0 (2 * k + 1)) := by
  refine ⟨fun j hj => ?_, fun idx hidx => ?_⟩
  · by_cases hjk : j = k
    · subst hjk
      simp only [updLog, ↓reduceIte, GateLog.b0, GateLog.b1, setArr]
      constructor
      · simp
      · simp
    · have hjlt : j < k := by omega
      have hne0 : 2 * j ≠ 2 * k := by omega
      have hne1 : 2 * j ≠ 2 * k + 1 := by omega
      have hne2 : 2 * j + 1 ≠ 2 * k := by omega
      have hne3 : 2 * j + 1 ≠ 2 * k + 1 := by omega
      simp only [updLog, hjk, ↓reduceIte, setArr, hne0, hne1, hne2, hne3, and_false, ↓reduceIte]
      exact hLog.1 j hjlt
  · have hne0 : idx ≠ 2 * k := by omega
    have hne1 : idx ≠ 2 * k + 1 := by omega
    simp only [setArr, hne0, hne1, and_false, ↓reduceIte]
    exact hLog.2 idx (by omega)

private theorem logInv_orig_succ {k : Nat} {log : Nat → GateLog} {A : Arrs}
    (hLog : LogInv k log A) :
    LogInv (k + 1) (updLog log k .orig) A := by
  refine ⟨fun j hj => ?_, fun idx hidx => hLog.2 idx (by omega)⟩
  by_cases hjk : j = k
  · subst hjk
    simp only [updLog, ↓reduceIte, GateLog.b0, GateLog.b1]
    exact ⟨hLog.2 (2 * j) (by omega), hLog.2 (2 * j + 1) (by omega)⟩
  · simp only [updLog, hjk, ↓reduceIte]
    exact hLog.1 j (by omega)

private theorem validLog_succ {m : Nat} {gs : List (QGate m)} {log : Nat → GateLog} {k : Nat}
    (hValid : ValidLog gs log k) (v : GateLog)
    (hv : ∀ (hkg : k < gs.length),
      match v, gs[k]'hkg with
      | .orig, .toffoli _ _ _ _ _ => False
      | .toCnotA, .toffoli _ _ _ _ _ => True
      | .toCnotB, .toffoli _ _ _ _ _ => True
      | .toCnotA, _ => False
      | .toCnotB, _ => False
      | _, _ => True) :
    ValidLog gs (updLog log k v) (k + 1) := by
  intro j hj hjg
  by_cases hjk : j = k
  · subst hjk; simp only [updLog, ↓reduceIte]; exact hv hjg
  · simp only [updLog, hjk, ↓reduceIte]; exact hValid j (by omega) hjg

private theorem emittedOfLog_succ_upd {m : Nat} (gs : List (QGate m)) (log : Nat → GateLog)
    (k : Nat) (hk : k < gs.length) (v : GateLog) :
    emittedOfLog gs (updLog log k v) (k + 1) =
    emittedOfLog gs log k ++
      match effectiveGate (gs[k]'hk) v with
      | none => []
      | some g' => [g'] := by
  simp only [emittedOfLog, emittedOfLog_updLog_ge gs log k v k (Nat.le_refl _),
    List.getElem?_eq_getElem hk, updLog, ↓reduceIte]

theorem tableauToffoliActStmt_spec {w : List OutSym} {m : Nat} (B BF F k : Nat)
    (gs : List (QGate m)) (log : Nat → GateLog)
    (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t)
    (hk : k < gs.length) (hg : gs[k]'hk = .toffoli a b t ha hb)
    (act : ToffoliAction) (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hB : m + gs.length + 10 ≤ B) (hBBF : 2 * B + 2 ≤ BF)
    (hs : StepBound B BF ρ)
    (hK : ρ rTK = k) (hPass : ρ rTPass = 0)
    (hA : ρ rTA = a.val) (hB' : ρ rTB = b.val) (hT : ρ rTT = t.val)
    (hAct : ρ rTAct = toffoliActionCode act)
    (hLog : LogInv k log A) (hValid : ValidLog gs log k) (hFresh : FreshFrom F A) :
    ∃ ρ' A',
      AgreeExcept [rIdxA, rTAct, rTPass] ρ ρ' ∧ StepBound B BF ρ' ∧
      FreshFrom F A' ∧
      (match act with
       | .drop =>
           ρ' rTPass = 0 ∧ LogInv (k + 1) (updLog log k .dropped) A' ∧
           ValidLog gs (updLog log k .dropped) (k + 1) ∧
           ArrRuns w tableauToffoliActStmt ρ pos A ρ' pos A' (cb BF 2000 2) []
       | .toCnotA =>
           ρ' rTPass = 0 ∧ LogInv (k + 1) (updLog log k .toCnotA) A' ∧
           ValidLog gs (updLog log k .toCnotA) (k + 1) ∧
           ArrRuns w tableauToffoliActStmt ρ pos A ρ' pos A' (cb BF 2000 2)
             (encodeQuantumGate (.cnot a t ha))
       | .toCnotB =>
           ρ' rTPass = 0 ∧ LogInv (k + 1) (updLog log k .toCnotB) A' ∧
           ValidLog gs (updLog log k .toCnotB) (k + 1) ∧
           ArrRuns w tableauToffoliActStmt ρ pos A ρ' pos A' (cb BF 2000 2)
             (encodeQuantumGate (.cnot b t hb))
       | .keep =>
           ρ' rTPass = 1 ∧
           ArrRuns w tableauToffoliActStmt ρ pos A ρ' pos A' (cb BF 2000 2)
             (encodeQuantumGate (.toffoli a b t ha hb))) := by
  have hBF1 : BF + 1 ≤ (BF + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (BF + 1)
  have hB_le_BF : B ≤ BF := by omega
  have hcbB : cb B 330 1 ≤ cb BF 330 2 := by
    have h1 : cb B 330 1 ≤ cb BF 330 1 := by
      unfold cb; exact Nat.mul_le_mul_left 330 (Nat.pow_le_pow_left (by omega) 1)
    exact Nat.le_trans h1 (cb_d (by omega))
  cases act with
  | drop =>
    simp only [toffoliActionCode] at hAct
    let e : Ex NR := .add (.reg rTK) (.reg rTK)
    have hge : Good e := ⟨fun r hr => by simp [e, Ex.regs] at hr; subst hr; decide, by simp [e, Ex.need]⟩
    have hle : e.AllLe ρ BF := by simp [e, Ex.AllLe, Ex.eval, hK]; omega
    let ρ1 := setR ρ rIdxA (2 * k)
    have r1 : ArrRuns w (.base (setE rIdxA e)) ρ pos A ρ1 pos A (cb BF 600 2) [] :=
      setE_arr BF rIdxA (by decide) e hge ρ pos A hs.1.1.1 hle (hs.1.1.2.2.2 rIdxA (by decide))
        (2 * k) (by simp [e, Ex.eval, hK]; omega) ⟨by simp [e, Ex.cc], by simp [e, Ex.dd]⟩
    let A' := setArr A 0 (2 * k)
    have h1v : ρ1 rIdxA = 2 * k := by simp [ρ1]
    have r2 : ArrRuns w (.setBit 0 rIdxA) ρ1 pos A ρ1 pos A' (2 * (2 * k) + 3) [] :=
      ⟨2 * ρ1 rIdxA + 3, by rw [h1v]; exact Nat.le_refl _,
       by simpa [A', h1v] using ArrExec.setBit (w := w) (arr := 0) (r := rIdxA) (ρ := ρ1) (p := pos) (A := A)⟩
    have hb1 : ConjBound BF ρ1 := conjBound_setR hs.1.1 (by decide) (by omega)
    have hAg1 : AgreeExcept [rIdxA] ρ ρ1 := agreeExcept_setR (by simp) _
    have hq1 : QueryBound B BF ρ1 :=
      queryBound_of_conj hs.1 (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg1) hb1
    have hs1 : StepBound B BF ρ1 :=
      stepBound_of_query hs (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg1) hq1
    have rIf : ArrRuns w tableauToffoliActStmt ρ pos A ρ1 pos A' (cb BF 600 2 + (2 * (2 * k) + 3) + 15) [] :=
      ifZArr_spec (cb BF 600 2 + (2 * (2 * k) + 3)) rTAct _ _
        ρ ρ1 pos pos A A' [] hs.1.1.2.1 hs.1.1.2.2.1 hs1.1.1.2.1 hs1.1.1.2.2.1
        (by simp only [hAct, ↓reduceIte]; exact ArrRuns.out' (r1.seq r2) (by simp))
    refine ⟨ρ1, A', agreeExcept_mono (by intro r hr; simp at hr ⊢; left; exact hr) hAg1, hs1,
      freshFrom_setArr0 hFresh _, by simp [ρ1, setR, Fin.ext_iff, hPass],
      logInv_setDrop hLog, validLog_succ hValid .dropped (fun _ => trivial), ?_⟩
    exact rIf.mono (by unfold cb; have := one_le_pw BF 2; omega)
  | toCnotA =>
    simp only [toffoliActionCode] at hAct
    let ρd1 := setR ρ rTAct 0
    have rd1 : ArrRuns w (.base (.dec rTAct)) ρ pos A ρd1 pos A 2 [] :=
      ⟨2, Nat.le_refl _, ArrExec.base (by simpa [ρd1, hAct] using Exec.dec (w := w) rTAct ρ pos)⟩
    have hqd1 : QueryBound B BF ρd1 :=
      queryBound_setOutside rTAct 0 (by decide) (by decide) (by decide) (by decide) (by decide) hs.1
    have hsd1 : StepBound B BF ρd1 :=
      ⟨hqd1, by simp [ρd1], by simp [ρd1, setR, Fin.ext_iff]; exact hs.2.2.1,
       by simp [ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.1,
       by simp [ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.1,
       by simp [ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.2.1,
       by simp [ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.1,
       by simp [ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.2.1,
       by simp [ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.2.2⟩
    let e : Ex NR := .add (.add (.reg rTK) (.reg rTK)) (.const 1)
    have hge : Good e := ⟨fun r hr => by simp [e, Ex.regs] at hr; subst hr; decide, by simp [e, Ex.need]⟩
    have hKd1 : ρd1 rTK = k := by simp [ρd1, setR, Fin.ext_iff, hK]
    have hle : e.AllLe ρd1 BF := by simp [e, Ex.AllLe, Ex.eval, hKd1]; omega
    let ρ1 := setR ρd1 rIdxA (2 * k + 1)
    have r1 : ArrRuns w (.base (setE rIdxA e)) ρd1 pos A ρ1 pos A (cb BF 600 2) [] :=
      setE_arr BF rIdxA (by decide) e hge ρd1 pos A hsd1.1.1.1 hle (hsd1.1.1.2.2.2 rIdxA (by decide))
        (2 * k + 1) (by simp [e, Ex.eval, hKd1]; omega) ⟨by simp [e, Ex.cc], by simp [e, Ex.dd]⟩
    let A' := setArr A 0 (2 * k + 1)
    have h1v : ρ1 rIdxA = 2 * k + 1 := by simp [ρ1]
    have r2 : ArrRuns w (.setBit 0 rIdxA) ρ1 pos A ρ1 pos A' (2 * (2 * k + 1) + 3) [] :=
      ⟨2 * ρ1 rIdxA + 3, by rw [h1v]; exact Nat.le_refl _,
       by simpa [A', h1v] using ArrExec.setBit (w := w) (arr := 0) (r := rIdxA) (ρ := ρ1) (p := pos) (A := A)⟩
    have hb1 : ConjBound BF ρ1 := conjBound_setR hsd1.1.1 (by decide) (by omega)
    have hAg1 : AgreeExcept [rIdxA] ρd1 ρ1 := agreeExcept_setR (by simp) _
    have hq1 : QueryBound B BF ρ1 :=
      queryBound_of_conj hsd1.1 (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg1) hb1
    have hs1 : StepBound B BF ρ1 :=
      stepBound_of_query hsd1 (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg1) hq1
    have hA1 : ρ1 rTA = a.val := by simp [ρ1, ρd1, setR, Fin.ext_iff, hA]
    have hT1 : ρ1 rTT = t.val := by simp [ρ1, ρd1, setR, Fin.ext_iff, hT]
    have rEmit : ArrRuns w (.base (emitQCNOT rTA rTT)) ρ1 pos A' ρ1 pos A' (cb B 220 1)
        (encodeQuantumGate (.cnot a t ha)) := by
      have h := emitQCNOT_spec (w := w) B rTA rTT (by decide) (by decide) ρ1 pos hs1.1.1.1
        (by rw [hA1]; have := a.isLt; omega) (by rw [hT1]; have := t.isLt; omega)
      rw [hA1, hT1] at h
      let ⟨c, hc, he⟩ := h; exact ⟨c, hc, ArrExec.base he⟩
    have rBody : ArrRuns w _ ρd1 pos A ρ1 pos A' (cb BF 600 2 + (2 * (2 * k + 1) + 3 + cb B 220 1))
        (encodeQuantumGate (.cnot a t ha)) :=
      ArrRuns.out' (r1.seq (r2.seq rEmit)) (by simp)
    have hActD1 : ρd1 rTAct = 0 := by simp [ρd1]
    have rInner : ArrRuns w (ifZArr rTAct _ (.seq (.base (.dec rTAct)) (ifZArr rTAct (.seq (.base (setE rIdxA (.add (.reg rTK) (.reg rTK)))) (.seq (.setBit 0 rIdxA) (.seq (.base (.inc rIdxA)) (.seq (.setBit 0 rIdxA) (.base (emitQCNOT rTB rTT)))))) (.seq (.base (.inc rTPass)) (.base (emitQToffoli rTA rTB rTT))))))
        ρd1 pos A ρ1 pos A' (cb BF 600 2 + (2 * (2 * k + 1) + 3 + cb B 220 1) + 15) (encodeQuantumGate (.cnot a t ha)) :=
      ifZArr_spec _ rTAct _ _ ρd1 ρ1 pos pos A A' (encodeQuantumGate (.cnot a t ha))
        hsd1.1.1.2.1 hsd1.1.1.2.2.1 hs1.1.1.2.1 hs1.1.1.2.2.1 (by simp [hActD1]; exact rBody)
    have rSeq : ArrRuns w _ ρ pos A ρ1 pos A' _ (encodeQuantumGate (.cnot a t ha)) := ArrRuns.out' (rd1.seq rInner) (by simp)
    have rOuter : ArrRuns w tableauToffoliActStmt ρ pos A ρ1 pos A' _ (encodeQuantumGate (.cnot a t ha)) :=
      ifZArr_spec _ rTAct _ _ ρ ρ1 pos pos A A' (encodeQuantumGate (.cnot a t ha))
        hs.1.1.2.1 hs.1.1.2.2.1 hs1.1.1.2.1 hs1.1.1.2.2.1 (by simp [hAct]; exact rSeq)
    have hAgAll : AgreeExcept [rIdxA, rTAct, rTPass] ρ ρ1 :=
      agreeExcept_trans (agreeExcept_setR (by simp) _)
        (agreeExcept_mono (by intro r hr; simp at hr ⊢; left; exact hr) hAg1)
    refine ⟨ρ1, A', hAgAll, hs1, freshFrom_setArr0 hFresh _,
      by simp [ρ1, ρd1, setR, Fin.ext_iff, hPass],
      logInv_setCnotA hLog, validLog_succ hValid .toCnotA (fun hkg => by rw [hg]; trivial), ?_⟩
    exact rOuter.mono (by
      have h220 : cb B 220 1 ≤ cb BF 330 2 := Nat.le_trans (cb_c (by omega)) hcbB
      unfold cb at *; have := one_le_pw BF 2; omega)
  | toCnotB =>
    simp only [toffoliActionCode] at hAct
    let ρd1 := setR ρ rTAct 1
    have rd1 : ArrRuns w (.base (.dec rTAct)) ρ pos A ρd1 pos A 2 [] :=
      ⟨2, Nat.le_refl _, ArrExec.base (by simpa [ρd1, hAct] using Exec.dec (w := w) rTAct ρ pos)⟩
    let ρd2 := setR ρd1 rTAct 0
    have hActD1 : ρd1 rTAct = 1 := by simp [ρd1]
    have rd2 : ArrRuns w (.base (.dec rTAct)) ρd1 pos A ρd2 pos A 2 [] :=
      ⟨2, Nat.le_refl _, ArrExec.base (by simpa [ρd2, hActD1] using Exec.dec (w := w) rTAct ρd1 pos)⟩
    have hqd1 : QueryBound B BF ρd1 :=
      queryBound_setOutside rTAct 1 (by decide) (by decide) (by decide) (by decide) (by decide) hs.1
    have hqd2 : QueryBound B BF ρd2 :=
      queryBound_setOutside rTAct 0 (by decide) (by decide) (by decide) (by decide) (by decide) hqd1
    have hsd2 : StepBound B BF ρd2 :=
      ⟨hqd2, by simp [ρd2], by simp [ρd2, ρd1, setR, Fin.ext_iff]; exact hs.2.2.1,
       by simp [ρd2, ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.1,
       by simp [ρd2, ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.1,
       by simp [ρd2, ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.2.1,
       by simp [ρd2, ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.1,
       by simp [ρd2, ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.2.1,
       by simp [ρd2, ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.2.2⟩
    let e : Ex NR := .add (.reg rTK) (.reg rTK)
    have hge : Good e := ⟨fun r hr => by simp [e, Ex.regs] at hr; subst hr; decide, by simp [e, Ex.need]⟩
    have hKd2 : ρd2 rTK = k := by simp [ρd2, ρd1, setR, Fin.ext_iff, hK]
    have hle : e.AllLe ρd2 BF := by simp [e, Ex.AllLe, Ex.eval, hKd2]; omega
    let ρ1 := setR ρd2 rIdxA (2 * k)
    have r1 : ArrRuns w (.base (setE rIdxA e)) ρd2 pos A ρ1 pos A (cb BF 600 2) [] :=
      setE_arr BF rIdxA (by decide) e hge ρd2 pos A hsd2.1.1.1 hle (hsd2.1.1.2.2.2 rIdxA (by decide))
        (2 * k) (by simp [e, Ex.eval, hKd2]; omega) ⟨by simp [e, Ex.cc], by simp [e, Ex.dd]⟩
    let A1 := setArr A 0 (2 * k)
    have h1v : ρ1 rIdxA = 2 * k := by simp [ρ1]
    have r2 : ArrRuns w (.setBit 0 rIdxA) ρ1 pos A ρ1 pos A1 (2 * (2 * k) + 3) [] :=
      ⟨2 * ρ1 rIdxA + 3, by rw [h1v]; exact Nat.le_refl _,
       by simpa [A1, h1v] using ArrExec.setBit (w := w) (arr := 0) (r := rIdxA) (ρ := ρ1) (p := pos) (A := A)⟩
    let ρ2 := setR ρ1 rIdxA (2 * k + 1)
    have r3 : ArrRuns w (.base (.inc rIdxA)) ρ1 pos A1 ρ2 pos A1 1 [] :=
      ⟨1, Nat.le_refl _, ArrExec.base (by simpa [ρ2, h1v] using Exec.inc (w := w) rIdxA ρ1 pos)⟩
    let A2 := setArr A1 0 (2 * k + 1)
    have h2v : ρ2 rIdxA = 2 * k + 1 := by simp [ρ2]
    have r4 : ArrRuns w (.setBit 0 rIdxA) ρ2 pos A1 ρ2 pos A2 (2 * (2 * k + 1) + 3) [] :=
      ⟨2 * ρ2 rIdxA + 3, by rw [h2v]; exact Nat.le_refl _,
       by simpa [A2, h2v] using ArrExec.setBit (w := w) (arr := 0) (r := rIdxA) (ρ := ρ2) (p := pos) (A := A1)⟩
    have hb2 : ConjBound BF ρ2 := conjBound_setR (conjBound_setR hsd2.1.1 (by decide) (by omega)) (by decide) (by omega)
    have hAg12 : AgreeExcept [rIdxA] ρd2 ρ2 :=
      agreeExcept_trans (agreeExcept_setR (by simp) _) (agreeExcept_setR (by simp) _)
    have hq2 : QueryBound B BF ρ2 :=
      queryBound_of_conj hsd2.1 (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg12) hb2
    have hs2 : StepBound B BF ρ2 :=
      stepBound_of_query hsd2 (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg12) hq2
    have hB2 : ρ2 rTB = b.val := by simp [ρ2, ρ1, ρd2, ρd1, setR, Fin.ext_iff, hB']
    have hT2 : ρ2 rTT = t.val := by simp [ρ2, ρ1, ρd2, ρd1, setR, Fin.ext_iff, hT]
    have rEmit : ArrRuns w (.base (emitQCNOT rTB rTT)) ρ2 pos A2 ρ2 pos A2 (cb B 220 1)
        (encodeQuantumGate (.cnot b t hb)) := by
      have h := emitQCNOT_spec (w := w) B rTB rTT (by decide) (by decide) ρ2 pos hs2.1.1.1
        (by rw [hB2]; have := b.isLt; omega) (by rw [hT2]; have := t.isLt; omega)
      rw [hB2, hT2] at h
      let ⟨c, hc, he⟩ := h; exact ⟨c, hc, ArrExec.base he⟩
    have rBody : ArrRuns w _ ρd2 pos A ρ2 pos A2 _ (encodeQuantumGate (.cnot b t hb)) :=
      ArrRuns.out' (r1.seq (r2.seq (r3.seq (r4.seq rEmit)))) (by simp)
    have hActD2 : ρd2 rTAct = 0 := by simp [ρd2]
    have rInner2 := ifZArr_spec _ rTAct _ (.seq (.base (.inc rTPass)) (.base (emitQToffoli rTA rTB rTT))) ρd2 ρ2 pos pos A A2 (encodeQuantumGate (.cnot b t hb))
      hsd2.1.1.2.1 hsd2.1.1.2.2.1 hs2.1.1.2.1 hs2.1.1.2.2.1 (by simp [hActD2]; exact rBody)
    have rSeq2 : ArrRuns w _ ρd1 pos A ρ2 pos A2 _ (encodeQuantumGate (.cnot b t hb)) := ArrRuns.out' (rd2.seq rInner2) (by simp)
    have rInner1 := ifZArr_spec _ rTAct
      (.seq (.base (setE rIdxA (.add (.add (.reg rTK) (.reg rTK)) (.const 1)))) (.seq (.setBit 0 rIdxA) (.base (emitQCNOT rTA rTT)))) _
      ρd1 ρ2 pos pos A A2 (encodeQuantumGate (.cnot b t hb))
      hqd1.1.2.1 hqd1.1.2.2.1 hs2.1.1.2.1 hs2.1.1.2.2.1 (by simp [hActD1]; exact rSeq2)
    have rSeq1 : ArrRuns w _ ρ pos A ρ2 pos A2 _ (encodeQuantumGate (.cnot b t hb)) := ArrRuns.out' (rd1.seq rInner1) (by simp)
    have rOuter : ArrRuns w tableauToffoliActStmt ρ pos A ρ2 pos A2 _ (encodeQuantumGate (.cnot b t hb)) := ifZArr_spec _ rTAct _ _ ρ ρ2 pos pos A A2 (encodeQuantumGate (.cnot b t hb))
      hs.1.1.2.1 hs.1.1.2.2.1 hs2.1.1.2.1 hs2.1.1.2.2.1 (by simp [hAct]; exact rSeq1)
    have hAgAll : AgreeExcept [rIdxA, rTAct, rTPass] ρ ρ2 :=
      agreeExcept_trans (agreeExcept_setR (by simp) _)
        (agreeExcept_trans (agreeExcept_setR (by simp) _)
          (agreeExcept_mono (by intro r hr; simp at hr ⊢; left; exact hr) hAg12))
    refine ⟨ρ2, A2, hAgAll, hs2, freshFrom_setArr0 (freshFrom_setArr0 hFresh _) _,
      by simp [ρ2, ρ1, ρd2, ρd1, setR, Fin.ext_iff, hPass],
      logInv_setCnotB hLog, validLog_succ hValid .toCnotB (fun hkg => by rw [hg]; trivial), ?_⟩
    exact rOuter.mono (by
      have h220 : cb B 220 1 ≤ cb BF 330 2 := Nat.le_trans (cb_c (by omega)) hcbB
      unfold cb at *; have := one_le_pw BF 2; omega)
  | keep =>
    simp only [toffoliActionCode] at hAct
    let ρd1 := setR ρ rTAct 2
    have rd1 : ArrRuns w (.base (.dec rTAct)) ρ pos A ρd1 pos A 2 [] :=
      ⟨2, Nat.le_refl _, ArrExec.base (by simpa [ρd1, hAct] using Exec.dec (w := w) rTAct ρ pos)⟩
    let ρd2 := setR ρd1 rTAct 1
    have hActD1 : ρd1 rTAct = 2 := by simp [ρd1]
    have rd2 : ArrRuns w (.base (.dec rTAct)) ρd1 pos A ρd2 pos A 2 [] :=
      ⟨2, Nat.le_refl _, ArrExec.base (by simpa [ρd2, hActD1] using Exec.dec (w := w) rTAct ρd1 pos)⟩
    have hActD2 : ρd2 rTAct = 1 := by simp [ρd2]
    let ρ1 := setR ρd2 rTPass 1
    have hPassD2 : ρd2 rTPass = 0 := by simp [ρd2, ρd1, setR, Fin.ext_iff, hPass]
    have rInc : ArrRuns w (.base (.inc rTPass)) ρd2 pos A ρ1 pos A 1 [] :=
      ⟨1, Nat.le_refl _, ArrExec.base (by simpa [ρ1, hPassD2] using Exec.inc (w := w) rTPass ρd2 pos)⟩
    have hqd1 : QueryBound B BF ρd1 :=
      queryBound_setOutside rTAct 2 (by decide) (by decide) (by decide) (by decide) (by decide) hs.1
    have hqd2 : QueryBound B BF ρd2 :=
      queryBound_setOutside rTAct 1 (by decide) (by decide) (by decide) (by decide) (by decide) hqd1
    have hq1 : QueryBound B BF ρ1 :=
      queryBound_setOutside rTPass 1 (by decide) (by decide) (by decide) (by decide) (by decide) hqd2
    have hs1 : StepBound B BF ρ1 :=
      ⟨hq1, by simp [ρ1, ρd2, setR, Fin.ext_iff]; omega,
       by simp [ρ1, ρd2, ρd1, setR, Fin.ext_iff]; exact hs.2.2.1,
       by simp [ρ1, ρd2, ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.1,
       by simp [ρ1, ρd2, ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.1,
       by simp [ρ1, ρd2, ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.2.1,
       by simp [ρ1, ρd2, ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.1,
       by simp [ρ1, ρd2, ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.2.1,
       by simp [ρ1, ρd2, ρd1, setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.2.2⟩
    have hA1 : ρ1 rTA = a.val := by simp [ρ1, ρd2, ρd1, setR, Fin.ext_iff, hA]
    have hB1 : ρ1 rTB = b.val := by simp [ρ1, ρd2, ρd1, setR, Fin.ext_iff, hB']
    have hT1 : ρ1 rTT = t.val := by simp [ρ1, ρd2, ρd1, setR, Fin.ext_iff, hT]
    have rEmit : ArrRuns w (.base (emitQToffoli rTA rTB rTT)) ρ1 pos A ρ1 pos A (cb B 330 1)
        (encodeQuantumGate (.toffoli a b t ha hb)) := by
      have h := emitQToffoli_spec (w := w) B rTA rTB rTT (by decide) (by decide) (by decide) ρ1 pos hs1.1.1.1
        (by rw [hA1]; have := a.isLt; omega) (by rw [hB1]; have := b.isLt; omega) (by rw [hT1]; have := t.isLt; omega)
      rw [hA1, hB1, hT1] at h
      let ⟨c, hc, he⟩ := h; exact ⟨c, hc, ArrExec.base he⟩
    have rBody : ArrRuns w _ ρd2 pos A ρ1 pos A (1 + cb B 330 1) (encodeQuantumGate (.toffoli a b t ha hb)) :=
      ArrRuns.out' (rInc.seq rEmit) (by simp)
    have rInner2 := ifZArr_spec _ rTAct (.seq (.base (setE rIdxA (.add (.reg rTK) (.reg rTK)))) (.seq (.setBit 0 rIdxA) (.seq (.base (.inc rIdxA)) (.seq (.setBit 0 rIdxA) (.base (emitQCNOT rTB rTT)))))) _ ρd2 ρ1 pos pos A A (encodeQuantumGate (.toffoli a b t ha hb))
      hqd2.1.2.1 hqd2.1.2.2.1 hs1.1.1.2.1 hs1.1.1.2.2.1 (by simp [hActD2]; exact rBody)
    have rSeq2 : ArrRuns w _ ρd1 pos A ρ1 pos A _ (encodeQuantumGate (.toffoli a b t ha hb)) := ArrRuns.out' (rd2.seq rInner2) (by simp)
    have rInner1 := ifZArr_spec _ rTAct
      (.seq (.base (setE rIdxA (.add (.add (.reg rTK) (.reg rTK)) (.const 1)))) (.seq (.setBit 0 rIdxA) (.base (emitQCNOT rTA rTT)))) _
      ρd1 ρ1 pos pos A A (encodeQuantumGate (.toffoli a b t ha hb))
      hqd1.1.2.1 hqd1.1.2.2.1 hs1.1.1.2.1 hs1.1.1.2.2.1 (by simp [hActD1]; exact rSeq2)
    have rSeq1 : ArrRuns w _ ρ pos A ρ1 pos A _ (encodeQuantumGate (.toffoli a b t ha hb)) := ArrRuns.out' (rd1.seq rInner1) (by simp)
    have rOuter : ArrRuns w tableauToffoliActStmt ρ pos A ρ1 pos A _ (encodeQuantumGate (.toffoli a b t ha hb)) := ifZArr_spec _ rTAct _ _ ρ ρ1 pos pos A A (encodeQuantumGate (.toffoli a b t ha hb))
      hs.1.1.2.1 hs.1.1.2.2.1 hs1.1.1.2.1 hs1.1.1.2.2.1 (by simp [hAct]; exact rSeq1)
    have hAgAll : AgreeExcept [rIdxA, rTAct, rTPass] ρ ρ1 :=
      agreeExcept_trans (agreeExcept_setR (by simp) _)
        (agreeExcept_trans (agreeExcept_setR (by simp) _) (agreeExcept_setR (by simp) _))
    refine ⟨ρ1, A, hAgAll, hs1, hFresh, by simp [ρ1], ?_⟩
    exact rOuter.mono (by unfold cb at *; have := one_le_pw BF 2; omega)

private theorem setCIdx_stepBound {B BF : Nat} {ρ : Regs NR}
    (hs : StepBound B BF ρ) (v : Nat) (hv : v ≤ B) :
    StepBound B BF (setR ρ rCIdx v) := by
  have hClean : Clean (setR ρ rCIdx v) := fun s hs' => by
    have hne : s ≠ rCIdx := fun h => by rw [h] at hs'; exact absurd hs' (by decide)
    simp [setR, hne, hs.1.1.1 s hs']
  have hb : ConjBound BF (setR ρ rCIdx v) :=
    ⟨hClean, by simp [setR, Fin.ext_iff, hs.1.1.2.1], by simp [setR, Fin.ext_iff, hs.1.1.2.2.1],
     fun s hs' => by
       have hne : s ≠ rCIdx := fun h => by rw [h] at hs'; exact absurd hs' (by decide)
       simp [setR, hne]; exact hs.1.1.2.2.2 s hs'⟩
  have hq : QueryBound B BF (setR ρ rCIdx v) :=
    ⟨hb, by simp [setR, Fin.ext_iff, hs.1.2.1], by simp [setR, Fin.ext_iff, hs.1.2.2.1],
     by simp [setR, Fin.ext_iff, hs.1.2.2.2.1], by simp [setR, Fin.ext_iff, hs.1.2.2.2.2.1],
     by simp [setR, Fin.ext_iff, hs.1.2.2.2.2.2.1], by simp [setR, Fin.ext_iff, hs.1.2.2.2.2.2.2.1],
     by simp [setR]; exact hv,
     by simp [setR, Fin.ext_iff]; exact hs.1.2.2.2.2.2.2.2.2.1,
     by simp [setR, Fin.ext_iff]; exact hs.1.2.2.2.2.2.2.2.2.2.1,
     by simp [setR, Fin.ext_iff]; exact hs.1.2.2.2.2.2.2.2.2.2.2.1,
     by simp [setR, Fin.ext_iff]; exact hs.1.2.2.2.2.2.2.2.2.2.2.2.1,
     by simp [setR, Fin.ext_iff]; exact hs.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by simp [setR, Fin.ext_iff]; exact hs.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by simp [setR, Fin.ext_iff]; exact hs.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  exact stepBound_of_query hs (agreeExcept_setR (by decide) _) hq

private theorem setGateRegs_stepBound {B BF : Nat} {ρ : Regs NR}
    (hs : StepBound B BF ρ) (vK v1 v2 vT : Nat)
    (hK : vK ≤ B) (h1 : v1 ≤ B) (h2 : v2 ≤ B) (hT : vT ≤ B) :
    StepBound B BF (setR (setR (setR (setR ρ rCKnd vK) rCW1 v1) rCW2 v2) rCWT vT) := by
  have hAg : AgreeExcept QueryRegs ρ (setR (setR (setR (setR ρ rCKnd vK) rCW1 v1) rCW2 v2) rCWT vT) :=
    agreeExcept_trans (agreeExcept_setR (by decide) _)
      (agreeExcept_trans (agreeExcept_setR (by decide) _)
        (agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_setR (by decide) _)))
  have hClean : Clean (setR (setR (setR (setR ρ rCKnd vK) rCW1 v1) rCW2 v2) rCWT vT) :=
    fun s hs' => by
      have h1' : s ≠ rCKnd := fun h => by rw [h] at hs'; exact absurd hs' (by decide)
      have h2' : s ≠ rCW1 := fun h => by rw [h] at hs'; exact absurd hs' (by decide)
      have h3' : s ≠ rCW2 := fun h => by rw [h] at hs'; exact absurd hs' (by decide)
      have h4' : s ≠ rCWT := fun h => by rw [h] at hs'; exact absurd hs' (by decide)
      simp [setR, h1', h2', h3', h4', hs.1.1.1 s hs']
  have hb : ConjBound BF (setR (setR (setR (setR ρ rCKnd vK) rCW1 v1) rCW2 v2) rCWT vT) :=
    ⟨hClean, by simp [setR, Fin.ext_iff, hs.1.1.2.1], by simp [setR, Fin.ext_iff, hs.1.1.2.2.1],
     fun s hs' => by
       have h1' : s ≠ rCKnd := fun h => by rw [h] at hs'; exact absurd hs' (by decide)
       have h2' : s ≠ rCW1 := fun h => by rw [h] at hs'; exact absurd hs' (by decide)
       have h3' : s ≠ rCW2 := fun h => by rw [h] at hs'; exact absurd hs' (by decide)
       have h4' : s ≠ rCWT := fun h => by rw [h] at hs'; exact absurd hs' (by decide)
       simp [setR, h1', h2', h3', h4']; exact hs.1.1.2.2.2 s hs'⟩
  have hq : QueryBound B BF (setR (setR (setR (setR ρ rCKnd vK) rCW1 v1) rCW2 v2) rCWT vT) :=
    ⟨hb, by simp [setR, Fin.ext_iff, hs.1.2.1], by simp [setR, Fin.ext_iff, hs.1.2.2.1],
     by simp [setR, Fin.ext_iff, hs.1.2.2.2.1], by simp [setR, Fin.ext_iff, hs.1.2.2.2.2.1],
     by simp [setR, Fin.ext_iff, hs.1.2.2.2.2.2.1], by simp [setR, Fin.ext_iff, hs.1.2.2.2.2.2.2.1],
     by simp [setR, Fin.ext_iff]; exact hs.1.2.2.2.2.2.2.2.1,
     by simp [setR, Fin.ext_iff]; exact hK,
     by simp [setR, Fin.ext_iff]; exact h1,
     by simp [setR, Fin.ext_iff]; exact h2,
     by simp [setR]; exact hT,
     by simp [setR, Fin.ext_iff]; exact hs.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by simp [setR, Fin.ext_iff]; exact hs.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by simp [setR, Fin.ext_iff]; exact hs.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  exact stepBound_of_query hs hAg hq

private theorem incTK_stepBound {B BF : Nat} {ρ : Regs NR}
    (hs : StepBound B BF ρ) :
    StepBound B BF (setR ρ rTK (ρ rTK + 1)) := by
  have hq : QueryBound B BF (setR ρ rTK (ρ rTK + 1)) :=
    queryBound_setOutside rTK (ρ rTK + 1) (by decide) (by decide) (by decide) (by decide) (by decide) hs.1
  refine ⟨hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [setR, Fin.ext_iff]; exact hs.2.1
  · simp [setR, Fin.ext_iff]; exact hs.2.2.1
  · simp [setR, Fin.ext_iff]; exact hs.2.2.2.1
  · simp [setR, Fin.ext_iff]; exact hs.2.2.2.2.1
  · simp [setR, Fin.ext_iff]; exact hs.2.2.2.2.2.1
  · simp [setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.1
  · simp [setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.2.1
  · simp [setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.2.2

/-- Cost budget of one iteration of `tableauStepBody`. -/
def stepCost (m G BF : Nat) : Nat :=
  4 * ((G + 2) * ((m + 4) * cb BF 6000 3 + 10) + cb BF 600 2 + cb BF 4000 2) + cb BF 25000 3

/-- Passthrough-mode step: when `ρ rTPass ≠ 0`, `tableauStepBody` emits gate `k` unchanged. -/
theorem tableauStepBody_passthrough_spec {n : Nat} (c : QuantumCircuit n) (B BF k : Nat)
    (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hB : n + 2 * c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B)
    (hBBF : 2 * B + 2 ≤ BF)
    (hk : k < c.gates.length) (hs : StepBound B BF ρ) (hpB : pos ≤ B)
    (hK : ρ rTK = k) (hPass : ρ rTPass ≠ 0) :
    ∃ ρ',
      AgreeExcept StepRegs ρ ρ' ∧ StepBound B BF ρ' ∧
      ρ' rTK = k + 1 ∧ ρ' rTPass ≠ 0 ∧
      ArrRuns (encodeQuantumCircuit c) tableauStepBody ρ pos A
        ρ' (encodeQuantumCircuit c).length A (stepCost (n + c.ancillas) c.gates.length BF)
        (encodeQuantumGate (c.gates[k]'hk)) := by
  let ρ0 := setR ρ rCIdx (ρ rTK)
  have rSetIdx : ArrRuns (encodeQuantumCircuit c) (.base (setE rCIdx (.reg rTK))) ρ pos A ρ0 pos A (cb BF 600 2) [] :=
    setE_reg_arr BF rCIdx rTK (by decide) (by decide) ρ pos A hs.1.1.1
      (by omega) (by have := hs.1.2.2.2.2.2.2.2.1; omega)
  have hs0 : StepBound B BF ρ0 := setCIdx_stepBound hs (ρ rTK) (by omega)
  have hCIdx0 : ρ0 rCIdx = k := by simp [ρ0, hK]
  have hF := fetchGateStmt_spec c B ρ0 pos hs0.1.1.1
    hs0.1.2.1 hs0.1.2.2.1 hs0.1.2.2.2.1 hs0.1.2.2.2.2.1 hs0.1.2.2.2.2.2.1 hs0.1.2.2.2.2.2.2.1
    (by rw [hCIdx0]; exact hk) hpB
    hs0.1.2.2.2.2.2.2.2.2.1 hs0.1.2.2.2.2.2.2.2.2.2.1
    hs0.1.2.2.2.2.2.2.2.2.2.2.1 hs0.1.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  let g := c.gates[k]'hk
  let ρ1 := setR (setR (setR (setR ρ0 rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g)
  have hF' : ArrRuns (encodeQuantumCircuit c) (.base fetchGateStmt) ρ0 pos A
      ρ1 (encodeQuantumCircuit c).length A (cb B 6000 3) [] := by
    simpa [ρ1, g, hCIdx0] using ArrRuns.of_base A hF
  have hgK : gateKind g ≤ B := by cases g <;> simp [gateKind] <;> omega
  have hg1 : gateW1 g ≤ B := by cases g <;> simp [gateW1] <;> omega
  have hg2 : gateW2 g ≤ B := by cases g <;> simp [gateW2] <;> omega
  have hgT : gateWT g ≤ B := by cases g <;> simp [gateWT] <;> omega
  have hs1 : StepBound B BF ρ1 := setGateRegs_stepBound hs0 _ _ _ _ hgK hg1 hg2 hgT
  have rEmit : ArrRuns (encodeQuantumCircuit c) (.base emitFetchedGateClean) ρ1
      (encodeQuantumCircuit c).length A ρ1 (encodeQuantumCircuit c).length A (cb B 500 1)
      (encodeQuantumGate g) := by
    have h := emitFetchedGateClean_spec (w := encodeQuantumCircuit c) B g ρ1
      (encodeQuantumCircuit c).length hs1.1.1.1
      (by simp [ρ1, setR, Fin.ext_iff]) (by simp [ρ1, setR, Fin.ext_iff])
      (by simp [ρ1, setR, Fin.ext_iff]) (by simp [ρ1]) (by omega)
    let ⟨c', hc', he'⟩ := h; exact ⟨c', hc', ArrExec.base he'⟩
  have hPass1 : ρ1 rTPass ≠ 0 := by simp [ρ1, ρ0, setR, Fin.ext_iff]; exact hPass
  have rIf := ifZArr_spec (cb B 500 1) rTPass tableauActiveBranch (.base emitFetchedGateClean)
    ρ1 ρ1 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length A A (encodeQuantumGate g)
    hs1.1.1.2.1 hs1.1.1.2.2.1 hs1.1.1.2.1 hs1.1.1.2.2.1 (by simp [hPass1]; exact rEmit)
  let ρ2 := setR ρ1 rTK (ρ1 rTK + 1)
  have rInc : ArrRuns (encodeQuantumCircuit c) (.base (.inc rTK)) ρ1
      (encodeQuantumCircuit c).length A ρ2 (encodeQuantumCircuit c).length A 1 [] :=
    ⟨1, Nat.le_refl _, ArrExec.base (Exec.inc rTK ρ1 _)⟩
  have hK1 : ρ1 rTK = k := by simp [ρ1, ρ0, setR, Fin.ext_iff, hK]
  have hs2 : StepBound B BF ρ2 := incTK_stepBound hs1
  have hAgAll : AgreeExcept StepRegs ρ ρ2 :=
    agreeExcept_trans (agreeExcept_setR (by decide) _)
      (agreeExcept_trans (agreeExcept_setR (by decide) _)
        (agreeExcept_trans (agreeExcept_setR (by decide) _)
          (agreeExcept_trans (agreeExcept_setR (by decide) _)
            (agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_setR (by decide) _)))))
  refine ⟨ρ2, hAgAll, hs2, by simp [ρ2, hK1], by simp [ρ2, setR, Fin.ext_iff]; exact hPass1, ?_⟩
  refine ArrRuns.out' ((rSetIdx.seq (hF'.seq (rIf.seq rInc))).mono ?_) (by simp [g])
  have hcb1 : cb B 6000 3 ≤ cb BF 6000 3 := by
    unfold cb; exact Nat.mul_le_mul_left 6000 (Nat.pow_le_pow_left (by omega) 3)
  have hcb2 : cb B 500 1 ≤ cb BF 500 3 := by
    have h1 : cb B 500 1 ≤ cb BF 500 1 := by
      unfold cb; exact Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left (by omega) 1)
    exact Nat.le_trans h1 (cb_d (by omega))
  have hcb3 : cb BF 600 2 ≤ cb BF 600 3 := cb_d (by omega)
  unfold stepCost cb at *; have := one_le_pw BF 3; omega

/-- Active-mode step: when `ρ rTPass = 0`, `tableauStepBody` executes one exact step of
    `tableauElimLoop`. -/
theorem tableauStepBody_active_spec {n : Nat} (c : QuantumCircuit n) (B BF F0 k : Nat)
    (log : Nat → GateLog) (ρ : Regs NR) (pos : Nat) (A : Arrs)
    (hB : n + 2 * c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B)
    (hBBF : 2 * B + 2 ≤ BF)
    (hBF : F0 + 4 * (k + 3) * (2 * (n + c.ancillas) + 1) + 10 ≤ BF)
    (hk : k < c.gates.length)
    (hValid : ValidLog c.gates log k) (hLog : LogInv k log A) (hFresh : FreshFrom F0 A)
    (hs : StepBound B BF ρ) (hpB : pos ≤ B)
    (hm : ρ rTM = n + c.ancillas) (hSt : ρ rTStride = 2 * (n + c.ancillas) + 1)
    (hAnc : ρ rCAnc = c.ancillas) (hF : ρ rTFrame = F0)
    (hK : ρ rTK = k) (hPass : ρ rTPass = 0) :
    match c.gates[k]'hk with
    | .toffoli a b t ha hb =>
        match decideToffoliAction c.ancillas (emittedOfLog c.gates log k) a b t with
        | .drop =>
            ∃ F' ρ' A',
              F' ≤ F0 + 4 * (k + 1) * (2 * (n + c.ancillas) + 1) ∧
              AgreeExcept StepRegs ρ ρ' ∧ StepBound B BF ρ' ∧
              ρ' rTFrame = F' ∧ ρ' rTK = k + 1 ∧ ρ' rTPass = 0 ∧
              LogInv (k + 1) (updLog log k .dropped) A' ∧
              ValidLog c.gates (updLog log k .dropped) (k + 1) ∧
              FreshFrom F' A' ∧
              ArrRuns (encodeQuantumCircuit c) tableauStepBody ρ pos A
                ρ' (encodeQuantumCircuit c).length A'
                (stepCost (n + c.ancillas) c.gates.length BF) []
        | .toCnotA =>
            ∃ F' ρ' A',
              F' ≤ F0 + 4 * (k + 1) * (2 * (n + c.ancillas) + 1) ∧
              AgreeExcept StepRegs ρ ρ' ∧ StepBound B BF ρ' ∧
              ρ' rTFrame = F' ∧ ρ' rTK = k + 1 ∧ ρ' rTPass = 0 ∧
              LogInv (k + 1) (updLog log k .toCnotA) A' ∧
              ValidLog c.gates (updLog log k .toCnotA) (k + 1) ∧
              FreshFrom F' A' ∧
              ArrRuns (encodeQuantumCircuit c) tableauStepBody ρ pos A
                ρ' (encodeQuantumCircuit c).length A'
                (stepCost (n + c.ancillas) c.gates.length BF)
                (encodeQuantumGate (.cnot a t ha))
        | .toCnotB =>
            ∃ F' ρ' A',
              F' ≤ F0 + 4 * (k + 1) * (2 * (n + c.ancillas) + 1) ∧
              AgreeExcept StepRegs ρ ρ' ∧ StepBound B BF ρ' ∧
              ρ' rTFrame = F' ∧ ρ' rTK = k + 1 ∧ ρ' rTPass = 0 ∧
              LogInv (k + 1) (updLog log k .toCnotB) A' ∧
              ValidLog c.gates (updLog log k .toCnotB) (k + 1) ∧
              FreshFrom F' A' ∧
              ArrRuns (encodeQuantumCircuit c) tableauStepBody ρ pos A
                ρ' (encodeQuantumCircuit c).length A'
                (stepCost (n + c.ancillas) c.gates.length BF)
                (encodeQuantumGate (.cnot b t hb))
        | .keep =>
            ∃ ρ' A',
              AgreeExcept StepRegs ρ ρ' ∧ StepBound B BF ρ' ∧
              ρ' rTK = k + 1 ∧ ρ' rTPass ≠ 0 ∧
              ArrRuns (encodeQuantumCircuit c) tableauStepBody ρ pos A
                ρ' (encodeQuantumCircuit c).length A'
                (stepCost (n + c.ancillas) c.gates.length BF)
                (encodeQuantumGate (.toffoli a b t ha hb))
    | g =>
        ∃ ρ',
          AgreeExcept StepRegs ρ ρ' ∧ StepBound B BF ρ' ∧
          ρ' rTFrame = F0 ∧ ρ' rTK = k + 1 ∧ ρ' rTPass = 0 ∧
          LogInv (k + 1) (updLog log k .orig) A ∧
          ValidLog c.gates (updLog log k .orig) (k + 1) ∧
          ArrRuns (encodeQuantumCircuit c) tableauStepBody ρ pos A
            ρ' (encodeQuantumCircuit c).length A
            (stepCost (n + c.ancillas) c.gates.length BF)
            (encodeQuantumGate g) := by
  let ρ0 := setR ρ rCIdx (ρ rTK)
  have rSetIdx : ArrRuns (encodeQuantumCircuit c) (.base (setE rCIdx (.reg rTK))) ρ pos A ρ0 pos A (cb BF 600 2) [] :=
    setE_reg_arr BF rCIdx rTK (by decide) (by decide) ρ pos A hs.1.1.1
      (by omega) (by have := hs.1.2.2.2.2.2.2.2.1; omega)
  have hs0 : StepBound B BF ρ0 := setCIdx_stepBound hs (ρ rTK) (by omega)
  have hCIdx0 : ρ0 rCIdx = k := by simp [ρ0, hK]
  have hF_exec := fetchGateStmt_spec c B ρ0 pos hs0.1.1.1
    hs0.1.2.1 hs0.1.2.2.1 hs0.1.2.2.2.1 hs0.1.2.2.2.2.1 hs0.1.2.2.2.2.2.1 hs0.1.2.2.2.2.2.2.1
    (by rw [hCIdx0]; exact hk) hpB
    hs0.1.2.2.2.2.2.2.2.2.1 hs0.1.2.2.2.2.2.2.2.2.2.1
    hs0.1.2.2.2.2.2.2.2.2.2.2.1 hs0.1.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  let g := c.gates[k]'hk
  let ρ1 := setR (setR (setR (setR ρ0 rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g)
  have hF' : ArrRuns (encodeQuantumCircuit c) (.base fetchGateStmt) ρ0 pos A
      ρ1 (encodeQuantumCircuit c).length A (cb B 6000 3) [] := by
    simpa [ρ1, g, hCIdx0] using ArrRuns.of_base A hF_exec
  have hgK : gateKind g ≤ B := by cases g <;> simp [gateKind] <;> omega
  have hg1 : gateW1 g ≤ B := by cases g <;> simp [gateW1] <;> omega
  have hg2 : gateW2 g ≤ B := by cases g <;> simp [gateW2] <;> omega
  have hgT : gateWT g ≤ B := by cases g <;> simp [gateWT] <;> omega
  have hs1 : StepBound B BF ρ1 := setGateRegs_stepBound hs0 _ _ _ _ hgK hg1 hg2 hgT
  have hAg01 : AgreeExcept StepRegs ρ ρ1 :=
    agreeExcept_trans (agreeExcept_setR (by decide) _)
      (agreeExcept_trans (agreeExcept_setR (by decide) _)
        (agreeExcept_trans (agreeExcept_setR (by decide) _)
          (agreeExcept_trans (agreeExcept_setR (by decide) _) (agreeExcept_setR (by decide) _))))
  let ρ2 := setR ρ1 rIdxA 2
  have rSet2 : ArrRuns (encodeQuantumCircuit c) (.base (setE rIdxA (.const 2))) ρ1
      (encodeQuantumCircuit c).length A ρ2 (encodeQuantumCircuit c).length A (cb BF 600 2) [] :=
    setE_arr BF rIdxA (by decide) (.const 2) ⟨fun _ h => by simp [Ex.regs] at h, by simp [Ex.need]⟩
      ρ1 (encodeQuantumCircuit c).length A hs1.1.1.1 (by simp [Ex.AllLe]; omega)
      (hs1.1.1.2.2.2 rIdxA (by decide)) 2 rfl ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb2 : ConjBound BF ρ2 := conjBound_setR hs1.1.1 (by decide) (by omega)
  have hAg12 : AgreeExcept [rIdxA] ρ1 ρ2 := agreeExcept_setR (by simp) _
  have hq2 : QueryBound B BF ρ2 :=
    queryBound_of_conj hs1.1 (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg12) hb2
  have hs2 : StepBound B BF ρ2 :=
    stepBound_of_query hs1 (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg12) hq2
  have hAg02 : AgreeExcept StepRegs ρ ρ2 :=
    agreeExcept_trans hAg01 (agreeExcept_mono (by intro r hr; simp at hr; subst hr; decide) hAg12)
  have hPass1 : ρ1 rTPass = 0 := by simp [ρ1, ρ0, setR, Fin.ext_iff, hPass]
  have hKnd2 : ρ2 rCKnd = gateKind g := by simp [ρ2, ρ1, setR, Fin.ext_iff]
  have hIdxA2 : ρ2 rIdxA = 2 := by simp [ρ2]
  have hcbB2000 : cb B 6000 3 ≤ cb BF 6000 3 := by
    unfold cb; exact Nat.mul_le_mul_left 6000 (Nat.pow_le_pow_left (by omega) 3)
  have hcbB500 : cb B 500 1 ≤ cb BF 500 3 := by
    have h1 : cb B 500 1 ≤ cb BF 500 1 := by
      unfold cb; exact Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left (by omega) 1)
    exact Nat.le_trans h1 (cb_d (by omega))
  have hcbB600 : cb B 600 2 ≤ cb BF 600 2 := by
    unfold cb; exact Nat.mul_le_mul_left 600 (Nat.pow_le_pow_left (by omega) 2)
  have hcb2to3 : ∀ c', cb BF c' 2 ≤ cb BF c' 3 := fun _ => cb_d (by omega)
  cases hg_eq : c.gates[k]'hk with
  | toffoli a b t ha hb =>
    have hg_def : g = .toffoli a b t ha hb := hg_eq
    have hKndEq : ρ2 rCKnd = ρ2 rIdxA := by rw [hKnd2, hIdxA2, hg_def]; rfl
    let ρ2a := setR ρ2 rTA (ρ2 rCW1)
    let ρ2b := setR ρ2a rTB (ρ2a rCW2)
    let ρ2c := setR ρ2b rTT (ρ2b rCWT)
    have hW1 : ρ2 rCW1 = a.val := by simp [ρ2, ρ1, setR, Fin.ext_iff, hg_def, gateW1]
    have hW2 : ρ2 rCW2 = b.val := by simp [ρ2, ρ1, setR, Fin.ext_iff, hg_def, gateW2]
    have hWT : ρ2 rCWT = t.val := by simp [ρ2, ρ1, setR, Fin.ext_iff, hg_def, gateWT]
    have rSaveA : ArrRuns (encodeQuantumCircuit c) (.base (setE rTA (.reg rCW1))) ρ2
        (encodeQuantumCircuit c).length A ρ2a (encodeQuantumCircuit c).length A (cb BF 600 2) [] :=
      setE_reg_arr BF rTA rCW1 (by decide) (by decide) ρ2 _ A hs2.1.1.1
        (by rw [hW1]; have := a.isLt; omega) (by have := hs2.2.2.2.2.2.2.1; omega)
    have hq2a : QueryBound B BF ρ2a :=
      queryBound_setOutside rTA _ (by decide) (by decide) (by decide) (by decide) (by decide) hs2.1
    have rSaveB : ArrRuns (encodeQuantumCircuit c) (.base (setE rTB (.reg rCW2))) ρ2a
        (encodeQuantumCircuit c).length A ρ2b (encodeQuantumCircuit c).length A (cb BF 600 2) [] :=
      setE_reg_arr BF rTB rCW2 (by decide) (by decide) ρ2a _ A hq2a.1.1
        (by simp [ρ2a, setR, Fin.ext_iff, hW2]; have := b.isLt; omega)
        (by simp [ρ2a, setR, Fin.ext_iff]; have := hs2.2.2.2.2.2.2.2.1; omega)
    have hq2b : QueryBound B BF ρ2b :=
      queryBound_setOutside rTB _ (by decide) (by decide) (by decide) (by decide) (by decide) hq2a
    have rSaveT : ArrRuns (encodeQuantumCircuit c) (.base (setE rTT (.reg rCWT))) ρ2b
        (encodeQuantumCircuit c).length A ρ2c (encodeQuantumCircuit c).length A (cb BF 600 2) [] :=
      setE_reg_arr BF rTT rCWT (by decide) (by decide) ρ2b _ A hq2b.1.1
        (by simp [ρ2b, ρ2a, setR, Fin.ext_iff, hWT]; have := t.isLt; omega)
        (by simp [ρ2b, ρ2a, setR, Fin.ext_iff]; have := hs2.2.2.2.2.2.2.2.2; omega)
    have hq2c : QueryBound B BF ρ2c :=
      queryBound_setOutside rTT _ (by decide) (by decide) (by decide) (by decide) (by decide) hq2b
    have hA2c : ρ2c rTA = a.val := by simp [ρ2c, ρ2b, ρ2a, setR, Fin.ext_iff, hW1]
    have hB2c : ρ2c rTB = b.val := by simp [ρ2c, ρ2b, ρ2a, setR, Fin.ext_iff, hW2]
    have hT2c : ρ2c rTT = t.val := by simp [ρ2c, ρ2b, ρ2a, setR, Fin.ext_iff, hWT]
    have hAg2_2c : AgreeExcept [rTA, rTB, rTT] ρ2 ρ2c :=
      agreeExcept_trans (agreeExcept_setR (by simp) _)
        (agreeExcept_trans (agreeExcept_setR (by simp) _) (agreeExcept_setR (by simp) _))
    obtain ⟨F4, ρ4, A4, hF4le, hAg4, hq4, hActB4, hZaB4, hZbB4, hZZB4, hXtB4, hF4, hAct4, hA40, hFr4, rDec⟩ :=
      decideToffoliStmt_spec c B BF F0 k log a b t ρ2c (encodeQuantumCircuit c).length A
        hB hBBF hBF (by omega) hValid hLog hq2c (by omega)
        (by rw [hAg2_2c rTAct (by decide)]; exact hs2.2.1)
        (by rw [hAg2_2c rQZa (by decide)]; exact hs2.2.2.1)
        (by rw [hAg2_2c rQZb (by decide)]; exact hs2.2.2.2.1)
        (by rw [hAg2_2c rQZZ (by decide)]; exact hs2.2.2.2.2.1)
        (by rw [hAg2_2c rQXt (by decide)]; exact hs2.2.2.2.2.2.1)
        (by rw [hAg2_2c rTM (by decide), hAg02 rTM (by decide)]; exact hm)
        (by rw [hAg2_2c rTStride (by decide), hAg02 rTStride (by decide)]; exact hSt)
        (by rw [hAg2_2c rCAnc (by decide), hAg02 rCAnc (by decide)]; exact hAnc)
        (by rw [hAg2_2c rTFrame (by decide)]; simp [ρ2, ρ1, ρ0, setR, Fin.ext_iff, hF])
        (by rw [hAg2_2c rTK (by decide)]; simp [ρ2, ρ1, ρ0, setR, Fin.ext_iff, hK])
        hA2c hB2c hT2c hFresh
    have hp4 : (if k = 0 then (encodeQuantumCircuit c).length else (encodeQuantumCircuit c).length) =
        (encodeQuantumCircuit c).length := by split <;> rfl
    rw [hp4] at rDec
    have hs4 : StepBound B BF ρ4 :=
      ⟨hq4, hActB4, hZaB4, hZbB4, hZZB4, hXtB4,
       by rw [hAg4 rTA (by decide), hA2c]; have := a.isLt; omega,
       by rw [hAg4 rTB (by decide), hB2c]; have := b.isLt; omega,
       by rw [hAg4 rTT (by decide), hT2c]; have := t.isLt; omega⟩
    have hLog4 : LogInv k log A4 :=
      ⟨fun j hj => by rw [hA40, hA40]; exact hLog.1 j hj, fun idx hi => by rw [hA40]; exact hLog.2 idx hi⟩
    obtain ⟨ρ5, A5, hAg5, hs5, hFr5, hActBranch⟩ :=
      tableauToffoliActStmt_spec (w := encodeQuantumCircuit c) B BF F4 k c.gates log
        a b t ha hb hk hg_eq (decideToffoliAction c.ancillas (emittedOfLog c.gates log k) a b t)
        ρ4 (encodeQuantumCircuit c).length A4 (by omega) hBBF hs4
        (by rw [hAg4 rTK (by decide), hAg2_2c rTK (by decide)]; simp [ρ2, ρ1, ρ0, setR, Fin.ext_iff, hK])
        (by rw [hAg4 rTPass (by decide), hAg2_2c rTPass (by decide)]; simp [ρ2, ρ1, ρ0, setR, Fin.ext_iff, hPass])
        (by rw [hAg4 rTA (by decide), hA2c]) (by rw [hAg4 rTB (by decide), hB2c])
        (by rw [hAg4 rTT (by decide), hT2c]) hAct4 hLog4 hValid hFr4
    let ρ6 := setR ρ5 rTK (ρ5 rTK + 1)
    have rInc : ArrRuns (encodeQuantumCircuit c) (.base (.inc rTK)) ρ5
        (encodeQuantumCircuit c).length A5 ρ6 (encodeQuantumCircuit c).length A5 1 [] :=
      ⟨1, Nat.le_refl _, ArrExec.base (Exec.inc rTK ρ5 _)⟩
    have hs6 : StepBound B BF ρ6 := incTK_stepBound hs5
    have hK5 : ρ5 rTK = k := by
      rw [hAg5 rTK (by decide), hAg4 rTK (by decide), hAg2_2c rTK (by decide)]
      simp [ρ2, ρ1, ρ0, setR, Fin.ext_iff, hK]
    have hF5 : ρ5 rTFrame = F4 := by rw [hAg5 rTFrame (by decide), hF4]
    have hAg06 : AgreeExcept StepRegs ρ ρ6 :=
      agreeExcept_trans hAg02
        (agreeExcept_trans (agreeExcept_mono (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide) hAg2_2c)
          (agreeExcept_trans (agreeExcept_mono (by intro r hr; simp [StepRegs, hr]) hAg4)
            (agreeExcept_trans (agreeExcept_mono (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide) hAg5)
              (agreeExcept_setR (by decide) _))))
    have hCostBound :
        cb BF 600 2 + (cb B 6000 3 + ((cb BF 600 2 + (cb BF 250 2 +
          (cb BF 600 2 + (cb BF 600 2 + (cb BF 600 2 +
            ((4 * ((k + 2) * ((n + c.ancillas + 4) * cb BF 6000 3 + 10) + cb B 600 2 + cb BF 4000 2) + cb BF 8000 2) +
              cb BF 2000 2)))) + 12) + 15) + 1)) ≤ stepCost (n + c.ancillas) c.gates.length BF := by
      have hkG : (k + 2) * ((n + c.ancillas + 4) * cb BF 6000 3 + 10) ≤
          (c.gates.length + 2) * ((n + c.ancillas + 4) * cb BF 6000 3 + 10) :=
        Nat.mul_le_mul_right _ (by omega)
      have h1 := hcb2to3 600; have h2 := hcb2to3 250; have h3 := hcb2to3 8000; have h4 := hcb2to3 2000
      unfold stepCost cb at *; have := one_le_pw BF 3; omega
    dsimp only
    generalize hact : decideToffoliAction c.ancillas (emittedOfLog c.gates log k) a b t = act at hAct4 hActBranch
    cases act with
    | drop =>
      obtain ⟨hPass5, hLog5, hVal5, rAct⟩ := hActBranch
      have rHandle : ArrRuns (encodeQuantumCircuit c) tableauHandleToffoli ρ2 (encodeQuantumCircuit c).length A ρ5 (encodeQuantumCircuit c).length A5 _ [] :=
        ArrRuns.out' (rSaveA.seq (rSaveB.seq (rSaveT.seq (rDec.seq rAct)))) (by simp)
      have rEq := ifEqArr_spec BF _ rCKnd rIdxA (by decide) (by decide) tableauHandleToffoli (.base emitFetchedGateClean)
        ρ2 ρ5 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length A A5 []
        hs2.1.1.1 (by have := hs2.1.2.2.2.2.2.2.2.2.1; omega) (by rw [hIdxA2]; omega)
        hs2.1.1.2.1 hs2.1.1.2.2.1 hs5.1.1.2.1 hs5.1.1.2.2.1 (by simp [hKndEq]; exact rHandle)
      have rActBr : ArrRuns (encodeQuantumCircuit c) tableauActiveBranch ρ1 (encodeQuantumCircuit c).length A ρ5 (encodeQuantumCircuit c).length A5 _ [] :=
        ArrRuns.out' (rSet2.seq rEq) (by simp)
      have rIfPass := ifZArr_spec _ rTPass tableauActiveBranch (.base emitFetchedGateClean) ρ1 ρ5 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length
        A A5 [] hs1.1.1.2.1 hs1.1.1.2.2.1 hs5.1.1.2.1 hs5.1.1.2.2.1 (by simp [hPass1]; exact rActBr)
      refine ⟨F4, ρ6, A5, hF4le, hAg06, hs6, by simp [ρ6, setR, Fin.ext_iff, hF5],
        by simp [ρ6, hK5], by simp [ρ6, setR, Fin.ext_iff, hPass5], hLog5, hVal5, hFr5, ?_⟩
      exact ArrRuns.out' ((rSetIdx.seq (hF'.seq (rIfPass.seq rInc))).mono hCostBound) (by simp)
    | toCnotA =>
      obtain ⟨hPass5, hLog5, hVal5, rAct⟩ := hActBranch
      have rHandle : ArrRuns (encodeQuantumCircuit c) tableauHandleToffoli ρ2 (encodeQuantumCircuit c).length A ρ5 (encodeQuantumCircuit c).length A5 _ (encodeQuantumGate (.cnot a t ha)) :=
        ArrRuns.out' (rSaveA.seq (rSaveB.seq (rSaveT.seq (rDec.seq rAct)))) (by simp)
      have rEq := ifEqArr_spec BF _ rCKnd rIdxA (by decide) (by decide) tableauHandleToffoli (.base emitFetchedGateClean)
        ρ2 ρ5 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length A A5 (encodeQuantumGate (.cnot a t ha))
        hs2.1.1.1 (by have := hs2.1.2.2.2.2.2.2.2.2.1; omega) (by rw [hIdxA2]; omega)
        hs2.1.1.2.1 hs2.1.1.2.2.1 hs5.1.1.2.1 hs5.1.1.2.2.1 (by simp [hKndEq]; exact rHandle)
      have rActBr : ArrRuns (encodeQuantumCircuit c) tableauActiveBranch ρ1 (encodeQuantumCircuit c).length A ρ5 (encodeQuantumCircuit c).length A5 _ (encodeQuantumGate (.cnot a t ha)) :=
        ArrRuns.out' (rSet2.seq rEq) (by simp)
      have rIfPass := ifZArr_spec _ rTPass tableauActiveBranch (.base emitFetchedGateClean) ρ1 ρ5 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length
        A A5 (encodeQuantumGate (.cnot a t ha)) hs1.1.1.2.1 hs1.1.1.2.2.1 hs5.1.1.2.1 hs5.1.1.2.2.1 (by simp [hPass1]; exact rActBr)
      refine ⟨F4, ρ6, A5, hF4le, hAg06, hs6, by simp [ρ6, setR, Fin.ext_iff, hF5],
        by simp [ρ6, hK5], by simp [ρ6, setR, Fin.ext_iff, hPass5], hLog5, hVal5, hFr5, ?_⟩
      exact ArrRuns.out' ((rSetIdx.seq (hF'.seq (rIfPass.seq rInc))).mono hCostBound) (by simp)
    | toCnotB =>
      obtain ⟨hPass5, hLog5, hVal5, rAct⟩ := hActBranch
      have rHandle : ArrRuns (encodeQuantumCircuit c) tableauHandleToffoli ρ2 (encodeQuantumCircuit c).length A ρ5 (encodeQuantumCircuit c).length A5 _ (encodeQuantumGate (.cnot b t hb)) :=
        ArrRuns.out' (rSaveA.seq (rSaveB.seq (rSaveT.seq (rDec.seq rAct)))) (by simp)
      have rEq := ifEqArr_spec BF _ rCKnd rIdxA (by decide) (by decide) tableauHandleToffoli (.base emitFetchedGateClean)
        ρ2 ρ5 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length A A5 (encodeQuantumGate (.cnot b t hb))
        hs2.1.1.1 (by have := hs2.1.2.2.2.2.2.2.2.2.1; omega) (by rw [hIdxA2]; omega)
        hs2.1.1.2.1 hs2.1.1.2.2.1 hs5.1.1.2.1 hs5.1.1.2.2.1 (by simp [hKndEq]; exact rHandle)
      have rActBr : ArrRuns (encodeQuantumCircuit c) tableauActiveBranch ρ1 (encodeQuantumCircuit c).length A ρ5 (encodeQuantumCircuit c).length A5 _ (encodeQuantumGate (.cnot b t hb)) :=
        ArrRuns.out' (rSet2.seq rEq) (by simp)
      have rIfPass := ifZArr_spec _ rTPass tableauActiveBranch (.base emitFetchedGateClean) ρ1 ρ5 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length
        A A5 (encodeQuantumGate (.cnot b t hb)) hs1.1.1.2.1 hs1.1.1.2.2.1 hs5.1.1.2.1 hs5.1.1.2.2.1 (by simp [hPass1]; exact rActBr)
      refine ⟨F4, ρ6, A5, hF4le, hAg06, hs6, by simp [ρ6, setR, Fin.ext_iff, hF5],
        by simp [ρ6, hK5], by simp [ρ6, setR, Fin.ext_iff, hPass5], hLog5, hVal5, hFr5, ?_⟩
      exact ArrRuns.out' ((rSetIdx.seq (hF'.seq (rIfPass.seq rInc))).mono hCostBound) (by simp)
    | keep =>
      obtain ⟨hPass5, rAct⟩ := hActBranch
      have rHandle : ArrRuns (encodeQuantumCircuit c) tableauHandleToffoli ρ2 (encodeQuantumCircuit c).length A ρ5 (encodeQuantumCircuit c).length A5 _ (encodeQuantumGate (.toffoli a b t ha hb)) :=
        ArrRuns.out' (rSaveA.seq (rSaveB.seq (rSaveT.seq (rDec.seq rAct)))) (by simp)
      have rEq := ifEqArr_spec BF _ rCKnd rIdxA (by decide) (by decide) tableauHandleToffoli (.base emitFetchedGateClean)
        ρ2 ρ5 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length A A5 (encodeQuantumGate (.toffoli a b t ha hb))
        hs2.1.1.1 (by have := hs2.1.2.2.2.2.2.2.2.2.1; omega) (by rw [hIdxA2]; omega)
        hs2.1.1.2.1 hs2.1.1.2.2.1 hs5.1.1.2.1 hs5.1.1.2.2.1 (by simp [hKndEq]; exact rHandle)
      have rActBr : ArrRuns (encodeQuantumCircuit c) tableauActiveBranch ρ1 (encodeQuantumCircuit c).length A ρ5 (encodeQuantumCircuit c).length A5 _ (encodeQuantumGate (.toffoli a b t ha hb)) :=
        ArrRuns.out' (rSet2.seq rEq) (by simp)
      have rIfPass := ifZArr_spec _ rTPass tableauActiveBranch (.base emitFetchedGateClean) ρ1 ρ5 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length
        A A5 (encodeQuantumGate (.toffoli a b t ha hb)) hs1.1.1.2.1 hs1.1.1.2.2.1 hs5.1.1.2.1 hs5.1.1.2.2.1 (by simp [hPass1]; exact rActBr)
      refine ⟨ρ6, A5, hAg06, hs6, by simp [ρ6, hK5], by simp [ρ6, setR, Fin.ext_iff, hPass5], ?_⟩
      exact ArrRuns.out' ((rSetIdx.seq (hF'.seq (rIfPass.seq rInc))).mono hCostBound) (by simp)
  | x t =>
    have hg_def : g = .x t := hg_eq
    have hKndNe : ρ2 rCKnd ≠ ρ2 rIdxA := by rw [hKnd2, hIdxA2, hg_def]; simp [gateKind]
    have rEmit : ArrRuns (encodeQuantumCircuit c) (.base emitFetchedGateClean) ρ2
        (encodeQuantumCircuit c).length A ρ2 (encodeQuantumCircuit c).length A (cb B 500 1)
        (encodeQuantumGate (.x t)) := by
      have h := emitFetchedGateClean_spec (w := encodeQuantumCircuit c) B (.x t) ρ2
        (encodeQuantumCircuit c).length hs2.1.1.1
        (by rw [hKnd2, hg_def]) (by simp [ρ2, ρ1, setR, Fin.ext_iff, hg_def])
        (by simp [ρ2, ρ1, setR, Fin.ext_iff, hg_def]) (by simp [ρ2, ρ1, setR, Fin.ext_iff, hg_def]) (by omega)
      let ⟨c', hc', he'⟩ := h; exact ⟨c', hc', ArrExec.base he'⟩
    have rEq := ifEqArr_spec BF (cb B 500 1) rCKnd rIdxA (by decide) (by decide) tableauHandleToffoli (.base emitFetchedGateClean)
      ρ2 ρ2 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length A A (encodeQuantumGate (.x t))
      hs2.1.1.1 (by have := hs2.1.2.2.2.2.2.2.2.2.1; omega) (by rw [hIdxA2]; omega)
      hs2.1.1.2.1 hs2.1.1.2.2.1 hs2.1.1.2.1 hs2.1.1.2.2.1 (by simp [hKndNe]; exact rEmit)
    have rActBr : ArrRuns (encodeQuantumCircuit c) tableauActiveBranch ρ1 (encodeQuantumCircuit c).length A ρ2 (encodeQuantumCircuit c).length A _ (encodeQuantumGate (.x t)) :=
      ArrRuns.out' (rSet2.seq rEq) (by simp)
    have rIfPass := ifZArr_spec _ rTPass tableauActiveBranch (.base emitFetchedGateClean) ρ1 ρ2 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length
      A A (encodeQuantumGate (.x t)) hs1.1.1.2.1 hs1.1.1.2.2.1 hs2.1.1.2.1 hs2.1.1.2.2.1 (by simp [hPass1]; exact rActBr)
    let ρ3 := setR ρ2 rTK (ρ2 rTK + 1)
    have rInc : ArrRuns (encodeQuantumCircuit c) (.base (.inc rTK)) ρ2
        (encodeQuantumCircuit c).length A ρ3 (encodeQuantumCircuit c).length A 1 [] :=
      ⟨1, Nat.le_refl _, ArrExec.base (Exec.inc rTK ρ2 _)⟩
    have hK2 : ρ2 rTK = k := by simp [ρ2, ρ1, ρ0, setR, Fin.ext_iff, hK]
    refine ⟨ρ3, agreeExcept_trans hAg02 (agreeExcept_setR (by decide) _), incTK_stepBound hs2,
      by simp [ρ3, ρ2, ρ1, ρ0, setR, Fin.ext_iff, hF], by simp [ρ3, hK2],
      by simp [ρ3, ρ2, ρ1, ρ0, setR, Fin.ext_iff, hPass],
      logInv_orig_succ hLog, validLog_succ hValid .orig (fun _ => by rw [hg_eq]; trivial), ?_⟩
    refine ArrRuns.out' ((rSetIdx.seq (hF'.seq (rIfPass.seq rInc))).mono ?_) (by simp)
    have h1 := hcb2to3 600; have h2 := hcb2to3 250
    unfold stepCost cb at *; have := one_le_pw BF 3; omega
  | h t =>
    have hg_def : g = .h t := hg_eq
    have hKndNe : ρ2 rCKnd ≠ ρ2 rIdxA := by rw [hKnd2, hIdxA2, hg_def]; simp [gateKind]
    have rEmit : ArrRuns (encodeQuantumCircuit c) (.base emitFetchedGateClean) ρ2
        (encodeQuantumCircuit c).length A ρ2 (encodeQuantumCircuit c).length A (cb B 500 1)
        (encodeQuantumGate (.h t)) := by
      have h := emitFetchedGateClean_spec (w := encodeQuantumCircuit c) B (.h t) ρ2
        (encodeQuantumCircuit c).length hs2.1.1.1
        (by rw [hKnd2, hg_def]) (by simp [ρ2, ρ1, setR, Fin.ext_iff, hg_def])
        (by simp [ρ2, ρ1, setR, Fin.ext_iff, hg_def]) (by simp [ρ2, ρ1, setR, Fin.ext_iff, hg_def]) (by omega)
      let ⟨c', hc', he'⟩ := h; exact ⟨c', hc', ArrExec.base he'⟩
    have rEq := ifEqArr_spec BF (cb B 500 1) rCKnd rIdxA (by decide) (by decide) tableauHandleToffoli (.base emitFetchedGateClean)
      ρ2 ρ2 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length A A (encodeQuantumGate (.h t))
      hs2.1.1.1 (by have := hs2.1.2.2.2.2.2.2.2.2.1; omega) (by rw [hIdxA2]; omega)
      hs2.1.1.2.1 hs2.1.1.2.2.1 hs2.1.1.2.1 hs2.1.1.2.2.1 (by simp [hKndNe]; exact rEmit)
    have rActBr : ArrRuns (encodeQuantumCircuit c) tableauActiveBranch ρ1 (encodeQuantumCircuit c).length A ρ2 (encodeQuantumCircuit c).length A _ (encodeQuantumGate (.h t)) :=
      ArrRuns.out' (rSet2.seq rEq) (by simp)
    have rIfPass := ifZArr_spec _ rTPass tableauActiveBranch (.base emitFetchedGateClean) ρ1 ρ2 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length
      A A (encodeQuantumGate (.h t)) hs1.1.1.2.1 hs1.1.1.2.2.1 hs2.1.1.2.1 hs2.1.1.2.2.1 (by simp [hPass1]; exact rActBr)
    let ρ3 := setR ρ2 rTK (ρ2 rTK + 1)
    have rInc : ArrRuns (encodeQuantumCircuit c) (.base (.inc rTK)) ρ2
        (encodeQuantumCircuit c).length A ρ3 (encodeQuantumCircuit c).length A 1 [] :=
      ⟨1, Nat.le_refl _, ArrExec.base (Exec.inc rTK ρ2 _)⟩
    have hK2 : ρ2 rTK = k := by simp [ρ2, ρ1, ρ0, setR, Fin.ext_iff, hK]
    refine ⟨ρ3, agreeExcept_trans hAg02 (agreeExcept_setR (by decide) _), incTK_stepBound hs2,
      by simp [ρ3, ρ2, ρ1, ρ0, setR, Fin.ext_iff, hF], by simp [ρ3, hK2],
      by simp [ρ3, ρ2, ρ1, ρ0, setR, Fin.ext_iff, hPass],
      logInv_orig_succ hLog, validLog_succ hValid .orig (fun _ => by rw [hg_eq]; trivial), ?_⟩
    refine ArrRuns.out' ((rSetIdx.seq (hF'.seq (rIfPass.seq rInc))).mono ?_) (by simp)
    have h1 := hcb2to3 600; have h2 := hcb2to3 250
    unfold stepCost cb at *; have := one_le_pw BF 3; omega
  | cnot a t h =>
    have hg_def : g = .cnot a t h := hg_eq
    have hKndNe : ρ2 rCKnd ≠ ρ2 rIdxA := by rw [hKnd2, hIdxA2, hg_def]; simp [gateKind]
    have rEmit : ArrRuns (encodeQuantumCircuit c) (.base emitFetchedGateClean) ρ2
        (encodeQuantumCircuit c).length A ρ2 (encodeQuantumCircuit c).length A (cb B 500 1)
        (encodeQuantumGate (.cnot a t h)) := by
      have h := emitFetchedGateClean_spec (w := encodeQuantumCircuit c) B (.cnot a t h) ρ2
        (encodeQuantumCircuit c).length hs2.1.1.1
        (by rw [hKnd2, hg_def]) (by simp [ρ2, ρ1, setR, Fin.ext_iff, hg_def])
        (by simp [ρ2, ρ1, setR, Fin.ext_iff, hg_def]) (by simp [ρ2, ρ1, setR, Fin.ext_iff, hg_def]) (by omega)
      let ⟨c', hc', he'⟩ := h; exact ⟨c', hc', ArrExec.base he'⟩
    have rEq := ifEqArr_spec BF (cb B 500 1) rCKnd rIdxA (by decide) (by decide) tableauHandleToffoli (.base emitFetchedGateClean)
      ρ2 ρ2 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length A A (encodeQuantumGate (.cnot a t h))
      hs2.1.1.1 (by have := hs2.1.2.2.2.2.2.2.2.2.1; omega) (by rw [hIdxA2]; omega)
      hs2.1.1.2.1 hs2.1.1.2.2.1 hs2.1.1.2.1 hs2.1.1.2.2.1 (by simp [hKndNe]; exact rEmit)
    have rActBr : ArrRuns (encodeQuantumCircuit c) tableauActiveBranch ρ1 (encodeQuantumCircuit c).length A ρ2 (encodeQuantumCircuit c).length A _ (encodeQuantumGate (.cnot a t h)) :=
      ArrRuns.out' (rSet2.seq rEq) (by simp)
    have rIfPass := ifZArr_spec _ rTPass tableauActiveBranch (.base emitFetchedGateClean) ρ1 ρ2 (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length
      A A (encodeQuantumGate (.cnot a t h)) hs1.1.1.2.1 hs1.1.1.2.2.1 hs2.1.1.2.1 hs2.1.1.2.2.1 (by simp [hPass1]; exact rActBr)
    let ρ3 := setR ρ2 rTK (ρ2 rTK + 1)
    have rInc : ArrRuns (encodeQuantumCircuit c) (.base (.inc rTK)) ρ2
        (encodeQuantumCircuit c).length A ρ3 (encodeQuantumCircuit c).length A 1 [] :=
      ⟨1, Nat.le_refl _, ArrExec.base (Exec.inc rTK ρ2 _)⟩
    have hK2 : ρ2 rTK = k := by simp [ρ2, ρ1, ρ0, setR, Fin.ext_iff, hK]
    refine ⟨ρ3, agreeExcept_trans hAg02 (agreeExcept_setR (by decide) _), incTK_stepBound hs2,
      by simp [ρ3, ρ2, ρ1, ρ0, setR, Fin.ext_iff, hF], by simp [ρ3, hK2],
      by simp [ρ3, ρ2, ρ1, ρ0, setR, Fin.ext_iff, hPass],
      logInv_orig_succ hLog, validLog_succ hValid .orig (fun _ => by rw [hg_eq]; trivial), ?_⟩
    refine ArrRuns.out' ((rSetIdx.seq (hF'.seq (rIfPass.seq rInc))).mono ?_) (by simp)
    have h1 := hcb2to3 600; have h2 := hcb2to3 250
    unfold stepCost cb at *; have := one_le_pw BF 3; omega

private theorem list_drop_eq_cons {α : Type _} (l : List α) (k : Nat) (hk : k < l.length) :
    l.drop k = l[k]'hk :: l.drop (k + 1) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih k' (by simpa using hk)

private theorem dec_rCL_stepBound {B BF : Nat} {ρ : Regs NR}
    (hs : StepBound B BF ρ) :
    StepBound B BF (setR ρ rCL (ρ rCL - 1)) := by
  have hq : QueryBound B BF (setR ρ rCL (ρ rCL - 1)) :=
    queryBound_setOutside rCL (ρ rCL - 1) (by decide) (by decide) (by decide) (by decide) (by decide) hs.1
  refine ⟨hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [setR, Fin.ext_iff]; exact hs.2.1
  · simp [setR, Fin.ext_iff]; exact hs.2.2.1
  · simp [setR, Fin.ext_iff]; exact hs.2.2.2.1
  · simp [setR, Fin.ext_iff]; exact hs.2.2.2.2.1
  · simp [setR, Fin.ext_iff]; exact hs.2.2.2.2.2.1
  · simp [setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.1
  · simp [setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.2.1
  · simp [setR, Fin.ext_iff]; exact hs.2.2.2.2.2.2.2.2

theorem tableauElimEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : n + 2 * c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B) :
    let BF := 8 * (B + 1) ^ 3 + 100
    ∃ ρ' p' A',
      ArrRuns (encodeQuantumCircuit c) tableauElimEmitter (regs0 NR n) (encodeQuantumCircuit c).length arrs0
        ρ' p' A' (cb BF 100000 6) (encodeQuantumCircuit (tableauElim c)) := by
  intro BF
  have hBBF : 2 * B + 2 ≤ BF := by
    have h1 : B + 1 ≤ (B + 1) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (B + 1)
    dsimp [BF]; omega
  set m := n + c.ancillas
  set G := c.gates.length
  set S := 2 * m + 1
  -- Step 1: readHdr
  have hInitClean : Clean (regs0 NR n) := regs0_clean n
  have rHdr := ArrRuns.of_base arrs0 (readHdr_spec c B rCAnc rCOut (by decide) (by decide) (by decide)
    (regs0 NR n) (encodeQuantumCircuit c).length hInitClean
    (regs0_ne_zero n rCAnc (by decide)) (regs0_ne_zero n rCOut (by decide)) (by omega) (by omega)
    (by have := c.output.isLt; omega))
  let ρ1 := setR (setR (regs0 NR n) rCAnc c.ancillas) rCOut c.output.val
  have hClean1 : Clean ρ1 := fun r hr => by
    have h1 : r ≠ rCAnc := fun h => by rw [h] at hr; exact absurd hr (by decide)
    have h2 : r ≠ rCOut := fun h => by rw [h] at hr; exact absurd hr (by decide)
    simp [ρ1, setR, h1, h2, hInitClean r hr]
  -- Step 2: emitQHeader
  have rEmitHdr := ArrRuns.of_base arrs0 (emitQHeader_spec (w := encodeQuantumCircuit c) B rCAnc rCOut
    (by decide) (by decide) ρ1 (encodeHeader c.ancillas c.output.val).length hClean1
    (by simp [ρ1, setR, Fin.ext_iff]; omega) (by simp [ρ1]; have := c.output.isLt; omega))
  have hAnc1 : ρ1 rCAnc = c.ancillas := by simp [ρ1, setR, Fin.ext_iff]
  have hOut1 : ρ1 rCOut = c.output.val := by simp [ρ1]
  rw [hAnc1, hOut1] at rEmitHdr
  -- Step 3: countGatesStmt
  have rCnt := ArrRuns.of_base arrs0 (countGatesStmt_spec c B ρ1 hClean1
    (by simp [ρ1, setR, Fin.ext_iff, regs0]) (by simp [ρ1, setR, Fin.ext_iff, regs0])
    (by simp [ρ1, setR, Fin.ext_iff, regs0]) (by simp [ρ1, setR, Fin.ext_iff, regs0])
    (by simp [ρ1, setR, Fin.ext_iff, regs0]) (by simp [ρ1, setR, Fin.ext_iff, regs0]) (by omega))
  let ρ2 := setR (setR ρ1 rCL G) rCL2 G
  have hClean2 : Clean ρ2 := fun r hr => by
    have h1 : r ≠ rCL := fun h => by rw [h] at hr; exact absurd hr (by decide)
    have h2 : r ≠ rCL2 := fun h => by rw [h] at hr; exact absurd hr (by decide)
    simp [ρ2, setR, h1, h2, hClean1 r hr]
  -- Step 4: setE rTM (rN + rCAnc)
  let eM : Ex NR := .add (.reg rN) (.reg rCAnc)
  have hN2 : ρ2 rN = n := by simp [ρ2, ρ1, setR, Fin.ext_iff, regs0]
  have hAnc2 : ρ2 rCAnc = c.ancillas := by simp [ρ2, ρ1, setR, Fin.ext_iff]
  let ρ3 := setR ρ2 rTM m
  have rSetM : ArrRuns (encodeQuantumCircuit c) (.base (setE rTM eM)) ρ2 (encodeQuantumCircuit c).length arrs0
      ρ3 (encodeQuantumCircuit c).length arrs0 (cb BF 600 2) [] :=
    setE_arr BF rTM (by decide) eM
      ⟨fun r hr => by simp [eM, Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [eM, Ex.need]⟩
      ρ2 (encodeQuantumCircuit c).length arrs0 hClean2
      (by simp [eM, Ex.AllLe, Ex.eval, hN2, hAnc2]; omega)
      (by simp [ρ2, ρ1, setR, Fin.ext_iff, regs0])
      m (by simp [eM, Ex.eval, hN2, hAnc2, m]) ⟨by simp [eM, Ex.cc], by simp [eM, Ex.dd]⟩
  have hClean3 : Clean ρ3 := fun r hr => by
    have h1 : r ≠ rTM := fun h => by rw [h] at hr; exact absurd hr (by decide)
    simp [ρ3, setR, h1, hClean2 r hr]
  -- Step 5: setE rTStride (rTM + rTM + 1)
  let eSt : Ex NR := .add (.add (.reg rTM) (.reg rTM)) (.const 1)
  have hM3 : ρ3 rTM = m := by simp [ρ3]
  let ρ4 := setR ρ3 rTStride S
  have rSetSt : ArrRuns (encodeQuantumCircuit c) (.base (setE rTStride eSt)) ρ3 (encodeQuantumCircuit c).length arrs0
      ρ4 (encodeQuantumCircuit c).length arrs0 (cb BF 600 2) [] :=
    setE_arr BF rTStride (by decide) eSt
      ⟨fun r hr => by simp [eSt, Ex.regs] at hr; subst hr; decide, by simp [eSt, Ex.need]⟩
      ρ3 (encodeQuantumCircuit c).length arrs0 hClean3
      (by simp [eSt, Ex.AllLe, Ex.eval, hM3]; omega)
      (by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0])
      S (by simp [eSt, Ex.eval, hM3, S]; omega) ⟨by simp [eSt, Ex.cc], by simp [eSt, Ex.dd]⟩
  have hClean4 : Clean ρ4 := fun r hr => by
    have h1 : r ≠ rTStride := fun h => by rw [h] at hr; exact absurd hr (by decide)
    simp [ρ4, setR, h1, hClean3 r hr]
  have hs4 : StepBound B BF ρ4 := by
    have hb4 : ConjBound BF ρ4 :=
      ⟨hClean4, by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       fun r hr => by
         simp only [ConjRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
           simp [ρ4, ρ3, ρ2, ρ1, setR, regs0, Fin.ext_iff, m, S] <;> omega⟩
    have hq4 : QueryBound B BF ρ4 :=
      ⟨hb4,
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
       by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0]⟩
    refine ⟨hq4,
      by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
      by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
      by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
      by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
      by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
      by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
      by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0],
      by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0]⟩
  -- Step 6a: Passthrough-mode loop induction
  have hPassLoop : ∀ (j k : Nat) (ρj : Regs NR) (posj : Nat) (Aj : Arrs),
      k + j = G → ρj rCL = j → ρj rTK = k → ρj rTPass ≠ 0 →
      StepBound B BF ρj → posj ≤ B →
      ∃ ρ' p',
        ArrRuns (encodeQuantumCircuit c) (.whileDec rCL tableauStepBody) ρj posj Aj
          ρ' p' Aj (j * (stepCost m G BF + 5) + 3)
          (encodeQuantumGates (c.gates.drop k)) := by
    intro j
    induction j with
    | zero =>
      intro k ρj posj Aj hkj hCL _ _ _ _
      have hdrop : c.gates.drop k = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop]
      refine ⟨ρj, posj, ⟨2, by omega, ArrExec.whileDecZ hCL⟩⟩
    | succ j' ih =>
      intro k ρj posj Aj hkj hCL hK hPass hsj hpj
      have hk : k < c.gates.length := by omega
      let ρd := setR ρj rCL j'
      have hsd : StepBound B BF ρd := by
        have h := dec_rCL_stepBound hsj; rwa [hCL, Nat.succ_sub_one] at h
      obtain ⟨ρ1', hAg1', hs1', hK1', hPass1', rStep⟩ :=
        tableauStepBody_passthrough_spec c B BF k ρd posj Aj hB hBBF hk hsd hpj
          (by simp [ρd, setR, Fin.ext_iff, hK]) (by simp [ρd, setR, Fin.ext_iff]; exact hPass)
      have hCL1' : ρ1' rCL = j' := by rw [hAg1' rCL (by decide)]; simp [ρd]
      obtain ⟨ρ2', p2', rRest⟩ :=
        ih (k + 1) ρ1' (encodeQuantumCircuit c).length Aj (by omega) hCL1' hK1' hPass1' hs1' (by omega)
      rw [list_drop_eq_cons c.gates k hk, encodeQuantumGates]
      obtain ⟨c1, hc1, he1⟩ := rStep
      obtain ⟨c2, hc2, he2⟩ := rRest
      refine ⟨ρ2', p2', ⟨2 + c1 + 1 + c2, ?_, ArrExec.whileDecS (v := j') hCL he1 he2⟩⟩
      dsimp [m, G] at hc1 hc2 ⊢; rw [Nat.succ_mul]; omega
  -- Step 6b: Active-mode loop induction
  have hActLoop : ∀ (j k F0 : Nat) (log : Nat → GateLog) (ρj : Regs NR) (posj : Nat) (Aj : Arrs),
      k + j = G → ρj rCL = j → ρj rTK = k → ρj rTPass = 0 →
      ρj rTFrame = F0 → ρj rTM = m → ρj rTStride = S → ρj rCAnc = c.ancillas →
      F0 + 4 * j * (G + 3) * S + 10 ≤ BF →
      LogInv k log Aj → ValidLog c.gates log k → FreshFrom F0 Aj →
      StepBound B BF ρj → posj ≤ B →
      ∃ ρ' p' A',
        ArrRuns (encodeQuantumCircuit c) (.whileDec rCL tableauStepBody) ρj posj Aj
          ρ' p' A' (j * (stepCost m G BF + 5) + 3)
          (encodeQuantumGates (tableauElimLoop c.ancillas (emittedOfLog c.gates log k) (c.gates.drop k))) := by
    intro j
    induction j with
    | zero =>
      intro k F0 log ρj posj Aj hkj hCL _ _ _ _ _ _ _ _ _ _ _ _
      have hdrop : c.gates.drop k = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop, tableauElimLoop]
      refine ⟨ρj, posj, Aj, ⟨2, by omega, ArrExec.whileDecZ hCL⟩⟩
    | succ j' ih =>
      intro k F0 log ρj posj Aj hkj hCL hK hPass hF hM hSt hAnc hBFj hLog hVal hFr hsj hpj
      have hk : k < c.gates.length := by omega
      let ρd := setR ρj rCL j'
      have hsd : StepBound B BF ρd := by
        have h := dec_rCL_stepBound hsj; rwa [hCL, Nat.succ_sub_one] at h
      have hBFstep : F0 + 4 * (k + 3) * S + 10 ≤ BF := by
        have h1 : k + 3 ≤ G + 3 := by omega
        have h2 : 4 * (k + 3) * S ≤ 4 * (G + 3) * S :=
          Nat.mul_le_mul_right S (Nat.mul_le_mul_left 4 h1)
        have h3 : 4 * (G + 3) * S ≤ 4 * (j' + 1) * (G + 3) * S := by
          have : 1 * (4 * (G + 3) * S) ≤ (j' + 1) * (4 * (G + 3) * S) :=
            Nat.mul_le_mul_right _ (by omega)
          have hl : 1 * (4 * (G + 3) * S) = 4 * (G + 3) * S := Nat.one_mul _
          have hr : (j' + 1) * (4 * (G + 3) * S) = 4 * (j' + 1) * (G + 3) * S := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (j' + 1) 4]
          omega
        omega
      have hStep := tableauStepBody_active_spec c B BF F0 k log ρd posj Aj hB hBBF hBFstep hk hVal hLog hFr hsd hpj
        (by simp [ρd, setR, Fin.ext_iff, hM, m]) (by simp [ρd, setR, Fin.ext_iff, hSt, S, m])
        (by simp [ρd, setR, Fin.ext_iff, hAnc]) (by simp [ρd, setR, Fin.ext_iff, hF])
        (by simp [ρd, setR, Fin.ext_iff, hK]) (by simp [ρd, setR, Fin.ext_iff, hPass])
      rw [list_drop_eq_cons c.gates k hk]
      have hStepF : ∀ F', F' ≤ F0 + 4 * (k + 1) * S → F' + 4 * j' * (G + 3) * S + 10 ≤ BF := by
        intro F' hF'
        have h1 : 4 * (k + 1) * S ≤ 4 * (G + 3) * S :=
          Nat.mul_le_mul_right S (Nat.mul_le_mul_left 4 (by omega))
        have h2 : 4 * (j' + 1) * (G + 3) * S = 4 * j' * (G + 3) * S + 4 * (G + 3) * S := by
          have h4 : 4 * (j' + 1) = 4 * j' + 4 := by omega
          rw [h4, Nat.add_mul, Nat.add_mul]
        omega
      cases hgk : c.gates[k]'hk with
      | x t =>
        rw [hgk] at hStep
        obtain ⟨ρ1', hAg1', hs1', hF1', hK1', hPass1', hLog1', hVal1', rStep⟩ := hStep
        have hEm : emittedOfLog c.gates (updLog log k .orig) (k + 1) = emittedOfLog c.gates log k ++ [.x t] := by
          rw [emittedOfLog_succ_upd c.gates log k hk .orig, hgk]; rfl
        obtain ⟨ρ2', p2', A2', rRest⟩ :=
          ih (k + 1) F0 (updLog log k .orig) ρ1' (encodeQuantumCircuit c).length Aj (by omega)
            (by rw [hAg1' rCL (by decide)]; simp [ρd]) hK1' hPass1' hF1'
            (by rw [hAg1' rTM (by decide)]; simp [ρd, setR, Fin.ext_iff, hM])
            (by rw [hAg1' rTStride (by decide)]; simp [ρd, setR, Fin.ext_iff, hSt])
            (by rw [hAg1' rCAnc (by decide)]; simp [ρd, setR, Fin.ext_iff, hAnc])
            (hStepF F0 (by omega)) hLog1' hVal1' hFr hs1' (by omega)
        rw [hEm] at rRest
        simp only [tableauElimLoop, encodeQuantumGates]
        obtain ⟨c1, hc1, he1⟩ := rStep; obtain ⟨c2, hc2, he2⟩ := rRest
        refine ⟨ρ2', p2', A2', ⟨2 + c1 + 1 + c2, ?_, ArrExec.whileDecS (v := j') hCL he1 he2⟩⟩
        dsimp [m, G] at hc1 hc2 ⊢; rw [Nat.succ_mul]; omega
      | h t =>
        rw [hgk] at hStep
        obtain ⟨ρ1', hAg1', hs1', hF1', hK1', hPass1', hLog1', hVal1', rStep⟩ := hStep
        have hEm : emittedOfLog c.gates (updLog log k .orig) (k + 1) = emittedOfLog c.gates log k ++ [.h t] := by
          rw [emittedOfLog_succ_upd c.gates log k hk .orig, hgk]; rfl
        obtain ⟨ρ2', p2', A2', rRest⟩ :=
          ih (k + 1) F0 (updLog log k .orig) ρ1' (encodeQuantumCircuit c).length Aj (by omega)
            (by rw [hAg1' rCL (by decide)]; simp [ρd]) hK1' hPass1' hF1'
            (by rw [hAg1' rTM (by decide)]; simp [ρd, setR, Fin.ext_iff, hM])
            (by rw [hAg1' rTStride (by decide)]; simp [ρd, setR, Fin.ext_iff, hSt])
            (by rw [hAg1' rCAnc (by decide)]; simp [ρd, setR, Fin.ext_iff, hAnc])
            (hStepF F0 (by omega)) hLog1' hVal1' hFr hs1' (by omega)
        rw [hEm] at rRest
        simp only [tableauElimLoop, encodeQuantumGates]
        obtain ⟨c1, hc1, he1⟩ := rStep; obtain ⟨c2, hc2, he2⟩ := rRest
        refine ⟨ρ2', p2', A2', ⟨2 + c1 + 1 + c2, ?_, ArrExec.whileDecS (v := j') hCL he1 he2⟩⟩
        dsimp [m, G] at hc1 hc2 ⊢; rw [Nat.succ_mul]; omega
      | cnot a t h =>
        rw [hgk] at hStep
        obtain ⟨ρ1', hAg1', hs1', hF1', hK1', hPass1', hLog1', hVal1', rStep⟩ := hStep
        have hEm : emittedOfLog c.gates (updLog log k .orig) (k + 1) = emittedOfLog c.gates log k ++ [.cnot a t h] := by
          rw [emittedOfLog_succ_upd c.gates log k hk .orig, hgk]; rfl
        obtain ⟨ρ2', p2', A2', rRest⟩ :=
          ih (k + 1) F0 (updLog log k .orig) ρ1' (encodeQuantumCircuit c).length Aj (by omega)
            (by rw [hAg1' rCL (by decide)]; simp [ρd]) hK1' hPass1' hF1'
            (by rw [hAg1' rTM (by decide)]; simp [ρd, setR, Fin.ext_iff, hM])
            (by rw [hAg1' rTStride (by decide)]; simp [ρd, setR, Fin.ext_iff, hSt])
            (by rw [hAg1' rCAnc (by decide)]; simp [ρd, setR, Fin.ext_iff, hAnc])
            (hStepF F0 (by omega)) hLog1' hVal1' hFr hs1' (by omega)
        rw [hEm] at rRest
        simp only [tableauElimLoop, encodeQuantumGates]
        obtain ⟨c1, hc1, he1⟩ := rStep; obtain ⟨c2, hc2, he2⟩ := rRest
        refine ⟨ρ2', p2', A2', ⟨2 + c1 + 1 + c2, ?_, ArrExec.whileDecS (v := j') hCL he1 he2⟩⟩
        dsimp [m, G] at hc1 hc2 ⊢; rw [Nat.succ_mul]; omega
      | toffoli a b t ha hb =>
        simp only [hgk] at hStep
        simp only [tableauElimLoop]
        cases hact : decideToffoliAction c.ancillas (emittedOfLog c.gates log k) a b t with
        | drop =>
          rw [hact] at hStep
          obtain ⟨F1', ρ1', A1', hF1le, hAg1', hs1', hF1', hK1', hPass1', hLog1', hVal1', hFr1', rStep⟩ := hStep
          have hEm : emittedOfLog c.gates (updLog log k .dropped) (k + 1) = emittedOfLog c.gates log k := by
            rw [emittedOfLog_succ_upd c.gates log k hk .dropped, hgk]; simp [effectiveGate]
          obtain ⟨ρ2', p2', A2', rRest⟩ :=
            ih (k + 1) F1' (updLog log k .dropped) ρ1' (encodeQuantumCircuit c).length A1' (by omega)
              (by rw [hAg1' rCL (by decide)]; simp [ρd]) hK1' hPass1' hF1'
              (by rw [hAg1' rTM (by decide)]; simp [ρd, setR, Fin.ext_iff, hM])
              (by rw [hAg1' rTStride (by decide)]; simp [ρd, setR, Fin.ext_iff, hSt])
              (by rw [hAg1' rCAnc (by decide)]; simp [ρd, setR, Fin.ext_iff, hAnc])
              (hStepF F1' hF1le) hLog1' hVal1' hFr1' hs1' (by omega)
          rw [hEm] at rRest
          obtain ⟨c1, hc1, he1⟩ := rStep; obtain ⟨c2, hc2, he2⟩ := rRest
          refine ⟨ρ2', p2', A2', ⟨2 + c1 + 1 + c2, ?_, by simpa using ArrExec.whileDecS (v := j') hCL he1 he2⟩⟩
          dsimp [m, G] at hc1 hc2 ⊢; rw [Nat.succ_mul]; omega
        | toCnotA =>
          rw [hact] at hStep
          obtain ⟨F1', ρ1', A1', hF1le, hAg1', hs1', hF1', hK1', hPass1', hLog1', hVal1', hFr1', rStep⟩ := hStep
          have hEm : emittedOfLog c.gates (updLog log k .toCnotA) (k + 1) =
              emittedOfLog c.gates log k ++ [.cnot a t ha] := by
            rw [emittedOfLog_succ_upd c.gates log k hk .toCnotA, hgk]; rfl
          obtain ⟨ρ2', p2', A2', rRest⟩ :=
            ih (k + 1) F1' (updLog log k .toCnotA) ρ1' (encodeQuantumCircuit c).length A1' (by omega)
              (by rw [hAg1' rCL (by decide)]; simp [ρd]) hK1' hPass1' hF1'
              (by rw [hAg1' rTM (by decide)]; simp [ρd, setR, Fin.ext_iff, hM])
              (by rw [hAg1' rTStride (by decide)]; simp [ρd, setR, Fin.ext_iff, hSt])
              (by rw [hAg1' rCAnc (by decide)]; simp [ρd, setR, Fin.ext_iff, hAnc])
              (hStepF F1' hF1le) hLog1' hVal1' hFr1' hs1' (by omega)
          rw [hEm] at rRest
          simp only [encodeQuantumGates]
          obtain ⟨c1, hc1, he1⟩ := rStep; obtain ⟨c2, hc2, he2⟩ := rRest
          refine ⟨ρ2', p2', A2', ⟨2 + c1 + 1 + c2, ?_, ArrExec.whileDecS (v := j') hCL he1 he2⟩⟩
          dsimp [m, G] at hc1 hc2 ⊢; rw [Nat.succ_mul]; omega
        | toCnotB =>
          rw [hact] at hStep
          obtain ⟨F1', ρ1', A1', hF1le, hAg1', hs1', hF1', hK1', hPass1', hLog1', hVal1', hFr1', rStep⟩ := hStep
          have hEm : emittedOfLog c.gates (updLog log k .toCnotB) (k + 1) =
              emittedOfLog c.gates log k ++ [.cnot b t hb] := by
            rw [emittedOfLog_succ_upd c.gates log k hk .toCnotB, hgk]; rfl
          obtain ⟨ρ2', p2', A2', rRest⟩ :=
            ih (k + 1) F1' (updLog log k .toCnotB) ρ1' (encodeQuantumCircuit c).length A1' (by omega)
              (by rw [hAg1' rCL (by decide)]; simp [ρd]) hK1' hPass1' hF1'
              (by rw [hAg1' rTM (by decide)]; simp [ρd, setR, Fin.ext_iff, hM])
              (by rw [hAg1' rTStride (by decide)]; simp [ρd, setR, Fin.ext_iff, hSt])
              (by rw [hAg1' rCAnc (by decide)]; simp [ρd, setR, Fin.ext_iff, hAnc])
              (hStepF F1' hF1le) hLog1' hVal1' hFr1' hs1' (by omega)
          rw [hEm] at rRest
          simp only [encodeQuantumGates]
          obtain ⟨c1, hc1, he1⟩ := rStep; obtain ⟨c2, hc2, he2⟩ := rRest
          refine ⟨ρ2', p2', A2', ⟨2 + c1 + 1 + c2, ?_, ArrExec.whileDecS (v := j') hCL he1 he2⟩⟩
          dsimp [m, G] at hc1 hc2 ⊢; rw [Nat.succ_mul]; omega
        | keep =>
          rw [hact] at hStep
          obtain ⟨ρ1', A1', hAg1', hs1', hK1', hPass1', rStep⟩ := hStep
          obtain ⟨ρ2', p2', rRest⟩ :=
            hPassLoop j' (k + 1) ρ1' (encodeQuantumCircuit c).length A1' (by omega)
              (by rw [hAg1' rCL (by decide)]; simp [ρd]) hK1' hPass1' hs1' (by omega)
          simp only [encodeQuantumGates]
          obtain ⟨c1, hc1, he1⟩ := rStep; obtain ⟨c2, hc2, he2⟩ := rRest
          refine ⟨ρ2', p2', A1', ⟨2 + c1 + 1 + c2, ?_, ArrExec.whileDecS (v := j') hCL he1 he2⟩⟩
          dsimp [m, G] at hc1 hc2 ⊢; rw [Nat.succ_mul]; omega
  -- Instantiate hActLoop at k = 0, j = G, F0 = 0
  have hBF0 : 0 + 4 * G * (G + 3) * S + 10 ≤ BF := by
    have h1 : G ≤ B + 1 := by omega
    have h2 : G + 3 ≤ B + 1 := by omega
    have h3 : S ≤ 2 * (B + 1) := by dsimp [S, m]; omega
    have h4 : G * (G + 3) ≤ (B + 1) * (B + 1) := Nat.mul_le_mul h1 h2
    have h5 : 4 * (G * (G + 3)) * S ≤ 4 * ((B + 1) * (B + 1)) * (2 * (B + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 h4) h3
    have hl : 4 * G * (G + 3) * S = 4 * (G * (G + 3)) * S := by rw [Nat.mul_assoc 4 G (G + 3)]
    have hr : 4 * ((B + 1) * (B + 1)) * (2 * (B + 1)) = 8 * (B + 1) ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, show (8 : Nat) = 4 * 2 from rfl]; ac_rfl
    dsimp [BF]; omega
  obtain ⟨ρf, pf, Af, rLoop⟩ :=
    hActLoop G 0 0 (fun _ => .orig) ρ4 (encodeQuantumCircuit c).length arrs0
      (by omega) (by simp [ρ4, ρ3, ρ2, setR, Fin.ext_iff])
      (by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0])
      (by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0])
      (by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, regs0])
      (by simp [ρ4, ρ3, setR, Fin.ext_iff])
      (by simp [ρ4])
      (by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff])
      hBF0 logInv_init (fun _ hj => absurd hj (Nat.not_lt_zero _)) freshFrom_init hs4 (by omega)
  have hOut : encodeHeader c.ancillas c.output.val ++
      encodeQuantumGates (tableauElimLoop c.ancillas (emittedOfLog c.gates (fun _ => .orig) 0) (c.gates.drop 0)) =
      encodeQuantumCircuit (tableauElim c) := by
    simp [encodeQuantumCircuit, tableauElim, tableauElimGates, emittedOfLog]
  refine ⟨ρf, pf, Af, ?_⟩
  have rAll := rHdr.seq (rEmitHdr.seq (rCnt.seq (rSetM.seq (rSetSt.seq rLoop))))
  refine ArrRuns.out' (rAll.mono ?_) (by simpa using hOut)
  have hG_le_BF : G + 2 ≤ BF + 1 := by omega
  have hm_le_BF : m + 4 ≤ BF + 1 := by omega
  have hStepBound : stepCost m G BF + 5 ≤ 70000 * (BF + 1) ^ 5 := by
    unfold stepCost cb
    have h1 : (m + 4) * (6000 * (BF + 1) ^ 3) ≤ 6000 * (BF + 1) ^ 4 := by
      have : (m + 4) * (6000 * (BF + 1) ^ 3) = 6000 * ((m + 4) * (BF + 1) ^ 3) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (m + 4) 6000, Nat.mul_assoc]
      rw [this, Nat.pow_succ (BF + 1) 3, Nat.mul_comm ((BF + 1) ^ 3) (BF + 1)]
      exact Nat.mul_le_mul_left 6000 (Nat.mul_le_mul_right _ hm_le_BF)
    have h2 : (G + 2) * ((m + 4) * (6000 * (BF + 1) ^ 3) + 10) ≤ 6010 * (BF + 1) ^ 5 := by
      have h1' : (m + 4) * (6000 * (BF + 1) ^ 3) + 10 ≤ 6010 * (BF + 1) ^ 4 := by
        have := one_le_pw BF 4; omega
      have h2' := Nat.mul_le_mul hG_le_BF h1'
      have : (BF + 1) * (6010 * (BF + 1) ^ 4) = 6010 * (BF + 1) ^ 5 := by
        rw [Nat.pow_succ (BF + 1) 4]; ac_rfl
      omega
    have h3 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (BF + 1) ^ 3 ≤ (BF + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 := one_le_pw BF 5
    omega
  have hLoopBound : G * (stepCost m G BF + 5) + 3 ≤ 70003 * (BF + 1) ^ 6 := by
    have h1 := Nat.mul_le_mul (show G ≤ BF + 1 by omega) hStepBound
    have h2 : (BF + 1) * (70000 * (BF + 1) ^ 5) = 70000 * (BF + 1) ^ 6 := by
      rw [Nat.pow_succ (BF + 1) 5]; ac_rfl
    have h3 := one_le_pw BF 6
    omega
  have hB1 : (B + 1) ^ 1 ≤ (BF + 1) ^ 6 := Nat.le_trans (Nat.pow_le_pow_left (by omega) 1) (Nat.pow_le_pow_right (by omega) (by omega))
  have hB2 : (B + 1) ^ 2 ≤ (BF + 1) ^ 6 := Nat.le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) (by omega))
  have hB3 : (B + 1) ^ 3 ≤ (BF + 1) ^ 6 := Nat.le_trans (Nat.pow_le_pow_left (by omega) 3) (Nat.pow_le_pow_right (by omega) (by omega))
  have hF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold cb; omega

/-- **HEADLINE P-UNIFORMITY THEOREM (PROVED, ZERO `sorry`).**
    Live stabilizer-tableau-guided Toffoli elimination `tableauElim` unconditionally preserves
    `PUniformQuantum` for every P-uniform, polynomial-size quantum circuit family. -/
theorem tableauElim_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => tableauElim (f n)) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have h2Anc : PolyBounded (fun n => 2 * (f n).ancillas) := PolyBounded.scale 2 hAnc
  let B : Nat → Nat := fun n => n + 2 * (f n).ancillas + (f n).gates.length + Lb n + 10
  have hB1 : PolyBounded (fun n => B n + 1) :=
    PolyBounded.add
      (PolyBounded.add
        (PolyBounded.add (PolyBounded.add (PolyBounded.add hn h2Anc) hGates) hLb)
        (PolyBounded.const 10))
      (PolyBounded.const 1)
  let BF : Nat → Nat := fun n => 8 * (B n + 1) ^ 3 + 100
  have hBF1 : PolyBounded (fun n => BF n + 1) :=
    PolyBounded.mono (fun n => by dsimp [BF]; omega)
      (PolyBounded.add
        (PolyBounded.add (PolyBounded.scale 8 (polyBounded_pow hB1 3)) (PolyBounded.const 100))
        (PolyBounded.const 1))
  have hcost : PolyBounded (fun n => cb (BF n) 100000 6) :=
    PolyBounded.mono (fun _ => Nat.le_refl _)
      (PolyBounded.scale 100000 (polyBounded_pow hBF1 6))
  unfold PUniformQuantum
  refine arr_polyTime_compose hU tableauElimEmitter
    (fun n => encodeQuantumCircuit (tableauElim (f n)))
    (fun n => cb (BF n) 100000 6) hcost ?_
  intro n
  obtain ⟨ρ, p, A', c, hc, he⟩ :=
    tableauElimEmitter_spec (f n) (B n) (by dsimp [B]; have := hlen n; omega)
  exact ⟨ρ, p, A', c, hc, he⟩

/-! ### Composed P-Uniformity & Stronger `UniformP` Theorems -/

theorem reduceTableauCascade_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => reduceTableauCascade (f n)) :=
  reduceZXCascade_pUniform (fun n => tableauElim (f n))
    (tableauElim_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => tableauElim_gates_le (f n)) hGates)

theorem normalizeConeTableau_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => normalizeConeTableau (f n)) :=
  normalizeConeZX_pUniform (fun n => tableauElim (f n))
    (tableauElim_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => tableauElim_gates_le (f n)) hGates)

theorem tableauElim_toffoliFree_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hTF : ∀ n, toffoliCount (tableauElim (f n)).gates = 0) :
    UniformP L :=
  toffoliFree_in_uniformP
    (tableauElim_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => tableauElim_gates_le (f n)) hGates)
    (tableauElim_decides hDec)
    hTF

theorem reduceTableauCascade_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSplit : SplitLogToffoli (fun n => reduceTableauCascade (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (reduceTableauCascade_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceTableauCascade_gates_le (f n)) hGates)
    (reduceTableauCascade_decides hDec)
    hSplit

theorem reduceTableauCascade_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogH : LogHadamard (fun n => reduceTableauCascade (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => reduceTableauCascade (f n)) L
    (reduceTableauCascade_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceTableauCascade_gates_le (f n)) hGates)
    (reduceTableauCascade_decides hDec)
    hLogH

theorem normalizeConeTableau_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSplit : SplitLogToffoli (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (normalizeConeTableau_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConeTableau_gates_le (f n)) hGates)
    (normalizeConeTableau_decides hDec)
    hSplit

theorem normalizeConeTableau_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogH : LogHadamard (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => normalizeConeTableau (f n)) L
    (normalizeConeTableau_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConeTableau_gates_le (f n)) hGates)
    (normalizeConeTableau_decides hDec)
    hLogH



/-! ## 8. Entangled Bell-Pair Strict-Separation Witness (`coneTableauWitnessFamily`)

On `n` input bits with `3` ancillas (`a0 = 0, a1 = 1, a2 = 2`, `output = a2`), the circuit:
  `[.h a0, .cnot a0 a1, .x a1] ++ repeatBellBlock a0 a1 a2 (2 * n) ++ [.toffoli a0 a1 a2, .x a2]`
where `repeatBellBlock` repeats `[.toffoli a0 a1 a2, .h a2]` `2 * n` times:
- Prepares the entangled Bell state `(|01⟩ + |10⟩)/√2` on `(a0, a1)`, stabilized by `-Z_{a0} Z_{a1}`.
- Every single-qubit product-state propagator (`propBasis`, `propPlus`, `propZX`) marks `a0` and `a1`
  as `.unknown` at `.cnot a0 a1` and `a2` as `.unknown` at the first `.toffoli a0 a1 a2`.
- Every commutation/Hadamard/cone pass (`reduceH`, `reduceHT`, `cancelCommuting`, `cancelCommutingAll`,
  `pruneBackwardCone`) is the exact identity on this circuit, leaving `2 * n + 1` Toffolis and
  `2 * n + 1` Hadamards untouched under ALL SEVEN prior normalizers (`normalizeConeH`,
  `normalizeConeHT`, `normalizeConeBasisHT`, `normalizeConeCommute`, `normalizeConeCascade`,
  `normalizeConePlus`, `normalizeConeZX`).
- Live stabilizer-tableau elimination (`tableauElim`) proves `-Z_{a0} Z_{a1}` at every Toffoli,
  dropping ALL `2 * n + 1` Toffolis unconditionally; then `normalizeConeTableau` cancels all
  `2 * n` adjacent `.h a2` pairs and prunes the dead Bell pair `(a0, a1)`, collapsing the
  entire family to `[.x a2]` (`0` Toffolis, `0` Hadamards) and placing its language in `UniformP`. -/

private theorem fin3_ne6 {m i j : Nat} (hi : i < m) (hj : j < m) (h : i ≠ j) :
    (⟨i, hi⟩ : Fin m) ≠ ⟨j, hj⟩ :=
  fun heq => h (Fin.mk.inj heq)

/-- Repeat `[.toffoli a0 a1 a2, .h a2]` `k` times. -/
def repeatBellBlock {m : Nat} (a0 a1 a2 : Fin m) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    Nat → List (QGate m)
  | 0 => []
  | k + 1 => .toffoli a0 a1 a2 h02 h12 :: .h a2 :: repeatBellBlock a0 a1 a2 h02 h12 k

/-- Explicit P-uniform poly-size entangled Bell-pair witness family. -/
def coneTableauWitnessFamily : QuantumFamily := fun n =>
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h01 : a0 ≠ a1 := fin3_ne6 (by omega) (by omega) (by omega)
  let h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  let h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  { ancillas := 3
    gates := [.h a0, .cnot a0 a1 h01, .x a1] ++
      repeatBellBlock a0 a1 a2 h02 h12 (2 * n) ++
      [.toffoli a0 a1 a2 h02 h12, .x a2]
    output := a2 }

/-- Language decided by `coneTableauWitnessFamily` (all-accept). -/
def coneTableauWitnessLang : Language := fun _ => True

private theorem repeatBellBlock_counts {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k,
      hCount (repeatBellBlock a0 a1 a2 h02 h12 k) = k ∧
      toffoliCount (repeatBellBlock a0 a1 a2 h02 h12 k) = k ∧
      (repeatBellBlock a0 a1 a2 h02 h12 k).length = 2 * k := by
  intro k; induction k with
  | zero => simp [repeatBellBlock, hCount, toffoliCount]
  | succ k ih =>
    simp only [repeatBellBlock, hCount, toffoliCount, List.length_cons]
    omega

private theorem hCount_append6 {m : Nat} (l1 l2 : List (QGate m)) :
    hCount (l1 ++ l2) = hCount l1 + hCount l2 := by
  induction l1 with
  | nil => simp [hCount]
  | cons g rest ih => cases g <;> simp [hCount, ih] <;> omega

private theorem toffoliCount_append6 {m : Nat} (l1 l2 : List (QGate m)) :
    toffoliCount (l1 ++ l2) = toffoliCount l1 + toffoliCount l2 := by
  induction l1 with
  | nil => simp [toffoliCount]
  | cons g rest ih => cases g <;> simp [toffoliCount, ih] <;> omega

theorem coneTableauWitnessFamily_counts (n : Nat) :
    hCount (coneTableauWitnessFamily n).gates = 2 * n + 1 ∧
    toffoliCount (coneTableauWitnessFamily n).gates = 2 * n + 1 ∧
    postHToffoliCount (coneTableauWitnessFamily n) = 2 * n + 1 := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have hrc := repeatBellBlock_counts a0 a1 a2 h02 h12 (2 * n)
  have hH : hCount (coneTableauWitnessFamily n).gates = 2 * n + 1 := by
    unfold coneTableauWitnessFamily; dsimp only
    rw [hCount_append6, hCount_append6, hrc.1]; simp [hCount]; omega
  have hT : toffoliCount (coneTableauWitnessFamily n).gates = 2 * n + 1 := by
    unfold coneTableauWitnessFamily; dsimp only
    rw [toffoliCount_append6, toffoliCount_append6, hrc.2.1]; simp [toffoliCount]
  have hSplit : postHToffoliCount (coneTableauWitnessFamily n) = 2 * n + 1 := by
    unfold postHToffoliCount
    have hsp : (splitAtFirstH (coneTableauWitnessFamily n).gates).2 = (coneTableauWitnessFamily n).gates := by
      simp [coneTableauWitnessFamily, splitAtFirstH]
    rw [hsp, hT]
  exact ⟨hH, hT, hSplit⟩

/-! ### Exact Fixed-Point Proofs for All Seven Prior Normalizers -/

private theorem elimZeroCtrl_repeatBellBlock_unk {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (z : Fin m → Bool), z a0 = false → z a1 = false → z a2 = false →
      elimZeroCtrl z (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail) =
        repeatBellBlock a0 a1 a2 h02 h12 k ++ elimZeroCtrl z tail := by
  intro k; induction k with
  | zero => intro z _ _ _; rfl
  | succ k ih =>
    intro z h0 h1 h2
    have hclr2 : clearMask z a2 = z := by
      funext w; unfold clearMask; by_cases h : w = a2 <;> simp [h, h2]
    simp only [repeatBellBlock, List.cons_append, elimZeroCtrl, h0, h1, hclr2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [ih z h0 h1 h2]

private theorem elimZeroCtrl_coneTableauWitnessFamily (n : Nat) :
    elimZeroCtrl (initZeroMask n 3) (coneTableauWitnessFamily n).gates =
      (coneTableauWitnessFamily n).gates := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne6 (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  unfold coneTableauWitnessFamily; dsimp only
  simp only [List.cons_append, List.nil_append]
  let z0 := initZeroMask n 3
  let z1 := clearMask z0 a0
  have hz1_0 : z1 a0 = false := by simp [z1, clearMask]
  let z2 := clearMask (clearMask z1 a1) a1
  have hz2_0 : z2 a0 = false := by simp [z2, clearMask, h01, hz1_0]
  have hz2_1 : z2 a1 = false := by simp [z2, clearMask]
  rw [elimZeroCtrl]; change _ :: elimZeroCtrl z1 _ = _
  rw [elimZeroCtrl, hz1_0]
  rw [elimZeroCtrl]
  change _ :: _ :: _ :: elimZeroCtrl z2 (repeatBellBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .x a2]) = _
  cases hn : 2 * n with
  | zero =>
    simp only [repeatBellBlock, List.nil_append]
    rw [elimZeroCtrl]; simp only [hz2_0, hz2_1, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [elimZeroCtrl]; rfl
  | succ k' =>
    simp only [repeatBellBlock, List.cons_append]
    rw [elimZeroCtrl]; simp only [hz2_0, hz2_1, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    let z3 := clearMask z2 a2
    have hz3_0 : z3 a0 = false := by simp [z3, clearMask, h02, hz2_0]
    have hz3_1 : z3 a1 = false := by simp [z3, clearMask, h12, hz2_1]
    have hz3_2 : z3 a2 = false := by simp [z3, clearMask]
    have hclr3 : clearMask z3 a2 = z3 := by
      funext w; unfold clearMask; by_cases h : w = a2 <;> simp [h, hz3_2]
    rw [elimZeroCtrl, hclr3]
    rw [elimZeroCtrl_repeatBellBlock_unk a0 a1 a2 h02 h12 [.toffoli a0 a1 a2 h02 h12, .x a2] k' z3 hz3_0 hz3_1 hz3_2]
    rw [elimZeroCtrl]; simp only [hz3_0, hz3_1, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [elimZeroCtrl]; rfl

private theorem cancelAdjTAux_repeatBellBlock {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (acc : List (QGate m)),
      (∀ a' b' t' ha' hb', acc.head? ≠ some (.toffoli a' b' t' ha' hb')) →
      cancelAdjTAux acc (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail) =
        cancelAdjTAux ((repeatBellBlock a0 a1 a2 h02 h12 k).reverse ++ acc) tail := by
  intro k; induction k with
  | zero => intro acc _; simp [repeatBellBlock]
  | succ k ih =>
    intro acc hhd
    have hstep1 : cancelAdjTAux acc
        (.toffoli a0 a1 a2 h02 h12 :: .h a2 :: (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail)) =
        cancelAdjTAux (.h a2 :: .toffoli a0 a1 a2 h02 h12 :: acc)
          (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail) := by
      cases acc with
      | nil => rfl
      | cons g rest =>
        cases g with
        | x _ | h _ | cnot _ _ _ => rfl
        | toffoli a' b' t' ha' hb' => exact absurd rfl (hhd a' b' t' ha' hb')
    simp only [repeatBellBlock, List.cons_append]
    rw [hstep1, ih _ (by intro _ _ _ _ _; simp)]
    simp

private theorem repeatBellBlock_last {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, ∃ pre, repeatBellBlock a0 a1 a2 h02 h12 (k + 1) = pre ++ [.h a2] := by
  intro k; induction k with
  | zero => exact ⟨[.toffoli a0 a1 a2 h02 h12], rfl⟩
  | succ j ih =>
    obtain ⟨pre, hp⟩ := ih
    exact ⟨.toffoli a0 a1 a2 h02 h12 :: .h a2 :: pre, by rw [repeatBellBlock, hp]; rfl⟩

private theorem cancelAdjT_coneTableauWitnessFamily (n : Nat) :
    cancelAdjT (coneTableauWitnessFamily n).gates = (coneTableauWitnessFamily n).gates := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne6 (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  unfold cancelAdjT coneTableauWitnessFamily; dsimp only
  simp only [List.cons_append, List.nil_append, cancelAdjTAux]
  let preAcc : List (QGate (n + 3)) := [.x a1, .cnot a0 a1 h01, .h a0]
  rw [cancelAdjTAux_repeatBellBlock a0 a1 a2 h02 h12 _ (2 * n) preAcc (by intro _ _ _ _ _; simp [preAcc])]
  have hhd : ∀ a' b' t' ha' hb',
      ((repeatBellBlock a0 a1 a2 h02 h12 (2 * n)).reverse ++ preAcc).head? ≠
      some (.toffoli a' b' t' ha' hb') := by
    cases hn : 2 * n with
    | zero => intro _ _ _ _ _; simp [repeatBellBlock, preAcc]
    | succ k' =>
      obtain ⟨pre, hpre⟩ := repeatBellBlock_last a0 a1 a2 h02 h12 k'
      rw [hpre, List.reverse_append]; intro _ _ _ _ _; simp
  generalize hacc : (repeatBellBlock a0 a1 a2 h02 h12 (2 * n)).reverse ++ preAcc = acc at hhd ⊢
  cases acc with
  | nil => simp [preAcc] at hacc
  | cons g rest =>
    have hfin : cancelAdjTAux (g :: rest) [.toffoli a0 a1 a2 h02 h12, .x a2] =
        (g :: rest).reverse ++ [.toffoli a0 a1 a2 h02 h12, .x a2] := by
      cases g with
      | toffoli a' b' t' ha' hb' => exact absurd rfl (hhd a' b' t' ha' hb')
      | x _ | h _ | cnot _ _ _ => simp [cancelAdjTAux, sameQGate]
    rw [hfin, ← hacc]
    simp only [preAcc, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.append_assoc]; rfl

private theorem propBasisGates_repeatBellBlock_unk {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (s : Fin m → WireState), s a0 = .unknown → s a1 = .unknown → s a2 = .unknown →
      propBasisGates s (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail) =
        repeatBellBlock a0 a1 a2 h02 h12 k ++ propBasisGates s tail := by
  intro k; induction k with
  | zero => intro s _ _ _; rfl
  | succ k ih =>
    intro s h0 h1 h2
    have hdu2 : dirtyState s a2 = s := by
      funext w; unfold dirtyState updState; by_cases h : w = a2 <;> simp [h, h2]
    simp only [repeatBellBlock, List.cons_append, propBasisGates, h0, h1, hdu2]
    exact congrArg _ (congrArg _ (ih s h0 h1 h2))

theorem propBasis_coneTableauWitnessFamily (n : Nat) :
    propBasis (coneTableauWitnessFamily n) = coneTableauWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne6 (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  unfold propBasis coneTableauWitnessFamily
  congr 1; dsimp only
  simp only [List.cons_append, List.nil_append]
  let s0 := initBasisMask n 3
  let s1 := dirtyState s0 a0
  have hs1_0 : s1 a0 = .unknown := by simp [s1, dirtyState, updState]
  let s2 := flipState (dirtyState s1 a1) a1
  have hs2_0 : s2 a0 = .unknown := by simp [s2, flipState, dirtyState, updState, h01, hs1_0]
  have hs2_1 : s2 a1 = .unknown := by simp [s2, flipState, dirtyState, updState, WireState.flip]
  rw [propBasisGates]
  change _ :: propBasisGates s1 _ = _
  rw [propBasisGates, hs1_0]; dsimp only
  rw [propBasisGates]
  change _ :: _ :: _ :: propBasisGates s2 (repeatBellBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .x a2]) = _
  cases hn : 2 * n with
  | zero =>
    simp only [repeatBellBlock, List.nil_append]
    rw [propBasisGates, hs2_0, hs2_1]; dsimp only
    rw [propBasisGates]; rfl
  | succ k' =>
    simp only [repeatBellBlock, List.cons_append]
    rw [propBasisGates, hs2_0, hs2_1]; dsimp only
    let s3 := dirtyState s2 a2
    have hs3_0 : s3 a0 = .unknown := by simp [s3, dirtyState, updState, h02, hs2_0]
    have hs3_1 : s3 a1 = .unknown := by simp [s3, dirtyState, updState, h12, hs2_1]
    have hs3_2 : s3 a2 = .unknown := by simp [s3, dirtyState, updState]
    have hdu3 : dirtyState s3 a2 = s3 := by
      funext w; unfold dirtyState updState; by_cases h : w = a2 <;> simp [h, hs3_2]
    rw [propBasisGates, hdu3]
    rw [propBasisGates_repeatBellBlock_unk a0 a1 a2 h02 h12 [.toffoli a0 a1 a2 h02 h12, .x a2] k' s3 hs3_0 hs3_1 hs3_2]
    rw [propBasisGates, hs3_0, hs3_1]; dsimp only
    rw [propBasisGates]; rfl

private theorem propPlusGates_repeatBellBlock_unk {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (s : Fin m → WireState4), s a0 = .unknown → s a1 = .unknown → s a2 = .unknown →
      propPlusGates s (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail) =
        repeatBellBlock a0 a1 a2 h02 h12 k ++ propPlusGates s tail := by
  intro k; induction k with
  | zero => intro s _ _ _; rfl
  | succ k ih =>
    intro s h0 h1 h2
    have hdu0 : dirtyState4 s a0 = s := by funext w; unfold dirtyState4 updState4; by_cases h : w = a0 <;> simp [h, h0]
    have hdu1 : dirtyState4 s a1 = s := by funext w; unfold dirtyState4 updState4; by_cases h : w = a1 <;> simp [h, h1]
    have hdu2 : dirtyState4 s a2 = s := by funext w; unfold dirtyState4 updState4; by_cases h : w = a2 <;> simp [h, h2]
    have hhu2 : hadState4 s a2 = s := by funext w; unfold hadState4 updState4; by_cases h : w = a2 <;> simp [h, h2, WireState4.had]
    simp only [repeatBellBlock, List.cons_append, propPlusGates, h0, h1, h2, hdu0, hdu1, hdu2, hhu2]
    exact congrArg _ (congrArg _ (ih s h0 h1 h2))

theorem propPlus_coneTableauWitnessFamily (n : Nat) :
    propPlus (coneTableauWitnessFamily n) = coneTableauWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne6 (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  unfold propPlus coneTableauWitnessFamily
  congr 1; dsimp only
  simp only [List.cons_append, List.nil_append]
  let s0 := initMask4 n 3
  have ha0_0 : s0 a0 = .zero := by simp [s0, initMask4, a0]
  have ha1_0 : s0 a1 = .zero := by simp [s0, initMask4, a1]
  have ha2_0 : s0 a2 = .zero := by simp [s0, initMask4, a2]
  let s1 := hadState4 s0 a0
  have hs1_0 : s1 a0 = .plus := by simp [s1, hadState4, updState4, ha0_0, WireState4.had]
  have hs1_1 : s1 a1 = .zero := by simp [s1, hadState4, updState4, h01.symm, ha1_0]
  let s2 := flipState4 (dirtyState4 (dirtyState4 s1 a0) a1) a1
  have hs2_0 : s2 a0 = .unknown := by simp [s2, flipState4, dirtyState4, updState4, h01]
  have hs2_1 : s2 a1 = .unknown := by simp [s2, flipState4, dirtyState4, updState4, WireState4.flip]
  have hs2_2 : s2 a2 = .zero := by simp [s2, flipState4, dirtyState4, updState4, s1, hadState4, h02.symm, h12.symm, ha2_0]
  rw [propPlusGates]
  change _ :: propPlusGates s1 _ = _
  rw [propPlusGates, hs1_1, hs1_0]; dsimp only
  rw [propPlusGates]
  have hdu1 : (dirtyState4 (dirtyState4 s1 a0) a1) a1 = .unknown := by simp [dirtyState4, updState4]
  rw [hdu1]; dsimp only
  change _ :: _ :: _ :: propPlusGates s2 (repeatBellBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .x a2]) = _
  cases hn : 2 * n with
  | zero =>
    simp only [repeatBellBlock, List.nil_append]
    rw [propPlusGates, hs2_0, hs2_1, hs2_2]; dsimp only
    rw [propPlusGates]
    have h3 : (dirtyState4 (dirtyState4 (dirtyState4 s2 a0) a1) a2) a2 = .unknown := by simp [dirtyState4, updState4]
    rw [h3]; dsimp only; rfl
  | succ k' =>
    simp only [repeatBellBlock, List.cons_append]
    rw [propPlusGates, hs2_0, hs2_1, hs2_2]; dsimp only
    let s3 := dirtyState4 (dirtyState4 (dirtyState4 s2 a0) a1) a2
    have hs3_0 : s3 a0 = .unknown := by simp [s3, dirtyState4, updState4, h02, h01]
    have hs3_1 : s3 a1 = .unknown := by simp [s3, dirtyState4, updState4, h12]
    have hs3_2 : s3 a2 = .unknown := by simp [s3, dirtyState4, updState4]
    have hhu3 : hadState4 s3 a2 = s3 := by funext w; unfold hadState4 updState4; by_cases h : w = a2 <;> simp [h, hs3_2, WireState4.had]
    rw [propPlusGates, hhu3]
    rw [propPlusGates_repeatBellBlock_unk a0 a1 a2 h02 h12 [.toffoli a0 a1 a2 h02 h12, .x a2] k' s3 hs3_0 hs3_1 hs3_2]
    rw [propPlusGates, hs3_0, hs3_1, hs3_2]; dsimp only
    rw [propPlusGates]
    have h4 : (dirtyState4 (dirtyState4 (dirtyState4 s3 a0) a1) a2) a2 = .unknown := by simp [dirtyState4, updState4]
    rw [h4]; dsimp only; rfl

private theorem propZXGates_repeatBellBlock_unk {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (s : Fin m → WireState5), s a0 = .unknown → s a1 = .unknown → s a2 = .unknown →
      propZXGates s (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail) =
        repeatBellBlock a0 a1 a2 h02 h12 k ++ propZXGates s tail := by
  intro k; induction k with
  | zero => intro s _ _ _; rfl
  | succ k ih =>
    intro s h0 h1 h2
    have hdu0 : dirtyState5 s a0 = s := by funext w; unfold dirtyState5 updState5; by_cases h : w = a0 <;> simp [h, h0]
    have hdu1 : dirtyState5 s a1 = s := by funext w; unfold dirtyState5 updState5; by_cases h : w = a1 <;> simp [h, h1]
    have hkm2 : keepMinusState5 s a2 = s := by
      funext w; unfold keepMinusState5 updState5; by_cases h : w = a2 <;> simp [h, h2, WireState5.keepMinus]
    have hhu2 : hadState5 s a2 = s := by funext w; unfold hadState5 updState5; by_cases h : w = a2 <;> simp [h, h2, WireState5.had]
    simp only [repeatBellBlock, List.cons_append, propZXGates, h0, h1, h2, hdu0, hdu1, hkm2, hhu2]
    exact congrArg _ (congrArg _ (ih s h0 h1 h2))

theorem propZX_coneTableauWitnessFamily (n : Nat) :
    propZX (coneTableauWitnessFamily n) = coneTableauWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne6 (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  unfold propZX coneTableauWitnessFamily
  congr 1; dsimp only
  simp only [List.cons_append, List.nil_append]
  let s0 := initMask5 n 3
  have ha0_0 : s0 a0 = .zero := by simp [s0, initMask5, a0]
  have ha1_0 : s0 a1 = .zero := by simp [s0, initMask5, a1]
  have ha2_0 : s0 a2 = .zero := by simp [s0, initMask5, a2]
  let s1 := hadState5 s0 a0
  have hs1_0 : s1 a0 = .plus := by simp [s1, hadState5, updState5, ha0_0, WireState5.had]
  have hs1_1 : s1 a1 = .zero := by simp [s1, hadState5, updState5, h01.symm, ha1_0]
  let s2 := flipState5 (keepMinusState5 (dirtyState5 s1 a0) a1) a1
  have hs2_0 : s2 a0 = .unknown := by simp [s2, flipState5, keepMinusState5, dirtyState5, updState5, h01]
  have hs2_1 : s2 a1 = .unknown := by
    simp [s2, flipState5, keepMinusState5, dirtyState5, updState5, h01.symm, hs1_1, WireState5.keepMinus, WireState5.flip]
  have hs2_2 : s2 a2 = .zero := by
    simp [s2, flipState5, keepMinusState5, dirtyState5, updState5, s1, hadState5, h02.symm, h12.symm, ha2_0]
  rw [propZXGates]
  change _ :: propZXGates s1 _ = _
  rw [propZXGates, hs1_0, hs1_1]; dsimp only
  rw [propZXGates]
  have hkm1 : (keepMinusState5 (dirtyState5 s1 a0) a1) a1 = .unknown := by
    simp [keepMinusState5, dirtyState5, updState5, h01.symm, hs1_1, WireState5.keepMinus]
  rw [hkm1]; dsimp only
  change _ :: _ :: _ :: propZXGates s2 (repeatBellBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .x a2]) = _
  cases hn : 2 * n with
  | zero =>
    simp only [repeatBellBlock, List.nil_append]
    rw [propZXGates, hs2_0, hs2_1, hs2_2]; dsimp only
    rw [propZXGates]
    have h3 : (keepMinusState5 (dirtyState5 (dirtyState5 s2 a0) a1) a2) a2 = .unknown := by
      simp [keepMinusState5, dirtyState5, updState5, h02.symm, h12.symm, hs2_2, WireState5.keepMinus]
    rw [h3]; dsimp only; rfl
  | succ k' =>
    simp only [repeatBellBlock, List.cons_append]
    rw [propZXGates, hs2_0, hs2_1, hs2_2]; dsimp only
    let s3 := keepMinusState5 (dirtyState5 (dirtyState5 s2 a0) a1) a2
    have hs3_0 : s3 a0 = .unknown := by simp [s3, keepMinusState5, dirtyState5, updState5, h02, h01]
    have hs3_1 : s3 a1 = .unknown := by simp [s3, keepMinusState5, dirtyState5, updState5, h12]
    have hs3_2 : s3 a2 = .unknown := by
      simp [s3, keepMinusState5, dirtyState5, updState5, h02.symm, h12.symm, hs2_2, WireState5.keepMinus]
    have hhu3 : hadState5 s3 a2 = s3 := by funext w; unfold hadState5 updState5; by_cases h : w = a2 <;> simp [h, hs3_2, WireState5.had]
    rw [propZXGates, hhu3]
    rw [propZXGates_repeatBellBlock_unk a0 a1 a2 h02 h12 [.toffoli a0 a1 a2 h02 h12, .x a2] k' s3 hs3_0 hs3_1 hs3_2]
    rw [propZXGates, hs3_0, hs3_1, hs3_2]; dsimp only
    rw [propZXGates]
    have h4 : (keepMinusState5 (dirtyState5 (dirtyState5 s3 a0) a1) a2) a2 = .unknown := by
      simp [keepMinusState5, dirtyState5, updState5, h02.symm, h12.symm, hs3_2, WireState5.keepMinus]
    rw [h4]; dsimp only; rfl

private theorem tryCancelCommAll_toffoli_blocked6 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (g : QGate m) (hblk : gatesCommute g (.toffoli a0 a1 a2 h02 h12) = false)
    (hne : sameQGateAll g (.toffoli a0 a1 a2 h02 h12) = false) (rest : List (QGate m)) :
    tryCancelCommAll (.toffoli a0 a1 a2 h02 h12) (g :: rest) = none := by
  unfold tryCancelCommAll; rw [hne, hblk]; rfl

private theorem tryCancelComm_toffoli_blocked6 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (g : QGate m) (hblk : gatesCommute g (.toffoli a0 a1 a2 h02 h12) = false)
    (hne : sameQGate g (.toffoli a0 a1 a2 h02 h12) = false) (rest : List (QGate m)) :
    tryCancelComm (.toffoli a0 a1 a2 h02 h12) (g :: rest) = none := by
  unfold tryCancelComm; rw [hne, hblk]; rfl

private theorem cancelCommutingAllAux_repeatBellBlock {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (g : QGate m),
      gatesCommute g (.toffoli a0 a1 a2 h02 h12) = false →
      sameQGateAll g (.toffoli a0 a1 a2 h02 h12) = false →
      ∀ rest : List (QGate m),
        cancelCommutingAllAux (g :: rest) (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail) =
          cancelCommutingAllAux ((repeatBellBlock a0 a1 a2 h02 h12 k).reverse ++ (g :: rest)) tail := by
  intro k; induction k with
  | zero => intro g _ _ rest; simp [repeatBellBlock]
  | succ k ih =>
    intro g hblk hne rest
    have hHblk : tryCancelCommAll (.h a2) (.toffoli a0 a1 a2 h02 h12 :: g :: rest) = none := by
      simp [tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches]
    simp only [repeatBellBlock, List.cons_append, cancelCommutingAllAux,
      tryCancelCommAll_toffoli_blocked6 a0 a1 a2 h02 h12 g hblk hne, hHblk]
    rw [ih (.h a2) (by simp [gatesCommute, gateTouches]) (by simp [sameQGateAll])]
    simp

theorem cancelCommutingAll_coneTableauWitnessFamily (n : Nat) :
    cancelCommutingAll (coneTableauWitnessFamily n) = coneTableauWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne6 (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  unfold cancelCommutingAll cancelCommutingAllGates coneTableauWitnessFamily
  congr 1; dsimp only
  let preAcc : List (QGate (n + 3)) := [.x a1, .cnot a0 a1 h01, .h a0]
  have hInit : cancelCommutingAllAux []
      ([.h a0, .cnot a0 a1 h01, .x a1] ++ repeatBellBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .x a2]) =
      cancelCommutingAllAux preAcc (repeatBellBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .x a2]) := by
    simp [preAcc, cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches, h01]
  change cancelCommutingAllAux [] _ = _
  rw [hInit]
  change cancelCommutingAllAux (.x a1 :: [.cnot a0 a1 h01, .h a0]) _ = _
  rw [cancelCommutingAllAux_repeatBellBlock a0 a1 a2 h02 h12 _ (2 * n) (.x a1)
      (by simp [gatesCommute]) (by simp [sameQGateAll])]
  cases hn : 2 * n with
  | zero =>
    have hT0 : tryCancelCommAll (.toffoli a0 a1 a2 h02 h12) preAcc = none := by
      simp [preAcc, tryCancelCommAll, sameQGateAll, gatesCommute]
    have hX0 : tryCancelCommAll (.x a2) (.toffoli a0 a1 a2 h02 h12 :: preAcc) = none := by
      simp [preAcc, tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches, h02, h12, h02.symm, h12.symm]
    change cancelCommutingAllAux ([] ++ preAcc) [.toffoli a0 a1 a2 h02 h12, .x a2] = _
    rw [List.nil_append, cancelCommutingAllAux, hT0, cancelCommutingAllAux, hX0, cancelCommutingAllAux]
    rfl
  | succ k' =>
    obtain ⟨pre, hpre⟩ := repeatBellBlock_last a0 a1 a2 h02 h12 k'
    have hacc : (repeatBellBlock a0 a1 a2 h02 h12 (k' + 1)).reverse ++ preAcc =
        .h a2 :: (pre.reverse ++ preAcc) := by rw [hpre, List.reverse_append]; simp
    change cancelCommutingAllAux ((repeatBellBlock a0 a1 a2 h02 h12 (k' + 1)).reverse ++ preAcc) _ = _
    rw [hacc]
    have htNone : tryCancelCommAll (.toffoli a0 a1 a2 h02 h12) (.h a2 :: (pre.reverse ++ preAcc)) = none := by
      simp [tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches]
    have hxNone : tryCancelCommAll (.x a2) (.toffoli a0 a1 a2 h02 h12 :: .h a2 :: (pre.reverse ++ preAcc)) = none := by
      simp [tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches, h02.symm, h12.symm]
    simp only [cancelCommutingAllAux, htNone, hxNone]
    have hfin : (QGate.x a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: QGate.h a2 :: (pre.reverse ++ preAcc)).reverse =
        (QGate.h a2 :: (pre.reverse ++ preAcc)).reverse ++ [.toffoli a0 a1 a2 h02 h12, .x a2] := by simp
    rw [hfin, ← hacc]
    simp only [preAcc, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.append_assoc]; rfl

private theorem cancelCommutingAux_repeatBellBlock {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (g : QGate m),
      gatesCommute g (.toffoli a0 a1 a2 h02 h12) = false →
      sameQGate g (.toffoli a0 a1 a2 h02 h12) = false →
      ∀ rest : List (QGate m),
        cancelCommutingAux (g :: rest) (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail) =
          cancelCommutingAux ((repeatBellBlock a0 a1 a2 h02 h12 k).reverse ++ (g :: rest)) tail := by
  intro k; induction k with
  | zero => intro g _ _ rest; simp [repeatBellBlock]
  | succ k ih =>
    intro g hblk hne rest
    have hHblk : tryCancelComm (.h a2) (.toffoli a0 a1 a2 h02 h12 :: g :: rest) = none := by
      simp [tryCancelComm, sameQGate, gatesCommute, gateTouches]
    simp only [repeatBellBlock, List.cons_append, cancelCommutingAux,
      tryCancelComm_toffoli_blocked6 a0 a1 a2 h02 h12 g hblk hne, hHblk]
    rw [ih (.h a2) (by simp [gatesCommute, gateTouches]) (by simp [sameQGate])]
    simp

theorem cancelCommuting_coneTableauWitnessFamily (n : Nat) :
    cancelCommuting (coneTableauWitnessFamily n) = coneTableauWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne6 (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  unfold cancelCommuting cancelCommutingGates coneTableauWitnessFamily
  congr 1; dsimp only
  let preAcc : List (QGate (n + 3)) := [.x a1, .cnot a0 a1 h01, .h a0]
  have hInit : cancelCommutingAux []
      ([.h a0, .cnot a0 a1 h01, .x a1] ++ repeatBellBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .x a2]) =
      cancelCommutingAux preAcc (repeatBellBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .x a2]) := by
    simp [preAcc, cancelCommutingAux, tryCancelComm, sameQGate, gatesCommute, gateTouches, h01]
  change cancelCommutingAux [] _ = _
  rw [hInit]
  change cancelCommutingAux (.x a1 :: [.cnot a0 a1 h01, .h a0]) _ = _
  rw [cancelCommutingAux_repeatBellBlock a0 a1 a2 h02 h12 _ (2 * n) (.x a1)
      (by simp [gatesCommute]) (by simp [sameQGate])]
  cases hn : 2 * n with
  | zero =>
    have hT0 : tryCancelComm (.toffoli a0 a1 a2 h02 h12) preAcc = none := by
      simp [preAcc, tryCancelComm, sameQGate, gatesCommute]
    have hX0 : tryCancelComm (.x a2) (.toffoli a0 a1 a2 h02 h12 :: preAcc) = none := by
      simp [preAcc, tryCancelComm, sameQGate, gatesCommute, gateTouches, h02, h12, h02.symm, h12.symm]
    change cancelCommutingAux ([] ++ preAcc) [.toffoli a0 a1 a2 h02 h12, .x a2] = _
    rw [List.nil_append, cancelCommutingAux, hT0, cancelCommutingAux, hX0, cancelCommutingAux]
    rfl
  | succ k' =>
    obtain ⟨pre, hpre⟩ := repeatBellBlock_last a0 a1 a2 h02 h12 k'
    have hacc : (repeatBellBlock a0 a1 a2 h02 h12 (k' + 1)).reverse ++ preAcc =
        .h a2 :: (pre.reverse ++ preAcc) := by rw [hpre, List.reverse_append]; simp
    change cancelCommutingAux ((repeatBellBlock a0 a1 a2 h02 h12 (k' + 1)).reverse ++ preAcc) _ = _
    rw [hacc]
    have htNone : tryCancelComm (.toffoli a0 a1 a2 h02 h12) (.h a2 :: (pre.reverse ++ preAcc)) = none := by
      simp [tryCancelComm, sameQGate, gatesCommute, gateTouches]
    have hxNone : tryCancelComm (.x a2) (.toffoli a0 a1 a2 h02 h12 :: .h a2 :: (pre.reverse ++ preAcc)) = none := by
      simp [tryCancelComm, sameQGate, gatesCommute, gateTouches, h02.symm, h12.symm]
    simp only [cancelCommutingAux, htNone, hxNone]
    have hfin : (QGate.x a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: QGate.h a2 :: (pre.reverse ++ preAcc)).reverse =
        (QGate.h a2 :: (pre.reverse ++ preAcc)).reverse ++ [.toffoli a0 a1 a2 h02 h12, .x a2] := by simp
    rw [hfin, ← hacc]
    simp only [preAcc, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.append_assoc]; rfl

private theorem elimHCNOTH_repeatBellBlock {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, elimHCNOTH (repeatBellBlock a0 a1 a2 h02 h12 k ++ [.toffoli a0 a1 a2 h02 h12, .x a2]) =
      repeatBellBlock a0 a1 a2 h02 h12 k ++ [.toffoli a0 a1 a2 h02 h12, .x a2] := by
  intro k; induction k with
  | zero => simp [repeatBellBlock, elimHCNOTH]
  | succ k ih =>
    cases k with
    | zero => simp [repeatBellBlock, elimHCNOTH]
    | succ j =>
      have h5 : ∃ g5 g6 rest, repeatBellBlock a0 a1 a2 h02 h12 j ++ [.toffoli a0 a1 a2 h02 h12, .x a2] = g5 :: g6 :: rest := by
        cases j <;> simp [repeatBellBlock]
      obtain ⟨g5, g6, rest, h5⟩ := h5
      simp only [repeatBellBlock, List.cons_append] at ih ⊢
      rw [h5] at ih ⊢
      simp only [elimHCNOTH, matchHCNOTH]
      exact congrArg _ (congrArg _ ih)

private theorem slideCancelHOut_repeatBellBlock {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, slideCancelHOut a2 (repeatBellBlock a0 a1 a2 h02 h12 k ++ [.toffoli a0 a1 a2 h02 h12, .x a2]) =
      repeatBellBlock a0 a1 a2 h02 h12 k ++ [.toffoli a0 a1 a2 h02 h12, .x a2] := by
  intro k; induction k with
  | zero =>
    simp only [repeatBellBlock, List.nil_append]
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]
  | succ k ih =>
    simp only [repeatBellBlock, List.cons_append]
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]
    have hs2 : ∃ suf, splitFirstTouching a2
        (repeatBellBlock a0 a1 a2 h02 h12 k ++ [.toffoli a0 a1 a2 h02 h12, .x a2]) =
        some ([], .toffoli a0 a1 a2 h02 h12, suf) := by
      cases k with
      | zero => exact ⟨[.x a2], by simp [repeatBellBlock, splitFirstTouching, touchesGate]⟩
      | succ j => exact ⟨.h a2 :: (repeatBellBlock a0 a1 a2 h02 h12 j ++ [.toffoli a0 a1 a2 h02 h12, .x a2]),
          by simp [repeatBellBlock, splitFirstTouching, touchesGate]⟩
    obtain ⟨suf, hs2⟩ := hs2
    rw [hs2]; dsimp only; exact congrArg _ ih

theorem reduceH_coneTableauWitnessFamily (n : Nat) :
    reduceH (coneTableauWitnessFamily n) = coneTableauWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne6 (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  unfold reduceH coneTableauWitnessFamily
  congr 1; dsimp only
  let tail := repeatBellBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .x a2]
  have helim : elimHCNOTH ([.h a0, .cnot a0 a1 h01, .x a1] ++ tail) =
      [.h a0, .cnot a0 a1 h01, .x a1] ++ tail := by
    simp only [List.cons_append, List.nil_append]
    have ht := elimHCNOTH_repeatBellBlock a0 a1 a2 h02 h12 (2 * n)
    cases hn : 2 * n with
    | zero =>
      simp [tail, hn, repeatBellBlock, elimHCNOTH, matchHCNOTH]
    | succ k' =>
      rw [hn] at ht
      have h5 : ∃ g5 g6 rest, repeatBellBlock a0 a1 a2 h02 h12 k' ++ [.toffoli a0 a1 a2 h02 h12, .x a2] = g5 :: g6 :: rest := by
        cases k' <;> simp [repeatBellBlock]
      obtain ⟨g5, g6, rest, h5⟩ := h5
      simp only [tail, hn, repeatBellBlock, List.cons_append] at ht ⊢
      rw [h5] at ht ⊢
      simp only [elimHCNOTH, matchHCNOTH]
      exact congrArg _ (congrArg _ (congrArg _ ht))
  have hslide : slideCancelHOut a2 ([.h a0, .cnot a0 a1 h01, .x a1] ++ tail) =
      [.h a0, .cnot a0 a1 h01, .x a1] ++ tail := by
    simp only [List.cons_append, List.nil_append]
    rw [slideCancelHOut]
    have hs0 : splitFirstTouching a0 (.cnot a0 a1 h01 :: .x a1 :: tail) =
        some ([], .cnot a0 a1 h01, .x a1 :: tail) := by simp [splitFirstTouching, touchesGate]
    rw [hs0]; dsimp only; congr 1
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]; congr 1
    exact slideCancelHOut_repeatBellBlock a0 a1 a2 h02 h12 (2 * n)
  have hstrip : stripTrailing a2 ([.h a0, .cnot a0 a1 h01, .x a1] ++ tail) =
      [.h a0, .cnot a0 a1 h01, .x a1] ++ tail := by
    unfold stripTrailing; dsimp [tail]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.append_assoc, dropLeadingNe, QGate.target, beq_self_eq_true, ↓reduceIte,
      List.reverse_reverse]
  change stripTrailing a2 (slideCancelHOut a2 (elimHCNOTH _)) = _
  rw [show ([.h a0, .cnot a0 a1 h01, .x a1] ++ repeatBellBlock a0 a1 a2 h02 h12 (2 * n) ++
      [.toffoli a0 a1 a2 h02 h12, .x a2]) = [.h a0, .cnot a0 a1 h01, .x a1] ++ tail by simp [tail]]
  rw [helim, hslide, hstrip]

private theorem pruneBackwardConeAux_repeatBellBlock_live {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) (live : Fin m → Bool)
    (hTail : pruneBackwardConeAux tail (fun q => decide (q = a2)) = (tail, live))
    (hl0 : live a0 = true) (hl1 : live a1 = true) (hl2 : live a2 = true) :
    ∀ k, pruneBackwardConeAux (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail) (fun q => decide (q = a2)) =
      (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail, live) := by
  have haddH : addTouched (.h a2) live = live := by
    funext w; unfold addTouched; by_cases h : w = a2 <;> simp [h, gateTouches, hl2]
  have haddT : addTouched (.toffoli a0 a1 a2 h02 h12) live = live := by
    funext w; unfold addTouched
    by_cases h0 : w = a0; · subst h0; simp [gateTouches, hl0]
    by_cases h1 : w = a1; · subst h1; simp [gateTouches, hl1]
    by_cases h2 : w = a2; · subst h2; simp [gateTouches, hl2]
    simp [gateTouches, h0, h1, h2]
  intro k; induction k with
  | zero => exact hTail
  | succ k ih =>
    simp only [repeatBellBlock, List.cons_append, pruneBackwardConeAux, ih]
    simp only [gateTouchesLive, hl0, hl1, hl2, Bool.or_self, ↓reduceIte, haddH, haddT]

theorem pruneBackwardCone_coneTableauWitnessFamily (n : Nat) :
    pruneBackwardCone (coneTableauWitnessFamily n) = coneTableauWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne6 (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  unfold pruneBackwardCone pruneBackwardConeGates coneTableauWitnessFamily
  congr 1; dsimp only
  let live0 : Fin (n + 3) → Bool := fun q => decide (q = a2)
  have haddX0 : addTouched (.x a2) live0 = live0 := by
    funext w; unfold addTouched live0; by_cases h : w = a2 <;> simp [h, gateTouches]
  let live3 := addTouched (.toffoli a0 a1 a2 h02 h12) live0
  have hTail : pruneBackwardConeAux [.toffoli a0 a1 a2 h02 h12, .x a2] live0 =
      ([.toffoli a0 a1 a2 h02 h12, .x a2], live3) := by
    simp [pruneBackwardConeAux, gateTouchesLive, live0, haddX0, live3]
  have hl0 : live3 a0 = true := by simp [live3, addTouched, gateTouches]
  have hl1 : live3 a1 = true := by simp [live3, addTouched, gateTouches]
  have hl2 : live3 a2 = true := by simp [live3, addTouched, gateTouches]
  have hadd0 : addTouched (.h a0) live3 = live3 := by funext w; unfold addTouched; by_cases h : w = a0 <;> simp [h, gateTouches, hl0]
  have hadd1 : addTouched (.x a1) live3 = live3 := by funext w; unfold addTouched; by_cases h : w = a1 <;> simp [h, gateTouches, hl1]
  have haddC : addTouched (.cnot a0 a1 h01) live3 = live3 := by
    funext w; unfold addTouched
    by_cases h0 : w = a0; · subst h0; simp [gateTouches, hl0]
    by_cases h1 : w = a1; · subst h1; simp [gateTouches, hl1]
    simp [gateTouches, h0, h1]
  have hBlock := pruneBackwardConeAux_repeatBellBlock_live a0 a1 a2 h02 h12
    [.toffoli a0 a1 a2 h02 h12, .x a2] live3 hTail hl0 hl1 hl2 (2 * n)
  have hAll : pruneBackwardConeAux ([.h a0, .cnot a0 a1 h01, .x a1] ++
      repeatBellBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .x a2]) live0 =
      ([.h a0, .cnot a0 a1 h01, .x a1] ++
      repeatBellBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .x a2], live3) := by
    simp only [List.cons_append, List.nil_append]
    rw [pruneBackwardConeAux, pruneBackwardConeAux, pruneBackwardConeAux, hBlock]
    simp only [gateTouchesLive, hl0, hl1, Bool.or_self, ↓reduceIte, hadd0, hadd1, haddC]
  exact congrArg Prod.fst hAll

theorem normalizeConeH_coneTableauWitnessFamily (n : Nat) :
    normalizeConeH (coneTableauWitnessFamily n) = coneTableauWitnessFamily n := by
  unfold normalizeConeH
  rw [reduceH_coneTableauWitnessFamily, pruneBackwardCone_coneTableauWitnessFamily]

theorem normalizeConeHT_coneTableauWitnessFamily (n : Nat) :
    normalizeConeHT (coneTableauWitnessFamily n) = coneTableauWitnessFamily n := by
  unfold normalizeConeHT reduceHT
  have h1 : ({ ancillas := (coneTableauWitnessFamily n).ancillas
               gates := cancelAdjT (elimZeroCtrl (initZeroMask n (coneTableauWitnessFamily n).ancillas)
                 (coneTableauWitnessFamily n).gates)
               output := (coneTableauWitnessFamily n).output } : QuantumCircuit n) =
             coneTableauWitnessFamily n := by
    have he := elimZeroCtrl_coneTableauWitnessFamily n
    have hc := cancelAdjT_coneTableauWitnessFamily n
    change ({ ancillas := 3,
              gates := cancelAdjT (elimZeroCtrl (initZeroMask n 3) (coneTableauWitnessFamily n).gates),
              output := ⟨2, by omega⟩ } : QuantumCircuit n) =
           { ancillas := 3, gates := (coneTableauWitnessFamily n).gates, output := ⟨2, by omega⟩ }
    congr 1; rw [he]; exact hc
  rw [h1, reduceH_coneTableauWitnessFamily, pruneBackwardCone_coneTableauWitnessFamily]

theorem normalizeConeBasisHT_coneTableauWitnessFamily (n : Nat) :
    normalizeConeBasisHT (coneTableauWitnessFamily n) = coneTableauWitnessFamily n := by
  unfold normalizeConeBasisHT reduceBasisHT
  have hpb : (propBasis (coneTableauWitnessFamily n)).gates = (coneTableauWitnessFamily n).gates := by
    have h := propBasis_coneTableauWitnessFamily n
    exact eq_of_heq (by
      have haux : ∀ (c1 c2 : QuantumCircuit n), c1 = c2 → c1.gates ≍ c2.gates := by
        intro c1 c2 heq; subst heq; exact HEq.rfl
      exact haux _ _ h)
  have h1 : ({ ancillas := (coneTableauWitnessFamily n).ancillas
               gates := cancelAdjT (propBasis (coneTableauWitnessFamily n)).gates
               output := (coneTableauWitnessFamily n).output } : QuantumCircuit n) =
             coneTableauWitnessFamily n := by
    change ({ ancillas := 3,
              gates := cancelAdjT (propBasis (coneTableauWitnessFamily n)).gates,
              output := ⟨2, by omega⟩ } : QuantumCircuit n) =
           { ancillas := 3, gates := (coneTableauWitnessFamily n).gates, output := ⟨2, by omega⟩ }
    congr 1; rw [hpb]; exact cancelAdjT_coneTableauWitnessFamily n
  rw [h1, reduceH_coneTableauWitnessFamily, pruneBackwardCone_coneTableauWitnessFamily]

theorem normalizeConeCommute_coneTableauWitnessFamily (n : Nat) :
    normalizeConeCommute (coneTableauWitnessFamily n) = coneTableauWitnessFamily n := by
  unfold normalizeConeCommute reduceCommuteBasisHT
  rw [propBasis_coneTableauWitnessFamily, cancelCommuting_coneTableauWitnessFamily,
      reduceH_coneTableauWitnessFamily, pruneBackwardCone_coneTableauWitnessFamily]

theorem normalizeConeCascade_coneTableauWitnessFamily (n : Nat) :
    normalizeConeCascade (coneTableauWitnessFamily n) = coneTableauWitnessFamily n := by
  unfold normalizeConeCascade reduceCascade
  rw [propBasis_coneTableauWitnessFamily, cancelCommutingAll_coneTableauWitnessFamily,
      propBasis_coneTableauWitnessFamily, cancelCommutingAll_coneTableauWitnessFamily,
      reduceH_coneTableauWitnessFamily, pruneBackwardCone_coneTableauWitnessFamily]

theorem normalizeConePlus_coneTableauWitnessFamily (n : Nat) :
    normalizeConePlus (coneTableauWitnessFamily n) = coneTableauWitnessFamily n := by
  unfold normalizeConePlus reducePlusCascade
  rw [propPlus_coneTableauWitnessFamily, cancelCommutingAll_coneTableauWitnessFamily,
      propPlus_coneTableauWitnessFamily, cancelCommutingAll_coneTableauWitnessFamily,
      reduceH_coneTableauWitnessFamily, pruneBackwardCone_coneTableauWitnessFamily]

theorem normalizeConeZX_coneTableauWitnessFamily (n : Nat) :
    normalizeConeZX (coneTableauWitnessFamily n) = coneTableauWitnessFamily n := by
  unfold normalizeConeZX reduceZXCascade
  rw [propZX_coneTableauWitnessFamily, cancelCommutingAll_coneTableauWitnessFamily,
      propZX_coneTableauWitnessFamily, cancelCommutingAll_coneTableauWitnessFamily,
      reduceH_coneTableauWitnessFamily, pruneBackwardCone_coneTableauWitnessFamily]

/-! ### Complete Collapse of `coneTableauWitnessFamily` to `[.x a2]` under `normalizeConeTableau` -/

private theorem conjGate_h_untouched {m : Nat} (a2 : Fin m) (P : Pauli m)
    (hx : P.x a2 = false) (hz : P.z a2 = false) :
    conjGate (.h a2) P = P := by
  cases P with
  | mk x z sign =>
    dsimp only at hx hz ⊢
    simp only [conjGate, Pauli.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext w; by_cases h : w = a2
      · subst h; simp [hx, hz]
      · simp [h]
    · funext w; by_cases h : w = a2
      · subst h; simp [hx, hz]
      · simp [h]
    · simp [hx, hz]

private theorem backConj_append6 {m : Nat} (gs1 gs2 : List (QGate m)) (P : Pauli m) :
    backConj (gs1 ++ gs2) P = backConj gs1 (backConj gs2 P) := by
  unfold backConj
  rw [List.reverse_append, List.foldl_append]

private theorem backConj_replicate_h_untouched {m : Nat} (a2 : Fin m) (P : Pauli m)
    (hx : P.x a2 = false) (hz : P.z a2 = false) :
    ∀ k, backConj (List.replicate k (.h a2)) P = P := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', backConj_append6]
    have h1 : backConj [.h a2] P = P := conjGate_h_untouched a2 P hx hz
    rw [h1, ih]

private theorem decideToffoliAction_bell_drop {n : Nat} (k : Nat) :
    let a0 : Fin (n + 3) := ⟨0, by omega⟩
    let a1 : Fin (n + 3) := ⟨1, by omega⟩
    let a2 : Fin (n + 3) := ⟨2, by omega⟩
    let h01 : a0 ≠ a1 := fin3_ne6 (by omega) (by omega) (by omega)
    decideToffoliAction 3 ([.h a0, .cnot a0 a1 h01, .x a1] ++ List.replicate k (.h a2)) a0 a1 a2 = .drop := by
  intro a0 a1 a2 h01
  have h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have hRepZZ : backConj (List.replicate k (.h a2)) (pauliZZ a0 a1) = pauliZZ a0 a1 :=
    backConj_replicate_h_untouched a2 (pauliZZ a0 a1) rfl (by simp [pauliZZ, h02.symm, h12.symm]) k
  have hAB : queryStab 3 ([.h a0, .cnot a0 a1 h01, .x a1] ++ List.replicate k (.h a2)) (pauliZZ a0 a1) = .minus := by
    unfold queryStab
    rw [backConj_append6, hRepZZ]
    let Q := conjGate (.h a0) (conjGate (.cnot a0 a1 h01) (conjGate (.x a1) (pauliZZ a0 a1)))
    have hBack3 : backConj [.h a0, .cnot a0 a1 h01, .x a1] (pauliZZ a0 a1) = Q := rfl
    rw [hBack3]
    have hQx : ∀ w : Fin (n + 3), Q.x w = false := by
      intro w
      by_cases hw0 : w = a0
      · subst hw0; simp [Q, conjGate, pauliZZ, h01, h01.symm]
      · simp [Q, conjGate, pauliZZ, hw0]
    have hQz : ∀ w : Fin (n + 3), 3 ≤ w.val → Q.z w = false := by
      intro w hw
      have hw0 : w ≠ a0 := fun h => by subst h; simp [a0] at hw
      have hw1 : w ≠ a1 := fun h => by subst h; simp [a1] at hw
      simp [Q, conjGate, pauliZZ, hw0, hw1]
    have hQsign : Q.sign = true := by
      simp [Q, conjGate, pauliZZ, h01, h01.symm]
    have hAncZ : isAncillaOnlyZ 3 Q = true := by
      unfold isAncillaOnlyZ; rw [List.all_eq_true]
      intro w _
      simp only [hQx w, Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      by_cases hlt : w.val < 3
      · exact Or.inl hlt
      · exact Or.inr (hQz w (by omega))
    change (if isAncillaOnlyZ 3 Q then if Q.sign then StabQuery.minus else .plus else .unknown) = .minus
    rw [hAncZ, hQsign]; rfl
  unfold decideToffoliAction
  simp only [hAB, ↓reduceIte]
  split
  · rfl
  · split <;> rfl

private theorem tableauElimLoop_repeatBellBlock_drop {n : Nat} :
    let a0 : Fin (n + 3) := ⟨0, by omega⟩
    let a1 : Fin (n + 3) := ⟨1, by omega⟩
    let a2 : Fin (n + 3) := ⟨2, by omega⟩
    let h01 : a0 ≠ a1 := fin3_ne6 (by omega) (by omega) (by omega)
    let h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
    let h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
    ∀ j k,
      tableauElimLoop 3 ([.h a0, .cnot a0 a1 h01, .x a1] ++ List.replicate k (.h a2))
        (repeatBellBlock a0 a1 a2 h02 h12 j ++ [.toffoli a0 a1 a2 h02 h12, .x a2]) =
        List.replicate j (.h a2) ++ [.x a2] := by
  intro a0 a1 a2 h01 h02 h12 j
  induction j with
  | zero =>
    intro k
    simp only [repeatBellBlock, List.nil_append, List.replicate_zero]
    rw [tableauElimLoop, decideToffoliAction_bell_drop k]
    simp [tableauElimLoop]
  | succ j ih =>
    intro k
    change tableauElimLoop 3 ([.h a0, .cnot a0 a1 h01, .x a1] ++ List.replicate k (.h a2))
      (.toffoli a0 a1 a2 h02 h12 :: .h a2 :: (repeatBellBlock a0 a1 a2 h02 h12 j ++ [.toffoli a0 a1 a2 h02 h12, .x a2])) =
      .h a2 :: (List.replicate j (.h a2) ++ [.x a2])
    rw [tableauElimLoop, decideToffoliAction_bell_drop k]; dsimp only
    rw [tableauElimLoop]
    have hAcc : (([.h a0, .cnot a0 a1 h01, .x a1] : List (QGate (n + 3))) ++ List.replicate k (.h a2)) ++ [.h a2] =
        [.h a0, .cnot a0 a1 h01, .x a1] ++ List.replicate (k + 1) (.h a2) := by
      rw [List.append_assoc, ← List.replicate_succ']
    rw [hAcc, ih (k + 1)]

theorem tableauElim_coneTableauWitnessFamily (n : Nat) :
    tableauElim (coneTableauWitnessFamily n) =
      { ancillas := 3
        gates := [.h ⟨0, by omega⟩, .cnot ⟨0, by omega⟩ ⟨1, by omega⟩ (fin3_ne6 (by omega) (by omega) (by omega)),
                  .x ⟨1, by omega⟩] ++
                 List.replicate (2 * n) (.h ⟨2, by omega⟩) ++
                 [.x ⟨2, by omega⟩]
        output := ⟨2, by omega⟩ } := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne6 (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  unfold tableauElim tableauElimGates coneTableauWitnessFamily
  congr 1; dsimp only
  simp only [List.cons_append, List.nil_append]
  rw [tableauElimLoop, tableauElimLoop, tableauElimLoop]
  have hAcc : ((([] : List (QGate (n + 3))) ++ [.h a0]) ++ [.cnot a0 a1 h01]) ++ [.x a1] =
      [.h a0, .cnot a0 a1 h01, .x a1] ++ List.replicate 0 (.h a2) := by simp
  rw [hAcc, tableauElimLoop_repeatBellBlock_drop (2 * n) 0]

private theorem propZXGates_replicate_h_even {m : Nat} (a2 : Fin m) :
    ∀ k (s : Fin m → WireState5), s a2 = .zero →
      propZXGates s (List.replicate (2 * k) (.h a2) ++ [.x a2]) =
        List.replicate (2 * k) (.h a2) ++ [.x a2] := by
  intro k; induction k with
  | zero =>
    intro s h2
    simp [propZXGates, h2]
  | succ k ih =>
    intro s h2
    have h2eq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2eq, List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append, propZXGates]
    have hhh : hadState5 (hadState5 s a2) a2 = s := by
      funext w; unfold hadState5 updState5
      by_cases h : w = a2
      · subst h; simp [h2, WireState5.had]
      · simp [h]
    rw [hhh, ih s h2]

private theorem cancelCommutingAllAux_replicate_h_even {m : Nat} (a2 : Fin m) (acc tail : List (QGate m))
    (hNoH : tryCancelCommAll (.h a2) acc = none) :
    ∀ k, cancelCommutingAllAux acc (List.replicate (2 * k) (.h a2) ++ tail) =
      cancelCommutingAllAux acc tail := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    have h2eq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2eq, List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append]
    rw [cancelCommutingAllAux, hNoH, cancelCommutingAllAux]
    have hHit : tryCancelCommAll (.h a2) (.h a2 :: acc) = some acc := by
      simp [tryCancelCommAll, sameQGateAll]
    simp only [hHit]; exact ih

theorem normalizeConeTableau_coneTableauWitnessFamily (n : Nat) :
    normalizeConeTableau (coneTableauWitnessFamily n) =
      { ancillas := 3, gates := [.x ⟨2, by omega⟩], output := ⟨2, by omega⟩ } := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne6 (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  unfold normalizeConeTableau normalizeConeZX reduceZXCascade
  rw [tableauElim_coneTableauWitnessFamily n]
  let c1 : QuantumCircuit n :=
    { ancillas := 3
      gates := [.h a0, .cnot a0 a1 h01, .x a1] ++ List.replicate (2 * n) (.h a2) ++ [.x a2]
      output := a2 }
  let c2 : QuantumCircuit n :=
    { ancillas := 3
      gates := [.h a0, .cnot a0 a1 h01, .x a1, .x a2]
      output := a2 }
  have hProp1 : propZX c1 = c1 := by
    unfold propZX c1; congr 1; dsimp only
    simp only [List.cons_append, List.append_assoc]
    let s0 := initMask5 n 3
    have ha0_0 : s0 a0 = .zero := by simp [s0, initMask5, a0]
    have ha1_0 : s0 a1 = .zero := by simp [s0, initMask5, a1]
    have ha2_0 : s0 a2 = .zero := by simp [s0, initMask5, a2]
    let s1 := hadState5 s0 a0
    have hs1_0 : s1 a0 = .plus := by simp [s1, hadState5, updState5, ha0_0, WireState5.had]
    have hs1_1 : s1 a1 = .zero := by simp [s1, hadState5, updState5, h01.symm, ha1_0]
    let s2 := flipState5 (keepMinusState5 (dirtyState5 s1 a0) a1) a1
    have hs2_2 : s2 a2 = .zero := by
      simp [s2, flipState5, keepMinusState5, dirtyState5, updState5, s1, hadState5, h02.symm, h12.symm, ha2_0]
    have hkm1 : (keepMinusState5 (dirtyState5 s1 a0) a1) a1 = .unknown := by
      simp [keepMinusState5, dirtyState5, updState5, h01.symm, hs1_1, WireState5.keepMinus]
    rw [propZXGates]
    change _ :: propZXGates s1 _ = _
    rw [propZXGates, hs1_0, hs1_1]; dsimp only
    rw [propZXGates, hkm1]; dsimp only
    exact congrArg _ (congrArg _ (congrArg _ (propZXGates_replicate_h_even a2 n s2 hs2_2)))
  have hCanc1 : cancelCommutingAll c1 = c2 := by
    unfold cancelCommutingAll cancelCommutingAllGates c1 c2; congr 1; dsimp only
    simp only [List.cons_append, List.append_assoc]
    let preAcc : List (QGate (n + 3)) := [.x a1, .cnot a0 a1 h01, .h a0]
    have hInit : cancelCommutingAllAux []
        (.h a0 :: .cnot a0 a1 h01 :: .x a1 :: (List.replicate (2 * n) (.h a2) ++ [.x a2])) =
        cancelCommutingAllAux preAcc (List.replicate (2 * n) (.h a2) ++ [.x a2]) := by
      simp [preAcc, cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches, h01]
    have hNoH : tryCancelCommAll (.h a2) preAcc = none := by
      simp [preAcc, tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches, h02, h02.symm, h12.symm]
    have hNoX : tryCancelCommAll (.x a2) preAcc = none := by
      simp [preAcc, tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches, h02, h12, h02.symm]
    change cancelCommutingAllAux [] (.h a0 :: .cnot a0 a1 h01 :: .x a1 :: (List.replicate (2 * n) (.h a2) ++ [.x a2])) = _
    rw [hInit, cancelCommutingAllAux_replicate_h_even a2 preAcc [.x a2] hNoH n]
    simp only [cancelCommutingAllAux, hNoX]; rfl
  have hProp2 : propZX c2 = c2 := by unfold propZX c2; congr 1
  have hCanc2 : cancelCommutingAll c2 = c2 := by unfold cancelCommutingAll cancelCommutingAllGates c2; congr 1
  have hRed2 : reduceH c2 = c2 := by
    unfold reduceH c2; congr 1; dsimp only
    have helim : elimHCNOTH [.h a0, .cnot a0 a1 h01, .x a1, .x a2] = [.h a0, .cnot a0 a1 h01, .x a1, .x a2] := by
      simp [elimHCNOTH]
    have hslide : slideCancelHOut a2 [.h a0, .cnot a0 a1 h01, .x a1, .x a2] = [.h a0, .cnot a0 a1 h01, .x a1, .x a2] := by
      rw [slideCancelHOut]
      have hs0 : splitFirstTouching a0 [.cnot a0 a1 h01, .x a1, .x a2] =
          some ([], .cnot a0 a1 h01, [.x a1, .x a2]) := by simp [splitFirstTouching, touchesGate]
      rw [hs0]; dsimp only; congr 1
      rw [slideCancelHOut]; congr 1
      rw [slideCancelHOut]; congr 1
      rw [slideCancelHOut]; congr 1
      rw [slideCancelHOut]
    have hstrip : stripTrailing a2 [.h a0, .cnot a0 a1 h01, .x a1, .x a2] = [.h a0, .cnot a0 a1 h01, .x a1, .x a2] := by
      simp [stripTrailing, dropLeadingNe, QGate.target]
    change stripTrailing a2 (slideCancelHOut a2 (elimHCNOTH [.h a0, .cnot a0 a1 h01, .x a1, .x a2])) = _
    rw [helim, hslide, hstrip]
  have hPrune2 : pruneBackwardCone c2 = { ancillas := 3, gates := [.x a2], output := a2 } := by
    unfold pruneBackwardCone pruneBackwardConeGates c2; congr 1
  change pruneBackwardCone (reduceH (cancelCommutingAll (propZX (cancelCommutingAll (propZX c1))))) = _
  rw [hProp1, hCanc1, hProp2, hCanc2, hRed2, hPrune2]

theorem normalizeConeTableau_coneTableauWitnessFamily_postHToffoli (n : Nat) :
    postHToffoliCount (normalizeConeTableau (coneTableauWitnessFamily n)) = 0 := by
  rw [normalizeConeTableau_coneTableauWitnessFamily n]
  simp [postHToffoliCount, splitAtFirstH, toffoliCount]

theorem normalizeConeTableau_coneTableauWitnessFamily_hCount (n : Nat) :
    hCount (normalizeConeTableau (coneTableauWitnessFamily n)).gates = 0 := by
  rw [normalizeConeTableau_coneTableauWitnessFamily n]
  simp [hCount]

private theorem sumOver_zero_local6 : ∀ (k : Nat), sumOver k (fun _ : Bits k => (0 : Nat)) = 0
  | 0 => rfl
  | k + 1 => by simp [sumOver, sumOver_zero_local6 k]

private theorem sumOver_indicator_local6 :
    ∀ (k : Nat) (t : Bits k) (P : Bits k → Bool),
      sumOver k (fun bs => if bs = t then (if P bs then 1 else 0) else 0) = if P t then 1 else 0
  | 0, t, P => by
    cases t
    simp [sumOver]
  | k + 1, t, P => by
    cases t with
    | cons b rest =>
      simp only [sumOver]
      cases b with
      | false =>
        have htrue : sumOver k (fun bs =>
            if Bits.cons true bs = Bits.cons false rest then (if P (Bits.cons true bs) then 1 else 0) else 0) = 0 := by
          have hc : sumOver k (fun bs =>
              if Bits.cons true bs = Bits.cons false rest then (if P (Bits.cons true bs) then 1 else 0) else 0) =
              sumOver k (fun _ : Bits k => (0 : Nat)) := sumOver_congr (fun bs => by simp)
          rw [hc, sumOver_zero_local6]
        rw [htrue, Nat.add_zero]
        have hfalse : sumOver k (fun bs =>
            if Bits.cons false bs = Bits.cons false rest then (if P (Bits.cons false bs) then 1 else 0) else 0) =
            sumOver k (fun bs => if bs = rest then (if P (Bits.cons false bs) then 1 else 0) else 0) := by
          apply sumOver_congr; intro bs; simp
        rw [hfalse, sumOver_indicator_local6 k rest (fun bs => P (Bits.cons false bs))]
      | true =>
        have hfalse : sumOver k (fun bs =>
            if Bits.cons false bs = Bits.cons true rest then (if P (Bits.cons false bs) then 1 else 0) else 0) = 0 := by
          have hc : sumOver k (fun bs =>
              if Bits.cons false bs = Bits.cons true rest then (if P (Bits.cons false bs) then 1 else 0) else 0) =
              sumOver k (fun _ : Bits k => (0 : Nat)) := sumOver_congr (fun bs => by simp)
          rw [hc, sumOver_zero_local6]
        rw [hfalse, Nat.zero_add]
        have htrue : sumOver k (fun bs =>
            if Bits.cons true bs = Bits.cons true rest then (if P (Bits.cons true bs) then 1 else 0) else 0) =
            sumOver k (fun bs => if bs = rest then (if P (Bits.cons true bs) then 1 else 0) else 0) := by
          apply sumOver_congr; intro bs; simp
        rw [htrue, sumOver_indicator_local6 k rest (fun bs => P (Bits.cons true bs))]

theorem coneTableauWitnessFamily_decides :
    DecidesQuantum coneTableauWitnessFamily coneTableauWitnessLang := by
  intro x
  let n := x.length
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have hiff := normalizeConeTableau_accepts_iff (coneTableauWitnessFamily n) (Bits.ofList x)
  constructor
  · intro _
    apply hiff.1.mp
    rw [normalizeConeTableau_coneTableauWitnessFamily n]
    show accepts (applyQGate (.x a2) (basisState ((Bits.ofList x).padZeros 3))) a2
    unfold accepts acceptWeight
    have hH : (applyQGate (.x a2) (basisState ((Bits.ofList x).padZeros 3))).hadamards = 0 := rfl
    rw [hH]
    let s0 : Bits (n + 3) := (Bits.ofList x).padZeros 3
    have hget0 : s0.get a2 = false := by
      have h := LHC.Bits.get_padZeros (Bits.ofList x) 3 2 (by omega)
      simpa [s0, a2] using h
    have hget1 : (s0.flip a2).get a2 = true := by
      rw [LHC.Bits.get_flip]; simp [hget0]
    have hsum : sumOver (n + 3) (fun bs =>
        if bs.get a2 then ((applyQGate (.x a2) (basisState s0)).amp bs).natAbs ^ 2 else 0) = 1 := by
      have hcongr : sumOver (n + 3) (fun bs =>
          if bs.get a2 then ((applyQGate (.x a2) (basisState s0)).amp bs).natAbs ^ 2 else 0) =
          sumOver (n + 3) (fun bs => if bs = s0.flip a2 then (if bs.get a2 then 1 else 0) else 0) := by
        apply sumOver_congr; intro bs
        simp only [applyQGate, basisState]
        have hflip : (bs.flip a2 = s0) ↔ (bs = s0.flip a2) := by
          constructor
          · intro h; rw [← h, Bits.flip_flip]
          · intro h; rw [h, Bits.flip_flip]
        by_cases hb : bs = s0.flip a2
        · subst hb; simp [Bits.flip_flip]
        · have hb' : bs.flip a2 ≠ s0 := fun h => hb (hflip.mp h)
          simp [hb, hb']
      rw [hcongr, sumOver_indicator_local6, hget1]; rfl
    change 3 * sumOver (n + 3) (fun bs =>
        if bs.get a2 then ((applyQGate (.x a2) (basisState s0)).amp bs).natAbs ^ 2 else 0) ≥ 2 * 2 ^ 0
    rw [hsum]; decide
  · intro hFalse
    exact False.elim (hFalse trivial)

theorem coneTableauWitnessFamily_anc_poly :
    PolyBounded (fun n => (coneTableauWitnessFamily n).ancillas) :=
  PolyBounded.const 3

theorem coneTableauWitnessFamily_gates_poly :
    PolyBounded (fun n => (coneTableauWitnessFamily n).gates.length) := by
  refine ⟨10, 1, fun n => ?_⟩
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne6 (by omega) (by omega) (by omega)
  have hlen : (coneTableauWitnessFamily n).gates.length = 4 * n + 5 := by
    unfold coneTableauWitnessFamily; dsimp only
    rw [List.length_append, List.length_append, (repeatBellBlock_counts a0 a1 a2 h02 h12 (2 * n)).2.2]
    simp; omega
  simp only [hlen, Nat.pow_one]; omega

/-! ### P-Uniformity of `coneTableauWitnessFamily` -/

theorem coneTableauWitnessFamily_pUniform : PUniformQuantum coneTableauWitnessFamily := by
  let emitConst : Nat → Stmt NR := fun v =>
    .seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))
  let emitH : Nat → Stmt NR := fun w =>
    .seq (.emit .gH) (.seq (emitConst w) (.emit .sep))
  let emitX : Nat → Stmt NR := fun w =>
    .seq (.emit .gX) (.seq (emitConst w) (.emit .sep))
  let emitCNOT01 : Stmt NR :=
    .seq (.emit .gCNOT) (.seq (emitConst 0) (.seq (.emit .sep) (.seq (emitConst 1) (.emit .sep))))
  let emitT012 : Stmt NR :=
    .seq (.emit .gToffoli)
      (.seq (emitConst 0) (.seq (.emit .sep)
        (.seq (emitConst 1) (.seq (.emit .sep)
          (.seq (emitConst 2) (.emit .sep))))))
  let emitBlock : Stmt NR := .seq emitT012 (emitH 2)
  let emit2Blocks : Stmt NR := .seq emitBlock emitBlock
  let prog : Stmt NR :=
    .seq (emitConst 3) (.seq (.emit .sep)
      (.seq (emitConst 2) (.seq (.emit .sep)
        (.seq (emitH 0) (.seq emitCNOT01 (.seq (emitX 1)
          (.seq (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) emit2Blocks))
            (.seq emitT012 (emitX 2)))))))))
  have hEmitConst : ∀ (v : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 → v ≤ 10 →
      Runs (k := NR) [] (emitConst v) ρ p ρ p (cb 10 350 2) (encodeNat v) := by
    intro v ρ p hc htmp hv
    have r1 := setE_spec (w := []) 10 rCTmp (by decide) (.const v)
      ⟨fun r hr => by simp [Ex.regs] at hr, by simp [Ex.need]⟩
      ρ p hc (by simp [Ex.AllLe, hv]) (by omega)
    let ρ1 := setR ρ rCTmp v
    have hc1 : Clean ρ1 := hc.setR rCTmp (by decide) v
    have r2 := emitN_spec (w := []) 10 rCTmp (by decide) (by decide) ρ1 p
      (hc1 rEy (by decide)) (hc1 rEq (by decide)) (hc1 rEb (by decide)) (hc1 rEt (by decide))
      (by simp [ρ1, hv])
    have r3 := clear_spec (w := []) rCTmp ρ1 p
    have hclr : setR ρ1 rCTmp 0 = ρ := by
      simp only [ρ1, setR_setR]; exact setR_of_eq ρ rCTmp 0 htmp
    rw [hclr] at r3
    have hall := r1.seq (r2.seq r3)
    have hOut : [] ++ (encodeNat (ρ1 rCTmp) ++ []) = encodeNat v := by simp [ρ1]
    rw [hOut] at hall
    exact hall.mono (by unfold cb; simp only [Ex.cc, Ex.dd, ρ1, setR_same, Nat.zero_max, Nat.pow_one]; omega)
  have hEmitH : ∀ (n w : Nat) (hw : w < n + 3) (hw10 : w ≤ 10) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] (emitH w) ρ p ρ p (cb 10 400 2)
        (encodeQuantumGate (.h ⟨w, hw⟩ : QGate (n + 3))) := by
    intro n w hw hw10 ρ p hc htmp
    have hall := (Runs.emit (k := NR) (w := []) .gH ρ p).seq
      ((hEmitConst w ρ p hc htmp hw10).seq (Runs.emit .sep ρ p))
    have hout : [.gH] ++ (encodeNat w ++ [.sep]) = encodeQuantumGate (.h ⟨w, hw⟩ : QGate (n + 3)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall; exact hall.mono (by unfold cb; omega)
  have hEmitX : ∀ (n w : Nat) (hw : w < n + 3) (hw10 : w ≤ 10) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] (emitX w) ρ p ρ p (cb 10 400 2)
        (encodeQuantumGate (.x ⟨w, hw⟩ : QGate (n + 3))) := by
    intro n w hw hw10 ρ p hc htmp
    have hall := (Runs.emit (k := NR) (w := []) .gX ρ p).seq
      ((hEmitConst w ρ p hc htmp hw10).seq (Runs.emit .sep ρ p))
    have hout : [.gX] ++ (encodeNat w ++ [.sep]) = encodeQuantumGate (.x ⟨w, hw⟩ : QGate (n + 3)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall; exact hall.mono (by unfold cb; omega)
  have hEmitCNOT : ∀ (n : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] emitCNOT01 ρ p ρ p (cb 10 800 2)
        (encodeQuantumGate (.cnot ⟨0, by omega⟩ ⟨1, by omega⟩ (fin3_ne6 (by omega) (by omega) (by omega)) : QGate (n + 3))) := by
    intro n ρ p hc htmp
    have hall := (Runs.emit (k := NR) (w := []) .gCNOT ρ p).seq
      ((hEmitConst 0 ρ p hc htmp (by omega)).seq
        ((Runs.emit .sep ρ p).seq
          ((hEmitConst 1 ρ p hc htmp (by omega)).seq (Runs.emit .sep ρ p))))
    have hout : [.gCNOT] ++ (encodeNat 0 ++ ([.sep] ++ (encodeNat 1 ++ [.sep]))) =
        encodeQuantumGate (.cnot ⟨0, by omega⟩ ⟨1, by omega⟩ (fin3_ne6 (by omega) (by omega) (by omega)) : QGate (n + 3)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall; exact hall.mono (by unfold cb; omega)
  have hEmitT : ∀ (n : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] emitT012 ρ p ρ p (cb 10 1200 2)
        (encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne6 (by omega) (by omega) (by omega)) (fin3_ne6 (by omega) (by omega) (by omega)) : QGate (n + 3))) := by
    intro n ρ p hc htmp
    have hall := (Runs.emit (k := NR) (w := []) .gToffoli ρ p).seq
      ((hEmitConst 0 ρ p hc htmp (by omega)).seq
        ((Runs.emit .sep ρ p).seq
          ((hEmitConst 1 ρ p hc htmp (by omega)).seq
            ((Runs.emit .sep ρ p).seq
              ((hEmitConst 2 ρ p hc htmp (by omega)).seq (Runs.emit .sep ρ p))))))
    have hout : [.gToffoli] ++ (encodeNat 0 ++ ([.sep] ++ (encodeNat 1 ++ ([.sep] ++ (encodeNat 2 ++ [.sep]))))) =
        encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne6 (by omega) (by omega) (by omega)) (fin3_ne6 (by omega) (by omega) (by omega)) : QGate (n + 3)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall; exact hall.mono (by unfold cb; omega)
  have hEmitBlock : ∀ (n : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] emitBlock ρ p ρ p (cb 10 1700 2)
        (encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne6 (by omega) (by omega) (by omega)) (fin3_ne6 (by omega) (by omega) (by omega)),
          .h ⟨2, by omega⟩]) := by
    intro n ρ p hc htmp
    have hall := (hEmitT n ρ p hc htmp).seq (hEmitH n 2 (by omega) (by omega) ρ p hc htmp)
    have hout : encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne6 (by omega) (by omega) (by omega)) (fin3_ne6 (by omega) (by omega) (by omega)) : QGate (n + 3)) ++
        encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) =
        encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne6 (by omega) (by omega) (by omega)) (fin3_ne6 (by omega) (by omega) (by omega)),
          .h ⟨2, by omega⟩] := by simp [encodeQuantumGates]
    rw [hout] at hall; exact hall.mono (by unfold cb; omega)
  have hLoop : ∀ (n k : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 → ρ (0 : Rg) = k →
      Runs (k := NR) [] (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) emit2Blocks))
        ρ p (setR ρ (0 : Rg) 0) p (k * (cb 10 3500 2) + 2)
        (encodeQuantumGates (m := n + 3) (repeatBellBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne6 (by omega) (by omega) (by omega)) (fin3_ne6 (by omega) (by omega) (by omega)) (2 * k))) := by
    intro n k; induction k with
    | zero =>
      intro ρ p _ _ h0
      have hEq : setR ρ (0 : Rg) 0 = ρ := setR_of_eq ρ (0 : Rg) 0 h0
      rw [hEq]; simp [repeatBellBlock, encodeQuantumGates]
      exact ⟨2, Nat.le_refl _, .whileZ h0⟩
    | succ k ih =>
      intro ρ p hc htmp hk
      have hNZ : ρ (0 : Rg) ≠ 0 := by omega
      have rDec := Runs.dec (w := []) (0 : Rg) ρ p
      let ρ1 := setR ρ (0 : Rg) k
      have hDecEq : setR ρ (0 : Rg) (ρ (0 : Rg) - 1) = ρ1 := by simp [ρ1, hk]
      rw [hDecEq] at rDec
      have hc1 : Clean ρ1 := hc.setR (0 : Rg) (by decide) k
      have htmp1 : ρ1 rCTmp = 0 := by dsimp [ρ1]; rw [setR_other _ _ (by decide)]; exact htmp
      have rBody := rDec.seq ((hEmitBlock n ρ1 p hc1 htmp1).seq (hEmitBlock n ρ1 p hc1 htmp1))
      have rRest := ih ρ1 p hc1 htmp1 (by simp [ρ1])
      have hSet0 : setR ρ1 (0 : Rg) 0 = setR ρ (0 : Rg) 0 := by simp [ρ1]
      rw [hSet0] at rRest
      obtain ⟨c1, hc1', he1⟩ := rBody
      obtain ⟨c2, hc2', he2⟩ := rRest
      have hOut : ([] ++ (encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne6 (by omega) (by omega) (by omega)) (fin3_ne6 (by omega) (by omega) (by omega)), .h ⟨2, by omega⟩] ++
          encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne6 (by omega) (by omega) (by omega)) (fin3_ne6 (by omega) (by omega) (by omega)), .h ⟨2, by omega⟩])) ++
          encodeQuantumGates (m := n + 3) (repeatBellBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne6 (by omega) (by omega) (by omega)) (fin3_ne6 (by omega) (by omega) (by omega)) (2 * k)) =
          encodeQuantumGates (m := n + 3) (repeatBellBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne6 (by omega) (by omega) (by omega)) (fin3_ne6 (by omega) (by omega) (by omega)) (2 * (k + 1))) := by
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2]
        simp [repeatBellBlock, encodeQuantumGates, List.append_assoc]
      refine Runs.out (⟨c1 + c2 + 4, ?_, .whileS hNZ he1 he2⟩ : Runs _ _ _ _ _ _ ((k + 1) * cb 10 3500 2 + 2) _) hOut
      rw [Nat.succ_mul]; unfold cb at hc1' hc2' ⊢; omega
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hcost : PolyBounded (fun n => n * cb 10 3500 2 + cb 10 5000 2) :=
    PolyBounded.add
      (PolyBounded.mul hn (PolyBounded.const (cb 10 3500 2)))
      (PolyBounded.const (cb 10 5000 2))
  unfold PUniformQuantum
  refine polyTime_compose polyTimeComputable_nil prog
    (fun n => encodeQuantumCircuit (coneTableauWitnessFamily n))
    (fun n => n * cb 10 3500 2 + cb 10 5000 2) hcost ?_
  intro n
  let ρ0 := regs0 NR n
  have hc0 : Clean ρ0 := regs0_clean n
  have htmp0 : ρ0 rCTmp = 0 := regs0_ne_zero n rCTmp (by decide)
  have hN0 : ρ0 (0 : Rg) = n := rfl
  let ρ1 := setR ρ0 (0 : Rg) 0
  have hc1 : Clean ρ1 := hc0.setR (0 : Rg) (by decide) 0
  have htmp1 : ρ1 rCTmp = 0 := by dsimp [ρ1]; rw [setR_other _ _ (by decide)]; exact htmp0
  have rAll :=
    (hEmitConst 3 ρ0 0 hc0 htmp0 (by omega)).seq
      ((Runs.emit .sep ρ0 0).seq
        ((hEmitConst 2 ρ0 0 hc0 htmp0 (by omega)).seq
          ((Runs.emit .sep ρ0 0).seq
            ((hEmitH n 0 (by omega) (by omega) ρ0 0 hc0 htmp0).seq
              ((hEmitCNOT n ρ0 0 hc0 htmp0).seq
                ((hEmitX n 1 (by omega) (by omega) ρ0 0 hc0 htmp0).seq
                  ((hLoop n n ρ0 0 hc0 htmp0 hN0).seq
                    ((hEmitT n ρ1 0 hc1 htmp1).seq
                      (hEmitX n 2 (by omega) (by omega) ρ1 0 hc1 htmp1)))))))))
  obtain ⟨c, hc, he⟩ := rAll
  refine ⟨ρ1, 0, c, ?_, ?_⟩
  · have hcb : cb 10 350 2 + (1 + (cb 10 350 2 + (1 + (cb 10 400 2 + (cb 10 800 2 +
        (cb 10 400 2 + (2 + (cb 10 1200 2 + cb 10 400 2)))))))) ≤ cb 10 5000 2 := by unfold cb; omega
    omega
  · have hOut : encodeNat 3 ++ ([.sep] ++ (encodeNat 2 ++ ([.sep] ++
        (encodeQuantumGate (.h ⟨0, by omega⟩ : QGate (n + 3)) ++
        (encodeQuantumGate (.cnot ⟨0, by omega⟩ ⟨1, by omega⟩ (fin3_ne6 (by omega) (by omega) (by omega)) : QGate (n + 3)) ++
        (encodeQuantumGate (.x ⟨1, by omega⟩ : QGate (n + 3)) ++
        (encodeQuantumGates (m := n + 3) (repeatBellBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne6 (by omega) (by omega) (by omega)) (fin3_ne6 (by omega) (by omega) (by omega)) (2 * n)) ++
        (encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne6 (by omega) (by omega) (by omega)) (fin3_ne6 (by omega) (by omega) (by omega)) : QGate (n + 3)) ++
         encodeQuantumGate (.x ⟨2, by omega⟩ : QGate (n + 3)))))))))) =
        encodeQuantumCircuit (coneTableauWitnessFamily n) := by
      simp [encodeQuantumCircuit, coneTableauWitnessFamily, encodeHeader, encodeQuantumGates_append,
        encodeQuantumGates, List.append_assoc]
    rw [hOut] at he; exact he

/-- **STRICT-SEPARATION WITNESS THEOREM (PROVED, ZERO `sorry`).**
    `normalizeConeTableau` strictly beats `LogHadamard`, `LogToffoli`, `SplitLogToffoli`,
    `normalizeConeH`, `normalizeConeHT`, `normalizeConeBasisHT`, `normalizeConeCommute`,
    `normalizeConeCascade`, `normalizeConePlus`, AND `normalizeConeZX` simultaneously on the
    explicit P-uniform poly-size entangled Bell-pair family `coneTableauWitnessFamily`,
    collapsing it to `0` Toffolis and `0` Hadamards and placing its language in `UniformP`. -/
theorem coneTableauWitnessFamily_strict_separation :
    PUniformQuantum coneTableauWitnessFamily ∧
    PolyBounded (fun n => (coneTableauWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (coneTableauWitnessFamily n).gates.length) ∧
    DecidesQuantum coneTableauWitnessFamily coneTableauWitnessLang ∧
    ¬ LogHadamard coneTableauWitnessFamily ∧
    ¬ LogToffoli coneTableauWitnessFamily ∧
    ¬ SplitLogToffoli coneTableauWitnessFamily ∧
    ¬ LogHadamard (fun n => normalizeConeH (coneTableauWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeH (coneTableauWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeHT (coneTableauWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeHT (coneTableauWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeBasisHT (coneTableauWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeBasisHT (coneTableauWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeCommute (coneTableauWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeCommute (coneTableauWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeCascade (coneTableauWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeCascade (coneTableauWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConePlus (coneTableauWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConePlus (coneTableauWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeZX (coneTableauWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeZX (coneTableauWitnessFamily n)) ∧
    SplitLogToffoli (fun n => normalizeConeTableau (coneTableauWitnessFamily n)) ∧
    LogHadamard (fun n => normalizeConeTableau (coneTableauWitnessFamily n)) ∧
    UniformP coneTableauWitnessLang := by
  have hNoLog : ∀ (g : Nat → Nat), (∀ n, 1 ≤ n → 2 * n ≤ g n) →
      ¬ ∃ c d, ∀ n, g n ≤ c * Nat.log2 n + d := by
    rintro g hg ⟨c, d, hbd⟩
    have hlin : ∀ t, 2 * t + 1 ≤ 2 ^ (t + 4) := by
      intro t; induction t with
      | zero => decide
      | succ t iht =>
        rw [show t + 1 + 4 = (t + 4) + 1 by omega, Nat.pow_succ]
        have h2 : 2 ≤ 2 ^ (t + 4) := by
          have h := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ t + 4)
          simpa using h
        omega
    have hquad : ∀ m, m * m < 2 ^ (m + 4) := by
      intro m; induction m with
      | zero => decide
      | succ m ih =>
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.pow_succ]
        have hsq : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        have := hlin m
        omega
    have hq2 : (c + d + 8) * (c + d + 8) < 2 ^ (c + d + 12) := hquad (c + d + 8)
    have hpos : 1 ≤ 2 ^ (c + d + 12) := Nat.one_le_pow _ _ (by omega)
    have hspec2 := hbd (2 ^ (c + d + 12))
    have hge := hg (2 ^ (c + d + 12)) hpos
    rw [Nat.log2_two_pow] at hspec2
    have hbd3 : c * (c + d + 12) + d ≤ (c + d + 8) * (c + d + 8) := by
      have h1 : c * (c + d + 12) = c * (c + d + 8) + c * 4 := Nat.mul_add c (c + d + 8) 4
      have h2 : (c + 5) * (c + d + 8) = c * (c + d + 8) + 5 * (c + d + 8) := Nat.add_mul c 5 (c + d + 8)
      have h3 : (c + 5) * (c + d + 8) ≤ (c + d + 8) * (c + d + 8) := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hNotLogH : ¬ LogHadamard coneTableauWitnessFamily :=
    hNoLog (fun n => hCount (coneTableauWitnessFamily n).gates) (fun n _ => by
      have := (coneTableauWitnessFamily_counts n).1; omega)
  have hNotLogT : ¬ LogToffoli coneTableauWitnessFamily :=
    hNoLog (fun n => toffoliCount (coneTableauWitnessFamily n).gates) (fun n _ => by
      have := (coneTableauWitnessFamily_counts n).2.1; omega)
  have hNotSplit : ¬ SplitLogToffoli coneTableauWitnessFamily :=
    hNoLog (fun n => postHToffoliCount (coneTableauWitnessFamily n)) (fun n _ => by
      have := (coneTableauWitnessFamily_counts n).2.2; omega)
  have hNotConeH_LogH : ¬ LogHadamard (fun n => normalizeConeH (coneTableauWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeH (coneTableauWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeH_coneTableauWitnessFamily n]; have := (coneTableauWitnessFamily_counts n).1; omega)
  have hNotConeH_Split : ¬ SplitLogToffoli (fun n => normalizeConeH (coneTableauWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeH (coneTableauWitnessFamily n))) (fun n _ => by
      rw [normalizeConeH_coneTableauWitnessFamily n]; have := (coneTableauWitnessFamily_counts n).2.2; omega)
  have hNotConeHT_LogH : ¬ LogHadamard (fun n => normalizeConeHT (coneTableauWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeHT (coneTableauWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeHT_coneTableauWitnessFamily n]; have := (coneTableauWitnessFamily_counts n).1; omega)
  have hNotConeHT_Split : ¬ SplitLogToffoli (fun n => normalizeConeHT (coneTableauWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeHT (coneTableauWitnessFamily n))) (fun n _ => by
      rw [normalizeConeHT_coneTableauWitnessFamily n]; have := (coneTableauWitnessFamily_counts n).2.2; omega)
  have hNotConeBasis_LogH : ¬ LogHadamard (fun n => normalizeConeBasisHT (coneTableauWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeBasisHT (coneTableauWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeBasisHT_coneTableauWitnessFamily n]; have := (coneTableauWitnessFamily_counts n).1; omega)
  have hNotConeBasis_Split : ¬ SplitLogToffoli (fun n => normalizeConeBasisHT (coneTableauWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeBasisHT (coneTableauWitnessFamily n))) (fun n _ => by
      rw [normalizeConeBasisHT_coneTableauWitnessFamily n]; have := (coneTableauWitnessFamily_counts n).2.2; omega)
  have hNotConeComm_LogH : ¬ LogHadamard (fun n => normalizeConeCommute (coneTableauWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeCommute (coneTableauWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeCommute_coneTableauWitnessFamily n]; have := (coneTableauWitnessFamily_counts n).1; omega)
  have hNotConeComm_Split : ¬ SplitLogToffoli (fun n => normalizeConeCommute (coneTableauWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeCommute (coneTableauWitnessFamily n))) (fun n _ => by
      rw [normalizeConeCommute_coneTableauWitnessFamily n]; have := (coneTableauWitnessFamily_counts n).2.2; omega)
  have hNotConeCasc_LogH : ¬ LogHadamard (fun n => normalizeConeCascade (coneTableauWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeCascade (coneTableauWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeCascade_coneTableauWitnessFamily n]; have := (coneTableauWitnessFamily_counts n).1; omega)
  have hNotConeCasc_Split : ¬ SplitLogToffoli (fun n => normalizeConeCascade (coneTableauWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeCascade (coneTableauWitnessFamily n))) (fun n _ => by
      rw [normalizeConeCascade_coneTableauWitnessFamily n]; have := (coneTableauWitnessFamily_counts n).2.2; omega)
  have hNotConePlus_LogH : ¬ LogHadamard (fun n => normalizeConePlus (coneTableauWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConePlus (coneTableauWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConePlus_coneTableauWitnessFamily n]; have := (coneTableauWitnessFamily_counts n).1; omega)
  have hNotConePlus_Split : ¬ SplitLogToffoli (fun n => normalizeConePlus (coneTableauWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConePlus (coneTableauWitnessFamily n))) (fun n _ => by
      rw [normalizeConePlus_coneTableauWitnessFamily n]; have := (coneTableauWitnessFamily_counts n).2.2; omega)
  have hNotConeZX_LogH : ¬ LogHadamard (fun n => normalizeConeZX (coneTableauWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeZX (coneTableauWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeZX_coneTableauWitnessFamily n]; have := (coneTableauWitnessFamily_counts n).1; omega)
  have hNotConeZX_Split : ¬ SplitLogToffoli (fun n => normalizeConeZX (coneTableauWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeZX (coneTableauWitnessFamily n))) (fun n _ => by
      rw [normalizeConeZX_coneTableauWitnessFamily n]; have := (coneTableauWitnessFamily_counts n).2.2; omega)
  have hTabSplit : SplitLogToffoli (fun n => normalizeConeTableau (coneTableauWitnessFamily n)) :=
    ⟨0, 0, fun n => by rw [normalizeConeTableau_coneTableauWitnessFamily_postHToffoli n]; omega⟩
  have hTabLogH : LogHadamard (fun n => normalizeConeTableau (coneTableauWitnessFamily n)) :=
    ⟨0, 0, fun n => by rw [normalizeConeTableau_coneTableauWitnessFamily_hCount n]; omega⟩
  have hInP : UniformP coneTableauWitnessLang :=
    normalizeConeTableau_splitLogToffoli_in_uniformP
      coneTableauWitnessFamily_pUniform
      coneTableauWitnessFamily_anc_poly
      coneTableauWitnessFamily_gates_poly
      coneTableauWitnessFamily_decides
      hTabSplit
  exact ⟨coneTableauWitnessFamily_pUniform, coneTableauWitnessFamily_anc_poly,
    coneTableauWitnessFamily_gates_poly, coneTableauWitnessFamily_decides,
    hNotLogH, hNotLogT, hNotSplit,
    hNotConeH_LogH, hNotConeH_Split,
    hNotConeHT_LogH, hNotConeHT_Split,
    hNotConeBasis_LogH, hNotConeBasis_Split,
    hNotConeComm_LogH, hNotConeComm_Split,
    hNotConeCasc_LogH, hNotConeCasc_Split,
    hNotConePlus_LogH, hNotConePlus_Split,
    hNotConeZX_LogH, hNotConeZX_Split,
    hTabSplit, hTabLogH, hInP⟩

/-! ## 9. Tightened Irreducible Open Residual: `NormalizedConeTableauCoreCompressionOpen` -/

/-- **TIGHTEST IRREDUCIBLE OPEN RESIDUAL.**
    Every P-uniform poly-size quantum family whose `normalizeConeTableau` normal form
    still fails BOTH `SplitLogToffoli` and `LogHadamard` can be compressed to a
    P-uniform poly-size `SplitLogToffoli` family deciding the same language. -/
def NormalizedConeTableauCoreCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ SplitLogToffoli (fun n => normalizeConeTableau (f n)) →
    ¬ LogHadamard (fun n => normalizeConeTableau (f n)) →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeTableauCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen`. -/
theorem normalizedConeTableauCoreCompression_iff_interleavedInterference :
    NormalizedConeTableauCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec
    by_cases hSplit : SplitLogToffoli (fun n => normalizeConeTableau (f n))
    · exact ⟨fun n => normalizeConeTableau (f n),
        normalizeConeTableau_pUniform f hunif hanc hsz,
        hanc,
        PolyBounded.mono (fun n => normalizeConeTableau_gates_le (f n)) hsz,
        normalizeConeTableau_decides hdec,
        hSplit⟩
    · by_cases hLogH : LogHadamard (fun n => normalizeConeTableau (f n))
      · have hInP : UniformP L :=
          normalizeConeTableau_logH_in_uniformP hunif hanc hsz hdec hLogH
        obtain ⟨cf, hcfU, hcfAnc, hcfSz, hcfDec⟩ := hInP
        refine ⟨compileFamily cf,
          pUniform_compile cf hcfU,
          hcfAnc,
          PolyBounded.mono (fun n => by
            show (compileGates (cf n).gates).length ≤ 2 * (cf n).gates.length
            rw [compileGates_length]; exact Nat.le_refl _) (PolyBounded.scale 2 hcfSz),
          ?_,
          ⟨0, 0, fun n => by
            have h0 : hCount (compileGates (cf n).gates) = 0 := compileGates_hCount (cf n).gates
            have hnil : (splitAtFirstH (compileGates (cf n).gates)).2 = [] := by
              have haux : ∀ gs : List (QGate (n + (cf n).ancillas)), hCount gs = 0 → (splitAtFirstH gs).2 = [] := by
                intro gs; induction gs with
                | nil => intro _; rfl
                | cons g rest ih =>
                  intro h0'
                  cases g with
                  | h _ => simp [hCount] at h0'
                  | x _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0')
                  | cnot _ _ _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0')
                  | toffoli _ _ _ _ _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0')
              exact haux (compileGates (cf n).gates) h0
            show toffoliCount (splitAtFirstH (compileGates (cf n).gates)).2 ≤ 0 * Nat.log2 n + 0
            rw [hnil]; simp [toffoliCount]⟩⟩
        intro x
        have hd := hcfDec x
        have hw := acceptWeight_compile (cf x.length) (Bits.ofList x)
        have hh := hadamards_compile (cf x.length) (Bits.ofList x)
        constructor
        · intro hL
          have hev : evalClassical (cf x.length) (Bits.ofList x) = true := hd.mp hL
          show accepts (runQuantum (compileCircuit (cf x.length)) (Bits.ofList x)) (compileCircuit (cf x.length)).output
          unfold accepts; rw [hw, hh, hev]; decide
        · intro hNotL
          have hev : evalClassical (cf x.length) (Bits.ofList x) = false := by
            cases h : evalClassical (cf x.length) (Bits.ofList x)
            · rfl
            · exact False.elim (hNotL (hd.mpr h))
          show rejects (runQuantum (compileCircuit (cf x.length)) (Bits.ofList x)) (compileCircuit (cf x.length)).output
          unfold rejects; rw [hw, hh, hev]; decide
      · exact hCore L f hunif hanc hsz hdec hSplit hLogH
  · intro hInt L f hunif hanc hsz hdec _ _
    exact hInt L f hunif hanc hsz hdec

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeTableauCoreCompressionOpen ↔ NormalizedConeZXCoreCompressionOpen`. -/
theorem normalizedConeTableauCoreCompression_iff_normalizedConeZXCoreCompression :
    NormalizedConeTableauCoreCompressionOpen ↔ NormalizedConeZXCoreCompressionOpen :=
  normalizedConeTableauCoreCompression_iff_interleavedInterference.trans
    normalizedConeZXCoreCompression_iff_interleavedInterference.symm

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeTableauCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem normalizedConeTableauCoreCompression_iff_P_eq_BQP :
    NormalizedConeTableauCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  normalizedConeTableauCoreCompression_iff_interleavedInterference.trans
    interleavedInterferenceCompression_iff_P_eq_BQP

end TableauToffoliUniform
end PvsBQP