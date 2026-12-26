import FinalInterferenceAttackCore
import BitArrayRM
import InterferenceAttackUniform
import ReduceHUniform
import LogHUniform

/-!
# Final Interference Attack — Unconditional P-Uniformity, Strict Separation & Tightest Residual

This module completes the final targeted classical attack on `InterleavedInterferenceCompressionOpen`:

1. **Unconditional P-uniformity of exact quantum backward light-cone pruning**:
   Using `BitArrayRM` (`ArrStmt NR`), builds `pruneBackwardConeEmitter` and proves
   `pruneBackwardCone_pUniform` for EVERY P-uniform, poly-size quantum circuit family.
2. **Strictly stronger `UniformP` simulation theorems**:
   - `coneSplitLogToffoli_in_uniformP`: if `pruneBackwardCone (f n)` is `SplitLogToffoli`, `L ∈ UniformP`.
   - `coneLogH_in_uniformP`: if `pruneBackwardCone (f n)` is `LogHadamard`, `L ∈ UniformP`.
   - `normalizeConeH_pUniform`, `normalizeConeH_splitLogToffoli_in_uniformP`, `normalizeConeH_logH_in_uniformP`.
3. **Explicit strict-separation witness (`coneWitnessFamily`)**:
   A P-uniform, poly-size family with `¬ LogHadamard`, `¬ LogToffoli`, `¬ SplitLogToffoli`,
   yet `SplitLogToffoli (pruneBackwardCone ∘ coneWitnessFamily)` and `LogHadamard (pruneBackwardCone ∘ coneWitnessFamily)`.
4. **Tightest irreducible residual equivalences**:
   - `interleavedInterference_iff_derand_and_deinterfere`:
       `InterleavedInterferenceCompressionOpen ↔ DerandomizationOpen ∧ DeinterferenceOpen`.
   - `normalizedConeHCoreCompression_iff_interleavedInterference` & `normalizedConeHCoreCompression_iff_P_eq_BQP`.
   - `feynmanPathSumGap_iff_P_eq_BQP`.
-/

namespace PvsBQP
namespace FinalInterferenceAttack

open RM BitArrayRM
open PvsBQP.SparseHadamardAttack
open PvsBQP.ReduceHUniform
open PvsBQP.LogHUniform
open PvsBQP.InterferenceAttack

/-! ## 1. Pure List Characterization of `pruneBackwardConeAux` for Indexed Passes -/

/-- Backward light-cone pass over the suffix `gs.drop idx`, returning `(keepMask, liveBefore)`. -/
def coneState {m : Nat} (out : Fin m) :
    List (QGate m) → (Nat → Bool) × (Fin m → Bool)
  | [] => (fun _ => false, fun q => decide (q = out))
  | g :: rest =>
    let (keepR, liveR) := coneState out rest
    if gateTouchesLive g liveR then
      (fun i => if i = 0 then true else keepR (i - 1), addTouched g liveR)
    else
      (fun i => if i = 0 then false else keepR (i - 1), liveR)

theorem coneState_snd {m : Nat} (out : Fin m) (gs : List (QGate m)) :
    (coneState out gs).2 = (pruneBackwardConeAux gs (fun q => decide (q = out))).2 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [coneState, pruneBackwardConeAux, ih]
    split <;> rfl

/-- Filter `gs` by index mask `keep`, starting at index `off`. -/
def filterByIdx {α : Type} (keep : Nat → Bool) : Nat → List α → List α
  | _, [] => []
  | idx, a :: rest =>
    if keep idx then a :: filterByIdx keep (idx + 1) rest
    else filterByIdx keep (idx + 1) rest

theorem filterByIdx_shift {α : Type} (keep : Nat → Bool) (gs : List α) :
    ∀ off, filterByIdx (fun i => keep (i + 1)) off gs = filterByIdx keep (off + 1) gs := by
  induction gs with
  | nil => intro _; rfl
  | cons a rest ih =>
    intro off
    simp only [filterByIdx]
    split
    · congr 1; exact ih (off + 1)
    · exact ih (off + 1)

theorem pruneBackwardConeGates_eq_filterByIdx {m : Nat} (out : Fin m) (gs : List (QGate m)) :
    pruneBackwardConeGates out gs = filterByIdx (coneState out gs).1 0 gs := by
  unfold pruneBackwardConeGates
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [pruneBackwardConeAux, coneState, ← coneState_snd out rest]
    cases ht : gateTouchesLive g (coneState out rest).2 with
    | true =>
      simp only [↓reduceIte, filterByIdx, ih]
      congr 1
      have hsh : filterByIdx (fun i => if i = 0 then true else (coneState out rest).1 (i - 1)) 1 rest =
          filterByIdx (coneState out rest).1 0 rest := by
        have := filterByIdx_shift (fun i => if i = 0 then true else (coneState out rest).1 (i - 1)) rest 0
        simpa using this.symm
      exact hsh.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, filterByIdx, ih]
      have hsh : filterByIdx (fun i => if i = 0 then false else (coneState out rest).1 (i - 1)) 1 rest =
          filterByIdx (coneState out rest).1 0 rest := by
        have := filterByIdx_shift (fun i => if i = 0 then false else (coneState out rest).1 (i - 1)) rest 0
        simpa using this.symm
      exact hsh.symm

/-- Logical array state after processing suffix `gs.drop idx` (with `idx ≤ gs.length`). -/
def coneArrs {m : Nat} (out : Fin m) (gs : List (QGate m)) (idx : Nat) : Arrs :=
  fun a j =>
    if a = 0 then
      if h : j < m then (coneState out (gs.drop idx)).2 ⟨j, h⟩ else false
    else
      if idx ≤ j then (coneState out (gs.drop idx)).1 (j - idx) else false

theorem coneArrs_end {m : Nat} (out : Fin m) (gs : List (QGate m)) :
    coneArrs out gs gs.length = setArr arrs0 0 out.val := by
  funext a j
  unfold coneArrs setArr arrs0
  simp only [List.drop_length, coneState]
  match a with
  | ⟨0, _⟩ =>
    have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    simp only [h0, ↓reduceIte, true_and]
    by_cases hj : j = out.val
    · subst hj; simp [out.isLt]
    · by_cases hlt : j < m
      · simp [hlt, Fin.ext_iff, hj]
      · simp [hlt, hj]
  | ⟨1, _⟩ =>
    have h1 : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by intro h; cases h
    simp only [h1, ↓reduceIte, false_and]
    split <;> rfl
  | ⟨_ + 2, h⟩ => omega

theorem coneArrs_zero_keep {m : Nat} (out : Fin m) (gs : List (QGate m)) (j : Nat) :
    coneArrs out gs 0 1 j = (coneState out gs).1 j := by
  simp [coneArrs]

/-- Gate-field triple `(c1, c2, t)` encoding all qubits touched by `g` uniformly. -/
def gateKind {m : Nat} : QGate m → Nat
  | .x _ => 0
  | .cnot _ _ _ => 1
  | .toffoli _ _ _ _ _ => 2
  | .h _ => 3

def gateW1 {m : Nat} : QGate m → Nat
  | .x t => t.val
  | .cnot c _ _ => c.val
  | .toffoli c1 _ _ _ _ => c1.val
  | .h t => t.val

def gateW2 {m : Nat} : QGate m → Nat
  | .x t => t.val
  | .cnot _ t _ => t.val
  | .toffoli _ c2 _ _ _ => c2.val
  | .h t => t.val

theorem gateKind_lt {m : Nat} (g : QGate m) : gateKind g ≤ 3 := by cases g <;> simp [gateKind]
theorem gateW1_lt {m : Nat} (g : QGate m) : gateW1 g < m := by
  cases g with | x t => exact t.isLt | cnot c _ _ => exact c.isLt | toffoli c _ _ _ _ => exact c.isLt | h t => exact t.isLt
theorem gateW2_lt {m : Nat} (g : QGate m) : gateW2 g < m := by
  cases g with | x t => exact t.isLt | cnot _ t _ => exact t.isLt | toffoli _ c _ _ _ => exact c.isLt | h t => exact t.isLt
def gateWT {m : Nat} : QGate m → Nat
  | .x t => t.val
  | .cnot _ t _ => t.val
  | .toffoli _ _ t _ _ => t.val
  | .h t => t.val

theorem gateWT_lt {m : Nat} (g : QGate m) : gateWT g < m := by
  cases g with | x t => exact t.isLt | cnot _ t _ => exact t.isLt | toffoli _ _ t _ _ => exact t.isLt | h t => exact t.isLt

theorem gateTouchesLive_iff_arrs {m : Nat} (out : Fin m) (gs : List (QGate m)) (idx : Nat)
    (g : QGate m) :
    gateTouchesLive g (coneState out (gs.drop (idx + 1))).2 =
      (coneArrs out gs (idx + 1) 0 (gateW1 g) ||
       coneArrs out gs (idx + 1) 0 (gateW2 g) ||
       coneArrs out gs (idx + 1) 0 (gateWT g)) := by
  cases g with
  | x t => simp [gateTouchesLive, gateW1, gateW2, gateWT, coneArrs, t.isLt]
  | h t => simp [gateTouchesLive, gateW1, gateW2, gateWT, coneArrs, t.isLt]
  | cnot c t _ => simp [gateTouchesLive, gateW1, gateW2, gateWT, coneArrs, c.isLt, t.isLt]
  | toffoli c1 c2 t _ _ =>
    simp [gateTouchesLive, gateW1, gateW2, gateWT, coneArrs, c1.isLt, c2.isLt, t.isLt]

theorem coneArrs_step_true {m : Nat} (out : Fin m) (gs : List (QGate m)) (idx : Nat)
    (hidx : idx < gs.length)
    (ht : gateTouchesLive (gs[idx]'hidx) (coneState out (gs.drop (idx + 1))).2 = true) :
    setArr (setArr (setArr (setArr (coneArrs out gs (idx + 1)) 1 idx)
      0 (gateW1 (gs[idx]'hidx))) 0 (gateW2 (gs[idx]'hidx))) 0 (gateWT (gs[idx]'hidx)) =
    coneArrs out gs idx := by
  funext a j
  have hdrop : gs.drop idx = (gs[idx]'hidx) :: gs.drop (idx + 1) := List.drop_eq_getElem_cons hidx
  unfold coneArrs setArr
  rw [hdrop]
  simp only [coneState, ht, ↓reduceIte]
  match a with
  | ⟨0, _⟩ =>
    have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    have h01 : (⟨0, by omega⟩ : Fin 2) ≠ 1 := by intro h; cases h
    simp only [h0, ↓reduceIte, true_and]
    cases hg : gs[idx]'hidx with
    | x t =>
      simp only [gateW1, gateW2, gateWT, addTouched, gateTouches]
      by_cases hlt : j < m
      · simp only [hlt, ↓reduceDIte]
        by_cases hj : j = t.val
        · subst hj; simp
        · simp [hj, Fin.ext_iff]
      · simp only [hlt, ↓reduceDIte]
        have hne : j ≠ t.val := fun e => hlt (e ▸ t.isLt)
        simp [hne]
    | h t =>
      simp only [gateW1, gateW2, gateWT, addTouched, gateTouches]
      by_cases hlt : j < m
      · simp only [hlt, ↓reduceDIte]
        by_cases hj : j = t.val
        · subst hj; simp
        · simp [hj, Fin.ext_iff]
      · simp only [hlt, ↓reduceDIte]
        have hne : j ≠ t.val := fun e => hlt (e ▸ t.isLt)
        simp [hne]
    | cnot c t _ =>
      simp only [gateW1, gateW2, gateWT, addTouched, gateTouches]
      by_cases hlt : j < m
      · simp only [hlt, ↓reduceDIte]
        by_cases hjt : j = t.val
        · subst hjt; simp [Fin.ext_iff]
        · by_cases hjc : j = c.val
          · subst hjc; simp [Fin.ext_iff]
          · simp [hjt, hjc, Fin.ext_iff]
      · simp only [hlt, ↓reduceDIte]
        have hnt : j ≠ t.val := fun e => hlt (e ▸ t.isLt)
        have hnc : j ≠ c.val := fun e => hlt (e ▸ c.isLt)
        simp [hnt, hnc]
    | toffoli c1 c2 t _ _ =>
      simp only [gateW1, gateW2, gateWT, addTouched, gateTouches]
      by_cases hlt : j < m
      · simp only [hlt, ↓reduceDIte]
        by_cases hjt : j = t.val
        · subst hjt; simp [Fin.ext_iff]
        · by_cases hj2 : j = c2.val
          · subst hj2; simp [Fin.ext_iff]
          · by_cases hj1 : j = c1.val
            · subst hj1; simp [Fin.ext_iff]
            · simp [hjt, hj2, hj1, Fin.ext_iff]
      · simp only [hlt, ↓reduceDIte]
        have hnt : j ≠ t.val := fun e => hlt (e ▸ t.isLt)
        have hn2 : j ≠ c2.val := fun e => hlt (e ▸ c2.isLt)
        have hn1 : j ≠ c1.val := fun e => hlt (e ▸ c1.isLt)
        simp [hnt, hn2, hn1]
  | ⟨1, _⟩ =>
    have h1 : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by intro h; cases h
    have h11 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
    simp only [h1, ↓reduceIte]
    by_cases hj : j = idx
    · subst hj; simp
    · by_cases hle : idx ≤ j
      · have hle1 : idx + 1 ≤ j := by omega
        have hsub : j - idx ≠ 0 := by omega
        have hsub1 : j - idx - 1 = j - (idx + 1) := by omega
        simp [hj, hle, hle1, hsub, hsub1]
      · have hle1 : ¬ (idx + 1 ≤ j) := by omega
        simp [hj, hle, hle1]
  | ⟨_ + 2, h⟩ => omega

theorem coneArrs_step_false {m : Nat} (out : Fin m) (gs : List (QGate m)) (idx : Nat)
    (hidx : idx < gs.length)
    (hf : gateTouchesLive (gs[idx]'hidx) (coneState out (gs.drop (idx + 1))).2 = false) :
    coneArrs out gs (idx + 1) = coneArrs out gs idx := by
  funext a j
  have hdrop : gs.drop idx = (gs[idx]'hidx) :: gs.drop (idx + 1) := List.drop_eq_getElem_cons hidx
  unfold coneArrs
  rw [hdrop]
  simp only [coneState, hf, Bool.false_eq_true, ↓reduceIte]
  match a with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
    have h1 : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by intro h; cases h
    simp only [h1, ↓reduceIte]
    by_cases hj : j = idx
    · subst hj; simp [show ¬(j + 1 ≤ j) by omega]
    · by_cases hle : idx ≤ j
      · have hle1 : idx + 1 ≤ j := by omega
        have hsub : j - idx ≠ 0 := by omega
        have hsub1 : j - idx - 1 = j - (idx + 1) := by omega
        simp [hle, hle1, hsub, hsub1]
      · have hle1 : ¬ (idx + 1 ≤ j) := by omega
        simp [hle, hle1]
  | ⟨_ + 2, h⟩ => omega

/-! ## 2. P-Uniform Bit-Array RM Emitter for `pruneBackwardCone` -/

abbrev rCAnc : Rg := 44
abbrev rCOut : Rg := 45
abbrev rCL   : Rg := 46
abbrev rCL2  : Rg := 47
abbrev rCPos : Rg := 48
abbrev rCIdx : Rg := 49
abbrev rCKnd : Rg := 50
abbrev rCW1  : Rg := 51
abbrev rCW2  : Rg := 52
abbrev rCWT  : Rg := 53
abbrev rCTmp : Rg := 54

private theorem setR_eq_ite {k : Nat} (ρ : Regs k) (r i : Fin (k + 1)) (v : Nat) :
    setR ρ r v i = if i.val = r.val then v else ρ i := by
  simp [setR, Fin.ext_iff]

@[simp] private theorem val_rCAnc : rCAnc.val = 44 := rfl
@[simp] private theorem val_rCOut : rCOut.val = 45 := rfl
@[simp] private theorem val_rCL : rCL.val = 46 := rfl
@[simp] private theorem val_rCL2 : rCL2.val = 47 := rfl
@[simp] private theorem val_rCPos : rCPos.val = 48 := rfl
@[simp] private theorem val_rCIdx : rCIdx.val = 49 := rfl
@[simp] private theorem val_rCKnd : rCKnd.val = 50 := rfl
@[simp] private theorem val_rCW1 : rCW1.val = 51 := rfl
@[simp] private theorem val_rCW2 : rCW2.val = 52 := rfl
@[simp] private theorem val_rCWT : rCWT.val = 53 := rfl
@[simp] private theorem val_rCTmp : rCTmp.val = 54 := rfl
@[simp] private theorem val_rFL : rFL.val = 55 := rfl
@[simp] private theorem val_rG1 : rG1.val = 56 := rfl
@[simp] private theorem val_rG2 : rG2.val = 57 := rfl
@[simp] private theorem val_rG3 : rG3.val = 58 := rfl


/-- Count the total number of gates into `rCL` and `rCL2`. -/
def countGatesStmt : Stmt NR :=
  let bump : Stmt NR := .seq (.inc rCL) (.inc rCL2)
  scan bump bump bump bump

theorem countGatesStmt_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (ρ : Regs NR) (hc : Clean ρ)
    (hFL : ρ rFL = 0) (hG1 : ρ rG1 = 0) (hG2 : ρ rG2 = 0) (hG3 : ρ rG3 = 0)
    (hL0 : ρ rCL = 0) (hL20 : ρ rCL2 = 0)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B) :
    Runs (encodeQuantumCircuit c) countGatesStmt ρ (encodeHeader c.ancillas c.output.val).length
      (setR (setR ρ rCL c.gates.length) rCL2 c.gates.length)
      (encodeQuantumCircuit c).length (cb B 1600 3) [] := by
  let S : Nat → Regs NR := fun k => setR (setR ρ rCL k) rCL2 k
  have hS0 : S 0 = ρ := by
    simp only [S]
    rw [setR_of_eq ρ rCL 0 hL0, setR_of_eq ρ rCL2 0 hL20]
  have hnx : ∀ (gs : List (QGate (n + c.ancillas))) (k : Nat),
      scanFold (fun (_ : QGate (n + c.ancillas)) a => a + 1) gs k = k + gs.length := by
    intro gs; induction gs with
    | nil => intro k; simp [scanFold]
    | cons _ rest ih => intro k; simp [scanFold, ih]; omega
  have hout : ∀ (gs : List (QGate (n + c.ancillas))) (k : Nat),
      scanOut (fun _ _ => ([] : List OutSym)) (fun (_ : QGate (n + c.ancillas)) a => a + 1) gs k = [] := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons _ rest ih => intro k; simp [scanOut, ih]
  have hInc : ∀ (k : Nat) (base : Regs NR) (p : Nat),
      base rCL = k → base rCL2 = k →
      Runs (encodeQuantumCircuit c) (.seq (.inc rCL) (.inc rCL2)) base p
        (setR (setR base rCL (k + 1)) rCL2 (k + 1)) p (cb B 10 2) [] := by
    intro k base p h1 h2
    have r1 := Runs.inc (w := encodeQuantumCircuit c) rCL base p
    rw [h1] at r1
    have r2 := Runs.inc (w := encodeQuantumCircuit c) rCL2 (setR base rCL (k + 1)) p
    rw [setR_other _ _ (by decide), h2] at r2
    exact ((r1.seq r2).mono (by unfold cb; have := one_le_pw B 2; omega)).out rfl
  have hsc := scan_spec (w := encodeQuantumCircuit c) (m := n + c.ancillas) (α := Nat)
    B 10 2 (Nat.le_refl 2)
    (.seq (.inc rCL) (.inc rCL2)) (.seq (.inc rCL) (.inc rCL2))
    (.seq (.inc rCL) (.inc rCL2)) (.seq (.inc rCL) (.inc rCL2))
    S (fun _ a => a + 1) (fun _ _ => [])
    (fun k => (hc.setR rCL (by decide) k).setR rCL2 (by decide) k)
    (fun k => ⟨by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))); exact hFL, by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))); exact hG1, by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))); exact hG2, by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))); exact hG3⟩)
    (by omega) (fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ k t p _ => by
      have r := hInc k (setR (setR (S k) rFL 1) rG3 t.val) p (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
      have hreg : setR (setR (setR (setR (S k) rFL 1) rG3 t.val) rCL (k + 1)) rCL2 (k + 1) =
          setR (setR (S (k + 1)) rFL 1) rG3 t.val := by
        funext x; by_cases h1 : x = rG3; · subst h1; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h2 : x = rFL; · subst h2; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h3 : x = rCL2; · subst h3; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h4 : x = rCL; · subst h4; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        simp [S, setR, h1, h2, h3, h4]
      rwa [hreg] at r)
    (fun _ k c1 t _ p _ => by
      have r := hInc k (setR (setR (setR (S k) rFL 1) rG1 c1.val) rG3 t.val) p (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
      have hreg : setR (setR (setR (setR (setR (S k) rFL 1) rG1 c1.val) rG3 t.val) rCL (k + 1)) rCL2 (k + 1) =
          setR (setR (setR (S (k + 1)) rFL 1) rG1 c1.val) rG3 t.val := by
        funext x; by_cases h1 : x = rG3; · subst h1; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h2 : x = rG1; · subst h2; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h3 : x = rFL; · subst h3; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h4 : x = rCL2; · subst h4; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h5 : x = rCL; · subst h5; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        simp [S, setR, h1, h2, h3, h4, h5]
      rwa [hreg] at r)
    (fun _ k c1 c2 t _ _ p _ => by
      have r := hInc k (setR (setR (setR (setR (S k) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) p (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
      have hreg : setR (setR (setR (setR (setR (setR (S k) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) rCL (k + 1)) rCL2 (k + 1) =
          setR (setR (setR (setR (S (k + 1)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val := by
        funext x; by_cases h1 : x = rG3; · subst h1; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h2 : x = rG2; · subst h2; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h3 : x = rG1; · subst h3; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h4 : x = rFL; · subst h4; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h5 : x = rCL2; · subst h5; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h6 : x = rCL; · subst h6; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        simp [S, setR, h1, h2, h3, h4, h5, h6]
      rwa [hreg] at r)
    (fun _ k t p _ => by
      have r := hInc k (setR (setR (S k) rFL 1) rG3 t.val) p (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
      have hreg : setR (setR (setR (setR (S k) rFL 1) rG3 t.val) rCL (k + 1)) rCL2 (k + 1) =
          setR (setR (S (k + 1)) rFL 1) rG3 t.val := by
        funext x; by_cases h1 : x = rG3; · subst h1; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h2 : x = rFL; · subst h2; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h3 : x = rCL2; · subst h3; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        by_cases h4 : x = rCL; · subst h4; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
        simp [S, setR, h1, h2, h3, h4]
      rwa [hreg] at r)
    c.gates 0 (encodeHeader c.ancillas c.output.val)
    (by simp [encodeQuantumCircuit]) (by omega) trivial
  rw [hS0, hnx, Nat.zero_add, hout] at hsc

  exact hsc.mono (cb_c (by omega))

/-- Fetch gate at index `ρ rCIdx` into `(rCKnd, rCW1, rCW2, rCWT)` by scanning from the header. -/
def fetchGateStmt : Stmt NR :=
  let onMatch (knd : Nat) (e1 e2 et : Ex NR) : Stmt NR :=
    .seq (setE rCKnd (.const knd))
      (.seq (setE rCW1 e1) (.seq (setE rCW2 e2) (setE rCWT et)))
  let body (knd : Nat) (e1 e2 et : Ex NR) : Stmt NR :=
    .seq (ifE (eqE rCPos rCIdx) (onMatch knd e1 e2 et) .skip) (.inc rCPos)
  .seq (skipHdr rCTmp)
    (.seq (clear rCPos)
      (.seq (scan
        (body 0 (.reg rG3) (.reg rG3) (.reg rG3))
        (body 1 (.reg rG1) (.reg rG3) (.reg rG3))
        (body 2 (.reg rG1) (.reg rG2) (.reg rG3))
        (body 3 (.reg rG3) (.reg rG3) (.reg rG3)))
        (clear rCPos)))

/-- State of `(pos, knd, w1, w2, wt)` tracked by `fetchGateStmt`. -/
def fetchNx {m : Nat} (idx : Nat) (g : QGate m) (st : Nat × Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat × Nat :=
  let (pos, knd, w1, w2, wt) := st
  if pos = idx then (pos + 1, gateKind g, gateW1 g, gateW2 g, gateWT g)
  else (pos + 1, knd, w1, w2, wt)

theorem scanFold_fetchNx_gt {m : Nat} (idx : Nat) (gs : List (QGate m)) :
    ∀ pos k w1 w2 wt, idx < pos →
      scanFold (fetchNx idx) gs (pos, k, w1, w2, wt) = (pos + gs.length, k, w1, w2, wt) := by
  induction gs with
  | nil => intro _ _ _ _ _ _; simp [scanFold]
  | cons g rest ih =>
    intro pos k w1 w2 wt hlt
    have hne : pos ≠ idx := by omega
    simp only [scanFold, fetchNx, hne, ↓reduceIte, ih (pos + 1) k w1 w2 wt (by omega), List.length_cons]
    congr 1; omega

theorem scanFold_fetchNx_le {m : Nat} (idx : Nat) (gs : List (QGate m)) :
    ∀ pos k w1 w2 wt, (hle : pos ≤ idx) → (hlt : idx < pos + gs.length) →
      scanFold (fetchNx idx) gs (pos, k, w1, w2, wt) =
        (pos + gs.length,
          gateKind (gs[idx - pos]'(by omega)),
          gateW1 (gs[idx - pos]'(by omega)),
          gateW2 (gs[idx - pos]'(by omega)),
          gateWT (gs[idx - pos]'(by omega))) := by
  induction gs with
  | nil => intro pos _ _ _ _ _ h2; simp at h2; omega
  | cons g rest ih =>
    intro pos k w1 w2 wt hle hlt
    have hlt' : idx < pos + (rest.length + 1) := by simpa [List.length_cons] using hlt
    by_cases heq : pos = idx
    · subst heq
      simp only [scanFold, fetchNx, ↓reduceIte, Nat.sub_self, List.getElem_cons_zero]
      rw [scanFold_fetchNx_gt pos rest (pos + 1) (gateKind g) (gateW1 g) (gateW2 g) (gateWT g) (by omega)]
      simp only [List.length_cons]; refine Prod.ext (by omega) rfl
    · simp only [scanFold, fetchNx, heq, ↓reduceIte]
      rw [ih (pos + 1) k w1 w2 wt (by omega) (by omega)]
      have hget : (g :: rest)[idx - pos]'(by omega) = rest[idx - (pos + 1)]'(by omega) := by
        have hsub : idx - pos = (idx - (pos + 1)) + 1 := by omega
        simp [hsub]
      simp only [hget, List.length_cons]
      refine Prod.ext (by omega) rfl

private theorem fetchBody_spec {w : List OutSym} (B idx knd : Nat) (r1 r2 rt : Rg) (v1 v2 vt : Nat)
    (base : Regs NR) (pos k w1 w2 wt p0 : Nat)
    (hcb : Clean base) (hpos : base rCPos = pos) (hidxb : base rCIdx = idx)
    (hk : base rCKnd = k) (hw1 : base rCW1 = w1) (hw2 : base rCW2 = w2) (hwt : base rCWT = wt)
    (hposB : pos ≤ B) (hidxB : idx ≤ B) (hkB : k ≤ B) (hw1B : w1 ≤ B) (hw2B : w2 ≤ B) (hwtB : wt ≤ B)
    (hknd : knd ≤ 3) (hv1 : v1 ≤ B) (hv2 : v2 ≤ B) (hvt : vt ≤ B) (hB10 : 10 ≤ B)
    (hr1s : r1 ∉ scratch) (hr2s : r2 ∉ scratch) (hrts : rt ∉ scratch)
    (hb1 : base r1 = v1) (hb2 : base r2 = v2) (hbt : base rt = vt)
    (hr1k : r1 ≠ rCKnd) (hr2k : r2 ≠ rCKnd ∧ r2 ≠ rCW1) (hrtk : rt ≠ rCKnd ∧ rt ≠ rCW1 ∧ rt ≠ rCW2) :
    Runs w
      (.seq (ifE (eqE rCPos rCIdx)
        (.seq (setE rCKnd (.const knd)) (.seq (setE rCW1 (.reg r1)) (.seq (setE rCW2 (.reg r2)) (setE rCWT (.reg rt)))))
        .skip) (.inc rCPos))
      base p0
      (if pos = idx then
         setR (setR (setR (setR (setR base rCKnd knd) rCW1 v1) rCW2 v2) rCWT vt) rCPos (pos + 1)
       else
         setR base rCPos (pos + 1))
      p0 (cb B 600 2) [] := by
  have hEqAll : Ex.AllLe base B (eqE rCPos rCIdx) := by
    simp only [eqE, Ex.AllLe, Ex.eval, hpos, hidxb]; omega
  have hGoodR : ∀ r : Rg, r ∉ scratch → Good (.reg r) := fun r hr =>
    ⟨fun x hx => by simp [Ex.regs] at hx; rw [hx]; exact hr, by simp [Ex.need]⟩
  have hCF : base rCF = 0 := hcb rCF (by decide)
  have hTmps : ∀ t ∈ tmps, base t = 0 := fun t ht => hcb t ((by decide : ∀ x : Rg, x ∈ tmps → x ∈ scratch) t ht)
  have hEqNotT : ∀ r ∈ (eqE rCPos rCIdx).regs, r ∉ rCF :: tmps := fun r hr =>
    (by decide : ∀ x : Rg, x ∈ (eqE rCPos rCIdx).regs → x ∉ rCF :: tmps) r hr
  have hEqNeed : (eqE rCPos rCIdx).need ≤ 6 := by simp [eqE, Ex.need]
  by_cases hpeq : pos = idx
  · subst hpeq
    have heq0 : Ex.eval base (eqE rCPos rCIdx) = 0 := by simp [eqE, Ex.eval, hpos, hidxb]
    have s1 := setE_spec (w := w) B rCKnd (by decide) (.const knd)
      ⟨fun _ h => by simp [Ex.regs] at h, by simp [Ex.need]⟩ base p0 hcb
      (by simp [Ex.AllLe]; omega) (by rw [hk]; omega)
    simp only [Ex.eval] at s1
    have base1_r1 : setR base rCKnd knd r1 = v1 := by rw [setR_other _ _ hr1k, hb1]
    have s2 := setE_spec (w := w) B rCW1 (by decide) (.reg r1)
      (hGoodR r1 hr1s) (setR base rCKnd knd) p0 (hcb.setR rCKnd (by decide) knd)
      (by simp [Ex.AllLe, base1_r1]; omega)
      (by rw [setR_other _ _ (by decide), hw1]; omega)
    simp only [Ex.eval, base1_r1] at s2
    have base2_r2 : setR (setR base rCKnd knd) rCW1 v1 r2 = v2 := by
      rw [setR_other _ _ hr2k.2, setR_other _ _ hr2k.1, hb2]
    have s3 := setE_spec (w := w) B rCW2 (by decide) (.reg r2)
      (hGoodR r2 hr2s) (setR (setR base rCKnd knd) rCW1 v1) p0
      ((hcb.setR rCKnd (by decide) knd).setR rCW1 (by decide) v1)
      (by simp [Ex.AllLe, base2_r2]; omega)
      (by rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hw2]; omega)
    simp only [Ex.eval, base2_r2] at s3
    have base3_rt : setR (setR (setR base rCKnd knd) rCW1 v1) rCW2 v2 rt = vt := by
      rw [setR_other _ _ hrtk.2.2, setR_other _ _ hrtk.2.1, setR_other _ _ hrtk.1, hbt]
    have s4 := setE_spec (w := w) B rCWT (by decide) (.reg rt)
      (hGoodR rt hrts) (setR (setR (setR base rCKnd knd) rCW1 v1) rCW2 v2) p0
      (((hcb.setR rCKnd (by decide) knd).setR rCW1 (by decide) v1).setR rCW2 (by decide) v2)
      (by simp [Ex.AllLe, base3_rt]; omega)
      (by rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), hwt]; omega)
    simp only [Ex.eval, base3_rt] at s4
    have hThen : Runs w (.seq (setE rCKnd (.const knd)) (.seq (setE rCW1 (.reg r1)) (.seq (setE rCW2 (.reg r2)) (setE rCWT (.reg rt))))) base p0 (setR (setR (setR (setR base rCKnd knd) rCW1 v1) rCW2 v2) rCWT vt) p0 _ [] := (s1.seq (s2.seq (s3.seq s4))).out rfl
    have hIf := ifE_spec (w := w) B (eqE rCPos rCIdx) _ .skip base _ p0 p0 _ []
      hCF hTmps hEqNotT hEqNeed hEqAll (fun _ => hThen) (fun h => False.elim (h heq0))
    have rInc := Runs.inc (w := w) rCPos
      (setR (setR (setR (setR base rCKnd knd) rCW1 v1) rCW2 v2) rCWT vt) p0
    have hIncPos : (setR (setR (setR (setR base rCKnd knd) rCW1 v1) rCW2 v2) rCWT vt) rCPos = pos := by
      repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))); exact hpos
    rw [hIncPos] at rInc
    simp only [↓reduceIte]
    refine ((hIf.seq rInc).mono ?_).out rfl
    have h0 : cb B ((Ex.const (k := NR) knd).cc + 20) (max (Ex.const (k := NR) knd).dd 1) ≤ cb B 30 2 := by
      simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
    have h1 : cb B ((Ex.reg r1).cc + 20) (max (Ex.reg r1).dd 1) ≤ cb B 40 2 := by
      simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
    have h2 : cb B ((Ex.reg r2).cc + 20) (max (Ex.reg r2).dd 1) ≤ cb B 40 2 := by
      simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
    have ht' : cb B ((Ex.reg rt).cc + 20) (max (Ex.reg rt).dd 1) ≤ cb B 40 2 := by
      simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
    have heq : cb B (eqE rCPos rCIdx).cc (eqE rCPos rCIdx).dd ≤ cb B 120 2 := by
      simp only [eqE, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
    have hlin : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin 6 6 (Nat.le_refl B)) (cb_d (by omega))
    unfold cb at h0 h1 h2 ht' heq hlin ⊢
    have := one_le_pw B 2; omega
  · have heqne : Ex.eval base (eqE rCPos rCIdx) ≠ 0 := by
      simp only [eqE, Ex.eval, hpos, hidxb]; omega
    have hIf := ifE_spec (w := w) B (eqE rCPos rCIdx) (.seq (setE rCKnd (.const knd)) (.seq (setE rCW1 (.reg r1)) (.seq (setE rCW2 (.reg r2)) (setE rCWT (.reg rt))))) .skip base base p0 p0 1 []
      hCF hTmps hEqNotT hEqNeed hEqAll (fun h => False.elim (heqne h)) (fun _ => (Runs.skip base p0).mono (by omega))
    have rInc := Runs.inc (w := w) rCPos base p0
    rw [hpos] at rInc
    simp only [hpeq, ↓reduceIte]
    refine ((hIf.seq rInc).mono ?_).out rfl
    have heq : cb B (eqE rCPos rCIdx).cc (eqE rCPos rCIdx).dd ≤ cb B 120 2 := by
      simp only [eqE, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
    have hlin : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin 6 6 (Nat.le_refl B)) (cb_d (by omega))
    unfold cb at heq hlin ⊢
    have := one_le_pw B 2; omega

private theorem setR_comm_ne {k : Nat} (ρ : Regs k) (a b : Fin (k + 1)) (va vb : Nat) (h : a ≠ b) :
    setR (setR ρ a va) b vb = setR (setR ρ b vb) a va := by
  funext x
  by_cases ha : x = a
  · subst ha; simp [setR, h]
  · by_cases hb : x = b
    · subst hb; simp [setR, ha]
    · simp [setR, ha, hb]

private theorem fetchReg_comm_1 (base : Regs NR) (r : Rg) (vr pos knd v1 v2 vt : Nat)
    (hr : r ≠ rCPos ∧ r ≠ rCKnd ∧ r ≠ rCW1 ∧ r ≠ rCW2 ∧ r ≠ rCWT) :
    setR (setR (setR (setR (setR (setR base r vr) rCKnd knd) rCW1 v1) rCW2 v2) rCWT vt) rCPos pos =
    setR (setR (setR (setR (setR (setR base rCKnd knd) rCW1 v1) rCW2 v2) rCWT vt) rCPos pos) r vr := by
  rw [setR_comm_ne _ r rCKnd _ _ hr.2.1, setR_comm_ne _ r rCW1 _ _ hr.2.2.1,
      setR_comm_ne _ r rCW2 _ _ hr.2.2.2.1, setR_comm_ne _ r rCWT _ _ hr.2.2.2.2,
      setR_comm_ne _ r rCPos _ _ hr.1]

private theorem fetchReg_S (ρ : Regs NR) (pos k w1 w2 wt pos' knd v1 v2 vt : Nat) :
    setR (setR (setR (setR (setR (setR (setR (setR (setR (setR ρ rCPos pos) rCKnd k) rCW1 w1) rCW2 w2) rCWT wt)
      rCKnd knd) rCW1 v1) rCW2 v2) rCWT vt) rCPos pos' =
    setR (setR (setR (setR (setR ρ rCPos pos') rCKnd knd) rCW1 v1) rCW2 v2) rCWT vt := by
  funext x
  by_cases h1 : x = rCPos; · subst h1; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
  by_cases h2 : x = rCWT; · subst h2; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
  by_cases h3 : x = rCW2; · subst h3; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
  by_cases h4 : x = rCW1; · subst h4; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
  by_cases h5 : x = rCKnd; · subst h5; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
  simp [setR, h1, h2, h3, h4, h5]

private theorem fetchReg_S_pos (ρ : Regs NR) (pos k w1 w2 wt pos' : Nat) :
    setR (setR (setR (setR (setR (setR ρ rCPos pos) rCKnd k) rCW1 w1) rCW2 w2) rCWT wt) rCPos pos' =
    setR (setR (setR (setR (setR ρ rCPos pos') rCKnd k) rCW1 w1) rCW2 w2) rCWT wt := by
  funext x
  by_cases h1 : x = rCPos; · subst h1; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
  by_cases h2 : x = rCWT; · subst h2; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
  by_cases h3 : x = rCW2; · subst h3; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
  by_cases h4 : x = rCW1; · subst h4; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
  by_cases h5 : x = rCKnd; · subst h5; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
  simp [setR, h1, h2, h3, h4, h5]

theorem fetchGateStmt_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hFL : ρ rFL = 0) (hG1 : ρ rG1 = 0) (hG2 : ρ rG2 = 0) (hG3 : ρ rG3 = 0)
    (hPos0 : ρ rCPos = 0) (hTmp0 : ρ rCTmp = 0)
    (hIdx : ρ rCIdx < c.gates.length)
    (hpB : p ≤ B) (hKndB : ρ rCKnd ≤ B) (hW1B : ρ rCW1 ≤ B) (hW2B : ρ rCW2 ≤ B) (hWTB : ρ rCWT ≤ B)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B) :
    let g := c.gates[ρ rCIdx]'hIdx
    Runs (encodeQuantumCircuit c) fetchGateStmt ρ p
      (setR (setR (setR (setR ρ rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g))
      (encodeQuantumCircuit c).length (cb B 6000 3) [] := by
  intro g
  have hAncB : c.ancillas ≤ B := by omega
  have hOutB : c.output.val ≤ B := by have := c.output.isLt; omega
  have hIdxB : ρ rCIdx ≤ B := by omega
  have rSkip := ReduceHUniform.skipHdr_spec c B rCTmp (by decide) ρ p hc hTmp0 hpB hAncB hOutB
  have rClr0 := clear_spec (w := encodeQuantumCircuit c) rCPos ρ (encodeHeader c.ancillas c.output.val).length
  rw [hPos0, setR_of_eq ρ rCPos 0 hPos0] at rClr0
  let idx := ρ rCIdx
  let S : Nat × Nat × Nat × Nat × Nat → Regs NR := fun (pos, k, w1, w2, wt) =>
    setR (setR (setR (setR (setR ρ rCPos pos) rCKnd k) rCW1 w1) rCW2 w2) rCWT wt
  have hS0 : S (0, ρ rCKnd, ρ rCW1, ρ rCW2, ρ rCWT) = ρ := by
    funext x
    by_cases h1 : x = rCWT; · subst h1; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
    by_cases h2 : x = rCW2; · subst h2; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
    by_cases h3 : x = rCW1; · subst h3; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
    by_cases h4 : x = rCKnd; · subst h4; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
    by_cases h5 : x = rCPos; · subst h5; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))); exact hPos0.symm
    simp [S, setR, h1, h2, h3, h4, h5]
  have hCleanS : ∀ st, Clean (S st) := fun ⟨pos, k, w1, w2, wt⟩ =>
    ((((hc.setR rCPos (by decide) pos).setR rCKnd (by decide) k).setR rCW1 (by decide) w1).setR rCW2 (by decide) w2).setR rCWT (by decide) wt
  have hout : ∀ (gs : List (QGate (n + c.ancillas))) (st : Nat × Nat × Nat × Nat × Nat),
      scanOut (fun _ _ => ([] : List OutSym)) (fetchNx idx) gs st = [] := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons _ rest ih => intro st; simp [scanOut, ih]
  have hsc := scan_spec (w := encodeQuantumCircuit c) (m := n + c.ancillas)
    (α := Nat × Nat × Nat × Nat × Nat)
    B 600 2 (Nat.le_refl 2)
    (.seq (ifE (eqE rCPos rCIdx) (.seq (setE rCKnd (.const 0)) (.seq (setE rCW1 (.reg rG3)) (.seq (setE rCW2 (.reg rG3)) (setE rCWT (.reg rG3))))) .skip) (.inc rCPos))
    (.seq (ifE (eqE rCPos rCIdx) (.seq (setE rCKnd (.const 1)) (.seq (setE rCW1 (.reg rG1)) (.seq (setE rCW2 (.reg rG3)) (setE rCWT (.reg rG3))))) .skip) (.inc rCPos))
    (.seq (ifE (eqE rCPos rCIdx) (.seq (setE rCKnd (.const 2)) (.seq (setE rCW1 (.reg rG1)) (.seq (setE rCW2 (.reg rG2)) (setE rCWT (.reg rG3))))) .skip) (.inc rCPos))
    (.seq (ifE (eqE rCPos rCIdx) (.seq (setE rCKnd (.const 3)) (.seq (setE rCW1 (.reg rG3)) (.seq (setE rCW2 (.reg rG3)) (setE rCWT (.reg rG3))))) .skip) (.inc rCPos))
    S (fetchNx idx) (fun _ _ => []) hCleanS
    (fun ⟨pos, k, w1, w2, wt⟩ => ⟨by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))); exact hFL, by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))); exact hG1, by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))); exact hG2, by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))); exact hG3⟩)
    (by omega)
    (fun gs st => st.1 + gs.length ≤ c.gates.length ∧ st.2.1 ≤ B ∧ st.2.2.1 ≤ B ∧ st.2.2.2.1 ≤ B ∧ st.2.2.2.2 ≤ B)
    (fun g' gs ⟨pos, k, w1, w2, wt⟩ ⟨hpos, hk, hw1, hw2, hwt⟩ => by
      have hpos' : pos + (gs.length + 1) ≤ c.gates.length := by simpa [List.length_cons] using hpos
      unfold fetchNx; dsimp only; split
      · exact ⟨by omega, Nat.le_trans (gateKind_lt g') (by omega), Nat.le_trans (Nat.le_of_lt (gateW1_lt g')) (by omega),
          Nat.le_trans (Nat.le_of_lt (gateW2_lt g')) (by omega), Nat.le_trans (Nat.le_of_lt (gateWT_lt g')) (by omega)⟩
      · exact ⟨by omega, hk, hw1, hw2, hwt⟩)
    (fun gs ⟨pos, k, w1, w2, wt⟩ t p0 ⟨hpos, hk, hw1, hw2, hwt⟩ => by
      have hpos' : pos ≤ B := by simp only [List.length_cons] at hpos; omega
      have hb := fetchBody_spec (w := encodeQuantumCircuit c) B idx 0 rG3 rG3 rG3 t.val t.val t.val
        (setR (setR (S (pos, k, w1, w2, wt)) rFL 1) rG3 t.val) pos k w1 w2 wt p0
        (((hCleanS (pos, k, w1, w2, wt)).setR rFL (by decide) 1).setR rG3 (by decide) t.val)
        (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S, idx]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
        (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
        hpos' hIdxB hk hw1 hw2 hwt (by omega) (by have := t.isLt; omega) (by have := t.isLt; omega) (by have := t.isLt; omega) (by omega)
        (by decide) (by decide) (by decide) (by repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
        (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      have hreg : (if pos = idx then
          setR (setR (setR (setR (setR (setR (setR (S (pos, k, w1, w2, wt)) rFL 1) rG3 t.val) rCKnd 0) rCW1 t.val) rCW2 t.val) rCWT t.val) rCPos (pos + 1)
         else setR (setR (setR (S (pos, k, w1, w2, wt)) rFL 1) rG3 t.val) rCPos (pos + 1)) =
        setR (setR (S (fetchNx idx (.x t) (pos, k, w1, w2, wt))) rFL 1) rG3 t.val := by
        unfold fetchNx; dsimp only; split
        · rw [fetchReg_comm_1 _ rG3 _ _ _ _ _ _ (by decide), fetchReg_comm_1 _ rFL _ _ _ _ _ _ (by decide)]
          dsimp [S, gateKind, gateW1, gateW2, gateWT]; rw [fetchReg_S]
        · rw [setR_comm_ne _ rG3 rCPos _ _ (by decide), setR_comm_ne _ rFL rCPos _ _ (by decide)]
          dsimp [S]; rw [fetchReg_S_pos]
      rwa [hreg] at hb)
    (fun gs ⟨pos, k, w1, w2, wt⟩ c1 t hne p0 ⟨hpos, hk, hw1, hw2, hwt⟩ => by
      have hpos' : pos ≤ B := by simp only [List.length_cons] at hpos; omega
      have hb := fetchBody_spec (w := encodeQuantumCircuit c) B idx 1 rG1 rG3 rG3 c1.val t.val t.val
        (setR (setR (setR (S (pos, k, w1, w2, wt)) rFL 1) rG1 c1.val) rG3 t.val) pos k w1 w2 wt p0
        ((((hCleanS (pos, k, w1, w2, wt)).setR rFL (by decide) 1).setR rG1 (by decide) c1.val).setR rG3 (by decide) t.val)
        (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S, idx]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
        (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
        hpos' hIdxB hk hw1 hw2 hwt (by omega) (by have := c1.isLt; omega) (by have := t.isLt; omega) (by have := t.isLt; omega) (by omega)
        (by decide) (by decide) (by decide) (by repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
        (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      have hreg : (if pos = idx then
          setR (setR (setR (setR (setR (setR (setR (setR (S (pos, k, w1, w2, wt)) rFL 1) rG1 c1.val) rG3 t.val) rCKnd 1) rCW1 c1.val) rCW2 t.val) rCWT t.val) rCPos (pos + 1)
         else setR (setR (setR (setR (S (pos, k, w1, w2, wt)) rFL 1) rG1 c1.val) rG3 t.val) rCPos (pos + 1)) =
        setR (setR (setR (S (fetchNx idx (.cnot c1 t hne) (pos, k, w1, w2, wt))) rFL 1) rG1 c1.val) rG3 t.val := by
        unfold fetchNx; dsimp only; split
        · rw [fetchReg_comm_1 _ rG3 _ _ _ _ _ _ (by decide), fetchReg_comm_1 _ rG1 _ _ _ _ _ _ (by decide),
              fetchReg_comm_1 _ rFL _ _ _ _ _ _ (by decide)]
          dsimp [S, gateKind, gateW1, gateW2, gateWT]; rw [fetchReg_S]
        · rw [setR_comm_ne _ rG3 rCPos _ _ (by decide), setR_comm_ne _ rG1 rCPos _ _ (by decide),
              setR_comm_ne _ rFL rCPos _ _ (by decide)]
          dsimp [S]; rw [fetchReg_S_pos]
      rwa [hreg] at hb)
    (fun gs ⟨pos, k, w1, w2, wt⟩ c1 c2 t h1e h2e p0 ⟨hpos, hk, hw1, hw2, hwt⟩ => by
      have hpos' : pos ≤ B := by simp only [List.length_cons] at hpos; omega
      have hb := fetchBody_spec (w := encodeQuantumCircuit c) B idx 2 rG1 rG2 rG3 c1.val c2.val t.val
        (setR (setR (setR (setR (S (pos, k, w1, w2, wt)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) pos k w1 w2 wt p0
        (((((hCleanS (pos, k, w1, w2, wt)).setR rFL (by decide) 1).setR rG1 (by decide) c1.val).setR rG2 (by decide) c2.val).setR rG3 (by decide) t.val)
        (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S, idx]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
        (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
        hpos' hIdxB hk hw1 hw2 hwt (by omega) (by have := c1.isLt; omega) (by have := c2.isLt; omega) (by have := t.isLt; omega) (by omega)
        (by decide) (by decide) (by decide) (by repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
        (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      have hreg : (if pos = idx then
          setR (setR (setR (setR (setR (setR (setR (setR (setR (S (pos, k, w1, w2, wt)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) rCKnd 2) rCW1 c1.val) rCW2 c2.val) rCWT t.val) rCPos (pos + 1)
         else setR (setR (setR (setR (setR (S (pos, k, w1, w2, wt)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) rCPos (pos + 1)) =
        setR (setR (setR (setR (S (fetchNx idx (.toffoli c1 c2 t h1e h2e) (pos, k, w1, w2, wt))) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val := by
        unfold fetchNx; dsimp only; split
        · rw [fetchReg_comm_1 _ rG3 _ _ _ _ _ _ (by decide), fetchReg_comm_1 _ rG2 _ _ _ _ _ _ (by decide),
              fetchReg_comm_1 _ rG1 _ _ _ _ _ _ (by decide), fetchReg_comm_1 _ rFL _ _ _ _ _ _ (by decide)]
          dsimp [S, gateKind, gateW1, gateW2, gateWT]; rw [fetchReg_S]
        · rw [setR_comm_ne _ rG3 rCPos _ _ (by decide), setR_comm_ne _ rG2 rCPos _ _ (by decide),
              setR_comm_ne _ rG1 rCPos _ _ (by decide), setR_comm_ne _ rFL rCPos _ _ (by decide)]
          dsimp [S]; rw [fetchReg_S_pos]
      rwa [hreg] at hb)
    (fun gs ⟨pos, k, w1, w2, wt⟩ t p0 ⟨hpos, hk, hw1, hw2, hwt⟩ => by
      have hpos' : pos ≤ B := by simp only [List.length_cons] at hpos; omega
      have hb := fetchBody_spec (w := encodeQuantumCircuit c) B idx 3 rG3 rG3 rG3 t.val t.val t.val
        (setR (setR (S (pos, k, w1, w2, wt)) rFL 1) rG3 t.val) pos k w1 w2 wt p0
        (((hCleanS (pos, k, w1, w2, wt)).setR rFL (by decide) 1).setR rG3 (by decide) t.val)
        (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S, idx]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
        (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
        hpos' hIdxB hk hw1 hw2 hwt (by omega) (by have := t.isLt; omega) (by have := t.isLt; omega) (by have := t.isLt; omega) (by omega)
        (by decide) (by decide) (by decide) (by repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))) (by repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))))
        (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      have hreg : (if pos = idx then
          setR (setR (setR (setR (setR (setR (setR (S (pos, k, w1, w2, wt)) rFL 1) rG3 t.val) rCKnd 3) rCW1 t.val) rCW2 t.val) rCWT t.val) rCPos (pos + 1)
         else setR (setR (setR (S (pos, k, w1, w2, wt)) rFL 1) rG3 t.val) rCPos (pos + 1)) =
        setR (setR (S (fetchNx idx (.h t) (pos, k, w1, w2, wt))) rFL 1) rG3 t.val := by
        unfold fetchNx; dsimp only; split
        · rw [fetchReg_comm_1 _ rG3 _ _ _ _ _ _ (by decide), fetchReg_comm_1 _ rFL _ _ _ _ _ _ (by decide)]
          dsimp [S, gateKind, gateW1, gateW2, gateWT]; rw [fetchReg_S]
        · rw [setR_comm_ne _ rG3 rCPos _ _ (by decide), setR_comm_ne _ rFL rCPos _ _ (by decide)]
          dsimp [S]; rw [fetchReg_S_pos]
      rwa [hreg] at hb)
    c.gates (0, ρ rCKnd, ρ rCW1, ρ rCW2, ρ rCWT) (encodeHeader c.ancillas c.output.val)
    (by simp [encodeQuantumCircuit]) (by omega)
    ⟨by omega, hKndB, hW1B, hW2B, hWTB⟩
  rw [hS0, scanFold_fetchNx_le idx c.gates 0 _ _ _ _ (Nat.zero_le _) (by simpa [idx] using hIdx), hout] at hsc
  simp only [Nat.zero_add, Nat.sub_zero] at hsc
  have rClrEnd := clear_spec (w := encodeQuantumCircuit c) rCPos
    (S (c.gates.length, gateKind g, gateW1 g, gateW2 g, gateWT g)) (encodeQuantumCircuit c).length
  have hPosEnd : S (c.gates.length, gateKind g, gateW1 g, gateW2 g, gateWT g) rCPos = c.gates.length := by
    dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
  rw [hPosEnd] at rClrEnd
  have hFinal : setR (S (c.gates.length, gateKind g, gateW1 g, gateW2 g, gateWT g)) rCPos 0 =
      setR (setR (setR (setR ρ rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g) := by
    funext x
    by_cases h1 : x = rCPos; · subst h1; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))); exact hPos0.symm
    by_cases h2 : x = rCWT; · subst h2; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
    by_cases h3 : x = rCW2; · subst h3; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
    by_cases h4 : x = rCW1; · subst h4; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
    by_cases h5 : x = rCKnd; · subst h5; dsimp [S]; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip)))
    simp [S, setR, h1, h2, h3, h4, h5]
  rw [hFinal] at rClrEnd
  refine ((rSkip.seq (rClr0.seq (hsc.seq rClrEnd))).mono ?_).out (by simp)
  have h1 : cb B 430 2 ≤ cb B 430 3 := cb_d (by omega)
  have h2 : 6 * c.gates.length + 2 ≤ cb B 8 3 :=
    Nat.le_trans (cb_lin 6 2 (by omega)) (cb_d (d := 1) (d' := 3) (by omega))
  have hsc' : cb B (600 + 900) (2 + 1) = cb B 1500 3 := rfl
  rw [hsc']
  unfold cb at h1 h2 ⊢; have := one_le_pw B 3; omega

/-- Wait: `eqE` takes two registers, so write `emitFetchedGate` using `ifZ` on `rCKnd` directly! -/
def emitFetchedGateClean : Stmt NR :=
  .ifZ rCKnd (emitQX rCWT)
    (.seq (.dec rCKnd)
      (.ifZ rCKnd (.seq (.inc rCKnd) (emitQCNOT rCW1 rCWT))
        (.seq (.dec rCKnd)
          (.ifZ rCKnd (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQToffoli rCW1 rCW2 rCWT)))
            (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQH rCWT)))))))

theorem emitFetchedGateClean_spec {w : List OutSym} {m : Nat} (B : Nat) (g : QGate m)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hK : ρ rCKnd = gateKind g) (h1 : ρ rCW1 = gateW1 g) (h2 : ρ rCW2 = gateW2 g) (hT : ρ rCWT = gateWT g)
    (hmB : m ≤ B) :
    Runs w emitFetchedGateClean ρ p ρ p (cb B 500 1) (encodeQuantumGate g) := by
  cases g with
  | x t =>
    simp only [gateKind, gateW1, gateW2, gateWT] at hK h1 h2 hT
    have rX := emitQX_spec (w := w) B rCWT (by decide) ρ p hc (by rw [hT]; have := t.isLt; omega)
    rw [hT] at rX
    have hZ : Runs w emitFetchedGateClean ρ p ρ p (cb B 110 1 + 2) (encodeQuantumGate (.x t)) :=
      let ⟨c, hc', he⟩ := rX; ⟨c + 2, by omega, .ifZT hK he⟩
    exact hZ.mono (by unfold cb; have := one_le_pw B 1; have := one_le_pw B 2; have := one_le_pw B 3; omega)
  | cnot c t _ =>
    simp only [gateKind, gateW1, gateW2, gateWT] at hK h1 h2 hT
    have rD1 := Runs.dec (w := w) rCKnd ρ p
    have hD1 : setR ρ rCKnd (ρ rCKnd - 1) = setR ρ rCKnd 0 := by rw [hK]
    rw [hD1] at rD1
    have rI1 := Runs.inc (w := w) rCKnd (setR ρ rCKnd 0) p
    have hI1 : setR (setR ρ rCKnd 0) rCKnd ((setR ρ rCKnd 0) rCKnd + 1) = ρ := by
      funext x; by_cases hx : x = rCKnd; · subst hx; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))); exact hK.symm
      · simp [setR, hx]
    rw [hI1] at rI1
    have rC := emitQCNOT_spec (w := w) B rCW1 rCWT (by decide) (by decide) ρ p hc (by rw [h1]; have := c.isLt; omega) (by rw [hT]; have := t.isLt; omega)
    rw [h1, hT] at rC
    have rIn := rI1.seq rC
    have rIf2 : Runs w (.ifZ rCKnd (.seq (.inc rCKnd) (emitQCNOT rCW1 rCWT))
        (.seq (.dec rCKnd) (.ifZ rCKnd (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQToffoli rCW1 rCW2 rCWT)))
          (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQH rCWT)))))) (setR ρ rCKnd 0) p ρ p
        (1 + cb B 220 1 + 2) ([] ++ encodeQuantumGate (.cnot c t ‹_›)) :=
      let ⟨cx, hcx, hex⟩ := rIn; ⟨cx + 2, by omega, .ifZT (by simp [setR]) hex⟩
    have rElse := rD1.seq rIf2
    have rAll : Runs w emitFetchedGateClean ρ p ρ p (2 + (1 + cb B 220 1 + 2) + 4)
        ([] ++ ([] ++ encodeQuantumGate (.cnot c t ‹_›))) :=
      let ⟨cx, hcx, hex⟩ := rElse; ⟨cx + 4, by omega, .ifZF (by omega) hex⟩
    exact (rAll.mono (by unfold cb; have := one_le_pw B 1; have := one_le_pw B 2; have := one_le_pw B 3; omega)).out (by simp)
  | toffoli c1 c2 t _ _ =>
    simp only [gateKind, gateW1, gateW2, gateWT] at hK h1 h2 hT
    have rD1 := Runs.dec (w := w) rCKnd ρ p
    have hD1 : setR ρ rCKnd (ρ rCKnd - 1) = setR ρ rCKnd 1 := by rw [hK]
    rw [hD1] at rD1
    have rD2 := Runs.dec (w := w) rCKnd (setR ρ rCKnd 1) p
    have hD2 : setR (setR ρ rCKnd 1) rCKnd ((setR ρ rCKnd 1) rCKnd - 1) = setR ρ rCKnd 0 := by
      rw [setR_same, setR_setR]
    rw [hD2] at rD2
    have rI1 := Runs.inc (w := w) rCKnd (setR ρ rCKnd 0) p
    have hI1 : setR (setR ρ rCKnd 0) rCKnd ((setR ρ rCKnd 0) rCKnd + 1) = setR ρ rCKnd 1 := by
      rw [setR_same, setR_setR]
    rw [hI1] at rI1
    have rI2 := Runs.inc (w := w) rCKnd (setR ρ rCKnd 1) p
    have hI2 : setR (setR ρ rCKnd 1) rCKnd ((setR ρ rCKnd 1) rCKnd + 1) = ρ := by
      funext x; by_cases hx : x = rCKnd; · subst hx; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))); exact hK.symm
      · simp [setR, hx]
    rw [hI2] at rI2
    have rT := emitQToffoli_spec (w := w) B rCW1 rCW2 rCWT (by decide) (by decide) (by decide)
      ρ p hc (by rw [h1]; have := c1.isLt; omega) (by rw [h2]; have := c2.isLt; omega) (by rw [hT]; have := t.isLt; omega)
    rw [h1, h2, hT] at rT
    have rIn := rI1.seq (rI2.seq rT)
    have rIf3 : Runs w (.ifZ rCKnd (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQToffoli rCW1 rCW2 rCWT)))
        (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQH rCWT)))) (setR ρ rCKnd 0) p ρ p (1 + (1 + cb B 330 1) + 2)
        ([] ++ ([] ++ encodeQuantumGate (.toffoli c1 c2 t ‹_› ‹_›))) :=
      let ⟨cx, hcx, hex⟩ := rIn; ⟨cx + 2, by omega, .ifZT (by simp [setR]) hex⟩
    have rE2 := rD2.seq rIf3
    have rIf2 : Runs w (.ifZ rCKnd (.seq (.inc rCKnd) (emitQCNOT rCW1 rCWT))
        (.seq (.dec rCKnd) (.ifZ rCKnd (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQToffoli rCW1 rCW2 rCWT)))
          (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQH rCWT)))))) (setR ρ rCKnd 1) p ρ p (2 + (1 + (1 + cb B 330 1) + 2) + 4)
        ([] ++ ([] ++ ([] ++ encodeQuantumGate (.toffoli c1 c2 t ‹_› ‹_›)))) :=
      let ⟨cx, hcx, hex⟩ := rE2; ⟨cx + 4, by omega, .ifZF (by simp [setR]) hex⟩
    have rE1 := rD1.seq rIf2
    have rAll : Runs w emitFetchedGateClean ρ p ρ p (2 + (2 + (1 + (1 + cb B 330 1) + 2) + 4) + 4)
        ([] ++ ([] ++ ([] ++ ([] ++ encodeQuantumGate (.toffoli c1 c2 t ‹_› ‹_›))))) :=
      let ⟨cx, hcx, hex⟩ := rE1; ⟨cx + 4, by omega, .ifZF (by omega) hex⟩
    exact (rAll.mono (by unfold cb; have := one_le_pw B 1; have := one_le_pw B 2; have := one_le_pw B 3; omega)).out (by simp)
  | h t =>
    simp only [gateKind, gateW1, gateW2, gateWT] at hK h1 h2 hT
    have rD1 := Runs.dec (w := w) rCKnd ρ p
    have hD1 : setR ρ rCKnd (ρ rCKnd - 1) = setR ρ rCKnd 2 := by rw [hK]
    rw [hD1] at rD1
    have rD2 := Runs.dec (w := w) rCKnd (setR ρ rCKnd 2) p
    have hD2 : setR (setR ρ rCKnd 2) rCKnd ((setR ρ rCKnd 2) rCKnd - 1) = setR ρ rCKnd 1 := by
      rw [setR_same, setR_setR]
    rw [hD2] at rD2
    have rI1 := Runs.inc (w := w) rCKnd (setR ρ rCKnd 1) p
    have hI1 : setR (setR ρ rCKnd 1) rCKnd ((setR ρ rCKnd 1) rCKnd + 1) = setR ρ rCKnd 2 := by
      rw [setR_same, setR_setR]
    rw [hI1] at rI1
    have rI2 := Runs.inc (w := w) rCKnd (setR ρ rCKnd 2) p
    have hI2 : setR (setR ρ rCKnd 2) rCKnd ((setR ρ rCKnd 2) rCKnd + 1) = ρ := by
      funext x; by_cases hx : x = rCKnd; · subst hx; repeat (first | rw [setR_same] | (rw [setR_other] <;> (first | decide | skip))); exact hK.symm
      · simp [setR, hx]
    rw [hI2] at rI2
    have rH := emitQH_spec (w := w) B rCWT (by decide) ρ p hc (by rw [hT]; have := t.isLt; omega)
    rw [hT] at rH
    have rIn := rI1.seq (rI2.seq rH)
    have rIf3 : Runs w (.ifZ rCKnd (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQToffoli rCW1 rCW2 rCWT)))
        (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQH rCWT)))) (setR ρ rCKnd 1) p ρ p (1 + (1 + cb B 110 1) + 4)
        ([] ++ ([] ++ encodeQuantumGate (.h t))) :=
      let ⟨cx, hcx, hex⟩ := rIn; ⟨cx + 4, by omega, .ifZF (by simp [setR]) hex⟩
    have rE2 := rD2.seq rIf3
    have rIf2 : Runs w (.ifZ rCKnd (.seq (.inc rCKnd) (emitQCNOT rCW1 rCWT))
        (.seq (.dec rCKnd) (.ifZ rCKnd (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQToffoli rCW1 rCW2 rCWT)))
          (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQH rCWT)))))) (setR ρ rCKnd 2) p ρ p (2 + (1 + (1 + cb B 110 1) + 4) + 4)
        ([] ++ ([] ++ ([] ++ encodeQuantumGate (.h t)))) :=
      let ⟨cx, hcx, hex⟩ := rE2; ⟨cx + 4, by omega, .ifZF (by simp [setR]) hex⟩
    have rE1 := rD1.seq rIf2
    have rAll : Runs w emitFetchedGateClean ρ p ρ p (2 + (2 + (1 + (1 + cb B 110 1) + 4) + 4) + 4)
        ([] ++ ([] ++ ([] ++ ([] ++ encodeQuantumGate (.h t))))) :=
      let ⟨cx, hcx, hex⟩ := rE1; ⟨cx + 4, by omega, .ifZF (by omega) hex⟩
    exact (rAll.mono (by unfold cb; have := one_le_pw B 1; have := one_le_pw B 2; have := one_le_pw B 3; omega)).out (by simp)

/-- Full 2-pass bit-array RM emitter for `pruneBackwardCone`. -/
def pruneBackwardConeEmitter : ArrStmt NR :=
  let mark : ArrStmt NR :=
    .seq (.setBit 1 rCIdx) (.seq (.setBit 0 rCW1) (.seq (.setBit 0 rCW2) (.setBit 0 rCWT)))
  let pass1Body : ArrStmt NR :=
    .seq (.base (setE rCIdx (.reg rCL)))
      (.seq (.base fetchGateStmt)
        (.ifBit 0 rCW1 mark (.ifBit 0 rCW2 mark (.ifBit 0 rCWT mark (.base .skip)))))
  let pass2Body : ArrStmt NR :=
    .seq (.ifBit 1 rCIdx (.seq (.base fetchGateStmt) (.base emitFetchedGateClean)) (.base .skip))
      (.base (.inc rCIdx))
  .seq (.base (readHdr rCAnc rCOut))
    (.seq (.base (emitQHeader rCAnc rCOut))
      (.seq (.base countGatesStmt)
        (.seq (.setBit 0 rCOut)
          (.seq (.whileDec rCL pass1Body)
            (.seq (.base (clear rCIdx))
              (.whileDec rCL2 pass2Body))))))

theorem pruneBackwardConeEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B) :
    ∃ ρ p A', ArrRuns (encodeQuantumCircuit c) pruneBackwardConeEmitter
      (regs0 NR n) (encodeQuantumCircuit c).length arrs0 ρ p A' (cb B 20000 4)
      (encodeQuantumCircuit (pruneBackwardCone c)) := by
  have hAncB : c.ancillas ≤ B := by omega
  have hOutB : c.output.val ≤ B := by have := c.output.isLt; omega
  have hLenB : (encodeQuantumCircuit c).length ≤ B := by omega
  -- 1. Read header
  have rHdr := readHdr_spec c B rCAnc rCOut (by decide) (by decide) (by decide)
    (regs0 NR n) (encodeQuantumCircuit c).length (regs0_clean n)
    (regs0_ne_zero n rCAnc (by decide)) (regs0_ne_zero n rCOut (by decide))
    hLenB hAncB hOutB
  let ρ1 := setR (setR (regs0 NR n) rCAnc c.ancillas) rCOut c.output.val
  have hc1 : Clean ρ1 := ((regs0_clean n).setR rCAnc (by decide) c.ancillas).setR rCOut (by decide) c.output.val
  -- 2. Emit header
  have rEmitHdr := emitQHeader_spec (w := encodeQuantumCircuit c) B rCAnc rCOut (by decide) (by decide)
    ρ1 (encodeHeader c.ancillas c.output.val).length hc1
    (by dsimp [ρ1]; simp [setR_eq_ite]; omega) (by dsimp [ρ1]; simp; omega)
  have hHdrEq : encodeHeader (ρ1 rCAnc) (ρ1 rCOut) = encodeHeader c.ancillas c.output.val := by
    dsimp [ρ1]; congr 1 <;> simp [setR_eq_ite]
  rw [hHdrEq] at rEmitHdr
  -- 3. Count gates
  have rCnt := countGatesStmt_spec c B ρ1 hc1
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rFL (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG1 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG2 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG3 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCL (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCL2 (by decide)) hB
  let ρ2 := setR (setR ρ1 rCL c.gates.length) rCL2 c.gates.length
  have hc2 : Clean ρ2 := (hc1.setR rCL (by decide) c.gates.length).setR rCL2 (by decide) c.gates.length
  -- 4. Set live[out] := true
  have rSetOut : ArrRuns (encodeQuantumCircuit c) (.setBit 0 rCOut)
      ρ2 (encodeQuantumCircuit c).length arrs0
      ρ2 (encodeQuantumCircuit c).length (coneArrs c.output c.gates c.gates.length)
      (2 * B + 3) [] := by
    have hOutVal : ρ2 rCOut = c.output.val := by dsimp [ρ2, ρ1]; simp [setR_eq_ite]
    refine ⟨2 * ρ2 rCOut + 3, by omega, ?_⟩
    have hAeq : setArr arrs0 0 (ρ2 rCOut) = coneArrs c.output c.gates c.gates.length := by
      rw [hOutVal, coneArrs_end]
    rw [← hAeq]
    exact .setBit
  -- 5. Pass 1: backward loop from idx = c.gates.length down to 0
  let mark : ArrStmt NR :=
    .seq (.setBit 1 rCIdx) (.seq (.setBit 0 rCW1) (.seq (.setBit 0 rCW2) (.setBit 0 rCWT)))
  let pass1Body : ArrStmt NR :=
    .seq (.base (setE rCIdx (.reg rCL)))
      (.seq (.base fetchGateStmt)
        (.ifBit 0 rCW1 mark (.ifBit 0 rCW2 mark (.ifBit 0 rCWT mark (.base .skip)))))
  have hPass1 : ∀ (k : Nat) (ρ : Regs NR) (p : Nat),
      k ≤ c.gates.length → Clean ρ → p ≤ B →
      ρ rCL = k → ρ rCL2 = c.gates.length →
      ρ rFL = 0 → ρ rG1 = 0 → ρ rG2 = 0 → ρ rG3 = 0 →
      ρ rCPos = 0 → ρ rCTmp = 0 →
      ρ rCIdx ≤ B → ρ rCKnd ≤ B → ρ rCW1 ≤ B → ρ rCW2 ≤ B → ρ rCWT ≤ B →
      ∃ ρ' p', Clean ρ' ∧ p' ≤ B ∧
        ρ' rCL = 0 ∧ ρ' rCL2 = c.gates.length ∧
        ρ' rFL = 0 ∧ ρ' rG1 = 0 ∧ ρ' rG2 = 0 ∧ ρ' rG3 = 0 ∧
        ρ' rCPos = 0 ∧ ρ' rCTmp = 0 ∧
        ρ' rCIdx ≤ B ∧ ρ' rCKnd ≤ B ∧ ρ' rCW1 ≤ B ∧ ρ' rCW2 ≤ B ∧ ρ' rCWT ≤ B ∧
        ArrRuns (encodeQuantumCircuit c) (.whileDec rCL pass1Body)
          ρ p (coneArrs c.output c.gates k)
          ρ' p' (coneArrs c.output c.gates 0) (k * cb B 7000 3 + 2) [] := by
    intro k
    induction k with
    | zero =>
      intro ρ p _ hc hp hL hL2 hFL hG1 hG2 hG3 hPos hTmp hIdx hK h1 h2 hT
      exact ⟨ρ, p, hc, hp, hL, hL2, hFL, hG1, hG2, hG3, hPos, hTmp, hIdx, hK, h1, h2, hT,
        ⟨2, by omega, .whileDecZ hL⟩⟩
    | succ k ih =>
      intro ρ p hk hc hp hL hL2 hFL hG1 hG2 hG3 hPos hTmp hIdx hK h1 h2 hT
      let ρd := setR ρ rCL k
      have hcd : Clean ρd := hc.setR rCL (by decide) k
      have hSetIdx := setE_spec (w := encodeQuantumCircuit c) B rCIdx (by decide) (.reg rCL)
        ⟨fun r hr => by simp [Ex.regs] at hr; rw [hr]; decide, by simp [Ex.need]⟩
        ρd p hcd (by simp only [Ex.AllLe, ρd]; simp; omega) hIdx
      have hIdxVal : (Ex.reg rCL).eval ρd = k := by simp only [Ex.eval, ρd]; simp
      rw [hIdxVal] at hSetIdx
      let ρi := setR ρd rCIdx k
      have hci : Clean ρi := hcd.setR rCIdx (by decide) k
      have hFetch := fetchGateStmt_spec c B ρi p hci
        (by dsimp [ρi, ρd]; simp [setR_eq_ite]; exact hFL) (by dsimp [ρi, ρd]; simp [setR_eq_ite]; exact hG1)
        (by dsimp [ρi, ρd]; simp [setR_eq_ite]; exact hG2) (by dsimp [ρi, ρd]; simp [setR_eq_ite]; exact hG3)
        (by dsimp [ρi, ρd]; simp [setR_eq_ite]; exact hPos) (by dsimp [ρi, ρd]; simp [setR_eq_ite]; exact hTmp)
        (by dsimp [ρi]; simp; omega) hp
        (by dsimp [ρi, ρd]; simp [setR_eq_ite]; omega) (by dsimp [ρi, ρd]; simp [setR_eq_ite]; omega)
        (by dsimp [ρi, ρd]; simp [setR_eq_ite]; omega) (by dsimp [ρi, ρd]; simp [setR_eq_ite]; omega) hB
      have hIdxEq : ρi rCIdx = k := by dsimp [ρi]; simp
      let g : QGate (n + c.ancillas) := c.gates[k]'(by omega)
      let ρf := setR (setR (setR (setR ρi rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g)
      have hcf : Clean ρf := (((hci.setR rCKnd (by decide) _).setR rCW1 (by decide) _).setR rCW2 (by decide) _).setR rCWT (by decide) _
      have hFetch' : Runs (encodeQuantumCircuit c) fetchGateStmt ρi p ρf (encodeQuantumCircuit c).length (cb B 6000 3) [] := by
        simpa only [ρf, g, hIdxEq] using hFetch
      have hW1le : gateW1 g ≤ B := Nat.le_trans (Nat.le_of_lt (gateW1_lt g)) (by omega)
      have hW2le : gateW2 g ≤ B := Nat.le_trans (Nat.le_of_lt (gateW2_lt g)) (by omega)
      have hWTle : gateWT g ≤ B := Nat.le_trans (Nat.le_of_lt (gateWT_lt g)) (by omega)
      have hKle : gateKind g ≤ B := Nat.le_trans (gateKind_lt g) (by omega)
      have hMarkRuns : gateTouchesLive g (coneState c.output (c.gates.drop (k + 1))).2 = true →
          ArrRuns (encodeQuantumCircuit c) mark ρf (encodeQuantumCircuit c).length
            (coneArrs c.output c.gates (k + 1)) ρf (encodeQuantumCircuit c).length
            (coneArrs c.output c.gates k) (8 * B + 12) [] := by
        intro ht
        let pEnd := (encodeQuantumCircuit c).length
        let A0 := coneArrs c.output c.gates (k + 1)
        let A1 := setArr A0 1 k
        let A2 := setArr A1 0 (gateW1 g)
        let A3 := setArr A2 0 (gateW2 g)
        have s0 : ArrRuns (encodeQuantumCircuit c) (.setBit 1 rCIdx) ρf pEnd A0 ρf pEnd A1 (2 * B + 3) [] :=
          ⟨2 * ρf rCIdx + 3, by dsimp [ρf, ρi]; simp [setR_eq_ite]; omega, by
            have he : ρf rCIdx = k := by dsimp [ρf, ρi]; simp [setR_eq_ite]
            dsimp [A1]; rw [← he]; exact .setBit⟩
        have s1 : ArrRuns (encodeQuantumCircuit c) (.setBit 0 rCW1) ρf pEnd A1 ρf pEnd A2 (2 * B + 3) [] :=
          ⟨2 * ρf rCW1 + 3, by dsimp [ρf]; simp [setR_eq_ite]; omega, by
            have he : ρf rCW1 = gateW1 g := by dsimp [ρf]; simp [setR_eq_ite]
            dsimp [A2]; rw [← he]; exact .setBit⟩
        have s2 : ArrRuns (encodeQuantumCircuit c) (.setBit 0 rCW2) ρf pEnd A2 ρf pEnd A3 (2 * B + 3) [] :=
          ⟨2 * ρf rCW2 + 3, by dsimp [ρf]; simp [setR_eq_ite]; omega, by
            have he : ρf rCW2 = gateW2 g := by dsimp [ρf]; simp [setR_eq_ite]
            dsimp [A3]; rw [← he]; exact .setBit⟩
        have s3 : ArrRuns (encodeQuantumCircuit c) (.setBit 0 rCWT) ρf pEnd A3 ρf pEnd (coneArrs c.output c.gates k) (2 * B + 3) [] :=
          ⟨2 * ρf rCWT + 3, by dsimp [ρf]; simp; omega, by
            have he : ρf rCWT = gateWT g := by dsimp [ρf]; simp
            have ha := coneArrs_step_true c.output c.gates k (by omega) ht
            dsimp [A3, A2, A1, A0]; rw [← ha, ← he]; exact .setBit⟩
        have hall := s0.seq (s1.seq (s2.seq s3))
        exact (hall.mono (by omega))
      have hBranch : ArrRuns (encodeQuantumCircuit c)
          (.ifBit 0 rCW1 mark (.ifBit 0 rCW2 mark (.ifBit 0 rCWT mark (.base .skip))))
          ρf (encodeQuantumCircuit c).length (coneArrs c.output c.gates (k + 1))
          ρf (encodeQuantumCircuit c).length (coneArrs c.output c.gates k) (20 * B + 30) [] := by
        have htl := gateTouchesLive_iff_arrs c.output c.gates k g
        have hw1eq : ρf rCW1 = gateW1 g := by dsimp [ρf]; simp [setR_eq_ite]
        have hw2eq : ρf rCW2 = gateW2 g := by dsimp [ρf]; simp [setR_eq_ite]
        have hwteq : ρf rCWT = gateWT g := by dsimp [ρf]; simp
        cases hb1 : coneArrs c.output c.gates (k + 1) 0 (gateW1 g) with
        | true =>
          have ht : gateTouchesLive g (coneState c.output (c.gates.drop (k + 1))).2 = true := by
            rw [htl, hb1]; rfl
          obtain ⟨cm, hcm, hem⟩ := hMarkRuns ht
          exact ⟨2 * ρf rCW1 + 3 + cm, by omega, .ifBitT (by rw [hw1eq]; exact hb1) hem⟩
        | false =>
          cases hb2 : coneArrs c.output c.gates (k + 1) 0 (gateW2 g) with
          | true =>
            have ht : gateTouchesLive g (coneState c.output (c.gates.drop (k + 1))).2 = true := by
              rw [htl, hb2]; simp
            obtain ⟨cm, hcm, hem⟩ := hMarkRuns ht
            exact ⟨2 * ρf rCW1 + 3 + ((2 * ρf rCW2 + 3 + cm) + 1), by omega,
              .ifBitF (by rw [hw1eq]; exact hb1) (.ifBitT (by rw [hw2eq]; exact hb2) hem)⟩
          | false =>
            cases hbt : coneArrs c.output c.gates (k + 1) 0 (gateWT g) with
            | true =>
              have ht : gateTouchesLive g (coneState c.output (c.gates.drop (k + 1))).2 = true := by
                rw [htl, hbt]; simp
              obtain ⟨cm, hcm, hem⟩ := hMarkRuns ht
              exact ⟨2 * ρf rCW1 + 3 + ((2 * ρf rCW2 + 3 + ((2 * ρf rCWT + 3 + cm) + 1)) + 1), by omega,
                .ifBitF (by rw [hw1eq]; exact hb1)
                  (.ifBitF (by rw [hw2eq]; exact hb2) (.ifBitT (by rw [hwteq]; exact hbt) hem))⟩
            | false =>
              have hf : gateTouchesLive g (coneState c.output (c.gates.drop (k + 1))).2 = false := by
                rw [htl, hb1, hb2, hbt]; rfl
              have hAeq := coneArrs_step_false c.output c.gates k (by omega) hf
              rw [← hAeq]
              exact ⟨2 * ρf rCW1 + 3 + ((2 * ρf rCW2 + 3 + ((2 * ρf rCWT + 3 + (0 + 1)) + 1)) + 1), by omega,
                .ifBitF (by rw [hw1eq]; exact hb1)
                  (.ifBitF (by rw [hw2eq]; exact hb2)
                    (.ifBitF (by rw [hwteq]; exact hbt) (.base (.skip _ _))))⟩
      have hBodyRuns := (ArrRuns.of_base _ hSetIdx).seq ((ArrRuns.of_base _ hFetch').seq hBranch)
      obtain ⟨ρ', p', hc', hp', hL', hL2', hFL', hG1', hG2', hG3', hPos', hTmp', hIdx', hK', h1', h2', hT', hRest⟩ :=
        ih ρf (encodeQuantumCircuit c).length (by omega) hcf hLenB
          (by dsimp [ρf, ρi, ρd]; simp [setR_eq_ite]) (by dsimp [ρf, ρi, ρd]; simp [setR_eq_ite]; exact hL2)
          (by dsimp [ρf, ρi, ρd]; simp [setR_eq_ite]; exact hFL) (by dsimp [ρf, ρi, ρd]; simp [setR_eq_ite]; exact hG1)
          (by dsimp [ρf, ρi, ρd]; simp [setR_eq_ite]; exact hG2) (by dsimp [ρf, ρi, ρd]; simp [setR_eq_ite]; exact hG3)
          (by dsimp [ρf, ρi, ρd]; simp [setR_eq_ite]; exact hPos) (by dsimp [ρf, ρi, ρd]; simp [setR_eq_ite]; exact hTmp)
          (by dsimp [ρf, ρi]; simp [setR_eq_ite]; omega) (by dsimp [ρf]; simp [setR_eq_ite]; omega)
          (by dsimp [ρf]; simp [setR_eq_ite]; omega) (by dsimp [ρf]; simp [setR_eq_ite]; omega) (by dsimp [ρf]; simp; omega)
      refine ⟨ρ', p', hc', hp', hL', hL2', hFL', hG1', hG2', hG3', hPos', hTmp', hIdx', hK', h1', h2', hT', ?_⟩
      obtain ⟨cb1, hcb1, heb1⟩ := hBodyRuns
      obtain ⟨cr, hcr, her⟩ := hRest
      refine ⟨2 + cb1 + 1 + cr, ?_, ?_⟩
      · have hsetC : cb B ((Ex.reg rCL).cc + 20) (max (Ex.reg rCL).dd 1) ≤ cb B 40 3 := by
          simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
        have hlin : 20 * B + 30 + (6 * B + 6) + 10 ≤ cb B 80 3 :=
          Nat.le_trans (by have h := cb_lin (B := B) 26 46 (Nat.le_refl B); unfold cb at h ⊢; omega) (Nat.le_trans (cb_c (c := 72) (c' := 80) (by omega)) (cb_d (d := 1) (d' := 3) (by omega)))
        have hmul : (k + 1) * cb B 7000 3 = k * cb B 7000 3 + cb B 7000 3 := Nat.succ_mul ..
        unfold cb at hsetC hlin hcb1 hcr hmul ⊢; have := one_le_pw B 3; omega
      · simpa using ArrExec.whileDecS hL heb1 her
  obtain ⟨ρ3, p3, hc3, hp3, hL3, hL23, hFL3, hG13, hG23, hG33, hPos3, hTmp3, hIdx3, hK3, h13, h23, hT3, rPass1⟩ :=
    hPass1 c.gates.length ρ2 (encodeQuantumCircuit c).length (Nat.le_refl _) hc2 hLenB
      (by dsimp [ρ2]; simp [setR_eq_ite]) (by dsimp [ρ2]; simp)
      (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rFL (by decide))
      (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG1 (by decide))
      (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG2 (by decide))
      (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG3 (by decide))
      (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCPos (by decide))
      (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCTmp (by decide))
      (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCIdx (by decide)]; omega)
      (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCKnd (by decide)]; omega)
      (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCW1 (by decide)]; omega)
      (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCW2 (by decide)]; omega)
      (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCWT (by decide)]; omega)
  -- 6. Clear rCIdx before Pass 2
  have rClrIdx := clear_spec (w := encodeQuantumCircuit c) rCIdx ρ3 p3
  let ρ4 := setR ρ3 rCIdx 0
  have hc4 : Clean ρ4 := hc3.setR rCIdx (by decide) 0
  -- 7. Pass 2: forward emit over idx = 0 .. c.gates.length - 1
  let pass2Body : ArrStmt NR :=
    .seq (.ifBit 1 rCIdx (.seq (.base fetchGateStmt) (.base emitFetchedGateClean)) (.base .skip))
      (.base (.inc rCIdx))
  have hPass2 : ∀ (rem : Nat) (ρ : Regs NR) (p : Nat),
      rem ≤ c.gates.length → Clean ρ → p ≤ B →
      ρ rCL2 = rem → ρ rCIdx = c.gates.length - rem →
      ρ rFL = 0 → ρ rG1 = 0 → ρ rG2 = 0 → ρ rG3 = 0 →
      ρ rCPos = 0 → ρ rCTmp = 0 →
      ρ rCKnd ≤ B → ρ rCW1 ≤ B → ρ rCW2 ≤ B → ρ rCWT ≤ B →
      ∃ ρ' p', ArrRuns (encodeQuantumCircuit c) (.whileDec rCL2 pass2Body)
        ρ p (coneArrs c.output c.gates 0) ρ' p' (coneArrs c.output c.gates 0)
        (rem * cb B 7000 3 + 2)
        (encodeQuantumGates (filterByIdx (coneState c.output c.gates).1 (c.gates.length - rem)
          (c.gates.drop (c.gates.length - rem)))) := by
    intro rem
    induction rem with
    | zero =>
      intro ρ p _ _ _ hL2 _ _ _ _ _ _ _ _ _ _ _
      simp only [Nat.sub_zero, List.drop_length, filterByIdx, encodeQuantumGates]
      exact ⟨ρ, p, ⟨2, by omega, .whileDecZ hL2⟩⟩
    | succ rem ih =>
      intro ρ p hrem hc hp hL2 hIdx hFL hG1 hG2 hG3 hPos hTmp hK h1 h2 hT
      let idx := c.gates.length - (rem + 1)
      have hidxLt : idx < c.gates.length := by omega
      have hdrop : c.gates.drop idx = (c.gates[idx]'hidxLt) :: c.gates.drop (idx + 1) :=
        List.drop_eq_getElem_cons hidxLt
      have hidxNext : idx + 1 = c.gates.length - rem := by omega
      let ρd := setR ρ rCL2 rem
      have hcd : Clean ρd := hc.setR rCL2 (by decide) rem
      have hIdxD : ρd rCIdx = idx := by dsimp [ρd]; simp [setR_eq_ite]; exact hIdx
      have hkeep : coneArrs c.output c.gates 0 1 (ρd rCIdx) = (coneState c.output c.gates).1 idx := by
        rw [hIdxD, coneArrs_zero_keep]
      cases hk : (coneState c.output c.gates).1 idx with
      | true =>
        have hFetch := fetchGateStmt_spec c B ρd p hcd
          (by dsimp [ρd]; simp [setR_eq_ite]; exact hFL) (by dsimp [ρd]; simp [setR_eq_ite]; exact hG1)
          (by dsimp [ρd]; simp [setR_eq_ite]; exact hG2) (by dsimp [ρd]; simp [setR_eq_ite]; exact hG3)
          (by dsimp [ρd]; simp [setR_eq_ite]; exact hPos) (by dsimp [ρd]; simp [setR_eq_ite]; exact hTmp)
          (by rw [hIdxD]; exact hidxLt) hp
          (by dsimp [ρd]; simp [setR_eq_ite]; omega) (by dsimp [ρd]; simp [setR_eq_ite]; omega)
          (by dsimp [ρd]; simp [setR_eq_ite]; omega) (by dsimp [ρd]; simp [setR_eq_ite]; omega) hB
        let g := c.gates[idx]'hidxLt
        let ρf := setR (setR (setR (setR ρd rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g)
        have hcf : Clean ρf := (((hcd.setR rCKnd (by decide) _).setR rCW1 (by decide) _).setR rCW2 (by decide) _).setR rCWT (by decide) _
        have hFetch' : Runs (encodeQuantumCircuit c) fetchGateStmt ρd p ρf (encodeQuantumCircuit c).length (cb B 6000 3) [] := by
          simpa only [ρf, g, hIdxD] using hFetch
        have hEmit := emitFetchedGateClean_spec (w := encodeQuantumCircuit c) B g ρf (encodeQuantumCircuit c).length hcf
          (by dsimp [ρf]; simp [setR_eq_ite]) (by dsimp [ρf]; simp [setR_eq_ite]) (by dsimp [ρf]; simp [setR_eq_ite]) (by dsimp [ρf]; simp) (by omega)
        have hInc := Runs.inc (w := encodeQuantumCircuit c) rCIdx ρf (encodeQuantumCircuit c).length
        have hIdxF : ρf rCIdx = idx := by dsimp [ρf]; simp [setR_eq_ite]; exact hIdxD
        rw [hIdxF] at hInc
        let ρnext := setR ρf rCIdx (idx + 1)
        have hW1le : gateW1 g ≤ B := Nat.le_trans (Nat.le_of_lt (gateW1_lt g)) (by omega)
        have hW2le : gateW2 g ≤ B := Nat.le_trans (Nat.le_of_lt (gateW2_lt g)) (by omega)
        have hWTle : gateWT g ≤ B := Nat.le_trans (Nat.le_of_lt (gateWT_lt g)) (by omega)
        have hKle : gateKind g ≤ B := Nat.le_trans (gateKind_lt g) (by omega)
        obtain ⟨ρ', p', hRest⟩ := ih ρnext (encodeQuantumCircuit c).length (by omega)
          (hcf.setR rCIdx (by decide) _) hLenB
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite]) (by dsimp [ρnext]; simp; exact hidxNext)
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite]; exact hFL) (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite]; exact hG1)
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite]; exact hG2) (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite]; exact hG3)
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite]; exact hPos) (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite]; exact hTmp)
          (by dsimp [ρnext, ρf]; simp [setR_eq_ite]; exact hKle) (by dsimp [ρnext, ρf]; simp [setR_eq_ite]; exact hW1le)
          (by dsimp [ρnext, ρf]; simp [setR_eq_ite]; exact hW2le) (by dsimp [ρnext, ρf]; simp [setR_eq_ite]; exact hWTle)
        refine ⟨ρ', p', ?_⟩
        obtain ⟨cf, hcf', hef⟩ := hFetch'
        obtain ⟨ce, hce', hee⟩ := hEmit
        obtain ⟨ci, hci', hei⟩ := hInc
        obtain ⟨cr, hcr', her⟩ := hRest
        have hBodyExec : ArrExec (encodeQuantumCircuit c) pass2Body ρd p (coneArrs c.output c.gates 0) ρnext (encodeQuantumCircuit c).length (coneArrs c.output c.gates 0) (2 * ρd rCIdx + 3 + (cf + ce) + ci) (([] ++ encodeQuantumGate g) ++ []) := ArrExec.seq (ArrExec.ifBitT (by rw [hkeep, hk]) (.seq (.base hef) (.base hee))) (.base hei)
        refine ⟨2 + (2 * ρd rCIdx + 3 + (cf + ce) + ci) + 1 + cr, ?_, ?_⟩
        · have h1 : cb B 500 1 ≤ cb B 500 3 := cb_d (by omega)
          have h2 : 2 * ρd rCIdx + 10 ≤ cb B 12 3 :=
            Nat.le_trans (cb_lin 2 10 (by rw [hIdxD]; omega)) (cb_d (d := 1) (d' := 3) (by omega))
          have hmul : (rem + 1) * cb B 7000 3 = rem * cb B 7000 3 + cb B 7000 3 := Nat.succ_mul ..
          unfold cb at h1 h2 hcf' hce' hcr' hmul ⊢; have := one_le_pw B 3; omega
        · have houtEq : (([] ++ encodeQuantumGate g) ++ []) ++
              encodeQuantumGates (filterByIdx (coneState c.output c.gates).1 (c.gates.length - rem)
                (c.gates.drop (c.gates.length - rem))) =
              encodeQuantumGates (filterByIdx (coneState c.output c.gates).1 idx (c.gates.drop idx)) := by
            rw [hdrop]
            simp only [filterByIdx, hk, ↓reduceIte, encodeQuantumGates, hidxNext,
              List.nil_append, List.append_nil, g]
          rw [← houtEq]
          exact .whileDecS hL2 hBodyExec her
      | false =>
        have hInc := Runs.inc (w := encodeQuantumCircuit c) rCIdx ρd p
        rw [hIdxD] at hInc
        let ρnext := setR ρd rCIdx (idx + 1)
        obtain ⟨ρ', p', hRest⟩ := ih ρnext p (by omega) (hcd.setR rCIdx (by decide) _) hp
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]) (by dsimp [ρnext]; simp; exact hidxNext)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact hFL) (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact hG1)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact hG2) (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact hG3)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact hPos) (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact hTmp)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; omega) (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; omega)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; omega) (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; omega)
        refine ⟨ρ', p', ?_⟩
        obtain ⟨ci, hci', hei⟩ := hInc
        obtain ⟨cr, hcr', her⟩ := hRest
        have hBodyExec : ArrExec (encodeQuantumCircuit c) pass2Body ρd p (coneArrs c.output c.gates 0) ρnext p (coneArrs c.output c.gates 0) (2 * ρd rCIdx + 3 + (0 + 1) + ci) ([] ++ []) := ArrExec.seq (ArrExec.ifBitF (by rw [hkeep, hk]) (.base (.skip _ _))) (.base hei)
        refine ⟨2 + (2 * ρd rCIdx + 3 + (0 + 1) + ci) + 1 + cr, ?_, ?_⟩
        · have h2 : 2 * ρd rCIdx + 10 ≤ cb B 12 3 :=
            Nat.le_trans (cb_lin 2 10 (by rw [hIdxD]; omega)) (cb_d (d := 1) (d' := 3) (by omega))
          have hmul : (rem + 1) * cb B 7000 3 = rem * cb B 7000 3 + cb B 7000 3 := Nat.succ_mul ..
          unfold cb at h2 hcr' hmul ⊢; have := one_le_pw B 3; omega
        · have houtEq : ([] ++ []) ++
              encodeQuantumGates (filterByIdx (coneState c.output c.gates).1 (c.gates.length - rem)
                (c.gates.drop (c.gates.length - rem))) =
              encodeQuantumGates (filterByIdx (coneState c.output c.gates).1 idx (c.gates.drop idx)) := by
            rw [hdrop]
            simp only [filterByIdx, hk, Bool.false_eq_true, ↓reduceIte, hidxNext, List.nil_append]
          rw [← houtEq]
          exact .whileDecS hL2 hBodyExec her
  obtain ⟨ρ5, p5, rPass2⟩ := hPass2 c.gates.length ρ4 p3 (Nat.le_refl _) hc4 hp3
    (by dsimp [ρ4]; simp [setR_eq_ite]; exact hL23) (by dsimp [ρ4]; simp)
    (by dsimp [ρ4]; simp [setR_eq_ite]; exact hFL3) (by dsimp [ρ4]; simp [setR_eq_ite]; exact hG13)
    (by dsimp [ρ4]; simp [setR_eq_ite]; exact hG23) (by dsimp [ρ4]; simp [setR_eq_ite]; exact hG33)
    (by dsimp [ρ4]; simp [setR_eq_ite]; exact hPos3) (by dsimp [ρ4]; simp [setR_eq_ite]; exact hTmp3)
    (by dsimp [ρ4]; simp [setR_eq_ite]; omega) (by dsimp [ρ4]; simp [setR_eq_ite]; omega)
    (by dsimp [ρ4]; simp [setR_eq_ite]; omega) (by dsimp [ρ4]; simp [setR_eq_ite]; omega)
  simp only [Nat.sub_self, List.drop_zero, ← pruneBackwardConeGates_eq_filterByIdx] at rPass2
  -- Chain all 7 stages
  have rAll :=
    (ArrRuns.of_base arrs0 rHdr).seq
      ((ArrRuns.of_base arrs0 rEmitHdr).seq
        ((ArrRuns.of_base arrs0 rCnt).seq
          (rSetOut.seq
            (rPass1.seq
              ((ArrRuns.of_base (coneArrs c.output c.gates 0) rClrIdx).seq rPass2)))))
  refine ⟨ρ5, p5, coneArrs c.output c.gates 0, ?_⟩
  have hOutFinal : [] ++ (encodeHeader c.ancillas c.output.val ++ ([] ++ ([] ++ ([] ++
      ([] ++ encodeQuantumGates (pruneBackwardConeGates c.output c.gates)))))) =
      encodeQuantumCircuit (pruneBackwardCone c) := by
    simp [encodeQuantumCircuit, pruneBackwardCone]
  rw [hOutFinal] at rAll
  refine rAll.mono ?_
  have h1 : cb B 410 2 ≤ cb B 410 4 := cb_d (by omega)
  have h2 : cb B 220 1 ≤ cb B 220 4 := cb_d (by omega)
  have h3 : cb B 1600 3 ≤ cb B 1600 4 := cb_d (by omega)
  have h4 : 2 * B + 3 + (6 * ρ3 rCIdx + 2) + 4 ≤ cb B 20 4 :=
    Nat.le_trans (by have h := cb_lin (B := B) 8 9 (Nat.le_refl B); have := hIdx3; unfold cb at h ⊢; omega) (Nat.le_trans (cb_c (c := 17) (c' := 20) (by omega)) (cb_d (d := 1) (d' := 4) (by omega)))
  have h5 : c.gates.length * cb B 7000 3 ≤ cb B 7000 4 := by
    unfold cb
    calc c.gates.length * (7000 * (B + 1) ^ 3)
        ≤ (B + 1) * (7000 * (B + 1) ^ 3) := Nat.mul_le_mul_right _ (by omega)
      _ = 7000 * ((B + 1) ^ 3 * (B + 1)) := by rw [Nat.mul_left_comm, Nat.mul_comm (B + 1)]
      _ = 7000 * (B + 1) ^ 4 := by rw [← Nat.pow_succ]
  have h1' : cb B 410 2 + cb B 220 1 + cb B 1600 3 + (2 * B + 3 + (6 * ρ3 rCIdx + 2) + 4) +
      2 * (c.gates.length * cb B 7000 3) ≤ cb B 20000 4 := by
    unfold cb at h1 h2 h3 h4 h5 ⊢
    have := one_le_pw B 4
    omega
  omega

/-- **HEADLINE P-UNIFORMITY THEOREM (PROVED, ZERO `sorry`).**
    `pruneBackwardCone` unconditionally preserves `PUniformQuantum` for every P-uniform,
    polynomial-size quantum circuit family. -/
theorem pruneBackwardCone_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => pruneBackwardCone (f n)) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  let B : Nat → Nat := fun n => n + (f n).ancillas + (f n).gates.length + Lb n + 10
  have hB1 : PolyBounded (fun n => B n + 1) :=
    PolyBounded.add
      (PolyBounded.add
        (PolyBounded.add (PolyBounded.add (PolyBounded.add hn hAnc) hGates) hLb)
        (PolyBounded.const 10))
      (PolyBounded.const 1)
  have hcost : PolyBounded (fun n => cb (B n) 20000 4) :=
    PolyBounded.mono (fun _ => Nat.le_refl _) (PolyBounded.scale 20000 (polyBounded_pow hB1 4))
  unfold PUniformQuantum
  refine arr_polyTime_compose hU pruneBackwardConeEmitter
    (fun n => encodeQuantumCircuit (pruneBackwardCone (f n)))
    (fun n => cb (B n) 20000 4) hcost ?_
  intro n
  obtain ⟨ρ, p, A', c, hc, he⟩ :=
    pruneBackwardConeEmitter_spec (f n) (B n) (by dsimp [B]; have := hlen n; omega)
  exact ⟨ρ, p, A', c, hc, he⟩

/-- **PROVED.** `normalizeConeH := pruneBackwardCone ∘ reduceH` is unconditionally P-uniform. -/
theorem normalizeConeH_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => normalizeConeH (f n)) :=
  pruneBackwardCone_pUniform (fun n => reduceH (f n))
    (reduceH_pUniform f hU hAnc hGates) hAnc
    (PolyBounded.mono (fun n => reduceH_gates_le (f n)) hGates)

/-! ## 3. Strictly Stronger `UniformP` Simulation Theorems -/

/-- **HEADLINE SIMULATION THEOREM 1 (PROVED).**
    Any P-uniform poly-size deciding family whose backward light-cone pruned circuit is
    `SplitLogToffoli` decides a language in `UniformP`. -/
theorem coneSplitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hunif : PUniformQuantum f)
    (hanc : PolyBounded (fun n => (f n).ancillas))
    (hsz : PolyBounded (fun n => (f n).gates.length))
    (hdec : DecidesQuantum f L)
    (hsplit : SplitLogToffoli (fun n => pruneBackwardCone (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (pruneBackwardCone_pUniform f hunif hanc hsz)
    hanc
    (PolyBounded.mono (fun n => pruneBackwardCone_gates_le (f n)) hsz)
    (pruneBackwardCone_decides hdec)
    hsplit

/-- **HEADLINE SIMULATION THEOREM 2 (PROVED).**
    Any P-uniform poly-size deciding family whose backward light-cone pruned circuit has
    `O(log n)` Hadamards decides a language in `UniformP`. -/
theorem coneLogH_in_uniformP {L : Language} {f : QuantumFamily}
    (hunif : PUniformQuantum f)
    (hanc : PolyBounded (fun n => (f n).ancillas))
    (hsz : PolyBounded (fun n => (f n).gates.length))
    (hdec : DecidesQuantum f L)
    (hlogH : LogHadamard (fun n => pruneBackwardCone (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => pruneBackwardCone (f n)) L
    (pruneBackwardCone_pUniform f hunif hanc hsz)
    hanc
    (PolyBounded.mono (fun n => pruneBackwardCone_gates_le (f n)) hsz)
    (pruneBackwardCone_decides hdec)
    hlogH

/-- **HEADLINE SIMULATION THEOREM 3 (PROVED).**
    `normalizeConeH := pruneBackwardCone ∘ reduceH` + `SplitLogToffoli` implies `UniformP`. -/
theorem normalizeConeH_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hunif : PUniformQuantum f)
    (hanc : PolyBounded (fun n => (f n).ancillas))
    (hsz : PolyBounded (fun n => (f n).gates.length))
    (hdec : DecidesQuantum f L)
    (hsplit : SplitLogToffoli (fun n => normalizeConeH (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (normalizeConeH_pUniform f hunif hanc hsz)
    hanc
    (PolyBounded.mono (fun n => normalizeConeH_gates_le (f n)) hsz)
    (normalizeConeH_decides hdec)
    hsplit

/-- **HEADLINE SIMULATION THEOREM 4 (PROVED).**
    `normalizeConeH := pruneBackwardCone ∘ reduceH` + `LogHadamard` implies `UniformP`. -/
theorem normalizeConeH_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hunif : PUniformQuantum f)
    (hanc : PolyBounded (fun n => (f n).ancillas))
    (hsz : PolyBounded (fun n => (f n).gates.length))
    (hdec : DecidesQuantum f L)
    (hlogH : LogHadamard (fun n => normalizeConeH (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => normalizeConeH (f n)) L
    (normalizeConeH_pUniform f hunif hanc hsz)
    hanc
    (PolyBounded.mono (fun n => normalizeConeH_gates_le (f n)) hsz)
    (normalizeConeH_decides hdec)
    hlogH

/-! ## 4. Explicit Strict-Separation Witness (`coneWitnessFamily`) -/

/-- `k` interleaved `[H a, Toffoli(a, b, c)]` pairs on disconnected ancillas. -/
def repeatHT {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) : Nat → List (QGate m)
  | 0 => []
  | k + 1 => .h a :: .toffoli a b c ha hb :: repeatHT a b c ha hb k

theorem repeatHT_length {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k, (repeatHT a b c ha hb k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp [repeatHT, repeatHT_length a b c ha hb k]; omega

theorem repeatHT_hCount {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k, hCount (repeatHT a b c ha hb k) = k
  | 0 => rfl
  | k + 1 => by simp [repeatHT, hCount, repeatHT_hCount a b c ha hb k]

theorem repeatHT_toffoliCount {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k, toffoliCount (repeatHT a b c ha hb k) = k
  | 0 => rfl
  | k + 1 => by simp [repeatHT, toffoliCount, repeatHT_toffoliCount a b c ha hb k]

/-- Explicit witness family: `n` interleaved `(H, Toffoli)` gates on ancillas `0, 1, 2`,
    followed by a single `X` on fresh zeroed ancilla `output = 3`. -/
def coneWitnessFamily : QuantumFamily := fun n =>
  { ancillas := 4
    gates :=
      repeatHT ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) n ++
      [.x ⟨3, by omega⟩]
    output := ⟨3, by omega⟩ }

def coneWitnessLang : Language := fun _ => True

theorem coneWitnessFamily_counts (n : Nat) :
    hCount (coneWitnessFamily n).gates = n ∧
    toffoliCount (coneWitnessFamily n).gates = n ∧
    postHToffoliCount (coneWitnessFamily n) = n := by
  have hH : ∀ {m : Nat} (a b : List (QGate m)), hCount (a ++ b) = hCount a + hCount b := by
    intro m a b; induction a with | nil => simp [hCount] | cons g r ih => cases g <;> simp [hCount, ih] <;> omega
  have hT : ∀ {m : Nat} (a b : List (QGate m)), toffoliCount (a ++ b) = toffoliCount a + toffoliCount b := by
    intro m a b; induction a with | nil => simp [toffoliCount] | cons g r ih => cases g <;> simp [toffoliCount, ih] <;> omega
  let a0 : Fin (n + 4) := ⟨0, by omega⟩
  let a1 : Fin (n + 4) := ⟨1, by omega⟩
  let a2 : Fin (n + 4) := ⟨2, by omega⟩
  let ha : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
  let hb : a1 ≠ a2 := by simp [a1, a2, Fin.ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · show hCount (repeatHT a0 a1 a2 ha hb n ++ [.x ⟨3, by omega⟩]) = n
    rw [hH, repeatHT_hCount]; rfl
  · show toffoliCount (repeatHT a0 a1 a2 ha hb n ++ [.x ⟨3, by omega⟩]) = n
    rw [hT, repeatHT_toffoliCount]; rfl
  · show toffoliCount (splitAtFirstH (repeatHT a0 a1 a2 ha hb n ++ [.x ⟨3, by omega⟩])).2 = n
    cases n with
    | zero => rfl
    | succ k =>
      simp only [repeatHT, List.cons_append, splitAtFirstH, toffoliCount]
      rw [hT, repeatHT_toffoliCount]; rfl

theorem pruneBackwardConeAux_repeatHT_disjoint {m : Nat} (a b c out : Fin m)
    (ha : a ≠ c) (hb : b ≠ c) (hao : a ≠ out) (hbo : b ≠ out) (hco : c ≠ out) (k : Nat) :
    pruneBackwardConeAux (repeatHT a b c ha hb k ++ [.x out]) (fun q => decide (q = out)) =
      ([.x out], fun q => decide (q = out)) := by
  induction k with
  | zero =>
    simp only [repeatHT, List.nil_append, pruneBackwardConeAux, gateTouchesLive, decide_true, ↓reduceIte]
    congr 1; funext q; simp [addTouched, gateTouches]
  | succ k ih =>
    simp only [repeatHT, List.cons_append, pruneBackwardConeAux, ih]
    have ha' : decide (a = out) = false := decide_eq_false hao
    have hb' : decide (b = out) = false := decide_eq_false hbo
    have hc' : decide (c = out) = false := decide_eq_false hco
    simp [gateTouchesLive, ha', hb', hc']

theorem pruneBackwardCone_coneWitnessFamily (n : Nat) :
    (pruneBackwardCone (coneWitnessFamily n)).gates = [.x ⟨3, by show 3 < n + 4; omega⟩] := by
  show (pruneBackwardConeAux (repeatHT (⟨0, by omega⟩ : Fin (n + 4)) ⟨1, by omega⟩ ⟨2, by omega⟩
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) n ++ [.x ⟨3, by omega⟩])
    (fun q => decide (q = ⟨3, by omega⟩))).1 = [.x ⟨3, by omega⟩]
  exact congrArg Prod.fst (pruneBackwardConeAux_repeatHT_disjoint
    (⟨0, by omega⟩ : Fin (n + 4)) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) n)

theorem coneWitnessFamily_decides : DecidesQuantum coneWitnessFamily coneWitnessLang := by
  intro x
  have hPr := pruneBackwardCone_accepts_iff (coneWitnessFamily x.length) (Bits.ofList x)
  constructor
  · intro _
    apply hPr.1.mp
    unfold runQuantum accepts acceptWeight
    rw [pruneBackwardCone_coneWitnessFamily]
    simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate, basisState,
      pruneBackwardCone, coneWitnessFamily]
    let s0 : Bits (x.length + 4) := (Bits.ofList x).padZeros 4
    let tgt : Bits (x.length + 4) := s0.flip ⟨3, by omega⟩
    have h0 : s0.get ⟨3, by omega⟩ = false := rfl
    have htgt : tgt.get ⟨3, by omega⟩ = true := by
      simp [tgt, Bits.flip, Bits.get_set_same, h0]
    have hsum : sumOver (x.length + 4) (fun bs =>
        if bs.get ⟨3, by omega⟩ = true then
          ((if bs.flip ⟨3, by omega⟩ = s0 then (1 : Int) else 0).natAbs) ^ 2
        else 0) = 1 := by
      have heq : sumOver (x.length + 4) (fun bs =>
          if bs.get ⟨3, by omega⟩ = true then
            ((if bs.flip ⟨3, by omega⟩ = s0 then (1 : Int) else 0).natAbs) ^ 2
          else 0) = sumOver (x.length + 4) (fun bs => if bs = tgt then 1 else 0) := by
        have hcongr : ∀ (k : Nat) (f g : Bits k → Nat), (∀ bs, f bs = g bs) → sumOver k f = sumOver k g := by
          intro k f g h; induction k with
          | zero => exact h .nil
          | succ k ih => simp only [sumOver]; rw [ih _ _ (fun bs => h (.cons false bs)), ih _ _ (fun bs => h (.cons true bs))]
        apply hcongr
        intro bs
        by_cases hbt : bs = tgt
        · subst hbt; simp [htgt, tgt, Bits.flip_flip]
        · have hne : bs.flip ⟨3, by omega⟩ ≠ s0 := by
            intro h; apply hbt
            calc bs = (bs.flip ⟨3, by omega⟩).flip ⟨3, by omega⟩ := (Bits.flip_flip bs _).symm
              _ = tgt := by rw [h]
          simp [hbt, hne]
      have hIte : ∀ (k : Nat) (t : Bits k), sumOver k (fun bs => if bs = t then 1 else 0) = 1 := by
        intro k; induction k with
        | zero => intro t; cases t; rfl
        | succ k ih =>
          intro t; cases t with
          | cons b rest =>
            simp only [sumOver]
            cases b
            · have hz : sumOver k (fun bs => if Bits.cons true bs = Bits.cons false rest then 1 else 0) = 0 := by
                have h0 : ∀ m, sumOver m (fun _ => 0) = 0 := fun m => by induction m with | zero => rfl | succ m ihm => simp [sumOver, ihm]
                have hc : ∀ m (f g : Bits m → Nat), (∀ bs, f bs = g bs) → sumOver m f = sumOver m g := fun m f g h => by
                  induction m with | zero => exact h .nil | succ m ihm => simp only [sumOver]; rw [ihm _ _ (fun bs => h (.cons false bs)), ihm _ _ (fun bs => h (.cons true bs))]
                rw [hc k _ (fun _ => 0) (fun bs => by simp), h0]
              have h1 : sumOver k (fun bs => if Bits.cons false bs = Bits.cons false rest then 1 else 0) =
                  sumOver k (fun bs => if bs = rest then 1 else 0) := by
                have hc : ∀ m (f g : Bits m → Nat), (∀ bs, f bs = g bs) → sumOver m f = sumOver m g := fun m f g h => by
                  induction m with | zero => exact h .nil | succ m ihm => simp only [sumOver]; rw [ihm _ _ (fun bs => h (.cons false bs)), ihm _ _ (fun bs => h (.cons true bs))]
                exact hc k _ _ (fun bs => by simp)
              rw [h1, hz, ih rest]
            · have hz : sumOver k (fun bs => if Bits.cons false bs = Bits.cons true rest then 1 else 0) = 0 := by
                have h0 : ∀ m, sumOver m (fun _ => 0) = 0 := fun m => by induction m with | zero => rfl | succ m ihm => simp [sumOver, ihm]
                have hc : ∀ m (f g : Bits m → Nat), (∀ bs, f bs = g bs) → sumOver m f = sumOver m g := fun m f g h => by
                  induction m with | zero => exact h .nil | succ m ihm => simp only [sumOver]; rw [ihm _ _ (fun bs => h (.cons false bs)), ihm _ _ (fun bs => h (.cons true bs))]
                rw [hc k _ (fun _ => 0) (fun bs => by simp), h0]
              have h1 : sumOver k (fun bs => if Bits.cons true bs = Bits.cons true rest then 1 else 0) =
                  sumOver k (fun bs => if bs = rest then 1 else 0) := by
                have hc : ∀ m (f g : Bits m → Nat), (∀ bs, f bs = g bs) → sumOver m f = sumOver m g := fun m f g h => by
                  induction m with | zero => exact h .nil | succ m ihm => simp only [sumOver]; rw [ihm _ _ (fun bs => h (.cons false bs)), ihm _ _ (fun bs => h (.cons true bs))]
                exact hc k _ _ (fun bs => by simp)
              rw [hz, h1, ih rest]
      rw [heq, hIte]
    change 3 * sumOver (x.length + 4) (fun bs =>
      if bs.get ⟨3, by omega⟩ = true then
        ((if bs.flip ⟨3, by omega⟩ = s0 then (1 : Int) else 0).natAbs) ^ 2
      else 0) ≥ 2 * 2 ^ 0
    rw [hsum]
    decide
  · intro h; exact False.elim (h trivial)

theorem coneWitnessFamily_anc_poly : PolyBounded (fun n => (coneWitnessFamily n).ancillas) :=
  ⟨4, 0, fun _ => by simp [coneWitnessFamily]⟩

theorem coneWitnessFamily_gates_poly : PolyBounded (fun n => (coneWitnessFamily n).gates.length) :=
  ⟨3, 1, fun n => by
    let a0 : Fin (n + 4) := ⟨0, by omega⟩
    let a1 : Fin (n + 4) := ⟨1, by omega⟩
    let a2 : Fin (n + 4) := ⟨2, by omega⟩
    have hrl := repeatHT_length a0 a1 a2 (by simp [a0, a2, Fin.ext_iff]) (by simp [a1, a2, Fin.ext_iff]) n
    show (repeatHT a0 a1 a2 (by simp [a0, a2, Fin.ext_iff]) (by simp [a1, a2, Fin.ext_iff]) n ++ [QGate.x ⟨3, by omega⟩]).length ≤ 3 * (n + 1) ^ 1
    rw [List.length_append, hrl, List.length_singleton, Nat.pow_one]; omega⟩

/-- Direct RM emitter for `coneWitnessFamily`. -/
def coneWitnessEmitter : Stmt NR :=
  let emitConst (v : Nat) : Stmt NR :=
    .seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))
  let emitPair : Stmt NR :=
    .seq (.emit .gH) (.seq (emitConst 0) (.seq (.emit .sep)
      (.seq (.emit .gToffoli) (.seq (emitConst 0) (.seq (.emit .sep)
        (.seq (emitConst 1) (.seq (.emit .sep)
          (.seq (emitConst 2) (.emit .sep)))))))))
  .seq (emitConst 4) (.seq (.emit .sep) (.seq (emitConst 3) (.seq (.emit .sep)
    (.seq (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) emitPair))
      (.seq (.emit .gX) (.seq (emitConst 3) (.emit .sep)))))))

theorem coneWitnessFamily_pUniform : PUniformQuantum coneWitnessFamily := by
  have hEmitConst : ∀ (v : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 → v ≤ 4 →
      Runs ([] : List OutSym) (.seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))) ρ p ρ p
        (cb 10 300 2) (encodeNat v) := by
    intro v ρ p hc h0 hv
    have s1 := setE_spec (w := []) 10 rCTmp (by decide) (.const v)
      ⟨fun _ h => by simp [Ex.regs] at h, by simp [Ex.need]⟩ ρ p hc
      (by simp [Ex.AllLe]; omega) (by omega)
    have s2 := emitN_clean (w := []) 10 rCTmp (by decide) (setR ρ rCTmp v) p
      (hc.setR rCTmp (by decide) v) (by simp [setR]; omega)
    simp only [setR_same] at s2
    have s3 := clear_spec (w := []) rCTmp (setR ρ rCTmp v) p
    rw [setR_same, setR_setR, setR_of_eq ρ rCTmp 0 h0] at s3
    refine ((s1.seq (s2.seq s3)).mono ?_).out (by simp)
    have hlit : cb 10 ((Ex.const (k := NR) v).cc + 20) (max (Ex.const (k := NR) v).dd 1) ≤ cb 10 30 2 := by
      simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
    have hemit : cb 10 104 1 ≤ cb 10 104 2 := cb_d (by omega)
    unfold cb at hlit hemit ⊢; omega
  let emitConst (v : Nat) : Stmt NR := .seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))
  let emitPair : Stmt NR :=
    .seq (.emit .gH) (.seq (emitConst 0) (.seq (.emit .sep)
      (.seq (.emit .gToffoli) (.seq (emitConst 0) (.seq (.emit .sep)
        (.seq (emitConst 1) (.seq (.emit .sep)
          (.seq (emitConst 2) (.emit .sep)))))))))
  have hPair : ∀ (n : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 →
      Runs ([] : List OutSym) emitPair ρ p ρ p (cb 10 1500 2)
        (encodeQuantumGate (.h ⟨0, by omega⟩ : QGate (n + 4)) ++
         encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 4))) := by
    intro n ρ p hc h0
    have r1 : Runs (k := NR) [] (.emit .gH) ρ p ρ p 1 [.gH] := Runs.emit .gH ρ p
    have r2 := hEmitConst 0 ρ p hc h0 (by omega)
    have r3 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have r4 : Runs (k := NR) [] (.emit .gToffoli) ρ p ρ p 1 [.gToffoli] := Runs.emit .gToffoli ρ p
    have r5 := hEmitConst 0 ρ p hc h0 (by omega)
    have r6 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have r7 := hEmitConst 1 ρ p hc h0 (by omega)
    have r8 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have r9 := hEmitConst 2 ρ p hc h0 (by omega)
    have r10 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have hall := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq r10))))))))
    refine (hall.mono (by unfold cb; decide)).out ?_
    simp [encodeQuantumGate, List.append_assoc]
  have hLoop : ∀ (n k : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 → ρ (0 : Rg) = k →
      Runs ([] : List OutSym) (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) emitPair)) ρ p (setR ρ (0 : Rg) 0) p
        (k * (cb 10 1500 2 + 10) + 2)
        (encodeQuantumGates (repeatHT ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) k : List (QGate (n + 4)))) := by
    intro n k
    induction k with
    | zero =>
      intro ρ p _ _ h0
      rw [setR_of_eq ρ (0 : Rg) 0 h0]
      exact ⟨2, by omega, .whileZ h0⟩
    | succ k ih =>
      intro ρ p hc htmp hk
      have rDec := Runs.dec (w := []) (0 : Rg) ρ p
      have hDecEq : setR ρ (0 : Rg) (ρ (0 : Rg) - 1) = setR ρ (0 : Rg) k := by rw [hk]; rfl
      rw [hDecEq] at rDec
      have rP := hPair n (setR ρ (0 : Rg) k) p (hc.setR (0 : Rg) (by decide) k)
        (by rw [setR_other _ _ (by decide)]; exact htmp)
      have rBody := rDec.seq rP
      have rRest := ih (setR ρ (0 : Rg) k) p (hc.setR (0 : Rg) (by decide) k)
        (by rw [setR_other _ _ (by decide)]; exact htmp) (by simp [setR])
      rw [setR_setR] at rRest
      obtain ⟨cb', hcb', heb'⟩ := rBody
      obtain ⟨cr', hcr', her'⟩ := rRest
      refine ⟨cb' + cr' + 4, ?_, ?_⟩
      · have hmul : (k + 1) * (cb 10 1500 2 + 10) = k * (cb 10 1500 2 + 10) + (cb 10 1500 2 + 10) := Nat.succ_mul ..
        omega
      · have houtEq : ([] ++ (encodeQuantumGate (.h ⟨0, by omega⟩ : QGate (n + 4)) ++
            encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 4)))) ++
            encodeQuantumGates (repeatHT ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) k : List (QGate (n + 4))) =
            encodeQuantumGates (repeatHT ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (k + 1) : List (QGate (n + 4))) := by
          simp [repeatHT, encodeQuantumGates, List.append_assoc]
        rw [← houtEq]
        exact .whileS (by omega) heb' her'
  unfold PUniformQuantum
  refine polyTime_compose polyTimeComputable_nil coneWitnessEmitter
    (fun n => encodeQuantumCircuit (coneWitnessFamily n))
    (fun n => (n + 1) * (cb 10 2000 2 + 100))
    (PolyBounded.mono (fun n => by rw [Nat.pow_one, Nat.mul_comm]; exact Nat.le_refl _)
      (PolyBounded.scale (cb 10 2000 2 + 100) (PolyBounded.succ_pow 1))) ?_
  intro n
  have hc0 : Clean (regs0 NR n) := regs0_clean n
  have htmp0 : regs0 NR n rCTmp = 0 := regs0_ne_zero n rCTmp (by decide)
  have r1 := hEmitConst 4 (regs0 NR n) 0 hc0 htmp0 (by omega)
  have r2 : Runs (k := NR) [] (.emit .sep) (regs0 NR n) 0 (regs0 NR n) 0 1 [.sep] := Runs.emit .sep _ _
  have r3 := hEmitConst 3 (regs0 NR n) 0 hc0 htmp0 (by omega)
  have r4 : Runs (k := NR) [] (.emit .sep) (regs0 NR n) 0 (regs0 NR n) 0 1 [.sep] := Runs.emit .sep _ _
  have r5 := hLoop n n (regs0 NR n) 0 hc0 htmp0 (by simp [regs0])
  have r6 : Runs (k := NR) [] (.emit .gX) (setR (regs0 NR n) (0 : Rg) 0) 0 (setR (regs0 NR n) (0 : Rg) 0) 0 1 [.gX] := Runs.emit .gX _ _
  have r7 := hEmitConst 3 (setR (regs0 NR n) (0 : Rg) 0) 0
    (hc0.setR (0 : Rg) (by decide) 0) (by rw [setR_other _ _ (by decide)]; exact htmp0) (by omega)
  have r8 : Runs (k := NR) [] (.emit .sep) (setR (regs0 NR n) (0 : Rg) 0) 0 (setR (regs0 NR n) (0 : Rg) 0) 0 1 [.sep] := Runs.emit .sep _ _
  have hall := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq r8))))))
  obtain ⟨ct, hct, het⟩ := hall
  refine ⟨setR (regs0 NR n) (0 : Rg) 0, 0, ct, ?_, ?_⟩
  · have hmul : (n + 1) * (cb 10 2000 2 + 100) = n * (cb 10 2000 2 + 100) + (cb 10 2000 2 + 100) := Nat.succ_mul ..
    have hle : n * (cb 10 1500 2 + 10) ≤ n * (cb 10 2000 2 + 100) := Nat.mul_le_mul_left n (by unfold cb; decide)
    unfold cb at hct hmul hle ⊢; omega
  · have hout : encodeNat 4 ++ ([.sep] ++ (encodeNat 3 ++ ([.sep] ++
        (encodeQuantumGates (repeatHT ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) n : List (QGate (n + 4))) ++
        ([.gX] ++ (encodeNat 3 ++ [.sep])))))) =
        encodeQuantumCircuit (coneWitnessFamily n) := by
      simp [coneWitnessFamily, encodeQuantumCircuit, encodeHeader, encodeQuantumGates_append,
        encodeQuantumGates, encodeQuantumGate, List.append_assoc]
    rwa [hout] at het

/-- **HEADLINE STRICT-SEPARATION THEOREM (PROVED).**
    `coneWitnessFamily` is a P-uniform, poly-size deciding family that violates ALL THREE
    of `LogHadamard`, `LogToffoli`, and `SplitLogToffoli`, yet its exact backward
    light-cone pruned form satisfies BOTH `SplitLogToffoli` AND `LogHadamard` (putting
    `coneWitnessLang ∈ UniformP` via `coneSplitLogToffoli_in_uniformP`). -/
theorem coneWitnessFamily_strict_separation :
    PUniformQuantum coneWitnessFamily ∧
    ¬ LogHadamard coneWitnessFamily ∧
    ¬ LogToffoli coneWitnessFamily ∧
    ¬ SplitLogToffoli coneWitnessFamily ∧
    SplitLogToffoli (fun n => pruneBackwardCone (coneWitnessFamily n)) ∧
    LogHadamard (fun n => pruneBackwardCone (coneWitnessFamily n)) ∧
    UniformP coneWitnessLang := by
  have hNoLog : ∀ (g : Nat → Nat), (∀ n, g n = n) → ¬ ∃ c d, ∀ n, g n ≤ c * Nat.log2 n + d := by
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
    have hspec2 := hbd (2 ^ (c + d + 12))
    rw [hg, Nat.log2_two_pow] at hspec2
    have hbd3 : c * (c + d + 12) + d ≤ (c + d + 8) * (c + d + 8) := by
      have h1 : c * (c + d + 12) = c * (c + d + 8) + c * 4 := Nat.mul_add c (c + d + 8) 4
      have h2 : (c + 5) * (c + d + 8) = c * (c + d + 8) + 5 * (c + d + 8) := Nat.add_mul c 5 (c + d + 8)
      have h3 : (c + 5) * (c + d + 8) ≤ (c + d + 8) * (c + d + 8) := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hSplitPruned : SplitLogToffoli (fun n => pruneBackwardCone (coneWitnessFamily n)) :=
    ⟨0, 0, fun n => by
      unfold postHToffoliCount
      rw [pruneBackwardCone_coneWitnessFamily]
      simp [splitAtFirstH, toffoliCount]⟩
  have hLogHPruned : LogHadamard (fun n => pruneBackwardCone (coneWitnessFamily n)) :=
    ⟨0, 0, fun n => by
      rw [pruneBackwardCone_coneWitnessFamily]
      simp [hCount]⟩
  refine ⟨coneWitnessFamily_pUniform,
    hNoLog _ (fun n => (coneWitnessFamily_counts n).1),
    hNoLog _ (fun n => (coneWitnessFamily_counts n).2.1),
    hNoLog _ (fun n => (coneWitnessFamily_counts n).2.2),
    hSplitPruned,
    hLogHPruned,
    coneSplitLogToffoli_in_uniformP coneWitnessFamily_pUniform
      coneWitnessFamily_anc_poly coneWitnessFamily_gates_poly
      coneWitnessFamily_decides hSplitPruned⟩

/-! ## 5. Tightest Irreducible Residual Seam Equivalences -/

/-- **EXACT TWO-FACTOR DECOMPOSITION OF `InterleavedInterferenceCompressionOpen` (PROVED).**
    Closing `InterleavedInterferenceCompressionOpen` is equivalent to closing BOTH
    classical derandomization (`P = BPP`) AND quantum de-interference (`BQP = BPP`). -/
theorem interleavedInterference_iff_derand_and_deinterfere :
    InterleavedInterferenceCompressionOpen ↔ DerandomizationOpen ∧ DeinterferenceOpen :=
  interleavedInterferenceCompression_iff_P_eq_BQP.trans P_eq_BQP_iff_derand_and_deinterfere

/-- **TIGHTEST IRREDUCIBLE RESIDUAL SEAM (`NormalizedConeHCoreCompressionOpen`).**
    Restricts the open compression problem strictly to P-uniform, poly-size quantum circuit
    families whose `normalizeConeH := pruneBackwardCone ∘ reduceH` normal form STILL fails
    both `SplitLogToffoli` (super-logarithmic post-Hadamard Toffolis in the live cone)
    AND `LogHadamard` (super-logarithmic Hadamards in the live cone). -/
def NormalizedConeHCoreCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ SplitLogToffoli (fun n => normalizeConeH (f n)) →
    ¬ LogHadamard (fun n => normalizeConeH (f n)) →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeHCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen`. -/
theorem normalizedConeHCoreCompression_iff_interleavedInterference :
    NormalizedConeHCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec
    by_cases hSplit : SplitLogToffoli (fun n => normalizeConeH (f n))
    · exact ⟨fun n => normalizeConeH (f n),
        normalizeConeH_pUniform f hunif hanc hsz,
        hanc,
        PolyBounded.mono (fun n => normalizeConeH_gates_le (f n)) hsz,
        normalizeConeH_decides hdec,
        hSplit⟩
    · by_cases hLogH : LogHadamard (fun n => normalizeConeH (f n))
      · have hP : UniformP L :=
          normalizeConeH_logH_in_uniformP hunif hanc hsz hdec hLogH
        obtain ⟨fc, hUc, hAncc, hSzc, hDecc⟩ := hP
        refine ⟨compileFamily fc, pUniform_compile fc hUc, hAncc,
          PolyBounded.mono (fun n => by
            show (compileGates (fc n).gates).length ≤ 2 * (fc n).gates.length
            rw [compileGates_length]; exact Nat.le_refl _)
            (PolyBounded.scale 2 hSzc),
          ?_,
          splitLogToffoli_of_hFree (fun n => compileGates_hCount (fc n).gates)⟩
        intro x
        have hd := hDecc x
        have hw := acceptWeight_compile (fc x.length) (Bits.ofList x)
        have hh := hadamards_compile (fc x.length) (Bits.ofList x)
        constructor
        · intro hL
          have hev : evalClassical (fc x.length) (Bits.ofList x) = true := hd.mp hL
          show accepts (runQuantum (compileCircuit (fc x.length)) (Bits.ofList x)) (compileCircuit (fc x.length)).output
          unfold accepts; rw [hw, hh, hev]; decide
        · intro hnL
          have hev : evalClassical (fc x.length) (Bits.ofList x) = false := by
            cases h : evalClassical (fc x.length) (Bits.ofList x)
            · rfl
            · exact False.elim (hnL (hd.mpr h))
          show rejects (runQuantum (compileCircuit (fc x.length)) (Bits.ofList x)) (compileCircuit (fc x.length)).output
          unfold rejects; rw [hw, hh, hev]; decide
      · exact hCore L f hunif hanc hsz hdec hSplit hLogH
  · intro hInt L f hunif hanc hsz hdec _ _
    exact hInt L f hunif hanc hsz hdec

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeHCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem normalizedConeHCoreCompression_iff_P_eq_BQP :
    NormalizedConeHCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  normalizedConeHCoreCompression_iff_interleavedInterference.trans
    interleavedInterferenceCompression_iff_P_eq_BQP

/-- **FEYNMAN PATH-SUM GAP SEAM (`FeynmanPathSumGapInUniformPOpen`).**
    Every P-uniform, poly-size quantum circuit family with a promised `[1/3, 2/3]` gap on
    its exact `±1` integer Feynman path-sum weight `feynmanAcceptWeight` is decidable in
    `UniformP`. -/
def FeynmanPathSumGapInUniformPOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    (∀ x : List Bool,
      (L x → 3 * feynmanAcceptWeight (f x.length) (Bits.ofList x) ≥ 2 * 2 ^ hCount (f x.length).gates) ∧
      (¬ L x → 3 * feynmanAcceptWeight (f x.length) (Bits.ofList x) ≤ 2 ^ hCount (f x.length).gates)) →
    UniformP L

/-- **EXACT BICONDITIONAL (PROVED).**
    `FeynmanPathSumGapInUniformPOpen ↔ P_eq_BQP_uniform`. -/
theorem feynmanPathSumGap_iff_P_eq_BQP :
    FeynmanPathSumGapInUniformPOpen ↔ P_eq_BQP_uniform := by
  constructor
  · intro hFeyn
    show UniformP = UniformBQP
    funext L
    apply propext
    constructor
    · exact uniform_p_subset_bqp L
    · rintro ⟨f, hunif, hanc, hsz, hdec⟩
      refine hFeyn L f hunif hanc hsz (fun x => ?_)
      have hx := hdec x
      exact ⟨fun hL => (accepts_iff_feynman (f x.length) (Bits.ofList x)).mp (hx.1 hL),
             fun hnL => (rejects_iff_feynman (f x.length) (Bits.ofList x)).mp (hx.2 hnL)⟩
  · intro hEq L f hunif hanc hsz hgap
    have hB : UniformBQP L := by
      refine ⟨f, hunif, hanc, hsz, fun x => ?_⟩
      have hx := hgap x
      exact ⟨fun hL => (accepts_iff_feynman (f x.length) (Bits.ofList x)).mpr (hx.1 hL),
             fun hnL => (rejects_iff_feynman (f x.length) (Bits.ofList x)).mpr (hx.2 hnL)⟩
    have h : UniformP = UniformBQP := hEq
    rw [h]; exact hB

end FinalInterferenceAttack
end PvsBQP
