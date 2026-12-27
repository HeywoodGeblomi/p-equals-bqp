import HeisenbergCore
import SymSubspaceUniform

/-!
# P-Uniform Heisenberg-Picture Sparse Pauli Propagation (`HeisenbergUniform`)

This module lifts the exact sparse backward Pauli propagation theory from `HeisenbergCore` to full
**P-uniform (`UniformP`)** classical simulation, constructs a **strict quadruple-separation
witness** defeating `StabRank`, `Cutwidth`, `Matchgate`, and `SymSubspace` simultaneously,
and establishes the tightened irreducible open residual `HeisenbergCoreCompressionOpen`.
-/

namespace PvsBQP
namespace HeisenbergUniform

open PvsBQP
open PvsBQP.HeisenbergCore
open PvsBQP.SymSubspaceCore
open PvsBQP.SymSubspaceUniform
open PvsBQP.MatchgateCore
open PvsBQP.MatchgateUniform
open PvsBQP.CutwidthCore
open PvsBQP.CutwidthUniform
open PvsBQP.StabRankCore
open PvsBQP.StabRankUniform
open PvsBQP.TableauToffoliCore
open PvsBQP.TableauToffoliUniform
open PvsBQP.LogToffoliUniform
open PvsBQP.CliffordUniform
open PvsBQP.SparseHadamardAttack
open PvsBQP.InterferenceAttack
open PvsBQP.FinalInterferenceAttack
open RM BitArrayRM

/-! ## 1. `LogHeisenbergSplit` & Oblivious Classical Compiler `compileHeisenberg` -/

/-- A quantum circuit family has `O(log n)` active (non-commuting) Heisenberg Toffoli splits
    along the backward Pauli propagation of `Z_{c.output}`. -/
def LogHeisenbergSplit (f : QuantumFamily) : Prop :=
  ∃ a b : Nat, ∀ n, heisenbergActiveSplits (f n) ≤ a * Nat.log2 n + b

/-- Oblivious classical Boolean circuit compiler via Heisenberg commuting-Toffoli pruning
    followed by `compileLogToffoli`. -/
def compileHeisenberg {n : Nat} (c : QuantumCircuit n) : ClassicalCircuit n :=
  LogToffoliUniform.compileLogToffoli (heisenbergPrune c)

/-- **EXACT CORRECTNESS (UNCONDITIONAL).**
    `compileHeisenberg c` accepts `x` iff `runQuantum c x` accepts on `c.output`. -/
theorem compileHeisenberg_correct {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    evalClassical (compileHeisenberg c) x = true ↔ accepts (runQuantum c x) c.output := by
  unfold compileHeisenberg
  rw [LogToffoliUniform.compileLogToffoli_correct, heisenbergPrune_accepts_iff]

/-- **POLYNOMIAL SIZE (PROVED).**
    For every polynomial-size `LogHeisenbergSplit` family, `compileHeisenberg` produces a
    polynomial-size oblivious classical circuit family. -/
theorem compileHeisenberg_size_poly (f : QuantumFamily)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hHeis : LogHeisenbergSplit f) :
    PolyBounded (fun n => (compileHeisenberg (f n)).ancillas) ∧
    PolyBounded (fun n => (compileHeisenberg (f n)).gates.length) := by
  have hLogT : LogToffoli (fun n => heisenbergPrune (f n)) := by
    obtain ⟨a, b, hab⟩ := hHeis
    refine ⟨a, b, fun n => ?_⟩
    rw [heisenbergPrune_toffoliCount]
    exact hab n
  exact LogToffoliUniform.compileLogToffoli_size_poly
    (fun n => heisenbergPrune (f n))
    hAnc
    (PolyBounded.mono (fun n => heisenbergPrune_gates_le (f n)) hGates)
    hLogT

/-! ## 2. P-Uniform `BitArrayRM` Emitter for `heisenbergPrune` -/

section HeisenbergEmitter

abbrev rHM       : Rg := 1
abbrev rHStride  : Rg := 2
abbrev rHBase    : Rg := 3
abbrev rHFree    : Rg := 4
abbrev rHCount   : Rg := 5
abbrev rHRem     : Rg := 6
abbrev rHJ       : Rg := 7
abbrev rHLoop    : Rg := 8
abbrev rHSrc     : Rg := 9
abbrev rHDst     : Rg := 10
abbrev rHI       : Rg := 11
abbrev rHWire    : Rg := 12
abbrev rHAct     : Rg := 13
abbrev rHNewBase : Rg := 14
abbrev rHNewCnt  : Rg := 15
abbrev rHP1      : Rg := 16
abbrev rHP2      : Rg := 17
abbrev rHP3      : Rg := 18
abbrev rHKndTmp  : Rg := 40
abbrev rHEmitRem : Rg := 41

/-- Backward action recorded in Array `0` at `(2 * j, 2 * j + 1)` for gate `j`. -/
inductive HAct where
  | keep    -- (false, false)
  | drop    -- (true, false)
  | toCnotA -- (false, true)
  deriving DecidableEq, Repr

def HAct.b0 : HAct → Bool
  | .drop => true
  | _ => false

def HAct.b1 : HAct → Bool
  | .toCnotA => true
  | _ => false

/-- Array `0` backward-pass invariant after processing gates `j, j+1, ..., L-1`. -/
def BackLogInv (L j : Nat) (act : Nat → HAct) (A : Arrs) : Prop :=
  (∀ k, j ≤ k → k < L → A 0 (2 * k) = (act k).b0 ∧ A 0 (2 * k + 1) = (act k).b1) ∧
  (∀ idx, idx < 2 * j → A 0 idx = false) ∧
  (∀ idx, 2 * L ≤ idx → A 0 idx = false)

def updHAct (act : Nat → HAct) (j : Nat) (v : HAct) : Nat → HAct :=
  fun k => if k = j then v else act k

private theorem backLogInv_init (L : Nat) : BackLogInv L L (fun _ => .keep) arrs0 :=
  ⟨fun _ hj hlt => by omega,
   fun _ _ => rfl, fun _ _ => rfl⟩

private theorem backLogInv_setArr1 {L j : Nat} {act : Nat → HAct} {A : Arrs}
    (h : BackLogInv L j act A) (idx : Nat) :
    BackLogInv L j act (setArr A 1 idx) :=
  ⟨fun k h1 h2 => by
    simp only [setArr, show (0 : Fin 2) ≠ 1 from by decide, false_and, ↓reduceIte]
    exact h.1 k h1 h2,
   fun i hi => by
    simp only [setArr, show (0 : Fin 2) ≠ 1 from by decide, false_and, ↓reduceIte]
    exact h.2.1 i hi,
   fun i hi => by
    simp only [setArr, show (0 : Fin 2) ≠ 1 from by decide, false_and, ↓reduceIte]
    exact h.2.2 i hi⟩

private theorem backLogInv_setArr1If {L j : Nat} {act : Nat → HAct} {A : Arrs}
    (h : BackLogInv L j act A) (idx : Nat) (b : Bool) :
    BackLogInv L j act (setArr1If A idx b) := by
  cases b
  · exact h
  · exact backLogInv_setArr1 h idx

private theorem backLogInv_keep {L j : Nat} {act : Nat → HAct} {A : Arrs}
    (hj : j < L) (h : BackLogInv L (j + 1) act A) :
    BackLogInv L j (updHAct act j .keep) A := by
  refine ⟨fun k h1 h2 => ?_, fun idx hi => h.2.1 idx (by omega), h.2.2⟩
  by_cases hkj : k = j
  · subst hkj
    simp only [updHAct, ↓reduceIte, HAct.b0, HAct.b1]
    exact ⟨h.2.1 (2 * k) (by omega), h.2.1 (2 * k + 1) (by omega)⟩
  · simp only [updHAct, hkj, ↓reduceIte]
    exact h.1 k (by omega) h2

private theorem backLogInv_drop {L j : Nat} {act : Nat → HAct} {A : Arrs}
    (hj : j < L) (h : BackLogInv L (j + 1) act A) :
    BackLogInv L j (updHAct act j .drop) (setArr A 0 (2 * j)) := by
  refine ⟨fun k h1 h2 => ?_, fun idx hi => ?_, fun idx hi => ?_⟩
  · by_cases hkj : k = j
    · subst hkj
      simp only [updHAct, ↓reduceIte, HAct.b0, HAct.b1, setArr, true_and]
      have hne : 2 * k + 1 ≠ 2 * k := by omega
      simp only [hne, ↓reduceIte]
      exact h.2.1 (2 * k + 1) (by omega)
    · simp only [updHAct, hkj, ↓reduceIte, setArr, true_and]
      have hne1 : 2 * k ≠ 2 * j := by omega
      have hne2 : 2 * k + 1 ≠ 2 * j := by omega
      simp only [hne1, hne2, ↓reduceIte]
      exact h.1 k (by omega) h2
  · simp only [setArr, true_and]
    have hne : idx ≠ 2 * j := by omega
    simp only [hne, ↓reduceIte]
    exact h.2.1 idx (by omega)
  · simp only [setArr, true_and]
    have hne : idx ≠ 2 * j := by omega
    simp only [hne, ↓reduceIte]
    exact h.2.2 idx hi

private theorem backLogInv_toCnotA {L j : Nat} {act : Nat → HAct} {A : Arrs}
    (hj : j < L) (h : BackLogInv L (j + 1) act A) :
    BackLogInv L j (updHAct act j .toCnotA) (setArr A 0 (2 * j + 1)) := by
  refine ⟨fun k h1 h2 => ?_, fun idx hi => ?_, fun idx hi => ?_⟩
  · by_cases hkj : k = j
    · subst hkj
      simp only [updHAct, ↓reduceIte, HAct.b0, HAct.b1, setArr, true_and]
      have hne : 2 * k ≠ 2 * k + 1 := by omega
      simp only [hne, ↓reduceIte]
      exact ⟨h.2.1 (2 * k) (by omega), trivial⟩
    · simp only [updHAct, hkj, ↓reduceIte, setArr, true_and]
      have hne1 : 2 * k ≠ 2 * j + 1 := by omega
      have hne2 : 2 * k + 1 ≠ 2 * j + 1 := by omega
      simp only [hne1, hne2, ↓reduceIte]
      exact h.1 k (by omega) h2
  · simp only [setArr, true_and]
    have hne : idx ≠ 2 * j + 1 := by omega
    simp only [hne, ↓reduceIte]
    exact h.2.1 idx (by omega)
  · simp only [setArr, true_and]
    have hne : idx ≠ 2 * j + 1 := by omega
    simp only [hne, ↓reduceIte]
    exact h.2.2 idx hi

/-- Reconstruct the pruned suffix from `gs.drop j` using `act`. -/
def prunedOfAct {m : Nat} (gs : List (QGate m)) (act : Nat → HAct) (j : Nat) : List (QGate m) :=
  (List.range (gs.length - j)).flatMap fun d =>
    let k := j + d
    match gs[k]? with
    | none => []
    | some g =>
      match act k, g with
      | .drop, _ => []
      | .toCnotA, .toffoli a _ t ha _ => [.cnot a t ha]
      | _, g => [g]

private theorem prunedOfAct_self {m : Nat} (gs : List (QGate m)) (act : Nat → HAct) :
    prunedOfAct gs act gs.length = [] := by
  simp [prunedOfAct]

private theorem prunedOfAct_upd_lt {m : Nat} (gs : List (QGate m)) (act : Nat → HAct)
    (j : Nat) (v : HAct) :
    prunedOfAct gs (updHAct act j v) (j + 1) = prunedOfAct gs act (j + 1) := by
  unfold prunedOfAct
  congr 1
  funext d
  have hne : j + 1 + d ≠ j := by omega
  simp [updHAct, hne]

private theorem prunedOfAct_step {m : Nat} (gs : List (QGate m)) (act : Nat → HAct)
    (j : Nat) (hj : j < gs.length) :
    prunedOfAct gs act j =
      (match act j, gs[j]'hj with
       | .drop, _ => []
       | .toCnotA, .toffoli a _ t ha _ => [.cnot a t ha]
       | _, g => [g]) ++ prunedOfAct gs act (j + 1) := by
  unfold prunedOfAct
  have hsub : gs.length - j = (gs.length - (j + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [Nat.add_zero, List.getElem?_eq_getElem hj]
  congr 1
  congr 1
  funext d
  have heq : j + (d + 1) = j + 1 + d := by omega
  rw [heq]

/-- Single `PauliMask m` stored in Array `1` at `[off .. off + 2 * m)`. -/
def MaskAt (m off : Nat) (mk : PauliMask m) (A : Arrs) : Prop :=
  ∀ i : Fin m, A 1 (off + i.val) = mk.x i ∧ A 1 (off + m + i.val) = mk.z i

/-- A list `ms` of `PauliMask m` stored contiguously in Array `1` starting at `base`. -/
def MaskListAt (m base : Nat) (ms : List (PauliMask m)) (A : Arrs) : Prop :=
  ∀ (idx : Nat) (h : idx < ms.length), MaskAt m (base + idx * (2 * m)) (ms[idx]'h) A

private theorem maskAt_setArr0 {m off : Nat} {mk : PauliMask m} {A : Arrs}
    (h : MaskAt m off mk A) (idx : Nat) :
    MaskAt m off mk (setArr A 0 idx) := by
  intro i
  simp only [setArr, show (1 : Fin 2) ≠ 0 from by decide, false_and, ↓reduceIte]
  exact h i

private theorem maskListAt_setArr0 {m base : Nat} {ms : List (PauliMask m)} {A : Arrs}
    (h : MaskListAt m base ms A) (idx : Nat) :
    MaskListAt m base ms (setArr A 0 idx) :=
  fun k hk => maskAt_setArr0 (h k hk) idx

private theorem maskAt_setArr1If_ge {m off idx : Nat} {mk : PauliMask m} {A : Arrs}
    (h : MaskAt m off mk A) (hge : off + 2 * m ≤ idx) (b : Bool) :
    MaskAt m off mk (setArr1If A idx b) := by
  intro i
  have h1 : off + i.val ≠ idx := by omega
  have h2 : off + m + i.val ≠ idx := by omega
  rw [setArr1If_get_ne h1, setArr1If_get_ne h2]
  exact h i

private theorem maskListAt_setArr1If_ge {m base idx : Nat} {ms : List (PauliMask m)} {A : Arrs}
    (h : MaskListAt m base ms A) (hge : base + ms.length * (2 * m) ≤ idx) (b : Bool) :
    MaskListAt m base ms (setArr1If A idx b) := by
  intro k hk
  apply maskAt_setArr1If_ge (h k hk) _ b
  have hmul : (k + 1) * (2 * m) ≤ ms.length * (2 * m) := Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at hmul
  omega

/-- Write `!A 1 (ρ rSrc)` into fresh bit `A 1 (ρ rDst)`. -/
def flipBit1 (rSrc rDst : Rg) : ArrStmt NR :=
  .ifBit 1 rSrc (.base .skip) (.setBit 1 rDst)

private theorem flipBit1_spec {w : List OutSym} (rSrc rDst : Rg) (ρ : Regs NR) (p : Nat) (A : Arrs) :
    ArrRuns w (flipBit1 rSrc rDst) ρ p A ρ p
      (setArr1If A (ρ rDst) (!A 1 (ρ rSrc)))
      (2 * ρ rSrc + 2 * ρ rDst + 10) [] := by
  unfold flipBit1
  cases hb : A 1 (ρ rSrc) with
  | true =>
    refine ⟨2 * ρ rSrc + 3 + 0, by omega, ?_⟩
    simpa [setArr1If, hb] using ArrExec.ifBitT hb (ArrExec.base (Exec.skip (w := w) ρ p))
  | false =>
    refine ⟨2 * ρ rSrc + 3 + ((2 * ρ rDst + 3) + 1), by omega, ?_⟩
    simpa [setArr1If, hb] using ArrExec.ifBitF hb (ArrExec.setBit (w := w) (arr := 1) (r := rDst))

def flipOrCopy1 (flip : Bool) (rSrc rDst : Rg) : ArrStmt NR :=
  if flip then flipBit1 rSrc rDst else copyBit1 rSrc rDst

private theorem flipOrCopy1_spec {w : List OutSym} (flip : Bool) (rSrc rDst : Rg)
    (ρ : Regs NR) (p : Nat) (A : Arrs) :
    ArrRuns w (flipOrCopy1 flip rSrc rDst) ρ p A ρ p
      (setArr1If A (ρ rDst) (xor (A 1 (ρ rSrc)) flip))
      (2 * ρ rSrc + 2 * ρ rDst + 10) [] := by
  cases flip with
  | false =>
    simpa [flipOrCopy1, Bool.xor_false] using copyBit1_spec (w := w) rSrc rDst ρ p A
  | true =>
    simpa [flipOrCopy1, Bool.xor_true] using flipBit1_spec (w := w) rSrc rDst ρ p A

/-- Helper to run `setE` inside `ArrStmt` with `cb BF 600 2` cost. -/
private theorem setE_arr' {w : List OutSym} (BF : Nat) (r : Rg) (hr : r ∉ scratch)
    (e : Ex NR) (hg : Good e) (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hc : Clean ρ) (hle : e.AllLe ρ BF) (hrB : ρ r ≤ BF)
    (v : Nat) (hv : e.eval ρ = v) (hsm : e.cc ≤ 200 ∧ e.dd ≤ 2) :
    ArrRuns w (.base (setE r e)) ρ p A (setR ρ r v) p A (cb BF 600 2) [] := by
  have h1 := setE_spec (w := w) BF r hr e hg ρ p hc hle hrB
  rw [hv] at h1
  have hcc : cb BF (e.cc + 20) (max e.dd 1) ≤ cb BF 600 2 := by
    have ha := cb_c (B := BF) (d := max e.dd 1) (show e.cc + 20 ≤ 600 by omega)
    have hb := cb_d (B := BF) (c := 600) (show max e.dd 1 ≤ 2 by omega)
    exact Nat.le_trans ha hb
  exact ArrRuns.of_base A (h1.mono hcc)

/-- Compact uniform register bound invariant across the entire Heisenberg emitter. -/
def HBound (BF : Nat) (ρ : Regs NR) : Prop :=
  Clean ρ ∧
  ρ rFlagT = 0 ∧ ρ rFlagF = 0 ∧
  ρ rFL = 0 ∧ ρ rG1 = 0 ∧ ρ rG2 = 0 ∧ ρ rG3 = 0 ∧
  ρ rCPos = 0 ∧ ρ rCTmp = 0 ∧
  (∀ r : Rg, ρ r ≤ BF)

private theorem hBound_setR {BF : Nat} {ρ : Regs NR} (hb : HBound BF ρ)
    (r : Rg) (hr : r ∉ scratch) (v : Nat) (hv : v ≤ BF)
    (h0 : r ≠ rFlagT ∧ r ≠ rFlagF ∧ r ≠ rFL ∧ r ≠ rG1 ∧ r ≠ rG2 ∧ r ≠ rG3 ∧ r ≠ rCPos ∧ r ≠ rCTmp) :
    HBound BF (setR ρ r v) := by
  rcases hb with ⟨hCl, hFT, hFF, hFL, hG1, hG2, hG3, hPos, hTmp, hAll⟩
  refine ⟨fun s hs => by
      have hne : s ≠ r := fun h => by subst h; exact hr hs
      simp [setR, hne, hCl s hs],
    by simp [setR, h0.1.symm, hFT],
    by simp [setR, h0.2.1.symm, hFF],
    by simp [setR, h0.2.2.1.symm, hFL],
    by simp [setR, h0.2.2.2.1.symm, hG1],
    by simp [setR, h0.2.2.2.2.1.symm, hG2],
    by simp [setR, h0.2.2.2.2.2.1.symm, hG3],
    by simp [setR, h0.2.2.2.2.2.2.1.symm, hPos],
    by simp [setR, h0.2.2.2.2.2.2.2.symm, hTmp],
    fun s => by by_cases hs : s = r <;> simp [setR, hs, hv, hAll s]⟩

/-- Agreement of two register states outside a list `S`. -/
def HAgree (S : List Rg) (ρ1 ρ2 : Regs NR) : Prop :=
  ∀ r, r ∉ S → ρ1 r = ρ2 r

private theorem hAgree_refl (S : List Rg) (ρ : Regs NR) : HAgree S ρ ρ :=
  fun _ _ => rfl

private theorem hAgree_trans {S : List Rg} {ρ1 ρ2 ρ3 : Regs NR}
    (h1 : HAgree S ρ1 ρ2) (h2 : HAgree S ρ2 ρ3) : HAgree S ρ1 ρ3 :=
  fun r hr => (h1 r hr).trans (h2 r hr)

private theorem hAgree_mono {S1 S2 : List Rg} {ρ1 ρ2 : Regs NR}
    (hsub : ∀ r ∈ S1, r ∈ S2) (h : HAgree S1 ρ1 ρ2) : HAgree S2 ρ1 ρ2 :=
  fun r hr => h r (fun hm => hr (hsub r hm))

private theorem hAgree_setR {S : List Rg} {r : Rg} (hr : r ∈ S) (ρ : Regs NR) (v : Nat) :
    HAgree S ρ (setR ρ r v) :=
  fun s hs => by
    have hne : s ≠ r := fun h => hs (h ▸ hr)
    simp [setR, hne]

/-! ### 2.1 Single-Mask Copy Primitives (`CNOT`, `H`, `Delta`) -/

/-- Partial copy invariant for writing one mask `dstMk` at `dst` across wires `0 .. k - 1`. -/
def PartialMask (m dst k : Nat) (dstMk : PauliMask m) (A : Arrs) : Prop :=
  (∀ i : Fin m, i.val < k → A 1 (dst + i.val) = dstMk.x i ∧ A 1 (dst + m + i.val) = dstMk.z i) ∧
  (∀ i : Fin m, k ≤ i.val → A 1 (dst + i.val) = false ∧ A 1 (dst + m + i.val) = false)

private theorem partialMask_init {m dst : Nat} {dstMk : PauliMask m} {A : Arrs}
    (hFr : FreshFrom dst A) :
    PartialMask m dst 0 dstMk A :=
  ⟨fun _ hi => absurd hi (Nat.not_lt_zero _),
   fun i _ => ⟨hFr (dst + i.val) (by omega), hFr (dst + m + i.val) (by omega)⟩⟩

private theorem partialMask_step {m dst k : Nat} {dstMk : PauliMask m} {A : Arrs}
    (hk : k < m) (hpm : PartialMask m dst k dstMk A) :
    let A1 := setArr1If A (dst + k) (dstMk.x ⟨k, hk⟩)
    let A2 := setArr1If A1 (dst + m + k) (dstMk.z ⟨k, hk⟩)
    PartialMask m dst (k + 1) dstMk A2 := by
  intro A1 A2
  have h1x : A1 1 (dst + k) = dstMk.x ⟨k, hk⟩ :=
    setArr1If_get_self (hpm.2 ⟨k, hk⟩ (Nat.le_refl k)).1 _
  have h1z : A1 1 (dst + m + k) = false := by
    dsimp only [A1]
    rw [setArr1If_get_ne (by omega)]
    exact (hpm.2 ⟨k, hk⟩ (Nat.le_refl k)).2
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hik : i.val = k
    · have hi' : i = ⟨k, hk⟩ := Fin.ext hik
      subst hi'
      refine ⟨?_, setArr1If_get_self h1z _⟩
      dsimp only [A2]
      rw [setArr1If_get_ne (by omega)]
      exact h1x
    · have hlt : i.val < k := by omega
      have hne1 : dst + i.val ≠ dst + k := by omega
      have hne2 : dst + i.val ≠ dst + m + k := by omega
      have hne3 : dst + m + i.val ≠ dst + k := by omega
      have hne4 : dst + m + i.val ≠ dst + m + k := by omega
      dsimp only [A2, A1]
      refine ⟨?_, ?_⟩
      · rw [setArr1If_get_ne hne2, setArr1If_get_ne hne1]; exact (hpm.1 i hlt).1
      · rw [setArr1If_get_ne hne4, setArr1If_get_ne hne3]; exact (hpm.1 i hlt).2
  · have hne1 : dst + i.val ≠ dst + k := by omega
    have hne2 : dst + i.val ≠ dst + m + k := by omega
    have hne3 : dst + m + i.val ≠ dst + k := by omega
    have hne4 : dst + m + i.val ≠ dst + m + k := by omega
    dsimp only [A2, A1]
    refine ⟨?_, ?_⟩
    · rw [setArr1If_get_ne hne2, setArr1If_get_ne hne1]; exact (hpm.2 i (by omega)).1
    · rw [setArr1If_get_ne hne4, setArr1If_get_ne hne3]; exact (hpm.2 i (by omega)).2

private theorem partialMask_done {m dst : Nat} {dstMk : PauliMask m} {A : Arrs}
    (hpm : PartialMask m dst m dstMk A) :
    MaskAt m dst dstMk A :=
  fun i => hpm.1 i i.isLt

/-- Copy 1 mask from `rHSrc` to `rHDst` applying `CNOT(rCW1, rCWT)`. -/
def copyMaskCNOTWire : ArrStmt NR :=
  -- X-bit at wire rHI: if rHI = rCWT then x[t] ^ x[c] else x[i]
  .seq (.base (setE rHP1 (.add (.reg rHSrc) (.reg rHI))))
    (.seq (.base (setE rHP3 (.add (.reg rHDst) (.reg rHI))))
      (.seq (ifEqArr rHI rCWT
          (.seq (.base (setE rHP2 (.add (.reg rHSrc) (.reg rCW1)))) (xorBit1 rHP1 rHP2 rHP3))
          (copyBit1 rHP1 rHP3))
        -- Z-bit at wire rHI: if rHI = rCW1 then z[c] ^ z[t] else z[i]
        (.seq (.base (setE rHP1 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rHI))))
          (.seq (.base (setE rHP3 (.add (.add (.reg rHDst) (.reg rHM)) (.reg rHI))))
            (.seq (ifEqArr rHI rCW1
                (.seq (.base (setE rHP2 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rCWT)))) (xorBit1 rHP1 rHP2 rHP3))
                (copyBit1 rHP1 rHP3))
              (.base (.inc rHI)))))))

def copyMaskCNOT : ArrStmt NR :=
  .seq (.base (setE rHI (.const 0)))
    (.seq (.base (setE rHWire (.reg rHM)))
      (.whileDec rHWire copyMaskCNOTWire))

/-- Copy 1 mask from `rHSrc` to `rHDst` applying `H(rCWT)`. -/
def copyMaskHWire : ArrStmt NR :=
  -- X-bit at wire rHI: if rHI = rCWT then z[t] else x[i]
  .seq (.base (setE rHP3 (.add (.reg rHDst) (.reg rHI))))
    (.seq (ifEqArr rHI rCWT
        (.seq (.base (setE rHP1 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rHI)))) (copyBit1 rHP1 rHP3))
        (.seq (.base (setE rHP1 (.add (.reg rHSrc) (.reg rHI)))) (copyBit1 rHP1 rHP3)))
      -- Z-bit at wire rHI: if rHI = rCWT then x[t] else z[i]
      (.seq (.base (setE rHP3 (.add (.add (.reg rHDst) (.reg rHM)) (.reg rHI))))
        (.seq (ifEqArr rHI rCWT
            (.seq (.base (setE rHP1 (.add (.reg rHSrc) (.reg rHI)))) (copyBit1 rHP1 rHP3))
            (.seq (.base (setE rHP1 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rHI)))) (copyBit1 rHP1 rHP3)))
          (.base (.inc rHI)))))

def copyMaskH : ArrStmt NR :=
  .seq (.base (setE rHI (.const 0)))
    (.seq (.base (setE rHWire (.reg rHM)))
      (.whileDec rHWire copyMaskHWire))

/-- Copy 1 mask from `rHSrc` to `rHDst` applying `applyMaskDelta rCW1 rCW2 rCWT mk (dxt, dza, dzb)`. -/
def copyMaskDeltaWire (dxt dza dzb : Bool) : ArrStmt NR :=
  -- X-bit at wire rHI: if rHI = rCWT then x[i] ^ dxt else x[i]
  .seq (.base (setE rHP1 (.add (.reg rHSrc) (.reg rHI))))
    (.seq (.base (setE rHP3 (.add (.reg rHDst) (.reg rHI))))
      (.seq (ifEqArr rHI rCWT (flipOrCopy1 dxt rHP1 rHP3) (copyBit1 rHP1 rHP3))
        -- Z-bit at wire rHI: if rHI = rCW1 then z[i] ^ dza else if rHI = rCW2 then z[i] ^ dzb else z[i]
        (.seq (.base (setE rHP1 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rHI))))
          (.seq (.base (setE rHP3 (.add (.add (.reg rHDst) (.reg rHM)) (.reg rHI))))
            (.seq (ifEqArr rHI rCW1 (flipOrCopy1 dza rHP1 rHP3)
                (ifEqArr rHI rCW2 (flipOrCopy1 dzb rHP1 rHP3) (copyBit1 rHP1 rHP3)))
              (.base (.inc rHI)))))))

def copyMaskDelta (dxt dza dzb : Bool) : ArrStmt NR :=
  .seq (.base (setE rHI (.const 0)))
    (.seq (.base (setE rHWire (.reg rHM)))
      (.whileDec rHWire (copyMaskDeltaWire dxt dza dzb)))

/-- Expand 1 mask at `rHSrc` into 4 masks at `rHDst, rHDst+2m, rHDst+4m, rHDst+6m`
    according to `toffoliDelta4 (xa, xb, zt)`, advancing `rHDst` by `4 * rHStride`. -/
def copy4Deltas (d0 d1 d2 d3 : Bool × Bool × Bool) : ArrStmt NR :=
  .seq (copyMaskDelta d0.1 d0.2.1 d0.2.2)
    (.seq (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride))))
      (.seq (copyMaskDelta d1.1 d1.2.1 d1.2.2)
        (.seq (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride))))
          (.seq (copyMaskDelta d2.1 d2.2.1 d2.2.2)
            (.seq (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride))))
              (.seq (copyMaskDelta d3.1 d3.2.1 d3.2.2)
                (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride))))))))))

def splitMaskOne : ArrStmt NR :=
  .seq (.base (setE rHP1 (.add (.reg rHSrc) (.reg rCW1))))
    (.seq (.base (setE rHP2 (.add (.reg rHSrc) (.reg rCW2))))
      (.seq (.base (setE rHP3 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rCWT))))
        (.ifBit 1 rHP1
          (.ifBit 1 rHP2
            (.ifBit 1 rHP3
              (copy4Deltas (false, false, false) (false, true, true) (true, true, false) (true, false, true))
              (copy4Deltas (false, false, false) (false, true, true) (true, false, false) (true, true, true)))
            (.ifBit 1 rHP3
              (copy4Deltas (false, false, false) (false, false, true) (true, true, false) (true, true, true))
              (copy4Deltas (false, false, false) (false, false, true) (true, false, false) (true, false, true))))
          (.ifBit 1 rHP2
            (.ifBit 1 rHP3
              (copy4Deltas (false, false, false) (false, true, false) (true, false, true) (true, true, true))
              (copy4Deltas (false, false, false) (false, true, false) (true, false, false) (true, true, false)))
            (.ifBit 1 rHP3
              (copy4Deltas (false, false, false) (false, true, false) (false, false, true) (false, true, true))
              (copy4Deltas (false, false, false) (false, false, false) (false, false, false) (false, false, false)))))))


/-! ### 2.2 Specs for `copyMaskCNOT`, `copyMaskH`, `copyMaskDelta`, `splitMaskOne` -/

private theorem arrRuns_out {w : List OutSym} {s : ArrStmt NR}
    {ρ p A ρ' p' A' b o1 o2}
    (h : ArrRuns w s ρ p A ρ' p' A' b o1) (he : o1 = o2) :
    ArrRuns w s ρ p A ρ' p' A' b o2 :=
  he ▸ h

/-- Common preservation predicate for writes to Array `1` strictly inside `[lo, hi)`. -/
def Arr1OnlyIn (lo hi : Nat) (A A' : Arrs) : Prop :=
  (∀ idx, A' 0 idx = A 0 idx) ∧
  (∀ idx, idx < lo ∨ hi ≤ idx → A' 1 idx = A 1 idx)

private theorem arr1OnlyIn_refl (lo hi : Nat) (A : Arrs) : Arr1OnlyIn lo hi A A :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

private theorem arr1OnlyIn_trans {lo hi : Nat} {A1 A2 A3 : Arrs}
    (h1 : Arr1OnlyIn lo hi A1 A2) (h2 : Arr1OnlyIn lo hi A2 A3) : Arr1OnlyIn lo hi A1 A3 :=
  ⟨fun i => (h2.1 i).trans (h1.1 i), fun i hi' => (h2.2 i hi').trans (h1.2 i hi')⟩

private theorem arr1OnlyIn_mono {lo1 hi1 lo2 hi2 : Nat} {A A' : Arrs}
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) (h : Arr1OnlyIn lo1 hi1 A A') : Arr1OnlyIn lo2 hi2 A A' :=
  ⟨h.1, fun i hi' => h.2 i (by omega)⟩

private theorem arr1OnlyIn_setArr1If {lo hi idx : Nat} (A : Arrs) (b : Bool)
    (hlo : lo ≤ idx) (hhi : idx < hi) : Arr1OnlyIn lo hi A (setArr1If A idx b) :=
  ⟨fun _ => setArr1If_arr0 b, fun _ hi' => setArr1If_get_ne (by omega) b⟩

private theorem backLogInv_of_arr1OnlyIn {L j lo hi : Nat} {act : Nat → HAct} {A A' : Arrs}
    (h : BackLogInv L j act A) (ho : Arr1OnlyIn lo hi A A') : BackLogInv L j act A' :=
  ⟨fun k h1 h2 => by rw [ho.1, ho.1]; exact h.1 k h1 h2,
   fun i hi' => by rw [ho.1]; exact h.2.1 i hi',
   fun i hi' => by rw [ho.1]; exact h.2.2 i hi'⟩

private theorem freshFrom_of_arr1OnlyIn {F lo hi : Nat} {A A' : Arrs}
    (h : FreshFrom F A) (hle : hi ≤ F) (ho : Arr1OnlyIn lo hi A A') : FreshFrom F A' :=
  fun i hi' => by rw [ho.2 i (Or.inr (by omega))]; exact h i hi'

private theorem maskAt_of_arr1OnlyIn {m off lo hi : Nat} {mk : PauliMask m} {A A' : Arrs}
    (h : MaskAt m off mk A) (hdisj : off + 2 * m ≤ lo ∨ hi ≤ off) (ho : Arr1OnlyIn lo hi A A') :
    MaskAt m off mk A' := by
  intro i
  rw [ho.2 (off + i.val) (by omega), ho.2 (off + m + i.val) (by omega)]
  exact h i

private theorem maskListAt_of_arr1OnlyIn {m base lo hi : Nat} {ms : List (PauliMask m)} {A A' : Arrs}
    (h : MaskListAt m base ms A) (hge : base + ms.length * (2 * m) ≤ lo) (ho : Arr1OnlyIn lo hi A A') :
    MaskListAt m base ms A' := by
  intro k hk
  apply maskAt_of_arr1OnlyIn (h k hk) _ ho
  left
  have hmul : (k + 1) * (2 * m) ≤ ms.length * (2 * m) := Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at hmul
  omega

/-- Generic wire-loop runner for copying one `m`-qubit mask from `src` to `dst`. -/
private theorem runWireCopyLoop {w : List OutSym} {m : Nat} (BF Cw : Nat)
    (wireBody : ArrStmt NR) (src dst : Nat) (mk dstMk : PauliMask m)
    (hDisj : src + 2 * m ≤ dst)
    (P : Regs NR → Prop)
    (hP : ∀ ρ1 ρ2, HAgree [rHI, rHWire, rHP1, rHP2, rHP3] ρ1 ρ2 → P ρ1 → P ρ2)
    (hStep : ∀ (k : Nat), k < m → ∀ (ρ : Regs NR) (p : Nat) (A : Arrs),
      HBound BF ρ → P ρ → ρ rHM = m → ρ rHSrc = src → ρ rHDst = dst →
      ρ rHI = k → ρ rHWire = m - 1 - k →
      MaskAt m src mk A → PartialMask m dst k dstMk A →
      ∃ ρ' A', HAgree [rHI, rHP1, rHP2, rHP3] ρ ρ' ∧ HBound BF ρ' ∧
        ρ' rHI = k + 1 ∧
        PartialMask m dst (k + 1) dstMk A' ∧
        Arr1OnlyIn dst (dst + 2 * m) A A' ∧
        ArrRuns w wireBody ρ p A ρ' p A' Cw [])
    (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hb : HBound BF ρ) (hP0 : P ρ) (hm : ρ rHM = m) (hsrc : ρ rHSrc = src) (hdst : ρ rHDst = dst)
    (hMk : MaskAt m src mk A) (hFr : FreshFrom dst A) (hmB : m ≤ BF) :
    ∃ ρ' A', HAgree [rHI, rHWire, rHP1, rHP2, rHP3] ρ ρ' ∧ HBound BF ρ' ∧
      MaskAt m dst dstMk A' ∧
      Arr1OnlyIn dst (dst + 2 * m) A A' ∧
      ArrRuns w (.seq (.base (setE rHI (.const 0)))
        (.seq (.base (setE rHWire (.reg rHM))) (.whileDec rHWire wireBody)))
        ρ p A ρ' p A' (cb BF 1200 2 + m * (Cw + 3) + 2) [] := by
  let ρ1 := setR ρ rHI 0
  have r1 : ArrRuns w (.base (setE rHI (.const 0))) ρ p A ρ1 p A (cb BF 600 2) [] :=
    setE_arr' BF rHI (by decide) (.const 0) ⟨fun _ hr => by simp [Ex.regs] at hr, by simp [Ex.need]⟩
      ρ p A hb.1 (by simp [Ex.AllLe]) (hb.2.2.2.2.2.2.2.2.2 rHI) 0 rfl ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb1 : HBound BF ρ1 := hBound_setR hb rHI (by decide) 0 (Nat.zero_le _) (by decide)
  let ρ2 := setR ρ1 rHWire m
  have r2 : ArrRuns w (.base (setE rHWire (.reg rHM))) ρ1 p A ρ2 p A (cb BF 600 2) [] :=
    setE_arr' BF rHWire (by decide) (.reg rHM)
      ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ1 p A hb1.1 (by simp [Ex.AllLe, ρ1, setR, Fin.ext_iff, hm]; omega)
      (hb1.2.2.2.2.2.2.2.2.2 rHWire) m (by simp [Ex.eval, ρ1, setR, Fin.ext_iff, hm])
      ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb2 : HBound BF ρ2 := hBound_setR hb1 rHWire (by decide) m hmB (by decide)
  have hLoop : ∀ (rem : Nat) (hrem : rem ≤ m) (ρc : Regs NR) (Ac : Arrs),
      HBound BF ρc → P ρc → ρc rHM = m → ρc rHSrc = src → ρc rHDst = dst →
      ρc rHI = m - rem → ρc rHWire = rem →
      MaskAt m src mk Ac → PartialMask m dst (m - rem) dstMk Ac →
      ∃ ρ' A', HAgree [rHI, rHWire, rHP1, rHP2, rHP3] ρc ρ' ∧ HBound BF ρ' ∧
        PartialMask m dst m dstMk A' ∧
        Arr1OnlyIn dst (dst + 2 * m) Ac A' ∧
        ArrRuns w (.whileDec rHWire wireBody) ρc p Ac ρ' p A' (rem * (Cw + 3) + 2) [] := by
    intro rem
    induction rem with
    | zero =>
      intro _ ρc Ac hbc _ _ _ _ _ hW _ hpm
      simp only [Nat.sub_zero] at hpm
      exact ⟨ρc, Ac, hAgree_refl _ _, hbc, hpm, arr1OnlyIn_refl _ _ _,
        ⟨2, by omega, ArrExec.whileDecZ hW⟩⟩
    | succ r ih =>
      intro hrem ρc Ac hbc hPc hmc hsrcc hdstc hIc hWc hMkc hpm
      let k := m - (r + 1)
      have hk : k < m := by omega
      let ρd := setR ρc rHWire r
      have hbd : HBound BF ρd := hBound_setR hbc rHWire (by decide) r (by omega) (by decide)
      have hPd : P ρd := hP ρc ρd (hAgree_setR (by decide) ρc r) hPc
      obtain ⟨ρn, An, hAg1, hbn, hIn, hpmn, hOnly1, hRun1⟩ :=
        hStep k hk ρd p Ac hbd hPd (by simp [ρd, setR, Fin.ext_iff, hmc])
          (by simp [ρd, setR, Fin.ext_iff, hsrcc]) (by simp [ρd, setR, Fin.ext_iff, hdstc])
          (by simp [ρd, setR, Fin.ext_iff, hIc, k]) (by simp [ρd]; omega) hMkc hpm
      have hMkn : MaskAt m src mk An := maskAt_of_arr1OnlyIn hMkc (Or.inl hDisj) hOnly1
      have hPn : P ρn := hP ρd ρn (fun x hx => hAg1 x (by
        intro hm'; apply hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm' ⊢
        rcases hm' with rfl | rfl | rfl | rfl <;> simp)) hPd
      obtain ⟨ρf, Af, hAg2, hbf, hpmf, hOnly2, hRun2⟩ :=
        ih (by omega) ρn An hbn hPn
          (by rw [← hAg1 rHM (by decide)]; simp [ρd, setR, Fin.ext_iff, hmc])
          (by rw [← hAg1 rHSrc (by decide)]; simp [ρd, setR, Fin.ext_iff, hsrcc])
          (by rw [← hAg1 rHDst (by decide)]; simp [ρd, setR, Fin.ext_iff, hdstc])
          (by omega)
          (by rw [← hAg1 rHWire (by decide)]; simp [ρd])
          hMkn (by rwa [show k + 1 = m - r by omega] at hpmn)
      obtain ⟨c1, hc1, he1⟩ := hRun1
      obtain ⟨c2, hc2, he2⟩ := hRun2
      have hAgAll : HAgree [rHI, rHWire, rHP1, rHP2, rHP3] ρc ρf := by
        intro x hx
        have hx1 : x ∉ [rHI, rHP1, rHP2, rHP3] := by
          intro hm'; apply hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm' ⊢
          rcases hm' with rfl | rfl | rfl | rfl <;> simp
        have hxw : x ≠ rHWire := fun h => hx (by simp [h])
        calc ρc x = ρd x := by simp [ρd, setR, hxw]
          _ = ρn x := hAg1 x hx1
          _ = ρf x := hAg2 x hx
      refine ⟨ρf, Af, hAgAll, hbf, hpmf, arr1OnlyIn_trans hOnly1 hOnly2,
        ⟨2 + c1 + 1 + c2, ?_, ArrExec.whileDecS hWc he1 he2⟩⟩
      have hmul : (r + 1) * (Cw + 3) = r * (Cw + 3) + (Cw + 3) := Nat.succ_mul _ _
      omega
  have hP2 : P ρ2 := hP ρ ρ2 (fun x hx => by
    have hxI : x ≠ rHI := fun h => hx (by simp [h])
    have hxW : x ≠ rHWire := fun h => hx (by simp [h])
    simp [ρ2, ρ1, setR, hxI, hxW]) hP0
  obtain ⟨ρf, Af, hAg, hbf, hpmf, hOnly, hRun⟩ :=
    hLoop m (Nat.le_refl m) ρ2 A hb2 hP2
      (by simp [ρ2, ρ1, setR, Fin.ext_iff, hm])
      (by simp [ρ2, ρ1, setR, Fin.ext_iff, hsrc])
      (by simp [ρ2, ρ1, setR, Fin.ext_iff, hdst])
      (by simp [ρ2, ρ1, setR, Fin.ext_iff])
      (by simp [ρ2]) hMk (by simpa using partialMask_init hFr)
  have hAgTot : HAgree [rHI, rHWire, rHP1, rHP2, rHP3] ρ ρf := by
    intro x hx
    have hxI : x ≠ rHI := fun h => hx (by simp [h])
    have hxW : x ≠ rHWire := fun h => hx (by simp [h])
    calc ρ x = ρ2 x := by simp [ρ2, ρ1, setR, hxI, hxW]
      _ = ρf x := hAg x hx
  refine ⟨ρf, Af, hAgTot, hbf, partialMask_done hpmf, hOnly, ?_⟩
  have hAll := r1.seq (r2.seq hRun)
  have hcb : cb BF 600 2 + (cb BF 600 2 + (m * (Cw + 3) + 2)) ≤ cb BF 1200 2 + m * (Cw + 3) + 2 := by
    unfold cb; omega
  exact arrRuns_out (hAll.mono hcb) (by simp)

private theorem wireCost_le_cb3 {BF m Cw Ctot : Nat} (hmB : m ≤ BF) (hC : 1200 + Cw + 10 ≤ Ctot) :
    cb BF 1200 2 + m * (cb BF Cw 2 + 3) + 2 ≤ cb BF Ctot 3 := by
  have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hm_mul : m * (cb BF Cw 2 + 3) ≤ BF * (cb BF Cw 2 + 3) := Nat.mul_le_mul_right _ hmB
  have hBF_mul : BF * (BF + 1) ^ 2 ≤ (BF + 1) ^ 3 := by
    calc BF * (BF + 1) ^ 2 ≤ (BF + 1) * (BF + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (BF + 1) ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hBF_le : BF ≤ (BF + 1) ^ 3 := Nat.le_trans (by omega) (Nat.le_self_pow (by decide : 3 ≠ 0) (BF + 1))
  have h1_le : 1 ≤ (BF + 1) ^ 3 := Nat.one_le_pow 3 (BF + 1) (by omega)
  unfold cb at hm_mul ⊢
  have hdist : BF * (Cw * (BF + 1) ^ 2 + 3) = Cw * (BF * (BF + 1) ^ 2) + 3 * BF := by
    rw [Nat.mul_add, Nat.mul_comm BF (Cw * _), Nat.mul_assoc, Nat.mul_comm ((BF + 1) ^ 2) BF, Nat.mul_comm BF 3]
  have hCw_le : Cw * (BF * (BF + 1) ^ 2) ≤ Cw * (BF + 1) ^ 3 := Nat.mul_le_mul_left Cw hBF_mul
  have h1200 : 1200 * (BF + 1) ^ 2 ≤ 1200 * (BF + 1) ^ 3 := Nat.mul_le_mul_left 1200 hBF2
  have hTot : (1200 + Cw + 10) * (BF + 1) ^ 3 ≤ Ctot * (BF + 1) ^ 3 := Nat.mul_le_mul_right _ hC
  have hAdd : (1200 + Cw + 10) * (BF + 1) ^ 3 = 1200 * (BF + 1) ^ 3 + Cw * (BF + 1) ^ 3 + 10 * (BF + 1) ^ 3 := by
    rw [Nat.add_mul, Nat.add_mul]
  omega

/-- Spec for `copyMaskCNOT`: copies `mk` at `src` to `dst` applying `CNOT(a, t)`. -/
private theorem copyMaskCNOT_spec {w : List OutSym} {m : Nat} (BF : Nat)
    (src dst : Nat) (a t : Fin m) (hat : a ≠ t) (mk : PauliMask m)
    (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hb : HBound BF ρ) (hm : ρ rHM = m)
    (hsrc : ρ rHSrc = src) (hdst : ρ rHDst = dst)
    (ha : ρ rCW1 = a.val) (ht : ρ rCWT = t.val)
    (hMk : MaskAt m src mk A) (hDisj : src + 2 * m ≤ dst)
    (hFr : FreshFrom dst A) (hdstB : dst + 2 * m ≤ BF) :
    let dstMk := heisenbergMaskCliffordStep (.cnot a t hat) mk
    ∃ ρ' A', HAgree [rHI, rHWire, rHP1, rHP2, rHP3] ρ ρ' ∧ HBound BF ρ' ∧
      MaskAt m dst dstMk A' ∧
      Arr1OnlyIn dst (dst + 2 * m) A A' ∧
      ArrRuns w copyMaskCNOT ρ p A ρ' p A' (cb BF 6000 3) [] := by
  intro dstMk
  have hmB : m ≤ BF := by omega
  obtain ⟨ρ', A', hAg, hb', hMk', hOnly, hRun⟩ :=
    runWireCopyLoop (w := w) BF (cb BF 4300 2) copyMaskCNOTWire src dst mk dstMk hDisj
      (fun ρ0 => ρ0 rCW1 = a.val ∧ ρ0 rCWT = t.val)
      (fun ρ1 ρ2 hA ⟨h1, h2⟩ => ⟨by rw [← hA rCW1 (by decide), h1], by rw [← hA rCWT (by decide), h2]⟩)
      (fun k hk ρc pc Ac hbc ⟨hac, htc⟩ hmc hsrcc hdstc hIc _ hMkc hpm => by
        have hBF1 : BF + 1 ≤ (BF + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (BF + 1)
        let ρ1 := setR ρc rHP1 (src + k)
        have r1 : ArrRuns w (.base (setE rHP1 (.add (.reg rHSrc) (.reg rHI)))) ρc pc Ac ρ1 pc Ac (cb BF 600 2) [] :=
          setE_arr' BF rHP1 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
            ρc pc Ac hbc.1 (by simp [Ex.AllLe, Ex.eval, hsrcc, hIc]; omega) (hbc.2.2.2.2.2.2.2.2.2 rHP1)
            (src + k) (by simp [Ex.eval, hsrcc, hIc]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
        have hb1 : HBound BF ρ1 := hBound_setR hbc rHP1 (by decide) (src + k) (by omega) (by decide)
        let ρ2 := setR ρ1 rHP3 (dst + k)
        have r2 : ArrRuns w (.base (setE rHP3 (.add (.reg rHDst) (.reg rHI)))) ρ1 pc Ac ρ2 pc Ac (cb BF 600 2) [] :=
          setE_arr' BF rHP3 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
            ρ1 pc Ac hb1.1 (by simp [Ex.AllLe, Ex.eval, ρ1, setR, Fin.ext_iff, hdstc, hIc]; omega) (hb1.2.2.2.2.2.2.2.2.2 rHP3)
            (dst + k) (by simp [Ex.eval, ρ1, setR, Fin.ext_iff, hdstc, hIc]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
        have hb2 : HBound BF ρ2 := hBound_setR hb1 rHP3 (by decide) (dst + k) (by omega) (by decide)
        let A1 := setArr1If Ac (dst + k) (dstMk.x ⟨k, hk⟩)
        have hX : ∃ ρ3, HAgree [rHP2] ρ2 ρ3 ∧ HBound BF ρ3 ∧
            ArrRuns w (ifEqArr rHI rCWT
              (.seq (.base (setE rHP2 (.add (.reg rHSrc) (.reg rCW1)))) (xorBit1 rHP1 rHP2 rHP3))
              (copyBit1 rHP1 rHP3))
              ρ2 pc Ac ρ3 pc A1 (cb BF 900 2) [] := by
          by_cases hkt : k = t.val
          · have hkt' : (⟨k, hk⟩ : Fin m) = t := Fin.ext hkt
            let ρ3 := setR ρ2 rHP2 (src + a.val)
            have hb3 : HBound BF ρ3 := hBound_setR hb2 rHP2 (by decide) (src + a.val) (by omega) (by decide)
            have r3a : ArrRuns w (.base (setE rHP2 (.add (.reg rHSrc) (.reg rCW1)))) ρ2 pc Ac ρ3 pc Ac (cb BF 600 2) [] :=
              setE_arr' BF rHP2 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
                ρ2 pc Ac hb2.1 (by simp [Ex.AllLe, Ex.eval, ρ2, ρ1, setR, Fin.ext_iff, hsrcc, hac]; omega)
                (hb2.2.2.2.2.2.2.2.2.2 rHP2) (src + a.val)
                (by simp [Ex.eval, ρ2, ρ1, setR, Fin.ext_iff, hsrcc, hac]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
            have r3b := xorBit1_spec (w := w) rHP1 rHP2 rHP3 ρ3 pc Ac
            have hP1 : ρ3 rHP1 = src + k := by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff]
            have hP2 : ρ3 rHP2 = src + a.val := by simp [ρ3]
            have hP3 : ρ3 rHP3 = dst + k := by simp [ρ3, ρ2, setR, Fin.ext_iff]
            have hval : xor (Ac 1 (ρ3 rHP1)) (Ac 1 (ρ3 rHP2)) = dstMk.x ⟨k, hk⟩ := by
              rw [hP1, hP2, (hMkc ⟨k, hk⟩).1, (hMkc a).1]
              simp [dstMk, heisenbergMaskCliffordStep, hkt']
            rw [hval, hP3] at r3b
            have rBr := ifEqArr_spec BF (cb BF 600 2 + (2 * ρ3 rHP1 + 2 * ρ3 rHP2 + 2 * ρ3 rHP3 + 16))
              rHI rCWT (by decide) (by decide)
              (.seq (.base (setE rHP2 (.add (.reg rHSrc) (.reg rCW1)))) (xorBit1 rHP1 rHP2 rHP3))
              (copyBit1 rHP1 rHP3) ρ2 ρ3 pc pc Ac A1 [] hb2.1
              (hb2.2.2.2.2.2.2.2.2.2 rHI) (hb2.2.2.2.2.2.2.2.2.2 rCWT)
              hb2.2.1 hb2.2.2.1 hb3.2.1 hb3.2.2.1 (by
                have hEq : ρ2 rHI = ρ2 rCWT := by simp [ρ2, ρ1, setR, Fin.ext_iff, hIc, htc, hkt]
                simp only [hEq, ↓reduceIte]
                exact arrRuns_out (r3a.seq r3b) (by simp))
            refine ⟨ρ3, hAgree_setR (by decide) _ _, hb3, rBr.mono ?_⟩
            rw [hP1, hP2, hP3]; unfold cb; omega
          · have hkt' : (⟨k, hk⟩ : Fin m) ≠ t := fun h => hkt (congrArg Fin.val h)
            have r3b := copyBit1_spec (w := w) rHP1 rHP3 ρ2 pc Ac
            have hP1 : ρ2 rHP1 = src + k := by simp [ρ2, ρ1, setR, Fin.ext_iff]
            have hP3 : ρ2 rHP3 = dst + k := by simp [ρ2]
            have hval : Ac 1 (ρ2 rHP1) = dstMk.x ⟨k, hk⟩ := by
              rw [hP1, (hMkc ⟨k, hk⟩).1]
              simp [dstMk, heisenbergMaskCliffordStep, hkt']
            rw [hval, hP3] at r3b
            have rBr := ifEqArr_spec BF (2 * ρ2 rHP1 + 2 * ρ2 rHP3 + 10)
              rHI rCWT (by decide) (by decide)
              (.seq (.base (setE rHP2 (.add (.reg rHSrc) (.reg rCW1)))) (xorBit1 rHP1 rHP2 rHP3))
              (copyBit1 rHP1 rHP3) ρ2 ρ2 pc pc Ac A1 [] hb2.1
              (hb2.2.2.2.2.2.2.2.2.2 rHI) (hb2.2.2.2.2.2.2.2.2.2 rCWT)
              hb2.2.1 hb2.2.2.1 hb2.2.1 hb2.2.2.1 (by
                have hNe : ρ2 rHI ≠ ρ2 rCWT := by simp [ρ2, ρ1, setR, Fin.ext_iff, hIc, htc, hkt]
                simp only [hNe, ↓reduceIte]
                exact r3b)
            refine ⟨ρ2, hAgree_refl _ _, hb2, rBr.mono ?_⟩
            rw [hP1, hP3]; unfold cb; omega
        obtain ⟨ρ3, hAg3, hb3, rX⟩ := hX
        have hMkc1 : MaskAt m src mk A1 := maskAt_setArr1If_ge hMkc (by omega) _
        have h3src : ρ3 rHSrc = src := by rw [← hAg3 rHSrc (by decide)]; simp [ρ2, ρ1, setR, Fin.ext_iff, hsrcc]
        have h3dst : ρ3 rHDst = dst := by rw [← hAg3 rHDst (by decide)]; simp [ρ2, ρ1, setR, Fin.ext_iff, hdstc]
        have h3m : ρ3 rHM = m := by rw [← hAg3 rHM (by decide)]; simp [ρ2, ρ1, setR, Fin.ext_iff, hmc]
        have h3I : ρ3 rHI = k := by rw [← hAg3 rHI (by decide)]; simp [ρ2, ρ1, setR, Fin.ext_iff, hIc]
        have h3a : ρ3 rCW1 = a.val := by rw [← hAg3 rCW1 (by decide)]; simp [ρ2, ρ1, setR, Fin.ext_iff, hac]
        have h3t : ρ3 rCWT = t.val := by rw [← hAg3 rCWT (by decide)]; simp [ρ2, ρ1, setR, Fin.ext_iff, htc]
        let ρ4 := setR ρ3 rHP1 (src + m + k)
        have r4 : ArrRuns w (.base (setE rHP1 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rHI)))) ρ3 pc A1 ρ4 pc A1 (cb BF 600 2) [] :=
          setE_arr' BF rHP1 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl | rfl <;> decide, by simp [Ex.need]⟩
            ρ3 pc A1 hb3.1 (by simp [Ex.AllLe, Ex.eval, h3src, h3m, h3I]; omega) (hb3.2.2.2.2.2.2.2.2.2 rHP1)
            (src + m + k) (by simp [Ex.eval, h3src, h3m, h3I]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
        have hb4 : HBound BF ρ4 := hBound_setR hb3 rHP1 (by decide) (src + m + k) (by omega) (by decide)
        let ρ5 := setR ρ4 rHP3 (dst + m + k)
        have r5 : ArrRuns w (.base (setE rHP3 (.add (.add (.reg rHDst) (.reg rHM)) (.reg rHI)))) ρ4 pc A1 ρ5 pc A1 (cb BF 600 2) [] :=
          setE_arr' BF rHP3 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl | rfl <;> decide, by simp [Ex.need]⟩
            ρ4 pc A1 hb4.1 (by simp [Ex.AllLe, Ex.eval, ρ4, setR, Fin.ext_iff, h3dst, h3m, h3I]; omega) (hb4.2.2.2.2.2.2.2.2.2 rHP3)
            (dst + m + k) (by simp [Ex.eval, ρ4, setR, Fin.ext_iff, h3dst, h3m, h3I]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
        have hb5 : HBound BF ρ5 := hBound_setR hb4 rHP3 (by decide) (dst + m + k) (by omega) (by decide)
        let A2 := setArr1If A1 (dst + m + k) (dstMk.z ⟨k, hk⟩)
        have hZ : ∃ ρ6, HAgree [rHP2] ρ5 ρ6 ∧ HBound BF ρ6 ∧
            ArrRuns w (ifEqArr rHI rCW1
              (.seq (.base (setE rHP2 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rCWT)))) (xorBit1 rHP1 rHP2 rHP3))
              (copyBit1 rHP1 rHP3))
              ρ5 pc A1 ρ6 pc A2 (cb BF 900 2) [] := by
          by_cases hka : k = a.val
          · have hka' : (⟨k, hk⟩ : Fin m) = a := Fin.ext hka
            let ρ6 := setR ρ5 rHP2 (src + m + t.val)
            have hb6 : HBound BF ρ6 := hBound_setR hb5 rHP2 (by decide) (src + m + t.val) (by omega) (by decide)
            have r6a : ArrRuns w (.base (setE rHP2 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rCWT)))) ρ5 pc A1 ρ6 pc A1 (cb BF 600 2) [] :=
              setE_arr' BF rHP2 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl | rfl <;> decide, by simp [Ex.need]⟩
                ρ5 pc A1 hb5.1 (by simp [Ex.AllLe, Ex.eval, ρ5, ρ4, setR, Fin.ext_iff, h3src, h3m, h3t]; omega)
                (hb5.2.2.2.2.2.2.2.2.2 rHP2) (src + m + t.val)
                (by simp [Ex.eval, ρ5, ρ4, setR, Fin.ext_iff, h3src, h3m, h3t]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
            have r6b := xorBit1_spec (w := w) rHP1 rHP2 rHP3 ρ6 pc A1
            have hP1 : ρ6 rHP1 = src + m + k := by simp [ρ6, ρ5, ρ4, setR, Fin.ext_iff]
            have hP2 : ρ6 rHP2 = src + m + t.val := by simp [ρ6]
            have hP3 : ρ6 rHP3 = dst + m + k := by simp [ρ6, ρ5, setR, Fin.ext_iff]
            have hval : xor (A1 1 (ρ6 rHP1)) (A1 1 (ρ6 rHP2)) = dstMk.z ⟨k, hk⟩ := by
              rw [hP1, hP2, (hMkc1 ⟨k, hk⟩).2, (hMkc1 t).2]
              simp [dstMk, heisenbergMaskCliffordStep, hka']
            rw [hval, hP3] at r6b
            have rBr := ifEqArr_spec BF (cb BF 600 2 + (2 * ρ6 rHP1 + 2 * ρ6 rHP2 + 2 * ρ6 rHP3 + 16))
              rHI rCW1 (by decide) (by decide)
              (.seq (.base (setE rHP2 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rCWT)))) (xorBit1 rHP1 rHP2 rHP3))
              (copyBit1 rHP1 rHP3) ρ5 ρ6 pc pc A1 A2 [] hb5.1
              (hb5.2.2.2.2.2.2.2.2.2 rHI) (hb5.2.2.2.2.2.2.2.2.2 rCW1)
              hb5.2.1 hb5.2.2.1 hb6.2.1 hb6.2.2.1 (by
                have hEq : ρ5 rHI = ρ5 rCW1 := by simp [ρ5, ρ4, setR, Fin.ext_iff, h3I, h3a, hka]
                simp only [hEq, ↓reduceIte]
                exact arrRuns_out (r6a.seq r6b) (by simp))
            refine ⟨ρ6, hAgree_setR (by decide) _ _, hb6, rBr.mono ?_⟩
            rw [hP1, hP2, hP3]; unfold cb; omega
          · have hka' : (⟨k, hk⟩ : Fin m) ≠ a := fun h => hka (congrArg Fin.val h)
            have r6b := copyBit1_spec (w := w) rHP1 rHP3 ρ5 pc A1
            have hP1 : ρ5 rHP1 = src + m + k := by simp [ρ5, ρ4, setR, Fin.ext_iff]
            have hP3 : ρ5 rHP3 = dst + m + k := by simp [ρ5]
            have hval : A1 1 (ρ5 rHP1) = dstMk.z ⟨k, hk⟩ := by
              rw [hP1, (hMkc1 ⟨k, hk⟩).2]
              simp [dstMk, heisenbergMaskCliffordStep, hka']
            rw [hval, hP3] at r6b
            have rBr := ifEqArr_spec BF (2 * ρ5 rHP1 + 2 * ρ5 rHP3 + 10)
              rHI rCW1 (by decide) (by decide)
              (.seq (.base (setE rHP2 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rCWT)))) (xorBit1 rHP1 rHP2 rHP3))
              (copyBit1 rHP1 rHP3) ρ5 ρ5 pc pc A1 A2 [] hb5.1
              (hb5.2.2.2.2.2.2.2.2.2 rHI) (hb5.2.2.2.2.2.2.2.2.2 rCW1)
              hb5.2.1 hb5.2.2.1 hb5.2.1 hb5.2.2.1 (by
                have hNe : ρ5 rHI ≠ ρ5 rCW1 := by simp [ρ5, ρ4, setR, Fin.ext_iff, h3I, h3a, hka]
                simp only [hNe, ↓reduceIte]
                exact r6b)
            refine ⟨ρ5, hAgree_refl _ _, hb5, rBr.mono ?_⟩
            rw [hP1, hP3]; unfold cb; omega
        obtain ⟨ρ6, hAg6, hb6, rZ⟩ := hZ
        have h6I : ρ6 rHI = k := by rw [← hAg6 rHI (by decide)]; simp [ρ5, ρ4, setR, Fin.ext_iff, h3I]
        let ρ7 := setR ρ6 rHI (k + 1)
        have r7 : ArrRuns w (.base (.inc rHI)) ρ6 pc A2 ρ7 pc A2 1 [] := by
          have hi := Runs.inc (w := w) rHI ρ6 pc; rw [h6I] at hi; exact ArrRuns.of_base A2 hi
        have hb7 : HBound BF ρ7 := hBound_setR hb6 rHI (by decide) (k + 1) (by omega) (by decide)
        have hOnly : Arr1OnlyIn dst (dst + 2 * m) Ac A2 :=
          arr1OnlyIn_trans (arr1OnlyIn_setArr1If Ac _ (by omega) (by omega))
            (arr1OnlyIn_setArr1If A1 _ (by omega) (by omega))
        have hAgAll : HAgree [rHI, rHP1, rHP2, rHP3] ρc ρ7 := by
          intro x hx
          have hxI : x ≠ rHI := fun h => hx (by simp [h])
          have hx1 : x ≠ rHP1 := fun h => hx (by simp [h])
          have hx2 : x ≠ rHP2 := fun h => hx (by simp [h])
          have hx3 : x ≠ rHP3 := fun h => hx (by simp [h])
          calc ρc x = ρ2 x := by simp [ρ2, ρ1, setR, hx1, hx3]
            _ = ρ3 x := hAg3 x (by simp [hx2])
            _ = ρ5 x := by simp [ρ5, ρ4, setR, hx1, hx3]
            _ = ρ6 x := hAg6 x (by simp [hx2])
            _ = ρ7 x := by simp [ρ7, setR, hxI]
        refine ⟨ρ7, A2, hAgAll, hb7, by simp [ρ7], partialMask_step hk hpm, hOnly, ?_⟩
        have hAll := r1.seq (r2.seq (rX.seq (r4.seq (r5.seq (rZ.seq r7)))))
        refine arrRuns_out (hAll.mono ?_) (by simp)
        unfold cb; omega)
      ρ p A hb ⟨ha, ht⟩ hm hsrc hdst hMk hFr hmB
  exact ⟨ρ', A', hAg, hb', hMk', hOnly, hRun.mono (wireCost_le_cb3 hmB (by omega))⟩

/-- Spec for `copyMaskH`: copies `mk` at `src` to `dst` applying `H(t)`. -/
private theorem copyMaskH_spec {w : List OutSym} {m : Nat} (BF : Nat)
    (src dst : Nat) (t : Fin m) (mk : PauliMask m)
    (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hb : HBound BF ρ) (hm : ρ rHM = m)
    (hsrc : ρ rHSrc = src) (hdst : ρ rHDst = dst)
    (ht : ρ rCWT = t.val)
    (hMk : MaskAt m src mk A) (hDisj : src + 2 * m ≤ dst)
    (hFr : FreshFrom dst A) (hdstB : dst + 2 * m ≤ BF) :
    let dstMk := heisenbergMaskCliffordStep (.h t) mk
    ∃ ρ' A', HAgree [rHI, rHWire, rHP1, rHP2, rHP3] ρ ρ' ∧ HBound BF ρ' ∧
      MaskAt m dst dstMk A' ∧
      Arr1OnlyIn dst (dst + 2 * m) A A' ∧
      ArrRuns w copyMaskH ρ p A ρ' p A' (cb BF 5000 3) [] := by
  intro dstMk
  have hmB : m ≤ BF := by omega
  obtain ⟨ρ', A', hAg, hb', hMk', hOnly, hRun⟩ :=
    runWireCopyLoop (w := w) BF (cb BF 3200 2) copyMaskHWire src dst mk dstMk hDisj
      (fun ρ0 => ρ0 rCWT = t.val)
      (fun _ _ hA h1 => by rw [← hA rCWT (by decide), h1])
      (fun k hk ρc pc Ac hbc htc hmc hsrcc hdstc hIc _ hMkc hpm => by
        have hBF1 : BF + 1 ≤ (BF + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (BF + 1)
        let ρ1 := setR ρc rHP3 (dst + k)
        have r1 : ArrRuns w (.base (setE rHP3 (.add (.reg rHDst) (.reg rHI)))) ρc pc Ac ρ1 pc Ac (cb BF 600 2) [] :=
          setE_arr' BF rHP3 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
            ρc pc Ac hbc.1 (by simp [Ex.AllLe, Ex.eval, hdstc, hIc]; omega) (hbc.2.2.2.2.2.2.2.2.2 rHP3)
            (dst + k) (by simp [Ex.eval, hdstc, hIc]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
        have hb1 : HBound BF ρ1 := hBound_setR hbc rHP3 (by decide) (dst + k) (by omega) (by decide)
        let A1 := setArr1If Ac (dst + k) (dstMk.x ⟨k, hk⟩)
        have hX : ∃ ρ2, HAgree [rHP1] ρ1 ρ2 ∧ HBound BF ρ2 ∧
            ArrRuns w (ifEqArr rHI rCWT
              (.seq (.base (setE rHP1 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rHI)))) (copyBit1 rHP1 rHP3))
              (.seq (.base (setE rHP1 (.add (.reg rHSrc) (.reg rHI)))) (copyBit1 rHP1 rHP3)))
              ρ1 pc Ac ρ2 pc A1 (cb BF 900 2) [] := by
          by_cases hkt : k = t.val
          · have hkt' : (⟨k, hk⟩ : Fin m) = t := Fin.ext hkt
            let ρ2 := setR ρ1 rHP1 (src + m + k)
            have hb2 : HBound BF ρ2 := hBound_setR hb1 rHP1 (by decide) (src + m + k) (by omega) (by decide)
            have r2a : ArrRuns w (.base (setE rHP1 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rHI)))) ρ1 pc Ac ρ2 pc Ac (cb BF 600 2) [] :=
              setE_arr' BF rHP1 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl | rfl <;> decide, by simp [Ex.need]⟩
                ρ1 pc Ac hb1.1 (by simp [Ex.AllLe, Ex.eval, ρ1, setR, Fin.ext_iff, hsrcc, hmc, hIc]; omega)
                (hb1.2.2.2.2.2.2.2.2.2 rHP1) (src + m + k)
                (by simp [Ex.eval, ρ1, setR, Fin.ext_iff, hsrcc, hmc, hIc]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
            have r2b := copyBit1_spec (w := w) rHP1 rHP3 ρ2 pc Ac
            have hP1 : ρ2 rHP1 = src + m + k := by simp [ρ2]
            have hP3 : ρ2 rHP3 = dst + k := by simp [ρ2, ρ1, setR, Fin.ext_iff]
            have hval : Ac 1 (ρ2 rHP1) = dstMk.x ⟨k, hk⟩ := by
              rw [hP1, (hMkc ⟨k, hk⟩).2]; simp [dstMk, heisenbergMaskCliffordStep, hkt']
            rw [hval, hP3] at r2b
            have rBr := ifEqArr_spec BF (cb BF 600 2 + (2 * ρ2 rHP1 + 2 * ρ2 rHP3 + 10))
              rHI rCWT (by decide) (by decide)
              (.seq (.base (setE rHP1 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rHI)))) (copyBit1 rHP1 rHP3))
              (.seq (.base (setE rHP1 (.add (.reg rHSrc) (.reg rHI)))) (copyBit1 rHP1 rHP3))
              ρ1 ρ2 pc pc Ac A1 [] hb1.1 (hb1.2.2.2.2.2.2.2.2.2 rHI) (hb1.2.2.2.2.2.2.2.2.2 rCWT)
              hb1.2.1 hb1.2.2.1 hb2.2.1 hb2.2.2.1 (by
                have hEq : ρ1 rHI = ρ1 rCWT := by simp [ρ1, setR, Fin.ext_iff, hIc, htc, hkt]
                simp only [hEq, ↓reduceIte]
                exact arrRuns_out (r2a.seq r2b) (by simp))
            refine ⟨ρ2, hAgree_setR (by decide) _ _, hb2, rBr.mono ?_⟩
            rw [hP1, hP3]; unfold cb; omega
          · have hkt' : (⟨k, hk⟩ : Fin m) ≠ t := fun h => hkt (congrArg Fin.val h)
            let ρ2 := setR ρ1 rHP1 (src + k)
            have hb2 : HBound BF ρ2 := hBound_setR hb1 rHP1 (by decide) (src + k) (by omega) (by decide)
            have r2a : ArrRuns w (.base (setE rHP1 (.add (.reg rHSrc) (.reg rHI)))) ρ1 pc Ac ρ2 pc Ac (cb BF 600 2) [] :=
              setE_arr' BF rHP1 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
                ρ1 pc Ac hb1.1 (by simp [Ex.AllLe, Ex.eval, ρ1, setR, Fin.ext_iff, hsrcc, hIc]; omega)
                (hb1.2.2.2.2.2.2.2.2.2 rHP1) (src + k)
                (by simp [Ex.eval, ρ1, setR, Fin.ext_iff, hsrcc, hIc]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
            have r2b := copyBit1_spec (w := w) rHP1 rHP3 ρ2 pc Ac
            have hP1 : ρ2 rHP1 = src + k := by simp [ρ2]
            have hP3 : ρ2 rHP3 = dst + k := by simp [ρ2, ρ1, setR, Fin.ext_iff]
            have hval : Ac 1 (ρ2 rHP1) = dstMk.x ⟨k, hk⟩ := by
              rw [hP1, (hMkc ⟨k, hk⟩).1]; simp [dstMk, heisenbergMaskCliffordStep, hkt']
            rw [hval, hP3] at r2b
            have rBr := ifEqArr_spec BF (cb BF 600 2 + (2 * ρ2 rHP1 + 2 * ρ2 rHP3 + 10))
              rHI rCWT (by decide) (by decide)
              (.seq (.base (setE rHP1 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rHI)))) (copyBit1 rHP1 rHP3))
              (.seq (.base (setE rHP1 (.add (.reg rHSrc) (.reg rHI)))) (copyBit1 rHP1 rHP3))
              ρ1 ρ2 pc pc Ac A1 [] hb1.1 (hb1.2.2.2.2.2.2.2.2.2 rHI) (hb1.2.2.2.2.2.2.2.2.2 rCWT)
              hb1.2.1 hb1.2.2.1 hb2.2.1 hb2.2.2.1 (by
                have hNe : ρ1 rHI ≠ ρ1 rCWT := by simp [ρ1, setR, Fin.ext_iff, hIc, htc, hkt]
                simp only [hNe, ↓reduceIte]
                exact arrRuns_out (r2a.seq r2b) (by simp))
            refine ⟨ρ2, hAgree_setR (by decide) _ _, hb2, rBr.mono ?_⟩
            rw [hP1, hP3]; unfold cb; omega
        obtain ⟨ρ2, hAg2, hb2, rX⟩ := hX
        have hMkc1 : MaskAt m src mk A1 := maskAt_setArr1If_ge hMkc (by omega) _
        have h2src : ρ2 rHSrc = src := by rw [← hAg2 rHSrc (by decide)]; simp [ρ1, setR, Fin.ext_iff, hsrcc]
        have h2dst : ρ2 rHDst = dst := by rw [← hAg2 rHDst (by decide)]; simp [ρ1, setR, Fin.ext_iff, hdstc]
        have h2m : ρ2 rHM = m := by rw [← hAg2 rHM (by decide)]; simp [ρ1, setR, Fin.ext_iff, hmc]
        have h2I : ρ2 rHI = k := by rw [← hAg2 rHI (by decide)]; simp [ρ1, setR, Fin.ext_iff, hIc]
        have h2t : ρ2 rCWT = t.val := by rw [← hAg2 rCWT (by decide)]; simp [ρ1, setR, Fin.ext_iff, htc]
        let ρ3 := setR ρ2 rHP3 (dst + m + k)
        have r3 : ArrRuns w (.base (setE rHP3 (.add (.add (.reg rHDst) (.reg rHM)) (.reg rHI)))) ρ2 pc A1 ρ3 pc A1 (cb BF 600 2) [] :=
          setE_arr' BF rHP3 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl | rfl <;> decide, by simp [Ex.need]⟩
            ρ2 pc A1 hb2.1 (by simp [Ex.AllLe, Ex.eval, h2dst, h2m, h2I]; omega) (hb2.2.2.2.2.2.2.2.2.2 rHP3)
            (dst + m + k) (by simp [Ex.eval, h2dst, h2m, h2I]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
        have hb3 : HBound BF ρ3 := hBound_setR hb2 rHP3 (by decide) (dst + m + k) (by omega) (by decide)
        let A2 := setArr1If A1 (dst + m + k) (dstMk.z ⟨k, hk⟩)
        have hZ : ∃ ρ4, HAgree [rHP1] ρ3 ρ4 ∧ HBound BF ρ4 ∧
            ArrRuns w (ifEqArr rHI rCWT
              (.seq (.base (setE rHP1 (.add (.reg rHSrc) (.reg rHI)))) (copyBit1 rHP1 rHP3))
              (.seq (.base (setE rHP1 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rHI)))) (copyBit1 rHP1 rHP3)))
              ρ3 pc A1 ρ4 pc A2 (cb BF 900 2) [] := by
          by_cases hkt : k = t.val
          · have hkt' : (⟨k, hk⟩ : Fin m) = t := Fin.ext hkt
            let ρ4 := setR ρ3 rHP1 (src + k)
            have hb4 : HBound BF ρ4 := hBound_setR hb3 rHP1 (by decide) (src + k) (by omega) (by decide)
            have r4a : ArrRuns w (.base (setE rHP1 (.add (.reg rHSrc) (.reg rHI)))) ρ3 pc A1 ρ4 pc A1 (cb BF 600 2) [] :=
              setE_arr' BF rHP1 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
                ρ3 pc A1 hb3.1 (by simp [Ex.AllLe, Ex.eval, ρ3, setR, Fin.ext_iff, h2src, h2I]; omega)
                (hb3.2.2.2.2.2.2.2.2.2 rHP1) (src + k)
                (by simp [Ex.eval, ρ3, setR, Fin.ext_iff, h2src, h2I]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
            have r4b := copyBit1_spec (w := w) rHP1 rHP3 ρ4 pc A1
            have hP1 : ρ4 rHP1 = src + k := by simp [ρ4]
            have hP3 : ρ4 rHP3 = dst + m + k := by simp [ρ4, ρ3, setR, Fin.ext_iff]
            have hval : A1 1 (ρ4 rHP1) = dstMk.z ⟨k, hk⟩ := by
              rw [hP1, (hMkc1 ⟨k, hk⟩).1]; simp [dstMk, heisenbergMaskCliffordStep, hkt']
            rw [hval, hP3] at r4b
            have rBr := ifEqArr_spec BF (cb BF 600 2 + (2 * ρ4 rHP1 + 2 * ρ4 rHP3 + 10))
              rHI rCWT (by decide) (by decide)
              (.seq (.base (setE rHP1 (.add (.reg rHSrc) (.reg rHI)))) (copyBit1 rHP1 rHP3))
              (.seq (.base (setE rHP1 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rHI)))) (copyBit1 rHP1 rHP3))
              ρ3 ρ4 pc pc A1 A2 [] hb3.1 (hb3.2.2.2.2.2.2.2.2.2 rHI) (hb3.2.2.2.2.2.2.2.2.2 rCWT)
              hb3.2.1 hb3.2.2.1 hb4.2.1 hb4.2.2.1 (by
                have hEq : ρ3 rHI = ρ3 rCWT := by simp [ρ3, setR, Fin.ext_iff, h2I, h2t, hkt]
                simp only [hEq, ↓reduceIte]
                exact arrRuns_out (r4a.seq r4b) (by simp))
            refine ⟨ρ4, hAgree_setR (by decide) _ _, hb4, rBr.mono ?_⟩
            rw [hP1, hP3]; unfold cb; omega
          · have hkt' : (⟨k, hk⟩ : Fin m) ≠ t := fun h => hkt (congrArg Fin.val h)
            let ρ4 := setR ρ3 rHP1 (src + m + k)
            have hb4 : HBound BF ρ4 := hBound_setR hb3 rHP1 (by decide) (src + m + k) (by omega) (by decide)
            have r4a : ArrRuns w (.base (setE rHP1 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rHI)))) ρ3 pc A1 ρ4 pc A1 (cb BF 600 2) [] :=
              setE_arr' BF rHP1 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl | rfl <;> decide, by simp [Ex.need]⟩
                ρ3 pc A1 hb3.1 (by simp [Ex.AllLe, Ex.eval, ρ3, setR, Fin.ext_iff, h2src, h2m, h2I]; omega)
                (hb3.2.2.2.2.2.2.2.2.2 rHP1) (src + m + k)
                (by simp [Ex.eval, ρ3, setR, Fin.ext_iff, h2src, h2m, h2I]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
            have r4b := copyBit1_spec (w := w) rHP1 rHP3 ρ4 pc A1
            have hP1 : ρ4 rHP1 = src + m + k := by simp [ρ4]
            have hP3 : ρ4 rHP3 = dst + m + k := by simp [ρ4, ρ3, setR, Fin.ext_iff]
            have hval : A1 1 (ρ4 rHP1) = dstMk.z ⟨k, hk⟩ := by
              rw [hP1, (hMkc1 ⟨k, hk⟩).2]; simp [dstMk, heisenbergMaskCliffordStep, hkt']
            rw [hval, hP3] at r4b
            have rBr := ifEqArr_spec BF (cb BF 600 2 + (2 * ρ4 rHP1 + 2 * ρ4 rHP3 + 10))
              rHI rCWT (by decide) (by decide)
              (.seq (.base (setE rHP1 (.add (.reg rHSrc) (.reg rHI)))) (copyBit1 rHP1 rHP3))
              (.seq (.base (setE rHP1 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rHI)))) (copyBit1 rHP1 rHP3))
              ρ3 ρ4 pc pc A1 A2 [] hb3.1 (hb3.2.2.2.2.2.2.2.2.2 rHI) (hb3.2.2.2.2.2.2.2.2.2 rCWT)
              hb3.2.1 hb3.2.2.1 hb4.2.1 hb4.2.2.1 (by
                have hNe : ρ3 rHI ≠ ρ3 rCWT := by simp [ρ3, setR, Fin.ext_iff, h2I, h2t, hkt]
                simp only [hNe, ↓reduceIte]
                exact arrRuns_out (r4a.seq r4b) (by simp))
            refine ⟨ρ4, hAgree_setR (by decide) _ _, hb4, rBr.mono ?_⟩
            rw [hP1, hP3]; unfold cb; omega
        obtain ⟨ρ4, hAg4, hb4, rZ⟩ := hZ
        have h4I : ρ4 rHI = k := by rw [← hAg4 rHI (by decide)]; simp [ρ3, setR, Fin.ext_iff, h2I]
        let ρ5 := setR ρ4 rHI (k + 1)
        have r5 : ArrRuns w (.base (.inc rHI)) ρ4 pc A2 ρ5 pc A2 1 [] := by
          have hi := Runs.inc (w := w) rHI ρ4 pc; rw [h4I] at hi; exact ArrRuns.of_base A2 hi
        have hb5 : HBound BF ρ5 := hBound_setR hb4 rHI (by decide) (k + 1) (by omega) (by decide)
        have hOnly : Arr1OnlyIn dst (dst + 2 * m) Ac A2 :=
          arr1OnlyIn_trans (arr1OnlyIn_setArr1If Ac _ (by omega) (by omega))
            (arr1OnlyIn_setArr1If A1 _ (by omega) (by omega))
        have hAgAll : HAgree [rHI, rHP1, rHP2, rHP3] ρc ρ5 := by
          intro x hx
          have hxI : x ≠ rHI := fun h => hx (by simp [h])
          have hx1 : x ≠ rHP1 := fun h => hx (by simp [h])
          have hx3 : x ≠ rHP3 := fun h => hx (by simp [h])
          calc ρc x = ρ1 x := by simp [ρ1, setR, hx3]
            _ = ρ2 x := hAg2 x (by simp [hx1])
            _ = ρ3 x := by simp [ρ3, setR, hx3]
            _ = ρ4 x := hAg4 x (by simp [hx1])
            _ = ρ5 x := by simp [ρ5, setR, hxI]
        refine ⟨ρ5, A2, hAgAll, hb5, by simp [ρ5], partialMask_step hk hpm, hOnly, ?_⟩
        have hAll := r1.seq (rX.seq (r3.seq (rZ.seq r5)))
        refine arrRuns_out (hAll.mono ?_) (by simp)
        unfold cb; omega)
      ρ p A hb ht hm hsrc hdst hMk hFr hmB
  exact ⟨ρ', A', hAg, hb', hMk', hOnly, hRun.mono (wireCost_le_cb3 hmB (by omega))⟩

/-- Spec for `copyMaskDelta`: copies `mk` at `src` to `dst` applying `applyMaskDelta a b t mk (dxt, dza, dzb)`. -/
private theorem copyMaskDelta_spec {w : List OutSym} {m : Nat} (BF : Nat)
    (src dst : Nat) (a b t : Fin m) (hab : a ≠ b) (dxt dza dzb : Bool) (mk : PauliMask m)
    (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hb : HBound BF ρ) (hm : ρ rHM = m)
    (hsrc : ρ rHSrc = src) (hdst : ρ rHDst = dst)
    (ha : ρ rCW1 = a.val) (hb' : ρ rCW2 = b.val) (ht : ρ rCWT = t.val)
    (hMk : MaskAt m src mk A) (hDisj : src + 2 * m ≤ dst)
    (hFr : FreshFrom dst A) (hdstB : dst + 2 * m ≤ BF) :
    let dstMk := applyMaskDelta a b t mk (dxt, dza, dzb)
    ∃ ρ' A', HAgree [rHI, rHWire, rHP1, rHP2, rHP3] ρ ρ' ∧ HBound BF ρ' ∧
      MaskAt m dst dstMk A' ∧
      Arr1OnlyIn dst (dst + 2 * m) A A' ∧
      ArrRuns w (copyMaskDelta dxt dza dzb) ρ p A ρ' p A' (cb BF 5000 3) [] := by
  intro dstMk
  have hmB : m ≤ BF := by omega
  obtain ⟨ρ', A', hAg, hb'', hMk', hOnly, hRun⟩ :=
    runWireCopyLoop (w := w) BF (cb BF 3500 2) (copyMaskDeltaWire dxt dza dzb) src dst mk dstMk hDisj
      (fun ρ0 => ρ0 rCW1 = a.val ∧ ρ0 rCW2 = b.val ∧ ρ0 rCWT = t.val)
      (fun _ _ hA ⟨h1, h2, h3⟩ =>
        ⟨by rw [← hA rCW1 (by decide), h1], by rw [← hA rCW2 (by decide), h2], by rw [← hA rCWT (by decide), h3]⟩)
      (fun k hk ρc pc Ac hbc ⟨hac, hbc', htc⟩ hmc hsrcc hdstc hIc _ hMkc hpm => by
        have hBF1 : BF + 1 ≤ (BF + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (BF + 1)
        let ρ1 := setR ρc rHP1 (src + k)
        have r1 : ArrRuns w (.base (setE rHP1 (.add (.reg rHSrc) (.reg rHI)))) ρc pc Ac ρ1 pc Ac (cb BF 600 2) [] :=
          setE_arr' BF rHP1 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
            ρc pc Ac hbc.1 (by simp [Ex.AllLe, Ex.eval, hsrcc, hIc]; omega) (hbc.2.2.2.2.2.2.2.2.2 rHP1)
            (src + k) (by simp [Ex.eval, hsrcc, hIc]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
        have hb1 : HBound BF ρ1 := hBound_setR hbc rHP1 (by decide) (src + k) (by omega) (by decide)
        let ρ2 := setR ρ1 rHP3 (dst + k)
        have r2 : ArrRuns w (.base (setE rHP3 (.add (.reg rHDst) (.reg rHI)))) ρ1 pc Ac ρ2 pc Ac (cb BF 600 2) [] :=
          setE_arr' BF rHP3 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
            ρ1 pc Ac hb1.1 (by simp [Ex.AllLe, Ex.eval, ρ1, setR, Fin.ext_iff, hdstc, hIc]; omega) (hb1.2.2.2.2.2.2.2.2.2 rHP3)
            (dst + k) (by simp [Ex.eval, ρ1, setR, Fin.ext_iff, hdstc, hIc]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
        have hb2 : HBound BF ρ2 := hBound_setR hb1 rHP3 (by decide) (dst + k) (by omega) (by decide)
        let A1 := setArr1If Ac (dst + k) (dstMk.x ⟨k, hk⟩)
        have hP1 : ρ2 rHP1 = src + k := by simp [ρ2, ρ1, setR, Fin.ext_iff]
        have hP3 : ρ2 rHP3 = dst + k := by simp [ρ2]
        have rX : ArrRuns w (ifEqArr rHI rCWT (flipOrCopy1 dxt rHP1 rHP3) (copyBit1 rHP1 rHP3))
            ρ2 pc Ac ρ2 pc A1 (cb BF 400 2) [] := by
          have rBr := ifEqArr_spec BF (2 * ρ2 rHP1 + 2 * ρ2 rHP3 + 10)
            rHI rCWT (by decide) (by decide) (flipOrCopy1 dxt rHP1 rHP3) (copyBit1 rHP1 rHP3)
            ρ2 ρ2 pc pc Ac A1 [] hb2.1 (hb2.2.2.2.2.2.2.2.2.2 rHI) (hb2.2.2.2.2.2.2.2.2.2 rCWT)
            hb2.2.1 hb2.2.2.1 hb2.2.1 hb2.2.2.1 (by
              by_cases hkt : k = t.val
              · have hkt' : (⟨k, hk⟩ : Fin m) = t := Fin.ext hkt
                have hEq : ρ2 rHI = ρ2 rCWT := by simp [ρ2, ρ1, setR, Fin.ext_iff, hIc, htc, hkt]
                simp only [hEq, ↓reduceIte]
                have rb := flipOrCopy1_spec (w := w) dxt rHP1 rHP3 ρ2 pc Ac
                have hval : xor (Ac 1 (ρ2 rHP1)) dxt = dstMk.x ⟨k, hk⟩ := by
                  rw [hP1, (hMkc ⟨k, hk⟩).1]; simp [dstMk, applyMaskDelta, hkt']
                rwa [hval, hP3] at rb
              · have hkt' : (⟨k, hk⟩ : Fin m) ≠ t := fun h => hkt (congrArg Fin.val h)
                have hNe : ρ2 rHI ≠ ρ2 rCWT := by simp [ρ2, ρ1, setR, Fin.ext_iff, hIc, htc, hkt]
                simp only [hNe, ↓reduceIte]
                have rb := copyBit1_spec (w := w) rHP1 rHP3 ρ2 pc Ac
                have hval : Ac 1 (ρ2 rHP1) = dstMk.x ⟨k, hk⟩ := by
                  rw [hP1, (hMkc ⟨k, hk⟩).1]; simp [dstMk, applyMaskDelta, hkt']
                rwa [hval, hP3] at rb)
          refine rBr.mono ?_; rw [hP1, hP3]; unfold cb; omega
        have hMkc1 : MaskAt m src mk A1 := maskAt_setArr1If_ge hMkc (by omega) _
        let ρ3 := setR ρ2 rHP1 (src + m + k)
        have r3 : ArrRuns w (.base (setE rHP1 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rHI)))) ρ2 pc A1 ρ3 pc A1 (cb BF 600 2) [] :=
          setE_arr' BF rHP1 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl | rfl <;> decide, by simp [Ex.need]⟩
            ρ2 pc A1 hb2.1 (by simp [Ex.AllLe, Ex.eval, ρ2, ρ1, setR, Fin.ext_iff, hsrcc, hmc, hIc]; omega)
            (hb2.2.2.2.2.2.2.2.2.2 rHP1) (src + m + k)
            (by simp [Ex.eval, ρ2, ρ1, setR, Fin.ext_iff, hsrcc, hmc, hIc]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
        have hb3 : HBound BF ρ3 := hBound_setR hb2 rHP1 (by decide) (src + m + k) (by omega) (by decide)
        let ρ4 := setR ρ3 rHP3 (dst + m + k)
        have r4 : ArrRuns w (.base (setE rHP3 (.add (.add (.reg rHDst) (.reg rHM)) (.reg rHI)))) ρ3 pc A1 ρ4 pc A1 (cb BF 600 2) [] :=
          setE_arr' BF rHP3 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl | rfl <;> decide, by simp [Ex.need]⟩
            ρ3 pc A1 hb3.1 (by simp [Ex.AllLe, Ex.eval, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hdstc, hmc, hIc]; omega)
            (hb3.2.2.2.2.2.2.2.2.2 rHP3) (dst + m + k)
            (by simp [Ex.eval, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hdstc, hmc, hIc]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
        have hb4 : HBound BF ρ4 := hBound_setR hb3 rHP3 (by decide) (dst + m + k) (by omega) (by decide)
        let A2 := setArr1If A1 (dst + m + k) (dstMk.z ⟨k, hk⟩)
        have hP1' : ρ4 rHP1 = src + m + k := by simp [ρ4, ρ3, setR, Fin.ext_iff]
        have hP3' : ρ4 rHP3 = dst + m + k := by simp [ρ4]
        have rZ : ArrRuns w (ifEqArr rHI rCW1 (flipOrCopy1 dza rHP1 rHP3)
            (ifEqArr rHI rCW2 (flipOrCopy1 dzb rHP1 rHP3) (copyBit1 rHP1 rHP3)))
            ρ4 pc A1 ρ4 pc A2 (cb BF 650 2) [] := by
          have rBr := ifEqArr_spec BF (cb BF 350 2)
            rHI rCW1 (by decide) (by decide) (flipOrCopy1 dza rHP1 rHP3)
            (ifEqArr rHI rCW2 (flipOrCopy1 dzb rHP1 rHP3) (copyBit1 rHP1 rHP3))
            ρ4 ρ4 pc pc A1 A2 [] hb4.1 (hb4.2.2.2.2.2.2.2.2.2 rHI) (hb4.2.2.2.2.2.2.2.2.2 rCW1)
            hb4.2.1 hb4.2.2.1 hb4.2.1 hb4.2.2.1 (by
              by_cases hka : k = a.val
              · have hka' : (⟨k, hk⟩ : Fin m) = a := Fin.ext hka
                have hEq : ρ4 rHI = ρ4 rCW1 := by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hIc, hac, hka]
                simp only [hEq, ↓reduceIte]
                have rb := flipOrCopy1_spec (w := w) dza rHP1 rHP3 ρ4 pc A1
                have hval : xor (A1 1 (ρ4 rHP1)) dza = dstMk.z ⟨k, hk⟩ := by
                  rw [hP1', (hMkc1 ⟨k, hk⟩).2]; simp [dstMk, applyMaskDelta, hka']
                rw [hval, hP3'] at rb
                refine rb.mono ?_; rw [hP1']; unfold cb; omega
              · have hka' : (⟨k, hk⟩ : Fin m) ≠ a := fun h => hka (congrArg Fin.val h)
                have hNe : ρ4 rHI ≠ ρ4 rCW1 := by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hIc, hac, hka]
                simp only [hNe, ↓reduceIte]
                have rBr2 := ifEqArr_spec BF (2 * ρ4 rHP1 + 2 * ρ4 rHP3 + 10)
                  rHI rCW2 (by decide) (by decide) (flipOrCopy1 dzb rHP1 rHP3) (copyBit1 rHP1 rHP3)
                  ρ4 ρ4 pc pc A1 A2 [] hb4.1 (hb4.2.2.2.2.2.2.2.2.2 rHI) (hb4.2.2.2.2.2.2.2.2.2 rCW2)
                  hb4.2.1 hb4.2.2.1 hb4.2.1 hb4.2.2.1 (by
                    by_cases hkb : k = b.val
                    · have hkb' : (⟨k, hk⟩ : Fin m) = b := Fin.ext hkb
                      have hEq2 : ρ4 rHI = ρ4 rCW2 := by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hIc, hbc', hkb]
                      simp only [hEq2, ↓reduceIte]
                      have rb := flipOrCopy1_spec (w := w) dzb rHP1 rHP3 ρ4 pc A1
                      have hval : xor (A1 1 (ρ4 rHP1)) dzb = dstMk.z ⟨k, hk⟩ := by
                        rw [hP1', (hMkc1 ⟨k, hk⟩).2]; simp [dstMk, applyMaskDelta, hkb', hab.symm]
                      rwa [hval, hP3'] at rb
                    · have hkb' : (⟨k, hk⟩ : Fin m) ≠ b := fun h => hkb (congrArg Fin.val h)
                      have hNe2 : ρ4 rHI ≠ ρ4 rCW2 := by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hIc, hbc', hkb]
                      simp only [hNe2, ↓reduceIte]
                      have rb := copyBit1_spec (w := w) rHP1 rHP3 ρ4 pc A1
                      have hval : A1 1 (ρ4 rHP1) = dstMk.z ⟨k, hk⟩ := by
                        rw [hP1', (hMkc1 ⟨k, hk⟩).2]; simp [dstMk, applyMaskDelta, hka', hkb']
                      rwa [hval, hP3'] at rb)
                refine rBr2.mono ?_; rw [hP1', hP3']; unfold cb; omega)
          refine rBr.mono ?_; unfold cb; omega
        have h4I : ρ4 rHI = k := by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hIc]
        let ρ5 := setR ρ4 rHI (k + 1)
        have r5 : ArrRuns w (.base (.inc rHI)) ρ4 pc A2 ρ5 pc A2 1 [] := by
          have hi := Runs.inc (w := w) rHI ρ4 pc; rw [h4I] at hi; exact ArrRuns.of_base A2 hi
        have hb5 : HBound BF ρ5 := hBound_setR hb4 rHI (by decide) (k + 1) (by omega) (by decide)
        have hOnly : Arr1OnlyIn dst (dst + 2 * m) Ac A2 :=
          arr1OnlyIn_trans (arr1OnlyIn_setArr1If Ac _ (by omega) (by omega))
            (arr1OnlyIn_setArr1If A1 _ (by omega) (by omega))
        have hAgAll : HAgree [rHI, rHP1, rHP2, rHP3] ρc ρ5 := by
          intro x hx
          have hxI : x ≠ rHI := fun h => hx (by simp [h])
          have hx1 : x ≠ rHP1 := fun h => hx (by simp [h])
          have hx3 : x ≠ rHP3 := fun h => hx (by simp [h])
          simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, hxI, hx1, hx3]
        refine ⟨ρ5, A2, hAgAll, hb5, by simp [ρ5], partialMask_step hk hpm, hOnly, ?_⟩
        have hAll := r1.seq (r2.seq (rX.seq (r3.seq (r4.seq (rZ.seq r5)))))
        refine arrRuns_out (hAll.mono ?_) (by simp)
        unfold cb; omega)
      ρ p A hb ⟨ha, hb', ht⟩ hm hsrc hdst hMk hFr hmB
  exact ⟨ρ', A', hAg, hb'', hMk', hOnly, hRun.mono (wireCost_le_cb3 hmB (by omega))⟩

/-- Spec for `copy4Deltas`: writes 4 masks at `dst, dst+2m, dst+4m, dst+6m` and advances `rHDst` by `8 * m`. -/
private theorem copy4Deltas_spec {w : List OutSym} {m : Nat} (BF : Nat)
    (src dst : Nat) (a b t : Fin m) (hab : a ≠ b)
    (d0 d1 d2 d3 : Bool × Bool × Bool) (mk : PauliMask m)
    (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hb : HBound BF ρ) (hm : ρ rHM = m) (hstr : ρ rHStride = 2 * m)
    (hsrc : ρ rHSrc = src) (hdst : ρ rHDst = dst)
    (ha : ρ rCW1 = a.val) (hb' : ρ rCW2 = b.val) (ht : ρ rCWT = t.val)
    (hMk : MaskAt m src mk A) (hDisj : src + 2 * m ≤ dst)
    (hFr : FreshFrom dst A) (hdstB : dst + 4 * (2 * m) ≤ BF) :
    ∃ ρ' A', HAgree [rHDst, rHI, rHWire, rHP1, rHP2, rHP3] ρ ρ' ∧ HBound BF ρ' ∧
      ρ' rHDst = dst + 4 * (2 * m) ∧
      MaskAt m dst (applyMaskDelta a b t mk d0) A' ∧
      MaskAt m (dst + 2 * m) (applyMaskDelta a b t mk d1) A' ∧
      MaskAt m (dst + 2 * (2 * m)) (applyMaskDelta a b t mk d2) A' ∧
      MaskAt m (dst + 3 * (2 * m)) (applyMaskDelta a b t mk d3) A' ∧
      Arr1OnlyIn dst (dst + 4 * (2 * m)) A A' ∧
      ArrRuns w (copy4Deltas d0 d1 d2 d3) ρ p A ρ' p A' (cb BF 25000 3) [] := by
  have hAdv : ∀ (off : Nat) (ρ0 : Regs NR) (A0 : Arrs),
      HBound BF ρ0 → ρ0 rHDst = off → ρ0 rHStride = 2 * m → off + 2 * m ≤ BF →
      ArrRuns w (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride))))
        ρ0 p A0 (setR ρ0 rHDst (off + 2 * m)) p A0 (cb BF 600 2) [] := by
    intro off ρ0 A0 hb0 hd0 hs0 hoffB
    exact setE_arr' BF rHDst (by decide) _
      ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
      ρ0 p A0 hb0.1 (by simp [Ex.AllLe, Ex.eval, hd0, hs0]; omega)
      (hb0.2.2.2.2.2.2.2.2.2 rHDst) (off + 2 * m) (by simp [Ex.eval, hd0, hs0])
      ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  -- 0th copy
  obtain ⟨ρ1, A1, hAg1, hb1, hM0, hO1, r0⟩ :=
    copyMaskDelta_spec BF src dst a b t hab d0.1 d0.2.1 d0.2.2 mk ρ p A
      hb hm hsrc hdst ha hb' ht hMk hDisj hFr (by omega)
  let ρ1' := setR ρ1 rHDst (dst + 2 * m)
  have r0' := hAdv dst ρ1 A1 hb1 (by rw [← hAg1 rHDst (by decide), hdst])
    (by rw [← hAg1 rHStride (by decide), hstr]) (by omega)
  have hb1' : HBound BF ρ1' := hBound_setR hb1 rHDst (by decide) (dst + 2 * m) (by omega) (by decide)
  have hMk1 : MaskAt m src mk A1 := maskAt_of_arr1OnlyIn hMk (Or.inl hDisj) hO1
  have hFr1 : FreshFrom (dst + 2 * m) A1 := freshFrom_of_arr1OnlyIn (freshFrom_mono hFr (by omega)) (Nat.le_refl _) hO1
  -- 1st copy
  obtain ⟨ρ2, A2, hAg2, hb2, hM1, hO2, r1⟩ :=
    copyMaskDelta_spec BF src (dst + 2 * m) a b t hab d1.1 d1.2.1 d1.2.2 mk ρ1' p A1
      hb1' (by simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rHM (by decide), hm])
      (by simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rHSrc (by decide), hsrc])
      (by simp [ρ1'])
      (by simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rCW1 (by decide), ha])
      (by simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rCW2 (by decide), hb'])
      (by simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rCWT (by decide), ht])
      hMk1 (by omega) hFr1 (by omega)
  let ρ2' := setR ρ2 rHDst (dst + 2 * (2 * m))
  have r1' : ArrRuns w (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride)))) ρ2 p A2 ρ2' p A2 (cb BF 600 2) [] := by
    have h := hAdv (dst + 2 * m) ρ2 A2 hb2 (by rw [← hAg2 rHDst (by decide)]; simp [ρ1'])
      (by rw [← hAg2 rHStride (by decide)]; simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rHStride (by decide), hstr]) (by omega)
    simpa [ρ2', show dst + 2 * m + 2 * m = dst + 2 * (2 * m) by omega] using h
  have hb2' : HBound BF ρ2' := hBound_setR hb2 rHDst (by decide) (dst + 2 * (2 * m)) (by omega) (by decide)
  have hMk2 : MaskAt m src mk A2 := maskAt_of_arr1OnlyIn hMk1 (Or.inl (by omega)) hO2
  have hFr2 : FreshFrom (dst + 2 * (2 * m)) A2 := freshFrom_of_arr1OnlyIn (freshFrom_mono hFr1 (by omega)) (by omega) hO2
  -- 2nd copy
  obtain ⟨ρ3, A3, hAg3, hb3, hM2, hO3, r2⟩ :=
    copyMaskDelta_spec BF src (dst + 2 * (2 * m)) a b t hab d2.1 d2.2.1 d2.2.2 mk ρ2' p A2
      hb2' (by simp [ρ2', setR, Fin.ext_iff]; rw [← hAg2 rHM (by decide)]; simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rHM (by decide), hm])
      (by simp [ρ2', setR, Fin.ext_iff]; rw [← hAg2 rHSrc (by decide)]; simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rHSrc (by decide), hsrc])
      (by simp [ρ2'])
      (by simp [ρ2', setR, Fin.ext_iff]; rw [← hAg2 rCW1 (by decide)]; simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rCW1 (by decide), ha])
      (by simp [ρ2', setR, Fin.ext_iff]; rw [← hAg2 rCW2 (by decide)]; simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rCW2 (by decide), hb'])
      (by simp [ρ2', setR, Fin.ext_iff]; rw [← hAg2 rCWT (by decide)]; simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rCWT (by decide), ht])
      hMk2 (by omega) hFr2 (by omega)
  let ρ3' := setR ρ3 rHDst (dst + 3 * (2 * m))
  have r2' : ArrRuns w (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride)))) ρ3 p A3 ρ3' p A3 (cb BF 600 2) [] := by
    have h := hAdv (dst + 2 * (2 * m)) ρ3 A3 hb3 (by rw [← hAg3 rHDst (by decide)]; simp [ρ2'])
      (by rw [← hAg3 rHStride (by decide)]; simp [ρ2', setR, Fin.ext_iff]; rw [← hAg2 rHStride (by decide)]; simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rHStride (by decide), hstr]) (by omega)
    simpa [ρ3', show dst + 2 * (2 * m) + 2 * m = dst + 3 * (2 * m) by omega] using h
  have hb3' : HBound BF ρ3' := hBound_setR hb3 rHDst (by decide) (dst + 3 * (2 * m)) (by omega) (by decide)
  have hMk3 : MaskAt m src mk A3 := maskAt_of_arr1OnlyIn hMk2 (Or.inl (by omega)) hO3
  have hFr3 : FreshFrom (dst + 3 * (2 * m)) A3 := freshFrom_of_arr1OnlyIn (freshFrom_mono hFr2 (by omega)) (by omega) hO3
  -- 3rd copy
  obtain ⟨ρ4, A4, hAg4, hb4, hM3, hO4, r3⟩ :=
    copyMaskDelta_spec BF src (dst + 3 * (2 * m)) a b t hab d3.1 d3.2.1 d3.2.2 mk ρ3' p A3
      hb3' (by simp [ρ3', setR, Fin.ext_iff]; rw [← hAg3 rHM (by decide)]; simp [ρ2', setR, Fin.ext_iff]; rw [← hAg2 rHM (by decide)]; simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rHM (by decide), hm])
      (by simp [ρ3', setR, Fin.ext_iff]; rw [← hAg3 rHSrc (by decide)]; simp [ρ2', setR, Fin.ext_iff]; rw [← hAg2 rHSrc (by decide)]; simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rHSrc (by decide), hsrc])
      (by simp [ρ3'])
      (by simp [ρ3', setR, Fin.ext_iff]; rw [← hAg3 rCW1 (by decide)]; simp [ρ2', setR, Fin.ext_iff]; rw [← hAg2 rCW1 (by decide)]; simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rCW1 (by decide), ha])
      (by simp [ρ3', setR, Fin.ext_iff]; rw [← hAg3 rCW2 (by decide)]; simp [ρ2', setR, Fin.ext_iff]; rw [← hAg2 rCW2 (by decide)]; simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rCW2 (by decide), hb'])
      (by simp [ρ3', setR, Fin.ext_iff]; rw [← hAg3 rCWT (by decide)]; simp [ρ2', setR, Fin.ext_iff]; rw [← hAg2 rCWT (by decide)]; simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rCWT (by decide), ht])
      hMk3 (by omega) hFr3 (by omega)
  let ρ4' := setR ρ4 rHDst (dst + 4 * (2 * m))
  have r3' : ArrRuns w (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride)))) ρ4 p A4 ρ4' p A4 (cb BF 600 2) [] := by
    have h := hAdv (dst + 3 * (2 * m)) ρ4 A4 hb4 (by rw [← hAg4 rHDst (by decide)]; simp [ρ3'])
      (by rw [← hAg4 rHStride (by decide)]; simp [ρ3', setR, Fin.ext_iff]; rw [← hAg3 rHStride (by decide)]; simp [ρ2', setR, Fin.ext_iff]; rw [← hAg2 rHStride (by decide)]; simp [ρ1', setR, Fin.ext_iff]; rw [← hAg1 rHStride (by decide), hstr]) (by omega)
    simpa [ρ4', show dst + 3 * (2 * m) + 2 * m = dst + 4 * (2 * m) by omega] using h
  have hb4' : HBound BF ρ4' := hBound_setR hb4 rHDst (by decide) (dst + 4 * (2 * m)) (by omega) (by decide)
  have hO24 : Arr1OnlyIn (dst + 2 * m) (dst + 4 * (2 * m)) A1 A4 :=
    arr1OnlyIn_trans (arr1OnlyIn_mono (Nat.le_refl _) (by omega) hO2)
      (arr1OnlyIn_trans (arr1OnlyIn_mono (by omega) (by omega) hO3) (arr1OnlyIn_mono (by omega) (by omega) hO4))
  have hO34 : Arr1OnlyIn (dst + 2 * (2 * m)) (dst + 4 * (2 * m)) A2 A4 :=
    arr1OnlyIn_trans (arr1OnlyIn_mono (Nat.le_refl _) (by omega) hO3) (arr1OnlyIn_mono (by omega) (by omega) hO4)
  have hOAll : Arr1OnlyIn dst (dst + 4 * (2 * m)) A A4 :=
    arr1OnlyIn_trans (arr1OnlyIn_mono (Nat.le_refl _) (by omega) hO1) (arr1OnlyIn_mono (by omega) (Nat.le_refl _) hO24)
  have hAgAll : HAgree [rHDst, rHI, rHWire, rHP1, rHP2, rHP3] ρ ρ4' := by
    intro x hx
    have hxd : x ≠ rHDst := fun h => hx (by simp [h])
    have hx' : x ∉ [rHI, rHWire, rHP1, rHP2, rHP3] := fun hm' => hx (by simp [hm'])
    calc ρ x = ρ1 x := hAg1 x hx'
      _ = ρ1' x := by simp [ρ1', setR, hxd]
      _ = ρ2 x := hAg2 x hx'
      _ = ρ2' x := by simp [ρ2', setR, hxd]
      _ = ρ3 x := hAg3 x hx'
      _ = ρ3' x := by simp [ρ3', setR, hxd]
      _ = ρ4 x := hAg4 x hx'
      _ = ρ4' x := by simp [ρ4', setR, hxd]
  refine ⟨ρ4', A4, hAgAll, hb4', by simp [ρ4'],
    maskAt_of_arr1OnlyIn hM0 (Or.inl (by omega)) hO24,
    maskAt_of_arr1OnlyIn hM1 (Or.inl (by omega)) hO34,
    maskAt_of_arr1OnlyIn hM2 (Or.inl (by omega)) hO4,
    hM3, hOAll, ?_⟩
  have hAll := r0.seq (r0'.seq (r1.seq (r1'.seq (r2.seq (r2'.seq (r3.seq r3'))))))
  have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  refine arrRuns_out (hAll.mono ?_) (by simp)
  unfold cb; omega

/-- Spec for `splitMaskOne`: expands `mk` at `src` into the exact 4 masks of `toffoliDelta4` at `dst`. -/
private theorem splitMaskOne_spec {w : List OutSym} {m : Nat} (BF : Nat)
    (src dst : Nat) (a b t : Fin m) (hab : a ≠ b) (mk : PauliMask m)
    (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hb : HBound BF ρ) (hm : ρ rHM = m) (hstr : ρ rHStride = 2 * m)
    (hsrc : ρ rHSrc = src) (hdst : ρ rHDst = dst)
    (ha : ρ rCW1 = a.val) (hb' : ρ rCW2 = b.val) (ht : ρ rCWT = t.val)
    (hMk : MaskAt m src mk A) (hDisj : src + 2 * m ≤ dst)
    (hFr : FreshFrom dst A) (hdstB : dst + 4 * (2 * m) ≤ BF) :
    let out4 := (toffoliDelta4 (mk.x a) (mk.x b) (mk.z t)).map (applyMaskDelta a b t mk)
    ∃ ρ' A', HAgree [rHDst, rHI, rHWire, rHP1, rHP2, rHP3] ρ ρ' ∧ HBound BF ρ' ∧
      ρ' rHDst = dst + 4 * (2 * m) ∧
      MaskListAt m dst out4 A' ∧
      Arr1OnlyIn dst (dst + 4 * (2 * m)) A A' ∧
      ArrRuns w splitMaskOne ρ p A ρ' p A' (cb BF 28000 3) [] := by
  intro out4
  let ρ1 := setR ρ rHP1 (src + a.val)
  have r1 : ArrRuns w (.base (setE rHP1 (.add (.reg rHSrc) (.reg rCW1)))) ρ p A ρ1 p A (cb BF 600 2) [] :=
    setE_arr' BF rHP1 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
      ρ p A hb.1 (by simp [Ex.AllLe, Ex.eval, hsrc, ha]; omega) (hb.2.2.2.2.2.2.2.2.2 rHP1)
      (src + a.val) (by simp [Ex.eval, hsrc, ha]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb1 : HBound BF ρ1 := hBound_setR hb rHP1 (by decide) (src + a.val) (by omega) (by decide)
  let ρ2 := setR ρ1 rHP2 (src + b.val)
  have r2 : ArrRuns w (.base (setE rHP2 (.add (.reg rHSrc) (.reg rCW2)))) ρ1 p A ρ2 p A (cb BF 600 2) [] :=
    setE_arr' BF rHP2 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
      ρ1 p A hb1.1 (by simp [Ex.AllLe, Ex.eval, ρ1, setR, Fin.ext_iff, hsrc, hb']; omega) (hb1.2.2.2.2.2.2.2.2.2 rHP2)
      (src + b.val) (by simp [Ex.eval, ρ1, setR, Fin.ext_iff, hsrc, hb']) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb2 : HBound BF ρ2 := hBound_setR hb1 rHP2 (by decide) (src + b.val) (by omega) (by decide)
  let ρ3 := setR ρ2 rHP3 (src + m + t.val)
  have r3 : ArrRuns w (.base (setE rHP3 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rCWT)))) ρ2 p A ρ3 p A (cb BF 600 2) [] :=
    setE_arr' BF rHP3 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl | rfl <;> decide, by simp [Ex.need]⟩
      ρ2 p A hb2.1 (by simp [Ex.AllLe, Ex.eval, ρ2, ρ1, setR, Fin.ext_iff, hsrc, hm, ht]; omega) (hb2.2.2.2.2.2.2.2.2.2 rHP3)
      (src + m + t.val) (by simp [Ex.eval, ρ2, ρ1, setR, Fin.ext_iff, hsrc, hm, ht]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb3 : HBound BF ρ3 := hBound_setR hb2 rHP3 (by decide) (src + m + t.val) (by omega) (by decide)
  have hP1 : ρ3 rHP1 = src + a.val := by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff]
  have hP2 : ρ3 rHP2 = src + b.val := by simp [ρ3, ρ2, setR, Fin.ext_iff]
  have hP3 : ρ3 rHP3 = src + m + t.val := by simp [ρ3]
  have hA1 : A 1 (ρ3 rHP1) = mk.x a := by rw [hP1]; exact (hMk a).1
  have hA2 : A 1 (ρ3 rHP2) = mk.x b := by rw [hP2]; exact (hMk b).1
  have hA3 : A 1 (ρ3 rHP3) = mk.z t := by rw [hP3]; exact (hMk t).2
  have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hBF1 : BF + 1 ≤ (BF + 1) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (BF + 1)
  have hML : ∀ (d0 d1 d2 d3 : Bool × Bool × Bool) (A' : Arrs),
      MaskAt m dst (applyMaskDelta a b t mk d0) A' →
      MaskAt m (dst + 2 * m) (applyMaskDelta a b t mk d1) A' →
      MaskAt m (dst + 2 * (2 * m)) (applyMaskDelta a b t mk d2) A' →
      MaskAt m (dst + 3 * (2 * m)) (applyMaskDelta a b t mk d3) A' →
      MaskListAt m dst ([d0, d1, d2, d3].map (applyMaskDelta a b t mk)) A' := by
    intro d0 d1 d2 d3 A' m0 m1 m2 m3 idx hidx
    match idx with
    | 0 => simpa using m0
    | 1 => simpa using m1
    | 2 => simpa using m2
    | 3 => simpa using m3
    | idx + 4 => simp at hidx; omega
  have hAgPre : HAgree [rHDst, rHI, rHWire, rHP1, rHP2, rHP3] ρ ρ3 := by
    intro x hx
    have h1 : x ≠ rHP1 := fun h => hx (by simp [h])
    have h2 : x ≠ rHP2 := fun h => hx (by simp [h])
    have h3 : x ≠ rHP3 := fun h => hx (by simp [h])
    simp [ρ3, ρ2, ρ1, setR, h1, h2, h3]
  have runLeaf : ∀ (d0 d1 d2 d3 : Bool × Bool × Bool),
      toffoliDelta4 (mk.x a) (mk.x b) (mk.z t) = [d0, d1, d2, d3] →
      ∃ ρ' A', HAgree [rHDst, rHI, rHWire, rHP1, rHP2, rHP3] ρ3 ρ' ∧ HBound BF ρ' ∧
        ρ' rHDst = dst + 4 * (2 * m) ∧
        MaskListAt m dst out4 A' ∧
        Arr1OnlyIn dst (dst + 4 * (2 * m)) A A' ∧
        ArrRuns w (copy4Deltas d0 d1 d2 d3) ρ3 p A ρ' p A' (cb BF 25000 3) [] := by
    intro d0 d1 d2 d3 htd
    obtain ⟨ρ', A', hAg, hb'', hD', m0, m1, m2, m3, hO, rC⟩ :=
      copy4Deltas_spec BF src dst a b t hab d0 d1 d2 d3 mk ρ3 p A hb3
        (by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff, hm])
        (by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff, hstr])
        (by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff, hsrc])
        (by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff, hdst])
        (by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff, ha])
        (by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff, hb'])
        (by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff, ht])
        hMk hDisj hFr hdstB
    refine ⟨ρ', A', hAg, hb'', hD', ?_, hO, rC⟩
    dsimp only [out4]; rw [htd]; exact hML d0 d1 d2 d3 A' m0 m1 m2 m3
  -- Dispatch on the 8 combinations of (mk.x a, mk.x b, mk.z t)
  cases hxa : mk.x a <;> cases hxb : mk.x b <;> cases hzt : mk.z t
  all_goals (
    rw [hxa] at hA1; rw [hxb] at hA2; rw [hzt] at hA3
    obtain ⟨ρ', A', hAg, hb'', hD', hML', hO, ⟨cL, hcL, heL⟩⟩ := runLeaf _ _ _ _ (by rw [hxa, hxb, hzt]; rfl)
    refine ⟨ρ', A', hAgree_trans hAgPre hAg, hb'', hD', hML', hO, ?_⟩
    unfold splitMaskOne
    refine arrRuns_out ((r1.seq (r2.seq (r3.seq (show ArrRuns w _ ρ3 p A ρ' p A' (cb BF 25200 3) [] from by
      first
      | exact ⟨_, by rw [hP1, hP2, hP3]; unfold cb at hcL ⊢; omega, ArrExec.ifBitT hA1 (ArrExec.ifBitT hA2 (ArrExec.ifBitT hA3 heL))⟩
      | exact ⟨_, by rw [hP1, hP2, hP3]; unfold cb at hcL ⊢; omega, ArrExec.ifBitT hA1 (ArrExec.ifBitT hA2 (ArrExec.ifBitF hA3 heL))⟩
      | exact ⟨_, by rw [hP1, hP2, hP3]; unfold cb at hcL ⊢; omega, ArrExec.ifBitT hA1 (ArrExec.ifBitF hA2 (ArrExec.ifBitT hA3 heL))⟩
      | exact ⟨_, by rw [hP1, hP2, hP3]; unfold cb at hcL ⊢; omega, ArrExec.ifBitT hA1 (ArrExec.ifBitF hA2 (ArrExec.ifBitF hA3 heL))⟩
      | exact ⟨_, by rw [hP1, hP2, hP3]; unfold cb at hcL ⊢; omega, ArrExec.ifBitF hA1 (ArrExec.ifBitT hA2 (ArrExec.ifBitT hA3 heL))⟩
      | exact ⟨_, by rw [hP1, hP2, hP3]; unfold cb at hcL ⊢; omega, ArrExec.ifBitF hA1 (ArrExec.ifBitT hA2 (ArrExec.ifBitF hA3 heL))⟩
      | exact ⟨_, by rw [hP1, hP2, hP3]; unfold cb at hcL ⊢; omega, ArrExec.ifBitF hA1 (ArrExec.ifBitF hA2 (ArrExec.ifBitT hA3 heL))⟩
      | exact ⟨_, by rw [hP1, hP2, hP3]; unfold cb at hcL ⊢; omega, ArrExec.ifBitF hA1 (ArrExec.ifBitF hA2 (ArrExec.ifBitF hA3 heL))⟩)))).mono (by unfold cb; omega)) (by simp)
  )

/-! ### 2.3 Outer Mask-List Loops (`scanActiveLoop`, `mapMasksCNOT`, `mapMasksH`, `mapMasksSplit`) -/

/-- Scan all `rHCount` masks at `rHBase` to check whether any mask has `x[a] || x[b] || z[t]`.
    Sets `rHAct := 1` if active, `0` if all commute. -/
def scanActiveBody : ArrStmt NR :=
  .seq (.base (setE rHP1 (.add (.reg rHSrc) (.reg rCW1))))
    (.seq (.base (setE rHP2 (.add (.reg rHSrc) (.reg rCW2))))
      (.seq (.base (setE rHP3 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rCWT))))
        (.seq (.ifBit 1 rHP1 (.base (setE rHAct (.const 1)))
            (.ifBit 1 rHP2 (.base (setE rHAct (.const 1)))
              (.ifBit 1 rHP3 (.base (setE rHAct (.const 1))) (.base .skip))))
          (.base (setE rHSrc (.add (.reg rHSrc) (.reg rHStride)))))))

def scanActiveLoop : ArrStmt NR :=
  .seq (.base (setE rHAct (.const 0)))
    (.seq (.base (setE rHSrc (.reg rHBase)))
      (.seq (.base (setE rHLoop (.reg rHCount)))
        (.whileDec rHLoop scanActiveBody)))

private theorem scanActiveLoop_spec {w : List OutSym} {m : Nat} (BF : Nat)
    (base : Nat) (a b t : Fin m) (ms : List (PauliMask m))
    (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hb : HBound BF ρ) (hm : ρ rHM = m) (hstr : ρ rHStride = 2 * m)
    (hba : ρ rHBase = base) (hcnt : ρ rHCount = ms.length)
    (ha : ρ rCW1 = a.val) (hb' : ρ rCW2 = b.val) (ht : ρ rCWT = t.val)
    (hML : MaskListAt m base ms A) (hEndB : base + ms.length * (2 * m) ≤ BF) :
    let act : Bool := ms.any (fun mk => !toffoliCommutesMask a b t mk)
    ∃ ρ', HAgree [rHAct, rHSrc, rHLoop, rHP1, rHP2, rHP3] ρ ρ' ∧ HBound BF ρ' ∧
      ρ' rHAct = (if act then 1 else 0) ∧
      ArrRuns w scanActiveLoop ρ p A ρ' p A (cb BF 5000 3) [] := by
  intro act
  have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hBF1 : BF + 1 ≤ (BF + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (BF + 1)
  have hcntB : ms.length ≤ BF := by rw [← hcnt]; exact hb.2.2.2.2.2.2.2.2.2 rHCount
  let ρ1 := setR ρ rHAct 0
  have r1 : ArrRuns w (.base (setE rHAct (.const 0))) ρ p A ρ1 p A (cb BF 600 2) [] :=
    setE_arr' BF rHAct (by decide) _ ⟨fun _ hr => by simp [Ex.regs] at hr, by simp [Ex.need]⟩
      ρ p A hb.1 (by simp [Ex.AllLe]) (hb.2.2.2.2.2.2.2.2.2 rHAct) 0 rfl ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb1 : HBound BF ρ1 := hBound_setR hb rHAct (by decide) 0 (Nat.zero_le _) (by decide)
  let ρ2 := setR ρ1 rHSrc base
  have r2 : ArrRuns w (.base (setE rHSrc (.reg rHBase))) ρ1 p A ρ2 p A (cb BF 600 2) [] :=
    setE_arr' BF rHSrc (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ1 p A hb1.1 (by simp [Ex.AllLe, ρ1, setR, Fin.ext_iff, hba]; omega) (hb1.2.2.2.2.2.2.2.2.2 rHSrc)
      base (by simp [Ex.eval, ρ1, setR, Fin.ext_iff, hba]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb2 : HBound BF ρ2 := hBound_setR hb1 rHSrc (by decide) base (by omega) (by decide)
  let ρ3 := setR ρ2 rHLoop ms.length
  have r3 : ArrRuns w (.base (setE rHLoop (.reg rHCount))) ρ2 p A ρ3 p A (cb BF 600 2) [] :=
    setE_arr' BF rHLoop (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ2 p A hb2.1 (by simp [Ex.AllLe, ρ2, ρ1, setR, Fin.ext_iff, hcnt]; omega) (hb2.2.2.2.2.2.2.2.2.2 rHLoop)
      ms.length (by simp [Ex.eval, ρ2, ρ1, setR, Fin.ext_iff, hcnt]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb3 : HBound BF ρ3 := hBound_setR hb2 rHLoop (by decide) ms.length hcntB (by decide)
  have hLoop : ∀ (rem : Nat) (hrem : rem ≤ ms.length) (ρc : Regs NR) (acc : Bool),
      HBound BF ρc → ρc rHM = m → ρc rHStride = 2 * m →
      ρc rCW1 = a.val → ρc rCW2 = b.val → ρc rCWT = t.val →
      ρc rHSrc = base + (ms.length - rem) * (2 * m) → ρc rHLoop = rem →
      ρc rHAct = (if acc then 1 else 0) →
      ∃ ρ', HAgree [rHAct, rHSrc, rHLoop, rHP1, rHP2, rHP3] ρc ρ' ∧ HBound BF ρ' ∧
        ρ' rHAct = (if (acc || (ms.drop (ms.length - rem)).any (fun mk => !toffoliCommutesMask a b t mk)) then 1 else 0) ∧
        ArrRuns w (.whileDec rHLoop scanActiveBody) ρc p A ρ' p A (rem * (cb BF 3100 2 + 3) + 2) [] := by
    intro rem
    induction rem with
    | zero =>
      intro _ ρc acc hbc _ _ _ _ _ _ hLc hAc
      have hdrop : ms.drop (ms.length - 0) = [] := List.drop_of_length_le (by omega)
      rw [hdrop]
      refine ⟨ρc, hAgree_refl _ _, hbc, by simpa using hAc, ⟨2, by omega, ArrExec.whileDecZ hLc⟩⟩
    | succ r ih =>
      intro hrem ρc acc hbc hmc hstrc hac hbc' htc hsrcc hLc hAc
      let idx := ms.length - (r + 1)
      have hidx : idx < ms.length := by omega
      let src := base + idx * (2 * m)
      have hsrcc' : ρc rHSrc = src := hsrcc
      have hsrcB : src + 2 * m ≤ BF := by
        have hmul : (idx + 1) * (2 * m) ≤ ms.length * (2 * m) := Nat.mul_le_mul_right _ hidx
        rw [Nat.succ_mul] at hmul; omega
      let mk := ms[idx]'hidx
      have hMk : MaskAt m src mk A := hML idx hidx
      let ρd := setR ρc rHLoop r
      have hbd : HBound BF ρd := hBound_setR hbc rHLoop (by decide) r (by omega) (by decide)
      let ρa := setR ρd rHP1 (src + a.val)
      have ra : ArrRuns w (.base (setE rHP1 (.add (.reg rHSrc) (.reg rCW1)))) ρd p A ρa p A (cb BF 600 2) [] :=
        setE_arr' BF rHP1 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
          ρd p A hbd.1 (by simp [Ex.AllLe, Ex.eval, ρd, setR, Fin.ext_iff, hsrcc', hac]; omega)
          (hbd.2.2.2.2.2.2.2.2.2 rHP1) (src + a.val)
          (by simp [Ex.eval, ρd, setR, Fin.ext_iff, hsrcc', hac]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
      have hba' : HBound BF ρa := hBound_setR hbd rHP1 (by decide) (src + a.val) (by omega) (by decide)
      let ρb := setR ρa rHP2 (src + b.val)
      have rb : ArrRuns w (.base (setE rHP2 (.add (.reg rHSrc) (.reg rCW2)))) ρa p A ρb p A (cb BF 600 2) [] :=
        setE_arr' BF rHP2 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
          ρa p A hba'.1 (by simp [Ex.AllLe, Ex.eval, ρa, ρd, setR, Fin.ext_iff, hsrcc', hbc']; omega)
          (hba'.2.2.2.2.2.2.2.2.2 rHP2) (src + b.val)
          (by simp [Ex.eval, ρa, ρd, setR, Fin.ext_iff, hsrcc', hbc']) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
      have hbb' : HBound BF ρb := hBound_setR hba' rHP2 (by decide) (src + b.val) (by omega) (by decide)
      let ρt := setR ρb rHP3 (src + m + t.val)
      have rt : ArrRuns w (.base (setE rHP3 (.add (.add (.reg rHSrc) (.reg rHM)) (.reg rCWT)))) ρb p A ρt p A (cb BF 600 2) [] :=
        setE_arr' BF rHP3 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl | rfl <;> decide, by simp [Ex.need]⟩
          ρb p A hbb'.1 (by simp [Ex.AllLe, Ex.eval, ρb, ρa, ρd, setR, Fin.ext_iff, hsrcc', hmc, htc]; omega)
          (hbb'.2.2.2.2.2.2.2.2.2 rHP3) (src + m + t.val)
          (by simp [Ex.eval, ρb, ρa, ρd, setR, Fin.ext_iff, hsrcc', hmc, htc]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
      have hbt' : HBound BF ρt := hBound_setR hbb' rHP3 (by decide) (src + m + t.val) (by omega) (by decide)
      have hP1 : ρt rHP1 = src + a.val := by simp [ρt, ρb, ρa, setR, Fin.ext_iff]
      have hP2 : ρt rHP2 = src + b.val := by simp [ρt, ρb, setR, Fin.ext_iff]
      have hP3 : ρt rHP3 = src + m + t.val := by simp [ρt]
      have hA1 : A 1 (ρt rHP1) = mk.x a := by rw [hP1]; exact (hMk a).1
      have hA2 : A 1 (ρt rHP2) = mk.x b := by rw [hP2]; exact (hMk b).1
      have hA3 : A 1 (ρt rHP3) = mk.z t := by rw [hP3]; exact (hMk t).2
      let acc' : Bool := acc || !toffoliCommutesMask a b t mk
      have hSet1 : ArrRuns w (.base (setE rHAct (.const 1))) ρt p A (setR ρt rHAct 1) p A (cb BF 600 2) [] :=
        setE_arr' BF rHAct (by decide) _ ⟨fun _ hr => by simp [Ex.regs] at hr, by simp [Ex.need]⟩
          ρt p A hbt'.1 (by simp [Ex.AllLe]; omega) (hbt'.2.2.2.2.2.2.2.2.2 rHAct) 1 rfl ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
      have hIf : ∃ ρu, HAgree [rHAct] ρt ρu ∧ HBound BF ρu ∧ ρu rHAct = (if acc' then 1 else 0) ∧
          ArrRuns w (.ifBit 1 rHP1 (.base (setE rHAct (.const 1)))
            (.ifBit 1 rHP2 (.base (setE rHAct (.const 1)))
              (.ifBit 1 rHP3 (.base (setE rHAct (.const 1))) (.base .skip))))
            ρt p A ρu p A (cb BF 650 2) [] := by
        cases hxa : mk.x a <;> cases hxb : mk.x b <;> cases hzt : mk.z t
        · rw [hxa] at hA1; rw [hxb] at hA2; rw [hzt] at hA3
          have hacc' : acc' = acc := by simp [acc', toffoliCommutesMask, hxa, hxb, hzt]
          refine ⟨ρt, hAgree_refl _ _, hbt', ?_, ⟨_, ?_, ArrExec.ifBitF hA1 (ArrExec.ifBitF hA2 (ArrExec.ifBitF hA3 (ArrExec.base (Exec.skip ρt p))))⟩⟩
          · rw [hacc']; simp [ρt, ρb, ρa, ρd, setR, Fin.ext_iff, hAc]
          · rw [hP1, hP2, hP3]; unfold cb; omega
        all_goals (
          rw [hxa] at hA1; rw [hxb] at hA2; rw [hzt] at hA3
          have hacc' : acc' = true := by simp [acc', toffoliCommutesMask, hxa, hxb, hzt]
          obtain ⟨c1, hc1, he1⟩ := hSet1
          refine ⟨setR ρt rHAct 1, hAgree_setR (by decide) _ _, hBound_setR hbt' rHAct (by decide) 1 (by omega) (by decide),
            by simp [hacc'], ?_⟩
          first
          | exact ⟨_, by rw [hP1]; unfold cb at hc1 ⊢; omega, ArrExec.ifBitT hA1 he1⟩
          | exact ⟨_, by rw [hP1, hP2]; unfold cb at hc1 ⊢; omega, ArrExec.ifBitF hA1 (ArrExec.ifBitT hA2 he1)⟩
          | exact ⟨_, by rw [hP1, hP2, hP3]; unfold cb at hc1 ⊢; omega, ArrExec.ifBitF hA1 (ArrExec.ifBitF hA2 (ArrExec.ifBitT hA3 he1))⟩
        )
      obtain ⟨ρu, hAgu, hbu, hAu, rIf⟩ := hIf
      have husrc : ρu rHSrc = src := by rw [← hAgu rHSrc (by decide)]; simp [ρt, ρb, ρa, ρd, setR, Fin.ext_iff, hsrcc']
      have hustr : ρu rHStride = 2 * m := by rw [← hAgu rHStride (by decide)]; simp [ρt, ρb, ρa, ρd, setR, Fin.ext_iff, hstrc]
      let ρv := setR ρu rHSrc (src + 2 * m)
      have rv : ArrRuns w (.base (setE rHSrc (.add (.reg rHSrc) (.reg rHStride)))) ρu p A ρv p A (cb BF 600 2) [] :=
        setE_arr' BF rHSrc (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
          ρu p A hbu.1 (by simp [Ex.AllLe, Ex.eval, husrc, hustr]; omega) (hbu.2.2.2.2.2.2.2.2.2 rHSrc)
          (src + 2 * m) (by simp [Ex.eval, husrc, hustr]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
      have hbv : HBound BF ρv := hBound_setR hbu rHSrc (by decide) (src + 2 * m) hsrcB (by decide)
      have hvsrc : ρv rHSrc = base + (ms.length - r) * (2 * m) := by
        simp only [ρv, setR_same, src]
        have heq : idx + 1 = ms.length - r := by omega
        rw [← heq, Nat.succ_mul idx (2 * m), ← Nat.add_assoc]
      obtain ⟨ρf, hAgf, hbf, hAf, rRest⟩ :=
        ih (by omega) ρv acc' hbv
          (by simp [ρv, setR, Fin.ext_iff]; rw [← hAgu rHM (by decide)]; simp [ρt, ρb, ρa, ρd, setR, Fin.ext_iff, hmc])
          (by simp [ρv, setR, Fin.ext_iff]; rw [← hAgu rHStride (by decide)]; simp [ρt, ρb, ρa, ρd, setR, Fin.ext_iff, hstrc])
          (by simp [ρv, setR, Fin.ext_iff]; rw [← hAgu rCW1 (by decide)]; simp [ρt, ρb, ρa, ρd, setR, Fin.ext_iff, hac])
          (by simp [ρv, setR, Fin.ext_iff]; rw [← hAgu rCW2 (by decide)]; simp [ρt, ρb, ρa, ρd, setR, Fin.ext_iff, hbc'])
          (by simp [ρv, setR, Fin.ext_iff]; rw [← hAgu rCWT (by decide)]; simp [ρt, ρb, ρa, ρd, setR, Fin.ext_iff, htc])
          hvsrc
          (by simp [ρv, setR, Fin.ext_iff]; rw [← hAgu rHLoop (by decide)]; simp [ρt, ρb, ρa, ρd, setR, Fin.ext_iff])
          (by simp [ρv, setR, Fin.ext_iff, hAu])
      have hBody := ra.seq (rb.seq (rt.seq (rIf.seq rv)))
      have hBody' : ArrRuns w scanActiveBody ρd p A ρv p A (cb BF 3100 2) [] :=
        arrRuns_out (hBody.mono (by unfold cb; omega)) (by simp)
      obtain ⟨c1, hc1, he1⟩ := hBody'
      obtain ⟨c2, hc2, he2⟩ := rRest
      have hDropStep : ms.drop idx = mk :: ms.drop (ms.length - r) := by
        rw [List.drop_eq_getElem_cons hidx, show idx + 1 = ms.length - r by omega]
      have hBoolEq : (acc' || (ms.drop (ms.length - r)).any (fun mk => !toffoliCommutesMask a b t mk)) =
          (acc || (ms.drop idx).any (fun mk => !toffoliCommutesMask a b t mk)) := by
        rw [hDropStep, List.any_cons]; simp [acc', Bool.or_assoc]
      have hAgAll : HAgree [rHAct, rHSrc, rHLoop, rHP1, rHP2, rHP3] ρc ρf := by
        intro x hx
        have h1 : x ≠ rHAct := fun h => hx (by simp [h])
        have h2 : x ≠ rHSrc := fun h => hx (by simp [h])
        have h3 : x ≠ rHLoop := fun h => hx (by simp [h])
        have h4 : x ≠ rHP1 := fun h => hx (by simp [h])
        have h5 : x ≠ rHP2 := fun h => hx (by simp [h])
        have h6 : x ≠ rHP3 := fun h => hx (by simp [h])
        calc ρc x = ρt x := by simp [ρt, ρb, ρa, ρd, setR, h3, h4, h5, h6]
          _ = ρu x := hAgu x (by simp [h1])
          _ = ρv x := by simp [ρv, setR, h2]
          _ = ρf x := hAgf x hx
      refine ⟨ρf, hAgAll, hbf, by simpa [idx, hBoolEq] using hAf,
        ⟨2 + c1 + 1 + c2, ?_, ArrExec.whileDecS hLc he1 he2⟩⟩
      have hmul : (r + 1) * (cb BF 3100 2 + 3) = r * (cb BF 3100 2 + 3) + (cb BF 3100 2 + 3) := Nat.succ_mul _ _
      omega
  obtain ⟨ρf, hAgf, hbf, hAf, rLoop⟩ :=
    hLoop ms.length (Nat.le_refl _) ρ3 false hb3
      (by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff, hm])
      (by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff, hstr])
      (by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff, ha])
      (by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff, hb'])
      (by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff, ht])
      (by simp [ρ3, ρ2, setR, Fin.ext_iff])
      (by simp [ρ3])
      (by simp [ρ3, ρ2, ρ1, setR, Fin.ext_iff])
  have hAgAll : HAgree [rHAct, rHSrc, rHLoop, rHP1, rHP2, rHP3] ρ ρf := by
    intro x hx
    have h1 : x ≠ rHAct := fun h => hx (by simp [h])
    have h2 : x ≠ rHSrc := fun h => hx (by simp [h])
    have h3 : x ≠ rHLoop := fun h => hx (by simp [h])
    calc ρ x = ρ3 x := by simp [ρ3, ρ2, ρ1, setR, h1, h2, h3]
      _ = ρf x := hAgf x hx
  have hAll := r1.seq (r2.seq (r3.seq rLoop))
  refine ⟨ρf, hAgAll, hbf, by simpa [act] using hAf, arrRuns_out (hAll.mono ?_) (by simp)⟩
  have hmul : ms.length * (cb BF 3100 2 + 3) ≤ BF * (cb BF 3100 2 + 3) := Nat.mul_le_mul_right _ hcntB
  have hBF_mul : BF * (BF + 1) ^ 2 ≤ (BF + 1) ^ 3 := by
    calc BF * (BF + 1) ^ 2 ≤ (BF + 1) * (BF + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (BF + 1) ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hBF_le : BF ≤ (BF + 1) ^ 3 := Nat.le_trans (by omega) (Nat.le_self_pow (by decide : 3 ≠ 0) (BF + 1))
  have h1_le : 1 ≤ (BF + 1) ^ 3 := Nat.one_le_pow 3 (BF + 1) (by omega)
  unfold cb at hmul ⊢
  have hdist : BF * (3100 * (BF + 1) ^ 2 + 3) = 3100 * (BF * (BF + 1) ^ 2) + 3 * BF := by
    rw [Nat.mul_add, Nat.mul_comm BF (3100 * _), Nat.mul_assoc, Nat.mul_comm ((BF + 1) ^ 2) BF, Nat.mul_comm BF 3]
  omega

/-- Map `rHCount` masks at `rHBase` into fresh `rHFree` via `CNOT(rCW1, rCWT)`, updating `rHBase` and `rHFree`. -/
def mapMasksCNOT : ArrStmt NR :=
  .seq (.base (setE rHNewBase (.reg rHFree)))
    (.seq (.base (setE rHSrc (.reg rHBase)))
      (.seq (.base (setE rHDst (.reg rHFree)))
        (.seq (.base (setE rHLoop (.reg rHCount)))
          (.seq (.whileDec rHLoop
              (.seq copyMaskCNOT
                (.seq (.base (setE rHSrc (.add (.reg rHSrc) (.reg rHStride))))
                  (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride)))))))
            (.seq (.base (setE rHBase (.reg rHNewBase)))
              (.base (setE rHFree (.reg rHDst))))))))

/-- Map `rHCount` masks at `rHBase` into fresh `rHFree` via `H(rCWT)`, updating `rHBase` and `rHFree`. -/
def mapMasksH : ArrStmt NR :=
  .seq (.base (setE rHNewBase (.reg rHFree)))
    (.seq (.base (setE rHSrc (.reg rHBase)))
      (.seq (.base (setE rHDst (.reg rHFree)))
        (.seq (.base (setE rHLoop (.reg rHCount)))
          (.seq (.whileDec rHLoop
              (.seq copyMaskH
                (.seq (.base (setE rHSrc (.add (.reg rHSrc) (.reg rHStride))))
                  (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride)))))))
            (.seq (.base (setE rHBase (.reg rHNewBase)))
              (.base (setE rHFree (.reg rHDst))))))))

/-- Split `rHCount` masks at `rHBase` into `4 * rHCount` masks at fresh `rHFree`,
    updating `rHBase`, `rHFree`, and `rHCount`. -/
def mapMasksSplit : ArrStmt NR :=
  .seq (.base (setE rHNewBase (.reg rHFree)))
    (.seq (.base (setE rHNewCnt (.add (.add (.reg rHCount) (.reg rHCount)) (.add (.reg rHCount) (.reg rHCount)))))
      (.seq (.base (setE rHSrc (.reg rHBase)))
        (.seq (.base (setE rHDst (.reg rHFree)))
          (.seq (.base (setE rHLoop (.reg rHCount)))
            (.seq (.whileDec rHLoop
                (.seq splitMaskOne
                  (.base (setE rHSrc (.add (.reg rHSrc) (.reg rHStride))))))
              (.seq (.base (setE rHBase (.reg rHNewBase)))
                (.seq (.base (setE rHFree (.reg rHDst)))
                  (.base (setE rHCount (.reg rHNewCnt))))))))))

/-- Spec for `mapMasksCNOT`: maps all `ms` at `base` into `free` via `CNOT(a, t)`. -/
private theorem mapMasksCNOT_spec {w : List OutSym} {m : Nat} (BF : Nat)
    (base free : Nat) (a t : Fin m) (hat : a ≠ t) (ms : List (PauliMask m))
    (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hb : HBound BF ρ) (hm : ρ rHM = m) (hstr : ρ rHStride = 2 * m)
    (hba : ρ rHBase = base) (hfr : ρ rHFree = free) (hcnt : ρ rHCount = ms.length)
    (ha : ρ rCW1 = a.val) (ht : ρ rCWT = t.val)
    (hML : MaskListAt m base ms A) (hDisj : base + ms.length * (2 * m) ≤ free)
    (hFr : FreshFrom free A) (hEndB : free + ms.length * (2 * m) ≤ BF) :
    let ms' := ms.map (heisenbergMaskCliffordStep (.cnot a t hat))
    ∃ ρ' A', HAgree [rHBase, rHFree, rHNewBase, rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] ρ ρ' ∧
      HBound BF ρ' ∧
      ρ' rHBase = free ∧ ρ' rHFree = free + ms.length * (2 * m) ∧
      MaskListAt m free ms' A' ∧
      FreshFrom (free + ms.length * (2 * m)) A' ∧
      Arr1OnlyIn free (free + ms.length * (2 * m)) A A' ∧
      ArrRuns w mapMasksCNOT ρ p A ρ' p A' (cb BF 12000 4) [] := by
  intro ms'
  have hcntB : ms.length ≤ BF := by rw [← hcnt]; exact hb.2.2.2.2.2.2.2.2.2 rHCount
  let ρ1 := setR ρ rHNewBase free
  have r1 : ArrRuns w (.base (setE rHNewBase (.reg rHFree))) ρ p A ρ1 p A (cb BF 600 2) [] :=
    setE_arr' BF rHNewBase (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ p A hb.1 (by simp [Ex.AllLe, hfr]; omega) (hb.2.2.2.2.2.2.2.2.2 rHNewBase) free (by simp [Ex.eval, hfr]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb1 : HBound BF ρ1 := hBound_setR hb rHNewBase (by decide) free (by omega) (by decide)
  let ρ2 := setR ρ1 rHSrc base
  have r2 : ArrRuns w (.base (setE rHSrc (.reg rHBase))) ρ1 p A ρ2 p A (cb BF 600 2) [] :=
    setE_arr' BF rHSrc (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ1 p A hb1.1 (by simp [Ex.AllLe, ρ1, setR, Fin.ext_iff, hba]; omega) (hb1.2.2.2.2.2.2.2.2.2 rHSrc) base (by simp [Ex.eval, ρ1, setR, Fin.ext_iff, hba]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb2 : HBound BF ρ2 := hBound_setR hb1 rHSrc (by decide) base (by omega) (by decide)
  let ρ3 := setR ρ2 rHDst free
  have r3 : ArrRuns w (.base (setE rHDst (.reg rHFree))) ρ2 p A ρ3 p A (cb BF 600 2) [] :=
    setE_arr' BF rHDst (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ2 p A hb2.1 (by simp [Ex.AllLe, ρ2, ρ1, setR, Fin.ext_iff, hfr]; omega) (hb2.2.2.2.2.2.2.2.2.2 rHDst) free (by simp [Ex.eval, ρ2, ρ1, setR, Fin.ext_iff, hfr]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb3 : HBound BF ρ3 := hBound_setR hb2 rHDst (by decide) free (by omega) (by decide)
  let ρ4 := setR ρ3 rHLoop ms.length
  have r4 : ArrRuns w (.base (setE rHLoop (.reg rHCount))) ρ3 p A ρ4 p A (cb BF 600 2) [] :=
    setE_arr' BF rHLoop (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ3 p A hb3.1 (by simp [Ex.AllLe, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hcnt]; omega) (hb3.2.2.2.2.2.2.2.2.2 rHLoop) ms.length (by simp [Ex.eval, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hcnt]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb4 : HBound BF ρ4 := hBound_setR hb3 rHLoop (by decide) ms.length hcntB (by decide)
  have hLoop : ∀ (rem : Nat) (hrem : rem ≤ ms.length) (ρc : Regs NR) (Ac : Arrs),
      HBound BF ρc → ρc rHM = m → ρc rHStride = 2 * m →
      ρc rCW1 = a.val → ρc rCWT = t.val →
      ρc rHSrc = base + (ms.length - rem) * (2 * m) →
      ρc rHDst = free + (ms.length - rem) * (2 * m) →
      ρc rHLoop = rem →
      MaskListAt m base ms Ac →
      (∀ k (hk : k < ms.length - rem), MaskAt m (free + k * (2 * m)) (ms'[k]'(by simp [ms']; omega)) Ac) →
      FreshFrom (free + (ms.length - rem) * (2 * m)) Ac →
      ∃ ρ' A', HAgree [rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] ρc ρ' ∧ HBound BF ρ' ∧
        ρ' rHDst = free + ms.length * (2 * m) ∧
        MaskListAt m free ms' A' ∧
        FreshFrom (free + ms.length * (2 * m)) A' ∧
        Arr1OnlyIn (free + (ms.length - rem) * (2 * m)) (free + ms.length * (2 * m)) Ac A' ∧
        ArrRuns w (.whileDec rHLoop
          (.seq copyMaskCNOT
            (.seq (.base (setE rHSrc (.add (.reg rHSrc) (.reg rHStride))))
              (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride)))))))
          ρc p Ac ρ' p A' (rem * (cb BF 7500 3 + 3) + 2) [] := by
    intro rem
    induction rem with
    | zero =>
      intro _ ρc Ac hbc _ _ _ _ _ hdstc hLc _ hDone hFrc
      simp only [Nat.sub_zero] at hdstc hDone hFrc
      refine ⟨ρc, Ac, hAgree_refl _ _, hbc, hdstc, ?_, hFrc, arr1OnlyIn_refl _ _ _, ⟨2, by omega, ArrExec.whileDecZ hLc⟩⟩
      intro k hk; exact hDone k (by simp [ms'] at hk; exact hk)
    | succ r ih =>
      intro hrem ρc Ac hbc hmc hstrc hac htc hsrcc hdstc hLc hMLc hDone hFrc
      let idx := ms.length - (r + 1)
      have hidx : idx < ms.length := by omega
      let src := base + idx * (2 * m)
      let dst := free + idx * (2 * m)
      have hsrcc' : ρc rHSrc = src := hsrcc
      have hdstc' : ρc rHDst = dst := hdstc
      have hmul_idx : (idx + 1) * (2 * m) ≤ ms.length * (2 * m) := Nat.mul_le_mul_right _ hidx
      rw [Nat.succ_mul] at hmul_idx
      let ρd := setR ρc rHLoop r
      have hbd : HBound BF ρd := hBound_setR hbc rHLoop (by decide) r (by omega) (by decide)
      obtain ⟨ρn, An, hAg1, hbn, hMkn, hOnly1, rCopy⟩ :=
        copyMaskCNOT_spec BF src dst a t hat (ms[idx]'hidx) ρd p Ac hbd
          (by simp [ρd, setR, Fin.ext_iff, hmc]) (by simp [ρd, setR, Fin.ext_iff, hsrcc'])
          (by simp [ρd, setR, Fin.ext_iff, hdstc']) (by simp [ρd, setR, Fin.ext_iff, hac])
          (by simp [ρd, setR, Fin.ext_iff, htc]) (hMLc idx hidx) (by omega) hFrc (by omega)
      have hnsrc : ρn rHSrc = src := by rw [← hAg1 rHSrc (by decide)]; simp [ρd, setR, Fin.ext_iff, hsrcc']
      have hndst : ρn rHDst = dst := by rw [← hAg1 rHDst (by decide)]; simp [ρd, setR, Fin.ext_iff, hdstc']
      have hnstr : ρn rHStride = 2 * m := by rw [← hAg1 rHStride (by decide)]; simp [ρd, setR, Fin.ext_iff, hstrc]
      let ρn1 := setR ρn rHSrc (src + 2 * m)
      have rS : ArrRuns w (.base (setE rHSrc (.add (.reg rHSrc) (.reg rHStride)))) ρn p An ρn1 p An (cb BF 600 2) [] :=
        setE_arr' BF rHSrc (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
          ρn p An hbn.1 (by simp [Ex.AllLe, Ex.eval, hnsrc, hnstr]; omega) (hbn.2.2.2.2.2.2.2.2.2 rHSrc) (src + 2 * m) (by simp [Ex.eval, hnsrc, hnstr]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
      have hbn1 : HBound BF ρn1 := hBound_setR hbn rHSrc (by decide) (src + 2 * m) (by omega) (by decide)
      let ρn2 := setR ρn1 rHDst (dst + 2 * m)
      have rD : ArrRuns w (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride)))) ρn1 p An ρn2 p An (cb BF 600 2) [] :=
        setE_arr' BF rHDst (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
          ρn1 p An hbn1.1 (by simp [Ex.AllLe, Ex.eval, ρn1, setR, Fin.ext_iff, hndst, hnstr]; omega) (hbn1.2.2.2.2.2.2.2.2.2 rHDst) (dst + 2 * m) (by simp [Ex.eval, ρn1, setR, Fin.ext_iff, hndst, hnstr]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
      have hbn2 : HBound BF ρn2 := hBound_setR hbn1 rHDst (by decide) (dst + 2 * m) (by omega) (by decide)
      have hstepIdx : idx + 1 = ms.length - r := by omega
      have hsrcNext : src + 2 * m = base + (ms.length - r) * (2 * m) := by
        dsimp only [src]; rw [← hstepIdx, Nat.succ_mul idx (2 * m), ← Nat.add_assoc]
      have hdstNext : dst + 2 * m = free + (ms.length - r) * (2 * m) := by
        dsimp only [dst]; rw [← hstepIdx, Nat.succ_mul idx (2 * m), ← Nat.add_assoc]
      have hMLn : MaskListAt m base ms An := maskListAt_of_arr1OnlyIn hMLc (by omega) hOnly1
      have hFrn : FreshFrom (free + (ms.length - r) * (2 * m)) An := by
        rw [← hdstNext]; exact freshFrom_of_arr1OnlyIn (freshFrom_mono hFrc (by omega)) (Nat.le_refl _) hOnly1
      have hDonen : ∀ k (hk : k < ms.length - r), MaskAt m (free + k * (2 * m)) (ms'[k]'(by simp [ms']; omega)) An := by
        intro k hk
        by_cases hki : k = idx
        · subst hki; simpa [ms', dst] using hMkn
        · have hklt : k < idx := by omega
          have hmk := hDone k hklt
          apply maskAt_of_arr1OnlyIn hmk _ hOnly1
          left
          have hm : (k + 1) * (2 * m) ≤ idx * (2 * m) := Nat.mul_le_mul_right _ hklt
          rw [Nat.succ_mul] at hm; omega
      obtain ⟨ρf, Af, hAg2, hbf, hdstf, hMLf, hFrf, hOnly2, rRest⟩ :=
        ih (by omega) ρn2 An hbn2
          (by simp [ρn2, ρn1, setR, Fin.ext_iff]; rw [← hAg1 rHM (by decide)]; simp [ρd, setR, Fin.ext_iff, hmc])
          (by simp [ρn2, ρn1, setR, Fin.ext_iff]; exact hnstr)
          (by simp [ρn2, ρn1, setR, Fin.ext_iff]; rw [← hAg1 rCW1 (by decide)]; simp [ρd, setR, Fin.ext_iff, hac])
          (by simp [ρn2, ρn1, setR, Fin.ext_iff]; rw [← hAg1 rCWT (by decide)]; simp [ρd, setR, Fin.ext_iff, htc])
          (by simp [ρn2, ρn1, setR, Fin.ext_iff, hsrcNext])
          (by simp [ρn2, setR_same, hdstNext])
          (by simp [ρn2, ρn1, setR, Fin.ext_iff]; rw [← hAg1 rHLoop (by decide)]; simp [ρd])
          hMLn hDonen hFrn
      have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      have hBody : ArrRuns w (.seq copyMaskCNOT (.seq (.base (setE rHSrc (.add (.reg rHSrc) (.reg rHStride)))) (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride))))))
          ρd p Ac ρn2 p An (cb BF 7500 3) [] :=
        arrRuns_out ((rCopy.seq (rS.seq rD)).mono (by unfold cb; omega)) (by simp)
      obtain ⟨c1, hc1, he1⟩ := hBody
      obtain ⟨c2, hc2, he2⟩ := rRest
      have hAgAll : HAgree [rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] ρc ρf := by
        intro x hx
        have hs : x ≠ rHSrc := fun h => hx (by simp [h])
        have hd : x ≠ rHDst := fun h => hx (by simp [h])
        have hl : x ≠ rHLoop := fun h => hx (by simp [h])
        have hx' : x ∉ [rHI, rHWire, rHP1, rHP2, rHP3] := fun hm' => hx (by simp [hm'])
        calc ρc x = ρd x := by simp [ρd, setR, hl]
          _ = ρn x := hAg1 x hx'
          _ = ρn2 x := by simp [ρn2, ρn1, setR, hs, hd]
          _ = ρf x := hAg2 x hx
      have hOnlyAll : Arr1OnlyIn dst (free + ms.length * (2 * m)) Ac Af :=
        arr1OnlyIn_trans (arr1OnlyIn_mono (Nat.le_refl _) (by omega) hOnly1)
          (arr1OnlyIn_mono (by rw [← hdstNext]; omega) (Nat.le_refl _) hOnly2)
      refine ⟨ρf, Af, hAgAll, hbf, hdstf, hMLf, hFrf, hOnlyAll, ⟨2 + c1 + 1 + c2, ?_, ArrExec.whileDecS hLc he1 he2⟩⟩
      have hmul : (r + 1) * (cb BF 7500 3 + 3) = r * (cb BF 7500 3 + 3) + (cb BF 7500 3 + 3) := Nat.succ_mul _ _
      omega
  obtain ⟨ρ5, A5, hAg5, hb5, hdst5, hML5, hFr5, hOnly5, rLoop⟩ :=
    hLoop ms.length (Nat.le_refl _) ρ4 A hb4
      (by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hm])
      (by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hstr])
      (by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, ha])
      (by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, ht])
      (by simp [ρ4, ρ3, ρ2, setR, Fin.ext_iff])
      (by simp [ρ4, ρ3, setR, Fin.ext_iff])
      (by simp [ρ4]) hML (fun _ hk => by omega) (by simpa using hFr)
  have h5nb : ρ5 rHNewBase = free := by rw [← hAg5 rHNewBase (by decide)]; simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff]
  let ρ6 := setR ρ5 rHBase free
  have r6 : ArrRuns w (.base (setE rHBase (.reg rHNewBase))) ρ5 p A5 ρ6 p A5 (cb BF 600 2) [] :=
    setE_arr' BF rHBase (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ5 p A5 hb5.1 (by simp [Ex.AllLe, h5nb]; omega) (hb5.2.2.2.2.2.2.2.2.2 rHBase) free (by simp [Ex.eval, h5nb]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb6 : HBound BF ρ6 := hBound_setR hb5 rHBase (by decide) free (by omega) (by decide)
  let ρ7 := setR ρ6 rHFree (free + ms.length * (2 * m))
  have r7 : ArrRuns w (.base (setE rHFree (.reg rHDst))) ρ6 p A5 ρ7 p A5 (cb BF 600 2) [] :=
    setE_arr' BF rHFree (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ6 p A5 hb6.1 (by simp [Ex.AllLe, ρ6, setR, Fin.ext_iff, hdst5]; omega) (hb6.2.2.2.2.2.2.2.2.2 rHFree)
      (free + ms.length * (2 * m)) (by simp [Ex.eval, ρ6, setR, Fin.ext_iff, hdst5]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb7 : HBound BF ρ7 := hBound_setR hb6 rHFree (by decide) (free + ms.length * (2 * m)) hEndB (by decide)
  have hAgAll : HAgree [rHBase, rHFree, rHNewBase, rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] ρ ρ7 := by
    intro x hx
    have hnb : x ≠ rHNewBase := fun h => hx (by simp [h])
    have hs : x ≠ rHSrc := fun h => hx (by simp [h])
    have hd : x ≠ rHDst := fun h => hx (by simp [h])
    have hl : x ≠ rHLoop := fun h => hx (by simp [h])
    have hb_ : x ≠ rHBase := fun h => hx (by simp [h])
    have hf_ : x ≠ rHFree := fun h => hx (by simp [h])
    have hx' : x ∉ [rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] := fun hm' => hx (by simp [hm'])
    calc ρ x = ρ4 x := by simp [ρ4, ρ3, ρ2, ρ1, setR, hnb, hs, hd, hl]
      _ = ρ5 x := hAg5 x hx'
      _ = ρ7 x := by simp [ρ7, ρ6, setR, hb_, hf_]
  refine ⟨ρ7, A5, hAgAll, hb7, by simp [ρ7, ρ6, setR, Fin.ext_iff], by simp [ρ7], hML5, hFr5, by simpa using hOnly5, ?_⟩
  have hAll := r1.seq (r2.seq (r3.seq (r4.seq (rLoop.seq (r6.seq r7)))))
  refine arrRuns_out (hAll.mono ?_) (by simp)
  have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hmul : ms.length * (cb BF 7500 3 + 3) ≤ BF * (cb BF 7500 3 + 3) := Nat.mul_le_mul_right _ hcntB
  have hBF_mul : BF * (BF + 1) ^ 3 ≤ (BF + 1) ^ 4 := by
    calc BF * (BF + 1) ^ 3 ≤ (BF + 1) * (BF + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = (BF + 1) ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hBF_le : BF ≤ (BF + 1) ^ 4 := Nat.le_trans (by omega) (Nat.le_self_pow (by decide : 4 ≠ 0) (BF + 1))
  have h1_le : 1 ≤ (BF + 1) ^ 4 := Nat.one_le_pow 4 (BF + 1) (by omega)
  unfold cb at hmul ⊢
  have hdist : BF * (7500 * (BF + 1) ^ 3 + 3) = 7500 * (BF * (BF + 1) ^ 3) + 3 * BF := by
    rw [Nat.mul_add, Nat.mul_comm BF (7500 * _), Nat.mul_assoc, Nat.mul_comm ((BF + 1) ^ 3) BF, Nat.mul_comm BF 3]
  omega

/-- Spec for `mapMasksH`: maps all `ms` at `base` into `free` via `H(t)`. -/
private theorem mapMasksH_spec {w : List OutSym} {m : Nat} (BF : Nat)
    (base free : Nat) (t : Fin m) (ms : List (PauliMask m))
    (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hb : HBound BF ρ) (hm : ρ rHM = m) (hstr : ρ rHStride = 2 * m)
    (hba : ρ rHBase = base) (hfr : ρ rHFree = free) (hcnt : ρ rHCount = ms.length)
    (ht : ρ rCWT = t.val)
    (hML : MaskListAt m base ms A) (hDisj : base + ms.length * (2 * m) ≤ free)
    (hFr : FreshFrom free A) (hEndB : free + ms.length * (2 * m) ≤ BF) :
    let ms' := ms.map (heisenbergMaskCliffordStep (.h t))
    ∃ ρ' A', HAgree [rHBase, rHFree, rHNewBase, rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] ρ ρ' ∧
      HBound BF ρ' ∧
      ρ' rHBase = free ∧ ρ' rHFree = free + ms.length * (2 * m) ∧
      MaskListAt m free ms' A' ∧
      FreshFrom (free + ms.length * (2 * m)) A' ∧
      Arr1OnlyIn free (free + ms.length * (2 * m)) A A' ∧
      ArrRuns w mapMasksH ρ p A ρ' p A' (cb BF 12000 4) [] := by
  intro ms'
  have hcntB : ms.length ≤ BF := by rw [← hcnt]; exact hb.2.2.2.2.2.2.2.2.2 rHCount
  let ρ1 := setR ρ rHNewBase free
  have r1 : ArrRuns w (.base (setE rHNewBase (.reg rHFree))) ρ p A ρ1 p A (cb BF 600 2) [] :=
    setE_arr' BF rHNewBase (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ p A hb.1 (by simp [Ex.AllLe, hfr]; omega) (hb.2.2.2.2.2.2.2.2.2 rHNewBase) free (by simp [Ex.eval, hfr]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb1 : HBound BF ρ1 := hBound_setR hb rHNewBase (by decide) free (by omega) (by decide)
  let ρ2 := setR ρ1 rHSrc base
  have r2 : ArrRuns w (.base (setE rHSrc (.reg rHBase))) ρ1 p A ρ2 p A (cb BF 600 2) [] :=
    setE_arr' BF rHSrc (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ1 p A hb1.1 (by simp [Ex.AllLe, ρ1, setR, Fin.ext_iff, hba]; omega) (hb1.2.2.2.2.2.2.2.2.2 rHSrc) base (by simp [Ex.eval, ρ1, setR, Fin.ext_iff, hba]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb2 : HBound BF ρ2 := hBound_setR hb1 rHSrc (by decide) base (by omega) (by decide)
  let ρ3 := setR ρ2 rHDst free
  have r3 : ArrRuns w (.base (setE rHDst (.reg rHFree))) ρ2 p A ρ3 p A (cb BF 600 2) [] :=
    setE_arr' BF rHDst (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ2 p A hb2.1 (by simp [Ex.AllLe, ρ2, ρ1, setR, Fin.ext_iff, hfr]; omega) (hb2.2.2.2.2.2.2.2.2.2 rHDst) free (by simp [Ex.eval, ρ2, ρ1, setR, Fin.ext_iff, hfr]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb3 : HBound BF ρ3 := hBound_setR hb2 rHDst (by decide) free (by omega) (by decide)
  let ρ4 := setR ρ3 rHLoop ms.length
  have r4 : ArrRuns w (.base (setE rHLoop (.reg rHCount))) ρ3 p A ρ4 p A (cb BF 600 2) [] :=
    setE_arr' BF rHLoop (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ3 p A hb3.1 (by simp [Ex.AllLe, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hcnt]; omega) (hb3.2.2.2.2.2.2.2.2.2 rHLoop) ms.length (by simp [Ex.eval, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hcnt]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb4 : HBound BF ρ4 := hBound_setR hb3 rHLoop (by decide) ms.length hcntB (by decide)
  have hLoop : ∀ (rem : Nat) (hrem : rem ≤ ms.length) (ρc : Regs NR) (Ac : Arrs),
      HBound BF ρc → ρc rHM = m → ρc rHStride = 2 * m → ρc rCWT = t.val →
      ρc rHSrc = base + (ms.length - rem) * (2 * m) →
      ρc rHDst = free + (ms.length - rem) * (2 * m) →
      ρc rHLoop = rem →
      MaskListAt m base ms Ac →
      (∀ k (hk : k < ms.length - rem), MaskAt m (free + k * (2 * m)) (ms'[k]'(by simp [ms']; omega)) Ac) →
      FreshFrom (free + (ms.length - rem) * (2 * m)) Ac →
      ∃ ρ' A', HAgree [rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] ρc ρ' ∧ HBound BF ρ' ∧
        ρ' rHDst = free + ms.length * (2 * m) ∧
        MaskListAt m free ms' A' ∧
        FreshFrom (free + ms.length * (2 * m)) A' ∧
        Arr1OnlyIn (free + (ms.length - rem) * (2 * m)) (free + ms.length * (2 * m)) Ac A' ∧
        ArrRuns w (.whileDec rHLoop
          (.seq copyMaskH
            (.seq (.base (setE rHSrc (.add (.reg rHSrc) (.reg rHStride))))
              (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride)))))))
          ρc p Ac ρ' p A' (rem * (cb BF 6500 3 + 3) + 2) [] := by
    intro rem
    induction rem with
    | zero =>
      intro _ ρc Ac hbc _ _ _ _ hdstc hLc _ hDone hFrc
      simp only [Nat.sub_zero] at hdstc hDone hFrc
      refine ⟨ρc, Ac, hAgree_refl _ _, hbc, hdstc, ?_, hFrc, arr1OnlyIn_refl _ _ _, ⟨2, by omega, ArrExec.whileDecZ hLc⟩⟩
      intro k hk; exact hDone k (by simp [ms'] at hk; exact hk)
    | succ r ih =>
      intro hrem ρc Ac hbc hmc hstrc htc hsrcc hdstc hLc hMLc hDone hFrc
      let idx := ms.length - (r + 1)
      have hidx : idx < ms.length := by omega
      let src := base + idx * (2 * m)
      let dst := free + idx * (2 * m)
      have hsrcc' : ρc rHSrc = src := hsrcc
      have hdstc' : ρc rHDst = dst := hdstc
      have hmul_idx : (idx + 1) * (2 * m) ≤ ms.length * (2 * m) := Nat.mul_le_mul_right _ hidx
      rw [Nat.succ_mul] at hmul_idx
      let ρd := setR ρc rHLoop r
      have hbd : HBound BF ρd := hBound_setR hbc rHLoop (by decide) r (by omega) (by decide)
      obtain ⟨ρn, An, hAg1, hbn, hMkn, hOnly1, rCopy⟩ :=
        copyMaskH_spec BF src dst t (ms[idx]'hidx) ρd p Ac hbd
          (by simp [ρd, setR, Fin.ext_iff, hmc]) (by simp [ρd, setR, Fin.ext_iff, hsrcc'])
          (by simp [ρd, setR, Fin.ext_iff, hdstc']) (by simp [ρd, setR, Fin.ext_iff, htc])
          (hMLc idx hidx) (by omega) hFrc (by omega)
      have hnsrc : ρn rHSrc = src := by rw [← hAg1 rHSrc (by decide)]; simp [ρd, setR, Fin.ext_iff, hsrcc']
      have hndst : ρn rHDst = dst := by rw [← hAg1 rHDst (by decide)]; simp [ρd, setR, Fin.ext_iff, hdstc']
      have hnstr : ρn rHStride = 2 * m := by rw [← hAg1 rHStride (by decide)]; simp [ρd, setR, Fin.ext_iff, hstrc]
      let ρn1 := setR ρn rHSrc (src + 2 * m)
      have rS : ArrRuns w (.base (setE rHSrc (.add (.reg rHSrc) (.reg rHStride)))) ρn p An ρn1 p An (cb BF 600 2) [] :=
        setE_arr' BF rHSrc (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
          ρn p An hbn.1 (by simp [Ex.AllLe, Ex.eval, hnsrc, hnstr]; omega) (hbn.2.2.2.2.2.2.2.2.2 rHSrc) (src + 2 * m) (by simp [Ex.eval, hnsrc, hnstr]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
      have hbn1 : HBound BF ρn1 := hBound_setR hbn rHSrc (by decide) (src + 2 * m) (by omega) (by decide)
      let ρn2 := setR ρn1 rHDst (dst + 2 * m)
      have rD : ArrRuns w (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride)))) ρn1 p An ρn2 p An (cb BF 600 2) [] :=
        setE_arr' BF rHDst (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
          ρn1 p An hbn1.1 (by simp [Ex.AllLe, Ex.eval, ρn1, setR, Fin.ext_iff, hndst, hnstr]; omega) (hbn1.2.2.2.2.2.2.2.2.2 rHDst) (dst + 2 * m) (by simp [Ex.eval, ρn1, setR, Fin.ext_iff, hndst, hnstr]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
      have hbn2 : HBound BF ρn2 := hBound_setR hbn1 rHDst (by decide) (dst + 2 * m) (by omega) (by decide)
      have hstepIdx : idx + 1 = ms.length - r := by omega
      have hsrcNext : src + 2 * m = base + (ms.length - r) * (2 * m) := by
        dsimp only [src]; rw [← hstepIdx, Nat.succ_mul idx (2 * m), ← Nat.add_assoc]
      have hdstNext : dst + 2 * m = free + (ms.length - r) * (2 * m) := by
        dsimp only [dst]; rw [← hstepIdx, Nat.succ_mul idx (2 * m), ← Nat.add_assoc]
      have hMLn : MaskListAt m base ms An := maskListAt_of_arr1OnlyIn hMLc (by omega) hOnly1
      have hFrn : FreshFrom (free + (ms.length - r) * (2 * m)) An := by
        rw [← hdstNext]; exact freshFrom_of_arr1OnlyIn (freshFrom_mono hFrc (by omega)) (Nat.le_refl _) hOnly1
      have hDonen : ∀ k (hk : k < ms.length - r), MaskAt m (free + k * (2 * m)) (ms'[k]'(by simp [ms']; omega)) An := by
        intro k hk
        by_cases hki : k = idx
        · subst hki; simpa [ms', dst] using hMkn
        · have hklt : k < idx := by omega
          have hmk := hDone k hklt
          apply maskAt_of_arr1OnlyIn hmk _ hOnly1
          left
          have hm : (k + 1) * (2 * m) ≤ idx * (2 * m) := Nat.mul_le_mul_right _ hklt
          rw [Nat.succ_mul] at hm; omega
      obtain ⟨ρf, Af, hAg2, hbf, hdstf, hMLf, hFrf, hOnly2, rRest⟩ :=
        ih (by omega) ρn2 An hbn2
          (by simp [ρn2, ρn1, setR, Fin.ext_iff]; rw [← hAg1 rHM (by decide)]; simp [ρd, setR, Fin.ext_iff, hmc])
          (by simp [ρn2, ρn1, setR, Fin.ext_iff]; exact hnstr)
          (by simp [ρn2, ρn1, setR, Fin.ext_iff]; rw [← hAg1 rCWT (by decide)]; simp [ρd, setR, Fin.ext_iff, htc])
          (by simp [ρn2, ρn1, setR, Fin.ext_iff, hsrcNext])
          (by simp [ρn2, setR_same, hdstNext])
          (by simp [ρn2, ρn1, setR, Fin.ext_iff]; rw [← hAg1 rHLoop (by decide)]; simp [ρd])
          hMLn hDonen hFrn
      have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      have hBody : ArrRuns w (.seq copyMaskH (.seq (.base (setE rHSrc (.add (.reg rHSrc) (.reg rHStride)))) (.base (setE rHDst (.add (.reg rHDst) (.reg rHStride))))))
          ρd p Ac ρn2 p An (cb BF 6500 3) [] :=
        arrRuns_out ((rCopy.seq (rS.seq rD)).mono (by unfold cb; omega)) (by simp)
      obtain ⟨c1, hc1, he1⟩ := hBody
      obtain ⟨c2, hc2, he2⟩ := rRest
      have hAgAll : HAgree [rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] ρc ρf := by
        intro x hx
        have hs : x ≠ rHSrc := fun h => hx (by simp [h])
        have hd : x ≠ rHDst := fun h => hx (by simp [h])
        have hl : x ≠ rHLoop := fun h => hx (by simp [h])
        have hx' : x ∉ [rHI, rHWire, rHP1, rHP2, rHP3] := fun hm' => hx (by simp [hm'])
        calc ρc x = ρd x := by simp [ρd, setR, hl]
          _ = ρn x := hAg1 x hx'
          _ = ρn2 x := by simp [ρn2, ρn1, setR, hs, hd]
          _ = ρf x := hAg2 x hx
      have hOnlyAll : Arr1OnlyIn dst (free + ms.length * (2 * m)) Ac Af :=
        arr1OnlyIn_trans (arr1OnlyIn_mono (Nat.le_refl _) (by omega) hOnly1)
          (arr1OnlyIn_mono (by rw [← hdstNext]; omega) (Nat.le_refl _) hOnly2)
      refine ⟨ρf, Af, hAgAll, hbf, hdstf, hMLf, hFrf, hOnlyAll, ⟨2 + c1 + 1 + c2, ?_, ArrExec.whileDecS hLc he1 he2⟩⟩
      have hmul : (r + 1) * (cb BF 6500 3 + 3) = r * (cb BF 6500 3 + 3) + (cb BF 6500 3 + 3) := Nat.succ_mul _ _
      omega
  obtain ⟨ρ5, A5, hAg5, hb5, hdst5, hML5, hFr5, hOnly5, rLoop⟩ :=
    hLoop ms.length (Nat.le_refl _) ρ4 A hb4
      (by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hm])
      (by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, hstr])
      (by simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff, ht])
      (by simp [ρ4, ρ3, ρ2, setR, Fin.ext_iff])
      (by simp [ρ4, ρ3, setR, Fin.ext_iff])
      (by simp [ρ4]) hML (fun _ hk => by omega) (by simpa using hFr)
  have h5nb : ρ5 rHNewBase = free := by rw [← hAg5 rHNewBase (by decide)]; simp [ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff]
  let ρ6 := setR ρ5 rHBase free
  have r6 : ArrRuns w (.base (setE rHBase (.reg rHNewBase))) ρ5 p A5 ρ6 p A5 (cb BF 600 2) [] :=
    setE_arr' BF rHBase (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ5 p A5 hb5.1 (by simp [Ex.AllLe, h5nb]; omega) (hb5.2.2.2.2.2.2.2.2.2 rHBase) free (by simp [Ex.eval, h5nb]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb6 : HBound BF ρ6 := hBound_setR hb5 rHBase (by decide) free (by omega) (by decide)
  let ρ7 := setR ρ6 rHFree (free + ms.length * (2 * m))
  have r7 : ArrRuns w (.base (setE rHFree (.reg rHDst))) ρ6 p A5 ρ7 p A5 (cb BF 600 2) [] :=
    setE_arr' BF rHFree (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ6 p A5 hb6.1 (by simp [Ex.AllLe, ρ6, setR, Fin.ext_iff, hdst5]; omega) (hb6.2.2.2.2.2.2.2.2.2 rHFree)
      (free + ms.length * (2 * m)) (by simp [Ex.eval, ρ6, setR, Fin.ext_iff, hdst5]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb7 : HBound BF ρ7 := hBound_setR hb6 rHFree (by decide) (free + ms.length * (2 * m)) hEndB (by decide)
  have hAgAll : HAgree [rHBase, rHFree, rHNewBase, rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] ρ ρ7 := by
    intro x hx
    have hnb : x ≠ rHNewBase := fun h => hx (by simp [h])
    have hs : x ≠ rHSrc := fun h => hx (by simp [h])
    have hd : x ≠ rHDst := fun h => hx (by simp [h])
    have hl : x ≠ rHLoop := fun h => hx (by simp [h])
    have hb_ : x ≠ rHBase := fun h => hx (by simp [h])
    have hf_ : x ≠ rHFree := fun h => hx (by simp [h])
    have hx' : x ∉ [rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] := fun hm' => hx (by simp [hm'])
    calc ρ x = ρ4 x := by simp [ρ4, ρ3, ρ2, ρ1, setR, hnb, hs, hd, hl]
      _ = ρ5 x := hAg5 x hx'
      _ = ρ7 x := by simp [ρ7, ρ6, setR, hb_, hf_]
  refine ⟨ρ7, A5, hAgAll, hb7, by simp [ρ7, ρ6, setR, Fin.ext_iff], by simp [ρ7], hML5, hFr5, by simpa using hOnly5, ?_⟩
  have hAll := r1.seq (r2.seq (r3.seq (r4.seq (rLoop.seq (r6.seq r7)))))
  refine arrRuns_out (hAll.mono ?_) (by simp)
  have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hmul : ms.length * (cb BF 6500 3 + 3) ≤ BF * (cb BF 6500 3 + 3) := Nat.mul_le_mul_right _ hcntB
  have hBF_mul : BF * (BF + 1) ^ 3 ≤ (BF + 1) ^ 4 := by
    calc BF * (BF + 1) ^ 3 ≤ (BF + 1) * (BF + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = (BF + 1) ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hBF_le : BF ≤ (BF + 1) ^ 4 := Nat.le_trans (by omega) (Nat.le_self_pow (by decide : 4 ≠ 0) (BF + 1))
  have h1_le : 1 ≤ (BF + 1) ^ 4 := Nat.one_le_pow 4 (BF + 1) (by omega)
  unfold cb at hmul ⊢
  have hdist : BF * (6500 * (BF + 1) ^ 3 + 3) = 6500 * (BF * (BF + 1) ^ 3) + 3 * BF := by
    rw [Nat.mul_add, Nat.mul_comm BF (6500 * _), Nat.mul_assoc, Nat.mul_comm ((BF + 1) ^ 3) BF, Nat.mul_comm BF 3]
  omega

private theorem flatMap_length_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (hf : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf hd (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)), Nat.succ_mul]
    omega

private theorem flatMap_getElem_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (hf : ∀ x ∈ l, (f x).length = c) (hc : 0 < c) (k : Nat) (hk : k < (l.flatMap f).length) :
    have hq : k / c < l.length := by
      have hlen := flatMap_length_const l f c hf; rw [hlen] at hk
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr : k % c < (f (l[k / c]'hq)).length := by
      rw [hf _ (List.getElem_mem hq)]; exact Nat.mod_lt k hc
    (l.flatMap f)[k]'hk = (f (l[k / c]'hq))[k % c]'hr := by
  induction l generalizing k with
  | nil => simp at hk
  | cons hd tl ih =>
    have hhd : (f hd).length = c := hf hd (List.mem_cons_self ..)
    simp only [List.flatMap_cons]
    by_cases hkc : k < c
    · have hq0 : k / c = 0 := Nat.div_eq_of_lt hkc
      have hr0 : k % c = k := Nat.mod_eq_of_lt hkc
      rw [List.getElem_append_left (by omega)]
      simp [hq0, hr0]
    · have hge : c ≤ k := by omega
      rw [List.getElem_append_right (by omega)]
      have hk' : k - c < (tl.flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append, hhd] at hk; omega
      have hrec := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (k - c) hk'
      have hdiv : k / c = (k - c) / c + 1 := by
        have := Nat.div_add_mod k c
        have h1 : k = (k - c) + c := by omega
        conv => lhs; rw [h1]
        exact Nat.add_div_right (k - c) hc
      have hmod : k % c = (k - c) % c := by
        have h1 : k = (k - c) + c := by omega
        conv => lhs; rw [h1]
        exact Nat.add_mod_right (k - c) c
      simp only [hhd]
      rw [hrec]
      simp [hdiv, hmod]

/-- Spec for `mapMasksSplit`: splits `ms` at `base` into `4 * ms.length` masks at `free`. -/
private theorem mapMasksSplit_spec {w : List OutSym} {m : Nat} (BF : Nat)
    (base free : Nat) (a b t : Fin m) (hab : a ≠ b) (ms : List (PauliMask m))
    (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hb : HBound BF ρ) (hm : ρ rHM = m) (hstr : ρ rHStride = 2 * m)
    (hba : ρ rHBase = base) (hfr : ρ rHFree = free) (hcnt : ρ rHCount = ms.length)
    (ha : ρ rCW1 = a.val) (hb' : ρ rCW2 = b.val) (ht : ρ rCWT = t.val)
    (hML : MaskListAt m base ms A) (hDisj : base + ms.length * (2 * m) ≤ free)
    (hFr : FreshFrom free A) (hEndB : free + (4 * ms.length) * (2 * m) ≤ BF)
    (h4B : 4 * ms.length ≤ BF) :
    let f4 : PauliMask m → List (PauliMask m) :=
      fun mk => (toffoliDelta4 (mk.x a) (mk.x b) (mk.z t)).map (applyMaskDelta a b t mk)
    let ms' := ms.flatMap f4
    ∃ ρ' A', HAgree [rHBase, rHFree, rHCount, rHNewBase, rHNewCnt, rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] ρ ρ' ∧
      HBound BF ρ' ∧
      ρ' rHBase = free ∧ ρ' rHFree = free + (4 * ms.length) * (2 * m) ∧ ρ' rHCount = 4 * ms.length ∧
      ms'.length = 4 * ms.length ∧
      MaskListAt m free ms' A' ∧
      FreshFrom (free + (4 * ms.length) * (2 * m)) A' ∧
      Arr1OnlyIn free (free + (4 * ms.length) * (2 * m)) A A' ∧
      ArrRuns w mapMasksSplit ρ p A ρ' p A' (cb BF 35000 4) [] := by
  intro f4 ms'
  have hf4len : ∀ mk ∈ ms, (f4 mk).length = 4 := fun mk _ => by
    simp [f4, toffoliDelta4_length]
  have hms'len : ms'.length = 4 * ms.length := by
    rw [flatMap_length_const ms f4 4 hf4len, Nat.mul_comm]
  have hcntB : ms.length ≤ BF := by omega
  let ρ1 := setR ρ rHNewBase free
  have r1 : ArrRuns w (.base (setE rHNewBase (.reg rHFree))) ρ p A ρ1 p A (cb BF 600 2) [] :=
    setE_arr' BF rHNewBase (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ p A hb.1 (by simp [Ex.AllLe, hfr]; omega) (hb.2.2.2.2.2.2.2.2.2 rHNewBase) free (by simp [Ex.eval, hfr]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb1 : HBound BF ρ1 := hBound_setR hb rHNewBase (by decide) free (by omega) (by decide)
  let ρ1' := setR ρ1 rHNewCnt (4 * ms.length)
  have r1' : ArrRuns w (.base (setE rHNewCnt (.add (.add (.reg rHCount) (.reg rHCount)) (.add (.reg rHCount) (.reg rHCount)))))
      ρ1 p A ρ1' p A (cb BF 600 2) [] :=
    setE_arr' BF rHNewCnt (by decide) _
      ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with (rfl | rfl) | (rfl | rfl) <;> decide, by simp [Ex.need]⟩
      ρ1 p A hb1.1 (by simp [Ex.AllLe, Ex.eval, ρ1, setR, Fin.ext_iff, hcnt]; omega) (hb1.2.2.2.2.2.2.2.2.2 rHNewCnt)
      (4 * ms.length) (by simp [Ex.eval, ρ1, setR, Fin.ext_iff, hcnt]; omega) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb1' : HBound BF ρ1' := hBound_setR hb1 rHNewCnt (by decide) (4 * ms.length) h4B (by decide)
  let ρ2 := setR ρ1' rHSrc base
  have r2 : ArrRuns w (.base (setE rHSrc (.reg rHBase))) ρ1' p A ρ2 p A (cb BF 600 2) [] :=
    setE_arr' BF rHSrc (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ1' p A hb1'.1 (by simp [Ex.AllLe, ρ1', ρ1, setR, Fin.ext_iff, hba]; omega) (hb1'.2.2.2.2.2.2.2.2.2 rHSrc) base (by simp [Ex.eval, ρ1', ρ1, setR, Fin.ext_iff, hba]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb2 : HBound BF ρ2 := hBound_setR hb1' rHSrc (by decide) base (by omega) (by decide)
  let ρ3 := setR ρ2 rHDst free
  have r3 : ArrRuns w (.base (setE rHDst (.reg rHFree))) ρ2 p A ρ3 p A (cb BF 600 2) [] :=
    setE_arr' BF rHDst (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ2 p A hb2.1 (by simp [Ex.AllLe, ρ2, ρ1', ρ1, setR, Fin.ext_iff, hfr]; omega) (hb2.2.2.2.2.2.2.2.2.2 rHDst) free (by simp [Ex.eval, ρ2, ρ1', ρ1, setR, Fin.ext_iff, hfr]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb3 : HBound BF ρ3 := hBound_setR hb2 rHDst (by decide) free (by omega) (by decide)
  let ρ4 := setR ρ3 rHLoop ms.length
  have r4 : ArrRuns w (.base (setE rHLoop (.reg rHCount))) ρ3 p A ρ4 p A (cb BF 600 2) [] :=
    setE_arr' BF rHLoop (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ3 p A hb3.1 (by simp [Ex.AllLe, ρ3, ρ2, ρ1', ρ1, setR, Fin.ext_iff, hcnt]; omega) (hb3.2.2.2.2.2.2.2.2.2 rHLoop) ms.length (by simp [Ex.eval, ρ3, ρ2, ρ1', ρ1, setR, Fin.ext_iff, hcnt]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb4 : HBound BF ρ4 := hBound_setR hb3 rHLoop (by decide) ms.length hcntB (by decide)
  have hLoop : ∀ (rem : Nat) (hrem : rem ≤ ms.length) (ρc : Regs NR) (Ac : Arrs),
      HBound BF ρc → ρc rHM = m → ρc rHStride = 2 * m →
      ρc rCW1 = a.val → ρc rCW2 = b.val → ρc rCWT = t.val →
      ρc rHSrc = base + (ms.length - rem) * (2 * m) →
      ρc rHDst = free + (4 * (ms.length - rem)) * (2 * m) →
      ρc rHLoop = rem →
      MaskListAt m base ms Ac →
      (∀ k (hk : k < 4 * (ms.length - rem)), MaskAt m (free + k * (2 * m)) (ms'[k]'(by omega)) Ac) →
      FreshFrom (free + (4 * (ms.length - rem)) * (2 * m)) Ac →
      ∃ ρ' A', HAgree [rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] ρc ρ' ∧ HBound BF ρ' ∧
        ρ' rHDst = free + (4 * ms.length) * (2 * m) ∧
        MaskListAt m free ms' A' ∧
        FreshFrom (free + (4 * ms.length) * (2 * m)) A' ∧
        Arr1OnlyIn (free + (4 * (ms.length - rem)) * (2 * m)) (free + (4 * ms.length) * (2 * m)) Ac A' ∧
        ArrRuns w (.whileDec rHLoop
          (.seq splitMaskOne (.base (setE rHSrc (.add (.reg rHSrc) (.reg rHStride))))))
          ρc p Ac ρ' p A' (rem * (cb BF 29000 3 + 3) + 2) [] := by
    intro rem
    induction rem with
    | zero =>
      intro _ ρc Ac hbc _ _ _ _ _ _ hdstc hLc _ hDone hFrc
      simp only [Nat.sub_zero] at hdstc hDone hFrc
      refine ⟨ρc, Ac, hAgree_refl _ _, hbc, hdstc, ?_, hFrc, arr1OnlyIn_refl _ _ _, ⟨2, by omega, ArrExec.whileDecZ hLc⟩⟩
      intro k hk; exact hDone k (by omega)
    | succ r ih =>
      intro hrem ρc Ac hbc hmc hstrc hac hbc' htc hsrcc hdstc hLc hMLc hDone hFrc
      let idx := ms.length - (r + 1)
      have hidx : idx < ms.length := by omega
      let src := base + idx * (2 * m)
      let dst := free + (4 * idx) * (2 * m)
      have hsrcc' : ρc rHSrc = src := hsrcc
      have hdstc' : ρc rHDst = dst := hdstc
      have hstepIdx : idx + 1 = ms.length - r := by omega
      have hmul_idx : (idx + 1) * (2 * m) ≤ ms.length * (2 * m) := Nat.mul_le_mul_right _ hidx
      rw [Nat.succ_mul] at hmul_idx
      have hmul_4 : (4 * (idx + 1)) * (2 * m) ≤ (4 * ms.length) * (2 * m) := Nat.mul_le_mul_right _ (by omega)
      have h4split : (4 * (idx + 1)) * (2 * m) = (4 * idx) * (2 * m) + 4 * (2 * m) := by
        rw [show 4 * (idx + 1) = 4 * idx + 4 by omega, Nat.add_mul]
      let ρd := setR ρc rHLoop r
      have hbd : HBound BF ρd := hBound_setR hbc rHLoop (by decide) r (by omega) (by decide)
      obtain ⟨ρn, An, hAg1, hbn, hndst, hML4, hOnly1, rSplit⟩ :=
        splitMaskOne_spec BF src dst a b t hab (ms[idx]'hidx) ρd p Ac hbd
          (by simp [ρd, setR, Fin.ext_iff, hmc]) (by simp [ρd, setR, Fin.ext_iff, hstrc])
          (by simp [ρd, setR, Fin.ext_iff, hsrcc']) (by simp [ρd, setR, Fin.ext_iff, hdstc'])
          (by simp [ρd, setR, Fin.ext_iff, hac]) (by simp [ρd, setR, Fin.ext_iff, hbc'])
          (by simp [ρd, setR, Fin.ext_iff, htc]) (hMLc idx hidx) (by omega) hFrc (by omega)
      have hnsrc : ρn rHSrc = src := by rw [← hAg1 rHSrc (by decide)]; simp [ρd, setR, Fin.ext_iff, hsrcc']
      have hnstr : ρn rHStride = 2 * m := by rw [← hAg1 rHStride (by decide)]; simp [ρd, setR, Fin.ext_iff, hstrc]
      let ρn1 := setR ρn rHSrc (src + 2 * m)
      have rS : ArrRuns w (.base (setE rHSrc (.add (.reg rHSrc) (.reg rHStride)))) ρn p An ρn1 p An (cb BF 600 2) [] :=
        setE_arr' BF rHSrc (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
          ρn p An hbn.1 (by simp [Ex.AllLe, Ex.eval, hnsrc, hnstr]; omega) (hbn.2.2.2.2.2.2.2.2.2 rHSrc) (src + 2 * m) (by simp [Ex.eval, hnsrc, hnstr]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
      have hbn1 : HBound BF ρn1 := hBound_setR hbn rHSrc (by decide) (src + 2 * m) (by omega) (by decide)
      have hsrcNext : src + 2 * m = base + (ms.length - r) * (2 * m) := by
        dsimp only [src]; rw [← hstepIdx, Nat.succ_mul idx (2 * m), ← Nat.add_assoc]
      have hdstNext : dst + 4 * (2 * m) = free + (4 * (ms.length - r)) * (2 * m) := by
        dsimp only [dst]; rw [← hstepIdx, h4split, ← Nat.add_assoc]
      have hMLn : MaskListAt m base ms An := maskListAt_of_arr1OnlyIn hMLc (by omega) hOnly1
      have hFrn : FreshFrom (free + (4 * (ms.length - r)) * (2 * m)) An := by
        rw [← hdstNext]; exact freshFrom_of_arr1OnlyIn (freshFrom_mono hFrc (by omega)) (Nat.le_refl _) hOnly1
      have hDonen : ∀ k (hk : k < 4 * (ms.length - r)), MaskAt m (free + k * (2 * m)) (ms'[k]'(by omega)) An := by
        intro k hk
        by_cases hklt : k < 4 * idx
        · have hmk := hDone k hklt
          apply maskAt_of_arr1OnlyIn hmk _ hOnly1
          left
          have hm : (k + 1) * (2 * m) ≤ (4 * idx) * (2 * m) := Nat.mul_le_mul_right _ hklt
          rw [Nat.succ_mul] at hm; omega
        · have hge : 4 * idx ≤ k := by omega
          have hlt4 : k - 4 * idx < 4 := by omega
          have hdiv : k / 4 = idx := by omega
          have hmod : k % 4 = k - 4 * idx := by omega
          have hget := flatMap_getElem_const ms f4 4 hf4len (by decide) k (by rw [hms'len]; omega)
          have hm4 := hML4 (k - 4 * idx) (by rw [hf4len _ (List.getElem_mem hidx)]; exact hlt4)
          have hoff : dst + (k - 4 * idx) * (2 * m) = free + k * (2 * m) := by
            dsimp only [dst]; rw [Nat.add_assoc, ← Nat.add_mul, show 4 * idx + (k - 4 * idx) = k by omega]
          rw [hoff] at hm4
          have hEqElem : ms'[k]'(by omega) = (f4 (ms[idx]'hidx))[k - 4 * idx]'(by rw [hf4len _ (List.getElem_mem hidx)]; exact hlt4) := by
            dsimp only [ms']; rw [hget]; simp [hdiv, hmod]
          rw [hEqElem]; exact hm4
      obtain ⟨ρf, Af, hAg2, hbf, hdstf, hMLf, hFrf, hOnly2, rRest⟩ :=
        ih (by omega) ρn1 An hbn1
          (by simp [ρn1, setR, Fin.ext_iff]; rw [← hAg1 rHM (by decide)]; simp [ρd, setR, Fin.ext_iff, hmc])
          (by simp [ρn1, setR, Fin.ext_iff]; exact hnstr)
          (by simp [ρn1, setR, Fin.ext_iff]; rw [← hAg1 rCW1 (by decide)]; simp [ρd, setR, Fin.ext_iff, hac])
          (by simp [ρn1, setR, Fin.ext_iff]; rw [← hAg1 rCW2 (by decide)]; simp [ρd, setR, Fin.ext_iff, hbc'])
          (by simp [ρn1, setR, Fin.ext_iff]; rw [← hAg1 rCWT (by decide)]; simp [ρd, setR, Fin.ext_iff, htc])
          (by simp [ρn1, setR_same, hsrcNext])
          (by simp [ρn1, setR, Fin.ext_iff, hndst, hdstNext])
          (by simp [ρn1, setR, Fin.ext_iff]; rw [← hAg1 rHLoop (by decide)]; simp [ρd])
          hMLn hDonen hFrn
      have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      have hBody : ArrRuns w (.seq splitMaskOne (.base (setE rHSrc (.add (.reg rHSrc) (.reg rHStride)))))
          ρd p Ac ρn1 p An (cb BF 29000 3) [] :=
        arrRuns_out ((rSplit.seq rS).mono (by unfold cb; omega)) (by simp)
      obtain ⟨c1, hc1, he1⟩ := hBody
      obtain ⟨c2, hc2, he2⟩ := rRest
      have hAgAll : HAgree [rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] ρc ρf := by
        intro x hx
        have hs : x ≠ rHSrc := fun h => hx (by simp [h])
        have hl : x ≠ rHLoop := fun h => hx (by simp [h])
        have hx' : x ∉ [rHDst, rHI, rHWire, rHP1, rHP2, rHP3] := fun hm' => hx (by simp only [List.mem_cons] at hm' ⊢; rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | h <;> simp_all)
        calc ρc x = ρd x := by simp [ρd, setR, hl]
          _ = ρn x := hAg1 x hx'
          _ = ρn1 x := by simp [ρn1, setR, hs]
          _ = ρf x := hAg2 x hx
      have hOnlyAll : Arr1OnlyIn dst (free + (4 * ms.length) * (2 * m)) Ac Af :=
        arr1OnlyIn_trans (arr1OnlyIn_mono (Nat.le_refl _) (by omega) hOnly1)
          (arr1OnlyIn_mono (by rw [← hdstNext]; omega) (Nat.le_refl _) hOnly2)
      refine ⟨ρf, Af, hAgAll, hbf, hdstf, hMLf, hFrf, hOnlyAll, ⟨2 + c1 + 1 + c2, ?_, ArrExec.whileDecS hLc he1 he2⟩⟩
      have hmul : (r + 1) * (cb BF 29000 3 + 3) = r * (cb BF 29000 3 + 3) + (cb BF 29000 3 + 3) := Nat.succ_mul _ _
      omega
  obtain ⟨ρ5, A5, hAg5, hb5, hdst5, hML5, hFr5, hOnly5, rLoop⟩ :=
    hLoop ms.length (Nat.le_refl _) ρ4 A hb4
      (by simp [ρ4, ρ3, ρ2, ρ1', ρ1, setR, Fin.ext_iff, hm])
      (by simp [ρ4, ρ3, ρ2, ρ1', ρ1, setR, Fin.ext_iff, hstr])
      (by simp [ρ4, ρ3, ρ2, ρ1', ρ1, setR, Fin.ext_iff, ha])
      (by simp [ρ4, ρ3, ρ2, ρ1', ρ1, setR, Fin.ext_iff, hb'])
      (by simp [ρ4, ρ3, ρ2, ρ1', ρ1, setR, Fin.ext_iff, ht])
      (by simp [ρ4, ρ3, ρ2, setR, Fin.ext_iff])
      (by simp [ρ4, ρ3, setR, Fin.ext_iff])
      (by simp [ρ4]) hML (fun _ hk => by omega) (by simpa using hFr)
  have h5nb : ρ5 rHNewBase = free := by rw [← hAg5 rHNewBase (by decide)]; simp [ρ4, ρ3, ρ2, ρ1', ρ1, setR, Fin.ext_iff]
  have h5nc : ρ5 rHNewCnt = 4 * ms.length := by rw [← hAg5 rHNewCnt (by decide)]; simp [ρ4, ρ3, ρ2, ρ1', setR, Fin.ext_iff]
  let ρ6 := setR ρ5 rHBase free
  have r6 : ArrRuns w (.base (setE rHBase (.reg rHNewBase))) ρ5 p A5 ρ6 p A5 (cb BF 600 2) [] :=
    setE_arr' BF rHBase (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ5 p A5 hb5.1 (by simp [Ex.AllLe, h5nb]; omega) (hb5.2.2.2.2.2.2.2.2.2 rHBase) free (by simp [Ex.eval, h5nb]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb6 : HBound BF ρ6 := hBound_setR hb5 rHBase (by decide) free (by omega) (by decide)
  let ρ7 := setR ρ6 rHFree (free + (4 * ms.length) * (2 * m))
  have r7 : ArrRuns w (.base (setE rHFree (.reg rHDst))) ρ6 p A5 ρ7 p A5 (cb BF 600 2) [] :=
    setE_arr' BF rHFree (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ6 p A5 hb6.1 (by simp [Ex.AllLe, ρ6, setR, Fin.ext_iff, hdst5]; omega) (hb6.2.2.2.2.2.2.2.2.2 rHFree)
      (free + (4 * ms.length) * (2 * m)) (by simp [Ex.eval, ρ6, setR, Fin.ext_iff, hdst5]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb7 : HBound BF ρ7 := hBound_setR hb6 rHFree (by decide) (free + (4 * ms.length) * (2 * m)) hEndB (by decide)
  let ρ8 := setR ρ7 rHCount (4 * ms.length)
  have r8 : ArrRuns w (.base (setE rHCount (.reg rHNewCnt))) ρ7 p A5 ρ8 p A5 (cb BF 600 2) [] :=
    setE_arr' BF rHCount (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ7 p A5 hb7.1 (by simp [Ex.AllLe, ρ7, ρ6, setR, Fin.ext_iff, h5nc]; omega) (hb7.2.2.2.2.2.2.2.2.2 rHCount)
      (4 * ms.length) (by simp [Ex.eval, ρ7, ρ6, setR, Fin.ext_iff, h5nc]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb8 : HBound BF ρ8 := hBound_setR hb7 rHCount (by decide) (4 * ms.length) h4B (by decide)
  have hAgAll : HAgree [rHBase, rHFree, rHCount, rHNewBase, rHNewCnt, rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] ρ ρ8 := by
    intro x hx
    have hnb : x ≠ rHNewBase := fun h => hx (by simp [h])
    have hnc : x ≠ rHNewCnt := fun h => hx (by simp [h])
    have hs : x ≠ rHSrc := fun h => hx (by simp [h])
    have hd : x ≠ rHDst := fun h => hx (by simp [h])
    have hl : x ≠ rHLoop := fun h => hx (by simp [h])
    have hb_ : x ≠ rHBase := fun h => hx (by simp [h])
    have hf_ : x ≠ rHFree := fun h => hx (by simp [h])
    have hc_ : x ≠ rHCount := fun h => hx (by simp [h])
    have hx' : x ∉ [rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3] := fun hm' => hx (by simp [hm'])
    calc ρ x = ρ4 x := by simp [ρ4, ρ3, ρ2, ρ1', ρ1, setR, hnb, hnc, hs, hd, hl]
      _ = ρ5 x := hAg5 x hx'
      _ = ρ8 x := by simp [ρ8, ρ7, ρ6, setR, hb_, hf_, hc_]
  refine ⟨ρ8, A5, hAgAll, hb8, by simp [ρ8, ρ7, ρ6, setR, Fin.ext_iff], by simp [ρ8, ρ7, setR, Fin.ext_iff],
    by simp [ρ8], hms'len, hML5, hFr5, by simpa using hOnly5, ?_⟩
  have hAll := r1.seq (r1'.seq (r2.seq (r3.seq (r4.seq (rLoop.seq (r6.seq (r7.seq r8)))))))
  refine arrRuns_out (hAll.mono ?_) (by simp)
  have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hmul : ms.length * (cb BF 29000 3 + 3) ≤ BF * (cb BF 29000 3 + 3) := Nat.mul_le_mul_right _ hcntB
  have hBF_mul : BF * (BF + 1) ^ 3 ≤ (BF + 1) ^ 4 := by
    calc BF * (BF + 1) ^ 3 ≤ (BF + 1) * (BF + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = (BF + 1) ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hBF_le : BF ≤ (BF + 1) ^ 4 := Nat.le_trans (by omega) (Nat.le_self_pow (by decide : 4 ≠ 0) (BF + 1))
  have h1_le : 1 ≤ (BF + 1) ^ 4 := Nat.one_le_pow 4 (BF + 1) (by omega)
  unfold cb at hmul ⊢
  have hdist : BF * (29000 * (BF + 1) ^ 3 + 3) = 29000 * (BF * (BF + 1) ^ 3) + 3 * BF := by
    rw [Nat.mul_add, Nat.mul_comm BF (29000 * _), Nat.mul_assoc, Nat.mul_comm ((BF + 1) ^ 3) BF, Nat.mul_comm BF 3]
  omega

private theorem arrRuns_base {w : List OutSym} {s : Stmt NR} {ρ ρ' : Regs NR}
    {p p' c : Nat} {out : List OutSym} {A : Arrs}
    (h : Runs w s ρ p ρ' p' c out) : ArrRuns w (.base s) ρ p A ρ' p' A c out :=
  let ⟨c', hc', he'⟩ := h; ⟨c', hc', ArrExec.base he'⟩

/-! ### 2.4 `arrIfZ` Combinator, Backward/Forward Passes, and `heisenbergPruneEmitter` -/

/-- Branch `if ρ r = 0 then sZero else sPos` for arbitrary `ArrStmt NR`, using `rHI` and
    `rHWire` as 1-shot loop counters (safe even when `sZero`/`sPos` use `rHI`/`rHWire` internally). -/
private def arrIfZ (r : Rg) (sZero sPos : ArrStmt NR) : ArrStmt NR :=
  .seq (.base (.ifZ r (setE rHI (.const 0)) (setE rHI (.const 1))))
    (.seq (.base (setE rHWire (.const 1)))
      (.seq (.whileDec rHI (.seq sPos (.seq (.base (clear rHI)) (.base (clear rHWire)))))
        (.whileDec rHWire (.seq sZero (.base (clear rHWire))))))

private theorem arrIfZ_spec_zero {w : List OutSym} (BF : Nat) (h1BF : 1 ≤ BF) (r : Rg)
    (sZero sPos : ArrStmt NR) (ρ ρ' : Regs NR) (p p' : Nat) (A A' : Arrs)
    (c0 : Nat) (out : List OutSym)
    (hb : HBound BF ρ) (hr : ρ r = 0) (hb' : HBound BF ρ')
    (hZero : ArrRuns w sZero (setR (setR ρ rHI 0) rHWire 0) p A ρ' p' A' c0 out) :
    ArrRuns w (arrIfZ r sZero sPos) ρ p A (setR ρ' rHWire 0) p' A' (c0 + cb BF 1300 2 + 6 * BF + 20) out := by
  let ρ1 := setR ρ rHI 0
  have rSet0 : Runs w (setE rHI (.const 0)) ρ p ρ1 p (cb BF 600 2) [] := by
    have h := setE_arr' (w := w) BF rHI (by decide) (.const 0)
      ⟨fun x hx => by simp [Ex.regs] at hx, by simp [Ex.need]⟩
      ρ p A hb.1 (by simp [Ex.AllLe]) (hb.2.2.2.2.2.2.2.2.2 rHI) 0 (by simp [Ex.eval]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
    obtain ⟨c, hc, he⟩ := h
    cases he with | base he' => exact ⟨c, hc, he'⟩
  have r1 : ArrRuns w (.base (.ifZ r (setE rHI (.const 0)) (setE rHI (.const 1)))) ρ p A ρ1 p A (cb BF 600 2 + 2) [] :=
    let ⟨c, hc, he⟩ := rSet0; ⟨c + 2, by omega, ArrExec.base (Exec.ifZT hr he)⟩
  have hb1 : HBound BF ρ1 := hBound_setR hb rHI (by decide) 0 (by omega) (by decide)
  let ρ2 := setR ρ1 rHWire 1
  have r2 : ArrRuns w (.base (setE rHWire (.const 1))) ρ1 p A ρ2 p A (cb BF 600 2) [] :=
    setE_arr' BF rHWire (by decide) (.const 1) ⟨fun x hx => by simp [Ex.regs] at hx, by simp [Ex.need]⟩
      ρ1 p A hb1.1 (by simp [Ex.AllLe]; omega) (hb1.2.2.2.2.2.2.2.2.2 rHWire) 1 (by simp [Ex.eval]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have rW1 : ArrRuns w (.whileDec rHI (.seq sPos (.seq (.base (clear rHI)) (.base (clear rHWire))))) ρ2 p A ρ2 p A 2 [] :=
    ⟨2, Nat.le_refl _, ArrExec.whileDecZ (by simp [ρ2, ρ1, setR, Fin.ext_iff])⟩
  have hDec2 : setR ρ2 rHWire 0 = setR (setR ρ rHI 0) rHWire 0 := by
    funext x; by_cases hx : x = rHWire; · subst hx; simp [ρ2, setR]
    · simp [ρ2, ρ1, setR, hx]
  have rClr : ArrRuns w (.base (clear rHWire)) ρ' p' A' (setR ρ' rHWire 0) p' A' (6 * (ρ' rHWire) + 2) [] :=
    arrRuns_base (clear_spec (w := w) rHWire ρ' p')
  have hZero' : ArrRuns w sZero (setR ρ2 rHWire 0) p A ρ' p' A' c0 out := by rwa [hDec2]
  obtain ⟨cb_, hcb_, heb_⟩ := hZero'.seq rClr
  have hClrB : ρ' rHWire ≤ BF := hb'.2.2.2.2.2.2.2.2.2 rHWire
  have rW2 : ArrRuns w (.whileDec rHWire (.seq sZero (.base (clear rHWire)))) ρ2 p A (setR ρ' rHWire 0) p' A' (c0 + 6 * BF + 10) out :=
    arrRuns_out ⟨2 + cb_ + 1 + 2, by omega, ArrExec.whileDecS (by simp [ρ2]) heb_ (ArrExec.whileDecZ (by simp))⟩ (by simp)
  refine arrRuns_out ((r1.seq (r2.seq (rW1.seq rW2))).mono ?_) (by simp)
  unfold cb; omega

private theorem arrIfZ_spec_pos {w : List OutSym} (BF : Nat) (h1BF : 1 ≤ BF) (r : Rg)
    (sZero sPos : ArrStmt NR) (ρ ρ' : Regs NR) (p p' : Nat) (A A' : Arrs)
    (c0 : Nat) (out : List OutSym)
    (hb : HBound BF ρ) (hr : ρ r ≠ 0) (hb' : HBound BF ρ')
    (hPos : ArrRuns w sPos (setR (setR ρ rHI 0) rHWire 1) p A ρ' p' A' c0 out) :
    ArrRuns w (arrIfZ r sZero sPos) ρ p A (setR (setR ρ' rHI 0) rHWire 0) p' A' (c0 + cb BF 1300 2 + 12 * BF + 24) out := by
  let ρ1 := setR ρ rHI 1
  have rSet1 : Runs w (setE rHI (.const 1)) ρ p ρ1 p (cb BF 600 2) [] := by
    have h := setE_arr' (w := w) BF rHI (by decide) (.const 1)
      ⟨fun x hx => by simp [Ex.regs] at hx, by simp [Ex.need]⟩
      ρ p A hb.1 (by simp [Ex.AllLe]; omega) (hb.2.2.2.2.2.2.2.2.2 rHI) 1 (by simp [Ex.eval]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
    obtain ⟨c, hc, he⟩ := h
    cases he with | base he' => exact ⟨c, hc, he'⟩
  have r1 : ArrRuns w (.base (.ifZ r (setE rHI (.const 0)) (setE rHI (.const 1)))) ρ p A ρ1 p A (cb BF 600 2 + 4) [] :=
    let ⟨c, hc, he⟩ := rSet1; ⟨c + 4, by omega, ArrExec.base (Exec.ifZF hr he)⟩
  have hb1 : HBound BF ρ1 := hBound_setR hb rHI (by decide) 1 (by omega) (by decide)
  let ρ2 := setR ρ1 rHWire 1
  have r2 : ArrRuns w (.base (setE rHWire (.const 1))) ρ1 p A ρ2 p A (cb BF 600 2) [] :=
    setE_arr' BF rHWire (by decide) (.const 1) ⟨fun x hx => by simp [Ex.regs] at hx, by simp [Ex.need]⟩
      ρ1 p A hb1.1 (by simp [Ex.AllLe]; omega) (hb1.2.2.2.2.2.2.2.2.2 rHWire) 1 (by simp [Ex.eval]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hDec2 : setR ρ2 rHI 0 = setR (setR ρ rHI 0) rHWire 1 := by
    funext x
    by_cases h1 : x = rHI; · subst h1; simp [ρ2, setR, Fin.ext_iff]
    by_cases h2 : x = rHWire; · subst h2; simp [ρ2, setR, Fin.ext_iff]
    simp [ρ2, ρ1, setR, h1, h2]
  have rClrI : ArrRuns w (.base (clear rHI)) ρ' p' A' (setR ρ' rHI 0) p' A' (6 * (ρ' rHI) + 2) [] :=
    arrRuns_base (clear_spec (w := w) rHI ρ' p')
  have rClrW : ArrRuns w (.base (clear rHWire)) (setR ρ' rHI 0) p' A' (setR (setR ρ' rHI 0) rHWire 0) p' A' (6 * (ρ' rHWire) + 2) [] := by
    have h := arrRuns_base (A := A') (clear_spec (w := w) rHWire (setR ρ' rHI 0) p')
    simpa [setR, Fin.ext_iff] using h
  have hPos' : ArrRuns w sPos (setR ρ2 rHI 0) p A ρ' p' A' c0 out := by rwa [hDec2]
  obtain ⟨cb_, hcb_, heb_⟩ := hPos'.seq (rClrI.seq rClrW)
  have hClrIB : ρ' rHI ≤ BF := hb'.2.2.2.2.2.2.2.2.2 rHI
  have hClrWB : ρ' rHWire ≤ BF := hb'.2.2.2.2.2.2.2.2.2 rHWire
  have rW1 : ArrRuns w (.whileDec rHI (.seq sPos (.seq (.base (clear rHI)) (.base (clear rHWire)))))
      ρ2 p A (setR (setR ρ' rHI 0) rHWire 0) p' A' (c0 + 12 * BF + 12) out :=
    arrRuns_out ⟨2 + cb_ + 1 + 2, by omega, ArrExec.whileDecS (by simp [ρ2, ρ1, setR, Fin.ext_iff]) heb_
      (ArrExec.whileDecZ (by simp [setR, Fin.ext_iff]))⟩ (by simp)
  have rW2 : ArrRuns w (.whileDec rHWire (.seq sZero (.base (clear rHWire)))) (setR (setR ρ' rHI 0) rHWire 0) p' A' (setR (setR ρ' rHI 0) rHWire 0) p' A' 2 [] :=
    ⟨2, Nat.le_refl _, ArrExec.whileDecZ (by simp)⟩
  refine arrRuns_out ((r1.seq (r2.seq (rW1.seq rW2))).mono ?_) (by simp)
  unfold cb; omega

/-- Set action bit `2*j` in array 0 (recording `HAct.drop`: `(true, false)`). -/
private def markDropAct : ArrStmt NR :=
  .seq (.base (setE rHP1 (.add (.reg rCIdx) (.reg rCIdx))))
    (.setBit 0 rHP1)

/-- Set action bit `2*j+1` in array 0 (recording `HAct.toCnotA`: `(false, true)`). -/
private def markToCnotAct : ArrStmt NR :=
  .seq (.base (setE rHP1 (.add (.add (.reg rCIdx) (.reg rCIdx)) (.const 1))))
    (.setBit 0 rHP1)

/-- Dispatch on `rCKnd ∈ {0, 1, 2, 3}` for gate `j = rCIdx` during the backward pass.
    Default array-0 bits `(false, false)` encode `HAct.keep`. -/
private def heisenbergBackDispatch : ArrStmt NR :=
  arrIfZ rCKnd
    -- kind 0: X -> keep (false, false), masks unchanged
    (.base .skip)
    (.seq (.base (.dec rCKnd))
      (arrIfZ rCKnd
        -- kind 1: CNOT -> keep (false, false), mapMasksCNOT
        (.seq (.base (.inc rCKnd)) mapMasksCNOT)
        (.seq (.base (.dec rCKnd))
          (arrIfZ rCKnd
            -- kind 2: Toffoli -> check a = b via eqE (0 iff equal)
            (.seq (.base (.inc rCKnd))
              (.seq (.base (.inc rCKnd))
                (.seq (.base (setE rHP1 (ReduceHUniform.eqE rCW1 rCW2)))
                  (arrIfZ rHP1
                    -- a = b: toCnotA (false, true) + mapMasksCNOT
                    (.seq markToCnotAct mapMasksCNOT)
                    -- a ≠ b: scanActiveLoop
                    (.seq scanActiveLoop
                      (arrIfZ rHAct
                        -- inactive: drop (true, false), masks unchanged
                        markDropAct
                        -- active: keep (false, false), mapMasksSplit
                        mapMasksSplit))))))
            -- kind 3: H -> keep (false, false), mapMasksH
            (.seq (.base (.inc rCKnd)) (.seq (.base (.inc rCKnd)) mapMasksH))))))

/-- Backward pass body for `whileDec rCL`. -/
private def heisenbergPass1Body : ArrStmt NR :=
  .seq (.base (setE rCIdx (.reg rCL)))
    (.seq (.base fetchGateStmt) heisenbergBackDispatch)

/-- Forward pass body for `whileDec rCL2`: emit gate `j = rCIdx` according to array 0 action bits.
    Bit `2*j` = true means `HAct.drop`; bit `2*j` = false and bit `2*j+1` = true means `HAct.toCnotA`. -/
private def heisenbergPass2Body : ArrStmt NR :=
  .seq (.base (setE rHP1 (.add (.reg rCIdx) (.reg rCIdx))))
    (.seq (.ifBit 0 rHP1
      (.base .skip)
      (.seq (.base fetchGateStmt)
        (.seq (.base (setE rHP2 (.add (.reg rHP1) (.const 1))))
          (.seq (.ifBit 0 rHP2
            (.seq (.base (setE rCKnd (.const 1))) (.base (setE rCW2 (.reg rCWT))))
            (.base .skip))
            (.base emitFetchedGateClean)))))
      (.base (.inc rCIdx)))

/-- Full 2-pass bit-array RM emitter for `heisenbergPrune`. -/
def heisenbergPruneEmitter : ArrStmt NR :=
  .seq (.base (ReduceHUniform.readHdr rCAnc rCOut))
    (.seq (.base (ReduceHUniform.emitQHeader rCAnc rCOut))
      (.seq (.base countGatesStmt)
        (.seq (.base (setE rHM (.add (.reg rN) (.reg rCAnc))))
          (.seq (.base (setE rHStride (.add (.reg rHM) (.reg rHM))))
            (.seq (.base (setE rHBase (.const 0)))
              (.seq (.base (setE rHCount (.const 1)))
                (.seq (.base (setE rHFree (.reg rHStride)))
                  (.seq (.base (setE rHP1 (.add (.reg rHM) (.reg rCOut))))
                    (.seq (.setBit 1 rHP1)
                      (.seq (.whileDec rCL heisenbergPass1Body)
                        (.seq (.base (clear rCIdx))
                          (.whileDec rCL2 heisenbergPass2Body))))))))))))

/-- Action assigned to gate `g` given suffix mask list `ms`. -/
private def gateHAct {m : Nat} (g : QGate m) (ms : List (PauliMask m)) : HAct :=
  match g with
  | .x _ | .cnot _ _ _ | .h _ => .keep
  | .toffoli a b t ha hb =>
    if a = b then .toCnotA
    else if isActiveToffoliMask (.toffoli a b t ha hb) ms then .keep
    else .drop

/-- Single-gate emission under action `act`. -/
private def singlePrunedOfAct {m : Nat} (g : QGate m) (act : HAct) : List (QGate m) :=
  match act, g with
  | .drop, _ => []
  | .keep, g => [g]
  | .toCnotA, .toffoli a _ t ha _ => [.cnot a t ha]
  | .toCnotA, g => [g]

private theorem singlePrunedOfAct_eq_heisenbergMaskPruneAux {m : Nat} (g : QGate m)
    (rest : List (QGate m)) (ms0 : List (PauliMask m)) :
    let res := heisenbergMaskPruneAux rest ms0
    singlePrunedOfAct g (gateHAct g res.2) ++ res.1 = (heisenbergMaskPruneAux (g :: rest) ms0).1 := by
  intro res
  cases g with
  | x _ | cnot _ _ _ | h _ => rfl
  | toffoli a b t ha hb =>
    simp only [heisenbergMaskPruneAux, gateHAct]
    by_cases hab : a = b
    · simp [hab, singlePrunedOfAct, res]
    · simp only [hab, ↓reduceIte]
      cases hact : isActiveToffoliMask (.toffoli a b t ha hb) res.2 <;> simp [singlePrunedOfAct, res]

/-- Count of active distinct-control Toffoli splits along `heisenbergMaskPruneAux`. -/
private def heisenbergMaskActiveSplits {m : Nat} (gs : List (QGate m))
    (ms0 : List (PauliMask m)) : Nat :=
  match gs with
  | [] => 0
  | g :: rest =>
    let (_, ms) := heisenbergMaskPruneAux rest ms0
    let s := heisenbergMaskActiveSplits rest ms0
    match g with
    | .toffoli a b t ha hb =>
      if a = b then s else if isActiveToffoliMask (.toffoli a b t ha hb) ms then s + 1 else s
    | _ => s

private theorem heisenbergMaskPruneAux_len {m : Nat} (gs : List (QGate m))
    (ms0 : List (PauliMask m)) :
    (heisenbergMaskPruneAux gs ms0).2.length = ms0.length * 4 ^ (heisenbergMaskActiveSplits gs ms0) := by
  induction gs with
  | nil => simp [heisenbergMaskPruneAux, heisenbergMaskActiveSplits]
  | cons g rest ih =>
    cases g with
    | x _ | cnot _ _ _ | h _ =>
      simp [heisenbergMaskPruneAux, heisenbergMaskStep, heisenbergMaskActiveSplits, ih]
    | toffoli a b t ha hb =>
      simp only [heisenbergMaskPruneAux, heisenbergMaskActiveSplits]
      by_cases hab : a = b
      · simp [hab, heisenbergMaskStep, isActiveToffoliMask, ih]
      · simp only [hab, ↓reduceIte]
        cases hact : isActiveToffoliMask (.toffoli a b t ha hb) (heisenbergMaskPruneAux rest ms0).2
        · simp [heisenbergMaskStep, hact, ih]
        · simp only [↓reduceIte, heisenbergMaskStep, hact]
          have hfl := flatMap_length_const (heisenbergMaskPruneAux rest ms0).2
            (fun mk => (toffoliDelta4 (mk.x a) (mk.x b) (mk.z t)).map (applyMaskDelta a b t mk)) 4
            (fun mk _ => by simp [toffoliDelta4_length])
          rw [hfl, ih, Nat.pow_succ, Nat.mul_assoc]

private theorem isActiveToffoliMask_eq_local {m : Nat} (g : QGate m)
    {ms : List (PauliMask m)} {obs : PauliObs m} (heq : MaskSetEq ms obs) :
    isActiveToffoliMask g ms = isActiveToffoli g obs := by
  cases g with
  | x _ | cnot _ _ _ | h _ => rfl
  | toffoli a b t ha hb =>
    simp only [isActiveToffoliMask, isActiveToffoli]
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, decide_false, Bool.not_false, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨mk, hmk, hnc⟩
        obtain ⟨term, hterm, rfl⟩ := (heq mk).mp hmk
        exact ⟨term, hterm, hnc⟩
      · rintro ⟨term, hterm, hnc⟩
        exact ⟨pauliToMask term.2, (heq _).mpr ⟨term, hterm, rfl⟩, hnc⟩

private theorem heisenbergMaskActiveSplits_eq {m : Nat} (gs : List (QGate m))
    {ms : List (PauliMask m)} {obs : PauliObs m} (heq : MaskSetEq ms obs) :
    heisenbergMaskActiveSplits gs ms = (heisenbergPruneAux gs obs).2.2 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have hms := (heisenbergMaskPruneAux_eq rest heq).2
    have hact := isActiveToffoliMask_eq_local g hms
    cases g with
    | x _ | cnot _ _ _ | h _ =>
      simp [heisenbergMaskActiveSplits, heisenbergPruneAux, heisenbergStep, isActiveToffoli, ih]
    | toffoli a b t ha hb =>
      simp only [heisenbergMaskActiveSplits, heisenbergPruneAux]
      by_cases hab : a = b
      · simp [hab, heisenbergStep, isActiveToffoli, ih]
      · simp only [hab, ↓reduceIte, hact]
        cases hta : isActiveToffoli (.toffoli a b t ha hb) (heisenbergPruneAux rest obs).2.1 <;>
          simp [heisenbergStep, hta, ih]

private theorem heisenbergMaskActiveSplits_drop_le {m : Nat} (gs : List (QGate m))
    (ms0 : List (PauliMask m)) (k : Nat) :
    heisenbergMaskActiveSplits (gs.drop k) ms0 ≤ heisenbergMaskActiveSplits gs ms0 := by
  induction gs generalizing k with
  | nil => simp
  | cons g rest ih =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ k' =>
      simp only [List.drop_succ_cons]
      have h1 := ih k'
      cases g with
      | x _ | cnot _ _ _ | h _ => exact h1
      | toffoli a b t ha hb =>
        simp only [heisenbergMaskActiveSplits]
        by_cases hab : a = b
        · simp [hab]; omega
        · simp only [hab, ↓reduceIte]
          cases isActiveToffoliMask (.toffoli a b t ha hb) (heisenbergMaskPruneAux rest ms0).2 <;> simp <;> omega

private theorem heisenbergPruneAux_snd_snd_eq {n : Nat} (c : QuantumCircuit n) :
    (heisenbergPruneAux c.gates [(1, pauliZ c.output)]).2.2 = heisenbergActiveSplits c := by
  have haux : ∀ (gs : List (QGate (n + c.ancillas))) (obs : PauliObs (n + c.ancillas)),
      (heisenbergPruneAux gs obs).2.2 = (heisenbergProp gs obs).2 ∧
      (heisenbergPruneAux gs obs).2.1 = (heisenbergProp gs obs).1 := by
    intro gs obs
    induction gs with
    | nil => exact ⟨rfl, rfl⟩
    | cons g rest ih =>
      rcases ih with ⟨hs, ho⟩
      cases g with
      | x _ | cnot _ _ _ | h _ =>
        simp [heisenbergPruneAux, heisenbergProp, heisenbergStep, hs, ho]
      | toffoli a b t ha hb =>
        simp only [heisenbergPruneAux, heisenbergProp, heisenbergStep, ho, hs]
        by_cases hab : a = b
        · simp [hab, isActiveToffoli]
        · simp only [hab, ↓reduceIte]
          cases isActiveToffoli (.toffoli a b t ha hb) (heisenbergProp rest obs).1 <;> simp
  exact (haux c.gates [(1, pauliZ c.output)]).1

private theorem markDropAct_spec {w : List OutSym} (BF j : Nat)
    (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hb : HBound BF ρ) (hj : ρ rCIdx = j) (h2j : 2 * j + 1 ≤ BF) :
    ∃ ρ' A', HAgree [rHP1] ρ ρ' ∧ HBound BF ρ' ∧
      (∀ i, A' 1 i = A 1 i) ∧
      A' 0 (2 * j) = true ∧ (∀ i, i ≠ 2 * j → A' 0 i = A 0 i) ∧
      ArrRuns w markDropAct ρ p A ρ' p A' (cb BF 700 2) [] := by
  let ρ1 := setR ρ rHP1 (2 * j)
  have r1 : ArrRuns w (.base (setE rHP1 (.add (.reg rCIdx) (.reg rCIdx)))) ρ p A ρ1 p A (cb BF 600 2) [] :=
    setE_arr' BF rHP1 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
      ρ p A hb.1 (by simp [Ex.AllLe, Ex.eval, hj]; omega) (hb.2.2.2.2.2.2.2.2.2 rHP1) (2 * j)
      (by simp [Ex.eval, hj]; omega) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb1 : HBound BF ρ1 := hBound_setR hb rHP1 (by decide) (2 * j) (by omega) (by decide)
  have rSet : ArrRuns w (.setBit 0 rHP1) ρ1 p A ρ1 p (setArr A 0 (2 * j)) (2 * (2 * j) + 3) [] :=
    ⟨2 * (ρ1 rHP1) + 3, by simp [ρ1], ArrExec.setBit⟩
  refine ⟨ρ1, setArr A 0 (2 * j), hAgree_setR (by decide) _ _, hb1,
    fun _ => by simp [setArr], by simp [setArr], fun i hi => by simp [setArr, hi], ?_⟩
  refine arrRuns_out ((r1.seq rSet).mono ?_) (by simp)
  have hBF1 : BF + 1 ≤ (BF + 1) ^ 2 := by
    calc BF + 1 = (BF + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (BF + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold cb; omega

private theorem markToCnotAct_spec {w : List OutSym} (BF j : Nat)
    (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hb : HBound BF ρ) (hj : ρ rCIdx = j) (h2j : 2 * j + 1 ≤ BF) :
    ∃ ρ' A', HAgree [rHP1] ρ ρ' ∧ HBound BF ρ' ∧
      (∀ i, A' 1 i = A 1 i) ∧
      A' 0 (2 * j + 1) = true ∧ (∀ i, i ≠ 2 * j + 1 → A' 0 i = A 0 i) ∧
      ArrRuns w markToCnotAct ρ p A ρ' p A' (cb BF 700 2) [] := by
  let ρ1 := setR ρ rHP1 (2 * j + 1)
  have r1 : ArrRuns w (.base (setE rHP1 (.add (.add (.reg rCIdx) (.reg rCIdx)) (.const 1)))) ρ p A ρ1 p A (cb BF 600 2) [] :=
    setE_arr' BF rHP1 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
      ρ p A hb.1 (by simp [Ex.AllLe, Ex.eval, hj]; omega) (hb.2.2.2.2.2.2.2.2.2 rHP1) (2 * j + 1)
      (by simp [Ex.eval, hj]; omega) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb1 : HBound BF ρ1 := hBound_setR hb rHP1 (by decide) (2 * j + 1) h2j (by decide)
  have rSet : ArrRuns w (.setBit 0 rHP1) ρ1 p A ρ1 p (setArr A 0 (2 * j + 1)) (2 * (2 * j + 1) + 3) [] :=
    ⟨2 * (ρ1 rHP1) + 3, by simp [ρ1], ArrExec.setBit⟩
  refine ⟨ρ1, setArr A 0 (2 * j + 1), hAgree_setR (by decide) _ _, hb1,
    fun _ => by simp [setArr], by simp [setArr], fun i hi => by simp [setArr, hi], ?_⟩
  refine arrRuns_out ((r1.seq rSet).mono ?_) (by simp)
  have hBF1 : BF + 1 ≤ (BF + 1) ^ 2 := by
    calc BF + 1 = (BF + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (BF + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold cb; omega

/-- Helper: `HAgree` for `setR (setR ρ rHI v1) rHWire v2`. -/
private theorem hAgree_setIW (ρ : Regs NR) (v1 v2 : Nat) :
    HAgree [rHBase, rHFree, rHCount, rHNewBase, rHNewCnt, rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3, rHAct]
      ρ (setR (setR ρ rHI v1) rHWire v2) :=
  fun x hx => by
    have hi : x ≠ rHI := fun h => hx (by simp [h])
    have hw : x ≠ rHWire := fun h => hx (by simp [h])
    simp [setR, hi, hw]

/-- Helper: 1-step `dec` on `rCKnd` to target value `v`. -/
private theorem arrRuns_dec_eq {w : List OutSym} (r : Rg) (ρ : Regs NR) (p : Nat) (A : Arrs)
    (v : Nat) (hv : ρ r - 1 = v) :
    ArrRuns w (.base (.dec r)) ρ p A (setR ρ r v) p A 2 [] := by
  refine ⟨2, Nat.le_refl _, ?_⟩
  rw [← hv]; exact ArrExec.base (Exec.dec r ρ p)

/-- Helper: 1-step `inc` on `rCKnd` to target value `v`. -/
private theorem arrRuns_inc_eq {w : List OutSym} (r : Rg) (ρ : Regs NR) (p : Nat) (A : Arrs)
    (v : Nat) (hv : ρ r + 1 = v) :
    ArrRuns w (.base (.inc r)) ρ p A (setR ρ r v) p A 1 [] := by
  refine ⟨1, Nat.le_refl _, ?_⟩
  rw [← hv]; exact ArrExec.base (Exec.inc r ρ p)

/-- Spec for `heisenbergBackDispatch` on gate `g = c.gates[j]`. -/
private theorem heisenbergBackDispatch_spec {w : List OutSym} {m : Nat} (BF j : Nat)
    (base free : Nat) (g : QGate m) (ms : List (PauliMask m))
    (ρ : Regs NR) (p : Nat) (A : Arrs)
    (hb : HBound BF ρ) (hm : ρ rHM = m) (hstr : ρ rHStride = 2 * m)
    (hba : ρ rHBase = base) (hfr : ρ rHFree = free) (hcnt : ρ rHCount = ms.length)
    (hj : ρ rCIdx = j) (h2j : 2 * j + 1 ≤ BF)
    (hK : ρ rCKnd = gateKind g) (h1 : ρ rCW1 = gateW1 g) (h2 : ρ rCW2 = gateW2 g) (hT : ρ rCWT = gateWT g)
    (hML : MaskListAt m base ms A) (hDisj : base + ms.length * (2 * m) ≤ free)
    (hFr : FreshFrom free A)
    (hFreeB : free + (heisenbergMaskStep g ms).length * (2 * m) ≤ BF)
    (hCntB : (heisenbergMaskStep g ms).length ≤ BF)
    (hZeroAtJ : A 0 (2 * j) = false ∧ A 0 (2 * j + 1) = false) :
    let ms' := heisenbergMaskStep g ms
    let act := gateHAct g ms
    ∃ ρ' A' base' free',
      HAgree [rHBase, rHFree, rHCount, rHNewBase, rHNewCnt, rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3, rHAct] ρ ρ' ∧
      HBound BF ρ' ∧
      ρ' rHBase = base' ∧ ρ' rHFree = free' ∧ ρ' rHCount = ms'.length ∧
      base' + ms'.length * (2 * m) ≤ free' ∧
      free' ≤ free + ms'.length * (2 * m) ∧
      MaskListAt m base' ms' A' ∧
      FreshFrom free' A' ∧
      A' 0 (2 * j) = act.b0 ∧ A' 0 (2 * j + 1) = act.b1 ∧
      (∀ i, i ≠ 2 * j → i ≠ 2 * j + 1 → A' 0 i = A 0 i) ∧
      ArrRuns w heisenbergBackDispatch ρ p A ρ' p A' (cb BF 48000 4) [] := by
  intro ms' act
  have h1BF : 1 ≤ BF := by omega
  have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hBF3 : (BF + 1) ^ 3 ≤ (BF + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hBF_le : BF ≤ (BF + 1) ^ 4 := Nat.le_trans (by omega) (Nat.le_self_pow (by decide : 4 ≠ 0) (BF + 1))
  have h1le : 1 ≤ (BF + 1) ^ 4 := Nat.one_le_pow 4 (BF + 1) (by omega)
  cases g with
  | x t =>
    simp only [gateKind] at hK
    let ρ0 := setR (setR ρ rHI 0) rHWire 0
    have hb0 : HBound BF ρ0 := hBound_setR (hBound_setR hb rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 0 (by omega) (by decide)
    let ρf := setR ρ0 rHWire 0
    have hbf : HBound BF ρf := hBound_setR hb0 rHWire (by decide) 0 (by omega) (by decide)
    have hAgAll : HAgree [rHBase, rHFree, rHCount, rHNewBase, rHNewCnt, rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3, rHAct] ρ ρf :=
      fun x hx => by
        have hw : x ≠ rHWire := fun h => hx (by simp [h])
        calc ρ x = ρ0 x := hAgree_setIW ρ 0 0 x hx
          _ = ρf x := by simp [ρf, setR, hw]
    have hmsx : ms' = ms := by
      simp only [ms', heisenbergMaskStep]
      exact List.map_id ms
    refine ⟨ρf, A, base, free, hAgAll, hbf,
      by simp [ρf, ρ0, setR, Fin.ext_iff, hba],
      by simp [ρf, ρ0, setR, Fin.ext_iff, hfr],
      by rw [hmsx]; simp [ρf, ρ0, setR, Fin.ext_iff, hcnt],
      by rw [hmsx]; exact hDisj, by omega, by rw [hmsx]; exact hML, hFr,
      by simp [act, gateHAct, HAct.b0, hZeroAtJ.1],
      by simp [act, gateHAct, HAct.b1, hZeroAtJ.2],
      fun _ _ _ => rfl, ?_⟩
    have rSkip : ArrRuns w (.base .skip) ρ0 p A ρ0 p A 1 [] := ⟨0, Nat.zero_le 1, ArrExec.base (Exec.skip ρ0 p)⟩
    exact (arrIfZ_spec_zero BF h1BF rCKnd _ _ ρ ρ0 p p A A 1 [] hb hK hb0 rSkip).mono (by unfold cb; omega)
  | cnot a t hat =>
    simp only [gateKind, gateW1, gateWT] at hK h1 hT
    simp only [heisenbergMaskStep, isActiveToffoliMask, Bool.false_eq_true, ↓reduceIte, List.length_map] at hFreeB
    let ρa := setR (setR ρ rHI 0) rHWire 1
    have hba_ : HBound BF ρa := hBound_setR (hBound_setR hb rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 1 (by omega) (by decide)
    let ρb := setR ρa rCKnd 0
    have rDec := arrRuns_dec_eq (w := w) rCKnd ρa p A 0 (by simp [ρa, setR, Fin.ext_iff, hK])
    have hbb_ : HBound BF ρb := hBound_setR hba_ rCKnd (by decide) 0 (by omega) (by decide)
    let ρc := setR (setR ρb rHI 0) rHWire 0
    have hbc_ : HBound BF ρc := hBound_setR (hBound_setR hbb_ rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 0 (by omega) (by decide)
    let ρd := setR ρc rCKnd 1
    have rInc := arrRuns_inc_eq (w := w) rCKnd ρc p A 1 (by simp [ρc, ρb, setR, Fin.ext_iff])
    have hbd_ : HBound BF ρd := hBound_setR hbc_ rCKnd (by decide) 1 (by omega) (by decide)
    obtain ⟨ρ2, A2, hAg2, hb2, hba2, hfr2, hML2, hFr2, hOnly2, rMap⟩ :=
      mapMasksCNOT_spec BF base free a t hat ms ρd p A hbd_
        (by simp [ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hm])
        (by simp [ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hstr])
        (by simp [ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hba])
        (by simp [ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hfr])
        (by simp [ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hcnt])
        (by simp [ρd, ρc, ρb, ρa, setR, Fin.ext_iff, h1])
        (by simp [ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hT])
        hML hDisj hFr hFreeB
    let ρ2' := setR ρ2 rHWire 0
    have hb2' : HBound BF ρ2' := hBound_setR hb2 rHWire (by decide) 0 (by omega) (by decide)
    let ρf := setR (setR ρ2' rHI 0) rHWire 0
    have hbf : HBound BF ρf := hBound_setR (hBound_setR hb2' rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 0 (by omega) (by decide)
    have hAgAll : HAgree [rHBase, rHFree, rHCount, rHNewBase, rHNewCnt, rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3, rHAct] ρ ρf :=
      fun x hx => by
        have hi : x ≠ rHI := fun h => hx (by simp [h])
        have hw : x ≠ rHWire := fun h => hx (by simp [h])
        by_cases hkx : x = rCKnd
        · subst hkx
          calc ρ rCKnd = 1 := hK
            _ = ρd rCKnd := by simp [ρd]
            _ = ρ2 rCKnd := hAg2 rCKnd (by decide)
            _ = ρf rCKnd := by simp [ρf, ρ2', setR, Fin.ext_iff]
        · calc ρ x = ρd x := by simp [ρd, ρc, ρb, ρa, setR, hi, hw, hkx]
            _ = ρ2 x := hAg2 x (fun hm' => hx (by simp only [List.mem_cons] at hm' ⊢; rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> simp_all))
            _ = ρf x := by simp [ρf, ρ2', setR, hi, hw]
    refine ⟨ρf, A2, free, free + ms.length * (2 * m), hAgAll, hbf,
      by simp [ρf, ρ2', setR, Fin.ext_iff, hba2], by simp [ρf, ρ2', setR, Fin.ext_iff, hfr2],
      by simp [ρf, ρ2', setR, Fin.ext_iff]; rw [← hAg2 rHCount (by decide)]; simp [ms', heisenbergMaskStep, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hcnt],
      by simp [ms', heisenbergMaskStep], by simp [ms', heisenbergMaskStep],
      hML2, hFr2,
      by simp [act, gateHAct, HAct.b0]; rw [hOnly2.1]; exact hZeroAtJ.1,
      by simp [act, gateHAct, HAct.b1]; rw [hOnly2.1]; exact hZeroAtJ.2,
      fun i _ _ => hOnly2.1 i, ?_⟩
    exact (arrIfZ_spec_pos BF h1BF rCKnd _ _ ρ ρ2' p p A A2 _ [] hb (by omega) hb2'
      (arrRuns_out (rDec.seq (arrIfZ_spec_zero BF h1BF rCKnd _ _ ρb ρ2 p p A A2 _ [] hbb_ (by simp [ρb]) hb2
        (arrRuns_out (rInc.seq rMap) (by simp)))) (by simp))).mono (by unfold cb; omega)
  | h t =>
    simp only [gateKind, gateWT] at hK hT
    simp only [heisenbergMaskStep, isActiveToffoliMask, Bool.false_eq_true, ↓reduceIte, List.length_map] at hFreeB
    have h2BF : 2 ≤ BF := by
      have := hb.2.2.2.2.2.2.2.2.2 rCKnd; omega
    have h3BF : 3 ≤ BF := by
      have := hb.2.2.2.2.2.2.2.2.2 rCKnd; omega
    let ρa := setR (setR ρ rHI 0) rHWire 1
    have hba_ : HBound BF ρa := hBound_setR (hBound_setR hb rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 1 (by omega) (by decide)
    let ρb := setR ρa rCKnd 2
    have rD1 := arrRuns_dec_eq (w := w) rCKnd ρa p A 2 (by simp [ρa, setR, Fin.ext_iff, hK])
    have hbb_ : HBound BF ρb := hBound_setR hba_ rCKnd (by decide) 2 h2BF (by decide)
    let ρc := setR (setR ρb rHI 0) rHWire 1
    have hbc_ : HBound BF ρc := hBound_setR (hBound_setR hbb_ rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 1 (by omega) (by decide)
    let ρd := setR ρc rCKnd 1
    have rD2 := arrRuns_dec_eq (w := w) rCKnd ρc p A 1 (by simp [ρc, ρb, setR, Fin.ext_iff])
    have hbd_ : HBound BF ρd := hBound_setR hbc_ rCKnd (by decide) 1 h1BF (by decide)
    let ρe := setR (setR ρd rHI 0) rHWire 1
    have hbe_ : HBound BF ρe := hBound_setR (hBound_setR hbd_ rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 1 (by omega) (by decide)
    let ρg1 := setR ρe rCKnd 2
    have rI1 := arrRuns_inc_eq (w := w) rCKnd ρe p A 2 (by simp [ρe, ρd, setR, Fin.ext_iff])
    let ρg2 := setR ρg1 rCKnd 3
    have rI2 := arrRuns_inc_eq (w := w) rCKnd ρg1 p A 3 (by simp [ρg1])
    have hbg2 : HBound BF ρg2 := hBound_setR (hBound_setR hbe_ rCKnd (by decide) 2 h2BF (by decide)) rCKnd (by decide) 3 h3BF (by decide)
    obtain ⟨ρ2, A2, hAg2, hb2, hba2, hfr2, hML2, hFr2, hOnly2, rMap⟩ :=
      mapMasksH_spec BF base free t ms ρg2 p A hbg2
        (by simp [ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hm])
        (by simp [ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hstr])
        (by simp [ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hba])
        (by simp [ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hfr])
        (by simp [ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hcnt])
        (by simp [ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hT])
        hML hDisj hFr hFreeB
    let ρ2a := setR (setR ρ2 rHI 0) rHWire 0
    have hb2a : HBound BF ρ2a := hBound_setR (hBound_setR hb2 rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 0 (by omega) (by decide)
    let ρ2b := setR (setR ρ2a rHI 0) rHWire 0
    have hb2b : HBound BF ρ2b := hBound_setR (hBound_setR hb2a rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 0 (by omega) (by decide)
    let ρf := setR (setR ρ2b rHI 0) rHWire 0
    have hbf : HBound BF ρf := hBound_setR (hBound_setR hb2b rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 0 (by omega) (by decide)
    have hAgAll : HAgree [rHBase, rHFree, rHCount, rHNewBase, rHNewCnt, rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3, rHAct] ρ ρf :=
      fun x hx => by
        have hi : x ≠ rHI := fun h => hx (by simp [h])
        have hw : x ≠ rHWire := fun h => hx (by simp [h])
        by_cases hkx : x = rCKnd
        · subst hkx
          calc ρ rCKnd = 3 := hK
            _ = ρg2 rCKnd := by simp [ρg2]
            _ = ρ2 rCKnd := hAg2 rCKnd (by decide)
            _ = ρf rCKnd := by simp [ρf, ρ2b, ρ2a, setR, Fin.ext_iff]
        · calc ρ x = ρg2 x := by simp [ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, hi, hw, hkx]
            _ = ρ2 x := hAg2 x (fun hm' => hx (by simp only [List.mem_cons] at hm' ⊢; rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> simp_all))
            _ = ρf x := by simp [ρf, ρ2b, ρ2a, setR, hi, hw]
    refine ⟨ρf, A2, free, free + ms.length * (2 * m), hAgAll, hbf,
      by simp [ρf, ρ2b, ρ2a, setR, Fin.ext_iff, hba2], by simp [ρf, ρ2b, ρ2a, setR, Fin.ext_iff, hfr2],
      by simp [ρf, ρ2b, ρ2a, setR, Fin.ext_iff]; rw [← hAg2 rHCount (by decide)]; simp [ms', heisenbergMaskStep, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hcnt],
      by simp [ms', heisenbergMaskStep], by simp [ms', heisenbergMaskStep],
      hML2, hFr2,
      by simp [act, gateHAct, HAct.b0]; rw [hOnly2.1]; exact hZeroAtJ.1,
      by simp [act, gateHAct, HAct.b1]; rw [hOnly2.1]; exact hZeroAtJ.2,
      fun i _ _ => hOnly2.1 i, ?_⟩
    exact (arrIfZ_spec_pos BF h1BF rCKnd _ _ ρ ρ2b p p A A2 _ [] hb (by omega) hb2b
      (arrRuns_out (rD1.seq (arrIfZ_spec_pos BF h1BF rCKnd _ _ ρb ρ2a p p A A2 _ [] hbb_ (by simp [ρb]) hb2a
        (arrRuns_out (rD2.seq (arrIfZ_spec_pos BF h1BF rCKnd _ _ ρd ρ2 p p A A2 _ [] hbd_ (by simp [ρd]) hb2
          (arrRuns_out (rI1.seq (rI2.seq rMap)) (by simp)))) (by simp)))) (by simp))).mono (by unfold cb; omega)
  | toffoli a b t ha hb_ =>
    simp only [gateKind, gateW1, gateW2, gateWT] at hK h1 h2 hT
    have hmB : m ≤ BF := by rw [← hm]; exact hb.2.2.2.2.2.2.2.2.2 rHM
    have h2BF : 2 ≤ BF := by have := hb.2.2.2.2.2.2.2.2.2 rCKnd; omega
    let ρa := setR (setR ρ rHI 0) rHWire 1
    have hba_ : HBound BF ρa := hBound_setR (hBound_setR hb rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 1 h1BF (by decide)
    let ρb := setR ρa rCKnd 1
    have rD1 := arrRuns_dec_eq (w := w) rCKnd ρa p A 1 (by simp [ρa, setR, Fin.ext_iff, hK])
    have hbb_ : HBound BF ρb := hBound_setR hba_ rCKnd (by decide) 1 h1BF (by decide)
    let ρc := setR (setR ρb rHI 0) rHWire 1
    have hbc_ : HBound BF ρc := hBound_setR (hBound_setR hbb_ rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 1 h1BF (by decide)
    let ρd := setR ρc rCKnd 0
    have rD2 := arrRuns_dec_eq (w := w) rCKnd ρc p A 0 (by simp [ρc, ρb, setR, Fin.ext_iff])
    have hbd_ : HBound BF ρd := hBound_setR hbc_ rCKnd (by decide) 0 (by omega) (by decide)
    let ρe := setR (setR ρd rHI 0) rHWire 0
    have hbe_ : HBound BF ρe := hBound_setR (hBound_setR hbd_ rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 0 (by omega) (by decide)
    let ρg1 := setR ρe rCKnd 1
    have rI1 := arrRuns_inc_eq (w := w) rCKnd ρe p A 1 (by simp [ρe, ρd, setR, Fin.ext_iff])
    let ρg2 := setR ρg1 rCKnd 2
    have rI2 := arrRuns_inc_eq (w := w) rCKnd ρg1 p A 2 (by simp [ρg1])
    have hbg2 : HBound BF ρg2 := hBound_setR (hBound_setR hbe_ rCKnd (by decide) 1 h1BF (by decide)) rCKnd (by decide) 2 h2BF (by decide)
    let ev := (a.val - b.val) + (b.val - a.val)
    let ρeq := setR ρg2 rHP1 ev
    have rEq : ArrRuns w (.base (setE rHP1 (ReduceHUniform.eqE rCW1 rCW2))) ρg2 p A ρeq p A (cb BF 600 2) [] :=
      setE_arr' BF rHP1 (by decide) _
        ⟨fun r hr => by simp [ReduceHUniform.eqE, Ex.regs] at hr; rcases hr with (rfl | rfl) | (rfl | rfl) <;> decide, by simp [ReduceHUniform.eqE, Ex.need]⟩
        ρg2 p A hbg2.1 (by simp [ReduceHUniform.eqE, Ex.AllLe, Ex.eval, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, h1, h2]; have := a.isLt; have := b.isLt; omega)
        (hbg2.2.2.2.2.2.2.2.2.2 rHP1) ev (by simp [ReduceHUniform.eqE, Ex.eval, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, h1, h2, ev]) ⟨by simp [ReduceHUniform.eqE, Ex.cc], by simp [ReduceHUniform.eqE, Ex.dd]⟩
    have hbeq : HBound BF ρeq := hBound_setR hbg2 rHP1 (by decide) ev (by have := a.isLt; have := b.isLt; omega) (by decide)
    have wrapEq : ∀ (ρend : Regs NR) (Aend : Arrs) (cend : Nat),
        HBound BF ρend → cend ≤ cb BF 43000 4 →
        ArrRuns w (arrIfZ rHP1 (.seq markToCnotAct mapMasksCNOT)
          (.seq scanActiveLoop (arrIfZ rHAct markDropAct mapMasksSplit)))
          ρeq p A ρend p Aend cend [] →
        let ρf := setR (setR (setR (setR (setR ρend rHWire 0) rHI 0) rHWire 0) rHI 0) rHWire 0
        HBound BF ρf ∧ ArrRuns w heisenbergBackDispatch ρ p A ρf p Aend (cb BF 48000 4) [] := by
      intro ρend Aend cend hbend hcend rInner
      let ρ2a := setR ρend rHWire 0
      have hb2a : HBound BF ρ2a := hBound_setR hbend rHWire (by decide) 0 (by omega) (by decide)
      let ρ2b := setR (setR ρ2a rHI 0) rHWire 0
      have hb2b : HBound BF ρ2b := hBound_setR (hBound_setR hb2a rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 0 (by omega) (by decide)
      let ρf := setR (setR ρ2b rHI 0) rHWire 0
      have hbf : HBound BF ρf := hBound_setR (hBound_setR hb2b rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 0 (by omega) (by decide)
      exact ⟨hbf, (arrIfZ_spec_pos BF h1BF rCKnd _ _ ρ ρ2b p p A Aend _ [] hb (by omega) hb2b
        (arrRuns_out (rD1.seq (arrIfZ_spec_pos BF h1BF rCKnd _ _ ρb ρ2a p p A Aend _ [] hbb_ (by simp [ρb]) hb2a
          (arrRuns_out (rD2.seq (arrIfZ_spec_zero BF h1BF rCKnd _ _ ρd ρend p p A Aend _ [] hbd_ (by simp [ρd]) hbend
            (arrRuns_out (rI1.seq (rI2.seq (rEq.seq rInner))) (by simp)))) (by simp)))) (by simp))).mono (by unfold cb at hcend ⊢; omega)⟩
    by_cases hab : a = b
    · have hev0 : ev = 0 := by simp [ev, hab]
      have hFreeB' : free + ms.length * (2 * m) ≤ BF := by
        simpa [heisenbergMaskStep, isActiveToffoliMask, hab] using hFreeB
      let ρeq0 := setR (setR ρeq rHI 0) rHWire 0
      have hbeq0 : HBound BF ρeq0 := hBound_setR (hBound_setR hbeq rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 0 (by omega) (by decide)
      obtain ⟨ρ1, A1, hAg1, hb1, hA1_1, hA0_2j1, hA0_oth, rMark⟩ :=
        markToCnotAct_spec BF j ρeq0 p A hbeq0 (by simp [ρeq0, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hj]) h2j
      have hML1 : MaskListAt m base ms A1 := fun k hk w' => by
        have h := hML k hk w'; exact ⟨by rw [hA1_1]; exact h.1, by rw [hA1_1]; exact h.2⟩
      have hFr1 : FreshFrom free A1 := fun i hi => by rw [hA1_1]; exact hFr i hi
      obtain ⟨ρ2, A2, hAg2, hb2, hba2, hfr2, hML2, hFr2, hOnly2, rMap⟩ :=
        mapMasksCNOT_spec BF base free a t ha ms ρ1 p A1 hb1
          (by rw [← hAg1 rHM (by decide)]; simp [ρeq0, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hm])
          (by rw [← hAg1 rHStride (by decide)]; simp [ρeq0, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hstr])
          (by rw [← hAg1 rHBase (by decide)]; simp [ρeq0, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hba])
          (by rw [← hAg1 rHFree (by decide)]; simp [ρeq0, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hfr])
          (by rw [← hAg1 rHCount (by decide)]; simp [ρeq0, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hcnt])
          (by rw [← hAg1 rCW1 (by decide)]; simp [ρeq0, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, h1])
          (by rw [← hAg1 rCWT (by decide)]; simp [ρeq0, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hT])
          hML1 hDisj hFr1 hFreeB'
      let ρend := setR ρ2 rHWire 0
      have hbend : HBound BF ρend := hBound_setR hb2 rHWire (by decide) 0 (by omega) (by decide)
      obtain ⟨hbf, rAll⟩ := wrapEq ρend A2 _ hbend (by unfold cb; omega)
        (arrIfZ_spec_zero BF h1BF rHP1 _ _ ρeq ρ2 p p A A2 _ [] hbeq (by simp [ρeq, hev0]) hb2
          (arrRuns_out (rMark.seq rMap) (by simp)))
      let ρf := setR (setR (setR (setR (setR ρend rHWire 0) rHI 0) rHWire 0) rHI 0) rHWire 0
      have hAgAll : HAgree [rHBase, rHFree, rHCount, rHNewBase, rHNewCnt, rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3, rHAct] ρ ρf :=
        fun x hx => by
          have hi : x ≠ rHI := fun h => hx (by simp [h])
          have hw : x ≠ rHWire := fun h => hx (by simp [h])
          have hp1 : x ≠ rHP1 := fun h => hx (by simp [h])
          by_cases hkx : x = rCKnd
          · subst hkx
            calc ρ rCKnd = 2 := hK
              _ = ρeq0 rCKnd := by simp [ρeq0, ρeq, ρg2, setR, Fin.ext_iff]
              _ = ρ1 rCKnd := hAg1 rCKnd (by decide)
              _ = ρ2 rCKnd := hAg2 rCKnd (by decide)
              _ = ρf rCKnd := by simp [ρf, ρend, setR, Fin.ext_iff]
          · calc ρ x = ρeq0 x := by simp [ρeq0, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, hi, hw, hp1, hkx]
              _ = ρ1 x := hAg1 x (fun hm' => hx (by simp only [List.mem_cons] at hm' ⊢; rcases hm' with rfl | h <;> simp_all))
              _ = ρ2 x := hAg2 x (fun hm' => hx (by simp only [List.mem_cons] at hm' ⊢; rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> simp_all))
              _ = ρf x := by simp [ρf, ρend, setR, hi, hw]
      have hms_eq : ms' = ms.map (heisenbergMaskCliffordStep (.cnot a t ha)) := by
        simp [ms', heisenbergMaskStep, isActiveToffoliMask, heisenbergMaskCliffordStep, hab]
      refine ⟨ρf, A2, free, free + ms.length * (2 * m), hAgAll, hbf,
        by simp [ρf, ρend, setR, Fin.ext_iff, hba2], by simp [ρf, ρend, setR, Fin.ext_iff, hfr2],
        by rw [hms_eq]; simp [ρf, ρend, setR, Fin.ext_iff]; rw [← hAg2 rHCount (by decide), ← hAg1 rHCount (by decide)]; simp [ρeq0, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hcnt],
        by rw [hms_eq]; simp, by rw [hms_eq]; simp,
        by rw [hms_eq]; exact hML2, hFr2,
        by simp [act, gateHAct, hab, HAct.b0]; rw [hOnly2.1, hA0_oth (2 * j) (by omega)]; exact hZeroAtJ.1,
        by simp [act, gateHAct, hab, HAct.b1]; rw [hOnly2.1]; exact hA0_2j1,
        fun i _ hi2 => by rw [hOnly2.1]; exact hA0_oth i hi2, rAll⟩
    · have hevNe : ev ≠ 0 := by intro h0; apply hab; apply Fin.ext; dsimp [ev] at h0; omega
      have hEndBase : base + ms.length * (2 * m) ≤ BF := by
        have h1' : free ≤ BF := by rw [← hfr]; exact hb.2.2.2.2.2.2.2.2.2 rHFree
        omega
      let ρeq1 := setR (setR ρeq rHI 0) rHWire 1
      have hbeq1 : HBound BF ρeq1 := hBound_setR (hBound_setR hbeq rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 1 h1BF (by decide)
      obtain ⟨ρs, hAgs, hbs, hActs, rScan⟩ :=
        scanActiveLoop_spec BF base a b t ms ρeq1 p A hbeq1
          (by simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hm])
          (by simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hstr])
          (by simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hba])
          (by simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hcnt])
          (by simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, h1])
          (by simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, h2])
          (by simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hT]) hML hEndBase
      cases hActB : isActiveToffoliMask (.toffoli a b t ha hb_) ms
      · -- Inactive: markDropAct (true, false), masks unchanged
        have hAct0 : ρs rHAct = 0 := by
          have hAny : ms.any (fun mk => !toffoliCommutesMask a b t mk) = false := by
            simpa [isActiveToffoliMask, hab] using hActB
          rw [hActs, hAny]; rfl
        let ρs0 := setR (setR ρs rHI 0) rHWire 0
        have hbs0 : HBound BF ρs0 := hBound_setR (hBound_setR hbs rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 0 (by omega) (by decide)
        obtain ⟨ρ1, A1, hAg1, hb1, hA1_1, hA0_2j, hA0_oth, rMark⟩ :=
          markDropAct_spec BF j ρs0 p A hbs0
            (by simp [ρs0, setR, Fin.ext_iff]; rw [← hAgs rCIdx (by decide)]; simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hj]) h2j
        have hML1 : MaskListAt m base ms A1 := fun k hk w' => by
          have h := hML k hk w'; exact ⟨by rw [hA1_1]; exact h.1, by rw [hA1_1]; exact h.2⟩
        have hFr1 : FreshFrom free A1 := fun i hi => by rw [hA1_1]; exact hFr i hi
        let ρs1 := setR ρ1 rHWire 0
        have hbs1 : HBound BF ρs1 := hBound_setR hb1 rHWire (by decide) 0 (by omega) (by decide)
        let ρend := setR (setR ρs1 rHI 0) rHWire 0
        have hbend : HBound BF ρend := hBound_setR (hBound_setR hbs1 rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 0 (by omega) (by decide)
        obtain ⟨hbf, rAll⟩ := wrapEq ρend A1 _ hbend (by unfold cb; omega)
          (arrIfZ_spec_pos BF h1BF rHP1 _ _ ρeq ρs1 p p A A1 _ [] hbeq (by simp [ρeq, hevNe]) hbs1
            (arrRuns_out (rScan.seq (arrIfZ_spec_zero BF h1BF rHAct _ _ ρs ρ1 p p A A1 _ [] hbs hAct0 hb1 rMark)) (by simp)))
        let ρf := setR (setR (setR (setR (setR ρend rHWire 0) rHI 0) rHWire 0) rHI 0) rHWire 0
        have hAgAll : HAgree [rHBase, rHFree, rHCount, rHNewBase, rHNewCnt, rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3, rHAct] ρ ρf :=
          fun x hx => by
            have hi : x ≠ rHI := fun h => hx (by simp [h])
            have hw : x ≠ rHWire := fun h => hx (by simp [h])
            have hp1 : x ≠ rHP1 := fun h => hx (by simp [h])
            by_cases hkx : x = rCKnd
            · subst hkx
              calc ρ rCKnd = 2 := hK
                _ = ρeq1 rCKnd := by simp [ρeq1, ρeq, ρg2, setR, Fin.ext_iff]
                _ = ρs rCKnd := hAgs rCKnd (by decide)
                _ = ρs0 rCKnd := by simp [ρs0, setR, Fin.ext_iff]
                _ = ρ1 rCKnd := hAg1 rCKnd (by decide)
                _ = ρf rCKnd := by simp [ρf, ρend, ρs1, setR, Fin.ext_iff]
            · calc ρ x = ρeq1 x := by simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, hi, hw, hp1, hkx]
                _ = ρs x := hAgs x (fun hm' => hx (by simp only [List.mem_cons] at hm' ⊢; rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | h <;> simp_all))
                _ = ρs0 x := by simp [ρs0, setR, hi, hw]
                _ = ρ1 x := hAg1 x (fun hm' => hx (by simp only [List.mem_cons] at hm' ⊢; rcases hm' with rfl | h <;> simp_all))
                _ = ρf x := by simp [ρf, ρend, ρs1, setR, hi, hw]
        have hms_eq : ms' = ms := by
          have hid : heisenbergMaskCliffordStep (.toffoli a b t ha hb_) = id :=
            funext fun mk => by simp [heisenbergMaskCliffordStep, hab]
          simp only [ms', heisenbergMaskStep, hActB, Bool.false_eq_true, ↓reduceIte, hid, List.map_id]
        refine ⟨ρf, A1, base, free, hAgAll, hbf,
          by simp [ρf, ρend, ρs1, setR, Fin.ext_iff]; rw [← hAg1 rHBase (by decide)]; simp [ρs0, setR, Fin.ext_iff]; rw [← hAgs rHBase (by decide)]; simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hba],
          by simp [ρf, ρend, ρs1, setR, Fin.ext_iff]; rw [← hAg1 rHFree (by decide)]; simp [ρs0, setR, Fin.ext_iff]; rw [← hAgs rHFree (by decide)]; simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hfr],
          by rw [hms_eq]; simp [ρf, ρend, ρs1, setR, Fin.ext_iff]; rw [← hAg1 rHCount (by decide)]; simp [ρs0, setR, Fin.ext_iff]; rw [← hAgs rHCount (by decide)]; simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hcnt],
          by rw [hms_eq]; exact hDisj, by omega, by rw [hms_eq]; exact hML1, hFr1,
          by simp [act, gateHAct, hab, hActB, HAct.b0, hA0_2j],
          by simp [act, gateHAct, hab, hActB, HAct.b1]; rw [hA0_oth (2 * j + 1) (by omega)]; exact hZeroAtJ.2,
          fun i hi1 _ => hA0_oth i hi1, rAll⟩
      · -- Active: keep (false, false), mapMasksSplit
        have hAct1 : ρs rHAct = 1 := by
          have hAny : ms.any (fun mk => !toffoliCommutesMask a b t mk) = true := by
            simpa [isActiveToffoliMask, hab] using hActB
          rw [hActs, hAny]; rfl
        have hf4len : (ms.flatMap (fun mk => (toffoliDelta4 (mk.x a) (mk.x b) (mk.z t)).map (applyMaskDelta a b t mk))).length = 4 * ms.length := by
          rw [flatMap_length_const _ _ 4 (fun mk _ => by simp [toffoliDelta4_length]), Nat.mul_comm]
        have hFreeB4 : free + (4 * ms.length) * (2 * m) ≤ BF := by
          have h := hFreeB; simp only [heisenbergMaskStep, hActB, ↓reduceIte] at h; rw [hf4len] at h; exact h
        have h4B : 4 * ms.length ≤ BF := by
          have h := hCntB; simp only [heisenbergMaskStep, hActB, ↓reduceIte] at h; rw [hf4len] at h; exact h
        let ρs1 := setR (setR ρs rHI 0) rHWire 1
        have hbs1 : HBound BF ρs1 := hBound_setR (hBound_setR hbs rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 1 h1BF (by decide)
        obtain ⟨ρ2, A2, hAg2, hb2, hba2, hfr2, hcnt2, hlen2, hML2, hFr2, hOnly2, rSplit⟩ :=
          mapMasksSplit_spec BF base free a b t hab ms ρs1 p A hbs1
            (by simp [ρs1, setR, Fin.ext_iff]; rw [← hAgs rHM (by decide)]; simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hm])
            (by simp [ρs1, setR, Fin.ext_iff]; rw [← hAgs rHStride (by decide)]; simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hstr])
            (by simp [ρs1, setR, Fin.ext_iff]; rw [← hAgs rHBase (by decide)]; simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hba])
            (by simp [ρs1, setR, Fin.ext_iff]; rw [← hAgs rHFree (by decide)]; simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hfr])
            (by simp [ρs1, setR, Fin.ext_iff]; rw [← hAgs rHCount (by decide)]; simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hcnt])
            (by simp [ρs1, setR, Fin.ext_iff]; rw [← hAgs rCW1 (by decide)]; simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, h1])
            (by simp [ρs1, setR, Fin.ext_iff]; rw [← hAgs rCW2 (by decide)]; simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, h2])
            (by simp [ρs1, setR, Fin.ext_iff]; rw [← hAgs rCWT (by decide)]; simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, Fin.ext_iff, hT])
            hML hDisj hFr hFreeB4 h4B
        let ρ2' := setR (setR ρ2 rHI 0) rHWire 0
        have hb2' : HBound BF ρ2' := hBound_setR (hBound_setR hb2 rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 0 (by omega) (by decide)
        let ρend := setR (setR ρ2' rHI 0) rHWire 0
        have hbend : HBound BF ρend := hBound_setR (hBound_setR hb2' rHI (by decide) 0 (by omega) (by decide)) rHWire (by decide) 0 (by omega) (by decide)
        obtain ⟨hbf, rAll⟩ := wrapEq ρend A2 _ hbend (by unfold cb; omega)
          (arrIfZ_spec_pos BF h1BF rHP1 _ _ ρeq ρ2' p p A A2 _ [] hbeq (by simp [ρeq, hevNe]) hb2'
            (arrRuns_out (rScan.seq (arrIfZ_spec_pos BF h1BF rHAct _ _ ρs ρ2 p p A A2 _ [] hbs (by omega) hb2 rSplit)) (by simp)))
        let ρf := setR (setR (setR (setR (setR ρend rHWire 0) rHI 0) rHWire 0) rHI 0) rHWire 0
        have hAgAll : HAgree [rHBase, rHFree, rHCount, rHNewBase, rHNewCnt, rHSrc, rHDst, rHLoop, rHI, rHWire, rHP1, rHP2, rHP3, rHAct] ρ ρf :=
          fun x hx => by
            have hi : x ≠ rHI := fun h => hx (by simp [h])
            have hw : x ≠ rHWire := fun h => hx (by simp [h])
            have hp1 : x ≠ rHP1 := fun h => hx (by simp [h])
            by_cases hkx : x = rCKnd
            · subst hkx
              calc ρ rCKnd = 2 := hK
                _ = ρeq1 rCKnd := by simp [ρeq1, ρeq, ρg2, setR, Fin.ext_iff]
                _ = ρs rCKnd := hAgs rCKnd (by decide)
                _ = ρs1 rCKnd := by simp [ρs1, setR, Fin.ext_iff]
                _ = ρ2 rCKnd := hAg2 rCKnd (by decide)
                _ = ρf rCKnd := by simp [ρf, ρend, ρ2', setR, Fin.ext_iff]
            · calc ρ x = ρeq1 x := by simp [ρeq1, ρeq, ρg2, ρg1, ρe, ρd, ρc, ρb, ρa, setR, hi, hw, hp1, hkx]
                _ = ρs x := hAgs x (fun hm' => hx (by simp only [List.mem_cons] at hm' ⊢; rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | h <;> simp_all))
                _ = ρs1 x := by simp [ρs1, setR, hi, hw]
                _ = ρ2 x := hAg2 x (fun hm' => hx (by simp only [List.mem_cons] at hm' ⊢; rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> simp_all))
                _ = ρf x := by simp [ρf, ρend, ρ2', setR, hi, hw]
        have hms'eq : ms' = ms.flatMap (fun mk => (toffoliDelta4 (mk.x a) (mk.x b) (mk.z t)).map (applyMaskDelta a b t mk)) := by
          simp [ms', heisenbergMaskStep, hActB]
        refine ⟨ρf, A2, free, free + (4 * ms.length) * (2 * m), hAgAll, hbf,
          by simp [ρf, ρend, ρ2', setR, Fin.ext_iff, hba2], by simp [ρf, ρend, ρ2', setR, Fin.ext_iff, hfr2],
          by simp [ρf, ρend, ρ2', setR, Fin.ext_iff, hms'eq, hlen2, hcnt2],
          by rw [hms'eq, hlen2]; exact Nat.le_refl _, by rw [hms'eq, hlen2]; exact Nat.le_refl _,
          by rw [hms'eq]; exact hML2, hFr2,
          by simp [act, gateHAct, hab, hActB, HAct.b0]; rw [hOnly2.1]; exact hZeroAtJ.1,
          by simp [act, gateHAct, hab, hActB, HAct.b1]; rw [hOnly2.1]; exact hZeroAtJ.2,
          fun i _ _ => hOnly2.1 i, rAll⟩

/-- Helper: Pass 1 (backward mask-propagation loop) spec for `heisenbergPruneEmitter`. -/
private theorem heisenbergPass1_spec {n : Nat} (c : QuantumCircuit n) (B BF : Nat)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B)
    (hBF : B + 4 * (B + 1) * (2 * B + 1) * 4 ^ (heisenbergActiveSplits c) + 100 ≤ BF)
    (hLenB : (encodeQuantumCircuit c).length ≤ BF) (hmB : n + c.ancillas ≤ BF)
    (h2LB : 2 * c.gates.length + 1 ≤ BF)
    (hKB : 4 ^ (heisenbergActiveSplits c) ≤ BF)
    (hFullMem : (c.gates.length + 1) * (4 ^ (heisenbergActiveSplits c) * (2 * (n + c.ancillas))) ≤
      4 * (B + 1) * (2 * B + 1) * 4 ^ (heisenbergActiveSplits c))
    (hS_eq : heisenbergMaskActiveSplits c.gates [pauliToMask (pauliZ c.output)] = heisenbergActiveSplits c) :
    let w := encodeQuantumCircuit c
    let m := n + c.ancillas
    let S := heisenbergActiveSplits c
    let K := 4 ^ S
    let mk0 : PauliMask m := pauliToMask (pauliZ c.output)
    ∀ (rem : Nat), rem ≤ c.gates.length → ∀ (ρc : Regs NR) (pc : Nat) (Ac : Arrs)
      (base free : Nat),
      let ms := (heisenbergMaskPruneAux (c.gates.drop rem) [mk0]).2
      HBound BF ρc → pc ≤ BF →
      ρc rHM = m → ρc rHStride = 2 * m → ρc rCL = rem → ρc rCL2 = c.gates.length →
      ρc rHBase = base → ρc rHFree = free → ρc rHCount = ms.length →
      base + ms.length * (2 * m) ≤ free →
      free ≤ (c.gates.length - rem + 1) * (K * (2 * m)) →
      MaskListAt m base ms Ac → FreshFrom free Ac →
      (∀ j, j < rem → Ac 0 (2 * j) = false ∧ Ac 0 (2 * j + 1) = false) →
      (∀ j (hj : j < c.gates.length), rem ≤ j →
        let act := gateHAct (c.gates[j]'hj) (heisenbergMaskPruneAux (c.gates.drop (j + 1)) [mk0]).2
        Ac 0 (2 * j) = act.b0 ∧ Ac 0 (2 * j + 1) = act.b1) →
      ∃ ρ' p' A', HBound BF ρ' ∧ p' ≤ BF ∧ ρ' rCL2 = c.gates.length ∧
        (∀ j (hj : j < c.gates.length),
          let act := gateHAct (c.gates[j]'hj) (heisenbergMaskPruneAux (c.gates.drop (j + 1)) [mk0]).2
          A' 0 (2 * j) = act.b0 ∧ A' 0 (2 * j + 1) = act.b1) ∧
        ArrRuns w (.whileDec rCL heisenbergPass1Body) ρc pc Ac ρ' p' A' (rem * (cb BF 56000 4 + 3) + 2) [] := by
  intro w m S K mk0
  intro rem
  induction rem with
  | zero =>
    intro _ ρc pc Ac _ _ _ hbc hpc _ _ hLc hL2c _ _ _ _ _ _ _ _ hDone
    exact ⟨ρc, pc, Ac, hbc, hpc, hL2c, fun j hj => hDone j hj (Nat.zero_le _),
      ⟨2, by omega, ArrExec.whileDecZ hLc⟩⟩
  | succ r ih =>
    intro hrem ρc pc Ac base free ms hbc hpc hmc hstrc hLc hL2c hbac hfrc hcntc hDisjc hFreeLe hMLc hFrc hLow hDone
    let g := c.gates[r]'(by omega)
    have hDropEq : c.gates.drop r = g :: c.gates.drop (r + 1) := List.drop_eq_getElem_cons (by omega)
    have hmsNextEq : (heisenbergMaskPruneAux (c.gates.drop r) [mk0]).2 = heisenbergMaskStep g ms := by
      rw [hDropEq]
      cases hg : g with
      | x _ | cnot _ _ _ | h _ => simp [heisenbergMaskPruneAux, heisenbergMaskStep, ms]
      | toffoli a b t ha hb =>
        simp only [heisenbergMaskPruneAux, heisenbergMaskStep, ms]
        by_cases hab : a = b
        · simp [hab, isActiveToffoliMask]
        · simp only [hab, ↓reduceIte]
          cases isActiveToffoliMask (.toffoli a b t ha hb) (heisenbergMaskPruneAux (c.gates.drop (r + 1)) [mk0]).2 <;> simp
    have hNextLenLe : (heisenbergMaskStep g ms).length ≤ K := by
      rw [← hmsNextEq, heisenbergMaskPruneAux_len]
      simp only [List.length_singleton, Nat.one_mul, K, S]
      rw [← hS_eq]
      exact Nat.pow_le_pow_right (by decide) (heisenbergMaskActiveSplits_drop_le c.gates [mk0] r)
    have hFreeNextLe : free + (heisenbergMaskStep g ms).length * (2 * m) ≤
        (c.gates.length - r + 1) * (K * (2 * m)) := by
      have hstep1 : (heisenbergMaskStep g ms).length * (2 * m) ≤ K * (2 * m) :=
        Nat.mul_le_mul_right _ hNextLenLe
      have hstep2 : c.gates.length - (r + 1) + 1 + 1 = c.gates.length - r + 1 := by omega
      calc free + (heisenbergMaskStep g ms).length * (2 * m)
          ≤ (c.gates.length - (r + 1) + 1) * (K * (2 * m)) + K * (2 * m) := Nat.add_le_add hFreeLe hstep1
        _ = (c.gates.length - (r + 1) + 1 + 1) * (K * (2 * m)) := (Nat.succ_mul _ _).symm
        _ = (c.gates.length - r + 1) * (K * (2 * m)) := by rw [hstep2]
    have hFreeB : free + (heisenbergMaskStep g ms).length * (2 * m) ≤ BF := by
      have hmono : (c.gates.length - r + 1) * (K * (2 * m)) ≤ (c.gates.length + 1) * (K * (2 * m)) :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [K, S, m] at hFreeNextLe hmono hFullMem ⊢; omega
    let ρd := setR ρc rCL r
    have hbd : HBound BF ρd := hBound_setR hbc rCL (by decide) r (by omega) (by decide)
    let ρi := setR ρd rCIdx r
    have rIdx : ArrRuns w (.base (setE rCIdx (.reg rCL))) ρd pc Ac ρi pc Ac (cb BF 600 2) [] :=
      setE_arr' BF rCIdx (by decide) _ ⟨fun x hx => by simp [Ex.regs] at hx; subst hx; decide, by simp [Ex.need]⟩
        ρd pc Ac hbd.1 (by simp [Ex.AllLe, ρd]; omega) (hbd.2.2.2.2.2.2.2.2.2 rCIdx) r (by simp [Ex.eval, ρd]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
    have hbi : HBound BF ρi := hBound_setR hbd rCIdx (by decide) r (by omega) (by decide)
    have rFetch := arrRuns_base (A := Ac) (fetchGateStmt_spec c BF ρi pc
      hbi.1 hbi.2.2.2.1 hbi.2.2.2.2.1 hbi.2.2.2.2.2.1 hbi.2.2.2.2.2.2.1
      hbi.2.2.2.2.2.2.2.1 hbi.2.2.2.2.2.2.2.2.1 (by simp [ρi]; omega) hpc
      (hbi.2.2.2.2.2.2.2.2.2 rCKnd) (hbi.2.2.2.2.2.2.2.2.2 rCW1) (hbi.2.2.2.2.2.2.2.2.2 rCW2) (hbi.2.2.2.2.2.2.2.2.2 rCWT) (by omega))
    let ρf0 := setR (setR (setR (setR ρi rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g)
    have hbf0 : HBound BF ρf0 :=
      hBound_setR (hBound_setR (hBound_setR (hBound_setR hbi
        rCKnd (by decide) (gateKind g) (Nat.le_trans (gateKind_lt g) (by omega)) (by decide))
        rCW1 (by decide) (gateW1 g) (Nat.le_trans (Nat.le_of_lt (gateW1_lt g)) hmB) (by decide))
        rCW2 (by decide) (gateW2 g) (Nat.le_trans (Nat.le_of_lt (gateW2_lt g)) hmB) (by decide))
        rCWT (by decide) (gateWT g) (Nat.le_trans (Nat.le_of_lt (gateWT_lt g)) hmB) (by decide)
    have rFetch' : ArrRuns w (.base fetchGateStmt) ρi pc Ac ρf0 w.length Ac (cb BF 6000 3) [] := by
      simpa [ρf0, g, ρi] using rFetch
    obtain ⟨ρn, An, base', free', hAgn, hbn, hban, hfrn, hcntn, hDisjn, hFreeLe', hMLn, hFrn, hA0_2r, hA0_2r1, hA0_oth, rDisp⟩ :=
      heisenbergBackDispatch_spec BF r base free g ms ρf0 w.length Ac hbf0
        (by simp [ρf0, ρi, ρd, setR, Fin.ext_iff, hmc, m])
        (by simp [ρf0, ρi, ρd, setR, Fin.ext_iff, hstrc, m])
        (by simp [ρf0, ρi, ρd, setR, Fin.ext_iff, hbac])
        (by simp [ρf0, ρi, ρd, setR, Fin.ext_iff, hfrc])
        (by simp [ρf0, ρi, ρd, setR, Fin.ext_iff, hcntc])
        (by simp [ρf0, ρi, setR, Fin.ext_iff]) (by omega)
        (by simp [ρf0, setR, Fin.ext_iff]) (by simp [ρf0, setR, Fin.ext_iff])
        (by simp [ρf0, setR, Fin.ext_iff]) (by simp [ρf0])
        hMLc hDisjc hFrc hFreeB (Nat.le_trans hNextLenLe hKB) (hLow r (by omega))
    obtain ⟨ρend, pend, Aend, hbend, hpend, hL2end, hDoneEnd, rRest⟩ :=
      ih (by omega) ρn w.length An base' free' hbn hLenB
        (by rw [← hAgn rHM (by decide)]; simp [ρf0, ρi, ρd, setR, Fin.ext_iff, hmc])
        (by rw [← hAgn rHStride (by decide)]; simp [ρf0, ρi, ρd, setR, Fin.ext_iff, hstrc])
        (by rw [← hAgn rCL (by decide)]; simp [ρf0, ρi, ρd, setR, Fin.ext_iff])
        (by rw [← hAgn rCL2 (by decide)]; simp [ρf0, ρi, ρd, setR, Fin.ext_iff, hL2c])
        hban hfrn (by rw [hmsNextEq]; exact hcntn)
        (by rw [hmsNextEq]; exact hDisjn) (Nat.le_trans hFreeLe' hFreeNextLe)
        (by rw [hmsNextEq]; exact hMLn) hFrn
        (fun j hj => by
          rw [hA0_oth (2 * j) (by omega) (by omega), hA0_oth (2 * j + 1) (by omega) (by omega)]
          exact hLow j (by omega))
        (fun j hj hge => by
          by_cases hjr : j = r
          · subst hjr; exact ⟨hA0_2r, hA0_2r1⟩
          · rw [hA0_oth (2 * j) (by omega) (by omega), hA0_oth (2 * j + 1) (by omega) (by omega)]
            exact hDone j hj (by omega))
    have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hBF3 : (BF + 1) ^ 3 ≤ (BF + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have rBody : ArrRuns w heisenbergPass1Body ρd pc Ac ρn w.length An (cb BF 56000 4) [] :=
      arrRuns_out ((rIdx.seq (rFetch'.seq rDisp)).mono (by unfold cb; omega)) (by simp)
    obtain ⟨c1, hc1, he1⟩ := rBody
    obtain ⟨c2, hc2, he2⟩ := rRest
    refine ⟨ρend, pend, Aend, hbend, hpend, hL2end, hDoneEnd, ⟨2 + c1 + 1 + c2, ?_, ArrExec.whileDecS hLc he1 he2⟩⟩
    have hmul : (r + 1) * (cb BF 56000 4 + 3) = r * (cb BF 56000 4 + 3) + (cb BF 56000 4 + 3) := Nat.succ_mul _ _
    omega

/-- Helper: Pass 2 (forward pruned-gate emission loop) spec for `heisenbergPruneEmitter`. -/
private theorem heisenbergPass2_spec {n : Nat} (c : QuantumCircuit n) (BF : Nat) (A9 : Arrs)
    (hBF_ge : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ BF)
    (hLenB : (encodeQuantumCircuit c).length ≤ BF) (hmB : n + c.ancillas ≤ BF)
    (h2LB : 2 * c.gates.length + 1 ≤ BF)
    (hAct9 : ∀ j (hj : j < c.gates.length),
      let act := gateHAct (c.gates[j]'hj)
        (heisenbergMaskPruneAux (c.gates.drop (j + 1)) [pauliToMask (pauliZ c.output)]).2
      A9 0 (2 * j) = act.b0 ∧ A9 0 (2 * j + 1) = act.b1) :
    let w := encodeQuantumCircuit c
    let mk0 : PauliMask (n + c.ancillas) := pauliToMask (pauliZ c.output)
    ∀ (rem : Nat), rem ≤ c.gates.length → ∀ (ρc : Regs NR) (pc : Nat),
      HBound BF ρc → pc ≤ BF →
      ρc rCIdx = c.gates.length - rem → ρc rCL2 = rem →
      ∃ ρ' p', ArrRuns w (.whileDec rCL2 heisenbergPass2Body) ρc pc A9 ρ' p' A9
        (rem * (cb BF 10000 3 + 3) + 2)
        ((heisenbergMaskPruneAux (c.gates.drop (c.gates.length - rem)) [mk0]).1.flatMap encodeQuantumGate) := by
  intro w mk0
  intro rem
  induction rem with
  | zero =>
    intro _ ρc pc _ _ _ hL2c
    simp only [Nat.sub_zero, List.drop_length, heisenbergMaskPruneAux, List.flatMap_nil]
    exact ⟨ρc, pc, ⟨2, by omega, ArrExec.whileDecZ hL2c⟩⟩
  | succ r ih =>
    intro hrem ρc pc hbc hpc hIdxc hL2c
    let j := c.gates.length - (r + 1)
    have hj : j < c.gates.length := by omega
    have h2jB : 2 * j + 1 ≤ BF := by omega
    have hjNext : j + 1 = c.gates.length - r := by omega
    let g := c.gates[j]'hj
    have hDropEq : c.gates.drop j = g :: c.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    have hOutSplit : (heisenbergMaskPruneAux (c.gates.drop j) [mk0]).1.flatMap encodeQuantumGate =
        (singlePrunedOfAct g (gateHAct g (heisenbergMaskPruneAux (c.gates.drop (j + 1)) [mk0]).2)).flatMap encodeQuantumGate ++
        (heisenbergMaskPruneAux (c.gates.drop (j + 1)) [mk0]).1.flatMap encodeQuantumGate := by
      rw [hDropEq, ← singlePrunedOfAct_eq_heisenbergMaskPruneAux, List.flatMap_append]
    let ρd := setR ρc rCL2 r
    have hbd : HBound BF ρd := hBound_setR hbc rCL2 (by decide) r (by omega) (by decide)
    let ρp1 := setR ρd rHP1 (2 * j)
    have rP1 : ArrRuns w (.base (setE rHP1 (.add (.reg rCIdx) (.reg rCIdx)))) ρd pc A9 ρp1 pc A9 (cb BF 600 2) [] :=
      setE_arr' BF rHP1 (by decide) _ ⟨fun x hx => by simp [Ex.regs] at hx; rcases hx with rfl | rfl <;> decide, by simp [Ex.need]⟩
        ρd pc A9 hbd.1 (by simp [Ex.AllLe, Ex.eval, ρd, setR, Fin.ext_iff, hIdxc]; omega)
        (hbd.2.2.2.2.2.2.2.2.2 rHP1) (2 * j) (by simp [Ex.eval, ρd, setR, Fin.ext_iff, hIdxc, j]; omega) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
    have hbp1 : HBound BF ρp1 := hBound_setR hbd rHP1 (by decide) (2 * j) (by omega) (by decide)
    have hActJ := hAct9 j hj
    let act := gateHAct g (heisenbergMaskPruneAux (c.gates.drop (j + 1)) [mk0]).2
    have hStepIf : ∃ ρu pu, HBound BF ρu ∧ pu ≤ BF ∧ ρu rCIdx = j ∧ ρu rCL2 = r ∧
        ArrRuns w (.ifBit 0 rHP1
          (.base .skip)
          (.seq (.base fetchGateStmt)
            (.seq (.base (setE rHP2 (.add (.reg rHP1) (.const 1))))
              (.seq (.ifBit 0 rHP2
                (.seq (.base (setE rCKnd (.const 1))) (.base (setE rCW2 (.reg rCWT))))
                (.base .skip))
                (.base emitFetchedGateClean)))))
          ρp1 pc A9 ρu pu A9 (cb BF 9000 3) ((singlePrunedOfAct g act).flatMap encodeQuantumGate) := by
      cases hact : act
      · -- keep: A9 0 (2*j) = false, A9 0 (2*j+1) = false
        have hA0 : A9 0 (ρp1 rHP1) = false := by simp only [ρp1, setR_same]; rw [hActJ.1]; exact congrArg HAct.b0 hact
        have hA1_raw : A9 0 (2 * j + 1) = false := by rw [hActJ.2]; exact congrArg HAct.b1 hact
        have rFetch := arrRuns_base (A := A9) (fetchGateStmt_spec c BF ρp1 pc
          hbp1.1 hbp1.2.2.2.1 hbp1.2.2.2.2.1 hbp1.2.2.2.2.2.1 hbp1.2.2.2.2.2.2.1
          hbp1.2.2.2.2.2.2.2.1 hbp1.2.2.2.2.2.2.2.2.1 (by simp [ρp1, ρd, setR, Fin.ext_iff, hIdxc, j]; exact hj) hpc
          (hbp1.2.2.2.2.2.2.2.2.2 rCKnd) (hbp1.2.2.2.2.2.2.2.2.2 rCW1) (hbp1.2.2.2.2.2.2.2.2.2 rCW2) (hbp1.2.2.2.2.2.2.2.2.2 rCWT) (by omega))
        let ρf0 := setR (setR (setR (setR ρp1 rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g)
        have hbf0 : HBound BF ρf0 :=
          hBound_setR (hBound_setR (hBound_setR (hBound_setR hbp1
            rCKnd (by decide) (gateKind g) (Nat.le_trans (gateKind_lt g) (by omega)) (by decide))
            rCW1 (by decide) (gateW1 g) (Nat.le_trans (Nat.le_of_lt (gateW1_lt g)) hmB) (by decide))
            rCW2 (by decide) (gateW2 g) (Nat.le_trans (Nat.le_of_lt (gateW2_lt g)) hmB) (by decide))
            rCWT (by decide) (gateWT g) (Nat.le_trans (Nat.le_of_lt (gateWT_lt g)) hmB) (by decide)
        have rFetch' : ArrRuns w (.base fetchGateStmt) ρp1 pc A9 ρf0 w.length A9 (cb BF 6000 3) [] := by
          have hidx_eq : ρp1 rCIdx = j := by simp [ρp1, ρd, setR, Fin.ext_iff, hIdxc, j]
          simpa [ρf0, g, hidx_eq] using rFetch
        let ρp2 := setR ρf0 rHP2 (2 * j + 1)
        have rP2 : ArrRuns w (.base (setE rHP2 (.add (.reg rHP1) (.const 1)))) ρf0 w.length A9 ρp2 w.length A9 (cb BF 600 2) [] :=
          setE_arr' BF rHP2 (by decide) _ ⟨fun x hx => by simp [Ex.regs] at hx; subst hx; decide, by simp [Ex.need]⟩
            ρf0 w.length A9 hbf0.1 (by simp [Ex.AllLe, Ex.eval, ρf0, ρp1, setR, Fin.ext_iff]; omega)
            (hbf0.2.2.2.2.2.2.2.2.2 rHP2) (2 * j + 1) (by simp [Ex.eval, ρf0, ρp1, setR, Fin.ext_iff]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
        have hbp2 : HBound BF ρp2 := hBound_setR hbf0 rHP2 (by decide) (2 * j + 1) h2jB (by decide)
        have hA1 : A9 0 (ρp2 rHP2) = false := by simp [ρp2, hA1_raw]
        have rIf2 : ArrRuns w (.ifBit 0 rHP2 (.seq (.base (setE rCKnd (.const 1))) (.base (setE rCW2 (.reg rCWT)))) (.base .skip)) ρp2 w.length A9 ρp2 w.length A9 (2 * (2 * j + 1) + 5) [] :=
          ⟨2 * (ρp2 rHP2) + 3 + (0 + 1), by simp [ρp2], ArrExec.ifBitF hA1 (ArrExec.base (Exec.skip ρp2 w.length))⟩
        have rEmit := arrRuns_base (A := A9) (emitFetchedGateClean_spec (w := w) BF g ρp2 w.length hbp2.1
          (by simp [ρp2, ρf0, setR, Fin.ext_iff]) (by simp [ρp2, ρf0, setR, Fin.ext_iff])
          (by simp [ρp2, ρf0, setR, Fin.ext_iff]) (by simp [ρp2, ρf0, setR, Fin.ext_iff]) hmB)
        obtain ⟨ct, hct, het⟩ := rFetch'.seq (rP2.seq (rIf2.seq rEmit))
        refine ⟨ρp2, w.length, hbp2, hLenB, by simp [ρp2, ρf0, ρp1, ρd, setR, Fin.ext_iff, hIdxc, j],
          by simp [ρp2, ρf0, ρp1, ρd, setR, Fin.ext_iff], ?_⟩
        simp only [singlePrunedOfAct, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine arrRuns_out ⟨2 * (ρp1 rHP1) + 3 + (ct + 1), ?_, ArrExec.ifBitF hA0 het⟩ (by simp)
        have hBF1 : (BF + 1) ^ 1 ≤ (BF + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
        have hBF_le : BF + 1 ≤ (BF + 1) ^ 3 := by simpa using hBF1
        have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
        simp only [ρp1, setR_same]; unfold cb at hct ⊢; omega
      · -- drop: A9 0 (2*j) = true
        have hA0 : A9 0 (ρp1 rHP1) = true := by simp only [ρp1, setR_same]; rw [hActJ.1]; exact congrArg HAct.b0 hact
        refine ⟨ρp1, pc, hbp1, hpc, by simp [ρp1, ρd, setR, Fin.ext_iff, hIdxc, j],
          by simp [ρp1, ρd, setR, Fin.ext_iff], ?_⟩
        simp only [singlePrunedOfAct, List.flatMap_nil]
        refine ⟨2 * (ρp1 rHP1) + 3 + 0, ?_, ArrExec.ifBitT hA0 (ArrExec.base (Exec.skip ρp1 pc))⟩
        have hBF1 : BF + 1 ≤ (BF + 1) ^ 3 := Nat.le_trans (by omega) (Nat.le_self_pow (by decide : 3 ≠ 0) (BF + 1))
        simp only [ρp1, setR_same]; unfold cb; omega
      · -- toCnotA: A9 0 (2*j) = false, A9 0 (2*j+1) = true
        have hA0 : A9 0 (ρp1 rHP1) = false := by simp only [ρp1, setR_same]; rw [hActJ.1]; exact congrArg HAct.b0 hact
        have hA1_raw : A9 0 (2 * j + 1) = true := by rw [hActJ.2]; exact congrArg HAct.b1 hact
        cases hg : g with
        | x _ | cnot _ _ _ | h _ => simp [act, gateHAct, hg] at hact
        | toffoli a b t ha hb_ =>
          have rFetch := arrRuns_base (A := A9) (fetchGateStmt_spec c BF ρp1 pc
            hbp1.1 hbp1.2.2.2.1 hbp1.2.2.2.2.1 hbp1.2.2.2.2.2.1 hbp1.2.2.2.2.2.2.1
            hbp1.2.2.2.2.2.2.2.1 hbp1.2.2.2.2.2.2.2.2.1 (by simp [ρp1, ρd, setR, Fin.ext_iff, hIdxc, j]; exact hj) hpc
            (hbp1.2.2.2.2.2.2.2.2.2 rCKnd) (hbp1.2.2.2.2.2.2.2.2.2 rCW1) (hbp1.2.2.2.2.2.2.2.2.2 rCW2) (hbp1.2.2.2.2.2.2.2.2.2 rCWT) (by omega))
          let ρf0 := setR (setR (setR (setR ρp1 rCKnd 2) rCW1 a.val) rCW2 b.val) rCWT t.val
          have hbf0 : HBound BF ρf0 :=
            hBound_setR (hBound_setR (hBound_setR (hBound_setR hbp1
              rCKnd (by decide) 2 (by omega) (by decide))
              rCW1 (by decide) a.val (Nat.le_trans (Nat.le_of_lt a.isLt) hmB) (by decide))
              rCW2 (by decide) b.val (Nat.le_trans (Nat.le_of_lt b.isLt) hmB) (by decide))
              rCWT (by decide) t.val (Nat.le_trans (Nat.le_of_lt t.isLt) hmB) (by decide)
          have rFetch' : ArrRuns w (.base fetchGateStmt) ρp1 pc A9 ρf0 w.length A9 (cb BF 6000 3) [] := by
            have hidx_eq : ρp1 rCIdx = j := by simp [ρp1, ρd, setR, Fin.ext_iff, hIdxc, j]
            simpa [ρf0, g, hg, gateKind, gateW1, gateW2, gateWT, hidx_eq] using rFetch
          let ρp2 := setR ρf0 rHP2 (2 * j + 1)
          have rP2 : ArrRuns w (.base (setE rHP2 (.add (.reg rHP1) (.const 1)))) ρf0 w.length A9 ρp2 w.length A9 (cb BF 600 2) [] :=
            setE_arr' BF rHP2 (by decide) _ ⟨fun x hx => by simp [Ex.regs] at hx; subst hx; decide, by simp [Ex.need]⟩
              ρf0 w.length A9 hbf0.1 (by simp [Ex.AllLe, Ex.eval, ρf0, ρp1, setR, Fin.ext_iff]; omega)
              (hbf0.2.2.2.2.2.2.2.2.2 rHP2) (2 * j + 1) (by simp [Ex.eval, ρf0, ρp1, setR, Fin.ext_iff]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
          have hbp2 : HBound BF ρp2 := hBound_setR hbf0 rHP2 (by decide) (2 * j + 1) h2jB (by decide)
          have hA1 : A9 0 (ρp2 rHP2) = true := by simp [ρp2, hA1_raw]
          let ρc1 := setR ρp2 rCKnd 1
          have rC1 : ArrRuns w (.base (setE rCKnd (.const 1))) ρp2 w.length A9 ρc1 w.length A9 (cb BF 600 2) [] :=
            setE_arr' BF rCKnd (by decide) _ ⟨fun x hx => by simp [Ex.regs] at hx, by simp [Ex.need]⟩
              ρp2 w.length A9 hbp2.1 (by simp [Ex.AllLe]; omega) (hbp2.2.2.2.2.2.2.2.2.2 rCKnd) 1 (by simp [Ex.eval]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
          have hbc1 : HBound BF ρc1 := hBound_setR hbp2 rCKnd (by decide) 1 (by omega) (by decide)
          let ρc2 := setR ρc1 rCW2 t.val
          have rC2 : ArrRuns w (.base (setE rCW2 (.reg rCWT))) ρc1 w.length A9 ρc2 w.length A9 (cb BF 600 2) [] :=
            setE_arr' BF rCW2 (by decide) _ ⟨fun x hx => by simp [Ex.regs] at hx; subst hx; decide, by simp [Ex.need]⟩
              ρc1 w.length A9 hbc1.1 (by simp [Ex.AllLe, ρc1, ρp2, ρf0, setR, Fin.ext_iff]; have := t.isLt; omega)
              (hbc1.2.2.2.2.2.2.2.2.2 rCW2) t.val (by simp [Ex.eval, ρc1, ρp2, ρf0, setR, Fin.ext_iff]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
          have hbc2 : HBound BF ρc2 := hBound_setR hbc1 rCW2 (by decide) t.val (Nat.le_trans (Nat.le_of_lt t.isLt) hmB) (by decide)
          obtain ⟨cc, hcc, hec⟩ := rC1.seq rC2
          have rIf2 : ArrRuns w (.ifBit 0 rHP2 (.seq (.base (setE rCKnd (.const 1))) (.base (setE rCW2 (.reg rCWT)))) (.base .skip)) ρp2 w.length A9 ρc2 w.length A9 (2 * (2 * j + 1) + 4 + cc) [] :=
            arrRuns_out ⟨2 * (ρp2 rHP2) + 3 + cc, by simp [ρp2], ArrExec.ifBitT hA1 hec⟩ (by simp)
          have rEmit := arrRuns_base (A := A9) (emitFetchedGateClean_spec (w := w) BF (.cnot a t ha) ρc2 w.length hbc2.1
            (by simp [ρc2, ρc1, setR, Fin.ext_iff, gateKind])
            (by simp [ρc2, ρc1, ρp2, ρf0, setR, Fin.ext_iff, gateW1])
            (by simp [ρc2, gateW2])
            (by simp [ρc2, ρc1, ρp2, ρf0, setR, Fin.ext_iff, gateWT]) hmB)
          obtain ⟨ct, hct, het⟩ := rFetch'.seq (rP2.seq (rIf2.seq rEmit))
          refine ⟨ρc2, w.length, hbc2, hLenB, by simp [ρc2, ρc1, ρp2, ρf0, ρp1, ρd, setR, Fin.ext_iff, hIdxc, j],
            by simp [ρc2, ρc1, ρp2, ρf0, ρp1, ρd, setR, Fin.ext_iff], ?_⟩
          simp only [singlePrunedOfAct, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          refine arrRuns_out ⟨2 * (ρp1 rHP1) + 3 + (ct + 1), ?_, ArrExec.ifBitF hA0 het⟩ (by simp)
          have hBF1 : (BF + 1) ^ 1 ≤ (BF + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
          have hBF_le : BF + 1 ≤ (BF + 1) ^ 3 := by simpa using hBF1
          have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
          simp only [ρp1, setR_same]; unfold cb at hcc hct ⊢; omega
    obtain ⟨ρu, pu, hbu, hpu, hIdxu, hL2u, rIf⟩ := hStepIf
    let ρv := setR ρu rCIdx (j + 1)
    have rInc := arrRuns_inc_eq (w := w) rCIdx ρu pu A9 (j + 1) (by omega)
    have hbv : HBound BF ρv := hBound_setR hbu rCIdx (by decide) (j + 1) (by omega) (by decide)
    obtain ⟨ρend, pend, rRest⟩ := ih (by omega) ρv pu hbv hpu (by simp [ρv, hjNext]) (by simp [ρv, setR, Fin.ext_iff, hL2u])
    have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have h1le : 1 ≤ (BF + 1) ^ 3 := Nat.one_le_pow 3 (BF + 1) (by omega)
    have rBody : ArrRuns w heisenbergPass2Body ρd pc A9 ρv pu A9 (cb BF 10000 3)
        ((singlePrunedOfAct g act).flatMap encodeQuantumGate) :=
      arrRuns_out ((rP1.seq (rIf.seq rInc)).mono (by unfold cb; omega)) (by simp)
    obtain ⟨c1, hc1, he1⟩ := rBody
    obtain ⟨c2, hc2, he2⟩ := rRest
    rw [hOutSplit, hjNext]
    refine ⟨ρend, pend, ⟨2 + c1 + 1 + c2, ?_, ArrExec.whileDecS hL2c (by simpa [ρd, act, hjNext] using he1) he2⟩⟩
    have hmul : (r + 1) * (cb BF 10000 3 + 3) = r * (cb BF 10000 3 + 3) + (cb BF 10000 3 + 3) := Nat.succ_mul _ _
    omega

/-- Full end-to-end spec for `heisenbergPruneEmitter`. -/
theorem heisenbergPruneEmitter_spec {n : Nat} (c : QuantumCircuit n) (B BF : Nat)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B)
    (hBF : B + 4 * (B + 1) * (2 * B + 1) * 4 ^ (heisenbergActiveSplits c) + 100 ≤ BF) :
    ∃ ρ p A', ArrRuns (encodeQuantumCircuit c) heisenbergPruneEmitter
      (regs0 NR n) (encodeQuantumCircuit c).length arrs0 ρ p A' (cb BF 120000 5)
      (encodeQuantumCircuit (heisenbergPrune c)) := by
  let w := encodeQuantumCircuit c
  let m := n + c.ancillas
  let S := heisenbergActiveSplits c
  let K := 4 ^ S
  let mk0 : PauliMask m := pauliToMask (pauliZ c.output)
  have hAncB : c.ancillas ≤ BF := by omega
  have hOutB : c.output.val ≤ BF := by have := c.output.isLt; omega
  have hLenB : w.length ≤ BF := by dsimp only [w]; omega
  have hmB : m ≤ BF := by omega
  have hKpos : 1 ≤ K := Nat.one_le_pow S 4 (by decide)
  have h2B_le : 2 * B + 1 ≤ BF := by
    have h1 : 2 * B + 1 ≤ 4 * (B + 1) * (2 * B + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : 2 * B + 1 ≤ 4 * (B + 1) * (2 * B + 1) * K := Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [K, S] at h2; omega
  have h2mB : 2 * m ≤ BF := by omega
  have hLB : c.gates.length ≤ BF := by omega
  have h2LB : 2 * c.gates.length + 1 ≤ BF := by omega
  have hKB : K ≤ BF := by
    have h1 : 1 ≤ 4 * (B + 1) * (2 * B + 1) := by
      have : 1 ≤ 4 * (B + 1) := by omega
      exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : K ≤ 4 * (B + 1) * (2 * B + 1) * K := Nat.le_mul_of_pos_left K (by omega)
    dsimp only [K, S] at h2 ⊢; omega
  have hFullMem : (c.gates.length + 1) * (K * (2 * m)) ≤ 4 * (B + 1) * (2 * B + 1) * K := by
    have h1 : c.gates.length + 1 ≤ B + 1 := by omega
    have h2 : 2 * m ≤ 2 * B + 1 := by omega
    have h3 : (c.gates.length + 1) * (2 * m) ≤ (B + 1) * (2 * B + 1) := Nat.mul_le_mul h1 h2
    have h4 : (c.gates.length + 1) * (2 * m) * K ≤ (B + 1) * (2 * B + 1) * K := Nat.mul_le_mul_right K h3
    have h5 : (B + 1) * (2 * B + 1) * K ≤ 4 * (B + 1) * (2 * B + 1) * K := by
      have : (B + 1) * (2 * B + 1) ≤ 4 * (B + 1) * (2 * B + 1) := by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
      exact Nat.mul_le_mul_right K this
    calc (c.gates.length + 1) * (K * (2 * m))
        = (c.gates.length + 1) * (2 * m) * K := by rw [Nat.mul_comm K (2 * m), ← Nat.mul_assoc]
      _ ≤ 4 * (B + 1) * (2 * B + 1) * K := Nat.le_trans h4 h5
  have hS_eq : heisenbergMaskActiveSplits c.gates [mk0] = S := by
    have heq0 : MaskSetEq [mk0] [(1, pauliZ c.output)] := fun mk => by
      simp only [List.mem_singleton]
      exact ⟨fun h => ⟨(1, pauliZ c.output), rfl, h.symm⟩, fun ⟨_, h1, h2⟩ => by subst h1; exact h2.symm⟩
    rw [heisenbergMaskActiveSplits_eq c.gates heq0, heisenbergPruneAux_snd_snd_eq]
  -- 1. Read header, emit header, count gates
  have rHdr := arrRuns_base (A := arrs0) (ReduceHUniform.readHdr_spec c BF rCAnc rCOut (by decide) (by decide) (by decide)
    (regs0 NR n) w.length (ReduceHUniform.regs0_clean n)
    (ReduceHUniform.regs0_ne_zero n rCAnc (by decide)) (ReduceHUniform.regs0_ne_zero n rCOut (by decide))
    hLenB hAncB hOutB)
  let ρ1 := setR (setR (regs0 NR n) rCAnc c.ancillas) rCOut c.output.val
  have hc1 : Clean ρ1 := ((ReduceHUniform.regs0_clean n).setR rCAnc (by decide) c.ancillas).setR rCOut (by decide) c.output.val
  have rEmitHdr := arrRuns_base (A := arrs0) (ReduceHUniform.emitQHeader_spec (w := w) BF rCAnc rCOut (by decide) (by decide)
    ρ1 (encodeHeader c.ancillas c.output.val).length hc1
    (by dsimp [ρ1]; simp [setR, Fin.ext_iff]; omega) (by dsimp [ρ1]; simp; omega))
  have hHdrEq : encodeHeader (ρ1 rCAnc) (ρ1 rCOut) = encodeHeader c.ancillas c.output.val := by
    dsimp [ρ1]; congr 1 <;> simp [setR, Fin.ext_iff]
  rw [hHdrEq] at rEmitHdr
  have rCnt := arrRuns_base (A := arrs0) (countGatesStmt_spec c BF ρ1 hc1
    (by dsimp [ρ1]; simp [setR, Fin.ext_iff]; exact ReduceHUniform.regs0_ne_zero n rFL (by decide))
    (by dsimp [ρ1]; simp [setR, Fin.ext_iff]; exact ReduceHUniform.regs0_ne_zero n rG1 (by decide))
    (by dsimp [ρ1]; simp [setR, Fin.ext_iff]; exact ReduceHUniform.regs0_ne_zero n rG2 (by decide))
    (by dsimp [ρ1]; simp [setR, Fin.ext_iff]; exact ReduceHUniform.regs0_ne_zero n rG3 (by decide))
    (by dsimp [ρ1]; simp [setR, Fin.ext_iff]; exact ReduceHUniform.regs0_ne_zero n rCL (by decide))
    (by dsimp [ρ1]; simp [setR, Fin.ext_iff]; exact ReduceHUniform.regs0_ne_zero n rCL2 (by decide)) (by omega))
  let ρ2 := setR (setR ρ1 rCL c.gates.length) rCL2 c.gates.length
  have hb2 : HBound BF ρ2 := by
    refine ⟨(hc1.setR rCL (by decide) c.gates.length).setR rCL2 (by decide) c.gates.length,
      by dsimp [ρ2, ρ1]; simp [setR, Fin.ext_iff, regs0],
      by dsimp [ρ2, ρ1]; simp [setR, Fin.ext_iff, regs0],
      by dsimp [ρ2, ρ1]; simp [setR, Fin.ext_iff, regs0],
      by dsimp [ρ2, ρ1]; simp [setR, Fin.ext_iff, regs0],
      by dsimp [ρ2, ρ1]; simp [setR, Fin.ext_iff, regs0],
      by dsimp [ρ2, ρ1]; simp [setR, Fin.ext_iff, regs0],
      by dsimp [ρ2, ρ1]; simp [setR, Fin.ext_iff, regs0],
      by dsimp [ρ2, ρ1]; simp [setR, Fin.ext_iff, regs0],
      fun r => by
        dsimp [ρ2, ρ1]
        by_cases h1 : r = rCL2; · subst h1; simp; omega
        by_cases h2 : r = rCL; · subst h2; simp [setR, Fin.ext_iff]; omega
        by_cases h3 : r = rCOut; · subst h3; simp [setR, Fin.ext_iff]; omega
        by_cases h4 : r = rCAnc; · subst h4; simp [setR, Fin.ext_iff]; omega
        by_cases h5 : r = rN; · subst h5; simp [setR, Fin.ext_iff, regs0]; omega
        simp [setR, h1, h2, h3, h4, regs0, h5]⟩
  -- 2. Initialize rHM, rHStride, rHBase, rHCount, rHFree, rHP1, setBit 1 rHP1
  let ρ3 := setR ρ2 rHM m
  have r3 : ArrRuns w (.base (setE rHM (.add (.reg rN) (.reg rCAnc)))) ρ2 w.length arrs0 ρ3 w.length arrs0 (cb BF 600 2) [] :=
    setE_arr' BF rHM (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
      ρ2 w.length arrs0 hb2.1 (by simp [Ex.AllLe, Ex.eval, ρ2, ρ1, setR, Fin.ext_iff, regs0]; omega)
      (hb2.2.2.2.2.2.2.2.2.2 rHM) m (by simp [Ex.eval, ρ2, ρ1, setR, Fin.ext_iff, regs0, m]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb3 : HBound BF ρ3 := hBound_setR hb2 rHM (by decide) m hmB (by decide)
  let ρ4 := setR ρ3 rHStride (2 * m)
  have r4 : ArrRuns w (.base (setE rHStride (.add (.reg rHM) (.reg rHM)))) ρ3 w.length arrs0 ρ4 w.length arrs0 (cb BF 600 2) [] :=
    setE_arr' BF rHStride (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
      ρ3 w.length arrs0 hb3.1 (by simp [Ex.AllLe, Ex.eval, ρ3]; omega)
      (hb3.2.2.2.2.2.2.2.2.2 rHStride) (2 * m) (by simp [Ex.eval, ρ3]; omega) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb4 : HBound BF ρ4 := hBound_setR hb3 rHStride (by decide) (2 * m) h2mB (by decide)
  let ρ5 := setR ρ4 rHBase 0
  have r5 : ArrRuns w (.base (setE rHBase (.const 0))) ρ4 w.length arrs0 ρ5 w.length arrs0 (cb BF 600 2) [] :=
    setE_arr' BF rHBase (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr, by simp [Ex.need]⟩
      ρ4 w.length arrs0 hb4.1 (by simp [Ex.AllLe]) (hb4.2.2.2.2.2.2.2.2.2 rHBase) 0 (by simp [Ex.eval]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb5 : HBound BF ρ5 := hBound_setR hb4 rHBase (by decide) 0 (by omega) (by decide)
  let ρ6 := setR ρ5 rHCount 1
  have r6 : ArrRuns w (.base (setE rHCount (.const 1))) ρ5 w.length arrs0 ρ6 w.length arrs0 (cb BF 600 2) [] :=
    setE_arr' BF rHCount (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr, by simp [Ex.need]⟩
      ρ5 w.length arrs0 hb5.1 (by simp [Ex.AllLe]; omega) (hb5.2.2.2.2.2.2.2.2.2 rHCount) 1 (by simp [Ex.eval]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb6 : HBound BF ρ6 := hBound_setR hb5 rHCount (by decide) 1 (by omega) (by decide)
  let ρ7 := setR ρ6 rHFree (2 * m)
  have r7 : ArrRuns w (.base (setE rHFree (.reg rHStride))) ρ6 w.length arrs0 ρ7 w.length arrs0 (cb BF 600 2) [] :=
    setE_arr' BF rHFree (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ6 w.length arrs0 hb6.1 (by simp [Ex.AllLe, ρ6, ρ5, ρ4, setR, Fin.ext_iff]; omega)
      (hb6.2.2.2.2.2.2.2.2.2 rHFree) (2 * m) (by simp [Ex.eval, ρ6, ρ5, ρ4, setR, Fin.ext_iff]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb7 : HBound BF ρ7 := hBound_setR hb6 rHFree (by decide) (2 * m) h2mB (by decide)
  let ρ8 := setR ρ7 rHP1 (m + c.output.val)
  have r8 : ArrRuns w (.base (setE rHP1 (.add (.reg rHM) (.reg rCOut)))) ρ7 w.length arrs0 ρ8 w.length arrs0 (cb BF 600 2) [] :=
    setE_arr' BF rHP1 (by decide) _ ⟨fun r hr => by simp [Ex.regs] at hr; rcases hr with rfl | rfl <;> decide, by simp [Ex.need]⟩
      ρ7 w.length arrs0 hb7.1 (by simp [Ex.AllLe, Ex.eval, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff]; have := c.output.isLt; omega)
      (hb7.2.2.2.2.2.2.2.2.2 rHP1) (m + c.output.val) (by simp [Ex.eval, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, Fin.ext_iff]) ⟨by simp [Ex.cc], by simp [Ex.dd]⟩
  have hb8 : HBound BF ρ8 := hBound_setR hb7 rHP1 (by decide) (m + c.output.val) (by have := c.output.isLt; omega) (by decide)
  let A0 := setArr arrs0 1 (m + c.output.val)
  have rSet0 : ArrRuns w (.setBit 1 rHP1) ρ8 w.length arrs0 ρ8 w.length A0 (2 * (m + c.output.val) + 3) [] :=
    ⟨2 * (ρ8 rHP1) + 3, by simp [ρ8], ArrExec.setBit⟩
  have hML0 : MaskListAt m 0 [mk0] A0 := by
    intro k hk w'
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero, mk0, pauliToMask, pauliZ]
    constructor
    · have hne : w'.val ≠ m + c.output.val := by have := w'.isLt; omega
      simp [A0, setArr, hne, arrs0]
    · simp only [A0]
      by_cases hw : w' = c.output
      · subst hw; simp [setArr]
      · simp [setArr, arrs0, hw, Fin.val_ne_of_ne hw]
  have hFr0 : FreshFrom (2 * m) A0 := fun i hi => by
    have hne : i ≠ m + c.output.val := by have := c.output.isLt; omega
    simp [A0, setArr, hne, arrs0]
  -- 3. Pass 1: backward loop (rem = c.gates.length down to 0)
  have hPass1 := heisenbergPass1_spec c B BF hB hBF hLenB hmB h2LB hKB hFullMem hS_eq
  obtain ⟨ρ9, p9, A9, hb9, hp9, hL2_9, hAct9, rPass1⟩ :=
    hPass1 c.gates.length (Nat.le_refl _) ρ8 w.length A0 0 (2 * m) hb8 hLenB
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, Fin.ext_iff, m])
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, setR, Fin.ext_iff, m])
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, setR, Fin.ext_iff])
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, setR, Fin.ext_iff])
      (by simp [ρ8, ρ7, ρ6, ρ5, setR, Fin.ext_iff])
      (by simp [ρ8, ρ7, setR, Fin.ext_iff])
      (by simp [ρ8, ρ7, ρ6, setR, Fin.ext_iff, heisenbergMaskPruneAux])
      (by simp [heisenbergMaskPruneAux, m])
      (by simp only [Nat.sub_self, Nat.zero_add, Nat.one_mul]; exact Nat.le_mul_of_pos_left _ hKpos)
      (by simpa [heisenbergMaskPruneAux] using hML0) hFr0
      (fun j _ => by simp [A0, setArr, arrs0])
      (fun j hj hge => by omega)
  -- 4. Clear rCIdx and run Pass 2 (forward emission)
  have rClr := arrRuns_base (A := A9) (clear_spec (w := w) rCIdx ρ9 p9)
  let ρ10 := setR ρ9 rCIdx 0
  have hb10 : HBound BF ρ10 := hBound_setR hb9 rCIdx (by decide) 0 (by omega) (by decide)
  have hPass2 := heisenbergPass2_spec c BF A9 (by omega) hLenB hmB h2LB hAct9
  obtain ⟨ρ11, p11, rPass2⟩ := hPass2 c.gates.length (Nat.le_refl _) ρ10 p9 hb10 hp9
    (by simp [ρ10]) (by simp [ρ10, setR, Fin.ext_iff, hL2_9])
  -- 5. Combine everything and match encodeQuantumCircuit (heisenbergPrune c)
  have hFlatEq : ∀ (gs : List (QGate m)), gs.flatMap encodeQuantumGate = encodeQuantumGates gs := by
    intro gs; induction gs with
    | nil => rfl
    | cons g gs ih => simp [encodeQuantumGates, ih]
  have hEncEq : encodeHeader c.ancillas c.output.val ++
      (heisenbergMaskPruneAux c.gates [mk0]).1.flatMap encodeQuantumGate =
      encodeQuantumCircuit (heisenbergPrune c) := by
    rw [← heisenbergMaskPrune_eq_heisenbergPrune, hFlatEq]
    simp [heisenbergMaskPrune, encodeQuantumCircuit, mk0]
  have rPass2' : ArrRuns w (.whileDec rCL2 heisenbergPass2Body) ρ10 p9 A9 ρ11 p11 A9
      (c.gates.length * (cb BF 10000 3 + 3) + 2)
      ((heisenbergMaskPruneAux c.gates [mk0]).1.flatMap encodeQuantumGate) := by
    simpa [Nat.sub_self, List.drop_zero] using rPass2
  have rAll := rHdr.seq (rEmitHdr.seq (rCnt.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (rSet0.seq (rPass1.seq (rClr.seq rPass2')))))))))))
  refine ⟨ρ11, p11, A9, arrRuns_out (rAll.mono ?_) (by simp [hEncEq])⟩
  have hBF1 : (BF + 1) ^ 1 ≤ (BF + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hBF2 : (BF + 1) ^ 2 ≤ (BF + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hBF3 : (BF + 1) ^ 3 ≤ (BF + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hBF4 : (BF + 1) ^ 4 ≤ (BF + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1le : 1 ≤ (BF + 1) ^ 5 := Nat.one_le_pow 5 (BF + 1) (by omega)
  have hBF_le : BF ≤ (BF + 1) ^ 5 := Nat.le_trans (by omega) (Nat.le_self_pow (by decide : 5 ≠ 0) (BF + 1))
  have hBF_mul4 : BF * (BF + 1) ^ 4 ≤ (BF + 1) ^ 5 := by
    calc BF * (BF + 1) ^ 4 ≤ (BF + 1) * (BF + 1) ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ = (BF + 1) ^ 5 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hBF_mul3 : BF * (BF + 1) ^ 3 ≤ (BF + 1) ^ 5 :=
    Nat.le_trans (Nat.mul_le_mul_left BF (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))) hBF_mul4
  have hP1mul : c.gates.length * (cb BF 56000 4 + 3) ≤ BF * (cb BF 56000 4 + 3) := Nat.mul_le_mul_right _ hLB
  have hP2mul : c.gates.length * (cb BF 10000 3 + 3) ≤ BF * (cb BF 10000 3 + 3) := Nat.mul_le_mul_right _ hLB
  have hClrB : ρ9 rCIdx ≤ BF := hb9.2.2.2.2.2.2.2.2.2 rCIdx
  unfold cb at hP1mul hP2mul ⊢
  have hd1 : BF * (56000 * (BF + 1) ^ 4 + 3) = 56000 * (BF * (BF + 1) ^ 4) + 3 * BF := by
    rw [Nat.mul_add, Nat.mul_comm BF (56000 * _), Nat.mul_assoc, Nat.mul_comm ((BF + 1) ^ 4) BF, Nat.mul_comm BF 3]
  have hd2 : BF * (10000 * (BF + 1) ^ 3 + 3) = 10000 * (BF * (BF + 1) ^ 3) + 3 * BF := by
    rw [Nat.mul_add, Nat.mul_comm BF (10000 * _), Nat.mul_assoc, Nat.mul_comm ((BF + 1) ^ 3) BF, Nat.mul_comm BF 3]
  omega

end HeisenbergEmitter

/-! ## 3. P-Uniformity and `UniformP` Containment -/

/-- `4 ^ (a * Nat.log2 n + b) ≤ 4 ^ b * (n + 1) ^ (2 * a)`. -/
private theorem four_pow_log2_le (a b n : Nat) :
    4 ^ (a * Nat.log2 n + b) ≤ 4 ^ b * (n + 1) ^ (2 * a) := by
  have hlog : 2 ^ Nat.log2 n ≤ n + 1 := by
    cases n with
    | zero => simp
    | succ k => exact Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero k)) (Nat.le_succ _)
  calc 4 ^ (a * Nat.log2 n + b)
      = 4 ^ (a * Nat.log2 n) * 4 ^ b := Nat.pow_add 4 (a * Nat.log2 n) b
    _ = 4 ^ b * (2 ^ 2) ^ (a * Nat.log2 n) := by rw [Nat.mul_comm]
    _ = 4 ^ b * 2 ^ (2 * (a * Nat.log2 n)) := by rw [← Nat.pow_mul]
    _ = 4 ^ b * 2 ^ (Nat.log2 n * (2 * a)) := by rw [show 2 * (a * Nat.log2 n) = Nat.log2 n * (2 * a) by
        rw [Nat.mul_comm a (Nat.log2 n), ← Nat.mul_assoc, Nat.mul_comm 2 (Nat.log2 n), Nat.mul_assoc]]
    _ = 4 ^ b * (2 ^ Nat.log2 n) ^ (2 * a) := by rw [Nat.pow_mul]
    _ ≤ 4 ^ b * (n + 1) ^ (2 * a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog (2 * a))

/-- **HEADLINE P-UNIFORMITY THEOREM 1 (PROVED, ZERO `sorry`).**
    `heisenbergPrune` preserves `PUniformQuantum` for every P-uniform, polynomial-size
    `LogHeisenbergSplit` quantum circuit family. -/
theorem heisenbergPrune_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogHeisenbergSplit f) :
    PUniformQuantum (fun n => heisenbergPrune (f n)) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  obtain ⟨a, b, hS⟩ := hLog
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  let B : Nat → Nat := fun n => n + (f n).ancillas + (f n).gates.length + Lb n + 10
  have hB : PolyBounded B :=
    PolyBounded.add
      (PolyBounded.add (PolyBounded.add (PolyBounded.add hn hAnc) hGates) hLb)
      (PolyBounded.const 10)
  have hB1 : PolyBounded (fun n => B n + 1) := PolyBounded.add hB (PolyBounded.const 1)
  have h2B1 : PolyBounded (fun n => 2 * B n + 1) :=
    PolyBounded.add (PolyBounded.scale 2 hB) (PolyBounded.const 1)
  have h4S : PolyBounded (fun n => 4 ^ (heisenbergActiveSplits (f n))) :=
    PolyBounded.mono
      (fun n => Nat.le_trans (Nat.pow_le_pow_right (by decide) (hS n)) (four_pow_log2_le a b n))
      (PolyBounded.scale (4 ^ b) (PolyBounded.succ_pow (2 * a)))
  let BF : Nat → Nat := fun n => B n + 4 * (B n + 1) * (2 * B n + 1) * 4 ^ (heisenbergActiveSplits (f n)) + 100
  have hBF : PolyBounded BF :=
    PolyBounded.add
      (PolyBounded.add hB
        (PolyBounded.mul (PolyBounded.mul (PolyBounded.scale 4 hB1) h2B1) h4S))
      (PolyBounded.const 100)
  have hBF1 : PolyBounded (fun n => BF n + 1) := PolyBounded.add hBF (PolyBounded.const 1)
  have hBF5 : PolyBounded (fun n => (BF n + 1) ^ 5) :=
    PolyBounded.mono (fun n => by simp [Nat.pow_succ, Nat.mul_assoc])
      (PolyBounded.mul hBF1 (PolyBounded.mul hBF1 (PolyBounded.mul hBF1 (PolyBounded.mul hBF1 hBF1))))
  have hcost : PolyBounded (fun n => cb (BF n) 120000 5) :=
    PolyBounded.mono (fun _ => Nat.le_refl _) (PolyBounded.scale 120000 hBF5)
  unfold PUniformQuantum
  refine arr_polyTime_compose hU heisenbergPruneEmitter
    (fun n => encodeQuantumCircuit (heisenbergPrune (f n)))
    (fun n => cb (BF n) 120000 5) hcost ?_
  intro n
  obtain ⟨ρ, p, A', c, hc, he⟩ :=
    heisenbergPruneEmitter_spec (f n) (B n) (BF n)
      (by dsimp [B]; have := hlen n; omega) (Nat.le_refl _)
  exact ⟨ρ, p, A', c, hc, he⟩

/-- **HEADLINE P-UNIFORMITY THEOREM 2 (PROVED, ZERO `sorry`).**
    `compileHeisenberg` is P-uniform for every P-uniform, polynomial-size `LogHeisenbergSplit` family. -/
theorem compileHeisenberg_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogHeisenbergSplit f) :
    PUniformClassical (fun n => compileHeisenberg (f n)) := by
  obtain ⟨a, b, hS⟩ := hLog
  have hLogT : LogToffoli (fun n => heisenbergPrune (f n)) :=
    ⟨a, b, fun n => by rw [heisenbergPrune_toffoliCount]; exact hS n⟩
  exact LogToffoliUniform.compileLogToffoli_pUniform
    (fun n => heisenbergPrune (f n))
    (heisenbergPrune_pUniform f hU hAnc hGates ⟨a, b, hS⟩)
    hAnc
    (PolyBounded.mono (fun n => heisenbergPrune_gates_le (f n)) hGates)
    hLogT

/-- **HEADLINE SIMULATION THEOREM 1 (PROVED, ZERO `sorry`).**
    Every P-uniform, polynomial-size `LogHeisenbergSplit` quantum family decides a language in `UniformP`. -/
theorem heisenberg_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLog : LogHeisenbergSplit f) :
    UniformP L := by
  have hSize := compileHeisenberg_size_poly f hAnc hGates hLog
  refine ⟨fun n => compileHeisenberg (f n),
    compileHeisenberg_pUniform f hU hAnc hGates hLog,
    hSize.1, hSize.2, ?_⟩
  intro x
  have hcorr := compileHeisenberg_correct (f x.length) (Bits.ofList x)
  constructor
  · intro hL
    rw [hcorr]
    exact (hDec x).1 hL
  · intro hE
    apply Classical.byContradiction
    intro hNotL
    have hrej := (hDec x).2 hNotL
    rw [hcorr] at hE
    unfold accepts at hE; unfold rejects at hrej
    have hpos : 0 < 2 ^ (runQuantum (f x.length) (Bits.ofList x)).hadamards := Nat.two_pow_pos _
    omega

/-- **HEADLINE SIMULATION THEOREM 2 (PROVED, ZERO `sorry`).**
    Every P-uniform poly-size deciding family whose `normalizeConeTableau` normal form
    has `LogHeisenbergSplit` decides a language in `UniformP`. -/
theorem normalizeConeTableau_heisenberg_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLog : LogHeisenbergSplit (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  heisenberg_in_uniformP
    (normalizeConeTableau_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConeTableau_gates_le (f n)) hGates)
    (normalizeConeTableau_decides hDec)
    hLog


/-! ## 4. Strict Quadruple-Separation Witness (`heisenbergWitnessFamily`)

We construct an explicit polynomial-size, P-uniform quantum circuit family
`heisenbergWitnessFamily` on `m = n + 4` qubits (`ancillas = 4`, `output = 0`) with gate list
`[Toffoli(1, 2, 3)] ++ X^{⊗(n+4)} ++ X^{⊗(n+4)} ++ [X(0)]`.
It decides `heisenbergWitnessLang = fun _ => True` with probability 1, has **0** active
Heisenberg splits (`LogHeisenbergSplit`), and simultaneously escapes ALL FOUR orthogonal
pillars:
1. **`StabRank`** (`¬ LogStabSplit`): every wire is targeted by `X`, so `safeSplitWires = []`,
   leaving `Toffoli(1, 2, 3)` uneliminated;
2. **`Cutwidth`** (`¬ LogCutwidth`): linear cutwidth `≥ n + 4` between the two full `X` layers;
3. **`Matchgate`** (`¬ IsMatchgateFamily`): leading `Toffoli` cannot be generated by any
   `MatchgateOp` sequence;
4. **`SymSubspace`** (`¬ IsSymSubspaceFamily`): leading `Toffoli` is rejected by
   `SymSubspaceCore.parseSymOpsOpt`.
-/

private theorem fin_ne_of_val {m a b : Nat} {ha : a < m} {hb : b < m} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ :=
  fun heq => h (congrArg Fin.val heq)

/-- Explicit gate list of the quadruple-separation witness on `n + 4` qubits. -/
def heisenbergWitnessGates (n : Nat) : List (QGate (n + 4)) :=
  [.toffoli ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
      (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega))] ++
  ((List.finRange (n + 4)).map QGate.x) ++
  ((List.finRange (n + 4)).map QGate.x) ++
  [.x ⟨0, by omega⟩]

/-- Explicit polynomial-size, P-uniform quadruple-separation witness family. -/
def heisenbergWitnessFamily (n : Nat) : QuantumCircuit n :=
  { ancillas := 4
    gates := heisenbergWitnessGates n
    output := ⟨0, by omega⟩ }

/-- All-accept language decided with probability 1 by `heisenbergWitnessFamily`. -/
def heisenbergWitnessLang : Language := fun _ => True

theorem heisenbergWitnessFamily_gates_length (n : Nat) :
    (heisenbergWitnessFamily n).gates.length = 2 * (n + 4) + 2 := by
  simp only [heisenbergWitnessFamily, heisenbergWitnessGates, List.length_append,
    List.length_cons, List.length_nil, List.length_map, List.length_finRange]
  omega

theorem heisenbergWitnessFamily_poly :
    PolyBounded (fun n => (heisenbergWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (heisenbergWitnessFamily n).gates.length) := by
  refine ⟨PolyBounded.const 4, ?_⟩
  have h1 : PolyBounded (fun n => n + 4) :=
    PolyBounded.add ⟨1, 1, fun _ => by simp⟩ (PolyBounded.const 4)
  refine PolyBounded.mono (fun n => ?_) (PolyBounded.add (PolyBounded.scale 2 h1) (PolyBounded.const 2))
  rw [heisenbergWitnessFamily_gates_length]
  exact Nat.le_refl _

/-! ### 4.1 Exact Decision (`DecidesQuantum`) -/

private theorem applyQGate_x_basis {m : Nat} (t : Fin m) (v : Bits m) :
    applyQGate (.x t) (basisState v) = basisState (v.flip t) := by
  simp only [applyQGate, basisState, QState.mk.injEq, and_true]
  funext bs
  by_cases h : bs = v.flip t
  · subst h; simp [Bits.flip_flip]
  · have hne : bs.flip t ≠ v := fun heq => h (by rw [← heq, Bits.flip_flip])
    simp [h, hne]

private theorem applyQGate_toffoli_basis {m : Nat} (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) (v : Bits m) :
    applyQGate (.toffoli a b t ha hb) (basisState v) =
      basisState (if v.get a && v.get b then v.flip t else v) := by
  simp only [applyQGate, basisState, QState.mk.injEq, and_true]
  funext bs
  have hfa : ∀ u : Bits m, (u.flip t).get a = u.get a := fun u => by
    unfold Bits.flip; exact Bits.get_set_ne u (Ne.symm ha) (!u.get t)
  have hfb : ∀ u : Bits m, (u.flip t).get b = u.get b := fun u => by
    unfold Bits.flip; exact Bits.get_set_ne u (Ne.symm hb) (!u.get t)
  cases hva : v.get a <;> cases hvb : v.get b
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases h : bs = v
    · subst h; simp [hva]
    · by_cases hab : bs.get a = true ∧ bs.get b = true
      · have hne : bs.flip t ≠ v := fun heq => by
          have := congrArg (fun u => u.get a) heq
          rw [hfa, hab.1, hva] at this; cases this
        simp [hab, h, hne]
      · simp [hab, h]
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases h : bs = v
    · subst h; simp [hva]
    · by_cases hab : bs.get a = true ∧ bs.get b = true
      · have hne : bs.flip t ≠ v := fun heq => by
          have := congrArg (fun u => u.get a) heq
          rw [hfa, hab.1, hva] at this; cases this
        simp [hab, h, hne]
      · simp [hab, h]
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h : bs = v
    · subst h; simp [hvb]
    · by_cases hab : bs.get a = true ∧ bs.get b = true
      · have hne : bs.flip t ≠ v := fun heq => by
          have := congrArg (fun u => u.get b) heq
          rw [hfb, hab.2, hvb] at this; cases this
        simp [hab, h, hne]
      · simp [hab, h]
  · simp only [Bool.and_true, ↓reduceIte]
    by_cases h : bs = v.flip t
    · subst h; simp [hfa, hfb, hva, hvb, Bits.flip_flip]
    · by_cases hab : bs.get a = true ∧ bs.get b = true
      · have hne : bs.flip t ≠ v := fun heq => h (by rw [← heq, Bits.flip_flip])
        simp [hab, h, hne]
      · have hne : bs ≠ v := fun heq => hab (by subst heq; exact ⟨hva, hvb⟩)
        simp [hab, h, hne]

private theorem evalQGates_xList_basis {m : Nat} (ws : List (Fin m)) (v : Bits m) :
    ∃ v' : Bits m,
      evalQGates (ws.map QGate.x) (basisState v) = basisState v' ∧
      ∀ i : Fin m, v'.get i = xor (v.get i) (ws.count i % 2 == 1) := by
  induction ws generalizing v with
  | nil =>
    exact ⟨v, rfl, fun i => by simp⟩
  | cons w rest ih =>
    simp only [List.map_cons, evalQGates, List.foldl_cons, applyQGate_x_basis]
    obtain ⟨v', hv', hget⟩ := ih (v.flip w)
    refine ⟨v', hv', fun i => ?_⟩
    rw [hget i]
    by_cases hi : i = w
    · subst hi
      simp only [Bits.flip, Bits.get_set_same, List.count_cons_self]
      have hmod : (rest.count i + 1) % 2 = 1 - rest.count i % 2 := by omega
      rw [hmod]
      have hlt : rest.count i % 2 = 0 ∨ rest.count i % 2 = 1 := by omega
      rcases hlt with h0 | h1
      · cases v.get i <;> simp [h0]
      · cases v.get i <;> simp [h1]
    · simp only [Bits.flip, Bits.get_set_ne v (Ne.symm hi) (!v.get w), List.count_cons_of_ne (Ne.symm hi)]

private theorem bits_padZeros_get_zero {n k : Nat} (x : Bits n) :
    (x.padZeros (k + 1)).get ⟨0, by omega⟩ = false := rfl

/-- `heisenbergWitnessFamily` decides `heisenbergWitnessLang` with probability 1. -/
theorem heisenbergWitnessFamily_decides :
    DecidesQuantum heisenbergWitnessFamily heisenbergWitnessLang := by
  intro xs
  have hrun : ∃ v : Bits (xs.length + 4),
      runQuantum (heisenbergWitnessFamily xs.length) (Bits.ofList xs) = basisState v ∧
      v.get ⟨0, by omega⟩ = true := by
    unfold runQuantum heisenbergWitnessFamily heisenbergWitnessGates
    rw [SparseHadamardAttack.evalQGates_append, SparseHadamardAttack.evalQGates_append,
        SparseHadamardAttack.evalQGates_append]
    let v0 : Bits (xs.length + 4) := (Bits.ofList xs).padZeros 4
    let v1 : Bits (xs.length + 4) := if v0.get ⟨1, by omega⟩ && v0.get ⟨2, by omega⟩ then v0.flip ⟨3, by omega⟩ else v0
    have hT : evalQGates [.toffoli ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
        (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega))] (basisState v0) = basisState v1 := by
      simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate_toffoli_basis, v1]
    rw [hT]
    have hv0 : v0.get ⟨0, by omega⟩ = false := bits_padZeros_get_zero (Bits.ofList xs)
    have hv1 : v1.get ⟨0, by omega⟩ = false := by
      dsimp only [v1]
      split
      · unfold Bits.flip; rw [Bits.get_set_ne v0 (fin_ne_of_val (by omega))]; exact hv0
      · exact hv0
    obtain ⟨v2, hv2, hg2⟩ := evalQGates_xList_basis (List.finRange (xs.length + 4)) v1
    rw [hv2]
    obtain ⟨v3, hv3, hg3⟩ := evalQGates_xList_basis (List.finRange (xs.length + 4)) v2
    rw [hv3]
    have hEnd : evalQGates [.x ⟨0, by omega⟩] (basisState v3) = basisState (v3.flip ⟨0, by omega⟩) := by
      simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate_x_basis]
    rw [hEnd]
    refine ⟨v3.flip ⟨0, by omega⟩, rfl, ?_⟩
    unfold Bits.flip; rw [Bits.get_set_same]
    have hc : (List.finRange (xs.length + 4)).count ⟨0, by omega⟩ = 1 := by
      rw [List.Nodup.count (List.nodup_finRange _)]; simp
    have h2 : v2.get ⟨0, by omega⟩ = true := by rw [hg2, hv1, hc]; rfl
    have h3 : v3.get ⟨0, by omega⟩ = false := by rw [hg3, h2, hc]; rfl
    rw [h3]; rfl
  obtain ⟨v, hrunEq, hv0⟩ := hrun
  constructor
  · intro _
    unfold accepts
    rw [hrunEq]
    change 3 * acceptWeight (basisState v) ⟨0, by omega⟩ ≥ 2 * 2 ^ (basisState v).hadamards
    rw [acceptWeight_basisState]
    have hv0' : v.get (0 : Fin (xs.length + 4)) = true := hv0
    simp [basisState, hv0']
  · intro hFalse
    exact absurd trivial hFalse

/-! ### 4.2 Membership in `LogHeisenbergSplit` (`0` Active Splits) -/

private theorem heisenbergMaskPruneAux_xList {m : Nat} (ws : List (Fin m)) (ms : List (PauliMask m)) :
    (heisenbergMaskPruneAux (ws.map QGate.x) ms).2 = ms := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.map_cons, heisenbergMaskPruneAux, ih]
    exact List.map_id ms

private theorem heisenbergMaskActiveSplits_xList {m : Nat} (ws : List (Fin m)) (ms : List (PauliMask m)) :
    heisenbergMaskActiveSplits (ws.map QGate.x) ms = 0 := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.map_cons, heisenbergMaskActiveSplits, ih]

private theorem heisenbergMaskPruneAux_append_snd {m : Nat} (g1 g2 : List (QGate m))
    (ms : List (PauliMask m)) :
    (heisenbergMaskPruneAux (g1 ++ g2) ms).2 =
      (heisenbergMaskPruneAux g1 (heisenbergMaskPruneAux g2 ms).2).2 := by
  induction g1 with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | x _ | cnot _ _ _ | h _ => simp only [List.cons_append, heisenbergMaskPruneAux, ih]
    | toffoli a b t ha hb =>
      simp only [List.cons_append, heisenbergMaskPruneAux, ih]
      by_cases hab : a = b
      · simp [hab]
      · simp only [hab, ↓reduceIte]; split <;> rfl

private theorem heisenbergMaskActiveSplits_append {m : Nat} (g1 g2 : List (QGate m))
    (ms : List (PauliMask m)) :
    heisenbergMaskActiveSplits (g1 ++ g2) ms =
      heisenbergMaskActiveSplits g1 (heisenbergMaskPruneAux g2 ms).2 +
      heisenbergMaskActiveSplits g2 ms := by
  induction g1 with
  | nil => simp [heisenbergMaskActiveSplits]
  | cons g rest ih =>
    cases g with
    | x _ | cnot _ _ _ | h _ =>
      simp only [List.cons_append, heisenbergMaskActiveSplits, ih]
    | toffoli a b t ha hb =>
      simp only [List.cons_append, heisenbergMaskActiveSplits, heisenbergMaskPruneAux_append_snd, ih]
      by_cases hab : a = b
      · simp [hab]
      · simp only [hab, ↓reduceIte]
        cases isActiveToffoliMask (.toffoli a b t ha hb)
            (heisenbergMaskPruneAux rest (heisenbergMaskPruneAux g2 ms).2).2 <;> simp <;> omega

/-- `heisenbergWitnessFamily` has **zero** active Heisenberg Toffoli splits on every `n`. -/
theorem heisenbergWitnessFamily_activeSplits (n : Nat) :
    heisenbergActiveSplits (heisenbergWitnessFamily n) = 0 := by
  let mk0 : PauliMask (n + 4) := pauliToMask (pauliZ (⟨0, by omega⟩ : Fin (n + 4)))
  have heq0 : MaskSetEq [mk0] [(1, pauliZ (⟨0, by omega⟩ : Fin (n + 4)))] := fun mk => by
    simp only [List.mem_singleton]
    exact ⟨fun h => ⟨(1, pauliZ (⟨0, by omega⟩ : Fin (n + 4))), rfl, h.symm⟩,
      fun ⟨_, h1, h2⟩ => by subst h1; exact h2.symm⟩
  have hS : heisenbergMaskActiveSplits (heisenbergWitnessGates n) [mk0] =
      heisenbergActiveSplits (heisenbergWitnessFamily n) := by
    rw [heisenbergMaskActiveSplits_eq (heisenbergWitnessGates n) heq0]
    exact heisenbergPruneAux_snd_snd_eq (heisenbergWitnessFamily n)
  rw [← hS]
  unfold heisenbergWitnessGates
  rw [heisenbergMaskActiveSplits_append, heisenbergMaskActiveSplits_append,
      heisenbergMaskActiveSplits_append]
  have hX1 : (heisenbergMaskPruneAux [.x ⟨0, by omega⟩] [mk0]).2 = [mk0] := by
    simpa using heisenbergMaskPruneAux_xList [⟨0, by omega⟩] [mk0]
  have hS1 : heisenbergMaskActiveSplits [.x ⟨0, by omega⟩] [mk0] = 0 := by
    simpa using heisenbergMaskActiveSplits_xList [⟨0, by omega⟩] [mk0]
  have hX2 : (heisenbergMaskPruneAux ((List.finRange (n + 4)).map QGate.x) [mk0]).2 = [mk0] :=
    heisenbergMaskPruneAux_xList (List.finRange (n + 4)) [mk0]
  have hS2 : heisenbergMaskActiveSplits ((List.finRange (n + 4)).map QGate.x) [mk0] = 0 :=
    heisenbergMaskActiveSplits_xList (List.finRange (n + 4)) [mk0]
  rw [hX1, hS1, hX2, hX2, hS2]
  have hComm : toffoliCommutesMask (⟨1, by omega⟩ : Fin (n + 4)) ⟨2, by omega⟩ ⟨3, by omega⟩ mk0 = true := by
    simp [toffoliCommutesMask, mk0, pauliToMask, pauliZ]
  simp [heisenbergMaskActiveSplits, heisenbergMaskPruneAux, isActiveToffoliMask]
  intro _ _; exact hComm

/-- `heisenbergWitnessFamily` lies in `LogHeisenbergSplit` (with `0` active splits). -/
theorem heisenbergWitnessFamily_in_logHeisenbergSplit :
    LogHeisenbergSplit heisenbergWitnessFamily :=
  ⟨0, 0, fun n => by rw [heisenbergWitnessFamily_activeSplits]; omega⟩

/-! ### 4.3 P-Uniformity (`PUniformQuantum heisenbergWitnessFamily`) -/

/-- `heisenbergWitnessFamily` is P-uniform (`PUniformQuantum`). -/
theorem heisenbergWitnessFamily_pUniform : PUniformQuantum heisenbergWitnessFamily := by
  let emitConst : Nat → Stmt NR := fun v =>
    .seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))
  let emitX0 : Stmt NR :=
    .seq (.emit .gX) (.seq (emitConst 0) (.emit .sep))
  let emitT123 : Stmt NR :=
    .seq (.emit .gToffoli)
      (.seq (emitConst 1) (.seq (.emit .sep)
        (.seq (emitConst 2) (.seq (.emit .sep)
          (.seq (emitConst 3) (.emit .sep))))))
  let emitXLayer : Stmt NR :=
    .seq (setE rCL (.add (.reg (0 : Rg)) (.const 4)))
      (.seq (.whileNZ rCL (.seq (.dec rCL)
        (.seq (.emit .gX) (.seq (emitN rCIdx) (.seq (.emit .sep) (.inc rCIdx))))))
        (clear rCIdx))
  let prog : Stmt NR :=
    .seq (emitConst 4) (.seq (.emit .sep)
      (.seq (emitConst 0) (.seq (.emit .sep)
        (.seq emitT123 (.seq emitXLayer (.seq emitXLayer emitX0))))))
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
  have hEmitX0 : ∀ (n : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] emitX0 ρ p ρ p (cb 10 400 2)
        (encodeQuantumGate (.x ⟨0, by omega⟩ : QGate (n + 4))) := by
    intro n ρ p hc htmp
    have hall := (Runs.emit (k := NR) (w := []) .gX ρ p).seq
      ((hEmitConst 0 ρ p hc htmp (by omega)).seq (Runs.emit .sep ρ p))
    have hout : [.gX] ++ (encodeNat 0 ++ [.sep]) =
        encodeQuantumGate (.x ⟨0, by omega⟩ : QGate (n + 4)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall; exact hall.mono (by unfold cb; omega)
  have hEmitT123 : ∀ (n : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] emitT123 ρ p ρ p (cb 10 1200 2)
        (encodeQuantumGate (.toffoli ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
          (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega)) : QGate (n + 4))) := by
    intro n ρ p hc htmp
    have hall := (Runs.emit (k := NR) (w := []) .gToffoli ρ p).seq
      ((hEmitConst 1 ρ p hc htmp (by omega)).seq
        ((Runs.emit .sep ρ p).seq
          ((hEmitConst 2 ρ p hc htmp (by omega)).seq
            ((Runs.emit .sep ρ p).seq
              ((hEmitConst 3 ρ p hc htmp (by omega)).seq (Runs.emit .sep ρ p))))))
    have hout : [.gToffoli] ++ (encodeNat 1 ++ ([.sep] ++ (encodeNat 2 ++ ([.sep] ++ (encodeNat 3 ++ [.sep]))))) =
        encodeQuantumGate (.toffoli ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
          (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega)) : QGate (n + 4)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall; exact hall.mono (by unfold cb; omega)
  have hLoopX : ∀ (n rem : Nat), rem ≤ n + 4 → ∀ (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCL = rem → ρ rCIdx = n + 4 - rem →
      Runs (k := NR) []
        (.whileNZ rCL (.seq (.dec rCL) (.seq (.emit .gX) (.seq (emitN rCIdx) (.seq (.emit .sep) (.inc rCIdx))))))
        ρ p (setR (setR ρ rCL 0) rCIdx (n + 4)) p
        (rem * (cb (n + 4) 250 2 + 10) + 2)
        (encodeQuantumGates (((List.finRange (n + 4)).drop (n + 4 - rem)).map QGate.x)) := by
    intro n rem
    induction rem with
    | zero =>
      intro _ ρ p _ hL hIdx
      have hEq : setR (setR ρ rCL 0) rCIdx (n + 4) = ρ := by
        rw [setR_of_eq ρ rCL 0 hL]; exact setR_of_eq ρ rCIdx (n + 4) (by omega)
      rw [hEq]
      have hDropEmpty : (List.finRange (n + 4)).drop (n + 4) = [] :=
        List.drop_of_length_le (by simp)
      rw [Nat.sub_zero, hDropEmpty]; simp only [List.map_nil, encodeQuantumGates, Nat.zero_mul, Nat.zero_add]
      exact ⟨2, Nat.le_refl _, .whileZ hL⟩
    | succ r ih =>
      intro hrem ρ p hc hL hIdx
      let idx := n + 4 - (r + 1)
      have hidxLt : idx < n + 4 := by omega
      have hNZ : ρ rCL ≠ 0 := by omega
      have rDec := Runs.dec (w := []) rCL ρ p
      let ρ1 := setR ρ rCL r
      have hDecEq : setR ρ rCL (ρ rCL - 1) = ρ1 := by simp [ρ1, hL]
      rw [hDecEq] at rDec
      have hc1 : Clean ρ1 := hc.setR rCL (by decide) r
      have hIdx1 : ρ1 rCIdx = idx := by dsimp [ρ1]; rw [setR_other _ _ (by decide)]; exact hIdx
      have rEmN := emitN_spec (w := []) (n + 4) rCIdx (by decide) (by decide) ρ1 p
        (hc1 rEy (by decide)) (hc1 rEq (by decide)) (hc1 rEb (by decide)) (hc1 rEt (by decide))
        (by omega)
      have rInc := Runs.inc (w := []) rCIdx ρ1 p
      let ρ2 := setR ρ1 rCIdx (idx + 1)
      have hIncEq : setR ρ1 rCIdx (ρ1 rCIdx + 1) = ρ2 := by simp [ρ2, hIdx1]
      rw [hIncEq] at rInc
      have hc2 : Clean ρ2 := hc1.setR rCIdx (by decide) (idx + 1)
      have rBody := rDec.seq ((Runs.emit .gX ρ1 p).seq (rEmN.seq ((Runs.emit .sep ρ1 p).seq rInc)))
      have rRest := ih (by omega) ρ2 p hc2
        (by dsimp [ρ2, ρ1]; rw [setR_other _ _ (by decide)]; simp)
        (by dsimp [ρ2]; rw [setR_same]; omega)
      have hEndEq : setR (setR ρ2 rCL 0) rCIdx (n + 4) = setR (setR ρ rCL 0) rCIdx (n + 4) := by
        funext x
        by_cases hx1 : x = rCIdx
        · subst hx1; simp
        · by_cases hx2 : x = rCL
          · subst hx2; simp [setR, hx1]
          · simp [ρ2, ρ1, setR, hx1, hx2]
      rw [hEndEq] at rRest
      obtain ⟨c1, hc1', he1⟩ := rBody
      obtain ⟨c2, hc2', he2⟩ := rRest
      have hDrop : (List.finRange (n + 4)).drop idx = ⟨idx, hidxLt⟩ :: (List.finRange (n + 4)).drop (idx + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact hidxLt)]
        simp [List.getElem_finRange]
      have hOut : ([] ++ ([.gX] ++ (encodeNat (ρ1 rCIdx) ++ ([.sep] ++ [])))) ++
          encodeQuantumGates (((List.finRange (n + 4)).drop (n + 4 - r)).map QGate.x) =
          encodeQuantumGates (((List.finRange (n + 4)).drop idx).map QGate.x) := by
        have hnext : n + 4 - r = idx + 1 := by omega
        rw [hnext, hDrop, List.map_cons, encodeQuantumGates, hIdx1]
        simp [encodeQuantumGate, List.append_assoc]
      refine Runs.out (⟨c1 + c2 + 4, ?_, .whileS hNZ he1 he2⟩ : Runs _ _ _ _ _ _ ((r + 1) * (cb (n + 4) 250 2 + 10) + 2) _) hOut
      have h12 : n + 4 + 1 ≤ (n + 4 + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self _
      rw [Nat.succ_mul]; unfold cb at hc1' hc2' ⊢; simp only [Nat.pow_one] at hc1' hc2' ⊢; omega
  have hEmitLayer : ∀ (n : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ (0 : Rg) = n → ρ rCL = 0 → ρ rCIdx = 0 →
      Runs (k := NR) [] emitXLayer ρ p ρ p (cb (n + 4) 1500 3)
        (encodeQuantumGates ((List.finRange (n + 4)).map QGate.x)) := by
    intro n ρ p hc hN hL0 hIdx0
    have rSet := setE_spec (w := []) (n + 4) rCL (by decide) (.add (.reg (0 : Rg)) (.const 4))
      ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρ p hc (by simp [Ex.AllLe, Ex.eval, hN]) (by omega)
    let ρ1 := setR ρ rCL (n + 4)
    have hSetEq : setR ρ rCL (Ex.eval ρ (.add (.reg (0 : Rg)) (.const 4))) = ρ1 := by
      simp [ρ1, Ex.eval, hN]
    rw [hSetEq] at rSet
    have hc1 : Clean ρ1 := hc.setR rCL (by decide) (n + 4)
    have rLp := hLoopX n (n + 4) (Nat.le_refl _) ρ1 p hc1 (by simp [ρ1])
      (by dsimp [ρ1]; rw [setR_other _ _ (by decide)]; simp [hIdx0])
    let ρ2 := setR (setR ρ1 rCL 0) rCIdx (n + 4)
    have rClr := clear_spec (w := []) rCIdx ρ2 p
    have hEnd : setR ρ2 rCIdx 0 = ρ := by
      funext x
      by_cases hx1 : x = rCIdx
      · subst hx1; simp [hIdx0]
      · by_cases hx2 : x = rCL
        · subst hx2; simp [ρ2, ρ1, setR, hx1, hL0]
        · simp [ρ2, ρ1, setR, hx1, hx2]
    rw [hEnd] at rClr
    have hall := rSet.seq (rLp.seq rClr)
    have hOut : [] ++ (encodeQuantumGates (((List.finRange (n + 4)).drop (n + 4 - (n + 4))).map QGate.x) ++ []) =
        encodeQuantumGates ((List.finRange (n + 4)).map QGate.x) := by
      simp [Nat.sub_self]
    rw [hOut] at hall
    refine hall.mono ?_
    have h1 : (n + 4 + 1) ^ 1 ≤ (n + 4 + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have h2 : (n + 4 + 1) ^ 2 ≤ (n + 4 + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have hle1 : n + 4 + 1 ≤ (n + 4 + 1) ^ 3 := by simpa using h1
    have hmul : (n + 4) * (250 * (n + 4 + 1) ^ 2 + 10) ≤ 260 * (n + 4 + 1) ^ 3 := by
      have hsq1 : 1 ≤ (n + 4 + 1) ^ 2 := Nat.one_le_pow 2 (n + 4 + 1) (by omega)
      have ha : 250 * (n + 4 + 1) ^ 2 + 10 ≤ 260 * (n + 4 + 1) ^ 2 := by omega
      calc (n + 4) * (250 * (n + 4 + 1) ^ 2 + 10)
          ≤ (n + 4 + 1) * (260 * (n + 4 + 1) ^ 2) := Nat.mul_le_mul (by omega) ha
        _ = 260 * ((n + 4 + 1) ^ 2 * (n + 4 + 1)) := by ac_rfl
        _ = 260 * (n + 4 + 1) ^ 3 := by rw [← Nat.pow_succ]
    unfold cb; simp only [Ex.cc, Ex.dd, ρ2, setR_same]
    have hmax : max (max (max 1 0) 1) 1 = 1 := rfl
    rw [hmax]
    omega
  have hB : PolyBounded (fun n => n + 5) :=
    PolyBounded.add ⟨1, 1, fun _ => by simp⟩ (PolyBounded.const 5)
  have hB3 : PolyBounded (fun n => (n + 4 + 1) ^ 3) :=
    PolyBounded.mono (fun n => by
      have h5 : n + 4 + 1 = n + 5 := by omega
      rw [h5, Nat.pow_succ, Nat.pow_two, Nat.mul_assoc]; exact Nat.le_refl _)
      (PolyBounded.mul hB (PolyBounded.mul hB hB))
  have hcost : PolyBounded (fun n => cb (n + 4) 4000 3 + cb 10 3000 2) :=
    PolyBounded.add
      (PolyBounded.mono (fun _ => Nat.le_refl _) (PolyBounded.scale 4000 hB3))
      (PolyBounded.const (cb 10 3000 2))
  unfold PUniformQuantum
  refine polyTime_compose polyTimeComputable_nil prog
    (fun n => encodeQuantumCircuit (heisenbergWitnessFamily n))
    (fun n => cb (n + 4) 4000 3 + cb 10 3000 2) hcost ?_
  intro n
  let ρ0 := regs0 NR n
  have hc0 : Clean ρ0 := ReduceHUniform.regs0_clean n
  have htmp0 : ρ0 rCTmp = 0 := ReduceHUniform.regs0_ne_zero n rCTmp (by decide)
  have hL0 : ρ0 rCL = 0 := ReduceHUniform.regs0_ne_zero n rCL (by decide)
  have hIdx0 : ρ0 rCIdx = 0 := ReduceHUniform.regs0_ne_zero n rCIdx (by decide)
  have rAll :=
    (hEmitConst 4 ρ0 0 hc0 htmp0 (by omega)).seq
      ((Runs.emit .sep ρ0 0).seq
        ((hEmitConst 0 ρ0 0 hc0 htmp0 (by omega)).seq
          ((Runs.emit .sep ρ0 0).seq
            ((hEmitT123 n ρ0 0 hc0 htmp0).seq
              ((hEmitLayer n ρ0 0 hc0 rfl hL0 hIdx0).seq
                ((hEmitLayer n ρ0 0 hc0 rfl hL0 hIdx0).seq
                  (hEmitX0 n ρ0 0 hc0 htmp0)))))))
  obtain ⟨c, hc, he⟩ := rAll
  refine ⟨ρ0, 0, c, ?_, ?_⟩
  · have hC10 : cb 10 350 2 + (1 + (cb 10 350 2 + (1 + (cb 10 1200 2 + cb 10 400 2)))) ≤ cb 10 3000 2 := by
      unfold cb; decide
    have hCN : cb (n + 4) 1500 3 + cb (n + 4) 1500 3 ≤ cb (n + 4) 4000 3 := by
      unfold cb; omega
    omega
  · have hApp : ∀ (g1 g2 : List (QGate (n + 4))),
        encodeQuantumGates (g1 ++ g2) = encodeQuantumGates g1 ++ encodeQuantumGates g2 := by
      intro g1 g2; induction g1 with
      | nil => rfl
      | cons g rest ih => simp [encodeQuantumGates, ih, List.append_assoc]
    have hOut : encodeNat 4 ++ ([.sep] ++ (encodeNat 0 ++ ([.sep] ++
        (encodeQuantumGate (.toffoli ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
            (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega)) : QGate (n + 4)) ++
        (encodeQuantumGates ((List.finRange (n + 4)).map QGate.x) ++
        (encodeQuantumGates ((List.finRange (n + 4)).map QGate.x) ++
        encodeQuantumGate (.x ⟨0, by omega⟩ : QGate (n + 4)))))))) =
        encodeQuantumCircuit (heisenbergWitnessFamily n) := by
      simp only [encodeQuantumCircuit, heisenbergWitnessFamily, heisenbergWitnessGates,
        encodeHeader, hApp, encodeQuantumGates, List.append_assoc, List.append_nil]
      rfl
    rw [← hOut]; exact he

/-! ### 4.4 Escapes All Four Orthogonal Pillars -/

/-- `heisenbergWitnessFamily` escapes `StabRank` (`¬ LogStabSplit`). -/
theorem heisenbergWitnessFamily_not_logStabSplit :
    ¬ LogStabSplit heisenbergWitnessFamily := by
  intro h
  have hSafe : safeSplitWires (heisenbergWitnessFamily 0) = [] := by decide
  have hMem : heisenbergWitnessFamily 0 ∈ condBranches (heisenbergWitnessFamily 0)
      (safeSplitWires (heisenbergWitnessFamily 0)) := by
    rw [hSafe]; simp [condBranches, condGatesBranches]
  have hT0 := h.2 0 (heisenbergWitnessFamily 0) hMem
  have hT1 : toffoliCount (heisenbergWitnessFamily 0).gates = 1 := by decide
  omega

/-- `heisenbergWitnessFamily` has linear cutwidth `≥ n + 4`. -/
theorem heisenbergWitnessFamily_cutwidth_ge (n : Nat) :
    n + 4 ≤ cutwidth (heisenbergWitnessFamily n) := by
  let t := n + 5
  have ht : t < (heisenbergWitnessFamily n).gates.length := by
    have := heisenbergWitnessFamily_gates_length n
    dsimp [t]; omega
  have hge : (workFrontier (heisenbergWitnessFamily n) t).length ≤ cutwidth (heisenbergWitnessFamily n) := by
    have hfold : ∀ (l : List Nat) (acc : Nat),
        acc ≤ l.foldl (fun a i => max a (workFrontier (heisenbergWitnessFamily n) i).length) acc ∧
        ∀ i ∈ l, (workFrontier (heisenbergWitnessFamily n) i).length ≤
          l.foldl (fun a j => max a (workFrontier (heisenbergWitnessFamily n) j).length) acc := by
      intro l; induction l with
      | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
      | cons x xs ih =>
        intro acc
        obtain ⟨h1, h2⟩ := ih (max acc (workFrontier (heisenbergWitnessFamily n) x).length)
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact Nat.le_trans (Nat.le_max_right _ _) h1
        · exact h2 i hmem
    exact (hfold (List.range (heisenbergWitnessFamily n).gates.length) 0).2 t (List.mem_range.mpr ht)
  have hTouchX : ∀ (w : Fin (n + 4)), gatesTouch w ((List.finRange (n + 4)).map QGate.x) = true := by
    intro w
    simp only [gatesTouch, List.any_eq_true]
    exact ⟨.x w, List.mem_map.mpr ⟨w, List.mem_finRange w, rfl⟩, by simp [CutwidthCore.gateTouches]⟩
  let gL : List (QGate (n + 4)) :=
    [.toffoli ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
        (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega))] ++
    ((List.finRange (n + 4)).map QGate.x)
  let gR : List (QGate (n + 4)) :=
    ((List.finRange (n + 4)).map QGate.x) ++ [.x ⟨0, by omega⟩]
  have hSplit : (heisenbergWitnessFamily n).gates = gL ++ gR := by
    simp [heisenbergWitnessFamily, heisenbergWitnessGates, gL, gR, List.append_assoc]
  have hlenL : gL.length = t := by simp [gL, t]
  have hTake : (heisenbergWitnessGates n).take t = gL := by
    rw [show heisenbergWitnessGates n = gL ++ gR from hSplit, ← hlenL, List.take_left]
  have hDrop : (heisenbergWitnessGates n).drop t = gR := by
    rw [show heisenbergWitnessGates n = gL ++ gR from hSplit, ← hlenL, List.drop_left]
  have hAllWork : ∀ w : Fin (n + (heisenbergWitnessFamily n).ancillas),
      workPred (heisenbergWitnessFamily n) t w = true := by
    intro w
    let w' : Fin (n + 4) := w
    have hL : gatesTouch w' gL = true := by
      simp only [gL, gatesTouch_append, hTouchX w', Bool.or_true]
    have hR : gatesTouch w' gR = true := by
      simp only [gR, gatesTouch_append, hTouchX w', Bool.true_or]
    have hA : activePred (heisenbergWitnessFamily n) t w = true := by
      change gatesTouch w' ((heisenbergWitnessGates n).take t) &&
        (gatesTouch w' ((heisenbergWitnessGates n).drop t) ||
          decide (w' = ⟨0, by omega⟩)) = true
      rw [hTake, hDrop, hL, hR]; rfl
    simp only [workPred, hA, Bool.true_or]
  have hWfLen : (workFrontier (heisenbergWitnessFamily n) t).length = n + 4 := by
    unfold workFrontier
    rw [List.filter_eq_self.mpr (fun w _ => hAllWork w), List.length_finRange]; rfl
  exact Nat.le_trans (Nat.le_of_eq hWfLen.symm) hge

/-- `heisenbergWitnessFamily` escapes `Cutwidth` (`¬ LogCutwidth`). -/
theorem heisenbergWitnessFamily_not_logCutwidth :
    ¬ LogCutwidth heisenbergWitnessFamily := by
  rintro ⟨a, b, h⟩
  have hquad : ∀ k, (k + 4) * (k + 4) ≤ 2 ^ (k + 4) := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
      have h1 : k + 1 + 4 = (k + 4) + 1 := by omega
      have hsq : (k + 1 + 4) * (k + 1 + 4) = (k + 4) * (k + 4) + 2 * (k + 4) + 1 := by
        rw [h1, Nat.succ_mul, Nat.mul_succ]; omega
      have h2 : 2 * (k + 4) + 1 ≤ (k + 4) * (k + 4) := by
        have : 3 * (k + 4) ≤ (k + 4) * (k + 4) := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [hsq, h1, Nat.pow_succ, Nat.mul_two]
      omega
  let k := a + b + 4
  have h1 := h (2 ^ k)
  have h2 := heisenbergWitnessFamily_cutwidth_ge (2 ^ k)
  rw [Nat.log2_two_pow] at h1
  have hq : k * k ≤ 2 ^ k := hquad (a + b)
  have hb : b ≤ b * k := Nat.le_mul_of_pos_right b (by dsimp [k]; omega)
  have hsum : a * k + b * k = (a + b) * k := (Nat.add_mul a b k).symm
  have hle : (a + b + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by dsimp [k]; omega)
  rw [Nat.succ_mul] at hle
  have hk : 0 < k := by dsimp [k]; omega
  omega

/-- `heisenbergWitnessFamily` escapes `Matchgate` (`¬ IsMatchgateFamily`). -/
theorem heisenbergWitnessFamily_not_isMatchgateFamily :
    ¬ IsMatchgateFamily heisenbergWitnessFamily := by
  intro h
  obtain ⟨ops, hops, _⟩ := h 0
  cases ops with
  | nil => simp [heisenbergWitnessFamily, heisenbergWitnessGates, MatchgateCore.opsGates] at hops
  | cons op rest =>
    cases op with
    | mgX j =>
      simp only [heisenbergWitnessFamily, heisenbergWitnessGates, MatchgateCore.opsGates,
        MatchgateCore.opGates, List.cons_append] at hops
      cases hops
    | mgZ j =>
      simp only [heisenbergWitnessFamily, heisenbergWitnessGates, MatchgateCore.opsGates,
        MatchgateCore.opGates, List.cons_append] at hops
      cases hops
    | mgGHH j hj =>
      simp only [heisenbergWitnessFamily, heisenbergWitnessGates, MatchgateCore.opsGates,
        MatchgateCore.opGates, List.cons_append] at hops
      cases hops
    | mgFSWAP j hj =>
      simp only [heisenbergWitnessFamily, heisenbergWitnessGates, MatchgateCore.opsGates,
        MatchgateCore.opGates, List.cons_append] at hops
      cases hops
    | mgHouse4 j hj =>
      simp only [heisenbergWitnessFamily] at hj; omega

/-- `heisenbergWitnessFamily` escapes `SymSubspace` (`¬ IsSymSubspaceFamily`). -/
theorem heisenbergWitnessFamily_not_isSymSubspaceFamily :
    ¬ IsSymSubspaceFamily heisenbergWitnessFamily := by
  intro h
  obtain ⟨ops, hops, hval⟩ := h 0
  have hSome : SymSubspaceCore.parseSymOpsOpt (heisenbergWitnessFamily 0).gates = some ops := by
    rw [hops]; exact SymSubspaceCore.parseSymOpsOpt_opsGates ops hval
  have hNone : SymSubspaceCore.parseSymOpsOpt (heisenbergWitnessFamily 0).gates = none := by decide
  rw [hNone] at hSome
  exact nomatch hSome

/-- **STRICT QUADRUPLE-SEPARATION WITNESS (PROVED, ZERO `sorry`).**
    `heisenbergWitnessFamily` is a polynomial-size, P-uniform quantum circuit family deciding
    `heisenbergWitnessLang` with probability 1 that satisfies `LogHeisenbergSplit` (`0` active
    splits), while simultaneously escaping ALL FOUR orthogonal pillars:
    1. **`StabRank`** (`¬ LogStabSplit`);
    2. **`Cutwidth`** (`¬ LogCutwidth`, linear cutwidth `≥ n + 4`);
    3. **`Matchgate`** (`¬ IsMatchgateFamily`);
    4. **`SymSubspace`** (`¬ IsSymSubspaceFamily`). -/
theorem heisenbergWitnessFamily_quadruple_separation :
    PUniformQuantum heisenbergWitnessFamily ∧
    PolyBounded (fun n => (heisenbergWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (heisenbergWitnessFamily n).gates.length) ∧
    DecidesQuantum heisenbergWitnessFamily heisenbergWitnessLang ∧
    LogHeisenbergSplit heisenbergWitnessFamily ∧
    (∀ n, heisenbergActiveSplits (heisenbergWitnessFamily n) = 0) ∧
    ¬ LogStabSplit heisenbergWitnessFamily ∧
    ¬ LogCutwidth heisenbergWitnessFamily ∧
    (∀ n, n + 4 ≤ cutwidth (heisenbergWitnessFamily n)) ∧
    ¬ IsMatchgateFamily heisenbergWitnessFamily ∧
    ¬ IsSymSubspaceFamily heisenbergWitnessFamily :=
  ⟨heisenbergWitnessFamily_pUniform,
   heisenbergWitnessFamily_poly.1,
   heisenbergWitnessFamily_poly.2,
   heisenbergWitnessFamily_decides,
   heisenbergWitnessFamily_in_logHeisenbergSplit,
   heisenbergWitnessFamily_activeSplits,
   heisenbergWitnessFamily_not_logStabSplit,
   heisenbergWitnessFamily_not_logCutwidth,
   heisenbergWitnessFamily_cutwidth_ge,
   heisenbergWitnessFamily_not_isMatchgateFamily,
   heisenbergWitnessFamily_not_isSymSubspaceFamily⟩

/-! ## 5. Honest Tightened Open Frontier (`HeisenbergCoreCompressionOpen`)

The irreducible open residual after factoring out **all seven** P-uniformly simulable regimes
(`SplitLogToffoli`, `LogHadamard`, `LogStabSplit`, `LogCutwidth`, `IsMatchgateFamily`,
`IsSymSubspaceFamily`, and `LogHeisenbergSplit`) on `normalizeConeTableau (f n)`.
`P_eq_BQP_uniform` remains untouched and open.
-/

/-- The irreducible open frontier after factoring out `LogHeisenbergSplit` alongside
    `SplitLogToffoli`, `LogHadamard`, `LogStabSplit`, `LogCutwidth`, `IsMatchgateFamily`,
    and `IsSymSubspaceFamily`. -/
def HeisenbergCoreCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ SplitLogToffoli (fun n => normalizeConeTableau (f n)) →
    ¬ LogHadamard (fun n => normalizeConeTableau (f n)) →
    ¬ LogStabSplit (fun n => normalizeConeTableau (f n)) →
    ¬ LogCutwidth (fun n => normalizeConeTableau (f n)) →
    ¬ IsMatchgateFamily (fun n => normalizeConeTableau (f n)) →
    ¬ IsSymSubspaceFamily (fun n => normalizeConeTableau (f n)) →
    ¬ LogHeisenbergSplit (fun n => normalizeConeTableau (f n)) →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

/-- **EXACT BICONDITIONAL (PROVED).**
    `HeisenbergCoreCompressionOpen ↔ SymSubspaceCoreCompressionOpen`. -/
theorem heisenbergCoreCompression_iff_symSubspaceCoreCompression :
    HeisenbergCoreCompressionOpen ↔ SymSubspaceCoreCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hSym
    by_cases hHeis : LogHeisenbergSplit (fun n => normalizeConeTableau (f n))
    · obtain ⟨g, hU, hA, hG, hD, hH⟩ :=
        uniformP_hfree_family
          (normalizeConeTableau_heisenberg_in_uniformP hunif hanc hsz hdec hHeis)
      exact ⟨g, hU, hA, hG, hD, splitLogToffoli_of_hFree hH⟩
    · exact hCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hSym hHeis
  · intro hSym L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hNotSym _
    exact hSym L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hNotSym

/-- **EXACT BICONDITIONAL (PROVED).**
    `HeisenbergCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem heisenbergCoreCompression_iff_P_eq_BQP :
    HeisenbergCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  heisenbergCoreCompression_iff_symSubspaceCoreCompression.trans
    symSubspaceCoreCompression_iff_P_eq_BQP

end PvsBQP.HeisenbergUniform
