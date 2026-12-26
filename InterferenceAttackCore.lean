import LogToffoliUniformCore
import SparseHadamardAttack

/-!
# Direct Classical Attack on the `UniformP = UniformBQP` Interference Seam (Core)

This module pushes the provable classical simulation frontier strictly beyond both
`LogHUniform` (`O(log n)` Hadamards) and `LogToffoliUniform` (`O(log n)` Toffolis),
and introduces a sound joint `(H, Toffoli)` reduction compiler `reduceHT`.

## Main results (all proved, zero `sorry`, standard axioms only)
1. **Canonical classical-prefix / quantum-suffix split** (`splitAtFirstH`, `postHToffoliCount`,
   `SplitLogToffoli`):
   - `splitAtFirstH_post_toffoli_min`: splitting at the first Hadamard minimizes post-prefix
     Toffoli count over all Hadamard-free prefixes.
   - `SplitLogToffoli` subsumes both all Hadamard-free (classical) families (even with
     `Ω(poly(n))` Toffolis) and all `LogToffoli` families (even with `Ω(poly(n))` Hadamards).
2. **Oblivious classical compiler `compileSplitLogToffoli`**:
   - `compileSplitLogToffoli_correct`: exact unconditional correctness for every
     `QuantumCircuit n`.
   - `compileSplitLogToffoli_size_poly`: polynomial ancillas and gate count for every
     polynomial-size `SplitLogToffoli` family.
3. **Strict separation witness `splitWitnessFamily`**:
   - Simultaneously has `Ω(n)` Toffolis AND `Ω(n)` Hadamards (`¬ LogHadamard` and
     `¬ LogToffoli`), yet satisfies `SplitLogToffoli` (`postHToffoliCount = 0`).
4. **Joint `(H, Toffoli)` reduction compiler `reduceHT`**:
   - Combines dead-ancilla `|0⟩`-control elimination (`elimZeroCtrl`), adjacent self-inverse
     `X`/`CNOT`/`Toffoli` cancellation (`cancelAdjT`), and `SparseHadamardAttack.reduceH`.
   - `reduceHT_accepts_iff`, `reduceHT_decides`, `reduceHT_gates_le`.
   - `reduceHT_strictly_beats_reduceH`: explicit gadget where `reduceH` leaves `1` Toffoli
     and `2` Hadamards, while `reduceHT` reduces both to `0`.
5. **Pure classical circuit family `innerProdCircuit`** deciding `innerProdLang` (used in
   `InterferenceAttackUniform` to prove `innerProdLang_in_uniformP` and `¬ LogToffoliConjecture`).
-/

namespace PvsBQP
namespace InterferenceAttack

open LogToffoliUniform SparseHadamardAttack

private theorem ite_pos' {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ite_neg' {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

private theorem dite_pos' {α : Type} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := by simp [h]

private theorem dite_neg' {α : Type} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α} (h : ¬ p) :
    (if hp : p then a hp else b hp) = b h := by simp [h]

/-! ## 1. Canonical Classical-Prefix / Quantum-Suffix Decomposition -/

/-- Test whether a quantum gate is a Hadamard gate. -/
def isH {m : Nat} : QGate m → Bool
  | .h _ => true
  | _ => false

/-- Canonical split of a gate list at the first Hadamard gate:
    `(pre, post)` with `pre ++ post = gs` and `hCount pre = 0`. -/
def splitAtFirstH {m : Nat} : List (QGate m) → List (QGate m) × List (QGate m)
  | [] => ([], [])
  | .h t :: gs => ([], .h t :: gs)
  | g :: gs =>
    let p := splitAtFirstH gs
    (g :: p.1, p.2)

theorem splitAtFirstH_append {m : Nat} (gs : List (QGate m)) :
    (splitAtFirstH gs).1 ++ (splitAtFirstH gs).2 = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | h t => rfl
    | x t => simp [splitAtFirstH, ih]
    | cnot c t h => simp [splitAtFirstH, ih]
    | toffoli c1 c2 t h1 h2 => simp [splitAtFirstH, ih]

theorem splitAtFirstH_pre_hCount {m : Nat} (gs : List (QGate m)) :
    hCount (splitAtFirstH gs).1 = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | h t => rfl
    | x t => simpa [splitAtFirstH, hCount] using ih
    | cnot c t h => simpa [splitAtFirstH, hCount] using ih
    | toffoli c1 c2 t h1 h2 => simpa [splitAtFirstH, hCount] using ih

theorem toffoliCount_append {m : Nat} (a b : List (QGate m)) :
    toffoliCount (a ++ b) = toffoliCount a + toffoliCount b := by
  induction a with
  | nil => simp [toffoliCount]
  | cons g rest ih =>
    cases g <;> simp [toffoliCount, ih] <;> omega

theorem hCount_append' {m : Nat} (a b : List (QGate m)) :
    hCount (a ++ b) = hCount a + hCount b := by
  induction a with
  | nil => simp [hCount]
  | cons g rest ih =>
    cases g <;> simp [hCount, ih] <;> omega

/-- Splitting at the first Hadamard is canonically optimal: for any split `gs = pre' ++ post'`
    with `hCount pre' = 0`, `(splitAtFirstH gs).2` is a suffix of `post'`, hence has no more
    Toffoli gates than `post'`. -/
theorem splitAtFirstH_post_toffoli_min {m : Nat} (pre' post' : List (QGate m))
    (h0 : hCount pre' = 0) :
    toffoliCount (splitAtFirstH (pre' ++ post')).2 ≤ toffoliCount post' := by
  induction pre' with
  | nil =>
    rw [List.nil_append]
    have hsplit := splitAtFirstH_append post'
    have hsum : toffoliCount (splitAtFirstH post').1 + toffoliCount (splitAtFirstH post').2 =
        toffoliCount post' := by
      rw [← toffoliCount_append, hsplit]
    omega
  | cons g rest ih =>
    cases g with
    | h t => simp [hCount] at h0
    | x t =>
      simp only [List.cons_append, splitAtFirstH]
      exact ih (by simpa [hCount] using h0)
    | cnot c t h =>
      simp only [List.cons_append, splitAtFirstH]
      exact ih (by simpa [hCount] using h0)
    | toffoli c1 c2 t h1 h2 =>
      simp only [List.cons_append, splitAtFirstH]
      exact ih (by simpa [hCount] using h0)

/-- Number of Toffoli gates occurring at or after the first Hadamard gate. -/
def postHToffoliCount {n : Nat} (c : QuantumCircuit n) : Nat :=
  toffoliCount (splitAtFirstH c.gates).2

theorem postHToffoliCount_le_toffoliCount {n : Nat} (c : QuantumCircuit n) :
    postHToffoliCount c ≤ toffoliCount c.gates := by
  unfold postHToffoliCount
  have h := splitAtFirstH_post_toffoli_min [] c.gates rfl
  simpa using h

theorem postHToffoliCount_eq_zero_of_hCount_zero {n : Nat} (c : QuantumCircuit n)
    (h0 : hCount c.gates = 0) : postHToffoliCount c = 0 := by
  unfold postHToffoliCount
  have h := splitAtFirstH_post_toffoli_min c.gates [] h0
  simp only [List.append_nil, toffoliCount] at h
  omega

/-- Quantum circuit families whose post-Hadamard Toffoli count is `O(log n)`
    (allowing arbitrarily many polynomial Toffolis before the first Hadamard,
    and arbitrarily many polynomial Hadamards after it). -/
def SplitLogToffoli (f : QuantumFamily) : Prop :=
  ∃ c d : Nat, ∀ n, postHToffoliCount (f n) ≤ c * Nat.log2 n + d

theorem splitLogToffoli_of_logToffoli {f : QuantumFamily} (h : LogToffoli f) :
    SplitLogToffoli f := by
  obtain ⟨c, d, hcd⟩ := h
  exact ⟨c, d, fun n => Nat.le_trans (postHToffoliCount_le_toffoliCount (f n)) (hcd n)⟩

theorem splitLogToffoli_of_hFree {f : QuantumFamily} (h : ∀ n, hCount (f n).gates = 0) :
    SplitLogToffoli f :=
  ⟨0, 0, fun n => by rw [postHToffoliCount_eq_zero_of_hCount_zero (f n) (h n)]; omega⟩

/-! ## 2. Classical-Prefix Evaluation & Oblivious Compiler `compileSplitLogToffoli` -/

/-- Classical evaluation of a Hadamard-free gate list on a computational basis state. -/
def evalClassicalPre {m : Nat} : List (QGate m) → Bits m → Bits m
  | [], s => s
  | .x t :: gs, s => evalClassicalPre gs (s.flip t)
  | .cnot c t _ :: gs, s => evalClassicalPre gs (cnotBit c t s)
  | .toffoli c1 c2 t _ _ :: gs, s => evalClassicalPre gs (toffoliBit c1 c2 t s)
  | .h _ :: gs, s => evalClassicalPre gs s

theorem applyQGate_cnot_basisState {m : Nat} (c t : Fin m) (h : c ≠ t) (s : Bits m) :
    applyQGate (.cnot c t h) (basisState s) = basisState (cnotBit c t s) := by
  simp only [applyQGate, basisState]
  congr 1
  funext bs
  have hinv : ∀ u : Bits m, cnotBit c t (cnotBit c t u) = u := by
    intro u
    unfold cnotBit
    cases hc : u.get c with
    | false => simp [hc]
    | true =>
      have hne : (u.flip t).get c = true := by
        rw [LHC.Bits.get_flip, ite_neg' h, hc]
      simp [hne, Bits.flip_flip]
  have hiff : cnotBit c t bs = s ↔ bs = cnotBit c t s := by
    constructor
    · intro heq; rw [← heq, hinv]
    · intro heq; rw [heq, hinv]
  have hsplit : (if bs.get c = true then (if bs.flip t = s then (1 : Int) else 0)
      else (if bs = s then 1 else 0)) =
      (if cnotBit c t bs = s then 1 else 0) := by
    unfold cnotBit
    cases bs.get c <;> rfl
  rw [hsplit]
  simp [hiff]

theorem evalQGates_classicalPre {m : Nat} (gs : List (QGate m)) (h0 : hCount gs = 0) (s : Bits m) :
    evalQGates gs (basisState s) = basisState (evalClassicalPre gs s) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | h t => simp [hCount] at h0
    | x t =>
      simp only [evalQGates, List.foldl_cons, evalClassicalPre] at ih ⊢
      rw [applyQGate_x_basisState]
      exact ih (by simpa [hCount] using h0) (s.flip t)
    | cnot c t h =>
      simp only [evalQGates, List.foldl_cons, evalClassicalPre] at ih ⊢
      rw [applyQGate_cnot_basisState]
      exact ih (by simpa [hCount] using h0) (cnotBit c t s)
    | toffoli c1 c2 t h1 h2 =>
      simp only [evalQGates, List.foldl_cons, evalClassicalPre] at ih ⊢
      rw [applyQGate_toffoli_basisState]
      exact ih (by simpa [hCount] using h0) (toffoliBit c1 c2 t s)

/-- The quantum suffix of `c` viewed as a 0-ancilla circuit on all `n + c.ancillas` wires. -/
def postCircuit {n : Nat} (c : QuantumCircuit n) : QuantumCircuit (n + c.ancillas) where
  ancillas := 0
  gates := (splitAtFirstH c.gates).2
  output := ⟨c.output.val, by have := c.output.isLt; omega⟩

theorem runQuantum_eq_postCircuit {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    runQuantum (postCircuit c) (evalClassicalPre (splitAtFirstH c.gates).1 (x.padZeros c.ancillas)) =
    runQuantum c x := by
  unfold runQuantum postCircuit
  simp only [Bits.padZeros]
  have hpre := evalQGates_classicalPre (splitAtFirstH c.gates).1 (splitAtFirstH_pre_hCount c.gates)
    (x.padZeros c.ancillas)
  rw [← hpre]
  unfold evalQGates
  exact (List.foldl_append (f := fun acc g => applyQGate g acc)
    (b := basisState (x.padZeros c.ancillas))
    (l := (splitAtFirstH c.gates).1) (l' := (splitAtFirstH c.gates).2)).symm.trans
    (congrArg _ (splitAtFirstH_append c.gates))

/-- Compile a Hadamard-free gate list to oblivious NAND-XOR gates shifted by wire offset `off`,
    using wire `0` as the constant-`false` ancilla (valid whenever `0 < off`). -/
def compilePreGateNG {m : Nat} (off : Nat) : QGate m → List LHC.NG
  | .x t => LHC.notG (off + t.val)
  | .cnot c t _ => LHC.copyG (off + c.val) (off + t.val)
  | .toffoli c1 c2 t _ _ => LHC.andG (off + c1.val) (off + c2.val) (off + t.val)
  | .h _ => []

def compilePreNG {m : Nat} (off : Nat) : List (QGate m) → List LHC.NG
  | [] => []
  | g :: gs => compilePreGateNG off g ++ compilePreNG off gs

theorem compilePreNG_length_le {m : Nat} (off : Nat) (gs : List (QGate m)) :
    (compilePreNG off gs).length ≤ 2 * gs.length := by
  induction gs with
  | nil => simp [compilePreNG]
  | cons g rest ih =>
    cases g <;> simp [compilePreNG, compilePreGateNG, LHC.notG, LHC.copyG, LHC.andG] <;> omega

theorem envOf_padZeros_shift {m : Nat} (off : Nat) (s : Bits m) (i : Nat) :
    LHC.envOf (s.padZeros off) i =
      if h : off ≤ i ∧ i < m + off then s.get ⟨i - off, by omega⟩ else false := by
  unfold LHC.envOf
  by_cases hi : i < m + off
  · rw [dite_pos' hi, LHC.Bits.get_padZeros s off i hi]
    by_cases hlt : i < off
    · have hn : ¬ (off ≤ i ∧ i < m + off) := by omega
      rw [dite_pos' hlt, dite_neg' hn]
    · have hy : off ≤ i ∧ i < m + off := by omega
      rw [dite_neg' hlt, dite_pos' hy]
  · have hn : ¬ (off ≤ i ∧ i < m + off) := by omega
    rw [dite_neg' hi, dite_neg' hn]

theorem compilePreNG_run {m : Nat} (off : Nat) (hoff : 0 < off) (gs : List (QGate m))
    (h0 : hCount gs = 0) (s : Bits m) :
    LHC.runN (m + off) (compilePreNG off gs) (LHC.envOf (s.padZeros off)) =
    LHC.envOf ((evalClassicalPre gs s).padZeros off) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g rest ih =>
    have hz : LHC.envOf (s.padZeros off) 0 = false := by
      rw [envOf_padZeros_shift]
      exact dite_neg' (by omega)
    cases g with
    | h t => simp [hCount] at h0
    | x t =>
      have ht := t.isLt
      simp only [compilePreNG, compilePreGateNG, LHC.runN_append, evalClassicalPre]
      have hstep : LHC.runN (m + off) (LHC.notG (off + t.val)) (LHC.envOf (s.padZeros off)) =
          LHC.envOf ((s.flip t).padZeros off) := by
        funext i
        rw [LHC.notG_run _ hz (by omega) (by omega)]
        rw [envOf_padZeros_shift (s := s.flip t)]
        by_cases hit : i = off + t.val
        · subst hit
          have hy : off ≤ off + t.val ∧ off + t.val < m + off := ⟨by omega, by omega⟩
          rw [ite_pos' rfl, envOf_padZeros_shift (s := s), dite_pos' hy, dite_pos' hy]
          have hfin : (⟨off + t.val - off, by omega⟩ : Fin m) = t := Fin.ext (by dsimp; omega)
          rw [hfin, LHC.Bits.get_flip, ite_pos' rfl]
        · rw [ite_neg' hit, envOf_padZeros_shift (s := s)]
          by_cases hy : off ≤ i ∧ i < m + off
          · rw [dite_pos' hy, dite_pos' hy, LHC.Bits.get_flip]
            have hne : (⟨i - off, by omega⟩ : Fin m) ≠ t :=
              fun e => hit (by have hv := congrArg Fin.val e; dsimp at hv; omega)
            rw [ite_neg' hne]
          · rw [dite_neg' hy, dite_neg' hy]
      rw [hstep]
      exact ih (by simpa [hCount] using h0) (s.flip t)
    | cnot c t hct =>
      have hc := c.isLt
      have ht := t.isLt
      simp only [compilePreNG, compilePreGateNG, LHC.runN_append, evalClassicalPre]
      have hstep : LHC.runN (m + off) (LHC.copyG (off + c.val) (off + t.val)) (LHC.envOf (s.padZeros off)) =
          LHC.envOf ((cnotBit c t s).padZeros off) := by
        funext i
        have hne : off + c.val ≠ off + t.val := fun e => hct (Fin.ext (by omega))
        rw [LHC.copyG_run _ hz (by omega) (by omega) hne (by omega)]
        rw [envOf_padZeros_shift (s := cnotBit c t s)]
        by_cases hit : i = off + t.val
        · subst hit
          have hyt : off ≤ off + t.val ∧ off + t.val < m + off := ⟨by omega, by omega⟩
          have hyc : off ≤ off + c.val ∧ off + c.val < m + off := ⟨by omega, by omega⟩
          rw [ite_pos' rfl, envOf_padZeros_shift (s := s), envOf_padZeros_shift (s := s),
            dite_pos' hyt, dite_pos' hyc, dite_pos' hyt]
          have hft : (⟨off + t.val - off, by omega⟩ : Fin m) = t := Fin.ext (by dsimp; omega)
          have hfc : (⟨off + c.val - off, by omega⟩ : Fin m) = c := Fin.ext (by dsimp; omega)
          rw [hft, hfc]
          unfold cnotBit
          cases s.get c <;> simp [LHC.Bits.get_flip]
        · rw [ite_neg' hit, envOf_padZeros_shift (s := s)]
          by_cases hy : off ≤ i ∧ i < m + off
          · rw [dite_pos' hy, dite_pos' hy]
            have hnei : (⟨i - off, by omega⟩ : Fin m) ≠ t :=
              fun e => hit (by have hv := congrArg Fin.val e; dsimp at hv; omega)
            unfold cnotBit
            cases s.get c <;> simp [LHC.Bits.get_flip, hnei]
          · rw [dite_neg' hy, dite_neg' hy]
      rw [hstep]
      exact ih (by simpa [hCount] using h0) (cnotBit c t s)
    | toffoli c1 c2 t h1 h2 =>
      have hc1 := c1.isLt
      have hc2 := c2.isLt
      have ht := t.isLt
      simp only [compilePreNG, compilePreGateNG, LHC.runN_append, evalClassicalPre]
      have hstep : LHC.runN (m + off) (LHC.andG (off + c1.val) (off + c2.val) (off + t.val))
          (LHC.envOf (s.padZeros off)) =
          LHC.envOf ((toffoliBit c1 c2 t s).padZeros off) := by
        funext i
        have hne1 : off + c1.val ≠ off + t.val := fun e => h1 (Fin.ext (by omega))
        have hne2 : off + c2.val ≠ off + t.val := fun e => h2 (Fin.ext (by omega))
        rw [LHC.andG_run _ hz (by omega) (by omega) (by omega) hne1 hne2 (by omega)]
        rw [envOf_padZeros_shift (s := toffoliBit c1 c2 t s)]
        by_cases hit : i = off + t.val
        · subst hit
          have hyt : off ≤ off + t.val ∧ off + t.val < m + off := ⟨by omega, by omega⟩
          have hy1 : off ≤ off + c1.val ∧ off + c1.val < m + off := ⟨by omega, by omega⟩
          have hy2 : off ≤ off + c2.val ∧ off + c2.val < m + off := ⟨by omega, by omega⟩
          rw [ite_pos' rfl, envOf_padZeros_shift (s := s), envOf_padZeros_shift (s := s),
            envOf_padZeros_shift (s := s), dite_pos' hyt, dite_pos' hy1, dite_pos' hy2, dite_pos' hyt]
          have hft : (⟨off + t.val - off, by omega⟩ : Fin m) = t := Fin.ext (by dsimp; omega)
          have hf1 : (⟨off + c1.val - off, by omega⟩ : Fin m) = c1 := Fin.ext (by dsimp; omega)
          have hf2 : (⟨off + c2.val - off, by omega⟩ : Fin m) = c2 := Fin.ext (by dsimp; omega)
          rw [hft, hf1, hf2]
          unfold toffoliBit
          cases s.get c1 <;> cases s.get c2 <;> simp [LHC.Bits.get_flip]
        · rw [ite_neg' hit, envOf_padZeros_shift (s := s)]
          by_cases hy : off ≤ i ∧ i < m + off
          · rw [dite_pos' hy, dite_pos' hy]
            have hnei : (⟨i - off, by omega⟩ : Fin m) ≠ t :=
              fun e => hit (by have hv := congrArg Fin.val e; dsimp at hv; omega)
            unfold toffoliBit
            cases s.get c1 && s.get c2 <;> simp [LHC.Bits.get_flip, hnei]
          · rw [dite_neg' hy, dite_neg' hy]
      rw [hstep]
      exact ih (by simpa [hCount] using h0) (toffoliBit c1 c2 t s)

/-- Total ancillas of `compileSplitLogToffoli c`. -/
def splitAnc {n : Nat} (c : QuantumCircuit n) : Nat :=
  c.ancillas + Ac (postCircuit c)

/-- Total wires of `compileSplitLogToffoli c`. -/
def splitWires {n : Nat} (c : QuantumCircuit n) : Nat :=
  n + splitAnc c

theorem splitWires_eq {n : Nat} (c : QuantumCircuit n) :
    splitWires c = Wc (postCircuit c) := by
  unfold splitWires splitAnc Wc
  omega

/-- Oblivious NAND-XOR gate list for `compileSplitLogToffoli c`. -/
def compileSplitLogToffoliNG {n : Nat} (c : QuantumCircuit n) : List LHC.NG :=
  compilePreNG (Ac (postCircuit c)) (splitAtFirstH c.gates).1 ++
  compileLogToffoliNG (postCircuit c)

/-- **Oblivious classical compiler** for arbitrary classical-prefix + quantum-suffix circuits.
    Handles arbitrary `poly(n)` Toffolis before the first Hadamard and arbitrary `poly(n)`
    Hadamards + `O(log n)` Toffolis after it. -/
def compileSplitLogToffoli {n : Nat} (c : QuantumCircuit n) : ClassicalCircuit n where
  ancillas := splitAnc c
  gates := (compileSplitLogToffoliNG c).filterMap (LHC.NG.toCG (splitWires c))
  output := ⟨OUTc (postCircuit c), by
    have hlt : OUTc (postCircuit c) < Ac (postCircuit c) := by unfold Ac; omega
    unfold splitAnc; omega⟩

theorem envOf_padZeros_add {n : Nat} (x : Bits n) (a b : Nat) :
    LHC.envOf (x.padZeros (a + b)) = LHC.envOf ((x.padZeros a).padZeros b) := by
  funext i
  unfold LHC.envOf
  by_cases hi : i < n + (a + b)
  · have hi' : i < n + a + b := by omega
    rw [dite_pos' hi, dite_pos' hi', LHC.Bits.get_padZeros x (a + b) i hi,
      LHC.Bits.get_padZeros (x.padZeros a) b i hi']
    by_cases h1 : i < b
    · have h2 : i < a + b := by omega
      rw [dite_pos' h2, dite_pos' h1]
    · rw [dite_neg' h1, LHC.Bits.get_padZeros x a (i - b) (by omega)]
      by_cases h2 : i < a + b
      · have h3 : i - b < a := by omega
        rw [dite_pos' h2, dite_pos' h3]
      · have h3 : ¬ (i - b < a) := by omega
        rw [dite_neg' h2, dite_neg' h3]
        congr 2; omega
  · have hi' : ¬ (i < n + a + b) := by omega
    rw [dite_neg' hi, dite_neg' hi']

/-- **Unconditional exact correctness** of `compileSplitLogToffoli` for every quantum circuit. -/
theorem compileSplitLogToffoli_correct {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    evalClassical (compileSplitLogToffoli c) x = true ↔ accepts (runQuantum c x) c.output := by
  let cp := postCircuit c
  let s1 := evalClassicalPre (splitAtFirstH c.gates).1 (x.padZeros c.ancillas)
  have hA2 : 0 < Ac cp := by unfold Ac; omega
  have hOut : OUTc cp < splitWires c := by
    have : OUTc cp < Ac cp := by unfold Ac; omega
    show OUTc cp < n + (c.ancillas + Ac cp); omega
  have hOut' : OUTc cp < Wc cp := by rw [← splitWires_eq]; exact hOut
  have heval1 : evalClassical (compileSplitLogToffoli c) x =
      LHC.envOf (evalClassicalGates (compileSplitLogToffoli c).gates (x.padZeros (splitAnc c))) (OUTc cp) := by
    unfold evalClassical compileSplitLogToffoli LHC.envOf
    change _ = if h : OUTc cp < splitWires c then _ else false
    rw [dite_pos' hOut]
  rw [heval1]
  have hbridge := LHC.envOf_bridge (W := splitWires c) (compileSplitLogToffoliNG c) (x.padZeros (splitAnc c))
  change LHC.envOf (evalClassicalGates ((compileSplitLogToffoliNG c).filterMap (LHC.NG.toCG (splitWires c)))
    (x.padZeros (splitAnc c))) (OUTc cp) = true ↔ _
  rw [hbridge, compileSplitLogToffoliNG, LHC.runN_append]
  have hpad : LHC.envOf (W := splitWires c) (x.padZeros (splitAnc c)) =
      LHC.envOf ((x.padZeros c.ancillas).padZeros (Ac (postCircuit c))) :=
    envOf_padZeros_add x c.ancillas (Ac (postCircuit c))
  rw [hpad, splitWires_eq]
  change LHC.runN ((n + c.ancillas) + Ac cp) (compileLogToffoliNG cp)
      (LHC.runN ((n + c.ancillas) + Ac cp) (compilePreNG (Ac cp) (splitAtFirstH c.gates).1)
        (LHC.envOf ((x.padZeros c.ancillas).padZeros (Ac cp)))) (OUTc cp) = true ↔ _
  rw [compilePreNG_run (Ac cp) hA2 (splitAtFirstH c.gates).1 (splitAtFirstH_pre_hCount c.gates)
    (x.padZeros c.ancillas)]
  have hbridge2 := LHC.envOf_bridge (W := (n + c.ancillas) + Ac cp) (compileLogToffoliNG cp) (s1.padZeros (Ac cp))
  have hstep2 : LHC.runN ((n + c.ancillas) + Ac cp) (compileLogToffoliNG cp)
      (LHC.envOf (s1.padZeros (Ac cp))) (OUTc cp) = evalClassical (compileLogToffoli cp) s1 := by
    rw [← hbridge2]
    unfold evalClassical compileLogToffoli LHC.envOf
    have hOut'' : OUTc cp < (n + c.ancillas) + Ac cp := hOut'
    change (if h : OUTc cp < (n + c.ancillas) + Ac cp then _ else false) = _
    rw [dite_pos' hOut'']
    rfl
  rw [hstep2, compileLogToffoli_correct cp s1]
  have hrun := runQuantum_eq_postCircuit c x
  dsimp only [cp, s1] at hrun ⊢
  rw [hrun]
  rfl

/-- **Polynomial size** of `compileSplitLogToffoli` on every polynomial-size `SplitLogToffoli`
    quantum family (arbitrary `poly(n)` pre-Hadamard Toffolis and arbitrary `poly(n)` Hadamards). -/
theorem compileSplitLogToffoli_size_poly (f : QuantumFamily)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hSplit : SplitLogToffoli f) :
    PolyBounded (fun n => (compileSplitLogToffoli (f n)).ancillas) ∧
    PolyBounded (fun n => (compileSplitLogToffoli (f n)).gates.length) := by
  have hn : PolyBounded (fun n => n) := ⟨1, 1, fun n => by simp⟩
  have hM : PolyBounded (fun n => n + (f n).ancillas) := PolyBounded.add hn hAnc
  have hPostLen : ∀ n, (postCircuit (f n)).gates.length ≤ (f n).gates.length := fun n => by
    have h := congrArg List.length (splitAtFirstH_append (f n).gates)
    rw [List.length_append] at h
    show (splitAtFirstH (f n).gates).2.length ≤ (f n).gates.length
    omega
  have hPreLen : ∀ n, (splitAtFirstH (f n).gates).1.length ≤ (f n).gates.length := fun n => by
    have h := congrArg List.length (splitAtFirstH_append (f n).gates)
    rw [List.length_append] at h
    omega
  have hV : PolyBounded (fun n => Vc (postCircuit (f n))) := by
    obtain ⟨c0, d0, hT⟩ := hSplit
    have hpow := PolyBounded.scale (4 ^ d0)
      (SparseHadamardAttack.constPow_log2_poly (4 ^ c0) (f := fun n => n) ⟨1, 1, fun n => by simp⟩)
    refine PolyBounded.mono (fun n => ?_) hpow
    rw [Vc_eq]
    have hTc : Tc (postCircuit (f n)) = postHToffoliCount (f n) := rfl
    rw [hTc]
    calc 4 ^ postHToffoliCount (f n)
        ≤ 4 ^ (c0 * Nat.log2 n + d0) := Nat.pow_le_pow_right (by decide) (hT n)
      _ = 4 ^ (c0 * Nat.log2 n) * 4 ^ d0 := Nat.pow_add 4 _ _
      _ = 4 ^ d0 * (4 ^ c0) ^ Nat.log2 n := by rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ 4 ^ d0 * (4 ^ c0) ^ (Nat.log2 n + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (Nat.le_succ _))
  have hT : PolyBounded (fun n => Tc (postCircuit (f n))) :=
    PolyBounded.mono (fun n => Nat.le_trans (toffoliCount_le_length _) (hPostLen n)) hGates
  have hN : PolyBounded (fun n => Nc (postCircuit (f n))) :=
    PolyBounded.add (PolyBounded.scale 2 hV) (PolyBounded.const 1)
  have hR : PolyBounded (fun n => Rc (postCircuit (f n))) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.scale 3 (by simpa [Mc, postCircuit] using hM)) hT)
      (PolyBounded.const 14)
  have hQ : PolyBounded (fun n => Qc (postCircuit (f n))) := PolyBounded.add hN hR
  have hA2 : PolyBounded (fun n => Ac (postCircuit (f n))) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.const 1)
      (PolyBounded.mul hV hQ)) hN) (PolyBounded.const 1)
  refine ⟨PolyBounded.add hAnc hA2, ?_⟩
  have hPostGates : PolyBounded (fun n => (compileLogToffoliNG (postCircuit (f n))).length) := by
    have hInner : PolyBounded (fun n =>
        60 * (postCircuit (f n)).gates.length + 2 * (n + (f n).ancillas) +
        4 * Mc (postCircuit (f n)) + 6 * Nc (postCircuit (f n)) + 17) :=
      PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.add
        (PolyBounded.scale 60 (PolyBounded.mono hPostLen hGates))
        (PolyBounded.scale 2 hM))
        (PolyBounded.scale 4 (by simpa [Mc, postCircuit] using hM)))
        (PolyBounded.scale 6 hN))
        (PolyBounded.const 17)
    have hBound : PolyBounded (fun n =>
        1 + Vc (postCircuit (f n)) *
          (60 * (postCircuit (f n)).gates.length + 2 * (n + (f n).ancillas) +
           4 * Mc (postCircuit (f n)) + 6 * Nc (postCircuit (f n)) + 17) +
        2 * Nc (postCircuit (f n))) :=
      PolyBounded.add (PolyBounded.add (PolyBounded.const 1) (PolyBounded.mul hV hInner))
        (PolyBounded.scale 2 hN)
    refine PolyBounded.mono (fun n => ?_) hBound
    unfold compileLogToffoliNG
    simp only [List.length_append]
    have h1 := LHC.length_flatMap_le (branchStepNG (postCircuit (f n)))
      (List.range (Vc (postCircuit (f n))))
      (60 * (postCircuit (f n)).gates.length + 2 * (n + (f n).ancillas) +
       4 * Mc (postCircuit (f n)) + 6 * Nc (postCircuit (f n)) + 17)
      (fun k => branchStepNG_length_le (postCircuit (f n)) k)
    have h2 : (LHC.outGates (XEc (postCircuit (f n))) (Nc (postCircuit (f n)))
        (OUTc (postCircuit (f n))) (goodPosT (Vc (postCircuit (f n))) (Tc (postCircuit (f n))))).length ≤
        2 * Nc (postCircuit (f n)) := by
      unfold LHC.outGates
      have := LHC.length_flatMap_le
        (fun i => if goodPosT (Vc (postCircuit (f n))) (Tc (postCircuit (f n))) i
                  then LHC.copyG (XEc (postCircuit (f n)) + i) (OUTc (postCircuit (f n))) else [])
        (List.range (Nc (postCircuit (f n)))) 2 (fun i => by split <;> simp [LHC.copyG])
      simp only [List.length_range] at this; omega
    simp only [List.length_range, LHC.notG, List.length_cons, List.length_nil] at h1 ⊢
    omega
  refine PolyBounded.mono (fun n => ?_) (PolyBounded.add (PolyBounded.scale 2 hGates) hPostGates)
  refine Nat.le_trans (LHC.length_filterMap_le _ _) ?_
  unfold compileSplitLogToffoliNG
  rw [List.length_append]
  have hp := compilePreNG_length_le (Ac (postCircuit (f n))) (splitAtFirstH (f n).gates).1
  have hpl := hPreLen n
  omega

/-! ## 3. Strict Separation Witness: Outside Both `LogHadamard` and `LogToffoli`, Inside `SplitLogToffoli` -/

/-- Prefix of `k` Toffoli gates on wires `(a, b, t)`. -/
def repeatToffoli {m : Nat} (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) : Nat → List (QGate m)
  | 0 => []
  | k + 1 => .toffoli a b t ha hb :: repeatToffoli a b t ha hb k

/-- Suffix of `k` Hadamard gates on wire `t`. -/
def repeatH {m : Nat} (t : Fin m) : Nat → List (QGate m)
  | 0 => []
  | k + 1 => .h t :: repeatH t k

theorem repeatToffoli_toffoliCount {m : Nat} (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) :
    ∀ k, toffoliCount (repeatToffoli a b t ha hb k) = k
  | 0 => rfl
  | k + 1 => by simp [repeatToffoli, toffoliCount, repeatToffoli_toffoliCount a b t ha hb k]

theorem repeatToffoli_hCount {m : Nat} (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) :
    ∀ k, hCount (repeatToffoli a b t ha hb k) = 0
  | 0 => rfl
  | k + 1 => by simp [repeatToffoli, hCount, repeatToffoli_hCount a b t ha hb k]

theorem repeatH_hCount {m : Nat} (t : Fin m) : ∀ k, hCount (repeatH t k) = k
  | 0 => rfl
  | k + 1 => by simp [repeatH, hCount, repeatH_hCount t k]

theorem repeatH_toffoliCount {m : Nat} (t : Fin m) : ∀ k, toffoliCount (repeatH t k) = 0
  | 0 => rfl
  | k + 1 => by simp [repeatH, toffoliCount, repeatH_toffoliCount t k]

/-- Explicit quantum circuit family with `n` Toffoli gates AND `n` Hadamard gates,
    yet `postHToffoliCount = 0`. -/
def splitWitnessFamily : QuantumFamily := fun n =>
  let a : Fin (n + 3) := ⟨0, by omega⟩
  let b : Fin (n + 3) := ⟨1, by omega⟩
  let t : Fin (n + 3) := ⟨2, by omega⟩
  { ancillas := 3
    gates := repeatToffoli a b t (Fin.ne_of_val_ne (by dsimp [a, t]; decide)) (Fin.ne_of_val_ne (by dsimp [b, t]; decide)) n ++
      repeatH t n
    output := t }

theorem splitWitnessFamily_counts (n : Nat) :
    toffoliCount (splitWitnessFamily n).gates = n ∧
    hCount (splitWitnessFamily n).gates = n ∧
    postHToffoliCount (splitWitnessFamily n) = 0 := by
  unfold splitWitnessFamily postHToffoliCount
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [toffoliCount_append, repeatToffoli_toffoliCount, repeatH_toffoliCount]; omega
  · rw [hCount_append', repeatToffoli_hCount, repeatH_hCount]; omega
  · have h := splitAtFirstH_post_toffoli_min
      (repeatToffoli (⟨0, by omega⟩ : Fin (n + 3)) ⟨1, by omega⟩ ⟨2, by omega⟩
        (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp)) n)
      (repeatH (⟨2, by omega⟩ : Fin (n + 3)) n)
      (repeatToffoli_hCount _ _ _ _ _ n)
    rw [repeatH_toffoliCount] at h
    exact Nat.eq_zero_of_le_zero h

private theorem linear_beats_log2 (c d : Nat) : ∃ n : Nat, c * Nat.log2 n + d < n := by
  let s := c + d + 4
  refine ⟨2 ^ s, ?_⟩
  have hlog : Nat.log2 (2 ^ s) = s := by
    induction s with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_comm, Nat.log2_def]
      have hge : 2 ≤ 2 * 2 ^ k := by have := Nat.two_pow_pos k; omega
      rw [ite_pos' hge, Nat.mul_div_right _ (by decide : 0 < 2), ih]
  rw [hlog]
  have hquad : ∀ k, k * (k + 3) < 2 ^ (k + 3) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      match k with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | k + 3 =>
        have h1 : (k + 3 + 1) * (k + 3 + 1 + 3) ≤ 2 * ((k + 3) * (k + 3 + 3)) := by grind
        have h2 : 2 ^ (k + 3 + 1 + 3) = 2 * 2 ^ (k + 3 + 3) := by
          rw [show k + 3 + 1 + 3 = (k + 3 + 3) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
  have hq := hquad (c + d + 1)
  have hs : s = (c + d + 1) + 3 := by dsimp [s]
  rw [hs]
  have hlin : c * ((c + d + 1) + 3) + d ≤ (c + d + 1) * ((c + d + 1) + 3) := by grind
  omega

/-- **Strict separation**: `splitWitnessFamily` is outside `LogHadamard`, outside `LogToffoli`,
    yet inside `SplitLogToffoli`. -/
theorem splitWitnessFamily_strict_separation :
    ¬ LogHadamard splitWitnessFamily ∧
    ¬ LogToffoli splitWitnessFamily ∧
    SplitLogToffoli splitWitnessFamily := by
  refine ⟨?_, ?_, ⟨0, 0, fun n => by rw [(splitWitnessFamily_counts n).2.2]; omega⟩⟩
  · rintro ⟨c, d, hcd⟩
    obtain ⟨n, hn⟩ := linear_beats_log2 c d
    have h1 := hcd n
    rw [(splitWitnessFamily_counts n).2.1] at h1
    omega
  · rintro ⟨c, d, hcd⟩
    obtain ⟨n, hn⟩ := linear_beats_log2 c d
    have h1 := hcd n
    rw [(splitWitnessFamily_counts n).1] at h1
    omega

/-! ## 4. Joint `(H, Toffoli)` Sound Reduction Compiler `reduceHT` -/

/-- A zero-wire mask `z : Fin m → Bool` is valid for quantum state `st` if every computational
    basis state with nonzero amplitude has `false` on all masked wires. -/
def ZeroMaskValid {m : Nat} (z : Fin m → Bool) (st : QState m) : Prop :=
  ∀ i : Fin m, z i = true → ∀ bs : Bits m, st.amp bs ≠ 0 → bs.get i = false

def clearMask {m : Nat} (z : Fin m → Bool) (t : Fin m) : Fin m → Bool :=
  fun i => if i = t then false else z i

/-- Dead-ancilla `|0⟩`-control elimination pass: removes any `CNOT` or `Toffoli` with a
    provably-`0` control wire, updating the zero-wire mask on every surviving gate target. -/
def elimZeroCtrl {m : Nat} (z : Fin m → Bool) : List (QGate m) → List (QGate m)
  | [] => []
  | .x t :: gs => .x t :: elimZeroCtrl (clearMask z t) gs
  | .h t :: gs => .h t :: elimZeroCtrl (clearMask z t) gs
  | .cnot c t h :: gs =>
    if z c then elimZeroCtrl z gs
    else .cnot c t h :: elimZeroCtrl (clearMask z t) gs
  | .toffoli c1 c2 t h1 h2 :: gs =>
    if z c1 || z c2 then elimZeroCtrl z gs
    else .toffoli c1 c2 t h1 h2 :: elimZeroCtrl (clearMask z t) gs

theorem elimZeroCtrl_length_le {m : Nat} (z : Fin m → Bool) (gs : List (QGate m)) :
    (elimZeroCtrl z gs).length ≤ gs.length := by
  induction gs generalizing z with
  | nil => simp [elimZeroCtrl]
  | cons g rest ih =>
    cases g with
    | x t => simp [elimZeroCtrl]; exact ih (clearMask z t)
    | h t => simp [elimZeroCtrl]; exact ih (clearMask z t)
    | cnot c t h =>
      unfold elimZeroCtrl
      split
      · have := ih z; simp; omega
      · have := ih (clearMask z t); simp; omega
    | toffoli c1 c2 t h1 h2 =>
      unfold elimZeroCtrl
      split
      · have := ih z; simp; omega
      · have := ih (clearMask z t); simp; omega

theorem applyQGate_cnot_zeroCtrl {m : Nat} {z : Fin m → Bool} {st : QState m}
    (hz : ZeroMaskValid z st) (c t : Fin m) (h : c ≠ t) (hc : z c = true) :
    applyQGate (.cnot c t h) st = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate]
    congr 1
    funext bs
    by_cases hbc : bs.get c = true
    · simp only [hbc, ↓reduceIte]
      have h1 : amp (bs.flip t) = 0 := by
        apply Classical.byContradiction
        intro hne
        have hget := hz c hc (bs.flip t) hne
        rw [LHC.Bits.get_flip, ite_neg' h, hbc] at hget
        cases hget
      have h2 : amp bs = 0 := by
        apply Classical.byContradiction
        intro hne
        have hget := hz c hc bs hne
        rw [hbc] at hget
        cases hget
      rw [h1, h2]
    · simp [hbc]

theorem applyQGate_toffoli_zeroCtrl {m : Nat} {z : Fin m → Bool} {st : QState m}
    (hz : ZeroMaskValid z st) (c1 c2 t : Fin m) (h1 : c1 ≠ t) (h2 : c2 ≠ t)
    (hc : (z c1 || z c2) = true) :
    applyQGate (.toffoli c1 c2 t h1 h2) st = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate]
    congr 1
    funext bs
    by_cases hbc : (bs.get c1 && bs.get c2) = true
    · simp only [hbc, ↓reduceIte]
      rw [Bool.and_eq_true] at hbc
      rw [Bool.or_eq_true] at hc
      have hzero : ∀ u : Bits m, u.get c1 = true → u.get c2 = true → amp u = 0 := by
        intro u hu1 hu2
        apply Classical.byContradiction
        intro hne
        rcases hc with hc1 | hc2
        · have := hz c1 hc1 u hne; rw [hu1] at this; cases this
        · have := hz c2 hc2 u hne; rw [hu2] at this; cases this
      have ha1 : amp (bs.flip t) = 0 :=
        hzero (bs.flip t) (by rw [LHC.Bits.get_flip, ite_neg' h1, hbc.1])
          (by rw [LHC.Bits.get_flip, ite_neg' h2, hbc.2])
      have ha2 : amp bs = 0 := hzero bs hbc.1 hbc.2
      rw [ha1, ha2]
    · simp [hbc]

theorem zeroMaskValid_clear {m : Nat} {z : Fin m → Bool} {st : QState m}
    (hz : ZeroMaskValid z st) (g : QGate m) (t : Fin m)
    (hgt : g = .x t ∨ g = .h t ∨ (∃ c h, g = .cnot c t h) ∨ (∃ c1 c2 h1 h2, g = .toffoli c1 c2 t h1 h2)) :
    ZeroMaskValid (clearMask z t) (applyQGate g st) := by
  intro i hi bs hne
  unfold clearMask at hi
  by_cases hit : i = t
  · rw [ite_pos' hit] at hi; cases hi
  · rw [ite_neg' hit] at hi
    rcases hgt with rfl | rfl | ⟨c, h, rfl⟩ | ⟨c1, c2, h1, h2, rfl⟩
    · simp only [applyQGate] at hne
      have := hz i hi (bs.flip t) hne
      rwa [LHC.Bits.get_flip, ite_neg' hit] at this
    · simp only [applyQGate] at hne
      by_cases h0 : st.amp (bs.set t false) ≠ 0
      · have := hz i hi (bs.set t false) h0
        rwa [Bits.get_set_ne _ (fun e => hit e.symm)] at this
      · have h0' : st.amp (bs.set t false) = 0 := Classical.not_not.mp h0
        have h1 : st.amp (bs.set t true) ≠ 0 := by
          intro h1'; apply hne; cases bs.get t <;> simp [h0', h1']
        have := hz i hi (bs.set t true) h1
        rwa [Bits.get_set_ne _ (fun e => hit e.symm)] at this
    · simp only [applyQGate] at hne
      split at hne
      · have := hz i hi (bs.flip t) hne
        rwa [LHC.Bits.get_flip, ite_neg' hit] at this
      · exact hz i hi bs hne
    · simp only [applyQGate] at hne
      split at hne
      · have := hz i hi (bs.flip t) hne
        rwa [LHC.Bits.get_flip, ite_neg' hit] at this
      · exact hz i hi bs hne

theorem evalQGates_elimZeroCtrl {m : Nat} (z : Fin m → Bool) (gs : List (QGate m))
    (st : QState m) (hz : ZeroMaskValid z st) :
    evalQGates (elimZeroCtrl z gs) st = evalQGates gs st := by
  induction gs generalizing z st with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | x t =>
      simp only [elimZeroCtrl, evalQGates, List.foldl_cons] at ih ⊢
      exact ih (clearMask z t) (applyQGate (.x t) st) (zeroMaskValid_clear hz (.x t) t (Or.inl rfl))
    | h t =>
      simp only [elimZeroCtrl, evalQGates, List.foldl_cons] at ih ⊢
      exact ih (clearMask z t) (applyQGate (.h t) st)
        (zeroMaskValid_clear hz (.h t) t (Or.inr (Or.inl rfl)))
    | cnot c t h =>
      unfold elimZeroCtrl
      by_cases hc : z c = true
      · simp only [hc, ↓reduceIte, evalQGates, List.foldl_cons]
        rw [applyQGate_cnot_zeroCtrl hz c t h hc]
        exact ih z st hz
      · simp only [hc, evalQGates, List.foldl_cons]
        exact ih (clearMask z t) (applyQGate (.cnot c t h) st)
          (zeroMaskValid_clear hz (.cnot c t h) t (Or.inr (Or.inr (Or.inl ⟨c, h, rfl⟩))))
    | toffoli c1 c2 t h1 h2 =>
      unfold elimZeroCtrl
      by_cases hc : (z c1 || z c2) = true
      · simp only [hc, ↓reduceIte, evalQGates, List.foldl_cons]
        rw [applyQGate_toffoli_zeroCtrl hz c1 c2 t h1 h2 hc]
        exact ih z st hz
      · simp only [hc, evalQGates, List.foldl_cons]
        exact ih (clearMask z t) (applyQGate (.toffoli c1 c2 t h1 h2) st)
          (zeroMaskValid_clear hz (.toffoli c1 c2 t h1 h2) t
            (Or.inr (Or.inr (Or.inr ⟨c1, c2, h1, h2, rfl⟩))))

/-- Initial zero-wire mask for `x.padZeros anc`: wires `0 .. anc - 1` are provably `false`. -/
def initZeroMask (n anc : Nat) : Fin (n + anc) → Bool :=
  fun i => decide (i.val < anc)

theorem zeroMaskValid_init {n : Nat} (x : Bits n) (anc : Nat) :
    ZeroMaskValid (initZeroMask n anc) (basisState (x.padZeros anc)) := by
  intro i hi bs hne
  unfold initZeroMask at hi
  rw [decide_eq_true_eq] at hi
  unfold basisState at hne
  have heq : bs = x.padZeros anc := by
    apply Classical.byContradiction
    intro hneq; apply hne; simp [hneq]
  subst heq
  rw [LHC.Bits.get_padZeros x anc i.val i.isLt]
  exact dite_pos' hi

/-- Adjacent self-inverse equality test for `X`, `CNOT`, and `Toffoli` gates. -/
def sameQGate {m : Nat} : QGate m → QGate m → Bool
  | .x t1, .x t2 => decide (t1 = t2)
  | .cnot c1 t1 _, .cnot c2 t2 _ => decide (c1 = c2 ∧ t1 = t2)
  | .toffoli a1 b1 t1 _ _, .toffoli a2 b2 t2 _ _ => decide (a1 = a2 ∧ b1 = b2 ∧ t1 = t2)
  | _, _ => false

theorem applyQGate_selfInv {m : Nat} (g1 g2 : QGate m) (h : sameQGate g1 g2 = true) (st : QState m) :
    applyQGate g2 (applyQGate g1 st) = st := by
  cases g1 with
  | x t1 =>
    cases g2 with
    | x t2 =>
      simp only [sameQGate, decide_eq_true_eq] at h; subst h
      cases st; simp only [applyQGate]; congr 1; funext bs; rw [Bits.flip_flip]
    | _ => simp [sameQGate] at h
  | cnot c1 t1 hc1 =>
    cases g2 with
    | cnot c2 t2 hc2 =>
      simp only [sameQGate, decide_eq_true_eq] at h; obtain ⟨rfl, rfl⟩ := h
      cases st; simp only [applyQGate]; congr 1; funext bs
      by_cases hc : bs.get c1 = true
      · simp only [hc, ↓reduceIte]
        have hc' : (bs.flip t1).get c1 = true := by rw [LHC.Bits.get_flip, ite_neg' hc1, hc]
        simp [hc', Bits.flip_flip]
      · simp [hc]
    | _ => simp [sameQGate] at h
  | toffoli a1 b1 t1 ha1 hb1 =>
    cases g2 with
    | toffoli a2 b2 t2 ha2 hb2 =>
      simp only [sameQGate, decide_eq_true_eq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      cases st; simp only [applyQGate]; congr 1; funext bs
      by_cases hc : (bs.get a1 && bs.get b1) = true
      · simp only [hc, ↓reduceIte]
        rw [Bool.and_eq_true] at hc
        have h1 : (bs.flip t1).get a1 = true := by rw [LHC.Bits.get_flip, ite_neg' ha1, hc.1]
        have h2 : (bs.flip t1).get b1 = true := by rw [LHC.Bits.get_flip, ite_neg' hb1, hc.2]
        simp [h1, h2, Bits.flip_flip]
      · simp [hc]
    | _ => simp [sameQGate] at h
  | h t1 => simp [sameQGate] at h

def cancelAdjTAux {m : Nat} : List (QGate m) → List (QGate m) → List (QGate m)
  | acc, [] => acc.reverse
  | [], g :: gs => cancelAdjTAux [g] gs
  | a :: acc, g :: gs =>
    if sameQGate a g then cancelAdjTAux acc gs
    else cancelAdjTAux (g :: a :: acc) gs

def cancelAdjT {m : Nat} (gs : List (QGate m)) : List (QGate m) :=
  cancelAdjTAux [] gs

theorem cancelAdjTAux_length_le {m : Nat} (acc gs : List (QGate m)) :
    (cancelAdjTAux acc gs).length ≤ acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [cancelAdjTAux]
  | cons g rest ih =>
    cases acc with
    | nil =>
      simp only [cancelAdjTAux]
      have := ih [g]; simp at this ⊢; omega
    | cons a acc' =>
      unfold cancelAdjTAux
      split
      · have := ih acc'; simp at this ⊢; omega
      · have := ih (g :: a :: acc'); simp at this ⊢; omega

theorem evalQGates_cancelAdjTAux {m : Nat} (acc gs : List (QGate m)) (st : QState m) :
    evalQGates (cancelAdjTAux acc gs) st = evalQGates (acc.reverse ++ gs) st := by
  induction gs generalizing acc with
  | nil => simp [cancelAdjTAux]
  | cons g rest ih =>
    cases acc with
    | nil =>
      simp only [cancelAdjTAux, ih [g], List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
    | cons a acc' =>
      unfold cancelAdjTAux
      split
      · rename_i hsame
        rw [ih acc']
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append, evalQGates,
          List.foldl_append, List.foldl_cons]
        rw [applyQGate_selfInv a g hsame]
      · rw [ih (g :: a :: acc')]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        rfl

theorem evalQGates_cancelAdjT {m : Nat} (gs : List (QGate m)) (st : QState m) :
    evalQGates (cancelAdjT gs) st = evalQGates gs st := by
  simpa [cancelAdjT] using evalQGates_cancelAdjTAux [] gs st

/-- Joint `(H, Toffoli)` reduction compiler: dead-ancilla `|0⟩`-control elimination,
    adjacent self-inverse `X`/`CNOT`/`Toffoli` cancellation, followed by `reduceH`. -/
def reduceHT {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  reduceH
    { ancillas := c.ancillas
      gates := cancelAdjT (elimZeroCtrl (initZeroMask n c.ancillas) c.gates)
      output := c.output }

theorem reduceHT_gates_le {n : Nat} (c : QuantumCircuit n) :
    (reduceHT c).gates.length ≤ c.gates.length := by
  unfold reduceHT
  refine Nat.le_trans (reduceH_gates_le _) ?_
  have h1 := cancelAdjTAux_length_le [] (elimZeroCtrl (initZeroMask n c.ancillas) c.gates)
  have h2 := elimZeroCtrl_length_le (initZeroMask n c.ancillas) c.gates
  simp only [List.length_nil, Nat.zero_add] at h1
  exact Nat.le_trans h1 h2

/-- **PROVED.** `reduceHT` preserves exact acceptance and rejection on every input. -/
theorem reduceHT_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (reduceHT c) x) (reduceHT c).output ↔ accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (reduceHT c) x) (reduceHT c).output ↔ rejects (runQuantum c x) c.output) := by
  let c1 : QuantumCircuit n :=
    { ancillas := c.ancillas
      gates := cancelAdjT (elimZeroCtrl (initZeroMask n c.ancillas) c.gates)
      output := c.output }
  have h1 : runQuantum c1 x = runQuantum c x := by
    unfold runQuantum c1
    dsimp only
    rw [evalQGates_cancelAdjT, evalQGates_elimZeroCtrl _ _ _ (zeroMaskValid_init x c.ancillas)]
  have h2 := reduceH_accepts_iff c1 x
  change (accepts (runQuantum (reduceH c1) x) c1.output ↔ _) ∧
         (rejects (runQuantum (reduceH c1) x) c1.output ↔ _)
  rw [h1] at h2
  exact h2

/-- **PROVED.** `reduceHT` preserves language decision for every quantum circuit family. -/
theorem reduceHT_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => reduceHT (f n)) L := by
  intro x
  have h := reduceHT_accepts_iff (f x.length) (Bits.ofList x)
  exact ⟨fun hl => h.1.mpr ((hD x).1 hl), fun hn => h.2.mpr ((hD x).2 hn)⟩

/-- Explicit gadget with a `|0⟩`-ancilla-controlled Toffoli sandwiched between two Hadamards:
    `[H 1, Toffoli(0, 1, 2), H 1]` on 1 input + 2 ancillas (wires `0, 1` are ancillas, wire `2` is input/output). -/
def zeroCtrlToffoliGadget : QuantumCircuit 1 where
  ancillas := 2
  gates :=
    [ .h ⟨2, by omega⟩
    , .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide)
    , .h ⟨2, by omega⟩ ]
  output := ⟨2, by omega⟩

/-- **Strict separation of `reduceHT` over `reduceH`**: `reduceH` is stuck with 1 Toffoli
    and 2 Hadamards on `zeroCtrlToffoliGadget`, whereas `reduceHT` eliminates the dead-ancilla
    Toffoli and then cancels both Hadamards to `0` Toffolis and `0` Hadamards. -/
theorem reduceHT_strictly_beats_reduceH :
    toffoliCount (reduceH zeroCtrlToffoliGadget).gates = 1 ∧
    hCount (reduceH zeroCtrlToffoliGadget).gates = 2 ∧
    toffoliCount (reduceHT zeroCtrlToffoliGadget).gates = 0 ∧
    hCount (reduceHT zeroCtrlToffoliGadget).gates = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [reduceHT, reduceH, reduceHGates, zeroCtrlToffoliGadget, elimZeroCtrl,
      initZeroMask, clearMask, cancelAdjT, cancelAdjTAux, sameQGate,
      elimHCNOTH, slideCancelHOut, stripTrailing, dropLeadingNe, splitFirstTouching,
      touchesGate, QGate.target, toffoliCount, hCount]

/-! ## 5. Pure Classical Circuit Family for `innerProdLang` (for Refuting `LogToffoliConjecture`) -/

/-- Classical NAND-XOR gate list computing `innerProdList` into wire `1` (using wire `0` as
    the constant-`false` ancilla) for input length `n`:
    for `j = 0 .. n / 2 - 1`, XOR `x_{2j} && x_{2j+1}` into wire `1`. -/
def innerProdNG (n : Nat) : List LHC.NG :=
  (List.range (n / 2)).flatMap (fun j => LHC.andG (2 + 2 * j) (2 + 2 * j + 1) 1)

/-- Explicit 2-ancilla classical circuit deciding `innerProdLang` on inputs of length `n`. -/
def innerProdCircuit (n : Nat) : ClassicalCircuit n where
  ancillas := 2
  gates := (innerProdNG n).filterMap (LHC.NG.toCG (n + 2))
  output := ⟨1, by omega⟩

theorem innerProdNG_run (n : Nat) (x : Bits n) :
    ∀ k, 2 * k ≤ n →
      LHC.runN (n + 2) ((List.range k).flatMap (fun j => LHC.andG (2 + 2 * j) (2 + 2 * j + 1) 1))
        (LHC.envOf (x.padZeros 2)) =
      fun i =>
        if i = 1 then
          (List.range k).foldl (fun acc j =>
            if h : 2 * j + 1 < n then
              acc ^^ (x.get ⟨2 * j, by omega⟩ && x.get ⟨2 * j + 1, h⟩)
            else acc) false
        else LHC.envOf (x.padZeros 2) i := by
  intro k
  induction k with
  | zero =>
    intro _
    funext i
    simp only [List.range_zero, List.flatMap_nil, LHC.runN_nil, List.foldl_nil]
    by_cases h1 : i = 1
    · subst h1
      rw [ite_pos' rfl, envOf_padZeros_shift, dite_neg' (by omega)]
    · rw [ite_neg' h1]
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.flatMap_append, LHC.runN_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    have hlt : 2 * k + 1 < n := by omega
    have hz : (fun i => if i = 1 then
        (List.range k).foldl (fun acc j =>
          if h : 2 * j + 1 < n then
            acc ^^ (x.get ⟨2 * j, by omega⟩ && x.get ⟨2 * j + 1, h⟩)
          else acc) false
      else LHC.envOf (x.padZeros 2) i) 0 = false := by
      dsimp only
      rw [ite_neg' (by decide : (0 : Nat) ≠ 1), envOf_padZeros_shift]
      exact dite_neg' (by omega)
    funext i
    rw [LHC.andG_run _ hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    by_cases h1 : i = 1
    · subst h1
      rw [ite_pos' rfl, ite_pos' rfl, ite_pos' rfl, dite_pos' hlt,
        ite_neg' (by omega : 2 + 2 * k ≠ 1), ite_neg' (by omega : 2 + 2 * k + 1 ≠ 1),
        envOf_padZeros_shift, envOf_padZeros_shift]
      have hy1 : 2 ≤ 2 + 2 * k ∧ 2 + 2 * k < n + 2 := by omega
      have hy2 : 2 ≤ 2 + 2 * k + 1 ∧ 2 + 2 * k + 1 < n + 2 := by omega
      rw [dite_pos' hy1, dite_pos' hy2]
      have hf1 : (⟨2 + 2 * k - 2, by omega⟩ : Fin n) = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
      have hf2 : (⟨2 + 2 * k + 1 - 2, by omega⟩ : Fin n) = ⟨2 * k + 1, hlt⟩ := Fin.ext (by dsimp; omega)
      rw [hf1, hf2]
    · rw [ite_neg' h1, ite_neg' h1, ite_neg' h1]

private theorem innerProdList_eq_fold (xs : List Bool) :
    ∀ (off k : Nat) (acc : Bool), off + 2 * k ≤ xs.length →
      ((List.range k).foldl (fun a j =>
        if h : off + 2 * j + 1 < xs.length then
          a ^^ (xs[off + 2 * j]'(by omega) && xs[off + 2 * j + 1]'h)
        else a) acc) =
      (acc ^^ innerProdList ((xs.drop off).take (2 * k))) := by
  intro off k
  induction k generalizing off with
  | zero => intro acc _; simp [innerProdList]
  | succ k ih =>
    intro acc hlen
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    have h0 : off + 2 * 0 + 1 < xs.length := by omega
    rw [dite_pos' h0]
    have h0' : off + 1 < xs.length := by omega
    have hshift :
        (List.range k).foldl (fun a j =>
          if h : off + 2 * (j + 1) + 1 < xs.length then
            a ^^ (xs[off + 2 * (j + 1)]'(by omega) && xs[off + 2 * (j + 1) + 1]'h)
          else a) (acc ^^ (xs[off + 2 * 0]'(by omega) && xs[off + 2 * 0 + 1]'h0)) =
        (List.range k).foldl (fun a j =>
          if h : (off + 2) + 2 * j + 1 < xs.length then
            a ^^ (xs[(off + 2) + 2 * j]'(by omega) && xs[(off + 2) + 2 * j + 1]'h)
          else a) (acc ^^ (xs[off]'(by omega) && xs[off + 1]'h0')) := by
      congr 1
      · funext a j
        have e1 : off + 2 * (j + 1) + 1 = (off + 2) + 2 * j + 1 := by omega
        have e2 : off + 2 * (j + 1) = (off + 2) + 2 * j := by omega
        by_cases hj : off + 2 * (j + 1) + 1 < xs.length
        · have hj' : (off + 2) + 2 * j + 1 < xs.length := by omega
          rw [dite_pos' hj, dite_pos' hj']
          congr 2 <;> congr 1
        · have hj' : ¬ ((off + 2) + 2 * j + 1 < xs.length) := by omega
          rw [dite_neg' hj, dite_neg' hj']
    rw [hshift, ih (off + 2) _ (by omega)]
    have hdrop : (xs.drop off).take (2 * (k + 1)) =
        xs[off]'(by omega) :: xs[off + 1]'h0' :: (xs.drop (off + 2)).take (2 * k) := by
      rw [List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (by omega : off + 1 < xs.length)]
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2, List.take_succ_cons, List.take_succ_cons]
    rw [hdrop, innerProdList]
    cases acc <;> cases xs[off] <;> cases xs[off + 1] <;>
      cases innerProdList ((xs.drop (off + 2)).take (2 * k)) <;> rfl

private theorem get_ofList (xs : List Bool) (i : Fin xs.length) :
    (Bits.ofList xs).get i = xs[i.val]'i.isLt := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons b rest ih =>
    cases i with
    | mk idx h =>
      cases idx with
      | zero => rfl
      | succ k => exact ih ⟨k, Nat.lt_of_succ_lt_succ h⟩

private theorem innerProdList_take_even (xs : List Bool) :
    innerProdList (xs.take (2 * (xs.length / 2))) = innerProdList xs := by
  match xs with
  | [] => rfl
  | [a] => simp [innerProdList]
  | a :: b :: rest =>
    have hlen : 2 * ((a :: b :: rest).length / 2) = 2 * (rest.length / 2) + 2 := by
      simp; omega
    rw [hlen]
    simp only [List.take_succ_cons, innerProdList]
    rw [innerProdList_take_even rest]

/-- **PROVED.** `innerProdCircuit` decides `innerProdLang` on every bitstring. -/
theorem innerProdCircuit_decides : DecidesClassical innerProdCircuit innerProdLang := by
  intro xs
  unfold innerProdLang
  have h1 : evalClassical (innerProdCircuit xs.length) (Bits.ofList xs) =
      LHC.runN (xs.length + 2) (innerProdNG xs.length) (LHC.envOf ((Bits.ofList xs).padZeros 2)) 1 := by
    have hb := LHC.envOf_bridge (W := xs.length + 2) (innerProdNG xs.length) ((Bits.ofList xs).padZeros 2)
    unfold evalClassical innerProdCircuit
    have h1lt : (1 : Nat) < xs.length + 2 := by omega
    change (evalClassicalGates _ _).get ⟨1, h1lt⟩ = _
    have he : LHC.envOf (evalClassicalGates ((innerProdNG xs.length).filterMap (LHC.NG.toCG (xs.length + 2)))
        ((Bits.ofList xs).padZeros 2)) 1 =
        (evalClassicalGates ((innerProdNG xs.length).filterMap (LHC.NG.toCG (xs.length + 2)))
        ((Bits.ofList xs).padZeros 2)).get ⟨1, h1lt⟩ := by
      unfold LHC.envOf; rw [dite_pos' h1lt]
    rw [← he, hb]
  rw [h1, innerProdNG, innerProdNG_run xs.length (Bits.ofList xs) (xs.length / 2) (by omega)]
  dsimp only
  rw [ite_pos' rfl]
  have heq :
      (List.range (xs.length / 2)).foldl (fun acc j =>
        if h : 2 * j + 1 < xs.length then
          acc ^^ ((Bits.ofList xs).get ⟨2 * j, by omega⟩ && (Bits.ofList xs).get ⟨2 * j + 1, h⟩)
        else acc) false =
      (List.range (xs.length / 2)).foldl (fun a j =>
        if h : 0 + 2 * j + 1 < xs.length then
          a ^^ (xs[0 + 2 * j]'(by omega) && xs[0 + 2 * j + 1]'h)
        else a) false := by
    congr 1; funext a j
    simp only [Nat.zero_add]
    split
    · rw [get_ofList, get_ofList]
    · rfl
  rw [heq, innerProdList_eq_fold xs 0 (xs.length / 2) false (by omega)]
  simp only [List.drop_zero, Bool.false_xor, innerProdList_take_even]

theorem innerProdCircuit_size_poly :
    PolyBounded (fun n => (innerProdCircuit n).ancillas) ∧
    PolyBounded (fun n => (innerProdCircuit n).gates.length) := by
  refine ⟨PolyBounded.const 2, ?_⟩
  refine PolyBounded.mono (fun n => ?_) ⟨2, 1, fun n => by show n ≤ 2 * (n + 1) ^ 1; simp; omega⟩
  refine Nat.le_trans (LHC.length_filterMap_le _ _) ?_
  unfold innerProdNG
  have h := LHC.length_flatMap_le (fun j => LHC.andG (2 + 2 * j) (2 + 2 * j + 1) 1)
    (List.range (n / 2)) 2 (fun _ => by simp [LHC.andG])
  simp only [List.length_range] at h
  omega

end InterferenceAttack
end PvsBQP
