import Stage3Clean

/-!
# A concrete witness: the clean-ancilla spec is satisfiable where the old one is not

For `N = 21`, `a = 11` (a good base, `ord 11 21 = 6`, `11³ ≡ 8 ≢ -1 (mod 21)`), `w = 5` data
wires and `k = 6` workspace ancillas, `circ21_1`, `circ21_2`, `circ21_4` are explicit
`X`/`CNOT`/`Toffoli` lists (67, 75, 75 gates on 12 wires) and

  `ctrlU21 j := circ21_(2^j mod 6)`

satisfies `ModMulCleanSpec 21 11 5 6 j (ctrlU21 j)` for EVERY `j` (`cleanWitness21`, checked
bit-by-bit by `decide` on the 12 orbit inputs per circuit).  For the SAME instance the old
ancilla-free hypothesis `ImplementsCtrl (ctrlU j) (mulInvPerm 21 11 0 5)` asks for an odd
permutation (see `Stage4Interface.lean`), which `X`/`CNOT`/`Toffoli` on `≥ 4` wires cannot give.
So `stage3_single_run_clean` / `stage3_amplified_clean` have a satisfiable hypothesis here and
are instantiated at this instance (`stage3_single_run_21`, `stage3_amplified_21`).

Construction (generator `scratch/gen21.py`, not part of the build; the Lean check is
self-contained): ancilla wire `1` is a Toffoli scratch bit, wires `2..6` a 5-bit register `A`,
wires `7..11` the data.  Phase 1: `A ⊕= c·π(data)` (π = multiply by `11^s`, multi-controls only
need to separate the 6 orbit values); phase 2: `data ⊕= c·[A = π y]·y`, clearing the data;
phase 3: controlled swap `data ↔ A`.  All ancillas return to `0` on the orbit inputs.

The circuits are `H`-free: `ImplementsCtrl`-type exact specs FORCE `H`-freeness
(`implementsCtrl_hfree`, the model counts Hadamards), so no exact controlled-`U` circuit in this
model can contain `H`; the parity obstruction is avoided by the ORBIT RESTRICTION (nothing is
required off the orbit, so the global permutation may be odd or even), not by `H` gates.
-/

namespace PvsBQP
namespace Stage4

open RealEnc Kitaev Lean.Grind Analytic

/-- Generated (scratch/gen21.py): clean-ancilla controlled `×11^1` on the orbit of `1` mod 21. -/
def circ21_1 : List (QGate (5 + 6 + 1)) := [
    .x 8,
    .toffoli 7 8 1 (by decide) (by decide),
    .toffoli 0 1 2 (by decide) (by decide),
    .toffoli 7 8 1 (by decide) (by decide),
    .x 8,
    .x 8,
    .toffoli 7 8 1 (by decide) (by decide),
    .toffoli 0 1 3 (by decide) (by decide),
    .toffoli 7 8 1 (by decide) (by decide),
    .x 8,
    .x 8,
    .toffoli 7 8 1 (by decide) (by decide),
    .toffoli 0 1 5 (by decide) (by decide),
    .toffoli 7 8 1 (by decide) (by decide),
    .x 8,
    .toffoli 7 8 1 (by decide) (by decide),
    .toffoli 0 1 6 (by decide) (by decide),
    .toffoli 7 8 1 (by decide) (by decide),
    .toffoli 0 11 5 (by decide) (by decide),
    .x 7,
    .toffoli 10 7 1 (by decide) (by decide),
    .toffoli 0 1 4 (by decide) (by decide),
    .toffoli 10 7 1 (by decide) (by decide),
    .x 7,
    .toffoli 0 9 3 (by decide) (by decide),
    .x 7,
    .toffoli 8 7 1 (by decide) (by decide),
    .toffoli 0 1 2 (by decide) (by decide),
    .toffoli 8 7 1 (by decide) (by decide),
    .x 7,
    .toffoli 2 3 1 (by decide) (by decide),
    .toffoli 0 1 7 (by decide) (by decide),
    .toffoli 2 3 1 (by decide) (by decide),
    .toffoli 0 6 7 (by decide) (by decide),
    .toffoli 0 6 8 (by decide) (by decide),
    .toffoli 0 6 10 (by decide) (by decide),
    .x 2,
    .toffoli 5 2 1 (by decide) (by decide),
    .toffoli 0 1 11 (by decide) (by decide),
    .toffoli 5 2 1 (by decide) (by decide),
    .x 2,
    .toffoli 0 4 10 (by decide) (by decide),
    .x 2,
    .toffoli 3 2 1 (by decide) (by decide),
    .toffoli 0 1 9 (by decide) (by decide),
    .toffoli 3 2 1 (by decide) (by decide),
    .x 2,
    .x 3,
    .toffoli 2 3 1 (by decide) (by decide),
    .toffoli 0 1 8 (by decide) (by decide),
    .toffoli 2 3 1 (by decide) (by decide),
    .x 3,
    .cnot 2 7 (by decide),
    .toffoli 0 7 2 (by decide) (by decide),
    .cnot 2 7 (by decide),
    .cnot 3 8 (by decide),
    .toffoli 0 8 3 (by decide) (by decide),
    .cnot 3 8 (by decide),
    .cnot 4 9 (by decide),
    .toffoli 0 9 4 (by decide) (by decide),
    .cnot 4 9 (by decide),
    .cnot 5 10 (by decide),
    .toffoli 0 10 5 (by decide) (by decide),
    .cnot 5 10 (by decide),
    .cnot 6 11 (by decide),
    .toffoli 0 11 6 (by decide) (by decide),
    .cnot 6 11 (by decide)]

/-- Generated (scratch/gen21.py): clean-ancilla controlled `×11^2` on the orbit of `1` mod 21. -/
def circ21_2 : List (QGate (5 + 6 + 1)) := [
    .x 8,
    .toffoli 7 8 1 (by decide) (by decide),
    .toffoli 0 1 6 (by decide) (by decide),
    .toffoli 7 8 1 (by decide) (by decide),
    .x 8,
    .toffoli 7 8 1 (by decide) (by decide),
    .toffoli 0 1 5 (by decide) (by decide),
    .toffoli 7 8 1 (by decide) (by decide),
    .toffoli 0 11 4 (by decide) (by decide),
    .x 7,
    .toffoli 10 7 1 (by decide) (by decide),
    .toffoli 0 1 3 (by decide) (by decide),
    .toffoli 10 7 1 (by decide) (by decide),
    .x 7,
    .toffoli 0 9 2 (by decide) (by decide),
    .x 7,
    .toffoli 8 7 1 (by decide) (by decide),
    .toffoli 0 1 2 (by decide) (by decide),
    .toffoli 8 7 1 (by decide) (by decide),
    .x 7,
    .x 7,
    .toffoli 8 7 1 (by decide) (by decide),
    .toffoli 0 1 3 (by decide) (by decide),
    .toffoli 8 7 1 (by decide) (by decide),
    .x 7,
    .x 7,
    .toffoli 8 7 1 (by decide) (by decide),
    .toffoli 0 1 5 (by decide) (by decide),
    .toffoli 8 7 1 (by decide) (by decide),
    .x 7,
    .toffoli 0 6 7 (by decide) (by decide),
    .x 2,
    .toffoli 5 2 1 (by decide) (by decide),
    .toffoli 0 1 7 (by decide) (by decide),
    .toffoli 5 2 1 (by decide) (by decide),
    .x 2,
    .x 2,
    .toffoli 5 2 1 (by decide) (by decide),
    .toffoli 0 1 8 (by decide) (by decide),
    .toffoli 5 2 1 (by decide) (by decide),
    .x 2,
    .x 2,
    .toffoli 5 2 1 (by decide) (by decide),
    .toffoli 0 1 10 (by decide) (by decide),
    .toffoli 5 2 1 (by decide) (by decide),
    .x 2,
    .toffoli 0 4 11 (by decide) (by decide),
    .x 2,
    .toffoli 3 2 1 (by decide) (by decide),
    .toffoli 0 1 10 (by decide) (by decide),
    .toffoli 3 2 1 (by decide) (by decide),
    .x 2,
    .x 3,
    .toffoli 2 3 1 (by decide) (by decide),
    .toffoli 0 1 9 (by decide) (by decide),
    .toffoli 2 3 1 (by decide) (by decide),
    .x 3,
    .toffoli 2 3 1 (by decide) (by decide),
    .toffoli 0 1 8 (by decide) (by decide),
    .toffoli 2 3 1 (by decide) (by decide),
    .cnot 2 7 (by decide),
    .toffoli 0 7 2 (by decide) (by decide),
    .cnot 2 7 (by decide),
    .cnot 3 8 (by decide),
    .toffoli 0 8 3 (by decide) (by decide),
    .cnot 3 8 (by decide),
    .cnot 4 9 (by decide),
    .toffoli 0 9 4 (by decide) (by decide),
    .cnot 4 9 (by decide),
    .cnot 5 10 (by decide),
    .toffoli 0 10 5 (by decide) (by decide),
    .cnot 5 10 (by decide),
    .cnot 6 11 (by decide),
    .toffoli 0 11 6 (by decide) (by decide),
    .cnot 6 11 (by decide)]

/-- Generated (scratch/gen21.py): clean-ancilla controlled `×11^4` on the orbit of `1` mod 21. -/
def circ21_4 : List (QGate (5 + 6 + 1)) := [
    .x 8,
    .toffoli 7 8 1 (by decide) (by decide),
    .toffoli 0 1 4 (by decide) (by decide),
    .toffoli 7 8 1 (by decide) (by decide),
    .x 8,
    .toffoli 7 8 1 (by decide) (by decide),
    .toffoli 0 1 3 (by decide) (by decide),
    .toffoli 7 8 1 (by decide) (by decide),
    .toffoli 0 11 2 (by decide) (by decide),
    .x 7,
    .toffoli 10 7 1 (by decide) (by decide),
    .toffoli 0 1 2 (by decide) (by decide),
    .toffoli 10 7 1 (by decide) (by decide),
    .x 7,
    .x 7,
    .toffoli 10 7 1 (by decide) (by decide),
    .toffoli 0 1 3 (by decide) (by decide),
    .toffoli 10 7 1 (by decide) (by decide),
    .x 7,
    .x 7,
    .toffoli 10 7 1 (by decide) (by decide),
    .toffoli 0 1 5 (by decide) (by decide),
    .toffoli 10 7 1 (by decide) (by decide),
    .x 7,
    .toffoli 0 9 6 (by decide) (by decide),
    .x 7,
    .toffoli 8 7 1 (by decide) (by decide),
    .toffoli 0 1 5 (by decide) (by decide),
    .toffoli 8 7 1 (by decide) (by decide),
    .x 7,
    .toffoli 0 4 7 (by decide) (by decide),
    .x 2,
    .toffoli 3 2 1 (by decide) (by decide),
    .toffoli 0 1 7 (by decide) (by decide),
    .toffoli 3 2 1 (by decide) (by decide),
    .x 2,
    .x 2,
    .toffoli 3 2 1 (by decide) (by decide),
    .toffoli 0 1 8 (by decide) (by decide),
    .toffoli 3 2 1 (by decide) (by decide),
    .x 2,
    .x 2,
    .toffoli 3 2 1 (by decide) (by decide),
    .toffoli 0 1 10 (by decide) (by decide),
    .toffoli 3 2 1 (by decide) (by decide),
    .x 2,
    .x 3,
    .toffoli 2 3 1 (by decide) (by decide),
    .toffoli 0 1 11 (by decide) (by decide),
    .toffoli 2 3 1 (by decide) (by decide),
    .x 3,
    .toffoli 2 3 1 (by decide) (by decide),
    .toffoli 0 1 10 (by decide) (by decide),
    .toffoli 2 3 1 (by decide) (by decide),
    .toffoli 0 6 9 (by decide) (by decide),
    .x 2,
    .toffoli 5 2 1 (by decide) (by decide),
    .toffoli 0 1 8 (by decide) (by decide),
    .toffoli 5 2 1 (by decide) (by decide),
    .x 2,
    .cnot 2 7 (by decide),
    .toffoli 0 7 2 (by decide) (by decide),
    .cnot 2 7 (by decide),
    .cnot 3 8 (by decide),
    .toffoli 0 8 3 (by decide) (by decide),
    .cnot 3 8 (by decide),
    .cnot 4 9 (by decide),
    .toffoli 0 9 4 (by decide) (by decide),
    .cnot 4 9 (by decide),
    .cnot 5 10 (by decide),
    .toffoli 0 10 5 (by decide) (by decide),
    .cnot 5 10 (by decide),
    .cnot 6 11 (by decide),
    .toffoli 0 11 6 (by decide) (by decide),
    .cnot 6 11 (by decide)]

theorem ord_11_21 : ord 11 21 = 6 := by decide

theorem goodBase_21_11 : IsGoodBase 21 11 := by
  unfold IsGoodBase; rw [ord_11_21]; decide

/-- Bit-level check of one shift circuit on the 12 orbit inputs. -/
def ShiftSpec21 (s : Nat) (gs : List (QGate (5 + 6 + 1))) : Prop :=
  ∀ i, i < 6 →
    forward gs (.cons false ((natBits 5 (11 ^ i % 21)).padZeros 6)) =
        .cons false ((natBits 5 (11 ^ i % 21)).padZeros 6) ∧
    forward gs (.cons true ((natBits 5 (11 ^ i % 21)).padZeros 6)) =
        .cons true ((natBits 5 (11 ^ ((i + s) % 6) % 21)).padZeros 6)

instance (s : Nat) (gs : List (QGate (5 + 6 + 1))) : Decidable (ShiftSpec21 s gs) := by
  unfold ShiftSpec21; infer_instance

set_option maxRecDepth 100000 in
theorem shift21_1 : ShiftSpec21 1 circ21_1 := by decide
set_option maxRecDepth 100000 in
theorem shift21_2 : ShiftSpec21 2 circ21_2 := by decide
set_option maxRecDepth 100000 in
theorem shift21_4 : ShiftSpec21 4 circ21_4 := by decide

instance (gs : List (QGate (5 + 6 + 1))) : Decidable (HFree gs) := by
  unfold HFree; infer_instance

theorem hfree21_1 : HFree circ21_1 := by decide
theorem hfree21_2 : HFree circ21_2 := by decide
theorem hfree21_4 : HFree circ21_4 := by decide

/-- The witness family. -/
def ctrlU21 (j : Nat) : List (QGate (5 + 6 + 1)) :=
  if j = 0 then circ21_1 else if j % 2 = 1 then circ21_2 else circ21_4

theorem two_pow_mod_six : ∀ j, 2 ^ (j + 1) % 6 = if j % 2 = 0 then 2 else 4
  | 0 => rfl
  | j + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, two_pow_mod_six j]
    by_cases h : j % 2 = 0
    · rw [ite_t h, ite_f (by omega)]
    · rw [ite_f h, ite_t (by omega)]

/-- **Satisfiability of the clean-ancilla spec at `N = 21`, `a = 11` (proved).** -/
theorem cleanWitness21 (j : Nat) : ModMulCleanSpec 21 11 5 6 j (ctrlU21 j) := by
  have red : ∀ i s, 11 ^ (i + s) % 21 = 11 ^ ((i + s % 6) % 6) % 21 := by
    intro i s
    rw [pow_mod_reduce (by decide) (by decide : 11 ^ 6 % 21 = 1), Nat.add_mod i s,
      Nat.add_mod i (s % 6), Nat.mod_mod]
  have key : ∀ s gs, s = 2 ^ j % 6 → HFree gs → ShiftSpec21 s gs →
      ModMulCleanSpec 21 11 5 6 j gs := by
    intro s gs hs hH hS
    refine ⟨hH, fun i hi => ?_⟩
    rw [ord_11_21] at hi
    rw [red i (2 ^ j), ← hs]
    exact hS i hi
  unfold ctrlU21
  by_cases h0 : j = 0
  · rw [ite_t h0]; subst h0; exact key 1 _ rfl hfree21_1 shift21_1
  · rw [ite_f h0]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hm := two_pow_mod_six j'
    by_cases h1 : (j' + 1) % 2 = 1
    · rw [ite_t h1]
      rw [ite_t (by omega)] at hm
      exact key 2 _ hm.symm hfree21_2 shift21_2
    · rw [ite_f h1]
      rw [ite_f (by omega)] at hm
      exact key 4 _ hm.symm hfree21_4 shift21_4

/-- The clean-ancilla hypothesis of `stage3_single_run_clean` / `stage3_amplified_clean` is
    satisfiable at `N = 21`, `a = 11`. -/
theorem clean_spec_satisfiable_21 :
    ∃ ctrlU : Nat → List (QGate (5 + 6 + 1)), ∀ j, ModMulCleanSpec 21 11 5 6 j (ctrlU j) :=
  ⟨ctrlU21, cleanWitness21⟩

section Instance
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **`stage3_amplified_clean` instantiated with the explicit witness at `N = 21` (proved,
    unconditional).**  `K ≤ 3 (log₂ 21 + 1)` independent runs of the concrete circuit
    `buildK (fun K => ctrlU21 (log₂ K)) (kitSched S (numLevels 21))` on `|0⁶, 1⟩` contain a run
    in `KitSuccess` with probability `≥ 2/3` (and every such run splits 21, `kitSuccess_factor`).
    The success law is that of the (exact, finite) circuit semantics; nothing is assumed. -/
theorem stage3_amplified_21 (T : TrigModel F) :
    ∃ S K : Nat, K ≤ 3 * (Nat.log2 21 + 1) ∧ S ≤ 256 * (Nat.log2 (24 * numLevels 21) + 1) ∧
      (2 / 3 : F) ≤ kssum (kitSched S (numLevels 21)).length K (fun oss =>
        (oss.map (runLawClean (F := F) 21 5 6 S ctrlU21)).foldl (· * ·) 1 *
          ind (∃ os ∈ oss, KitSuccess T (ord 11 21) S (numLevels 21) os)) :=
  stage3_amplified_clean T (by decide) (by decide) goodBase_21_11 ctrlU21 (fun j _ => cleanWitness21 j)

end Instance

end Stage4
end PvsBQP
