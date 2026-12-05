import Stage4Inv
import Stage4MulCircuit

/-!
# Stage 4, in-circuit powering: rewire status (zero precomputed constants)

## What is proved

* **Piece 1 (repeated squaring):** `powA_spec` / `powClean_spec`.
* **Piece 2 (modular inverse):** `eu_inverse`, `euStep_spec`, `euLoop_spec`, `invOut_spec`,
  `invInit_spec`, and the composite **`invA_spec`** (former `InvASpecOpen`, discharged).
  Exact length `length_invA`; cubic envelope `invA_length_poly`
  (`(invA …).length ≤ 200 (w+1)³`).
* Route: extended Euclid + restoring division.

## What is NOT claimed

* No claim that P=BQP or that factoring is in BQP.
* In-circuit rewire **scaffolded** for `j ≤ jBudget w`: `ctrlUInCirc` / `mulLInCirc` /
  `kIC` / `numLevels_le_jBudget` (raw `N`,`a` X-loads only; `C`/`C⁻¹` via `powA`+`invCleanG`).
  Residual open Props: `CtrlUInCircSpecOpen` (= `Stage3AmplifiedInCircuitOpen`),
  `CtrlUInCircuitUnboundedOpen`.  No claim that stage3 holds with zero precomputed constants
  until `CtrlUInCircSpecOpen` closes.

## Honest ancilla note

`ModMulCleanSpec` requires zeroed ancillas, so the emitter X-loads raw bits of `N` and `a`
into temps, then runs `powA`+`invA`+`coreG` in-circuit (no classical `C`/`C⁻¹`).
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev

/-- Closed form of `euStepLen` (for the cubic envelope). -/
theorem euStepLen_eq (w : Nat) :
    euStepLen w = 44 * ((w + 1) * (w + 1)) + 26 * (w + 1) + 12 := by
  unfold euStepLen
  have t1 : (w + 1) * (11 * w + 15) = 11 * (w * (w + 1)) + 15 * (w + 1) := by
    rw [Nat.mul_add, Nat.mul_comm (w + 1) (11 * w), Nat.mul_assoc,
        Nat.mul_comm (w + 1) 15]
  have t2 : (w + 1) * (33 * (w + 1) + 6) =
      33 * ((w + 1) * (w + 1)) + 6 * (w + 1) := by
    rw [Nat.mul_add, Nat.mul_comm (w + 1) (33 * (w + 1)), Nat.mul_assoc,
        Nat.mul_comm (w + 1) 6]
  have t3 : 4 * (2 * (w + 1) + 2) = 8 * (w + 1) + 8 := by omega
  rw [t1, t2, t3]
  have hw : w * (w + 1) + (w + 1) = (w + 1) * (w + 1) := by
    have : w * (w + 1) + 1 * (w + 1) = (w + 1) * (w + 1) := by
      rw [← Nat.add_mul, Nat.add_comm w 1]
    rwa [Nat.one_mul] at this
  have hw11 : 11 * (w * (w + 1)) + 11 * (w + 1) = 11 * ((w + 1) * (w + 1)) := by
    rw [← Nat.mul_add, hw]
  refine Nat.add_right_cancel (m := 11 * (w + 1)) ?_
  calc
    1 + (8 * (w + 1) + 1) + (11 * (w * (w + 1)) + 15 * (w + 1)) +
        (33 * ((w + 1) * (w + 1)) + 6 * (w + 1)) + (8 * (w + 1) + 8) + 2
        + 11 * (w + 1)
        =
      11 * (w * (w + 1)) + 11 * (w + 1) + 33 * ((w + 1) * (w + 1))
        + 37 * (w + 1) + 12 := by omega
    _ = 11 * ((w + 1) * (w + 1)) + 33 * ((w + 1) * (w + 1))
        + 37 * (w + 1) + 12 := by rw [hw11]
    _ = (11 + 33) * ((w + 1) * (w + 1)) + 37 * (w + 1) + 12 := by
        rw [← Nat.add_mul]
    _ = 44 * ((w + 1) * (w + 1)) + 37 * (w + 1) + 12 := by omega
    _ = 44 * ((w + 1) * (w + 1)) + 26 * (w + 1) + 12 + 11 * (w + 1) := by omega

/-- `euStepLen w ≤ 82 (w+1)²`. -/
theorem euStepLen_le (w : Nat) : euStepLen w ≤ 82 * (w + 1) ^ 2 := by
  have e := euStepLen_eq w
  have e2 : (w + 1) ^ 2 = (w + 1) * (w + 1) := Nat.pow_two _
  rw [e, e2]
  have npos : 1 ≤ w + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have nn : (w + 1) ≤ (w + 1) * (w + 1) := by
    have : (w + 1) * 1 ≤ (w + 1) * (w + 1) := Nat.mul_le_mul_left _ npos
    rwa [Nat.mul_one] at this
  have h : 26 * (w + 1) + 12 ≤ 38 * ((w + 1) * (w + 1)) := by
    have a : 26 * (w + 1) ≤ 26 * ((w + 1) * (w + 1)) := Nat.mul_le_mul_left _ nn
    have b : 12 ≤ 12 * ((w + 1) * (w + 1)) := by
      have : 1 ≤ (w + 1) * (w + 1) := Nat.mul_le_mul npos npos
      exact Nat.le_trans (by omega : 12 ≤ 12 * 1) (Nat.mul_le_mul_left 12 this)
    omega
  omega

theorem le_self_cube (w : Nat) : w + 1 ≤ (w + 1) ^ 3 := by
  have : (w + 1) ^ 1 ≤ (w + 1) ^ 3 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : 1 ≤ 3)
  rwa [Nat.pow_one] at this

theorem one_le_cube (w : Nat) : 1 ≤ (w + 1) ^ 3 :=
  Nat.one_le_pow 3 (w + 1) (Nat.succ_pos _)

theorem mul_euStep_le (w : Nat) :
    2 * (w + 1) * euStepLen w ≤ 164 * (w + 1) ^ 3 := by
  have E := euStepLen_le w
  refine Nat.le_trans (Nat.mul_le_mul_left (2 * (w + 1)) E) ?_
  have : 2 * (w + 1) * (82 * (w + 1) ^ 2) = 164 * (w + 1) ^ 3 := by
    have h82 : 2 * 82 = 164 := rfl
    have e : (w + 1) ^ 2 * (w + 1) = (w + 1) ^ 3 := (Nat.pow_succ _ _).symm
    calc 2 * (w + 1) * (82 * (w + 1) ^ 2)
        = 2 * ((w + 1) * (82 * (w + 1) ^ 2)) := by rw [Nat.mul_assoc]
      _ = 2 * (82 * ((w + 1) * (w + 1) ^ 2)) := by
          rw [Nat.mul_left_comm (w + 1) 82]
      _ = (2 * 82) * ((w + 1) * (w + 1) ^ 2) := by rw [← Nat.mul_assoc]
      _ = 164 * ((w + 1) * (w + 1) ^ 2) := by rw [h82]
      _ = 164 * ((w + 1) ^ 2 * (w + 1)) := by rw [Nat.mul_comm (w + 1)]
      _ = 164 * (w + 1) ^ 3 := by rw [e]
  exact Nat.le_of_eq this

/-- **Polynomial size (proved):** `(invA …).length ≤ 200 (w+1)³`. -/
theorem invA_length_poly (Ab Nr w p : Nat) :
    (invA Ab Nr w p).length ≤ 200 * (w + 1) ^ 3 := by
  have L := length_invA Ab Nr w p
  simp only [invSteps] at L
  have h1 := mul_euStep_le w
  have hlin := le_self_cube w
  have hp3 := one_le_cube w
  have h2 : 2 * (w + 1) + 2 + ((8 * (w + 1) + 1) + (2 * (w + 1) + 2)) ≤
      36 * (w + 1) ^ 3 := by
    have : 12 * (w + 1) + 5 ≤ 36 * (w + 1) ^ 3 := by
      have a := Nat.mul_le_mul_left 12 hlin
      have b : 5 ≤ 24 * (w + 1) ^ 3 :=
        Nat.le_trans (by omega : 5 ≤ 24 * 1) (Nat.mul_le_mul_left 24 hp3)
      omega
    omega
  omega

/-! ## Step 3: in-circuit `C` / `C⁻¹` (rewire)

Ancilla budget `kIC w` depends only on `w` and hosts powering workspace for every
`j ≤ jBudget w` (`jBudget w = 2(w+1)+1 ≥ numLevels N` whenever `N ≤ 2^w`).  The gate list
X-loads only raw bits of `N` and `a`; `C = a^(2^j) mod N` and `C⁻¹` are computed by
`powA`/`invCleanG`.  The composite `ModMulCleanSpec` stitching proof is residual
(`CtrlUInCircSpecOpen`).
-/

/-- Clean-ancilla modular inverse (Bennett form). -/
def invCleanG (Ab Nr Tb w p : Nat) : List AG :=
  invA Ab Nr w p ++ copyG (invRes w p) Tb (w + 1) ++ (invA Ab Nr w p).reverse

/-- Stage-3 level budget: `numLevels N ≤ jBudget w` when `N ≤ 2^w`. -/
def jBudget (w : Nat) : Nat := 2 * (w + 1) + 1

theorem numLevels_le_jBudget (N w : Nat) (hNw : N ≤ 2 ^ w) :
    numLevels N ≤ jBudget w := by
  unfold numLevels jBudget
  have hlog : Nat.log2 N ≤ w := by
    cases N with
    | zero => exact Nat.zero_le _
    | succ n =>
      have h0 : (n + 1) ≠ 0 := Nat.succ_ne_zero _
      have : n + 1 < 2 ^ (w + 1) :=
        Nat.lt_of_le_of_lt hNw (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self w))
      exact Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr this)
  omega

/-- Ancilla count for in-circuit ctrl (depends only on `w`; hosts `j ≤ jBudget w`). -/
def kIC (w : Nat) : Nat :=
  kW w + w + powSize w (jBudget w) + invSize w

def icNr (_w : Nat) : Nat := 1
def icCr (w : Nat) : Nat := 1 + (w + 1)
def icIr (w : Nat) : Nat := 1 + 2 * (w + 1)
def icO (w : Nat) : Nat := 1 + 3 * (w + 1)
def icAb (w : Nat) : Nat := kW w + 1
def icPow (w : Nat) : Nat := kW w + 1 + w
def icInv (w : Nat) : Nat := kW w + 1 + w + powSize w (jBudget w)
def icData (w : Nat) : Nat := kIC w + 1

/-- Setup: X-load raw `N`,`a`; compute `C` and `C⁻¹` in-circuit (no classical `C`/`C⁻¹`). -/
def setupInCirc (N a j w : Nat) : List AG :=
  loadG (icNr w) N (w + 1) ++
  loadG (icAb w) a w ++
  (powA (icAb w) (icNr w) w j (icPow w) ++
    copyG (powRes w j (icPow w)) (icCr w) w ++
    (powA (icAb w) (icNr w) w j (icPow w)).reverse) ++
  invCleanG (icCr w) (icNr w) (icIr w) w (icInv w)

/-- In-circuit controlled modular multiply: setup + core + unsetup. -/
def mulLInCirc (N a j w : Nat) : List AG :=
  setupInCirc N a j w ++
    coreG 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1) ++
    (setupInCirc N a j w).reverse

def ctrlUInCirc (N a j w : Nat) : List (QGate (w + kIC w + 1)) :=
  compile (w + kIC w + 1) (mulLInCirc N a j w)

/-- **Open (precise residual):** `ModMulCleanSpec N a w (kIC w) j (ctrlUInCirc N a j w)`
    for `2 ≤ N ≤ 2^w`, `Nat.Coprime a N`, `j ≤ jBudget w`.
    Blocker: composite AG stitching — show `setupInCirc` leaves registers
    `(N, C=a^(2^j) mod N, C⁻¹)` matching the classical `loadAll` footprint, invoke
    `core_spec`, then Bennett-unsetup — not yet closed.  Circuit/`kIC`/`jBudget` and
    `numLevels_le_jBudget` are in place.  Unused; nothing assumes it.
    Does NOT claim P=BQP or factoring in BQP. -/
def CtrlUInCircSpecOpen : Prop :=
  ∀ N a j w, 2 ≤ N → N ≤ 2 ^ w → Nat.Coprime a N → j ≤ jBudget w →
    ModMulCleanSpec N a w (kIC w) j (ctrlUInCirc N a j w)

/-- **Open:** Stage 3 amplified with `ctrlUInCirc` (zero precomputed `C`/`C⁻¹`),
    contingent on discharging `CtrlUInCircSpecOpen`.  For `N ≤ 2^w`, kit levels satisfy
    `Nat.log2 K < numLevels N ≤ jBudget w`, so the `j ≤ jBudget` fragment covers Stage 3.
    Unused.  Does NOT claim P=BQP. -/
def Stage3AmplifiedInCircuitOpen : Prop := CtrlUInCircSpecOpen

/-- **Open (unbounded `j`, ancillas only on `w`):** blocked because `powA` workspace is
    `Θ(j · mulOutSize)` — a `w`-only budget cannot host arbitrary `j` without the
    `j ≤ jBudget w` cap (or a constant-space squaring rebuild).  Unused. -/
def CtrlUInCircuitUnboundedOpen : Prop :=
  ∃ (k : Nat → Nat) (c d : Nat),
    ∀ N a j w, 2 ≤ N → N ≤ 2 ^ w → Nat.Coprime a N →
      ∃ U : List (QGate (w + k w + 1)),
        U.length ≤ c * (w + j + 1) ^ d ∧ ModMulCleanSpec N a w (k w) j U

/-- Alias for README continuity. -/
def CtrlUInCircuitOpen : Prop := CtrlUInCircuitUnboundedOpen

end Arith
end Stage4
end PvsBQP
