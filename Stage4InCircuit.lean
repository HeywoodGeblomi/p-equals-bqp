import Stage4Inv
import Stage4MulCircuit

/-!
# Stage 4, in-circuit powering: rewire status (zero precomputed constants)

## What is proved

* **Piece 1 (repeated squaring):** `powA_spec` / `powClean_spec` — `a^(2^j) mod N` from
  registers, clean-ancilla form, gate count `length_powA = 1+(j+1)*(w*(33(w+1)+6))`.
* **Piece 2 (modular inverse), route = extended Euclid + restoring division:**
  - math: `eu_inverse`
  - one step: `euStep_spec`
  - loop: `euLoop_spec`
  - readout: `invOut_spec`
  - init from registers: `invInit_spec`
  - assembly `invA` (init+loop+readout) with locality `invA_writes` / `invA_touch` and
    exact length `length_invA`
  - **residual:** `InvASpecOpen` (composite value of `invRes`) — unused `Prop`, no theorem
    assumes it.  Closing it is a stitching job over the proved pieces above.

## What is NOT claimed

* No claim that P=BQP or that factoring is in BQP.
* `ctrlU` / `stage3_amplified_general` still load classically precomputed `C` and `C⁻¹`
  via `X` gates (as in Stage4MulCircuit).  The fully in-circuit variants are stated below
  as precise open `Prop`s (`CtrlUInCircuitOpen`, `Stage3AmplifiedInCircuitOpen`); nothing
  assumes them.

## Honest ancilla note

`ModMulCleanSpec` requires every ancilla wire to start and end at zero, so `N` and `a`
cannot sit permanently inside the ancilla region.  The intended emitter therefore
X-loads only the **raw bits** of `N` and `a` into temporary ancilla registers, runs
`powA` + `invA` + `coreG` in-circuit, then unloads — zero classically precomputed
*constants* `C`, `C⁻¹`, but the raw inputs are still loaded by `X` (same pattern as
today's `loadG` for `N`).
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev

/-- Exact length is `length_invA`; the cubic envelope is left as an open inequality
    (unused Prop).  Closing it is a routine bound after expanding `euStepLen`. -/
def InvALengthPolyOpen : Prop :=
  ∀ (Ab Nr w p : Nat), (invA Ab Nr w p).length ≤ 200 * (w + 1) ^ 3

/-- **Open:** a `ModMulCleanSpec` witness whose gate list depends on `N,a` only through
    raw-bit `X` loads (no classical `C` / `C⁻¹`).  Unused; nothing assumes it. -/
def CtrlUInCircuitOpen : Prop :=
  ∃ (k : Nat → Nat) (c d : Nat),
    ∀ N a j w, 2 ≤ N → N ≤ 2 ^ w → Nat.Coprime a N →
      ∃ U : List (QGate (w + k w + 1)),
        U.length ≤ c * (w + j + 1) ^ d ∧ ModMulCleanSpec N a w (k w) j U

/-- **Open:** Stage 3 amplified with a zero-precomputed-constant multiplier.
    Unused; nothing assumes it.  Does NOT claim P=BQP or factoring in BQP. -/
def Stage3AmplifiedInCircuitOpen : Prop := CtrlUInCircuitOpen

end Arith
end Stage4
end PvsBQP
