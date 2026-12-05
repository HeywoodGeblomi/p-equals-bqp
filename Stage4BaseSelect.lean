import Stage4SetupFrame

/-!
# Stage 4 Step 1 prep: random base selection — pre-check milestone

Four pre-checks (Heywood), reported before any Step 1 probability proofs.
Does NOT claim P=BQP. K-run packing and P-uniform emitter remain gated.

## Pre-check #1 — `jBudget` vs Stage 2 `numLevels` — PASSED

* `numLevels N = 2 * (Nat.log2 N + 1) + 1` (`KitaevDecode`).
* `jBudget w = 2 * (w + 1) + 1 = 2w + 3` (`Stage4InCircuit`).
* Under `N ≤ 2^w`, `Nat.log2 N ≤ w`, so `numLevels N ≤ jBudget w`
  (`numLevels_le_jBudget`, already proved).
* Kit levels use `j < numLevels N`, hence `j ≤ jBudget w`, so
  `stage3_amplified_inCircuit` plugs into Stage 2 order recovery
  **without reopening Stage 3**. No gap; do not weaken Stage 3.

## Pre-check #2 — how `a` enters `setupIC`/`ctrlUIC` — REWIRE REQUIRED

Current (classical X-load of residue):

```
setupIC N a j w :=
  loadG (icNr w) N (w+1) ++
  loadG (icAb w) (a % N) w ++   -- classical bits of a
  powCleanG … ++ invCleanG …
```

Uniform BQP has **no classical random tape**, so `a` must come from a
Hadamard-prepared quantum register. **N may stay X-loaded.**

Required rewire (blocker before wiring base-selection probability):
* Drop `loadG (icAb w) (a % N) w` from `setupIC`.
* Treat `icAb` as a **pre-initialized input register** holding `|a⟩`.
* Gate list of `ctrlUIC` becomes independent of classical `a`
  (depends only on `N,j,w`); `ModMulCleanSpec N a …` still mentions
  mathematical `a` for the orbit claim.
* Re-prove `setupIC_frame` / `mulLIC_spec` / `ctrlUIC_spec` /
  `stage3_amplified_inCircuit` over register-sourced initial `Ab = a`.

## Pre-check #3 — tightness of `w` — HYPOTHESIS MISSING

Existing Stage 3/4 interfaces only assume `2 ≤ N` and `N ≤ 2^w`.
There is **no** `2^(w-1) < N` anywhere in those hypotheses.

For a uniform Hadamard on `w` bits, `P(a < N) = N/2^w`. The bound
`N/2^w > 1/2` needs `2^(w-1) < N`. **Must add** as an explicit hypothesis
on Step 1 theorems (do not silently assume it).

## Pre-check #4 — branch safety / unitarity on every `|a⟩` — UNITARY OK; SEMANTIC BRANCHING FOR ANALYSIS

* `setupIC_valid` / `mulLIC_valid` / `compile`+`HFree` are **syntactic**
  (`AG.ok`); they do **not** depend on `Coprime` or `a < N`.
  Compiled gates are involutive on every computational basis state, so
  **unitarity is preserved** on out-of-range and non-coprime branches
  without a guard bit.
* **Semantic** theorems (`invClean_spec`, `setupIC_frame`, `ctrlUIC_spec`,
  `stage3_amplified_inCircuit`) all require `Nat.Coprime a N` /
  `IsGoodBase`. On bad `a` the circuit still runs, but is not a correct
  controlled multiply by `a^(2^j)`.
* Conclusion: **no guard bit is required for unitarity**. For Step 1
  outcome analysis, split the measurement sum into three branches
  (out-of-range / lucky non-coprime / coprime→Stage 3) in the
  **probability proof**. Optional later packaging: a guard bit after
  range-check + `gcd(a,N)` controlling entry to the Kitaev schedule.

## Residuals

Step 1 probability work and K-run / P-uniform remain gated until
`CtrlUICRegisterSourcedAOpen` is closed and tight-width is threaded.
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev

/-- **Open (precise):** register-sourced `a` for in-circuit ctrl.
    Drop classical `loadG (icAb) (a%N)`; initial `val σ (icAb w) w = a`;
    re-prove frame/spec/stage3 with gate lists independent of classical `a`
    (only `N` X-loaded). Blocker before Step 1 base-selection wiring. Unused. -/
def CtrlUICRegisterSourcedAOpen : Prop := False

/-- **Open flag:** Step 1 must thread `2^(w-1) < N` into its hypotheses
    (not present on current Stage 3/4 interfaces). Unused. -/
def TightWidthHypothesisOpen : Prop := False

/-- **Open flag:** Step 1 random-base factor-finding probability
    (after register-`a` rewire + tight width). Unused. Does NOT claim P=BQP. -/
def Stage4RandomBaseSelectOpen : Prop := False

/-- Re-export: Stage 2 level count is covered by the in-circuit budget. -/
theorem stage4_jBudget_covers_numLevels (N w : Nat) (hNw : N ≤ 2 ^ w) :
    numLevels N ≤ jBudget w :=
  numLevels_le_jBudget N w hNw


end Arith
end Stage4
end PvsBQP
