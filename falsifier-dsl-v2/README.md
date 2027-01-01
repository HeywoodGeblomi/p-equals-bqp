# Falsifier DSL v2

A Lean DSL for generating families of quantum circuits, with decidable checkers for three classical-simulation pillars: Matchgate, Cutwidth, and StabRank.

## Status

The build is green: `lake build` exits with code 0. All nine original `sorry` obligations, including the four that were previously open, have now been discharged without `sorry`.

`#print axioms` on every end-to-end theorem reports `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`.

## What is proved

- **Uniformity.** `GenFam.eval` generates concrete circuits for every generator block. `GenFam.eval_pUniform` is proved using a concrete 24-register counter-machine compiler (`GenFamRM.lean`) connected to `PvsBQP.Stage4.PolySize.polyTime_of_rm`. Together with the polynomial size bounds, this makes Matchgate end-to-end free of `sorry`.
- **Cutwidth soundness.** `decideCutwidth` accepts at most one block, which must be a windowed block. `workFrontier_le_of_decideCutwidth` is proved.
- **StabRank soundness.** `decideStabRank` requires at least two iterations, loop-invariant constant-wire Hadamards inside the loop, a Hadamard-free epilogue, and an in-bounds output wire, among other restrictions. `safeSplitWires_len_of_decideStabRank` and `condBranches_toffoliFree_of_decideStabRank` are proved.

## Evaluation behavior

- Out-of-range gates, and gates with conflicting control and target wires, are omitted.
- An out-of-range output wire defaults to wire 0.
- If there are no input wires and no ancillas, one ancilla is added so an output wire exists.

## Regression checks

`Counterexamples.lean` records two families that refuted the earlier Cutwidth and StabRank checkers. The tightened checkers now reject both families, and all genuine demos still pass; these checks are proved by `rfl`. The same file prints the axioms used by the main theorems.

`Diagnostic.lean` is an optional file with additional `#eval` commands and is not a default build target.

## Building

Requires Lean `v4.35.0`. This package depends on the `p-equals-bqp` package at the root of the same repository through the relative path `../`, so keep this directory inside a checkout of the full repository.

```sh
cd falsifier-dsl-v2
lake build
```

## Caveats

- This is a one-sided recognizer. A `false` verdict does not prove that a family is hard, and whether P equals BQP remains open.
- Tightening the Cutwidth and StabRank checkers narrowed the set of families they accept.
- Families containing Hadamard gates still rely on an external semantic assumption: the end-to-end theorems require `DecidesQuantum`, or `IsBoundedError` for the induced language. Only the syntactically Hadamard-free fragment is fully zero-promise.
