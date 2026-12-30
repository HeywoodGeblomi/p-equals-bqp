# Falsifier DSL v2

Local continuation of `/workspace/falsifier-dsl/`, which is unchanged.
Compiled against p-equals-bqp v2.3.0 (`74e7b5f`).

`GenFam.eval` now generates concrete circuits for every generator block.
Out-of-range gates and gates with conflicting control and target wires are omitted.
An out-of-range output wire defaults to wire 0.
If there are no input wires and no ancillas, one ancilla is added so an output wire exists.

Five of the original nine `sorry` obligations are discharged:
`GenFam.eval`, both polynomial size bounds, the Hadamard-free preservation lemma,
and Matchgate structural soundness.

`Counterexamples.lean` proves that the Cutwidth and StabRank claimed bounds fail
for some families accepted by the existing checkers.
`decideCutwidthSingle` rejects the Cutwidth counterexample and retains the demo,
but its soundness has not been proved.

The four remaining `sorry` declarations are `GenFam.eval_pUniform`,
`workFrontier_le_of_decideCutwidth`, `safeSplitWires_len_of_decideStabRank`,
and `condBranches_toffoliFree_of_decideStabRank`.
Consequently, all end-to-end `UniformP` theorems still depend on `sorryAx`.

Not pushed to GitHub.
