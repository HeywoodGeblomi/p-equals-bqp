# p-equals-bqp

Self-contained Lean 4 formalization of the `P ⊆ BQP` inclusion and the open question `P = BQP`, with zero external dependencies and no `sorry`.

## Model

* **Classical circuits (`P`)**: Uniform polynomial-size families of NAND-style reversible-ready gates (`ClassicalGate`) over `n` input wires plus polynomially many zero-initialized ancillas.
* **Quantum circuits (`BQP`)**: Uniform polynomial-size families over the universal `{X, CNOT, Toffoli, H}` gate set (Shi 2002 / Aharonov 2003), with exact dyadic amplitudes `amp / (\u221a2)^hadamards` and bounded-error acceptance thresholds (`≥ 2/3` / `≤ 1/3`) expressed in exact integer arithmetic.
* **Uniformity (`Uniformity`)**: Parameterized uniformity interface. `Uniformity.pUniform` is concrete P-uniformity: a finite-state multi-tape DTM over standard 3-symbol work tapes (`Option Bool`) outputs the canonical encoding of the circuit `f n` from unary `1^n` in polynomially many steps. Compiling a classical family to a quantum family (`NAND ↦ [Toffoli, X]`) is realized by `compileMachine`, a proved `(k + 1)`-tape wrapper that preserves this uniformity. `Uniformity.nonUniform` (every family allowed) instantiates `P/poly ⊆ BQP/poly`.

## Proved Theorems

* `p_subset_bqp`: `P U ⊆ BQP U` for every `Uniformity` (zero-error simulation with `2×` gate overhead and `0` Hadamard gates).
* `uniform_p_subset_bqp`: `UniformP ⊆ UniformBQP`, i.e. `P Uniformity.pUniform ⊆ BQP Uniformity.pUniform`, with uniformity preservation proved constructively (`pUniform_compile`, `compileMachine_sim`).
* `evalClassicalGate_fresh_nand`: Verifies `ClassicalGate` computes exact NAND on fresh ancilla wires.

## Open Statement

The meaningful open statement is uniform equality:

```lean
P_eq_BQP Uniformity.pUniform   -- equivalently UniformP = UniformBQP
```

`P_eq_BQP U` is defined for an arbitrary `Uniformity` parameter; only the `pUniform` instance is P-uniform in the usual sense. Under `Uniformity.nonUniform`, the same definitions are `P/poly` and `BQP/poly`.

## Check

```bash
lake build
```

Toolchain: `leanprover/lean4:v4.35.0`.
