# p-equals-bqp

Self-contained Lean 4 formalization of the `P ⊆ BQP` inclusion and the open question `P = BQP`, with zero external dependencies and no `sorry`.

## Model

* **Classical circuits (`P`)**: Uniform polynomial-size families of NAND-style reversible-ready gates (`ClassicalGate`) over `n` input wires plus polynomially many zero-initialized ancillas.
* **Quantum circuits (`BQP`)**: Uniform polynomial-size families over the universal `{X, CNOT, Toffoli, H}` gate set (Shi 2002 / Aharonov 2003), with exact dyadic amplitudes `amp / (√2)^hadamards` and bounded-error acceptance thresholds (`≥ 2/3` / `≤ 1/3`) expressed in exact integer arithmetic.
* **Uniformity (`Uniformity`)**: Parameterized uniformity interface. `Uniformity.pUniform` is concrete P-uniformity: a finite-state multi-tape DTM over standard 3-symbol work tapes (`Option Bool`) outputs the canonical encoding of the circuit `f n` from unary `1^n` in polynomially many steps. Compiling a classical family to a quantum family (`NAND ↦ [Toffoli, X]`) is realized by `compileMachine`, a proved `(k + 1)`-tape wrapper that preserves this uniformity. `Uniformity.nonUniform` (every family allowed) instantiates `P/poly ⊆ BQP/poly`.

## Proved Theorems

* `p_subset_bqp`: `P U ⊆ BQP U` for every `Uniformity` (zero-error simulation with `2×` gate overhead and `0` Hadamard gates).
* `uniform_p_subset_bqp`: `UniformP ⊆ UniformBQP`, i.e. `P Uniformity.pUniform ⊆ BQP Uniformity.pUniform`, with uniformity preservation proved constructively (`pUniform_compile`, `compileMachine_sim`).
* `evalClassicalGate_fresh_nand`: Verifies `ClassicalGate` computes exact NAND on fresh ancilla wires.

## Open Statement

The headline open statement is uniform equality, pinned in `Properties.lean`:

```lean
def P_eq_BQP_uniform : Prop := UniformP = UniformBQP
```

This is `P_eq_BQP Uniformity.pUniform`. The more general `P_eq_BQP U` is still defined for an arbitrary `Uniformity` parameter and can be proved or refuted by choosing a degenerate `U`; only the `pUniform` instance is P-uniform in the usual sense. Under `Uniformity.nonUniform`, the same definitions are `P/poly` and `BQP/poly`.

## Properties (`Properties.lean`)

* `P_eq_BQP_uniform`: the open statement above.
* `encodeClassicalCircuit_injective` and `encodeQuantumCircuit_injective`: the circuit encodings used for P-uniformity are injective (for a fixed input width `n`).
* `applyQGate_norm_preserving`, `runQuantum_norm_preserving`, `runQuantum_acceptWeight_le`, and `accepts_not_rejects`: the unnormalized squared ℓ₂ norm of a state vector equals `2^hadamards` after any gate if it held before, and therefore after `runQuantum` from a basis state; acceptance weight is at most that norm; the `≥ 2/3` and `≤ 1/3` thresholds are disjoint.
* `compileMachine_time_bound` and `compileMachine_circuit_time_bound`: standalone statements of the compiler's `≤ 3 * t` time bound.
* `Factoring` and `factoring_search_of_p_eq_bqp`: `Factoring` is the standard decision language on bitstrings encoding a pair ⟨N, K⟩ (`N` has a nontrivial divisor in [2, K]). Assuming `Factoring ∈ UniformBQP` (a hypothesis, not proved here) and `P_eq_BQP_uniform`, the theorem produces a P-uniform classical circuit family and a binary search that, for every composite `N`, returns the smallest divisor r ≥ 2. Correctness of that divisor is proved. The search is given fuel `(encodeNatBits N).length` (about log₂ N oracle queries), but the query count and primality are not separate theorems.

## Check

```bash
lake build
```

Toolchain: `leanprover/lean4:v4.35.0`.
