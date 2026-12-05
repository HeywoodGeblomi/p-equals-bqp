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
* `Factoring` and `factoring_search_of_p_eq_bqp`: `Factoring` is the standard decision language on bitstrings encoding a pair ⟨N, K⟩ (`N` has a nontrivial divisor in [2, K]). Assuming `Factoring ∈ UniformBQP` (a hypothesis, not proved here) and `P_eq_BQP_uniform`, the theorem produces a P-uniform classical circuit family and a binary search (`findSmallestFactor`) that, for every composite `N`, returns the smallest divisor r ≥ 2 (correctness proved).
* Primality and query bound (sections 6–7): `smallest_divisor_isPrime` (a divisor ≥ 2 with no smaller divisor ≥ 2 is `IsPrime`); `searchFactorQueries` / `findSmallestFactorQueries` count oracle calls, with `findSmallestFactorQueries_le : count ≤ (encodeNatBits N).length` and `two_pow_pred_encodeNatBits_le : 2^(length − 1) ≤ N` (so the length is ⌊log₂ N⌋ + 1); `searchFactorCounted_spec` proves the instrumented search `searchFactorCounted` returns exactly `searchFactor`'s result and a count equal to `searchFactorQueries`. `factoring_search_prime_and_queries` combines these with `factoring_search_of_p_eq_bqp`: under the same two hypotheses, the returned `r` is prime and the search makes at most ⌊log₂ N⌋ + 1 oracle queries. Still not proved: `Factoring ∈ UniformBQP` itself (Shor's algorithm), and that the search is a polynomial-time machine (it is a Lean function over a P-uniform circuit family's evaluation).

## Check

```bash
lake build
```

Toolchain: `leanprover/lean4:v4.35.0`.

## Deferred measurement (`DeferredMeasurement.lean`)

Gates that never target a set of wires `W` (they may still use wires of `W` as controls) commute with projecting the state onto any fixed computational-basis value of `W`. The final acceptance weight is then the sum, over all values of `W`, of the acceptance weight of the same circuit run on that branch, and the unnormalized squared norm splits the same way.

* `applyQGate_proj` / `evalQGates_proj`: a gate (resp. gate list) whose target(s) a predicate `P` ignores commutes with `proj P`.
* `acceptWeight_eval_eq_sumBranches` / `acceptWeight_eval_single`: if `gs` is control-only on a wire list `W` (or a single wire `w`), the final acceptance weight is the sum of the branch weights.
* `stateNormSq_eq_sumBranches` / `stateNormSq_single`: the unnormalized squared norm is the sum of the branch norms.
* `applyQGate_add` / `applyQGate_smul` / `evalQGates_add` / `evalQGates_smul`: `applyQGate` and `evalQGates` are linear in the amplitudes.
* `evalQGates_stateNormSq` / `acceptWeight_branch_le`: running `gs` multiplies the squared norm by `2^hCount gs`, so a branch's acceptance weight is at most its scaled norm.

Limitations: measured wires are control-only afterwards (gates that later target a wire in `W` are out of scope); branches are indexed by predicates (conjunctions of `wireIs w b`), not by an explicit value `v`; weights stay in exact integer arithmetic (no probability-level equation is stated); `QState.add` takes `hadamards` from the first state and assumes both states have the same scale.

## Stage 1: Shor number theory (`ShorNumberTheory.lean`)

Classical post-processing core of Shor's algorithm, with zero external dependencies. This does not prove `UniformBQP Factoring`; that remains a hypothesis of `factoring_search_of_p_eq_bqp` and `factoring_search_prime_and_queries`. Later planned stages cover splitting density, real QFT, circuits, and a uniform DTM.

* Euclid / Bézout: `egcdAux` is the extended Euclidean algorithm. `egcdAux_spec` proves it returns a greatest common divisor `d` of `a` and `b` together with Bézout coefficients (`d = x·a + y·b` in `Int`). `euclid_lemma`: if `gcd(a, b) = 1` and `a` divides `b·c`, then `a` divides `c`.
* `shor_split_of_even_order`: if `N ≥ 2`, `a^(2m) ≡ 1 (mod N)`, `a^m ≢ 1 (mod N)` and `a^m ≢ −1 (mod N)` (written `a^m % N ≠ N − 1`), then `g = gcd(a^m − 1, N)` is a nontrivial divisor of `N` (`2 ≤ g < N` and `g ∣ N`). The lemma does not require the order to be minimal, or `gcd(a, N) = 1`.
* `legendre_convergent`: if `q > 0`, `b > 0`, `gcd(a, b) = 1` and `2·b·|p·b − a·q| < q` (the integer form of `|p/q − a/b| < 1/(2b²)`), then `(a, b)` equals the continuants `(h, k)` of some nonempty prefix of the continued-fraction expansion `cfTerms p q`.
