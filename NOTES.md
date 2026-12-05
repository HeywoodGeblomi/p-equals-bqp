# Notes on version one

These notes record the status of the equivalence between the sparse-Hadamard conjecture and uniform P = BQP, as proved in this repository after the log-Hadamard uniformity work and the later docstring cleanup had both landed on the main branch.

## The equivalence

The theorem sparseHadamard_iff_P_eq_BQP, in the LogHUniform development, states that within this repository's circuit and uniformity model the sparse-Hadamard conjecture is equivalent to uniform P = BQP.

In one direction, the conjecture implies that the two classes are equal: if every uniform-BQP language has a deciding family of the kind the conjecture asks for, then that language is already in uniform P. The opposite inclusion, that uniform P is contained in uniform BQP, is already proved on its own and does not depend on the conjecture.

In the other direction, uniform P = BQP implies the conjecture. Every language in uniform P already has a P-uniform polynomial-size deciding quantum family with no Hadamard gates at all, namely the image of its classical family under the classical-to-quantum compiler, which replaces each NAND with a short Toffoli-and-X sequence and introduces no Hadamards. A Hadamard-free family is a special case of a family with only logarithmically many Hadamards.

The model is P-uniform polynomial-size circuit families. Classical families use NAND-style reversible-ready gates. Quantum families use the gate set of X, CNOT, Toffoli, and Hadamard, with exact integer amplitudes and the usual two-thirds and one-third acceptance thresholds. Uniformity means that a polynomial-time multi-tape deterministic Turing machine, given a unary encoding of n, emits the canonical encoding of the nth circuit.

## Axioms

The equivalence depends only on the three standard Lean classical axioms: propositional extensionality (propext), classical choice, and quotient soundness (Quot.sound). It uses no other axioms and no external libraries.

## The open conjecture

The sparse-Hadamard conjecture itself remains open. It asserts that every language in uniform BQP has some P-uniform polynomial-size deciding quantum circuit family whose number of Hadamard gates grows at most logarithmically in the input length (a constant times the base-two logarithm of n, plus a constant). It does not claim that every deciding family of such a language already has this few Hadamards, only that some equivalent family does. A stronger "every deciding family" version is false and is not the conjecture. Proving the conjecture would immediately yield uniform P = BQP in this model, via the equivalence above. Nothing in the repository proves either statement.

## The closed Turing-machine gap

An earlier engineering obligation, written as SimAcceptTMGap, asked for a proof that a P-uniform polynomial-size log-Hadamard family deciding a language already places that language in uniform P. Uniform P here is circuit uniformity, not mere decidability by a Turing machine, so a machine that only accepted or rejected the language would not have sufficed. What was required was a quantum-to-classical circuit compiler.

That gap is now closed, with no extra hypotheses. A direct oblivious path-sum compiler produces a classical circuit that agrees with the path-sum acceptance test and has polynomial size on log-Hadamard families. A polynomial-time register-and-counter machine, the emitter, writes out that compiled circuit and is realized as a multi-tape deterministic Turing machine. Filling the uniformity field of the compiler discharges the gap, so the equivalence stands with no remaining engineering assumption.

## What is not proved

This does not prove P = BQP: the conjecture is still open. There is no quantum Fourier transform, period-finding, or Shor circuit construction here. Stage 1 of the number-theoretic post-processing (the Euclidean algorithm, the even-order splitting lemma, and a continued-fraction recovery lemma) is in the repository. Stage 2, the claim that at least half of the good bases split a general composite N, is not. Partial local work has checked that density for the small cases N = 15, 21, and 35, but the general density bound remains open.
