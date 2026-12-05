import SparseHadamard

/-!
# Refining `SimAcceptTMGap` (status: CLOSED, proved unconditionally)

`UniformP` in this repo is *circuit* uniformity: `L ∈ UniformP` needs a classical circuit
family whose encodings a `MultiTapeDTM` emits from `1^n` in polynomial time
(`PUniformClassical`). So closing `SimAcceptTMGap` needs a quantum-to-classical *circuit
compiler* that (i) is semantically correct against `simAccept`, (ii) has polynomial size on
log-Hadamard families, and (iii) is realized by a polynomial-time stream transducer on circuit
encodings (like `compileMachine` for the opposite direction). A TM that merely *decides* `L`
would not suffice: the repo has no TM-to-circuit (Cook–Levin / tableau) theorem either.

This file packages those three obligations as `LogHCompiler` and proves (all PROVED):

* `simAcceptTMGap_of_compiler : Nonempty LogHCompiler → SimAcceptTMGap`
* `sparseHadamard_iff_P_eq_BQP_of_compiler : Nonempty LogHCompiler →
    (SparseHadamardConjecture ↔ P_eq_BQP_uniform)`
* `logHadamard_in_P_nonUniform_of_compiler`: obligations (i) + (ii) alone give `P/poly`.

The non-uniform half `LogHCircuitCompiler` is constructed in `LogHadamardCompiler.lean`
(`LHC.logHCircuitCompiler`, PROVED). The `uniform` field of `LogHCompiler`, i.e. a
polynomial-time `MultiTapeDTM` transducer emitting the compiled circuit with its step bound, is
PROVED in `LogHUniform.lean` (`LogHUniform.compile_pUniform`, `LogHUniform.logHCompiler`), so
`LogHUniform.simAcceptTMGap : SimAcceptTMGap` holds with no extra hypotheses, and
`LogHUniform.sparseHadamard_iff_P_eq_BQP : SparseHadamardConjecture ↔ P_eq_BQP_uniform` is
unconditional. This does not prove `P = BQP`: `SparseHadamardConjecture` itself remains OPEN.
-/

namespace PvsBQP

/-- Non-uniform part of the compiler: correctness and polynomial size on log-H families. -/
structure LogHCircuitCompiler where
  compile : {n : Nat} → QuantumCircuit n → ClassicalCircuit n
  correct : ∀ {n : Nat} (c : QuantumCircuit n) (x : Bits n),
    evalClassical (compile c) x = simAccept c x
  size : ∀ f : QuantumFamily,
    PolyBounded (fun n => (f n).ancillas) → PolyBounded (fun n => (f n).gates.length) →
    LogHadamard f →
    PolyBounded (fun n => (compile (f n)).ancillas) ∧
      PolyBounded (fun n => (compile (f n)).gates.length)

/-- Full compiler: the non-uniform part plus P-uniformity preservation (a polynomial-time
    `MultiTapeDTM` transducer on circuit encodings). Constructed as
    `LogHUniform.logHCompiler` in `LogHUniform.lean` (PROVED). -/
structure LogHCompiler extends LogHCircuitCompiler where
  uniform : ∀ f : QuantumFamily, Uniformity.pUniform.quantum f →
    PolyBounded (fun n => (f n).ancillas) → PolyBounded (fun n => (f n).gates.length) →
    LogHadamard f → Uniformity.pUniform.classical (fun n => compile (f n))

theorem decidesClassical_of_compiler (C : LogHCircuitCompiler) {f : QuantumFamily} {L : Language}
    (hD : DecidesQuantum f L) : DecidesClassical (fun n => C.compile (f n)) L := by
  intro x
  rw [C.correct, simAccept_iff]
  constructor
  · exact (hD x).1
  · intro ha
    apply Classical.byContradiction
    intro hn
    exact accepts_not_rejects _ _ ha ((hD x).2 hn)

/-- **PROVED.** Correctness + polynomial size give `P/poly` for log-Hadamard BQP families. -/
theorem logHadamard_in_P_nonUniform_of_compiler (C : LogHCircuitCompiler) {f : QuantumFamily}
    {L : Language} (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) (hD : DecidesQuantum f L)
    (hLog : LogHadamard f) : P Uniformity.nonUniform L :=
  ⟨fun n => C.compile (f n), trivial, (C.size f hAnc hGates hLog).1,
    (C.size f hAnc hGates hLog).2, decidesClassical_of_compiler C hD⟩

/-- **PROVED.** A full compiler closes `SimAcceptTMGap`. -/
theorem simAcceptTMGap_of_compiler (h : Nonempty LogHCompiler) : SimAcceptTMGap := by
  obtain ⟨C⟩ := h
  intro f L hU hAnc hGates hD hLog
  exact ⟨fun n => C.compile (f n), C.uniform f hU hAnc hGates hLog,
    (C.size f hAnc hGates hLog).1, (C.size f hAnc hGates hLog).2,
    decidesClassical_of_compiler C.toLogHCircuitCompiler hD⟩

/-- **PROVED (given a compiler; one exists: `LogHUniform.logHCompiler`).** -/
theorem sparseHadamard_iff_P_eq_BQP_of_compiler (h : Nonempty LogHCompiler) :
    SparseHadamardConjecture ↔ P_eq_BQP_uniform :=
  sparseHadamard_iff_P_eq_BQP (simAcceptTMGap_of_compiler h)

end PvsBQP
