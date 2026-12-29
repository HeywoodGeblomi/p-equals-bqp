# p-equals-bqp

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25728510.svg)](https://doi.org/10.5281/zenodo.25728510)

Self-contained Lean 4 formalization built around two verified pillars:

(a) **`P ⊆ BQP` and uniform Shor factoring.** The `P ⊆ BQP` inclusion (including concrete P-uniformity) and Shor's factoring algorithm, culminating in an unconditional proof that the decision version of factoring is in P-uniform `BQP` (`factoringInUniformBQP : FactoringInUniformBQPOpen`, bridged to the `Properties.lean` encoding as `factoring_in_uniform_bqp : UniformBQP PvsBQP.Factoring`).

(b) **A verified P-uniform quantum circuit optimizer and classical-simulability frontier.** Gottesman–Knill stabilizer simulation of Toffoli-free circuits (`CliffordUniform.toffoliFree_in_uniformP`), bounded-Toffoli simulation (`LogToffoliUniform.logToffoli_in_uniformP`), bounded-Hadamard simulation (`LogHUniform`), and verified P-uniform circuit-reduction passes through the 5-state Z/X-basis slice `PropZXUniform`, live stabilizer-tableau-guided Toffoli elimination (`TableauToffoliUniform`), Bravyi–Gosset-style stabilizer-rank / sum-of-Cliffords decomposition of Toffoli gates (`StabRankCore`, `StabRankUniform`), Markov–Shi bounded-cutwidth tensor-network simulation (`CutwidthCore`, `CutwidthUniform`), Valiant–Terhal–DiVincenzo matchgate / free-fermion simulation (`MatchgateCore`, `MatchgateUniform`), permutation-invariant / Dicke-subspace simulation (`SymSubspaceCore`, `SymSubspaceUniform`), Heisenberg-picture sparse Pauli propagation (`HeisenbergCore`, `HeisenbergUniform`), bounded-excitation / Hamming-weight-`≤ 2` subspace simulation (`ExcitationCore`, `ExcitationUniform`), Markov–Shi bounded-treewidth contraction (`TreewidthCore`, `TreewidthUniform`), and the unified seven-pillar frontier (`UnifiedFrontier`), which combines those seven pillars into one `UniformP` capstone and one cumulative open residual. See [Verified Classical-Simulability Frontier & Uniform Circuit Reductions](#verified-classical-simulability-frontier--uniform-circuit-reductions).

It also states the open question `P_eq_BQP_uniform` formally. The development has zero external dependencies and zero `sorry`, and uses only the standard axioms `{propext, Classical.choice, Quot.sound}`.

**No `P = BQP` claim is made.** `P_eq_BQP_uniform` remains explicitly **Open**.

## Status at a Glance

| Statement | Module | Status |
|---|---|---|
| `p_subset_bqp : P U ⊆ BQP U` for every `Uniformity` | `PvsBQP.lean` | Proved |
| `uniform_p_subset_bqp : UniformP ⊆ UniformBQP` | `UniformPvsBQP.lean` | Proved |
| `good_base_density : unitCount N ≤ 2 * goodCount N` (Stage 2) | `ShorDensity.lean` | Proved |
| `stage3_amplified : Stage3AmplifiedOpen` (Stage 3, abstract `U`) | `Stage3Amplified.lean` | Proved |
| `stage3_amplified_clean` (Stage 3 against the clean-ancilla spec) | `Stage3Clean.lean` | Proved |
| `modMulCircuit : ModMulCircuitOpen` (general-`N` modular multiplier) | `Stage4MulCircuit.lean` | Proved |
| `stage4_random_base_single_run` (random-base single-run factoring bound) | `Stage4BaseSelect.lean` | Proved |
| `factoringFamily_decides : DecidesQuantum factoringFamily FactoringLang` | `Stage4FactoringFamily.lean` | Proved |
| `factoringLang_in_nonUniform_BQP : BQP Uniformity.nonUniform FactoringLang` | `Stage4FactoringFamily.lean` | Proved |
| `factoringFamily_pUniform : PUniformQuantum factoringFamily` | `Stage4RMEmitFactoring.lean` | Proved |
| `factoringInUniformBQP : FactoringInUniformBQPOpen` | `Stage4RMEmitFactoring.lean` | Proved |
| `factoring_in_uniform_bqp : UniformBQP PvsBQP.Factoring` | `Stage4FactoringBridge.lean` | Proved |
| `LogHUniform.sparseHadamard_iff_P_eq_BQP : SparseHadamardConjecture ↔ P_eq_BQP_uniform` | `LogHUniform.lean` | Proved (unconditional) |
| `LogHUniform.hfree_puniform_bqp_in_uniformP` (P-uniform Hadamard-free families decide languages in `UniformP`) | `LogHUniform.lean` | Proved |
| `CliffordUniform.toffoliFree_in_uniformP` (Gottesman–Knill: P-uniform Toffoli-free families) | `CliffordUniform.lean` | Proved |
| `LogToffoliUniform.logToffoli_in_uniformP` (P-uniform `O(log n)`-Toffoli families, any Hadamard count) | `LogToffoliUniform.lean` | Proved |
| `InterferenceAttack.splitLogToffoli_in_uniformP` (P-uniform families with `O(log n)` Toffolis after the first Hadamard) | `InterferenceAttackUniform.lean` | Proved |
| `InterferenceAttack.not_logToffoliConjecture : ¬ LogToffoliConjecture` | `InterferenceAttackUniform.lean` | Proved (refutation) |
| `ReduceHUniform.reduceH_pUniform`, `ReduceHUniform.reduced_logHadamard_in_uniformP_direct` | `ReduceHUniform.lean` | Proved |
| `FinalInterferenceAttack.normalizeConeH_pUniform` (backward light-cone pruning + `reduceH`) | `FinalInterferenceAttackUniform.lean` | Proved |
| `NormalizeConeHTUniform.normalizeConeHT_pUniform` | `NormalizeConeHTUniform.lean` | Proved |
| `PropBasisUniform.normalizeConeBasisHT_pUniform` (known-basis `\|0⟩`/`\|1⟩` propagation) | `PropBasisUniform.lean` | Proved |
| `CommuteCancelUniform.normalizeConeCommute_pUniform` (commuting cancellation) | `CommuteCancelUniform.lean` | Proved |
| `CascadeUniform.normalizeConeCascade_pUniform` (cascaded commuting cancellation) | `CascadeUniform.lean` | Proved |
| `PropPlusUniform.normalizeConePlus_pUniform` (4-state `\|0⟩`/`\|1⟩`/`\|+⟩` propagation) | `PropPlusUniform.lean` | Proved |
| `PropZXUniform.normalizeConeZX_pUniform` (5-state `\|0⟩`/`\|1⟩`/`\|+⟩`/`\|-⟩` propagation) | `PropZXUniform.lean` | Proved |
| `PropZXUniform.normalizedConeZXCoreCompression_iff_P_eq_BQP : NormalizedConeZXCoreCompressionOpen ↔ P_eq_BQP_uniform` | `PropZXUniform.lean` | Proved (equivalence; the residual is open) |
| `TableauToffoliCore.tableauElim_runQuantum` (live stabilizer-tableau-guided Toffoli elimination preserves the state vector exactly) | `TableauToffoliCore.lean` | Proved |
| `TableauToffoliUniform.tableauElim_pUniform`, `TableauToffoliUniform.normalizeConeTableau_pUniform` (live stabilizer-tableau-guided Toffoli elimination) | `TableauToffoliUniform.lean` | Proved |
| `TableauToffoliUniform.coneTableauWitnessFamily_strict_separation` (entangled Bell-pair witness separating `normalizeConeTableau` from `normalizeConeZX`) | `TableauToffoliUniform.lean` | Proved |
| `TableauToffoliUniform.normalizedConeTableauCoreCompression_iff_P_eq_BQP : NormalizedConeTableauCoreCompressionOpen ↔ P_eq_BQP_uniform` | `TableauToffoliUniform.lean` | Proved (equivalence; the residual is open) |
| `StabRankCore.applyQGate_toffoli_eq_add_projZ` (exact 2-term Toffoli = Z-projector + `CNOT` decomposition), `StabRankCore.stabRankDecomp_length_le` (`≤ 2^k` stabilizer-rank bound), `StabRankCore.stabRankDecomp_eval_sum`, `StabRankCore.stabRankDecomp_toffoliFree` | `StabRankCore.lean` | Proved |
| `StabRankCore.stabSplitSimExp_accept_reject` (exact BQP decision from the sum of `2^s` Gottesman–Knill Clifford branches) | `StabRankCore.lean` | Proved |
| `StabRankUniform.compileStabSplit_correct`, `StabRankUniform.compileStabSplit_pUniform` (oblivious classical stabilizer-split compiler, P-uniform via the `srEmitter` `BitArrayRM` emitter) | `StabRankUniform.lean` | Proved |
| `StabRankUniform.logStabSplit_in_uniformP`, `StabRankUniform.normalizeConeTableau_logStabSplit_in_uniformP` (P-uniform `LogStabSplit` families, also after `normalizeConeTableau`) | `StabRankUniform.lean` | Proved |
| `StabRankUniform.stabRankWitnessFamily_strict_separation` (`\|+⟩`-controlled witness separating `LogStabSplit` from `normalizeConeTableau` and all 8 prior normalizers; stabilizer rank 2) | `StabRankUniform.lean` | Proved |
| `StabRankUniform.stabRankCoreCompression_iff_P_eq_BQP : StabRankCoreCompressionOpen ↔ P_eq_BQP_uniform` | `StabRankUniform.lean` | Proved (equivalence; the residual is open) |
| `CutwidthCore.dmRunAt_eq_redDMOfState`, `CutwidthCore.cutwidthSimAccept_iff_accepts`, `CutwidthCore.cutwidthSimAccept_false_of_rejects` (exact bounded-cutwidth reduced-density-matrix contraction and BQP decision) | `CutwidthCore.lean` | Proved |
| `CutwidthUniform.compileCutwidth_correct`, `CutwidthUniform.compileCutwidth_size_poly`, `CutwidthUniform.compileCutwidth_pUniform` (classical cutwidth compiler, P-uniform via the `cwEmitter` emitter) | `CutwidthUniform.lean` | Proved |
| `CutwidthUniform.logCutwidth_in_uniformP`, `CutwidthUniform.normalizeConeTableau_logCutwidth_in_uniformP` (P-uniform `LogCutwidth` families, also after `normalizeConeTableau`) | `CutwidthUniform.lean` | Proved |
| `CutwidthUniform.cutwidthWitnessFamily_strict_separation` (cutwidth ≤ 4, yet the adaptive stabilizer decomposition `stabRankDecomp` has exactly 2^(n+2) branches) | `CutwidthUniform.lean` | Proved |
| `CutwidthUniform.cutwidthCoreCompression_iff_P_eq_BQP : CutwidthCoreCompressionOpen ↔ P_eq_BQP_uniform` | `CutwidthUniform.lean` | Proved (equivalence; the residual is open) |
| `MatchgateCore.runCovMat_eq_covMat`, `MatchgateCore.parseMatchgate_opsGates`, `MatchgateCore.matchgateAcceptWeight_eq`, `MatchgateCore.matchgateSimAccept_iff_accepts`, `MatchgateCore.matchgateSimAccept_false_of_rejects` (exact integer Majorana covariance evolution and BQP decision) | `MatchgateCore.lean` | Proved |
| `MatchgateUniform.compileMatchgate_correct`, `MatchgateUniform.compileMatchgate_size_poly`, `MatchgateUniform.compileMatchgate_pUniform` (classical matchgate compiler, polynomial size and P-uniform) | `MatchgateUniform.lean` | Proved |
| `MatchgateUniform.matchgate_in_uniformP`, `MatchgateUniform.normalizeConeTableau_matchgate_in_uniformP` (P-uniform canonical matchgate families, also after `normalizeConeTableau`) | `MatchgateUniform.lean` | Proved |
| `MatchgateUniform.matchgateWitnessFamily_strict_separation` (canonical matchgate family with cutwidth ≥ n, while the adaptive stabilizer decomposition `stabRankDecomp` has ≥ 2^(n+2) branches) | `MatchgateUniform.lean` | Proved |
| `MatchgateUniform.matchgateCoreCompression_iff_P_eq_BQP : MatchgateCoreCompressionOpen ↔ P_eq_BQP_uniform` | `MatchgateUniform.lean` | Proved (equivalence; the residual is open) |
| `SymSubspaceCore.runSymOps_eq_evalVec`, `SymSubspaceCore.parseSymOps_opsGates`, `SymSubspaceCore.acceptWeight_runQuantum_sym`, `SymSubspaceCore.symSubspaceSimAccept_iff_accepts`, `SymSubspaceCore.symSubspaceSimAccept_false_of_rejects` (exact integer bi-symmetric Dicke-sector evolution and BQP decision) | `SymSubspaceCore.lean` | Proved |
| `SymSubspaceUniform.compileSymSubspace_correct`, `SymSubspaceUniform.compileSymSubspace_size_poly`, `SymSubspaceUniform.compileSymSubspace_pUniform` (classical permutation-invariant / Dicke-subspace compiler, polynomial size and P-uniform) | `SymSubspaceUniform.lean` | Proved |
| `SymSubspaceUniform.symSubspace_in_uniformP`, `SymSubspaceUniform.normalizeConeTableau_symSubspace_in_uniformP` (P-uniform canonical permutation-invariant families, also after `normalizeConeTableau`) | `SymSubspaceUniform.lean` | Proved |
| `SymSubspaceUniform.symSubspaceWitnessFamily_triple_separation` (canonical permutation-invariant family outside `IsMatchgateFamily`, with cutwidth ≥ n+3, while the adaptive stabilizer decomposition `stabRankDecomp` has ≥ 2^(n+1) branches) | `SymSubspaceUniform.lean` | Proved |
| `SymSubspaceUniform.symSubspaceCoreCompression_iff_P_eq_BQP : SymSubspaceCoreCompressionOpen ↔ P_eq_BQP_uniform` | `SymSubspaceUniform.lean` | Proved (equivalence; the residual is open) |
| `HeisenbergCore.obsExp_heisenbergProp`, `HeisenbergCore.heisenbergProp_length_le`, `HeisenbergCore.heisenbergSimExp_eq`, `HeisenbergCore.heisenbergSimAccept_iff_accepts`, `HeisenbergCore.heisenbergPrune_toffoliCount`, `HeisenbergCore.heisenbergPrune_decides`, `HeisenbergCore.heisenbergMaskPrune_eq_heisenbergPrune` (exact backward sparse Pauli propagation, active-split pruning, and the sign-free mask tracker) | `HeisenbergCore.lean` | Proved |
| `HeisenbergUniform.compileHeisenberg_correct`, `HeisenbergUniform.compileHeisenberg_size_poly`, `HeisenbergUniform.compileHeisenberg_pUniform` (classical Heisenberg-pruning compiler, polynomial size and P-uniform for `LogHeisenbergSplit` families) | `HeisenbergUniform.lean` | Proved |
| `HeisenbergUniform.heisenberg_in_uniformP`, `HeisenbergUniform.normalizeConeTableau_heisenberg_in_uniformP` (P-uniform `LogHeisenbergSplit` families, also after `normalizeConeTableau`) | `HeisenbergUniform.lean` | Proved |
| `HeisenbergUniform.heisenbergWitnessFamily_quadruple_separation` (P-uniform polynomial-size family with 0 active Heisenberg splits, outside `LogStabSplit`, `LogCutwidth`, `IsMatchgateFamily` and `IsSymSubspaceFamily`, with cutwidth ≥ n+4) | `HeisenbergUniform.lean` | Proved |
| `HeisenbergUniform.heisenbergCoreCompression_iff_P_eq_BQP : HeisenbergCoreCompressionOpen ↔ P_eq_BQP_uniform` | `HeisenbergUniform.lean` | Proved (equivalence; the residual is open) |
| `ExcitationCore.parseExcOps_opsGates`, `ExcitationCore.evalExcOps_correct`, `ExcitationCore.excAcceptWeight_eq`, `ExcitationCore.excState_amp_bound`, `ExcitationCore.excitationSimAccept_iff_accepts` (exact `O(m²)` bounded-excitation / Hamming-distance-`≤ 2` integer simulation and BQP decision) | `ExcitationCore.lean` | Proved |
| `ExcitationUniform.compileExcitation_correct`, `ExcitationUniform.compileExcitation_size_poly`, `ExcitationUniform.compileExcitation_pUniform` (classical bounded-excitation compiler, polynomial size and P-uniform) | `ExcitationUniform.lean` | Proved |
| `ExcitationUniform.excitation_in_uniformP`, `ExcitationUniform.normalizeConeTableau_excitation_in_uniformP` (P-uniform canonical bounded-excitation families, also after `normalizeConeTableau`) | `ExcitationUniform.lean` | Proved |
| `ExcitationUniform.excitationWitnessFamily_quadruple_separation` (P-uniform linear-size canonical bounded-excitation family deciding the empty language, outside `LogStabSplit`, `LogCutwidth`, `IsMatchgateFamily` and `IsSymSubspaceFamily`, with cutwidth ≥ n+4) | `ExcitationUniform.lean` | Proved |
| `ExcitationUniform.excitationCoreCompression_iff_P_eq_BQP : ExcitationCoreCompressionOpen ↔ P_eq_BQP_uniform` | `ExcitationUniform.lean` | Proved (equivalence; the residual is open) |
| `TreewidthCore.treewidth_le_cutwidth`, `TreewidthCore.twTableAt_eq_redDMOfState`, `TreewidthCore.twTableAt_natAbs_le`, `TreewidthCore.treewidthAcceptWeight_eq`, `TreewidthCore.treewidthSimAccept_iff_accepts` (contraction treewidth ≤ cutwidth for every circuit; exact integer contraction and BQP decision) | `TreewidthCore.lean` | Proved |
| `TreewidthUniform.logTreewidth_of_logCutwidth` (`LogCutwidth f → LogTreewidth f`) | `TreewidthUniform.lean` | Proved |
| `TreewidthUniform.compileTreewidth_correct`, `TreewidthUniform.compileTreewidth_size_poly`, `TreewidthUniform.compileTreewidth_pUniform` (classical bounded-treewidth compiler; polynomial size and P-uniform for `LogTreewidth` families) | `TreewidthUniform.lean` | Proved |
| `TreewidthUniform.treewidth_in_uniformP`, `TreewidthUniform.normalizeConeTableau_treewidth_in_uniformP` (P-uniform logarithmic-treewidth families, also after `normalizeConeTableau`) | `TreewidthUniform.lean` | Proved |
| `TreewidthUniform.treewidthWitnessFamily_quadruple_separation` (linear-size `LogTreewidth` family deciding the all-accept language, treewidth ≤ 3, outside `LogStabSplit`, `LogCutwidth`, `IsMatchgateFamily` and `IsSymSubspaceFamily`, with cutwidth ≥ n+2) | `TreewidthUniform.lean` | Proved |
| `TreewidthUniform.treewidthCoreCompression_iff_P_eq_BQP : TreewidthCoreCompressionOpen ↔ P_eq_BQP_uniform` | `TreewidthUniform.lean` | Proved (equivalence; the residual is open) |
| `UnifiedFrontier.sevenPillar_in_uniformP`, `UnifiedFrontier.normalizeConeTableau_sevenPillar_in_uniformP` (unified capstone: a P-uniform polynomial-size deciding family in any of the seven pillars, `InAnySevenPillar`, decides a language in `UniformP`, also after `normalizeConeTableau`) | `UnifiedFrontier.lean` | Proved |
| `UnifiedFrontier.allSevenCoreCompression_iff_P_eq_BQP : AllSevenCoreCompressionOpen ↔ P_eq_BQP_uniform` (cumulative residual excluding all seven pillars at once), with `allSevenCoreCompression_iff_symSubspaceCoreCompression`, `allSevenCoreCompression_iff_treewidthCoreCompression`, `allSevenCoreCompression_iff_excitationCoreCompression` and `allSevenCoreCompression_iff_heisenbergCoreCompression` | `UnifiedFrontier.lean` | Proved (equivalence; the residual is open) |
| `UnifiedFrontier.treewidthWitnessFamily_logHeisenbergSplit`, `UnifiedFrontier.treewidthWitnessFamily_not_isExcitationFamily` (the original `treewidthWitnessFamily` is `LogHeisenbergSplit` but not `IsExcitationFamily`) | `UnifiedFrontier.lean` | Proved |
| `UnifiedFrontier.treewidthSextupleWitnessFamily_sextuple_separation` (refined `LogTreewidth` witness `treewidthSextupleWitnessFamily`, treewidth ≤ 4, deciding the all-accept language, outside `LogStabSplit`, `LogCutwidth`, `IsMatchgateFamily`, `IsSymSubspaceFamily`, `LogHeisenbergSplit` and `IsExcitationFamily`) | `UnifiedFrontier.lean` | Proved |
| `NonTrivialWitnesses.parityTreewidthSextupleWitness_sextuple_separation`, `NonTrivialWitnesses.nonTrivial_sextuple_separation_exists` (P-uniform `LogTreewidth` witness `parityTreewidthSextupleWitness`, treewidth ≤ 4, deciding the non-trivial parity language `ParityLang` exactly, outside the other six pillars; `UniformP ParityLang`) | `NonTrivialWitnesses.lean` | Proved |
| `P_eq_BQP_uniform` (`UniformP = UniformBQP`) | `Properties.lean` | **Open** |
| `SparseHadamardConjecture` (equivalent to `P_eq_BQP_uniform`) | `SparseHadamard.lean` | **Open** |
| `ForrelationClassicalSimulationHard`, `ForrelationNoPolySizeSimulation` | `Forrelation.lean` | **Open** (statement drafts, nothing proved) |
| `AncillaFreeObstructionOpen` (ancilla-free parity obstruction; unused) | `Stage4Interface.lean` | Not formalized |
| `CtrlUInCircuitUnboundedOpen` (unbounded-`j` in-circuit controlled multiplier; unused) | `Stage4InCircuit.lean` | Deferred |

Here `FactoringInUniformBQPOpen` is defined as `BQP Uniformity.pUniform FactoringLang` (`Stage4Interface.lean`), and `PUniformQuantum f` means that `fun n => encodeQuantumCircuit (f n)` is `PolyTimeComputable` (`UniformPvsBQP.lean`). `FactoringLang` is the decision language on the self-delimiting encoding `pairBits N k` (`Stage4Interface.lean`). The language `Factoring` in `Properties.lean` uses a different pair encoding (`encodePairBits`, decoded by `decodePairBits`: `N` written with doubled bits `00`/`11`, delimiter `01`, then `K`, with arbitrary trailing `false` bits allowed in both `N` and `K`). The bridge from `Stage4.FactoringLang` to `Properties.Factoring` is closed by `PvsBQP.Stage4.FactoringBridge.factoring_in_uniform_bqp : PvsBQP.UniformBQP PvsBQP.Factoring` (`Stage4FactoringBridge.lean`), which handles those arbitrary trailing `false` bits in both `N` and `K`. Supporting theorems in the same module: `propFactoringFamily_decides`, `propFactoringFamily_ancillas_poly`, `propFactoringFamily_gates_poly`, and `propFactoringFamily_pUniform`.

## Model & Uniformity

* **Classical circuits (`P`)**: Uniform polynomial-size families of NAND-style reversible-ready gates (`ClassicalGate`) over `n` input wires plus polynomially many zero-initialized ancillas.
* **Quantum circuits (`BQP`)**: Uniform polynomial-size families over the universal `{X, CNOT, Toffoli, H}` gate set (Shi 2002 / Aharonov 2003), with exact dyadic amplitudes `amp / (√2)^hadamards` and bounded-error acceptance thresholds (`≥ 2/3` / `≤ 1/3`) expressed in exact integer arithmetic.
* **Uniformity (`Uniformity`)**: Parameterized uniformity interface. `Uniformity.pUniform` is concrete P-uniformity: a finite-state multi-tape DTM over standard 3-symbol work tapes (`Option Bool`) outputs the canonical encoding of the circuit `f n` from unary `1^n` in polynomially many steps. Compiling a classical family to a quantum family (`NAND ↦ [Toffoli, X]`) is realized by `compileMachine`, a proved `(k + 1)`-tape wrapper that preserves this uniformity. `Uniformity.nonUniform` (every family allowed) instantiates `P/poly ⊆ BQP/poly`.

## How to Verify

Toolchain: `leanprover/lean4:v4.35.0` (`lean-toolchain`). From the repository root, run the same commands that CI runs:

```bash
python3 scripts/check_full_closure.py
lake build FullClosure
python3 scripts/check_axioms.py
python3 scripts/check_no_sorry.py
bash scripts/replay_dual_kernel.sh
```

* **Full closure:** [`FullClosure.lean`](FullClosure.lean) imports `NonTrivialWitnesses` together with the six libraries that sat outside that closure (`Forrelation`, `Stage3CleanWitness`, `Stage4RMEmitParseFull`, `Stage4RMEmitPostProcUnified`, `Stage4RMEmitSweep`, `Stage4RMEmitSweepCore`). `scripts/check_full_closure.py` checks that this umbrella covers all 148 original declared libraries.
* **Build:** `defaultTargets` in `lakefile.toml` lists those 148 libraries plus the `FullClosure` umbrella, so a bare `lake build` builds every declared library. CI builds `FullClosure`, which pulls in the whole import closure.
* **Axioms:** `scripts/check_axioms.py` checks that all key theorems it lists (Stage 4 plus the classical-simulation and circuit-reduction modules, including the previously uncovered roots) depend only on axioms within `{propext, Classical.choice, Quot.sound}`.
* **No sorry:** `scripts/check_no_sorry.py` checks for zero `sorry` / `admit` / `native_decide` in code across every root `*.lean` file.
* **Dual-kernel replay:** `scripts/replay_dual_kernel.sh` rebuilds `FullClosure`, runs `leanchecker --fresh`, exports with the toolchain's `leanexport` (`lean4export` 3.1.0), and replays the export with the unmodified `nanoda_bin` 0.4.19 bundled with Lean 4.35.0. Permitted axioms are `{propext, Classical.choice, Quot.sound}`. Lean's prelude declares unused `sorryAx`; nanoda is therefore run with that unused declaration skipped, and `scripts/check_export_axioms.py` fails if any other declaration depends on `sorryAx` or on a non-standard axiom.

The CI workflow (`.github/workflows/ci.yml`) runs on pushes to, and pull requests targeting, the `stage4-modexp`, `stage4-factoring-bridge` and `main` branches, and on `workflow_dispatch`. It gates both the existing build / axiom / no-sorry checks and a full-closure dual-kernel replay (`leanchecker --fresh` and unmodified `leanexport` + `nanoda_bin`). The latest green CI run for the previous `main` is [CI #52396102291](https://github.com/HeywoodGeblomi/p-equals-bqp/actions/runs/52396102291) on `0aebd88` (squash-merge of PR #54, `NonTrivialWitnesses`). At `0aebd88` the repository had 148 declared `[[lean_lib]]` libraries and 148 root `.lean` files. An earlier green run is PR #52's pull-request run [CI #52245062264](https://github.com/HeywoodGeblomi/p-equals-bqp/actions/runs/52245062264) on the PR head `f3f50c4` (`UnifiedFrontier`), which was squash-merged into `main` as `b1a097a` (PR #52). The earlier green run on `main` at `4cbc72d` is [CI #52211930356](https://github.com/HeywoodGeblomi/p-equals-bqp/actions/runs/52211930356) (squash-merge of PR #51, the `TreewidthCore` / `TreewidthUniform` pillar). An earlier green run on `main` at `56213c5` is [CI #51975903369](https://github.com/HeywoodGeblomi/p-equals-bqp/actions/runs/51975903369) (push of PR #40, the `PropZXUniform` slice), and the green pull-request run for that slice is [CI #51975434611](https://github.com/HeywoodGeblomi/p-equals-bqp/actions/runs/51975434611) on the PR head `f997f05`. An earlier green run is [CI #51597768911](https://github.com/HeywoodGeblomi/p-equals-bqp/actions/runs/51597768911) on `22b7fc5`, which was merged into `main` as `d248020` via PR #23.

Independent second-kernel re-checks, using `leanchecker` and `nanoda_lib`, are recorded in [SECOND_KERNEL_VERIFICATION_9fdb7e2.md](SECOND_KERNEL_VERIFICATION_9fdb7e2.md) (`factoringInUniformBQP` and `factoringFamily_pUniform` in `Stage4RMEmitFactoring` at `9fdb7e2`) and [SECOND_KERNEL_VERIFICATION_724d2e4.md](SECOND_KERNEL_VERIFICATION_724d2e4.md) (the five `Stage4FactoringBridge` headline theorems, including `factoring_in_uniform_bqp : UniformBQP PvsBQP.Factoring`, at `724d2e4`). At `724d2e4`, `Stage4FactoringBridge` passed `leanchecker` (`--fresh` and `--from-export`) and the unmodified `nanoda_bin` 0.4.19 (single-threaded, with the unused standard-library `sorryAx` declaration skipped rather than rejected).

**Scope of the checks and separations.** Two boundaries are worth stating explicitly. (i) The earlier separation witnesses for the classical-simulation pillars decide trivial languages (the all-accept language, or the empty language in the case of `excitationWitnessFamily`). [`NonTrivialWitnesses.lean`](NonTrivialWitnesses.lean) resolves this limitation for the `LogTreewidth` separation: `parityTreewidthSextupleWitness` decides `ParityLang` (odd parity), which is non-constant at every input length `n ≥ 1`, is not determined by input length alone, and changes whenever any single input bit is flipped, while escaping the other six pillars (`parityTreewidthSextupleWitness_sextuple_separation`, `nonTrivial_sextuple_separation_exists`). Nevertheless, each separation is between the formalized syntactic criteria as defined in this repository, not between intrinsic semantic bounds such as the optimal stabilizer rank or every possible representation of a circuit. (ii) The historical independent `leanchecker` and `nanoda_bin` logs linked above recorded pillar (a) modules (`Stage4RMEmitFactoring` at `9fdb7e2` and `Stage4FactoringBridge` at `724d2e4`). CI now additionally replays the `FullClosure` umbrella, covering all 148 original libraries, with `leanchecker --fresh` and unmodified `nanoda_bin`.

## Verified Classical-Simulability Frontier & Uniform Circuit Reductions

The second pillar is a verified classical-simulability frontier: classical decision procedures for restricted quantum families, compiled by verified polynomial-time emitters so that the resulting classical families are P-uniform, together with verified P-uniform circuit-reduction ("optimizer") passes that rewrite a circuit while preserving its decision behavior. None of this proves `P = BQP`; the remaining compression statements are proved equivalent to `P_eq_BQP_uniform`, which stays open.

### Classical simulation in `UniformP`

* **Gottesman–Knill / stabilizer simulation** (`CliffordSimulation.lean`, `CliffordUniformCore.lean`, `CliffordUniform.lean`): `cliffordSimAccept` decides every Toffoli-free `{X, CNOT, H}` circuit via a stabilizer tableau (`cliffordSimAccept_iff`), with polynomial cost independent of the Hadamard count (`cliffordSimCost_poly`, `toffoliFree_bqp_classical`). The register-machine emitter `cliffordEmitter` makes the compiled classical family P-uniform, giving

  ```lean
  theorem toffoliFree_in_uniformP {L : Language} {f : QuantumFamily}
      (hU : PUniformQuantum f)
      (hAnc : PolyBounded (fun n => (f n).ancillas))
      (hGates : PolyBounded (fun n => (f n).gates.length))
      (hDec : DecidesQuantum f L)
      (hT : ∀ n, toffoliCount (f n).gates = 0) :
      UniformP L
  ```

* **Bounded Toffoli count** (`LogToffoliSimulation.lean`, `LogToffoliUniformCore.lean`, `LogToffoliUniform.lean`): an exact Heisenberg Pauli-branching simulator for the full `{X, CNOT, Toffoli, H}` gate set (`logToffoliSimAccept_iff`) whose cost is polynomial when `toffoliCount ≤ c·log₂ n + d` (`LogToffoli`), for any Hadamard count (`logToffoliSimCost_poly`, `logToffoli_bqp_classical`). With the emitter `ltEmitter`, `LogToffoliUniform.logToffoli_in_uniformP` puts every language decided by a P-uniform polynomial-size `LogToffoli` family in `UniformP`, and `logToffoliSimGap_closed` closes `LogToffoliSimGap`. `InterferenceAttack.not_logToffoliConjecture : ¬ LogToffoliConjecture` is proved, so a raw logarithmic Toffoli bound is not the right statement of the barrier; `InterferenceAttack.splitLogToffoli_in_uniformP` instead covers `SplitLogToffoli` families, those with `O(log n)` Toffolis after the first Hadamard (`postHToffoliCount`).

* **Bounded Hadamard count** (`ClassicalSimulation.lean`, `LogHadamardCompiler.lean`, `LogHUniform.lean`): the exact path-sum compiler `LHC.compile` is emitted in polynomial time on P-uniform polynomial-size log-Hadamard families (`LogHUniform.compile_pUniform`, `LogHUniform.logHCompiler : LogHCompiler`, `LogHUniform.simAcceptTMGap`). Corollaries include `LogHUniform.hfree_puniform_bqp_in_uniformP` and `ReduceHUniform.reduced_logHadamard_in_uniformP_direct` (a family whose `reduceH` normal form is `LogHadamard` decides a language in `UniformP`). `LogHUniform.sparseHadamard_iff_P_eq_BQP : SparseHadamardConjecture ↔ P_eq_BQP_uniform` is unconditional, and `SparseHadamardConjecture` remains open.

### Verified uniform circuit-reduction passes

Each pass below is proved to preserve acceptance (and hence the decided language), not to increase the gate count, and to be P-uniform: a P-uniform polynomial-size family is mapped to a P-uniform polynomial-size family. Each composed normalizer also comes with `UniformP` corollaries for the case where its output is `SplitLogToffoli` or `LogHadamard`, and with an explicit P-uniform witness family that separates it from the earlier passes.

| Pass | Normalizer | P-uniformity theorem | Module |
|---|---|---|---|
| Hadamard reduction (`reduceH`) | `reduceH` | `ReduceHUniform.reduceH_pUniform` | `SparseHadamardAttack.lean`, `ReduceHUniform.lean` |
| Backward light-cone pruning | `pruneBackwardCone`, `normalizeConeH` | `FinalInterferenceAttack.pruneBackwardCone_pUniform`, `FinalInterferenceAttack.normalizeConeH_pUniform` | `FinalInterferenceAttackCore.lean`, `FinalInterferenceAttackUniform.lean` |
| Dead-ancilla `\|0⟩`-control elimination, adjacent self-inverse cancellation, `reduceHT` | `normalizeConeHT` | `ElimZeroCtrlUniform.elimZeroCtrl_pUniform`, `CancelAdjTUniform.cancelAdjT_pUniform`, `NormalizeConeHTUniform.normalizeConeHT_pUniform` | `ElimZeroCtrlUniform.lean`, `CancelAdjTUniform.lean`, `NormalizeConeHTUniform.lean` |
| Known-basis `\|0⟩`/`\|1⟩` propagation | `propBasis`, `normalizeConeBasisHT` | `PropBasisUniform.normalizeConeBasisHT_pUniform` | `PropBasisCore.lean`, `PropBasisUniform.lean` |
| Commuting cancellation | `cancelCommuting`, `normalizeConeCommute` | `CommuteCancelUniform.normalizeConeCommute_pUniform` | `CommuteCancelCore.lean`, `CommuteCancelUniform.lean` |
| Cascaded commuting cancellation | `cancelCommutingAll`, `normalizeConeCascade` | `CascadeUniform.normalizeConeCascade_pUniform` | `CascadeCore.lean`, `CascadeUniform.lean` |
| 4-state `\|0⟩`/`\|1⟩`/`\|+⟩` propagation | `propPlus`, `normalizeConePlus` | `PropPlusUniform.normalizeConePlus_pUniform` | `PropPlusCore.lean`, `PropPlusUniform.lean` |
| 5-state `\|0⟩`/`\|1⟩`/`\|+⟩`/`\|-⟩` propagation | `propZX`, `normalizeConeZX` | `PropZXUniform.propZX_pUniform`, `PropZXUniform.normalizeConeZX_pUniform` | `PropZXCore.lean`, `PropZXUniform.lean` |
| Live stabilizer-tableau-guided Toffoli elimination | `tableauElim`, `reduceTableauCascade`, `normalizeConeTableau` | `TableauToffoliUniform.tableauElim_pUniform`, `TableauToffoliUniform.reduceTableauCascade_pUniform`, `TableauToffoliUniform.normalizeConeTableau_pUniform` | `TableauToffoliCore.lean`, `TableauToffoliUniform.lean` |

Headline results for the 5-state Z/X-basis slice (`PropZXUniform.lean`):

* `normalizeConeZX_pUniform`: `normalizeConeZX` preserves P-uniformity on polynomial-size families.
* `normalizeConeZX_splitLogToffoli_in_uniformP` and `normalizeConeZX_logH_in_uniformP`: if the `normalizeConeZX` normal form of a P-uniform polynomial-size deciding family is `SplitLogToffoli` or `LogHadamard`, the decided language is in `UniformP`.
* `coneZXWitnessFamily_strict_separation`: a P-uniform polynomial-size witness family that is not `LogHadamard`, `LogToffoli` or `SplitLogToffoli`, and stays outside those bounds after `normalizeConeH`, `normalizeConeHT`, `normalizeConeBasisHT`, `normalizeConeCommute`, `normalizeConeCascade` and `normalizeConePlus`, yet becomes both `SplitLogToffoli` and `LogHadamard` under `normalizeConeZX`, and whose language is in `UniformP`.
* `normalizedConeZXCoreCompression_iff_P_eq_BQP : NormalizedConeZXCoreCompressionOpen ↔ P_eq_BQP_uniform`.

Headline results for live stabilizer-tableau-guided Toffoli elimination (`TableauToffoliCore.lean`, `TableauToffoliUniform.lean`):

`tableauElim` runs a live stabilizer-tableau pass over the Clifford prefix of a circuit. At each `Toffoli(a, b, t)` it queries whether `±Z_a`, `±Z_b`, `±Z_a Z_b` or `+X_t` stabilizes the prefix state: it drops the Toffoli when `+Z_a`, `+Z_b`, `-Z_a Z_b` or `+X_t` stabilizes, and reduces it to a `CNOT` when `-Z_a`, `-Z_b` or `+Z_a Z_b` stabilizes (the `Z_a Z_b` cases cover entangled controls such as the Bell pairs `(|01⟩ + |10⟩)/√2` and `(|00⟩ + |11⟩)/√2`). At the first Toffoli that none of these queries reduces, it keeps that Toffoli and copies the remaining suffix unchanged. `normalizeConeTableau` is `normalizeConeZX` applied after `tableauElim`.

* `TableauToffoliCore.tableauElim_runQuantum`: `tableauElim` preserves the state vector exactly (not even a global sign flip), with `tableauElim_accepts_iff`, `tableauElim_decides` and `tableauElim_gates_le`; `normalizeConeTableau_accepts_iff` and `normalizeConeTableau_decides` give the same for the composed normalizer.
* `tableauElim_pUniform`, `reduceTableauCascade_pUniform` and `normalizeConeTableau_pUniform`: `tableauElim` and the composed normalizers preserve P-uniformity on polynomial-size families, via the bit-array register-machine emitter `tableauElimEmitter` (`tableauElimEmitter_spec`).
* `normalizeConeTableau_splitLogToffoli_in_uniformP` and `normalizeConeTableau_logH_in_uniformP`: if the `normalizeConeTableau` normal form of a P-uniform polynomial-size deciding family is `SplitLogToffoli` or `LogHadamard`, the decided language is in `UniformP` (`tableauElim_toffoliFree_in_uniformP` covers the Toffoli-free case of `tableauElim`).
* `coneTableauWitnessFamily_strict_separation`: a P-uniform polynomial-size witness family, built from entangled anti-correlated Bell-pair controls, that is not `LogHadamard`, `LogToffoli` or `SplitLogToffoli`, and stays outside those bounds after `normalizeConeH`, `normalizeConeHT`, `normalizeConeBasisHT`, `normalizeConeCommute`, `normalizeConeCascade`, `normalizeConePlus` and `normalizeConeZX` (`normalizeConeZX_coneTableauWitnessFamily`: `normalizeConeZX` leaves it unchanged), yet collapses to `[.x a2]` (0 Toffolis, 0 Hadamards) under `normalizeConeTableau` (`normalizeConeTableau_coneTableauWitnessFamily`), and whose language is in `UniformP`.
* `normalizedConeTableauCoreCompression_iff_P_eq_BQP : NormalizedConeTableauCoreCompressionOpen ↔ P_eq_BQP_uniform`, together with `normalizedConeTableauCoreCompression_iff_normalizedConeZXCoreCompression` and `normalizedConeTableauCoreCompression_iff_interleavedInterference`.

Headline results for stabilizer-rank decomposition (`StabRankCore.lean`, `StabRankUniform.lean`):

`StabRankCore` formalizes an exact integer-amplitude stabilizer-rank / sum-of-Cliffords decomposition. The identity `applyQGate_toffoli_eq_add_projZ` rewrites each `Toffoli(a, b, t)` as the sum of the `Z_a = 0` projection of the state and the `CNOT(b, t)` applied to its `Z_a = 1` projection. The adaptive decomposition `stabRankDecomp` tracks live Z-eigenvalue knowledge across Clifford gates and Z-projections. `StabRankUniform` lifts this to P-uniform classical simulation: `safeSplitWires` collects the safe Z-orthogonal Toffoli-control wires, and `LogStabSplit` means a family has `O(log n)` such wires whose conditioning eliminates every Toffoli in every Clifford branch. `compileStabSplit` is the oblivious classical circuit that sums the `2^s` Gottesman–Knill branch expectations, and the `BitArrayRM` emitter `srEmitter` (`srEmitter_spec`) computes it in polynomial time.

* `StabRankCore.applyQGate_toffoli_eq_add_projZ`: the exact 2-term Toffoli-projector identity, with no scaling blowup.
* `StabRankCore.stabRankDecomp_eval_sum` and `StabRankCore.stabRankDecomp_toffoliFree`: summing the branches of `stabRankDecomp c` reproduces `runQuantum c x` exactly, and every branch is Toffoli-free. `stabRankDecomp_length_le` bounds the number of branches by `2^k` for `k` Toffolis, strictly below the `4^k` Pauli-branching count for `k ≥ 1` (`two_pow_lt_four_pow`).
* `StabRankCore.stabSplitSimExp_accept_reject`: when every branch of `condBranches c ws` is Toffoli-free, the sign of `stabSplitSimExp` decides acceptance and rejection of `c` exactly.
* `compileStabSplit_correct` and `compileStabSplit_size_poly`: `compileStabSplit c` decides `c` exactly and has polynomial size in `n` and `2^s`.
* `compileStabSplit_pUniform`: `compileStabSplit` preserves P-uniformity on polynomial-size `LogStabSplit` families.
* `logStabSplit_in_uniformP` and `normalizeConeTableau_logStabSplit_in_uniformP`: every language decided by a P-uniform polynomial-size `LogStabSplit` family, or by one whose `normalizeConeTableau` normal form is `LogStabSplit`, is in `UniformP`.
* `stabRankWitnessFamily_strict_separation`: a P-uniform polynomial-size witness family, `[.h a0, .h a1]` followed by `4·(n + 1)` blocks `[.toffoli a0 a1 a2, .h a2]` and `[.x a2]` (so `4n + 4` Toffolis with `|+⟩` controls), that is not `LogHadamard`, `LogToffoli` or `SplitLogToffoli`, and stays outside those bounds after `normalizeConeH`, `normalizeConeHT`, `normalizeConeBasisHT`, `normalizeConeCommute`, `normalizeConeCascade`, `normalizeConePlus`, `normalizeConeZX` and `normalizeConeTableau`, yet has stabilizer rank 2 under `stabRankDecomp` (`stabRankWitnessFamily_stabRank_eq_two`) and is `LogStabSplit` (`stabRankWitnessFamily_logStabSplit`), and whose language is in `UniformP`.
* `stabRankCoreCompression_iff_P_eq_BQP : StabRankCoreCompressionOpen ↔ P_eq_BQP_uniform`, together with `stabRankCoreCompression_iff_normalizedConeTableauCoreCompression` and `stabRankCoreCompression_iff_interleavedInterference`.

### Bounded-Cutwidth Tensor-Network Simulation (`CutwidthCore.lean`, `CutwidthUniform.lean`)

`CutwidthCore` formalizes exact Markov–Shi bounded-cutwidth tensor-network contraction. At each gate, the working frontier contains the wires already touched that are still needed later (or are the output), together with the wires of the current gate; `cutwidth` is the maximum size of this frontier. `dmRunAt_eq_redDMOfState` shows that the contracted reduced density matrix is exact, and its integer entries have magnitude at most 2^h for h Hadamard gates. `CutwidthUniform` compiles this contraction into the classical circuit `compileCutwidth`, emitted in polynomial time by `cwEmitter`. `LogCutwidth` means that a family has logarithmic cutwidth: there exist constants a and b such that `cutwidth (f n) ≤ a * Nat.log2 n + b` for every n.

* `logCutwidth_in_uniformP`: every language decided by a P-uniform polynomial-size `LogCutwidth` family is in `UniformP`.
* `normalizeConeTableau_logCutwidth_in_uniformP`: the same holds when the `normalizeConeTableau` normal form of the family is `LogCutwidth`.
* `cutwidthWitnessFamily_strict_separation`: a polynomial-size witness family decides an all-accept language and has constant cutwidth ≤ 4 for every n (`cutwidthWitnessFamily_cutwidth_le`), yet it is not `LogHadamard`, `LogToffoli`, `SplitLogToffoli` or `LogStabSplit`. Its adaptive stabilizer decomposition `stabRankDecomp` has exactly 2^(n+2) branches (`cutwidthWitnessFamily_stabRank`). This is a separation between the indicated simulation criteria; it counts the branches produced by `stabRankDecomp`, not a lower bound on every possible stabilizer decomposition.
* `cutwidthCoreCompression_iff_P_eq_BQP : CutwidthCoreCompressionOpen ↔ P_eq_BQP_uniform`, together with `cutwidthCoreCompression_iff_stabRankCoreCompression`. The open residual `CutwidthCoreCompressionOpen` states that every P-uniform polynomial-size deciding family whose `normalizeConeTableau` normal form fails `SplitLogToffoli`, `LogHadamard`, `LogStabSplit` and `LogCutwidth` can be compressed to a P-uniform polynomial-size `SplitLogToffoli` family deciding the same language. This residual is not proved.

### Matchgates / Free-Fermion Simulation (`MatchgateCore.lean`, `MatchgateUniform.lean`)

`MatchgateCore` and `MatchgateUniform` form the third orthogonal classical-simulation pillar, alongside stabilizer-rank decomposition (`StabRankCore`, `StabRankUniform`) and bounded-cutwidth tensor-network contraction (`CutwidthCore`, `CutwidthUniform`). `MatchgateCore` formalizes exact Valiant–Terhal–DiVincenzo matchgate / free-fermion simulation using an integer Majorana covariance matrix. The canonical operations are `mgX`, `mgZ`, the nearest-neighbor matchgate `mgGHH`, the nearest-neighbor fermionic swap `mgFSWAP`, and the 115-gate four-qubit fermionic Householder gate `mgHouse4`. `IsMatchgateCircuit` requires the circuit to be a sequence of these operations; if it uses `mgHouse4`, it must also have an ancilla and preserve the first wire (`opsPreservesFirst`).

`runCovMat_eq_covMat` proves that the integer covariance evolution is exact up to explicit powers of two, under those conditions on `mgHouse4`. `parseMatchgate_opsGates` recovers the operations from their gates. `matchgateAcceptWeight_eq` relates the acceptance weight to the covariance computation, and `matchgateSimAccept_iff_accepts` proves that the classical decision agrees with acceptance whenever the circuit accepts or rejects under the bounded-error promise. `MatchgateUniform` compiles any circuit into the classical circuit `compileMatchgate`: `compileMatchgate_correct` proves that it evaluates to `matchgateSimAccept c (parseMatchgate c.gates) x`, while `compileMatchgate_size_poly` and `compileMatchgate_pUniform` preserve polynomial size and P-uniformity for polynomial-size families.

* `matchgate_in_uniformP`: every language decided by a P-uniform polynomial-size (ancillas and gates) `IsMatchgateFamily` is in `UniformP`.
* `normalizeConeTableau_matchgate_in_uniformP`: the same holds when the `normalizeConeTableau` normal form of the family is an `IsMatchgateFamily`.
* `matchgateWitnessFamily_strict_separation`: `matchgateWitnessFamily` is a polynomial-size canonical matchgate family (`IsMatchgateFamily`) deciding `matchgateWitnessLang`, the all-accept language, yet it is not `LogHadamard`, `LogToffoli`, `SplitLogToffoli`, `LogStabSplit` or `LogCutwidth`. For every n, its cutwidth is at least n, and its adaptive stabilizer decomposition `stabRankDecomp` has at least 2^(n+2) branches. This is a separation between the indicated simulation criteria; the branch count concerns the decomposition produced by `stabRankDecomp`, not a lower bound on the intrinsic stabilizer rank or on every possible stabilizer decomposition.
* `matchgateCoreCompression_iff_P_eq_BQP : MatchgateCoreCompressionOpen ↔ P_eq_BQP_uniform`, together with `matchgateCoreCompression_iff_cutwidthCoreCompression : MatchgateCoreCompressionOpen ↔ CutwidthCoreCompressionOpen`. The open residual `MatchgateCoreCompressionOpen` states that every P-uniform polynomial-size deciding family whose `normalizeConeTableau` normal form fails `SplitLogToffoli`, `LogHadamard`, `LogStabSplit`, `LogCutwidth` and `IsMatchgateFamily` can be compressed to a P-uniform polynomial-size `SplitLogToffoli` family deciding the same language. This residual is not proved, and `P_eq_BQP_uniform` remains explicitly **Open**.

### Permutation-Invariant / Dicke Subspace Simulation (`SymSubspaceCore.lean`, `SymSubspaceUniform.lean`)

`SymSubspaceCore` and `SymSubspaceUniform` form the fourth orthogonal classical-simulation pillar, alongside stabilizer-rank decomposition (`StabRankCore`, `StabRankUniform`), bounded-cutwidth tensor-network contraction (`CutwidthCore`, `CutwidthUniform`) and matchgate / free-fermion simulation (`MatchgateCore`, `MatchgateUniform`). `SymSubspaceCore` formalizes exact integer simulation of permutation-invariant circuits. A fully `S_m`-symmetric state (`IsSymVec`) depends only on Hamming weight and is described by `m + 1` coefficients. For an arbitrary computational-basis input of Hamming weight `w`, the simulator tracks a bi-symmetric table (`IsBiSymVec`) with `(w + 1) × (m - w + 1)` entries. The canonical operations are global `symAllX`, `symAllZ` and `symAllH`, all-pairs `symAllCZ`, and all-triples `symAllCCZ` (which uses non-Clifford Toffoli gates). `IsSymSubspaceCircuit` requires the circuit to be a sequence of these operations satisfying `ValidSymOps`: every operation needs at least two qubits, and `symAllCCZ` needs at least three.

`runSymOps_eq_evalVec` proves that the integer evolution from any computational-basis state is exact up to the factor `2 ^ opsScaleExp m ops`. `krawTransform_eq_krawtchouk` identifies the Hadamard recurrence with the integer Krawtchouk transform. `parseSymOps_opsGates` recovers the operations from their gates under `ValidSymOps`. `acceptWeight_runQuantum_sym` relates the quantum acceptance weight to the computed symmetric acceptance weight, and `symSubspaceSimAccept_iff_accepts` proves that the classical decision returns true exactly when the quantum circuit accepts. `SymSubspaceUniform` compiles any circuit into the classical circuit `compileSymSubspace`, emitted by `symEmitter`: `compileSymSubspace_correct` proves that it evaluates to `symSubspaceSimAccept c (parseSymOps c.gates) x`, while `compileSymSubspace_size_poly` and `compileSymSubspace_pUniform` preserve polynomial size and P-uniformity for polynomial-size families.

* `symSubspace_in_uniformP`: every language decided by a P-uniform polynomial-size (ancillas and gates) `IsSymSubspaceFamily` is in `UniformP`.
* `normalizeConeTableau_symSubspace_in_uniformP`: the same holds when the `normalizeConeTableau` normal form of the family is an `IsSymSubspaceFamily`.
* `symSubspaceWitnessFamily_triple_separation`: `symSubspaceWitnessFamily` uses 3 ancillas and the operations `[symAllH, symAllCCZ, symAllCCZ, symAllH, symAllX]`. It is a polynomial-size canonical permutation-invariant family (`IsSymSubspaceFamily`) deciding `symWitnessLang`, the all-accept language, yet it is not `LogStabSplit`, `LogCutwidth` or `IsMatchgateFamily`. For every n, its cutwidth is at least n + 3, its adaptive stabilizer decomposition `stabRankDecomp` has at least 2^(n+1) branches, and `parseMatchgate` does not recover its gates. This is a separation between the indicated simulation criteria; the branch count concerns the decomposition produced by `stabRankDecomp`, not a lower bound on the intrinsic stabilizer rank or on every possible stabilizer decomposition. The matchgate exclusion concerns the canonical `IsMatchgateFamily` criterion, not every possible free-fermion representation.
* `symSubspaceCoreCompression_iff_P_eq_BQP : SymSubspaceCoreCompressionOpen ↔ P_eq_BQP_uniform`, together with `symSubspaceCoreCompression_iff_matchgateCoreCompression : SymSubspaceCoreCompressionOpen ↔ MatchgateCoreCompressionOpen`. The open residual `SymSubspaceCoreCompressionOpen` states that every P-uniform polynomial-size deciding family whose `normalizeConeTableau` normal form fails `SplitLogToffoli`, `LogHadamard`, `LogStabSplit`, `LogCutwidth`, `IsMatchgateFamily` and `IsSymSubspaceFamily` can be compressed to a P-uniform polynomial-size `SplitLogToffoli` family deciding the same language. This residual is not proved, and `P_eq_BQP_uniform` remains explicitly **Open**.

### Heisenberg-Picture Sparse Pauli Propagation (`HeisenbergCore.lean`, `HeisenbergUniform.lean`)

`HeisenbergCore` and `HeisenbergUniform` form the fifth orthogonal classical-simulation pillar, alongside stabilizer-rank decomposition (`StabRankCore`, `StabRankUniform`), bounded-cutwidth tensor-network contraction (`CutwidthCore`, `CutwidthUniform`), matchgate / free-fermion simulation (`MatchgateCore`, `MatchgateUniform`) and permutation-invariant / Dicke-subspace simulation (`SymSubspaceCore`, `SymSubspaceUniform`). `HeisenbergCore` propagates the output observable `Z_out` backward through the gates of an arbitrary circuit over `{X, CNOT, Toffoli, H}`, as a sparse integer combination of Pauli strings (`PauliObs`). `toffoliCommutesPauli a b t p` is the predicate `!p.x a && !p.x b && !p.z t`. A Clifford gate, a degenerate `Toffoli(a, a, t)`, or a non-degenerate Toffoli that commutes with every term of the current observable produces no split. Only an active (non-commuting) non-degenerate Toffoli splits each term, which is the source of the `4×` bound per active split. `heisenbergActiveSplits c` counts those active splits along the backward trajectory.

`obsExp_heisenbergProp` proves that the propagated observable has the same expectation as the original one. `heisenbergProp_length_le`, `heisenbergProp_L1_le` and `heisenbergProp_coeff_le` bound the number of terms and the coefficient sizes by powers of 4 in the number of active splits, and `heisenbergActiveSplits_le_toffoliCount` bounds the active splits by the raw Toffoli count. `heisenbergSimExp_eq` relates the scaled propagated expectation to the acceptance weight, and `heisenbergSimAccept_iff_accepts` proves that the classical decision `heisenbergSimAccept` returns true exactly when the quantum circuit accepts, for every `QuantumCircuit n`. The pruning pass `heisenbergPrune` drops every commuting non-degenerate Toffoli and replaces every degenerate `Toffoli(a, a, t)` with `CNOT(a, t)`, keeping `ancillas` and `output`. `heisenbergPrune_hCount` preserves the Hadamard count, `heisenbergPrune_toffoliCount` proves that exactly `heisenbergActiveSplits c` Toffolis remain, `heisenbergPrune_acceptWeight_eq` preserves the acceptance weight, and `heisenbergPrune_decides` preserves `DecidesQuantum`. `heisenbergMaskPrune_eq_heisenbergPrune` proves that the sign-free, weight-free mask tracker (`PauliMask`, `toffoliDelta4`) prunes exactly as `heisenbergPrune` does.

`HeisenbergUniform` defines `LogHeisenbergSplit`: the active Heisenberg splits are `O(log n)`. Its compiler is `compileHeisenberg c = compileLogToffoli (heisenbergPrune c)`. `compileHeisenberg_correct` proves, for every circuit, that it accepts `x` exactly when `runQuantum c x` accepts on `c.output`. `compileHeisenberg_size_poly` and `compileHeisenberg_pUniform` give polynomial size and P-uniformity for P-uniform polynomial-size `LogHeisenbergSplit` families; P-uniformity uses the `BitArrayRM` emitter `heisenbergPruneEmitter` (`heisenbergPruneEmitter_spec`, `heisenbergPrune_pUniform`).

* `heisenberg_in_uniformP`: every language decided by a P-uniform polynomial-size (ancillas and gates) `LogHeisenbergSplit` family is in `UniformP`.
* `normalizeConeTableau_heisenberg_in_uniformP`: the same holds when the `normalizeConeTableau` normal form of the family is `LogHeisenbergSplit`.
* `heisenbergWitnessFamily_quadruple_separation`: `heisenbergWitnessFamily` uses 4 ancillas on `n + 4` qubits, with output wire 0 and gates `[Toffoli(1, 2, 3)] ++ X^(n+4) ++ X^(n+4) ++ [X(0)]`. It is P-uniform and polynomial-size, decides `heisenbergWitnessLang`, the all-accept language, and has `heisenbergActiveSplits = 0`, so it is `LogHeisenbergSplit`. It is nevertheless not `LogStabSplit`, not `LogCutwidth`, not `IsMatchgateFamily` and not `IsSymSubspaceFamily`, and for every n its cutwidth is at least n + 4. This is a separation between the indicated simulation criteria: the exclusions concern those criteria as formalized, not every possible stabilizer decomposition, tensor-network contraction, free-fermion representation or symmetric-subspace representation.
* `heisenbergCoreCompression_iff_P_eq_BQP : HeisenbergCoreCompressionOpen ↔ P_eq_BQP_uniform`, together with `heisenbergCoreCompression_iff_symSubspaceCoreCompression : HeisenbergCoreCompressionOpen ↔ SymSubspaceCoreCompressionOpen`. The open residual `HeisenbergCoreCompressionOpen` states that every P-uniform polynomial-size deciding family whose `normalizeConeTableau` normal form fails `SplitLogToffoli`, `LogHadamard`, `LogStabSplit`, `LogCutwidth`, `IsMatchgateFamily`, `IsSymSubspaceFamily` and `LogHeisenbergSplit` can be compressed to a P-uniform polynomial-size `SplitLogToffoli` family deciding the same language. This residual is not proved, and `P_eq_BQP_uniform` remains explicitly **Open**.

### Bounded-Excitation / Hamming-Weight-`≤ 2` Subspace Simulation (`ExcitationCore.lean`, `ExcitationUniform.lean`)

`ExcitationCore` and `ExcitationUniform` form the sixth classical-simulation pillar, alongside stabilizer-rank decomposition (`StabRankCore`, `StabRankUniform`), bounded-cutwidth tensor-network contraction (`CutwidthCore`, `CutwidthUniform`), matchgate / free-fermion simulation (`MatchgateCore`, `MatchgateUniform`), permutation-invariant / Dicke-subspace simulation (`SymSubspaceCore`, `SymSubspaceUniform`) and Heisenberg-picture sparse Pauli propagation (`HeisenbergCore`, `HeisenbergUniform`). `ExcitationCore` formalizes exact classical simulation of `m`-qubit circuits whose evolution stays inside the `O(m²)`-dimensional bounded-excitation subspace of Hamming distance at most 2 from the initial computational-basis state `s₀ = x.padZeros c.ancillas`: `W₂(s₀) = { bs : Bits m | hammingDist s₀ bs ≤ 2 }`. The state `ExcState m` stores integer amplitudes `amp0` for `|s₀⟩`, `amp1 i` for `|s₀.flip i⟩`, and `amp2 i j` for `|(s₀.flip i).flip j⟩` when `i.val < j.val`. The canonical gate blocks (`ExcOp m`) are `z q = [.h q, .x q, .h q]`, `cz a b = [.h b, .cnot a b, .h b]`, the asymmetric `ccz a b c = [.h c, .toffoli a b c, .h c]`, the ancilla-wire `swap a b` (`a.val < c.ancillas ∧ b.val < c.ancillas`), and a single-qubit `h q` allowed only on statically tracked active excitation modes (`ExcTrack`). `IsExcitationCircuit` requires the gates to be `opsGates ops` for a list `ops` accepted by `ValidExcOps`.

`parseExcOps_opsGates` recovers the operations from their gates. `evalExcOps_correct` proves exact agreement between `evalExcOps` on `ExcState m` and `evalQGates` on the full `QState m`. `excAcceptWeight_eq` equates the `O(m²)` acceptance weight with `acceptWeight`, `excState_amp_bound` bounds every amplitude by `2 ^ opsHCount ops`, and `excitationSimAccept_iff_accepts` proves that the classical decision agrees with quantum acceptance for every `IsExcitationCircuit`. `ExcitationUniform` compiles any circuit into the classical circuit `compileExcitation`, emitted by `excEmitter`: `compileExcitation_correct` proves that it evaluates to `excitationSimAccept c x` on every input, while `compileExcitation_size_poly` and `compileExcitation_pUniform` preserve polynomial size and P-uniformity for polynomial-size families.

* `excitation_in_uniformP`: every language decided by a P-uniform polynomial-size (ancillas and gates) `IsExcitationFamily` is in `UniformP`.
* `normalizeConeTableau_excitation_in_uniformP`: the same holds when the `normalizeConeTableau` normal form of the family is an `IsExcitationFamily`.
* `excitationWitnessFamily_quadruple_separation`: `excitationWitnessFamily` uses 4 ancillas on `n + 4` qubits, with output wire 0, and consists of two sweeps of `n + 2` asymmetric `CCZ` operations all targeting wire 0 (`CCZ(1, 2, 0), CCZ(2, 3, 0), …, CCZ(n + 2, n + 3, 0)`), for `6 * (n + 2)` gates, `2 * (n + 2)` Toffolis and `4 * (n + 2)` Hadamards. It is P-uniform and polynomial-size, decides `excWitnessLang`, the empty language (every input rejects), and is a canonical bounded-excitation family (`IsExcitationFamily`), accepted verbatim by `parseExcOps`. It is nevertheless not `LogStabSplit` (`safeSplitWires = []`), not `LogCutwidth`, not `IsMatchgateFamily` and not `IsSymSubspaceFamily`, and for every n its cutwidth is at least n + 4. `parseMatchgate` and `parseSymOps` do not recover its gates. This is a separation between the indicated simulation criteria: the exclusions concern those criteria as formalized, not every possible stabilizer decomposition, tensor-network contraction, free-fermion representation or symmetric-subspace representation.
* `excitationCoreCompression_iff_P_eq_BQP : ExcitationCoreCompressionOpen ↔ P_eq_BQP_uniform`, together with `excitationCoreCompression_iff_symSubspaceCoreCompression : ExcitationCoreCompressionOpen ↔ SymSubspaceCoreCompressionOpen`. The open residual `ExcitationCoreCompressionOpen` states that every P-uniform polynomial-size deciding family whose `normalizeConeTableau` normal form fails `SplitLogToffoli`, `LogHadamard`, `LogStabSplit`, `LogCutwidth`, `IsMatchgateFamily`, `IsSymSubspaceFamily` and `IsExcitationFamily` can be compressed to a P-uniform polynomial-size `SplitLogToffoli` family deciding the same language. This residual is not proved, and `P_eq_BQP_uniform` remains explicitly **Open**.

### Markov–Shi Bounded-Treewidth Contraction (`TreewidthCore.lean`, `TreewidthUniform.lean`)

`TreewidthCore` and `TreewidthUniform` form the seventh classical-simulation pillar, alongside stabilizer-rank decomposition (`StabRankCore`, `StabRankUniform`), bounded-cutwidth tensor-network contraction (`CutwidthCore`, `CutwidthUniform`), matchgate / free-fermion simulation (`MatchgateCore`, `MatchgateUniform`), permutation-invariant / Dicke-subspace simulation (`SymSubspaceCore`, `SymSubspaceUniform`), Heisenberg-picture sparse Pauli propagation (`HeisenbergCore`, `HeisenbergUniform`) and bounded-excitation simulation (`ExcitationCore`, `ExcitationUniform`). `TreewidthCore` formalizes exact integer contraction of arbitrary circuits over `{X, CNOT, Toffoli, H}` along a step-indexed forest of components. Each gate merges at most 3 pairwise wire-disjoint active parent components (`parentsAt`, `parentsAt_length_le`), forms a working bag `workBagAt`, and traces out eliminated wires to leave the boundary bag `outBagAt`. The contraction treewidth `treewidth c` is the maximum working-bag size over the circuit's gates. `treewidth_le_cutwidth` proves `treewidth c ≤ cutwidth c` for every quantum circuit, and `logTreewidth_of_logCutwidth` therefore shows that every `LogCutwidth` family is `LogTreewidth`, where `LogTreewidth f` means `treewidth (f n) ≤ a * Nat.log2 n + b` for some constants `a` and `b` and every `n`.

Wire-disjoint subcircuits commute (`evalQGates_comm_list`) and factorize reduced density matrices and acceptance weights (`redDMOfState_disjoint_mul`, `acceptWeight_disjoint_append`). `twTableAt_eq_redDMOfState` proves that each contraction table `twTableAt c x t` is the exact integer reduced density matrix of its component on the boundary bag, and `twTableAt_natAbs_le` bounds its entries by `2 ^ compHAt c t`. `treewidthAcceptWeight_eq` relates the contracted acceptance weight to the quantum acceptance weight by a power-of-two factor, and `treewidthSimAccept_iff_accepts` proves that the classical decision agrees with quantum acceptance for every `QuantumCircuit n`. `TreewidthUniform` compiles any circuit into the classical circuit `compileTreewidth`: `compileTreewidth_correct` proves that it evaluates to `treewidthSimAccept c x` on every input. For polynomial-size `LogTreewidth` families, `compileTreewidth_size_poly` gives polynomial ancillas and gate count, and `compileTreewidth_pUniform` preserves P-uniformity via the `BitArrayRM` emitter `treewidthEmitter` (`treewidthEmitter_spec`).

* `treewidth_in_uniformP`: every language decided by a P-uniform polynomial-size (ancillas and gates) `LogTreewidth` family is in `UniformP`.
* `normalizeConeTableau_treewidth_in_uniformP`: the same holds when the `normalizeConeTableau` normal form of the family is `LogTreewidth`.
* `treewidthWitnessFamily_quadruple_separation`: `treewidthWitnessFamily` uses `n + 6` ancillas on `n + (n + 6)` qubits, with output wire 3. It applies parallel Hadamards to wires `4, …, n + 5`, then `cutwidthWitnessBlock` on wires `0, 1, 2`, then the same parallel Hadamards, and finally `X` on wire 3, for `5 * n + 11` gates. These components are wire-disjoint. The family is polynomial-size, decides `treewidthWitnessLang`, the all-accept language, and has contraction treewidth at most 3 for every n, so it is `LogTreewidth`. It is nevertheless outside four of the other pillars' criteria: `StabRank` (not `LogStabSplit`; `stabRankDecomp` has exactly `2 ^ (n + 2)` branches), `Cutwidth` (not `LogCutwidth`; cutwidth at least `n + 2` for every n), `Matchgate` (not `IsMatchgateFamily`) and `SymSubspace` (not `IsSymSubspaceFamily`). `parseMatchgate` and `parseSymOps` do not recover its gates. No separation from `Heisenberg` or `Excitation` is proved by this theorem. This is a separation between the indicated simulation criteria: the exclusions concern those criteria as formalized, not every possible stabilizer decomposition, tensor-network contraction, free-fermion representation or symmetric-subspace representation.
* `treewidthCoreCompression_iff_P_eq_BQP : TreewidthCoreCompressionOpen ↔ P_eq_BQP_uniform`, together with `treewidthCoreCompression_iff_symSubspaceCoreCompression : TreewidthCoreCompressionOpen ↔ SymSubspaceCoreCompressionOpen`. The open residual `TreewidthCoreCompressionOpen` states that every P-uniform polynomial-size deciding family whose `normalizeConeTableau` normal form fails `SplitLogToffoli`, `LogHadamard`, `LogStabSplit`, `LogCutwidth`, `IsMatchgateFamily`, `IsSymSubspaceFamily` and `LogTreewidth` can be compressed to a P-uniform polynomial-size `SplitLogToffoli` family deciding the same language. This residual is not proved, and `P_eq_BQP_uniform` remains explicitly **Open**.

### Unified Seven-Pillar Frontier (`UnifiedFrontier.lean`)

`UnifiedFrontier` (1598 lines) combines the seven P-uniform classical-simulation pillars (`StabRank`, `Cutwidth`, `Matchgate`, `SymSubspace`, `Heisenberg`, `Excitation`, `Treewidth`) into one `UniformP` capstone and one cumulative open residual. `InAnySevenPillar f` means that `f` satisfies at least one of the seven criteria: `LogStabSplit`, `LogCutwidth`, `IsMatchgateFamily`, `IsSymSubspaceFamily`, `LogHeisenbergSplit`, `IsExcitationFamily` or `LogTreewidth`.

* `sevenPillar_in_uniformP`: every language decided by a P-uniform polynomial-size (ancillas and gates) family with `InAnySevenPillar f` is in `UniformP`. `normalizeConeTableau_sevenPillar_in_uniformP` gives the same when the `normalizeConeTableau` normal form of the family satisfies `InAnySevenPillar`.
* `AllSevenCoreCompressionOpen` is the cumulative open residual: every P-uniform polynomial-size deciding family whose `normalizeConeTableau` normal form fails `SplitLogToffoli`, `LogHadamard` and all seven pillar criteria (`LogStabSplit`, `LogCutwidth`, `IsMatchgateFamily`, `IsSymSubspaceFamily`, `LogHeisenbergSplit`, `IsExcitationFamily` and `LogTreewidth`) can be compressed to a P-uniform polynomial-size `SplitLogToffoli` family deciding the same language. The per-pillar residuals above are not cumulative: for example, `TreewidthCoreCompressionOpen`, `ExcitationCoreCompressionOpen` and `HeisenbergCoreCompressionOpen` each exclude only their own pillar alongside `SplitLogToffoli`, `LogHadamard`, `LogStabSplit`, `LogCutwidth`, `IsMatchgateFamily` and `IsSymSubspaceFamily`. The cumulative residual excludes all seven pillars at once, and `allSevenCoreCompression_iff_symSubspaceCoreCompression`, `allSevenCoreCompression_iff_treewidthCoreCompression`, `allSevenCoreCompression_iff_excitationCoreCompression` and `allSevenCoreCompression_iff_heisenbergCoreCompression` prove it equivalent to those per-pillar residuals. `allSevenCoreCompression_iff_P_eq_BQP : AllSevenCoreCompressionOpen ↔ P_eq_BQP_uniform` proves it equivalent to uniform `P = BQP`. This residual is not proved, and `P_eq_BQP_uniform` remains explicitly **Open**.
* `treewidthWitnessFamily_logHeisenbergSplit` and `treewidthWitnessFamily_not_isExcitationFamily`: the original `treewidthWitnessFamily` escapes `Excitation`, but it is `LogHeisenbergSplit` (its output wire 3 is touched only by the final `X` gate, so `treewidthWitnessFamily_heisenbergActiveSplits` gives 0 active Heisenberg splits). Its separation therefore does not extend to `Heisenberg`.
* `treewidthSextupleWitnessFamily_sextuple_separation`: the refined witness `treewidthSextupleWitnessFamily` appends `n + 2` cancelling pairs of `Toffoli(0, 1, 3)` to `treewidthWitnessFamily n` (`7 * n + 15` gates in all, by `treewidthSextupleWitnessFamily_gates_length`). The appended gates preserve the quantum state while connecting output wire 3 to the core wires `0, 1, 2`. The family is P-uniform and polynomial-size, decides `treewidthSextupleWitnessLang`, the all-accept language, and has contraction treewidth at most 4 for every n, so it is `LogTreewidth`. It is nevertheless outside all six other pillars' criteria: `StabRank` (not `LogStabSplit`), `Cutwidth` (not `LogCutwidth`; cutwidth at least `n + 2` for every n), `Matchgate` (not `IsMatchgateFamily`), `SymSubspace` (not `IsSymSubspaceFamily`), `Heisenberg` (not `LogHeisenbergSplit`; at least `2 * (n + 2)` active Heisenberg splits for every n) and `Excitation` (not `IsExcitationFamily`). This upgrades the `LogTreewidth` witness separation from four pillars to all six others. As with the earlier witnesses, this particular family is a separation between the indicated simulation criteria as formalized, on a family deciding a trivial language; the parity witness below gives the same six-pillar separation on a non-trivial language. `treewidthSextupleWitnessLang_in_uniformP` records that the decided language is in `UniformP`.

### Non-Trivial Parity Witness (`NonTrivialWitnesses.lean`)

`PvsBQP.NonTrivialWitnesses` defines `ParityLang` as the language of bitstrings with an odd number of true bits (the XOR of the input bits). `parityLang_nonconstant` proves that `ParityLang` is non-constant at every input length `n ≥ 1`; `parityLang_not_length_only` proves that membership is not determined by the input length alone; and `parityLang_full_sensitivity` proves that flipping any single input bit changes membership.

* `parityTreewidthSextupleWitness_sextuple_separation`: the family `parityTreewidthSextupleWitness` uses `8 * n + 14` gates (`parityTreewidthSextupleWitness_gates_length`) and `n + 6` ancillas. It accepts odd-parity inputs with probability exactly 1 and even-parity inputs with probability exactly 0 (`parityTreewidthSextupleWitness_exact`, `parityTreewidthSextupleWitness_decides`), and has contraction treewidth at most 4 for every n (`parityTreewidthSextupleWitness_treewidth_le`). The family is `PUniformQuantum` and polynomial-size, decides `ParityLang`, is `LogTreewidth` (hence `InAnySevenPillar`), and `UniformP ParityLang` holds (`parityLang_in_uniformP`). It is outside all six other pillars' criteria: `StabRank` (not `LogStabSplit`), `Cutwidth` (not `LogCutwidth`), `Matchgate` (not `IsMatchgateFamily`), `SymSubspace` (not `IsSymSubspaceFamily`), `Heisenberg` (not `LogHeisenbergSplit`) and `Excitation` (not `IsExcitationFamily`).
* `nonTrivial_sextuple_separation_exists`: there exists a language that is non-constant at every positive input length and maximally sensitive to single-bit flips, together with a P-uniform `LogTreewidth` family deciding it while escaping all six other pillars, and that language is in `UniformP`.

This resolves the trivial-language witness limitation of the earlier `LogTreewidth` separation. The separation remains one between the formalized syntactic criteria as defined in this repository. Since `ParityLang` itself is in `UniformP`, this result does not separate classical from quantum computation, and `P_eq_BQP_uniform` remains explicitly **Open**.

**Scope and the remaining barrier.** The propagation passes (`propBasis`, `propPlus`, `propZX`) track a single local basis state per wire and reset a wire to `unknown` when that local information is lost. Live stabilizer-tableau-guided Toffoli elimination (`tableauElim`, `normalizeConeTableau`) goes further by tracking global stabilizer structure, including entangled two-qubit `Z_a Z_b` constraints, but only along the Clifford prefix up to the first Toffoli it cannot reduce. The stabilizer-rank decomposition (`stabRankDecomp`, `compileStabSplit`) handles circuits with several non-Clifford gates by splitting them into sums of Toffoli-free stabilizer branches, and it is polynomial-time only when the number of safe split wires is `O(log n)` (`LogStabSplit`). Bounded-cutwidth contraction (`compileCutwidth`) handles circuits whose working frontier is `O(log n)` (`LogCutwidth`). Matchgate simulation (`compileMatchgate`) handles canonical matchgate / free-fermion circuits (`IsMatchgateFamily`). Permutation-invariant / Dicke-subspace simulation (`compileSymSubspace`) handles canonical permutation-invariant circuits (`IsSymSubspaceFamily`). Heisenberg-picture sparse Pauli propagation (`heisenbergPrune`, `compileHeisenberg`) handles circuits whose backward propagation of `Z_out` meets only `O(log n)` active (non-commuting) Toffoli splits (`LogHeisenbergSplit`). Bounded-excitation simulation (`compileExcitation`) handles canonical circuits whose evolution stays inside the Hamming-distance-`≤ 2` subspace around the initial basis state (`IsExcitationFamily`). Markov–Shi bounded-treewidth contraction (`compileTreewidth`) handles circuits whose contraction working bags are `O(log n)` (`LogTreewidth`), which includes every `LogCutwidth` family. `UnifiedFrontier` combines the seven pillars into the capstone `sevenPillar_in_uniformP` and the cumulative residual `AllSevenCoreCompressionOpen`, which excludes all seven pillar criteria at once. simulation and optimizer passes, but they do not by themselves cross the barrier of interleaved Hadamard–Toffoli–Hadamard interference: the cumulative residual `AllSevenCoreCompressionOpen` is still exactly equivalent to `P_eq_BQP_uniform`, as are `TreewidthCoreCompressionOpen`, `ExcitationCoreCompressionOpen`, `HeisenbergCoreCompressionOpen`, `SymSubspaceCoreCompressionOpen`, `MatchgateCoreCompressionOpen`, `CutwidthCoreCompressionOpen`, `StabRankCoreCompressionOpen`, `NormalizedConeTableauCoreCompressionOpen` and `InterleavedInterferenceCompressionOpen` (`InterferenceAttack.interleavedInterferenceCompression_iff_P_eq_BQP`). `FinalInterferenceAttackCore.P_eq_BQP_iff_derand_and_deinterfere` splits the same open question into a derandomization part and a deinterference part. `P_eq_BQP_uniform` remains explicitly **Open**.

## Stage 4 — Uniform Factoring (`FactoringInUniformBQPOpen` Proved)

Stage 4 builds Shor's factoring algorithm as an explicit P-uniform quantum circuit family. `Stage4RMEmitFactoring.factoringInUniformBQP : FactoringInUniformBQPOpen` proves that the decision version of factoring (`FactoringLang`) is in `BQP Uniformity.pUniform`. This does **not** prove `P = BQP`.

The subsections below follow the order of the work: the interface and the ancilla-free obstruction, the clean-ancilla fix, the general-`N` modular multiplier, in-circuit powering, the random base and amplification steps, the post-processing circuits and their register-machine emitters, the circuit-side gaps A1–A4, and the uniformity gaps B1–B3.

### Interface, parity obstruction, and clean-ancilla fix

`Stage4Interface.lean`, `Stage3Clean.lean`, `Stage3CleanWitness.lean`, `Stage4Arith.lean`,
`Stage4ModAdd.lean`, `Stage4ModMul.lean`, `Stage4MulCircuit.lean`.

- **Proved:** `ImplementsCtrl` forces an `H`-free circuit
(`implementsCtrl_hfree`); `H`-free circuits act by a classical bit map (`evalC_perm`); and
`implementsCtrl_of_forward` reduces `ImplementsCtrl` to a classical statement about the
circuit's forward bit action — Stage 4's arithmetic is classical reversible-circuit work.

- **Flagged:** with no ancillas, `ImplementsCtrl … (mulInvPerm N a j w)` is unsatisfiable in
general (gates are even permutations on `≥ 4` wires; `mulInvPerm 21 11 0 5` is odd), so
`stage3_single_run` / `stage3_amplified` are vacuous for such instances.  (The unsatisfiability
itself is not formalised: `AncillaFreeObstructionOpen`.)

### Clean-ancilla, orbit-restricted spec

- **Fixed — Stage 3 restated against a clean-ancilla, orbit-restricted spec** (`Stage3Clean.lean`,
`Stage3CleanWitness.lean`, all proved, no `sorry`, axioms `⊆ {propext, Classical.choice,
Quot.sound}`):
`ImplementsCtrlOn` (controlled-`U` required only on states supported on the orbit of `x₁`);
orbit-restricted per-test composition `kitaev_composition_on`; classical sufficient condition
`implementsCtrlOn_of_forward` (nothing required off the orbit, so any global parity);
`ModMulCleanSpec N a w k j` (on `|c, 0^k, a^i mod N⟩`, `i < ord a N`: control 0 identity,
control 1 `↦ |1, 0^k, a^(i+2^j) mod N⟩`, ancillas restored); re-proved
`stage3_single_run_clean` and `stage3_amplified_clean` (same conclusions, input `|0^k, 1⟩`).
**Non-vacuous:** `cleanWitness21` — explicit `X`/`CNOT`/`Toffoli` circuits (67/75/75 gates, 12
wires, `k = 6`) meeting `ModMulCleanSpec 21 11 5 6 j` for every `j`, checked by `decide`; hence
`stage3_amplified_21` holds unconditionally for the concrete `N = 21` circuit.  The circuits are
`H`-free, as every exact controlled-permutation circuit in this model must be
(`implementsCtrl_hfree`): the parity obstruction is avoided by the orbit restriction, not by `H`.

### General-`N` modular multiplier

- **General-`N` modular multiplier — `ModMulCircuitOpen` PROVED** (`Stage4Arith.lean`,
`Stage4ModAdd.lean`, `Stage4ModMul.lean`, `Stage4MulCircuit.lean`; no `sorry`, axioms
`⊆ {propext, Classical.choice, Quot.sound}`).  A small gate language on `Nat` wires
(`X`/`CX`/`CCX`) compiled to `QGate m` (`envOf_forward_compile`, `hfree_compile`), locality and
Bennett uncomputation (`bennett`), and, all verified on register values:
clean ripple-carry adder `addClean_spec` (`O = A + B`, carries returned to zero);
modular adder `modadd_spec` (`(P + Q) mod N`, with `N` READ FROM A REGISTER);
multiply-accumulate `mulLoop_spec` / out-of-place multiplier `mulOut_spec` (`M·x mod N`);
in-place controlled multiplier `core_spec`: with `N`, `C`, `C⁻¹` all read from registers
(`C·C⁻¹ ≡ 1`, `x < N ≤ 2^w`), only the data register changes, to `C·x mod N` if the control is
set, and the whole work area returns to zero.  The core's gate list depends only on `w`.
`ctrlU N a j w` loads `N`, `C = a^(2^j) mod N`, `C⁻¹ = a^((ord a N - 1)·2^j) mod N` into zero
ancillas with `X` gates, runs the core, and unloads: `ctrlU_spec : ModMulCleanSpec N a w (kW w) j
(ctrlU N a j w)` for EVERY `N ≥ 2`, `N ≤ 2^w`, `a` coprime to `N`, every `j` (ancillas `kW w`
depend only on `w`); `ctrlU_length : (ctrlU N a j w).length ≤ 200 (w + j + 1)^2`; hence
`modMulCircuit : ModMulCircuitOpen`, and `stage3_amplified_general` (the clean Stage 3 statement
for every `N`, good base `a`, with these explicit circuits).  Scope of that witness: the two
constants are still computed outside the circuit (as `ModMulCircuitOpen`'s docstring says).

### In-circuit powering and setup (constants computed inside the circuit)

- **Pieces 1–2 — closed:** clean repeated squaring `powClean_spec` (`Stage4Pow.lean`), and modular inverse `invA_spec` with polynomial length `invA_length_poly` (`Stage4Inv.lean`, `Stage4InCircuit.lean`).
- **Piece 3 rewire — closed** (`Stage4InCircCtrl.lean`, `Stage4SetupFrame.lean`): Part 1, geometry and `invClean_spec`. Part 2, `setupIC` / `mulLIC` / `ctrlUIC`, `setupIC_valid`, `powCleanG_*`, `setupIC_frame`, `ctrlUIC_spec` and `stage3_amplified_inCircuit` (zero classical `C` / `C⁻¹`; `j ≤ jBudget`).
- **Earlier residuals, now closed:** `SetupICFrameOpen` (setup on `inp` leaves `(N, C, C⁻¹)` plus clean core work) is proved as `SetupICFrameOpen_holds`, and `CtrlUICSpecOpen` as `CtrlUICSpecOpen_holds` (`Stage4SetupFrame.lean`). `CtrlUInCircSpecOpen` is closed as `ctrlUInCirc_spec`, and `Stage3AmplifiedInCircuitOpen` is defined as `CtrlUInCircSpecOpen` (`Stage4InCircuit.lean`).
- **Deferred:** `CtrlUInCircuitUnboundedOpen` (the same in-circuit controlled multiplier for unbounded `j`, with ancillas depending only on `w`) stays deferred. It is unused, and nothing below depends on it.
### Random base, K-run amplification, polynomial size, and post-processing foundations

- Stage 4 Step 1 CLOSED (`Stage4RegA.lean`, `Stage4BaseSelect.lean`): (a) register-sourced `a` (`ctrlUICReg`, classical `a` removed, `icAb` read-only via `mulLICReg_no_write_Ab`, `setupICReg_frame`, `ctrlUICReg_spec`, `stage3_single_run_inCircuit_reg_invlog`, `stage3_amplified_inCircuit_reg`); (b) tight-width `2^(w-1) < N` threaded explicitly; (c) Hadamard base selection (`baseSelectCircuit`), zero-interference branch law (`jointLawA_eq_unif_mul_runLawReg`), three-way split (out-of-range / lucky non-coprime / coprime), and single-run factoring bound `(5/24) / (Nat.log2 N + 1)` (`stage4_random_base_single_run`).
- Stage 4 Step 2 (K-run amplification) CLOSED (`Stage4KRun.lean`): `kRunCircuit N w S K` packs `K = 10 * (Nat.log2 N + 1)` disjoint copies of `baseSelectCircuit` into a single `QGate` circuit (`evalQGates_tensor`, `evalQGates_packCircuit`, `kJointLaw_eq_prod`) and achieves `≥ 2/3` factor-finding probability (`stage4_krun_amplified_factoring`) with divisor soundness.
- Stage 4 Step 3A/3B CLOSED (`Stage4PolySize.lean`): explicit polynomial wire/gate bounds for `kRunCircuit` (`kIC_le`, `step1Wires_le`, `kRunWires_polyBounded` O(w^4), `ctrlUICReg_length_poly`, `baseSelectCircuit_length_poly`, `kRunCircuit_length_poly`, `kRunCircuit_polyBounded` O(w^6)), exact Hadamard count `K * (w + 6 * numLevels N * S)` (`kRunCircuit_countH`), standalone zero-input `RM.Stmt -> PolyTimeComputable` bridge (`polyTime_of_rm`), and classical-`N`-and-`a`-independent controlled multiplier `ctrlUICRegNA` (`mulLICRegNA_spec`, `ctrlUICRegNA_length_poly`).
- Stage 4 Step 3C/3D foundations CLOSED (`Stage4PostProc.lean`, `Stage4RMEmit.lean`): canonical `pairBits` round-trip parser (`parsePairBits_eq_some_iff`, `pairBits_inj`, `pairBits_bounds`), general `H`-free quantum post-processing bridge (`evalQGates_hfree`, `sumOver_pullback`, `acceptWeight_hfree_postproc`, `accepts_hfree_postproc`, `rejects_hfree_postproc`, `rejects_of_sound_postproc`), clean-ancilla reversible `AG` zero test (`andChainAux`, `isZeroG`, `isZeroG_spec`) and witness soundness (`evenFactor_sound`, `divisorWitness_sound`), plus a proved `RM` quantum-gate emitter library (`emitQHeader`, `emitQX`, `emitQH`, `emitQCNOT`, `emitQToffoli`, `emitHRange`) with end-to-end `PUniformQuantum` proof via `polyTime_of_rm` (`hadamardPrepFamily_pUniform`).
- Stage 4 Step 3C/3D advancement (`Stage4DivVerify.lean`, `Stage4RMEmitAG.lean`): clean-ancilla reversible `AG` divisor-witness verifier `divCheckG` (`divCheckSize_le` O(w^2), `length_divCheckG_poly` ≤ 141*(w+1)^2, `divCheckG_valid`, `divCheckG_spec` XORing `decide (2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0)` into `out` and restoring all other wires), complete classical `FactoringLang` decision-problem reduction (`pairBits_mem_FactoringLang_iff`, `factoringLang_iff_prime_divisor`, `factoringLang_trivial_false`, `factoringLang_even_iff`, `factoringLang_prime_false`, `factoringLang_primePower_iff`, `split_depth_le_log2`), plus compositional `AG.compile` encoding laws (`encodeQuantumGates_append`, `encodeQuantumGates_compile_append`, `encodeQuantumGates_compile_{x,cx,ccx}`), proved `RM.Stmt` loop emitters for `AG` primitives (`emitNotG_spec`, `emitCopyG_spec`, `emitCCopyG_spec`), and end-to-end `PUniformQuantum` proof for a multi-layer `AG`-compiled circuit family (`agCopyNotFamily_pUniform` via `polyTime_of_rm`).
- Stage 4 Step 3C/3D parser & Bennett-uncomputation RM emission (`Stage4ParseAG.lean`, `Stage4RMEmitAnd.lean`): clean-ancilla reversible `AG` parser `parsePairG` compiling `Stage4PostProc.parsePairBits` with linear workspace (`parsePairSize n = 2*n+8` reused across all `s < n/2` via Bennett uncomputation), quadratic gate bound (`length_parsePairG_poly` ≤ 12*(n+1)^2), split-index characterization (`splitPred_unique`, `pairBits_splitPred`, `eq_pairBits_of_splitPred`), public `andChainAux_eq_decide`, `parsePairG_valid`, `parsePairStepG_spec`, and `parsePairG_spec`; plus proved `RM.Stmt` emitters for forward and Bennett-reverse Toffoli AND-chains (`andChainAux_eq_cx_append_tail`, `andChainAux_reverse_eq`, `emitAndChainTail_spec`, `emitAndChainTailRev_spec`) and end-to-end `PUniformQuantum` proof for the full 5-stage Bennett compute–copy–uncompute `isZeroG` circuit family (`isZeroFamily_pUniform` via `polyTime_of_rm`).

At the time of that log, two residuals to `FactoringInUniformBQPOpen` remained: (1) reversible `AG` compilation of the prime-power check, continued-fraction + GCD decoding, and recursive splitting into a single `QuantumFamily` deciding `FactoringLang`; (2) a full `RM.Stmt` emitter for that family feeding `polyTime_of_rm`. Both were closed afterwards, by Gaps A1–A4 and B1–B3 below.

### Post-processing circuits and register-machine emitters, module by module

- `Stage4GcdAG.lean` (`PvsBQP.Stage4.GcdAG`): Clean-ancilla Bennett reversible `AG` post-processing primitives:
  - `euStep_gcd`, `euIter_gcd`, `eu_gcd`: unconditional Euclidean GCD via `euIter` (no coprimality assumption).
  - `gcdCleanG` (`gcdCleanG_spec`, `gcdCleanG_valid`, `length_gcdCleanG_poly`): Bennett wrapper around `invInitG ++ euLoopG` XORing `Nat.gcd N a` into `Tb` with `gcdSize w ≤ 80 * (w + 1) ^ 3` scratch and `≤ 6000 * (w + 1) ^ 3` `AG` gates.
  - `evenFactorCheckG` (`evenFactorCheckG_spec`, `evenFactorCheckG_valid`, `length_evenFactorCheckG_poly`, `evenFactorCheckG_sound`): clean-ancilla check for `4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k` connected directly to `FactoringLang (pairBits N k)`.
  - `gcdWitnessCheckG` (`gcdWitnessCheckG_spec`, `gcdWitnessCheckG_valid`, `length_gcdWitnessCheckG_poly`, `gcdWitnessCheckG_sound`): composes `gcdCleanG` with `DivVerify.divCheckG` and uncomputes the temporary GCD register, verifying `2 ≤ gcd N a ≤ k ∧ gcd N a < N ∧ N % gcd N a = 0` in `≤ 14000 * (w + 1) ^ 3` `AG` gates.
- `Stage4RMEmitParse.lean` (`PvsBQP.Stage4.RMEmitParse`): Register-machine emitters for `Stage4ParseAG` stride-2 loops (`emitStride2CX`, `emitStride2CXRev`, `emitStride2CCX` matching `evenCopyG`, `(evenCopyG).reverse`, and `oddCCopyG`), plus end-to-end `parseStepCoreFamily_pUniform : PUniformQuantum parseStepCoreFamily` via `Stage4PolySize.polyTime_of_rm` for the 5-stage Bennett stride-2 core `evenCopyG ++ andChainAux ++ oddCCopyG ++ (andChainAux).reverse ++ (evenCopyG).reverse`.
- `Stage4CFAG.lean` (`PvsBQP.Stage4.CFAG`): Clean-ancilla Bennett reversible `AG` continued-fraction convergent extraction & OR-witness composition:
  - `CFInv`, `cfInv_step`, `cfInv_iter`, `cfDenom_bezout`: unconditional continued-fraction Bezout invariant for `euIter Q t (euStart Q c)` (no coprimality assumption).
  - `cfDenomCleanG` (`cfDenomCleanG_spec`, `cfDenomCleanG_valid`, `length_cfDenomCleanG_poly`): Bennett wrapper around `invInitG ++ euLoopG` XORing the `t`-th convergent denominator `q_t = (euIter Q t (euStart Q c)).u0` into `Tb` in `≤ 800 * (t + 1) * (w + 1) ^ 2` `AG` gates with all scratch restored to `false`.
  - `orAccumG` (`orAccumG_spec`, `orAccumG_valid`): zero-ancilla 6-gate `AG` OR-accumulator (`out ← out ⊕ (f1 ∨ f2)`).
  - `evenOrGcdWitnessG` (`evenOrGcdWitnessG_spec`, `evenOrGcdWitnessG_valid`, `length_evenOrGcdWitnessG_poly`, `evenOrGcdWitnessG_sound`): composes `evenFactorCheckG`, `gcdWitnessCheckG`, and `orAccumG` in Bennett form (`≤ 30000 * (w + 1) ^ 3` `AG` gates) with soundness to `FactoringLang (pairBits N k)`.
- `Stage4RMEmitArith.lean` (`PvsBQP.Stage4.RMEmitArith`): Register-machine emitters for core arithmetic `AG` primitives (`emitAddG`, `emitAddG_spec` for the 6-gate-per-bit ripple-carry adder `Stage4Arith.addG`), plus end-to-end `geqFamily_pUniform : PUniformQuantum geqFamily` via `Stage4PolySize.polyTime_of_rm` for the full 4-stage `Stage4Div.geqG` comparator (`copyG ++ notG ++ [AG.x] ++ addG`).
- `Stage4OrderAG.lean` (`PvsBQP.Stage4.OrderAG`): Clean-ancilla Bennett reversible `AG` modular binary exponentiation & Shor half-order factor witness check:
  - `modPowCleanG` (`modPowCleanG_valid`, `modPowCleanG_spec`, `mpSize_le`, `length_modPowCleanG_poly`): arbitrary-`m`-bit-register-exponent modular exponentiation `a ^ e % N` via `mulOutG` + `selG` in Bennett form (`≤ 200 * (m + 1) * (w + 1) ^ 2` `AG` gates, all scratch restored to `false`).
  - `dec1CleanG` (`dec1CleanG_valid`, `dec1CleanG_spec`, `dec1Size_le`, `length_dec1CleanG_poly`): clean-ancilla `Nat` decrement `y - 1` (`0 - 1 = 0`) via `isZeroG` + `notG` + `addG` + `selG` (`≤ 40 * (w + 1)` `AG` gates).
  - `shorHalfWitnessG` (`shorHalfWitnessG_valid`, `shorHalfWitnessG_spec`, `shorHalfWitnessG_sound`, `length_shorHalfWitnessG_poly`): computes `y = a ^ (r / 2) % N` (via `modPowCleanG` on `Rb + 1`, zero shift gates), `y - 1`, and verifies `g = Nat.gcd N (y - 1)` via `gcdWitnessCheckG` (`≤ 16000 * (w + 1) ^ 3` `AG` gates), with direct soundness to `FactoringLang (pairBits N k)`.
- `Stage4RMEmitDiv.lean` (`PvsBQP.Stage4.RMEmitDiv`): Register-machine emitters for conditional selection (`emitSelG`, `emitSelG_spec` matching `Stage4ModAdd.selG`) and end-to-end `divStepFamily_pUniform : PUniformQuantum divStepFamily` via `Stage4PolySize.polyTime_of_rm` for the full 6-stage restoring-division step `Stage4Div.divStepG` (`[AG.cx] ++ copyG ++ geqG ++ selG`).
- `Stage4SweepAG.lean` (`PvsBQP.Stage4.SweepAG`): Clean-ancilla Bennett reversible `AG` continued-fraction convergent sweep wired directly to `FactoringLang`:
  - `cfStepWitnessG` (`cfStepWitnessG_valid`, `cfStepWitnessG_spec`, `cfStepWitnessG_sound`, `length_cfStepWitnessG_poly`): composes `Stage4CFAG.cfDenomCleanG` with `Stage4OrderAG.shorHalfWitnessG` at convergent index `t` (`≤ 1600 * (t + 1) * (w + 1) ^ 2 + 16000 * (w + 1) ^ 3` `AG` gates).
  - `cfSweepWitnessG` (`cfSweepWitnessG_valid`, `cfSweepWitnessG_spec`, `cfSweepWitnessG_sound`, `length_cfSweepWitnessG_poly`): sweeps `t = 0 .. T - 1` with reused workspace `cfStepSize w T`, OR-reduces all `T` flags via `[AG.x out] ++ isZeroG p out T (p + T)`, and Bennett-uncomputes all `T` flags (`≤ 3200 * (T + 1) ^ 2 * (w + 1) ^ 2 + 32000 * (T + 1) * (w + 1) ^ 3 + 10 * (T + 1)` `AG` gates), XORing `decide (∃ t < T, isShorCFWitness N k a Q c t)` into `out` with direct soundness to `FactoringLang (pairBits N k)`.
- `Stage4RMEmitParseFull.lean` (`PvsBQP.Stage4.RMEmitParseFull`): Full register-machine emitter `emitParsePair : RM.Stmt 12` for the complete `Stage4ParseAG.parsePairG` reversible parser (`parsePairLoopG` over all `s < n / 2`, both conditional boundary branches `if s = 0` and `if 2 * s + 2 = n`, forward flags, `andChainAux`, controlled copies into `vOut`/`Nb`/`Kb`, and full Bennett uncomputation), proving end-to-end `parsePairFamily_pUniform : PUniformQuantum parsePairFamily` via `Stage4PolySize.polyTime_of_rm` with cubic RM step bound `≤ 50000 * (n + 1) ^ 3`.
- `Stage4PrimePowerAG.lean` (`PvsBQP.Stage4.PrimePowerAG`): Clean-ancilla Bennett reversible `AG` prime-power / perfect-power factor-witness detector, wired directly to `FactoringLang`:
  - `cappedMulCleanG` (`cappedMulCleanG_valid`, `cappedMulCleanG_spec`, `length_cappedMulCleanG_poly`): clean-ancilla exact `Nat` multiplication capped at `2 ^ (W + 1)`, flagging overflow (`O(W ^ 2)` `AG` gates).
  - `cappedPowLeG` (`cappedPowLeG_valid`, `cappedPowLeG_spec`, `length_cappedPowLeG_poly`): clean-ancilla power comparison `out ← out ⊕ decide (t ^ e ≤ N)` via `e` iterations of `cappedMulCleanG` + `geqG`.
  - `nthRootCleanG` (`nthRootCleanG_valid`, `nthRootCleanG_spec`, `natNthRoot_spec`, `natNthRoot_pow_eq`, `length_nthRootCleanG_poly`): `(W + 1)`-step binary search computing `natNthRoot N e W = ⌊N ^ (1 / e)⌋` (`N < 2 ^ W`, `1 ≤ e`), `O(e * W ^ 3)` `AG` gates.
  - `primePowerWitnessG` (`primePowerWitnessG_valid`, `primePowerWitnessG_spec`, `length_primePowerWitnessG_poly`, `primePowerWitnessG_sound`, `primePowerWitnessG_complete`): sweeps exponents `e = 2 .. w` with reused workspace, runs `divCheckG` on each `natNthRoot N e (w + 1)`, OR-reduces the flags via `[AG.x out] ++ isZeroG`, and Bennett-uncomputes all scratch (`≤ 1600 * (w + 2) ^ 5 + 300 * (w + 1) ^ 3 + 10 * (w + 1)` `AG` gates). It XORs `decide (∃ e < w + 1, 2 ≤ e ∧ isDivWitness N k (natNthRoot N e (w + 1)))` into `out`; soundness gives `FactoringLang (pairBits N k)`, and completeness holds for every perfect power `N = b ^ e` with `2 ≤ e`, `2 ≤ b ≤ k`, `N ≤ 2 ^ w`.
- `Stage4RMEmitDivFull.lean` (`PvsBQP.Stage4.RMEmitDivFull`): Full-loop register-machine emitter `emitDivFamily : RM.Stmt 15` (`emitDivHeaderInit` + `.whileNZ 1 emitDivLoopBody`) for the complete `m = n + 1`-step restoring-division circuit `Stage4Div.divG 0 (n + 1) (n + 1) (n + 1) (2 * n + 3)` (`divTotal n = 5 * n ^ 2 + 20 * n + 17` wires), proving end-to-end `divFamily_pUniform : PUniformQuantum divFamily` via `Stage4PolySize.polyTime_of_rm` with quartic RM step bound `≤ 250000 * (n + 1) ^ 4 + 200000 * (n + 1) ^ 3 + 50000 * (n + 1) ^ 2 + 60000 * (n + 1) + 2000`.
- `Stage4PostProcUnifiedAG.lean` (`PvsBQP.Stage4.PostProcUnifiedAG`): Unified `H`-free clean-ancilla reversible `AG` Shor post-processing circuit `shorPostProcUnifiedG`, OR-composing `evenOrGcdWitnessG` (`Stage4CFAG`), `primePowerWitnessG` (`Stage4PrimePowerAG`) and `cfSweepWitnessG` (`Stage4SweepAG`) into one output `out` with all scratch restored: `length_shorPostProcUnifiedG_poly` (≤ 6400*(T+1)^2*(w+1)^2 + 64000*(T+1)*(w+1)^3 + 3200*(w+2)^5 + 60600*(w+1)^3 + 20*(w+1) + 8*T + 18), `shorPostProcUnifiedG_valid`, `shorPostProcUnifiedG_touch`, `shorPostProcUnifiedG_spec` (XORs `decide (isUnifiedShorWitness N k a Q c w T)` into `out`), `shorPostProcUnifiedG_sound` (witness ⇒ `FactoringLang (pairBits N k)`), and completeness `shorPostProcUnifiedG_complete_{even,gcd,primePower,cf}` / `shorPostProcUnifiedG_complete`.
- `Stage4RMEmitDivCheck.lean` (`PvsBQP.Stage4.RMEmitDivCheck`): Register-machine emitter components for the `divCheckG` divisor-witness verifier family `divCheckFamily` (`dcTotal n = 5 * n ^ 2 + 37 * n + 66` wires): reverse emitters (`emitNotGRev`, `emitCopyGRev`, `emitCCopyGRev`, `emitAddGRev`, `emitSelGRev`), `emitDCHeader` (`emitDCHeader_spec`), `isZeroG` forward/reverse emitters (`emitDCIsZero_spec`, `emitDCIsZeroRev_spec`), and the forward restoring-division emitter `emitDCDivFwd` (`emitDCDivFwd_spec`, quartic RM step bound ≤ 1200000*(n+1)^4 + 1000000*(n+1)^3 + 300000*(n+1)^2 + 100000). Closed end-to-end in `Stage4RMEmitDivCheckFull.lean`.
- `Stage4RMEmitDivCheckFull.lean` (`PvsBQP.Stage4.RMEmitDivCheckFull`): Completes the `divCheckG` register-machine emitter: reverse restoring-division loop `emitDCDivRev` (`emitDCDivRev_spec`, ≤ 1400000*(n+1)^4 + 900000*(n+1)^3 + 200000*(n+1)^2 + 100000), forward-check assembly `emitDCFwdCheck` (`emitDCFwdCheck_spec`), full Bennett reverse `emitDCRevCheck` (`emitDCRevCheck_spec`), and `emitDivCheckFamily : RM.Stmt 16`, proving end-to-end `divCheckFamily_pUniform : PUniformQuantum divCheckFamily` via `Stage4PolySize.polyTime_of_rm` in ≤ 2600000*(n+1)^4 + 2300000*(n+1)^3 + 3500000*(n+1)^2 + 1500000 (≤ 10000000*(n+1)^4) RM steps.
- `Stage4RMEmitGcd.lean` (`PvsBQP.Stage4.RMEmitGcd`): Register-machine emitter `emitEvenFactorCheckFamily : Stmt 25` for the clean-ancilla reversible even-factor check family `evenFactorCheckFamily` (`evenFactorCheckG 0 (n+3) (2*n+6) (n+2) (2*n+7)`, `ecTotal n = 10*n + 39` wires), with forward/reverse even-check emitters (`emitEvenCheckFwdAt_spec`, `emitEvenCheckRevAt_spec`), proving end-to-end `evenFactorCheckFamily_pUniform : PUniformQuantum evenFactorCheckFamily` via `Stage4PolySize.polyTime_of_rm` in `≤ 2000000 * (n + 1) ^ 2` RM steps. Also builds a 3-tier state-preserving `Stmt 25` emitter library (26 registers: `0` input, `1..6` Tier 1, `7..13` Tier 2, `14..21` leaf scratch, `22..25` gate-emitter scratch; every block restores its scratch and returns the caller state) with linear-offset (`ρ rB + c * (ρ rW + 1) + d`) forward and reverse emitters: `loadLin_spec`, `emitCopyLin_spec`/`emitCopyLinRev_spec`, `emitNotLin_spec`/`emitNotLinRev_spec`, `emitCCopyLin_spec`/`emitCCopyLinRev_spec`, `emitSelLin_spec`/`emitSelLinRev_spec`, `emitModAddAt_spec`/`emitModAddRevAt_spec`, `emitGeqLin_spec`/`emitGeqLinRev_spec`, and the restoring-division step `emitDivStepAt_spec`/`emitDivStepRevAt_spec`.
- `Stage4RMEmitGcdFull.lean` (`PvsBQP.Stage4.RMEmitGcdFull`): Tier-2 loop emitters on top of `Stage4RMEmitGcd`: `subOne_spec`, `subCopies_spec`, `zeroTier2_spec` (zeroes Tier-2 registers `7..13` in `≤ 42*B + 14` steps), forward restoring-division loop `emitDivLoopFwd_spec` (`≤ cnt * ((ρ rW + 1) * (2880*m + 470) + 3100*m + 1800) + 2` steps), state-preserving forward `divG` emitter `emitDivAt_spec` (`≤ (ρ rW + 1) * ((ρ rW + 1) * (2880*m + 470) + 3100*m + 1800) + 300*m + 200` steps), `divLoopG_snoc_shift`, reverse division-loop tail `emitDivLoopRevTail_spec` (`≤ k * ((ρ rW + 1) * (2880*m + 520) + 3300*m + 2300) + 2` steps), and full state-preserving reverse `divG` emitter `emitDivRevAt_spec` (`emitDivRevSetup_spec`, `emitDivRevPost_spec`, `emitDivRevAt_spec` in `≤ (ρ rW + 1) * ((ρ rW + 1) * (2880*m + 520) + 3400*m + 2400) + 3100*m + 2300` steps).
- `Stage4RMEmitGcdEuclid.lean` (`PvsBQP.Stage4.RMEmitGcdEuclid`): State-preserving forward and reverse RM emitters for `mulLoopG` and `euStepG` on top of `Stage4RMEmitGcdFull`: closed-form/snoc lemmas (`divRem_eq_succ`, `divR_eq_succ`, `mulRes_eq_succ`, `euBase_eq_succ`, `mulLoopG_snoc_shift`, `euLoopG_snoc_shift`), loop/counter helpers (`incN_spec`, `decN_spec`, `addMulLinLoop_spec`), forward/reverse `mulLoopG` (`emitMulLoopFwd_spec`, `emitMulStepRevEmit_spec`, `emitMulLoopRevTail_spec`), and full state-preserving forward & reverse Euclidean step emitters `emitEuStepAt_spec` (`≤ (ρ rW + 1) * ((ρ rW + 1) * (12192*m + 2076) + 15600*m + 7750) + 9900*m + 6550` steps, decomposed into `emitEuStepA_spec`, `emitEuStepB_spec`, `emitEuStepC_spec`) and `emitEuStepRevAt_spec` (`≤ (ρ rW + 1) * ((ρ rW + 1) * (12192*m + 2130) + 16000*m + 8150) + 17400*m + 11100` steps, decomposed into `emitEuStepCRev_spec`, `emitEuStepBRev_spec`, `emitEuStepARev_spec`).
- `Stage4RMEmitGcdClean.lean` (`PvsBQP.Stage4.RMEmitGcdClean`): Forward and reverse RM emitters for `euLoopG` and `invInitG` on top of `Stage4RMEmitGcdEuclid`: closed-form step-pointer lemmas (`eS_closed`, `euSize_closed`, `eS_add_state_eq`), forward `euLoopG` emitter `emitEuLoopFwd_spec` (`≤ k * ((ρ 1 + 1) * ((ρ 1 + 1) * (12192*m + 2076) + 15600*m + 8200) + 11500*m + 7500) + 2` steps), reverse `euLoopG` tail emitter `emitEuLoopRevTail_spec` (`≤ k * ((ρ 1 + 1) * ((ρ 1 + 1) * (12192*m + 2130) + 16000*m + 8600) + 19000*m + 12000) + 2` steps), and state-preserving forward/reverse `invInitG` emitters `emitInvInitAt_spec` (`≤ ρ rW1 * (512*m + 64) + 1200*m + 600` steps) and `emitInvInitRevAt_spec` (`≤ ρ rW1 * (512*m + 100) + 1200*m + 600` steps). Also provides generic `shiftStmt` / `exec_shiftStmt` / `runs_shiftStmt` register-shifting combinators and state-preserving forward/reverse `gcdCleanG` emitters (`emitGcdCleanAt_spec`, `emitGcdCleanRevAt_spec` on `Stmt 37`, Tier 0 = `0..11`, `≤ (ρ rW + 1) * ((ρ rW + 1) * ((ρ rW + 1) * (48768*m + 8412) + 64400*m + 32600) + 57800*m + 37000) + 3400*m + 2100` steps).
- `Stage4RMEmitGcdWitness.lean` (`PvsBQP.Stage4.RMEmitGcdWitness`): Palindrome lemmas (`evenFactorCheckG_reverse`, `divCheckG_reverse`, `gcdWitnessCheckG_reverse`), closed-form size lemmas (`loadG_two`, `divR_add_eq`, `divSize_closed`, `evenCheckSize_closed`), state-preserving forward/reverse `andChainAux` and `isZeroG` emitters on `Stmt 25` (`emitAndChainAt_spec`, `emitAndChainRevAt_spec`, `emitIsZeroAt_spec`, `emitIsZeroRevAt_spec`), and state-preserving `divCheckG` emitter `emitDivCheckAt_spec` on `Stmt 37` (Tier 0 = `0..11`, `≤ (ρ rW + 1) * ((ρ rW + 1) * (5760*m + 990) + 21900*m + 7760) + 23500*m + 12000` steps).
- `Stage4RMEmitGcdWitnessFull.lean` (`PvsBQP.Stage4.RMEmitGcdWitnessFull`): Closes the `Stage4GcdAG` / `evenOrGcdWitnessG` RM-emitter layer on `Stmt 37`: state-preserving `gcdWitnessCheckG` emitter `emitGcdWitnessAt_spec` (Tier 0 = `0..9`, `≤ (ρ rW + 1) * ((ρ rW + 1) * ((ρ rW + 1) * (97536*m + 16824) + 134560*m + 66190) + 138000*m + 82100) + 31000*m + 17000` steps), state-preserving `evenFactorCheckG` (`emitEvenFactorCheckAt_spec`) and `orAccumG` (`emitOrAccumAt_spec`) emitters, state-preserving `evenOrGcdWitnessG` emitter `emitEvenOrGcdWitnessAt_spec` (Tier 0 = `0..7`, `≤ (ρ rW + 1) * ((ρ rW + 1) * ((ρ rW + 1) * (195072*m + 33648) + 269120*m + 132380) + 292896*m + 167200) + 90000*m + 49000` steps), and end-to-end `PUniformQuantum` theorems via `Stage4PolySize.polyTime_of_rm`: `gcdWitnessCheckFamily_pUniform` (`≤ 2000000000 * (n + 1) ^ 6` steps) and `evenOrGcdWitnessFamily_pUniform` (`≤ 40000000000 * (n + 1) ^ 6` steps). The remaining post-processing RM emitters (CF sweep, prime-power, and the unified `shorPostProcUnifiedG`) were completed later in `Stage4RMEmitSweep`, `Stage4RMEmitSweepCore`, `Stage4RMEmitPrimePower` and `Stage4RMEmitPostProcUnified`, which prove `shorPostProcUnifiedFamily_pUniform`.

### Later post-processing emitters (unified Shor post-processing)

- `Stage4RMEmitSweep.lean` (`PvsBQP.Stage4.RMEmitSweep`): register-machine emitters for the order/half-witness and continued-fraction sweep layers, proving `shorHalfWitnessFamily_pUniform` and `cfSweepWitnessFamily_pUniform`.
- `Stage4RMEmitSweepCore.lean` (`PvsBQP.Stage4.RMEmitSweepCore`): shared sweep-emitter core used by the unified post-processing emitter.
- `Stage4RMEmitPrimePower.lean` (`PvsBQP.Stage4.RMEmitPrimePower`): tiered register-machine emitters for the `Stage4PrimePowerAG` circuits (`cappedMulCleanG`, `cappedPowLeG`, `nthRootCleanG`, `ppStepWitnessG`, `primePowerWitnessG`), forward and reverse, including `emitPrimePowerWitnessAt85_spec` and `emitPrimePowerWitnessRevAt85_spec`.
- `Stage4RMEmitPostProcUnified.lean` (`PvsBQP.Stage4.RMEmitPostProcUnified`): lifts the `emitEvenOrGcdWitnessAt` / `RevAt`, `emitPrimePowerWitnessAt85` / `RevAt85`, and `emitCfSweepWitnessAt` / `RevAt` emitters into one state-preserving emitter for `shorPostProcUnifiedG`, proving `emitShorPostProcUnifiedAt_spec` and `shorPostProcUnifiedFamily_pUniform : PUniformQuantum shorPostProcUnifiedFamily`.

### Removing the classical `N` dependence

- `Stage4BaseSelectNA.lean` (`PvsBQP.Stage4.BaseSelectNA`): lifts the register-sourced `N` into the circuits. `ctrlUICReg_eq_wrap_NA` writes `ctrlUICReg N j w` as `loadNrQ N w ++ ctrlUICRegNA j w ++ (loadNrQ N w).reverse`, and `buildK_conj_NA` shows that conjugating `buildK (ctrlUICRegNA)` by the lifted `icNr w` loader reproduces `buildK (ctrlUICReg N)`. The resulting `baseSelectCircuitNA w L S` and `kRunCircuitNA w L S K` depend only on `(w, L, S)` and `(w, L, S, K)`, with zero classical `N` and zero classical `a`. `baseSelectStateNA_eq`, `jointLawANA_eq` and `kJointLawNA_eq` give exact state and Born-rule equivalence at `L = numLevels N`, so `stage4_random_base_single_run_NA` (`≥ (5 / 24) / (log2 N + 1)`) and `stage4_krunNA_amplified_factoring` (`≥ 2 / 3`) carry over. `baseSelectCircuitNA_length_poly`, `kRunCircuitNA_length_poly`, `baseSelectCircuitNA_countH` and `kRunCircuitNA_countH` give polynomial gate bounds and exact Hadamard counts independent of `N`.

### Gaps A1–A4 (the circuit side: one `QuantumFamily` deciding `FactoringLang`)

- **Gap A1 — width sweep** (`Stage4WidthSweep.lean`, `PvsBQP.Stage4.WidthSweep`): `kRunCircuitNA w L S K` still had parameters `w`, `L = numLevels N`, `S`, `K` depending on `N`. This module computes every parameter from the input bit-length `n` and a candidate width `w'`: `sweepL w' = 2 w' + 1`, `sweepS n = 6144 * (2 n + 3)`, `sweepK w' = 10 * w'`. `widthSweepCircuit n` runs, in disjoint parallel, one `kRunCircuitNA w' (sweepL w') (sweepS n) (sweepK w')` block for every candidate width `w' ∈ [2, n]` (`candWidths`). Key results: `ne_two_pow_of_coprime_factors`, `tight_params`, `tight_width_mem_candWidths`, `sweepS_spec`, `sweepStateFrom_eq_tensor`, `margWeightFrom_sweepState`, `widthSweepLaw_eq_kJointLawNA`, `widthSweepCircuit_factoring_ge_two_thirds` and `widthSweepCircuit_factoring_ge_two_thirds_pairBits`, plus `widthSweepWires_poly`, `widthSweepCircuit_length_poly` and `widthSweepCircuit_countH`.
- **Gap A2 — reversible Kitaev decoder** (`Stage4KitaevDecodeAG.lean`, `PvsBQP.Stage4.KitaevDecodeAG`): an exact `Nat` Kitaev decoder and a clean-ancilla reversible `AG` circuit `kitaevDecodeG` (`kitaevDecodeNat_eq_decode`, `kitaevDecodeG_spec`, `kitaevDecodeG_eq_decode`), the tight-width selector `selectTightWidthG` (`selectTightWidthG_spec`), and the bridge from a successful Kitaev run to the unified Shor witness (`convergent_in_euIter`, `kitSuccess_to_cfDenom`, `factorSuccess_to_unifiedShorWitness_singleSplit`, `factorSuccess_to_unifiedShorWitness_of_le_k`).
- **Gap A3 — recursive splitting** (`Stage4RecSplitAG.lean`, `PvsBQP.Stage4.RecSplitAG`):
  - `composite_split_dichotomy`: every `M ≥ 2` is prime, an even composite, a perfect power, or an odd coprime composite.
  - `findSplitDivisor`: a deterministic single-node divisor extractor scanning the four Shor branches (even, direct GCD, `e`-th root for `2 ≤ e ≤ w`, and `T` continued-fraction convergents), with `findSplitDivisor_sound` and `findSplitDivisor_ne_zero_iff_unified`.
  - `recSplitAccept` over a write-once BFS splitting tree (`2*w - 2` steps, at most `w - 1` splits), with `recSplitAccept_sound` and `recSplitAccept_complete`.
  - Amplification: `stage4_krunNA_amplified_factoring_R` (`K = 15 * R * (Nat.log2 N + 1)` gives success `≥ 1 - 1 / (3 * R)`) and an adaptive union bound over `R` rounds, giving `recSplit_yes_ge_two_thirds` (`≥ 2/3` on YES) and `recSplit_no_eq_zero` (`= 0` on NO).
  - Circuits: `findSplitDivisorG_spec`, `findSplitDivisorG_spec_unclamped`, `recSplitG_spec`, `recSplitG_sound`, `recSplitG_complete`, and polynomial size bounds `findSplitDivisorSize_poly`, `length_findSplitDivisorG_poly`, `recSplitSize_poly`, `length_recSplitG_poly`.
- **Gap A4 — top-level family** (`Stage4FactoringFamily.lean`, `PvsBQP.Stage4.FactoringFamily`):
  - The amplified width-sweep round oracle `roundOracleCircuit n` over candidate widths `w' ∈ [2, n/2]`, with `K(w') = 30 * (n + 4) * w'` independent copies per width and per-round odd-composite factoring probability `≥ 1 - 1 / (6 * (n + 4))`.
  - The range embedding `embedRange` and the deferred-measurement step decomposition `acceptWeight_step_decomp`, reducing `R = 2 * (n + 4) - 2` sequential coherent rounds to the adaptive splitting analysis (`roundOracle_factoring_ge`).
  - Clean-ancilla reversible `AG` round components: `loadRoundOracleG`, `extractDivisorG` (`kitaevDecodeG` + `findSplitDivisorG`), `bfsStepDivG` and `finalCheckG`.
  - `factoringFamily : QuantumFamily` (`n < 6` trivial reject; `n ≥ 6` the full coherent `R`-round pipeline), with `factoringFamily_no_acceptWeight_zero` (acceptance weight exactly `0` on NO instances) and `factoringFamily_decides : DecidesQuantum factoringFamily FactoringLang`.
  - Polynomial bounds `factoringFamily_ancillas_poly` (ancillas `≤ 80000000 * (n + 1) ^ 7`) and `factoringFamily_gates_poly` (gates `≤ 60000000000000 * (n + 1) ^ 11`), the bridge `factoringFamily_uniform_implies_open` (`Uniformity.pUniform.quantum factoringFamily → FactoringInUniformBQPOpen`), and `factoringLang_in_nonUniform_BQP : BQP Uniformity.nonUniform FactoringLang`.

### Gaps B1–B3 (the uniformity side: a polynomial-time emitter for `factoringFamily`)

- **Gap B1 — controlled-`U` emitter** (`Stage4RMEmitCtrlU.lean`, `PvsBQP.Stage4.RMEmitCtrlU`): state-preserving register-machine emitters for the in-circuit controlled modular multiplication core `ctrlUICRegNA j w` at an arbitrary wire offset `off`. It includes wire-shift lemmas (`shiftAG_toQ`, `shiftAG_compile`, `shiftAG_setupICRegNA`, `shiftAG_mulLICRegNA`), `Stmt 37` emitters (`emitPowClean37_spec`, `emitInvClean37_spec`, `emitSetMG37_spec`, `emitCore37_spec`), `Stmt 49` emitters (`emitSetupICRegNA49_spec`, `emitMulLICRegNA49_spec`, `loadICAddrs49_spec`, `zeroICAddrs49_spec`, `emitCtrlUICRegNA49_spec`, `emitCtrlUICRegNAAt49_spec`), and `ctrlUICRegNAFamily_pUniform : PUniformQuantum ctrlUICRegNAFamily`.
- **Gap B2 — round-oracle emitter** (`Stage4RMEmitRoundOracle.lean`, `PvsBQP.Stage4.RMEmitRoundOracle`): emitters for `roundOracleCircuit n` at an arbitrary wire offset, covering `hadamardA`, `Kitaev.buildK` / `kitSched`, `baseSelectCircuitNA`, `kRunCircuitNA` and `roundOracleCircuit`. It proves `embedRange` alignment lemmas (`embedRange_liftGate`, `packCircuit_embedRange`, `sweepCircuitR_embedRange`, ...), `Stmt 65` emitter specs (`emitCtrlUCall65_spec`, `emitKitBlocks65_spec`, `emitBaseSelectAt65_spec`, `emitKRunAdvance65_spec`, `emitSweepRange65_spec`, `emitRoundOracleAdvance65_spec`, `emitRoundOracleAdvance65_ffRoundQ`), and `roundOracleFamily_pUniform : PUniformQuantum roundOracleFamily` (at most `4000000000000000000000000 * (n + 1) ^ 14` RM steps).
- **Gap B3 — uniform assembly** (`Stage4RMEmitKitaev.lean`, `Stage4RMEmitRecSplit.lean`, `Stage4RMEmitFactoring.lean`):
  - `Stage4RMEmitKitaev.lean` (`PvsBQP.Stage4.RMEmitKitaev`): state-preserving forward and reverse register-machine emitters for `kitaevDecodeG` on `Stmt 37` (`emitKitaevBaseLevelAt37_spec`, `emitKitaevStepLevelAt37_spec`, `emitKitaevDecodeLoopFwd37_spec`, `emitKitaevDecodeLoopRev37_spec`, `emitKitaevDecodeAt37_spec`, `emitKitaevDecodeRevAt37_spec`).
  - `Stage4RMEmitRecSplit.lean` (`PvsBQP.Stage4.RMEmitRecSplit`): state-preserving emitters for the `Stage4RecSplitAG` circuits and the BFS / final-check steps, including `emitFindSplitDivisorFwd77_spec`, `emitFindSplitDivisor77_spec`, `emitBfsStepDiv61_spec` and `emitFinalCheck61_spec`.
  - `Stage4RMEmitFactoring.lean` (`PvsBQP.Stage4.RMEmitFactoring`): the full uniform register-machine emitter `emitFactoringFamily103` (declared `private`) for `factoringFamily`. It includes `shiftUpAG` translation lemmas (`embedRange_mapQGate_ffWireMap`), `emitParsePairMapped20_spec`, `emitLoadRoundOracle85_spec`, `emitExtKitaev95_spec`, `emitExtFsd95_spec`, `emitExtractDivisor95_spec`, and the outer round loop, with a polynomial step bound. It concludes:

    ```lean
    theorem factoringFamily_pUniform : PUniformQuantum factoringFamily
    theorem factoringInUniformBQP : FactoringInUniformBQPOpen
    ```

    `factoringInUniformBQP` is `factoringFamily_uniform_implies_open factoringFamily_pUniform`.

### Stage 4 status of the earlier residual `Prop`s

- **Proved:** `FactoringInUniformBQPOpen` (`factoringInUniformBQP`); `ModMulCircuitOpen` (`modMulCircuit`); `SetupICFrameOpen` (`SetupICFrameOpen_holds`); `CtrlUICSpecOpen` (`CtrlUICSpecOpen_holds`); `CtrlUInCircSpecOpen` (`ctrlUInCirc_spec`), which is also `Stage3AmplifiedInCircuitOpen` by definition.
- **Not formalized:** `AncillaFreeObstructionOpen`, the ancilla-free parity obstruction. It is an unused `Prop`, and the clean-ancilla route does not depend on it.
- **Deferred:** `CtrlUInCircuitUnboundedOpen` (alias `CtrlUInCircuitOpen`), unused.
- **Residual `Prop`s stated along the way:** `ReversiblePostProcOpen` and `RMEmitterFactorOpen` (`Stage4PolySize.lean`) recorded the two residuals (1) and (2) above. No theorem in the repository names either `Prop` as proved. What is proved instead is the concrete family: `factoringFamily_decides`, `factoringFamily_ancillas_poly`, `factoringFamily_gates_poly` and `factoringFamily_pUniform`.

Nothing in Stage 4 proves `P = BQP`.
## Earlier Stages & Companion Modules

### Proved Theorems

* `p_subset_bqp`: `P U ⊆ BQP U` for every `Uniformity` (zero-error simulation with `2×` gate overhead and `0` Hadamard gates).
* `uniform_p_subset_bqp`: `UniformP ⊆ UniformBQP`, i.e. `P Uniformity.pUniform ⊆ BQP Uniformity.pUniform`, with uniformity preservation proved constructively (`pUniform_compile`, `compileMachine_sim`).
* `evalClassicalGate_fresh_nand`: Verifies `ClassicalGate` computes exact NAND on fresh ancilla wires.

### Open Statement

The headline open statement is uniform equality, pinned in `Properties.lean`:

```lean
def P_eq_BQP_uniform : Prop := UniformP = UniformBQP
```

This is `P_eq_BQP Uniformity.pUniform`. The more general `P_eq_BQP U` is still defined for an arbitrary `Uniformity` parameter and can be proved or refuted by choosing a degenerate `U`; only the `pUniform` instance is P-uniform in the usual sense. Under `Uniformity.nonUniform`, the same definitions are `P/poly` and `BQP/poly`.

### Properties (`Properties.lean`)

* `P_eq_BQP_uniform`: the open statement above.
* `encodeClassicalCircuit_injective` and `encodeQuantumCircuit_injective`: the circuit encodings used for P-uniformity are injective (for a fixed input width `n`).
* `applyQGate_norm_preserving`, `runQuantum_norm_preserving`, `runQuantum_acceptWeight_le`, and `accepts_not_rejects`: the unnormalized squared ℓ₂ norm of a state vector equals `2^hadamards` after any gate if it held before, and therefore after `runQuantum` from a basis state; acceptance weight is at most that norm; the `≥ 2/3` and `≤ 1/3` thresholds are disjoint.
* `compileMachine_time_bound` and `compileMachine_circuit_time_bound`: standalone statements of the compiler's `≤ 3 * t` time bound.
* `Factoring` and `factoring_search_of_p_eq_bqp`: `Factoring` is the standard decision language on bitstrings encoding a pair ⟨N, K⟩ (`N` has a nontrivial divisor in [2, K]). Assuming `Factoring ∈ UniformBQP` (a hypothesis) and `P_eq_BQP_uniform`, the theorem produces a P-uniform classical circuit family and a binary search (`findSmallestFactor`) that, for every composite `N`, returns the smallest divisor r ≥ 2 (correctness proved).
* Primality and query bound (sections 6–7): `smallest_divisor_isPrime` (a divisor ≥ 2 with no smaller divisor ≥ 2 is `IsPrime`); `searchFactorQueries` / `findSmallestFactorQueries` count oracle calls, with `findSmallestFactorQueries_le : count ≤ (encodeNatBits N).length` and `two_pow_pred_encodeNatBits_le : 2^(length − 1) ≤ N` (so the length is ⌊log₂ N⌋ + 1); `searchFactorCounted_spec` proves the instrumented search `searchFactorCounted` returns exactly `searchFactor`'s result and a count equal to `searchFactorQueries`. `factoring_search_prime_and_queries` combines these with `factoring_search_of_p_eq_bqp`: under the same two hypotheses, the returned `r` is prime and the search makes at most ⌊log₂ N⌋ + 1 oracle queries. Stage 4 proves the corresponding membership for `FactoringLang` (`factoringInUniformBQP`), which uses the `pairBits` encoding rather than the `encodePairBits` encoding of `Factoring`; `Properties.lean` itself contains no theorem relating the two encodings and does not prove `UniformBQP Factoring`; that membership is proved separately by the bridge `PvsBQP.Stage4.FactoringBridge.factoring_in_uniform_bqp : PvsBQP.UniformBQP PvsBQP.Factoring` (`Stage4FactoringBridge.lean`; see [Status at a Glance](#status-at-a-glance)). Still not proved: that the search is a polynomial-time machine (it is a Lean function over a P-uniform circuit family's evaluation).

### Stage 1: Shor number theory (`ShorNumberTheory.lean`)

Classical post-processing core of Shor's algorithm, with zero external dependencies. This does not by itself prove `UniformBQP Factoring`; that is a hypothesis of `factoring_search_of_p_eq_bqp` and `factoring_search_prime_and_queries`. Splitting density is done (Stage 2: `good_base_density` in `ShorDensity.lean`, the `≥ 1/2` good-base density for `N = m·n` with `m, n ≥ 3` coprime; this is the number-theoretic splitting lemma only, not factoring in P or a proof of `UniformBQP Factoring`). The later stages (Stage 3 circuits and Kitaev phase estimation, without a QFT, and the uniform DTM emitter) are covered below and in Stage 4.

* Euclid / Bézout: `egcdAux` is the extended Euclidean algorithm. `egcdAux_spec` proves it returns a greatest common divisor `d` of `a` and `b` together with Bézout coefficients (`d = x·a + y·b` in `Int`). `euclid_lemma`: if `gcd(a, b) = 1` and `a` divides `b·c`, then `a` divides `c`.
* `shor_split_of_even_order`: if `N ≥ 2`, `a^(2m) ≡ 1 (mod N)`, `a^m ≢ 1 (mod N)` and `a^m ≢ −1 (mod N)` (written `a^m % N ≠ N − 1`), then `g = gcd(a^m − 1, N)` is a nontrivial divisor of `N` (`2 ≤ g < N` and `g ∣ N`). The lemma does not require the order to be minimal, or `gcd(a, N) = 1`.
* `legendre_convergent`: if `q > 0`, `b > 0`, `gcd(a, b) = 1` and `2·b·|p·b − a·q| < q` (the integer form of `|p/q − a/b| < 1/(2b²)`), then `(a, b)` equals the continuants `(h, k)` of some nonempty prefix of the continued-fraction expansion `cfTerms p q`.

### Stage 2 (splitting / density) — CLOSED

`ShorSplitting.lean` + `ShorDensity.lean`:

**Proved:** CRT, orders (`ord_eq_lcm`), odd-prime-power square-root uniqueness,
good-base splitting, perfect powers / even case, decide counts for N=15,21,35;
Miller–Rabin ψ route culminating in `good_base_density`:
`unitCount N ≤ 2 * goodCount N` for `N = m*n` with `m,n ≥ 3` coprime.
No `sorry`; axioms only `propext`, `Classical.choice`, `Quot.sound`.

### Stage 3 (Kitaev phase estimation, real encoding) — PROVED end to end against abstract `U` (distribution level)

`RealEncoding.lean`, `ShorAnalytic.lean`, `KitaevTest.lean`, `KitaevDecode.lean`,
`KitaevClosure.lean`, `Hoeffding.lean`, `TrigCircle.lean`, `CircleConstruct.lean`, `CReal.lean`,
`KitaevCompose.lean`, `KitaevJoint.lean`, `KitaevEndToEnd.lean`, `CoprimeDensity.lean`,
`Stage3Amplified.lean` (gate set stays exactly `{X, CNOT, Toffoli, H}`; no
QFT, no `R_k`):

**Proved:** exact 1-qubit real encoding `Φ(x+iy) = x|0⟩_I + y|1⟩_I` (real gates commute with
`Φ`; `[CNOT c I, H I, CNOT c I, H I]` is exactly controlled-`S†`; integer weight bridge
`acceptWeight Φψ = ‖Π ψ‖²_ℂ`); exact cos-/sin-Hadamard tests for an ABSTRACT controlled-`U`;
`Cx` over any ordered field, root-of-unity orthogonality, binomial moments and Chebyshev;
the trig-free bottom-up decoder (`decode_correct`, error `< 1/(2N²)`); Legendre glue; and
`stage3_core`: good base + `gcd(s,r)=1` + per-level estimates within `1/8` ⇒ `s/r` is a
convergent of the decoder output and `gcd(a^(r/2)-1, N)` is a nontrivial factor.
`hoeffding_rational : HoeffdingRational F` (every ordered field, purely rational Chernoff +
AM–GM, no `exp`): `Pr[|X - Sp| ≥ Sδ] ≤ 2(1-δ²)^S`, so each estimate fails with probability
`≤ 2(255/256)^S` and `S = 256⌈log₂(24L)⌉ = O(log L)` shots per estimate give total failure
`≤ 1/6` over the `2L` estimates (`union_bound_hoeffding`).
`trig_model_exists` (concrete `creal_trigModel : TrigModel CReal`): the Cauchy reals over
`Rat` as a `Lean.Grind` ordered field, Archimedean and complete at geometric rates
(`CReal.lean`); in any such field a dyadic circle built from square roots by half-angles
gives `cos(2πθ)`, `sin(2πθ)` for rational `θ` (`CircleConstruct.lean`), and every
`TrigModel` field follows (`TrigCircle.lean`) — no power series, `π` or IVT.

`kitaev_composition` (`KitaevCompose.lean`): the concrete multi-control builder `buildK` over
`{X, CNOT, Toffoli, H}` and its branch semantics.  `kitaev_joint_law` (`KitaevJoint.lean`): the
eigenbasis joint law `(1/r)·Σ_s Π_i Bern_i`.  `stage3_single_run` (`KitaevEndToEnd.lean`): for
ANY exact controlled-`U_a^{2^j}` circuits (`ImplementsCtrl` w.r.t. modular multiplication
`mulInvPerm`) and a good base, one Kitaev run succeeds with probability
`≥ (5/6)·#{0<s<r, gcd(s,r)=1}/r`, and every successful outcome decodes to a nontrivial factor.

`coprime_density` (`CoprimeDensity.lean`, from scratch): `φ(r) ≥ r/(log₂ r + 1)` — an
`Ω(1/log r)` floor, so one run succeeds with probability `≥ (5/6)/(log₂ N + 1)` (not a constant).
`stage3_amplified` (`Stage3Amplified.lean`): `3(log₂ N + 1)` independent runs (product of the
circuit's outcome law, total mass `1` proved) contain a successful run with probability `≥ 2/3`.

The earlier `Stage3ClosureOpen` turned out to be DEGENERATE (provable classically,
`stage3ClosureOpen_degenerate`, because its `factorOut` may depend on `N`) and is retired.
All results are relative to an abstract `U` and are at the level of outcome distributions;
Stage 4 (one circuit holding the `K` runs, reversible post-processing / output bit, random base selection, uniformity, modular exponentiation circuit) is carried out in the Stage 4 section above, where the modular multipliers are explicit circuits.  Nothing here
proves `P = BQP`.

### Deferred measurement (`DeferredMeasurement.lean`)

Gates that never target a set of wires `W` (they may still use wires of `W` as controls) commute with projecting the state onto any fixed computational-basis value of `W`. The final acceptance weight is then the sum, over all values of `W`, of the acceptance weight of the same circuit run on that branch, and the unnormalized squared norm splits the same way.

* `applyQGate_proj` / `evalQGates_proj`: a gate (resp. gate list) whose target(s) a predicate `P` ignores commutes with `proj P`.
* `acceptWeight_eval_eq_sumBranches` / `acceptWeight_eval_single`: if `gs` is control-only on a wire list `W` (or a single wire `w`), the final acceptance weight is the sum of the branch weights.
* `stateNormSq_eq_sumBranches` / `stateNormSq_single`: the unnormalized squared norm is the sum of the branch norms.
* `applyQGate_add` / `applyQGate_smul` / `evalQGates_add` / `evalQGates_smul`: `applyQGate` and `evalQGates` are linear in the amplitudes.
* `evalQGates_stateNormSq` / `acceptWeight_branch_le`: running `gs` multiplies the squared norm by `2^hCount gs`, so a branch's acceptance weight is at most its scaled norm.

Limitations: measured wires are control-only afterwards (gates that later target a wire in `W` are out of scope); branches are indexed by predicates (conjunctions of `wireIs w b`), not by an explicit value `v`; weights stay in exact integer arithmetic (no probability-level equation is stated); `QState.add` takes `hadamards` from the first state and assumes both states have the same scale.

### Classical simulation (`ClassicalSimulation.lean`)

Exact path-sum simulation of `{X, CNOT, Toffoli, H}` circuits. X, CNOT and Toffoli permute basis states; each H doubles the number of branches.

* **PROVED** `evalQGates_basis_amp`: every amplitude of `evalQGates gs (basisState s)` equals the signed count of branches in `paths gs s` ending at that basis state. `acceptWeight_eq_pairWeight`: the acceptance weight is an exact sum over pairs of branches (`4^hCount` terms, no sum over all `2^m` basis states).
* **PROVED** `simAccept_iff` / `bqp_decided_by_simAccept`: the classical procedure `simAccept` decides every `BQP U` language, for any uniformity `U`.
* **PROVED** cost: `paths_length` (`2^hCount` branches), `pathSteps_le`, `simCost_le` (`simCost ≤ (m+1)·(|gs|+2)·4^hCount`). `simCost` is a stated cost model (`m + 1` bit operations per recursion step and per branch pair), not a machine-level count.
* **PROVED** `logHadamard_simCost_poly` / `logHadamard_bqp_classical`: with polynomially many ancillas and gates and `hCount ≤ c·log₂ n + d` (`LogHadamard`), `simCost` is polynomial in `n`.
* **PROVED** `hfree_bqp_in_P_nonUniform`: Hadamard-free bounded-error families compile to the repo's classical circuits (one extra zero ancilla, at most twice the gates), giving `P/poly`.
* **REFUTED** `not_all_bqp_families_logHadamard`: "every polynomial-size bounded-error family has `O(log n)` Hadamards" is false. Witness: `doubleHWall` (`H_i H_i` on every wire, `hCount = 2(n+1)`, `4^(n+1)` paths), which decides the empty language. This is a limit of this simulation method, not a proof that `BQP ⊄ P`.

The `MultiTapeDTM`-level statement (`SimAcceptTMGap`) is proved in `LogHUniform.lean` (`LogHUniform.simAcceptTMGap`), via the log-Hadamard circuit compiler and its emitter rather than a machine literally running `simAccept`. As a corollary, `LogHUniform.hfree_puniform_bqp_in_uniformP`: P-uniform Hadamard-free polynomial-size BQP families decide languages in `UniformP` (the H-free family is a log-Hadamard family with `c = d = 0`; the overhead is that of the general emitter, and a dedicated P-uniformity proof for the gate-by-gate `compileHFree` is not done). Not proved: any bound on the Hadamard count of an arbitrary `UniformBQP` language (that is exactly `SparseHadamardConjecture`).

### Sparse-Hadamard conjecture (`SparseHadamard.lean`)

`SparseHadamardConjecture`: every `UniformBQP` language has some P-uniform polynomial-size deciding family with `O(log n)` Hadamard gates. It is definitionally `LogHadamardLemma` (`sparseHadamard_iff_logHadamardLemma`).

* **PROVED** `hCount_compileGates`, `uniformP_hfree_family`: the classical-to-quantum compiler (`NAND ↦ [Toffoli, X]`) emits no Hadamards, so every `UniformP` language has a P-uniform H-free deciding family.
* **PROVED** `sparseHadamard_of_P_eq_BQP`: `P_eq_BQP_uniform → SparseHadamardConjecture`.
* **PROVED** `sparseHadamard_classical_decider`: the conjecture gives every `UniformBQP` language a classical decider `simAccept` with polynomial `simCost`.
* **PROVED (`LogHUniform.lean`)** `SimAcceptTMGap` (`LogHUniform.simAcceptTMGap`): P-uniform polynomial-size log-Hadamard deciding families give `UniformP`. Previously a labeled gap; closed by the uniform emitter below.
* **PROVED (given the gap)** `P_eq_BQP_of_sparseHadamard`, `sparseHadamard_iff_P_eq_BQP : SimAcceptTMGap → (SparseHadamardConjecture ↔ P_eq_BQP_uniform)`.
* **PROVED (unconditional, `LogHUniform.lean`)** `LogHUniform.P_eq_BQP_of_sparseHadamard : SparseHadamardConjecture → P_eq_BQP_uniform` and `LogHUniform.sparseHadamard_iff_P_eq_BQP : SparseHadamardConjecture ↔ P_eq_BQP_uniform`. `SparseHadamardConjecture` itself remains open, so this does **not** prove `P = BQP`; it shows the two statements are equivalent with no remaining engineering assumption.
* **PROVED (refinement of the gap)** `SimAcceptGap.lean`: `simAcceptTMGap_of_compiler : Nonempty LogHCompiler → SimAcceptTMGap`, hence `sparseHadamard_iff_P_eq_BQP_of_compiler`; `logHadamard_in_P_nonUniform_of_compiler`. `UniformP` here is circuit uniformity, so the gap is a quantum-to-classical circuit compiler with (i) correctness against `simAccept`, (ii) polynomial size on log-Hadamard families, (iii) a polynomial-time `MultiTapeDTM` emitting it. (i) and (ii) are proved in `LogHadamardCompiler.lean`; (iii) is proved in `LogHUniform.lean` (`compile_pUniform`, `logHCompiler : LogHCompiler`).
* **OPEN (equivalent to P = BQP)**: `SparseHadamardConjecture` itself. The equivalence `SparseHadamardConjecture ↔ P_eq_BQP_uniform` is unconditional (`LogHUniform.sparseHadamard_iff_P_eq_BQP`; the TM gap is closed), so the conjecture itself is the open question: proving or refuting it is exactly as hard as `P = BQP`. Nothing here proves either direction.
* **PROVED** Hadamard cancellation: `cancelHH` removes adjacent `H_a H_a` pairs; `cancelHH_spec` (amplitudes scale by `2^k`, `hCount` drops by `2k`), `normCircuit_accepts_iff`, `normFamily_decides`. `doubleHWall_normalizes`: the counterexample above normalizes to an H-free family deciding the same language, so it is not a counterexample to the conjecture. (P-uniformity of the normalized family is not proved.)

Restricted gate sets: X, CNOT and Toffoli are classical reversible gates, so "Toffoli + H only" is the repo's model already and does not help. Toffoli + H is universal for BQP (Shi 2003; Aharonov 2003; literature, not proved here). Clifford + T is not in the model. Factoring is not known to be BQP-complete; a sparse-Hadamard family for factoring would put factoring in classical polynomial time, and no attempt is made to prove that.

### Log-Hadamard path-sum compiler (`LogHadamardCompiler.lean`)

An oblivious classical NAND circuit `LHC.compile c` that evaluates the path-sum acceptance test. It has three stages. The branch stage runs `2^h` copies of the circuit with Hadamard branch bits hard-wired and sign wires. The pair stage compares every ordered pair of branches and shifts a one-hot counter of length `2·4^h + 1`. The output stage XORs the accepting counter cells.

* **PROVED** `LHC.compile_correct : evalClassical (compile c) x = simAccept c x` for every quantum circuit (any Hadamard count).
* **PROVED** `LHC.compile_size_le`: for any `P ≥ 4^h`, ancillas `≤ 1 + P(M + 1 + P) + P(2P + 2M + 6) + 2P + 2` and gates `≤ P(2n + 7g) + 1 + P(7M + 22 + 12P) + 4P + 2` (`M = n + ancillas`, `g = #gates`). So size is `O(4^h (n + g + M) + 16^h)`. The one-hot counter replaces binary ripple counters, which is why the `16^h` term appears.
* **PROVED** `LHC.compile_size_poly`, `LHC.logHCircuitCompiler : LogHCircuitCompiler`.
* **PROVED (unconditional)** `logHadamard_bqp_in_P_nonUniform`: a bounded-error family with polynomially many ancillas and gates and `O(log n)` Hadamards decides a language in `P/poly`.
* **PROVED** the `uniform` field of `LogHCompiler` (`LogHUniform.compile_pUniform`): a polynomial-time `MultiTapeDTM` emits `encodeClassicalCircuit (compile (f n))` from `1^n` for P-uniform polynomial-size log-Hadamard families. Hence `LogHUniform.logHCompiler : LogHCompiler` and `LogHUniform.simAcceptTMGap`.

### The uniform emitter (`RMCore`, `RegisterMachine`, `RMLib`, `RMExpr`, `RMGate`, `RMScan`, `RMEmit`, `RMPair`, `RMStage`, `RMBranch`, `RMTop`, `LogHUniform`)

**Status: complete. Fills `LogHCompiler.uniform` and proves `SimAcceptTMGap`. No `sorry`; `#print axioms` on the headline theorems shows only `propext`, `Classical.choice`, `Quot.sound`.**

- `RMCore.lean`: unary counter machines that also read a fixed buffer `w : List OutSym`. Flat
  code and structured programs (`Stmt`) with big-step `Exec`, plus a verified compiler
  (`Stmt.compile_correct`, `Stmt.reach_of_exec`).
- `RegisterMachine.lean`: `Full M code : MultiTapeDTM (kf + R + 4)` (copy `n`, rewind, run the
  generator into a 3-tape buffer, run `code`), with the exact-step simulation `full_haltsIn` and
  `polyTime_compose`: if `gen` is `PolyTimeComputable` and a `Stmt` program maps `(n, gen n)` to
  `enc n` with polynomial cost, then `enc` is `PolyTimeComputable`.
- `RMLib.lean`: `Runs` (an `Exec` with a cost bound), `Runs.loop`, `clear`/`move`/`copy`/`halve`/
  `double`, `emitNat_spec`, `readNat_spec`.
- `RMExpr.lean`: cost shapes `cb B c d = c * (B + 1) ^ d`, counted `forN` loops, and an arithmetic
  expression compiler (`Ex`: `+`, truncated `-`, `*`) with `Ex.into_spec`.
- `RMGate.lean`: the gate macro `gate`, which replicates `NG.ok` (in range, `in ≠ out`) and emits the
  `encodeClassicalGate` of `NG.toCG` exactly when it is defined (`gate_spec`); `E W gs` is the
  encoding of `gs.filterMap (NG.toCG W)`.
- `RMScan.lean`: `readN`, `setE`, and the gate-list scanner `scan_spec` (parses
  `encodeQuantumGates gs` and runs one action per gate, with a state invariant).
- `RMEmit.lean`: `notG`/`copyG`/`andG` macros, the layout state `G c`, `loopE`, and the output stage
  (`outStage_spec`).
- `RMPair.lean`, `RMStage.lean`: the pair gadget (`pairBlock_spec`) and the pair stage over all
  ordered branch pairs (`pairStage_eq`, `pairStage_spec`).
- `RMBranch.lean`: branch bits from a counter (`bitsOf_eq_dec`), the four simulation actions, the
  branch body (copy input, re-parse the gates, simulate one branch) and `branchStage_spec`.
- `RMTop.lean`: setup (read the header, count Hadamards, compute `2^H` and every layout constant),
  header emission, and `emitter_spec`:

  ```
  100 * (n + Ac c) + 100 + |encodeQuantumCircuit c| ≤ B →
    Runs (encodeQuantumCircuit c) emitter (init0 n) _ (G c) _ (cb B 300000 5)
      (encodeClassicalCircuit (LHC.compile c))
  ```

  So the emitter outputs exactly `encodeClassicalCircuit (compile c)` in at most
  `300000 * (B + 1) ^ 5` structured steps.
- `LogHUniform.lean`: `B` is polynomial in `n` on polynomial-size log-Hadamard families
  (`compile_size_poly` bounds `Ac`, `PolyTimeComputable.length_bound` bounds the input buffer),
  so `polyTime_compose` gives `compile_pUniform`. Then come `logHCompiler : LogHCompiler`,
  `simAcceptTMGap : SimAcceptTMGap`, `P_eq_BQP_of_sparseHadamard`, and
  `sparseHadamard_iff_P_eq_BQP : SparseHadamardConjecture ↔ P_eq_BQP_uniform`, all unconditional.

### Statement drafts (nothing proved)

- `Forrelation.lean`: a statement-only formalization of Aaronson's forrelation problem
  (the forrelation sum with the exact integer encoding, the flat/forrelated promise
  predicates, a minimal classical query-tree model, and a model of explicit
  circuit-described instances). It contains no theorems and no new postulates. The
  settled facts (O(1) quantum queries; classical Omega~(2^(n/2)) queries,
  Aaronson-Ambainis 2015) are only recorded as reference. The open statements are the
  Props `ForrelationClassicalSimulationHard` (no classical circuit of size o(2^(n/2))
  distinguishes the explicit instances) and the weaker `ForrelationNoPolySizeSimulation`.
  These are hardness conjectures about a promise problem and non-uniform circuits; they
  are not `P_eq_BQP_uniform`. See the file header for the ambiguities.
