#!/usr/bin/env python3
"""Axiom check for key Stage 4 theorems in HeywoodGeblomi/p-equals-bqp.

Runs `lake env lean --stdin` from the repository root, importing the key
Stage 4 modules and emitting `#print axioms <fully-qualified name>` for each
key theorem.  Standard library only (no external dependencies).

Exits nonzero if:
  * `lake env lean` exits nonzero, or prints an error (e.g. unknown constant);
  * any expected theorem is missing from the `#print axioms` output;
  * any theorem depends on an axiom outside {propext, Classical.choice, Quot.sound}
    (in particular `sorryAx`, or `Lean.ofReduceBool` / `Lean.trustCompiler`
    introduced by `native_decide`).

Output forms handled:
  'Foo.bar' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Foo.bar' does not depend on any axioms
(The axiom list may be wrapped across several lines.)

Usage (from the repo root, after building the modules):
  python3 scripts/check_axioms.py
  python3 scripts/check_axioms.py --parse-only OUTPUT.txt   # parse saved output
"""
import argparse
import os
import re
import subprocess
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

IMPORTS = [
    "Stage4RMEmitPostProcUnified",  # transitively imports Stage4RMEmitPrimePower and Stage4PostProcUnifiedAG
    "Stage4BaseSelectNA",           # transitively imports Stage4PolySize, Stage4KRun, Stage4BaseSelect
    "Stage4WidthSweep",             # transitively imports Stage4BaseSelectNA
    "Stage4KitaevDecodeAG",         # transitively imports Stage4WidthSweep, Stage4PostProcUnifiedAG
    "Stage4RecSplitAG",             # transitively imports Stage4KitaevDecodeAG
    "Stage4FactoringFamily",        # transitively imports Stage4RecSplitAG
    "Stage4RMEmitCtrlU",            # transitively imports Stage4RMEmitModPow, Stage4FactoringFamily
    "Stage4RMEmitRoundOracle",      # transitively imports Stage4RMEmitCtrlU
    "Stage4RMEmitKitaev",           # transitively imports Stage4KitaevDecodeAG, Stage4RMEmitGcd
    "Stage4RMEmitRecSplit",         # transitively imports Stage4RecSplitAG, Stage4FactoringFamily
    "Stage4RMEmitFactoring",        # transitively imports Stage4RMEmitRoundOracle, Stage4RMEmitKitaev, Stage4RMEmitRecSplit
    "Stage4FactoringBridge",        # bridges Stage4 factoring stack to Properties.Factoring (UniformBQP PvsBQP.Factoring)
    "CliffordSimulation",           # Gottesman-Knill classical simulation for Toffoli-free {X, CNOT, H} circuits
    "CliffordUniform",              # P-uniform classical simulation (UniformP) for Toffoli-free {X, CNOT, H} circuits
    "SparseHadamardAttack",         # classical H-reduction compiler, barriers, and sharp open-seam reductions
    "ReduceHUniform",               # polynomial-time TM emitter closing ReduceHPUniformOpen
    "LogToffoliSimulation",         # Heisenberg Pauli-branching O(log n)-Toffoli simulation + IP lower bound
    "LogToffoliUniformCore",        # oblivious compileLogToffoli circuit + correctness + polynomial size bounds
    "LogToffoliUniform",            # P-uniform RM emitter closing LogToffoliSimGap (UniformP for O(log n)-Toffoli)
    "InterferenceAttackCore",       # canonical H-prefix split, SplitLogToffoli compiler, strict separation, reduceHT, IP circuit
    "InterferenceAttackUniform",    # refutation of LogToffoliConjecture, SplitLogToffoli in UniformP, exact seam equivalences & Factoring
    "BitArrayRM",                   # 2-tape bit-array RM extension for polynomial-time circuit transformations
    "FinalInterferenceAttackCore",  # exact quantum backward light-cone pruning, BPP decomposition, integer Feynman path-sum
    "FinalInterferenceAttackUniform",
    "ElimZeroCtrlUniform",
    "CancelAdjTUniform",
    "NormalizeConeHTUniform", # P-uniform cone pruning, strict separation, tightest irreducible residual seams
    "PropBasisCore",          # exact forward known-basis (|0>/|1>) propagation & normalizeConeBasisHT
    "PropBasisUniform",       # P-uniform propBasis, strict separation over normalizeConeHT, tightened open residual
    "CommuteCancelCore",      # exact non-adjacent commuting self-inverse cancellation & normalizeConeCommute
    "CommuteCancelUniform",   # P-uniform cancelCommuting, strict separation over normalizeConeBasisHT, tightened open residual
    "CascadeCore",            # full-gate commuting self-inverse cancellation (incl. H) & normalizeConeCascade
    "CascadeUniform",         # P-uniform cancelCommutingAll, strict separation over normalizeConeCommute, tightened open residual
    "PropPlusCore",           # 4-state Z/X-basis (|0>/|1>/|+>/unknown) propagation & normalizeConePlus
    "PropPlusUniform",        # P-uniform propPlus, strict separation over normalizeConeCascade, tightened open residual
    "PropZXCore",             # 5-state Z/X-basis (|0>/|1>/|+>/|->/unknown) propagation & normalizeConeZX
    "PropZXUniform",          # P-uniform propZX, strict separation over normalizeConePlus, tightened open residual
    "TableauToffoliCore",     # live stabilizer-tableau-guided Toffoli elimination & normalizeConeTableau
    "TableauToffoliUniform",  # P-uniform tableauElim, Bell-pair strict separation over normalizeConeZX, tightened open residual
    "StabRankCore",           # exact stabilizer-rank / sum-of-Cliffords Toffoli decomposition & Z-orthogonal splitting
    "StabRankUniform",        # P-uniform compileStabSplit, strict separation over normalizeConeTableau, tightened open residual
    "CutwidthCore",           # exact bounded-cutwidth reduced-density-matrix contraction
    "CutwidthUniform",        # P-uniform compileCutwidth, strict separation over LogStabSplit, tightened open residual
    "MatchgateCore",          # exact Majorana covariance-matrix matchgate / free-fermion simulation
    "MatchgateUniform",       # P-uniform compileMatchgate, dual StabRank+Cutwidth separation, tightened open residual
    "SymSubspaceCore",        # exact permutation-invariant / Dicke-subspace Krawtchouk simulation
    "SymSubspaceUniform",     # P-uniform compileSymSubspace, triple StabRank+Cutwidth+Matchgate separation, tightened open residual
    "HeisenbergCore",         # exact sparse backward Pauli propagation & Toffoli pruning
    "HeisenbergUniform",      # P-uniform compileHeisenberg, quadruple separation, tightened open residual
    "ExcitationCore",         # exact bounded-excitation (<= 2) Hamming-weight subspace simulation
    "ExcitationUniform",      # P-uniform compileExcitation, quadruple StabRank+Cutwidth+Matchgate+SymSubspace separation, tightened open residual
    "TreewidthCore",          # exact Markov–Shi bounded-treewidth tensor-network contraction
    "TreewidthUniform",       # P-uniform compileTreewidth, quadruple StabRank+Cutwidth+Matchgate+SymSubspace separation, tightened open residual
    "UnifiedFrontier",        # unified seven-pillar capstone, cumulative open residual, sextuple separation
    "NonTrivialWitnesses",    # parity language and non-trivial sextuple separation
    "Stage3CleanWitness",     # concrete N=21 clean-ancilla witness
    "Stage4RMEmitParseFull",  # full parsePair RM emitter
    "Stage4RMEmitSweep",      # Shor CF/GCD sweep RM emitters
    "Stage4RMEmitSweepCore",  # core Shor CF/GCD sweep RM emitters
    "FullClosure",            # umbrella importing all 148 original libraries
    "SemanticPredicates",     # circuit-equivalence-invariant semantic predicates for Pillars 3, 4, and 6
    "CliffordTBridge",        # exact P-uniform equivalence between dyadic {X,CNOT,Toffoli,H} and complex {H,S,T,CNOT} Clifford+T
]

PPU = "PvsBQP.Stage4.RMEmitPostProcUnified."
PP = "PvsBQP.Stage4.RMEmitPrimePower."
AG = "PvsBQP.Stage4.PostProcUnifiedAG."
AR = "PvsBQP.Stage4.Arith."
NA = "PvsBQP.Stage4.BaseSelectNA."
WS = "PvsBQP.Stage4.WidthSweep."
KD = "PvsBQP.Stage4.KitaevDecodeAG."
RS = "PvsBQP.Stage4.RecSplitAG."
FF = "PvsBQP.Stage4.FactoringFamily."
CU = "PvsBQP.Stage4.RMEmitCtrlU."
RO = "PvsBQP.Stage4.RMEmitRoundOracle."
RK = "PvsBQP.Stage4.RMEmitKitaev."
RR = "PvsBQP.Stage4.RMEmitRecSplit."
RF = "PvsBQP.Stage4.RMEmitFactoring."
FB = "PvsBQP.Stage4.FactoringBridge."
CS = "PvsBQP."

THEOREMS = [
    PPU + "shorPostProcUnifiedFamily_pUniform",
    PPU + "emitShorPostProcUnifiedAt_spec",
    PPU + "ppuPrimePower85_spec",
    PPU + "ppuPrimePowerRev85_spec",
    PP + "emitPrimePowerWitnessAt85_spec",
    PP + "emitPrimePowerWitnessRevAt85_spec",
    AG + "shorPostProcUnifiedG_sound",
    AG + "shorPostProcUnifiedG_complete",
    AR + "stage4_krun_amplified_factoring",
    AR + "stage4_random_base_single_run",
    NA + "ctrlUICReg_eq_wrap_NA",
    NA + "buildK_conj_NA",
    NA + "baseSelectStateNA_eq",
    NA + "kRunStateNA_eq_pack",
    NA + "jointLawANA_eq",
    NA + "kJointLawNA_eq",
    NA + "stage4_random_base_single_run_NA",
    NA + "stage4_krunNA_amplified_factoring",
    NA + "baseSelectCircuitNA_length_poly",
    NA + "kRunCircuitNA_length_poly",
    NA + "baseSelectCircuitNA_countH",
    NA + "kRunCircuitNA_countH",
    WS + "ne_two_pow_of_coprime_factors",
    WS + "tight_params",
    WS + "tight_width_mem_candWidths",
    WS + "sweepS_spec",
    WS + "sweepStateFrom_eq_tensor",
    WS + "margWeightFrom_sweepState",
    WS + "widthSweepLaw_eq_kJointLawNA",
    WS + "widthSweepCircuit_factoring_ge_two_thirds",
    WS + "widthSweepCircuit_factoring_ge_two_thirds_pairBits",
    WS + "widthSweepWires_poly",
    WS + "widthSweepCircuit_length_poly",
    WS + "widthSweepCircuit_countH",
    KD + "kitaevDecodeNat_eq_decode",
    KD + "kitaevDecodeG_spec",
    KD + "kitaevDecodeG_eq_decode",
    KD + "selectTightWidthG_spec",
    KD + "convergent_in_euIter",
    KD + "kitSuccess_to_cfDenom",
    KD + "factorSuccess_to_unifiedShorWitness_singleSplit",
    KD + "factorSuccess_to_unifiedShorWitness_of_le_k",
    RS + "composite_split_dichotomy",
    RS + "findSplitDivisor_sound",
    RS + "findSplitDivisor_ne_zero_iff_unified",
    RS + "recSplitAccept_sound",
    RS + "recSplitAccept_complete",
    RS + "stage4_krunNA_amplified_factoring_R",
    RS + "recSplit_yes_ge_two_thirds",
    RS + "recSplit_no_eq_zero",
    RS + "findSplitDivisorG_spec",
    RS + "findSplitDivisorG_spec_unclamped",
    RS + "recSplitG_spec",
    RS + "recSplitG_sound",
    RS + "recSplitG_complete",
    RS + "findSplitDivisorSize_poly",
    RS + "length_findSplitDivisorG_poly",
    RS + "recSplitSize_poly",
    RS + "length_recSplitG_poly",
    FF + "acceptWeight_step_decomp",
    FF + "roundOracle_factoring_ge",
    FF + "factoringFamily_no_acceptWeight_zero",
    FF + "factoringFamily_decides",
    FF + "ffTotalWires_poly",
    FF + "factoringFamily_ancillas_poly",
    FF + "ffFullGates_length_poly",
    FF + "factoringFamily_gates_poly",
    FF + "factoringFamily_uniform_implies_open",
    FF + "factoringLang_in_nonUniform_BQP",
    CU + "shiftAG_toQ",
    CU + "shiftAG_compile",
    CU + "shiftAG_setupICRegNA",
    CU + "shiftAG_mulLICRegNA",
    CU + "emitPowClean37_spec",
    CU + "emitInvClean37_spec",
    CU + "emitSetMG37_spec",
    CU + "emitCore37_spec",
    CU + "emitSetupICRegNA49_spec",
    CU + "emitMulLICRegNA49_spec",
    CU + "loadICAddrs49_spec",
    CU + "zeroICAddrs49_spec",
    CU + "emitCtrlUICRegNA49_spec",
    CU + "emitCtrlUICRegNAAt49_spec",
    CU + "ctrlUICRegNAFamily_pUniform",
    RO + "embedRange_liftGate",
    RO + "embedRange_liftN",
    RO + "embedRange_embedLeft",
    RO + "embedRange_comp",
    RO + "hadamardA_embedRange",
    RO + "swapGates_embedRange",
    RO + "testGates_cos_embedRange",
    RO + "testGates_sin_embedRange",
    RO + "buildK_embedRange_eq_buildKAt",
    RO + "packCircuit_embedRange",
    RO + "sweepCircuitR_embedRange",
    RO + "emitCtrlUCall65_spec",
    RO + "emitTestStep65_spec",
    RO + "emitTestBlock65_spec",
    RO + "emitKitBlocks65_spec",
    RO + "emitHadamardA65_spec",
    RO + "emitBaseSelectAt65_spec",
    RO + "emitKRunAdvance65_spec",
    RO + "emitSweepRange65_spec",
    RO + "emitRoundOracleAdvance65_spec",
    RO + "emitRoundOracleAdvance65_ffRoundQ",
    RO + "roundOracleWires_poly_bound",
    RO + "roundOracleFamily_pUniform",
    RK + "emitKitaevBaseLevelAt37_spec",
    RK + "emitKitaevStepLevelAt37_spec",
    RK + "emitKitaevDecodeLoopFwd37_spec",
    RK + "emitKitaevDecodeLoopRev37_spec",
    RK + "emitKitaevDecodeAt37_spec",
    RK + "emitKitaevDecodeRevAt37_spec",
    RR + "emitFindSplitDivisorFwd77_spec",
    RR + "emitFindSplitDivisor77_spec",
    RR + "emitBfsStepDiv61_spec",
    RR + "emitFinalCheck61_spec",
    RF + "embedRange_mapQGate_ffWireMap",
    RF + "emitParsePairMapped20_spec",
    RF + "emitLoadRoundOracle85_spec",
    RF + "emitExtKitaev95_spec",
    RF + "emitExtFsd95_spec",
    RF + "emitExtractDivisor95_spec",
    RF + "factoringFamily_pUniform",
    RF + "factoringInUniformBQP",
    FB + "propFactoringFamily_decides",
    FB + "propFactoringFamily_ancillas_poly",
    FB + "propFactoringFamily_gates_poly",
    FB + "propFactoringFamily_pUniform",
    FB + "factoring_in_uniform_bqp",
    CS + "cliffordSimAccept_iff",
    CS + "cliffordSimCost_poly",
    CS + "toffoliFree_bqp_classical",
    # P-uniform classical simulation for Toffoli-free {X, CNOT, H} circuits (CliffordUniform)
    "PvsBQP.CliffordUniform.heisenbergAccept_iff",
    "PvsBQP.CliffordUniform.compileClifford_correct",
    "PvsBQP.CliffordUniform.compileClifford_size_poly",
    "PvsBQP.CliffordUniform.compileClifford_pUniform",
    "PvsBQP.CliffordUniform.toffoliFree_in_uniformP",
    "PvsBQP.SparseHadamardAttack.applyQGate_h_comm",
    "PvsBQP.SparseHadamardAttack.elimHCNOTH_spec",
    "PvsBQP.SparseHadamardAttack.stripTrailing_accepts_iff",
    "PvsBQP.SparseHadamardAttack.slideCancelHOut_spec",
    "PvsBQP.SparseHadamardAttack.reduceH_accepts_iff",
    "PvsBQP.SparseHadamardAttack.reduceH_decides",
    "PvsBQP.SparseHadamardAttack.reduceH_strictly_beats_cancelHH_nonAdj",
    "PvsBQP.SparseHadamardAttack.reduceH_strictly_beats_cancelHH_hCnotH",
    "PvsBQP.SparseHadamardAttack.reduceH_trailingHWall_hfree",
    "PvsBQP.SparseHadamardAttack.reduced_logHadamard_classical",
    "PvsBQP.SparseHadamardAttack.reduced_logHadamard_in_uniformP",
    "PvsBQP.SparseHadamardAttack.toffoli_h_noncomm",
    "PvsBQP.SparseHadamardAttack.ccz_gadget_irreducible_by_reduceH",
    "PvsBQP.SparseHadamardAttack.constPow_log2_poly",
    "PvsBQP.SparseHadamardAttack.uniformHadamardCompression_iff_sparseHadamard",
    "PvsBQP.SparseHadamardAttack.uniformHadamardCompression_iff_P_eq_BQP",
    "PvsBQP.SparseHadamardAttack.sparseHadamard_of_reduceH_seams",
    "PvsBQP.SparseHadamardAttack.P_eq_BQP_of_reduceH_seams",
    "PvsBQP.SparseHadamardAttack.irreducibleHadamardCompression_of_P_eq_BQP",
    "PvsBQP.ReduceHUniform.stripTrailing_pUniform",
    "PvsBQP.ReduceHUniform.slideCancelHOut_pUniform",
    "PvsBQP.ReduceHUniform.elimHCNOTH_pUniform",
    "PvsBQP.ReduceHUniform.reduceH_pUniform",
    "PvsBQP.ReduceHUniform.sparseHadamard_of_irreducible_seam",
    "PvsBQP.ReduceHUniform.P_eq_BQP_of_irreducible_seam",
    "PvsBQP.ReduceHUniform.reduced_logHadamard_in_uniformP_direct",
    # LogToffoliSimulation: exact Heisenberg Pauli-branching simulator + O(log n)-Toffoli poly cost + IP lower bound
    "PvsBQP.obsExp_conjObsGates",
    "PvsBQP.logToffoliSimAccept_iff",
    "PvsBQP.logToffoliSimCost_le",
    "PvsBQP.logToffoliSimCost_poly",
    "PvsBQP.logToffoli_bqp_classical",
    "PvsBQP.toffoliFree_logToffoli",
    "PvsBQP.irreducibleHadamardCompression_iff_P_eq_BQP",
    "PvsBQP.P_eq_BQP_of_logToffoliConjecture",
    "PvsBQP.innerProd_toffoli_lower_bound",
    "PvsBQP.innerProd_not_logToffoli",
    # LogToffoliUniform: P-uniform classical simulation (UniformP) for O(log n)-Toffoli circuits
    "PvsBQP.LogToffoliUniform.compileLogToffoli_correct",
    "PvsBQP.LogToffoliUniform.compileLogToffoli_size_poly",
    "PvsBQP.LogToffoliUniform.ltEmitter_spec",
    "PvsBQP.LogToffoliUniform.compileLogToffoli_pUniform",
    "PvsBQP.LogToffoliUniform.logToffoli_in_uniformP",
    "PvsBQP.LogToffoliUniform.logToffoliSimGap_closed",
    "PvsBQP.LogToffoliUniform.P_eq_BQP_of_logToffoliConjecture_direct",
    # InterferenceAttackCore: canonical H-prefix split, SplitLogToffoli compiler, strict separation, reduceHT, IP circuit
    "PvsBQP.InterferenceAttack.splitAtFirstH_append",
    "PvsBQP.InterferenceAttack.splitAtFirstH_pre_hCount",
    "PvsBQP.InterferenceAttack.splitAtFirstH_post_toffoli_min",
    "PvsBQP.InterferenceAttack.splitLogToffoli_of_logToffoli",
    "PvsBQP.InterferenceAttack.splitLogToffoli_of_hFree",
    "PvsBQP.InterferenceAttack.runQuantum_eq_postCircuit",
    "PvsBQP.InterferenceAttack.compileSplitLogToffoli_correct",
    "PvsBQP.InterferenceAttack.compileSplitLogToffoli_size_poly",
    "PvsBQP.InterferenceAttack.splitWitnessFamily_strict_separation",
    "PvsBQP.InterferenceAttack.reduceHT_gates_le",
    "PvsBQP.InterferenceAttack.reduceHT_accepts_iff",
    "PvsBQP.InterferenceAttack.reduceHT_decides",
    "PvsBQP.InterferenceAttack.reduceHT_strictly_beats_reduceH",
    "PvsBQP.InterferenceAttack.innerProdCircuit_decides",
    "PvsBQP.InterferenceAttack.innerProdCircuit_size_poly",
    # InterferenceAttackUniform: refutation of LogToffoliConjecture, SplitLogToffoli in UniformP, exact seam equivalences & Factoring
    "PvsBQP.InterferenceAttack.innerProdCircuit_pUniform",
    "PvsBQP.InterferenceAttack.innerProdLang_in_uniformP",
    "PvsBQP.InterferenceAttack.not_logToffoliConjecture",
    "PvsBQP.InterferenceAttack.splitLTEmitter_spec",
    "PvsBQP.InterferenceAttack.compileSplitLogToffoli_pUniform",
    "PvsBQP.InterferenceAttack.splitLogToffoli_in_uniformP",
    "PvsBQP.InterferenceAttack.classicalThenClifford_in_uniformP",
    "PvsBQP.InterferenceAttack.interleavedInterferenceCompression_iff_P_eq_BQP",
    "PvsBQP.InterferenceAttack.interleavedInterferenceCompression_iff_irreducibleHadamard",
    "PvsBQP.InterferenceAttack.factoring_in_uniformP_of_irreducibleHadamard",
    "PvsBQP.InterferenceAttack.factoring_in_uniformP_of_interleavedInterference",
    "PvsBQP.InterferenceAttack.factoring_in_uniformP_of_splitLogToffoli",
    # BitArrayRM: 2-tape bit-array RM extension for polynomial-time circuit transformations
    "PvsBQP.BitArrayRM.arr_polyTime_compose",
    # FinalInterferenceAttackCore: exact quantum backward light-cone pruning, BPP decomposition, integer Feynman path-sum
    "PvsBQP.FinalInterferenceAttack.pruneBackwardCone_acceptWeight",
    "PvsBQP.FinalInterferenceAttack.pruneBackwardCone_accepts_iff",
    "PvsBQP.FinalInterferenceAttack.pruneBackwardCone_decides",
    "PvsBQP.FinalInterferenceAttack.pruneBackwardCone_gates_le",
    "PvsBQP.FinalInterferenceAttack.pruneBackwardCone_hCount_le",
    "PvsBQP.FinalInterferenceAttack.pruneBackwardCone_toffoliCount_le",
    "PvsBQP.FinalInterferenceAttack.pruneBackwardCone_postHToffoliCount_le",
    "PvsBQP.FinalInterferenceAttack.normalizeConeH_gates_le",
    "PvsBQP.FinalInterferenceAttack.normalizeConeH_accepts_iff",
    "PvsBQP.FinalInterferenceAttack.normalizeConeH_decides",
    "PvsBQP.FinalInterferenceAttack.normalizeConeHT_gates_le",
    "PvsBQP.FinalInterferenceAttack.normalizeConeHT_accepts_iff",
    "PvsBQP.FinalInterferenceAttack.normalizeConeHT_decides",
    "PvsBQP.FinalInterferenceAttack.uniformP_subset_uniformBPP",
    "PvsBQP.FinalInterferenceAttack.uniformBPP_subset_uniformBQP",
    "PvsBQP.FinalInterferenceAttack.bppCircuit_coinLayer_toffoliCount_zero",
    "PvsBQP.FinalInterferenceAttack.P_eq_BQP_iff_derand_and_deinterfere",
    "PvsBQP.FinalInterferenceAttack.evalQGates_amp_eq_feynmanAmp",
    "PvsBQP.FinalInterferenceAttack.acceptWeight_eq_feynmanAcceptWeight",
    "PvsBQP.FinalInterferenceAttack.accepts_iff_feynman",
    "PvsBQP.FinalInterferenceAttack.rejects_iff_feynman",
    # FinalInterferenceAttackUniform: P-uniform cone pruning, strict separation, tightest irreducible residual seams
    "PvsBQP.FinalInterferenceAttack.pruneBackwardConeEmitter_spec",
    "PvsBQP.FinalInterferenceAttack.pruneBackwardCone_pUniform",
    "PvsBQP.FinalInterferenceAttack.normalizeConeH_pUniform",
    "PvsBQP.FinalInterferenceAttack.coneSplitLogToffoli_in_uniformP",
    "PvsBQP.FinalInterferenceAttack.coneLogH_in_uniformP",
    "PvsBQP.FinalInterferenceAttack.normalizeConeH_splitLogToffoli_in_uniformP",
    "PvsBQP.FinalInterferenceAttack.normalizeConeH_logH_in_uniformP",
    "PvsBQP.FinalInterferenceAttack.coneWitnessFamily_counts",
    "PvsBQP.FinalInterferenceAttack.pruneBackwardCone_coneWitnessFamily",
    "PvsBQP.FinalInterferenceAttack.coneWitnessFamily_decides",
    "PvsBQP.FinalInterferenceAttack.coneWitnessFamily_pUniform",
    "PvsBQP.FinalInterferenceAttack.coneWitnessFamily_strict_separation",
    "PvsBQP.FinalInterferenceAttack.interleavedInterference_iff_derand_and_deinterfere",
    "PvsBQP.FinalInterferenceAttack.normalizedConeHCoreCompression_iff_interleavedInterference",
    "PvsBQP.FinalInterferenceAttack.normalizedConeHCoreCompression_iff_P_eq_BQP",
    "PvsBQP.FinalInterferenceAttack.feynmanPathSumGap_iff_P_eq_BQP",
    # ElimZeroCtrlUniform: unconditional P-uniformity of dead-ancilla |0>-control elimination
    "PvsBQP.ElimZeroCtrlUniform.elimZeroCtrlEmitter_spec",
    "PvsBQP.ElimZeroCtrlUniform.elimZeroCtrl_pUniform",
    # CancelAdjTUniform: unconditional P-uniformity of adjacent self-inverse cancellation
    "PvsBQP.CancelAdjTUniform.cancelAdjT_eq_filterByIdx",
    "PvsBQP.CancelAdjTUniform.cancelAdjTEmitter_spec",
    "PvsBQP.CancelAdjTUniform.cancelAdjT_pUniform",
    # NormalizeConeHTUniform: P-uniform reduceHT & normalizeConeHT, strict separation, tightest residual, UniformBPP/Factoring bridge
    "PvsBQP.NormalizeConeHTUniform.reduceHT_pUniform",
    "PvsBQP.NormalizeConeHTUniform.normalizeConeHT_pUniform",
    "PvsBQP.NormalizeConeHTUniform.reduceHT_splitLogToffoli_in_uniformP",
    "PvsBQP.NormalizeConeHTUniform.reduceHT_logH_in_uniformP",
    "PvsBQP.NormalizeConeHTUniform.normalizeConeHT_splitLogToffoli_in_uniformP",
    "PvsBQP.NormalizeConeHTUniform.normalizeConeHT_logH_in_uniformP",
    "PvsBQP.NormalizeConeHTUniform.coneHTWitnessFamily_counts",
    "PvsBQP.NormalizeConeHTUniform.normalizeConeH_coneHTWitnessFamily",
    "PvsBQP.NormalizeConeHTUniform.normalizeConeHT_coneHTWitnessFamily",
    "PvsBQP.NormalizeConeHTUniform.coneHTWitnessFamily_decides",
    "PvsBQP.NormalizeConeHTUniform.coneHTWitnessFamily_pUniform",
    "PvsBQP.NormalizeConeHTUniform.coneHTWitnessFamily_strict_separation",
    "PvsBQP.NormalizeConeHTUniform.normalizedConeHTCoreCompression_iff_interleavedInterference",
    "PvsBQP.NormalizeConeHTUniform.normalizedConeHTCoreCompression_iff_normalizedConeHCoreCompression",
    "PvsBQP.NormalizeConeHTUniform.normalizedConeHTCoreCompression_iff_P_eq_BQP",
    "PvsBQP.NormalizeConeHTUniform.factoring_in_uniformBPP_of_deinterference",
    "PvsBQP.NormalizeConeHTUniform.factoring_in_uniformP_of_derand_and_bpp",
    "PvsBQP.NormalizeConeHTUniform.logCoinBPP_in_uniformP",
    "PvsBQP.NormalizeConeHTUniform.flipOutput_pUniform",
    "PvsBQP.NormalizeConeHTUniform.uniformBPP_closed_under_complement",
    # PropBasisCore
    "PvsBQP.PropBasisCore.propBasis_gates_le",
    "PvsBQP.PropBasisCore.propBasis_evalQGates",
    "PvsBQP.PropBasisCore.propBasis_runQuantum",
    "PvsBQP.PropBasisCore.propBasis_acceptWeight",
    "PvsBQP.PropBasisCore.propBasis_accepts_iff",
    "PvsBQP.PropBasisCore.propBasis_decides",
    "PvsBQP.PropBasisCore.reduceBasisHT_gates_le",
    "PvsBQP.PropBasisCore.reduceBasisHT_accepts_iff",
    "PvsBQP.PropBasisCore.reduceBasisHT_decides",
    "PvsBQP.PropBasisCore.normalizeConeBasisHT_gates_le",
    "PvsBQP.PropBasisCore.normalizeConeBasisHT_acceptWeight",
    "PvsBQP.PropBasisCore.normalizeConeBasisHT_accepts_iff",
    "PvsBQP.PropBasisCore.normalizeConeBasisHT_decides",
    # PropBasisUniform
    "PvsBQP.PropBasisUniform.propBasis_pUniform",
    "PvsBQP.PropBasisUniform.reduceBasisHT_pUniform",
    "PvsBQP.PropBasisUniform.normalizeConeBasisHT_pUniform",
    "PvsBQP.PropBasisUniform.reduceBasisHT_splitLogToffoli_in_uniformP",
    "PvsBQP.PropBasisUniform.reduceBasisHT_logH_in_uniformP",
    "PvsBQP.PropBasisUniform.normalizeConeBasisHT_splitLogToffoli_in_uniformP",
    "PvsBQP.PropBasisUniform.normalizeConeBasisHT_logH_in_uniformP",
    "PvsBQP.PropBasisUniform.coneBasisWitnessFamily_counts",
    "PvsBQP.PropBasisUniform.normalizeConeH_coneBasisWitnessFamily_succ",
    "PvsBQP.PropBasisUniform.normalizeConeHT_coneBasisWitnessFamily_succ",
    "PvsBQP.PropBasisUniform.propBasis_coneBasisWitnessFamily",
    "PvsBQP.PropBasisUniform.normalizeConeBasisHT_coneBasisWitnessFamily_postHToffoli",
    "PvsBQP.PropBasisUniform.coneBasisWitnessFamily_decides",
    "PvsBQP.PropBasisUniform.coneBasisWitnessFamily_pUniform",
    "PvsBQP.PropBasisUniform.coneBasisWitnessFamily_strict_separation",
    "PvsBQP.PropBasisUniform.normalizedConeBasisHTCoreCompression_iff_interleavedInterference",
    "PvsBQP.PropBasisUniform.normalizedConeBasisHTCoreCompression_iff_normalizedConeHTCoreCompression",
    "PvsBQP.PropBasisUniform.normalizedConeBasisHTCoreCompression_iff_P_eq_BQP",
    # Non-adjacent commuting self-inverse cancellation (CommuteCancelCore)
    "PvsBQP.CommuteCancelCore.gatesCommute_symm",
    "PvsBQP.CommuteCancelCore.applyQGate_commute",
    "PvsBQP.CommuteCancelCore.cancelCommuting_gates_le",
    "PvsBQP.CommuteCancelCore.cancelCommuting_evalQGates",
    "PvsBQP.CommuteCancelCore.cancelCommuting_runQuantum",
    "PvsBQP.CommuteCancelCore.cancelCommuting_acceptWeight",
    "PvsBQP.CommuteCancelCore.cancelCommuting_accepts_iff",
    "PvsBQP.CommuteCancelCore.cancelCommuting_decides",
    "PvsBQP.CommuteCancelCore.reduceCommuteBasisHT_gates_le",
    "PvsBQP.CommuteCancelCore.reduceCommuteBasisHT_accepts_iff",
    "PvsBQP.CommuteCancelCore.reduceCommuteBasisHT_decides",
    "PvsBQP.CommuteCancelCore.normalizeConeCommute_gates_le",
    "PvsBQP.CommuteCancelCore.normalizeConeCommute_acceptWeight",
    "PvsBQP.CommuteCancelCore.normalizeConeCommute_accepts_iff",
    "PvsBQP.CommuteCancelCore.normalizeConeCommute_decides",
    # P-uniform cancelCommuting, strict separation & tightened residual (CommuteCancelUniform)
    "PvsBQP.CommuteCancelUniform.cancelCommuting_eq_filterByIdx",
    "PvsBQP.CommuteCancelUniform.cancelCommuting_pUniform",
    "PvsBQP.CommuteCancelUniform.reduceCommuteBasisHT_pUniform",
    "PvsBQP.CommuteCancelUniform.normalizeConeCommute_pUniform",
    "PvsBQP.CommuteCancelUniform.reduceCommuteBasisHT_splitLogToffoli_in_uniformP",
    "PvsBQP.CommuteCancelUniform.reduceCommuteBasisHT_logH_in_uniformP",
    "PvsBQP.CommuteCancelUniform.normalizeConeCommute_splitLogToffoli_in_uniformP",
    "PvsBQP.CommuteCancelUniform.normalizeConeCommute_logH_in_uniformP",
    "PvsBQP.CommuteCancelUniform.propBasis_coneCommuteWitnessFamily",
    "PvsBQP.CommuteCancelUniform.normalizeConeH_coneCommuteWitnessFamily_succ",
    "PvsBQP.CommuteCancelUniform.normalizeConeHT_coneCommuteWitnessFamily_succ",
    "PvsBQP.CommuteCancelUniform.normalizeConeBasisHT_coneCommuteWitnessFamily_succ",
    "PvsBQP.CommuteCancelUniform.cancelCommuting_coneCommuteWitnessFamily_toffoliZero",
    "PvsBQP.CommuteCancelUniform.normalizeConeCommute_coneCommuteWitnessFamily_postHToffoli",
    "PvsBQP.CommuteCancelUniform.coneCommuteWitnessFamily_decides",
    "PvsBQP.CommuteCancelUniform.coneCommuteWitnessFamily_pUniform",
    "PvsBQP.CommuteCancelUniform.coneCommuteWitnessFamily_strict_separation",
    "PvsBQP.CommuteCancelUniform.normalizedConeCommuteCoreCompression_iff_interleavedInterference",
    "PvsBQP.CommuteCancelUniform.normalizedConeCommuteCoreCompression_iff_normalizedConeBasisHTCoreCompression",
    "PvsBQP.CommuteCancelUniform.normalizedConeCommuteCoreCompression_iff_P_eq_BQP",
    # Full-gate commuting cancellation & cascaded normalizer (CascadeCore)
    "PvsBQP.CascadeCore.applyQGate_selfInvAll_amp",
    "PvsBQP.CascadeCore.cancelCommutingAll_gates_le",
    "PvsBQP.CascadeCore.cancelCommutingAllGates_spec",
    "PvsBQP.CascadeCore.cancelCommutingAll_acceptWeight",
    "PvsBQP.CascadeCore.cancelCommutingAll_accepts_iff",
    "PvsBQP.CascadeCore.cancelCommutingAll_decides",
    "PvsBQP.CascadeCore.reduceCascade_gates_le",
    "PvsBQP.CascadeCore.reduceCascade_accepts_iff",
    "PvsBQP.CascadeCore.reduceCascade_decides",
    "PvsBQP.CascadeCore.normalizeConeCascade_gates_le",
    "PvsBQP.CascadeCore.normalizeConeCascade_acceptWeight",
    "PvsBQP.CascadeCore.normalizeConeCascade_accepts_iff",
    "PvsBQP.CascadeCore.normalizeConeCascade_decides",
    # P-uniform cancelCommutingAll, strict separation & tightened residual (CascadeUniform)
    "PvsBQP.CascadeUniform.cancelCommutingAll_eq_filterByIdx",
    "PvsBQP.CascadeUniform.cancelCommutingAll_pUniform",
    "PvsBQP.CascadeUniform.reduceCascade_pUniform",
    "PvsBQP.CascadeUniform.normalizeConeCascade_pUniform",
    "PvsBQP.CascadeUniform.reduceCascade_splitLogToffoli_in_uniformP",
    "PvsBQP.CascadeUniform.reduceCascade_logH_in_uniformP",
    "PvsBQP.CascadeUniform.normalizeConeCascade_splitLogToffoli_in_uniformP",
    "PvsBQP.CascadeUniform.normalizeConeCascade_logH_in_uniformP",
    "PvsBQP.CascadeUniform.propBasis_coneCascadeWitnessFamily",
    "PvsBQP.CascadeUniform.normalizeConeH_coneCascadeWitnessFamily_succ",
    "PvsBQP.CascadeUniform.normalizeConeHT_coneCascadeWitnessFamily_succ",
    "PvsBQP.CascadeUniform.normalizeConeBasisHT_coneCascadeWitnessFamily_succ",
    "PvsBQP.CascadeUniform.normalizeConeCommute_coneCascadeWitnessFamily_succ",
    "PvsBQP.CascadeUniform.cancelCommutingAll_coneCascadeWitnessFamily",
    "PvsBQP.CascadeUniform.normalizeConeCascade_coneCascadeWitnessFamily",
    "PvsBQP.CascadeUniform.normalizeConeCascade_coneCascadeWitnessFamily_postHToffoli",
    "PvsBQP.CascadeUniform.normalizeConeCascade_coneCascadeWitnessFamily_hCount",
    "PvsBQP.CascadeUniform.coneCascadeWitnessFamily_decides",
    "PvsBQP.CascadeUniform.coneCascadeWitnessFamily_pUniform",
    "PvsBQP.CascadeUniform.coneCascadeWitnessFamily_strict_separation",
    "PvsBQP.CascadeUniform.normalizedConeCascadeCoreCompression_iff_interleavedInterference",
    "PvsBQP.CascadeUniform.normalizedConeCascadeCoreCompression_iff_normalizedConeCommuteCoreCompression",
    "PvsBQP.CascadeUniform.normalizedConeCascadeCoreCompression_iff_P_eq_BQP",
    # 4-state Z/X-basis constant propagation & normalizer (PropPlusCore)
    "PvsBQP.PropPlusCore.propPlus_gates_le",
    "PvsBQP.PropPlusCore.propPlus_evalQGates",
    "PvsBQP.PropPlusCore.propPlus_hadamards",
    "PvsBQP.PropPlusCore.propPlus_runQuantum",
    "PvsBQP.PropPlusCore.propPlus_acceptWeight",
    "PvsBQP.PropPlusCore.propPlus_accepts_iff",
    "PvsBQP.PropPlusCore.propPlus_decides",
    "PvsBQP.PropPlusCore.reducePlusCascade_gates_le",
    "PvsBQP.PropPlusCore.reducePlusCascade_accepts_iff",
    "PvsBQP.PropPlusCore.reducePlusCascade_decides",
    "PvsBQP.PropPlusCore.normalizeConePlus_gates_le",
    "PvsBQP.PropPlusCore.normalizeConePlus_acceptWeight",
    "PvsBQP.PropPlusCore.normalizeConePlus_accepts_iff",
    "PvsBQP.PropPlusCore.normalizeConePlus_decides",
    # P-uniform propPlus, normalizeConePlus, strict separation & tightened residual (PropPlusUniform)
    "PvsBQP.PropPlusUniform.propPlusEmitter_spec",
    "PvsBQP.PropPlusUniform.propPlus_pUniform",
    "PvsBQP.PropPlusUniform.reducePlusCascade_pUniform",
    "PvsBQP.PropPlusUniform.normalizeConePlus_pUniform",
    "PvsBQP.PropPlusUniform.reducePlusCascade_splitLogToffoli_in_uniformP",
    "PvsBQP.PropPlusUniform.reducePlusCascade_logH_in_uniformP",
    "PvsBQP.PropPlusUniform.normalizeConePlus_splitLogToffoli_in_uniformP",
    "PvsBQP.PropPlusUniform.normalizeConePlus_logH_in_uniformP",
    "PvsBQP.PropPlusUniform.conePlusWitnessFamily_counts",
    "PvsBQP.PropPlusUniform.normalizeConeH_conePlusWitnessFamily",
    "PvsBQP.PropPlusUniform.normalizeConeHT_conePlusWitnessFamily",
    "PvsBQP.PropPlusUniform.normalizeConeBasisHT_conePlusWitnessFamily",
    "PvsBQP.PropPlusUniform.normalizeConeCommute_conePlusWitnessFamily",
    "PvsBQP.PropPlusUniform.normalizeConeCascade_conePlusWitnessFamily",
    "PvsBQP.PropPlusUniform.normalizeConePlus_conePlusWitnessFamily",
    "PvsBQP.PropPlusUniform.normalizeConePlus_conePlusWitnessFamily_postHToffoli",
    "PvsBQP.PropPlusUniform.normalizeConePlus_conePlusWitnessFamily_hCount",
    "PvsBQP.PropPlusUniform.conePlusWitnessFamily_decides",
    "PvsBQP.PropPlusUniform.conePlusWitnessFamily_pUniform",
    "PvsBQP.PropPlusUniform.conePlusWitnessFamily_strict_separation",
    "PvsBQP.PropPlusUniform.normalizedConePlusCoreCompression_iff_interleavedInterference",
    "PvsBQP.PropPlusUniform.normalizedConePlusCoreCompression_iff_normalizedConeCascadeCoreCompression",
    "PvsBQP.PropPlusUniform.normalizedConePlusCoreCompression_iff_P_eq_BQP",
    # 5-state Z/X-basis constant propagation & normalizer (PropZXCore)
    "PvsBQP.PropZXCore.propZX_gates_le",
    "PvsBQP.PropZXCore.propZX_evalQGates_sign",
    "PvsBQP.PropZXCore.propZX_hadamards",
    "PvsBQP.PropZXCore.propZX_runQuantum_sign",
    "PvsBQP.PropZXCore.propZX_acceptWeight",
    "PvsBQP.PropZXCore.propZX_accepts_iff",
    "PvsBQP.PropZXCore.propZX_decides",
    "PvsBQP.PropZXCore.reduceZXCascade_gates_le",
    "PvsBQP.PropZXCore.reduceZXCascade_accepts_iff",
    "PvsBQP.PropZXCore.reduceZXCascade_decides",
    "PvsBQP.PropZXCore.normalizeConeZX_gates_le",
    "PvsBQP.PropZXCore.normalizeConeZX_acceptWeight",
    "PvsBQP.PropZXCore.normalizeConeZX_accepts_iff",
    "PvsBQP.PropZXCore.normalizeConeZX_decides",
    # P-uniform propZX, normalizeConeZX, strict separation & tightened residual (PropZXUniform)
    "PvsBQP.PropZXUniform.propZXEmitter_spec",
    "PvsBQP.PropZXUniform.propZX_pUniform",
    "PvsBQP.PropZXUniform.reduceZXCascade_pUniform",
    "PvsBQP.PropZXUniform.normalizeConeZX_pUniform",
    "PvsBQP.PropZXUniform.reduceZXCascade_splitLogToffoli_in_uniformP",
    "PvsBQP.PropZXUniform.reduceZXCascade_logH_in_uniformP",
    "PvsBQP.PropZXUniform.normalizeConeZX_splitLogToffoli_in_uniformP",
    "PvsBQP.PropZXUniform.normalizeConeZX_logH_in_uniformP",
    "PvsBQP.PropZXUniform.coneZXWitnessFamily_counts",
    "PvsBQP.PropZXUniform.normalizeConeH_coneZXWitnessFamily",
    "PvsBQP.PropZXUniform.normalizeConeHT_coneZXWitnessFamily",
    "PvsBQP.PropZXUniform.normalizeConeBasisHT_coneZXWitnessFamily",
    "PvsBQP.PropZXUniform.normalizeConeCommute_coneZXWitnessFamily",
    "PvsBQP.PropZXUniform.normalizeConeCascade_coneZXWitnessFamily",
    "PvsBQP.PropZXUniform.normalizeConePlus_coneZXWitnessFamily",
    "PvsBQP.PropZXUniform.normalizeConeZX_coneZXWitnessFamily",
    "PvsBQP.PropZXUniform.normalizeConeZX_coneZXWitnessFamily_postHToffoli",
    "PvsBQP.PropZXUniform.normalizeConeZX_coneZXWitnessFamily_hCount",
    "PvsBQP.PropZXUniform.coneZXWitnessFamily_decides",
    "PvsBQP.PropZXUniform.coneZXWitnessFamily_pUniform",
    "PvsBQP.PropZXUniform.coneZXWitnessFamily_strict_separation",
    "PvsBQP.PropZXUniform.normalizedConeZXCoreCompression_iff_interleavedInterference",
    "PvsBQP.PropZXUniform.normalizedConeZXCoreCompression_iff_normalizedConePlusCoreCompression",
    "PvsBQP.PropZXUniform.normalizedConeZXCoreCompression_iff_P_eq_BQP",
    # Live stabilizer-tableau-guided Toffoli elimination & normalizer (TableauToffoliCore)
    "PvsBQP.TableauToffoliCore.queryStab_sound_plus",
    "PvsBQP.TableauToffoliCore.queryStab_sound_minus",
    "PvsBQP.TableauToffoliCore.isAncillaOnlyZ_backConj_iff_tableau",
    "PvsBQP.TableauToffoliCore.tableauElim_gates_le",
    "PvsBQP.TableauToffoliCore.tableauElim_runQuantum",
    "PvsBQP.TableauToffoliCore.tableauElim_hadamards",
    "PvsBQP.TableauToffoliCore.tableauElim_acceptWeight",
    "PvsBQP.TableauToffoliCore.tableauElim_accepts_iff",
    "PvsBQP.TableauToffoliCore.tableauElim_decides",
    "PvsBQP.TableauToffoliCore.reduceTableauCascade_gates_le",
    "PvsBQP.TableauToffoliCore.reduceTableauCascade_accepts_iff",
    "PvsBQP.TableauToffoliCore.reduceTableauCascade_decides",
    "PvsBQP.TableauToffoliCore.normalizeConeTableau_gates_le",
    "PvsBQP.TableauToffoliCore.normalizeConeTableau_acceptWeight",
    "PvsBQP.TableauToffoliCore.normalizeConeTableau_accepts_iff",
    "PvsBQP.TableauToffoliCore.normalizeConeTableau_decides",
    # P-uniform tableauElim, normalizeConeTableau, Bell-pair strict separation & tightened residual (TableauToffoliUniform)
    "PvsBQP.TableauToffoliUniform.tableauElimEmitter_spec",
    "PvsBQP.TableauToffoliUniform.tableauElim_pUniform",
    "PvsBQP.TableauToffoliUniform.reduceTableauCascade_pUniform",
    "PvsBQP.TableauToffoliUniform.normalizeConeTableau_pUniform",
    "PvsBQP.TableauToffoliUniform.tableauElim_toffoliFree_in_uniformP",
    "PvsBQP.TableauToffoliUniform.reduceTableauCascade_splitLogToffoli_in_uniformP",
    "PvsBQP.TableauToffoliUniform.reduceTableauCascade_logH_in_uniformP",
    "PvsBQP.TableauToffoliUniform.normalizeConeTableau_splitLogToffoli_in_uniformP",
    "PvsBQP.TableauToffoliUniform.normalizeConeTableau_logH_in_uniformP",
    "PvsBQP.TableauToffoliUniform.coneTableauWitnessFamily_counts",
    "PvsBQP.TableauToffoliUniform.normalizeConeH_coneTableauWitnessFamily",
    "PvsBQP.TableauToffoliUniform.normalizeConeHT_coneTableauWitnessFamily",
    "PvsBQP.TableauToffoliUniform.normalizeConeBasisHT_coneTableauWitnessFamily",
    "PvsBQP.TableauToffoliUniform.normalizeConeCommute_coneTableauWitnessFamily",
    "PvsBQP.TableauToffoliUniform.normalizeConeCascade_coneTableauWitnessFamily",
    "PvsBQP.TableauToffoliUniform.normalizeConePlus_coneTableauWitnessFamily",
    "PvsBQP.TableauToffoliUniform.normalizeConeZX_coneTableauWitnessFamily",
    "PvsBQP.TableauToffoliUniform.tableauElim_coneTableauWitnessFamily",
    "PvsBQP.TableauToffoliUniform.normalizeConeTableau_coneTableauWitnessFamily",
    "PvsBQP.TableauToffoliUniform.normalizeConeTableau_coneTableauWitnessFamily_postHToffoli",
    "PvsBQP.TableauToffoliUniform.normalizeConeTableau_coneTableauWitnessFamily_hCount",
    "PvsBQP.TableauToffoliUniform.coneTableauWitnessFamily_decides",
    "PvsBQP.TableauToffoliUniform.coneTableauWitnessFamily_pUniform",
    "PvsBQP.TableauToffoliUniform.coneTableauWitnessFamily_strict_separation",
    "PvsBQP.TableauToffoliUniform.normalizedConeTableauCoreCompression_iff_interleavedInterference",
    "PvsBQP.TableauToffoliUniform.normalizedConeTableauCoreCompression_iff_normalizedConeZXCoreCompression",
    "PvsBQP.TableauToffoliUniform.normalizedConeTableauCoreCompression_iff_P_eq_BQP",
    # Stabilizer-rank / sum-of-Cliffords Toffoli decomposition & Z-orthogonal splitting (StabRankCore)
    "PvsBQP.StabRankCore.applyQGate_toffoli_eq_add_projZ",
    "PvsBQP.StabRankCore.pauliExp_projZ",
    "PvsBQP.StabRankCore.acceptWeight_sumQStates",
    "PvsBQP.StabRankCore.acceptWeight_sumQStates_of_disjoint",
    "PvsBQP.StabRankCore.stabRankDecomp_length_le",
    "PvsBQP.StabRankCore.two_pow_lt_four_pow",
    "PvsBQP.StabRankCore.stepBranch_toffoli_zeroSplit",
    "PvsBQP.StabRankCore.stabRankDecomp_toffoliFree",
    "PvsBQP.StabRankCore.stabRankDecomp_eval_sum",
    "PvsBQP.StabRankCore.condBranches_length",
    "PvsBQP.StabRankCore.evalQGates_condGatesOn_split",
    "PvsBQP.StabRankCore.condCircuitOn_acceptWeight",
    "PvsBQP.StabRankCore.condCircuitOn_hadamards",
    "PvsBQP.StabRankCore.clifford_two_acceptWeight_eq",
    "PvsBQP.StabRankCore.condBranches_acceptWeight_and_hCount",
    "PvsBQP.StabRankCore.stabSplitSimExp_accept_reject",
    # P-uniform compileStabSplit, strict separation over normalizeConeTableau & tightened residual (StabRankUniform)
    "PvsBQP.StabRankUniform.safeSplitWires_nodup",
    "PvsBQP.StabRankUniform.safeSplitWires_safe",
    "PvsBQP.StabRankUniform.condFwdGates_reverse_eq_condRevGates",
    "PvsBQP.StabRankUniform.branchFwdGates_mem_condGatesBranches",
    "PvsBQP.StabRankUniform.compileStabSplit_eval",
    "PvsBQP.StabRankUniform.compileStabSplit_correct",
    "PvsBQP.StabRankUniform.compileStabSplit_size_poly",
    "PvsBQP.StabRankUniform.srEmitter_spec",
    "PvsBQP.StabRankUniform.compileStabSplit_pUniform",
    "PvsBQP.StabRankUniform.logStabSplit_in_uniformP",
    "PvsBQP.StabRankUniform.normalizeConeTableau_logStabSplit_in_uniformP",
    "PvsBQP.StabRankUniform.stabRankWitnessFamily_counts",
    "PvsBQP.StabRankUniform.stabRankWitnessFamily_anc_poly",
    "PvsBQP.StabRankUniform.stabRankWitnessFamily_gates_poly",
    "PvsBQP.StabRankUniform.stabRankWitnessFamily_decides",
    "PvsBQP.StabRankUniform.stabRankWitnessFamily_stabRank_eq_two",
    "PvsBQP.StabRankUniform.stabRankWitnessFamily_logStabSplit",
    "PvsBQP.StabRankUniform.normalizeConeH_stabRankWitnessFamily",
    "PvsBQP.StabRankUniform.normalizeConeHT_stabRankWitnessFamily",
    "PvsBQP.StabRankUniform.normalizeConeBasisHT_stabRankWitnessFamily",
    "PvsBQP.StabRankUniform.normalizeConeCommute_stabRankWitnessFamily",
    "PvsBQP.StabRankUniform.normalizeConeCascade_stabRankWitnessFamily",
    "PvsBQP.StabRankUniform.normalizeConePlus_stabRankWitnessFamily",
    "PvsBQP.StabRankUniform.normalizeConeZX_stabRankWitnessFamily",
    "PvsBQP.StabRankUniform.normalizeConeTableau_stabRankWitnessFamily",
    "PvsBQP.StabRankUniform.stabRankWitnessFamily_pUniform",
    "PvsBQP.StabRankUniform.stabRankWitnessFamily_strict_separation",
    "PvsBQP.StabRankUniform.stabRankCoreCompression_iff_normalizedConeTableauCoreCompression",
    "PvsBQP.StabRankUniform.stabRankCoreCompression_iff_interleavedInterference",
    "PvsBQP.StabRankUniform.stabRankCoreCompression_iff_P_eq_BQP",
    # Exact bounded-cutwidth reduced-density-matrix contraction (CutwidthCore)
    "PvsBQP.CutwidthCore.workFrontier_le_cutwidth",
    "PvsBQP.CutwidthCore.activeFrontier_le_cutwidth",
    "PvsBQP.CutwidthCore.cutwidth_le_of_forall",
    "PvsBQP.CutwidthCore.dmInit_eq_redDMOfState",
    "PvsBQP.CutwidthCore.dmIntro_eq_redDMOfState",
    "PvsBQP.CutwidthCore.dmGate_eq_redDMOfState",
    "PvsBQP.CutwidthCore.dmTrace_eq_redDMOfState",
    "PvsBQP.CutwidthCore.dmRunAt_eq_redDMOfState",
    "PvsBQP.CutwidthCore.cutwidthAcceptWeight_eq",
    "PvsBQP.CutwidthCore.cutwidthSimAccept_iff_accepts",
    "PvsBQP.CutwidthCore.cutwidthSimAccept_false_of_rejects",
    "PvsBQP.CutwidthCore.redDMOfState_natAbs_le",
    "PvsBQP.CutwidthCore.dmRunAt_natAbs_le",
    "PvsBQP.CutwidthCore.dmIntro_natAbs_le",
    "PvsBQP.CutwidthCore.dmGate_natAbs_le",
    # P-uniform compileCutwidth, strict separation & tightened residual (CutwidthUniform)
    "PvsBQP.CutwidthUniform.compileCutwidth_correct",
    "PvsBQP.CutwidthUniform.compileCutwidth_size_poly",
    "PvsBQP.CutwidthUniform.cwGateStage_spec",
    "PvsBQP.CutwidthUniform.cwTraceStage_spec",
    "PvsBQP.CutwidthUniform.cwStep_spec",
    "PvsBQP.CutwidthUniform.cwAllSteps_spec",
    "PvsBQP.CutwidthUniform.cwFinalStage_spec",
    "PvsBQP.CutwidthUniform.cwSetup_spec",
    "PvsBQP.CutwidthUniform.cwEmitter_spec",
    "PvsBQP.CutwidthUniform.compileCutwidth_pUniform",
    "PvsBQP.CutwidthUniform.logCutwidth_in_uniformP",
    "PvsBQP.CutwidthUniform.normalizeConeTableau_logCutwidth_in_uniformP",
    "PvsBQP.CutwidthUniform.cutwidthWitnessFamily_counts",
    "PvsBQP.CutwidthUniform.cutwidthWitnessFamily_poly",
    "PvsBQP.CutwidthUniform.cutwidthWitnessFamily_cutwidth_le",
    "PvsBQP.CutwidthUniform.cutwidthWitnessFamily_logCutwidth",
    "PvsBQP.CutwidthUniform.cutwidthWitnessFamily_safeSplitWires",
    "PvsBQP.CutwidthUniform.cutwidthWitnessFamily_not_logStabSplit",
    "PvsBQP.CutwidthUniform.cutwidthWitnessFamily_stabRank",
    "PvsBQP.CutwidthUniform.cutwidthWitnessFamily_decides",
    "PvsBQP.CutwidthUniform.cutwidthWitnessFamily_strict_separation",
    "PvsBQP.CutwidthUniform.cutwidthCoreCompression_iff_stabRankCoreCompression",
    "PvsBQP.CutwidthUniform.cutwidthCoreCompression_iff_P_eq_BQP",
    # Exact Majorana covariance-matrix matchgate / free-fermion simulation (MatchgateCore)
    "PvsBQP.MatchgateCore.covMat_basisState",
    "PvsBQP.MatchgateCore.covMat_diag_eq",
    "PvsBQP.MatchgateCore.totalWeight_runQuantum",
    "PvsBQP.MatchgateCore.covMat_mgX",
    "PvsBQP.MatchgateCore.covMat_mgZ",
    "PvsBQP.MatchgateCore.covMat_mgGHH",
    "PvsBQP.MatchgateCore.covMat_mgFSWAP",
    "PvsBQP.MatchgateCore.evalVec_house4Gates5",
    "PvsBQP.MatchgateCore.house4Mat_parity",
    "PvsBQP.MatchgateCore.house4Mat_comm_A",
    "PvsBQP.MatchgateCore.house4Mat_comm_B",
    "PvsBQP.MatchgateCore.covMat_mgHouse4",
    "PvsBQP.MatchgateCore.runCovMat_eq_covMat",
    "PvsBQP.MatchgateCore.runCovMat_init_natAbs_le",
    "PvsBQP.MatchgateCore.parseMatchgate_opsGates",
    "PvsBQP.MatchgateCore.matchgateAcceptWeight_eq",
    "PvsBQP.MatchgateCore.matchgateSimAccept_of_accepts",
    "PvsBQP.MatchgateCore.matchgateSimAccept_false_of_rejects",
    "PvsBQP.MatchgateCore.matchgateSimAccept_iff_accepts",
    # P-uniform compileMatchgate, dual StabRank+Cutwidth separation & tightened residual (MatchgateUniform)
    "PvsBQP.MatchgateUniform.compileMatchgate_correct",
    "PvsBQP.MatchgateUniform.compileMatchgate_size_poly",
    "PvsBQP.MatchgateUniform.mgSetup_spec",
    "PvsBQP.MatchgateUniform.mgHeader_spec",
    "PvsBQP.MatchgateUniform.mgInitStage_spec",
    "PvsBQP.MatchgateUniform.mgFinalStage_spec",
    "PvsBQP.MatchgateUniform.mgOpX_spec",
    "PvsBQP.MatchgateUniform.mgOpZ_spec",
    "PvsBQP.MatchgateUniform.mgOpGHH_spec",
    "PvsBQP.MatchgateUniform.mgOpFSWAP_spec",
    "PvsBQP.MatchgateUniform.mgOpHouse4_spec",
    "PvsBQP.MatchgateUniform.mgAllOps_spec",
    "PvsBQP.MatchgateUniform.mgEmitter_spec",
    "PvsBQP.MatchgateUniform.compileMatchgate_pUniform",
    "PvsBQP.MatchgateUniform.matchgate_in_uniformP",
    "PvsBQP.MatchgateUniform.normalizeConeTableau_matchgate_in_uniformP",
    "PvsBQP.MatchgateUniform.matchgateWitnessFamily_isMatchgate",
    "PvsBQP.MatchgateUniform.matchgateWitnessFamily_counts",
    "PvsBQP.MatchgateUniform.matchgateWitnessFamily_poly",
    "PvsBQP.MatchgateUniform.matchgateWitnessFamily_cutwidth_ge",
    "PvsBQP.MatchgateUniform.matchgateWitnessFamily_not_logCutwidth",
    "PvsBQP.MatchgateUniform.matchgateWitnessFamily_safeSplitWires",
    "PvsBQP.MatchgateUniform.matchgateWitnessFamily_not_logStabSplit",
    "PvsBQP.MatchgateUniform.matchgateWitnessFamily_stabRank_ge",
    "PvsBQP.MatchgateUniform.matchgateWitnessFamily_decides",
    "PvsBQP.MatchgateUniform.matchgateWitnessFamily_strict_separation",
    "PvsBQP.MatchgateUniform.matchgateCoreCompression_iff_cutwidthCoreCompression",
    "PvsBQP.MatchgateUniform.matchgateCoreCompression_iff_P_eq_BQP",
    # Exact permutation-invariant / Dicke-subspace Krawtchouk simulation (SymSubspaceCore)
    "PvsBQP.SymSubspaceCore.isBiSymVec_basisState",
    "PvsBQP.SymSubspaceCore.evalQGates_symAllZ",
    "PvsBQP.SymSubspaceCore.evalQGates_symAllCZ",
    "PvsBQP.SymSubspaceCore.evalQGates_symAllCCZ",
    "PvsBQP.SymSubspaceCore.evalQGates_symAllX",
    "PvsBQP.SymSubspaceCore.evalQGates_symAllH_biSym",
    "PvsBQP.SymSubspaceCore.krawTransform_eq_krawtchouk",
    "PvsBQP.SymSubspaceCore.evalVec_symAllH",
    "PvsBQP.SymSubspaceCore.acceptWeight_of_isBiSymVec",
    "PvsBQP.SymSubspaceCore.parseSymOps_opsGates",
    "PvsBQP.SymSubspaceCore.parseSymOpsOpt_opsGates",
    "PvsBQP.SymSubspaceCore.runSymOps_eq_evalVec",
    "PvsBQP.SymSubspaceCore.runSymOps_natAbs_le",
    "PvsBQP.SymSubspaceCore.symAcceptWeight_le",
    "PvsBQP.SymSubspaceCore.acceptWeight_runQuantum_sym",
    "PvsBQP.SymSubspaceCore.symSubspaceSimAccept_iff_accepts",
    "PvsBQP.SymSubspaceCore.symSubspaceSimAccept_of_accepts",
    "PvsBQP.SymSubspaceCore.symSubspaceSimAccept_false_of_rejects",
    # P-uniform compileSymSubspace, strict triple separation & tightened residual (SymSubspaceUniform)
    "PvsBQP.SymSubspaceUniform.mulRegG_spec",
    "PvsBQP.SymSubspaceUniform.kraw1DNG_spec",
    "PvsBQP.SymSubspaceUniform.hwStageNG_spec",
    "PvsBQP.SymSubspaceUniform.pascalStageNG_spec",
    "PvsBQP.SymSubspaceUniform.symOpStageNG_spec",
    "PvsBQP.SymSubspaceUniform.symAllOpsNG_spec",
    "PvsBQP.SymSubspaceUniform.symAccBlockNG_spec",
    "PvsBQP.SymSubspaceUniform.symWeightBlockNG_spec",
    "PvsBQP.SymSubspaceUniform.compileSymSubspace_correct",
    "PvsBQP.SymSubspaceUniform.compileSymSubspace_size_poly",
    "PvsBQP.SymSubspaceUniform.symSetup_spec",
    "PvsBQP.SymSubspaceUniform.symHeader_spec",
    "PvsBQP.SymSubspaceUniform.symEmitHW_spec",
    "PvsBQP.SymSubspaceUniform.symEmitPascal_spec",
    "PvsBQP.SymSubspaceUniform.symEmitAllOps_spec",
    "PvsBQP.SymSubspaceUniform.symEmitAccBlock_spec",
    "PvsBQP.SymSubspaceUniform.symEmitWeightBlock_spec",
    "PvsBQP.SymSubspaceUniform.symEmitter_spec",
    "PvsBQP.SymSubspaceUniform.compileSymSubspace_pUniform",
    "PvsBQP.SymSubspaceUniform.symSubspace_in_uniformP",
    "PvsBQP.SymSubspaceUniform.normalizeConeTableau_symSubspace_in_uniformP",
    "PvsBQP.SymSubspaceUniform.symSubspaceWitnessFamily_in_symSubspace",
    "PvsBQP.SymSubspaceUniform.symSubspaceWitnessFamily_poly",
    "PvsBQP.SymSubspaceUniform.symSubspaceWitnessFamily_decides",
    "PvsBQP.SymSubspaceUniform.symSubspaceWitnessFamily_safeSplitWires",
    "PvsBQP.SymSubspaceUniform.symSubspaceWitnessFamily_not_logStabSplit",
    "PvsBQP.SymSubspaceUniform.symSubspaceWitnessFamily_stabRank_ge",
    "PvsBQP.SymSubspaceUniform.symSubspaceWitnessFamily_cutwidth_ge",
    "PvsBQP.SymSubspaceUniform.symSubspaceWitnessFamily_not_logCutwidth",
    "PvsBQP.SymSubspaceUniform.symSubspaceWitnessFamily_not_matchgate",
    "PvsBQP.SymSubspaceUniform.symSubspaceWitnessFamily_parseMatchgate_mismatch",
    "PvsBQP.SymSubspaceUniform.symSubspaceWitnessFamily_not_isMatchgateFamily",
    "PvsBQP.SymSubspaceUniform.symSubspaceWitnessFamily_triple_separation",
    "PvsBQP.SymSubspaceUniform.symSubspaceCoreCompression_iff_matchgateCoreCompression",
    "PvsBQP.SymSubspaceUniform.symSubspaceCoreCompression_iff_P_eq_BQP",
    # Exact sparse backward Pauli propagation & Toffoli pruning (HeisenbergCore)
    "PvsBQP.HeisenbergCore.toffoliCommutesPauli_iff",
    "PvsBQP.HeisenbergCore.pauliExp_toffoli_of_commutes",
    "PvsBQP.HeisenbergCore.pauliExp_toffoli_eq_cnot",
    "PvsBQP.HeisenbergCore.obsExp_heisenbergStep",
    "PvsBQP.HeisenbergCore.obsExp_heisenbergProp",
    "PvsBQP.HeisenbergCore.heisenbergStep_length_le",
    "PvsBQP.HeisenbergCore.heisenbergProp_length_le",
    "PvsBQP.HeisenbergCore.heisenbergStep_L1_le",
    "PvsBQP.HeisenbergCore.heisenbergProp_L1_le",
    "PvsBQP.HeisenbergCore.heisenbergProp_coeff_le",
    "PvsBQP.HeisenbergCore.heisenbergActiveSplits_le_toffoliCount",
    "PvsBQP.HeisenbergCore.heisenbergSimExp_eq",
    "PvsBQP.HeisenbergCore.heisenbergSimAccept_iff_accepts",
    "PvsBQP.HeisenbergCore.heisenbergSimAccept_of_accepts",
    "PvsBQP.HeisenbergCore.heisenbergSimAccept_false_of_rejects",
    "PvsBQP.HeisenbergCore.heisenbergPrune_gates_le",
    "PvsBQP.HeisenbergCore.heisenbergPrune_hCount",
    "PvsBQP.HeisenbergCore.heisenbergPrune_toffoliCount",
    "PvsBQP.HeisenbergCore.heisenbergPrune_acceptWeight_eq",
    "PvsBQP.HeisenbergCore.heisenbergPrune_accepts_iff",
    "PvsBQP.HeisenbergCore.heisenbergPrune_rejects_iff",
    "PvsBQP.HeisenbergCore.heisenbergPrune_decides",
    "PvsBQP.HeisenbergCore.toffoliDelta4_length",
    "PvsBQP.HeisenbergCore.heisenbergMaskPruneAux_eq",
    "PvsBQP.HeisenbergCore.heisenbergMaskPrune_eq_heisenbergPrune",
    # P-uniform compileHeisenberg, strict quadruple separation & tightened residual (HeisenbergUniform)
    "PvsBQP.HeisenbergUniform.compileHeisenberg_correct",
    "PvsBQP.HeisenbergUniform.compileHeisenberg_size_poly",
    "PvsBQP.HeisenbergUniform.heisenbergPruneEmitter_spec",
    "PvsBQP.HeisenbergUniform.heisenbergPrune_pUniform",
    "PvsBQP.HeisenbergUniform.compileHeisenberg_pUniform",
    "PvsBQP.HeisenbergUniform.heisenberg_in_uniformP",
    "PvsBQP.HeisenbergUniform.normalizeConeTableau_heisenberg_in_uniformP",
    "PvsBQP.HeisenbergUniform.heisenbergWitnessFamily_gates_length",
    "PvsBQP.HeisenbergUniform.heisenbergWitnessFamily_poly",
    "PvsBQP.HeisenbergUniform.heisenbergWitnessFamily_decides",
    "PvsBQP.HeisenbergUniform.heisenbergWitnessFamily_activeSplits",
    "PvsBQP.HeisenbergUniform.heisenbergWitnessFamily_in_logHeisenbergSplit",
    "PvsBQP.HeisenbergUniform.heisenbergWitnessFamily_pUniform",
    "PvsBQP.HeisenbergUniform.heisenbergWitnessFamily_not_logStabSplit",
    "PvsBQP.HeisenbergUniform.heisenbergWitnessFamily_cutwidth_ge",
    "PvsBQP.HeisenbergUniform.heisenbergWitnessFamily_not_logCutwidth",
    "PvsBQP.HeisenbergUniform.heisenbergWitnessFamily_not_isMatchgateFamily",
    "PvsBQP.HeisenbergUniform.heisenbergWitnessFamily_not_isSymSubspaceFamily",
    "PvsBQP.HeisenbergUniform.heisenbergWitnessFamily_quadruple_separation",
    "PvsBQP.HeisenbergUniform.heisenbergCoreCompression_iff_symSubspaceCoreCompression",
    "PvsBQP.HeisenbergUniform.heisenbergCoreCompression_iff_P_eq_BQP",
    "PvsBQP.ExcitationCore.evalQGates_z",
    "PvsBQP.ExcitationCore.evalQGates_cz",
    "PvsBQP.ExcitationCore.evalQGates_ccz",
    "PvsBQP.ExcitationCore.evalQGates_swap",
    "PvsBQP.ExcitationCore.parseExcOpsOpt_opsGates",
    "PvsBQP.ExcitationCore.parseExcOps_opsGates",
    "PvsBQP.ExcitationCore.parseExcOpsFuel_sound",
    "PvsBQP.ExcitationCore.excInv_init",
    "PvsBQP.ExcitationCore.applyExcOp_step",
    "PvsBQP.ExcitationCore.evalExcOps_correct",
    "PvsBQP.ExcitationCore.excAcceptWeight_eq",
    "PvsBQP.ExcitationCore.excState_amp_bound",
    "PvsBQP.ExcitationCore.excAcceptWeight_bound",
    "PvsBQP.ExcitationCore.excitationSimAccept_iff_accepts",
    "PvsBQP.ExcitationUniform.andRegG_spec",
    "PvsBQP.ExcitationUniform.muxRegG_spec",
    "PvsBQP.ExcitationUniform.compileExcitation_correct",
    "PvsBQP.ExcitationUniform.compileExcitation_size_poly",
    "PvsBQP.ExcitationUniform.excSetup_spec",
    "PvsBQP.ExcitationUniform.excHeader_spec",
    "PvsBQP.ExcitationUniform.excEmitInit_spec",
    "PvsBQP.ExcitationUniform.excEmitZ_spec",
    "PvsBQP.ExcitationUniform.excEmitCZ_spec",
    "PvsBQP.ExcitationUniform.excEmitCCZ_spec",
    "PvsBQP.ExcitationUniform.excEmitSwap_spec",
    "PvsBQP.ExcitationUniform.excEmitH_spec",
    "PvsBQP.ExcitationUniform.excEmitAllOps_spec",
    "PvsBQP.ExcitationUniform.excEmitAccBlock_spec",
    "PvsBQP.ExcitationUniform.excEmitter_spec",
    "PvsBQP.ExcitationUniform.compileExcitation_pUniform",
    "PvsBQP.ExcitationUniform.excitation_in_uniformP",
    "PvsBQP.ExcitationUniform.normalizeConeTableau_excitation_in_uniformP",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_in_excitation",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_gates_length",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_poly",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_toffoliCount",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_hCount",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_decides",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_pUniform",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_safeSplitWires",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_not_logStabSplit",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_cutwidth_ge",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_not_logCutwidth",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_not_matchgate",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_parseMatchgate_mismatch",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_not_isMatchgateFamily",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_not_symSubspace",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_parseSymOps_mismatch",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_not_isSymSubspaceFamily",
    "PvsBQP.ExcitationUniform.excitationWitnessFamily_quadruple_separation",
    "PvsBQP.ExcitationUniform.excitationCoreCompression_iff_symSubspaceCoreCompression",
    "PvsBQP.ExcitationUniform.excitationCoreCompression_iff_P_eq_BQP",
    # Exact Markov–Shi bounded-treewidth tensor-network contraction (TreewidthCore)
    "PvsBQP.TreewidthCore.gateDisjoint.symm",
    "PvsBQP.TreewidthCore.get_maskBits",
    "PvsBQP.TreewidthCore.maskBits_eq_self_iff",
    "PvsBQP.TreewidthCore.maskBits_set_true",
    "PvsBQP.TreewidthCore.maskBits_set_false",
    "PvsBQP.TreewidthCore.maskBits_flip_true",
    "PvsBQP.TreewidthCore.maskBits_flip_false",
    "PvsBQP.TreewidthCore.gatesWithin_nil",
    "PvsBQP.TreewidthCore.gatesWithin_cons",
    "PvsBQP.TreewidthCore.gatesWithin_append",
    "PvsBQP.TreewidthCore.applyQGate_comm",
    "PvsBQP.TreewidthCore.evalQGates_append",
    "PvsBQP.TreewidthCore.evalQGates_comm_gate",
    "PvsBQP.TreewidthCore.evalQGates_comm_list",
    "PvsBQP.TreewidthCore.evalQGates_disjoint_amp",
    "PvsBQP.TreewidthCore.agreesOutside_eq_true",
    "PvsBQP.TreewidthCore.sumOverInt_mask_factor",
    "PvsBQP.TreewidthCore.evalQGates_amp_zero_outside",
    "PvsBQP.TreewidthCore.redDMOfState_disjoint_mul",
    "PvsBQP.TreewidthCore.acceptWeight_disjoint_append",
    "PvsBQP.TreewidthCore.mem_gateWires_iff",
    "PvsBQP.TreewidthCore.mem_addParent",
    "PvsBQP.TreewidthCore.addParent_nodup",
    "PvsBQP.TreewidthCore.addParent_length_le",
    "PvsBQP.TreewidthCore.stepParents_nodup",
    "PvsBQP.TreewidthCore.mem_stepParents_iff",
    "PvsBQP.TreewidthCore.stepParents_length_le",
    "PvsBQP.TreewidthCore.workBagAt_nodup",
    "PvsBQP.TreewidthCore.outBagAt_nodup",
    "PvsBQP.TreewidthCore.outBagAt_sub_workBagAt",
    "PvsBQP.TreewidthCore.workBagAt_le_treewidth",
    "PvsBQP.TreewidthCore.outBagAt_le_treewidth",
    "PvsBQP.TreewidthCore.treewidth_le_of_forall",
    "PvsBQP.TreewidthCore.ownerAt_some_mem_activeFrontier",
    "PvsBQP.TreewidthCore.treewidth_le_cutwidth",
    "PvsBQP.TreewidthCore.ownerAt_lt",
    "PvsBQP.TreewidthCore.parentsAt_lt",
    "PvsBQP.TreewidthCore.parentsAt_nodup",
    "PvsBQP.TreewidthCore.parentsAt_length_le",
    "PvsBQP.TreewidthCore.ownerAt_not_eq_of_mem_parents",
    "PvsBQP.TreewidthCore.ownerAt_eq_outBag",
    "PvsBQP.TreewidthCore.ownerAt_future_need",
    "PvsBQP.TreewidthCore.outBagAt_final_eq_singleton",
    "PvsBQP.TreewidthCore.compGatesAt_eq",
    "PvsBQP.TreewidthCore.compHAt_eq",
    "PvsBQP.TreewidthCore.active_comp_inv",
    "PvsBQP.TreewidthCore.fresh_wire_untouched_by_parents",
    "PvsBQP.TreewidthCore.mem_activeComps_iff",
    "PvsBQP.TreewidthCore.activeComps_nodup",
    "PvsBQP.TreewidthCore.deadComps_nodup",
    "PvsBQP.TreewidthCore.evalQGates_take_eq_active_dead",
    "PvsBQP.TreewidthCore.twTableAt_eq",
    "PvsBQP.TreewidthCore.dmMerge_eq_redDMOfState",
    "PvsBQP.TreewidthCore.twTableAt_eq_redDMOfState",
    "PvsBQP.TreewidthCore.twTableAt_natAbs_le",
    "PvsBQP.TreewidthCore.compHAt_le_hCount",
    "PvsBQP.TreewidthCore.parents_compHAt_sum_le",
    "PvsBQP.TreewidthCore.dmMerge_natAbs_le",
    "PvsBQP.TreewidthCore.treewidthAcceptWeight_eq",
    "PvsBQP.TreewidthCore.treewidthSimAccept_iff_accepts",
    "PvsBQP.TreewidthCore.treewidthSimAccept_false_of_rejects",
    # P-uniform compileTreewidth, strict quadruple separation & tightened residual (TreewidthUniform)
    "PvsBQP.TreewidthUniform.logTreewidth_of_logCutwidth",
    "PvsBQP.TreewidthUniform.compileTreewidth_correct",
    "PvsBQP.TreewidthUniform.compileTreewidth_size_poly",
    "PvsBQP.TreewidthUniform.twOwnerIdx_inj",
    "PvsBQP.TreewidthUniform.mem_outBagAt_iff_ownerAt",
    "PvsBQP.TreewidthUniform.inSubtree_le",
    "PvsBQP.TreewidthUniform.inSubtree_self",
    "PvsBQP.TreewidthUniform.compHAt_eq_inSubtree_count",
    "PvsBQP.TreewidthUniform.ArrRuns.out",
    "PvsBQP.TreewidthUniform.ArrRuns.setBit",
    "PvsBQP.TreewidthUniform.ArrRuns.ifBitT",
    "PvsBQP.TreewidthUniform.ArrRuns.ifBitF",
    "PvsBQP.TreewidthUniform.arrLoopE_spec",
    "PvsBQP.TreewidthUniform.arrLoopConstE_spec",
    "PvsBQP.TreewidthUniform.TWG_clean",
    "PvsBQP.TreewidthUniform.TWG_hi",
    "PvsBQP.TreewidthUniform.TWG_N",
    "PvsBQP.TreewidthUniform.TWG_ANC",
    "PvsBQP.TreewidthUniform.TWG_OQ",
    "PvsBQP.TreewidthUniform.TWG_H",
    "PvsBQP.TreewidthUniform.TWG_M",
    "PvsBQP.TreewidthUniform.TWG_L",
    "PvsBQP.TreewidthUniform.TWG_B",
    "PvsBQP.TreewidthUniform.TWG_C",
    "PvsBQP.TreewidthUniform.TWG_K",
    "PvsBQP.TreewidthUniform.TWG_D",
    "PvsBQP.TreewidthUniform.TWG_CELLS",
    "PvsBQP.TreewidthUniform.TWG_TBYTES",
    "PvsBQP.TreewidthUniform.TWG_STRIDE",
    "PvsBQP.TreewidthUniform.TWG_A",
    "PvsBQP.TreewidthUniform.TWG_W",
    "PvsBQP.TreewidthUniform.TWG_OUT",
    "PvsBQP.TreewidthUniform.TWG_ISCR",
    "PvsBQP.TreewidthUniform.TWG_GSCR",
    "PvsBQP.TreewidthUniform.TWG_TSCR",
    "PvsBQP.TreewidthUniform.TWG_FB",
    "PvsBQP.TreewidthUniform.twLookupOwner_spec_row",
    "PvsBQP.TreewidthUniform.twLookupOwner_spec",
    "PvsBQP.TreewidthUniform.twReadGate_spec",
    "PvsBQP.TreewidthUniform.twSubIdx_inj",
    "PvsBQP.TreewidthUniform.treewidthEmitter_spec",
    "PvsBQP.TreewidthUniform.compileTreewidth_pUniform",
    "PvsBQP.TreewidthUniform.treewidth_in_uniformP",
    "PvsBQP.TreewidthUniform.normalizeConeTableau_treewidth_in_uniformP",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_gates_length",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_poly",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_treewidth_le",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_logTreewidth",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_decides",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_safeSplitWires",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_not_logStabSplit",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_stabRank",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_cutwidth_ge",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_not_logCutwidth",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_not_matchgate",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_parseMatchgate_mismatch",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_not_isMatchgateFamily",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_not_symSubspace",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_parseSymOps_mismatch",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_not_isSymSubspaceFamily",
    "PvsBQP.TreewidthUniform.treewidthWitnessFamily_quadruple_separation",
    "PvsBQP.TreewidthUniform.treewidthCoreCompression_iff_symSubspaceCoreCompression",
    "PvsBQP.TreewidthUniform.treewidthCoreCompression_iff_P_eq_BQP",
    # Unified seven-pillar capstone, cumulative residual & sextuple separation (UnifiedFrontier)
    "PvsBQP.UnifiedFrontier.sevenPillar_in_uniformP",
    "PvsBQP.UnifiedFrontier.normalizeConeTableau_sevenPillar_in_uniformP",
    "PvsBQP.UnifiedFrontier.allSevenCoreCompression_iff_symSubspaceCoreCompression",
    "PvsBQP.UnifiedFrontier.allSevenCoreCompression_iff_treewidthCoreCompression",
    "PvsBQP.UnifiedFrontier.allSevenCoreCompression_iff_excitationCoreCompression",
    "PvsBQP.UnifiedFrontier.allSevenCoreCompression_iff_heisenbergCoreCompression",
    "PvsBQP.UnifiedFrontier.allSevenCoreCompression_iff_P_eq_BQP",
    "PvsBQP.UnifiedFrontier.treewidthWitnessFamily_heisenbergActiveSplits",
    "PvsBQP.UnifiedFrontier.treewidthWitnessFamily_logHeisenbergSplit",
    "PvsBQP.UnifiedFrontier.treewidthWitnessFamily_not_excitation",
    "PvsBQP.UnifiedFrontier.treewidthWitnessFamily_not_isExcitationFamily",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_gates_length",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_poly",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_treewidth_le",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_logTreewidth",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_run",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_decides",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_safeSplitWires",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_not_logStabSplit",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_cutwidth_ge",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_not_logCutwidth",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_not_isMatchgateFamily",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_not_isSymSubspaceFamily",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_not_isExcitationFamily",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_heisenbergActiveSplits_ge",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_not_logHeisenbergSplit",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_pUniform",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessFamily_sextuple_separation",
    "PvsBQP.UnifiedFrontier.treewidthSextupleWitnessLang_in_uniformP",
    # Parity language and non-trivial sextuple separation (NonTrivialWitnesses)
    "PvsBQP.NonTrivialWitnesses.parityLang_nil",
    "PvsBQP.NonTrivialWitnesses.parityLang_nonconstant",
    "PvsBQP.NonTrivialWitnesses.parityLang_full_sensitivity",
    "PvsBQP.NonTrivialWitnesses.parityLang_not_length_only",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_gates_length",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_polySize",
    "PvsBQP.NonTrivialWitnesses.parity_sextuplePairs_eval",
    "PvsBQP.NonTrivialWitnesses.parityGates_eval",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_output",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_exact",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_decides",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_nil",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_treewidth_le",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_logTreewidth",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_safeSplitWires",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_not_logStabSplit",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_cutwidth_ge",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_not_logCutwidth",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_not_matchgate",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_not_isMatchgate",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_not_symSubspace",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_not_isSymSubspace",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_not_excitation",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_not_isExcitation",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_heisenbergActiveSplits_ge",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_not_logHeisenbergSplit",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_pUniform",
    "PvsBQP.NonTrivialWitnesses.parityLang_in_uniformP",
    "PvsBQP.NonTrivialWitnesses.parityTreewidthSextupleWitness_sextuple_separation",
    "PvsBQP.NonTrivialWitnesses.nonTrivial_sextuple_separation_exists",
    "PvsBQP.FullSeparationMatrix.cutwidth_implies_treewidth_inclusion",
    "PvsBQP.FullSeparationMatrix.cutwidthSepWitness_full_separation",
    "PvsBQP.FullSeparationMatrix.treewidthSepWitness_full_separation",
    "PvsBQP.FullSeparationMatrix.stabRankSepWitness_full_separation",
    "PvsBQP.FullSeparationMatrix.heisenbergSepWitness_full_separation",
    "PvsBQP.FullSeparationMatrix.excitationSepWitness_full_separation",
    "PvsBQP.FullSeparationMatrix.symSubspaceSepWitness_full_separation",
    "PvsBQP.FullSeparationMatrix.matchgateSepWitness_pUniform",
    "PvsBQP.FullSeparationMatrix.matchgateSepWitness_full_separation",
    "PvsBQP.FullSeparationMatrix.full_seven_pillar_post_normalization_separation_matrix",
    # Previously uncovered library roots now imported by FullClosure
    "PvsBQP.Stage4.cleanWitness21",
    "PvsBQP.Stage4.clean_spec_satisfiable_21",
    "PvsBQP.Stage4.RMEmitParseFull.parsePairFamily_pUniform",
    "PvsBQP.Stage4.RMEmitSweep.shorHalfWitnessFamily_pUniform",
    "PvsBQP.Stage4.RMEmitSweep.cfSweepWitnessFamily_pUniform",
    "PvsBQP.Stage4.RMEmitSweep.emitCfSweepWitnessAt_spec",
    "PvsBQP.Stage4.RMEmitSweepCore.emitCfSweepWitnessAt_spec",
    # SemanticPredicates: circuit-equivalence-invariant semantic predicates for Pillars 3, 4, and 6
    "PvsBQP.SemanticPredicates.QStateEquiv.refl",
    "PvsBQP.SemanticPredicates.QStateEquiv.symm",
    "PvsBQP.SemanticPredicates.QStateEquiv.trans",
    "PvsBQP.SemanticPredicates.QStateEquiv.amp_eq_zero_iff",
    "PvsBQP.SemanticPredicates.QStateEquiv.amp_eq_iff",
    "PvsBQP.SemanticPredicates.QStateEquiv.applyQGate",
    "PvsBQP.SemanticPredicates.QStateEquiv.evalQGates",
    "PvsBQP.SemanticPredicates.QStateEquiv.accepts_iff",
    "PvsBQP.SemanticPredicates.QStateEquiv.rejects_iff",
    "PvsBQP.SemanticPredicates.CircuitSemEquiv.refl",
    "PvsBQP.SemanticPredicates.CircuitSemEquiv.symm",
    "PvsBQP.SemanticPredicates.CircuitSemEquiv.trans",
    "PvsBQP.SemanticPredicates.FamilySemEquiv.refl",
    "PvsBQP.SemanticPredicates.FamilySemEquiv.symm",
    "PvsBQP.SemanticPredicates.FamilySemEquiv.trans",
    "PvsBQP.SemanticPredicates.FamilySemEquiv.decides_iff",
    "PvsBQP.SemanticPredicates.evalQGates_xx",
    "PvsBQP.SemanticPredicates.evalQGates_hh_equiv",
    "PvsBQP.SemanticPredicates.sumFin_congr",
    "PvsBQP.SemanticPredicates.sumFin_zero",
    "PvsBQP.SemanticPredicates.sumFin_add",
    "PvsBQP.SemanticPredicates.sumFin_mul_left",
    "PvsBQP.SemanticPredicates.sumFin_ite_eq",
    "PvsBQP.SemanticPredicates.isGaussianCov_of_equiv",
    "PvsBQP.SemanticPredicates.semMatchgateCircuit_of_equiv",
    "PvsBQP.SemanticPredicates.semMatchgateFamily_of_equiv",
    "PvsBQP.SemanticPredicates.semMatchgateCircuit_of_isMatchgateCircuit",
    "PvsBQP.SemanticPredicates.semMatchgateFamily_of_isMatchgateFamily",
    "PvsBQP.SemanticPredicates.isBiSymState_of_equiv",
    "PvsBQP.SemanticPredicates.semSymSubspaceCircuit_of_equiv",
    "PvsBQP.SemanticPredicates.semSymSubspaceFamily_of_equiv",
    "PvsBQP.SemanticPredicates.semSymSubspaceCircuit_of_isSymSubspaceCircuit",
    "PvsBQP.SemanticPredicates.semSymSubspaceFamily_of_isSymSubspaceFamily",
    "PvsBQP.SemanticPredicates.isBoundedExcitationState_of_equiv",
    "PvsBQP.SemanticPredicates.semExcitationCircuit_of_equiv",
    "PvsBQP.SemanticPredicates.semExcitationFamily_of_equiv",
    "PvsBQP.SemanticPredicates.semExcitationCircuit_of_isExcitationCircuit",
    "PvsBQP.SemanticPredicates.semExcitationFamily_of_isExcitationFamily",
    "PvsBQP.SemanticPredicates.mgStrictWitness_equiv_id",
    "PvsBQP.SemanticPredicates.semMatchgate_strictly_stronger_than_syntactic",
    "PvsBQP.SemanticPredicates.symStrictWitness_equiv_id",
    "PvsBQP.SemanticPredicates.semSymSubspace_strictly_stronger_than_syntactic",
    "PvsBQP.SemanticPredicates.excStrictWitness_equiv_id",
    "PvsBQP.SemanticPredicates.semExcitation_strictly_stronger_than_syntactic",
    "PvsBQP.SemanticPredicates.semMatchgateSepFamily_in_matchgate",
    "PvsBQP.SemanticPredicates.semMatchgateSepFamily_in_semMatchgate",
    "PvsBQP.SemanticPredicates.semMatchgateSepFamily_not_semSymSubspace",
    "PvsBQP.SemanticPredicates.semMatchgateSepFamily_not_semExcitation",
    "PvsBQP.SemanticPredicates.semSymSepFamily_in_symSubspace",
    "PvsBQP.SemanticPredicates.semSymSepFamily_in_semSymSubspace",
    "PvsBQP.SemanticPredicates.semSymSepFamily_not_semMatchgate",
    "PvsBQP.SemanticPredicates.semSymSepFamily_not_semExcitation",
    "PvsBQP.SemanticPredicates.semExcSepFamily_in_excitation",
    "PvsBQP.SemanticPredicates.semExcSepFamily_in_semExcitation",
    "PvsBQP.SemanticPredicates.semExcSepFamily_not_semSymSubspace",
    "PvsBQP.SemanticPredicates.semExcSepFamily_not_semMatchgate",
    "PvsBQP.SemanticPredicates.intrinsic_three_pillar_pairwise_separations",
    "PvsBQP.SemanticPredicates.parityTreewidthSextupleWitness_not_semExcitation",
    "PvsBQP.SemanticPredicates.parityTreewidthSextupleWitness_not_semSymSubspace",
    "PvsBQP.SemanticPredicates.parityTreewidthSextupleWitness_not_semMatchgate",
    "PvsBQP.SemanticPredicates.parityTreewidthSextupleWitness_intrinsic_triple_escape",
    # Roadmap Item 5: Dyadic <-> Complex Clifford+T Bridge
    "PvsBQP.CliffordTBridge.uniformBQP_subset_complexCliffordTUniformBQP",
    "PvsBQP.CliffordTBridge.compileFamilyCTToQ_decides",
    "PvsBQP.CliffordTBridge.compileFamilyCTToQ_pUniform",
    "PvsBQP.CliffordTBridge.complexCliffordTUniformBQP_subset_uniformBQP",
    "PvsBQP.CliffordTBridge.uniformBQP_iff_complexCliffordTUniformBQP",
    "PvsBQP.CliffordTBridge.uniformBQP_eq_complexCliffordTUniformBQP",
    "PvsBQP.CliffordTBridge.factoring_in_complexCliffordTUniformBQP",
    "PvsBQP.CliffordTBridge.allSevenCoreCompressionOpen_iff_complexCliffordT",
]

DEPENDS_RE = re.compile(r"^'([^']+)' depends on axioms: \[(.*)$", re.S)
NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms\s*$")
ERROR_RE = re.compile(r"(^|\s)error(\(|:)", re.M)


def lean_source():
    lines = ["import " + m for m in IMPORTS]
    lines += ["#print axioms " + t for t in THEOREMS]
    return "\n".join(lines) + "\n"


def records(output):
    """Yield logical records, joining wrapped axiom lists."""
    buf = None
    for raw in output.splitlines():
        if buf is None:
            if DEPENDS_RE.match(raw) and "]" not in raw:
                buf = raw
                continue
            yield raw
        else:
            buf += " " + raw.strip()
            if "]" in raw:
                yield buf
                buf = None
    if buf is not None:
        yield buf


def parse(output):
    """Return ({name: [axioms]}, [unparsed 'depends on axioms' lines])."""
    found, bad = {}, []
    for rec in records(output):
        rec = rec.strip()
        m = NONE_RE.match(rec)
        if m:
            found[m.group(1)] = []
            continue
        m = DEPENDS_RE.match(rec)
        if m:
            name, rest = m.group(1), m.group(2)
            if "]" not in rest:
                bad.append(rec)
                continue
            body = rest[: rest.index("]")]
            found[name] = [a.strip() for a in body.split(",") if a.strip()]
    return found, bad


def check(output, lean_rc):
    ok = True
    if lean_rc != 0:
        print(f"FAIL: lake env lean exited with code {lean_rc}")
        ok = False
    if ERROR_RE.search(output):
        print("FAIL: Lean reported an error")
        ok = False
    found, bad = parse(output)
    for rec in bad:
        print(f"FAIL: could not parse axiom record: {rec}")
        ok = False
    for t in THEOREMS:
        if t not in found:
            print(f"FAIL: no #print axioms output for {t}")
            ok = False
            continue
        axioms = found[t]
        extra = sorted(set(axioms) - ALLOWED)
        status = "OK  " if not extra else "FAIL"
        print(f"{status} {t}: [{', '.join(axioms)}]")
        if extra:
            print(f"     disallowed axiom(s): {', '.join(extra)}")
            ok = False
    return ok


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--parse-only", metavar="FILE",
                    help="parse saved #print axioms output instead of running Lean")
    ap.add_argument("--repo", default=None,
                    help="repository root (default: parent of this script's directory)")
    args = ap.parse_args()

    if args.parse_only:
        with open(args.parse_only, encoding="utf-8") as f:
            output = f.read()
        rc = 0
    else:
        repo = args.repo or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        try:
            proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=lean_source(),
                                  capture_output=True, text=True, cwd=repo)
        except FileNotFoundError:
            print("FAIL: 'lake' not found on PATH")
            return 1
        output = proc.stdout + proc.stderr
        rc = proc.returncode
        print(output.rstrip())
        print("---")

    ok = check(output, rc)
    n = len(THEOREMS)
    if ok:
        print(f"PASS: all {n} key theorems depend only on axioms within "
              "{propext, Classical.choice, Quot.sound}")
        return 0
    print("FAIL: axiom check failed")
    return 1


if __name__ == "__main__":
    sys.exit(main())
