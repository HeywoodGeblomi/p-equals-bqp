import MatchgateDecider
import CutwidthDecider
import StabRankDecider

/-!
# Counterexamples, Regression Checks, and Axiom Audits

Records the two Lean-verified counterexample families that refuted the earlier,
un-strengthened `decideCutwidth` and `decideStabRank` checkers, and verifies that:
1. Both families still exceed their extracted bounds (`cwCounterexample_exceeds`,
   `stCounterexample_exceeds`),
2. The strengthened `decideCutwidth` and `decideStabRank` now **reject** both
   counterexamples by `rfl`,
3. All genuine demos still **pass** by `rfl`, and
4. Every end-to-end `UniformP` theorem is free of `sorryAx`.
-/

namespace PvsBQP
namespace FalsifierDSL

/-- Two sweeps across the same wires. Each individual window is small, but between the sweeps
    every wire touched by the first sweep is still needed by the second. -/
def cwCounterexample : GenFam := {
  ancSpec := { coeff := 1, degree := 1, minConst := 1 }
  outputExpr := .const 0
  globalWires := []
  blocks := [
    .windowedLoop { coeff := 1, degree := 1, minConst := 0 } 1 { a := 0, b := 1 } [.x (.loopPlus 0)],
    .windowedLoop { coeff := 1, degree := 1, minConst := 0 } 1 { a := 0, b := 1 } [.x (.loopPlus 0)]
  ]
}

/-- Historical bound violation that refuted the old multi-block `decideCutwidth`. -/
theorem cwCounterexample_exceeds :
    (extractCutwidthBound cwCounterexample).eval 7 <
      (CutwidthCore.workFrontier (cwCounterexample.eval 7) 8).length := by
  decide +kernel

/-- The strengthened `decideCutwidth` rejects `cwCounterexample`. -/
theorem decideCutwidth_rejects_cwCounterexample :
    decideCutwidth cwCounterexample = false := rfl

/-- Genuine Cutwidth demos still pass. -/
theorem decideCutwidth_accepts_cwWindowDemo :
    decideCutwidth cwWindowDemo = true := rfl
theorem decideCutwidth_accepts_cwHFreeDemo :
    decideCutwidth cwHFreeDemo = true := rfl

/-- Wire 0 is the only declared split wire, but the loop creates additional undeclared
    safe split wires via `.h (.loopPlus 2)`. -/
def stCounterexample : GenFam := {
  ancSpec := { coeff := 1, degree := 1, minConst := 2 }
  outputExpr := .const 1
  globalWires := []
  blocks := [
    .stabSplitLoop { coeff := 1, degree := 1, minConst := 0 } [0]
      [.h (.loopPlus 2), .toffoli (.const 0) (.loopPlus 2) (.const 1)]
  ]
}

/-- Historical bound violation that refuted the old `decideStabRank`. -/
theorem stCounterexample_exceeds :
    (extractStabSplitBound stCounterexample).eval 4 <
      (StabRankUniform.safeSplitWires (stCounterexample.eval 4)).length := by
  decide +kernel

/-- The strengthened `decideStabRank` rejects `stCounterexample`. -/
theorem decideStabRank_rejects_stCounterexample :
    decideStabRank stCounterexample = false := rfl

/-- Genuine StabRank and Matchgate demos still pass. -/
theorem decideStabRank_accepts_stabRankDemo :
    decideStabRank stabRankDemo = true := rfl
theorem decideMatchgate_accepts_mgPathDemo :
    decideMatchgate mgPathDemo = true := rfl

/-- Nontrivial concrete expansion of the existing Cutwidth demo. -/
theorem cwHFreeDemo_concrete :
    (cwHFreeDemo.eval 1).gates.length = 4 ∧
    isHFreeGates (cwHFreeDemo.eval 1).gates = true := by
  decide +kernel

#print axioms GenFam.eval_pUniform
#print axioms GenFam.eval_ancillas_poly
#print axioms GenFam.eval_gates_poly
#print axioms dsl_matchgate_in_uniformP
#print axioms dsl_matchgate_hFree_in_uniformP
#print axioms dsl_cutwidth_in_uniformP
#print axioms dsl_cutwidth_hFree_in_uniformP
#print axioms cwHFreeDemo_in_uniformP
#print axioms dsl_stabRank_in_uniformP
#print axioms dsl_stabRank_hFree_in_uniformP
#print axioms decideCutwidth_rejects_cwCounterexample
#print axioms decideStabRank_rejects_stCounterexample

end FalsifierDSL
end PvsBQP
