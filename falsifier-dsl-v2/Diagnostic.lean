import MatchgateDecider
import CutwidthDecider
import StabRankDecider
open PvsBQP PvsBQP.FalsifierDSL

def cwBad : GenFam := {
 ancSpec := { coeff := 1, degree := 1, minConst := 1 }
 outputExpr := .const 0
 globalWires := []
 blocks := [
   .windowedLoop {coeff := 1, degree := 1, minConst := 0} 1 {a:=0,b:=1} [.x (.loopPlus 0)],
   .windowedLoop {coeff := 1, degree := 1, minConst := 0} 1 {a:=0,b:=1} [.x (.loopPlus 0)]
 ]
}

#eval (decideCutwidth cwBad, (cwBad.eval 7).gates.length,
  (CutwidthCore.workFrontier (cwBad.eval 7) 8).length, (extractCutwidthBound cwBad).eval 7)
#eval [ (mgPathDemo.eval 3).ancillas, (mgPathDemo.eval 3).gates.length,
 (cwWindowDemo.eval 3).gates.length, (stabRankDemo.eval 3).gates.length]

def stBad : GenFam := {
 ancSpec := {coeff:=1, degree:=1, minConst:=2}
 outputExpr := .const 1
 globalWires := []
 blocks := [
  .stabSplitLoop {coeff:=1, degree:=1, minConst:=0} [0]
    [.toffoli (.const 0) (.loopPlus 0) (.loopPlus 1)]
 ]
}
#eval (decideStabRank stBad, (StabRankCore.safeSplitWires (stBad.eval 3)).map Fin.val)
