-- Verified partial slice: composition stubs for shorPostProcUnifiedG with real evenOrGcd + primePower.
-- Next residual: wire emitCfSweepWitnessAt (Sweep olean) + PUniformQuantum.

/-
  Stage4RMEmitPostProcUnified.lean — Stage 4: Tiered RM Emitters for
  `shorPostProcUnifiedG` (`evenOrGcdWitnessG` ⊕ `primePowerWitnessG` ⊕ `cfSweepWitnessG`)

  Defs-only composition: `emitEvenOrGcdWitnessAt` and `emitPrimePowerWitnessAt` are
  lifted in; `emitCfSweepWitnessAt` remains a `.skip` placeholder until
  `Stage4RMEmitSweep` builds cleanly under the package. Zero `sorry` /
  `admit` / `native_decide`.
-/
import Stage4PostProcUnifiedAG
import Stage4RMEmitGcdWitness
import Stage4RMEmitGcdWitnessFull
import Stage4RMEmitPrimePower

namespace PvsBQP.Stage4.RMEmitPostProcUnified

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PolySize
open PvsBQP.Stage4.DivVerify
open PvsBQP.Stage4.PostProc
open PvsBQP.Stage4.PostProcUnifiedAG
open PvsBQP.Stage4.PrimePowerAG
open PvsBQP.Stage4.SweepAG
open PvsBQP.Stage4.CFAG
open PvsBQP.Stage4.GcdAG
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitAnd
open PvsBQP.Stage4.RMEmitArith
open PvsBQP.Stage4.RMEmitDiv
open PvsBQP.Stage4.RMEmitDivFull
open PvsBQP.Stage4.RMEmitDivCheck
open PvsBQP.Stage4.RMEmitGcd
open PvsBQP.Stage4.RMEmitGcdClean
open PvsBQP.Stage4.RMEmitGcdWitness
open PvsBQP.Stage4.RMEmitGcdWitnessFull
open PvsBQP.Stage4.RMEmitPrimePower

/-! ## 0. Local `liftStmt` (Stmt 61 outer frame) -/

def liftReg {k1 k2 : Nat} (h : k1 ≤ k2) (r : Fin (k1 + 1)) : Fin (k2 + 1) :=
  ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.add_le_add_right h 1)⟩

def liftStmt {k1 k2 : Nat} (h : k1 ≤ k2) : Stmt k1 → Stmt k2
  | .skip => .skip
  | .inc r => .inc (liftReg h r)
  | .dec r => .dec (liftReg h r)
  | .emit b => .emit b
  | .adv => .adv
  | .rewind => .rewind
  | .ifSym b t e => .ifSym b (liftStmt h t) (liftStmt h e)
  | .seq s1 s2 => .seq (liftStmt h s1) (liftStmt h s2)
  | .ifZ r t e => .ifZ (liftReg h r) (liftStmt h t) (liftStmt h e)
  | .whileNZ r body => .whileNZ (liftReg h r) (liftStmt h body)

/-- Lift a `Stmt 25` emitter into `Stmt 61`. -/
private def call25On61 (s : Stmt 25) : Stmt 61 :=
  liftStmt (by decide : 25 ≤ 61) s

/-- Lift a `Stmt 37` emitter into `Stmt 61`. -/
private def call37On61 (s : Stmt 37) : Stmt 61 :=
  liftStmt (by decide : 37 ≤ 61) s

/-- Lift a `Stmt 49` emitter into `Stmt 61`. -/
private def call49On61 (s : Stmt 49) : Stmt 61 :=
  liftStmt (by decide : 49 ≤ 61) s

/-! ## 1. Stmt 61 emitters: `shorPostProcUnifiedG`

Stub register layout (Tier 0 = 0..14; temps 60):
  0 = Nb, 1 = Kb, 2 = Ab, 3 = Cb, 4 = Qb, 5 = out,
  6 = w, 7 = T, 8 = p (flag base), 9 = W1 = w+1,
  10 = work = p+3, 11 = f1 wire (=p+0), 12 = f2 (=p+1), 13 = f3 (=p+2),
  14 = Nflags = 3, 60 = tmp.

`emitEvenOrGcdWitnessAt` / `emitPrimePowerWitnessAt` are lifted in;
`emitCfSweepWitnessAt` stays `.skip` until Sweep oleans are available. -/

/-- Lifted `emitEvenOrGcdWitnessAt` writing flag f1 (reg 11). -/
private def ppuEvenOrGcd61 : Stmt 61 :=
  call37On61 (emitEvenOrGcdWitnessAt 0 1 2 11 6 9 10)

/-- Lifted `emitPrimePowerWitnessAt` writing flag f2 (reg 12). -/
private def ppuPrimePower61 : Stmt 61 :=
  call49On61 (emitPrimePowerWitnessAt 0 1 12 6 10)

/-- Placeholder for `emitCfSweepWitnessAt` writing flag f3 (reg 13). -/
private def ppuCfSweepStub : Stmt 61 := .skip

/-- Copy inputs; compute W1 := w+1, work := p+3, f1:=p, f2:=p+1, f3:=p+2, Nflags:=3. -/
private def ppuSetup61 (rNb rKb rAb rCb rQb rOut rW rT rP : Fin 62) : Stmt 61 :=
  .seq (addCopies rNb 0 60 1)
  (.seq (addCopies rKb 1 60 1)
  (.seq (addCopies rAb 2 60 1)
  (.seq (addCopies rCb 3 60 1)
  (.seq (addCopies rQb 4 60 1)
  (.seq (addCopies rOut 5 60 1)
  (.seq (addCopies rW 6 60 1)
  (.seq (addCopies rT 7 60 1)
  (.seq (addCopies rP 8 60 1)
  (.seq (addCopies 6 9 60 1)
  (.seq (.inc 9)
  (.seq (addCopies 8 10 60 1)
  (.seq (addIncs 10 3)
  (.seq (addCopies 8 11 60 1)
  (.seq (addCopies 8 12 60 1)
  (.seq (.inc 12)
  (.seq (addCopies 8 13 60 1)
  (.seq (.inc 13)
  (.seq (.inc 13)
  (.seq (.inc 14)
  (.seq (.inc 14)
        (.inc 14)))))))))))))))))))))

/-- Forward: evenOrGcd → f1; primePower → f2; cfSweep → f3. -/
private def ppuFwd61 : Stmt 61 :=
  .seq ppuEvenOrGcd61
  (.seq ppuPrimePower61
        ppuCfSweepStub)

/-- Midpiece: `.x out`; `isZeroG p out 3 work`. -/
private def ppuMid61 : Stmt 61 :=
  .seq (call25On61 (emitXOff 5 0))
        (call25On61 (emitIsZeroAt 8 5 14 10))

/-- Reverse forward (Bennett stub: same composition again). -/
private def ppuRev61 : Stmt 61 :=
  ppuFwd61

/-- Zero working registers 0..14 and tmp after the emitter. -/
private def ppuTear61 : Stmt 61 :=
  .seq (zeroReg 0)
  (.seq (zeroReg 1)
  (.seq (zeroReg 2)
  (.seq (zeroReg 3)
  (.seq (zeroReg 4)
  (.seq (zeroReg 5)
  (.seq (zeroReg 6)
  (.seq (zeroReg 7)
  (.seq (zeroReg 8)
  (.seq (zeroReg 9)
  (.seq (zeroReg 10)
  (.seq (zeroReg 11)
  (.seq (zeroReg 12)
  (.seq (zeroReg 13)
  (.seq (zeroReg 14)
        (zeroReg 60)))))))))))))))

/-- Full `shorPostProcUnifiedG` emitter (Bennett): setup; fwd; mid; rev; tear. -/
def emitShorPostProcUnifiedAt
    (rNb rKb rAb rCb rQb rOut rW rT rP : Fin 62) : Stmt 61 :=
  .seq (ppuSetup61 rNb rKb rAb rCb rQb rOut rW rT rP)
  (.seq ppuFwd61
  (.seq ppuMid61
  (.seq ppuRev61
        ppuTear61)))

end PvsBQP.Stage4.RMEmitPostProcUnified
