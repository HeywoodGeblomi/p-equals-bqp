-- Verified partial slice: unified family + header emitter wired (defs-only).
-- Next residual: header/spec + PUniformQuantum proof via polyTime_of_rm.

/-
  Stage4RMEmitPostProcUnified.lean — Stage 4: Tiered RM Emitters for
  `shorPostProcUnifiedG` (`evenOrGcdWitnessG` ⊕ `primePowerWitnessG` ⊕ `cfSweepWitnessG`)

  Defs-only composition: lifts `emitEvenOrGcdWitnessAt`, `emitPrimePowerWitnessAt`,
  and `emitCfSweepWitnessAt` (via `Stage4RMEmitSweepCore`). Zero `sorry` /
  `admit` / `native_decide`.
-/
import Stage4PostProcUnifiedAG
import Stage4RMEmitGcdWitness
import Stage4RMEmitGcdWitnessFull
import Stage4RMEmitPrimePower
import Stage4RMEmitSweepCore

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
open PvsBQP.Stage4.RMEmitSweepCore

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

`emitEvenOrGcdWitnessAt` / `emitPrimePowerWitnessAt` / `emitCfSweepWitnessAt` are wired. -/

/-- Lifted `emitEvenOrGcdWitnessAt` writing flag f1 (reg 11). -/
private def ppuEvenOrGcd61 : Stmt 61 :=
  call37On61 (emitEvenOrGcdWitnessAt 0 1 2 11 6 9 10)

/-- Lifted `emitPrimePowerWitnessAt` writing flag f2 (reg 12). -/
private def ppuPrimePower61 : Stmt 61 :=
  call49On61 (emitPrimePowerWitnessAt 0 1 12 6 10)

/-- `emitCfSweepWitnessAt` writing flag f3 (reg 13). -/
private def ppuCfSweep61 : Stmt 61 :=
  emitCfSweepWitnessAt 0 1 2 3 4 13 6 9 7 10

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
        ppuCfSweep61)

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


/-! ## 2. Defs-only `shorPostProcUnifiedFamily` (PUniformQuantum scaffolding)

Wire layout matches `cfSweepWitnessFamily`: `W = n + 2`, `T = 2 * n + 4`,
`Nb = 0`, `Kb = n + 3`, `Ab = 2 * n + 6`, `Cb = 3 * n + 9`, `Qb = 4 * n + 12`,
`out = 5 * n + 15`, `p = 5 * n + 16`. Header/`polyTime_of_rm` left for residual.
-/

/-- Ancilla count for `shorPostProcUnifiedFamily n`. -/
def ppuAnc (n : Nat) : Nat := 4 * n + 16 + postProcUnifiedSize (n + 2) (2 * n + 4)

/-- Output wire for `shorPostProcUnifiedFamily n`. -/
def ppuOut (n : Nat) : Nat := 5 * n + 15

/-- Total wires for `shorPostProcUnifiedFamily n`. -/
def ppuTotal (n : Nat) : Nat := n + ppuAnc n

/-- Full clean-ancilla Bennett unified Shor post-processing circuit family:
    `n ↦ shorPostProcUnifiedG 0 (n+3) (2*n+6) (3*n+9) (4*n+12) (5*n+15) (n+2) (2*n+4) (5*n+16)`. -/
def shorPostProcUnifiedFamily : QuantumFamily := fun n =>
  { ancillas := ppuAnc n
    gates := compile (n + ppuAnc n)
      (shorPostProcUnifiedG 0 (n + 3) (2 * n + 6) (3 * n + 9) (4 * n + 12) (5 * n + 15)
        (n + 2) (2 * n + 4) (5 * n + 16))
    output := ⟨ppuOut n, by unfold ppuAnc ppuOut; omega⟩ }

/-- Setup registers `1..9` on `Stmt 61` from `r0 = n` for `shorPostProcUnifiedFamily`
    (same layout as `setupCFSwRegs`; reg 7 holds `W + 1` unused by the unified emitter). -/
private def setupPPURegs : Stmt 61 :=
  .seq (addCopies 0 1 15 1) (.seq (addIncs 1 3)
  (.seq (addCopies 0 2 15 2) (.seq (addIncs 2 6)
  (.seq (addCopies 0 3 15 3) (.seq (addIncs 3 9)
  (.seq (addCopies 0 4 15 4) (.seq (addIncs 4 12)
  (.seq (addCopies 0 5 15 5) (.seq (addIncs 5 15)
  (.seq (addCopies 0 6 15 1) (.seq (addIncs 6 2)
  (.seq (addCopies 0 7 15 1) (.seq (addIncs 7 3)
  (.seq (addCopies 0 8 15 2) (.seq (addIncs 8 4)
  (.seq (addCopies 0 9 15 5) (addIncs 9 16)))))))))))))))))

/-! ## 3. Local size-adder helpers for `emitPPUHdr` (defs-only; private copies) -/

/-- Generic `rDst += ρ rCnt * ρ rVal` using zeroed scratch `rSave, rTmp`. -/
private def addMul {k : Nat} (rCnt rVal rDst rSave rTmp : Fin (k + 1)) : Stmt k :=
  .seq (.whileNZ rCnt (.seq (.dec rCnt) (.seq (.inc rSave) (addCopies rVal rDst rTmp 1))))
       (.whileNZ rSave (.seq (.dec rSave) (.inc rCnt)))

/-- `rDst += c * ρ rBase * ρ rCnt + d * ρ rCnt` on `Stmt 37` (`rTmp` scratch). -/
private def addMulLin37 (rBase rCnt rDst rTmp : Fin 38) (c d : Nat) : Stmt 37 :=
  .seq (addCopies rBase rTmp 15 c)
  (.seq (addIncs rTmp d)
        (addMul rCnt rTmp rDst 14 15))

/-- Put `euSize W` into reg `12`, given `ρ rW1 = W + 1` (`ZeroFrom 12`). -/
private def setEuSize12 (rW1 : Fin 38) : Stmt 37 :=
  .seq (addCopies rW1 12 15 10)
  (.seq (addIncs 12 2)
  (.seq (addCopies rW1 13 15 18)
  (.seq (addIncs 13 5)
  (.seq (addMul rW1 13 12 14 15)
        (zeroReg 13)))))

/-- Add `gcdSize W` to `rDst` (`< 12`), given `ρ rW1 = W + 1`. -/
private def addGcdSize (rW1 rDst : Fin 38) : Stmt 37 :=
  .seq (addCopies rW1 rDst 15 4)
  (.seq (.inc rDst)
  (.seq (setEuSize12 rW1)
  (.seq (addCopies rW1 13 15 2)
  (.seq (addMulLin37 12 13 rDst 15 1 0)
        (zeroReg 12)))))

/-- Add `divCheckSize W` to `rDst` (`< 12`), given `ρ rW1 = W + 1`. -/
private def addDivCheckSize (rW1 rDst : Fin 38) : Stmt 37 :=
  .seq (addCopies rW1 rDst 15 13)
  (.seq (addIncs rDst 11)
  (.seq (addCopies rW1 13 15 1)
        (addMulLin37 rW1 13 rDst 15 5 1)))

/-- Add `mpSize W W` to `rDst` (`< 10`), given `ρ rW = W`, `ρ rW1 = W + 1`. -/
private def addMpSize37 (rW rW1 rDst : Fin 38) : Stmt 37 :=
  .seq (addCopies rW1 10 15 26)
  (.seq (addIncs 10 11)
  (.seq (addMul rW1 10 11 14 15)
  (.seq (addCopies rW1 rDst 15 2)
  (.seq (addMul rW 11 rDst 14 15)
  (.seq (zeroReg 11)
        (zeroReg 10))))))

/-- Add `shorHalfSize W` into `rDst` (`< 10`). -/
private def addShorHalfSize37 (rW rW1 rDst : Fin 38) : Stmt 37 :=
  .seq (addCopies rW1 rDst 15 9)
  (.seq (addIncs rDst 2)
  (.seq (addMpSize37 rW rW1 rDst)
  (.seq (addGcdSize rW1 rDst)
        (addDivCheckSize rW1 rDst))))

/-- Add `csOffSH W T` into reg `19` on `Stmt 49` (`ρ rW1 = W+1`, `ρ rT = T`). -/
private def addCfOffSH49 (rW1 rT rP : Fin 50) : Stmt 49 :=
  .seq (addCopies rW1 20 23 18)
  (.seq (addIncs 20 5)
  (.seq (addCopies rW1 21 23 10)
  (.seq (addIncs 21 2)
  (.seq (addMul rW1 20 21 22 23)
  (.seq (addCopies rP 19 23 1)
  (.seq (addCopies rW1 19 23 5)
  (.seq (.inc 19)
  (.seq (addMul rT 21 19 22 23)
  (.seq (zeroReg 21)
        (zeroReg 20))))))))))

/-- Add `evenOrGcdSize W` into `rDst` on `Stmt 37` (`ρ rW1 = W+1`).
    Uses `eogOffGcd_closed`: `eogOffGcd W = 8*(W+1)+10`, then `+(W+1)+gcdSize+divCheckSize`. -/
private def addEvenOrGcdSize37 (rW1 rDst : Fin 38) : Stmt 37 :=
  .seq (addCopies rW1 rDst 15 9)
  (.seq (addIncs rDst 10)
  (.seq (addGcdSize rW1 rDst)
        (addDivCheckSize rW1 rDst)))

/-- Add `nrSize (W) (W-1)` for `W = w+1` into `rDst` (`ρ rW1 = W`).
    Closed form: `5*(W)^2 + 15*W + 3` when `e = W-1`. -/
private def addNrSizeSelf37 (rW1 rDst : Fin 38) : Stmt 37 :=
  -- 10 := 5*W1; rDst += W1*10 + 15*W1 + 3
  .seq (addCopies rW1 10 15 5)
  (.seq (addMul rW1 10 rDst 14 15)
  (.seq (addCopies rW1 rDst 15 15)
  (.seq (addIncs rDst 3)
        (zeroReg 10))))

/-- Add `ppSweepSize W` into `rDst` given `ρ rW1 = W+1` (`W = w`).
    `ppSweepSize W = 2*W + (W+1) + nrSize (W+1) W + divCheckSize W`
    `= 3*(W+1) - 2 + nrSize (W+1) W + divCheckSize W`. -/
private def addPpSweepSize37 (rW1 rDst : Fin 38) : Stmt 37 :=
  .seq (addCopies rW1 rDst 15 3)
  (.seq (.dec rDst)
  (.seq (.dec rDst)
  (.seq (addNrSizeSelf37 rW1 rDst)
        (addDivCheckSize rW1 rDst))))

/-- Header emitter for `shorPostProcUnifiedFamily` on `Stmt 61`:
    computes `ppuAnc n` into reg `19`, emits `encodeHeader (ppuAnc n) (ρ 5)`,
    zeroes reg `19` and reg `0`. Layout matches `setupPPURegs` /
    `cfSweepWitnessFamily` (`W = n+2`, `T = 2*n+4`). -/
private def emitPPUHdr : Stmt 61 :=
  -- start from cfSweepSize contribution (same as emitCFSwHdr core)
  .seq (liftStmt (by decide : 49 ≤ 61) (addCfOffSH49 7 8 10))
  (.seq (addCopies 0 19 25 4)
  (.seq (addIncs 19 16)
  (.seq (addCopies 8 19 25 2)
  (.seq (addCopies 6 12 25 1)
  (.seq (addCopies 7 13 25 1)
  (.seq (liftStmt (by decide : 49 ≤ 61) (shiftStmt 12 (addShorHalfSize37 0 1 8)))
  (.seq (addCopies 20 19 25 1)
  (.seq (zeroReg 20)
  (.seq (zeroReg 13)
  (.seq (zeroReg 12)
  -- +6 + evenOrGcdSize W + ppSweepSize W  (postProcUnifiedSize - cfSweepSize)
  (.seq (addIncs 19 6)
  (.seq (addCopies 6 12 25 1)
  (.seq (addCopies 7 13 25 1)
  (.seq (liftStmt (by decide : 49 ≤ 61) (shiftStmt 12 (addEvenOrGcdSize37 1 8)))
  (.seq (addCopies 20 19 25 1)
  (.seq (zeroReg 20)
  (.seq (zeroReg 13)
  (.seq (zeroReg 12)
  (.seq (addCopies 6 12 25 1)
  (.seq (addCopies 7 13 25 1)
  (.seq (liftStmt (by decide : 49 ≤ 61) (shiftStmt 12 (addPpSweepSize37 1 8)))
  (.seq (addCopies 20 19 25 1)
  (.seq (zeroReg 20)
  (.seq (zeroReg 13)
  (.seq (zeroReg 12)
  (.seq (emitQHeader 19 5 24 25 26 27)
  (.seq (zeroReg 19)
        (zeroReg 0))))))))))))))))))))))))))))

/-- Complete `RM.Stmt 61` emitter for `shorPostProcUnifiedFamily` (header + body). -/
def emitShorPostProcUnifiedFamily : Stmt 61 :=
  .seq setupPPURegs (.seq emitPPUHdr (emitShorPostProcUnifiedAt 0 1 2 3 4 5 6 8 9))

end PvsBQP.Stage4.RMEmitPostProcUnified
