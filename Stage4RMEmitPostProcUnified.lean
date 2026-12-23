-- Verified partial slice: shorPostProcUnifiedG wired + defs-only unified family stubs.
-- Next residual: emitShorPostProcUnifiedFamily header + PUniformQuantum proof.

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

/-- Complete `RM.Stmt 61` emitter for `shorPostProcUnifiedFamily` (defs-only; no header yet). -/
def emitShorPostProcUnifiedFamily : Stmt 61 :=
  .seq setupPPURegs (emitShorPostProcUnifiedAt 0 1 2 3 4 5 6 8 9)

end PvsBQP.Stage4.RMEmitPostProcUnified
