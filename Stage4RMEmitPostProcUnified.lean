-- Verified partial slice: unified family + emitPPUHdr + setupPPURegs_spec.
-- Next residual: remaining size-adder specs / emitPPUHdr_spec + PUniformQuantum proof.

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
import Stage4OrderAG
import Stage4RMEmitModPow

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
open PvsBQP.Stage4.OrderAG
open PvsBQP.Stage4.RMEmitModPow
open PvsBQP.Stage4.RMEmitModPowFull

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

/-- Add `(ρ rCnt) * (c * ρ rBase + d)` to `rDst`, zeroing `rCnt`, using zeroed `rTmp`. -/
private def addMulLin37 (rBase rCnt rDst rTmp : Fin 38) (c d : Nat) : Stmt 37 :=
  .whileNZ rCnt (.seq (.dec rCnt) (.seq (addCopies rBase rDst rTmp c) (addIncs rDst d)))

/-- Put `euSize W` into reg `12`, given `ρ rW1 = W + 1` (`ZeroFrom 12`). -/
private def setEuSize12 (rW1 : Fin 38) : Stmt 37 :=
  .seq (addCopies rW1 12 15 10)
  (.seq (addIncs 12 2)
  (.seq (addCopies rW1 13 15 1)
        (addMulLin37 rW1 13 12 15 18 5)))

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


/-! ## 4. `setupPPURegs_spec` (identical layout to `setupCFSwRegs`) -/

private theorem runs_seq {k : Nat} {w : List OutSym} {s1 s2 : Stmt k}
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 b1 b2 : Nat} {o1 o2 : List OutSym}
    (h1 : Runs w s1 ρ0 p0 ρ1 p1 b1 o1) (h2 : Runs w s2 ρ1 p1 ρ2 p2 b2 o2) :
    Runs w (.seq s1 s2) ρ0 p0 ρ2 p2 (b1 + b2) (o1 ++ o2) := by
  obtain ⟨c1, hc1, e1⟩ := h1; obtain ⟨c2, hc2, e2⟩ := h2
  exact ⟨c1 + c2, Nat.add_le_add hc1 hc2, Exec.seq e1 e2⟩

private theorem runs_mono {k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ0 ρ1 : Regs k} {p0 p1 b1 b2 : Nat} {o : List OutSym}
    (hle : b1 ≤ b2) (h : Runs w s ρ0 p0 ρ1 p1 b1 o) :
    Runs w s ρ0 p0 ρ1 p1 b2 o := by
  obtain ⟨c, hc, e⟩ := h; exact ⟨c, Nat.le_trans hc hle, e⟩

private theorem setR62_ne {ρ : Regs 61} {a b : Fin 62} {v : Nat}
    (h : a.val ≠ b.val) : setR ρ a v b = ρ b :=
  setR_other ρ v (fun heq => h (congrArg Fin.val heq.symm))

private theorem setupPPURegs_spec (n : Nat) :
    ∃ ρ : Regs 61,
      ρ 0 = n ∧ ρ 1 = n + 3 ∧ ρ 2 = 2 * n + 6 ∧ ρ 3 = 3 * n + 9 ∧
      ρ 4 = 4 * n + 12 ∧ ρ 5 = 5 * n + 15 ∧ ρ 6 = n + 2 ∧ ρ 7 = n + 3 ∧
      ρ 8 = 2 * n + 4 ∧ ρ 9 = 5 * n + 16 ∧ ZeroFrom 10 ρ ∧
      Runs [] setupPPURegs (regs0 61 n) 0 ρ 0 (400 * n + 450) [] := by
  have hz0 : ZeroFrom 1 (regs0 61 n) := fun i hi => by
    unfold regs0; split
    · next h => omega
    · rfl
  have h0 : regs0 61 n 0 = n := by unfold regs0; rfl
  have s1 := addCopies_spec (w := []) (0 : Fin 62) 1 15 (by decide) (by decide) (by decide) 1 (regs0 61 n) 0 (hz0 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR (regs0 61 n) 1 (regs0 61 n 1 + 1 * regs0 61 n 0) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := []) (1 : Fin 62) 3 ρ1 0
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 1 (ρ1 1 + 3) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := []) (0 : Fin 62) 2 15 (by decide) (by decide) (by decide) 2 ρ2 0
    (by rw [hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 2 (ρ2 2 + 2 * ρ2 0) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addIncs_spec (w := []) (2 : Fin 62) 6 ρ3 0
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 2 (ρ3 2 + 6) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := []) (0 : Fin 62) 3 15 (by decide) (by decide) (by decide) 3 ρ4 0
    (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 3 (ρ4 3 + 3 * ρ4 0) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addIncs_spec (w := []) (3 : Fin 62) 9 ρ5 0
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 3 (ρ5 3 + 9) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := []) (0 : Fin 62) 4 15 (by decide) (by decide) (by decide) 4 ρ6 0
    (by rw [hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 4 (ρ6 4 + 4 * ρ6 0) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addIncs_spec (w := []) (4 : Fin 62) 12 ρ7 0
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 4 (ρ7 4 + 12) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := addCopies_spec (w := []) (0 : Fin 62) 5 15 (by decide) (by decide) (by decide) 5 ρ8 0
    (by rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 5 (ρ8 5 + 5 * ρ8 0) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := addIncs_spec (w := []) (5 : Fin 62) 15 ρ9 0
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 5 (ρ9 5 + 15) := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := addCopies_spec (w := []) (0 : Fin 62) 6 15 (by decide) (by decide) (by decide) 1 ρ10 0
    (by rw [hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 6 (ρ10 6 + 1 * ρ10 0) := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 := addIncs_spec (w := []) (6 : Fin 62) 2 ρ11 0
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 6 (ρ11 6 + 2) := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := addCopies_spec (w := []) (0 : Fin 62) 7 15 (by decide) (by decide) (by decide) 1 ρ12 0
    (by rw [hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 7 (ρ12 7 + 1 * ρ12 0) := ⟨_, rfl⟩; rw [← hρ13] at s13
  have s14 := addIncs_spec (w := []) (7 : Fin 62) 3 ρ13 0
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR ρ13 7 (ρ13 7 + 3) := ⟨_, rfl⟩; rw [← hρ14] at s14
  have s15 := addCopies_spec (w := []) (0 : Fin 62) 8 15 (by decide) (by decide) (by decide) 2 ρ14 0
    (by rw [hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ15, hρ15⟩ : ∃ x, x = setR ρ14 8 (ρ14 8 + 2 * ρ14 0) := ⟨_, rfl⟩; rw [← hρ15] at s15
  have s16 := addIncs_spec (w := []) (8 : Fin 62) 4 ρ15 0
  obtain ⟨ρ16, hρ16⟩ : ∃ x, x = setR ρ15 8 (ρ15 8 + 4) := ⟨_, rfl⟩; rw [← hρ16] at s16
  have s17 := addCopies_spec (w := []) (0 : Fin 62) 9 15 (by decide) (by decide) (by decide) 5 ρ16 0
    (by rw [hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ17, hρ17⟩ : ∃ x, x = setR ρ16 9 (ρ16 9 + 5 * ρ16 0) := ⟨_, rfl⟩; rw [← hρ17] at s17
  have s18 := addIncs_spec (w := []) (9 : Fin 62) 16 ρ17 0
  obtain ⟨ρ18, hρ18⟩ : ∃ x, x = setR ρ17 9 (ρ17 9 + 16) := ⟨_, rfl⟩; rw [← hρ18] at s18
  have h2_0 : ρ2 0 = n := by rw [hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h0]
  have h4_0 : ρ4 0 = n := by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), h2_0]
  have h6_0 : ρ6 0 = n := by rw [hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), h4_0]
  have h8_0 : ρ8 0 = n := by rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), h6_0]
  have h10_0 : ρ10 0 = n := by rw [hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), h8_0]
  have h12_0 : ρ12 0 = n := by rw [hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), h10_0]
  have h14_0 : ρ14 0 = n := by rw [hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), h12_0]
  have h16_0 : ρ16 0 = n := by rw [hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), h14_0]
  have h18_0 : ρ18 0 = n := by rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), h16_0]
  have h18_1 : ρ18 1 = n + 3 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR_same, hρ1, setR_same, hz0 1 (by decide), h0]; omega
  have h18_2 : ρ18 2 = 2 * n + 6 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR_same, hρ3, setR_same, h2_0,
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 2 (by decide)]; omega
  have h18_3 : ρ18 3 = 3 * n + 9 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR_same, hρ5, setR_same, h4_0, hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 3 (by decide)]; omega
  have h18_4 : ρ18 4 = 4 * n + 12 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR_same, hρ7, setR_same, h6_0,
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 4 (by decide)]; omega
  have h18_5 : ρ18 5 = 5 * n + 15 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR_same, hρ9, setR_same, h8_0, hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 5 (by decide)]; omega
  have h18_6 : ρ18 6 = n + 2 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR_same, hρ11, setR_same, h10_0,
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 6 (by decide)]; omega
  have h18_7 : ρ18 7 = n + 3 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR_same, hρ13, setR_same, h12_0, hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 7 (by decide)]; omega
  have h18_8 : ρ18 8 = 2 * n + 4 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR_same, hρ15, setR_same, h14_0,
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 8 (by decide)]; omega
  have h18_9 : ρ18 9 = 5 * n + 16 := by
    rw [hρ18, setR_same, hρ17, setR_same, h16_0, hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 9 (by decide)]; omega
  have h18_z10 : ZeroFrom 10 ρ18 := fun i hi => by
    rw [hρ18, setR62_ne (by omega), hρ17, setR62_ne (by omega), hρ16, setR62_ne (by omega), hρ15, setR62_ne (by omega),
        hρ14, setR62_ne (by omega), hρ13, setR62_ne (by omega), hρ12, setR62_ne (by omega), hρ11, setR62_ne (by omega),
        hρ10, setR62_ne (by omega), hρ9, setR62_ne (by omega), hρ8, setR62_ne (by omega), hρ7, setR62_ne (by omega),
        hρ6, setR62_ne (by omega), hρ5, setR62_ne (by omega), hρ4, setR62_ne (by omega), hρ3, setR62_ne (by omega),
        hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]
    exact hz0 i (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
    (runs_seq s13 (runs_seq s14 (runs_seq s15 (runs_seq s16 (runs_seq s17 s18))))))))))))))))
  simp only [List.append_nil] at hseq
  refine ⟨ρ18, h18_0, h18_1, h18_2, h18_3, h18_4, h18_5, h18_6, h18_7, h18_8, h18_9, h18_z10,
    runs_mono ?_ hseq⟩
  rw [h0, h2_0, h4_0, h6_0, h8_0, h10_0, h12_0, h14_0, h16_0]
  omega


/-! ## 5. Size-adder specs (`addMul` stack from SweepCore) -/

private theorem fin_ne_of_lt {n : Nat} {a b : Fin n} (h : a.val < b.val) : a ≠ b :=
  fun heq => by subst heq; exact Nat.lt_irrefl _ h

private theorem setR_ne {ρ : Regs 37} {a b : Fin 38} {v : Nat}
    (h : a.val ≠ b.val) : setR ρ a v b = ρ b :=
  setR_other ρ v (fun heq => h (congrArg Fin.val heq.symm))

private theorem addMul_loop_spec {k : Nat} {w : List OutSym} (rCnt rVal rDst rSave rTmp : Fin (k + 1))
    (hCV : rCnt ≠ rVal) (hCD : rCnt ≠ rDst) (hCS : rCnt ≠ rSave) (hCT : rCnt ≠ rTmp)
    (hVD : rVal ≠ rDst) (hVS : rVal ≠ rSave) (hVT : rVal ≠ rTmp)
    (hDS : rDst ≠ rSave) (hDT : rDst ≠ rTmp) (hST : rSave ≠ rTmp) :
    ∀ (n : Nat) (ρ : Regs k) (pos : Nat),
      ρ rCnt = n → ρ rTmp = 0 →
      Runs w (.whileNZ rCnt (.seq (.dec rCnt) (.seq (.inc rSave) (addCopies rVal rDst rTmp 1))))
        ρ pos (setR (setR (setR ρ rCnt 0) rSave (ρ rSave + n)) rDst (ρ rDst + n * ρ rVal)) pos
        (n * (16 * ρ rVal + 18) + 2) []
  | 0, ρ, pos, hC, _ => by
    have hEq : setR (setR (setR ρ rCnt 0) rSave (ρ rSave + 0)) rDst (ρ rDst + 0 * ρ rVal) = ρ := by
      funext j
      by_cases hD : j = rDst
      · subst hD; simp [setR_same]
      rw [setR_other _ _ hD]
      by_cases hS : j = rSave
      · subst hS; simp [setR_same]
      rw [setR_other _ _ hS]
      by_cases hCj : j = rCnt
      · subst hCj; simp [setR_same, hC]
      rw [setR_other _ _ hCj]
    rw [hEq]; exact ⟨2, by omega, Exec.whileZ hC⟩
  | n + 1, ρ, pos, hC, hT => by
    have s1 : Runs w (.dec rCnt) ρ pos (setR ρ rCnt (ρ rCnt - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec rCnt ρ pos⟩
    set ρ1 := setR ρ rCnt (ρ rCnt - 1)
    have s2 : Runs w (.inc rSave) ρ1 pos (setR ρ1 rSave (ρ1 rSave + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc rSave ρ1 pos⟩
    set ρ2 := setR ρ1 rSave (ρ1 rSave + 1)
    have h2_T : ρ2 rTmp = 0 := by simp [ρ2, ρ1, setR_other, hST.symm, hCT.symm, hT]
    have h2_V : ρ2 rVal = ρ rVal := by simp [ρ2, ρ1, setR_other, hVS, hCV.symm]
    have s3 := addCopies_spec (w := w) rVal rDst rTmp hVD hVT hDT 1 ρ2 pos h2_T
    set ρ3 := setR ρ2 rDst (ρ2 rDst + 1 * ρ2 rVal)
    have hbody := runs_seq s1 (runs_seq s2 s3)
    simp only [List.nil_append] at hbody
    have hrec := addMul_loop_spec (w := w) rCnt rVal rDst rSave rTmp hCV hCD hCS hCT hVD hVS hVT hDS hDT hST
      n ρ3 pos
      (by simp [ρ3, ρ2, ρ1, setR_other, hCD, hCS, setR_same, hC])
      (by simp [ρ3, setR_other, hDT.symm, h2_T])
    have h3_V : ρ3 rVal = ρ rVal := by simp [ρ3, setR_other, hVD, h2_V]
    rw [h2_V] at hbody; rw [h3_V] at hrec
    have hfin : setR (setR (setR ρ3 rCnt 0) rSave (ρ3 rSave + n)) rDst (ρ3 rDst + n * ρ rVal) =
        setR (setR (setR ρ rCnt 0) rSave (ρ rSave + (n + 1))) rDst (ρ rDst + (n + 1) * ρ rVal) := by
      funext j
      by_cases hD : j = rDst
      · subst hD; rw [setR_same, setR_same]; simp only [ρ3, ρ2, ρ1, setR_same, setR_other _ _ hDS, setR_other _ _ hCD.symm, h2_V]
        rw [Nat.add_mul]; omega
      rw [setR_other _ _ hD, setR_other _ _ hD]
      by_cases hS : j = rSave
      · subst hS; rw [setR_same, setR_same]; simp only [ρ3, ρ2, ρ1, setR_other _ _ hDS.symm, setR_same, setR_other _ _ hCS.symm]; omega
      rw [setR_other _ _ hS, setR_other _ _ hS]
      by_cases hCj : j = rCnt
      · subst hCj; rw [setR_same, setR_same]
      rw [setR_other _ _ hCj, setR_other _ _ hCj]; simp [ρ3, ρ2, ρ1, setR_other, hD, hS, hCj]
    rw [hfin] at hrec
    rcases hbody with ⟨c1, hc1, e1⟩; rcases hrec with ⟨c2, hc2, e2⟩
    refine ⟨c1 + c2 + 4, ?_, Exec.whileS (by omega) e1 e2⟩
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem moveBack_spec {k : Nat} {w : List OutSym} (rSave rCnt : Fin (k + 1)) (hSC : rSave ≠ rCnt) :
    ∀ (n : Nat) (ρ : Regs k) (pos : Nat), ρ rSave = n →
      Runs w (.whileNZ rSave (.seq (.dec rSave) (.inc rCnt))) ρ pos
        (setR (setR ρ rSave 0) rCnt (ρ rCnt + n)) pos (7 * n + 2) []
  | 0, ρ, pos, hS => by
    have hEq : setR (setR ρ rSave 0) rCnt (ρ rCnt + 0) = ρ := by
      funext j
      by_cases hC : j = rCnt
      · subst hC; simp [setR_same]
      rw [setR_other _ _ hC]
      by_cases hSj : j = rSave
      · subst hSj; simp [setR_same, hS]
      rw [setR_other _ _ hSj]
    rw [hEq]; exact ⟨2, by omega, Exec.whileZ hS⟩
  | n + 1, ρ, pos, hS => by
    have s1 : Runs w (.dec rSave) ρ pos (setR ρ rSave (ρ rSave - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec rSave ρ pos⟩
    set ρ1 := setR ρ rSave (ρ rSave - 1)
    have s2 : Runs w (.inc rCnt) ρ1 pos (setR ρ1 rCnt (ρ1 rCnt + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc rCnt ρ1 pos⟩
    set ρ2 := setR ρ1 rCnt (ρ1 rCnt + 1)
    have hbody := runs_seq s1 s2; simp only [List.nil_append] at hbody
    have hrec := moveBack_spec (w := w) rSave rCnt hSC n ρ2 pos (by simp [ρ2, ρ1, setR_other, hSC, setR_same, hS])
    have hfin : setR (setR ρ2 rSave 0) rCnt (ρ2 rCnt + n) = setR (setR ρ rSave 0) rCnt (ρ rCnt + (n + 1)) := by
      funext j
      by_cases hC : j = rCnt
      · subst hC; rw [setR_same, setR_same]; simp only [ρ2, ρ1, setR_same, setR_other _ _ hSC.symm]; omega
      rw [setR_other _ _ hC, setR_other _ _ hC]
      by_cases hSj : j = rSave
      · subst hSj; rw [setR_same, setR_same]
      rw [setR_other _ _ hSj, setR_other _ _ hSj]; simp [ρ2, ρ1, setR_other, hC, hSj]
    rw [hfin] at hrec
    rcases hbody with ⟨c1, hc1, e1⟩; rcases hrec with ⟨c2, hc2, e2⟩
    exact ⟨c1 + c2 + 4, by omega, Exec.whileS (by omega) e1 e2⟩

private theorem addMul_spec {k : Nat} {w : List OutSym} (rCnt rVal rDst rSave rTmp : Fin (k + 1))
    (hCV : rCnt ≠ rVal) (hCD : rCnt ≠ rDst) (hCS : rCnt ≠ rSave) (hCT : rCnt ≠ rTmp)
    (hVD : rVal ≠ rDst) (hVS : rVal ≠ rSave) (hVT : rVal ≠ rTmp)
    (hDS : rDst ≠ rSave) (hDT : rDst ≠ rTmp) (hST : rSave ≠ rTmp)
    (ρ : Regs k) (pos : Nat) (hS : ρ rSave = 0) (hT : ρ rTmp = 0) :
    Runs w (addMul rCnt rVal rDst rSave rTmp) ρ pos
      (setR ρ rDst (ρ rDst + ρ rCnt * ρ rVal)) pos
      (ρ rCnt * (16 * ρ rVal + 25) + 4) [] := by
  have s1 := addMul_loop_spec (w := w) rCnt rVal rDst rSave rTmp hCV hCD hCS hCT hVD hVS hVT hDS hDT hST (ρ rCnt) ρ pos rfl hT
  set ρ1 := setR (setR (setR ρ rCnt 0) rSave (ρ rSave + ρ rCnt)) rDst (ρ rDst + ρ rCnt * ρ rVal)
  have s2 := moveBack_spec (w := w) rSave rCnt hCS.symm (ρ rCnt) ρ1 pos
    (by simp [ρ1, setR_other, hDS.symm, setR_same, hS])
  have hfin : setR (setR ρ1 rSave 0) rCnt (ρ1 rCnt + ρ rCnt) = setR ρ rDst (ρ rDst + ρ rCnt * ρ rVal) := by
    funext j
    by_cases hC : j = rCnt
    · subst hC; rw [setR_same, setR_other _ _ hCD]; simp [ρ1, setR_other, hCD, hCS, setR_same]
    rw [setR_other _ _ hC]
    by_cases hSj : j = rSave
    · subst hSj; rw [setR_same, setR_other _ _ hDS.symm, hS]
    rw [setR_other _ _ hSj]; simp only [ρ1]
    by_cases hD : j = rDst
    · subst hD; rw [setR_same, setR_same]
    rw [setR_other _ _ hD, setR_other _ _ hD, setR_other _ _ hSj, setR_other _ _ hC]
  rw [hfin] at s2
  have hseq := runs_seq s1 s2; simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have h1 : ρ rCnt * (16 * ρ rVal + 18) + 7 * ρ rCnt = ρ rCnt * (16 * ρ rVal + 25) := by
    rw [Nat.mul_comm 7 (ρ rCnt), ← Nat.mul_add]
  omega


private theorem addMpSize37_spec {m : Nat} {w : List OutSym} (rW rW1 rDst : Fin 38)
    (hW : rW.val < 10) (hW1 : rW1.val < 10) (hDst : rDst.val < 10)
    (hWD : rW ≠ rDst) (hW1D : rW1 ≠ rDst)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hWeq : ρ rW = W) (hW1eq : ρ rW1 = W + 1)
    (hMpm : mpSize W W ≤ m) :
    Runs w (addMpSize37 rW rW1 rDst) ρ pos (setR ρ rDst (ρ rDst + mpSize W W)) pos
      ((W + 1) * ((W + 1) * 620 + 20 * m + 40) + 620 * m + 650) [] := by
  have hmps : mpStepSize W = (W + 1) * (26 * (W + 1) + 11) := by
    rw [mpStepSize_closed, Nat.mul_comm 3 (W + 1), ← Nat.mul_add]; exact congrArg ((W + 1) * ·) (by omega)
  have hmp_le : mpStepSize W ≤ m ∨ W = 0 := by
    cases W with
    | zero => right; rfl
    | succ k =>
      left; have : mpSize (k + 1) (k + 1) = 2 * (k + 2) + (k + 1) * mpStepSize (k + 1) := rfl
      have h1 : 1 * mpStepSize (k + 1) ≤ (k + 1) * mpStepSize (k + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  have hW1m : W + 1 ≤ m := by unfold mpSize at hMpm; omega
  have s1 := addCopies_spec (w := w) rW1 10 15 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 26 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 10 (ρ 10 + 26 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := w) (10 : Fin 38) 11 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 10 (ρ1 10 + 11) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_10 : ρ2 10 = 26 * (W + 1) + 11 := by rw [hρ2, setR_same, hρ1, setR_same, hz 10 (by decide), hW1eq]; omega
  have h2_W1 : ρ2 rW1 = W + 1 := by rw [hρ2, setR_ne (by show (10 : Fin 38).val ≠ rW1.val; omega), hρ1, setR_ne (by show (10 : Fin 38).val ≠ rW1.val; omega), hW1eq]
  have h2_W : ρ2 rW = W := by rw [hρ2, setR_ne (by show (10 : Fin 38).val ≠ rW.val; omega), hρ1, setR_ne (by show (10 : Fin 38).val ≠ rW.val; omega), hWeq]
  have h2_z11 : ZeroFrom 11 ρ2 := fun i hi => by
    rw [hρ2, setR_ne (by omega), hρ1, setR_ne (by omega)]; exact hz i (by omega)
  have s3 := addMul_spec (w := w) rW1 10 11 14 15
    (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 pos (h2_z11 14 (by decide)) (h2_z11 15 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 11 (ρ2 11 + ρ2 rW1 * ρ2 10) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_11 : ρ3 11 = mpStepSize W := by
    rw [hρ3, setR_same, h2_z11 11 (by decide), h2_W1, h2_10, Nat.zero_add, ← hmps]
  have h3_W1 : ρ3 rW1 = W + 1 := by rw [hρ3, setR_ne (by omega), h2_W1]
  have h3_W : ρ3 rW = W := by rw [hρ3, setR_ne (by omega), h2_W]
  have s4 := addCopies_spec (w := w) rW1 rDst 15 hW1D (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) 2 ρ3 pos
    (by rw [hρ3, setR_ne (by decide)]; exact h2_z11 15 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 rDst (ρ3 rDst + 2 * ρ3 rW1) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_W : ρ4 rW = W := by rw [hρ4, setR_other _ _ hWD, h3_W]
  have h4_11 : ρ4 11 = mpStepSize W := by rw [hρ4, setR_ne (by omega), h3_11]
  have h4_z12 : ZeroFrom 12 ρ4 := fun i hi => by
    rw [hρ4, setR_ne (by omega), hρ3, setR_ne (by omega)]; exact h2_z11 i (by omega)
  have s5 := addMul_spec (w := w) rW 11 rDst 14 15
    (fin_ne_of_lt (by omega)) hWD (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (fin_ne_of_lt (by show rDst.val < (11 : Fin 38).val; omega)).symm (by decide) (by decide) (fin_ne_of_lt (by show rDst.val < (14 : Fin 38).val; omega)) (fin_ne_of_lt (by show rDst.val < (15 : Fin 38).val; omega)) (by decide)
    ρ4 pos (h4_z12 14 (by decide)) (h4_z12 15 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 rDst (ρ4 rDst + ρ4 rW * ρ4 11) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := zeroReg_spec (w := w) (11 : Fin 38) (mpStepSize W) ρ5 pos (by rw [hρ5, setR_ne (by omega), h4_11])
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 11 0 := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := zeroReg_spec (w := w) (10 : Fin 38) (26 * (W + 1) + 11) ρ6 pos
    (by rw [hρ6, setR_ne (by decide), hρ5, setR_ne (by omega), hρ4, setR_ne (by omega), hρ3, setR_ne (by decide), h2_10])
  have hfin : setR ρ6 10 0 = setR ρ rDst (ρ rDst + mpSize W W) := by
    funext j
    by_cases hj10 : j = 10
    · subst hj10; rw [setR_same, setR_ne (by omega), hz 10 (by decide)]
    rw [setR_other _ _ hj10, hρ6]
    by_cases hj11 : j = 11
    · subst hj11; rw [setR_same, setR_ne (by omega), hz 11 (by decide)]
    rw [setR_other _ _ hj11, hρ5]
    by_cases hjD : j = rDst
    · subst hjD; rw [setR_same, setR_same, h4_W, h4_11, hρ4, setR_same, h3_W1,
        hρ3, setR_ne (by omega), hρ2, setR_ne (by omega), hρ1, setR_ne (by omega)]
      unfold mpSize; omega
    · rw [setR_other _ _ hjD, setR_other _ _ hjD, hρ4, setR_other _ _ hjD,
          hρ3, setR_other _ _ hj11, hρ2, setR_other _ _ hj10, hρ1, setR_other _ _ hj10]
  rw [hfin] at s7
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append] at hseq
  rw [hW1eq, h2_W1, h2_10, h3_W1, h4_W, h4_11] at hseq
  refine runs_mono ?_ hseq
  clear hseq s1 s2 s3 s4 s5 s6 s7 hfin hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 h2_10 h2_W1 h2_W h2_z11 h3_11 h3_W1 h3_W h4_W h4_11 h4_z12
  have h3_le : (W + 1) * (16 * (26 * (W + 1) + 11) + 25) ≤ (W + 1) * ((W + 1) * 620) :=
    Nat.mul_le_mul_left _ (by omega)
  rcases hmp_le with hmp_m | hW0
  · have h5_le : W * (16 * mpStepSize W + 25) ≤ (W + 1) * (20 * m + 40) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsum : (W + 1) * ((W + 1) * 620) + (W + 1) * (20 * m + 40) = (W + 1) * ((W + 1) * 620 + 20 * m + 40) := by
      rw [← Nat.mul_add]; exact congrArg ((W + 1) * ·) (by omega)
    have hfin : ∀ A B C D E : Nat, A ≤ C → B ≤ D → C + D = E →
        26 * (16 * (W + 1) + 10) + 1 + (2 * 11 + 1 + (A + 4 + (2 * (16 * (W + 1) + 10) + 1 +
        (B + 4 + (6 * mpStepSize W + 2 + (6 * (26 * (W + 1) + 11) + 2)))))) ≤
        E + 620 * m + 650 := by
      clear h3_le h5_le hsum hMpm hmps; intros; omega
    exact hfin _ _ _ _ _ h3_le h5_le hsum
  · subst hW0
    have hms0 : mpStepSize 0 = 37 := by omega
    clear hMpm hmps h3_le; rw [hms0]; omega



private theorem six_euSize_eq (W : Nat) : 6 * euSize W = (W + 1) * (108 * (W + 1) + 90) + 12 := by
  have heu := euSize_closed W
  have h1 : 6 * (10 * (W + 1) + 2) = (W + 1) * 60 + 12 := by omega
  have h2 : 6 * ((W + 1) * (18 * (W + 1) + 5)) = (W + 1) * (108 * (W + 1) + 30) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 6 (W + 1), Nat.mul_assoc]; apply congrArg ((W + 1) * ·); omega
  have h3 : (W + 1) * 60 + (W + 1) * (108 * (W + 1) + 30) = (W + 1) * (108 * (W + 1) + 90) := by
    rw [← Nat.mul_add]; apply congrArg ((W + 1) * ·); omega
  rw [heu, Nat.mul_add, h1, h2]
  rw [Nat.add_right_comm ((W + 1) * 60) 12 _, h3]

private theorem cfStepCfPart_wrap_le (m A r1 r2 r3 r4 r5 r6 r7 : Nat)
    (h1 : r1 ≤ m) (h2 : r2 ≤ m) (h3 : r3 ≤ m) (h4 : r4 ≤ m) (h5 : r5 ≤ m) (h6 : r6 ≤ m) (h7 : r7 ≤ m) :
    1 * (16 * r1 + 10) + 1 + (1 * (16 * r2 + 10) + 1 + (1 * (16 * r3 + 10) + 1 +
    (1 * (16 * r4 + 10) + 1 + (1 * (16 * r5 + 10) + 1 + (1 * (16 * r6 + 10) + 1 +
    (1 * (16 * r3 + 10) + 1 + (1 * (16 * r5 + 10) + 1 + (A + 3500 * m + 2200 +
    (6 * r7 + 2 + (6 * r6 + 2 + (6 * r5 + 2 + (6 * r4 + 2 + (6 * r3 + 2 + (6 * r2 + 2 + (6 * r1 + 2))))))))))))))) ≤
    A + 3700 * m + 2350 := by omega

private theorem cfStepShPart_wrap_le (m A B r1 r2 r3 r4 r5 r6 r7 r8 : Nat)
    (h1 : r1 ≤ m) (h2 : r2 ≤ m) (h3 : r3 ≤ m) (h4 : r4 ≤ m) (h5 : r5 ≤ m) (h6 : r6 ≤ m) (h7 : r7 ≤ m) (h8 : r8 ≤ m) :
    1 * (16 * r1 + 10) + 1 + (1 * (16 * r2 + 10) + 1 + (1 * (16 * r3 + 10) + 1 +
    (1 * (16 * r4 + 10) + 1 + (1 * (16 * r5 + 10) + 1 + (1 * (16 * r6 + 10) + 1 +
    (1 * (16 * r7 + 10) + 1 + (B + 60 * m + 450 + (A + 50000 * m + 28000 +
    (6 * r8 + 2 + (6 * r7 + 2 + (6 * r6 + 2 + (6 * r5 + 2 + (6 * r4 + 2 + (6 * r3 + 2 + (6 * r2 + 2 + (6 * r1 + 2)))))))))))))))) ≤
    A + B + 50260 * m + 28600 := by
  have hs1 : r1 + r2 + r3 + r4 ≤ 4 * m := by clear h5 h6 h7 h8; omega
  have hs2 : r5 + r6 + r7 ≤ 3 * m := by clear h1 h2 h3 h4 h8; omega
  clear h1 h2 h3 h4 h5 h6 h7
  have h12 : (r1 + r2 + r3 + r4) + (r5 + r6 + r7) ≤ 7 * m := by omega
  have hmul : 22 * ((r1 + r2 + r3 + r4) + (r5 + r6 + r7)) ≤ 22 * (7 * m) := Nat.mul_le_mul_left 22 h12
  clear hs1 hs2 h12
  omega


private theorem setR50_ne {ρ : Regs 49} {a b : Fin 50} {v : Nat}
    (h : a.val ≠ b.val) : setR ρ a v b = ρ b :=
  setR_other ρ v (fun heq => h (congrArg Fin.val heq.symm))

private theorem addCfOffSH49_spec {m : Nat} {w : List OutSym} (rW1 rT rP : Fin 50)
    (hW1 : rW1.val < 12) (hT : rT.val < 12) (hP : rP.val < 12)
    (W T : Nat) (ρ : Regs 49) (pos : Nat) (hz : ZeroFrom 19 ρ)
    (hW1eq : ρ rW1 = W + 1) (hTeq : ρ rT = T)
    (hPm : ρ rP ≤ m) (hTm : T ≤ m) (hCFm : cfSize W T ≤ m) :
    Runs w (addCfOffSH49 rW1 rT rP) ρ pos (setR ρ 19 (ρ rP + csOffSH W T)) pos
      ((W + 1) * (396 * (W + 1) + 840) + 60 * m + 450) [] := by
  have heu : euSize W = 10 * (W + 1) + 2 + (W + 1) * (18 * (W + 1) + 5) := euSize_closed W
  have hcf : cfSize W T = 4 * (W + 1) + 1 + T * euSize W := rfl
  have hcs : csOffSH W T = 5 * (W + 1) + 1 + T * euSize W := by unfold csOffSH; rw [hcf]; omega
  have hTeu_le : T * euSize W ≤ m := by omega
  have s1 := addCopies_spec (w := w) rW1 20 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 18 ρ pos (hz 23 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 20 (ρ 20 + 18 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := w) (20 : Fin 50) 5 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 20 (ρ1 20 + 5) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_20 : ρ2 20 = 18 * (W + 1) + 5 := by rw [hρ2, setR_same, hρ1, setR_same, hz 20 (by decide), hW1eq]; omega
  have h2_W1 : ρ2 rW1 = W + 1 := by rw [hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega), hW1eq]
  have h2_z23 : ρ2 23 = 0 := by rw [hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 23 (by decide)
  have s3 := addCopies_spec (w := w) rW1 21 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 10 ρ2 pos h2_z23
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 21 (ρ2 21 + 10 * ρ2 rW1) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addIncs_spec (w := w) (21 : Fin 50) 2 ρ3 pos
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 21 (ρ3 21 + 2) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_21 : ρ4 21 = 10 * (W + 1) + 2 := by
    rw [hρ4, setR_same, hρ3, setR_same, h2_W1, hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide), hz 21 (by decide)]; omega
  have h4_20 : ρ4 20 = 18 * (W + 1) + 5 := by rw [hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), h2_20]
  have h4_W1 : ρ4 rW1 = W + 1 := by rw [hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), h2_W1]
  have h4_z22 : ρ4 22 = 0 := by
    rw [hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 22 (by decide)
  have h4_z23 : ρ4 23 = 0 := by rw [hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), h2_z23]
  have s5 := addMul_spec (w := w) rW1 20 21 22 23
    (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ4 pos h4_z22 h4_z23
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 21 (ρ4 21 + ρ4 rW1 * ρ4 20) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h5_21 : ρ5 21 = euSize W := by rw [hρ5, setR_same, h4_21, h4_W1, h4_20, heu]
  have h5_P : ρ5 rP = ρ rP := by
    rw [hρ5, setR50_ne (by omega), hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega)]
  have h5_W1 : ρ5 rW1 = W + 1 := by rw [hρ5, setR50_ne (by omega), h4_W1]
  have h5_T : ρ5 rT = T := by
    rw [hρ5, setR50_ne (by omega), hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega), hTeq]
  have h5_z23 : ρ5 23 = 0 := by rw [hρ5, setR50_ne (by decide), h4_z23]
  have s6 := addCopies_spec (w := w) rP 19 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ5 pos h5_z23
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 19 (ρ5 19 + 1 * ρ5 rP) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) rW1 19 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 5 ρ6 pos
    (by rw [hρ6, setR50_ne (by decide), h5_z23])
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 19 (ρ6 19 + 5 * ρ6 rW1) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 : Runs w (.inc (19 : Fin 50)) ρ7 pos (setR ρ7 19 (ρ7 19 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 19 ρ7 pos⟩
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 19 (ρ7 19 + 1) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h8_19 : ρ8 19 = ρ rP + 5 * (W + 1) + 1 := by
    have h6_W1 : ρ6 rW1 = W + 1 := by rw [hρ6, setR50_ne (by omega), h5_W1]
    have h5_19 : ρ5 19 = 0 := by
      rw [hρ5, setR50_ne (by decide), hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]
      exact hz 19 (by decide)
    rw [hρ8, setR_same, hρ7, setR_same, h6_W1, hρ6, setR_same, h5_19, h5_P]; omega
  have h8_T : ρ8 rT = T := by rw [hρ8, setR50_ne (by omega), hρ7, setR50_ne (by omega), hρ6, setR50_ne (by omega), h5_T]
  have h8_21 : ρ8 21 = euSize W := by rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), h5_21]
  have h8_z22 : ρ8 22 = 0 := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide), h4_z22]
  have h8_z23 : ρ8 23 = 0 := by rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), h5_z23]
  have s9 := addMul_spec (w := w) rT 21 19 22 23
    (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ8 pos h8_z22 h8_z23
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 19 (ρ8 19 + ρ8 rT * ρ8 21) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have h9_19 : ρ9 19 = ρ rP + csOffSH W T := by rw [hρ9, setR_same, h8_19, h8_T, h8_21, hcs]; omega
  have h9_21 : ρ9 21 = euSize W := by rw [hρ9, setR50_ne (by decide), h8_21]
  have h9_20 : ρ9 20 = 18 * (W + 1) + 5 := by
    rw [hρ9, setR50_ne (by decide), hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide), h4_20]
  have s10 := zeroReg_spec (w := w) (21 : Fin 50) (euSize W) ρ9 pos h9_21
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 21 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := zeroReg_spec (w := w) (20 : Fin 50) (18 * (W + 1) + 5) ρ10 pos (by rw [hρ10, setR50_ne (by decide), h9_20])
  have hfin : setR ρ10 20 0 = setR ρ 19 (ρ rP + csOffSH W T) := by
    funext j
    by_cases h20 : j = 20
    · subst h20; rw [setR_same, setR50_ne (by decide), hz 20 (by decide)]
    rw [setR_other _ _ h20, hρ10]
    by_cases h21 : j = 21
    · subst h21; rw [setR_same, setR50_ne (by decide), hz 21 (by decide)]
    rw [setR_other _ _ h21]
    by_cases h19 : j = 19
    · subst h19; rw [h9_19, setR_same]
    rw [setR_other _ _ h19, hρ9, setR_other _ _ h19, hρ8, setR_other _ _ h19, hρ7, setR_other _ _ h19,
        hρ6, setR_other _ _ h19, hρ5, setR_other _ _ h21, hρ4, setR_other _ _ h21, hρ3, setR_other _ _ h21,
        hρ2, setR_other _ _ h20, hρ1, setR_other _ _ h20]
  rw [hfin] at s11
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  simp only [List.nil_append] at hseq
  have h6_W1 : ρ6 rW1 = W + 1 := by rw [hρ6, setR50_ne (by omega), h5_W1]
  rw [hW1eq, h2_W1, h4_W1, h4_20, h5_P, h6_W1, h8_T, h8_21] at hseq
  refine runs_mono ?_ hseq
  clear hseq s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  have h1 : (W + 1) * (16 * (18 * (W + 1) + 5) + 25) = (W + 1) * (288 * (W + 1) + 105) := by
    apply congrArg ((W + 1) * ·); omega
  have h2 : T * (16 * euSize W + 25) ≤ 41 * m := by
    have : T * (16 * euSize W + 25) = 16 * (T * euSize W) + 25 * T := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm T 16, Nat.mul_assoc, Nat.mul_comm T 25]
    omega
  have h3 := six_euSize_eq W
  have h4 : (W + 1) * (288 * (W + 1) + 105) + (W + 1) * (108 * (W + 1) + 90) + 636 * (W + 1) ≤
      (W + 1) * (396 * (W + 1) + 840) := by
    have : 636 * (W + 1) = (W + 1) * 636 := Nat.mul_comm 636 (W + 1)
    rw [this, ← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left (W + 1) (by omega)
  rw [h1, h3]
  have hfin2 : ∀ A B C D : Nat, B ≤ 41 * m → A + C + 636 * (W + 1) ≤ D →
      18 * (16 * (W + 1) + 10) + 1 + (2 * 5 + 1 + (10 * (16 * (W + 1) + 10) + 1 + (2 * 2 + 1 +
      (A + 4 + (1 * (16 * ρ rP + 10) + 1 + (5 * (16 * (W + 1) + 10) + 1 + (1 +
      (B + 4 + (C + 12 + 2 + (6 * (18 * (W + 1) + 5) + 2)))))))))) ≤
      D + 60 * m + 450 := by
    clear h1 h2 h3 h4 hTeu_le hCFm heu hcf hcs; intros; omega
  exact hfin2 _ _ _ _ h2 h4



/-! ## 6. Gcd/divCheck size-adder specs (GWF-aligned helpers) -/

private theorem fin38_ne_of_lt {a b : Fin 38} (h : a.val < b.val) : a ≠ b :=
  Fin.ne_of_val_ne (Nat.ne_of_lt h)

private theorem setR38_ne {ρ : Regs 37} {r i : Fin 38} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne h)


private theorem addMulLin37_spec {m : Nat} {w : List OutSym}
    (rBase rCnt rDst rTmp : Fin 38)
    (hBC : rBase ≠ rCnt) (hBD : rBase ≠ rDst) (hBT : rBase ≠ rTmp)
    (hCD : rCnt ≠ rDst) (hCT : rCnt ≠ rTmp) (hDT : rDst ≠ rTmp) (c d : Nat) :
    ∀ (k pCur : Nat) (ρ : Regs 37) (pos : Nat),
      ρ rTmp = 0 → ρ rCnt = k → ρ rDst = pCur → ρ rBase ≤ m →
      Runs w (addMulLin37 rBase rCnt rDst rTmp c d) ρ pos
        (setR (setR ρ rDst (pCur + k * (c * ρ rBase + d))) rCnt 0) pos
        (k * (c * (16 * m + 10) + 2 * d + 10) + 2) []
  | 0, pCur, ρ, pos, _, hc, hd, _ => by
    have hfin : setR (setR ρ rDst (pCur + 0 * (c * ρ rBase + d))) rCnt 0 = ρ := by
      funext i
      by_cases hiC : i = rCnt
      · subst hiC; rw [setR_same, hc]
      · rw [setR_other _ _ hiC]
        by_cases hiD : i = rDst
        · subst hiD; rw [setR_same, Nat.zero_mul, Nat.add_zero, hd]
        · rw [setR_other _ _ hiD]
    rw [hfin]
    exact ⟨2, by omega, Exec.whileZ hc⟩
  | k + 1, pCur, ρ, pos, ht, hc, hd, hBm => by
    have hdec : Runs w (.dec rCnt) ρ pos (setR ρ rCnt (ρ rCnt - 1)) pos 2 [] :=
      ⟨2, Nat.le_refl _, Exec.dec rCnt ρ pos⟩
    set ρ1 := setR ρ rCnt (ρ rCnt - 1)
    have h1_B : ρ1 rBase = ρ rBase := setR_other _ _ hBC
    have h1_D : ρ1 rDst = pCur := by dsimp only [ρ1]; rw [setR_other _ _ hCD.symm, hd]
    have h1_T : ρ1 rTmp = 0 := by dsimp only [ρ1]; rw [setR_other _ _ hCT.symm, ht]
    have h1_C : ρ1 rCnt = k := by simp [ρ1, setR_same, hc]
    have hcp := addCopies_spec (w := w) rBase rDst rTmp hBD hBT hDT c ρ1 pos h1_T
    set ρ2 := setR ρ1 rDst (ρ1 rDst + c * ρ1 rBase)
    have hinc := addIncs_spec (w := w) rDst d ρ2 pos
    set ρ3 := setR ρ2 rDst (ρ2 rDst + d)
    have h3_B : ρ3 rBase = ρ rBase := by simp [ρ3, ρ2, setR_other _ _ hBD, h1_B]
    have h3_T : ρ3 rTmp = 0 := by simp [ρ3, ρ2, setR_other _ _ hDT.symm, h1_T]
    have h3_C : ρ3 rCnt = k := by simp [ρ3, ρ2, setR_other _ _ hCD, h1_C]
    have h3_D : ρ3 rDst = pCur + (c * ρ rBase + d) := by
      simp [ρ3, ρ2, setR_same, h1_D, h1_B]; omega
    have hbody := runs_seq hdec (runs_seq hcp hinc)
    simp only [List.append_nil] at hbody
    have hih := addMulLin37_spec (m := m) (w := w) rBase rCnt rDst rTmp hBC hBD hBT hCD hCT hDT c d
      k (pCur + (c * ρ rBase + d)) ρ3 pos h3_T h3_C h3_D (by rw [h3_B]; exact hBm)
    obtain ⟨cb, hcb, heb⟩ := hbody
    obtain ⟨cr, hcr, her⟩ := hih
    have hfin : setR (setR ρ3 rDst (pCur + (c * ρ rBase + d) + k * (c * ρ3 rBase + d))) rCnt 0 =
        setR (setR ρ rDst (pCur + (k + 1) * (c * ρ rBase + d))) rCnt 0 := by
      funext i
      by_cases hiC : i = rCnt
      · subst hiC; simp [setR_same]
      · rw [setR_other _ _ hiC, setR_other _ _ hiC]
        by_cases hiD : i = rDst
        · subst hiD; rw [setR_same, setR_same, h3_B, Nat.add_mul, Nat.one_mul]; omega
        · simp [ρ3, ρ2, ρ1, setR_other _ _ hiD, setR_other _ _ hiC]
    rw [hfin] at her
    rw [h1_B] at hcb
    have hmul : c * (16 * ρ rBase + 10) ≤ c * (16 * m + 10) :=
      Nat.mul_le_mul_left c (by omega)
    have htot : (k + 1) * (c * (16 * m + 10) + 2 * d + 10) + 2 =
        k * (c * (16 * m + 10) + 2 * d + 10) + 2 + (c * (16 * m + 10) + 2 * d + 10) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact ⟨cb + cr + 4, by omega, Exec.whileS (by omega : ρ rCnt ≠ 0) heb her⟩

/-- Step A of `addGcdSize`: compute `euSize W` into register `12`, preserving `< 12` and `ZeroFrom 13`. -/

private theorem setEuSize12_spec {m : Nat} {w : List OutSym}
    (rW1 : Fin 38) (hW1 : rW1.val < 10) (W : Nat) (ρ : Regs 37) (pos : Nat)
    (hz : ZeroFrom 12 ρ) (hW1eq : ρ rW1 = W + 1) (hWm : W + 1 ≤ m) :
    Runs w (setEuSize12 rW1) ρ pos (setR ρ 12 (euSize W)) pos
      ((W + 1) * (290 * m + 200) + 180 * m + 130) [] := by
  have heu := euSize_closed W
  have s1 := addCopies_spec (w := w) rW1 12 15 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide)
    10 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 12 (ρ 12 + 10 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := w) (12 : Fin 38) 2 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 12 (ρ1 12 + 2) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_W1 : ρ2 rW1 = W + 1 := by rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega), hW1eq]
  have h2_15 : ρ2 15 = 0 := by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 15 (by decide)
  have s3 := addCopies_spec (w := w) rW1 13 15 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide)
    1 ρ2 pos h2_15
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 13 (ρ2 13 + 1 * ρ2 rW1) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_W1 : ρ3 rW1 = W + 1 := by rw [hρ3, setR38_ne (by omega), h2_W1]
  have h3_12 : ρ3 12 = 10 * (W + 1) + 2 := by
    rw [hρ3, setR38_ne (by decide), hρ2, setR_same, hρ1, setR_same, hz 12 (by decide), hW1eq]; omega
  have h3_13 : ρ3 13 = W + 1 := by
    rw [hρ3, setR_same, h2_W1, hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 13 (by decide)]; omega
  have h3_15 : ρ3 15 = 0 := by rw [hρ3, setR38_ne (by decide), h2_15]
  have s4 := addMulLin37_spec (m := m) (w := w) rW1 13 12 15
    (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega))
    (by decide) (by decide) (by decide) 18 5 (W + 1) (10 * (W + 1) + 2) ρ3 pos h3_15 h3_13 h3_12 (by rw [h3_W1]; exact hWm)
  have hfin : setR (setR ρ3 12 (10 * (W + 1) + 2 + (W + 1) * (18 * ρ3 rW1 + 5))) 13 0 =
      setR ρ 12 (euSize W) := by
    funext i
    by_cases hi13 : i = 13
    · subst hi13; rw [setR_same, setR38_ne (by decide), hz 13 (by decide)]
    · rw [setR_other _ _ hi13]
      by_cases hi12 : i = 12
      · subst hi12; rw [setR_same, setR_same, h3_W1, heu]
      · rw [setR_other _ _ hi12, setR_other _ _ hi12, hρ3, setR_other _ _ hi13,
            hρ2, setR_other _ _ hi12, hρ1, setR_other _ _ hi12]
  rw [hfin] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.append_nil] at hseq
  refine runs_mono ?_ hseq
  rw [hW1eq, h2_W1]
  clear s1 s2 s3 s4 hseq hfin hρ1 hρ2 hρ3
  have hstep : ∀ A B : Nat, A ≤ B →
      10 * (16 * (W + 1) + 10) + 1 + (2 * 2 + 1 + (1 * (16 * (W + 1) + 10) + 1 + (A + 2))) ≤
      B + 180 * m + 130 := by intros; omega
  have hmul : (W + 1) * (18 * (16 * m + 10) + 2 * 5 + 10) ≤ (W + 1) * (290 * m + 200) :=
    Nat.mul_le_mul_left (W + 1) (by rw [Nat.mul_add, ← Nat.mul_assoc]; omega)
  exact hstep _ _ hmul

/-- Add `gcdSize W` to `rDst` (`rDst.val < 12`), given `ρ rW1 = W + 1` (`rW1.val < 10`),
    using `12, 13, 15` as scratch and preserving `ZeroFrom 12` and all other regs `< 12`. -/

private theorem addGcdSize_spec {m : Nat} {w : List OutSym}
    (rW1 rDst : Fin 38) (hW1 : rW1.val < 10) (hDst : rDst.val < 12) (hWD : rW1 ≠ rDst)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hW1eq : ρ rW1 = W + 1) (hEuM : euSize W ≤ m) :
    Runs w (addGcdSize rW1 rDst) ρ pos (setR ρ rDst (ρ rDst + gcdSize W)) pos
      ((W + 1) * (350 * m + 250) + 290 * m + 220) [] := by
  have heu := euSize_closed W
  have hWm : W + 1 ≤ m := by omega
  have s1 := addCopies_spec (w := w) rW1 rDst 15 hWD (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega))
    4 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ rDst (ρ rDst + 4 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 : Runs w (.inc rDst) ρ1 pos (setR ρ1 rDst (ρ1 rDst + 1)) pos 1 [] :=
    ⟨1, Nat.le_refl _, Exec.inc rDst ρ1 pos⟩
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 rDst (ρ1 rDst + 1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_W1 : ρ2 rW1 = W + 1 := by rw [hρ2, setR_other _ _ hWD, hρ1, setR_other _ _ hWD, hW1eq]
  have h2_z : ZeroFrom 12 ρ2 := fun i hi => by
    rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hz i hi
  have s3 := setEuSize12_spec (m := m) (w := w) rW1 hW1 W ρ2 pos h2_z h2_W1 hWm
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 12 (euSize W) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_W1 : ρ3 rW1 = W + 1 := by rw [hρ3, setR38_ne (by omega), h2_W1]
  have h3_15 : ρ3 15 = 0 := by rw [hρ3, setR38_ne (by decide)]; exact h2_z 15 (by decide)
  have s4 := addCopies_spec (w := w) rW1 13 15 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide)
    2 ρ3 pos h3_15
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 13 (ρ3 13 + 2 * ρ3 rW1) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_12 : ρ4 12 = euSize W := by rw [hρ4, setR38_ne (by decide), hρ3, setR_same]
  have h4_13 : ρ4 13 = 2 * (W + 1) := by
    rw [hρ4, setR_same, h3_W1, hρ3, setR38_ne (by decide), h2_z 13 (by decide)]; omega
  have h4_15 : ρ4 15 = 0 := by rw [hρ4, setR38_ne (by decide), h3_15]
  have h4_Dst : ρ4 rDst = ρ rDst + 4 * (W + 1) + 1 := by
    rw [hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega), hρ2, setR_same, hρ1, setR_same, hW1eq]
  have s5 := addMulLin37_spec (m := m) (w := w) 12 13 rDst 15
    (by decide) (fin38_ne_of_lt (by omega)).symm (by decide)
    (fin38_ne_of_lt (by omega)).symm (by decide) (fin38_ne_of_lt (by omega))
    1 0 (2 * (W + 1)) (ρ rDst + 4 * (W + 1) + 1) ρ4 pos h4_15 h4_13 h4_Dst (by rw [h4_12]; exact hEuM)
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR (setR ρ4 rDst (ρ rDst + 4 * (W + 1) + 1 + 2 * (W + 1) * (1 * ρ4 12 + 0))) 13 0 := ⟨_, rfl⟩
  rw [← hρ5] at s5
  have h5_12 : ρ5 12 = euSize W := by rw [hρ5, setR38_ne (by decide), setR38_ne (by omega), h4_12]
  have s6 := zeroReg_spec (w := w) (12 : Fin 38) (euSize W) ρ5 pos h5_12
  have hfin : setR ρ5 12 0 = setR ρ rDst (ρ rDst + gcdSize W) := by
    funext i
    by_cases hi12 : i = 12
    · subst hi12; rw [setR_same, setR38_ne (by omega), hz 12 (by decide)]
    · rw [setR_other _ _ hi12]
      by_cases hi13 : i = 13
      · subst hi13; rw [hρ5, setR_same, setR38_ne (by omega), hz 13 (by decide)]
      · rw [hρ5, setR_other _ _ hi13]
        by_cases hiD : i = rDst
        · subst hiD; rw [setR_same, setR_same, h4_12, gcdSize_closed]; simp only [Nat.one_mul, Nat.add_zero]; omega
        · rw [setR_other _ _ hiD, setR_other _ _ hiD, hρ4, setR_other _ _ hi13,
              hρ3, setR_other _ _ hi12, hρ2, setR_other _ _ hiD, hρ1, setR_other _ _ hiD]
  rw [hfin] at s6
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  simp only [List.append_nil] at hseq
  refine runs_mono ?_ hseq
  rw [hW1eq, h3_W1]
  clear s1 s2 s3 s4 s5 s6 hseq hfin hρ1 hρ2 hρ3 hρ4 hρ5
  have hstep : ∀ A B C D : Nat, B ≤ C → A + C ≤ D →
      4 * (16 * (W + 1) + 10) + 1 + (1 + (A + 180 * m + 130 + (2 * (16 * (W + 1) + 10) + 1 +
      (B + 2 + (6 * euSize W + 2))))) ≤ D + 290 * m + 220 := by intros; omega
  have hmul2 : 2 * (W + 1) * (1 * (16 * m + 10) + 2 * 0 + 10) ≤ (W + 1) * (40 * m + 40) := by
    rw [show 2 * (W + 1) * (1 * (16 * m + 10) + 2 * 0 + 10) = (W + 1) * (2 * (16 * m + 20)) by
      rw [Nat.mul_comm 2 (W + 1), Nat.mul_assoc]; apply congrArg ((W + 1) * ·); omega]
    exact Nat.mul_le_mul_left (W + 1) (by rw [Nat.mul_add, ← Nat.mul_assoc]; omega)
  have hadd : (W + 1) * (290 * m + 200) + (W + 1) * (40 * m + 40) ≤ (W + 1) * (350 * m + 250) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (W + 1) (by omega)
  exact hstep _ _ _ _ hmul2 hadd

/-- Add `divCheckSize W` to `rDst` (`rDst.val < 12`), given `ρ rW1 = W + 1` (`rW1.val < 10`),
    using `13, 15` as scratch and preserving `ZeroFrom 12` and all other regs `< 12`. -/

private theorem addDivCheckSize_spec {m : Nat} {w : List OutSym}
    (rW1 rDst : Fin 38) (hW1 : rW1.val < 10) (hDst : rDst.val < 12) (hWD : rW1 ≠ rDst)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hW1eq : ρ rW1 = W + 1) (hWm : W + 1 ≤ m) :
    Runs w (addDivCheckSize rW1 rDst) ρ pos (setR ρ rDst (ρ rDst + divCheckSize W)) pos
      ((W + 1) * (90 * m + 70) + 240 * m + 200) [] := by
  have s1 := addCopies_spec (w := w) rW1 rDst 15 hWD (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega))
    13 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ rDst (ρ rDst + 13 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := w) rDst 11 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 rDst (ρ1 rDst + 11) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_W1 : ρ2 rW1 = W + 1 := by rw [hρ2, setR_other _ _ hWD, hρ1, setR_other _ _ hWD, hW1eq]
  have h2_15 : ρ2 15 = 0 := by rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hz 15 (by decide)
  have s3 := addCopies_spec (w := w) rW1 13 15 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide)
    1 ρ2 pos h2_15
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 13 (ρ2 13 + 1 * ρ2 rW1) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_W1 : ρ3 rW1 = W + 1 := by rw [hρ3, setR38_ne (by omega), h2_W1]
  have h3_13 : ρ3 13 = W + 1 := by
    rw [hρ3, setR_same, h2_W1, hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega), hz 13 (by decide)]; omega
  have h3_15 : ρ3 15 = 0 := by rw [hρ3, setR38_ne (by decide), h2_15]
  have h3_Dst : ρ3 rDst = ρ rDst + 13 * (W + 1) + 11 := by
    rw [hρ3, setR38_ne (by omega), hρ2, setR_same, hρ1, setR_same, hW1eq]
  have s4 := addMulLin37_spec (m := m) (w := w) rW1 13 rDst 15
    (fin38_ne_of_lt (by omega)) hWD (fin38_ne_of_lt (by omega))
    (fin38_ne_of_lt (by omega)).symm (by decide) (fin38_ne_of_lt (by omega))
    5 1 (W + 1) (ρ rDst + 13 * (W + 1) + 11) ρ3 pos h3_15 h3_13 h3_Dst (by rw [h3_W1]; exact hWm)
  have hfin : setR (setR ρ3 rDst (ρ rDst + 13 * (W + 1) + 11 + (W + 1) * (5 * ρ3 rW1 + 1))) 13 0 =
      setR ρ rDst (ρ rDst + divCheckSize W) := by
    funext i
    by_cases hi13 : i = 13
    · subst hi13; rw [setR_same, setR38_ne (by omega), hz 13 (by decide)]
    · rw [setR_other _ _ hi13]
      by_cases hiD : i = rDst
      · subst hiD; rw [setR_same, setR_same, h3_W1, divCheckSize_closed]; omega
      · rw [setR_other _ _ hiD, setR_other _ _ hiD, hρ3, setR_other _ _ hi13,
            hρ2, setR_other _ _ hiD, hρ1, setR_other _ _ hiD]
  rw [hfin] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.append_nil] at hseq
  refine runs_mono ?_ hseq
  rw [hW1eq, h2_W1]
  clear s1 s2 s3 s4 hseq hfin hρ1 hρ2 hρ3
  have hstep : ∀ A B : Nat, A ≤ B →
      13 * (16 * (W + 1) + 10) + 1 + (2 * 11 + 1 + (1 * (16 * (W + 1) + 10) + 1 + (A + 2))) ≤
      B + 240 * m + 200 := by intros; omega
  have hmul : (W + 1) * (5 * (16 * m + 10) + 2 * 1 + 10) ≤ (W + 1) * (90 * m + 70) :=
    Nat.mul_le_mul_left (W + 1) (by rw [Nat.mul_add, ← Nat.mul_assoc]; omega)
  exact hstep _ _ hmul



/-- Add `shorHalfSize W` into `rDst` (`< 10`) given `ρ rW = W`, `ρ rW1 = W + 1`,
    and `ZeroFrom 10 ρ`. Cost is the exact sum of the five sub-specs. -/
private theorem addShorHalfSize37_spec {m : Nat} {w : List OutSym} (rW rW1 rDst : Fin 38)
    (hW : rW.val < 10) (hW1 : rW1.val < 10) (hDst : rDst.val < 10)
    (hWD : rW ≠ rDst) (hW1D : rW1 ≠ rDst)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hWeq : ρ rW = W) (hW1eq : ρ rW1 = W + 1)
    (hSHm : shorHalfSize W ≤ m) :
    Runs w (addShorHalfSize37 rW rW1 rDst) ρ pos (setR ρ rDst (ρ rDst + shorHalfSize W)) pos
      (9 * (16 * (W + 1) + 10) + 1 + (2 * 2 + 1 +
        ((W + 1) * ((W + 1) * 620 + 20 * m + 40) + 620 * m + 650 +
          ((W + 1) * (350 * m + 250) + 290 * m + 220 +
            ((W + 1) * (90 * m + 70) + 240 * m + 200))))) [] := by
  have hshs : shorHalfSize W = 2 * (W + 1) + mpSize W W + dec1Size W + gcdWitnessSize W := rfl
  have hd1 := dec1Size_closed W
  have hgws : gcdWitnessSize W = (W + 1) + gcdSize W + divCheckSize W := rfl
  have hgs : gcdSize W = 4 * (W + 1) + 1 + 2 * (W + 1) * euSize W := rfl
  have hSHm' : 2 * (W + 1) + mpSize W W + dec1Size W + gcdWitnessSize W ≤ m := by
    rwa [← hshs]
  have hMpm : mpSize W W ≤ m := by
    have : mpSize W W ≤ 2 * (W + 1) + mpSize W W + dec1Size W + gcdWitnessSize W := by omega
    exact Nat.le_trans this hSHm'
  have hW1m : W + 1 ≤ m := by
    have : W + 1 ≤ 2 * (W + 1) + mpSize W W + dec1Size W + gcdWitnessSize W := by omega
    exact Nat.le_trans this hSHm'
  have hEuM : euSize W ≤ m := by
    have h1 : euSize W ≤ 2 * (W + 1) * euSize W := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : 2 * (W + 1) * euSize W ≤ gcdSize W := by rw [hgs]; omega
    have h3 : gcdSize W ≤ gcdWitnessSize W := by rw [hgws]; omega
    have h4 : gcdWitnessSize W ≤ 2 * (W + 1) + mpSize W W + dec1Size W + gcdWitnessSize W := by omega
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 hSHm')))
  have s1 := addCopies_spec (w := w) rW1 rDst 15 hW1D (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    9 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ rDst (ρ rDst + 9 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := w) rDst 2 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 rDst (ρ1 rDst + 2) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_W : ρ2 rW = W := by rw [hρ2, setR_other _ _ hWD, hρ1, setR_other _ _ hWD, hWeq]
  have h2_W1 : ρ2 rW1 = W + 1 := by rw [hρ2, setR_other _ _ hW1D, hρ1, setR_other _ _ hW1D, hW1eq]
  have h2_z10 : ZeroFrom 10 ρ2 := fun i hi => by
    rw [hρ2, setR_ne (by show rDst.val ≠ i.val; omega), hρ1, setR_ne (by show rDst.val ≠ i.val; omega)]
    exact hz i hi
  have s3 := addMpSize37_spec (m := m) (w := w) rW rW1 rDst hW hW1 hDst hWD hW1D W ρ2 pos h2_z10 h2_W h2_W1 hMpm
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 rDst (ρ2 rDst + mpSize W W) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_W1 : ρ3 rW1 = W + 1 := by rw [hρ3, setR_other _ _ hW1D, h2_W1]
  have h3_z12 : ZeroFrom 12 ρ3 := fun i hi => by
    rw [hρ3, setR_ne (by show rDst.val ≠ i.val; omega)]
    exact h2_z10 i (by omega)
  have s4 := addGcdSize_spec (m := m) (w := w) rW1 rDst (by omega) (by omega) hW1D W ρ3 pos h3_z12 h3_W1 hEuM
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 rDst (ρ3 rDst + gcdSize W) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_W1 : ρ4 rW1 = W + 1 := by rw [hρ4, setR_other _ _ hW1D, h3_W1]
  have h4_z12 : ZeroFrom 12 ρ4 := fun i hi => by
    rw [hρ4, setR_ne (by show rDst.val ≠ i.val; omega)]
    exact h3_z12 i hi
  have s5 := addDivCheckSize_spec (m := m) (w := w) rW1 rDst (by omega) (by omega) hW1D W ρ4 pos h4_z12 h4_W1 hW1m
  have hfin : setR ρ4 rDst (ρ4 rDst + divCheckSize W) = setR ρ rDst (ρ rDst + shorHalfSize W) := by
    funext i; by_cases hi : i = rDst
    · subst hi; rw [setR_same, setR_same, hρ4, setR_same, hρ3, setR_same, hρ2, setR_same, hρ1, setR_same,
        hW1eq, hshs, hd1, hgws]
      omega
    · rw [setR_other _ _ hi, setR_other _ _ hi, hρ4, setR_other _ _ hi, hρ3, setR_other _ _ hi,
          hρ2, setR_other _ _ hi, hρ1, setR_other _ _ hi]
  rw [hfin] at s5
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.append_nil] at hseq
  rw [hW1eq] at hseq
  exact hseq



/-- Add `evenOrGcdSize W` into `rDst` (`< 12`) given `ρ rW1 = W + 1` and `ZeroFrom 12 ρ`.
    Cost is the exact sum of the four sub-specs (copies9 + incs10 + gcd + divCheck). -/
private theorem addEvenOrGcdSize37_spec {m : Nat} {w : List OutSym}
    (rW1 rDst : Fin 38) (hW1 : rW1.val < 10) (hDst : rDst.val < 12) (hWD : rW1 ≠ rDst)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hW1eq : ρ rW1 = W + 1) (hEuM : euSize W ≤ m) (hW1m : W + 1 ≤ m) :
    Runs w (addEvenOrGcdSize37 rW1 rDst) ρ pos (setR ρ rDst (ρ rDst + evenOrGcdSize W)) pos
      (9 * (16 * (W + 1) + 10) + 1 + (2 * 10 + 1 +
        ((W + 1) * (350 * m + 250) + 290 * m + 220 +
          ((W + 1) * (90 * m + 70) + 240 * m + 200)))) [] := by
  have heog : evenOrGcdSize W = eogOffGcd W + gcdWitnessSize W := rfl
  have hoff := eogOffGcd_closed W
  have hgws : gcdWitnessSize W = (W + 1) + gcdSize W + divCheckSize W := rfl
  have s1 := addCopies_spec (w := w) rW1 rDst 15 hWD (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega))
    9 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ rDst (ρ rDst + 9 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := w) rDst 10 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 rDst (ρ1 rDst + 10) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_W1 : ρ2 rW1 = W + 1 := by rw [hρ2, setR_other _ _ hWD, hρ1, setR_other _ _ hWD, hW1eq]
  have h2_z12 : ZeroFrom 12 ρ2 := fun i hi => by
    rw [hρ2, setR38_ne (by show i.val ≠ rDst.val; omega), hρ1, setR38_ne (by show i.val ≠ rDst.val; omega)]
    exact hz i hi
  have s3 := addGcdSize_spec (m := m) (w := w) rW1 rDst hW1 (by omega) hWD W ρ2 pos h2_z12 h2_W1 hEuM
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 rDst (ρ2 rDst + gcdSize W) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_W1 : ρ3 rW1 = W + 1 := by rw [hρ3, setR_other _ _ hWD, h2_W1]
  have h3_z12 : ZeroFrom 12 ρ3 := fun i hi => by
    rw [hρ3, setR38_ne (by show i.val ≠ rDst.val; omega)]
    exact h2_z12 i hi
  have s4 := addDivCheckSize_spec (m := m) (w := w) rW1 rDst (by omega) (by omega) hWD W ρ3 pos h3_z12 h3_W1 hW1m
  have hfin : setR ρ3 rDst (ρ3 rDst + divCheckSize W) = setR ρ rDst (ρ rDst + evenOrGcdSize W) := by
    funext i; by_cases hi : i = rDst
    · subst hi; rw [setR_same, setR_same, hρ3, setR_same, hρ2, setR_same, hρ1, setR_same,
        hW1eq, heog, hoff, hgws]
      omega
    · rw [setR_other _ _ hi, setR_other _ _ hi, hρ3, setR_other _ _ hi, hρ2, setR_other _ _ hi,
          hρ1, setR_other _ _ hi]
  rw [hfin] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.append_nil] at hseq
  rw [hW1eq] at hseq
  exact hseq




/-- Add `nrSize W (W - 1)` into `rDst` given `1 ≤ W`, `ρ rW1 = W`, and `ZeroFrom 10 ρ`.
    Cost is the exact five-subspec sum. -/
private theorem addNrSizeSelf37_spec {w : List OutSym}
    (rW1 rDst : Fin 38) (hW1 : rW1.val < 10) (hDst : rDst.val < 10) (hWD : rW1 ≠ rDst)
    (W : Nat) (hWpos : 1 ≤ W) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hW1eq : ρ rW1 = W) :
    Runs w (addNrSizeSelf37 rW1 rDst) ρ pos (setR ρ rDst (ρ rDst + nrSize W (W - 1))) pos
      (5 * (16 * W + 10) + 1 + (W * (16 * (5 * W) + 25) + 4 +
        (15 * (16 * W + 10) + 1 + (2 * 3 + 1 + (6 * (5 * W) + 2))))) [] := by
  have hpred : W - 1 + 1 = W := Nat.sub_add_cancel hWpos
  have hnr : nrSize W (W - 1) = W * (5 * W) + 15 * W + 3 := by
    have h := nrSize_closed W (W - 1)
    rw [h, hpred]
    have e1 : W * (W + 2) = W * W + W * 2 := Nat.mul_add _ _ _
    have e2 : W * (4 * W + 7) = W * (4 * W) + W * 7 := Nat.mul_add _ _ _
    have e3 : W * (4 * W) = 4 * (W * W) := by
      rw [← Nat.mul_assoc, Nat.mul_comm W 4, Nat.mul_assoc]
    have e4 : W * 2 = 2 * W := Nat.mul_comm _ _
    have e5 : W * 7 = 7 * W := Nat.mul_comm _ _
    have e6 : W * (5 * W) = 5 * (W * W) := by
      rw [← Nat.mul_assoc, Nat.mul_comm W 5, Nat.mul_assoc]
    rw [e1, e2, e3, e4, e5, e6]
    omega
  have s1 := addCopies_spec (w := w) rW1 10 15 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide)
    5 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 10 (ρ 10 + 5 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_10 : ρ1 10 = 5 * W := by rw [hρ1, setR_same, hz 10 (by decide), hW1eq]; omega
  have h1_W1 : ρ1 rW1 = W := by
    rw [hρ1, setR_ne (by show (10 : Fin 38).val ≠ rW1.val; omega), hW1eq]
  have h1_D : ρ1 rDst = ρ rDst := by
    rw [hρ1, setR_ne (by show (10 : Fin 38).val ≠ rDst.val; omega)]
  have h1_14 : ρ1 14 = 0 := by rw [hρ1, setR_ne (by decide)]; exact hz 14 (by decide)
  have h1_15 : ρ1 15 = 0 := by rw [hρ1, setR_ne (by decide)]; exact hz 15 (by decide)
  have s2 := addMul_spec (w := w) rW1 10 rDst 14 15
    (fin_ne_of_lt (by omega)) hWD (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (fin_ne_of_lt (by show rDst.val < (10 : Fin 38).val; omega)).symm
    (by decide) (by decide)
    (fin_ne_of_lt (by show rDst.val < (14 : Fin 38).val; omega))
    (fin_ne_of_lt (by show rDst.val < (15 : Fin 38).val; omega))
    (by decide)
    ρ1 pos h1_14 h1_15
  rw [h1_W1, h1_10] at s2
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 rDst (ρ1 rDst + W * (5 * W)) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_W1 : ρ2 rW1 = W := by rw [hρ2, setR_other _ _ hWD, h1_W1]
  have h2_10 : ρ2 10 = 5 * W := by
    rw [hρ2, setR_ne (by show rDst.val ≠ (10 : Fin 38).val; omega), h1_10]
  have h2_15 : ρ2 15 = 0 := by
    rw [hρ2, setR_ne (by show rDst.val ≠ (15 : Fin 38).val; omega), h1_15]
  have s3 := addCopies_spec (w := w) rW1 rDst 15 hWD (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    15 ρ2 pos h2_15
  rw [h2_W1] at s3
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 rDst (ρ2 rDst + 15 * W) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_10 : ρ3 10 = 5 * W := by
    rw [hρ3, setR_ne (by show rDst.val ≠ (10 : Fin 38).val; omega), h2_10]
  have s4 := addIncs_spec (w := w) rDst 3 ρ3 pos
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 rDst (ρ3 rDst + 3) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_10 : ρ4 10 = 5 * W := by
    rw [hρ4, setR_ne (by show rDst.val ≠ (10 : Fin 38).val; omega), h3_10]
  have s5 := zeroReg_spec (w := w) (10 : Fin 38) (5 * W) ρ4 pos h4_10
  have hfin : setR ρ4 10 0 = setR ρ rDst (ρ rDst + nrSize W (W - 1)) := by
    funext i; by_cases hi10 : i = 10
    · subst hi10
      rw [setR_same, setR_ne (by show rDst.val ≠ (10 : Fin 38).val; omega), hz 10 (by decide)]
    · rw [setR_other _ _ hi10]
      by_cases hiD : i = rDst
      · subst hiD
        rw [setR_same, hρ4, setR_same, hρ3, setR_same, hρ2, setR_same, h1_D, hnr]
        omega
      · rw [setR_other _ _ hiD, hρ4, setR_other _ _ hiD, hρ3, setR_other _ _ hiD,
            hρ2, setR_other _ _ hiD, hρ1, setR_other _ _ hi10]
  rw [hfin] at s5
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.append_nil] at hseq
  rw [hW1eq] at hseq
  exact hseq



/-- Add `ppSweepSize W` into `rDst` given `ρ rW1 = W + 1` and `ZeroFrom 10 ρ`.
    Cost is the exact five-subspec sum (copies3 + 2*dec + nrSizeSelf + divCheck). -/
private theorem addPpSweepSize37_spec {m : Nat} {w : List OutSym}
    (rW1 rDst : Fin 38) (hW1 : rW1.val < 10) (hDst : rDst.val < 10) (hWD : rW1 ≠ rDst)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hW1eq : ρ rW1 = W + 1) (hWm : W + 1 ≤ m) :
    Runs w (addPpSweepSize37 rW1 rDst) ρ pos (setR ρ rDst (ρ rDst + ppSweepSize W)) pos
      (3 * (16 * (W + 1) + 10) + 1 + (2 + (2 + (
        5 * (16 * (W + 1) + 10) + 1 + ((W + 1) * (16 * (5 * (W + 1)) + 25) + 4 +
          (15 * (16 * (W + 1) + 10) + 1 + (2 * 3 + 1 + (6 * (5 * (W + 1)) + 2)))) +
        ((W + 1) * (90 * m + 70) + 240 * m + 200))))) [] := by
  have hpp : ppSweepSize W =
      3 * (W + 1) - 2 + nrSize (W + 1) W + divCheckSize W := by
    unfold ppSweepSize ppStepSize
    have : 2 * W + (W + 1) = 3 * (W + 1) - 2 := by omega
    omega
  have s1 := addCopies_spec (w := w) rW1 rDst 15 hWD (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    3 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ rDst (ρ rDst + 3 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  rw [hW1eq] at s1
  have s2 : Runs w (.dec rDst) ρ1 pos (setR ρ1 rDst (ρ1 rDst - 1)) pos 2 [] :=
    ⟨2, Nat.le_refl _, Exec.dec rDst ρ1 pos⟩
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 rDst (ρ1 rDst - 1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 : Runs w (.dec rDst) ρ2 pos (setR ρ2 rDst (ρ2 rDst - 1)) pos 2 [] :=
    ⟨2, Nat.le_refl _, Exec.dec rDst ρ2 pos⟩
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 rDst (ρ2 rDst - 1) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_W1 : ρ3 rW1 = W + 1 := by
    rw [hρ3, setR_other _ _ hWD, hρ2, setR_other _ _ hWD, hρ1, setR_other _ _ hWD, hW1eq]
  have h3_D : ρ3 rDst = ρ rDst + 3 * (W + 1) - 1 - 1 := by
    rw [hρ3, setR_same, hρ2, setR_same, hρ1, setR_same, hW1eq]
  have h3_z10 : ZeroFrom 10 ρ3 := fun i hi => by
    rw [hρ3, setR38_ne (by show i.val ≠ rDst.val; omega), hρ2, setR38_ne (by show i.val ≠ rDst.val; omega),
        hρ1, setR38_ne (by show i.val ≠ rDst.val; omega)]
    exact hz i hi
  have s4 := addNrSizeSelf37_spec (w := w) rW1 rDst hW1 hDst hWD (W + 1)
    (Nat.succ_le_succ (Nat.zero_le _)) ρ3 pos h3_z10 h3_W1
  have hnrW : nrSize (W + 1) ((W + 1) - 1) = nrSize (W + 1) W := by
    rw [Nat.add_sub_cancel]
  rw [hnrW] at s4
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 rDst (ρ3 rDst + nrSize (W + 1) W) := ⟨_, rfl⟩
  rw [← hρ4] at s4
  have h4_W1 : ρ4 rW1 = W + 1 := by rw [hρ4, setR_other _ _ hWD, h3_W1]
  have h4_z12 : ZeroFrom 12 ρ4 := fun i hi => by
    rw [hρ4, setR38_ne (by show i.val ≠ rDst.val; omega)]
    exact h3_z10 i (by omega)
  have s5 := addDivCheckSize_spec (m := m) (w := w) rW1 rDst hW1 (by omega) hWD W ρ4 pos h4_z12 h4_W1 hWm
  have hsub : ρ rDst + 3 * (W + 1) - 1 - 1 + nrSize (W + 1) W + divCheckSize W =
      ρ rDst + ppSweepSize W := by
    rw [hpp]
    have hge : 2 ≤ ρ rDst + 3 * (W + 1) := by omega
    omega
  have hfin : setR ρ4 rDst (ρ4 rDst + divCheckSize W) = setR ρ rDst (ρ rDst + ppSweepSize W) := by
    funext i; by_cases hi : i = rDst
    · subst hi
      rw [setR_same, setR_same, hρ4, setR_same, h3_D, hsub]
    · rw [setR_other _ _ hi, setR_other _ _ hi, hρ4, setR_other _ _ hi, hρ3, setR_other _ _ hi,
          hρ2, setR_other _ _ hi, hρ1, setR_other _ _ hi]
  rw [hfin] at s5
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.append_nil] at hseq
  exact hseq


end PvsBQP.Stage4.RMEmitPostProcUnified
