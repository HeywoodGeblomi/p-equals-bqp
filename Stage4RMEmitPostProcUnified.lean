-- Verified partial slice: unified family + emitPPUHdr + setupPPURegs_spec.
-- Next residual: size-adder specs / emitPPUHdr_spec + PUniformQuantum proof.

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

end PvsBQP.Stage4.RMEmitPostProcUnified
