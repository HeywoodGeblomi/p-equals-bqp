-- Verified full slice: emitShorPostProcUnifiedAt_spec + shorPostProcUnifiedFamily_pUniform.

/-
  Stage4RMEmitPostProcUnified.lean — Stage 4: Tiered RM Emitters for
  `shorPostProcUnifiedG` (`evenOrGcdWitnessG` ⊕ `primePowerWitnessG` ⊕ `cfSweepWitnessG`)

  Full verified composition: lifts `emitEvenOrGcdWitnessAt` / `RevAt`,
  `emitPrimePowerWitnessAt85` / `RevAt85`, and `emitCfSweepWitnessAt` / `RevAt`
  (via `Stage4RMEmitSweepCore`), proving `emitShorPostProcUnifiedAt_spec` and
  `shorPostProcUnifiedFamily_pUniform`.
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

/-- Lift a `Stmt 61` emitter into `Stmt 85`. -/
private def call61On85 (s : Stmt 61) : Stmt 85 :=
  liftStmt (by decide : 61 ≤ 85) s

/-! ## 1. Stmt 61 emitters: `shorPostProcUnifiedG`

Clean Tier-0 register layout (`0..9`, `ZeroFrom 10`), matching `setupPPURegs` + `emitPPUHdr`:
  0 = Nb, 1 = Kb, 2 = Ab, 3 = Cb, 4 = Qb, 5 = out,
  6 = w, 7 = W1 = w+1, 8 = T, 9 = p (flag base: f1 = p+0, f2 = p+1, f3 = p+2, work = p+3).

Each component preserves `0..9` and `ZeroFrom 10`:
- `ppuEvenOrGcd61` shifts `emitEvenOrGcdWitnessAt` (`Stmt 37`, args `< 8`, `ZeroFrom 8`) by `+12`
  into `12..49` via `shiftStmt 12` + `call49On61`.
- `ppuPrimePower61` places `f2 = p+1` in reg `10` and `work = p+3` in reg `11` (`< 12`), then
  calls `call49On61 (emitPrimePowerWitnessAt 0 1 10 6 11)`.
- `ppuCfSweep61` temporarily shifts reg `9` to `f3 = p+2` and sets reg `10 := work = p+3`
  (all args `< 11`, `ZeroFrom 11`), calls `emitCfSweepWitnessAt 0 1 2 3 4 9 6 7 8 10`, and restores.
- `ppuMid61` calls `emitXOff 5 0` and `emitIsZeroAt 9 5 10 11` (`10 := 3`, `11 := p+3`, all `< 14`). -/

/-- Lifted `emitEvenOrGcdWitnessAt` writing flag `f1 = p + 0` with scratch `work = p + 3`.
    Preserves `0..9` and `ZeroFrom 10`. -/
private def ppuEvenOrGcd61 : Stmt 61 :=
  .seq (addCopies 0 12 25 1)
  (.seq (addCopies 1 13 25 1)
  (.seq (addCopies 2 14 25 1)
  (.seq (addCopies 9 15 25 1)
  (.seq (addCopies 6 16 25 1)
  (.seq (addCopies 7 17 25 1)
  (.seq (addCopies 9 18 25 1)
  (.seq (addIncs 18 3)
  (.seq (call49On61 (shiftStmt 12 (emitEvenOrGcdWitnessAt 0 1 2 3 4 5 6)))
  (.seq (zeroReg 18)
  (.seq (zeroReg 17)
  (.seq (zeroReg 16)
  (.seq (zeroReg 15)
  (.seq (zeroReg 14)
  (.seq (zeroReg 13)
        (zeroReg 12)))))))))))))))

/-- `emitCfSweepWitnessAt` writing flag `f3 = p + 2` with scratch `work = p + 3`.
    Preserves `0..9` and `ZeroFrom 10`. -/
private def ppuCfSweep61 : Stmt 61 :=
  .seq (addCopies 9 10 15 1)
  (.seq (addIncs 10 3)
  (.seq (addIncs 9 2)
  (.seq (emitCfSweepWitnessAt 0 1 2 3 4 9 6 7 8 10)
  (.seq (zeroReg 10)
  (.seq (.dec 9)
        (.dec 9))))))

/-- Midpiece: `.x out`; `isZeroG p out 3 (p + 3)`. Preserves `0..9` and `ZeroFrom 10`. -/
private def ppuMid61 : Stmt 61 :=
  .seq (call25On61 (emitXOff 5 0))
  (.seq (addIncs 10 3)
  (.seq (addCopies 9 11 15 1)
  (.seq (addIncs 11 3)
  (.seq (call25On61 (emitIsZeroAt 9 5 10 11))
  (.seq (zeroReg 11)
        (zeroReg 10))))))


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



/-! ## 5. `emitPPUHdr_spec` (header emitter for `shorPostProcUnifiedFamily`) -/

private def patchLo {k1 k2 : Nat} (_h : k1 ≤ k2) (ρ : Regs k2) (σ : Regs k1) : Regs k2 :=
  fun j => if hj : j.val < k1 + 1 then σ ⟨j.val, hj⟩ else ρ j

private theorem exec_liftStmt {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym} {s : Stmt k1}
    {σ0 σ1 : Regs k1} {p0 p1 c : Nat} {o : List OutSym}
    (ex : Exec w s σ0 p0 σ1 p1 c o) :
    ∀ (ρ : Regs k2), (∀ i : Fin (k1 + 1), ρ (liftReg h i) = σ0 i) →
      Exec w (liftStmt h s) ρ p0 (patchLo h ρ σ1) p1 c o := by
  induction ex with
  | skip σ p =>
    intro ρ hρ
    have hEq : patchLo h ρ σ = ρ := by
      funext j; dsimp [patchLo]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.skip ρ p
  | inc r σ p =>
    intro ρ hρ
    have hEq : patchLo h ρ (setR σ r (σ r + 1)) = setR ρ (liftReg h r) (ρ (liftReg h r) + 1) := by
      funext j; dsimp only [patchLo]; split
      · next hj =>
        by_cases hjr : j.val = r.val
        · have h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) = r := Fin.ext hjr
          have h2 : j = liftReg h r := Fin.ext hjr
          rw [h1, h2, setR_same, setR_same, hρ r]
        · have h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) ≠ r := fun e => hjr (congrArg Fin.val e)
          have h2 : j ≠ liftReg h r := fun e => hjr (congrArg Fin.val e)
          rw [setR_other _ _ h1, setR_other _ _ h2]
          exact (hρ ⟨j.val, hj⟩).symm
      · next hj =>
        have h2 : j ≠ liftReg h r := fun e => hj (by rw [e]; exact r.isLt)
        rw [setR_other _ _ h2]
    rw [hEq]; exact Exec.inc (liftReg h r) ρ p
  | dec r σ p =>
    intro ρ hρ
    have hEq : patchLo h ρ (setR σ r (σ r - 1)) = setR ρ (liftReg h r) (ρ (liftReg h r) - 1) := by
      funext j; dsimp only [patchLo]; split
      · next hj =>
        by_cases hjr : j.val = r.val
        · have h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) = r := Fin.ext hjr
          have h2 : j = liftReg h r := Fin.ext hjr
          rw [h1, h2, setR_same, setR_same, hρ r]
        · have h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) ≠ r := fun e => hjr (congrArg Fin.val e)
          have h2 : j ≠ liftReg h r := fun e => hjr (congrArg Fin.val e)
          rw [setR_other _ _ h1, setR_other _ _ h2]
          exact (hρ ⟨j.val, hj⟩).symm
      · next hj =>
        have h2 : j ≠ liftReg h r := fun e => hj (by rw [e]; exact r.isLt)
        rw [setR_other _ _ h2]
    rw [hEq]; exact Exec.dec (liftReg h r) ρ p
  | emit b σ p =>
    intro ρ hρ
    have hEq : patchLo h ρ σ = ρ := by
      funext j; dsimp [patchLo]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.emit b ρ p
  | adv σ p =>
    intro ρ hρ
    have hEq : patchLo h ρ σ = ρ := by
      funext j; dsimp [patchLo]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.adv ρ p
  | rewind σ p =>
    intro ρ hρ
    have hEq : patchLo h ρ σ = ρ := by
      funext j; dsimp [patchLo]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.rewind ρ p
  | ifSymT hp _ ih =>
    intro ρ hρ; exact Exec.ifSymT hp (ih ρ hρ)
  | ifSymF hp _ ih =>
    intro ρ hρ; exact Exec.ifSymF hp (ih ρ hρ)
  | seq _ _ ih1 ih2 =>
    rename_i ρ1 _ ρ2 _ _ _ _ _ _ _
    intro ρ hρ
    have h1 := ih1 ρ hρ
    have h2 := ih2 (patchLo h ρ ρ1) (fun i => by simp [patchLo, liftReg, i.isLt])
    have hEq : patchLo h (patchLo h ρ ρ1) ρ2 = patchLo h ρ ρ2 := by
      funext j; dsimp [patchLo]; split <;> rfl
    rw [hEq] at h2; exact Exec.seq h1 h2
  | ifZT hr _ ih =>
    intro ρ hρ; exact Exec.ifZT (by rw [hρ]; exact hr) (ih ρ hρ)
  | ifZF hr _ ih =>
    intro ρ hρ; exact Exec.ifZF (by rw [hρ]; exact hr) (ih ρ hρ)
  | whileZ hr =>
    rename_i σ _
    intro ρ hρ
    have hEq : patchLo h ρ σ = ρ := by
      funext j; dsimp [patchLo]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.whileZ (by rw [hρ]; exact hr)
  | whileS hr _ _ ih1 ih2 =>
    rename_i ρ1 _ ρ2 _ _ _ _ _ _ _
    intro ρ hρ
    have h1 := ih1 ρ hρ
    have h2 := ih2 (patchLo h ρ ρ1) (fun i => by simp [patchLo, liftReg, i.isLt])
    have hEq : patchLo h (patchLo h ρ ρ1) ρ2 = patchLo h ρ ρ2 := by
      funext j; dsimp [patchLo]; split <;> rfl
    rw [hEq] at h2; exact Exec.whileS (by rw [hρ]; exact hr) h1 h2

private theorem runs_liftStmt_setR {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym} {s : Stmt k1}
    {σ : Regs k1} {r : Fin (k1 + 1)} {v p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s σ p0 (setR σ r v) p1 b o) (ρ : Regs k2)
    (hρ : ∀ i : Fin (k1 + 1), ρ (liftReg h i) = σ i) :
    Runs w (liftStmt h s) ρ p0 (setR ρ (liftReg h r) v) p1 b o := by
  obtain ⟨c, hc, ex⟩ := hr
  have he := exec_liftStmt h ex ρ hρ
  have hEq : patchLo h ρ (setR σ r v) = setR ρ (liftReg h r) v := by
    funext j; dsimp only [patchLo]; split
    · next hj =>
      by_cases hjr : j.val = r.val
      · have h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) = r := Fin.ext hjr
        have h2 : j = liftReg h r := Fin.ext hjr
        rw [h1, h2, setR_same, setR_same]
      · have h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) ≠ r := fun e => hjr (congrArg Fin.val e)
        have h2 : j ≠ liftReg h r := fun e => hjr (congrArg Fin.val e)
        rw [setR_other _ _ h1, setR_other _ _ h2]
        exact (hρ ⟨j.val, hj⟩).symm
    · next hj =>
      have h2 : j ≠ liftReg h r := fun e => hj (by rw [e]; exact r.isLt)
      rw [setR_other _ _ h2]
  rw [hEq] at he; exact ⟨c, hc, he⟩

private theorem patchHi12_setR8 (σ : Regs 49) (v : Nat) (h20 : σ 20 = 0) :
    patchHi 12 37 σ
      (setR (fun i : Fin 38 => σ (shiftReg 12 37 i)) 8
        ((fun i : Fin 38 => σ (shiftReg 12 37 i)) 8 + v)) =
    setR σ 20 v := by
  funext j; dsimp only [patchHi]; split
  · next hj =>
    by_cases h20j : j.val = 20
    · have hj1 : (⟨j.val - 12, by omega⟩ : Fin 38) = 8 := Fin.ext (by show j.val - 12 = 8; omega)
      have hj2 : j = 20 := Fin.ext h20j
      rw [hj1, hj2, setR_same, setR_same]
      have hsh : shiftReg 12 37 8 = (20 : Fin 50) := rfl
      rw [hsh, h20, Nat.zero_add]
    · have hj1 : (⟨j.val - 12, by omega⟩ : Fin 38) ≠ 8 := fun e =>
        h20j (by have h := congrArg Fin.val e; dsimp at h; omega)
      have hj2 : j ≠ 20 := fun e => h20j (congrArg Fin.val e)
      rw [setR_other _ _ hj1, setR_other _ _ hj2]
      dsimp [shiftReg]
      exact congrArg σ (Fin.ext (by show 12 + (j.val - 12) = j.val; omega))
  · next hj =>
    have hj2 : j ≠ 20 := fun e => hj (by rw [e]; decide)
    rw [setR_other _ _ hj2]


private theorem cfOffSH_cost_le (w1 m : Nat) (hw : w1 ≤ m) :
    w1 * (396 * w1 + 840) + 60 * m + 450 ≤ w1 * (396 * m + 840) + 60 * m + 450 :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left w1 (by omega)) (60 * m)) 450

private theorem shorHalf_cost_le (w1 m : Nat) (hw : w1 ≤ m) :
    9 * (16 * w1 + 10) + 1 + (2 * 2 + 1 +
      (w1 * (w1 * 620 + 20 * m + 40) + 620 * m + 650 +
        (w1 * (350 * m + 250) + 290 * m + 220 +
          (w1 * (90 * m + 70) + 240 * m + 200)))) ≤
    w1 * (1080 * m + 360) + 1300 * m + 1200 := by
  have h1 : w1 * (w1 * 620 + 20 * m + 40) ≤ w1 * (640 * m + 40) :=
    Nat.mul_le_mul_left w1 (by omega)
  have hsum : w1 * (640 * m + 40) + w1 * (350 * m + 250) + w1 * (90 * m + 70) =
      w1 * (1080 * m + 360) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; apply congrArg (w1 * ·); omega
  have hlin : ∀ A B C D : Nat, A ≤ B → B + C + D = w1 * (1080 * m + 360) →
      9 * (16 * w1 + 10) + 1 + (2 * 2 + 1 +
        (A + 620 * m + 650 + (C + 290 * m + 220 + (D + 240 * m + 200)))) ≤
      w1 * (1080 * m + 360) + 1300 * m + 1200 := by
    intros; omega
  exact hlin _ _ _ _ h1 hsum

private theorem evenOrGcd_cost_le (w1 m : Nat) (hw : w1 ≤ m) :
    9 * (16 * w1 + 10) + 1 + (2 * 10 + 1 +
      (w1 * (350 * m + 250) + 290 * m + 220 +
        (w1 * (90 * m + 70) + 240 * m + 200))) ≤
    w1 * (440 * m + 320) + 680 * m + 550 := by
  have hsum : w1 * (350 * m + 250) + w1 * (90 * m + 70) = w1 * (440 * m + 320) := by
    rw [← Nat.mul_add]; apply congrArg (w1 * ·); omega
  have hlin : ∀ A B : Nat, A + B = w1 * (440 * m + 320) →
      9 * (16 * w1 + 10) + 1 + (2 * 10 + 1 + (A + 290 * m + 220 + (B + 240 * m + 200))) ≤
      w1 * (440 * m + 320) + 680 * m + 550 := by
    intros; omega
  exact hlin _ _ hsum

private theorem ppSweep_cost_le (w1 m : Nat) (hw : w1 ≤ m) :
    3 * (16 * w1 + 10) + 1 + (2 + (2 + (
      5 * (16 * w1 + 10) + 1 + (w1 * (16 * (5 * w1) + 25) + 4 +
        (15 * (16 * w1 + 10) + 1 + (2 * 3 + 1 + (6 * (5 * w1) + 2)))) +
      (w1 * (90 * m + 70) + 240 * m + 200)))) ≤
    w1 * (170 * m + 95) + 650 * m + 460 := by
  have h1 : w1 * (16 * (5 * w1) + 25) ≤ w1 * (80 * m + 25) :=
    Nat.mul_le_mul_left w1 (by omega)
  have hsum : w1 * (80 * m + 25) + w1 * (90 * m + 70) = w1 * (170 * m + 95) := by
    rw [← Nat.mul_add]; apply congrArg (w1 * ·); omega
  have hlin : ∀ A B C : Nat, A ≤ B → B + C = w1 * (170 * m + 95) →
      3 * (16 * w1 + 10) + 1 + (2 + (2 + (
        5 * (16 * w1 + 10) + 1 + (A + 4 +
          (15 * (16 * w1 + 10) + 1 + (2 * 3 + 1 + (6 * (5 * w1) + 2)))) +
        (C + 240 * m + 200)))) ≤
      w1 * (170 * m + 95) + 650 * m + 460 := by
    intros; omega
  exact hlin _ _ _ h1 hsum


private theorem ppuHdr_fin_cost_le (n M anc sh eog pp A1 A2 A3 A4 B : Nat)
    (hw1 : n + 3 ≤ M) (ht : 2 * n + 4 ≤ M)
    (ho : 5 * n + 15 ≤ M) (ha : anc ≤ M) (hsh : sh ≤ M) (heog : eog ≤ M) (hpp : pp ≤ M)
    (hsum : A1 + A2 + A3 + A4 ≤ B) :
    A1 + 60 * M + 450 + (4 * (16 * n + 10) + 1 + (2 * 16 + 1 +
    (2 * (16 * (2 * n + 4) + 10) + 1 + (1 * (16 * (n + 2) + 10) + 1 +
    (1 * (16 * (n + 3) + 10) + 1 + (A2 + 1300 * M + 1200 +
    (1 * (16 * sh + 10) + 1 + (6 * sh + 2 +
    (6 * (n + 3) + 2 + (6 * (n + 2) + 2 + (2 * 6 + 1 +
    (1 * (16 * (n + 2) + 10) + 1 + (1 * (16 * (n + 3) + 10) + 1 +
    (A3 + 680 * M + 550 + (1 * (16 * eog + 10) + 1 +
    (6 * eog + 2 + (6 * (n + 3) + 2 + (6 * (n + 2) + 2 +
    (1 * (16 * (n + 2) + 10) + 1 + (1 * (16 * (n + 3) + 10) + 1 +
    (A4 + 650 * M + 460 + (1 * (16 * pp + 10) + 1 +
    (6 * pp + 2 + (6 * (n + 3) + 2 + (6 * (n + 2) + 2 +
    (96 * anc + 96 * (5 * n + 15) + 18 + (6 * anc + 2 + (6 * n + 2)))))))))))))))))))))))))))) ≤
    B + 3500 * M + 3500 := by
  have hb4 : 96 * anc + 96 * (5 * n + 15) + 18 + (6 * anc + 2 + (6 * n + 2)) ≤ 210 * M + 30 := by
    clear ht hsh heog hpp hsum; omega
  have hb3 : 1 * (16 * (n + 2) + 10) + 1 + (1 * (16 * (n + 3) + 10) + 1 +
      (A4 + 650 * M + 460 + (1 * (16 * pp + 10) + 1 +
      (6 * pp + 2 + (6 * (n + 3) + 2 + (6 * (n + 2) + 2 + (210 * M + 30))))))) ≤
      A4 + 950 * M + 600 := by
    clear hb4 ht ho ha hsh heog hsum; omega
  have hb2 : 2 * 6 + 1 + (1 * (16 * (n + 2) + 10) + 1 + (1 * (16 * (n + 3) + 10) + 1 +
      (A3 + 680 * M + 550 + (1 * (16 * eog + 10) + 1 +
      (6 * eog + 2 + (6 * (n + 3) + 2 + (6 * (n + 2) + 2 + (A4 + 950 * M + 600)))))))) ≤
      A3 + A4 + 1750 * M + 1300 := by
    clear hb4 hb3 ht ho ha hsh hpp hsum; omega
  have hb1 : A1 + 60 * M + 450 + (4 * (16 * n + 10) + 1 + (2 * 16 + 1 +
      (2 * (16 * (2 * n + 4) + 10) + 1 + (1 * (16 * (n + 2) + 10) + 1 +
      (1 * (16 * (n + 3) + 10) + 1 + (A2 + 1300 * M + 1200 +
      (1 * (16 * sh + 10) + 1 + (6 * sh + 2 +
      (6 * (n + 3) + 2 + (6 * (n + 2) + 2 + (A3 + A4 + 1750 * M + 1300))))))))))) ≤
      B + 3500 * M + 3500 := by
    clear hb4 hb3 hb2 ho ha heog hpp; omega
  have hstep : ∀ X Y Z : Nat, X ≤ Y → Y ≤ Z → X ≤ Z := fun _ _ _ => Nat.le_trans
  have hmono : ∀ a b c : Nat, b ≤ c → a + b ≤ a + c := fun a _ _ h => Nat.add_le_add_left h a
  refine hstep _ _ _ ?_ hb1
  refine hmono _ _ _ (hmono _ _ _ (hmono _ _ _ (hmono _ _ _ (hmono _ _ _ (hmono _ _ _
    (hmono _ _ _ (hmono _ _ _ (hmono _ _ _ (hmono _ _ _ (hmono _ _ _ ?_))))))))))
  refine hstep _ _ _ ?_ hb2
  refine hmono _ _ _ (hmono _ _ _ (hmono _ _ _ (hmono _ _ _ (hmono _ _ _ (hmono _ _ _
    (hmono _ _ _ (hmono _ _ _ ?_)))))))
  refine hstep _ _ _ ?_ hb3
  exact hmono _ _ _ (hmono _ _ _ (hmono _ _ _ (hmono _ _ _ (hmono _ _ _ (hmono _ _ _
    (hmono _ _ _ hb4))))))

/-- Header emitter spec for `shorPostProcUnifiedFamily` on `Stmt 61`. -/
private theorem emitPPUHdr_spec (n : Nat) (ρ : Regs 61)
    (h0 : ρ 0 = n) (h5 : ρ 5 = 5 * n + 15) (h6 : ρ 6 = n + 2)
    (h7 : ρ 7 = n + 3) (h8 : ρ 8 = 2 * n + 4)
    (hz10 : ZeroFrom 10 ρ) :
    Runs [] emitPPUHdr ρ 0 (setR ρ 0 0) 0
      ((n + 3) * (2100 * ppuTotal n + 1700) + 3500 * ppuTotal n + 3500)
      (encodeHeader (ppuAnc n) (5 * n + 15)) := by
  have hm_w1 : n + 3 ≤ ppuTotal n := by unfold ppuTotal ppuAnc; omega
  have hm_t : 2 * n + 4 ≤ ppuTotal n := by unfold ppuTotal ppuAnc; omega
  have hm_o : 5 * n + 15 ≤ ppuTotal n := by unfold ppuTotal ppuAnc; omega
  have hm_a : ppuAnc n ≤ ppuTotal n := by unfold ppuTotal; omega
  have hm_cf : cfSize (n + 2) (2 * n + 4) ≤ ppuTotal n := by
    unfold ppuTotal ppuAnc postProcUnifiedSize ppuWorkSize cfSweepSize cfStepSize csOffSH; omega
  have hm_sh : shorHalfSize (n + 2) ≤ ppuTotal n := by
    unfold ppuTotal ppuAnc postProcUnifiedSize ppuWorkSize cfSweepSize cfStepSize; omega
  have hm_eog : evenOrGcdSize (n + 2) ≤ ppuTotal n := by
    unfold ppuTotal ppuAnc postProcUnifiedSize ppuWorkSize; omega
  have hm_pp : ppSweepSize (n + 2) ≤ ppuTotal n := by
    unfold ppuTotal ppuAnc postProcUnifiedSize ppuWorkSize; omega
  have hm_eu : euSize (n + 2) ≤ ppuTotal n := by
    have hgs : gcdSize (n + 2) = 4 * (n + 2 + 1) + 1 + 2 * (n + 2 + 1) * euSize (n + 2) := rfl
    have hgws : gcdWitnessSize (n + 2) = (n + 2 + 1) + gcdSize (n + 2) + divCheckSize (n + 2) := rfl
    have h1 : euSize (n + 2) ≤ 2 * (n + 2 + 1) * euSize (n + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h2 : 2 * (n + 2 + 1) * euSize (n + 2) ≤ gcdSize (n + 2) := by rw [hgs]; omega
    have h3 : gcdSize (n + 2) ≤ gcdWitnessSize (n + 2) := by rw [hgws]; omega
    have h4 : gcdWitnessSize (n + 2) ≤ evenOrGcdSize (n + 2) := by unfold evenOrGcdSize; omega
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 hm_eog)))
  -- Block 1: cfSweepSize + 4*n + 16 into reg 19
  let σ0 : Regs 49 := fun i => ρ (liftReg (by decide : 49 ≤ 61) i)
  have s1' := addCfOffSH49_spec (m := ppuTotal n) (w := []) 7 8 10
    (by decide) (by decide) (by decide) (n + 2) (2 * n + 4) σ0 0
    (fun i hi => hz10 (liftReg (by decide : 49 ≤ 61) i) (by dsimp [liftReg]; omega))
    h7 h8 (by dsimp [σ0, liftReg]; change ρ 10 ≤ ppuTotal n; rw [hz10 10 (by decide)]; omega) hm_t hm_cf
  have s1 := runs_liftStmt_setR (by decide : 49 ≤ 61) s1' ρ (fun _ => rfl)
  have h10_0 : σ0 10 = 0 := hz10 10 (by decide)
  rw [h10_0, Nat.zero_add] at s1
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 19 (csOffSH (n + 2) (2 * n + 4)) := ⟨_, rfl⟩
  rw [show liftReg (by decide : 49 ≤ 61) 19 = (19 : Fin 62) from rfl, ← hρ1] at s1
  have s1b := runs_mono (cfOffSH_cost_le (n + 2 + 1) (ppuTotal n) hm_w1) s1
  have s2 := addCopies_spec (w := []) (0 : Fin 62) 19 25 (by decide) (by decide) (by decide) 4 ρ1 0
    (by rw [hρ1, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 19 (ρ1 19 + 4 * ρ1 0) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addIncs_spec (w := []) (19 : Fin 62) 16 ρ2 0
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 19 (ρ2 19 + 16) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := []) (8 : Fin 62) 19 25 (by decide) (by decide) (by decide) 2 ρ3 0
    (by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 19 (ρ3 19 + 2 * ρ3 8) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := []) (6 : Fin 62) 12 25 (by decide) (by decide) (by decide) 1 ρ4 0
    (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 12 (ρ4 12 + 1 * ρ4 6) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := []) (7 : Fin 62) 13 25 (by decide) (by decide) (by decide) 1 ρ5 0
    (by rw [hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 13 (ρ5 13 + 1 * ρ5 7) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have h1_0 : ρ1 0 = n := by rw [hρ1, setR62_ne (by decide), h0]
  have h3_8 : ρ3 8 = 2 * n + 4 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h8]
  have h4_6 : ρ4 6 = n + 2 := by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h6]
  have h5_7 : ρ5 7 = n + 3 := by rw [hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h7]
  have h6_12 : ρ6 12 = n + 2 := by
    rw [hρ6, setR62_ne (by decide), hρ5, setR_same, h4_6,
        hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide),
        hz10 12 (by decide)]; omega
  have h6_13 : ρ6 13 = n + 3 := by
    rw [hρ6, setR_same, h5_7, hρ5, setR62_ne (by decide),
        hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide),
        hz10 13 (by decide)]; omega
  have h6_20 : ρ6 20 = 0 := by
    rw [hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide),
        hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz10 20 (by decide)]
  let σ6 : Regs 49 := fun i => ρ6 (liftReg (by decide : 49 ≤ 61) i)
  let τ6 : Regs 37 := fun i => σ6 (shiftReg 12 37 i)
  have s7'' := addShorHalfSize37_spec (m := ppuTotal n) (w := []) 0 1 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (n + 2) τ6 0
    (fun i hi => by
      dsimp [τ6, σ6, shiftReg, liftReg]
      rw [hρ6, setR62_ne (by dsimp; omega), hρ5, setR62_ne (by dsimp; omega), hρ4, setR62_ne (by dsimp; omega),
          hρ3, setR62_ne (by dsimp; omega), hρ2, setR62_ne (by dsimp; omega), hρ1, setR62_ne (by dsimp; omega)]
      exact hz10 ⟨12 + i.val, by omega⟩ (by dsimp; omega))
    h6_12 h6_13 hm_sh
  have s7' := runs_shiftStmt s7'' σ6 (fun _ => rfl)
  rw [patchHi12_setR8 σ6 (shorHalfSize (n + 2)) h6_20] at s7'
  have s7 := runs_liftStmt_setR (by decide : 49 ≤ 61) s7' ρ6 (fun _ => rfl)
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 20 (shorHalfSize (n + 2)) := ⟨_, rfl⟩
  rw [show liftReg (by decide : 49 ≤ 61) 20 = (20 : Fin 62) from rfl, ← hρ7] at s7
  have s7b := runs_mono (shorHalf_cost_le (n + 2 + 1) (ppuTotal n) hm_w1) s7
  have s8 := addCopies_spec (w := []) (20 : Fin 62) 19 25 (by decide) (by decide) (by decide) 1 ρ7 0
    (by rw [hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide),
            hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide),
            hρ1, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 19 (ρ7 19 + 1 * ρ7 20) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h7_20 : ρ7 20 = shorHalfSize (n + 2) := by rw [hρ7, setR_same]
  have h8_20 : ρ8 20 = shorHalfSize (n + 2) := by rw [hρ8, setR62_ne (by decide), h7_20]
  have s9 := zeroReg_spec (w := []) (20 : Fin 62) (shorHalfSize (n + 2)) ρ8 0 h8_20
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 20 0 := ⟨_, rfl⟩; rw [← hρ9] at s9
  have h9_13 : ρ9 13 = n + 3 := by
    rw [hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), h6_13]
  have s10 := zeroReg_spec (w := []) (13 : Fin 62) (n + 3) ρ9 0 h9_13
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 13 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have h10_12 : ρ10 12 = n + 2 := by
    rw [hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide),
        hρ7, setR62_ne (by decide), h6_12]
  have s11 := zeroReg_spec (w := []) (12 : Fin 62) (n + 2) ρ10 0 h10_12
  let v1 : Nat := 4 * n + 16 + cfSweepSize (n + 2) (2 * n + 4)
  have hρ11_eq : setR ρ10 12 0 = setR ρ 19 v1 := by
    funext i
    by_cases h12 : i = 12
    · subst h12; rw [setR_same, setR62_ne (by decide), hz10 12 (by decide)]
    rw [setR_other _ _ h12]
    by_cases h13 : i = 13
    · subst h13; rw [hρ10, setR_same, setR62_ne (by decide), hz10 13 (by decide)]
    rw [hρ10, setR_other _ _ h13]
    by_cases h20 : i = 20
    · subst h20; rw [hρ9, setR_same, setR62_ne (by decide), hz10 20 (by decide)]
    rw [hρ9, setR_other _ _ h20]
    by_cases h19 : i = 19
    · subst h19
      rw [hρ8, setR_same, h7_20, hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
          hρ5, setR62_ne (by decide), hρ4, setR_same, h3_8, hρ3, setR_same, hρ2, setR_same,
          h1_0, hρ1, setR_same, setR_same]
      dsimp [v1]; unfold cfSweepSize cfStepSize; omega
    · rw [hρ8, setR_other _ _ h19, hρ7, setR_other _ _ h20, hρ6, setR_other _ _ h13,
          hρ5, setR_other _ _ h12, hρ4, setR_other _ _ h19, hρ3, setR_other _ _ h19,
          hρ2, setR_other _ _ h19, hρ1, setR_other _ _ h19, setR_other _ _ h19]
  rw [hρ11_eq] at s11
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ 19 v1 := ⟨_, rfl⟩; rw [← hρ11] at s11
  -- Block 2: +6 + evenOrGcdSize (n + 2) into reg 19
  have s12 := addIncs_spec (w := []) (19 : Fin 62) 6 ρ11 0
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 19 (ρ11 19 + 6) := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := addCopies_spec (w := []) (6 : Fin 62) 12 25 (by decide) (by decide) (by decide) 1 ρ12 0
    (by rw [hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 12 (ρ12 12 + 1 * ρ12 6) := ⟨_, rfl⟩; rw [← hρ13] at s13
  have s14 := addCopies_spec (w := []) (7 : Fin 62) 13 25 (by decide) (by decide) (by decide) 1 ρ13 0
    (by rw [hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR ρ13 13 (ρ13 13 + 1 * ρ13 7) := ⟨_, rfl⟩; rw [← hρ14] at s14
  have h12_6 : ρ12 6 = n + 2 := by rw [hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), h6]
  have h13_7 : ρ13 7 = n + 3 := by rw [hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), h7]
  have h14_12 : ρ14 12 = n + 2 := by
    rw [hρ14, setR62_ne (by decide), hρ13, setR_same, h12_6,
        hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hz10 12 (by decide)]; omega
  have h14_13 : ρ14 13 = n + 3 := by
    rw [hρ14, setR_same, h13_7, hρ13, setR62_ne (by decide),
        hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hz10 13 (by decide)]; omega
  have h14_20 : ρ14 20 = 0 := by
    rw [hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide),
        hρ11, setR62_ne (by decide), hz10 20 (by decide)]
  let σ14 : Regs 49 := fun i => ρ14 (liftReg (by decide : 49 ≤ 61) i)
  let τ14 : Regs 37 := fun i => σ14 (shiftReg 12 37 i)
  have s15'' := addEvenOrGcdSize37_spec (m := ppuTotal n) (w := []) 1 8
    (by decide) (by decide) (by decide) (n + 2) τ14 0
    (fun i hi => by
      dsimp [τ14, σ14, shiftReg, liftReg]
      rw [hρ14, setR62_ne (by dsimp; omega), hρ13, setR62_ne (by dsimp; omega), hρ12, setR62_ne (by dsimp; omega),
          hρ11, setR62_ne (by dsimp; omega)]
      exact hz10 ⟨12 + i.val, by omega⟩ (by dsimp; omega))
    h14_13 hm_eu hm_w1
  have s15' := runs_shiftStmt s15'' σ14 (fun _ => rfl)
  rw [patchHi12_setR8 σ14 (evenOrGcdSize (n + 2)) h14_20] at s15'
  have s15 := runs_liftStmt_setR (by decide : 49 ≤ 61) s15' ρ14 (fun _ => rfl)
  obtain ⟨ρ15, hρ15⟩ : ∃ x, x = setR ρ14 20 (evenOrGcdSize (n + 2)) := ⟨_, rfl⟩
  rw [show liftReg (by decide : 49 ≤ 61) 20 = (20 : Fin 62) from rfl, ← hρ15] at s15
  have s15b := runs_mono (evenOrGcd_cost_le (n + 2 + 1) (ppuTotal n) hm_w1) s15
  have s16 := addCopies_spec (w := []) (20 : Fin 62) 19 25 (by decide) (by decide) (by decide) 1 ρ15 0
    (by rw [hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide),
            hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ16, hρ16⟩ : ∃ x, x = setR ρ15 19 (ρ15 19 + 1 * ρ15 20) := ⟨_, rfl⟩; rw [← hρ16] at s16
  have h15_20 : ρ15 20 = evenOrGcdSize (n + 2) := by rw [hρ15, setR_same]
  have h16_20 : ρ16 20 = evenOrGcdSize (n + 2) := by rw [hρ16, setR62_ne (by decide), h15_20]
  have s17 := zeroReg_spec (w := []) (20 : Fin 62) (evenOrGcdSize (n + 2)) ρ16 0 h16_20
  obtain ⟨ρ17, hρ17⟩ : ∃ x, x = setR ρ16 20 0 := ⟨_, rfl⟩; rw [← hρ17] at s17
  have h17_13 : ρ17 13 = n + 3 := by
    rw [hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), h14_13]
  have s18 := zeroReg_spec (w := []) (13 : Fin 62) (n + 3) ρ17 0 h17_13
  obtain ⟨ρ18, hρ18⟩ : ∃ x, x = setR ρ17 13 0 := ⟨_, rfl⟩; rw [← hρ18] at s18
  have h18_12 : ρ18 12 = n + 2 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide),
        hρ15, setR62_ne (by decide), h14_12]
  have s19 := zeroReg_spec (w := []) (12 : Fin 62) (n + 2) ρ18 0 h18_12
  let v2 : Nat := v1 + 6 + evenOrGcdSize (n + 2)
  have hρ19_eq : setR ρ18 12 0 = setR ρ 19 v2 := by
    funext i
    by_cases h12 : i = 12
    · subst h12; rw [setR_same, setR62_ne (by decide), hz10 12 (by decide)]
    rw [setR_other _ _ h12]
    by_cases h13 : i = 13
    · subst h13; rw [hρ18, setR_same, setR62_ne (by decide), hz10 13 (by decide)]
    rw [hρ18, setR_other _ _ h13]
    by_cases h20 : i = 20
    · subst h20; rw [hρ17, setR_same, setR62_ne (by decide), hz10 20 (by decide)]
    rw [hρ17, setR_other _ _ h20]
    by_cases h19 : i = 19
    · subst h19
      rw [hρ16, setR_same, h15_20, hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide),
          hρ13, setR62_ne (by decide), hρ12, setR_same, hρ11, setR_same, setR_same]
      dsimp [v2]; omega
    · rw [hρ16, setR_other _ _ h19, hρ15, setR_other _ _ h20, hρ14, setR_other _ _ h13,
          hρ13, setR_other _ _ h12, hρ12, setR_other _ _ h19, hρ11, setR_other _ _ h19,
          setR_other _ _ h19]
  rw [hρ19_eq] at s19
  obtain ⟨ρ19, hρ19⟩ : ∃ x, x = setR ρ 19 v2 := ⟨_, rfl⟩; rw [← hρ19] at s19
  -- Block 3: + ppSweepSize (n + 2) into reg 19
  have s20 := addCopies_spec (w := []) (6 : Fin 62) 12 25 (by decide) (by decide) (by decide) 1 ρ19 0
    (by rw [hρ19, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ20, hρ20⟩ : ∃ x, x = setR ρ19 12 (ρ19 12 + 1 * ρ19 6) := ⟨_, rfl⟩; rw [← hρ20] at s20
  have s21 := addCopies_spec (w := []) (7 : Fin 62) 13 25 (by decide) (by decide) (by decide) 1 ρ20 0
    (by rw [hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ21, hρ21⟩ : ∃ x, x = setR ρ20 13 (ρ20 13 + 1 * ρ20 7) := ⟨_, rfl⟩; rw [← hρ21] at s21
  have h19_6 : ρ19 6 = n + 2 := by rw [hρ19, setR62_ne (by decide), h6]
  have h20_7 : ρ20 7 = n + 3 := by rw [hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), h7]
  have h21_12 : ρ21 12 = n + 2 := by
    rw [hρ21, setR62_ne (by decide), hρ20, setR_same, h19_6,
        hρ19, setR62_ne (by decide), hz10 12 (by decide)]; omega
  have h21_13 : ρ21 13 = n + 3 := by
    rw [hρ21, setR_same, h20_7, hρ20, setR62_ne (by decide),
        hρ19, setR62_ne (by decide), hz10 13 (by decide)]; omega
  have h21_20 : ρ21 20 = 0 := by
    rw [hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide),
        hρ19, setR62_ne (by decide), hz10 20 (by decide)]
  let σ21 : Regs 49 := fun i => ρ21 (liftReg (by decide : 49 ≤ 61) i)
  let τ21 : Regs 37 := fun i => σ21 (shiftReg 12 37 i)
  have s22'' := addPpSweepSize37_spec (m := ppuTotal n) (w := []) 1 8
    (by decide) (by decide) (by decide) (n + 2) τ21 0
    (fun i hi => by
      dsimp [τ21, σ21, shiftReg, liftReg]
      rw [hρ21, setR62_ne (by dsimp; omega), hρ20, setR62_ne (by dsimp; omega), hρ19, setR62_ne (by dsimp; omega)]
      exact hz10 ⟨12 + i.val, by omega⟩ (by dsimp; omega))
    h21_13 hm_w1
  have s22' := runs_shiftStmt s22'' σ21 (fun _ => rfl)
  rw [patchHi12_setR8 σ21 (ppSweepSize (n + 2)) h21_20] at s22'
  have s22 := runs_liftStmt_setR (by decide : 49 ≤ 61) s22' ρ21 (fun _ => rfl)
  obtain ⟨ρ22, hρ22⟩ : ∃ x, x = setR ρ21 20 (ppSweepSize (n + 2)) := ⟨_, rfl⟩
  rw [show liftReg (by decide : 49 ≤ 61) 20 = (20 : Fin 62) from rfl, ← hρ22] at s22
  have s22b := runs_mono (ppSweep_cost_le (n + 2 + 1) (ppuTotal n) hm_w1) s22
  have s23 := addCopies_spec (w := []) (20 : Fin 62) 19 25 (by decide) (by decide) (by decide) 1 ρ22 0
    (by rw [hρ22, setR62_ne (by decide), hρ21, setR62_ne (by decide),
            hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ23, hρ23⟩ : ∃ x, x = setR ρ22 19 (ρ22 19 + 1 * ρ22 20) := ⟨_, rfl⟩; rw [← hρ23] at s23
  have h22_20 : ρ22 20 = ppSweepSize (n + 2) := by rw [hρ22, setR_same]
  have h23_20 : ρ23 20 = ppSweepSize (n + 2) := by rw [hρ23, setR62_ne (by decide), h22_20]
  have s24 := zeroReg_spec (w := []) (20 : Fin 62) (ppSweepSize (n + 2)) ρ23 0 h23_20
  obtain ⟨ρ24, hρ24⟩ : ∃ x, x = setR ρ23 20 0 := ⟨_, rfl⟩; rw [← hρ24] at s24
  have h24_13 : ρ24 13 = n + 3 := by
    rw [hρ24, setR62_ne (by decide), hρ23, setR62_ne (by decide), hρ22, setR62_ne (by decide), h21_13]
  have s25 := zeroReg_spec (w := []) (13 : Fin 62) (n + 3) ρ24 0 h24_13
  obtain ⟨ρ25, hρ25⟩ : ∃ x, x = setR ρ24 13 0 := ⟨_, rfl⟩; rw [← hρ25] at s25
  have h25_12 : ρ25 12 = n + 2 := by
    rw [hρ25, setR62_ne (by decide), hρ24, setR62_ne (by decide), hρ23, setR62_ne (by decide),
        hρ22, setR62_ne (by decide), h21_12]
  have s26 := zeroReg_spec (w := []) (12 : Fin 62) (n + 2) ρ25 0 h25_12
  have hρ26_eq : setR ρ25 12 0 = setR ρ 19 (ppuAnc n) := by
    funext i
    by_cases h12 : i = 12
    · subst h12; rw [setR_same, setR62_ne (by decide), hz10 12 (by decide)]
    rw [setR_other _ _ h12]
    by_cases h13 : i = 13
    · subst h13; rw [hρ25, setR_same, setR62_ne (by decide), hz10 13 (by decide)]
    rw [hρ25, setR_other _ _ h13]
    by_cases h20 : i = 20
    · subst h20; rw [hρ24, setR_same, setR62_ne (by decide), hz10 20 (by decide)]
    rw [hρ24, setR_other _ _ h20]
    by_cases h19 : i = 19
    · subst h19
      rw [hρ23, setR_same, h22_20, hρ22, setR62_ne (by decide), hρ21, setR62_ne (by decide),
          hρ20, setR62_ne (by decide), hρ19, setR_same, setR_same]
      dsimp [v2, v1]; unfold ppuAnc postProcUnifiedSize ppuWorkSize; omega
    · rw [hρ23, setR_other _ _ h19, hρ22, setR_other _ _ h20, hρ21, setR_other _ _ h13,
          hρ20, setR_other _ _ h12, hρ19, setR_other _ _ h19, setR_other _ _ h19]
  rw [hρ26_eq] at s26
  obtain ⟨ρ26, hρ26⟩ : ∃ x, x = setR ρ 19 (ppuAnc n) := ⟨_, rfl⟩; rw [← hρ26] at s26
  -- Block 4: emitQHeader + zero reg 19 and reg 0
  have h26_19 : ρ26 19 = ppuAnc n := by rw [hρ26, setR_same]
  have h26_5 : ρ26 5 = 5 * n + 15 := by rw [hρ26, setR62_ne (by decide), h5]
  have h26_z24 : ZeroFrom 24 ρ26 := fun i hi => by
    rw [hρ26, setR62_ne (by omega)]; exact hz10 i (by omega)
  have s27 := emitQHeader_spec (w := []) (19 : Fin 62) 5 24 25 26 27
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ26 0 (h26_z24 24 (by decide)) (h26_z24 25 (by decide)) (h26_z24 26 (by decide)) (h26_z24 27 (by decide))
  rw [h26_19, h26_5] at s27
  have s28 := zeroReg_spec (w := []) (19 : Fin 62) (ppuAnc n) ρ26 0 h26_19
  obtain ⟨ρ28, hρ28⟩ : ∃ x, x = setR ρ26 19 0 := ⟨_, rfl⟩; rw [← hρ28] at s28
  have h28_0 : ρ28 0 = n := by rw [hρ28, setR62_ne (by decide), hρ26, setR62_ne (by decide), h0]
  have s29 := zeroReg_spec (w := []) (0 : Fin 62) n ρ28 0 h28_0
  have hfin : setR ρ28 0 0 = setR ρ 0 0 := by
    funext i; by_cases hi : i = 0
    · subst hi; rw [setR_same, setR_same]
    · rw [setR_other _ _ hi, setR_other _ _ hi]
      by_cases h19 : i = 19
      · subst h19; rw [hρ28, setR_same, hz10 19 (by decide)]
      · rw [hρ28, setR_other _ _ h19, hρ26, setR_other _ _ h19]
  rw [hfin] at s29
  have hseq := runs_seq s1b (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7b (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
    (runs_seq s13 (runs_seq s14 (runs_seq s15b (runs_seq s16 (runs_seq s17 (runs_seq s18
    (runs_seq s19 (runs_seq s20 (runs_seq s21 (runs_seq s22b (runs_seq s23 (runs_seq s24
    (runs_seq s25 (runs_seq s26 (runs_seq s27 (runs_seq s28 s29)))))))))))))))))))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  unfold emitPPUHdr
  refine runs_mono ?_ hseq
  rw [h1_0, h3_8, h4_6, h5_7, h7_20, h12_6, h13_7, h15_20, h19_6, h20_7, h22_20]
  clear s1 s1' s1b s2 s3 s4 s5 s6 s7 s7' s7'' s7b s8 s9 s10 s11 s12 s13 s14
    s15 s15' s15'' s15b s16 s17 s18 s19 s20 s21 s22 s22' s22'' s22b s23 s24 s25 s26 s27 s28 s29
    hseq hfin hρ11_eq hρ19_eq hρ26_eq hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 hρ7 hρ8 hρ9 hρ10 hρ11
    hρ12 hρ13 hρ14 hρ15 hρ16 hρ17 hρ18 hρ19 hρ20 hρ21 hρ22 hρ23 hρ24 hρ25 hρ26 hρ28 h26_z24
  have hmul_sum :
      (n + 2 + 1) * (396 * ppuTotal n + 840) + (n + 2 + 1) * (1080 * ppuTotal n + 360) +
      (n + 2 + 1) * (440 * ppuTotal n + 320) + (n + 2 + 1) * (170 * ppuTotal n + 95) ≤
      (n + 3) * (2100 * ppuTotal n + 1700) := by
    have heq : n + 2 + 1 = n + 3 := rfl
    rw [heq, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left (n + 3) (by omega)
  exact ppuHdr_fin_cost_le n (ppuTotal n) (ppuAnc n) (shorHalfSize (n + 2))
    (evenOrGcdSize (n + 2)) (ppSweepSize (n + 2))
    ((n + 2 + 1) * (396 * ppuTotal n + 840))
    ((n + 2 + 1) * (1080 * ppuTotal n + 360))
    ((n + 2 + 1) * (440 * ppuTotal n + 320))
    ((n + 2 + 1) * (170 * ppuTotal n + 95))
    ((n + 3) * (2100 * ppuTotal n + 1700))
    hm_w1 hm_t hm_o hm_a hm_sh hm_eog hm_pp hmul_sum



/-! ## 6. Component specs: `ppuEvenOrGcd61_spec`, `ppuMid61_spec`, `ppuCfSweep61_spec` -/

private theorem runs_liftStmt_self {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym} {s : Stmt k1}
    {σ : Regs k1} {p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s σ p0 σ p1 b o) (ρ : Regs k2)
    (hρ : ∀ i : Fin (k1 + 1), ρ (liftReg h i) = σ i) :
    Runs w (liftStmt h s) ρ p0 ρ p1 b o := by
  obtain ⟨c, hc, ex⟩ := hr
  have he := exec_liftStmt h ex ρ hρ
  have hEq : patchLo h ρ σ = ρ := by
    funext j; dsimp only [patchLo]; split
    · next hj => exact (hρ ⟨j.val, hj⟩).symm
    · rfl
  rw [hEq] at he
  exact ⟨c, hc, he⟩

private theorem runs_shiftStmt12_self {w : List OutSym} {s : Stmt 37}
    {σ : Regs 49} {p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s (fun i : Fin 38 => σ (shiftReg 12 37 i)) p0
      (fun i : Fin 38 => σ (shiftReg 12 37 i)) p1 b o) :
    Runs w (shiftStmt 12 s) σ p0 σ p1 b o := by
  have h1 := runs_shiftStmt hr σ (fun _ => rfl)
  have hEq : patchHi 12 37 σ (fun i : Fin 38 => σ (shiftReg 12 37 i)) = σ := by
    funext j; dsimp only [patchHi]; split
    · next hj =>
      congr 1; ext; dsimp [shiftReg]; omega
    · rfl
  rw [hEq] at h1
  exact h1

private theorem ppuEog_cost_le (C m a0 a1 a2 a3 a4 a5 a6 d z0 z1 z2 z3 z4 z5 z6 : Nat)
    (ha0 : a0 ≤ 20 * m + 20) (ha1 : a1 ≤ 20 * m + 20) (ha2 : a2 ≤ 20 * m + 20)
    (ha3 : a3 ≤ 20 * m + 20) (ha4 : a4 ≤ 20 * m + 20) (ha5 : a5 ≤ 20 * m + 20)
    (ha6 : a6 ≤ 20 * m + 20) (hd : d ≤ 20)
    (hz0 : z0 ≤ 10 * m + 10) (hz1 : z1 ≤ 10 * m + 10) (hz2 : z2 ≤ 10 * m + 10)
    (hz3 : z3 ≤ 10 * m + 10) (hz4 : z4 ≤ 10 * m + 10) (hz5 : z5 ≤ 10 * m + 10)
    (hz6 : z6 ≤ 10 * m + 10) :
    a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (d + ((C + 90000 * m + 49000) +
      (z0 + (z1 + (z2 + (z3 + (z4 + (z5 + z6)))))))))))))) ≤
    C + 90210 * m + 49230 := by
  omega

/-- Verified state-preserving spec for `ppuEvenOrGcd61` on the `0..9` (`ZeroFrom 10`) frame. -/
theorem ppuEvenOrGcd61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hW1eq : ρ 7 = ρ 6 + 1) (hW2 : 2 ≤ ρ 6)
    (hNm : ρ 0 + (ρ 6 + 1) ≤ m) (hKm : ρ 1 + (ρ 6 + 1) ≤ m)
    (hAm : ρ 2 + (ρ 6 + 1) ≤ m)
    (hPm : (ρ 9 + ppuOffWork) + evenOrGcdSize (ρ 6) ≤ m)
    (hF1m : ρ 9 + ppuOffF1 < m)
    (hNP : Out (ρ 0) (ρ 6 + 1) (ρ 9 + ppuOffWork) (evenOrGcdSize (ρ 6)))
    (hKP : Out (ρ 1) (ρ 6 + 1) (ρ 9 + ppuOffWork) (evenOrGcdSize (ρ 6)))
    (hAP : Out (ρ 2) (ρ 6 + 1) (ρ 9 + ppuOffWork) (evenOrGcdSize (ρ 6))) :
    Runs w ppuEvenOrGcd61 ρ pos ρ pos
      ((ρ 6 + 1) * ((ρ 6 + 1) * ((ρ 6 + 1) * (195072 * m + 33648) + 269120 * m + 132380) +
        292896 * m + 167200) + 90210 * m + 49230)
      (encodeQuantumGates (compile m
        (evenOrGcdWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 9 + ppuOffF1) (ρ 6) (ρ 9 + ppuOffWork)))) := by
  have h1 := addCopies_spec (w := w) (0 : Fin 62) 12 25 (by decide) (by decide) (by decide) 1 ρ pos (hz 25 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 12 (ρ 12 + 1 * ρ 0) := ⟨_, rfl⟩; rw [← hρ1] at h1
  have h2 := addCopies_spec (w := w) (1 : Fin 62) 13 25 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 13 (ρ1 13 + 1 * ρ1 1) := ⟨_, rfl⟩; rw [← hρ2] at h2
  have h3 := addCopies_spec (w := w) (2 : Fin 62) 14 25 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 14 (ρ2 14 + 1 * ρ2 2) := ⟨_, rfl⟩; rw [← hρ3] at h3
  have h4 := addCopies_spec (w := w) (9 : Fin 62) 15 25 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 15 (ρ3 15 + 1 * ρ3 9) := ⟨_, rfl⟩; rw [← hρ4] at h4
  have h5 := addCopies_spec (w := w) (6 : Fin 62) 16 25 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 16 (ρ4 16 + 1 * ρ4 6) := ⟨_, rfl⟩; rw [← hρ5] at h5
  have h6 := addCopies_spec (w := w) (7 : Fin 62) 17 25 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 17 (ρ5 17 + 1 * ρ5 7) := ⟨_, rfl⟩; rw [← hρ6] at h6
  have h7 := addCopies_spec (w := w) (9 : Fin 62) 18 25 (by decide) (by decide) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 18 (ρ6 18 + 1 * ρ6 9) := ⟨_, rfl⟩; rw [← hρ7] at h7
  have h8 := addIncs_spec (w := w) (18 : Fin 62) 3 ρ7 pos
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 18 (ρ7 18 + 3) := ⟨_, rfl⟩; rw [← hρ8] at h8
  have h1_1 : ρ1 1 = ρ 1 := by rw [hρ1, setR62_ne (by decide)]
  have h2_2 : ρ2 2 = ρ 2 := by rw [hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_9 : ρ3 9 = ρ 9 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h4_6 : ρ4 6 = ρ 6 := by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h5_7 : ρ5 7 = ρ 7 := by rw [hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h6_9 : ρ6 9 = ρ 9 := by rw [hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h8_12 : ρ8 12 = ρ 0 := by
    rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR_same, hz 12 (by decide)]; omega
  have h8_13 : ρ8 13 = ρ 1 := by
    rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR_same, h1_1, hρ1, setR62_ne (by decide), hz 13 (by decide)]; omega
  have h8_14 : ρ8 14 = ρ 2 := by
    rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR_same, h2_2,
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 14 (by decide)]; omega
  have h8_15 : ρ8 15 = ρ 9 := by
    rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR_same, h3_9,
        hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 15 (by decide)]; omega
  have h8_16 : ρ8 16 = ρ 6 := by
    rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR_same, h4_6, hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 16 (by decide)]; omega
  have h8_17 : ρ8 17 = ρ 7 := by
    rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR_same, h5_7,
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 17 (by decide)]; omega
  have h8_18 : ρ8 18 = ρ 9 + 3 := by
    rw [hρ8, setR_same, hρ7, setR_same, h6_9, hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide),
        hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide),
        hρ1, setR62_ne (by decide), hz 18 (by decide)]; omega
  have h8_z19 : ZeroFrom 19 ρ8 := fun i hi => by
    rw [hρ8, setR62_ne (by omega), hρ7, setR62_ne (by omega), hρ6, setR62_ne (by omega),
        hρ5, setR62_ne (by omega), hρ4, setR62_ne (by omega), hρ3, setR62_ne (by omega),
        hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]
    exact hz i (by omega)
  let σ8 : Regs 49 := fun i => ρ8 (liftReg (by decide : 49 ≤ 61) i)
  let τ8 : Regs 37 := fun i => σ8 (shiftReg 12 37 i)
  have hτ_0 : τ8 0 = ρ 0 := h8_12
  have hτ_1 : τ8 1 = ρ 1 := h8_13
  have hτ_2 : τ8 2 = ρ 2 := h8_14
  have hτ_3 : τ8 3 = ρ 9 := h8_15
  have hτ_4 : τ8 4 = ρ 6 := h8_16
  have hτ_5 : τ8 5 = ρ 7 := h8_17
  have hτ_6 : τ8 6 = ρ 9 + 3 := h8_18
  have hτ_z8 : ZeroFrom 8 τ8 := fun i hi => h8_z19 ⟨12 + i.val, by omega⟩ (by show 19 ≤ 12 + i.val; omega)
  have h9'' := emitEvenOrGcdWitnessAt_spec (m := m) (w := w) 0 1 2 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    τ8 pos hτ_z8
    (by rw [hτ_5, hτ_4, hW1eq])
    (by rw [hτ_4]; exact hW2)
    (by rw [hτ_0, hτ_4]; exact hNm)
    (by rw [hτ_1, hτ_4]; exact hKm)
    (by rw [hτ_2, hτ_4]; exact hAm)
    (by rw [hτ_6, hτ_4]; exact hPm)
    (by rw [hτ_3]; unfold ppuOffF1 at hF1m; omega)
    (by rw [hτ_0, hτ_4, hτ_6]; exact hNP)
    (by rw [hτ_1, hτ_4, hτ_6]; exact hKP)
    (by rw [hτ_2, hτ_4, hτ_6]; exact hAP)
    (by rw [hτ_3, hτ_6]; left; omega)
  rw [hτ_0, hτ_1, hτ_2, hτ_3, hτ_4, hτ_6] at h9''
  have h9' := runs_shiftStmt12_self h9''
  have h9 := runs_liftStmt_self (by decide : 49 ≤ 61) h9' ρ8 (fun _ => rfl)
  have h10 := zeroReg_spec (w := w) (18 : Fin 62) (ρ 9 + 3) ρ8 pos h8_18
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 18 0 := ⟨_, rfl⟩; rw [← hρ9] at h10
  have h9_17 : ρ9 17 = ρ 7 := by rw [hρ9, setR62_ne (by decide), h8_17]
  have h11 := zeroReg_spec (w := w) (17 : Fin 62) (ρ 7) ρ9 pos h9_17
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 17 0 := ⟨_, rfl⟩; rw [← hρ10] at h11
  have h10_16 : ρ10 16 = ρ 6 := by rw [hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), h8_16]
  have h12 := zeroReg_spec (w := w) (16 : Fin 62) (ρ 6) ρ10 pos h10_16
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 16 0 := ⟨_, rfl⟩; rw [← hρ11] at h12
  have h11_15 : ρ11 15 = ρ 9 := by rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), h8_15]
  have h13 := zeroReg_spec (w := w) (15 : Fin 62) (ρ 9) ρ11 pos h11_15
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 15 0 := ⟨_, rfl⟩; rw [← hρ12] at h13
  have h12_14 : ρ12 14 = ρ 2 := by rw [hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), h8_14]
  have h14 := zeroReg_spec (w := w) (14 : Fin 62) (ρ 2) ρ12 pos h12_14
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 14 0 := ⟨_, rfl⟩; rw [← hρ13] at h14
  have h13_13 : ρ13 13 = ρ 1 := by rw [hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), h8_13]
  have h15 := zeroReg_spec (w := w) (13 : Fin 62) (ρ 1) ρ13 pos h13_13
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR ρ13 13 0 := ⟨_, rfl⟩; rw [← hρ14] at h15
  have h14_12 : ρ14 12 = ρ 0 := by rw [hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), h8_12]
  have h16 := zeroReg_spec (w := w) (12 : Fin 62) (ρ 0) ρ14 pos h14_12
  have hfin : setR ρ14 12 0 = ρ := by
    funext j
    by_cases hj : 12 ≤ j.val ∧ j.val ≤ 18
    · rcases hj with ⟨hj1, hj2⟩
      by_cases h12 : j.val = 12
      · have : j = 12 := Fin.ext h12; subst this; rw [setR_same, hz 12 (by decide)]
      · by_cases h13 : j.val = 13
        · have : j = 13 := Fin.ext h13; subst this; rw [setR62_ne (by decide), hρ14, setR_same, hz 13 (by decide)]
        · by_cases h14 : j.val = 14
          · have : j = 14 := Fin.ext h14; subst this; rw [setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR_same, hz 14 (by decide)]
          · by_cases h15 : j.val = 15
            · have : j = 15 := Fin.ext h15; subst this; rw [setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR_same, hz 15 (by decide)]
            · by_cases h16 : j.val = 16
              · have : j = 16 := Fin.ext h16; subst this; rw [setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR_same, hz 16 (by decide)]
              · by_cases h17 : j.val = 17
                · have : j = 17 := Fin.ext h17; subst this; rw [setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR_same, hz 17 (by decide)]
                · have h18 : j.val = 18 := by omega
                  have : j = 18 := Fin.ext h18; subst this; rw [setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR_same, hz 18 (by decide)]
    · have hne : ∀ k : Nat, 12 ≤ k → k ≤ 18 → k ≠ j.val := fun k hk1 hk2 heq => hj ⟨heq ▸ hk1, heq ▸ hk2⟩
      rw [setR62_ne (hne 12 (by decide) (by decide)), hρ14,
          setR62_ne (hne 13 (by decide) (by decide)), hρ13,
          setR62_ne (hne 14 (by decide) (by decide)), hρ12,
          setR62_ne (hne 15 (by decide) (by decide)), hρ11,
          setR62_ne (hne 16 (by decide) (by decide)), hρ10,
          setR62_ne (hne 17 (by decide) (by decide)), hρ9,
          setR62_ne (hne 18 (by decide) (by decide)), hρ8,
          setR62_ne (hne 18 (by decide) (by decide)), hρ7,
          setR62_ne (hne 18 (by decide) (by decide)), hρ6,
          setR62_ne (hne 17 (by decide) (by decide)), hρ5,
          setR62_ne (hne 16 (by decide) (by decide)), hρ4,
          setR62_ne (hne 15 (by decide) (by decide)), hρ3,
          setR62_ne (hne 14 (by decide) (by decide)), hρ2,
          setR62_ne (hne 13 (by decide) (by decide)), hρ1,
          setR62_ne (hne 12 (by decide) (by decide))]
  rw [hfin] at h16
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 (runs_seq h6
    (runs_seq h7 (runs_seq h8 (runs_seq h9 (runs_seq h10 (runs_seq h11 (runs_seq h12
    (runs_seq h13 (runs_seq h14 (runs_seq h15 h16))))))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (evenOrGcdWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 9) (ρ 6) (ρ 9 + 3))) =
      encodeQuantumGates (compile m (evenOrGcdWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 9 + ppuOffF1) (ρ 6) (ρ 9 + ppuOffWork))) := by
    unfold ppuOffF1 ppuOffWork; simp only [Nat.add_zero]
  rw [hout] at hseq
  unfold ppuEvenOrGcd61 call49On61
  refine runs_mono ?_ hseq
  rw [h1_1, h2_2, h3_9, h4_6, h5_7, h6_9]
  have hPm' : ρ 9 + 3 ≤ m := by unfold ppuOffWork at hPm; omega
  exact ppuEog_cost_le _ m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Verified state-preserving spec for `ppuMid61` on the `0..9` (`ZeroFrom 10`) frame. -/
theorem ppuMid61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hOm : ρ 5 < m) (hPm : ρ 9 + 6 ≤ m)
    (hOP : ρ 5 < ρ 9 ∨ ρ 9 + 6 ≤ ρ 5) :
    Runs w ppuMid61 ρ pos ρ pos (4000 * m + 1100)
      (encodeQuantumGates (compile m ([AG.x (ρ 5)] ++ isZeroG (ρ 9) (ρ 5) 3 (ρ 9 + ppuOffWork)))) := by
  let σ0 : Regs 25 := fun i => ρ (liftReg (by decide : 25 ≤ 61) i)
  have h1' := emitXOff_spec (m := m) (w := w) 5 (by decide) 0 σ0 pos
    (fun i hi => hz ⟨i.val, by omega⟩ (by show 10 ≤ i.val; omega))
    (by show ρ 5 + 0 < m; omega)
  have hσ0_5 : σ0 5 = ρ 5 := rfl
  rw [hσ0_5, Nat.add_zero] at h1'
  have h1 : Runs w (call25On61 (emitXOff 5 0)) ρ pos ρ pos (162 * m + 50)
      (encodeQuantumGates (compile m [AG.x (ρ 5)])) :=
    runs_liftStmt_self (by decide : 25 ≤ 61) h1' ρ (fun _ => rfl)
  have h2 := addIncs_spec (w := w) (10 : Fin 62) 3 ρ pos
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 10 (ρ 10 + 3) := ⟨_, rfl⟩; rw [← hρ1] at h2
  have h3 := addCopies_spec (w := w) (9 : Fin 62) 11 15 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR62_ne (by decide)]; exact hz 15 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 11 (ρ1 11 + 1 * ρ1 9) := ⟨_, rfl⟩; rw [← hρ2] at h3
  have h4 := addIncs_spec (w := w) (11 : Fin 62) 3 ρ2 pos
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 11 (ρ2 11 + 3) := ⟨_, rfl⟩; rw [← hρ3] at h4
  have h1_9 : ρ1 9 = ρ 9 := by rw [hρ1, setR62_ne (by decide)]
  have h3_5 : ρ3 5 = ρ 5 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_9 : ρ3 9 = ρ 9 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), h1_9]
  have h3_10 : ρ3 10 = 3 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR_same, hz 10 (by decide)]
  have h3_11 : ρ3 11 = ρ 9 + 3 := by
    rw [hρ3, setR_same, hρ2, setR_same, h1_9, hρ1, setR62_ne (by decide), hz 11 (by decide)]; omega
  have h3_z14 : ZeroFrom 14 ρ3 := fun i hi => by
    rw [hρ3, setR62_ne (by omega), hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]
    exact hz i (by omega)
  let σ3 : Regs 25 := fun i => ρ3 (liftReg (by decide : 25 ≤ 61) i)
  have h5' := emitIsZeroAt_spec (m := m) (w := w) 9 5 10 11
    (by decide) (by decide) (by decide) (by decide) σ3 pos
    (fun i hi => h3_z14 ⟨i.val, by omega⟩ (by show 14 ≤ i.val; omega))
    (by show 1 ≤ ρ3 10; omega)
    (by show ρ3 9 + ρ3 10 ≤ m; omega)
    (by show ρ3 11 + ρ3 10 ≤ m; omega)
    (by show ρ3 5 < m; omega)
    (by show ρ3 9 + ρ3 10 ≤ ρ3 11 ∨ ρ3 11 + ρ3 10 ≤ ρ3 9; left; omega)
    (by show ρ3 11 + (ρ3 10 - 1) ≠ ρ3 5; omega)
  have hσ3_5 : σ3 5 = ρ 5 := h3_5
  have hσ3_9 : σ3 9 = ρ 9 := h3_9
  have hσ3_10 : σ3 10 = 3 := h3_10
  have hσ3_11 : σ3 11 = ρ 9 + 3 := h3_11
  rw [hσ3_5, hσ3_9, hσ3_10, hσ3_11] at h5'
  have h5 : Runs w (call25On61 (emitIsZeroAt 9 5 10 11)) ρ3 pos ρ3 pos
      (3 * (768 * m + 120) + 1500 * m + 600)
      (encodeQuantumGates (compile m (isZeroG (ρ 9) (ρ 5) 3 (ρ 9 + 3)))) :=
    runs_liftStmt_self (by decide : 25 ≤ 61) h5' ρ3 (fun _ => rfl)
  have h6 := zeroReg_spec (w := w) (11 : Fin 62) (ρ 9 + 3) ρ3 pos h3_11
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 11 0 := ⟨_, rfl⟩; rw [← hρ4] at h6
  have h4_10 : ρ4 10 = 3 := by rw [hρ4, setR62_ne (by decide), h3_10]
  have h7 := zeroReg_spec (w := w) (10 : Fin 62) 3 ρ4 pos h4_10
  have hfin : setR ρ4 10 0 = ρ := by
    funext j
    by_cases hj10 : j.val = 10
    · have : j = 10 := Fin.ext hj10; subst this; rw [setR_same, hz 10 (by decide)]
    · by_cases hj11 : j.val = 11
      · have : j = 11 := Fin.ext hj11; subst this; rw [setR62_ne (by decide), hρ4, setR_same, hz 11 (by decide)]
      · rw [setR62_ne (by omega), hρ4, setR62_ne (by omega), hρ3, setR62_ne (by omega),
            hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]
  rw [hfin] at h7
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 (runs_seq h6 h7)))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ 5)]) ++
      encodeQuantumGates (compile m (isZeroG (ρ 9) (ρ 5) 3 (ρ 9 + 3))) =
      encodeQuantumGates (compile m ([AG.x (ρ 5)] ++ isZeroG (ρ 9) (ρ 5) 3 (ρ 9 + ppuOffWork))) := by
    unfold ppuOffWork
    rw [encodeQuantumGates_compile_append]
  rw [hout] at hseq
  unfold ppuMid61
  refine runs_mono ?_ hseq
  rw [h1_9]
  omega

/-- Verified state-preserving spec for `ppuCfSweep61` on the `0..9` (`ZeroFrom 10`) frame. -/
theorem ppuCfSweep61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hW1eq : ρ 7 = ρ 6 + 1) (hWpos : 1 ≤ ρ 6) (hTpos : 1 ≤ ρ 8)
    (hNm : ρ 0 + (ρ 6 + 1) ≤ m) (hKm : ρ 1 + (ρ 6 + 1) ≤ m) (hAm : ρ 2 + (ρ 6 + 1) ≤ m)
    (hCm : ρ 3 + (ρ 6 + 1) ≤ m) (hQm : ρ 4 + (ρ 6 + 1) ≤ m)
    (hF3m : ρ 9 + ppuOffF3 < m)
    (hPm : (ρ 9 + ppuOffWork) + cfSweepSize (ρ 6) (ρ 8) ≤ m) (hTm : ρ 8 ≤ m)
    (hNP : Out (ρ 0) (ρ 6 + 1) (ρ 9 + ppuOffWork) (cfSweepSize (ρ 6) (ρ 8)))
    (hKP : Out (ρ 1) (ρ 6 + 1) (ρ 9 + ppuOffWork) (cfSweepSize (ρ 6) (ρ 8)))
    (hAP : Out (ρ 2) (ρ 6 + 1) (ρ 9 + ppuOffWork) (cfSweepSize (ρ 6) (ρ 8)))
    (hCP : Out (ρ 3) (ρ 6 + 1) (ρ 9 + ppuOffWork) (cfSweepSize (ρ 6) (ρ 8)))
    (hQP : Out (ρ 4) (ρ 6 + 1) (ρ 9 + ppuOffWork) (cfSweepSize (ρ 6) (ρ 8))) :
    Runs w ppuCfSweep61 ρ pos ρ pos
      (ρ 8 * (2 * cfStepCost (ρ 6) (ρ 8) m + 768 * m + 140) + 2550 * m + 1400)
      (encodeQuantumGates (compile m
        (cfSweepWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 9 + ppuOffF3) (ρ 6) (ρ 8) (ρ 9 + ppuOffWork)))) := by
  have h1 := addCopies_spec (w := w) (9 : Fin 62) 10 15 (by decide) (by decide) (by decide) 1 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 10 (ρ 10 + 1 * ρ 9) := ⟨_, rfl⟩; rw [← hρ1] at h1
  have h2 := addIncs_spec (w := w) (10 : Fin 62) 3 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 10 (ρ1 10 + 3) := ⟨_, rfl⟩; rw [← hρ2] at h2
  have h3 := addIncs_spec (w := w) (9 : Fin 62) 2 ρ2 pos
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 9 (ρ2 9 + 2) := ⟨_, rfl⟩; rw [← hρ3] at h3
  have h3_0 : ρ3 0 = ρ 0 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_1 : ρ3 1 = ρ 1 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_2 : ρ3 2 = ρ 2 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_3 : ρ3 3 = ρ 3 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_4 : ρ3 4 = ρ 4 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_6 : ρ3 6 = ρ 6 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_7 : ρ3 7 = ρ 7 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_8 : ρ3 8 = ρ 8 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_9 : ρ3 9 = ρ 9 + 2 := by
    rw [hρ3, setR_same, hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_10 : ρ3 10 = ρ 9 + 3 := by
    rw [hρ3, setR62_ne (by decide), hρ2, setR_same, hρ1, setR_same, hz 10 (by decide)]; omega
  have h3_z11 : ZeroFrom 11 ρ3 := fun i hi => by
    rw [hρ3, setR62_ne (by omega), hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]
    exact hz i (by omega)
  have h4 := emitCfSweepWitnessAt_spec (m := m) (w := w) 0 1 2 3 4 9 6 7 8 10
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ3 pos h3_z11
    (by rw [h3_7, h3_6, hW1eq]) (by rw [h3_6]; exact hWpos) (by rw [h3_8]; exact hTpos)
    (by rw [h3_0, h3_6]; exact hNm) (by rw [h3_1, h3_6]; exact hKm) (by rw [h3_2, h3_6]; exact hAm)
    (by rw [h3_3, h3_6]; exact hCm) (by rw [h3_4, h3_6]; exact hQm)
    (by rw [h3_9]; exact hF3m)
    (by rw [h3_10, h3_6, h3_8]; exact hPm) (by rw [h3_8]; exact hTm)
    (by rw [h3_0, h3_6, h3_8, h3_10]; exact hNP)
    (by rw [h3_1, h3_6, h3_8, h3_10]; exact hKP)
    (by rw [h3_2, h3_6, h3_8, h3_10]; exact hAP)
    (by rw [h3_3, h3_6, h3_8, h3_10]; exact hCP)
    (by rw [h3_4, h3_6, h3_8, h3_10]; exact hQP)
    (by rw [h3_9, h3_10]; left; omega)
  rw [h3_0, h3_1, h3_2, h3_3, h3_4, h3_6, h3_8, h3_9, h3_10] at h4
  have h5 := zeroReg_spec (w := w) (10 : Fin 62) (ρ 9 + 3) ρ3 pos h3_10
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 10 0 := ⟨_, rfl⟩; rw [← hρ4] at h5
  have h6 : Runs w (.dec (9 : Fin 62)) ρ4 pos (setR ρ4 9 (ρ4 9 - 1)) pos 2 [] :=
    ⟨2, Nat.le_refl _, Exec.dec 9 ρ4 pos⟩
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 9 (ρ4 9 - 1) := ⟨_, rfl⟩; rw [← hρ5] at h6
  have h7 : Runs w (.dec (9 : Fin 62)) ρ5 pos (setR ρ5 9 (ρ5 9 - 1)) pos 2 [] :=
    ⟨2, Nat.le_refl _, Exec.dec 9 ρ5 pos⟩
  have hfin : setR ρ5 9 (ρ5 9 - 1) = ρ := by
    funext j
    by_cases hj9 : j.val = 9
    · have : j = 9 := Fin.ext hj9; subst this
      rw [setR_same, hρ5, setR_same, hρ4, setR62_ne (by decide), h3_9]; omega
    · by_cases hj10 : j.val = 10
      · have : j = 10 := Fin.ext hj10; subst this
        rw [setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR_same, hz 10 (by decide)]
      · rw [setR62_ne (by omega), hρ5, setR62_ne (by omega), hρ4, setR62_ne (by omega),
            hρ3, setR62_ne (by omega), hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]
  rw [hfin] at h7
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 (runs_seq h6 h7)))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (cfSweepWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 9 + 2) (ρ 6) (ρ 8) (ρ 9 + 3))) =
      encodeQuantumGates (compile m (cfSweepWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 9 + ppuOffF3) (ρ 6) (ρ 8) (ρ 9 + ppuOffWork))) := rfl
  rw [hout] at hseq
  unfold ppuCfSweep61
  refine runs_mono ?_ hseq
  unfold ppuOffWork at hPm
  omega

/-! ## 7. Reverse lifted components: `ppuEvenOrGcdRev61_spec`, `ppuCfSweepRev61_spec` -/

/-- Lifted reverse `emitEvenOrGcdWitnessRevAt` for `(evenOrGcdWitnessG ...).reverse`, flag `f1 = p + 0`, scratch `work = p + 3`.
    Preserves `0..9` and `ZeroFrom 10`. -/
private def ppuEvenOrGcdRev61 : Stmt 61 :=
  .seq (addCopies 0 12 25 1)
  (.seq (addCopies 1 13 25 1)
  (.seq (addCopies 2 14 25 1)
  (.seq (addCopies 9 15 25 1)
  (.seq (addCopies 6 16 25 1)
  (.seq (addCopies 7 17 25 1)
  (.seq (addCopies 9 18 25 1)
  (.seq (addIncs 18 3)
  (.seq (call49On61 (shiftStmt 12 (emitEvenOrGcdWitnessRevAt 0 1 2 3 4 5 6)))
  (.seq (zeroReg 18)
  (.seq (zeroReg 17)
  (.seq (zeroReg 16)
  (.seq (zeroReg 15)
  (.seq (zeroReg 14)
  (.seq (zeroReg 13)
        (zeroReg 12)))))))))))))))

/-- Verified state-preserving spec for `ppuEvenOrGcdRev61` on the `0..9` (`ZeroFrom 10`) frame. -/
theorem ppuEvenOrGcdRev61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hW1eq : ρ 7 = ρ 6 + 1) (hW2 : 2 ≤ ρ 6)
    (hNm : ρ 0 + (ρ 6 + 1) ≤ m) (hKm : ρ 1 + (ρ 6 + 1) ≤ m)
    (hAm : ρ 2 + (ρ 6 + 1) ≤ m)
    (hPm : (ρ 9 + ppuOffWork) + evenOrGcdSize (ρ 6) ≤ m)
    (hF1m : ρ 9 + ppuOffF1 < m)
    (hNP : Out (ρ 0) (ρ 6 + 1) (ρ 9 + ppuOffWork) (evenOrGcdSize (ρ 6)))
    (hKP : Out (ρ 1) (ρ 6 + 1) (ρ 9 + ppuOffWork) (evenOrGcdSize (ρ 6)))
    (hAP : Out (ρ 2) (ρ 6 + 1) (ρ 9 + ppuOffWork) (evenOrGcdSize (ρ 6))) :
    Runs w ppuEvenOrGcdRev61 ρ pos ρ pos
      ((ρ 6 + 1) * ((ρ 6 + 1) * ((ρ 6 + 1) * (195072 * m + 33648) + 269120 * m + 132380) +
        292896 * m + 167200) + 90210 * m + 49230)
      (encodeQuantumGates (compile m
        (evenOrGcdWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 9 + ppuOffF1) (ρ 6) (ρ 9 + ppuOffWork)).reverse)) := by
  have h1 := addCopies_spec (w := w) (0 : Fin 62) 12 25 (by decide) (by decide) (by decide) 1 ρ pos (hz 25 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 12 (ρ 12 + 1 * ρ 0) := ⟨_, rfl⟩; rw [← hρ1] at h1
  have h2 := addCopies_spec (w := w) (1 : Fin 62) 13 25 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 13 (ρ1 13 + 1 * ρ1 1) := ⟨_, rfl⟩; rw [← hρ2] at h2
  have h3 := addCopies_spec (w := w) (2 : Fin 62) 14 25 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 14 (ρ2 14 + 1 * ρ2 2) := ⟨_, rfl⟩; rw [← hρ3] at h3
  have h4 := addCopies_spec (w := w) (9 : Fin 62) 15 25 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 15 (ρ3 15 + 1 * ρ3 9) := ⟨_, rfl⟩; rw [← hρ4] at h4
  have h5 := addCopies_spec (w := w) (6 : Fin 62) 16 25 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 16 (ρ4 16 + 1 * ρ4 6) := ⟨_, rfl⟩; rw [← hρ5] at h5
  have h6 := addCopies_spec (w := w) (7 : Fin 62) 17 25 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 17 (ρ5 17 + 1 * ρ5 7) := ⟨_, rfl⟩; rw [← hρ6] at h6
  have h7 := addCopies_spec (w := w) (9 : Fin 62) 18 25 (by decide) (by decide) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 18 (ρ6 18 + 1 * ρ6 9) := ⟨_, rfl⟩; rw [← hρ7] at h7
  have h8 := addIncs_spec (w := w) (18 : Fin 62) 3 ρ7 pos
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 18 (ρ7 18 + 3) := ⟨_, rfl⟩; rw [← hρ8] at h8
  have h1_1 : ρ1 1 = ρ 1 := by rw [hρ1, setR62_ne (by decide)]
  have h2_2 : ρ2 2 = ρ 2 := by rw [hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_9 : ρ3 9 = ρ 9 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h4_6 : ρ4 6 = ρ 6 := by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h5_7 : ρ5 7 = ρ 7 := by rw [hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h6_9 : ρ6 9 = ρ 9 := by rw [hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h8_12 : ρ8 12 = ρ 0 := by
    rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR_same, hz 12 (by decide)]; omega
  have h8_13 : ρ8 13 = ρ 1 := by
    rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR_same, h1_1, hρ1, setR62_ne (by decide), hz 13 (by decide)]; omega
  have h8_14 : ρ8 14 = ρ 2 := by
    rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR_same, h2_2,
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 14 (by decide)]; omega
  have h8_15 : ρ8 15 = ρ 9 := by
    rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR_same, h3_9,
        hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 15 (by decide)]; omega
  have h8_16 : ρ8 16 = ρ 6 := by
    rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR_same, h4_6, hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 16 (by decide)]; omega
  have h8_17 : ρ8 17 = ρ 7 := by
    rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR_same, h5_7,
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 17 (by decide)]; omega
  have h8_18 : ρ8 18 = ρ 9 + 3 := by
    rw [hρ8, setR_same, hρ7, setR_same, h6_9, hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide),
        hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide),
        hρ1, setR62_ne (by decide), hz 18 (by decide)]; omega
  have h8_z19 : ZeroFrom 19 ρ8 := fun i hi => by
    rw [hρ8, setR62_ne (by omega), hρ7, setR62_ne (by omega), hρ6, setR62_ne (by omega),
        hρ5, setR62_ne (by omega), hρ4, setR62_ne (by omega), hρ3, setR62_ne (by omega),
        hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]
    exact hz i (by omega)
  let σ8 : Regs 49 := fun i => ρ8 (liftReg (by decide : 49 ≤ 61) i)
  let τ8 : Regs 37 := fun i => σ8 (shiftReg 12 37 i)
  have hτ_0 : τ8 0 = ρ 0 := h8_12
  have hτ_1 : τ8 1 = ρ 1 := h8_13
  have hτ_2 : τ8 2 = ρ 2 := h8_14
  have hτ_3 : τ8 3 = ρ 9 := h8_15
  have hτ_4 : τ8 4 = ρ 6 := h8_16
  have hτ_5 : τ8 5 = ρ 7 := h8_17
  have hτ_6 : τ8 6 = ρ 9 + 3 := h8_18
  have hτ_z8 : ZeroFrom 8 τ8 := fun i hi => h8_z19 ⟨12 + i.val, by omega⟩ (by show 19 ≤ 12 + i.val; omega)
  have h9'' := emitEvenOrGcdWitnessRevAt_spec (m := m) (w := w) 0 1 2 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    τ8 pos hτ_z8
    (by rw [hτ_5, hτ_4, hW1eq])
    (by rw [hτ_4]; exact hW2)
    (by rw [hτ_0, hτ_4]; exact hNm)
    (by rw [hτ_1, hτ_4]; exact hKm)
    (by rw [hτ_2, hτ_4]; exact hAm)
    (by rw [hτ_6, hτ_4]; exact hPm)
    (by rw [hτ_3]; unfold ppuOffF1 at hF1m; omega)
    (by rw [hτ_0, hτ_4, hτ_6]; exact hNP)
    (by rw [hτ_1, hτ_4, hτ_6]; exact hKP)
    (by rw [hτ_2, hτ_4, hτ_6]; exact hAP)
    (by rw [hτ_3, hτ_6]; left; omega)
  rw [hτ_0, hτ_1, hτ_2, hτ_3, hτ_4, hτ_6] at h9''
  have h9' := runs_shiftStmt12_self h9''
  have h9 := runs_liftStmt_self (by decide : 49 ≤ 61) h9' ρ8 (fun _ => rfl)
  have h10 := zeroReg_spec (w := w) (18 : Fin 62) (ρ 9 + 3) ρ8 pos h8_18
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 18 0 := ⟨_, rfl⟩; rw [← hρ9] at h10
  have h9_17 : ρ9 17 = ρ 7 := by rw [hρ9, setR62_ne (by decide), h8_17]
  have h11 := zeroReg_spec (w := w) (17 : Fin 62) (ρ 7) ρ9 pos h9_17
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 17 0 := ⟨_, rfl⟩; rw [← hρ10] at h11
  have h10_16 : ρ10 16 = ρ 6 := by rw [hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), h8_16]
  have h12 := zeroReg_spec (w := w) (16 : Fin 62) (ρ 6) ρ10 pos h10_16
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 16 0 := ⟨_, rfl⟩; rw [← hρ11] at h12
  have h11_15 : ρ11 15 = ρ 9 := by rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), h8_15]
  have h13 := zeroReg_spec (w := w) (15 : Fin 62) (ρ 9) ρ11 pos h11_15
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 15 0 := ⟨_, rfl⟩; rw [← hρ12] at h13
  have h12_14 : ρ12 14 = ρ 2 := by rw [hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), h8_14]
  have h14 := zeroReg_spec (w := w) (14 : Fin 62) (ρ 2) ρ12 pos h12_14
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 14 0 := ⟨_, rfl⟩; rw [← hρ13] at h14
  have h13_13 : ρ13 13 = ρ 1 := by rw [hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), h8_13]
  have h15 := zeroReg_spec (w := w) (13 : Fin 62) (ρ 1) ρ13 pos h13_13
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR ρ13 13 0 := ⟨_, rfl⟩; rw [← hρ14] at h15
  have h14_12 : ρ14 12 = ρ 0 := by rw [hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), h8_12]
  have h16 := zeroReg_spec (w := w) (12 : Fin 62) (ρ 0) ρ14 pos h14_12
  have hfin : setR ρ14 12 0 = ρ := by
    funext j
    by_cases hj : 12 ≤ j.val ∧ j.val ≤ 18
    · rcases hj with ⟨hj1, hj2⟩
      by_cases h12 : j.val = 12
      · have : j = 12 := Fin.ext h12; subst this; rw [setR_same, hz 12 (by decide)]
      · by_cases h13 : j.val = 13
        · have : j = 13 := Fin.ext h13; subst this; rw [setR62_ne (by decide), hρ14, setR_same, hz 13 (by decide)]
        · by_cases h14 : j.val = 14
          · have : j = 14 := Fin.ext h14; subst this; rw [setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR_same, hz 14 (by decide)]
          · by_cases h15 : j.val = 15
            · have : j = 15 := Fin.ext h15; subst this; rw [setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR_same, hz 15 (by decide)]
            · by_cases h16 : j.val = 16
              · have : j = 16 := Fin.ext h16; subst this; rw [setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR_same, hz 16 (by decide)]
              · by_cases h17 : j.val = 17
                · have : j = 17 := Fin.ext h17; subst this; rw [setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR_same, hz 17 (by decide)]
                · have h18 : j.val = 18 := by omega
                  have : j = 18 := Fin.ext h18; subst this; rw [setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR_same, hz 18 (by decide)]
    · have hne : ∀ k : Nat, 12 ≤ k → k ≤ 18 → k ≠ j.val := fun k hk1 hk2 heq => hj ⟨heq ▸ hk1, heq ▸ hk2⟩
      rw [setR62_ne (hne 12 (by decide) (by decide)), hρ14,
          setR62_ne (hne 13 (by decide) (by decide)), hρ13,
          setR62_ne (hne 14 (by decide) (by decide)), hρ12,
          setR62_ne (hne 15 (by decide) (by decide)), hρ11,
          setR62_ne (hne 16 (by decide) (by decide)), hρ10,
          setR62_ne (hne 17 (by decide) (by decide)), hρ9,
          setR62_ne (hne 18 (by decide) (by decide)), hρ8,
          setR62_ne (hne 18 (by decide) (by decide)), hρ7,
          setR62_ne (hne 18 (by decide) (by decide)), hρ6,
          setR62_ne (hne 17 (by decide) (by decide)), hρ5,
          setR62_ne (hne 16 (by decide) (by decide)), hρ4,
          setR62_ne (hne 15 (by decide) (by decide)), hρ3,
          setR62_ne (hne 14 (by decide) (by decide)), hρ2,
          setR62_ne (hne 13 (by decide) (by decide)), hρ1,
          setR62_ne (hne 12 (by decide) (by decide))]
  rw [hfin] at h16
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 (runs_seq h6
    (runs_seq h7 (runs_seq h8 (runs_seq h9 (runs_seq h10 (runs_seq h11 (runs_seq h12
    (runs_seq h13 (runs_seq h14 (runs_seq h15 h16))))))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (evenOrGcdWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 9) (ρ 6) (ρ 9 + 3)).reverse) =
      encodeQuantumGates (compile m (evenOrGcdWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 9 + ppuOffF1) (ρ 6) (ρ 9 + ppuOffWork)).reverse) := by
    unfold ppuOffF1 ppuOffWork; simp only [Nat.add_zero]
  rw [hout] at hseq
  unfold ppuEvenOrGcdRev61 call49On61
  refine runs_mono ?_ hseq
  rw [h1_1, h2_2, h3_9, h4_6, h5_7, h6_9]
  have hPm' : ρ 9 + 3 ≤ m := by unfold ppuOffWork at hPm; omega
  exact ppuEog_cost_le _ m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Reverse `emitCfSweepWitnessRevAt` for `(cfSweepWitnessG ...).reverse`, flag `f3 = p + 2`, scratch `work = p + 3`.
    Preserves `0..9` and `ZeroFrom 10`. -/
private def ppuCfSweepRev61 : Stmt 61 :=
  .seq (addCopies 9 10 15 1)
  (.seq (addIncs 10 3)
  (.seq (addIncs 9 2)
  (.seq (emitCfSweepWitnessRevAt 0 1 2 3 4 9 6 7 8 10)
  (.seq (zeroReg 10)
  (.seq (.dec 9)
        (.dec 9))))))

/-- Verified state-preserving spec for `ppuCfSweepRev61` on the `0..9` (`ZeroFrom 10`) frame. -/
theorem ppuCfSweepRev61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hW1eq : ρ 7 = ρ 6 + 1) (hWpos : 1 ≤ ρ 6) (hTpos : 1 ≤ ρ 8)
    (hNm : ρ 0 + (ρ 6 + 1) ≤ m) (hKm : ρ 1 + (ρ 6 + 1) ≤ m) (hAm : ρ 2 + (ρ 6 + 1) ≤ m)
    (hCm : ρ 3 + (ρ 6 + 1) ≤ m) (hQm : ρ 4 + (ρ 6 + 1) ≤ m)
    (hF3m : ρ 9 + ppuOffF3 < m)
    (hPm : (ρ 9 + ppuOffWork) + cfSweepSize (ρ 6) (ρ 8) ≤ m) (hTm : ρ 8 ≤ m)
    (hNP : Out (ρ 0) (ρ 6 + 1) (ρ 9 + ppuOffWork) (cfSweepSize (ρ 6) (ρ 8)))
    (hKP : Out (ρ 1) (ρ 6 + 1) (ρ 9 + ppuOffWork) (cfSweepSize (ρ 6) (ρ 8)))
    (hAP : Out (ρ 2) (ρ 6 + 1) (ρ 9 + ppuOffWork) (cfSweepSize (ρ 6) (ρ 8)))
    (hCP : Out (ρ 3) (ρ 6 + 1) (ρ 9 + ppuOffWork) (cfSweepSize (ρ 6) (ρ 8)))
    (hQP : Out (ρ 4) (ρ 6 + 1) (ρ 9 + ppuOffWork) (cfSweepSize (ρ 6) (ρ 8))) :
    Runs w ppuCfSweepRev61 ρ pos ρ pos
      (ρ 8 * (2 * cfStepCost (ρ 6) (ρ 8) m + 768 * m + 170) + 2550 * m + 1450)
      (encodeQuantumGates (compile m
        (cfSweepWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 9 + ppuOffF3) (ρ 6) (ρ 8) (ρ 9 + ppuOffWork)).reverse)) := by
  have h1 := addCopies_spec (w := w) (9 : Fin 62) 10 15 (by decide) (by decide) (by decide) 1 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 10 (ρ 10 + 1 * ρ 9) := ⟨_, rfl⟩; rw [← hρ1] at h1
  have h2 := addIncs_spec (w := w) (10 : Fin 62) 3 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 10 (ρ1 10 + 3) := ⟨_, rfl⟩; rw [← hρ2] at h2
  have h3 := addIncs_spec (w := w) (9 : Fin 62) 2 ρ2 pos
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 9 (ρ2 9 + 2) := ⟨_, rfl⟩; rw [← hρ3] at h3
  have h3_0 : ρ3 0 = ρ 0 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_1 : ρ3 1 = ρ 1 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_2 : ρ3 2 = ρ 2 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_3 : ρ3 3 = ρ 3 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_4 : ρ3 4 = ρ 4 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_6 : ρ3 6 = ρ 6 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_7 : ρ3 7 = ρ 7 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_8 : ρ3 8 = ρ 8 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_9 : ρ3 9 = ρ 9 + 2 := by
    rw [hρ3, setR_same, hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
  have h3_10 : ρ3 10 = ρ 9 + 3 := by
    rw [hρ3, setR62_ne (by decide), hρ2, setR_same, hρ1, setR_same, hz 10 (by decide)]; omega
  have h3_z11 : ZeroFrom 11 ρ3 := fun i hi => by
    rw [hρ3, setR62_ne (by omega), hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]
    exact hz i (by omega)
  have h4 := emitCfSweepWitnessRevAt_spec (m := m) (w := w) 0 1 2 3 4 9 6 7 8 10
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ3 pos h3_z11
    (by rw [h3_7, h3_6, hW1eq]) (by rw [h3_6]; exact hWpos) (by rw [h3_8]; exact hTpos)
    (by rw [h3_0, h3_6]; exact hNm) (by rw [h3_1, h3_6]; exact hKm) (by rw [h3_2, h3_6]; exact hAm)
    (by rw [h3_3, h3_6]; exact hCm) (by rw [h3_4, h3_6]; exact hQm)
    (by rw [h3_9]; exact hF3m)
    (by rw [h3_10, h3_6, h3_8]; exact hPm) (by rw [h3_8]; exact hTm)
    (by rw [h3_0, h3_6, h3_8, h3_10]; exact hNP)
    (by rw [h3_1, h3_6, h3_8, h3_10]; exact hKP)
    (by rw [h3_2, h3_6, h3_8, h3_10]; exact hAP)
    (by rw [h3_3, h3_6, h3_8, h3_10]; exact hCP)
    (by rw [h3_4, h3_6, h3_8, h3_10]; exact hQP)
    (by rw [h3_9, h3_10]; left; omega)
  rw [h3_0, h3_1, h3_2, h3_3, h3_4, h3_6, h3_8, h3_9, h3_10] at h4
  have h5 := zeroReg_spec (w := w) (10 : Fin 62) (ρ 9 + 3) ρ3 pos h3_10
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 10 0 := ⟨_, rfl⟩; rw [← hρ4] at h5
  have h6 : Runs w (.dec (9 : Fin 62)) ρ4 pos (setR ρ4 9 (ρ4 9 - 1)) pos 2 [] :=
    ⟨2, Nat.le_refl _, Exec.dec 9 ρ4 pos⟩
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 9 (ρ4 9 - 1) := ⟨_, rfl⟩; rw [← hρ5] at h6
  have h7 : Runs w (.dec (9 : Fin 62)) ρ5 pos (setR ρ5 9 (ρ5 9 - 1)) pos 2 [] :=
    ⟨2, Nat.le_refl _, Exec.dec 9 ρ5 pos⟩
  have hfin : setR ρ5 9 (ρ5 9 - 1) = ρ := by
    funext j
    by_cases hj9 : j.val = 9
    · have : j = 9 := Fin.ext hj9; subst this
      rw [setR_same, hρ5, setR_same, hρ4, setR62_ne (by decide), h3_9]; omega
    · by_cases hj10 : j.val = 10
      · have : j = 10 := Fin.ext hj10; subst this
        rw [setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR_same, hz 10 (by decide)]
      · rw [setR62_ne (by omega), hρ5, setR62_ne (by omega), hρ4, setR62_ne (by omega),
            hρ3, setR62_ne (by omega), hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]
  rw [hfin] at h7
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 (runs_seq h6 h7)))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (cfSweepWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 9 + 2) (ρ 6) (ρ 8) (ρ 9 + 3)).reverse) =
      encodeQuantumGates (compile m (cfSweepWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 9 + ppuOffF3) (ρ 6) (ρ 8) (ρ 9 + ppuOffWork)).reverse) := rfl
  rw [hout] at hseq
  unfold ppuCfSweepRev61
  refine runs_mono ?_ hseq
  unfold ppuOffWork at hPm
  omega



/-! ## 8. Full `Stmt 85` unified emitter & `emitShorPostProcUnifiedAt_spec` -/

private theorem setR86_ne {ρ : Regs 85} {a b : Fin 86} {v : Nat}
    (h : a.val ≠ b.val) : setR ρ a v b = ρ b :=
  setR_other _ _ (fun e => h (congrArg Fin.val e.symm))

/-- `emitPrimePowerWitnessAt85` writing flag `f2 = p + 1` with scratch `work = p + 3`.
    Preserves `0..9` and `ZeroFrom 10` on `Stmt 85`. -/
private def ppuPrimePower85 : Stmt 85 :=
  .seq (addCopies 9 10 15 1)
  (.seq (addIncs 10 1)
  (.seq (addCopies 9 11 15 1)
  (.seq (addIncs 11 3)
  (.seq (emitPrimePowerWitnessAt85 0 1 10 6 11)
  (.seq (zeroReg 11)
        (zeroReg 10))))))

/-- Verified state-preserving spec for `ppuPrimePower85` on the `0..9` (`ZeroFrom 10`) frame. -/
theorem ppuPrimePower85_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 85) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hW2 : 2 ≤ ρ 6)
    (hNm : ρ 0 + (ρ 6 + 1) ≤ m) (hKm : ρ 1 + (ρ 6 + 1) ≤ m)
    (hPm : (ρ 9 + ppuOffWork) + ppSweepSize (ρ 6) ≤ m)
    (hF2m : ρ 9 + ppuOffF2 < m)
    (hNP : Out (ρ 0) (ρ 6 + 1) (ρ 9 + ppuOffWork) (ppSweepSize (ρ 6)))
    (hKP : Out (ρ 1) (ρ 6 + 1) (ρ 9 + ppuOffWork) (ppSweepSize (ρ 6))) :
    Runs w ppuPrimePower85 ρ pos ρ pos
      (ppSweepAtCost (ρ 6) m + 100 * m + 100)
      (encodeQuantumGates (compile m
        (primePowerWitnessG (ρ 0) (ρ 1) (ρ 9 + ppuOffF2) (ρ 6) (ρ 9 + ppuOffWork)))) := by
  have h1 := addCopies_spec (w := w) (9 : Fin 86) 10 15 (by decide) (by decide) (by decide) 1 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 10 (ρ 10 + 1 * ρ 9) := ⟨_, rfl⟩; rw [← hρ1] at h1
  have h2 := addIncs_spec (w := w) (10 : Fin 86) 1 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 10 (ρ1 10 + 1) := ⟨_, rfl⟩; rw [← hρ2] at h2
  have h3 := addCopies_spec (w := w) (9 : Fin 86) 11 15 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR86_ne (by decide), hρ1, setR86_ne (by decide)]; exact hz 15 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 11 (ρ2 11 + 1 * ρ2 9) := ⟨_, rfl⟩; rw [← hρ3] at h3
  have h4 := addIncs_spec (w := w) (11 : Fin 86) 3 ρ3 pos
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 11 (ρ3 11 + 3) := ⟨_, rfl⟩; rw [← hρ4] at h4
  have h2_9 : ρ2 9 = ρ 9 := by rw [hρ2, setR86_ne (by decide), hρ1, setR86_ne (by decide)]
  have h4_0 : ρ4 0 = ρ 0 := by rw [hρ4, setR86_ne (by decide), hρ3, setR86_ne (by decide), hρ2, setR86_ne (by decide), hρ1, setR86_ne (by decide)]
  have h4_1 : ρ4 1 = ρ 1 := by rw [hρ4, setR86_ne (by decide), hρ3, setR86_ne (by decide), hρ2, setR86_ne (by decide), hρ1, setR86_ne (by decide)]
  have h4_6 : ρ4 6 = ρ 6 := by rw [hρ4, setR86_ne (by decide), hρ3, setR86_ne (by decide), hρ2, setR86_ne (by decide), hρ1, setR86_ne (by decide)]
  have h4_10 : ρ4 10 = ρ 9 + 1 := by
    rw [hρ4, setR86_ne (by decide), hρ3, setR86_ne (by decide), hρ2, setR_same, hρ1, setR_same, hz 10 (by decide)]; omega
  have h4_11 : ρ4 11 = ρ 9 + 3 := by
    rw [hρ4, setR_same, hρ3, setR_same, h2_9, hρ2, setR86_ne (by decide), hρ1, setR86_ne (by decide), hz 11 (by decide)]; omega
  have h4_z12 : ZeroFrom 12 ρ4 := fun i hi => by
    rw [hρ4, setR86_ne (by omega), hρ3, setR86_ne (by omega), hρ2, setR86_ne (by omega), hρ1, setR86_ne (by omega)]
    exact hz i (by omega)
  have h5 := emitPrimePowerWitnessAt85_spec (m := m) (w := w) 0 1 10 6 11
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ4 pos h4_z12
    (by rw [h4_6]; exact hW2)
    (by rw [h4_0, h4_6]; exact hNm)
    (by rw [h4_1, h4_6]; exact hKm)
    (by rw [h4_11, h4_6]; exact hPm)
    (by rw [h4_10]; exact hF2m)
    (by rw [h4_0, h4_6, h4_11]; exact hNP)
    (by rw [h4_1, h4_6, h4_11]; exact hKP)
    (by rw [h4_10, h4_11]; left; omega)
  rw [h4_0, h4_1, h4_6, h4_10, h4_11] at h5
  have h6 := zeroReg_spec (w := w) (11 : Fin 86) (ρ 9 + 3) ρ4 pos h4_11
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 11 0 := ⟨_, rfl⟩; rw [← hρ5] at h6
  have h5_10 : ρ5 10 = ρ 9 + 1 := by rw [hρ5, setR86_ne (by decide), h4_10]
  have h7 := zeroReg_spec (w := w) (10 : Fin 86) (ρ 9 + 1) ρ5 pos h5_10
  have hfin : setR ρ5 10 0 = ρ := by
    funext j
    by_cases hj10 : j.val = 10
    · have : j = 10 := Fin.ext hj10; subst this; rw [setR_same, hz 10 (by decide)]
    · by_cases hj11 : j.val = 11
      · have : j = 11 := Fin.ext hj11; subst this; rw [setR86_ne (by decide), hρ5, setR_same, hz 11 (by decide)]
      · rw [setR86_ne (by omega), hρ5, setR86_ne (by omega), hρ4, setR86_ne (by omega),
            hρ3, setR86_ne (by omega), hρ2, setR86_ne (by omega), hρ1, setR86_ne (by omega)]
  rw [hfin] at h7
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 (runs_seq h6 h7)))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (primePowerWitnessG (ρ 0) (ρ 1) (ρ 9 + 1) (ρ 6) (ρ 9 + 3))) =
      encodeQuantumGates (compile m (primePowerWitnessG (ρ 0) (ρ 1) (ρ 9 + ppuOffF2) (ρ 6) (ρ 9 + ppuOffWork))) := rfl
  rw [hout] at hseq
  unfold ppuPrimePower85
  refine runs_mono ?_ hseq
  rw [h2_9]
  unfold ppuOffWork at hPm
  omega

/-- Reverse `emitPrimePowerWitnessRevAt85` writing flag `f2 = p + 1` with scratch `work = p + 3`.
    Preserves `0..9` and `ZeroFrom 10` on `Stmt 85`. -/
private def ppuPrimePowerRev85 : Stmt 85 :=
  .seq (addCopies 9 10 15 1)
  (.seq (addIncs 10 1)
  (.seq (addCopies 9 11 15 1)
  (.seq (addIncs 11 3)
  (.seq (emitPrimePowerWitnessRevAt85 0 1 10 6 11)
  (.seq (zeroReg 11)
        (zeroReg 10))))))

/-- Verified state-preserving spec for `ppuPrimePowerRev85` on the `0..9` (`ZeroFrom 10`) frame. -/
theorem ppuPrimePowerRev85_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 85) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hW2 : 2 ≤ ρ 6)
    (hNm : ρ 0 + (ρ 6 + 1) ≤ m) (hKm : ρ 1 + (ρ 6 + 1) ≤ m)
    (hPm : (ρ 9 + ppuOffWork) + ppSweepSize (ρ 6) ≤ m)
    (hF2m : ρ 9 + ppuOffF2 < m)
    (hNP : Out (ρ 0) (ρ 6 + 1) (ρ 9 + ppuOffWork) (ppSweepSize (ρ 6)))
    (hKP : Out (ρ 1) (ρ 6 + 1) (ρ 9 + ppuOffWork) (ppSweepSize (ρ 6))) :
    Runs w ppuPrimePowerRev85 ρ pos ρ pos
      (ppSweepAtCost (ρ 6) m + 100 * m + 100)
      (encodeQuantumGates (compile m
        (primePowerWitnessG (ρ 0) (ρ 1) (ρ 9 + ppuOffF2) (ρ 6) (ρ 9 + ppuOffWork)).reverse)) := by
  have h1 := addCopies_spec (w := w) (9 : Fin 86) 10 15 (by decide) (by decide) (by decide) 1 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 10 (ρ 10 + 1 * ρ 9) := ⟨_, rfl⟩; rw [← hρ1] at h1
  have h2 := addIncs_spec (w := w) (10 : Fin 86) 1 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 10 (ρ1 10 + 1) := ⟨_, rfl⟩; rw [← hρ2] at h2
  have h3 := addCopies_spec (w := w) (9 : Fin 86) 11 15 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR86_ne (by decide), hρ1, setR86_ne (by decide)]; exact hz 15 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 11 (ρ2 11 + 1 * ρ2 9) := ⟨_, rfl⟩; rw [← hρ3] at h3
  have h4 := addIncs_spec (w := w) (11 : Fin 86) 3 ρ3 pos
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 11 (ρ3 11 + 3) := ⟨_, rfl⟩; rw [← hρ4] at h4
  have h2_9 : ρ2 9 = ρ 9 := by rw [hρ2, setR86_ne (by decide), hρ1, setR86_ne (by decide)]
  have h4_0 : ρ4 0 = ρ 0 := by rw [hρ4, setR86_ne (by decide), hρ3, setR86_ne (by decide), hρ2, setR86_ne (by decide), hρ1, setR86_ne (by decide)]
  have h4_1 : ρ4 1 = ρ 1 := by rw [hρ4, setR86_ne (by decide), hρ3, setR86_ne (by decide), hρ2, setR86_ne (by decide), hρ1, setR86_ne (by decide)]
  have h4_6 : ρ4 6 = ρ 6 := by rw [hρ4, setR86_ne (by decide), hρ3, setR86_ne (by decide), hρ2, setR86_ne (by decide), hρ1, setR86_ne (by decide)]
  have h4_10 : ρ4 10 = ρ 9 + 1 := by
    rw [hρ4, setR86_ne (by decide), hρ3, setR86_ne (by decide), hρ2, setR_same, hρ1, setR_same, hz 10 (by decide)]; omega
  have h4_11 : ρ4 11 = ρ 9 + 3 := by
    rw [hρ4, setR_same, hρ3, setR_same, h2_9, hρ2, setR86_ne (by decide), hρ1, setR86_ne (by decide), hz 11 (by decide)]; omega
  have h4_z12 : ZeroFrom 12 ρ4 := fun i hi => by
    rw [hρ4, setR86_ne (by omega), hρ3, setR86_ne (by omega), hρ2, setR86_ne (by omega), hρ1, setR86_ne (by omega)]
    exact hz i (by omega)
  have h5 := emitPrimePowerWitnessRevAt85_spec (m := m) (w := w) 0 1 10 6 11
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ4 pos h4_z12
    (by rw [h4_6]; exact hW2)
    (by rw [h4_0, h4_6]; exact hNm)
    (by rw [h4_1, h4_6]; exact hKm)
    (by rw [h4_11, h4_6]; exact hPm)
    (by rw [h4_10]; exact hF2m)
    (by rw [h4_0, h4_6, h4_11]; exact hNP)
    (by rw [h4_1, h4_6, h4_11]; exact hKP)
    (by rw [h4_10, h4_11]; left; omega)
  rw [h4_0, h4_1, h4_6, h4_10, h4_11] at h5
  have h6 := zeroReg_spec (w := w) (11 : Fin 86) (ρ 9 + 3) ρ4 pos h4_11
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 11 0 := ⟨_, rfl⟩; rw [← hρ5] at h6
  have h5_10 : ρ5 10 = ρ 9 + 1 := by rw [hρ5, setR86_ne (by decide), h4_10]
  have h7 := zeroReg_spec (w := w) (10 : Fin 86) (ρ 9 + 1) ρ5 pos h5_10
  have hfin : setR ρ5 10 0 = ρ := by
    funext j
    by_cases hj10 : j.val = 10
    · have : j = 10 := Fin.ext hj10; subst this; rw [setR_same, hz 10 (by decide)]
    · by_cases hj11 : j.val = 11
      · have : j = 11 := Fin.ext hj11; subst this; rw [setR86_ne (by decide), hρ5, setR_same, hz 11 (by decide)]
      · rw [setR86_ne (by omega), hρ5, setR86_ne (by omega), hρ4, setR86_ne (by omega),
            hρ3, setR86_ne (by omega), hρ2, setR86_ne (by omega), hρ1, setR86_ne (by omega)]
  rw [hfin] at h7
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 (runs_seq h6 h7)))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (primePowerWitnessG (ρ 0) (ρ 1) (ρ 9 + 1) (ρ 6) (ρ 9 + 3)).reverse) =
      encodeQuantumGates (compile m (primePowerWitnessG (ρ 0) (ρ 1) (ρ 9 + ppuOffF2) (ρ 6) (ρ 9 + ppuOffWork)).reverse) := rfl
  rw [hout] at hseq
  unfold ppuPrimePowerRev85
  refine runs_mono ?_ hseq
  rw [h2_9]
  unfold ppuOffWork at hPm
  omega

/-- Forward pass on `Stmt 85`: `evenOrGcd` → `f1`; `primePower` → `f2`; `cfSweep` → `f3`. -/
private def ppuFwd85 : Stmt 85 :=
  .seq (call61On85 ppuEvenOrGcd61)
  (.seq ppuPrimePower85
        (call61On85 ppuCfSweep61))

/-- Reverse pass on `Stmt 85`: `cfSweep.reverse`; `primePower.reverse`; `evenOrGcd.reverse`. -/
private def ppuRev85 : Stmt 85 :=
  .seq (call61On85 ppuCfSweepRev61)
  (.seq ppuPrimePowerRev85
        (call61On85 ppuEvenOrGcdRev61))

/-- Full `shorPostProcUnifiedG` emitter on the `0..9` (`ZeroFrom 10`) frame (`Stmt 85`):
    fwd; mid; rev. -/
def emitShorPostProcUnifiedAt : Stmt 85 :=
  .seq ppuFwd85
  (.seq (call61On85 ppuMid61)
        ppuRev85)

/-- Complete `RM.Stmt 85` emitter for `shorPostProcUnifiedFamily` (header + body). -/
def emitShorPostProcUnifiedFamily : Stmt 85 :=
  .seq (call61On85 setupPPURegs) (.seq (call61On85 emitPPUHdr) emitShorPostProcUnifiedAt)

/-- Closed-form step cost bound for `emitShorPostProcUnifiedAt`. -/
def ppuAtCost (W T m : Nat) : Nat :=
  2 * ((W + 1) * ((W + 1) * ((W + 1) * (195072 * m + 33648) + 269120 * m + 132380) +
    292896 * m + 167200) + 90210 * m + 49230) +
  2 * (ppSweepAtCost W m + 100 * m + 100) +
  (T * (2 * cfStepCost W T m + 768 * m + 140) + 2550 * m + 1400) +
  (T * (2 * cfStepCost W T m + 768 * m + 170) + 2550 * m + 1450) +
  (4000 * m + 1100)

/-- Verified full `shorPostProcUnifiedG` emitter spec on the `0..9` (`ZeroFrom 10`) frame. -/
theorem emitShorPostProcUnifiedAt_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 85) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hW1eq : ρ 7 = ρ 6 + 1) (hW2 : 2 ≤ ρ 6) (hTpos : 1 ≤ ρ 8)
    (hNm : ρ 0 + (ρ 6 + 1) ≤ m) (hKm : ρ 1 + (ρ 6 + 1) ≤ m)
    (hAm : ρ 2 + (ρ 6 + 1) ≤ m) (hCm : ρ 3 + (ρ 6 + 1) ≤ m)
    (hQm : ρ 4 + (ρ 6 + 1) ≤ m) (hOm : ρ 5 < m)
    (hPm : ρ 9 + postProcUnifiedSize (ρ 6) (ρ 8) ≤ m) (hTm : ρ 8 ≤ m)
    (hNP : Out (ρ 0) (ρ 6 + 1) (ρ 9) (postProcUnifiedSize (ρ 6) (ρ 8)))
    (hKP : Out (ρ 1) (ρ 6 + 1) (ρ 9) (postProcUnifiedSize (ρ 6) (ρ 8)))
    (hAP : Out (ρ 2) (ρ 6 + 1) (ρ 9) (postProcUnifiedSize (ρ 6) (ρ 8)))
    (hCP : Out (ρ 3) (ρ 6 + 1) (ρ 9) (postProcUnifiedSize (ρ 6) (ρ 8)))
    (hQP : Out (ρ 4) (ρ 6 + 1) (ρ 9) (postProcUnifiedSize (ρ 6) (ρ 8)))
    (hOP : ρ 5 < ρ 9 ∨ ρ 9 + postProcUnifiedSize (ρ 6) (ρ 8) ≤ ρ 5) :
    Runs w emitShorPostProcUnifiedAt ρ pos ρ pos
      (ppuAtCost (ρ 6) (ρ 8) m)
      (encodeQuantumGates (compile m
        (shorPostProcUnifiedG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 8) (ρ 9)))) := by
  let σ : Regs 61 := fun i => ρ (liftReg (by decide : 61 ≤ 85) i)
  have hσz : ZeroFrom 10 σ := fun i hi => hz ⟨i.val, by omega⟩ (by show 10 ≤ i.val; omega)
  have hsz : postProcUnifiedSize (ρ 6) (ρ 8) =
      3 + (3 + evenOrGcdSize (ρ 6) + ppSweepSize (ρ 6) + cfSweepSize (ρ 6) (ρ 8)) := rfl
  have hEogPm : (ρ 9 + ppuOffWork) + evenOrGcdSize (ρ 6) ≤ m := by
    unfold ppuOffWork; omega
  have hPpPm : (ρ 9 + ppuOffWork) + ppSweepSize (ρ 6) ≤ m := by
    unfold ppuOffWork; omega
  have hCfPm : (ρ 9 + ppuOffWork) + cfSweepSize (ρ 6) (ρ 8) ≤ m := by
    unfold ppuOffWork; omega
  have hF1m : ρ 9 + ppuOffF1 < m := by unfold ppuOffF1; omega
  have hF2m : ρ 9 + ppuOffF2 < m := by unfold ppuOffF2; omega
  have hF3m : ρ 9 + ppuOffF3 < m := by unfold ppuOffF3; omega
  have hMidPm : ρ 9 + 6 ≤ m := by omega
  have hMidOP : ρ 5 < ρ 9 ∨ ρ 9 + 6 ≤ ρ 5 := by
    rcases hOP with h | h
    · left; omega
    · right; omega
  have hOut_eog : ∀ {A l}, Out A l (ρ 9) (postProcUnifiedSize (ρ 6) (ρ 8)) →
      Out A l (ρ 9 + ppuOffWork) (evenOrGcdSize (ρ 6)) := by
    intro A l h; unfold Out ppuOffWork at *; omega
  have hOut_pp : ∀ {A l}, Out A l (ρ 9) (postProcUnifiedSize (ρ 6) (ρ 8)) →
      Out A l (ρ 9 + ppuOffWork) (ppSweepSize (ρ 6)) := by
    intro A l h; unfold Out ppuOffWork at *; omega
  have hOut_cf : ∀ {A l}, Out A l (ρ 9) (postProcUnifiedSize (ρ 6) (ρ 8)) →
      Out A l (ρ 9 + ppuOffWork) (cfSweepSize (ρ 6) (ρ 8)) := by
    intro A l h; unfold Out ppuOffWork at *; omega
  have hEog61 := ppuEvenOrGcd61_spec (m := m) (w := w) σ pos hσz
    hW1eq hW2 hNm hKm hAm hEogPm hF1m
    (hOut_eog hNP) (hOut_eog hKP) (hOut_eog hAP)
  have hEog := runs_liftStmt_self (by decide : 61 ≤ 85) hEog61 ρ (fun _ => rfl)
  have hPp := ppuPrimePower85_spec (m := m) (w := w) ρ pos hz
    hW2 hNm hKm hPpPm hF2m (hOut_pp hNP) (hOut_pp hKP)
  have hCf61 := ppuCfSweep61_spec (m := m) (w := w) σ pos hσz
    hW1eq (by show 1 ≤ ρ 6; omega) hTpos hNm hKm hAm hCm hQm hF3m hCfPm hTm
    (hOut_cf hNP) (hOut_cf hKP) (hOut_cf hAP) (hOut_cf hCP) (hOut_cf hQP)
  have hCf := runs_liftStmt_self (by decide : 61 ≤ 85) hCf61 ρ (fun _ => rfl)
  have hMid61 := ppuMid61_spec (m := m) (w := w) σ pos hσz hOm hMidPm hMidOP
  have hMid := runs_liftStmt_self (by decide : 61 ≤ 85) hMid61 ρ (fun _ => rfl)
  have hCfRev61 := ppuCfSweepRev61_spec (m := m) (w := w) σ pos hσz
    hW1eq (by show 1 ≤ ρ 6; omega) hTpos hNm hKm hAm hCm hQm hF3m hCfPm hTm
    (hOut_cf hNP) (hOut_cf hKP) (hOut_cf hAP) (hOut_cf hCP) (hOut_cf hQP)
  have hCfRev := runs_liftStmt_self (by decide : 61 ≤ 85) hCfRev61 ρ (fun _ => rfl)
  have hPpRev := ppuPrimePowerRev85_spec (m := m) (w := w) ρ pos hz
    hW2 hNm hKm hPpPm hF2m (hOut_pp hNP) (hOut_pp hKP)
  have hEogRev61 := ppuEvenOrGcdRev61_spec (m := m) (w := w) σ pos hσz
    hW1eq hW2 hNm hKm hAm hEogPm hF1m
    (hOut_eog hNP) (hOut_eog hKP) (hOut_eog hAP)
  have hEogRev := runs_liftStmt_self (by decide : 61 ≤ 85) hEogRev61 ρ (fun _ => rfl)
  have hFwd := runs_seq hEog (runs_seq hPp hCf)
  have hRev := runs_seq hCfRev (runs_seq hPpRev hEogRev)
  have hAll := runs_seq hFwd (runs_seq hMid hRev)
  have hout :
      (encodeQuantumGates (compile m
        (evenOrGcdWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 9 + ppuOffF1) (ρ 6) (ρ 9 + ppuOffWork))) ++
      (encodeQuantumGates (compile m
        (primePowerWitnessG (ρ 0) (ρ 1) (ρ 9 + ppuOffF2) (ρ 6) (ρ 9 + ppuOffWork))) ++
      encodeQuantumGates (compile m
        (cfSweepWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 9 + ppuOffF3) (ρ 6) (ρ 8) (ρ 9 + ppuOffWork))))) ++
      (encodeQuantumGates (compile m ([AG.x (ρ 5)] ++ isZeroG (ρ 9) (ρ 5) 3 (ρ 9 + ppuOffWork))) ++
      (encodeQuantumGates (compile m
        (cfSweepWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 9 + ppuOffF3) (ρ 6) (ρ 8) (ρ 9 + ppuOffWork)).reverse) ++
      (encodeQuantumGates (compile m
        (primePowerWitnessG (ρ 0) (ρ 1) (ρ 9 + ppuOffF2) (ρ 6) (ρ 9 + ppuOffWork)).reverse) ++
      encodeQuantumGates (compile m
        (evenOrGcdWitnessG (ρ 0) (ρ 1) (ρ 2) (ρ 9 + ppuOffF1) (ρ 6) (ρ 9 + ppuOffWork)).reverse)))) =
      encodeQuantumGates (compile m
        (shorPostProcUnifiedG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 8) (ρ 9))) := by
    unfold shorPostProcUnifiedG shorPostProcFwd
    simp only [List.reverse_append, encodeQuantumGates_compile_append, List.append_assoc]
  have hσ0 : σ 0 = ρ 0 := rfl
  have hσ1 : σ 1 = ρ 1 := rfl
  have hσ2 : σ 2 = ρ 2 := rfl
  have hσ3 : σ 3 = ρ 3 := rfl
  have hσ4 : σ 4 = ρ 4 := rfl
  have hσ5 : σ 5 = ρ 5 := rfl
  have hσ6 : σ 6 = ρ 6 := rfl
  have hσ8 : σ 8 = ρ 8 := rfl
  have hσ9 : σ 9 = ρ 9 := rfl
  rw [hσ0, hσ1, hσ2, hσ3, hσ4, hσ5, hσ6, hσ8, hσ9] at hAll
  rw [hout] at hAll
  unfold emitShorPostProcUnifiedAt ppuFwd85 ppuRev85 call61On85
  refine runs_mono ?_ hAll
  unfold ppuAtCost
  omega


/-! ## 9. `shorPostProcUnifiedFamily_pUniform : PUniformQuantum shorPostProcUnifiedFamily` -/

private theorem runs_liftStmt {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym} {s : Stmt k1}
    {σ0 σ1 : Regs k1} {p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s σ0 p0 σ1 p1 b o) (ρ0 : Regs k2)
    (hρ : ∀ i : Fin (k1 + 1), ρ0 (liftReg h i) = σ0 i) :
    Runs w (liftStmt h s) ρ0 p0 (patchLo h ρ0 σ1) p1 b o := by
  obtain ⟨c, hc, ex⟩ := hr
  exact ⟨c, hc, exec_liftStmt h ex ρ0 hρ⟩

private theorem pow_le_pow_succ_chain (P : Nat) (hP : 1 ≤ P) :
    P ≤ P ^ 2 ∧ P ^ 2 ≤ P ^ 3 ∧ P ^ 3 ≤ P ^ 4 ∧ P ^ 4 ≤ P ^ 5 ∧ P ^ 5 ≤ P ^ 8 := by
  have h12 : P ≤ P ^ 2 := by
    calc P = P * 1 := (Nat.mul_one P).symm
      _ ≤ P * P := Nat.mul_le_mul_left P hP
      _ = P ^ 2 := by rw [Nat.pow_two]
  have h23 : P ^ 2 ≤ P ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP
  have h34 : P ^ 3 ≤ P ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP
  have h45 : P ^ 4 ≤ P ^ 5 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP
  have h56 : P ^ 5 ≤ P ^ 6 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP
  have h67 : P ^ 6 ≤ P ^ 7 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP
  have h78 : P ^ 7 ≤ P ^ 8 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP
  exact ⟨h12, h23, h34, h45, Nat.le_trans h56 (Nat.le_trans h67 h78)⟩

private theorem lin_m_le (a b c m : Nat) (hm : 1 ≤ m) (h : a + b ≤ c) :
    a * m + b ≤ c * m := by
  have h1 : b ≤ b * m := Nat.le_mul_of_pos_right b hm
  have h2 : a * m + b * m = (a + b) * m := (Nat.add_mul a b m).symm
  have h3 : (a + b) * m ≤ c * m := Nat.mul_le_mul_right m h
  omega

private theorem step_m_le (X a b c d m : Nat) (hX : 1 ≤ X) (hm : 1 ≤ m)
    (h : a + b + c ≤ d) :
    X * (a * m) + b * m + c ≤ X * (d * m) := by
  have h1 : b * m + c ≤ (b + c) * m := lin_m_le b c (b + c) m hm (Nat.le_refl _)
  have h2 : (b + c) * m ≤ X * ((b + c) * m) := Nat.le_mul_of_pos_left _ hX
  have h3 : X * (a * m) + X * ((b + c) * m) = X * ((a + (b + c)) * m) := by
    rw [← Nat.mul_add, ← Nat.add_mul]
  have h4 : X * ((a + (b + c)) * m) ≤ X * (d * m) :=
    Nat.mul_le_mul_left X (Nat.mul_le_mul_right m (by omega))
  omega

private theorem ppuTotal_le (n : Nat) : ppuTotal n ≤ 20000 * (n + 1) ^ 3 := by
  set P := n + 1
  have hP : 1 ≤ P := Nat.succ_pos n
  have ⟨hP12, hP23, _, _, _⟩ := pow_le_pow_succ_chain P hP
  have hP13 : P ≤ P ^ 3 := Nat.le_trans hP12 hP23
  have h1_P3 : 1 ≤ P ^ 3 := Nat.le_trans hP hP13
  have hW1 : n + 3 ≤ 3 * P := by omega
  have hW1_sq : (n + 3) * (n + 3) ≤ 9 * P ^ 2 := by
    calc (n + 3) * (n + 3) ≤ (3 * P) * (3 * P) := Nat.mul_le_mul hW1 hW1
      _ = 9 * (P * P) := by rw [Nat.mul_assoc, Nat.mul_left_comm P 3 P, ← Nat.mul_assoc]
      _ = 9 * P ^ 2 := by rw [Nat.pow_two]
  have hEu : euSize (n + 2) ≤ 250 * P ^ 2 := by
    have heu := euSize_closed (n + 2)
    have h23 : n + 2 + 1 = n + 3 := rfl
    rw [h23] at heu
    have h1 : (n + 3) * (18 * (n + 3) + 5) = 18 * ((n + 3) * (n + 3)) + 5 * (n + 3) := by
      rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm (n + 3) 5]
    omega
  have hDiv : divCheckSize (n + 2) ≤ 500 * P ^ 2 := by
    have hdc := divCheckSize_closed (n + 2)
    have h23 : n + 2 + 1 = n + 3 := rfl
    rw [h23] at hdc
    have h1 : (n + 3) * (5 * (n + 3) + 1) = 5 * ((n + 3) * (n + 3)) + 1 * (n + 3) := by
      rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm (n + 3) 1]
    omega
  have hGcd : gcdSize (n + 2) ≤ 1600 * P ^ 3 := by
    have hgs : gcdSize (n + 2) = 4 * (n + 3) + 1 + 2 * (n + 3) * euSize (n + 2) := rfl
    have h1 : 2 * (n + 3) * euSize (n + 2) ≤ 1500 * P ^ 3 := by
      calc 2 * (n + 3) * euSize (n + 2)
        _ ≤ (6 * P) * (250 * P ^ 2) := Nat.mul_le_mul (by omega) hEu
        _ = 1500 * (P ^ 2 * P) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm P 250 (P ^ 2), ← Nat.mul_assoc, Nat.mul_comm P (P ^ 2)]
        _ = 1500 * P ^ 3 := by rw [← Nat.pow_succ]
    omega
  have hGw : gcdWitnessSize (n + 2) ≤ 2200 * P ^ 3 := by
    have hgws : gcdWitnessSize (n + 2) = (n + 3) + gcdSize (n + 2) + divCheckSize (n + 2) := rfl
    omega
  have hEog : evenOrGcdSize (n + 2) ≤ 2500 * P ^ 3 := by
    have heog : evenOrGcdSize (n + 2) = eogOffGcd (n + 2) + gcdWitnessSize (n + 2) := rfl
    have hoff := eogOffGcd_closed (n + 2)
    omega
  have hPp : ppSweepSize (n + 2) ≤ 1000 * P ^ 3 := by
    have hpp : ppSweepSize (n + 2) = (n + 2) + (n + 2) + ((n + 3) + nrSize (n + 3) (n + 2) + divCheckSize (n + 2)) := rfl
    have hnr := nrSize_closed (n + 3) (n + 2)
    have h1 : (n + 3) * (4 * (n + 3) + 7) = 4 * ((n + 3) * (n + 3)) + 7 * (n + 3) := by
      rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm (n + 3) 7]
    have h2 : (n + 2 + 1) * (n + 3 + 2) = (n + 3) * (n + 3) + 2 * (n + 3) := by
      have : n + 2 + 1 = n + 3 := rfl
      rw [this, Nat.mul_add, Nat.mul_comm (n + 3) 2]
    omega
  have hMp : mpSize (n + 2) (n + 2) ≤ 1000 * P ^ 3 := by
    have hmp : mpSize (n + 2) (n + 2) = 2 * (n + 3) + (n + 2) * mpStepSize (n + 2) := rfl
    have hmps : mpStepSize (n + 2) = (n + 3) * (26 * (n + 3) + 11) := by
      rw [mpStepSize_closed, Nat.mul_comm 3 (n + 2 + 1), ← Nat.mul_add]
      have : n + 2 + 1 = n + 3 := rfl; rw [this]
      exact congrArg ((n + 3) * ·) (by omega)
    have hmps_le : mpStepSize (n + 2) ≤ 300 * P ^ 2 := by
      rw [hmps]
      have h1 : (n + 3) * (26 * (n + 3) + 11) = 26 * ((n + 3) * (n + 3)) + 11 * (n + 3) := by
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm (n + 3) 11]
      omega
    have h1 : (n + 2) * mpStepSize (n + 2) ≤ 900 * P ^ 3 := by
      calc (n + 2) * mpStepSize (n + 2)
        _ ≤ (3 * P) * (300 * P ^ 2) := Nat.mul_le_mul (by omega) hmps_le
        _ = 900 * (P ^ 2 * P) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm P 300 (P ^ 2), ← Nat.mul_assoc, Nat.mul_comm P (P ^ 2)]
        _ = 900 * P ^ 3 := by rw [← Nat.pow_succ]
    omega
  have hSh : shorHalfSize (n + 2) ≤ 3500 * P ^ 3 := by
    have hshs : shorHalfSize (n + 2) = 2 * (n + 3) + mpSize (n + 2) (n + 2) + dec1Size (n + 2) + gcdWitnessSize (n + 2) := rfl
    have hd1 := dec1Size_closed (n + 2)
    omega
  have hCf : cfSweepSize (n + 2) (2 * n + 4) ≤ 5000 * P ^ 3 := by
    have hcs : cfSweepSize (n + 2) (2 * n + 4) =
        2 * (2 * n + 4) + ((n + 3) + (4 * (n + 3) + 1 + (2 * n + 4) * euSize (n + 2)) + shorHalfSize (n + 2)) := by
      unfold cfSweepSize cfStepSize csOffSH cfSize invLoopOff invStateSize; omega
    have hTeu : (2 * n + 4) * euSize (n + 2) ≤ 1000 * P ^ 3 := by
      calc (2 * n + 4) * euSize (n + 2)
        _ ≤ (4 * P) * (250 * P ^ 2) := Nat.mul_le_mul (by omega) hEu
        _ = 1000 * (P ^ 2 * P) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm P 250 (P ^ 2), ← Nat.mul_assoc, Nat.mul_comm P (P ^ 2)]
        _ = 1000 * P ^ 3 := by rw [← Nat.pow_succ]
    omega
  unfold ppuTotal ppuAnc postProcUnifiedSize ppuWorkSize
  omega

private theorem ppuAtCost_le (n m : Nat) (hm1 : 1 ≤ m) :
    ppuAtCost (n + 2) (2 * n + 4) m ≤ 1200000000 * (n + 1) ^ 5 * m := by
  have hP : 1 ≤ n + 1 := Nat.succ_pos n
  have ⟨hP12, hP23, hP34, hP45, _⟩ := pow_le_pow_succ_chain (n + 1) hP
  have hP13 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_trans hP12 hP23
  have hP35 : (n + 1) ^ 3 ≤ (n + 1) ^ 5 := Nat.le_trans hP34 hP45
  have h1_P3 : 1 ≤ (n + 1) ^ 3 := Nat.le_trans hP hP13
  have h1_P5 : 1 ≤ (n + 1) ^ 5 := Nat.le_trans h1_P3 hP35
  have hW1_le : n + 3 ≤ 3 * (n + 1) := by omega
  have hT_le : 2 * n + 4 ≤ 4 * (n + 1) := by omega
  have hW1_pos : 1 ≤ n + 3 := by omega
  have hW1_2 : 1 ≤ (n + 3) ^ 2 := Nat.one_le_pow 2 (n + 3) hW1_pos
  have hW1_3 : 1 ≤ (n + 3) ^ 3 := Nat.one_le_pow 3 (n + 3) hW1_pos
  have hW1_4 : 1 ≤ (n + 3) ^ 4 := Nat.one_le_pow 4 (n + 3) hW1_pos
  have hW1_5 : 1 ≤ (n + 3) ^ 5 := Nat.one_le_pow 5 (n + 3) hW1_pos
  have hW1_sq : (n + 3) ^ 2 ≤ 9 * (n + 1) ^ 2 := by
    calc (n + 3) ^ 2 ≤ (3 * (n + 1)) ^ 2 := Nat.pow_le_pow_left hW1_le 2
      _ = 9 * (n + 1) ^ 2 := by rw [Nat.mul_pow]
  have hW1_cu : (n + 3) ^ 3 ≤ 27 * (n + 1) ^ 3 := by
    calc (n + 3) ^ 3 ≤ (3 * (n + 1)) ^ 3 := Nat.pow_le_pow_left hW1_le 3
      _ = 27 * (n + 1) ^ 3 := by rw [Nat.mul_pow]
  have hW1_5b : (n + 3) ^ 5 ≤ 243 * (n + 1) ^ 5 := by
    calc (n + 3) ^ 5 ≤ (3 * (n + 1)) ^ 5 := Nat.pow_le_pow_left hW1_le 5
      _ = 243 * (n + 1) ^ 5 := by rw [Nat.mul_pow]
  have hW1_24 : (n + 3) ^ 2 ≤ (n + 3) ^ 4 := by
    have h1 : (n + 3) ^ 2 ≤ (n + 3) ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hW1_pos
    have h2 : (n + 3) ^ 3 ≤ (n + 3) ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hW1_pos
    exact Nat.le_trans h1 h2
  -- 1. EvenOrGcd cost
  have hEog :
      2 * ((n + 3) * ((n + 3) * ((n + 3) * (195072 * m + 33648) + 269120 * m + 132380) +
        292896 * m + 167200) + 90210 * m + 49230) ≤ 100000000 * (n + 1) ^ 5 * m := by
    have h0 := lin_m_le 195072 33648 230000 m hm1 (by decide)
    have h1 : (n + 3) * (195072 * m + 33648) + 269120 * m + 132380 ≤ (n + 3) * (640000 * m) :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (n + 3) h0) _) _)
        (step_m_le (n + 3) 230000 269120 132380 640000 m hW1_pos hm1 (by decide))
    have h2 : (n + 3) * ((n + 3) * (195072 * m + 33648) + 269120 * m + 132380) + 292896 * m + 167200 ≤
        (n + 3) ^ 2 * (1110000 * m) := by
      have ha : (n + 3) * ((n + 3) * (195072 * m + 33648) + 269120 * m + 132380) ≤ (n + 3) ^ 2 * (640000 * m) := by
        calc (n + 3) * ((n + 3) * (195072 * m + 33648) + 269120 * m + 132380)
          _ ≤ (n + 3) * ((n + 3) * (640000 * m)) := Nat.mul_le_mul_left (n + 3) h1
          _ = (n + 3) ^ 2 * (640000 * m) := by rw [← Nat.mul_assoc, Nat.pow_two]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right ha _) _)
        (step_m_le ((n + 3) ^ 2) 640000 292896 167200 1110000 m hW1_2 hm1 (by decide))
    have h3 : (n + 3) * ((n + 3) * ((n + 3) * (195072 * m + 33648) + 269120 * m + 132380) +
        292896 * m + 167200) + 90210 * m + 49230 ≤ (n + 3) ^ 3 * (1250000 * m) := by
      have ha : (n + 3) * ((n + 3) * ((n + 3) * (195072 * m + 33648) + 269120 * m + 132380) +
          292896 * m + 167200) ≤ (n + 3) ^ 3 * (1110000 * m) := by
        calc _ ≤ (n + 3) * ((n + 3) ^ 2 * (1110000 * m)) := Nat.mul_le_mul_left (n + 3) h2
          _ = (n + 3) ^ 3 * (1110000 * m) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (n + 3) ((n + 3) ^ 2), ← Nat.pow_succ]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right ha _) _)
        (step_m_le ((n + 3) ^ 3) 1110000 90210 49230 1250000 m hW1_3 hm1 (by decide))
    calc 2 * ((n + 3) * ((n + 3) * ((n + 3) * (195072 * m + 33648) + 269120 * m + 132380) +
          292896 * m + 167200) + 90210 * m + 49230)
      _ ≤ 2 * ((n + 3) ^ 3 * (1250000 * m)) := Nat.mul_le_mul_left 2 h3
      _ = (n + 3) ^ 3 * (2500000 * m) := by
          rw [Nat.mul_left_comm 2 ((n + 3) ^ 3), ← Nat.mul_assoc 2 1250000 m]
      _ ≤ (27 * (n + 1) ^ 3) * (2500000 * m) := Nat.mul_le_mul_right _ hW1_cu
      _ ≤ (27 * (n + 1) ^ 5) * (2500000 * m) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 27 hP35)
      _ = 67500000 * (n + 1) ^ 5 * m := by
          rw [Nat.mul_assoc, Nat.mul_left_comm ((n + 1) ^ 5) 2500000 m, ← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ 100000000 * (n + 1) ^ 5 * m :=
          Nat.mul_le_mul_right m (Nat.mul_le_mul_right ((n + 1) ^ 5) (by decide))
  -- 2. PrimePower cost
  have hPp : 2 * (ppSweepAtCost (n + 2) m + 100 * m + 100) ≤ 400000000 * (n + 1) ^ 5 * m := by
    have hCp : cpAtCost (n + 3) (n + 2) m ≤ (n + 3) ^ 3 * (70000 * m) := by
      unfold cpAtCost
      have h0 := lin_m_le 10368 3100 14000 m hm1 (by decide)
      have h1 : (n + 3) * (10368 * m + 3100) + 24700 * m + 13800 ≤ (n + 3) * (53000 * m) :=
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (n + 3) h0) _) _)
          (step_m_le (n + 3) 14000 24700 13800 53000 m hW1_pos hm1 (by decide))
      have h2 : (n + 3) * ((n + 3) * (10368 * m + 3100) + 24700 * m + 13800) + 4800 * m + 2000 ≤
          (n + 3) ^ 2 * (60000 * m) := by
        have ha : (n + 3) * ((n + 3) * (10368 * m + 3100) + 24700 * m + 13800) ≤ (n + 3) ^ 2 * (53000 * m) := by
          calc _ ≤ (n + 3) * ((n + 3) * (53000 * m)) := Nat.mul_le_mul_left (n + 3) h1
            _ = (n + 3) ^ 2 * (53000 * m) := by rw [← Nat.mul_assoc, Nat.pow_two]
        exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right ha _) _)
          (step_m_le ((n + 3) ^ 2) 53000 4800 2000 60000 m hW1_2 hm1 (by decide))
      have h3 : (n + 2 + 1) * ((n + 3) * ((n + 3) * (10368 * m + 3100) + 24700 * m + 13800) +
          4800 * m + 2000) ≤ (n + 3) ^ 3 * (60000 * m) := by
        calc _ ≤ (n + 3) * ((n + 3) ^ 2 * (60000 * m)) := Nat.mul_le_mul (Nat.le_refl _) h2
          _ = (n + 3) ^ 3 * (60000 * m) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (n + 3) ((n + 3) ^ 2), ← Nat.pow_succ]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h3 _) _)
        (step_m_le ((n + 3) ^ 3) 60000 3600 2200 70000 m hW1_3 hm1 (by decide))
    have hStep : ppStepAtCost (n + 2) (n + 2) m ≤ (n + 3) ^ 4 * (370000 * m) := by
      unfold ppStepAtCost
      have h1 : 4 * (n + 3) * (cpAtCost (n + 3) (n + 2) m + 1000 * m + 350) ≤ (n + 3) ^ 4 * (290000 * m) := by
        have hb : cpAtCost (n + 3) (n + 2) m + 1000 * m + 350 ≤ (n + 3) ^ 3 * (72500 * m) :=
          Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hCp _) _)
            (step_m_le ((n + 3) ^ 3) 70000 1000 350 72500 m hW1_3 hm1 (by decide))
        calc 4 * (n + 3) * (cpAtCost (n + 3) (n + 2) m + 1000 * m + 350)
          _ ≤ 4 * (n + 3) * ((n + 3) ^ 3 * (72500 * m)) := Nat.mul_le_mul_left _ hb
          _ = (n + 3) ^ 4 * (290000 * m) := by
              rw [Nat.mul_assoc 4 (n + 3), ← Nat.mul_assoc (n + 3) ((n + 3) ^ 3),
                  Nat.mul_comm (n + 3) ((n + 3) ^ 3), ← Nat.pow_succ,
                  Nat.mul_left_comm 4 ((n + 3) ^ 4), ← Nat.mul_assoc 4 72500 m]
      have h2 : (n + 3) * ((n + 3) * (5760 * m + 990) + 21900 * m + 7760) ≤ (n + 3) ^ 4 * (40000 * m) := by
        have h0 := lin_m_le 5760 990 7000 m hm1 (by decide)
        have ha : (n + 3) * (5760 * m + 990) + 21900 * m + 7760 ≤ (n + 3) * (40000 * m) :=
          Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (n + 3) h0) _) _)
            (step_m_le (n + 3) 7000 21900 7760 40000 m hW1_pos hm1 (by decide))
        calc _ ≤ (n + 3) * ((n + 3) * (40000 * m)) := Nat.mul_le_mul_left (n + 3) ha
          _ = (n + 3) ^ 2 * (40000 * m) := by rw [← Nat.mul_assoc, Nat.pow_two]
          _ ≤ (n + 3) ^ 4 * (40000 * m) := Nat.mul_le_mul_right _ hW1_24
      have h12 : 4 * (n + 3) * (cpAtCost (n + 3) (n + 2) m + 1000 * m + 350) +
          (n + 3) * ((n + 3) * (5760 * m + 990) + 21900 * m + 7760) ≤ (n + 3) ^ 4 * (330000 * m) := by
        have hsum : (n + 3) ^ 4 * (290000 * m) + (n + 3) ^ 4 * (40000 * m) = (n + 3) ^ 4 * (330000 * m) := by
          rw [← Nat.mul_add, ← Nat.add_mul]
        exact hsum ▸ Nat.add_le_add h1 h2
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h12 _) _)
        (step_m_le ((n + 3) ^ 4) 330000 25000 13000 370000 m hW1_4 hm1 (by decide))
    have hSweep : ppSweepAtCost (n + 2) m + 100 * m + 100 ≤ (n + 3) ^ 5 * (750000 * m) := by
      unfold ppSweepAtCost
      have h1 : (n + 2 - 1) * (2 * ppStepAtCost (n + 2) (n + 2) m + 900 * m + 300) ≤
          (n + 3) ^ 5 * (745000 * m) := by
        have ha : 2 * ppStepAtCost (n + 2) (n + 2) m ≤ (n + 3) ^ 4 * (740000 * m) := by
          calc 2 * ppStepAtCost (n + 2) (n + 2) m
            _ ≤ 2 * ((n + 3) ^ 4 * (370000 * m)) := Nat.mul_le_mul_left 2 hStep
            _ = (n + 3) ^ 4 * (740000 * m) := by
                rw [Nat.mul_left_comm 2 ((n + 3) ^ 4), ← Nat.mul_assoc 2 370000 m]
        have hb : 2 * ppStepAtCost (n + 2) (n + 2) m + 900 * m + 300 ≤ (n + 3) ^ 4 * (745000 * m) :=
          Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right ha _) _)
            (step_m_le ((n + 3) ^ 4) 740000 900 300 745000 m hW1_4 hm1 (by decide))
        calc (n + 2 - 1) * (2 * ppStepAtCost (n + 2) (n + 2) m + 900 * m + 300)
          _ ≤ (n + 3) * ((n + 3) ^ 4 * (745000 * m)) := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self (n + 1)))) hb
          _ = (n + 3) ^ 5 * (745000 * m) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (n + 3) ((n + 3) ^ 4), ← Nat.pow_succ]
      have h2 : (n + 2 - 1) * (2 * ppStepAtCost (n + 2) (n + 2) m + 900 * m + 300) +
          1900 * m + 950 ≤ (n + 3) ^ 5 * (748000 * m) :=
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
          (step_m_le ((n + 3) ^ 5) 745000 1900 950 748000 m hW1_5 hm1 (by decide))
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h2 _) _)
        (step_m_le ((n + 3) ^ 5) 748000 100 100 750000 m hW1_5 hm1 (by decide))
    calc 2 * (ppSweepAtCost (n + 2) m + 100 * m + 100)
      _ ≤ 2 * ((n + 3) ^ 5 * (750000 * m)) := Nat.mul_le_mul_left 2 hSweep
      _ = (n + 3) ^ 5 * (1500000 * m) := by
          rw [Nat.mul_left_comm 2 ((n + 3) ^ 5), ← Nat.mul_assoc 2 750000 m]
      _ ≤ (243 * (n + 1) ^ 5) * (1500000 * m) := Nat.mul_le_mul_right _ hW1_5b
      _ = 364500000 * (n + 1) ^ 5 * m := by
          rw [Nat.mul_assoc, Nat.mul_left_comm ((n + 1) ^ 5) 1500000 m, ← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ 400000000 * (n + 1) ^ 5 * m :=
          Nat.mul_le_mul_right m (Nat.mul_le_mul_right ((n + 1) ^ 5) (by decide))
  -- 3. CfSweep + CfSweepRev cost
  have hCf :
      ((2 * n + 4) * (2 * cfStepCost (n + 2) (2 * n + 4) m + 768 * m + 140) + 2550 * m + 1400) +
      ((2 * n + 4) * (2 * cfStepCost (n + 2) (2 * n + 4) m + 768 * m + 170) + 2550 * m + 1450) ≤
      650000000 * (n + 1) ^ 5 * m := by
    have hStep : cfStepCost (n + 2) (2 * n + 4) m ≤ 35000000 * (n + 1) ^ 3 * m := by
      unfold cfStepCost
      have hA : (2 * n + 4) * ((n + 3) * ((n + 3) * (48768 * m + 8412) + 64400 * m + 32600) +
          56000 * m + 36320) ≤ 10000000 * (n + 1) ^ 3 * m := by
        have h0 := lin_m_le 48768 8412 60000 m hm1 (by decide)
        have h1 : (n + 3) * (48768 * m + 8412) + 64400 * m + 32600 ≤ (n + 3) * (160000 * m) :=
          Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (n + 3) h0) _) _)
            (step_m_le (n + 3) 60000 64400 32600 160000 m hW1_pos hm1 (by decide))
        have h2 : (n + 3) * ((n + 3) * (48768 * m + 8412) + 64400 * m + 32600) + 56000 * m + 36320 ≤
            (n + 3) ^ 2 * (260000 * m) := by
          have ha : (n + 3) * ((n + 3) * (48768 * m + 8412) + 64400 * m + 32600) ≤ (n + 3) ^ 2 * (160000 * m) := by
            calc _ ≤ (n + 3) * ((n + 3) * (160000 * m)) := Nat.mul_le_mul_left (n + 3) h1
              _ = (n + 3) ^ 2 * (160000 * m) := by rw [← Nat.mul_assoc, Nat.pow_two]
          exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right ha _) _)
            (step_m_le ((n + 3) ^ 2) 160000 56000 36320 260000 m hW1_2 hm1 (by decide))
        calc _ ≤ (4 * (n + 1)) * ((n + 3) ^ 2 * (260000 * m)) := Nat.mul_le_mul hT_le h2
          _ ≤ (4 * (n + 1)) * ((9 * (n + 1) ^ 2) * (260000 * m)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hW1_sq)
          _ = 9360000 * (n + 1) ^ 3 * m := by
              rw [Nat.mul_assoc 4 (n + 1), Nat.mul_left_comm (n + 1) (9 * (n + 1) ^ 2),
                  ← Nat.mul_assoc 4 (9 * (n + 1) ^ 2), ← Nat.mul_assoc 4 9,
                  Nat.mul_assoc (4 * 9) ((n + 1) ^ 2), ← Nat.mul_assoc ((n + 1) ^ 2) (n + 1),
                  ← Nat.pow_succ, Nat.mul_left_comm ((n + 1) ^ 3) 260000 m,
                  ← Nat.mul_assoc, ← Nat.mul_assoc]
          _ ≤ 10000000 * (n + 1) ^ 3 * m :=
              Nat.mul_le_mul_right m (Nat.mul_le_mul_right ((n + 1) ^ 3) (by decide))
      have hB : (n + 3) * ((n + 3) * ((n + 3) * (172032 * m + 29488) + 201264 * m + 104750) +
          164320 * m + 91742) + 58000 * m + 34000 ≤ 25000000 * (n + 1) ^ 3 * m := by
        have h0 := lin_m_le 172032 29488 210000 m hm1 (by decide)
        have h1 : (n + 3) * (172032 * m + 29488) + 201264 * m + 104750 ≤ (n + 3) * (520000 * m) :=
          Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (n + 3) h0) _) _)
            (step_m_le (n + 3) 210000 201264 104750 520000 m hW1_pos hm1 (by decide))
        have h2 : (n + 3) * ((n + 3) * (172032 * m + 29488) + 201264 * m + 104750) + 164320 * m + 91742 ≤
            (n + 3) ^ 2 * (780000 * m) := by
          have ha : (n + 3) * ((n + 3) * (172032 * m + 29488) + 201264 * m + 104750) ≤ (n + 3) ^ 2 * (520000 * m) := by
            calc _ ≤ (n + 3) * ((n + 3) * (520000 * m)) := Nat.mul_le_mul_left (n + 3) h1
              _ = (n + 3) ^ 2 * (520000 * m) := by rw [← Nat.mul_assoc, Nat.pow_two]
          exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right ha _) _)
            (step_m_le ((n + 3) ^ 2) 520000 164320 91742 780000 m hW1_2 hm1 (by decide))
        have h3 : (n + 3) * ((n + 3) * ((n + 3) * (172032 * m + 29488) + 201264 * m + 104750) +
            164320 * m + 91742) + 58000 * m + 34000 ≤ (n + 3) ^ 3 * (880000 * m) := by
          have ha : (n + 3) * ((n + 3) * ((n + 3) * (172032 * m + 29488) + 201264 * m + 104750) +
              164320 * m + 91742) ≤ (n + 3) ^ 3 * (780000 * m) := by
            calc _ ≤ (n + 3) * ((n + 3) ^ 2 * (780000 * m)) := Nat.mul_le_mul_left (n + 3) h2
              _ = (n + 3) ^ 3 * (780000 * m) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (n + 3) ((n + 3) ^ 2), ← Nat.pow_succ]
          exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right ha _) _)
            (step_m_le ((n + 3) ^ 3) 780000 58000 34000 880000 m hW1_3 hm1 (by decide))
        calc _ ≤ (n + 3) ^ 3 * (880000 * m) := h3
          _ ≤ (27 * (n + 1) ^ 3) * (880000 * m) := Nat.mul_le_mul_right _ hW1_cu
          _ = 23760000 * (n + 1) ^ 3 * m := by
              rw [Nat.mul_assoc, Nat.mul_left_comm ((n + 1) ^ 3) 880000 m, ← Nat.mul_assoc, ← Nat.mul_assoc]
          _ ≤ 25000000 * (n + 1) ^ 3 * m :=
              Nat.mul_le_mul_right m (Nat.mul_le_mul_right ((n + 1) ^ 3) (by decide))
      have hAB : 10000000 * (n + 1) ^ 3 * m + 25000000 * (n + 1) ^ 3 * m = 35000000 * (n + 1) ^ 3 * m := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      have hre : (2 * n + 4) * ((n + 3) * ((n + 3) * (48768 * m + 8412) + 64400 * m + 32600) +
          56000 * m + 36320) +
          ((n + 3) * ((n + 3) * ((n + 3) * (172032 * m + 29488) + 201264 * m + 104750) +
          164320 * m + 91742) + 58000 * m + 34000) =
          (2 * n + 4) * ((n + 3) * ((n + 3) * (48768 * m + 8412) + 64400 * m + 32600) +
          56000 * m + 36320) +
          (n + 3) * ((n + 3) * ((n + 3) * (172032 * m + 29488) + 201264 * m + 104750) +
          164320 * m + 91742) + 58000 * m + 34000 := by
        simp only [Nat.add_assoc]
      exact hre ▸ hAB ▸ Nat.add_le_add hA hB
    have h2S : 2 * cfStepCost (n + 2) (2 * n + 4) m ≤ (n + 1) ^ 3 * (70000000 * m) := by
      calc 2 * cfStepCost (n + 2) (2 * n + 4) m
        _ ≤ 2 * (35000000 * (n + 1) ^ 3 * m) := Nat.mul_le_mul_left 2 hStep
        _ = (n + 1) ^ 3 * (70000000 * m) := by
            rw [Nat.mul_assoc 35000000, ← Nat.mul_assoc 2 35000000,
                Nat.mul_left_comm (2 * 35000000) ((n + 1) ^ 3) m]
    have h1 : (2 * n + 4) * (2 * cfStepCost (n + 2) (2 * n + 4) m + 768 * m + 140) + 2550 * m + 1400 ≤
        325000000 * (n + 1) ^ 5 * m := by
      have hb : 2 * cfStepCost (n + 2) (2 * n + 4) m + 768 * m + 140 ≤ (n + 1) ^ 3 * (71000000 * m) :=
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h2S _) _)
          (step_m_le ((n + 1) ^ 3) 70000000 768 140 71000000 m h1_P3 hm1 (by decide))
      have hc : (2 * n + 4) * (2 * cfStepCost (n + 2) (2 * n + 4) m + 768 * m + 140) ≤
          (n + 1) ^ 5 * (284000000 * m) := by
        calc _ ≤ (4 * (n + 1)) * ((n + 1) ^ 3 * (71000000 * m)) := Nat.mul_le_mul hT_le hb
          _ = (n + 1) ^ 4 * (284000000 * m) := by
              rw [Nat.mul_assoc 4 (n + 1), ← Nat.mul_assoc (n + 1) ((n + 1) ^ 3),
                  Nat.mul_comm (n + 1) ((n + 1) ^ 3), ← Nat.pow_succ,
                  Nat.mul_left_comm 4 ((n + 1) ^ 4), ← Nat.mul_assoc 4 71000000 m]
          _ ≤ (n + 1) ^ 5 * (284000000 * m) := Nat.mul_le_mul_right _ hP45
      have hd := Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hc _) _)
        (step_m_le ((n + 1) ^ 5) 284000000 2550 1400 325000000 m h1_P5 hm1 (by decide))
      simpa only [Nat.mul_left_comm ((n + 1) ^ 5) 325000000 m, ← Nat.mul_assoc] using hd
    have h2 : (2 * n + 4) * (2 * cfStepCost (n + 2) (2 * n + 4) m + 768 * m + 170) + 2550 * m + 1450 ≤
        325000000 * (n + 1) ^ 5 * m := by
      have hb : 2 * cfStepCost (n + 2) (2 * n + 4) m + 768 * m + 170 ≤ (n + 1) ^ 3 * (71000000 * m) :=
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h2S _) _)
          (step_m_le ((n + 1) ^ 3) 70000000 768 170 71000000 m h1_P3 hm1 (by decide))
      have hc : (2 * n + 4) * (2 * cfStepCost (n + 2) (2 * n + 4) m + 768 * m + 170) ≤
          (n + 1) ^ 5 * (284000000 * m) := by
        calc _ ≤ (4 * (n + 1)) * ((n + 1) ^ 3 * (71000000 * m)) := Nat.mul_le_mul hT_le hb
          _ = (n + 1) ^ 4 * (284000000 * m) := by
              rw [Nat.mul_assoc 4 (n + 1), ← Nat.mul_assoc (n + 1) ((n + 1) ^ 3),
                  Nat.mul_comm (n + 1) ((n + 1) ^ 3), ← Nat.pow_succ,
                  Nat.mul_left_comm 4 ((n + 1) ^ 4), ← Nat.mul_assoc 4 71000000 m]
          _ ≤ (n + 1) ^ 5 * (284000000 * m) := Nat.mul_le_mul_right _ hP45
      have hd := Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hc _) _)
        (step_m_le ((n + 1) ^ 5) 284000000 2550 1450 325000000 m h1_P5 hm1 (by decide))
      simpa only [Nat.mul_left_comm ((n + 1) ^ 5) 325000000 m, ← Nat.mul_assoc] using hd
    have hsum : 325000000 * (n + 1) ^ 5 * m + 325000000 * (n + 1) ^ 5 * m =
        650000000 * (n + 1) ^ 5 * m := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    exact hsum ▸ Nat.add_le_add h1 h2
  -- 4. Mid cost
  have hMid : 4000 * m + 1100 ≤ 50000000 * (n + 1) ^ 5 * m := by
    calc 4000 * m + 1100 ≤ 50000000 * m := lin_m_le 4000 1100 50000000 m hm1 (by decide)
      _ = 50000000 * 1 * m := by rw [Nat.mul_one]
      _ ≤ 50000000 * (n + 1) ^ 5 * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 50000000 h1_P5)
  unfold ppuAtCost
  have h12 : 100000000 * (n + 1) ^ 5 * m + 400000000 * (n + 1) ^ 5 * m = 500000000 * (n + 1) ^ 5 * m := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  have h123 : 500000000 * (n + 1) ^ 5 * m + 650000000 * (n + 1) ^ 5 * m = 1150000000 * (n + 1) ^ 5 * m := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  have h1234 : 1150000000 * (n + 1) ^ 5 * m + 50000000 * (n + 1) ^ 5 * m = 1200000000 * (n + 1) ^ 5 * m := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  have hsum12 := h12 ▸ Nat.add_le_add hEog hPp
  have hsum123 := h123 ▸ Nat.add_le_add hsum12 hCf
  have hsum1234 := h1234 ▸ Nat.add_le_add hsum123 hMid
  simpa only [Nat.add_assoc] using hsum1234

/-- **PROVED (zero `sorry`).** The full clean-ancilla Bennett unified Shor post-processing circuit
    family `shorPostProcUnifiedFamily` (`Stage4.PostProcUnifiedAG.shorPostProcUnifiedG`) is
    polynomial-time uniform (`PUniformQuantum shorPostProcUnifiedFamily`) in `O(n ^ 8)`
    register-machine steps (`≤ 30000000000000 * (n + 1) ^ 8`). -/
theorem shorPostProcUnifiedFamily_pUniform : PUniformQuantum shorPostProcUnifiedFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitShorPostProcUnifiedFamily
    (fun n => encodeQuantumCircuit (shorPostProcUnifiedFamily n))
    (fun n => 30000000000000 * (n + 1) ^ 8)
    (⟨30000000000000, 8, fun _ => Nat.le_refl _⟩)
    (fun n => by
      obtain ⟨σ1, h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_z10, s1'⟩ :=
        setupPPURegs_spec n
      have s1 := runs_liftStmt (by decide : 61 ≤ 85) s1' (regs0 85 n)
        (fun i => by unfold regs0 liftReg; split <;> rfl)
      set ρ1 : Regs 85 := patchLo (by decide : 61 ≤ 85) (regs0 85 n) σ1
      have s2' := emitPPUHdr_spec n σ1 h1_0 h1_5 h1_6 h1_7 h1_8 h1_z10
      have s2 := runs_liftStmt (by decide : 61 ≤ 85) s2' ρ1
        (fun i => by simp [ρ1, patchLo, liftReg, i.isLt])
      set ρ2 : Regs 85 := patchLo (by decide : 61 ≤ 85) ρ1 (setR σ1 0 0)
      have h2_0 : ρ2 0 = 0 := by show setR σ1 0 0 0 = 0; rw [setR_same]
      have h2_1 : ρ2 1 = n + 3 := by show setR σ1 0 0 1 = n + 3; rw [setR62_ne (by decide), h1_1]
      have h2_2 : ρ2 2 = 2 * n + 6 := by show setR σ1 0 0 2 = 2 * n + 6; rw [setR62_ne (by decide), h1_2]
      have h2_3 : ρ2 3 = 3 * n + 9 := by show setR σ1 0 0 3 = 3 * n + 9; rw [setR62_ne (by decide), h1_3]
      have h2_4 : ρ2 4 = 4 * n + 12 := by show setR σ1 0 0 4 = 4 * n + 12; rw [setR62_ne (by decide), h1_4]
      have h2_5 : ρ2 5 = 5 * n + 15 := by show setR σ1 0 0 5 = 5 * n + 15; rw [setR62_ne (by decide), h1_5]
      have h2_6 : ρ2 6 = n + 2 := by show setR σ1 0 0 6 = n + 2; rw [setR62_ne (by decide), h1_6]
      have h2_7 : ρ2 7 = n + 3 := by show setR σ1 0 0 7 = n + 3; rw [setR62_ne (by decide), h1_7]
      have h2_8 : ρ2 8 = 2 * n + 4 := by show setR σ1 0 0 8 = 2 * n + 4; rw [setR62_ne (by decide), h1_8]
      have h2_9 : ρ2 9 = 5 * n + 16 := by show setR σ1 0 0 9 = 5 * n + 16; rw [setR62_ne (by decide), h1_9]
      have h2_z10 : ZeroFrom 10 ρ2 := fun j hj => by
        dsimp only [ρ2, patchLo]; split
        · next hj62 =>
          rw [setR62_ne (by show (0 : Nat) ≠ j.val; omega)]
          exact h1_z10 ⟨j.val, hj62⟩ hj
        · dsimp only [ρ1, patchLo]; split
          · next hj62 => exact h1_z10 ⟨j.val, hj62⟩ hj
          · unfold regs0; split
            · next hj0 => omega
            · rfl
      have s3 := emitShorPostProcUnifiedAt_spec (m := ppuTotal n) (w := []) ρ2 0 h2_z10
        (by rw [h2_7, h2_6])
        (by rw [h2_6]; omega)
        (by rw [h2_8]; omega)
        (by rw [h2_0, h2_6]; unfold ppuTotal ppuAnc; omega)
        (by rw [h2_1, h2_6]; unfold ppuTotal ppuAnc; omega)
        (by rw [h2_2, h2_6]; unfold ppuTotal ppuAnc; omega)
        (by rw [h2_3, h2_6]; unfold ppuTotal ppuAnc; omega)
        (by rw [h2_4, h2_6]; unfold ppuTotal ppuAnc; omega)
        (by rw [h2_5]; unfold ppuTotal ppuAnc; omega)
        (by rw [h2_9, h2_6, h2_8]; unfold ppuTotal ppuAnc; omega)
        (by rw [h2_8]; unfold ppuTotal ppuAnc; omega)
        (by rw [h2_0, h2_6, h2_8, h2_9]; unfold Out; omega)
        (by rw [h2_1, h2_6, h2_8, h2_9]; unfold Out; omega)
        (by rw [h2_2, h2_6, h2_8, h2_9]; unfold Out; omega)
        (by rw [h2_3, h2_6, h2_8, h2_9]; unfold Out; omega)
        (by rw [h2_4, h2_6, h2_8, h2_9]; unfold Out; omega)
        (by rw [h2_5, h2_9]; left; omega)
      rw [h2_0, h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, h2_8, h2_9] at s3
      have hseq := runs_seq s1 (runs_seq s2 s3)
      simp only [List.nil_append] at hseq
      have hout :
          encodeHeader (ppuAnc n) (5 * n + 15) ++
          encodeQuantumGates (compile (ppuTotal n)
            (shorPostProcUnifiedG 0 (n + 3) (2 * n + 6) (3 * n + 9) (4 * n + 12) (5 * n + 15)
              (n + 2) (2 * n + 4) (5 * n + 16))) =
          encodeQuantumCircuit (shorPostProcUnifiedFamily n) := by
        unfold encodeQuantumCircuit shorPostProcUnifiedFamily ppuTotal ppuOut; rfl
      rw [hout] at hseq
      refine ⟨ρ2, 0, runs_mono ?_ hseq⟩
      have hP : 1 ≤ n + 1 := Nat.succ_pos n
      have hm1 : 1 ≤ ppuTotal n := by unfold ppuTotal ppuAnc; omega
      have hm_le : ppuTotal n ≤ 20000 * (n + 1) ^ 3 := ppuTotal_le n
      have hbody' : ppuAtCost (n + 2) (2 * n + 4) (ppuTotal n) ≤ 24000000000000 * (n + 1) ^ 8 := by
        calc ppuAtCost (n + 2) (2 * n + 4) (ppuTotal n)
          _ ≤ 1200000000 * (n + 1) ^ 5 * ppuTotal n := ppuAtCost_le n (ppuTotal n) hm1
          _ ≤ 1200000000 * (n + 1) ^ 5 * (20000 * (n + 1) ^ 3) := Nat.mul_le_mul_left _ hm_le
          _ = 24000000000000 * ((n + 1) ^ 5 * (n + 1) ^ 3) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm ((n + 1) ^ 5) 20000 ((n + 1) ^ 3), ← Nat.mul_assoc]
          _ = 24000000000000 * (n + 1) ^ 8 := by rw [← Nat.pow_add]
      have ⟨hP12, hP23, hP34, hP45, hP58⟩ := pow_le_pow_succ_chain (n + 1) hP
      have hP18 : n + 1 ≤ (n + 1) ^ 8 :=
        Nat.le_trans hP12 (Nat.le_trans hP23 (Nat.le_trans hP34 (Nat.le_trans hP45 hP58)))
      have hP48 : (n + 1) ^ 4 ≤ (n + 1) ^ 8 := Nat.le_trans hP45 hP58
      have hsetup : 400 * n + 450 ≤ 1000000000000 * (n + 1) ^ 8 := by
        calc 400 * n + 450 ≤ 1000 * (n + 1) := by omega
          _ ≤ 1000000000000 * (n + 1) ^ 8 := Nat.mul_le_mul (by decide) hP18
      have hhdr : (n + 3) * (2100 * ppuTotal n + 1700) + 3500 * ppuTotal n + 3500 ≤
          5000000000000 * (n + 1) ^ 8 := by
        have h1 : (n + 3) * (2100 * ppuTotal n + 1700) ≤ (3 * (n + 1)) * (4000 * (20000 * (n + 1) ^ 3)) :=
          Nat.mul_le_mul (by omega) (Nat.le_trans (lin_m_le 2100 1700 4000 (ppuTotal n) hm1 (by decide))
            (Nat.mul_le_mul_left 4000 hm_le))
        have h2 : (3 * (n + 1)) * (4000 * (20000 * (n + 1) ^ 3)) = 240000000 * (n + 1) ^ 4 := by
          rw [Nat.mul_assoc 3 (n + 1), ← Nat.mul_assoc 4000 20000 ((n + 1) ^ 3),
              Nat.mul_left_comm (n + 1) (4000 * 20000) ((n + 1) ^ 3),
              ← Nat.mul_assoc 3 (4000 * 20000), Nat.mul_comm (n + 1) ((n + 1) ^ 3), ← Nat.pow_succ]
        have h3 : 3500 * ppuTotal n + 3500 ≤ 200000000 * (n + 1) ^ 4 := by
          calc 3500 * ppuTotal n + 3500
            _ ≤ 7000 * ppuTotal n := lin_m_le 3500 3500 7000 (ppuTotal n) hm1 (by decide)
            _ ≤ 7000 * (20000 * (n + 1) ^ 3) := Nat.mul_le_mul_left 7000 hm_le
            _ = 140000000 * (n + 1) ^ 3 := by rw [← Nat.mul_assoc]
            _ ≤ 200000000 * (n + 1) ^ 4 := Nat.mul_le_mul (by decide) hP34
        have h4 : (n + 3) * (2100 * ppuTotal n + 1700) + (3500 * ppuTotal n + 3500) ≤
            440000000 * (n + 1) ^ 4 := by
          have hsum : 240000000 * (n + 1) ^ 4 + 200000000 * (n + 1) ^ 4 = 440000000 * (n + 1) ^ 4 := by
            rw [← Nat.add_mul]
          exact hsum ▸ Nat.add_le_add (h2 ▸ h1) h3
        have h5 : 440000000 * (n + 1) ^ 4 ≤ 5000000000000 * (n + 1) ^ 8 :=
          Nat.mul_le_mul (by decide) hP48
        simpa only [Nat.add_assoc] using Nat.le_trans h4 h5
      have htot1 : 5000000000000 * (n + 1) ^ 8 + 24000000000000 * (n + 1) ^ 8 =
          29000000000000 * (n + 1) ^ 8 := by rw [← Nat.add_mul]
      have htot2 : 1000000000000 * (n + 1) ^ 8 + 29000000000000 * (n + 1) ^ 8 =
          30000000000000 * (n + 1) ^ 8 := by rw [← Nat.add_mul]
      exact htot2 ▸ Nat.add_le_add hsetup (htot1 ▸ Nat.add_le_add hhdr hbody'))

end PvsBQP.Stage4.RMEmitPostProcUnified
