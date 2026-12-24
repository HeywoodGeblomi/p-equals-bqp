import Stage4PostProc
import RMLib

/-!
# Stage 4 Step 3D (part 1): Register-machine (`RM`) quantum-gate emitter library

This file builds the reusable `RM.Stmt` quantum-circuit emitter primitives for
`RMEmitterFactorOpen`, directly targeting `UniformPvsBQP.encodeQuantumCircuit` and
`Stage4PolySize.polyTime_of_rm`.

## Proved here (zero `sorry`, standard axioms only)

### 1. Primitive quantum-gate `RM` emitters (exact `Runs` specs + linear step cost)
* `emitQHeader` — emits `encodeHeader (ρ rAnc) (ρ rOut)`.
* `emitQX` — emits `encodeQuantumGate (.x t)` when `ρ rT = t.val`.
* `emitQH` — emits `encodeQuantumGate (.h t)` when `ρ rT = t.val`.
* `emitQCNOT` — emits `encodeQuantumGate (.cnot c t h)` when `ρ rC = c.val`, `ρ rT = t.val`.
* `emitQToffoli` — emits `encodeQuantumGate (.toffoli c1 c2 t h1 h2)`.

### 2. Loop emitter for Hadamard base-selection layers
* `hRangeGates m b k hbk` — `k` Hadamard gates on consecutive wires `b, ..., b + k - 1`.
* `emitHRange` — `RM.Stmt` loop emitting `encodeQuantumGates (hRangeGates m b k hbk)` in
  quadratic cost `O(k * (b + k))` steps.

### 3. End-to-end `PUniformQuantum` pipeline demonstration via `polyTime_of_rm`
* `hadamardPrepFamily` — concrete `QuantumFamily` applying `H` to all `n` input wires.
* `hadamardPrepFamily_pUniform` — **PROVED**: `PUniformQuantum hadamardPrepFamily`,
  exercising the complete chain `RM.Stmt → polyTime_of_rm → PolyTimeComputable → PUniformQuantum`.

Nothing here claims `P = BQP` or closes `FactoringInUniformBQPOpen` yet.
-/

namespace PvsBQP
namespace Stage4
namespace RMEmit

open RM Stage4.PolySize

/-! ## 1. Primitive `RM` emitters for `encodeHeader` and all four `QGate` constructors -/

/-- Emit `encodeHeader (ρ rAnc) (ρ rOut) = encodeNat (ρ rAnc) ++ [.sep] ++ encodeNat (ρ rOut) ++ [.sep]`. -/
def emitQHeader {k : Nat} (rAnc rOut y q b t : Fin (k + 1)) : Stmt k :=
  .seq (emitNat rAnc y q b t)
    (.seq (.emit .sep)
      (.seq (emitNat rOut y q b t) (.emit .sep)))

/-- Emit `encodeQuantumGate (.x ⟨ρ rT, _⟩)`. -/
def emitQX {k : Nat} (rT y q b t : Fin (k + 1)) : Stmt k :=
  .seq (.emit .gX) (.seq (emitNat rT y q b t) (.emit .sep))

/-- Emit `encodeQuantumGate (.h ⟨ρ rT, _⟩)`. -/
def emitQH {k : Nat} (rT y q b t : Fin (k + 1)) : Stmt k :=
  .seq (.emit .gH) (.seq (emitNat rT y q b t) (.emit .sep))

/-- Emit `encodeQuantumGate (.cnot ⟨ρ rC, _⟩ ⟨ρ rT, _⟩ _)`. -/
def emitQCNOT {k : Nat} (rC rT y q b t : Fin (k + 1)) : Stmt k :=
  .seq (.emit .gCNOT)
    (.seq (emitNat rC y q b t)
      (.seq (.emit .sep)
        (.seq (emitNat rT y q b t) (.emit .sep))))

/-- Emit `encodeQuantumGate (.toffoli ⟨ρ rC1, _⟩ ⟨ρ rC2, _⟩ ⟨ρ rT, _⟩ _ _)`. -/
def emitQToffoli {k : Nat} (rC1 rC2 rT y q b t : Fin (k + 1)) : Stmt k :=
  .seq (.emit .gToffoli)
    (.seq (emitNat rC1 y q b t)
      (.seq (.emit .sep)
        (.seq (emitNat rC2 y q b t)
          (.seq (.emit .sep)
            (.seq (emitNat rT y q b t) (.emit .sep))))))

private theorem runs_emit {k : Nat} {w : List OutSym} (s : OutSym) (ρ : Regs k) (p : Nat) :
    Runs w (.emit s) ρ p ρ p 1 [s] :=
  ⟨1, Nat.le_refl 1, Exec.emit s ρ p⟩

private theorem runs_inc {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.inc r) ρ p (setR ρ r (ρ r + 1)) p 1 [] :=
  ⟨1, Nat.le_refl 1, Exec.inc r ρ p⟩

private theorem runs_dec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.dec r) ρ p (setR ρ r (ρ r - 1)) p 2 [] :=
  ⟨2, Nat.le_refl 2, Exec.dec r ρ p⟩

theorem emitQHeader_spec {k : Nat} {w : List OutSym} (rAnc rOut y q b t : Fin (k + 1))
    (hAy : rAnc ≠ y) (hAt : rAnc ≠ t) (hOy : rOut ≠ y) (hOt : rOut ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b)
    (ρ : Regs k) (p : Nat) (hy : ρ y = 0) (hq : ρ q = 0) (hb : ρ b = 0) (ht : ρ t = 0) :
    Runs w (emitQHeader rAnc rOut y q b t) ρ p ρ p
      (96 * ρ rAnc + 96 * ρ rOut + 18) (encodeHeader (ρ rAnc) (ρ rOut)) := by
  have h1 := emitNat_spec (w := w) rAnc y q b t hAy hAt hyq hyb hyt hqb ρ p hq hb ht
  have hset : setR ρ y 0 = ρ := by
    funext r; by_cases hr : r = y
    · subst hr; simp [setR_same, hy]
    · simp [setR_other _ _ hr]
  rw [hset, hy] at h1
  have h2 := runs_emit (w := w) .sep ρ p
  have h3 := emitNat_spec (w := w) rOut y q b t hOy hOt hyq hyb hyt hqb ρ p hq hb ht
  rw [hset, hy] at h3
  have h4 := runs_emit (w := w) .sep ρ p
  exact ((h1.seq (h2.seq (h3.seq h4))).mono (by omega)).out (by
    simp [encodeHeader])

theorem emitQX_spec {k m : Nat} {w : List OutSym} (rT y q b t : Fin (k + 1))
    (hTy : rT ≠ y) (hTt : rT ≠ t) (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b)
    (ρ : Regs k) (p : Nat) (hy : ρ y = 0) (hq : ρ q = 0) (hb : ρ b = 0) (ht : ρ t = 0)
    (tw : Fin m) (hval : ρ rT = tw.val) :
    Runs w (emitQX rT y q b t) ρ p ρ p
      (96 * tw.val + 10) (encodeQuantumGate (.x tw)) := by
  have hset : setR ρ y 0 = ρ := by
    funext r; by_cases hr : r = y
    · subst hr; simp [setR_same, hy]
    · simp [setR_other _ _ hr]
  have h1 := runs_emit (w := w) .gX ρ p
  have h2 := emitNat_spec (w := w) rT y q b t hTy hTt hyq hyb hyt hqb ρ p hq hb ht
  rw [hset, hy, hval] at h2
  have h3 := runs_emit (w := w) .sep ρ p
  exact ((h1.seq (h2.seq h3)).mono (by omega)).out (by
    simp [encodeQuantumGate])

theorem emitQH_spec {k m : Nat} {w : List OutSym} (rT y q b t : Fin (k + 1))
    (hTy : rT ≠ y) (hTt : rT ≠ t) (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b)
    (ρ : Regs k) (p : Nat) (hy : ρ y = 0) (hq : ρ q = 0) (hb : ρ b = 0) (ht : ρ t = 0)
    (tw : Fin m) (hval : ρ rT = tw.val) :
    Runs w (emitQH rT y q b t) ρ p ρ p
      (96 * tw.val + 10) (encodeQuantumGate (.h tw)) := by
  have hset : setR ρ y 0 = ρ := by
    funext r; by_cases hr : r = y
    · subst hr; simp [setR_same, hy]
    · simp [setR_other _ _ hr]
  have h1 := runs_emit (w := w) .gH ρ p
  have h2 := emitNat_spec (w := w) rT y q b t hTy hTt hyq hyb hyt hqb ρ p hq hb ht
  rw [hset, hy, hval] at h2
  have h3 := runs_emit (w := w) .sep ρ p
  exact ((h1.seq (h2.seq h3)).mono (by omega)).out (by
    simp [encodeQuantumGate])

theorem emitQCNOT_spec {k m : Nat} {w : List OutSym} (rC rT y q b t : Fin (k + 1))
    (hCy : rC ≠ y) (hCt : rC ≠ t) (hTy : rT ≠ y) (hTt : rT ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b)
    (ρ : Regs k) (p : Nat) (hy : ρ y = 0) (hq : ρ q = 0) (hb : ρ b = 0) (ht : ρ t = 0)
    (cw tw : Fin m) (hne : cw ≠ tw) (hC : ρ rC = cw.val) (hT : ρ rT = tw.val) :
    Runs w (emitQCNOT rC rT y q b t) ρ p ρ p
      (96 * cw.val + 96 * tw.val + 19) (encodeQuantumGate (.cnot cw tw hne)) := by
  have hset : setR ρ y 0 = ρ := by
    funext r; by_cases hr : r = y
    · subst hr; simp [setR_same, hy]
    · simp [setR_other _ _ hr]
  have h1 := runs_emit (w := w) .gCNOT ρ p
  have h2 := emitNat_spec (w := w) rC y q b t hCy hCt hyq hyb hyt hqb ρ p hq hb ht
  rw [hset, hy, hC] at h2
  have h3 := runs_emit (w := w) .sep ρ p
  have h4 := emitNat_spec (w := w) rT y q b t hTy hTt hyq hyb hyt hqb ρ p hq hb ht
  rw [hset, hy, hT] at h4
  have h5 := runs_emit (w := w) .sep ρ p
  exact ((h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono (by omega)).out (by
    simp [encodeQuantumGate])

theorem emitQToffoli_spec {k m : Nat} {w : List OutSym} (rC1 rC2 rT y q b t : Fin (k + 1))
    (h1y : rC1 ≠ y) (h1t : rC1 ≠ t) (h2y : rC2 ≠ y) (h2t : rC2 ≠ t)
    (hTy : rT ≠ y) (hTt : rT ≠ t) (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b)
    (ρ : Regs k) (p : Nat) (hy : ρ y = 0) (hq : ρ q = 0) (hb : ρ b = 0) (ht : ρ t = 0)
    (c1w c2w tw : Fin m) (hn1 : c1w ≠ tw) (hn2 : c2w ≠ tw)
    (h1v : ρ rC1 = c1w.val) (h2v : ρ rC2 = c2w.val) (hTv : ρ rT = tw.val) :
    Runs w (emitQToffoli rC1 rC2 rT y q b t) ρ p ρ p
      (96 * c1w.val + 96 * c2w.val + 96 * tw.val + 28)
      (encodeQuantumGate (.toffoli c1w c2w tw hn1 hn2)) := by
  have hset : setR ρ y 0 = ρ := by
    funext r; by_cases hr : r = y
    · subst hr; simp [setR_same, hy]
    · simp [setR_other _ _ hr]
  have s1 := runs_emit (w := w) .gToffoli ρ p
  have s2 := emitNat_spec (w := w) rC1 y q b t h1y h1t hyq hyb hyt hqb ρ p hq hb ht
  rw [hset, hy, h1v] at s2
  have s3 := runs_emit (w := w) .sep ρ p
  have s4 := emitNat_spec (w := w) rC2 y q b t h2y h2t hyq hyb hyt hqb ρ p hq hb ht
  rw [hset, hy, h2v] at s4
  have s5 := runs_emit (w := w) .sep ρ p
  have s6 := emitNat_spec (w := w) rT y q b t hTy hTt hyq hyb hyt hqb ρ p hq hb ht
  rw [hset, hy, hTv] at s6
  have s7 := runs_emit (w := w) .sep ρ p
  exact ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq s7)))))).mono (by omega)).out (by
    simp [encodeQuantumGate])

/-! ## 2. Loop emitter for consecutive Hadamard layers (`hRangeGates`) -/

/-- `k` Hadamard gates on consecutive wires `b, b + 1, ..., b + k - 1`. -/
def hRangeGates (m : Nat) : (b k : Nat) → b + k ≤ m → List (QGate m)
  | _, 0, _ => []
  | b, k + 1, h => .h ⟨b, by omega⟩ :: hRangeGates m (b + 1) k (by omega)

/-- `RM` loop: while `rCnt ≠ 0`, emit `H(rIdx)`, increment `rIdx`, decrement `rCnt`. -/
def emitHRange {k : Nat} (rCnt rIdx y q b t : Fin (k + 1)) : Stmt k :=
  .whileNZ rCnt (.seq (emitQH rIdx y q b t) (.seq (.inc rIdx) (.dec rCnt)))

theorem emitHRange_spec {k m : Nat} {w : List OutSym} (rCnt rIdx y q b t : Fin (k + 1))
    (hCI : rCnt ≠ rIdx) (hCy : rCnt ≠ y) (hCq : rCnt ≠ q) (hCb : rCnt ≠ b) (hCt : rCnt ≠ t)
    (hIy : rIdx ≠ y) (hIq : rIdx ≠ q) (hIb : rIdx ≠ b) (hIt : rIdx ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) :
    ∀ (cnt idx : Nat) (h : idx + cnt ≤ m) (ρ : Regs k) (p : Nat),
      ρ rCnt = cnt → ρ rIdx = idx → ρ y = 0 → ρ q = 0 → ρ b = 0 → ρ t = 0 →
      Runs w (emitHRange rCnt rIdx y q b t) ρ p
        (setR (setR ρ rIdx (idx + cnt)) rCnt 0) p
        (cnt * (96 * (idx + cnt) + 17) + 2)
        (encodeQuantumGates (hRangeGates m idx cnt h))
  | 0, idx, _, ρ, p, hC, hI, _, _, _, _ => by
    have hset : setR (setR ρ rIdx (idx + 0)) rCnt 0 = ρ := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same, hC]
      · rw [setR_other _ _ h1]
        by_cases h2 : r = rIdx
        · subst h2; simp [setR_same, hI]
        · simp [setR_other _ _ h2]
    rw [hset]
    exact ⟨2, by omega, Exec.whileZ hC⟩
  | cnt + 1, idx, h, ρ, p, hC, hI, hy, hq, hb, ht => by
    have hstep1 := emitQH_spec (w := w) (m := m) rIdx y q b t hIy hIt hyq hyb hyt hqb
      ρ p hy hq hb ht ⟨idx, by omega⟩ hI
    have hstep2 := runs_inc (w := w) rIdx ρ p
    have hstep3 := runs_dec (w := w) rCnt (setR ρ rIdx (ρ rIdx + 1)) p
    have hbody := hstep1.seq (hstep2.seq hstep3)
    set ρ1 := setR (setR ρ rIdx (ρ rIdx + 1)) rCnt (setR ρ rIdx (ρ rIdx + 1) rCnt - 1)
    have hC1 : ρ1 rCnt = cnt := by
      simp [ρ1, setR_same, setR_other _ _ hCI, hC]
    have hI1 : ρ1 rIdx = idx + 1 := by
      simp [ρ1, setR_other _ _ hCI.symm, setR_same, hI]
    have hy1 : ρ1 y = 0 := by simp [ρ1, setR_other _ _ hCy.symm, setR_other _ _ hIy.symm, hy]
    have hq1 : ρ1 q = 0 := by simp [ρ1, setR_other _ _ hCq.symm, setR_other _ _ hIq.symm, hq]
    have hb1 : ρ1 b = 0 := by simp [ρ1, setR_other _ _ hCb.symm, setR_other _ _ hIb.symm, hb]
    have ht1 : ρ1 t = 0 := by simp [ρ1, setR_other _ _ hCt.symm, setR_other _ _ hIt.symm, ht]
    have hrest := emitHRange_spec (m := m) (w := w) rCnt rIdx y q b t hCI hCy hCq hCb hCt hIy hIq hIb hIt
      hyq hyb hyt hqb cnt (idx + 1) (by omega) ρ1 p hC1 hI1 hy1 hq1 hb1 ht1
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := hrest
    have hρfinal : setR (setR ρ1 rIdx (idx + 1 + cnt)) rCnt 0 =
        setR (setR ρ rIdx (idx + (cnt + 1))) rCnt 0 := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same]
      · rw [setR_other _ _ h1, setR_other _ _ h1]
        by_cases h2 : r = rIdx
        · subst h2; simp [setR_same]; omega
        · simp [ρ1, setR_other _ _ h2, setR_other _ _ h1]
    rw [hρfinal] at he2
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · have hle1 : 96 * idx + 17 ≤ 96 * (idx + (cnt + 1)) + 17 := by omega
      have hmul : (cnt + 1) * (96 * (idx + (cnt + 1)) + 17) =
          cnt * (96 * (idx + (cnt + 1)) + 17) + (96 * (idx + (cnt + 1)) + 17) := by
        rw [Nat.add_mul, Nat.one_mul]
      have heq : idx + 1 + cnt = idx + (cnt + 1) := by omega
      rw [heq] at hc2
      omega
    · have hnz : ρ rCnt ≠ 0 := by omega
      have he := Exec.whileS hnz he1 he2
      simpa [emitHRange, encodeQuantumGates, hRangeGates] using he

/-! ## 3. End-to-end `PUniformQuantum` proof via `polyTime_of_rm` -/

/-- Concrete `QuantumFamily` applying `H` to all `n` input wires (1 ancilla, output = `n`). -/
def hadamardPrepFamily : QuantumFamily := fun n =>
  { ancillas := 1
    gates := hRangeGates (n + 1) 0 n (by omega)
    output := ⟨n, by omega⟩ }

/-- 7-register `RM` emitter for `hadamardPrepFamily` (register `0` starts at `n`;
    registers `1..6` start at `0`). -/
private def emitHadamardPrep : Stmt 6 :=
  .seq (.inc 1)
    (.seq (emitQHeader 1 0 3 4 5 6)
      (emitHRange 0 2 3 4 5 6))

/-- **PROVED.** `hadamardPrepFamily` is P-uniform (`PUniformQuantum`), proved end-to-end
    through `emitQHeader`, `emitHRange`, and `Stage4PolySize.polyTime_of_rm`. -/
theorem hadamardPrepFamily_pUniform : PUniformQuantum hadamardPrepFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitHadamardPrep
    (fun n => encodeQuantumCircuit (hadamardPrepFamily n))
    (fun n => 96 * (n + 1) ^ 2 + 120 * (n + 1) + 200)
    (by
      refine ⟨416, 2, fun n => ?_⟩
      have h1 : n + 1 ≤ (n + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      have h2 : 1 ≤ (n + 1) ^ 2 := Nat.le_trans (Nat.succ_pos n) h1
      dsimp only; omega)
    (fun n => ?_)
  set ρ0 := regs0 6 n
  have h1 := runs_inc (w := []) (1 : Fin 7) ρ0 0
  set ρ1 := setR ρ0 1 (ρ0 1 + 1)
  have h1_val : ρ1 1 = 1 := by simp [ρ1, ρ0, regs0, setR_same]
  have h0_val : ρ1 0 = n := by simp [ρ1, ρ0, regs0, setR_other]
  have h2_val : ρ1 2 = 0 := by simp [ρ1, ρ0, regs0, setR_other]
  have h3_val : ρ1 3 = 0 := by simp [ρ1, ρ0, regs0, setR_other]
  have h4_val : ρ1 4 = 0 := by simp [ρ1, ρ0, regs0, setR_other]
  have h5_val : ρ1 5 = 0 := by simp [ρ1, ρ0, regs0, setR_other]
  have h6_val : ρ1 6 = 0 := by simp [ρ1, ρ0, regs0, setR_other]
  have h2 := emitQHeader_spec (w := []) (1 : Fin 7) 0 3 4 5 6
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    ρ1 0 h3_val h4_val h5_val h6_val
  rw [h1_val, h0_val] at h2
  have h3 := emitHRange_spec (w := []) (m := n + 1) (0 : Fin 7) 2 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    n 0 (by omega) ρ1 0 h0_val h2_val h3_val h4_val h5_val h6_val
  obtain ⟨c, hc, he⟩ := h1.seq (h2.seq h3)
  refine ⟨setR (setR ρ1 2 (0 + n)) 0 0, 0, c, ?_, ?_⟩
  · have hmul : n * (96 * (0 + n) + 17) ≤ 96 * (n + 1) ^ 2 + 17 * (n + 1) := by
      rw [Nat.zero_add, Nat.mul_add, Nat.pow_two]
      have hsq : n * (96 * n) ≤ 96 * ((n + 1) * (n + 1)) := by
        have : n * (96 * n) = 96 * (n * n) := by rw [Nat.mul_left_comm]
        rw [this]
        exact Nat.mul_le_mul_left 96 (Nat.mul_le_mul (by omega) (by omega))
      omega
    omega
  · simpa [emitHadamardPrep, encodeQuantumCircuit, hadamardPrepFamily, List.append_assoc] using he

end RMEmit
end Stage4
end PvsBQP
