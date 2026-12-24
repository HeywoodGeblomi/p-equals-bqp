import Stage4RMEmit

/-!
# Stage 4 Step 3D (part 2): Compositional `RM` emitters for compiled `AG` sub-circuits

This file bridges the reversible `AG` arithmetic library (`Stage4Arith.lean`, `Stage4PostProc.lean`,
`Stage4DivVerify.lean`) to the register-machine quantum-circuit emitter (`Stage4RMEmit.lean`) and
`UniformPvsBQP.encodeQuantumCircuit`.

## Proved here (zero `sorry`, standard axioms only)

### 1. Compositional encoding laws for `AG.compile`
* `encodeQuantumGates_append`
* `encodeQuantumGates_compile_append`
* `encodeQuantumGates_compile_x`, `encodeQuantumGates_compile_cx`, `encodeQuantumGates_compile_ccx`

### 2. Loop `RM.Stmt` emitters for core `AG` primitives (exact `Runs` specs + polynomial step bounds)
* `emitNotG` / `emitNotG_spec` — emits `encodeQuantumGates (compile m (notG d cnt))`.
* `emitCopyG` / `emitCopyG_spec` — emits `encodeQuantumGates (compile m (copyG s d cnt))`.
* `emitCCopyG` / `emitCCopyG_spec` — emits `encodeQuantumGates (compile m (ccopyG q s d cnt))`.

### 3. End-to-end `PUniformQuantum` proof for a multi-layer `AG`-compiled circuit family
* `agCopyNotFamily` — concrete `QuantumFamily` running `compile (n + (n + 1)) (copyG 0 n n ++ notG n n)`.
* `agCopyNotFamily_pUniform` — **PROVED**: `PUniformQuantum agCopyNotFamily` via
  `emitQHeader`, `emitCopyG`, `emitNotG`, `encodeQuantumGates_compile_append`, and `polyTime_of_rm`.

Nothing here claims `P = BQP` or closes `FactoringInUniformBQPOpen` yet.
-/

namespace PvsBQP
namespace Stage4
namespace RMEmitAG

open RM Stage4.Arith Stage4.PolySize Stage4.RMEmit

/-! ## 1. Compositional encoding laws for `AG.compile` -/

theorem encodeQuantumGates_append {m : Nat} :
    ∀ (g1 g2 : List (QGate m)),
      encodeQuantumGates (g1 ++ g2) = encodeQuantumGates g1 ++ encodeQuantumGates g2
  | [], _ => rfl
  | g :: g1, g2 => by
    simp only [List.cons_append, encodeQuantumGates, encodeQuantumGates_append g1 g2, List.append_assoc]

theorem compile_append (m : Nat) (L1 L2 : List AG) :
    compile m (L1 ++ L2) = compile m L1 ++ compile m L2 := by
  simp [compile, List.flatMap_append]

theorem encodeQuantumGates_compile_append (m : Nat) (L1 L2 : List AG) :
    encodeQuantumGates (compile m (L1 ++ L2)) =
      encodeQuantumGates (compile m L1) ++ encodeQuantumGates (compile m L2) := by
  rw [compile_append, encodeQuantumGates_append]

theorem encodeQuantumGates_compile_x {m d : Nat} (hd : d < m) (L : List AG) :
    encodeQuantumGates (compile m (.x d :: L)) =
      encodeQuantumGate (QGate.x ⟨d, hd⟩) ++ encodeQuantumGates (compile m L) := by
  simp [compile, AG.toQ, hd, encodeQuantumGates]

theorem encodeQuantumGates_compile_cx {m s d : Nat} (hs : s < m) (hd : d < m) (hne : s ≠ d)
    (L : List AG) :
    encodeQuantumGates (compile m (.cx s d :: L)) =
      encodeQuantumGate (QGate.cnot ⟨s, hs⟩ ⟨d, hd⟩ (fun e => hne (congrArg Fin.val e))) ++
        encodeQuantumGates (compile m L) := by
  have h : s < m ∧ d < m ∧ s ≠ d := ⟨hs, hd, hne⟩
  simp [compile, AG.toQ, h, encodeQuantumGates]

theorem encodeQuantumGates_compile_ccx {m q s d : Nat} (hq : q < m) (hs : s < m) (hd : d < m)
    (hqt : q ≠ d) (hst : s ≠ d) (L : List AG) :
    encodeQuantumGates (compile m (.ccx q s d :: L)) =
      encodeQuantumGate (QGate.toffoli ⟨q, hq⟩ ⟨s, hs⟩ ⟨d, hd⟩
        (fun e => hqt (congrArg Fin.val e)) (fun e => hst (congrArg Fin.val e))) ++
        encodeQuantumGates (compile m L) := by
  have h : q < m ∧ s < m ∧ d < m ∧ q ≠ d ∧ s ≠ d := ⟨hq, hs, hd, hqt, hst⟩
  simp [compile, AG.toQ, h, encodeQuantumGates]

private theorem runs_inc {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.inc r) ρ p (setR ρ r (ρ r + 1)) p 1 [] :=
  ⟨1, Nat.le_refl 1, Exec.inc r ρ p⟩

private theorem runs_dec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.dec r) ρ p (setR ρ r (ρ r - 1)) p 2 [] :=
  ⟨2, Nat.le_refl 2, Exec.dec r ρ p⟩

/-! ## 2. `RM` loop emitters for `notG`, `copyG`, and `ccopyG` -/

/-- `RM` loop emitting `compile m (notG d cnt)` where `ρ rCnt = cnt` and `ρ rD = d`.
    Leaves `rCnt = 0`, `rD = d + cnt`, and all other registers unchanged. -/
def emitNotG {k : Nat} (rCnt rD y q b t : Fin (k + 1)) : Stmt k :=
  .whileNZ rCnt
    (.seq (emitQX rD y q b t)
      (.seq (.inc rD) (.dec rCnt)))

theorem emitNotG_spec {k m : Nat} {w : List OutSym} (rCnt rD y q b t : Fin (k + 1))
    (hCD : rCnt ≠ rD) (hCy : rCnt ≠ y) (hCq : rCnt ≠ q) (hCb : rCnt ≠ b) (hCt : rCnt ≠ t)
    (hDy : rD ≠ y) (hDq : rD ≠ q) (hDb : rD ≠ b) (hDt : rD ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) :
    ∀ (cnt d : Nat) (_hdm : d + cnt ≤ m) (ρ : Regs k) (p : Nat),
      ρ rCnt = cnt → ρ rD = d →
      ρ y = 0 → ρ q = 0 → ρ b = 0 → ρ t = 0 →
      Runs w (emitNotG rCnt rD y q b t) ρ p
        (setR (setR ρ rD (d + cnt)) rCnt 0) p
        (cnt * (96 * (d + cnt) + 17) + 2)
        (encodeQuantumGates (compile m (notG d cnt)))
  | 0, d, _, ρ, p, hC, hD, _, _, _, _ => by
    have hρ : setR (setR ρ rD (d + 0)) rCnt 0 = ρ := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same, hC]
      · rw [setR_other _ _ h1]
        by_cases h2 : r = rD
        · subst h2; simp [setR_same, hD]
        · simp [setR_other _ _ h2]
    rw [hρ]
    exact ⟨2, by omega, by
      simpa [emitNotG, notG, compile, encodeQuantumGates] using Exec.whileZ (w := w) hC⟩
  | cnt + 1, d, hdm, ρ, p, hC, hD, hy, hq, hb, ht => by
    have hstep1 := emitQX_spec (m := m) (w := w) rD y q b t hDy hDt hyq hyb hyt hqb
      ρ p hy hq hb ht ⟨d, by omega⟩ hD
    have hstep2 := runs_inc (w := w) rD ρ p
    have hstep3 := runs_dec (w := w) rCnt (setR ρ rD (ρ rD + 1)) p
    have hbody := hstep1.seq (hstep2.seq hstep3)
    set ρ1 := setR (setR ρ rD (ρ rD + 1)) rCnt (setR ρ rD (ρ rD + 1) rCnt - 1)
    have hC1 : ρ1 rCnt = cnt := by simp [ρ1, setR_same, setR_other _ _ hCD, hC]
    have hD1 : ρ1 rD = d + 1 := by simp [ρ1, setR_other _ _ hCD.symm, setR_same, hD]
    have hy1 : ρ1 y = 0 := by simp [ρ1, setR_other _ _ hCy.symm, setR_other _ _ hDy.symm, hy]
    have hq1 : ρ1 q = 0 := by simp [ρ1, setR_other _ _ hCq.symm, setR_other _ _ hDq.symm, hq]
    have hb1 : ρ1 b = 0 := by simp [ρ1, setR_other _ _ hCb.symm, setR_other _ _ hDb.symm, hb]
    have ht1 : ρ1 t = 0 := by simp [ρ1, setR_other _ _ hCt.symm, setR_other _ _ hDt.symm, ht]
    have hrest := emitNotG_spec (m := m) (w := w) rCnt rD y q b t
      hCD hCy hCq hCb hCt hDy hDq hDb hDt hyq hyb hyt hqb
      cnt (d + 1) (by omega) ρ1 p hC1 hD1 hy1 hq1 hb1 ht1
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := hrest
    have hρfinal : setR (setR ρ1 rD (d + 1 + cnt)) rCnt 0 =
        setR (setR ρ rD (d + (cnt + 1))) rCnt 0 := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same]
      · rw [setR_other _ _ h1, setR_other _ _ h1]
        by_cases h2 : r = rD
        · subst h2; simp [setR_same]; omega
        · simp [ρ1, setR_other _ _ h2, setR_other _ _ h1]
    rw [hρfinal] at he2
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · have hle1 : 96 * d + 17 ≤ 96 * (d + (cnt + 1)) + 17 := by omega
      have hmul : (cnt + 1) * (96 * (d + (cnt + 1)) + 17) =
          cnt * (96 * (d + (cnt + 1)) + 17) + (96 * (d + (cnt + 1)) + 17) := by
        rw [Nat.add_mul, Nat.one_mul]
      have heq : d + 1 + cnt = d + (cnt + 1) := by omega
      rw [heq] at hc2
      omega
    · have hnz : ρ rCnt ≠ 0 := by omega
      have he := Exec.whileS hnz he1 he2
      have hcomp := encodeQuantumGates_compile_x (m := m) (d := d) (by omega) (notG (d + 1) cnt)
      simpa [emitNotG, notG, hcomp] using he

/-- `RM` loop emitting `compile m (copyG s d cnt)` where `ρ rCnt = cnt`, `ρ rS = s`, `ρ rD = d`.
    Leaves `rCnt = 0`, `rS = s + cnt`, `rD = d + cnt`, and all other registers unchanged. -/
def emitCopyG {k : Nat} (rCnt rS rD y q b t : Fin (k + 1)) : Stmt k :=
  .whileNZ rCnt
    (.seq (emitQCNOT rS rD y q b t)
      (.seq (.inc rS) (.seq (.inc rD) (.dec rCnt))))

theorem emitCopyG_spec {k m : Nat} {w : List OutSym} (rCnt rS rD y q b t : Fin (k + 1))
    (hCS : rCnt ≠ rS) (hCD : rCnt ≠ rD) (hCy : rCnt ≠ y) (hCq : rCnt ≠ q) (hCb : rCnt ≠ b) (hCt : rCnt ≠ t)
    (hSD : rS ≠ rD) (hSy : rS ≠ y) (hSq : rS ≠ q) (hSb : rS ≠ b) (hSt : rS ≠ t)
    (hDy : rD ≠ y) (hDq : rD ≠ q) (hDb : rD ≠ b) (hDt : rD ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) :
    ∀ (cnt s d : Nat) (_hsm : s + cnt ≤ m) (_hdm : d + cnt ≤ m) (_hsd : s ≠ d) (ρ : Regs k) (p : Nat),
      ρ rCnt = cnt → ρ rS = s → ρ rD = d →
      ρ y = 0 → ρ q = 0 → ρ b = 0 → ρ t = 0 →
      Runs w (emitCopyG rCnt rS rD y q b t) ρ p
        (setR (setR (setR ρ rS (s + cnt)) rD (d + cnt)) rCnt 0) p
        (cnt * (96 * (s + cnt) + 96 * (d + cnt) + 27) + 2)
        (encodeQuantumGates (compile m (copyG s d cnt)))
  | 0, s, d, _, _, _, ρ, p, hC, hS, hD, _, _, _, _ => by
    have hρ : setR (setR (setR ρ rS (s + 0)) rD (d + 0)) rCnt 0 = ρ := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same, hC]
      · rw [setR_other _ _ h1]
        by_cases h2 : r = rD
        · subst h2; simp [setR_same, hD]
        · rw [setR_other _ _ h2]
          by_cases h3 : r = rS
          · subst h3; simp [setR_same, hS]
          · simp [setR_other _ _ h3]
    rw [hρ]
    exact ⟨2, by omega, by
      simpa [emitCopyG, copyG, compile, encodeQuantumGates] using Exec.whileZ (w := w) hC⟩
  | cnt + 1, s, d, hsm, hdm, hsd, ρ, p, hC, hS, hD, hy, hq, hb, ht => by
    have hstep1 := emitQCNOT_spec (m := m) (w := w) rS rD y q b t hSy hSt hDy hDt hyq hyb hyt hqb
      ρ p hy hq hb ht ⟨s, by omega⟩ ⟨d, by omega⟩ (fun e => hsd (congrArg Fin.val e)) hS hD
    have hstep2 := runs_inc (w := w) rS ρ p
    have hstep3 := runs_inc (w := w) rD (setR ρ rS (ρ rS + 1)) p
    have hstep4 := runs_dec (w := w) rCnt (setR (setR ρ rS (ρ rS + 1)) rD (setR ρ rS (ρ rS + 1) rD + 1)) p
    have hbody := hstep1.seq (hstep2.seq (hstep3.seq hstep4))
    set ρ1 := setR (setR (setR ρ rS (ρ rS + 1)) rD (setR ρ rS (ρ rS + 1) rD + 1)) rCnt
      (setR (setR ρ rS (ρ rS + 1)) rD (setR ρ rS (ρ rS + 1) rD + 1) rCnt - 1)
    have hC1 : ρ1 rCnt = cnt := by
      simp [ρ1, setR_same, setR_other _ _ hCD, setR_other _ _ hCS, hC]
    have hS1 : ρ1 rS = s + 1 := by
      simp [ρ1, setR_other _ _ hCS.symm, setR_other _ _ hSD, setR_same, hS]
    have hD1 : ρ1 rD = d + 1 := by
      simp [ρ1, setR_other _ _ hCD.symm, setR_same, setR_other _ _ hSD.symm, hD]
    have hy1 : ρ1 y = 0 := by
      simp [ρ1, setR_other _ _ hCy.symm, setR_other _ _ hDy.symm, setR_other _ _ hSy.symm, hy]
    have hq1 : ρ1 q = 0 := by
      simp [ρ1, setR_other _ _ hCq.symm, setR_other _ _ hDq.symm, setR_other _ _ hSq.symm, hq]
    have hb1 : ρ1 b = 0 := by
      simp [ρ1, setR_other _ _ hCb.symm, setR_other _ _ hDb.symm, setR_other _ _ hSb.symm, hb]
    have ht1 : ρ1 t = 0 := by
      simp [ρ1, setR_other _ _ hCt.symm, setR_other _ _ hDt.symm, setR_other _ _ hSt.symm, ht]
    have hrest := emitCopyG_spec (m := m) (w := w) rCnt rS rD y q b t
      hCS hCD hCy hCq hCb hCt hSD hSy hSq hSb hSt hDy hDq hDb hDt hyq hyb hyt hqb
      cnt (s + 1) (d + 1) (by omega) (by omega) (by omega) ρ1 p hC1 hS1 hD1 hy1 hq1 hb1 ht1
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := hrest
    have hρfinal : setR (setR (setR ρ1 rS (s + 1 + cnt)) rD (d + 1 + cnt)) rCnt 0 =
        setR (setR (setR ρ rS (s + (cnt + 1))) rD (d + (cnt + 1))) rCnt 0 := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same]
      · rw [setR_other _ _ h1, setR_other _ _ h1]
        by_cases h2 : r = rD
        · subst h2; simp [setR_same]; omega
        · rw [setR_other _ _ h2, setR_other _ _ h2]
          by_cases h3 : r = rS
          · subst h3; simp [setR_same]; omega
          · simp [ρ1, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
    rw [hρfinal] at he2
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · have hle1 : 96 * s + 96 * d + 27 ≤ 96 * (s + (cnt + 1)) + 96 * (d + (cnt + 1)) + 27 := by omega
      have hmul : (cnt + 1) * (96 * (s + (cnt + 1)) + 96 * (d + (cnt + 1)) + 27) =
          cnt * (96 * (s + (cnt + 1)) + 96 * (d + (cnt + 1)) + 27) +
            (96 * (s + (cnt + 1)) + 96 * (d + (cnt + 1)) + 27) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hs_eq : s + 1 + cnt = s + (cnt + 1) := by omega
      have hd_eq : d + 1 + cnt = d + (cnt + 1) := by omega
      rw [hs_eq, hd_eq] at hc2
      omega
    · have hnz : ρ rCnt ≠ 0 := by omega
      have he := Exec.whileS hnz he1 he2
      have hcomp := encodeQuantumGates_compile_cx (m := m) (s := s) (d := d)
        (by omega) (by omega) hsd (copyG (s + 1) (d + 1) cnt)
      simpa [emitCopyG, copyG, hcomp] using he

/-- `RM` loop emitting `compile m (ccopyG qW s d cnt)` where `ρ rCnt = cnt`, `ρ rQ = qW`,
    `ρ rS = s`, `ρ rD = d`. Leaves `rCnt = 0`, `rS = s + cnt`, `rD = d + cnt`, `rQ = qW`. -/
def emitCCopyG {k : Nat} (rCnt rQ rS rD y q b t : Fin (k + 1)) : Stmt k :=
  .whileNZ rCnt
    (.seq (emitQToffoli rQ rS rD y q b t)
      (.seq (.inc rS) (.seq (.inc rD) (.dec rCnt))))

theorem emitCCopyG_spec {k m : Nat} {w : List OutSym} (rCnt rQ rS rD y q b t : Fin (k + 1))
    (hCQ : rCnt ≠ rQ) (hCS : rCnt ≠ rS) (hCD : rCnt ≠ rD)
    (hCy : rCnt ≠ y) (hCq : rCnt ≠ q) (hCb : rCnt ≠ b) (hCt : rCnt ≠ t)
    (hQS : rQ ≠ rS) (hQD : rQ ≠ rD)
    (hQy : rQ ≠ y) (hQt : rQ ≠ t)
    (hSD : rS ≠ rD) (hSy : rS ≠ y) (hSq : rS ≠ q) (hSb : rS ≠ b) (hSt : rS ≠ t)
    (hDy : rD ≠ y) (hDq : rD ≠ q) (hDb : rD ≠ b) (hDt : rD ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) :
    ∀ (cnt qW s d : Nat) (_hqm : qW < m) (_hsm : s + cnt ≤ m) (_hdm : d + cnt ≤ m)
      (_hqd : qW < d ∨ d + cnt ≤ qW) (_hsd : s ≠ d) (ρ : Regs k) (p : Nat),
      ρ rCnt = cnt → ρ rQ = qW → ρ rS = s → ρ rD = d →
      ρ y = 0 → ρ q = 0 → ρ b = 0 → ρ t = 0 →
      Runs w (emitCCopyG rCnt rQ rS rD y q b t) ρ p
        (setR (setR (setR ρ rS (s + cnt)) rD (d + cnt)) rCnt 0) p
        (cnt * (96 * qW + 96 * (s + cnt) + 96 * (d + cnt) + 36) + 2)
        (encodeQuantumGates (compile m (ccopyG qW s d cnt)))
  | 0, qW, s, d, _, _, _, _, _, ρ, p, hC, _, hS, hD, _, _, _, _ => by
    have hρ : setR (setR (setR ρ rS (s + 0)) rD (d + 0)) rCnt 0 = ρ := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same, hC]
      · rw [setR_other _ _ h1]
        by_cases h2 : r = rD
        · subst h2; simp [setR_same, hD]
        · rw [setR_other _ _ h2]
          by_cases h3 : r = rS
          · subst h3; simp [setR_same, hS]
          · simp [setR_other _ _ h3]
    rw [hρ]
    exact ⟨2, by omega, by
      simpa [emitCCopyG, ccopyG, compile, encodeQuantumGates] using Exec.whileZ (w := w) hC⟩
  | cnt + 1, qW, s, d, hqm, hsm, hdm, hqd, hsd, ρ, p, hC, hQ, hS, hD, hy, hq, hb, ht => by
    have hqne : qW ≠ d := by omega
    have hstep1 := emitQToffoli_spec (m := m) (w := w) rQ rS rD y q b t
      hQy hQt hSy hSt hDy hDt hyq hyb hyt hqb
      ρ p hy hq hb ht ⟨qW, hqm⟩ ⟨s, by omega⟩ ⟨d, by omega⟩
      (fun e => hqne (congrArg Fin.val e)) (fun e => hsd (congrArg Fin.val e)) hQ hS hD
    have hstep2 := runs_inc (w := w) rS ρ p
    have hstep3 := runs_inc (w := w) rD (setR ρ rS (ρ rS + 1)) p
    have hstep4 := runs_dec (w := w) rCnt (setR (setR ρ rS (ρ rS + 1)) rD (setR ρ rS (ρ rS + 1) rD + 1)) p
    have hbody := hstep1.seq (hstep2.seq (hstep3.seq hstep4))
    set ρ1 := setR (setR (setR ρ rS (ρ rS + 1)) rD (setR ρ rS (ρ rS + 1) rD + 1)) rCnt
      (setR (setR ρ rS (ρ rS + 1)) rD (setR ρ rS (ρ rS + 1) rD + 1) rCnt - 1)
    have hC1 : ρ1 rCnt = cnt := by
      simp [ρ1, setR_same, setR_other _ _ hCD, setR_other _ _ hCS, hC]
    have hQ1 : ρ1 rQ = qW := by
      simp [ρ1, setR_other _ _ hCQ.symm, setR_other _ _ hQD, setR_other _ _ hQS, hQ]
    have hS1 : ρ1 rS = s + 1 := by
      simp [ρ1, setR_other _ _ hCS.symm, setR_other _ _ hSD, setR_same, hS]
    have hD1 : ρ1 rD = d + 1 := by
      simp [ρ1, setR_other _ _ hCD.symm, setR_same, setR_other _ _ hSD.symm, hD]
    have hy1 : ρ1 y = 0 := by
      simp [ρ1, setR_other _ _ hCy.symm, setR_other _ _ hDy.symm, setR_other _ _ hSy.symm, hy]
    have hq1 : ρ1 q = 0 := by
      simp [ρ1, setR_other _ _ hCq.symm, setR_other _ _ hDq.symm, setR_other _ _ hSq.symm, hq]
    have hb1 : ρ1 b = 0 := by
      simp [ρ1, setR_other _ _ hCb.symm, setR_other _ _ hDb.symm, setR_other _ _ hSb.symm, hb]
    have ht1 : ρ1 t = 0 := by
      simp [ρ1, setR_other _ _ hCt.symm, setR_other _ _ hDt.symm, setR_other _ _ hSt.symm, ht]
    have hrest := emitCCopyG_spec (m := m) (w := w) rCnt rQ rS rD y q b t
      hCQ hCS hCD hCy hCq hCb hCt hQS hQD hQy hQt hSD hSy hSq hSb hSt hDy hDq hDb hDt hyq hyb hyt hqb
      cnt qW (s + 1) (d + 1) hqm (by omega) (by omega) (by omega) (by omega)
      ρ1 p hC1 hQ1 hS1 hD1 hy1 hq1 hb1 ht1
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := hrest
    have hρfinal : setR (setR (setR ρ1 rS (s + 1 + cnt)) rD (d + 1 + cnt)) rCnt 0 =
        setR (setR (setR ρ rS (s + (cnt + 1))) rD (d + (cnt + 1))) rCnt 0 := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same]
      · rw [setR_other _ _ h1, setR_other _ _ h1]
        by_cases h2 : r = rD
        · subst h2; simp [setR_same]; omega
        · rw [setR_other _ _ h2, setR_other _ _ h2]
          by_cases h3 : r = rS
          · subst h3; simp [setR_same]; omega
          · simp [ρ1, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
    rw [hρfinal] at he2
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · have hle1 : 96 * qW + 96 * s + 96 * d + 36 ≤
          96 * qW + 96 * (s + (cnt + 1)) + 96 * (d + (cnt + 1)) + 36 := by omega
      have hmul : (cnt + 1) * (96 * qW + 96 * (s + (cnt + 1)) + 96 * (d + (cnt + 1)) + 36) =
          cnt * (96 * qW + 96 * (s + (cnt + 1)) + 96 * (d + (cnt + 1)) + 36) +
            (96 * qW + 96 * (s + (cnt + 1)) + 96 * (d + (cnt + 1)) + 36) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hs_eq : s + 1 + cnt = s + (cnt + 1) := by omega
      have hd_eq : d + 1 + cnt = d + (cnt + 1) := by omega
      rw [hs_eq, hd_eq] at hc2
      omega
    · have hnz : ρ rCnt ≠ 0 := by omega
      have he := Exec.whileS hnz he1 he2
      have hcomp := encodeQuantumGates_compile_ccx (m := m) (q := qW) (s := s) (d := d)
        hqm (by omega) (by omega) hqne hsd (ccopyG qW (s + 1) (d + 1) cnt)
      simpa [emitCCopyG, ccopyG, hcomp] using he

/-! ## 3. End-to-end `PUniformQuantum` proof for a multi-layer `AG`-compiled circuit family -/

/-- Concrete `QuantumFamily` running two composed `AG` sub-circuits:
    `compile (n + (n + 1)) (copyG 0 n n ++ notG n n)` (with `n + 1` ancillas, output wire `2 * n`). -/
def agCopyNotFamily : QuantumFamily := fun n =>
  { ancillas := n + 1
    gates := compile (n + (n + 1)) (copyG 0 n n ++ notG n n)
    output := ⟨2 * n, by omega⟩ }

/-- 10-register `RM` emitter for `agCopyNotFamily`:
    - r0 = input `n` (kept intact via `addTo`)
    - r1 = `ancillas = n + 1`
    - r2 = `output = 2 * n`
    - r3 = loop counter `cnt`
    - r4 = source pointer `s`
    - r5 = dest pointer `d`
    - r6, r7, r8, r9 = scratch `(y, q, b, t)` for `emitNat` / `addTo`. -/
private def emitAGCopyNot : Stmt 9 :=
  .seq (copy 0 1 6)
    (.seq (.inc 1)
      (.seq (copy 0 2 6)
        (.seq (copy 0 2 6)
          (.seq (emitQHeader 1 2 6 7 8 9)
            (.seq (copy 0 3 6)
              (.seq (copy 0 5 6)
                (.seq (emitCopyG 3 4 5 6 7 8 9)
                  -- Now r3 = 0, r4 = n, r5 = 2n; reuse r4 as dest (= n) and load r3 = n for notG n n
                  (.seq (copy 0 3 6)
                    (emitNotG 3 4 6 7 8 9)))))))))

/-- **PROVED.** `agCopyNotFamily` is P-uniform (`PUniformQuantum`), demonstrating compositional
    `RM` emission of multi-layer `AG`-compiled circuits (`copyG ++ notG`) through `polyTime_of_rm`. -/
theorem agCopyNotFamily_pUniform : PUniformQuantum agCopyNotFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitAGCopyNot
    (fun n => encodeQuantumCircuit (agCopyNotFamily n))
    (fun n => 600 * (n + 1) ^ 2 + 500 * (n + 1) + 400)
    (by
      refine ⟨1500, 2, fun n => ?_⟩
      have h1 : n + 1 ≤ (n + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      have h2 : 1 ≤ (n + 1) ^ 2 := Nat.le_trans (Nat.succ_pos n) h1
      dsimp only; omega)
    (fun n => ?_)
  -- Step 1: r1 += r0 (= n)
  have h0_0 : regs0 9 n 0 = n := rfl
  have h0_6 : regs0 9 n 6 = 0 := rfl
  have h1 := copy_spec (w := []) (0 : Fin 10) 1 6 (by decide) (by decide) (by decide) (regs0 9 n) 0 h0_6
  generalize hρ1 : setR (regs0 9 n) 1 (regs0 9 n 1 + regs0 9 n 0) = ρ1 at h1
  have h1_0 : ρ1 0 = n := by rw [← hρ1]; simp [regs0, setR_other]
  have h1_1 : ρ1 1 = n := by rw [← hρ1]; simp [regs0, setR_same]
  have h1_2 : ρ1 2 = 0 := by rw [← hρ1]; simp [regs0, setR_other]
  have h1_3 : ρ1 3 = 0 := by rw [← hρ1]; simp [regs0, setR_other]
  have h1_4 : ρ1 4 = 0 := by rw [← hρ1]; simp [regs0, setR_other]
  have h1_5 : ρ1 5 = 0 := by rw [← hρ1]; simp [regs0, setR_other]
  have h1_6 : ρ1 6 = 0 := by rw [← hρ1]; simp [regs0, setR_other]
  have h1_7 : ρ1 7 = 0 := by rw [← hρ1]; simp [regs0, setR_other]
  have h1_8 : ρ1 8 = 0 := by rw [← hρ1]; simp [regs0, setR_other]
  have h1_9 : ρ1 9 = 0 := by rw [← hρ1]; simp [regs0, setR_other]
  -- Step 2: r1 += 1 (= n + 1)
  have h2 := runs_inc (w := []) (1 : Fin 10) ρ1 0
  generalize hρ2 : setR ρ1 1 (ρ1 1 + 1) = ρ2 at h2
  have h2_0 : ρ2 0 = n := by rw [← hρ2, setR_other _ _ (by decide), h1_0]
  have h2_1 : ρ2 1 = n + 1 := by rw [← hρ2, setR_same, h1_1]
  have h2_2 : ρ2 2 = 0 := by rw [← hρ2, setR_other _ _ (by decide), h1_2]
  have h2_3 : ρ2 3 = 0 := by rw [← hρ2, setR_other _ _ (by decide), h1_3]
  have h2_4 : ρ2 4 = 0 := by rw [← hρ2, setR_other _ _ (by decide), h1_4]
  have h2_5 : ρ2 5 = 0 := by rw [← hρ2, setR_other _ _ (by decide), h1_5]
  have h2_6 : ρ2 6 = 0 := by rw [← hρ2, setR_other _ _ (by decide), h1_6]
  have h2_7 : ρ2 7 = 0 := by rw [← hρ2, setR_other _ _ (by decide), h1_7]
  have h2_8 : ρ2 8 = 0 := by rw [← hρ2, setR_other _ _ (by decide), h1_8]
  have h2_9 : ρ2 9 = 0 := by rw [← hρ2, setR_other _ _ (by decide), h1_9]
  -- Step 3: r2 += r0 (= n)
  have h3 := copy_spec (w := []) (0 : Fin 10) 2 6 (by decide) (by decide) (by decide) ρ2 0 h2_6
  generalize hρ3 : setR ρ2 2 (ρ2 2 + ρ2 0) = ρ3 at h3
  have h3_0 : ρ3 0 = n := by rw [← hρ3, setR_other _ _ (by decide), h2_0]
  have h3_1 : ρ3 1 = n + 1 := by rw [← hρ3, setR_other _ _ (by decide), h2_1]
  have h3_2 : ρ3 2 = n := by rw [← hρ3, setR_same, h2_2, h2_0, Nat.zero_add]
  have h3_3 : ρ3 3 = 0 := by rw [← hρ3, setR_other _ _ (by decide), h2_3]
  have h3_4 : ρ3 4 = 0 := by rw [← hρ3, setR_other _ _ (by decide), h2_4]
  have h3_5 : ρ3 5 = 0 := by rw [← hρ3, setR_other _ _ (by decide), h2_5]
  have h3_6 : ρ3 6 = 0 := by rw [← hρ3, setR_other _ _ (by decide), h2_6]
  have h3_7 : ρ3 7 = 0 := by rw [← hρ3, setR_other _ _ (by decide), h2_7]
  have h3_8 : ρ3 8 = 0 := by rw [← hρ3, setR_other _ _ (by decide), h2_8]
  have h3_9 : ρ3 9 = 0 := by rw [← hρ3, setR_other _ _ (by decide), h2_9]
  -- Step 4: r2 += r0 (= 2 * n)
  have h4 := copy_spec (w := []) (0 : Fin 10) 2 6 (by decide) (by decide) (by decide) ρ3 0 h3_6
  generalize hρ4 : setR ρ3 2 (ρ3 2 + ρ3 0) = ρ4 at h4
  have h4_0 : ρ4 0 = n := by rw [← hρ4, setR_other _ _ (by decide), h3_0]
  have h4_1 : ρ4 1 = n + 1 := by rw [← hρ4, setR_other _ _ (by decide), h3_1]
  have h4_2 : ρ4 2 = 2 * n := by rw [← hρ4, setR_same, h3_2, h3_0]; omega
  have h4_3 : ρ4 3 = 0 := by rw [← hρ4, setR_other _ _ (by decide), h3_3]
  have h4_4 : ρ4 4 = 0 := by rw [← hρ4, setR_other _ _ (by decide), h3_4]
  have h4_5 : ρ4 5 = 0 := by rw [← hρ4, setR_other _ _ (by decide), h3_5]
  have h4_6 : ρ4 6 = 0 := by rw [← hρ4, setR_other _ _ (by decide), h3_6]
  have h4_7 : ρ4 7 = 0 := by rw [← hρ4, setR_other _ _ (by decide), h3_7]
  have h4_8 : ρ4 8 = 0 := by rw [← hρ4, setR_other _ _ (by decide), h3_8]
  have h4_9 : ρ4 9 = 0 := by rw [← hρ4, setR_other _ _ (by decide), h3_9]
  -- Step 5: emit header (n + 1, 2 * n)
  have h5 := emitQHeader_spec (w := []) (1 : Fin 10) 2 6 7 8 9
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    ρ4 0 h4_6 h4_7 h4_8 h4_9
  rw [h4_1, h4_2] at h5
  -- Step 6: r3 += r0 (= n)
  have h6 := copy_spec (w := []) (0 : Fin 10) 3 6 (by decide) (by decide) (by decide) ρ4 0 h4_6
  generalize hρ6 : setR ρ4 3 (ρ4 3 + ρ4 0) = ρ6 at h6
  have h6_0 : ρ6 0 = n := by rw [← hρ6, setR_other _ _ (by decide), h4_0]
  have h6_3 : ρ6 3 = n := by rw [← hρ6, setR_same, h4_3, h4_0, Nat.zero_add]
  have h6_4 : ρ6 4 = 0 := by rw [← hρ6, setR_other _ _ (by decide), h4_4]
  have h6_5 : ρ6 5 = 0 := by rw [← hρ6, setR_other _ _ (by decide), h4_5]
  have h6_6 : ρ6 6 = 0 := by rw [← hρ6, setR_other _ _ (by decide), h4_6]
  have h6_7 : ρ6 7 = 0 := by rw [← hρ6, setR_other _ _ (by decide), h4_7]
  have h6_8 : ρ6 8 = 0 := by rw [← hρ6, setR_other _ _ (by decide), h4_8]
  have h6_9 : ρ6 9 = 0 := by rw [← hρ6, setR_other _ _ (by decide), h4_9]
  -- Step 7: r5 += r0 (= n)
  have h7 := copy_spec (w := []) (0 : Fin 10) 5 6 (by decide) (by decide) (by decide) ρ6 0 h6_6
  generalize hρ7 : setR ρ6 5 (ρ6 5 + ρ6 0) = ρ7 at h7
  have h7_0 : ρ7 0 = n := by rw [← hρ7, setR_other _ _ (by decide), h6_0]
  have h7_3 : ρ7 3 = n := by rw [← hρ7, setR_other _ _ (by decide), h6_3]
  have h7_4 : ρ7 4 = 0 := by rw [← hρ7, setR_other _ _ (by decide), h6_4]
  have h7_5 : ρ7 5 = n := by rw [← hρ7, setR_same, h6_5, h6_0, Nat.zero_add]
  have h7_6 : ρ7 6 = 0 := by rw [← hρ7, setR_other _ _ (by decide), h6_6]
  have h7_7 : ρ7 7 = 0 := by rw [← hρ7, setR_other _ _ (by decide), h6_7]
  have h7_8 : ρ7 8 = 0 := by rw [← hρ7, setR_other _ _ (by decide), h6_8]
  have h7_9 : ρ7 9 = 0 := by rw [← hρ7, setR_other _ _ (by decide), h6_9]
  -- Step 8: emitCopyG (copyG 0 n n)
  have h8 : Runs [] (emitCopyG (3 : Fin 10) 4 5 6 7 8 9) ρ7 0
      (setR (setR (setR ρ7 4 (0 + n)) 5 (n + n)) 3 0) 0
      (n * (96 * (0 + n) + 96 * (n + n) + 27) + 2)
      (encodeQuantumGates (compile (n + (n + 1)) (copyG 0 n n))) := by
    cases n with
    | zero =>
      have hρeq : setR (setR (setR ρ7 4 (0 + 0)) 5 (0 + 0)) 3 0 = ρ7 := by
        funext r
        by_cases hA : r = 3
        · subst hA; simp [setR_same, h7_3]
        · rw [setR_other _ _ hA]
          by_cases hB : r = 5
          · subst hB; simp [setR_same, h7_5]
          · rw [setR_other _ _ hB]
            by_cases hC : r = 4
            · subst hC; simp [setR_same, h7_4]
            · simp [setR_other _ _ hC]
      rw [hρeq]
      exact ⟨2, by omega, by
        simpa [emitCopyG, copyG, compile, encodeQuantumGates] using Exec.whileZ (w := []) h7_3⟩
    | succ m =>
      exact emitCopyG_spec (m := (m + 1) + ((m + 1) + 1)) (w := []) (3 : Fin 10) 4 5 6 7 8 9
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (m + 1) 0 (m + 1) (by rw [Nat.zero_add]; exact Nat.le_add_right _ _) (Nat.le_succ _) (Nat.zero_ne_add_one m)
        ρ7 0 h7_3 h7_4 h7_5 h7_6 h7_7 h7_8 h7_9
  generalize hρ8 : setR (setR (setR ρ7 4 (0 + n)) 5 (n + n)) 3 0 = ρ8 at h8
  have h8_0 : ρ8 0 = n := by rw [← hρ8, setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), h7_0]
  have h8_3 : ρ8 3 = 0 := by rw [← hρ8, setR_same]
  have h8_4 : ρ8 4 = n := by rw [← hρ8, setR_other _ _ (by decide), setR_other _ _ (by decide), setR_same, Nat.zero_add]
  have h8_6 : ρ8 6 = 0 := by rw [← hρ8, setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), h7_6]
  have h8_7 : ρ8 7 = 0 := by rw [← hρ8, setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), h7_7]
  have h8_8 : ρ8 8 = 0 := by rw [← hρ8, setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), h7_8]
  have h8_9 : ρ8 9 = 0 := by rw [← hρ8, setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), h7_9]
  -- Step 9: r3 += r0 (= n)
  have h9 := copy_spec (w := []) (0 : Fin 10) 3 6 (by decide) (by decide) (by decide) ρ8 0 h8_6
  generalize hρ9 : setR ρ8 3 (ρ8 3 + ρ8 0) = ρ9 at h9
  have h9_3 : ρ9 3 = n := by rw [← hρ9, setR_same, h8_3, h8_0, Nat.zero_add]
  have h9_4 : ρ9 4 = n := by rw [← hρ9, setR_other _ _ (by decide), h8_4]
  have h9_6 : ρ9 6 = 0 := by rw [← hρ9, setR_other _ _ (by decide), h8_6]
  have h9_7 : ρ9 7 = 0 := by rw [← hρ9, setR_other _ _ (by decide), h8_7]
  have h9_8 : ρ9 8 = 0 := by rw [← hρ9, setR_other _ _ (by decide), h8_8]
  have h9_9 : ρ9 9 = 0 := by rw [← hρ9, setR_other _ _ (by decide), h8_9]
  -- Step 10: emitNotG (notG n n)
  have h10 := emitNotG_spec (m := n + (n + 1)) (w := []) (3 : Fin 10) 4 6 7 8 9
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    n n (by omega) ρ9 0 h9_3 h9_4 h9_6 h9_7 h9_8 h9_9
  -- Compose all 10 steps
  have hall := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq h10))))))))
  obtain ⟨c, hc, he⟩ := hall
  refine ⟨setR (setR ρ9 4 (n + n)) 3 0, 0, c, ?_, ?_⟩
  · rw [h0_0, h2_0, h3_0, h4_0, h6_0, h8_0] at hc
    have hbound : ∀ (n c : Nat),
        c ≤ 15 * n + 4 + (1 + (15 * n + 4 + (15 * n + 4 + (96 * (n + 1) + 96 * (2 * n) + 18 +
          (15 * n + 4 + (15 * n + 4 + (n * (96 * (0 + n) + 96 * (n + n) + 27) + 2 +
            (15 * n + 4 + (n * (96 * (n + n) + 17) + 2))))))))) →
        c ≤ 600 * (n + 1) ^ 2 + 500 * (n + 1) + 400 := by
      intro m k hk
      have hnn : m * m ≤ (m + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      have hmul1 : m * (96 * (0 + m) + 96 * (m + m) + 27) ≤ 288 * (m + 1) ^ 2 + 27 * (m + 1) := by
        have ha : 96 * (0 + m) + 96 * (m + m) + 27 = 288 * m + 27 := by omega
        rw [ha, Nat.mul_add]
        have hb : m * (288 * m) = 288 * (m * m) := by rw [Nat.mul_left_comm]
        have hc' : 288 * (m * m) ≤ 288 * (m + 1) ^ 2 := Nat.mul_le_mul_left 288 hnn
        omega
      have hmul2 : m * (96 * (m + m) + 17) ≤ 192 * (m + 1) ^ 2 + 17 * (m + 1) := by
        have ha : 96 * (m + m) + 17 = 192 * m + 17 := by omega
        rw [ha, Nat.mul_add]
        have hb : m * (192 * m) = 192 * (m * m) := by rw [Nat.mul_left_comm]
        have hc' : 192 * (m * m) ≤ 192 * (m + 1) ^ 2 := Nat.mul_le_mul_left 192 hnn
        omega
      omega
    exact hbound n c hc
  · have hcomp := encodeQuantumGates_compile_append (n + (n + 1)) (copyG 0 n n) (notG n n)
    have hout : [] ++ ([] ++ ([] ++ ([] ++ (encodeHeader (n + 1) (2 * n) ++ ([] ++ ([] ++
        (encodeQuantumGates (compile (n + (n + 1)) (copyG 0 n n)) ++ ([] ++
          encodeQuantumGates (compile (n + (n + 1)) (notG n n)))))))))) =
        encodeQuantumCircuit (agCopyNotFamily n) := by
      simp only [encodeQuantumCircuit, agCopyNotFamily, hcomp, List.nil_append]
    rw [hout] at he
    unfold emitAGCopyNot
    exact he

end RMEmitAG
end Stage4
end PvsBQP
