import Stage4RMEmitAnd
import Stage4Div

/-!
# Stage 4 — Register-Machine Emitters for Arithmetic `AG` Primitives (`addG`, `geqG`)

Extends `Stage4RMEmitAG` + `Stage4RMEmitAnd` with proved `RM.Stmt` emitters for the core
Stage 4 arithmetic primitives underlying division, modular reduction, and Euclid steps:
1. `emitAddG` & `emitAddG_spec`: 6-gate-per-bit ripple-carry adder emitter matching
   `Stage4Arith.addG a b c s cnt` with an explicit polynomial RM step bound.
2. `geqFamily` & `geqFamily_pUniform : PUniformQuantum geqFamily`: end-to-end
   `PUniformQuantum` proof via `Stage4PolySize.polyTime_of_rm` for the full 4-stage
   `Stage4Div.geqG` comparator (`copyG ++ notG ++ [AG.x] ++ addG`) outputting the
   exact `A ≥ B` carry-out qubit `p + 2 * (n + 1) = 4 * n + 4`.

Zero `sorry`, zero `admit`, zero `native_decide`; axioms ⊆ `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP.Stage4.RMEmitArith

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitAnd
open PvsBQP.Stage4.PolySize

private theorem runs_inc {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.inc r) ρ p (setR ρ r (ρ r + 1)) p 1 [] :=
  ⟨1, Nat.le_refl 1, Exec.inc r ρ p⟩

private theorem runs_dec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.dec r) ρ p (setR ρ r (ρ r - 1)) p 2 [] :=
  ⟨2, Nat.le_refl 2, Exec.dec r ρ p⟩

private theorem runs_rw {k : Nat} {w : List OutSym} {s : Stmt k} {ρ ρ' : Regs k} {p p' b b' : Nat}
    {o o' : List OutSym} (h : Runs w s ρ p ρ' p' b o) (hb : b ≤ b') (ho : o = o') :
    Runs w s ρ p ρ' p' b' o' := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c, Nat.le_trans hc hb, ho ▸ he⟩



/-! ## 1. Ripple-Carry Adder Emitter (`emitAddG`) -/

/-- `RM` loop emitting `encodeQuantumGates (compile m (addG a b c s cnt))` where
    `ρ rCnt = cnt`, `ρ rA = a`, `ρ rB = b`, `ρ rC = c`, `ρ rC1 = c + 1`, `ρ rS = s`.
    Leaves `rCnt = 0`, advances `rA, rB, rC, rC1, rS` by `cnt`, and preserves all other registers. -/
def emitAddG {k : Nat} (rCnt rA rB rC rC1 rS y q b t : Fin (k + 1)) : Stmt k :=
  .whileNZ rCnt
    (.seq (emitQCNOT rA rS y q b t)
      (.seq (emitQCNOT rB rS y q b t)
        (.seq (emitQCNOT rC rS y q b t)
          (.seq (emitQToffoli rA rB rC1 y q b t)
            (.seq (emitQToffoli rA rC rC1 y q b t)
              (.seq (emitQToffoli rB rC rC1 y q b t)
                (.seq (.inc rA)
                  (.seq (.inc rB)
                    (.seq (.inc rC)
                      (.seq (.inc rC1)
                        (.seq (.inc rS) (.dec rCnt))))))))))))

theorem emitAddG_spec {k m : Nat} {w : List OutSym}
    (rCnt rA rB rC rC1 rS y q b t : Fin (k + 1))
    (hCA : rCnt ≠ rA) (hCB : rCnt ≠ rB) (hCC : rCnt ≠ rC) (hCC1 : rCnt ≠ rC1) (hCS : rCnt ≠ rS)
    (hCy : rCnt ≠ y) (hCq : rCnt ≠ q) (hCb : rCnt ≠ b) (hCt : rCnt ≠ t)
    (hAB : rA ≠ rB) (hAC : rA ≠ rC) (hAC1 : rA ≠ rC1) (hAS : rA ≠ rS)
    (hAy : rA ≠ y) (hAq : rA ≠ q) (hAb : rA ≠ b) (hAt : rA ≠ t)
    (hBC : rB ≠ rC) (hBC1 : rB ≠ rC1) (hBS : rB ≠ rS)
    (hBy : rB ≠ y) (hBq : rB ≠ q) (hBb : rB ≠ b) (hBt : rB ≠ t)
    (hCC1' : rC ≠ rC1) (hCS' : rC ≠ rS)
    (hC'y : rC ≠ y) (hC'q : rC ≠ q) (hC'b : rC ≠ b) (hC't : rC ≠ t)
    (hC1S : rC1 ≠ rS) (hC1y : rC1 ≠ y) (hC1q : rC1 ≠ q) (hC1b : rC1 ≠ b) (hC1t : rC1 ≠ t)
    (hSy : rS ≠ y) (hSq : rS ≠ q) (hSb : rS ≠ b) (hSt : rS ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) :
    ∀ (cnt a b0 c s : Nat)
      (_ham : a + cnt ≤ m) (_hbm : b0 + cnt ≤ m) (_hcm : c + 1 + cnt ≤ m) (_hsm : s + cnt ≤ m)
      (_has : a ≠ s) (_hbs : b0 ≠ s) (_hcs : c ≠ s)
      (_hac1 : a ≠ c + 1) (_hbc1 : b0 ≠ c + 1)
      (ρ : Regs k) (p : Nat),
      ρ rCnt = cnt → ρ rA = a → ρ rB = b0 → ρ rC = c → ρ rC1 = c + 1 → ρ rS = s →
      ρ y = 0 → ρ q = 0 → ρ b = 0 → ρ t = 0 →
      Runs w (emitAddG rCnt rA rB rC rC1 rS y q b t) ρ p
        (setR (setR (setR (setR (setR (setR ρ rA (a + cnt)) rB (b0 + cnt)) rC (c + cnt))
          rC1 (c + 1 + cnt)) rS (s + cnt)) rCnt 0) p
        (cnt * (384 * (a + cnt) + 384 * (b0 + cnt) + 600 * (c + 1 + cnt) + 288 * (s + cnt) + 320) + 2)
        (encodeQuantumGates (compile m (addG a b0 c s cnt)))
  | 0, a, b0, c, s, _, _, _, _, _, _, _, _, _, ρ, p, hC, hA, hB, hCv, hC1v, hS, _, _, _, _ => by
    have hρ : setR (setR (setR (setR (setR (setR ρ rA (a + 0)) rB (b0 + 0)) rC (c + 0))
        rC1 (c + 1 + 0)) rS (s + 0)) rCnt 0 = ρ := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same, hC]
      · rw [setR_other _ _ h1]
        by_cases h2 : r = rS
        · subst h2; simp [setR_same, hS]
        · rw [setR_other _ _ h2]
          by_cases h3 : r = rC1
          · subst h3; simp [setR_same, hC1v]
          · rw [setR_other _ _ h3]
            by_cases h4 : r = rC
            · subst h4; simp [setR_same, hCv]
            · rw [setR_other _ _ h4]
              by_cases h5 : r = rB
              · subst h5; simp [setR_same, hB]
              · rw [setR_other _ _ h5]
                by_cases h6 : r = rA
                · subst h6; simp [setR_same, hA]
                · simp [setR_other _ _ h6]
    rw [hρ]
    exact ⟨2, by omega, by
      simpa [emitAddG, addG, compile, encodeQuantumGates] using Exec.whileZ (w := w) hC⟩
  | cnt + 1, a, b0, c, s, ham, hbm, hcm, hsm, has, hbs, hcs, hac1, hbc1,
      ρ, p, hC, hA, hB, hCv, hC1v, hS, hy, hq, hb, ht => by
    have ha : a < m := by omega
    have hb' : b0 < m := by omega
    have hc' : c < m := by omega
    have hc1' : c + 1 < m := by omega
    have hs' : s < m := by omega
    have h1 := emitQCNOT_spec (m := m) (w := w) rA rS y q b t hAy hAt hSy hSt hyq hyb hyt hqb
      ρ p hy hq hb ht ⟨a, ha⟩ ⟨s, hs'⟩ (fun e => has (congrArg Fin.val e)) hA hS
    have h2 := emitQCNOT_spec (m := m) (w := w) rB rS y q b t hBy hBt hSy hSt hyq hyb hyt hqb
      ρ p hy hq hb ht ⟨b0, hb'⟩ ⟨s, hs'⟩ (fun e => hbs (congrArg Fin.val e)) hB hS
    have h3 := emitQCNOT_spec (m := m) (w := w) rC rS y q b t hC'y hC't hSy hSt hyq hyb hyt hqb
      ρ p hy hq hb ht ⟨c, hc'⟩ ⟨s, hs'⟩ (fun e => hcs (congrArg Fin.val e)) hCv hS
    have h4 := emitQToffoli_spec (m := m) (w := w) rA rB rC1 y q b t hAy hAt hBy hBt hC1y hC1t
      hyq hyb hyt hqb ρ p hy hq hb ht ⟨a, ha⟩ ⟨b0, hb'⟩ ⟨c + 1, hc1'⟩
      (fun e => hac1 (congrArg Fin.val e)) (fun e => hbc1 (congrArg Fin.val e)) hA hB hC1v
    have hcc1_ne : (⟨c, hc'⟩ : Fin m) ≠ ⟨c + 1, hc1'⟩ := fun e => by
      have hval : c = c + 1 := congrArg Fin.val e; omega
    have h5 := emitQToffoli_spec (m := m) (w := w) rA rC rC1 y q b t hAy hAt hC'y hC't hC1y hC1t
      hyq hyb hyt hqb ρ p hy hq hb ht ⟨a, ha⟩ ⟨c, hc'⟩ ⟨c + 1, hc1'⟩
      (fun e => hac1 (congrArg Fin.val e)) hcc1_ne hA hCv hC1v
    have h6 := emitQToffoli_spec (m := m) (w := w) rB rC rC1 y q b t hBy hBt hC'y hC't hC1y hC1t
      hyq hyb hyt hqb ρ p hy hq hb ht ⟨b0, hb'⟩ ⟨c, hc'⟩ ⟨c + 1, hc1'⟩
      (fun e => hbc1 (congrArg Fin.val e)) hcc1_ne hB hCv hC1v
    set ρ1 := setR ρ rA (ρ rA + 1)
    set ρ2 := setR ρ1 rB (ρ1 rB + 1)
    set ρ3 := setR ρ2 rC (ρ2 rC + 1)
    set ρ4 := setR ρ3 rC1 (ρ3 rC1 + 1)
    set ρ5 := setR ρ4 rS (ρ4 rS + 1)
    set ρ6 := setR ρ5 rCnt (ρ5 rCnt - 1)
    have hbody := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq
      ((runs_inc rA ρ p).seq ((runs_inc rB ρ1 p).seq ((runs_inc rC ρ2 p).seq
        ((runs_inc rC1 ρ3 p).seq ((runs_inc rS ρ4 p).seq (runs_dec rCnt ρ5 p)))))))))))
    have hρ6_C : ρ6 rCnt = cnt := by
      simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hCA, hCB, hCC, hCC1, hCS, hC]
    have hρ6_A : ρ6 rA = a + 1 := by
      simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hCA.symm, hAB, hAC, hAC1, hAS, hA]
    have hρ6_B : ρ6 rB = b0 + 1 := by
      simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hCB.symm, hAB.symm, hBC, hBC1, hBS, hB]
    have hρ6_Cv : ρ6 rC = c + 1 := by
      simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hCC.symm, hAC.symm, hBC.symm, hCC1', hCS', hCv]
    have hρ6_C1v : ρ6 rC1 = c + 1 + 1 := by
      simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hCC1.symm, hAC1.symm, hBC1.symm, hCC1'.symm, hC1S, hC1v]
    have hρ6_S : ρ6 rS = s + 1 := by
      simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hCS.symm, hAS.symm, hBS.symm, hCS'.symm, hC1S.symm, hS]
    have hρ6_y : ρ6 y = 0 := by
      simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hCy.symm, hAy.symm, hBy.symm, hC'y.symm, hC1y.symm, hSy.symm, hy]
    have hρ6_q : ρ6 q = 0 := by
      simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hCq.symm, hAq.symm, hBq.symm, hC'q.symm, hC1q.symm, hSq.symm, hq]
    have hρ6_b : ρ6 b = 0 := by
      simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hCb.symm, hAb.symm, hBb.symm, hC'b.symm, hC1b.symm, hSb.symm, hb]
    have hρ6_t : ρ6 t = 0 := by
      simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hCt.symm, hAt.symm, hBt.symm, hC't.symm, hC1t.symm, hSt.symm, ht]
    have hrec := emitAddG_spec (m := m) (w := w) rCnt rA rB rC rC1 rS y q b t
      hCA hCB hCC hCC1 hCS hCy hCq hCb hCt
      hAB hAC hAC1 hAS hAy hAq hAb hAt
      hBC hBC1 hBS hBy hBq hBb hBt
      hCC1' hCS' hC'y hC'q hC'b hC't
      hC1S hC1y hC1q hC1b hC1t
      hSy hSq hSb hSt hyq hyb hyt hqb
      cnt (a + 1) (b0 + 1) (c + 1) (s + 1)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      ρ6 p hρ6_C hρ6_A hρ6_B hρ6_Cv hρ6_C1v hρ6_S hρ6_y hρ6_q hρ6_b hρ6_t
    obtain ⟨cb, hcb, heb⟩ := hbody
    obtain ⟨cr, hcr, her⟩ := hrec
    have hregs : setR (setR (setR (setR (setR (setR ρ6 rA (a + 1 + cnt)) rB (b0 + 1 + cnt))
        rC (c + 1 + cnt)) rC1 (c + 1 + 1 + cnt)) rS (s + 1 + cnt)) rCnt 0 =
      setR (setR (setR (setR (setR (setR ρ rA (a + (cnt + 1))) rB (b0 + (cnt + 1)))
        rC (c + (cnt + 1))) rC1 (c + 1 + (cnt + 1))) rS (s + (cnt + 1))) rCnt 0 := by
      funext r
      by_cases h1r : r = rCnt
      · subst h1r; simp [setR_same]
      · simp only [setR_other _ _ h1r]
        by_cases h2r : r = rS
        · subst h2r; simp [setR_same]; omega
        · simp only [setR_other _ _ h2r]
          by_cases h3r : r = rC1
          · subst h3r; simp [setR_same]; omega
          · simp only [setR_other _ _ h3r]
            by_cases h4r : r = rC
            · subst h4r; simp [setR_same]; omega
            · simp only [setR_other _ _ h4r]
              by_cases h5r : r = rB
              · subst h5r; simp [setR_same]; omega
              · simp only [setR_other _ _ h5r]
                by_cases h6r : r = rA
                · subst h6r; simp [setR_same]; omega
                · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h1r, h2r, h3r, h4r, h5r, h6r]
    have hstep : cb + cr + 4 ≤
        (cnt + 1) * (384 * (a + (cnt + 1)) + 384 * (b0 + (cnt + 1)) +
          600 * (c + 1 + (cnt + 1)) + 288 * (s + (cnt + 1)) + 320) + 2 := by
      have hcnt1 : cnt * (384 * (a + 1 + cnt) + 384 * (b0 + 1 + cnt) +
          600 * (c + 1 + 1 + cnt) + 288 * (s + 1 + cnt) + 320) =
        cnt * (384 * (a + (cnt + 1)) + 384 * (b0 + (cnt + 1)) +
          600 * (c + 1 + (cnt + 1)) + 288 * (s + (cnt + 1)) + 320) := by
        congr 1; omega
      have hmul : (cnt + 1) * (384 * (a + (cnt + 1)) + 384 * (b0 + (cnt + 1)) +
            600 * (c + 1 + (cnt + 1)) + 288 * (s + (cnt + 1)) + 320) =
          cnt * (384 * (a + (cnt + 1)) + 384 * (b0 + (cnt + 1)) +
            600 * (c + 1 + (cnt + 1)) + 288 * (s + (cnt + 1)) + 320) +
          (384 * (a + (cnt + 1)) + 384 * (b0 + (cnt + 1)) +
            600 * (c + 1 + (cnt + 1)) + 288 * (s + (cnt + 1)) + 320) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hcnt1] at hcr
      rw [hmul]
      generalize cnt * (384 * (a + (cnt + 1)) + 384 * (b0 + (cnt + 1)) + 600 * (c + 1 + (cnt + 1)) + 288 * (s + (cnt + 1)) + 320) = X at hcr ⊢
      omega
    have hout : (encodeQuantumGate (.cnot ⟨a, ha⟩ ⟨s, hs'⟩ (fun e => has (congrArg Fin.val e))) ++
          (encodeQuantumGate (.cnot ⟨b0, hb'⟩ ⟨s, hs'⟩ (fun e => hbs (congrArg Fin.val e))) ++
            (encodeQuantumGate (.cnot ⟨c, hc'⟩ ⟨s, hs'⟩ (fun e => hcs (congrArg Fin.val e))) ++
              (encodeQuantumGate (.toffoli ⟨a, ha⟩ ⟨b0, hb'⟩ ⟨c + 1, hc1'⟩
                  (fun e => hac1 (congrArg Fin.val e)) (fun e => hbc1 (congrArg Fin.val e))) ++
                (encodeQuantumGate (.toffoli ⟨a, ha⟩ ⟨c, hc'⟩ ⟨c + 1, hc1'⟩
                    (fun e => hac1 (congrArg Fin.val e)) hcc1_ne) ++
                  (encodeQuantumGate (.toffoli ⟨b0, hb'⟩ ⟨c, hc'⟩ ⟨c + 1, hc1'⟩
                      (fun e => hbc1 (congrArg Fin.val e)) hcc1_ne) ++
                    ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ []))))))))))) ++
        encodeQuantumGates (compile m (addG (a + 1) (b0 + 1) (c + 1) (s + 1) cnt)) =
        encodeQuantumGates (compile m (addG a b0 c s (cnt + 1))) := by
      simp only [List.append_nil, List.append_assoc]
      change encodeQuantumGate (.cnot ⟨a, ha⟩ ⟨s, hs'⟩ _) ++
          (encodeQuantumGate (.cnot ⟨b0, hb'⟩ ⟨s, hs'⟩ _) ++
            (encodeQuantumGate (.cnot ⟨c, hc'⟩ ⟨s, hs'⟩ _) ++
              (encodeQuantumGate (.toffoli ⟨a, ha⟩ ⟨b0, hb'⟩ ⟨c + 1, hc1'⟩ _ _) ++
                (encodeQuantumGate (.toffoli ⟨a, ha⟩ ⟨c, hc'⟩ ⟨c + 1, hc1'⟩ _ _) ++
                  (encodeQuantumGate (.toffoli ⟨b0, hb'⟩ ⟨c, hc'⟩ ⟨c + 1, hc1'⟩ _ _) ++
                    encodeQuantumGates (compile m (addG (a + 1) (b0 + 1) (c + 1) (s + 1) cnt))))))) =
        encodeQuantumGates (compile m
          (.cx a s :: .cx b0 s :: .cx c s :: .ccx a b0 (c + 1) :: .ccx a c (c + 1) ::
            .ccx b0 c (c + 1) :: addG (a + 1) (b0 + 1) (c + 1) (s + 1) cnt))
      rw [encodeQuantumGates_compile_cx ha hs' has,
          encodeQuantumGates_compile_cx hb' hs' hbs,
          encodeQuantumGates_compile_cx hc' hs' hcs,
          encodeQuantumGates_compile_ccx ha hb' hc1' hac1 hbc1,
          encodeQuantumGates_compile_ccx ha hc' hc1' hac1 (by omega),
          encodeQuantumGates_compile_ccx hb' hc' hc1' hbc1 (by omega)]
    refine ⟨cb + cr + 4, hstep, ?_⟩
    rw [← hout, ← hregs]
    exact Exec.whileS (by omega : ρ rCnt ≠ 0) heb her

/-! ## 2. Register-Setup Helpers & End-to-End `geqFamily_pUniform` -/

private def zeroReg {k : Nat} (r : Fin (k + 1)) : Stmt k := .whileNZ r (.dec r)

private theorem zeroReg_spec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) :
    ∀ (v : Nat) (ρ : Regs k) (pos : Nat), ρ r = v →
      Runs w (zeroReg r) ρ pos (setR ρ r 0) pos (6 * v + 2) []
  | 0, ρ, pos, hv => by
    have hρ : setR ρ r 0 = ρ := by
      funext i; by_cases h : i = r
      · subst h; simp [setR_same, hv]
      · rw [setR_other _ _ h]
    rw [hρ]
    exact ⟨2, by omega, by simpa [zeroReg] using Exec.whileZ (w := w) hv⟩
  | v + 1, ρ, pos, hv => by
    have hdec := runs_dec (w := w) r ρ pos
    have ih := zeroReg_spec (w := w) r v (setR ρ r (ρ r - 1)) pos (by simp [setR_same, hv])
    obtain ⟨c1, hc1, he1⟩ := hdec
    obtain ⟨c2, hc2, he2⟩ := ih
    have hset : setR (setR ρ r (ρ r - 1)) r 0 = setR ρ r 0 := by
      funext i; by_cases h : i = r
      · subst h; simp [setR_same]
      · simp [setR_other _ _ h]
    rw [hset] at he2
    refine ⟨c1 + c2 + 4, by omega, ?_⟩
    simpa [zeroReg] using Exec.whileS (by omega : ρ r ≠ 0) he1 he2

private def addCopies {k : Nat} (src dst tmp : Fin (k + 1)) : Nat → Stmt k
  | 0 => .skip
  | a + 1 => .seq (copy src dst tmp) (addCopies src dst tmp a)

private theorem addCopies_spec {k : Nat} {w : List OutSym} (src dst tmp : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) :
    ∀ (a : Nat) (ρ : Regs k) (pos : Nat), ρ tmp = 0 →
      Runs w (addCopies src dst tmp a) ρ pos
        (setR ρ dst (ρ dst + a * ρ src)) pos (a * (15 * ρ src + 4) + 1) []
  | 0, ρ, pos, _ => by
    have hρ : setR ρ dst (ρ dst + 0 * ρ src) = ρ := by
      funext i; by_cases h : i = dst
      · subst h; simp [setR_same]
      · rw [setR_other _ _ h]
    rw [hρ]
    exact ⟨0, by omega, Exec.skip ρ pos⟩
  | a + 1, ρ, pos, htmp => by
    have h1 := copy_spec (w := w) src dst tmp hsd hst hdt ρ pos htmp
    set ρ1 := setR ρ dst (ρ dst + ρ src)
    have h1_tmp : ρ1 tmp = 0 := by simp [ρ1, setR_other, hdt.symm, htmp]
    have h1_src : ρ1 src = ρ src := by simp [ρ1, setR_other, hsd]
    have h2 := addCopies_spec (w := w) src dst tmp hsd hst hdt a ρ1 pos h1_tmp
    have hset : setR ρ1 dst (ρ1 dst + a * ρ1 src) = setR ρ dst (ρ dst + (a + 1) * ρ src) := by
      funext i; by_cases h : i = dst
      · subst h; simp only [ρ1, setR_same, h1_src, Nat.add_mul, Nat.one_mul]; omega
      · simp [ρ1, setR_other _ _ h]
    rw [hset, h1_src] at h2
    refine runs_rw (h1.seq h2) ?_ (by simp)
    rw [Nat.add_mul, Nat.one_mul]; omega

private def addIncs {k : Nat} (r : Fin (k + 1)) : Nat → Stmt k
  | 0 => .skip
  | d + 1 => .seq (.inc r) (addIncs r d)

private theorem addIncs_spec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) :
    ∀ (d : Nat) (ρ : Regs k) (pos : Nat),
      Runs w (addIncs r d) ρ pos (setR ρ r (ρ r + d)) pos (2 * d + 1) []
  | 0, ρ, pos => by
    have hρ : setR ρ r (ρ r + 0) = ρ := by
      funext i; by_cases h : i = r
      · subst h; simp [setR_same]
      · rw [setR_other _ _ h]
    rw [hρ]
    exact ⟨0, by omega, Exec.skip ρ pos⟩
  | d + 1, ρ, pos => by
    have h := (runs_inc (w := w) r ρ pos).seq (addIncs_spec (w := w) r d (setR ρ r (ρ r + 1)) pos)
    have hρ : setR (setR ρ r (ρ r + 1)) r (setR ρ r (ρ r + 1) r + d) =
        setR ρ r (ρ r + (d + 1)) := by
      funext i; by_cases h : i = r
      · subst h; simp [setR_same]; omega
      · simp [setR_other _ _ h]
    rw [hρ] at h
    exact runs_rw h (by omega) rfl

private def setLin {k : Nat} (src dst tmp : Fin (k + 1)) (c d : Nat) : Stmt k :=
  .seq (addCopies src dst tmp c) (addIncs dst d)

private theorem setLin_spec {k : Nat} {w : List OutSym} (src dst tmp : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (c d : Nat)
    (ρ : Regs k) (pos : Nat) (hd0 : ρ dst = 0) (ht : ρ tmp = 0) :
    Runs w (setLin src dst tmp c d) ρ pos (setR ρ dst (c * ρ src + d)) pos
      (c * (15 * ρ src + 4) + 2 * d + 3) [] := by
  have h1 := addCopies_spec (w := w) src dst tmp hsd hst hdt c ρ pos ht
  have h2 := addIncs_spec (w := w) dst d (setR ρ dst (ρ dst + c * ρ src)) pos
  have h := h1.seq h2
  have hρ : setR (setR ρ dst (ρ dst + c * ρ src)) dst
      (setR ρ dst (ρ dst + c * ρ src) dst + d) =
      setR ρ dst (c * ρ src + d) := by
    funext i; by_cases h : i = dst
    · subst h; simp [setR_same, hd0]
    · simp [setR_other _ _ h]
  rw [hρ] at h
  exact runs_rw h (by omega) rfl

/-- The full 4-stage `Stage4Div.geqG` comparator circuit family on width `n + 1`:
    compares `A = [0, n+1)` against `B = [n+1, 2n+2)` using scratch `p = 2(n+1)`,
    outputting the exact `A ≥ B` carry-out qubit at `4n + 4` on `5n + 6 = n + (4n + 6)` qubits. -/
def geqFamily : QuantumFamily := fun n =>
  { ancillas := 4 * n + 6
    gates := compile (n + (4 * n + 6)) (geqG 0 (n + 1) (n + 1) (2 * (n + 1)))
    output := ⟨4 * n + 4, by omega⟩ }

private abbrev CleanRegs (n : Nat) (ρ : Regs 11) : Prop :=
  ρ 0 = n ∧ ρ 1 = 0 ∧ ρ 2 = 0 ∧ ρ 3 = 0 ∧ ρ 4 = 0 ∧ ρ 5 = 0 ∧
  ρ 6 = 0 ∧ ρ 7 = 0 ∧ ρ 8 = 0 ∧ ρ 9 = 0 ∧ ρ 10 = 0 ∧ ρ 11 = 0

private def emitGeqHdr : Stmt 11 :=
  .seq (setLin 0 1 7 4 6)
  (.seq (setLin 0 2 7 4 4)
  (.seq (emitQHeader 1 2 7 8 9 10)
  (.seq (zeroReg 1) (zeroReg 2))))

private theorem emitGeqHdr_spec (n : Nat) :
    ∃ ρF, CleanRegs n ρF ∧
      Runs [] emitGeqHdr (regs0 11 n) 0 ρF 0 (2000 * (n + 1))
        (encodeHeader (4 * n + 6) (4 * n + 4)) := by
  set ρ0 := regs0 11 n
  have h00 : ρ0 0 = n := by simp [ρ0, regs0]
  have h01 : ρ0 1 = 0 := by simp [ρ0, regs0]
  have h02 : ρ0 2 = 0 := by simp [ρ0, regs0]
  have h03 : ρ0 3 = 0 := by simp [ρ0, regs0]
  have h04 : ρ0 4 = 0 := by simp [ρ0, regs0]
  have h05 : ρ0 5 = 0 := by simp [ρ0, regs0]
  have h06 : ρ0 6 = 0 := by simp [ρ0, regs0]
  have h07 : ρ0 7 = 0 := by simp [ρ0, regs0]
  have h08 : ρ0 8 = 0 := by simp [ρ0, regs0]
  have h09 : ρ0 9 = 0 := by simp [ρ0, regs0]
  have h010 : ρ0 10 = 0 := by simp [ρ0, regs0]
  have h011 : ρ0 11 = 0 := by simp [ρ0, regs0]
  have s1 := setLin_spec (w := []) (0 : Fin 12) 1 7 (by decide) (by decide) (by decide) 4 6 ρ0 0 h01 h07
  set ρ1 := setR ρ0 1 (4 * ρ0 0 + 6)
  have s2 := setLin_spec (w := []) (0 : Fin 12) 2 7 (by decide) (by decide) (by decide) 4 4 ρ1 0
    (by simp [ρ1, setR_other, h02]) (by simp [ρ1, setR_other, h07])
  set ρ2 := setR ρ1 2 (4 * ρ1 0 + 4)
  have s3 := emitQHeader_spec (w := []) (1 : Fin 12) 2 7 8 9 10
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 0 (by simp [ρ2, ρ1, setR_other, h07]) (by simp [ρ2, ρ1, setR_other, h08])
    (by simp [ρ2, ρ1, setR_other, h09]) (by simp [ρ2, ρ1, setR_other, h010])
  have hρ2_1 : ρ2 1 = 4 * n + 6 := by simp [ρ2, ρ1, setR_same, setR_other, h00]
  have hρ2_2 : ρ2 2 = 4 * n + 4 := by simp [ρ2, ρ1, setR_same, setR_other, h00]
  rw [hρ2_1, hρ2_2] at s3
  have s4 := zeroReg_spec (w := []) (1 : Fin 12) (4 * n + 6) ρ2 0 hρ2_1
  have s5 := zeroReg_spec (w := []) (2 : Fin 12) (4 * n + 4) (setR ρ2 1 0) 0
    (by simp [setR_other, hρ2_2])
  have hall := s1.seq (s2.seq (s3.seq (s4.seq s5)))
  refine ⟨setR (setR ρ2 1 0) 2 0, ?_, runs_rw hall ?_ (by simp)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ2, ρ1, setR_same, setR_other, h00, h03, h04, h05, h06, h07, h08, h09, h010, h011]
  · simp only [ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]; omega

private def emitGeqCopy : Stmt 11 :=
  .seq (setLin 0 1 7 1 1)
  (.seq (setLin 0 2 7 1 1)
  (.seq (setLin 0 3 7 2 2)
  (.seq (emitCopyG 1 2 3 7 8 9 10)
  (.seq (zeroReg 2) (zeroReg 3)))))

private theorem emitGeqCopy_spec (n : Nat) (ρ0 : Regs 11) (hc : CleanRegs n ρ0) :
    ∃ ρF, CleanRegs n ρF ∧
      Runs [] emitGeqCopy ρ0 0 ρF 0 (1000 * (n + 1) ^ 2 + 1000 * (n + 1) + 400)
        (encodeQuantumGates (compile (n + (4 * n + 6)) (copyG (n + 1) (2 * (n + 1)) (n + 1)))) := by
  rcases hc with ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011⟩
  have s1 := setLin_spec (w := []) (0 : Fin 12) 1 7 (by decide) (by decide) (by decide) 1 1 ρ0 0 h01 h07
  set ρ1 := setR ρ0 1 (1 * ρ0 0 + 1)
  have s2 := setLin_spec (w := []) (0 : Fin 12) 2 7 (by decide) (by decide) (by decide) 1 1 ρ1 0
    (by simp [ρ1, setR_other, h02]) (by simp [ρ1, setR_other, h07])
  set ρ2 := setR ρ1 2 (1 * ρ1 0 + 1)
  have s3 := setLin_spec (w := []) (0 : Fin 12) 3 7 (by decide) (by decide) (by decide) 2 2 ρ2 0
    (by simp [ρ2, ρ1, setR_other, h03]) (by simp [ρ2, ρ1, setR_other, h07])
  set ρ3 := setR ρ2 3 (2 * ρ2 0 + 2)
  have s4 := emitCopyG_spec (m := n + (4 * n + 6)) (w := []) (1 : Fin 12) 2 3 7 8 9 10
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 1) (n + 1) (2 * (n + 1)) (by omega) (by omega) (by omega) ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ3, ρ2, ρ1, setR_same, setR_other, h00]; omega)
    (by simp [ρ3, ρ2, ρ1, setR_other, h07])
    (by simp [ρ3, ρ2, ρ1, setR_other, h08])
    (by simp [ρ3, ρ2, ρ1, setR_other, h09])
    (by simp [ρ3, ρ2, ρ1, setR_other, h010])
  set ρ4 := setR (setR (setR ρ3 2 ((n + 1) + (n + 1))) 3 (2 * (n + 1) + (n + 1))) 1 0
  have s5 := zeroReg_spec (w := []) (2 : Fin 12) (2 * (n + 1)) ρ4 0
    (by simp [ρ4, setR_same, setR_other]; omega)
  have s6 := zeroReg_spec (w := []) (3 : Fin 12) (3 * (n + 1)) (setR ρ4 2 0) 0
    (by simp [ρ4, setR_same, setR_other]; omega)
  have hall := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq s6))))
  refine ⟨setR (setR ρ4 2 0) 3 0, ?_, runs_rw hall ?_ (by simp)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00, h04, h05, h06, h07, h08, h09, h010, h011]
  · simp only [ρ2, ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]
    have hsq : (n + 1) * (96 * (n + 1 + (n + 1)) + 96 * (2 * (n + 1) + (n + 1)) + 27) ≤
        600 * (n + 1) ^ 2 := by
      calc (n + 1) * (96 * (n + 1 + (n + 1)) + 96 * (2 * (n + 1) + (n + 1)) + 27)
          ≤ (n + 1) * (600 * (n + 1)) := Nat.mul_le_mul_left (n + 1) (by omega)
        _ = 600 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    omega

private def emitGeqNotX : Stmt 11 :=
  .seq (setLin 0 1 7 1 1)
  (.seq (setLin 0 2 7 2 2)
  (.seq (emitNotG 1 2 7 8 9 10)
  (.seq (emitQX 2 7 8 9 10)
        (zeroReg 2))))

private theorem emitGeqNotX_spec (n : Nat) (ρ0 : Regs 11) (hc : CleanRegs n ρ0) :
    ∃ ρF, CleanRegs n ρF ∧
      Runs [] emitGeqNotX ρ0 0 ρF 0 (1000 * (n + 1) ^ 2 + 1000 * (n + 1) + 400)
        (encodeQuantumGates (compile (n + (4 * n + 6)) (notG (2 * (n + 1)) (n + 1))) ++
         encodeQuantumGates (compile (n + (4 * n + 6)) [AG.x (3 * (n + 1))])) := by
  rcases hc with ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011⟩
  have s1 := setLin_spec (w := []) (0 : Fin 12) 1 7 (by decide) (by decide) (by decide) 1 1 ρ0 0 h01 h07
  set ρ1 := setR ρ0 1 (1 * ρ0 0 + 1)
  have s2 := setLin_spec (w := []) (0 : Fin 12) 2 7 (by decide) (by decide) (by decide) 2 2 ρ1 0
    (by simp [ρ1, setR_other, h02]) (by simp [ρ1, setR_other, h07])
  set ρ2 := setR ρ1 2 (2 * ρ1 0 + 2)
  have s3 := emitNotG_spec (m := n + (4 * n + 6)) (w := []) (1 : Fin 12) 2 7 8 9 10
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 1) (2 * (n + 1)) (by omega) ρ2 0
    (by simp [ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ2, ρ1, setR_same, setR_other, h00]; omega)
    (by simp [ρ2, ρ1, setR_other, h07])
    (by simp [ρ2, ρ1, setR_other, h08])
    (by simp [ρ2, ρ1, setR_other, h09])
    (by simp [ρ2, ρ1, setR_other, h010])
  set ρ3 := setR (setR ρ2 2 (2 * (n + 1) + (n + 1))) 1 0
  have hxlt : 3 * (n + 1) < n + (4 * n + 6) := by omega
  have s4 := emitQX_spec (m := n + (4 * n + 6)) (w := []) (2 : Fin 12) 7 8 9 10
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, h07])
    (by simp [ρ3, ρ2, ρ1, setR_other, h08])
    (by simp [ρ3, ρ2, ρ1, setR_other, h09])
    (by simp [ρ3, ρ2, ρ1, setR_other, h010])
    ⟨3 * (n + 1), hxlt⟩
    (by simp [ρ3, setR_same, setR_other]; omega)
  have s5 := zeroReg_spec (w := []) (2 : Fin 12) (3 * (n + 1)) ρ3 0
    (by simp [ρ3, setR_same, setR_other]; omega)
  have hall := s1.seq (s2.seq (s3.seq (s4.seq s5)))
  refine ⟨setR ρ3 2 0, ?_, runs_rw hall ?_ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ3, ρ2, ρ1, setR_same, setR_other, h00, h03, h04, h05, h06, h07, h08, h09, h010, h011]
  · simp only [ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]
    have hsq : (n + 1) * (96 * (2 * (n + 1) + (n + 1)) + 17) ≤ 400 * (n + 1) ^ 2 := by
      calc (n + 1) * (96 * (2 * (n + 1) + (n + 1)) + 17)
          ≤ (n + 1) * (400 * (n + 1)) := Nat.mul_le_mul_left (n + 1) (by omega)
        _ = 400 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    omega
  · rw [encodeQuantumGates_compile_x hxlt]
    simp [compile, encodeQuantumGates]

private def emitGeqAdd : Stmt 11 :=
  .seq (setLin 0 1 7 1 1)
  (.seq (setLin 0 3 7 2 2)
  (.seq (setLin 0 4 7 3 3)
  (.seq (setLin 0 5 7 3 4)
  (.seq (setLin 0 6 7 4 5)
  (.seq (emitAddG 1 2 3 4 5 6 7 8 9 10)
  (.seq (zeroReg 2)
  (.seq (zeroReg 3)
  (.seq (zeroReg 4)
  (.seq (zeroReg 5) (zeroReg 6))))))))))

private theorem emitGeqAdd_spec (n : Nat) (ρ0 : Regs 11) (hc : CleanRegs n ρ0) :
    ∃ ρF,
      Runs [] emitGeqAdd ρ0 0 ρF 0 (8000 * (n + 1) ^ 2 + 2000 * (n + 1) + 400)
        (encodeQuantumGates (compile (n + (4 * n + 6))
          (addG 0 (2 * (n + 1)) (3 * (n + 1)) (4 * (n + 1) + 1) (n + 1)))) := by
  rcases hc with ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011⟩
  have s1 := setLin_spec (w := []) (0 : Fin 12) 1 7 (by decide) (by decide) (by decide) 1 1 ρ0 0 h01 h07
  set ρ1 := setR ρ0 1 (1 * ρ0 0 + 1)
  have s2 := setLin_spec (w := []) (0 : Fin 12) 3 7 (by decide) (by decide) (by decide) 2 2 ρ1 0
    (by simp [ρ1, setR_other, h03]) (by simp [ρ1, setR_other, h07])
  set ρ2 := setR ρ1 3 (2 * ρ1 0 + 2)
  have s3 := setLin_spec (w := []) (0 : Fin 12) 4 7 (by decide) (by decide) (by decide) 3 3 ρ2 0
    (by simp [ρ2, ρ1, setR_other, h04]) (by simp [ρ2, ρ1, setR_other, h07])
  set ρ3 := setR ρ2 4 (3 * ρ2 0 + 3)
  have s4 := setLin_spec (w := []) (0 : Fin 12) 5 7 (by decide) (by decide) (by decide) 3 4 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, h05]) (by simp [ρ3, ρ2, ρ1, setR_other, h07])
  set ρ4 := setR ρ3 5 (3 * ρ3 0 + 4)
  have s5 := setLin_spec (w := []) (0 : Fin 12) 6 7 (by decide) (by decide) (by decide) 4 5 ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h06]) (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h07])
  set ρ5 := setR ρ4 6 (4 * ρ4 0 + 5)
  have s6 := emitAddG_spec (m := n + (4 * n + 6)) (w := []) (1 : Fin 12) 2 3 4 5 6 7 8 9 10
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 1) 0 (2 * (n + 1)) (3 * (n + 1)) (4 * (n + 1) + 1)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    ρ5 0
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h02])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00]; omega)
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00]; omega)
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00]; omega)
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00]; omega)
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h07])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h08])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h09])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h010])
  set ρ6 := setR (setR (setR (setR (setR (setR ρ5 2 (0 + (n + 1))) 3 (2 * (n + 1) + (n + 1)))
    4 (3 * (n + 1) + (n + 1))) 5 (3 * (n + 1) + 1 + (n + 1))) 6 (4 * (n + 1) + 1 + (n + 1))) 1 0
  have s7 := zeroReg_spec (w := []) (2 : Fin 12) (n + 1) ρ6 0 (by simp [ρ6, setR_same, setR_other])
  have s8 := zeroReg_spec (w := []) (3 : Fin 12) (3 * (n + 1)) (setR ρ6 2 0) 0
    (by simp [ρ6, setR_same, setR_other]; omega)
  have s9 := zeroReg_spec (w := []) (4 : Fin 12) (4 * (n + 1)) (setR (setR ρ6 2 0) 3 0) 0
    (by simp [ρ6, setR_same, setR_other]; omega)
  have s10 := zeroReg_spec (w := []) (5 : Fin 12) (4 * (n + 1) + 1) (setR (setR (setR ρ6 2 0) 3 0) 4 0) 0
    (by simp [ρ6, setR_same, setR_other]; omega)
  have s11 := zeroReg_spec (w := []) (6 : Fin 12) (5 * (n + 1) + 1)
    (setR (setR (setR (setR ρ6 2 0) 3 0) 4 0) 5 0) 0
    (by simp [ρ6, setR_same, setR_other]; omega)
  have hall := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq
    (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq s11)))))))))
  refine ⟨_, runs_rw hall ?_ (by simp)⟩
  simp only [ρ4, ρ3, ρ2, ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]
  have hsq : (n + 1) * (384 * (0 + (n + 1)) + 384 * (2 * (n + 1) + (n + 1)) +
      600 * (3 * (n + 1) + 1 + (n + 1)) + 288 * (4 * (n + 1) + 1 + (n + 1)) + 320) ≤
      7000 * (n + 1) ^ 2 := by
    calc (n + 1) * (384 * (0 + (n + 1)) + 384 * (2 * (n + 1) + (n + 1)) +
          600 * (3 * (n + 1) + 1 + (n + 1)) + 288 * (4 * (n + 1) + 1 + (n + 1)) + 320)
        ≤ (n + 1) * (7000 * (n + 1)) := Nat.mul_le_mul_left (n + 1) (by omega)
      _ = 7000 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
  omega

/-- Register-machine program emitting `encodeQuantumCircuit (geqFamily n)`. -/
def emitGeqFamily : Stmt 11 :=
  .seq emitGeqHdr
  (.seq emitGeqCopy
  (.seq emitGeqNotX emitGeqAdd))

private theorem hbound_geq (steps n : Nat)
    (h : steps ≤ 2000 * (n + 1) +
      (1000 * (n + 1) ^ 2 + 1000 * (n + 1) + 400 +
      (1000 * (n + 1) ^ 2 + 1000 * (n + 1) + 400 +
      (8000 * (n + 1) ^ 2 + 2000 * (n + 1) + 400)))) :
    steps ≤ 10000 * (n + 1) ^ 2 + 6000 * (n + 1) + 1200 := by
  have heq : 2000 * (n + 1) +
      (1000 * (n + 1) ^ 2 + 1000 * (n + 1) + 400 +
      (1000 * (n + 1) ^ 2 + 1000 * (n + 1) + 400 +
      (8000 * (n + 1) ^ 2 + 2000 * (n + 1) + 400))) =
      10000 * (n + 1) ^ 2 + 6000 * (n + 1) + 1200 := by
    generalize (n + 1) ^ 2 = sq
    generalize (n + 1) = m
    omega
  rw [heq] at h
  exact h

/-- **PROVED.** `geqFamily` (the full 4-stage `Stage4Div.geqG` comparator circuit family)
    is `PUniformQuantum`, proved end-to-end through `Stage4PolySize.polyTime_of_rm`. -/
theorem geqFamily_pUniform : PUniformQuantum geqFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitGeqFamily
    (fun n => encodeQuantumCircuit (geqFamily n))
    (fun n => 10000 * (n + 1) ^ 2 + 6000 * (n + 1) + 1200)
    (by
      refine ⟨18000, 2, fun n => ?_⟩
      have h1 : n + 1 ≤ (n + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      have h2 : 1 ≤ (n + 1) ^ 2 := Nat.le_trans (Nat.succ_pos n) h1
      dsimp only; omega)
    (fun n => ?_)
  obtain ⟨ρ1, hc1, h1⟩ := emitGeqHdr_spec n
  obtain ⟨ρ2, hc2, h2⟩ := emitGeqCopy_spec n ρ1 hc1
  obtain ⟨ρ3, hc3, h3⟩ := emitGeqNotX_spec n ρ2 hc2
  obtain ⟨ρ4, h4⟩ := emitGeqAdd_spec n ρ3 hc3
  obtain ⟨steps, hsteps, hexec⟩ := h1.seq (h2.seq (h3.seq h4))
  refine ⟨ρ4, 0, steps, hbound_geq steps n hsteps, ?_⟩
  have hword :
      encodeHeader (4 * n + 6) (4 * n + 4) ++
      (encodeQuantumGates (compile (n + (4 * n + 6)) (copyG (n + 1) (2 * (n + 1)) (n + 1))) ++
       ((encodeQuantumGates (compile (n + (4 * n + 6)) (notG (2 * (n + 1)) (n + 1))) ++
         encodeQuantumGates (compile (n + (4 * n + 6)) [AG.x (3 * (n + 1))])) ++
        encodeQuantumGates (compile (n + (4 * n + 6))
          (addG 0 (2 * (n + 1)) (3 * (n + 1)) (4 * (n + 1) + 1) (n + 1))))) =
      encodeQuantumCircuit (geqFamily n) := by
    rw [← encodeQuantumGates_compile_append, ← encodeQuantumGates_compile_append,
      ← encodeQuantumGates_compile_append]
    unfold encodeQuantumCircuit geqFamily geqG
    simp [show 2 * (n + 1) + (n + 1) = 3 * (n + 1) by omega,
          show 2 * (n + 1) + 2 * (n + 1) + 1 = 4 * (n + 1) + 1 by omega,
          List.append_assoc]
  rw [← hword]
  exact hexec

end PvsBQP.Stage4.RMEmitArith
