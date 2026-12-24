/-
  Stage4RMEmitGcdWitness.lean — Tiered RM Emitters for `andChainAux`, `isZeroG`, and `divCheckG`

  Builds on `Stage4RMEmitGcdClean` (`Stmt 37`, Tier 0 = `0..11`, `shiftStmt 12` for `Stmt 25`):
  - Palindrome lemmas (`evenFactorCheckG_reverse`, `divCheckG_reverse`, `gcdWitnessCheckG_reverse`)
  - State-preserving `andChainAux` and `isZeroG` forward/reverse emitters (`Stmt 25`)
  - State-preserving `divCheckG` emitter (`emitDivCheckAt_spec`, `Stmt 37`, Tier 0 = `0..11`)
  (Composed into `gcdWitnessCheckG`, `evenOrGcdWitnessG`, and `PUniformQuantum` in `Stage4RMEmitGcdWitnessFull`.)

  Zero `sorry`, zero `admit`, zero `native_decide`.
-/
import Stage4RMEmitGcdClean

namespace PvsBQP.Stage4.RMEmitGcdWitness

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PolySize
open PvsBQP.Stage4.DivVerify
open PvsBQP.Stage4.GcdAG
open PvsBQP.Stage4.CFAG
open PvsBQP.Stage4.PostProc
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitAnd
open PvsBQP.Stage4.RMEmitArith
open PvsBQP.Stage4.RMEmitDiv
open PvsBQP.Stage4.RMEmitDivFull
open PvsBQP.Stage4.RMEmitDivCheck
open PvsBQP.Stage4.RMEmitGcd
open PvsBQP.Stage4.RMEmitGcdFull
open PvsBQP.Stage4.RMEmitGcdEuclid
open PvsBQP.Stage4.RMEmitGcdClean

/-! ## 1. Local combinators, palindrome lemmas, and closed-form helpers -/

private theorem runs_seq {k : Nat} {w : List OutSym} {s1 s2 : Stmt k}
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 b1 b2 : Nat} {o1 o2 : List OutSym}
    (h1 : Runs w s1 ρ0 p0 ρ1 p1 b1 o1) (h2 : Runs w s2 ρ1 p1 ρ2 p2 b2 o2) :
    Runs w (.seq s1 s2) ρ0 p0 ρ2 p2 (b1 + b2) (o1 ++ o2) := by
  obtain ⟨c1, hc1, e1⟩ := h1; obtain ⟨c2, hc2, e2⟩ := h2
  exact ⟨c1 + c2, Nat.add_le_add hc1 hc2, Exec.seq e1 e2⟩

private theorem runs_mono {k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ0 ρ1 : Regs k} {p0 p1 b1 b2 : Nat} {out : List OutSym}
    (h : b1 ≤ b2) (hr : Runs w s ρ0 p0 ρ1 p1 b1 out) :
    Runs w s ρ0 p0 ρ1 p1 b2 out := by
  obtain ⟨c, hc, e⟩ := hr; exact ⟨c, Nat.le_trans hc h, e⟩

private theorem fin26_ne_of_lt {a b : Fin 26} (h : a.val < b.val) : a ≠ b :=
  Fin.ne_of_val_ne (Nat.ne_of_lt h)

private theorem fin38_ne_of_lt {a b : Fin 38} (h : a.val < b.val) : a ≠ b :=
  Fin.ne_of_val_ne (Nat.ne_of_lt h)

private theorem setR26_ne {ρ : Regs 25} {r i : Fin 26} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne h)

private theorem setR38_ne {ρ : Regs 37} {r i : Fin 38} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne h)

private theorem patchHi_lo {d k : Nat} (ρ : Regs (d + k)) (ρ1 : Regs k)
    (j : Fin (d + k + 1)) (hj : j.val < d) : patchHi d k ρ ρ1 j = ρ j := by
  unfold patchHi; exact dite_eq_right (fun h => absurd h (by omega))

private theorem patchHi_hi {d k : Nat} (ρ : Regs (d + k)) (ρ1 : Regs k) (i : Fin (k + 1)) :
    patchHi d k ρ ρ1 (shiftReg d k i) = ρ1 i := by
  unfold patchHi shiftReg; simp

theorem evenFactorCheckG_reverse (Nb Kb out w p : Nat) :
    (evenFactorCheckG Nb Kb out w p).reverse = evenFactorCheckG Nb Kb out w p := by
  unfold evenFactorCheckG
  simp [List.reverse_append, List.append_assoc]

theorem divCheckG_reverse (Nb Kb Gb out w p : Nat) :
    (divCheckG Nb Kb Gb out w p).reverse = divCheckG Nb Kb Gb out w p := by
  unfold divCheckG
  simp [List.reverse_append, List.append_assoc]

theorem gcdWitnessCheckG_reverse (Nb Kb Ab out w p : Nat) :
    (gcdWitnessCheckG Nb Kb Ab out w p).reverse = gcdWitnessCheckG Nb Kb Ab out w p := by
  unfold gcdWitnessCheckG
  simp [List.reverse_append, divCheckG_reverse, List.append_assoc]

private theorem loadG_zero (b : Nat) : ∀ n : Nat, loadG b 0 n = []
  | 0 => rfl
  | n + 1 => by
    unfold loadG
    have hbit : natBit 0 0 = false := rfl
    rw [hbit]; simp [loadG_zero (b + 1) n]

theorem loadG_two (p w : Nat) (hw : 1 ≤ w) :
    loadG p 2 (w + 1) = [AG.x (p + 1)] := by
  obtain ⟨w', rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [show 1 + w' + 1 = (w' + 1) + 1 by omega]
  unfold loadG
  have h0 : natBit 2 0 = false := rfl
  rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
  unfold loadG
  have h1 : natBit (2 / 2) 0 = true := rfl
  rw [h1]; simp only [↓reduceIte, show 2 / 2 / 2 = 0 from rfl, loadG_zero, List.append_nil]

private theorem divRem_add_eq (w : Nat) : ∀ (k Rb p : Nat),
    divRem w (k + 1) Rb p + (w + 1) = p + (k + 1) * divStepSize w
  | 0, _, p => by
    simp only [divRem, divStepSize]; omega
  | k + 1, _, p => by
    change divRem w (k + 1) (p + 4 * (w + 1) + 1) (p + divStepSize w) + (w + 1) = _
    rw [divRem_add_eq w k (p + 4 * (w + 1) + 1) (p + divStepSize w)]
    rw [show (k + 1 + 1) * divStepSize w = divStepSize w + (k + 1) * divStepSize w by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]]
    omega

theorem divR_add_eq (w p : Nat) :
    divR w (w + 1) p + (w + 1) = p + divSize w (w + 1) := by
  unfold divR divSize
  rw [divRem_add_eq w w p (p + (w + 1) + (w + 1))]
  omega

theorem divSize_closed (w : Nat) :
    divSize w (w + 1) = 2 * (w + 1) + (w + 1) * (5 * (w + 1) + 1) := by
  unfold divSize divStepSize; omega

theorem evenCheckSize_closed (w : Nat) :
    evenCheckSize w = 8 * (w + 1) + 8 := by
  unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize; omega

/-! ## 2. Forward and reverse `andChainAux` and `isZeroG` emitters (`Stmt 25`, Tier 1/2 = `0..13`) -/

private def andChainTail (A p : Nat) : Nat → List AG
  | 0 => []
  | k + 1 => andChainTail A p k ++ [.ccx (p + k) (A + (k + 1)) (p + (k + 1))]

private theorem andChainAux_eq_cons_tail (A p : Nat) : ∀ k : Nat,
    andChainAux A p (k + 1) = [.cx A p] ++ andChainTail A p k
  | 0 => rfl
  | k + 1 => by
    change andChainAux A p (k + 1) ++ [.ccx (p + k) (A + (k + 1)) (p + (k + 1))] = _
    rw [andChainAux_eq_cons_tail A p k]
    simp [andChainTail]

private theorem andChainTail_shift (A p : Nat) : ∀ k : Nat,
    andChainTail A p (k + 1) = [.ccx p (A + 1) (p + 1)] ++ andChainTail (A + 1) (p + 1) k
  | 0 => rfl
  | k + 1 => by
    change andChainTail A p (k + 1) ++ [.ccx (p + (k + 1)) (A + (k + 2)) (p + (k + 2))] = _
    rw [andChainTail_shift A p k]
    simp only [andChainTail, List.append_assoc]
    have h1 : p + (k + 1) = p + 1 + k := by omega
    have h2 : A + (k + 2) = A + 1 + (k + 1) := by omega
    have h3 : p + (k + 2) = p + 1 + (k + 1) := by omega
    rw [h1, h2, h3]

private def andChainFwdLoop : Stmt 25 :=
  .whileNZ 14
    (.seq (emitQToffoli 16 15 17 22 23 24 25)
    (.seq (.inc 15)
    (.seq (.inc 16)
    (.seq (.inc 17)
          (.dec 14)))))

private theorem andChainFwdLoop_spec {m : Nat} {w : List OutSym} :
    ∀ (k A p : Nat) (ρ : Regs 25) (pos : Nat),
      ZeroFrom 18 ρ → ρ 14 = k → ρ 15 = A + 1 → ρ 16 = p → ρ 17 = p + 1 →
      A + (k + 1) ≤ m → p + (k + 1) ≤ m → (A + (k + 1) ≤ p ∨ p + (k + 1) ≤ A) →
      ∃ ρ', ZeroFrom 18 ρ' ∧ (∀ i : Fin 26, i.val < 14 → ρ' i = ρ i) ∧
        ρ' 14 = 0 ∧ ρ' 15 = A + 1 + k ∧ ρ' 16 = p + k ∧ ρ' 17 = p + 1 + k ∧
        Runs w andChainFwdLoop ρ pos ρ' pos (k * (288 * m + 36) + 2)
          (encodeQuantumGates (compile m (andChainTail A p k)))
  | 0, A, p, ρ, pos, hz, h14, h15, h16, h17, _, _, _ => by
    refine ⟨ρ, hz, fun _ _ => rfl, h14, by omega, by omega, by omega, ?_⟩
    simp only [andChainTail, compile, List.flatMap_nil, encodeQuantumGates, List.flatMap_nil]
    exact ⟨2, by omega, Exec.whileZ h14⟩
  | k + 1, A, p, ρ, pos, hz, h14, h15, h16, h17, hAm, hpm, hdisj => by
    have ht1 : p < m := by omega
    have ht2 : A + 1 < m := by omega
    have ht3 : p + 1 < m := by omega
    have hne1 : (⟨p, ht1⟩ : Fin m) ≠ ⟨p + 1, ht3⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : (⟨A + 1, ht2⟩ : Fin m) ≠ ⟨p + 1, ht3⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hgate := emitQToffoli_spec (m := m) (w := w) (16 : Fin 26) 15 17 22 23 24 25
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ρ pos (hz 22 (by decide)) (hz 23 (by decide)) (hz 24 (by decide)) (hz 25 (by decide))
      ⟨p, ht1⟩ ⟨A + 1, ht2⟩ ⟨p + 1, ht3⟩ hne1 hne2 h16 h15 h17
    have hinc15 : Runs w (.inc (15 : Fin 26)) ρ pos (setR ρ 15 (ρ 15 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 15 ρ pos⟩
    set ρ1 := setR ρ 15 (ρ 15 + 1)
    have hinc16 : Runs w (.inc (16 : Fin 26)) ρ1 pos (setR ρ1 16 (ρ1 16 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 16 ρ1 pos⟩
    set ρ2 := setR ρ1 16 (ρ1 16 + 1)
    have hinc17 : Runs w (.inc (17 : Fin 26)) ρ2 pos (setR ρ2 17 (ρ2 17 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 17 ρ2 pos⟩
    set ρ3 := setR ρ2 17 (ρ2 17 + 1)
    have hdec14 : Runs w (.dec (14 : Fin 26)) ρ3 pos (setR ρ3 14 (ρ3 14 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 14 ρ3 pos⟩
    set ρ4 := setR ρ3 14 (ρ3 14 - 1)
    have hbody := runs_seq hgate (runs_seq hinc15 (runs_seq hinc16 (runs_seq hinc17 hdec14)))
    simp only [List.append_nil] at hbody
    have hz4 : ZeroFrom 18 ρ4 := fun i hi => by
      simp only [ρ4, ρ3, ρ2, ρ1]
      rw [setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega)]
      exact hz i hi
    have h4_lo : ∀ i : Fin 26, i.val < 14 → ρ4 i = ρ i := fun i hi => by
      simp only [ρ4, ρ3, ρ2, ρ1]
      rw [setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega)]
    have h4_14 : ρ4 14 = k := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h14]
    have h4_15 : ρ4 15 = (A + 1) + 1 := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h15]
    have h4_16 : ρ4 16 = p + 1 := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h16]
    have h4_17 : ρ4 17 = (p + 1) + 1 := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h17]
    have hrec := andChainFwdLoop_spec (m := m) (w := w) k (A + 1) (p + 1) ρ4 pos
      hz4 h4_14 h4_15 h4_16 h4_17 (by omega) (by omega) (by omega)
    obtain ⟨ρ', hz', hlo', h14', h15', h16', h17', hrunRec⟩ := hrec
    refine ⟨ρ', hz', fun i hi => (hlo' i hi).trans (h4_lo i hi), h14', by omega, by omega, by omega, ?_⟩
    obtain ⟨cb, hcb, eb⟩ := hbody
    obtain ⟨cr, hcr, er⟩ := hrunRec
    have hout :
        encodeQuantumGate (QGate.toffoli ⟨p, ht1⟩ ⟨A + 1, ht2⟩ ⟨p + 1, ht3⟩ hne1 hne2) ++
        encodeQuantumGates (compile m (andChainTail (A + 1) (p + 1) k)) =
        encodeQuantumGates (compile m (andChainTail A p (k + 1))) := by
      rw [andChainTail_shift, encodeQuantumGates_compile_append]
      congr 1
      rw [encodeQuantumGates_compile_ccx ht1 ht2 ht3 (by omega) (by omega) []]
      simp [compile, encodeQuantumGates]
    rw [← hout]
    have hcost : cb + cr + 4 ≤ (k + 1) * (288 * m + 36) + 2 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact ⟨cb + cr + 4, hcost, Exec.whileS (by omega : ρ 14 ≠ 0) eb er⟩

private def andChainRevLoop : Stmt 25 :=
  .whileNZ 14
    (.seq (.dec 16)
    (.seq (emitQToffoli 16 15 17 22 23 24 25)
    (.seq (.dec 15)
    (.seq (.dec 17)
          (.dec 14)))))

private theorem andChainRevLoop_spec {m : Nat} {w : List OutSym} :
    ∀ (k A p : Nat) (ρ : Regs 25) (pos : Nat),
      ZeroFrom 18 ρ → ρ 14 = k → ρ 15 = A + k → ρ 16 = p + k → ρ 17 = p + k →
      A + (k + 1) ≤ m → p + (k + 1) ≤ m → (A + (k + 1) ≤ p ∨ p + (k + 1) ≤ A) →
      ∃ ρ', ZeroFrom 18 ρ' ∧ (∀ i : Fin 26, i.val < 14 → ρ' i = ρ i) ∧
        ρ' 14 = 0 ∧ ρ' 15 = A ∧ ρ' 16 = p ∧ ρ' 17 = p ∧
        Runs w andChainRevLoop ρ pos ρ' pos (k * (288 * m + 40) + 2)
          (encodeQuantumGates (compile m (andChainTail A p k).reverse))
  | 0, A, p, ρ, pos, hz, h14, h15, h16, h17, _, _, _ => by
    refine ⟨ρ, hz, fun _ _ => rfl, h14, by omega, by omega, by omega, ?_⟩
    simp only [andChainTail, List.reverse_nil, compile, List.flatMap_nil, encodeQuantumGates, List.flatMap_nil]
    exact ⟨2, by omega, Exec.whileZ h14⟩
  | k + 1, A, p, ρ, pos, hz, h14, h15, h16, h17, hAm, hpm, hdisj => by
    have hdec16 : Runs w (.dec (16 : Fin 26)) ρ pos (setR ρ 16 (ρ 16 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 16 ρ pos⟩
    set ρ1 := setR ρ 16 (ρ 16 - 1)
    have ht1 : p + k < m := by omega
    have ht2 : A + (k + 1) < m := by omega
    have ht3 : p + (k + 1) < m := by omega
    have hne1 : (⟨p + k, ht1⟩ : Fin m) ≠ ⟨p + (k + 1), ht3⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : (⟨A + (k + 1), ht2⟩ : Fin m) ≠ ⟨p + (k + 1), ht3⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hgate := emitQToffoli_spec (m := m) (w := w) (16 : Fin 26) 15 17 22 23 24 25
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ρ1 pos (by simp [ρ1, setR_other, hz 22 (by decide)]) (by simp [ρ1, setR_other, hz 23 (by decide)])
      (by simp [ρ1, setR_other, hz 24 (by decide)]) (by simp [ρ1, setR_other, hz 25 (by decide)])
      ⟨p + k, ht1⟩ ⟨A + (k + 1), ht2⟩ ⟨p + (k + 1), ht3⟩ hne1 hne2
      (by simp [ρ1, setR_same, h16]) (by simp [ρ1, setR_other, h15]) (by simp [ρ1, setR_other, h17])
    have hdec15 : Runs w (.dec (15 : Fin 26)) ρ1 pos (setR ρ1 15 (ρ1 15 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 15 ρ1 pos⟩
    set ρ2 := setR ρ1 15 (ρ1 15 - 1)
    have hdec17 : Runs w (.dec (17 : Fin 26)) ρ2 pos (setR ρ2 17 (ρ2 17 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 17 ρ2 pos⟩
    set ρ3 := setR ρ2 17 (ρ2 17 - 1)
    have hdec14 : Runs w (.dec (14 : Fin 26)) ρ3 pos (setR ρ3 14 (ρ3 14 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 14 ρ3 pos⟩
    set ρ4 := setR ρ3 14 (ρ3 14 - 1)
    have hbody := runs_seq hdec16 (runs_seq hgate (runs_seq hdec15 (runs_seq hdec17 hdec14)))
    simp only [List.nil_append, List.append_nil] at hbody
    have hz4 : ZeroFrom 18 ρ4 := fun i hi => by
      simp only [ρ4, ρ3, ρ2, ρ1]
      rw [setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega)]
      exact hz i hi
    have h4_lo : ∀ i : Fin 26, i.val < 14 → ρ4 i = ρ i := fun i hi => by
      simp only [ρ4, ρ3, ρ2, ρ1]
      rw [setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega)]
    have h4_14 : ρ4 14 = k := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h14]
    have h4_15 : ρ4 15 = A + k := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h15]
    have h4_16 : ρ4 16 = p + k := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h16]
    have h4_17 : ρ4 17 = p + k := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h17]
    have hrec := andChainRevLoop_spec (m := m) (w := w) k A p ρ4 pos
      hz4 h4_14 h4_15 h4_16 h4_17 (by omega) (by omega) (by omega)
    obtain ⟨ρ', hz', hlo', h14', h15', h16', h17', hrunRec⟩ := hrec
    refine ⟨ρ', hz', fun i hi => (hlo' i hi).trans (h4_lo i hi), h14', h15', h16', h17', ?_⟩
    obtain ⟨cb, hcb, eb⟩ := hbody
    obtain ⟨cr, hcr, er⟩ := hrunRec
    have hout :
        encodeQuantumGate (QGate.toffoli ⟨p + k, ht1⟩ ⟨A + (k + 1), ht2⟩ ⟨p + (k + 1), ht3⟩ hne1 hne2) ++
        encodeQuantumGates (compile m (andChainTail A p k).reverse) =
        encodeQuantumGates (compile m (andChainTail A p (k + 1)).reverse) := by
      simp only [andChainTail, List.reverse_append, List.reverse_singleton, encodeQuantumGates_compile_append]
      congr 1
      rw [encodeQuantumGates_compile_ccx ht1 ht2 ht3 (by omega) (by omega) []]
      simp [compile, encodeQuantumGates]
    rw [← hout]
    have hcost : cb + cr + 4 ≤ (k + 1) * (288 * m + 40) + 2 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact ⟨cb + cr + 4, hcost, Exec.whileS (by omega : ρ 14 ≠ 0) eb er⟩

/-- State-preserving forward `andChainAux (ρ rA) (ρ rP) (ρ rN)` emitter (`Stmt 25`, `r < 14`). -/
def emitAndChainAt (rA rP rN : Fin 26) : Stmt 25 :=
  .seq (emitCXOff rA rP 0 0)
  (.seq (addCopies rN 14 21 1)
  (.seq (.dec 14)
  (.seq (addCopies rA 15 21 1)
  (.seq (.inc 15)
  (.seq (addCopies rP 16 21 1)
  (.seq (addCopies rP 17 21 1)
  (.seq (.inc 17)
  (.seq andChainFwdLoop
        zeroTier3))))))))

theorem emitAndChainAt_spec {m : Nat} {w : List OutSym} (rA rP rN : Fin 26)
    (hA : rA.val < 14) (hP : rP.val < 14) (hN : rN.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hNpos : 1 ≤ ρ rN) (hAm : ρ rA + ρ rN ≤ m) (hPm : ρ rP + ρ rN ≤ m)
    (hdisj : ρ rA + ρ rN ≤ ρ rP ∨ ρ rP + ρ rN ≤ ρ rA) :
    Runs w (emitAndChainAt rA rP rN) ρ pos ρ pos
      (ρ rN * (288 * m + 40) + 450 * m + 160)
      (encodeQuantumGates (compile m (andChainAux (ρ rA) (ρ rP) (ρ rN)))) := by
  obtain ⟨k, hk⟩ : ∃ k, ρ rN = k + 1 := ⟨ρ rN - 1, by omega⟩
  have s0 := emitCXOff_spec (m := m) (w := w) rA rP hA hP 0 0 ρ pos hz (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at s0
  have s1 := addCopies_spec (w := w) rN 14 21 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rN)
  have s2 : Runs w (.dec (14 : Fin 26)) ρ1 pos (setR ρ1 14 (ρ1 14 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 14 ρ1 pos⟩
  set ρ2 := setR ρ1 14 (ρ1 14 - 1)
  have h2_lo : ∀ i : Fin 26, i.val < 14 → ρ2 i = ρ i := fun i hi => by
    simp only [ρ2, ρ1]; rw [setR26_ne (by omega), setR26_ne (by omega)]
  have s3 := addCopies_spec (w := w) rA 15 21 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 15 (ρ2 15 + 1 * ρ2 rA)
  have s4 : Runs w (.inc (15 : Fin 26)) ρ3 pos (setR ρ3 15 (ρ3 15 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 15 ρ3 pos⟩
  set ρ4 := setR ρ3 15 (ρ3 15 + 1)
  have h4_lo : ∀ i : Fin 26, i.val < 14 → ρ4 i = ρ i := fun i hi => by
    simp only [ρ4, ρ3]; rw [setR26_ne (by omega), setR26_ne (by omega)]; exact h2_lo i hi
  have s5 := addCopies_spec (w := w) rP 16 21 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ5 := setR ρ4 16 (ρ4 16 + 1 * ρ4 rP)
  have h5_lo : ∀ i : Fin 26, i.val < 14 → ρ5 i = ρ i := fun i hi => by
    simp only [ρ5]; rw [setR26_ne (by omega)]; exact h4_lo i hi
  have s6 := addCopies_spec (w := w) rP 17 21 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ5 pos
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ6 := setR ρ5 17 (ρ5 17 + 1 * ρ5 rP)
  have s7 : Runs w (.inc (17 : Fin 26)) ρ6 pos (setR ρ6 17 (ρ6 17 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 17 ρ6 pos⟩
  set ρ7 := setR ρ6 17 (ρ6 17 + 1)
  have h7_lo : ∀ i : Fin 26, i.val < 14 → ρ7 i = ρ i := fun i hi => by
    simp only [ρ7, ρ6]; rw [setR26_ne (by omega), setR26_ne (by omega)]; exact h5_lo i hi
  have hz7 : ZeroFrom 18 ρ7 := fun i hi => by
    simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega),
        setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega)]
    exact hz i (by omega)
  have h7_14 : ρ7 14 = k := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hz 14 (by decide), hk]
  have h7_15 : ρ7 15 = ρ rA + 1 := by
    have hA' := h2_lo rA hA
    simp only [ρ7, ρ6, ρ5, ρ4, ρ3, setR_other _ _ (by decide : (15 : Fin 26) ≠ 17),
      setR_other _ _ (by decide : (15 : Fin 26) ≠ 16), setR_same, hA']
    simp [ρ2, ρ1, setR_other, hz 15 (by decide)]
  have h7_16 : ρ7 16 = ρ rP := by
    have hP' := h4_lo rP hP
    simp only [ρ7, ρ6, ρ5, setR_other _ _ (by decide : (16 : Fin 26) ≠ 17), setR_same, hP']
    simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)]
  have h7_17 : ρ7 17 = ρ rP + 1 := by
    have hP' := h5_lo rP hP
    simp only [ρ7, ρ6, setR_same, hP']
    simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
  have hloop := andChainFwdLoop_spec (m := m) (w := w) k (ρ rA) (ρ rP) ρ7 pos
    hz7 h7_14 h7_15 h7_16 h7_17 (by omega) (by omega) (by omega)
  obtain ⟨ρ8, hz8, h8_lo, h8_14, h8_15, h8_16, h8_17, s8⟩ := hloop
  have s9 := zeroTier3_spec (w := w) ρ ρ8 pos m hz
    (fun i hi => (h8_lo i hi).trans (h7_lo i hi)) (hz8.mono (by decide))
    (fun i hi1 hi2 => by
      have h18 : i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ 18 ≤ i.val := by omega
      rcases h18 with h | h | h | h | h
      · have : i = 14 := Fin.ext h; subst this; omega
      · have : i = 15 := Fin.ext h; subst this; omega
      · have : i = 16 := Fin.ext h; subst this; omega
      · have : i = 17 := Fin.ext h; subst this; omega
      · rw [hz8 i h]; omega)
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4
    (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.cx (ρ rA) (ρ rP)]) ++
      encodeQuantumGates (compile m (andChainTail (ρ rA) (ρ rP) k)) =
      encodeQuantumGates (compile m (andChainAux (ρ rA) (ρ rP) (ρ rN))) := by
    rw [hk, andChainAux_eq_cons_tail, encodeQuantumGates_compile_append]
  rw [hout] at hseq
  rw [h2_lo rA hA, h4_lo rP hP, h5_lo rP hP] at hseq
  have hkm : k * (288 * m + 36) ≤ ρ rN * (288 * m + 40) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving reverse `(andChainAux (ρ rA) (ρ rP) (ρ rN)).reverse` emitter (`Stmt 25`, `r < 14`). -/
def emitAndChainRevAt (rA rP rN : Fin 26) : Stmt 25 :=
  .seq (addCopies rN 14 21 1)
  (.seq (.dec 14)
  (.seq (addCopies rA 15 21 1)
  (.seq (addCopies 14 15 21 1)
  (.seq (addCopies rP 16 21 1)
  (.seq (addCopies 14 16 21 1)
  (.seq (addCopies rP 17 21 1)
  (.seq (addCopies 14 17 21 1)
  (.seq andChainRevLoop
  (.seq zeroTier3
        (emitCXOff rA rP 0 0))))))))))

theorem emitAndChainRevAt_spec {m : Nat} {w : List OutSym} (rA rP rN : Fin 26)
    (hA : rA.val < 14) (hP : rP.val < 14) (hN : rN.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hNpos : 1 ≤ ρ rN) (hAm : ρ rA + ρ rN ≤ m) (hPm : ρ rP + ρ rN ≤ m)
    (hdisj : ρ rA + ρ rN ≤ ρ rP ∨ ρ rP + ρ rN ≤ ρ rA) :
    Runs w (emitAndChainRevAt rA rP rN) ρ pos ρ pos
      (ρ rN * (288 * m + 40) + 520 * m + 200)
      (encodeQuantumGates (compile m (andChainAux (ρ rA) (ρ rP) (ρ rN)).reverse)) := by
  obtain ⟨k, hk⟩ : ∃ k, ρ rN = k + 1 := ⟨ρ rN - 1, by omega⟩
  have s1 := addCopies_spec (w := w) rN 14 21 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rN)
  have s2 : Runs w (.dec (14 : Fin 26)) ρ1 pos (setR ρ1 14 (ρ1 14 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 14 ρ1 pos⟩
  set ρ2 := setR ρ1 14 (ρ1 14 - 1)
  have h2_lo : ∀ i : Fin 26, i.val < 14 → ρ2 i = ρ i := fun i hi => by
    simp only [ρ2, ρ1]; rw [setR26_ne (by omega), setR26_ne (by omega)]
  have h2_14 : ρ2 14 = k := by simp [ρ2, ρ1, setR_same, hz 14 (by decide), hk]
  have s3 := addCopies_spec (w := w) rA 15 21 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 15 (ρ2 15 + 1 * ρ2 rA)
  have s4 := addCopies_spec (w := w) (14 : Fin 26) 15 21 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ4 := setR ρ3 15 (ρ3 15 + 1 * ρ3 14)
  have h4_lo : ∀ i : Fin 26, i.val < 14 → ρ4 i = ρ i := fun i hi => by
    simp only [ρ4, ρ3]; rw [setR26_ne (by omega), setR26_ne (by omega)]; exact h2_lo i hi
  have s5 := addCopies_spec (w := w) rP 16 21 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ5 := setR ρ4 16 (ρ4 16 + 1 * ρ4 rP)
  have s6 := addCopies_spec (w := w) (14 : Fin 26) 16 21 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ6 := setR ρ5 16 (ρ5 16 + 1 * ρ5 14)
  have h6_lo : ∀ i : Fin 26, i.val < 14 → ρ6 i = ρ i := fun i hi => by
    simp only [ρ6, ρ5]; rw [setR26_ne (by omega), setR26_ne (by omega)]; exact h4_lo i hi
  have s7 := addCopies_spec (w := w) rP 17 21 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ6 pos
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ7 := setR ρ6 17 (ρ6 17 + 1 * ρ6 rP)
  have s8 := addCopies_spec (w := w) (14 : Fin 26) 17 21 (by decide) (by decide) (by decide) 1 ρ7 pos
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ8 := setR ρ7 17 (ρ7 17 + 1 * ρ7 14)
  have h8_lo : ∀ i : Fin 26, i.val < 14 → ρ8 i = ρ i := fun i hi => by
    simp only [ρ8, ρ7]; rw [setR26_ne (by omega), setR26_ne (by omega)]; exact h6_lo i hi
  have hz8 : ZeroFrom 18 ρ8 := fun i hi => by
    simp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega),
        setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega)]
    exact hz i (by omega)
  have h8_14 : ρ8 14 = k := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR_other, h2_14]
  have h3_14 : ρ3 14 = k := by simp [ρ3, setR_other, h2_14]
  have h5_14 : ρ5 14 = k := by simp [ρ5, ρ4, ρ3, setR_other, h2_14]
  have h7_14 : ρ7 14 = k := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, setR_other, h2_14]
  have h8_15 : ρ8 15 = ρ rA + k := by
    have hA' := h2_lo rA hA
    simp only [ρ8, ρ7, ρ6, ρ5, ρ4, setR_other _ _ (by decide : (15 : Fin 26) ≠ 17),
      setR_other _ _ (by decide : (15 : Fin 26) ≠ 16), setR_same, h3_14]
    simp only [ρ3, setR_same, hA']
    simp [ρ2, ρ1, setR_other, hz 15 (by decide)]
  have h8_16 : ρ8 16 = ρ rP + k := by
    have hP' := h4_lo rP hP
    simp only [ρ8, ρ7, ρ6, setR_other _ _ (by decide : (16 : Fin 26) ≠ 17), setR_same, h5_14]
    simp only [ρ5, setR_same, hP']
    simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)]
  have h8_17 : ρ8 17 = ρ rP + k := by
    have hP' := h6_lo rP hP
    simp only [ρ8, setR_same, h7_14]
    simp only [ρ7, setR_same, hP']
    simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
  have hloop := andChainRevLoop_spec (m := m) (w := w) k (ρ rA) (ρ rP) ρ8 pos
    hz8 h8_14 h8_15 h8_16 h8_17 (by omega) (by omega) (by omega)
  obtain ⟨ρ9, hz9, h9_lo, h9_14, h9_15, h9_16, h9_17, s9⟩ := hloop
  have s10 := zeroTier3_spec (w := w) ρ ρ9 pos m hz
    (fun i hi => (h9_lo i hi).trans (h8_lo i hi)) (hz9.mono (by decide))
    (fun i hi1 hi2 => by
      have h18 : i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ 18 ≤ i.val := by omega
      rcases h18 with h | h | h | h | h
      · have : i = 14 := Fin.ext h; subst this; omega
      · have : i = 15 := Fin.ext h; subst this; omega
      · have : i = 16 := Fin.ext h; subst this; omega
      · have : i = 17 := Fin.ext h; subst this; omega
      · rw [hz9 i h]; omega)
  have s11 := emitCXOff_spec (m := m) (w := w) rA rP hA hP 0 0 ρ pos hz (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at s11
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (andChainTail (ρ rA) (ρ rP) k).reverse) ++
      encodeQuantumGates (compile m [AG.cx (ρ rA) (ρ rP)]) =
      encodeQuantumGates (compile m (andChainAux (ρ rA) (ρ rP) (ρ rN)).reverse) := by
    rw [hk, andChainAux_eq_cons_tail, List.reverse_append, List.reverse_singleton, encodeQuantumGates_compile_append]
  rw [hout] at hseq
  rw [h2_lo rA hA, h3_14, h4_lo rP hP, h5_14, h6_lo rP hP, h7_14] at hseq
  have hkm : k * (288 * m + 40) ≤ ρ rN * (288 * m + 40) :=
    Nat.mul_le_mul (by omega) (Nat.le_refl _)
  exact runs_mono (by omega) hseq

/-- State-preserving `[AG.cx (ρ rP + ρ rN - 1) (ρ rT)]` (`Stmt 25`, `r < 14`). -/
private def emitCXSub1 (rP rN rT : Fin 26) : Stmt 25 :=
  .seq (addCopies rP 14 21 1)
  (.seq (addCopies rN 14 21 1)
  (.seq (.dec 14)
  (.seq (emitQCNOT 14 rT 22 23 24 25)
        (zeroReg 14))))

private theorem emitCXSub1_spec {m : Nat} {w : List OutSym} (rP rN rT : Fin 26)
    (hP : rP.val < 14) (hN : rN.val < 14) (hT : rT.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hNpos : 1 ≤ ρ rN) (hPm : ρ rP + ρ rN ≤ m) (hTm : ρ rT < m) (hne : ρ rP + (ρ rN - 1) ≠ ρ rT) :
    Runs w (emitCXSub1 rP rN rT) ρ pos ρ pos (260 * m + 60)
      (encodeQuantumGates (compile m [AG.cx (ρ rP + (ρ rN - 1)) (ρ rT)])) := by
  have s1 := addCopies_spec (w := w) rP 14 21 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rP)
  have h1_N : ρ1 rN = ρ rN := setR26_ne (by omega)
  have s2 := addCopies_spec (w := w) rN 14 21 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 14 (ρ1 14 + 1 * ρ1 rN)
  have s3 : Runs w (.dec (14 : Fin 26)) ρ2 pos (setR ρ2 14 (ρ2 14 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 14 ρ2 pos⟩
  set ρ3 := setR ρ2 14 (ρ2 14 - 1)
  have h3_14 : ρ3 14 = ρ rP + (ρ rN - 1) := by
    have h2_14 : ρ2 14 = ρ rP + ρ rN := by
      simp only [ρ2, setR_same, h1_N]; simp [ρ1, setR_same, hz 14 (by decide)]
    simp only [ρ3, setR_same, h2_14]; omega
  have h3_T : ρ3 rT = ρ rT := by simp only [ρ3, ρ2, ρ1]; rw [setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega)]
  have hlt1 : ρ rP + (ρ rN - 1) < m := by omega
  have hne' : (⟨ρ rP + (ρ rN - 1), hlt1⟩ : Fin m) ≠ ⟨ρ rT, hTm⟩ := by intro h; exact hne (congrArg Fin.val h)
  have s4 := emitQCNOT_spec (m := m) (w := w) (14 : Fin 26) rT 22 23 24 25
    (by decide) (by decide) (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega))
    (by decide) (by decide) (by decide) (by decide)
    ρ3 pos (by simp [ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
    ⟨ρ rP + (ρ rN - 1), hlt1⟩ ⟨ρ rT, hTm⟩ hne' h3_14 h3_T
  have s5 := zeroReg_spec (w := w) (14 : Fin 26) (ρ rP + (ρ rN - 1)) ρ3 pos h3_14
  have hfin : setR ρ3 14 0 = ρ := by
    funext i; by_cases h : i = 14
    · subst h; simp [setR_same, hz 14 (by decide)]
    · simp [ρ3, ρ2, ρ1, setR_other _ _ h]
  rw [hfin] at s5
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout : encodeQuantumGate (QGate.cnot ⟨ρ rP + (ρ rN - 1), hlt1⟩ ⟨ρ rT, hTm⟩ hne') =
      encodeQuantumGates (compile m [AG.cx (ρ rP + (ρ rN - 1)) (ρ rT)]) := by
    simp [compile, AG.toQ, encodeQuantumGates, hlt1, hTm, hne]
  rw [hout, h1_N] at hseq
  exact runs_mono (by omega) hseq

/-- State-preserving forward `isZeroG (ρ rA) (ρ rT) (ρ rN) (ρ rP)` emitter (`Stmt 25`, `r < 14`). -/
def emitIsZeroAt (rA rT rN rP : Fin 26) : Stmt 25 :=
  .seq (emitNotLin rA rN 0 0)
  (.seq (emitAndChainAt rA rP rN)
  (.seq (emitCXSub1 rP rN rT)
  (.seq (emitAndChainRevAt rA rP rN)
        (emitNotLin rA rN 0 0))))

theorem emitIsZeroAt_spec {m : Nat} {w : List OutSym} (rA rT rN rP : Fin 26)
    (hA : rA.val < 14) (hT : rT.val < 14) (hN : rN.val < 14) (hP : rP.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hNpos : 1 ≤ ρ rN) (hAm : ρ rA + ρ rN ≤ m) (hPm : ρ rP + ρ rN ≤ m) (hTm : ρ rT < m)
    (hdisj : ρ rA + ρ rN ≤ ρ rP ∨ ρ rP + ρ rN ≤ ρ rA) (hTP : ρ rP + (ρ rN - 1) ≠ ρ rT) :
    Runs w (emitIsZeroAt rA rT rN rP) ρ pos ρ pos
      (ρ rN * (768 * m + 120) + 1500 * m + 600)
      (encodeQuantumGates (compile m (isZeroG (ρ rA) (ρ rT) (ρ rN) (ρ rP)))) := by
  have s1 := emitNotLin_spec (m := m) (w := w) rA rN hA hN 0 0 ρ pos hz (by omega)
  have s2 := emitAndChainAt_spec (m := m) (w := w) rA rP rN hA hP hN ρ pos hz hNpos hAm hPm hdisj
  have s3 := emitCXSub1_spec (m := m) (w := w) rP rN rT hP hN hT ρ pos hz hNpos hPm hTm hTP
  have s4 := emitAndChainRevAt_spec (m := m) (w := w) rA rP rN hA hP hN ρ pos hz hNpos hAm hPm hdisj
  have s5 := emitNotLin_spec (m := m) (w := w) rA rN hA hN 0 0 ρ pos hz (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s1 s5
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  have hout :
      encodeQuantumGates (compile m (notG (ρ rA) (ρ rN))) ++
      (encodeQuantumGates (compile m (andChainAux (ρ rA) (ρ rP) (ρ rN))) ++
       (encodeQuantumGates (compile m [AG.cx (ρ rP + (ρ rN - 1)) (ρ rT)]) ++
        (encodeQuantumGates (compile m (andChainAux (ρ rA) (ρ rP) (ρ rN)).reverse) ++
         encodeQuantumGates (compile m (notG (ρ rA) (ρ rN)))))) =
      encodeQuantumGates (compile m (isZeroG (ρ rA) (ρ rT) (ρ rN) (ρ rP))) := by
    unfold isZeroG; simp only [show ρ rN ≠ 0 by omega, ↓reduceIte]
    simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rN * (96 * m + 17) + ρ rN * (288 * m + 40) + ρ rN * (288 * m + 40) + ρ rN * (96 * m + 17) ≤
      ρ rN * (768 * m + 120) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving reverse `(isZeroG (ρ rA) (ρ rT) (ρ rN) (ρ rP)).reverse` emitter (`Stmt 25`, `r < 14`). -/
def emitIsZeroRevAt (rA rT rN rP : Fin 26) : Stmt 25 :=
  .seq (emitNotLinRev rA rN 0 0)
  (.seq (emitAndChainAt rA rP rN)
  (.seq (emitCXSub1 rP rN rT)
  (.seq (emitAndChainRevAt rA rP rN)
        (emitNotLinRev rA rN 0 0))))

theorem emitIsZeroRevAt_spec {m : Nat} {w : List OutSym} (rA rT rN rP : Fin 26)
    (hA : rA.val < 14) (hT : rT.val < 14) (hN : rN.val < 14) (hP : rP.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hNpos : 1 ≤ ρ rN) (hAm : ρ rA + ρ rN ≤ m) (hPm : ρ rP + ρ rN ≤ m) (hTm : ρ rT < m)
    (hdisj : ρ rA + ρ rN ≤ ρ rP ∨ ρ rP + ρ rN ≤ ρ rA) (hTP : ρ rP + (ρ rN - 1) ≠ ρ rT) :
    Runs w (emitIsZeroRevAt rA rT rN rP) ρ pos ρ pos
      (ρ rN * (768 * m + 150) + 1500 * m + 650)
      (encodeQuantumGates (compile m (isZeroG (ρ rA) (ρ rT) (ρ rN) (ρ rP)).reverse)) := by
  have s1 := emitNotLinRev_spec (m := m) (w := w) rA rN hA hN 0 0 ρ pos hz (by omega)
  have s2 := emitAndChainAt_spec (m := m) (w := w) rA rP rN hA hP hN ρ pos hz hNpos hAm hPm hdisj
  have s3 := emitCXSub1_spec (m := m) (w := w) rP rN rT hP hN hT ρ pos hz hNpos hPm hTm hTP
  have s4 := emitAndChainRevAt_spec (m := m) (w := w) rA rP rN hA hP hN ρ pos hz hNpos hAm hPm hdisj
  have s5 := emitNotLinRev_spec (m := m) (w := w) rA rN hA hN 0 0 ρ pos hz (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s1 s5
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  have hout :
      encodeQuantumGates (compile m (notG (ρ rA) (ρ rN)).reverse) ++
      (encodeQuantumGates (compile m (andChainAux (ρ rA) (ρ rP) (ρ rN))) ++
       (encodeQuantumGates (compile m [AG.cx (ρ rP + (ρ rN - 1)) (ρ rT)]) ++
        (encodeQuantumGates (compile m (andChainAux (ρ rA) (ρ rP) (ρ rN)).reverse) ++
         encodeQuantumGates (compile m (notG (ρ rA) (ρ rN)).reverse)))) =
      encodeQuantumGates (compile m (isZeroG (ρ rA) (ρ rT) (ρ rN) (ρ rP)).reverse) := by
    unfold isZeroG; simp only [show ρ rN ≠ 0 by omega, ↓reduceIte]
    simp only [List.reverse_append, List.reverse_singleton, List.reverse_reverse,
      encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rN * (96 * m + 30) + ρ rN * (288 * m + 40) + ρ rN * (288 * m + 40) + ρ rN * (96 * m + 30) ≤
      ρ rN * (768 * m + 150) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq


/-! ## 3. State-preserving `divCheckG` emitter (`Stmt 37`, Tier 0 = `0..11`) -/


private theorem dcPreFwd_wrap_le {m W1 A B C D E F G H I J : Nat}
    (hmul : A + B + C + D ≤ E)
    (hF : F ≤ m) (hG : G ≤ m) (hH : H ≤ m) (hI : I ≤ m) (hJ : J ≤ m) (hW1 : W1 ≤ m) :
    1 * (16 * F + 10) + 1 + (1 * (16 * G + 10) + 1 + (1 * (16 * H + 10) + 1 +
      (1 * (16 * I + 10) + 1 + (1 * (16 * W1 + 10) + 1 + (1 * (16 * J + 10) + 1 +
      (1 * (16 * J + 10) + 1 + (10 * (16 * W1 + 10) + 1 + (1 + (1 + (1 +
      (162 * m + 50 + (A + (16 * 0 + 16 * 0 + 112 * 1 + 660) * m + 10 * 0 + 10 * 0 + 70 * 1 + 2 * 0 + 2 * 0 + 20 * 0 + 450 +
      (B + (16 * 0 + 16 * 0 + 112 * 4 + 660) * m + 10 * 0 + 10 * 0 + 70 * 4 + 2 * 0 + 2 * 0 + 20 * 1 + 450 +
      (C + (16 * 0 + 16 * 0 + 112 * 7 + 660) * m + 10 * 0 + 10 * 0 + 70 * 7 + 2 * 0 + 2 * 0 + 20 * 2 + 450 +
      ((16 * 9 + 162) * m + 10 * 9 + 2 * 2 + 50 + (D + 300 * m + 200)))))))))))))))) ≤
    E + 5500 * m + 3000 := by
  have hp1 : ∀ x, 1 * (16 * F + 10) + 1 + (1 * (16 * G + 10) + 1 + (1 * (16 * H + 10) + 1 +
      (1 * (16 * I + 10) + 1 + (1 * (16 * W1 + 10) + 1 + (1 * (16 * J + 10) + 1 +
      (1 * (16 * J + 10) + 1 + (10 * (16 * W1 + 10) + 1 + (1 + (1 + (1 + x)))))))))) ≤
      272 * m + 200 + x := by intro x; omega
  refine Nat.le_trans (hp1 _) ?_
  have hp2 : ∀ x, 162 * m + 50 + (A + (16 * 0 + 16 * 0 + 112 * 1 + 660) * m + 10 * 0 + 10 * 0 + 70 * 1 + 2 * 0 + 2 * 0 + 20 * 0 + 450 +
      (B + (16 * 0 + 16 * 0 + 112 * 4 + 660) * m + 10 * 0 + 10 * 0 + 70 * 4 + 2 * 0 + 2 * 0 + 20 * 1 + 450 +
      (C + (16 * 0 + 16 * 0 + 112 * 7 + 660) * m + 10 * 0 + 10 * 0 + 70 * 7 + 2 * 0 + 2 * 0 + 20 * 2 + 450 + x))) ≤
      A + B + C + 3500 * m + 2350 + x := by intro x; omega
  have hstep := hp2 ((16 * 9 + 162) * m + 10 * 9 + 2 * 2 + 50 + (D + 300 * m + 200))
  omega





private theorem dcAt_cost_le {m W1 : Nat} :
    W1 * (W1 * (2880 * m + 470) + 10000 * m + 3600) + 5500 * m + 3000 +
    (W1 * (1700 * m + 360) + 10000 * m + 4000 +
    (W1 * (W1 * (2880 * m + 520) + 10200 * m + 3800) + 8000 * m + 5000)) ≤
    W1 * (W1 * (5760 * m + 990) + 21900 * m + 7760) + 23500 * m + 12000 := by
  have hsq : W1 * (2880 * m + 470) + W1 * (2880 * m + 520) = W1 * (5760 * m + 990) := by
    rw [← Nat.mul_add]; exact congrArg _ (by omega)
  have h1 :
      W1 * (W1 * (2880 * m + 470) + 10000 * m + 3600) +
      W1 * (1700 * m + 360) +
      W1 * (W1 * (2880 * m + 520) + 10200 * m + 3800) ≤
      W1 * (W1 * (5760 * m + 990) + 21900 * m + 7760) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h2 : ∀ (X Y Z U : Nat), X + Y + Z ≤ U →
      X + 5500 * m + 3000 + (Y + 10000 * m + 4000 + (Z + 8000 * m + 5000)) ≤ U + 23500 * m + 12000 := by
    intros; omega
  exact h2 _ _ _ _ h1

private def emitDivCheckPreFwd (rNb rKb rGb rW rW1 rP : Fin 38) : Stmt 37 :=
  .seq (addCopies rNb 12 26 1)
  (.seq (addCopies rKb 13 26 1)
  (.seq (addCopies rGb 14 26 1)
  (.seq (addCopies rW 15 26 1)
  (.seq (addCopies rW1 16 26 1)
  (.seq (addCopies rP 17 26 1)
  (.seq (addCopies rP 18 26 1)
  (.seq (addCopies rW1 18 26 10)
  (.seq (.inc 18)
  (.seq (.inc 18)
  (.seq (.inc 18)
  (.seq (shiftStmt 12 (emitXOff 5 1))
  (.seq (shiftStmt 12 (emitGeqLin 2 5 4 5 0 0 0 0 1 0))
  (.seq (shiftStmt 12 (emitGeqLin 1 2 4 5 0 0 0 0 4 1))
  (.seq (shiftStmt 12 (emitGeqLin 2 0 4 5 0 0 0 0 7 2))
  (.seq (shiftStmt 12 (emitXLin 5 4 9 2))
        (shiftStmt 12 (emitDivAt 0 2 3 4 6)))))))))))))))))

private theorem emitDivCheckPreFwd_spec {m : Nat} {w : List OutSym}
    (rNb rKb rGb rW rW1 rP : Fin 38)
    (hNb : rNb.val < 12) (hKb : rKb.val < 12) (hGb : rGb.val < 12)
    (hW : rW.val < 12) (hW1 : rW1.val < 12) (hP : rP.val < 12)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1) (hWpos : 1 ≤ ρ rW)
    (hNm : ρ rNb + (ρ rW + 1) ≤ m) (hKm : ρ rKb + (ρ rW + 1) ≤ m)
    (hGm : ρ rGb + (ρ rW + 1) ≤ m) (hPm : ρ rP + divCheckSize (ρ rW) ≤ m)
    (hNP : Out (ρ rNb) (ρ rW + 1) (ρ rP) (divCheckSize (ρ rW)))
    (hKP : Out (ρ rKb) (ρ rW + 1) (ρ rP) (divCheckSize (ρ rW)))
    (hGP : Out (ρ rGb) (ρ rW + 1) (ρ rP) (divCheckSize (ρ rW))) :
    ∃ ρ11, ZeroFrom 19 ρ11 ∧ (∀ i : Fin 38, i.val < 12 → ρ11 i = ρ i) ∧
      ρ11 12 = ρ rNb ∧ ρ11 13 = ρ rKb ∧ ρ11 14 = ρ rGb ∧ ρ11 15 = ρ rW ∧
      ρ11 16 = ρ rW + 1 ∧ ρ11 17 = ρ rP ∧ ρ11 18 = ρ rP + dcOffDiv (ρ rW) ∧
      Runs w (emitDivCheckPreFwd rNb rKb rGb rW rW1 rP) ρ pos ρ11 pos
        ((ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 470) + 10000 * m + 3600) + 5500 * m + 3000)
        (encodeQuantumGates (compile m
          (loadG (ρ rP + dcOffTwo (ρ rW)) 2 (ρ rW + 1) ++
           geqG (ρ rGb) (ρ rP + dcOffTwo (ρ rW)) (ρ rW + 1) (ρ rP + dcOffG1 (ρ rW)) ++
           geqG (ρ rKb) (ρ rGb) (ρ rW + 1) (ρ rP + dcOffG2 (ρ rW)) ++
           geqG (ρ rGb) (ρ rNb) (ρ rW + 1) (ρ rP + dcOffG3 (ρ rW)) ++
           [AG.x (ρ rP + dcOffG3 (ρ rW) + 2 * (ρ rW + 1))] ++
           divG (ρ rNb) (ρ rGb) (ρ rW) (ρ rW + 1) (ρ rP + dcOffDiv (ρ rW))))) := by
  have hdcs : divCheckSize (ρ rW) = 11 * (ρ rW + 1) + 11 + divSize (ρ rW) (ρ rW + 1) := by
    unfold divCheckSize dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize; omega
  have ho1 : dcOffG1 (ρ rW) = ρ rW + 1 := rfl
  have ho2 : dcOffG2 (ρ rW) = 4 * (ρ rW + 1) + 1 := by unfold dcOffG2 dcOffG1 geqSize; omega
  have ho3 : dcOffG3 (ρ rW) = 7 * (ρ rW + 1) + 2 := by unfold dcOffG3 dcOffG2 dcOffG1 geqSize; omega
  have hoDiv : dcOffDiv (ρ rW) = 10 * (ρ rW + 1) + 3 := by unfold dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize; omega
  have s1 := addCopies_spec (w := w) rNb 12 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 26 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 12 (ρ 12 + 1 * ρ rNb) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_lo : ∀ i : Fin 38, i.val < 12 → ρ1 i = ρ i := fun i hi => by rw [hρ1, setR38_ne (by omega)]
  have s2 := addCopies_spec (w := w) rKb 13 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 13 (ρ1 13 + 1 * ρ1 rKb) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_lo : ∀ i : Fin 38, i.val < 12 → ρ2 i = ρ i := fun i hi => by rw [hρ2, setR38_ne (by omega)]; exact h1_lo i hi
  have s3 := addCopies_spec (w := w) rGb 14 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 14 (ρ2 14 + 1 * ρ2 rGb) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_lo : ∀ i : Fin 38, i.val < 12 → ρ3 i = ρ i := fun i hi => by rw [hρ3, setR38_ne (by omega)]; exact h2_lo i hi
  have s4 := addCopies_spec (w := w) rW 15 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 15 (ρ3 15 + 1 * ρ3 rW) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_lo : ∀ i : Fin 38, i.val < 12 → ρ4 i = ρ i := fun i hi => by rw [hρ4, setR38_ne (by omega)]; exact h3_lo i hi
  have s5 := addCopies_spec (w := w) rW1 16 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 16 (ρ4 16 + 1 * ρ4 rW1) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h5_lo : ∀ i : Fin 38, i.val < 12 → ρ5 i = ρ i := fun i hi => by rw [hρ5, setR38_ne (by omega)]; exact h4_lo i hi
  have s6 := addCopies_spec (w := w) rP 17 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 17 (ρ5 17 + 1 * ρ5 rP) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have h6_lo : ∀ i : Fin 38, i.val < 12 → ρ6 i = ρ i := fun i hi => by rw [hρ6, setR38_ne (by omega)]; exact h5_lo i hi
  have s7 := addCopies_spec (w := w) rP 18 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 18 (ρ6 18 + 1 * ρ6 rP) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have h7_lo : ∀ i : Fin 38, i.val < 12 → ρ7 i = ρ i := fun i hi => by rw [hρ7, setR38_ne (by omega)]; exact h6_lo i hi
  have s8 := addCopies_spec (w := w) rW1 18 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 10 ρ7 pos
    (by rw [hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 18 (ρ7 18 + 10 * ρ7 rW1) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 : Runs w (.inc (18 : Fin 38)) ρ8 pos (setR ρ8 18 (ρ8 18 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 18 ρ8 pos⟩
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 18 (ρ8 18 + 1) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 : Runs w (.inc (18 : Fin 38)) ρ9 pos (setR ρ9 18 (ρ9 18 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 18 ρ9 pos⟩
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 18 (ρ9 18 + 1) := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 : Runs w (.inc (18 : Fin 38)) ρ10 pos (setR ρ10 18 (ρ10 18 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 18 ρ10 pos⟩
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 18 (ρ10 18 + 1) := ⟨_, rfl⟩; rw [← hρ11] at s11
  have hz11 : ZeroFrom 19 ρ11 := fun i hi => by
    rw [hρ11, setR38_ne (by omega), hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega),
        hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), hρ6, setR38_ne (by omega),
        hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega),
        hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
    exact hz i (by omega)
  have h11_lo : ∀ i : Fin 38, i.val < 12 → ρ11 i = ρ i := fun i hi => by
    rw [hρ11, setR38_ne (by omega), hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega),
        hρ8, setR38_ne (by omega)]; exact h7_lo i hi
  have h11_12 : ρ11 12 = ρ rNb := by
    rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
        hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide),
        hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
        hρ2, setR38_ne (by decide), hρ1, setR_same, hz 12 (by decide)]; omega
  have h11_13 : ρ11 13 = ρ rKb := by
    rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
        hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide),
        hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
        hρ2, setR_same, h1_lo rKb hKb, hρ1, setR38_ne (by decide), hz 13 (by decide)]; omega
  have h11_14 : ρ11 14 = ρ rGb := by
    rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
        hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide),
        hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR_same, h2_lo rGb hGb,
        hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 14 (by decide)]; omega
  have h11_15 : ρ11 15 = ρ rW := by
    rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
        hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide),
        hρ5, setR38_ne (by decide), hρ4, setR_same, h3_lo rW hW,
        hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 15 (by decide)]; omega
  have h11_16 : ρ11 16 = ρ rW + 1 := by
    rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
        hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide),
        hρ5, setR_same, h4_lo rW1 hW1, hW1eq,
        hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide),
        hρ1, setR38_ne (by decide), hz 16 (by decide)]; omega
  have h11_17 : ρ11 17 = ρ rP := by
    rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
        hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR_same, h5_lo rP hP,
        hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
        hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 17 (by decide)]; omega
  have h11_18 : ρ11 18 = ρ rP + dcOffDiv (ρ rW) := by
    have h6_18 : ρ6 18 = 0 := by
      rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide),
          hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 18 (by decide)
    rw [hρ11, setR_same, hρ10, setR_same, hρ9, setR_same, hρ8, setR_same, h7_lo rW1 hW1,
        hρ7, setR_same, h6_18, h6_lo rP hP, hW1eq, hoDiv]; omega
  let σ : Regs 25 := fun i => ρ11 (shiftReg 12 25 i)
  have hσz7 : ZeroFrom 7 σ := fun i hi => hz11 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσz14 : ZeroFrom 14 σ := hσz7.mono (by decide)
  have hσ_eq : σ 0 = ρ rNb ∧ σ 1 = ρ rKb ∧ σ 2 = ρ rGb ∧ σ 3 = ρ rW ∧ σ 4 = ρ rW + 1 ∧
      σ 5 = ρ rP ∧ σ 6 = ρ rP + dcOffDiv (ρ rW) :=
    ⟨h11_12, h11_13, h11_14, h11_15, h11_16, h11_17, h11_18⟩
  have s12' := emitXOff_spec (m := m) (w := w) 5 (by decide) 1 σ pos hσz14 (by rw [hσ_eq.2.2.2.2.2.1]; omega)
  rw [hσ_eq.2.2.2.2.2.1] at s12'
  have s12 := runs_shiftStmt_self (d := 12) s12' ρ11 (fun _ => rfl)
  have s13' := emitGeqLin_spec (m := m) (w := w) 2 5 4 5 (by decide) (by decide) (by decide) (by decide)
    0 0 0 0 1 0 σ pos hσz14
    (by rw [hσ_eq.2.2.2.2.1]; omega)
    (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.2.1]; omega) (by rw [hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; omega)
    (by rw [hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold geqSize; omega)
    (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold Out at hGP ⊢; unfold geqSize; omega)
    (by rw [hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold Out geqSize; left; omega)
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at s13'
  rw [hσ_eq.2.2.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1] at s13'
  have s13 := runs_shiftStmt_self (d := 12) s13' ρ11 (fun _ => rfl)
  have s14' := emitGeqLin_spec (m := m) (w := w) 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
    0 0 0 0 4 1 σ pos hσz14
    (by rw [hσ_eq.2.2.2.2.1]; omega)
    (by rw [hσ_eq.2.1, hσ_eq.2.2.2.2.1]; omega) (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.2.1]; omega)
    (by rw [hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold geqSize; omega)
    (by rw [hσ_eq.2.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold Out at hKP ⊢; unfold geqSize; omega)
    (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold Out at hGP ⊢; unfold geqSize; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s14'
  rw [hσ_eq.2.1, hσ_eq.2.2.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1] at s14'
  have s14 := runs_shiftStmt_self (d := 12) s14' ρ11 (fun _ => rfl)
  have s15' := emitGeqLin_spec (m := m) (w := w) 2 0 4 5 (by decide) (by decide) (by decide) (by decide)
    0 0 0 0 7 2 σ pos hσz14
    (by rw [hσ_eq.2.2.2.2.1]; omega)
    (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.2.1]; omega) (by rw [hσ_eq.1, hσ_eq.2.2.2.2.1]; omega)
    (by rw [hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold geqSize; omega)
    (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold Out at hGP ⊢; unfold geqSize; omega)
    (by rw [hσ_eq.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold Out at hNP ⊢; unfold geqSize; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s15'
  rw [hσ_eq.2.2.1, hσ_eq.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1] at s15'
  have s15 := runs_shiftStmt_self (d := 12) s15' ρ11 (fun _ => rfl)
  have s16' := emitXLin_spec (m := m) (w := w) 5 4 (by decide) (by decide) 9 2 σ pos hσz14
    (by rw [hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; omega)
  rw [hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1] at s16'
  have s16 := runs_shiftStmt_self (d := 12) s16' ρ11 (fun _ => rfl)
  have s17' := emitDivAt_spec (m := m) (w := w) 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    σ pos hσz7 (by rw [hσ_eq.2.2.2.1, hσ_eq.2.2.2.2.1])
    (by rw [hσ_eq.1, hσ_eq.2.2.2.1]; exact hNm) (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.1]; exact hGm)
    (by rw [hσ_eq.2.2.2.2.2.2, hσ_eq.2.2.2.1]; omega)
    (by rw [hσ_eq.1, hσ_eq.2.2.2.1, hσ_eq.2.2.2.2.2.2]; unfold Out at hNP ⊢; omega)
    (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.1, hσ_eq.2.2.2.2.2.2]; unfold Out at hGP ⊢; omega)
  rw [hσ_eq.1, hσ_eq.2.2.1, hσ_eq.2.2.2.1, hσ_eq.2.2.2.2.2.2] at s17'
  have s17 := runs_shiftStmt_self (d := 12) s17' ρ11 (fun _ => rfl)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11
      (runs_seq s12 (runs_seq s13 (runs_seq s14 (runs_seq s15 (runs_seq s16 s17)))))))))))))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rP + 1)]) ++
      (encodeQuantumGates (compile m (geqG (ρ rGb) (ρ rP) (ρ rW + 1) (ρ rP + (ρ rW + 1)))) ++
       (encodeQuantumGates (compile m (geqG (ρ rKb) (ρ rGb) (ρ rW + 1) (ρ rP + 4 * (ρ rW + 1) + 1))) ++
        (encodeQuantumGates (compile m (geqG (ρ rGb) (ρ rNb) (ρ rW + 1) (ρ rP + 7 * (ρ rW + 1) + 2))) ++
         (encodeQuantumGates (compile m [AG.x (ρ rP + 9 * (ρ rW + 1) + 2)]) ++
          encodeQuantumGates (compile m (divG (ρ rNb) (ρ rGb) (ρ rW) (ρ rW + 1) (ρ rP + dcOffDiv (ρ rW)))))))) =
      encodeQuantumGates (compile m
        (loadG (ρ rP + dcOffTwo (ρ rW)) 2 (ρ rW + 1) ++
         geqG (ρ rGb) (ρ rP + dcOffTwo (ρ rW)) (ρ rW + 1) (ρ rP + dcOffG1 (ρ rW)) ++
         geqG (ρ rKb) (ρ rGb) (ρ rW + 1) (ρ rP + dcOffG2 (ρ rW)) ++
         geqG (ρ rGb) (ρ rNb) (ρ rW + 1) (ρ rP + dcOffG3 (ρ rW)) ++
         [AG.x (ρ rP + dcOffG3 (ρ rW) + 2 * (ρ rW + 1))] ++
         divG (ρ rNb) (ρ rGb) (ρ rW) (ρ rW + 1) (ρ rP + dcOffDiv (ρ rW)))) := by
    have hload : loadG (ρ rP + dcOffTwo (ρ rW)) 2 (ρ rW + 1) = [AG.x (ρ rP + 1)] := by
      unfold dcOffTwo; simp only [Nat.add_zero]; exact loadG_two (ρ rP) (ρ rW) hWpos
    rw [hload, ho1, ho2, ho3]
    have hx : ρ rP + (7 * (ρ rW + 1) + 2) + 2 * (ρ rW + 1) = ρ rP + 9 * (ρ rW + 1) + 2 := by omega
    rw [hx]; unfold dcOffTwo
    simp only [Nat.add_zero, encodeQuantumGates_compile_append, List.append_assoc, Nat.add_assoc]
  rw [hout] at hseq
  refine ⟨ρ11, hz11, h11_lo, h11_12, h11_13, h11_14, h11_15, h11_16, h11_17, h11_18, runs_mono ?_ hseq⟩
  rw [h1_lo rKb hKb, h2_lo rGb hGb, h3_lo rW hW, h4_lo rW1 hW1, h5_lo rP hP, h6_lo rP hP, h7_lo rW1 hW1, hW1eq]
  have hmul :
      (ρ rW + 1) * (2112 * m + 370) + (ρ rW + 1) * (2112 * m + 370) + (ρ rW + 1) * (2112 * m + 370) +
      (ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 470) + 3100 * m + 1800) ≤
      (ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 470) + 10000 * m + 3600) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hN_le : ρ rNb ≤ m := by omega
  have hK_le : ρ rKb ≤ m := by omega
  have hG_le : ρ rGb ≤ m := by omega
  have hW_le : ρ rW ≤ m := by omega
  have hW1_le : ρ rW + 1 ≤ m := by omega
  have hP_le : ρ rP ≤ m := by omega
  exact dcPreFwd_wrap_le hmul hN_le hK_le hG_le hW_le hP_le hW1_le


/-- Step A of `divCheckMidSetup`: compute `19 = pZ` from `16 = w+1, 18 = pDiv`. -/
private def divCheckMidSetupA : Stmt 37 :=
  .seq (addCopies 18 19 26 1)
  (.seq (addCopies 16 19 26 2)
  (.seq (addCopies 16 25 26 1)
        (shiftStmt 12 (addMulLinLoop 4 13 7 5 1))))

private theorem divCheckMidSetupA_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 19 ρ)
    (h16 : ρ 16 = ρ 15 + 1) (h18 : ρ 18 = ρ 17 + dcOffDiv (ρ 15))
    (hPm : ρ 17 + divCheckSize (ρ 15) ≤ m) :
    ∃ ρ4, (∀ i : Fin 38, i.val < 19 → ρ4 i = ρ i) ∧
      (∀ i : Fin 38, 20 ≤ i.val → ρ4 i = 0) ∧
      ρ4 19 = ρ 17 + dcOffZ (ρ 15) ∧
      Runs w divCheckMidSetupA ρ pos ρ4 pos ((ρ 15 + 1) * (100 * m + 70) + 70 * m + 50) [] := by
  have hdcs : divCheckSize (ρ 15) = dcOffDiv (ρ 15) + divSize (ρ 15) (ρ 15 + 1) + (ρ 15 + 1) + 8 := by
    unfold divCheckSize dcOffAnd dcOffFlags dcOffZ; omega
  have h15m : ρ 15 + 1 ≤ m := by omega
  have hdz := divSize_closed (ρ 15)
  have hoZ : dcOffZ (ρ 15) = dcOffDiv (ρ 15) + divSize (ρ 15) (ρ 15 + 1) := rfl
  have s1 := addCopies_spec (w := w) (18 : Fin 38) 19 26 (by decide) (by decide) (by decide) 1 ρ pos (hz 26 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 19 (ρ 19 + 1 * ρ 18) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) (16 : Fin 38) 19 26 (by decide) (by decide) (by decide) 2 ρ1 pos
    (by rw [hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 19 (ρ1 19 + 2 * ρ1 16) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) (16 : Fin 38) 25 26 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 25 (ρ2 25 + 1 * ρ2 16) := ⟨_, rfl⟩; rw [← hρ3] at s3
  let σ3 : Regs 25 := fun i => ρ3 (shiftReg 12 25 i)
  have hσ3_z : ZeroFrom 14 σ3 := fun i hi => by
    simp only [σ3, shiftReg]
    rw [hρ3, setR38_ne (by dsimp; omega), hρ2, setR38_ne (by dsimp; omega), hρ1, setR38_ne (by dsimp; omega)]
    exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have h1_16 : ρ1 16 = ρ 15 + 1 := by rw [hρ1, setR38_ne (by decide)]; exact h16
  have h2_16 : ρ2 16 = ρ 15 + 1 := by rw [hρ2, setR38_ne (by decide)]; exact h1_16
  have h3_16 : ρ3 16 = ρ 15 + 1 := by rw [hρ3, setR38_ne (by decide)]; exact h2_16
  have h3_25 : ρ3 25 = ρ 15 + 1 := by
    rw [hρ3, setR_same, h2_16, hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 25 (by decide)]; omega
  have h3_19 : ρ3 19 = ρ 17 + dcOffDiv (ρ 15) + 2 * (ρ 15 + 1) := by
    rw [hρ3, setR38_ne (by decide), hρ2, setR_same, h1_16, hρ1, setR_same, hz 19 (by decide), h18]; omega
  have hσ3_4 : σ3 4 = ρ 15 + 1 := h3_16
  have s4' := addMulLinLoop_spec (m := m) (w := w) 4 13 7 (by decide) (by decide) (by decide) (by decide)
    5 1 (ρ 15 + 1) (ρ 17 + dcOffDiv (ρ 15) + 2 * (ρ 15 + 1)) σ3 pos hσ3_z h3_25 h3_19 (by rw [hσ3_4]; exact h15m)
  rw [hσ3_4] at s4'
  have s4 := runs_shiftStmt (d := 12) s4' ρ3 (fun _ => rfl)
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = patchHi 12 25 ρ3
      (setR (setR σ3 7 (ρ 17 + dcOffDiv (ρ 15) + 2 * (ρ 15 + 1) + (ρ 15 + 1) * (5 * (ρ 15 + 1) + 1))) 13 0) := ⟨_, rfl⟩
  rw [← hρ4] at s4
  have h4_lo : ∀ i : Fin 38, i.val < 19 → ρ4 i = ρ i := fun i hi => by
    by_cases h12 : i.val < 12
    · rw [hρ4, patchHi_lo _ _ _ h12, hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
    · have : i = shiftReg 12 25 ⟨i.val - 12, by omega⟩ := by apply Fin.ext; dsimp [shiftReg]; omega
      rw [hρ4, this, patchHi_hi, setR_other _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
          setR_other _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      simp only [σ3]; rw [← this, hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
  have h4_19 : ρ4 19 = ρ 17 + dcOffZ (ρ 15) := by
    have : (19 : Fin 38) = shiftReg 12 25 7 := rfl
    rw [hρ4, this, patchHi_hi, setR_other _ _ (by decide), setR_same, hoZ, hdz, Nat.add_assoc, Nat.add_assoc]
  have h4_25 : ρ4 25 = 0 := by
    have : (25 : Fin 38) = shiftReg 12 25 13 := rfl
    rw [hρ4, this, patchHi_hi, setR_same]
  have hz4_20 : ∀ i : Fin 38, 20 ≤ i.val → ρ4 i = 0 := fun i hi => by
    by_cases h25 : i = 25
    · subst h25; exact h4_25
    · have : i = shiftReg 12 25 ⟨i.val - 12, by omega⟩ := by apply Fin.ext; dsimp [shiftReg]; omega
      rw [hρ4, this, patchHi_hi,
          setR_other _ _ (by intro h; apply h25; apply Fin.ext; show i.val = 25; have := congrArg Fin.val h; dsimp at this; omega),
          setR_other _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      simp only [σ3]; rw [← this, hρ3, setR38_ne (by intro h; apply h25; exact Fin.ext h),
        hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
      exact hz i (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.append_nil] at hseq
  refine ⟨ρ4, h4_lo, hz4_20, h4_19, runs_mono ?_ hseq⟩
  rw [h18, h1_16, h2_16]
  have hmul : (ρ 15 + 1) * (5 * (16 * m + 10) + 1 + 10) ≤ (ρ 15 + 1) * (100 * m + 70) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Step B1 of `divCheckMidSetup`: compute `20 = divR` and `21 = pFl` from `16 = w+1, 19 = pZ`. -/
private def divCheckMidSetupB1 : Stmt 37 :=
  .seq (addCopies 19 20 26 1)
  (.seq (RMEmitGcdFull.subCopies 16 20 26 1)
  (.seq (addCopies 19 21 26 1)
        (addCopies 16 21 26 1)))

private theorem divCheckMidSetupB1_spec {m : Nat} {w : List OutSym}
    (ρ4 : Regs 37) (pos : Nat) (hz4 : ∀ i : Fin 38, 20 ≤ i.val → ρ4 i = 0)
    (W p : Nat) (h16 : ρ4 16 = W + 1) (h19 : ρ4 19 = p + dcOffZ W)
    (hPm : p + divCheckSize W ≤ m) :
    ∃ ρ8, (∀ i : Fin 38, 22 ≤ i.val → ρ8 i = 0) ∧ (∀ i : Fin 38, i.val < 20 → ρ8 i = ρ4 i) ∧
      ρ8 20 = divR W (W + 1) (p + dcOffDiv W) ∧
      ρ8 21 = p + dcOffFlags W ∧
      Runs w divCheckMidSetupB1 ρ4 pos ρ8 pos (70 * m + 50) [] := by
  have hdcs : divCheckSize W = dcOffDiv W + divSize W (W + 1) + (W + 1) + 8 := by
    unfold divCheckSize dcOffAnd dcOffFlags dcOffZ; omega
  have hdivR := divR_add_eq W (p + dcOffDiv W)
  have hoZ : dcOffZ W = dcOffDiv W + divSize W (W + 1) := rfl
  have hoFl : dcOffFlags W = dcOffZ W + (W + 1) := rfl
  have s5 := addCopies_spec (w := w) (19 : Fin 38) 20 26 (by decide) (by decide) (by decide) 1 ρ4 pos (hz4 26 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 20 (ρ4 20 + 1 * ρ4 19) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := RMEmitGcdFull.subCopies_spec (w := w) (16 : Fin 38) 20 26 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR38_ne (by decide)]; exact hz4 26 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 20 (ρ5 20 - 1 * ρ5 16) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) (19 : Fin 38) 21 26 (by decide) (by decide) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide)]; exact hz4 26 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 21 (ρ6 21 + 1 * ρ6 19) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addCopies_spec (w := w) (16 : Fin 38) 21 26 (by decide) (by decide) (by decide) 1 ρ7 pos
    (by rw [hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide)]; exact hz4 26 (by decide))
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 21 (ρ7 21 + 1 * ρ7 16) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h8_lo : ∀ i : Fin 38, i.val < 20 → ρ8 i = ρ4 i := fun i hi => by
    rw [hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), hρ6, setR38_ne (by omega), hρ5, setR38_ne (by omega)]
  have hz8 : ∀ i : Fin 38, 22 ≤ i.val → ρ8 i = 0 := fun i hi => by
    rw [hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), hρ6, setR38_ne (by omega), hρ5, setR38_ne (by omega)]
    exact hz4 i (by omega)
  have h5_16 : ρ5 16 = W + 1 := by rw [hρ5, setR38_ne (by decide), h16]
  have h6_19 : ρ6 19 = p + dcOffZ W := by rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), h19]
  have h7_16 : ρ7 16 = W + 1 := by rw [hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide), h5_16]
  have h8_20 : ρ8 20 = divR W (W + 1) (p + dcOffDiv W) := by
    rw [hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR_same, h5_16, hρ5, setR_same, hz4 20 (by decide), h19, hoZ]
    omega
  have h8_21 : ρ8 21 = p + dcOffFlags W := by
    have h6_21 : ρ6 21 = 0 := by rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide)]; exact hz4 21 (by decide)
    rw [hρ8, setR_same, h7_16, hρ7, setR_same, h6_21, h6_19, hoFl]; omega
  have hseq := runs_seq s5 (runs_seq s6 (runs_seq s7 s8))
  simp only [List.append_nil] at hseq
  refine ⟨ρ8, hz8, h8_lo, h8_20, h8_21, runs_mono ?_ hseq⟩
  rw [h19, h5_16, h6_19, h7_16]
  omega

/-- Step B2 of `divCheckMidSetup`: compute `22 = pAnd`, `23 = pFl + 3`, `24 = out`. -/
private def divCheckMidSetupB2 (rOut : Fin 38) : Stmt 37 :=
  .seq (addCopies 21 22 26 1)
  (.seq (addIncs 22 4)
  (.seq (addCopies 21 23 26 1)
  (.seq (addIncs 23 3)
        (addCopies rOut 24 26 1))))

private theorem divCheckMidSetupB2_spec {m : Nat} {w : List OutSym} (rOut : Fin 38) (hOut : rOut.val < 12)
    (ρ8 : Regs 37) (pos : Nat) (hz8 : ∀ i : Fin 38, 22 ≤ i.val → ρ8 i = 0)
    (W p out : Nat) (h21 : ρ8 21 = p + dcOffFlags W) (hOutEq : ρ8 rOut = out)
    (hPm : p + divCheckSize W ≤ m) (hOm : out < m) :
    ∃ ρ13, ZeroFrom 26 ρ13 ∧ (∀ i : Fin 38, i.val < 22 → ρ13 i = ρ8 i) ∧
      ρ13 22 = p + dcOffAnd W ∧
      ρ13 23 = p + dcOffFlags W + 3 ∧
      ρ13 24 = out ∧ ρ13 25 = 0 ∧
      Runs w (divCheckMidSetupB2 rOut) ρ8 pos ρ13 pos (60 * m + 60) [] := by
  have hdcs : divCheckSize W = dcOffFlags W + 8 := by
    unfold divCheckSize dcOffAnd; omega
  have hoAnd : dcOffAnd W = dcOffFlags W + 4 := rfl
  have s9 := addCopies_spec (w := w) (21 : Fin 38) 22 26 (by decide) (by decide) (by decide) 1 ρ8 pos (hz8 26 (by decide))
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 22 (ρ8 22 + 1 * ρ8 21) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := addIncs_spec (w := w) (22 : Fin 38) 4 ρ9 pos
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 22 (ρ9 22 + 4) := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := addCopies_spec (w := w) (21 : Fin 38) 23 26 (by decide) (by decide) (by decide) 1 ρ10 pos
    (by rw [hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide)]; exact hz8 26 (by decide))
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 23 (ρ10 23 + 1 * ρ10 21) := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 := addIncs_spec (w := w) (23 : Fin 38) 3 ρ11 pos
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 23 (ρ11 23 + 3) := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := addCopies_spec (w := w) rOut 24 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ12 pos
    (by rw [hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide),
            hρ9, setR38_ne (by decide)]; exact hz8 26 (by decide))
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 24 (ρ12 24 + 1 * ρ12 rOut) := ⟨_, rfl⟩; rw [← hρ13] at s13
  have h13_lo : ∀ i : Fin 38, i.val < 22 → ρ13 i = ρ8 i := fun i hi => by
    rw [hρ13, setR38_ne (by omega), hρ12, setR38_ne (by omega), hρ11, setR38_ne (by omega),
        hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega)]
  have hz13 : ZeroFrom 26 ρ13 := fun i hi => by
    rw [hρ13, setR38_ne (by omega), hρ12, setR38_ne (by omega), hρ11, setR38_ne (by omega),
        hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega)]
    exact hz8 i (by omega)
  have h10_21 : ρ10 21 = p + dcOffFlags W := by rw [hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), h21]
  have h13_22 : ρ13 22 = p + dcOffAnd W := by
    rw [hρ13, setR38_ne (by decide), hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide),
        hρ10, setR_same, hρ9, setR_same, hz8 22 (by decide), h21, hoAnd]; omega
  have h13_23 : ρ13 23 = p + dcOffFlags W + 3 := by
    have h10_23 : ρ10 23 = 0 := by rw [hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide)]; exact hz8 23 (by decide)
    rw [hρ13, setR38_ne (by decide), hρ12, setR_same, hρ11, setR_same, h10_23, h10_21]; omega
  have h12_out : ρ12 rOut = out := by
    rw [hρ12, setR38_ne (by omega), hρ11, setR38_ne (by omega), hρ10, setR38_ne (by omega),
        hρ9, setR38_ne (by omega), hOutEq]
  have h13_24 : ρ13 24 = out := by
    have h12_24 : ρ12 24 = 0 := by
      rw [hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide),
          hρ9, setR38_ne (by decide)]; exact hz8 24 (by decide)
    rw [hρ13, setR_same, h12_24, h12_out]; omega
  have h13_25 : ρ13 25 = 0 := by
    rw [hρ13, setR38_ne (by decide), hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide),
        hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide)]; exact hz8 25 (by decide)
  have hseq := runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 s13)))
  simp only [List.append_nil] at hseq
  refine ⟨ρ13, hz13, h13_lo, h13_22, h13_23, h13_24, h13_25, runs_mono ?_ hseq⟩
  rw [h21, h10_21, h12_out]
  omega

/-- Step B of `divCheckMidSetup`: compute `20..24` from `16 = w+1, 19 = pZ, rOut`. -/
private def divCheckMidSetupB (rOut : Fin 38) : Stmt 37 :=
  .seq divCheckMidSetupB1 (divCheckMidSetupB2 rOut)

private theorem divCheckMidSetupB_spec {m : Nat} {w : List OutSym} (rOut : Fin 38) (hOut : rOut.val < 12)
    (ρ4 : Regs 37) (pos : Nat) (hz4 : ∀ i : Fin 38, 20 ≤ i.val → ρ4 i = 0)
    (W p out : Nat) (h16 : ρ4 16 = W + 1) (h19 : ρ4 19 = p + dcOffZ W) (hOutEq : ρ4 rOut = out)
    (hPm : p + divCheckSize W ≤ m) (hOm : out < m) :
    ∃ ρ13, ZeroFrom 26 ρ13 ∧ (∀ i : Fin 38, i.val < 20 → ρ13 i = ρ4 i) ∧
      ρ13 20 = divR W (W + 1) (p + dcOffDiv W) ∧
      ρ13 21 = p + dcOffFlags W ∧
      ρ13 22 = p + dcOffAnd W ∧
      ρ13 23 = p + dcOffFlags W + 3 ∧
      ρ13 24 = out ∧ ρ13 25 = 0 ∧
      Runs w (divCheckMidSetupB rOut) ρ4 pos ρ13 pos (130 * m + 110) [] := by
  obtain ⟨ρ8, hz8, h8_lo, h20, h21, s1⟩ := divCheckMidSetupB1_spec (m := m) (w := w) ρ4 pos hz4 W p h16 h19 hPm
  obtain ⟨ρ13, hz13, h13_lo, h22, h23, h24, h25, s2⟩ :=
    divCheckMidSetupB2_spec (m := m) (w := w) rOut hOut ρ8 pos hz8 W p out h21
      (by rw [h8_lo rOut (by omega), hOutEq]) hPm hOm
  have hseq := runs_seq s1 s2
  simp only [List.append_nil] at hseq
  refine ⟨ρ13, hz13, fun i hi => by rw [h13_lo i (by omega), h8_lo i hi],
    by rw [h13_lo 20 (by decide), h20], by rw [h13_lo 21 (by decide), h21],
    h22, h23, h24, h25, runs_mono (by omega) hseq⟩

private def divCheckMidSetup (rOut : Fin 38) : Stmt 37 :=
  .seq divCheckMidSetupA (divCheckMidSetupB rOut)

private theorem divCheckMidSetup_spec {m : Nat} {w : List OutSym} (rOut : Fin 38) (hOut : rOut.val < 12)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 19 ρ)
    (h16 : ρ 16 = ρ 15 + 1) (h18 : ρ 18 = ρ 17 + dcOffDiv (ρ 15))
    (hPm : ρ 17 + divCheckSize (ρ 15) ≤ m) (hOm : ρ rOut < m) :
    ∃ ρ', ZeroFrom 26 ρ' ∧ (∀ i : Fin 38, i.val < 19 → ρ' i = ρ i) ∧
      ρ' 19 = ρ 17 + dcOffZ (ρ 15) ∧
      ρ' 20 = divR (ρ 15) (ρ 15 + 1) (ρ 17 + dcOffDiv (ρ 15)) ∧
      ρ' 21 = ρ 17 + dcOffFlags (ρ 15) ∧
      ρ' 22 = ρ 17 + dcOffAnd (ρ 15) ∧
      ρ' 23 = ρ 17 + dcOffFlags (ρ 15) + 3 ∧
      ρ' 24 = ρ rOut ∧ ρ' 25 = 0 ∧
      Runs w (divCheckMidSetup rOut) ρ pos ρ' pos ((ρ 15 + 1) * (100 * m + 70) + 200 * m + 160) [] := by
  obtain ⟨ρ4, h4_lo, hz4, h4_19, sA⟩ := divCheckMidSetupA_spec (m := m) (w := w) ρ pos hz h16 h18 hPm
  obtain ⟨ρ13, hz13, h13_lo, h20, h21, h22, h23, h24, h25, sB⟩ :=
    divCheckMidSetupB_spec (m := m) (w := w) rOut hOut ρ4 pos hz4 (ρ 15) (ρ 17) (ρ rOut)
      ((h4_lo 16 (by decide)).trans h16) h4_19 (h4_lo rOut (by omega)) hPm hOm
  have hseq := runs_seq sA sB
  simp only [List.append_nil] at hseq
  exact ⟨ρ13, hz13, fun i hi => (h13_lo i (by omega)).trans (h4_lo i hi),
    (h13_lo 19 (by decide)).trans h4_19, h20, h21, h22, h23, h24, h25, runs_mono (by omega) hseq⟩

private def zeroRegs19_24 : Stmt 37 :=
  .seq (zeroReg 19) (.seq (zeroReg 20) (.seq (zeroReg 21) (.seq (zeroReg 22) (.seq (zeroReg 23) (zeroReg 24)))))

private theorem zeroRegs19_24_spec {m : Nat} {w : List OutSym} (ρ ρ' : Regs 37) (pos : Nat)
    (hz : ZeroFrom 19 ρ) (hz' : ZeroFrom 26 ρ') (hlo' : ∀ i : Fin 38, i.val < 19 → ρ' i = ρ i)
    (h25 : ρ' 25 = 0)
    (h19 : ρ' 19 ≤ m) (h20 : ρ' 20 ≤ m) (h21 : ρ' 21 ≤ m)
    (h22 : ρ' 22 ≤ m) (h23 : ρ' 23 ≤ m) (h24 : ρ' 24 ≤ m) :
    Runs w zeroRegs19_24 ρ' pos ρ pos (36 * m + 12) [] := by
  have z19 := zeroReg_spec (w := w) (19 : Fin 38) (ρ' 19) ρ' pos rfl
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ' 19 0 := ⟨_, rfl⟩; rw [← hr1] at z19
  have z20 := zeroReg_spec (w := w) (20 : Fin 38) (ρ' 20) r1 pos (by rw [hr1, setR38_ne (by decide)])
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 20 0 := ⟨_, rfl⟩; rw [← hr2] at z20
  have z21 := zeroReg_spec (w := w) (21 : Fin 38) (ρ' 21) r2 pos (by rw [hr2, setR38_ne (by decide), hr1, setR38_ne (by decide)])
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 21 0 := ⟨_, rfl⟩; rw [← hr3] at z21
  have z22 := zeroReg_spec (w := w) (22 : Fin 38) (ρ' 22) r3 pos (by rw [hr3, setR38_ne (by decide), hr2, setR38_ne (by decide), hr1, setR38_ne (by decide)])
  obtain ⟨r4, hr4⟩ : ∃ x, x = setR r3 22 0 := ⟨_, rfl⟩; rw [← hr4] at z22
  have z23 := zeroReg_spec (w := w) (23 : Fin 38) (ρ' 23) r4 pos (by rw [hr4, setR38_ne (by decide), hr3, setR38_ne (by decide), hr2, setR38_ne (by decide), hr1, setR38_ne (by decide)])
  obtain ⟨r5, hr5⟩ : ∃ x, x = setR r4 23 0 := ⟨_, rfl⟩; rw [← hr5] at z23
  have z24 := zeroReg_spec (w := w) (24 : Fin 38) (ρ' 24) r5 pos (by rw [hr5, setR38_ne (by decide), hr4, setR38_ne (by decide), hr3, setR38_ne (by decide), hr2, setR38_ne (by decide), hr1, setR38_ne (by decide)])
  have hfin : setR r5 24 0 = ρ := by
    funext j
    by_cases hj : j.val < 19
    · rw [setR38_ne (by omega), hr5, setR38_ne (by omega), hr4, setR38_ne (by omega),
          hr3, setR38_ne (by omega), hr2, setR38_ne (by omega), hr1, setR38_ne (by omega)]
      exact hlo' j hj
    · rw [hz j (by omega)]
      by_cases h24j : j = 24; · subst h24j; simp [setR_same]
      rw [setR_other _ _ h24j, hr5]
      by_cases h23j : j = 23; · subst h23j; simp [setR_same]
      rw [setR_other _ _ h23j, hr4]
      by_cases h22j : j = 22; · subst h22j; simp [setR_same]
      rw [setR_other _ _ h22j, hr3]
      by_cases h21j : j = 21; · subst h21j; simp [setR_same]
      rw [setR_other _ _ h21j, hr2]
      by_cases h20j : j = 20; · subst h20j; simp [setR_same]
      rw [setR_other _ _ h20j, hr1]
      by_cases h19j : j = 19; · subst h19j; simp [setR_same]
      rw [setR_other _ _ h19j]
      by_cases h25j : j = 25; · subst h25j; exact h25
      exact hz' j (by
        have : j.val ≠ 19 ∧ j.val ≠ 20 ∧ j.val ≠ 21 ∧ j.val ≠ 22 ∧ j.val ≠ 23 ∧ j.val ≠ 24 ∧ j.val ≠ 25 :=
          ⟨fun h => h19j (Fin.ext h), fun h => h20j (Fin.ext h), fun h => h21j (Fin.ext h),
           fun h => h22j (Fin.ext h), fun h => h23j (Fin.ext h), fun h => h24j (Fin.ext h),
           fun h => h25j (Fin.ext h)⟩
        omega)
  rw [hfin] at z24
  have hseq := runs_seq z19 (runs_seq z20 (runs_seq z21 (runs_seq z22 (runs_seq z23 z24))))
  simp only [List.append_nil] at hseq
  exact runs_mono (by omega) hseq

private def emitDcFlags3Fwd : Stmt 37 :=
  .seq (shiftStmt 12 (emitCXLin 5 9 4 3 0 0 0))
  (.seq (shiftStmt 12 (emitCXLin 5 9 4 6 1 0 1))
        (shiftStmt 12 (emitCXLin 5 9 4 9 2 0 2)))

private def emitDcFlags3Rev : Stmt 37 :=
  .seq (shiftStmt 12 (emitCXLin 5 9 4 9 2 0 2))
  (.seq (shiftStmt 12 (emitCXLin 5 9 4 6 1 0 1))
        (shiftStmt 12 (emitCXLin 5 9 4 3 0 0 0)))

private def emitDcAnd4Fwd : Stmt 37 :=
  .seq (shiftStmt 12 (emitCXOff 9 10 0 0))
  (.seq (shiftStmt 12 (emitCCXOff 10 9 10 0 1 1))
  (.seq (shiftStmt 12 (emitCCXOff 10 9 10 1 2 2))
        (shiftStmt 12 (emitCCXOff 10 9 10 2 3 3))))

private def emitDcAnd4Rev : Stmt 37 :=
  .seq (shiftStmt 12 (emitCCXOff 10 9 10 2 3 3))
  (.seq (shiftStmt 12 (emitCCXOff 10 9 10 1 2 2))
  (.seq (shiftStmt 12 (emitCCXOff 10 9 10 0 1 1))
        (shiftStmt 12 (emitCXOff 9 10 0 0))))

private theorem emitDcFlags3Fwd_spec {m : Nat} {w : List OutSym}
    (ρ' : Regs 37) (pos : Nat) (hz' : ZeroFrom 26 ρ')
    (W p : Nat) (h16 : ρ' 16 = W + 1) (h17 : ρ' 17 = p) (h21 : ρ' 21 = p + dcOffFlags W)
    (hPm : p + divCheckSize W ≤ m) :
    Runs w emitDcFlags3Fwd ρ' pos ρ' pos (1200 * m + 450)
      (encodeQuantumGates (compile m
        [AG.cx (p + dcOffG1 W + 2 * (W + 1)) (p + dcOffFlags W + 0),
         AG.cx (p + dcOffG2 W + 2 * (W + 1)) (p + dcOffFlags W + 1),
         AG.cx (p + dcOffG3 W + 2 * (W + 1)) (p + dcOffFlags W + 2)])) := by
  have ho1 : dcOffG1 W = W + 1 := rfl
  have ho2 : dcOffG2 W = 4 * (W + 1) + 1 := by unfold dcOffG2 dcOffG1 geqSize; omega
  have ho3 : dcOffG3 W = 7 * (W + 1) + 2 := by unfold dcOffG3 dcOffG2 dcOffG1 geqSize; omega
  have hoDiv : dcOffDiv W = 10 * (W + 1) + 3 := by unfold dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize; omega
  have hoFl : dcOffFlags W = dcOffDiv W + divSize W (W + 1) + (W + 1) := rfl
  have hdcs : divCheckSize W = dcOffFlags W + 8 := by unfold divCheckSize dcOffAnd; omega
  let σ : Regs 25 := fun i => ρ' (shiftReg 12 25 i)
  have hσz : ZeroFrom 14 σ := fun i hi => hz' ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ4 : σ 4 = W + 1 := h16; have hσ5 : σ 5 = p := h17; have hσ9 : σ 9 = p + dcOffFlags W := h21
  have s1' := emitCXLin_spec (m := m) (w := w) 5 9 4 (by decide) (by decide) (by decide) 3 0 0 0 σ pos hσz
    (by rw [hσ5, hσ4]; omega) (by rw [hσ9, hσ4]; omega) (by rw [hσ5, hσ9, hσ4]; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s1'; rw [hσ5, hσ9, hσ4] at s1'
  have s1 := runs_shiftStmt_self (d := 12) s1' ρ' (fun _ => rfl)
  have s2' := emitCXLin_spec (m := m) (w := w) 5 9 4 (by decide) (by decide) (by decide) 6 1 0 1 σ pos hσz
    (by rw [hσ5, hσ4]; omega) (by rw [hσ9, hσ4]; omega) (by rw [hσ5, hσ9, hσ4]; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s2'; rw [hσ5, hσ9, hσ4] at s2'
  have s2 := runs_shiftStmt_self (d := 12) s2' ρ' (fun _ => rfl)
  have s3' := emitCXLin_spec (m := m) (w := w) 5 9 4 (by decide) (by decide) (by decide) 9 2 0 2 σ pos hσz
    (by rw [hσ5, hσ4]; omega) (by rw [hσ9, hσ4]; omega) (by rw [hσ5, hσ9, hσ4]; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s3'; rw [hσ5, hσ9, hσ4] at s3'
  have s3 := runs_shiftStmt_self (d := 12) s3' ρ' (fun _ => rfl)
  have hseq := runs_seq s1 (runs_seq s2 s3)
  have h1 : p + dcOffG1 W + 2 * (W + 1) = p + 3 * (W + 1) := by rw [ho1]; omega
  have h2 : p + dcOffG2 W + 2 * (W + 1) = p + 6 * (W + 1) + 1 := by rw [ho2]; omega
  have h3 : p + dcOffG3 W + 2 * (W + 1) = p + 9 * (W + 1) + 2 := by rw [ho3]; omega
  have hout :
      encodeQuantumGates (compile m [AG.cx (p + 3 * (W + 1)) (p + dcOffFlags W)]) ++
      (encodeQuantumGates (compile m [AG.cx (p + 6 * (W + 1) + 1) (p + dcOffFlags W + 1)]) ++
       encodeQuantumGates (compile m [AG.cx (p + 9 * (W + 1) + 2) (p + dcOffFlags W + 2)])) =
      encodeQuantumGates (compile m
        [AG.cx (p + dcOffG1 W + 2 * (W + 1)) (p + dcOffFlags W + 0),
         AG.cx (p + dcOffG2 W + 2 * (W + 1)) (p + dcOffFlags W + 1),
         AG.cx (p + dcOffG3 W + 2 * (W + 1)) (p + dcOffFlags W + 2)]) := by
    rw [h1, h2, h3]
    change encodeQuantumGates (compile m [AG.cx (p + 3 * (W + 1)) (p + dcOffFlags W)]) ++
      (encodeQuantumGates (compile m [AG.cx (p + 6 * (W + 1) + 1) (p + dcOffFlags W + 1)]) ++
       encodeQuantumGates (compile m [AG.cx (p + 9 * (W + 1) + 2) (p + dcOffFlags W + 2)])) =
      encodeQuantumGates (compile m ([AG.cx (p + 3 * (W + 1)) (p + dcOffFlags W)] ++
        ([AG.cx (p + 6 * (W + 1) + 1) (p + dcOffFlags W + 1)] ++
         [AG.cx (p + 9 * (W + 1) + 2) (p + dcOffFlags W + 2)])))
    simp only [encodeQuantumGates_compile_append]
  rw [hout] at hseq; exact runs_mono (by omega) hseq

private theorem emitDcFlags3Rev_spec {m : Nat} {w : List OutSym}
    (ρ' : Regs 37) (pos : Nat) (hz' : ZeroFrom 26 ρ')
    (W p : Nat) (h16 : ρ' 16 = W + 1) (h17 : ρ' 17 = p) (h21 : ρ' 21 = p + dcOffFlags W)
    (hPm : p + divCheckSize W ≤ m) :
    Runs w emitDcFlags3Rev ρ' pos ρ' pos (1200 * m + 450)
      (encodeQuantumGates (compile m
        [AG.cx (p + dcOffG1 W + 2 * (W + 1)) (p + dcOffFlags W + 0),
         AG.cx (p + dcOffG2 W + 2 * (W + 1)) (p + dcOffFlags W + 1),
         AG.cx (p + dcOffG3 W + 2 * (W + 1)) (p + dcOffFlags W + 2)].reverse)) := by
  have ho1 : dcOffG1 W = W + 1 := rfl
  have ho2 : dcOffG2 W = 4 * (W + 1) + 1 := by unfold dcOffG2 dcOffG1 geqSize; omega
  have ho3 : dcOffG3 W = 7 * (W + 1) + 2 := by unfold dcOffG3 dcOffG2 dcOffG1 geqSize; omega
  have hoDiv : dcOffDiv W = 10 * (W + 1) + 3 := by unfold dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize; omega
  have hoFl : dcOffFlags W = dcOffDiv W + divSize W (W + 1) + (W + 1) := rfl
  have hdcs : divCheckSize W = dcOffFlags W + 8 := by unfold divCheckSize dcOffAnd; omega
  let σ : Regs 25 := fun i => ρ' (shiftReg 12 25 i)
  have hσz : ZeroFrom 14 σ := fun i hi => hz' ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ4 : σ 4 = W + 1 := h16; have hσ5 : σ 5 = p := h17; have hσ9 : σ 9 = p + dcOffFlags W := h21
  have s3' := emitCXLin_spec (m := m) (w := w) 5 9 4 (by decide) (by decide) (by decide) 9 2 0 2 σ pos hσz
    (by rw [hσ5, hσ4]; omega) (by rw [hσ9, hσ4]; omega) (by rw [hσ5, hσ9, hσ4]; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s3'; rw [hσ5, hσ9, hσ4] at s3'
  have s3 := runs_shiftStmt_self (d := 12) s3' ρ' (fun _ => rfl)
  have s2' := emitCXLin_spec (m := m) (w := w) 5 9 4 (by decide) (by decide) (by decide) 6 1 0 1 σ pos hσz
    (by rw [hσ5, hσ4]; omega) (by rw [hσ9, hσ4]; omega) (by rw [hσ5, hσ9, hσ4]; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s2'; rw [hσ5, hσ9, hσ4] at s2'
  have s2 := runs_shiftStmt_self (d := 12) s2' ρ' (fun _ => rfl)
  have s1' := emitCXLin_spec (m := m) (w := w) 5 9 4 (by decide) (by decide) (by decide) 3 0 0 0 σ pos hσz
    (by rw [hσ5, hσ4]; omega) (by rw [hσ9, hσ4]; omega) (by rw [hσ5, hσ9, hσ4]; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s1'; rw [hσ5, hσ9, hσ4] at s1'
  have s1 := runs_shiftStmt_self (d := 12) s1' ρ' (fun _ => rfl)
  have hseq := runs_seq s3 (runs_seq s2 s1)
  have h1 : p + dcOffG1 W + 2 * (W + 1) = p + 3 * (W + 1) := by rw [ho1]; omega
  have h2 : p + dcOffG2 W + 2 * (W + 1) = p + 6 * (W + 1) + 1 := by rw [ho2]; omega
  have h3 : p + dcOffG3 W + 2 * (W + 1) = p + 9 * (W + 1) + 2 := by rw [ho3]; omega
  have hout :
      encodeQuantumGates (compile m [AG.cx (p + 9 * (W + 1) + 2) (p + dcOffFlags W + 2)]) ++
      (encodeQuantumGates (compile m [AG.cx (p + 6 * (W + 1) + 1) (p + dcOffFlags W + 1)]) ++
       encodeQuantumGates (compile m [AG.cx (p + 3 * (W + 1)) (p + dcOffFlags W)])) =
      encodeQuantumGates (compile m
        [AG.cx (p + dcOffG1 W + 2 * (W + 1)) (p + dcOffFlags W + 0),
         AG.cx (p + dcOffG2 W + 2 * (W + 1)) (p + dcOffFlags W + 1),
         AG.cx (p + dcOffG3 W + 2 * (W + 1)) (p + dcOffFlags W + 2)].reverse) := by
    rw [h1, h2, h3]
    change encodeQuantumGates (compile m [AG.cx (p + 9 * (W + 1) + 2) (p + dcOffFlags W + 2)]) ++
      (encodeQuantumGates (compile m [AG.cx (p + 6 * (W + 1) + 1) (p + dcOffFlags W + 1)]) ++
       encodeQuantumGates (compile m [AG.cx (p + 3 * (W + 1)) (p + dcOffFlags W)])) =
      encodeQuantumGates (compile m ([AG.cx (p + 9 * (W + 1) + 2) (p + dcOffFlags W + 2)] ++
        ([AG.cx (p + 6 * (W + 1) + 1) (p + dcOffFlags W + 1)] ++
         [AG.cx (p + 3 * (W + 1)) (p + dcOffFlags W)])))
    simp only [encodeQuantumGates_compile_append]
  rw [hout] at hseq; exact runs_mono (by omega) hseq

private theorem emitDcAnd4Fwd_spec {m : Nat} {w : List OutSym}
    (ρ' : Regs 37) (pos : Nat) (hz' : ZeroFrom 26 ρ')
    (pFl pAnd : Nat) (h21 : ρ' 21 = pFl) (h22 : ρ' 22 = pAnd)
    (hFlAnd : pFl + 4 = pAnd) (hAndM : pAnd + 4 ≤ m) :
    Runs w emitDcAnd4Fwd ρ' pos ρ' pos (1500 * m + 350)
      (encodeQuantumGates (compile m (andChainAux pFl pAnd 4))) := by
  let σ : Regs 25 := fun i => ρ' (shiftReg 12 25 i)
  have hσz : ZeroFrom 14 σ := fun i hi => hz' ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ9 : σ 9 = pFl := h21; have hσ10 : σ 10 = pAnd := h22
  have s5' := emitCXOff_spec (m := m) (w := w) 9 10 (by decide) (by decide) 0 0 σ pos hσz
    (by rw [hσ9]; omega) (by rw [hσ10]; omega) (by rw [hσ9, hσ10]; omega)
  simp only [Nat.add_zero] at s5'; rw [hσ9, hσ10] at s5'
  have s5 := runs_shiftStmt_self (d := 12) s5' ρ' (fun _ => rfl)
  have s6' := emitCCXOff_spec (m := m) (w := w) 10 9 10 (by decide) (by decide) (by decide) 0 1 1 σ pos hσz
    (by rw [hσ10]; omega) (by rw [hσ9]; omega) (by rw [hσ10]; omega) (by rw [hσ10]; omega) (by rw [hσ9, hσ10]; omega)
  simp only [Nat.add_zero] at s6'; rw [hσ9, hσ10] at s6'
  have s6 := runs_shiftStmt_self (d := 12) s6' ρ' (fun _ => rfl)
  have s7' := emitCCXOff_spec (m := m) (w := w) 10 9 10 (by decide) (by decide) (by decide) 1 2 2 σ pos hσz
    (by rw [hσ10]; omega) (by rw [hσ9]; omega) (by rw [hσ10]; omega) (by rw [hσ10]; omega) (by rw [hσ9, hσ10]; omega)
  rw [hσ9, hσ10] at s7'
  have s7 := runs_shiftStmt_self (d := 12) s7' ρ' (fun _ => rfl)
  have s8' := emitCCXOff_spec (m := m) (w := w) 10 9 10 (by decide) (by decide) (by decide) 2 3 3 σ pos hσz
    (by rw [hσ10]; omega) (by rw [hσ9]; omega) (by rw [hσ10]; omega) (by rw [hσ10]; omega) (by rw [hσ9, hσ10]; omega)
  rw [hσ9, hσ10] at s8'
  have s8 := runs_shiftStmt_self (d := 12) s8' ρ' (fun _ => rfl)
  have hseq := runs_seq s5 (runs_seq s6 (runs_seq s7 s8))
  have hand : andChainAux pFl pAnd 4 =
      [AG.cx pFl pAnd] ++ ([AG.ccx pAnd (pFl + 1) (pAnd + 1)] ++
      ([AG.ccx (pAnd + 1) (pFl + 2) (pAnd + 2)] ++ [AG.ccx (pAnd + 2) (pFl + 3) (pAnd + 3)])) := rfl
  rw [hand]; simp only [encodeQuantumGates_compile_append]
  exact runs_mono (by omega) hseq

private theorem emitDcAnd4Rev_spec {m : Nat} {w : List OutSym}
    (ρ' : Regs 37) (pos : Nat) (hz' : ZeroFrom 26 ρ')
    (pFl pAnd : Nat) (h21 : ρ' 21 = pFl) (h22 : ρ' 22 = pAnd)
    (hFlAnd : pFl + 4 = pAnd) (hAndM : pAnd + 4 ≤ m) :
    Runs w emitDcAnd4Rev ρ' pos ρ' pos (1500 * m + 350)
      (encodeQuantumGates (compile m (andChainAux pFl pAnd 4).reverse)) := by
  let σ : Regs 25 := fun i => ρ' (shiftReg 12 25 i)
  have hσz : ZeroFrom 14 σ := fun i hi => hz' ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ9 : σ 9 = pFl := h21; have hσ10 : σ 10 = pAnd := h22
  have s8' := emitCCXOff_spec (m := m) (w := w) 10 9 10 (by decide) (by decide) (by decide) 2 3 3 σ pos hσz
    (by rw [hσ10]; omega) (by rw [hσ9]; omega) (by rw [hσ10]; omega) (by rw [hσ10]; omega) (by rw [hσ9, hσ10]; omega)
  rw [hσ9, hσ10] at s8'
  have s8 := runs_shiftStmt_self (d := 12) s8' ρ' (fun _ => rfl)
  have s7' := emitCCXOff_spec (m := m) (w := w) 10 9 10 (by decide) (by decide) (by decide) 1 2 2 σ pos hσz
    (by rw [hσ10]; omega) (by rw [hσ9]; omega) (by rw [hσ10]; omega) (by rw [hσ10]; omega) (by rw [hσ9, hσ10]; omega)
  rw [hσ9, hσ10] at s7'
  have s7 := runs_shiftStmt_self (d := 12) s7' ρ' (fun _ => rfl)
  have s6' := emitCCXOff_spec (m := m) (w := w) 10 9 10 (by decide) (by decide) (by decide) 0 1 1 σ pos hσz
    (by rw [hσ10]; omega) (by rw [hσ9]; omega) (by rw [hσ10]; omega) (by rw [hσ10]; omega) (by rw [hσ9, hσ10]; omega)
  simp only [Nat.add_zero] at s6'; rw [hσ9, hσ10] at s6'
  have s6 := runs_shiftStmt_self (d := 12) s6' ρ' (fun _ => rfl)
  have s5' := emitCXOff_spec (m := m) (w := w) 9 10 (by decide) (by decide) 0 0 σ pos hσz
    (by rw [hσ9]; omega) (by rw [hσ10]; omega) (by rw [hσ9, hσ10]; omega)
  simp only [Nat.add_zero] at s5'; rw [hσ9, hσ10] at s5'
  have s5 := runs_shiftStmt_self (d := 12) s5' ρ' (fun _ => rfl)
  have hseq := runs_seq s8 (runs_seq s7 (runs_seq s6 s5))
  have hand : (andChainAux pFl pAnd 4).reverse =
      [AG.ccx (pAnd + 2) (pFl + 3) (pAnd + 3)] ++ ([AG.ccx (pAnd + 1) (pFl + 2) (pAnd + 2)] ++
      ([AG.ccx pAnd (pFl + 1) (pAnd + 1)] ++ [AG.cx pFl pAnd])) := rfl
  rw [hand]; simp only [encodeQuantumGates_compile_append]
  exact runs_mono (by omega) hseq

private def emitDivCheckMidTailFwd : Stmt 37 :=
  .seq emitDcFlags3Fwd (.seq (shiftStmt 12 (emitIsZeroAt 8 11 4 7)) emitDcAnd4Fwd)

private def emitDivCheckMidTailRev : Stmt 37 :=
  .seq emitDcAnd4Rev (.seq (shiftStmt 12 (emitIsZeroRevAt 8 11 4 7)) emitDcFlags3Rev)

private theorem emitDivCheckMidTailFwd_spec {m : Nat} {w : List OutSym}
    (ρ' : Regs 37) (pos : Nat) (hz' : ZeroFrom 26 ρ')
    (W p : Nat) (h16 : ρ' 16 = W + 1) (h17 : ρ' 17 = p)
    (h19 : ρ' 19 = p + dcOffZ W) (h20 : ρ' 20 = divR W (W + 1) (p + dcOffDiv W))
    (h21 : ρ' 21 = p + dcOffFlags W) (h22 : ρ' 22 = p + dcOffAnd W)
    (h23 : ρ' 23 = p + dcOffFlags W + 3) (hPm : p + divCheckSize W ≤ m) :
    Runs w emitDivCheckMidTailFwd ρ' pos ρ' pos ((W + 1) * (768 * m + 120) + 4500 * m + 1500)
      (encodeQuantumGates (compile m
        ([AG.cx (p + dcOffG1 W + 2 * (W + 1)) (p + dcOffFlags W + 0),
          AG.cx (p + dcOffG2 W + 2 * (W + 1)) (p + dcOffFlags W + 1),
          AG.cx (p + dcOffG3 W + 2 * (W + 1)) (p + dcOffFlags W + 2)] ++
         isZeroG (divR W (W + 1) (p + dcOffDiv W)) (p + dcOffFlags W + 3) (W + 1) (p + dcOffZ W) ++
         andChainAux (p + dcOffFlags W) (p + dcOffAnd W) 4))) := by
  have hoZ : dcOffZ W = dcOffDiv W + divSize W (W + 1) := rfl
  have hoFl : dcOffFlags W = dcOffZ W + (W + 1) := rfl
  have hoAnd : dcOffAnd W = dcOffFlags W + 4 := rfl
  have hdcs : divCheckSize W = dcOffAnd W + 4 := rfl
  have hdivR := divR_add_eq W (p + dcOffDiv W)
  have sF := emitDcFlags3Fwd_spec (m := m) (w := w) ρ' pos hz' W p h16 h17 h21 hPm
  let σ : Regs 25 := fun i => ρ' (shiftReg 12 25 i)
  have hσz : ZeroFrom 14 σ := fun i hi => hz' ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ4 : σ 4 = W + 1 := h16; have hσ7 : σ 7 = p + dcOffZ W := h19
  have hσ8 : σ 8 = divR W (W + 1) (p + dcOffDiv W) := h20; have hσ11 : σ 11 = p + dcOffFlags W + 3 := h23
  have sZ' := emitIsZeroAt_spec (m := m) (w := w) 8 11 4 7 (by decide) (by decide) (by decide) (by decide)
    σ pos hσz (by rw [hσ4]; omega) (by rw [hσ8, hσ4]; omega) (by rw [hσ7, hσ4]; omega) (by rw [hσ11]; omega)
    (by rw [hσ8, hσ4, hσ7]; left; omega) (by rw [hσ7, hσ4, hσ11]; omega)
  rw [hσ8, hσ11, hσ4, hσ7] at sZ'
  have sZ := runs_shiftStmt_self (d := 12) sZ' ρ' (fun _ => rfl)
  have sA := emitDcAnd4Fwd_spec (m := m) (w := w) ρ' pos hz' (p + dcOffFlags W) (p + dcOffAnd W) h21 h22 (by omega) (by omega)
  have hseq := runs_seq sF (runs_seq sZ sA)
  simp only [encodeQuantumGates_compile_append, List.append_assoc]
  exact runs_mono (by omega) hseq

private theorem emitDivCheckMidTailRev_spec {m : Nat} {w : List OutSym}
    (ρ' : Regs 37) (pos : Nat) (hz' : ZeroFrom 26 ρ')
    (W p : Nat) (h16 : ρ' 16 = W + 1) (h17 : ρ' 17 = p)
    (h19 : ρ' 19 = p + dcOffZ W) (h20 : ρ' 20 = divR W (W + 1) (p + dcOffDiv W))
    (h21 : ρ' 21 = p + dcOffFlags W) (h22 : ρ' 22 = p + dcOffAnd W)
    (h23 : ρ' 23 = p + dcOffFlags W + 3) (hPm : p + divCheckSize W ≤ m) :
    Runs w emitDivCheckMidTailRev ρ' pos ρ' pos ((W + 1) * (768 * m + 150) + 4500 * m + 1550)
      (encodeQuantumGates (compile m
        ([AG.cx (p + dcOffG1 W + 2 * (W + 1)) (p + dcOffFlags W + 0),
          AG.cx (p + dcOffG2 W + 2 * (W + 1)) (p + dcOffFlags W + 1),
          AG.cx (p + dcOffG3 W + 2 * (W + 1)) (p + dcOffFlags W + 2)] ++
         isZeroG (divR W (W + 1) (p + dcOffDiv W)) (p + dcOffFlags W + 3) (W + 1) (p + dcOffZ W) ++
         andChainAux (p + dcOffFlags W) (p + dcOffAnd W) 4).reverse)) := by
  have hoZ : dcOffZ W = dcOffDiv W + divSize W (W + 1) := rfl
  have hoFl : dcOffFlags W = dcOffZ W + (W + 1) := rfl
  have hoAnd : dcOffAnd W = dcOffFlags W + 4 := rfl
  have hdcs : divCheckSize W = dcOffAnd W + 4 := rfl
  have hdivR := divR_add_eq W (p + dcOffDiv W)
  have sA := emitDcAnd4Rev_spec (m := m) (w := w) ρ' pos hz' (p + dcOffFlags W) (p + dcOffAnd W) h21 h22 (by omega) (by omega)
  let σ : Regs 25 := fun i => ρ' (shiftReg 12 25 i)
  have hσz : ZeroFrom 14 σ := fun i hi => hz' ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ4 : σ 4 = W + 1 := h16; have hσ7 : σ 7 = p + dcOffZ W := h19
  have hσ8 : σ 8 = divR W (W + 1) (p + dcOffDiv W) := h20; have hσ11 : σ 11 = p + dcOffFlags W + 3 := h23
  have sZ' := emitIsZeroRevAt_spec (m := m) (w := w) 8 11 4 7 (by decide) (by decide) (by decide) (by decide)
    σ pos hσz (by rw [hσ4]; omega) (by rw [hσ8, hσ4]; omega) (by rw [hσ7, hσ4]; omega) (by rw [hσ11]; omega)
    (by rw [hσ8, hσ4, hσ7]; left; omega) (by rw [hσ7, hσ4, hσ11]; omega)
  rw [hσ8, hσ11, hσ4, hσ7] at sZ'
  have sZ := runs_shiftStmt_self (d := 12) sZ' ρ' (fun _ => rfl)
  have sF := emitDcFlags3Rev_spec (m := m) (w := w) ρ' pos hz' W p h16 h17 h21 hPm
  have hseq := runs_seq sA (runs_seq sZ sF)
  simp only [List.reverse_append, encodeQuantumGates_compile_append, List.append_assoc]
  exact runs_mono (by omega) hseq

private def emitDivCheckMid (rOut : Fin 38) : Stmt 37 :=
  .seq (divCheckMidSetup rOut)
  (.seq emitDivCheckMidTailFwd
  (.seq (shiftStmt 12 (emitCXOff 10 12 3 0))
  (.seq emitDivCheckMidTailRev
        zeroRegs19_24)))

private theorem emitDivCheckMid_spec {m : Nat} {w : List OutSym} (rOut : Fin 38) (hOut : rOut.val < 12)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 19 ρ)
    (h16 : ρ 16 = ρ 15 + 1) (h18 : ρ 18 = ρ 17 + dcOffDiv (ρ 15))
    (hPm : ρ 17 + divCheckSize (ρ 15) ≤ m) (hOm : ρ rOut < m)
    (hOP : ρ rOut < ρ 17 ∨ ρ 17 + divCheckSize (ρ 15) ≤ ρ rOut) :
    let W := ρ 15; let p := ρ 17
    let pG1 := p + dcOffG1 W; let pG2 := p + dcOffG2 W; let pG3 := p + dcOffG3 W
    let pDiv := p + dcOffDiv W; let pZ := p + dcOffZ W; let pFl := p + dcOffFlags W; let pAnd := p + dcOffAnd W
    let tail := [AG.cx (pG1 + 2 * (W + 1)) (pFl + 0), AG.cx (pG2 + 2 * (W + 1)) (pFl + 1),
                 AG.cx (pG3 + 2 * (W + 1)) (pFl + 2)] ++
                isZeroG (divR W (W + 1) pDiv) (pFl + 3) (W + 1) pZ ++ andChainAux pFl pAnd 4
    Runs w (emitDivCheckMid rOut) ρ pos ρ pos
      ((W + 1) * (1700 * m + 360) + 10000 * m + 4000)
      (encodeQuantumGates (compile m (tail ++ [AG.cx (pAnd + 3) (ρ rOut)] ++ tail.reverse))) := by
  intro W p pG1 pG2 pG3 pDiv pZ pFl pAnd tail
  have hoZ : dcOffZ W = dcOffDiv W + divSize W (W + 1) := rfl
  have hoFl : dcOffFlags W = dcOffZ W + (W + 1) := rfl
  have hoAnd : dcOffAnd W = dcOffFlags W + 4 := rfl
  have hdcs : divCheckSize W = dcOffAnd W + 4 := rfl
  have hdivR := divR_add_eq W (p + dcOffDiv W)
  have hW : W = ρ 15 := rfl
  have hp : p = ρ 17 := rfl
  have hPm' : p + divCheckSize W ≤ m := hPm
  have hOP' : ρ rOut < p ∨ p + divCheckSize W ≤ ρ rOut := hOP
  obtain ⟨ρ', hz', hlo', h19, h20, h21, h22, h23, h24, h25, s0⟩ :=
    divCheckMidSetup_spec (m := m) (w := w) rOut hOut ρ pos hz h16 h18 hPm hOm
  have h16' : ρ' 16 = W + 1 := (hlo' 16 (by decide)).trans h16
  have h17' : ρ' 17 = p := hlo' 17 (by decide)
  have sF := emitDivCheckMidTailFwd_spec (m := m) (w := w) ρ' pos hz' W p h16' h17' h19 h20 h21 h22 h23 hPm'
  let σ : Regs 25 := fun i => ρ' (shiftReg 12 25 i)
  have hσz : ZeroFrom 14 σ := fun i hi => hz' ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ10 : σ 10 = p + dcOffAnd W := h22
  have hσ12 : σ 12 = ρ rOut := h24
  have sC' := emitCXOff_spec (m := m) (w := w) 10 12 (by decide) (by decide) 3 0 σ pos hσz
    (by rw [hσ10]; omega) (by rw [hσ12]; omega) (by rw [hσ10, hσ12]; omega)
  simp only [Nat.add_zero] at sC'; rw [hσ10, hσ12] at sC'
  have sC := runs_shiftStmt_self (d := 12) sC' ρ' (fun _ => rfl)
  have sR := emitDivCheckMidTailRev_spec (m := m) (w := w) ρ' pos hz' W p h16' h17' h19 h20 h21 h22 h23 hPm'
  have h19' : ρ' 19 = p + dcOffZ W := h19
  have h20' : ρ' 20 = divR W (W + 1) (p + dcOffDiv W) := h20
  have h21' : ρ' 21 = p + dcOffFlags W := h21
  have h22' : ρ' 22 = p + dcOffAnd W := h22
  have h23' : ρ' 23 = p + dcOffFlags W + 3 := h23
  have sZ := zeroRegs19_24_spec (m := m) (w := w) ρ ρ' pos hz hz' hlo' h25
    (by rw [h19']; omega) (by rw [h20']; omega) (by rw [h21']; omega)
    (by rw [h22']; omega) (by rw [h23']; omega) (by rw [h24]; omega)
  have hseq := runs_seq s0 (runs_seq sF (runs_seq sC (runs_seq sR sZ)))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m tail) ++
      (encodeQuantumGates (compile m [AG.cx (pAnd + 3) (ρ rOut)]) ++
       encodeQuantumGates (compile m tail.reverse)) =
      encodeQuantumGates (compile m (tail ++ [AG.cx (pAnd + 3) (ρ rOut)] ++ tail.reverse)) := by
    simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [show encodeQuantumGates (compile m ([AG.cx (p + dcOffG1 W + 2 * (W + 1)) (p + dcOffFlags W + 0),
        AG.cx (p + dcOffG2 W + 2 * (W + 1)) (p + dcOffFlags W + 1),
        AG.cx (p + dcOffG3 W + 2 * (W + 1)) (p + dcOffFlags W + 2)] ++
       isZeroG (divR W (W + 1) (p + dcOffDiv W)) (p + dcOffFlags W + 3) (W + 1) (p + dcOffZ W) ++
       andChainAux (p + dcOffFlags W) (p + dcOffAnd W) 4)) = encodeQuantumGates (compile m tail) from rfl,
      show encodeQuantumGates (compile m ([AG.cx (p + dcOffG1 W + 2 * (W + 1)) (p + dcOffFlags W + 0),
        AG.cx (p + dcOffG2 W + 2 * (W + 1)) (p + dcOffFlags W + 1),
        AG.cx (p + dcOffG3 W + 2 * (W + 1)) (p + dcOffFlags W + 2)] ++
       isZeroG (divR W (W + 1) (p + dcOffDiv W)) (p + dcOffFlags W + 3) (W + 1) (p + dcOffZ W) ++
       andChainAux (p + dcOffFlags W) (p + dcOffAnd W) 4).reverse) = encodeQuantumGates (compile m tail.reverse) from rfl,
      hout] at hseq
  refine runs_mono ?_ hseq
  have hmul : (W + 1) * (100 * m + 70) + (W + 1) * (768 * m + 120) + (W + 1) * (768 * m + 150) ≤
      (W + 1) * (1700 * m + 360) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  rw [← hW]; omega

/-- Reverse prefix of `divCheckG` + cleanup of `12..18`, restoring `ZeroFrom 12` and exact `ρ`. -/
private def emitDivCheckPreRev : Stmt 37 :=
  .seq (shiftStmt 12 (emitDivRevAt 0 2 3 4 6))
  (.seq (shiftStmt 12 (emitXLin 5 4 9 2))
  (.seq (shiftStmt 12 (emitGeqLinRev 2 0 4 5 0 0 0 0 7 2))
  (.seq (shiftStmt 12 (emitGeqLinRev 1 2 4 5 0 0 0 0 4 1))
  (.seq (shiftStmt 12 (emitGeqLinRev 2 5 4 5 0 0 0 0 1 0))
  (.seq (shiftStmt 12 (emitXOff 5 1))
  (.seq (zeroReg 12)
  (.seq (zeroReg 13)
  (.seq (zeroReg 14)
  (.seq (zeroReg 15)
  (.seq (zeroReg 16)
  (.seq (zeroReg 17)
        (zeroReg 18))))))))))))

private theorem emitDivCheckPreRev_spec {m : Nat} {w : List OutSym}
    (rNb rKb rGb rW rP : Fin 38)
    (ρ ρ11 : Regs 37) (pos : Nat) (hz0 : ZeroFrom 12 ρ) (hz11 : ZeroFrom 19 ρ11)
    (hlo : ∀ i : Fin 38, i.val < 12 → ρ11 i = ρ i)
    (h12 : ρ11 12 = ρ rNb) (h13 : ρ11 13 = ρ rKb) (h14 : ρ11 14 = ρ rGb)
    (h15 : ρ11 15 = ρ rW) (h16 : ρ11 16 = ρ rW + 1)
    (h17 : ρ11 17 = ρ rP) (h18 : ρ11 18 = ρ rP + dcOffDiv (ρ rW))
    (hWpos : 1 ≤ ρ rW)
    (hNm : ρ rNb + (ρ rW + 1) ≤ m) (hKm : ρ rKb + (ρ rW + 1) ≤ m)
    (hGm : ρ rGb + (ρ rW + 1) ≤ m) (hPm : ρ rP + divCheckSize (ρ rW) ≤ m)
    (hNP : Out (ρ rNb) (ρ rW + 1) (ρ rP) (divCheckSize (ρ rW)))
    (hKP : Out (ρ rKb) (ρ rW + 1) (ρ rP) (divCheckSize (ρ rW)))
    (hGP : Out (ρ rGb) (ρ rW + 1) (ρ rP) (divCheckSize (ρ rW))) :
    Runs w emitDivCheckPreRev ρ11 pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 520) + 10200 * m + 3800) + 8000 * m + 5000)
      (encodeQuantumGates (compile m
        (loadG (ρ rP + dcOffTwo (ρ rW)) 2 (ρ rW + 1) ++
         geqG (ρ rGb) (ρ rP + dcOffTwo (ρ rW)) (ρ rW + 1) (ρ rP + dcOffG1 (ρ rW)) ++
         geqG (ρ rKb) (ρ rGb) (ρ rW + 1) (ρ rP + dcOffG2 (ρ rW)) ++
         geqG (ρ rGb) (ρ rNb) (ρ rW + 1) (ρ rP + dcOffG3 (ρ rW)) ++
         [AG.x (ρ rP + dcOffG3 (ρ rW) + 2 * (ρ rW + 1))] ++
         divG (ρ rNb) (ρ rGb) (ρ rW) (ρ rW + 1) (ρ rP + dcOffDiv (ρ rW))).reverse)) := by
  have hdcs : divCheckSize (ρ rW) = 11 * (ρ rW + 1) + 11 + divSize (ρ rW) (ρ rW + 1) := by
    unfold divCheckSize dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize; omega
  have ho1 : dcOffG1 (ρ rW) = ρ rW + 1 := rfl
  have ho2 : dcOffG2 (ρ rW) = 4 * (ρ rW + 1) + 1 := by unfold dcOffG2 dcOffG1 geqSize; omega
  have ho3 : dcOffG3 (ρ rW) = 7 * (ρ rW + 1) + 2 := by unfold dcOffG3 dcOffG2 dcOffG1 geqSize; omega
  have hoDiv : dcOffDiv (ρ rW) = 10 * (ρ rW + 1) + 3 := by unfold dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize; omega
  let σ : Regs 25 := fun i => ρ11 (shiftReg 12 25 i)
  have hσz7 : ZeroFrom 7 σ := fun i hi => hz11 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσz14 : ZeroFrom 14 σ := hσz7.mono (by decide)
  have hσ_eq : σ 0 = ρ rNb ∧ σ 1 = ρ rKb ∧ σ 2 = ρ rGb ∧ σ 3 = ρ rW ∧ σ 4 = ρ rW + 1 ∧
      σ 5 = ρ rP ∧ σ 6 = ρ rP + dcOffDiv (ρ rW) :=
    ⟨h12, h13, h14, h15, h16, h17, h18⟩
  have s1' := emitDivRevAt_spec (m := m) (w := w) 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    σ pos hσz7 (by rw [hσ_eq.2.2.2.1, hσ_eq.2.2.2.2.1])
    (by rw [hσ_eq.1, hσ_eq.2.2.2.1]; exact hNm) (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.1]; exact hGm)
    (by rw [hσ_eq.2.2.2.2.2.2, hσ_eq.2.2.2.1]; omega)
    (by rw [hσ_eq.1, hσ_eq.2.2.2.1, hσ_eq.2.2.2.2.2.2]; unfold Out at hNP ⊢; omega)
    (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.1, hσ_eq.2.2.2.2.2.2]; unfold Out at hGP ⊢; omega)
  rw [hσ_eq.1, hσ_eq.2.2.1, hσ_eq.2.2.2.1, hσ_eq.2.2.2.2.2.2] at s1'
  have s1 := runs_shiftStmt_self (d := 12) s1' ρ11 (fun _ => rfl)
  have s2' := emitXLin_spec (m := m) (w := w) 5 4 (by decide) (by decide) 9 2 σ pos hσz14
    (by rw [hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; omega)
  rw [hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1] at s2'
  have s2 := runs_shiftStmt_self (d := 12) s2' ρ11 (fun _ => rfl)
  have s3' := emitGeqLinRev_spec (m := m) (w := w) 2 0 4 5 (by decide) (by decide) (by decide) (by decide)
    0 0 0 0 7 2 σ pos hσz14
    (by rw [hσ_eq.2.2.2.2.1]; omega)
    (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.2.1]; omega) (by rw [hσ_eq.1, hσ_eq.2.2.2.2.1]; omega)
    (by rw [hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold geqSize; omega)
    (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold Out at hGP ⊢; unfold geqSize; omega)
    (by rw [hσ_eq.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold Out at hNP ⊢; unfold geqSize; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s3'
  rw [hσ_eq.2.2.1, hσ_eq.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1] at s3'
  have s3 := runs_shiftStmt_self (d := 12) s3' ρ11 (fun _ => rfl)
  have s4' := emitGeqLinRev_spec (m := m) (w := w) 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
    0 0 0 0 4 1 σ pos hσz14
    (by rw [hσ_eq.2.2.2.2.1]; omega)
    (by rw [hσ_eq.2.1, hσ_eq.2.2.2.2.1]; omega) (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.2.1]; omega)
    (by rw [hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold geqSize; omega)
    (by rw [hσ_eq.2.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold Out at hKP ⊢; unfold geqSize; omega)
    (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold Out at hGP ⊢; unfold geqSize; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s4'
  rw [hσ_eq.2.1, hσ_eq.2.2.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1] at s4'
  have s4 := runs_shiftStmt_self (d := 12) s4' ρ11 (fun _ => rfl)
  have s5' := emitGeqLinRev_spec (m := m) (w := w) 2 5 4 5 (by decide) (by decide) (by decide) (by decide)
    0 0 0 0 1 0 σ pos hσz14
    (by rw [hσ_eq.2.2.2.2.1]; omega)
    (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.2.1]; omega) (by rw [hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; omega)
    (by rw [hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold geqSize; omega)
    (by rw [hσ_eq.2.2.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold Out at hGP ⊢; unfold geqSize; omega)
    (by rw [hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1]; unfold Out geqSize; left; omega)
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at s5'
  rw [hσ_eq.2.2.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.1] at s5'
  have s5 := runs_shiftStmt_self (d := 12) s5' ρ11 (fun _ => rfl)
  have s6' := emitXOff_spec (m := m) (w := w) 5 (by decide) 1 σ pos hσz14 (by rw [hσ_eq.2.2.2.2.2.1]; omega)
  rw [hσ_eq.2.2.2.2.2.1] at s6'
  have s6 := runs_shiftStmt_self (d := 12) s6' ρ11 (fun _ => rfl)
  have z12 := zeroReg_spec (w := w) (12 : Fin 38) (ρ rNb) ρ11 pos h12
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ11 12 0 := ⟨_, rfl⟩; rw [← hr1] at z12
  have z13 := zeroReg_spec (w := w) (13 : Fin 38) (ρ rKb) r1 pos (by rw [hr1, setR38_ne (by decide)]; exact h13)
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 13 0 := ⟨_, rfl⟩; rw [← hr2] at z13
  have z14 := zeroReg_spec (w := w) (14 : Fin 38) (ρ rGb) r2 pos (by rw [hr2, setR38_ne (by decide), hr1, setR38_ne (by decide)]; exact h14)
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 14 0 := ⟨_, rfl⟩; rw [← hr3] at z14
  have z15 := zeroReg_spec (w := w) (15 : Fin 38) (ρ rW) r3 pos (by rw [hr3, setR38_ne (by decide), hr2, setR38_ne (by decide), hr1, setR38_ne (by decide)]; exact h15)
  obtain ⟨r4, hr4⟩ : ∃ x, x = setR r3 15 0 := ⟨_, rfl⟩; rw [← hr4] at z15
  have z16 := zeroReg_spec (w := w) (16 : Fin 38) (ρ rW + 1) r4 pos (by rw [hr4, setR38_ne (by decide), hr3, setR38_ne (by decide), hr2, setR38_ne (by decide), hr1, setR38_ne (by decide)]; exact h16)
  obtain ⟨r5, hr5⟩ : ∃ x, x = setR r4 16 0 := ⟨_, rfl⟩; rw [← hr5] at z16
  have z17 := zeroReg_spec (w := w) (17 : Fin 38) (ρ rP) r5 pos (by rw [hr5, setR38_ne (by decide), hr4, setR38_ne (by decide), hr3, setR38_ne (by decide), hr2, setR38_ne (by decide), hr1, setR38_ne (by decide)]; exact h17)
  obtain ⟨r6, hr6⟩ : ∃ x, x = setR r5 17 0 := ⟨_, rfl⟩; rw [← hr6] at z17
  have z18 := zeroReg_spec (w := w) (18 : Fin 38) (ρ rP + dcOffDiv (ρ rW)) r6 pos
    (by rw [hr6, setR38_ne (by decide), hr5, setR38_ne (by decide), hr4, setR38_ne (by decide),
            hr3, setR38_ne (by decide), hr2, setR38_ne (by decide), hr1, setR38_ne (by decide)]; exact h18)
  have hfin : setR r6 18 0 = ρ := by
    funext j
    by_cases hj : j.val < 12
    · rw [setR38_ne (by omega), hr6, setR38_ne (by omega), hr5, setR38_ne (by omega), hr4, setR38_ne (by omega),
          hr3, setR38_ne (by omega), hr2, setR38_ne (by omega), hr1, setR38_ne (by omega)]
      exact hlo j hj
    · rw [hz0 j (by omega)]
      by_cases h18j : j = 18; · subst h18j; simp [setR_same]
      rw [setR_other _ _ h18j, hr6]
      by_cases h17j : j = 17; · subst h17j; simp [setR_same]
      rw [setR_other _ _ h17j, hr5]
      by_cases h16j : j = 16; · subst h16j; simp [setR_same]
      rw [setR_other _ _ h16j, hr4]
      by_cases h15j : j = 15; · subst h15j; simp [setR_same]
      rw [setR_other _ _ h15j, hr3]
      by_cases h14j : j = 14; · subst h14j; simp [setR_same]
      rw [setR_other _ _ h14j, hr2]
      by_cases h13j : j = 13; · subst h13j; simp [setR_same]
      rw [setR_other _ _ h13j, hr1]
      by_cases h12j : j = 12; · subst h12j; simp [setR_same]
      rw [setR_other _ _ h12j]
      exact hz11 j (by
        have : j.val ≠ 12 ∧ j.val ≠ 13 ∧ j.val ≠ 14 ∧ j.val ≠ 15 ∧ j.val ≠ 16 ∧ j.val ≠ 17 ∧ j.val ≠ 18 :=
          ⟨fun h => h12j (Fin.ext h), fun h => h13j (Fin.ext h), fun h => h14j (Fin.ext h),
           fun h => h15j (Fin.ext h), fun h => h16j (Fin.ext h), fun h => h17j (Fin.ext h),
           fun h => h18j (Fin.ext h)⟩
        omega)
  rw [hfin] at z18
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq z12 (runs_seq z13 (runs_seq z14 (runs_seq z15 (runs_seq z16 (runs_seq z17 z18)))))))))))
  simp only [List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (divG (ρ rNb) (ρ rGb) (ρ rW) (ρ rW + 1) (ρ rP + dcOffDiv (ρ rW))).reverse) ++
      (encodeQuantumGates (compile m [AG.x (ρ rP + 9 * (ρ rW + 1) + 2)]) ++
       (encodeQuantumGates (compile m (geqG (ρ rGb) (ρ rNb) (ρ rW + 1) (ρ rP + 7 * (ρ rW + 1) + 2)).reverse) ++
        (encodeQuantumGates (compile m (geqG (ρ rKb) (ρ rGb) (ρ rW + 1) (ρ rP + 4 * (ρ rW + 1) + 1)).reverse) ++
         (encodeQuantumGates (compile m (geqG (ρ rGb) (ρ rP) (ρ rW + 1) (ρ rP + (ρ rW + 1))).reverse) ++
          encodeQuantumGates (compile m [AG.x (ρ rP + 1)]))))) =
      encodeQuantumGates (compile m
        (loadG (ρ rP + dcOffTwo (ρ rW)) 2 (ρ rW + 1) ++
         geqG (ρ rGb) (ρ rP + dcOffTwo (ρ rW)) (ρ rW + 1) (ρ rP + dcOffG1 (ρ rW)) ++
         geqG (ρ rKb) (ρ rGb) (ρ rW + 1) (ρ rP + dcOffG2 (ρ rW)) ++
         geqG (ρ rGb) (ρ rNb) (ρ rW + 1) (ρ rP + dcOffG3 (ρ rW)) ++
         [AG.x (ρ rP + dcOffG3 (ρ rW) + 2 * (ρ rW + 1))] ++
         divG (ρ rNb) (ρ rGb) (ρ rW) (ρ rW + 1) (ρ rP + dcOffDiv (ρ rW))).reverse) := by
    have hload : loadG (ρ rP + dcOffTwo (ρ rW)) 2 (ρ rW + 1) = [AG.x (ρ rP + 1)] := by
      unfold dcOffTwo; simp only [Nat.add_zero]; exact loadG_two (ρ rP) (ρ rW) hWpos
    rw [hload, ho1, ho2, ho3]
    have hx : ρ rP + (7 * (ρ rW + 1) + 2) + 2 * (ρ rW + 1) = ρ rP + 9 * (ρ rW + 1) + 2 := by omega
    rw [hx]; unfold dcOffTwo
    simp only [Nat.add_zero, List.reverse_append, List.reverse_singleton,
      encodeQuantumGates_compile_append, List.append_assoc, Nat.add_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have hmul :
      (ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 520) + 3400 * m + 2400) +
      (ρ rW + 1) * (2112 * m + 380) + (ρ rW + 1) * (2112 * m + 380) + (ρ rW + 1) * (2112 * m + 380) ≤
      (ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 520) + 10200 * m + 3800) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hle1 : ρ rNb ≤ m := by omega
  have hle2 : ρ rKb ≤ m := by omega
  have hle3 : ρ rGb ≤ m := by omega
  have hle4 : ρ rW ≤ m := by omega
  have hle5 : ρ rW + 1 ≤ m := by omega
  have hle6 : ρ rP ≤ m := by omega
  have hle7 : ρ rP + dcOffDiv (ρ rW) ≤ m := by omega
  have hwrap : ∀ (A B C D E F1 F2 F3 F4 F5 F6 F7 : Nat), A + B + C + D ≤ E →
      F1 ≤ m → F2 ≤ m → F3 ≤ m → F4 ≤ m → F5 ≤ m → F6 ≤ m → F7 ≤ m →
      A + 3100 * m + 2300 +
      ((16 * 9 + 162) * m + 10 * 9 + 2 * 2 + 50 +
      (B + (16 * 0 + 16 * 0 + 112 * 7 + 710) * m + 10 * 0 + 10 * 0 + 70 * 7 + 2 * 0 + 2 * 0 + 20 * 2 + 550 +
      (C + (16 * 0 + 16 * 0 + 112 * 4 + 710) * m + 10 * 0 + 10 * 0 + 70 * 4 + 2 * 0 + 2 * 0 + 20 * 1 + 550 +
      (D + (16 * 0 + 16 * 0 + 112 * 1 + 710) * m + 10 * 0 + 10 * 0 + 70 * 1 + 2 * 0 + 2 * 0 + 20 * 0 + 550 +
      (162 * m + 50 + (6 * F1 + 2 + (6 * F2 + 2 + (6 * F3 + 2 + (6 * F4 + 2 + (6 * F5 + 2 + (6 * F6 + 2 + (6 * F7 + 2)))))))))))) ≤
      E + 8000 * m + 5000 := by intros; omega
  exact hwrap _ _ _ _ _ _ _ _ _ _ _ _ hmul hle1 hle2 hle3 hle4 hle5 hle6 hle7

/-- State-preserving `divCheckG` emitter (`Stmt 37`, Tier 0 = `0..11`).
    Also emits `(divCheckG ...).reverse` since `divCheckG_reverse` is a palindrome. -/
def emitDivCheckAt (rNb rKb rGb rOut rW rW1 rP : Fin 38) : Stmt 37 :=
  .seq (emitDivCheckPreFwd rNb rKb rGb rW rW1 rP)
  (.seq (emitDivCheckMid rOut)
        emitDivCheckPreRev)

theorem emitDivCheckAt_spec {m : Nat} {w : List OutSym}
    (rNb rKb rGb rOut rW rW1 rP : Fin 38)
    (hNb : rNb.val < 12) (hKb : rKb.val < 12) (hGb : rGb.val < 12) (hOut : rOut.val < 12)
    (hW : rW.val < 12) (hW1 : rW1.val < 12) (hP : rP.val < 12)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1) (hWpos : 1 ≤ ρ rW)
    (hNm : ρ rNb + (ρ rW + 1) ≤ m) (hKm : ρ rKb + (ρ rW + 1) ≤ m)
    (hGm : ρ rGb + (ρ rW + 1) ≤ m) (hPm : ρ rP + divCheckSize (ρ rW) ≤ m) (hOm : ρ rOut < m)
    (hNP : Out (ρ rNb) (ρ rW + 1) (ρ rP) (divCheckSize (ρ rW)))
    (hKP : Out (ρ rKb) (ρ rW + 1) (ρ rP) (divCheckSize (ρ rW)))
    (hGP : Out (ρ rGb) (ρ rW + 1) (ρ rP) (divCheckSize (ρ rW)))
    (hOP : ρ rOut < ρ rP ∨ ρ rP + divCheckSize (ρ rW) ≤ ρ rOut) :
    Runs w (emitDivCheckAt rNb rKb rGb rOut rW rW1 rP) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * (5760 * m + 990) + 21900 * m + 7760) + 23500 * m + 12000)
      (encodeQuantumGates (compile m (divCheckG (ρ rNb) (ρ rKb) (ρ rGb) (ρ rOut) (ρ rW) (ρ rP)))) := by
  obtain ⟨ρ11, hz11, hlo11, h12, h13, h14, h15, h16, h17, h18, s1⟩ :=
    emitDivCheckPreFwd_spec (m := m) (w := w) rNb rKb rGb rW rW1 rP hNb hKb hGb hW hW1 hP
      ρ pos hz hW1eq hWpos hNm hKm hGm hPm hNP hKP hGP
  have s2 := emitDivCheckMid_spec (m := m) (w := w) rOut hOut ρ11 pos hz11
    (by rw [h15, h16]) (by rw [h15, h17, h18]) (by rw [h15, h17]; exact hPm)
    (by rw [hlo11 rOut hOut]; exact hOm) (by rw [hlo11 rOut hOut, h15, h17]; exact hOP)
  rw [h15, h17, hlo11 rOut hOut] at s2
  have s3 := emitDivCheckPreRev_spec (m := m) (w := w) rNb rKb rGb rW rP
    ρ ρ11 pos hz hz11 hlo11 h12 h13 h14 h15 h16 h17 h18 hWpos hNm hKm hGm hPm hNP hKP hGP
  have hseq := runs_seq s1 (runs_seq s2 s3)
  have hout :
      encodeQuantumGates (compile m
        (loadG (ρ rP + dcOffTwo (ρ rW)) 2 (ρ rW + 1) ++
         geqG (ρ rGb) (ρ rP + dcOffTwo (ρ rW)) (ρ rW + 1) (ρ rP + dcOffG1 (ρ rW)) ++
         geqG (ρ rKb) (ρ rGb) (ρ rW + 1) (ρ rP + dcOffG2 (ρ rW)) ++
         geqG (ρ rGb) (ρ rNb) (ρ rW + 1) (ρ rP + dcOffG3 (ρ rW)) ++
         [AG.x (ρ rP + dcOffG3 (ρ rW) + 2 * (ρ rW + 1))] ++
         divG (ρ rNb) (ρ rGb) (ρ rW) (ρ rW + 1) (ρ rP + dcOffDiv (ρ rW)))) ++
      (encodeQuantumGates (compile m
        (([AG.cx (ρ rP + dcOffG1 (ρ rW) + 2 * (ρ rW + 1)) (ρ rP + dcOffFlags (ρ rW) + 0),
           AG.cx (ρ rP + dcOffG2 (ρ rW) + 2 * (ρ rW + 1)) (ρ rP + dcOffFlags (ρ rW) + 1),
           AG.cx (ρ rP + dcOffG3 (ρ rW) + 2 * (ρ rW + 1)) (ρ rP + dcOffFlags (ρ rW) + 2)] ++
          isZeroG (divR (ρ rW) (ρ rW + 1) (ρ rP + dcOffDiv (ρ rW))) (ρ rP + dcOffFlags (ρ rW) + 3) (ρ rW + 1) (ρ rP + dcOffZ (ρ rW)) ++
          andChainAux (ρ rP + dcOffFlags (ρ rW)) (ρ rP + dcOffAnd (ρ rW)) 4) ++
         [AG.cx (ρ rP + dcOffAnd (ρ rW) + 3) (ρ rOut)] ++
         ([AG.cx (ρ rP + dcOffG1 (ρ rW) + 2 * (ρ rW + 1)) (ρ rP + dcOffFlags (ρ rW) + 0),
           AG.cx (ρ rP + dcOffG2 (ρ rW) + 2 * (ρ rW + 1)) (ρ rP + dcOffFlags (ρ rW) + 1),
           AG.cx (ρ rP + dcOffG3 (ρ rW) + 2 * (ρ rW + 1)) (ρ rP + dcOffFlags (ρ rW) + 2)] ++
          isZeroG (divR (ρ rW) (ρ rW + 1) (ρ rP + dcOffDiv (ρ rW))) (ρ rP + dcOffFlags (ρ rW) + 3) (ρ rW + 1) (ρ rP + dcOffZ (ρ rW)) ++
          andChainAux (ρ rP + dcOffFlags (ρ rW)) (ρ rP + dcOffAnd (ρ rW)) 4).reverse)) ++
       encodeQuantumGates (compile m
        (loadG (ρ rP + dcOffTwo (ρ rW)) 2 (ρ rW + 1) ++
         geqG (ρ rGb) (ρ rP + dcOffTwo (ρ rW)) (ρ rW + 1) (ρ rP + dcOffG1 (ρ rW)) ++
         geqG (ρ rKb) (ρ rGb) (ρ rW + 1) (ρ rP + dcOffG2 (ρ rW)) ++
         geqG (ρ rGb) (ρ rNb) (ρ rW + 1) (ρ rP + dcOffG3 (ρ rW)) ++
         [AG.x (ρ rP + dcOffG3 (ρ rW) + 2 * (ρ rW + 1))] ++
         divG (ρ rNb) (ρ rGb) (ρ rW) (ρ rW + 1) (ρ rP + dcOffDiv (ρ rW))).reverse)) =
      encodeQuantumGates (compile m (divCheckG (ρ rNb) (ρ rKb) (ρ rGb) (ρ rOut) (ρ rW) (ρ rP))) := by
    have hsplit : ∀ (A B C : List AG),
        A ++ ((B ++ C ++ B.reverse) ++ A.reverse) = (A ++ B) ++ C ++ (A ++ B).reverse := by
      intro A B C; simp [List.reverse_append, List.append_assoc]
    have hEq :
        (loadG (ρ rP + dcOffTwo (ρ rW)) 2 (ρ rW + 1) ++
         geqG (ρ rGb) (ρ rP + dcOffTwo (ρ rW)) (ρ rW + 1) (ρ rP + dcOffG1 (ρ rW)) ++
         geqG (ρ rKb) (ρ rGb) (ρ rW + 1) (ρ rP + dcOffG2 (ρ rW)) ++
         geqG (ρ rGb) (ρ rNb) (ρ rW + 1) (ρ rP + dcOffG3 (ρ rW)) ++
         [AG.x (ρ rP + dcOffG3 (ρ rW) + 2 * (ρ rW + 1))] ++
         divG (ρ rNb) (ρ rGb) (ρ rW) (ρ rW + 1) (ρ rP + dcOffDiv (ρ rW))) ++
        (([AG.cx (ρ rP + dcOffG1 (ρ rW) + 2 * (ρ rW + 1)) (ρ rP + dcOffFlags (ρ rW) + 0),
           AG.cx (ρ rP + dcOffG2 (ρ rW) + 2 * (ρ rW + 1)) (ρ rP + dcOffFlags (ρ rW) + 1),
           AG.cx (ρ rP + dcOffG3 (ρ rW) + 2 * (ρ rW + 1)) (ρ rP + dcOffFlags (ρ rW) + 2)] ++
          isZeroG (divR (ρ rW) (ρ rW + 1) (ρ rP + dcOffDiv (ρ rW))) (ρ rP + dcOffFlags (ρ rW) + 3) (ρ rW + 1) (ρ rP + dcOffZ (ρ rW)) ++
          andChainAux (ρ rP + dcOffFlags (ρ rW)) (ρ rP + dcOffAnd (ρ rW)) 4) ++
         [AG.cx (ρ rP + dcOffAnd (ρ rW) + 3) (ρ rOut)] ++
         ([AG.cx (ρ rP + dcOffG1 (ρ rW) + 2 * (ρ rW + 1)) (ρ rP + dcOffFlags (ρ rW) + 0),
           AG.cx (ρ rP + dcOffG2 (ρ rW) + 2 * (ρ rW + 1)) (ρ rP + dcOffFlags (ρ rW) + 1),
           AG.cx (ρ rP + dcOffG3 (ρ rW) + 2 * (ρ rW + 1)) (ρ rP + dcOffFlags (ρ rW) + 2)] ++
          isZeroG (divR (ρ rW) (ρ rW + 1) (ρ rP + dcOffDiv (ρ rW))) (ρ rP + dcOffFlags (ρ rW) + 3) (ρ rW + 1) (ρ rP + dcOffZ (ρ rW)) ++
          andChainAux (ρ rP + dcOffFlags (ρ rW)) (ρ rP + dcOffAnd (ρ rW)) 4).reverse) ++
        (loadG (ρ rP + dcOffTwo (ρ rW)) 2 (ρ rW + 1) ++
         geqG (ρ rGb) (ρ rP + dcOffTwo (ρ rW)) (ρ rW + 1) (ρ rP + dcOffG1 (ρ rW)) ++
         geqG (ρ rKb) (ρ rGb) (ρ rW + 1) (ρ rP + dcOffG2 (ρ rW)) ++
         geqG (ρ rGb) (ρ rNb) (ρ rW + 1) (ρ rP + dcOffG3 (ρ rW)) ++
         [AG.x (ρ rP + dcOffG3 (ρ rW) + 2 * (ρ rW + 1))] ++
         divG (ρ rNb) (ρ rGb) (ρ rW) (ρ rW + 1) (ρ rP + dcOffDiv (ρ rW))).reverse =
        divCheckG (ρ rNb) (ρ rKb) (ρ rGb) (ρ rOut) (ρ rW) (ρ rP) := by
      rw [List.append_assoc, hsplit]
      unfold divCheckG divCheckFwd
      simp only [List.append_assoc]
    rw [← hEq]
    simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  exact dcAt_cost_le

end PvsBQP.Stage4.RMEmitGcdWitness
