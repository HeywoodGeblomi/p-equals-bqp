import Stage4RMEmitCtrlU

/-!
# Stage 4 Gap B2: Register-Machine Emitters for the Amplified Round Oracle (`roundOracleCircuit`)

Builds register-machine (`RM.Stmt`) emitters for the entire Stage 4 quantum round oracle
`FactoringFamily.roundOracleCircuit n` at an arbitrary wire offset `off` (matching
`FactoringFamily.ffRoundQ n s hs` directly via `embedRange`), including:
1. `hadamardA` (`Stage4BaseSelect.hadamardA`)
2. `Kitaev.buildK` / `kitSched` (`cosTest`, `sinTest`, `swapGates`, calling
   `RMEmitCtrlU.emitCtrlUICRegNAAt49`)
3. `baseSelectCircuitNA` (`Stage4BaseSelectNA.baseSelectCircuitNA`)
4. `kRunCircuitNA` (`Stage4BaseSelectNA.kRunCircuitNA`)
5. `roundOracleCircuit` (`Stage4FactoringFamily.roundOracleCircuit`)
6. Standalone `roundOracleFamily : QuantumFamily` and unconditional
   `roundOracleFamily_pUniform : PUniformQuantum roundOracleFamily`.

Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only.
-/

namespace PvsBQP.Stage4.RMEmitRoundOracle

open PvsBQP
open PvsBQP.RM
open PvsBQP.RealEnc
open PvsBQP.Kitaev
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PolySize
open PvsBQP.Stage4.BaseSelectNA
open PvsBQP.Stage4.WidthSweep
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitGcd
open PvsBQP.Stage4.RMEmitDivFull
open PvsBQP.Stage4.RMEmitCtrlU
open PvsBQP.Stage4.FactoringFamily

/-! ## Part 0: Local `Runs`, `liftStmt`, `ZeroLt`, and `div2Consume` Helpers -/

private theorem runs_skip {k : Nat} {w : List OutSym} (ρ : Regs k) (pos : Nat) :
    Runs w .skip ρ pos ρ pos 0 [] :=
  ⟨0, Nat.le_refl _, Exec.skip ρ pos⟩

private theorem runs_inc {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (pos : Nat) :
    Runs w (.inc r) ρ pos (setR ρ r (ρ r + 1)) pos 1 [] :=
  ⟨1, Nat.le_refl _, Exec.inc r ρ pos⟩

private theorem runs_dec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (pos : Nat) :
    Runs w (.dec r) ρ pos (setR ρ r (ρ r - 1)) pos 2 [] :=
  ⟨2, Nat.le_refl _, Exec.dec r ρ pos⟩

private theorem runs_seq {k : Nat} {w : List OutSym} {a b : Stmt k}
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 c1 c2 : Nat} {o1 o2 : List OutSym}
    (h1 : Runs w a ρ0 p0 ρ1 p1 c1 o1) (h2 : Runs w b ρ1 p1 ρ2 p2 c2 o2) :
    Runs w (.seq a b) ρ0 p0 ρ2 p2 (c1 + c2) (o1 ++ o2) := by
  rcases h1 with ⟨n1, hn1, e1⟩
  rcases h2 with ⟨n2, hn2, e2⟩
  exact ⟨n1 + n2, Nat.add_le_add hn1 hn2, Exec.seq e1 e2⟩

private theorem runs_mono {k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ ρ' : Regs k} {p p' c1 c2 : Nat} {o : List OutSym}
    (h : c1 ≤ c2) (hr : Runs w s ρ p ρ' p' c1 o) : Runs w s ρ p ρ' p' c2 o := by
  rcases hr with ⟨n, hn, ex⟩
  exact ⟨n, Nat.le_trans hn h, ex⟩

private theorem setR_ne' {k : Nat} {ρ : Regs k} {r i : Fin (k + 1)} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne h)

/-- All registers with index `< n` are zero. -/
def ZeroLt {k : Nat} (n : Nat) (ρ : Regs k) : Prop :=
  ∀ i : Fin (k + 1), i.val < n → ρ i = 0

private def patchLo {k1 k2 : Nat} (_h : k1 ≤ k2) (ρ : Regs k2) (σ : Regs k1) : Regs k2 :=
  fun j => if hj : j.val < k1 + 1 then σ ⟨j.val, hj⟩ else ρ j

private theorem patchLo_lo {k1 k2 : Nat} (h : k1 ≤ k2) (ρ : Regs k2) (σ : Regs k1)
    (i : Fin (k1 + 1)) : patchLo h ρ σ (liftReg h i) = σ i := by
  unfold patchLo liftReg
  exact dite_eq_left i.isLt

private theorem patchLo_hi {k1 k2 : Nat} (h : k1 ≤ k2) (ρ : Regs k2) (σ : Regs k1)
    (j : Fin (k2 + 1)) (hj : k1 + 1 ≤ j.val) : patchLo h ρ σ j = ρ j := by
  unfold patchLo
  exact dite_eq_right (by omega)

private theorem patchLo_patchLo {k1 k2 : Nat} (h : k1 ≤ k2) (ρ : Regs k2) (σ1 σ2 : Regs k1) :
    patchLo h (patchLo h ρ σ1) σ2 = patchLo h ρ σ2 := by
  funext j; unfold patchLo; split <;> rfl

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
          rw [setR_other _ _ h1, setR_other _ _ h2]; exact (hρ ⟨j.val, hj⟩).symm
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
          rw [setR_other _ _ h1, setR_other _ _ h2]; exact (hρ ⟨j.val, hj⟩).symm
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
  | ifZT hz _ ih =>
    intro ρ hρ
    exact Exec.ifZT (by rw [hρ]; exact hz) (ih ρ hρ)
  | ifZF hnz _ ih =>
    intro ρ hρ
    exact Exec.ifZF (by rw [hρ]; exact hnz) (ih ρ hρ)
  | ifSymT hsym _ ih =>
    intro ρ hρ
    exact Exec.ifSymT hsym (ih ρ hρ)
  | ifSymF hsym _ ih =>
    intro ρ hρ
    exact Exec.ifSymF hsym (ih ρ hρ)
  | seq _ _ ih1 ih2 =>
    intro ρ hρ
    have e1 := ih1 ρ hρ
    have e2 := ih2 (patchLo h ρ _) (patchLo_lo h ρ _)
    rw [patchLo_patchLo] at e2
    exact Exec.seq e1 e2
  | @whileZ _ _ σ _ hz =>
    intro ρ hρ
    have hEq : patchLo h ρ σ = ρ := by
      funext j; dsimp [patchLo]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]
    exact Exec.whileZ (by rw [hρ]; exact hz)
  | whileS hnz _ _ ih1 ih2 =>
    intro ρ hρ
    have e1 := ih1 ρ hρ
    have e2 := ih2 (patchLo h ρ _) (patchLo_lo h ρ _)
    rw [patchLo_patchLo] at e2
    exact Exec.whileS (by rw [hρ]; exact hnz) e1 e2

private theorem runs_liftStmt_preserve {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym}
    {s : Stmt k1} {ρ : Regs k2} {p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s (fun i => ρ (liftReg h i)) p0 (fun i => ρ (liftReg h i)) p1 b o) :
    Runs w (liftStmt h s) ρ p0 ρ p1 b o := by
  rcases hr with ⟨c, hc, ex⟩
  have e := exec_liftStmt h ex ρ (fun _ => rfl)
  have hp : patchLo h ρ (fun i => ρ (liftReg h i)) = ρ := by
    funext j; dsimp [patchLo]; split <;> rfl
  rw [hp] at e
  exact ⟨c, hc, e⟩

private theorem runs_liftStmt {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym}
    {s : Stmt k1} {σ1 : Regs k1} {ρ : Regs k2} {p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s (fun i => ρ (liftReg h i)) p0 σ1 p1 b o) :
    Runs w (liftStmt h s) ρ p0 (patchLo h ρ σ1) p1 b o := by
  rcases hr with ⟨c, hc, ex⟩
  exact ⟨c, hc, exec_liftStmt h ex ρ (fun _ => rfl)⟩

/-- Consume `c`, adding `ρ c / 2` to `dst` (leaving `c = 0`). -/
def div2Consume {k : Nat} (c dst : Fin (k + 1)) : Stmt k :=
  .whileNZ c (.seq (.dec c) (.ifZ c .skip (.seq (.dec c) (.inc dst))))

theorem div2Consume_spec {k : Nat} {w : List OutSym} (c dst : Fin (k + 1)) (hcd : c ≠ dst) :
    ∀ (v : Nat) (ρ : Regs k) (pos : Nat), ρ c = v →
      Runs w (div2Consume c dst) ρ pos
        (setR (setR ρ c 0) dst (ρ dst + v / 2)) pos (8 * v + 10) []
  | 0, ρ, pos, hv => by
    have hEq : setR (setR ρ c 0) dst (ρ dst + 0 / 2) = ρ := by
      funext i
      by_cases hi1 : i = dst
      · subst hi1; simp [setR_same]
      · by_cases hi2 : i = c
        · subst hi2; simp [setR_other _ _ hi1, setR_same, hv]
        · simp [setR_other _ _ hi1, setR_other _ _ hi2]
    rw [hEq]
    exact ⟨2, by omega, by simpa [div2Consume] using Exec.whileZ (w := w) hv⟩
  | 1, ρ, pos, hv => by
    have hdec := runs_dec (w := w) c ρ pos
    set ρ1 := setR ρ c (ρ c - 1)
    have hc1 : ρ1 c = 0 := by simp [ρ1, setR_same, hv]
    have hskip : Runs w (.ifZ c .skip (.seq (.dec c) (.inc dst))) ρ1 pos ρ1 pos 2 [] :=
      ⟨2, Nat.le_refl _, Exec.ifZT hc1 (Exec.skip ρ1 pos)⟩
    have hbody := runs_seq hdec hskip
    obtain ⟨n1, hn1, e1⟩ := hbody
    have hEnd : Runs w (div2Consume c dst) ρ1 pos ρ1 pos 2 [] :=
      ⟨2, Nat.le_refl _, by simpa [div2Consume] using Exec.whileZ (w := w) hc1⟩
    obtain ⟨n2, hn2, e2⟩ := hEnd
    have hEq : ρ1 = setR (setR ρ c 0) dst (ρ dst + 1 / 2) := by
      funext i
      by_cases hi1 : i = dst
      · subst hi1; simp [ρ1, setR_same, setR_other _ _ hcd.symm]
      · by_cases hi2 : i = c
        · subst hi2; simp [ρ1, setR_other _ _ hi1, setR_same, hv]
        · simp [ρ1, setR_other _ _ hi1, setR_other _ _ hi2]
    rw [← hEq]
    exact ⟨n1 + n2 + 4, by omega, by simpa [div2Consume] using Exec.whileS (by rw [hv]; omega) e1 e2⟩
  | v + 2, ρ, pos, hv => by
    have hdec1 := runs_dec (w := w) c ρ pos
    set ρ1 := setR ρ c (ρ c - 1)
    have hc1 : ρ1 c = v + 1 := by simp [ρ1, setR_same, hv]
    have hdec2 := runs_dec (w := w) c ρ1 pos
    set ρ2 := setR ρ1 c (ρ1 c - 1)
    have hinc := runs_inc (w := w) dst ρ2 pos
    set ρ3 := setR ρ2 dst (ρ2 dst + 1)
    have hbranch : Runs w (.ifZ c .skip (.seq (.dec c) (.inc dst))) ρ1 pos ρ3 pos 7 [] := by
      obtain ⟨n, hn, ex⟩ := runs_seq hdec2 hinc
      exact ⟨n + 4, by omega, by simpa using Exec.ifZF (a := .skip) (by rw [hc1]; omega) ex⟩
    have hbody := runs_seq hdec1 hbranch
    obtain ⟨n1, hn1, e1⟩ := hbody
    have hc3 : ρ3 c = v := by
      simp [ρ3, ρ2, ρ1, setR_other _ _ hcd, setR_same, hv]
    have hdst3 : ρ3 dst = ρ dst + 1 := by
      simp [ρ3, ρ2, ρ1, setR_same, setR_other _ _ hcd.symm]
    have ih := div2Consume_spec (w := w) c dst hcd v ρ3 pos hc3
    obtain ⟨n2, hn2, e2⟩ := ih
    have hEq : setR (setR ρ3 c 0) dst (ρ3 dst + v / 2) =
        setR (setR ρ c 0) dst (ρ dst + (v + 2) / 2) := by
      funext i
      by_cases hi1 : i = dst
      · subst hi1; simp only [setR_same, hdst3]; omega
      · by_cases hi2 : i = c
        · subst hi2; simp [setR_other _ _ hi1, setR_same]
        · simp [ρ3, ρ2, ρ1, setR_other _ _ hi1, setR_other _ _ hi2]
    rw [← hEq]
    exact ⟨n1 + n2 + 4, by omega, by simpa [div2Consume] using Exec.whileS (by rw [hv]; omega) e1 e2⟩

/-! ## Part 1: Pure `QGate` & `embedRange` Structural Lemmas -/

theorem embedRange_liftGate {m M : Nat} (off : Nat) (h : off + (m + 1) ≤ M) (g : QGate m) :
    embedRange off M h (liftGate g) = embedRange (off + 1) M (by omega) g := by
  cases g with
  | x t => simp [embedRange, liftGate]; omega
  | h t => simp [embedRange, liftGate]; omega
  | cnot c t hne =>
    simp only [embedRange, liftGate, QGate.cnot.injEq]
    exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
  | toffoli c1 c2 t h1 h2 =>
    simp only [embedRange, liftGate, QGate.toffoli.injEq]
    exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩

theorem embedRange_liftN {m M : Nat} : ∀ (k off : Nat) (h : off + (m + k) ≤ M) (g : QGate m),
    embedRange off M h (liftN k g) = embedRange (off + k) M (by omega) g
  | 0, off, h, g => by
    cases g <;> simp [liftN, embedRange]
  | k + 1, off, h, g => by
    simp only [liftN]
    rw [embedRange_liftGate off h (liftN k g), embedRange_liftN k (off + 1) (by omega) g]
    cases g <;> simp [embedRange] <;> omega

theorem embedRange_embedLeft {m1 m2 M : Nat} (off : Nat) (h : off + (m2 + m1) ≤ M) (g : QGate m1) :
    embedRange off M h (embedLeft m2 g) = embedRange off M (by omega) g := by
  cases g <;> simp [embedRange, embedLeft, finLeft]

theorem embedRange_comp {m0 m1 M : Nat} (off1 off2 : Nat)
    (h1 : off1 + m0 ≤ m1) (h2 : off2 + m1 ≤ M) (g : QGate m0) :
    embedRange off2 M h2 (embedRange off1 m1 h1 g) = embedRange (off2 + off1) M (by omega) g := by
  cases g with
  | x t => simp [embedRange]; omega
  | h t => simp [embedRange]; omega
  | cnot c t hne =>
    simp only [embedRange, QGate.cnot.injEq]
    exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
  | toffoli c1 c2 t h1' h2' =>
    simp only [embedRange, QGate.toffoli.injEq]
    exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩

private theorem hRangeGates_append_one (M b : Nat) : ∀ (k : Nat) (h : b + (k + 1) ≤ M),
    hRangeGates M b k (by omega) ++ [.h ⟨b + k, by omega⟩] = hRangeGates M b (k + 1) h
  | 0, h => by simp [hRangeGates]
  | k + 1, h => by
    simp only [hRangeGates, List.cons_append]
    congr 1
    have ih := hRangeGates_append_one M (b + 1) k (by omega)
    have hidx : (⟨b + 1 + k, by omega⟩ : Fin M) = ⟨b + (k + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hidx] at ih
    exact ih

theorem hadamardAAux_embedRange (w n off M : Nat)
    (hm : off + ((w + kIC w) + 1 + 1 + n) ≤ M) :
    ∀ (k : Nat) (hk : k ≤ w),
      (hadamardAAux w n k hk).map (embedRange off M hm) =
        hRangeGates M (off + n + 1 + icAb w) k (by unfold icAb; unfold kIC at hm; omega)
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [hadamardAAux, List.map_append, List.map_cons, List.map_nil]
    rw [hadamardAAux_embedRange w n off M hm k (by omega)]
    have hEq : embedRange off M hm (.h (aWire w n ⟨k, hk⟩)) =
        .h ⟨off + n + 1 + icAb w + k, by unfold icAb; unfold kIC at hm; omega⟩ := by
      simp only [embedRange, aWire, QGate.h.injEq]
      exact Fin.ext (by simp; omega)
    rw [hEq]
    exact hRangeGates_append_one M (off + n + 1 + icAb w) k (by unfold icAb; unfold kIC at hm; omega)

theorem hadamardA_embedRange (w n off M : Nat)
    (hm : off + ((w + kIC w) + 1 + 1 + n) ≤ M) :
    (hadamardA w n).map (embedRange off M hm) =
      hRangeGates M (off + n + 1 + icAb w) w (by unfold icAb; unfold kIC at hm; omega) :=
  hadamardAAux_embedRange w n off M hm w (Nat.le_refl w)

theorem nat_log2_two_pow : ∀ j : Nat, Nat.log2 (2 ^ j) = j
  | 0 => rfl
  | j + 1 => by
    have hne : 2 ^ (j + 1) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))
    have hle : 2 ^ (j + 1) ≤ 2 ^ (j + 1) := Nat.le_refl _
    have h1 : j + 1 ≤ Nat.log2 (2 ^ (j + 1)) := (Nat.le_log2 hne).mpr hle
    have h2 : Nat.log2 (2 ^ (j + 1)) < j + 2 :=
      (Nat.log2_lt hne).mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (j + 1)))
    omega

theorem wIdx_val (m0 : Nat) : ∀ n : Nat, (wIdx m0 n).val = n + 1
  | 0 => rfl
  | n + 1 => by simp [wIdx, wIdx_val m0 n]

theorem swapGates_embedRange (m0 rem off M : Nat)
    (h : off + (m0 + 1 + 1 + (rem + 1)) ≤ M) :
    (swapGates m0 rem).map (embedRange off M h) =
      [.cnot ⟨off + rem + 2, by omega⟩ ⟨off, by omega⟩
          (by intro e; have := congrArg Fin.val e; simp at this; omega),
       .cnot ⟨off, by omega⟩ ⟨off + rem + 2, by omega⟩
          (by intro e; have := congrArg Fin.val e; simp at this; omega)] := by
  simp only [swapGates, List.map_cons, List.map_nil, embedRange, List.cons.injEq, and_true]
  constructor
  · simp only [QGate.cnot.injEq]
    exact ⟨Fin.ext (by simp [wIdx_val]; omega), Fin.ext (by simp)⟩
  · simp only [QGate.cnot.injEq]
    exact ⟨Fin.ext (by simp), Fin.ext (by simp [wIdx_val]; omega)⟩

theorem testGates_cos_embedRange (j w off M : Nat)
    (h : off + ((w + kIC w) + 1 + 1) ≤ M) :
    (testGates (fun K => ctrlUICRegNA (Nat.log2 K) w) (2 ^ j, false)).map (embedRange off M h) =
      [.h ⟨off + 1, by omega⟩] ++
      (ctrlUICRegNA j w).map (embedRange (off + 1) M (by omega)) ++
      [.h ⟨off + 1, by omega⟩] := by
  simp only [testGates, Bool.false_eq_true, ↓reduceIte, cosTest, List.map_map,
    List.map_append, List.map_cons, List.map_nil, nat_log2_two_pow]
  have hmap : (embedRange off M h ∘ liftGate) = embedRange (off + 1) M (by omega) := by
    funext g; exact embedRange_liftGate off h g
  rw [hmap]
  simp [hC, liftGate, embedRange]

theorem testGates_sin_embedRange (j w off M : Nat)
    (h : off + ((w + kIC w) + 1 + 1) ≤ M) :
    (testGates (fun K => ctrlUICRegNA (Nat.log2 K) w) (2 ^ j, true)).map (embedRange off M h) =
      [.h ⟨off + 1, by omega⟩,
       .cnot ⟨off + 1, by omega⟩ ⟨off, by omega⟩
          (by intro e; have := congrArg Fin.val e; simp at this),
       .h ⟨off, by omega⟩,
       .cnot ⟨off + 1, by omega⟩ ⟨off, by omega⟩
          (by intro e; have := congrArg Fin.val e; simp at this),
       .h ⟨off, by omega⟩] ++
      (ctrlUICRegNA j w).map (embedRange (off + 1) M (by omega)) ++
      [.h ⟨off + 1, by omega⟩] := by
  simp only [testGates, ↓reduceIte, sinTest, cSdag, List.map_append, List.map_cons,
    List.map_nil, List.map_map, nat_log2_two_pow, List.cons_append, List.nil_append]
  have hmap : (embedRange off M h ∘ liftGate) = embedRange (off + 1) M (by omega) := by
    funext g; exact embedRange_liftGate off h g
  rw [hmap]
  simp only [hC, liftGate, embedRange, List.cons.injEq, QGate.h.injEq, QGate.cnot.injEq]
  refine ⟨Fin.ext (by simp), ⟨Fin.ext (by simp), Fin.ext (by simp)⟩, Fin.ext (by simp),
          ⟨Fin.ext (by simp), Fin.ext (by simp)⟩, Fin.ext (by simp), rfl⟩

/-- Unrolled `buildK` at explicit current control wire `cWire` and fixed `I`-wire `baseI`. -/
def buildKAt (w : Nat) : (ts : List (Nat × Bool)) → (cWire baseI M : Nat) →
    (cWire + ts.length ≤ baseI) → (baseI + ((w + kIC w) + 1 + 1) ≤ M) → List (QGate M)
  | [], _, _, _, _, _ => []
  | t :: ts, cWire, baseI, M, hc, hM =>
    (testGates (fun K => ctrlUICRegNA (Nat.log2 K) w) t).map (embedRange baseI M hM) ++
    [.cnot ⟨baseI + 1, by omega⟩ ⟨cWire, by omega⟩
        (by intro e; have := congrArg Fin.val e; simp at this; omega),
     .cnot ⟨cWire, by omega⟩ ⟨baseI + 1, by omega⟩
        (by intro e; have := congrArg Fin.val e; simp at this; omega)] ++
    buildKAt w ts (cWire + 1) baseI M (by simp at hc; omega) hM

theorem buildKAt_append (w : Nat) :
    ∀ (ts1 ts2 : List (Nat × Bool)) (cWire baseI M : Nat)
      (hc : cWire + (ts1 ++ ts2).length ≤ baseI) (hM : baseI + ((w + kIC w) + 1 + 1) ≤ M),
      buildKAt w (ts1 ++ ts2) cWire baseI M hc hM =
        buildKAt w ts1 cWire baseI M (by rw [List.length_append] at hc; omega) hM ++
        buildKAt w ts2 (cWire + ts1.length) baseI M (by rw [List.length_append] at hc; omega) hM
  | [], ts2, cWire, baseI, M, hc, hM => by
    simp [buildKAt]
  | t :: ts1, ts2, cWire, baseI, M, hc, hM => by
    simp only [List.cons_append, buildKAt, List.append_assoc]
    congr 2
    have hc' : cWire + 1 + (ts1 ++ ts2).length ≤ baseI := by
      rw [List.cons_append, List.length_cons] at hc; omega
    rw [buildKAt_append w ts1 ts2 (cWire + 1) baseI M hc' hM]
    have hidx : cWire + 1 + ts1.length = cWire + (t :: ts1).length := by simp; omega
    congr 1
    simp only [hidx]

theorem buildK_embedRange_eq_buildKAt (w : Nat) :
    ∀ (ts : List (Nat × Bool)) (off M : Nat) (h : off + ((w + kIC w) + 1 + 1 + ts.length) ≤ M),
      (buildK (fun K => ctrlUICRegNA (Nat.log2 K) w) ts).map (embedRange off M h) =
        buildKAt w ts off (off + ts.length) M (Nat.le_refl _) (by omega)
  | [], off, M, h => rfl
  | t :: ts, off, M, h => by
    have hlen : (t :: ts).length = ts.length + 1 := rfl
    have h' : off + ((w + kIC w) + 1 + 1 + (ts.length + 1)) ≤ M := h
    simp only [buildK, List.map_append, List.map_map, buildKAt]
    have h1 : (embedRange off M h ∘ liftN (ts.length + 1)) =
        embedRange (off + (t :: ts).length) M (by omega) := by
      funext g
      simp only [Function.comp_apply]
      rw [embedRange_liftN (ts.length + 1) off h' g]
      cases g <;> simp [embedRange, hlen]
    have h2 : (swapGates (w + kIC w) ts.length).map (embedRange off M h) =
        [.cnot ⟨off + (t :: ts).length + 1, by omega⟩ ⟨off, by omega⟩
            (by intro e; have := congrArg Fin.val e; simp at this; omega),
         .cnot ⟨off, by omega⟩ ⟨off + (t :: ts).length + 1, by omega⟩
            (by intro e; have := congrArg Fin.val e; simp at this; omega)] := by
      rw [swapGates_embedRange (w + kIC w) ts.length off M h']
      simp only [List.cons.injEq, QGate.cnot.injEq, and_true, true_and]
      exact ⟨Fin.ext (by simp [hlen]; omega), Fin.ext (by simp [hlen]; omega)⟩
    have h3 : (embedRange off M h ∘ liftGate) = embedRange (off + 1) M (by change off + 1 + ((w + kIC w) + 1 + 1 + ts.length) ≤ M; omega) := by
      funext g; exact embedRange_liftGate off h' g
    rw [h1, h2, h3, buildK_embedRange_eq_buildKAt w ts (off + 1) M (by omega)]
    have hbase : off + 1 + ts.length = off + (t :: ts).length := by simp [hlen]; omega
    simp only [hbase]

theorem schedTs_length (S : Nat) : ∀ bl : List (Nat × Bool),
    (schedTs S bl).length = bl.length * S
  | [] => by simp [schedTs]
  | t :: bl => by
    simp only [schedTs, List.length_append, List.length_replicate, List.length_cons,
      schedTs_length S bl]
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem kitSched_length (S L : Nat) : (kitSched S L).length = 2 * L * S := by
  unfold kitSched
  rw [schedTs_length, kitBlocks_length]

theorem schedTs_kitBlocks_succ (S j0 L : Nat) :
    schedTs S (kitBlocks j0 (L + 1)) =
      List.replicate S (2 ^ j0, false) ++
      List.replicate S (2 ^ j0, true) ++
      schedTs S (kitBlocks (j0 + 1) L) := by
  simp [kitBlocks, schedTs, List.append_assoc]

theorem packCircuit_embedRange {M0 M : Nat} (gs : List (QGate M0)) :
    ∀ (K off : Nat) (h : off + M0 * K ≤ M),
      (packCircuit gs K).map (embedRange off M h) =
        match K with
        | 0 => []
        | K' + 1 =>
          gs.map (embedRange off M (by rw [Nat.mul_succ] at h; omega)) ++
          (packCircuit gs K').map (embedRange (off + M0) M (by rw [Nat.mul_succ] at h; omega))
  | 0, _, _ => rfl
  | K' + 1, off, h => by
    have h' : off + (M0 * K' + M0) ≤ M := by simpa [Nat.mul_succ] using h
    simp only [packCircuit, List.map_append, List.map_map]
    have h1 : (embedRange off M h ∘ embedLeft (M0 * K')) =
        embedRange off M (by omega) := by
      funext g; exact embedRange_embedLeft off h' g
    have h2 : (embedRange off M h ∘ liftN M0) =
        embedRange (off + M0) M (by change off + M0 + M0 * K' ≤ M; omega) := by
      funext g
      exact embedRange_liftN M0 off h' g
    rw [h1, h2]

theorem sweepCircuitR_embedRange (n w' : Nat) (ws : List Nat) (off M : Nat)
    (h : off + sweepWiresR n (w' :: ws) ≤ M) :
    (sweepCircuitR n (w' :: ws)).map (embedRange off M h) =
      (blockCircuitR n w').map (embedRange off M (by unfold sweepWiresR at h; omega)) ++
      (sweepCircuitR n ws).map (embedRange (off + blockWiresR n w') M
        (by unfold sweepWiresR at h; omega)) := by
  have h' : off + (sweepWiresR n ws + blockWiresR n w') ≤ M := h
  change ((blockCircuitR n w').map (embedLeft (sweepWiresR n ws)) ++
      (sweepCircuitR n ws).map (liftN (blockWiresR n w'))).map (embedRange off M h') = _
  rw [List.map_append, List.map_map, List.map_map]
  have h1 : (embedRange off M h' ∘ embedLeft (sweepWiresR n ws)) =
      embedRange off M (by omega) := by
    funext g; exact embedRange_embedLeft off h' g
  have h2 : (embedRange off M h' ∘ liftN (blockWiresR n w')) =
      embedRange (off + blockWiresR n w') M (by omega) := by
    funext g
    exact embedRange_liftN (blockWiresR n w') off h' g
  rw [h1, h2]

/-! ## Part 2: `Stmt 65` Emitters for `hadamardA`, `buildK` / `kitSched`, and `baseSelectCircuitNA` -/

private theorem h49_le_65 : (49 : Nat) ≤ 65 := by decide

private theorem setR66_ne' {ρ : Regs 65} {r i : Fin 66} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_ne' h

private theorem encodeQuantumGates_append {m : Nat} (gs1 gs2 : List (QGate m)) :
    encodeQuantumGates (gs1 ++ gs2) = encodeQuantumGates gs1 ++ encodeQuantumGates gs2 := by
  induction gs1 with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.cons_append, encodeQuantumGates, ih, List.append_assoc]

private theorem encodeQuantumGates_singleton {m : Nat} (g : QGate m) :
    encodeQuantumGates [g] = encodeQuantumGate g := by
  simp [encodeQuantumGates]

/-- State-preserving `Stmt 65` wrapper calling `emitCtrlUICRegNAAt49` with
    `(j = ρ 57, W = ρ 50, off = ρ 55)`. -/
def emitCtrlUCall65 : Stmt 65 :=
  .seq (addCopies 57 0 16 1)
  (.seq (addCopies 50 1 16 1)
  (.seq (addCopies 55 2 16 1)
  (.seq (liftStmt h49_le_65 emitCtrlUICRegNAAt49)
  (.seq (zeroReg 0)
  (.seq (zeroReg 1)
        (zeroReg 2))))))

theorem emitCtrlUCall65_spec {m : Nat} {w : List OutSym}
    (j W off : Nat) (ρ : Regs 65) (pos : Nat)
    (hz : ZeroLt 50 ρ) (hW : ρ 50 = W) (hOff : ρ 55 = off) (hJ : ρ 57 = j)
    (hWpos : 1 ≤ W) (hj : j ≤ jBudget W) (hm : off + (W + kIC W + 1) ≤ m) :
    Runs w emitCtrlUCall65 ρ pos ρ pos
      (ctrlUICRegNACost W m + 200 * m + 100)
      (encodeQuantumGates ((ctrlUICRegNA j W).map (embedRange off m hm))) := by
  have hj_le : j ≤ 4 * m := by unfold jBudget at hj; omega
  have hW_le : W ≤ m := by omega
  have hoff_le : off ≤ m := by omega
  have s1 := addCopies_spec (w := w) (k := 65) 57 0 16 (by decide) (by decide) (by decide) 1 ρ pos (hz 16 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 0 (ρ 0 + 1 * ρ 57) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_0 : ρ1 0 = j := by rw [hρ1, setR_same, hz 0 (by decide), hJ]; omega
  have h1_16 : ρ1 16 = 0 := by rw [hρ1, setR66_ne' (by decide), hz 16 (by decide)]
  have s2 := addCopies_spec (w := w) (k := 65) 50 1 16 (by decide) (by decide) (by decide) 1 ρ1 pos h1_16
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 1 (ρ1 1 + 1 * ρ1 50) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_1 : ρ2 1 = W := by rw [hρ2, setR_same, hρ1, setR66_ne' (by decide), setR66_ne' (by decide), hz 1 (by decide), hW]; omega
  have h2_16 : ρ2 16 = 0 := by rw [hρ2, setR66_ne' (by decide), h1_16]
  have s3 := addCopies_spec (w := w) (k := 65) 55 2 16 (by decide) (by decide) (by decide) 1 ρ2 pos h2_16
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 2 (ρ2 2 + 1 * ρ2 55) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_0 : ρ3 0 = j := by rw [hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), h1_0]
  have h3_1 : ρ3 1 = W := by rw [hρ3, setR66_ne' (by decide), h2_1]
  have h3_2 : ρ3 2 = off := by
    rw [hρ3, setR_same, hρ2, setR66_ne' (by decide), setR66_ne' (by decide), hρ1, setR66_ne' (by decide), setR66_ne' (by decide), hz 2 (by decide), hOff]; omega
  have h3_z : ZeroFrom 3 (fun i : Fin 50 => ρ3 (liftReg h49_le_65 i)) := fun i hi => by
    dsimp only; have hv : (liftReg h49_le_65 i).val = i.val := rfl
    rw [hρ3, setR66_ne' (by rw [hv]; omega), hρ2, setR66_ne' (by rw [hv]; omega), hρ1, setR66_ne' (by rw [hv]; omega)]
    exact hz (liftReg h49_le_65 i) (by rw [hv]; omega)
  have s4 : Runs w (liftStmt h49_le_65 emitCtrlUICRegNAAt49) ρ3 pos ρ3 pos
      (ctrlUICRegNACost W m + 50 * m + 30)
      (encodeQuantumGates ((ctrlUICRegNA j W).map (embedRange off m hm))) :=
    runs_liftStmt_preserve h49_le_65
      (emitCtrlUICRegNAAt49_spec (m := m) (w := w) j W off
        (fun i => ρ3 (liftReg h49_le_65 i)) pos h3_0 h3_1 h3_2 h3_z hWpos hj hm)
  have s5 := zeroReg_spec (w := w) 0 j ρ3 pos h3_0
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 0 0 := ⟨_, rfl⟩; rw [← hρ4] at s5
  have s6 := zeroReg_spec (w := w) 1 W ρ4 pos (by rw [hρ4, setR66_ne' (by decide), h3_1])
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 1 0 := ⟨_, rfl⟩; rw [← hρ5] at s6
  have s7 := zeroReg_spec (w := w) 2 off ρ5 pos (by rw [hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), h3_2])
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 2 0 := ⟨_, rfl⟩; rw [← hρ6] at s7
  have hρ6_eq : ρ6 = ρ := by
    funext i
    by_cases hi0 : i.val = 0
    · have : i = 0 := Fin.ext hi0; subst this
      rw [hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR_same, hz 0 (by decide)]
    · by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this
        rw [hρ6, setR66_ne' (by decide), hρ5, setR_same, hz 1 (by decide)]
      · by_cases hi2 : i.val = 2
        · have : i = 2 := Fin.ext hi2; subst this
          rw [hρ6, setR_same, hz 2 (by decide)]
        · rw [hρ6, setR66_ne' hi2, hρ5, setR66_ne' hi1, hρ4, setR66_ne' hi0,
              hρ3, setR66_ne' hi2, hρ2, setR66_ne' hi1, hρ1, setR66_ne' hi0]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append, List.append_nil, hρ6_eq] at hseq
  refine runs_mono ?_ hseq
  have h1_50 : ρ1 50 = W := by rw [hρ1, setR66_ne' (by decide), hW]
  have h2_55 : ρ2 55 = off := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hOff]
  rw [hJ, h1_50, h2_55]; omega

/-- Step cost of one Kitaev test step (`cosTest` or `sinTest` + `swap`). -/
def testStepCost (W m : Nat) : Nat :=
  ctrlUICRegNACost W m + 1400 * m + 300

/-- State-preserving `Stmt 65` emitter for one Kitaev test `(2 ^ j, isSin)` at `baseI = ρ 54`
    (`baseI + 1 = ρ 55`) plus `swap(baseI + 1, cWire = ρ 56)`. -/
def emitTestStep65 (isSin : Bool) : Stmt 65 :=
  let pre : Stmt 65 :=
    if isSin then
      .seq (emitQH 55 22 23 24 25)
      (.seq (emitQCNOT 55 54 22 23 24 25)
      (.seq (emitQH 54 22 23 24 25)
      (.seq (emitQCNOT 55 54 22 23 24 25)
            (emitQH 54 22 23 24 25))))
    else
      emitQH 55 22 23 24 25
  .seq pre
  (.seq emitCtrlUCall65
  (.seq (emitQH 55 22 23 24 25)
  (.seq (emitQCNOT 55 56 22 23 24 25)
        (emitQCNOT 56 55 22 23 24 25))))

theorem emitTestStep65_spec {m : Nat} {w : List OutSym}
    (isSin : Bool) (j W cWire baseI : Nat) (ρ : Regs 65) (pos : Nat)
    (hz : ZeroLt 50 ρ) (hW : ρ 50 = W) (hBI : ρ 54 = baseI) (hBI1 : ρ 55 = baseI + 1)
    (hCW : ρ 56 = cWire) (hJ : ρ 57 = j)
    (hWpos : 1 ≤ W) (hj : j ≤ jBudget W) (hc : cWire < baseI)
    (hm : baseI + ((W + kIC W) + 1 + 1) ≤ m) :
    Runs w (emitTestStep65 isSin) ρ pos ρ pos (testStepCost W m)
      (encodeQuantumGates
        ((testGates (fun K => ctrlUICRegNA (Nat.log2 K) W) (2 ^ j, isSin)).map (embedRange baseI m hm) ++
         [.cnot ⟨baseI + 1, by omega⟩ ⟨cWire, by omega⟩
             (by intro e; have := congrArg Fin.val e; simp at this; omega),
          .cnot ⟨cWire, by omega⟩ ⟨baseI + 1, by omega⟩
             (by intro e; have := congrArg Fin.val e; simp at this; omega)])) := by
  have h22 := hz 22 (by decide)
  have h23 := hz 23 (by decide)
  have h24 := hz 24 (by decide)
  have h25 := hz 25 (by decide)
  have sCtrl := emitCtrlUCall65_spec (m := m) (w := w) j W (baseI + 1) ρ pos hz hW hBI1 hJ hWpos hj (by omega)
  have sH1 := emitQH_spec (m := m) (w := w) 55 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ pos h22 h23 h24 h25 ⟨baseI + 1, by omega⟩ hBI1
  have hne1 : (⟨baseI + 1, by omega⟩ : Fin m) ≠ ⟨cWire, by omega⟩ := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  have hne2 : (⟨cWire, by omega⟩ : Fin m) ≠ ⟨baseI + 1, by omega⟩ := hne1.symm
  have sSw1 := emitQCNOT_spec (m := m) (w := w) 55 56 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ pos h22 h23 h24 h25 ⟨baseI + 1, by omega⟩ ⟨cWire, by omega⟩ hne1 hBI1 hCW
  have sSw2 := emitQCNOT_spec (m := m) (w := w) 56 55 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ pos h22 h23 h24 h25 ⟨cWire, by omega⟩ ⟨baseI + 1, by omega⟩ hne2 hCW hBI1
  cases isSin with
  | false =>
    have hseq := runs_seq sH1 (runs_seq sCtrl (runs_seq sH1 (runs_seq sSw1 sSw2)))
    rw [testGates_cos_embedRange j W baseI m hm]
    simp only [encodeQuantumGates_append, encodeQuantumGates,
      List.append_nil, List.append_assoc]
    refine runs_mono ?_ (by simpa [emitTestStep65, List.append_assoc] using hseq)
    unfold testStepCost; omega
  | true =>
    have hneI : (⟨baseI + 1, by omega⟩ : Fin m) ≠ ⟨baseI, by omega⟩ := by
      intro e; have := congrArg Fin.val e; simp at this
    have sC := emitQCNOT_spec (m := m) (w := w) 55 54 22 23 24 25
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ pos h22 h23 h24 h25 ⟨baseI + 1, by omega⟩ ⟨baseI, by omega⟩ hneI hBI1 hBI
    have sHI := emitQH_spec (m := m) (w := w) 54 22 23 24 25
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ pos h22 h23 h24 h25 ⟨baseI, by omega⟩ hBI
    have sPre := runs_seq sH1 (runs_seq sC (runs_seq sHI (runs_seq sC sHI)))
    have hseq := runs_seq sPre (runs_seq sCtrl (runs_seq sH1 (runs_seq sSw1 sSw2)))
    rw [testGates_sin_embedRange j W baseI m hm]
    simp only [encodeQuantumGates_append, encodeQuantumGates,
      List.append_nil, List.append_assoc]
    refine runs_mono ?_ (by simpa [emitTestStep65, List.append_assoc] using hseq)
    unfold testStepCost; omega

/-- Loop `rCntS` times emitting `(2 ^ j, isSin)` test + swap, advancing `rCWire` (`56`) by `rCntS`. -/
def emitTestBlockLoop65 (isSin : Bool) : Stmt 65 :=
  .whileNZ 59 (.seq (emitTestStep65 isSin) (.seq (.inc 56) (.dec 59)))

theorem emitTestBlockLoop65_spec {m : Nat} {w : List OutSym} (isSin : Bool) (j W baseI : Nat) :
    ∀ (cnt cWire : Nat) (ρ : Regs 65) (pos : Nat),
      ZeroLt 50 ρ → ρ 50 = W → ρ 54 = baseI → ρ 55 = baseI + 1 →
      ρ 56 = cWire → ρ 57 = j → ρ 59 = cnt →
      1 ≤ W → j ≤ jBudget W → (hc : cWire + cnt ≤ baseI) →
      (hm : baseI + ((W + kIC W) + 1 + 1) ≤ m) →
      Runs w (emitTestBlockLoop65 isSin) ρ pos
        (setR (setR ρ 56 (cWire + cnt)) 59 0) pos
        (cnt * (testStepCost W m + 10) + 2)
        (encodeQuantumGates (buildKAt W (List.replicate cnt (2 ^ j, isSin)) cWire baseI m
          (by simp; omega) hm))
  | 0, cWire, ρ, pos, _, _, _, _, hCW, _, hCnt, _, _, _, _ => by
    have hEq : setR (setR ρ 56 (cWire + 0)) 59 0 = ρ := by
      funext i
      by_cases hi59 : i.val = 59
      · have : i = 59 := Fin.ext hi59; subst this; simp [setR_same, hCnt]
      · by_cases hi56 : i.val = 56
        · have : i = 56 := Fin.ext hi56; subst this; rw [setR66_ne' hi59, setR_same, hCW]; omega
        · rw [setR66_ne' hi59, setR66_ne' hi56]
    rw [hEq]
    exact ⟨2, by omega, by simpa [emitTestBlockLoop65, buildKAt, encodeQuantumGates] using Exec.whileZ (w := w) hCnt⟩
  | cnt + 1, cWire, ρ, pos, hz, hW, hBI, hBI1, hCW, hJ, hCnt, hWpos, hj, hc, hm => by
    have s1 := emitTestStep65_spec (m := m) (w := w) isSin j W cWire baseI ρ pos hz hW hBI hBI1 hCW hJ hWpos hj (by omega) hm
    have s2 := runs_inc (w := w) 56 ρ pos
    obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 56 (ρ 56 + 1) := ⟨_, rfl⟩; rw [← hρ1] at s2
    have s3 := runs_dec (w := w) 59 ρ1 pos
    obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 59 (ρ1 59 - 1) := ⟨_, rfl⟩; rw [← hρ2] at s3
    have h2_z : ZeroLt 50 ρ2 := fun i hi => by
      rw [hρ2, setR66_ne' (by omega), hρ1, setR66_ne' (by omega)]; exact hz i hi
    have h2_50 : ρ2 50 = W := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hW]
    have h2_54 : ρ2 54 = baseI := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hBI]
    have h2_55 : ρ2 55 = baseI + 1 := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hBI1]
    have h2_56 : ρ2 56 = cWire + 1 := by rw [hρ2, setR66_ne' (by decide), hρ1, setR_same, hCW]
    have h2_57 : ρ2 57 = j := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hJ]
    have h2_59 : ρ2 59 = cnt := by rw [hρ2, setR_same, hρ1, setR66_ne' (by decide), hCnt]; omega
    have ih := emitTestBlockLoop65_spec (m := m) (w := w) isSin j W baseI cnt (cWire + 1) ρ2 pos
      h2_z h2_50 h2_54 h2_55 h2_56 h2_57 h2_59 hWpos hj (by omega) hm
    have hbody := runs_seq s1 (runs_seq s2 s3)
    simp only [List.append_nil] at hbody
    obtain ⟨n1, hn1, e1⟩ := hbody
    obtain ⟨n2, hn2, e2⟩ := ih
    have hEq : setR (setR ρ2 56 (cWire + 1 + cnt)) 59 0 = setR (setR ρ 56 (cWire + (cnt + 1))) 59 0 := by
      funext i
      by_cases hi59 : i.val = 59
      · have : i = 59 := Fin.ext hi59; subst this; simp [setR_same]
      · by_cases hi56 : i.val = 56
        · have : i = 56 := Fin.ext hi56; subst this; rw [setR66_ne' hi59, setR_same, setR66_ne' hi59, setR_same]; omega
        · rw [setR66_ne' hi59, setR66_ne' hi56, setR66_ne' hi59, setR66_ne' hi56, hρ2, setR66_ne' hi59, hρ1, setR66_ne' hi56]
    rw [hEq] at e2
    have hmul : (cnt + 1) * (testStepCost W m + 10) + 2 =
        cnt * (testStepCost W m + 10) + 2 + (testStepCost W m + 10) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hout : encodeQuantumGates (buildKAt W (List.replicate (cnt + 1) (2 ^ j, isSin)) cWire baseI m (by simp; omega) hm) =
        encodeQuantumGates ((testGates (fun K => ctrlUICRegNA (Nat.log2 K) W) (2 ^ j, isSin)).map (embedRange baseI m hm) ++
          [.cnot ⟨baseI + 1, by omega⟩ ⟨cWire, by omega⟩ (by intro e; have := congrArg Fin.val e; simp at this; omega),
           .cnot ⟨cWire, by omega⟩ ⟨baseI + 1, by omega⟩ (by intro e; have := congrArg Fin.val e; simp at this; omega)]) ++
        encodeQuantumGates (buildKAt W (List.replicate cnt (2 ^ j, isSin)) (cWire + 1) baseI m (by simp; omega) hm) := by
      simp only [List.replicate_succ, buildKAt, encodeQuantumGates_append, List.append_assoc]
    rw [hout]
    exact ⟨n1 + n2 + 4, by omega, by simpa [emitTestBlockLoop65] using Exec.whileS (by rw [hCnt]; omega) e1 e2⟩

/-- Emit `S` copies of `(2 ^ j, isSin)` test + swap, advancing `rCWire` (`56`) by `S` (keeping `rCntS = 0`). -/
def emitTestBlock65 (isSin : Bool) : Stmt 65 :=
  .seq (addCopies 52 59 16 1) (emitTestBlockLoop65 isSin)

theorem emitTestBlock65_spec {m : Nat} {w : List OutSym} (isSin : Bool)
    (j W S cWire baseI : Nat) (ρ : Regs 65) (pos : Nat)
    (hz : ZeroLt 50 ρ) (hW : ρ 50 = W) (hS : ρ 52 = S) (hBI : ρ 54 = baseI) (hBI1 : ρ 55 = baseI + 1)
    (hCW : ρ 56 = cWire) (hJ : ρ 57 = j) (hCntS : ρ 59 = 0)
    (hWpos : 1 ≤ W) (hj : j ≤ jBudget W) (hc : cWire + S ≤ baseI)
    (hm : baseI + ((W + kIC W) + 1 + 1) ≤ m) :
    Runs w (emitTestBlock65 isSin) ρ pos
      (setR ρ 56 (cWire + S)) pos
      (S * (testStepCost W m + 10) + 16 * S + 15)
      (encodeQuantumGates (buildKAt W (List.replicate S (2 ^ j, isSin)) cWire baseI m
        (by simp; omega) hm)) := by
  have s1 := addCopies_spec (w := w) (k := 65) 52 59 16 (by decide) (by decide) (by decide) 1 ρ pos (hz 16 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 59 (ρ 59 + 1 * ρ 52) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_z : ZeroLt 50 ρ1 := fun i hi => by rw [hρ1, setR66_ne' (by omega)]; exact hz i hi
  have h1_50 : ρ1 50 = W := by rw [hρ1, setR66_ne' (by decide), hW]
  have h1_54 : ρ1 54 = baseI := by rw [hρ1, setR66_ne' (by decide), hBI]
  have h1_55 : ρ1 55 = baseI + 1 := by rw [hρ1, setR66_ne' (by decide), hBI1]
  have h1_56 : ρ1 56 = cWire := by rw [hρ1, setR66_ne' (by decide), hCW]
  have h1_57 : ρ1 57 = j := by rw [hρ1, setR66_ne' (by decide), hJ]
  have h1_59 : ρ1 59 = S := by rw [hρ1, setR_same, hCntS, hS]; omega
  have s2 := emitTestBlockLoop65_spec (m := m) (w := w) isSin j W baseI S cWire ρ1 pos
    h1_z h1_50 h1_54 h1_55 h1_56 h1_57 h1_59 hWpos hj hc hm
  have hEq : setR (setR ρ1 56 (cWire + S)) 59 0 = setR ρ 56 (cWire + S) := by
    funext i
    by_cases hi59 : i.val = 59
    · have : i = 59 := Fin.ext hi59; subst this; rw [setR_same, setR66_ne' (by decide), hCntS]
    · by_cases hi56 : i.val = 56
      · have : i = 56 := Fin.ext hi56; subst this; rw [setR66_ne' hi59, setR_same, setR_same]
      · rw [setR66_ne' hi59, setR66_ne' hi56, setR66_ne' hi56, hρ1, setR66_ne' hi59]
  rw [hEq] at s2
  have hseq := runs_seq s1 s2
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  rw [hS]; omega

/-- Loop `rCntL` (`58`) times emitting cos-block then sin-block for `j = ρ 57`, incrementing `j`. -/
def emitKitBlocks65 : Stmt 65 :=
  .whileNZ 58 (.seq (emitTestBlock65 false) (.seq (emitTestBlock65 true) (.seq (.inc 57) (.dec 58))))

theorem emitKitBlocks65_spec {m : Nat} {w : List OutSym} (W S baseI : Nat) :
    ∀ (remL j0 cWire : Nat) (ρ : Regs 65) (pos : Nat),
      ZeroLt 50 ρ → ρ 50 = W → ρ 52 = S → ρ 54 = baseI → ρ 55 = baseI + 1 →
      ρ 56 = cWire → ρ 57 = j0 → ρ 58 = remL → ρ 59 = 0 →
      1 ≤ W → j0 + remL ≤ jBudget W + 1 → (hc : cWire + 2 * remL * S ≤ baseI) →
      (hm : baseI + ((W + kIC W) + 1 + 1) ≤ m) →
      Runs w emitKitBlocks65 ρ pos
        (setR (setR (setR ρ 56 (cWire + 2 * remL * S)) 57 (j0 + remL)) 58 0) pos
        (remL * (2 * (S * (testStepCost W m + 10) + 16 * S + 15) + 10) + 2)
        (encodeQuantumGates (buildKAt W (schedTs S (kitBlocks j0 remL)) cWire baseI m
          (by rw [schedTs_length, kitBlocks_length]; omega) hm))
  | 0, j0, cWire, ρ, pos, _, _, _, _, _, hCW, hJ, hCntL, _, _, _, _, _ => by
    have hEq : setR (setR (setR ρ 56 (cWire + 2 * 0 * S)) 57 (j0 + 0)) 58 0 = ρ := by
      funext i
      by_cases hi58 : i.val = 58
      · have : i = 58 := Fin.ext hi58; subst this; simp [setR_same, hCntL]
      · by_cases hi57 : i.val = 57
        · have : i = 57 := Fin.ext hi57; subst this; rw [setR66_ne' hi58, setR_same, hJ]; omega
        · by_cases hi56 : i.val = 56
          · have : i = 56 := Fin.ext hi56; subst this; rw [setR66_ne' hi58, setR66_ne' hi57, setR_same, hCW]; omega
          · rw [setR66_ne' hi58, setR66_ne' hi57, setR66_ne' hi56]
    rw [hEq]
    exact ⟨2, by omega, by simpa [emitKitBlocks65, kitBlocks, schedTs, buildKAt, encodeQuantumGates] using Exec.whileZ (w := w) hCntL⟩
  | remL + 1, j0, cWire, ρ, pos, hz, hW, hS, hBI, hBI1, hCW, hJ, hCntL, hCntS, hWpos, hj, hc, hm => by
    have hc_split : 2 * (remL + 1) * S = S + S + 2 * remL * S := by
      rw [Nat.mul_add, Nat.add_mul]; omega
    have s1 := emitTestBlock65_spec (m := m) (w := w) false j0 W S cWire baseI ρ pos
      hz hW hS hBI hBI1 hCW hJ hCntS hWpos (by omega) (by omega) hm
    obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 56 (cWire + S) := ⟨_, rfl⟩; rw [← hρ1] at s1
    have h1_z : ZeroLt 50 ρ1 := fun i hi => by rw [hρ1, setR66_ne' (by omega)]; exact hz i hi
    have h1_50 : ρ1 50 = W := by rw [hρ1, setR66_ne' (by decide), hW]
    have h1_52 : ρ1 52 = S := by rw [hρ1, setR66_ne' (by decide), hS]
    have h1_54 : ρ1 54 = baseI := by rw [hρ1, setR66_ne' (by decide), hBI]
    have h1_55 : ρ1 55 = baseI + 1 := by rw [hρ1, setR66_ne' (by decide), hBI1]
    have h1_56 : ρ1 56 = cWire + S := by rw [hρ1, setR_same]
    have h1_57 : ρ1 57 = j0 := by rw [hρ1, setR66_ne' (by decide), hJ]
    have h1_58 : ρ1 58 = remL + 1 := by rw [hρ1, setR66_ne' (by decide), hCntL]
    have h1_59 : ρ1 59 = 0 := by rw [hρ1, setR66_ne' (by decide), hCntS]
    have s2 := emitTestBlock65_spec (m := m) (w := w) true j0 W S (cWire + S) baseI ρ1 pos
      h1_z h1_50 h1_52 h1_54 h1_55 h1_56 h1_57 h1_59 hWpos (by omega) (by omega) hm
    obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 56 (cWire + S + S) := ⟨_, rfl⟩; rw [← hρ2] at s2
    have s3 := runs_inc (w := w) 57 ρ2 pos
    obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 57 (ρ2 57 + 1) := ⟨_, rfl⟩; rw [← hρ3] at s3
    have s4 := runs_dec (w := w) 58 ρ3 pos
    obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 58 (ρ3 58 - 1) := ⟨_, rfl⟩; rw [← hρ4] at s4
    have h4_z : ZeroLt 50 ρ4 := fun i hi => by
      rw [hρ4, setR66_ne' (by omega), hρ3, setR66_ne' (by omega), hρ2, setR66_ne' (by omega)]; exact h1_z i hi
    have h4_50 : ρ4 50 = W := by rw [hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), h1_50]
    have h4_52 : ρ4 52 = S := by rw [hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), h1_52]
    have h4_54 : ρ4 54 = baseI := by rw [hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), h1_54]
    have h4_55 : ρ4 55 = baseI + 1 := by rw [hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), h1_55]
    have h4_56 : ρ4 56 = cWire + S + S := by rw [hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR_same]
    have h4_57 : ρ4 57 = j0 + 1 := by rw [hρ4, setR66_ne' (by decide), hρ3, setR_same, hρ2, setR66_ne' (by decide), h1_57]
    have h4_58 : ρ4 58 = remL := by rw [hρ4, setR_same, hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), h1_58]; omega
    have h4_59 : ρ4 59 = 0 := by rw [hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), h1_59]
    have ih := emitKitBlocks65_spec (m := m) (w := w) W S baseI remL (j0 + 1) (cWire + S + S) ρ4 pos
      h4_z h4_50 h4_52 h4_54 h4_55 h4_56 h4_57 h4_58 h4_59 hWpos (by omega) (by omega) hm
    have hbody := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
    simp only [List.append_nil] at hbody
    obtain ⟨n1, hn1, e1⟩ := hbody
    obtain ⟨n2, hn2, e2⟩ := ih
    have hEq : setR (setR (setR ρ4 56 (cWire + S + S + 2 * remL * S)) 57 (j0 + 1 + remL)) 58 0 =
        setR (setR (setR ρ 56 (cWire + 2 * (remL + 1) * S)) 57 (j0 + (remL + 1))) 58 0 := by
      funext i
      by_cases hi58 : i.val = 58
      · have : i = 58 := Fin.ext hi58; subst this; simp [setR_same]
      · by_cases hi57 : i.val = 57
        · have : i = 57 := Fin.ext hi57; subst this; rw [setR66_ne' hi58, setR_same, setR66_ne' hi58, setR_same]; omega
        · by_cases hi56 : i.val = 56
          · have : i = 56 := Fin.ext hi56; subst this; rw [setR66_ne' hi58, setR66_ne' hi57, setR_same, setR66_ne' hi58, setR66_ne' hi57, setR_same]; omega
          · rw [setR66_ne' hi58, setR66_ne' hi57, setR66_ne' hi56, setR66_ne' hi58, setR66_ne' hi57, setR66_ne' hi56, hρ4, setR66_ne' hi58, hρ3, setR66_ne' hi57, hρ2, setR66_ne' hi56, hρ1, setR66_ne' hi56]
    rw [hEq] at e2
    have hmul : (remL + 1) * (2 * (S * (testStepCost W m + 10) + 16 * S + 15) + 10) + 2 =
        remL * (2 * (S * (testStepCost W m + 10) + 16 * S + 15) + 10) + 2 +
        (2 * (S * (testStepCost W m + 10) + 16 * S + 15) + 10) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hout : encodeQuantumGates (buildKAt W (schedTs S (kitBlocks j0 (remL + 1))) cWire baseI m
          (by rw [schedTs_length, kitBlocks_length]; omega) hm) =
        encodeQuantumGates (buildKAt W (List.replicate S (2 ^ j0, false)) cWire baseI m (by simp; omega) hm) ++
        encodeQuantumGates (buildKAt W (List.replicate S (2 ^ j0, true)) (cWire + S) baseI m (by simp; omega) hm) ++
        encodeQuantumGates (buildKAt W (schedTs S (kitBlocks (j0 + 1) remL)) (cWire + S + S) baseI m
          (by rw [schedTs_length, kitBlocks_length]; omega) hm) := by
      simp only [schedTs_kitBlocks_succ]
      rw [buildKAt_append, buildKAt_append]
      simp only [List.length_append, List.length_replicate, encodeQuantumGates_append, List.append_assoc, Nat.add_assoc]
    rw [hout]
    exact ⟨n1 + n2 + 4, by omega, by simpa [emitKitBlocks65, List.append_assoc] using Exec.whileS (by rw [hCntL]; omega) e1 e2⟩

/-- State-preserving `Stmt 65` emitter for `hRangeGates m (baseI + 1 + icAb W) W _`,
    where `ρ 50 = W` and `ρ 55 = baseI + 1`. Uses `loadICAddrs49` to compute `icAb W`. -/
def emitHadamardA65 : Stmt 65 :=
  .seq (addCopies 50 1 16 1)
  (.seq (liftStmt h49_le_65 loadICAddrs49)
  (.seq (addCopies 55 20 16 1)
  (.seq (addCopies 8 20 16 1)
  (.seq (addCopies 50 21 16 1)
  (.seq (emitHRange 21 20 22 23 24 25)
  (.seq (zeroReg 20)
  (.seq (liftStmt h49_le_65 zeroICAddrs49)
        (zeroReg 1))))))))

theorem emitHadamardA65_spec {m : Nat} {w : List OutSym}
    (W baseI : Nat) (ρ : Regs 65) (pos : Nat)
    (hz : ZeroLt 50 ρ) (hW : ρ 50 = W) (hBI1 : ρ 55 = baseI + 1)
    (hWpos : 1 ≤ W) (hm : baseI + ((W + kIC W) + 1 + 1) ≤ m) :
    Runs w emitHadamardA65 ρ pos ρ pos
      ((W + 1) * (496 * (W + 1) + 96 * m + 304) + W * (96 * m + 17) + 1800 * m + 1100)
      (encodeQuantumGates (hRangeGates m (baseI + 1 + icAb W) W (by unfold icAb; unfold kIC at hm; omega))) := by
  have hW_le : W ≤ m := by omega
  have hBI1_le : baseI + 1 ≤ m := by omega
  have hAb_le : icAb W ≤ m := by unfold icAb; unfold kIC at hm; omega
  have hEnd_le : baseI + 1 + icAb W + W ≤ m := by unfold icAb; unfold kIC at hm; omega
  have s1 := addCopies_spec (w := w) (k := 65) 50 1 16 (by decide) (by decide) (by decide) 1 ρ pos (hz 16 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 1 (ρ 1 + 1 * ρ 50) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_0 : ρ1 0 = 0 := by rw [hρ1, setR66_ne' (by decide), hz 0 (by decide)]
  have h1_1 : ρ1 1 = W := by rw [hρ1, setR_same, hz 1 (by decide), hW]; omega
  have h1_2 : ρ1 2 = 0 := by rw [hρ1, setR66_ne' (by decide), hz 2 (by decide)]
  have h1_3 : ρ1 3 = 0 := by rw [hρ1, setR66_ne' (by decide), hz 3 (by decide)]
  have h1_z4 : ZeroFrom 4 (fun i : Fin 50 => ρ1 (liftReg h49_le_65 i)) := fun i hi => by
    dsimp only; have hv : (liftReg h49_le_65 i).val = i.val := rfl
    rw [hρ1, setR66_ne' (by rw [hv]; omega)]; exact hz (liftReg h49_le_65 i) (by rw [hv]; omega)
  obtain ⟨σ2, hF2, hz2, s2'⟩ := loadICAddrs49_spec (m := m) (w := w) 0 W 0
    (fun i => ρ1 (liftReg h49_le_65 i)) pos h1_0 h1_1 h1_2 h1_3 h1_z4 hWpos (by omega)
  have s2 := runs_liftStmt h49_le_65 s2'
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = patchLo h49_le_65 ρ1 σ2 := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_hi : ∀ j : Fin 66, 50 ≤ j.val → ρ2 j = ρ j := fun j hj => by
    rw [hρ2, patchLo_hi h49_le_65 ρ1 σ2 j hj, hρ1, setR66_ne' (by omega)]
  have h2_lo : ∀ i : Fin 50, ρ2 (liftReg h49_le_65 i) = σ2 i := fun i => by
    rw [hρ2, patchLo_lo]
  have h2_z12 : ∀ j : Fin 66, 12 ≤ j.val → j.val < 50 → ρ2 j = 0 := fun j hj1 hj2 => by
    have := h2_lo ⟨j.val, hj2⟩; exact Eq.trans this (hz2 ⟨j.val, hj2⟩ hj1)
  have h2_8 : ρ2 8 = icAb W := by
    have hF8 := hF2.2.2.2.2.2.2.2.2.1
    have h8 : ρ2 8 = σ2 8 := h2_lo 8
    rw [h8, hF8]; omega
  have s3 := addCopies_spec (w := w) (k := 65) 55 20 16 (by decide) (by decide) (by decide) 1 ρ2 pos (h2_z12 16 (by decide) (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 20 (ρ2 20 + 1 * ρ2 55) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_16 : ρ3 16 = 0 := by rw [hρ3, setR66_ne' (by decide), h2_z12 16 (by decide) (by decide)]
  have h3_8 : ρ3 8 = icAb W := by rw [hρ3, setR66_ne' (by decide), h2_8]
  have h3_20 : ρ3 20 = baseI + 1 := by
    rw [hρ3, setR_same, h2_z12 20 (by decide) (by decide), h2_hi 55 (by decide), hBI1]; omega
  have s4 := addCopies_spec (w := w) (k := 65) 8 20 16 (by decide) (by decide) (by decide) 1 ρ3 pos h3_16
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 20 (ρ3 20 + 1 * ρ3 8) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_16 : ρ4 16 = 0 := by rw [hρ4, setR66_ne' (by decide), h3_16]
  have h4_20 : ρ4 20 = baseI + 1 + icAb W := by rw [hρ4, setR_same, h3_20, h3_8]; omega
  have h4_50 : ρ4 50 = W := by rw [hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), h2_hi 50 (by decide), hW]
  have s5 := addCopies_spec (w := w) (k := 65) 50 21 16 (by decide) (by decide) (by decide) 1 ρ4 pos h4_16
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 21 (ρ4 21 + 1 * ρ4 50) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h5_21 : ρ5 21 = W := by
    rw [hρ5, setR_same, h4_50, hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), h2_z12 21 (by decide) (by decide)]; omega
  have h5_20 : ρ5 20 = baseI + 1 + icAb W := by rw [hρ5, setR66_ne' (by decide), h4_20]
  have h5_22 : ρ5 22 = 0 := by rw [hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), h2_z12 22 (by decide) (by decide)]
  have h5_23 : ρ5 23 = 0 := by rw [hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), h2_z12 23 (by decide) (by decide)]
  have h5_24 : ρ5 24 = 0 := by rw [hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), h2_z12 24 (by decide) (by decide)]
  have h5_25 : ρ5 25 = 0 := by rw [hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), h2_z12 25 (by decide) (by decide)]
  have s6 := emitHRange_spec (m := m) (w := w) 21 20 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    W (baseI + 1 + icAb W) (by unfold icAb; unfold kIC at hm; omega) ρ5 pos
    h5_21 h5_20 h5_22 h5_23 h5_24 h5_25
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR (setR ρ5 20 (baseI + 1 + icAb W + W)) 21 0 := ⟨_, rfl⟩; rw [← hρ6] at s6
  have h6_20 : ρ6 20 = baseI + 1 + icAb W + W := by rw [hρ6, setR66_ne' (by decide), setR_same]
  have s7 := zeroReg_spec (w := w) 20 (baseI + 1 + icAb W + W) ρ6 pos h6_20
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 20 0 := ⟨_, rfl⟩; rw [← hρ7] at s7
  have h7_eq_ρ2 : ρ7 = ρ2 := by
    funext i
    by_cases hi20 : i.val = 20
    · have : i = 20 := Fin.ext hi20; subst this
      rw [hρ7, setR_same, h2_z12 20 (by decide) (by decide)]
    · by_cases hi21 : i.val = 21
      · have : i = 21 := Fin.ext hi21; subst this
        rw [hρ7, setR66_ne' hi20, hρ6, setR_same, h2_z12 21 (by decide) (by decide)]
      · rw [hρ7, setR66_ne' hi20, hρ6, setR66_ne' hi21, setR66_ne' hi20, hρ5, setR66_ne' hi21,
            hρ4, setR66_ne' hi20, hρ3, setR66_ne' hi20]
  rw [h7_eq_ρ2] at s7
  have s8' := zeroICAddrs49_spec (m := m) (w := w) 0 W 0
    (fun i => ρ2 (liftReg h49_le_65 i)) (fun i => ρ1 (liftReg h49_le_65 i)) pos
    (by simpa [h2_lo] using hF2) (by simpa [h2_lo] using hz2)
    h1_0 h1_1 h1_2 h1_3 h1_z4 hWpos (by omega)
  have s8 := runs_liftStmt h49_le_65 s8'
  have h8_eq_ρ1 : patchLo h49_le_65 ρ2 (fun i => ρ1 (liftReg h49_le_65 i)) = ρ1 := by
    funext j; unfold patchLo; split
    · rfl
    · next hj => rw [hρ2, patchLo_hi h49_le_65 ρ1 σ2 j (by omega)]
  rw [h8_eq_ρ1] at s8
  have s9 := zeroReg_spec (w := w) 1 W ρ1 pos h1_1
  have h9_eq_ρ : setR ρ1 1 0 = ρ := by
    funext j
    by_cases hj1 : j.val = 1
    · have : j = 1 := Fin.ext hj1; subst this; rw [setR_same, hz 1 (by decide)]
    · rw [setR66_ne' hj1, hρ1, setR66_ne' hj1]
  rw [h9_eq_ρ] at s9
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9)))))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  have hH_le : W * (96 * (baseI + 1 + icAb W + W) + 17) ≤ W * (96 * m + 17) :=
    Nat.mul_le_mul_left W (by omega)
  rw [hW, h2_hi 55 (by decide), hBI1, h3_8, h4_50]; omega

/-- Step cost of `emitBaseSelectAt65` for parameters `(W, L, S)` inside `m` total wires. -/
def baseSelectCost (W L S m : Nat) : Nat :=
  L * (2 * (S * (testStepCost W m + 10) + 16 * S + 15) + 10) +
  (W + 1) * (496 * (W + 1) + 96 * m + 304) + W * (96 * m + 17) +
  L * (32 * S + 30) + 2400 * m + 1400

/-- State-preserving `Stmt 65` emitter for `(baseSelectCircuitNA W L S).map (embedRange off m hm)`
    from `(ρ 50 = W, ρ 51 = L, ρ 52 = S, ρ 53 = off, ρ 54..59 = 0, ZeroLt 50 ρ)`.
    Registers `60..65` are completely untouched. -/
def emitBaseSelectAt65 : Stmt 65 :=
  .seq (addCopies 51 20 16 1)
  (.seq (addMulLoop 20 52 54 16 2)
  (.seq (addCopies 53 54 16 1)
  (.seq (addLin 54 55 16 1 1)
  (.seq emitHadamardA65
  (.seq (addCopies 53 56 16 1)
  (.seq (addCopies 51 58 16 1)
  (.seq emitKitBlocks65
  (.seq (zeroReg 57)
  (.seq (zeroReg 56)
  (.seq (zeroReg 55)
        (zeroReg 54)))))))))))

theorem emitBaseSelectAt65_spec {m : Nat} {w : List OutSym}
    (W L S off : Nat) (ρ : Regs 65) (pos : Nat)
    (hz : ZeroLt 50 ρ) (hW : ρ 50 = W) (hL : ρ 51 = L) (hS : ρ 52 = S) (hOff : ρ 53 = off)
    (h54 : ρ 54 = 0) (h55 : ρ 55 = 0) (h56 : ρ 56 = 0)
    (h57 : ρ 57 = 0) (h58 : ρ 58 = 0) (h59 : ρ 59 = 0)
    (hWpos : 1 ≤ W) (hL_le : L ≤ jBudget W + 1)
    (hm : off + step1WiresNA W L S ≤ m) :
    Runs w emitBaseSelectAt65 ρ pos ρ pos (baseSelectCost W L S m)
      (encodeQuantumGates ((baseSelectCircuitNA W L S).map (embedRange off m hm))) := by
  have hlen : (kitSched S L).length = 2 * L * S := kitSched_length S L
  have hm' : off + ((W + kIC W) + 1 + 1 + 2 * L * S) ≤ m := by
    unfold step1WiresNA at hm; rw [hlen] at hm; exact hm
  have hL_m : L ≤ 4 * m := by unfold jBudget at hL_le; omega
  have hOff_m : off ≤ m := by omega
  have hBI_m : off + 2 * L * S ≤ m := by omega
  have s1 := addCopies_spec (w := w) (k := 65) 51 20 16 (by decide) (by decide) (by decide) 1 ρ pos (hz 16 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 20 (ρ 20 + 1 * ρ 51) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_20 : ρ1 20 = L := by rw [hρ1, setR_same, hz 20 (by decide), hL]; omega
  have h1_16 : ρ1 16 = 0 := by rw [hρ1, setR66_ne' (by decide), hz 16 (by decide)]
  have h1_52 : ρ1 52 = S := by rw [hρ1, setR66_ne' (by decide), hS]
  have s2 := addMulLoop_spec (w := w) (k := 65) 20 52 54 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 2 L ρ1 pos h1_20 h1_16
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR (setR ρ1 20 0) 54 (ρ1 54 + 2 * L * ρ1 52) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_z : ZeroLt 50 ρ2 := fun i hi => by
    by_cases hi20 : i.val = 20
    · have : i = 20 := Fin.ext hi20; subst this; rw [hρ2, setR66_ne' (by decide), setR_same]
    · rw [hρ2, setR66_ne' (by omega), setR66_ne' hi20, hρ1, setR66_ne' hi20]; exact hz i hi
  have h2_54 : ρ2 54 = 2 * L * S := by
    rw [hρ2, setR_same, h1_52, hρ1, setR66_ne' (by decide), h54]; omega
  have h2_53 : ρ2 53 = off := by
    rw [hρ2, setR66_ne' (by decide), setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hOff]
  have s3 := addCopies_spec (w := w) (k := 65) 53 54 16 (by decide) (by decide) (by decide) 1 ρ2 pos (h2_z 16 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 54 (ρ2 54 + 1 * ρ2 53) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_z : ZeroLt 50 ρ3 := fun i hi => by rw [hρ3, setR66_ne' (by omega)]; exact h2_z i hi
  have h3_54 : ρ3 54 = off + 2 * L * S := by rw [hρ3, setR_same, h2_54, h2_53]; omega
  have s4 := addLin_spec (w := w) (k := 65) 54 55 16 (by decide) (by decide) (by decide) 1 1 ρ3 pos (h3_z 16 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 55 (ρ3 55 + 1 * ρ3 54 + 1) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_z : ZeroLt 50 ρ4 := fun i hi => by rw [hρ4, setR66_ne' (by omega)]; exact h3_z i hi
  have h4_50 : ρ4 50 = W := by
    rw [hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hW]
  have h4_51 : ρ4 51 = L := by
    rw [hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hL]
  have h4_52 : ρ4 52 = S := by
    rw [hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hS]
  have h4_53 : ρ4 53 = off := by
    rw [hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), h2_53]
  have h4_54 : ρ4 54 = off + 2 * L * S := by rw [hρ4, setR66_ne' (by decide), h3_54]
  have h4_55 : ρ4 55 = off + 2 * L * S + 1 := by
    rw [hρ4, setR_same, h3_54, hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h55]; omega
  have s5 := emitHadamardA65_spec (m := m) (w := w) W (off + 2 * L * S) ρ4 pos h4_z h4_50 h4_55 hWpos (by omega)
  have s6 := addCopies_spec (w := w) (k := 65) 53 56 16 (by decide) (by decide) (by decide) 1 ρ4 pos (h4_z 16 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ4 56 (ρ4 56 + 1 * ρ4 53) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have h6_z : ZeroLt 50 ρ6 := fun i hi => by rw [hρ6, setR66_ne' (by omega)]; exact h4_z i hi
  have h6_51 : ρ6 51 = L := by rw [hρ6, setR66_ne' (by decide), h4_51]
  have s7 := addCopies_spec (w := w) (k := 65) 51 58 16 (by decide) (by decide) (by decide) 1 ρ6 pos (h6_z 16 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 58 (ρ6 58 + 1 * ρ6 51) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have h7_z : ZeroLt 50 ρ7 := fun i hi => by rw [hρ7, setR66_ne' (by omega)]; exact h6_z i hi
  have h7_50 : ρ7 50 = W := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), h4_50]
  have h7_52 : ρ7 52 = S := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), h4_52]
  have h7_54 : ρ7 54 = off + 2 * L * S := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), h4_54]
  have h7_55 : ρ7 55 = off + 2 * L * S + 1 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), h4_55]
  have h7_56 : ρ7 56 = off := by
    rw [hρ7, setR66_ne' (by decide), hρ6, setR_same, h4_53, hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide),
        hρ2, setR66_ne' (by decide), setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h56]; omega
  have h7_57 : ρ7 57 = 0 := by
    rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide),
        hρ2, setR66_ne' (by decide), setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h57]
  have h7_58 : ρ7 58 = L := by
    rw [hρ7, setR_same, h6_51, hρ6, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide),
        hρ2, setR66_ne' (by decide), setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h58]; omega
  have h7_59 : ρ7 59 = 0 := by
    rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide),
        hρ2, setR66_ne' (by decide), setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h59]
  have s8 := emitKitBlocks65_spec (m := m) (w := w) W S (off + 2 * L * S) L 0 off ρ7 pos
    h7_z h7_50 h7_52 h7_54 h7_55 h7_56 h7_57 h7_58 h7_59 hWpos (by omega) (Nat.le_refl _) (by omega)
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR (setR (setR ρ7 56 (off + 2 * L * S)) 57 (0 + L)) 58 0 := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h8_57 : ρ8 57 = L := by rw [hρ8, setR66_ne' (by decide), setR_same]; omega
  have h8_56 : ρ8 56 = off + 2 * L * S := by rw [hρ8, setR66_ne' (by decide), setR66_ne' (by decide), setR_same]
  have h8_55 : ρ8 55 = off + 2 * L * S + 1 := by rw [hρ8, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h7_55]
  have h8_54 : ρ8 54 = off + 2 * L * S := by rw [hρ8, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h7_54]
  have s9 := zeroReg_spec (w := w) 57 L ρ8 pos h8_57
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 57 0 := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := zeroReg_spec (w := w) 56 (off + 2 * L * S) ρ9 pos (by rw [hρ9, setR66_ne' (by decide), h8_56])
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 56 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := zeroReg_spec (w := w) 55 (off + 2 * L * S + 1) ρ10 pos (by rw [hρ10, setR66_ne' (by decide), hρ9, setR66_ne' (by decide), h8_55])
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 55 0 := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 := zeroReg_spec (w := w) 54 (off + 2 * L * S) ρ11 pos (by rw [hρ11, setR66_ne' (by decide), hρ10, setR66_ne' (by decide), hρ9, setR66_ne' (by decide), h8_54])
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 54 0 := ⟨_, rfl⟩; rw [← hρ12] at s12
  have hρ12_eq : ρ12 = ρ := by
    funext i
    by_cases hi20 : i.val = 20
    · have : i = 20 := Fin.ext hi20; subst this
      rw [hρ12, setR66_ne' (by decide), hρ11, setR66_ne' (by decide), hρ10, setR66_ne' (by decide),
          hρ9, setR66_ne' (by decide), hρ8, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide),
          h7_z 20 (by decide), hz 20 (by decide)]
    · by_cases hi54 : i.val = 54
      · have : i = 54 := Fin.ext hi54; subst this; rw [hρ12, setR_same, h54]
      · by_cases hi55 : i.val = 55
        · have : i = 55 := Fin.ext hi55; subst this; rw [hρ12, setR66_ne' hi54, hρ11, setR_same, h55]
        · by_cases hi56 : i.val = 56
          · have : i = 56 := Fin.ext hi56; subst this; rw [hρ12, setR66_ne' hi54, hρ11, setR66_ne' hi55, hρ10, setR_same, h56]
          · by_cases hi57 : i.val = 57
            · have : i = 57 := Fin.ext hi57; subst this; rw [hρ12, setR66_ne' hi54, hρ11, setR66_ne' hi55, hρ10, setR66_ne' hi56, hρ9, setR_same, h57]
            · by_cases hi58 : i.val = 58
              · have : i = 58 := Fin.ext hi58; subst this
                rw [hρ12, setR66_ne' hi54, hρ11, setR66_ne' hi55, hρ10, setR66_ne' hi56, hρ9, setR66_ne' hi57, hρ8, setR_same, h58]
              · rw [hρ12, setR66_ne' hi54, hρ11, setR66_ne' hi55, hρ10, setR66_ne' hi56, hρ9, setR66_ne' hi57,
                    hρ8, setR66_ne' hi58, setR66_ne' hi57, setR66_ne' hi56, hρ7, setR66_ne' hi58,
                    hρ6, setR66_ne' hi56, hρ4, setR66_ne' hi55, hρ3, setR66_ne' hi54,
                    hρ2, setR66_ne' hi54, setR66_ne' hi20, hρ1, setR66_ne' hi20]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12))))))))))
  simp only [List.nil_append, List.append_nil, hρ12_eq] at hseq
  have hout : encodeQuantumGates ((baseSelectCircuitNA W L S).map (embedRange off m hm)) =
      encodeQuantumGates (hRangeGates m (off + 2 * L * S + 1 + icAb W) W (by unfold icAb; unfold kIC at hm'; omega)) ++
      encodeQuantumGates (buildKAt W (schedTs S (kitBlocks 0 L)) off (off + 2 * L * S) m
        (by rw [schedTs_length, kitBlocks_length]; omega) (by omega)) := by
    unfold baseSelectCircuitNA
    rw [List.map_append, encodeQuantumGates_append]
    congr 1
    · rw [hadamardA_embedRange W (kitSched S L).length off m hm]
      simp only [hlen]
    · rw [buildK_embedRange_eq_buildKAt W (kitSched S L) off m hm]
      unfold kitSched
      simp only [schedTs_length, kitBlocks_length]
  rw [hout]
  refine runs_mono ?_ hseq
  unfold baseSelectCost
  rw [hL, h1_52, h2_53, h3_54, h4_53, h6_51]
  have hmul : L * (2 * (16 * S + 10) + 10) = L * (32 * S + 30) := by congr 1; omega
  omega

/-! ## Part 3: `Stmt 65` Emitters for `kRunCircuitNA` -/

/-- Compute `step1WiresNA W L S = (W + kIC W) + 1 + 1 + 2 * L * S` into register `61` (`rStep`)
    from `(ρ 50 = W, ρ 51 = L, ρ 52 = S, ρ 61 = 0, ZeroLt 50 ρ)`. -/
def loadStep1Wires65 : Stmt 65 :=
  .seq (addCopies 50 1 16 1)
  (.seq (liftStmt h49_le_65 loadICAddrs49)
  (.seq (addCopies 11 61 16 1)
  (.seq (addLin 50 61 16 1 1)
  (.seq (liftStmt h49_le_65 zeroICAddrs49)
  (.seq (zeroReg 1)
  (.seq (addCopies 51 20 16 1)
        (addMulLoop 20 52 61 16 2)))))))

theorem loadStep1Wires65_spec {m : Nat} {w : List OutSym}
    (W L S : Nat) (ρ : Regs 65) (pos : Nat)
    (hz : ZeroLt 50 ρ) (hW : ρ 50 = W) (hL : ρ 51 = L) (hS : ρ 52 = S) (h61 : ρ 61 = 0)
    (hWpos : 1 ≤ W) (hL_le : L ≤ jBudget W + 1) (hm : step1WiresNA W L S ≤ m) :
    Runs w loadStep1Wires65 ρ pos (setR ρ 61 (step1WiresNA W L S)) pos
      ((W + 1) * (496 * (W + 1) + 96 * m + 304) + L * (32 * S + 30) + 1800 * m + 1100) [] := by
  have hlen : (kitSched S L).length = 2 * L * S := kitSched_length S L
  have hm' : (W + kIC W) + 1 + 1 + 2 * L * S ≤ m := by
    unfold step1WiresNA at hm; rw [hlen] at hm; exact hm
  have hW_le : W ≤ m := by omega
  have hL_m : L ≤ 4 * m := by unfold jBudget at hL_le; omega
  have hData_le : kIC W + 1 ≤ m := by omega
  have s1 := addCopies_spec (w := w) (k := 65) 50 1 16 (by decide) (by decide) (by decide) 1 ρ pos (hz 16 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 1 (ρ 1 + 1 * ρ 50) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_0 : ρ1 0 = 0 := by rw [hρ1, setR66_ne' (by decide), hz 0 (by decide)]
  have h1_1 : ρ1 1 = W := by rw [hρ1, setR_same, hz 1 (by decide), hW]; omega
  have h1_2 : ρ1 2 = 0 := by rw [hρ1, setR66_ne' (by decide), hz 2 (by decide)]
  have h1_3 : ρ1 3 = 0 := by rw [hρ1, setR66_ne' (by decide), hz 3 (by decide)]
  have h1_z4 : ZeroFrom 4 (fun i : Fin 50 => ρ1 (liftReg h49_le_65 i)) := fun i hi => by
    dsimp only; have hv : (liftReg h49_le_65 i).val = i.val := rfl
    rw [hρ1, setR66_ne' (by rw [hv]; omega)]; exact hz (liftReg h49_le_65 i) (by rw [hv]; omega)
  obtain ⟨σ2, hF2, hz2, s2'⟩ := loadICAddrs49_spec (m := m) (w := w) 0 W 0
    (fun i => ρ1 (liftReg h49_le_65 i)) pos h1_0 h1_1 h1_2 h1_3 h1_z4 hWpos (by omega)
  have s2 := runs_liftStmt h49_le_65 s2'
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = patchLo h49_le_65 ρ1 σ2 := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_hi : ∀ j : Fin 66, 50 ≤ j.val → ρ2 j = ρ j := fun j hj => by
    rw [hρ2, patchLo_hi h49_le_65 ρ1 σ2 j hj, hρ1, setR66_ne' (by omega)]
  have h2_lo : ∀ i : Fin 50, ρ2 (liftReg h49_le_65 i) = σ2 i := fun i => by
    rw [hρ2, patchLo_lo]
  have h2_z12 : ∀ j : Fin 66, 12 ≤ j.val → j.val < 50 → ρ2 j = 0 := fun j hj1 hj2 => by
    have := h2_lo ⟨j.val, hj2⟩; exact Eq.trans this (hz2 ⟨j.val, hj2⟩ hj1)
  have h2_11 : ρ2 11 = kIC W + 1 := by
    have hF11 := hF2.2.2.2.2.2.2.2.2.2.2.2
    have h11 : ρ2 11 = σ2 11 := h2_lo 11
    rw [h11, hF11]; unfold icData; omega
  have s3 := addCopies_spec (w := w) (k := 65) 11 61 16 (by decide) (by decide) (by decide) 1 ρ2 pos (h2_z12 16 (by decide) (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 61 (ρ2 61 + 1 * ρ2 11) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_16 : ρ3 16 = 0 := by rw [hρ3, setR66_ne' (by decide), h2_z12 16 (by decide) (by decide)]
  have h3_50 : ρ3 50 = W := by rw [hρ3, setR66_ne' (by decide), h2_hi 50 (by decide), hW]
  have h3_61 : ρ3 61 = kIC W + 1 := by rw [hρ3, setR_same, h2_hi 61 (by decide), h61, h2_11]; omega
  have s4 := addLin_spec (w := w) (k := 65) 50 61 16 (by decide) (by decide) (by decide) 1 1 ρ3 pos h3_16
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 61 (ρ3 61 + 1 * ρ3 50 + 1) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_lo : ∀ i : Fin 50, ρ4 (liftReg h49_le_65 i) = σ2 i := fun i => by
    have hv : (liftReg h49_le_65 i).val = i.val := rfl
    rw [hρ4, setR66_ne' (by rw [hv]; omega), hρ3, setR66_ne' (by rw [hv]; omega), h2_lo i]
  have h4_61 : ρ4 61 = (W + kIC W) + 1 + 1 := by rw [hρ4, setR_same, h3_61, h3_50]; omega
  have s5' := zeroICAddrs49_spec (m := m) (w := w) 0 W 0
    (fun i => ρ4 (liftReg h49_le_65 i)) (fun i => ρ1 (liftReg h49_le_65 i)) pos
    (by simpa [h4_lo] using hF2) (by simpa [h4_lo] using hz2)
    h1_0 h1_1 h1_2 h1_3 h1_z4 hWpos (by omega)
  have s5 := runs_liftStmt h49_le_65 s5'
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = patchLo h49_le_65 ρ4 (fun i => ρ1 (liftReg h49_le_65 i)) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h5_1 : ρ5 1 = W := by
    have h5_1' : ρ5 1 = ρ1 1 := by rw [hρ5]; exact patchLo_lo h49_le_65 ρ4 _ 1
    rw [h5_1', h1_1]
  have s6 := zeroReg_spec (w := w) 1 W ρ5 pos h5_1
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 1 0 := ⟨_, rfl⟩; rw [← hρ6] at s6
  have h6_eq : ρ6 = setR ρ 61 ((W + kIC W) + 1 + 1) := by
    funext j
    by_cases hj1 : j.val = 1
    · have : j = 1 := Fin.ext hj1; subst this
      rw [hρ6, setR_same, setR66_ne' (by decide), hz 1 (by decide)]
    · by_cases hj61 : j.val = 61
      · have : j = 61 := Fin.ext hj61; subst this
        rw [hρ6, setR66_ne' hj1, hρ5, patchLo_hi h49_le_65 ρ4 _ 61 (by decide), h4_61, setR_same]
      · by_cases hj50 : j.val < 50
        · rw [hρ6, setR66_ne' hj1, hρ5]
          have hlo : patchLo h49_le_65 ρ4 (fun i => ρ1 (liftReg h49_le_65 i)) j = ρ1 j := by
            unfold patchLo; exact dite_eq_left hj50
          rw [hlo, hρ1, setR66_ne' hj1, setR66_ne' hj61]
        · rw [hρ6, setR66_ne' hj1, hρ5, patchLo_hi h49_le_65 ρ4 _ j (by omega),
              hρ4, setR66_ne' hj61, hρ3, setR66_ne' hj61, h2_hi j (by omega), setR66_ne' hj61]
  rw [h6_eq] at s6
  set ρ6' := setR ρ 61 ((W + kIC W) + 1 + 1)
  have h6_z : ZeroLt 50 ρ6' := fun i hi => by simp only [ρ6']; rw [setR66_ne' (by omega)]; exact hz i hi
  have h6_51 : ρ6' 51 = L := by simp only [ρ6']; rw [setR66_ne' (by decide), hL]
  have h6_52 : ρ6' 52 = S := by simp only [ρ6']; rw [setR66_ne' (by decide), hS]
  have s7 := addCopies_spec (w := w) (k := 65) 51 20 16 (by decide) (by decide) (by decide) 1 ρ6' pos (h6_z 16 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6' 20 (ρ6' 20 + 1 * ρ6' 51) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have h7_20 : ρ7 20 = L := by rw [hρ7, setR_same, h6_z 20 (by decide), h6_51]; omega
  have h7_16 : ρ7 16 = 0 := by rw [hρ7, setR66_ne' (by decide), h6_z 16 (by decide)]
  have h7_52 : ρ7 52 = S := by rw [hρ7, setR66_ne' (by decide), h6_52]
  have s8 := addMulLoop_spec (w := w) (k := 65) 20 52 61 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 2 L ρ7 pos h7_20 h7_16
  have h8_eq : setR (setR ρ7 20 0) 61 (ρ7 61 + 2 * L * ρ7 52) = setR ρ 61 (step1WiresNA W L S) := by
    funext i
    by_cases hi61 : i.val = 61
    · have : i = 61 := Fin.ext hi61; subst this
      rw [setR_same, setR_same, h7_52, hρ7, setR66_ne' (by decide)]
      simp only [ρ6', setR_same]; unfold step1WiresNA; rw [hlen]
    · by_cases hi20 : i.val = 20
      · have : i = 20 := Fin.ext hi20; subst this
        rw [setR66_ne' hi61, setR_same, setR66_ne' hi61, hz 20 (by decide)]
      · rw [setR66_ne' hi61, setR66_ne' hi20, hρ7, setR66_ne' hi20]
        dsimp only [ρ6']; rw [setR66_ne' hi61, setR66_ne' hi61]
  rw [h8_eq] at s8
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  rw [hW, h2_11, h3_50, h6_51, h7_52]
  have hmul : L * (2 * (16 * S + 10) + 10) = L * (32 * S + 30) := by congr 1; omega
  omega

/-- Loop `rCntK` (`62`) times emitting `baseSelectCircuitNA W L S` at `rOff` (`53`) and
    advancing `rOff` by `rStep` (`61`). -/
def emitKRunLoop65 : Stmt 65 :=
  .whileNZ 62 (.seq emitBaseSelectAt65 (.seq (addCopies 61 53 16 1) (.dec 62)))

theorem emitKRunLoop65_spec {m : Nat} {w : List OutSym} (W L S : Nat) :
    ∀ (K off : Nat) (ρ : Regs 65) (pos : Nat),
      ZeroLt 50 ρ → ρ 50 = W → ρ 51 = L → ρ 52 = S → ρ 53 = off →
      ρ 54 = 0 → ρ 55 = 0 → ρ 56 = 0 → ρ 57 = 0 → ρ 58 = 0 → ρ 59 = 0 →
      ρ 61 = step1WiresNA W L S → ρ 62 = K →
      1 ≤ W → L ≤ jBudget W + 1 →
      (hm : off + step1WiresNA W L S * K ≤ m) →
      Runs w emitKRunLoop65 ρ pos
        (setR (setR ρ 53 (off + step1WiresNA W L S * K)) 62 0) pos
        (K * (baseSelectCost W L S m + 16 * m + 20) + 2)
        (encodeQuantumGates ((kRunCircuitNA W L S K).map (embedRange off m hm)))
  | 0, off, ρ, pos, _, _, _, _, hOff, _, _, _, _, _, _, _, hK, _, _, _ => by
    have hEq : setR (setR ρ 53 (off + step1WiresNA W L S * 0)) 62 0 = ρ := by
      funext i
      by_cases hi62 : i.val = 62
      · have : i = 62 := Fin.ext hi62; subst this; rw [setR_same, hK]
      · by_cases hi53 : i.val = 53
        · have : i = 53 := Fin.ext hi53; subst this; rw [setR66_ne' hi62, setR_same, hOff]; omega
        · rw [setR66_ne' hi62, setR66_ne' hi53]
    rw [hEq]
    exact ⟨2, by omega, by simpa [emitKRunLoop65, kRunCircuitNA, packCircuit, encodeQuantumGates] using Exec.whileZ (w := w) hK⟩
  | K + 1, off, ρ, pos, hz, hW, hL, hS, hOff, h54, h55, h56, h57, h58, h59, h61, hK, hWpos, hL_le, hm => by
    have hm' : off + (step1WiresNA W L S * K + step1WiresNA W L S) ≤ m := by
      simpa [Nat.mul_succ] using hm
    have hstep_le : step1WiresNA W L S ≤ m := by omega
    have s1 := emitBaseSelectAt65_spec (m := m) (w := w) W L S off ρ pos
      hz hW hL hS hOff h54 h55 h56 h57 h58 h59 hWpos hL_le (by omega)
    have s2 := addCopies_spec (w := w) (k := 65) 61 53 16 (by decide) (by decide) (by decide) 1 ρ pos (hz 16 (by decide))
    obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 53 (ρ 53 + 1 * ρ 61) := ⟨_, rfl⟩; rw [← hρ1] at s2
    have s3 := runs_dec (w := w) 62 ρ1 pos
    obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 62 (ρ1 62 - 1) := ⟨_, rfl⟩; rw [← hρ2] at s3
    have h2_z : ZeroLt 50 ρ2 := fun i hi => by
      rw [hρ2, setR66_ne' (by omega), hρ1, setR66_ne' (by omega)]; exact hz i hi
    have h2_50 : ρ2 50 = W := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hW]
    have h2_51 : ρ2 51 = L := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hL]
    have h2_52 : ρ2 52 = S := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hS]
    have h2_53 : ρ2 53 = off + step1WiresNA W L S := by
      rw [hρ2, setR66_ne' (by decide), hρ1, setR_same, hOff, h61]; omega
    have h2_54 : ρ2 54 = 0 := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h54]
    have h2_55 : ρ2 55 = 0 := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h55]
    have h2_56 : ρ2 56 = 0 := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h56]
    have h2_57 : ρ2 57 = 0 := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h57]
    have h2_58 : ρ2 58 = 0 := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h58]
    have h2_59 : ρ2 59 = 0 := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h59]
    have h2_61 : ρ2 61 = step1WiresNA W L S := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h61]
    have h2_62 : ρ2 62 = K := by rw [hρ2, setR_same, hρ1, setR66_ne' (by decide), hK]; omega
    have ih := emitKRunLoop65_spec (m := m) (w := w) W L S K (off + step1WiresNA W L S) ρ2 pos
      h2_z h2_50 h2_51 h2_52 h2_53 h2_54 h2_55 h2_56 h2_57 h2_58 h2_59 h2_61 h2_62 hWpos hL_le (by omega)
    have hbody := runs_seq s1 (runs_seq s2 s3)
    simp only [List.append_nil] at hbody
    obtain ⟨n1, hn1, e1⟩ := hbody
    obtain ⟨n2, hn2, e2⟩ := ih
    have hEq : setR (setR ρ2 53 (off + step1WiresNA W L S + step1WiresNA W L S * K)) 62 0 =
        setR (setR ρ 53 (off + step1WiresNA W L S * (K + 1))) 62 0 := by
      funext i
      by_cases hi62 : i.val = 62
      · have : i = 62 := Fin.ext hi62; subst this; rw [setR_same, setR_same]
      · by_cases hi53 : i.val = 53
        · have : i = 53 := Fin.ext hi53; subst this
          rw [setR66_ne' hi62, setR_same, setR66_ne' hi62, setR_same, Nat.mul_succ]; omega
        · rw [setR66_ne' hi62, setR66_ne' hi53, setR66_ne' hi62, setR66_ne' hi53, hρ2, setR66_ne' hi62, hρ1, setR66_ne' hi53]
    rw [hEq] at e2
    have hout : encodeQuantumGates ((kRunCircuitNA W L S (K + 1)).map (embedRange off m hm)) =
        encodeQuantumGates ((baseSelectCircuitNA W L S).map (embedRange off m (by omega))) ++
        encodeQuantumGates ((kRunCircuitNA W L S K).map (embedRange (off + step1WiresNA W L S) m (by omega))) := by
      unfold kRunCircuitNA
      rw [packCircuit_embedRange, encodeQuantumGates_append]
    rw [hout]
    have hmul : (K + 1) * (baseSelectCost W L S m + 16 * m + 20) + 2 =
        K * (baseSelectCost W L S m + 16 * m + 20) + 2 + (baseSelectCost W L S m + 16 * m + 20) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [h61] at hn1
    exact ⟨n1 + n2 + 4, by omega, by simpa [emitKRunLoop65] using Exec.whileS (by rw [hK]; omega) e1 e2⟩

/-- Step cost of `emitKRunAdvance65` for parameters `(W, L, S, K)` inside `m` total wires. -/
def kRunCost (W L S K m : Nat) : Nat :=
  K * (baseSelectCost W L S m + 16 * m + 20) +
  (W + 1) * (496 * (W + 1) + 96 * m + 304) + L * (32 * S + 30) + 1900 * m + 1200

/-- Emit `(kRunCircuitNA W L S K).map (embedRange off m hm)` and advance `rOff` (`53`) by
    `step1WiresNA W L S * K`, preserving all other registers (`0..52, 54..65`). -/
def emitKRunAdvance65 : Stmt 65 :=
  .seq loadStep1Wires65
  (.seq (addCopies 60 62 16 1)
  (.seq emitKRunLoop65
        (zeroReg 61)))

theorem emitKRunAdvance65_spec {m : Nat} {w : List OutSym}
    (W L S K off : Nat) (ρ : Regs 65) (pos : Nat)
    (hz : ZeroLt 50 ρ) (hW : ρ 50 = W) (hL : ρ 51 = L) (hS : ρ 52 = S) (hOff : ρ 53 = off)
    (h54 : ρ 54 = 0) (h55 : ρ 55 = 0) (h56 : ρ 56 = 0)
    (h57 : ρ 57 = 0) (h58 : ρ 58 = 0) (h59 : ρ 59 = 0)
    (hK : ρ 60 = K) (h61 : ρ 61 = 0) (h62 : ρ 62 = 0)
    (hWpos : 1 ≤ W) (hL_le : L ≤ jBudget W + 1)
    (hstep : step1WiresNA W L S ≤ m) (hK_le : K ≤ m)
    (hm : off + step1WiresNA W L S * K ≤ m) :
    Runs w emitKRunAdvance65 ρ pos
      (setR ρ 53 (off + step1WiresNA W L S * K)) pos
      (kRunCost W L S K m)
      (encodeQuantumGates ((kRunCircuitNA W L S K).map (embedRange off m hm))) := by
  have s1 := loadStep1Wires65_spec (m := m) (w := w) W L S ρ pos hz hW hL hS h61 hWpos hL_le hstep
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 61 (step1WiresNA W L S) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_z : ZeroLt 50 ρ1 := fun i hi => by rw [hρ1, setR66_ne' (by omega)]; exact hz i hi
  have h1_60 : ρ1 60 = K := by rw [hρ1, setR66_ne' (by decide), hK]
  have s2 := addCopies_spec (w := w) (k := 65) 60 62 16 (by decide) (by decide) (by decide) 1 ρ1 pos (h1_z 16 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 62 (ρ1 62 + 1 * ρ1 60) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_z : ZeroLt 50 ρ2 := fun i hi => by rw [hρ2, setR66_ne' (by omega)]; exact h1_z i hi
  have h2_50 : ρ2 50 = W := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hW]
  have h2_51 : ρ2 51 = L := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hL]
  have h2_52 : ρ2 52 = S := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hS]
  have h2_53 : ρ2 53 = off := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hOff]
  have h2_54 : ρ2 54 = 0 := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h54]
  have h2_55 : ρ2 55 = 0 := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h55]
  have h2_56 : ρ2 56 = 0 := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h56]
  have h2_57 : ρ2 57 = 0 := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h57]
  have h2_58 : ρ2 58 = 0 := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h58]
  have h2_59 : ρ2 59 = 0 := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h59]
  have h2_61 : ρ2 61 = step1WiresNA W L S := by rw [hρ2, setR66_ne' (by decide), hρ1, setR_same]
  have h2_62 : ρ2 62 = K := by rw [hρ2, setR_same, h1_60, hρ1, setR66_ne' (by decide), h62]; omega
  have s3 := emitKRunLoop65_spec (m := m) (w := w) W L S K off ρ2 pos
    h2_z h2_50 h2_51 h2_52 h2_53 h2_54 h2_55 h2_56 h2_57 h2_58 h2_59 h2_61 h2_62 hWpos hL_le hm
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR (setR ρ2 53 (off + step1WiresNA W L S * K)) 62 0 := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_61 : ρ3 61 = step1WiresNA W L S := by
    rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), h2_61]
  have s4 := zeroReg_spec (w := w) 61 (step1WiresNA W L S) ρ3 pos h3_61
  have h4_eq : setR ρ3 61 0 = setR ρ 53 (off + step1WiresNA W L S * K) := by
    funext i
    by_cases hi61 : i.val = 61
    · have : i = 61 := Fin.ext hi61; subst this; rw [setR_same, setR66_ne' (by decide), h61]
    · by_cases hi62 : i.val = 62
      · have : i = 62 := Fin.ext hi62; subst this; rw [setR66_ne' hi61, hρ3, setR_same, setR66_ne' (by decide), h62]
      · by_cases hi53 : i.val = 53
        · have : i = 53 := Fin.ext hi53; subst this; rw [setR66_ne' hi61, hρ3, setR66_ne' hi62, setR_same, setR_same]
        · rw [setR66_ne' hi61, hρ3, setR66_ne' hi62, setR66_ne' hi53, hρ2, setR66_ne' hi62, hρ1, setR66_ne' hi61, setR66_ne' hi53]
  rw [h4_eq] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  unfold kRunCost; rw [h1_60]; omega

/-! ## Part 4: `Stmt 65` Emitters for `roundOracleCircuit` -/

/-- Load `sweepS n = 6144 * (2 * n + 3)` into `rS` (`52`) from `rN` (`63`) = `n`. -/
def loadSweepS65 : Stmt 65 :=
  .seq (addLin 63 20 16 2 3)
  (.seq (addCopies 20 21 16 8)
  (.seq (zeroReg 20)
  (.seq (addCopies 21 20 16 8)
  (.seq (zeroReg 21)
  (.seq (addCopies 20 21 16 8)
  (.seq (zeroReg 20)
  (.seq (addCopies 21 52 16 12)
        (zeroReg 21))))))))

theorem loadSweepS65_spec {w : List OutSym} (n : Nat) (ρ : Regs 65) (pos : Nat)
    (hz : ZeroLt 50 ρ) (h52 : ρ 52 = 0) (hN : ρ 63 = n) :
    Runs w loadSweepS65 ρ pos (setR ρ 52 (sweepS n)) pos (300000 * n + 500000) [] := by
  have s1 := addLin_spec (w := w) (k := 65) 63 20 16 (by decide) (by decide) (by decide) 2 3 ρ pos (hz 16 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 20 (ρ 20 + 2 * ρ 63 + 3) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_20 : ρ1 20 = 2 * n + 3 := by rw [hρ1, setR_same, hz 20 (by decide), hN]; omega
  have h1_16 : ρ1 16 = 0 := by rw [hρ1, setR66_ne' (by decide), hz 16 (by decide)]
  have s2 := addCopies_spec (w := w) (k := 65) 20 21 16 (by decide) (by decide) (by decide) 8 ρ1 pos h1_16
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 21 (ρ1 21 + 8 * ρ1 20) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_20 : ρ2 20 = 2 * n + 3 := by rw [hρ2, setR66_ne' (by decide), h1_20]
  have h2_21 : ρ2 21 = 8 * (2 * n + 3) := by rw [hρ2, setR_same, h1_20, hρ1, setR66_ne' (by decide), hz 21 (by decide)]; omega
  have s3 := zeroReg_spec (w := w) 20 (2 * n + 3) ρ2 pos h2_20
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 20 0 := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_16 : ρ3 16 = 0 := by rw [hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), h1_16]
  have h3_21 : ρ3 21 = 8 * (2 * n + 3) := by rw [hρ3, setR66_ne' (by decide), h2_21]
  have s4 := addCopies_spec (w := w) (k := 65) 21 20 16 (by decide) (by decide) (by decide) 8 ρ3 pos h3_16
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 20 (ρ3 20 + 8 * ρ3 21) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_20 : ρ4 20 = 64 * (2 * n + 3) := by rw [hρ4, setR_same, h3_21, hρ3, setR_same]; omega
  have h4_21 : ρ4 21 = 8 * (2 * n + 3) := by rw [hρ4, setR66_ne' (by decide), h3_21]
  have s5 := zeroReg_spec (w := w) 21 (8 * (2 * n + 3)) ρ4 pos h4_21
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 21 0 := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h5_16 : ρ5 16 = 0 := by rw [hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), h3_16]
  have h5_20 : ρ5 20 = 64 * (2 * n + 3) := by rw [hρ5, setR66_ne' (by decide), h4_20]
  have s6 := addCopies_spec (w := w) (k := 65) 20 21 16 (by decide) (by decide) (by decide) 8 ρ5 pos h5_16
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 21 (ρ5 21 + 8 * ρ5 20) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have h6_20 : ρ6 20 = 64 * (2 * n + 3) := by rw [hρ6, setR66_ne' (by decide), h5_20]
  have h6_21 : ρ6 21 = 512 * (2 * n + 3) := by rw [hρ6, setR_same, h5_20, hρ5, setR_same]; omega
  have s7 := zeroReg_spec (w := w) 20 (64 * (2 * n + 3)) ρ6 pos h6_20
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 20 0 := ⟨_, rfl⟩; rw [← hρ7] at s7
  have h7_16 : ρ7 16 = 0 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), h5_16]
  have h7_21 : ρ7 21 = 512 * (2 * n + 3) := by rw [hρ7, setR66_ne' (by decide), h6_21]
  have s8 := addCopies_spec (w := w) (k := 65) 21 52 16 (by decide) (by decide) (by decide) 12 ρ7 pos h7_16
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 52 (ρ7 52 + 12 * ρ7 21) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h8_21 : ρ8 21 = 512 * (2 * n + 3) := by rw [hρ8, setR66_ne' (by decide), h7_21]
  have s9 := zeroReg_spec (w := w) 21 (512 * (2 * n + 3)) ρ8 pos h8_21
  have h9_eq : setR ρ8 21 0 = setR ρ 52 (sweepS n) := by
    funext i
    by_cases hi21 : i.val = 21
    · have : i = 21 := Fin.ext hi21; subst this; rw [setR_same, setR66_ne' (by decide), hz 21 (by decide)]
    · by_cases hi20 : i.val = 20
      · have : i = 20 := Fin.ext hi20; subst this
        rw [setR66_ne' hi21, hρ8, setR66_ne' (by decide), hρ7, setR_same, setR66_ne' (by decide), hz 20 (by decide)]
      · by_cases hi52 : i.val = 52
        · have : i = 52 := Fin.ext hi52; subst this
          rw [setR66_ne' hi21, hρ8, setR_same, setR_same, h7_21,
              hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide),
              hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide),
              hρ1, setR66_ne' (by decide), h52]; unfold sweepS; omega
        · rw [setR66_ne' hi21, hρ8, setR66_ne' hi52, hρ7, setR66_ne' hi20, hρ6, setR66_ne' hi21,
              hρ5, setR66_ne' hi21, hρ4, setR66_ne' hi20, hρ3, setR66_ne' hi20, hρ2, setR66_ne' hi21,
              hρ1, setR66_ne' hi20, setR66_ne' hi52]
  rw [h9_eq] at s9
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9)))))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  rw [hN, h1_20, h3_21, h5_20, h7_21]; omega

/-- Load `15 * ampR n = 30 * (n + 4)` into `rAmp` (`65`) from `rN` (`63`) = `n`. -/
def loadAmp15_65 : Stmt 65 :=
  .seq (addLin 63 20 16 1 4)
  (.seq (addCopies 20 21 16 6)
  (.seq (zeroReg 20)
  (.seq (addCopies 21 65 16 5)
        (zeroReg 21))))

theorem loadAmp15_65_spec {w : List OutSym} (n : Nat) (ρ : Regs 65) (pos : Nat)
    (hz : ZeroLt 50 ρ) (hN : ρ 63 = n) (h65 : ρ 65 = 0) :
    Runs w loadAmp15_65 ρ pos (setR ρ 65 (15 * ampR n)) pos (2000 * n + 6000) [] := by
  have s1 := addLin_spec (w := w) (k := 65) 63 20 16 (by decide) (by decide) (by decide) 1 4 ρ pos (hz 16 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 20 (ρ 20 + 1 * ρ 63 + 4) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_20 : ρ1 20 = n + 4 := by rw [hρ1, setR_same, hz 20 (by decide), hN]; omega
  have h1_16 : ρ1 16 = 0 := by rw [hρ1, setR66_ne' (by decide), hz 16 (by decide)]
  have s2 := addCopies_spec (w := w) (k := 65) 20 21 16 (by decide) (by decide) (by decide) 6 ρ1 pos h1_16
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 21 (ρ1 21 + 6 * ρ1 20) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_20 : ρ2 20 = n + 4 := by rw [hρ2, setR66_ne' (by decide), h1_20]
  have h2_21 : ρ2 21 = 6 * (n + 4) := by rw [hρ2, setR_same, h1_20, hρ1, setR66_ne' (by decide), hz 21 (by decide)]; omega
  have s3 := zeroReg_spec (w := w) 20 (n + 4) ρ2 pos h2_20
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 20 0 := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_16 : ρ3 16 = 0 := by rw [hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), h1_16]
  have h3_21 : ρ3 21 = 6 * (n + 4) := by rw [hρ3, setR66_ne' (by decide), h2_21]
  have s4 := addCopies_spec (w := w) (k := 65) 21 65 16 (by decide) (by decide) (by decide) 5 ρ3 pos h3_16
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 65 (ρ3 65 + 5 * ρ3 21) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_21 : ρ4 21 = 6 * (n + 4) := by rw [hρ4, setR66_ne' (by decide), h3_21]
  have s5 := zeroReg_spec (w := w) 21 (6 * (n + 4)) ρ4 pos h4_21
  have h5_eq : setR ρ4 21 0 = setR ρ 65 (15 * ampR n) := by
    funext i
    by_cases hi21 : i.val = 21
    · have : i = 21 := Fin.ext hi21; subst this; rw [setR_same, setR66_ne' (by decide), hz 21 (by decide)]
    · by_cases hi20 : i.val = 20
      · have : i = 20 := Fin.ext hi20; subst this
        rw [setR66_ne' hi21, hρ4, setR66_ne' (by decide), hρ3, setR_same, setR66_ne' (by decide), hz 20 (by decide)]
      · by_cases hi65 : i.val = 65
        · have : i = 65 := Fin.ext hi65; subst this
          rw [setR66_ne' hi21, hρ4, setR_same, setR_same, h3_21,
              hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h65]
          unfold ampR; omega
        · rw [setR66_ne' hi21, hρ4, setR66_ne' hi65, hρ3, setR66_ne' hi20, hρ2, setR66_ne' hi21,
              hρ1, setR66_ne' hi20, setR66_ne' hi65]
  rw [h5_eq] at s5
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  rw [hN, h1_20, h3_21]; omega

private theorem kRunCost_mono_W (W1 W2 L1 L2 S K1 K2 m : Nat)
    (hW : W1 ≤ W2) (hL : L1 ≤ L2) (hK : K1 ≤ K2) :
    kRunCost W1 L1 S K1 m ≤ kRunCost W2 L2 S K2 m := by
  have hcu : ctrlUICRegNACost W1 m ≤ ctrlUICRegNACost W2 m := by
    unfold ctrlUICRegNACost
    have h1 : (W1 + 1) * ((W1 + 1) * ((W1 + 1) * (731000 * m + 297000))) ≤
        (W2 + 1) * ((W2 + 1) * ((W2 + 1) * (731000 * m + 297000))) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.le_refl _)))
    omega
  have hts : testStepCost W1 m ≤ testStepCost W2 m := by unfold testStepCost; omega
  have hbs : baseSelectCost W1 L1 S m ≤ baseSelectCost W2 L2 S m := by
    unfold baseSelectCost
    have h1 : L1 * (2 * (S * (testStepCost W1 m + 10) + 16 * S + 15) + 10) ≤
        L2 * (2 * (S * (testStepCost W2 m + 10) + 16 * S + 15) + 10) :=
      Nat.mul_le_mul hL (by have := Nat.mul_le_mul_left S (by omega : testStepCost W1 m + 10 ≤ testStepCost W2 m + 10); omega)
    have h2 : (W1 + 1) * (496 * (W1 + 1) + 96 * m + 304) ≤ (W2 + 1) * (496 * (W2 + 1) + 96 * m + 304) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : W1 * (96 * m + 17) ≤ W2 * (96 * m + 17) := Nat.mul_le_mul_right _ hW
    have h4 : L1 * (32 * S + 30) ≤ L2 * (32 * S + 30) := Nat.mul_le_mul_right _ hL
    omega
  unfold kRunCost
  have h1 : K1 * (baseSelectCost W1 L1 S m + 16 * m + 20) ≤ K2 * (baseSelectCost W2 L2 S m + 16 * m + 20) :=
    Nat.mul_le_mul hK (by omega)
  have h2 : (W1 + 1) * (496 * (W1 + 1) + 96 * m + 304) ≤ (W2 + 1) * (496 * (W2 + 1) + 96 * m + 304) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : L1 * (32 * S + 30) ≤ L2 * (32 * S + 30) := Nat.mul_le_mul_right _ hL
  omega

/-- Per-width step cost bound for `emitSweepRange65` when every width `w' ≤ Wmax`. -/
def sweepStepCost (n Wmax m : Nat) : Nat :=
  kRunCost Wmax (sweepL Wmax) (sweepS n) (sweepKR n Wmax) m +
  Wmax * (480 * n + 2000) + 100 * m + 100

/-- Loop `rCntW` (`64`) times over `w' = rW, rW + 1, ...`, emitting `blockCircuitR n w'`
    and advancing `rOff` (`53`) by `blockWiresR n w'`. -/
def emitSweepRange65 : Stmt 65 :=
  .whileNZ 64
    (.seq (addLin 50 51 16 2 1)
    (.seq (addCopies 50 20 16 1)
    (.seq (addMulLoop 20 65 60 16 1)
    (.seq emitKRunAdvance65
    (.seq (zeroReg 60)
    (.seq (zeroReg 51)
    (.seq (.inc 50)
          (.dec 64))))))))

theorem emitSweepRange65_spec {m : Nat} {w : List OutSym} (n Wmax : Nat) :
    ∀ (cnt w0 off : Nat) (ρ : Regs 65) (pos : Nat),
      ZeroLt 50 ρ → ρ 50 = w0 → ρ 51 = 0 → ρ 52 = sweepS n → ρ 53 = off →
      ρ 54 = 0 → ρ 55 = 0 → ρ 56 = 0 → ρ 57 = 0 → ρ 58 = 0 → ρ 59 = 0 →
      ρ 60 = 0 → ρ 61 = 0 → ρ 62 = 0 → ρ 63 = n → ρ 64 = cnt → ρ 65 = 15 * ampR n →
      1 ≤ w0 → w0 + cnt ≤ Wmax + 1 →
      (hm : off + sweepWiresR n (List.range' w0 cnt) ≤ m) →
      Runs w emitSweepRange65 ρ pos
        (setR (setR (setR ρ 53 (off + sweepWiresR n (List.range' w0 cnt))) 50 (w0 + cnt)) 64 0) pos
        (cnt * sweepStepCost n Wmax m + 2)
        (encodeQuantumGates ((sweepCircuitR n (List.range' w0 cnt)).map (embedRange off m hm)))
  | 0, w0, off, ρ, pos, _, hW0, _, _, hOff, _, _, _, _, _, _, _, _, _, _, hCnt, _, _, _, _ => by
    have hEq : setR (setR (setR ρ 53 (off + sweepWiresR n (List.range' w0 0))) 50 (w0 + 0)) 64 0 = ρ := by
      funext i
      by_cases hi64 : i.val = 64
      · have : i = 64 := Fin.ext hi64; subst this; rw [setR_same, hCnt]
      · by_cases hi50 : i.val = 50
        · have : i = 50 := Fin.ext hi50; subst this; rw [setR66_ne' hi64, setR_same, hW0]; omega
        · by_cases hi53 : i.val = 53
          · have : i = 53 := Fin.ext hi53; subst this
            rw [setR66_ne' hi64, setR66_ne' hi50, setR_same, hOff]; simp [List.range', sweepWiresR]
          · rw [setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53]
    rw [hEq]
    exact ⟨2, by omega, by simpa [emitSweepRange65, List.range', sweepCircuitR, encodeQuantumGates] using Exec.whileZ (w := w) hCnt⟩
  | cnt + 1, w0, off, ρ, pos, hz, hW0, h51, hS, hOff, h54, h55, h56, h57, h58, h59, h60, h61, h62, hN, hCnt, hAmp, hw0, hWmax, hm => by
    have hrange : List.range' w0 (cnt + 1) = w0 :: List.range' (w0 + 1) cnt := List.range'_succ
    have hm' : off + (sweepWiresR n (List.range' (w0 + 1) cnt) + blockWiresR n w0) ≤ m := by
      rw [hrange] at hm; exact hm
    have hKpos : 1 ≤ sweepKR n w0 := by
      unfold sweepKR ampR
      exact Nat.mul_pos (by omega) (by omega)
    have hstep_pos : 1 ≤ step1WiresNA w0 (sweepL w0) (sweepS n) := by unfold step1WiresNA; omega
    have hstep_le : step1WiresNA w0 (sweepL w0) (sweepS n) ≤ m := by
      have : step1WiresNA w0 (sweepL w0) (sweepS n) * 1 ≤ step1WiresNA w0 (sweepL w0) (sweepS n) * sweepKR n w0 :=
        Nat.mul_le_mul_left _ hKpos
      unfold blockWiresR at hm'; omega
    have hK_le : sweepKR n w0 ≤ m := by
      have : 1 * sweepKR n w0 ≤ step1WiresNA w0 (sweepL w0) (sweepS n) * sweepKR n w0 :=
        Nat.mul_le_mul_right _ hstep_pos
      unfold blockWiresR at hm'; omega
    have hw0_le : w0 ≤ m := by unfold step1WiresNA at hstep_le; omega
    have hL_le_jb : sweepL w0 ≤ jBudget w0 + 1 := by unfold sweepL jBudget; omega
    have hL_le_m : sweepL w0 ≤ 4 * m := by unfold sweepL; omega
    have s1 := addLin_spec (w := w) (k := 65) 50 51 16 (by decide) (by decide) (by decide) 2 1 ρ pos (hz 16 (by decide))
    obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 51 (ρ 51 + 2 * ρ 50 + 1) := ⟨_, rfl⟩; rw [← hρ1] at s1
    have h1_51 : ρ1 51 = sweepL w0 := by rw [hρ1, setR_same, h51, hW0]; unfold sweepL; omega
    have h1_50 : ρ1 50 = w0 := by rw [hρ1, setR66_ne' (by decide), hW0]
    have h1_16 : ρ1 16 = 0 := by rw [hρ1, setR66_ne' (by decide), hz 16 (by decide)]
    have s2 := addCopies_spec (w := w) (k := 65) 50 20 16 (by decide) (by decide) (by decide) 1 ρ1 pos h1_16
    obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 20 (ρ1 20 + 1 * ρ1 50) := ⟨_, rfl⟩; rw [← hρ2] at s2
    have h2_20 : ρ2 20 = w0 := by rw [hρ2, setR_same, h1_50, hρ1, setR66_ne' (by decide), hz 20 (by decide)]; omega
    have h2_16 : ρ2 16 = 0 := by rw [hρ2, setR66_ne' (by decide), h1_16]
    have h2_65 : ρ2 65 = 15 * ampR n := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hAmp]
    have s3 := addMulLoop_spec (w := w) (k := 65) 20 65 60 16
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 w0 ρ2 pos h2_20 h2_16
    obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR (setR ρ2 20 0) 60 (ρ2 60 + 1 * w0 * ρ2 65) := ⟨_, rfl⟩; rw [← hρ3] at s3
    have h3_z : ZeroLt 50 ρ3 := fun i hi => by
      by_cases hi20 : i.val = 20
      · have : i = 20 := Fin.ext hi20; subst this; rw [hρ3, setR66_ne' (by decide), setR_same]
      · rw [hρ3, setR66_ne' (by omega), setR66_ne' hi20, hρ2, setR66_ne' hi20, hρ1, setR66_ne' (by omega)]; exact hz i hi
    have h3_50 : ρ3 50 = w0 := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), h1_50]
    have h3_51 : ρ3 51 = sweepL w0 := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), h1_51]
    have h3_52 : ρ3 52 = sweepS n := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hS]
    have h3_53 : ρ3 53 = off := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hOff]
    have h3_54 : ρ3 54 = 0 := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h54]
    have h3_55 : ρ3 55 = 0 := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h55]
    have h3_56 : ρ3 56 = 0 := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h56]
    have h3_57 : ρ3 57 = 0 := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h57]
    have h3_58 : ρ3 58 = 0 := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h58]
    have h3_59 : ρ3 59 = 0 := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h59]
    have h3_60 : ρ3 60 = sweepKR n w0 := by
      rw [hρ3, setR_same, h2_65, hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h60]
      unfold sweepKR; rw [Nat.zero_add, Nat.one_mul, Nat.mul_comm]
    have h3_61 : ρ3 61 = 0 := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h61]
    have h3_62 : ρ3 62 = 0 := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h62]
    have s4 := emitKRunAdvance65_spec (m := m) (w := w) w0 (sweepL w0) (sweepS n) (sweepKR n w0) off ρ3 pos
      h3_z h3_50 h3_51 h3_52 h3_53 h3_54 h3_55 h3_56 h3_57 h3_58 h3_59 h3_60 h3_61 h3_62
      hw0 hL_le_jb hstep_le hK_le (by unfold blockWiresR at hm'; omega)
    obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 53 (off + blockWiresR n w0) := ⟨_, rfl⟩; rw [← hρ4] at s4
    have h4_60 : ρ4 60 = sweepKR n w0 := by rw [hρ4, setR66_ne' (by decide), h3_60]
    have s5 := zeroReg_spec (w := w) 60 (sweepKR n w0) ρ4 pos h4_60
    obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 60 0 := ⟨_, rfl⟩; rw [← hρ5] at s5
    have h5_51 : ρ5 51 = sweepL w0 := by rw [hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), h3_51]
    have s6 := zeroReg_spec (w := w) 51 (sweepL w0) ρ5 pos h5_51
    obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 51 0 := ⟨_, rfl⟩; rw [← hρ6] at s6
    have s7 := runs_inc (w := w) 50 ρ6 pos
    obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 50 (ρ6 50 + 1) := ⟨_, rfl⟩; rw [← hρ7] at s7
    have s8 := runs_dec (w := w) 64 ρ7 pos
    obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 64 (ρ7 64 - 1) := ⟨_, rfl⟩; rw [← hρ8] at s8
    have h8_eq_step : ρ8 = setR (setR (setR ρ 53 (off + blockWiresR n w0)) 50 (w0 + 1)) 64 cnt := by
      funext i
      by_cases hi64 : i.val = 64
      · have : i = 64 := Fin.ext hi64; subst this
        rw [hρ8, setR_same, setR_same, hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide),
            hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide),
            setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hCnt]; omega
      · by_cases hi50 : i.val = 50
        · have : i = 50 := Fin.ext hi50; subst this
          rw [hρ8, setR66_ne' hi64, hρ7, setR_same, setR66_ne' hi64, setR_same,
              hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), h3_50]
        · by_cases hi53 : i.val = 53
          · have : i = 53 := Fin.ext hi53; subst this
            rw [hρ8, setR66_ne' hi64, hρ7, setR66_ne' hi50, hρ6, setR66_ne' (by decide),
                hρ5, setR66_ne' (by decide), hρ4, setR_same, setR66_ne' hi64, setR66_ne' hi50, setR_same]
          · by_cases hi51 : i.val = 51
            · have : i = 51 := Fin.ext hi51; subst this
              rw [hρ8, setR66_ne' hi64, hρ7, setR66_ne' hi50, hρ6, setR_same,
                  setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53, h51]
            · by_cases hi60 : i.val = 60
              · have : i = 60 := Fin.ext hi60; subst this
                rw [hρ8, setR66_ne' hi64, hρ7, setR66_ne' hi50, hρ6, setR66_ne' hi51, hρ5, setR_same,
                    setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53, h60]
              · by_cases hi20 : i.val = 20
                · have : i = 20 := Fin.ext hi20; subst this
                  rw [hρ8, setR66_ne' hi64, hρ7, setR66_ne' hi50, hρ6, setR66_ne' hi51, hρ5, setR66_ne' hi60,
                      hρ4, setR66_ne' hi53, hρ3, setR66_ne' hi60, setR_same,
                      setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53, hz 20 (by decide)]
                · rw [hρ8, setR66_ne' hi64, hρ7, setR66_ne' hi50, hρ6, setR66_ne' hi51, hρ5, setR66_ne' hi60,
                      hρ4, setR66_ne' hi53, hρ3, setR66_ne' hi60, setR66_ne' hi20, hρ2, setR66_ne' hi20,
                      hρ1, setR66_ne' hi51, setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53]
    have ih := emitSweepRange65_spec (m := m) (w := w) n Wmax cnt (w0 + 1) (off + blockWiresR n w0) ρ8 pos
      (fun i hi => by rw [h8_eq_step, setR66_ne' (by omega), setR66_ne' (by omega), setR66_ne' (by omega)]; exact hz i hi)
      (by rw [h8_eq_step, setR66_ne' (by decide), setR_same])
      (by rw [h8_eq_step, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h51])
      (by rw [h8_eq_step, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), hS])
      (by rw [h8_eq_step, setR66_ne' (by decide), setR66_ne' (by decide), setR_same])
      (by rw [h8_eq_step, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h54])
      (by rw [h8_eq_step, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h55])
      (by rw [h8_eq_step, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h56])
      (by rw [h8_eq_step, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h57])
      (by rw [h8_eq_step, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h58])
      (by rw [h8_eq_step, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h59])
      (by rw [h8_eq_step, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h60])
      (by rw [h8_eq_step, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h61])
      (by rw [h8_eq_step, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h62])
      (by rw [h8_eq_step, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), hN])
      (by rw [h8_eq_step, setR_same])
      (by rw [h8_eq_step, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), hAmp])
      (by omega) (by omega) (by omega)
    have hbody := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
    simp only [List.nil_append, List.append_nil] at hbody
    obtain ⟨n1, hn1, e1⟩ := hbody
    obtain ⟨n2, hn2, e2⟩ := ih
    have hEndEq : setR (setR (setR ρ8 53 (off + blockWiresR n w0 + sweepWiresR n (List.range' (w0 + 1) cnt))) 50 (w0 + 1 + cnt)) 64 0 =
        setR (setR (setR ρ 53 (off + sweepWiresR n (List.range' w0 (cnt + 1)))) 50 (w0 + (cnt + 1))) 64 0 := by
      funext i
      by_cases hi64 : i.val = 64
      · have : i = 64 := Fin.ext hi64; subst this; rw [setR_same, setR_same]
      · by_cases hi50 : i.val = 50
        · have : i = 50 := Fin.ext hi50; subst this
          rw [setR66_ne' hi64, setR_same, setR66_ne' hi64, setR_same]; omega
        · by_cases hi53 : i.val = 53
          · have : i = 53 := Fin.ext hi53; subst this
            rw [setR66_ne' hi64, setR66_ne' hi50, setR_same, setR66_ne' hi64, setR66_ne' hi50, setR_same, hrange]
            change off + blockWiresR n w0 + sweepWiresR n (List.range' (w0 + 1) cnt) =
              off + (sweepWiresR n (List.range' (w0 + 1) cnt) + blockWiresR n w0)
            omega
          · rw [setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53, setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53,
                h8_eq_step, setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53]
    rw [hEndEq] at e2
    have hout : encodeQuantumGates ((sweepCircuitR n (List.range' w0 (cnt + 1))).map (embedRange off m hm)) =
        encodeQuantumGates ((kRunCircuitNA w0 (sweepL w0) (sweepS n) (sweepKR n w0)).map (embedRange off m (by unfold blockWiresR at hm'; omega))) ++
        encodeQuantumGates ((sweepCircuitR n (List.range' (w0 + 1) cnt)).map (embedRange (off + blockWiresR n w0) m (by omega))) := by
      have hm2 : off + sweepWiresR n (w0 :: List.range' (w0 + 1) cnt) ≤ m := hm
      change encodeQuantumGates ((sweepCircuitR n (w0 :: List.range' (w0 + 1) cnt)).map (embedRange (m := sweepWiresR n (w0 :: List.range' (w0 + 1) cnt)) off m hm2)) = _
      rw [sweepCircuitR_embedRange, encodeQuantumGates_append]; rfl
    rw [hout]
    have hkrun_le : kRunCost w0 (sweepL w0) (sweepS n) (sweepKR n w0) m ≤
        kRunCost Wmax (sweepL Wmax) (sweepS n) (sweepKR n Wmax) m :=
      kRunCost_mono_W w0 Wmax (sweepL w0) (sweepL Wmax) (sweepS n) (sweepKR n w0) (sweepKR n Wmax) m
        (by omega) (by unfold sweepL; omega) (by unfold sweepKR; exact Nat.mul_le_mul_left _ (by omega))
    have hmul_w : w0 * (1 * (16 * (15 * ampR n) + 10) + 10) ≤ Wmax * (480 * n + 2000) := by
      have h1 : 1 * (16 * (15 * ampR n) + 10) + 10 ≤ 480 * n + 2000 := by unfold ampR; omega
      exact Nat.mul_le_mul (by omega) h1
    have hmul_step : (cnt + 1) * sweepStepCost n Wmax m + 2 =
        cnt * sweepStepCost n Wmax m + 2 + sweepStepCost n Wmax m := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hW0, h1_50, h2_65] at hn1
    have hn1_le : n1 + 4 ≤ sweepStepCost n Wmax m := by
      unfold sweepStepCost; omega
    exact ⟨n1 + n2 + 4, by omega, by simpa [emitSweepRange65] using Exec.whileS (by rw [hCnt]; omega) e1 e2⟩

/-- Step cost of `emitRoundOracleAdvance65` for input length `n` inside `m` total wires. -/
def roundOracleCost (n m : Nat) : Nat :=
  (n / 2) * sweepStepCost n (n / 2 + 2) m + 1200000 * n + 1800000

/-- Emit `(roundOracleCircuit n).map (embedRange off m hm)` (which equals `ffRoundQ n s hs` when
    `off = ffQBlock n s` and `m = ffTotalWires n`) and advance `rOff` (`53`) by `roundOracleWires n`,
    preserving all other registers (`ρ 63 = n`, rest `0`). -/
def emitRoundOracleAdvance65 : Stmt 65 :=
  .seq loadSweepS65
  (.seq loadAmp15_65
  (.seq (addCopies 63 20 16 1)
  (.seq (div2Consume 20 64)
  (.seq (.dec 64)
  (.seq (.inc 50)
  (.seq (.inc 50)
  (.seq emitSweepRange65
  (.seq (zeroReg 50)
  (.seq (zeroReg 65)
        (zeroReg 52))))))))))

theorem emitRoundOracleAdvance65_spec {m : Nat} {w : List OutSym}
    (n off : Nat) (ρ : Regs 65) (pos : Nat)
    (hz : ZeroLt 50 ρ) (h50 : ρ 50 = 0) (h51 : ρ 51 = 0) (h52 : ρ 52 = 0)
    (hOff : ρ 53 = off)
    (h54 : ρ 54 = 0) (h55 : ρ 55 = 0) (h56 : ρ 56 = 0) (h57 : ρ 57 = 0)
    (h58 : ρ 58 = 0) (h59 : ρ 59 = 0) (h60 : ρ 60 = 0) (h61 : ρ 61 = 0)
    (h62 : ρ 62 = 0) (hN : ρ 63 = n) (h64 : ρ 64 = 0) (h65 : ρ 65 = 0)
    (hm : off + roundOracleWires n ≤ m) :
    Runs w emitRoundOracleAdvance65 ρ pos
      (setR ρ 53 (off + roundOracleWires n)) pos
      (roundOracleCost n m)
      (encodeQuantumGates ((roundOracleCircuit n).map (embedRange off m hm))) := by
  have s1 := loadSweepS65_spec (w := w) n ρ pos hz h52 hN
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 52 (sweepS n) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_z : ZeroLt 50 ρ1 := fun i hi => by rw [hρ1, setR66_ne' (by omega)]; exact hz i hi
  have h1_63 : ρ1 63 = n := by rw [hρ1, setR66_ne' (by decide), hN]
  have h1_65 : ρ1 65 = 0 := by rw [hρ1, setR66_ne' (by decide), h65]
  have s2 := loadAmp15_65_spec (w := w) n ρ1 pos h1_z h1_63 h1_65
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 65 (15 * ampR n) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_z : ZeroLt 50 ρ2 := fun i hi => by rw [hρ2, setR66_ne' (by omega)]; exact h1_z i hi
  have h2_63 : ρ2 63 = n := by rw [hρ2, setR66_ne' (by decide), h1_63]
  have s3 := addCopies_spec (w := w) (k := 65) 63 20 16 (by decide) (by decide) (by decide) 1 ρ2 pos (h2_z 16 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 20 (ρ2 20 + 1 * ρ2 63) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_20 : ρ3 20 = n := by rw [hρ3, setR_same, h2_z 20 (by decide), h2_63]; omega
  have s4 := div2Consume_spec (w := w) (k := 65) 20 64 (by decide) n ρ3 pos h3_20
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR (setR ρ3 20 0) 64 (ρ3 64 + n / 2) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := runs_dec (w := w) 64 ρ4 pos
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 64 (ρ4 64 - 1) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := runs_inc (w := w) 50 ρ5 pos
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 50 (ρ5 50 + 1) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := runs_inc (w := w) 50 ρ6 pos
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 50 (ρ6 50 + 1) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have h7_z : ZeroLt 50 ρ7 := fun i hi => by
    by_cases hi20 : i.val = 20
    · have : i = 20 := Fin.ext hi20; subst this
      rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide),
          hρ4, setR66_ne' (by decide), setR_same]
    · rw [hρ7, setR66_ne' (by omega), hρ6, setR66_ne' (by omega), hρ5, setR66_ne' (by omega),
          hρ4, setR66_ne' (by omega), setR66_ne' hi20, hρ3, setR66_ne' hi20]; exact h2_z i hi
  have h7_50 : ρ7 50 = 2 := by
    rw [hρ7, setR_same, hρ6, setR_same, hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide),
        setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide),
        hρ1, setR66_ne' (by decide), h50]
  have h7_51 : ρ7 51 = 0 := by
    rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide),
        hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide),
        hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h51]
  have h7_52 : ρ7 52 = sweepS n := by
    rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide),
        hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide),
        hρ2, setR66_ne' (by decide), hρ1, setR_same]
  have h7_53 : ρ7 53 = off := by
    rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide),
        hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide),
        hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hOff]
  have h7_54 : ρ7 54 = 0 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h54]
  have h7_55 : ρ7 55 = 0 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h55]
  have h7_56 : ρ7 56 = 0 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h56]
  have h7_57 : ρ7 57 = 0 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h57]
  have h7_58 : ρ7 58 = 0 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h58]
  have h7_59 : ρ7 59 = 0 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h59]
  have h7_60 : ρ7 60 = 0 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h60]
  have h7_61 : ρ7 61 = 0 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h61]
  have h7_62 : ρ7 62 = 0 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h62]
  have h7_63 : ρ7 63 = n := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), h2_63]
  have h7_64 : ρ7 64 = n / 2 - 1 := by
    rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR_same, hρ4, setR_same,
        hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h64]; omega
  have h7_65 : ρ7 65 = 15 * ampR n := by
    rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide),
        hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR_same]
  have s8 := emitSweepRange65_spec (m := m) (w := w) n (n / 2 + 2) (n / 2 - 1) 2 off ρ7 pos
    h7_z h7_50 h7_51 h7_52 h7_53 h7_54 h7_55 h7_56 h7_57 h7_58 h7_59 h7_60 h7_61 h7_62 h7_63 h7_64 h7_65
    (by omega) (by omega) hm
  change Runs w emitSweepRange65 ρ7 pos
    (setR (setR (setR ρ7 53 (off + roundOracleWires n)) 50 (2 + (n / 2 - 1))) 64 0) pos
    ((n / 2 - 1) * sweepStepCost n (n / 2 + 2) m + 2)
    (encodeQuantumGates ((roundOracleCircuit n).map (embedRange off m hm))) at s8
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR (setR (setR ρ7 53 (off + roundOracleWires n)) 50 (2 + (n / 2 - 1))) 64 0 := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h8_50 : ρ8 50 = 2 + (n / 2 - 1) := by rw [hρ8, setR66_ne' (by decide), setR_same]
  have s9 := zeroReg_spec (w := w) 50 (2 + (n / 2 - 1)) ρ8 pos h8_50
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 50 0 := ⟨_, rfl⟩; rw [← hρ9] at s9
  have h9_65 : ρ9 65 = 15 * ampR n := by
    rw [hρ9, setR66_ne' (by decide), hρ8, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h7_65]
  have s10 := zeroReg_spec (w := w) 65 (15 * ampR n) ρ9 pos h9_65
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 65 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have h10_52 : ρ10 52 = sweepS n := by
    rw [hρ10, setR66_ne' (by decide), hρ9, setR66_ne' (by decide), hρ8, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h7_52]
  have s11 := zeroReg_spec (w := w) 52 (sweepS n) ρ10 pos h10_52
  have h11_eq : setR ρ10 52 0 = setR ρ 53 (off + roundOracleWires n) := by
    funext i
    by_cases hi52 : i.val = 52
    · have : i = 52 := Fin.ext hi52; subst this; rw [setR_same, setR66_ne' (by decide), h52]
    · by_cases hi65 : i.val = 65
      · have : i = 65 := Fin.ext hi65; subst this; rw [setR66_ne' hi52, hρ10, setR_same, setR66_ne' (by decide), h65]
      · by_cases hi50 : i.val = 50
        · have : i = 50 := Fin.ext hi50; subst this; rw [setR66_ne' hi52, hρ10, setR66_ne' hi65, hρ9, setR_same, setR66_ne' (by decide), h50]
        · by_cases hi64 : i.val = 64
          · have : i = 64 := Fin.ext hi64; subst this
            rw [setR66_ne' hi52, hρ10, setR66_ne' hi65, hρ9, setR66_ne' hi50, hρ8, setR_same, setR66_ne' (by decide), h64]
          · by_cases hi53 : i.val = 53
            · have : i = 53 := Fin.ext hi53; subst this
              rw [setR66_ne' hi52, hρ10, setR66_ne' hi65, hρ9, setR66_ne' hi50, hρ8, setR66_ne' hi64, setR66_ne' hi50, setR_same, setR_same]
            · by_cases hi20 : i.val = 20
              · have : i = 20 := Fin.ext hi20; subst this
                rw [setR66_ne' hi52, hρ10, setR66_ne' hi65, hρ9, setR66_ne' hi50, hρ8, setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53,
                    h7_z 20 (by decide), setR66_ne' hi53, hz 20 (by decide)]
              · rw [setR66_ne' hi52, hρ10, setR66_ne' hi65, hρ9, setR66_ne' hi50, hρ8, setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53,
                    hρ7, setR66_ne' hi50, hρ6, setR66_ne' hi50, hρ5, setR66_ne' hi64, hρ4, setR66_ne' hi64, setR66_ne' hi20,
                    hρ3, setR66_ne' hi20, hρ2, setR66_ne' hi65, hρ1, setR66_ne' hi52, setR66_ne' hi53]
  rw [h11_eq] at s11
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  unfold roundOracleCost
  have hcnt_le : (n / 2 - 1) * sweepStepCost n (n / 2 + 2) m ≤ (n / 2) * sweepStepCost n (n / 2 + 2) m :=
    Nat.mul_le_mul_right _ (by omega)
  have hs_val : sweepS n = 6144 * (2 * n + 3) := rfl
  have ha_val : 15 * ampR n = 30 * (n + 4) := by unfold ampR; omega
  rw [h2_63]; omega

/-- Direct corollary matching `FactoringFamily.ffRoundQ n s hs`:
    running `emitRoundOracleAdvance65` at `off = ffQBlock n s` inside `m = ffTotalWires n`
    emits `encodeQuantumGates (ffRoundQ n s hs)` verbatim. -/
theorem emitRoundOracleAdvance65_ffRoundQ {w : List OutSym}
    (n s : Nat) (hs : s < ffR n) (ρ : Regs 65) (pos : Nat)
    (hz : ZeroLt 50 ρ) (h50 : ρ 50 = 0) (h51 : ρ 51 = 0) (h52 : ρ 52 = 0)
    (hOff : ρ 53 = ffQBlock n s)
    (h54 : ρ 54 = 0) (h55 : ρ 55 = 0) (h56 : ρ 56 = 0) (h57 : ρ 57 = 0)
    (h58 : ρ 58 = 0) (h59 : ρ 59 = 0) (h60 : ρ 60 = 0) (h61 : ρ 61 = 0)
    (h62 : ρ 62 = 0) (hN : ρ 63 = n) (h64 : ρ 64 = 0) (h65 : ρ 65 = 0) :
    Runs w emitRoundOracleAdvance65 ρ pos
      (setR ρ 53 (ffQBlock n s + roundOracleWires n)) pos
      (roundOracleCost n (ffTotalWires n))
      (encodeQuantumGates (ffRoundQ n s hs)) :=
  emitRoundOracleAdvance65_spec (m := ffTotalWires n) (w := w) n (ffQBlock n s) ρ pos
    hz h50 h51 h52 hOff h54 h55 h56 h57 h58 h59 h60 h61 h62 hN h64 h65 (ffQBlock_le n s hs)

/-! ## Part 5: Wire-Count Computation, `roundOracleFamily`, and `PUniformQuantum` -/

/-- Per-width step cost bound for `computeSweepWiresLoop65` when every width `w' ≤ Wmax`. -/
private theorem amp15_step_le (n : Nat) :
    1 * (16 * (15 * ampR n) + 10) + 10 ≤ 480 * n + 2000 := by
  unfold ampR; omega

def computeSweepWiresStepCost (n Wmax m : Nat) : Nat :=
  (Wmax + 1) * (496 * (Wmax + 1) + 96 * m + 304) +
  sweepL Wmax * (32 * sweepS n + 30) +
  sweepKR n Wmax * (16 * m + 20) +
  Wmax * (480 * n + 2000) + 1900 * m + 1300

/-- Loop `rCntW` (`64`) times over `w' = rW, rW + 1, ...`, adding `blockWiresR n w'` to `rOff` (`53`). -/
def computeSweepWiresLoop65 : Stmt 65 :=
  .whileNZ 64
    (.seq (addLin 50 51 16 2 1)
    (.seq (addCopies 50 20 16 1)
    (.seq (addMulLoop 20 65 60 16 1)
    (.seq loadStep1Wires65
    (.seq (addMulLoop 60 61 53 16 1)
    (.seq (zeroReg 61)
    (.seq (zeroReg 51)
    (.seq (.inc 50)
          (.dec 64)))))))))

theorem computeSweepWiresLoop65_spec {m : Nat} {w : List OutSym} (n Wmax : Nat) :
    ∀ (cnt w0 acc : Nat) (ρ : Regs 65) (pos : Nat),
      ZeroLt 50 ρ → ρ 50 = w0 → ρ 51 = 0 → ρ 52 = sweepS n → ρ 53 = acc →
      ρ 60 = 0 → ρ 61 = 0 → ρ 63 = n → ρ 64 = cnt → ρ 65 = 15 * ampR n →
      1 ≤ w0 → w0 + cnt ≤ Wmax + 1 →
      (hm : sweepWiresR n (List.range' w0 cnt) ≤ m) →
      Runs w computeSweepWiresLoop65 ρ pos
        (setR (setR (setR ρ 53 (acc + sweepWiresR n (List.range' w0 cnt))) 50 (w0 + cnt)) 64 0) pos
        (cnt * computeSweepWiresStepCost n Wmax m + 2) []
  | 0, w0, acc, ρ, pos, _, hW0, _, _, hAcc, _, _, _, hCnt, _, _, _, _ => by
    have hEq : setR (setR (setR ρ 53 (acc + sweepWiresR n (List.range' w0 0))) 50 (w0 + 0)) 64 0 = ρ := by
      funext i
      by_cases hi64 : i.val = 64
      · have : i = 64 := Fin.ext hi64; subst this; rw [setR_same, hCnt]
      · by_cases hi50 : i.val = 50
        · have : i = 50 := Fin.ext hi50; subst this; rw [setR66_ne' hi64, setR_same, hW0]; omega
        · by_cases hi53 : i.val = 53
          · have : i = 53 := Fin.ext hi53; subst this
            rw [setR66_ne' hi64, setR66_ne' hi50, setR_same, hAcc]; simp [List.range', sweepWiresR]
          · rw [setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53]
    rw [hEq]
    exact ⟨2, by omega, by simpa [computeSweepWiresLoop65] using Exec.whileZ (w := w) hCnt⟩
  | cnt + 1, w0, acc, ρ, pos, hz, hW0, h51, hS, hAcc, h60, h61, hN, hCnt, hAmp, hw0, hWmax, hm => by
    have hrange : List.range' w0 (cnt + 1) = w0 :: List.range' (w0 + 1) cnt := List.range'_succ
    have hm' : sweepWiresR n (List.range' (w0 + 1) cnt) + blockWiresR n w0 ≤ m := by
      rw [hrange] at hm; exact hm
    have hKpos : 1 ≤ sweepKR n w0 := by unfold sweepKR ampR; exact Nat.mul_pos (by omega) (by omega)
    have hstep_le : step1WiresNA w0 (sweepL w0) (sweepS n) ≤ m := by
      have : step1WiresNA w0 (sweepL w0) (sweepS n) * 1 ≤ step1WiresNA w0 (sweepL w0) (sweepS n) * sweepKR n w0 :=
        Nat.mul_le_mul_left _ hKpos
      unfold blockWiresR at hm'; omega
    have hw0_le : w0 ≤ m := by unfold step1WiresNA at hstep_le; omega
    have hL_le_jb : sweepL w0 ≤ jBudget w0 + 1 := by unfold sweepL jBudget; omega
    have hL_le_m : sweepL w0 ≤ 4 * m := by unfold sweepL; omega
    have s1 := addLin_spec (w := w) (k := 65) 50 51 16 (by decide) (by decide) (by decide) 2 1 ρ pos (hz 16 (by decide))
    obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 51 (ρ 51 + 2 * ρ 50 + 1) := ⟨_, rfl⟩; rw [← hρ1] at s1
    have h1_51 : ρ1 51 = sweepL w0 := by rw [hρ1, setR_same, h51, hW0]; unfold sweepL; omega
    have h1_50 : ρ1 50 = w0 := by rw [hρ1, setR66_ne' (by decide), hW0]
    have h1_16 : ρ1 16 = 0 := by rw [hρ1, setR66_ne' (by decide), hz 16 (by decide)]
    have s2 := addCopies_spec (w := w) (k := 65) 50 20 16 (by decide) (by decide) (by decide) 1 ρ1 pos h1_16
    obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 20 (ρ1 20 + 1 * ρ1 50) := ⟨_, rfl⟩; rw [← hρ2] at s2
    have h2_20 : ρ2 20 = w0 := by rw [hρ2, setR_same, h1_50, hρ1, setR66_ne' (by decide), hz 20 (by decide)]; omega
    have h2_16 : ρ2 16 = 0 := by rw [hρ2, setR66_ne' (by decide), h1_16]
    have h2_65 : ρ2 65 = 15 * ampR n := by rw [hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hAmp]
    have s3 := addMulLoop_spec (w := w) (k := 65) 20 65 60 16
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 w0 ρ2 pos h2_20 h2_16
    obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR (setR ρ2 20 0) 60 (ρ2 60 + 1 * w0 * ρ2 65) := ⟨_, rfl⟩; rw [← hρ3] at s3
    have h3_z : ZeroLt 50 ρ3 := fun i hi => by
      by_cases hi20 : i.val = 20
      · have : i = 20 := Fin.ext hi20; subst this; rw [hρ3, setR66_ne' (by decide), setR_same]
      · rw [hρ3, setR66_ne' (by omega), setR66_ne' hi20, hρ2, setR66_ne' hi20, hρ1, setR66_ne' (by omega)]; exact hz i hi
    have h3_50 : ρ3 50 = w0 := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), h1_50]
    have h3_51 : ρ3 51 = sweepL w0 := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), h1_51]
    have h3_52 : ρ3 52 = sweepS n := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hS]
    have h3_60 : ρ3 60 = sweepKR n w0 := by
      rw [hρ3, setR_same, h2_65, hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h60]
      unfold sweepKR; rw [Nat.zero_add, Nat.one_mul, Nat.mul_comm]
    have h3_61 : ρ3 61 = 0 := by rw [hρ3, setR66_ne' (by decide), setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h61]
    have s4 := loadStep1Wires65_spec (m := m) (w := w) w0 (sweepL w0) (sweepS n) ρ3 pos
      h3_z h3_50 h3_51 h3_52 h3_61 hw0 hL_le_jb hstep_le
    obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 61 (step1WiresNA w0 (sweepL w0) (sweepS n)) := ⟨_, rfl⟩; rw [← hρ4] at s4
    have h4_60 : ρ4 60 = sweepKR n w0 := by rw [hρ4, setR66_ne' (by decide), h3_60]
    have h4_61 : ρ4 61 = step1WiresNA w0 (sweepL w0) (sweepS n) := by rw [hρ4, setR_same]
    have h4_16 : ρ4 16 = 0 := by rw [hρ4, setR66_ne' (by decide), h3_z 16 (by decide)]
    have s5 := addMulLoop_spec (w := w) (k := 65) 60 61 53 16
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 (sweepKR n w0) ρ4 pos h4_60 h4_16
    obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR (setR ρ4 60 0) 53 (ρ4 53 + 1 * sweepKR n w0 * ρ4 61) := ⟨_, rfl⟩; rw [← hρ5] at s5
    have h5_61 : ρ5 61 = step1WiresNA w0 (sweepL w0) (sweepS n) := by
      rw [hρ5, setR66_ne' (by decide), setR66_ne' (by decide), h4_61]
    have s6 := zeroReg_spec (w := w) 61 (step1WiresNA w0 (sweepL w0) (sweepS n)) ρ5 pos h5_61
    obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 61 0 := ⟨_, rfl⟩; rw [← hρ6] at s6
    have h6_51 : ρ6 51 = sweepL w0 := by
      rw [hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), setR66_ne' (by decide), hρ4, setR66_ne' (by decide), h3_51]
    have s7 := zeroReg_spec (w := w) 51 (sweepL w0) ρ6 pos h6_51
    obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 51 0 := ⟨_, rfl⟩; rw [← hρ7] at s7
    have s8 := runs_inc (w := w) 50 ρ7 pos
    obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 50 (ρ7 50 + 1) := ⟨_, rfl⟩; rw [← hρ8] at s8
    have s9 := runs_dec (w := w) 64 ρ8 pos
    obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 64 (ρ8 64 - 1) := ⟨_, rfl⟩; rw [← hρ9] at s9
    have h9_eq : ρ9 = setR (setR (setR ρ 53 (acc + blockWiresR n w0)) 50 (w0 + 1)) 64 cnt := by
      funext i
      by_cases hi64 : i.val = 64
      · have : i = 64 := Fin.ext hi64; subst this
        rw [hρ9, setR_same, setR_same, hρ8, setR66_ne' (by decide), hρ7, setR66_ne' (by decide),
            hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), setR66_ne' (by decide),
            hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), setR66_ne' (by decide),
            hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hCnt]; omega
      · by_cases hi50 : i.val = 50
        · have : i = 50 := Fin.ext hi50; subst this
          rw [hρ9, setR66_ne' hi64, hρ8, setR_same, setR66_ne' hi64, setR_same,
              hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide),
              setR66_ne' (by decide), hρ4, setR66_ne' (by decide), h3_50]
        · by_cases hi53 : i.val = 53
          · have : i = 53 := Fin.ext hi53; subst this
            rw [hρ9, setR66_ne' hi64, hρ8, setR66_ne' hi50, hρ7, setR66_ne' (by decide),
                hρ6, setR66_ne' (by decide), hρ5, setR_same, setR66_ne' hi64, setR66_ne' hi50, setR_same,
                h4_61, hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), setR66_ne' (by decide),
                hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), hAcc]
            unfold blockWiresR; rw [Nat.one_mul, Nat.mul_comm]
          · by_cases hi51 : i.val = 51
            · have : i = 51 := Fin.ext hi51; subst this
              rw [hρ9, setR66_ne' hi64, hρ8, setR66_ne' hi50, hρ7, setR_same,
                  setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53, h51]
            · by_cases hi61 : i.val = 61
              · have : i = 61 := Fin.ext hi61; subst this
                rw [hρ9, setR66_ne' hi64, hρ8, setR66_ne' hi50, hρ7, setR66_ne' hi51, hρ6, setR_same,
                    setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53, h61]
              · by_cases hi60 : i.val = 60
                · have : i = 60 := Fin.ext hi60; subst this
                  rw [hρ9, setR66_ne' hi64, hρ8, setR66_ne' hi50, hρ7, setR66_ne' hi51, hρ6, setR66_ne' hi61,
                      hρ5, setR66_ne' hi53, setR_same, setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53, h60]
                · by_cases hi20 : i.val = 20
                  · have : i = 20 := Fin.ext hi20; subst this
                    rw [hρ9, setR66_ne' hi64, hρ8, setR66_ne' hi50, hρ7, setR66_ne' hi51, hρ6, setR66_ne' hi61,
                        hρ5, setR66_ne' hi53, setR66_ne' hi60, hρ4, setR66_ne' hi61, hρ3, setR66_ne' hi60, setR_same,
                        setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53, hz 20 (by decide)]
                  · rw [hρ9, setR66_ne' hi64, hρ8, setR66_ne' hi50, hρ7, setR66_ne' hi51, hρ6, setR66_ne' hi61,
                        hρ5, setR66_ne' hi53, setR66_ne' hi60, hρ4, setR66_ne' hi61, hρ3, setR66_ne' hi60, setR66_ne' hi20,
                        hρ2, setR66_ne' hi20, hρ1, setR66_ne' hi51, setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53]
    have ih := computeSweepWiresLoop65_spec (m := m) (w := w) n Wmax cnt (w0 + 1) (acc + blockWiresR n w0) ρ9 pos
      (fun i hi => by rw [h9_eq, setR66_ne' (by omega), setR66_ne' (by omega), setR66_ne' (by omega)]; exact hz i hi)
      (by rw [h9_eq, setR66_ne' (by decide), setR_same])
      (by rw [h9_eq, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h51])
      (by rw [h9_eq, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), hS])
      (by rw [h9_eq, setR66_ne' (by decide), setR66_ne' (by decide), setR_same])
      (by rw [h9_eq, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h60])
      (by rw [h9_eq, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h61])
      (by rw [h9_eq, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), hN])
      (by rw [h9_eq, setR_same])
      (by rw [h9_eq, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), hAmp])
      (by omega) (by omega) (by omega)
    have hbody := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9)))))))
    simp only [List.nil_append] at hbody
    obtain ⟨n1, hn1, e1⟩ := hbody
    obtain ⟨n2, hn2, e2⟩ := ih
    have hEndEq : setR (setR (setR ρ9 53 (acc + blockWiresR n w0 + sweepWiresR n (List.range' (w0 + 1) cnt))) 50 (w0 + 1 + cnt)) 64 0 =
        setR (setR (setR ρ 53 (acc + sweepWiresR n (List.range' w0 (cnt + 1)))) 50 (w0 + (cnt + 1))) 64 0 := by
      funext i
      by_cases hi64 : i.val = 64
      · have : i = 64 := Fin.ext hi64; subst this; rw [setR_same, setR_same]
      · by_cases hi50 : i.val = 50
        · have : i = 50 := Fin.ext hi50; subst this; rw [setR66_ne' hi64, setR_same, setR66_ne' hi64, setR_same]; omega
        · by_cases hi53 : i.val = 53
          · have : i = 53 := Fin.ext hi53; subst this
            rw [setR66_ne' hi64, setR66_ne' hi50, setR_same, setR66_ne' hi64, setR66_ne' hi50, setR_same, hrange]
            change acc + blockWiresR n w0 + sweepWiresR n (List.range' (w0 + 1) cnt) =
              acc + (sweepWiresR n (List.range' (w0 + 1) cnt) + blockWiresR n w0)
            omega
          · rw [setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53, setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53,
                h9_eq, setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53]
    rw [hEndEq] at e2
    have hmono1 : (w0 + 1) * (496 * (w0 + 1) + 96 * m + 304) ≤ (Wmax + 1) * (496 * (Wmax + 1) + 96 * m + 304) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmono2 : sweepL w0 * (32 * sweepS n + 30) ≤ sweepL Wmax * (32 * sweepS n + 30) :=
      Nat.mul_le_mul_right _ (by unfold sweepL; omega)
    have hmono3 : sweepKR n w0 * (1 * (16 * step1WiresNA w0 (sweepL w0) (sweepS n) + 10) + 10) ≤
        sweepKR n Wmax * (16 * m + 20) :=
      Nat.mul_le_mul (by unfold sweepKR; exact Nat.mul_le_mul_left _ (by omega)) (by omega)
    have hmono4 : w0 * (1 * (16 * (15 * ampR n) + 10) + 10) ≤ Wmax * (480 * n + 2000) :=
      Nat.mul_le_mul (by omega) (amp15_step_le n)
    have hmul_step : (cnt + 1) * computeSweepWiresStepCost n Wmax m + 2 =
        cnt * computeSweepWiresStepCost n Wmax m + 2 + computeSweepWiresStepCost n Wmax m := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hW0, h1_50, h2_65, h4_61] at hn1
    have hn1_le : n1 + 4 ≤ computeSweepWiresStepCost n Wmax m := by
      unfold computeSweepWiresStepCost; omega
    exact ⟨n1 + n2 + 4, by omega, by simpa [computeSweepWiresLoop65] using Exec.whileS (by rw [hCnt]; omega) e1 e2⟩

/-- Compute `roundOracleWires n` into `rOff` (`53`) from `rN` (`63`) = `n`, leaving all other registers unchanged. -/
def computeRoundOracleWires65 : Stmt 65 :=
  .seq loadSweepS65
  (.seq loadAmp15_65
  (.seq (addCopies 63 20 16 1)
  (.seq (div2Consume 20 64)
  (.seq (.dec 64)
  (.seq (.inc 50)
  (.seq (.inc 50)
  (.seq computeSweepWiresLoop65
  (.seq (zeroReg 50)
  (.seq (zeroReg 65)
        (zeroReg 52))))))))))

theorem computeRoundOracleWires65_spec {m : Nat} {w : List OutSym}
    (n : Nat) (ρ : Regs 65) (pos : Nat)
    (hz : ZeroLt 50 ρ) (h50 : ρ 50 = 0) (h51 : ρ 51 = 0) (h52 : ρ 52 = 0)
    (h53 : ρ 53 = 0) (h60 : ρ 60 = 0) (h61 : ρ 61 = 0)
    (hN : ρ 63 = n) (h64 : ρ 64 = 0) (h65 : ρ 65 = 0)
    (hm : roundOracleWires n ≤ m) :
    Runs w computeRoundOracleWires65 ρ pos (setR ρ 53 (roundOracleWires n)) pos
      ((n / 2) * computeSweepWiresStepCost n (n / 2 + 2) m + 1200000 * n + 1800000) [] := by
  have s1 := loadSweepS65_spec (w := w) n ρ pos hz h52 hN
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 52 (sweepS n) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_z : ZeroLt 50 ρ1 := fun i hi => by rw [hρ1, setR66_ne' (by omega)]; exact hz i hi
  have h1_63 : ρ1 63 = n := by rw [hρ1, setR66_ne' (by decide), hN]
  have h1_65 : ρ1 65 = 0 := by rw [hρ1, setR66_ne' (by decide), h65]
  have s2 := loadAmp15_65_spec (w := w) n ρ1 pos h1_z h1_63 h1_65
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 65 (15 * ampR n) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_z : ZeroLt 50 ρ2 := fun i hi => by rw [hρ2, setR66_ne' (by omega)]; exact h1_z i hi
  have h2_63 : ρ2 63 = n := by rw [hρ2, setR66_ne' (by decide), h1_63]
  have s3 := addCopies_spec (w := w) (k := 65) 63 20 16 (by decide) (by decide) (by decide) 1 ρ2 pos (h2_z 16 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 20 (ρ2 20 + 1 * ρ2 63) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_20 : ρ3 20 = n := by rw [hρ3, setR_same, h2_z 20 (by decide), h2_63]; omega
  have s4 := div2Consume_spec (w := w) (k := 65) 20 64 (by decide) n ρ3 pos h3_20
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR (setR ρ3 20 0) 64 (ρ3 64 + n / 2) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := runs_dec (w := w) 64 ρ4 pos
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 64 (ρ4 64 - 1) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := runs_inc (w := w) 50 ρ5 pos
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 50 (ρ5 50 + 1) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := runs_inc (w := w) 50 ρ6 pos
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 50 (ρ6 50 + 1) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have h7_z : ZeroLt 50 ρ7 := fun i hi => by
    by_cases hi20 : i.val = 20
    · have : i = 20 := Fin.ext hi20; subst this
      rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR_same]
    · rw [hρ7, setR66_ne' (by omega), hρ6, setR66_ne' (by omega), hρ5, setR66_ne' (by omega),
          hρ4, setR66_ne' (by omega), setR66_ne' hi20, hρ3, setR66_ne' hi20]; exact h2_z i hi
  have h7_50 : ρ7 50 = 2 := by
    rw [hρ7, setR_same, hρ6, setR_same, hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide),
        setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h50]
  have h7_51 : ρ7 51 = 0 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h51]
  have h7_52 : ρ7 52 = sweepS n := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR_same]
  have h7_53 : ρ7 53 = 0 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h53]
  have h7_60 : ρ7 60 = 0 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h60]
  have h7_61 : ρ7 61 = 0 := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h61]
  have h7_63 : ρ7 63 = n := by rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), h2_63]
  have h7_64 : ρ7 64 = n / 2 - 1 := by
    rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR_same, hρ4, setR_same,
        hρ3, setR66_ne' (by decide), hρ2, setR66_ne' (by decide), hρ1, setR66_ne' (by decide), h64]; omega
  have h7_65 : ρ7 65 = 15 * ampR n := by
    rw [hρ7, setR66_ne' (by decide), hρ6, setR66_ne' (by decide), hρ5, setR66_ne' (by decide),
        hρ4, setR66_ne' (by decide), setR66_ne' (by decide), hρ3, setR66_ne' (by decide), hρ2, setR_same]
  have s8 := computeSweepWiresLoop65_spec (m := m) (w := w) n (n / 2 + 2) (n / 2 - 1) 2 0 ρ7 pos
    h7_z h7_50 h7_51 h7_52 h7_53 h7_60 h7_61 h7_63 h7_64 h7_65 (by omega) (by omega) hm
  change Runs w computeSweepWiresLoop65 ρ7 pos
    (setR (setR (setR ρ7 53 (0 + roundOracleWires n)) 50 (2 + (n / 2 - 1))) 64 0) pos
    ((n / 2 - 1) * computeSweepWiresStepCost n (n / 2 + 2) m + 2) [] at s8
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR (setR (setR ρ7 53 (0 + roundOracleWires n)) 50 (2 + (n / 2 - 1))) 64 0 := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h8_50 : ρ8 50 = 2 + (n / 2 - 1) := by rw [hρ8, setR66_ne' (by decide), setR_same]
  have s9 := zeroReg_spec (w := w) 50 (2 + (n / 2 - 1)) ρ8 pos h8_50
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 50 0 := ⟨_, rfl⟩; rw [← hρ9] at s9
  have h9_65 : ρ9 65 = 15 * ampR n := by
    rw [hρ9, setR66_ne' (by decide), hρ8, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h7_65]
  have s10 := zeroReg_spec (w := w) 65 (15 * ampR n) ρ9 pos h9_65
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 65 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have h10_52 : ρ10 52 = sweepS n := by
    rw [hρ10, setR66_ne' (by decide), hρ9, setR66_ne' (by decide), hρ8, setR66_ne' (by decide), setR66_ne' (by decide), setR66_ne' (by decide), h7_52]
  have s11 := zeroReg_spec (w := w) 52 (sweepS n) ρ10 pos h10_52
  have h11_eq : setR ρ10 52 0 = setR ρ 53 (roundOracleWires n) := by
    funext i
    by_cases hi52 : i.val = 52
    · have : i = 52 := Fin.ext hi52; subst this; rw [setR_same, setR66_ne' (by decide), h52]
    · by_cases hi65 : i.val = 65
      · have : i = 65 := Fin.ext hi65; subst this; rw [setR66_ne' hi52, hρ10, setR_same, setR66_ne' (by decide), h65]
      · by_cases hi50 : i.val = 50
        · have : i = 50 := Fin.ext hi50; subst this; rw [setR66_ne' hi52, hρ10, setR66_ne' hi65, hρ9, setR_same, setR66_ne' (by decide), h50]
        · by_cases hi64 : i.val = 64
          · have : i = 64 := Fin.ext hi64; subst this
            rw [setR66_ne' hi52, hρ10, setR66_ne' hi65, hρ9, setR66_ne' hi50, hρ8, setR_same, setR66_ne' (by decide), h64]
          · by_cases hi53 : i.val = 53
            · have : i = 53 := Fin.ext hi53; subst this
              rw [setR66_ne' hi52, hρ10, setR66_ne' hi65, hρ9, setR66_ne' hi50, hρ8, setR66_ne' hi64, setR66_ne' hi50, setR_same, setR_same]; omega
            · by_cases hi20 : i.val = 20
              · have : i = 20 := Fin.ext hi20; subst this
                rw [setR66_ne' hi52, hρ10, setR66_ne' hi65, hρ9, setR66_ne' hi50, hρ8, setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53,
                    h7_z 20 (by decide), setR66_ne' hi53, hz 20 (by decide)]
              · rw [setR66_ne' hi52, hρ10, setR66_ne' hi65, hρ9, setR66_ne' hi50, hρ8, setR66_ne' hi64, setR66_ne' hi50, setR66_ne' hi53,
                    hρ7, setR66_ne' hi50, hρ6, setR66_ne' hi50, hρ5, setR66_ne' hi64, hρ4, setR66_ne' hi64, setR66_ne' hi20,
                    hρ3, setR66_ne' hi20, hρ2, setR66_ne' hi65, hρ1, setR66_ne' hi52, setR66_ne' hi53]
  rw [h11_eq] at s11
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have hcnt_le : (n / 2 - 1) * computeSweepWiresStepCost n (n / 2 + 2) m ≤
      (n / 2) * computeSweepWiresStepCost n (n / 2 + 2) m := Nat.mul_le_mul_right _ (by omega)
  have hs_val : sweepS n = 6144 * (2 * n + 3) := rfl
  have ha_val : 15 * ampR n = 30 * (n + 4) := by unfold ampR; omega
  rw [h2_63]; omega

/-- Standalone `QuantumFamily` instantiating `roundOracleCircuit n` on `n` input wires and
    `roundOracleWires n + 1` ancillas (so `output := ⟨0, _⟩` is valid for all `n : Nat`). -/
def roundOracleFamily (n : Nat) : QuantumCircuit n where
  ancillas := roundOracleWires n + 1
  gates := (roundOracleCircuit n).map
    (embedRange n (n + (roundOracleWires n + 1)) (by omega))
  output := ⟨0, by omega⟩

/-- Complete `Stmt 65` RM emitter for `roundOracleFamily`:
    from `regs0 65 n` (`ρ 0 = n`, rest 0), moves `n` to `rN` (`63`), computes `roundOracleWires n`,
    emits `encodeHeader (roundOracleWires n + 1) 0`, loads `rOff := n`, and runs
    `emitRoundOracleAdvance65`. -/
def emitRoundOracleFamily : Stmt 65 :=
  .seq (addCopies 0 63 16 1)
  (.seq (zeroReg 0)
  (.seq computeRoundOracleWires65
  (.seq (.inc 53)
  (.seq (emitQHeader 53 21 22 23 24 25)
  (.seq (zeroReg 53)
  (.seq (addCopies 63 53 16 1)
        emitRoundOracleAdvance65))))))

private theorem kIC_poly_bound_ro (W : Nat) : W + kIC W + 1 ≤ 200 * (W + 1) ^ 3 := by
  set P := W + 1
  have hP : 1 ≤ P := Nat.succ_pos W
  have hP12 : P ≤ P ^ 2 := by
    calc P = P * 1 := (Nat.mul_one P).symm
      _ ≤ P * P := Nat.mul_le_mul_left P hP
      _ = P ^ 2 := by rw [Nat.pow_two]
  have hP23 : P ^ 2 ≤ P ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP
  have hP13 : P ≤ P ^ 3 := Nat.le_trans hP12 hP23
  have h1_P3 : 1 ≤ P ^ 3 := Nat.le_trans hP hP13
  have hM : mulOutSize (W + 1) W ≤ 18 * P ^ 2 := by
    have hmc : mulOutSize (W + 1) W = (W + 1) + W * (13 * (W + 1) + 4) := by
      unfold mulOutSize stepSize modaddSize; congr 1; congr 1; omega
    rw [hmc]
    have h1 : W * (13 * (W + 1) + 4) ≤ P * (17 * P) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : P * (17 * P) = 17 * P ^ 2 := by rw [Nat.mul_left_comm, Nat.pow_two]
    omega
  have hPow : powSize W (jBudget W) ≤ 73 * P ^ 3 := by
    have h1 : powSize W (jBudget W) = (W + 1) + (2 * (W + 1) + 2) * mulOutSize (W + 1) W := by
      unfold powSize jBudget
      have ha : mulOutSize (W + 1) W + (2 * (W + 1) + 1) * mulOutSize (W + 1) W =
          (2 * (W + 1) + 2) * mulOutSize (W + 1) W := by
        rw [show 2 * (W + 1) + 2 = 1 + (2 * (W + 1) + 1) by omega, Nat.add_mul 1, Nat.one_mul]
      rw [Nat.add_assoc (W + 1), ha]
    have h2 : (2 * (W + 1) + 2) * mulOutSize (W + 1) W ≤ (4 * P) * (18 * P ^ 2) :=
      Nat.mul_le_mul (by omega) hM
    have h3 : (4 * P) * (18 * P ^ 2) = 72 * P ^ 3 := by
      rw [Nat.mul_assoc 4 P, Nat.mul_left_comm P 18 (P ^ 2), ← Nat.mul_assoc 4 18,
          Nat.mul_comm P (P ^ 2), ← Nat.pow_succ]
    omega
  have hEu : euSize W ≤ 35 * P ^ 2 := by
    rw [RMEmitGcdClean.euSize_closed]
    have h1 : (W + 1) * (18 * (W + 1) + 5) ≤ P * (23 * P) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : P * (23 * P) = 23 * P ^ 2 := by rw [Nat.mul_left_comm, Nat.pow_two]
    omega
  have hInv : invSize W ≤ 80 * P ^ 3 := by
    have hic : invSize W = 8 * (W + 1) + 2 + 2 * (W + 1) * euSize W := by
      unfold invSize invOutOff invLoopOff invStateSize invSteps geqSize; omega
    rw [hic]
    have h1 : 2 * (W + 1) * euSize W ≤ (2 * P) * (35 * P ^ 2) := Nat.mul_le_mul (by omega) hEu
    have h2 : (2 * P) * (35 * P ^ 2) = 70 * P ^ 3 := by
      rw [Nat.mul_assoc 2 P, Nat.mul_left_comm P 35 (P ^ 2), ← Nat.mul_assoc 2 35,
          Nat.mul_comm P (P ^ 2), ← Nat.pow_succ]
    omega
  have hKW : kW W ≤ 24 * P ^ 2 := by unfold kW coreWork; omega
  unfold kIC; omega

private theorem pow_mono_exp (P : Nat) (hP : 1 ≤ P) : ∀ {a b : Nat}, a ≤ b → P ^ a ≤ P ^ b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hP)

private theorem le_pow_of_pos (P : Nat) (hP : 1 ≤ P) (e : Nat) (he : 1 ≤ e) : P ≤ P ^ e := by
  simpa [Nat.pow_one] using pow_mono_exp P hP he

theorem roundOracleWires_poly_bound (n : Nat) : roundOracleWires n ≤ 50000000 * (n + 1) ^ 6 := by
  set P := n + 1
  have hP : 1 ≤ P := Nat.succ_pos n
  have hblk : ∀ w', w' ≤ n / 2 → blockWiresR n w' ≤ 50000000 * P ^ 5 := by
    intro w' hw'
    have hW1 : w' + 1 ≤ P := by omega
    have hW1_3 : (w' + 1) ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left hW1 3
    have hkic : w' + kIC w' + 1 ≤ 200 * P ^ 3 := Nat.le_trans (kIC_poly_bound_ro w') (Nat.mul_le_mul_left 200 hW1_3)
    have hL : sweepL w' ≤ 2 * P := by unfold sweepL; omega
    have hS : sweepS n ≤ 20000 * P := by unfold sweepS; omega
    have hLS : 2 * sweepL w' * sweepS n ≤ 80000 * P ^ 2 := by
      calc 2 * sweepL w' * sweepS n ≤ 2 * (2 * P) * (20000 * P) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL) hS
        _ = 80000 * P ^ 2 := by
            rw [← Nat.mul_assoc 2 2 P, Nat.mul_assoc (2 * 2) P, Nat.mul_left_comm P 20000 P,
                ← Nat.mul_assoc (2 * 2) 20000, Nat.pow_two]
    have hstep : step1WiresNA w' (sweepL w') (sweepS n) ≤ 100000 * P ^ 3 := by
      unfold step1WiresNA
      rw [kitSched_length]
      have hP23 : P ^ 2 ≤ P ^ 3 := pow_mono_exp P hP (by decide)
      have h13 : 1 ≤ P ^ 3 := Nat.le_trans hP (le_pow_of_pos P hP 3 (by decide))
      omega
    have hK : sweepKR n w' ≤ 120 * P ^ 2 := by
      unfold sweepKR ampR
      calc 15 * (2 * (n + 4)) * w' ≤ (120 * P) * P := Nat.mul_le_mul (by omega) (by omega)
        _ = 120 * P ^ 2 := by rw [Nat.mul_assoc, Nat.pow_two]
    unfold blockWiresR
    calc step1WiresNA w' (sweepL w') (sweepS n) * sweepKR n w'
      _ ≤ (100000 * P ^ 3) * (120 * P ^ 2) := Nat.mul_le_mul hstep hK
      _ = 12000000 * (P ^ 3 * P ^ 2) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (P ^ 3) 120 (P ^ 2), ← Nat.mul_assoc]
      _ = 12000000 * P ^ 5 := by rw [← Nat.pow_add]
      _ ≤ 50000000 * P ^ 5 := Nat.mul_le_mul_right _ (by decide)
  have hsum : ∀ ws : List Nat, (∀ w' ∈ ws, w' ≤ n / 2) → sweepWiresR n ws ≤ ws.length * (50000000 * P ^ 5) := by
    intro ws
    induction ws with
    | nil => intro _; simp [sweepWiresR]
    | cons w' ws ih =>
      intro hmem
      have hw' := hblk w' (hmem w' (List.mem_cons_self ..))
      have hws := ih (fun x hx => hmem x (List.mem_cons_of_mem w' hx))
      change sweepWiresR n ws + blockWiresR n w' ≤ (ws.length + 1) * (50000000 * P ^ 5)
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add hws hw'
  have hcand := hsum (candWidthsHalf n) (fun w' hw' => candWidthsHalf_le hw')
  have hlen : (candWidthsHalf n).length ≤ P := by unfold candWidthsHalf; rw [List.length_range']; omega
  calc roundOracleWires n
    _ ≤ (candWidthsHalf n).length * (50000000 * P ^ 5) := hcand
    _ ≤ P * (50000000 * P ^ 5) := Nat.mul_le_mul_right _ hlen
    _ = 50000000 * (P * P ^ 5) := by rw [Nat.mul_left_comm]
    _ = 50000000 * P ^ 6 := by rw [Nat.mul_comm P (P ^ 5), ← Nat.pow_succ]

private theorem roundOracleFamily_cost_bound (n m ro : Nat)
    (hm_pos : 1 ≤ m) (hro : ro ≤ 50000000 * (n + 1) ^ 6) (hm_le : m ≤ 60000000 * (n + 1) ^ 6) :
    (1 * (16 * n + 10) + 1) +
    ((6 * n + 2) +
    (((n / 2) * computeSweepWiresStepCost n (n / 2 + 2) m + 1200000 * n + 1800000) +
    (1 +
    ((96 * (ro + 1) + 96 * 0 + 18) +
    ((6 * (ro + 1) + 2) +
    ((1 * (16 * n + 10) + 1) +
     roundOracleCost n m)))))) ≤ 4000000000000000000000000 * (n + 1) ^ 14 := by
  set P := n + 1
  have hP : 1 ≤ P := Nat.succ_pos n
  have hP16 : P ≤ P ^ 6 := le_pow_of_pos P hP 6 (by decide)
  set Wmax := n / 2 + 2
  have hWmax1 : Wmax + 1 ≤ 3 * P := by omega
  have hLW : sweepL Wmax ≤ 5 * P := by unfold sweepL; omega
  have hSn : sweepS n ≤ 20000 * P := by unfold sweepS; omega
  have hKW : sweepKR n Wmax ≤ 360 * P ^ 2 := by
    unfold sweepKR ampR
    calc 15 * (2 * (n + 4)) * Wmax ≤ (120 * P) * (3 * P) := Nat.mul_le_mul (by omega) (by omega)
      _ = 360 * P ^ 2 := by rw [Nat.mul_assoc, Nat.mul_left_comm P 3 P, ← Nat.mul_assoc 120 3, Nat.pow_two]
  have hP69 : P ^ 6 ≤ P ^ 9 := pow_mono_exp P hP (by decide)
  have hP911 : P ^ 9 ≤ P ^ 11 := pow_mono_exp P hP (by decide)
  have hP1113 : P ^ 11 ≤ P ^ 13 := pow_mono_exp P hP (by decide)
  have hP614 : P ^ 6 ≤ P ^ 14 := pow_mono_exp P hP (by decide)
  have hP1314 : P ^ 13 ≤ P ^ 14 := pow_mono_exp P hP (by decide)
  have hP114 : P ≤ P ^ 14 := le_pow_of_pos P hP 14 (by decide)
  have h1_P6 : 1 ≤ P ^ 6 := Nat.le_trans hP hP16
  have h1_P9 : 1 ≤ P ^ 9 := Nat.le_trans h1_P6 hP69
  have h1_P11 : 1 ≤ P ^ 11 := Nat.le_trans h1_P9 hP911
  have h1_P13 : 1 ≤ P ^ 13 := Nat.le_trans h1_P11 hP1113
  have h1_P14 : 1 ≤ P ^ 14 := Nat.le_trans h1_P13 hP1314
  have hcu_le : ctrlUICRegNACost Wmax m ≤ 2000000000000000 * P ^ 9 := by
    unfold ctrlUICRegNACost
    have h1 : 731000 * m + 297000 ≤ 1028000 * m := by omega
    have h2 : (Wmax + 1) * ((Wmax + 1) * ((Wmax + 1) * (731000 * m + 297000))) ≤
        (3 * P) * ((3 * P) * ((3 * P) * (1028000 * (60000000 * P ^ 6)))) :=
      Nat.mul_le_mul hWmax1 (Nat.mul_le_mul hWmax1 (Nat.mul_le_mul hWmax1
        (Nat.le_trans h1 (Nat.mul_le_mul_left 1028000 hm_le))))
    have h3 : (3 * P) * ((3 * P) * ((3 * P) * (1028000 * (60000000 * P ^ 6)))) =
        1665360000000000 * P ^ 9 := by
      have ha : (3 * P) * (1028000 * (60000000 * P ^ 6)) = 185040000000000 * P ^ 7 := by
        rw [Nat.mul_assoc 3 P, ← Nat.mul_assoc 1028000 60000000 (P ^ 6),
            Nat.mul_left_comm P (1028000 * 60000000) (P ^ 6), ← Nat.mul_assoc 3 (1028000 * 60000000),
            Nat.mul_comm P (P ^ 6), ← Nat.pow_succ]
      have hb : (3 * P) * (185040000000000 * P ^ 7) = 555120000000000 * P ^ 8 := by
        rw [Nat.mul_assoc 3 P, Nat.mul_left_comm P 185040000000000 (P ^ 7),
            ← Nat.mul_assoc 3 185040000000000, Nat.mul_comm P (P ^ 7), ← Nat.pow_succ]
      have hc : (3 * P) * (555120000000000 * P ^ 8) = 1665360000000000 * P ^ 9 := by
        rw [Nat.mul_assoc 3 P, Nat.mul_left_comm P 555120000000000 (P ^ 8),
            ← Nat.mul_assoc 3 555120000000000, Nat.mul_comm P (P ^ 8), ← Nat.pow_succ]
      rw [ha, hb, hc]
    have h4 : 27000 * m + 19000 ≤ 3000000000000 * P ^ 9 := by
      calc 27000 * m + 19000 ≤ 46000 * m := by omega
        _ ≤ 46000 * (60000000 * P ^ 6) := Nat.mul_le_mul_left _ hm_le
        _ = 2760000000000 * P ^ 6 := by rw [← Nat.mul_assoc]
        _ ≤ 3000000000000 * P ^ 9 := Nat.mul_le_mul (by decide) hP69
    omega
  have hts_le : testStepCost Wmax m ≤ 3000000000000000 * P ^ 9 := by
    unfold testStepCost
    have h1 : 1400 * m + 300 ≤ 1000000000000000 * P ^ 9 := by
      calc 1400 * m + 300 ≤ 1700 * m := by omega
        _ ≤ 1700 * (60000000 * P ^ 6) := Nat.mul_le_mul_left _ hm_le
        _ = 102000000000 * P ^ 6 := by rw [← Nat.mul_assoc]
        _ ≤ 1000000000000000 * P ^ 9 := Nat.mul_le_mul (by decide) hP69
    omega
  have hbs_le : baseSelectCost Wmax (sweepL Wmax) (sweepS n) m ≤ 1000000000000000000000 * P ^ 11 := by
    unfold baseSelectCost
    have hA : sweepL Wmax * (2 * (sweepS n * (testStepCost Wmax m + 10) + 16 * sweepS n + 15) + 10) ≤
        800000000000000000000 * P ^ 11 := by
      have ht1 : testStepCost Wmax m + 10 ≤ 3100000000000000 * P ^ 9 := by omega
      have hs1 : sweepS n * (testStepCost Wmax m + 10) ≤ 62000000000000000000 * P ^ 10 := by
        calc sweepS n * (testStepCost Wmax m + 10)
          _ ≤ (20000 * P) * (3100000000000000 * P ^ 9) := Nat.mul_le_mul hSn ht1
          _ = 62000000000000000000 * P ^ 10 := by
              rw [Nat.mul_assoc, Nat.mul_left_comm P 3100000000000000 (P ^ 9),
                  ← Nat.mul_assoc 20000 3100000000000000, Nat.mul_comm P (P ^ 9), ← Nat.pow_succ]
      have hP110 : P ≤ P ^ 10 := le_pow_of_pos P hP 10 (by decide)
      have h110 : 1 ≤ P ^ 10 := Nat.le_trans hP hP110
      have hmid : 2 * (sweepS n * (testStepCost Wmax m + 10) + 16 * sweepS n + 15) + 10 ≤
          130000000000000000000 * P ^ 10 := by omega
      calc sweepL Wmax * (2 * (sweepS n * (testStepCost Wmax m + 10) + 16 * sweepS n + 15) + 10)
        _ ≤ (5 * P) * (130000000000000000000 * P ^ 10) := Nat.mul_le_mul hLW hmid
        _ = 650000000000000000000 * P ^ 11 := by
            rw [Nat.mul_assoc, Nat.mul_left_comm P 130000000000000000000 (P ^ 10),
                ← Nat.mul_assoc 5 130000000000000000000, Nat.mul_comm P (P ^ 10), ← Nat.pow_succ]
        _ ≤ 800000000000000000000 * P ^ 11 := Nat.mul_le_mul_right _ (by decide)
    have hB : (Wmax + 1) * (496 * (Wmax + 1) + 96 * m + 304) ≤ 100000000000000000000 * P ^ 11 := by
      have h1 : 496 * (Wmax + 1) + 96 * m + 304 ≤ 2000 * (60000000 * P ^ 6) := by omega
      calc (Wmax + 1) * (496 * (Wmax + 1) + 96 * m + 304)
        _ ≤ (3 * P) * (2000 * (60000000 * P ^ 6)) := Nat.mul_le_mul hWmax1 h1
        _ = 360000000000 * P ^ 7 := by
            rw [Nat.mul_assoc 3 P, ← Nat.mul_assoc 2000 60000000 (P ^ 6),
                Nat.mul_left_comm P (2000 * 60000000) (P ^ 6), ← Nat.mul_assoc 3 (2000 * 60000000),
                Nat.mul_comm P (P ^ 6), ← Nat.pow_succ]
        _ ≤ 100000000000000000000 * P ^ 11 := Nat.mul_le_mul (by decide) (pow_mono_exp P hP (a := 7) (b := 11) (by decide))
    have hC : Wmax * (96 * m + 17) ≤ 50000000000000000000 * P ^ 11 := by
      have h1 : 96 * m + 17 ≤ 200 * (60000000 * P ^ 6) := by omega
      calc Wmax * (96 * m + 17)
        _ ≤ (3 * P) * (200 * (60000000 * P ^ 6)) := Nat.mul_le_mul (by omega) h1
        _ = 36000000000 * P ^ 7 := by
            rw [Nat.mul_assoc 3 P, ← Nat.mul_assoc 200 60000000 (P ^ 6),
                Nat.mul_left_comm P (200 * 60000000) (P ^ 6), ← Nat.mul_assoc 3 (200 * 60000000),
                Nat.mul_comm P (P ^ 6), ← Nat.pow_succ]
        _ ≤ 50000000000000000000 * P ^ 11 := Nat.mul_le_mul (by decide) (pow_mono_exp P hP (a := 7) (b := 11) (by decide))
    have hD : sweepL Wmax * (32 * sweepS n + 30) + 2400 * m + 1400 ≤ 50000000000000000000 * P ^ 11 := by
      have h1 : sweepL Wmax * (32 * sweepS n + 30) ≤ (5 * P) * (700000 * P) := Nat.mul_le_mul hLW (by omega)
      have h2 : (5 * P) * (700000 * P) = 3500000 * P ^ 2 := by
        rw [Nat.mul_assoc, Nat.mul_left_comm P 700000 P, ← Nat.mul_assoc 5 700000, Nat.pow_two]
      have hP211 : P ^ 2 ≤ P ^ 11 := pow_mono_exp P hP (by decide)
      have hP611 : P ^ 6 ≤ P ^ 11 := pow_mono_exp P hP (by decide)
      omega
    omega
  have hkrun_le : kRunCost Wmax (sweepL Wmax) (sweepS n) (sweepKR n Wmax) m ≤
      1000000000000000000000000 * P ^ 13 := by
    unfold kRunCost
    have hP611 : P ^ 6 ≤ P ^ 11 := pow_mono_exp P hP (by decide)
    have h1 : baseSelectCost Wmax (sweepL Wmax) (sweepS n) m + 16 * m + 20 ≤
        2000000000000000000000 * P ^ 11 := by omega
    have hA : sweepKR n Wmax * (baseSelectCost Wmax (sweepL Wmax) (sweepS n) m + 16 * m + 20) ≤
        720000000000000000000000 * P ^ 13 := by
      calc sweepKR n Wmax * (baseSelectCost Wmax (sweepL Wmax) (sweepS n) m + 16 * m + 20)
        _ ≤ (360 * P ^ 2) * (2000000000000000000000 * P ^ 11) := Nat.mul_le_mul hKW h1
        _ = 720000000000000000000000 * (P ^ 2 * P ^ 11) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (P ^ 2) 2000000000000000000000 (P ^ 11), ← Nat.mul_assoc]
        _ = 720000000000000000000000 * P ^ 13 := by rw [← Nat.pow_add]
    have hB : (Wmax + 1) * (496 * (Wmax + 1) + 96 * m + 304) + sweepL Wmax * (32 * sweepS n + 30) + 1900 * m + 1200 ≤
        100000000000000000000000 * P ^ 13 := by
      have h1' : (Wmax + 1) * (496 * (Wmax + 1) + 96 * m + 304) ≤ (3 * P) * (2000 * (60000000 * P ^ 6)) :=
        Nat.mul_le_mul hWmax1 (by omega)
      have h2' : (3 * P) * (2000 * (60000000 * P ^ 6)) = 360000000000 * P ^ 7 := by
        rw [Nat.mul_assoc 3 P, ← Nat.mul_assoc 2000 60000000 (P ^ 6),
            Nat.mul_left_comm P (2000 * 60000000) (P ^ 6), ← Nat.mul_assoc 3 (2000 * 60000000),
            Nat.mul_comm P (P ^ 6), ← Nat.pow_succ]
      have h3' : sweepL Wmax * (32 * sweepS n + 30) ≤ (5 * P) * (700000 * P) := Nat.mul_le_mul hLW (by omega)
      have h4' : (5 * P) * (700000 * P) = 3500000 * P ^ 2 := by
        rw [Nat.mul_assoc, Nat.mul_left_comm P 700000 P, ← Nat.mul_assoc 5 700000, Nat.pow_two]
      have hP713 : P ^ 7 ≤ P ^ 13 := pow_mono_exp P hP (by decide)
      have hP213 : P ^ 2 ≤ P ^ 13 := pow_mono_exp P hP (by decide)
      have hP613 : P ^ 6 ≤ P ^ 13 := pow_mono_exp P hP (by decide)
      omega
    omega
  have hsw_le : sweepStepCost n Wmax m ≤ 2000000000000000000000000 * P ^ 13 := by
    unfold sweepStepCost
    have h1 : Wmax * (480 * n + 2000) ≤ (3 * P) * (2500 * P) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (3 * P) * (2500 * P) = 7500 * P ^ 2 := by
      rw [Nat.mul_assoc, Nat.mul_left_comm P 2500 P, ← Nat.mul_assoc 3 2500, Nat.pow_two]
    have hP213 : P ^ 2 ≤ P ^ 13 := pow_mono_exp P hP (by decide)
    have hP613 : P ^ 6 ≤ P ^ 13 := pow_mono_exp P hP (by decide)
    omega
  have hro_le : roundOracleCost n m ≤ 2500000000000000000000000 * P ^ 14 := by
    unfold roundOracleCost
    have h1 : (n / 2) * sweepStepCost n Wmax m ≤ P * (2000000000000000000000000 * P ^ 13) :=
      Nat.mul_le_mul (by omega) hsw_le
    have h2 : P * (2000000000000000000000000 * P ^ 13) = 2000000000000000000000000 * P ^ 14 := by
      rw [Nat.mul_left_comm, Nat.mul_comm P (P ^ 13), ← Nat.pow_succ]
    change (n / 2) * sweepStepCost n Wmax m + 1200000 * n + 1800000 ≤ 2500000000000000000000000 * P ^ 14
    omega
  have hcomp_le : (n / 2) * computeSweepWiresStepCost n Wmax m + 1200000 * n + 1800000 ≤
      1000000000000000000000000 * P ^ 14 := by
    have hstep_c : computeSweepWiresStepCost n Wmax m ≤ 1000000000000000000000 * P ^ 13 := by
      unfold computeSweepWiresStepCost
      have h1 : (Wmax + 1) * (496 * (Wmax + 1) + 96 * m + 304) ≤ (3 * P) * (2000 * (60000000 * P ^ 6)) :=
        Nat.mul_le_mul hWmax1 (by omega)
      have h2 : (3 * P) * (2000 * (60000000 * P ^ 6)) = 360000000000 * P ^ 7 := by
        rw [Nat.mul_assoc 3 P, ← Nat.mul_assoc 2000 60000000 (P ^ 6),
            Nat.mul_left_comm P (2000 * 60000000) (P ^ 6), ← Nat.mul_assoc 3 (2000 * 60000000),
            Nat.mul_comm P (P ^ 6), ← Nat.pow_succ]
      have h3 : sweepL Wmax * (32 * sweepS n + 30) ≤ (5 * P) * (700000 * P) := Nat.mul_le_mul hLW (by omega)
      have h4 : (5 * P) * (700000 * P) = 3500000 * P ^ 2 := by
        rw [Nat.mul_assoc, Nat.mul_left_comm P 700000 P, ← Nat.mul_assoc 5 700000, Nat.pow_two]
      have h5 : sweepKR n Wmax * (16 * m + 20) ≤ (360 * P ^ 2) * (36 * (60000000 * P ^ 6)) :=
        Nat.mul_le_mul hKW (by omega)
      have h6 : (360 * P ^ 2) * (36 * (60000000 * P ^ 6)) = 777600000000 * P ^ 8 := by
        rw [Nat.mul_assoc 360 (P ^ 2), ← Nat.mul_assoc 36 60000000 (P ^ 6),
            Nat.mul_left_comm (P ^ 2) (36 * 60000000) (P ^ 6), ← Nat.mul_assoc 360 (36 * 60000000),
            ← Nat.pow_add]
      have h7 : Wmax * (480 * n + 2000) ≤ (3 * P) * (2500 * P) := Nat.mul_le_mul (by omega) (by omega)
      have h8 : (3 * P) * (2500 * P) = 7500 * P ^ 2 := by
        rw [Nat.mul_assoc, Nat.mul_left_comm P 2500 P, ← Nat.mul_assoc 3 2500, Nat.pow_two]
      have hP713 : P ^ 7 ≤ P ^ 13 := pow_mono_exp P hP (by decide)
      have hP813 : P ^ 8 ≤ P ^ 13 := pow_mono_exp P hP (by decide)
      have hP213 : P ^ 2 ≤ P ^ 13 := pow_mono_exp P hP (by decide)
      have hP613 : P ^ 6 ≤ P ^ 13 := pow_mono_exp P hP (by decide)
      omega
    have h1 : (n / 2) * computeSweepWiresStepCost n Wmax m ≤ P * (1000000000000000000000 * P ^ 13) :=
      Nat.mul_le_mul (by omega) hstep_c
    have h2 : P * (1000000000000000000000 * P ^ 13) = 1000000000000000000000 * P ^ 14 := by
      rw [Nat.mul_left_comm, Nat.mul_comm P (P ^ 13), ← Nat.pow_succ]
    omega
  change (1 * (16 * n + 10) + 1) + ((6 * n + 2) + (((n / 2) * computeSweepWiresStepCost n Wmax m + 1200000 * n + 1800000) +
    (1 + ((96 * (ro + 1) + 96 * 0 + 18) + ((6 * (ro + 1) + 2) + ((1 * (16 * n + 10) + 1) +
    roundOracleCost n m)))))) ≤ 4000000000000000000000000 * P ^ 14
  omega

/-- **PROVED (zero `sorry`).** The full Stage 4 amplified width-sweep round-oracle circuit family
    `roundOracleFamily` (`FactoringFamily.roundOracleCircuit n`) is polynomial-time uniform
    (`PUniformQuantum roundOracleFamily`) in `O((n + 1) ^ 14)` register-machine steps
    (`≤ 4000000000000000000000000 * (n + 1) ^ 14`). -/
theorem roundOracleFamily_pUniform : PUniformQuantum roundOracleFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitRoundOracleFamily
    (fun n => encodeQuantumCircuit (roundOracleFamily n))
    (fun n => 4000000000000000000000000 * (n + 1) ^ 14)
    (⟨4000000000000000000000000, 14, fun _ => Nat.le_refl _⟩)
    (fun n => by
      set m := n + (roundOracleWires n + 1)
      have h0 : regs0 65 n 0 = n := by unfold regs0; simp
      have hz1 : ∀ i : Fin 66, 1 ≤ i.val → regs0 65 n i = 0 := fun i hi => by
        unfold regs0; split
        · next he => omega
        · rfl
      have s1 := addCopies_spec (w := []) (k := 65) 0 63 16 (by decide) (by decide) (by decide) 1 (regs0 65 n) 0 (hz1 16 (by decide))
      obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR (regs0 65 n) 63 (regs0 65 n 63 + 1 * regs0 65 n 0) := ⟨_, rfl⟩; rw [← hρ1] at s1
      have h1_0 : ρ1 0 = n := by rw [hρ1, setR66_ne' (by decide), h0]
      have s2 := zeroReg_spec (w := []) 0 n ρ1 0 h1_0
      obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 0 0 := ⟨_, rfl⟩; rw [← hρ2] at s2
      have h2_z : ZeroLt 50 ρ2 := fun i hi => by
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [hρ2, setR_same]
        · rw [hρ2, setR66_ne' hi0, hρ1, setR66_ne' (by omega)]; exact hz1 i (by omega)
      have h2_hi : ∀ j : Fin 66, j.val ≠ 0 → j.val ≠ 63 → ρ2 j = 0 := fun j hj0 hj63 => by
        rw [hρ2, setR66_ne' hj0, hρ1, setR66_ne' hj63]; exact hz1 j (by omega)
      have h2_63 : ρ2 63 = n := by rw [hρ2, setR66_ne' (by decide), hρ1, setR_same, hz1 63 (by decide), h0]; omega
      have s3 := computeRoundOracleWires65_spec (m := m) (w := []) n ρ2 0
        h2_z (h2_hi 50 (by decide) (by decide)) (h2_hi 51 (by decide) (by decide))
        (h2_hi 52 (by decide) (by decide)) (h2_hi 53 (by decide) (by decide))
        (h2_hi 60 (by decide) (by decide)) (h2_hi 61 (by decide) (by decide))
        h2_63 (h2_hi 64 (by decide) (by decide)) (h2_hi 65 (by decide) (by decide)) (by omega)
      obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 53 (roundOracleWires n) := ⟨_, rfl⟩; rw [← hρ3] at s3
      have s4 := runs_inc (w := []) 53 ρ3 0
      obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 53 (ρ3 53 + 1) := ⟨_, rfl⟩; rw [← hρ4] at s4
      have h4_53 : ρ4 53 = roundOracleWires n + 1 := by rw [hρ4, setR_same, hρ3, setR_same]
      have h4_z : ZeroLt 50 ρ4 := fun i hi => by rw [hρ4, setR66_ne' (by omega), hρ3, setR66_ne' (by omega)]; exact h2_z i hi
      have s5 := emitQHeader_spec (w := []) (k := 65) 53 21 22 23 24 25
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ4 0 (h4_z 22 (by decide)) (h4_z 23 (by decide)) (h4_z 24 (by decide)) (h4_z 25 (by decide))
      rw [h4_53, h4_z 21 (by decide)] at s5
      have s6 := zeroReg_spec (w := []) 53 (roundOracleWires n + 1) ρ4 0 h4_53
      obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ4 53 0 := ⟨_, rfl⟩; rw [← hρ6] at s6
      have h6_16 : ρ6 16 = 0 := by rw [hρ6, setR66_ne' (by decide), h4_z 16 (by decide)]
      have h6_63 : ρ6 63 = n := by rw [hρ6, setR66_ne' (by decide), hρ4, setR66_ne' (by decide), hρ3, setR66_ne' (by decide), h2_63]
      have s7 := addCopies_spec (w := []) (k := 65) 63 53 16 (by decide) (by decide) (by decide) 1 ρ6 0 h6_16
      obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 53 (ρ6 53 + 1 * ρ6 63) := ⟨_, rfl⟩; rw [← hρ7] at s7
      have h7_z : ZeroLt 50 ρ7 := fun i hi => by rw [hρ7, setR66_ne' (by omega), hρ6, setR66_ne' (by omega)]; exact h4_z i hi
      have h7_hi : ∀ j : Fin 66, j.val ≠ 0 → j.val ≠ 53 → j.val ≠ 63 → ρ7 j = 0 := fun j hj0 hj53 hj63 => by
        rw [hρ7, setR66_ne' hj53, hρ6, setR66_ne' hj53, hρ4, setR66_ne' hj53, hρ3, setR66_ne' hj53]; exact h2_hi j hj0 hj63
      have h7_53 : ρ7 53 = n := by rw [hρ7, setR_same, h6_63, hρ6, setR_same]; omega
      have h7_63 : ρ7 63 = n := by rw [hρ7, setR66_ne' (by decide), h6_63]
      have s8 := emitRoundOracleAdvance65_spec (m := m) (w := []) n n ρ7 0
        h7_z (h7_hi 50 (by decide) (by decide) (by decide)) (h7_hi 51 (by decide) (by decide) (by decide))
        (h7_hi 52 (by decide) (by decide) (by decide)) h7_53
        (h7_hi 54 (by decide) (by decide) (by decide)) (h7_hi 55 (by decide) (by decide) (by decide))
        (h7_hi 56 (by decide) (by decide) (by decide)) (h7_hi 57 (by decide) (by decide) (by decide))
        (h7_hi 58 (by decide) (by decide) (by decide)) (h7_hi 59 (by decide) (by decide) (by decide))
        (h7_hi 60 (by decide) (by decide) (by decide)) (h7_hi 61 (by decide) (by decide) (by decide))
        (h7_hi 62 (by decide) (by decide) (by decide)) h7_63
        (h7_hi 64 (by decide) (by decide) (by decide)) (h7_hi 65 (by decide) (by decide) (by decide))
        (by omega)
      have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
      simp only [List.nil_append] at hseq
      have hout : encodeHeader (roundOracleWires n + 1) 0 ++
          encodeQuantumGates ((roundOracleCircuit n).map (embedRange n m (by omega))) =
          encodeQuantumCircuit (roundOracleFamily n) := by
        unfold encodeQuantumCircuit roundOracleFamily; rfl
      rw [hout] at hseq
      refine ⟨setR ρ7 53 (n + roundOracleWires n), 0, runs_mono ?_ hseq⟩
      rw [h0, h6_63]
      have hro := roundOracleWires_poly_bound n
      have hP16 : n + 1 ≤ (n + 1) ^ 6 := le_pow_of_pos (n + 1) (Nat.succ_pos n) 6 (by decide)
      exact roundOracleFamily_cost_bound n m (roundOracleWires n) (by omega) hro (by omega))

end PvsBQP.Stage4.RMEmitRoundOracle
