import Stage4RMEmitParse

/-!
# Stage 4 — Full Register-Machine Emitter for `Stage4ParseAG.parsePairG`

Composes the proved `RM.Stmt` emitters from `Stage4RMEmit`, `Stage4RMEmitAG`,
`Stage4RMEmitAnd`, and `Stage4RMEmitParse` into a single `Stmt 12` program
`emitParsePair` that emits the **entire** clean-ancilla reversible `AG` parser
`Stage4ParseAG.parsePairG n n (2 * n) (3 * n) (3 * n + 1)` — including:
- the outer loop `s = 0 .. n / 2 - 1` (`parsePairLoopG`),
- both conditional boundary branches (`if s = 0` and `if 2 * s + 2 = n`),
- forward flags (`evenCopyG` + 4 fixed gates + 2 conditional gates),
- AND-chain (`andChainAux`),
- controlled copies (`vOut`, `oddCCopyG` into `Nb`, `ccopyG` into `Kb`),
- full Bennett uncomputation (`andChainAux.reverse` + `parseStepFlags.reverse`),

and proves end-to-end P-uniformity via `Stage4PolySize.polyTime_of_rm`:
  **`theorem parsePairFamily_pUniform : PUniformQuantum parsePairFamily`**

Zero `sorry`, zero `admit`, zero `native_decide`; axioms ⊆ `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP.Stage4.RMEmitParseFull

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PostProc
open PvsBQP.Stage4.ParseAG
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitAnd
open PvsBQP.Stage4.RMEmitParse
open PvsBQP.Stage4.PolySize

/-! ## 1. Elementary register-machine helpers -/

private theorem runs_skip {k : Nat} {w : List OutSym} (ρ : Regs k) (p : Nat) :
    Runs w .skip ρ p ρ p 0 [] :=
  ⟨0, Nat.le_refl 0, Exec.skip ρ p⟩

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

private theorem runs_ifZT {k : Nat} {w : List OutSym} {r : Fin (k + 1)} {a b : Stmt k}
    {ρ ρ' : Regs k} {p p' bd : Nat} {o : List OutSym}
    (hr : ρ r = 0) (ha : Runs w a ρ p ρ' p' bd o) :
    Runs w (.ifZ r a b) ρ p ρ' p' (bd + 2) o := by
  obtain ⟨c, hc, he⟩ := ha
  exact ⟨c + 2, by omega, Exec.ifZT hr he⟩

private theorem runs_ifZF {k : Nat} {w : List OutSym} {r : Fin (k + 1)} {a b : Stmt k}
    {ρ ρ' : Regs k} {p p' bd : Nat} {o : List OutSym}
    (hr : ρ r ≠ 0) (hb : Runs w b ρ p ρ' p' bd o) :
    Runs w (.ifZ r a b) ρ p ρ' p' (bd + 4) o := by
  obtain ⟨c, hc, he⟩ := hb
  exact ⟨c + 4, by omega, Exec.ifZF hr he⟩

private def zeroReg {k : Nat} (r : Fin (k + 1)) : Stmt k := .whileNZ r (.dec r)

private theorem zeroReg_spec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) :
    ∀ (v : Nat) (ρ : Regs k) (p : Nat), ρ r = v →
      Runs w (zeroReg r) ρ p (setR ρ r 0) p (6 * v + 2) []
  | 0, ρ, p, hv => by
    have hρ : setR ρ r 0 = ρ := by
      funext j; by_cases h : j = r
      · subst h; simp [setR_same, hv]
      · rw [setR_other _ _ h]
    rw [hρ]
    exact ⟨2, Nat.le_refl 2, Exec.whileZ hv⟩
  | v + 1, ρ, p, hv => by
    have hdec := runs_dec (w := w) r ρ p
    have hnext : setR ρ r (ρ r - 1) r = v := by simp [setR_same, hv]
    have hrec := zeroReg_spec (w := w) r v (setR ρ r (ρ r - 1)) p hnext
    obtain ⟨c1, hc1, he1⟩ := hdec
    obtain ⟨c2, hc2, he2⟩ := hrec
    have hset : setR (setR ρ r (ρ r - 1)) r 0 = setR ρ r 0 := by
      funext j; by_cases h : j = r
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
    ∀ (a : Nat) (ρ : Regs k) (p : Nat), ρ tmp = 0 →
      Runs w (addCopies src dst tmp a) ρ p (setR ρ dst (ρ dst + a * ρ src)) p
        (a * (15 * ρ src + 4) + 1) []
  | 0, ρ, p, _ => by
    have hρ : setR ρ dst (ρ dst + 0 * ρ src) = ρ := by
      funext j; by_cases h : j = dst
      · subst h; simp [setR_same]
      · rw [setR_other _ _ h]
    rw [hρ]; exact ⟨0, by omega, Exec.skip ρ p⟩
  | a + 1, ρ, p, htmp => by
    have h1 := copy_spec (w := w) src dst tmp hsd hst hdt ρ p htmp
    set ρ1 := setR ρ dst (ρ dst + ρ src)
    have htmp1 : ρ1 tmp = 0 := by simp [ρ1, setR_other, hdt.symm, htmp]
    have hsrc1 : ρ1 src = ρ src := by simp [ρ1, setR_other, hsd]
    have h2 := addCopies_spec (w := w) src dst tmp hsd hst hdt a ρ1 p htmp1
    have hset : setR ρ1 dst (ρ1 dst + a * ρ1 src) = setR ρ dst (ρ dst + (a + 1) * ρ src) := by
      funext j; by_cases h : j = dst
      · subst h
        simp only [setR_same, ρ1, hsrc1]
        rw [Nat.add_mul, Nat.one_mul]; omega
      · simp [ρ1, setR_other _ _ h]
    rw [hset, hsrc1] at h2
    exact runs_rw (h1.seq h2) (by rw [Nat.add_mul, Nat.one_mul]; omega) (by simp)

private def addIncs {k : Nat} (r : Fin (k + 1)) : Nat → Stmt k
  | 0 => .skip
  | b + 1 => .seq (addIncs r b) (.inc r)

private theorem addIncs_spec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) :
    ∀ (b : Nat) (ρ : Regs k) (p : Nat),
      Runs w (addIncs r b) ρ p (setR ρ r (ρ r + b)) p b []
  | 0, ρ, p => by
    have hρ : setR ρ r (ρ r + 0) = ρ := by
      funext j; by_cases h : j = r
      · subst h; simp [setR_same]
      · rw [setR_other _ _ h]
    rw [hρ]; exact ⟨0, Nat.le_refl 0, Exec.skip ρ p⟩
  | b + 1, ρ, p => by
    have h1 := addIncs_spec (w := w) r b ρ p
    have h2 := runs_inc (w := w) r (setR ρ r (ρ r + b)) p
    have hset : setR (setR ρ r (ρ r + b)) r (setR ρ r (ρ r + b) r + 1) =
        setR ρ r (ρ r + (b + 1)) := by
      funext j; by_cases h : j = r
      · subst h; simp [setR_same]; omega
      · simp [setR_other _ _ h]
    rw [hset] at h2
    exact runs_rw (h1.seq h2) (by omega) (by simp)

/-- Set `dst := a * ρ rN + b * ρ rS + c`, assuming `ρ dst = 0` and `ρ tmp = 0`. -/
private def setLin2 {k : Nat} (rN rS dst tmp : Fin (k + 1)) (a b c : Nat) : Stmt k :=
  .seq (addCopies rN dst tmp a) (.seq (addCopies rS dst tmp b) (addIncs dst c))

private theorem setLin2_spec {k : Nat} {w : List OutSym} (rN rS dst tmp : Fin (k + 1))
    (hNd : rN ≠ dst) (hNt : rN ≠ tmp) (hSd : rS ≠ dst) (hSt : rS ≠ tmp) (hdt : dst ≠ tmp)
    (a b c : Nat) (ρ : Regs k) (p : Nat) (hdst : ρ dst = 0) (htmp : ρ tmp = 0) :
    Runs w (setLin2 rN rS dst tmp a b c) ρ p
      (setR ρ dst (a * ρ rN + b * ρ rS + c)) p
      (a * (15 * ρ rN + 4) + b * (15 * ρ rS + 4) + c + 2) [] := by
  have h1 := addCopies_spec (w := w) rN dst tmp hNd hNt hdt a ρ p htmp
  rw [hdst, Nat.zero_add] at h1
  set ρ1 := setR ρ dst (a * ρ rN)
  have h2 := addCopies_spec (w := w) rS dst tmp hSd hSt hdt b ρ1 p
    (by simp [ρ1, setR_other, hdt.symm, htmp])
  have hρ1_s : ρ1 rS = ρ rS := by simp [ρ1, setR_other, hSd]
  have hset2 : setR ρ1 dst (ρ1 dst + b * ρ1 rS) = setR ρ dst (a * ρ rN + b * ρ rS) := by
    funext j; by_cases h : j = dst
    · subst h; simp [ρ1, setR_same, hρ1_s]
    · simp [ρ1, setR_other _ _ h]
  rw [hset2, hρ1_s] at h2
  set ρ2 := setR ρ dst (a * ρ rN + b * ρ rS)
  have h3 := addIncs_spec (w := w) dst c ρ2 p
  have hset3 : setR ρ2 dst (ρ2 dst + c) = setR ρ dst (a * ρ rN + b * ρ rS + c) := by
    funext j; by_cases h : j = dst
    · subst h; simp [ρ2, setR_same]
    · simp [ρ2, setR_other _ _ h]
  rw [hset3] at h3
  exact runs_rw (h1.seq (h2.seq h3)) (by omega) (by simp)

/-- Saturating subtraction loop: `while rSub ≠ 0 do (dec rDst; dec rSub)`. -/
private def subLoop {k : Nat} (rDst rSub : Fin (k + 1)) : Stmt k :=
  .whileNZ rSub (.seq (.dec rDst) (.dec rSub))

private theorem subLoop_spec {k : Nat} {w : List OutSym} (rDst rSub : Fin (k + 1))
    (hne : rDst ≠ rSub) :
    ∀ (b : Nat) (ρ : Regs k) (p : Nat), ρ rSub = b →
      Runs w (subLoop rDst rSub) ρ p (setR (setR ρ rDst (ρ rDst - b)) rSub 0) p
        (8 * b + 2) []
  | 0, ρ, p, hb => by
    have hρ : setR (setR ρ rDst (ρ rDst - 0)) rSub 0 = ρ := by
      funext j; by_cases h1 : j = rSub
      · subst h1; simp [setR_same, hb]
      · by_cases h2 : j = rDst
        · subst h2; simp [setR_other _ _ h1, setR_same]
        · simp [setR_other _ _ h1, setR_other _ _ h2]
    rw [hρ]
    exact ⟨2, Nat.le_refl 2, Exec.whileZ hb⟩
  | b + 1, ρ, p, hb => by
    have hnz : ρ rSub ≠ 0 := by omega
    have h1 := runs_dec (w := w) rDst ρ p
    have h2 := runs_dec (w := w) rSub (setR ρ rDst (ρ rDst - 1)) p
    have hsub1 : setR ρ rDst (ρ rDst - 1) rSub = b + 1 := by
      simp [setR_other _ _ hne.symm, hb]
    rw [hsub1] at h2
    obtain ⟨c1, hc1, he1⟩ := h1.seq h2
    set ρ1 := setR (setR ρ rDst (ρ rDst - 1)) rSub b
    have hrec := subLoop_spec (w := w) rDst rSub hne b ρ1 p (by simp [ρ1, setR_same])
    obtain ⟨c2, hc2, he2⟩ := hrec
    have hρ2 : setR (setR ρ1 rDst (ρ1 rDst - b)) rSub 0 =
        setR (setR ρ rDst (ρ rDst - (b + 1))) rSub 0 := by
      funext j; by_cases h1' : j = rSub
      · subst h1'; simp [setR_same]
      · by_cases h2' : j = rDst
        · subst h2'; simp only [setR_other _ _ h1', setR_same, ρ1, setR_other _ _ hne]; omega
        · simp [setR_other _ _ h1', setR_other _ _ h2', ρ1]
    rw [hρ2] at he2
    refine ⟨c1 + c2 + 4, by omega, ?_⟩
    simpa [subLoop] using Exec.whileS hnz he1 he2

/-- Divide-by-2 loop: `while rCur ≠ 0 do (dec rCur; ifZ rCur skip (dec rCur; inc rOut))`. -/
private def div2Loop {k : Nat} (rCur rOut : Fin (k + 1)) : Stmt k :=
  .whileNZ rCur (.seq (.dec rCur) (.ifZ rCur .skip (.seq (.dec rCur) (.inc rOut))))

private theorem div2Loop_spec {k : Nat} {w : List OutSym} (rCur rOut : Fin (k + 1))
    (hne : rCur ≠ rOut) :
    ∀ (m : Nat) (ρ : Regs k) (p : Nat), ρ rCur = m →
      Runs w (div2Loop rCur rOut) ρ p (setR (setR ρ rOut (ρ rOut + m / 2)) rCur 0) p
        (10 * m + 2) [] := by
  intro m
  refine Nat.strongRecOn m (fun m ih => ?_)
  intro ρ p hm
  match m with
  | 0 =>
    have hρ : setR (setR ρ rOut (ρ rOut + 0 / 2)) rCur 0 = ρ := by
      funext j; by_cases h1 : j = rCur
      · subst h1; simp [setR_same, hm]
      · by_cases h2 : j = rOut
        · subst h2; simp [setR_other _ _ h1, setR_same]
        · simp [setR_other _ _ h1, setR_other _ _ h2]
    rw [hρ]
    exact ⟨2, Nat.le_refl 2, Exec.whileZ hm⟩
  | 1 =>
    have hnz : ρ rCur ≠ 0 := by omega
    have hdec := runs_dec (w := w) rCur ρ p
    rw [hm] at hdec
    change Runs w (.dec rCur) ρ p (setR ρ rCur 0) p 2 [] at hdec
    have hif := runs_ifZT (w := w) (r := rCur) (a := .skip)
      (b := .seq (.dec rCur) (.inc rOut)) (by simp [setR_same]) (runs_skip (setR ρ rCur 0) p)
    obtain ⟨c1, hc1, he1⟩ := hdec.seq hif
    have hρ : setR ρ rCur 0 = setR (setR ρ rOut (ρ rOut + 1 / 2)) rCur 0 := by
      funext j; by_cases h1 : j = rCur
      · subst h1; simp [setR_same]
      · by_cases h2 : j = rOut
        · subst h2; simp [setR_other _ _ h1, setR_same]
        · simp [setR_other _ _ h1, setR_other _ _ h2]
    have hdone : Exec w (div2Loop rCur rOut) (setR ρ rCur 0) p
        (setR (setR ρ rOut (ρ rOut + 1 / 2)) rCur 0) p 2 [] := by
      rw [← hρ]; exact Exec.whileZ (by simp [setR_same])
    refine ⟨c1 + 2 + 4, by omega, ?_⟩
    simpa [div2Loop] using Exec.whileS hnz he1 hdone
  | m' + 2 =>
    have hnz : ρ rCur ≠ 0 := by omega
    have hdec1 := runs_dec (w := w) rCur ρ p
    rw [hm] at hdec1
    set ρ1 := setR ρ rCur (m' + 1)
    have hnz1 : ρ1 rCur ≠ 0 := by simp [ρ1, setR_same]
    have hdec2 := runs_dec (w := w) rCur ρ1 p
    have hρ2_eq : setR ρ1 rCur (ρ1 rCur - 1) = setR ρ rCur m' := by
      funext j; by_cases h : j = rCur
      · subst h; simp [ρ1, setR_same]
      · simp [ρ1, setR_other _ _ h]
    rw [hρ2_eq] at hdec2
    set ρ2 := setR ρ rCur m'
    have hinc := runs_inc (w := w) rOut ρ2 p
    have hρ2_out : ρ2 rOut = ρ rOut := by simp [ρ2, setR_other _ _ hne.symm]
    rw [hρ2_out] at hinc
    have hif := runs_ifZF (w := w) (r := rCur) (a := .skip) hnz1 (hdec2.seq hinc)
    obtain ⟨c1, hc1, he1⟩ := hdec1.seq hif
    set ρ3 := setR ρ2 rOut (ρ rOut + 1)
    have hcur3 : ρ3 rCur = m' := by simp [ρ3, ρ2, setR_other _ _ hne, setR_same]
    have hrec := ih m' (by omega) ρ3 p hcur3
    obtain ⟨c2, hc2, he2⟩ := hrec
    have hρf : setR (setR ρ3 rOut (ρ3 rOut + m' / 2)) rCur 0 =
        setR (setR ρ rOut (ρ rOut + (m' + 2) / 2)) rCur 0 := by
      funext j; by_cases h1 : j = rCur
      · subst h1; simp [setR_same]
      · by_cases h2 : j = rOut
        · subst h2; simp only [setR_other _ _ h1, setR_same, ρ3]; omega
        · simp [ρ3, ρ2, setR, h1, h2]
    rw [hρf] at he2
    refine ⟨c1 + c2 + 4, by omega, ?_⟩
    simpa [div2Loop] using Exec.whileS hnz he1 he2

/-! ## 2. Target circuit family: the full `Stage4ParseAG.parsePairG` parser -/

/-- Full `Stage4ParseAG.parsePairG` circuit family on `n`-bit inputs `0 .. n - 1`:
    - `Nb = n`, `Kb = 2 * n`, `vOut = 3 * n`, `p = 3 * n + 1`
    - `ancillas = 4 * n + 9` (`n` for `Nb`, `n` for `Kb`, `1` for `vOut`, `2 * n + 8 = parsePairSize n`)
    - total wires `m = 5 * n + 9`, `output = vOut = 3 * n`. -/
def parsePairFamily : QuantumFamily := fun n =>
  { ancillas := 4 * n + 9
    gates := compile (n + (4 * n + 9)) (parsePairG n n (2 * n) (3 * n) (3 * n + 1))
    output := ⟨3 * n, by omega⟩ }

/-! ## 3. Register invariant and modular sub-emitters (`Stmt 12`) -/

/-- Clean loop-invariant register state:
    `r0 = n`, `r1 = s`, `r2 = rem`, all scratch registers `r3 .. r12 = 0`. -/
private abbrev LoopClean (n s rem : Nat) (ρ : Regs 12) : Prop :=
  ρ 0 = n ∧ ρ 1 = s ∧ ρ 2 = rem ∧ ρ 3 = 0 ∧ ρ 4 = 0 ∧ ρ 5 = 0 ∧
  ρ 6 = 0 ∧ ρ 7 = 0 ∧ ρ 8 = 0 ∧ ρ 9 = 0 ∧ ρ 10 = 0 ∧ ρ 11 = 0 ∧ ρ 12 = 0

/-- Emit header `(ancillas = 4 * n + 9, output = 3 * n)` and initialize `r2 := n / 2`. -/
private def emitPairHdrInit : Stmt 12 :=
  .seq (setLin2 0 1 3 8 4 0 9)
  (.seq (setLin2 0 1 4 8 3 0 0)
  (.seq (emitQHeader 3 4 9 10 11 12)
  (.seq (zeroReg 3)
  (.seq (zeroReg 4)
  (.seq (setLin2 0 1 3 8 1 0 0)
    (div2Loop 3 2))))))

/-- Compute `r3 := n - (2 * s + 2)` leaving `r4 = 0`. -/
private def setTailLen : Stmt 12 :=
  .seq (setLin2 0 1 3 8 1 0 0)
  (.seq (setLin2 0 1 4 8 0 2 2)
    (subLoop 3 4))

/-- Emit `if s = 0 then [.x (3*n + s + 3)] else [.cx (2*(s-1) + 1) (3*n + s + 3)]`. -/
private def emitCondS0 : Stmt 12 :=
  .seq (setLin2 0 1 4 8 3 1 3)
  (.seq (.ifZ 1
    (emitQX 4 9 10 11 12)
    (.seq (setLin2 0 1 3 8 0 2 0)
    (.seq (.dec 3)
    (.seq (emitQCNOT 3 4 9 10 11 12) (zeroReg 3)))))
    (zeroReg 4))

/-- Emit `if 2*s + 2 = n then [.x (3*n + s + 4)] else [.cx (n - 1) (3*n + s + 4)]`. -/
private def emitCondEnd : Stmt 12 :=
  .seq setTailLen
  (.seq (setLin2 0 1 5 8 3 1 4)
  (.seq (.ifZ 3
    (emitQX 5 9 10 11 12)
    (.seq (setLin2 0 1 4 8 1 0 0)
    (.seq (.dec 4)
    (.seq (emitQCNOT 4 5 9 10 11 12) (zeroReg 4)))))
  (.seq (zeroReg 3) (zeroReg 5))))

/-- Emit forward flags `parseStepFlags n s (3 * n + 1)`. -/
private def emitStepFlags : Stmt 12 :=
  .seq
    (.seq (setLin2 0 1 3 8 0 1 0)
    (.seq (setLin2 0 1 5 8 3 0 1)
    (.seq (emitStride2CX 3 4 5 9 10 11 12)
    (.seq (zeroReg 4) (zeroReg 5)))))
  (.seq
    (.seq (setLin2 0 1 3 8 0 2 0)
    (.seq (setLin2 0 1 4 8 3 1 1)
    (.seq (emitQCNOT 3 4 9 10 11 12)
    (.seq (emitQX 4 9 10 11 12)
    (.seq (.inc 3)
    (.seq (.inc 4)
    (.seq (emitQCNOT 3 4 9 10 11 12)
    (.seq (emitQX 4 9 10 11 12)
    (.seq (zeroReg 3) (zeroReg 4))))))))))
    (.seq emitCondS0 emitCondEnd))

/-- Emit reverse flags `(parseStepFlags n s (3 * n + 1)).reverse`. -/
private def emitStepFlagsRev : Stmt 12 :=
  .seq
    (.seq emitCondEnd emitCondS0)
  (.seq
    (.seq (setLin2 0 1 3 8 0 2 1)
    (.seq (setLin2 0 1 4 8 3 1 2)
    (.seq (emitQX 4 9 10 11 12)
    (.seq (emitQCNOT 3 4 9 10 11 12)
    (.seq (.dec 3)
    (.seq (.dec 4)
    (.seq (emitQX 4 9 10 11 12)
    (.seq (emitQCNOT 3 4 9 10 11 12)
    (.seq (zeroReg 3) (zeroReg 4))))))))))
    (.seq (setLin2 0 1 3 8 0 1 0)
    (.seq (setLin2 0 1 4 8 0 2 0)
    (.seq (setLin2 0 1 5 8 3 1 1)
    (.seq (emitStride2CXRev 3 4 5 9 10 11 12)
    (.seq (zeroReg 4) (zeroReg 5)))))))

/-- Emit forward AND-chain `andChainAux (3 * n + 1) (4 * n + 5) (s + 4)`. -/
private def emitStepAnd : Stmt 12 :=
  .seq (setLin2 0 1 4 8 3 0 1)
  (.seq (setLin2 0 1 5 8 4 0 5)
  (.seq (emitQCNOT 4 5 9 10 11 12)
  (.seq (setLin2 0 1 3 8 0 1 3)
  (.seq (setLin2 0 1 6 8 4 0 5)
  (.seq (setLin2 0 1 7 8 3 0 2)
  (.seq (.inc 5)
  (.seq (emitAndChainTail 3 6 7 5 9 10 11 12)
  (.seq (zeroReg 4)
  (.seq (zeroReg 5)
  (.seq (zeroReg 6) (zeroReg 7)))))))))))

/-- Emit reverse AND-chain `(andChainAux (3 * n + 1) (4 * n + 5) (s + 4)).reverse`. -/
private def emitStepAndRev : Stmt 12 :=
  .seq (setLin2 0 1 3 8 0 1 3)
  (.seq (setLin2 0 1 4 8 4 1 8)
  (.seq (setLin2 0 1 5 8 3 1 5)
  (.seq (setLin2 0 1 6 8 4 1 9)
  (.seq (emitAndChainTailRev 3 4 5 6 9 10 11 12)
  (.seq (.dec 5)
  (.seq (emitQCNOT 5 4 9 10 11 12)
  (.seq (zeroReg 4)
  (.seq (zeroReg 5) (zeroReg 6)))))))))

/-- Emit controlled copy phase `parseStepCopy n s n (2 * n) (3 * n) (3 * n + 1)`. -/
private def emitStepCopy : Stmt 12 :=
  .seq
    (.seq (setLin2 0 1 4 8 4 1 8)
    (.seq (setLin2 0 1 5 8 3 0 0)
    (.seq (emitQCNOT 4 5 9 10 11 12) (zeroReg 5))))
  (.seq
    (.seq (setLin2 0 1 3 8 0 1 0)
    (.seq (setLin2 0 1 5 8 0 0 1)
    (.seq (setLin2 0 1 6 8 1 0 0)
    (.seq (emitStride2CCX 3 4 5 6 9 10 11 12)
    (.seq (zeroReg 5)
    (.seq (zeroReg 6) (zeroReg 4)))))))
    (.seq setTailLen
    (.seq (setLin2 0 1 4 8 4 1 8)
    (.seq (setLin2 0 1 5 8 0 2 2)
    (.seq (setLin2 0 1 6 8 2 0 0)
    (.seq (emitCCopyG 3 4 5 6 9 10 11 12)
    (.seq (zeroReg 4)
    (.seq (zeroReg 5) (zeroReg 6)))))))))

/-- One complete Bennett step `parsePairStepG n s n (2 * n) (3 * n) (3 * n + 1)`. -/
private def emitParseStep : Stmt 12 :=
  .seq emitStepFlags
  (.seq emitStepAnd
  (.seq emitStepCopy
  (.seq emitStepAndRev emitStepFlagsRev)))

/-- Full loop `s = 0 .. n / 2 - 1` emitting `parsePairG n n (2 * n) (3 * n) (3 * n + 1)`. -/
private def emitParseLoop : Stmt 12 :=
  .whileNZ 2 (.seq emitParseStep (.seq (.inc 1) (.dec 2)))

/-- Complete register-machine program for `parsePairFamily`. -/
def emitParsePair : Stmt 12 :=
  .seq emitPairHdrInit emitParseLoop

/-! ## 4. Modular correctness & cost proofs -/

private theorem emitPairHdrInit_spec (n : Nat) :
    ∃ ρF, LoopClean n 0 (n / 2) ρF ∧
      Runs [] emitPairHdrInit (regs0 12 n) 0 ρF 0 (1200 * (n + 1) + 800)
        (encodeHeader (4 * n + 9) (3 * n)) := by
  have h1 := setLin2_spec (w := []) (0 : Fin 13) 1 3 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 4 0 9 (regs0 12 n) 0 rfl rfl
  simp only [regs0, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.zero_mul, Nat.add_zero] at h1
  set ρ1 := setR (regs0 12 n) 3 (4 * n + 9)
  have h2 := setLin2_spec (w := []) (0 : Fin 13) 1 4 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 3 0 0 ρ1 0
    (by simp [ρ1, setR, regs0]) (by simp [ρ1, setR, regs0])
  rw [show ρ1 0 = n by simp [ρ1, setR, regs0], show ρ1 1 = 0 by simp [ρ1, setR, regs0]] at h2
  set ρ2 := setR ρ1 4 (3 * n + 0 * 0 + 0)
  have h3 := emitQHeader_spec (w := []) (3 : Fin 13) 4 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 0 (by simp [ρ2, ρ1, setR, regs0]) (by simp [ρ2, ρ1, setR, regs0])
    (by simp [ρ2, ρ1, setR, regs0]) (by simp [ρ2, ρ1, setR, regs0])
  have hρ2_3 : ρ2 3 = 4 * n + 9 := by simp [ρ2, ρ1, setR]
  have hρ2_4 : ρ2 4 = 3 * n := by simp [ρ2, setR]
  rw [hρ2_3, hρ2_4] at h3
  have h4 := zeroReg_spec (w := []) (3 : Fin 13) (4 * n + 9) ρ2 0 hρ2_3
  set ρ3 := setR ρ2 3 0
  have h5 := zeroReg_spec (w := []) (4 : Fin 13) (3 * n) ρ3 0 (by simp [ρ3, hρ2_4, setR])
  set ρ4 := setR ρ3 4 0
  have h6 := setLin2_spec (w := []) (0 : Fin 13) 1 3 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 1 0 0 ρ4 0
    (by simp [ρ4, ρ3, setR]) (by simp [ρ4, ρ3, ρ2, ρ1, setR, regs0])
  rw [show ρ4 0 = n by simp [ρ4, ρ3, ρ2, ρ1, setR, regs0],
      show ρ4 1 = 0 by simp [ρ4, ρ3, ρ2, ρ1, setR, regs0]] at h6
  set ρ5 := setR ρ4 3 (1 * n + 0 * 0 + 0)
  have h7 := div2Loop_spec (w := []) (3 : Fin 13) 2 (by decide) n ρ5 0 (by simp [ρ5, setR])
  set ρ6 := setR (setR ρ5 2 (ρ5 2 + n / 2)) 3 0
  refine ⟨ρ6, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, regs0]
  · exact runs_rw (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))) (by omega) (by simp)

private theorem setTailLen_spec (n s rem : Nat) (ρ0 : Regs 12) (h0 : LoopClean n s rem ρ0) :
    Runs [] setTailLen ρ0 0 (setR ρ0 3 (n - (2 * s + 2))) 0
      (60 * n + 60 * s + 60) [] := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := h0
  have h1 := setLin2_spec (w := []) (0 : Fin 13) 1 3 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 1 0 0 ρ0 0 r3 r8
  rw [r0, r1] at h1
  set ρ1 := setR ρ0 3 (1 * n + 0 * s + 0)
  have h2 := setLin2_spec (w := []) (0 : Fin 13) 1 4 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 0 2 2 ρ1 0
    (by simp [ρ1, setR, r4]) (by simp [ρ1, setR, r8])
  rw [show ρ1 0 = n by simp [ρ1, setR, r0], show ρ1 1 = s by simp [ρ1, setR, r1]] at h2
  set ρ2 := setR ρ1 4 (0 * n + 2 * s + 2)
  have h3 := subLoop_spec (w := []) (3 : Fin 13) 4 (by decide) (2 * s + 2) ρ2 0 (by simp [ρ2, setR])
  have hρf : setR (setR ρ2 3 (ρ2 3 - (2 * s + 2))) 4 0 = setR ρ0 3 (n - (2 * s + 2)) := by
    funext j; by_cases h4' : j = 4
    · subst h4'; simp [setR, r4]
    · by_cases h3' : j = 3
      · subst h3'; simp [ρ2, ρ1, setR, h4']
      · simp [setR_other _ _ h4', setR_other _ _ h3', ρ2, ρ1]
  rw [hρf] at h3
  exact runs_rw (h1.seq (h2.seq h3)) (by omega) (by simp)

private theorem emitCondS0_spec (n s rem : Nat) (hs : 2 * s + 2 ≤ n)
    (ρ0 : Regs 12) (h0 : LoopClean n s rem ρ0) :
    ∃ ρF, LoopClean n s rem ρF ∧
      Runs [] emitCondS0 ρ0 0 ρF 0 (1600 * (n + 1) + 800)
        (encodeQuantumGates (compile (n + (4 * n + 9))
          (if s = 0 then [.x (3 * n + 1 + s + 2)] else [.cx (2 * (s - 1) + 1) (3 * n + 1 + s + 2)]))) := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := h0
  have h1 := setLin2_spec (w := []) (0 : Fin 13) 1 4 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 3 1 3 ρ0 0 r4 r8
  rw [r0, r1] at h1
  set ρ1 := setR ρ0 4 (3 * n + 1 * s + 3)
  have hρ1_4 : ρ1 4 = 3 * n + s + 3 := by simp [ρ1, setR]
  have hρ1_1 : ρ1 1 = s := by simp [ρ1, setR, r1]
  by_cases hs0 : s = 0
  · have hqx := emitQX_spec (w := []) (m := n + (4 * n + 9)) (4 : Fin 13) 9 10 11 12
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ1 0
      (by simp [ρ1, setR, r9]) (by simp [ρ1, setR, r10])
      (by simp [ρ1, setR, r11]) (by simp [ρ1, setR, r12])
      ⟨3 * n + 1 + s + 2, by omega⟩ (by dsimp only; omega)
    have hif := runs_ifZT (w := []) (r := (1 : Fin 13))
      (b := .seq (setLin2 0 1 3 8 0 2 0) (.seq (.dec 3) (.seq (emitQCNOT 3 4 9 10 11 12) (zeroReg 3))))
      (by omega) hqx
    have hz4 := zeroReg_spec (w := []) (4 : Fin 13) (3 * n + s + 3) ρ1 0 hρ1_4
    refine ⟨setR ρ1 4 0, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [ρ1, setR, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
    · refine runs_rw (h1.seq (hif.seq hz4)) (by omega) ?_
      simp only [hs0, ↓reduceIte, List.nil_append, List.append_nil]
      have hgate := encodeQuantumGates_compile_x (m := n + (4 * n + 9)) (d := 3 * n + 1 + 0 + 2) (by omega) []
      simpa [compile, encodeQuantumGates] using hgate.symm
  · have h2 := setLin2_spec (w := []) (0 : Fin 13) 1 3 8
      (by decide) (by decide) (by decide) (by decide) (by decide) 0 2 0 ρ1 0
      (by simp [ρ1, setR, r3]) (by simp [ρ1, setR, r8])
    rw [show ρ1 0 = n by simp [ρ1, setR, r0], hρ1_1] at h2
    set ρ2 := setR ρ1 3 (0 * n + 2 * s + 0)
    have h3 := runs_dec (w := []) (3 : Fin 13) ρ2 0
    set ρ3 := setR ρ2 3 (ρ2 3 - 1)
    have hρ3_3 : ρ3 3 = 2 * (s - 1) + 1 := by simp [ρ3, ρ2, setR]; omega
    have hρ3_4 : ρ3 4 = 3 * n + s + 3 := by simp [ρ3, ρ2, hρ1_4, setR]
    have hcx := emitQCNOT_spec (w := []) (m := n + (4 * n + 9)) (3 : Fin 13) 4 9 10 11 12
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ3 0 (by simp [ρ3, ρ2, ρ1, setR, r9]) (by simp [ρ3, ρ2, ρ1, setR, r10])
      (by simp [ρ3, ρ2, ρ1, setR, r11]) (by simp [ρ3, ρ2, ρ1, setR, r12])
      ⟨2 * (s - 1) + 1, by omega⟩ ⟨3 * n + 1 + s + 2, by omega⟩ (by simp; omega)
      (by dsimp only; omega) (by dsimp only; omega)
    have hz3 := zeroReg_spec (w := []) (3 : Fin 13) (2 * (s - 1) + 1) ρ3 0 hρ3_3
    have hif := runs_ifZF (w := []) (r := (1 : Fin 13)) (a := emitQX 4 9 10 11 12)
      (by omega) (h2.seq (h3.seq (hcx.seq hz3)))
    set ρ4 := setR ρ3 3 0
    have hz4 := zeroReg_spec (w := []) (4 : Fin 13) (3 * n + s + 3) ρ4 0 (by simp [ρ4, hρ3_4, setR])
    refine ⟨setR ρ4 4 0, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [ρ4, ρ3, ρ2, ρ1, setR, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
    · refine runs_rw (h1.seq (hif.seq hz4)) (by omega) ?_
      simp only [hs0, ↓reduceIte, List.nil_append, List.append_nil]
      have hgate := encodeQuantumGates_compile_cx (m := n + (4 * n + 9))
        (s := 2 * (s - 1) + 1) (d := 3 * n + 1 + s + 2) (by omega) (by omega) (by omega) []
      simpa [compile, encodeQuantumGates] using hgate.symm

private theorem emitCondEnd_spec (n s rem : Nat) (hs : 2 * s + 2 ≤ n)
    (ρ0 : Regs 12) (h0 : LoopClean n s rem ρ0) :
    ∃ ρF, LoopClean n s rem ρF ∧
      Runs [] emitCondEnd ρ0 0 ρF 0 (1800 * (n + 1) + 900)
        (encodeQuantumGates (compile (n + (4 * n + 9))
          (if 2 * s + 2 = n then [.x (3 * n + 1 + s + 3)] else [.cx (n - 1) (3 * n + 1 + s + 3)]))) := by
  have htl := setTailLen_spec n s rem ρ0 h0
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := h0
  set ρ1 := setR ρ0 3 (n - (2 * s + 2))
  have h2 := setLin2_spec (w := []) (0 : Fin 13) 1 5 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 3 1 4 ρ1 0
    (by simp [ρ1, setR, r5]) (by simp [ρ1, setR, r8])
  rw [show ρ1 0 = n by simp [ρ1, setR, r0], show ρ1 1 = s by simp [ρ1, setR, r1]] at h2
  set ρ2 := setR ρ1 5 (3 * n + 1 * s + 4)
  have hρ2_3 : ρ2 3 = n - (2 * s + 2) := by simp [ρ2, ρ1, setR]
  have hρ2_5 : ρ2 5 = 3 * n + s + 4 := by simp [ρ2, setR]
  by_cases hend : 2 * s + 2 = n
  · have hqx := emitQX_spec (w := []) (m := n + (4 * n + 9)) (5 : Fin 13) 9 10 11 12
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 0
      (by simp [ρ2, ρ1, setR, r9]) (by simp [ρ2, ρ1, setR, r10])
      (by simp [ρ2, ρ1, setR, r11]) (by simp [ρ2, ρ1, setR, r12])
      ⟨3 * n + 1 + s + 3, by omega⟩ (by dsimp only; omega)
    have hif := runs_ifZT (w := []) (r := (3 : Fin 13))
      (b := .seq (setLin2 0 1 4 8 1 0 0) (.seq (.dec 4) (.seq (emitQCNOT 4 5 9 10 11 12) (zeroReg 4))))
      (by omega) hqx
    have hz3 := zeroReg_spec (w := []) (3 : Fin 13) (n - (2 * s + 2)) ρ2 0 hρ2_3
    set ρ3 := setR ρ2 3 0
    have hz5 := zeroReg_spec (w := []) (5 : Fin 13) (3 * n + s + 4) ρ3 0 (by simp [ρ3, hρ2_5, setR])
    refine ⟨setR ρ3 5 0, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [ρ3, ρ2, ρ1, setR, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
    · refine runs_rw (htl.seq (h2.seq (hif.seq (hz3.seq hz5)))) (by omega) ?_
      simp only [hend, ↓reduceIte, List.nil_append, List.append_nil]
      have hgate := encodeQuantumGates_compile_x (m := n + (4 * n + 9)) (d := 3 * n + 1 + s + 3) (by omega) []
      simpa [compile, encodeQuantumGates] using hgate.symm
  · have h3 := setLin2_spec (w := []) (0 : Fin 13) 1 4 8
      (by decide) (by decide) (by decide) (by decide) (by decide) 1 0 0 ρ2 0
      (by simp [ρ2, ρ1, setR, r4]) (by simp [ρ2, ρ1, setR, r8])
    rw [show ρ2 0 = n by simp [ρ2, ρ1, setR, r0], show ρ2 1 = s by simp [ρ2, ρ1, setR, r1]] at h3
    set ρ3 := setR ρ2 4 (1 * n + 0 * s + 0)
    have h4 := runs_dec (w := []) (4 : Fin 13) ρ3 0
    set ρ4 := setR ρ3 4 (ρ3 4 - 1)
    have hρ4_4 : ρ4 4 = n - 1 := by simp [ρ4, ρ3, setR]
    have hρ4_5 : ρ4 5 = 3 * n + s + 4 := by simp [ρ4, ρ3, hρ2_5, setR]
    have hcx := emitQCNOT_spec (w := []) (m := n + (4 * n + 9)) (4 : Fin 13) 5 9 10 11 12
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ4 0 (by simp [ρ4, ρ3, ρ2, ρ1, setR, r9]) (by simp [ρ4, ρ3, ρ2, ρ1, setR, r10])
      (by simp [ρ4, ρ3, ρ2, ρ1, setR, r11]) (by simp [ρ4, ρ3, ρ2, ρ1, setR, r12])
      ⟨n - 1, by omega⟩ ⟨3 * n + 1 + s + 3, by omega⟩ (by simp; omega)
      (by dsimp only; omega) (by dsimp only; omega)
    have hz4 := zeroReg_spec (w := []) (4 : Fin 13) (n - 1) ρ4 0 hρ4_4
    have hif := runs_ifZF (w := []) (r := (3 : Fin 13)) (a := emitQX 5 9 10 11 12)
      (by omega) (h3.seq (h4.seq (hcx.seq hz4)))
    set ρ5 := setR ρ4 4 0
    have hz3 := zeroReg_spec (w := []) (3 : Fin 13) (n - (2 * s + 2)) ρ5 0 (by simp [ρ5, ρ4, ρ3, hρ2_3, setR])
    set ρ6 := setR ρ5 3 0
    have hz5 := zeroReg_spec (w := []) (5 : Fin 13) (3 * n + s + 4) ρ6 0 (by simp [ρ6, ρ5, hρ4_5, setR])
    refine ⟨setR ρ6 5 0, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
    · refine runs_rw (htl.seq (h2.seq (hif.seq (hz3.seq hz5)))) (by omega) ?_
      simp only [hend, ↓reduceIte, List.nil_append, List.append_nil]
      have hgate := encodeQuantumGates_compile_cx (m := n + (4 * n + 9))
        (s := n - 1) (d := 3 * n + 1 + s + 3) (by omega) (by omega) (by omega) []
      simpa [compile, encodeQuantumGates] using hgate.symm

private theorem emitStepFlags_spec (n s rem : Nat) (hs : 2 * s + 2 ≤ n)
    (ρ0 : Regs 12) (h0 : LoopClean n s rem ρ0) :
    ∃ ρF, LoopClean n s rem ρF ∧
      Runs [] emitStepFlags ρ0 0 ρF 0 (1600 * (n + 1) ^ 2 + 8000 * (n + 1) + 3000)
        (encodeQuantumGates (compile (n + (4 * n + 9)) (parseStepFlags n s (3 * n + 1)))) := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := h0
  have h1 := setLin2_spec (w := []) (0 : Fin 13) 1 3 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 0 1 0 ρ0 0 r3 r8
  rw [r0, r1] at h1
  set ρ1 := setR ρ0 3 (0 * n + 1 * s + 0)
  have h2 := setLin2_spec (w := []) (0 : Fin 13) 1 5 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 3 0 1 ρ1 0
    (by simp [ρ1, setR, r5]) (by simp [ρ1, setR, r8])
  rw [show ρ1 0 = n by simp [ρ1, setR, r0], show ρ1 1 = s by simp [ρ1, setR, r1]] at h2
  set ρ2 := setR ρ1 5 (3 * n + 0 * s + 1)
  have h3 := emitStride2CX_spec (w := []) (m := n + (4 * n + 9)) (3 : Fin 13) 4 5 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    s 0 (3 * n + 1) (by omega) (by omega) (fun i hi => by omega) ρ2 0
    (by simp [ρ2, ρ1, setR]) (by simp [ρ2, ρ1, setR, r4]) (by simp [ρ2, setR])
    (by simp [ρ2, ρ1, setR, r9]) (by simp [ρ2, ρ1, setR, r10])
    (by simp [ρ2, ρ1, setR, r11]) (by simp [ρ2, ρ1, setR, r12])
  set ρ3 := setR (setR (setR ρ2 4 (0 + 2 * s)) 5 (3 * n + 1 + s)) 3 0
  have h4 := zeroReg_spec (w := []) (4 : Fin 13) (2 * s) ρ3 0 (by simp [ρ3, setR])
  set ρ4 := setR ρ3 4 0
  have h5 := zeroReg_spec (w := []) (5 : Fin 13) (3 * n + 1 + s) ρ4 0 (by simp [ρ4, ρ3, setR])
  set ρ5 := setR ρ4 5 0
  have h6 := setLin2_spec (w := []) (0 : Fin 13) 1 3 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 0 2 0 ρ5 0
    (by simp [ρ5, ρ4, ρ3, setR]) (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, r8])
  rw [show ρ5 0 = n by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, r0],
      show ρ5 1 = s by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, r1]] at h6
  set ρ6 := setR ρ5 3 (0 * n + 2 * s + 0)
  have h7 := setLin2_spec (w := []) (0 : Fin 13) 1 4 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 3 1 1 ρ6 0
    (by simp [ρ6, ρ5, ρ4, setR]) (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r8])
  rw [show ρ6 0 = n by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r0],
      show ρ6 1 = s by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r1]] at h7
  set ρ7 := setR ρ6 4 (3 * n + 1 * s + 1)
  have hρ7_3 : ρ7 3 = 2 * s := by simp [ρ7, ρ6, setR]
  have hρ7_4 : ρ7 4 = 3 * n + 1 + s := by simp [ρ7, setR]; omega
  have h8 := emitQCNOT_spec (w := []) (m := n + (4 * n + 9)) (3 : Fin 13) 4 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ7 0 (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r9])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r10])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r11])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r12])
    ⟨2 * s, by omega⟩ ⟨3 * n + 1 + s, by omega⟩ (by simp; omega) (by omega) (by omega)
  have h9 := emitQX_spec (w := []) (m := n + (4 * n + 9)) (4 : Fin 13) 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ7 0
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r9])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r10])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r11])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r12])
    ⟨3 * n + 1 + s, by omega⟩ (by omega)
  have h10 := runs_inc (w := []) (3 : Fin 13) ρ7 0
  set ρ8 := setR ρ7 3 (ρ7 3 + 1)
  have h11 := runs_inc (w := []) (4 : Fin 13) ρ8 0
  set ρ9 := setR ρ8 4 (ρ8 4 + 1)
  have hρ9_3 : ρ9 3 = 2 * s + 1 := by simp [ρ9, ρ8, hρ7_3, setR]
  have hρ9_4 : ρ9 4 = 3 * n + 1 + s + 1 := by simp [ρ9, ρ8, hρ7_4, setR]
  have h12 := emitQCNOT_spec (w := []) (m := n + (4 * n + 9)) (3 : Fin 13) 4 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ9 0 (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r9])
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r10])
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r11])
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r12])
    ⟨2 * s + 1, by omega⟩ ⟨3 * n + 1 + s + 1, by omega⟩ (by simp; omega) (by omega) (by omega)
  have h13 := emitQX_spec (w := []) (m := n + (4 * n + 9)) (4 : Fin 13) 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ9 0
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r9])
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r10])
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r11])
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r12])
    ⟨3 * n + 1 + s + 1, by omega⟩ (by omega)
  have h14 := zeroReg_spec (w := []) (3 : Fin 13) (2 * s + 1) ρ9 0 hρ9_3
  set ρ10 := setR ρ9 3 0
  have h15 := zeroReg_spec (w := []) (4 : Fin 13) (3 * n + 1 + s + 1) ρ10 0 (by simp [ρ10, hρ9_4, setR])
  set ρ11 := setR ρ10 4 0
  have hc11 : LoopClean n s rem ρ11 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
  obtain ⟨ρ12, hc12, h16⟩ := emitCondS0_spec n s rem hs ρ11 hc11
  obtain ⟨ρ13, hc13, h17⟩ := emitCondEnd_spec n s rem hs ρ12 hc12
  refine ⟨ρ13, hc13, ?_⟩
  have hA := h1.seq (h2.seq (h3.seq (h4.seq h5)))
  have hB := h6.seq (h7.seq (h8.seq (h9.seq (h10.seq (h11.seq (h12.seq (h13.seq (h14.seq h15))))))))
  have hC := h16.seq h17
  have hAll := hA.seq (hB.seq hC)
  refine runs_rw hAll ?_ ?_
  · have hmul : s * (96 * (0 + 2 * s) + 96 * (3 * n + 1 + s) + 40) ≤ 1600 * (n + 1) ^ 2 := by
      calc s * (96 * (0 + 2 * s) + 96 * (3 * n + 1 + s) + 40)
          ≤ (n + 1) * (1600 * (n + 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 1600 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    omega
  · simp only [List.nil_append, List.append_nil]
    rw [← evenCopyG_eq_stride2CX (3 * n + 1) s]
    have hg4 :
        encodeQuantumGate (QGate.cnot (m := n + (4 * n + 9)) ⟨2 * s, by omega⟩ ⟨3 * n + 1 + s, by omega⟩ (by simp; omega)) ++
        (encodeQuantumGate (QGate.x (m := n + (4 * n + 9)) ⟨3 * n + 1 + s, by omega⟩) ++
        (encodeQuantumGate (QGate.cnot (m := n + (4 * n + 9)) ⟨2 * s + 1, by omega⟩ ⟨3 * n + 1 + s + 1, by omega⟩ (by simp; omega)) ++
         encodeQuantumGate (QGate.x (m := n + (4 * n + 9)) ⟨3 * n + 1 + s + 1, by omega⟩))) =
        encodeQuantumGates (compile (n + (4 * n + 9))
          [.cx (2 * s) (3 * n + 1 + s), .x (3 * n + 1 + s),
           .cx (2 * s + 1) (3 * n + 1 + s + 1), .x (3 * n + 1 + s + 1)]) := by
      rw [encodeQuantumGates_compile_cx (by omega) (by omega) (by omega),
          encodeQuantumGates_compile_x (by omega),
          encodeQuantumGates_compile_cx (by omega) (by omega) (by omega),
          encodeQuantumGates_compile_x (by omega)]
      simp [compile, encodeQuantumGates]
    rw [hg4]
    rw [← encodeQuantumGates_compile_append, ← encodeQuantumGates_compile_append,
        ← encodeQuantumGates_compile_append]
    unfold parseStepFlags
    simp [List.append_assoc]

private theorem emitStepFlagsRev_spec (n s rem : Nat) (hs : 2 * s + 2 ≤ n)
    (ρ0 : Regs 12) (h0 : LoopClean n s rem ρ0) :
    ∃ ρF, LoopClean n s rem ρF ∧
      Runs [] emitStepFlagsRev ρ0 0 ρF 0 (1600 * (n + 1) ^ 2 + 8000 * (n + 1) + 3000)
        (encodeQuantumGates (compile (n + (4 * n + 9)) (parseStepFlags n s (3 * n + 1)).reverse)) := by
  obtain ⟨ρ1, hc1, h1⟩ := emitCondEnd_spec n s rem hs ρ0 h0
  obtain ⟨ρ2, hc2, h2⟩ := emitCondS0_spec n s rem hs ρ1 hc1
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := hc2
  have h3 := setLin2_spec (w := []) (0 : Fin 13) 1 3 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 0 2 1 ρ2 0 r3 r8
  rw [r0, r1] at h3
  set ρ3 := setR ρ2 3 (0 * n + 2 * s + 1)
  have h4 := setLin2_spec (w := []) (0 : Fin 13) 1 4 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 3 1 2 ρ3 0
    (by simp [ρ3, setR, r4]) (by simp [ρ3, setR, r8])
  rw [show ρ3 0 = n by simp [ρ3, setR, r0], show ρ3 1 = s by simp [ρ3, setR, r1]] at h4
  set ρ4 := setR ρ3 4 (3 * n + 1 * s + 2)
  have hρ4_3 : ρ4 3 = 2 * s + 1 := by simp [ρ4, ρ3, setR]
  have hρ4_4 : ρ4 4 = 3 * n + 1 + s + 1 := by simp [ρ4, setR]; omega
  have h5 := emitQX_spec (w := []) (m := n + (4 * n + 9)) (4 : Fin 13) 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ4 0
    (by simp [ρ4, ρ3, setR, r9]) (by simp [ρ4, ρ3, setR, r10])
    (by simp [ρ4, ρ3, setR, r11]) (by simp [ρ4, ρ3, setR, r12])
    ⟨3 * n + 1 + s + 1, by omega⟩ (by omega)
  have h6 := emitQCNOT_spec (w := []) (m := n + (4 * n + 9)) (3 : Fin 13) 4 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ4 0 (by simp [ρ4, ρ3, setR, r9]) (by simp [ρ4, ρ3, setR, r10])
    (by simp [ρ4, ρ3, setR, r11]) (by simp [ρ4, ρ3, setR, r12])
    ⟨2 * s + 1, by omega⟩ ⟨3 * n + 1 + s + 1, by omega⟩ (by simp; omega) (by omega) (by omega)
  have h7 := runs_dec (w := []) (3 : Fin 13) ρ4 0
  set ρ5 := setR ρ4 3 (ρ4 3 - 1)
  have h8 := runs_dec (w := []) (4 : Fin 13) ρ5 0
  set ρ6 := setR ρ5 4 (ρ5 4 - 1)
  have hρ6_3 : ρ6 3 = 2 * s := by simp [ρ6, ρ5, hρ4_3, setR]
  have hρ6_4 : ρ6 4 = 3 * n + 1 + s := by simp [ρ6, ρ5, hρ4_4, setR]
  have h9 := emitQX_spec (w := []) (m := n + (4 * n + 9)) (4 : Fin 13) 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ6 0
    (by simp [ρ6, ρ5, ρ4, ρ3, setR, r9]) (by simp [ρ6, ρ5, ρ4, ρ3, setR, r10])
    (by simp [ρ6, ρ5, ρ4, ρ3, setR, r11]) (by simp [ρ6, ρ5, ρ4, ρ3, setR, r12])
    ⟨3 * n + 1 + s, by omega⟩ (by omega)
  have h10 := emitQCNOT_spec (w := []) (m := n + (4 * n + 9)) (3 : Fin 13) 4 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ6 0 (by simp [ρ6, ρ5, ρ4, ρ3, setR, r9]) (by simp [ρ6, ρ5, ρ4, ρ3, setR, r10])
    (by simp [ρ6, ρ5, ρ4, ρ3, setR, r11]) (by simp [ρ6, ρ5, ρ4, ρ3, setR, r12])
    ⟨2 * s, by omega⟩ ⟨3 * n + 1 + s, by omega⟩ (by simp; omega) (by omega) (by omega)
  have h11 := zeroReg_spec (w := []) (3 : Fin 13) (2 * s) ρ6 0 hρ6_3
  set ρ7 := setR ρ6 3 0
  have h12 := zeroReg_spec (w := []) (4 : Fin 13) (3 * n + 1 + s) ρ7 0 (by simp [ρ7, hρ6_4, setR])
  set ρ8 := setR ρ7 4 0
  have h13 := setLin2_spec (w := []) (0 : Fin 13) 1 3 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 0 1 0 ρ8 0
    (by simp [ρ8, ρ7, setR]) (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, r8])
  rw [show ρ8 0 = n by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, r0],
      show ρ8 1 = s by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, r1]] at h13
  set ρ9 := setR ρ8 3 (0 * n + 1 * s + 0)
  have h14 := setLin2_spec (w := []) (0 : Fin 13) 1 4 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 0 2 0 ρ9 0
    (by simp [ρ9, ρ8, setR]) (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, r8])
  rw [show ρ9 0 = n by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, r0],
      show ρ9 1 = s by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, r1]] at h14
  set ρ10 := setR ρ9 4 (0 * n + 2 * s + 0)
  have h15 := setLin2_spec (w := []) (0 : Fin 13) 1 5 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 3 1 1 ρ10 0
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, r5])
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, r8])
  rw [show ρ10 0 = n by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, r0],
      show ρ10 1 = s by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, r1]] at h15
  set ρ11 := setR ρ10 5 (3 * n + 1 * s + 1)
  have h16 := emitStride2CXRev_spec (w := []) (m := n + (4 * n + 9)) (3 : Fin 13) 4 5 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    s 0 (3 * n + 1) (by omega) (by omega) (fun i hi => by omega) ρ11 0
    (by simp [ρ11, ρ10, ρ9, setR]) (by simp [ρ11, ρ10, setR]) (by simp [ρ11, setR]; omega)
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, r9])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, r10])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, r11])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR, r12])
  set ρ12 := setR (setR (setR ρ11 4 0) 5 (3 * n + 1)) 3 0
  have h17 := zeroReg_spec (w := []) (4 : Fin 13) 0 ρ12 0 (by simp [ρ12, setR])
  set ρ13 := setR ρ12 4 0
  have h18 := zeroReg_spec (w := []) (5 : Fin 13) (3 * n + 1) ρ13 0 (by simp [ρ13, ρ12, setR])
  set ρ14 := setR ρ13 5 0
  refine ⟨ρ14, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
  · have hA := h1.seq h2
    have hB := h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq (h10.seq (h11.seq h12))))))))
    have hC := h13.seq (h14.seq (h15.seq (h16.seq (h17.seq h18))))
    have hAll := hA.seq (hB.seq hC)
    refine runs_rw hAll ?_ ?_
    · have hmul : s * (96 * (0 + 2 * s) + 96 * (3 * n + 1 + s) + 40) ≤ 1600 * (n + 1) ^ 2 := by
        calc s * (96 * (0 + 2 * s) + 96 * (3 * n + 1 + s) + 40)
            ≤ (n + 1) * (1600 * (n + 1)) := Nat.mul_le_mul (by omega) (by omega)
          _ = 1600 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
      omega
    · simp only [List.nil_append, List.append_nil]
      rw [← evenCopyG_reverse_eq (3 * n + 1) s]
      have hg4r :
          encodeQuantumGate (QGate.x (m := n + (4 * n + 9)) ⟨3 * n + 1 + s + 1, by omega⟩) ++
          (encodeQuantumGate (QGate.cnot (m := n + (4 * n + 9)) ⟨2 * s + 1, by omega⟩ ⟨3 * n + 1 + s + 1, by omega⟩ (by simp; omega)) ++
          (encodeQuantumGate (QGate.x (m := n + (4 * n + 9)) ⟨3 * n + 1 + s, by omega⟩) ++
           encodeQuantumGate (QGate.cnot (m := n + (4 * n + 9)) ⟨2 * s, by omega⟩ ⟨3 * n + 1 + s, by omega⟩ (by simp; omega)))) =
          encodeQuantumGates (compile (n + (4 * n + 9))
            [.cx (2 * s) (3 * n + 1 + s), .x (3 * n + 1 + s),
             .cx (2 * s + 1) (3 * n + 1 + s + 1), .x (3 * n + 1 + s + 1)].reverse) := by
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        rw [encodeQuantumGates_compile_x (by omega),
            encodeQuantumGates_compile_cx (by omega) (by omega) (by omega),
            encodeQuantumGates_compile_x (by omega),
            encodeQuantumGates_compile_cx (by omega) (by omega) (by omega)]
        simp [compile, encodeQuantumGates]
      have hrev_if1 :
          (if s = 0 then [AG.x (3 * n + 1 + s + 2)] else [AG.cx (2 * (s - 1) + 1) (3 * n + 1 + s + 2)]).reverse =
          (if s = 0 then [AG.x (3 * n + 1 + s + 2)] else [AG.cx (2 * (s - 1) + 1) (3 * n + 1 + s + 2)]) := by
        split <;> rfl
      have hrev_if2 :
          (if 2 * s + 2 = n then [AG.x (3 * n + 1 + s + 3)] else [AG.cx (n - 1) (3 * n + 1 + s + 3)]).reverse =
          (if 2 * s + 2 = n then [AG.x (3 * n + 1 + s + 3)] else [AG.cx (n - 1) (3 * n + 1 + s + 3)]) := by
        split <;> rfl
      rw [hg4r]
      rw [← hrev_if1, ← hrev_if2]
      rw [← encodeQuantumGates_compile_append, ← encodeQuantumGates_compile_append,
          ← encodeQuantumGates_compile_append]
      unfold parseStepFlags
      simp [List.reverse_append, List.append_assoc]

private theorem emitStepAnd_spec (n s rem : Nat) (hs : 2 * s + 2 ≤ n)
    (ρ0 : Regs 12) (h0 : LoopClean n s rem ρ0) :
    ∃ ρF, LoopClean n s rem ρF ∧
      Runs [] emitStepAnd ρ0 0 ρF 0 (3000 * (n + 1) ^ 2 + 2400 * (n + 1) + 1200)
        (encodeQuantumGates (compile (n + (4 * n + 9))
          (andChainAux (3 * n + 1) (3 * n + 1 + n + 4) (s + 4)))) := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := h0
  have h1 := setLin2_spec (w := []) (0 : Fin 13) 1 4 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 3 0 1 ρ0 0 r4 r8
  rw [r0, r1] at h1
  set ρ1 := setR ρ0 4 (3 * n + 0 * s + 1)
  have h2 := setLin2_spec (w := []) (0 : Fin 13) 1 5 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 4 0 5 ρ1 0
    (by simp [ρ1, setR, r5]) (by simp [ρ1, setR, r8])
  rw [show ρ1 0 = n by simp [ρ1, setR, r0], show ρ1 1 = s by simp [ρ1, setR, r1]] at h2
  set ρ2 := setR ρ1 5 (4 * n + 0 * s + 5)
  have h3 := emitQCNOT_spec (w := []) (m := n + (4 * n + 9)) (4 : Fin 13) 5 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 0 (by simp [ρ2, ρ1, setR, r9]) (by simp [ρ2, ρ1, setR, r10])
    (by simp [ρ2, ρ1, setR, r11]) (by simp [ρ2, ρ1, setR, r12])
    ⟨3 * n + 1, by omega⟩ ⟨4 * n + 5, by omega⟩ (by simp; omega)
    (by simp [ρ2, ρ1, setR]) (by simp [ρ2, setR])
  have h4 := setLin2_spec (w := []) (0 : Fin 13) 1 3 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 0 1 3 ρ2 0
    (by simp [ρ2, ρ1, setR, r3]) (by simp [ρ2, ρ1, setR, r8])
  rw [show ρ2 0 = n by simp [ρ2, ρ1, setR, r0], show ρ2 1 = s by simp [ρ2, ρ1, setR, r1]] at h4
  set ρ3 := setR ρ2 3 (0 * n + 1 * s + 3)
  have h5 := setLin2_spec (w := []) (0 : Fin 13) 1 6 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 4 0 5 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR, r6]) (by simp [ρ3, ρ2, ρ1, setR, r8])
  rw [show ρ3 0 = n by simp [ρ3, ρ2, ρ1, setR, r0], show ρ3 1 = s by simp [ρ3, ρ2, ρ1, setR, r1]] at h5
  set ρ4 := setR ρ3 6 (4 * n + 0 * s + 5)
  have h6 := setLin2_spec (w := []) (0 : Fin 13) 1 7 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 3 0 2 ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, r7]) (by simp [ρ4, ρ3, ρ2, ρ1, setR, r8])
  rw [show ρ4 0 = n by simp [ρ4, ρ3, ρ2, ρ1, setR, r0], show ρ4 1 = s by simp [ρ4, ρ3, ρ2, ρ1, setR, r1]] at h6
  set ρ5 := setR ρ4 7 (3 * n + 0 * s + 2)
  have h7 := runs_inc (w := []) (5 : Fin 13) ρ5 0
  set ρ6 := setR ρ5 5 (ρ5 5 + 1)
  have h8 := emitAndChainTail_spec (w := []) (m := n + (4 * n + 9)) (3 : Fin 13) 6 7 5 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (s + 3) (3 * n + 1) (4 * n + 5) 0 (by omega) (by omega) (by omega) (by omega) ρ6 0
    (by simp [ρ6, ρ5, ρ4, ρ3, setR])
    (by simp [ρ6, ρ5, ρ4, setR])
    (by simp [ρ6, ρ5, setR])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r9])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r10])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r11])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r12])
  set ρ7 := setR (setR (setR (setR ρ6 6 (4 * n + 5 + 0 + (s + 3)))
    7 (3 * n + 1 + 1 + (s + 3))) 5 (4 * n + 5 + 1 + (s + 3))) 3 0
  have h9 := zeroReg_spec (w := []) (4 : Fin 13) (3 * n + 1) ρ7 0
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR])
  set ρ8 := setR ρ7 4 0
  have h10 := zeroReg_spec (w := []) (5 : Fin 13) (4 * n + 5 + 1 + (s + 3)) ρ8 0 (by simp [ρ8, ρ7, setR])
  set ρ9 := setR ρ8 5 0
  have h11 := zeroReg_spec (w := []) (6 : Fin 13) (4 * n + 5 + 0 + (s + 3)) ρ9 0 (by simp [ρ9, ρ8, ρ7, setR])
  set ρ10 := setR ρ9 6 0
  have h12 := zeroReg_spec (w := []) (7 : Fin 13) (3 * n + 1 + 1 + (s + 3)) ρ10 0 (by simp [ρ10, ρ9, ρ8, ρ7, setR])
  set ρ11 := setR ρ10 7 0
  refine ⟨ρ11, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
  · refine runs_rw
      (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq (h10.seq (h11.seq h12))))))))))) ?_ ?_
    · have hmul : (s + 3) * (96 * (4 * n + 5 + 0 + (s + 3)) + 96 * (3 * n + 1 + (0 + 1) + (s + 3)) +
          96 * (4 * n + 5 + (0 + 1) + (s + 3)) + 50) ≤ 3000 * (n + 1) ^ 2 := by
        calc (s + 3) * (96 * (4 * n + 5 + 0 + (s + 3)) + 96 * (3 * n + 1 + (0 + 1) + (s + 3)) +
              96 * (4 * n + 5 + (0 + 1) + (s + 3)) + 50)
            ≤ (n + 1) * (3000 * (n + 1)) := Nat.mul_le_mul (by omega) (by omega)
          _ = 3000 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
      omega
    · simp only [List.nil_append, List.append_nil]
      rw [show 3 * n + 1 + n + 4 = 4 * n + 5 by omega,
          show s + 4 = (s + 3) + 1 by omega,
          andChainAux_eq_cx_append_tail (3 * n + 1) (4 * n + 5) (s + 3)]
      simp only [List.cons_append, List.nil_append]
      rw [encodeQuantumGates_compile_cx (m := n + (4 * n + 9)) (by omega) (by omega) (by omega)]

private theorem emitStepAndRev_spec (n s rem : Nat) (hs : 2 * s + 2 ≤ n)
    (ρ0 : Regs 12) (h0 : LoopClean n s rem ρ0) :
    ∃ ρF, LoopClean n s rem ρF ∧
      Runs [] emitStepAndRev ρ0 0 ρF 0 (3000 * (n + 1) ^ 2 + 2400 * (n + 1) + 1200)
        (encodeQuantumGates (compile (n + (4 * n + 9))
          (andChainAux (3 * n + 1) (3 * n + 1 + n + 4) (s + 4)).reverse)) := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := h0
  have h1 := setLin2_spec (w := []) (0 : Fin 13) 1 3 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 0 1 3 ρ0 0 r3 r8
  rw [r0, r1] at h1
  set ρ1 := setR ρ0 3 (0 * n + 1 * s + 3)
  have h2 := setLin2_spec (w := []) (0 : Fin 13) 1 4 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 4 1 8 ρ1 0
    (by simp [ρ1, setR, r4]) (by simp [ρ1, setR, r8])
  rw [show ρ1 0 = n by simp [ρ1, setR, r0], show ρ1 1 = s by simp [ρ1, setR, r1]] at h2
  set ρ2 := setR ρ1 4 (4 * n + 1 * s + 8)
  have h3 := setLin2_spec (w := []) (0 : Fin 13) 1 5 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 3 1 5 ρ2 0
    (by simp [ρ2, ρ1, setR, r5]) (by simp [ρ2, ρ1, setR, r8])
  rw [show ρ2 0 = n by simp [ρ2, ρ1, setR, r0], show ρ2 1 = s by simp [ρ2, ρ1, setR, r1]] at h3
  set ρ3 := setR ρ2 5 (3 * n + 1 * s + 5)
  have h4 := setLin2_spec (w := []) (0 : Fin 13) 1 6 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 4 1 9 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR, r6]) (by simp [ρ3, ρ2, ρ1, setR, r8])
  rw [show ρ3 0 = n by simp [ρ3, ρ2, ρ1, setR, r0], show ρ3 1 = s by simp [ρ3, ρ2, ρ1, setR, r1]] at h4
  set ρ4 := setR ρ3 6 (4 * n + 1 * s + 9)
  have h5 := emitAndChainTailRev_spec (w := []) (m := n + (4 * n + 9)) (3 : Fin 13) 4 5 6 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (s + 3) (3 * n + 1) (4 * n + 5) 0 (by omega) (by omega) (by omega) (by omega) ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR])
    (by simp [ρ4, ρ3, ρ2, setR]; omega)
    (by simp [ρ4, ρ3, setR]; omega)
    (by simp [ρ4, setR]; omega)
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, r9])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, r10])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, r11])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, r12])
  set ρ5 := setR (setR (setR (setR ρ4 4 (4 * n + 5 + 0))
    5 (3 * n + 1 + 1)) 6 (4 * n + 5 + 1)) 3 0
  have h6 := runs_dec (w := []) (5 : Fin 13) ρ5 0
  set ρ6 := setR ρ5 5 (ρ5 5 - 1)
  have hρ6_5 : ρ6 5 = 3 * n + 1 := by simp [ρ6, ρ5, setR]
  have hρ6_4 : ρ6 4 = 4 * n + 5 := by simp [ρ6, ρ5, setR]
  have h7 := emitQCNOT_spec (w := []) (m := n + (4 * n + 9)) (5 : Fin 13) 4 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ6 0 (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r9])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r10])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r11])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r12])
    ⟨3 * n + 1, by omega⟩ ⟨4 * n + 5, by omega⟩ (by simp; omega) (by omega) (by omega)
  have h8 := zeroReg_spec (w := []) (4 : Fin 13) (4 * n + 5) ρ6 0 hρ6_4
  set ρ7 := setR ρ6 4 0
  have h9 := zeroReg_spec (w := []) (5 : Fin 13) (3 * n + 1) ρ7 0 (by simp [ρ7, hρ6_5, setR])
  set ρ8 := setR ρ7 5 0
  have h10 := zeroReg_spec (w := []) (6 : Fin 13) (4 * n + 6) ρ8 0 (by simp [ρ8, ρ7, ρ6, ρ5, setR])
  set ρ9 := setR ρ8 6 0
  refine ⟨ρ9, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
  · refine runs_rw
      (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq h10))))))))) ?_ ?_
    · have hmul : (s + 3) * (96 * (4 * n + 5 + 0 + (s + 3)) + 96 * (3 * n + 1 + (0 + 1) + (s + 3)) +
          96 * (4 * n + 5 + (0 + 1) + (s + 3)) + 50) ≤ 3000 * (n + 1) ^ 2 := by
        calc (s + 3) * (96 * (4 * n + 5 + 0 + (s + 3)) + 96 * (3 * n + 1 + (0 + 1) + (s + 3)) +
              96 * (4 * n + 5 + (0 + 1) + (s + 3)) + 50)
            ≤ (n + 1) * (3000 * (n + 1)) := Nat.mul_le_mul (by omega) (by omega)
          _ = 3000 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
      omega
    · simp only [List.nil_append, List.append_nil]
      rw [show 3 * n + 1 + n + 4 = 4 * n + 5 by omega,
          show s + 4 = (s + 3) + 1 by omega,
          andChainAux_reverse_eq (3 * n + 1) (4 * n + 5) (s + 3),
          encodeQuantumGates_compile_append,
          encodeQuantumGates_compile_cx (by omega) (by omega) (by omega)]
      simp [compile, encodeQuantumGates]

private theorem emitStepCopy_spec (n s rem : Nat) (hs : 2 * s + 2 ≤ n)
    (ρ0 : Regs 12) (h0 : LoopClean n s rem ρ0) :
    ∃ ρF, LoopClean n s rem ρF ∧
      Runs [] emitStepCopy ρ0 0 ρF 0 (3600 * (n + 1) ^ 2 + 2600 * (n + 1) + 1000)
        (encodeQuantumGates (compile (n + (4 * n + 9))
          (parseStepCopy n s n (2 * n) (3 * n) (3 * n + 1)))) := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := h0
  have h1 := setLin2_spec (w := []) (0 : Fin 13) 1 4 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 4 1 8 ρ0 0 r4 r8
  rw [r0, r1] at h1
  set ρ1 := setR ρ0 4 (4 * n + 1 * s + 8)
  have h2 := setLin2_spec (w := []) (0 : Fin 13) 1 5 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 3 0 0 ρ1 0
    (by simp [ρ1, setR, r5]) (by simp [ρ1, setR, r8])
  rw [show ρ1 0 = n by simp [ρ1, setR, r0], show ρ1 1 = s by simp [ρ1, setR, r1]] at h2
  set ρ2 := setR ρ1 5 (3 * n + 0 * s + 0)
  have h3 := emitQCNOT_spec (w := []) (m := n + (4 * n + 9)) (4 : Fin 13) 5 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 0 (by simp [ρ2, ρ1, setR, r9]) (by simp [ρ2, ρ1, setR, r10])
    (by simp [ρ2, ρ1, setR, r11]) (by simp [ρ2, ρ1, setR, r12])
    ⟨4 * n + s + 8, by omega⟩ ⟨3 * n, by omega⟩ (by simp; omega)
    (by simp [ρ2, ρ1, setR]) (by simp [ρ2, setR])
  have h4 := zeroReg_spec (w := []) (5 : Fin 13) (3 * n) ρ2 0 (by simp [ρ2, setR])
  set ρ3 := setR ρ2 5 0
  have h5 := setLin2_spec (w := []) (0 : Fin 13) 1 3 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 0 1 0 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR, r3]) (by simp [ρ3, ρ2, ρ1, setR, r8])
  rw [show ρ3 0 = n by simp [ρ3, ρ2, ρ1, setR, r0], show ρ3 1 = s by simp [ρ3, ρ2, ρ1, setR, r1]] at h5
  set ρ4 := setR ρ3 3 (0 * n + 1 * s + 0)
  have h6 := setLin2_spec (w := []) (0 : Fin 13) 1 5 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 0 0 1 ρ4 0
    (by simp [ρ4, ρ3, setR]) (by simp [ρ4, ρ3, ρ2, ρ1, setR, r8])
  rw [show ρ4 0 = n by simp [ρ4, ρ3, ρ2, ρ1, setR, r0], show ρ4 1 = s by simp [ρ4, ρ3, ρ2, ρ1, setR, r1]] at h6
  set ρ5 := setR ρ4 5 (0 * n + 0 * s + 1)
  have h7 := setLin2_spec (w := []) (0 : Fin 13) 1 6 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 1 0 0 ρ5 0
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, r6]) (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, r8])
  rw [show ρ5 0 = n by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, r0], show ρ5 1 = s by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, r1]] at h7
  set ρ6 := setR ρ5 6 (1 * n + 0 * s + 0)
  have h8 := emitStride2CCX_spec (w := []) (m := n + (4 * n + 9)) (3 : Fin 13) 4 5 6 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    s (4 * n + s + 8) 1 n (by omega) (by omega) (by omega)
    (fun i hi => by omega) (fun i hi => by omega) (fun i hi => by omega) ρ6 0
    (by simp [ρ6, ρ5, ρ4, setR]) (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR])
    (by simp [ρ6, ρ5, setR]) (by simp [ρ6, setR])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r9])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r10])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r11])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r12])
  set ρ7 := setR (setR (setR ρ6 5 (1 + 2 * s)) 6 (n + s)) 3 0
  have h9 := zeroReg_spec (w := []) (5 : Fin 13) (1 + 2 * s) ρ7 0 (by simp [ρ7, setR])
  set ρ8 := setR ρ7 5 0
  have h10 := zeroReg_spec (w := []) (6 : Fin 13) (n + s) ρ8 0 (by simp [ρ8, ρ7, setR])
  set ρ9 := setR ρ8 6 0
  have h11 := zeroReg_spec (w := []) (4 : Fin 13) (4 * n + s + 8) ρ9 0
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR])
  set ρ10 := setR ρ9 4 0
  have hc10 : LoopClean n s rem ρ10 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
  have h12 := setTailLen_spec n s rem ρ10 hc10
  set ρ11 := setR ρ10 3 (n - (2 * s + 2))
  have h13 := setLin2_spec (w := []) (0 : Fin 13) 1 4 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 4 1 8 ρ11 0
    (by simp [ρ11, ρ10, setR])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r8])
  rw [show ρ11 0 = n by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r0],
      show ρ11 1 = s by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r1]] at h13
  set ρ12 := setR ρ11 4 (4 * n + 1 * s + 8)
  have h14 := setLin2_spec (w := []) (0 : Fin 13) 1 5 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 0 2 2 ρ12 0
    (by simp [ρ12, ρ11, ρ10, ρ9, ρ8, setR])
    (by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r8])
  rw [show ρ12 0 = n by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r0],
      show ρ12 1 = s by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r1]] at h14
  set ρ13 := setR ρ12 5 (0 * n + 2 * s + 2)
  have h15 := setLin2_spec (w := []) (0 : Fin 13) 1 6 8
    (by decide) (by decide) (by decide) (by decide) (by decide) 2 0 0 ρ13 0
    (by simp [ρ13, ρ12, ρ11, ρ10, ρ9, setR])
    (by simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r8])
  rw [show ρ13 0 = n by simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r0],
      show ρ13 1 = s by simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r1]] at h15
  set ρ14 := setR ρ13 6 (2 * n + 0 * s + 0)
  have h16 := emitCCopyG_spec (w := []) (m := n + (4 * n + 9)) (3 : Fin 13) 4 5 6 9 10 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (n - (2 * s + 2)) (4 * n + s + 8) (2 * s + 2) (2 * n)
    (by omega) (by omega) (by omega) (by omega) (by omega) ρ14 0
    (by simp [ρ14, ρ13, ρ12, ρ11, setR]) (by simp [ρ14, ρ13, ρ12, setR])
    (by simp [ρ14, ρ13, setR]) (by simp [ρ14, setR])
    (by simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r9])
    (by simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r10])
    (by simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r11])
    (by simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, r12])
  set ρ15 := setR (setR (setR ρ14 5 (2 * s + 2 + (n - (2 * s + 2)))) 6 (2 * n + (n - (2 * s + 2)))) 3 0
  have h17 := zeroReg_spec (w := []) (4 : Fin 13) (4 * n + s + 8) ρ15 0
    (by simp [ρ15, ρ14, ρ13, ρ12, setR])
  set ρ16 := setR ρ15 4 0
  have h18 := zeroReg_spec (w := []) (5 : Fin 13) (2 * s + 2 + (n - (2 * s + 2))) ρ16 0 (by simp [ρ16, ρ15, setR])
  set ρ17 := setR ρ16 5 0
  have h19 := zeroReg_spec (w := []) (6 : Fin 13) (2 * n + (n - (2 * s + 2))) ρ17 0 (by simp [ρ17, ρ16, ρ15, setR])
  set ρ18 := setR ρ17 6 0
  refine ⟨ρ18, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ18, ρ17, ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
  · have hA := h1.seq (h2.seq (h3.seq h4))
    have hB := h5.seq (h6.seq (h7.seq (h8.seq (h9.seq (h10.seq h11)))))
    have hC := h12.seq (h13.seq (h14.seq (h15.seq (h16.seq (h17.seq (h18.seq h19))))))
    have hAll := hA.seq (hB.seq hC)
    refine runs_rw hAll ?_ ?_
    · have hmul1 : s * (96 * (4 * n + s + 8) + 96 * (1 + 2 * s) + 96 * (n + s) + 50) ≤ 1800 * (n + 1) ^ 2 := by
        calc s * (96 * (4 * n + s + 8) + 96 * (1 + 2 * s) + 96 * (n + s) + 50)
            ≤ (n + 1) * (1800 * (n + 1)) := Nat.mul_le_mul (by omega) (by omega)
          _ = 1800 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
      have hmul2 : (n - (2 * s + 2)) * (96 * (4 * n + s + 8) + 96 * (2 * s + 2 + (n - (2 * s + 2))) +
          96 * (2 * n + (n - (2 * s + 2))) + 36) ≤ 1800 * (n + 1) ^ 2 := by
        calc (n - (2 * s + 2)) * (96 * (4 * n + s + 8) + 96 * (2 * s + 2 + (n - (2 * s + 2))) +
              96 * (2 * n + (n - (2 * s + 2))) + 36)
            ≤ (n + 1) * (1800 * (n + 1)) := Nat.mul_le_mul (by omega) (by omega)
          _ = 1800 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
      omega
    · simp only [List.nil_append, List.append_nil]
      rw [← oddCCopyG_eq_stride2CCX (4 * n + s + 8) n s,
          ← encodeQuantumGates_compile_append,
          ← encodeQuantumGates_compile_cx (by omega) (by omega) (by omega)]
      unfold parseStepCopy
      simp only [show 3 * n + 1 + n + 4 + (s + 3) = 4 * n + s + 8 by omega,
        List.cons_append, List.nil_append]

private theorem emitParseStep_spec (n s rem : Nat) (hs : 2 * s + 2 ≤ n)
    (ρ0 : Regs 12) (h0 : LoopClean n s rem ρ0) :
    ∃ ρF, LoopClean n s rem ρF ∧
      Runs [] emitParseStep ρ0 0 ρF 0 (12800 * (n + 1) ^ 2 + 23400 * (n + 1) + 9400)
        (encodeQuantumGates (compile (n + (4 * n + 9))
          (parsePairStepG n s n (2 * n) (3 * n) (3 * n + 1)))) := by
  obtain ⟨ρ1, hc1, h1⟩ := emitStepFlags_spec n s rem hs ρ0 h0
  obtain ⟨ρ2, hc2, h2⟩ := emitStepAnd_spec n s rem hs ρ1 hc1
  obtain ⟨ρ3, hc3, h3⟩ := emitStepCopy_spec n s rem hs ρ2 hc2
  obtain ⟨ρ4, hc4, h4⟩ := emitStepAndRev_spec n s rem hs ρ3 hc3
  obtain ⟨ρ5, hc5, h5⟩ := emitStepFlagsRev_spec n s rem hs ρ4 hc4
  refine ⟨ρ5, hc5, ?_⟩
  refine runs_rw (h1.seq (h2.seq (h3.seq (h4.seq h5)))) ?_ ?_
  · generalize (n + 1) ^ 2 = sq
    generalize (n + 1) = m
    omega
  · rw [← encodeQuantumGates_compile_append, ← encodeQuantumGates_compile_append,
        ← encodeQuantumGates_compile_append, ← encodeQuantumGates_compile_append]
    unfold parsePairStepG parseStepFwd
    simp [List.reverse_append, List.append_assoc]

/-- Helper: tail of `parsePairLoopG` from `s` to `s + rem`. -/
private def parsePairTail (n : Nat) : Nat → Nat → List AG
  | _, 0 => []
  | s, rem + 1 =>
      parsePairStepG n s n (2 * n) (3 * n) (3 * n + 1) ++ parsePairTail n (s + 1) rem

private theorem parsePairLoopG_add (n : Nat) : ∀ (s rem : Nat),
    parsePairLoopG n n (2 * n) (3 * n) (3 * n + 1) (s + rem) =
      parsePairLoopG n n (2 * n) (3 * n) (3 * n + 1) s ++ parsePairTail n s rem
  | s, 0 => by simp [parsePairTail]
  | s, rem + 1 => by
    have h1 : s + (rem + 1) = (s + 1) + rem := by omega
    rw [h1, parsePairLoopG_add n (s + 1) rem]
    simp [parsePairLoopG, parsePairTail, List.append_assoc]

private theorem emitParseLoop_spec (n : Nat) :
    ∀ (rem s : Nat), 2 * (s + rem) ≤ n →
      ∀ (ρ0 : Regs 12), LoopClean n s rem ρ0 →
        ∃ ρF, LoopClean n (s + rem) 0 ρF ∧
          Runs [] emitParseLoop ρ0 0 ρF 0
            (rem * (12800 * (n + 1) ^ 2 + 23400 * (n + 1) + 9410) + 2)
            (encodeQuantumGates (compile (n + (4 * n + 9)) (parsePairTail n s rem)))
  | 0, s, _, ρ0, h0 => by
    refine ⟨ρ0, by simpa using h0, ?_⟩
    exact ⟨2, by omega, Exec.whileZ h0.2.2.1⟩
  | rem + 1, s, hbound, ρ0, h0 => by
    have hnz : ρ0 2 ≠ 0 := by have := h0.2.2.1; omega
    obtain ⟨ρ1, hc1, hstep⟩ := emitParseStep_spec n s (rem + 1) (by omega) ρ0 h0
    have hinc := runs_inc (w := []) (1 : Fin 13) ρ1 0
    set ρ2 := setR ρ1 1 (ρ1 1 + 1)
    have hdec := runs_dec (w := []) (2 : Fin 13) ρ2 0
    set ρ3 := setR ρ2 2 (ρ2 2 - 1)
    have hc3 : LoopClean n (s + 1) rem ρ3 := by
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := hc1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [ρ3, ρ2, setR, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
    obtain ⟨c1, hc1b, he1⟩ := hstep.seq (hinc.seq hdec)
    obtain ⟨ρF, hcF, hrec⟩ := emitParseLoop_spec n rem (s + 1) (by omega) ρ3 hc3
    obtain ⟨c2, hc2b, he2⟩ := hrec
    refine ⟨ρF, by simpa [show s + 1 + rem = s + (rem + 1) by omega] using hcF, ?_⟩
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · have hex := Exec.whileS hnz he1 he2
      have ho : (encodeQuantumGates (compile (n + (4 * n + 9))
          (parsePairStepG n s n (2 * n) (3 * n) (3 * n + 1))) ++ ([] ++ [])) ++
          encodeQuantumGates (compile (n + (4 * n + 9)) (parsePairTail n (s + 1) rem)) =
          encodeQuantumGates (compile (n + (4 * n + 9)) (parsePairTail n s (rem + 1))) := by
        simp only [List.append_nil]
        rw [← encodeQuantumGates_compile_append]
        rfl
      rw [ho] at hex
      exact hex

/-! ## 5. Headline theorem: `parsePairFamily_pUniform` -/

/-- **PROVED.** The full `Stage4ParseAG.parsePairG` reversible parser circuit family is
    P-uniform (`PUniformQuantum`), verified end-to-end through `Stage4PolySize.polyTime_of_rm`
    with cubic RM step bound `≤ 50000 * (n + 1) ^ 3`. -/
theorem parsePairFamily_pUniform : PUniformQuantum parsePairFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitParsePair
    (fun n => encodeQuantumCircuit (parsePairFamily n))
    (fun n => 50000 * (n + 1) ^ 3)
    (⟨50000, 3, fun _ => Nat.le_refl _⟩)
    (fun n => ?_)
  obtain ⟨ρ1, hc1, h1⟩ := emitPairHdrInit_spec n
  obtain ⟨ρ2, _, h2⟩ := emitParseLoop_spec n (n / 2) 0 (by omega) ρ1 hc1
  obtain ⟨steps, hsteps, hexec⟩ := h1.seq h2
  refine ⟨ρ2, 0, steps, ?_, ?_⟩
  · have h1le : 1 ≤ n + 1 := Nat.succ_pos n
    have hsq : n + 1 ≤ (n + 1) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    have hcb : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := by
      rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    have hloop : (n / 2) * (12800 * (n + 1) ^ 2 + 23400 * (n + 1) + 9410) ≤ 46000 * (n + 1) ^ 3 := by
      calc (n / 2) * (12800 * (n + 1) ^ 2 + 23400 * (n + 1) + 9410)
          ≤ (n + 1) * (46000 * (n + 1) ^ 2) := Nat.mul_le_mul (by omega) (by omega)
        _ = 46000 * (n + 1) ^ 3 := by
          rw [Nat.mul_left_comm, Nat.mul_comm (n + 1) ((n + 1) ^ 2), ← Nat.pow_succ]
    omega
  · have htail : parsePairTail n 0 (n / 2) = parsePairG n n (2 * n) (3 * n) (3 * n + 1) := by
      have h := parsePairLoopG_add n 0 (n / 2)
      simp [parsePairLoopG] at h
      exact h.symm
    rw [htail] at hexec
    exact hexec

end PvsBQP.Stage4.RMEmitParseFull
