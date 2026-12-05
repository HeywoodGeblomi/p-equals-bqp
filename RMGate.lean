import RMExpr
import LogHadamardCompiler

/-!
# Concrete register file and the gate-emission macro

64 registers (`Regs 63`). Registers `20`–`43` are *scratch*: every macro below expects them to
be `0` and leaves them `0`. `gate ea eb et` evaluates three expressions, replicates the
`NG.ok` check against the width register `rW`, and emits exactly
`E W [⟨a, b, t⟩] = encodeClassicalGates ([⟨a, b, t⟩].filterMap (NG.toCG W))`.
-/

namespace PvsBQP
namespace RM

open LHC

abbrev NR : Nat := 63
abbrev Rg := Fin (NR + 1)

/-! ## Output of a list of NAND gates for width `W` -/

def E (W : Nat) (gs : List NG) : List OutSym := encodeClassicalGates (gs.filterMap (NG.toCG W))

theorem encodeClassicalGates_append {m : Nat} (a b : List (ClassicalGate m)) :
    encodeClassicalGates (a ++ b) = encodeClassicalGates a ++ encodeClassicalGates b := by
  induction a with
  | nil => rfl
  | cons g a ih => simp [encodeClassicalGates, ih]

@[simp] theorem E_nil (W : Nat) : E W [] = [] := rfl

theorem E_append (W : Nat) (a b : List NG) : E W (a ++ b) = E W a ++ E W b := by
  simp [E, List.filterMap_append, encodeClassicalGates_append]

theorem E_cons (W : Nat) (g : NG) (gs : List NG) : E W (g :: gs) = E W [g] ++ E W gs := by
  rw [show g :: gs = [g] ++ gs from rfl, E_append]

theorem E_flatMap {α : Type} (W : Nat) (l : List α) (F : α → List NG) :
    E W (l.flatMap F) = l.flatMap (fun x => E W (F x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, E_append, ih, List.flatMap_cons]

theorem E_ok (W : Nat) (g : NG) (h : g.ok W) :
    E W [g] = .gNand :: (encodeNat g.a ++ .sep :: (encodeNat g.b ++ .sep :: (encodeNat g.t ++ [.sep]))) := by
  simp only [E, List.filterMap_cons, List.filterMap_nil, NG.toCG, h, ↓reduceDIte]
  simp [encodeClassicalGates, encodeClassicalGate, NG.cg]

theorem E_not_ok (W : Nat) (g : NG) (h : ¬ g.ok W) : E W [g] = [] := by
  simp only [E, List.filterMap_cons, List.filterMap_nil, NG.toCG, h, ↓reduceDIte]
  rfl

/-! ## Registers -/

abbrev rW : Rg := 14
abbrev rGA : Rg := 20
abbrev rGB : Rg := 21
abbrev rGT : Rg := 22
abbrev rCF : Rg := 23
abbrev rAT : Rg := 24
abbrev rHQ : Rg := 25
def tmps : List Rg := [26, 27, 28, 29, 30, 31]
abbrev rEy : Rg := 32
abbrev rEq : Rg := 33
abbrev rEb : Rg := 34
abbrev rEt : Rg := 35
abbrev rRp : Rg := 36
abbrev rRt : Rg := 37
abbrev rRf : Rg := 38
abbrev rHB : Rg := 39

def scratch : List Rg := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

def Clean (ρ : Regs NR) : Prop := ∀ s ∈ scratch, ρ s = 0

theorem Clean.setR {ρ : Regs NR} (h : Clean ρ) (r : Rg) (hr : r ∉ scratch) (v : Nat) :
    Clean (setR ρ r v) := fun s hs => by
  rw [setR_other _ _ (fun e => hr (by rw [← e]; exact hs))]; exact h s hs

theorem tmps_sub : ∀ t ∈ tmps, t ∈ scratch := by decide

theorem Clean.tz {ρ : Regs NR} (h : Clean ρ) : ∀ t ∈ tmps, ρ t = 0 := fun t ht =>
  h t (tmps_sub t ht)

section Macros
variable {w : List OutSym}

/-- Evaluate into a scratch-free destination `dst` (which must be `0`). -/
theorem intoT (B : Nat) (e : Ex NR) (dst : Rg) (ρ : Regs NR) (p : Nat)
    (hnd : (dst :: tmps).Nodup) (hn : e.need ≤ 6) (hr : ∀ r ∈ e.regs, r ∉ dst :: tmps)
    (hd : ρ dst = 0) (ht : ∀ t ∈ tmps, ρ t = 0) (hl : e.AllLe ρ B) :
    Runs w (e.into dst tmps) ρ p (setR ρ dst (e.eval ρ)) p (cb B e.cc e.dd) [] :=
  Ex.into_spec B e dst tmps ρ p hnd (by simpa [tmps] using hn) hr hd ht hl

/-- `if e = 0 then A else B'` (via the flag `rCF`, cleared before either branch). -/
def ifE (e : Ex NR) (A B' : Stmt NR) : Stmt NR :=
  .seq (e.into rCF tmps) (.ifZ rCF (.seq (clear rCF) A) (.seq (clear rCF) B'))

theorem ifE_spec (B : Nat) (e : Ex NR) (A B' : Stmt NR) (ρ ρ' : Regs NR) (p p' C : Nat) (o : List OutSym)
    (h0 : ρ rCF = 0) (htz : ∀ t ∈ tmps, ρ t = 0) (hr : ∀ r ∈ e.regs, r ∉ rCF :: tmps)
    (hn : e.need ≤ 6) (hl : e.AllLe ρ B)
    (hA : e.eval ρ = 0 → Runs w A ρ p ρ' p' C o) (hB : e.eval ρ ≠ 0 → Runs w B' ρ p ρ' p' C o) :
    Runs w (ifE e A B') ρ p ρ' p' (cb B e.cc e.dd + (6 * B + 6 + C)) o := by
  have h1 := intoT (w := w) B e rCF ρ p (by decide) hn hr h0 htz hl
  have hv := Ex.eval_le e hl
  have hcl := clear_spec (w := w) rCF (setR ρ rCF (e.eval ρ)) p
  rw [setR_same, setR_setR, setR_of_eq _ _ _ h0] at hcl
  by_cases hz : e.eval ρ = 0
  · have h2 := Runs.ifZT (b := .seq (clear rCF) B') (by rw [setR_same]; exact hz) (hcl.seq (hA hz))
    exact ((h1.seq h2).mono (by omega)).out (by simp)
  · have h2 := Runs.ifZF (a := .seq (clear rCF) A) (by rw [setR_same]; exact hz) (hcl.seq (hB hz))
    exact ((h1.seq h2).mono (by omega)).out (by simp)

/-- Emit `encodeNat (ρ x)` (state unchanged). -/
def emitN (x : Rg) : Stmt NR := emitNat x rEy rEq rEb rEt

theorem emitN_spec (B : Nat) (x : Rg) (hxy : x ≠ rEy) (hxt : x ≠ rEt) (ρ : Regs NR) (p : Nat)
    (hy : ρ rEy = 0) (hq : ρ rEq = 0) (hb : ρ rEb = 0) (ht : ρ rEt = 0)
    (hxB : ρ x ≤ B) : Runs w (emitN x) ρ p ρ p (cb B 104 1) (encodeNat (ρ x)) := by
  have h := emitNat_spec (w := w) x rEy rEq rEb rEt hxy hxt (by decide) (by decide) (by decide)
    (by decide) ρ p hq hb ht
  rw [setR_of_eq _ _ _ hy, hy] at h
  refine h.mono (Nat.le_trans ?_ (cb_lin (B := B) 96 8 hxB))
  omega


/-! ## The gate macro -/

open Ex in
def f1 : Ex NR := add (add (sub (add (reg rGA) (const 1)) (reg rW)) (sub (add (reg rGB) (const 1)) (reg rW)))
  (sub (add (reg rGT) (const 1)) (reg rW))
open Ex in
def f2 : Ex NR := add (sub (reg rGA) (reg rGT)) (sub (reg rGT) (reg rGA))
open Ex in
def f3 : Ex NR := add (sub (reg rGB) (reg rGT)) (sub (reg rGT) (reg rGB))

def emitG : Stmt NR :=
  .seq (.emit .gNand) (.seq (emitN rGA) (.seq (.emit .sep) (.seq (emitN rGB) (.seq (.emit .sep)
    (.seq (emitN rGT) (.emit .sep))))))

/-- Emit the NAND gate `⟨ea, eb, et⟩` if it is well formed for width `ρ rW`. -/
def gate (ea eb et : Ex NR) : Stmt NR :=
  .seq (ea.into rGA tmps) (.seq (eb.into rGB tmps) (.seq (et.into rGT tmps)
    (.seq (ifE f1 (ifE f2 .skip (ifE f3 .skip emitG)) .skip)
      (.seq (clear rGA) (.seq (clear rGB) (clear rGT))))))

def gcost (B : Nat) (ea eb et : Ex NR) : Nat :=
  cb B ea.cc ea.dd + cb B eb.cc eb.dd + cb B et.cc et.dd + cb B 1000 1

/-- Expressions over non-scratch registers (decidable; prove with `by decide`). -/
def Good (e : Ex NR) : Prop := (∀ r ∈ e.regs, r ∉ scratch) ∧ e.need ≤ 6

instance (e : Ex NR) : Decidable (Good e) := by unfold Good; infer_instance

theorem sub_scr : ∀ r ∈ (rGA :: rGB :: rGT :: rCF :: rAT :: tmps), r ∈ scratch := by decide

theorem Good.out {e : Ex NR} (h : Good e) (d : Rg) (hd : d ∈ scratch) (L : List Rg)
    (hL : ∀ r ∈ L, r ∈ scratch) : ∀ r ∈ e.regs, r ∉ d :: L := by
  intro r hr hm
  simp only [List.mem_cons] at hm
  rcases hm with e | e
  · exact h.1 r hr (e ▸ hd)
  · exact h.1 r hr (hL r e)

theorem gate_spec (B : Nat) (ea eb et : Ex NR) (hga : Good ea) (hgb : Good eb) (hgt : Good et)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ) (hla : ea.AllLe ρ B) (hlb : eb.AllLe ρ B)
    (hlt : et.AllLe ρ B) (hbd : ea.eval ρ + eb.eval ρ + et.eval ρ + ρ rW + 3 ≤ B) :
    Runs w (gate ea eb et) ρ p ρ p (gcost B ea eb et)
      (E (ρ rW) [⟨ea.eval ρ, eb.eval ρ, et.eval ρ⟩]) := by
  have hT : ∀ r ∈ tmps, r ∈ scratch := tmps_sub
  have zA : ρ rGA = 0 := hc _ (by decide)
  have zB : ρ rGB = 0 := hc _ (by decide)
  have zT : ρ rGT = 0 := hc _ (by decide)
  have zC : ρ rCF = 0 := hc _ (by decide)
  have zy : ρ rEy = 0 := hc _ (by decide)
  have zq : ρ rEq = 0 := hc _ (by decide)
  have zb : ρ rEb = 0 := hc _ (by decide)
  have zt : ρ rEt = 0 := hc _ (by decide)
  have nA : rGA ∉ eb.regs := fun h => hgb.1 _ h (by decide)
  have nA' : rGA ∉ et.regs := fun h => hgt.1 _ h (by decide)
  have nB : rGB ∉ et.regs := fun h => hgt.1 _ h (by decide)
  let vA := ea.eval ρ
  let vB := eb.eval ρ
  let vT := et.eval ρ
  let W := ρ rW
  have h1 := intoT (w := w) B ea rGA ρ p (by decide) hga.2 (hga.out _ (by decide) _ hT) zA hc.tz hla
  have h2 := intoT (w := w) B eb rGB (setR ρ rGA vA) p (by decide) hgb.2 (hgb.out _ (by decide) _ hT)
    (by rw [setR_other _ _ (by decide)]; exact zB)
    (fun t ht => by rw [setR_other _ _ (fun e => by rw [e] at ht; revert ht; decide)]; exact hc.tz t ht)
    (Ex.allLe_setR _ _ _ _ _ nA hlb)
  rw [Ex.eval_setR _ _ _ _ nA] at h2
  have h3 := intoT (w := w) B et rGT (setR (setR ρ rGA vA) rGB vB) p (by decide) hgt.2
    (hgt.out _ (by decide) _ hT)
    (by rw [setR_other _ _ (by decide), setR_other _ _ (by decide)]; exact zT)
    (fun t ht => by
      rw [setR_other _ _ (fun e => by rw [e] at ht; revert ht; decide),
        setR_other _ _ (fun e => by rw [e] at ht; revert ht; decide)]; exact hc.tz t ht)
    (Ex.allLe_setR _ _ _ _ _ nB (Ex.allLe_setR _ _ _ _ _ nA' hlt))
  rw [Ex.eval_setR _ _ _ _ nB, Ex.eval_setR _ _ _ _ nA'] at h3
  let ρ3 := setR (setR (setR ρ rGA vA) rGB vB) rGT vT
  have z3C : ρ3 rCF = 0 := by simp (config := {decide := true}) [ρ3, setR, zC]
  have z3t : ∀ t ∈ tmps, ρ3 t = 0 := fun t ht => by
    simp only [ρ3]
    rw [setR_other _ _ (fun e => by rw [e] at ht; revert ht; decide),
      setR_other _ _ (fun e => by rw [e] at ht; revert ht; decide),
      setR_other _ _ (fun e => by rw [e] at ht; revert ht; decide)]; exact hc.tz t ht
  have e3A : ρ3 rGA = vA := by simp (config := {decide := true}) [ρ3, setR]
  have e3B : ρ3 rGB = vB := by simp (config := {decide := true}) [ρ3, setR]
  have e3T : ρ3 rGT = vT := by simp (config := {decide := true}) [ρ3, setR]
  have e3W : ρ3 rW = W := by simp [ρ3, setR, W]; rfl
  have e3y : ρ3 rEy = 0 := by simp (config := {decide := true}) [ρ3, setR, zy]
  have e3q : ρ3 rEq = 0 := by simp (config := {decide := true}) [ρ3, setR, zq]
  have e3b : ρ3 rEb = 0 := by simp (config := {decide := true}) [ρ3, setR, zb]
  have e3t : ρ3 rEt = 0 := by simp (config := {decide := true}) [ρ3, setR, zt]
  have hA : vA ≤ B := by omega
  have hB : vB ≤ B := by omega
  have hTb : vT ≤ B := by omega
  have hEm : Runs w emitG ρ3 p ρ3 p (3 * cb B 104 1 + 4)
      (.gNand :: (encodeNat vA ++ .sep :: (encodeNat vB ++ .sep :: (encodeNat vT ++ [.sep])))) := by
    have a1 := emitN_spec (w := w) B rGA (by decide) (by decide) ρ3 p e3y e3q e3b e3t (by omega)
    have a2 := emitN_spec (w := w) B rGB (by decide) (by decide) ρ3 p e3y e3q e3b e3t (by omega)
    have a3 := emitN_spec (w := w) B rGT (by decide) (by decide) ρ3 p e3y e3q e3b e3t (by omega)
    rw [e3A] at a1; rw [e3B] at a2; rw [e3T] at a3
    exact (((Runs.emit .gNand ρ3 p).seq (a1.seq ((Runs.emit .sep ρ3 p).seq (a2.seq
      ((Runs.emit .sep ρ3 p).seq (a3.seq (Runs.emit .sep ρ3 p))))))).mono (by omega)).out (by simp)
  let g : NG := ⟨vA, vB, vT⟩
  have ev1 : f1.eval ρ3 = ((vA + 1) - W) + ((vB + 1) - W) + ((vT + 1) - W) := by
    simp only [f1, Ex.eval, e3A, e3B, e3T, e3W]
  have ev2 : f2.eval ρ3 = (vA - vT) + (vT - vA) := by simp only [f2, Ex.eval, e3A, e3T]
  have ev3 : f3.eval ρ3 = (vB - vT) + (vT - vB) := by simp only [f3, Ex.eval, e3B, e3T]
  have l1 : f1.AllLe ρ3 B := by
    simp only [f1, Ex.AllLe, Ex.eval, e3A, e3B, e3T, e3W]; omega
  have l2 : f2.AllLe ρ3 B := by simp only [f2, Ex.AllLe, Ex.eval, e3A, e3T]; omega
  have l3 : f3.AllLe ρ3 B := by simp only [f3, Ex.AllLe, Ex.eval, e3B, e3T]; omega
  let Cem := 3 * cb B 104 1 + 4
  let C3 := cb B f3.cc f3.dd + (6 * B + 6 + Cem)
  let C2 := cb B f2.cc f2.dd + (6 * B + 6 + C3)
  have hif : Runs w (ifE f1 (ifE f2 .skip (ifE f3 .skip emitG)) .skip) ρ3 p ρ3 p
      (cb B f1.cc f1.dd + (6 * B + 6 + C2)) (E W [g]) := by
    refine ifE_spec B f1 _ _ ρ3 ρ3 p p _ _ z3C z3t (by decide) (by decide) l1 ?_ ?_
    · intro hz1
      refine ifE_spec B f2 _ _ ρ3 ρ3 p p _ _ z3C z3t (by decide) (by decide) l2 ?_ ?_
      · intro hz2
        have : ¬ g.ok W := fun h => h.2.2.2.1 (by simp only [g]; omega)
        exact ((Runs.skip ρ3 p).mono (Nat.zero_le _)).out (E_not_ok W g this).symm
      · intro hz2
        refine ifE_spec B f3 _ _ ρ3 ρ3 p p _ _ z3C z3t (by decide) (by decide) l3 ?_ ?_
        · intro hz3
          have : ¬ g.ok W := fun h => h.2.2.2.2 (by simp only [g]; omega)
          exact ((Runs.skip ρ3 p).mono (Nat.zero_le _)).out (E_not_ok W g this).symm
        · intro hz3
          have : g.ok W := by
            simp only [NG.ok, g]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
          exact hEm.out (E_ok W g this).symm
    · intro hz1
      have : ¬ g.ok W := fun h => by
        simp only [NG.ok, g] at h; omega
      exact ((Runs.skip ρ3 p).mono (Nat.zero_le _)).out (E_not_ok W g this).symm
  have c1 := clear_spec (w := w) rGA ρ3 p
  have c2 := clear_spec (w := w) rGB (setR ρ3 rGA 0) p
  have c3 := clear_spec (w := w) rGT (setR (setR ρ3 rGA 0) rGB 0) p
  have fin : setR (setR (setR ρ3 rGA 0) rGB 0) rGT 0 = ρ := by
    funext j
    simp only [ρ3, setR]
    by_cases jT : j = rGT
    · rw [jT]; simp [zT]
    · by_cases jB : j = rGB
      · rw [jB]; simp [zB]
      · by_cases jA : j = rGA
        · rw [jA]; simp [zA]
        · simp [jT, jB, jA]
  rw [fin] at c3
  rw [e3A] at c1
  have ec2 : setR ρ3 rGA 0 rGB = vB := by simp (config := {decide := true}) [ρ3, setR]
  have ec3 : setR (setR ρ3 rGA 0) rGB 0 rGT = vT := by simp (config := {decide := true}) [ρ3, setR]
  rw [ec2] at c2; rw [ec3] at c3
  refine ((h1.seq (h2.seq (h3.seq (hif.seq (c1.seq (c2.seq c3)))))).mono ?_).out (by simp [W, g, vA, vB, vT])
  simp only [gcost, C2, C3, Cem]
  have hf : cb B f1.cc f1.dd + cb B f2.cc f2.dd + cb B f3.cc f3.dd + 3 * cb B 104 1 ≤ cb B 800 1 := by
    simp [cb, f1, f2, f3, Ex.cc, Ex.dd]; omega
  have hl : 6 * B + 6 ≤ cb B 12 1 := cb_lin (B := B) 6 6 (Nat.le_refl B)
  have hl2 : 6 * vA + 2 + (6 * vB + 2 + (6 * vT + 2)) ≤ cb B 24 1 := by
    simp only [cb, Nat.pow_one]; omega
  have hsum : cb B 800 1 + cb B 12 1 + cb B 12 1 + cb B 12 1 + 4 + cb B 24 1 ≤ cb B 1000 1 := by
    simp only [cb, Nat.pow_one]; omega
  omega

end Macros

end RM
end PvsBQP
