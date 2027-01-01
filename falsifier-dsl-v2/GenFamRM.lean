import Stage4RMEmit
import RMExpr
import MatchgateCore
import SymSubspaceCore

/-!
# Register-Machine Combinators for GenFam.eval_pUniform

Reusable sorry-free counter-machine macros over 24 registers (RM.Stmt 23)
for proving GenFam.eval_pUniform via Stage4PolySize.polyTime_of_rm.
-/

namespace PvsBQP
namespace FalsifierDSL
namespace GenFamRM

open PvsBQP.RM
open PvsBQP.Stage4.RMEmit

abbrev K : Nat := 23
abbrev Rg := Fin (K + 1)

abbrev rN   : Rg := 0   -- input n (read-only after start)
abbrev rAnc : Rg := 1   -- actualAncillas n
abbrev rM   : Rg := 2   -- m = n + actualAncillas n
abbrev rOut : Rg := 3   -- output wire index
abbrev rI   : Rg := 4   -- outer loop index
abbrev rCn  : Rg := 5   -- outer loop countdown
abbrev rJ   : Rg := 6   -- middle loop index (symAllCZ / symAllCCZ)
abbrev rCnJ : Rg := 7   -- middle loop countdown
abbrev rK   : Rg := 8   -- inner loop index (symAllCCZ)
abbrev rCnK : Rg := 9   -- inner loop countdown
abbrev rA   : Rg := 10  -- wire arg 1 (scratch)
abbrev rB   : Rg := 11  -- wire arg 2 (scratch)
abbrev rC   : Rg := 12  -- wire arg 3 (scratch)
abbrev rF1  : Rg := 13  -- comparison scratch 1
abbrev rF2  : Rg := 14  -- comparison scratch 2
abbrev rY   : Rg := 15  -- emitNat scratch y
abbrev rQ   : Rg := 16  -- emitNat scratch q
abbrev rBt  : Rg := 17  -- emitNat scratch b
abbrev rT   : Rg := 18  -- emitNat scratch t
abbrev rP1  : Rg := 19  -- arithmetic scratch 1
abbrev rP2  : Rg := 20  -- arithmetic scratch 2
abbrev rP3  : Rg := 21  -- arithmetic scratch 3
abbrev rP4  : Rg := 22  -- arithmetic scratch 4
abbrev rP5  : Rg := 23  -- arithmetic scratch 5

/-! ## 1. PolyBounded Closure & Encoding Helpers -/

theorem poly_le {f g : Nat → Nat} (h : ∀ n, f n ≤ g n) (hg : PolyBounded g) : PolyBounded f := by
  rcases hg with ⟨c, k, hle⟩
  exact ⟨c, k, fun n => Nat.le_trans (h n) (hle n)⟩

theorem poly_const (c : Nat) : PolyBounded (fun _ => c) :=
  ⟨c, 0, fun _ => by simp⟩

theorem poly_id : PolyBounded (fun n => n) :=
  ⟨1, 1, fun n => by simp⟩

theorem poly_add {f g : Nat → Nat} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n + g n) := by
  rcases hf with ⟨c1, k1, h1⟩
  rcases hg with ⟨c2, k2, h2⟩
  refine ⟨c1 + c2, max k1 k2, fun n => ?_⟩
  have p1 : (n + 1) ^ k1 ≤ (n + 1) ^ max k1 k2 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have p2 : (n + 1) ^ k2 ≤ (n + 1) ^ max k1 k2 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  have m1 : f n ≤ c1 * (n + 1) ^ max k1 k2 := Nat.le_trans (h1 n) (Nat.mul_le_mul_left c1 p1)
  have m2 : g n ≤ c2 * (n + 1) ^ max k1 k2 := Nat.le_trans (h2 n) (Nat.mul_le_mul_left c2 p2)
  rw [Nat.add_mul]
  exact Nat.add_le_add m1 m2

theorem poly_mul {f g : Nat → Nat} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n * g n) := by
  rcases hf with ⟨c1, k1, h1⟩
  rcases hg with ⟨c2, k2, h2⟩
  refine ⟨c1 * c2, k1 + k2, fun n => ?_⟩
  calc f n * g n
      ≤ (c1 * (n + 1) ^ k1) * (c2 * (n + 1) ^ k2) := Nat.mul_le_mul (h1 n) (h2 n)
    _ = (c1 * c2) * ((n + 1) ^ k1 * (n + 1) ^ k2) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc ((n + 1) ^ k1), Nat.mul_comm ((n + 1) ^ k1) c2,
            Nat.mul_assoc c2, ← Nat.mul_assoc]
    _ = (c1 * c2) * (n + 1) ^ (k1 + k2) := by rw [Nat.pow_add]

theorem poly_pow_succ (d : Nat) : PolyBounded (fun n => (n + 1) ^ d) :=
  ⟨1, d, fun n => by simp⟩

theorem poly_max {f g : Nat → Nat} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => max (f n) (g n)) :=
  poly_le (fun n => Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩) (poly_add hf hg)

theorem encodeQuantumGates_append {m : Nat} (a b : List (QGate m)) :
    encodeQuantumGates (a ++ b) = encodeQuantumGates a ++ encodeQuantumGates b := by
  induction a with
  | nil => rfl
  | cons g gs ih => simp [encodeQuantumGates, ih, List.append_assoc]

theorem encodeQuantumGates_flatMap {α : Type} {m : Nat} (xs : List α) (f : α → List (QGate m)) :
    encodeQuantumGates (xs.flatMap f) = xs.flatMap (fun x => encodeQuantumGates (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, encodeQuantumGates_append, ih]

/-! ## 2. Arithmetic & Comparison RM Macros -/

/-- Multiply acc by base in-place (acc := acc * base), preserving base.
    Requires t1 = t2 = 0 and restores t1 = t2 = 0. -/
def mulBy (acc base t1 t2 : Rg) : Stmt K :=
  .seq (move acc t1) (.whileNZ t1 (.seq (.dec t1) (copy base acc t2)))

theorem mulBy_spec (acc base t1 t2 : Rg)
    (hab : acc ≠ base) (ha1 : acc ≠ t1) (ha2 : acc ≠ t2)
    (hb1 : base ≠ t1) (hb2 : base ≠ t2) (h12 : t1 ≠ t2)
    (ρ : Regs K) (ht1 : ρ t1 = 0) (ht2 : ρ t2 = 0) :
    Runs [] (mulBy acc base t1 t2) ρ 0 (setR ρ acc (ρ acc * ρ base)) 0
      (7 * ρ acc + 2 + (ρ acc * (15 * ρ base + 10) + 2)) [] := by
  have hm := move_spec (w := []) acc t1 ha1 ρ 0
  set ρ1 := setR (setR ρ acc 0) t1 (ρ t1 + ρ acc)
  have hstep : ∀ i < ρ acc, ∀ ρ' p',
      (ρ' = setR (setR ρ acc (i * ρ base)) t1 (ρ acc - i) ∧ p' = 0) →
      ∃ ρ'' p'', (ρ'' = setR (setR ρ acc ((i + 1) * ρ base)) t1 (ρ acc - (i + 1)) ∧ p'' = 0) ∧
        Runs [] (.seq (.dec t1) (copy base acc t2)) ρ' p' ρ'' p'' (15 * ρ base + 6) [] := by
    intro i hi ρ' p' ⟨h1, h2⟩
    subst h2; rw [h1]
    have hd := Runs.dec (w := []) t1 (setR (setR ρ acc (i * ρ base)) t1 (ρ acc - i)) 0
    set ρd := setR (setR (setR ρ acc (i * ρ base)) t1 (ρ acc - i)) t1
      (setR (setR ρ acc (i * ρ base)) t1 (ρ acc - i) t1 - 1)
    have hρd_t2 : ρd t2 = 0 := by
      simp [ρd, setR_other _ _ h12.symm, setR_other _ _ ha2.symm, ht2]
    have hρd_base : ρd base = ρ base := by
      simp [ρd, setR_other _ _ hb1, setR_other _ _ hab.symm]
    have hc := copy_spec (w := []) base acc t2 hab.symm hb2 ha2 ρd 0 hρd_t2
    rw [hρd_base] at hc
    refine ⟨_, _, ⟨?_, rfl⟩, ((hd.seq hc).mono (by omega)).out (by simp)⟩
    funext r
    by_cases hr1 : r = t1
    · subst hr1; simp [ρd, setR_other _ _ ha1.symm, setR_same]; omega
    · by_cases hra : r = acc
      · subst hra
        simp only [ρd, setR_same, setR_other _ _ ha1, setR_other _ _ hr1, Nat.succ_mul]
      · simp [ρd, setR_other _ _ hra, setR_other _ _ hr1]
  have hinit : ρ1 = setR (setR ρ acc (0 * ρ base)) t1 (ρ acc - 0) := by
    funext r
    by_cases hr1 : r = t1
    · subst hr1; simp [ρ1, setR_same, ht1]
    · by_cases hra : r = acc
      · subst hra; simp [ρ1, setR_other _ _ hr1, setR_same]
      · simp [ρ1, setR_other _ _ hr1, setR_other _ _ hra]
  obtain ⟨ρ2, p2, ⟨h2a, h2b⟩, hl⟩ := Runs.loop (w := []) t1 _ (15 * ρ base + 6) (ρ acc)
    (fun i ρ' p' => ρ' = setR (setR ρ acc (i * ρ base)) t1 (ρ acc - i) ∧ p' = 0)
    (fun _ => [])
    (fun i hi ρ' p' h => by rw [h.1, setR_same]; omega)
    (fun ρ' p' h => by rw [h.1, setR_same, Nat.sub_self])
    hstep ρ1 0 ⟨hinit, rfl⟩
  subst h2b
  have hρ2 : ρ2 = setR ρ acc (ρ acc * ρ base) := by
    rw [h2a, Nat.sub_self]
    funext r
    by_cases hr1 : r = t1
    · subst hr1; simp [setR_same, setR_other _ _ ha1.symm, ht1]
    · simp [setR_other _ _ hr1]
  rw [hρ2] at hl
  simp only [flatMap_nil_fun] at hl
  exact ((hm.seq hl).mono (by rw [show 15 * ρ base + 6 + 4 = 15 * ρ base + 10 by omega]; omega)).out (by simp)

/-- Saturating subtraction dst := rB - rA, preserving rA and rB.
    Requires dst = t1 = t2 = 0 and restores t1 = t2 = 0. -/
def subTo (rB rA dst t1 t2 : Rg) : Stmt K :=
  .seq (copy rB dst t1) (.seq (copy rA t1 t2) (.whileNZ t1 (.seq (.dec t1) (.dec dst))))

theorem subTo_spec (rB rA dst t1 t2 : Rg)
    (hBd : rB ≠ dst) (hB1 : rB ≠ t1) (hAd : rA ≠ dst) (hA1 : rA ≠ t1) (hA2 : rA ≠ t2)
    (hd1 : dst ≠ t1) (hd2 : dst ≠ t2) (h12 : t1 ≠ t2)
    (ρ : Regs K) (hd : ρ dst = 0) (ht1 : ρ t1 = 0) (ht2 : ρ t2 = 0) :
    Runs [] (subTo rB rA dst t1 t2) ρ 0 (setR ρ dst (ρ rB - ρ rA)) 0
      ((15 * ρ rB + 4) + (15 * ρ rA + 4) + (ρ rA * 8 + 2)) [] := by
  have hc1 := copy_spec (w := []) rB dst t1 hBd hB1 hd1 ρ 0 ht1
  set ρ1 := setR ρ dst (ρ dst + ρ rB)
  have hρ1_t2 : ρ1 t2 = 0 := by simp [ρ1, setR_other _ _ hd2.symm, ht2]
  have hρ1_A : ρ1 rA = ρ rA := by simp [ρ1, setR_other _ _ hAd]
  have hc2 := copy_spec (w := []) rA t1 t2 hA1 hA2 h12 ρ1 0 hρ1_t2
  rw [hρ1_A] at hc2
  set ρ2 := setR ρ1 t1 (ρ1 t1 + ρ rA)
  have hρ2_eq : ρ2 = setR (setR ρ dst (ρ rB - 0)) t1 (ρ rA - 0) := by
    funext r
    by_cases hr1 : r = t1
    · subst hr1; simp [ρ2, ρ1, setR_same, setR_other _ _ hd1.symm, ht1]
    · by_cases hrd : r = dst
      · subst hrd; simp [ρ2, ρ1, setR_other _ _ hr1, setR_same, hd]
      · simp [ρ2, ρ1, setR_other _ _ hr1, setR_other _ _ hrd]
  have hstep : ∀ i < ρ rA, ∀ ρ' p',
      (ρ' = setR (setR ρ dst (ρ rB - i)) t1 (ρ rA - i) ∧ p' = 0) →
      ∃ ρ'' p'', (ρ'' = setR (setR ρ dst (ρ rB - (i + 1))) t1 (ρ rA - (i + 1)) ∧ p'' = 0) ∧
        Runs [] (.seq (.dec t1) (.dec dst)) ρ' p' ρ'' p'' 4 [] := by
    intro i hi ρ' p' ⟨h1, h2⟩
    subst h2; rw [h1]
    have s1 := Runs.dec (w := []) t1 (setR (setR ρ dst (ρ rB - i)) t1 (ρ rA - i)) 0
    set ρ1 := setR (setR (setR ρ dst (ρ rB - i)) t1 (ρ rA - i)) t1 (setR (setR ρ dst (ρ rB - i)) t1 (ρ rA - i) t1 - 1)
    have s2 := Runs.dec (w := []) dst ρ1 0
    refine ⟨_, _, ⟨?_, rfl⟩, ((s1.seq s2).mono (by omega)).out (by simp)⟩
    funext r
    by_cases hr1 : r = t1
    · subst hr1; simp [ρ1, setR_other _ _ hd1.symm, setR_same]; omega
    · by_cases hrd : r = dst
      · subst hrd; simp [ρ1, setR_same, setR_other _ _ hd1]; omega
      · simp [ρ1, setR_other _ _ hrd, setR_other _ _ hr1]
  obtain ⟨ρ3, p3, ⟨h3a, h3b⟩, hl⟩ := Runs.loop (w := []) t1 _ 4 (ρ rA)
    (fun i ρ' p' => ρ' = setR (setR ρ dst (ρ rB - i)) t1 (ρ rA - i) ∧ p' = 0)
    (fun _ => [])
    (fun i hi ρ' p' h => by rw [h.1, setR_same]; omega)
    (fun ρ' p' h => by rw [h.1, setR_same, Nat.sub_self])
    hstep ρ2 0 ⟨hρ2_eq, rfl⟩
  subst h3b
  have hρ3 : ρ3 = setR ρ dst (ρ rB - ρ rA) := by
    rw [h3a, Nat.sub_self]
    funext r
    by_cases hr1 : r = t1
    · subst hr1; simp [setR_same, setR_other _ _ hd1.symm, ht1]
    · simp [setR_other _ _ hr1]
  rw [hρ3] at hl
  simp only [flatMap_nil_fun] at hl
  exact ((hc1.seq (hc2.seq hl)).mono (by omega)).out (by simp)

/-- Conditional branch on rA < rB, preserving rA, rB and restoring scratch t1, t2, t3 = 0
    before executing sThen or sElse. -/
def ifLt (rA rB t1 t2 t3 : Rg) (sThen sElse : Stmt K) : Stmt K :=
  .seq (subTo rB rA t1 t2 t3) (.ifZ t1 sElse (.seq (clear t1) sThen))

theorem ifLt_spec (rA rB t1 t2 t3 : Rg) (sThen sElse : Stmt K)
    (hB1 : rB ≠ t1) (hB2 : rB ≠ t2) (hA1 : rA ≠ t1) (hA2 : rA ≠ t2) (hA3 : rA ≠ t3)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (ρ ρT ρE : Regs K) (CT CE : Nat) (oT oE : List OutSym)
    (ht1 : ρ t1 = 0) (ht2 : ρ t2 = 0) (ht3 : ρ t3 = 0)
    (hT : ρ rA < ρ rB → Runs [] sThen ρ 0 ρT 0 CT oT)
    (hE : ¬ (ρ rA < ρ rB) → Runs [] sElse ρ 0 ρE 0 CE oE) :
    Runs [] (ifLt rA rB t1 t2 t3 sThen sElse) ρ 0
      (if ρ rA < ρ rB then ρT else ρE) 0
      (21 * ρ rB + 23 * ρ rA + 16 + max CT CE)
      (if ρ rA < ρ rB then oT else oE) := by
  have hsub := subTo_spec rB rA t1 t2 t3 hB1 hB2 hA1 hA2 hA3 h12 h13 h23 ρ ht1 ht2 ht3
  set ρ1 := setR ρ t1 (ρ rB - ρ rA)
  have hclr_eq : setR ρ1 t1 0 = ρ := by
    funext r
    by_cases hr : r = t1
    · subst hr; simp [ρ1, setR_same, ht1]
    · simp [ρ1, setR_other _ _ hr]
  by_cases hlt : ρ rA < ρ rB
  · simp only [hlt, ↓reduceIte]
    have hnz : ρ1 t1 ≠ 0 := by simp [ρ1, setR_same]; omega
    have hc := clear_spec (w := []) t1 ρ1 0
    rw [hclr_eq] at hc
    have hbr := Runs.ifZF (w := []) (a := sElse) hnz (hc.seq (hT hlt))
    have h1val : ρ1 t1 ≤ ρ rB := by simp [ρ1, setR_same]
    exact ((hsub.seq hbr).mono (by omega)).out (by simp)
  · simp only [hlt, ↓reduceIte]
    have hz : ρ1 t1 = 0 := by simp [ρ1, setR_same]; omega
    have hρ1_eq : ρ1 = ρ := by
      funext r
      by_cases hr : r = t1
      · subst hr; rw [hz, ht1]
      · simp [ρ1, setR_other _ _ hr]
    have hbr := Runs.ifZT (w := []) (b := .seq (clear t1) sThen) hz (hρ1_eq ▸ hE hlt)
    exact ((hsub.seq hbr).mono (by omega)).out (by simp)

/-- Conditional branch on rA ≠ rB. -/
def ifNe (rA rB t1 t2 t3 : Rg) (sThen sElse : Stmt K) : Stmt K :=
  ifLt rA rB t1 t2 t3 sThen (ifLt rB rA t1 t2 t3 sThen sElse)

theorem ifNe_spec (rA rB t1 t2 t3 : Rg) (sThen sElse : Stmt K)
    (hA1 : rA ≠ t1) (hA2 : rA ≠ t2) (hA3 : rA ≠ t3)
    (hB1 : rB ≠ t1) (hB2 : rB ≠ t2) (hB3 : rB ≠ t3)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (ρ ρT ρE : Regs K) (CT CE : Nat) (oT oE : List OutSym)
    (ht1 : ρ t1 = 0) (ht2 : ρ t2 = 0) (ht3 : ρ t3 = 0)
    (hT : ρ rA ≠ ρ rB → Runs [] sThen ρ 0 ρT 0 CT oT)
    (hE : ρ rA = ρ rB → Runs [] sElse ρ 0 ρE 0 CE oE) :
    Runs [] (ifNe rA rB t1 t2 t3 sThen sElse) ρ 0
      (if ρ rA ≠ ρ rB then ρT else ρE) 0
      (44 * ρ rB + 44 * ρ rA + 32 + max CT CE)
      (if ρ rA ≠ ρ rB then oT else oE) := by
  have h1 := ifLt_spec rA rB t1 t2 t3 sThen (ifLt rB rA t1 t2 t3 sThen sElse)
    hB1 hB2 hA1 hA2 hA3 h12 h13 h23
    ρ ρT (if ρ rB < ρ rA then ρT else ρE) CT (21 * ρ rA + 23 * ρ rB + 16 + max CT CE)
    oT (if ρ rB < ρ rA then oT else oE) ht1 ht2 ht3
    (fun h => hT (by omega))
    (fun hnotlt =>
      ifLt_spec rB rA t1 t2 t3 sThen sElse hA1 hA2 hB1 hB2 hB3 h12 h13 h23
        ρ ρT ρE CT CE oT oE ht1 ht2 ht3 (fun h => hT (by omega)) (fun h => hE (by omega)))
  unfold ifNe
  have hC : 21 * ρ rB + 23 * ρ rA + 16 + max CT (21 * ρ rA + 23 * ρ rB + 16 + max CT CE) ≤
      44 * ρ rB + 44 * ρ rA + 32 + max CT CE := by omega
  by_cases hlt1 : ρ rA < ρ rB
  · have hne : ρ rA ≠ ρ rB := by omega
    rw [if_pos hlt1, if_pos hlt1] at h1
    rw [if_pos hne, if_pos hne]
    exact h1.mono hC
  · by_cases hlt2 : ρ rB < ρ rA
    · have hne : ρ rA ≠ ρ rB := by omega
      rw [if_neg hlt1, if_neg hlt1, if_pos hlt2, if_pos hlt2] at h1
      rw [if_pos hne, if_pos hne]
      exact h1.mono hC
    · have hne : ¬ (ρ rA ≠ ρ rB) := by omega
      rw [if_neg hlt1, if_neg hlt1, if_neg hlt2, if_neg hlt2] at h1
      rw [if_neg hne, if_neg hne]
      exact h1.mono hC

/-! ## 3. Polynomial Evaluation RM Macro -/

def evalPow (deg : Nat) (dst base t1 t2 : Rg) : Stmt K :=
  match deg with
  | 0 => .skip
  | d + 1 => .seq (evalPow d dst base t1 t2) (mulBy dst base t1 t2)

theorem evalPow_spec (deg : Nat) (dst base t1 t2 : Rg)
    (hdb : dst ≠ base) (hd1 : dst ≠ t1) (hd2 : dst ≠ t2)
    (hb1 : base ≠ t1) (hb2 : base ≠ t2) (h12 : t1 ≠ t2) :
    ∃ cost : Nat → Nat, PolyBounded cost ∧
      ∀ (n : Nat) (ρ : Regs K), ρ dst = 1 → ρ base = n + 1 → ρ t1 = 0 → ρ t2 = 0 →
        Runs [] (evalPow deg dst base t1 t2) ρ 0
          (setR ρ dst ((n + 1) ^ deg)) 0 (cost n) [] := by
  induction deg with
  | zero =>
    refine ⟨fun _ => 0, poly_const 0, fun n ρ hdst _ _ _ => ?_⟩
    have hset : setR ρ dst 1 = ρ := by rw [← hdst, setR_self]
    rw [Nat.pow_zero, hset]
    exact Runs.skip ρ 0
  | succ d ih =>
    rcases ih with ⟨C, hCP, hRun⟩
    let stepCost := fun n => 7 * (n + 1) ^ d + 2 + ((n + 1) ^ d * (15 * (n + 1) + 10) + 2)
    have hStepP : PolyBounded stepCost := by
      refine poly_add (poly_add (poly_mul (poly_const 7) (poly_pow_succ d)) (poly_const 2))
        (poly_add (poly_mul (poly_pow_succ d)
          (poly_add (poly_mul (poly_const 15) ((poly_add poly_id (poly_const 1)))) (poly_const 10))) (poly_const 2))
    refine ⟨fun n => C n + stepCost n, poly_add hCP hStepP, fun n ρ hdst hbase ht1 ht2 => ?_⟩
    have h1 := hRun n ρ hdst hbase ht1 ht2
    set ρ1 := setR ρ dst ((n + 1) ^ d)
    have hρ1_t1 : ρ1 t1 = 0 := by simp [ρ1, setR_other _ _ hd1.symm, ht1]
    have hρ1_t2 : ρ1 t2 = 0 := by simp [ρ1, setR_other _ _ hd2.symm, ht2]
    have hρ1_base : ρ1 base = n + 1 := by simp [ρ1, setR_other _ _ hdb.symm, hbase]
    have hρ1_dst : ρ1 dst = (n + 1) ^ d := by simp [ρ1, setR_same]
    have h2 := mulBy_spec dst base t1 t2 hdb hd1 hd2 hb1 hb2 h12 ρ1 hρ1_t1 hρ1_t2
    rw [hρ1_dst, hρ1_base] at h2
    have hfin : setR ρ1 dst ((n + 1) ^ d * (n + 1)) = setR ρ dst ((n + 1) ^ (d + 1)) := by
      simp [ρ1, setR_setR, Nat.pow_succ]
    rw [hfin] at h2
    exact (h1.seq h2).out (by simp)

/-- Evaluate coeff * (ρ rSrc + 1) ^ deg + minConst into dst (which starts at 0).
    Preserves rSrc and restores base, t1, t2 = 0. -/
def evalPolyRaw (coeff deg minConst : Nat) (rSrc dst base t1 t2 : Rg) : Stmt K :=
  .seq (incs dst 1)
  (.seq (copy rSrc base t1)
  (.seq (.inc base)
  (.seq (evalPow deg dst base t1 t2)
  (.seq (clear base)
  (.seq (incs base coeff)
  (.seq (mulBy dst base t1 t2)
  (.seq (clear base)
        (incs dst minConst))))))))

theorem evalPolyRaw_spec (coeff deg minConst : Nat) (rSrc dst base t1 t2 : Rg)
    (hsd : rSrc ≠ dst) (hsb : rSrc ≠ base) (hs1 : rSrc ≠ t1)
    (hdb : dst ≠ base) (hd1 : dst ≠ t1) (hd2 : dst ≠ t2)
    (hb1 : base ≠ t1) (hb2 : base ≠ t2) (h12 : t1 ≠ t2) :
    ∃ cost : Nat → Nat, PolyBounded cost ∧
      ∀ (ρ : Regs K), ρ dst = 0 → ρ base = 0 → ρ t1 = 0 → ρ t2 = 0 →
        Runs [] (evalPolyRaw coeff deg minConst rSrc dst base t1 t2) ρ 0
          (setR ρ dst (coeff * (ρ rSrc + 1) ^ deg + minConst)) 0 (cost (ρ rSrc)) [] := by
  rcases evalPow_spec deg dst base t1 t2 hdb hd1 hd2 hb1 hb2 h12 with ⟨Cpow, hCpowP, hPow⟩
  let cost := fun n =>
    1 + (15 * n + 4) + 1 + Cpow n + (6 * (n + 1) + 2) + coeff +
    (7 * (n + 1) ^ deg + 2 + ((n + 1) ^ deg * (15 * coeff + 10) + 2)) +
    (6 * coeff + 2) + minConst
  have hCostP : PolyBounded cost := by
    have p1 : PolyBounded (fun n => 1 + (15 * n + 4) + 1) :=
      poly_add (poly_add (poly_const 1) (poly_add (poly_mul (poly_const 15) poly_id) (poly_const 4))) (poly_const 1)
    have p2 : PolyBounded (fun n => 6 * (n + 1) + 2) :=
      poly_add (poly_mul (poly_const 6) ((poly_add poly_id (poly_const 1)))) (poly_const 2)
    have p3 : PolyBounded (fun n => 7 * (n + 1) ^ deg + 2 + ((n + 1) ^ deg * (15 * coeff + 10) + 2)) :=
      poly_add (poly_add (poly_mul (poly_const 7) (poly_pow_succ deg)) (poly_const 2))
        (poly_add (poly_mul (poly_pow_succ deg) (poly_const (15 * coeff + 10))) (poly_const 2))
    exact poly_add (poly_add (poly_add (poly_add (poly_add (poly_add p1 hCpowP) p2) (poly_const coeff)) p3)
      (poly_const (6 * coeff + 2))) (poly_const minConst)
  refine ⟨cost, hCostP, fun ρ hd hb ht1 ht2 => ?_⟩
  set n := ρ rSrc
  have s1 := incs_spec (w := []) dst 1 ρ 0
  set ρ1 := setR ρ dst (ρ dst + 1)
  have hρ1_t1 : ρ1 t1 = 0 := by simp [ρ1, setR_other _ _ hd1.symm, ht1]
  have hρ1_src : ρ1 rSrc = n := by simp [ρ1, setR_other _ _ hsd, n]
  have s2 := copy_spec (w := []) rSrc base t1 hsb hs1 hb1 ρ1 0 hρ1_t1
  rw [hρ1_src] at s2
  set ρ2 := setR ρ1 base (ρ1 base + n)
  have s3 := Runs.inc (w := []) base ρ2 0
  set ρ3 := setR ρ2 base (ρ2 base + 1)
  have hρ3_dst : ρ3 dst = 1 := by simp [ρ3, ρ2, ρ1, setR_other _ _ hdb, setR_same, hd]
  have hρ3_base : ρ3 base = n + 1 := by simp [ρ3, ρ2, ρ1, setR_same, setR_other _ _ hdb.symm, hb]
  have hρ3_t1 : ρ3 t1 = 0 := by simp [ρ3, ρ2, ρ1, setR_other _ _ hb1.symm, setR_other _ _ hd1.symm, ht1]
  have hρ3_t2 : ρ3 t2 = 0 := by simp [ρ3, ρ2, ρ1, setR_other _ _ hb2.symm, setR_other _ _ hd2.symm, ht2]
  have s4 := hPow n ρ3 hρ3_dst hρ3_base hρ3_t1 hρ3_t2
  set ρ4 := setR ρ3 dst ((n + 1) ^ deg)
  have hρ4_base : ρ4 base = n + 1 := by simp [ρ4, setR_other _ _ hdb.symm, hρ3_base]
  have s5 := clear_spec (w := []) base ρ4 0
  rw [hρ4_base] at s5
  set ρ5 := setR ρ4 base 0
  have s6 := incs_spec (w := []) base coeff ρ5 0
  set ρ6 := setR ρ5 base (ρ5 base + coeff)
  have hρ6_dst : ρ6 dst = (n + 1) ^ deg := by simp [ρ6, ρ5, ρ4, setR_other _ _ hdb, setR_same]
  have hρ6_base : ρ6 base = coeff := by simp [ρ6, ρ5, setR_same]
  have hρ6_t1 : ρ6 t1 = 0 := by simp [ρ6, ρ5, ρ4, setR_other _ _ hb1.symm, setR_other _ _ hd1.symm, hρ3_t1]
  have hρ6_t2 : ρ6 t2 = 0 := by simp [ρ6, ρ5, ρ4, setR_other _ _ hb2.symm, setR_other _ _ hd2.symm, hρ3_t2]
  have s7 := mulBy_spec dst base t1 t2 hdb hd1 hd2 hb1 hb2 h12 ρ6 hρ6_t1 hρ6_t2
  rw [hρ6_dst, hρ6_base] at s7
  set ρ7 := setR ρ6 dst ((n + 1) ^ deg * coeff)
  have hρ7_base : ρ7 base = coeff := by simp [ρ7, setR_other _ _ hdb.symm, hρ6_base]
  have s8 := clear_spec (w := []) base ρ7 0
  rw [hρ7_base] at s8
  set ρ8 := setR ρ7 base 0
  have s9 := incs_spec (w := []) dst minConst ρ8 0
  have hfin : setR ρ8 dst (ρ8 dst + minConst) = setR ρ dst (coeff * (n + 1) ^ deg + minConst) := by
    funext r
    by_cases hrd : r = dst
    · subst hrd
      simp [ρ8, ρ7, setR_same, setR_other _ _ hdb, Nat.mul_comm]
    · by_cases hrb : r = base
      · subst hrb
        simp [ρ8, setR_other _ _ hdb.symm, setR_same, hb]
      · simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ hrd, setR_other _ _ hrb]
  rw [hfin] at s9
  have hall := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq s9)))))))
  exact (hall.mono (by simp only [cost]; omega)).out (by simp)

/-! ## 4. Shifted Counted Loop (for symAllCZ / symAllCCZ) -/

/-- Like RM.forN, but starts index I at start and counts Cn down from cnt. -/
theorem forFrom_spec (I Cn : Rg) (hIC : I ≠ Cn) (body : Stmt K) (C start cnt : Nat) (σ : Regs K)
    (O : Nat → List OutSym)
    (hb : ∀ k < cnt,
      Runs [] body (setR (setR σ I (start + k)) Cn (cnt - k)) 0
        (setR (setR σ I (start + k)) Cn (cnt - k)) 0 C (O (start + k))) :
    Runs [] (forN I Cn body) (setR (setR σ I start) Cn cnt) 0
      (setR (setR σ I (start + cnt)) Cn 0) 0
      (cnt * (C + 7) + 2) ((List.range cnt).flatMap (fun k => O (start + k))) := by
  have hCI : Cn ≠ I := hIC.symm
  have step : ∀ k < cnt, ∀ ρ p',
      (ρ = setR (setR σ I (start + k)) Cn (cnt - k) ∧ p' = 0) →
      ∃ ρ'' p'', (ρ'' = setR (setR σ I (start + (k + 1))) Cn (cnt - (k + 1)) ∧ p'' = 0) ∧
        Runs [] (.seq body (.seq (.inc I) (.dec Cn))) ρ p' ρ'' p'' (C + 3) (O (start + k)) := by
    intro k hk ρ p' ⟨h1, h2⟩
    rw [h1, h2]
    have h := (hb k hk).seq ((Runs.inc (w := []) I _ 0).seq (Runs.dec (w := []) Cn _ 0))
    refine ⟨_, _, ⟨?_, rfl⟩, (h.mono (by omega)).out (by simp)⟩
    rw [setR_other _ _ hIC, setR_same, setR_comm _ hCI, setR_setR, setR_same, setR_setR]
    rw [Nat.sub_sub, Nat.add_assoc]
  obtain ⟨ρ', p', ⟨h1, h2⟩, hr⟩ := Runs.loop (w := []) Cn _ (C + 3) cnt
    (fun k ρ p' => ρ = setR (setR σ I (start + k)) Cn (cnt - k) ∧ p' = 0)
    (fun k => O (start + k))
    (fun k hk ρ p' h => by rw [h.1, setR_same]; omega)
    (fun ρ p' h => by rw [h.1, setR_same, Nat.sub_self]) step
    (setR (setR σ I start) Cn cnt) 0 ⟨by simp, rfl⟩
  rw [h1, h2, Nat.sub_self] at hr
  exact hr


/-! ## 5. Scratch Invariant & Checked Quantum Gate Emitters -/

def CleanScratch (ρ : Regs K) : Prop :=
  ρ rJ = 0 ∧ ρ rCnJ = 0 ∧ ρ rK = 0 ∧ ρ rCnK = 0 ∧
  ρ rA = 0 ∧ ρ rB = 0 ∧ ρ rC = 0 ∧
  ρ rF1 = 0 ∧ ρ rF2 = 0 ∧
  ρ rY = 0 ∧ ρ rQ = 0 ∧ ρ rBt = 0 ∧ ρ rT = 0 ∧
  ρ rP1 = 0 ∧ ρ rP2 = 0 ∧ ρ rP3 = 0 ∧ ρ rP4 = 0 ∧ ρ rP5 = 0

def LoopReady (ρ : Regs K) : Prop :=
  ρ rI = 0 ∧ ρ rCn = 0 ∧ CleanScratch ρ

def emitXChecked : Stmt K :=
  ifLt rA rM rF1 rF2 rP1 (emitQX rA rY rQ rBt rT) .skip

def emitHChecked : Stmt K :=
  ifLt rA rM rF1 rF2 rP1 (emitQH rA rY rQ rBt rT) .skip

def emitCNOTChecked : Stmt K :=
  ifLt rA rM rF1 rF2 rP1
    (ifLt rB rM rF1 rF2 rP1
      (ifNe rA rB rF1 rF2 rP1 (emitQCNOT rA rB rY rQ rBt rT) .skip)
      .skip)
    .skip

def emitToffoliChecked : Stmt K :=
  ifLt rA rM rF1 rF2 rP1
    (ifLt rB rM rF1 rF2 rP1
      (ifLt rC rM rF1 rF2 rP1
        (ifNe rA rC rF1 rF2 rP1
          (ifNe rB rC rF1 rF2 rP1 (emitQToffoli rA rB rC rY rQ rBt rT) .skip)
          .skip)
        .skip)
      .skip)
    .skip

theorem emitXChecked_spec (ρ : Regs K)
    (hf1 : ρ rF1 = 0) (hf2 : ρ rF2 = 0) (hp1 : ρ rP1 = 0)
    (hy : ρ rY = 0) (hq : ρ rQ = 0) (hb : ρ rBt = 0) (ht : ρ rT = 0) :
    Runs [] emitXChecked ρ 0 ρ 0 (21 * ρ rM + 119 * ρ rA + 26)
      (if h : ρ rA < ρ rM then encodeQuantumGate (.x (⟨ρ rA, h⟩ : Fin (ρ rM))) else []) := by
  have h := ifLt_spec rA rM rF1 rF2 rP1 (emitQX rA rY rQ rBt rT) .skip
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ ρ ρ (96 * ρ rA + 10) 0
    (if h : ρ rA < ρ rM then encodeQuantumGate (.x (⟨ρ rA, h⟩ : Fin (ρ rM))) else []) []
    hf1 hf2 hp1
    (fun hlt => by
      simp only [hlt, ↓reduceDIte]
      exact emitQX_spec (m := ρ rM) rA rY rQ rBt rT
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ 0 hy hq hb ht ⟨ρ rA, hlt⟩ rfl)
    (fun _ => Runs.skip ρ 0)
  by_cases hlt : ρ rA < ρ rM
  · simp only [hlt, ↓reduceIte, ↓reduceDIte] at h ⊢
    exact h.mono (by omega)
  · simp only [hlt, ↓reduceIte, ↓reduceDIte] at h ⊢
    exact h.mono (by omega)

theorem emitHChecked_spec (ρ : Regs K)
    (hf1 : ρ rF1 = 0) (hf2 : ρ rF2 = 0) (hp1 : ρ rP1 = 0)
    (hy : ρ rY = 0) (hq : ρ rQ = 0) (hb : ρ rBt = 0) (ht : ρ rT = 0) :
    Runs [] emitHChecked ρ 0 ρ 0 (21 * ρ rM + 119 * ρ rA + 26)
      (if h : ρ rA < ρ rM then encodeQuantumGate (.h (⟨ρ rA, h⟩ : Fin (ρ rM))) else []) := by
  have h := ifLt_spec rA rM rF1 rF2 rP1 (emitQH rA rY rQ rBt rT) .skip
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ ρ ρ (96 * ρ rA + 10) 0
    (if h : ρ rA < ρ rM then encodeQuantumGate (.h (⟨ρ rA, h⟩ : Fin (ρ rM))) else []) []
    hf1 hf2 hp1
    (fun hlt => by
      simp only [hlt, ↓reduceDIte]
      exact emitQH_spec (m := ρ rM) rA rY rQ rBt rT
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ 0 hy hq hb ht ⟨ρ rA, hlt⟩ rfl)
    (fun _ => Runs.skip ρ 0)
  by_cases hlt : ρ rA < ρ rM
  · simp only [hlt, ↓reduceIte, ↓reduceDIte] at h ⊢
    exact h.mono (by omega)
  · simp only [hlt, ↓reduceIte, ↓reduceDIte] at h ⊢
    exact h.mono (by omega)

theorem emitCNOTChecked_spec (ρ : Regs K)
    (hf1 : ρ rF1 = 0) (hf2 : ρ rF2 = 0) (hp1 : ρ rP1 = 0)
    (hy : ρ rY = 0) (hq : ρ rQ = 0) (hb : ρ rBt = 0) (ht : ρ rT = 0) :
    Runs [] emitCNOTChecked ρ 0 ρ 0 (42 * ρ rM + 163 * ρ rA + 163 * ρ rB + 83)
      (if ha : ρ rA < ρ rM then
        if hb' : ρ rB < ρ rM then
          if hne : (⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rB, hb'⟩ then
            encodeQuantumGate (.cnot ⟨ρ rA, ha⟩ ⟨ρ rB, hb'⟩ hne)
          else []
        else []
       else []) := by
  unfold emitCNOTChecked
  have h1 := ifLt_spec rA rM rF1 rF2 rP1
    (ifLt rB rM rF1 rF2 rP1 (ifNe rA rB rF1 rF2 rP1 (emitQCNOT rA rB rY rQ rBt rT) .skip) .skip) .skip
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ ρ ρ
    (21 * ρ rM + 23 * ρ rB + 16 + (44 * ρ rB + 44 * ρ rA + 32 + (96 * ρ rA + 96 * ρ rB + 19))) 0
    (if ha : ρ rA < ρ rM then
      if hb' : ρ rB < ρ rM then
        if hne : (⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rB, hb'⟩ then
          encodeQuantumGate (.cnot ⟨ρ rA, ha⟩ ⟨ρ rB, hb'⟩ hne) else []
      else [] else []) []
    hf1 hf2 hp1
    (fun ha => by
      simp only [ha, ↓reduceDIte]
      have h2 := ifLt_spec rB rM rF1 rF2 rP1
        (ifNe rA rB rF1 rF2 rP1 (emitQCNOT rA rB rY rQ rBt rT) .skip) .skip
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ ρ ρ (44 * ρ rB + 44 * ρ rA + 32 + (96 * ρ rA + 96 * ρ rB + 19)) 0
        (if hb' : ρ rB < ρ rM then
          if hne : (⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rB, hb'⟩ then
            encodeQuantumGate (.cnot ⟨ρ rA, ha⟩ ⟨ρ rB, hb'⟩ hne) else [] else []) []
        hf1 hf2 hp1
        (fun hb' => by
          simp only [hb', ↓reduceDIte]
          have h3 := ifNe_spec rA rB rF1 rF2 rP1 (emitQCNOT rA rB rY rQ rBt rT) .skip
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
            ρ ρ ρ (96 * ρ rA + 96 * ρ rB + 19) 0
            (if hne : (⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rB, hb'⟩ then
              encodeQuantumGate (.cnot ⟨ρ rA, ha⟩ ⟨ρ rB, hb'⟩ hne) else []) []
            hf1 hf2 hp1
            (fun hne => by
              have hfin : (⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rB, hb'⟩ := fun e => hne (congrArg Fin.val e)
              split
              · exact emitQCNOT_spec (m := ρ rM) rA rB rY rQ rBt rT
                  (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide)
                  ρ 0 hy hq hb ht ⟨ρ rA, ha⟩ ⟨ρ rB, hb'⟩ ‹_› rfl rfl
              · exact absurd hfin ‹_›)
            (fun _ => Runs.skip ρ 0)
          by_cases hne : ρ rA = ρ rB
          · have hne' : ¬ (ρ rA ≠ ρ rB) := fun h => h hne
            have hfin : ¬ ((⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rB, hb'⟩) := fun h => h (Fin.ext hne)
            simp only [hne', hfin, ↓reduceIte, ↓reduceDIte] at h3 ⊢
            exact h3.mono (by omega)
          · have hfin : (⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rB, hb'⟩ := fun e => hne (congrArg Fin.val e)
            simp only [ite_self] at h3
            split at h3
            · split <;> try exact absurd hfin ‹_›
              refine h3.mono ?_; omega
            · exact absurd hne ‹_›)
        (fun _ => Runs.skip ρ 0)
      by_cases hb' : ρ rB < ρ rM
      · simp only [hb', ↓reduceIte, ↓reduceDIte] at h2 ⊢
        exact h2.mono (by omega)
      · simp only [hb', ↓reduceIte, ↓reduceDIte] at h2 ⊢
        exact h2.mono (by omega))
    (fun _ => Runs.skip ρ 0)
  by_cases ha : ρ rA < ρ rM
  · simp only [ha, ↓reduceIte, ↓reduceDIte] at h1 ⊢
    exact h1.mono (by omega)
  · simp only [ha, ↓reduceIte, ↓reduceDIte] at h1 ⊢
    exact h1.mono (by omega)

theorem emitToffoliChecked_spec (ρ : Regs K)
    (hf1 : ρ rF1 = 0) (hf2 : ρ rF2 = 0) (hp1 : ρ rP1 = 0)
    (hy : ρ rY = 0) (hq : ρ rQ = 0) (hb : ρ rBt = 0) (ht : ρ rT = 0) :
    Runs [] emitToffoliChecked ρ 0 ρ 0 (63 * ρ rM + 163 * ρ rA + 163 * ρ rB + 207 * ρ rC + 140)
      (if ha : ρ rA < ρ rM then
        if hb' : ρ rB < ρ rM then
          if hc : ρ rC < ρ rM then
            if h1 : (⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ then
              if h2 : (⟨ρ rB, hb'⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ then
                encodeQuantumGate (.toffoli ⟨ρ rA, ha⟩ ⟨ρ rB, hb'⟩ ⟨ρ rC, hc⟩ h1 h2)
              else []
            else []
          else []
        else []
       else []) := by
  unfold emitToffoliChecked
  have h1 := ifLt_spec rA rM rF1 rF2 rP1 _ .skip
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ ρ ρ
    (42 * ρ rM + 140 * ρ rA + 163 * ρ rB + 207 * ρ rC + 124) 0
    (if ha : ρ rA < ρ rM then if hb' : ρ rB < ρ rM then if hc : ρ rC < ρ rM then
      if h1 : (⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ then
        if h2 : (⟨ρ rB, hb'⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ then
          encodeQuantumGate (.toffoli ⟨ρ rA, ha⟩ ⟨ρ rB, hb'⟩ ⟨ρ rC, hc⟩ h1 h2)
        else [] else [] else [] else [] else []) []
    hf1 hf2 hp1
    (fun ha => by
      simp only [ha, ↓reduceDIte]
      have h2 := ifLt_spec rB rM rF1 rF2 rP1 _ .skip
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ ρ ρ (21 * ρ rM + 140 * ρ rA + 140 * ρ rB + 207 * ρ rC + 108) 0
        (if hb' : ρ rB < ρ rM then if hc : ρ rC < ρ rM then
          if h1 : (⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ then
            if h2 : (⟨ρ rB, hb'⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ then
              encodeQuantumGate (.toffoli ⟨ρ rA, ha⟩ ⟨ρ rB, hb'⟩ ⟨ρ rC, hc⟩ h1 h2)
            else [] else [] else [] else []) []
        hf1 hf2 hp1
        (fun hb' => by
          simp only [hb', ↓reduceDIte]
          have h3 := ifLt_spec rC rM rF1 rF2 rP1 _ .skip
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            ρ ρ ρ (140 * ρ rA + 140 * ρ rB + 184 * ρ rC + 92) 0
            (if hc : ρ rC < ρ rM then
              if h1 : (⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ then
                if h2 : (⟨ρ rB, hb'⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ then
                  encodeQuantumGate (.toffoli ⟨ρ rA, ha⟩ ⟨ρ rB, hb'⟩ ⟨ρ rC, hc⟩ h1 h2)
                else [] else [] else []) []
            hf1 hf2 hp1
            (fun hc => by
              simp only [hc, ↓reduceDIte]
              have h4 := ifNe_spec rA rC rF1 rF2 rP1 _ .skip
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)
                ρ ρ ρ (96 * ρ rA + 140 * ρ rB + 140 * ρ rC + 60) 0
                (if h1 : (⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ then
                  if h2 : (⟨ρ rB, hb'⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ then
                    encodeQuantumGate (.toffoli ⟨ρ rA, ha⟩ ⟨ρ rB, hb'⟩ ⟨ρ rC, hc⟩ h1 h2)
                  else [] else []) []
                hf1 hf2 hp1
                (fun hne1 => by
                  have hf1' : (⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ := fun e => hne1 (congrArg Fin.val e)
                  split <;> try exact absurd hf1' ‹_›
                  have h5 := ifNe_spec rB rC rF1 rF2 rP1 (emitQToffoli rA rB rC rY rQ rBt rT) .skip
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide)
                    ρ ρ ρ (96 * ρ rA + 96 * ρ rB + 96 * ρ rC + 28) 0
                    (if h2 : (⟨ρ rB, hb'⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ then
                      encodeQuantumGate (.toffoli ⟨ρ rA, ha⟩ ⟨ρ rB, hb'⟩ ⟨ρ rC, hc⟩ ‹_› h2) else []) []
                    hf1 hf2 hp1
                    (fun hne2 => by
                      have hf2' : (⟨ρ rB, hb'⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ := fun e => hne2 (congrArg Fin.val e)
                      split <;> try exact absurd hf2' ‹_›
                      exact emitQToffoli_spec (m := ρ rM) rA rB rC rY rQ rBt rT
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        ρ 0 hy hq hb ht ⟨ρ rA, ha⟩ ⟨ρ rB, hb'⟩ ⟨ρ rC, hc⟩ ‹_› ‹_› rfl rfl rfl)
                    (fun _ => Runs.skip ρ 0)
                  by_cases hne2 : ρ rB = ρ rC
                  · have hne2' : ¬ (ρ rB ≠ ρ rC) := fun h => h hne2
                    have hf2' : ¬ ((⟨ρ rB, hb'⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩) := fun h => h (Fin.ext hne2)
                    simp only [hne2', hf2', ↓reduceIte, ↓reduceDIte] at h5 ⊢
                    exact h5.mono (by omega)
                  · have hf2' : (⟨ρ rB, hb'⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ := fun e => hne2 (congrArg Fin.val e)
                    simp only [ite_self] at h5
                    split at h5
                    · split <;> try exact absurd hf2' ‹_›
                      refine h5.mono ?_; omega
                    · exact absurd hne2 ‹_›)
                (fun _ => Runs.skip ρ 0)
              by_cases hne1 : ρ rA = ρ rC
              · have hne1' : ¬ (ρ rA ≠ ρ rC) := fun h => h hne1
                have hf1' : ¬ ((⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩) := fun h => h (Fin.ext hne1)
                simp only [hne1', hf1', ↓reduceIte, ↓reduceDIte] at h4 ⊢
                exact h4.mono (by omega)
              · have hf1' : (⟨ρ rA, ha⟩ : Fin (ρ rM)) ≠ ⟨ρ rC, hc⟩ := fun e => hne1 (congrArg Fin.val e)
                simp only [ite_self] at h4
                split at h4
                · split <;> try exact absurd hf1' ‹_›
                  refine h4.mono ?_; omega
                · exact absurd hne1 ‹_›)
            (fun _ => Runs.skip ρ 0)
          by_cases hc : ρ rC < ρ rM
          · simp only [hc, ↓reduceIte, ↓reduceDIte] at h3 ⊢
            exact h3.mono (by omega)
          · simp only [hc, ↓reduceIte, ↓reduceDIte] at h3 ⊢
            exact h3.mono (by omega))
        (fun _ => Runs.skip ρ 0)
      by_cases hb' : ρ rB < ρ rM
      · simp only [hb', ↓reduceIte, ↓reduceDIte] at h2 ⊢
        exact h2.mono (by omega)
      · simp only [hb', ↓reduceIte, ↓reduceDIte] at h2 ⊢
        exact h2.mono (by omega))
    (fun _ => Runs.skip ρ 0)
  by_cases ha : ρ rA < ρ rM
  · simp only [ha, ↓reduceIte, ↓reduceDIte] at h1 ⊢
    exact h1.mono (by omega)
  · simp only [ha, ↓reduceIte, ↓reduceDIte] at h1 ⊢
    exact h1.mono (by omega)


/-! ## 6. House4 List Emitter (for MatchgateGen.mgHouse4) -/

theorem setR_loop_restore (ρ : Regs K) (rI rCn : Rg) (v : Nat)
    (hI : ρ rI = 0) (hCn : ρ rCn = 0) :
    setR (setR (setR ρ rI v) rCn 0) rI 0 = ρ := by
  funext r
  by_cases h1 : r = rI
  · subst h1; simp [setR_same, hI]
  · by_cases h2 : r = rCn
    · subst h2; simp [setR_other _ _ h1, setR_same, hCn]
    · simp [setR_other _ _ h1, setR_other _ _ h2]

theorem setR_clear_restore (ρ : Regs K) (r : Rg) (v : Nat) (h : ρ r = 0) :
    setR (setR ρ r v) r 0 = ρ := by
  rw [setR_setR, ← h, setR_self]

def loadHouse4Wire (w : Fin 5) (dst : Rg) : Stmt K :=
  match w.val with
  | 0 => copy rP4 dst rP1
  | 1 => .seq (copy rP4 dst rP1) (.inc dst)
  | 2 => .seq (copy rP4 dst rP1) (incs dst 2)
  | 3 => .seq (copy rP4 dst rP1) (incs dst 3)
  | _ => .skip

theorem loadHouse4Wire_spec {m : Nat} (w : Fin 5) (dst : Rg)
    (hdP4 : dst ≠ rP4) (hdP1 : dst ≠ rP1) (ρ : Regs K)
    (hd : ρ dst = 0) (hp1 : ρ rP1 = 0)
    (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m) (hp4 : ρ rP4 = j.val) :
    Runs [] (loadHouse4Wire w dst) ρ 0
      (setR ρ dst (MatchgateCore.house4Wires j hj w).val) 0 (15 * m + 10) [] := by
  rcases w with ⟨wv, hw⟩
  have hjlt : j.val < m := j.isLt
  match wv, hw with
  | 0, _ =>
    have h := copy_spec (w := []) rP4 dst rP1 hdP4.symm (by decide) hdP1 ρ 0 hp1
    rw [hp4, hd, Nat.zero_add] at h
    exact h.mono (by omega)
  | 1, _ =>
    have h1 := copy_spec (w := []) rP4 dst rP1 hdP4.symm (by decide) hdP1 ρ 0 hp1
    rw [hp4, hd, Nat.zero_add] at h1
    have h2 := Runs.inc (w := []) dst (setR ρ dst j.val) 0
    simp only [setR_same, setR_setR] at h2
    exact ((h1.seq h2).mono (by omega)).out (by simp)
  | 2, _ =>
    have h1 := copy_spec (w := []) rP4 dst rP1 hdP4.symm (by decide) hdP1 ρ 0 hp1
    rw [hp4, hd, Nat.zero_add] at h1
    have h2 := incs_spec (w := []) dst 2 (setR ρ dst j.val) 0
    simp only [setR_same, setR_setR] at h2
    exact ((h1.seq h2).mono (by omega)).out (by simp)
  | 3, _ =>
    have h1 := copy_spec (w := []) rP4 dst rP1 hdP4.symm (by decide) hdP1 ρ 0 hp1
    rw [hp4, hd, Nat.zero_add] at h1
    have h2 := incs_spec (w := []) dst 3 (setR ρ dst j.val) 0
    simp only [setR_same, setR_setR] at h2
    exact ((h1.seq h2).mono (by omega)).out (by simp)
  | 4, _ =>
    have hset : setR ρ dst 0 = ρ := by rw [← hd, setR_self]
    simp only [loadHouse4Wire, MatchgateCore.house4Wires, hset]
    exact (Runs.skip ρ 0).mono (by omega)

def emitHouse4Gate (g : QGate 5) : Stmt K :=
  match g with
  | .x t => .seq (loadHouse4Wire t rA) (.seq emitXChecked (clear rA))
  | .h t => .seq (loadHouse4Wire t rA) (.seq emitHChecked (clear rA))
  | .cnot c t _ =>
      .seq (loadHouse4Wire c rA)
      (.seq (loadHouse4Wire t rB)
      (.seq emitCNOTChecked
      (.seq (clear rB) (clear rA))))
  | .toffoli c1 c2 t _ _ =>
      .seq (loadHouse4Wire c1 rA)
      (.seq (loadHouse4Wire c2 rB)
      (.seq (loadHouse4Wire t rC)
      (.seq emitToffoliChecked
      (.seq (clear rC) (.seq (clear rB) (clear rA))))))

theorem emitHouse4Gate_spec {m : Nat} (g : QGate 5) (ρ : Regs K) (hm : ρ rM = m)
    (ha : ρ rA = 0) (hb : ρ rB = 0) (hc : ρ rC = 0)
    (hf1 : ρ rF1 = 0) (hf2 : ρ rF2 = 0) (hp1 : ρ rP1 = 0)
    (hy : ρ rY = 0) (hq : ρ rQ = 0) (hbt : ρ rBt = 0) (ht : ρ rT = 0)
    (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m) (hp4 : ρ rP4 = j.val) :
    Runs [] (emitHouse4Gate g) ρ 0 ρ 0 (700 * m + 300)
      (encodeQuantumGate (MatchgateCore.liftGate5 (MatchgateCore.house4Wires j hj) (MatchgateCore.house4Wires_inj j hj) g)) := by
  cases g with
  | x t =>
    have s1 := loadHouse4Wire_spec t rA (by decide) (by decide) ρ ha hp1 j hj hp4
    set ρ1 := setR ρ rA (MatchgateCore.house4Wires j hj t).val
    have s2 := emitXChecked_spec ρ1 (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hf1]) (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hf2])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp1]) (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hy]) (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hq])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hbt]) (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), ht])
    have hM1 : ρ1 rM = m := by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hm]
    have hA1 : ρ1 rA = (MatchgateCore.house4Wires j hj t).val := setR_same _ _ _
    have hlt : ρ1 rA < ρ1 rM := by rw [hA1, hM1]; exact (MatchgateCore.house4Wires j hj t).isLt
    have s3 := clear_spec (w := []) rA ρ1 0
    rw [setR_clear_restore ρ rA _ ha] at s3
    refine ((s1.seq (s2.seq s3)).mono (by omega)).out ?_
    simp only [hlt, ↓reduceDIte, List.nil_append, List.append_nil]
    simp only [MatchgateCore.liftGate5, encodeQuantumGate, hA1]
  | h t =>
    have s1 := loadHouse4Wire_spec t rA (by decide) (by decide) ρ ha hp1 j hj hp4
    set ρ1 := setR ρ rA (MatchgateCore.house4Wires j hj t).val
    have s2 := emitHChecked_spec ρ1 (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hf1]) (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hf2])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp1]) (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hy]) (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hq])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hbt]) (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), ht])
    have hM1 : ρ1 rM = m := by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hm]
    have hA1 : ρ1 rA = (MatchgateCore.house4Wires j hj t).val := setR_same _ _ _
    have hlt : ρ1 rA < ρ1 rM := by rw [hA1, hM1]; exact (MatchgateCore.house4Wires j hj t).isLt
    have s3 := clear_spec (w := []) rA ρ1 0
    rw [setR_clear_restore ρ rA _ ha] at s3
    refine ((s1.seq (s2.seq s3)).mono (by omega)).out ?_
    simp only [hlt, ↓reduceDIte, List.nil_append, List.append_nil]
    simp only [MatchgateCore.liftGate5, encodeQuantumGate, hA1]
  | cnot c t hct =>
    have s1 := loadHouse4Wire_spec c rA (by decide) (by decide) ρ ha hp1 j hj hp4
    set ρ1 := setR ρ rA (MatchgateCore.house4Wires j hj c).val
    have s2 := loadHouse4Wire_spec t rB (by decide) (by decide) ρ1
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb]) (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp1])
      j hj (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp4])
    set ρ2 := setR ρ1 rB (MatchgateCore.house4Wires j hj t).val
    have hM2 : ρ2 rM = m := by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hm]
    have hA2 : ρ2 rA = (MatchgateCore.house4Wires j hj c).val := by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_same]
    have hB2 : ρ2 rB = (MatchgateCore.house4Wires j hj t).val := setR_same _ _ _
    have s3 := emitCNOTChecked_spec ρ2
      (by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hf1])
      (by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hf2])
      (by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hp1])
      (by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hy])
      (by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hq])
      (by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hbt])
      (by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), ht])
    have s4 := clear_spec (w := []) rB ρ2 0
    rw [setR_clear_restore ρ1 rB _ (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb])] at s4
    have s5 := clear_spec (w := []) rA ρ1 0
    rw [setR_clear_restore ρ rA _ ha] at s5
    have hA1 : ρ1 rA < m := by dsimp only [ρ1]; rw [setR_same]; exact (MatchgateCore.house4Wires j hj c).isLt
    have hltA : ρ2 rA < ρ2 rM := by rw [hA2, hM2]; exact (MatchgateCore.house4Wires j hj c).isLt
    have hltB : ρ2 rB < ρ2 rM := by rw [hB2, hM2]; exact (MatchgateCore.house4Wires j hj t).isLt
    have hne : (⟨ρ2 rA, hltA⟩ : Fin (ρ2 rM)) ≠ ⟨ρ2 rB, hltB⟩ := by
      intro heq
      have hv : ρ2 rA = ρ2 rB := by injection heq
      rw [hA2, hB2] at hv
      exact MatchgateCore.house4Wires_inj j hj c t hct (Fin.ext hv)
    refine ((s1.seq (s2.seq (s3.seq (s4.seq s5)))).mono (by omega)).out ?_
    simp only [hltA, hltB, ↓reduceDIte, List.nil_append, List.append_nil]
    split <;> try exact absurd hne ‹_›
    simp only [MatchgateCore.liftGate5, encodeQuantumGate, hA2, hB2]
  | toffoli c1 c2 t h1t h2t =>
    have s1 := loadHouse4Wire_spec c1 rA (by decide) (by decide) ρ ha hp1 j hj hp4
    set ρ1 := setR ρ rA (MatchgateCore.house4Wires j hj c1).val
    have s2 := loadHouse4Wire_spec c2 rB (by decide) (by decide) ρ1
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb]) (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp1])
      j hj (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp4])
    set ρ2 := setR ρ1 rB (MatchgateCore.house4Wires j hj c2).val
    have s3 := loadHouse4Wire_spec t rC (by decide) (by decide) ρ2
      (by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hc])
      (by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hp1])
      j hj (by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hp4])
    set ρ3 := setR ρ2 rC (MatchgateCore.house4Wires j hj t).val
    have hM3 : ρ3 rM = m := by dsimp only [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), hm]
    have hA3 : ρ3 rA = (MatchgateCore.house4Wires j hj c1).val := by dsimp only [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_same]
    have hB3 : ρ3 rB = (MatchgateCore.house4Wires j hj c2).val := by dsimp only [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_same]
    have hC3 : ρ3 rC = (MatchgateCore.house4Wires j hj t).val := setR_same _ _ _
    have s4 := emitToffoliChecked_spec ρ3
      (by dsimp only [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), hf1])
      (by dsimp only [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), hf2])
      (by dsimp only [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), hp1])
      (by dsimp only [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), hy])
      (by dsimp only [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), hq])
      (by dsimp only [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), hbt])
      (by dsimp only [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), ht])
    have s5 := clear_spec (w := []) rC ρ3 0
    rw [setR_clear_restore ρ2 rC _ (by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hc])] at s5
    have s6 := clear_spec (w := []) rB ρ2 0
    rw [setR_clear_restore ρ1 rB _ (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb])] at s6
    have s7 := clear_spec (w := []) rA ρ1 0
    rw [setR_clear_restore ρ rA _ ha] at s7
    have hA1 : ρ1 rA < m := by dsimp only [ρ1]; rw [setR_same]; exact (MatchgateCore.house4Wires j hj c1).isLt
    have hB2 : ρ2 rB < m := by dsimp only [ρ2]; rw [setR_same]; exact (MatchgateCore.house4Wires j hj c2).isLt
    have hltA : ρ3 rA < ρ3 rM := by rw [hA3, hM3]; exact (MatchgateCore.house4Wires j hj c1).isLt
    have hltB : ρ3 rB < ρ3 rM := by rw [hB3, hM3]; exact (MatchgateCore.house4Wires j hj c2).isLt
    have hltC : ρ3 rC < ρ3 rM := by rw [hC3, hM3]; exact (MatchgateCore.house4Wires j hj t).isLt
    have hne1 : (⟨ρ3 rA, hltA⟩ : Fin (ρ3 rM)) ≠ ⟨ρ3 rC, hltC⟩ := by
      intro heq
      have hv : ρ3 rA = ρ3 rC := by injection heq
      rw [hA3, hC3] at hv
      exact MatchgateCore.house4Wires_inj j hj c1 t h1t (Fin.ext hv)
    have hne2 : (⟨ρ3 rB, hltB⟩ : Fin (ρ3 rM)) ≠ ⟨ρ3 rC, hltC⟩ := by
      intro heq
      have hv : ρ3 rB = ρ3 rC := by injection heq
      rw [hB3, hC3] at hv
      exact MatchgateCore.house4Wires_inj j hj c2 t h2t (Fin.ext hv)
    refine ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq s7)))))).mono (by omega)).out ?_
    simp only [hltA, hltB, hltC, ↓reduceDIte, List.nil_append, List.append_nil]
    rw [dif_pos hne1, dif_pos hne2]
    simp only [MatchgateCore.liftGate5, encodeQuantumGate, hA3, hB3, hC3]

def emitHouse4List : List (QGate 5) → Stmt K
  | [] => .skip
  | g :: gs => .seq (emitHouse4Gate g) (emitHouse4List gs)

theorem emitHouse4List_spec {m : Nat} (gs : List (QGate 5)) (ρ : Regs K) (hm : ρ rM = m)
    (ha : ρ rA = 0) (hb : ρ rB = 0) (hc : ρ rC = 0)
    (hf1 : ρ rF1 = 0) (hf2 : ρ rF2 = 0) (hp1 : ρ rP1 = 0)
    (hy : ρ rY = 0) (hq : ρ rQ = 0) (hbt : ρ rBt = 0) (ht : ρ rT = 0)
    (j : Fin m) (hj : 0 < j.val ∧ j.val + 3 < m) (hp4 : ρ rP4 = j.val) :
    Runs [] (emitHouse4List gs) ρ 0 ρ 0 (gs.length * (700 * m + 300))
      (encodeQuantumGates (gs.map (MatchgateCore.liftGate5 (MatchgateCore.house4Wires j hj) (MatchgateCore.house4Wires_inj j hj)))) := by
  induction gs with
  | nil =>
    simp only [emitHouse4List, List.length_nil, Nat.zero_mul, List.map_nil, encodeQuantumGates]
    exact Runs.skip ρ 0
  | cons g gs ih =>
    have h1 := emitHouse4Gate_spec g ρ hm ha hb hc hf1 hf2 hp1 hy hq hbt ht j hj hp4
    refine ((h1.seq ih).mono ?_).out ?_
    · rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    · rfl


/-! ## 7. SymOp Emitters (symAllX, symAllZ, symAllH, symAllCZ, symAllCCZ) -/

theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem flatMap_attach_eq {α β : Type} (l : List α) (f : α → List β) :
    l.attach.flatMap (fun x => f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.attach_cons, List.flatMap_cons, List.flatMap_map, Function.comp_def, ih]

theorem finRange_flatMap_eq {α : Type} :
    ∀ (m : Nat) (f : Fin m → List α),
      (List.finRange m).flatMap f =
      (List.range m).flatMap (fun i => if h : i < m then f ⟨i, h⟩ else [])
  | 0, _ => rfl
  | m + 1, f => by
    rw [List.finRange_succ, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_map, List.flatMap_map]
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    congr 1
    have ih := finRange_flatMap_eq m (fun x => f x.succ)
    rw [ih]
    congr 1; funext i
    by_cases h : i < m
    · have h' : i + 1 < m + 1 := Nat.succ_lt_succ h
      simp [h, h', Fin.succ]
    · have h' : ¬ (i + 1 < m + 1) := fun h1 => h (Nat.lt_of_succ_lt_succ h1)
      simp [h, h']

theorem orderedPairs_map {α β : Type} (g : α → β) (l : List α) :
    SymSubspaceCore.orderedPairs (l.map g) =
    (SymSubspaceCore.orderedPairs l).map (fun p => (g p.1, g p.2)) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp [SymSubspaceCore.orderedPairs, List.map_append, List.map_map, Function.comp_def, ih]

theorem orderedTriples_map {α β : Type} (g : α → β) (l : List α) :
    SymSubspaceCore.orderedTriples (l.map g) =
    (SymSubspaceCore.orderedTriples l).map (fun t => (g t.1, g t.2.1, g t.2.2)) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp [SymSubspaceCore.orderedTriples, orderedPairs_map, List.map_append, List.map_map,
          Function.comp_def, ih]

theorem orderedPairs_finRange_flatMap {α : Type} :
    ∀ (m : Nat) (f : Nat → Nat → List α),
      (SymSubspaceCore.orderedPairs (List.finRange m)).flatMap (fun p => f p.1.val p.2.val) =
      (List.range m).flatMap (fun i =>
        (List.range (m - (i + 1))).flatMap (fun k => f i (i + 1 + k)))
  | 0, _ => rfl
  | m + 1, f => by
    rw [List.finRange_succ, SymSubspaceCore.orderedPairs, List.flatMap_append, List.flatMap_map,
        orderedPairs_map, List.flatMap_map, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map]
    congr 1
    · simp only [List.flatMap_map, Function.comp_def]
      have h1 := finRange_flatMap_eq m (fun x => f 0 (x.val + 1))
      simp only [Fin.val_zero, Fin.val_succ, Nat.zero_add, Nat.add_sub_cancel] at h1 ⊢
      rw [h1]
      apply flatMap_congr
      intro k hk
      rw [List.mem_range] at hk
      simp [hk, Nat.add_comm]
    · have ih := orderedPairs_finRange_flatMap m (fun i j => f (i + 1) (j + 1))
      simp only [Function.comp_def, Fin.val_succ] at ih ⊢
      rw [ih, List.flatMap_map]
      apply flatMap_congr
      intro i _
      have hsub : m + 1 - (i + 1 + 1) = m - (i + 1) := by omega
      rw [hsub]
      apply flatMap_congr
      intro k _
      congr 1; omega

theorem orderedTriples_finRange_flatMap {α : Type} :
    ∀ (m : Nat) (f : Nat → Nat → Nat → List α),
      (SymSubspaceCore.orderedTriples (List.finRange m)).flatMap (fun t => f t.1.val t.2.1.val t.2.2.val) =
      (List.range m).flatMap (fun i =>
        (List.range (m - (i + 1))).flatMap (fun kj =>
          (List.range (m - (i + 1 + kj + 1))).flatMap (fun kk => f i (i + 1 + kj) (i + 1 + kj + 1 + kk))))
  | 0, _ => rfl
  | m + 1, f => by
    rw [List.finRange_succ, SymSubspaceCore.orderedTriples, List.flatMap_append, List.flatMap_map,
        orderedPairs_map, orderedTriples_map, List.flatMap_map, List.flatMap_map,
        List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    congr 1
    · have h1 := orderedPairs_finRange_flatMap m (fun j k => f 0 (j + 1) (k + 1))
      simp only [Function.comp_def, Fin.val_zero, Fin.val_succ, Nat.zero_add, Nat.add_sub_cancel] at h1 ⊢
      rw [h1]
      apply flatMap_congr
      intro kj _
      have hsub : m + 1 - (1 + kj + 1) = m - (kj + 1) := by omega
      rw [hsub]
      apply flatMap_congr
      intro kk _
      congr 1 <;> omega
    · have ih := orderedTriples_finRange_flatMap m (fun i j k => f (i + 1) (j + 1) (k + 1))
      simp only [Function.comp_def, Fin.val_succ] at ih ⊢
      rw [ih]
      apply flatMap_congr
      intro i _
      have hsub1 : m + 1 - (i + 1 + 1) = m - (i + 1) := by omega
      rw [hsub1]
      apply flatMap_congr
      intro kj _
      have hsub2 : m + 1 - (i + 1 + 1 + kj + 1) = m - (i + 1 + kj + 1) := by omega
      rw [hsub2]
      apply flatMap_congr
      intro kk _
      congr 1 <;> omega

/-- Helper: encodeQuantumGates of attach.flatMap depends only on wire values. -/
theorem encode_symAllX (m : Nat) :
    encodeQuantumGates (SymSubspaceCore.SymOp.symAllX (m := m)).gates =
    (List.range m).flatMap (fun i => .gX :: (encodeNat i ++ [.sep])) := by
  simp only [SymSubspaceCore.SymOp.gates]
  have hmap : ((List.finRange m).map QGate.x) = (List.finRange m).flatMap (fun i => [.x i]) := by
    induction (List.finRange m) with | nil => rfl | cons x xs ih => simp [List.flatMap_cons, ih]
  rw [hmap, encodeQuantumGates_flatMap, finRange_flatMap_eq]
  apply flatMap_congr
  intro i hi; rw [List.mem_range] at hi
  simp [hi, encodeQuantumGates, encodeQuantumGate]

theorem encode_symAllH (m : Nat) :
    encodeQuantumGates (SymSubspaceCore.SymOp.symAllH (m := m)).gates =
    (List.range m).flatMap (fun i => .gH :: (encodeNat i ++ [.sep])) := by
  simp only [SymSubspaceCore.SymOp.gates]
  have hmap : ((List.finRange m).map QGate.h) = (List.finRange m).flatMap (fun i => [.h i]) := by
    induction (List.finRange m) with | nil => rfl | cons x xs ih => simp [List.flatMap_cons, ih]
  rw [hmap, encodeQuantumGates_flatMap, finRange_flatMap_eq]
  apply flatMap_congr
  intro i hi; rw [List.mem_range] at hi
  simp [hi, encodeQuantumGates, encodeQuantumGate]

theorem encode_symAllZ (m : Nat) :
    encodeQuantumGates (SymSubspaceCore.SymOp.symAllZ (m := m)).gates =
    (List.range m).flatMap (fun i =>
      (.gH :: (encodeNat i ++ [.sep])) ++ (.gX :: (encodeNat i ++ [.sep])) ++ (.gH :: (encodeNat i ++ [.sep]))) := by
  simp only [SymSubspaceCore.SymOp.gates, encodeQuantumGates_flatMap, finRange_flatMap_eq]
  apply flatMap_congr
  intro i hi; rw [List.mem_range] at hi
  simp [hi, encodeQuantumGates, encodeQuantumGate, List.append_assoc]

theorem encode_symAllCZ (m : Nat) :
    encodeQuantumGates (SymSubspaceCore.SymOp.symAllCZ (m := m)).gates =
    (List.range m).flatMap (fun i =>
      (List.range (m - (i + 1))).flatMap (fun k =>
        let j := i + 1 + k
        (.gH :: (encodeNat j ++ [.sep])) ++
        (.gCNOT :: (encodeNat i ++ .sep :: (encodeNat j ++ [.sep]))) ++
        (.gH :: (encodeNat j ++ [.sep])))) := by
  simp only [SymSubspaceCore.SymOp.gates, encodeQuantumGates_flatMap]
  have hattach :
      ((SymSubspaceCore.orderedPairs (List.finRange m)).attach.flatMap fun ⟨p, hp⟩ =>
        encodeQuantumGates [.h p.2, .cnot p.1 p.2 (SymSubspaceCore.orderedPairs_mem_ne (List.nodup_finRange m) hp), .h p.2]) =
      (SymSubspaceCore.orderedPairs (List.finRange m)).flatMap (fun p =>
        (.gH :: (encodeNat p.2.val ++ [.sep])) ++
        (.gCNOT :: (encodeNat p.1.val ++ .sep :: (encodeNat p.2.val ++ [.sep]))) ++
        (.gH :: (encodeNat p.2.val ++ [.sep]))) := by
    symm
    rw [← flatMap_attach_eq]
    apply flatMap_congr
    intro ⟨p, hp⟩ _
    simp [encodeQuantumGates, encodeQuantumGate, List.append_assoc]
  rw [hattach]
  exact orderedPairs_finRange_flatMap m (fun i j =>
    (.gH :: (encodeNat j ++ [.sep])) ++
    (.gCNOT :: (encodeNat i ++ .sep :: (encodeNat j ++ [.sep]))) ++
    (.gH :: (encodeNat j ++ [.sep])))

theorem encode_symAllCCZ (m : Nat) :
    encodeQuantumGates (SymSubspaceCore.SymOp.symAllCCZ (m := m)).gates =
    (List.range m).flatMap (fun i =>
      (List.range (m - (i + 1))).flatMap (fun kj =>
        (List.range (m - (i + 1 + kj + 1))).flatMap (fun kk =>
          let j := i + 1 + kj
          let k := i + 1 + kj + 1 + kk
          (.gH :: (encodeNat k ++ [.sep])) ++
          (.gToffoli :: (encodeNat i ++ .sep :: (encodeNat j ++ .sep :: (encodeNat k ++ [.sep])))) ++
          (.gH :: (encodeNat k ++ [.sep]))))) := by
  simp only [SymSubspaceCore.SymOp.gates, encodeQuantumGates_flatMap]
  have hattach :
      ((SymSubspaceCore.orderedTriples (List.finRange m)).attach.flatMap fun ⟨t, ht⟩ =>
        let hne := SymSubspaceCore.orderedTriples_mem_ne (List.nodup_finRange m) ht
        encodeQuantumGates [.h t.2.2, .toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, .h t.2.2]) =
      (SymSubspaceCore.orderedTriples (List.finRange m)).flatMap (fun t =>
        (.gH :: (encodeNat t.2.2.val ++ [.sep])) ++
        (.gToffoli :: (encodeNat t.1.val ++ .sep :: (encodeNat t.2.1.val ++ .sep :: (encodeNat t.2.2.val ++ [.sep])))) ++
        (.gH :: (encodeNat t.2.2.val ++ [.sep]))) := by
    symm
    rw [← flatMap_attach_eq]
    apply flatMap_congr
    intro ⟨t, ht⟩ _
    simp [encodeQuantumGates, encodeQuantumGate, List.append_assoc]
  rw [hattach]
  exact orderedTriples_finRange_flatMap m (fun i j k =>
    (.gH :: (encodeNat k ++ [.sep])) ++
    (.gToffoli :: (encodeNat i ++ .sep :: (encodeNat j ++ .sep :: (encodeNat k ++ [.sep])))) ++
    (.gH :: (encodeNat k ++ [.sep])))

def emitSymAllX : Stmt K :=
  .seq (copy rM rCn rP1) (.seq (forN rI rCn (emitQX rI rY rQ rBt rT)) (clear rI))

def emitSymAllH : Stmt K :=
  .seq (copy rM rCn rP1) (.seq (forN rI rCn (emitQH rI rY rQ rBt rT)) (clear rI))

def emitSymAllZ : Stmt K :=
  .seq (copy rM rCn rP1)
  (.seq (forN rI rCn (.seq (emitQH rI rY rQ rBt rT) (.seq (emitQX rI rY rQ rBt rT) (emitQH rI rY rQ rBt rT))))
        (clear rI))

def emitSymAllCZ : Stmt K :=
  .seq (copy rM rCn rP1)
  (.seq (forN rI rCn
    (.seq (copy rI rJ rP1)
    (.seq (.inc rJ)
    (.seq (subTo rM rJ rCnJ rP1 rP2)
    (.seq (forN rJ rCnJ (.seq (emitQH rJ rY rQ rBt rT) (.seq (emitQCNOT rI rJ rY rQ rBt rT) (emitQH rJ rY rQ rBt rT))))
          (clear rJ))))))
    (clear rI))

def emitSymAllCCZ : Stmt K :=
  .seq (copy rM rCn rP1)
  (.seq (forN rI rCn
    (.seq (copy rI rJ rP1)
    (.seq (.inc rJ)
    (.seq (subTo rM rJ rCnJ rP1 rP2)
    (.seq (forN rJ rCnJ
      (.seq (copy rJ rK rP1)
      (.seq (.inc rK)
      (.seq (subTo rM rK rCnK rP1 rP2)
      (.seq (forN rK rCnK (.seq (emitQH rK rY rQ rBt rT) (.seq (emitQToffoli rI rJ rK rY rQ rBt rT) (emitQH rK rY rQ rBt rT))))
            (clear rK))))))
          (clear rJ))))))
    (clear rI))


theorem emitSymAllX_spec {m : Nat} (ρ : Regs K) (hm : ρ rM = m) (hlr : LoopReady ρ) :
    Runs [] emitSymAllX ρ 0 ρ 0 (m * (96 * m + 17) + 21 * m + 8)
      (encodeQuantumGates (SymSubspaceCore.SymOp.symAllX (m := m)).gates) := by
  rcases hlr with ⟨hI, hCn, _, _, _, _, _, _, _, _, _, hy, hq, hbt, ht, hp1, _, _, _, _⟩
  have s1 := copy_spec (w := []) rM rCn rP1 (by decide) (by decide) (by decide) ρ 0 hp1
  rw [hm, hCn, Nat.zero_add] at s1
  have hinit : setR ρ rCn m = setR (setR ρ rI 0) rCn m := by rw [← hI, setR_self]
  rw [hinit] at s1
  have s2 := forN_spec (w := []) rI rCn (by decide) (emitQX rI rY rQ rBt rT) (96 * m + 10) m ρ 0
    (fun i => .gX :: (encodeNat i ++ [.sep])) (fun i hi => by
      set σ := setR (setR ρ rI i) rCn (m - i)
      have h := emitQX_spec (w := []) (m := m) rI rY rQ rBt rT
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        σ 0 (by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hy])
        (by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hq])
        (by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hbt])
        (by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), ht])
        ⟨i, hi⟩ (by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_same])
      exact h.mono (by omega))
  have s3 := clear_spec (w := []) rI (setR (setR ρ rI m) rCn 0) 0
  have hI3 : (setR (setR ρ rI m) rCn 0) rI = m := by rw [setR_other _ _ (by decide), setR_same]
  rw [hI3] at s3
  have hfin : setR (setR (setR ρ rI m) rCn 0) rI 0 = ρ := by
    exact setR_loop_restore ρ rI rCn m hI hCn
  rw [hfin] at s3
  refine ((s1.seq (s2.seq s3)).mono ?_).out ?_
  · rw [show 96 * m + 10 + 7 = 96 * m + 17 by omega]; omega
  · rw [encode_symAllX]; simp

theorem emitSymAllH_spec {m : Nat} (ρ : Regs K) (hm : ρ rM = m) (hlr : LoopReady ρ) :
    Runs [] emitSymAllH ρ 0 ρ 0 (m * (96 * m + 17) + 21 * m + 8)
      (encodeQuantumGates (SymSubspaceCore.SymOp.symAllH (m := m)).gates) := by
  rcases hlr with ⟨hI, hCn, _, _, _, _, _, _, _, _, _, hy, hq, hbt, ht, hp1, _, _, _, _⟩
  have s1 := copy_spec (w := []) rM rCn rP1 (by decide) (by decide) (by decide) ρ 0 hp1
  rw [hm, hCn, Nat.zero_add] at s1
  have hinit : setR ρ rCn m = setR (setR ρ rI 0) rCn m := by rw [← hI, setR_self]
  rw [hinit] at s1
  have s2 := forN_spec (w := []) rI rCn (by decide) (emitQH rI rY rQ rBt rT) (96 * m + 10) m ρ 0
    (fun i => .gH :: (encodeNat i ++ [.sep])) (fun i hi => by
      set σ := setR (setR ρ rI i) rCn (m - i)
      have h := emitQH_spec (w := []) (m := m) rI rY rQ rBt rT
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        σ 0 (by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hy])
        (by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hq])
        (by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hbt])
        (by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), ht])
        ⟨i, hi⟩ (by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_same])
      exact h.mono (by omega))
  have s3 := clear_spec (w := []) rI (setR (setR ρ rI m) rCn 0) 0
  have hI3 : (setR (setR ρ rI m) rCn 0) rI = m := by rw [setR_other _ _ (by decide), setR_same]
  rw [hI3] at s3
  have hfin : setR (setR (setR ρ rI m) rCn 0) rI 0 = ρ := by
    exact setR_loop_restore ρ rI rCn m hI hCn
  rw [hfin] at s3
  refine ((s1.seq (s2.seq s3)).mono ?_).out ?_
  · rw [show 96 * m + 10 + 7 = 96 * m + 17 by omega]; omega
  · rw [encode_symAllH]; simp

theorem emitSymAllZ_spec {m : Nat} (ρ : Regs K) (hm : ρ rM = m) (hlr : LoopReady ρ) :
    Runs [] emitSymAllZ ρ 0 ρ 0 (m * (288 * m + 37) + 21 * m + 8)
      (encodeQuantumGates (SymSubspaceCore.SymOp.symAllZ (m := m)).gates) := by
  rcases hlr with ⟨hI, hCn, _, _, _, _, _, _, _, _, _, hy, hq, hbt, ht, hp1, _, _, _, _⟩
  have s1 := copy_spec (w := []) rM rCn rP1 (by decide) (by decide) (by decide) ρ 0 hp1
  rw [hm, hCn, Nat.zero_add] at s1
  have hinit : setR ρ rCn m = setR (setR ρ rI 0) rCn m := by rw [← hI, setR_self]
  rw [hinit] at s1
  have s2 := forN_spec (w := []) rI rCn (by decide)
    (.seq (emitQH rI rY rQ rBt rT) (.seq (emitQX rI rY rQ rBt rT) (emitQH rI rY rQ rBt rT)))
    (288 * m + 30) m ρ 0
    (fun i => (.gH :: (encodeNat i ++ [.sep])) ++ (.gX :: (encodeNat i ++ [.sep])) ++ (.gH :: (encodeNat i ++ [.sep])))
    (fun i hi => by
      set σ := setR (setR ρ rI i) rCn (m - i)
      have hy' : σ rY = 0 := by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hy]
      have hq' : σ rQ = 0 := by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hq]
      have hbt' : σ rBt = 0 := by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hbt]
      have ht' : σ rT = 0 := by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), ht]
      have hI' : σ rI = i := by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_same]
      have g1 := emitQH_spec (w := []) (m := m) rI rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) σ 0 hy' hq' hbt' ht' ⟨i, hi⟩ hI'
      have g2 := emitQX_spec (w := []) (m := m) rI rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) σ 0 hy' hq' hbt' ht' ⟨i, hi⟩ hI'
      exact ((g1.seq (g2.seq g1)).mono (by omega)).out (by simp [encodeQuantumGate, List.append_assoc]))
  have s3 := clear_spec (w := []) rI (setR (setR ρ rI m) rCn 0) 0
  have hI3 : (setR (setR ρ rI m) rCn 0) rI = m := by rw [setR_other _ _ (by decide), setR_same]
  rw [hI3] at s3
  have hfin : setR (setR (setR ρ rI m) rCn 0) rI 0 = ρ := by
    exact setR_loop_restore ρ rI rCn m hI hCn
  rw [hfin] at s3
  refine ((s1.seq (s2.seq s3)).mono ?_).out ?_
  · rw [show 288 * m + 30 + 7 = 288 * m + 37 by omega]; omega
  · rw [encode_symAllZ]; simp

theorem emitSymAllCZ_spec {m : Nat} (ρ : Regs K) (hm : ρ rM = m) (hlr : LoopReady ρ) :
    Runs [] emitSymAllCZ ρ 0 ρ 0 (m * (m * (384 * m + 46) + 80 * m + 50) + 21 * m + 10)
      (encodeQuantumGates (SymSubspaceCore.SymOp.symAllCZ (m := m)).gates) := by
  rcases hlr with ⟨hI, hCn, hJ, hCnJ, _, _, _, _, _, _, _, hy, hq, hbt, ht, hp1, hp2, _, _, _⟩
  have s1 := copy_spec (w := []) rM rCn rP1 (by decide) (by decide) (by decide) ρ 0 hp1
  rw [hm, hCn, Nat.zero_add] at s1
  have hinit : setR ρ rCn m = setR (setR ρ rI 0) rCn m := by rw [← hI, setR_self]
  rw [hinit] at s1
  have s2 := forN_spec (w := []) rI rCn (by decide) _ (m * (384 * m + 46) + 80 * m + 43) m ρ 0
    (fun i => (List.range (m - (i + 1))).flatMap (fun k =>
      let j := i + 1 + k
      (.gH :: (encodeNat j ++ [.sep])) ++
      (.gCNOT :: (encodeNat i ++ .sep :: (encodeNat j ++ [.sep]))) ++
      (.gH :: (encodeNat j ++ [.sep]))))
    (fun i hi => by
      set σ := setR (setR ρ rI i) rCn (m - i)
      have hσM : σ rM = m := by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hm]
      have hσI : σ rI = i := by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_same]
      have hσJ : σ rJ = 0 := by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hJ]
      have hσCnJ : σ rCnJ = 0 := by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hCnJ]
      have hσP1 : σ rP1 = 0 := by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hp1]
      have hσP2 : σ rP2 = 0 := by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hp2]
      have b1 := copy_spec (w := []) rI rJ rP1 (by decide) (by decide) (by decide) σ 0 hσP1
      rw [hσI, hσJ, Nat.zero_add] at b1
      have b2 := Runs.inc (w := []) rJ (setR σ rJ i) 0
      simp only [setR_same, setR_setR] at b2
      set σ1 := setR σ rJ (i + 1)
      have b3 := subTo_spec rM rJ rCnJ rP1 rP2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) σ1
        (by dsimp only [σ1]; rw [setR_other _ _ (by decide), hσCnJ])
        (by dsimp only [σ1]; rw [setR_other _ _ (by decide), hσP1])
        (by dsimp only [σ1]; rw [setR_other _ _ (by decide), hσP2])
      have hσ1M : σ1 rM = m := by dsimp only [σ1]; rw [setR_other _ _ (by decide), hσM]
      have hσ1J : σ1 rJ = i + 1 := setR_same _ _ _
      rw [hσ1M, hσ1J] at b3
      have b4 := forFrom_spec rJ rCnJ (by decide)
        (.seq (emitQH rJ rY rQ rBt rT) (.seq (emitQCNOT rI rJ rY rQ rBt rT) (emitQH rJ rY rQ rBt rT)))
        (384 * m + 39) (i + 1) (m - (i + 1)) σ
        (fun j => (.gH :: (encodeNat j ++ [.sep])) ++
          (.gCNOT :: (encodeNat i ++ .sep :: (encodeNat j ++ [.sep]))) ++
          (.gH :: (encodeNat j ++ [.sep])))
        (fun k hk => by
          set τ := setR (setR σ rJ (i + 1 + k)) rCnJ (m - (i + 1) - k)
          have hτI : τ rI = i := by dsimp only [τ]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), hσI]
          have hτJ : τ rJ = i + 1 + k := by dsimp only [τ]; rw [setR_other _ _ (by decide), setR_same]
          have hτY : τ rY = 0 := by dsimp only [τ, σ]; repeat rw [setR_other _ _ (by decide)]; exact hy
          have hτQ : τ rQ = 0 := by dsimp only [τ, σ]; repeat rw [setR_other _ _ (by decide)]; exact hq
          have hτBt : τ rBt = 0 := by dsimp only [τ, σ]; repeat rw [setR_other _ _ (by decide)]; exact hbt
          have hτT : τ rT = 0 := by dsimp only [τ, σ]; repeat rw [setR_other _ _ (by decide)]; exact ht
          have hjlt : i + 1 + k < m := by omega
          have hij : (⟨i, hi⟩ : Fin m) ≠ ⟨i + 1 + k, hjlt⟩ := by intro e; have := congrArg Fin.val e; simp at this; omega
          have g1 := emitQH_spec (w := []) (m := m) rJ rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) τ 0 hτY hτQ hτBt hτT ⟨i + 1 + k, hjlt⟩ hτJ
          have g2 := emitQCNOT_spec (w := []) (m := m) rI rJ rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) τ 0 hτY hτQ hτBt hτT ⟨i, hi⟩ ⟨i + 1 + k, hjlt⟩ hij hτI hτJ
          exact ((g1.seq (g2.seq g1)).mono (by omega)).out (by simp [encodeQuantumGate, List.append_assoc]))
      have b5 := clear_spec (w := []) rJ (setR (setR σ rJ (i + 1 + (m - (i + 1)))) rCnJ 0) 0
      have hJ5 : (setR (setR σ rJ (i + 1 + (m - (i + 1)))) rCnJ 0) rJ = m := by
        rw [setR_other _ _ (by decide), setR_same]; omega
      rw [hJ5] at b5
      have hfinJ : setR (setR (setR σ rJ (i + 1 + (m - (i + 1)))) rCnJ 0) rJ 0 = σ := by
        exact setR_loop_restore σ rJ rCnJ _ hσJ hσCnJ
      rw [hfinJ] at b5
      have hmul : (m - (i + 1)) * (384 * m + 39 + 7) ≤ m * (384 * m + 46) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
      exact ((b1.seq (b2.seq (b3.seq (b4.seq b5)))).mono (by omega)).out (by simp))
  have s3 := clear_spec (w := []) rI (setR (setR ρ rI m) rCn 0) 0
  have hI3 : (setR (setR ρ rI m) rCn 0) rI = m := by rw [setR_other _ _ (by decide), setR_same]
  rw [hI3] at s3
  have hfin : setR (setR (setR ρ rI m) rCn 0) rI 0 = ρ := by
    exact setR_loop_restore ρ rI rCn m hI hCn
  rw [hfin] at s3
  refine ((s1.seq (s2.seq s3)).mono ?_).out ?_
  · rw [show m * (384 * m + 46) + 80 * m + 43 + 7 = m * (384 * m + 46) + 80 * m + 50 by omega]; omega
  · rw [encode_symAllCZ]; simp

theorem emitSymAllCCZ_spec {m : Nat} (ρ : Regs K) (hm : ρ rM = m) (hlr : LoopReady ρ) :
    Runs [] emitSymAllCCZ ρ 0 ρ 0 (m * (m * (m * (480 * m + 55) + 80 * m + 50) + 80 * m + 50) + 21 * m + 10)
      (encodeQuantumGates (SymSubspaceCore.SymOp.symAllCCZ (m := m)).gates) := by
  rcases hlr with ⟨hI, hCn, hJ, hCnJ, hK, hCnK, _, _, _, _, _, hy, hq, hbt, ht, hp1, hp2, _, _, _⟩
  have s1 := copy_spec (w := []) rM rCn rP1 (by decide) (by decide) (by decide) ρ 0 hp1
  rw [hm, hCn, Nat.zero_add] at s1
  have hinit : setR ρ rCn m = setR (setR ρ rI 0) rCn m := by rw [← hI, setR_self]
  rw [hinit] at s1
  have s2 := forN_spec (w := []) rI rCn (by decide) _ (m * (m * (480 * m + 55) + 80 * m + 50) + 80 * m + 43) m ρ 0
    (fun i => (List.range (m - (i + 1))).flatMap (fun kj =>
      (List.range (m - (i + 1 + kj + 1))).flatMap (fun kk =>
        let j := i + 1 + kj
        let k := i + 1 + kj + 1 + kk
        (.gH :: (encodeNat k ++ [.sep])) ++
        (.gToffoli :: (encodeNat i ++ .sep :: (encodeNat j ++ .sep :: (encodeNat k ++ [.sep])))) ++
        (.gH :: (encodeNat k ++ [.sep])))))
    (fun i hi => by
      set σ := setR (setR ρ rI i) rCn (m - i)
      have hσM : σ rM = m := by dsimp only [σ]; repeat rw [setR_other _ _ (by decide)]; exact hm
      have hσI : σ rI = i := by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_same]
      have hσJ : σ rJ = 0 := by dsimp only [σ]; repeat rw [setR_other _ _ (by decide)]; exact hJ
      have hσCnJ : σ rCnJ = 0 := by dsimp only [σ]; repeat rw [setR_other _ _ (by decide)]; exact hCnJ
      have hσP1 : σ rP1 = 0 := by dsimp only [σ]; repeat rw [setR_other _ _ (by decide)]; exact hp1
      have hσP2 : σ rP2 = 0 := by dsimp only [σ]; repeat rw [setR_other _ _ (by decide)]; exact hp2
      have b1 := copy_spec (w := []) rI rJ rP1 (by decide) (by decide) (by decide) σ 0 hσP1
      rw [hσI, hσJ, Nat.zero_add] at b1
      have b2 := Runs.inc (w := []) rJ (setR σ rJ i) 0
      simp only [setR_same, setR_setR] at b2
      set σ1 := setR σ rJ (i + 1)
      have b3 := subTo_spec rM rJ rCnJ rP1 rP2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) σ1
        (by dsimp only [σ1]; rw [setR_other _ _ (by decide), hσCnJ])
        (by dsimp only [σ1]; rw [setR_other _ _ (by decide), hσP1])
        (by dsimp only [σ1]; rw [setR_other _ _ (by decide), hσP2])
      have hσ1M : σ1 rM = m := by dsimp only [σ1]; rw [setR_other _ _ (by decide), hσM]
      have hσ1J : σ1 rJ = i + 1 := setR_same _ _ _
      rw [hσ1M, hσ1J] at b3
      have b4 := forFrom_spec rJ rCnJ (by decide) _ (m * (480 * m + 55) + 80 * m + 43) (i + 1) (m - (i + 1)) σ
        (fun j => (List.range (m - (j + 1))).flatMap (fun kk =>
          let k := j + 1 + kk
          (.gH :: (encodeNat k ++ [.sep])) ++
          (.gToffoli :: (encodeNat i ++ .sep :: (encodeNat j ++ .sep :: (encodeNat k ++ [.sep])))) ++
          (.gH :: (encodeNat k ++ [.sep]))))
        (fun kj hkj => by
          set τ := setR (setR σ rJ (i + 1 + kj)) rCnJ (m - (i + 1) - kj)
          have hjlt : i + 1 + kj < m := by omega
          have hτM : τ rM = m := by dsimp only [τ]; repeat rw [setR_other _ _ (by decide)]; exact hσM
          have hτI : τ rI = i := by dsimp only [τ]; repeat rw [setR_other _ _ (by decide)]; exact hσI
          have hτJ : τ rJ = i + 1 + kj := by dsimp only [τ]; rw [setR_other _ _ (by decide), setR_same]
          have hτK : τ rK = 0 := by dsimp only [τ, σ]; repeat rw [setR_other _ _ (by decide)]; exact hK
          have hτCnK : τ rCnK = 0 := by dsimp only [τ, σ]; repeat rw [setR_other _ _ (by decide)]; exact hCnK
          have hτP1 : τ rP1 = 0 := by dsimp only [τ, σ]; repeat rw [setR_other _ _ (by decide)]; exact hp1
          have hτP2 : τ rP2 = 0 := by dsimp only [τ, σ]; repeat rw [setR_other _ _ (by decide)]; exact hp2
          have c1 := copy_spec (w := []) rJ rK rP1 (by decide) (by decide) (by decide) τ 0 hτP1
          rw [hτJ, hτK, Nat.zero_add] at c1
          have c2 := Runs.inc (w := []) rK (setR τ rK (i + 1 + kj)) 0
          simp only [setR_same, setR_setR] at c2
          set τ1 := setR τ rK (i + 1 + kj + 1)
          have c3 := subTo_spec rM rK rCnK rP1 rP2 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) τ1
            (by dsimp only [τ1]; rw [setR_other _ _ (by decide), hτCnK])
            (by dsimp only [τ1]; rw [setR_other _ _ (by decide), hτP1])
            (by dsimp only [τ1]; rw [setR_other _ _ (by decide), hτP2])
          have hτ1M : τ1 rM = m := by dsimp only [τ1]; rw [setR_other _ _ (by decide), hτM]
          have hτ1K : τ1 rK = i + 1 + kj + 1 := setR_same _ _ _
          rw [hτ1M, hτ1K] at c3
          have c4 := forFrom_spec rK rCnK (by decide)
            (.seq (emitQH rK rY rQ rBt rT) (.seq (emitQToffoli rI rJ rK rY rQ rBt rT) (emitQH rK rY rQ rBt rT)))
            (480 * m + 48) (i + 1 + kj + 1) (m - (i + 1 + kj + 1)) τ
            (fun k => (.gH :: (encodeNat k ++ [.sep])) ++
              (.gToffoli :: (encodeNat i ++ .sep :: (encodeNat (i + 1 + kj) ++ .sep :: (encodeNat k ++ [.sep])))) ++
              (.gH :: (encodeNat k ++ [.sep])))
            (fun kk hkk => by
              set υ := setR (setR τ rK (i + 1 + kj + 1 + kk)) rCnK (m - (i + 1 + kj + 1) - kk)
              have hklt : i + 1 + kj + 1 + kk < m := by omega
              have hυI : υ rI = i := by dsimp only [υ]; repeat rw [setR_other _ _ (by decide)]; exact hτI
              have hυJ : υ rJ = i + 1 + kj := by dsimp only [υ]; repeat rw [setR_other _ _ (by decide)]; exact hτJ
              have hυK : υ rK = i + 1 + kj + 1 + kk := by dsimp only [υ]; rw [setR_other _ _ (by decide), setR_same]
              have hυY : υ rY = 0 := by dsimp only [υ, τ, σ]; repeat rw [setR_other _ _ (by decide)]; exact hy
              have hυQ : υ rQ = 0 := by dsimp only [υ, τ, σ]; repeat rw [setR_other _ _ (by decide)]; exact hq
              have hυBt : υ rBt = 0 := by dsimp only [υ, τ, σ]; repeat rw [setR_other _ _ (by decide)]; exact hbt
              have hυT : υ rT = 0 := by dsimp only [υ, τ, σ]; repeat rw [setR_other _ _ (by decide)]; exact ht
              have hik : (⟨i, hi⟩ : Fin m) ≠ ⟨i + 1 + kj + 1 + kk, hklt⟩ := by intro e; have := congrArg Fin.val e; simp at this; omega
              have hjk : (⟨i + 1 + kj, hjlt⟩ : Fin m) ≠ ⟨i + 1 + kj + 1 + kk, hklt⟩ := by intro e; have := congrArg Fin.val e; simp at this; omega
              have g1 := emitQH_spec (w := []) (m := m) rK rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) υ 0 hυY hυQ hυBt hυT ⟨i + 1 + kj + 1 + kk, hklt⟩ hυK
              have g2 := emitQToffoli_spec (w := []) (m := m) rI rJ rK rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) υ 0 hυY hυQ hυBt hυT ⟨i, hi⟩ ⟨i + 1 + kj, hjlt⟩ ⟨i + 1 + kj + 1 + kk, hklt⟩ hik hjk hυI hυJ hυK
              exact ((g1.seq (g2.seq g1)).mono (by omega)).out (by simp [encodeQuantumGate, List.append_assoc]))
          have c5 := clear_spec (w := []) rK (setR (setR τ rK (i + 1 + kj + 1 + (m - (i + 1 + kj + 1)))) rCnK 0) 0
          have hK5 : (setR (setR τ rK (i + 1 + kj + 1 + (m - (i + 1 + kj + 1)))) rCnK 0) rK = m := by
            rw [setR_other _ _ (by decide), setR_same]; omega
          rw [hK5] at c5
          have hfinK : setR (setR (setR τ rK (i + 1 + kj + 1 + (m - (i + 1 + kj + 1)))) rCnK 0) rK 0 = τ := by
            exact setR_loop_restore τ rK rCnK _ hτK hτCnK
          rw [hfinK] at c5
          have hmulK : (m - (i + 1 + kj + 1)) * (480 * m + 48 + 7) ≤ m * (480 * m + 55) :=
            Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
          exact ((c1.seq (c2.seq (c3.seq (c4.seq c5)))).mono (by omega)).out (by simp))
      have b5 := clear_spec (w := []) rJ (setR (setR σ rJ (i + 1 + (m - (i + 1)))) rCnJ 0) 0
      have hJ5 : (setR (setR σ rJ (i + 1 + (m - (i + 1)))) rCnJ 0) rJ = m := by
        rw [setR_other _ _ (by decide), setR_same]; omega
      rw [hJ5] at b5
      have hfinJ : setR (setR (setR σ rJ (i + 1 + (m - (i + 1)))) rCnJ 0) rJ 0 = σ := by
        exact setR_loop_restore σ rJ rCnJ _ hσJ hσCnJ
      rw [hfinJ] at b5
      have hmulJ : (m - (i + 1)) * (m * (480 * m + 55) + 80 * m + 43 + 7) ≤ m * (m * (480 * m + 55) + 80 * m + 50) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
      exact ((b1.seq (b2.seq (b3.seq (b4.seq b5)))).mono (by omega)).out (by simp))
  have s3 := clear_spec (w := []) rI (setR (setR ρ rI m) rCn 0) 0
  have hI3 : (setR (setR ρ rI m) rCn 0) rI = m := by rw [setR_other _ _ (by decide), setR_same]
  rw [hI3] at s3
  have hfin : setR (setR (setR ρ rI m) rCn 0) rI 0 = ρ := by
    exact setR_loop_restore ρ rI rCn m hI hCn
  rw [hfin] at s3
  refine ((s1.seq (s2.seq s3)).mono ?_).out ?_
  · rw [show m * (m * (480 * m + 55) + 80 * m + 50) + 80 * m + 43 + 7 = m * (m * (480 * m + 55) + 80 * m + 50) + 80 * m + 50 by omega]; omega
  · rw [encode_symAllCCZ]; simp

end GenFamRM
end FalsifierDSL
end PvsBQP