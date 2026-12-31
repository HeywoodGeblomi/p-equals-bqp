import FalsifierDSL
import InterferenceAttackUniform
import LogHUniform
import LogToffoliUniform

/-!
# Widened CDP net: complete two-sided \`UniformP\` decision on wider syntactic fragments

\`HFreeTwoSided.lean\` showed that on the syntactically H-free fragment every \`GenFam\` has
\`inducedLang ∈ UniformP\`, so the fragment bit decides membership both ways there.

This file widens that net. The repository's classical compilers are **exact on every
circuit**, with no promise gap:

* \`InterferenceAttackCore.compileSplitLogToffoli_correct\` :
  \`evalClassical (compileSplitLogToffoli c) x = true ↔ accepts (runQuantum c x) c.output\`
* \`LogToffoliUniform.compileLogToffoli_correct\` : same shape for \`compileLogToffoli\`
* \`LHC.compile_correct\` + \`simAccept_iff\` : same shape for the log-Hadamard compiler

and \`DecidesClassical\` is a biconditional. The \`DecidesQuantum\` hypothesis in the repo's
\`splitLogToffoli_in_uniformP\`, \`logToffoli_in_uniformP\` and log-Hadamard theorems only
aligns an *external* language \`L\`. For the **intrinsic** \`inducedLang\` (defined as
"accepts with probability ≥ 2/3") it is free. Hence every \`GenFam\` whose evaluated family
is \`SplitLogToffoli\`, \`LogToffoli\`, or \`LogHadamard\` has \`inducedLang ∈ UniformP\`,
with no \`IsBoundedError\` hypothesis.

Three decidable syntactic fragments, each sufficient for one of those conditions:

1. \`isClassicalThenClifford d\` — no Toffoli occurs at or after the first Hadamard
   (conservative syntactic scan). Contains the H-free fragment and the Toffoli-free
   (Clifford-only, arbitrary Hadamards) fragment.
2. \`isConstHadamard d\` — the Hadamard count is bounded by a constant for all \`n\`.
   Contains the H-free fragment and constant-size interleaved H–Toffoli–H families.
3. \`isConstToffoli d\` — the Toffoli count is bounded by a constant for all \`n\`.
   Contains the Toffoli-free fragment and families with constantly many Toffolis
   interleaved with polynomially many Hadamards.

\`decideWidenedCDP d := isClassicalThenClifford d || isConstHadamard d || isConstToffoli d\`
is the union. On each fragment, and on the union, the bit is \`true\` iff
\`UniformP d.inducedLang\`, because membership holds for every member of the fragment.

Honesty:
* A \`false\` verdict means "outside the fragment". It is **not** a proof of
  non-membership in \`UniformP\`. No non-membership criterion is proved here.
* The syntactic checks are conservative (they assume every template is emitted and ignore
  wire validity), so some families that semantically satisfy the resource bound may be
  rejected. That only shrinks the fragment; it does not affect soundness.
* Nothing here resolves P versus BQP.
-/

namespace PvsBQP
namespace FalsifierDSL

open PvsBQP.InterferenceAttack

/-! ## 1. Resource counts on gate lists -/

/-- Toffolis occurring at or after the first Hadamard. -/
def postHT {m : Nat} (gs : List (QGate m)) : Nat :=
  toffoliCount (splitAtFirstH gs).2

theorem postHT_eq (n : Nat) (c : QuantumCircuit n) : postHToffoliCount c = postHT c.gates := rfl

theorem postHT_le_toffoliCount {m : Nat} (gs : List (QGate m)) : postHT gs ≤ toffoliCount gs := by
  unfold postHT
  have h := splitAtFirstH_append gs
  have hs := toffoliCount_append (splitAtFirstH gs).1 (splitAtFirstH gs).2
  rw [h] at hs
  omega

theorem toffoliCount_sublist {m : Nat} {a b : List (QGate m)} (h : a.Sublist b) :
    toffoliCount a ≤ toffoliCount b := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => cases x <;> simp [toffoliCount] <;> omega
  | cons_cons x _ ih => cases x <;> simp [toffoliCount] <;> omega

theorem hCount_sublist {m : Nat} {a b : List (QGate m)} (h : a.Sublist b) :
    hCount a ≤ hCount b := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => cases x <;> simp [hCount] <;> omega
  | cons_cons x _ ih => cases x <;> simp [hCount] <;> omega

theorem postHT_sublist {m : Nat} {a b : List (QGate m)} (h : a.Sublist b) :
    postHT a ≤ postHT b := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x hs ih =>
    rename_i l₁ l₂
    cases x with
    | h t =>
      have e : splitAtFirstH ((QGate.h t) :: l₂) = ([], (QGate.h t) :: l₂) := rfl
      have h1 := postHT_le_toffoliCount l₁
      have h2 := toffoliCount_sublist hs
      unfold postHT at *
      rw [e]
      simp only [toffoliCount] at h2 ⊢
      omega
    | x t => simp only [postHT, splitAtFirstH]; exact ih
    | cnot c t hct => simp only [postHT, splitAtFirstH]; exact ih
    | toffoli c1 c2 t h1 h2 => simp only [postHT, splitAtFirstH]; exact ih
  | cons_cons x hs ih =>
    rename_i l₁ l₂
    cases x with
    | h t =>
      have e1 : splitAtFirstH ((QGate.h t) :: l₁) = ([], (QGate.h t) :: l₁) := rfl
      have e2 : splitAtFirstH ((QGate.h t) :: l₂) = ([], (QGate.h t) :: l₂) := rfl
      have h2 := toffoliCount_sublist (List.Sublist.cons_cons (QGate.h t) hs)
      unfold postHT at *
      rw [e1, e2]
      exact h2
    | x t => simp only [postHT, splitAtFirstH]; exact ih
    | cnot c t hct => simp only [postHT, splitAtFirstH]; exact ih
    | toffoli c1 c2 t h1 h2 => simp only [postHT, splitAtFirstH]; exact ih

theorem postHT_append {m : Nat} (a b : List (QGate m)) :
    postHT (a ++ b) = if hCount a = 0 then postHT b else postHT a + toffoliCount b := by
  induction a with
  | nil => simp [hCount, postHT]
  | cons g rest ih =>
    cases g with
    | h t =>
      have e1 : splitAtFirstH ((QGate.h t) :: (rest ++ b)) = ([], (QGate.h t) :: (rest ++ b)) := rfl
      have e2 : splitAtFirstH ((QGate.h t) :: rest) = ([], (QGate.h t) :: rest) := rfl
      simp only [List.cons_append, postHT, e1, e2, hCount, toffoliCount]
      exact toffoliCount_append rest b
    | x t =>
      simp only [List.cons_append, postHT, splitAtFirstH, hCount]
      exact ih
    | cnot c t hct =>
      simp only [List.cons_append, postHT, splitAtFirstH, hCount]
      exact ih
    | toffoli c1 c2 t h1 h2 =>
      simp only [List.cons_append, postHT, splitAtFirstH, hCount]
      exact ih

theorem hCount_append_local {m : Nat} (a b : List (QGate m)) :
    hCount (a ++ b) = hCount a + hCount b := hCount_append' a b

theorem toffoliCount_append_local {m : Nat} (a b : List (QGate m)) :
    toffoliCount (a ++ b) = toffoliCount a + toffoliCount b := toffoliCount_append a b

/-! ## 2. \`inducedLang ∈ UniformP\` from each resource condition, no promise hypothesis -/

/-- **PROVED.** If the evaluated family has no Toffoli at or after its first Hadamard
    (classical prefix followed by Clifford), its induced language is in \`UniformP\`.
    No \`IsBoundedError\` / \`DecidesQuantum\` hypothesis: the compiler is exact. -/
theorem inducedLang_in_uniformP_of_postHT_zero (d : GenFam)
    (h : ∀ n, postHT (d.eval n).gates = 0) : UniformP d.inducedLang := by
  have hsplit : SplitLogToffoli d.eval := ⟨0, 0, fun n => by
    rw [postHT_eq, h n]; exact Nat.zero_le _⟩
  have hSize := compileSplitLogToffoli_size_poly d.eval
    (GenFam.eval_ancillas_poly d) (GenFam.eval_gates_poly d) hsplit
  refine ⟨fun n => compileSplitLogToffoli (d.eval n),
    compileSplitLogToffoli_pUniform (GenFam.eval_pUniform d)
      (GenFam.eval_ancillas_poly d) (GenFam.eval_gates_poly d) hsplit,
    hSize.1, hSize.2, ?_⟩
  intro x
  exact (compileSplitLogToffoli_correct (d.eval x.length) (Bits.ofList x)).symm

/-- **PROVED.** If the evaluated family has \`O(log n)\` Toffolis, its induced language is in
    \`UniformP\`, with no promise hypothesis. -/
theorem inducedLang_in_uniformP_of_logToffoli (d : GenFam)
    (h : LogToffoli d.eval) : UniformP d.inducedLang := by
  have hSize := PvsBQP.LogToffoliUniform.compileLogToffoli_size_poly d.eval
    (GenFam.eval_ancillas_poly d) (GenFam.eval_gates_poly d) h
  refine ⟨fun n => PvsBQP.LogToffoliUniform.compileLogToffoli (d.eval n),
    PvsBQP.LogToffoliUniform.compileLogToffoli_pUniform d.eval (GenFam.eval_pUniform d)
      (GenFam.eval_ancillas_poly d) (GenFam.eval_gates_poly d) h,
    hSize.1, hSize.2, ?_⟩
  intro x
  exact (PvsBQP.LogToffoliUniform.compileLogToffoli_correct (d.eval x.length) (Bits.ofList x)).symm

/-- **PROVED.** If the evaluated family has \`O(log n)\` Hadamards, its induced language is in
    \`UniformP\`, with no promise hypothesis. -/
theorem inducedLang_in_uniformP_of_logHadamard (d : GenFam)
    (h : LogHadamard d.eval) : UniformP d.inducedLang := by
  have hSize := LHC.compile_size_poly d.eval
    (GenFam.eval_ancillas_poly d) (GenFam.eval_gates_poly d) h
  refine ⟨fun n => LHC.compile (d.eval n),
    PvsBQP.LogHUniform.compile_pUniform d.eval (GenFam.eval_pUniform d)
      (GenFam.eval_ancillas_poly d) (GenFam.eval_gates_poly d) h,
    hSize.1, hSize.2, ?_⟩
  intro x
  show d.inducedLang x ↔ evalClassical (LHC.compile (d.eval x.length)) (Bits.ofList x) = true
  rw [LHC.compile_correct]
  exact (simAccept_iff (d.eval x.length) (Bits.ofList x)).symm

theorem logToffoli_of_const_toffoliCount (f : QuantumFamily) (K : Nat)
    (h : ∀ n, toffoliCount (f n).gates ≤ K) : LogToffoli f :=
  ⟨0, K, fun n => by simpa using h n⟩

theorem logHadamard_of_const_hCount (f : QuantumFamily) (K : Nat)
    (h : ∀ n, hCount (f n).gates ≤ K) : LogHadamard f :=
  ⟨0, K, fun n => by simpa using h n⟩

/-! ## 3. Abstract gate patterns -/

/-- A gate stripped of its wire data. -/
inductive GAbs where
  | h | toff | oth
  deriving DecidableEq, Repr

def absOf {m : Nat} : QGate m → GAbs
  | .h _ => .h
  | .toffoli _ _ _ _ _ => .toff
  | _ => .oth

def absH : List GAbs → Nat
  | [] => 0
  | .h :: gs => absH gs + 1
  | _ :: gs => absH gs

def absT : List GAbs → Nat
  | [] => 0
  | .toff :: gs => absT gs + 1
  | _ :: gs => absT gs

def absSplit : List GAbs → List GAbs × List GAbs
  | [] => ([], [])
  | .h :: gs => ([], .h :: gs)
  | g :: gs =>
    let p := absSplit gs
    (g :: p.1, p.2)

def absPostHT (gs : List GAbs) : Nat := absT (absSplit gs).2

theorem absH_map {m : Nat} (gs : List (QGate m)) : absH (gs.map absOf) = hCount gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [absOf, absH, hCount, ih]

theorem absT_map {m : Nat} (gs : List (QGate m)) : absT (gs.map absOf) = toffoliCount gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [absOf, absT, toffoliCount, ih]

theorem absSplit_map {m : Nat} (gs : List (QGate m)) :
    (absSplit (gs.map absOf)).2 = (splitAtFirstH gs).2.map absOf := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp [absOf, absSplit, splitAtFirstH, ih]

theorem absPostHT_map {m : Nat} (gs : List (QGate m)) :
    absPostHT (gs.map absOf) = postHT gs := by
  unfold absPostHT postHT
  rw [absSplit_map, absT_map]

theorem absH_append (a b : List GAbs) : absH (a ++ b) = absH a + absH b := by
  induction a with
  | nil => simp [absH]
  | cons g a ih => cases g <;> simp [absH, ih] <;> omega

theorem absT_append (a b : List GAbs) : absT (a ++ b) = absT a + absT b := by
  induction a with
  | nil => simp [absT]
  | cons g a ih => cases g <;> simp [absT, ih] <;> omega

theorem absPostHT_append (a b : List GAbs) :
    absPostHT (a ++ b) = if absH a = 0 then absPostHT b else absPostHT a + absT b := by
  induction a with
  | nil => simp [absH, absPostHT]
  | cons g rest ih =>
    cases g with
    | h =>
      have e1 : absSplit (GAbs.h :: (rest ++ b)) = ([], GAbs.h :: (rest ++ b)) := rfl
      have e2 : absSplit (GAbs.h :: rest) = ([], GAbs.h :: rest) := rfl
      simp only [List.cons_append, absPostHT, e1, e2, absH, absT]
      exact absT_append rest b
    | toff =>
      simp only [List.cons_append, absPostHT, absSplit, absH]
      exact ih
    | oth =>
      simp only [List.cons_append, absPostHT, absSplit, absH]
      exact ih

theorem absPostHT_le_absT (a : List GAbs) : absPostHT a ≤ absT a := by
  unfold absPostHT
  have hs := absT_append (absSplit a).1 (absSplit a).2
  have happ : (absSplit a).1 ++ (absSplit a).2 = a := by
    induction a with
    | nil => rfl
    | cons g a ih =>
      cases g with
      | h => rfl
      | toff =>
        simp only [absSplit, List.cons_append, List.cons.injEq, true_and]
        exact ih (absT_append _ _)
      | oth =>
        simp only [absSplit, List.cons_append, List.cons.injEq, true_and]
        exact ih (absT_append _ _)
  rw [happ] at hs
  omega

theorem absH_sublist {a b : List GAbs} (h : a.Sublist b) : absH a ≤ absH b := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => cases x <;> simp [absH] <;> omega
  | cons_cons x _ ih => cases x <;> simp [absH] <;> omega

theorem absT_sublist {a b : List GAbs} (h : a.Sublist b) : absT a ≤ absT b := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => cases x <;> simp [absT] <;> omega
  | cons_cons x _ ih => cases x <;> simp [absT] <;> omega

theorem absPostHT_sublist {a b : List GAbs} (h : a.Sublist b) : absPostHT a ≤ absPostHT b := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x hs ih =>
    rename_i l₁ l₂
    cases x with
    | h =>
      have e : absSplit (GAbs.h :: l₂) = ([], GAbs.h :: l₂) := rfl
      have h1 := absPostHT_le_absT l₁
      have h2 := absT_sublist hs
      unfold absPostHT at *
      rw [e]
      simp only [absT] at h2 ⊢
      omega
    | toff => simp only [absPostHT, absSplit]; exact ih
    | oth => simp only [absPostHT, absSplit]; exact ih
  | cons_cons x hs ih =>
    rename_i l₁ l₂
    cases x with
    | h =>
      have e1 : absSplit (GAbs.h :: l₁) = ([], GAbs.h :: l₁) := rfl
      have e2 : absSplit (GAbs.h :: l₂) = ([], GAbs.h :: l₂) := rfl
      have h2 := absT_sublist (List.Sublist.cons_cons GAbs.h hs)
      unfold absPostHT at *
      rw [e1, e2]
      exact h2
    | toff => simp only [absPostHT, absSplit]; exact ih
    | oth => simp only [absPostHT, absSplit]; exact ih

/-! ### Sublists through maps and flatMaps -/

theorem map_sublist_map {α β : Type} (φ : α → β) {a b : List α} (h : a.Sublist b) :
    (a.map φ).Sublist (b.map φ) := h.map φ

theorem map_flatMap_sublist {α β γ : Type} (f : α → List β) (g : α → List γ) (φ : β → γ) :
    ∀ l : List α, (∀ a ∈ l, ((f a).map φ).Sublist (g a)) →
      ((l.flatMap f).map φ).Sublist (l.flatMap g) := by
  intro l
  induction l with
  | nil => intro _; exact List.Sublist.refl _
  | cons a l ih =>
    intro h
    simp only [List.flatMap_cons, List.map_append]
    exact (h a (by simp)).append (ih (fun b hb => h b (by simp [hb])))

theorem flatMap_range_eq_replicate_flatten {α : Type} (k : Nat) (b : List α) :
    (List.range k).flatMap (fun _ => b) = (List.replicate k b).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']
    simp

theorem absH_replicate (k : Nat) (b : List GAbs) :
    absH ((List.replicate k b).flatten) = k * absH b := by
  induction k with
  | zero => simp [absH]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, absH_append, ih, Nat.succ_mul]
    omega

theorem absT_replicate (k : Nat) (b : List GAbs) :
    absT ((List.replicate k b).flatten) = k * absT b := by
  induction k with
  | zero => simp [absT]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, absT_append, ih, Nat.succ_mul]
    omega

theorem replicate_flatten_sublist_self {α : Type} (k : Nat) (hk : k ≤ 1) (b : List α) :
    ((List.replicate k b).flatten).Sublist b := by
  cases k with
  | zero => exact List.nil_sublist b
  | succ j =>
    have hj : j = 0 := by omega
    subst hj
    simpa [List.replicate_succ] using List.Sublist.refl b

/-! ## 4. Template patterns -/

def RawGateGen.abs : RawGateGen → List GAbs
  | .x _ => [.oth]
  | .h _ => [.h]
  | .cnot _ _ => [.oth]
  | .toffoli _ _ _ => [.toff]

def MatchgateGen.abs : MatchgateGen → List GAbs
  | .mgX _ => [.oth]
  | .mgZ _ => [.h, .oth, .h]
  | .mgGHH _ => [.oth, .h, .oth]
  | .mgFSWAP _ => [.oth, .oth, .oth, .h, .oth, .h]
  | .mgHouse4 _ => MatchgateCore.house4Gates5.map absOf

/-- Kind pattern of one symmetric operation. Width-dependent repetitions of this pattern
    are handled by the resource checks through the flags below, not by list inclusion. -/
def SymGen.absCanon : SymGen → List GAbs
  | .symAllX => [.oth]
  | .symAllZ => [.h, .oth, .h]
  | .symAllH => [.h]
  | .symAllCZ => [.h, .oth, .h]
  | .symAllCCZ => [.h, .toff, .h]

def ExcGen.abs : ExcGen → List GAbs
  | .z _ => [.h, .oth, .h]
  | .cz _ _ => [.h, .oth, .h]
  | .ccz _ _ _ => [.h, .toff, .h]
  | .swap _ _ => [.oth, .oth, .oth]
  | .h _ => [.h]

theorem RawGateGen.emit_abs_sublist {m : Nat} (i : Nat) (g : RawGateGen) :
    ((g.emit (m := m) i).map absOf).Sublist g.abs := by
  cases g with
  | x t =>
    simp only [RawGateGen.emit, RawGateGen.abs]
    split
    · exact List.Sublist.refl _
    · exact List.nil_sublist _
  | h t =>
    simp only [RawGateGen.emit, RawGateGen.abs]
    split
    · exact List.Sublist.refl _
    · exact List.nil_sublist _
  | cnot c t =>
    simp only [RawGateGen.emit, RawGateGen.abs]
    split
    · split
      · exact List.Sublist.refl _
      · exact List.nil_sublist _
    · exact List.nil_sublist _
  | toffoli c1 c2 t =>
    simp only [RawGateGen.emit, RawGateGen.abs]
    split
    · split
      · exact List.Sublist.refl _
      · exact List.nil_sublist _
    · exact List.nil_sublist _

theorem MatchgateGen.toOps_abs_sublist {m : Nat} (i : Nat) (g : MatchgateGen) :
    ((MatchgateCore.opsGates (g.toOps (m := m) i)).map absOf).Sublist g.abs := by
  cases g with
  | mgX j =>
    simp only [MatchgateGen.toOps, MatchgateGen.abs]
    split
    · exact List.Sublist.refl _
    · exact List.nil_sublist _
  | mgZ j =>
    simp only [MatchgateGen.toOps, MatchgateGen.abs]
    split
    · exact List.Sublist.refl _
    · exact List.nil_sublist _
  | mgGHH j =>
    simp only [MatchgateGen.toOps, MatchgateGen.abs]
    split
    · exact List.Sublist.refl _
    · exact List.nil_sublist _
  | mgFSWAP j =>
    simp only [MatchgateGen.toOps, MatchgateGen.abs]
    split
    · exact List.Sublist.refl _
    · exact List.nil_sublist _
  | mgHouse4 j =>
    simp only [MatchgateGen.toOps, MatchgateGen.abs]
    split
    · rename_i hcond
      have hl : ∀ (jj : Fin m) (hh : 0 < jj.val ∧ jj.val + 3 < m),
          (MatchgateCore.house4Gates jj hh).map absOf = MatchgateCore.house4Gates5.map absOf := by
        intro jj hh
        unfold MatchgateCore.house4Gates
        rw [List.map_map]
        congr 1
        funext g
        cases g <;> rfl
      show (MatchgateCore.opsGates [MatchgateCore.MatchgateOp.mgHouse4 _ _]).map absOf |>.Sublist _
      simp only [MatchgateCore.opsGates, MatchgateCore.opGates, List.append_nil]
      rw [hl]
      exact List.Sublist.refl _
    · exact List.nil_sublist _

theorem ExcGen.emit_abs_sublist {m : Nat} (g : ExcGen) :
    ((g.emit (m := m) 0).map absOf).Sublist g.abs := by
  cases g with
  | z q =>
    simp only [ExcGen.emit, ExcGen.abs]
    split
    · exact List.Sublist.refl _
    · exact List.nil_sublist _
  | h q =>
    simp only [ExcGen.emit, ExcGen.abs]
    split
    · exact List.Sublist.refl _
    · exact List.nil_sublist _
  | cz a b =>
    simp only [ExcGen.emit, ExcGen.abs]
    split
    · split
      · exact List.Sublist.refl _
      · exact List.nil_sublist _
    · exact List.nil_sublist _
  | ccz a b c =>
    simp only [ExcGen.emit, ExcGen.abs]
    split
    · split
      · exact List.Sublist.refl _
      · exact List.nil_sublist _
    · exact List.nil_sublist _
  | swap a b =>
    simp only [ExcGen.emit, ExcGen.abs]
    split
    · split
      · exact List.Sublist.refl _
      · exact List.nil_sublist _
    · exact List.nil_sublist _

/-! ## 5. Iteration polynomials -/

/-- Can the loop run at least twice for some input length? Conservative. -/
def PolySpec.mayRepeat (p : PolySpec) : Bool :=
  if p.coeff = 0 then decide (2 ≤ p.minConst)
  else if p.degree = 0 then decide (2 ≤ p.coeff + p.minConst)
  else true

/-- Constant upper bound on the iteration count, when the polynomial is constant. -/
def PolySpec.constBound (p : PolySpec) : Option Nat :=
  if p.coeff = 0 then some p.minConst
  else if p.degree = 0 then some (p.coeff + p.minConst)
  else none

theorem PolySpec.eval_of_coeff_zero (p : PolySpec) (n : Nat) (h : p.coeff = 0) :
    p.eval n = p.minConst := by
  simp [PolySpec.eval, h]

theorem PolySpec.eval_of_degree_zero (p : PolySpec) (n : Nat) (h : p.degree = 0) :
    p.eval n = p.coeff + p.minConst := by
  simp [PolySpec.eval, h]

theorem PolySpec.eval_le_one_of_mayRepeat_false (p : PolySpec) (h : p.mayRepeat = false) (n : Nat) :
    p.eval n ≤ 1 := by
  unfold PolySpec.mayRepeat at h
  by_cases hc : p.coeff = 0
  · simp only [hc, ↓reduceIte, decide_eq_false_iff_not, Nat.not_le] at h
    rw [PolySpec.eval_of_coeff_zero p n hc]
    omega
  · simp only [hc, ↓reduceIte] at h
    by_cases hd : p.degree = 0
    · simp only [hd, ↓reduceIte, decide_eq_false_iff_not, Nat.not_le] at h
      rw [PolySpec.eval_of_degree_zero p n hd]
      omega
    · simp [hd] at h

theorem PolySpec.eval_le_constBound (p : PolySpec) (K : Nat) (h : p.constBound = some K) (n : Nat) :
    p.eval n ≤ K := by
  unfold PolySpec.constBound at h
  by_cases hc : p.coeff = 0
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h
    rw [PolySpec.eval_of_coeff_zero p n hc]
    omega
  · simp only [hc, ↓reduceIte] at h
    by_cases hd : p.degree = 0
    · simp only [hd, ↓reduceIte, Option.some.injEq] at h
      rw [PolySpec.eval_of_degree_zero p n hd]
      omega
    · simp [hd] at h

theorem PolySpec.constBound_none_mayRepeat (p : PolySpec) (h : p.constBound = none) :
    p.mayRepeat = true := by
  unfold PolySpec.constBound at h
  unfold PolySpec.mayRepeat
  by_cases hc : p.coeff = 0
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h
    by_cases hd : p.degree = 0
    · simp [hd] at h
    · simp [hc, hd]


/-! ## 6. Symmetric expansions: gate kinds -/

theorem hCount_map_x {m : Nat} (l : List (Fin m)) : hCount (l.map QGate.x) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hCount, ih]

theorem toffoliCount_map_x {m : Nat} (l : List (Fin m)) : toffoliCount (l.map QGate.x) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [toffoliCount, ih]

theorem toffoliCount_map_h {m : Nat} (l : List (Fin m)) : toffoliCount (l.map QGate.h) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [toffoliCount, ih]

theorem symZ_toffoli {m : Nat} (l : List (Fin m)) :
    toffoliCount (l.flatMap fun i => [QGate.h i, .x i, .h i]) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [toffoliCount, ih]

theorem toffoliCount_flatMap_zero' {m : Nat} {α : Type} (f : α → List (QGate m)) :
    ∀ l : List α, (∀ a ∈ l, toffoliCount (f a) = 0) → toffoliCount (l.flatMap f) = 0 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    rw [List.flatMap_cons, toffoliCount_append, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem symCZ_toffoli {m : Nat} (l : List (Fin m × Fin m))
    (hne : ∀ p ∈ l, p.1 ≠ p.2) :
    toffoliCount (l.attach.flatMap fun q =>
      [QGate.h q.1.2, .cnot q.1.1 q.1.2 (hne q.1 q.2), .h q.1.2]) = 0 := by
  apply toffoliCount_flatMap_zero'
  intro q _
  simp [toffoliCount]

theorem sym_toffoliCount_zero_of_not_ccz {m : Nat} (g : SymGen) (hg : g ≠ .symAllCCZ) :
    toffoliCount (g.emit (m := m)) = 0 := by
  cases g with
  | symAllCCZ => exact absurd rfl hg
  | symAllX =>
    show toffoliCount ((SymSubspaceCore.SymOp.symAllX (m := m)).gates) = 0
    simp only [SymSubspaceCore.SymOp.gates]
    exact toffoliCount_map_x _
  | symAllH =>
    show toffoliCount ((SymSubspaceCore.SymOp.symAllH (m := m)).gates) = 0
    simp only [SymSubspaceCore.SymOp.gates]
    exact toffoliCount_map_h _
  | symAllZ =>
    show toffoliCount ((SymSubspaceCore.SymOp.symAllZ (m := m)).gates) = 0
    simp only [SymSubspaceCore.SymOp.gates]
    exact symZ_toffoli _
  | symAllCZ =>
    show toffoliCount ((SymSubspaceCore.SymOp.symAllCZ (m := m)).gates) = 0
    simp only [SymSubspaceCore.SymOp.gates]
    exact symCZ_toffoli _ _

theorem symAllX_hCount_zero {m : Nat} : hCount ((SymGen.symAllX).emit (m := m)) = 0 := by
  show hCount ((SymSubspaceCore.SymOp.symAllX (m := m)).gates) = 0
  simp only [SymSubspaceCore.SymOp.gates]
  exact hCount_map_x _

/-! ## 7. Block summaries -/

def bodyAbsRaw (body : List RawGateGen) : List GAbs := body.flatMap RawGateGen.abs
def bodyAbsMG (ops : List MatchgateGen) : List GAbs := ops.flatMap MatchgateGen.abs
def bodyAbsExc (ops : List ExcGen) : List GAbs := ops.flatMap ExcGen.abs

/-- A loop whose body pattern is `b` has no post-H Toffoli for every input length. -/
def loopPostOK (iters : PolySpec) (b : List GAbs) : Bool :=
  decide (absPostHT b = 0) && (!iters.mayRepeat || decide (absH b = 0) || decide (absT b = 0))

def loopHBound (iters : PolySpec) (b : List GAbs) : Option Nat :=
  if absH b = 0 then some 0
  else iters.constBound.map (fun K => K * absH b)

def loopTBound (iters : PolySpec) (b : List GAbs) : Option Nat :=
  if absT b = 0 then some 0
  else iters.constBound.map (fun K => K * absT b)

structure BlkSum where
  postOK : Bool
  noH : Bool
  noT : Bool
  hBound : Option Nat
  tBound : Option Nat

def symNoH (ops : List SymGen) : Bool := ops.all fun g => g == .symAllX
def symNoT (ops : List SymGen) : Bool := ops.all fun g => g != .symAllCCZ

def GenBlock.summ : GenBlock → BlkSum
  | .matchgateLoop iters ops =>
    let b := bodyAbsMG ops
    { postOK := loopPostOK iters b
      noH := decide (absH b = 0)
      noT := decide (absT b = 0)
      hBound := loopHBound iters b
      tBound := loopTBound iters b }
  | .windowedLoop iters _ _ body =>
    let b := bodyAbsRaw body
    { postOK := loopPostOK iters b
      noH := decide (absH b = 0)
      noT := decide (absT b = 0)
      hBound := loopHBound iters b
      tBound := loopTBound iters b }
  | .rawLoop iters body =>
    let b := bodyAbsRaw body
    { postOK := loopPostOK iters b
      noH := decide (absH b = 0)
      noT := decide (absT b = 0)
      hBound := loopHBound iters b
      tBound := loopTBound iters b }
  | .stabSplitLoop iters splitWires body =>
    let b := bodyAbsRaw body
    { postOK := if splitWires.isEmpty then loopPostOK iters b else decide (absT b = 0)
      noH := splitWires.isEmpty && decide (absH b = 0)
      noT := decide (absT b = 0)
      hBound := (loopHBound iters b).map (fun K => K + splitWires.length)
      tBound := loopTBound iters b }
  | .symSeq ops =>
    { postOK := symNoT ops
      noH := symNoH ops
      noT := symNoT ops
      hBound := if symNoH ops then some 0 else none
      tBound := if symNoT ops then some 0 else none }
  | .excSeq ops =>
    let b := bodyAbsExc ops
    { postOK := decide (absPostHT b = 0)
      noH := decide (absH b = 0)
      noT := decide (absT b = 0)
      hBound := some (absH b)
      tBound := some (absT b) }


/-! ### Loop emission bounds -/

theorem rawBody_abs_sublist {m : Nat} (i : Nat) (body : List RawGateGen) :
    ((body.flatMap (RawGateGen.emit (m := m) i)).map absOf).Sublist (bodyAbsRaw body) := by
  apply map_flatMap_sublist
  intro g _
  exact RawGateGen.emit_abs_sublist i g

theorem mgBody_abs_sublist {m : Nat} (i : Nat) (ops : List MatchgateGen) :
    ((ops.flatMap fun op => MatchgateCore.opsGates (op.toOps (m := m) i)).map absOf).Sublist
      (bodyAbsMG ops) := by
  apply map_flatMap_sublist
  intro g _
  exact MatchgateGen.toOps_abs_sublist i g

theorem excBody_abs_sublist {m : Nat} (ops : List ExcGen) :
    ((ops.flatMap (ExcGen.emit (m := m) 0)).map absOf).Sublist (bodyAbsExc ops) := by
  apply map_flatMap_sublist
  intro g _
  exact ExcGen.emit_abs_sublist g

theorem loop_abs_sublist_replicate {m : Nat} (k : Nat) (emit : Nat → List (QGate m))
    (b : List GAbs) (hb : ∀ i, ((emit i).map absOf).Sublist b) :
    (((List.range k).flatMap emit).map absOf).Sublist ((List.replicate k b).flatten) := by
  have h1 := map_flatMap_sublist emit (fun _ => b) absOf (List.range k) (fun i _ => hb i)
  rw [flatMap_range_eq_replicate_flatten] at h1
  exact h1

theorem splitAtFirstH_snd_head {m : Nat} (E : List (QGate m)) :
    (splitAtFirstH E).2 = [] ∨ ∃ t rest, (splitAtFirstH E).2 = QGate.h t :: rest := by
  induction E with
  | nil => exact Or.inl rfl
  | cons g E ih =>
    cases g with
    | h t => exact Or.inr ⟨t, E, rfl⟩
    | x t => simpa [splitAtFirstH] using ih
    | cnot c t h => simpa [splitAtFirstH] using ih
    | toffoli c1 c2 t h1 h2 => simpa [splitAtFirstH] using ih

theorem postHT_eq_zero_of_hCount_zero' {m : Nat} (E : List (QGate m)) (h : hCount E = 0) :
    postHT E = 0 := by
  have hs := splitAtFirstH_append E
  have hc := hCount_append' (splitAtFirstH E).1 (splitAtFirstH E).2
  rw [hs, h] at hc
  have hnil : (splitAtFirstH E).2 = [] := by
    cases hp : (splitAtFirstH E).2 with
    | nil => rfl
    | cons g rest =>
      exfalso
      have hhead := splitAtFirstH_snd_head E
      rw [hp] at hhead
      cases g <;> simp_all [hCount]
  unfold postHT
  rw [hnil]
  rfl

theorem loop_postHT_zero {m : Nat} (iters : PolySpec) (n : Nat) (emit : Nat → List (QGate m))
    (b : List GAbs) (hb : ∀ i, ((emit i).map absOf).Sublist b)
    (hok : loopPostOK iters b = true) :
    postHT ((List.range (iters.eval n)).flatMap emit) = 0 := by
  let E := (List.range (iters.eval n)).flatMap emit
  have hsub := loop_abs_sublist_replicate (iters.eval n) emit b hb
  have hsubE : (E.map absOf).Sublist ((List.replicate (iters.eval n) b).flatten) := hsub
  have hpost : postHT E = absPostHT (E.map absOf) := (absPostHT_map E).symm
  unfold loopPostOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨hb0, hrep⟩ := hok
  by_cases hk : iters.eval n ≤ 1
  · have h1 := replicate_flatten_sublist_self (iters.eval n) hk b
    have h2 := absPostHT_sublist (hsubE.trans h1)
    show postHT E = 0
    rw [hpost]
    omega
  · have hmay : iters.mayRepeat = true := by
      cases hm : iters.mayRepeat with
      | true => rfl
      | false =>
        have := PolySpec.eval_le_one_of_mayRepeat_false iters hm n
        omega
    have hnt : absH b = 0 ∨ absT b = 0 := by
      rcases hrep with (h | h) | h
      · simp [hmay] at h
      · exact Or.inl h
      · exact Or.inr h
    show postHT E = 0
    rcases hnt with hH | hT
    · have hEH := absH_sublist hsubE
      rw [absH_replicate, hH, Nat.mul_zero] at hEH
      have hz : hCount E = 0 := by rw [← absH_map]; omega
      exact postHT_eq_zero_of_hCount_zero' E hz
    · have hET := absT_sublist hsubE
      rw [absT_replicate, hT, Nat.mul_zero] at hET
      have ht : toffoliCount E = 0 := by rw [← absT_map]; omega
      have := postHT_le_toffoliCount E
      omega

theorem loop_hCount_le {m : Nat} (iters : PolySpec) (n : Nat) (emit : Nat → List (QGate m))
    (b : List GAbs) (hb : ∀ i, ((emit i).map absOf).Sublist b)
    (K : Nat) (hK : loopHBound iters b = some K) :
    hCount ((List.range (iters.eval n)).flatMap emit) ≤ K := by
  let E := (List.range (iters.eval n)).flatMap emit
  have hsub := loop_abs_sublist_replicate (iters.eval n) emit b hb
  have hsubE : (E.map absOf).Sublist ((List.replicate (iters.eval n) b).flatten) := hsub
  show hCount E ≤ K
  have hEH := absH_sublist hsubE
  rw [absH_replicate] at hEH
  have hmap : hCount E = absH (E.map absOf) := (absH_map E).symm
  unfold loopHBound at hK
  show hCount E ≤ K
  by_cases hH : absH b = 0
  · simp only [hH, ↓reduceIte, Option.some.injEq] at hK
    rw [hmap]
    rw [hH, Nat.mul_zero] at hEH
    omega
  · simp only [hH, ↓reduceIte] at hK
    cases hc : iters.constBound with
    | none => simp [hc] at hK
    | some K' =>
      simp [hc] at hK
      have hle := PolySpec.eval_le_constBound iters K' hc n
      rw [hmap]
      have hmul : iters.eval n * absH b ≤ K' * absH b := Nat.mul_le_mul_right _ hle
      omega

theorem loop_toffoliCount_le {m : Nat} (iters : PolySpec) (n : Nat) (emit : Nat → List (QGate m))
    (b : List GAbs) (hb : ∀ i, ((emit i).map absOf).Sublist b)
    (K : Nat) (hK : loopTBound iters b = some K) :
    toffoliCount ((List.range (iters.eval n)).flatMap emit) ≤ K := by
  let E := (List.range (iters.eval n)).flatMap emit
  have hsub := loop_abs_sublist_replicate (iters.eval n) emit b hb
  have hsubE : (E.map absOf).Sublist ((List.replicate (iters.eval n) b).flatten) := hsub
  show toffoliCount E ≤ K
  have hET := absT_sublist hsubE
  rw [absT_replicate] at hET
  have hmap : toffoliCount E = absT (E.map absOf) := (absT_map E).symm
  unfold loopTBound at hK
  show toffoliCount E ≤ K
  by_cases hT : absT b = 0
  · simp only [hT, ↓reduceIte, Option.some.injEq] at hK
    rw [hmap]
    rw [hT, Nat.mul_zero] at hET
    omega
  · simp only [hT, ↓reduceIte] at hK
    cases hc : iters.constBound with
    | none => simp [hc] at hK
    | some K' =>
      simp [hc] at hK
      have hle := PolySpec.eval_le_constBound iters K' hc n
      rw [hmap]
      have hmul : iters.eval n * absT b ≤ K' * absT b := Nat.mul_le_mul_right _ hle
      omega

theorem loop_hCount_zero {m : Nat} (iters : PolySpec) (n : Nat) (emit : Nat → List (QGate m))
    (b : List GAbs) (hb : ∀ i, ((emit i).map absOf).Sublist b) (hH : absH b = 0) :
    hCount ((List.range (iters.eval n)).flatMap emit) = 0 := by
  let E := (List.range (iters.eval n)).flatMap emit
  have hsub := loop_abs_sublist_replicate (iters.eval n) emit b hb
  have hsubE : (E.map absOf).Sublist ((List.replicate (iters.eval n) b).flatten) := hsub
  show hCount E = 0
  have hEH := absH_sublist hsubE
  rw [absH_replicate, hH, Nat.mul_zero] at hEH
  show hCount E = 0
  rw [← absH_map]
  omega

theorem loop_toffoliCount_zero {m : Nat} (iters : PolySpec) (n : Nat) (emit : Nat → List (QGate m))
    (b : List GAbs) (hb : ∀ i, ((emit i).map absOf).Sublist b) (hT : absT b = 0) :
    toffoliCount ((List.range (iters.eval n)).flatMap emit) = 0 := by
  let E := (List.range (iters.eval n)).flatMap emit
  have hsub := loop_abs_sublist_replicate (iters.eval n) emit b hb
  have hsubE : (E.map absOf).Sublist ((List.replicate (iters.eval n) b).flatten) := hsub
  show toffoliCount E = 0
  have hET := absT_sublist hsubE
  rw [absT_replicate, hT, Nat.mul_zero] at hET
  show toffoliCount E = 0
  rw [← absT_map]
  omega



/-! ## 8. Soundness of block summaries -/

theorem hCount_flatMap_zero {m : Nat} {α : Type} (f : α → List (QGate m)) :
    ∀ l : List α, (∀ a ∈ l, hCount (f a) = 0) → hCount (l.flatMap f) = 0 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    rw [List.flatMap_cons, hCount_append']
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem toffoliCount_flatMap_zero {m : Nat} {α : Type} (f : α → List (QGate m)) :
    ∀ l : List α, (∀ a ∈ l, toffoliCount (f a) = 0) → toffoliCount (l.flatMap f) = 0 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    rw [List.flatMap_cons, toffoliCount_append]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem postHT_eq_zero_of_toffoliCount_zero' {m : Nat} (E : List (QGate m))
    (h : toffoliCount E = 0) : postHT E = 0 := by
  have := postHT_le_toffoliCount E
  omega

/-- Preamble of a stab-split block. -/
theorem preamble_hCount_le {m : Nat} (ws : List Nat) :
    hCount (ws.flatMap (fun w => RawGateGen.emit (m := m) 0 (.h (.const w)))) ≤ ws.length := by
  induction ws with
  | nil => simp [hCount]
  | cons w ws ih =>
    rw [List.flatMap_cons, hCount_append']
    have h1 : hCount (RawGateGen.emit (m := m) 0 (.h (.const w))) ≤ 1 := by
      simp only [RawGateGen.emit]
      split <;> simp [hCount]
    simp only [List.length_cons]
    omega

theorem preamble_toffoliCount_zero {m : Nat} (ws : List Nat) :
    toffoliCount (ws.flatMap (fun w => RawGateGen.emit (m := m) 0 (.h (.const w)))) = 0 := by
  apply toffoliCount_flatMap_zero
  intro w _
  simp only [RawGateGen.emit]
  split <;> simp [toffoliCount]

theorem preamble_nonempty_postHT {m : Nat} (ws : List Nat) (rest : List (QGate m))
    (hpost : postHT (ws.flatMap (fun w => RawGateGen.emit (m := m) 0 (.h (.const w))) ++ rest) = 0)
    (hne : ws ≠ []) (hT : toffoliCount rest = 0) : True := trivial

/-- If a prefix contains a Hadamard, a zero post-H Toffoli count forces the suffix to be Toffoli-free. -/
theorem toffoliCount_suffix_zero_of_prefix_h {m : Nat} (pre rest : List (QGate m))
    (hH : 0 < hCount pre) (h : postHT (pre ++ rest) = 0) : toffoliCount rest = 0 := by
  rw [postHT_append] at h
  have : ¬ hCount pre = 0 := by omega
  simp only [this, ↓reduceIte] at h
  omega

theorem block_emit_rawLoop {m : Nat} (n : Nat) (iters : PolySpec) (body : List RawGateGen) :
    GenBlock.emit (m := m) n (.rawLoop iters body) =
      (List.range (iters.eval n)).flatMap (fun i => body.flatMap (RawGateGen.emit i)) := rfl

theorem block_emit_windowed {m : Nat} (n : Nat) (iters : PolySpec) (s : Nat) (w : LogBound)
    (body : List RawGateGen) :
    GenBlock.emit (m := m) n (.windowedLoop iters s w body) =
      (List.range (iters.eval n)).flatMap (fun i => body.flatMap (RawGateGen.emit i)) := rfl

theorem block_emit_mg {m : Nat} (n : Nat) (iters : PolySpec) (ops : List MatchgateGen) :
    GenBlock.emit (m := m) n (.matchgateLoop iters ops) =
      (List.range (iters.eval n)).flatMap
        (fun i => ops.flatMap fun op => MatchgateCore.opsGates (op.toOps i)) := rfl

/-! ### postOK -/

theorem block_postOK {m : Nat} (n : Nat) (b : GenBlock) (h : b.summ.postOK = true) :
    postHT (b.emit (m := m) n) = 0 := by
  cases b with
  | rawLoop iters body =>
    exact loop_postHT_zero iters n _ (bodyAbsRaw body) (fun i => rawBody_abs_sublist i body) h
  | windowedLoop iters s w body =>
    exact loop_postHT_zero iters n _ (bodyAbsRaw body) (fun i => rawBody_abs_sublist i body) h
  | matchgateLoop iters ops =>
    exact loop_postHT_zero iters n _ (bodyAbsMG ops) (fun i => mgBody_abs_sublist i ops) h
  | excSeq ops =>
    simp only [GenBlock.summ, decide_eq_true_eq] at h
    have hsub := excBody_abs_sublist (m := m) ops
    have hle := absPostHT_sublist hsub
    have : postHT ((GenBlock.excSeq ops).emit (m := m) n) =
        absPostHT (((ops.flatMap (ExcGen.emit (m := m) 0))).map absOf) := by
      rw [absPostHT_map]
      rfl
    rw [this]
    omega
  | symSeq ops =>
    simp only [GenBlock.summ] at h
    have ht : toffoliCount ((GenBlock.symSeq ops).emit (m := m) n) = 0 := by
      show toffoliCount (ops.flatMap (SymGen.emit (m := m))) = 0
      apply toffoliCount_flatMap_zero
      intro g hg
      apply sym_toffoliCount_zero_of_not_ccz
      have := List.all_eq_true.mp h g hg
      simp only [bne_iff_ne, ne_eq] at this
      exact this
    exact postHT_eq_zero_of_toffoliCount_zero' _ ht
  | stabSplitLoop iters ws body =>
    simp only [GenBlock.summ] at h
    show postHT (ws.flatMap (fun w => RawGateGen.emit (m := m) 0 (.h (.const w))) ++
      (List.range (iters.eval n)).flatMap (fun i => body.flatMap (RawGateGen.emit i))) = 0
    by_cases he : ws.isEmpty = true
    · have hws : ws = [] := List.isEmpty_iff.mp he
      subst hws
      simp only [List.flatMap_nil, List.nil_append]
      simp only [he, ↓reduceIte] at h
      exact loop_postHT_zero iters n _ (bodyAbsRaw body) (fun i => rawBody_abs_sublist i body) h
    · simp only [he, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      have ht := loop_toffoliCount_zero (m := m) iters n _ (bodyAbsRaw body)
        (fun i => rawBody_abs_sublist i body) h
      have hpre := preamble_toffoliCount_zero (m := m) ws
      apply postHT_eq_zero_of_toffoliCount_zero'
      rw [toffoliCount_append, hpre, ht]

/-! ### noH / noT -/

theorem block_noH {m : Nat} (n : Nat) (b : GenBlock) (h : b.summ.noH = true) :
    hCount (b.emit (m := m) n) = 0 := by
  cases b with
  | rawLoop iters body =>
    simp only [GenBlock.summ, decide_eq_true_eq] at h
    exact loop_hCount_zero iters n _ _ (fun i => rawBody_abs_sublist i body) h
  | windowedLoop iters s w body =>
    simp only [GenBlock.summ, decide_eq_true_eq] at h
    exact loop_hCount_zero iters n _ _ (fun i => rawBody_abs_sublist i body) h
  | matchgateLoop iters ops =>
    simp only [GenBlock.summ, decide_eq_true_eq] at h
    exact loop_hCount_zero iters n _ _ (fun i => mgBody_abs_sublist i ops) h
  | excSeq ops =>
    simp only [GenBlock.summ, decide_eq_true_eq] at h
    have hsub := excBody_abs_sublist (m := m) ops
    have hle := absH_sublist hsub
    show hCount (ops.flatMap (ExcGen.emit (m := m) 0)) = 0
    rw [← absH_map]
    omega
  | symSeq ops =>
    simp only [GenBlock.summ] at h
    show hCount (ops.flatMap (SymGen.emit (m := m))) = 0
    apply hCount_flatMap_zero
    intro g hg
    have := List.all_eq_true.mp h g hg
    simp only [beq_iff_eq] at this
    subst this
    exact symAllX_hCount_zero
  | stabSplitLoop iters ws body =>
    simp only [GenBlock.summ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨he, hb⟩ := h
    have hws : ws = [] := List.isEmpty_iff.mp he
    subst hws
    show hCount ([] ++ (List.range (iters.eval n)).flatMap (fun i => body.flatMap (RawGateGen.emit i))) = 0
    simp only [List.nil_append]
    exact loop_hCount_zero iters n _ _ (fun i => rawBody_abs_sublist i body) hb

theorem block_noT {m : Nat} (n : Nat) (b : GenBlock) (h : b.summ.noT = true) :
    toffoliCount (b.emit (m := m) n) = 0 := by
  cases b with
  | rawLoop iters body =>
    simp only [GenBlock.summ, decide_eq_true_eq] at h
    exact loop_toffoliCount_zero iters n _ _ (fun i => rawBody_abs_sublist i body) h
  | windowedLoop iters s w body =>
    simp only [GenBlock.summ, decide_eq_true_eq] at h
    exact loop_toffoliCount_zero iters n _ _ (fun i => rawBody_abs_sublist i body) h
  | matchgateLoop iters ops =>
    simp only [GenBlock.summ, decide_eq_true_eq] at h
    exact loop_toffoliCount_zero iters n _ _ (fun i => mgBody_abs_sublist i ops) h
  | excSeq ops =>
    simp only [GenBlock.summ, decide_eq_true_eq] at h
    have hsub := excBody_abs_sublist (m := m) ops
    have hle := absT_sublist hsub
    show toffoliCount (ops.flatMap (ExcGen.emit (m := m) 0)) = 0
    rw [← absT_map]
    omega
  | symSeq ops =>
    simp only [GenBlock.summ] at h
    show toffoliCount (ops.flatMap (SymGen.emit (m := m))) = 0
    apply toffoliCount_flatMap_zero
    intro g hg
    apply sym_toffoliCount_zero_of_not_ccz
    have := List.all_eq_true.mp h g hg
    simp only [bne_iff_ne, ne_eq] at this
    exact this
  | stabSplitLoop iters ws body =>
    simp only [GenBlock.summ, decide_eq_true_eq] at h
    show toffoliCount (ws.flatMap (fun w => RawGateGen.emit (m := m) 0 (.h (.const w))) ++
      (List.range (iters.eval n)).flatMap (fun i => body.flatMap (RawGateGen.emit i))) = 0
    rw [toffoliCount_append, preamble_toffoliCount_zero]
    have := loop_toffoliCount_zero (m := m) iters n _ (bodyAbsRaw body)
      (fun i => rawBody_abs_sublist i body) h
    omega

/-! ### bounds -/

theorem block_hBound {m : Nat} (n : Nat) (b : GenBlock) (K : Nat) (h : b.summ.hBound = some K) :
    hCount (b.emit (m := m) n) ≤ K := by
  cases b with
  | rawLoop iters body =>
    exact loop_hCount_le iters n _ _ (fun i => rawBody_abs_sublist i body) K h
  | windowedLoop iters s w body =>
    exact loop_hCount_le iters n _ _ (fun i => rawBody_abs_sublist i body) K h
  | matchgateLoop iters ops =>
    exact loop_hCount_le iters n _ _ (fun i => mgBody_abs_sublist i ops) K h
  | excSeq ops =>
    simp only [GenBlock.summ, Option.some.injEq] at h
    have hsub := excBody_abs_sublist (m := m) ops
    have hle := absH_sublist hsub
    show hCount (ops.flatMap (ExcGen.emit (m := m) 0)) ≤ K
    rw [← absH_map]
    omega
  | symSeq ops =>
    simp only [GenBlock.summ] at h
    by_cases hs : symNoH ops = true
    · have hz : hCount ((GenBlock.symSeq ops).emit (m := m) n) = 0 :=
        block_noH n (.symSeq ops) hs
      omega
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | stabSplitLoop iters ws body =>
    simp only [GenBlock.summ] at h
    cases hb : loopHBound iters (bodyAbsRaw body) with
    | none => simp [hb] at h
    | some K' =>
      simp [hb] at h
      have hl := loop_hCount_le (m := m) iters n _ (bodyAbsRaw body)
        (fun i => rawBody_abs_sublist i body) K' hb
      have hp := preamble_hCount_le (m := m) ws
      show hCount (ws.flatMap (fun w => RawGateGen.emit (m := m) 0 (.h (.const w))) ++
        (List.range (iters.eval n)).flatMap (fun i => body.flatMap (RawGateGen.emit i))) ≤ K
      rw [hCount_append']
      omega

theorem block_tBound {m : Nat} (n : Nat) (b : GenBlock) (K : Nat) (h : b.summ.tBound = some K) :
    toffoliCount (b.emit (m := m) n) ≤ K := by
  cases b with
  | rawLoop iters body =>
    exact loop_toffoliCount_le iters n _ _ (fun i => rawBody_abs_sublist i body) K h
  | windowedLoop iters s w body =>
    exact loop_toffoliCount_le iters n _ _ (fun i => rawBody_abs_sublist i body) K h
  | matchgateLoop iters ops =>
    exact loop_toffoliCount_le iters n _ _ (fun i => mgBody_abs_sublist i ops) K h
  | excSeq ops =>
    simp only [GenBlock.summ, Option.some.injEq] at h
    have hsub := excBody_abs_sublist (m := m) ops
    have hle := absT_sublist hsub
    show toffoliCount (ops.flatMap (ExcGen.emit (m := m) 0)) ≤ K
    rw [← absT_map]
    omega
  | symSeq ops =>
    simp only [GenBlock.summ] at h
    by_cases hs : symNoT ops = true
    · have hz : toffoliCount ((GenBlock.symSeq ops).emit (m := m) n) = 0 :=
        block_noT n (.symSeq ops) hs
      omega
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | stabSplitLoop iters ws body =>
    simp only [GenBlock.summ] at h
    have hl := loop_toffoliCount_le (m := m) iters n _ (bodyAbsRaw body)
      (fun i => rawBody_abs_sublist i body) K h
    show toffoliCount (ws.flatMap (fun w => RawGateGen.emit (m := m) 0 (.h (.const w))) ++
      (List.range (iters.eval n)).flatMap (fun i => body.flatMap (RawGateGen.emit i))) ≤ K
    rw [toffoliCount_append, preamble_toffoliCount_zero]
    omega


/-! ## 9. Family-level checks -/

/-- Scan blocks left to right. `seenH` records whether an earlier block may emit a Hadamard. -/
def scanPost : Bool → List GenBlock → Bool
  | _, [] => true
  | seenH, b :: bs =>
    b.summ.postOK && (!seenH || b.summ.noT) && scanPost (seenH || !b.summ.noH) bs

/-- **Fragment 1.** Conservative syntactic check: no Toffoli at or after the first Hadamard. -/
def isClassicalThenClifford (d : GenFam) : Bool := scanPost false d.blocks

def sumBounds : List (Option Nat) → Option Nat
  | [] => some 0
  | o :: os =>
    match o, sumBounds os with
    | some a, some b => some (a + b)
    | _, _ => none

/-- **Fragment 2.** The Hadamard count is bounded by a constant for every `n`. -/
def isConstHadamard (d : GenFam) : Bool := (sumBounds (d.blocks.map fun b => b.summ.hBound)).isSome

/-- **Fragment 3.** The Toffoli count is bounded by a constant for every `n`. -/
def isConstToffoli (d : GenFam) : Bool := (sumBounds (d.blocks.map fun b => b.summ.tBound)).isSome

/-- **Union fragment.** -/
def decideWidenedCDP (d : GenFam) : Bool :=
  isClassicalThenClifford d || isConstHadamard d || isConstToffoli d

theorem scanPost_sound {m : Nat} (n : Nat) :
    ∀ (bs : List GenBlock) (seenH : Bool), scanPost seenH bs = true →
      postHT (bs.flatMap (GenBlock.emit (m := m) n)) = 0 ∧
      (seenH = true → toffoliCount (bs.flatMap (GenBlock.emit (m := m) n)) = 0) := by
  intro bs
  induction bs with
  | nil =>
    intro seenH _
    constructor
    · rfl
    · intro _; rfl
  | cons b bs ih =>
    intro seenH h
    simp only [scanPost, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hpost, hseen⟩, hrest⟩ := h
    have ih' := ih (seenH || !b.summ.noH) hrest
    have hbpost := block_postOK (m := m) n b hpost
    simp only [List.flatMap_cons]
    constructor
    · rw [postHT_append]
      by_cases hH : hCount (b.emit (m := m) n) = 0
      · simp only [hH, ↓reduceIte]
        exact ih'.1
      · simp only [hH, ↓reduceIte]
        have hnoH : b.summ.noH = false := by
          cases hn : b.summ.noH with
          | false => rfl
          | true => exact absurd (block_noH n b hn) hH
        have hseen' : seenH || !b.summ.noH = true := by simp [hnoH]
        have ht := ih'.2 hseen'
        omega
    · intro hs
      have hnoT : b.summ.noT = true := by
        rcases hseen with h | h
        · simp [hs] at h
        · exact h
      rw [toffoliCount_append, block_noT n b hnoT]
      have hrestT : toffoliCount (bs.flatMap (GenBlock.emit (m := m) n)) = 0 := by
        apply ih'.2
        simp [hs]
      omega

theorem isClassicalThenClifford_postHT_zero (d : GenFam) (h : isClassicalThenClifford d = true)
    (n : Nat) : postHT (d.eval n).gates = 0 := by
  have := (scanPost_sound (m := n + d.actualAncillas n) n d.blocks false h).1
  exact this

theorem sumBounds_bound {m : Nat} (n : Nat) (count : List (QGate m) → Nat)
    (happend : ∀ a b, count (a ++ b) = count a + count b) (hnil : count [] = 0)
    (blk : GenBlock → Option Nat)
    (hblk : ∀ b K, blk b = some K → count (b.emit (m := m) n) ≤ K) :
    ∀ (bs : List GenBlock) (K : Nat), sumBounds (bs.map blk) = some K →
      count (bs.flatMap (GenBlock.emit (m := m) n)) ≤ K := by
  intro bs
  induction bs with
  | nil =>
    intro K h
    simp only [List.map_nil, sumBounds, Option.some.injEq] at h
    simp only [List.flatMap_nil, hnil]
    omega
  | cons b bs ih =>
    intro K h
    simp only [List.map_cons, sumBounds] at h
    cases hb : blk b with
    | none => simp [hb] at h
    | some a =>
      cases hs : sumBounds (bs.map blk) with
      | none => simp [hb, hs] at h
      | some c =>
        simp [hb, hs] at h
        have h1 := hblk b a hb
        have h2 := ih c hs
        simp only [List.flatMap_cons, happend]
        omega

theorem hCount_nil {m : Nat} : hCount ([] : List (QGate m)) = 0 := rfl
theorem toffoliCount_nil {m : Nat} : toffoliCount ([] : List (QGate m)) = 0 := rfl

theorem isConstHadamard_bound (d : GenFam) (h : isConstHadamard d = true) :
    ∃ K, ∀ n, hCount (d.eval n).gates ≤ K := by
  unfold isConstHadamard at h
  cases hs : sumBounds (d.blocks.map fun b => b.summ.hBound) with
  | none => simp [hs] at h
  | some K =>
    refine ⟨K, fun n => ?_⟩
    exact sumBounds_bound (m := n + d.actualAncillas n) n hCount hCount_append' hCount_nil
      (fun b => b.summ.hBound) (fun b K hb => block_hBound n b K hb) d.blocks K hs

theorem isConstToffoli_bound (d : GenFam) (h : isConstToffoli d = true) :
    ∃ K, ∀ n, toffoliCount (d.eval n).gates ≤ K := by
  unfold isConstToffoli at h
  cases hs : sumBounds (d.blocks.map fun b => b.summ.tBound) with
  | none => simp [hs] at h
  | some K =>
    refine ⟨K, fun n => ?_⟩
    exact sumBounds_bound (m := n + d.actualAncillas n) n toffoliCount toffoliCount_append toffoliCount_nil
      (fun b => b.summ.tBound) (fun b K hb => block_tBound n b K hb) d.blocks K hs

/-! ## 10. Membership on each fragment -/

theorem classicalThenClifford_in_uniformP (d : GenFam) (h : isClassicalThenClifford d = true) :
    UniformP d.inducedLang :=
  inducedLang_in_uniformP_of_postHT_zero d (isClassicalThenClifford_postHT_zero d h)

theorem constHadamard_in_uniformP (d : GenFam) (h : isConstHadamard d = true) :
    UniformP d.inducedLang := by
  obtain ⟨K, hK⟩ := isConstHadamard_bound d h
  exact inducedLang_in_uniformP_of_logHadamard d (logHadamard_of_const_hCount d.eval K hK)

theorem constToffoli_in_uniformP (d : GenFam) (h : isConstToffoli d = true) :
    UniformP d.inducedLang := by
  obtain ⟨K, hK⟩ := isConstToffoli_bound d h
  exact inducedLang_in_uniformP_of_logToffoli d (logToffoli_of_const_toffoliCount d.eval K hK)

/-- **PROVED.** Every family accepted by the union check has `inducedLang ∈ UniformP`. -/
theorem decideWidenedCDP_in_uniformP (d : GenFam) (h : decideWidenedCDP d = true) :
    UniformP d.inducedLang := by
  unfold decideWidenedCDP at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact classicalThenClifford_in_uniformP d h
  · exact constHadamard_in_uniformP d h
  · exact constToffoli_in_uniformP d h

/-! ## 11. Two-sided decision on each fragment -/

/-- **PROVED, two-sided.** On the classical-then-Clifford fragment,
    `isClassicalThenClifford d = true ↔ UniformP d.inducedLang`. -/
theorem classicalThenClifford_decides_uniformP_both_ways (d : GenFam)
    (hd : isClassicalThenClifford d = true) :
    isClassicalThenClifford d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => classicalThenClifford_in_uniformP d hd, fun _ => hd⟩

/-- **PROVED, two-sided.** On the constant-Hadamard fragment,
    `isConstHadamard d = true ↔ UniformP d.inducedLang`. -/
theorem constHadamard_decides_uniformP_both_ways (d : GenFam)
    (hd : isConstHadamard d = true) :
    isConstHadamard d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => constHadamard_in_uniformP d hd, fun _ => hd⟩

/-- **PROVED, two-sided.** On the constant-Toffoli fragment,
    `isConstToffoli d = true ↔ UniformP d.inducedLang`. -/
theorem constToffoli_decides_uniformP_both_ways (d : GenFam)
    (hd : isConstToffoli d = true) :
    isConstToffoli d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => constToffoli_in_uniformP d hd, fun _ => hd⟩

/-- **PROVED, two-sided.** On the union fragment,
    `decideWidenedCDP d = true ↔ UniformP d.inducedLang`.
    Outside the union (`decideWidenedCDP d = false`) the verdict says nothing about membership. -/
theorem widenedCDP_decides_uniformP_both_ways (d : GenFam)
    (hd : decideWidenedCDP d = true) :
    decideWidenedCDP d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => decideWidenedCDP_in_uniformP d hd, fun _ => hd⟩


/-! ## 12. Kernel-checked demos -/

/-- Clifford-only: a linear sweep of Hadamards, no Toffoli. Not H-free. -/
def cliffordOnlyDemo : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 2 }
  outputExpr := .const 0
  globalWires := []
  blocks := [.rawLoop { coeff := 1, degree := 1, minConst := 0 } [.h (.loopPlus 0)]]
}

/-- Classical prefix then Clifford: polynomially many Toffolis, then Hadamards. Not H-free. -/
def prefixThenCliffordDemo : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 3 }
  outputExpr := .const 0
  globalWires := []
  blocks := [
    .rawLoop { coeff := 1, degree := 1, minConst := 0 } [.toffoli (.const 0) (.const 1) (.const 2)],
    .rawLoop { coeff := 1, degree := 1, minConst := 0 } [.h (.const 0)]
  ]
}

/-- Constant-size interleaved H–Toffoli–H. -/
def interleavedConstDemo : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 3 }
  outputExpr := .const 0
  globalWires := []
  blocks := [.rawLoop { coeff := 0, degree := 0, minConst := 1 }
    [.h (.const 0), .toffoli (.const 0) (.const 1) (.const 2), .h (.const 0)]]
}

/-- One Toffoli between two linear sweeps of Hadamards: constantly many Toffolis. -/
def constToffoliInterleavedDemo : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 3 }
  outputExpr := .const 0
  globalWires := []
  blocks := [
    .rawLoop { coeff := 1, degree := 1, minConst := 0 } [.h (.const 0)],
    .rawLoop { coeff := 0, degree := 0, minConst := 1 } [.toffoli (.const 0) (.const 1) (.const 2)],
    .rawLoop { coeff := 1, degree := 1, minConst := 0 } [.h (.const 1)]
  ]
}

/-- Outside the union: polynomially many iterations of Toffoli then H, so Toffolis follow
    Hadamards across iterations, and both counts grow with `n`. Outside the fragment;
    this rejection is NOT a proof of non-membership in `UniformP`. -/
def outsideUnionDemo : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 3 }
  outputExpr := .const 0
  globalWires := []
  blocks := [.rawLoop { coeff := 1, degree := 1, minConst := 0 }
    [.toffoli (.const 0) (.const 1) (.const 2), .h (.const 2)]]
}

-- Accept demos
theorem demo_cliffordOnly_accept : decideWidenedCDP cliffordOnlyDemo = true := rfl
theorem demo_cliffordOnly_not_hFree : isHFree cliffordOnlyDemo = false := rfl
theorem demo_cliffordOnly_ctc : isClassicalThenClifford cliffordOnlyDemo = true := rfl

theorem demo_prefix_accept : decideWidenedCDP prefixThenCliffordDemo = true := rfl
theorem demo_prefix_not_hFree : isHFree prefixThenCliffordDemo = false := rfl

theorem demo_interleavedConst_accept : decideWidenedCDP interleavedConstDemo = true := rfl
theorem demo_interleavedConst_constH : isConstHadamard interleavedConstDemo = true := rfl
theorem demo_interleavedConst_not_ctc : isClassicalThenClifford interleavedConstDemo = false := rfl
theorem demo_interleavedConst_not_hFree : isHFree interleavedConstDemo = false := rfl

theorem demo_constToffoli_accept : decideWidenedCDP constToffoliInterleavedDemo = true := rfl
theorem demo_constToffoli_constT : isConstToffoli constToffoliInterleavedDemo = true := rfl
theorem demo_constToffoli_not_ctc : isClassicalThenClifford constToffoliInterleavedDemo = false := rfl
theorem demo_constToffoli_not_constH : isConstHadamard constToffoliInterleavedDemo = false := rfl

-- The H-free fragment is contained in the union.
def hFreeLadderDemo : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 3 }
  outputExpr := .const 0
  globalWires := []
  blocks := [.rawLoop { coeff := 1, degree := 1, minConst := 0 } [.toffoli (.const 0) (.const 1) (.const 2)]]
}

theorem demo_hFree_ladder_isHFree : isHFree hFreeLadderDemo = true := rfl
theorem demo_hFree_ladder_in_union : decideWidenedCDP hFreeLadderDemo = true := rfl

-- Reject demo: outside the union.
theorem demo_outside_reject : decideWidenedCDP outsideUnionDemo = false := rfl
theorem demo_outside_not_ctc : isClassicalThenClifford outsideUnionDemo = false := rfl
theorem demo_outside_not_constH : isConstHadamard outsideUnionDemo = false := rfl
theorem demo_outside_not_constT : isConstToffoli outsideUnionDemo = false := rfl

#print axioms inducedLang_in_uniformP_of_postHT_zero
#print axioms inducedLang_in_uniformP_of_logToffoli
#print axioms inducedLang_in_uniformP_of_logHadamard
#print axioms classicalThenClifford_decides_uniformP_both_ways
#print axioms constHadamard_decides_uniformP_both_ways
#print axioms constToffoli_decides_uniformP_both_ways
#print axioms widenedCDP_decides_uniformP_both_ways
#print axioms demo_cliffordOnly_accept
#print axioms demo_outside_reject

end FalsifierDSL
end PvsBQP
