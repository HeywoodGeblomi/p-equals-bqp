import ElimZeroCtrlUniform

/-!
# Unconditional P-Uniformity of Adjacent Self-Inverse Cancellation (`cancelAdjT`)

Compiles `InterferenceAttack.cancelAdjT` into a 2-pass polynomial-time
`BitArrayRM.ArrStmt NR` emitter, proving `cancelAdjT_pUniform` unconditionally
with zero `sorry` and standard axioms only.

Key idea: bit-array `0` stores `cancelled : Nat → Bool` (initialized all `false`).
In Pass 1 (`idx = 0 .. L-1`), we scan backward from `idx - 1` down to `0` to find
the largest uncancelled index `top < idx` (the exact top of `cancelAdjTAux`'s stack).
If `sameQGate gs[top] gs[idx]`, we mark both `cancelled[top] = true` and
`cancelled[idx] = true`. In Pass 2, we emit every gate with `cancelled[idx] = false`,
producing `cancelAdjT c.gates` bit-for-bit in `O(B^5)` TM steps.
-/

namespace PvsBQP
namespace CancelAdjTUniform

open RM ReduceHUniform BitArrayRM InterferenceAttack FinalInterferenceAttack ElimZeroCtrlUniform

/-! ## 1. Circuit Wrapper & Index-Stack Characterization of `cancelAdjT` -/

/-- Circuit-level adjacent self-inverse `X`/`CNOT`/`Toffoli` cancellation pass. -/
def cancelAdjTCircuit {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  { ancillas := c.ancillas
    gates := cancelAdjT c.gates
    output := c.output }

/-- Uniform field characterization of `sameQGate`. -/
theorem sameQGate_iff_fields {m : Nat} (g1 g2 : QGate m) :
    sameQGate g1 g2 = true ↔
      gateKind g1 = gateKind g2 ∧ gateKind g1 ≠ 3 ∧
      gateW1 g1 = gateW1 g2 ∧ gateW2 g1 = gateW2 g2 ∧ gateWT g1 = gateWT g2 := by
  cases g1 with
  | x t1 =>
    cases g2 <;> simp [sameQGate, gateKind, gateW1, gateW2, gateWT, Fin.ext_iff]
  | cnot c1 t1 _ =>
    cases g2 <;> simp [sameQGate, gateKind, gateW1, gateW2, gateWT, Fin.ext_iff]
  | toffoli a1 b1 t1 _ _ =>
    cases g2 <;> simp [sameQGate, gateKind, gateW1, gateW2, gateWT, Fin.ext_iff]
  | h t1 =>
    cases g2 <;> simp [sameQGate, gateKind]

/-- Index-stack simulation of `cancelAdjT` tracking both the stack of surviving indices
    (in decreasing order) and the bit-array `cancelled` mask on array `0`. -/
def cancelIdxState {m : Nat} (gs : List (QGate m)) : Nat → List Nat × Arrs
  | 0 => ([], arrs0)
  | k + 1 =>
    let (stk, A) := cancelIdxState gs k
    if hk : k < gs.length then
      match stk with
      | [] => ([k], A)
      | top :: rest =>
        if ht : top < gs.length then
          if sameQGate (gs[top]'ht) (gs[k]'hk) then
            (rest, setArr (setArr A 0 top) 0 k)
          else
            (k :: top :: rest, A)
        else
          (k :: top :: rest, A)
    else
      (stk, A)

/-- Backward scan for the largest uncancelled index `< m`. -/
def findTop (A : Arrs) : Nat → Option Nat
  | 0 => none
  | m + 1 => if A 0 m = false then some m else findTop A m

theorem cancelIdxState_inv {m : Nat} (gs : List (QGate m)) :
    ∀ k ≤ gs.length,
      let (stk, A) := cancelIdxState gs k
      stk.Pairwise (· > ·) ∧
      (∀ j ∈ stk, j < k) ∧
      (∀ j, A 0 j = false ↔ (k ≤ j ∨ j ∈ stk)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨.nil, fun _ h => absurd h List.not_mem_nil, fun j => ?_⟩
    simp [arrs0]
  | succ k ih =>
    intro hk
    obtain ⟨hP, hLt, hArr⟩ := ih (by omega)
    dsimp only [cancelIdxState]
    have hk' : k < gs.length := by omega
    simp only [hk', ↓reduceDIte]
    cases hstk : (cancelIdxState gs k).1 with
    | nil =>
      rw [hstk] at hLt hArr
      refine ⟨by simp, fun j hj => by simp at hj; omega, fun j => ?_⟩
      rw [hArr j]
      simp only [List.not_mem_nil, or_false, List.mem_singleton]
      omega
    | cons top rest =>
      rw [hstk] at hP hLt hArr
      have htopLt : top < k := hLt top (List.mem_cons_self ..)
      have ht : top < gs.length := by omega
      simp only [ht, ↓reduceDIte]
      by_cases hsame : sameQGate (gs[top]'ht) (gs[k]'hk') = true
      · simp only [hsame, ↓reduceIte]
        have hP' : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hP).2
        have htopGt : ∀ j ∈ rest, top > j := (List.pairwise_cons.mp hP).1
        refine ⟨hP', fun j hj => by have := htopGt j hj; omega, fun j => ?_⟩
        simp only [setArr, true_and]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, Bool.true_eq_false, false_iff, not_or]
          exact ⟨by omega, fun hmem => by have := htopGt j hmem; omega⟩
        · simp only [hjk, ↓reduceIte]
          by_cases hjtop : j = top
          · subst hjtop
            simp only [↓reduceIte, Bool.true_eq_false, false_iff, not_or]
            exact ⟨by omega, fun hmem => by have := htopGt j hmem; omega⟩
          · simp only [hjtop, ↓reduceIte]
            rw [hArr j]
            simp only [List.mem_cons, hjtop, false_or]
            constructor
            · rintro (hge | hmem)
              · exact Or.inl (by omega)
              · exact Or.inr hmem
            · rintro (hge | hmem)
              · exact Or.inl (by omega)
              · exact Or.inr hmem
      · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
        have hP' : (k :: top :: rest).Pairwise (· > ·) :=
          List.pairwise_cons.mpr ⟨fun j hj => hLt j hj, hP⟩
        refine ⟨hP', fun j hj => ?_, fun j => ?_⟩
        · simp only [List.mem_cons] at hj
          rcases hj with rfl | rfl | hmem
          · omega
          · omega
          · have := hLt j (List.mem_cons_of_mem _ hmem); omega
        · rw [hArr j]
          simp only [List.mem_cons]
          constructor
          · rintro (hge | hmem)
            · by_cases hjk : j = k
              · exact Or.inr (Or.inl hjk)
              · exact Or.inl (by omega)
            · exact Or.inr (Or.inr hmem)
          · rintro (hge | rfl | hmem)
            · exact Or.inl (by omega)
            · exact Or.inl (Nat.le_refl _)
            · exact Or.inr hmem

theorem findTop_eq_head? {m : Nat} (gs : List (QGate m)) (k : Nat) (hk : k ≤ gs.length) :
    findTop (cancelIdxState gs k).2 k = (cancelIdxState gs k).1.head? := by
  obtain ⟨hP, hLt, hArr⟩ := cancelIdxState_inv gs k hk
  have hgen : ∀ n ≤ k,
      (∀ j, n ≤ j → j < k → (cancelIdxState gs k).2 0 j = true) →
      findTop (cancelIdxState gs k).2 n = (cancelIdxState gs k).1.head? := by
    intro n
    induction n with
    | zero =>
      intro _ hall
      simp only [findTop]
      cases hstk : (cancelIdxState gs k).1 with
      | nil => rfl
      | cons top rest =>
        exfalso
        have htopLt : top < k := hLt top (by rw [hstk]; exact List.mem_cons_self ..)
        have hF : (cancelIdxState gs k).2 0 top = false :=
          (hArr top).mpr (Or.inr (by rw [hstk]; exact List.mem_cons_self ..))
        have hT : (cancelIdxState gs k).2 0 top = true := hall top (Nat.zero_le _) htopLt
        rw [hF] at hT; cases hT
    | succ n ih =>
      intro hn hall
      simp only [findTop]
      cases hbit : (cancelIdxState gs k).2 0 n with
      | false =>
        simp only [↓reduceIte]
        have hmem : n ∈ (cancelIdxState gs k).1 := by
          have := (hArr n).mp hbit
          rcases this with hge | hm
          · omega
          · exact hm
        cases hstk : (cancelIdxState gs k).1 with
        | nil => rw [hstk] at hmem; cases hmem
        | cons top rest =>
          simp only [List.head?_cons, Option.some.injEq]
          rw [hstk] at hmem hP hLt
          rcases List.mem_cons.mp hmem with rfl | hrest
          · rfl
          · exfalso
            have htopGt : top > n := (List.pairwise_cons.mp hP).1 n hrest
            have htopLt : top < k := hLt top (List.mem_cons_self ..)
            have hT : (cancelIdxState gs k).2 0 top = true := hall top (by omega) htopLt
            have hF : (cancelIdxState gs k).2 0 top = false :=
              (hArr top).mpr (Or.inr (by rw [hstk]; exact List.mem_cons_self ..))
            rw [hF] at hT; cases hT
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte]
        exact ih (by omega) (fun j hnj hjk => by
          by_cases hjeq : j = n
          · subst hjeq; exact hbit
          · exact hall j (by omega) hjk)
  exact hgen k (Nat.le_refl _) (fun _ h1 h2 => by omega)

theorem cancelIdxState_eq_cancelAdjTAux {m : Nat} (gs : List (QGate m)) :
    ∀ k ≤ gs.length,
      cancelAdjTAux ((cancelIdxState gs k).1.filterMap (fun j => gs[j]?)) (gs.drop k) =
      cancelAdjT gs := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [cancelIdxState, cancelAdjT]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hk' : k < gs.length := by omega
    have hdrop : gs.drop k = (gs[k]'hk') :: gs.drop (k + 1) := List.drop_eq_getElem_cons hk'
    rw [hdrop] at hprev
    obtain ⟨_, hLt, _⟩ := cancelIdxState_inv gs k (by omega)
    rw [← hprev]
    dsimp only [cancelIdxState]
    simp only [hk', ↓reduceDIte]
    cases hstk : (cancelIdxState gs k).1 with
    | nil =>
      simp only [List.filterMap_nil, List.filterMap_cons, List.getElem?_eq_getElem hk', cancelAdjTAux]
    | cons top rest =>
      rw [hstk] at hLt
      have ht : top < gs.length := by have := hLt top (List.mem_cons_self ..); omega
      simp only [ht, ↓reduceDIte]
      simp only [List.filterMap_cons, List.getElem?_eq_getElem ht, cancelAdjTAux]
      split
      · rfl
      · simp [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hk']

private theorem filterByIdx_append_singleton {α : Type} (f : Nat → Bool) (a : List α) (x : α) (i : Nat) :
    filterByIdx f i (a ++ [x]) = filterByIdx f i a ++ (if f (i + a.length) then [x] else []) := by
  induction a generalizing i with
  | nil => simp [filterByIdx]
  | cons y rest ih =>
    simp only [List.cons_append, filterByIdx, List.length_cons]
    have hidx : i + 1 + rest.length = i + (rest.length + 1) := by omega
    split
    · rw [ih (i + 1), hidx]; rfl
    · rw [ih (i + 1), hidx]

private theorem filterByIdx_eq_reverse_filterMap {α : Type} (gs : List α) (f : Nat → Bool) :
    ∀ k ≤ gs.length, ∀ stk : List Nat,
      stk.Pairwise (· > ·) →
      (∀ j ∈ stk, j < k) →
      (∀ j < k, f j = true ↔ j ∈ stk) →
      filterByIdx f 0 (gs.take k) = (stk.filterMap (fun j => gs[j]?)).reverse := by
  intro k
  induction k with
  | zero =>
    intro _ stk _ hLt _
    cases stk with
    | nil => simp [filterByIdx]
    | cons a _ => exact absurd (hLt a (List.mem_cons_self ..)) (by omega)
  | succ k ih =>
    intro hk stk hP hLt hiff
    have htake : gs.take (k + 1) = gs.take k ++ [gs[k]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
    rw [htake, filterByIdx_append_singleton]
    have hlen : (gs.take k).length = k := List.length_take_of_le (by omega)
    rw [Nat.zero_add, hlen]
    cases hfk : f k with
    | true =>
      have hkmem : k ∈ stk := (hiff k (by omega)).mp hfk
      cases stk with
      | nil => cases hkmem
      | cons top rest =>
        have htop_eq : top = k := by
          rcases List.mem_cons.mp hkmem with h | h
          · exact h.symm
          · exfalso
            have h1 := (List.pairwise_cons.mp hP).1 k h
            have h2 := hLt top (List.mem_cons_self ..)
            omega
        rw [htop_eq] at hP ⊢
        have hP' : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hP).2
        have hLt' : ∀ j ∈ rest, j < k := fun j hj => (List.pairwise_cons.mp hP).1 j hj
        have hiff' : ∀ j < k, f j = true ↔ j ∈ rest := by
          intro j hj
          rw [hiff j (by omega), htop_eq]
          simp only [List.mem_cons]
          exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩
        rw [ih (by omega) rest hP' hLt' hiff']
        simp [List.getElem?_eq_getElem (by omega : k < gs.length)]
    | false =>
      have hknmem : k ∉ stk := fun h => by have := (hiff k (by omega)).mpr h; rw [hfk] at this; cases this
      have hLt' : ∀ j ∈ stk, j < k := fun j hj => by
        have h1 := hLt j hj
        have hne : j ≠ k := fun e => hknmem (e ▸ hj)
        omega
      rw [ih (by omega) stk hP hLt' (fun j hj => hiff j (by omega))]
      simp

theorem cancelAdjT_eq_filterByIdx {m : Nat} (gs : List (QGate m)) :
    filterByIdx (fun j => !((cancelIdxState gs gs.length).2 0 j)) 0 gs = cancelAdjT gs := by
  obtain ⟨hP, hLt, hArr⟩ := cancelIdxState_inv gs gs.length (Nat.le_refl _)
  have h1 := filterByIdx_eq_reverse_filterMap gs
    (fun j => !((cancelIdxState gs gs.length).2 0 j)) gs.length (Nat.le_refl _)
    (cancelIdxState gs gs.length).1 hP hLt (fun j hj => by
      simp only [Bool.not_eq_true']
      rw [hArr j]
      exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩)
  rw [List.take_length] at h1
  have h2 := cancelIdxState_eq_cancelAdjTAux gs gs.length (Nat.le_refl _)
  simp only [List.drop_length, cancelAdjTAux] at h2
  rw [h1, h2]

/-! ## 2. Register Layout & `computeSameStmt` -/

abbrev rTKnd0  : Rg := 40
abbrev rTW10   : Rg := 41
abbrev rTW20   : Rg := 42
abbrev rTWT0   : Rg := 43
abbrev rTIdx   : Rg := 59
abbrev rTScan  : Rg := 60
abbrev rTFound : Rg := 61
abbrev rTTop   : Rg := 62
abbrev rTSame  : Rg := 63

private theorem setR_eq_ite {k : Nat} (ρ : Regs k) (r i : Fin (k + 1)) (v : Nat) :
    setR ρ r v i = if i.val = r.val then v else ρ i := by
  simp [setR, Fin.ext_iff]

@[simp] private theorem setR_setR {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (a b : Nat) :
    setR (setR ρ r a) r b = setR ρ r b := by
  funext x; by_cases hx : x = r <;> simp [setR, hx]

private theorem ofRuns {k : Nat} {w : List OutSym} {s : Stmt k} {ρ ρ' : Regs k}
    {p p' b : Nat} {out : List OutSym} {A : Arrs}
    (h : Runs w s ρ p ρ' p' b out) :
    ArrRuns w (.base s) ρ p A ρ' p' A b out :=
  let ⟨c, hc, he⟩ := h; ⟨c, hc, .base he⟩

@[simp] private theorem val_rTKnd0 : rTKnd0.val = 40 := rfl
@[simp] private theorem val_rTW10 : rTW10.val = 41 := rfl
@[simp] private theorem val_rTW20 : rTW20.val = 42 := rfl
@[simp] private theorem val_rTWT0 : rTWT0.val = 43 := rfl
@[simp] private theorem val_rCAnc : rCAnc.val = 44 := rfl
@[simp] private theorem val_rCOut : rCOut.val = 45 := rfl
@[simp] private theorem val_rCL : rCL.val = 46 := rfl
@[simp] private theorem val_rCL2 : rCL2.val = 47 := rfl
@[simp] private theorem val_rCPos : rCPos.val = 48 := rfl
@[simp] private theorem val_rCIdx : rCIdx.val = 49 := rfl
@[simp] private theorem val_rCKnd : rCKnd.val = 50 := rfl
@[simp] private theorem val_rCW1 : rCW1.val = 51 := rfl
@[simp] private theorem val_rCW2 : rCW2.val = 52 := rfl
@[simp] private theorem val_rCWT : rCWT.val = 53 := rfl
@[simp] private theorem val_rCTmp : rCTmp.val = 54 := rfl
@[simp] private theorem val_rFL : rFL.val = 55 := rfl
@[simp] private theorem val_rG1 : rG1.val = 56 := rfl
@[simp] private theorem val_rG2 : rG2.val = 57 := rfl
@[simp] private theorem val_rG3 : rG3.val = 58 := rfl
@[simp] private theorem val_rTIdx : rTIdx.val = 59 := rfl
@[simp] private theorem val_rTScan : rTScan.val = 60 := rfl
@[simp] private theorem val_rTFound : rTFound.val = 61 := rfl
@[simp] private theorem val_rTTop : rTTop.val = 62 := rfl
@[simp] private theorem val_rTSame : rTSame.val = 63 := rfl

/-- `diffFieldsEx`: evaluates to `0` iff all 4 gate fields of `(rTKnd0..rTWT0)` and
    `(rCKnd..rCWT)` match. -/
def diffFieldsEx : Ex NR :=
  .add (.add (eqE rTKnd0 rCKnd) (eqE rTW10 rCW1))
       (.add (eqE rTW20 rCW2) (eqE rTWT0 rCWT))

/-- `ne3Ex`: evaluates to `0` iff `rTKnd0 = 3`. -/
def ne3Ex : Ex NR :=
  .add (.sub (.reg rTKnd0) (.const 3)) (.sub (.const 3) (.reg rTKnd0))

/-- Sets `rTSame := 1` iff `sameQGate g1 g2 = true`, else `0`. -/
def computeSameStmt : Stmt NR :=
  .seq (setE rTSame diffFieldsEx)
    (.ifZ rTSame
      (.seq (setE rTSame ne3Ex) (.ifZ rTSame .skip (setOne rTSame)))
      (clear rTSame))

theorem computeSameStmt_spec {w : List OutSym} {m : Nat} (B : Nat) (g1 g2 : QGate m)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hK1 : ρ rTKnd0 = gateKind g1) (h11 : ρ rTW10 = gateW1 g1)
    (h21 : ρ rTW20 = gateW2 g1) (hT1 : ρ rTWT0 = gateWT g1)
    (hK2 : ρ rCKnd = gateKind g2) (h12 : ρ rCW1 = gateW1 g2)
    (h22 : ρ rCW2 = gateW2 g2) (hT2 : ρ rCWT = gateWT g2)
    (hSB : ρ rTSame ≤ B) (hmB : 4 * m + 10 ≤ B) :
    Runs w computeSameStmt ρ p
      (setR ρ rTSame (if sameQGate g1 g2 then 1 else 0)) p (cb B 600 1) [] := by
  have hg1 : Good diffFieldsEx := by
    refine ⟨by decide, by decide⟩
  have h1lt : gateW1 g1 < m := gateW1_lt g1
  have h2lt : gateW2 g1 < m := gateW2_lt g1
  have hTlt : gateWT g1 < m := gateWT_lt g1
  have h1lt2 : gateW1 g2 < m := gateW1_lt g2
  have h2lt2 : gateW2 g2 < m := gateW2_lt g2
  have hTlt2 : gateWT g2 < m := gateWT_lt g2
  have hK1le : gateKind g1 ≤ 3 := gateKind_lt g1
  have hK2le : gateKind g2 ≤ 3 := gateKind_lt g2
  have hall1 : diffFieldsEx.AllLe ρ B := by
    simp only [diffFieldsEx, eqE, Ex.AllLe, Ex.eval]
    omega
  have r1 := setE_spec (w := w) B rTSame (by decide) diffFieldsEx hg1 ρ p hc hall1 hSB
  let v1 := diffFieldsEx.eval ρ
  let ρ1 := setR ρ rTSame v1
  have hc1 : Clean ρ1 := hc.setR rTSame (by decide) v1
  have hv1le : v1 ≤ B := by
    simp only [v1, diffFieldsEx, eqE, Ex.eval]; omega
  by_cases hv1 : v1 = 0
  · have hEqFields : gateKind g1 = gateKind g2 ∧ gateW1 g1 = gateW1 g2 ∧
        gateW2 g1 = gateW2 g2 ∧ gateWT g1 = gateWT g2 := by
      simp only [v1, diffFieldsEx, eqE, Ex.eval] at hv1
      omega
    have hg2 : Good ne3Ex := by
      refine ⟨by decide, by decide⟩
    have hall2 : ne3Ex.AllLe ρ1 B := by
      simp only [ne3Ex, Ex.AllLe, Ex.eval, ρ1, setR_eq_ite]
      simp only [val_rTKnd0, val_rTSame, show ¬(40 = 63) by decide, ↓reduceIte, hK1]
      omega
    have r2 := setE_spec (w := w) B rTSame (by decide) ne3Ex hg2 ρ1 p hc1 hall2 (by simp [ρ1]; exact hv1le)
    let v2 := ne3Ex.eval ρ1
    let ρ2 := setR ρ1 rTSame v2
    have hv2eq : v2 = (gateKind g1 - 3) + (3 - gateKind g1) := by
      simp only [v2, ne3Ex, Ex.eval, ρ1, setR_eq_ite]
      simp only [val_rTKnd0, val_rTSame, show ¬(40 = 63) by decide, ↓reduceIte, hK1]
    have hr2_eq : setR ρ1 rTSame v2 = setR ρ rTSame v2 := by simp [ρ1]
    rw [hr2_eq] at r2
    by_cases hk3 : gateKind g1 = 3
    · have hv2z : v2 = 0 := by omega
      have hsameF : sameQGate g1 g2 = false := by
        cases hs : sameQGate g1 g2 with
        | false => rfl
        | true => exact False.elim (((sameQGate_iff_fields g1 g2).mp hs).2.1 hk3)
      have rSkip : Runs w (.ifZ rTSame .skip (setOne rTSame)) (setR ρ rTSame v2) p
          (setR ρ rTSame (if sameQGate g1 g2 then 1 else 0)) p 3 [] := by
        rw [hsameF, hv2z]
        exact ⟨2, by omega, .ifZT (by simp) (.skip _ _)⟩
      have rIn := r2.seq rSkip
      have rIf : Runs w (.ifZ rTSame (.seq (setE rTSame ne3Ex) (.ifZ rTSame .skip (setOne rTSame))) (clear rTSame))
          ρ1 p (setR ρ rTSame (if sameQGate g1 g2 then 1 else 0)) p
          (cb B (ne3Ex.cc + 20) (max ne3Ex.dd 1) + 3 + 2) ([] ++ []) :=
        let ⟨cx, hcx, hex⟩ := rIn; ⟨cx + 2, by omega, .ifZT (by simp [ρ1, hv1]) hex⟩
      refine ((r1.seq rIf).mono ?_).out (by simp)
      simp [diffFieldsEx, ne3Ex, eqE, Ex.cc, Ex.dd, cb]; omega
    · have hv2nz : v2 ≠ 0 := by omega
      have hsameT : sameQGate g1 g2 = true :=
        (sameQGate_iff_fields g1 g2).mpr ⟨hEqFields.1, hk3, hEqFields.2.1, hEqFields.2.2.1, hEqFields.2.2.2⟩
      have rOne := setOne_spec (w := w) B rTSame (setR ρ rTSame v2) p (by simp; omega)
      simp only [setR_setR] at rOne
      have rIf2 : Runs w (.ifZ rTSame .skip (setOne rTSame)) (setR ρ rTSame v2) p
          (setR ρ rTSame (if sameQGate g1 g2 then 1 else 0)) p (6 * B + 8) [] := by
        rw [hsameT]
        exact let ⟨cx, hcx, hex⟩ := rOne; ⟨cx + 4, by omega, .ifZF (by simp [hv2nz]) hex⟩
      have rIn := r2.seq rIf2
      have rIf : Runs w (.ifZ rTSame (.seq (setE rTSame ne3Ex) (.ifZ rTSame .skip (setOne rTSame))) (clear rTSame))
          ρ1 p (setR ρ rTSame (if sameQGate g1 g2 then 1 else 0)) p
          (cb B (ne3Ex.cc + 20) (max ne3Ex.dd 1) + (6 * B + 8) + 2) ([] ++ []) :=
        let ⟨cx, hcx, hex⟩ := rIn; ⟨cx + 2, by omega, .ifZT (by simp [ρ1, hv1]) hex⟩
      refine ((r1.seq rIf).mono ?_).out (by simp)
      simp [diffFieldsEx, ne3Ex, eqE, Ex.cc, Ex.dd, cb]; omega
  · have hsameF : sameQGate g1 g2 = false := by
      cases hs : sameQGate g1 g2 with
      | false => rfl
      | true =>
        exfalso
        have hf := (sameQGate_iff_fields g1 g2).mp hs
        apply hv1
        simp only [v1, diffFieldsEx, eqE, Ex.eval]
        omega
    have rClr := clear_spec (w := w) rTSame ρ1 p
    have hClrEq : setR ρ1 rTSame 0 = setR ρ rTSame (if sameQGate g1 g2 then 1 else 0) := by
      simp [ρ1, hsameF]
    rw [hClrEq] at rClr
    have rIf : Runs w (.ifZ rTSame (.seq (setE rTSame ne3Ex) (.ifZ rTSame .skip (setOne rTSame))) (clear rTSame))
        ρ1 p (setR ρ rTSame (if sameQGate g1 g2 then 1 else 0)) p (6 * B + 6) [] :=
      let ⟨cx, hcx, hex⟩ := rClr; ⟨cx + 4, by simp [ρ1] at hcx; omega, .ifZF (by simp [ρ1, hv1]) hex⟩
    refine ((r1.seq rIf).mono ?_).out (by simp)
    simp [diffFieldsEx, eqE, Ex.cc, Ex.dd, cb]; omega

/-! ## 3. Two-Pass Bit-Array RM Emitter for `cancelAdjT` -/

/-- Save fetched gate `(rCKnd, rCW1, rCW2, rCWT)` into `(rTKnd0, rTW10, rTW20, rTWT0)`. -/
def saveGate0Stmt : Stmt NR :=
  .seq (setE rTKnd0 (.reg rCKnd))
    (.seq (setE rTW10 (.reg rCW1))
      (.seq (setE rTW20 (.reg rCW2)) (setE rTWT0 (.reg rCWT))))

theorem saveGate0Stmt_spec {w : List OutSym} (B : Nat) (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hK : ρ rCKnd ≤ B) (h1 : ρ rCW1 ≤ B) (h2 : ρ rCW2 ≤ B) (hT : ρ rCWT ≤ B)
    (hK0 : ρ rTKnd0 ≤ B) (h10 : ρ rTW10 ≤ B) (h20 : ρ rTW20 ≤ B) (hT0 : ρ rTWT0 ≤ B) :
    Runs w saveGate0Stmt ρ p
      (setR (setR (setR (setR ρ rTKnd0 (ρ rCKnd)) rTW10 (ρ rCW1)) rTW20 (ρ rCW2)) rTWT0 (ρ rCWT))
      p (cb B 200 1) [] := by
  have r1 := setE_spec (w := w) B rTKnd0 (by decide) (.reg rCKnd)
    ⟨fun r hr => by simp [Ex.regs] at hr; rw [hr]; decide, by simp [Ex.need]⟩
    ρ p hc (by simp [Ex.AllLe, hK]) hK0
  let ρ1 := setR ρ rTKnd0 (ρ rCKnd)
  have hc1 : Clean ρ1 := hc.setR rTKnd0 (by decide) _
  have r2 := setE_spec (w := w) B rTW10 (by decide) (.reg rCW1)
    ⟨fun r hr => by simp [Ex.regs] at hr; rw [hr]; decide, by simp [Ex.need]⟩
    ρ1 p hc1 (by simp [Ex.AllLe, ρ1, setR_eq_ite, h1]) (by dsimp [ρ1]; simp [setR_eq_ite]; exact h10)
  have h2eq : (Ex.reg rCW1).eval ρ1 = ρ rCW1 := by dsimp [Ex.eval, ρ1]; simp [setR_eq_ite]
  rw [h2eq] at r2
  let ρ2 := setR ρ1 rTW10 (ρ rCW1)
  have hc2 : Clean ρ2 := hc1.setR rTW10 (by decide) _
  have r3 := setE_spec (w := w) B rTW20 (by decide) (.reg rCW2)
    ⟨fun r hr => by simp [Ex.regs] at hr; rw [hr]; decide, by simp [Ex.need]⟩
    ρ2 p hc2 (by simp [Ex.AllLe, ρ2, ρ1, setR_eq_ite, h2]) (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; exact h20)
  have h3eq : (Ex.reg rCW2).eval ρ2 = ρ rCW2 := by dsimp [Ex.eval, ρ2, ρ1]; simp [setR_eq_ite]
  rw [h3eq] at r3
  let ρ3 := setR ρ2 rTW20 (ρ rCW2)
  have hc3 : Clean ρ3 := hc2.setR rTW20 (by decide) _
  have r4 := setE_spec (w := w) B rTWT0 (by decide) (.reg rCWT)
    ⟨fun r hr => by simp [Ex.regs] at hr; rw [hr]; decide, by simp [Ex.need]⟩
    ρ3 p hc3 (by simp [Ex.AllLe, ρ3, ρ2, ρ1, setR_eq_ite, hT]) (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact hT0)
  have h4eq : (Ex.reg rCWT).eval ρ3 = ρ rCWT := by dsimp [Ex.eval, ρ3, ρ2, ρ1]; simp [setR_eq_ite]
  rw [h4eq] at r4
  refine ((r1.seq (r2.seq (r3.seq r4))).mono ?_).out (by simp)
  simp [Ex.cc, Ex.dd, cb]; omega

/-- Full 2-pass bit-array RM emitter for `cancelAdjTCircuit`. -/
def cancelAdjTEmitter : ArrStmt NR :=
  let findTopBody : ArrStmt NR :=
    .ifBit 0 rTScan (.base .skip)
      (.base (.ifZ rTFound (.seq (.inc rTFound) (setE rTTop (.reg rTScan))) .skip))
  let checkCancelBody : ArrStmt NR :=
    .seq (.base (setE rCIdx (.reg rTTop)))
      (.seq (.base fetchGateStmt)
        (.seq (.base saveGate0Stmt)
          (.seq (.base (setE rCIdx (.reg rTIdx)))
            (.seq (.base fetchGateStmt)
              (.seq (.base computeSameStmt)
                (.whileDec rTSame (.seq (.setBit 0 rTTop) (.setBit 0 rTIdx))))))))
  let pass1Body : ArrStmt NR :=
    .seq (.base (clear rTFound))
      (.seq (.base (setE rTScan (.reg rTIdx)))
        (.seq (.seq (.whileDec rTScan findTopBody) (.whileDec rTFound checkCancelBody))
          (.base (.inc rTIdx))))
  let pass2Body : ArrStmt NR :=
    .seq (.ifBit 0 rCIdx (.base .skip) (.seq (.base fetchGateStmt) (.base emitFetchedGateClean)))
      (.base (.inc rCIdx))
  .seq (.base (readHdr rCAnc rCOut))
    (.seq (.base (emitQHeader rCAnc rCOut))
      (.seq (.base countGatesStmt)
        (.seq (.base (clear rTIdx))
          (.seq (.whileDec rCL pass1Body)
            (.seq (.base (clear rCIdx))
              (.whileDec rCL2 pass2Body))))))

private theorem findTopLoop_spec {w : List OutSym} (B : Nat) (A : Arrs) :
    ∀ (m : Nat) (ρ : Regs NR) (p : Nat),
      m ≤ B → Clean ρ → ρ rTScan = m → ρ rTTop ≤ B →
      (ρ rTFound = 1 →
        ArrRuns w (.whileDec rTScan (.ifBit 0 rTScan (.base .skip)
          (.base (.ifZ rTFound (.seq (.inc rTFound) (setE rTTop (.reg rTScan))) .skip))))
          ρ p A (setR ρ rTScan 0) p A (m * cb B 80 1 + 2) []) ∧
      (ρ rTFound = 0 →
        ∃ tVal : Nat, tVal ≤ B ∧
          (match findTop A m with
           | none => ArrRuns w (.whileDec rTScan (.ifBit 0 rTScan (.base .skip)
               (.base (.ifZ rTFound (.seq (.inc rTFound) (setE rTTop (.reg rTScan))) .skip))))
               ρ p A (setR ρ rTScan 0) p A (m * cb B 80 1 + 2) []
           | some top => ArrRuns w (.whileDec rTScan (.ifBit 0 rTScan (.base .skip)
               (.base (.ifZ rTFound (.seq (.inc rTFound) (setE rTTop (.reg rTScan))) .skip))))
               ρ p A (setR (setR (setR ρ rTScan 0) rTFound 1) rTTop top) p A (m * cb B 80 1 + 2) [])) := by
  intro m
  induction m with
  | zero =>
    intro ρ p _ _ hSc hTop
    have hEq : setR ρ rTScan 0 = ρ := setR_of_eq ρ rTScan 0 hSc
    constructor
    · intro _; rw [hEq]; exact ⟨2, by omega, .whileDecZ hSc⟩
    · intro _; refine ⟨ρ rTTop, hTop, ?_⟩; simp only [findTop]; rw [hEq]; exact ⟨2, by omega, .whileDecZ hSc⟩
  | succ m ih =>
    intro ρ p hm hc hSc hTop
    let body : ArrStmt NR := .ifBit 0 rTScan (.base .skip)
      (.base (.ifZ rTFound (.seq (.inc rTFound) (setE rTTop (.reg rTScan))) .skip))
    let ρd := setR ρ rTScan m
    have hcd : Clean ρd := hc.setR rTScan (by decide) m
    constructor
    · intro hF1
      have hbody : ArrRuns w body ρd p A ρd p A (cb B 60 1) [] := by
        cases hbit : A 0 m with
        | true =>
          exact ⟨2 * ρd rTScan + 3 + 0, by dsimp [ρd]; simp [cb]; omega,
            .ifBitT (by dsimp [ρd]; simp [hbit]) (.base (.skip _ _))⟩
        | false =>
          have hnz : ρd rTFound ≠ 0 := by dsimp [ρd]; simp [setR_eq_ite]; omega
          exact ⟨2 * ρd rTScan + 3 + (4 + 1), by dsimp [ρd]; simp [cb]; omega,
            .ifBitF (by dsimp [ρd]; simp [hbit]) (.base (.ifZF hnz (.skip _ _)))⟩
      have hrest := (ih ρd p (by omega) hcd (by simp [ρd]) (by dsimp [ρd]; simp [setR_eq_ite]; exact hTop)).1
        (by dsimp [ρd]; simp [setR_eq_ite]; exact hF1)
      simp only [ρd, setR_setR] at hrest
      obtain ⟨cb1, hcb1, heb1⟩ := hbody
      obtain ⟨cr, hcr, her⟩ := hrest
      refine ⟨2 + cb1 + 1 + cr, ?_, .whileDecS hSc heb1 her⟩
      rw [Nat.succ_mul]
      simp only [cb, Nat.pow_one] at hcb1 hcr ⊢; omega
    · intro hF0
      cases hbit : A 0 m with
      | true =>
        have hbody : ArrRuns w body ρd p A ρd p A (cb B 60 1) [] :=
          ⟨2 * ρd rTScan + 3 + 0, by dsimp [ρd]; simp [cb]; omega,
            .ifBitT (by dsimp [ρd]; simp [hbit]) (.base (.skip _ _))⟩
        obtain ⟨tv, htv, hrest⟩ :=
          (ih ρd p (by omega) hcd (by simp [ρd]) (by dsimp [ρd]; simp [setR_eq_ite]; exact hTop)).2
            (by dsimp [ρd]; simp [setR_eq_ite]; exact hF0)
        refine ⟨tv, htv, ?_⟩
        simp only [findTop, hbit, Bool.true_eq_false, ↓reduceIte]
        cases hft : findTop A m with
        | none =>
          rw [hft] at hrest
          simp only [ρd, setR_setR] at hrest
          obtain ⟨cb1, hcb1, heb1⟩ := hbody
          obtain ⟨cr, hcr, her⟩ := hrest
          refine ⟨2 + cb1 + 1 + cr, ?_, .whileDecS hSc heb1 her⟩
          rw [Nat.succ_mul]; simp only [cb, Nat.pow_one] at hcb1 hcr ⊢; omega
        | some top =>
          rw [hft] at hrest
          simp only [ρd, setR_setR] at hrest
          obtain ⟨cb1, hcb1, heb1⟩ := hbody
          obtain ⟨cr, hcr, her⟩ := hrest
          refine ⟨2 + cb1 + 1 + cr, ?_, .whileDecS hSc heb1 her⟩
          rw [Nat.succ_mul]; simp only [cb, Nat.pow_one] at hcb1 hcr ⊢; omega
      | false =>
        have hF0d : ρd rTFound = 0 := by dsimp [ρd]; simp [setR_eq_ite]; exact hF0
        have rInc := Runs.inc (w := w) rTFound ρd p
        let ρi := setR ρd rTFound 1
        have hIncEq : setR ρd rTFound (ρd rTFound + 1) = ρi := by rw [hF0d]
        rw [hIncEq] at rInc
        have hci : Clean ρi := hcd.setR rTFound (by decide) 1
        have rSet := setE_spec (w := w) B rTTop (by decide) (.reg rTScan)
          ⟨fun r hr => by simp [Ex.regs] at hr; rw [hr]; decide, by simp [Ex.need]⟩
          ρi p hci (by simp [Ex.AllLe, ρi, ρd, setR_eq_ite]; omega)
          (by dsimp [ρi, ρd]; simp [setR_eq_ite]; exact hTop)
        have hScEq : (Ex.reg rTScan).eval ρi = m := by dsimp [Ex.eval, ρi, ρd]; simp [setR_eq_ite]
        rw [hScEq] at rSet
        let ρu := setR ρi rTTop m
        have hcu : Clean ρu := hci.setR rTTop (by decide) m
        have rIn := rInc.seq rSet
        obtain ⟨cin, hcin, hein⟩ := rIn
        have hbody : ArrRuns w body ρd p A ρu p A (cb B 60 1) [] := by
          refine ⟨2 * ρd rTScan + 3 + ((cin + 2) + 1), ?_,
            .ifBitF (by dsimp [ρd]; simp [hbit]) (.base (.ifZT hF0d (by simpa using hein)))⟩
          dsimp [ρd]; simp [Ex.cc, Ex.dd, cb] at hcin ⊢; omega
        have hrest := (ih ρu p (by omega) hcu (by dsimp [ρu, ρi, ρd]; simp [setR_eq_ite])
          (by dsimp [ρu]; simp; omega)).1 (by dsimp [ρu, ρi]; simp [setR_eq_ite])
        have hFinalEq : setR ρu rTScan 0 = setR (setR (setR ρ rTScan 0) rTFound 1) rTTop m := by
          funext x
          by_cases h1 : x = rTScan
          · subst h1; dsimp [ρu, ρi, ρd]; simp [setR_eq_ite]
          · by_cases h2 : x = rTTop
            · subst h2; dsimp [ρu, ρi, ρd]; simp [setR_eq_ite]
            · by_cases h3 : x = rTFound
              · subst h3; dsimp [ρu, ρi, ρd]; simp [setR_eq_ite]
              · dsimp [ρu, ρi, ρd]; simp [setR, h1, h2, h3]
        rw [hFinalEq] at hrest
        refine ⟨m, by omega, ?_⟩
        simp only [findTop, hbit, ↓reduceIte]
        obtain ⟨cb1, hcb1, heb1⟩ := hbody
        obtain ⟨cr, hcr, her⟩ := hrest
        refine ⟨2 + cb1 + 1 + cr, ?_, .whileDecS hSc heb1 her⟩
        rw [Nat.succ_mul]; simp only [cb, Nat.pow_one] at hcb1 hcr ⊢; omega

theorem cancelAdjTEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 4 * (n + c.ancillas) + c.gates.length + (encodeQuantumCircuit c).length + 20 ≤ B) :
    ∃ ρ p A', ArrRuns (encodeQuantumCircuit c) cancelAdjTEmitter
      (regs0 NR n) (encodeQuantumCircuit c).length arrs0 ρ p A' (cb B 40000 4)
      (encodeQuantumCircuit (cancelAdjTCircuit c)) := by
  have hAncB : c.ancillas ≤ B := by omega
  have hOutB : c.output.val ≤ B := by have := c.output.isLt; omega
  have hLenB : (encodeQuantumCircuit c).length ≤ B := by omega
  have hB10 : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B := by omega
  -- 1. Read header
  have rHdr := readHdr_spec c B rCAnc rCOut (by decide) (by decide) (by decide)
    (regs0 NR n) (encodeQuantumCircuit c).length (regs0_clean n)
    (regs0_ne_zero n rCAnc (by decide)) (regs0_ne_zero n rCOut (by decide))
    hLenB hAncB hOutB
  let ρ1 := setR (setR (regs0 NR n) rCAnc c.ancillas) rCOut c.output.val
  have hc1 : Clean ρ1 := ((regs0_clean n).setR rCAnc (by decide) c.ancillas).setR rCOut (by decide) c.output.val
  -- 2. Emit header
  have rEmitHdr := emitQHeader_spec (w := encodeQuantumCircuit c) B rCAnc rCOut (by decide) (by decide)
    ρ1 (encodeHeader c.ancillas c.output.val).length hc1
    (by dsimp [ρ1]; simp [setR_eq_ite]; omega) (by dsimp [ρ1]; simp; omega)
  have hHdrEq : encodeHeader (ρ1 rCAnc) (ρ1 rCOut) = encodeHeader c.ancillas c.output.val := by
    dsimp [ρ1]; congr 1 <;> simp [setR_eq_ite]
  rw [hHdrEq] at rEmitHdr
  -- 3. Count gates
  have rCnt := countGatesStmt_spec c B ρ1 hc1
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rFL (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG1 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG2 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG3 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCL (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCL2 (by decide)) hB10
  let ρ2 := setR (setR ρ1 rCL c.gates.length) rCL2 c.gates.length
  have hc2 : Clean ρ2 := (hc1.setR rCL (by decide) c.gates.length).setR rCL2 (by decide) c.gates.length
  -- 4. Clear rTIdx
  have rClrTIdx := clear_spec (w := encodeQuantumCircuit c) rTIdx ρ2 (encodeQuantumCircuit c).length
  let ρ3 := setR ρ2 rTIdx 0
  have hc3 : Clean ρ3 := hc2.setR rTIdx (by decide) 0
  -- 5. Pass 1: forward loop building cancelIdxState
  let findTopBody : ArrStmt NR :=
    .ifBit 0 rTScan (.base .skip)
      (.base (.ifZ rTFound (.seq (.inc rTFound) (setE rTTop (.reg rTScan))) .skip))
  let checkCancelBody : ArrStmt NR :=
    .seq (.base (setE rCIdx (.reg rTTop)))
      (.seq (.base fetchGateStmt)
        (.seq (.base saveGate0Stmt)
          (.seq (.base (setE rCIdx (.reg rTIdx)))
            (.seq (.base fetchGateStmt)
              (.seq (.base computeSameStmt)
                (.whileDec rTSame (.seq (.setBit 0 rTTop) (.setBit 0 rTIdx))))))))
  let pass1Body : ArrStmt NR :=
    .seq (.base (clear rTFound))
      (.seq (.base (setE rTScan (.reg rTIdx)))
        (.seq (.seq (.whileDec rTScan findTopBody) (.whileDec rTFound checkCancelBody))
          (.base (.inc rTIdx))))
  have hPass1 : ∀ (rem : Nat) (ρ : Regs NR) (p : Nat),
      rem ≤ c.gates.length → Clean ρ → p ≤ B →
      ρ rCL = rem → ρ rCL2 = c.gates.length → ρ rTIdx = c.gates.length - rem →
      ρ rFL = 0 → ρ rG1 = 0 → ρ rG2 = 0 → ρ rG3 = 0 →
      ρ rCPos = 0 → ρ rCTmp = 0 →
      ρ rCIdx ≤ B → ρ rCKnd ≤ B → ρ rCW1 ≤ B → ρ rCW2 ≤ B → ρ rCWT ≤ B →
      ρ rTKnd0 ≤ B → ρ rTW10 ≤ B → ρ rTW20 ≤ B → ρ rTWT0 ≤ B →
      ρ rTScan ≤ B → ρ rTFound ≤ B → ρ rTTop ≤ B → ρ rTSame ≤ B →
      ∃ ρ' p', Clean ρ' ∧ p' ≤ B ∧
        ρ' rCL2 = c.gates.length ∧
        ρ' rFL = 0 ∧ ρ' rG1 = 0 ∧ ρ' rG2 = 0 ∧ ρ' rG3 = 0 ∧
        ρ' rCPos = 0 ∧ ρ' rCTmp = 0 ∧
        ρ' rCIdx ≤ B ∧ ρ' rCKnd ≤ B ∧ ρ' rCW1 ≤ B ∧ ρ' rCW2 ≤ B ∧ ρ' rCWT ≤ B ∧
        ArrRuns (encodeQuantumCircuit c) (.whileDec rCL pass1Body)
          ρ p (cancelIdxState c.gates (c.gates.length - rem)).2
          ρ' p' (cancelIdxState c.gates c.gates.length).2
          (rem * cb B 18000 3 + 2) [] := by
    intro rem
    induction rem with
    | zero =>
      intro ρ p _ hc hp hL hL2 _ hFL hG1 hG2 hG3 hPos hTmp hIdx hK h1 h2 hT _ _ _ _ _ _ _ _
      rw [Nat.sub_zero]
      exact ⟨ρ, p, hc, hp, hL2, hFL, hG1, hG2, hG3, hPos, hTmp, hIdx, hK, h1, h2, hT,
        ⟨2, by omega, .whileDecZ hL⟩⟩
    | succ rem ih =>
      intro ρ p hrem hc hp hL hL2 hTIdx hFL hG1 hG2 hG3 hPos hTmp hIdx hK h1 h2 hT hK0 h10 h20 hT0 hSc hFnd hTop hSm
      let idx := c.gates.length - (rem + 1)
      have hidxLt : idx < c.gates.length := by omega
      have hidx1 : c.gates.length - rem = idx + 1 := by omega
      let A := (cancelIdxState c.gates idx).2
      let A' := (cancelIdxState c.gates (idx + 1)).2
      let ρd := setR ρ rCL rem
      have hcd : Clean ρd := hc.setR rCL (by decide) rem
      -- Step 1: clear rTFound
      have rClrF := clear_spec (w := encodeQuantumCircuit c) rTFound ρd p
      let ρa := setR ρd rTFound 0
      have hca : Clean ρa := hcd.setR rTFound (by decide) 0
      -- Step 2: setE rTScan (.reg rTIdx)
      have rSetSc := setE_spec (w := encodeQuantumCircuit c) B rTScan (by decide) (.reg rTIdx)
        ⟨fun r hr => by simp [Ex.regs] at hr; rw [hr]; decide, by simp [Ex.need]⟩
        ρa p hca (by simp [Ex.AllLe, ρa, ρd, setR_eq_ite]; omega)
        (by dsimp [ρa, ρd]; simp [setR_eq_ite]; exact hSc)
      have hScEq : (Ex.reg rTIdx).eval ρa = idx := by dsimp [Ex.eval, ρa, ρd, idx]; simp [setR_eq_ite]; exact hTIdx
      rw [hScEq] at rSetSc
      let ρb := setR ρa rTScan idx
      have hcb : Clean ρb := hca.setR rTScan (by decide) idx
      -- Step 3: whileDec rTScan findTopBody
      obtain ⟨_, _, hFT⟩ := findTopLoop_spec (w := encodeQuantumCircuit c) B A idx ρb p
        (by omega) hcb (by simp [ρb]) (by dsimp [ρb, ρa, ρd]; simp [setR_eq_ite]; exact hTop) |>.2
        (by dsimp [ρb, ρa]; simp [setR_eq_ite])
      have hFThead : findTop A idx = (cancelIdxState c.gates idx).1.head? :=
        findTop_eq_head? c.gates idx (by omega)
      rw [hFThead] at hFT
      -- Step 4: branch on stack head
      have hStep4 : ∃ ρe pe, Clean ρe ∧ pe ≤ B ∧
          ρe rCL = rem ∧ ρe rCL2 = c.gates.length ∧ ρe rTIdx = idx ∧
          ρe rFL = 0 ∧ ρe rG1 = 0 ∧ ρe rG2 = 0 ∧ ρe rG3 = 0 ∧
          ρe rCPos = 0 ∧ ρe rCTmp = 0 ∧
          ρe rCIdx ≤ B ∧ ρe rCKnd ≤ B ∧ ρe rCW1 ≤ B ∧ ρe rCW2 ≤ B ∧ ρe rCWT ≤ B ∧
          ρe rTKnd0 ≤ B ∧ ρe rTW10 ≤ B ∧ ρe rTW20 ≤ B ∧ ρe rTWT0 ≤ B ∧
          ρe rTScan ≤ B ∧ ρe rTFound ≤ B ∧ ρe rTTop ≤ B ∧ ρe rTSame ≤ B ∧
          ArrRuns (encodeQuantumCircuit c)
            (.seq (.whileDec rTScan findTopBody) (.whileDec rTFound checkCancelBody))
            ρb p A ρe pe A' (cb B 16000 3) [] := by
        cases hstk : (cancelIdxState c.gates idx).1 with
        | nil =>
          rw [hstk] at hFT
          simp only [List.head?_nil] at hFT
          have hAeq : A' = A := by
            dsimp only [A', A, cancelIdxState]
            simp only [hidxLt, ↓reduceDIte, hstk]
          rw [hAeq]
          let ρe := setR ρb rTScan 0
          have hce : Clean ρe := hcb.setR rTScan (by decide) 0
          have hExit : ArrRuns (encodeQuantumCircuit c) (.whileDec rTFound checkCancelBody)
              ρe p A ρe p A 2 [] := ⟨2, by omega, .whileDecZ (by dsimp [ρe, ρb, ρa]; simp [setR_eq_ite])⟩
          refine ⟨ρe, p, hce, hp,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite],
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hL2,
            by dsimp [ρe, ρb, ρa, ρd, idx]; simp [setR_eq_ite]; exact hTIdx,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hFL,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hG1,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hG2,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hG3,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hPos,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hTmp,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hIdx,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hK,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact h1,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact h2,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hT,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hK0,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact h10,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact h20,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hT0,
            by dsimp [ρe]; simp,
            by dsimp [ρe, ρb, ρa]; simp [setR_eq_ite],
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hTop,
            by dsimp [ρe, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hSm,
            (hFT.seq hExit).mono ?_⟩
          have h1' : idx * cb B 80 1 ≤ cb B 80 3 := by
            have hle : idx * cb B 80 1 ≤ (B + 1) * cb B 80 1 := Nat.mul_le_mul_right _ (by omega)
            have h2' : (B + 1) * cb B 80 1 = cb B 80 2 := by
              unfold cb; rw [Nat.pow_one, Nat.pow_two, Nat.mul_left_comm]
            exact Nat.le_trans hle (h2' ▸ cb_d (by omega))
          unfold cb at h1' ⊢; have := one_le_pw B 3; omega
        | cons top rest =>
          rw [hstk] at hFT
          simp only [List.head?_cons] at hFT
          obtain ⟨_, hLt, _⟩ := cancelIdxState_inv c.gates idx (by omega)
          have htopLt : top < idx := hLt top (by rw [hstk]; exact List.mem_cons_self ..)
          have htopLen : top < c.gates.length := by omega
          let g1 := c.gates[top]'htopLen
          let g2 := c.gates[idx]'hidxLt
          let ρc := setR (setR (setR ρb rTScan 0) rTFound 1) rTTop top
          let ρcd := setR ρc rTFound 0
          have hccd : Clean ρcd := (((hcb.setR rTScan (by decide) 0).setR rTFound (by decide) 1).setR rTTop (by decide) top).setR rTFound (by decide) 0
          -- checkCancelBody step 1: setE rCIdx (.reg rTTop)
          have rSet1 := setE_spec (w := encodeQuantumCircuit c) B rCIdx (by decide) (.reg rTTop)
            ⟨fun r hr => by simp [Ex.regs] at hr; rw [hr]; decide, by simp [Ex.need]⟩
            ρcd p hccd (by simp [Ex.AllLe, ρcd, ρc, setR_eq_ite]; omega)
            (by dsimp [ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hIdx)
          have hTopEv : (Ex.reg rTTop).eval ρcd = top := by dsimp [Ex.eval, ρcd, ρc]; simp [setR_eq_ite]
          rw [hTopEv] at rSet1
          let ρc1 := setR ρcd rCIdx top
          have hcc1 : Clean ρc1 := hccd.setR rCIdx (by decide) top
          -- step 2: fetchGateStmt (g1)
          have rFetch1 := fetchGateStmt_spec c B ρc1 p hcc1
            (by dsimp [ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hFL)
            (by dsimp [ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hG1)
            (by dsimp [ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hG2)
            (by dsimp [ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hG3)
            (by dsimp [ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hPos)
            (by dsimp [ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hTmp)
            (by dsimp [ρc1]; simp; exact htopLen) hp
            (by dsimp [ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hK)
            (by dsimp [ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact h1)
            (by dsimp [ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact h2)
            (by dsimp [ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hT) hB10
          have hIdx1 : ρc1 rCIdx = top := by dsimp [ρc1]; simp
          let ρc2 := setR (setR (setR (setR ρc1 rCKnd (gateKind g1)) rCW1 (gateW1 g1)) rCW2 (gateW2 g1)) rCWT (gateWT g1)
          have hcc2 : Clean ρc2 := (((hcc1.setR rCKnd (by decide) _).setR rCW1 (by decide) _).setR rCW2 (by decide) _).setR rCWT (by decide) _
          have rFetch1' : Runs (encodeQuantumCircuit c) fetchGateStmt ρc1 p ρc2 (encodeQuantumCircuit c).length (cb B 6000 3) [] := by
            simpa only [ρc2, g1, hIdx1] using rFetch1
          let pEnd := (encodeQuantumCircuit c).length
          have hK1le : gateKind g1 ≤ B := Nat.le_trans (gateKind_lt g1) (by omega)
          have h11le : gateW1 g1 ≤ B := Nat.le_trans (Nat.le_of_lt (gateW1_lt g1)) (by omega)
          have h21le : gateW2 g1 ≤ B := Nat.le_trans (Nat.le_of_lt (gateW2_lt g1)) (by omega)
          have hT1le : gateWT g1 ≤ B := Nat.le_trans (Nat.le_of_lt (gateWT_lt g1)) (by omega)
          -- step 3: saveGate0Stmt
          have rSave := saveGate0Stmt_spec (w := encodeQuantumCircuit c) B ρc2 pEnd hcc2
            (by dsimp [ρc2]; simp [setR_eq_ite]; exact hK1le)
            (by dsimp [ρc2]; simp [setR_eq_ite]; exact h11le)
            (by dsimp [ρc2]; simp [setR_eq_ite]; exact h21le)
            (by dsimp [ρc2]; simp; exact hT1le)
            (by dsimp [ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hK0)
            (by dsimp [ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact h10)
            (by dsimp [ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact h20)
            (by dsimp [ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hT0)
          let ρc3 := setR (setR (setR (setR ρc2 rTKnd0 (gateKind g1)) rTW10 (gateW1 g1)) rTW20 (gateW2 g1)) rTWT0 (gateWT g1)
          have hcc3 : Clean ρc3 := (((hcc2.setR rTKnd0 (by decide) _).setR rTW10 (by decide) _).setR rTW20 (by decide) _).setR rTWT0 (by decide) _
          have rSave' : Runs (encodeQuantumCircuit c) saveGate0Stmt ρc2 pEnd ρc3 pEnd (cb B 200 1) [] := by
            have hk : ρc2 rCKnd = gateKind g1 := by dsimp [ρc2]; simp [setR_eq_ite]
            have hw1 : ρc2 rCW1 = gateW1 g1 := by dsimp [ρc2]; simp [setR_eq_ite]
            have hw2 : ρc2 rCW2 = gateW2 g1 := by dsimp [ρc2]; simp [setR_eq_ite]
            have hwt : ρc2 rCWT = gateWT g1 := by dsimp [ρc2]; simp
            rw [hk, hw1, hw2, hwt] at rSave; exact rSave
          -- step 4: setE rCIdx (.reg rTIdx)
          have rSet2 := setE_spec (w := encodeQuantumCircuit c) B rCIdx (by decide) (.reg rTIdx)
            ⟨fun r hr => by simp [Ex.regs] at hr; rw [hr]; decide, by simp [Ex.need]⟩
            ρc3 pEnd hcc3
            (by simp [Ex.AllLe, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd, setR_eq_ite]; omega)
            (by dsimp [ρc3, ρc2, ρc1]; simp [setR_eq_ite]; omega)
          have hTIdxEv : (Ex.reg rTIdx).eval ρc3 = idx := by
            dsimp [Ex.eval, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd, idx]; simp [setR_eq_ite]; exact hTIdx
          rw [hTIdxEv] at rSet2
          let ρc4 := setR ρc3 rCIdx idx
          have hcc4 : Clean ρc4 := hcc3.setR rCIdx (by decide) idx
          -- step 5: fetchGateStmt (g2)
          have rFetch2 := fetchGateStmt_spec c B ρc4 pEnd hcc4
            (by dsimp [ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hFL)
            (by dsimp [ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hG1)
            (by dsimp [ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hG2)
            (by dsimp [ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hG3)
            (by dsimp [ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hPos)
            (by dsimp [ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hTmp)
            (by dsimp [ρc4]; simp; exact hidxLt) hLenB
            (by dsimp [ρc4, ρc3, ρc2]; simp [setR_eq_ite]; exact hK1le)
            (by dsimp [ρc4, ρc3, ρc2]; simp [setR_eq_ite]; exact h11le)
            (by dsimp [ρc4, ρc3, ρc2]; simp [setR_eq_ite]; exact h21le)
            (by dsimp [ρc4, ρc3, ρc2]; simp [setR_eq_ite]; exact hT1le) hB10
          have hIdx2 : ρc4 rCIdx = idx := by dsimp [ρc4]; simp
          let ρc5 := setR (setR (setR (setR ρc4 rCKnd (gateKind g2)) rCW1 (gateW1 g2)) rCW2 (gateW2 g2)) rCWT (gateWT g2)
          have hcc5 : Clean ρc5 := (((hcc4.setR rCKnd (by decide) _).setR rCW1 (by decide) _).setR rCW2 (by decide) _).setR rCWT (by decide) _
          have rFetch2' : Runs (encodeQuantumCircuit c) fetchGateStmt ρc4 pEnd ρc5 pEnd (cb B 6000 3) [] := by
            simpa only [ρc5, g2, hIdx2] using rFetch2
          have hK2le : gateKind g2 ≤ B := Nat.le_trans (gateKind_lt g2) (by omega)
          have h12le : gateW1 g2 ≤ B := Nat.le_trans (Nat.le_of_lt (gateW1_lt g2)) (by omega)
          have h22le : gateW2 g2 ≤ B := Nat.le_trans (Nat.le_of_lt (gateW2_lt g2)) (by omega)
          have hT2le : gateWT g2 ≤ B := Nat.le_trans (Nat.le_of_lt (gateWT_lt g2)) (by omega)
          -- step 6: computeSameStmt
          have rSame := computeSameStmt_spec (w := encodeQuantumCircuit c) B g1 g2 ρc5 pEnd hcc5
            (by dsimp [ρc5, ρc4, ρc3]; simp [setR_eq_ite])
            (by dsimp [ρc5, ρc4, ρc3]; simp [setR_eq_ite])
            (by dsimp [ρc5, ρc4, ρc3]; simp [setR_eq_ite])
            (by dsimp [ρc5, ρc4, ρc3]; simp [setR_eq_ite])
            (by dsimp [ρc5]; simp [setR_eq_ite])
            (by dsimp [ρc5]; simp [setR_eq_ite])
            (by dsimp [ρc5]; simp [setR_eq_ite])
            (by dsimp [ρc5]; simp)
            (by dsimp [ρc5, ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hSm)
            (by omega)
          let ρc6 := setR ρc5 rTSame (if sameQGate g1 g2 then 1 else 0)
          let ρc7 := setR ρc5 rTSame 0
          have hcc7 : Clean ρc7 := hcc5.setR rTSame (by decide) 0
          -- step 7: whileDec rTSame (setBit 0 rTTop; setBit 0 rTIdx)
          have rMark : ArrRuns (encodeQuantumCircuit c)
              (.whileDec rTSame (.seq (.setBit 0 rTTop) (.setBit 0 rTIdx)))
              ρc6 pEnd A ρc7 pEnd A' (4 * B + 12) [] := by
            cases hsm : sameQGate g1 g2 with
            | false =>
              have hAeq : A' = A := by
                dsimp only [A', A, cancelIdxState]
                simp only [hidxLt, ↓reduceDIte, hstk, htopLen]
                simp only [show sameQGate (c.gates[top]'htopLen) (c.gates[idx]'hidxLt) = false from hsm, Bool.false_eq_true, ↓reduceIte]
              rw [hAeq]
              have hρeq : ρc6 = ρc7 := by simp [ρc6, ρc7, hsm]
              rw [hρeq]
              exact ⟨2, by omega, .whileDecZ (by simp [ρc7])⟩
            | true =>
              have hAeq : A' = setArr (setArr A 0 top) 0 idx := by
                dsimp only [A', A, cancelIdxState]
                simp only [hidxLt, ↓reduceDIte, hstk, htopLen]
                simp only [show sameQGate (c.gates[top]'htopLen) (c.gates[idx]'hidxLt) = true from hsm, ↓reduceIte]
              rw [hAeq]
              have h1e : ρc6 rTSame = 1 := by simp [ρc6, hsm]
              have htopEq : ρc7 rTTop = top := by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd, ρc]; simp [setR_eq_ite]
              have hidxEq : ρc7 rTIdx = idx := by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd, idx]; simp [setR_eq_ite]; exact hTIdx
              have hs1 : ArrExec (encodeQuantumCircuit c) (.setBit 0 rTTop)
                  ρc7 pEnd A ρc7 pEnd (setArr A 0 top) (2 * top + 3) [] := by
                rw [← htopEq]; exact .setBit
              have hs2 : ArrExec (encodeQuantumCircuit c) (.setBit 0 rTIdx)
                  ρc7 pEnd (setArr A 0 top) ρc7 pEnd (setArr (setArr A 0 top) 0 idx) (2 * idx + 3) [] := by
                rw [← hidxEq]; exact .setBit
              have hexit : ArrExec (encodeQuantumCircuit c)
                  (.whileDec rTSame (.seq (.setBit 0 rTTop) (.setBit 0 rTIdx)))
                  ρc7 pEnd (setArr (setArr A 0 top) 0 idx)
                  ρc7 pEnd (setArr (setArr A 0 top) 0 idx) 2 [] := .whileDecZ (by simp [ρc7])
              have hseq : ArrExec (encodeQuantumCircuit c) (.seq (.setBit 0 rTTop) (.setBit 0 rTIdx))
                  ρc7 pEnd A ρc7 pEnd (setArr (setArr A 0 top) 0 idx) ((2 * top + 3) + (2 * idx + 3)) ([] ++ []) :=
                .seq hs1 hs2
              have hdecEq : setR ρc6 rTSame 0 = ρc7 := by simp [ρc6, ρc7]
              have hAll := ArrExec.whileDecS h1e (by rw [hdecEq]; exact hseq) hexit
              exact ⟨2 + ((2 * top + 3) + (2 * idx + 3)) + 1 + 2, by omega, by simpa using hAll⟩
          -- Combine checkCancelBody
          have rCheckBody := (ofRuns rSet1).seq ((ofRuns rFetch1').seq ((ofRuns rSave').seq
            ((ofRuns rSet2).seq ((ofRuns rFetch2').seq ((ofRuns rSame).seq rMark)))))
          obtain ⟨ccb, hccb, hecb⟩ := rCheckBody
          have hExitF : ArrExec (encodeQuantumCircuit c) (.whileDec rTFound checkCancelBody)
              ρc7 pEnd A' ρc7 pEnd A' 2 [] :=
            .whileDecZ (by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd]; simp [setR_eq_ite])
          have hF1 : ρc rTFound = 1 := by dsimp [ρc]; simp [setR_eq_ite]

          have hCheckLoopP : ArrRuns (encodeQuantumCircuit c) (.whileDec rTFound checkCancelBody)
              ρc p A ρc7 pEnd A' (2 + ccb + 1 + 2) [] :=
            ⟨2 + ccb + 1 + 2, Nat.le_refl _, by simpa using ArrExec.whileDecS hF1 hecb hExitF⟩
          refine ⟨ρc7, pEnd, hcc7, hLenB,
            by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite],
            by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hL2,
            by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd, idx]; simp [setR_eq_ite]; exact hTIdx,
            by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hFL,
            by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hG1,
            by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hG2,
            by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hG3,
            by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hPos,
            by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]; exact hTmp,
            by dsimp [ρc7, ρc5, ρc4]; simp [setR_eq_ite]; omega,
            by dsimp [ρc7, ρc5]; simp [setR_eq_ite]; exact hK2le,
            by dsimp [ρc7, ρc5]; simp [setR_eq_ite]; exact h12le,
            by dsimp [ρc7, ρc5]; simp [setR_eq_ite]; exact h22le,
            by dsimp [ρc7, ρc5]; simp [setR_eq_ite]; exact hT2le,
            by dsimp [ρc7, ρc5, ρc4, ρc3]; simp [setR_eq_ite]; exact hK1le,
            by dsimp [ρc7, ρc5, ρc4, ρc3]; simp [setR_eq_ite]; exact h11le,
            by dsimp [ρc7, ρc5, ρc4, ρc3]; simp [setR_eq_ite]; exact h21le,
            by dsimp [ρc7, ρc5, ρc4, ρc3]; simp [setR_eq_ite]; exact hT1le,
            by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd, ρc]; simp [setR_eq_ite],
            by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd]; simp [setR_eq_ite],
            by dsimp [ρc7, ρc5, ρc4, ρc3, ρc2, ρc1, ρcd, ρc]; simp [setR_eq_ite]; omega,
            by dsimp [ρc7]; simp,
            (hFT.seq hCheckLoopP).mono ?_⟩
          have hftB : idx * cb B 80 1 ≤ cb B 80 3 := by
            have hle : idx * cb B 80 1 ≤ (B + 1) * cb B 80 1 := Nat.mul_le_mul_right _ (by omega)
            have h2' : (B + 1) * cb B 80 1 = cb B 80 2 := by unfold cb; rw [Nat.pow_one, Nat.pow_two, Nat.mul_left_comm]
            exact Nat.le_trans hle (h2' ▸ cb_d (by omega))
          have hset1B : cb B ((Ex.reg rTTop).cc + 20) (max (Ex.reg rTTop).dd 1) ≤ cb B 40 3 :=
            Nat.le_trans (by simp [Ex.cc, Ex.dd, cb]; omega) (cb_d (d := 1) (d' := 3) (by omega))
          have hset2B : cb B ((Ex.reg rTIdx).cc + 20) (max (Ex.reg rTIdx).dd 1) ≤ cb B 40 3 :=
            Nat.le_trans (by simp [Ex.cc, Ex.dd, cb]; omega) (cb_d (d := 1) (d' := 3) (by omega))
          have hsaveB : cb B 200 1 ≤ cb B 200 3 := cb_d (by omega)
          have hsameB : cb B 600 1 ≤ cb B 600 3 := cb_d (by omega)
          have hmarkB : 4 * B + 12 ≤ cb B 20 3 :=
            Nat.le_trans (by unfold cb; rw [Nat.pow_one]; omega : 4 * B + 12 ≤ cb B 20 1) (cb_d (d := 1) (d' := 3) (by omega))
          unfold cb at hftB hset1B hset2B hsaveB hsameB hmarkB hccb ⊢
          have := one_le_pw B 3
          omega
      obtain ⟨ρe, pe, hce, hpe, heL, heL2, heIdx, heFL, heG1, heG2, heG3, hePos, heTmp,
        heCIdx, heK, he1, he2, heT, heK0, he10, he20, heT0, heSc, heFnd, heTop, heSm, hRun4⟩ := hStep4
      -- Step 5: inc rTIdx
      have rInc := Runs.inc (w := encodeQuantumCircuit c) rTIdx ρe pe
      let ρnext := setR ρe rTIdx (idx + 1)
      have hIncEq : setR ρe rTIdx (ρe rTIdx + 1) = ρnext := by rw [heIdx]
      rw [hIncEq] at rInc
      have rBody := (ofRuns rClrF).seq ((ofRuns rSetSc).seq (hRun4.seq (ofRuns rInc)))
      -- IH on rem
      obtain ⟨ρ', p', hc', hp', hL2', hFL', hG1', hG2', hG3', hPos', hTmp',
        hIdx', hK', h1', h2', hT', hIH⟩ := ih ρnext pe (by omega)
        (hce.setR rTIdx (by decide) (idx + 1)) hpe
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heL)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heL2)
        (by dsimp [ρnext]; simp; exact hidx1.symm)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heFL)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heG1)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heG2)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heG3)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact hePos)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heTmp)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heCIdx)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heK)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact he1)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact he2)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heT)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heK0)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact he10)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact he20)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heT0)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heSc)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heFnd)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heTop)
        (by dsimp [ρnext]; simp [setR_eq_ite]; exact heSm)
      rw [hidx1] at hIH
      obtain ⟨cb1, hcb1, heb1⟩ := rBody
      obtain ⟨ci, hci, hei⟩ := hIH
      refine ⟨ρ', p', hc', hp', hL2', hFL', hG1', hG2', hG3', hPos', hTmp',
        hIdx', hK', h1', h2', hT', ⟨2 + cb1 + 1 + ci, ?_, by
          have hComb := ArrExec.whileDecS hL heb1 hei
          simpa only [List.nil_append] using hComb⟩⟩
      have hclrB : 6 * ρd rTFound + 2 ≤ cb B 20 3 := by
        have hf : ρd rTFound ≤ B := by dsimp [ρd]; simp [setR_eq_ite]; exact hFnd
        exact Nat.le_trans (by unfold cb; rw [Nat.pow_one]; omega : 6 * ρd rTFound + 2 ≤ cb B 20 1) (cb_d (d := 1) (d' := 3) (by omega))
      have hsetB : cb B ((Ex.reg rTIdx).cc + 20) (max (Ex.reg rTIdx).dd 1) ≤ cb B 40 3 :=
        Nat.le_trans (by simp [Ex.cc, Ex.dd, cb]; omega) (cb_d (d := 1) (d' := 3) (by omega))
      have hstep : 2 + cb1 + 1 ≤ cb B 18000 3 := by
        unfold cb at hcb1 hclrB hsetB ⊢; have := one_le_pw B 3; omega
      rw [Nat.succ_mul]; omega
  -- Instantiate Pass 1
  obtain ⟨ρ4, p4, hc4, hp4, hL24, hFL4, hG14, hG24, hG34, hPos4, hTmp4,
    hIdx4, hK4, h14, h24, hT4, hP1⟩ := hPass1 c.gates.length ρ3 (encodeQuantumCircuit c).length
    (Nat.le_refl _) hc3 hLenB
    (by dsimp [ρ3, ρ2]; simp [setR_eq_ite])
    (by dsimp [ρ3, ρ2]; simp [setR_eq_ite])
    (by dsimp [ρ3]; simp)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rFL (by decide))
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG1 (by decide))
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG2 (by decide))
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG3 (by decide))
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCPos (by decide))
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCTmp (by decide))
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCIdx (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCKnd (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCW1 (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCW2 (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCWT (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rTKnd0 (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rTW10 (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rTW20 (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rTWT0 (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rTScan (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rTFound (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rTTop (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rTSame (by decide)]; omega)
  rw [Nat.sub_self] at hP1
  -- 6. Clear rCIdx
  have rClrIdx := clear_spec (w := encodeQuantumCircuit c) rCIdx ρ4 p4
  let ρ5 := setR ρ4 rCIdx 0
  have hc5 : Clean ρ5 := hc4.setR rCIdx (by decide) 0
  -- 7. Pass 2: emit uncancelled gates
  let AFin := (cancelIdxState c.gates c.gates.length).2
  let pass2Body : ArrStmt NR :=
    .seq (.ifBit 0 rCIdx (.base .skip) (.seq (.base fetchGateStmt) (.base emitFetchedGateClean)))
      (.base (.inc rCIdx))
  have hPass2 : ∀ (rem : Nat) (ρ : Regs NR) (p : Nat),
      rem ≤ c.gates.length → Clean ρ → p ≤ B →
      ρ rCL2 = rem → ρ rCIdx = c.gates.length - rem →
      ρ rFL = 0 → ρ rG1 = 0 → ρ rG2 = 0 → ρ rG3 = 0 →
      ρ rCPos = 0 → ρ rCTmp = 0 →
      ρ rCKnd ≤ B → ρ rCW1 ≤ B → ρ rCW2 ≤ B → ρ rCWT ≤ B →
      ∃ ρ' p', ArrRuns (encodeQuantumCircuit c) (.whileDec rCL2 pass2Body)
        ρ p AFin ρ' p' AFin (rem * cb B 7000 3 + 2)
        (encodeQuantumGates (filterByIdx (fun j => !(AFin 0 j)) (c.gates.length - rem) (c.gates.drop (c.gates.length - rem)))) := by
    intro rem
    induction rem with
    | zero =>
      intro ρ p _ _ _ hL2 _ _ _ _ _ _ _ _ _ _ _
      simp only [Nat.sub_zero, List.drop_length, filterByIdx, encodeQuantumGates]
      exact ⟨ρ, p, ⟨2, by omega, .whileDecZ hL2⟩⟩
    | succ rem ih =>
      intro ρ p hrem hc hp hL2 hIdx hFL hG1 hG2 hG3 hPos hTmp hK h1 h2 hT
      let idx := c.gates.length - (rem + 1)
      have hidxLt : idx < c.gates.length := by omega
      have hidx1 : c.gates.length - rem = idx + 1 := by omega
      have hdrop : c.gates.drop idx = (c.gates[idx]'hidxLt) :: c.gates.drop (idx + 1) :=
        List.drop_eq_getElem_cons hidxLt
      let g := c.gates[idx]'hidxLt
      let ρd := setR ρ rCL2 rem
      have hcd : Clean ρd := hc.setR rCL2 (by decide) rem
      have hIdxEq : ρd rCIdx = idx := by dsimp [ρd, idx]; simp [setR_eq_ite]; exact hIdx
      cases hbit : AFin 0 idx with
      | true =>
        have hIf : ArrRuns (encodeQuantumCircuit c)
            (.ifBit 0 rCIdx (.base .skip) (.seq (.base fetchGateStmt) (.base emitFetchedGateClean)))
            ρd p AFin ρd p AFin (2 * B + 3) [] :=
          ⟨2 * ρd rCIdx + 3 + 0, by omega, .ifBitT (by rw [hIdxEq]; exact hbit) (.base (.skip _ _))⟩
        have rInc := Runs.inc (w := encodeQuantumCircuit c) rCIdx ρd p
        let ρnext := setR ρd rCIdx (idx + 1)
        rw [hIdxEq] at rInc
        have rBody := hIf.seq (ofRuns rInc)
        obtain ⟨ρ', p', hIH⟩ := ih ρnext p (by omega) (hcd.setR rCIdx (by decide) (idx + 1)) hp
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite])
          (by dsimp [ρnext]; simp; exact hidx1.symm)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact hFL)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact hG1)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact hG2)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact hG3)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact hPos)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact hTmp)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact hK)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact h1)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact h2)
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite]; exact hT)
        rw [hidx1] at hIH
        obtain ⟨cb1, hcb1, heb1⟩ := rBody
        obtain ⟨ci, hci, hei⟩ := hIH
        refine ⟨ρ', p', ⟨2 + cb1 + 1 + ci, ?_, ?_⟩⟩
        · have hstep : 2 + cb1 + 1 ≤ cb B 7000 3 := by
            have hlin : 2 * B + 10 ≤ cb B 10 3 :=
              Nat.le_trans (by unfold cb; rw [Nat.pow_one]; omega : 2 * B + 10 ≤ cb B 10 1) (cb_d (d := 1) (d' := 3) (by omega))
            unfold cb at hlin ⊢; omega
          rw [Nat.succ_mul]; omega
        · have hComb := ArrExec.whileDecS hL2 heb1 hei
          have hOutEq : ([] ++ []) ++ encodeQuantumGates (filterByIdx (fun j => !(AFin 0 j)) (idx + 1) (c.gates.drop (idx + 1))) =
              encodeQuantumGates (filterByIdx (fun j => !(AFin 0 j)) idx (c.gates.drop idx)) := by
            rw [hdrop]; simp [filterByIdx, hbit]
          rw [hOutEq] at hComb; exact hComb
      | false =>
        have hFetch := fetchGateStmt_spec c B ρd p hcd
          (by dsimp [ρd]; simp [setR_eq_ite]; exact hFL)
          (by dsimp [ρd]; simp [setR_eq_ite]; exact hG1)
          (by dsimp [ρd]; simp [setR_eq_ite]; exact hG2)
          (by dsimp [ρd]; simp [setR_eq_ite]; exact hG3)
          (by dsimp [ρd]; simp [setR_eq_ite]; exact hPos)
          (by dsimp [ρd]; simp [setR_eq_ite]; exact hTmp)
          (by rw [hIdxEq]; exact hidxLt) hp
          (by dsimp [ρd]; simp [setR_eq_ite]; exact hK)
          (by dsimp [ρd]; simp [setR_eq_ite]; exact h1)
          (by dsimp [ρd]; simp [setR_eq_ite]; exact h2)
          (by dsimp [ρd]; simp [setR_eq_ite]; exact hT) hB10
        let ρf := setR (setR (setR (setR ρd rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g)
        have hcf : Clean ρf := (((hcd.setR rCKnd (by decide) _).setR rCW1 (by decide) _).setR rCW2 (by decide) _).setR rCWT (by decide) _
        have hFetch' : Runs (encodeQuantumCircuit c) fetchGateStmt ρd p ρf (encodeQuantumCircuit c).length (cb B 6000 3) [] := by
          simpa only [ρf, g, hIdxEq] using hFetch
        have rEmit := emitFetchedGateClean_spec (w := encodeQuantumCircuit c) B g ρf (encodeQuantumCircuit c).length hcf
          (by dsimp [ρf]; simp [setR_eq_ite])
          (by dsimp [ρf]; simp [setR_eq_ite])
          (by dsimp [ρf]; simp [setR_eq_ite])
          (by dsimp [ρf]; simp) (by omega)
        have rFE := (ofRuns (A := AFin) hFetch').seq (ofRuns (A := AFin) rEmit)
        obtain ⟨cfe, hcfe, hefe⟩ := rFE
        have hIf : ArrRuns (encodeQuantumCircuit c)
            (.ifBit 0 rCIdx (.base .skip) (.seq (.base fetchGateStmt) (.base emitFetchedGateClean)))
            ρd p AFin ρf (encodeQuantumCircuit c).length AFin (2 * B + 3 + (cb B 6000 3 + cb B 500 1 + 1))
            (encodeQuantumGate g) :=
          ⟨2 * ρd rCIdx + 3 + (cfe + 1), by omega, by simpa using ArrExec.ifBitF (by rw [hIdxEq]; exact hbit) hefe⟩
        have rInc := Runs.inc (w := encodeQuantumCircuit c) rCIdx ρf (encodeQuantumCircuit c).length
        let ρnext := setR ρf rCIdx (idx + 1)
        have hIdxEqF : ρf rCIdx = idx := by dsimp [ρf]; simp [setR_eq_ite]; exact hIdxEq
        rw [hIdxEqF] at rInc
        have rBody := hIf.seq (ofRuns rInc)
        obtain ⟨ρ', p', hIH⟩ := ih ρnext (encodeQuantumCircuit c).length (by omega)
          (hcf.setR rCIdx (by decide) (idx + 1)) hLenB
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite])
          (by dsimp [ρnext]; simp; exact hidx1.symm)
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite]; exact hFL)
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite]; exact hG1)
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite]; exact hG2)
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite]; exact hG3)
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite]; exact hPos)
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite]; exact hTmp)
          (by dsimp [ρnext, ρf]; simp [setR_eq_ite]; exact Nat.le_trans (gateKind_lt g) (by omega))
          (by dsimp [ρnext, ρf]; simp [setR_eq_ite]; exact Nat.le_trans (Nat.le_of_lt (gateW1_lt g)) (by omega))
          (by dsimp [ρnext, ρf]; simp [setR_eq_ite]; exact Nat.le_trans (Nat.le_of_lt (gateW2_lt g)) (by omega))
          (by dsimp [ρnext, ρf]; simp [setR_eq_ite]; exact Nat.le_trans (Nat.le_of_lt (gateWT_lt g)) (by omega))
        rw [hidx1] at hIH
        obtain ⟨cb1, hcb1, heb1⟩ := rBody
        obtain ⟨ci, hci, hei⟩ := hIH
        refine ⟨ρ', p', ⟨2 + cb1 + 1 + ci, ?_, ?_⟩⟩
        · have h500 : cb B 500 1 ≤ cb B 500 3 := cb_d (by omega)
          have hlin : 2 * B + 10 ≤ cb B 10 3 :=
            Nat.le_trans (by unfold cb; rw [Nat.pow_one]; omega : 2 * B + 10 ≤ cb B 10 1) (cb_d (d := 1) (d' := 3) (by omega))
          have hstep : 2 + cb1 + 1 ≤ cb B 7000 3 := by
            unfold cb at h500 hlin hcb1 ⊢; have := one_le_pw B 3; omega
          rw [Nat.succ_mul]; omega
        · have hComb := ArrExec.whileDecS hL2 heb1 hei
          have hOutEq : (encodeQuantumGate g ++ []) ++ encodeQuantumGates (filterByIdx (fun j => !(AFin 0 j)) (idx + 1) (c.gates.drop (idx + 1))) =
              encodeQuantumGates (filterByIdx (fun j => !(AFin 0 j)) idx (c.gates.drop idx)) := by
            rw [hdrop]; simp [filterByIdx, hbit, encodeQuantumGates, g]
          rw [hOutEq] at hComb; exact hComb
  -- Instantiate Pass 2
  obtain ⟨ρ6, p6, hP2⟩ := hPass2 c.gates.length ρ5 p4 (Nat.le_refl _) hc5 hp4
    (by dsimp [ρ5]; simp [setR_eq_ite]; exact hL24)
    (by dsimp [ρ5]; simp)
    (by dsimp [ρ5]; simp [setR_eq_ite]; exact hFL4)
    (by dsimp [ρ5]; simp [setR_eq_ite]; exact hG14)
    (by dsimp [ρ5]; simp [setR_eq_ite]; exact hG24)
    (by dsimp [ρ5]; simp [setR_eq_ite]; exact hG34)
    (by dsimp [ρ5]; simp [setR_eq_ite]; exact hPos4)
    (by dsimp [ρ5]; simp [setR_eq_ite]; exact hTmp4)
    (by dsimp [ρ5]; simp [setR_eq_ite]; exact hK4)
    (by dsimp [ρ5]; simp [setR_eq_ite]; exact h14)
    (by dsimp [ρ5]; simp [setR_eq_ite]; exact h24)
    (by dsimp [ρ5]; simp [setR_eq_ite]; exact hT4)
  simp only [Nat.sub_self, List.drop_zero] at hP2
  rw [cancelAdjT_eq_filterByIdx] at hP2
  -- Combine all 7 phases
  have hAll := (ofRuns rHdr).seq ((ofRuns rEmitHdr).seq ((ofRuns rCnt).seq
    ((ofRuns rClrTIdx).seq (hP1.seq ((ofRuns rClrIdx).seq hP2)))))
  have hOutEq : [] ++ (encodeHeader c.ancillas c.output.val ++ ([] ++ ([] ++ ([] ++ ([] ++
      encodeQuantumGates (cancelAdjT c.gates)))))) =
      encodeQuantumCircuit (cancelAdjTCircuit c) := by
    simp [encodeQuantumCircuit, cancelAdjTCircuit]
  rw [hOutEq] at hAll
  refine ⟨ρ6, p6, AFin, hAll.mono ?_⟩
  have h1 : cb B 410 2 ≤ cb B 410 4 := cb_d (by omega)
  have h2 : cb B 220 1 ≤ cb B 220 4 := cb_d (by omega)
  have h3 : cb B 1600 3 ≤ cb B 1600 4 := cb_d (by omega)
  have h4 : 6 * ρ2 rTIdx + 2 ≤ cb B 10 4 := by
    have hz : ρ2 rTIdx = 0 := by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rTIdx (by decide)
    rw [hz]; unfold cb; have := one_le_pw B 4; omega
  have h5 : 6 * ρ4 rCIdx + 2 ≤ cb B 10 4 :=
    Nat.le_trans (by unfold cb; rw [Nat.pow_one]; omega : 6 * ρ4 rCIdx + 2 ≤ cb B 10 1) (cb_d (d := 1) (d' := 4) (by omega))
  have h6 : c.gates.length * cb B 18000 3 ≤ cb B 18000 4 := by
    unfold cb
    calc c.gates.length * (18000 * (B + 1) ^ 3)
        ≤ (B + 1) * (18000 * (B + 1) ^ 3) := Nat.mul_le_mul_right _ (by omega)
      _ = 18000 * ((B + 1) ^ 3 * (B + 1)) := by rw [Nat.mul_left_comm, Nat.mul_comm (B + 1)]
      _ = 18000 * (B + 1) ^ 4 := by rw [← Nat.pow_succ]
  have h7 : c.gates.length * cb B 7000 3 ≤ cb B 7000 4 := by
    unfold cb
    calc c.gates.length * (7000 * (B + 1) ^ 3)
        ≤ (B + 1) * (7000 * (B + 1) ^ 3) := Nat.mul_le_mul_right _ (by omega)
      _ = 7000 * ((B + 1) ^ 3 * (B + 1)) := by rw [Nat.mul_left_comm, Nat.mul_comm (B + 1)]
      _ = 7000 * (B + 1) ^ 4 := by rw [← Nat.pow_succ]
  unfold cb at h1 h2 h3 h4 h5 h6 h7 ⊢
  have := one_le_pw B 4
  omega

/-- **HEADLINE P-UNIFORMITY THEOREM (PROVED, ZERO `sorry`).**
    `cancelAdjTCircuit` unconditionally preserves `PUniformQuantum` for every P-uniform,
    polynomial-size quantum circuit family. -/
theorem cancelAdjT_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => cancelAdjTCircuit (f n)) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  let B : Nat → Nat := fun n => 4 * (n + (f n).ancillas) + (f n).gates.length + Lb n + 20
  have hB1 : PolyBounded (fun n => B n + 1) :=
    PolyBounded.add
      (PolyBounded.add
        (PolyBounded.add
          (PolyBounded.add (PolyBounded.scale 4 (PolyBounded.add hn hAnc)) hGates) hLb)
        (PolyBounded.const 20))
      (PolyBounded.const 1)
  have hcost : PolyBounded (fun n => cb (B n) 40000 4) :=
    PolyBounded.mono (fun _ => Nat.le_refl _)
      (PolyBounded.scale 40000 (polyBounded_pow hB1 4))
  unfold PUniformQuantum
  refine arr_polyTime_compose hU cancelAdjTEmitter
    (fun n => encodeQuantumCircuit (cancelAdjTCircuit (f n)))
    (fun n => cb (B n) 40000 4) hcost ?_
  intro n
  obtain ⟨ρ, p, A', c, hc, he⟩ :=
    cancelAdjTEmitter_spec (f n) (B n) (by dsimp [B]; have := hlen n; omega)
  exact ⟨ρ, p, A', c, hc, he⟩

end CancelAdjTUniform
end PvsBQP
