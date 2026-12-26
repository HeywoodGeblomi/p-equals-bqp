import CommuteCancelCore
import PropBasisUniform

/-!
# Unconditional P-Uniformity of `cancelCommuting` & `normalizeConeCommute`, Strict Separation, and Tightened Residual

1. Compiles `CommuteCancelCore.cancelCommuting` into a 2-pass polynomial-time
   `BitArrayRM.ArrStmt NR` emitter `cancelCommutingEmitter`, proving
   `cancelCommuting_pUniform`, `reduceCommuteBasisHT_pUniform`,
   `normalizeConeCommute_pUniform`, and the four composed `UniformP` theorems.
2. Constructs an explicit P-uniform, poly-size witness `coneCommuteWitnessFamily`
   and proves `coneCommuteWitnessFamily_strict_separation`: it simultaneously
   violates `LogHadamard`, `LogToffoli`, `SplitLogToffoli`, and their compositions
   with `normalizeConeH`, `normalizeConeHT`, and `normalizeConeBasisHT`, yet
   collapses to `0` post-H Toffolis under `normalizeConeCommute` and lands in
   `UniformP`.
3. Defines `NormalizedConeCommuteCoreCompressionOpen` and proves exact biconditionals
   with `NormalizedConeBasisHTCoreCompressionOpen`,
   `InterleavedInterferenceCompressionOpen`, and `P_eq_BQP_uniform`.
-/

namespace PvsBQP
namespace CommuteCancelUniform

open RM ReduceHUniform BitArrayRM SparseHadamardAttack InterferenceAttack FinalInterferenceAttack
open ElimZeroCtrlUniform CancelAdjTUniform NormalizeConeHTUniform
open PropBasisCore PropBasisUniform CommuteCancelCore

/-! ## 1. Index-Stack Characterization of `cancelCommutingGates` -/

/-- Backward scan on surviving index stack `stk` (in decreasing order) matching
    `tryCancelComm`, returning `some (j, stk')` when `gs[k]` cancels with `gs[j]`. -/
def tryCancelIdx {m : Nat} (gs : List (QGate m)) (g : QGate m) :
    List Nat → Option (Nat × List Nat)
  | [] => none
  | j :: rest =>
    if hj : j < gs.length then
      let gj := gs[j]'hj
      if sameQGate gj g then
        some (j, rest)
      else if gatesCommute gj g then
        match tryCancelIdx gs g rest with
        | some (hit, rest') => some (hit, j :: rest')
        | none => none
      else
        none
    else
      none

/-- Index-stack simulation of `cancelCommutingGates` tracking both the stack of
    surviving indices (in decreasing order) and the bit-array `cancelled` mask on
    array `0`. -/
def commIdxState {m : Nat} (gs : List (QGate m)) : Nat → List Nat × Arrs
  | 0 => ([], arrs0)
  | k + 1 =>
    let (stk, A) := commIdxState gs k
    if hk : k < gs.length then
      match tryCancelIdx gs (gs[k]'hk) stk with
      | some (j, stk') => (stk', setArr (setArr A 0 j) 0 k)
      | none => (k :: stk, A)
    else
      (stk, A)

/-- Direct bit-array backward scan for the first surviving gate `< m` that cancels
    with `g` across commuting surviving gates, matching `cancelCommutingEmitter`. -/
def findCancel {m : Nat} (gs : List (QGate m)) (g : QGate m) (A : Arrs) : Nat → Option Nat
  | 0 => none
  | j + 1 =>
    if A 0 j = true then
      findCancel gs g A j
    else if hj : j < gs.length then
      let gj := gs[j]'hj
      if sameQGate gj g then
        some j
      else if gatesCommute gj g then
        findCancel gs g A j
      else
        none
    else
      none

private theorem tryCancelIdx_props {m : Nat} (gs : List (QGate m)) (g : QGate m) :
    ∀ (stk : List Nat) (hit : Nat) (stk' : List Nat),
      stk.Pairwise (· > ·) →
      (∀ x ∈ stk, x < gs.length) →
      tryCancelIdx gs g stk = some (hit, stk') →
      hit ∈ stk ∧
      stk'.Pairwise (· > ·) ∧
      (∀ x, x ∈ stk' ↔ x ∈ stk ∧ x ≠ hit) := by
  intro stk
  induction stk with
  | nil => intro _ _ _ _ h; simp [tryCancelIdx] at h
  | cons j rest ih =>
    intro hit stk' hP hLt h
    have hj : j < gs.length := hLt j (List.mem_cons_self ..)
    have hP_rest : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hP).2
    have hj_gt : ∀ x ∈ rest, j > x := (List.pairwise_cons.mp hP).1
    have hLt_rest : ∀ x ∈ rest, x < gs.length := fun x hx => hLt x (List.mem_cons_of_mem _ hx)
    simp only [tryCancelIdx, hj, ↓reduceDIte] at h
    by_cases hsame : sameQGate (gs[j]'hj) g = true
    · simp only [hsame, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨List.mem_cons_self .., hP_rest, fun x => ?_⟩
      simp only [List.mem_cons]
      constructor
      · intro hx; exact ⟨Or.inr hx, fun heq => by subst heq; have := hj_gt x hx; omega⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact False.elim (hne rfl)
        · exact hx
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcomm : gatesCommute (gs[j]'hj) g = true
      · simp only [hcomm, ↓reduceIte] at h
        cases hrec : tryCancelIdx gs g rest with
        | none => simp [hrec] at h
        | some p =>
          rcases p with ⟨hit0, rest'⟩
          simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hhit, hP', hmem'⟩ := ih hit0 rest' hP_rest hLt_rest hrec
          refine ⟨List.mem_cons_of_mem _ hhit, ?_, fun x => ?_⟩
          · exact List.pairwise_cons.mpr ⟨fun x hx => hj_gt x ((hmem' x).mp hx).1, hP'⟩
          · simp only [List.mem_cons, hmem']
            constructor
            · rintro (rfl | ⟨hx, hne⟩)
              · exact ⟨Or.inl rfl, fun heq => by subst heq; have := hj_gt x hhit; omega⟩
              · exact ⟨Or.inr hx, hne⟩
            · rintro ⟨rfl | hx, hne⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx, hne⟩
      · simp only [hcomm, Bool.false_eq_true, ↓reduceIte] at h
        cases h

theorem commIdxState_inv {m : Nat} (gs : List (QGate m)) :
    ∀ k ≤ gs.length,
      let (stk, A) := commIdxState gs k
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
    dsimp only [commIdxState]
    have hk' : k < gs.length := by omega
    simp only [hk', ↓reduceDIte]
    have hLtLen : ∀ j ∈ (commIdxState gs k).1, j < gs.length := fun j hj =>
      Nat.lt_trans (hLt j hj) hk'
    cases htry : tryCancelIdx gs (gs[k]'hk') (commIdxState gs k).1 with
    | none =>
      refine ⟨List.pairwise_cons.mpr ⟨fun j hj => hLt j hj, hP⟩, fun j hj => ?_, fun j => ?_⟩
      · simp only [List.mem_cons] at hj
        rcases hj with rfl | hmem
        · omega
        · have := hLt j hmem; omega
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
    | some p =>
      rcases p with ⟨hit, stk'⟩
      obtain ⟨hhit, hP', hmem'⟩ := tryCancelIdx_props gs (gs[k]'hk') _ hit stk' hP hLtLen htry
      refine ⟨hP', fun j hj => by have := hLt j ((hmem' j).mp hj).1; omega, fun j => ?_⟩
      simp only [setArr, true_and]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, Bool.true_eq_false, false_iff, not_or]
        exact ⟨by omega, fun hmem => by have := hLt j ((hmem' j).mp hmem).1; omega⟩
      · simp only [hjk, ↓reduceIte]
        by_cases hjhit : j = hit
        · subst hjhit
          simp only [↓reduceIte, Bool.true_eq_false, false_iff, not_or]
          exact ⟨by have := hLt j hhit; omega, fun hmem => ((hmem' j).mp hmem).2 rfl⟩
        · simp only [hjhit, ↓reduceIte]
          rw [hArr j, hmem' j]
          constructor
          · rintro (hge | hmem)
            · exact Or.inl (by omega)
            · exact Or.inr ⟨hmem, hjhit⟩
          · rintro (hge | ⟨hmem, _⟩)
            · exact Or.inl (by omega)
            · exact Or.inr hmem

theorem findCancel_eq_tryCancelIdx {m : Nat} (gs : List (QGate m)) (k : Nat) (hk : k < gs.length) :
    findCancel gs (gs[k]'hk) (commIdxState gs k).2 k =
      (tryCancelIdx gs (gs[k]'hk) (commIdxState gs k).1).map Prod.fst := by
  obtain ⟨hP, hLt, hArr⟩ := commIdxState_inv gs k (by omega)
  have hgen : ∀ (n : Nat) (stk : List Nat),
      n ≤ k →
      stk.Pairwise (· > ·) →
      (∀ j ∈ stk, j < n) →
      (∀ j, j < n → ((commIdxState gs k).2 0 j = false ↔ j ∈ stk)) →
      findCancel gs (gs[k]'hk) (commIdxState gs k).2 n =
        (tryCancelIdx gs (gs[k]'hk) stk).map Prod.fst := by
    intro n
    induction n with
    | zero =>
      intro stk _ _ hLt0 _
      cases stk with
      | nil => rfl
      | cons x _ => have := hLt0 x (List.mem_cons_self ..); omega
    | succ n ih =>
      intro stk hnk hPs hLts hiff
      simp only [findCancel]
      cases hbit : (commIdxState gs k).2 0 n with
      | true =>
        simp only [↓reduceIte]
        have hnotmem : n ∉ stk := by
          intro hmem
          have := (hiff n (by omega)).mpr hmem
          rw [hbit] at this; cases this
        exact ih stk (by omega) hPs
          (fun j hj => by
            have := hLts j hj
            have hne : j ≠ n := fun h => hnotmem (h ▸ hj)
            omega)
          (fun j hj => hiff j (by omega))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmemn : n ∈ stk := (hiff n (by omega)).mp hbit
        cases stk with
        | nil => cases hmemn
        | cons top rest =>
          have htop_eq : top = n := by
            have htop_lt : top < n + 1 := hLts top (List.mem_cons_self ..)
            simp only [List.mem_cons] at hmemn
            rcases hmemn with rfl | hrest
            · rfl
            · have := (List.pairwise_cons.mp hPs).1 n hrest; omega
          rw [htop_eq] at hPs ⊢
          have hnlen : n < gs.length := by omega
          simp only [hnlen, ↓reduceDIte, tryCancelIdx]
          by_cases hsame : sameQGate (gs[n]'hnlen) (gs[k]'hk) = true
          · simp [hsame]
          · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
            by_cases hcomm : gatesCommute (gs[n]'hnlen) (gs[k]'hk) = true
            · simp only [hcomm, ↓reduceIte]
              have hP_rest : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hPs).2
              have hLt_rest : ∀ j ∈ rest, j < n := fun j hj => (List.pairwise_cons.mp hPs).1 j hj
              have hiff_rest : ∀ j, j < n → ((commIdxState gs k).2 0 j = false ↔ j ∈ rest) := by
                intro j hj
                rw [hiff j (by omega), htop_eq]
                simp only [List.mem_cons]
                exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩
              rw [ih rest (by omega) hP_rest hLt_rest hiff_rest]
              cases tryCancelIdx gs (gs[k]'hk) rest <;> rfl
            · simp [hcomm]
  exact hgen k (commIdxState gs k).1 (Nat.le_refl _) hP hLt (fun j hj => by
    rw [hArr j]
    exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩)

private theorem tryCancelIdx_map {m : Nat} (gs : List (QGate m)) (g : QGate m) :
    ∀ (stk : List Nat),
      (∀ j ∈ stk, j < gs.length) →
      match tryCancelIdx gs g stk with
      | some (_, stk') =>
        tryCancelComm g (stk.filterMap (fun j => gs[j]?)) =
          some (stk'.filterMap (fun j => gs[j]?))
      | none =>
        tryCancelComm g (stk.filterMap (fun j => gs[j]?)) = none := by
  intro stk
  induction stk with
  | nil => intro _; simp [tryCancelIdx, tryCancelComm]
  | cons j rest ih =>
    intro hLt
    have hj : j < gs.length := hLt j (List.mem_cons_self ..)
    have hLt_rest : ∀ x ∈ rest, x < gs.length := fun x hx => hLt x (List.mem_cons_of_mem _ hx)
    simp only [tryCancelIdx, hj, ↓reduceDIte, List.filterMap_cons, List.getElem?_eq_getElem hj,
      tryCancelComm]
    by_cases hsame : sameQGate (gs[j]'hj) g = true
    · simp [hsame]
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
      by_cases hcomm : gatesCommute (gs[j]'hj) g = true
      · simp only [hcomm, ↓reduceIte]
        have hrec := ih hLt_rest
        cases hti : tryCancelIdx gs g rest with
        | none =>
          rw [hti] at hrec; simp [hrec]
        | some p =>
          rw [hti] at hrec; simp [hrec, List.getElem?_eq_getElem hj]
      · simp [hcomm]

theorem commIdxState_eq_cancelCommutingAux {m : Nat} (gs : List (QGate m)) :
    ∀ k ≤ gs.length,
      cancelCommutingAux ((commIdxState gs k).1.filterMap (fun j => gs[j]?)) (gs.drop k) =
        cancelCommutingGates gs := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [commIdxState, cancelCommutingGates]
  | succ k ih =>
    intro hk
    have hk' : k < gs.length := by omega
    have hprev := ih (by omega)
    rw [List.drop_eq_getElem_cons hk'] at hprev
    rw [← hprev]
    obtain ⟨_, hLt, _⟩ := commIdxState_inv gs k (by omega)
    have hLtLen : ∀ j ∈ (commIdxState gs k).1, j < gs.length := fun j hj =>
      Nat.lt_trans (hLt j hj) hk'
    have hmap := tryCancelIdx_map gs (gs[k]'hk') (commIdxState gs k).1 hLtLen
    dsimp only [commIdxState, cancelCommutingAux]
    simp only [hk', ↓reduceDIte]
    cases hti : tryCancelIdx gs (gs[k]'hk') (commIdxState gs k).1 with
    | none =>
      rw [hti] at hmap
      simp [hmap, List.getElem?_eq_getElem hk']
    | some p =>
      rw [hti] at hmap
      simp [hmap]

private theorem filterByIdx_append_singleton_local {α : Type} (f : Nat → Bool) :
    ∀ (i : Nat) (xs : List α) (a : α),
      filterByIdx f i (xs ++ [a]) =
        filterByIdx f i xs ++ (if f (i + xs.length) then [a] else [])
  | i, [], a => by simp [filterByIdx]
  | i, x :: xs, a => by
    simp only [List.cons_append, filterByIdx, List.length_cons]
    rw [filterByIdx_append_singleton_local f (i + 1) xs a]
    have hidx : i + 1 + xs.length = i + (xs.length + 1) := by omega
    rw [hidx]
    cases f i <;> simp

private theorem filterByIdx_eq_reverse_filterMap_local {α : Type} (gs : List α) (f : Nat → Bool) :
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
    | nil => rfl
    | cons a _ => exact absurd (hLt a (List.mem_cons_self ..)) (by omega)
  | succ k ih =>
    intro hk stk hP hLt hiff
    have htake : gs.take (k + 1) = gs.take k ++ [gs[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [htake, filterByIdx_append_singleton_local]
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
      have hknmem : k ∉ stk := fun h => by
        have := (hiff k (by omega)).mpr h; rw [hfk] at this; cases this
      have hLt' : ∀ j ∈ stk, j < k := fun j hj => by
        have h1 := hLt j hj
        have hne : j ≠ k := fun e => hknmem (e ▸ hj)
        omega
      rw [ih (by omega) stk hP hLt' (fun j hj => hiff j (by omega))]
      simp

theorem cancelCommuting_eq_filterByIdx {m : Nat} (gs : List (QGate m)) :
    filterByIdx (fun j => !((commIdxState gs gs.length).2 0 j)) 0 gs =
      cancelCommutingGates gs := by
  obtain ⟨hP, hLt, hArr⟩ := commIdxState_inv gs gs.length (Nat.le_refl _)
  have h1 := filterByIdx_eq_reverse_filterMap_local gs
    (fun j => !((commIdxState gs gs.length).2 0 j)) gs.length (Nat.le_refl _)
    (commIdxState gs gs.length).1 hP hLt (fun j hj => by
      simp only [Bool.not_eq_true']
      rw [hArr j]
      exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩)
  rw [List.take_length] at h1
  have h2 := commIdxState_eq_cancelCommutingAux gs gs.length (Nat.le_refl _)
  simp only [List.drop_length, cancelCommutingAux] at h2
  rw [h1, h2]

/-! ## 2. Register Layout & `computeCommStmt` -/

abbrev rTDone : Rg := 15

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

@[simp] private theorem val_rTDone : rTDone.val = 15 := rfl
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

/-- `isValE r v` evaluates to `0` iff `ρ r = v`. -/
def isValE (r : Rg) (v : Nat) : Ex NR :=
  .add (.sub (.reg r) (.const v)) (.sub (.const v) (.reg r))

private theorem isValE_eval (r : Rg) (v : Nat) (ρ : Regs NR) :
    (isValE r v).eval ρ = 0 ↔ ρ r = v := by
  simp [isValE, Ex.eval]; omega

private theorem isValE_allLe (r : Rg) (v B : Nat) (ρ : Regs NR) (hr : ρ r ≤ B) (hv : v ≤ B) :
    (isValE r v).AllLe ρ B := by
  simp only [isValE, Ex.AllLe, Ex.eval]; omega

private theorem eqE_allLe (rA rB : Rg) (B : Nat) (ρ : Regs NR) (hA : ρ rA ≤ B) (hB : ρ rB ≤ B) :
    (eqE rA rB).AllLe ρ B := by
  simp only [eqE, Ex.AllLe, Ex.eval]; omega

private theorem not_mem_rCF_tmps_of_not_scratch (r : Rg) (hr : r ∉ scratch) :
    r ∉ rCF :: tmps := by
  intro hmem
  apply hr
  simp only [List.mem_cons] at hmem
  rcases hmem with rfl | ht
  · decide
  · exact tmps_sub r ht

/-- Clear `rTSame` if `ρ rA = ρ rB`, else leave `rTSame` unchanged. -/
def clearIfEq (rA rB : Rg) : Stmt NR :=
  ifE (eqE rA rB) (clear rTSame) .skip

private theorem clearIfEq_spec {w : List OutSym} (B : Nat) (rA rB : Rg)
    (hrA : rA ∉ scratch) (hrB : rB ∉ scratch)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hA : ρ rA ≤ B) (hB : ρ rB ≤ B) (hS : ρ rTSame ≤ 1) :
    Runs w (clearIfEq rA rB) ρ p
      (setR ρ rTSame (if ρ rA = ρ rB then 0 else ρ rTSame)) p (cb B 150 1) [] := by
  have hregs : ∀ r ∈ (eqE rA rB).regs, r ∉ rCF :: tmps := fun r hr => by
    simp only [eqE, Ex.regs, List.mem_append, List.mem_singleton] at hr
    rcases hr with (rfl | rfl) | (rfl | rfl)
    · exact not_mem_rCF_tmps_of_not_scratch r hrA
    · exact not_mem_rCF_tmps_of_not_scratch r hrB
    · exact not_mem_rCF_tmps_of_not_scratch r hrB
    · exact not_mem_rCF_tmps_of_not_scratch r hrA
  have hLe := eqE_allLe rA rB B ρ hA hB
  have hEv : (eqE rA rB).eval ρ = 0 ↔ ρ rA = ρ rB := by
    simp [eqE, Ex.eval]; omega
  by_cases heq : ρ rA = ρ rB
  · have hZ : (eqE rA rB).eval ρ = 0 := hEv.mpr heq
    have rClr := clear_spec (w := w) rTSame ρ p
    have rIf := ifE_spec (w := w) B (eqE rA rB) (clear rTSame) .skip ρ (setR ρ rTSame 0) p p
      (6 * ρ rTSame + 2) [] (hc rCF (by decide)) hc.tz hregs (by simp [eqE, Ex.need]) hLe
      (fun _ => rClr) (fun hnz => absurd hZ hnz)
    simp only [heq, ↓reduceIte]
    exact rIf.mono (by simp [eqE, Ex.cc, Ex.dd, cb, Nat.pow_one]; omega)
  · have hNZ : (eqE rA rB).eval ρ ≠ 0 := fun hz => heq (hEv.mp hz)
    have rIf := ifE_spec (w := w) B (eqE rA rB) (clear rTSame) .skip ρ ρ p p 0 []
      (hc rCF (by decide)) hc.tz hregs (by simp [eqE, Ex.need]) hLe
      (fun hz => absurd hz hNZ) (fun _ => Runs.skip ρ p)
    simp only [heq, ↓reduceIte, setR_of_eq ρ rTSame (ρ rTSame) rfl]
    exact rIf.mono (by simp [eqE, Ex.cc, Ex.dd, cb, Nat.pow_one]; omega)

/-- Clear `rTSame` if wire `rQ` is touched by gate `(rK, rW1, rW2, rWT)`. -/
def checkNotTouches (rQ rK rW1 rW2 rWT : Rg) : Stmt NR :=
  .seq (clearIfEq rQ rWT)
    (.seq (.ifZ rK .skip (clearIfEq rQ rW1))
      (ifE (isValE rK 2) (clearIfEq rQ rW2) .skip))

/-- Clear `rTSame` if wire `rQ` is a control of gate `(rK, rW1, rW2)`. -/
def checkNotCtrl (rQ rK rW1 rW2 : Rg) : Stmt NR :=
  .seq (.ifZ rK .skip (clearIfEq rQ rW1))
    (ifE (isValE rK 2) (clearIfEq rQ rW2) .skip)

/-- Helper predicate: is `q` a control wire of gate `g`? -/
private def gateIsCtrl {m : Nat} (g : QGate m) (q : Fin m) : Bool :=
  match g with
  | .x _ => false
  | .cnot c _ _ => decide (q = c)
  | .toffoli a b _ _ _ => decide (q = a) || decide (q = b)
  | .h _ => false

private theorem checkNotCtrl_spec {w : List OutSym} {m : Nat} (B : Nat)
    (rQ rK rW1 rW2 : Rg)
    (hrQ : rQ ∉ scratch) (hrK : rK ∉ scratch) (hrW1 : rW1 ∉ scratch) (hrW2 : rW2 ∉ scratch)
    (hQS : rQ ≠ rTSame) (hKS : rK ≠ rTSame) (h1S : rW1 ≠ rTSame) (h2S : rW2 ≠ rTSame)
    (q : Fin m) (g : QGate m) (hnotH : ∀ u, g ≠ .h u)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hQ : ρ rQ = q.val) (hK : ρ rK = gateKind g) (h1 : ρ rW1 = gateW1 g) (h2 : ρ rW2 = gateW2 g)
    (hQL : q.val ≤ B) (hKL : gateKind g ≤ B) (h1L : gateW1 g ≤ B) (h2L : gateW2 g ≤ B)
    (hB3 : 3 ≤ B) (hS : ρ rTSame ≤ 1) :
    Runs w (checkNotCtrl rQ rK rW1 rW2) ρ p
      (setR ρ rTSame (if gateIsCtrl g q = false then ρ rTSame else 0)) p (cb B 520 1) [] := by
  have hQne : ∀ v, setR ρ rTSame v rQ = q.val := fun v => by rw [setR_other _ _ hQS, hQ]
  have hKne : ∀ v, setR ρ rTSame v rK = gateKind g := fun v => by rw [setR_other _ _ hKS, hK]
  have h1ne : ∀ v, setR ρ rTSame v rW1 = gateW1 g := fun v => by rw [setR_other _ _ h1S, h1]
  have h2ne : ∀ v, setR ρ rTSame v rW2 = gateW2 g := fun v => by rw [setR_other _ _ h2S, h2]
  let v1 : Nat := if gateKind g = 0 then ρ rTSame else if q.val = gateW1 g then 0 else ρ rTSame
  have hv1le : v1 ≤ 1 := by
    dsimp [v1]
    by_cases hk0 : gateKind g = 0
    · simp [hk0, hS]
    · by_cases hq1 : q.val = gateW1 g <;> simp [hk0, hq1, hS]
  have r1 : Runs w (.ifZ rK .skip (clearIfEq rQ rW1)) ρ p (setR ρ rTSame v1) p (cb B 180 1) [] := by
    by_cases hk0 : gateKind g = 0
    · have hz : ρ rK = 0 := by rw [hK, hk0]
      have heq : setR ρ rTSame v1 = ρ := by
        dsimp [v1]; simp [hk0, setR_of_eq ρ rTSame (ρ rTSame) rfl]
      rw [heq]
      exact (Runs.ifZT hz (Runs.skip ρ p)).mono (by simp [cb, Nat.pow_one]; omega)
    · have hnz : ρ rK ≠ 0 := by rw [hK]; exact hk0
      have rC := clearIfEq_spec (w := w) B rQ rW1 hrQ hrW1 ρ p hc (by omega) (by omega) hS
      rw [hQ, h1] at rC
      have heq : (if q.val = gateW1 g then 0 else ρ rTSame) = v1 := by dsimp [v1]; simp [hk0]
      rw [heq] at rC
      exact (Runs.ifZF hnz rC).mono (by simp [cb, Nat.pow_one]; omega)
  let ρ1 := setR ρ rTSame v1
  have hc1 : Clean ρ1 := hc.setR rTSame (by decide) v1
  let v2 : Nat := if gateKind g = 2 then (if q.val = gateW2 g then 0 else v1) else v1
  have hregs2 : ∀ r ∈ (isValE rK 2).regs, r ∉ rCF :: tmps := fun r hr => by
    simp [isValE, Ex.regs] at hr; rw [hr]; exact not_mem_rCF_tmps_of_not_scratch rK hrK
  have hLe2 : (isValE rK 2).AllLe ρ1 B :=
    isValE_allLe rK 2 B ρ1 (by dsimp [ρ1]; rw [hKne]; exact hKL) (by omega)
  have r2 : Runs w (ifE (isValE rK 2) (clearIfEq rQ rW2) .skip) ρ1 p
      (setR ρ1 rTSame v2) p (cb B 320 1) [] := by
    by_cases hk2 : gateKind g = 2
    · have hz : (isValE rK 2).eval ρ1 = 0 := (isValE_eval rK 2 ρ1).mpr (by dsimp [ρ1]; rw [hKne, hk2])
      have rC := clearIfEq_spec (w := w) B rQ rW2 hrQ hrW2 ρ1 p hc1
        (by dsimp [ρ1]; rw [hQne]; exact hQL) (by dsimp [ρ1]; rw [h2ne]; exact h2L) (by simp [ρ1, hv1le])
      dsimp [ρ1] at rC; simp only [hQne, h2ne, setR_setR, setR_same] at rC
      have rIf := ifE_spec (w := w) B (isValE rK 2) (clearIfEq rQ rW2) .skip ρ1 (setR ρ1 rTSame v2)
        p p (cb B 150 1) [] (hc1 rCF (by decide)) hc1.tz hregs2 (by simp [isValE, Ex.need]) hLe2
        (fun _ => by
          have hv2 : setR ρ1 rTSame v2 = setR ρ rTSame (if q.val = gateW2 g then 0 else v1) := by
            simp [ρ1, v2, hk2]
          rw [hv2]; exact rC)
        (fun hnz => absurd hz hnz)
      exact rIf.mono (by simp [isValE, Ex.cc, Ex.dd, cb, Nat.pow_one]; omega)
    · have hnz : (isValE rK 2).eval ρ1 ≠ 0 := fun hz =>
        hk2 (by have := (isValE_eval rK 2 ρ1).mp hz; dsimp [ρ1] at this; rw [hKne] at this; exact this)
      have hv2 : setR ρ1 rTSame v2 = ρ1 := by simp [ρ1, v2, hk2]
      rw [hv2]
      have rIf := ifE_spec (w := w) B (isValE rK 2) (clearIfEq rQ rW2) .skip ρ1 ρ1 p p 0 []
        (hc1 rCF (by decide)) hc1.tz hregs2 (by simp [isValE, Ex.need]) hLe2
        (fun hz => absurd hz hnz) (fun _ => Runs.skip ρ1 p)
      exact rIf.mono (by simp [isValE, Ex.cc, Ex.dd, cb, Nat.pow_one]; omega)
  have hv2eq : v2 = if gateIsCtrl g q = false then ρ rTSame else 0 := by
    cases g with
    | x t => simp [v2, v1, gateKind, gateIsCtrl]
    | cnot c t _ =>
      dsimp [v2, v1, gateKind, gateW1, gateIsCtrl]
      by_cases hqc : q = c
      · subst hqc; simp
      · have hne : q.val ≠ c.val := fun h => hqc (Fin.ext h)
        simp [hqc, hne]
    | toffoli a b t _ _ =>
      dsimp [v2, v1, gateKind, gateW1, gateW2, gateIsCtrl]
      by_cases hqa : q = a <;> by_cases hqb : q = b
      · subst hqa; subst hqb; simp
      · subst hqa; simp
      · subst hqb; simp
      · have hnea : q.val ≠ a.val := fun h => hqa (Fin.ext h)
        have hneb : q.val ≠ b.val := fun h => hqb (Fin.ext h)
        simp [hqa, hqb, hnea, hneb]
    | h u => exact False.elim (hnotH u rfl)
  have hcomb := (r1.seq r2).mono (C' := cb B 520 1) (by simp [cb, Nat.pow_one]; omega)
  simp only [ρ1, setR_setR, hv2eq, List.append_nil] at hcomb
  exact hcomb

private theorem checkNotTouches_spec {w : List OutSym} {m : Nat} (B : Nat)
    (rQ rK rW1 rW2 rWT : Rg)
    (hrQ : rQ ∉ scratch) (hrK : rK ∉ scratch) (hrW1 : rW1 ∉ scratch)
    (hrW2 : rW2 ∉ scratch) (hrWT : rWT ∉ scratch)
    (hQS : rQ ≠ rTSame) (hKS : rK ≠ rTSame) (h1S : rW1 ≠ rTSame)
    (h2S : rW2 ≠ rTSame) (_hTS : rWT ≠ rTSame)
    (q : Fin m) (g : QGate m) (hnotH : ∀ u, g ≠ .h u)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hQ : ρ rQ = q.val) (hK : ρ rK = gateKind g) (h1 : ρ rW1 = gateW1 g)
    (h2 : ρ rW2 = gateW2 g) (hT : ρ rWT = gateWT g)
    (hQL : q.val ≤ B) (hKL : gateKind g ≤ B) (h1L : gateW1 g ≤ B)
    (h2L : gateW2 g ≤ B) (hTL : gateWT g ≤ B)
    (hB3 : 3 ≤ B) (hS : ρ rTSame ≤ 1) :
    Runs w (checkNotTouches rQ rK rW1 rW2 rWT) ρ p
      (setR ρ rTSame (if gateTouches g q = false then ρ rTSame else 0)) p (cb B 700 1) [] := by
  have r1 := clearIfEq_spec (w := w) B rQ rWT hrQ hrWT ρ p hc (by omega) (by omega) hS
  rw [hQ, hT] at r1
  let v1 := if q.val = gateWT g then 0 else ρ rTSame
  let ρ1 := setR ρ rTSame v1
  have hc1 : Clean ρ1 := hc.setR rTSame (by decide) v1
  have hv1le : v1 ≤ 1 := by
    dsimp [v1]; by_cases hqt : q.val = gateWT g <;> simp [hqt, hS]
  have r2 := checkNotCtrl_spec (w := w) B rQ rK rW1 rW2 hrQ hrK hrW1 hrW2 hQS hKS h1S h2S
    q g hnotH ρ1 p hc1
    (by dsimp [ρ1]; rw [setR_other _ _ hQS, hQ]) (by dsimp [ρ1]; rw [setR_other _ _ hKS, hK])
    (by dsimp [ρ1]; rw [setR_other _ _ h1S, h1]) (by dsimp [ρ1]; rw [setR_other _ _ h2S, h2])
    hQL hKL h1L h2L hB3 (by simp [ρ1, hv1le])
  have hcomb := (r1.seq r2).mono (C' := cb B 700 1) (by simp [cb, Nat.pow_one]; omega)
  simp only [ρ1, setR_setR, setR_same, List.append_nil] at hcomb
  have hval : (if gateIsCtrl g q = false then v1 else 0) =
      if gateTouches g q = false then ρ rTSame else 0 := by
    cases g with
    | x t =>
      dsimp [v1, gateIsCtrl, gateTouches, gateWT]
      by_cases hqt : q = t
      · subst hqt; simp
      · have hne : q.val ≠ t.val := fun h => hqt (Fin.ext h)
        simp [hqt, hne]
    | cnot c t _ =>
      dsimp [v1, gateIsCtrl, gateTouches, gateWT]
      by_cases hqc : q = c <;> by_cases hqt : q = t
      · subst hqc; subst hqt; simp
      · subst hqc; simp
      · subst hqt; simp
      · have hnet : q.val ≠ t.val := fun h => hqt (Fin.ext h)
        simp [hqc, hqt, hnet]
    | toffoli a b t _ _ =>
      dsimp [v1, gateIsCtrl, gateTouches, gateWT]
      by_cases hqa : q = a <;> by_cases hqb : q = b <;> by_cases hqt : q = t
      · subst hqa; subst hqb; subst hqt; simp
      · subst hqa; subst hqb; simp
      · subst hqa; subst hqt; simp
      · subst hqa; simp
      · subst hqb; subst hqt; simp
      · subst hqb; simp
      · subst hqt; simp
      · have hnet : q.val ≠ t.val := fun h => hqt (Fin.ext h)
        simp [hqa, hqb, hqt, hnet]
    | h u => exact False.elim (hnotH u rfl)
  rw [hval] at hcomb
  exact hcomb

/-- Target wire of a gate as a `Fin m`. -/
private def gateTarget {m : Nat} : QGate m → Fin m
  | .x t => t
  | .cnot _ t _ => t
  | .toffoli _ _ t _ _ => t
  | .h t => t

private theorem gateTarget_val {m : Nat} (g : QGate m) : (gateTarget g).val = gateWT g := by
  cases g <;> rfl

/-- Sets `rTSame := 1` iff `gatesCommute g1 g0 = true`, else `0`, where `g1` is in
    `(rCKnd..rCWT)` and `g0` is in `(rTKnd0..rTWT0)`. -/
def computeCommStmt : Stmt NR :=
  .seq (setOne rTSame)
    (ifE (isValE rCKnd 3)
      (ifE (isValE rTKnd0 3) .skip (checkNotTouches rCWT rTKnd0 rTW10 rTW20 rTWT0))
      (ifE (isValE rTKnd0 3)
        (checkNotTouches rTWT0 rCKnd rCW1 rCW2 rCWT)
        (.seq (checkNotCtrl rCWT rTKnd0 rTW10 rTW20)
              (checkNotCtrl rTWT0 rCKnd rCW1 rCW2))))

theorem computeCommStmt_spec {w : List OutSym} {m : Nat} (B : Nat) (g1 g0 : QGate m)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hK1 : ρ rCKnd = gateKind g1) (h11 : ρ rCW1 = gateW1 g1)
    (h21 : ρ rCW2 = gateW2 g1) (hT1 : ρ rCWT = gateWT g1)
    (hK0 : ρ rTKnd0 = gateKind g0) (h10 : ρ rTW10 = gateW1 g0)
    (h20 : ρ rTW20 = gateW2 g0) (hT0 : ρ rTWT0 = gateWT g0)
    (hL1 : gateKind g1 ≤ B ∧ gateW1 g1 ≤ B ∧ gateW2 g1 ≤ B ∧ gateWT g1 ≤ B)
    (hL0 : gateKind g0 ≤ B ∧ gateW1 g0 ≤ B ∧ gateW2 g0 ≤ B ∧ gateWT g0 ≤ B)
    (hS : ρ rTSame ≤ B) (hB3 : 3 ≤ B) :
    Runs w computeCommStmt ρ p
      (setR ρ rTSame (if gatesCommute g1 g0 then 1 else 0)) p (cb B 1900 1) [] := by
  have rSet := setOne_spec (w := w) B rTSame ρ p hS
  let ρ1 := setR ρ rTSame 1
  have hc1 : Clean ρ1 := hc.setR rTSame (by decide) 1
  have hregsC : ∀ r ∈ (isValE rCKnd 3).regs, r ∉ rCF :: tmps := fun r hr => by
    simp [isValE, Ex.regs] at hr; rw [hr]; decide
  have hregs0 : ∀ r ∈ (isValE rTKnd0 3).regs, r ∉ rCF :: tmps := fun r hr => by
    simp [isValE, Ex.regs] at hr; rw [hr]; decide
  have hLeC : (isValE rCKnd 3).AllLe ρ1 B :=
    isValE_allLe rCKnd 3 B ρ1 (by dsimp [ρ1]; simp [setR_eq_ite, hK1, hL1.1]) hB3
  have hLe0 : (isValE rTKnd0 3).AllLe ρ1 B :=
    isValE_allLe rTKnd0 3 B ρ1 (by dsimp [ρ1]; simp [setR_eq_ite, hK0, hL0.1]) hB3
  have hBody : Runs w
      (ifE (isValE rCKnd 3)
        (ifE (isValE rTKnd0 3) .skip (checkNotTouches rCWT rTKnd0 rTW10 rTW20 rTWT0))
        (ifE (isValE rTKnd0 3)
          (checkNotTouches rTWT0 rCKnd rCW1 rCW2 rCWT)
          (.seq (checkNotCtrl rCWT rTKnd0 rTW10 rTW20)
                (checkNotCtrl rTWT0 rCKnd rCW1 rCW2))))
      ρ1 p (setR ρ1 rTSame (if gatesCommute g1 g0 then 1 else 0)) p (cb B 1750 1) [] := by
    by_cases h1H : ∃ q1, g1 = .h q1
    · rcases h1H with ⟨q1, rfl⟩
      have hzC : (isValE rCKnd 3).eval ρ1 = 0 :=
        (isValE_eval rCKnd 3 ρ1).mpr (by dsimp [ρ1]; simp [setR_eq_ite, hK1, gateKind])
      refine (ifE_spec B (isValE rCKnd 3) _ _ ρ1 _ p p (cb B 1000 1) []
        (hc1 rCF (by decide)) hc1.tz hregsC (by simp [isValE, Ex.need]) hLeC
        (fun _ => ?_) (fun hnz => absurd hzC hnz)).mono (by simp [isValE, Ex.cc, Ex.dd, cb, Nat.pow_one]; omega)
      by_cases h0H : ∃ q0, g0 = .h q0
      · rcases h0H with ⟨q0, rfl⟩
        have hz0 : (isValE rTKnd0 3).eval ρ1 = 0 :=
          (isValE_eval rTKnd0 3 ρ1).mpr (by dsimp [ρ1]; simp [setR_eq_ite, hK0, gateKind])
        have heq : setR ρ1 rTSame (if gatesCommute (.h q1) (.h q0) then 1 else 0) = ρ1 := by
          simp [ρ1, gatesCommute]
        rw [heq]
        exact (ifE_spec B (isValE rTKnd0 3) _ _ ρ1 ρ1 p p 0 []
          (hc1 rCF (by decide)) hc1.tz hregs0 (by simp [isValE, Ex.need]) hLe0
          (fun _ => Runs.skip ρ1 p) (fun hnz => absurd hz0 hnz)).mono
          (by simp [isValE, Ex.cc, Ex.dd, cb, Nat.pow_one]; omega)
      · have hnotH0 : ∀ u, g0 ≠ .h u := fun u hu => h0H ⟨u, hu⟩
        have hnz0 : (isValE rTKnd0 3).eval ρ1 ≠ 0 := by
          intro hz
          have hk0eq := (isValE_eval rTKnd0 3 ρ1).mp hz
          dsimp [ρ1] at hk0eq; simp only [setR_eq_ite, val_rTKnd0, val_rTSame, hK0] at hk0eq
          cases g0 with
          | h u => exact hnotH0 u rfl
          | x _ | cnot _ _ _ | toffoli _ _ _ _ _ => simp [gateKind] at hk0eq
        have rNT := checkNotTouches_spec (w := w) B rCWT rTKnd0 rTW10 rTW20 rTWT0
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          q1 g0 hnotH0 ρ1 p hc1
          (by dsimp [ρ1]; simp [setR_eq_ite, hT1, gateWT])
          (by dsimp [ρ1]; simp [setR_eq_ite, hK0])
          (by dsimp [ρ1]; simp [setR_eq_ite, h10])
          (by dsimp [ρ1]; simp [setR_eq_ite, h20])
          (by dsimp [ρ1]; simp [setR_eq_ite, hT0])
          (by simpa [gateWT] using hL1.2.2.2) hL0.1 hL0.2.1 hL0.2.2.1 hL0.2.2.2 hB3
          (by simp [ρ1])
        simp only [ρ1, setR_same] at rNT
        have hval : (if gateTouches g0 q1 = false then 1 else 0) =
            if gatesCommute (.h q1) g0 = true then 1 else 0 := by
          cases g0 with
          | h u => exact False.elim (hnotH0 u rfl)
          | x t0 => cases hgt : gateTouches (.x t0) q1 <;> simp [gatesCommute, hgt]
          | cnot c0 t0 hc0 => cases hgt : gateTouches (.cnot c0 t0 hc0) q1 <;> simp [gatesCommute, hgt]
          | toffoli a0 b0 t0 ha0 hb0 => cases hgt : gateTouches (.toffoli a0 b0 t0 ha0 hb0) q1 <;> simp [gatesCommute, hgt]
        rw [hval] at rNT
        exact (ifE_spec B (isValE rTKnd0 3) _ _ ρ1 _ p p (cb B 700 1) []
          (hc1 rCF (by decide)) hc1.tz hregs0 (by simp [isValE, Ex.need]) hLe0
          (fun hz => absurd hz hnz0) (fun _ => rNT)).mono
          (by simp [isValE, Ex.cc, Ex.dd, cb, Nat.pow_one]; omega)
    · have hnotH1 : ∀ u, g1 ≠ .h u := fun u hu => h1H ⟨u, hu⟩
      have hnzC : (isValE rCKnd 3).eval ρ1 ≠ 0 := by
        intro hz
        have hk1eq := (isValE_eval rCKnd 3 ρ1).mp hz
        dsimp [ρ1] at hk1eq; simp only [setR_eq_ite, val_rCKnd, val_rTSame, hK1] at hk1eq
        cases g1 with
        | h u => exact hnotH1 u rfl
        | x _ | cnot _ _ _ | toffoli _ _ _ _ _ => simp [gateKind] at hk1eq
      refine (ifE_spec B (isValE rCKnd 3) _ _ ρ1 _ p p (cb B 1450 1) []
        (hc1 rCF (by decide)) hc1.tz hregsC (by simp [isValE, Ex.need]) hLeC
        (fun hz => absurd hz hnzC) (fun _ => ?_)).mono (by simp [isValE, Ex.cc, Ex.dd, cb, Nat.pow_one]; omega)
      by_cases h0H : ∃ q0, g0 = .h q0
      · rcases h0H with ⟨q0, rfl⟩
        have hz0 : (isValE rTKnd0 3).eval ρ1 = 0 :=
          (isValE_eval rTKnd0 3 ρ1).mpr (by dsimp [ρ1]; simp [setR_eq_ite, hK0, gateKind])
        have rNT := checkNotTouches_spec (w := w) B rTWT0 rCKnd rCW1 rCW2 rCWT
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          q0 g1 hnotH1 ρ1 p hc1
          (by dsimp [ρ1]; simp [setR_eq_ite, hT0, gateWT])
          (by dsimp [ρ1]; simp [setR_eq_ite, hK1])
          (by dsimp [ρ1]; simp [setR_eq_ite, h11])
          (by dsimp [ρ1]; simp [setR_eq_ite, h21])
          (by dsimp [ρ1]; simp [setR_eq_ite, hT1])
          (by simpa [gateWT] using hL0.2.2.2) hL1.1 hL1.2.1 hL1.2.2.1 hL1.2.2.2 hB3
          (by simp [ρ1])
        simp only [ρ1, setR_same] at rNT
        have hval : (if gateTouches g1 q0 = false then 1 else 0) =
            if gatesCommute g1 (.h q0) = true then 1 else 0 := by
          cases g1 with
          | h u => exact False.elim (hnotH1 u rfl)
          | x t1 => cases hgt : gateTouches (.x t1) q0 <;> simp [gatesCommute, hgt]
          | cnot c1 t1 hc1 => cases hgt : gateTouches (.cnot c1 t1 hc1) q0 <;> simp [gatesCommute, hgt]
          | toffoli a1 b1 t1 ha1 hb1 => cases hgt : gateTouches (.toffoli a1 b1 t1 ha1 hb1) q0 <;> simp [gatesCommute, hgt]
        rw [hval] at rNT
        exact (ifE_spec B (isValE rTKnd0 3) _ _ ρ1 _ p p (cb B 700 1) []
          (hc1 rCF (by decide)) hc1.tz hregs0 (by simp [isValE, Ex.need]) hLe0
          (fun _ => rNT) (fun hnz => absurd hz0 hnz)).mono
          (by simp [isValE, Ex.cc, Ex.dd, cb, Nat.pow_one]; omega)
      · have hnotH0 : ∀ u, g0 ≠ .h u := fun u hu => h0H ⟨u, hu⟩
        have hnz0 : (isValE rTKnd0 3).eval ρ1 ≠ 0 := by
          intro hz
          have hk0eq := (isValE_eval rTKnd0 3 ρ1).mp hz
          dsimp [ρ1] at hk0eq; simp only [setR_eq_ite, val_rTKnd0, val_rTSame, hK0] at hk0eq
          cases g0 with
          | h u => exact hnotH0 u rfl
          | x _ | cnot _ _ _ | toffoli _ _ _ _ _ => simp [gateKind] at hk0eq
        have rNC1 := checkNotCtrl_spec (w := w) B rCWT rTKnd0 rTW10 rTW20
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
          (gateTarget g1) g0 hnotH0 ρ1 p hc1
          (by dsimp [ρ1]; simp [setR_eq_ite, hT1, gateTarget_val])
          (by dsimp [ρ1]; simp [setR_eq_ite, hK0])
          (by dsimp [ρ1]; simp [setR_eq_ite, h10])
          (by dsimp [ρ1]; simp [setR_eq_ite, h20])
          (by rw [gateTarget_val]; exact hL1.2.2.2) hL0.1 hL0.2.1 hL0.2.2.1 hB3
          (by simp [ρ1])
        let v1 := if gateIsCtrl g0 (gateTarget g1) = false then 1 else 0
        let ρ2 := setR ρ1 rTSame v1
        have hc2 : Clean ρ2 := hc1.setR rTSame (by decide) v1
        have hv1le : v1 ≤ 1 := by
          dsimp [v1]; cases gateIsCtrl g0 (gateTarget g1) <;> simp
        simp only [ρ1, setR_same] at rNC1
        have rNC2 := checkNotCtrl_spec (w := w) B rTWT0 rCKnd rCW1 rCW2
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
          (gateTarget g0) g1 hnotH1 ρ2 p hc2
          (by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hT0, gateTarget_val])
          (by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hK1])
          (by dsimp [ρ2, ρ1]; simp [setR_eq_ite, h11])
          (by dsimp [ρ2, ρ1]; simp [setR_eq_ite, h21])
          (by rw [gateTarget_val]; exact hL0.2.2.2) hL1.1 hL1.2.1 hL1.2.2.1 hB3
          (by simp [ρ2, hv1le])
        have rBoth := (rNC1.seq rNC2).mono (C' := cb B 1100 1) (by simp [cb, Nat.pow_one]; omega)
        simp only [ρ2, ρ1, setR_setR, setR_same, List.append_nil] at rBoth
        have hval : (if gateIsCtrl g1 (gateTarget g0) = false then v1 else 0) =
            if gatesCommute g1 g0 = true then 1 else 0 := by
          dsimp [v1]
          cases g1 with
          | h u => exact False.elim (hnotH1 u rfl)
          | x t1 =>
            cases g0 with
            | h u => exact False.elim (hnotH0 u rfl)
            | x t0 => simp [gateIsCtrl, gatesCommute]
            | cnot c0 t0 _ =>
              by_cases h1 : t1 = c0 <;> simp [gateTarget, gateIsCtrl, gatesCommute, h1]
            | toffoli a0 b0 t0 _ _ =>
              by_cases h1 : t1 = a0 <;> by_cases h2 : t1 = b0 <;>
                simp [gateTarget, gateIsCtrl, gatesCommute, h1, h2]
          | cnot c1 t1 _ =>
            cases g0 with
            | h u => exact False.elim (hnotH0 u rfl)
            | x t0 =>
              by_cases h1 : t0 = c1 <;> simp [gateTarget, gateIsCtrl, gatesCommute, h1]
            | cnot c0 t0 _ =>
              by_cases h1 : t1 = c0 <;> by_cases h2 : t0 = c1 <;>
                simp [gateTarget, gateIsCtrl, gatesCommute, h1, h2]
            | toffoli a0 b0 t0 _ _ =>
              by_cases h1 : t1 = a0 <;> by_cases h2 : t1 = b0 <;> by_cases h3 : t0 = c1 <;>
                simp [gateTarget, gateIsCtrl, gatesCommute, h1, h2, h3]
          | toffoli a1 b1 t1 _ _ =>
            cases g0 with
            | h u => exact False.elim (hnotH0 u rfl)
            | x t0 =>
              by_cases h1 : t0 = a1 <;> by_cases h2 : t0 = b1 <;>
                simp [gateTarget, gateIsCtrl, gatesCommute, h1, h2]
            | cnot c0 t0 _ =>
              by_cases h1 : t1 = c0 <;> by_cases h2 : t0 = a1 <;> by_cases h3 : t0 = b1 <;>
                simp [gateTarget, gateIsCtrl, gatesCommute, h1, h2, h3]
            | toffoli a0 b0 t0 _ _ =>
              by_cases h1 : t1 = a0 <;> by_cases h2 : t1 = b0 <;>
                by_cases h3 : t0 = a1 <;> by_cases h4 : t0 = b1 <;>
                simp [gateTarget, gateIsCtrl, gatesCommute, h1, h2, h3, h4]
        rw [hval] at rBoth
        have hGoal : setR ρ1 rTSame (if gatesCommute g1 g0 = true then 1 else 0) =
            setR ρ rTSame (if gatesCommute g1 g0 = true then 1 else 0) := by simp [ρ1]
        rw [hGoal]
        exact (ifE_spec B (isValE rTKnd0 3) _ _ ρ1 _ p p (cb B 1100 1) []
          (hc1 rCF (by decide)) hc1.tz hregs0 (by simp [isValE, Ex.need]) hLe0
          (fun hz => absurd hz hnz0) (fun _ => rBoth)).mono (C' := cb B 1450 1)
          (by simp [isValE, Ex.cc, Ex.dd, cb, Nat.pow_one]; omega)
  have hAll := (rSet.seq hBody).mono (C' := cb B 1900 1) (by simp [cb, Nat.pow_one]; omega)
  simp only [ρ1, setR_setR, List.append_nil] at hAll
  exact hAll

/-! ## 3. 2-Pass `BitArrayRM` Emitter & `cancelCommuting_pUniform` -/

/-- Inner body of the backward scan loop in Pass 1: if `rTDone = 0`, fetches `gs[rTScan]`
    and tests `sameQGate` and `gatesCommute` against `gs[idx]` (saved in `rTKnd0..rTWT0`). -/
def scanInnerStmt : Stmt NR :=
  .ifZ rTDone
    (.seq (setE rCIdx (.reg rTScan))
      (.seq fetchGateStmt
        (.seq computeSameStmt
          (.ifZ rTSame
            (.seq computeCommStmt (.ifZ rTSame (.inc rTDone) .skip))
            (.seq (.inc rTDone) (.seq (.inc rTFound) (setE rTTop (.reg rTScan))))))))
    .skip

/-- Full 2-pass bit-array RM emitter for `cancelCommuting`. -/
def cancelCommutingEmitter : ArrStmt NR :=
  let scanBody : ArrStmt NR :=
    .ifBit 0 rTScan (.base .skip) (.base scanInnerStmt)
  let pass1Body : ArrStmt NR :=
    .seq (.base (setE rCIdx (.reg rTIdx)))
      (.seq (.base fetchGateStmt)
        (.seq (.base saveGate0Stmt)
          (.seq (.base (clear rTDone))
            (.seq (.base (clear rTFound))
              (.seq (.base (setE rTScan (.reg rTIdx)))
                (.seq (.whileDec rTScan scanBody)
                  (.seq (.whileDec rTFound (.seq (.setBit 0 rTTop) (.setBit 0 rTIdx)))
                    (.base (.inc rTIdx)))))))))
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

/-- Register-preservation bundle for the backward scan loop. -/
private structure ScanInv {n : Nat} (c : QuantumCircuit n) (B idx : Nat)
    (g0 : QGate (n + c.ancillas)) (ρ : Regs NR) : Prop where
  clean : Clean ρ
  hK0 : ρ rTKnd0 = gateKind g0
  h10 : ρ rTW10 = gateW1 g0
  h20 : ρ rTW20 = gateW2 g0
  hT0 : ρ rTWT0 = gateWT g0
  hFL : ρ rFL = 0
  hG1 : ρ rG1 = 0
  hG2 : ρ rG2 = 0
  hG3 : ρ rG3 = 0
  hPos : ρ rCPos = 0
  hTmp : ρ rCTmp = 0
  hIdx : ρ rCIdx ≤ B
  hK : ρ rCKnd ≤ B
  h1 : ρ rCW1 ≤ B
  h2 : ρ rCW2 ≤ B
  hT : ρ rCWT ≤ B
  hS : ρ rTSame ≤ B
  hTop : ρ rTTop ≤ B
  hTIdx : ρ rTIdx = idx

private theorem gateFields_le {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 4 * (n + c.ancillas) + c.gates.length + (encodeQuantumCircuit c).length + 20 ≤ B)
    (g : QGate (n + c.ancillas)) :
    gateKind g ≤ B ∧ gateW1 g ≤ B ∧ gateW2 g ≤ B ∧ gateWT g ≤ B := by
  cases g with
  | x t => have := t.isLt; simp [gateKind, gateW1, gateW2, gateWT]; omega
  | cnot a t _ => have := a.isLt; have := t.isLt; simp [gateKind, gateW1, gateW2, gateWT]; omega
  | toffoli a b t _ _ => have := a.isLt; have := b.isLt; have := t.isLt; simp [gateKind, gateW1, gateW2, gateWT]; omega
  | h t => have := t.isLt; simp [gateKind, gateW1, gateW2, gateWT]; omega

private theorem scanLoop_spec {n : Nat} (c : QuantumCircuit n) (B idx : Nat)
    (hB : 4 * (n + c.ancillas) + c.gates.length + (encodeQuantumCircuit c).length + 20 ≤ B)
    (hidx : idx < c.gates.length) (A : Arrs) :
    ∀ (m : Nat) (ρ : Regs NR) (p : Nat),
      m ≤ idx →
      p ≤ B →
      ρ rTScan = m →
      ScanInv c B idx (c.gates[idx]'hidx) ρ →
      (ρ rTDone = 1 →
        ∃ (ρ' : Regs NR) (p' : Nat),
          p' ≤ B ∧
          ArrRuns (encodeQuantumCircuit c)
            (.whileDec rTScan (.ifBit 0 rTScan (.base .skip) (.base scanInnerStmt)))
            ρ p A ρ' p' A (m * cb B 12000 3 + 2) [] ∧
          ScanInv c B idx (c.gates[idx]'hidx) ρ' ∧
          ρ' rTScan = 0 ∧ ρ' rTDone = 1 ∧ ρ' rTFound = ρ rTFound ∧ ρ' rTTop = ρ rTTop ∧
          ρ' rCL = ρ rCL ∧ ρ' rCL2 = ρ rCL2 ∧ ρ' rCAnc = ρ rCAnc ∧ ρ' rCOut = ρ rCOut) ∧
      (ρ rTDone = 0 → ρ rTFound = 0 →
        ∃ (ρ' : Regs NR) (p' : Nat),
          p' ≤ B ∧
          ArrRuns (encodeQuantumCircuit c)
            (.whileDec rTScan (.ifBit 0 rTScan (.base .skip) (.base scanInnerStmt)))
            ρ p A ρ' p' A (m * cb B 12000 3 + 2) [] ∧
          ScanInv c B idx (c.gates[idx]'hidx) ρ' ∧
          ρ' rTScan = 0 ∧ ρ' rTDone ≤ 1 ∧
          ρ' rCL = ρ rCL ∧ ρ' rCL2 = ρ rCL2 ∧ ρ' rCAnc = ρ rCAnc ∧ ρ' rCOut = ρ rCOut ∧
          (match findCancel c.gates (c.gates[idx]'hidx) A m with
           | none => ρ' rTFound = 0
           | some hit => ρ' rTFound = 1 ∧ ρ' rTTop = hit)) := by
  have hB10 : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B := by omega
  have hLenB : (encodeQuantumCircuit c).length ≤ B := by omega
  have hB3 : 3 ≤ B := by omega
  have hL0 := gateFields_le c B hB (c.gates[idx]'hidx)
  intro m
  induction m with
  | zero =>
    intro ρ p _ hp hSc hInv
    constructor
    · intro hD1
      refine ⟨ρ, p, hp, ⟨2, by omega, .whileDecZ hSc⟩, hInv, hSc, hD1, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro hD0 hF0
      refine ⟨ρ, p, hp, ⟨2, by omega, .whileDecZ hSc⟩, hInv, hSc, by omega, rfl, rfl, rfl, rfl, ?_⟩
      simp [findCancel, hF0]
  | succ m ih =>
    intro ρ p hm hp hSc hInv
    let body : ArrStmt NR := .ifBit 0 rTScan (.base .skip) (.base scanInnerStmt)
    let ρd := setR ρ rTScan m
    have hInvd : ScanInv c B idx (c.gates[idx]'hidx) ρd :=
      { clean := hInv.clean.setR rTScan (by decide) m
        hK0 := by dsimp [ρd]; simp [setR_eq_ite, hInv.hK0]
        h10 := by dsimp [ρd]; simp [setR_eq_ite, hInv.h10]
        h20 := by dsimp [ρd]; simp [setR_eq_ite, hInv.h20]
        hT0 := by dsimp [ρd]; simp [setR_eq_ite, hInv.hT0]
        hFL := by dsimp [ρd]; simp [setR_eq_ite, hInv.hFL]
        hG1 := by dsimp [ρd]; simp [setR_eq_ite, hInv.hG1]
        hG2 := by dsimp [ρd]; simp [setR_eq_ite, hInv.hG2]
        hG3 := by dsimp [ρd]; simp [setR_eq_ite, hInv.hG3]
        hPos := by dsimp [ρd]; simp [setR_eq_ite, hInv.hPos]
        hTmp := by dsimp [ρd]; simp [setR_eq_ite, hInv.hTmp]
        hIdx := by dsimp [ρd]; simp [setR_eq_ite, hInv.hIdx]
        hK := by dsimp [ρd]; simp [setR_eq_ite, hInv.hK]
        h1 := by dsimp [ρd]; simp [setR_eq_ite, hInv.h1]
        h2 := by dsimp [ρd]; simp [setR_eq_ite, hInv.h2]
        hT := by dsimp [ρd]; simp [setR_eq_ite, hInv.hT]
        hS := by dsimp [ρd]; simp [setR_eq_ite, hInv.hS]
        hTop := by dsimp [ρd]; simp [setR_eq_ite, hInv.hTop]
        hTIdx := by dsimp [ρd]; simp [setR_eq_ite, hInv.hTIdx] }
    have hstepBound : ∀ c1 : Nat, c1 ≤ cb B 11500 3 → 2 + c1 + 1 ≤ cb B 12000 3 := by
      intro c1 hc1; unfold cb at hc1 ⊢; have := one_le_pw B 3; omega
    constructor
    · intro hD1
      have hbody : ArrRuns (encodeQuantumCircuit c) body ρd p A ρd p A (cb B 11500 3) [] := by
        cases hbit : A 0 m with
        | true =>
          refine ⟨2 * ρd rTScan + 3 + 0, ?_, .ifBitT (by dsimp [ρd]; simp [hbit]) (.base (.skip _ _))⟩
          have hlin : 2 * m + 3 ≤ cb B 10 1 := by unfold cb; rw [Nat.pow_one]; omega
          have h13 : cb B 10 1 ≤ cb B 10 3 := cb_d (by omega)
          dsimp [ρd]; simp only [setR_same]; unfold cb at hlin h13 ⊢; omega
        | false =>
          have hnz : ρd rTDone ≠ 0 := by dsimp [ρd]; rw [setR_other _ _ (by decide), hD1]; omega
          have rSk : Runs (encodeQuantumCircuit c) scanInnerStmt ρd p ρd p 4 [] :=
            Runs.ifZF hnz (Runs.skip ρd p)
          obtain ⟨cs, hcs, hes⟩ := rSk
          refine ⟨2 * ρd rTScan + 3 + (cs + 1), ?_,
            .ifBitF (by rw [show ρd rTScan = m from by simp [ρd]]; exact hbit) (.base hes)⟩
          have hlin : 2 * m + 7 ≤ cb B 10 1 := by unfold cb; rw [Nat.pow_one]; omega
          have h13 : cb B 10 1 ≤ cb B 10 3 := cb_d (by omega)
          have hsc : ρd rTScan = m := by simp [ρd]
          rw [hsc]; unfold cb at hlin h13 ⊢; omega
      obtain ⟨ρ', p', hp', hrest, hInv', hSc', hD1', hF', hTop', hCL', hCL2', hAnc', hOut'⟩ :=
        (ih ρd p (by omega) hp (by simp [ρd]) hInvd).1 (by dsimp [ρd]; simp [setR_eq_ite, hD1])
      obtain ⟨cb1, hcb1, heb1⟩ := hbody
      obtain ⟨cr, hcr, her⟩ := hrest
      refine ⟨ρ', p', hp', ⟨2 + cb1 + 1 + cr, ?_, .whileDecS hSc heb1 her⟩,
        hInv', hSc', hD1', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Nat.succ_mul]; have := hstepBound cb1 hcb1; omega
      · simpa [ρd, setR_eq_ite] using hF'
      · simpa [ρd, setR_eq_ite] using hTop'
      · simpa [ρd, setR_eq_ite] using hCL'
      · simpa [ρd, setR_eq_ite] using hCL2'
      · simpa [ρd, setR_eq_ite] using hAnc'
      · simpa [ρd, setR_eq_ite] using hOut'
    · intro hD0 hF0
      cases hbit : A 0 m with
      | true =>
        have hbody : ArrRuns (encodeQuantumCircuit c) body ρd p A ρd p A (cb B 11500 3) [] := by
          refine ⟨2 * ρd rTScan + 3 + 0, ?_, .ifBitT (by dsimp [ρd]; simp [hbit]) (.base (.skip _ _))⟩
          have hlin : 2 * m + 3 ≤ cb B 10 1 := by unfold cb; rw [Nat.pow_one]; omega
          have h13 : cb B 10 1 ≤ cb B 10 3 := cb_d (by omega)
          dsimp [ρd]; simp only [setR_same]; unfold cb at hlin h13 ⊢; omega
        obtain ⟨ρ', p', hp', hrest, hInv', hSc', hD', hCL', hCL2', hAnc', hOut', hMatch⟩ :=
          (ih ρd p (by omega) hp (by simp [ρd]) hInvd).2
            (by dsimp [ρd]; simp [setR_eq_ite, hD0]) (by dsimp [ρd]; simp [setR_eq_ite, hF0])
        obtain ⟨cb1, hcb1, heb1⟩ := hbody
        obtain ⟨cr, hcr, her⟩ := hrest
        refine ⟨ρ', p', hp', ⟨2 + cb1 + 1 + cr, ?_, .whileDecS hSc heb1 her⟩,
          hInv', hSc', hD', ?_, ?_, ?_, ?_, ?_⟩
        · rw [Nat.succ_mul]; have := hstepBound cb1 hcb1; omega
        · simpa [ρd, setR_eq_ite] using hCL'
        · simpa [ρd, setR_eq_ite] using hCL2'
        · simpa [ρd, setR_eq_ite] using hAnc'
        · simpa [ρd, setR_eq_ite] using hOut'
        · simp only [findCancel, hbit, ↓reduceIte]; exact hMatch
      | false =>
        have hmLen : m < c.gates.length := by omega
        let gm := c.gates[m]'hmLen
        have hLm := gateFields_le c B hB gm
        let pEnd := (encodeQuantumCircuit c).length
        -- Step A: setE rCIdx (.reg rTScan)
        have rSetIdx := setE_spec (w := encodeQuantumCircuit c) B rCIdx (by decide) (.reg rTScan)
          ⟨fun r hr => by simp [Ex.regs] at hr; rw [hr]; decide, by simp [Ex.need]⟩
          ρd p hInvd.clean (by simp [Ex.AllLe, ρd]; omega) hInvd.hIdx
        have hEvalSc : (Ex.reg rTScan).eval ρd = m := by simp [Ex.eval, ρd]
        rw [hEvalSc] at rSetIdx
        let ρ1 := setR ρd rCIdx m
        have hc1 : Clean ρ1 := hInvd.clean.setR rCIdx (by decide) m
        -- Step B: fetchGateStmt
        have rFetch := fetchGateStmt_spec c B ρ1 p hc1
          (by dsimp [ρ1]; simp [setR_eq_ite, hInvd.hFL])
          (by dsimp [ρ1]; simp [setR_eq_ite, hInvd.hG1])
          (by dsimp [ρ1]; simp [setR_eq_ite, hInvd.hG2])
          (by dsimp [ρ1]; simp [setR_eq_ite, hInvd.hG3])
          (by dsimp [ρ1]; simp [setR_eq_ite, hInvd.hPos])
          (by dsimp [ρ1]; simp [setR_eq_ite, hInvd.hTmp])
          (by dsimp [ρ1]; simp only [setR_same]; exact hmLen) hp
          (by dsimp [ρ1]; simp [setR_eq_ite, hInvd.hK])
          (by dsimp [ρ1]; simp [setR_eq_ite, hInvd.h1])
          (by dsimp [ρ1]; simp [setR_eq_ite, hInvd.h2])
          (by dsimp [ρ1]; simp [setR_eq_ite, hInvd.hT]) hB10
        let ρ2 := setR (setR (setR (setR ρ1 rCKnd (gateKind gm)) rCW1 (gateW1 gm))
          rCW2 (gateW2 gm)) rCWT (gateWT gm)
        have rFetch' : Runs (encodeQuantumCircuit c) fetchGateStmt ρ1 p ρ2 pEnd (cb B 6000 3) [] := by
          simpa [ρ1, ρ2, gm, pEnd] using rFetch
        have hc2 : Clean ρ2 :=
          (((hc1.setR rCKnd (by decide) _).setR rCW1 (by decide) _).setR rCW2 (by decide) _).setR rCWT (by decide) _
        -- Step C: computeSameStmt
        have rSame := computeSameStmt_spec (w := encodeQuantumCircuit c) B (c.gates[idx]'hidx) gm ρ2 pEnd hc2
          (by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hInvd.hK0])
          (by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hInvd.h10])
          (by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hInvd.h20])
          (by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hInvd.hT0])
          (by dsimp [ρ2]; simp [setR_eq_ite])
          (by dsimp [ρ2]; simp [setR_eq_ite])
          (by dsimp [ρ2]; simp [setR_eq_ite])
          (by dsimp [ρ2]; simp)
          (by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hInvd.hS]) (by omega)
        have hSameSymm : sameQGate (c.gates[idx]'hidx) gm = sameQGate gm (c.gates[idx]'hidx) := by
          cases c.gates[idx]'hidx <;> cases gm <;> simp [sameQGate, eq_comm]
        rw [hSameSymm] at rSame
        let ρ3 := setR ρ2 rTSame (if sameQGate gm (c.gates[idx]'hidx) then 1 else 0)
        have hc3 : Clean ρ3 := hc2.setR rTSame (by decide) _
        have hD0d : ρd rTDone = 0 := by dsimp [ρd]; simp [setR_eq_ite, hD0]
        by_cases hsame : sameQGate gm (c.gates[idx]'hidx) = true
        · -- Match found
          have hS1 : ρ3 rTSame ≠ 0 := by simp [ρ3, hsame]
          have rIncD := Runs.inc (w := encodeQuantumCircuit c) rTDone ρ3 pEnd
          have hD03 : ρ3 rTDone = 0 := by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, hD0d]
          rw [hD03] at rIncD
          let ρ4 := setR ρ3 rTDone 1
          have hc4 : Clean ρ4 := hc3.setR rTDone (by decide) 1
          have rIncF := Runs.inc (w := encodeQuantumCircuit c) rTFound ρ4 pEnd
          have hF04 : ρ4 rTFound = 0 := by dsimp [ρ4, ρ3, ρ2, ρ1, ρd]; simp [setR_eq_ite, hF0]
          rw [hF04] at rIncF
          let ρ5 := setR ρ4 rTFound 1
          have hc5 : Clean ρ5 := hc4.setR rTFound (by decide) 1
          have rSetTop := setE_spec (w := encodeQuantumCircuit c) B rTTop (by decide) (.reg rTScan)
            ⟨fun r hr => by simp [Ex.regs] at hr; rw [hr]; decide, by simp [Ex.need]⟩
            ρ5 pEnd hc5 (by simp [Ex.AllLe, ρ5, ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite]; omega)
            (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hTop])
          have hEv5 : (Ex.reg rTScan).eval ρ5 = m := by
            simp [Ex.eval, ρ5, ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite]
          rw [hEv5] at rSetTop
          let ρ6 := setR ρ5 rTTop m
          have rInner :=
            Runs.ifZT (b := .skip) hD0d (rSetIdx.seq (rFetch'.seq (rSame.seq
              (Runs.ifZF (a := .seq computeCommStmt (.ifZ rTSame (.inc rTDone) .skip)) hS1
                (rIncD.seq (rIncF.seq rSetTop))))))
          have hbody : ArrRuns (encodeQuantumCircuit c) body ρd p A ρ6 pEnd A (cb B 11500 3) [] := by
            obtain ⟨ci, hci, hei⟩ := rInner
            refine ⟨2 * ρd rTScan + 3 + (ci + 1), ?_, by simpa [body, scanInnerStmt, List.append_nil] using ArrExec.ifBitF (sThen := .base .skip) (by rw [show ρd rTScan = m from by simp [ρd]]; exact hbit) (.base hei)⟩
            have hScB : ρd rTScan ≤ B := by dsimp [ρd]; simp; omega
            have hlin : 2 * ρd rTScan + 20 ≤ cb B 20 3 :=
              Nat.le_trans (by unfold cb; rw [Nat.pow_one]; omega) (cb_d (d := 1) (d' := 3) (by omega))
            simp only [Ex.cc, Ex.dd, Nat.max_self] at hci
            have hcb1 : cb B 600 1 ≤ cb B 600 3 := cb_d (by omega)
            have hcb2 : cb B 39 1 ≤ cb B 39 3 := cb_d (by omega)
            unfold cb at hlin hcb1 hcb2 hci ⊢
            have := one_le_pw B 3; omega
          have hInv6 : ScanInv c B idx (c.gates[idx]'hidx) ρ6 :=
            { clean := hc5.setR rTTop (by decide) m
              hK0 := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hK0]
              h10 := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.h10]
              h20 := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.h20]
              hT0 := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hT0]
              hFL := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hFL]
              hG1 := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hG1]
              hG2 := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hG2]
              hG3 := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hG3]
              hPos := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hPos]
              hTmp := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hTmp]
              hIdx := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite]; omega
              hK := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2]; simp [setR_eq_ite, hLm.1]
              h1 := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2]; simp [setR_eq_ite, hLm.2.1]
              h2 := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2]; simp [setR_eq_ite, hLm.2.2.1]
              hT := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2]; simp [setR_eq_ite, hLm.2.2.2]
              hS := by dsimp [ρ6, ρ5, ρ4, ρ3]; simp [setR_eq_ite, hsame]; omega
              hTop := by dsimp [ρ6]; simp; omega
              hTIdx := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hTIdx] }
          obtain ⟨ρ', p', hp', hrest, hInv', hSc', hD1', hF', hTop', hCL', hCL2', hAnc', hOut'⟩ :=
            (ih ρ6 pEnd (by omega) hLenB (by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρd]; simp [setR_eq_ite]) hInv6).1
              (by dsimp [ρ6, ρ5, ρ4]; simp [setR_eq_ite])
          obtain ⟨cb1, hcb1, heb1⟩ := hbody
          obtain ⟨cr, hcr, her⟩ := hrest
          refine ⟨ρ', p', hp', ⟨2 + cb1 + 1 + cr, ?_, .whileDecS hSc heb1 her⟩,
            hInv', hSc', by omega, ?_, ?_, ?_, ?_, ?_⟩
          · rw [Nat.succ_mul]; have := hstepBound cb1 hcb1; omega
          · simpa [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite] using hCL'
          · simpa [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite] using hCL2'
          · simpa [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite] using hAnc'
          · simpa [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite] using hOut'
          · simp only [findCancel, hbit, Bool.false_eq_true, ↓reduceIte, hmLen, ↓reduceDIte,
              show c.gates[m]'hmLen = gm from rfl, hsame, ↓reduceIte]
            exact ⟨by simpa [ρ6, ρ5, setR_eq_ite] using hF', by simpa [ρ6] using hTop'⟩
        · -- Not same: run computeCommStmt
          have hS0 : ρ3 rTSame = 0 := by simp [ρ3, hsame]
          have rComm := computeCommStmt_spec (w := encodeQuantumCircuit c) B gm (c.gates[idx]'hidx) ρ3 pEnd hc3
            (by dsimp [ρ3, ρ2]; simp [setR_eq_ite])
            (by dsimp [ρ3, ρ2]; simp [setR_eq_ite])
            (by dsimp [ρ3, ρ2]; simp [setR_eq_ite])
            (by dsimp [ρ3, ρ2]; simp [setR_eq_ite])
            (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hK0])
            (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.h10])
            (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.h20])
            (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hT0])
            hLm hL0 (by omega) hB3
          let ρ4 := setR ρ3 rTSame (if gatesCommute gm (c.gates[idx]'hidx) then 1 else 0)
          have hc4 : Clean ρ4 := hc3.setR rTSame (by decide) _
          by_cases hcomm : gatesCommute gm (c.gates[idx]'hidx) = true
          · -- Commutes
            have hC1 : ρ4 rTSame ≠ 0 := by simp [ρ4, hcomm]
            have rInner :=
              Runs.ifZT (b := .skip) hD0d (rSetIdx.seq (rFetch'.seq (rSame.seq
                (Runs.ifZT (b := .seq (.inc rTDone) (.seq (.inc rTFound) (setE rTTop (.reg rTScan)))) hS0
                  (rComm.seq (Runs.ifZF (a := .inc rTDone) hC1 (Runs.skip ρ4 pEnd)))))))
            have hbody : ArrRuns (encodeQuantumCircuit c) body ρd p A ρ4 pEnd A (cb B 11500 3) [] := by
              obtain ⟨ci, hci, hei⟩ := rInner
              refine ⟨2 * ρd rTScan + 3 + (ci + 1), ?_, by simpa [body, scanInnerStmt, List.append_nil] using ArrExec.ifBitF (sThen := .base .skip) (by rw [show ρd rTScan = m from by simp [ρd]]; exact hbit) (.base hei)⟩
              have hScB : ρd rTScan ≤ B := by dsimp [ρd]; simp; omega
              have hlin : 2 * ρd rTScan + 20 ≤ cb B 20 3 :=
                Nat.le_trans (by unfold cb; rw [Nat.pow_one]; omega) (cb_d (d := 1) (d' := 3) (by omega))
              simp only [Ex.cc, Ex.dd, Nat.max_self] at hci
              have hcb1 : cb B 1900 1 ≤ cb B 1900 3 := cb_d (by omega)
              have hcb2 : cb B 600 1 ≤ cb B 600 3 := cb_d (by omega)
              have hcb3 : cb B 39 1 ≤ cb B 39 3 := cb_d (by omega)
              unfold cb at hlin hcb1 hcb2 hcb3 hci ⊢
              have := one_le_pw B 3; omega
            have hInv4 : ScanInv c B idx (c.gates[idx]'hidx) ρ4 :=
              { clean := hc4
                hK0 := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hK0]
                h10 := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.h10]
                h20 := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.h20]
                hT0 := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hT0]
                hFL := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hFL]
                hG1 := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hG1]
                hG2 := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hG2]
                hG3 := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hG3]
                hPos := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hPos]
                hTmp := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hTmp]
                hIdx := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite]; omega
                hK := by dsimp [ρ4, ρ3, ρ2]; simp [setR_eq_ite, hLm.1]
                h1 := by dsimp [ρ4, ρ3, ρ2]; simp [setR_eq_ite, hLm.2.1]
                h2 := by dsimp [ρ4, ρ3, ρ2]; simp [setR_eq_ite, hLm.2.2.1]
                hT := by dsimp [ρ4, ρ3, ρ2]; simp [setR_eq_ite, hLm.2.2.2]
                hS := by dsimp [ρ4]; simp [hcomm]; omega
                hTop := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hTop]
                hTIdx := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hTIdx] }
            obtain ⟨ρ', p', hp', hrest, hInv', hSc', hD', hCL', hCL2', hAnc', hOut', hMatch⟩ :=
              (ih ρ4 pEnd (by omega) hLenB (by dsimp [ρ4, ρ3, ρ2, ρ1, ρd]; simp [setR_eq_ite]) hInv4).2
                (by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hD0d])
                (by dsimp [ρ4, ρ3, ρ2, ρ1, ρd]; simp [setR_eq_ite, hF0])
            obtain ⟨cb1, hcb1, heb1⟩ := hbody
            obtain ⟨cr, hcr, her⟩ := hrest
            refine ⟨ρ', p', hp', ⟨2 + cb1 + 1 + cr, ?_, .whileDecS hSc heb1 her⟩,
              hInv', hSc', hD', ?_, ?_, ?_, ?_, ?_⟩
            · rw [Nat.succ_mul]; have := hstepBound cb1 hcb1; omega
            · simpa [ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite] using hCL'
            · simpa [ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite] using hCL2'
            · simpa [ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite] using hAnc'
            · simpa [ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite] using hOut'
            · simp only [findCancel, hbit, Bool.false_eq_true, ↓reduceIte, hmLen, ↓reduceDIte,
                show c.gates[m]'hmLen = gm from rfl, hsame, hcomm, ↓reduceIte]
              exact hMatch
          · -- Blocked
            have hC0 : ρ4 rTSame = 0 := by simp [ρ4, hcomm]
            have rIncD := Runs.inc (w := encodeQuantumCircuit c) rTDone ρ4 pEnd
            have hD04 : ρ4 rTDone = 0 := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hD0d]
            rw [hD04] at rIncD
            let ρ5 := setR ρ4 rTDone 1
            have rInner :=
              Runs.ifZT (b := .skip) hD0d (rSetIdx.seq (rFetch'.seq (rSame.seq
                (Runs.ifZT (b := .seq (.inc rTDone) (.seq (.inc rTFound) (setE rTTop (.reg rTScan)))) hS0
                  (rComm.seq (Runs.ifZT (b := .skip) hC0 rIncD))))))
            have hbody : ArrRuns (encodeQuantumCircuit c) body ρd p A ρ5 pEnd A (cb B 11500 3) [] := by
              obtain ⟨ci, hci, hei⟩ := rInner
              refine ⟨2 * ρd rTScan + 3 + (ci + 1), ?_, by simpa [body, scanInnerStmt, List.append_nil] using ArrExec.ifBitF (sThen := .base .skip) (by rw [show ρd rTScan = m from by simp [ρd]]; exact hbit) (.base hei)⟩
              have hScB : ρd rTScan ≤ B := by dsimp [ρd]; simp; omega
              have hlin : 2 * ρd rTScan + 20 ≤ cb B 20 3 :=
                Nat.le_trans (by unfold cb; rw [Nat.pow_one]; omega) (cb_d (d := 1) (d' := 3) (by omega))
              simp only [Ex.cc, Ex.dd, Nat.max_self] at hci
              have hcb1 : cb B 1900 1 ≤ cb B 1900 3 := cb_d (by omega)
              have hcb2 : cb B 600 1 ≤ cb B 600 3 := cb_d (by omega)
              have hcb3 : cb B 39 1 ≤ cb B 39 3 := cb_d (by omega)
              unfold cb at hlin hcb1 hcb2 hcb3 hci ⊢
              have := one_le_pw B 3; omega
            have hInv5 : ScanInv c B idx (c.gates[idx]'hidx) ρ5 :=
              { clean := hc4.setR rTDone (by decide) 1
                hK0 := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hK0]
                h10 := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.h10]
                h20 := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.h20]
                hT0 := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hT0]
                hFL := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hFL]
                hG1 := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hG1]
                hG2 := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hG2]
                hG3 := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hG3]
                hPos := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hPos]
                hTmp := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hTmp]
                hIdx := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite]; omega
                hK := by dsimp [ρ5, ρ4, ρ3, ρ2]; simp [setR_eq_ite, hLm.1]
                h1 := by dsimp [ρ5, ρ4, ρ3, ρ2]; simp [setR_eq_ite, hLm.2.1]
                h2 := by dsimp [ρ5, ρ4, ρ3, ρ2]; simp [setR_eq_ite, hLm.2.2.1]
                hT := by dsimp [ρ5, ρ4, ρ3, ρ2]; simp [setR_eq_ite, hLm.2.2.2]
                hS := by dsimp [ρ5, ρ4]; simp [setR_eq_ite, hcomm]
                hTop := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hTop]
                hTIdx := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hInvd.hTIdx] }
            obtain ⟨ρ', p', hp', hrest, hInv', hSc', hD1', hF', _, hCL', hCL2', hAnc', hOut'⟩ :=
              (ih ρ5 pEnd (by omega) hLenB (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1, ρd]; simp [setR_eq_ite]) hInv5).1
                (by simp [ρ5])
            obtain ⟨cb1, hcb1, heb1⟩ := hbody
            obtain ⟨cr, hcr, her⟩ := hrest
            refine ⟨ρ', p', hp', ⟨2 + cb1 + 1 + cr, ?_, .whileDecS hSc heb1 her⟩,
              hInv', hSc', by omega, ?_, ?_, ?_, ?_, ?_⟩
            · rw [Nat.succ_mul]; have := hstepBound cb1 hcb1; omega
            · simpa [ρ5, ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite] using hCL'
            · simpa [ρ5, ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite] using hCL2'
            · simpa [ρ5, ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite] using hAnc'
            · simpa [ρ5, ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite] using hOut'
            · simp only [findCancel, hbit, Bool.false_eq_true, ↓reduceIte, hmLen, ↓reduceDIte,
                show c.gates[m]'hmLen = gm from rfl, hsame, hcomm, ↓reduceIte]
              simpa [ρ5, ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite, hF0] using hF'

theorem cancelCommutingEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 4 * (n + c.ancillas) + c.gates.length + (encodeQuantumCircuit c).length + 20 ≤ B) :
    ∃ (ρ' : Regs NR) (p' : Nat) (A' : Arrs),
      ArrRuns (encodeQuantumCircuit c) cancelCommutingEmitter
        (regs0 NR n) (encodeQuantumCircuit c).length arrs0
        ρ' p' A' (cb B 60000 5) (encodeQuantumCircuit (cancelCommuting c)) := by
  have hAncB : c.ancillas ≤ B := by omega
  have hOutB : c.output.val ≤ B := by have := c.output.isLt; omega
  have hLenB : (encodeQuantumCircuit c).length ≤ B := by omega
  have hB10 : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B := by omega
  -- Phase 1: readHdr
  have rHdr := readHdr_spec c B rCAnc rCOut (by decide) (by decide) (by decide)
    (regs0 NR n) (encodeQuantumCircuit c).length (regs0_clean n)
    (regs0_ne_zero n rCAnc (by decide)) (regs0_ne_zero n rCOut (by decide))
    hLenB hAncB hOutB
  let ρ1 := setR (setR (regs0 NR n) rCAnc c.ancillas) rCOut c.output.val
  have hc1 : Clean ρ1 := ((regs0_clean n).setR rCAnc (by decide) _).setR rCOut (by decide) _
  -- Phase 2: emitQHeader
  have rEmitHdr := emitQHeader_spec (w := encodeQuantumCircuit c) B rCAnc rCOut (by decide) (by decide)
    ρ1 (encodeHeader c.ancillas c.output.val).length hc1
    (by dsimp [ρ1]; simp [setR_eq_ite]; omega) (by dsimp [ρ1]; simp; omega)
  have hHdrEq : encodeHeader (ρ1 rCAnc) (ρ1 rCOut) = encodeHeader c.ancillas c.output.val := by
    dsimp [ρ1]; congr 1 <;> simp [setR_eq_ite]
  rw [hHdrEq] at rEmitHdr
  -- Phase 3: countGatesStmt
  have rCnt := countGatesStmt_spec c B ρ1 hc1
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rFL (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG1 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG2 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG3 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCL (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCL2 (by decide)) hB10
  let ρ2 := setR (setR ρ1 rCL c.gates.length) rCL2 c.gates.length
  have hc2 : Clean ρ2 := (hc1.setR rCL (by decide) _).setR rCL2 (by decide) _
  -- Phase 4: clear rTIdx
  have rClrTIdx := clear_spec (w := encodeQuantumCircuit c) rTIdx ρ2 (encodeQuantumCircuit c).length
  let ρ3 := setR ρ2 rTIdx 0
  have hc3 : Clean ρ3 := hc2.setR rTIdx (by decide) 0
  -- Phase 5: Pass 1 loop
  let scanBody : ArrStmt NR := .ifBit 0 rTScan (.base .skip) (.base scanInnerStmt)
  let pass1Body : ArrStmt NR :=
    .seq (.base (setE rCIdx (.reg rTIdx)))
      (.seq (.base fetchGateStmt)
        (.seq (.base saveGate0Stmt)
          (.seq (.base (clear rTDone))
            (.seq (.base (clear rTFound))
              (.seq (.base (setE rTScan (.reg rTIdx)))
                (.seq (.whileDec rTScan scanBody)
                  (.seq (.whileDec rTFound (.seq (.setBit 0 rTTop) (.setBit 0 rTIdx)))
                    (.base (.inc rTIdx)))))))))
  have hPass1 : ∀ (rem : Nat) (ρ : Regs NR) (p : Nat),
      rem ≤ c.gates.length →
      Clean ρ → p ≤ B →
      ρ rCL = rem →
      ρ rTIdx = c.gates.length - rem →
      ρ rCL2 = c.gates.length →
      ρ rFL = 0 → ρ rG1 = 0 → ρ rG2 = 0 → ρ rG3 = 0 → ρ rCPos = 0 → ρ rCTmp = 0 →
      ρ rCIdx ≤ B → ρ rCKnd ≤ B → ρ rCW1 ≤ B → ρ rCW2 ≤ B → ρ rCWT ≤ B →
      ρ rTKnd0 ≤ B → ρ rTW10 ≤ B → ρ rTW20 ≤ B → ρ rTWT0 ≤ B →
      ρ rTScan ≤ B → ρ rTFound ≤ B → ρ rTTop ≤ B → ρ rTSame ≤ B → ρ rTDone ≤ B →
      ∃ (ρ' : Regs NR) (p' : Nat),
        p' ≤ B ∧
        ArrRuns (encodeQuantumCircuit c) (.whileDec rCL pass1Body)
          ρ p (commIdxState c.gates (c.gates.length - rem)).2
          ρ' p' (commIdxState c.gates c.gates.length).2
          (rem * cb B 25000 4 + 2) [] ∧
        Clean ρ' ∧ ρ' rCL2 = c.gates.length ∧
        ρ' rFL = 0 ∧ ρ' rG1 = 0 ∧ ρ' rG2 = 0 ∧ ρ' rG3 = 0 ∧ ρ' rCPos = 0 ∧ ρ' rCTmp = 0 ∧
        ρ' rCIdx ≤ B ∧ ρ' rCKnd ≤ B ∧ ρ' rCW1 ≤ B ∧ ρ' rCW2 ≤ B ∧ ρ' rCWT ≤ B := by
    intro rem
    induction rem with
    | zero =>
      intro ρ p _ hc hp hL _ hL2 hFL hG1 hG2 hG3 hPos hTmp hCIdx hK h1 h2 hT _ _ _ _ _ _ _ _ _
      simp only [Nat.sub_zero]
      exact ⟨ρ, p, hp, ⟨2, by omega, .whileDecZ hL⟩, hc, hL2, hFL, hG1, hG2, hG3, hPos, hTmp, hCIdx, hK, h1, h2, hT⟩
    | succ rem ih =>
      intro ρ p hrem hc hp hL hTIdx hL2 hFL hG1 hG2 hG3 hPos hTmp hCIdx hK h1 h2 hT
        hK0 h10 h20 hT0 hSc hFnd hTop hS hDn
      let idx := c.gates.length - (rem + 1)
      have hidxLt : idx < c.gates.length := by omega
      have hidx1 : c.gates.length - rem = idx + 1 := by omega
      let g0 := c.gates[idx]'hidxLt
      have hL0 := gateFields_le c B hB g0
      let Ak := (commIdxState c.gates idx).2
      let pEnd := (encodeQuantumCircuit c).length
      let ρd := setR ρ rCL rem
      have hcd : Clean ρd := hc.setR rCL (by decide) rem
      -- Step 1: setE rCIdx (.reg rTIdx)
      have rSetIdx := setE_spec (w := encodeQuantumCircuit c) B rCIdx (by decide) (.reg rTIdx)
        ⟨fun r hr => by simp [Ex.regs] at hr; rw [hr]; decide, by simp [Ex.need]⟩
        ρd p hcd (by simp [Ex.AllLe, ρd, setR_eq_ite, hTIdx]; omega)
        (by dsimp [ρd]; simp [setR_eq_ite, hCIdx])
      have hEvIdx : (Ex.reg rTIdx).eval ρd = idx := by dsimp [Ex.eval, ρd, idx]; simp [setR_eq_ite, hTIdx]
      rw [hEvIdx] at rSetIdx
      let ρa := setR ρd rCIdx idx
      have hca : Clean ρa := hcd.setR rCIdx (by decide) idx
      -- Step 2: fetchGateStmt
      have rFetch := fetchGateStmt_spec c B ρa p hca
        (by dsimp [ρa, ρd]; simp [setR_eq_ite, hFL])
        (by dsimp [ρa, ρd]; simp [setR_eq_ite, hG1])
        (by dsimp [ρa, ρd]; simp [setR_eq_ite, hG2])
        (by dsimp [ρa, ρd]; simp [setR_eq_ite, hG3])
        (by dsimp [ρa, ρd]; simp [setR_eq_ite, hPos])
        (by dsimp [ρa, ρd]; simp [setR_eq_ite, hTmp])
        (by dsimp [ρa]; simp only [setR_same]; exact hidxLt) hp
        (by dsimp [ρa, ρd]; simp [setR_eq_ite, hK])
        (by dsimp [ρa, ρd]; simp [setR_eq_ite, h1])
        (by dsimp [ρa, ρd]; simp [setR_eq_ite, h2])
        (by dsimp [ρa, ρd]; simp [setR_eq_ite, hT]) hB10
      let ρb := setR (setR (setR (setR ρa rCKnd (gateKind g0)) rCW1 (gateW1 g0))
        rCW2 (gateW2 g0)) rCWT (gateWT g0)
      have rFetch' : Runs (encodeQuantumCircuit c) fetchGateStmt ρa p ρb pEnd (cb B 6000 3) [] := by
        simpa [ρa, ρb, g0, pEnd] using rFetch
      have hcb : Clean ρb :=
        (((hca.setR rCKnd (by decide) _).setR rCW1 (by decide) _).setR rCW2 (by decide) _).setR rCWT (by decide) _
      -- Step 3: saveGate0Stmt
      have rSave := saveGate0Stmt_spec (w := encodeQuantumCircuit c) B ρb pEnd hcb
        (by dsimp [ρb]; simp [setR_eq_ite, hL0.1])
        (by dsimp [ρb]; simp [setR_eq_ite, hL0.2.1])
        (by dsimp [ρb]; simp [setR_eq_ite, hL0.2.2.1])
        (by dsimp [ρb]; simp [hL0.2.2.2])
        (by dsimp [ρb, ρa, ρd]; simp [setR_eq_ite, hK0])
        (by dsimp [ρb, ρa, ρd]; simp [setR_eq_ite, h10])
        (by dsimp [ρb, ρa, ρd]; simp [setR_eq_ite, h20])
        (by dsimp [ρb, ρa, ρd]; simp [setR_eq_ite, hT0])
      let ρc := setR (setR (setR (setR ρb rTKnd0 (ρb rCKnd)) rTW10 (ρb rCW1)) rTW20 (ρb rCW2)) rTWT0 (ρb rCWT)
      have hcc : Clean ρc :=
        (((hcb.setR rTKnd0 (by decide) _).setR rTW10 (by decide) _).setR rTW20 (by decide) _).setR rTWT0 (by decide) _
      -- Step 4: clear rTDone, clear rTFound, setE rTScan (.reg rTIdx)
      have rClrD := clear_spec (w := encodeQuantumCircuit c) rTDone ρc pEnd
      let ρe := setR ρc rTDone 0
      have hce : Clean ρe := hcc.setR rTDone (by decide) 0
      have rClrF := clear_spec (w := encodeQuantumCircuit c) rTFound ρe pEnd
      let ρf := setR ρe rTFound 0
      have hcf : Clean ρf := hce.setR rTFound (by decide) 0
      have rSetSc := setE_spec (w := encodeQuantumCircuit c) B rTScan (by decide) (.reg rTIdx)
        ⟨fun r hr => by simp [Ex.regs] at hr; rw [hr]; decide, by simp [Ex.need]⟩
        ρf pEnd hcf (by simp [Ex.AllLe, ρf, ρe, ρc, ρb, ρa, ρd, setR_eq_ite, hTIdx]; omega)
        (by dsimp [ρf, ρe, ρc, ρb, ρa, ρd]; simp [setR_eq_ite, hSc])
      have hEvSc : (Ex.reg rTIdx).eval ρf = idx := by
        dsimp [Ex.eval, ρf, ρe, ρc, ρb, ρa, ρd, idx]; simp [setR_eq_ite, hTIdx]
      rw [hEvSc] at rSetSc
      let ρg := setR ρf rTScan idx
      have hInvG : ScanInv c B idx (c.gates[idx]'hidxLt) ρg :=
        { clean := hcf.setR rTScan (by decide) idx
          hK0 := by dsimp [ρg, ρf, ρe, ρc, ρb, g0]; simp [setR_eq_ite]
          h10 := by dsimp [ρg, ρf, ρe, ρc, ρb, g0]; simp [setR_eq_ite]
          h20 := by dsimp [ρg, ρf, ρe, ρc, ρb, g0]; simp [setR_eq_ite]
          hT0 := by dsimp [ρg, ρf, ρe, ρc, ρb, g0]; simp [setR_eq_ite]
          hFL := by dsimp [ρg, ρf, ρe, ρc, ρb, ρa, ρd]; simp [setR_eq_ite, hFL]
          hG1 := by dsimp [ρg, ρf, ρe, ρc, ρb, ρa, ρd]; simp [setR_eq_ite, hG1]
          hG2 := by dsimp [ρg, ρf, ρe, ρc, ρb, ρa, ρd]; simp [setR_eq_ite, hG2]
          hG3 := by dsimp [ρg, ρf, ρe, ρc, ρb, ρa, ρd]; simp [setR_eq_ite, hG3]
          hPos := by dsimp [ρg, ρf, ρe, ρc, ρb, ρa, ρd]; simp [setR_eq_ite, hPos]
          hTmp := by dsimp [ρg, ρf, ρe, ρc, ρb, ρa, ρd]; simp [setR_eq_ite, hTmp]
          hIdx := by dsimp [ρg, ρf, ρe, ρc, ρb, ρa]; simp [setR_eq_ite]; omega
          hK := by dsimp [ρg, ρf, ρe, ρc, ρb]; simp [setR_eq_ite, hL0.1]
          h1 := by dsimp [ρg, ρf, ρe, ρc, ρb]; simp [setR_eq_ite, hL0.2.1]
          h2 := by dsimp [ρg, ρf, ρe, ρc, ρb]; simp [setR_eq_ite, hL0.2.2.1]
          hT := by dsimp [ρg, ρf, ρe, ρc, ρb]; simp [setR_eq_ite, hL0.2.2.2]
          hS := by dsimp [ρg, ρf, ρe, ρc, ρb, ρa, ρd]; simp [setR_eq_ite, hS]
          hTop := by dsimp [ρg, ρf, ρe, ρc, ρb, ρa, ρd]; simp [setR_eq_ite, hTop]
          hTIdx := by dsimp [ρg, ρf, ρe, ρc, ρb, ρa, ρd, idx]; simp [setR_eq_ite, hTIdx] }
      -- Step 5: backward scan loop
      obtain ⟨ρh, ph, hph, hScan, hInvh, hSch, hDnh, hCLh, hCL2h, _, _, hMatch⟩ :=
        (scanLoop_spec c B idx hB hidxLt Ak idx ρg pEnd (Nat.le_refl _) hLenB (by simp [ρg]) hInvG).2
          (by dsimp [ρg, ρf, ρe]; simp [setR_eq_ite]) (by dsimp [ρg, ρf]; simp [setR_eq_ite])
      -- Step 6: conditional cancellation whileDec rTFound
      have hFndMatch := findCancel_eq_tryCancelIdx c.gates idx hidxLt
      rw [hFndMatch] at hMatch
      have hAnext : ∃ ρi : Regs NR,
          ArrRuns (encodeQuantumCircuit c)
            (.whileDec rTFound (.seq (.setBit 0 rTTop) (.setBit 0 rTIdx)))
            ρh ph Ak ρi ph (commIdxState c.gates (idx + 1)).2 (cb B 100 1) [] ∧
          Clean ρi ∧ ρi rTFound = 0 ∧
          (∀ r : Rg, r ≠ rTFound → ρi r = ρh r) := by
        dsimp only [commIdxState]
        simp only [hidxLt, ↓reduceDIte]
        cases hti : tryCancelIdx c.gates (c.gates[idx]'hidxLt) (commIdxState c.gates idx).1 with
        | none =>
          rw [hti] at hMatch
          simp only [Option.map_none] at hMatch
          refine ⟨ρh, ⟨2, by simp [cb, Nat.pow_one]; omega, .whileDecZ hMatch⟩, hInvh.clean, hMatch, fun _ _ => rfl⟩
        | some pr =>
          rcases pr with ⟨hit, stk'⟩
          rw [hti] at hMatch
          simp only [Option.map_some] at hMatch
          obtain ⟨hF1, hTopHit⟩ := hMatch
          let ρi := setR ρh rTFound 0
          have hT1 : ρi rTTop = hit := by dsimp [ρi]; rw [setR_other _ _ (by decide), hTopHit]
          have hI1 : ρi rTIdx = idx := by dsimp [ρi]; rw [setR_other _ _ (by decide), hInvh.hTIdx]
          have hHitLe : hit ≤ B := by rw [← hTopHit]; exact hInvh.hTop
          have hs1 : ArrExec (encodeQuantumCircuit c) (.setBit 0 rTTop) ρi ph Ak
              ρi ph (setArr Ak 0 hit) (2 * hit + 3) [] := by
            rw [← hT1]; exact .setBit
          have hs2 : ArrExec (encodeQuantumCircuit c) (.setBit 0 rTIdx) ρi ph (setArr Ak 0 hit)
              ρi ph (setArr (setArr Ak 0 hit) 0 idx) (2 * idx + 3) [] := by
            rw [← hI1]; exact .setBit
          have hseq : ArrExec (encodeQuantumCircuit c) (.seq (.setBit 0 rTTop) (.setBit 0 rTIdx))
              ρi ph Ak ρi ph (setArr (setArr Ak 0 hit) 0 idx) ((2 * hit + 3) + (2 * idx + 3)) ([] ++ []) :=
            .seq hs1 hs2
          have hexit : ArrExec (encodeQuantumCircuit c)
              (.whileDec rTFound (.seq (.setBit 0 rTTop) (.setBit 0 rTIdx)))
              ρi ph (setArr (setArr Ak 0 hit) 0 idx) ρi ph (setArr (setArr Ak 0 hit) 0 idx) 2 [] :=
            .whileDecZ (by simp [ρi])
          refine ⟨ρi, ⟨2 + ((2 * hit + 3) + (2 * idx + 3)) + 1 + 2, by simp [cb, Nat.pow_one]; omega,
            by simpa using ArrExec.whileDecS hF1 hseq hexit⟩,
            hInvh.clean.setR rTFound (by decide) 0, by simp [ρi],
            fun r hr => by dsimp [ρi]; exact setR_other ρh 0 hr⟩
      obtain ⟨ρi, hCanc, hci, hFi0, hIeq⟩ := hAnext
      -- Step 7: inc rTIdx
      have rInc := Runs.inc (w := encodeQuantumCircuit c) rTIdx ρi ph
      have hTIdxI : ρi rTIdx = idx := by rw [hIeq rTIdx (by decide), hInvh.hTIdx]
      rw [hTIdxI] at rInc
      let ρnext := setR ρi rTIdx (idx + 1)
      have rBody := (ofRuns rSetIdx).seq ((ofRuns rFetch').seq ((ofRuns rSave).seq
        ((ofRuns rClrD).seq ((ofRuns rClrF).seq ((ofRuns rSetSc).seq
          (hScan.seq (hCanc.seq (ofRuns rInc))))))))
      -- Induction step
      have hCLi : ρnext rCL = rem := by
        dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq rCL (by decide), hCLh]
        dsimp [ρg, ρf, ρe, ρc, ρb, ρa, ρd]; simp [setR_eq_ite]
      have hCL2i : ρnext rCL2 = c.gates.length := by
        dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq rCL2 (by decide), hCL2h]
        dsimp [ρg, ρf, ρe, ρc, ρb, ρa, ρd]; simp [setR_eq_ite, hL2]
      obtain ⟨ρ', p', hp', hIH, hc', hL2', hFL', hG1', hG2', hG3', hPos', hTmp', hCIdx', hK', h1', h2', hT'⟩ :=
        ih ρnext ph (by omega) (hci.setR rTIdx (by decide) _) hph hCLi
          (by dsimp [ρnext]; simp [hidx1]) hCL2i
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide)]; exact hInvh.hFL)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide)]; exact hInvh.hG1)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide)]; exact hInvh.hG2)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide)]; exact hInvh.hG3)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide)]; exact hInvh.hPos)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide)]; exact hInvh.hTmp)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide)]; exact hInvh.hIdx)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide)]; exact hInvh.hK)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide)]; exact hInvh.h1)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide)]; exact hInvh.h2)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide)]; exact hInvh.hT)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide), hInvh.hK0]; exact hL0.1)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide), hInvh.h10]; exact hL0.2.1)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide), hInvh.h20]; exact hL0.2.2.1)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide), hInvh.hT0]; exact hL0.2.2.2)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide), hSch]; omega)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hFi0]; omega)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide)]; exact hInvh.hTop)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide)]; exact hInvh.hS)
          (by dsimp [ρnext]; rw [setR_other _ _ (by decide), hIeq _ (by decide)]; omega)
      rw [hidx1] at hIH
      obtain ⟨cb1, hcb1, heb1⟩ := rBody
      obtain ⟨ci, hci', hei⟩ := hIH
      refine ⟨ρ', p', hp', ⟨2 + cb1 + 1 + ci, ?_, by simpa [List.append_nil] using ArrExec.whileDecS hL heb1 hei⟩,
        hc', hL2', hFL', hG1', hG2', hG3', hPos', hTmp', hCIdx', hK', h1', h2', hT'⟩
      have hScan4 : idx * cb B 12000 3 ≤ cb B 12000 4 := by
        unfold cb
        calc idx * (12000 * (B + 1) ^ 3)
            ≤ (B + 1) * (12000 * (B + 1) ^ 3) := Nat.mul_le_mul_right _ (by omega)
          _ = 12000 * ((B + 1) ^ 3 * (B + 1)) := by rw [Nat.mul_left_comm, Nat.mul_comm (B + 1)]
          _ = 12000 * (B + 1) ^ 4 := by rw [← Nat.pow_succ]
      have hFetch4 : cb B 6000 3 ≤ cb B 6000 4 := cb_d (by omega)
      have hSave4 : cb B 200 1 ≤ cb B 200 4 := cb_d (by omega)
      have hCanc4 : cb B 100 1 ≤ cb B 100 4 := cb_d (by omega)
      have hSet4 : cb B 39 1 ≤ cb B 39 4 := cb_d (by omega)
      have hDnB : ρc rTDone ≤ B := by dsimp [ρc, ρb, ρa, ρd]; simp [setR_eq_ite, hDn]
      have hFndB : ρe rTFound ≤ B := by dsimp [ρe, ρc, ρb, ρa, ρd]; simp [setR_eq_ite, hFnd]
      have hLin4 : 6 * ρc rTDone + 2 + (6 * ρe rTFound + 2) + 20 ≤ cb B 30 4 :=
        Nat.le_trans (by unfold cb; rw [Nat.pow_one]; omega) (cb_d (d := 1) (d' := 4) (by omega))
      simp only [Ex.cc, Ex.dd, Nat.max_self] at hcb1
      have hstep : 2 + cb1 + 1 ≤ cb B 25000 4 := by
        unfold cb at hScan4 hFetch4 hSave4 hCanc4 hSet4 hLin4 hcb1 ⊢
        have := one_le_pw B 4; omega
      rw [Nat.succ_mul]; omega
  -- Instantiate Pass 1
  obtain ⟨ρ4, p4, hp4, hP1, hc4, hL24, hFL4, hG14, hG24, hG34, hPos4, hTmp4, hCIdx4, hK4, h14, h24, hT4⟩ :=
    hPass1 c.gates.length ρ3 (encodeQuantumCircuit c).length (Nat.le_refl _) hc3 hLenB
      (by dsimp [ρ3, ρ2]; simp [setR_eq_ite])
      (by simp [ρ3])
      (by dsimp [ρ3, ρ2]; simp [setR_eq_ite])
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rFL (by decide))
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG1 (by decide))
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG2 (by decide))
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG3 (by decide))
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCPos (by decide))
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCTmp (by decide))
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, regs0_ne_zero n rCIdx (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, regs0_ne_zero n rCKnd (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, regs0_ne_zero n rCW1 (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, regs0_ne_zero n rCW2 (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, regs0_ne_zero n rCWT (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, regs0_ne_zero n rTKnd0 (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, regs0_ne_zero n rTW10 (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, regs0_ne_zero n rTW20 (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, regs0_ne_zero n rTWT0 (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, regs0_ne_zero n rTScan (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, regs0_ne_zero n rTFound (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, regs0_ne_zero n rTTop (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, regs0_ne_zero n rTSame (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite, regs0_ne_zero n rTDone (by decide)])
  simp only [Nat.sub_self, commIdxState] at hP1
  let AFin := (commIdxState c.gates c.gates.length).2
  -- Phase 6: clear rCIdx
  have rClrIdx := clear_spec (w := encodeQuantumCircuit c) rCIdx ρ4 p4
  let ρ5 := setR ρ4 rCIdx 0
  have hc5 : Clean ρ5 := hc4.setR rCIdx (by decide) 0
  -- Phase 7: Pass 2 loop
  let pass2Body : ArrStmt NR :=
    .seq (.ifBit 0 rCIdx (.base .skip) (.seq (.base fetchGateStmt) (.base emitFetchedGateClean)))
      (.base (.inc rCIdx))
  have hPass2 : ∀ (rem : Nat) (ρ : Regs NR) (p : Nat),
      rem ≤ c.gates.length → Clean ρ → p ≤ B →
      ρ rCL2 = rem → ρ rCIdx = c.gates.length - rem →
      ρ rFL = 0 → ρ rG1 = 0 → ρ rG2 = 0 → ρ rG3 = 0 → ρ rCPos = 0 → ρ rCTmp = 0 →
      ρ rCKnd ≤ B → ρ rCW1 ≤ B → ρ rCW2 ≤ B → ρ rCWT ≤ B →
      ∃ (ρ' : Regs NR) (p' : Nat),
        ArrRuns (encodeQuantumCircuit c) (.whileDec rCL2 pass2Body) ρ p AFin ρ' p' AFin
          (rem * cb B 7000 3 + 2)
          (encodeQuantumGates (filterByIdx (fun j => !(AFin 0 j))
            (c.gates.length - rem) (c.gates.drop (c.gates.length - rem)))) := by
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
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite, hFL])
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite, hG1])
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite, hG2])
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite, hG3])
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite, hPos])
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite, hTmp])
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite, hK])
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite, h1])
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite, h2])
          (by dsimp [ρnext, ρd]; simp [setR_eq_ite, hT])
        rw [hidx1] at hIH
        obtain ⟨cb1, hcb1, heb1⟩ := rBody
        obtain ⟨ci, hci, hei⟩ := hIH
        refine ⟨ρ', p', ⟨2 + cb1 + 1 + ci, ?_, ?_⟩⟩
        · have hlin : 2 * B + 10 ≤ cb B 10 3 :=
            Nat.le_trans (by unfold cb; rw [Nat.pow_one]; omega) (cb_d (d := 1) (d' := 3) (by omega))
          have hstep : 2 + cb1 + 1 ≤ cb B 7000 3 := by unfold cb at hlin ⊢; omega
          rw [Nat.succ_mul]; omega
        · have hComb := ArrExec.whileDecS hL2 heb1 hei
          have hOutEq : ([] ++ []) ++ encodeQuantumGates (filterByIdx (fun j => !(AFin 0 j))
              (idx + 1) (c.gates.drop (idx + 1))) =
              encodeQuantumGates (filterByIdx (fun j => !(AFin 0 j)) idx (c.gates.drop idx)) := by
            rw [hdrop]; simp [filterByIdx, hbit]
          rw [hOutEq] at hComb; exact hComb
      | false =>
        have hFetch := fetchGateStmt_spec c B ρd p hcd
          (by dsimp [ρd]; simp [setR_eq_ite, hFL])
          (by dsimp [ρd]; simp [setR_eq_ite, hG1])
          (by dsimp [ρd]; simp [setR_eq_ite, hG2])
          (by dsimp [ρd]; simp [setR_eq_ite, hG3])
          (by dsimp [ρd]; simp [setR_eq_ite, hPos])
          (by dsimp [ρd]; simp [setR_eq_ite, hTmp])
          (by rw [hIdxEq]; exact hidxLt) hp
          (by dsimp [ρd]; simp [setR_eq_ite, hK])
          (by dsimp [ρd]; simp [setR_eq_ite, h1])
          (by dsimp [ρd]; simp [setR_eq_ite, h2])
          (by dsimp [ρd]; simp [setR_eq_ite, hT]) hB10
        have hFetch' : Runs (encodeQuantumCircuit c) fetchGateStmt ρd p
            (setR (setR (setR (setR ρd rCKnd (gateKind g)) rCW1 (gateW1 g))
              rCW2 (gateW2 g)) rCWT (gateWT g))
            (encodeQuantumCircuit c).length (cb B 6000 3) [] := by
          simpa [g, hIdxEq] using hFetch
        let ρf := setR (setR (setR (setR ρd rCKnd (gateKind g)) rCW1 (gateW1 g))
          rCW2 (gateW2 g)) rCWT (gateWT g)
        have hcf : Clean ρf :=
          (((hcd.setR rCKnd (by decide) _).setR rCW1 (by decide) _).setR rCW2 (by decide) _).setR rCWT (by decide) _
        have hLg := gateFields_le c B hB g
        have hEmit := emitFetchedGateClean_spec (w := encodeQuantumCircuit c) B g ρf (encodeQuantumCircuit c).length hcf
          (by dsimp [ρf]; simp [setR_eq_ite])
          (by dsimp [ρf]; simp [setR_eq_ite])
          (by dsimp [ρf]; simp [setR_eq_ite])
          (by dsimp [ρf]; simp) (by omega)
        have hFE := (ofRuns (A := AFin) hFetch').seq (ofRuns (A := AFin) hEmit)
        obtain ⟨cfe, hcfe, hefe⟩ := hFE
        have hIf : ArrRuns (encodeQuantumCircuit c)
            (.ifBit 0 rCIdx (.base .skip) (.seq (.base fetchGateStmt) (.base emitFetchedGateClean)))
            ρd p AFin ρf (encodeQuantumCircuit c).length AFin
            (2 * B + 3 + (cb B 6000 3 + cb B 500 1 + 1)) (encodeQuantumGate g) :=
          ⟨2 * ρd rCIdx + 3 + (cfe + 1), by omega,
            by simpa using ArrExec.ifBitF (by rw [hIdxEq]; exact hbit) hefe⟩
        have rInc := Runs.inc (w := encodeQuantumCircuit c) rCIdx ρf (encodeQuantumCircuit c).length
        have hIdxF : ρf rCIdx = idx := by dsimp [ρf]; simp [setR_eq_ite, hIdxEq]
        rw [hIdxF] at rInc
        let ρnext := setR ρf rCIdx (idx + 1)
        have rBody := hIf.seq (ofRuns rInc)
        obtain ⟨ρ', p', hIH⟩ := ih ρnext (encodeQuantumCircuit c).length (by omega)
          (hcf.setR rCIdx (by decide) (idx + 1)) hLenB
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite])
          (by dsimp [ρnext]; simp; exact hidx1.symm)
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite, hFL])
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite, hG1])
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite, hG2])
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite, hG3])
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite, hPos])
          (by dsimp [ρnext, ρf, ρd]; simp [setR_eq_ite, hTmp])
          (by dsimp [ρnext, ρf]; simp [setR_eq_ite, hLg.1])
          (by dsimp [ρnext, ρf]; simp [setR_eq_ite, hLg.2.1])
          (by dsimp [ρnext, ρf]; simp [setR_eq_ite, hLg.2.2.1])
          (by dsimp [ρnext, ρf]; simp [setR_eq_ite, hLg.2.2.2])
        rw [hidx1] at hIH
        obtain ⟨cb1, hcb1, heb1⟩ := rBody
        obtain ⟨ci, hci, hei⟩ := hIH
        refine ⟨ρ', p', ⟨2 + cb1 + 1 + ci, ?_, ?_⟩⟩
        · have h500 : cb B 500 1 ≤ cb B 500 3 := cb_d (by omega)
          have hlin : 2 * B + 10 ≤ cb B 10 3 :=
            Nat.le_trans (by unfold cb; rw [Nat.pow_one]; omega) (cb_d (d := 1) (d' := 3) (by omega))
          have hstep : 2 + cb1 + 1 ≤ cb B 7000 3 := by
            unfold cb at h500 hlin hcb1 ⊢; have := one_le_pw B 3; omega
          rw [Nat.succ_mul]; omega
        · have hComb := ArrExec.whileDecS hL2 heb1 hei
          have hOutEq : (encodeQuantumGate g ++ []) ++ encodeQuantumGates (filterByIdx (fun j => !(AFin 0 j))
              (idx + 1) (c.gates.drop (idx + 1))) =
              encodeQuantumGates (filterByIdx (fun j => !(AFin 0 j)) idx (c.gates.drop idx)) := by
            rw [hdrop]; simp [filterByIdx, hbit, encodeQuantumGates, g]
          rw [hOutEq] at hComb; exact hComb
  -- Instantiate Pass 2
  obtain ⟨ρ6, p6, hP2⟩ := hPass2 c.gates.length ρ5 p4 (Nat.le_refl _) hc5 hp4
    (by dsimp [ρ5]; simp [setR_eq_ite, hL24])
    (by simp [ρ5])
    (by dsimp [ρ5]; simp [setR_eq_ite, hFL4])
    (by dsimp [ρ5]; simp [setR_eq_ite, hG14])
    (by dsimp [ρ5]; simp [setR_eq_ite, hG24])
    (by dsimp [ρ5]; simp [setR_eq_ite, hG34])
    (by dsimp [ρ5]; simp [setR_eq_ite, hPos4])
    (by dsimp [ρ5]; simp [setR_eq_ite, hTmp4])
    (by dsimp [ρ5]; simp [setR_eq_ite, hK4])
    (by dsimp [ρ5]; simp [setR_eq_ite, h14])
    (by dsimp [ρ5]; simp [setR_eq_ite, h24])
    (by dsimp [ρ5]; simp [setR_eq_ite, hT4])
  simp only [Nat.sub_self, List.drop_zero] at hP2
  rw [cancelCommuting_eq_filterByIdx] at hP2
  -- Combine all 7 phases
  have hAll := (ofRuns rHdr).seq ((ofRuns rEmitHdr).seq ((ofRuns rCnt).seq
    ((ofRuns rClrTIdx).seq (hP1.seq ((ofRuns rClrIdx).seq hP2)))))
  have hOutEq : [] ++ (encodeHeader c.ancillas c.output.val ++ ([] ++ ([] ++ ([] ++ ([] ++
      encodeQuantumGates (cancelCommutingGates c.gates)))))) =
      encodeQuantumCircuit (cancelCommuting c) := by
    simp [encodeQuantumCircuit, cancelCommuting]
  rw [hOutEq] at hAll
  refine ⟨ρ6, p6, AFin, hAll.mono ?_⟩
  have h1 : cb B 410 2 ≤ cb B 410 5 := cb_d (by omega)
  have h2 : cb B 220 1 ≤ cb B 220 5 := cb_d (by omega)
  have h3 : cb B 1600 3 ≤ cb B 1600 5 := cb_d (by omega)
  have h4 : 6 * ρ2 rTIdx + 2 ≤ cb B 10 5 := by
    have hz : ρ2 rTIdx = 0 := by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rTIdx (by decide)
    rw [hz]; unfold cb; have := one_le_pw B 5; omega
  have h5 : 6 * ρ4 rCIdx + 2 ≤ cb B 10 5 :=
    Nat.le_trans (by unfold cb; rw [Nat.pow_one]; omega) (cb_d (d := 1) (d' := 5) (by omega))
  have h6 : c.gates.length * cb B 25000 4 ≤ cb B 25000 5 := by
    unfold cb
    calc c.gates.length * (25000 * (B + 1) ^ 4)
        ≤ (B + 1) * (25000 * (B + 1) ^ 4) := Nat.mul_le_mul_right _ (by omega)
      _ = 25000 * ((B + 1) ^ 4 * (B + 1)) := by rw [Nat.mul_left_comm, Nat.mul_comm (B + 1)]
      _ = 25000 * (B + 1) ^ 5 := by rw [← Nat.pow_succ]
  have h7 : c.gates.length * cb B 7000 3 ≤ cb B 7000 5 := by
    have h34 : cb B 7000 3 ≤ cb B 7000 4 := cb_d (by omega)
    have hmul : c.gates.length * cb B 7000 3 ≤ c.gates.length * cb B 7000 4 :=
      Nat.mul_le_mul_left _ h34
    refine Nat.le_trans hmul ?_
    unfold cb
    calc c.gates.length * (7000 * (B + 1) ^ 4)
        ≤ (B + 1) * (7000 * (B + 1) ^ 4) := Nat.mul_le_mul_right _ (by omega)
      _ = 7000 * ((B + 1) ^ 4 * (B + 1)) := by rw [Nat.mul_left_comm, Nat.mul_comm (B + 1)]
      _ = 7000 * (B + 1) ^ 5 := by rw [← Nat.pow_succ]
  unfold cb at h1 h2 h3 h4 h5 h6 h7 ⊢
  have := one_le_pw B 5
  omega

/-- **HEADLINE P-UNIFORMITY THEOREM (PROVED, ZERO `sorry`).**
    `cancelCommuting` unconditionally preserves `PUniformQuantum` for every P-uniform,
    polynomial-size quantum circuit family. -/
theorem cancelCommuting_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => cancelCommuting (f n)) := by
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
  have hcost : PolyBounded (fun n => cb (B n) 60000 5) :=
    PolyBounded.mono (fun _ => Nat.le_refl _)
      (PolyBounded.scale 60000 (polyBounded_pow hB1 5))
  unfold PUniformQuantum
  refine arr_polyTime_compose hU cancelCommutingEmitter
    (fun n => encodeQuantumCircuit (cancelCommuting (f n)))
    (fun n => cb (B n) 60000 5) hcost ?_
  intro n
  obtain ⟨ρ, p, A', c, hc, he⟩ :=
    cancelCommutingEmitter_spec (f n) (B n) (by dsimp [B]; have := hlen n; omega)
  exact ⟨ρ, p, A', c, hc, he⟩

/-! ## 4. Composed P-Uniformity & `UniformP` Theorems -/

theorem reduceCommuteBasisHT_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => reduceCommuteBasisHT (f n)) := by
  have hU1 := propBasis_pUniform f hU hAnc hGates
  have hG1 : PolyBounded (fun n => (propBasis (f n)).gates.length) :=
    PolyBounded.mono (fun n => propBasis_gates_le (f n)) hGates
  have hU2 := cancelCommuting_pUniform (fun n => propBasis (f n)) hU1 hAnc hG1
  have hG2 : PolyBounded (fun n => (cancelCommuting (propBasis (f n))).gates.length) :=
    PolyBounded.mono (fun n => cancelCommuting_gates_le (propBasis (f n))) hG1
  exact reduceH_pUniform (fun n => cancelCommuting (propBasis (f n))) hU2 hAnc hG2

theorem normalizeConeCommute_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => normalizeConeCommute (f n)) := by
  have hU1 := reduceCommuteBasisHT_pUniform f hU hAnc hGates
  have hG1 : PolyBounded (fun n => (reduceCommuteBasisHT (f n)).gates.length) :=
    PolyBounded.mono (fun n => reduceCommuteBasisHT_gates_le (f n)) hGates
  exact pruneBackwardCone_pUniform (fun n => reduceCommuteBasisHT (f n)) hU1 hAnc hG1

theorem reduceCommuteBasisHT_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSplit : SplitLogToffoli (fun n => reduceCommuteBasisHT (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (reduceCommuteBasisHT_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceCommuteBasisHT_gates_le (f n)) hGates)
    (reduceCommuteBasisHT_decides hDec)
    hSplit

theorem reduceCommuteBasisHT_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogH : LogHadamard (fun n => reduceCommuteBasisHT (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => reduceCommuteBasisHT (f n)) L
    (reduceCommuteBasisHT_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceCommuteBasisHT_gates_le (f n)) hGates)
    (reduceCommuteBasisHT_decides hDec)
    hLogH

theorem normalizeConeCommute_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSplit : SplitLogToffoli (fun n => normalizeConeCommute (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (normalizeConeCommute_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConeCommute_gates_le (f n)) hGates)
    (normalizeConeCommute_decides hDec)
    hSplit

theorem normalizeConeCommute_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogH : LogHadamard (fun n => normalizeConeCommute (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => normalizeConeCommute (f n)) L
    (normalizeConeCommute_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConeCommute_gates_le (f n)) hGates)
    (normalizeConeCommute_decides hDec)
    hLogH

/-! ## 5. Strict-Separation Witness (`coneCommuteWitnessFamily`) -/

/-- One 4-gate commuting-cancellation block: `[H a2, Toffoli a0 a1 a2, X a2, Toffoli a0 a1 a2]`.
    The two Toffolis are separated by `X a2` (which commutes with `Toffoli a0 a1 a2`), so
    `cancelAdjT`, `propBasis`, `reduceH`, and `pruneBackwardCone` cannot cancel them,
    whereas `cancelCommuting` cancels them cleanly to `[H a2, X a2]`. -/
def repeatCommBlock {m : Nat} (a0 a1 a2 : Fin m) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    Nat → List (QGate m)
  | 0 => []
  | k + 1 =>
    [.h a2, .toffoli a0 a1 a2 h02 h12, .x a2, .toffoli a0 a1 a2 h02 h12] ++
      repeatCommBlock a0 a1 a2 h02 h12 k

/-- Explicit P-uniform poly-size witness family separating `normalizeConeCommute` from
    `LogHadamard`, `LogToffoli`, `SplitLogToffoli`, `normalizeConeH`,
    `normalizeConeHT`, AND `normalizeConeBasisHT` simultaneously. -/
def coneCommuteWitnessFamily : QuantumFamily := fun n =>
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  { ancillas := 3
    gates :=
      [.h a0, .h a1] ++
      repeatCommBlock a0 a1 a2
        (fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega) (4 * n) ++
      [.x a2]
    output := a2 }

def coneCommuteWitnessLang : Language := fun _ => True

private theorem toffoliCount_append_local {m : Nat} (a b : List (QGate m)) :
    toffoliCount (a ++ b) = toffoliCount a + toffoliCount b := by
  induction a with
  | nil => simp [toffoliCount]
  | cons g rest ih => cases g <;> simp [toffoliCount, ih] <;> omega

private theorem hCount_append_local {m : Nat} (a b : List (QGate m)) :
    hCount (a ++ b) = hCount a + hCount b := by
  induction a with
  | nil => simp [hCount]
  | cons g rest ih => cases g <;> simp [hCount, ih] <;> omega

private theorem repeatCommBlock_counts {m : Nat} (a0 a1 a2 : Fin m) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k : Nat,
      (repeatCommBlock a0 a1 a2 h02 h12 k).length = 4 * k ∧
      hCount (repeatCommBlock a0 a1 a2 h02 h12 k) = k ∧
      toffoliCount (repeatCommBlock a0 a1 a2 h02 h12 k) = 2 * k
  | 0 => by simp [repeatCommBlock, hCount, toffoliCount]
  | k + 1 => by
    obtain ⟨hl, hh, ht⟩ := repeatCommBlock_counts a0 a1 a2 h02 h12 k
    simp only [repeatCommBlock, List.cons_append, List.nil_append, List.length_cons,
      hCount, toffoliCount]
    omega

theorem coneCommuteWitnessFamily_counts (n : Nat) :
    hCount (coneCommuteWitnessFamily n).gates = 4 * n + 2 ∧
    toffoliCount (coneCommuteWitnessFamily n).gates = 8 * n ∧
    postHToffoliCount (coneCommuteWitnessFamily n) = 8 * n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
  have h12 : a1 ≠ a2 := by simp [a1, a2, Fin.ext_iff]
  obtain ⟨_, hh, ht⟩ := repeatCommBlock_counts a0 a1 a2 h02 h12 (4 * n)
  have hH : hCount (coneCommuteWitnessFamily n).gates = 4 * n + 2 := by
    change hCount (([QGate.h a0, QGate.h a1] ++ repeatCommBlock a0 a1 a2 h02 h12 (4 * n)) ++ [QGate.x a2]) = 4 * n + 2
    rw [hCount_append_local, hCount_append_local, hh]
    simp [hCount]; omega
  have hT : toffoliCount (coneCommuteWitnessFamily n).gates = 8 * n := by
    change toffoliCount (([QGate.h a0, QGate.h a1] ++ repeatCommBlock a0 a1 a2 h02 h12 (4 * n)) ++ [QGate.x a2]) = 8 * n
    rw [toffoliCount_append_local, toffoliCount_append_local, ht]
    simp [toffoliCount]; omega
  have hP : postHToffoliCount (coneCommuteWitnessFamily n) = 8 * n := by
    unfold postHToffoliCount
    change toffoliCount (splitAtFirstH (.h a0 :: .h a1 ::
      (repeatCommBlock a0 a1 a2 h02 h12 (4 * n) ++ [.x a2]))).2 = 8 * n
    simp only [splitAtFirstH, toffoliCount, toffoliCount_append_local, ht]
    omega
  exact ⟨hH, hT, hP⟩

/-! ### Identity of `propBasis`, `elimZeroCtrl`, `cancelAdjT`, `reduceH`, `pruneBackwardCone` on `coneCommuteWitnessFamily (k + 1)` -/

private theorem propBasisGates_repeatCommBlock_unknown {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ (k : Nat) (s : Fin m → WireState),
      s a0 = .unknown → s a1 = .unknown →
      propBasisGates s (repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
        repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2]
  | 0, s, _, _ => by simp [repeatCommBlock, propBasisGates]
  | k + 1, s, hs0, hs1 => by
    simp only [repeatCommBlock, List.cons_append, List.nil_append]
    rw [propBasisGates]
    have h0' : dirtyState s a2 a0 = .unknown := by simp [dirtyState, updState, h02, hs0]
    have h1' : dirtyState s a2 a1 = .unknown := by simp [dirtyState, updState, h12, hs1]
    rw [propBasisGates, h0', h1']; dsimp only
    have h0'' : dirtyState (dirtyState s a2) a2 a0 = .unknown := by simp [dirtyState, updState, h02, hs0]
    have h1'' : dirtyState (dirtyState s a2) a2 a1 = .unknown := by simp [dirtyState, updState, h12, hs1]
    rw [propBasisGates]
    have h0f : flipState (dirtyState (dirtyState s a2) a2) a2 a0 = .unknown := by
      simp [flipState, dirtyState, updState, h02, hs0]
    have h1f : flipState (dirtyState (dirtyState s a2) a2) a2 a1 = .unknown := by
      simp [flipState, dirtyState, updState, h12, hs1]
    rw [propBasisGates, h0f, h1f]; dsimp only
    have h0r : dirtyState (flipState (dirtyState (dirtyState s a2) a2) a2) a2 a0 = .unknown := by
      simp [dirtyState, flipState, updState, h02, hs0]
    have h1r : dirtyState (flipState (dirtyState (dirtyState s a2) a2) a2) a2 a1 = .unknown := by
      simp [dirtyState, flipState, updState, h12, hs1]
    rw [propBasisGates_repeatCommBlock_unknown a0 a1 a2 h02 h12 k _ h0r h1r]

theorem propBasis_coneCommuteWitnessFamily (n : Nat) :
    propBasis (coneCommuteWitnessFamily n) = coneCommuteWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
  have h02 : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
  have h12 : a1 ≠ a2 := by simp [a1, a2, Fin.ext_iff]
  show { ancillas := 3
         gates := propBasisGates (initBasisMask n 3)
           (.h a0 :: .h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * n) ++ [.x a2]))
         output := a2 } = coneCommuteWitnessFamily n
  rw [propBasisGates, propBasisGates]
  have hs0 : dirtyState (dirtyState (initBasisMask n 3) a0) a1 a0 = .unknown := by
    simp [dirtyState, updState, h01]
  have hs1 : dirtyState (dirtyState (initBasisMask n 3) a0) a1 a1 = .unknown := by
    simp [dirtyState, updState]
  rw [propBasisGates_repeatCommBlock_unknown a0 a1 a2 h02 h12 (4 * n) _ hs0 hs1]
  simp [coneCommuteWitnessFamily, a0, a1, a2]

private theorem elimZeroCtrl_repeatCommBlock_dirty {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ (k : Nat) (z : Fin m → Bool),
      z a0 = false → z a1 = false →
      elimZeroCtrl z (repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
        repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2]
  | 0, z, _, _ => by simp [repeatCommBlock, elimZeroCtrl]
  | k + 1, z, hz0, hz1 => by
    simp only [repeatCommBlock, List.cons_append, List.nil_append]
    simp only [elimZeroCtrl]
    have h0' : clearMask z a2 a0 = false := by simp [clearMask, h02, hz0]
    have h1' : clearMask z a2 a1 = false := by simp [clearMask, h12, hz1]
    simp only [h0', h1', Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have h0'' : clearMask (clearMask (clearMask z a2) a2) a2 a0 = false := by
      simp [clearMask, h02, hz0]
    have h1'' : clearMask (clearMask (clearMask z a2) a2) a2 a1 = false := by
      simp [clearMask, h12, hz1]
    simp only [h0'', h1'', Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have h0r : clearMask (clearMask (clearMask (clearMask z a2) a2) a2) a2 a0 = false := by
      simp [clearMask, h02, hz0]
    have h1r : clearMask (clearMask (clearMask (clearMask z a2) a2) a2) a2 a1 = false := by
      simp [clearMask, h12, hz1]
    rw [elimZeroCtrl_repeatCommBlock_dirty a0 a1 a2 h02 h12 k _ h0r h1r]

private theorem cancelAdjTAux_repeatCommBlock {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ (k : Nat) (acc : List (QGate m)),
      (∀ g, acc.head? = some g → sameQGate g (.x a2) = false) →
      cancelAdjTAux acc (repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
        acc.reverse ++ (repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2])
  | 0, acc, hhead => by
    cases acc with
    | nil => simp [repeatCommBlock, cancelAdjTAux]
    | cons g rest =>
      have hf := hhead g rfl
      simp [repeatCommBlock, cancelAdjTAux, hf]
  | k + 1, acc, _ => by
    simp only [repeatCommBlock, List.cons_append, List.nil_append]
    have hstep1 : cancelAdjTAux acc (.h a2 :: .toffoli a0 a1 a2 h02 h12 :: .x a2 ::
        .toffoli a0 a1 a2 h02 h12 :: (repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2])) =
        cancelAdjTAux (.h a2 :: acc) (.toffoli a0 a1 a2 h02 h12 :: .x a2 ::
        .toffoli a0 a1 a2 h02 h12 :: (repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2])) := by
      cases acc with
      | nil => rfl
      | cons g rest =>
        have hns : sameQGate g (.h a2) = false := by cases g <;> rfl
        simp [cancelAdjTAux, hns]
    rw [hstep1]
    simp only [cancelAdjTAux, sameQGate, Bool.false_eq_true, ↓reduceIte]
    rw [cancelAdjTAux_repeatCommBlock a0 a1 a2 h02 h12 k
      (.toffoli a0 a1 a2 h02 h12 :: .x a2 :: .toffoli a0 a1 a2 h02 h12 :: .h a2 :: acc)
      (by intro g hg; cases hg; rfl)]
    simp [List.append_assoc]

private theorem elimHCNOTH_repeatCommBlock_x {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k : Nat,
      elimHCNOTH (repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
        repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2]
  | 0 => by simp [repeatCommBlock, elimHCNOTH]
  | k + 1 => by
    simp only [repeatCommBlock, List.cons_append, List.nil_append]
    cases k with
    | zero =>
      simp only [repeatCommBlock, List.nil_append]
      rw [elimHCNOTH]; dsimp only [matchHCNOTH]
      simp [elimHCNOTH]
    | succ k' =>
      simp only [repeatCommBlock, List.cons_append, List.nil_append]
      rw [elimHCNOTH]; dsimp only [matchHCNOTH]
      rw [elimHCNOTH]; dsimp only [matchHCNOTH]
      rw [elimHCNOTH]; dsimp only [matchHCNOTH]
      rw [elimHCNOTH]; dsimp only [matchHCNOTH]
      have ih := elimHCNOTH_repeatCommBlock_x a0 a1 a2 h02 h12 (k' + 1)
      simp only [repeatCommBlock, List.cons_append, List.nil_append] at ih
      rw [ih]

private theorem slideCancelHOut_repeatCommBlock_x {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k : Nat,
      slideCancelHOut a2 (repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
        repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2]
  | 0 => by simp [repeatCommBlock, slideCancelHOut]
  | k + 1 => by
    simp only [repeatCommBlock, List.cons_append, List.nil_append]
    rw [slideCancelHOut]
    have hsp : splitFirstTouching a2 (.toffoli a0 a1 a2 h02 h12 :: .x a2 ::
        .toffoli a0 a1 a2 h02 h12 :: (repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2])) =
        some ([], .toffoli a0 a1 a2 h02 h12,
          .x a2 :: .toffoli a0 a1 a2 h02 h12 :: (repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2])) := by
      simp [splitFirstTouching, touchesGate]
    rw [hsp]
    rw [slideCancelHOut, slideCancelHOut, slideCancelHOut]
    rw [slideCancelHOut_repeatCommBlock_x a0 a1 a2 h02 h12 k]

private theorem stripTrailing_repeatCommBlock_x {m : Nat} (a0 a1 a2 : Fin m)
    (_h02 : a0 ≠ a2) (_h12 : a1 ≠ a2) (gs : List (QGate m)) :
    stripTrailing a2 (gs ++ [.x a2]) = gs ++ [.x a2] := by
  unfold stripTrailing
  rw [List.reverse_append]
  simp [dropLeadingNe, QGate.target]

private theorem pruneBackwardConeAux_repeatCommBlock_x {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ (k : Nat) (live : Fin m → Bool),
      live a2 = true →
      let r := pruneBackwardConeAux (repeatCommBlock a0 a1 a2 h02 h12 (k + 1) ++ [.x a2]) live
      r.1 = repeatCommBlock a0 a1 a2 h02 h12 (k + 1) ++ [.x a2] ∧
      r.2 a0 = true ∧ r.2 a1 = true ∧ r.2 a2 = true
  | 0, live, hl2 => by
    simp only [repeatCommBlock, List.nil_append, List.cons_append]
    have hstep : pruneBackwardConeAux [QGate.h a2, QGate.toffoli a0 a1 a2 h02 h12,
        QGate.x a2, QGate.toffoli a0 a1 a2 h02 h12, QGate.x a2] live =
        ([QGate.h a2, QGate.toffoli a0 a1 a2 h02 h12, QGate.x a2, QGate.toffoli a0 a1 a2 h02 h12, QGate.x a2],
         addTouched (QGate.h a2) (addTouched (QGate.toffoli a0 a1 a2 h02 h12)
           (addTouched (QGate.x a2) (addTouched (QGate.toffoli a0 a1 a2 h02 h12)
             (addTouched (QGate.x a2) live))))) := by
      simp [pruneBackwardConeAux, gateTouchesLive, addTouched, gateTouches, hl2]
    rw [hstep]
    refine ⟨rfl, by simp [addTouched, gateTouches], by simp [addTouched, gateTouches], by simp [addTouched, gateTouches]⟩
  | k + 1, live, hl2 => by
    have ih := pruneBackwardConeAux_repeatCommBlock_x a0 a1 a2 h02 h12 k live hl2
    simp only [repeatCommBlock, List.cons_append, List.nil_append] at ih ⊢
    set tail := QGate.h a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: QGate.x a2 ::
        QGate.toffoli a0 a1 a2 h02 h12 :: (repeatCommBlock a0 a1 a2 h02 h12 k ++ [QGate.x a2])
    have hstep4 : pruneBackwardConeAux (QGate.toffoli a0 a1 a2 h02 h12 :: tail) live =
        (QGate.toffoli a0 a1 a2 h02 h12 :: tail, addTouched (QGate.toffoli a0 a1 a2 h02 h12) (pruneBackwardConeAux tail live).2) := by
      rw [pruneBackwardConeAux]; simp [gateTouchesLive, ih.1, ih.2.2.2]
    have hstep3 : pruneBackwardConeAux (QGate.x a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: tail) live =
        (QGate.x a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: tail,
         addTouched (QGate.x a2) (addTouched (QGate.toffoli a0 a1 a2 h02 h12) (pruneBackwardConeAux tail live).2)) := by
      rw [pruneBackwardConeAux, hstep4]; simp [gateTouchesLive, addTouched, gateTouches]
    have hstep2 : pruneBackwardConeAux (QGate.toffoli a0 a1 a2 h02 h12 :: QGate.x a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: tail) live =
        (QGate.toffoli a0 a1 a2 h02 h12 :: QGate.x a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: tail,
         addTouched (QGate.toffoli a0 a1 a2 h02 h12) (addTouched (QGate.x a2) (addTouched (QGate.toffoli a0 a1 a2 h02 h12) (pruneBackwardConeAux tail live).2))) := by
      rw [pruneBackwardConeAux, hstep3]; simp [gateTouchesLive, addTouched, gateTouches]
    have hstep1 : pruneBackwardConeAux (QGate.h a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: QGate.x a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: tail) live =
        (QGate.h a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: QGate.x a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: tail,
         addTouched (QGate.h a2) (addTouched (QGate.toffoli a0 a1 a2 h02 h12) (addTouched (QGate.x a2) (addTouched (QGate.toffoli a0 a1 a2 h02 h12) (pruneBackwardConeAux tail live).2)))) := by
      rw [pruneBackwardConeAux, hstep2]; simp [gateTouchesLive, addTouched, gateTouches]
    rw [hstep1]
    refine ⟨rfl, by simp [addTouched, gateTouches], by simp [addTouched, gateTouches], by simp [addTouched, gateTouches]⟩

theorem normalizeConeH_coneCommuteWitnessFamily_succ (k : Nat) :
    normalizeConeH (coneCommuteWitnessFamily (k + 1)) = coneCommuteWitnessFamily (k + 1) := by
  let a0 : Fin (k + 1 + 3) := ⟨0, by omega⟩
  let a1 : Fin (k + 1 + 3) := ⟨1, by omega⟩
  let a2 : Fin (k + 1 + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
  have h02 : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
  have h12 : a1 ≠ a2 := by simp [a1, a2, Fin.ext_iff]
  have h4k : 4 * (k + 1) = (4 * k + 3) + 1 := by omega
  show { ancillas := 3
         gates := (pruneBackwardConeAux (stripTrailing a2
           (slideCancelHOut a2 (elimHCNOTH (.h a0 :: .h a1 ::
             (repeatCommBlock a0 a1 a2 h02 h12 (4 * (k + 1)) ++ [.x a2])))))
           (fun q => decide (q = a2))).1
         output := a2 } = coneCommuteWitnessFamily (k + 1)
  have he : elimHCNOTH (.h a0 :: .h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * (k + 1)) ++ [.x a2])) =
      .h a0 :: .h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * (k + 1)) ++ [.x a2]) := by
    rw [h4k]
    change elimHCNOTH (.h a0 :: .h a1 :: .h a2 :: .toffoli a0 a1 a2 h02 h12 :: .x a2 ::
        .toffoli a0 a1 a2 h02 h12 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * k + 3) ++ [.x a2])) = _
    rw [elimHCNOTH]; simp only [matchHCNOTH]
    rw [elimHCNOTH]; simp only [matchHCNOTH]
    exact congrArg (QGate.h a0 :: QGate.h a1 :: ·)
      (elimHCNOTH_repeatCommBlock_x a0 a1 a2 h02 h12 ((4 * k + 3) + 1))
  have hsl : slideCancelHOut a2 (.h a0 :: .h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * (k + 1)) ++ [.x a2])) =
      .h a0 :: .h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * (k + 1)) ++ [.x a2]) := by
    rw [h4k]
    rw [slideCancelHOut]
    have hsp0 : splitFirstTouching a0 ((QGate.h a1) :: (QGate.h a2) :: (QGate.toffoli a0 a1 a2 h02 h12) :: (QGate.x a2) ::
        (QGate.toffoli a0 a1 a2 h02 h12) :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * k + 3) ++ [QGate.x a2])) =
        some ([QGate.h a1, QGate.h a2], QGate.toffoli a0 a1 a2 h02 h12,
          QGate.x a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * k + 3) ++ [QGate.x a2])) := by
      simp [splitFirstTouching, touchesGate, h01.symm, h02.symm]
    change (match splitFirstTouching a0 ((QGate.h a1) :: (QGate.h a2) :: (QGate.toffoli a0 a1 a2 h02 h12) :: (QGate.x a2) ::
        (QGate.toffoli a0 a1 a2 h02 h12) :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * k + 3) ++ [QGate.x a2])) with
      | some (pre, QGate.h _, suf) => slideCancelHOut a2 (pre ++ suf)
      | some _ => QGate.h a0 :: slideCancelHOut a2 (QGate.h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 ((4 * k + 3) + 1) ++ [QGate.x a2]))
      | none => if a0 = a2 then QGate.h a0 :: slideCancelHOut a2 (QGate.h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 ((4 * k + 3) + 1) ++ [QGate.x a2]))
                else slideCancelHOut a2 (QGate.h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 ((4 * k + 3) + 1) ++ [QGate.x a2]))) = _
    rw [hsp0]; dsimp only
    rw [slideCancelHOut]
    have hsp1 : splitFirstTouching a1 ((QGate.h a2) :: (QGate.toffoli a0 a1 a2 h02 h12) :: (QGate.x a2) ::
        (QGate.toffoli a0 a1 a2 h02 h12) :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * k + 3) ++ [QGate.x a2])) =
        some ([QGate.h a2], QGate.toffoli a0 a1 a2 h02 h12,
          QGate.x a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * k + 3) ++ [QGate.x a2])) := by
      simp [splitFirstTouching, touchesGate, h12.symm]
    change .h a0 :: (match splitFirstTouching a1 (.h a2 :: .toffoli a0 a1 a2 h02 h12 :: .x a2 ::
        .toffoli a0 a1 a2 h02 h12 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * k + 3) ++ [.x a2])) with
      | some (pre, .h _, suf) => slideCancelHOut a2 (pre ++ suf)
      | some _ => .h a1 :: slideCancelHOut a2 (repeatCommBlock a0 a1 a2 h02 h12 ((4 * k + 3) + 1) ++ [.x a2])
      | none => if a1 = a2 then .h a1 :: slideCancelHOut a2 (repeatCommBlock a0 a1 a2 h02 h12 ((4 * k + 3) + 1) ++ [.x a2])
                else slideCancelHOut a2 (repeatCommBlock a0 a1 a2 h02 h12 ((4 * k + 3) + 1) ++ [.x a2])) = _
    rw [hsp1, slideCancelHOut_repeatCommBlock_x a0 a1 a2 h02 h12 ((4 * k + 3) + 1)]
  have hst : stripTrailing a2 (.h a0 :: .h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * (k + 1)) ++ [.x a2])) =
      .h a0 :: .h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * (k + 1)) ++ [.x a2]) := by
    simpa [List.append_assoc] using
      stripTrailing_repeatCommBlock_x a0 a1 a2 h02 h12
        (.h a0 :: .h a1 :: repeatCommBlock a0 a1 a2 h02 h12 (4 * (k + 1)))
  rw [he, hsl, hst]
  have hpr := pruneBackwardConeAux_repeatCommBlock_x a0 a1 a2 h02 h12 (4 * k + 3)
    (fun q => decide (q = a2)) (by simp)
  have hstep1 : pruneBackwardConeAux (.h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 ((4 * k + 3) + 1) ++ [.x a2]))
      (fun q => decide (q = a2)) =
      (.h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 ((4 * k + 3) + 1) ++ [.x a2]),
       addTouched (.h a1) (pruneBackwardConeAux (repeatCommBlock a0 a1 a2 h02 h12 ((4 * k + 3) + 1) ++ [.x a2])
         (fun q => decide (q = a2))).2) := by
    simp only [pruneBackwardConeAux, gateTouchesLive, hpr.2.2.1, ↓reduceIte, hpr.1]
  have htouch0 : gateTouchesLive (.h a0)
      (addTouched (.h a1) (pruneBackwardConeAux (repeatCommBlock a0 a1 a2 h02 h12 ((4 * k + 3) + 1) ++ [.x a2])
        (fun q => decide (q = a2))).2) = true := by
    simp [gateTouchesLive, addTouched, hpr.2.1]
  have hstep0 : (pruneBackwardConeAux (.h a0 :: .h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 ((4 * k + 3) + 1) ++ [.x a2]))
      (fun q => decide (q = a2))).1 =
      .h a0 :: .h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 ((4 * k + 3) + 1) ++ [.x a2]) := by
    rw [pruneBackwardConeAux, hstep1]
    simp only [htouch0, ↓reduceIte]
  rw [h4k, hstep0]
  simp [coneCommuteWitnessFamily, a0, a1, a2, h4k]

theorem normalizeConeHT_coneCommuteWitnessFamily_succ (k : Nat) :
    normalizeConeHT (coneCommuteWitnessFamily (k + 1)) = coneCommuteWitnessFamily (k + 1) := by
  let a0 : Fin (k + 1 + 3) := ⟨0, by omega⟩
  let a1 : Fin (k + 1 + 3) := ⟨1, by omega⟩
  let a2 : Fin (k + 1 + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
  have h02 : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
  have h12 : a1 ≠ a2 := by simp [a1, a2, Fin.ext_iff]
  have hElim : elimZeroCtrl (initZeroMask (k + 1) (coneCommuteWitnessFamily (k + 1)).ancillas)
      (coneCommuteWitnessFamily (k + 1)).gates =
      (coneCommuteWitnessFamily (k + 1)).gates := by
    show elimZeroCtrl (initZeroMask (k + 1) 3)
        (.h a0 :: .h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * (k + 1)) ++ [.x a2])) =
        .h a0 :: .h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * (k + 1)) ++ [.x a2])
    simp only [elimZeroCtrl]
    have hza : clearMask (clearMask (initZeroMask (k + 1) 3) a0) a1 a0 = false := by
      simp [clearMask, h01]
    have hzb : clearMask (clearMask (initZeroMask (k + 1) 3) a0) a1 a1 = false := by
      simp [clearMask]
    rw [elimZeroCtrl_repeatCommBlock_dirty a0 a1 a2 h02 h12 (4 * (k + 1)) _ hza hzb]
  have hCancel : cancelAdjT (coneCommuteWitnessFamily (k + 1)).gates =
      (coneCommuteWitnessFamily (k + 1)).gates := by
    show cancelAdjTAux [] (.h a0 :: .h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * (k + 1)) ++ [.x a2])) = _
    simp only [cancelAdjTAux, sameQGate, Bool.false_eq_true, ↓reduceIte]
    rw [cancelAdjTAux_repeatCommBlock a0 a1 a2 h02 h12 (4 * (k + 1)) [.h a1, .h a0]
      (by intro g hg; cases hg; rfl)]
    rfl
  unfold normalizeConeHT reduceHT
  rw [hElim, hCancel]
  exact normalizeConeH_coneCommuteWitnessFamily_succ k

theorem normalizeConeBasisHT_coneCommuteWitnessFamily_succ (k : Nat) :
    normalizeConeBasisHT (coneCommuteWitnessFamily (k + 1)) = coneCommuteWitnessFamily (k + 1) := by
  let a0 : Fin (k + 1 + 3) := ⟨0, by omega⟩
  let a1 : Fin (k + 1 + 3) := ⟨1, by omega⟩
  let a2 : Fin (k + 1 + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
  have h12 : a1 ≠ a2 := by simp [a1, a2, Fin.ext_iff]
  have hCancel : cancelAdjT (coneCommuteWitnessFamily (k + 1)).gates =
      (coneCommuteWitnessFamily (k + 1)).gates := by
    show cancelAdjTAux [] (.h a0 :: .h a1 :: (repeatCommBlock a0 a1 a2 h02 h12 (4 * (k + 1)) ++ [.x a2])) = _
    simp only [cancelAdjTAux, sameQGate, Bool.false_eq_true, ↓reduceIte]
    rw [cancelAdjTAux_repeatCommBlock a0 a1 a2 h02 h12 (4 * (k + 1)) [.h a1, .h a0]
      (by intro g hg; cases hg; rfl)]
    rfl
  have hC : { propBasis (coneCommuteWitnessFamily (k + 1)) with
      gates := cancelAdjT (propBasis (coneCommuteWitnessFamily (k + 1))).gates } =
      coneCommuteWitnessFamily (k + 1) := by
    rw [propBasis_coneCommuteWitnessFamily (k + 1)]
    dsimp only; rw [hCancel]
  unfold normalizeConeBasisHT reduceBasisHT
  show pruneBackwardCone (reduceH { propBasis (coneCommuteWitnessFamily (k + 1)) with
      gates := cancelAdjT (propBasis (coneCommuteWitnessFamily (k + 1))).gates }) = _
  rw [hC]
  exact normalizeConeH_coneCommuteWitnessFamily_succ k

/-! ### Complete Toffoli Collapse under `cancelCommuting` & `normalizeConeCommute` -/

private theorem tryCancelComm_toffoli_zero {m : Nat} (g : QGate m) :
    ∀ (acc acc' : List (QGate m)),
      toffoliCount acc = 0 →
      tryCancelComm g acc = some acc' →
      toffoliCount acc' = 0
  | [], _, _, h => by simp [tryCancelComm] at h
  | g' :: rest, acc', h0, h => by
    have hparts : toffoliCount [g'] = 0 ∧ toffoliCount rest = 0 := by
      cases g' <;> simp [toffoliCount] at h0 ⊢ <;> omega
    simp only [tryCancelComm] at h
    split at h
    · cases h; exact hparts.2
    · split at h
      · cases hrec : tryCancelComm g rest with
        | none => simp [hrec] at h
        | some rest' =>
          simp only [hrec, Option.some.injEq] at h
          subst h
          have hih := tryCancelComm_toffoli_zero g rest rest' hparts.2 hrec
          cases g' <;> simp [toffoliCount] at hparts ⊢ <;> omega
      · cases h

private theorem toffoliCount_reverse_local {m : Nat} (gs : List (QGate m)) :
    toffoliCount gs.reverse = toffoliCount gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    rw [List.reverse_cons, toffoliCount_append_local, ih]
    cases g <;> simp [toffoliCount] <;> omega

private theorem tryCancelComm_h_none {m : Nat} (q : Fin m) :
    ∀ acc : List (QGate m), tryCancelComm (.h q) acc = none
  | [] => rfl
  | g' :: rest => by
    have hns : sameQGate g' (.h q) = false := by cases g' <;> rfl
    simp only [tryCancelComm, hns, Bool.false_eq_true, ↓reduceIte]
    split
    · rw [tryCancelComm_h_none q rest]
    · rfl

private theorem cancelCommutingAux_repeatCommBlock_toffoliZero {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ (k : Nat) (acc : List (QGate m)),
      toffoliCount acc = 0 →
      toffoliCount (cancelCommutingAux acc (repeatCommBlock a0 a1 a2 h02 h12 k ++ [.x a2])) = 0
  | 0, acc, h0 => by
    simp only [repeatCommBlock, List.nil_append, cancelCommutingAux]
    cases htry : tryCancelComm (.x a2) acc with
    | none =>
      simp only [toffoliCount_reverse_local, toffoliCount]
      exact h0
    | some acc' =>
      simp only [toffoliCount_reverse_local]
      exact tryCancelComm_toffoli_zero (.x a2) acc acc' h0 htry
  | k + 1, acc, h0 => by
    simp only [repeatCommBlock, List.cons_append, List.nil_append]
    -- Step 1: H a2
    rw [cancelCommutingAux, tryCancelComm_h_none a2 acc]
    -- Step 2: first Toffoli a0 a1 a2 (blocked by H a2)
    rw [cancelCommutingAux]
    have hnt1 : tryCancelComm (.toffoli a0 a1 a2 h02 h12) (.h a2 :: acc) = none := by
      simp [tryCancelComm, sameQGate, gatesCommute, gateTouches]
    rw [hnt1]
    -- Step 3: X a2 (commutes past Toffoli, blocked by H a2)
    rw [cancelCommutingAux]
    have hnt2 : tryCancelComm (.x a2) (.toffoli a0 a1 a2 h02 h12 :: .h a2 :: acc) = none := by
      simp [tryCancelComm, sameQGate, gatesCommute, gateTouches, Ne.symm h02, Ne.symm h12]
    rw [hnt2]
    -- Step 4: second Toffoli a0 a1 a2 (commutes past X a2, cancels with first Toffoli!)
    rw [cancelCommutingAux]
    have hhit : tryCancelComm (.toffoli a0 a1 a2 h02 h12)
        (.x a2 :: .toffoli a0 a1 a2 h02 h12 :: .h a2 :: acc) =
        some (.x a2 :: .h a2 :: acc) := by
      simp [tryCancelComm, sameQGate, gatesCommute, Ne.symm h02, Ne.symm h12]
    rw [hhit]
    exact cancelCommutingAux_repeatCommBlock_toffoliZero a0 a1 a2 h02 h12 k (.x a2 :: .h a2 :: acc)
      (by simp [toffoliCount, h0])

theorem cancelCommuting_coneCommuteWitnessFamily_toffoliZero (n : Nat) :
    toffoliCount (cancelCommuting (coneCommuteWitnessFamily n)).gates = 0 := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
  have h12 : a1 ≠ a2 := by simp [a1, a2, Fin.ext_iff]
  show toffoliCount (cancelCommutingAux [] (.h a0 :: .h a1 ::
    (repeatCommBlock a0 a1 a2 h02 h12 (4 * n) ++ [.x a2]))) = 0
  rw [cancelCommutingAux, tryCancelComm_h_none, cancelCommutingAux, tryCancelComm_h_none]
  exact cancelCommutingAux_repeatCommBlock_toffoliZero a0 a1 a2 h02 h12 (4 * n) [.h a1, .h a0]
    (by simp [toffoliCount])

private theorem toffoliCount_elimHCNOTH_zero_local {m : Nat} :
    ∀ (k : Nat) (gs : List (QGate m)), gs.length ≤ k →
      toffoliCount gs = 0 → toffoliCount (elimHCNOTH gs) = 0
  | 0, gs, hlen, _ => by cases gs with | nil => simp [elimHCNOTH, toffoliCount] | cons _ _ => simp at hlen
  | k + 1, gs, hlen, h0 => by
    match gs with
    | [] => simp [elimHCNOTH, toffoliCount]
    | [_] => simpa [elimHCNOTH] using h0
    | [_, _] => simpa [elimHCNOTH] using h0
    | [_, _, _] => simpa [elimHCNOTH] using h0
    | [_, _, _, _] => simpa [elimHCNOTH] using h0
    | g1 :: g2 :: g3 :: g4 :: g5 :: rest =>
      have hrest : toffoliCount rest = 0 := by
        cases g1 <;> cases g2 <;> cases g3 <;> cases g4 <;> cases g5 <;>
          simp [toffoliCount] at h0 <;> omega
      have htail : toffoliCount (g2 :: g3 :: g4 :: g5 :: rest) = 0 ∧ toffoliCount [g1] = 0 := by
        cases g1 <;> simp [toffoliCount] at h0 ⊢ <;> omega
      rw [elimHCNOTH]
      cases hm : matchHCNOTH g1 g2 g3 g4 g5 with
      | none =>
        have ih := toffoliCount_elimHCNOTH_zero_local k (g2 :: g3 :: g4 :: g5 :: rest) (by simp at hlen; omega) htail.1
        cases g1 <;> simp [toffoliCount] at htail ⊢ <;> omega
      | some g' =>
        have hg' : toffoliCount [g'] = 0 := by
          unfold matchHCNOTH at hm
          split at hm
          · split at hm
            · cases hm; rfl
            · cases hm
          · cases hm
        have ih := toffoliCount_elimHCNOTH_zero_local k rest (by simp at hlen; omega) hrest
        cases g' <;> simp [toffoliCount] at hg' ⊢ <;> omega

private theorem toffoliCount_slideCancelHOut_zero_local {m : Nat} (out : Fin m) :
    ∀ (k : Nat) (gs : List (QGate m)), gs.length ≤ k → toffoliCount gs = 0 →
      toffoliCount (slideCancelHOut out gs) = 0
  | 0, gs, hlen, _ => by cases gs with | nil => simp [slideCancelHOut, toffoliCount] | cons _ _ => simp at hlen
  | k + 1, [], _, _ => by simp [slideCancelHOut, toffoliCount]
  | k + 1, g :: rest, hlen, h0 => by
    have hparts : toffoliCount [g] = 0 ∧ toffoliCount rest = 0 := by
      cases g <;> simp [toffoliCount] at h0 ⊢ <;> omega
    cases g with
    | x t =>
      rw [slideCancelHOut]; simp only [toffoliCount]
      exact toffoliCount_slideCancelHOut_zero_local out k rest (by simp at hlen; omega) hparts.2
    | cnot c t h =>
      rw [slideCancelHOut]; simp only [toffoliCount]
      exact toffoliCount_slideCancelHOut_zero_local out k rest (by simp at hlen; omega) hparts.2
    | toffoli _ _ _ _ _ => simp [toffoliCount] at hparts
    | h q =>
      rw [slideCancelHOut]
      cases hsp : splitFirstTouching q rest with
      | none =>
        dsimp only
        split
        · simp only [toffoliCount]
          exact toffoliCount_slideCancelHOut_zero_local out k rest (by simp at hlen; omega) hparts.2
        · exact toffoliCount_slideCancelHOut_zero_local out k rest (by simp at hlen; omega) hparts.2
      | some triple =>
        rcases triple with ⟨pre, g', suf⟩
        have heq := (splitFirstTouching_some q rest pre g' suf hsp).1
        cases g' with
        | h q' =>
          have h0ps : toffoliCount (pre ++ suf) = 0 := by
            rw [heq, toffoliCount_append_local] at hparts
            have : toffoliCount (QGate.h q' :: suf) = toffoliCount suf := rfl
            rw [toffoliCount_append_local]; omega
          have hlenps : (pre ++ suf).length ≤ k := by
            have := congrArg List.length heq; simp at hlen this ⊢; omega
          exact toffoliCount_slideCancelHOut_zero_local out k (pre ++ suf) hlenps h0ps
        | x _ | cnot _ _ _ | toffoli _ _ _ _ _ =>
          simp only [toffoliCount]
          exact toffoliCount_slideCancelHOut_zero_local out k rest (by simp at hlen; omega) hparts.2

private theorem toffoliCount_dropLeadingNe_zero_local {m : Nat} (out : Fin m) :
    ∀ (gs : List (QGate m)), toffoliCount gs = 0 → toffoliCount (dropLeadingNe out gs) = 0
  | [], _ => rfl
  | g :: rest, h0 => by
    simp only [dropLeadingNe]
    split
    · exact h0
    · have hrest : toffoliCount rest = 0 := by cases g <;> simp [toffoliCount] at h0 <;> omega
      exact toffoliCount_dropLeadingNe_zero_local out rest hrest

private theorem toffoliCount_pruneBackwardConeAux_zero_local {m : Nat} :
    ∀ (gs : List (QGate m)) (live : Fin m → Bool),
      toffoliCount gs = 0 → toffoliCount (pruneBackwardConeAux gs live).1 = 0
  | [], _, _ => rfl
  | g :: rest, live, h0 => by
    have hparts : toffoliCount [g] = 0 ∧ toffoliCount rest = 0 := by
      cases g <;> simp [toffoliCount] at h0 ⊢ <;> omega
    have ih := toffoliCount_pruneBackwardConeAux_zero_local rest live hparts.2
    simp only [pruneBackwardConeAux]
    split
    · cases g <;> simp [toffoliCount] at hparts ⊢ <;> omega
    · exact ih

private theorem toffoliCount_splitAtFirstH_snd_le_local {m : Nat} :
    ∀ gs : List (QGate m), toffoliCount (splitAtFirstH gs).2 ≤ toffoliCount gs
  | [] => by simp [splitAtFirstH, toffoliCount]
  | g :: rest => by
    cases g with
    | h q => simp [splitAtFirstH, toffoliCount]
    | x t =>
      simp only [splitAtFirstH, toffoliCount]
      exact toffoliCount_splitAtFirstH_snd_le_local rest
    | cnot c t h =>
      simp only [splitAtFirstH, toffoliCount]
      exact toffoliCount_splitAtFirstH_snd_le_local rest
    | toffoli a b t ha hb =>
      simp only [splitAtFirstH, toffoliCount]
      have := toffoliCount_splitAtFirstH_snd_le_local rest; omega

theorem normalizeConeCommute_coneCommuteWitnessFamily_postHToffoli (n : Nat) :
    postHToffoliCount (normalizeConeCommute (coneCommuteWitnessFamily n)) = 0 := by
  have hc0 : toffoliCount (cancelCommuting (propBasis (coneCommuteWitnessFamily n))).gates = 0 := by
    rw [propBasis_coneCommuteWitnessFamily n]
    exact cancelCommuting_coneCommuteWitnessFamily_toffoliZero n
  have hred0 : toffoliCount (reduceCommuteBasisHT (coneCommuteWitnessFamily n)).gates = 0 := by
    unfold reduceCommuteBasisHT reduceH reduceHGates
    dsimp only
    have h1 := toffoliCount_elimHCNOTH_zero_local _ _ (Nat.le_refl _) hc0
    have h2 := toffoliCount_slideCancelHOut_zero_local (coneCommuteWitnessFamily n).output _ _ (Nat.le_refl _) h1
    unfold stripTrailing
    rw [toffoliCount_reverse_local]
    exact toffoliCount_dropLeadingNe_zero_local _ _ (by rw [toffoliCount_reverse_local]; exact h2)
  have hpr0 : toffoliCount (normalizeConeCommute (coneCommuteWitnessFamily n)).gates = 0 :=
    toffoliCount_pruneBackwardConeAux_zero_local _ _ hred0
  have hle := toffoliCount_splitAtFirstH_snd_le_local (normalizeConeCommute (coneCommuteWitnessFamily n)).gates
  unfold postHToffoliCount
  omega

/-! ### Exact Semantics, Poly Bounds & P-Uniformity of `coneCommuteWitnessFamily` -/

private theorem bits_get_set_eq_local {m : Nat} (bs : Bits m) (i : Fin m) (b : Bool) :
    (bs.set i b).get i = b := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih j

private theorem evalQGates_commBlock_eq_hx {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (st : QState m) :
    evalQGates [.h a2, .toffoli a0 a1 a2 h02 h12, .x a2, .toffoli a0 a1 a2 h02 h12] st =
      evalQGates [.h a2, .x a2] st := by
  simp only [evalQGates, List.foldl_cons, List.foldl_nil]
  have hcomm : gatesCommute (.toffoli a0 a1 a2 h02 h12) (.x a2) = true := by
    simp [gatesCommute, Ne.symm h02, Ne.symm h12]
  rw [applyQGate_commute (.toffoli a0 a1 a2 h02 h12) (.x a2) hcomm]
  rw [applyQGate_selfInv (.toffoli a0 a1 a2 h02 h12) (.toffoli a0 a1 a2 h02 h12)
    (by simp [sameQGate])]

private theorem evalQGates_hx4_local {m : Nat} (t : Fin m) (st : QState m) :
    evalQGates [.h t, .x t, .h t, .x t, .h t, .x t, .h t, .x t] st =
      ⟨fun bs => (-4) * st.amp bs, st.hadamards + 4⟩ := by
  cases st with
  | mk amp had =>
    simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]
    congr 1
    funext bs
    have hft : (bs.flip t).get t = !bs.get t := by simp [LHC.Bits.get_flip]
    have hsf0 : (bs.flip t).set t false = bs.set t false :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [bits_get_set_eq_local]
        · simp [Bits.get_set_ne _ (fun e => h e.symm), LHC.Bits.get_flip, h])
    have hsf1 : (bs.flip t).set t true = bs.set t true :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [bits_get_set_eq_local]
        · simp [Bits.get_set_ne _ (fun e => h e.symm), LHC.Bits.get_flip, h])
    have hs0f : (bs.set t false).flip t = bs.set t true :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [LHC.Bits.get_flip, bits_get_set_eq_local]
        · simp [LHC.Bits.get_flip, Bits.get_set_ne _ (fun e => h e.symm), h])
    have hs1f : (bs.set t true).flip t = bs.set t false :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [LHC.Bits.get_flip, bits_get_set_eq_local]
        · simp [LHC.Bits.get_flip, Bits.get_set_ne _ (fun e => h e.symm), h])
    have hs00 : (bs.set t false).set t false = bs.set t false :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [bits_get_set_eq_local]
        · simp [Bits.get_set_ne _ (fun e => h e.symm)])
    have hs01 : (bs.set t false).set t true = bs.set t true :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [bits_get_set_eq_local]
        · simp [Bits.get_set_ne _ (fun e => h e.symm)])
    have hs10 : (bs.set t true).set t false = bs.set t false :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [bits_get_set_eq_local]
        · simp [Bits.get_set_ne _ (fun e => h e.symm)])
    have hs11 : (bs.set t true).set t true = bs.set t true :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [bits_get_set_eq_local]
        · simp [Bits.get_set_ne _ (fun e => h e.symm)])
    have hset_self : ∀ b : Bool, bs.get t = b → bs.set t b = bs := fun b hb =>
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [bits_get_set_eq_local, hb]
        · simp [Bits.get_set_ne _ (fun e => h e.symm)])
    cases hbt : bs.get t
    · have hbs := hset_self false hbt
      simp [hft, hbt, hsf0, hsf1, hs1f, hbs]; omega
    · have hbs := hset_self true hbt
      simp [hft, hbt, hsf0, hsf1, hs0f, hbs]; omega

private theorem evalQGates_repeatCommBlock_4k {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ (k : Nat) (st : QState m),
      evalQGates (repeatCommBlock a0 a1 a2 h02 h12 (4 * k)) st =
        ⟨fun bs => (-4 : Int) ^ k * st.amp bs, st.hadamards + 4 * k⟩
  | 0, st => by cases st; simp [repeatCommBlock, evalQGates]
  | k + 1, st => by
    have h4 : 4 * (k + 1) = (((4 * k + 1) + 1) + 1) + 1 := by omega
    rw [h4]
    let blk := [QGate.h a2, QGate.toffoli a0 a1 a2 h02 h12, QGate.x a2, QGate.toffoli a0 a1 a2 h02 h12]
    have hsplit : repeatCommBlock a0 a1 a2 h02 h12 ((((4 * k + 1) + 1) + 1) + 1) =
        blk ++ (blk ++ (blk ++ (blk ++ repeatCommBlock a0 a1 a2 h02 h12 (4 * k)))) := by
      simp [repeatCommBlock, blk]
    rw [hsplit, evalQGates_append, evalQGates_append, evalQGates_append, evalQGates_append]
    rw [evalQGates_commBlock_eq_hx, evalQGates_commBlock_eq_hx,
        evalQGates_commBlock_eq_hx, evalQGates_commBlock_eq_hx]
    have h4hx : evalQGates [.h a2, .x a2] (evalQGates [.h a2, .x a2]
        (evalQGates [.h a2, .x a2] (evalQGates [.h a2, .x a2] st))) =
        evalQGates [.h a2, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2, .x a2] st := rfl
    rw [h4hx, evalQGates_hx4_local a2 st, evalQGates_repeatCommBlock_4k a0 a1 a2 h02 h12 k]
    cases st with
    | mk amp had =>
      simp only [QState.mk.injEq]
      refine ⟨?_, by omega⟩
      funext bs; rw [Int.pow_succ, Int.mul_assoc]

private theorem sumOver_scale_local {m : Nat} (c : Nat) (f : Bits m → Nat) :
    sumOver m (fun bs => c * f bs) = c * sumOver m f := by
  induction m with
  | zero => simp [sumOver]
  | succ m ih =>
    simp only [sumOver, ih, Nat.mul_add]

private theorem sumOver_indicator_local {m : Nat} (s : Bits m) (P : Bits m → Bool) :
    sumOver m (fun bs => if P bs then (if bs = s then 1 else 0) else 0) = if P s then 1 else 0 := by
  induction m with
  | zero => cases s; simp [sumOver]
  | succ m ih =>
    cases s with
    | cons b bs =>
      simp only [sumOver]
      cases b
      · have h1 := ih bs (fun u => P (.cons false u))
        have h2 : sumOver m (fun u => if P (.cons true u) then (if Bits.cons true u = Bits.cons false bs then 1 else 0) else 0) = 0 := by
          have h0 : ∀ u : Bits m, (if P (.cons true u) then (if Bits.cons true u = Bits.cons false bs then 1 else 0) else 0) = 0 := by
            intro u; split <;> simp
          rw [sumOver_congr h0]; exact sumOver_zero
        have h1' : sumOver m (fun u => if P (.cons false u) then (if Bits.cons false u = Bits.cons false bs then 1 else 0) else 0) =
            if P (.cons false bs) then 1 else 0 := by
          have heq : ∀ u : Bits m, (if P (.cons false u) then (if Bits.cons false u = Bits.cons false bs then 1 else 0) else 0) =
              (if P (.cons false u) then (if u = bs then 1 else 0) else 0) := by
            intro u; simp
          rw [sumOver_congr heq]; exact h1
        rw [h1', h2, Nat.add_zero]
      · have h2 := ih bs (fun u => P (.cons true u))
        have h1 : sumOver m (fun u => if P (.cons false u) then (if Bits.cons false u = Bits.cons true bs then 1 else 0) else 0) = 0 := by
          have h0 : ∀ u : Bits m, (if P (.cons false u) then (if Bits.cons false u = Bits.cons true bs then 1 else 0) else 0) = 0 := by
            intro u; split <;> simp
          rw [sumOver_congr h0]; exact sumOver_zero
        have h2' : sumOver m (fun u => if P (.cons true u) then (if Bits.cons true u = Bits.cons true bs then 1 else 0) else 0) =
            if P (.cons true bs) then 1 else 0 := by
          have heq : ∀ u : Bits m, (if P (.cons true u) then (if Bits.cons true u = Bits.cons true bs then 1 else 0) else 0) =
              (if P (.cons true u) then (if u = bs then 1 else 0) else 0) := by
            intro u; simp
          rw [sumOver_congr heq]; exact h2
        rw [h1, h2', Nat.zero_add]

private theorem int_pow_neg4_natAbs_sq_local : ∀ k : Nat, ((-4 : Int) ^ k).natAbs ^ 2 = 2 ^ (4 * k)
  | 0 => rfl
  | k + 1 => by
    rw [Int.pow_succ, Int.natAbs_mul]
    have h4 : (-4 : Int).natAbs = 4 := rfl
    rw [h4, Nat.mul_pow, int_pow_neg4_natAbs_sq_local k]
    rw [show 4 * (k + 1) = 4 * k + 4 by omega, Nat.pow_add]

theorem coneCommuteWitnessFamily_decides :
    DecidesQuantum coneCommuteWitnessFamily coneCommuteWitnessLang := by
  intro x
  let n := x.length
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
  have h12 : a1 ≠ a2 := by simp [a1, a2, Fin.ext_iff]
  constructor
  · intro _
    change accepts (runQuantum (coneCommuteWitnessFamily n) (Bits.ofList x)) a2
    let stInit := basisState ((Bits.ofList x).padZeros 3)
    have heval : runQuantum (coneCommuteWitnessFamily n) (Bits.ofList x) =
        applyQGate (.x a2) (evalQGates (repeatCommBlock a0 a1 a2 h02 h12 (4 * n))
          (applyQGate (.h a1) (applyQGate (.h a0) stInit))) := by
      show evalQGates (([QGate.h a0, QGate.h a1] ++
        repeatCommBlock a0 a1 a2 h02 h12 (4 * n)) ++ [QGate.x a2]) stInit = _
      rw [evalQGates_append, evalQGates_append]
      rfl
    rw [heval, evalQGates_repeatCommBlock_4k a0 a1 a2 h02 h12 n]
    let stH := applyQGate (.h a1) (applyQGate (.h a0) stInit)
    have hXscale : applyQGate (.x a2) ⟨fun bs => (-4 : Int) ^ n * stH.amp bs, stH.hadamards + 4 * n⟩ =
        ⟨fun bs => (-4 : Int) ^ n * (applyQGate (.x a2) stH).amp bs, stH.hadamards + 4 * n⟩ := rfl
    rw [hXscale]
    have hHad : stH.hadamards = 2 := rfl
    have hcomm1 : applyQGate (.x a2) stH =
        applyQGate (.h a1) (applyQGate (.h a0) (applyQGate (.x a2) stInit)) := by
      dsimp [stH]
      rw [applyQGate_commute (.h a1) (.x a2) (by simp [gatesCommute, gateTouches, h12])]
      rw [applyQGate_commute (.h a0) (.x a2) (by simp [gatesCommute, gateTouches, h02])]
    have hwX : acceptWeight (applyQGate (.x a2) stInit) a2 = 1 := by
      let s1 : Bits (n + 3) := ((Bits.ofList x).padZeros 3).flip a2
      have hstX : applyQGate (.x a2) stInit = basisState s1 := by
        simp only [stInit, s1, applyQGate, basisState]
        congr 1; funext bs
        by_cases h : bs = ((Bits.ofList x).padZeros 3).flip a2
        · subst h; simp [Bits.flip_flip]
        · have hne : bs.flip a2 ≠ (Bits.ofList x).padZeros 3 := by
            intro heq; apply h
            have := congrArg (fun u => u.flip a2) heq
            simpa [Bits.flip_flip] using this
          simp [h, hne]
      rw [hstX]
      unfold acceptWeight
      have hs1get : s1.get a2 = true := by
        have hp : ((Bits.ofList x).padZeros 3).get a2 = false := by
          rw [LHC.Bits.get_padZeros (Bits.ofList x) 3 2 (by omega)]; simp
        simp [s1, LHC.Bits.get_flip, hp]
      have hterm : ∀ bs : Bits (n + 3),
          (if bs.get a2 then ((basisState s1).amp bs).natAbs ^ 2 else 0) =
          (if bs.get a2 then (if bs = s1 then 1 else 0) else 0) := by
        intro bs; by_cases h : bs = s1 <;> cases bs.get a2 <;> simp [basisState, h]
      rw [sumOver_congr hterm, sumOver_indicator_local s1 (fun bs => bs.get a2)]
      simp [hs1get]
    have hwH0 : acceptWeight (applyQGate (.h a0) (applyQGate (.x a2) stInit)) a2 = 2 := by
      have := acceptWeight_applyQGate_ne_target (QGate.h a0) a2 h02 (applyQGate (.x a2) stInit)
      dsimp only at this; rw [this, hwX]
    have hwH1 : acceptWeight (applyQGate (.x a2) stH) a2 = 4 := by
      rw [hcomm1]
      have := acceptWeight_applyQGate_ne_target (QGate.h a1) a2 h12 (applyQGate (.h a0) (applyQGate (.x a2) stInit))
      dsimp only at this; rw [this, hwH0]
    unfold accepts acceptWeight
    dsimp only
    have hterm : ∀ bs : Bits (n + 3),
        (if bs.get a2 then ((-4 : Int) ^ n * (applyQGate (.x a2) stH).amp bs).natAbs ^ 2 else 0) =
        (((-4 : Int) ^ n).natAbs ^ 2) *
          (if bs.get a2 then ((applyQGate (.x a2) stH).amp bs).natAbs ^ 2 else 0) := by
      intro bs
      cases bs.get a2
      · simp
      · simp [Int.natAbs_mul, Nat.mul_pow]
    change 3 * (sumOver (n + 3) fun bs =>
      if bs.get a2 = true then ((-4 : Int) ^ n * (applyQGate (.x a2) stH).amp bs).natAbs ^ 2 else 0) ≥
      2 * 2 ^ (stH.hadamards + 4 * n)
    rw [sumOver_congr hterm, sumOver_scale_local]
    have hgoal : acceptWeight (applyQGate (.x a2) stH) a2 = 4 := hwH1
    have hsq := int_pow_neg4_natAbs_sq_local n
    dsimp only [acceptWeight] at hgoal
    rw [hgoal, hHad, hsq, Nat.pow_add]
    omega
  · intro h; exact False.elim (h trivial)

theorem coneCommuteWitnessFamily_anc_poly :
    PolyBounded (fun n => (coneCommuteWitnessFamily n).ancillas) :=
  PolyBounded.const 3

theorem coneCommuteWitnessFamily_gates_poly :
    PolyBounded (fun n => (coneCommuteWitnessFamily n).gates.length) := by
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  refine PolyBounded.mono (fun n => ?_) (PolyBounded.add (PolyBounded.scale 16 hn) (PolyBounded.const 3))
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
  have h12 : a1 ≠ a2 := by simp [a1, a2, Fin.ext_iff]
  obtain ⟨hl, _, _⟩ := repeatCommBlock_counts a0 a1 a2 h02 h12 (4 * n)
  simp only [coneCommuteWitnessFamily, List.length_append, List.length_cons, List.length_nil]
  change 2 + (repeatCommBlock a0 a1 a2 h02 h12 (4 * n)).length + 1 ≤ 16 * n + 3
  rw [hl]; omega

/-- Direct polynomial-time RM emitter for `coneCommuteWitnessFamily`. -/
def coneCommuteWitnessEmitter : Stmt NR :=
  let emitConst (v : Nat) : Stmt NR :=
    .seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))
  let emitH (w : Nat) : Stmt NR :=
    .seq (.emit .gH) (.seq (emitConst w) (.emit .sep))
  let emitX (w : Nat) : Stmt NR :=
    .seq (.emit .gX) (.seq (emitConst w) (.emit .sep))
  let emitT012 : Stmt NR :=
    .seq (.emit .gToffoli)
      (.seq (emitConst 0)
        (.seq (.emit .sep)
          (.seq (emitConst 1)
            (.seq (.emit .sep)
              (.seq (emitConst 2) (.emit .sep))))))
  let emitBlock : Stmt NR :=
    .seq (emitH 2) (.seq emitT012 (.seq (emitX 2) emitT012))
  let emit4Blocks : Stmt NR :=
    .seq emitBlock (.seq emitBlock (.seq emitBlock emitBlock))
  .seq (emitConst 3)
    (.seq (.emit .sep)
      (.seq (emitConst 2)
        (.seq (.emit .sep)
          (.seq (emitH 0)
            (.seq (emitH 1)
              (.seq (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) emit4Blocks)) (emitX 2)))))))

theorem coneCommuteWitnessFamily_pUniform : PUniformQuantum coneCommuteWitnessFamily := by
  let emitConst (v : Nat) : Stmt NR :=
    .seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))
  let emitH (w : Nat) : Stmt NR :=
    .seq (.emit .gH) (.seq (emitConst w) (.emit .sep))
  let emitX (w : Nat) : Stmt NR :=
    .seq (.emit .gX) (.seq (emitConst w) (.emit .sep))
  let emitT012 : Stmt NR :=
    .seq (.emit .gToffoli)
      (.seq (emitConst 0)
        (.seq (.emit .sep)
          (.seq (emitConst 1)
            (.seq (.emit .sep)
              (.seq (emitConst 2) (.emit .sep))))))
  let emitBlock : Stmt NR :=
    .seq (emitH 2) (.seq emitT012 (.seq (emitX 2) emitT012))
  let emit4Blocks : Stmt NR :=
    .seq emitBlock (.seq emitBlock (.seq emitBlock emitBlock))
  have hEmitConst : ∀ (v : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 → v ≤ 10 →
      Runs (k := NR) [] (emitConst v) ρ p ρ p (cb 10 300 2) (encodeNat v) := by
    intro v ρ p hc htmp hv
    have r1 := setE_spec (w := []) 10 rCTmp (by decide) (.const v)
      ⟨fun r hr => by simp [Ex.regs] at hr, by simp [Ex.need]⟩
      ρ p hc (by simp [Ex.AllLe, hv]) (by omega)
    let ρ1 := setR ρ rCTmp v
    have hc1 : Clean ρ1 := hc.setR rCTmp (by decide) v
    have r2 := emitN_spec (w := []) 10 rCTmp (by decide) (by decide) ρ1 p
      (hc1 rEy (by decide)) (hc1 rEq (by decide)) (hc1 rEb (by decide)) (hc1 rEt (by decide))
      (by simp [ρ1, hv])
    have r3 := clear_spec (w := []) rCTmp ρ1 p
    have hclr : setR ρ1 rCTmp 0 = ρ := by
      simp only [ρ1, setR_setR]; exact setR_of_eq ρ rCTmp 0 htmp
    rw [hclr] at r3
    have hall := r1.seq (r2.seq r3)
    have hOut : [] ++ (encodeNat (ρ1 rCTmp) ++ []) = encodeNat v := by simp [ρ1]
    rw [hOut] at hall
    exact hall.mono (by simp [Ex.cc, Ex.dd, cb, ρ1]; omega)
  have hEmitH : ∀ (n w : Nat) (hw : w < n + 3) (hw10 : w ≤ 10) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] (emitH w) ρ p ρ p (cb 10 400 2)
        (encodeQuantumGate (.h ⟨w, hw⟩ : QGate (n + 3))) := by
    intro n w hw hw10 ρ p hc htmp
    have r1 : Runs (k := NR) [] (.emit .gH) ρ p ρ p 1 [.gH] := Runs.emit .gH ρ p
    have r2 := hEmitConst w ρ p hc htmp hw10
    have r3 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have hall := r1.seq (r2.seq r3)
    have hout : [.gH] ++ (encodeNat w ++ [.sep]) =
        encodeQuantumGate (.h ⟨w, hw⟩ : QGate (n + 3)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall
    exact hall.mono (by unfold cb; decide)
  have hEmitX : ∀ (n w : Nat) (hw : w < n + 3) (hw10 : w ≤ 10) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] (emitX w) ρ p ρ p (cb 10 400 2)
        (encodeQuantumGate (.x ⟨w, hw⟩ : QGate (n + 3))) := by
    intro n w hw hw10 ρ p hc htmp
    have r1 : Runs (k := NR) [] (.emit .gX) ρ p ρ p 1 [.gX] := Runs.emit .gX ρ p
    have r2 := hEmitConst w ρ p hc htmp hw10
    have r3 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have hall := r1.seq (r2.seq r3)
    have hout : [.gX] ++ (encodeNat w ++ [.sep]) =
        encodeQuantumGate (.x ⟨w, hw⟩ : QGate (n + 3)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall
    exact hall.mono (by unfold cb; decide)
  have hEmitT : ∀ (n : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] emitT012 ρ p ρ p (cb 10 1000 2)
        (encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 3))) := by
    intro n ρ p hc htmp
    have r1 : Runs (k := NR) [] (.emit .gToffoli) ρ p ρ p 1 [.gToffoli] := Runs.emit .gToffoli ρ p
    have r2 := hEmitConst 0 ρ p hc htmp (by omega)
    have r3 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have r4 := hEmitConst 1 ρ p hc htmp (by omega)
    have r5 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have r6 := hEmitConst 2 ρ p hc htmp (by omega)
    have r7 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have hall := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))
    have hout : [.gToffoli] ++ (encodeNat 0 ++ ([.sep] ++ (encodeNat 1 ++ ([.sep] ++ (encodeNat 2 ++ [.sep]))))) =
        encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 3)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall
    exact hall.mono (by unfold cb; decide)
  have hEmitBlk : ∀ (n : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] emitBlock ρ p ρ p (cb 10 3000 2)
        (encodeQuantumGates ([.h ⟨2, by omega⟩,
          .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          .x ⟨2, by omega⟩,
          .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])] : List (QGate (n + 3)))) := by
    intro n ρ p hc htmp
    have r1 := hEmitH n 2 (by omega) (by omega) ρ p hc htmp
    have r2 := hEmitT n ρ p hc htmp
    have r3 := hEmitX n 2 (by omega) (by omega) ρ p hc htmp
    have r4 := hEmitT n ρ p hc htmp
    have hall := r1.seq (r2.seq (r3.seq r4))
    have hout : encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
        (encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 3)) ++
        (encodeQuantumGate (.x ⟨2, by omega⟩ : QGate (n + 3)) ++
         encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 3)))) =
        encodeQuantumGates ([.h ⟨2, by omega⟩,
          .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          .x ⟨2, by omega⟩,
          .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])] : List (QGate (n + 3))) := by
      simp [encodeQuantumGates]
    rw [hout] at hall
    exact hall.mono (by unfold cb; decide)
  have hLoop : ∀ (n k : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 → ρ (0 : Rg) = k →
      Runs (k := NR) [] (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) emit4Blocks)) ρ p (setR ρ (0 : Rg) 0) p
        (k * (cb 10 12500 2 + 10) + 2)
        (encodeQuantumGates (repeatCommBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (4 * k) : List (QGate (n + 3)))) := by
    intro n k
    induction k with
    | zero =>
      intro ρ p _ _ h0
      rw [setR_of_eq ρ (0 : Rg) 0 h0]
      exact ⟨2, by omega, .whileZ h0⟩
    | succ k ih =>
      intro ρ p hc htmp h0
      have hnz : ρ (0 : Rg) ≠ 0 := by omega
      have rDec : Runs (k := NR) [] (.dec (0 : Rg)) ρ p (setR ρ (0 : Rg) k) p 2 [] := by
        have := Runs.dec (w := []) (0 : Rg) ρ p
        simpa [h0] using this
      let ρd := setR ρ (0 : Rg) k
      have hcd : Clean ρd := hc.setR (0 : Rg) (by decide) k
      have htmpd : ρd rCTmp = 0 := by dsimp [ρd]; simp [setR_eq_ite]; exact htmp
      have rB1 := hEmitBlk n ρd p hcd htmpd
      have rB2 := hEmitBlk n ρd p hcd htmpd
      have rB3 := hEmitBlk n ρd p hcd htmpd
      have rB4 := hEmitBlk n ρd p hcd htmpd
      have rBody := (rDec.seq (rB1.seq (rB2.seq (rB3.seq rB4)))).mono (C' := cb 10 12500 2) (by unfold cb; decide)
      have rRest := ih ρd p hcd htmpd (by simp [ρd])
      simp only [ρd, setR_setR] at rRest
      obtain ⟨c1, hc1, he1⟩ := rBody
      obtain ⟨c2, hc2, he2⟩ := rRest
      refine ⟨c1 + c2 + 4, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · have hcomb := Exec.whileS hnz he1 he2
        simp only [List.nil_append] at hcomb
        have h4k : 4 * (k + 1) = (((4 * k + 1) + 1) + 1) + 1 := by omega
        have hout :
            (encodeQuantumGates ([.h ⟨2, by omega⟩,
              .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
              .x ⟨2, by omega⟩,
              .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])] : List (QGate (n + 3))) ++
            (encodeQuantumGates ([.h ⟨2, by omega⟩,
              .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
              .x ⟨2, by omega⟩,
              .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])] : List (QGate (n + 3))) ++
            (encodeQuantumGates ([.h ⟨2, by omega⟩,
              .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
              .x ⟨2, by omega⟩,
              .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])] : List (QGate (n + 3))) ++
            encodeQuantumGates ([.h ⟨2, by omega⟩,
              .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
              .x ⟨2, by omega⟩,
              .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])] : List (QGate (n + 3)))))) ++
            encodeQuantumGates (repeatCommBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (4 * k) : List (QGate (n + 3))) =
            encodeQuantumGates (repeatCommBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (4 * (k + 1)) : List (QGate (n + 3))) := by
          rw [h4k]; simp [repeatCommBlock, encodeQuantumGates, List.append_assoc]
        rw [hout] at hcomb; exact hcomb
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hcost : PolyBounded (fun n => n * (cb 10 12500 2 + 10) + cb 10 3000 2) :=
    PolyBounded.add
      (PolyBounded.mul hn (PolyBounded.const (cb 10 12500 2 + 10)))
      (PolyBounded.const (cb 10 3000 2))
  unfold PUniformQuantum
  refine polyTime_compose polyTimeComputable_nil coneCommuteWitnessEmitter
    (fun n => encodeQuantumCircuit (coneCommuteWitnessFamily n))
    (fun n => n * (cb 10 12500 2 + 10) + cb 10 3000 2) hcost ?_
  intro n
  have hc0 : Clean (regs0 NR n) := regs0_clean n
  have htmp0 : regs0 NR n rCTmp = 0 := regs0_ne_zero n rCTmp (by decide)
  have r1 := hEmitConst 3 (regs0 NR n) 0 hc0 htmp0 (by omega)
  have r2 : Runs (k := NR) [] (.emit .sep) (regs0 NR n) 0 (regs0 NR n) 0 1 [.sep] := Runs.emit .sep _ 0
  have r3 := hEmitConst 2 (regs0 NR n) 0 hc0 htmp0 (by omega)
  have r4 : Runs (k := NR) [] (.emit .sep) (regs0 NR n) 0 (regs0 NR n) 0 1 [.sep] := Runs.emit .sep _ 0
  have rH0 := hEmitH n 0 (by omega) (by omega) (regs0 NR n) 0 hc0 htmp0
  have rH1 := hEmitH n 1 (by omega) (by omega) (regs0 NR n) 0 hc0 htmp0
  have r5 := hLoop n n (regs0 NR n) 0 hc0 htmp0 (by simp [regs0])
  let ρe := setR (regs0 NR n) (0 : Rg) 0
  have hce : Clean ρe := hc0.setR (0 : Rg) (by decide) 0
  have htmpe : ρe rCTmp = 0 := by dsimp [ρe]; simp [setR_eq_ite]; exact htmp0
  have rX2 := hEmitX n 2 (by omega) (by omega) ρe 0 hce htmpe
  have hall := r1.seq (r2.seq (r3.seq (r4.seq (rH0.seq (rH1.seq (r5.seq rX2))))))
  obtain ⟨c, hc, he⟩ := hall
  refine ⟨ρe, 0, c, ?_, ?_⟩
  · have hconst : cb 10 300 2 + (1 + (cb 10 300 2 + (1 + (cb 10 400 2 + (cb 10 400 2 + (2 + cb 10 400 2)))))) ≤
        cb 10 3000 2 := by unfold cb; decide
    omega
  · have hout : encodeNat 3 ++ ([.sep] ++ (encodeNat 2 ++ ([.sep] ++
        (encodeQuantumGate (.h ⟨0, by omega⟩ : QGate (n + 3)) ++
         (encodeQuantumGate (.h ⟨1, by omega⟩ : QGate (n + 3)) ++
          (encodeQuantumGates (repeatCommBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (4 * n) : List (QGate (n + 3))) ++
           encodeQuantumGate (.x ⟨2, by omega⟩ : QGate (n + 3)))))))) =
        encodeQuantumCircuit (coneCommuteWitnessFamily n) := by
      simp [encodeQuantumCircuit, encodeHeader, coneCommuteWitnessFamily, encodeQuantumGates_append,
        encodeQuantumGates, List.append_assoc]
    rw [hout] at he; exact he

/-- **HEADLINE STRICT SEPARATION THEOREM (PROVED, ZERO `sorry`).**
    `normalizeConeCommute` strictly beats every previous P-uniform compiler in the repo
    (`LogHadamard`, `LogToffoli`, `SplitLogToffoli`, `normalizeConeH`,
    `normalizeConeHT`, AND `normalizeConeBasisHT`) simultaneously on the explicit
    P-uniform poly-size family `coneCommuteWitnessFamily`. -/
theorem coneCommuteWitnessFamily_strict_separation :
    PUniformQuantum coneCommuteWitnessFamily ∧
    PolyBounded (fun n => (coneCommuteWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (coneCommuteWitnessFamily n).gates.length) ∧
    DecidesQuantum coneCommuteWitnessFamily coneCommuteWitnessLang ∧
    ¬ LogHadamard coneCommuteWitnessFamily ∧
    ¬ LogToffoli coneCommuteWitnessFamily ∧
    ¬ SplitLogToffoli coneCommuteWitnessFamily ∧
    ¬ LogHadamard (fun n => normalizeConeH (coneCommuteWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeH (coneCommuteWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeHT (coneCommuteWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeHT (coneCommuteWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeBasisHT (coneCommuteWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeBasisHT (coneCommuteWitnessFamily n)) ∧
    SplitLogToffoli (fun n => normalizeConeCommute (coneCommuteWitnessFamily n)) ∧
    UniformP coneCommuteWitnessLang := by
  have hNoLog : ∀ (g : Nat → Nat), (∀ n, 1 ≤ n → 4 * n ≤ g n) →
      ¬ ∃ c d, ∀ n, g n ≤ c * Nat.log2 n + d := by
    rintro g hg ⟨c, d, hbd⟩
    have hlin : ∀ t, 2 * t + 1 ≤ 2 ^ (t + 4) := by
      intro t; induction t with
      | zero => decide
      | succ t iht =>
        rw [show t + 1 + 4 = (t + 4) + 1 by omega, Nat.pow_succ]
        have h2 : 2 ≤ 2 ^ (t + 4) := by
          have h := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ t + 4)
          simpa using h
        omega
    have hquad : ∀ m, m * m < 2 ^ (m + 4) := by
      intro m; induction m with
      | zero => decide
      | succ m ih =>
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.pow_succ]
        have hsq : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        have := hlin m
        omega
    have hq2 : (c + d + 8) * (c + d + 8) < 2 ^ (c + d + 12) := hquad (c + d + 8)
    have hpos : 1 ≤ 2 ^ (c + d + 12) := Nat.one_le_pow _ _ (by omega)
    have hspec2 := hbd (2 ^ (c + d + 12))
    have hge := hg (2 ^ (c + d + 12)) hpos
    rw [Nat.log2_two_pow] at hspec2
    have hbd3 : c * (c + d + 12) + d ≤ (c + d + 8) * (c + d + 8) := by
      have h1 : c * (c + d + 12) = c * (c + d + 8) + c * 4 := Nat.mul_add c (c + d + 8) 4
      have h2 : (c + 5) * (c + d + 8) = c * (c + d + 8) + 5 * (c + d + 8) := Nat.add_mul c 5 (c + d + 8)
      have h3 : (c + 5) * (c + d + 8) ≤ (c + d + 8) * (c + d + 8) := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hNotLogH : ¬ LogHadamard coneCommuteWitnessFamily :=
    hNoLog (fun n => hCount (coneCommuteWitnessFamily n).gates) (fun n _ => by
      have := (coneCommuteWitnessFamily_counts n).1; omega)
  have hNotLogT : ¬ LogToffoli coneCommuteWitnessFamily :=
    hNoLog (fun n => toffoliCount (coneCommuteWitnessFamily n).gates) (fun n _ => by
      have := (coneCommuteWitnessFamily_counts n).2.1; omega)
  have hNotSplit : ¬ SplitLogToffoli coneCommuteWitnessFamily :=
    hNoLog (fun n => postHToffoliCount (coneCommuteWitnessFamily n)) (fun n _ => by
      have := (coneCommuteWitnessFamily_counts n).2.2; omega)
  have hNotConeH_LogH : ¬ LogHadamard (fun n => normalizeConeH (coneCommuteWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeH (coneCommuteWitnessFamily n)).gates) (fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        rw [normalizeConeH_coneCommuteWitnessFamily_succ k]
        have := (coneCommuteWitnessFamily_counts (k + 1)).1; omega)
  have hNotConeH_Split : ¬ SplitLogToffoli (fun n => normalizeConeH (coneCommuteWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeH (coneCommuteWitnessFamily n))) (fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        rw [normalizeConeH_coneCommuteWitnessFamily_succ k]
        have := (coneCommuteWitnessFamily_counts (k + 1)).2.2; omega)
  have hNotConeHT_LogH : ¬ LogHadamard (fun n => normalizeConeHT (coneCommuteWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeHT (coneCommuteWitnessFamily n)).gates) (fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        rw [normalizeConeHT_coneCommuteWitnessFamily_succ k]
        have := (coneCommuteWitnessFamily_counts (k + 1)).1; omega)
  have hNotConeHT_Split : ¬ SplitLogToffoli (fun n => normalizeConeHT (coneCommuteWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeHT (coneCommuteWitnessFamily n))) (fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        rw [normalizeConeHT_coneCommuteWitnessFamily_succ k]
        have := (coneCommuteWitnessFamily_counts (k + 1)).2.2; omega)
  have hNotConeBasis_LogH : ¬ LogHadamard (fun n => normalizeConeBasisHT (coneCommuteWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeBasisHT (coneCommuteWitnessFamily n)).gates) (fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        rw [normalizeConeBasisHT_coneCommuteWitnessFamily_succ k]
        have := (coneCommuteWitnessFamily_counts (k + 1)).1; omega)
  have hNotConeBasis_Split : ¬ SplitLogToffoli (fun n => normalizeConeBasisHT (coneCommuteWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeBasisHT (coneCommuteWitnessFamily n))) (fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        rw [normalizeConeBasisHT_coneCommuteWitnessFamily_succ k]
        have := (coneCommuteWitnessFamily_counts (k + 1)).2.2; omega)
  have hCommSplit : SplitLogToffoli (fun n => normalizeConeCommute (coneCommuteWitnessFamily n)) :=
    ⟨0, 0, fun n => by rw [normalizeConeCommute_coneCommuteWitnessFamily_postHToffoli n]; omega⟩
  have hInP : UniformP coneCommuteWitnessLang :=
    normalizeConeCommute_splitLogToffoli_in_uniformP
      coneCommuteWitnessFamily_pUniform
      coneCommuteWitnessFamily_anc_poly
      coneCommuteWitnessFamily_gates_poly
      coneCommuteWitnessFamily_decides
      hCommSplit
  exact ⟨coneCommuteWitnessFamily_pUniform, coneCommuteWitnessFamily_anc_poly,
    coneCommuteWitnessFamily_gates_poly, coneCommuteWitnessFamily_decides,
    hNotLogH, hNotLogT, hNotSplit,
    hNotConeH_LogH, hNotConeH_Split,
    hNotConeHT_LogH, hNotConeHT_Split,
    hNotConeBasis_LogH, hNotConeBasis_Split,
    hCommSplit, hInP⟩

/-! ## 6. Tightened Irreducible Open Residual: `NormalizedConeCommuteCoreCompressionOpen` -/

/-- **TIGHTEST IRREDUCIBLE OPEN RESIDUAL.**
    Every P-uniform poly-size quantum family whose `normalizeConeCommute` normal form
    still fails BOTH `SplitLogToffoli` and `LogHadamard` can be compressed to a
    P-uniform poly-size `SplitLogToffoli` family deciding the same language. -/
def NormalizedConeCommuteCoreCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ SplitLogToffoli (fun n => normalizeConeCommute (f n)) →
    ¬ LogHadamard (fun n => normalizeConeCommute (f n)) →
    ∃ g : QuantumFamily,
      PUniformQuantum g ∧
      PolyBounded (fun n => (g n).ancillas) ∧
      PolyBounded (fun n => (g n).gates.length) ∧
      DecidesQuantum g L ∧
      SplitLogToffoli g

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeCommuteCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen`. -/
theorem normalizedConeCommuteCoreCompression_iff_interleavedInterference :
    NormalizedConeCommuteCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec
    by_cases hSplit : SplitLogToffoli (fun n => normalizeConeCommute (f n))
    · exact ⟨fun n => normalizeConeCommute (f n),
        normalizeConeCommute_pUniform f hunif hanc hsz,
        hanc,
        PolyBounded.mono (fun n => normalizeConeCommute_gates_le (f n)) hsz,
        normalizeConeCommute_decides hdec,
        hSplit⟩
    · by_cases hLogH : LogHadamard (fun n => normalizeConeCommute (f n))
      · have hInP : UniformP L :=
          normalizeConeCommute_logH_in_uniformP hunif hanc hsz hdec hLogH
        obtain ⟨cf, hcfU, hcfAnc, hcfSz, hcfDec⟩ := hInP
        refine ⟨compileFamily cf,
          pUniform_compile cf hcfU,
          hcfAnc,
          PolyBounded.mono (fun n => by
            show (compileGates (cf n).gates).length ≤ 2 * (cf n).gates.length
            rw [compileGates_length]; exact Nat.le_refl _) (PolyBounded.scale 2 hcfSz),
          ?_,
          ⟨0, 0, fun n => by
            have h0 : hCount (compileGates (cf n).gates) = 0 := compileGates_hCount (cf n).gates
            have hnil : (splitAtFirstH (compileGates (cf n).gates)).2 = [] := by
              have haux : ∀ gs : List (QGate (n + (cf n).ancillas)), hCount gs = 0 → (splitAtFirstH gs).2 = [] := by
                intro gs
                induction gs with
                | nil => intro _; rfl
                | cons g rest ih =>
                  intro h0'
                  cases g with
                  | h _ => simp [hCount] at h0'
                  | x _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0')
                  | cnot _ _ _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0')
                  | toffoli _ _ _ _ _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0')
              exact haux (compileGates (cf n).gates) h0
            show toffoliCount (splitAtFirstH (compileGates (cf n).gates)).2 ≤ 0 * Nat.log2 n + 0
            rw [hnil]; simp [toffoliCount]⟩⟩
        intro x
        have hd := hcfDec x
        have hw := acceptWeight_compile (cf x.length) (Bits.ofList x)
        have hh := hadamards_compile (cf x.length) (Bits.ofList x)
        constructor
        · intro hL
          have hev : evalClassical (cf x.length) (Bits.ofList x) = true := hd.mp hL
          show accepts (runQuantum (compileCircuit (cf x.length)) (Bits.ofList x)) (compileCircuit (cf x.length)).output
          unfold accepts; rw [hw, hh, hev]; decide
        · intro hNotL
          have hev : evalClassical (cf x.length) (Bits.ofList x) = false := by
            cases h : evalClassical (cf x.length) (Bits.ofList x)
            · rfl
            · exact False.elim (hNotL (hd.mpr h))
          show rejects (runQuantum (compileCircuit (cf x.length)) (Bits.ofList x)) (compileCircuit (cf x.length)).output
          unfold rejects; rw [hw, hh, hev]; decide
      · exact hCore L f hunif hanc hsz hdec hSplit hLogH
  · intro hInt L f hunif hanc hsz hdec _ _
    exact hInt L f hunif hanc hsz hdec

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeCommuteCoreCompressionOpen ↔ NormalizedConeBasisHTCoreCompressionOpen`. -/
theorem normalizedConeCommuteCoreCompression_iff_normalizedConeBasisHTCoreCompression :
    NormalizedConeCommuteCoreCompressionOpen ↔ NormalizedConeBasisHTCoreCompressionOpen :=
  normalizedConeCommuteCoreCompression_iff_interleavedInterference.trans
    normalizedConeBasisHTCoreCompression_iff_interleavedInterference.symm

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeCommuteCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem normalizedConeCommuteCoreCompression_iff_P_eq_BQP :
    NormalizedConeCommuteCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  normalizedConeCommuteCoreCompression_iff_interleavedInterference.trans
    interleavedInterferenceCompression_iff_P_eq_BQP

end CommuteCancelUniform
end PvsBQP
