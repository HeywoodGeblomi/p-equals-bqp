import CascadeCore
import CommuteCancelUniform

/-!
# Unconditional P-Uniformity of `cancelCommutingAll` & `normalizeConeCascade`, Strict Separation, and Tightened Residual

1. Compiles `CascadeCore.cancelCommutingAll` into a 2-pass polynomial-time
   `BitArrayRM.ArrStmt NR` emitter `cancelCommutingAllEmitter`, proving
   `cancelCommutingAll_pUniform`, `reduceCascade_pUniform`,
   `normalizeConeCascade_pUniform`, and the four composed `UniformP` theorems.
2. Constructs an explicit P-uniform, poly-size witness `coneCascadeWitnessFamily`
   and proves `coneCascadeWitnessFamily_strict_separation`: it simultaneously
   violates `LogHadamard`, `LogToffoli`, `SplitLogToffoli`, and their compositions
   with `normalizeConeH`, `normalizeConeHT`, `normalizeConeBasisHT`, AND
   `normalizeConeCommute`, yet collapses to `0` Toffolis (and `0` Hadamards) under
   `normalizeConeCascade` and lands in `UniformP`.
3. Defines `NormalizedConeCascadeCoreCompressionOpen` and proves exact biconditionals
   with `NormalizedConeCommuteCoreCompressionOpen`,
   `InterleavedInterferenceCompressionOpen`, and `P_eq_BQP_uniform`.
-/

namespace PvsBQP
namespace CascadeUniform

open RM ReduceHUniform BitArrayRM SparseHadamardAttack InterferenceAttack FinalInterferenceAttack
open ElimZeroCtrlUniform CancelAdjTUniform NormalizeConeHTUniform
open PropBasisCore PropBasisUniform CommuteCancelCore CommuteCancelUniform CascadeCore

/-! ## 1. Index-Stack Characterization of `cancelCommutingAllGates` -/

/-- Backward scan on surviving index stack `stk` (in decreasing order) matching
    `tryCancelCommAll`, returning `some (j, stk')` when `gs[k]` cancels with `gs[j]`. -/
def tryCancelAllIdx {m : Nat} (gs : List (QGate m)) (g : QGate m) :
    List Nat → Option (Nat × List Nat)
  | [] => none
  | j :: rest =>
    if hj : j < gs.length then
      let gj := gs[j]'hj
      if sameQGateAll gj g then
        some (j, rest)
      else if gatesCommute gj g then
        match tryCancelAllIdx gs g rest with
        | some (hit, rest') => some (hit, j :: rest')
        | none => none
      else
        none
    else
      none

/-- Index-stack simulation of `cancelCommutingAllGates` tracking both the stack of
    surviving indices (in decreasing order) and the bit-array `cancelled` mask on
    array `0`. -/
def commAllIdxState {m : Nat} (gs : List (QGate m)) : Nat → List Nat × Arrs
  | 0 => ([], arrs0)
  | k + 1 =>
    let (stk, A) := commAllIdxState gs k
    if hk : k < gs.length then
      match tryCancelAllIdx gs (gs[k]'hk) stk with
      | some (j, stk') => (stk', setArr (setArr A 0 j) 0 k)
      | none => (k :: stk, A)
    else
      (stk, A)

/-- Direct bit-array backward scan for the first surviving gate `< m` that cancels
    with `g` across commuting surviving gates, matching `cancelCommutingEmitter`. -/
def findCancelAll {m : Nat} (gs : List (QGate m)) (g : QGate m) (A : Arrs) : Nat → Option Nat
  | 0 => none
  | j + 1 =>
    if A 0 j = true then
      findCancelAll gs g A j
    else if hj : j < gs.length then
      let gj := gs[j]'hj
      if sameQGateAll gj g then
        some j
      else if gatesCommute gj g then
        findCancelAll gs g A j
      else
        none
    else
      none

private theorem tryCancelAllIdx_props {m : Nat} (gs : List (QGate m)) (g : QGate m) :
    ∀ (stk : List Nat) (hit : Nat) (stk' : List Nat),
      stk.Pairwise (· > ·) →
      (∀ x ∈ stk, x < gs.length) →
      tryCancelAllIdx gs g stk = some (hit, stk') →
      hit ∈ stk ∧
      stk'.Pairwise (· > ·) ∧
      (∀ x, x ∈ stk' ↔ x ∈ stk ∧ x ≠ hit) := by
  intro stk
  induction stk with
  | nil => intro _ _ _ _ h; simp [tryCancelAllIdx] at h
  | cons j rest ih =>
    intro hit stk' hP hLt h
    have hj : j < gs.length := hLt j (List.mem_cons_self ..)
    have hP_rest : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hP).2
    have hj_gt : ∀ x ∈ rest, j > x := (List.pairwise_cons.mp hP).1
    have hLt_rest : ∀ x ∈ rest, x < gs.length := fun x hx => hLt x (List.mem_cons_of_mem _ hx)
    simp only [tryCancelAllIdx, hj, ↓reduceDIte] at h
    by_cases hsame : sameQGateAll (gs[j]'hj) g = true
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
        cases hrec : tryCancelAllIdx gs g rest with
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

theorem commAllIdxState_inv {m : Nat} (gs : List (QGate m)) :
    ∀ k ≤ gs.length,
      let (stk, A) := commAllIdxState gs k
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
    dsimp only [commAllIdxState]
    have hk' : k < gs.length := by omega
    simp only [hk', ↓reduceDIte]
    have hLtLen : ∀ j ∈ (commAllIdxState gs k).1, j < gs.length := fun j hj =>
      Nat.lt_trans (hLt j hj) hk'
    cases htry : tryCancelAllIdx gs (gs[k]'hk') (commAllIdxState gs k).1 with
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
      obtain ⟨hhit, hP', hmem'⟩ := tryCancelAllIdx_props gs (gs[k]'hk') _ hit stk' hP hLtLen htry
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

theorem findCancelAll_eq_tryCancelAllIdx {m : Nat} (gs : List (QGate m)) (k : Nat) (hk : k < gs.length) :
    findCancelAll gs (gs[k]'hk) (commAllIdxState gs k).2 k =
      (tryCancelAllIdx gs (gs[k]'hk) (commAllIdxState gs k).1).map Prod.fst := by
  obtain ⟨hP, hLt, hArr⟩ := commAllIdxState_inv gs k (by omega)
  have hgen : ∀ (n : Nat) (stk : List Nat),
      n ≤ k →
      stk.Pairwise (· > ·) →
      (∀ j ∈ stk, j < n) →
      (∀ j, j < n → ((commAllIdxState gs k).2 0 j = false ↔ j ∈ stk)) →
      findCancelAll gs (gs[k]'hk) (commAllIdxState gs k).2 n =
        (tryCancelAllIdx gs (gs[k]'hk) stk).map Prod.fst := by
    intro n
    induction n with
    | zero =>
      intro stk _ _ hLt0 _
      cases stk with
      | nil => rfl
      | cons x _ => have := hLt0 x (List.mem_cons_self ..); omega
    | succ n ih =>
      intro stk hnk hPs hLts hiff
      simp only [findCancelAll]
      cases hbit : (commAllIdxState gs k).2 0 n with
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
          simp only [hnlen, ↓reduceDIte, tryCancelAllIdx]
          by_cases hsame : sameQGateAll (gs[n]'hnlen) (gs[k]'hk) = true
          · simp [hsame]
          · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
            by_cases hcomm : gatesCommute (gs[n]'hnlen) (gs[k]'hk) = true
            · simp only [hcomm, ↓reduceIte]
              have hP_rest : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hPs).2
              have hLt_rest : ∀ j ∈ rest, j < n := fun j hj => (List.pairwise_cons.mp hPs).1 j hj
              have hiff_rest : ∀ j, j < n → ((commAllIdxState gs k).2 0 j = false ↔ j ∈ rest) := by
                intro j hj
                rw [hiff j (by omega), htop_eq]
                simp only [List.mem_cons]
                exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩
              rw [ih rest (by omega) hP_rest hLt_rest hiff_rest]
              cases tryCancelAllIdx gs (gs[k]'hk) rest <;> rfl
            · simp [hcomm]
  exact hgen k (commAllIdxState gs k).1 (Nat.le_refl _) hP hLt (fun j hj => by
    rw [hArr j]
    exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩)

private theorem tryCancelAllIdx_map {m : Nat} (gs : List (QGate m)) (g : QGate m) :
    ∀ (stk : List Nat),
      (∀ j ∈ stk, j < gs.length) →
      match tryCancelAllIdx gs g stk with
      | some (_, stk') =>
        tryCancelCommAll g (stk.filterMap (fun j => gs[j]?)) =
          some (stk'.filterMap (fun j => gs[j]?))
      | none =>
        tryCancelCommAll g (stk.filterMap (fun j => gs[j]?)) = none := by
  intro stk
  induction stk with
  | nil => intro _; simp [tryCancelAllIdx, tryCancelCommAll]
  | cons j rest ih =>
    intro hLt
    have hj : j < gs.length := hLt j (List.mem_cons_self ..)
    have hLt_rest : ∀ x ∈ rest, x < gs.length := fun x hx => hLt x (List.mem_cons_of_mem _ hx)
    simp only [tryCancelAllIdx, hj, ↓reduceDIte, List.filterMap_cons, List.getElem?_eq_getElem hj,
      tryCancelCommAll]
    by_cases hsame : sameQGateAll (gs[j]'hj) g = true
    · simp [hsame]
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
      by_cases hcomm : gatesCommute (gs[j]'hj) g = true
      · simp only [hcomm, ↓reduceIte]
        have hrec := ih hLt_rest
        cases hti : tryCancelAllIdx gs g rest with
        | none =>
          rw [hti] at hrec; simp [hrec]
        | some p =>
          rw [hti] at hrec; simp [hrec, List.getElem?_eq_getElem hj]
      · simp [hcomm]

theorem commAllIdxState_eq_cancelCommutingAllAux {m : Nat} (gs : List (QGate m)) :
    ∀ k ≤ gs.length,
      cancelCommutingAllAux ((commAllIdxState gs k).1.filterMap (fun j => gs[j]?)) (gs.drop k) =
        cancelCommutingAllGates gs := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [commAllIdxState, cancelCommutingAllGates]
  | succ k ih =>
    intro hk
    have hk' : k < gs.length := by omega
    have hprev := ih (by omega)
    rw [List.drop_eq_getElem_cons hk'] at hprev
    rw [← hprev]
    obtain ⟨_, hLt, _⟩ := commAllIdxState_inv gs k (by omega)
    have hLtLen : ∀ j ∈ (commAllIdxState gs k).1, j < gs.length := fun j hj =>
      Nat.lt_trans (hLt j hj) hk'
    have hmap := tryCancelAllIdx_map gs (gs[k]'hk') (commAllIdxState gs k).1 hLtLen
    dsimp only [commAllIdxState, cancelCommutingAllAux]
    simp only [hk', ↓reduceDIte]
    cases hti : tryCancelAllIdx gs (gs[k]'hk') (commAllIdxState gs k).1 with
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

theorem cancelCommutingAll_eq_filterByIdx {m : Nat} (gs : List (QGate m)) :
    filterByIdx (fun j => !((commAllIdxState gs gs.length).2 0 j)) 0 gs =
      cancelCommutingAllGates gs := by
  obtain ⟨hP, hLt, hArr⟩ := commAllIdxState_inv gs gs.length (Nat.le_refl _)
  have h1 := filterByIdx_eq_reverse_filterMap_local gs
    (fun j => !((commAllIdxState gs gs.length).2 0 j)) gs.length (Nat.le_refl _)
    (commAllIdxState gs gs.length).1 hP hLt (fun j hj => by
      simp only [Bool.not_eq_true']
      rw [hArr j]
      exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩)
  rw [List.take_length] at h1
  have h2 := commAllIdxState_eq_cancelCommutingAllAux gs gs.length (Nat.le_refl _)
  simp only [List.drop_length, cancelCommutingAllAux] at h2
  rw [h1, h2]


/-! ## 2. Full-Gate Equality Check (`computeSameAllStmt`) -/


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

theorem sameQGateAll_iff_fields {m : Nat} (g1 g2 : QGate m) :
    sameQGateAll g1 g2 = true ↔
      gateKind g1 = gateKind g2 ∧ gateW1 g1 = gateW1 g2 ∧
      gateW2 g1 = gateW2 g2 ∧ gateWT g1 = gateWT g2 := by
  cases g1 <;> cases g2 <;> simp [sameQGateAll, gateKind, gateW1, gateW2, gateWT, Fin.ext_iff]

/-- Sets `rTSame := 1` iff `sameQGateAll g1 g2 = true`, else `0`. -/
def computeSameAllStmt : Stmt NR :=
  .seq (setE rTSame diffFieldsEx)
    (.ifZ rTSame (setOne rTSame) (clear rTSame))

theorem computeSameAllStmt_spec {w : List OutSym} {m : Nat} (B : Nat) (g1 g2 : QGate m)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hK1 : ρ rTKnd0 = gateKind g1) (h11 : ρ rTW10 = gateW1 g1)
    (h21 : ρ rTW20 = gateW2 g1) (hT1 : ρ rTWT0 = gateWT g1)
    (hK2 : ρ rCKnd = gateKind g2) (h12 : ρ rCW1 = gateW1 g2)
    (h22 : ρ rCW2 = gateW2 g2) (hT2 : ρ rCWT = gateWT g2)
    (hSB : ρ rTSame ≤ B) (hmB : 4 * m + 10 ≤ B) :
    Runs w computeSameAllStmt ρ p
      (setR ρ rTSame (if sameQGateAll g1 g2 then 1 else 0)) p (cb B 600 1) [] := by
  have hg1 : Good diffFieldsEx := ⟨by decide, by decide⟩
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
  have hv1le : v1 ≤ B := by
    simp only [v1, diffFieldsEx, eqE, Ex.eval]; omega
  by_cases hv1 : v1 = 0
  · have hEqFields : gateKind g1 = gateKind g2 ∧ gateW1 g1 = gateW1 g2 ∧
        gateW2 g1 = gateW2 g2 ∧ gateWT g1 = gateWT g2 := by
      simp only [v1, diffFieldsEx, eqE, Ex.eval] at hv1
      omega
    have hsameT : sameQGateAll g1 g2 = true := (sameQGateAll_iff_fields g1 g2).mpr hEqFields
    have rSet1 : Runs w (setOne rTSame) ρ1 p (setR ρ1 rTSame 1) p (6 * v1 + 3) [] := by
      have rc := clear_spec (w := w) rTSame ρ1 p
      have ri := Runs.inc (w := w) rTSame (setR ρ1 rTSame 0) p
      simp only [setR_same] at ri
      have hseq := rc.seq ri
      have hρ1 : ρ1 rTSame = v1 := by simp [ρ1]
      rw [hρ1] at hseq
      simpa [setOne, ρ1, setR_setR] using hseq.mono (by omega)
    have rIf : Runs w (.ifZ rTSame (setOne rTSame) (clear rTSame)) ρ1 p
        (setR ρ rTSame (if sameQGateAll g1 g2 then 1 else 0)) p (6 * v1 + 7) [] := by
      rw [hsameT]
      simpa [ρ1, setR_setR] using Runs.ifZT (r := rTSame) (b := clear rTSame) (by simp [ρ1, hv1]) rSet1
    have hall := r1.seq rIf
    refine hall.mono ?_
    simp only [diffFieldsEx, eqE, Ex.cc, Ex.dd, Nat.max_self]
    unfold cb
    rw [Nat.pow_one]
    omega
  · have hNeFields : ¬(gateKind g1 = gateKind g2 ∧ gateW1 g1 = gateW1 g2 ∧
        gateW2 g1 = gateW2 g2 ∧ gateWT g1 = gateWT g2) := by
      intro h; apply hv1
      simp only [v1, diffFieldsEx, eqE, Ex.eval]
      omega
    have hsameF : sameQGateAll g1 g2 = false := by
      cases hs : sameQGateAll g1 g2 with
      | false => rfl
      | true => exact False.elim (hNeFields ((sameQGateAll_iff_fields g1 g2).mp hs))
    have rClr := clear_spec (w := w) rTSame ρ1 p
    have hρ1 : ρ1 rTSame = v1 := by simp [ρ1]
    rw [hρ1] at rClr
    have rIf : Runs w (.ifZ rTSame (setOne rTSame) (clear rTSame)) ρ1 p
        (setR ρ rTSame (if sameQGateAll g1 g2 then 1 else 0)) p (6 * v1 + 6) [] := by
      rw [hsameF]
      simpa [ρ1, setR_setR] using Runs.ifZF (r := rTSame) (a := setOne rTSame) (by simp [ρ1, hv1]) rClr
    have hall := r1.seq rIf
    refine hall.mono ?_
    simp only [diffFieldsEx, eqE, Ex.cc, Ex.dd, Nat.max_self]
    unfold cb
    rw [Nat.pow_one]
    omega

/-! ## 3. 2-Pass `BitArrayRM` Emitter & `cancelCommutingAll_pUniform` -/

/-- Inner body of the backward scan loop in Pass 1: if `rTDone = 0`, fetches `gs[rTScan]`
    and tests `sameQGateAll` and `gatesCommute` against `gs[idx]` (saved in `rTKnd0..rTWT0`). -/
def scanAllInnerStmt : Stmt NR :=
  .ifZ rTDone
    (.seq (setE rCIdx (.reg rTScan))
      (.seq fetchGateStmt
        (.seq computeSameAllStmt
          (.ifZ rTSame
            (.seq computeCommStmt (.ifZ rTSame (.inc rTDone) .skip))
            (.seq (.inc rTDone) (.seq (.inc rTFound) (setE rTTop (.reg rTScan))))))))
    .skip

/-- Full 2-pass bit-array RM emitter for `cancelCommutingAll`. -/
def cancelCommutingAllEmitter : ArrStmt NR :=
  let scanBody : ArrStmt NR :=
    .ifBit 0 rTScan (.base .skip) (.base scanAllInnerStmt)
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
            (.whileDec rTScan (.ifBit 0 rTScan (.base .skip) (.base scanAllInnerStmt)))
            ρ p A ρ' p' A (m * cb B 12000 3 + 2) [] ∧
          ScanInv c B idx (c.gates[idx]'hidx) ρ' ∧
          ρ' rTScan = 0 ∧ ρ' rTDone = 1 ∧ ρ' rTFound = ρ rTFound ∧ ρ' rTTop = ρ rTTop ∧
          ρ' rCL = ρ rCL ∧ ρ' rCL2 = ρ rCL2 ∧ ρ' rCAnc = ρ rCAnc ∧ ρ' rCOut = ρ rCOut) ∧
      (ρ rTDone = 0 → ρ rTFound = 0 →
        ∃ (ρ' : Regs NR) (p' : Nat),
          p' ≤ B ∧
          ArrRuns (encodeQuantumCircuit c)
            (.whileDec rTScan (.ifBit 0 rTScan (.base .skip) (.base scanAllInnerStmt)))
            ρ p A ρ' p' A (m * cb B 12000 3 + 2) [] ∧
          ScanInv c B idx (c.gates[idx]'hidx) ρ' ∧
          ρ' rTScan = 0 ∧ ρ' rTDone ≤ 1 ∧
          ρ' rCL = ρ rCL ∧ ρ' rCL2 = ρ rCL2 ∧ ρ' rCAnc = ρ rCAnc ∧ ρ' rCOut = ρ rCOut ∧
          (match findCancelAll c.gates (c.gates[idx]'hidx) A m with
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
      simp [findCancelAll, hF0]
  | succ m ih =>
    intro ρ p hm hp hSc hInv
    let body : ArrStmt NR := .ifBit 0 rTScan (.base .skip) (.base scanAllInnerStmt)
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
          have rSk : Runs (encodeQuantumCircuit c) scanAllInnerStmt ρd p ρd p 4 [] :=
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
        · simp only [findCancelAll, hbit, ↓reduceIte]; exact hMatch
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
        -- Step C: computeSameAllStmt
        have rSame := computeSameAllStmt_spec (w := encodeQuantumCircuit c) B (c.gates[idx]'hidx) gm ρ2 pEnd hc2
          (by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hInvd.hK0])
          (by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hInvd.h10])
          (by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hInvd.h20])
          (by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hInvd.hT0])
          (by dsimp [ρ2]; simp [setR_eq_ite])
          (by dsimp [ρ2]; simp [setR_eq_ite])
          (by dsimp [ρ2]; simp [setR_eq_ite])
          (by dsimp [ρ2]; simp)
          (by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hInvd.hS]) (by omega)
        have hSameSymm : sameQGateAll (c.gates[idx]'hidx) gm = sameQGateAll gm (c.gates[idx]'hidx) := by
          cases c.gates[idx]'hidx <;> cases gm <;> simp [sameQGateAll, eq_comm]
        rw [hSameSymm] at rSame
        let ρ3 := setR ρ2 rTSame (if sameQGateAll gm (c.gates[idx]'hidx) then 1 else 0)
        have hc3 : Clean ρ3 := hc2.setR rTSame (by decide) _
        have hD0d : ρd rTDone = 0 := by dsimp [ρd]; simp [setR_eq_ite, hD0]
        by_cases hsame : sameQGateAll gm (c.gates[idx]'hidx) = true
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
            refine ⟨2 * ρd rTScan + 3 + (ci + 1), ?_, by simpa [body, scanAllInnerStmt, List.append_nil] using ArrExec.ifBitF (sThen := .base .skip) (by rw [show ρd rTScan = m from by simp [ρd]]; exact hbit) (.base hei)⟩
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
          · simp only [findCancelAll, hbit, Bool.false_eq_true, ↓reduceIte, hmLen, ↓reduceDIte,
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
              refine ⟨2 * ρd rTScan + 3 + (ci + 1), ?_, by simpa [body, scanAllInnerStmt, List.append_nil] using ArrExec.ifBitF (sThen := .base .skip) (by rw [show ρd rTScan = m from by simp [ρd]]; exact hbit) (.base hei)⟩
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
            · simp only [findCancelAll, hbit, Bool.false_eq_true, ↓reduceIte, hmLen, ↓reduceDIte,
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
              refine ⟨2 * ρd rTScan + 3 + (ci + 1), ?_, by simpa [body, scanAllInnerStmt, List.append_nil] using ArrExec.ifBitF (sThen := .base .skip) (by rw [show ρd rTScan = m from by simp [ρd]]; exact hbit) (.base hei)⟩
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
            · simp only [findCancelAll, hbit, Bool.false_eq_true, ↓reduceIte, hmLen, ↓reduceDIte,
                show c.gates[m]'hmLen = gm from rfl, hsame, hcomm, ↓reduceIte]
              simpa [ρ5, ρ4, ρ3, ρ2, ρ1, ρd, setR_eq_ite, hF0] using hF'

theorem cancelCommutingAllEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 4 * (n + c.ancillas) + c.gates.length + (encodeQuantumCircuit c).length + 20 ≤ B) :
    ∃ (ρ' : Regs NR) (p' : Nat) (A' : Arrs),
      ArrRuns (encodeQuantumCircuit c) cancelCommutingAllEmitter
        (regs0 NR n) (encodeQuantumCircuit c).length arrs0
        ρ' p' A' (cb B 60000 5) (encodeQuantumCircuit (cancelCommutingAll c)) := by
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
  let scanBody : ArrStmt NR := .ifBit 0 rTScan (.base .skip) (.base scanAllInnerStmt)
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
          ρ p (commAllIdxState c.gates (c.gates.length - rem)).2
          ρ' p' (commAllIdxState c.gates c.gates.length).2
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
      let Ak := (commAllIdxState c.gates idx).2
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
      have hFndMatch := findCancelAll_eq_tryCancelAllIdx c.gates idx hidxLt
      rw [hFndMatch] at hMatch
      have hAnext : ∃ ρi : Regs NR,
          ArrRuns (encodeQuantumCircuit c)
            (.whileDec rTFound (.seq (.setBit 0 rTTop) (.setBit 0 rTIdx)))
            ρh ph Ak ρi ph (commAllIdxState c.gates (idx + 1)).2 (cb B 100 1) [] ∧
          Clean ρi ∧ ρi rTFound = 0 ∧
          (∀ r : Rg, r ≠ rTFound → ρi r = ρh r) := by
        dsimp only [commAllIdxState]
        simp only [hidxLt, ↓reduceDIte]
        cases hti : tryCancelAllIdx c.gates (c.gates[idx]'hidxLt) (commAllIdxState c.gates idx).1 with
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
  simp only [Nat.sub_self, commAllIdxState] at hP1
  let AFin := (commAllIdxState c.gates c.gates.length).2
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
  rw [cancelCommutingAll_eq_filterByIdx] at hP2
  -- Combine all 7 phases
  have hAll := (ofRuns rHdr).seq ((ofRuns rEmitHdr).seq ((ofRuns rCnt).seq
    ((ofRuns rClrTIdx).seq (hP1.seq ((ofRuns rClrIdx).seq hP2)))))
  have hOutEq : [] ++ (encodeHeader c.ancillas c.output.val ++ ([] ++ ([] ++ ([] ++ ([] ++
      encodeQuantumGates (cancelCommutingAllGates c.gates)))))) =
      encodeQuantumCircuit (cancelCommutingAll c) := by
    simp [encodeQuantumCircuit, cancelCommutingAll]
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
    `cancelCommutingAll` unconditionally preserves `PUniformQuantum` for every P-uniform,
    polynomial-size quantum circuit family. -/
theorem cancelCommutingAll_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => cancelCommutingAll (f n)) := by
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
  refine arr_polyTime_compose hU cancelCommutingAllEmitter
    (fun n => encodeQuantumCircuit (cancelCommutingAll (f n)))
    (fun n => cb (B n) 60000 5) hcost ?_
  intro n
  obtain ⟨ρ, p, A', c, hc, he⟩ :=
    cancelCommutingAllEmitter_spec (f n) (B n) (by dsimp [B]; have := hlen n; omega)
  exact ⟨ρ, p, A', c, hc, he⟩


/-! ## 4. Composed P-Uniformity & `UniformP` Theorems -/

theorem reduceCascade_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => reduceCascade (f n)) := by
  have h1 : PUniformQuantum (fun n => propBasis (f n)) :=
    propBasis_pUniform f hU hAnc hGates
  have hG1 : PolyBounded (fun n => (propBasis (f n)).gates.length) :=
    PolyBounded.mono (fun n => propBasis_gates_le (f n)) hGates
  have h2 : PUniformQuantum (fun n => cancelCommutingAll (propBasis (f n))) :=
    cancelCommutingAll_pUniform (fun n => propBasis (f n)) h1 hAnc hG1
  have hG2 : PolyBounded (fun n => (cancelCommutingAll (propBasis (f n))).gates.length) :=
    PolyBounded.mono (fun n => cancelCommutingAll_gates_le (propBasis (f n))) hG1
  have h3 : PUniformQuantum (fun n => propBasis (cancelCommutingAll (propBasis (f n)))) :=
    propBasis_pUniform (fun n => cancelCommutingAll (propBasis (f n))) h2 hAnc hG2
  have hG3 : PolyBounded (fun n => (propBasis (cancelCommutingAll (propBasis (f n)))).gates.length) :=
    PolyBounded.mono (fun n => propBasis_gates_le _) hG2
  have h4 : PUniformQuantum (fun n => cancelCommutingAll (propBasis (cancelCommutingAll (propBasis (f n))))) :=
    cancelCommutingAll_pUniform _ h3 hAnc hG3
  have hG4 : PolyBounded (fun n => (cancelCommutingAll (propBasis (cancelCommutingAll (propBasis (f n))))).gates.length) :=
    PolyBounded.mono (fun n => cancelCommutingAll_gates_le _) hG3
  exact reduceH_pUniform _ h4 hAnc hG4

theorem normalizeConeCascade_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => normalizeConeCascade (f n)) :=
  pruneBackwardCone_pUniform (fun n => reduceCascade (f n))
    (reduceCascade_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceCascade_gates_le (f n)) hGates)

theorem reduceCascade_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSplit : SplitLogToffoli (fun n => reduceCascade (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (reduceCascade_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceCascade_gates_le (f n)) hGates)
    (reduceCascade_decides hDec)
    hSplit

theorem reduceCascade_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogH : LogHadamard (fun n => reduceCascade (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => reduceCascade (f n)) L
    (reduceCascade_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceCascade_gates_le (f n)) hGates)
    (reduceCascade_decides hDec)
    hLogH

theorem normalizeConeCascade_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSplit : SplitLogToffoli (fun n => normalizeConeCascade (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (normalizeConeCascade_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConeCascade_gates_le (f n)) hGates)
    (normalizeConeCascade_decides hDec)
    hSplit

theorem normalizeConeCascade_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogH : LogHadamard (fun n => normalizeConeCascade (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => normalizeConeCascade (f n)) L
    (normalizeConeCascade_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConeCascade_gates_le (f n)) hGates)
    (normalizeConeCascade_decides hDec)
    hLogH


/-! ## 5. Strict-Separation Witness (`coneCascadeWitnessFamily`) -/

/-- One 2-gate Toffoli-Hadamard block: `[Toffoli a0 a1 a2, H a2]`. -/
def repeatHTBlock {m : Nat} (a0 a1 a2 : Fin m) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    Nat → List (QGate m)
  | 0 => []
  | k + 1 => [.toffoli a0 a1 a2 h02 h12, .h a2] ++ repeatHTBlock a0 a1 a2 h02 h12 k

/-- Explicit P-uniform poly-size witness family separating `normalizeConeCascade` from
    `LogHadamard`, `LogToffoli`, `SplitLogToffoli`, `normalizeConeH`,
    `normalizeConeHT`, `normalizeConeBasisHT`, AND `normalizeConeCommute`
    simultaneously. -/
def coneCascadeWitnessFamily : QuantumFamily := fun n =>
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
  let h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
  { ancillas := 3
    gates :=
      [.h a0, .h a1, .h a0] ++
      repeatHTBlock a0 a1 a2 h02 h12 (2 * n) ++
      [.x a2]
    output := a2 }

def coneCascadeWitnessLang : Language := fun _ => True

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

private theorem repeatHTBlock_counts {m : Nat} (a0 a1 a2 : Fin m) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k,
      hCount (repeatHTBlock a0 a1 a2 h02 h12 k) = k ∧
      toffoliCount (repeatHTBlock a0 a1 a2 h02 h12 k) = k ∧
      (repeatHTBlock a0 a1 a2 h02 h12 k).length = 2 * k := by
  intro k
  induction k with
  | zero => simp [repeatHTBlock, hCount, toffoliCount]
  | succ k ih =>
    simp only [repeatHTBlock, List.cons_append, List.nil_append, hCount, toffoliCount, List.length_cons]
    omega

theorem coneCascadeWitnessFamily_counts (n : Nat) :
    hCount (coneCascadeWitnessFamily n).gates = 2 * n + 3 ∧
    toffoliCount (coneCascadeWitnessFamily n).gates = 2 * n ∧
    postHToffoliCount (coneCascadeWitnessFamily n) = 2 * n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
  let h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
  obtain ⟨hh, ht, _⟩ := repeatHTBlock_counts a0 a1 a2 h02 h12 (2 * n)
  refine ⟨?_, ?_, ?_⟩
  · show hCount ([.h a0, .h a1, .h a0] ++ repeatHTBlock a0 a1 a2 h02 h12 (2 * n) ++ [.x a2]) = 2 * n + 3
    rw [hCount_append_local, hCount_append_local, hh]; simp [hCount]; omega
  · show toffoliCount ([.h a0, .h a1, .h a0] ++ repeatHTBlock a0 a1 a2 h02 h12 (2 * n) ++ [.x a2]) = 2 * n
    rw [toffoliCount_append_local, toffoliCount_append_local, ht]; simp [toffoliCount]
  · unfold postHToffoliCount
    show toffoliCount (splitAtFirstH ([.h a0, .h a1, .h a0] ++ repeatHTBlock a0 a1 a2 h02 h12 (2 * n) ++ [.x a2])).2 = 2 * n
    simp only [List.cons_append, List.nil_append, splitAtFirstH, toffoliCount]
    rw [toffoliCount_append_local, ht]; simp [toffoliCount]

/-! ### Action of `propBasis`, `elimZeroCtrl`, `cancelAdjT`, `cancelCommuting`, `reduceH`, `pruneBackwardCone` -/

private theorem propBasisGates_repeatHTBlock_unknown {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ (k : Nat) (s : Fin m → WireState),
      s a0 = .unknown → s a1 = .unknown →
      propBasisGates s (repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
        repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]
  | 0, _, _, _ => rfl
  | k + 1, s, h0, h1 => by
    simp only [repeatHTBlock, List.cons_append, List.nil_append, propBasisGates, h0, h1]
    have h0'' : dirtyState (dirtyState s a2) a2 a0 = .unknown := by
      simp [dirtyState, updState, h02, h0]
    have h1'' : dirtyState (dirtyState s a2) a2 a1 = .unknown := by
      simp [dirtyState, updState, h12, h1]
    rw [propBasisGates_repeatHTBlock_unknown a0 a1 a2 h02 h12 k _ h0'' h1'']

theorem propBasis_coneCascadeWitnessFamily (n : Nat) :
    propBasis (coneCascadeWitnessFamily n) = coneCascadeWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
  let h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
  let h01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
  unfold propBasis coneCascadeWitnessFamily
  dsimp only
  congr 1
  simp only [List.cons_append, List.nil_append, propBasisGates]
  let s1 := dirtyState (dirtyState (dirtyState (initBasisMask n 3) a0) a1) a0
  have h0 : s1 a0 = .unknown := by simp [s1, dirtyState, updState]
  have h1 : s1 a1 = .unknown := by simp [s1, dirtyState, updState, h01.symm]
  exact congrArg (fun l => .h a0 :: .h a1 :: .h a0 :: l)
    (propBasisGates_repeatHTBlock_unknown a0 a1 a2 h02 h12 (2 * n) s1 h0 h1)

private theorem elimZeroCtrl_repeatHTBlock_dirty {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ (k : Nat) (z : Fin m → Bool),
      z a0 = false → z a1 = false →
      elimZeroCtrl z (repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
        repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]
  | 0, z, _, _ => by simp [repeatHTBlock, elimZeroCtrl]
  | k + 1, z, hz0, hz1 => by
    simp only [repeatHTBlock, List.cons_append, List.nil_append, elimZeroCtrl,
      hz0, hz1, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have h0'' : clearMask (clearMask z a2) a2 a0 = false := by simp [clearMask, h02, hz0]
    have h1'' : clearMask (clearMask z a2) a2 a1 = false := by simp [clearMask, h12, hz1]
    rw [elimZeroCtrl_repeatHTBlock_dirty a0 a1 a2 h02 h12 k _ h0'' h1'']

private theorem cancelAdjTAux_repeatHTBlock {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ (k : Nat) (top : QGate m) (acc : List (QGate m)),
      sameQGate top (.toffoli a0 a1 a2 h02 h12) = false →
      sameQGate top (.x a2) = false →
      cancelAdjTAux (top :: acc) (repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
        (top :: acc).reverse ++ repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]
  | 0, top, acc, _, hx => by
    simp [repeatHTBlock, cancelAdjTAux, hx, List.reverse_cons, List.append_assoc]
  | k + 1, top, acc, ht, _ => by
    simp only [repeatHTBlock, List.cons_append, List.nil_append, cancelAdjTAux, ht,
      Bool.false_eq_true, ↓reduceIte]
    have hth : sameQGate (.toffoli a0 a1 a2 h02 h12) (.h a2) = false := rfl
    simp only [hth, Bool.false_eq_true, ↓reduceIte]
    rw [cancelAdjTAux_repeatHTBlock a0 a1 a2 h02 h12 k (.h a2) (.toffoli a0 a1 a2 h02 h12 :: top :: acc) rfl rfl]
    simp [List.reverse_cons, List.append_assoc]

private theorem cancelCommutingAux_repeatHTBlock {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ (k : Nat) (top : QGate m) (acc : List (QGate m)),
      sameQGate top (.toffoli a0 a1 a2 h02 h12) = false →
      gatesCommute top (.toffoli a0 a1 a2 h02 h12) = false →
      sameQGate top (.x a2) = false →
      gatesCommute top (.x a2) = false →
      cancelCommutingAux (top :: acc) (repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
        (top :: acc).reverse ++ repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]
  | 0, top, acc, _, _, hx, hcx => by
    simp [repeatHTBlock, cancelCommutingAux, tryCancelComm, hx, hcx, List.reverse_cons, List.append_assoc]
  | k + 1, top, acc, ht, hct, _, _ => by
    have htryT : tryCancelComm (.toffoli a0 a1 a2 h02 h12) (top :: acc) = none := by
      simp [tryCancelComm, ht, hct]
    have htryH : ∀ l : List (QGate m), tryCancelComm (.h a2) l = none := by
      intro l
      induction l with
      | nil => rfl
      | cons g rest ihr =>
        simp only [tryCancelComm]
        have hs : sameQGate g (.h a2) = false := by cases g <;> rfl
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        split
        · simp [ihr]
        · rfl
    simp only [repeatHTBlock, List.cons_append, List.nil_append, cancelCommutingAux, htryT, htryH]
    have hcommHT : gatesCommute (.h a2) (.toffoli a0 a1 a2 h02 h12) = false := by
      simp [gatesCommute, gateTouches]
    have hcommHX : gatesCommute (.h a2) (.x a2) = false := by
      simp [gatesCommute, gateTouches]
    rw [cancelCommutingAux_repeatHTBlock a0 a1 a2 h02 h12 k (.h a2)
      (.toffoli a0 a1 a2 h02 h12 :: top :: acc) rfl hcommHT rfl hcommHX]
    simp [List.reverse_cons, List.append_assoc]

theorem cancelCommuting_coneCascadeWitnessFamily_succ (k : Nat) :
    cancelCommuting (coneCascadeWitnessFamily (k + 1)) = coneCascadeWitnessFamily (k + 1) := by
  let n := k + 1
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
  let h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
  unfold cancelCommuting cancelCommutingGates coneCascadeWitnessFamily
  dsimp only
  congr 1
  have h2n : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h2n, repeatHTBlock]
  simp only [List.cons_append, List.nil_append]
  have htryH : ∀ (q : Fin (n + 3)) (l : List (QGate (n + 3))), tryCancelComm (.h q) l = none := by
    intro q l
    induction l with
    | nil => rfl
    | cons g rest ihr =>
      simp only [tryCancelComm]
      have hs : sameQGate g (.h q) = false := by cases g <;> rfl
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [ihr]
      · rfl
  have htryT0 : tryCancelComm (.toffoli a0 a1 a2 h02 h12) [.h a0, .h a1, .h a0] = none := by
    simp [tryCancelComm, sameQGate, gatesCommute, gateTouches]
  rw [cancelCommutingAux, htryH a0 []]; dsimp only
  rw [cancelCommutingAux, htryH a1 [.h a0]]; dsimp only
  rw [cancelCommutingAux, htryH a0 [.h a1, .h a0]]; dsimp only
  rw [cancelCommutingAux, htryT0]; dsimp only
  rw [cancelCommutingAux, htryH a2 [.toffoli a0 a1 a2 h02 h12, .h a0, .h a1, .h a0]]; dsimp only
  have hcommHT : gatesCommute (.h a2) (.toffoli a0 a1 a2 h02 h12) = false := by
    simp [gatesCommute, gateTouches]
  have hcommHX : gatesCommute (.h a2) (.x a2) = false := by
    simp [gatesCommute, gateTouches]
  rw [cancelCommutingAux_repeatHTBlock a0 a1 a2 h02 h12 (2 * k + 1) (.h a2)
    [.toffoli a0 a1 a2 h02 h12, .h a0, .h a1, .h a0] rfl hcommHT rfl hcommHX]
  simp [List.reverse_cons, a0, a1, a2]

private theorem elimHCNOTH_repeatHTBlock_x {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, elimHCNOTH (repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
      repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]
  | 0 => by simp [repeatHTBlock, elimHCNOTH]
  | k + 1 => by
    simp only [repeatHTBlock, List.cons_append, List.nil_append]
    cases k with
    | zero =>
      simp [repeatHTBlock, elimHCNOTH]
    | succ k' =>
      cases k' with
      | zero =>
        simp [repeatHTBlock, elimHCNOTH, matchHCNOTH]
      | succ k'' =>
        simp only [repeatHTBlock, List.cons_append, List.nil_append]
        rw [elimHCNOTH]; dsimp only [matchHCNOTH]
        rw [elimHCNOTH]; dsimp only [matchHCNOTH]
        have ih := elimHCNOTH_repeatHTBlock_x a0 a1 a2 h02 h12 (k'' + 2)
        simp only [repeatHTBlock, List.cons_append, List.nil_append] at ih
        rw [ih]

private theorem slideCancelHOut_repeatHTBlock_x {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, slideCancelHOut a2 (repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
      repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]
  | 0 => by simp [repeatHTBlock, slideCancelHOut]
  | k + 1 => by
    simp only [repeatHTBlock, List.cons_append, List.nil_append]
    rw [slideCancelHOut]
    have hstep : slideCancelHOut a2 (.h a2 :: (repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2])) =
        .h a2 :: slideCancelHOut a2 (repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]) := by
      cases k with
      | zero =>
        simp only [repeatHTBlock, List.nil_append]
        rw [slideCancelHOut]
        have hsp : splitFirstTouching a2 ([.x a2] : List (QGate m)) = some ([], .x a2, []) := by
          simp [splitFirstTouching, touchesGate]
        rw [hsp]
      | succ k' =>
        rw [slideCancelHOut]
        have hsp : splitFirstTouching a2 (repeatHTBlock a0 a1 a2 h02 h12 (k' + 1) ++ [.x a2]) =
            some ([], .toffoli a0 a1 a2 h02 h12, .h a2 :: (repeatHTBlock a0 a1 a2 h02 h12 k' ++ [.x a2])) := by
          simp [repeatHTBlock, splitFirstTouching, touchesGate]
        rw [hsp]
    rw [hstep, slideCancelHOut_repeatHTBlock_x a0 a1 a2 h02 h12 k]

private theorem stripTrailing_repeatHTBlock_x {m : Nat} (a0 a1 a2 : Fin m)
    (_h02 : a0 ≠ a2) (_h12 : a1 ≠ a2) (gs : List (QGate m)) :
    stripTrailing a2 (gs ++ [.x a2]) = gs ++ [.x a2] := by
  unfold stripTrailing
  rw [List.reverse_append]
  simp [dropLeadingNe, QGate.target]

private theorem pruneBackwardConeAux_repeatHTBlock_x {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ (k : Nat) (live : Fin m → Bool),
      live a2 = true →
      let r := pruneBackwardConeAux (repeatHTBlock a0 a1 a2 h02 h12 (k + 1) ++ [.x a2]) live
      r.1 = repeatHTBlock a0 a1 a2 h02 h12 (k + 1) ++ [.x a2] ∧
      r.2 a0 = true ∧ r.2 a1 = true ∧ r.2 a2 = true
  | 0, live, hl2 => by
    simp only [repeatHTBlock, List.nil_append, List.cons_append]
    have hstep : pruneBackwardConeAux [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2] live =
        ([QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2],
         addTouched (QGate.toffoli a0 a1 a2 h02 h12)
           (addTouched (QGate.h a2) (addTouched (QGate.x a2) live))) := by
      simp [pruneBackwardConeAux, gateTouchesLive, addTouched, gateTouches, hl2]
    rw [hstep]
    refine ⟨rfl, by simp [addTouched, gateTouches], by simp [addTouched, gateTouches], by simp [addTouched, gateTouches]⟩
  | k + 1, live, hl2 => by
    have ih := pruneBackwardConeAux_repeatHTBlock_x a0 a1 a2 h02 h12 k live hl2
    simp only [repeatHTBlock, List.cons_append, List.nil_append] at ih ⊢
    set tail := QGate.toffoli a0 a1 a2 h02 h12 :: QGate.h a2 :: (repeatHTBlock a0 a1 a2 h02 h12 k ++ [QGate.x a2])
    have hstep2 : pruneBackwardConeAux (QGate.h a2 :: tail) live =
        (QGate.h a2 :: tail, addTouched (QGate.h a2) (pruneBackwardConeAux tail live).2) := by
      rw [pruneBackwardConeAux]; simp [gateTouchesLive, ih.1, ih.2.2.2]
    have hstep1 : pruneBackwardConeAux (QGate.toffoli a0 a1 a2 h02 h12 :: QGate.h a2 :: tail) live =
        (QGate.toffoli a0 a1 a2 h02 h12 :: QGate.h a2 :: tail,
         addTouched (QGate.toffoli a0 a1 a2 h02 h12) (addTouched (QGate.h a2) (pruneBackwardConeAux tail live).2)) := by
      rw [pruneBackwardConeAux, hstep2]; simp [gateTouchesLive, addTouched, gateTouches]
    rw [hstep1]
    refine ⟨rfl, by simp [addTouched, gateTouches], by simp [addTouched, gateTouches], by simp [addTouched, gateTouches]⟩

/-- The surviving normal form of `coneCascadeWitnessFamily n` under `normalizeConeH`,
    `normalizeConeHT`, `normalizeConeBasisHT`, and `normalizeConeCommute`. -/
def reducedCascadeWitness (n : Nat) : QuantumCircuit n :=
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
  let h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
  { ancillas := 3
    gates := [.h a1] ++ repeatHTBlock a0 a1 a2 h02 h12 (2 * n) ++ [.x a2]
    output := a2 }

theorem reducedCascadeWitness_counts (n : Nat) :
    hCount (reducedCascadeWitness n).gates = 2 * n + 1 ∧
    toffoliCount (reducedCascadeWitness n).gates = 2 * n ∧
    postHToffoliCount (reducedCascadeWitness n) = 2 * n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
  let h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
  obtain ⟨hh, ht, _⟩ := repeatHTBlock_counts a0 a1 a2 h02 h12 (2 * n)
  refine ⟨?_, ?_, ?_⟩
  · show hCount ([.h a1] ++ repeatHTBlock a0 a1 a2 h02 h12 (2 * n) ++ [.x a2]) = 2 * n + 1
    rw [hCount_append_local, hCount_append_local, hh]; simp [hCount]; omega
  · show toffoliCount ([.h a1] ++ repeatHTBlock a0 a1 a2 h02 h12 (2 * n) ++ [.x a2]) = 2 * n
    rw [toffoliCount_append_local, toffoliCount_append_local, ht]; simp [toffoliCount]
  · unfold postHToffoliCount
    show toffoliCount (splitAtFirstH ([.h a1] ++ repeatHTBlock a0 a1 a2 h02 h12 (2 * n) ++ [.x a2])).2 = 2 * n
    simp only [List.cons_append, List.nil_append, splitAtFirstH, toffoliCount]
    rw [toffoliCount_append_local, ht]; simp [toffoliCount]

theorem reduceH_coneCascadeWitnessFamily_succ (k : Nat) :
    reduceH (coneCascadeWitnessFamily (k + 1)) = reducedCascadeWitness (k + 1) := by
  let n := k + 1
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
  let h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
  let h01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
  unfold reduceH reduceHGates coneCascadeWitnessFamily reducedCascadeWitness
  dsimp only
  congr 1
  have h2n : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  have he : elimHCNOTH ([.h a0, .h a1, .h a0] ++ repeatHTBlock a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2]) =
      [.h a0, .h a1, .h a0] ++ repeatHTBlock a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2] := by
    rw [h2n]
    simp only [List.cons_append, List.nil_append, repeatHTBlock]
    rw [elimHCNOTH]; dsimp only [matchHCNOTH]
    rw [elimHCNOTH]; dsimp only [matchHCNOTH]
    rw [elimHCNOTH]; dsimp only [matchHCNOTH]
    have hrest := elimHCNOTH_repeatHTBlock_x a0 a1 a2 h02 h12 ((2 * k + 1) + 1)
    simp only [repeatHTBlock, List.cons_append, List.nil_append] at hrest
    rw [hrest]
  rw [he]
  have hs : slideCancelHOut a2 ([.h a0, .h a1, .h a0] ++ repeatHTBlock a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2]) =
      [.h a1] ++ repeatHTBlock a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2] := by
    rw [h2n]
    simp only [List.cons_append, List.nil_append]
    rw [slideCancelHOut]
    have hsp0 : splitFirstTouching a0 (.h a1 :: .h a0 :: (repeatHTBlock a0 a1 a2 h02 h12 ((2 * k + 1) + 1) ++ [.x a2])) =
        some ([.h a1], .h a0, repeatHTBlock a0 a1 a2 h02 h12 ((2 * k + 1) + 1) ++ [.x a2]) := by
      simp [splitFirstTouching, touchesGate, h01.symm]
    rw [hsp0]
    simp only [List.cons_append, List.nil_append]
    rw [slideCancelHOut]
    have hsp1 : splitFirstTouching a1 (repeatHTBlock a0 a1 a2 h02 h12 ((2 * k + 1) + 1) ++ [.x a2]) =
        some ([], .toffoli a0 a1 a2 h02 h12, .h a2 :: (repeatHTBlock a0 a1 a2 h02 h12 (2 * k + 1) ++ [.x a2])) := by
      simp [repeatHTBlock, splitFirstTouching, touchesGate]
    rw [hsp1]
    rw [slideCancelHOut_repeatHTBlock_x a0 a1 a2 h02 h12 ((2 * k + 1) + 1)]
  rw [hs]
  exact stripTrailing_repeatHTBlock_x a0 a1 a2 h02 h12 ([.h a1] ++ repeatHTBlock a0 a1 a2 h02 h12 (2 * (k + 1)))

theorem pruneBackwardCone_reducedCascadeWitness_succ (k : Nat) :
    pruneBackwardCone (reducedCascadeWitness (k + 1)) = reducedCascadeWitness (k + 1) := by
  let n := k + 1
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
  let h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
  unfold pruneBackwardCone pruneBackwardConeGates reducedCascadeWitness
  dsimp only
  congr 1
  have h2n : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h2n]
  simp only [List.cons_append, List.nil_append]
  have htail := pruneBackwardConeAux_repeatHTBlock_x a0 a1 a2 h02 h12 (2 * k + 1)
    (fun q : Fin (n + 3) => decide (q = a2)) (by simp)
  dsimp only at htail
  rw [pruneBackwardConeAux]
  change (if gateTouchesLive (.h a1) (pruneBackwardConeAux (repeatHTBlock a0 a1 a2 h02 h12 (2 * k + 1 + 1) ++ [.x a2])
      (fun q : Fin (n + 3) => decide (q = a2))).2 then
    (.h a1 :: (pruneBackwardConeAux (repeatHTBlock a0 a1 a2 h02 h12 (2 * k + 1 + 1) ++ [.x a2])
      (fun q : Fin (n + 3) => decide (q = a2))).1,
     addTouched (.h a1) (pruneBackwardConeAux (repeatHTBlock a0 a1 a2 h02 h12 (2 * k + 1 + 1) ++ [.x a2])
      (fun q : Fin (n + 3) => decide (q = a2))).2)
  else pruneBackwardConeAux (repeatHTBlock a0 a1 a2 h02 h12 (2 * k + 1 + 1) ++ [.x a2])
      (fun q : Fin (n + 3) => decide (q = a2))).1 =
    .h a1 :: (repeatHTBlock a0 a1 a2 h02 h12 (2 * k + 1 + 1) ++ [.x a2])
  simp [gateTouchesLive, htail.1, htail.2.2.1]

theorem normalizeConeH_coneCascadeWitnessFamily_succ (k : Nat) :
    normalizeConeH (coneCascadeWitnessFamily (k + 1)) = reducedCascadeWitness (k + 1) := by
  unfold normalizeConeH
  rw [reduceH_coneCascadeWitnessFamily_succ k, pruneBackwardCone_reducedCascadeWitness_succ k]

theorem normalizeConeHT_coneCascadeWitnessFamily_succ (k : Nat) :
    normalizeConeHT (coneCascadeWitnessFamily (k + 1)) = reducedCascadeWitness (k + 1) := by
  let n := k + 1
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
  let h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
  let h01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
  unfold normalizeConeHT reduceHT
  have helim : elimZeroCtrl (initZeroMask (k + 1) (coneCascadeWitnessFamily (k + 1)).ancillas)
      (coneCascadeWitnessFamily (k + 1)).gates = (coneCascadeWitnessFamily (k + 1)).gates := by
    unfold coneCascadeWitnessFamily
    dsimp only
    simp only [List.cons_append, List.nil_append, elimZeroCtrl]
    let z1 := clearMask (clearMask (clearMask (initZeroMask n 3) a0) a1) a0
    have h0 : z1 a0 = false := by simp [z1, clearMask]
    have h1 : z1 a1 = false := by simp [z1, clearMask, h01.symm]
    exact congrArg (fun l => .h a0 :: .h a1 :: .h a0 :: l)
      (elimZeroCtrl_repeatHTBlock_dirty a0 a1 a2 h02 h12 (2 * (k + 1)) z1 h0 h1)
  have hcan : cancelAdjT (coneCascadeWitnessFamily (k + 1)).gates = (coneCascadeWitnessFamily (k + 1)).gates := by
    unfold cancelAdjT coneCascadeWitnessFamily
    dsimp only
    simp only [List.cons_append, List.nil_append, cancelAdjTAux]
    change cancelAdjTAux [.h a0, .h a1, .h a0] (repeatHTBlock a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2]) = _
    rw [cancelAdjTAux_repeatHTBlock a0 a1 a2 h02 h12 (2 * (k + 1)) (.h a0) [.h a1, .h a0] rfl rfl]
    rfl
  rw [helim, hcan]
  exact normalizeConeH_coneCascadeWitnessFamily_succ k

theorem normalizeConeBasisHT_coneCascadeWitnessFamily_succ (k : Nat) :
    normalizeConeBasisHT (coneCascadeWitnessFamily (k + 1)) = reducedCascadeWitness (k + 1) := by
  unfold normalizeConeBasisHT reduceBasisHT
  have hpb : (propBasis (coneCascadeWitnessFamily (k + 1))).gates = (coneCascadeWitnessFamily (k + 1)).gates := by
    have h := propBasis_coneCascadeWitnessFamily (k + 1)
    injection h
  have hcan : cancelAdjT (coneCascadeWitnessFamily (k + 1)).gates = (coneCascadeWitnessFamily (k + 1)).gates := by
    let n := k + 1
    let a0 : Fin (n + 3) := ⟨0, by omega⟩
    let a1 : Fin (n + 3) := ⟨1, by omega⟩
    let a2 : Fin (n + 3) := ⟨2, by omega⟩
    let h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
    let h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
    unfold cancelAdjT coneCascadeWitnessFamily
    dsimp only
    simp only [List.cons_append, List.nil_append, cancelAdjTAux]
    change cancelAdjTAux [.h a0, .h a1, .h a0] (repeatHTBlock a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2]) = _
    rw [cancelAdjTAux_repeatHTBlock a0 a1 a2 h02 h12 (2 * (k + 1)) (.h a0) [.h a1, .h a0] rfl rfl]
    rfl
  rw [hpb, hcan]
  exact normalizeConeH_coneCascadeWitnessFamily_succ k

theorem normalizeConeCommute_coneCascadeWitnessFamily_succ (k : Nat) :
    normalizeConeCommute (coneCascadeWitnessFamily (k + 1)) = reducedCascadeWitness (k + 1) := by
  unfold normalizeConeCommute reduceCommuteBasisHT
  rw [propBasis_coneCascadeWitnessFamily (k + 1),
      cancelCommuting_coneCascadeWitnessFamily_succ k,
      reduceH_coneCascadeWitnessFamily_succ k,
      pruneBackwardCone_reducedCascadeWitness_succ k]

/-! ### Complete Collapse of `coneCascadeWitnessFamily` to `[.x a2]` under `normalizeConeCascade` -/

private theorem cancelCommutingAllAux_repeatHTBlock {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ (k : Nat) (top : QGate m) (acc : List (QGate m)),
      sameQGateAll top (.toffoli a0 a1 a2 h02 h12) = false →
      gatesCommute top (.toffoli a0 a1 a2 h02 h12) = false →
      sameQGateAll top (.x a2) = false →
      gatesCommute top (.x a2) = false →
      cancelCommutingAllAux (top :: acc) (repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
        (top :: acc).reverse ++ repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]
  | 0, top, acc, _, _, hx, hcx => by
    simp [repeatHTBlock, cancelCommutingAllAux, tryCancelCommAll, hx, hcx, List.reverse_cons, List.append_assoc]
  | k + 1, top, acc, ht, hct, _, _ => by
    have htryT : tryCancelCommAll (.toffoli a0 a1 a2 h02 h12) (top :: acc) = none := by
      simp [tryCancelCommAll, ht, hct]
    have htryH : tryCancelCommAll (.h a2) (.toffoli a0 a1 a2 h02 h12 :: top :: acc) = none := by
      simp [tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches]
    simp only [repeatHTBlock, List.cons_append, List.nil_append, cancelCommutingAllAux, htryT, htryH]
    have hcommHT : gatesCommute (.h a2) (.toffoli a0 a1 a2 h02 h12) = false := by
      simp [gatesCommute, gateTouches]
    have hcommHX : gatesCommute (.h a2) (.x a2) = false := by
      simp [gatesCommute, gateTouches]
    rw [cancelCommutingAllAux_repeatHTBlock a0 a1 a2 h02 h12 k (.h a2)
      (.toffoli a0 a1 a2 h02 h12 :: top :: acc) rfl hcommHT rfl hcommHX]
    simp [List.reverse_cons, List.append_assoc]

theorem cancelCommutingAll_coneCascadeWitnessFamily (n : Nat) :
    cancelCommutingAll (coneCascadeWitnessFamily n) = reducedCascadeWitness n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
  let h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
  let h01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
  unfold cancelCommutingAll cancelCommutingAllGates coneCascadeWitnessFamily reducedCascadeWitness
  dsimp only; congr 1
  simp only [List.cons_append, List.nil_append]
  have h1 : tryCancelCommAll (.h a0) [] = none := rfl
  have h2 : tryCancelCommAll (.h a1) [.h a0] = none := by
    simp [tryCancelCommAll, sameQGateAll, gatesCommute, h01]
  have h3 : tryCancelCommAll (.h a0) [.h a1, .h a0] = some [.h a1] := by
    simp [tryCancelCommAll, sameQGateAll, gatesCommute, h01.symm]
  rw [cancelCommutingAllAux, h1]; dsimp only
  rw [cancelCommutingAllAux, h2]; dsimp only
  rw [cancelCommutingAllAux, h3]; dsimp only
  cases n with
  | zero =>
    simp [repeatHTBlock, cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches, a1]
  | succ k =>
    have h2n : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2n, repeatHTBlock]
    simp only [List.cons_append, List.nil_append]
    have htryT0 : tryCancelCommAll (.toffoli a0 a1 a2 h02 h12) [.h a1] = none := by
      simp [tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches]
    have htryH0 : tryCancelCommAll (.h a2) [.toffoli a0 a1 a2 h02 h12, .h a1] = none := by
      simp [tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches]
    rw [cancelCommutingAllAux, htryT0]; dsimp only
    rw [cancelCommutingAllAux, htryH0]; dsimp only
    have hcommHT : gatesCommute (.h a2) (.toffoli a0 a1 a2 h02 h12) = false := by
      simp [gatesCommute, gateTouches]
    have hcommHX : gatesCommute (.h a2) (.x a2) = false := by
      simp [gatesCommute, gateTouches]
    rw [cancelCommutingAllAux_repeatHTBlock a0 a1 a2 h02 h12 (2 * k + 1) (.h a2)
      [.toffoli a0 a1 a2 h02 h12, .h a1] rfl hcommHT rfl hcommHX]
    simp [List.reverse_cons, a0, a1, a2]

private theorem propBasisGates_repeatHTBlock_zero {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ (k : Nat) (s : Fin m → WireState),
      s a0 = .zero →
      propBasisGates s (repeatHTBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
        List.replicate k (.h a2) ++ [.x a2]
  | 0, _, _ => rfl
  | k + 1, s, h0 => by
    simp only [repeatHTBlock, List.cons_append, List.nil_append, propBasisGates, h0]
    have h0' : dirtyState s a2 a0 = .zero := by simp [dirtyState, updState, h02, h0]
    rw [propBasisGates_repeatHTBlock_zero a0 a1 a2 h02 h12 k (dirtyState s a2) h0']
    rfl

private theorem cancelCommutingAllAux_evenH {m : Nat} (a1 a2 : Fin m) (h12 : a1 ≠ a2) :
    ∀ (k : Nat),
      cancelCommutingAllAux [.h a1] (List.replicate (2 * k) (.h a2) ++ [.x a2]) = [.h a1, .x a2]
  | 0 => by
    simp [cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches, h12]
  | k + 1 => by
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    change cancelCommutingAllAux [.h a1]
      (.h a2 :: .h a2 :: (List.replicate (2 * k) (.h a2) ++ [.x a2])) = [.h a1, .x a2]
    have h1 : tryCancelCommAll (.h a2) [.h a1] = none := by
      simp [tryCancelCommAll, sameQGateAll, gatesCommute, h12]
    have h2' : tryCancelCommAll (.h a2) [.h a2, .h a1] = some [.h a1] := by
      simp [tryCancelCommAll, sameQGateAll]
    rw [cancelCommutingAllAux, h1, cancelCommutingAllAux, h2']
    exact cancelCommutingAllAux_evenH a1 a2 h12 k

theorem normalizeConeCascade_coneCascadeWitnessFamily (n : Nat) :
    normalizeConeCascade (coneCascadeWitnessFamily n) =
      { ancillas := 3
        gates := [.x ⟨2, by omega⟩]
        output := ⟨2, by omega⟩ } := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
  let h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
  let h01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
  unfold normalizeConeCascade reduceCascade
  rw [propBasis_coneCascadeWitnessFamily n, cancelCommutingAll_coneCascadeWitnessFamily n]
  have hpb2 : propBasis (reducedCascadeWitness n) =
      { ancillas := 3
        gates := .h a1 :: (List.replicate (2 * n) (.h a2) ++ [.x a2])
        output := a2 } := by
    unfold propBasis reducedCascadeWitness
    dsimp only; congr 1
    simp only [List.cons_append, List.nil_append, propBasisGates]
    have h0 : dirtyState (initBasisMask n 3) a1 a0 = .zero := by
      simp [dirtyState, updState, initBasisMask, a0, a1]
    exact congrArg (fun l => .h a1 :: l)
      (propBasisGates_repeatHTBlock_zero a0 a1 a2 h02 h12 (2 * n) (dirtyState (initBasisMask n 3) a1) h0)
  rw [hpb2]
  have hcc2 : cancelCommutingAll
      ({ ancillas := 3, gates := .h a1 :: (List.replicate (2 * n) (.h a2) ++ [.x a2]), output := a2 } : QuantumCircuit n) =
      { ancillas := 3, gates := [.h a1, .x a2], output := a2 } := by
    unfold cancelCommutingAll cancelCommutingAllGates
    dsimp only; congr 1
    simp only [cancelCommutingAllAux, tryCancelCommAll]
    exact cancelCommutingAllAux_evenH a1 a2 h12 n
  rw [hcc2]
  have hred : reduceH ({ ancillas := 3, gates := [.h a1, .x a2], output := a2 } : QuantumCircuit n) =
      { ancillas := 3, gates := [.x a2], output := a2 } := by
    unfold reduceH reduceHGates
    dsimp only; congr 1
    have he : elimHCNOTH [.h a1, .x a2] = [.h a1, .x a2] := by simp [elimHCNOTH]
    rw [he]
    have hs : slideCancelHOut a2 [.h a1, .x a2] = [.x a2] := by
      rw [slideCancelHOut]
      have hsp : splitFirstTouching a1 [.x a2] = none := by
        simp [splitFirstTouching, touchesGate, h12.symm]
      rw [hsp]
      have hne : (a1 == a2) = false := beq_false_of_ne h12
      simp [hne, slideCancelHOut]
    rw [hs]
    simp [stripTrailing, dropLeadingNe, QGate.target]
  rw [hred]
  unfold pruneBackwardCone pruneBackwardConeGates
  dsimp only
  congr 1

theorem normalizeConeCascade_coneCascadeWitnessFamily_postHToffoli (n : Nat) :
    postHToffoliCount (normalizeConeCascade (coneCascadeWitnessFamily n)) = 0 := by
  rw [normalizeConeCascade_coneCascadeWitnessFamily n]
  simp [postHToffoliCount, splitAtFirstH, toffoliCount]

theorem normalizeConeCascade_coneCascadeWitnessFamily_hCount (n : Nat) :
    hCount (normalizeConeCascade (coneCascadeWitnessFamily n)).gates = 0 := by
  rw [normalizeConeCascade_coneCascadeWitnessFamily n]
  simp [hCount]

/-! ### Exact Semantics, Poly Bounds & P-Uniformity of `coneCascadeWitnessFamily` -/

private theorem sumOver_zero_local : ∀ m, sumOver m (fun _ : Bits m => (0 : Nat)) = 0
  | 0 => rfl
  | m + 1 => by simp [sumOver, sumOver_zero_local m]

private theorem sumOver_indicator_local {m : Nat} (s : Bits m) (P : Bits m → Bool) :
    sumOver m (fun bs => if bs = s then (if P bs then 1 else 0) else 0) =
      if P s then 1 else 0 := by
  induction m with
  | zero =>
    cases s
    simp [sumOver]
  | succ m ih =>
    cases s with
    | cons b rest =>
      simp only [sumOver]
      cases b
      · have htrue : sumOver m (fun bs =>
            if Bits.cons true bs = Bits.cons false rest then (if P (Bits.cons true bs) then 1 else 0) else 0) = 0 := by
          have hc : sumOver m (fun bs =>
              if Bits.cons true bs = Bits.cons false rest then (if P (Bits.cons true bs) then 1 else 0) else 0) =
              sumOver m (fun _ : Bits m => (0 : Nat)) := sumOver_congr (fun bs => by simp)
          rw [hc, sumOver_zero_local]
        rw [htrue, Nat.add_zero]
        have hfalse : sumOver m (fun bs =>
            if Bits.cons false bs = Bits.cons false rest then (if P (Bits.cons false bs) then 1 else 0) else 0) =
            sumOver m (fun bs => if bs = rest then (if P (Bits.cons false bs) then 1 else 0) else 0) := by
          apply sumOver_congr; intro bs; simp
        rw [hfalse, ih rest (fun bs => P (Bits.cons false bs))]
      · have hfalse : sumOver m (fun bs =>
            if Bits.cons false bs = Bits.cons true rest then (if P (Bits.cons false bs) then 1 else 0) else 0) = 0 := by
          have hc : sumOver m (fun bs =>
              if Bits.cons false bs = Bits.cons true rest then (if P (Bits.cons false bs) then 1 else 0) else 0) =
              sumOver m (fun _ : Bits m => (0 : Nat)) := sumOver_congr (fun bs => by simp)
          rw [hc, sumOver_zero_local]
        rw [hfalse, Nat.zero_add]
        have htrue : sumOver m (fun bs =>
            if Bits.cons true bs = Bits.cons true rest then (if P (Bits.cons true bs) then 1 else 0) else 0) =
            sumOver m (fun bs => if bs = rest then (if P (Bits.cons true bs) then 1 else 0) else 0) := by
          apply sumOver_congr; intro bs; simp
        rw [htrue, ih rest (fun bs => P (Bits.cons true bs))]

theorem coneCascadeWitnessFamily_decides :
    DecidesQuantum coneCascadeWitnessFamily coneCascadeWitnessLang := by
  intro x
  let n := x.length
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have hiff := normalizeConeCascade_accepts_iff (coneCascadeWitnessFamily n) (Bits.ofList x)
  constructor
  · intro _
    apply hiff.1.mp
    rw [normalizeConeCascade_coneCascadeWitnessFamily n]
    show accepts (applyQGate (.x a2) (basisState ((Bits.ofList x).padZeros 3))) a2
    unfold accepts acceptWeight
    have hH : (applyQGate (.x a2) (basisState ((Bits.ofList x).padZeros 3))).hadamards = 0 := rfl
    rw [hH]
    let s0 : Bits (n + 3) := (Bits.ofList x).padZeros 3
    have hget0 : s0.get a2 = false := by
      have h := LHC.Bits.get_padZeros (Bits.ofList x) 3 2 (by omega)
      simpa [s0, a2] using h
    have hget1 : (s0.flip a2).get a2 = true := by
      rw [LHC.Bits.get_flip]; simp [hget0]
    have hsum : sumOver (n + 3) (fun bs =>
        if bs.get a2 then ((applyQGate (.x a2) (basisState s0)).amp bs).natAbs ^ 2 else 0) = 1 := by
      have hcongr : sumOver (n + 3) (fun bs =>
          if bs.get a2 then ((applyQGate (.x a2) (basisState s0)).amp bs).natAbs ^ 2 else 0) =
          sumOver (n + 3) (fun bs => if bs = s0.flip a2 then (if bs.get a2 then 1 else 0) else 0) := by
        apply sumOver_congr; intro bs
        simp only [applyQGate, basisState]
        have hflip : (bs.flip a2 = s0) ↔ (bs = s0.flip a2) := by
          constructor
          · intro h; rw [← h, Bits.flip_flip]
          · intro h; rw [h, Bits.flip_flip]
        by_cases hb : bs = s0.flip a2
        · subst hb; simp [Bits.flip_flip]
        · have hb' : bs.flip a2 ≠ s0 := fun h => hb (hflip.mp h)
          simp [hb, hb']
      rw [hcongr, sumOver_indicator_local (s0.flip a2) (fun bs => bs.get a2), hget1]
      rfl
    rw [hsum]
    decide
  · intro hNot; exact False.elim (hNot trivial)

theorem coneCascadeWitnessFamily_anc_poly :
    PolyBounded (fun n => (coneCascadeWitnessFamily n).ancillas) :=
  PolyBounded.const 3

theorem coneCascadeWitnessFamily_gates_poly :
    PolyBounded (fun n => (coneCascadeWitnessFamily n).gates.length) := by
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  refine PolyBounded.mono (fun n => ?_) (PolyBounded.add (PolyBounded.scale 4 hn) (PolyBounded.const 4))
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
  let h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
  have hl := (repeatHTBlock_counts a0 a1 a2 h02 h12 (2 * n)).2.2
  simp only [coneCascadeWitnessFamily, List.length_append, List.length_cons, List.length_nil]
  change 3 + (repeatHTBlock a0 a1 a2 h02 h12 (2 * n)).length + 1 ≤ 4 * n + 4
  rw [hl]; omega

/-- Direct polynomial-time RM emitter for `coneCascadeWitnessFamily`. -/
def coneCascadeWitnessEmitter : Stmt NR :=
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
    .seq emitT012 (emitH 2)
  let emit2Blocks : Stmt NR :=
    .seq emitBlock emitBlock
  .seq (emitConst 3)
    (.seq (.emit .sep)
      (.seq (emitConst 2)
        (.seq (.emit .sep)
          (.seq (emitH 0)
            (.seq (emitH 1)
              (.seq (emitH 0)
                (.seq (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) emit2Blocks)) (emitX 2))))))))

theorem coneCascadeWitnessFamily_pUniform : PUniformQuantum coneCascadeWitnessFamily := by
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
    .seq emitT012 (emitH 2)
  let emit2Blocks : Stmt NR :=
    .seq emitBlock emitBlock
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
      Runs (k := NR) [] emitBlock ρ p ρ p (cb 10 1600 2)
        (encodeQuantumGates ([.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), .h ⟨2, by omega⟩] : List (QGate (n + 3)))) := by
    intro n ρ p hc htmp
    have r1 := hEmitT n ρ p hc htmp
    have r2 := hEmitH n 2 (by omega) (by omega) ρ p hc htmp
    have hall := r1.seq r2
    have hout : encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 3)) ++
        encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) =
        encodeQuantumGates ([.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), .h ⟨2, by omega⟩] : List (QGate (n + 3))) := by
      simp [encodeQuantumGates]
    rw [hout] at hall
    exact hall.mono (by unfold cb; decide)
  have hLoop : ∀ (n k : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 → ρ (0 : Rg) = k →
      Runs (k := NR) [] (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) emit2Blocks))
        ρ p (setR ρ (0 : Rg) 0) p (k * (cb 10 3500 2 + 10) + 2)
        (encodeQuantumGates (repeatHTBlock (⟨0, by omega⟩ : Fin (n + 3)) ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (2 * k))) := by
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
      have rBody := (rDec.seq (rB1.seq rB2)).mono (C' := cb 10 3500 2) (by unfold cb; decide)
      have rRest := ih ρd p hcd htmpd (by simp [ρd])
      simp only [ρd, setR_setR] at rRest
      obtain ⟨c1, hc1, he1⟩ := rBody
      obtain ⟨c2, hc2, he2⟩ := rRest
      refine ⟨c1 + c2 + 4, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · have hcomb := Exec.whileS hnz he1 he2
        simp only [List.nil_append] at hcomb
        have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        have hout :
            (encodeQuantumGates ([.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), .h ⟨2, by omega⟩] : List (QGate (n + 3))) ++
             encodeQuantumGates ([.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), .h ⟨2, by omega⟩] : List (QGate (n + 3)))) ++
            encodeQuantumGates (repeatHTBlock (⟨0, by omega⟩ : Fin (n + 3)) ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (2 * k)) =
            encodeQuantumGates (repeatHTBlock (⟨0, by omega⟩ : Fin (n + 3)) ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (2 * (k + 1))) := by
          rw [h2k]; simp [repeatHTBlock, encodeQuantumGates, List.append_assoc]
        rw [hout] at hcomb; exact hcomb
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hcost : PolyBounded (fun n => n * (cb 10 3500 2 + 10) + cb 10 3000 2) :=
    PolyBounded.add
      (PolyBounded.mul hn (PolyBounded.const (cb 10 3500 2 + 10)))
      (PolyBounded.const (cb 10 3000 2))
  unfold PUniformQuantum
  refine polyTime_compose polyTimeComputable_nil coneCascadeWitnessEmitter
    (fun n => encodeQuantumCircuit (coneCascadeWitnessFamily n))
    (fun n => n * (cb 10 3500 2 + 10) + cb 10 3000 2) hcost ?_
  intro n
  have hc0 : Clean (regs0 NR n) := regs0_clean n
  have htmp0 : regs0 NR n rCTmp = 0 := regs0_ne_zero n rCTmp (by decide)
  have r1 := hEmitConst 3 (regs0 NR n) 0 hc0 htmp0 (by omega)
  have r2 : Runs (k := NR) [] (.emit .sep) (regs0 NR n) 0 (regs0 NR n) 0 1 [.sep] := Runs.emit .sep _ 0
  have r3 := hEmitConst 2 (regs0 NR n) 0 hc0 htmp0 (by omega)
  have r4 : Runs (k := NR) [] (.emit .sep) (regs0 NR n) 0 (regs0 NR n) 0 1 [.sep] := Runs.emit .sep _ 0
  have rH0 := hEmitH n 0 (by omega) (by omega) (regs0 NR n) 0 hc0 htmp0
  have rH1 := hEmitH n 1 (by omega) (by omega) (regs0 NR n) 0 hc0 htmp0
  have rH0b := hEmitH n 0 (by omega) (by omega) (regs0 NR n) 0 hc0 htmp0
  have r5 := hLoop n n (regs0 NR n) 0 hc0 htmp0 (by simp [regs0])
  let ρe := setR (regs0 NR n) (0 : Rg) 0
  have hce : Clean ρe := hc0.setR (0 : Rg) (by decide) 0
  have htmpe : ρe rCTmp = 0 := by dsimp [ρe]; simp [setR_eq_ite]; exact htmp0
  have rX2 := hEmitX n 2 (by omega) (by omega) ρe 0 hce htmpe
  have hall := r1.seq (r2.seq (r3.seq (r4.seq (rH0.seq (rH1.seq (rH0b.seq (r5.seq rX2)))))))
  obtain ⟨c, hc, he⟩ := hall
  refine ⟨ρe, 0, c, ?_, ?_⟩
  · have hconst : cb 10 300 2 + (1 + (cb 10 300 2 + (1 + (cb 10 400 2 + (cb 10 400 2 + (cb 10 400 2 + (2 + cb 10 400 2))))))) ≤
        cb 10 3000 2 := by unfold cb; decide
    omega
  · have hout : encodeNat 3 ++ ([.sep] ++ (encodeNat 2 ++ ([.sep] ++
        (encodeQuantumGate (.h ⟨0, by omega⟩ : QGate (n + 3)) ++
         (encodeQuantumGate (.h ⟨1, by omega⟩ : QGate (n + 3)) ++
          (encodeQuantumGate (.h ⟨0, by omega⟩ : QGate (n + 3)) ++
           (encodeQuantumGates (repeatHTBlock (⟨0, by omega⟩ : Fin (n + 3)) ⟨1, by omega⟩ ⟨2, by omega⟩
             (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (2 * n)) ++
            encodeQuantumGate (.x ⟨2, by omega⟩ : QGate (n + 3))))))))) =
        encodeQuantumCircuit (coneCascadeWitnessFamily n) := by
      simp [encodeQuantumCircuit, encodeHeader, coneCascadeWitnessFamily, encodeQuantumGates_append,
        encodeQuantumGates, List.append_assoc]
    rw [hout] at he; exact he

/-- **HEADLINE STRICT-SEPARATION THEOREM (PROVED, ZERO `sorry`).**
    `normalizeConeCascade` strictly dominates all prior verified normalizers
    (`LogHadamard`, `LogToffoli`, `SplitLogToffoli`, `normalizeConeH`,
    `normalizeConeHT`, `normalizeConeBasisHT`, AND `normalizeConeCommute`)
    simultaneously on the explicit P-uniform poly-size family `coneCascadeWitnessFamily`,
    collapsing it to `0` Toffolis and `0` Hadamards and placing its language in `UniformP`. -/
theorem coneCascadeWitnessFamily_strict_separation :
    PUniformQuantum coneCascadeWitnessFamily ∧
    PolyBounded (fun n => (coneCascadeWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (coneCascadeWitnessFamily n).gates.length) ∧
    DecidesQuantum coneCascadeWitnessFamily coneCascadeWitnessLang ∧
    ¬ LogHadamard coneCascadeWitnessFamily ∧
    ¬ LogToffoli coneCascadeWitnessFamily ∧
    ¬ SplitLogToffoli coneCascadeWitnessFamily ∧
    ¬ LogHadamard (fun n => normalizeConeH (coneCascadeWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeH (coneCascadeWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeHT (coneCascadeWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeHT (coneCascadeWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeBasisHT (coneCascadeWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeBasisHT (coneCascadeWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeCommute (coneCascadeWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeCommute (coneCascadeWitnessFamily n)) ∧
    SplitLogToffoli (fun n => normalizeConeCascade (coneCascadeWitnessFamily n)) ∧
    LogHadamard (fun n => normalizeConeCascade (coneCascadeWitnessFamily n)) ∧
    UniformP coneCascadeWitnessLang := by
  have hNoLog : ∀ (g : Nat → Nat), (∀ n, 1 ≤ n → 2 * n ≤ g n) →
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
  have hNotLogH : ¬ LogHadamard coneCascadeWitnessFamily :=
    hNoLog (fun n => hCount (coneCascadeWitnessFamily n).gates) (fun n _ => by
      have := (coneCascadeWitnessFamily_counts n).1; omega)
  have hNotLogT : ¬ LogToffoli coneCascadeWitnessFamily :=
    hNoLog (fun n => toffoliCount (coneCascadeWitnessFamily n).gates) (fun n _ => by
      have := (coneCascadeWitnessFamily_counts n).2.1; omega)
  have hNotSplit : ¬ SplitLogToffoli coneCascadeWitnessFamily :=
    hNoLog (fun n => postHToffoliCount (coneCascadeWitnessFamily n)) (fun n _ => by
      have := (coneCascadeWitnessFamily_counts n).2.2; omega)
  have hNotConeH_LogH : ¬ LogHadamard (fun n => normalizeConeH (coneCascadeWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeH (coneCascadeWitnessFamily n)).gates) (fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        rw [normalizeConeH_coneCascadeWitnessFamily_succ k]
        have := (reducedCascadeWitness_counts (k + 1)).1; omega)
  have hNotConeH_Split : ¬ SplitLogToffoli (fun n => normalizeConeH (coneCascadeWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeH (coneCascadeWitnessFamily n))) (fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        rw [normalizeConeH_coneCascadeWitnessFamily_succ k]
        have := (reducedCascadeWitness_counts (k + 1)).2.2; omega)
  have hNotConeHT_LogH : ¬ LogHadamard (fun n => normalizeConeHT (coneCascadeWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeHT (coneCascadeWitnessFamily n)).gates) (fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        rw [normalizeConeHT_coneCascadeWitnessFamily_succ k]
        have := (reducedCascadeWitness_counts (k + 1)).1; omega)
  have hNotConeHT_Split : ¬ SplitLogToffoli (fun n => normalizeConeHT (coneCascadeWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeHT (coneCascadeWitnessFamily n))) (fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        rw [normalizeConeHT_coneCascadeWitnessFamily_succ k]
        have := (reducedCascadeWitness_counts (k + 1)).2.2; omega)
  have hNotConeBasis_LogH : ¬ LogHadamard (fun n => normalizeConeBasisHT (coneCascadeWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeBasisHT (coneCascadeWitnessFamily n)).gates) (fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        rw [normalizeConeBasisHT_coneCascadeWitnessFamily_succ k]
        have := (reducedCascadeWitness_counts (k + 1)).1; omega)
  have hNotConeBasis_Split : ¬ SplitLogToffoli (fun n => normalizeConeBasisHT (coneCascadeWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeBasisHT (coneCascadeWitnessFamily n))) (fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        rw [normalizeConeBasisHT_coneCascadeWitnessFamily_succ k]
        have := (reducedCascadeWitness_counts (k + 1)).2.2; omega)
  have hNotConeComm_LogH : ¬ LogHadamard (fun n => normalizeConeCommute (coneCascadeWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeCommute (coneCascadeWitnessFamily n)).gates) (fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        rw [normalizeConeCommute_coneCascadeWitnessFamily_succ k]
        have := (reducedCascadeWitness_counts (k + 1)).1; omega)
  have hNotConeComm_Split : ¬ SplitLogToffoli (fun n => normalizeConeCommute (coneCascadeWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeCommute (coneCascadeWitnessFamily n))) (fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        rw [normalizeConeCommute_coneCascadeWitnessFamily_succ k]
        have := (reducedCascadeWitness_counts (k + 1)).2.2; omega)
  have hCascSplit : SplitLogToffoli (fun n => normalizeConeCascade (coneCascadeWitnessFamily n)) :=
    ⟨0, 0, fun n => by rw [normalizeConeCascade_coneCascadeWitnessFamily_postHToffoli n]; omega⟩
  have hCascLogH : LogHadamard (fun n => normalizeConeCascade (coneCascadeWitnessFamily n)) :=
    ⟨0, 0, fun n => by rw [normalizeConeCascade_coneCascadeWitnessFamily_hCount n]; omega⟩
  have hInP : UniformP coneCascadeWitnessLang :=
    normalizeConeCascade_splitLogToffoli_in_uniformP
      coneCascadeWitnessFamily_pUniform
      coneCascadeWitnessFamily_anc_poly
      coneCascadeWitnessFamily_gates_poly
      coneCascadeWitnessFamily_decides
      hCascSplit
  exact ⟨coneCascadeWitnessFamily_pUniform, coneCascadeWitnessFamily_anc_poly,
    coneCascadeWitnessFamily_gates_poly, coneCascadeWitnessFamily_decides,
    hNotLogH, hNotLogT, hNotSplit,
    hNotConeH_LogH, hNotConeH_Split,
    hNotConeHT_LogH, hNotConeHT_Split,
    hNotConeBasis_LogH, hNotConeBasis_Split,
    hNotConeComm_LogH, hNotConeComm_Split,
    hCascSplit, hCascLogH, hInP⟩

/-! ## 6. Tightened Irreducible Open Residual: `NormalizedConeCascadeCoreCompressionOpen` -/

/-- **TIGHTEST IRREDUCIBLE OPEN RESIDUAL.**
    Every P-uniform poly-size quantum family whose `normalizeConeCascade` normal form
    still fails BOTH `SplitLogToffoli` and `LogHadamard` can be compressed to a
    P-uniform poly-size `SplitLogToffoli` family deciding the same language. -/
def NormalizedConeCascadeCoreCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ SplitLogToffoli (fun n => normalizeConeCascade (f n)) →
    ¬ LogHadamard (fun n => normalizeConeCascade (f n)) →
    ∃ g : QuantumFamily,
      PUniformQuantum g ∧
      PolyBounded (fun n => (g n).ancillas) ∧
      PolyBounded (fun n => (g n).gates.length) ∧
      DecidesQuantum g L ∧
      SplitLogToffoli g

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeCascadeCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen`. -/
theorem normalizedConeCascadeCoreCompression_iff_interleavedInterference :
    NormalizedConeCascadeCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec
    by_cases hSplit : SplitLogToffoli (fun n => normalizeConeCascade (f n))
    · exact ⟨fun n => normalizeConeCascade (f n),
        normalizeConeCascade_pUniform f hunif hanc hsz,
        hanc,
        PolyBounded.mono (fun n => normalizeConeCascade_gates_le (f n)) hsz,
        normalizeConeCascade_decides hdec,
        hSplit⟩
    · by_cases hLogH : LogHadamard (fun n => normalizeConeCascade (f n))
      · have hInP : UniformP L :=
          normalizeConeCascade_logH_in_uniformP hunif hanc hsz hdec hLogH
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
    `NormalizedConeCascadeCoreCompressionOpen ↔ NormalizedConeCommuteCoreCompressionOpen`. -/
theorem normalizedConeCascadeCoreCompression_iff_normalizedConeCommuteCoreCompression :
    NormalizedConeCascadeCoreCompressionOpen ↔ NormalizedConeCommuteCoreCompressionOpen :=
  normalizedConeCascadeCoreCompression_iff_interleavedInterference.trans
    normalizedConeCommuteCoreCompression_iff_interleavedInterference.symm

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeCascadeCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem normalizedConeCascadeCoreCompression_iff_P_eq_BQP :
    NormalizedConeCascadeCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  normalizedConeCascadeCoreCompression_iff_interleavedInterference.trans
    interleavedInterferenceCompression_iff_P_eq_BQP

end CascadeUniform
end PvsBQP
