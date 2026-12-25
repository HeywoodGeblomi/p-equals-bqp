import ReduceHUniformCore

/-!
# Pass 2: `slideCancelHOut` preserves `PUniformQuantum`

Key structural theorem (`slideCancelHOut_eq_filterSlide`):
For every circuit, `slideCancelHOut out gs` keeps each gate `g` at index `i` iff:
- `g` is not an `H` gate, OR
- `g = .h w`, the number of `H w` gates since the last non-`H` gate touching `w` before `i` is
  even (`parityFold w false (gs.take i) = false`), AND either the first gate touching `w` after `i`
  is a non-`H` gate (`nextTouch w (gs.drop (i + 1)) = 2`), or no gate touches `w` after `i` and
  `w = out` (`nextTouch w (gs.drop (i + 1)) = 0 ∧ w = out`).

This reduces `slideCancelHOut` to a `forN` loop over `i < gs.length`, each iteration doing at most
two `scan` passes over `encodeQuantumCircuit c` (polynomial cost `cb B C 4`).
-/

namespace PvsBQP
namespace ReduceHUniform

open RM SparseHadamardAttack

/-! ## Pure local characterization of `slideCancelHOut` -/

def slideCancelHOutCircuit {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n where
  ancillas := c.ancillas
  gates := slideCancelHOut c.output c.gates
  output := c.output

def parityStep {m : Nat} (w : Fin m) (b : Bool) (g : QGate m) : Bool :=
  match g with
  | .h t => if t == w then !b else b
  | _ => if touchesGate g w then false else b

def parityFold {m : Nat} (w : Fin m) (b : Bool) : List (QGate m) → Bool
  | [] => b
  | g :: gs => parityFold w (parityStep w b g) gs

theorem parityFold_append {m : Nat} (w : Fin m) (b : Bool) (xs ys : List (QGate m)) :
    parityFold w b (xs ++ ys) = parityFold w (parityFold w b xs) ys := by
  induction xs generalizing b with
  | nil => rfl
  | cons g xs ih => simp only [List.cons_append, parityFold]; exact ih _

theorem parityStep_of_disj {m : Nat} (w : Fin m) (b : Bool) (g : QGate m)
    (h : touchesGate g w = false) : parityStep w b g = b := by
  cases g <;> simp only [touchesGate, parityStep] at h ⊢ <;> simp [h]

theorem parityFold_of_disj {m : Nat} (w : Fin m) (b : Bool) (xs : List (QGate m))
    (h : ∀ g ∈ xs, touchesGate g w = false) : parityFold w b xs = b := by
  induction xs generalizing b with
  | nil => rfl
  | cons g xs ih =>
    simp only [parityFold]
    rw [parityStep_of_disj w b g (h g (List.mem_cons_self ..))]
    exact ih b (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

def nextTouch {m : Nat} (w : Fin m) : List (QGate m) → Nat
  | [] => 0
  | g :: gs =>
    if touchesGate g w then
      match g with
      | .h _ => 1
      | _ => 2
    else nextTouch w gs

theorem nextTouch_of_disj_append {m : Nat} (w : Fin m) (pre suf : List (QGate m))
    (h : ∀ g ∈ pre, touchesGate g w = false) :
    nextTouch w (pre ++ suf) = nextTouch w suf := by
  induction pre with
  | nil => rfl
  | cons g pre ih =>
    simp only [List.cons_append, nextTouch, h g (List.mem_cons_self ..)]
    exact ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

theorem nextTouch_of_all_disj {m : Nat} (w : Fin m) (gs : List (QGate m))
    (h : ∀ g ∈ gs, touchesGate g w = false) : nextTouch w gs = 0 := by
  have := nextTouch_of_disj_append w gs [] h
  simpa [nextTouch] using this

theorem nextTouch_drop_disj {m : Nat} (w : Fin m) (pre suf : List (QGate m)) (g0 : QGate m)
    (h : touchesGate g0 w = false) :
    nextTouch w (pre ++ g0 :: suf) = nextTouch w (pre ++ suf) := by
  induction pre with
  | nil => simp [nextTouch, h]
  | cons g pre ih =>
    simp only [List.cons_append, nextTouch]
    split
    · rfl
    · exact ih

def keepGate {m : Nat} (out : Fin m) (pre : List (QGate m)) (g : QGate m) (suf : List (QGate m)) : Bool :=
  match g with
  | .h w =>
    !(parityFold w false pre) &&
      (nextTouch w suf == 2 || (nextTouch w suf == 0 && w == out))
  | _ => true

def filterSlide {m : Nat} (out : Fin m) (pre : List (QGate m)) : List (QGate m) → List (QGate m)
  | [] => []
  | g :: suf =>
    if keepGate out pre g suf then g :: filterSlide out (pre ++ [g]) suf
    else filterSlide out (pre ++ [g]) suf

theorem filterSlide_pre_ext {m : Nat} (out : Fin m) (pre1 pre2 : List (QGate m))
    (gs : List (QGate m))
    (heq : ∀ w, parityFold w false pre1 = parityFold w false pre2) :
    filterSlide out pre1 gs = filterSlide out pre2 gs := by
  induction gs generalizing pre1 pre2 with
  | nil => rfl
  | cons g suf ih =>
    have hk : keepGate out pre1 g suf = keepGate out pre2 g suf := by
      cases g <;> simp only [keepGate, heq]
    have heq' : ∀ w, parityFold w false (pre1 ++ [g]) = parityFold w false (pre2 ++ [g]) := by
      intro w; simp only [parityFold_append, heq]
    simp only [filterSlide, hk]
    split <;> simp [ih _ _ heq']

theorem filterSlide_drop_pair {m : Nat} (out w : Fin m)
    (pA pB pre2 suf : List (QGate m))
    (hA : parityFold w false pA = false)
    (hB : ∀ g ∈ pB, touchesGate g w = false)
    (hP : ∀ g ∈ pre2, touchesGate g w = false) :
    filterSlide out (pA ++ .h w :: pB) (pre2 ++ .h w :: suf) =
    filterSlide out (pA ++ pB) (pre2 ++ suf) := by
  induction pre2 generalizing pB with
  | nil =>
    simp only [List.nil_append, filterSlide]
    have hpar : parityFold w false (pA ++ .h w :: pB) = true := by
      rw [parityFold_append, hA, parityFold]
      simp only [parityStep, beq_self_eq_true, ↓reduceIte, Bool.not_false]
      exact parityFold_of_disj w true pB hB
    have hk : keepGate out (pA ++ .h w :: pB) (.h w) suf = false := by
      simp [keepGate, hpar]
    simp only [hk, Bool.false_eq_true, ↓reduceIte]
    apply filterSlide_pre_ext
    intro u
    by_cases hu : u = w
    · subst hu
      rw [parityFold_append, hpar, parityFold]
      simp only [parityStep, beq_self_eq_true, ↓reduceIte, Bool.not_true]
      rw [parityFold_append, hA, parityFold_of_disj u false pB hB]; rfl
    · have hdw : touchesGate (.h w) u = false := by simp [touchesGate, beq_false_of_ne (Ne.symm hu)]
      simp only [parityFold_append, parityFold, parityStep_of_disj u _ (.h w) hdw]
  | cons g pre2' ih =>
    have hgw : touchesGate g w = false := hP g (List.mem_cons_self ..)
    have hk : keepGate out (pA ++ .h w :: pB) g (pre2' ++ .h w :: suf) =
        keepGate out (pA ++ pB) g (pre2' ++ suf) := by
      cases g with
      | x _ => rfl
      | cnot _ _ _ => rfl
      | toffoli _ _ _ _ _ => rfl
      | h u =>
        have huw : u ≠ w := by
          intro heq; subst heq; simp [touchesGate] at hgw
        have hdw : touchesGate (.h w) u = false := by simp [touchesGate, beq_false_of_ne huw.symm]
        have hp : parityFold u false (pA ++ .h w :: pB) = parityFold u false (pA ++ pB) := by
          rw [parityFold_append, parityFold, parityStep_of_disj u _ (.h w) hdw, parityFold_append]
        have hn : nextTouch u (pre2' ++ .h w :: suf) = nextTouch u (pre2' ++ suf) :=
          nextTouch_drop_disj u pre2' suf (.h w) hdw
        simp only [keepGate, hp, hn]
    simp only [List.cons_append, filterSlide, hk]
    have hB' : ∀ x ∈ pB ++ [g], touchesGate x w = false := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hB x h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hgw
    have hP' : ∀ x ∈ pre2', touchesGate x w = false := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    have hrec := ih (pB ++ [g]) hB' hP'
    have h1 : (pA ++ .h w :: pB) ++ [g] = pA ++ .h w :: (pB ++ [g]) := by simp [List.append_assoc]
    have h2 : (pA ++ pB) ++ [g] = pA ++ (pB ++ [g]) := by simp [List.append_assoc]
    rw [h1, h2, hrec]

theorem filterSlide_drop_disj_head {m : Nat} (out w : Fin m) (pB gs : List (QGate m))
    (hdisj : ∀ g ∈ gs, touchesGate g w = false) :
    filterSlide out (.h w :: pB) gs = filterSlide out pB gs := by
  induction gs generalizing pB with
  | nil => rfl
  | cons g suf ih =>
    have hgw : touchesGate g w = false := hdisj g (List.mem_cons_self ..)
    have hk : keepGate out (.h w :: pB) g suf = keepGate out pB g suf := by
      cases g with
      | x _ => rfl
      | cnot _ _ _ => rfl
      | toffoli _ _ _ _ _ => rfl
      | h u =>
        have huw : u ≠ w := by intro heq; subst heq; simp [touchesGate] at hgw
        have hdw : touchesGate (.h w) u = false := by simp [touchesGate, beq_false_of_ne huw.symm]
        simp only [keepGate, parityFold, parityStep_of_disj u false (.h w) hdw]
    simp only [filterSlide, hk]
    have hrec := ih (pB ++ [g]) (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))
    simp only [List.cons_append, hrec]

theorem filterSlide_drop_barrier_head {m : Nat} (out w : Fin m) (pB pre2 suf : List (QGate m))
    (g' : QGate m) (hP : ∀ g ∈ pre2, touchesGate g w = false)
    (hgt : touchesGate g' w = true) (hnh : ∀ u, g' ≠ .h u) :
    filterSlide out (.h w :: pB) (pre2 ++ g' :: suf) =
    filterSlide out pB (pre2 ++ g' :: suf) := by
  induction pre2 generalizing pB with
  | nil =>
    simp only [List.nil_append, filterSlide]
    have hk1 : keepGate out (.h w :: pB) g' suf = true := by
      cases g' with
      | x _ => rfl
      | cnot _ _ _ => rfl
      | toffoli _ _ _ _ _ => rfl
      | h u => exact absurd rfl (hnh u)
    have hk2 : keepGate out pB g' suf = true := by
      cases g' with
      | x _ => rfl
      | cnot _ _ _ => rfl
      | toffoli _ _ _ _ _ => rfl
      | h u => exact absurd rfl (hnh u)
    simp only [hk1, hk2, ↓reduceIte]
    congr 1
    apply filterSlide_pre_ext
    intro u
    by_cases hu : u = w
    · subst hu
      rw [parityFold_append, parityFold_append]
      cases g' with
      | x _ => simp [parityFold, parityStep, hgt]
      | cnot _ _ _ => simp [parityFold, parityStep, hgt]
      | toffoli _ _ _ _ _ => simp [parityFold, parityStep, hgt]
      | h t => exact absurd rfl (hnh t)
    · have hdw : touchesGate (.h w) u = false := by simp [touchesGate, beq_false_of_ne (Ne.symm hu)]
      simp only [List.cons_append, parityFold, parityStep_of_disj u false (.h w) hdw]
  | cons g pre2' ih =>
    have hgw : touchesGate g w = false := hP g (List.mem_cons_self ..)
    have hk : keepGate out (.h w :: pB) g (pre2' ++ g' :: suf) =
        keepGate out pB g (pre2' ++ g' :: suf) := by
      cases g with
      | x _ => rfl
      | cnot _ _ _ => rfl
      | toffoli _ _ _ _ _ => rfl
      | h u =>
        have huw : u ≠ w := by intro heq; subst heq; simp [touchesGate] at hgw
        have hdw : touchesGate (.h w) u = false := by simp [touchesGate, beq_false_of_ne huw.symm]
        simp only [keepGate, parityFold, parityStep_of_disj u false (.h w) hdw]
    simp only [List.cons_append, filterSlide, hk]
    have hrec := ih (pB ++ [g]) (fun x hx => hP x (List.mem_cons_of_mem _ hx))
    rw [hrec]

theorem slideCancelHOut_eq_filterSlide_aux {m : Nat} (out : Fin m) :
    ∀ (n : Nat) (gs : List (QGate m)), gs.length ≤ n →
      slideCancelHOut out gs = filterSlide out [] gs
  | 0, [], _ => by simp [slideCancelHOut, filterSlide]
  | 0, _ :: _, h => by simp at h
  | n + 1, [], _ => by simp [slideCancelHOut, filterSlide]
  | n + 1, .x t :: rest, hlen => by
    simp only [slideCancelHOut, filterSlide, keepGate, ↓reduceIte, List.nil_append]
    congr 1
    rw [slideCancelHOut_eq_filterSlide_aux out n rest (by simp at hlen; omega)]
    symm
    apply filterSlide_pre_ext
    intro u; simp [parityFold, parityStep]
  | n + 1, .cnot c t hct :: rest, hlen => by
    simp only [slideCancelHOut, filterSlide, keepGate, ↓reduceIte, List.nil_append]
    congr 1
    rw [slideCancelHOut_eq_filterSlide_aux out n rest (by simp at hlen; omega)]
    symm
    apply filterSlide_pre_ext
    intro u; simp [parityFold, parityStep]
  | n + 1, .toffoli c1 c2 t h1 h2 :: rest, hlen => by
    simp only [slideCancelHOut, filterSlide, keepGate, ↓reduceIte, List.nil_append]
    congr 1
    rw [slideCancelHOut_eq_filterSlide_aux out n rest (by simp at hlen; omega)]
    symm
    apply filterSlide_pre_ext
    intro u; simp [parityFold, parityStep]
  | n + 1, .h w :: rest, hlen => by
    rw [slideCancelHOut]
    split
    · rename_i hsp
      have hdisj := splitFirstTouching_none w rest hsp
      have hnt : nextTouch w rest = 0 := nextTouch_of_all_disj w rest hdisj
      have hdrop := filterSlide_drop_disj_head out w [] rest hdisj
      rw [filterSlide]
      simp only [keepGate, parityFold, Bool.not_false, Bool.true_and, hnt, beq_self_eq_true,
        Bool.true_and, List.nil_append]
      have h20 : (0 == 2) = false := by decide
      rw [h20, Bool.false_or, hdrop, slideCancelHOut_eq_filterSlide_aux out n rest (by simp at hlen; omega)]
    · rename_i pre w' suf hsp
      obtain ⟨heq, hdisj, hgt⟩ := splitFirstTouching_some w rest pre (.h w') suf hsp
      have hw' : w' = w := by simp only [touchesGate, beq_iff_eq] at hgt; exact hgt
      rw [hw'] at heq
      have hnt : nextTouch w rest = 1 := by
        rw [heq, nextTouch_of_disj_append w pre (.h w :: suf) hdisj]
        simp [nextTouch, touchesGate]
      have hlen' : (pre ++ suf).length ≤ n := by
        have hl := congrArg List.length heq
        simp only [List.length_append, List.length_cons] at hl hlen ⊢
        omega
      rw [filterSlide]
      have hk : keepGate out [] (.h w) rest = false := by
        simp [keepGate, parityFold, hnt]
      simp only [hk, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      rw [heq]
      have hpair := filterSlide_drop_pair out w [] [] pre suf rfl
        (fun _ h => absurd h List.not_mem_nil) hdisj
      simp only [List.nil_append] at hpair
      rw [hpair, slideCancelHOut_eq_filterSlide_aux out n (pre ++ suf) hlen']
    · rename_i pre g' suf hneH hsp
      obtain ⟨heq, hdisj, hgt⟩ := splitFirstTouching_some w rest pre g' suf hsp
      have hnh : ∀ u, g' ≠ .h u := hneH
      have hnt : nextTouch w rest = 2 := by
        rw [heq, nextTouch_of_disj_append w pre (g' :: suf) hdisj]
        cases g' with
        | x _ => simp [nextTouch, hgt]
        | cnot _ _ _ => simp [nextTouch, hgt]
        | toffoli _ _ _ _ _ => simp [nextTouch, hgt]
        | h u => exact absurd rfl (hnh u)
      rw [filterSlide]
      have hk : keepGate out [] (.h w) rest = true := by
        simp [keepGate, parityFold, hnt]
      simp only [hk, ↓reduceIte, List.nil_append]
      congr 1
      rw [heq]
      have hbar := filterSlide_drop_barrier_head out w [] pre suf g' hdisj hgt hnh
      rw [hbar, ← heq, slideCancelHOut_eq_filterSlide_aux out n rest (by simp at hlen; omega)]

theorem slideCancelHOut_eq_filterSlide {m : Nat} (out : Fin m) (gs : List (QGate m)) :
    slideCancelHOut out gs = filterSlide out [] gs :=
  slideCancelHOut_eq_filterSlide_aux out gs.length gs (Nat.le_refl _)

def filterSlideAt {m : Nat} (out : Fin m) (gs : List (QGate m)) (i : Nat) : List OutSym :=
  match gs[i]? with
  | none => []
  | some g => if keepGate out (gs.take i) g (gs.drop (i + 1)) then encodeQuantumGate g else []

theorem flatMap_filterSlideAt_aux {m : Nat} (out : Fin m) :
    ∀ (suf pre : List (QGate m)),
      (List.range suf.length).flatMap (fun i => filterSlideAt out (pre ++ suf) (pre.length + i)) =
      encodeQuantumGates (filterSlide out pre suf)
  | [], pre => by simp [filterSlide, encodeQuantumGates]
  | g :: suf, pre => by
    have hrange : List.range (suf.length + 1) = 0 :: (List.range suf.length).map (· + 1) := by
      rw [List.range_succ_eq_map]
    simp only [List.length_cons, hrange, List.flatMap_cons, List.flatMap_map, filterSlide]
    have h0 : filterSlideAt out (pre ++ g :: suf) (pre.length + 0) =
        if keepGate out pre g suf then encodeQuantumGate g else [] := by
      simp only [Nat.add_zero, filterSlideAt, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, List.take_left]
      have hdrop : (pre ++ g :: suf).drop (pre.length + 1) = suf := by
        rw [List.drop_append]
        have h1 : pre.drop (pre.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [h1, List.nil_append, show pre.length + 1 - pre.length = 1 by omega]
        rfl
      rw [hdrop]
    rw [h0]
    have hrest : (List.range suf.length).flatMap
        (fun i => filterSlideAt out (pre ++ g :: suf) (pre.length + (i + 1))) =
        encodeQuantumGates (filterSlide out (pre ++ [g]) suf) := by
      have hpre : pre ++ g :: suf = (pre ++ [g]) ++ suf := by simp [List.append_assoc]
      have hlen : ∀ i, pre.length + (i + 1) = (pre ++ [g]).length + i := by intro i; simp; omega
      have hfun : (fun i => filterSlideAt out (pre ++ g :: suf) (pre.length + (i + 1))) =
          (fun i => filterSlideAt out ((pre ++ [g]) ++ suf) ((pre ++ [g]).length + i)) := by
        funext i; rw [hpre, hlen i]
      rw [hfun]
      exact flatMap_filterSlideAt_aux out suf (pre ++ [g])
    rw [hrest]
    split <;> simp [encodeQuantumGates]

theorem flatMap_filterSlideAt {m : Nat} (out : Fin m) (gs : List (QGate m)) :
    (List.range gs.length).flatMap (filterSlideAt out gs) =
    encodeQuantumGates (slideCancelHOut out gs) := by
  rw [slideCancelHOut_eq_filterSlide]
  simpa using flatMap_filterSlideAt_aux out gs []

/-! ## Fold specifications for the three scans in `slideEmitter` -/

def nxCount {m : Nat} (_ : QGate m) (k : Nat) : Nat := k + 1

theorem scanFold_nxCount {m : Nat} : ∀ (gs : List (QGate m)) (k : Nat),
    scanFold nxCount gs k = k + gs.length
  | [], k => by simp [scanFold]
  | g :: gs, k => by simp only [scanFold, nxCount, scanFold_nxCount gs, List.length_cons]; omega

def nxSlideA {m : Nat} (idx : Nat) (g : QGate m) (st : Nat × Bool × Nat) : Nat × Bool × Nat :=
  match g with
  | .h w => if st.1 = idx then (st.1 + 1, true, w.val) else (st.1 + 1, st.2.1, st.2.2)
  | _ => (st.1 + 1, st.2.1, st.2.2)

def outSlideA {m : Nat} (idx : Nat) (g : QGate m) (st : Nat × Bool × Nat) : List OutSym :=
  if st.1 = idx then
    match g with
    | .h _ => []
    | _ => encodeQuantumGate g
  else []

theorem scanFold_nxSlideA_ge {m : Nat} (idx : Nat) :
    ∀ (gs : List (QGate m)) (cur : Nat) (isH : Bool) (w : Nat),
      idx < cur →
      scanFold (nxSlideA idx) gs (cur, isH, w) = (cur + gs.length, isH, w) ∧
      scanOut (outSlideA idx) (nxSlideA idx) gs (cur, isH, w) = []
  | [], cur, isH, w, _ => by simp [scanFold, scanOut]
  | g :: gs, cur, isH, w, hlt => by
    have hne : cur ≠ idx := by omega
    have ih := scanFold_nxSlideA_ge idx gs (cur + 1) isH w (by omega)
    have hnx : nxSlideA idx g (cur, isH, w) = (cur + 1, isH, w) := by cases g <;> simp [nxSlideA, hne]
    simp only [scanFold, scanOut, outSlideA, hnx, hne, ↓reduceIte, List.nil_append, List.length_cons]
    refine ⟨?_, ih.2⟩
    rw [ih.1]; congr 1; omega

theorem scanFold_nxSlideA_spec {m : Nat} (idx : Nat) :
    ∀ (gs : List (QGate m)) (cur : Nat),
      cur ≤ idx → idx < cur + gs.length →
      match gs[idx - cur]? with
      | some (.h w) =>
        scanFold (nxSlideA idx) gs (cur, false, 0) = (cur + gs.length, true, w.val) ∧
        scanOut (outSlideA idx) (nxSlideA idx) gs (cur, false, 0) = []
      | some g =>
        scanFold (nxSlideA idx) gs (cur, false, 0) = (cur + gs.length, false, 0) ∧
        scanOut (outSlideA idx) (nxSlideA idx) gs (cur, false, 0) = encodeQuantumGate g
      | none => True
  | [], cur, hle, hlt => by simp at hlt; omega
  | g :: gs, cur, hle, hlt => by
    by_cases heq : cur = idx
    · subst heq
      simp only [Nat.sub_self, List.getElem?_cons_zero, scanFold, scanOut, outSlideA,
        ↓reduceIte, List.length_cons]
      cases g with
      | h w =>
        have hge := scanFold_nxSlideA_ge cur gs (cur + 1) true w.val (by omega)
        simp only [nxSlideA, ↓reduceIte, List.nil_append]
        exact ⟨by rw [hge.1]; congr 1; omega, hge.2⟩
      | x t =>
        have hge := scanFold_nxSlideA_ge cur gs (cur + 1) false 0 (by omega)
        simp only [nxSlideA]
        exact ⟨by rw [hge.1]; congr 1; omega, by rw [hge.2, List.append_nil]⟩
      | cnot c t h =>
        have hge := scanFold_nxSlideA_ge cur gs (cur + 1) false 0 (by omega)
        simp only [nxSlideA]
        exact ⟨by rw [hge.1]; congr 1; omega, by rw [hge.2, List.append_nil]⟩
      | toffoli c1 c2 t h1 h2 =>
        have hge := scanFold_nxSlideA_ge cur gs (cur + 1) false 0 (by omega)
        simp only [nxSlideA]
        exact ⟨by rw [hge.1]; congr 1; omega, by rw [hge.2, List.append_nil]⟩
    · have hlt' : cur < idx := by omega
      have hsub : idx - cur = (idx - (cur + 1)) + 1 := by omega
      have ih := scanFold_nxSlideA_spec idx gs (cur + 1) (by omega) (by simp at hlt; omega)
      have hnx : nxSlideA idx g (cur, false, 0) = (cur + 1, false, 0) := by cases g <;> simp [nxSlideA, heq]
      simp only [hsub, List.getElem?_cons_succ, scanFold, scanOut, outSlideA, hnx, heq,
        ↓reduceIte, List.nil_append, List.length_cons]
      cases hget : gs[idx - (cur + 1)]? with
      | none => trivial
      | some g' =>
        rw [hget] at ih
        cases g' <;> exact ⟨by rw [ih.1]; congr 1; omega, ih.2⟩

def nxSlideB {m : Nat} (idx : Nat) (w : Fin m) (g : QGate m) (st : Nat × Bool × Nat) : Nat × Bool × Nat :=
  if st.1 < idx then (st.1 + 1, parityStep w st.2.1 g, st.2.2)
  else if idx < st.1 ∧ st.2.2 = 0 ∧ touchesGate g w then
    (st.1 + 1, st.2.1, match g with | .h _ => 1 | _ => 2)
  else (st.1 + 1, st.2.1, st.2.2)

theorem scanFold_nxSlideB_gt_seen {m : Nat} (idx : Nat) (w : Fin m) :
    ∀ (gs : List (QGate m)) (cur : Nat) (par : Bool) (seen : Nat),
      idx < cur → seen ≠ 0 →
      scanFold (nxSlideB idx w) gs (cur, par, seen) = (cur + gs.length, par, seen)
  | [], cur, par, seen, _, _ => by simp [scanFold]
  | g :: gs, cur, par, seen, hlt, hne => by
    have h1 : ¬ cur < idx := by omega
    simp only [scanFold, nxSlideB, h1, hne, ↓reduceIte, false_and, and_false, List.length_cons]
    rw [scanFold_nxSlideB_gt_seen idx w gs (cur + 1) par seen (by omega) hne]
    congr 1; omega

theorem scanFold_nxSlideB_gt_zero {m : Nat} (idx : Nat) (w : Fin m) :
    ∀ (gs : List (QGate m)) (cur : Nat) (par : Bool),
      idx < cur →
      scanFold (nxSlideB idx w) gs (cur, par, 0) = (cur + gs.length, par, nextTouch w gs)
  | [], cur, par, _ => by simp [scanFold, nextTouch]
  | g :: gs, cur, par, hlt => by
    have h1 : ¬ cur < idx := by omega
    simp only [scanFold, nxSlideB, nextTouch, h1, hlt, true_and, ↓reduceIte, List.length_cons]
    cases ht : touchesGate g w with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [scanFold_nxSlideB_gt_zero idx w gs (cur + 1) par (by omega)]
      congr 1; omega
    | true =>
      simp only [↓reduceIte]
      have hne : (match g with | .h _ => 1 | _ => 2) ≠ 0 := by cases g <;> simp
      rw [scanFold_nxSlideB_gt_seen idx w gs (cur + 1) par _ (by omega) hne]
      congr 1; omega

theorem scanFold_nxSlideB_spec {m : Nat} (idx : Nat) (w : Fin m) :
    ∀ (gs : List (QGate m)) (cur : Nat) (par : Bool),
      cur ≤ idx → idx < cur + gs.length →
      scanFold (nxSlideB idx w) gs (cur, par, 0) =
        (cur + gs.length, parityFold w par (gs.take (idx - cur)), nextTouch w (gs.drop (idx - cur + 1)))
  | [], cur, _, hle, hlt => by simp at hlt; omega
  | g :: gs, cur, par, hle, hlt => by
    by_cases heq : cur = idx
    · subst heq
      simp only [Nat.sub_self, List.take_zero, parityFold, Nat.zero_add, List.drop_succ_cons,
        List.drop_zero, scanFold, nxSlideB, Nat.lt_irrefl, ↓reduceIte, false_and, List.length_cons]
      rw [scanFold_nxSlideB_gt_zero cur w gs (cur + 1) par (by omega)]
      congr 1; omega
    · have hlt' : cur < idx := by omega
      have hsub : idx - cur = (idx - (cur + 1)) + 1 := by omega
      simp only [hsub, List.take_succ_cons, parityFold, List.drop_succ_cons, scanFold, nxSlideB,
        hlt', ↓reduceIte, List.length_cons]
      rw [scanFold_nxSlideB_spec idx w gs (cur + 1) (parityStep w par g) (by omega) (by simp at hlt; omega)]
      congr 1; omega

/-! ## Register assignment and `Stmt NR` emitter for `slideCancelHOut` -/

private abbrev rAnc  : Rg := 1
private abbrev rOut  : Rg := 2
private abbrev rLen  : Rg := 3
private abbrev rIdx  : Rg := 4
private abbrev rRem  : Rg := 5
private abbrev rCur  : Rg := 6
private abbrev rIsH  : Rg := 7
private abbrev rWire : Rg := 8
private abbrev rPar  : Rg := 9
private abbrev rSeen : Rg := 10
private abbrev rSkip : Rg := 11

private def eqConstE (r : Rg) (k : Nat) : Ex NR :=
  .add (.sub (.reg r) (.const k)) (.sub (.const k) (.reg r))

private theorem eqConstE_eval (r : Rg) (k : Nat) (ρ : Regs NR) :
    (eqConstE r k).eval ρ = 0 ↔ ρ r = k := by
  simp only [eqConstE, Ex.eval]; omega

private theorem eqConstE_allLe (r : Rg) (k : Nat) (ρ : Regs NR) (B : Nat)
    (hr : ρ r ≤ B) (hk : k ≤ B) : (eqConstE r k).AllLe ρ B := by
  simp only [eqConstE, Ex.AllLe, Ex.eval]; omega

private theorem eqConstE_good (r : Rg) (k : Nat) (hr : r ∉ scratch) : Good (eqConstE r k) := by
  refine ⟨fun x hx => ?_, by simp [eqConstE, Ex.need]⟩
  simp only [eqConstE, Ex.regs, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, false_or] at hx
  rcases hx with rfl | rfl <;> exact hr

private def countLenScan : Stmt NR :=
  scan (.inc rLen) (.inc rLen) (.inc rLen) (.inc rLen)

private def scanA : Stmt NR :=
  scan
    (.seq (ifE (eqE rCur rIdx) (emitQX rG3) .skip) (.inc rCur))
    (.seq (ifE (eqE rCur rIdx) (emitQCNOT rG1 rG3) .skip) (.inc rCur))
    (.seq (ifE (eqE rCur rIdx) (emitQToffoli rG1 rG2 rG3) .skip) (.inc rCur))
    (.seq (ifE (eqE rCur rIdx) (.seq (setE rWire (.reg rG3)) (setE rIsH (.const 1))) .skip) (.inc rCur))

private def flipPar : Stmt NR := setE rPar (.sub (.const 1) (.reg rPar))

private def scanBGate (touchCond : Stmt NR → Stmt NR) (ltAct gtAct : Stmt NR) : Stmt NR :=
  .seq
    (ifE (.sub (.reg rIdx) (.reg rCur))
      (ifE (.sub (.reg rCur) (.reg rIdx)) .skip (.ifZ rSeen (touchCond gtAct) .skip))
      (touchCond ltAct))
    (.inc rCur)

private def touch1 (a : Rg) (act : Stmt NR) : Stmt NR :=
  ifE (eqE a rWire) act .skip

private def touch2 (a b : Rg) (act : Stmt NR) : Stmt NR :=
  ifE (eqE a rWire) act (ifE (eqE b rWire) act .skip)

private def touch3 (a b c : Rg) (act : Stmt NR) : Stmt NR :=
  ifE (eqE a rWire) act (ifE (eqE b rWire) act (ifE (eqE c rWire) act .skip))

private def scanB : Stmt NR :=
  scan
    (scanBGate (touch1 rG3) (clear rPar) (setE rSeen (.const 2)))
    (scanBGate (touch2 rG1 rG3) (clear rPar) (setE rSeen (.const 2)))
    (scanBGate (touch3 rG1 rG2 rG3) (clear rPar) (setE rSeen (.const 2)))
    (scanBGate (touch1 rG3) flipPar (setE rSeen (.const 1)))

private def maybeEmitH : Stmt NR :=
  .ifZ rPar
    (ifE (eqConstE rSeen 2) (emitQH rWire)
      (.ifZ rSeen (ifE (eqE rWire rOut) (emitQH rWire) .skip) .skip))
    .skip

private def slideIter : Stmt NR :=
  .seq (skipHdr rSkip)
    (.seq scanA
      (.seq (clear rCur)
        (.ifZ rIsH .skip
          (.seq (skipHdr rSkip)
            (.seq scanB
              (.seq maybeEmitH
                (.seq (clear rCur) (.seq (clear rPar) (.seq (clear rSeen) (.seq (clear rWire) (clear rIsH)))))))))))

def slideEmitter : Stmt NR :=
  .seq (readHdr rAnc rOut)
    (.seq (emitQHeader rAnc rOut)
      (.seq countLenScan
        (.seq (setE rRem (.reg rLen))
          (forN rIdx rRem slideIter))))

section SlideProof
variable {w : List OutSym}

private def b2n (b : Bool) : Nat := if b then 1 else 0

private theorem b2n_not (b : Bool) : 1 - b2n b = b2n (!b) := by cases b <;> rfl

private theorem touch1_spec (B C : Nat) (a : Rg) (ha : a ∉ scratch) (act : Stmt NR)
    (σ σ' : Regs NR) (p : Nat) (hc : Clean σ) (hA : σ a ≤ B) (hW : σ rWire ≤ B)
    (hAct : σ a = σ rWire → Runs w act σ p σ' p (cb B C 2) [])
    (hNo : σ a ≠ σ rWire → σ' = σ) :
    Runs w (touch1 a act) σ p σ' p (cb B (C + 200) 2) [] := by
  have h := ifE_spec (w := w) B (eqE a rWire) act .skip σ σ' p p (cb B C 2) []
    (hc _ (by decide)) hc.tz
    ((eqE_good a rWire ha (by decide)).out rCF (by decide) tmps tmps_sub)
    (by simp [eqE, Ex.need])
    (eqE_allLe a rWire σ B hA hW)
    (fun hz => hAct ((eqE_eq_zero_iff a rWire σ).mp hz))
    (fun hnz => by
      have hne : σ a ≠ σ rWire := fun heq => hnz ((eqE_eq_zero_iff a rWire σ).mpr heq)
      rw [hNo hne]; exact (Runs.skip σ p).mono (Nat.zero_le _))
  refine h.mono ?_
  have hcEq : cb B (eqE a rWire).cc (eqE a rWire).dd ≤ cb B 150 2 := by
    simp only [eqE, Ex.cc, Ex.dd, Nat.max_self]
    exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
  have h6B : 6 * B + 6 ≤ cb B 12 2 :=
    Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
  simp only [cb, Nat.add_mul] at hcEq h6B ⊢; omega

private theorem touch2_spec (B C : Nat) (a b : Rg) (ha : a ∉ scratch) (hb : b ∉ scratch)
    (act : Stmt NR) (σ σ' : Regs NR) (p : Nat) (hc : Clean σ)
    (hA : σ a ≤ B) (hB' : σ b ≤ B) (hW : σ rWire ≤ B)
    (hAct : (σ a = σ rWire ∨ σ b = σ rWire) → Runs w act σ p σ' p (cb B C 2) [])
    (hNo : σ a ≠ σ rWire → σ b ≠ σ rWire → σ' = σ) :
    Runs w (touch2 a b act) σ p σ' p (cb B (C + 400) 2) [] := by
  have h := ifE_spec (w := w) B (eqE a rWire) act (touch1 b act) σ σ' p p (cb B (C + 200) 2) []
    (hc _ (by decide)) hc.tz
    ((eqE_good a rWire ha (by decide)).out rCF (by decide) tmps tmps_sub)
    (by simp [eqE, Ex.need])
    (eqE_allLe a rWire σ B hA hW)
    (fun hz => (hAct (Or.inl ((eqE_eq_zero_iff a rWire σ).mp hz))).mono (cb_c (by omega)))
    (fun hnz => by
      have hne : σ a ≠ σ rWire := fun heq => hnz ((eqE_eq_zero_iff a rWire σ).mpr heq)
      exact touch1_spec B C b hb act σ σ' p hc hB' hW (fun h => hAct (Or.inr h)) (hNo hne))
  refine h.mono ?_
  have hcEq : cb B (eqE a rWire).cc (eqE a rWire).dd ≤ cb B 150 2 := by
    simp only [eqE, Ex.cc, Ex.dd, Nat.max_self]
    exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
  have h6B : 6 * B + 6 ≤ cb B 12 2 :=
    Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
  simp only [cb, Nat.add_mul] at hcEq h6B ⊢; omega

private theorem touch3_spec (B C : Nat) (a b d : Rg)
    (ha : a ∉ scratch) (hb : b ∉ scratch) (hd : d ∉ scratch)
    (act : Stmt NR) (σ σ' : Regs NR) (p : Nat) (hc : Clean σ)
    (hA : σ a ≤ B) (hB' : σ b ≤ B) (hD : σ d ≤ B) (hW : σ rWire ≤ B)
    (hAct : (σ a = σ rWire ∨ σ b = σ rWire ∨ σ d = σ rWire) → Runs w act σ p σ' p (cb B C 2) [])
    (hNo : σ a ≠ σ rWire → σ b ≠ σ rWire → σ d ≠ σ rWire → σ' = σ) :
    Runs w (touch3 a b d act) σ p σ' p (cb B (C + 600) 2) [] := by
  have h := ifE_spec (w := w) B (eqE a rWire) act (touch2 b d act) σ σ' p p (cb B (C + 400) 2) []
    (hc _ (by decide)) hc.tz
    ((eqE_good a rWire ha (by decide)).out rCF (by decide) tmps tmps_sub)
    (by simp [eqE, Ex.need])
    (eqE_allLe a rWire σ B hA hW)
    (fun hz => (hAct (Or.inl ((eqE_eq_zero_iff a rWire σ).mp hz))).mono (cb_c (by omega)))
    (fun hnz => by
      have hne : σ a ≠ σ rWire := fun heq => hnz ((eqE_eq_zero_iff a rWire σ).mpr heq)
      exact touch2_spec B C b d hb hd act σ σ' p hc hB' hD hW
        (fun h => hAct (Or.inr h)) (hNo hne))
  refine h.mono ?_
  have hcEq : cb B (eqE a rWire).cc (eqE a rWire).dd ≤ cb B 150 2 := by
    simp only [eqE, Ex.cc, Ex.dd, Nat.max_self]
    exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
  have h6B : 6 * B + 6 ≤ cb B 12 2 :=
    Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
  simp only [cb, Nat.add_mul] at hcEq h6B ⊢; omega

private theorem scanBGate_spec (B : Nat) (touchCond : Stmt NR → Stmt NR) (ltAct gtAct : Stmt NR)
    (σ σMid : Regs NR) (p : Nat) (hc : Clean σ)
    (hIdx : σ rIdx ≤ B) (hCur : σ rCur ≤ B)
    (hLt : σ rCur < σ rIdx → Runs w (touchCond ltAct) σ p σMid p (cb B 800 2) [])
    (hGt : σ rIdx < σ rCur → σ rSeen = 0 → Runs w (touchCond gtAct) σ p σMid p (cb B 800 2) [])
    (hElse : (¬ σ rCur < σ rIdx) → (¬ (σ rIdx < σ rCur ∧ σ rSeen = 0)) → σMid = σ) :
    Runs w (scanBGate touchCond ltAct gtAct) σ p (setR σMid rCur (σMid rCur + 1)) p (cb B 1100 2) [] := by
  have hsub1 : Good (.sub (.reg rIdx) (.reg rCur)) := by decide
  have hsub2 : Good (.sub (.reg rCur) (.reg rIdx)) := by decide
  have h1 := ifE_spec (w := w) B (.sub (.reg rIdx) (.reg rCur))
    (ifE (.sub (.reg rCur) (.reg rIdx)) .skip (.ifZ rSeen (touchCond gtAct) .skip))
    (touchCond ltAct) σ σMid p p (cb B 950 2) []
    (hc _ (by decide)) hc.tz
    (hsub1.out rCF (by decide) tmps tmps_sub) hsub1.2
    (by simp only [Ex.AllLe]; omega)
    (fun hz => by
      simp only [Ex.eval] at hz
      have hnotLt : ¬ σ rCur < σ rIdx := by omega
      have h2 := ifE_spec (w := w) B (.sub (.reg rCur) (.reg rIdx))
        .skip (.ifZ rSeen (touchCond gtAct) .skip) σ σMid p p (cb B 805 2) []
        (hc _ (by decide)) hc.tz
        (hsub2.out rCF (by decide) tmps tmps_sub) hsub2.2
        (by simp only [Ex.AllLe]; omega)
        (fun hz2 => by
          simp only [Ex.eval] at hz2
          rw [hElse hnotLt (by omega)]
          exact (Runs.skip σ p).mono (Nat.zero_le _))
        (fun hnz2 => by
          simp only [Ex.eval] at hnz2
          have hgt : σ rIdx < σ rCur := by omega
          by_cases hs0 : σ rSeen = 0
          · exact (Runs.ifZT hs0 (hGt hgt hs0)).mono (by have := le_cb B 5 2; unfold cb at *; omega)
          · rw [hElse hnotLt (by omega)]
            exact (Runs.ifZF hs0 (Runs.skip σ p)).mono (by have := le_cb B 5 2; unfold cb at *; omega))
      refine h2.mono ?_
      have hcS : cb B (Ex.sub (.reg rCur) (.reg rIdx)).cc (Ex.sub (.reg rCur) (.reg rIdx)).dd ≤ cb B 100 2 := by
        simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
      have h6B : 6 * B + 6 ≤ cb B 12 2 :=
        Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
      unfold cb at hcS h6B ⊢; omega)
    (fun hnz => by
      simp only [Ex.eval] at hnz
      exact (hLt (by omega)).mono (cb_c (by omega)))
  have hinc := Runs.inc (w := w) rCur σMid p
  refine ((h1.seq hinc).mono ?_).out (by simp)
  have hcS : cb B (Ex.sub (.reg rIdx) (.reg rCur)).cc (Ex.sub (.reg rIdx) (.reg rCur)).dd ≤ cb B 100 2 := by
    simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
  have h6B : 6 * B + 6 ≤ cb B 12 2 :=
    Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
  have h1le : 1 ≤ cb B 1 2 := le_cb B 1 2
  unfold cb at hcS h6B h1le ⊢; omega

private theorem maybeEmitH_spec (B : Nat) (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (_hPar : σ rPar ≤ 1) (hSeen : σ rSeen ≤ 2) (hWire : σ rWire ≤ B) (hOut : σ rOut ≤ B)
    (hB2 : 2 ≤ B) :
    Runs w maybeEmitH σ p σ p (cb B 600 2)
      (if σ rPar = 0 ∧ (σ rSeen = 2 ∨ (σ rSeen = 0 ∧ σ rWire = σ rOut))
       then OutSym.gH :: (encodeNat (σ rWire) ++ [OutSym.sep]) else []) := by
  by_cases hp0 : σ rPar = 0
  · have hinner := ifE_spec (w := w) B (eqConstE rSeen 2) (emitQH rWire)
      (.ifZ rSeen (ifE (eqE rWire rOut) (emitQH rWire) .skip) .skip) σ σ p p (cb B 350 2)
      (if σ rSeen = 2 ∨ (σ rSeen = 0 ∧ σ rWire = σ rOut)
       then OutSym.gH :: (encodeNat (σ rWire) ++ [OutSym.sep]) else [])
      (hc _ (by decide)) hc.tz
      ((eqConstE_good rSeen 2 (by decide)).out rCF (by decide) tmps tmps_sub)
      (by simp [eqConstE, Ex.need])
      (eqConstE_allLe rSeen 2 σ B (by omega) hB2)
      (fun hz => by
        have hs2 : σ rSeen = 2 := (eqConstE_eval rSeen 2 σ).mp hz
        simp only [hs2, true_or, ↓reduceIte]
        exact (emitQH_spec B rWire (by decide) σ p hc hWire).mono
          (Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))))
      (fun hnz => by
        have hs2 : σ rSeen ≠ 2 := fun h => hnz ((eqConstE_eval rSeen 2 σ).mpr h)
        by_cases hs0 : σ rSeen = 0
        · have he := ifE_spec (w := w) B (eqE rWire rOut) (emitQH rWire) .skip σ σ p p (cb B 120 2)
            (if σ rWire = σ rOut then OutSym.gH :: (encodeNat (σ rWire) ++ [OutSym.sep]) else [])
            (hc _ (by decide)) hc.tz
            ((eqE_good rWire rOut (by decide) (by decide)).out rCF (by decide) tmps tmps_sub)
            (by simp [eqE, Ex.need])
            (eqE_allLe rWire rOut σ B hWire hOut)
            (fun hzw => by
              have heq := (eqE_eq_zero_iff rWire rOut σ).mp hzw
              have hite : (if σ rWire = σ rOut then OutSym.gH :: (encodeNat (σ rWire) ++ [OutSym.sep]) else []) =
                  OutSym.gH :: (encodeNat (σ rWire) ++ [OutSym.sep]) := by
                split
                · rfl
                · contradiction
              rw [hite]
              exact (emitQH_spec B rWire (by decide) σ p hc hWire).mono
                (Nat.le_trans (cb_c (c' := 120) (by omega)) (cb_d (d := 1) (d' := 2) (by omega))))
            (fun hnzw => by
              have hne : σ rWire ≠ σ rOut := fun h => hnzw ((eqE_eq_zero_iff rWire rOut σ).mpr h)
              simp only [hne, ↓reduceIte]
              exact (Runs.skip σ p).mono (Nat.zero_le _))
          have hcond : (if σ rSeen = 2 ∨ (σ rSeen = 0 ∧ σ rWire = σ rOut)
              then OutSym.gH :: (encodeNat (σ rWire) ++ [OutSym.sep]) else []) =
              (if σ rWire = σ rOut then OutSym.gH :: (encodeNat (σ rWire) ++ [OutSym.sep]) else []) := by
            simp [hs0]
          rw [hcond]
          refine (Runs.ifZT hs0 he).mono ?_
          have hcEq : cb B (eqE rWire rOut).cc (eqE rWire rOut).dd ≤ cb B 150 2 := by
            simp only [eqE, Ex.cc, Ex.dd, Nat.max_self]
            exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
          have h6B : 6 * B + 6 ≤ cb B 12 2 :=
            Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
          have h1le : 2 ≤ cb B 2 2 := le_cb B 2 2
          unfold cb at hcEq h6B h1le ⊢; omega
        · have hcond : (if σ rSeen = 2 ∨ (σ rSeen = 0 ∧ σ rWire = σ rOut)
              then OutSym.gH :: (encodeNat (σ rWire) ++ [OutSym.sep]) else []) = [] := by
            simp [hs2, hs0]
          rw [hcond]
          exact (Runs.ifZF hs0 (Runs.skip σ p)).mono (by have := le_cb B 10 2; unfold cb at *; omega))
    have hcond : (if σ rPar = 0 ∧ (σ rSeen = 2 ∨ (σ rSeen = 0 ∧ σ rWire = σ rOut))
        then OutSym.gH :: (encodeNat (σ rWire) ++ [OutSym.sep]) else []) =
        (if σ rSeen = 2 ∨ (σ rSeen = 0 ∧ σ rWire = σ rOut)
        then OutSym.gH :: (encodeNat (σ rWire) ++ [OutSym.sep]) else []) := by
      simp [hp0]
    rw [hcond]
    refine (Runs.ifZT hp0 hinner).mono ?_
    have hcEq : cb B (eqConstE rSeen 2).cc (eqConstE rSeen 2).dd ≤ cb B 150 2 := by
      simp only [eqConstE, Ex.cc, Ex.dd]
      exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
    have h6B : 6 * B + 6 ≤ cb B 12 2 :=
      Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
    have h1le : 2 ≤ cb B 2 2 := le_cb B 2 2
    unfold cb at hcEq h6B h1le ⊢; omega
  · simp only [hp0, false_and, ↓reduceIte]
    exact (Runs.ifZF hp0 (Runs.skip σ p)).mono (by have := le_cb B 10 2; unfold cb at *; omega)

private theorem clearPar_spec (B : Nat) (σ : Regs NR) (p : Nat) (hP : σ rPar ≤ 1) :
    Runs w (clear rPar) σ p (setR σ rPar 0) p (cb B 100 2) [] :=
  (clear_spec (w := w) rPar σ p).mono (by have := le_cb B 10 2; unfold cb at *; omega)

private theorem flipPar_spec (B : Nat) (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hP : σ rPar ≤ 1) (hB1 : 1 ≤ B) :
    Runs w flipPar σ p (setR σ rPar (1 - σ rPar)) p (cb B 100 2) [] := by
  have h := setE_spec (w := w) B rPar (by decide) (.sub (.const 1) (.reg rPar)) (by decide) σ p hc
    (by simp only [Ex.AllLe]; omega) (by omega)
  simp only [Ex.eval] at h
  refine h.mono ?_
  simp only [Ex.cc, Ex.dd]
  exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))

private theorem setSeen_spec (B k : Nat) (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hS : σ rSeen ≤ 2) (hk : k ≤ 2) (hB2 : 2 ≤ B) :
    Runs w (setE rSeen (.const k)) σ p (setR σ rSeen k) p (cb B 100 2) [] := by
  have h := setE_spec (w := w) B rSeen (by decide) (.const k) (⟨fun _ h => (by cases h), by simp [Ex.need]⟩ : Good (.const k)) σ p hc
    (by simp only [Ex.AllLe]; omega) (by omega)
  simp only [Ex.eval] at h
  refine h.mono ?_
  simp only [Ex.cc, Ex.dd]
  exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))

private theorem scanA_spec {n : Nat} (c : QuantumCircuit n) (B i : Nat) (σi : Regs NR)
    (hci : Clean σi) (hi : i < c.gates.length) (hm : n + c.ancillas ≤ B) (hL : c.gates.length + 1 ≤ B)
    (hIdx : σi rIdx = i) (hCur0 : σi rCur = 0) (hIsH0 : σi rIsH = 0) (hWire0 : σi rWire = 0)
    (hFL0 : σi rFL = 0) (hG10 : σi rG1 = 0) (hG20 : σi rG2 = 0) (hG30 : σi rG3 = 0) :
    let w := encodeQuantumCircuit c
    let StA : Nat × Bool × Nat → Regs NR := fun st =>
      setR (setR (setR σi rCur st.1) rIsH (b2n st.2.1)) rWire st.2.2
    Runs w scanA σi (encodeHeader c.ancillas c.output.val).length
      (StA (scanFold (nxSlideA i) c.gates (0, false, 0))) w.length (cb B 1500 3)
      (scanOut (outSlideA i) (nxSlideA i) c.gates (0, false, 0)) := by
  intro w StA
  have hw_split : w = encodeHeader c.ancillas c.output.val ++ encodeQuantumGates c.gates := rfl
  have hiB : i ≤ B := by omega
  have hStAc : ∀ st, Clean (StA st) := fun st =>
    ((hci.setR rCur (by decide) _).setR rIsH (by decide) _).setR rWire (by decide) _
  have hStA0 : ∀ st, StA st rFL = 0 ∧ StA st rG1 = 0 ∧ StA st rG2 = 0 ∧ StA st rG3 = 0 := by
    intro st; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [StA, setR_other] <;> assumption
  let okA : List (QGate (n + c.ancillas)) → Nat × Bool × Nat → Prop :=
    fun gs st => st.1 + gs.length ≤ c.gates.length ∧ st.2.2 ≤ B
  have hnxA : ∀ g gs st, okA (g :: gs) st → okA gs (nxSlideA i g st) := by
    intro g gs ⟨cur, isH, wv⟩ ⟨h1, h2⟩
    simp only [okA, nxSlideA, List.length_cons] at h1 ⊢
    cases g with
    | h u => by_cases hci' : cur = i <;> simp only [hci', ↓reduceIte] <;> exact ⟨by omega, by have := u.isLt; omega⟩
    | x _ => dsimp only; exact ⟨by omega, h2⟩
    | cnot _ _ _ => dsimp only; exact ⟨by omega, h2⟩
    | toffoli _ _ _ _ _ => dsimp only; exact ⟨by omega, h2⟩
  have hA_nonH : ∀ (g : QGate (n + c.ancillas)) (emG : Stmt NR) (st : Nat × Bool × Nat)
      (σ : Regs NR) (p : Nat) (hcur : σ rCur ≤ B) (hidx : σ rIdx = i) (hcurEq : σ rCur = st.1)
      (hcσ : Clean σ) (hEm : Runs w emG σ p σ p (cb B 350 2) (encodeQuantumGate g))
      (hnonH : ∀ u, g ≠ .h u),
      Runs w (.seq (ifE (eqE rCur rIdx) emG .skip) (.inc rCur)) σ p
        (setR σ rCur (st.1 + 1)) p (cb B 600 2) (outSlideA i g st) := by
    intro g emG st σ p hcur hidx hcurEq hcσ hEm hnonH
    have hif := ifE_spec (w := w) B (eqE rCur rIdx) emG .skip σ σ p p (cb B 350 2) (outSlideA i g st)
      (hcσ _ (by decide)) hcσ.tz
      ((eqE_good rCur rIdx (by decide) (by decide)).out rCF (by decide) tmps tmps_sub)
      (by simp [eqE, Ex.need])
      (eqE_allLe rCur rIdx σ B hcur (by omega))
      (fun hz => by
        have heq : st.1 = i := by rw [← hcurEq, ← hidx]; exact (eqE_eq_zero_iff rCur rIdx σ).mp hz
        have houtEq : outSlideA i g st = encodeQuantumGate g := by
          cases g with
          | x _ => simp [outSlideA, heq]
          | cnot _ _ _ => simp [outSlideA, heq]
          | toffoli _ _ _ _ _ => simp [outSlideA, heq]
          | h u => exact absurd rfl (hnonH u)
        rw [houtEq]; exact hEm)
      (fun hnz => by
        have hne : st.1 ≠ i := fun h => hnz ((eqE_eq_zero_iff rCur rIdx σ).mpr (by omega))
        simp only [outSlideA, hne, ↓reduceIte]
        exact (Runs.skip σ p).mono (Nat.zero_le _))
    have hinc := Runs.inc (w := w) rCur σ p
    rw [hcurEq] at hinc
    refine ((hif.seq hinc).mono ?_).out (by simp)
    have hcEq : cb B (eqE rCur rIdx).cc (eqE rCur rIdx).dd ≤ cb B 150 2 := by
      simp only [eqE, Ex.cc, Ex.dd, Nat.max_self]
      exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
    have h6B : 6 * B + 6 ≤ cb B 12 2 :=
      Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
    have h1le : 1 ≤ cb B 1 2 := le_cb B 1 2
    unfold cb at hcEq h6B h1le ⊢; omega
  have t2 := scan_spec (w := w) B 600 2 (by decide)
    (.seq (ifE (eqE rCur rIdx) (emitQX rG3) .skip) (.inc rCur))
    (.seq (ifE (eqE rCur rIdx) (emitQCNOT rG1 rG3) .skip) (.inc rCur))
    (.seq (ifE (eqE rCur rIdx) (emitQToffoli rG1 rG2 rG3) .skip) (.inc rCur))
    (.seq (ifE (eqE rCur rIdx) (.seq (setE rWire (.reg rG3)) (setE rIsH (.const 1))) .skip) (.inc rCur))
    StA (nxSlideA i) (outSlideA i) hStAc hStA0 hm okA hnxA
    (fun gs st t p ⟨h1, _⟩ => by
      simp only [List.length_cons] at h1
      have hr := hA_nonH (.x t) (emitQX rG3) st _ p
        (by simp (disch := decide) only [StA, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [StA, setR_other]; exact hIdx)
        (by simp (disch := decide) only [StA, setR_other, setR_same])
        (((hStAc st).setR rFL (by decide) 1).setR rG3 (by decide) t.val)
        (by
          have he := emitQX_spec (w := w) B rG3 (by decide) (setR (setR (StA st) rFL 1) rG3 t.val) p
            (((hStAc st).setR rFL (by decide) 1).setR rG3 (by decide) t.val)
            (by simp only [setR_same]; have := t.isLt; omega)
          simp only [setR_same] at he
          exact he.mono (Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))))
        (fun _ h => by cases h)
      have hreg : setR (setR (setR (StA st) rFL 1) rG3 t.val) rCur (st.1 + 1) =
          setR (setR (StA (nxSlideA i (.x t) st)) rFL 1) rG3 t.val := by
        funext j; simp only [nxSlideA, StA, setR]
        repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hreg] at hr; exact hr)
    (fun gs st c0 t h0 p ⟨h1, _⟩ => by
      simp only [List.length_cons] at h1
      have hr := hA_nonH (.cnot c0 t h0) (emitQCNOT rG1 rG3) st _ p
        (by simp (disch := decide) only [StA, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [StA, setR_other]; exact hIdx)
        (by simp (disch := decide) only [StA, setR_other, setR_same])
        ((((hStAc st).setR rFL (by decide) 1).setR rG1 (by decide) c0.val).setR rG3 (by decide) t.val)
        (by
          have he := emitQCNOT_spec (w := w) B rG1 rG3 (by decide) (by decide)
            (setR (setR (setR (StA st) rFL 1) rG1 c0.val) rG3 t.val) p
            ((((hStAc st).setR rFL (by decide) 1).setR rG1 (by decide) c0.val).setR rG3 (by decide) t.val)
            (by simp (disch := decide) only [setR_other, setR_same]; have := c0.isLt; omega)
            (by simp only [setR_same]; have := t.isLt; omega)
          simp (disch := decide) only [setR_other, setR_same] at he
          exact he.mono (Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))))
        (fun _ h => by cases h)
      have hreg : setR (setR (setR (setR (StA st) rFL 1) rG1 c0.val) rG3 t.val) rCur (st.1 + 1) =
          setR (setR (setR (StA (nxSlideA i (.cnot c0 t h0) st)) rFL 1) rG1 c0.val) rG3 t.val := by
        funext j; simp only [nxSlideA, StA, setR]
        repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hreg] at hr; exact hr)
    (fun gs st c1 c2 t h1' h2' p ⟨h1, _⟩ => by
      simp only [List.length_cons] at h1
      have hr := hA_nonH (.toffoli c1 c2 t h1' h2') (emitQToffoli rG1 rG2 rG3) st _ p
        (by simp (disch := decide) only [StA, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [StA, setR_other]; exact hIdx)
        (by simp (disch := decide) only [StA, setR_other, setR_same])
        (((((hStAc st).setR rFL (by decide) 1).setR rG1 (by decide) c1.val).setR rG2 (by decide) c2.val).setR rG3 (by decide) t.val)
        (by
          have he := emitQToffoli_spec (w := w) B rG1 rG2 rG3 (by decide) (by decide) (by decide)
            (setR (setR (setR (setR (StA st) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) p
            (((((hStAc st).setR rFL (by decide) 1).setR rG1 (by decide) c1.val).setR rG2 (by decide) c2.val).setR rG3 (by decide) t.val)
            (by simp (disch := decide) only [setR_other, setR_same]; have := c1.isLt; omega)
            (by simp (disch := decide) only [setR_other, setR_same]; have := c2.isLt; omega)
            (by simp only [setR_same]; have := t.isLt; omega)
          simp (disch := decide) only [setR_other, setR_same] at he
          exact he.mono (Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))))
        (fun _ h => by cases h)
      have hreg : setR (setR (setR (setR (setR (StA st) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) rCur (st.1 + 1) =
          setR (setR (setR (setR (StA (nxSlideA i (.toffoli c1 c2 t h1' h2') st)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val := by
        funext j; simp only [nxSlideA, StA, setR]
        repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hreg] at hr; exact hr)
    (fun gs st t p ⟨h1, h2⟩ => by
      simp only [List.length_cons] at h1
      let σ0 := setR (setR (StA st) rFL 1) rG3 t.val
      have hc0 : Clean σ0 := ((hStAc st).setR rFL (by decide) 1).setR rG3 (by decide) t.val
      let σMid := if st.1 = i then setR (setR σ0 rWire t.val) rIsH 1 else σ0
      have hif := ifE_spec (w := w) B (eqE rCur rIdx)
        (.seq (setE rWire (.reg rG3)) (setE rIsH (.const 1))) .skip σ0 σMid p p (cb B 150 2) []
        (hc0 _ (by decide)) hc0.tz
        ((eqE_good rCur rIdx (by decide) (by decide)).out rCF (by decide) tmps tmps_sub)
        (by simp [eqE, Ex.need])
        (eqE_allLe rCur rIdx σ0 B
          (by simp (disch := decide) only [σ0, StA, setR_other, setR_same]; omega)
          (by simp (disch := decide) only [σ0, StA, setR_other]; omega))
        (fun hz => by
          have heq : st.1 = i := by
            have := (eqE_eq_zero_iff rCur rIdx σ0).mp hz
            simp (disch := decide) only [σ0, StA, setR_other, setR_same, hIdx] at this; exact this
          simp only [σMid, heq, ↓reduceIte]
          have ha := setE_spec (w := w) B rWire (by decide) (.reg rG3) (by decide) σ0 p hc0
            (by simp only [Ex.AllLe, σ0, setR_same]; have := t.isLt; omega)
            (by simp (disch := decide) only [σ0, StA, setR_other, setR_same]; exact h2)
          simp only [Ex.eval, σ0, setR_same] at ha
          have hb := setE_spec (w := w) B rIsH (by decide) (.const 1) (by decide) (setR σ0 rWire t.val) p
            (hc0.setR rWire (by decide) _)
            (by simp only [Ex.AllLe]; omega)
            (by simp (disch := decide) only [σ0, StA, setR_other, setR_same, b2n]; split <;> omega)
          simp only [Ex.eval] at hb
          refine ((ha.seq hb).mono ?_).out (by simp)
          simp only [Ex.cc, Ex.dd]
          have a1 : cb B (14 + 20) (max 1 1) ≤ cb B 60 2 := Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
          have a2 : cb B (1 + 20) (max 0 1) ≤ cb B 60 2 := Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
          unfold cb at a1 a2 ⊢; omega)
        (fun hnz => by
          have hne : st.1 ≠ i := by
            intro h; apply hnz; apply (eqE_eq_zero_iff rCur rIdx σ0).mpr
            simp (disch := decide) only [σ0, StA, setR_other, setR_same, hIdx, h]
          simp only [σMid, hne, ↓reduceIte]
          exact (Runs.skip σ0 p).mono (Nat.zero_le _))
      have hinc := Runs.inc (w := w) rCur σMid p
      have hreg : setR σMid rCur (σMid rCur + 1) = setR (setR (StA (nxSlideA i (.h t) st)) rFL 1) rG3 t.val := by
        by_cases heq : st.1 = i
        · funext j; simp only [σMid, σ0, nxSlideA, heq, ↓reduceIte, StA, b2n, setR]
          repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
        · funext j; simp only [σMid, σ0, nxSlideA, heq, ↓reduceIte, StA, setR]
          repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hreg] at hinc
      have houtNil : outSlideA i (.h t) st = [] := by simp [outSlideA]
      rw [houtNil]
      refine ((hif.seq hinc).mono ?_).out (by simp)
      have hcEq : cb B (eqE rCur rIdx).cc (eqE rCur rIdx).dd ≤ cb B 150 2 := by
        simp only [eqE, Ex.cc, Ex.dd, Nat.max_self]
        exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
      have h6B : 6 * B + 6 ≤ cb B 12 2 :=
        Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
      have h1le : 1 ≤ cb B 1 2 := le_cb B 1 2
      unfold cb at hcEq h6B h1le ⊢; omega)
    c.gates (0, false, 0) (encodeHeader c.ancillas c.output.val) hw_split hL (by simp [okA])
  have hStA_init : StA (0, false, 0) = σi := by
    simp only [StA, b2n, Bool.false_eq_true, ↓reduceIte]
    rw [setR_of_eq σi rCur 0 hCur0, setR_of_eq σi rIsH 0 hIsH0, setR_of_eq σi rWire 0 hWire0]
  rw [hStA_init] at t2
  exact t2

private theorem nxSlideB_fst {m : Nat} (idx : Nat) (w : Fin m) (g : QGate m) (st : Nat × Bool × Nat) :
    (nxSlideB idx w g st).1 = st.1 + 1 := by
  unfold nxSlideB
  by_cases h1 : st.1 < idx
  · simp [h1]
  · simp only [h1, ↓reduceIte]; split <;> rfl

private theorem scanB_step_nonH {m : Nat} (B i : Nat) (u : Fin m)
    (g : QGate m) (hnh : ∀ t, g ≠ .h t)
    (touchCond : Stmt NR → Stmt NR) (σ0 : Regs NR) (p : Nat) (st : Nat × Bool × Nat)
    (hc0 : Clean σ0) (_hB2 : 2 ≤ B) (hiB : i ≤ B) (hcurB : st.1 ≤ B) (_hseenB : st.2.2 ≤ 2)
    (hIdx : σ0 rIdx = i) (hCur : σ0 rCur = st.1) (hPar : σ0 rPar = b2n st.2.1) (hSeen : σ0 rSeen = st.2.2)
    (hTouchClear : ∀ (σMid : Regs NR),
      (touchesGate g u = true → σMid = setR σ0 rPar 0) →
      (touchesGate g u = false → σMid = σ0) →
      Runs w (touchCond (clear rPar)) σ0 p σMid p (cb B 800 2) [])
    (hTouchSeen : ∀ (σMid : Regs NR),
      (touchesGate g u = true → σMid = setR σ0 rSeen 2) →
      (touchesGate g u = false → σMid = σ0) →
      Runs w (touchCond (setE rSeen (.const 2))) σ0 p σMid p (cb B 800 2) []) :
    Runs w (scanBGate touchCond (clear rPar) (setE rSeen (.const 2))) σ0 p
      (setR (setR (setR σ0 rPar (b2n (nxSlideB i u g st).2.1)) rSeen (nxSlideB i u g st).2.2)
        rCur (st.1 + 1)) p (cb B 1100 2) [] := by
  let σMid := setR (setR σ0 rPar (b2n (nxSlideB i u g st).2.1)) rSeen (nxSlideB i u g st).2.2
  have hrun := scanBGate_spec (w := w) B touchCond (clear rPar) (setE rSeen (.const 2)) σ0 σMid p hc0
    (by omega) (by omega)
    (fun hlt => by
      rw [hCur, hIdx] at hlt
      apply hTouchClear
      · intro htg
        have hpar : (nxSlideB i u g st).2.1 = false := by
          simp only [nxSlideB, hlt, ↓reduceIte]
          cases g with
          | x _ => simp [parityStep, htg]
          | cnot _ _ _ => simp [parityStep, htg]
          | toffoli _ _ _ _ _ => simp [parityStep, htg]
          | h t => exact absurd rfl (hnh t)
        have hseen : (nxSlideB i u g st).2.2 = st.2.2 := by simp [nxSlideB, hlt]
        simp only [σMid, hpar, hseen, b2n, Bool.false_eq_true, ↓reduceIte]
        exact setR_of_eq _ rSeen st.2.2 (by simp (disch := decide) only [setR_other]; exact hSeen)
      · intro htg
        have hpar : (nxSlideB i u g st).2.1 = st.2.1 := by
          simp only [nxSlideB, hlt, ↓reduceIte, parityStep_of_disj u st.2.1 g htg]
        have hseen : (nxSlideB i u g st).2.2 = st.2.2 := by simp [nxSlideB, hlt]
        simp only [σMid, hpar, hseen]
        rw [setR_of_eq σ0 rPar (b2n st.2.1) hPar, setR_of_eq σ0 rSeen st.2.2 hSeen])
    (fun hgt hs0 => by
      rw [hCur, hIdx] at hgt; rw [hSeen] at hs0
      have hnotLt : ¬ st.1 < i := by omega
      apply hTouchSeen
      · intro htg
        have hpar : (nxSlideB i u g st).2.1 = st.2.1 := by simp [nxSlideB, hnotLt, hgt, hs0, htg]
        have hseen : (nxSlideB i u g st).2.2 = 2 := by
          cases g with
          | x _ => simp [nxSlideB, hnotLt, hgt, hs0, htg]
          | cnot _ _ _ => simp [nxSlideB, hnotLt, hgt, hs0, htg]
          | toffoli _ _ _ _ _ => simp [nxSlideB, hnotLt, hgt, hs0, htg]
          | h t => exact absurd rfl (hnh t)
        simp only [σMid, hpar, hseen]
        rw [setR_of_eq σ0 rPar (b2n st.2.1) hPar]
      · intro htg
        have hpar : (nxSlideB i u g st).2.1 = st.2.1 := by simp [nxSlideB, hnotLt, hgt, hs0, htg]
        have hseen : (nxSlideB i u g st).2.2 = st.2.2 := by simp [nxSlideB, hnotLt, hgt, hs0, htg]
        simp only [σMid, hpar, hseen]
        rw [setR_of_eq σ0 rPar (b2n st.2.1) hPar, setR_of_eq σ0 rSeen st.2.2 hSeen])
    (fun h1 h2 => by
      rw [hCur, hIdx] at h1 h2; rw [hSeen] at h2
      have h2' : ¬ (i < st.1 ∧ st.2.2 = 0 ∧ touchesGate g u = true) := fun ⟨a, b, _⟩ => h2 ⟨a, b⟩
      have hpar : (nxSlideB i u g st).2.1 = st.2.1 := by simp [nxSlideB, h1, h2']
      have hseen : (nxSlideB i u g st).2.2 = st.2.2 := by simp [nxSlideB, h1, h2']
      simp only [σMid, hpar, hseen]
      rw [setR_of_eq σ0 rPar (b2n st.2.1) hPar, setR_of_eq σ0 rSeen st.2.2 hSeen])
  have hcurMid : σMid rCur = st.1 := by simp (disch := decide) only [σMid, setR_other]; exact hCur
  rw [hcurMid] at hrun
  exact hrun

private theorem scanB_step_h {m : Nat} (B i : Nat) (u t : Fin m)
    (σ0 : Regs NR) (p : Nat) (st : Nat × Bool × Nat)
    (hc0 : Clean σ0) (hB2 : 2 ≤ B) (hiB : i ≤ B) (hcurB : st.1 ≤ B) (_hseenB : st.2.2 ≤ 2)
    (htB : t.val ≤ B) (huB : u.val ≤ B)
    (hIdx : σ0 rIdx = i) (hCur : σ0 rCur = st.1) (hPar : σ0 rPar = b2n st.2.1) (hSeen : σ0 rSeen = st.2.2)
    (hG3 : σ0 rG3 = t.val) (hWire : σ0 rWire = u.val) :
    Runs w (scanBGate (touch1 rG3) flipPar (setE rSeen (.const 1))) σ0 p
      (setR (setR (setR σ0 rPar (b2n (nxSlideB i u (.h t) st).2.1)) rSeen (nxSlideB i u (.h t) st).2.2)
        rCur (st.1 + 1)) p (cb B 1100 2) [] := by
  let σMid := setR (setR σ0 rPar (b2n (nxSlideB i u (.h t) st).2.1)) rSeen (nxSlideB i u (.h t) st).2.2
  have hrun := scanBGate_spec (w := w) B (touch1 rG3) flipPar (setE rSeen (.const 1)) σ0 σMid p hc0
    (by omega) (by omega)
    (fun hlt => by
      rw [hCur, hIdx] at hlt
      exact (touch1_spec B 100 rG3 (by decide) flipPar σ0 σMid p hc0 (by omega) (by omega)
        (fun heq => by
          rw [hG3, hWire] at heq
          have htu : t = u := Fin.ext heq
          have hpar : (nxSlideB i u (.h t) st).2.1 = !st.2.1 := by simp [nxSlideB, hlt, parityStep, htu]
          have hseen : (nxSlideB i u (.h t) st).2.2 = st.2.2 := by simp [nxSlideB, hlt]
          have hMid : σMid = setR σ0 rPar (1 - σ0 rPar) := by
            simp only [σMid, hpar, hseen, hPar, b2n_not]
            exact setR_of_eq _ rSeen st.2.2 (by simp (disch := decide) only [setR_other]; exact hSeen)
          rw [hMid]; exact flipPar_spec B σ0 p hc0 (by rw [hPar]; unfold b2n; split <;> omega) (by omega))
        (fun hne => by
          rw [hG3, hWire] at hne
          have htu : t ≠ u := fun h => hne (congrArg Fin.val h)
          have hpar : (nxSlideB i u (.h t) st).2.1 = st.2.1 := by simp [nxSlideB, hlt, parityStep, beq_false_of_ne htu]
          have hseen : (nxSlideB i u (.h t) st).2.2 = st.2.2 := by simp [nxSlideB, hlt]
          simp only [σMid, hpar, hseen]
          rw [setR_of_eq σ0 rPar (b2n st.2.1) hPar, setR_of_eq σ0 rSeen st.2.2 hSeen])).mono (cb_c (by omega)))
    (fun hgt hs0 => by
      rw [hCur, hIdx] at hgt; rw [hSeen] at hs0
      have hnotLt : ¬ st.1 < i := by omega
      exact (touch1_spec B 100 rG3 (by decide) (setE rSeen (.const 1)) σ0 σMid p hc0 (by omega) (by omega)
        (fun heq => by
          rw [hG3, hWire] at heq
          have htu : t = u := Fin.ext heq
          have hpar : (nxSlideB i u (.h t) st).2.1 = st.2.1 := by simp [nxSlideB, hnotLt, hgt, hs0, touchesGate, htu]
          have hseen : (nxSlideB i u (.h t) st).2.2 = 1 := by simp [nxSlideB, hnotLt, hgt, hs0, touchesGate, htu]
          have hMid : σMid = setR σ0 rSeen 1 := by
            simp only [σMid, hpar, hseen]; rw [setR_of_eq σ0 rPar (b2n st.2.1) hPar]
          rw [hMid]; exact setSeen_spec B 1 σ0 p hc0 (by omega) (by omega) hB2)
        (fun hne => by
          rw [hG3, hWire] at hne
          have htu : t ≠ u := fun h => hne (congrArg Fin.val h)
          have hpar : (nxSlideB i u (.h t) st).2.1 = st.2.1 := by simp [nxSlideB, hnotLt, hgt, hs0, touchesGate, beq_false_of_ne htu]
          have hseen : (nxSlideB i u (.h t) st).2.2 = st.2.2 := by simp [nxSlideB, hnotLt, hgt, hs0, touchesGate, beq_false_of_ne htu]
          simp only [σMid, hpar, hseen]
          rw [setR_of_eq σ0 rPar (b2n st.2.1) hPar, setR_of_eq σ0 rSeen st.2.2 hSeen])).mono (cb_c (by omega)))
    (fun h1 h2 => by
      rw [hCur, hIdx] at h1 h2; rw [hSeen] at h2
      have h2' : ¬ (i < st.1 ∧ st.2.2 = 0 ∧ touchesGate (.h t) u = true) := fun ⟨a, b, _⟩ => h2 ⟨a, b⟩
      have hpar : (nxSlideB i u (.h t) st).2.1 = st.2.1 := by simp [nxSlideB, h1, h2']
      have hseen : (nxSlideB i u (.h t) st).2.2 = st.2.2 := by simp [nxSlideB, h1, h2']
      simp only [σMid, hpar, hseen]
      rw [setR_of_eq σ0 rPar (b2n st.2.1) hPar, setR_of_eq σ0 rSeen st.2.2 hSeen])
  have hcurMid : σMid rCur = st.1 := by simp (disch := decide) only [σMid, setR_other]; exact hCur
  rw [hcurMid] at hrun
  exact hrun

private theorem scanB_spec {n : Nat} (c : QuantumCircuit n) (B i : Nat) (u : Fin (n + c.ancillas))
    (σH : Regs NR) (hcH : Clean σH) (hi : i < c.gates.length)
    (hm : n + c.ancillas ≤ B) (hL : c.gates.length + 1 ≤ B) (hB2 : 2 ≤ B)
    (hIdx : σH rIdx = i) (hWire : σH rWire = u.val)
    (hCur0 : σH rCur = 0) (hPar0 : σH rPar = 0) (hSeen0 : σH rSeen = 0)
    (hFL0 : σH rFL = 0) (hG10 : σH rG1 = 0) (hG20 : σH rG2 = 0) (hG30 : σH rG3 = 0) :
    let w := encodeQuantumCircuit c
    let StB : Nat × Bool × Nat → Regs NR := fun st =>
      setR (setR (setR σH rCur st.1) rPar (b2n st.2.1)) rSeen st.2.2
    Runs w scanB σH (encodeHeader c.ancillas c.output.val).length
      (StB (c.gates.length, parityFold u false (c.gates.take i), nextTouch u (c.gates.drop (i + 1))))
      w.length (cb B 2000 3) [] := by
  intro w StB
  have hw_split : w = encodeHeader c.ancillas c.output.val ++ encodeQuantumGates c.gates := rfl
  have huB : u.val ≤ B := by have := u.isLt; omega
  have hStBc : ∀ st, Clean (StB st) := fun st =>
    ((hcH.setR rCur (by decide) _).setR rPar (by decide) _).setR rSeen (by decide) _
  have hStB0 : ∀ st, StB st rFL = 0 ∧ StB st rG1 = 0 ∧ StB st rG2 = 0 ∧ StB st rG3 = 0 := by
    intro st; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [StB, setR_other] <;> assumption
  let okB : List (QGate (n + c.ancillas)) → Nat × Bool × Nat → Prop :=
    fun gs st => st.1 + gs.length ≤ c.gates.length ∧ st.2.2 ≤ 2
  have hnxB : ∀ g gs st, okB (g :: gs) st → okB gs (nxSlideB i u g st) := by
    intro g gs ⟨cur, par, seen⟩ ⟨h1, h2⟩
    simp only [okB, nxSlideB, List.length_cons] at h1 ⊢
    split
    · exact ⟨by omega, h2⟩
    · split
      · exact ⟨by omega, by cases g <;> simp⟩
      · exact ⟨by omega, h2⟩
  have b2 := scan_spec (w := w) B 1100 2 (by decide)
    (scanBGate (touch1 rG3) (clear rPar) (setE rSeen (.const 2)))
    (scanBGate (touch2 rG1 rG3) (clear rPar) (setE rSeen (.const 2)))
    (scanBGate (touch3 rG1 rG2 rG3) (clear rPar) (setE rSeen (.const 2)))
    (scanBGate (touch1 rG3) flipPar (setE rSeen (.const 1)))
    StB (nxSlideB i u) (fun _ _ => []) hStBc hStB0 hm okB hnxB
    (fun gs st t p ⟨h1, h2⟩ => by
      simp only [List.length_cons] at h1
      let σ0 := setR (setR (StB st) rFL 1) rG3 t.val
      have hc0 : Clean σ0 := ((hStBc st).setR rFL (by decide) 1).setR rG3 (by decide) t.val
      have hrun := scanB_step_nonH (w := w) B i u (.x t) (fun _ h => by cases h) (touch1 rG3) σ0 p st hc0 hB2
        (by omega) (by omega) h2
        (by simp (disch := decide) only [σ0, StB, setR_other, hIdx])
        (by simp (disch := decide) only [σ0, StB, setR_other, setR_same])
        (by simp (disch := decide) only [σ0, StB, setR_other, setR_same])
        (by simp (disch := decide) only [σ0, StB, setR_other, setR_same])
        (fun σMid hY hN => (touch1_spec B 100 rG3 (by decide) (clear rPar) σ0 σMid p hc0
          (by simp only [σ0, setR_same]; have := t.isLt; omega)
          (by simp (disch := decide) only [σ0, StB, setR_other, hWire]; exact huB)
          (fun heq => by
            simp (disch := decide) only [σ0, StB, setR_other, setR_same, hWire] at heq
            rw [hY (by simp [touchesGate, Fin.ext heq])]
            exact clearPar_spec B σ0 p (by simp (disch := decide) only [σ0, StB, setR_other, setR_same, b2n]; split <;> omega))
          (fun hne => by
            simp (disch := decide) only [σ0, StB, setR_other, setR_same, hWire] at hne
            exact hN (by simp [touchesGate, beq_false_of_ne (fun h => hne (congrArg Fin.val h))]))).mono (cb_c (by omega)))
        (fun σMid hY hN => (touch1_spec B 100 rG3 (by decide) (setE rSeen (.const 2)) σ0 σMid p hc0
          (by simp only [σ0, setR_same]; have := t.isLt; omega)
          (by simp (disch := decide) only [σ0, StB, setR_other, hWire]; exact huB)
          (fun heq => by
            simp (disch := decide) only [σ0, StB, setR_other, setR_same, hWire] at heq
            rw [hY (by simp [touchesGate, Fin.ext heq])]
            exact setSeen_spec B 2 σ0 p hc0 (by simp (disch := decide) only [σ0, StB, setR_other, setR_same]; exact h2) (by omega) hB2)
          (fun hne => by
            simp (disch := decide) only [σ0, StB, setR_other, setR_same, hWire] at hne
            exact hN (by simp [touchesGate, beq_false_of_ne (fun h => hne (congrArg Fin.val h))]))).mono (cb_c (by omega)))
      have hreg : setR (setR (setR σ0 rPar (b2n (nxSlideB i u (.x t) st).2.1)) rSeen (nxSlideB i u (.x t) st).2.2) rCur (st.1 + 1) =
          setR (setR (StB (nxSlideB i u (.x t) st)) rFL 1) rG3 t.val := by
        funext j; simp only [σ0, StB, nxSlideB_fst, setR]
        repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hreg] at hrun; exact hrun)
    (fun gs st c0 t h0 p ⟨h1, h2⟩ => by
      simp only [List.length_cons] at h1
      let σ0 := setR (setR (setR (StB st) rFL 1) rG1 c0.val) rG3 t.val
      have hc0 : Clean σ0 := (((hStBc st).setR rFL (by decide) 1).setR rG1 (by decide) c0.val).setR rG3 (by decide) t.val
      have hrun := scanB_step_nonH (w := w) B i u (.cnot c0 t h0) (fun _ h => by cases h) (touch2 rG1 rG3) σ0 p st hc0 hB2
        (by omega) (by omega) h2
        (by simp (disch := decide) only [σ0, StB, setR_other, hIdx])
        (by simp (disch := decide) only [σ0, StB, setR_other, setR_same])
        (by simp (disch := decide) only [σ0, StB, setR_other, setR_same])
        (by simp (disch := decide) only [σ0, StB, setR_other, setR_same])
        (fun σMid hY hN => (touch2_spec B 100 rG1 rG3 (by decide) (by decide) (clear rPar) σ0 σMid p hc0
          (by simp (disch := decide) only [σ0, setR_other, setR_same]; have := c0.isLt; omega)
          (by simp only [σ0, setR_same]; have := t.isLt; omega)
          (by simp (disch := decide) only [σ0, StB, setR_other, hWire]; exact huB)
          (fun heq => by
            simp (disch := decide) only [σ0, StB, setR_other, setR_same, hWire] at heq
            rw [hY (by rcases heq with h | h <;> simp [touchesGate, Fin.ext h])]
            exact clearPar_spec B σ0 p (by simp (disch := decide) only [σ0, StB, setR_other, setR_same, b2n]; split <;> omega))
          (fun h1' h2' => by
            simp (disch := decide) only [σ0, StB, setR_other, setR_same, hWire] at h1' h2'
            exact hN (by simp [touchesGate, beq_false_of_ne (fun h => h1' (congrArg Fin.val h)), beq_false_of_ne (fun h => h2' (congrArg Fin.val h))]))).mono (cb_c (by omega)))
        (fun σMid hY hN => (touch2_spec B 100 rG1 rG3 (by decide) (by decide) (setE rSeen (.const 2)) σ0 σMid p hc0
          (by simp (disch := decide) only [σ0, setR_other, setR_same]; have := c0.isLt; omega)
          (by simp only [σ0, setR_same]; have := t.isLt; omega)
          (by simp (disch := decide) only [σ0, StB, setR_other, hWire]; exact huB)
          (fun heq => by
            simp (disch := decide) only [σ0, StB, setR_other, setR_same, hWire] at heq
            rw [hY (by rcases heq with h | h <;> simp [touchesGate, Fin.ext h])]
            exact setSeen_spec B 2 σ0 p hc0 (by simp (disch := decide) only [σ0, StB, setR_other, setR_same]; exact h2) (by omega) hB2)
          (fun h1' h2' => by
            simp (disch := decide) only [σ0, StB, setR_other, setR_same, hWire] at h1' h2'
            exact hN (by simp [touchesGate, beq_false_of_ne (fun h => h1' (congrArg Fin.val h)), beq_false_of_ne (fun h => h2' (congrArg Fin.val h))]))).mono (cb_c (by omega)))
      have hreg : setR (setR (setR σ0 rPar (b2n (nxSlideB i u (.cnot c0 t h0) st).2.1)) rSeen (nxSlideB i u (.cnot c0 t h0) st).2.2) rCur (st.1 + 1) =
          setR (setR (setR (StB (nxSlideB i u (.cnot c0 t h0) st)) rFL 1) rG1 c0.val) rG3 t.val := by
        funext j; simp only [σ0, StB, nxSlideB_fst, setR]
        repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hreg] at hrun; exact hrun)
    (fun gs st c1 c2 t h1' h2' p ⟨h1, h2⟩ => by
      simp only [List.length_cons] at h1
      let σ0 := setR (setR (setR (setR (StB st) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val
      have hc0 : Clean σ0 := ((((hStBc st).setR rFL (by decide) 1).setR rG1 (by decide) c1.val).setR rG2 (by decide) c2.val).setR rG3 (by decide) t.val
      have hrun := scanB_step_nonH (w := w) B i u (.toffoli c1 c2 t h1' h2') (fun _ h => by cases h) (touch3 rG1 rG2 rG3) σ0 p st hc0 hB2
        (by omega) (by omega) h2
        (by simp (disch := decide) only [σ0, StB, setR_other, hIdx])
        (by simp (disch := decide) only [σ0, StB, setR_other, setR_same])
        (by simp (disch := decide) only [σ0, StB, setR_other, setR_same])
        (by simp (disch := decide) only [σ0, StB, setR_other, setR_same])
        (fun σMid hY hN => (touch3_spec B 100 rG1 rG2 rG3 (by decide) (by decide) (by decide) (clear rPar) σ0 σMid p hc0
          (by simp (disch := decide) only [σ0, setR_other, setR_same]; have := c1.isLt; omega)
          (by simp (disch := decide) only [σ0, setR_other, setR_same]; have := c2.isLt; omega)
          (by simp only [σ0, setR_same]; have := t.isLt; omega)
          (by simp (disch := decide) only [σ0, StB, setR_other, hWire]; exact huB)
          (fun heq => by
            simp (disch := decide) only [σ0, StB, setR_other, setR_same, hWire] at heq
            rw [hY (by rcases heq with h | h | h <;> simp [touchesGate, Fin.ext h])]
            exact clearPar_spec B σ0 p (by simp (disch := decide) only [σ0, StB, setR_other, setR_same, b2n]; split <;> omega))
          (fun h1'' h2'' h3'' => by
            simp (disch := decide) only [σ0, StB, setR_other, setR_same, hWire] at h1'' h2'' h3''
            exact hN (by simp [touchesGate, beq_false_of_ne (fun h => h1'' (congrArg Fin.val h)), beq_false_of_ne (fun h => h2'' (congrArg Fin.val h)), beq_false_of_ne (fun h => h3'' (congrArg Fin.val h))]))).mono (cb_c (by omega)))
        (fun σMid hY hN => (touch3_spec B 100 rG1 rG2 rG3 (by decide) (by decide) (by decide) (setE rSeen (.const 2)) σ0 σMid p hc0
          (by simp (disch := decide) only [σ0, setR_other, setR_same]; have := c1.isLt; omega)
          (by simp (disch := decide) only [σ0, setR_other, setR_same]; have := c2.isLt; omega)
          (by simp only [σ0, setR_same]; have := t.isLt; omega)
          (by simp (disch := decide) only [σ0, StB, setR_other, hWire]; exact huB)
          (fun heq => by
            simp (disch := decide) only [σ0, StB, setR_other, setR_same, hWire] at heq
            rw [hY (by rcases heq with h | h | h <;> simp [touchesGate, Fin.ext h])]
            exact setSeen_spec B 2 σ0 p hc0 (by simp (disch := decide) only [σ0, StB, setR_other, setR_same]; exact h2) (by omega) hB2)
          (fun h1'' h2'' h3'' => by
            simp (disch := decide) only [σ0, StB, setR_other, setR_same, hWire] at h1'' h2'' h3''
            exact hN (by simp [touchesGate, beq_false_of_ne (fun h => h1'' (congrArg Fin.val h)), beq_false_of_ne (fun h => h2'' (congrArg Fin.val h)), beq_false_of_ne (fun h => h3'' (congrArg Fin.val h))]))).mono (cb_c (by omega)))
      have hreg : setR (setR (setR σ0 rPar (b2n (nxSlideB i u (.toffoli c1 c2 t h1' h2') st).2.1)) rSeen (nxSlideB i u (.toffoli c1 c2 t h1' h2') st).2.2) rCur (st.1 + 1) =
          setR (setR (setR (setR (StB (nxSlideB i u (.toffoli c1 c2 t h1' h2') st)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val := by
        funext j; simp only [σ0, StB, nxSlideB_fst, setR]
        repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hreg] at hrun; exact hrun)
    (fun gs st t p ⟨h1, h2⟩ => by
      simp only [List.length_cons] at h1
      let σ0 := setR (setR (StB st) rFL 1) rG3 t.val
      have hc0 : Clean σ0 := ((hStBc st).setR rFL (by decide) 1).setR rG3 (by decide) t.val
      have hrun := scanB_step_h (w := w) B i u t σ0 p st hc0 hB2 (by omega) (by omega) h2 (by have := t.isLt; omega) huB
        (by simp (disch := decide) only [σ0, StB, setR_other, hIdx])
        (by simp (disch := decide) only [σ0, StB, setR_other, setR_same])
        (by simp (disch := decide) only [σ0, StB, setR_other, setR_same])
        (by simp (disch := decide) only [σ0, StB, setR_other, setR_same])
        (by simp only [σ0, setR_same])
        (by simp (disch := decide) only [σ0, StB, setR_other, hWire])
      have hreg : setR (setR (setR σ0 rPar (b2n (nxSlideB i u (.h t) st).2.1)) rSeen (nxSlideB i u (.h t) st).2.2) rCur (st.1 + 1) =
          setR (setR (StB (nxSlideB i u (.h t) st)) rFL 1) rG3 t.val := by
        funext j; simp only [σ0, StB, nxSlideB_fst, setR]
        repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hreg] at hrun; exact hrun)
    c.gates (0, false, 0) (encodeHeader c.ancillas c.output.val) hw_split hL (by simp [okB])
  have hStB_init : StB (0, false, 0) = σH := by
    simp only [StB, b2n, Bool.false_eq_true, ↓reduceIte]
    rw [setR_of_eq σH rCur 0 hCur0, setR_of_eq σH rPar 0 hPar0, setR_of_eq σH rSeen 0 hSeen0]
  have hOutNilB : ∀ (gs : List (QGate (n + c.ancillas))) a, scanOut (fun _ _ => ([] : List OutSym)) (nxSlideB i u) gs a = [] := by
    intro gs; induction gs with | nil => intro _; rfl | cons _ _ ih => intro _; simp [scanOut, ih]
  have hSpecB := scanFold_nxSlideB_spec i u c.gates 0 false (Nat.zero_le i) (by omega)
  simp only [Nat.sub_zero, Nat.zero_add] at hSpecB
  rw [hStB_init, hSpecB, hOutNilB] at b2
  exact b2
private theorem slideIter_spec {n : Nat} (c : QuantumCircuit n) (B i : Nat) (σi : Regs NR)
    (hci : Clean σi) (hi : i < c.gates.length)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B)
    (hIdx : σi rIdx = i) (hOut : σi rOut = c.output.val)
    (hCur0 : σi rCur = 0) (hIsH0 : σi rIsH = 0) (hWire0 : σi rWire = 0)
    (hPar0 : σi rPar = 0) (hSeen0 : σi rSeen = 0) (hSkip0 : σi rSkip = 0)
    (hFL0 : σi rFL = 0) (hG10 : σi rG1 = 0) (hG20 : σi rG2 = 0) (hG30 : σi rG3 = 0) :
    Runs (encodeQuantumCircuit c) slideIter σi (encodeQuantumCircuit c).length
      σi (encodeQuantumCircuit c).length (cb B 6000 3) (filterSlideAt c.output c.gates i) := by
  let w := encodeQuantumCircuit c
  have hm : n + c.ancillas ≤ B := by omega
  have hout : c.output.val ≤ B := by have := c.output.isLt; omega
  have hAnc : c.ancillas ≤ B := by omega
  have hW : w.length ≤ B := by dsimp [w]; omega
  have hL : c.gates.length + 1 ≤ B := by omega
  let StA : Nat × Bool × Nat → Regs NR := fun st =>
    setR (setR (setR σi rCur st.1) rIsH (b2n st.2.1)) rWire st.2.2
  have t1 := skipHdr_spec c B rSkip (by decide) σi w.length hci hSkip0 hW hAnc hout
  have t2 := scanA_spec c B i σi hci hi hm hL hIdx hCur0 hIsH0 hWire0 hFL0 hG10 hG20 hG30
  have hSpecA := scanFold_nxSlideA_spec i c.gates 0 (Nat.zero_le i) (by omega)
  simp only [Nat.sub_zero, Nat.zero_add] at hSpecA
  have hget : ∃ g, c.gates[i]? = some g := ⟨c.gates[i], List.getElem?_eq_getElem hi⟩
  rcases hget with ⟨gi, hgi⟩
  rw [hgi] at hSpecA
  cases gi with
  | x t =>
    obtain ⟨hFA, hOA⟩ := hSpecA
    rw [hFA, hOA] at t2
    have t3 := clear_spec (w := w) rCur (StA (c.gates.length, false, 0)) w.length
    have hcl : setR (StA (c.gates.length, false, 0)) rCur 0 = σi := by
      funext j; simp only [StA, b2n, Bool.false_eq_true, ↓reduceIte, setR]
      by_cases hj : j = rCur
      · subst hj; exact hCur0.symm
      · by_cases h1 : j = rWire
        · subst h1; simp [hj, hWire0]
        · by_cases h2 : j = rIsH
          · subst h2; simp [hj, h1, hIsH0]
          · simp [hj, h1, h2]
    rw [hcl] at t3
    have t4 := Runs.ifZT (w := w) (r := rIsH) (a := .skip)
      (b := .seq (skipHdr rSkip) (.seq scanB (.seq maybeEmitH (.seq (clear rCur) (.seq (clear rPar) (.seq (clear rSeen) (.seq (clear rWire) (clear rIsH))))))))
      hIsH0 (Runs.skip σi w.length)
    have hfilt : filterSlideAt c.output c.gates i = encodeQuantumGate (.x t) := by simp [filterSlideAt, hgi, keepGate]
    rw [hfilt]
    refine ((t1.seq (t2.seq (t3.seq t4))).mono ?_).out (by simp)
    have a1 : cb B 430 2 ≤ cb B 430 3 := cb_d (by omega)
    have a3 : 6 * StA (c.gates.length, false, 0) rCur + 2 ≤ cb B 8 3 := by
      simp (disch := decide) only [StA, setR_other, setR_same]
      exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (cb_d (d := 1) (d' := 3) (by omega))
    have a4 : 2 ≤ cb B 2 3 := le_cb B 2 3
    unfold cb at a1 a3 a4 ⊢; omega
  | cnot c0 t h0 =>
    obtain ⟨hFA, hOA⟩ := hSpecA
    rw [hFA, hOA] at t2
    have t3 := clear_spec (w := w) rCur (StA (c.gates.length, false, 0)) w.length
    have hcl : setR (StA (c.gates.length, false, 0)) rCur 0 = σi := by
      funext j; simp only [StA, b2n, Bool.false_eq_true, ↓reduceIte, setR]
      by_cases hj : j = rCur
      · subst hj; exact hCur0.symm
      · by_cases h1 : j = rWire
        · subst h1; simp [hj, hWire0]
        · by_cases h2 : j = rIsH
          · subst h2; simp [hj, h1, hIsH0]
          · simp [hj, h1, h2]
    rw [hcl] at t3
    have t4 := Runs.ifZT (w := w) (r := rIsH) (a := .skip)
      (b := .seq (skipHdr rSkip) (.seq scanB (.seq maybeEmitH (.seq (clear rCur) (.seq (clear rPar) (.seq (clear rSeen) (.seq (clear rWire) (clear rIsH))))))))
      hIsH0 (Runs.skip σi w.length)
    have hfilt : filterSlideAt c.output c.gates i = encodeQuantumGate (.cnot c0 t h0) := by simp [filterSlideAt, hgi, keepGate]
    rw [hfilt]
    refine ((t1.seq (t2.seq (t3.seq t4))).mono ?_).out (by simp)
    have a1 : cb B 430 2 ≤ cb B 430 3 := cb_d (by omega)
    have a3 : 6 * StA (c.gates.length, false, 0) rCur + 2 ≤ cb B 8 3 := by
      simp (disch := decide) only [StA, setR_other, setR_same]
      exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (cb_d (d := 1) (d' := 3) (by omega))
    have a4 : 2 ≤ cb B 2 3 := le_cb B 2 3
    unfold cb at a1 a3 a4 ⊢; omega
  | toffoli c1 c2 t h1' h2' =>
    obtain ⟨hFA, hOA⟩ := hSpecA
    rw [hFA, hOA] at t2
    have t3 := clear_spec (w := w) rCur (StA (c.gates.length, false, 0)) w.length
    have hcl : setR (StA (c.gates.length, false, 0)) rCur 0 = σi := by
      funext j; simp only [StA, b2n, Bool.false_eq_true, ↓reduceIte, setR]
      by_cases hj : j = rCur
      · subst hj; exact hCur0.symm
      · by_cases h1 : j = rWire
        · subst h1; simp [hj, hWire0]
        · by_cases h2 : j = rIsH
          · subst h2; simp [hj, h1, hIsH0]
          · simp [hj, h1, h2]
    rw [hcl] at t3
    have t4 := Runs.ifZT (w := w) (r := rIsH) (a := .skip)
      (b := .seq (skipHdr rSkip) (.seq scanB (.seq maybeEmitH (.seq (clear rCur) (.seq (clear rPar) (.seq (clear rSeen) (.seq (clear rWire) (clear rIsH))))))))
      hIsH0 (Runs.skip σi w.length)
    have hfilt : filterSlideAt c.output c.gates i = encodeQuantumGate (.toffoli c1 c2 t h1' h2') := by simp [filterSlideAt, hgi, keepGate]
    rw [hfilt]
    refine ((t1.seq (t2.seq (t3.seq t4))).mono ?_).out (by simp)
    have a1 : cb B 430 2 ≤ cb B 430 3 := cb_d (by omega)
    have a3 : 6 * StA (c.gates.length, false, 0) rCur + 2 ≤ cb B 8 3 := by
      simp (disch := decide) only [StA, setR_other, setR_same]
      exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (cb_d (d := 1) (d' := 3) (by omega))
    have a4 : 2 ≤ cb B 2 3 := le_cb B 2 3
    unfold cb at a1 a3 a4 ⊢; omega
  | h u =>
    obtain ⟨hFA, hOA⟩ := hSpecA
    rw [hFA, hOA] at t2
    have t3 := clear_spec (w := w) rCur (StA (c.gates.length, true, u.val)) w.length
    let σH := setR (setR σi rIsH 1) rWire u.val
    have hcH : Clean σH := (hci.setR rIsH (by decide) 1).setR rWire (by decide) u.val
    have hcl : setR (StA (c.gates.length, true, u.val)) rCur 0 = σH := by
      funext j; simp only [StA, σH, b2n, ↓reduceIte, setR]
      by_cases hj : j = rCur
      · subst hj; exact hCur0.symm
      · by_cases h1 : j = rWire
        · subst h1; simp [hj]
        · by_cases h2 : j = rIsH
          · subst h2; simp [hj, h1]
          · simp [hj, h1, h2]
    rw [hcl] at t3
    have huB : u.val ≤ B := by have := u.isLt; omega
    have b1 := skipHdr_spec c B rSkip (by decide) σH w.length hcH
      (by simp (disch := decide) only [σH, setR_other]; exact hSkip0) hW hAnc hout
    have b2 := scanB_spec c B i u σH hcH hi hm hL (by omega)
      (by simp (disch := decide) only [σH, setR_other]; exact hIdx)
      (by simp only [σH, setR_same])
      (by simp (disch := decide) only [σH, setR_other]; exact hCur0)
      (by simp (disch := decide) only [σH, setR_other]; exact hPar0)
      (by simp (disch := decide) only [σH, setR_other]; exact hSeen0)
      (by simp (disch := decide) only [σH, setR_other]; exact hFL0)
      (by simp (disch := decide) only [σH, setR_other]; exact hG10)
      (by simp (disch := decide) only [σH, setR_other]; exact hG20)
      (by simp (disch := decide) only [σH, setR_other]; exact hG30)
    let parEnd := parityFold u false (c.gates.take i)
    let seenEnd := nextTouch u (c.gates.drop (i + 1))
    let StB : Nat × Bool × Nat → Regs NR := fun st =>
      setR (setR (setR σH rCur st.1) rPar (b2n st.2.1)) rSeen st.2.2
    have hStBc : Clean (StB (c.gates.length, parEnd, seenEnd)) :=
      ((hcH.setR rCur (by decide) _).setR rPar (by decide) _).setR rSeen (by decide) _
    have hseenLe : seenEnd ≤ 2 := by
      have hlem : ∀ (gs : List (QGate (n + c.ancillas))), nextTouch u gs ≤ 2 := by
        intro gs; induction gs with
        | nil => simp [nextTouch]
        | cons g gs ih =>
          simp only [nextTouch]
          split
          · cases g <;> simp
          · exact ih
      exact hlem _
    have b3 := maybeEmitH_spec (w := w) B (StB (c.gates.length, parEnd, seenEnd)) w.length hStBc
      (by simp (disch := decide) only [StB, setR_other, setR_same, b2n]; split <;> omega)
      (by simp (disch := decide) only [StB, setR_same]; exact hseenLe)
      (by simp (disch := decide) only [StB, σH, setR_other, setR_same]; exact huB)
      (by simp (disch := decide) only [StB, σH, setR_other, hOut]; exact hout)
      (by omega)
    have hOutEq : (if StB (c.gates.length, parEnd, seenEnd) rPar = 0 ∧
          (StB (c.gates.length, parEnd, seenEnd) rSeen = 2 ∨
           (StB (c.gates.length, parEnd, seenEnd) rSeen = 0 ∧
            StB (c.gates.length, parEnd, seenEnd) rWire = StB (c.gates.length, parEnd, seenEnd) rOut))
        then OutSym.gH :: (encodeNat (StB (c.gates.length, parEnd, seenEnd) rWire) ++ [OutSym.sep]) else []) =
        filterSlideAt c.output c.gates i := by
      simp (disch := decide) only [StB, σH, setR_other, setR_same, hOut]
      simp only [filterSlideAt, hgi, keepGate, encodeQuantumGate, parEnd, seenEnd]
      by_cases hp : parityFold u false (c.gates.take i) = false
      · simp only [hp, b2n, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, true_and]
        by_cases hs2 : nextTouch u (c.gates.drop (i + 1)) = 2
        · simp [hs2]
        · by_cases hs0 : nextTouch u (c.gates.drop (i + 1)) = 0
          · by_cases huo : u = c.output
            · simp [huo]
            · have hne : u.val ≠ c.output.val := fun h => huo (Fin.ext h)
              simp [hs0, hne, beq_false_of_ne huo]
          · simp [hs2, hs0]
      · have hpt : parityFold u false (c.gates.take i) = true := by cases h : parityFold u false (c.gates.take i) <;> simp_all
        simp [hpt, b2n]
    rw [hOutEq] at b3
    let σE0 := StB (c.gates.length, parEnd, seenEnd)
    have cl1 := clear_spec (w := w) rCur σE0 w.length
    have cl2 := clear_spec (w := w) rPar (setR σE0 rCur 0) w.length
    have cl3 := clear_spec (w := w) rSeen (setR (setR σE0 rCur 0) rPar 0) w.length
    have cl4 := clear_spec (w := w) rWire (setR (setR (setR σE0 rCur 0) rPar 0) rSeen 0) w.length
    have cl5 := clear_spec (w := w) rIsH (setR (setR (setR (setR σE0 rCur 0) rPar 0) rSeen 0) rWire 0) w.length
    have hclAll : setR (setR (setR (setR (setR σE0 rCur 0) rPar 0) rSeen 0) rWire 0) rIsH 0 = σi := by
      funext j; simp only [σE0, StB, σH, setR]
      by_cases j1 : j = rIsH
      · subst j1; exact hIsH0.symm
      · by_cases j2 : j = rWire
        · subst j2; simp [j1, hWire0]
        · by_cases j3 : j = rSeen
          · subst j3; simp [j1, j2, hSeen0]
          · by_cases j4 : j = rPar
            · subst j4; simp [j1, j2, j3, hPar0]
            · by_cases j5 : j = rCur
              · subst j5; simp [j1, j2, j3, j4, hCur0]
              · simp [j1, j2, j3, j4, j5]
    rw [hclAll] at cl5
    have hBbranch := Runs.ifZF (w := w) (r := rIsH) (a := .skip)
      (by simp (disch := decide) only [σH, setR_other, setR_same]; omega)
      (b1.seq (b2.seq (b3.seq (cl1.seq (cl2.seq (cl3.seq (cl4.seq cl5)))))))
    refine ((t1.seq (t2.seq (t3.seq hBbranch))).mono ?_).out (by simp)
    have a1 : cb B 430 2 ≤ cb B 430 3 := cb_d (by omega)
    have a2 : cb B 600 2 ≤ cb B 600 3 := cb_d (by omega)
    have hcA : 6 * StA (c.gates.length, true, u.val) rCur + 2 ≤ cb B 8 3 := by
      simp (disch := decide) only [StA, setR_other, setR_same]
      exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (cb_d (d := 1) (d' := 3) (by omega))
    have hcE1 : 6 * σE0 rCur + 2 ≤ cb B 8 3 := by
      simp (disch := decide) only [σE0, StB, setR_other, setR_same]
      exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (cb_d (d := 1) (d' := 3) (by omega))
    have hcE2 : 6 * setR σE0 rCur 0 rPar + 2 ≤ cb B 8 3 := by
      simp (disch := decide) only [σE0, StB, setR_other, setR_same, b2n]
      have : (if parEnd = true then 1 else 0) ≤ B := by split <;> omega
      exact Nat.le_trans (cb_lin (B := B) 6 2 this) (cb_d (d := 1) (d' := 3) (by omega))
    have hcE3 : 6 * setR (setR σE0 rCur 0) rPar 0 rSeen + 2 ≤ cb B 8 3 := by
      simp (disch := decide) only [σE0, StB, setR_other, setR_same]
      exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (cb_d (d := 1) (d' := 3) (by omega))
    have hcE4 : 6 * setR (setR (setR σE0 rCur 0) rPar 0) rSeen 0 rWire + 2 ≤ cb B 8 3 := by
      simp (disch := decide) only [σE0, StB, σH, setR_other, setR_same]
      exact Nat.le_trans (cb_lin (B := B) 6 2 huB) (cb_d (d := 1) (d' := 3) (by omega))
    have hcE5 : 6 * setR (setR (setR (setR σE0 rCur 0) rPar 0) rSeen 0) rWire 0 rIsH + 2 ≤ cb B 8 3 := by
      simp (disch := decide) only [σE0, StB, σH, setR_other, setR_same]
      exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (cb_d (d := 1) (d' := 3) (by omega))
    have h2le : 2 ≤ cb B 2 3 := le_cb B 2 3
    unfold cb at a1 a2 hcA hcE1 hcE2 hcE3 hcE4 hcE5 h2le ⊢; omega

theorem slideEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B) :
    ∃ ρ p, Runs (encodeQuantumCircuit c) slideEmitter (regs0 NR n)
      (encodeQuantumCircuit c).length ρ p (cb B 12000 4)
      (encodeQuantumCircuit (slideCancelHOutCircuit c)) := by
  let w := encodeQuantumCircuit c
  have hm : n + c.ancillas ≤ B := by omega
  have hout : c.output.val ≤ B := by have := c.output.isLt; omega
  have hAnc : c.ancillas ≤ B := by omega
  have hW : w.length ≤ B := by dsimp [w]; omega
  have hL : c.gates.length + 1 ≤ B := by omega
  have hw_split : w = encodeHeader c.ancillas c.output.val ++ encodeQuantumGates c.gates := rfl
  have s1 := readHdr_spec c B rAnc rOut (by decide) (by decide) (by decide)
    (regs0 NR n) w.length (regs0_clean n) (regs0_ne_zero n rAnc (by decide))
    (regs0_ne_zero n rOut (by decide)) hW hAnc hout
  let ρ1 := setR (setR (regs0 NR n) rAnc c.ancillas) rOut c.output.val
  have hc1 : Clean ρ1 := ((regs0_clean n).setR rAnc (by decide) _).setR rOut (by decide) _
  have s2 := emitQHeader_spec (w := w) B rAnc rOut (by decide) (by decide) ρ1
    (encodeHeader c.ancillas c.output.val).length hc1
    (by simp (disch := decide) only [ρ1, setR_other, setR_same]; exact hAnc)
    (by simp (disch := decide) only [ρ1, setR_same]; exact hout)
  simp (disch := decide) only [ρ1, setR_other, setR_same] at s2
  let StC : Nat → Regs NR := fun k => setR ρ1 rLen k
  have hStCc : ∀ k, Clean (StC k) := fun k => hc1.setR rLen (by decide) k
  have hStC0 : ∀ k, StC k rFL = 0 ∧ StC k rG1 = 0 ∧ StC k rG2 = 0 ∧ StC k rG3 = 0 := by
    intro k; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [StC, ρ1, setR_other] <;>
      exact regs0_ne_zero n _ (by decide)
  have s3 := scan_spec (w := w) B 10 2 (by decide) (.inc rLen) (.inc rLen) (.inc rLen) (.inc rLen)
    StC nxCount (fun _ _ => []) hStCc hStC0 hm (fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ k t p _ => by
      have h := Runs.inc (w := w) rLen (setR (setR (StC k) rFL 1) rG3 t.val) p
      have hr : setR (setR (setR (StC k) rFL 1) rG3 t.val) rLen
          (setR (setR (StC k) rFL 1) rG3 t.val rLen + 1) = setR (setR (StC (k + 1)) rFL 1) rG3 t.val := by
        funext j; simp only [StC, setR]; repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hr] at h; exact h.mono (Nat.le_trans (by decide) (le_cb B 10 2)))
    (fun _ k c0 t h0 p _ => by
      have h := Runs.inc (w := w) rLen (setR (setR (setR (StC k) rFL 1) rG1 c0.val) rG3 t.val) p
      have hr : setR (setR (setR (setR (StC k) rFL 1) rG1 c0.val) rG3 t.val) rLen
          (setR (setR (setR (StC k) rFL 1) rG1 c0.val) rG3 t.val rLen + 1) =
          setR (setR (setR (StC (k + 1)) rFL 1) rG1 c0.val) rG3 t.val := by
        funext j; simp only [StC, setR]; repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hr] at h; exact h.mono (Nat.le_trans (by decide) (le_cb B 10 2)))
    (fun _ k c1 c2 t h1 h2 p _ => by
      have h := Runs.inc (w := w) rLen
        (setR (setR (setR (setR (StC k) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) p
      have hr : setR (setR (setR (setR (setR (StC k) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) rLen
          (setR (setR (setR (setR (StC k) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val rLen + 1) =
          setR (setR (setR (setR (StC (k + 1)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val := by
        funext j; simp only [StC, setR]; repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hr] at h; exact h.mono (Nat.le_trans (by decide) (le_cb B 10 2)))
    (fun _ k t p _ => by
      have h := Runs.inc (w := w) rLen (setR (setR (StC k) rFL 1) rG3 t.val) p
      have hr : setR (setR (setR (StC k) rFL 1) rG3 t.val) rLen
          (setR (setR (StC k) rFL 1) rG3 t.val rLen + 1) = setR (setR (StC (k + 1)) rFL 1) rG3 t.val := by
        funext j; simp only [StC, setR]; repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hr] at h; exact h.mono (Nat.le_trans (by decide) (le_cb B 10 2)))
    c.gates 0 (encodeHeader c.ancillas c.output.val) hw_split hL trivial
  have hStC0_eq : StC 0 = ρ1 := setR_of_eq ρ1 rLen 0 (by simp (disch := decide) only [ρ1, setR_other]; exact regs0_ne_zero n _ (by decide))
  have hOutNilC : ∀ (gs : List (QGate (n + c.ancillas))) k, scanOut (fun _ _ => ([] : List OutSym)) nxCount gs k = [] := by
    intro gs; induction gs with | nil => intro _; rfl | cons _ _ ih => intro _; simp [scanOut, ih]
  rw [hStC0_eq, scanFold_nxCount, Nat.zero_add, hOutNilC] at s3
  let σBase := StC c.gates.length
  have hcBase : Clean σBase := hStCc c.gates.length
  have s4 := setE_spec (w := w) B rRem (by decide) (.reg rLen) (by decide) σBase w.length hcBase
    (by simp (disch := decide) only [Ex.AllLe, σBase, StC, setR_same]; omega)
    (by simp (disch := decide) only [σBase, StC, ρ1, setR_other]; rw [regs0_ne_zero n _ (by decide)]; omega)
  simp (disch := decide) only [Ex.eval, σBase, StC, setR_same] at s4
  have s5 := forN_spec (w := w) rIdx rRem (by decide) slideIter (cb B 6000 3) c.gates.length
    σBase w.length (filterSlideAt c.output c.gates) (fun i hi => by
      exact slideIter_spec c B i _ ((hcBase.setR rIdx (by decide) i).setR rRem (by decide) _) hi hB
        (by simp (disch := decide) only [setR_other, setR_same])
        (by simp (disch := decide) only [σBase, StC, ρ1, setR_other, setR_same])
        (by simp (disch := decide) only [σBase, StC, ρ1, setR_other]; exact regs0_ne_zero n _ (by decide))
        (by simp (disch := decide) only [σBase, StC, ρ1, setR_other]; exact regs0_ne_zero n _ (by decide))
        (by simp (disch := decide) only [σBase, StC, ρ1, setR_other]; exact regs0_ne_zero n _ (by decide))
        (by simp (disch := decide) only [σBase, StC, ρ1, setR_other]; exact regs0_ne_zero n _ (by decide))
        (by simp (disch := decide) only [σBase, StC, ρ1, setR_other]; exact regs0_ne_zero n _ (by decide))
        (by simp (disch := decide) only [σBase, StC, ρ1, setR_other]; exact regs0_ne_zero n _ (by decide))
        (by simp (disch := decide) only [σBase, StC, ρ1, setR_other]; exact regs0_ne_zero n _ (by decide))
        (by simp (disch := decide) only [σBase, StC, ρ1, setR_other]; exact regs0_ne_zero n _ (by decide))
        (by simp (disch := decide) only [σBase, StC, ρ1, setR_other]; exact regs0_ne_zero n _ (by decide))
        (by simp (disch := decide) only [σBase, StC, ρ1, setR_other]; exact regs0_ne_zero n _ (by decide)))
  have hIdx0 : setR (setR σBase rIdx 0) rRem c.gates.length = setR σBase rRem c.gates.length := by
    rw [setR_of_eq σBase rIdx 0 (by simp (disch := decide) only [σBase, StC, ρ1, setR_other]; exact regs0_ne_zero n _ (by decide))]
  rw [hIdx0, flatMap_filterSlideAt] at s5
  refine ⟨setR (setR σBase rIdx c.gates.length) rRem 0, w.length, ?_⟩
  refine ((s1.seq (s2.seq (s3.seq (s4.seq s5)))).mono ?_).out ?_
  · have a1 : cb B 410 2 ≤ cb B 410 4 := cb_d (by omega)
    have a2 : cb B 220 1 ≤ cb B 220 4 := cb_d (by omega)
    have a3 : cb B (10 + 900) (2 + 1) ≤ cb B 910 4 := cb_d (by omega)
    have a4 : cb B ((Ex.reg rLen).cc + 20) (max (Ex.reg rLen).dd 1) ≤ cb B 60 4 := by
      simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
    have a5 : c.gates.length * (cb B 6000 3 + 7) + 2 ≤ cb B 6009 4 := by
      have hloop := cb_loop7 (B := B) (m := c.gates.length) 6000 3 (by omega)
      simp only [Nat.reduceAdd] at hloop; exact hloop
    unfold cb at a1 a2 a3 a4 a5 ⊢; omega
  · simp [encodeQuantumCircuit, slideCancelHOutCircuit]

end SlideProof

/-- **PROVED.** `slideCancelHOut` preserves `PUniformQuantum`. -/
theorem slideCancelHOut_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => slideCancelHOutCircuit (f n)) :=
  polyTime_of_emitter slideCancelHOutCircuit slideEmitter 12000 4
    (fun c B hB => slideEmitter_spec c B hB) f hU hAnc hGates

end ReduceHUniform
end PvsBQP