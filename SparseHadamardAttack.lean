import LogHUniform

/-!
# Direct Classical Attack on `SparseHadamardConjecture`

This file carries out a direct, zero-sorry classical attack on `SparseHadamardConjecture`
(which is unconditionally equivalent to `P_eq_BQP_uniform` via
`LogHUniform.sparseHadamard_iff_P_eq_BQP`).

## Status summary (strictly honest, zero overclaiming)

* **PROVED (unconditional):**
  1. **Exact gate-level commutation** (`applyQGate_h_comm`, `evalQGates_h_slide`): `H w`
     commutes exactly (preserving both `amp` and `hadamards`) with every gate whose wires
     are disjoint from `w`.
  2. **4-Hadamard `H-CNOT-H` elimination** (`elimHCNOTH`, `elimHCNOTH_spec`): every
     `[H c, H t, CNOT c t, H c, H t]` sandwich (in any of the 4 `(c,t)` orderings) equals
     `4 · CNOT t c`, eliminating 4 Hadamards and 4 gates while preserving `accepts`/`rejects`.
  3. **Trailing non-output gate stripping** (`stripTrailing`, `stripTrailing_accepts_iff`):
     any trailing suffix of gates targeting wires `≠ out` preserves `accepts` and `rejects`
     exactly (via `DeferredMeasurement.applyQGate_proj` and `applyQGate_norm_step`).
  4. **Non-adjacent wire-sliding H-cancellation + unmeasured-wire H-dropping**
     (`slideCancelHOut`, `slideCancelHOut_spec`): slides each `H w` past disjoint gates to
     either cancel a matching `H w` (removing 2 Hadamards) or, when `w ≠ out` and no later
     gate touches `w`, drop at the end (removing 1 Hadamard).
  5. **Unified H-reduction compiler** (`reduceH`, `reduceH_accepts_iff`, `reduceH_decides`)
     that strictly generalizes `SparseHadamard.cancelHH`, proved via three explicit families
     (`nonAdjHWall`, `hCnotHWall`, `trailingHWall`) where `cancelHH` removes 0 Hadamards
     while `reduceH` removes all of them.
  6. **Classical & `UniformP` consequences**: `reduced_logHadamard_classical` and
     `reduced_logHadamard_in_uniformP` (discharging into `LogHUniform.simAcceptTMGap`).
  7. **Explicit local-reduction barriers**: `toffoli_h_noncomm` (`Toffoli` and `H` fail to
     commute on shared wires), `ccz_gadget_irreducible_by_reduceH` (the 3-qubit `CCZ`
     interference gadget is a fixed point of `reduceH`), and `hCount_zero_acceptWeight_binary`
     (exact-probability separation from `H`-free circuits).
  8. **Iterated constant-factor halving theorem** (`iterHalve_hits_zero`,
     `constPow_log2_poly`): formally shows that a constant-factor-overhead Hadamard-halving
     step iterated `log₂(hCount) + 1` times yields an H-free family with polynomial size
     (highlighting why super-linear blowup per halving step would fail).
  9. **Sharp open-seam reductions**: `uniformHadamardCompression_iff_sparseHadamard`,
     `uniformHadamardCompression_iff_P_eq_BQP`, `sparseHadamard_of_reduceH_seams`,
     `P_eq_BQP_of_reduceH_seams`, and `irreducibleHadamardCompression_of_P_eq_BQP`.

* **OPEN (not proved; equivalent to `P = BQP`):**
  * `UniformHadamardCompressionOpen` (unconditionally equivalent to `SparseHadamardConjecture`
    and `P_eq_BQP_uniform`).
  * `IrreducibleHadamardCompressionOpen` (the irreducible complexity-theoretic residual after
    `reduceH`: compressing P-uniform families whose `Toffoli`+`H` interference survives
    local H-elimination into `O(log n)` Hadamards).
  * `ReduceHPUniformOpen` (pure engineering seam: a polynomial-time TM emitting `reduceH`).

Nothing in this file proves `P = BQP` or `SparseHadamardConjecture`.
-/

namespace PvsBQP
namespace SparseHadamardAttack

/-! ## 1. Bit-level commutation & wire-touching predicate -/

theorem Bits.set_set_ne {m : Nat} : ∀ (bs : Bits m) {i j : Fin m}, i ≠ j →
    ∀ (u v : Bool), (bs.set i u).set j v = (bs.set j v).set i u
  | .nil, i, _, _, _, _ => Fin.elim0 i
  | .cons _ _, ⟨0, _⟩, ⟨0, _⟩, h, _, _ => absurd rfl h
  | .cons _ _, ⟨0, _⟩, ⟨_ + 1, _⟩, _, _, _ => rfl
  | .cons _ _, ⟨_ + 1, _⟩, ⟨0, _⟩, _, _, _ => rfl
  | .cons _ rest, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, h, u, v => by
    have hij : (⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin _) ≠ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := by
      intro heq
      apply h
      cases heq
      rfl
    simp only [Bits.set]
    congr 1
    exact Bits.set_set_ne rest hij u v

theorem Bits.get_flip_ne {m : Nat} (bs : Bits m) {i j : Fin m} (h : i ≠ j) :
    (bs.flip i).get j = bs.get j :=
  Bits.get_set_ne bs h _

theorem Bits.flip_set_ne {m : Nat} (bs : Bits m) {i j : Fin m} (h : i ≠ j) (v : Bool) :
    (bs.flip i).set j v = (bs.set j v).flip i := by
  unfold Bits.flip
  rw [Bits.set_set_ne bs h, Bits.get_set_ne bs h.symm]

/-- Whether gate `g` reads or writes wire `w`. -/
def touchesGate {m : Nat} : QGate m → Fin m → Bool
  | .x t, w => t == w
  | .cnot c t _, w => c == w || t == w
  | .toffoli c1 c2 t _ _, w => c1 == w || c2 == w || t == w
  | .h t, w => t == w

/-- **PROVED.** `H w` commutes exactly with every gate whose wires are disjoint from `w`. -/
theorem applyQGate_h_comm {m : Nat} (g : QGate m) (w : Fin m) (hdisj : touchesGate g w = false)
    (st : QState m) :
    applyQGate g (applyQGate (.h w) st) = applyQGate (.h w) (applyQGate g st) := by
  apply QState.ext'
  · intro bs
    cases g with
    | x t =>
      have htw : t ≠ w := by
        simp only [touchesGate, beq_eq_false_iff_ne] at hdisj
        exact hdisj
      simp only [applyQGate]
      rw [Bits.get_flip_ne bs htw, Bits.flip_set_ne bs htw false, Bits.flip_set_ne bs htw true]
    | cnot c t _ =>
      have hcw : c ≠ w := by
        simp only [touchesGate, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hdisj
        exact hdisj.1
      have htw : t ≠ w := by
        simp only [touchesGate, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hdisj
        exact hdisj.2
      simp only [applyQGate]
      rw [Bits.get_set_ne bs hcw.symm false, Bits.get_set_ne bs hcw.symm true]
      cases hc : bs.get c with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [↓reduceIte]
        rw [Bits.get_flip_ne bs htw, Bits.flip_set_ne bs htw false, Bits.flip_set_ne bs htw true]
    | toffoli c1 c2 t _ _ =>
      have hc1 : c1 ≠ w := by
        simp only [touchesGate, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hdisj
        exact hdisj.1.1
      have hc2 : c2 ≠ w := by
        simp only [touchesGate, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hdisj
        exact hdisj.1.2
      have htw : t ≠ w := by
        simp only [touchesGate, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hdisj
        exact hdisj.2
      simp only [applyQGate]
      rw [Bits.get_set_ne bs hc1.symm false, Bits.get_set_ne bs hc1.symm true,
          Bits.get_set_ne bs hc2.symm false, Bits.get_set_ne bs hc2.symm true]
      cases hc : (bs.get c1 && bs.get c2) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [↓reduceIte]
        rw [Bits.get_flip_ne bs htw, Bits.flip_set_ne bs htw false, Bits.flip_set_ne bs htw true]
    | h t =>
      have htw : t ≠ w := by
        simp only [touchesGate, beq_eq_false_iff_ne] at hdisj
        exact hdisj
      simp only [applyQGate]
      rw [Bits.get_set_ne bs htw false, Bits.get_set_ne bs htw true,
          Bits.get_set_ne bs htw.symm false, Bits.get_set_ne bs htw.symm true,
          Bits.set_set_ne bs htw false false, Bits.set_set_ne bs htw false true,
          Bits.set_set_ne bs htw true false, Bits.set_set_ne bs htw true true]
      cases bs.get t <;> cases bs.get w <;> simp <;> omega
  · cases g <;> simp [applyQGate] <;> omega

theorem evalQGates_append {m : Nat} (a b : List (QGate m)) (st : QState m) :
    evalQGates (a ++ b) st = evalQGates b (evalQGates a st) := by
  simp [evalQGates, List.foldl_append]

theorem hCount_append {m : Nat} (a b : List (QGate m)) :
    hCount (a ++ b) = hCount a + hCount b := by
  induction a with
  | nil => simp [hCount]
  | cons g a ih =>
    cases g <;> simp [hCount, ih] <;> omega

/-- **PROVED.** Sliding `H w` right past a block `pre` of gates disjoint from `w`. -/
theorem evalQGates_h_slide {m : Nat} (w : Fin m) :
    ∀ (pre : List (QGate m)), (∀ g ∈ pre, touchesGate g w = false) →
    ∀ (st : QState m),
      evalQGates (.h w :: pre) st = evalQGates (pre ++ [.h w]) st
  | [], _, st => by simp [evalQGates]
  | g :: pre, hpre, st => by
    have hg : touchesGate g w = false := hpre g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ pre, touchesGate g' w = false :=
      fun g' h => hpre g' (List.mem_cons_of_mem _ h)
    rw [evalQGates_cons, evalQGates_cons, applyQGate_h_comm g w hg st]
    have ih := evalQGates_h_slide w pre hrest (applyQGate g st)
    rw [List.cons_append, evalQGates_cons, ← ih, evalQGates_cons]

/-! ## 2. Exact 4-Hadamard `H-CNOT-H` conjugation (`H_c H_t CNOT_{c,t} H_c H_t = 4 · CNOT_{t,c}`) -/

/-- **PROVED.** Exact amplitude identity for the `H-CNOT-H` sandwich: removes 4 Hadamards
    and reverses the CNOT direction. -/
theorem evalQGates_h_cnot_h_amp {m : Nat} (c t : Fin m) (hct : c ≠ t)
    (st : QState m) (bs : Bits m) :
    (evalQGates [.h c, .h t, .cnot c t hct, .h c, .h t] st).amp bs =
      4 * (applyQGate (.cnot t c hct.symm) st).amp bs := by
  have h1 : ∀ (s : Bits m) (u v : Bool), ((s.set t u).set c v).flip t = (s.set t (!u)).set c v := by
    intro s u v
    rw [Bits.set_set_ne s hct.symm]
    unfold Bits.flip
    rw [Bits.get_set_same, Bits.set_set_same, Bits.set_set_ne s hct]
  have h2 : ∀ (s : Bits m) (u v w : Bool), ((s.set t u).set c v).set t w = (s.set t w).set c v := by
    intro s u v w
    rw [Bits.set_set_ne s hct.symm, Bits.set_set_same, Bits.set_set_ne s hct]
  have h3 : ∀ (s : Bits m) (u v w : Bool), ((s.set t u).set c v).set c w = (s.set t u).set c w := by
    intro s u v w
    rw [Bits.set_set_same]
  have hg1 : ∀ (s : Bits m) (u v : Bool), ((s.set t u).set c v).get c = v := by
    intro s u v; exact Bits.get_set_same _ _ _
  have hg2 : ∀ (s : Bits m) (u v : Bool), ((s.set t u).set c v).get t = u := by
    intro s u v; rw [Bits.get_set_ne _ hct, Bits.get_set_same]
  simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]
  rw [Bits.get_set_ne bs hct.symm false, Bits.get_set_ne bs hct.symm true]
  simp only [h1, h2, h3, hg1, hg2, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  cases hbt : bs.get t with
  | false =>
    cases hbc : bs.get c with
    | false =>
      have hsame : (bs.set t false).set c false = bs := by
        calc (bs.set t false).set c false = (bs.set t (bs.get t)).set c (bs.get c) := by rw [hbt, hbc]
          _ = bs := by rw [Bits.set_get, Bits.set_get]
      simp [hsame]; omega
    | true =>
      have hsame : (bs.set t false).set c true = bs := by
        calc (bs.set t false).set c true = (bs.set t (bs.get t)).set c (bs.get c) := by rw [hbt, hbc]
          _ = bs := by rw [Bits.set_get, Bits.set_get]
      simp [hsame]; omega
  | true =>
    cases hbc : bs.get c with
    | false =>
      have hfl : (bs.set t true).set c true = bs.flip c := by
        unfold Bits.flip
        calc (bs.set t true).set c true = (bs.set t (bs.get t)).set c (!bs.get c) := by rw [hbt, hbc]; rfl
          _ = bs.set c (!bs.get c) := by rw [Bits.set_get]
      simp [hfl]; omega
    | true =>
      have hfl : (bs.set t true).set c false = bs.flip c := by
        unfold Bits.flip
        calc (bs.set t true).set c false = (bs.set t (bs.get t)).set c (!bs.get c) := by rw [hbt, hbc]; rfl
          _ = bs.set c (!bs.get c) := by rw [Bits.set_get]
      simp [hfl]; omega

/-- Recognizer for any of the 4 `(c, t)` orderings of `H_c H_t CNOT_{c,t} H_c H_t`. -/
def matchHCNOTH {m : Nat} : QGate m → QGate m → QGate m → QGate m → QGate m → Option (QGate m)
  | .h a1, .h a2, .cnot c t hct, .h b1, .h b2 =>
    if ((a1 == c && a2 == t) || (a1 == t && a2 == c)) &&
       ((b1 == c && b2 == t) || (b1 == t && b2 == c)) then
      some (.cnot t c hct.symm)
    else none
  | _, _, _, _, _ => none

theorem matchHCNOTH_spec {m : Nat} {g1 g2 g3 g4 g5 g' : QGate m}
    (hm : matchHCNOTH g1 g2 g3 g4 g5 = some g') :
    hCount [g1, g2, g3, g4, g5] = hCount [g'] + 4 ∧
    ∀ st bs, (evalQGates [g1, g2, g3, g4, g5] st).amp bs = 4 * (applyQGate g' st).amp bs := by
  cases g1 <;> cases g2 <;> cases g3 <;> cases g4 <;> cases g5 <;>
    simp only [matchHCNOTH] at hm <;> try cases hm
  rename_i a1 a2 c t hct b1 b2
  split at hm
  · rename_i hcond
    injection hm with hg'
    subst hg'
    refine ⟨by simp [hCount], fun st bs => ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨ha1, ha2⟩ | ⟨ha1, ha2⟩, ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩⟩
    · rw [ha1, ha2, hb1, hb2]
      exact evalQGates_h_cnot_h_amp c t hct st bs
    · rw [ha1, ha2, hb1, hb2]
      have hcomm : applyQGate (.h c) (applyQGate (.h t) (applyQGate (.cnot c t hct) (applyQGate (.h t) (applyQGate (.h c) st)))) =
          applyQGate (.h t) (applyQGate (.h c) (applyQGate (.cnot c t hct) (applyQGate (.h t) (applyQGate (.h c) st)))) :=
        applyQGate_h_comm (.h c) t (by simp [touchesGate, hct]) _
      simpa [evalQGates, hcomm] using evalQGates_h_cnot_h_amp c t hct st bs
    · rw [ha1, ha2, hb1, hb2]
      have hcomm : applyQGate (.h c) (applyQGate (.h t) st) = applyQGate (.h t) (applyQGate (.h c) st) :=
        applyQGate_h_comm (.h c) t (by simp [touchesGate, hct]) st
      simpa [evalQGates, hcomm] using evalQGates_h_cnot_h_amp c t hct st bs
    · rw [ha1, ha2, hb1, hb2]
      have hcomm1 : applyQGate (.h c) (applyQGate (.h t) st) = applyQGate (.h t) (applyQGate (.h c) st) :=
        applyQGate_h_comm (.h c) t (by simp [touchesGate, hct]) st
      have hcomm2 : applyQGate (.h c) (applyQGate (.h t) (applyQGate (.cnot c t hct) (applyQGate (.h t) (applyQGate (.h c) st)))) =
          applyQGate (.h t) (applyQGate (.h c) (applyQGate (.cnot c t hct) (applyQGate (.h t) (applyQGate (.h c) st)))) :=
        applyQGate_h_comm (.h c) t (by simp [touchesGate, hct]) _
      simpa [evalQGates, hcomm1, hcomm2] using evalQGates_h_cnot_h_amp c t hct st bs
  · cases hm

/-- Left-to-right pass eliminating `H-CNOT-H` sandwiches (4 Hadamards each). -/
def elimHCNOTH {m : Nat} : List (QGate m) → List (QGate m)
  | g1 :: g2 :: g3 :: g4 :: g5 :: rest =>
    match matchHCNOTH g1 g2 g3 g4 g5 with
    | some g' => g' :: elimHCNOTH rest
    | none => g1 :: elimHCNOTH (g2 :: g3 :: g4 :: g5 :: rest)
  | gs => gs
termination_by gs => gs.length

theorem elimHCNOTH_length {m : Nat} : ∀ (gs : List (QGate m)), (elimHCNOTH gs).length ≤ gs.length
  | g1 :: g2 :: g3 :: g4 :: g5 :: rest => by
    rw [elimHCNOTH]
    split
    · have := elimHCNOTH_length rest
      simp only [List.length_cons]; omega
    · have := elimHCNOTH_length (g2 :: g3 :: g4 :: g5 :: rest)
      simp only [List.length_cons] at this ⊢; omega
  | [] => by simp [elimHCNOTH]
  | [_] => by simp [elimHCNOTH]
  | [_, _] => by simp [elimHCNOTH]
  | [_, _, _] => by simp [elimHCNOTH]
  | [_, _, _, _] => by simp [elimHCNOTH]
termination_by gs => gs.length

/-- **PROVED.** `elimHCNOTH` removes `4k` Hadamards and scales every amplitude by `4^k`. -/
theorem elimHCNOTH_spec {m : Nat} : ∀ (gs : List (QGate m)), ∃ k,
    hCount gs = hCount (elimHCNOTH gs) + 4 * k ∧
    ∀ (st : QState m) (bs : Bits m),
      (evalQGates gs st).amp bs = 4 ^ k * (evalQGates (elimHCNOTH gs) st).amp bs
  | g1 :: g2 :: g3 :: g4 :: g5 :: rest => by
    rw [elimHCNOTH]
    split
    · rename_i g' hm
      obtain ⟨hh, hamp5⟩ := matchHCNOTH_spec hm
      obtain ⟨k, hk, hampR⟩ := elimHCNOTH_spec rest
      refine ⟨k + 1, ?_, fun st bs => ?_⟩
      · have h5 : hCount (g1 :: g2 :: g3 :: g4 :: g5 :: rest) =
            hCount [g1, g2, g3, g4, g5] + hCount rest := by
          simpa using hCount_append [g1, g2, g3, g4, g5] rest
        have h1 : hCount (g' :: elimHCNOTH rest) = hCount [g'] + hCount (elimHCNOTH rest) := by
          simpa using hCount_append [g'] (elimHCNOTH rest)
        omega
      · have hsplit : evalQGates (g1 :: g2 :: g3 :: g4 :: g5 :: rest) st =
            evalQGates rest (evalQGates [g1, g2, g3, g4, g5] st) := by
          simpa using evalQGates_append [g1, g2, g3, g4, g5] rest st
        rw [hsplit]
        have hsmul : (evalQGates [g1, g2, g3, g4, g5] st).amp = ((applyQGate g' st).smul 4).amp :=
          funext (hamp5 st)
        rw [evalQGates_amp_congr rest _ _ hsmul, evalQGates_smul]
        show 4 * (evalQGates rest (applyQGate g' st)).amp bs = _
        rw [hampR, evalQGates_cons, Int.pow_succ]
        grind
    · obtain ⟨k, hk, hampR⟩ := elimHCNOTH_spec (g2 :: g3 :: g4 :: g5 :: rest)
      refine ⟨k, ?_, fun st bs => ?_⟩
      · cases g1 <;> simp only [hCount] <;> omega
      · show (evalQGates (g2 :: g3 :: g4 :: g5 :: rest) (applyQGate g1 st)).amp bs =
          4 ^ k * (evalQGates (elimHCNOTH (g2 :: g3 :: g4 :: g5 :: rest)) (applyQGate g1 st)).amp bs
        exact hampR _ bs
  | [] => ⟨0, by simp [elimHCNOTH], fun _ _ => by simp [elimHCNOTH]⟩
  | [_] => ⟨0, by simp [elimHCNOTH], fun _ _ => by simp [elimHCNOTH]⟩
  | [_, _] => ⟨0, by simp [elimHCNOTH], fun _ _ => by simp [elimHCNOTH]⟩
  | [_, _, _] => ⟨0, by simp [elimHCNOTH], fun _ _ => by simp [elimHCNOTH]⟩
  | [_, _, _, _] => ⟨0, by simp [elimHCNOTH], fun _ _ => by simp [elimHCNOTH]⟩
termination_by gs => gs.length

/-! ## 3. Trailing non-output gate stripping (via `DeferredMeasurement`) -/

theorem acceptWeight_eq_stateNormSq_proj {m : Nat} (st : QState m) (out : Fin m) :
    acceptWeight st out = stateNormSq (proj (wireIs out true) st) := by
  unfold acceptWeight stateNormSq
  apply sumOver_congr
  intro bs
  simp only [proj, wireIs]
  by_cases h : bs.get out = true <;> simp [h]

/-- **PROVED.** Any gate whose target is not `out` multiplies `acceptWeight` by `2` (for `H`)
    or `1` (for `X`, `CNOT`, `Toffoli`). -/
theorem acceptWeight_applyQGate_ne_target {m : Nat} (g : QGate m) (out : Fin m)
    (hne : g.target ≠ out) (st : QState m) :
    acceptWeight (applyQGate g st) out =
      (match g with | .h _ => 2 | _ => 1) * acceptWeight st out := by
  rw [acceptWeight_eq_stateNormSq_proj, acceptWeight_eq_stateNormSq_proj,
      ← applyQGate_proj g (wireIs out true) st (wireIs_indep hne true),
      applyQGate_norm_step]
  cases g <;> simp

/-- **PROVED.** Any suffix of gates targeting wires `≠ out` scales `acceptWeight` by `2^hCount`. -/
theorem acceptWeight_evalQGates_ne_target {m : Nat} (suf : List (QGate m)) (out : Fin m)
    (hne : ∀ g ∈ suf, g.target ≠ out) :
    ∀ (st : QState m),
      acceptWeight (evalQGates suf st) out = 2 ^ hCount suf * acceptWeight st out := by
  induction suf with
  | nil => intro st; simp [evalQGates, hCount]
  | cons g suf ih =>
    intro st
    rw [evalQGates_cons, ih (fun g' h => hne g' (List.mem_cons_of_mem _ h)),
        acceptWeight_applyQGate_ne_target g out (hne g (List.mem_cons_self ..))]
    cases g <;> simp [hCount, Nat.pow_succ] <;> grind

theorem scale_two_iff (W P k : Nat) :
    (3 * W ≥ 2 * P ↔ 3 * (2 ^ k * W) ≥ 2 * (2 ^ k * P)) ∧
    (3 * W ≤ P ↔ 3 * (2 ^ k * W) ≤ 2 ^ k * P) := by
  have h2 : 0 < 2 ^ k := Nat.pow_pos (by omega)
  constructor
  · rw [show 3 * (2 ^ k * W) = 2 ^ k * (3 * W) by grind,
        show 2 * (2 ^ k * P) = 2 ^ k * (2 * P) by grind]
    exact (Nat.mul_le_mul_left_iff h2).symm
  · rw [show 3 * (2 ^ k * W) = 2 ^ k * (3 * W) by grind]
    exact (Nat.mul_le_mul_left_iff h2).symm

/-- Drop leading gates targeting wires `≠ out` (applied to reversed gate list). -/
def dropLeadingNe {m : Nat} (out : Fin m) : List (QGate m) → List (QGate m)
  | [] => []
  | g :: gs => if g.target == out then g :: gs else dropLeadingNe out gs

/-- Strip all trailing gates whose target is not `out`. -/
def stripTrailing {m : Nat} (out : Fin m) (gs : List (QGate m)) : List (QGate m) :=
  (dropLeadingNe out gs.reverse).reverse

theorem dropLeadingNe_spec {m : Nat} (out : Fin m) :
    ∀ (rs : List (QGate m)),
      ∃ dropped, rs = dropped ++ dropLeadingNe out rs ∧ ∀ g ∈ dropped, g.target ≠ out
  | [] => ⟨[], rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | g :: rs => by
    simp only [dropLeadingNe]
    split
    · exact ⟨[], rfl, fun _ h => absurd h (List.not_mem_nil)⟩
    · rename_i hne
      have hne' : g.target ≠ out := by
        simpa [beq_eq_false_iff_ne] using hne
      obtain ⟨d, hd, hall⟩ := dropLeadingNe_spec out rs
      refine ⟨g :: d, ?_, fun g' hg' => ?_⟩
      · rw [List.cons_append, ← hd]
      · rcases List.mem_cons.mp hg' with rfl | hmem
        · exact hne'
        · exact hall g' hmem

theorem stripTrailing_split {m : Nat} (out : Fin m) (gs : List (QGate m)) :
    ∃ suf, gs = stripTrailing out gs ++ suf ∧ ∀ g ∈ suf, g.target ≠ out := by
  obtain ⟨d, hd, hall⟩ := dropLeadingNe_spec out gs.reverse
  refine ⟨d.reverse, ?_, fun g hg => hall g (List.mem_reverse.mp hg)⟩
  have hrev := congrArg List.reverse hd
  simp only [List.reverse_reverse, List.reverse_append] at hrev
  unfold stripTrailing
  exact hrev

theorem stripTrailing_length {m : Nat} (out : Fin m) (gs : List (QGate m)) :
    (stripTrailing out gs).length ≤ gs.length := by
  obtain ⟨suf, hsuf, _⟩ := stripTrailing_split out gs
  have hl := congrArg List.length hsuf
  rw [List.length_append] at hl
  omega

theorem stripTrailing_hCount {m : Nat} (out : Fin m) (gs : List (QGate m)) :
    hCount (stripTrailing out gs) ≤ hCount gs := by
  obtain ⟨suf, hsuf, _⟩ := stripTrailing_split out gs
  have hh := congrArg hCount hsuf
  rw [hCount_append] at hh
  omega

theorem stripTrailing_weight_spec {m : Nat} (out : Fin m) (gs : List (QGate m)) :
    ∃ k, hCount gs = hCount (stripTrailing out gs) + k ∧
      ∀ st, acceptWeight (evalQGates gs st) out =
        2 ^ k * acceptWeight (evalQGates (stripTrailing out gs) st) out := by
  obtain ⟨suf, hsuf, hne⟩ := stripTrailing_split out gs
  refine ⟨hCount suf, ?_, fun st => ?_⟩
  · have hh := congrArg hCount hsuf
    rw [hCount_append] at hh
    exact hh
  · have he := congrArg (fun l => acceptWeight (evalQGates l st) out) hsuf
    rw [he, evalQGates_append, acceptWeight_evalQGates_ne_target suf out hne]

/-- **PROVED.** Stripping trailing non-output gates preserves acceptance and rejection. -/
theorem stripTrailing_accepts_iff {m : Nat} (out : Fin m) (gs : List (QGate m)) (st : QState m) :
    (accepts (evalQGates (stripTrailing out gs) st) out ↔ accepts (evalQGates gs st) out) ∧
    (rejects (evalQGates (stripTrailing out gs) st) out ↔ rejects (evalQGates gs st) out) := by
  obtain ⟨k, hk, hW⟩ := stripTrailing_weight_spec out gs
  unfold accepts rejects
  have hpow : 2 ^ (st.hadamards + (hCount (stripTrailing out gs) + k)) =
      2 ^ k * 2 ^ (st.hadamards + hCount (stripTrailing out gs)) := by
    rw [show st.hadamards + (hCount (stripTrailing out gs) + k) =
          (st.hadamards + hCount (stripTrailing out gs)) + k by omega,
        Nat.pow_add, Nat.mul_comm]
  rw [evalQGates_hadamards, evalQGates_hadamards, hk, hW st, hpow]
  exact scale_two_iff _ _ k

/-! ## 4. Non-adjacent wire-sliding H-cancellation + unmeasured-wire H-dropping -/

/-- Split `gs` at the first gate touching wire `w`. -/
def splitFirstTouching {m : Nat} (w : Fin m) :
    List (QGate m) → Option (List (QGate m) × QGate m × List (QGate m))
  | [] => none
  | g :: rest =>
    if touchesGate g w then some ([], g, rest)
    else
      match splitFirstTouching w rest with
      | none => none
      | some (pre, g', suf) => some (g :: pre, g', suf)

theorem splitFirstTouching_none {m : Nat} (w : Fin m) :
    ∀ (gs : List (QGate m)), splitFirstTouching w gs = none →
      ∀ g ∈ gs, touchesGate g w = false
  | [], _, _, h => absurd h (List.not_mem_nil)
  | g :: rest, hnone, g', hg' => by
    simp only [splitFirstTouching] at hnone
    split at hnone
    · cases hnone
    · rename_i hgf
      have hgf' : touchesGate g w = false := by cases ht : touchesGate g w <;> simp_all
      cases hs : splitFirstTouching w rest with
      | none =>
        rcases List.mem_cons.mp hg' with rfl | hmem
        · exact hgf'
        · exact splitFirstTouching_none w rest hs g' hmem
      | some _ =>
        rw [hs] at hnone
        cases hnone

theorem splitFirstTouching_some {m : Nat} (w : Fin m) :
    ∀ (gs pre : List (QGate m)) (g : QGate m) (suf : List (QGate m)),
      splitFirstTouching w gs = some (pre, g, suf) →
      gs = pre ++ g :: suf ∧ (∀ g' ∈ pre, touchesGate g' w = false) ∧ touchesGate g w = true
  | [], _, _, _, h => by simp [splitFirstTouching] at h
  | g0 :: rest, pre, g, suf, h => by
    simp only [splitFirstTouching] at h
    split at h
    · rename_i ht
      injection h with hp
      cases hp
      exact ⟨rfl, fun _ hm => absurd hm (List.not_mem_nil), ht⟩
    · rename_i hnt
      have hnt' : touchesGate g0 w = false := by cases h0 : touchesGate g0 w <;> simp_all
      cases hs : splitFirstTouching w rest with
      | none =>
        rw [hs] at h; cases h
      | some p =>
        rcases p with ⟨pre', g', suf'⟩
        rw [hs] at h
        injection h with hp
        rcases hp with ⟨rfl, rfl, rfl⟩
        obtain ⟨heq, hall, hgt⟩ := splitFirstTouching_some w rest pre' g suf hs
        refine ⟨by simp [heq], fun x hx => ?_, hgt⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hnt'
        · exact hall x hmem

/-- Non-adjacent wire-sliding H-cancellation + unmeasured-wire H-dropping. -/
def slideCancelHOut {m : Nat} (out : Fin m) : List (QGate m) → List (QGate m)
  | [] => []
  | .h w :: rest =>
    match _h : splitFirstTouching w rest with
    | none =>
      if w == out then .h w :: slideCancelHOut out rest
      else slideCancelHOut out rest
    | some (pre, .h _, suf) => slideCancelHOut out (pre ++ suf)
    | some (_, _, _) => .h w :: slideCancelHOut out rest
  | .x t :: rest => .x t :: slideCancelHOut out rest
  | .cnot c t hct :: rest => .cnot c t hct :: slideCancelHOut out rest
  | .toffoli c1 c2 t h1 h2 :: rest => .toffoli c1 c2 t h1 h2 :: slideCancelHOut out rest
termination_by gs => gs.length
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have hlen := (splitFirstTouching_some w rest pre _ suf _h).1
    have hl := congrArg List.length hlen
    simp only [List.length_append, List.length_cons] at hl
    omega

theorem slideCancelHOut_length {m : Nat} (out : Fin m) :
    ∀ (gs : List (QGate m)), (slideCancelHOut out gs).length ≤ gs.length
  | [] => by simp [slideCancelHOut]
  | .h w :: rest => by
    rw [slideCancelHOut]
    split
    · split
      · have := slideCancelHOut_length out rest
        simp only [List.length_cons]; omega
      · have := slideCancelHOut_length out rest
        simp only [List.length_cons]; omega
    · rename_i pre w' suf hsp
      have heq := (splitFirstTouching_some w rest pre (.h w') suf hsp).1
      have hlen : (pre ++ suf).length < (.h w :: rest).length := by
        rw [heq]; simp only [List.length_append, List.length_cons]; omega
      have ih := slideCancelHOut_length out (pre ++ suf)
      omega
    · have := slideCancelHOut_length out rest
      simp only [List.length_cons]; omega
  | .x _ :: rest => by
    rw [slideCancelHOut]; have := slideCancelHOut_length out rest
    simp only [List.length_cons]; omega
  | .cnot _ _ _ :: rest => by
    rw [slideCancelHOut]; have := slideCancelHOut_length out rest
    simp only [List.length_cons]; omega
  | .toffoli _ _ _ _ _ :: rest => by
    rw [slideCancelHOut]; have := slideCancelHOut_length out rest
    simp only [List.length_cons]; omega
termination_by gs => gs.length

/-- **PROVED.** `slideCancelHOut` removes `k` Hadamards and scales `acceptWeight` by `2^k`. -/
theorem slideCancelHOut_spec {m : Nat} (out : Fin m) :
    ∀ (gs : List (QGate m)), ∃ k,
      hCount gs = hCount (slideCancelHOut out gs) + k ∧
      ∀ (st : QState m),
        acceptWeight (evalQGates gs st) out =
          2 ^ k * acceptWeight (evalQGates (slideCancelHOut out gs) st) out
  | [] => ⟨0, by simp [slideCancelHOut], fun _ => by simp [slideCancelHOut]⟩
  | .h w :: rest => by
    rw [slideCancelHOut]
    split
    · rename_i hnone
      have hdisj := splitFirstTouching_none w rest hnone
      split
      · obtain ⟨k, hk, hW⟩ := slideCancelHOut_spec out rest
        refine ⟨k, ?_, fun st => ?_⟩
        · simp only [hCount]; omega
        · rw [evalQGates_cons, evalQGates_cons]
          exact hW (applyQGate (.h w) st)
      · rename_i hne
        have hne' : w ≠ out := by simpa [beq_eq_false_iff_ne] using hne
        obtain ⟨k, hk, hW⟩ := slideCancelHOut_spec out rest
        refine ⟨k + 1, ?_, fun st => ?_⟩
        · simp only [hCount]; omega
        · rw [evalQGates_h_slide w rest hdisj st, evalQGates_append]
          show acceptWeight (applyQGate (.h w) (evalQGates rest st)) out = _
          rw [acceptWeight_applyQGate_ne_target (.h w) out hne', hW st, Nat.pow_succ]
          grind
    · rename_i pre w' suf hsp
      obtain ⟨heq, hpre, htouch⟩ := splitFirstTouching_some w rest pre (.h w') suf hsp
      have hww : w' = w := by simpa [touchesGate] using htouch
      subst w'
      have hlen : (pre ++ suf).length < (.h w :: rest).length := by
        rw [heq]; simp only [List.length_append, List.length_cons]; omega
      obtain ⟨k, hk, hW⟩ := slideCancelHOut_spec out (pre ++ suf)
      refine ⟨k + 2, ?_, fun st => ?_⟩
      · rw [heq]
        simp only [hCount, hCount_append] at hk ⊢
        omega
      · rw [heq]
        have h1 : evalQGates (.h w :: (pre ++ .h w :: suf)) st =
            evalQGates (.h w :: suf) (evalQGates (.h w :: pre) st) := by
          have : .h w :: (pre ++ .h w :: suf) = (.h w :: pre) ++ (.h w :: suf) := rfl
          rw [this, evalQGates_append]
        rw [h1, evalQGates_h_slide w pre hpre st, evalQGates_append]
        have h2 : evalQGates [.h w] (evalQGates pre st) = applyQGate (.h w) (evalQGates pre st) := rfl
        rw [h2, evalQGates_cons]
        have hhh : (applyQGate (.h w) (applyQGate (.h w) (evalQGates pre st))).amp =
            ((evalQGates pre st).smul 2).amp :=
          funext (applyQGate_hh_amp w (evalQGates pre st))
        have hamp : ∀ bs, (evalQGates suf (applyQGate (.h w) (applyQGate (.h w) (evalQGates pre st)))).amp bs =
            2 ^ 1 * (evalQGates (pre ++ suf) st).amp bs := by
          intro bs
          rw [evalQGates_amp_congr suf _ _ hhh, evalQGates_smul, evalQGates_append]
          simp [QState.smul]
        have hsc := acceptWeight_scale _ (evalQGates (pre ++ suf) st) out 1 hamp
        rw [hsc, hW st]
        show 4 ^ 1 * (2 ^ k * acceptWeight (evalQGates (slideCancelHOut out (pre ++ suf)) st) out) = _
        rw [show (4 : Nat) ^ 1 = 2 ^ 2 from rfl, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm]
    · obtain ⟨k, hk, hW⟩ := slideCancelHOut_spec out rest
      refine ⟨k, ?_, fun st => ?_⟩
      · simp only [hCount]; omega
      · rw [evalQGates_cons, evalQGates_cons]
        exact hW (applyQGate (.h w) st)
  | .x _ :: rest => by
    rw [slideCancelHOut]
    obtain ⟨k, hk, hW⟩ := slideCancelHOut_spec out rest
    exact ⟨k, by simp [hCount, hk], fun st => by rw [evalQGates_cons, evalQGates_cons]; exact hW _⟩
  | .cnot _ _ _ :: rest => by
    rw [slideCancelHOut]
    obtain ⟨k, hk, hW⟩ := slideCancelHOut_spec out rest
    exact ⟨k, by simp [hCount, hk], fun st => by rw [evalQGates_cons, evalQGates_cons]; exact hW _⟩
  | .toffoli _ _ _ _ _ :: rest => by
    rw [slideCancelHOut]
    obtain ⟨k, hk, hW⟩ := slideCancelHOut_spec out rest
    exact ⟨k, by simp [hCount, hk], fun st => by rw [evalQGates_cons, evalQGates_cons]; exact hW _⟩
termination_by gs => gs.length

theorem slideCancelHOut_mem_target_ne {m : Nat} (out : Fin m) :
    ∀ (gs : List (QGate m)),
      (∀ g ∈ gs, g.target ≠ out) →
      ∀ g ∈ slideCancelHOut out gs, g.target ≠ out
  | [], _, _, hg => by simp [slideCancelHOut] at hg
  | .h w :: rest, hall, g, hg => by
    rw [slideCancelHOut] at hg
    split at hg
    · split at hg
      · rcases List.mem_cons.mp hg with rfl | hmem
        · exact hall (.h w) (List.mem_cons_self ..)
        · exact slideCancelHOut_mem_target_ne out rest
            (fun x hx => hall x (List.mem_cons_of_mem _ hx)) g hmem
      · exact slideCancelHOut_mem_target_ne out rest
          (fun x hx => hall x (List.mem_cons_of_mem _ hx)) g hg
    · rename_i pre w' suf hsp
      have heq := (splitFirstTouching_some w rest pre (.h w') suf hsp).1
      have hlen : (pre ++ suf).length < (.h w :: rest).length := by
        rw [heq]; simp only [List.length_append, List.length_cons]; omega
      apply slideCancelHOut_mem_target_ne out (pre ++ suf) _ g hg
      intro x hx
      apply hall x
      apply List.mem_cons_of_mem
      rw [heq]
      rcases List.mem_append.mp hx with hp | hs
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hs)
    · rcases List.mem_cons.mp hg with rfl | hmem
      · exact hall (.h w) (List.mem_cons_self ..)
      · exact slideCancelHOut_mem_target_ne out rest
          (fun x hx => hall x (List.mem_cons_of_mem _ hx)) g hmem
  | .x t :: rest, hall, g, hg => by
    rw [slideCancelHOut] at hg
    rcases List.mem_cons.mp hg with rfl | hmem
    · exact hall (.x t) (List.mem_cons_self ..)
    · exact slideCancelHOut_mem_target_ne out rest
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) g hmem
  | .cnot c t hct :: rest, hall, g, hg => by
    rw [slideCancelHOut] at hg
    rcases List.mem_cons.mp hg with rfl | hmem
    · exact hall (.cnot c t hct) (List.mem_cons_self ..)
    · exact slideCancelHOut_mem_target_ne out rest
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) g hmem
  | .toffoli c1 c2 t h1 h2 :: rest, hall, g, hg => by
    rw [slideCancelHOut] at hg
    rcases List.mem_cons.mp hg with rfl | hmem
    · exact hall (.toffoli c1 c2 t h1 h2) (List.mem_cons_self ..)
    · exact slideCancelHOut_mem_target_ne out rest
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) g hmem
termination_by gs => gs.length

/-! ## 5. Unified H-reduction compiler `reduceH` & strict generalization over `cancelHH` -/

/-- Unified local H-reduction pass: `elimHCNOTH`, then `slideCancelHOut`, then `stripTrailing`. -/
def reduceHGates {m : Nat} (out : Fin m) (gs : List (QGate m)) : List (QGate m) :=
  stripTrailing out (slideCancelHOut out (elimHCNOTH gs))

/-- Reduced circuit with identical wire count and output wire. -/
def reduceH {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n where
  ancillas := c.ancillas
  gates := reduceHGates c.output c.gates
  output := c.output

theorem reduceH_gates_le {n : Nat} (c : QuantumCircuit n) :
    (reduceH c).gates.length ≤ c.gates.length := by
  unfold reduceH reduceHGates
  exact Nat.le_trans (stripTrailing_length _ _)
    (Nat.le_trans (slideCancelHOut_length _ _) (elimHCNOTH_length _))

theorem reduceHGates_weight_spec {m : Nat} (out : Fin m) (gs : List (QGate m)) :
    ∃ k, hCount gs = hCount (reduceHGates out gs) + k ∧
      ∀ st, acceptWeight (evalQGates gs st) out =
        2 ^ k * acceptWeight (evalQGates (reduceHGates out gs) st) out := by
  obtain ⟨k1, hk1, hamp1⟩ := elimHCNOTH_spec gs
  obtain ⟨k2, hk2, hW2⟩ := slideCancelHOut_spec out (elimHCNOTH gs)
  obtain ⟨k3, hk3, hW3⟩ := stripTrailing_weight_spec out (slideCancelHOut out (elimHCNOTH gs))
  refine ⟨4 * k1 + k2 + k3, ?_, fun st => ?_⟩
  · unfold reduceHGates; omega
  · have hamp1' : ∀ bs, (evalQGates gs st).amp bs =
        2 ^ (2 * k1) * (evalQGates (elimHCNOTH gs) st).amp bs := by
      intro bs
      rw [hamp1 st bs]
      have : (4 : Int) ^ k1 = 2 ^ (2 * k1) := by
        rw [Int.pow_mul]; rfl
      rw [this]
    have hW1 := acceptWeight_scale (evalQGates gs st) (evalQGates (elimHCNOTH gs) st) out (2 * k1) hamp1'
    have h4pow : 4 ^ (2 * k1) = 2 ^ (4 * k1) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul, show 2 * (2 * k1) = 4 * k1 by omega]
    rw [hW1, h4pow, hW2 st, hW3 st]
    unfold reduceHGates
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]

theorem reduceH_hCount_le {n : Nat} (c : QuantumCircuit n) :
    hCount (reduceH c).gates ≤ hCount c.gates := by
  obtain ⟨k, hk, _⟩ := reduceHGates_weight_spec c.output c.gates
  show hCount (reduceHGates c.output c.gates) ≤ hCount c.gates
  omega

/-- **PROVED.** `reduceH` preserves acceptance and rejection on every input. -/
theorem reduceH_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (reduceH c) x) c.output ↔ accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (reduceH c) x) c.output ↔ rejects (runQuantum c x) c.output) := by
  obtain ⟨k, hk, hW⟩ := reduceHGates_weight_spec c.output c.gates
  unfold accepts rejects
  rw [runQuantum_hadamards, runQuantum_hadamards]
  show (3 * acceptWeight (evalQGates (reduceHGates c.output c.gates) _) c.output ≥
        2 * 2 ^ hCount (reduceHGates c.output c.gates) ↔
        3 * acceptWeight (evalQGates c.gates _) c.output ≥ 2 * 2 ^ hCount c.gates) ∧
       (3 * acceptWeight (evalQGates (reduceHGates c.output c.gates) _) c.output ≤
        2 ^ hCount (reduceHGates c.output c.gates) ↔
        3 * acceptWeight (evalQGates c.gates _) c.output ≤ 2 ^ hCount c.gates)
  rw [hW _, hk, Nat.pow_add, Nat.mul_comm (2 ^ hCount (reduceHGates c.output c.gates))]
  exact scale_two_iff _ _ k

/-- **PROVED.** `reduceH` preserves language decision for any quantum family. -/
theorem reduceH_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => reduceH (f n)) L := by
  intro x
  have h := reduceH_accepts_iff (f x.length) (Bits.ofList x)
  exact ⟨fun hx => h.1.mpr ((hD x).1 hx), fun hx => h.2.mpr ((hD x).2 hx)⟩

/-! ### Strict generalization witnesses over `SparseHadamard.cancelHH` -/

/-- Witness 1: `n + 1` blocks of `[H_0, X_1, H_0, X_1]` — no two `H` gates are adjacent,
    so `cancelHH` removes 0 Hadamards while `reduceH` removes all `2(n+1)`. -/
def nonAdjHWall (n : Nat) : QuantumCircuit n where
  ancillas := 2
  gates := (List.replicate (n + 1) ()).flatMap fun _ =>
    [.h ⟨0, by omega⟩, .x ⟨1, by omega⟩, .h ⟨0, by omega⟩, .x ⟨1, by omega⟩]
  output := ⟨0, by omega⟩

theorem cancelHH_nonAdj_aux {m : Nat} (w0 w1 : Fin m) :
    ∀ k, cancelHH ((List.replicate k ()).flatMap fun _ => [.h w0, .x w1, .h w0, .x w1]) =
      (List.replicate k ()).flatMap fun _ => [.h w0, .x w1, .h w0, .x w1]
  | 0 => by simp [cancelHH]
  | k + 1 => by
    have ih := cancelHH_nonAdj_aux w0 w1 k
    simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [cancelHH]; simp only [isHH, Bool.false_eq_true, ↓reduceIte]
    rw [cancelHH]; simp only [isHH, Bool.false_eq_true, ↓reduceIte]
    rw [cancelHH]; simp only [isHH, Bool.false_eq_true, ↓reduceIte]
    cases k with
    | zero => simp [cancelHH]
    | succ k' =>
      simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
      rw [cancelHH]; simp only [isHH, Bool.false_eq_true, ↓reduceIte]
      rw [ih]

theorem elimHCNOTH_nonAdj_aux {m : Nat} (w0 w1 : Fin m) :
    ∀ k, elimHCNOTH ((List.replicate k ()).flatMap fun _ => [.h w0, .x w1, .h w0, .x w1]) =
      (List.replicate k ()).flatMap fun _ => [.h w0, .x w1, .h w0, .x w1]
  | 0 => by simp [elimHCNOTH]
  | 1 => by simp [elimHCNOTH]
  | k + 2 => by
    have ih := elimHCNOTH_nonAdj_aux w0 w1 (k + 1)
    simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [elimHCNOTH]; simp only [matchHCNOTH]
    rw [elimHCNOTH]; simp only [matchHCNOTH]
    rw [elimHCNOTH]; simp only [matchHCNOTH]
    rw [elimHCNOTH]; simp only [matchHCNOTH]
    rw [ih]

theorem slideCancelHOut_nonAdj_aux {m : Nat} (w0 w1 : Fin m) (hne : w1 ≠ w0) :
    ∀ k, hCount (slideCancelHOut w0 ((List.replicate k ()).flatMap fun _ => [.h w0, .x w1, .h w0, .x w1])) = 0
  | 0 => by simp [slideCancelHOut, hCount]
  | k + 1 => by
    simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [slideCancelHOut]
    have hsp : splitFirstTouching w0 (.x w1 :: .h w0 :: .x w1 ::
        (List.replicate k ()).flatMap fun _ => [.h w0, .x w1, .h w0, .x w1]) =
        some ([.x w1], .h w0, .x w1 :: (List.replicate k ()).flatMap fun _ => [.h w0, .x w1, .h w0, .x w1]) := by
      simp [splitFirstTouching, touchesGate, hne]
    split
    · rename_i hnone; rw [hsp] at hnone; cases hnone
    · rename_i pre w' suf h2
      rw [hsp] at h2
      injection h2 with hp
      rcases hp with ⟨rfl, rfl, rfl⟩
      simp only [List.cons_append, List.nil_append]
      rw [slideCancelHOut, slideCancelHOut]
      simp only [hCount]
      exact slideCancelHOut_nonAdj_aux w0 w1 hne k
    · rename_i pre g' suf hnh h2
      rw [hsp] at h2
      injection h2 with hp
      rcases hp with ⟨rfl, rfl, rfl⟩
      exact False.elim (hnh w0 rfl)

/-- **PROVED.** On `nonAdjHWall n`, `cancelHH` leaves all `2(n+1)` Hadamards untouched,
    while `reduceH` eliminates every single one (`hCount = 0`). -/
theorem reduceH_strictly_beats_cancelHH_nonAdj (n : Nat) :
    hCount (normCircuit (nonAdjHWall n)).gates = 2 * (n + 1) ∧
    hCount (reduceH (nonAdjHWall n)).gates = 0 := by
  have h10 : (⟨1, by omega⟩ : Fin (n + 2)) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
  constructor
  · show hCount (cancelHH (nonAdjHWall n).gates) = 2 * (n + 1)
    unfold nonAdjHWall
    dsimp only
    rw [cancelHH_nonAdj_aux]
    have hcnt : ∀ k, hCount ((List.replicate k ()).flatMap fun _ =>
        [QGate.h (⟨0, by omega⟩ : Fin (n + 2)), .x ⟨1, by omega⟩, .h ⟨0, by omega⟩, .x ⟨1, by omega⟩]) = 2 * k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append, hCount, ih]
        omega
    exact hcnt (n + 1)
  · unfold reduceH reduceHGates nonAdjHWall
    dsimp only
    rw [elimHCNOTH_nonAdj_aux]
    have hle := stripTrailing_hCount (⟨0, by omega⟩ : Fin (n + 2))
      (slideCancelHOut ⟨0, by omega⟩ ((List.replicate (n + 1) ()).flatMap fun _ =>
        [QGate.h ⟨0, by omega⟩, .x ⟨1, by omega⟩, .h ⟨0, by omega⟩, .x ⟨1, by omega⟩]))
    have hz := slideCancelHOut_nonAdj_aux (⟨0, by omega⟩ : Fin (n + 2)) ⟨1, by omega⟩ h10 (n + 1)
    omega

/-- Witness 2: `n + 1` consecutive `H_0 H_1 CNOT_{0,1} H_0 H_1` sandwiches —
    `cancelHH` leaves all `4(n+1)` Hadamards untouched, while `reduceH` removes all of them. -/
def hCnotHWall (n : Nat) : QuantumCircuit n where
  ancillas := 2
  gates := (List.replicate (n + 1) ()).flatMap fun _ =>
    [.h ⟨0, by omega⟩, .h ⟨1, by omega⟩,
     .cnot ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp)),
     .h ⟨0, by omega⟩, .h ⟨1, by omega⟩]
  output := ⟨0, by omega⟩

theorem cancelHH_hCnotH_aux {m : Nat} (w0 w1 : Fin m) (h01 : w0 ≠ w1) :
    ∀ k, cancelHH ((List.replicate k ()).flatMap fun _ =>
        [.h w0, .h w1, .cnot w0 w1 h01, .h w0, .h w1]) =
      (List.replicate k ()).flatMap fun _ =>
        [.h w0, .h w1, .cnot w0 w1 h01, .h w0, .h w1]
  | 0 => by simp [cancelHH]
  | k + 1 => by
    have ih := cancelHH_hCnotH_aux w0 w1 h01 k
    have h10 : w1 ≠ w0 := h01.symm
    simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [cancelHH]; simp only [isHH, beq_iff_eq, h01, ↓reduceIte]
    rw [cancelHH]; simp only [isHH, Bool.false_eq_true, ↓reduceIte]
    rw [cancelHH]; simp only [isHH, Bool.false_eq_true, ↓reduceIte]
    rw [cancelHH]; simp only [isHH, beq_iff_eq, h01, ↓reduceIte]
    cases k with
    | zero => simp [cancelHH]
    | succ k' =>
      simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
      rw [cancelHH]; simp only [isHH, beq_iff_eq, h10, ↓reduceIte]
      rw [ih]

theorem elimHCNOTH_hCnotH_aux {m : Nat} (w0 w1 : Fin m) (h01 : w0 ≠ w1) :
    ∀ k, elimHCNOTH ((List.replicate k ()).flatMap fun _ =>
        [.h w0, .h w1, .cnot w0 w1 h01, .h w0, .h w1]) =
      List.replicate k (.cnot w1 w0 h01.symm)
  | 0 => by simp [elimHCNOTH]
  | k + 1 => by
    have ih := elimHCNOTH_hCnotH_aux w0 w1 h01 k
    simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [elimHCNOTH]
    simp only [matchHCNOTH, beq_self_eq_true, Bool.and_self, Bool.true_or, ↓reduceIte]
    rw [ih]

/-- **PROVED.** On `hCnotHWall n`, `cancelHH` leaves all `4(n+1)` Hadamards untouched,
    while `reduceH` eliminates all of them (`hCount = 0`). -/
theorem reduceH_strictly_beats_cancelHH_hCnotH (n : Nat) :
    hCount (normCircuit (hCnotHWall n)).gates = 4 * (n + 1) ∧
    hCount (reduceH (hCnotHWall n)).gates = 0 := by
  have h01 : (⟨0, by omega⟩ : Fin (n + 2)) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  constructor
  · show hCount (cancelHH (hCnotHWall n).gates) = 4 * (n + 1)
    unfold hCnotHWall
    dsimp only
    rw [cancelHH_hCnotH_aux (⟨0, by omega⟩ : Fin (n + 2)) ⟨1, by omega⟩ h01]
    have hcnt : ∀ k, hCount ((List.replicate k ()).flatMap fun _ =>
        [QGate.h (⟨0, by omega⟩ : Fin (n + 2)), .h ⟨1, by omega⟩, .cnot ⟨0, by omega⟩ ⟨1, by omega⟩ h01,
         .h ⟨0, by omega⟩, .h ⟨1, by omega⟩]) = 4 * k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append, hCount, ih]
        omega
    exact hcnt (n + 1)
  · unfold reduceH reduceHGates hCnotHWall
    dsimp only
    rw [elimHCNOTH_hCnotH_aux (⟨0, by omega⟩ : Fin (n + 2)) ⟨1, by omega⟩ h01 (n + 1)]
    have hz : ∀ k, hCount (List.replicate k (QGate.cnot (⟨1, by omega⟩ : Fin (n + 2)) ⟨0, by omega⟩ h01.symm)) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp only [List.replicate_succ, hCount, ih]
    obtain ⟨k2, hk2, _⟩ := slideCancelHOut_spec (⟨0, by omega⟩ : Fin (n + 2))
      (List.replicate (n + 1) (QGate.cnot ⟨1, by omega⟩ ⟨0, by omega⟩ h01.symm))
    have hle3 := stripTrailing_hCount (⟨0, by omega⟩ : Fin (n + 2))
      (slideCancelHOut ⟨0, by omega⟩ (List.replicate (n + 1) (QGate.cnot ⟨1, by omega⟩ ⟨0, by omega⟩ h01.symm)))
    rw [hz (n + 1)] at hk2
    omega

/-- Witness 3: `n` trailing Hadamards on distinct unmeasured wires `1..n` with `output = 0`.
    `reduceH` removes all `n` Hadamards. -/
def trailingHWall (n : Nat) : QuantumCircuit n where
  ancillas := 1
  gates := (List.finRange n).map fun i => .h ⟨i.val + 1, by omega⟩
  output := ⟨0, by omega⟩

theorem dropLeadingNe_all_ne {m : Nat} (out : Fin m) :
    ∀ (gs : List (QGate m)), (∀ g ∈ gs, g.target ≠ out) → dropLeadingNe out gs = []
  | [], _ => rfl
  | g :: gs, hall => by
    have hne : g.target ≠ out := hall g (List.mem_cons_self ..)
    simp only [dropLeadingNe, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
    exact dropLeadingNe_all_ne out gs (fun g' h => hall g' (List.mem_cons_of_mem _ h))

theorem elimHCNOTH_all_h {m : Nat} :
    ∀ (gs : List (QGate m)), (∀ g ∈ gs, ∃ w, g = .h w) → elimHCNOTH gs = gs
  | [], _ => by simp [elimHCNOTH]
  | [_], _ => by simp [elimHCNOTH]
  | [_, _], _ => by simp [elimHCNOTH]
  | [_, _, _], _ => by simp [elimHCNOTH]
  | [_, _, _, _], _ => by simp [elimHCNOTH]
  | g1 :: g2 :: g3 :: g4 :: g5 :: rest, hall => by
    rw [elimHCNOTH]
    obtain ⟨w3, hw3⟩ := hall g3 (by simp)
    subst hw3
    have hm : matchHCNOTH g1 g2 (.h w3) g4 g5 = none := by
      cases g1 <;> cases g2 <;> cases g4 <;> cases g5 <;> rfl
    simp only [hm]
    congr 1
    exact elimHCNOTH_all_h (g2 :: .h w3 :: g4 :: g5 :: rest)
      (fun g hg => hall g (List.mem_cons_of_mem _ hg))
termination_by gs => gs.length

/-- **PROVED.** On `trailingHWall n`, the circuit has `n` Hadamards while `reduceH`
    removes all `n` (`hCount = 0`). -/
theorem reduceH_trailingHWall_hfree (n : Nat) :
    hCount (trailingHWall n).gates = n ∧
    hCount (reduceH (trailingHWall n)).gates = 0 := by
  constructor
  · unfold trailingHWall; dsimp only
    have hmap : ∀ (l : List (Fin n)),
        hCount (l.map fun i => QGate.h (⟨i.val + 1, by omega⟩ : Fin (n + 1))) = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons _ l ih => simp [hCount, ih]
    rw [hmap, List.length_finRange]
  · unfold reduceH reduceHGates trailingHWall stripTrailing
    dsimp only
    let gs : List (QGate (n + 1)) := (List.finRange n).map fun i => .h ⟨i.val + 1, by omega⟩
    have hall : ∀ g ∈ gs, g.target ≠ (⟨0, by omega⟩ : Fin (n + 1)) := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
      intro heq
      have : i.val + 1 = 0 := congrArg Fin.val heq
      omega
    have hallH : ∀ g ∈ gs, ∃ w, g = .h w := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
      exact ⟨⟨i.val + 1, by omega⟩, rfl⟩
    change hCount (dropLeadingNe ⟨0, by omega⟩ (slideCancelHOut ⟨0, by omega⟩ (elimHCNOTH gs)).reverse).reverse = 0
    rw [elimHCNOTH_all_h gs hallH]
    have hrev : ∀ g ∈ (slideCancelHOut ⟨0, by omega⟩ gs).reverse,
        g.target ≠ (⟨0, by omega⟩ : Fin (n + 1)) :=
      fun g hg => slideCancelHOut_mem_target_ne ⟨0, by omega⟩ gs hall g (List.mem_reverse.mp hg)
    rw [dropLeadingNe_all_ne _ _ hrev]
    rfl

/-! ### Classical & `UniformP` consequences of `reduceH` -/

/-- **PROVED.** Any language decided by a polynomial-size family whose `reduceH` normal form
    is `LogHadamard` is decided by `simAccept` on the reduced family with polynomial `simCost`. -/
theorem reduced_logHadamard_classical {f : QuantumFamily} {L : Language}
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLog : LogHadamard (fun n => reduceH (f n))) :
    (∀ x : List Bool, L x ↔ simAccept (reduceH (f x.length)) (Bits.ofList x) = true) ∧
    PolyBounded (fun n => simCost (reduceH (f n))) := by
  have hDec' : DecidesQuantum (fun n => reduceH (f n)) L := reduceH_decides hDec
  have hGates' : PolyBounded (fun n => (reduceH (f n)).gates.length) :=
    PolyBounded.mono (fun n => reduceH_gates_le (f n)) hGates
  constructor
  · intro x
    have hsim := simAccept_iff (reduceH (f x.length)) (Bits.ofList x)
    constructor
    · intro hx
      exact hsim.mpr ((hDec' x).1 hx)
    · intro hs
      have hacc : accepts (runQuantum (reduceH (f x.length)) (Bits.ofList x)) (f x.length).output :=
        hsim.mp hs
      by_cases hLx : L x
      · exact hLx
      · exact False.elim (accepts_not_rejects _ _ hacc ((hDec' x).2 hLx))
  · exact logHadamard_simCost_poly hAnc hGates' hLog

/-- **PROVED (unconditional, via `LogHUniform.simAcceptTMGap`).** If a polynomial-size deciding
    family reduces via `reduceH` to a P-uniform `LogHadamard` family, then `L ∈ UniformP`. -/
theorem reduced_logHadamard_in_uniformP {f : QuantumFamily} {L : Language}
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hURed : Uniformity.pUniform.quantum (fun n => reduceH (f n)))
    (hLogRed : LogHadamard (fun n => reduceH (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => reduceH (f n)) L hURed hAnc
    (PolyBounded.mono (fun n => reduceH_gates_le (f n)) hGates)
    (reduceH_decides hDec) hLogRed

/-! ## 6. Exact local-reduction barriers (where syntactic H-elimination hits the wall) -/

/-- **PROVED.** `Toffoli(0,1,2)` and `H_2` do NOT commute (explicit 3-qubit witness on `|1,1,0⟩`). -/
theorem toffoli_h_noncomm :
    let s : Bits 3 := Bits.cons true (Bits.cons true (Bits.cons false .nil))
    let gT : QGate 3 := .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide)
    let gH : QGate 3 := .h ⟨2, by omega⟩
    evalQGates [gH, gT] (basisState s) ≠ evalQGates [gT, gH] (basisState s) := by
  intro s gT gH heq
  have hamp := congrArg (fun st => st.amp (Bits.cons true (Bits.cons true (Bits.cons true .nil)))) heq
  revert hamp
  decide

/-- **PROVED.** The 3-qubit `CCZ` interference gadget `[H_0, H_1, H_2, Toffoli(0,1,2), H_2]`
    with `output = 2` is a fixed point of `reduceHGates`: all 4 Hadamards survive local reduction. -/
theorem ccz_gadget_irreducible_by_reduceH :
    let gs : List (QGate 3) :=
      [.h ⟨0, by omega⟩, .h ⟨1, by omega⟩, .h ⟨2, by omega⟩,
       .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide),
       .h ⟨2, by omega⟩]
    reduceHGates ⟨2, by omega⟩ gs = gs ∧ hCount (reduceHGates ⟨2, by omega⟩ gs) = 4 := by
  simp [reduceHGates, elimHCNOTH, matchHCNOTH, slideCancelHOut, splitFirstTouching,
    touchesGate, stripTrailing, dropLeadingNe, QGate.target, hCount]

/-- **PROVED.** Any H-free circuit has binary acceptance weight (`0` or `1`, probability ∈ `{0,1}`). -/
theorem hCount_zero_acceptWeight_binary {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (hh : hCount c.gates = 0) :
    acceptWeight (runQuantum c x) c.output = 0 ∨ acceptWeight (runQuantum c x) c.output = 1 := by
  unfold runQuantum
  rw [hfree_acceptWeight c.gates (x.padZeros c.ancillas) c.output hh]
  cases (classRun c.gates (x.padZeros c.ancillas)).get c.output <;> simp

/-- **PROVED.** A single Hadamard on the output wire has `acceptWeight = 1` and `hadamards = 1`
    (exact probability `1/2`), so no H-free circuit can match its exact acceptance probability.
    (Note: this is an exact-probability separation, NOT a `P ≠ BQP` proof, since `DecidesQuantum`
    only requires a `2/3` vs `1/3` gap.) -/
theorem single_h_exact_prob_half :
    let c : QuantumCircuit 1 := { ancillas := 0, gates := [.h ⟨0, by omega⟩], output := ⟨0, by omega⟩ }
    let x : Bits 1 := Bits.cons false .nil
    acceptWeight (runQuantum c x) c.output = 1 ∧ (runQuantum c x).hadamards = 1 := by
  decide

/-! ## 7. Iterated constant-factor Hadamard halving (why blowup degree matters) -/

/-- Iterating `k ↦ k / 2` `t` times. -/
def iterHalve : Nat → Nat → Nat
  | 0, k => k
  | t + 1, k => iterHalve t (k / 2)

theorem iterHalve_eq_div (t k : Nat) : iterHalve t k = k / 2 ^ t := by
  induction t generalizing k with
  | zero => simp [iterHalve]
  | succ t ih =>
    simp only [iterHalve, ih, Nat.div_div_eq_div_mul]
    rw [Nat.pow_succ, Nat.mul_comm]

/-- **PROVED.** Halving `Nat.log2 h + 1` times reduces any `h` to `0`. -/
theorem iterHalve_hits_zero (h : Nat) : iterHalve (Nat.log2 h + 1) h = 0 := by
  rw [iterHalve_eq_div]
  apply Nat.div_eq_of_lt
  exact Nat.lt_log2_self

/-- **PROVED.** Constant-factor overhead `C` per halving step over `log₂(f n) + 1` rounds
    stays `PolyBounded` whenever `f` is `PolyBounded`.
    (By contrast, a polynomial blowup `S ↦ S^d` with `d ≥ 2` per halving step would iterate
    to `S^{d^{log₂ n}} = S^{n^{log₂ d}}`, which is super-polynomial!) -/
theorem constPow_log2_poly (C : Nat) {f : Nat → Nat} (hf : PolyBounded f) :
    PolyBounded (fun n => C ^ (Nat.log2 (f n) + 1)) := by
  obtain ⟨c, k, hck⟩ := hf
  rcases Nat.eq_zero_or_pos C with rfl | _
  · refine ⟨1, 0, fun n => ?_⟩
    simp
  · let b := Nat.log2 C + 1
    have hCle : C ≤ 2 ^ b := Nat.le_of_lt Nat.lt_log2_self
    refine ⟨C * (c + 1) ^ b, b * k, fun n => ?_⟩
    have hfn : 2 ^ Nat.log2 (f n) ≤ f n + 1 := by
      rcases Nat.eq_zero_or_pos (f n) with h0 | hpos
      · rw [h0]; decide
      · have := Nat.log2_self_le (n := f n) (by omega); omega
    have hfn' : f n + 1 ≤ (c + 1) * (n + 1) ^ k := by
      have := hck n
      have h1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    calc C ^ (Nat.log2 (f n) + 1)
        = C * C ^ Nat.log2 (f n) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ C * (2 ^ b) ^ Nat.log2 (f n) := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hCle _)
      _ = C * (2 ^ Nat.log2 (f n)) ^ b := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm b]
      _ ≤ C * (f n + 1) ^ b := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hfn b)
      _ ≤ C * ((c + 1) * (n + 1) ^ k) ^ b := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hfn' b)
      _ = C * (c + 1) ^ b * (n + 1) ^ (b * k) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k b, Nat.mul_assoc]

/-! ## 8. Sharp Open Seams & Exact Reductions to `SparseHadamardConjecture` / `P_eq_BQP_uniform` -/

/-- **OPEN (equivalent to `P = BQP`).** Every P-uniform polynomial-size deciding quantum family
    admits a P-uniform polynomial-size language-equivalent family with `O(log n)` Hadamards. -/
def UniformHadamardCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    Uniformity.pUniform.quantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ∃ g : QuantumFamily, Uniformity.pUniform.quantum g ∧
      PolyBounded (fun n => (g n).ancillas) ∧
      PolyBounded (fun n => (g n).gates.length) ∧
      DecidesQuantum g L ∧ LogHadamard g

/-- **OPEN (engineering seam, analogous to the former `SimAcceptTMGap`).**
    `reduceH` preserves P-uniformity on polynomial-size quantum families. -/
def ReduceHPUniformOpen : Prop :=
  ∀ (f : QuantumFamily),
    Uniformity.pUniform.quantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    Uniformity.pUniform.quantum (fun n => reduceH (f n))

/-- **OPEN (irreducible complexity-theoretic wall after `reduceH`).**
    Every P-uniform polynomial-size deciding family whose `reduceH` normal form STILL has
    super-logarithmic Hadamards (genuinely surviving `elimHCNOTH`, `slideCancelHOut`, and
    `stripTrailing` via `Toffoli`+`H` interference) still admits a P-uniform polynomial-size
    language-equivalent family with `O(log n)` Hadamards. -/
def IrreducibleHadamardCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    Uniformity.pUniform.quantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ LogHadamard (fun n => reduceH (f n)) →
    ∃ g : QuantumFamily, Uniformity.pUniform.quantum g ∧
      PolyBounded (fun n => (g n).ancillas) ∧
      PolyBounded (fun n => (g n).gates.length) ∧
      DecidesQuantum g L ∧ LogHadamard g

/-- **PROVED.** `UniformHadamardCompressionOpen` is unconditionally equivalent to
    `SparseHadamardConjecture`. -/
theorem uniformHadamardCompression_iff_sparseHadamard :
    UniformHadamardCompressionOpen ↔ SparseHadamardConjecture := by
  constructor
  · intro h L hL
    obtain ⟨f, hU, hA, hG, hD⟩ := hL
    exact h L f hU hA hG hD
  · intro h L f hU hA hG hD
    exact h L ⟨f, hU, hA, hG, hD⟩

/-- **PROVED.** `UniformHadamardCompressionOpen` is unconditionally equivalent to
    `P_eq_BQP_uniform`. -/
theorem uniformHadamardCompression_iff_P_eq_BQP :
    UniformHadamardCompressionOpen ↔ P_eq_BQP_uniform :=
  Iff.trans uniformHadamardCompression_iff_sparseHadamard LogHUniform.sparseHadamard_iff_P_eq_BQP

/-- **PROVED.** Discharging the engineering seam `ReduceHPUniformOpen` and the irreducible
    `Toffoli`+`H` compression seam `IrreducibleHadamardCompressionOpen` closes
    `SparseHadamardConjecture`. -/
theorem sparseHadamard_of_reduceH_seams
    (hEng : ReduceHPUniformOpen)
    (hIrred : IrreducibleHadamardCompressionOpen) :
    SparseHadamardConjecture := by
  intro L hL
  obtain ⟨f, hU, hA, hG, hD⟩ := hL
  by_cases hLog : LogHadamard (fun n => reduceH (f n))
  · exact ⟨fun n => reduceH (f n), hEng f hU hA hG, hA,
      PolyBounded.mono (fun n => reduceH_gates_le (f n)) hG,
      reduceH_decides hD, hLog⟩
  · exact hIrred L f hU hA hG hD hLog

/-- **PROVED.** Discharging `ReduceHPUniformOpen` and `IrreducibleHadamardCompressionOpen`
    closes `P_eq_BQP_uniform`. -/
theorem P_eq_BQP_of_reduceH_seams
    (hEng : ReduceHPUniformOpen)
    (hIrred : IrreducibleHadamardCompressionOpen) :
    P_eq_BQP_uniform :=
  LogHUniform.P_eq_BQP_of_sparseHadamard (sparseHadamard_of_reduceH_seams hEng hIrred)

/-- **PROVED.** Conversely, `P_eq_BQP_uniform` implies `IrreducibleHadamardCompressionOpen`
    (so the residual seam is no stronger than `P = BQP`). -/
theorem irreducibleHadamardCompression_of_P_eq_BQP (h : P_eq_BQP_uniform) :
    IrreducibleHadamardCompressionOpen := by
  intro L f hU hA hG hD _
  exact sparseHadamard_of_P_eq_BQP h L ⟨f, hU, hA, hG, hD⟩

end SparseHadamardAttack
end PvsBQP
