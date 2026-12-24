import Properties
import Stage4RMEmitFactoring

/-!
# Stage 4 Bridge: UniformBQP PvsBQP.Factoring

Proves `UniformBQP PvsBQP.Factoring` (the concrete `Properties.Factoring` language using
`Properties.decodePairBits`, which encodes `N` with doubled bits `00`/`11`, delimiter `01`,
and tail `K`, allowing arbitrary trailing `false` bits in both `N` and `K`), with zero `sorry`
and axioms strictly within `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP.Stage4.FactoringBridge

open PvsBQP
open PvsBQP.Stage4
open PvsBQP.Stage4.ParseAG
open PvsBQP.Stage4.FactoringFamily
open PvsBQP.Stage4.RMEmitFactoring
open PvsBQP.Stage4.RMEmitRecSplit
open PvsBQP.Stage4.RMEmitKitaev
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitAnd
open PvsBQP.Stage4.RMEmitParse
open PvsBQP.RM
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PostProc
open PvsBQP.Stage4.RecSplitAG
open PvsBQP.Stage4.WidthSweep

/-! ## Section 1: Pure Characterization of Properties.decodePairBits -/

theorem propDecodeNatBits_lt : ∀ (bs : List Bool), PvsBQP.decodeNatBits bs < 2 ^ bs.length
  | [] => by simp [PvsBQP.decodeNatBits]
  | b :: bs => by
    have ih := propDecodeNatBits_lt bs
    simp only [PvsBQP.decodeNatBits, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem doubleBits_length : ∀ (bs : List Bool), (doubleBits bs).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by simp only [doubleBits, List.length_cons, doubleBits_length bs]; omega

theorem decodePairBitsAux_eq_some_iff :
    ∀ (xs acc : List Bool) (N K : Nat),
      decodePairBitsAux acc xs = some (N, K) ↔
      ∃ nBits kBits, xs = doubleBits nBits ++ false :: true :: kBits ∧
        N = PvsBQP.decodeNatBits (acc.reverse ++ nBits) ∧
        K = PvsBQP.decodeNatBits kBits
  | [], acc, N, K => by
    constructor
    · intro h; simp [decodePairBitsAux] at h
    · rintro ⟨nBits, kBits, hx, _, _⟩
      cases nBits <;> simp [doubleBits] at hx
  | [b], acc, N, K => by
    constructor
    · intro h; cases b <;> simp [decodePairBitsAux] at h
    · rintro ⟨nBits, kBits, hx, _, _⟩
      cases nBits <;> simp [doubleBits] at hx
  | false :: true :: rest, acc, N, K => by
    constructor
    · intro h
      simp only [decodePairBitsAux, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[], rest, rfl, by simp [h.1], h.2.symm⟩
    · rintro ⟨nBits, kBits, hx, hN, hK⟩
      cases nBits with
      | nil =>
        simp only [doubleBits, List.nil_append, List.cons.injEq] at hx
        rcases hx with ⟨_, _, rfl⟩
        simp only [decodePairBitsAux, Option.some.injEq, Prod.mk.injEq, List.append_nil] at hN ⊢
        exact ⟨hN.symm, hK.symm⟩
      | cons b bs =>
        cases b <;> simp [doubleBits] at hx
  | true :: false :: rest, acc, N, K => by
    constructor
    · intro h; simp [decodePairBitsAux] at h
    · rintro ⟨nBits, kBits, hx, _, _⟩
      cases nBits with
      | nil => simp [doubleBits] at hx
      | cons b bs => cases b <;> simp [doubleBits] at hx
  | false :: false :: rest, acc, N, K => by
    have ih := decodePairBitsAux_eq_some_iff rest (false :: acc) N K
    constructor
    · intro h
      change decodePairBitsAux (false :: acc) rest = some (N, K) at h
      obtain ⟨nBits, kBits, hrest, hN, hK⟩ := ih.mp h
      refine ⟨false :: nBits, kBits, ?_, ?_, hK⟩
      · simp [doubleBits, hrest]
      · simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hN
        exact hN
    · rintro ⟨nBits, kBits, hx, hN, hK⟩
      cases nBits with
      | nil => simp [doubleBits] at hx
      | cons b bs =>
        cases b with
        | true => simp [doubleBits] at hx
        | false =>
          simp only [doubleBits, List.cons_append, List.cons.injEq] at hx
          rcases hx with ⟨_, _, hrest⟩
          change decodePairBitsAux (false :: acc) rest = some (N, K)
          apply ih.mpr
          refine ⟨bs, kBits, hrest, ?_, hK⟩
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          exact hN
  | true :: true :: rest, acc, N, K => by
    have ih := decodePairBitsAux_eq_some_iff rest (true :: acc) N K
    constructor
    · intro h
      change decodePairBitsAux (true :: acc) rest = some (N, K) at h
      obtain ⟨nBits, kBits, hrest, hN, hK⟩ := ih.mp h
      refine ⟨true :: nBits, kBits, ?_, ?_, hK⟩
      · simp [doubleBits, hrest]
      · simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hN
        exact hN
    · rintro ⟨nBits, kBits, hx, hN, hK⟩
      cases nBits with
      | nil => simp [doubleBits] at hx
      | cons b bs =>
        cases b with
        | false => simp [doubleBits] at hx
        | true =>
          simp only [doubleBits, List.cons_append, List.cons.injEq] at hx
          rcases hx with ⟨_, _, hrest⟩
          change decodePairBitsAux (true :: acc) rest = some (N, K)
          apply ih.mpr
          refine ⟨bs, kBits, hrest, ?_, hK⟩
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          exact hN

theorem decodePairBits_eq_some_iff (x : List Bool) (N K : Nat) :
    decodePairBits x = some (N, K) ↔
    ∃ nBits kBits, x = doubleBits nBits ++ false :: true :: kBits ∧
      N = PvsBQP.decodeNatBits nBits ∧ K = PvsBQP.decodeNatBits kBits := by
  simpa [decodePairBits] using decodePairBitsAux_eq_some_iff x [] N K

theorem decodePairBits_bounds {x : List Bool} {N K : Nat}
    (h : decodePairBits x = some (N, K)) :
    N < 2 ^ (x.length / 2) ∧ K < 2 ^ x.length := by
  obtain ⟨nBits, kBits, rfl, rfl, rfl⟩ := (decodePairBits_eq_some_iff x N K).mp h
  have hlen : (doubleBits nBits ++ false :: true :: kBits).length =
      2 * nBits.length + 2 + kBits.length := by
    simp only [List.length_append, List.length_cons, doubleBits_length]; omega
  constructor
  · exact Nat.lt_of_lt_of_le (propDecodeNatBits_lt nBits)
      (Nat.pow_le_pow_right (by decide) (by omega))
  · exact Nat.lt_of_lt_of_le (propDecodeNatBits_lt kBits)
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem propFactoring_iff_stage4 {x : List Bool} {N K : Nat}
    (h : decodePairBits x = some (N, K)) :
    PvsBQP.Factoring x ↔ FactoringLang (pairBits N K) := by
  unfold PvsBQP.Factoring
  rw [h]
  constructor
  · intro hd
    exact ⟨N, K, rfl, hd⟩
  · rintro ⟨N', K', hpair, hd⟩
    have h1 : parsePairBits (pairBits N K) = some (N, K) :=
      (parsePairBits_eq_some_iff (pairBits N K) N K).mpr rfl
    have h2 : parsePairBits (pairBits N K) = some (N', K') :=
      (parsePairBits_eq_some_iff (pairBits N K) N' K').mpr hpair
    rw [h1] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl⟩
    exact hd

/-- Predicate characterizing the unique split index s of Properties.decodePairBits. -/
def propSplitPred (σ : Asg) (_n s : Nat) : Bool :=
  decide (∀ j, j < s → σ (2 * j) = σ (2 * j + 1)) &&
  !(σ (2 * s)) &&
  σ (2 * s + 1)

theorem propSplitPred_unique {σ : Asg} {n s₁ s₂ : Nat}
    (h1 : propSplitPred σ n s₁ = true) (h2 : propSplitPred σ n s₂ = true) :
    s₁ = s₂ := by
  unfold propSplitPred at h1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1 h2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have heq := h2.1.1 s₁ hlt
    rw [h1.1.2, h1.2] at heq; contradiction
  · have heq := h1.1.1 s₂ hgt
    rw [h2.1.2, h2.2] at heq; contradiction

private theorem asgOfList_cons_succ (b : Bool) (xs : List Bool) (k : Nat) :
    asgOfList (b :: xs) (k + 1) = asgOfList xs k := by
  unfold asgOfList
  by_cases h : k < xs.length
  · simp [h]
  · simp [h]

private theorem asgOfList_doubleBits_prefix :
    ∀ (nBits tail : List Bool) (j : Nat) (hj : j < nBits.length),
      asgOfList (doubleBits nBits ++ tail) (2 * j) = nBits[j] ∧
      asgOfList (doubleBits nBits ++ tail) (2 * j + 1) = nBits[j]
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | b :: bs, tail, 0, _ => by
    simp [doubleBits, asgOfList]
  | b :: bs, tail, j + 1, hj => by
    have hj' : j < bs.length := Nat.lt_of_succ_lt_succ hj
    have ih := asgOfList_doubleBits_prefix bs tail j hj'
    simp only [doubleBits, List.cons_append, List.getElem_cons_succ]
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
        asgOfList_cons_succ, asgOfList_cons_succ, asgOfList_cons_succ, asgOfList_cons_succ]
    exact ih

private theorem asgOfList_doubleBits_after (nBits tail : List Bool) (k : Nat) :
    asgOfList (doubleBits nBits ++ tail) (2 * nBits.length + k) = asgOfList tail k := by
  induction nBits with
  | nil => simp [doubleBits]
  | cons b bs ih =>
    simp only [doubleBits, List.cons_append, List.length_cons]
    rw [show 2 * (bs.length + 1) + k = ((2 * bs.length + k) + 1) + 1 by omega,
        asgOfList_cons_succ, asgOfList_cons_succ]
    exact ih

private theorem propSplitPred_of_doubleBits (nBits kBits : List Bool) :
    propSplitPred (asgOfList (doubleBits nBits ++ false :: true :: kBits))
      (doubleBits nBits ++ false :: true :: kBits).length nBits.length = true := by
  unfold propSplitPred
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j hj
    have ⟨h0, h1⟩ := asgOfList_doubleBits_prefix nBits (false :: true :: kBits) j hj
    rw [h0, h1]
  · simpa [asgOfList] using asgOfList_doubleBits_after nBits (false :: true :: kBits) 0
  · simpa [asgOfList] using asgOfList_doubleBits_after nBits (false :: true :: kBits) 1

private theorem list_eq_doubleBits_of_propSplitPred :
    ∀ (s : Nat) (x : List Bool), 2 * s + 2 ≤ x.length →
      propSplitPred (asgOfList x) x.length s = true →
      ∃ nBits kBits, nBits.length = s ∧
        x = doubleBits nBits ++ false :: true :: kBits
  | 0, x, hlen, hsp => by
    unfold propSplitPred at hsp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsp
    cases x with
    | nil => simp at hlen
    | cons b0 rest =>
      cases rest with
      | nil => simp at hlen
      | cons b1 kBits =>
        have hb0 : b0 = false := by simpa [asgOfList] using hsp.1.2
        have hb1 : b1 = true := by simpa [asgOfList] using hsp.2
        subst hb0; subst hb1
        exact ⟨[], kBits, rfl, rfl⟩
  | s + 1, x, hlen, hsp => by
    unfold propSplitPred at hsp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsp
    cases x with
    | nil => simp at hlen
    | cons b0 rest =>
      cases rest with
      | nil => simp at hlen
      | cons b1 tail =>
        have heq0 : b0 = b1 := by
          have := hsp.1.1 0 (Nat.zero_lt_succ s)
          simpa [asgOfList] using this
        subst heq0
        have hsp_tail : propSplitPred (asgOfList tail) tail.length s = true := by
          unfold propSplitPred
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro j hj
            have := hsp.1.1 (j + 1) (Nat.succ_lt_succ hj)
            rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
                asgOfList_cons_succ, asgOfList_cons_succ, asgOfList_cons_succ, asgOfList_cons_succ] at this
            exact this
          · have := hsp.1.2
            rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega,
                asgOfList_cons_succ, asgOfList_cons_succ] at this
            exact this
          · have := hsp.2
            rw [show 2 * (s + 1) + 1 = ((2 * s + 1) + 1) + 1 by omega,
                asgOfList_cons_succ, asgOfList_cons_succ] at this
            exact this
        have hlen_tail : 2 * s + 2 ≤ tail.length := by simp at hlen; omega
        obtain ⟨nBits, kBits, hnlen, htail⟩ := list_eq_doubleBits_of_propSplitPred s tail hlen_tail hsp_tail
        exact ⟨b0 :: nBits, kBits, by simp [hnlen], by simp [doubleBits, htail]⟩

theorem propSplitPred_all_false_of_none {x : List Bool} (hnone : decodePairBits x = none) :
    ∀ s, 2 * s + 2 ≤ x.length → propSplitPred (asgOfList x) x.length s = false := by
  intro s hs
  cases h : propSplitPred (asgOfList x) x.length s with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨nBits, kBits, _, hx⟩ := list_eq_doubleBits_of_propSplitPred s x hs h
    have hsome : decodePairBits x = some (PvsBQP.decodeNatBits nBits, PvsBQP.decodeNatBits kBits) :=
      (decodePairBits_eq_some_iff x _ _).mpr ⟨nBits, kBits, hx, rfl, rfl⟩
    rw [hnone] at hsome; contradiction

private theorem val_zero_of_false : ∀ (w : Nat) (σ : Asg) (base : Nat),
    (∀ j, j < w → σ (base + j) = false) → val σ base w = 0
  | 0, _, _, _ => rfl
  | w + 1, σ, base, hz => by
    have h0 : σ base = false := by simpa using hz 0 (Nat.zero_lt_succ w)
    have ih := val_zero_of_false w σ (base + 1) (fun j hj => by
      rw [show base + 1 + j = base + (j + 1) by omega]; exact hz (j + 1) (by omega))
    simp [val, h0, ih]

private theorem val_eq_decodeNatBits : ∀ (bs : List Bool) (w : Nat) (σ : Asg) (base : Nat),
    bs.length ≤ w →
    (∀ (j : Nat) (hj : j < bs.length), σ (base + j) = bs[j]) →
    (∀ j, bs.length ≤ j → j < w → σ (base + j) = false) →
    val σ base w = PvsBQP.decodeNatBits bs
  | [], w, σ, base, _, _, hz => by
    simpa [PvsBQP.decodeNatBits] using val_zero_of_false w σ base (fun j hj => hz j (Nat.zero_le _) hj)
  | b :: bs, 0, _, _, hw, _, _ => by simp at hw
  | b :: bs, w + 1, σ, base, hw, hmatch, hz => by
    have h0 : σ base = b := by simpa using hmatch 0 (Nat.zero_lt_succ bs.length)
    have ih := val_eq_decodeNatBits bs w σ (base + 1) (by simp at hw; omega)
      (fun j hj => by
        rw [show base + 1 + j = base + (j + 1) by omega]
        simpa using hmatch (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj1 hj2 => by
        rw [show base + 1 + j = base + (j + 1) by omega]
        exact hz (j + 1) (by simp; omega) (by omega))
    simp only [val, PvsBQP.decodeNatBits, h0, ih]
    cases b <;> simp <;> omega

/-! ## Section 2: Clean-Ancilla Reversible AG Parser parsePropPairG -/

/-- Copy odd input wires 1, 3, ..., 2*(s-1)+1 into flag wires pFl .. pFl + s - 1. -/
def oddCopyG : Nat → Nat → List AG
  | 0, _ => []
  | j + 1, pFl => oddCopyG j pFl ++ [.cx (2 * j + 1) (pFl + j)]

/-- Apply X to wires pFl, pFl + 1, ..., pFl + s - 1. -/
def xRangeG (pFl : Nat) : Nat → List AG
  | 0 => []
  | j + 1 => xRangeG pFl j ++ [.x (pFl + j)]

/-- Compute the s + 4 boolean flags of propSplitPred σ n s into zeroed wires p .. p + s + 3. -/
def propStepFlags (s p : Nat) : List AG :=
  evenCopyG s p ++ oddCopyG s p ++ xRangeG p s ++
  [.cx (2 * s) (p + s), .x (p + s),
   .cx (2 * s + 1) (p + s + 1),
   .x (p + s + 2), .x (p + s + 3)]

/-- Forward half of one step: compute propSplitPred σ n s into wire p + n + 4 + (s + 3). -/
def propStepFwd (n s p : Nat) : List AG :=
  propStepFlags s p ++ andChainAux p (p + n + 4) (s + 4)

/-- One complete Bennett compute-copy-uncompute step at split index s for Properties.decodePairBits. -/
def parsePropPairStepG (n s Nb Kb vOut p : Nat) : List AG :=
  propStepFwd n s p ++ parseStepCopy n s Nb Kb vOut p ++ (propStepFwd n s p).reverse

/-- Loop parsePropPairStepG over s = 0 .. m - 1. -/
def parsePropPairLoopG (n Nb Kb vOut p : Nat) : Nat → List AG
  | 0 => []
  | m + 1 => parsePropPairLoopG n Nb Kb vOut p m ++ parsePropPairStepG n m Nb Kb vOut p

/-- Clean-ancilla reversible AG parser for Properties.decodePairBits on n-bit inputs 0 .. n - 1. -/
def parsePropPairG (n Nb Kb vOut p : Nat) : List AG :=
  parsePropPairLoopG n Nb Kb vOut p (n / 2)

theorem length_oddCopyG (pFl : Nat) : ∀ s, (oddCopyG s pFl).length = s
  | 0 => rfl
  | j + 1 => by simp [oddCopyG, length_oddCopyG pFl j]

theorem length_xRangeG (pFl : Nat) : ∀ s, (xRangeG pFl s).length = s
  | 0 => rfl
  | j + 1 => by simp [xRangeG, length_xRangeG pFl j]

theorem length_propStepFlags (s p : Nat) : (propStepFlags s p).length = 3 * s + 5 := by
  unfold propStepFlags
  simp only [List.length_append, length_evenCopyG, length_oddCopyG, length_xRangeG,
    List.length_cons, List.length_nil]
  omega

theorem length_propStepFwd (n s p : Nat) : (propStepFwd n s p).length = 4 * s + 9 := by
  unfold propStepFwd
  rw [List.length_append, length_propStepFlags, length_andChainAux]
  omega

theorem length_parsePropPairStepG (n s Nb Kb vOut p : Nat) (hs : 2 * s + 2 ≤ n) :
    (parsePropPairStepG n s Nb Kb vOut p).length ≤ 5 * n + 19 := by
  unfold parsePropPairStepG parseStepCopy
  simp only [List.length_append, List.length_reverse, length_propStepFwd,
    List.length_cons, List.length_nil, length_oddCCopyG, length_ccopyG]
  omega

theorem length_parsePropPairLoopG (n Nb Kb vOut p : Nat) : ∀ m, 2 * m ≤ n →
    (parsePropPairLoopG n Nb Kb vOut p m).length ≤ m * (5 * n + 19)
  | 0, _ => by simp [parsePropPairLoopG]
  | m + 1, hm => by
    have ih := length_parsePropPairLoopG n Nb Kb vOut p m (by omega)
    have hstep := length_parsePropPairStepG n m Nb Kb vOut p (by omega)
    simp only [parsePropPairLoopG, List.length_append]
    have hmul : (m + 1) * (5 * n + 19) = m * (5 * n + 19) + (5 * n + 19) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem length_parsePropPairG_poly (n Nb Kb vOut p : Nat) :
    (parsePropPairG n Nb Kb vOut p).length ≤ 12 * (n + 1) ^ 2 := by
  unfold parsePropPairG
  have h := length_parsePropPairLoopG n Nb Kb vOut p (n / 2) (by omega)
  have h1 : n / 2 * (5 * n + 19) ≤ (n + 1) * (12 * (n + 1)) := by
    cases n with
    | zero => simp
    | succ m =>
      have ha' : (m + 1) / 2 ≤ m + 2 := by omega
      have hb' : 5 * (m + 1) + 19 ≤ 12 * (m + 2) := by omega
      exact Nat.mul_le_mul ha' hb'
  have hsq : (n + 1) * (12 * (n + 1)) = 12 * (n + 1) ^ 2 := by
    rw [Nat.pow_two, Nat.mul_left_comm]
  omega

theorem oddCopyG_writes (pFl : Nat) : ∀ s,
    WritesIn (fun i => pFl ≤ i ∧ i < pFl + s) (oddCopyG s pFl)
  | 0 => fun _ h => by simp [oddCopyG] at h
  | j + 1 => writes_append
      (fun g hg => by have := oddCopyG_writes pFl j g hg; omega)
      (fun g hg => by simp at hg; subst hg; simp [AG.tgt])

theorem oddCopyG_touch (n pFl : Nat) : ∀ s, 2 * s ≤ n →
    Touch (fun i => i < n ∨ (pFl ≤ i ∧ i < pFl + s)) (oddCopyG s pFl)
  | 0, _ => fun _ h => by simp [oddCopyG] at h
  | j + 1, hj => touch_append
      (touch_mono (fun i hi => by rcases hi with h | ⟨a, b⟩; exact Or.inl h; exact Or.inr ⟨a, by omega⟩)
        (oddCopyG_touch n pFl j (by omega)))
      (fun g hg => by simp at hg; subst hg; simp [AG.all]; omega)

theorem oddCopyG_valid (n pFl : Nat) (hp : n ≤ pFl) : ∀ s, 2 * s ≤ n →
    Valid (oddCopyG s pFl)
  | 0, _ => fun _ h => by simp [oddCopyG] at h
  | j + 1, hj => valid_append (oddCopyG_valid n pFl hp j (by omega))
      (fun g hg => by simp at hg; subst hg; simp [AG.ok]; omega)

theorem xRangeG_writes (pFl : Nat) : ∀ s,
    WritesIn (fun i => pFl ≤ i ∧ i < pFl + s) (xRangeG pFl s)
  | 0 => fun _ h => by simp [xRangeG] at h
  | j + 1 => writes_append
      (fun g hg => by have := xRangeG_writes pFl j g hg; omega)
      (fun g hg => by simp at hg; subst hg; simp [AG.tgt])

theorem xRangeG_touch (pFl : Nat) : ∀ s,
    Touch (fun i => pFl ≤ i ∧ i < pFl + s) (xRangeG pFl s)
  | 0 => fun _ h => by simp [xRangeG] at h
  | j + 1 => touch_append
      (touch_mono (fun i hi => ⟨hi.1, by omega⟩) (xRangeG_touch pFl j))
      (fun g hg => by simp at hg; subst hg; simp [AG.all])

theorem xRangeG_valid (pFl : Nat) : ∀ s, Valid (xRangeG pFl s)
  | 0 => fun _ h => by simp [xRangeG] at h
  | j + 1 => valid_append (xRangeG_valid pFl j)
      (fun g hg => by simp at hg; subst hg; simp [AG.ok])

theorem propStepFwd_writes (n s p : Nat) (hs : 2 * s + 2 ≤ n) :
    WritesIn (fun i => p ≤ i ∧ i < p + parsePairSize n) (propStepFwd n s p) := by
  unfold propStepFwd propStepFlags parsePairSize
  refine writes_append (writes_append (writes_append (writes_append ?_ ?_) ?_) ?_) ?_
  · exact fun g hg => by have := evenCopyG_writes p s g hg; omega
  · exact fun g hg => by have := oddCopyG_writes p s g hg; omega
  · exact fun g hg => by have := xRangeG_writes p s g hg; omega
  · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [AG.tgt] <;> omega
  · exact fun g hg => by have := andChainAux_writes p (p + n + 4) (s + 4) g hg; omega

theorem propStepFwd_touch (n s p : Nat) (hs : 2 * s + 2 ≤ n) :
    Touch (fun i => i < n ∨ (p ≤ i ∧ i < p + parsePairSize n)) (propStepFwd n s p) := by
  unfold propStepFwd propStepFlags parsePairSize
  refine touch_append (touch_append (touch_append (touch_append ?_ ?_) ?_) ?_) ?_
  · exact touch_mono (fun i hi => by rcases hi with h | ⟨a, b⟩; exact Or.inl h; exact Or.inr ⟨a, by omega⟩)
      (evenCopyG_touch n p s (by omega))
  · exact touch_mono (fun i hi => by rcases hi with h | ⟨a, b⟩; exact Or.inl h; exact Or.inr ⟨a, by omega⟩)
      (oddCopyG_touch n p s (by omega))
  · exact touch_mono (fun i hi => Or.inr ⟨hi.1, by omega⟩) (xRangeG_touch p s)
  · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [AG.all] <;> omega
  · exact touch_mono (fun i hi => by rcases hi with ⟨a, b⟩ | ⟨a, b⟩ <;> exact Or.inr ⟨by omega, by omega⟩)
      (andChainAux_touch p (p + n + 4) (s + 4))

theorem propStepFwd_valid (n s p : Nat) (hs : 2 * s + 2 ≤ n) (hp : n ≤ p) :
    Valid (propStepFwd n s p) := by
  unfold propStepFwd propStepFlags
  refine valid_append (valid_append (valid_append (valid_append ?_ ?_) ?_) ?_) ?_
  · exact evenCopyG_valid n p hp s (by omega)
  · exact oddCopyG_valid n p hp s (by omega)
  · exact xRangeG_valid p s
  · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [AG.ok] <;> omega
  · exact andChainAux_valid p (p + n + 4) (s + 4) (by dsimp only [Out]; omega)

theorem parsePropPairStepG_valid (n s Nb Kb vOut p : Nat) (hs : 2 * s + 2 ≤ n)
    (hp : n ≤ p) (hN : n ≤ Nb) (hK : n ≤ Kb)
    (hNP : Out Nb n p (parsePairSize n)) (hKP : Out Kb n p (parsePairSize n))
    (hvP : vOut < p ∨ p + parsePairSize n ≤ vOut) :
    Valid (parsePropPairStepG n s Nb Kb vOut p) := by
  have hv := propStepFwd_valid n s p hs hp
  dsimp only [Out, parsePairSize] at hNP hKP hvP
  unfold parsePropPairStepG parseStepCopy
  refine valid_append (valid_append hv ?_) (valid_reverse hv)
  refine valid_append (valid_append ?_ ?_) ?_
  · intro g hg; simp at hg; subst hg; simp [AG.ok]; omega
  · exact oddCCopyG_valid _ Nb n hN (by omega) s (by omega)
  · exact ccopyG_valid _ (2 * s + 2) Kb (n - (2 * s + 2)) (by omega) (by omega)

theorem parsePropPairG_valid (n Nb Kb vOut p : Nat)
    (hp : n ≤ p) (hN : n ≤ Nb) (hK : n ≤ Kb)
    (hNP : Out Nb n p (parsePairSize n)) (hKP : Out Kb n p (parsePairSize n))
    (hvP : vOut < p ∨ p + parsePairSize n ≤ vOut) :
    Valid (parsePropPairG n Nb Kb vOut p) := by
  unfold parsePropPairG
  have hloop : ∀ m, 2 * m ≤ n → Valid (parsePropPairLoopG n Nb Kb vOut p m) := by
    intro m
    induction m with
    | zero => intro _ _ h; simp [parsePropPairLoopG] at h
    | succ m ih =>
      intro hm
      exact valid_append (ih (by omega))
        (parsePropPairStepG_valid n m Nb Kb vOut p (by omega) hp hN hK hNP hKP hvP)
  exact hloop (n / 2) (by omega)

theorem parsePropPairG_touch (n Nb Kb vOut p : Nat) :
    Touch (fun i => i < n ∨ (Nb ≤ i ∧ i < Nb + n) ∨ (Kb ≤ i ∧ i < Kb + n) ∨
      i = vOut ∨ (p ≤ i ∧ i < p + parsePairSize n)) (parsePropPairG n Nb Kb vOut p) := by
  unfold parsePropPairG
  have hloop : ∀ m, 2 * m ≤ n →
      Touch (fun i => i < n ∨ (Nb ≤ i ∧ i < Nb + n) ∨ (Kb ≤ i ∧ i < Kb + n) ∨
        i = vOut ∨ (p ≤ i ∧ i < p + parsePairSize n)) (parsePropPairLoopG n Nb Kb vOut p m) := by
    intro m
    induction m with
    | zero => intro _ _ h; simp [parsePropPairLoopG] at h
    | succ m ih =>
      intro hm
      refine touch_append (ih (by omega)) ?_
      have hfwd : Touch (fun i => i < n ∨ (Nb ≤ i ∧ i < Nb + n) ∨ (Kb ≤ i ∧ i < Kb + n) ∨
          i = vOut ∨ (p ≤ i ∧ i < p + parsePairSize n)) (propStepFwd n m p) :=
        touch_mono (fun i hi => by rcases hi with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr (Or.inr h))))
          (propStepFwd_touch n m p (by omega))
      unfold parsePropPairStepG parseStepCopy
      refine touch_append (touch_append hfwd ?_) (touch_reverse hfwd)
      refine touch_append (touch_append ?_ ?_) ?_
      · intro g hg; simp at hg; subst hg; simp [AG.all]; unfold parsePairSize; omega
      · have hodd_t : ∀ j, 2 * j ≤ n → Touch (fun i => i = p + n + 4 + (m + 3) ∨ i < n ∨ (Nb ≤ i ∧ i < Nb + j))
            (oddCCopyG (p + n + 4 + (m + 3)) Nb j) := by
          intro j; induction j with
          | zero => intro _ _ h; simp [oddCCopyG] at h
          | succ j ihj =>
            intro hj
            exact touch_append
              (touch_mono (fun i hi => by rcases hi with h | h | ⟨a, b⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨a, by omega⟩)) (ihj (by omega)))
              (fun g hg => by simp at hg; subst hg; simp [AG.all]; omega)
        exact touch_mono (fun i hi => by
          rcases hi with h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by unfold parsePairSize; omega))))
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h.1, by omega⟩))
          (hodd_t m (by omega))
      · exact touch_mono (fun i hi => by
          rcases hi with h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by unfold parsePairSize; omega))))
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))
          (ccopyG_touch (p + n + 4 + (m + 3)) (2 * m + 2) Kb (n - (2 * m + 2)))
  exact hloop (n / 2) (by omega)

private theorem evenCopyG_spec_local (n pFl : Nat) (hp : n ≤ pFl) : ∀ (s : Nat), 2 * s ≤ n →
    ∀ (σ : Asg), (∀ j, j < s → σ (pFl + j) = false) →
    (∀ i, ¬ (pFl ≤ i ∧ i < pFl + s) → run (evenCopyG s pFl) σ i = σ i) ∧
    (∀ j, j < s → run (evenCopyG s pFl) σ (pFl + j) = σ (2 * j))
  | 0, _, _, _ => ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | s + 1, hs, σ, hz => by
    obtain ⟨hfr, hval⟩ := evenCopyG_spec_local n pFl hp s (by omega) σ (fun j hj => hz j (by omega))
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · unfold evenCopyG; rw [run_append]; simp only [run_cons, run_nil, AG.step]
      have hne : i ≠ pFl + s := by omega
      simp only [hne, ite_false]; exact hfr i (by omega)
    · unfold evenCopyG; rw [run_append]; simp only [run_cons, run_nil, AG.step]
      by_cases hjs : j = s
      · subst hjs
        simp only [ite_true, hfr (pFl + j) (by omega), hz j (by omega), Bool.false_xor,
          hfr (2 * j) (by omega)]
      · have hne : pFl + j ≠ pFl + s := by omega
        simp only [hne, ite_false]; exact hval j (by omega)

private theorem oddCopyG_spec_local (n pFl : Nat) (hp : n ≤ pFl) : ∀ (s : Nat), 2 * s ≤ n →
    ∀ (σ : Asg),
    (∀ i, ¬ (pFl ≤ i ∧ i < pFl + s) → run (oddCopyG s pFl) σ i = σ i) ∧
    (∀ j, j < s → run (oddCopyG s pFl) σ (pFl + j) = (σ (pFl + j) ^^ σ (2 * j + 1)))
  | 0, _, _ => ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | s + 1, hs, σ => by
    obtain ⟨hfr, hval⟩ := oddCopyG_spec_local n pFl hp s (by omega) σ
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · unfold oddCopyG; rw [run_append]; simp only [run_cons, run_nil, AG.step]
      have hne : i ≠ pFl + s := by omega
      simp only [hne, ite_false]; exact hfr i (by omega)
    · unfold oddCopyG; rw [run_append]; simp only [run_cons, run_nil, AG.step]
      by_cases hjs : j = s
      · subst hjs
        simp only [ite_true, hfr (pFl + j) (by omega), hfr (2 * j + 1) (by omega)]
      · have hne : pFl + j ≠ pFl + s := by omega
        simp only [hne, ite_false]; exact hval j (by omega)

private theorem xRangeG_spec_local (pFl : Nat) : ∀ (s : Nat) (σ : Asg) (i : Nat),
    run (xRangeG pFl s) σ i = if pFl ≤ i ∧ i < pFl + s then !(σ i) else σ i
  | 0, σ, i => by simp [xRangeG, run]
  | s + 1, σ, i => by
    unfold xRangeG; rw [run_append]; simp only [run_cons, run_nil, AG.step]
    have ih := xRangeG_spec_local pFl s σ i
    by_cases hi : i = pFl + s
    · subst hi
      have h1 : ¬ (pFl ≤ pFl + s ∧ pFl + s < pFl + s) := by omega
      have h2 : pFl ≤ pFl + s ∧ pFl + s < pFl + (s + 1) := by omega
      simp [ih, h2]
    · simp only [hi, ite_false, ih]
      by_cases hr : pFl ≤ i ∧ i < pFl + s
      · have hr' : pFl ≤ i ∧ i < pFl + (s + 1) := by omega
        simp [hr, hr']
      · have hr' : ¬ (pFl ≤ i ∧ i < pFl + (s + 1)) := by omega
        simp [hr, hr']

private theorem oddCCopyG_spec_local (ctrl Nb n : Nat) (hN : n ≤ Nb) (hctrl : ctrl < Nb ∨ Nb + n ≤ ctrl) :
    ∀ (s : Nat), 2 * s ≤ n → ∀ (σ : Asg) (i : Nat),
    run (oddCCopyG ctrl Nb s) σ i =
      if Nb ≤ i ∧ i < Nb + s then σ i ^^ (σ ctrl && σ (2 * (i - Nb) + 1)) else σ i
  | 0, _, σ, i => by simp [oddCCopyG, run]; omega
  | s + 1, hs, σ, i => by
    unfold oddCCopyG; rw [run_append]; simp only [run_cons, run_nil, AG.step]
    have ih := oddCCopyG_spec_local ctrl Nb n hN hctrl s (by omega) σ
    by_cases hi : i = Nb + s
    · subst hi
      simp only [ite_true, ih (Nb + s), ih ctrl, ih (2 * s + 1)]
      have h2 : ¬ (Nb ≤ ctrl ∧ ctrl < Nb + s) := by omega
      have h3 : ¬ (Nb ≤ 2 * s + 1 ∧ 2 * s + 1 < Nb + s) := by omega
      have h4 : Nb ≤ Nb + s ∧ Nb + s < Nb + (s + 1) := by omega
      simp [h2, h3, h4]
    · simp only [hi, ite_false, ih i]
      by_cases hr : Nb ≤ i ∧ i < Nb + s
      · have hr' : Nb ≤ i ∧ i < Nb + (s + 1) := by omega
        simp only [hr, hr']
      · have hr' : ¬ (Nb ≤ i ∧ i < Nb + (s + 1)) := by omega
        simp only [hr, hr', ite_false]

private theorem andChainAux_spec_local (A p : Nat) : ∀ (k : Nat), Out A (k + 1) p (k + 1) →
    ∀ (σ : Asg), (∀ i, p ≤ i → i < p + (k + 1) → σ i = false) →
    run (andChainAux A p (k + 1)) σ (p + k) = decide (∀ j, j < k + 1 → σ (A + j) = true)
  | 0, _, σ, hz => by
    have hz0 : σ p = false := hz p (Nat.le_refl _) (by omega)
    simp only [andChainAux, run_cons, run_nil, AG.step, Nat.add_zero, ite_true, hz0, Bool.false_xor]
    cases h0 : σ A
    · symm; apply decide_eq_false; intro h; have := h 0 (Nat.zero_lt_one); simp [h0] at this
    · symm; apply decide_eq_true; intro j hj; have hj0 : j = 0 := (by omega); subst hj0; simpa using h0
  | k + 1, hAp, σ, hz => by
    have ih := andChainAux_spec_local A p k (by dsimp only [Out] at hAp ⊢; omega) σ
      (fun i a b => hz i a (by omega))
    have hfrA : run (andChainAux A p (k + 1)) σ (A + (k + 1)) = σ (A + (k + 1)) :=
      run_frame (andChainAux_writes A p (k + 1)) σ (by dsimp only [Out] at hAp; omega)
    have hfrP : run (andChainAux A p (k + 1)) σ (p + (k + 1)) = false := by
      rw [run_frame (andChainAux_writes A p (k + 1)) σ (by omega)]
      exact hz (p + (k + 1)) (by omega) (by omega)
    change run (andChainAux A p (k + 1) ++ [.ccx (p + k) (A + (k + 1)) (p + (k + 1))]) σ (p + (k + 1)) = _
    rw [run_append]
    simp only [run_cons, run_nil, AG.step, ite_true, hfrP, hfrA, Bool.false_xor]
    rw [ih]
    by_cases hall : ∀ j, j < k + 1 → σ (A + j) = true
    · simp only [decide_eq_true hall, Bool.true_and]
      cases hlast : σ (A + (k + 1))
      · symm; apply decide_eq_false; intro h2; have := h2 (k + 1) (by omega); rw [hlast] at this; contradiction
      · symm; apply decide_eq_true; intro j hj
        by_cases hjeq : j = k + 1
        · subst hjeq; exact hlast
        · exact hall j (by omega)
    · simp only [decide_eq_false hall, Bool.false_and]
      symm; apply decide_eq_false; intro h2; exact hall (fun j hj => h2 j (by omega))

private theorem propStepFwd_spec (n s p : Nat) (hs : 2 * s + 2 ≤ n) (hp : n ≤ p)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + parsePairSize n → σ i = false) :
    run (propStepFwd n s p) σ (p + n + 4 + (s + 3)) = propSplitPred σ n s := by
  have hz' : ∀ i, p ≤ i → i < p + 2 * n + 8 → σ i = false := by
    intro i a b; exact hz i a (by unfold parsePairSize; omega)
  let σ1 := run (evenCopyG s p) σ
  obtain ⟨hfr1, hval1⟩ := evenCopyG_spec_local n p hp s (by omega) σ (fun j hj => hz' (p + j) (by omega) (by omega))
  let σ2 := run (oddCopyG s p) σ1
  obtain ⟨hfr2, hval2⟩ := oddCopyG_spec_local n p hp s (by omega) σ1
  let σ3 := run (xRangeG p s) σ2
  let σ4 := run (propStepFlags s p) σ
  have hσ4_eq : σ4 = run [.cx (2 * s) (p + s), .x (p + s), .cx (2 * s + 1) (p + s + 1),
      .x (p + s + 2), .x (p + s + 3)] σ3 := by
    dsimp only [σ4, σ3, σ2, σ1, propStepFlags]
    rw [run_append, run_append, run_append]
  have hσ3_eq : ∀ i, σ3 i = if p ≤ i ∧ i < p + s then !(σ2 i) else σ2 i :=
    xRangeG_spec_local p s σ2
  have hfl_eq : ∀ j, j < s → σ4 (p + j) = decide (σ (2 * j) = σ (2 * j + 1)) := by
    intro j hj
    rw [hσ4_eq]
    simp only [run_cons, run_nil, AG.step,
      show p + j ≠ p + s by omega, show p + j ≠ p + s + 1 by omega,
      show p + j ≠ p + s + 2 by omega, show p + j ≠ p + s + 3 by omega, ite_false]
    rw [hσ3_eq (p + j), ite_eq_left (by omega : p ≤ p + j ∧ p + j < p + s)]
    dsimp only [σ2]
    rw [hval2 j hj]; dsimp only [σ1]; rw [hval1 j hj, hfr1 (2 * j + 1) (by omega)]
    cases σ (2 * j) <;> cases σ (2 * j + 1) <;> rfl
  have hfl_d0 : σ4 (p + s) = !(σ (2 * s)) := by
    rw [hσ4_eq]
    simp only [run_cons, run_nil, AG.step,
      show p + s ≠ p + s + 1 by omega, show p + s ≠ p + s + 2 by omega,
      show p + s ≠ p + s + 3 by omega, ite_false, ite_true]
    rw [hσ3_eq (p + s), ite_eq_right (by omega), hσ3_eq (2 * s), ite_eq_right (by omega)]
    dsimp only [σ2]
    rw [hfr2 (p + s) (by omega), hfr2 (2 * s) (by omega)]; dsimp only [σ1]
    rw [hfr1 (p + s) (by omega), hfr1 (2 * s) (by omega), hz' (p + s) (by omega) (by omega), Bool.false_xor]
  have hfl_d1 : σ4 (p + (s + 1)) = σ (2 * s + 1) := by
    rw [hσ4_eq, show p + (s + 1) = p + s + 1 by omega]
    simp only [run_cons, run_nil, AG.step,
      show p + s + 1 ≠ p + s by omega, show p + s + 1 ≠ p + s + 2 by omega,
      show p + s + 1 ≠ p + s + 3 by omega, show 2 * s + 1 ≠ p + s by omega, ite_false, ite_true]
    rw [hσ3_eq (p + s + 1), ite_eq_right (by omega), hσ3_eq (2 * s + 1), ite_eq_right (by omega)]
    dsimp only [σ2]
    rw [hfr2 (p + s + 1) (by omega), hfr2 (2 * s + 1) (by omega)]; dsimp only [σ1]
    rw [hfr1 (p + s + 1) (by omega), hfr1 (2 * s + 1) (by omega), hz' (p + s + 1) (by omega) (by omega), Bool.false_xor]
  have hfl_t2 : σ4 (p + (s + 2)) = true := by
    rw [hσ4_eq, show p + (s + 2) = p + s + 2 by omega]
    simp only [run_cons, run_nil, AG.step,
      show p + s + 2 ≠ p + s by omega, show p + s + 2 ≠ p + s + 1 by omega,
      show p + s + 2 ≠ p + s + 3 by omega, ite_false, ite_true]
    rw [hσ3_eq (p + s + 2), ite_eq_right (by omega)]
    dsimp only [σ2]
    rw [hfr2 (p + s + 2) (by omega)]; dsimp only [σ1]
    rw [hfr1 (p + s + 2) (by omega), hz' (p + s + 2) (by omega) (by omega)]; rfl
  have hfl_t3 : σ4 (p + (s + 3)) = true := by
    rw [hσ4_eq, show p + (s + 3) = p + s + 3 by omega]
    simp only [run_cons, run_nil, AG.step,
      show p + s + 3 ≠ p + s by omega, show p + s + 3 ≠ p + s + 1 by omega,
      show p + s + 3 ≠ p + s + 2 by omega, ite_false, ite_true]
    rw [hσ3_eq (p + s + 3), ite_eq_right (by omega)]
    dsimp only [σ2]
    rw [hfr2 (p + s + 3) (by omega)]; dsimp only [σ1]
    rw [hfr1 (p + s + 3) (by omega), hz' (p + s + 3) (by omega) (by omega)]; rfl
  have hfl_zero_and : ∀ i, p + n + 4 ≤ i → i < p + n + 4 + (s + 4) → σ4 i = false := by
    intro i hi1 hi2
    rw [hσ4_eq]
    simp only [run_cons, run_nil, AG.step,
      show i ≠ p + s by omega, show i ≠ p + s + 1 by omega,
      show i ≠ p + s + 2 by omega, show i ≠ p + s + 3 by omega, ite_false]
    rw [hσ3_eq i, ite_eq_right (by omega)]
    dsimp only [σ2]
    rw [hfr2 i (by omega)]; dsimp only [σ1]
    rw [hfr1 i (by omega), hz' i (by omega) (by omega)]
  unfold propStepFwd
  rw [run_append]
  have hand := andChainAux_spec_local p (p + n + 4) (s + 3) (Or.inl (by omega)) σ4
    (fun i a b => hfl_zero_and i a (by omega))
  change run (andChainAux p (p + n + 4) (s + 4)) σ4 (p + n + 4 + (s + 3)) = _
  rw [hand]
  unfold propSplitPred
  by_cases h : propSplitPred σ n s = true
  · unfold propSplitPred at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    have hall : ∀ j, j < s + 3 + 1 → σ4 (p + j) = true := by
      intro j hj
      by_cases hj1 : j < s
      · rw [hfl_eq j hj1, decide_eq_true (h.1.1 j hj1)]
      · by_cases hj2 : j = s
        · subst hj2; rw [hfl_d0, h.1.2]; rfl
        · by_cases hj3 : j = s + 1
          · subst hj3; rw [hfl_d1, h.2]
          · by_cases hj4 : j = s + 2
            · subst hj4; exact hfl_t2
            · have hj5 : j = s + 3 := (by omega); subst hj5; exact hfl_t3
    rw [decide_eq_true hall]; symm
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']; exact h
  · have hf : propSplitPred σ n s = false := by cases h' : propSplitPred σ n s <;> simp_all
    unfold propSplitPred at hf
    rw [hf]; apply decide_eq_false; intro hall
    have h1 : ∀ j, j < s → σ (2 * j) = σ (2 * j + 1) := by
      intro j hj
      have := hall j (by omega)
      rw [hfl_eq j hj, decide_eq_true_eq] at this; exact this
    have h2 : (!σ (2 * s)) = true := by rw [← hfl_d0]; exact hall s (by omega)
    have h3 : σ (2 * s + 1) = true := by rw [← hfl_d1]; exact hall (s + 1) (by omega)
    have ht : (decide (∀ j, j < s → σ (2 * j) = σ (2 * j + 1)) && (!σ (2 * s)) && σ (2 * s + 1)) = true := by
      rw [decide_eq_true h1, h2, h3]; rfl
    rw [ht] at hf; contradiction

private theorem run_rev_cancel_local {L : List AG} (hv : Valid L) (σ : Asg) :
    run (L ++ L.reverse) σ = σ := by
  induction L generalizing σ with
  | nil => rfl
  | cons g L ih =>
    have hg : g.ok := hv g (List.mem_cons_self)
    have hL : Valid L := fun g' hg' => hv g' (List.mem_cons_of_mem _ hg')
    rw [List.cons_append, List.reverse_cons, ← List.append_assoc, run_cons, run_append, ih hL (g.step σ), run_cons, run_nil]
    funext i
    cases g with
    | x t => by_cases h : i = t <;> simp [AG.step, h]
    | cx c t =>
      have hct : c ≠ t := by simpa [AG.ok] using hg
      by_cases h : i = t
      · subst h; simp [AG.step, hct]
      · simp [AG.step, h]
    | ccx a b t =>
      have ⟨hat, hbt⟩ : a ≠ t ∧ b ≠ t := by simpa [AG.ok] using hg
      by_cases h : i = t
      · subst h; simp [AG.step, hat, hbt]
      · simp [AG.step, h]

private theorem run_agree_on_touch_local {P : Nat → Prop} {L : List AG} (ht : Touch P L)
    {σ₁ σ₂ : Asg} (h : ∀ i, P i → σ₁ i = σ₂ i) :
    ∀ i, P i → run L σ₁ i = run L σ₂ i := by
  induction L generalizing σ₁ σ₂ with
  | nil => exact h
  | cons g L ih =>
    have hg : g.all P := ht g List.mem_cons_self
    have hL : Touch P L := fun g' hg' => ht g' (List.mem_cons_of_mem _ hg')
    apply ih hL
    intro i hi
    cases g with
    | x t =>
      by_cases hit : i = t
      · subst hit; simp [AG.step, h i hi]
      · simp [AG.step, hit, h i hi]
    | cx c t =>
      by_cases hit : i = t
      · subst hit; simp [AG.step, h i hi, h c hg.1]
      · simp [AG.step, hit, h i hi]
    | ccx a b t =>
      by_cases hit : i = t
      · subst hit; simp [AG.step, h i hi, h a hg.1, h b hg.2.1]
      · simp [AG.step, hit, h i hi]

private theorem parsePropPairStepG_spec (n s Nb Kb vOut p : Nat) (hs : 2 * s + 2 ≤ n)
    (hp : n ≤ p) (hN : n ≤ Nb) (hK : n ≤ Kb) (hvN_in : n ≤ vOut)
    (hNP : Out Nb n p (parsePairSize n)) (hKP : Out Kb n p (parsePairSize n))
    (hNK : Out Nb n Kb n)
    (hvP : vOut < p ∨ p + parsePairSize n ≤ vOut)
    (hvN : vOut < Nb ∨ Nb + n ≤ vOut) (hvK : vOut < Kb ∨ Kb + n ≤ vOut)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + parsePairSize n → σ i = false) :
    run (parsePropPairStepG n s Nb Kb vOut p) σ =
      fun i =>
        if i = vOut then σ vOut ^^ propSplitPred σ n s
        else if Nb ≤ i ∧ i < Nb + s then σ i ^^ (propSplitPred σ n s && σ (2 * (i - Nb) + 1))
        else if Kb ≤ i ∧ i < Kb + (n - (2 * s + 2)) then σ i ^^ (propSplitPred σ n s && σ (2 * s + 2 + (i - Kb)))
        else σ i := by
  set fwd := propStepFwd n s p
  set ctrl := p + n + 4 + (s + 3)
  have hfw : WritesIn (fun i => p ≤ i ∧ i < p + parsePairSize n) fwd := propStepFwd_writes n s p hs
  have hft : Touch (fun i => i < n ∨ (p ≤ i ∧ i < p + parsePairSize n)) fwd := propStepFwd_touch n s p hs
  have hfv : Valid fwd := propStepFwd_valid n s p hs hp
  have hctrl_in : p ≤ ctrl ∧ ctrl < p + parsePairSize n := by dsimp only [ctrl, parsePairSize]; omega
  set σf := run fwd σ
  have hctrl_val : σf ctrl = propSplitPred σ n s := propStepFwd_spec n s p hs hp σ hz
  have hfr_σf : ∀ i, ¬ (p ≤ i ∧ i < p + parsePairSize n) → σf i = σ i :=
    fun i hi => run_frame hfw σ hi
  dsimp only [Out, parsePairSize] at hNP hKP hNK hvP hvN hvK hctrl_in
  set σc := run (parseStepCopy n s Nb Kb vOut p) σf
  have hσc_eq : ∀ i, σc i =
      if i = vOut then σf vOut ^^ σf ctrl
      else if Nb ≤ i ∧ i < Nb + s then σf i ^^ (σf ctrl && σf (2 * (i - Nb) + 1))
      else if Kb ≤ i ∧ i < Kb + (n - (2 * s + 2)) then σf i ^^ (σf ctrl && σf (2 * s + 2 + (i - Kb)))
      else σf i := by
    intro i
    dsimp only [σc, parseStepCopy]
    rw [run_append, run_append]
    have hcc := ccopyG_spec ctrl (2 * s + 2) Kb (n - (2 * s + 2)) (Or.inl (by omega)) (by omega)
      (run (oddCCopyG ctrl Nb s) (run [.cx ctrl vOut] σf)) i
    rw [hcc]
    have hodd := oddCCopyG_spec_local ctrl Nb n hN (by omega) s (by omega) (run [.cx ctrl vOut] σf)
    have hvstep : ∀ j, run [.cx ctrl vOut] σf j = if j = vOut then σf vOut ^^ σf ctrl else σf j := by
      intro j; by_cases h : j = vOut
      · subst h; simp [run, AG.step]
      · simp [run, AG.step, h]
    by_cases hiK : Kb ≤ i ∧ i < Kb + (n - (2 * s + 2))
    · have hneV : i ≠ vOut := by omega
      have hneN : ¬ (Nb ≤ i ∧ i < Nb + s) := by omega
      have hneC_N : ¬ (Nb ≤ ctrl ∧ ctrl < Nb + s) := by omega
      have hneC_V : ctrl ≠ vOut := by omega
      have hneS_N : ¬ (Nb ≤ 2 * s + 2 + (i - Kb) ∧ 2 * s + 2 + (i - Kb) < Nb + s) := by omega
      have hneS_V : 2 * s + 2 + (i - Kb) ≠ vOut := by omega
      rw [ite_eq_left hiK, ite_eq_right hneV, ite_eq_right hneN, ite_eq_left hiK]
      rw [hodd i, ite_eq_right hneN, hodd ctrl, ite_eq_right hneC_N, hodd (2 * s + 2 + (i - Kb)), ite_eq_right hneS_N]
      rw [hvstep i, ite_eq_right hneV, hvstep ctrl, ite_eq_right hneC_V, hvstep (2 * s + 2 + (i - Kb)), ite_eq_right hneS_V]
    · rw [ite_eq_right hiK, hodd i]
      by_cases hiN : Nb ≤ i ∧ i < Nb + s
      · have hneV : i ≠ vOut := by omega
        have hneC_V : ctrl ≠ vOut := by omega
        have hneS_V : 2 * (i - Nb) + 1 ≠ vOut := by omega
        rw [ite_eq_left hiN, ite_eq_right hneV, ite_eq_left hiN, hvstep i, ite_eq_right hneV, hvstep ctrl, ite_eq_right hneC_V, hvstep (2 * (i - Nb) + 1), ite_eq_right hneS_V]
      · rw [ite_eq_right hiN, hvstep i]
        by_cases hiv : i = vOut
        · rw [ite_eq_left hiv, ite_eq_left hiv]
        · rw [ite_eq_right hiv, ite_eq_right hiv, ite_eq_right hiN, ite_eq_right hiK]
  have hσc_eq_σf_on_touch : ∀ i, (i < n ∨ (p ≤ i ∧ i < p + parsePairSize n)) → σc i = σf i := by
    intro i hi; rw [hσc_eq i]
    dsimp only [parsePairSize] at hi
    have h1 : i ≠ vOut := by rcases hi with h | h <;> omega
    have h2 : ¬ (Nb ≤ i ∧ i < Nb + s) := by rcases hi with h | h <;> omega
    have h3 : ¬ (Kb ≤ i ∧ i < Kb + (n - (2 * s + 2))) := by rcases hi with h | h <;> omega
    simp [h1, h2, h3]
  have hrev_touch : Touch (fun i => i < n ∨ (p ≤ i ∧ i < p + parsePairSize n)) fwd.reverse :=
    touch_reverse hft
  have hrev_writes : WritesIn (fun i => p ≤ i ∧ i < p + parsePairSize n) fwd.reverse :=
    writes_reverse hfw
  have hrev_id : ∀ i, run fwd.reverse σf i = σ i := fun i => by
    dsimp only [σf]; rw [← run_append, run_rev_cancel_local hfv]
  have hrev_agree : ∀ i, (i < n ∨ (p ≤ i ∧ i < p + parsePairSize n)) →
      run fwd.reverse σc i = run fwd.reverse σf i :=
    fun i hi => run_agree_on_touch_local hrev_touch hσc_eq_σf_on_touch i hi
  funext i
  show run (fwd ++ parseStepCopy n s Nb Kb vOut p ++ fwd.reverse) σ i = _
  rw [run_append, run_append]
  change run fwd.reverse σc i = _
  by_cases hiP : p ≤ i ∧ i < p + parsePairSize n
  · rw [hrev_agree i (Or.inr hiP), hrev_id i]
    dsimp only [parsePairSize] at hiP
    have h1 : i ≠ vOut := by omega
    have h2 : ¬ (Nb ≤ i ∧ i < Nb + s) := by omega
    have h3 : ¬ (Kb ≤ i ∧ i < Kb + (n - (2 * s + 2))) := by omega
    simp [h1, h2, h3]
  · rw [run_frame hrev_writes σc hiP, hσc_eq i, hctrl_val]
    by_cases hiv : i = vOut
    · subst i; simp [hfr_σf vOut (by omega)]
    · by_cases hiN : Nb ≤ i ∧ i < Nb + s
      · rw [ite_eq_right hiv, ite_eq_right hiv, ite_eq_left hiN, ite_eq_left hiN, hfr_σf i (by omega), hfr_σf (2 * (i - Nb) + 1) (by omega)]
      · by_cases hiK : Kb ≤ i ∧ i < Kb + (n - (2 * s + 2))
        · rw [ite_eq_right hiv, ite_eq_right hiv, ite_eq_right hiN, ite_eq_right hiN, ite_eq_left hiK, ite_eq_left hiK, hfr_σf i (by omega), hfr_σf (2 * s + 2 + (i - Kb)) (by omega)]
        · rw [ite_eq_right hiv, ite_eq_right hiv, ite_eq_right hiN, ite_eq_right hiN, ite_eq_right hiK, ite_eq_right hiK, hfr_σf i (by omega)]

theorem parsePropPairG_spec (x : List Bool) (Nb Kb vOut p : Nat)
    (hp : x.length ≤ p) (hN : x.length ≤ Nb) (hK : x.length ≤ Kb) (hvN_in : x.length ≤ vOut)
    (hNP : Out Nb x.length p (parsePairSize x.length))
    (hKP : Out Kb x.length p (parsePairSize x.length))
    (hNK : Out Nb x.length Kb x.length)
    (hvP : vOut < p ∨ p + parsePairSize x.length ≤ vOut)
    (hvN : vOut < Nb ∨ Nb + x.length ≤ vOut) (hvK : vOut < Kb ∨ Kb + x.length ≤ vOut)
    (σ : Asg)
    (hin : ∀ i, i < x.length → σ i = asgOfList x i)
    (hzV : σ vOut = false)
    (hzN : ∀ i, Nb ≤ i → i < Nb + x.length → σ i = false)
    (hzK : ∀ i, Kb ≤ i → i < Kb + x.length → σ i = false)
    (hzP : ∀ i, p ≤ i → i < p + parsePairSize x.length → σ i = false) :
    let σ' := run (parsePropPairG x.length Nb Kb vOut p) σ
    (∀ i, i < x.length → σ' i = σ i) ∧
    (∀ i, p ≤ i → i < p + parsePairSize x.length → σ' i = false) ∧
    (∀ N K, decodePairBits x = some (N, K) →
      σ' vOut = true ∧ val σ' Nb x.length = N ∧ val σ' Kb x.length = K) ∧
    (decodePairBits x = none → σ' = σ) := by
  set n := x.length
  have hsp_congr : ∀ (τ1 τ2 : Asg) (s : Nat), 2 * s + 2 ≤ n →
      (∀ i, i < n → τ1 i = τ2 i) → propSplitPred τ1 n s = propSplitPred τ2 n s := by
    intro τ1 τ2 s hs h
    unfold propSplitPred
    have ha : (∀ j, j < s → τ1 (2 * j) = τ1 (2 * j + 1)) ↔ (∀ j, j < s → τ2 (2 * j) = τ2 (2 * j + 1)) :=
      ⟨fun hf j hj => by rw [← h (2 * j) (by omega), ← h (2 * j + 1) (by omega)]; exact hf j hj,
       fun hf j hj => by rw [h (2 * j) (by omega), h (2 * j + 1) (by omega)]; exact hf j hj⟩
    rw [decide_eq_decide.mpr ha, h (2 * s) (by omega), h (2 * s + 1) (by omega)]
  have hloop : ∀ (m : Nat), 2 * m ≤ n →
      let τ := run (parsePropPairLoopG n Nb Kb vOut p m) σ
      (∀ i, i < n → τ i = σ i) ∧
      (∀ i, p ≤ i → i < p + parsePairSize n → τ i = false) ∧
      ((∀ s, s < m → propSplitPred (asgOfList x) n s = false) → τ = σ) ∧
      (∀ s, s < m → propSplitPred (asgOfList x) n s = true →
        τ = fun i =>
          if i = vOut then true
          else if Nb ≤ i ∧ i < Nb + s then σ (2 * (i - Nb) + 1)
          else if Kb ≤ i ∧ i < Kb + (n - (2 * s + 2)) then σ (2 * s + 2 + (i - Kb))
          else σ i) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ _ => rfl, hzP, fun _ => rfl, fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨hin_m, hzp_m, hnone_m, hsome_m⟩ := ih (by omega)
      set τm := run (parsePropPairLoopG n Nb Kb vOut p m) σ
      have hstep := parsePropPairStepG_spec n m Nb Kb vOut p (by omega) hp hN hK hvN_in hNP hKP hNK
        hvP hvN hvK τm hzp_m
      have hsp_m : propSplitPred τm n m = propSplitPred (asgOfList x) n m :=
        hsp_congr τm (asgOfList x) m (by omega) (fun i hi => by rw [hin_m i hi, hin i hi])
      have hrun_eq : run (parsePropPairLoopG n Nb Kb vOut p (m + 1)) σ = run (parsePropPairStepG n m Nb Kb vOut p) τm := by
        simp [parsePropPairLoopG, run_append, τm]
      rw [hrun_eq, hstep, hsp_m]
      dsimp only [Out, parsePairSize] at hNP hKP hNK hvP hvN hvK
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        have h1 : i ≠ vOut := by omega
        have h2 : ¬ (Nb ≤ i ∧ i < Nb + m) := by omega
        have h3 : ¬ (Kb ≤ i ∧ i < Kb + (n - (2 * m + 2))) := by omega
        simp only [h1, h2, h3, ite_false]
        exact hin_m i hi
      · intro i a b
        dsimp only [parsePairSize] at b
        have h1 : i ≠ vOut := by omega
        have h2 : ¬ (Nb ≤ i ∧ i < Nb + m) := by omega
        have h3 : ¬ (Kb ≤ i ∧ i < Kb + (n - (2 * m + 2))) := by omega
        simp only [h1, h2, h3, ite_false]
        exact hzp_m i a b
      · intro hall
        have hm_f : propSplitPred (asgOfList x) n m = false := hall m (Nat.lt_succ_self m)
        have hτm : τm = σ := hnone_m (fun s hs => hall s (by omega))
        funext i
        simp only [hm_f, Bool.xor_false, Bool.false_and, hτm]
        by_cases h1 : i = vOut
        · subst h1; simp
        · simp only [h1, ite_false]
          by_cases h2 : Nb ≤ i ∧ i < Nb + m
          · simp [h2]
          · simp only [h2, ite_false]
            by_cases h3 : Kb ≤ i ∧ i < Kb + (n - (2 * m + 2))
            · simp [h3]
            · simp [h3]
      · intro s hs hsp_s
        by_cases hsm : s = m
        · subst hsm
          have hprev : ∀ s', s' < s → propSplitPred (asgOfList x) n s' = false := by
            intro s' hs'
            cases h : propSplitPred (asgOfList x) n s'
            · rfl
            · exfalso; have := propSplitPred_unique h hsp_s; omega
          have hτm : τm = σ := hnone_m hprev
          funext i
          rw [hsp_s, hτm]
          by_cases hiv : i = vOut
          · subst hiv; simp [hzV]
          · by_cases hiN : Nb ≤ i ∧ i < Nb + s
            · simp [hiv, hiN, hzN i hiN.1 (by omega)]
            · by_cases hiK : Kb ≤ i ∧ i < Kb + (n - (2 * s + 2))
              · simp [hiv, hiN, hiK, hzK i hiK.1 (by omega)]
              · simp [hiv, hiN, hiK]
        · have hslt : s < m := by omega
          have hm_f : propSplitPred (asgOfList x) n m = false := by
            cases h : propSplitPred (asgOfList x) n m
            · rfl
            · exfalso; have := propSplitPred_unique hsp_s h; omega
          have hτm := hsome_m s hslt hsp_s
          funext i
          simp only [hm_f, Bool.xor_false, Bool.false_and]
          rw [show (if i = vOut then τm vOut else if Nb ≤ i ∧ i < Nb + m then τm i
              else if Kb ≤ i ∧ i < Kb + (n - (2 * m + 2)) then τm i else τm i) = τm i by
            by_cases h1 : i = vOut
            · subst h1; simp
            · by_cases h2 : Nb ≤ i ∧ i < Nb + m
              · simp [h1, h2]
              · by_cases h3 : Kb ≤ i ∧ i < Kb + (n - (2 * m + 2)) <;> simp [h1, h2, h3]]
          exact congrFun hτm i
  obtain ⟨hin_end, hzp_end, hnone_end, hsome_end⟩ := hloop (n / 2) (by omega)
  refine ⟨hin_end, hzp_end, ?_, ?_⟩
  · intro N K hdec
    obtain ⟨nBits, kBits, hx, rfl, rfl⟩ := (decodePairBits_eq_some_iff x N K).mp hdec
    set s := nBits.length
    have hlen : n = 2 * s + 2 + kBits.length := by
      dsimp only [n]; rw [hx]; simp [doubleBits_length]; omega
    have hs_lt : s < n / 2 := by omega
    have hsp : propSplitPred (asgOfList x) n s = true := by
      dsimp only [n]; rw [hx]; exact propSplitPred_of_doubleBits nBits kBits
    have hτ := hsome_end s hs_lt hsp
    dsimp only [Out] at hNK
    unfold parsePropPairG
    refine ⟨by rw [hτ]; simp, ?_, ?_⟩
    · apply val_eq_decodeNatBits nBits n _ Nb (by omega)
      · intro j hj
        rw [hτ]
        have h1 : Nb + j ≠ vOut := by omega
        have h2 : Nb ≤ Nb + j ∧ Nb + j < Nb + s := by omega
        simp only [h1, h2, ite_false, Nat.add_sub_cancel_left]
        rw [hin (2 * j + 1) (by omega), hx]
        exact (asgOfList_doubleBits_prefix nBits (false :: true :: kBits) j hj).2
      · intro j hj1 hj2
        rw [hτ]
        have h1 : Nb + j ≠ vOut := by omega
        have h2 : ¬ (Nb ≤ Nb + j ∧ Nb + j < Nb + s) := by omega
        have h3 : ¬ (Kb ≤ Nb + j ∧ Nb + j < Kb + (n - (2 * s + 2))) := by omega
        simp only [h1, h2, h3, ite_false]
        exact hzN (Nb + j) (by omega) (by omega)
    · apply val_eq_decodeNatBits kBits n _ Kb (by omega)
      · intro j hj
        rw [hτ]
        have h1 : Kb + j ≠ vOut := by omega
        have h2 : ¬ (Nb ≤ Kb + j ∧ Kb + j < Nb + s) := by omega
        have h3 : Kb ≤ Kb + j ∧ Kb + j < Kb + (n - (2 * s + 2)) := by omega
        simp only [h1, h2, h3, ite_false, Nat.add_sub_cancel_left]
        rw [hin (2 * s + 2 + j) (by omega), hx]
        have := asgOfList_doubleBits_after nBits (false :: true :: kBits) (2 + j)
        rw [show 2 * nBits.length + (2 + j) = 2 * s + 2 + j by omega] at this
        rw [this, show 2 + j = (j + 1) + 1 by omega, asgOfList_cons_succ, asgOfList_cons_succ]; simp [asgOfList, hj]
      · intro j hj1 hj2
        rw [hτ]
        have h1 : Kb + j ≠ vOut := by omega
        have h2 : ¬ (Nb ≤ Kb + j ∧ Kb + j < Nb + s) := by omega
        have h3 : ¬ (Kb ≤ Kb + j ∧ Kb + j < Kb + (n - (2 * s + 2))) := by omega
        simp only [h1, h2, h3, ite_false]
        exact hzK (Kb + j) (by omega) (by omega)
  · intro hnone
    exact hnone_end (fun s hs => propSplitPred_all_false_of_none hnone s (by omega))

/-! ## Section 3: Quantum Circuit Family propFactoringFamily & DecidesQuantum -/

def propFFPrefixAG (n : Nat) : List AG :=
  parsePropPairG n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n) ++
  copyG (ffNb n) (ffNodesBase n) (ffW n + 1) ++
  [AG.x (ffOhBase n)]

def propFFFullGates (n : Nat) : List (QGate (ffTotalWires n)) :=
  compile (ffTotalWires n) (propFFPrefixAG n) ++ ffRoundsFrom n (ffR n) 0 (by omega)

def propFactoringFamily : QuantumFamily := fun n =>
  if _h : n < 6 then
    { ancillas := 1
      gates := []
      output := ⟨0, by omega⟩ }
  else
    { ancillas := ffTotalWires n - n
      gates := (propFFFullGates n).map (mapQGate (ffWireMap n) (ffWireMap_inj n))
      output := ffWireMap n ⟨ffOutWire n, ffOutWire_lt n⟩ }

theorem propFFPrefixAG_valid (n : Nat) : Valid (propFFPrefixAG n) := by
  unfold propFFPrefixAG
  have hNb : ffNb n = n := rfl
  have hKb : ffNb n + (n + 5) = ffKb n := rfl
  have hV : ffKb n + (n + 5) = ffValid n := rfl
  have hV_sub : ffValid n + 1 ≤ ffSubWork n := by
    unfold ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase
      ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase; omega
  refine valid_append (valid_append ?_ ?_) (fun g hg => by simp at hg; subst hg; simp [AG.ok])
  · exact parsePropPairG_valid n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n)
      (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  · exact copyG_valid (ffNb n) (ffNodesBase n) (ffW n + 1)
      (Or.inl (by unfold ffNodesBase; dsimp only [ffW]; omega))

theorem propFFPrefixAG_touch (n : Nat) : Touch (· < ffTotalWires n) (propFFPrefixAG n) := by
  unfold propFFPrefixAG
  have hNb : ffNb n = n := rfl
  have hKb : ffNb n + (n + 5) = ffKb n := rfl
  have hV : ffKb n + (n + 5) = ffValid n := rfl
  have hps : parsePairSize n ≤ ffSubSize n := Nat.le_max_left _ _
  have hV_sub : ffValid n + 1 ≤ ffSubWork n := by
    unfold ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase
      ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase; omega
  have hTot : ffSubWork n + ffSubSize n = ffTotalWires n := rfl
  refine touch_append (touch_append ?_ ?_) ?_
  · exact touch_mono (fun i hi => by rcases hi with h | h | h | h | h <;> omega)
      (parsePropPairG_touch n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n))
  · exact touch_mono (fun i hi => by
      have hNodes : ffValid n + 1 = ffNodesBase n := rfl
      have hOh : ffNodesBase n + ffNodes n * (ffW n + 1) = ffOhBase n := rfl
      have hOh_sub : ffOhBase n ≤ ffSubWork n := by
        unfold ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase
          ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase; omega
      have hN1 : 1 ≤ ffNodes n := by dsimp only [ffNodes]; omega
      rcases hi with ⟨a, b⟩ | ⟨a, b⟩
      · dsimp only [ffW] at b; omega
      · have : ffW n + 1 ≤ ffNodes n * (ffW n + 1) := Nat.le_mul_of_pos_left _ hN1
        omega)
      (copyG_touch (ffNb n) (ffNodesBase n) (ffW n + 1))
  · intro g hg; simp at hg; subst hg; simp [AG.all]
    unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero
      ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase
    have : 1 ≤ (ffR n + 1) * ffW n := Nat.mul_pos (Nat.succ_pos _) (by dsimp only [ffW]; omega)
    omega

private theorem run_untouched_of_touch_local {P : Nat → Prop} : ∀ (L : List AG),
    Touch P L → ∀ (σ : Asg) (i : Nat), ¬ P i → run L σ i = σ i
  | [], _, _, _, _ => rfl
  | g :: L, ht, σ, i, hi => by
    have hg : g.all P := ht g List.mem_cons_self
    have hL : Touch P L := fun g' hg' => ht g' (List.mem_cons_of_mem _ hg')
    rw [run_cons, run_untouched_of_touch_local L hL _ i hi]
    cases g with
    | x t =>
      have hne : i ≠ t := fun h => hi (h ▸ hg)
      simp [AG.step, hne]
    | cx c t =>
      have hne : i ≠ t := fun h => hi (h ▸ hg.2)
      simp [AG.step, hne]
    | ccx a b t =>
      have hne : i ≠ t := fun h => hi (h ▸ hg.2.2)
      simp [AG.step, hne]

theorem propFFPrefix_inv (x : List Bool) (hn : 6 ≤ x.length) :
    let n := x.length
    let s0 := pullBits (ffWireMap n) ((Bits.ofList x).padZeros (ffTotalWires n - n))
    let bs1 := forward (compile (ffTotalWires n) (propFFPrefixAG n)) s0
    (∀ N K, decodePairBits x = some (N, K) → FFInv n N K true 0 bs1 (recSplitInit N)) ∧
    (decodePairBits x = none → FFInv n 0 0 false 0 bs1 (recSplitInit 0)) := by
  intro n s0 bs1
  have ⟨hs0_in, hs0_hi⟩ := envOf_pullBits_padZeros_ofList x
  have hrun : envOf bs1 = run (propFFPrefixAG n) (envOf s0) :=
    envOf_forward_compile (propFFPrefixAG n) (propFFPrefixAG_touch n) (propFFPrefixAG_valid n) s0
  set σ0 := envOf s0
  set σ1 := run (parsePropPairG n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n)) σ0
  set σ2 := run (copyG (ffNb n) (ffNodesBase n) (ffW n + 1)) σ1
  set σ3 := run [AG.x (ffOhBase n)] σ2
  have hσ3 : envOf bs1 = σ3 := by
    rw [hrun]; simp only [propFFPrefixAG, run_append]; rfl
  have hNb : ffNb n = n := rfl
  have hKb : ffNb n + (n + 5) = ffKb n := rfl
  have hV : ffKb n + (n + 5) = ffValid n := rfl
  have hNodes : ffValid n + 1 = ffNodesBase n := rfl
  have hOh : ffNodesBase n + ffNodes n * (ffW n + 1) = ffOhBase n := rfl
  have hOh_Do : ffOhBase n + (ffR n + 1) * ffW n = ffDoSplitBase n := rfl
  have hDo_D : ffDoSplitBase n + ffR n = ffDRegBase n := rfl
  have hD_Q : ffDRegBase n + ffR n * (ffW n + 1) = ffQTmp n := rfl
  have hQ_Rf : ffQTmp n ≤ ffRfBase n := by
    unfold ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit; omega
  have hRf_QB : ffRfBase n + ffR n * totalCopies n = ffQBlockBase n := rfl
  have hQB_Ext : ffQBlockBase n + ffR n * roundOracleWires n = ffExtWork n := rfl
  have hExt_Sub : ffExtWork n + extractWorkSize n = ffSubWork n := rfl
  have hSub_Tot : ffSubWork n + ffSubSize n = ffTotalWires n := rfl
  have hps_le : parsePairSize n ≤ ffSubSize n := Nat.le_max_left _ _
  have hV_sub : ffValid n + 1 ≤ ffSubWork n := by
    unfold ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase
      ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase; omega
  have hp_spec := parsePropPairG_spec x (ffNb n) (ffKb n) (ffValid n) (ffSubWork n)
    (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inr (by omega)) (Or.inr (by omega))
    σ0 hs0_in (hs0_hi _ (by omega))
    (fun i hi1 _ => hs0_hi i (by omega))
    (fun i hi1 _ => hs0_hi i (by omega))
    (fun i hi1 _ => hs0_hi i (by omega))
  have hσ1_untouched : ∀ i, ¬ (i < n) → ¬ (ffNb n ≤ i ∧ i < ffNb n + n) →
      ¬ (ffKb n ≤ i ∧ i < ffKb n + n) → i ≠ ffValid n →
      ¬ (ffSubWork n ≤ i ∧ i < ffSubWork n + parsePairSize n) → σ1 i = σ0 i := by
    intro i h1 h2 h3 h4 h5
    dsimp only [σ1]
    exact run_untouched_of_touch_local (parsePropPairG n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n))
      (parsePropPairG_touch n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n)) σ0 i
      (fun h => by
        rcases h with h | h | h | h | h
        · exact h1 h
        · exact h2 h
        · exact h3 h
        · exact h4 h
        · exact h5 h)
  have hσ1_ge_nodes : ∀ i, ffNodesBase n ≤ i → i < ffTotalWires n → σ1 i = false := by
    intro i hi1 hi2
    by_cases hsub : ffSubWork n ≤ i ∧ i < ffSubWork n + parsePairSize n
    · exact hp_spec.2.1 i hsub.1 hsub.2
    · rw [hσ1_untouched i (by omega) (by omega) (by omega) (by omega) hsub]
      exact hs0_hi i (by omega)
  have hσ2_eq : ∀ i, σ2 i = if ffNodesBase n ≤ i ∧ i < ffNodesBase n + (ffW n + 1) then
      σ1 i ^^ σ1 (ffNb n + (i - ffNodesBase n)) else σ1 i :=
    fun i => copyG_spec (ffNb n) (ffNodesBase n) (ffW n + 1)
      (Or.inl (by unfold ffNodesBase ffValid ffKb; dsimp only [ffW]; omega)) σ1 i
  have hσ3_eq : ∀ i, σ3 i = if i = ffOhBase n then !σ2 i else σ2 i := by
    intro i; simp [σ3, run, AG.step]
  have hbuild : ∀ (N K : Nat) (v : Bool),
      σ1 (ffValid n) = v →
      val σ1 (ffNb n) (ffW n + 1) = N →
      val σ1 (ffKb n) (ffW n + 1) = K →
      N ≤ 2 ^ ffW n →
      FFInv n N K v 0 bs1 (recSplitInit N) := by
    intro N K v hv1 hN1 hK1 hNle
    have hNodes0_lt : ffNodesBase n + (ffW n + 1) ≤ ffOhBase n := by
      have := ffNode_end_le n 0 (by dsimp only [ffR]; omega)
      unfold ffNode at this; simpa using this
    have hOh0_lt : ffOhBase n < ffTotalWires n := by
      unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase
        ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffSubSize parsePairSize; omega
    have hσ3_ge_oh : ∀ i, ffOhBase n < i → i < ffTotalWires n → σ3 i = false := by
      intro i hi1 hi2
      rw [hσ3_eq i, ite_eq_right (by omega), hσ2_eq i, ite_eq_right (by omega)]
      exact hσ1_ge_nodes i (by omega) hi2
    have hσ3_lt_nodes : ∀ i, i < ffNodesBase n → σ3 i = σ1 i := by
      intro i hi
      rw [hσ3_eq i, ite_eq_right (by omega), hσ2_eq i, ite_eq_right (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hσ3]; rw [val_congr (fun j hj1 hj2 => hσ3_lt_nodes j (by dsimp only [ffW] at hj2; omega))]; exact hN1
    · rw [hσ3]; rw [val_congr (fun j hj1 hj2 => hσ3_lt_nodes j (by dsimp only [ffW] at hj2; omega))]; exact hK1
    · rw [hσ3, hσ3_lt_nodes (ffValid n) (by omega)]; exact hv1
    · intro i hi
      rw [hσ3]
      by_cases hi0 : i = 0
      · subst hi0
        have hcongr : ∀ j, ffNode n 0 ≤ j → j < ffNode n 0 + (ffW n + 1) →
            σ3 j = σ1 (ffNb n + (j - ffNodesBase n)) := by
          intro j hj1 hj2
          unfold ffNode at hj1 hj2; simp only [Nat.zero_mul, Nat.add_zero] at hj1 hj2
          rw [hσ3_eq j, ite_eq_right (by omega), hσ2_eq j, ite_eq_left ⟨hj1, hj2⟩,
              hσ1_ge_nodes j hj1 (by omega), Bool.false_xor]
        have hval : val σ3 (ffNode n 0) (ffW n + 1) = val σ1 (ffNb n) (ffW n + 1) := by
          have hgen : ∀ (m a b : Nat), (∀ j, j < m → σ3 (a + j) = σ1 (b + j)) → val σ3 a m = val σ1 b m := by
            intro m; induction m with
            | zero => intros; rfl
            | succ m ih =>
              intro a b hab
              simp only [val, show σ3 a = σ1 b by simpa using hab 0 (Nat.zero_lt_succ m)]
              rw [ih (a + 1) (b + 1) (fun j hj => by
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hab (j + 1) (Nat.succ_lt_succ hj))]
          apply hgen
          intro j hj
          have := hcongr (ffNode n 0 + j) (by omega) (by omega)
          unfold ffNode at this ⊢; simp only [Nat.zero_mul, Nat.add_zero] at this ⊢
          simpa [Nat.add_sub_cancel_left] using this
        rw [hval, hN1]; rfl
      · have hge1 : ffNodesBase n + (ffW n + 1) ≤ ffNode n i := by
          unfold ffNode
          have : 1 * (ffW n + 1) ≤ i * (ffW n + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        have hlt_oh : ffNode n i + (ffW n + 1) ≤ ffOhBase n := by
          have h1 : (i + 1) * (ffW n + 1) ≤ ffNodes n * (ffW n + 1) := Nat.mul_le_mul_right _ (by omega)
          have h2 : i * (ffW n + 1) + (ffW n + 1) ≤ ffNodes n * (ffW n + 1) := by
            simpa [Nat.add_mul, Nat.one_mul] using h1
          unfold ffNode; omega
        have hz : val σ3 (ffNode n i) (ffW n + 1) = 0 := by
          apply val_zero_of_false; intro j hj
          rw [hσ3_eq _, ite_eq_right (by omega), hσ2_eq _, ite_eq_right (by omega)]
          exact hσ1_ge_nodes _ (by omega) (by omega)
        rw [hz]; simp [recSplitInit, hi0]
    · intro i hi1 hi2 j hj
      rw [hσ3]
      simp only [recSplitInit] at hi1
      have hge1 : ffNodesBase n + (ffW n + 1) ≤ ffNode n i := by
        unfold ffNode
        have : 1 * (ffW n + 1) ≤ i * (ffW n + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hlt_oh : ffNode n i + (ffW n + 1) ≤ ffOhBase n := by
        have h1 : (i + 1) * (ffW n + 1) ≤ ffNodes n * (ffW n + 1) := Nat.mul_le_mul_right _ (by omega)
        have h2 : i * (ffW n + 1) + (ffW n + 1) ≤ ffNodes n * (ffW n + 1) := by
          simpa [Nat.add_mul, Nat.one_mul] using h1
        unfold ffNode; omega
      rw [hσ3_eq _, ite_eq_right (by omega), hσ2_eq _, ite_eq_right (by omega)]
      exact hσ1_ge_nodes _ (by omega) (by omega)
    · simp [recSplitInit]
    · intro j hj
      rw [hσ3]; unfold ffOh; simp only [Nat.zero_mul, Nat.add_zero, recSplitInit]
      by_cases hj0 : j = 0
      · subst hj0
        rw [Nat.add_zero, hσ3_eq _, ite_eq_left rfl, hσ2_eq _, ite_eq_right (by omega),
            hσ1_ge_nodes _ (by omega) hOh0_lt]; rfl
      · have hlt_tot : ffOhBase n + j < ffTotalWires n := by
          have := ffOh_end_le n 0 (by omega)
          unfold ffOh at this; simp only [Nat.zero_mul, Nat.add_zero] at this
          unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero
            ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase; omega
        rw [hσ3_ge_oh _ (by omega) hlt_tot]; simp [hj0]
    · intro t ht1 ht2 j hj
      rw [hσ3]
      have hgt : ffOhBase n < ffOh n t + j := by
        unfold ffOh
        have h1 : 1 * ffW n ≤ t * ffW n := Nat.mul_le_mul_right _ (by omega)
        have h2 : 1 ≤ ffW n := by dsimp only [ffW]; omega
        omega
      have hlt : ffOh n t + j < ffTotalWires n := by
        have := ffOh_end_le n t ht2
        unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero
          ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase; omega
      exact hσ3_ge_oh _ hgt hlt
    · intro t _ ht2
      rw [hσ3]
      have hlt : ffDoSplit n t < ffTotalWires n := by
        unfold ffDoSplit ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire
          ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase; omega
      have hgt : ffOhBase n < ffDoSplit n t := by
        have h1 := ffOh_end_le n 0 (by dsimp only [ffR]; omega)
        unfold ffOh at h1
        have h2 : 1 ≤ ffW n := by dsimp only [ffW]; omega
        unfold ffDoSplit; omega
      exact hσ3_ge_oh _ hgt hlt
    · intro t _ ht2 j hj
      rw [hσ3]
      have h1 := ffDReg_end_le n t ht2
      have hgt : ffOhBase n < ffDReg n t + j := by
        unfold ffDReg ffDRegBase ffDoSplitBase; dsimp only [ffR, ffW]; omega
      have hlt : ffDReg n t + j < ffTotalWires n := by
        unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero
          ffAccBase ffFireBit ffZBit; omega
      exact hσ3_ge_oh _ hgt hlt
    · intro i hi1 hi2
      rw [hσ3]
      have hgt : ffOhBase n < i := by
        unfold ffQTmp ffDRegBase ffDoSplitBase at hi1; dsimp only [ffR, ffW] at hi1; omega
      have hlt : i < ffTotalWires n := by
        unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase; omega
      exact hσ3_ge_oh _ hgt hlt
    · intro t _ ht2 j hj
      rw [hσ3]
      have h1 := ffRf_end_le n t ht2
      have hgt : ffOhBase n < ffRf n t + j := by
        unfold ffRf ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp
          ffDRegBase ffDoSplitBase; dsimp only [ffR, ffW]; omega
      have hlt : ffRf n t + j < ffTotalWires n := by
        unfold ffTotalWires ffSubWork ffExtWork; omega
      exact hσ3_ge_oh _ hgt hlt
    · intro t _ ht2 j hj
      rw [hσ3]
      have h1 := ffQBlock_le n t ht2
      have hgt : ffOhBase n < ffQBlock n t + j := by
        unfold ffQBlock ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit
          ffQTmp ffDRegBase ffDoSplitBase; dsimp only [ffR, ffW]; omega
      exact hσ3_ge_oh _ hgt (by omega)
    · intro i hi1 hi2
      rw [hσ3]
      have hgt : ffOhBase n < i := by
        unfold ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit
          ffQTmp ffDRegBase ffDoSplitBase at hi1; dsimp only [ffR, ffW] at hi1; omega
      exact hσ3_ge_oh _ hgt hi2
    · intro i _
      simp only [recSplitInit]
      split
      · exact hNle
      · exact Nat.zero_le _
  have hval_split : ∀ (τ : Asg) (b l₁ l₂ : Nat),
      val τ b (l₁ + l₂) = val τ b l₁ + 2 ^ l₁ * val τ (b + l₁) l₂ := by
    intro τ b l₁ l₂
    induction l₁ generalizing b with
    | zero => simp [val]
    | succ m ihm =>
      rw [show m + 1 + l₂ = (m + l₂) + 1 by omega]
      simp only [val, Nat.pow_succ]
      rw [ihm (b + 1), show b + 1 + m = b + (m + 1) by omega]
      have : 2 * (val τ (b + 1) m + 2 ^ m * val τ (b + (m + 1)) l₂) =
          2 * val τ (b + 1) m + 2 ^ m * 2 * val τ (b + (m + 1)) l₂ := by
        rw [Nat.mul_add]; congr 1; ac_rfl
      omega
  have hval_ext : ∀ (base : Nat), (∀ j, n ≤ j → j < ffW n + 1 → σ1 (base + j) = false) →
      val σ1 base (ffW n + 1) = val σ1 base n := by
    intro base hz_hi
    have hsplit := hval_split σ1 base n 5
    have h5 : n + 5 = ffW n + 1 := rfl
    rw [← h5, hsplit]
    have hz5 : val σ1 (base + n) 5 = 0 := val_zero_of_false 5 σ1 (base + n) (fun j hj => by
      rw [show base + n + j = base + (n + j) by omega]
      exact hz_hi (n + j) (by omega) (by dsimp only [ffW]; omega))
    simp [hz5]
  have hNb_hi : ∀ j, n ≤ j → j < ffW n + 1 → σ1 (ffNb n + j) = false := by
    intro j hj1 hj2
    rw [hσ1_untouched (ffNb n + j) (by omega) (by omega) (by dsimp only [ffW] at hj2; omega)
      (by dsimp only [ffW] at hj2; omega) (by dsimp only [ffW] at hj2; omega)]
    exact hs0_hi (ffNb n + j) (by omega)
  have hKb_hi : ∀ j, n ≤ j → j < ffW n + 1 → σ1 (ffKb n + j) = false := by
    intro j hj1 hj2
    rw [hσ1_untouched (ffKb n + j) (by omega) (by omega) (by dsimp only [ffW] at hj2; omega)
      (by dsimp only [ffW] at hj2; omega) (by dsimp only [ffW] at hj2; omega)]
    exact hs0_hi (ffKb n + j) (by omega)
  constructor
  · intro N K hdec
    obtain ⟨hv, hNv, hKv⟩ := hp_spec.2.2.1 N K hdec
    have ⟨hNn, _⟩ := decodePairBits_bounds hdec
    have hNle : N ≤ 2 ^ ffW n := Nat.le_trans (Nat.le_of_lt hNn)
      (Nat.pow_le_pow_right (by decide) (by dsimp only [ffW]; omega))
    exact hbuild N K true hv (by rw [hval_ext (ffNb n) hNb_hi, hNv])
      (by rw [hval_ext (ffKb n) hKb_hi, hKv]) hNle
  · intro hnone
    have hσ1_eq : σ1 = σ0 := hp_spec.2.2.2 hnone
    refine hbuild 0 0 false (by rw [hσ1_eq]; exact hs0_hi (ffValid n) (by omega)) ?_ ?_ (Nat.zero_le _)
    · rw [hσ1_eq]; exact val_zero_of_false _ _ _ (fun j _ => hs0_hi _ (by omega))
    · rw [hσ1_eq]; exact val_zero_of_false _ _ _ (fun j _ => hs0_hi _ (by omega))

private theorem hadamards_evalQGates_eq_countH_local {M : Nat} :
    ∀ (gs : List (QGate M)) (st : QState M),
      (evalQGates gs st).hadamards = st.hadamards + countH gs
  | [], _ => by simp [evalQGates, countH]
  | g :: gs, st => by
    simp only [evalQGates_cons, hadamards_evalQGates_eq_countH_local gs]
    cases g <;> simp [applyQGate, countH, isH] <;> omega

private theorem countH_append_local {M : Nat} : ∀ (gs₁ gs₂ : List (QGate M)),
    countH (gs₁ ++ gs₂) = countH gs₁ + countH gs₂
  | [], _ => by simp [countH]
  | g :: gs₁, gs₂ => by simp [countH, countH_append_local gs₁ gs₂]; omega

private theorem evalQGates_append_local {M : Nat} (gs₁ gs₂ : List (QGate M)) (st : QState M) :
    evalQGates (gs₁ ++ gs₂) st = evalQGates gs₂ (evalQGates gs₁ st) := by
  simp [evalQGates, List.foldl_append]

private theorem countH_compile_zero {M : Nat} : ∀ (L : List AG), countH (compile M L) = 0
  | [] => rfl
  | g :: L => by
    change countH (g.toQ M ++ compile M L) = 0
    rw [countH_append_local, countH_compile_zero L]
    cases g <;> simp only [AG.toQ] <;> split <;> simp [countH, isH]

private theorem countH_propFFFullGates (n : Nat) :
    countH (propFFFullGates n) = ffR n * countH (roundOracleCircuit n) := by
  unfold propFFFullGates
  rw [countH_append_local, countH_compile_zero, Nat.zero_add]
  exact countH_ffRoundsFrom n (ffR n) 0 (by omega)

theorem propFactoringFamily_no_acceptWeight_zero (x : List Bool) (hno : ¬ PvsBQP.Factoring x) :
    acceptWeight (runQuantum (propFactoringFamily x.length) (Bits.ofList x))
      (propFactoringFamily x.length).output = 0 := by
  set n := x.length
  by_cases hn : n < 6
  · unfold propFactoringFamily runQuantum
    rw [dite_eq_left hn]
    simp only [evalQGates, List.foldl_nil, acceptWeight_basisState]
    have h0 : ((Bits.ofList x).padZeros 1).get ⟨0, by omega⟩ = false := rfl
    rw [h0]; rfl
  · have hn6 : 6 ≤ n := by omega
    unfold propFactoringFamily runQuantum
    rw [dite_eq_right hn]
    dsimp only []
    rw [evalQGates_mapQGate (ffWireMap n) (ffWireInv n) (ffWireMap_inj n) (ffWireMap_wireInv n)]
    rw [acceptWeight_pushState (ffWireMap n) (ffWireInv n) (ffWireInv_wireMap n) (ffWireMap_wireInv n)]
    unfold propFFFullGates
    rw [evalQGates_append_local, evalQGates_compile_basis]
    have hpref := propFFPrefix_inv x hn6
    cases hdec : decodePairBits x with
    | none =>
      exact ffRoundsFrom_no_eq_zero n 0 0 false hn6 (Or.inl rfl) (ffR n) 0 (by omega)
        _ (recSplitInit 0) (fun _ => ⟨0, 2, 0⟩) (hpref.2 hdec) rfl
    | some p =>
      obtain ⟨N, K⟩ := p
      have hno' : ¬ FactoringLang (pairBits N K) := fun h => hno ((propFactoring_iff_stage4 hdec).mpr h)
      exact ffRoundsFrom_no_eq_zero n N K true hn6 (Or.inr hno') (ffR n) 0 (by omega)
        _ (recSplitInit N) (fun _ => ⟨0, 2, 0⟩) (hpref.1 N K hdec) rfl

theorem propFactoringFamily_decides : DecidesQuantum propFactoringFamily PvsBQP.Factoring := by
  intro x
  set n := x.length
  constructor
  · intro hyes
    cases hdec : decodePairBits x with
    | none => unfold PvsBQP.Factoring at hyes; rw [hdec] at hyes; exact False.elim hyes
    | some p =>
      obtain ⟨N, K⟩ := p
      have hd_ex : ∃ d : Nat, 2 ≤ d ∧ d ≤ K ∧ d < N ∧ d ∣ N := by
        unfold PvsBQP.Factoring at hyes; rwa [hdec] at hyes
      obtain ⟨d, hd2, hdK, hdN, hdvd⟩ := hd_ex
      have hN4 : 4 ≤ N := by
        have hq : 2 ≤ N / d := by
          have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
          by_contra hlt
          have : N / d ≤ 1 := by omega
          have : d * (N / d) ≤ d * 1 := Nat.mul_le_mul_left d this
          omega
        have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
        have : 2 * 2 ≤ d * (N / d) := Nat.mul_le_mul hd2 hq
        omega
      have ⟨hNn, _⟩ := decodePairBits_bounds hdec
      have hn6 : 6 ≤ n := by
        by_contra hlt
        have hdiv : n / 2 ≤ 2 := by omega
        have hpow : 2 ^ (n / 2) ≤ 4 := Nat.pow_le_pow_right (by decide) hdiv
        dsimp only [n] at hpow; omega
      have hnNot : ¬ n < 6 := by omega
      unfold accepts propFactoringFamily runQuantum
      rw [dite_eq_right hnNot]
      dsimp only []
      rw [evalQGates_mapQGate (ffWireMap n) (ffWireInv n) (ffWireMap_inj n) (ffWireMap_wireInv n)]
      rw [acceptWeight_pushState (ffWireMap n) (ffWireInv n) (ffWireInv_wireMap n) (ffWireMap_wireInv n)]
      have hhad : (pushState (ffWireMap n)
          (evalQGates (propFFFullGates n)
            (basisState (pullBits (ffWireMap n) ((Bits.ofList x).padZeros (ffTotalWires n - n)))))).hadamards =
          ffR n * countH (roundOracleCircuit n) := by
        show (evalQGates (propFFFullGates n) _).hadamards = _
        rw [hadamards_evalQGates_eq_countH_local, countH_propFFFullGates]; simp [basisState]
      rw [hhad]
      unfold propFFFullGates
      rw [evalQGates_append_local, evalQGates_compile_basis]
      have hpref := (propFFPrefix_inv x hn6).1 N K hdec
      have hyes' : FactoringLang (pairBits N K) := (propFactoring_iff_stage4 hdec).mp hyes
      have hge := ffRoundsFrom_yes_ge n N K hn6 (by omega) hNn hyes'
        (ffR n) 0 (by omega) _ (recSplitInit N) (fun _ => ⟨0, 2, 0⟩) hpref rfl
        (fun _ h => absurd h (Nat.not_lt_zero _))
      have h4 : 4 * (n + 4) ≤ 6 * (n + 4) - ffR n := by unfold ffR; omega
      have hstep : 4 * (n + 4) * 2 ^ (ffR n * countH (roundOracleCircuit n)) ≤
          6 * (n + 4) * acceptWeight
            (evalQGates (ffRoundsFrom n (ffR n) 0 (by omega))
              (basisState (forward (compile (ffTotalWires n) (propFFPrefixAG n))
                (pullBits (ffWireMap n) ((Bits.ofList x).padZeros (ffTotalWires n - n))))))
            ⟨ffOutWire n, ffOutWire_lt n⟩ :=
        Nat.le_trans (Nat.mul_le_mul_right _ h4) hge
      have h2pos : 0 < 2 * (n + 4) := by omega
      have hmul2 : (2 * (n + 4)) * (2 * 2 ^ (ffR n * countH (roundOracleCircuit n))) ≤
          (2 * (n + 4)) * (3 * acceptWeight
            (evalQGates (ffRoundsFrom n (ffR n) 0 (by omega))
              (basisState (forward (compile (ffTotalWires n) (propFFPrefixAG n))
                (pullBits (ffWireMap n) ((Bits.ofList x).padZeros (ffTotalWires n - n))))))
            ⟨ffOutWire n, ffOutWire_lt n⟩) := by
        calc (2 * (n + 4)) * (2 * 2 ^ (ffR n * countH (roundOracleCircuit n)))
            = 4 * (n + 4) * 2 ^ (ffR n * countH (roundOracleCircuit n)) := by
                rw [show 4 = 2 * 2 from rfl]; ac_rfl
          _ ≤ 6 * (n + 4) * acceptWeight _ _ := hstep
          _ = (2 * (n + 4)) * (3 * acceptWeight _ _) := by
                rw [show 6 = 2 * 3 from rfl]; ac_rfl
      exact Nat.le_of_mul_le_mul_left hmul2 h2pos
  · intro hno
    unfold rejects
    rw [propFactoringFamily_no_acceptWeight_zero x hno, Nat.mul_zero]
    exact Nat.zero_le _

theorem propFactoringFamily_ancillas_poly : PolyBounded (fun n => (propFactoringFamily n).ancillas) := by
  have heq : (fun n => (propFactoringFamily n).ancillas) = (fun n => (factoringFamily n).ancillas) := by
    funext n; unfold propFactoringFamily factoringFamily; by_cases h : n < 6 <;> simp [h]
  rw [heq]; exact factoringFamily_ancillas_poly

private theorem compile_length_le_local (M : Nat) : ∀ (L : List AG), (compile M L).length ≤ L.length
  | [] => Nat.le_refl 0
  | g :: L => by
    show (g.toQ M ++ compile M L).length ≤ L.length + 1
    rw [List.length_append]
    have hg : (g.toQ M).length ≤ 1 := by
      cases g <;> simp only [AG.toQ] <;> split <;> simp
    have ih := compile_length_le_local M L
    omega

theorem propFactoringFamily_gates_poly : PolyBounded (fun n => (propFactoringFamily n).gates.length) := by
  refine ⟨60000000000000, 11, fun n => ?_⟩
  dsimp only []
  unfold propFactoringFamily
  by_cases hn : n < 6
  · rw [dite_eq_left hn]; exact Nat.zero_le _
  · rw [dite_eq_right hn]; dsimp only []; rw [List.length_map]
    unfold propFFFullGates
    rw [List.length_append]
    have hpref : (compile (ffTotalWires n) (propFFPrefixAG n)).length ≤ 20 * (n + 1) ^ 2 := by
      refine Nat.le_trans (compile_length_le_local _ _) ?_
      unfold propFFPrefixAG
      simp only [List.length_append, List.length_cons, List.length_nil, length_copyG_local]
      have hpp := length_parsePropPairG_poly n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n)
      have hp1 : n + 1 ≤ (n + 1) ^ 2 := by
        simpa [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 2)
      dsimp only [ffW]; omega
    have hrounds := ffRoundsFrom_length_poly n (ffR n) 0 (by omega)
    have hR : ffR n ≤ 8 * (n + 1) := by dsimp only [ffR]; omega
    have hRmul : ffR n * (7222000000000 * (n + 1) ^ 10) ≤ 57776000000000 * (n + 1) ^ 11 := by
      calc ffR n * (7222000000000 * (n + 1) ^ 10)
          ≤ (8 * (n + 1)) * (7222000000000 * (n + 1) ^ 10) := Nat.mul_le_mul_right _ hR
        _ = 57776000000000 * ((n + 1) * (n + 1) ^ 10) := by
              rw [show 57776000000000 = 8 * 7222000000000 from rfl]; ac_rfl
        _ = 57776000000000 * (n + 1) ^ 11 := by rw [← Nat.pow_succ']
    have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 11 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 2 ≤ 11)
    have hp3 : (n + 1) ^ 3 ≤ (n + 1) ^ 11 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 3 ≤ 11)
    omega


/-! ## Section 4a: Wire-Mapping Lemmas for parsePropPairG & propFFPrefixAG -/

open PvsBQP.Stage4.RMEmitDivFull
open PvsBQP.Stage4.RMEmitRoundOracle

/-- Mapped version of `oddCopyG`: copies `inOff + 2*j + 1` into `pFl + j`. -/
def oddCopyMappedG (inOff : Nat) : Nat → Nat → List AG
  | 0, _ => []
  | j + 1, pFl => oddCopyMappedG inOff j pFl ++ [.cx (inOff + (2 * j + 1)) (pFl + j)]

theorem oddCopyMappedG_eq_evenCopyMappedG (inOff pFl : Nat) : ∀ s,
    oddCopyMappedG inOff s pFl = evenCopyMappedG (inOff + 1) s pFl
  | 0 => rfl
  | j + 1 => by
    unfold oddCopyMappedG evenCopyMappedG
    rw [oddCopyMappedG_eq_evenCopyMappedG inOff pFl j]
    have h : inOff + (2 * j + 1) = (inOff + 1) + 2 * j := by omega
    rw [h]

/-- Fixed 5-gate tail of `propStepFlagsMapped`. -/
def propStepTailMapped (inOff s p : Nat) : List AG :=
  [.cx (inOff + 2 * s) (p + s), .x (p + s),
   .cx (inOff + (2 * s + 1)) (p + s + 1),
   .x (p + s + 2), .x (p + s + 3)]

/-- Mapped version of `propStepFlags`. -/
def propStepFlagsMapped (inOff s p : Nat) : List AG :=
  evenCopyMappedG inOff s p ++ oddCopyMappedG inOff s p ++ xRangeG p s ++
  propStepTailMapped inOff s p

/-- Mapped version of `propStepFwd`. -/
def propStepFwdMapped (inOff n s p : Nat) : List AG :=
  propStepFlagsMapped inOff s p ++ andChainAux p (p + n + 4) (s + 4)

/-- Mapped version of `parsePropPairStepG`. -/
def parsePropPairStepMappedG (inOff n s Nb Kb vOut p : Nat) : List AG :=
  propStepFwdMapped inOff n s p ++ parseStepCopyMapped inOff n s Nb Kb vOut p ++
    (propStepFwdMapped inOff n s p).reverse

/-- Mapped version of `parsePropPairLoopG`. -/
def parsePropPairLoopMappedG (inOff n Nb Kb vOut p : Nat) : Nat → List AG
  | 0 => []
  | m + 1 => parsePropPairLoopMappedG inOff n Nb Kb vOut p m ++
      parsePropPairStepMappedG inOff n m Nb Kb vOut p

/-- Mapped version of `parsePropPairG`. -/
def parsePropPairMappedG (inOff n Nb Kb vOut p : Nat) : List AG :=
  parsePropPairLoopMappedG inOff n Nb Kb vOut p (n / 2)

/-- Range helper for the loop emitter of `parsePropPairMappedG`. -/
def parsePropPairRangeMappedG (inOff n Nb Kb vOut p s : Nat) : Nat → List AG
  | 0 => []
  | r + 1 => parsePropPairStepMappedG inOff n s Nb Kb vOut p ++
      parsePropPairRangeMappedG inOff n Nb Kb vOut p (s + 1) r

private theorem parsePropPairRangeMappedG_snoc (inOff n Nb Kb vOut p : Nat) :
    ∀ r s, parsePropPairRangeMappedG inOff n Nb Kb vOut p s (r + 1) =
      parsePropPairRangeMappedG inOff n Nb Kb vOut p s r ++
      parsePropPairStepMappedG inOff n (s + r) Nb Kb vOut p
  | 0, s => by simp [parsePropPairRangeMappedG]
  | r + 1, s => by
    unfold parsePropPairRangeMappedG
    rw [parsePropPairRangeMappedG_snoc inOff n Nb Kb vOut p r (s + 1), List.append_assoc]
    have h : s + 1 + r = s + (r + 1) := by omega
    rw [h]

private theorem parsePropPairRangeMappedG_zero_eq (inOff n Nb Kb vOut p : Nat) :
    ∀ m, parsePropPairRangeMappedG inOff n Nb Kb vOut p 0 m =
      parsePropPairLoopMappedG inOff n Nb Kb vOut p m
  | 0 => rfl
  | m + 1 => by
    rw [parsePropPairRangeMappedG_snoc, Nat.zero_add,
        parsePropPairRangeMappedG_zero_eq inOff n Nb Kb vOut p m]
    rfl

theorem mapAG_oddCopyG (n pFl : Nat) (hp : n ≤ pFl) : ∀ s, 2 * s ≤ n →
    (oddCopyG s pFl).map (mapAG (ffWireNat n)) =
      oddCopyMappedG (ffTotalWires n - n) s (pFl - n)
  | 0, _ => rfl
  | j + 1, hj => by
    unfold oddCopyG oddCopyMappedG
    rw [List.map_append, mapAG_oddCopyG n pFl hp j (by omega)]
    simp only [List.map_cons, List.map_nil, mapAG]
    rw [ffWireNat_lt_eq n (2 * j + 1) (by omega), ffWireNat_ge_eq n (pFl + j) (by omega)]
    have : pFl + j - n = pFl - n + j := by omega
    rw [this]

theorem mapAG_xRangeG (n pFl : Nat) (hp : n ≤ pFl) : ∀ s,
    (xRangeG pFl s).map (mapAG (ffWireNat n)) = xRangeG (pFl - n) s
  | 0 => rfl
  | j + 1 => by
    unfold xRangeG
    rw [List.map_append, mapAG_xRangeG n pFl hp j]
    simp only [List.map_cons, List.map_nil, mapAG, ffWireNat_ge_eq n (pFl + j) (by omega)]
    have : pFl + j - n = pFl - n + j := by omega
    rw [this]

theorem mapAG_propStepFlags (n s p : Nat) (hs : 2 * s + 2 ≤ n) (hp : n ≤ p) :
    (propStepFlags s p).map (mapAG (ffWireNat n)) =
      propStepFlagsMapped (ffTotalWires n - n) s (p - n) := by
  unfold propStepFlags propStepFlagsMapped propStepTailMapped
  simp only [List.map_append, List.map_cons, List.map_nil, mapAG]
  rw [mapAG_evenCopyG n p hp s (by omega),
      mapAG_oddCopyG n p hp s (by omega),
      mapAG_xRangeG n p hp s,
      ffWireNat_lt_eq n (2 * s) (by omega),
      ffWireNat_ge_eq n (p + s) (by omega),
      ffWireNat_lt_eq n (2 * s + 1) (by omega),
      ffWireNat_ge_eq n (p + s + 1) (by omega),
      ffWireNat_ge_eq n (p + s + 2) (by omega),
      ffWireNat_ge_eq n (p + s + 3) (by omega)]
  have h0 : p + s - n = p - n + s := by omega
  have h1 : p + s + 1 - n = p - n + s + 1 := by omega
  have h2 : p + s + 2 - n = p - n + s + 2 := by omega
  have h3 : p + s + 3 - n = p - n + s + 3 := by omega
  rw [h0, h1, h2, h3]

theorem mapAG_parsePropPairStepG (n s Nb Kb vOut p : Nat) (hs : 2 * s + 2 ≤ n)
    (hNb : n ≤ Nb) (hKb : n ≤ Kb) (hv : n ≤ vOut) (hp : n ≤ p) :
    (parsePropPairStepG n s Nb Kb vOut p).map (mapAG (ffWireNat n)) =
      parsePropPairStepMappedG (ffTotalWires n - n) n s (Nb - n) (Kb - n) (vOut - n) (p - n) := by
  have hfwd : (propStepFwd n s p).map (mapAG (ffWireNat n)) =
      propStepFwdMapped (ffTotalWires n - n) n s (p - n) := by
    unfold propStepFwd propStepFwdMapped
    rw [List.map_append, mapAG_propStepFlags n s p hs hp,
        mapAG_andChainAux n p (p + n + 4) hp (by omega)]
    have : p + n + 4 - n = p - n + n + 4 := by omega
    rw [this]
  have hcp : (parseStepCopy n s Nb Kb vOut p).map (mapAG (ffWireNat n)) =
      parseStepCopyMapped (ffTotalWires n - n) n s (Nb - n) (Kb - n) (vOut - n) (p - n) := by
    unfold parseStepCopy parseStepCopyMapped
    simp only [List.map_append, List.map_cons, List.map_nil, mapAG]
    have hc : n ≤ p + n + 4 + (s + 3) := by omega
    have hceq : p + n + 4 + (s + 3) - n = p - n + n + 4 + (s + 3) := by omega
    rw [ffWireNat_ge_eq n _ hc, ffWireNat_ge_eq n vOut hv,
        mapAG_oddCCopyG n _ Nb hc hNb s (by omega),
        mapAG_ccopyG_in n _ hc (2 * s + 2) Kb (n - (2 * s + 2)) (by omega) hKb, hceq]
  unfold parsePropPairStepG parsePropPairStepMappedG
  rw [List.map_append, List.map_append, List.map_reverse, hfwd, hcp]

theorem mapAG_parsePropPairLoopG (n Nb Kb vOut p : Nat)
    (hNb : n ≤ Nb) (hKb : n ≤ Kb) (hv : n ≤ vOut) (hp : n ≤ p) :
    ∀ m, 2 * m ≤ n →
      (parsePropPairLoopG n Nb Kb vOut p m).map (mapAG (ffWireNat n)) =
        parsePropPairLoopMappedG (ffTotalWires n - n) n (Nb - n) (Kb - n) (vOut - n) (p - n) m
  | 0, _ => rfl
  | m + 1, hm => by
    unfold parsePropPairLoopG parsePropPairLoopMappedG
    rw [List.map_append, mapAG_parsePropPairLoopG n Nb Kb vOut p hNb hKb hv hp m (by omega),
        mapAG_parsePropPairStepG n m Nb Kb vOut p (by omega) hNb hKb hv hp]

theorem mapAG_parsePropPairG (n Nb Kb vOut p : Nat)
    (hNb : n ≤ Nb) (hKb : n ≤ Kb) (hv : n ≤ vOut) (hp : n ≤ p) :
    (parsePropPairG n Nb Kb vOut p).map (mapAG (ffWireNat n)) =
      parsePropPairMappedG (ffTotalWires n - n) n (Nb - n) (Kb - n) (vOut - n) (p - n) :=
  mapAG_parsePropPairLoopG n Nb Kb vOut p hNb hKb hv hp (n / 2) (by omega)

private theorem touch_of_shiftUp_local {n : Nat} {L0 : List AG}
    (h : Touch (· < ffTotalWires n) (L0.map (shiftUpAG n))) :
    Touch (fun i => i + n < ffTotalWires n) L0 := by
  intro g hg
  have h1 := h (shiftUpAG n g) (List.mem_map_of_mem hg)
  cases g <;> simpa [shiftUpAG, AG.all] using h1

private theorem ffOhBase_sub_local (n : Nat) : ffOhBase n - n = (2 * n + 19) * n + 46 := by
  unfold ffOhBase ffNodesBase ffValid ffKb ffNb ffW; grind

private theorem propFFPrefixAG_mapped (n : Nat) :
    (compile (ffTotalWires n) (propFFPrefixAG n)).map (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      compile (n + (ffTotalWires n - n))
        (parsePropPairMappedG (ffTotalWires n - n) n 0 (n + 5) (2 * n + 10) (ffSubWork n - n)) ++
      compile (n + (ffTotalWires n - n)) (copyG 0 (2 * n + 11) (n + 5)) ++
      compile (n + (ffTotalWires n - n)) [AG.x (ffOhBase n - n)] := by
  have ht := propFFPrefixAG_touch n
  unfold propFFPrefixAG at ht ⊢
  have ht1 : Touch (· < ffTotalWires n) (parsePropPairG n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n)) :=
    fun g hg => ht g (List.mem_append_left _ (List.mem_append_left _ hg))
  have ht2 : Touch (· < ffTotalWires n) (copyG (ffNb n) (ffNodesBase n) (ffW n + 1)) :=
    fun g hg => ht g (List.mem_append_left _ (List.mem_append_right _ hg))
  have ht3 : Touch (· < ffTotalWires n) [AG.x (ffOhBase n)] :=
    fun g hg => ht g (List.mem_append_right _ hg)
  simp only [compile_append, List.map_append]
  have hNb_sub : ffNb n - n = 0 := by unfold ffNb; omega
  have hKb_sub : ffKb n - n = n + 5 := by unfold ffKb ffNb ffW; omega
  have hValid_sub : ffValid n - n = 2 * n + 10 := by unfold ffValid ffKb ffNb ffW; omega
  have h1 : (compile (ffTotalWires n) (parsePropPairG n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n))).map
      (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      compile (n + (ffTotalWires n - n))
        (parsePropPairMappedG (ffTotalWires n - n) n 0 (n + 5) (2 * n + 10) (ffSubWork n - n)) := by
    rw [compile_mapAG_ffWireMap n _ ht1,
        mapAG_parsePropPairG n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n)
          (by unfold ffNb; omega)
          (by unfold ffKb ffNb; omega)
          (by unfold ffValid ffKb ffNb; omega)
          (by unfold ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega),
        hNb_sub, hKb_sub, hValid_sub]
  have h2eq : (copyG 0 (2 * n + 11) (n + 5)).map (shiftUpAG n) =
      copyG (ffNb n) (ffNodesBase n) (ffW n + 1) := by
    rw [shiftUpAG_copyG]
    have hnb : 0 + n = ffNb n := by unfold ffNb; omega
    have hnd : 2 * n + 11 + n = ffNodesBase n := by unfold ffNodesBase ffValid ffKb ffNb ffW; omega
    rw [hnb, hnd]
  have h2 : (compile (ffTotalWires n) (copyG (ffNb n) (ffNodesBase n) (ffW n + 1))).map
      (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      compile (n + (ffTotalWires n - n)) (copyG 0 (2 * n + 11) (n + 5)) := by
    rw [← h2eq] at ht2 ⊢
    exact compile_shiftUp_mapQGate_ffWireMap n _ (touch_of_shiftUp_local ht2)
  have h3eq : ([AG.x (ffOhBase n - n)]).map (shiftUpAG n) = [AG.x (ffOhBase n)] := by
    have hge : n ≤ ffOhBase n := by unfold ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    simp [shiftUpAG, Nat.sub_add_cancel hge]
  have h3 : (compile (ffTotalWires n) [AG.x (ffOhBase n)]).map
      (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      compile (n + (ffTotalWires n - n)) [AG.x (ffOhBase n - n)] := by
    rw [← h3eq] at ht3 ⊢
    exact compile_shiftUp_mapQGate_ffWireMap n _ (touch_of_shiftUp_local ht3)
  rw [h1, h2, h3]


/-! ## Section 4b: Stmt 20 Emitters for parsePropPairMappedG -/

private theorem runs_seq {k : Nat} {w : List OutSym} {s1 s2 : Stmt k}
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 b1 b2 : Nat} {o1 o2 : List OutSym}
    (h1 : Runs w s1 ρ0 p0 ρ1 p1 b1 o1) (h2 : Runs w s2 ρ1 p1 ρ2 p2 b2 o2) :
    Runs w (.seq s1 s2) ρ0 p0 ρ2 p2 (b1 + b2) (o1 ++ o2) := by
  obtain ⟨c1, hc1, e1⟩ := h1; obtain ⟨c2, hc2, e2⟩ := h2
  exact ⟨c1 + c2, Nat.add_le_add hc1 hc2, Exec.seq e1 e2⟩

private theorem runs_mono {k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ0 ρ1 : Regs k} {p0 p1 b1 b2 : Nat} {o : List OutSym}
    (hle : b1 ≤ b2) (h : Runs w s ρ0 p0 ρ1 p1 b1 o) :
    Runs w s ρ0 p0 ρ1 p1 b2 o := by
  obtain ⟨c, hc, e⟩ := h; exact ⟨c, Nat.le_trans hc hle, e⟩

private theorem runs_inc_b {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (pos : Nat) :
    Runs w (.inc r) ρ pos (setR ρ r (ρ r + 1)) pos 2 [] := ⟨1, by omega, Exec.inc r ρ pos⟩

private theorem runs_dec_b {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (pos : Nat) :
    Runs w (.dec r) ρ pos (setR ρ r (ρ r - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec r ρ pos⟩

private theorem runs_whileNZ_zero_b {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (body : Stmt k)
    (ρ : Regs k) (pos : Nat) (h0 : ρ r = 0) :
    Runs w (.whileNZ r body) ρ pos ρ pos 2 [] := ⟨2, Nat.le_refl _, Exec.whileZ h0⟩

private theorem runs_whileNZ_succ_b {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (body : Stmt k)
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 b1 b2 : Nat} {o1 o2 : List OutSym}
    (hne : ρ0 r ≠ 0)
    (hb : Runs w body ρ0 p0 ρ1 p1 b1 o1)
    (hrest : Runs w (.whileNZ r body) ρ1 p1 ρ2 p2 b2 o2) :
    Runs w (.whileNZ r body) ρ0 p0 ρ2 p2 (b1 + b2 + 4) (o1 ++ o2) := by
  obtain ⟨c1, hc1, he1⟩ := hb; obtain ⟨c2, hc2, he2⟩ := hrest
  exact ⟨c1 + c2 + 4, by omega, Exec.whileS hne he1 he2⟩

/-- Emit `oddCopyMappedG inOff s p` (forward) or its reverse, preserving all registers `0..20`.
    Args in `12=s, 14=inOff, 19=p`; scratch `0..11`. -/
def emitPropOdd20 (rev : Bool) : Stmt 20 :=
  .seq (.inc 14) (.seq (emitPpmEven20 rev) (.dec 14))

theorem emitPropOdd20_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (hSm : ρ 14 + 2 * ρ 12 + 1 ≤ m) (hDm : ρ 19 + ρ 12 ≤ m)
    (hDisj : ρ 19 + ρ 12 ≤ ρ 14 ∨ ρ 14 + 2 * ρ 12 + 1 ≤ ρ 19) :
    Runs w (emitPropOdd20 rev) ρ pos ρ pos (ρ 12 * (192 * m + 40) + 160 * m + 124)
      (encodeQuantumGates (compile m
        (if rev then (oddCopyMappedG (ρ 14) (ρ 12) (ρ 19)).reverse
         else oddCopyMappedG (ρ 14) (ρ 12) (ρ 19)))) := by
  have s1 := runs_inc_b (w := w) (14 : Fin 21) ρ pos
  set ρ1 := setR ρ 14 (ρ 14 + 1)
  have h1_z : ZeroLt20 ρ1 := fun i hi => by
    dsimp [ρ1]; rw [setR21_ne (by omega)]; exact hz i hi
  have h1_14 : ρ1 14 = ρ 14 + 1 := by dsimp [ρ1]; rw [setR_same]
  have h1_12 : ρ1 12 = ρ 12 := by dsimp [ρ1]; rw [setR21_ne (by decide)]
  have h1_19 : ρ1 19 = ρ 19 := by dsimp [ρ1]; rw [setR21_ne (by decide)]
  have s2 := emitPpmEven20_spec (m := m) (w := w) rev ρ1 pos h1_z
    (by rw [h1_14, h1_12]; omega)
    (by rw [h1_19, h1_12]; omega)
    (by rw [h1_14, h1_12, h1_19]; rcases hDisj with h | h <;> omega)
  have s3 := runs_dec_b (w := w) (14 : Fin 21) ρ1 pos
  have hEq : setR ρ1 14 (ρ1 14 - 1) = ρ := by
    funext i
    by_cases hi : i.val = 14
    · have : i = 14 := Fin.ext hi; subst this; rw [setR_same, h1_14]; omega
    · dsimp [ρ1]; rw [setR21_ne (Ne.symm hi), setR21_ne (Ne.symm hi)]
  rw [hEq] at s3
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [List.nil_append, List.append_nil, h1_12, h1_14, h1_19,
    ← oddCopyMappedG_eq_evenCopyMappedG] at hseq
  exact runs_mono (by omega) hseq

/-- Helper for forward emission of `xRangeG`. -/
def xRangeFrom (p : Nat) : Nat → List AG
  | 0 => []
  | j + 1 => [.x p] ++ xRangeFrom (p + 1) j

private theorem xRangeFrom_snoc : ∀ (j p : Nat),
    xRangeFrom p (j + 1) = xRangeFrom p j ++ [.x (p + j)]
  | 0, p => by simp [xRangeFrom]
  | j + 1, p => by
    unfold xRangeFrom
    rw [xRangeFrom_snoc j (p + 1)]
    have h : p + 1 + j = p + (j + 1) := by omega
    rw [h, List.append_assoc]

private theorem xRangeFrom_eq : ∀ (j p : Nat), xRangeFrom p j = xRangeG p j
  | 0, _ => rfl
  | j + 1, p => by rw [xRangeFrom_snoc, xRangeFrom_eq j p]; rfl

private def emitXRangeFwdLoop20 : Stmt 20 :=
  .whileNZ 0 (.seq (emitQX 1 8 9 10 11) (.seq (.inc 1) (.dec 0)))

private theorem emitXRangeFwdLoop20_spec {m : Nat} {w : List OutSym} :
    ∀ (k : Nat) (ρ : Regs 20) (pos : Nat),
      ρ 0 = k → ρ 1 + k ≤ m →
      ρ 8 = 0 → ρ 9 = 0 → ρ 10 = 0 → ρ 11 = 0 →
      Runs w emitXRangeFwdLoop20 ρ pos (setR (setR ρ 0 0) 1 (ρ 1 + k)) pos
        (k * (96 * m + 18) + 2)
        (encodeQuantumGates (compile m (xRangeFrom (ρ 1) k)))
  | 0, ρ, pos, h0, _, _, _, _, _ => by
    have hEq : setR (setR ρ 0 0) 1 (ρ 1 + 0) = ρ := by
      funext i
      by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same]; omega
      · rw [setR21_ne (Ne.symm hi1)]
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same, h0]
        · rw [setR21_ne (Ne.symm hi0)]
    rw [hEq]
    exact runs_mono (by omega) (runs_whileNZ_zero_b 0 _ ρ pos h0)
  | k + 1, ρ, pos, h0, hlt, h8, h9, h10, h11 => by
    have sX := emitQX_ag (m := m) (w := w) 1 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ pos h8 h9 h10 h11 (by omega)
    have sI := runs_inc_b (w := w) (1 : Fin 21) ρ pos
    set ρ1 := setR ρ 1 (ρ 1 + 1)
    have sD := runs_dec_b (w := w) (0 : Fin 21) ρ1 pos
    set ρ2 := setR ρ1 0 (ρ1 0 - 1)
    have h2_0 : ρ2 0 = k := by dsimp [ρ2, ρ1]; rw [setR_same, setR21_ne (by decide), h0]; omega
    have h2_1 : ρ2 1 = ρ 1 + 1 := by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR_same]
    have h2_8 : ρ2 8 = 0 := by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), h8]
    have h2_9 : ρ2 9 = 0 := by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), h9]
    have h2_10 : ρ2 10 = 0 := by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), h10]
    have h2_11 : ρ2 11 = 0 := by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), h11]
    have hBody := runs_seq sX (runs_seq sI sD)
    simp only [List.append_nil] at hBody
    have hRest := emitXRangeFwdLoop20_spec (m := m) (w := w) k ρ2 pos h2_0 (by rw [h2_1]; omega) h2_8 h2_9 h2_10 h2_11
    have hEndEq : setR (setR ρ2 0 0) 1 (ρ2 1 + k) = setR (setR ρ 0 0) 1 (ρ 1 + (k + 1)) := by
      funext i
      by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, setR_same, h2_1]; omega
      · by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; simp [setR]
        · simp [ρ2, ρ1, setR, Fin.ext_iff, hi1, hi0]
    rw [hEndEq, h2_1] at hRest
    have hAll := runs_whileNZ_succ_b 0 _ (by omega) hBody hRest
    rw [← enc_app] at hAll
    refine runs_mono ?_ hAll
    have : ρ 1 ≤ m := by omega
    have hmul : (k + 1) * (96 * m + 18) = k * (96 * m + 18) + (96 * m + 18) := Nat.succ_mul _ _
    omega

private def emitXRangeRevLoop20 : Stmt 20 :=
  .whileNZ 0 (.seq (.dec 1) (.seq (emitQX 1 8 9 10 11) (.dec 0)))

private theorem emitXRangeRevLoop20_spec {m : Nat} {w : List OutSym} (p : Nat) :
    ∀ (k : Nat) (ρ : Regs 20) (pos : Nat),
      ρ 0 = k → ρ 1 = p + k → p + k ≤ m →
      ρ 8 = 0 → ρ 9 = 0 → ρ 10 = 0 → ρ 11 = 0 →
      Runs w emitXRangeRevLoop20 ρ pos (setR (setR ρ 0 0) 1 p) pos
        (k * (96 * m + 18) + 2)
        (encodeQuantumGates (compile m (xRangeG p k).reverse))
  | 0, ρ, pos, h0, h1, _, _, _, _, _ => by
    have hEq : setR (setR ρ 0 0) 1 p = ρ := by
      funext i
      by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, h1]; omega
      · rw [setR21_ne (Ne.symm hi1)]
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same, h0]
        · rw [setR21_ne (Ne.symm hi0)]
    rw [hEq]
    exact runs_mono (by omega) (runs_whileNZ_zero_b 0 _ ρ pos h0)
  | k + 1, ρ, pos, h0, h1, hlt, h8, h9, h10, h11 => by
    have sD1 := runs_dec_b (w := w) (1 : Fin 21) ρ pos
    set ρ1 := setR ρ 1 (ρ 1 - 1)
    have h1_1 : ρ1 1 = p + k := by dsimp [ρ1]; rw [setR_same, h1]; omega
    have h1_8 : ρ1 8 = 0 := by dsimp [ρ1]; rw [setR21_ne (by decide), h8]
    have h1_9 : ρ1 9 = 0 := by dsimp [ρ1]; rw [setR21_ne (by decide), h9]
    have h1_10 : ρ1 10 = 0 := by dsimp [ρ1]; rw [setR21_ne (by decide), h10]
    have h1_11 : ρ1 11 = 0 := by dsimp [ρ1]; rw [setR21_ne (by decide), h11]
    have sX := emitQX_ag (m := m) (w := w) 1 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ1 pos h1_8 h1_9 h1_10 h1_11 (by rw [h1_1]; omega)
    have sD0 := runs_dec_b (w := w) (0 : Fin 21) ρ1 pos
    set ρ2 := setR ρ1 0 (ρ1 0 - 1)
    have h2_0 : ρ2 0 = k := by dsimp [ρ2, ρ1]; rw [setR_same, setR21_ne (by decide), h0]; omega
    have h2_1 : ρ2 1 = p + k := by dsimp [ρ2]; rw [setR21_ne (by decide), h1_1]
    have h2_8 : ρ2 8 = 0 := by dsimp [ρ2]; rw [setR21_ne (by decide), h1_8]
    have h2_9 : ρ2 9 = 0 := by dsimp [ρ2]; rw [setR21_ne (by decide), h1_9]
    have h2_10 : ρ2 10 = 0 := by dsimp [ρ2]; rw [setR21_ne (by decide), h1_10]
    have h2_11 : ρ2 11 = 0 := by dsimp [ρ2]; rw [setR21_ne (by decide), h1_11]
    have hBody := runs_seq sD1 (runs_seq sX sD0)
    simp only [List.nil_append, List.append_nil, h1_1] at hBody
    have hRest := emitXRangeRevLoop20_spec (m := m) (w := w) p k ρ2 pos h2_0 h2_1 (by omega) h2_8 h2_9 h2_10 h2_11
    have hEndEq : setR (setR ρ2 0 0) 1 p = setR (setR ρ 0 0) 1 p := by
      funext i
      by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this; simp [setR]
      · by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; simp [setR]
        · simp [ρ2, ρ1, setR, Fin.ext_iff, hi1, hi0]
    rw [hEndEq] at hRest
    have hAll := runs_whileNZ_succ_b 0 _ (by omega) hBody hRest
    rw [← enc_app] at hAll
    have hOut : [AG.x (p + k)] ++ (xRangeG p k).reverse = (xRangeG p (k + 1)).reverse := by
      change _ = (xRangeG p k ++ [AG.x (p + k)]).reverse
      rw [List.reverse_append, List.reverse_singleton]
    rw [hOut] at hAll
    refine runs_mono ?_ hAll
    have hmul : (k + 1) * (96 * m + 18) = k * (96 * m + 18) + (96 * m + 18) := Nat.succ_mul _ _
    omega

/-- Emit `xRangeG p s` (forward) or its reverse, preserving all registers `0..20`.
    Args in `12=s, 19=p`; scratch `0..11`. -/
def emitPropXRange20 (rev : Bool) : Stmt 20 :=
  if rev then
    .seq (addCopies 12 0 7 1)
    (.seq (addCopies 19 1 7 1)
    (.seq (addCopies 12 1 7 1)
    (.seq emitXRangeRevLoop20
          (zeroReg 1))))
  else
    .seq (addCopies 12 0 7 1)
    (.seq (addCopies 19 1 7 1)
    (.seq emitXRangeFwdLoop20
          (zeroReg 1)))

theorem emitPropXRange20_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ) (hDm : ρ 19 + ρ 12 ≤ m) :
    Runs w (emitPropXRange20 rev) ρ pos ρ pos (ρ 12 * (96 * m + 40) + 40 * m + 40)
      (encodeQuantumGates (compile m
        (if rev then (xRangeG (ρ 19) (ρ 12)).reverse
         else xRangeG (ρ 19) (ρ 12)))) := by
  have h12m : ρ 12 ≤ m := by omega
  have h19m : ρ 19 ≤ m := by omega
  cases rev with
  | false =>
    dsimp only [emitPropXRange20, Bool.false_eq_true, ↓reduceIte]
    have s1 := addCopies_spec (w := w) (k := 20) 12 0 7 (by decide) (by decide) (by decide) 1 ρ pos (hz 7 (by decide))
    rw [hz 0 (by decide), Nat.zero_add, Nat.one_mul] at s1
    set ρ1 := setR ρ 0 (ρ 12)
    have s2 := addCopies_spec (w := w) (k := 20) 19 1 7 (by decide) (by decide) (by decide) 1 ρ1 pos
      (by dsimp [ρ1]; rw [setR21_ne (by decide), hz 7 (by decide)])
    rw [show ρ1 19 = ρ 19 by dsimp [ρ1]; rw [setR21_ne (by decide)],
        show ρ1 1 = 0 by dsimp [ρ1]; rw [setR21_ne (by decide), hz 1 (by decide)],
        Nat.zero_add, Nat.one_mul] at s2
    set ρ2 := setR ρ1 1 (ρ 19)
    have s3 := emitXRangeFwdLoop20_spec (m := m) (w := w) (ρ 12) ρ2 pos
      (by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR_same])
      (by dsimp [ρ2]; rw [setR_same]; omega)
      (by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), hz 8 (by decide)])
      (by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), hz 9 (by decide)])
      (by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), hz 10 (by decide)])
      (by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), hz 11 (by decide)])
    rw [show ρ2 1 = ρ 19 by dsimp [ρ2]; rw [setR_same], xRangeFrom_eq] at s3
    set ρ3 := setR (setR ρ2 0 0) 1 (ρ 19 + ρ 12)
    have s4 := zeroReg_spec (w := w) (k := 20) 1 (ρ 19 + ρ 12) ρ3 pos (by dsimp [ρ3]; rw [setR_same])
    have hEq : setR ρ3 1 0 = ρ := by
      funext i
      by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, hz 1 (by decide)]
      · dsimp [ρ3, ρ2, ρ1]; rw [setR21_ne (Ne.symm hi1), setR21_ne (Ne.symm hi1)]
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same, hz 0 (by decide)]
        · rw [setR21_ne (Ne.symm hi0), setR21_ne (Ne.symm hi1), setR21_ne (Ne.symm hi0)]
    rw [hEq] at s4
    have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
    simp only [List.nil_append, List.append_nil] at hseq
    refine runs_mono ?_ hseq
    have h1 : ρ 12 * (96 * m + 18) ≤ ρ 12 * (96 * m + 40) := Nat.mul_le_mul_left _ (by omega)
    omega
  | true =>
    dsimp only [emitPropXRange20, ↓reduceIte]
    have s1 := addCopies_spec (w := w) (k := 20) 12 0 7 (by decide) (by decide) (by decide) 1 ρ pos (hz 7 (by decide))
    rw [hz 0 (by decide), Nat.zero_add, Nat.one_mul] at s1
    set ρ1 := setR ρ 0 (ρ 12)
    have s2 := addCopies_spec (w := w) (k := 20) 19 1 7 (by decide) (by decide) (by decide) 1 ρ1 pos
      (by dsimp [ρ1]; rw [setR21_ne (by decide), hz 7 (by decide)])
    rw [show ρ1 19 = ρ 19 by dsimp [ρ1]; rw [setR21_ne (by decide)],
        show ρ1 1 = 0 by dsimp [ρ1]; rw [setR21_ne (by decide), hz 1 (by decide)],
        Nat.zero_add, Nat.one_mul] at s2
    set ρ2 := setR ρ1 1 (ρ 19)
    have s3 := addCopies_spec (w := w) (k := 20) 12 1 7 (by decide) (by decide) (by decide) 1 ρ2 pos
      (by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), hz 7 (by decide)])
    rw [show ρ2 12 = ρ 12 by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide)],
        show ρ2 1 = ρ 19 by dsimp [ρ2]; rw [setR_same], Nat.one_mul] at s3
    set ρ3 := setR ρ2 1 (ρ 19 + ρ 12)
    have s4 := emitXRangeRevLoop20_spec (m := m) (w := w) (ρ 19) (ρ 12) ρ3 pos
      (by dsimp [ρ3, ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), setR_same])
      (by dsimp [ρ3]; rw [setR_same]) hDm
      (by dsimp [ρ3, ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), hz 8 (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), hz 9 (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), hz 10 (by decide)])
      (by dsimp [ρ3, ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), hz 11 (by decide)])
    set ρ4 := setR (setR ρ3 0 0) 1 (ρ 19)
    have s5 := zeroReg_spec (w := w) (k := 20) 1 (ρ 19) ρ4 pos (by dsimp [ρ4]; rw [setR_same])
    have hEq : setR ρ4 1 0 = ρ := by
      funext i
      by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, hz 1 (by decide)]
      · dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR21_ne (Ne.symm hi1), setR21_ne (Ne.symm hi1)]
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same, hz 0 (by decide)]
        · rw [setR21_ne (Ne.symm hi0), setR21_ne (Ne.symm hi1), setR21_ne (Ne.symm hi1), setR21_ne (Ne.symm hi0)]
    rw [hEq] at s5
    have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
    simp only [List.nil_append, List.append_nil] at hseq
    refine runs_mono ?_ hseq
    have h1 : ρ 12 * (96 * m + 18) ≤ ρ 12 * (96 * m + 40) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- Emit the fixed 5-gate tail `propStepTailMapped inOff s p` (forward) or its reverse.
    Args in `12=s, 14=inOff, 19=p`; scratch `0..11`. -/
def emitPropTail20 (rev : Bool) : Stmt 20 :=
  if rev then
    .seq (addCopies 14 0 7 1)
    (.seq (addCopies 12 0 7 2)
    (.seq (.inc 0)
    (.seq (addCopies 19 1 7 1)
    (.seq (addCopies 12 1 7 1)
    (.seq (.inc 1)
    (.seq (.inc 1)
    (.seq (.inc 1)
    (.seq (emitQX 1 8 9 10 11)
    (.seq (.dec 1)
    (.seq (emitQX 1 8 9 10 11)
    (.seq (.dec 1)
    (.seq (emitQCNOT 0 1 8 9 10 11)
    (.seq (.dec 0)
    (.seq (.dec 1)
    (.seq (emitQX 1 8 9 10 11)
    (.seq (emitQCNOT 0 1 8 9 10 11)
    (.seq (zeroReg 0) (zeroReg 1))))))))))))))))))
  else
    .seq (addCopies 14 0 7 1)
    (.seq (addCopies 12 0 7 2)
    (.seq (addCopies 19 1 7 1)
    (.seq (addCopies 12 1 7 1)
    (.seq (emitQCNOT 0 1 8 9 10 11)
    (.seq (emitQX 1 8 9 10 11)
    (.seq (.inc 0)
    (.seq (.inc 1)
    (.seq (emitQCNOT 0 1 8 9 10 11)
    (.seq (.inc 1)
    (.seq (emitQX 1 8 9 10 11)
    (.seq (.inc 1)
    (.seq (emitQX 1 8 9 10 11)
    (.seq (zeroReg 0) (zeroReg 1))))))))))))))

private theorem emitPropTailFwd20_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (hInm : ρ 14 + (2 * ρ 12 + 2) ≤ m) (hPm : ρ 19 + ρ 12 + 4 ≤ m)
    (hDisj : ρ 19 + ρ 12 + 4 ≤ ρ 14 ∨ ρ 14 + (2 * ρ 12 + 2) ≤ ρ 19) :
    Runs w (emitPropTail20 false) ρ pos ρ pos (800 * m + 300)
      (encodeQuantumGates (compile m (propStepTailMapped (ρ 14) (ρ 12) (ρ 19)))) := by
  have h12m : ρ 12 ≤ m := by omega
  have h14m : ρ 14 ≤ m := by omega
  have h19m : ρ 19 ≤ m := by omega
  have hne0 : ρ 14 + 2 * ρ 12 ≠ ρ 19 + ρ 12 := by rcases hDisj with h | h <;> omega
  have hne1 : ρ 14 + (2 * ρ 12 + 1) ≠ ρ 19 + ρ 12 + 1 := by rcases hDisj with h | h <;> omega
  dsimp only [emitPropTail20, Bool.false_eq_true, ↓reduceIte]
  have s1 := addCopies_spec (w := w) (k := 20) 14 0 7 (by decide) (by decide) (by decide) 1 ρ pos (hz 7 (by decide))
  rw [hz 0 (by decide), Nat.zero_add, Nat.one_mul] at s1
  set ρ1 := setR ρ 0 (ρ 14)
  have s2 := addCopies_spec (w := w) (k := 20) 12 0 7 (by decide) (by decide) (by decide) 2 ρ1 pos
    (by dsimp [ρ1]; rw [setR21_ne (by decide), hz 7 (by decide)])
  rw [show ρ1 12 = ρ 12 by dsimp [ρ1]; rw [setR21_ne (by decide)],
      show ρ1 0 = ρ 14 by dsimp [ρ1]; rw [setR_same]] at s2
  set ρ2 := setR ρ1 0 (ρ 14 + 2 * ρ 12)
  have s3 := addCopies_spec (w := w) (k := 20) 19 1 7 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), hz 7 (by decide)])
  rw [show ρ2 19 = ρ 19 by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide)],
      show ρ2 1 = 0 by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), hz 1 (by decide)],
      Nat.zero_add, Nat.one_mul] at s3
  set ρ3 := setR ρ2 1 (ρ 19)
  have s4 := addCopies_spec (w := w) (k := 20) 12 1 7 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), hz 7 (by decide)])
  rw [show ρ3 12 = ρ 12 by dsimp [ρ3, ρ2, ρ1]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide)],
      show ρ3 1 = ρ 19 by dsimp [ρ3]; rw [setR_same], Nat.one_mul] at s4
  set ρ4 := setR ρ3 1 (ρ 19 + ρ 12)
  have h4_0 : ρ4 0 = ρ 14 + 2 * ρ 12 := by dsimp [ρ4, ρ3, ρ2]; rw [setR21_ne (by decide), setR21_ne (by decide), setR_same]
  have h4_1 : ρ4 1 = ρ 19 + ρ 12 := by dsimp [ρ4]; rw [setR_same]
  have h4_z : ∀ j : Fin 21, 8 ≤ j.val → j.val ≤ 11 → ρ4 j = 0 := fun j hj1 hj2 => by
    dsimp [ρ4, ρ3, ρ2, ρ1]
    rw [setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega)]
    exact hz j (by omega)
  have g1 := emitQCNOT_ag (m := m) (w := w) 0 1 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ4 pos (h4_z 8 (by decide) (by decide)) (h4_z 9 (by decide) (by decide))
    (h4_z 10 (by decide) (by decide)) (h4_z 11 (by decide) (by decide))
    (by rw [h4_0]; omega) (by rw [h4_1]; omega) (by rw [h4_0, h4_1]; exact hne0)
  have g2 := emitQX_ag (m := m) (w := w) 1 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ4 pos (h4_z 8 (by decide) (by decide)) (h4_z 9 (by decide) (by decide))
    (h4_z 10 (by decide) (by decide)) (h4_z 11 (by decide) (by decide))
    (by rw [h4_1]; omega)
  have i1 := runs_inc_b (w := w) (0 : Fin 21) ρ4 pos
  set ρ5 := setR ρ4 0 (ρ4 0 + 1)
  have i2 := runs_inc_b (w := w) (1 : Fin 21) ρ5 pos
  set ρ6 := setR ρ5 1 (ρ5 1 + 1)
  have h6_0 : ρ6 0 = ρ 14 + (2 * ρ 12 + 1) := by dsimp [ρ6, ρ5]; rw [setR21_ne (by decide), setR_same, h4_0]; omega
  have h6_1 : ρ6 1 = ρ 19 + ρ 12 + 1 := by dsimp [ρ6, ρ5]; rw [setR_same, setR21_ne (by decide), h4_1]
  have h6_z : ∀ j : Fin 21, 8 ≤ j.val → j.val ≤ 11 → ρ6 j = 0 := fun j hj1 hj2 => by
    dsimp [ρ6, ρ5]; rw [setR21_ne (by omega), setR21_ne (by omega)]; exact h4_z j hj1 hj2
  have g3 := emitQCNOT_ag (m := m) (w := w) 0 1 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ6 pos (h6_z 8 (by decide) (by decide)) (h6_z 9 (by decide) (by decide))
    (h6_z 10 (by decide) (by decide)) (h6_z 11 (by decide) (by decide))
    (by rw [h6_0]; omega) (by rw [h6_1]; omega) (by rw [h6_0, h6_1]; exact hne1)
  have i3 := runs_inc_b (w := w) (1 : Fin 21) ρ6 pos
  set ρ7 := setR ρ6 1 (ρ6 1 + 1)
  have h7_1 : ρ7 1 = ρ 19 + ρ 12 + 2 := by dsimp [ρ7]; rw [setR_same, h6_1]
  have h7_z : ∀ j : Fin 21, 8 ≤ j.val → j.val ≤ 11 → ρ7 j = 0 := fun j hj1 hj2 => by
    dsimp [ρ7]; rw [setR21_ne (by omega)]; exact h6_z j hj1 hj2
  have g4 := emitQX_ag (m := m) (w := w) 1 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ7 pos (h7_z 8 (by decide) (by decide)) (h7_z 9 (by decide) (by decide))
    (h7_z 10 (by decide) (by decide)) (h7_z 11 (by decide) (by decide))
    (by rw [h7_1]; omega)
  have i4 := runs_inc_b (w := w) (1 : Fin 21) ρ7 pos
  set ρ8 := setR ρ7 1 (ρ7 1 + 1)
  have h8_1 : ρ8 1 = ρ 19 + ρ 12 + 3 := by dsimp [ρ8]; rw [setR_same, h7_1]
  have h8_0 : ρ8 0 = ρ 14 + (2 * ρ 12 + 1) := by dsimp [ρ8, ρ7]; rw [setR21_ne (by decide), setR21_ne (by decide), h6_0]
  have h8_z : ∀ j : Fin 21, 8 ≤ j.val → j.val ≤ 11 → ρ8 j = 0 := fun j hj1 hj2 => by
    dsimp [ρ8]; rw [setR21_ne (by omega)]; exact h7_z j hj1 hj2
  have g5 := emitQX_ag (m := m) (w := w) 1 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ8 pos (h8_z 8 (by decide) (by decide)) (h8_z 9 (by decide) (by decide))
    (h8_z 10 (by decide) (by decide)) (h8_z 11 (by decide) (by decide))
    (by rw [h8_1]; omega)
  have z0 := zeroReg_spec (w := w) (k := 20) 0 (ρ 14 + (2 * ρ 12 + 1)) ρ8 pos h8_0
  set ρ9 := setR ρ8 0 0
  have z1 := zeroReg_spec (w := w) (k := 20) 1 (ρ 19 + ρ 12 + 3) ρ9 pos
    (by dsimp [ρ9]; rw [setR21_ne (by decide), h8_1])
  have hEq : setR ρ9 1 0 = ρ := by
    funext i
    by_cases hi1 : i.val = 1
    · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, hz 1 (by decide)]
    · rw [setR21_ne (Ne.symm hi1)]; dsimp [ρ9]
      by_cases hi0 : i.val = 0
      · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same, hz 0 (by decide)]
      · dsimp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
        rw [setR21_ne (Ne.symm hi0), setR21_ne (Ne.symm hi1), setR21_ne (Ne.symm hi1), setR21_ne (Ne.symm hi1), setR21_ne (Ne.symm hi0),
            setR21_ne (Ne.symm hi1), setR21_ne (Ne.symm hi1), setR21_ne (Ne.symm hi0), setR21_ne (Ne.symm hi0)]
  rw [hEq] at z1
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq g1
    (runs_seq g2 (runs_seq i1 (runs_seq i2 (runs_seq g3 (runs_seq i3
    (runs_seq g4 (runs_seq i4 (runs_seq g5 (runs_seq z0 z1)))))))))))))
  simp only [List.nil_append, List.append_nil, h4_0, h4_1, h6_0, h6_1, h7_1, h8_1] at hseq
  simp only [← enc_app, List.cons_append, List.nil_append] at hseq
  exact runs_mono (by omega) hseq

private theorem emitPropTailRev20_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (hInm : ρ 14 + (2 * ρ 12 + 2) ≤ m) (hPm : ρ 19 + ρ 12 + 4 ≤ m)
    (hDisj : ρ 19 + ρ 12 + 4 ≤ ρ 14 ∨ ρ 14 + (2 * ρ 12 + 2) ≤ ρ 19) :
    Runs w (emitPropTail20 true) ρ pos ρ pos (800 * m + 300)
      (encodeQuantumGates (compile m (propStepTailMapped (ρ 14) (ρ 12) (ρ 19)).reverse)) := by
  have h12m : ρ 12 ≤ m := by omega
  have h14m : ρ 14 ≤ m := by omega
  have h19m : ρ 19 ≤ m := by omega
  have hne0 : ρ 14 + 2 * ρ 12 ≠ ρ 19 + ρ 12 := by rcases hDisj with h | h <;> omega
  have hne1 : ρ 14 + (2 * ρ 12 + 1) ≠ ρ 19 + ρ 12 + 1 := by rcases hDisj with h | h <;> omega
  simp only [emitPropTail20, ↓reduceIte]
  have s1 := addCopies_spec (w := w) (k := 20) 14 0 7 (by decide) (by decide) (by decide) 1 ρ pos (hz 7 (by decide))
  rw [hz 0 (by decide), Nat.zero_add, Nat.one_mul] at s1
  obtain ⟨ρ1, hρ1⟩ : ∃ x : Regs 20, x = setR ρ 0 (ρ 14) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) (k := 20) 12 0 7 (by decide) (by decide) (by decide) 2 ρ1 pos
    (by rw [hρ1, setR21_ne (by decide), hz 7 (by decide)])
  rw [show ρ1 12 = ρ 12 by rw [hρ1, setR21_ne (by decide)],
      show ρ1 0 = ρ 14 by rw [hρ1, setR_same]] at s2
  obtain ⟨ρ2, hρ2⟩ : ∃ x : Regs 20, x = setR ρ1 0 (ρ 14 + 2 * ρ 12) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := runs_inc_b (w := w) (0 : Fin 21) ρ2 pos
  obtain ⟨ρ3, hρ3⟩ : ∃ x : Regs 20, x = setR ρ2 0 (ρ2 0 + 1) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_0 : ρ3 0 = ρ 14 + (2 * ρ 12 + 1) := by rw [hρ3, setR_same, hρ2, setR_same]; omega
  have h3_ne0 : ∀ i : Fin 21, i.val ≠ 0 → ρ3 i = ρ i := fun i hi => by
    rw [hρ3, setR21_ne (Ne.symm hi), hρ2, setR21_ne (Ne.symm hi), hρ1, setR21_ne (Ne.symm hi)]
  have s4 := addCopies_spec (w := w) (k := 20) 19 1 7 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by rw [h3_ne0 7 (by decide), hz 7 (by decide)])
  rw [h3_ne0 19 (by decide), h3_ne0 1 (by decide), hz 1 (by decide), Nat.zero_add, Nat.one_mul] at s4
  obtain ⟨ρ4, hρ4⟩ : ∃ x : Regs 20, x = setR ρ3 1 (ρ 19) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) (k := 20) 12 1 7 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR21_ne (by decide), h3_ne0 7 (by decide), hz 7 (by decide)])
  rw [show ρ4 12 = ρ 12 by rw [hρ4, setR21_ne (by decide), h3_ne0 12 (by decide)],
      show ρ4 1 = ρ 19 by rw [hρ4, setR_same], Nat.one_mul] at s5
  obtain ⟨ρ5, hρ5⟩ : ∃ x : Regs 20, x = setR ρ4 1 (ρ 19 + ρ 12) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := runs_inc_b (w := w) (1 : Fin 21) ρ5 pos
  obtain ⟨ρ6, hρ6⟩ : ∃ x : Regs 20, x = setR ρ5 1 (ρ5 1 + 1) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := runs_inc_b (w := w) (1 : Fin 21) ρ6 pos
  obtain ⟨ρ7, hρ7⟩ : ∃ x : Regs 20, x = setR ρ6 1 (ρ6 1 + 1) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := runs_inc_b (w := w) (1 : Fin 21) ρ7 pos
  obtain ⟨ρ8, hρ8⟩ : ∃ x : Regs 20, x = setR ρ7 1 (ρ7 1 + 1) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h8_ne1 : ∀ i : Fin 21, i.val ≠ 1 → ρ8 i = ρ3 i := fun i hi => by
    rw [hρ8, setR21_ne (Ne.symm hi), hρ7, setR21_ne (Ne.symm hi), hρ6, setR21_ne (Ne.symm hi),
        hρ5, setR21_ne (Ne.symm hi), hρ4, setR21_ne (Ne.symm hi)]
  have h8_0 : ρ8 0 = ρ 14 + (2 * ρ 12 + 1) := by rw [h8_ne1 0 (by decide), h3_0]
  have h8_1 : ρ8 1 = ρ 19 + ρ 12 + 3 := by rw [hρ8, setR_same, hρ7, setR_same, hρ6, setR_same, hρ5, setR_same]
  have h8_z : ∀ j : Fin 21, 8 ≤ j.val → j.val ≤ 11 → ρ8 j = 0 := fun j hj1 hj2 => by
    rw [h8_ne1 j (by omega), h3_ne0 j (by omega)]; exact hz j (by omega)
  have g1 := emitQX_ag (m := m) (w := w) 1 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ8 pos (h8_z 8 (by decide) (by decide)) (h8_z 9 (by decide) (by decide))
    (h8_z 10 (by decide) (by decide)) (h8_z 11 (by decide) (by decide))
    (by rw [h8_1]; omega)
  have d1 := runs_dec_b (w := w) (1 : Fin 21) ρ8 pos
  obtain ⟨ρ9, hρ9⟩ : ∃ x : Regs 20, x = setR ρ8 1 (ρ8 1 - 1) := ⟨_, rfl⟩; rw [← hρ9] at d1
  have h9_1 : ρ9 1 = ρ 19 + ρ 12 + 2 := by rw [hρ9, setR_same, h8_1]; omega
  have h9_z : ∀ j : Fin 21, 8 ≤ j.val → j.val ≤ 11 → ρ9 j = 0 := fun j hj1 hj2 => by
    rw [hρ9, setR21_ne (by omega)]; exact h8_z j hj1 hj2
  have g2 := emitQX_ag (m := m) (w := w) 1 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ9 pos (h9_z 8 (by decide) (by decide)) (h9_z 9 (by decide) (by decide))
    (h9_z 10 (by decide) (by decide)) (h9_z 11 (by decide) (by decide))
    (by rw [h9_1]; omega)
  have d2 := runs_dec_b (w := w) (1 : Fin 21) ρ9 pos
  obtain ⟨ρ10, hρ10⟩ : ∃ x : Regs 20, x = setR ρ9 1 (ρ9 1 - 1) := ⟨_, rfl⟩; rw [← hρ10] at d2
  have h10_0 : ρ10 0 = ρ 14 + (2 * ρ 12 + 1) := by rw [hρ10, setR21_ne (by decide), hρ9, setR21_ne (by decide), h8_0]
  have h10_1 : ρ10 1 = ρ 19 + ρ 12 + 1 := by rw [hρ10, setR_same, h9_1]; omega
  have h10_z : ∀ j : Fin 21, 8 ≤ j.val → j.val ≤ 11 → ρ10 j = 0 := fun j hj1 hj2 => by
    rw [hρ10, setR21_ne (by omega)]; exact h9_z j hj1 hj2
  have g3 := emitQCNOT_ag (m := m) (w := w) 0 1 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ10 pos (h10_z 8 (by decide) (by decide)) (h10_z 9 (by decide) (by decide))
    (h10_z 10 (by decide) (by decide)) (h10_z 11 (by decide) (by decide))
    (by rw [h10_0]; omega) (by rw [h10_1]; omega) (by rw [h10_0, h10_1]; exact hne1)
  have d3 := runs_dec_b (w := w) (0 : Fin 21) ρ10 pos
  obtain ⟨ρ11, hρ11⟩ : ∃ x : Regs 20, x = setR ρ10 0 (ρ10 0 - 1) := ⟨_, rfl⟩; rw [← hρ11] at d3
  have d4 := runs_dec_b (w := w) (1 : Fin 21) ρ11 pos
  obtain ⟨ρ12, hρ12⟩ : ∃ x : Regs 20, x = setR ρ11 1 (ρ11 1 - 1) := ⟨_, rfl⟩; rw [← hρ12] at d4
  have h12_0 : ρ12 0 = ρ 14 + 2 * ρ 12 := by rw [hρ12, setR21_ne (by decide), hρ11, setR_same, h10_0]; omega
  have h12_1 : ρ12 1 = ρ 19 + ρ 12 := by rw [hρ12, setR_same, hρ11, setR21_ne (by decide), h10_1]; omega
  have h12_z : ∀ j : Fin 21, 8 ≤ j.val → j.val ≤ 11 → ρ12 j = 0 := fun j hj1 hj2 => by
    rw [hρ12, setR21_ne (by omega), hρ11, setR21_ne (by omega)]; exact h10_z j hj1 hj2
  have g4 := emitQX_ag (m := m) (w := w) 1 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ12 pos (h12_z 8 (by decide) (by decide)) (h12_z 9 (by decide) (by decide))
    (h12_z 10 (by decide) (by decide)) (h12_z 11 (by decide) (by decide))
    (by rw [h12_1]; omega)
  have g5 := emitQCNOT_ag (m := m) (w := w) 0 1 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ12 pos (h12_z 8 (by decide) (by decide)) (h12_z 9 (by decide) (by decide))
    (h12_z 10 (by decide) (by decide)) (h12_z 11 (by decide) (by decide))
    (by rw [h12_0]; omega) (by rw [h12_1]; omega) (by rw [h12_0, h12_1]; exact hne0)
  have z0 := zeroReg_spec (w := w) (k := 20) 0 (ρ 14 + 2 * ρ 12) ρ12 pos h12_0
  obtain ⟨ρ13, hρ13⟩ : ∃ x : Regs 20, x = setR ρ12 0 0 := ⟨_, rfl⟩; rw [← hρ13] at z0
  have z1 := zeroReg_spec (w := w) (k := 20) 1 (ρ 19 + ρ 12) ρ13 pos
    (by rw [hρ13, setR21_ne (by decide), h12_1])
  have hEq : setR ρ13 1 0 = ρ := by
    funext i
    by_cases hi1 : i.val = 1
    · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, hz 1 (by decide)]
    · by_cases hi0 : i.val = 0
      · have : i = 0 := Fin.ext hi0; subst this; rw [setR21_ne (by decide), hρ13, setR_same, hz 0 (by decide)]
      · rw [setR21_ne (Ne.symm hi1), hρ13, setR21_ne (Ne.symm hi0), hρ12, setR21_ne (Ne.symm hi1),
            hρ11, setR21_ne (Ne.symm hi0), hρ10, setR21_ne (Ne.symm hi1), hρ9, setR21_ne (Ne.symm hi1),
            h8_ne1 i hi1, h3_ne0 i hi0]
  rw [hEq] at z1
  have hTail := runs_seq g1 (runs_seq d1 (runs_seq g2 (runs_seq d2 (runs_seq g3
    (runs_seq d3 (runs_seq d4 (runs_seq g4 (runs_seq g5 (runs_seq z0 z1)))))))))
  simp only [List.nil_append, List.append_nil, h8_1, h9_1, h10_0, h10_1, h12_0, h12_1] at hTail
  simp only [← enc_app, List.cons_append, List.nil_append] at hTail
  have hRev : [AG.x (ρ 19 + ρ 12 + 3), AG.x (ρ 19 + ρ 12 + 2),
      AG.cx (ρ 14 + (2 * ρ 12 + 1)) (ρ 19 + ρ 12 + 1),
      AG.x (ρ 19 + ρ 12), AG.cx (ρ 14 + 2 * ρ 12) (ρ 19 + ρ 12)] =
      (propStepTailMapped (ρ 14) (ρ 12) (ρ 19)).reverse := by simp [propStepTailMapped]
  rw [hRev] at hTail
  have hTail' : Runs w _ ρ8 pos ρ pos (720 * m + 200)
      (encodeQuantumGates (compile m (propStepTailMapped (ρ 14) (ρ 12) (ρ 19)).reverse)) :=
    runs_mono (by omega) hTail
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 hTail')))))))
  simp only [List.nil_append] at hseq
  exact runs_mono (by omega) hseq

theorem emitPropTail20_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (hInm : ρ 14 + (2 * ρ 12 + 2) ≤ m) (hPm : ρ 19 + ρ 12 + 4 ≤ m)
    (hDisj : ρ 19 + ρ 12 + 4 ≤ ρ 14 ∨ ρ 14 + (2 * ρ 12 + 2) ≤ ρ 19) :
    Runs w (emitPropTail20 rev) ρ pos ρ pos (800 * m + 300)
      (encodeQuantumGates (compile m
        (if rev then (propStepTailMapped (ρ 14) (ρ 12) (ρ 19)).reverse
         else propStepTailMapped (ρ 14) (ρ 12) (ρ 19)))) := by
  cases rev with
  | false => exact emitPropTailFwd20_spec ρ pos hz hInm hPm hDisj
  | true => exact emitPropTailRev20_spec ρ pos hz hInm hPm hDisj

/-- Emit `propStepFlagsMapped inOff s p` (forward) or its reverse, preserving all registers `0..20`. -/
def emitPropFlags20 (rev : Bool) : Stmt 20 :=
  if rev then
    .seq (emitPropTail20 true)
    (.seq (emitPropXRange20 true)
    (.seq (emitPropOdd20 true)
          (emitPpmEven20 true)))
  else
    .seq (emitPpmEven20 false)
    (.seq (emitPropOdd20 false)
    (.seq (emitPropXRange20 false)
          (emitPropTail20 false)))

theorem emitPropFlags20_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (h2s : 2 * ρ 12 + 2 ≤ ρ 15)
    (hInm : ρ 14 + ρ 15 ≤ m) (hPm : ρ 19 + ρ 12 + 4 ≤ m)
    (hDisj : ρ 19 + ρ 12 + 4 ≤ ρ 14 ∨ ρ 14 + ρ 15 ≤ ρ 19) :
    Runs w (emitPropFlags20 rev) ρ pos ρ pos (ρ 12 * (480 * m + 120) + 1200 * m + 600)
      (encodeQuantumGates (compile m
        (if rev then (propStepFlagsMapped (ρ 14) (ρ 12) (ρ 19)).reverse
         else propStepFlagsMapped (ρ 14) (ρ 12) (ρ 19)))) := by
  have h1 := emitPpmEven20_spec (m := m) (w := w) rev ρ pos hz (by omega) (by omega)
    (by rcases hDisj with h | h <;> omega)
  have h2 := emitPropOdd20_spec (m := m) (w := w) rev ρ pos hz (by omega) (by omega)
    (by rcases hDisj with h | h <;> omega)
  have h3 := emitPropXRange20_spec (m := m) (w := w) rev ρ pos hz (by omega)
  have h4 := emitPropTail20_spec (m := m) (w := w) rev ρ pos hz (by omega) hPm
    (by rcases hDisj with h | h <;> omega)
  cases rev with
  | false =>
    simp only [emitPropFlags20, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4 ⊢
    have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 h4))
    simp only [← enc_app] at hseq
    have hOut : evenCopyMappedG (ρ 14) (ρ 12) (ρ 19) ++
        (oddCopyMappedG (ρ 14) (ρ 12) (ρ 19) ++
        (xRangeG (ρ 19) (ρ 12) ++ propStepTailMapped (ρ 14) (ρ 12) (ρ 19))) =
        propStepFlagsMapped (ρ 14) (ρ 12) (ρ 19) := by
      unfold propStepFlagsMapped; simp [List.append_assoc]
    rw [hOut] at hseq
    refine runs_mono ?_ hseq
    have hm : ρ 12 * (192 * m + 40) + ρ 12 * (192 * m + 40) + ρ 12 * (96 * m + 40) =
        ρ 12 * (480 * m + 120) := by
      rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
    omega
  | true =>
    simp only [emitPropFlags20, ↓reduceIte] at h1 h2 h3 h4 ⊢
    have hseq := runs_seq h4 (runs_seq h3 (runs_seq h2 h1))
    simp only [← enc_app] at hseq
    have hOut : (propStepTailMapped (ρ 14) (ρ 12) (ρ 19)).reverse ++
        ((xRangeG (ρ 19) (ρ 12)).reverse ++
        ((oddCopyMappedG (ρ 14) (ρ 12) (ρ 19)).reverse ++
         (evenCopyMappedG (ρ 14) (ρ 12) (ρ 19)).reverse)) =
        (propStepFlagsMapped (ρ 14) (ρ 12) (ρ 19)).reverse := by
      unfold propStepFlagsMapped; simp [List.reverse_append, List.append_assoc]
    rw [hOut] at hseq
    refine runs_mono ?_ hseq
    have hm : ρ 12 * (192 * m + 40) + ρ 12 * (192 * m + 40) + ρ 12 * (96 * m + 40) =
        ρ 12 * (480 * m + 120) := by
      rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
    omega

/-- One step `parsePropPairStepMappedG inOff n s Nb Kb vOut p`. -/
def emitPropStep20 : Stmt 20 :=
  .seq (emitPropFlags20 false)
  (.seq (emitPpmAnd20 false)
  (.seq emitPpmCopy20
  (.seq (emitPpmAnd20 true)
        (emitPropFlags20 true))))

theorem emitPropStep20_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (h2s : 2 * ρ 12 + 2 ≤ ρ 15)
    (hInm : ρ 14 + ρ 15 ≤ m) (hPm : ρ 19 + (2 * ρ 15 + 8) ≤ m)
    (hVm : ρ 18 < m) (hNbm : ρ 16 + ρ 15 ≤ m) (hKbm : ρ 17 + ρ 15 ≤ m)
    (hDisjInP : ρ 19 + (2 * ρ 15 + 8) ≤ ρ 14 ∨ ρ 14 + ρ 15 ≤ ρ 19)
    (hDisjPV : ρ 18 < ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 18)
    (hDisjPNb : ρ 16 + ρ 15 ≤ ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 16)
    (hDisjPKb : ρ 17 + ρ 15 ≤ ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 17)
    (hDisjInNb : ρ 16 + ρ 15 ≤ ρ 14 ∨ ρ 14 + ρ 15 ≤ ρ 16)
    (hDisjInKb : ρ 17 + ρ 15 ≤ ρ 14 ∨ ρ 14 + ρ 15 < ρ 17) :
    Runs w emitPropStep20 ρ pos ρ pos (ρ 15 * (1300 * m + 300) + 7000 * m + 4000)
      (encodeQuantumGates (compile m
        (parsePropPairStepMappedG (ρ 14) (ρ 15) (ρ 12) (ρ 16) (ρ 17) (ρ 18) (ρ 19)))) := by
  have h1 := emitPropFlags20_spec (m := m) (w := w) false ρ pos hz h2s hInm (by omega)
    (by rcases hDisjInP with h | h <;> omega)
  have h2 := emitPpmAnd20_spec (m := m) (w := w) false ρ pos hz (by omega) (by omega)
  have h3 := emitPpmCopy20_spec (m := m) (w := w) ρ pos hz h2s (by omega) hVm
    (by rcases hDisjPV with h | h <;> omega) hInm (by omega) (by omega)
    (by rcases hDisjInP with h | h <;> omega)
    (by rcases hDisjPNb with h | h <;> omega)
    (by rcases hDisjInNb with h | h <;> omega)
    (by rcases hDisjPKb with h | h <;> omega)
    (by rcases hDisjInKb with h | h <;> omega)
  have h4 := emitPpmAnd20_spec (m := m) (w := w) true ρ pos hz (by omega) (by omega)
  have h5 := emitPropFlags20_spec (m := m) (w := w) true ρ pos hz h2s hInm (by omega)
    (by rcases hDisjInP with h | h <;> omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 h4 h5
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 h5)))
  simp only [← enc_app] at hseq
  have hOut : propStepFlagsMapped (ρ 14) (ρ 12) (ρ 19) ++
      (andChainAux (ρ 19) (ρ 19 + ρ 15 + 4) (ρ 12 + 4) ++
      (parseStepCopyMapped (ρ 14) (ρ 15) (ρ 12) (ρ 16) (ρ 17) (ρ 18) (ρ 19) ++
      ((andChainAux (ρ 19) (ρ 19 + ρ 15 + 4) (ρ 12 + 4)).reverse ++
       (propStepFlagsMapped (ρ 14) (ρ 12) (ρ 19)).reverse))) =
      parsePropPairStepMappedG (ρ 14) (ρ 15) (ρ 12) (ρ 16) (ρ 17) (ρ 18) (ρ 19) := by
    unfold parsePropPairStepMappedG propStepFwdMapped
    simp [List.reverse_append, List.append_assoc]
  rw [hOut] at hseq
  refine runs_mono ?_ hseq
  have ha : 2 * (ρ 12 * (480 * m + 120)) ≤ ρ 15 * (480 * m + 120) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have hb : 2 * ((ρ 12 + 3) * (288 * m + 50)) ≤ ρ 15 * (288 * m + 50) + 6 * (288 * m + 50) := by
    calc 2 * ((ρ 12 + 3) * (288 * m + 50))
        = (2 * (ρ 12 + 3)) * (288 * m + 50) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (ρ 15 + 6) * (288 * m + 50) := Nat.mul_le_mul_right _ (by omega)
      _ = ρ 15 * (288 * m + 50) + 6 * (288 * m + 50) := Nat.add_mul _ _ _
  have hc : ρ 15 * (480 * m + 120) + ρ 15 * (288 * m + 50) + ρ 15 * (288 * m + 50) ≤
      ρ 15 * (1300 * m + 300) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Loop `emitPropStep20` for `r = ρ 13` iterations starting at `s = ρ 12`. -/
def emitPropLoop20 : Stmt 20 :=
  .whileNZ 13 (.seq emitPropStep20 (.seq (.inc 12) (.dec 13)))

theorem emitPropLoop20_spec {m : Nat} {w : List OutSym} :
    ∀ (r s : Nat) (ρ : Regs 20) (pos : Nat),
      ZeroLt20 ρ → ρ 12 = s → ρ 13 = r → 2 * (s + r) ≤ ρ 15 →
      ρ 14 + ρ 15 ≤ m → ρ 19 + (2 * ρ 15 + 8) ≤ m →
      ρ 18 < m → ρ 16 + ρ 15 ≤ m → ρ 17 + ρ 15 ≤ m →
      (ρ 19 + (2 * ρ 15 + 8) ≤ ρ 14 ∨ ρ 14 + ρ 15 ≤ ρ 19) →
      (ρ 18 < ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 18) →
      (ρ 16 + ρ 15 ≤ ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 16) →
      (ρ 17 + ρ 15 ≤ ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 17) →
      (ρ 16 + ρ 15 ≤ ρ 14 ∨ ρ 14 + ρ 15 ≤ ρ 16) →
      (ρ 17 + ρ 15 ≤ ρ 14 ∨ ρ 14 + ρ 15 < ρ 17) →
      Runs w emitPropLoop20 ρ pos (setR (setR ρ 12 (s + r)) 13 0) pos
        (r * (ρ 15 * (1300 * m + 300) + 7000 * m + 4010) + 2)
        (encodeQuantumGates (compile m
          (parsePropPairRangeMappedG (ρ 14) (ρ 15) (ρ 16) (ρ 17) (ρ 18) (ρ 19) s r)))
  | 0, s, ρ, pos, _, h12, h13, _, _, _, _, _, _, _, _, _, _, _, _ => by
    have hEq : setR (setR ρ 12 (s + 0)) 13 0 = ρ := by
      funext i
      by_cases hi13 : i.val = 13
      · have : i = 13 := Fin.ext hi13; subst this; rw [setR_same, h13]
      · rw [setR21_ne (Ne.symm hi13)]
        by_cases hi12 : i.val = 12
        · have : i = 12 := Fin.ext hi12; subst this; rw [setR_same, h12]; omega
        · rw [setR21_ne (Ne.symm hi12)]
    rw [hEq]
    exact runs_mono (by omega) (runs_whileNZ_zero_b 13 _ ρ pos h13)
  | r + 1, s, ρ, pos, hz, h12, h13, hsr, hInm, hPm, hVm, hNbm, hKbm,
      hDInP, hDPV, hDPNb, hDPKb, hDInNb, hDInKb => by
    have hstep := emitPropStep20_spec (m := m) (w := w) ρ pos hz (by omega)
      hInm hPm hVm hNbm hKbm hDInP hDPV hDPNb hDPKb hDInNb hDInKb
    have hinc := runs_inc_b (w := w) (12 : Fin 21) ρ pos
    set ρ1 := setR ρ 12 (ρ 12 + 1)
    have hdec := runs_dec_b (w := w) (13 : Fin 21) ρ1 pos
    set ρ2 := setR ρ1 13 (ρ1 13 - 1)
    have h2_z : ZeroLt20 ρ2 := fun i hi => by
      dsimp [ρ2, ρ1]; rw [setR21_ne (by omega), setR21_ne (by omega)]; exact hz i hi
    have h2_12 : ρ2 12 = s + 1 := by dsimp [ρ2, ρ1]; rw [setR21_ne (by decide), setR_same, h12]
    have h2_13 : ρ2 13 = r := by dsimp [ρ2, ρ1]; rw [setR_same, setR21_ne (by decide), h13]; omega
    have h2_eq : ∀ j : Fin 21, 14 ≤ j.val → ρ2 j = ρ j := fun j hj => by
      dsimp [ρ2, ρ1]; rw [setR21_ne (by omega), setR21_ne (by omega)]
    have hBody := runs_seq hstep (runs_seq hinc hdec)
    simp only [List.append_nil, h12] at hBody
    have hRest := emitPropLoop20_spec (m := m) (w := w) r (s + 1) ρ2 pos h2_z h2_12 h2_13
      (by rw [h2_eq 15 (by decide)]; omega)
      (by rw [h2_eq 14 (by decide), h2_eq 15 (by decide)]; exact hInm)
      (by rw [h2_eq 19 (by decide), h2_eq 15 (by decide)]; exact hPm)
      (by rw [h2_eq 18 (by decide)]; exact hVm)
      (by rw [h2_eq 16 (by decide), h2_eq 15 (by decide)]; exact hNbm)
      (by rw [h2_eq 17 (by decide), h2_eq 15 (by decide)]; exact hKbm)
      (by rw [h2_eq 14 (by decide), h2_eq 15 (by decide), h2_eq 19 (by decide)]; exact hDInP)
      (by rw [h2_eq 18 (by decide), h2_eq 19 (by decide), h2_eq 15 (by decide)]; exact hDPV)
      (by rw [h2_eq 16 (by decide), h2_eq 15 (by decide), h2_eq 19 (by decide)]; exact hDPNb)
      (by rw [h2_eq 17 (by decide), h2_eq 15 (by decide), h2_eq 19 (by decide)]; exact hDPKb)
      (by rw [h2_eq 16 (by decide), h2_eq 15 (by decide), h2_eq 14 (by decide)]; exact hDInNb)
      (by rw [h2_eq 17 (by decide), h2_eq 15 (by decide), h2_eq 14 (by decide)]; exact hDInKb)
    rw [h2_eq 14 (by decide), h2_eq 15 (by decide), h2_eq 16 (by decide),
        h2_eq 17 (by decide), h2_eq 18 (by decide), h2_eq 19 (by decide)] at hRest
    have hEndEq : setR (setR ρ2 12 (s + 1 + r)) 13 0 = setR (setR ρ 12 (s + (r + 1))) 13 0 := by
      funext i
      by_cases hi13 : i.val = 13
      · have : i = 13 := Fin.ext hi13; subst this; simp [setR]
      · by_cases hi12 : i.val = 12
        · have : i = 12 := Fin.ext hi12; subst this; simp [setR]; omega
        · have h13ne : i ≠ 13 := fun h => hi13 (by subst h; rfl)
          have h12ne : i ≠ 12 := fun h => hi12 (by subst h; rfl)
          simp [ρ2, ρ1, setR, h13ne, h12ne]
    rw [hEndEq] at hRest
    have hAll := runs_whileNZ_succ_b 13 _ (by omega) hBody hRest
    rw [← enc_app] at hAll
    refine runs_mono ?_ hAll
    have hmul : (r + 1) * (ρ 15 * (1300 * m + 300) + 7000 * m + 4010) =
        r * (ρ 15 * (1300 * m + 300) + 7000 * m + 4010) +
        (ρ 15 * (1300 * m + 300) + 7000 * m + 4010) := Nat.succ_mul _ _
    omega

/-- State-preserving `parsePropPairMappedG` emitter on `Stmt 20`.
    Args in `14=inOff, 15=n, 16=Nb, 17=Kb, 18=vOut, 19=p`; `0..13` and `20` start at `0`. -/
def emitParsePropPairMapped20 : Stmt 20 :=
  .seq (addCopies 15 0 7 1)
  (.seq (div2Consume 0 13)
  (.seq emitPropLoop20
        (zeroReg 12)))

theorem emitParsePropPairMapped20_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 20) (pos : Nat)
    (hz : ZeroLt20 ρ) (h12 : ρ 12 = 0) (h13 : ρ 13 = 0)
    (hInm : ρ 14 + ρ 15 ≤ m) (hPm : ρ 19 + (2 * ρ 15 + 8) ≤ m)
    (hVm : ρ 18 < m) (hNbm : ρ 16 + ρ 15 ≤ m) (hKbm : ρ 17 + ρ 15 ≤ m)
    (hDisjInP : ρ 19 + (2 * ρ 15 + 8) ≤ ρ 14 ∨ ρ 14 + ρ 15 ≤ ρ 19)
    (hDisjPV : ρ 18 < ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 18)
    (hDisjPNb : ρ 16 + ρ 15 ≤ ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 16)
    (hDisjPKb : ρ 17 + ρ 15 ≤ ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 17)
    (hDisjInNb : ρ 16 + ρ 15 ≤ ρ 14 ∨ ρ 14 + ρ 15 ≤ ρ 16)
    (hDisjInKb : ρ 17 + ρ 15 ≤ ρ 14 ∨ ρ 14 + ρ 15 < ρ 17) :
    Runs w emitParsePropPairMapped20 ρ pos ρ pos
      ((ρ 15 / 2) * (ρ 15 * (1300 * m + 300) + 7000 * m + 4010) + 30 * ρ 15 + 30)
      (encodeQuantumGates (compile m
        (parsePropPairMappedG (ρ 14) (ρ 15) (ρ 16) (ρ 17) (ρ 18) (ρ 19)))) := by
  have s1 := addCopies_spec (w := w) (k := 20) 15 0 7 (by decide) (by decide) (by decide) 1 ρ pos (hz 7 (by decide))
  rw [hz 0 (by decide), Nat.zero_add, Nat.one_mul] at s1
  set ρ1 := setR ρ 0 (ρ 15)
  have s2 := div2Consume_spec (w := w) (k := 20) 0 13 (by decide) (ρ 15) ρ1 pos (by dsimp [ρ1]; rw [setR_same])
  have h2_eq : setR (setR ρ1 0 0) 13 (ρ1 13 + ρ 15 / 2) = setR ρ 13 (ρ 15 / 2) := by
    funext i
    by_cases h13' : i.val = 13
    · have : i = 13 := Fin.ext h13'; subst this
      dsimp [ρ1]; rw [setR_same, setR21_ne (by decide), h13, setR_same]; omega
    · by_cases h0 : i.val = 0
      · have : i = 0 := Fin.ext h0; subst this; rw [setR21_ne (by decide), setR_same, setR21_ne (by decide), hz 0 (by decide)]
      · have h13ne : i ≠ 13 := fun h => h13' (by subst h; rfl)
        have h0ne : i ≠ 0 := fun h => h0 (by subst h; rfl)
        simp [ρ1, setR, h13ne, h0ne]
  rw [h2_eq] at s2
  set ρ2 := setR ρ 13 (ρ 15 / 2)
  have h2_z : ZeroLt20 ρ2 := fun i hi => by dsimp [ρ2]; rw [setR21_ne (by omega)]; exact hz i hi
  have h2_eq14 : ∀ j : Fin 21, 14 ≤ j.val → ρ2 j = ρ j := fun j hj => by dsimp [ρ2]; rw [setR21_ne (by omega)]
  have s3 := emitPropLoop20_spec (m := m) (w := w) (ρ 15 / 2) 0 ρ2 pos h2_z
    (by dsimp [ρ2]; rw [setR21_ne (by decide), h12]) (by dsimp [ρ2]; rw [setR_same])
    (by rw [h2_eq14 15 (by decide)]; omega)
    (by rw [h2_eq14 14 (by decide), h2_eq14 15 (by decide)]; exact hInm)
    (by rw [h2_eq14 19 (by decide), h2_eq14 15 (by decide)]; exact hPm)
    (by rw [h2_eq14 18 (by decide)]; exact hVm)
    (by rw [h2_eq14 16 (by decide), h2_eq14 15 (by decide)]; exact hNbm)
    (by rw [h2_eq14 17 (by decide), h2_eq14 15 (by decide)]; exact hKbm)
    (by rw [h2_eq14 14 (by decide), h2_eq14 15 (by decide), h2_eq14 19 (by decide)]; exact hDisjInP)
    (by rw [h2_eq14 18 (by decide), h2_eq14 19 (by decide), h2_eq14 15 (by decide)]; exact hDisjPV)
    (by rw [h2_eq14 16 (by decide), h2_eq14 15 (by decide), h2_eq14 19 (by decide)]; exact hDisjPNb)
    (by rw [h2_eq14 17 (by decide), h2_eq14 15 (by decide), h2_eq14 19 (by decide)]; exact hDisjPKb)
    (by rw [h2_eq14 16 (by decide), h2_eq14 15 (by decide), h2_eq14 14 (by decide)]; exact hDisjInNb)
    (by rw [h2_eq14 17 (by decide), h2_eq14 15 (by decide), h2_eq14 14 (by decide)]; exact hDisjInKb)
  rw [h2_eq14 14 (by decide), h2_eq14 15 (by decide), h2_eq14 16 (by decide),
      h2_eq14 17 (by decide), h2_eq14 18 (by decide), h2_eq14 19 (by decide),
      parsePropPairRangeMappedG_zero_eq] at s3
  set ρ3 := setR (setR ρ2 12 (0 + ρ 15 / 2)) 13 0
  have s4 := zeroReg_spec (w := w) (k := 20) 12 (ρ 15 / 2) ρ3 pos
    (by dsimp [ρ3]; rw [setR21_ne (by decide), setR_same]; omega)
  have hEndEq : setR ρ3 12 0 = ρ := by
    funext i
    by_cases h12' : i.val = 12
    · have : i = 12 := Fin.ext h12'; subst this; rw [setR_same, h12]
    · rw [setR21_ne (Ne.symm h12')]; dsimp [ρ3]
      by_cases h13' : i.val = 13
      · have : i = 13 := Fin.ext h13'; subst this; rw [setR_same, h13]
      · dsimp [ρ2]; rw [setR21_ne (Ne.symm h13'), setR21_ne (Ne.symm h12'), setR21_ne (Ne.symm h13')]
  rw [hEndEq] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append, List.append_nil] at hseq
  exact runs_mono (by omega) hseq


/-! ## Section 4c: Stmt 103 Top-Level Emitters for propFactoringFamily -/

private def patchLoB {k1 k2 : Nat} (_h : k1 ≤ k2) (ρ : Regs k2) (σ : Regs k1) : Regs k2 :=
  fun j => if hj : j.val < k1 + 1 then σ ⟨j.val, hj⟩ else ρ j

private theorem patchLoB_lo {k1 k2 : Nat} (h : k1 ≤ k2) (ρ : Regs k2) (σ : Regs k1) (i : Fin (k1 + 1)) :
    patchLoB h ρ σ (liftRegRS h i) = σ i := by
  unfold patchLoB liftRegRS; exact dite_eq_left i.isLt

private theorem patchLoB_patch {k1 k2 : Nat} (h : k1 ≤ k2) (ρ : Regs k2) (σ1 σ2 : Regs k1) :
    patchLoB h (patchLoB h ρ σ1) σ2 = patchLoB h ρ σ2 := by
  funext j; unfold patchLoB; split <;> rfl

private theorem exec_liftStmtB {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym} {s : Stmt k1}
    {σ0 σ1 : Regs k1} {p0 p1 c : Nat} {o : List OutSym}
    (ex : Exec w s σ0 p0 σ1 p1 c o) :
    ∀ (ρ : Regs k2), (∀ i : Fin (k1 + 1), ρ (liftRegRS h i) = σ0 i) →
      Exec w (liftStmtRS h s) ρ p0 (patchLoB h ρ σ1) p1 c o := by
  induction ex with
  | skip σ p =>
    intro ρ hρ
    have hEq : patchLoB h ρ σ = ρ := by
      funext j; dsimp [patchLoB]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.skip ρ p
  | inc r σ p =>
    intro ρ hρ
    have hEq : patchLoB h ρ (setR σ r (σ r + 1)) = setR ρ (liftRegRS h r) (ρ (liftRegRS h r) + 1) := by
      funext j; dsimp only [patchLoB]; split
      · next hj =>
        by_cases h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) = r
        · have h2 : j = liftRegRS h r := Fin.ext (by simpa [liftRegRS] using congrArg Fin.val h1)
          rw [h1, h2, setR_same, setR_same, hρ r]
        · have h2 : j ≠ liftRegRS h r := fun heq => h1 (Fin.ext (by simpa [liftRegRS] using congrArg Fin.val heq))
          rw [setR_other _ _ h1, setR_other _ _ h2]; exact (hρ ⟨j.val, hj⟩).symm
      · next hj =>
        have h2 : j ≠ liftRegRS h r := Fin.ne_of_val_ne (by dsimp [liftRegRS]; omega)
        rw [setR_other _ _ h2]
    rw [hEq]; exact Exec.inc (liftRegRS h r) ρ p
  | dec r σ p =>
    intro ρ hρ
    have hEq : patchLoB h ρ (setR σ r (σ r - 1)) = setR ρ (liftRegRS h r) (ρ (liftRegRS h r) - 1) := by
      funext j; dsimp only [patchLoB]; split
      · next hj =>
        by_cases h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) = r
        · have h2 : j = liftRegRS h r := Fin.ext (by simpa [liftRegRS] using congrArg Fin.val h1)
          rw [h1, h2, setR_same, setR_same, hρ r]
        · have h2 : j ≠ liftRegRS h r := fun heq => h1 (Fin.ext (by simpa [liftRegRS] using congrArg Fin.val heq))
          rw [setR_other _ _ h1, setR_other _ _ h2]; exact (hρ ⟨j.val, hj⟩).symm
      · next hj =>
        have h2 : j ≠ liftRegRS h r := Fin.ne_of_val_ne (by dsimp [liftRegRS]; omega)
        rw [setR_other _ _ h2]
    rw [hEq]; exact Exec.dec (liftRegRS h r) ρ p
  | emit b σ p =>
    intro ρ hρ
    have hEq : patchLoB h ρ σ = ρ := by
      funext j; dsimp [patchLoB]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.emit b ρ p
  | adv σ p =>
    intro ρ hρ
    have hEq : patchLoB h ρ σ = ρ := by
      funext j; dsimp [patchLoB]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.adv ρ p
  | rewind σ p =>
    intro ρ hρ
    have hEq : patchLoB h ρ σ = ρ := by
      funext j; dsimp [patchLoB]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.rewind ρ p
  | ifSymT hb _ ih =>
    intro ρ hρ; exact Exec.ifSymT hb (ih ρ hρ)
  | ifSymF hb _ ih =>
    intro ρ hρ; exact Exec.ifSymF hb (ih ρ hρ)
  | seq _ _ ih1 ih2 =>
    intro ρ hρ
    have e1 := ih1 ρ hρ
    have e2 := ih2 (patchLoB h ρ _) (patchLoB_lo h ρ _)
    rw [patchLoB_patch] at e2
    exact Exec.seq e1 e2
  | ifZT hz _ ih =>
    intro ρ hρ; exact Exec.ifZT (by rw [hρ]; exact hz) (ih ρ hρ)
  | ifZF hnz _ ih =>
    intro ρ hρ; exact Exec.ifZF (by rw [hρ]; exact hnz) (ih ρ hρ)
  | @whileZ _ _ σ _ hz =>
    intro ρ hρ
    have hEq : patchLoB h ρ σ = ρ := by
      funext j; dsimp [patchLoB]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.whileZ (by rw [hρ]; exact hz)
  | whileS hnz _ _ ih1 ih2 =>
    intro ρ hρ
    have e1 := ih1 ρ hρ
    have e2 := ih2 (patchLoB h ρ _) (patchLoB_lo h ρ _)
    rw [patchLoB_patch] at e2
    exact Exec.whileS (by rw [hρ]; exact hnz) e1 e2

private theorem runs_liftStmtB {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym}
    {s : Stmt k1} (ρ : Regs k2) (σ1 : Regs k1) {p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s (fun i => ρ (liftRegRS h i)) p0 σ1 p1 b o) :
    Runs w (liftStmtRS h s) ρ p0 (patchLoB h ρ σ1) p1 b o := by
  obtain ⟨c, hc, he⟩ := hr
  exact ⟨c, hc, exec_liftStmtB h he ρ (fun _ => rfl)⟩

private theorem runs_liftStmtB_preserve {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym}
    {s : Stmt k1} {ρ : Regs k2} {p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s (fun i => ρ (liftRegRS h i)) p0 (fun i => ρ (liftRegRS h i)) p1 b o) :
    Runs w (liftStmtRS h s) ρ p0 ρ p1 b o := by
  obtain ⟨c, hc, he⟩ := hr
  have e' := exec_liftStmtB h he ρ (fun _ => rfl)
  have hEq : patchLoB h ρ (fun i => ρ (liftRegRS h i)) = ρ := by
    funext j; dsimp [patchLoB, liftRegRS]; split <;> rfl
  rw [hEq] at e'
  exact ⟨c, hc, e'⟩

/-- Emit `propFFPrefixAG n` mapped by `ffWireMap n`, preserving all registers. -/
private def emitPropFFPrefix103 : Stmt 103 :=
  .seq (addCopies 101 14 0 1)
  (.seq (addCopies 96 15 0 1)
  (.seq (addLin 96 17 0 1 5)
  (.seq (addLin 96 18 0 2 10)
  (.seq (addCopies 100 19 0 1)
  (.seq (liftStmtRS (by decide : 20 ≤ 103) emitParsePropPairMapped20)
  (.seq (zeroReg 14)
  (.seq (zeroReg 15)
  (.seq (zeroReg 17)
  (.seq (zeroReg 18)
  (.seq (zeroReg 19)
  (.seq (addLin 96 0 6 1 5)
  (.seq (addLin 96 2 6 2 11)
  (.seq (emitCopyG 0 1 2 3 4 5 6)
  (.seq (zeroReg 1)
  (.seq (zeroReg 2)
  (.seq (addQuad103 96 0 1 2 3 2 19 46)
  (.seq (emitQX 0 1 2 3 4)
        (zeroReg 0))))))))))))))))))

private theorem emitPropFFPrefix103_spec {w : List OutSym} (n : Nat) (hn : 6 ≤ n)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 96 ρ)
    (h96 : ρ 96 = n) (h100 : ρ 100 = ffSubWork n - n) (h101 : ρ 101 = ffTotalWires n - n) :
    Runs w emitPropFFPrefix103 ρ pos ρ pos
      (let m := n + (ffTotalWires n - n)
       (n / 2) * (n * (1300 * m + 300) + 7000 * m + 4010) +
       (n + 5) * (96 * (n + 5) + 96 * (3 * n + 16) + 27) +
       150 * m + 1000 * (n + 1) ^ 2 + 10000)
      (encodeQuantumGates ((compile (ffTotalWires n) (propFFPrefixAG n)).map (mapQGate (ffWireMap n) (ffWireMap_inj n)))) := by
  set m := n + (ffTotalWires n - n)
  have hm_eq : m = ffTotalWires n := by dsimp [m]; have := ffTotalWires_ge_n n; omega
  have hsub_ge : 2 * n + 8 ≤ ffSubSize n := by rw [ffSubSize_closed]; grind
  have hsub_le_m : (ffSubWork n - n) + (2 * n + 8) ≤ m := by
    have := ffTotalWires_sub n; omega
  have hsw_ge : 2 * n + 11 ≤ ffSubWork n - n := by
    have h1 := ffSubWork_sub n; have h2 := ffExtWork_sub n; have h3 := ffQBlockBase_sub n; have h4 := ffRfBase_sub n
    grind
  -- Part 1: load args 14, 15, 17, 18, 19 and call emitParsePropPairMapped20
  have s1 := addCopies_spec (w := w) 101 14 0 (by decide) (by decide) (by decide) 1 ρ pos (hz 0 (by decide))
  rw [h101, hz 14 (by decide), Nat.zero_add, Nat.one_mul] at s1
  set ρ1 := setR ρ 14 (ffTotalWires n - n)
  have s2 := addCopies_spec (w := w) 96 15 0 (by decide) (by decide) (by decide) 1 ρ1 pos (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 0 (by decide)])
  rw [show ρ1 96 = n by dsimp [ρ1]; rw [setR104_ne (by decide), h96],
      show ρ1 15 = 0 by dsimp [ρ1]; rw [setR104_ne (by decide), hz 15 (by decide)],
      Nat.zero_add, Nat.one_mul] at s2
  set ρ2 := setR ρ1 15 n
  have s3 := addLin_spec (w := w) 96 17 0 (by decide) (by decide) (by decide) 1 5 ρ2 pos
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
  rw [show ρ2 96 = n by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h96],
      show ρ2 17 = 0 by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 17 (by decide)],
      Nat.zero_add, Nat.one_mul] at s3
  set ρ3 := setR ρ2 17 (n + 5)
  have s4 := addLin_spec (w := w) 96 18 0 (by decide) (by decide) (by decide) 2 10 ρ3 pos
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
  rw [show ρ3 96 = n by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h96],
      show ρ3 18 = 0 by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 18 (by decide)],
      Nat.zero_add] at s4
  set ρ4 := setR ρ3 18 (2 * n + 10)
  have s5 := addCopies_spec (w := w) 100 19 0 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
  rw [show ρ4 100 = ffSubWork n - n by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h100],
      show ρ4 19 = 0 by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 19 (by decide)],
      Nat.zero_add, Nat.one_mul] at s5
  set ρ5 := setR ρ4 19 (ffSubWork n - n)
  have h5_14 : ρ5 14 = ffTotalWires n - n := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h5_15 : ρ5 15 = n := by dsimp [ρ5, ρ4, ρ3, ρ2]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h5_16 : ρ5 16 = 0 := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 16 (by decide)]
  have h5_17 : ρ5 17 = n + 5 := by dsimp [ρ5, ρ4, ρ3]; rw [setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h5_18 : ρ5 18 = 2 * n + 10 := by dsimp [ρ5, ρ4]; rw [setR104_ne (by decide), setR_same]
  have h5_19 : ρ5 19 = ffSubWork n - n := by dsimp [ρ5]; rw [setR_same]
  have s6_lo := emitParsePropPairMapped20_spec (m := m) (w := w)
    (fun i => ρ5 (liftRegRS (by decide : 20 ≤ 103) i)) pos
    (fun i hi => by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega)]; exact hz ⟨i.val, by omega⟩ (by dsimp; omega))
    (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide)]; exact hz 12 (by decide))
    (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide)]; exact hz 13 (by decide))
    (by change ρ5 14 + ρ5 15 ≤ m; rw [h5_14, h5_15]; omega)
    (by change ρ5 19 + (2 * ρ5 15 + 8) ≤ m; rw [h5_19, h5_15]; exact hsub_le_m)
    (by change ρ5 18 < m; rw [h5_18]; omega)
    (by change ρ5 16 + ρ5 15 ≤ m; rw [h5_16, h5_15]; omega)
    (by change ρ5 17 + ρ5 15 ≤ m; rw [h5_17, h5_15]; omega)
    (Or.inl (by change ρ5 19 + (2 * ρ5 15 + 8) ≤ ρ5 14; rw [h5_19, h5_15, h5_14]; have := ffTotalWires_sub n; omega))
    (Or.inl (by change ρ5 18 < ρ5 19; rw [h5_18, h5_19]; omega))
    (Or.inl (by change ρ5 16 + ρ5 15 ≤ ρ5 19; rw [h5_16, h5_15, h5_19]; omega))
    (Or.inl (by change ρ5 17 + ρ5 15 ≤ ρ5 19; rw [h5_17, h5_15, h5_19]; omega))
    (Or.inl (by change ρ5 16 + ρ5 15 ≤ ρ5 14; rw [h5_16, h5_15, h5_14]; have := ffTotalWires_sub n; omega))
    (Or.inl (by change ρ5 17 + ρ5 15 ≤ ρ5 14; rw [h5_17, h5_15, h5_14]; have := ffTotalWires_sub n; omega))
  have s6 := runs_liftStmtB_preserve (by decide : 20 ≤ 103) s6_lo
  change Runs w _ ρ5 pos ρ5 pos _ _ at s6
  rw [show ρ5 (liftRegRS (by decide : 20 ≤ 103) 14) = ffTotalWires n - n from h5_14,
      show ρ5 (liftRegRS (by decide : 20 ≤ 103) 15) = n from h5_15,
      show ρ5 (liftRegRS (by decide : 20 ≤ 103) 16) = 0 from h5_16,
      show ρ5 (liftRegRS (by decide : 20 ≤ 103) 17) = n + 5 from h5_17,
      show ρ5 (liftRegRS (by decide : 20 ≤ 103) 18) = 2 * n + 10 from h5_18,
      show ρ5 (liftRegRS (by decide : 20 ≤ 103) 19) = ffSubWork n - n from h5_19] at s6
  have z14 := zeroReg_spec (w := w) 14 (ffTotalWires n - n) ρ5 pos h5_14
  set ρ6 := setR ρ5 14 0
  have z15 := zeroReg_spec (w := w) 15 n ρ6 pos (by dsimp [ρ6]; rw [setR104_ne (by decide), h5_15])
  set ρ7 := setR ρ6 15 0
  have z17 := zeroReg_spec (w := w) 17 (n + 5) ρ7 pos (by dsimp [ρ7, ρ6]; rw [setR104_ne (by decide), setR104_ne (by decide), h5_17])
  set ρ8 := setR ρ7 17 0
  have z18 := zeroReg_spec (w := w) 18 (2 * n + 10) ρ8 pos (by dsimp [ρ8, ρ7, ρ6]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h5_18])
  set ρ9 := setR ρ8 18 0
  have z19 := zeroReg_spec (w := w) 19 (ffSubWork n - n) ρ9 pos (by dsimp [ρ9, ρ8, ρ7, ρ6]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h5_19])
  have hP1Eq : setR ρ9 19 0 = ρ := by
    funext i
    by_cases hi19 : i.val = 19
    · have : i = 19 := Fin.ext hi19; subst this; rw [setR_same, hz 19 (by decide)]
    · rw [setR104_ne (r := 19) hi19]; dsimp [ρ9]
      by_cases hi18 : i.val = 18
      · have : i = 18 := Fin.ext hi18; subst this; rw [setR_same, hz 18 (by decide)]
      · rw [setR104_ne (r := 18) hi18]; dsimp [ρ8]
        by_cases hi17 : i.val = 17
        · have : i = 17 := Fin.ext hi17; subst this; rw [setR_same, hz 17 (by decide)]
        · rw [setR104_ne (r := 17) hi17]; dsimp [ρ7]
          by_cases hi15 : i.val = 15
          · have : i = 15 := Fin.ext hi15; subst this; rw [setR_same, hz 15 (by decide)]
          · rw [setR104_ne (r := 15) hi15]; dsimp [ρ6]
            by_cases hi14 : i.val = 14
            · have : i = 14 := Fin.ext hi14; subst this; rw [setR_same, hz 14 (by decide)]
            · dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]
              rw [setR104_ne (r := 14) hi14, setR104_ne (r := 19) hi19, setR104_ne (r := 18) hi18,
                  setR104_ne (r := 17) hi17, setR104_ne (r := 15) hi15, setR104_ne (r := 14) hi14]
  rw [hP1Eq] at z19
  -- Part 2: copyG 0 (2 * n + 11) (n + 5) and [AG.x (ffOhBase n - n)]
  have c1 := addLin_spec (w := w) 96 0 6 (by decide) (by decide) (by decide) 1 5 ρ pos (hz 6 (by decide))
  rw [h96, hz 0 (by decide), Nat.zero_add, Nat.one_mul] at c1
  set σ1 := setR ρ 0 (n + 5)
  have c2 := addLin_spec (w := w) 96 2 6 (by decide) (by decide) (by decide) 2 11 σ1 pos
    (by dsimp [σ1]; rw [setR104_ne (by decide), hz 6 (by decide)])
  rw [show σ1 96 = n by dsimp [σ1]; rw [setR104_ne (by decide), h96],
      show σ1 2 = 0 by dsimp [σ1]; rw [setR104_ne (by decide), hz 2 (by decide)],
      Nat.zero_add] at c2
  set σ2 := setR σ1 2 (2 * n + 11)
  have c3 := emitCopyG_spec (m := m) (w := w) 0 1 2 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 5) 0 (2 * n + 11) (by omega) (by have := ffTotalWires_sub n; omega) (by omega) σ2 pos
    (by dsimp [σ2, σ1]; rw [setR104_ne (by decide), setR_same])
    (by dsimp [σ2, σ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [σ2]; rw [setR_same])
    (by dsimp [σ2, σ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 3 (by decide)])
    (by dsimp [σ2, σ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 4 (by decide)])
    (by dsimp [σ2, σ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 5 (by decide)])
    (by dsimp [σ2, σ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 6 (by decide)])
  set σ3 := setR (setR (setR σ2 1 (0 + (n + 5))) 2 (2 * n + 11 + (n + 5))) 0 0
  have c4 := zeroReg_spec (w := w) 1 (n + 5) σ3 pos (by dsimp [σ3]; rw [setR104_ne (by decide), setR104_ne (by decide), setR_same]; omega)
  set σ4 := setR σ3 1 0
  have c5 := zeroReg_spec (w := w) 2 (3 * n + 16) σ4 pos (by dsimp [σ4, σ3]; rw [setR104_ne (by decide), setR104_ne (by decide), setR_same]; omega)
  have hP2Eq : setR σ4 2 0 = ρ := by
    funext i
    by_cases hi2 : i.val = 2
    · have : i = 2 := Fin.ext hi2; subst this; rw [setR_same, hz 2 (by decide)]
    · rw [setR104_ne (r := 2) hi2]; dsimp [σ4]
      by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, hz 1 (by decide)]
      · rw [setR104_ne (r := 1) hi1]; dsimp [σ3]
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same, hz 0 (by decide)]
        · dsimp [σ2, σ1]; rw [setR104_ne (r := 0) hi0, setR104_ne (r := 2) hi2, setR104_ne (r := 1) hi1,
            setR104_ne (r := 2) hi2, setR104_ne (r := 0) hi0]
  rw [hP2Eq] at c5
  have x1 := addQuad103_spec (w := w) 96 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 2 19 46 n ρ pos h96 (hz 1 (by decide)) (hz 2 (by decide)) (hz 3 (by decide))
  rw [hz 0 (by decide), Nat.zero_add, ← ffOhBase_sub_local n] at x1
  set τ1 := setR ρ 0 (ffOhBase n - n)
  have hOh_lt : ffOhBase n - n < m := by
    have h1 := ffOhBase_sub_local n; have h2 := ffTotalWires_sub n; have h3 := ffSubWork_sub n
    have h4 := ffExtWork_sub n; have h5 := ffQBlockBase_sub n; have h6 := ffRfBase_sub n
    grind
  have x2 := emitQX_spec (m := m) (w := w) 0 1 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    τ1 pos
    (by dsimp [τ1]; rw [setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [τ1]; rw [setR104_ne (by decide), hz 2 (by decide)])
    (by dsimp [τ1]; rw [setR104_ne (by decide), hz 3 (by decide)])
    (by dsimp [τ1]; rw [setR104_ne (by decide), hz 4 (by decide)])
    ⟨ffOhBase n - n, hOh_lt⟩ (by dsimp [τ1]; rw [setR_same])
  have x3 := zeroReg_spec (w := w) 0 (ffOhBase n - n) τ1 pos (by dsimp [τ1]; rw [setR_same])
  have hXEq : setR τ1 0 0 = ρ := by
    funext i; by_cases hi0 : i.val = 0
    · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same, hz 0 (by decide)]
    · dsimp [τ1]; rw [setR104_ne (r := 0) hi0, setR104_ne (r := 0) hi0]
  rw [hXEq] at x3
  have hPart2 := runs_seq c1 (runs_seq c2 (runs_seq c3 (runs_seq c4 (runs_seq c5 (runs_seq x1 (runs_seq x2 x3))))))
  simp only [List.nil_append, List.append_nil] at hPart2
  have hAll := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq z14 (runs_seq z15 (runs_seq z17 (runs_seq z18 (runs_seq z19 hPart2))))))))))
  simp only [List.nil_append] at hAll
  have hOutEq : encodeQuantumGates (compile m (parsePropPairMappedG (ffTotalWires n - n) n 0 (n + 5) (2 * n + 10) (ffSubWork n - n))) ++
      (encodeQuantumGates (compile m (copyG 0 (2 * n + 11) (n + 5))) ++
       encodeQuantumGate (.x ⟨ffOhBase n - n, hOh_lt⟩)) =
      encodeQuantumGates ((compile (ffTotalWires n) (propFFPrefixAG n)).map (mapQGate (ffWireMap n) (ffWireMap_inj n))) := by
    rw [propFFPrefixAG_mapped]
    have hXgate : encodeQuantumGate (.x ⟨ffOhBase n - n, hOh_lt⟩) =
        encodeQuantumGates (compile m [AG.x (ffOhBase n - n)]) := by
      simp [compile, AG.toQ, hOh_lt, encodeQuantumGates]
    rw [hXgate]; simp only [encodeQuantumGates_append, List.append_assoc]; rfl
  rw [hOutEq] at hAll
  refine runs_mono ?_ hAll
  have hP2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
  have hOh_le : ffOhBase n - n ≤ m := by omega
  have hsw_le : ffSubWork n - n ≤ m := by have := ffTotalWires_sub n; omega
  have htw_le : ffTotalWires n - n ≤ m := by omega
  have h3n : 2 * n + 11 + (n + 5) = 3 * n + 16 := by omega
  have h0n : 0 + (n + 5) = n + 5 := by omega
  rw [h3n, h0n, hP2]; grind

private def emitPropFactoringGe6_103 : Stmt 103 :=
  .seq computeOuterParamsA103
  (.seq computeOuterParamsB103
  (.seq emitFFHeader103
  (.seq emitPropFFPrefix103
  (.seq (addLin 96 103 0 2 6)
  (.seq emitFFRounds103
        emitFFFinal103)))))

private def propFFGe6Cost (n : Nat) : Nat :=
  let m := ffTotalWires n
  (n / 2) * computeSweepWiresStepCost n (n / 2 + 2) m +
  ffR n * (ffRoundStepCost n + 4) +
  finalCheckCost (ffW n) m +
  ffR n * (16 * totalCopies n + 16 * roundOracleWires n + 40) +
  (n / 2) * (n * (1300 * m + 300) + 7000 * m + 4010) +
  (n + 5) * (96 * (n + 5) + 96 * (3 * n + 16) + 27) +
  600 * m + 18000000 * (n + 1) ^ 3 + 10000000

private theorem pb_propFFGe6Cost : PolyBounded propFFGe6Cost := by
  have hm := pb_ffTotalWires
  unfold propFFGe6Cost; dsimp only
  exact pb_add (pb_add (pb_add (pb_add (pb_add (pb_add (pb_add (pb_add
    (pb_mul pb_div2 pb_computeSweepWiresStepCost)
    (pb_mul pb_ffR (pb_add pb_ffRoundStepCost (pb_const 4))))
    pb_finalCheckCost)
    (pb_mul pb_ffR (pb_add (pb_add (pb_mul (pb_const 16) pb_totalCopies)
      (pb_mul (pb_const 16) pb_roundOracleWires)) (pb_const 40))))
    (pb_mul pb_div2 (pb_add (pb_add (pb_mul pb_id (pb_add (pb_mul (pb_const 1300) hm) (pb_const 300)))
      (pb_mul (pb_const 7000) hm)) (pb_const 4010))))
    (pb_mul (pb_addc 5) (pb_add (pb_add (pb_mul (pb_const 96) (pb_addc 5))
      (pb_mul (pb_const 96) (pb_lin 3 16))) (pb_const 27))))
    (pb_mul (pb_const 600) hm))
    (pb_mul (pb_const 18000000) (pb_pow (pb_addc 1) 3))) (pb_const 10000000)

private theorem emitPropFactoringGe6_103_spec {w : List OutSym} (n : Nat) (hn : 6 ≤ n)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 96 ρ) (h96 : ρ 96 = n)
    (h97 : ρ 97 = 0) (h98 : ρ 98 = 0) (h99 : ρ 99 = 0)
    (h100 : ρ 100 = 0) (h101 : ρ 101 = 0) (h102 : ρ 102 = 0) (h103 : ρ 103 = 0) :
    ∃ ρ', ZeroLt103 96 ρ' ∧
      Runs w emitPropFactoringGe6_103 ρ pos ρ' pos (propFFGe6Cost n)
        (encodeQuantumCircuit (propFactoringFamily n)) := by
  have sA := computeOuterParamsA103_spec (w := w) n hn ρ pos hz h96 h97 h98
  obtain ⟨ρA, hρA⟩ : ∃ x : Regs 103, x = setR (setR ρ 98 (roundOracleWires n)) 97 (totalCopies n) := ⟨_, rfl⟩
  rw [← hρA] at sA
  have hA_z : ZeroLt103 96 ρA := fun i hi => by
    rw [hρA, setR104_ne (by omega), setR104_ne (by omega)]; exact hz i hi
  have hA_96 : ρA 96 = n := by rw [hρA, setR104_ne (by decide), setR104_ne (by decide), h96]
  have hA_97 : ρA 97 = totalCopies n := by rw [hρA, setR_same]
  have hA_98 : ρA 98 = roundOracleWires n := by rw [hρA, setR104_ne (by decide), setR_same]
  have hA_99 : ρA 99 = 0 := by rw [hρA, setR104_ne (by decide), setR104_ne (by decide), h99]
  have hA_100 : ρA 100 = 0 := by rw [hρA, setR104_ne (by decide), setR104_ne (by decide), h100]
  have hA_101 : ρA 101 = 0 := by rw [hρA, setR104_ne (by decide), setR104_ne (by decide), h101]
  have hA_102 : ρA 102 = 0 := by rw [hρA, setR104_ne (by decide), setR104_ne (by decide), h102]
  have hA_103 : ρA 103 = 0 := by rw [hρA, setR104_ne (by decide), setR104_ne (by decide), h103]
  have sB := computeOuterParamsB103_spec (w := w) n ρA pos (fun i hi => hA_z i (by omega))
    hA_96 hA_97 hA_98 hA_99 hA_100 hA_101
  obtain ⟨ρB, hρB⟩ : ∃ x : Regs 103,
      x = setR (setR (setR ρA 99 (ffExtWork n - n)) 100 (ffSubWork n - n)) 101 (ffTotalWires n - n) := ⟨_, rfl⟩
  rw [← hρB] at sB
  have hB_z : ZeroLt103 96 ρB := fun i hi => by
    rw [hρB, setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega)]; exact hA_z i hi
  have hB_96 : ρB 96 = n := by rw [hρB, setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hA_96]
  have hB_97 : ρB 97 = totalCopies n := by rw [hρB, setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hA_97]
  have hB_98 : ρB 98 = roundOracleWires n := by rw [hρB, setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hA_98]
  have hB_99 : ρB 99 = ffExtWork n - n := by rw [hρB, setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have hB_100 : ρB 100 = ffSubWork n - n := by rw [hρB, setR104_ne (by decide), setR_same]
  have hB_101 : ρB 101 = ffTotalWires n - n := by rw [hρB, setR_same]
  have hB_102 : ρB 102 = 0 := by rw [hρB, setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hA_102]
  have hB_103 : ρB 103 = 0 := by rw [hρB, setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hA_103]
  have sH := emitFFHeader103_spec (w := w) n ρB pos (fun i hi => hB_z i (by omega)) hB_96 hB_101
  have sP := emitPropFFPrefix103_spec (w := w) n hn ρB pos hB_z hB_96 hB_100 hB_101
  have sR0 := addLin_spec (w := w) 96 103 0 (by decide) (by decide) (by decide) 2 6 ρB pos (hB_z 0 (by decide))
  rw [hB_96, hB_103, Nat.zero_add, ← ffR_eq n] at sR0
  obtain ⟨ρC, hρC⟩ : ∃ x : Regs 103, x = setR ρB 103 (ffR n) := ⟨_, rfl⟩
  rw [← hρC] at sR0
  have sR := emitFFRounds103_spec (w := w) n hn (ffR n) 0 (by omega) ρC pos
    (fun i hi => by rw [hρC, setR104_ne (by omega)]; exact hB_z i hi)
    (by rw [hρC, setR104_ne (by decide), hB_96])
    (by rw [hρC, setR104_ne (by decide), hB_97])
    (by rw [hρC, setR104_ne (by decide), hB_98])
    (by rw [hρC, setR104_ne (by decide), hB_99])
    (by rw [hρC, setR104_ne (by decide), hB_100])
    (by rw [hρC, setR104_ne (by decide), hB_102])
    (by rw [hρC, setR_same])
  obtain ⟨ρD, hρD⟩ : ∃ x : Regs 103, x = setR (setR ρC 102 (0 + ffR n)) 103 0 := ⟨_, rfl⟩
  rw [← hρD] at sR
  have hD_z : ZeroLt103 96 ρD := fun i hi => by
    rw [hρD, setR104_ne (by omega), setR104_ne (by omega), hρC, setR104_ne (by omega)]; exact hB_z i hi
  have sF := emitFFFinal103_spec (w := w) n ρD pos hD_z
    (by rw [hρD, setR104_ne (by decide), setR104_ne (by decide), hρC, setR104_ne (by decide), hB_96])
    (by rw [hρD, setR104_ne (by decide), setR104_ne (by decide), hρC, setR104_ne (by decide), hB_100])
  have hseq := runs_seq sA (runs_seq sB (runs_seq sH (runs_seq sP (runs_seq sR0 (runs_seq sR sF)))))
  simp only [List.nil_append] at hseq
  have hOut : encodeHeader (ffTotalWires n - n) (ffOutWire n - n) ++
      (encodeQuantumGates ((compile (ffTotalWires n) (propFFPrefixAG n)).map (mapQGate (ffWireMap n) (ffWireMap_inj n))) ++
      (encodeQuantumGates ((ffRoundsBody n (ffR n) 0 (by omega)).map (mapQGate (ffWireMap n) (ffWireMap_inj n))) ++
       encodeQuantumGates ((compile (ffTotalWires n) (ffFinalAG n)).map (mapQGate (ffWireMap n) (ffWireMap_inj n))))) =
      encodeQuantumCircuit (propFactoringFamily n) := by
    unfold encodeQuantumCircuit propFactoringFamily
    rw [dite_eq_right (by omega : ¬ n < 6)]
    dsimp only
    rw [ffWireMap_outWire n]
    congr 1
    rw [← encodeQuantumGates_append, ← encodeQuantumGates_append, ← List.map_append, ← List.map_append,
        ffRoundsBody_append_final n (ffR n) 0 (by omega)]
    rfl
  rw [hOut] at hseq
  refine ⟨ρD, hD_z, runs_mono ?_ hseq⟩
  unfold propFFGe6Cost; dsimp only
  have hm_eq : n + (ffTotalWires n - n) = ffTotalWires n := by have := ffTotalWires_ge_n n; omega
  rw [hm_eq]
  have hro_le : roundOracleWires n ≤ ffTotalWires n := by
    have := ffQBlock_le n 0 (by unfold ffR; omega); omega
  have hew_le : ffExtWork n - n ≤ ffTotalWires n := by have := ffExtWork_end_le_total n; omega
  have hsw_le : ffSubWork n - n ≤ ffTotalWires n := by have := ffTotalWires_sub n; omega
  have how_le : ffOutWire n - n ≤ ffTotalWires n := by
    have h1 := ffSubWork_sub n; have h2 := ffExtWork_sub n; have h3 := ffQBlockBase_sub n
    have h4 := ffRfBase_sub n; have h5 := ffOutWire_sub n; omega
  have hP23 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hP13 : n + 1 ≤ (n + 1) ^ 3 := by
    simpa [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 3)
  omega

/-- Top-level register-machine emitter for `propFactoringFamily : QuantumFamily` (all `n : Nat`). -/
private def emitPropFactoringFamily103 : Stmt 103 :=
  .seq (moveRegFF 0 96)
  (.seq (addCopies 96 0 1 1)
  (.seq (.dec 0)
  (.seq (.dec 0)
  (.seq (.dec 0)
  (.seq (.dec 0)
  (.seq (.dec 0)
  (.seq (.inc 2)
  (.seq (.whileNZ 0 (.seq (zeroReg 0) (.seq (.dec 2) emitPropFactoringGe6_103)))
        (.whileNZ 2 (.seq (.dec 2) (.seq (.inc 0) (emitQHeader 0 1 2 3 4 5))))))))))))

private def propFFEmitTotalCost (n : Nat) : Nat :=
  propFFGe6Cost n + 50 * n + 1000

private theorem pb_propFFEmitTotalCost : PolyBounded propFFEmitTotalCost :=
  pb_add (pb_add pb_propFFGe6Cost (pb_mul (pb_const 50) pb_id)) (pb_const 1000)

/-! ## Section 4d: Headline Theorems (`propFactoringFamily_pUniform` & `factoring_in_uniform_bqp`) -/

/-- **PROVED (zero `sorry`).** The `Properties.Factoring` quantum circuit family
    `propFactoringFamily` is polynomial-time uniform (`PUniformQuantum propFactoringFamily`). -/
theorem propFactoringFamily_pUniform : PUniformQuantum propFactoringFamily := by
  unfold PUniformQuantum
  refine PvsBQP.Stage4.PolySize.polyTime_of_rm emitPropFactoringFamily103
    (fun n => encodeQuantumCircuit (propFactoringFamily n))
    propFFEmitTotalCost pb_propFFEmitTotalCost
    (fun n => by
      have h0 : regs0 103 n 0 = n := by unfold regs0; simp
      have hz1 : ∀ i : Fin 104, 1 ≤ i.val → regs0 103 n i = 0 := fun i hi => by
        unfold regs0; split
        · next he => omega
        · rfl
      have s1 := moveRegFF_spec (w := []) 0 96 (by decide) n (regs0 103 n) 0 h0
      obtain ⟨ρ1, hρ1⟩ : ∃ x : Regs 103, x = setR (setR (regs0 103 n) 0 0) 96 (regs0 103 n 96 + n) := ⟨_, rfl⟩
      rw [← hρ1] at s1
      have h1_96 : ρ1 96 = n := by rw [hρ1, setR_same, hz1 96 (by decide), Nat.zero_add]
      have h1_ne96 : ∀ i : Fin 104, i.val ≠ 96 → ρ1 i = 0 := fun i hi => by
        rw [hρ1, setR104_ne hi]
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same]
        · rw [setR104_ne hi0]; exact hz1 i (by omega)
      have s2 := addCopies_spec (w := []) 96 0 1 (by decide) (by decide) (by decide) 1 ρ1 0 (h1_ne96 1 (by decide))
      rw [h1_96, h1_ne96 0 (by decide), Nat.zero_add, Nat.one_mul] at s2
      obtain ⟨ρ2, hρ2⟩ : ∃ x : Regs 103, x = setR ρ1 0 n := ⟨_, rfl⟩
      rw [← hρ2] at s2
      have sd1 := runs_dec_b (w := []) (0 : Fin 104) ρ2 0
      rw [show ρ2 0 = n by rw [hρ2, setR_same]] at sd1
      have sd2 := runs_dec_b (w := []) (0 : Fin 104) (setR ρ2 0 (n - 1)) 0
      rw [setR_same] at sd2
      have sd3 := runs_dec_b (w := []) (0 : Fin 104) (setR (setR ρ2 0 (n - 1)) 0 (n - 1 - 1)) 0
      rw [setR_same] at sd3
      have sd4 := runs_dec_b (w := []) (0 : Fin 104) (setR (setR (setR ρ2 0 (n - 1)) 0 (n - 1 - 1)) 0 (n - 1 - 1 - 1)) 0
      rw [setR_same] at sd4
      have sd5 := runs_dec_b (w := []) (0 : Fin 104) (setR (setR (setR (setR ρ2 0 (n - 1)) 0 (n - 1 - 1)) 0 (n - 1 - 1 - 1)) 0 (n - 1 - 1 - 1 - 1)) 0
      rw [setR_same] at sd5
      have hd_eq : setR (setR (setR (setR (setR ρ2 0 (n - 1)) 0 (n - 1 - 1)) 0 (n - 1 - 1 - 1)) 0 (n - 1 - 1 - 1 - 1)) 0 (n - 1 - 1 - 1 - 1 - 1) =
          setR ρ1 0 (n - 5) := by
        funext i; by_cases hi : i = 0
        · subst hi; simp [setR]; omega
        · rw [hρ2]; simp [setR, hi]
      rw [hd_eq] at sd5
      obtain ⟨ρ3, hρ3⟩ : ∃ x : Regs 103, x = setR ρ1 0 (n - 5) := ⟨_, rfl⟩
      rw [← hρ3] at sd5
      have si2 := runs_inc_b (w := []) (2 : Fin 104) ρ3 0
      rw [show ρ3 2 = 0 by rw [hρ3, setR104_ne (by decide), h1_ne96 2 (by decide)], Nat.zero_add] at si2
      obtain ⟨ρ4, hρ4⟩ : ∃ x : Regs 103, x = setR ρ3 2 1 := ⟨_, rfl⟩
      rw [← hρ4] at si2
      have h4_0 : ρ4 0 = n - 5 := by rw [hρ4, setR104_ne (by decide), hρ3, setR_same]
      have h4_2 : ρ4 2 = 1 := by rw [hρ4, setR_same]
      by_cases hlt : n < 6
      · have hw0 := runs_whileNZ_zero_b (w := []) (0 : Fin 104)
          (.seq (zeroReg 0) (.seq (.dec 2) emitPropFactoringGe6_103)) ρ4 0 (by rw [h4_0]; omega)
        have sDec2 := runs_dec_b (w := []) (2 : Fin 104) ρ4 0
        rw [h4_2] at sDec2
        obtain ⟨ρ5, hρ5⟩ : ∃ x : Regs 103, x = setR ρ4 2 0 := ⟨_, rfl⟩
        rw [← hρ5] at sDec2
        have sInc0 := runs_inc_b (w := []) (0 : Fin 104) ρ5 0
        rw [show ρ5 0 = 0 by rw [hρ5, setR104_ne (by decide), h4_0]; omega, Nat.zero_add] at sInc0
        obtain ⟨ρ6, hρ6⟩ : ∃ x : Regs 103, x = setR ρ5 0 1 := ⟨_, rfl⟩
        rw [← hρ6] at sInc0
        have h6_z : ∀ j : Fin 104, j.val ≠ 0 → j.val ≠ 96 → ρ6 j = 0 := fun j hj0 hj96 => by
          rw [hρ6, setR104_ne hj0, hρ5]
          by_cases hj2 : j.val = 2
          · have : j = 2 := Fin.ext hj2; subst this; rw [setR_same]
          · rw [setR104_ne hj2, hρ4, setR104_ne hj2, hρ3, setR104_ne hj0, h1_ne96 j hj96]
        have sHdr := emitQHeader_spec (w := []) (k := 103) 0 1 2 3 4 5
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ρ6 0 (h6_z 2 (by decide) (by decide)) (h6_z 3 (by decide) (by decide))
          (h6_z 4 (by decide) (by decide)) (h6_z 5 (by decide) (by decide))
        rw [show ρ6 0 = 1 by rw [hρ6, setR_same], h6_z 1 (by decide) (by decide)] at sHdr
        have hBody := runs_seq sDec2 (runs_seq sInc0 sHdr)
        simp only [List.nil_append] at hBody
        have hw2_done := runs_whileNZ_zero_b (w := []) (2 : Fin 104)
          (.seq (.dec 2) (.seq (.inc 0) (emitQHeader 0 1 2 3 4 5))) ρ6 0 (h6_z 2 (by decide) (by decide))
        have hw2 := runs_whileNZ_succ_b (w := []) (2 : Fin 104) _ (by rw [h4_2]; omega) hBody hw2_done
        simp only [List.append_nil] at hw2
        have hAll := runs_seq s1 (runs_seq s2 (runs_seq sd1 (runs_seq sd2 (runs_seq sd3
          (runs_seq sd4 (runs_seq sd5 (runs_seq si2 (runs_seq hw0 hw2))))))))
        simp only [List.nil_append] at hAll
        have hOut : encodeHeader 1 0 = encodeQuantumCircuit (propFactoringFamily n) := by
          unfold encodeQuantumCircuit propFactoringFamily
          rw [dite_eq_left hlt]
          simp [encodeQuantumGates]
        rw [hOut] at hAll
        refine ⟨ρ6, 0, runs_mono ?_ hAll⟩
        unfold propFFEmitTotalCost; omega
      · have hn : 6 ≤ n := by omega
        have sZ0 := zeroReg_spec (w := []) 0 (n - 5) ρ4 0 h4_0
        obtain ⟨ρ5, hρ5⟩ : ∃ x : Regs 103, x = setR ρ4 0 0 := ⟨_, rfl⟩
        rw [← hρ5] at sZ0
        have sD2 := runs_dec_b (w := []) (2 : Fin 104) ρ5 0
        rw [show ρ5 2 = 1 by rw [hρ5, setR104_ne (by decide), h4_2]] at sD2
        obtain ⟨ρ6, hρ6⟩ : ∃ x : Regs 103, x = setR ρ5 2 0 := ⟨_, rfl⟩
        rw [← hρ6] at sD2
        have h6_ne96 : ∀ i : Fin 104, i.val ≠ 96 → ρ6 i = 0 := fun i hi => by
          rw [hρ6]
          by_cases hi2 : i.val = 2
          · have : i = 2 := Fin.ext hi2; subst this; rw [setR_same]
          · rw [setR104_ne hi2, hρ5]
            by_cases hi0 : i.val = 0
            · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same]
            · rw [setR104_ne hi0, hρ4, setR104_ne hi2, hρ3, setR104_ne hi0, h1_ne96 i hi]
        have h6_96 : ρ6 96 = n := by
          rw [hρ6, setR104_ne (by decide), hρ5, setR104_ne (by decide), hρ4, setR104_ne (by decide),
              hρ3, setR104_ne (by decide), h1_96]
        obtain ⟨ρ7, h7_z, sGe6⟩ := emitPropFactoringGe6_103_spec (w := []) n hn ρ6 0
          (fun i hi => h6_ne96 i (by omega)) h6_96
          (h6_ne96 97 (by decide)) (h6_ne96 98 (by decide)) (h6_ne96 99 (by decide))
          (h6_ne96 100 (by decide)) (h6_ne96 101 (by decide)) (h6_ne96 102 (by decide))
          (h6_ne96 103 (by decide))
        have hBody := runs_seq sZ0 (runs_seq sD2 sGe6)
        simp only [List.nil_append] at hBody
        have hw0_done := runs_whileNZ_zero_b (w := []) (0 : Fin 104)
          (.seq (zeroReg 0) (.seq (.dec 2) emitPropFactoringGe6_103)) ρ7 0 (h7_z 0 (by decide))
        have hw0 := runs_whileNZ_succ_b (w := []) (0 : Fin 104) _ (by rw [h4_0]; omega) hBody hw0_done
        have hw2 := runs_whileNZ_zero_b (w := []) (2 : Fin 104)
          (.seq (.dec 2) (.seq (.inc 0) (emitQHeader 0 1 2 3 4 5))) ρ7 0 (h7_z 2 (by decide))
        have hAll := runs_seq s1 (runs_seq s2 (runs_seq sd1 (runs_seq sd2 (runs_seq sd3
          (runs_seq sd4 (runs_seq sd5 (runs_seq si2 (runs_seq hw0 hw2))))))))
        simp only [List.nil_append, List.append_nil] at hAll
        refine ⟨ρ7, 0, runs_mono ?_ hAll⟩
        unfold propFFEmitTotalCost; omega)

/-- **HEADLINE THEOREM (zero `sorry`, standard axioms only):**
    `Properties.Factoring` (`PvsBQP.Factoring`, including non-canonical inputs with trailing
    `false` bits in `N` and/or `K`) is in uniform BQP (`UniformBQP PvsBQP.Factoring`). -/
theorem factoring_in_uniform_bqp : UniformBQP PvsBQP.Factoring :=
  ⟨propFactoringFamily, propFactoringFamily_pUniform,
   propFactoringFamily_ancillas_poly, propFactoringFamily_gates_poly,
   propFactoringFamily_decides⟩

end PvsBQP.Stage4.FactoringBridge
