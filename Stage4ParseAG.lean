import Stage4DivVerify

/-!
# Stage 4 — Clean-Ancilla Reversible `AG` Parser for `FactoringLang` (`parsePairG`)

Compiles `Stage4PostProc.parsePairBits` into a clean-ancilla reversible `AG` circuit `parsePairG`
using linear reusable workspace (`parsePairSize n = 2 * n + 8`) and quadratic gate count
(`≤ 12 * (n + 1) ^ 2`), feeding the `FactoringLang` decision-problem circuit.

## Proved here (zero `sorry`, standard axioms only)
* `splitPred`, `splitPred_unique`, `pairBits_splitPred`, `eq_pairBits_of_splitPred` —
  exact wire-level characterization of canonical `pairBits N k` inputs via the unique split
  index `s < n / 2` where `2 * s` and `2 * s + 1` carry the `false :: false` delimiter.
* `andChainAux_eq_decide` — public clean-ancilla specification of `Stage4PostProc.andChainAux`.
* `parsePairG` — Bennett compute–copy–uncompute loop over `s = 0 .. n / 2 - 1` reusing
  `parsePairSize n = 2 * n + 8` ancilla wires at every step.
* `length_parsePairG_poly` — `(parsePairG n Nb Kb vOut p).length ≤ 12 * (n + 1) ^ 2`.
* `parsePairG_valid`, `parsePairStepG_spec`, `parsePairG_spec` — exact reversible spec:
  on `x = pairBits N k`, sets `vOut = true`, `val Nb n = N`, `val Kb n = k`, restoring all
  input and workspace wires; on `parsePairBits x = none`, acts as the identity on every wire.
-/

namespace PvsBQP.Stage4.ParseAG

open PvsBQP
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PostProc
open PvsBQP.Stage4.DivVerify

private theorem run_nil (σ : Asg) : run [] σ = σ := rfl
private theorem run_cons (g : AG) (gs : List AG) (σ : Asg) :
    run (g :: gs) σ = run gs (g.step σ) := rfl

/-- Bit-list as an `Asg` (`false` past `x.length`). -/
def asgOfList (x : List Bool) : Asg := fun i => if h : i < x.length then x[i] else false

/-! ## 1. Split-index predicate and `pairBits` wire characterization -/

/-- Value decoded from odd-indexed wires `1, 3, ..., 2 * s - 1` of assignment `σ`. -/
def oddVal (σ : Asg) : Nat → Nat
  | 0 => 0
  | s + 1 => oddVal σ s + (if σ (2 * s + 1) then 2 ^ s else 0)

theorem oddVal_lt_pow (σ : Asg) : ∀ s, oddVal σ s < 2 ^ s
  | 0 => by simp [oddVal]
  | s + 1 => by
    have ih := oddVal_lt_pow σ s
    simp only [oddVal, Nat.pow_succ]
    cases σ (2 * s + 1) <;> simp <;> omega

theorem natBit_oddVal (σ : Asg) : ∀ (s t : Nat), t < s →
    natBit (oddVal σ s) t = σ (2 * t + 1)
  | 0, _, ht => absurd ht (Nat.not_lt_zero _)
  | s + 1, t, ht => by
    by_cases hts : t = s
    · subst hts
      have hlt := oddVal_lt_pow σ t
      simp only [oddVal, natBit]
      cases h : σ (2 * t + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.div_eq_of_lt hlt]; rfl
      · simp only [↓reduceIte]
        have hq : (oddVal σ t + 2 ^ t) / 2 ^ t = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos t), Nat.div_eq_of_lt hlt]
        rw [hq]; rfl
    · have htl : t < s := by omega
      have hih := natBit_oddVal σ s t htl
      simp only [oddVal, natBit] at hih ⊢
      cases σ (2 * s + 1)
      · simpa using hih
      · simp only [↓reduceIte]
        have hpow : 2 ^ s = 2 ^ t * 2 ^ (s - t) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt htl)]
        have h2 : 2 ^ (s - t) = 2 * 2 ^ (s - t - 1) := by
          have hpos : s - t = (s - t - 1) + 1 := by omega
          rw [show 2 ^ (s - t) = 2 ^ ((s - t - 1) + 1) from congrArg (2 ^ ·) hpos, Nat.pow_succ, Nat.mul_comm]
        have hq : (oddVal σ s + 2 ^ s) / 2 ^ t = oddVal σ s / 2 ^ t + 2 * 2 ^ (s - t - 1) := by
          rw [hpow, h2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t)]
        rw [hq, Nat.add_mul_mod_self_left]
        exact hih

/-- Helper: bit `t` of `val σ b m` is `σ (b + t)` for `t < m`. -/
private theorem natBit_val (σ : Asg) : ∀ (b m t : Nat), t < m →
    natBit (val σ b m) t = σ (b + t)
  | _, 0, _, ht => absurd ht (Nat.not_lt_zero _)
  | b, m + 1, 0, _ => by
    simp only [val, natBit, Nat.add_zero, Nat.pow_zero, Nat.div_one]
    cases σ b <;> simp [Nat.add_mul_mod_self_left]
  | b, m + 1, t + 1, ht => by
    simp only [val, natBit]
    have hq : ((σ b).toNat + 2 * val σ (b + 1) m) / 2 ^ (t + 1) =
        val σ (b + 1) m / 2 ^ t := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, ← Nat.div_div_eq_div_mul]
      congr 1
      cases σ b <;> simp [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    rw [hq, show b + (t + 1) = (b + 1) + t by omega]
    exact natBit_val σ (b + 1) m t (by omega)

/-- Helper: `PostProc.decodeNatBits` on a slice equals `val` on `asgOfList`. -/
private theorem decodeNatBits_eq_val_drop : ∀ (bs : List Bool) (k : Nat) (x : List Bool)
    (hlen : k + bs.length ≤ x.length),
    (∀ i (hi : i < bs.length), bs[i] = x[k + i]'(by omega)) →
    PostProc.decodeNatBits bs = val (asgOfList x) k bs.length
  | [], _, _, _, _ => by simp [PostProc.decodeNatBits, val]
  | b :: bs, k, x, hlen, hget => by
    have h0 : b = x[k]'(by simp at hlen; omega) := by have := hget 0 (by simp); simpa using this
    have htail := decodeNatBits_eq_val_drop bs (k + 1) x (by simp at hlen; omega)
      (fun i hi => by
        have h := hget (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h)
    have hval_step : val (asgOfList x) k (bs.length + 1) =
        (if asgOfList x k then 1 else 0) + 2 * val (asgOfList x) (k + 1) bs.length := by
      simp only [val]; cases asgOfList x k <;> rfl
    simp only [PostProc.decodeNatBits, List.length_cons]
    rw [htail, hval_step]
    have hasg : asgOfList x k = b := by
      unfold asgOfList
      have hk : k < x.length := by simp at hlen; omega
      rw [dif_pos hk, h0]
    rw [hasg]

/-- Helper: `PostProc.decodeNatBits bs = oddVal (asgOfList (bs.flatMap (fun b => [true, b]) ++ rest)) bs.length`. -/
private theorem decodeNatBits_eq_oddVal (bs rest : List Bool) :
    PostProc.decodeNatBits bs = oddVal (asgOfList (bs.flatMap (fun b => [true, b]) ++ rest)) bs.length := by
  have hgen : ∀ (bs rest : List Bool),
      PostProc.decodeNatBits bs = oddVal (asgOfList (bs.flatMap (fun b => [true, b]) ++ rest)) bs.length := by
    intro bs
    induction bs with
    | nil => intro rest; simp [PostProc.decodeNatBits, oddVal]
    | cons b bs ih =>
      intro rest
      have hshift : ∀ (m : Nat),
          oddVal (asgOfList (true :: b :: (bs.flatMap (fun c => [true, c]) ++ rest))) (m + 1) =
            (if b then 1 else 0) + 2 * oddVal (asgOfList (bs.flatMap (fun c => [true, c]) ++ rest)) m := by
        intro m
        induction m with
        | zero =>
          simp only [oddVal, Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.add_zero]
          unfold asgOfList
          simp
        | succ m ihm =>
          simp only [oddVal] at ihm ⊢
          have hbit : asgOfList (true :: b :: (bs.flatMap (fun c => [true, c]) ++ rest)) (2 * (m + 1) + 1) =
              asgOfList (bs.flatMap (fun c => [true, c]) ++ rest) (2 * m + 1) := by
            unfold asgOfList
            have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
            simp only [hidx, List.length_cons]
            by_cases h : 2 * m + 1 < (bs.flatMap (fun c => [true, c]) ++ rest).length
            · rw [dif_pos (by omega), dif_pos h]; rfl
            · rw [dif_neg (by omega), dif_neg h]
          rw [hbit, ihm, Nat.mul_add, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
          cases asgOfList (bs.flatMap (fun c => [true, c]) ++ rest) (2 * m + 1) <;> simp <;> omega
      simp only [PostProc.decodeNatBits, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
      rw [hshift bs.length, ih rest]
  exact hgen bs rest

/-- Helper: `NoTrailingFalse bs = true` iff `bs = []` or its last bit is `true`. -/
private theorem noTrailingFalse_iff_last : ∀ (bs : List Bool),
    NoTrailingFalse bs = true ↔ bs = [] ∨ (∃ h : 0 < bs.length, bs[bs.length - 1] = true)
  | [] => by simp [NoTrailingFalse]
  | [b] => by cases b <;> simp [NoTrailingFalse]
  | b1 :: b2 :: bs => by
    have ih := noTrailingFalse_iff_last (b2 :: bs)
    simp only [NoTrailingFalse, List.length_cons] at ih ⊢
    constructor
    · intro h
      rcases ih.mp h with hnil | ⟨hlen, hlast⟩
      · cases hnil
      · exact Or.inr ⟨by omega, by simpa using hlast⟩
    · intro h
      rcases h with hnil | ⟨_, hlast⟩
      · cases hnil
      · exact ih.mpr (Or.inr ⟨by simp, by simpa using hlast⟩)

/-- Wire-level split predicate at index `s` (`2 * s + 2 ≤ n`):
    - all even wires `2 * j` (`j < s`) are `true`,
    - delimiter wires `2 * s` and `2 * s + 1` are `false`,
    - canonical `N`: if `s > 0`, wire `2 * (s - 1) + 1` is `true`,
    - canonical `k`: if `2 * s + 2 < n`, wire `n - 1` is `true`. -/
def splitPred (σ : Asg) (n s : Nat) : Bool :=
  decide (∀ j, j < s → σ (2 * j) = true) &&
  !(σ (2 * s)) &&
  !(σ (2 * s + 1)) &&
  (if s = 0 then true else σ (2 * (s - 1) + 1)) &&
  (if 2 * s + 2 = n then true else σ (n - 1))

/-- **PROVED.** At most one split index `s` can satisfy `splitPred σ n s = true`. -/
theorem splitPred_unique {σ : Asg} {n s1 s2 : Nat}
    (h1 : splitPred σ n s1 = true) (h2 : splitPred σ n s2 = true) : s1 = s2 := by
  unfold splitPred at h1 h2
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1 h2
  rcases h1 with ⟨⟨⟨⟨he1, hd0_1⟩, _⟩, _⟩, _⟩
  rcases h2 with ⟨⟨⟨⟨he2, hd0_2⟩, _⟩, _⟩, _⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := he2 s1 hlt; rw [hd0_1] at this; contradiction
  · have := he1 s2 hgt; rw [hd0_2] at this; contradiction

/-- **PROVED.** On `x = pairBits N k`, `splitPred (asgOfList x) x.length s = true` at
    `s = (encodeNatBits N).length`, with `oddVal = N` and tail `val = k`. -/
theorem pairBits_splitPred (N k : Nat) :
    let x := pairBits N k
    let s := (encodeNatBits N).length
    2 * s + 2 ≤ x.length ∧
    splitPred (asgOfList x) x.length s = true ∧
    oddVal (asgOfList x) s = N ∧
    val (asgOfList x) (2 * s + 2) (x.length - (2 * s + 2)) = k := by
  set x := pairBits N k
  set s := (encodeNatBits N).length
  have hxdef : x = (encodeNatBits N).flatMap (fun b => [true, b]) ++ [false, false] ++ encodeNatBits k := rfl
  have hflat_len : ∀ bs : List Bool, (bs.flatMap (fun b => [true, b])).length = 2 * bs.length := by
    intro bs; induction bs with
    | nil => simp
    | cons b bs ih => simp [List.flatMap_cons, ih]; omega
  have hxlen : x.length = 2 * s + 2 + (encodeNatBits k).length := by
    rw [hxdef]; simp [List.length_append, hflat_len]; omega
  have hflat_even : ∀ (bs rest : List Bool) (j : Nat) (hj : j < bs.length),
      (bs.flatMap (fun b => [true, b]) ++ rest)[2 * j]'(by simp [hflat_len]; omega) = true := by
    intro bs rest
    induction bs with
    | nil => intro j hj; simp at hj
    | cons b bs ih =>
      intro j hj
      cases j with
      | zero => simp [List.flatMap_cons]
      | succ j =>
        have := ih j (by simp at hj; omega)
        simpa [List.flatMap_cons, show 2 * (j + 1) = 2 * j + 2 by omega] using this
  have hflat_odd : ∀ (bs rest : List Bool) (j : Nat) (hj : j < bs.length),
      (bs.flatMap (fun b => [true, b]) ++ rest)[2 * j + 1]'(by simp [hflat_len]; omega) = bs[j]'hj := by
    intro bs rest
    induction bs with
    | nil => intro j hj; simp at hj
    | cons b bs ih =>
      intro j hj
      cases j with
      | zero => simp [List.flatMap_cons]
      | succ j =>
        have := ih j (by simp at hj; omega)
        simpa [List.flatMap_cons, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using this
  have hflat_delim : ∀ (bs rest : List Bool),
      (bs.flatMap (fun b => [true, b]) ++ false :: false :: rest)[2 * bs.length]'(by simp [hflat_len]) = false ∧
      (bs.flatMap (fun b => [true, b]) ++ false :: false :: rest)[2 * bs.length + 1]'(by simp [hflat_len]) = false := by
    intro bs rest
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simpa [List.flatMap_cons, show 2 * (bs.length + 1) = 2 * bs.length + 2 by omega] using ih
  have hflat_after : ∀ (bs rest : List Bool) (i : Nat) (hi : i < rest.length),
      (bs.flatMap (fun b => [true, b]) ++ false :: false :: rest)[2 * bs.length + 2 + i]'(by simp [hflat_len]; omega) = rest[i]'hi := by
    intro bs rest
    induction bs with
    | nil =>
      intro i hi
      simp only [List.flatMap_nil, List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add]
      have h2 : 2 + i = i + 2 := by omega
      simp only [h2]
      rfl
    | cons b bs ih =>
      intro i hi
      have := ih i hi
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
      have hidx : 2 * (bs.length + 1) + 2 + i = (2 * bs.length + 2 + i) + 2 := by omega
      simp only [hidx]
      exact this
  refine ⟨by omega, ?_, ?_, ?_⟩
  · -- splitPred = true
    unfold splitPred
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    have hxdef2 : x = (encodeNatBits N).flatMap (fun b => [true, b]) ++ false :: false :: encodeNatBits k := by
      rw [hxdef]; simp [List.append_assoc]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro j hj
      unfold asgOfList
      rw [dif_pos (by omega)]
      simpa only [hxdef2] using hflat_even (encodeNatBits N) (false :: false :: encodeNatBits k) j hj
    · unfold asgOfList
      rw [dif_pos (by omega)]
      simpa only [hxdef2] using (hflat_delim (encodeNatBits N) (encodeNatBits k)).1
    · unfold asgOfList
      rw [dif_pos (by omega)]
      simpa only [hxdef2] using (hflat_delim (encodeNatBits N) (encodeNatBits k)).2
    · by_cases hs0 : s = 0
      · simp [hs0]
      · simp only [hs0, ↓reduceIte]
        unfold asgOfList
        rw [dif_pos (by omega)]
        have hlast := (noTrailingFalse_iff_last (encodeNatBits N)).mp (encodeNatBits_noTrailingFalse N)
        rcases hlast with hnil | ⟨_, htrue⟩
        · exfalso; exact hs0 (by simp [s, hnil])
        · have hodd := hflat_odd (encodeNatBits N) (false :: false :: encodeNatBits k) (s - 1) (by omega)
          have h1 : x[2 * (s - 1) + 1]'(by omega) = (encodeNatBits N)[s - 1]'(by omega) := by
            simpa only [hxdef2] using hodd
          rw [h1, htrue]
    · by_cases hkn : 2 * s + 2 = x.length
      · simp [hkn]
      · simp only [hkn, ↓reduceIte]
        unfold asgOfList
        rw [dif_pos (by omega)]
        have hlast := (noTrailingFalse_iff_last (encodeNatBits k)).mp (encodeNatBits_noTrailingFalse k)
        rcases hlast with hnil | ⟨hkpos, htrue⟩
        · exfalso; rw [hnil] at hxlen; simp at hxlen; omega
        · have hafter := hflat_after (encodeNatBits N) (encodeNatBits k) ((encodeNatBits k).length - 1) (by omega)
          have h1 : x[2 * s + 2 + ((encodeNatBits k).length - 1)]'(by omega) =
              (encodeNatBits k)[(encodeNatBits k).length - 1]'(by omega) := by
            simpa only [hxdef2] using hafter
          have hidx : x.length - 1 = 2 * s + 2 + ((encodeNatBits k).length - 1) := by omega
          simpa only [hidx, htrue] using h1
  · -- oddVal = N
    have hdec := decodeNatBits_eq_oddVal (encodeNatBits N) ([false, false] ++ encodeNatBits k)
    rw [PostProc.decodeNatBits_encodeNatBits N] at hdec
    have hxdef2 : x = (encodeNatBits N).flatMap (fun b => [true, b]) ++ ([false, false] ++ encodeNatBits k) := by
      rw [hxdef, List.append_assoc]
    rw [← hxdef2] at hdec
    exact hdec.symm
  · -- tail val = k
    have hdec := decodeNatBits_eq_val_drop (encodeNatBits k) (2 * s + 2) x (by omega)
      (fun i hi => by
        have hxdef2 : x = (encodeNatBits N).flatMap (fun b => [true, b]) ++ false :: false :: encodeNatBits k := by
          rw [hxdef]; simp [List.append_assoc]
        have hafter := hflat_after (encodeNatBits N) (encodeNatBits k) i hi
        exact (by simpa only [hxdef2] using hafter : x[2 * s + 2 + i]'(by omega) = (encodeNatBits k)[i]'hi).symm)
    rw [PostProc.decodeNatBits_encodeNatBits k] at hdec
    have hlen_eq : x.length - (2 * s + 2) = (encodeNatBits k).length := by omega
    rw [hlen_eq]
    exact hdec.symm

/-- **PROVED.** Conversely, if `splitPred (asgOfList x) x.length s = true` with `2 * s + 2 ≤ x.length`,
    then `x = pairBits (oddVal (asgOfList x) s) (val (asgOfList x) (2 * s + 2) (x.length - (2 * s + 2)))`. -/
theorem eq_pairBits_of_splitPred {x : List Bool} {s : Nat} (hs : 2 * s + 2 ≤ x.length)
    (hsp : splitPred (asgOfList x) x.length s = true) :
    x = pairBits (oddVal (asgOfList x) s) (val (asgOfList x) (2 * s + 2) (x.length - (2 * s + 2))) := by
  unfold splitPred at hsp
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsp
  rcases hsp with ⟨⟨⟨⟨heven, hd0⟩, hd1⟩, hcanN⟩, hcanK⟩
  let nBits : List Bool := List.ofFn (fun j : Fin s => x[2 * j.val + 1]'(by omega))
  let kBits : List Bool := x.drop (2 * s + 2)
  have hx_eq : x = nBits.flatMap (fun b => [true, b]) ++ [false, false] ++ kBits := by
    have hflat_len : ∀ bs : List Bool, (bs.flatMap (fun b => [true, b])).length = 2 * bs.length := by
      intro bs; induction bs with
      | nil => simp
      | cons b bs ih => simp [List.flatMap_cons, ih]; omega
    have hflat_even : ∀ (bs : List Bool) (j : Nat) (hj : j < bs.length),
        (bs.flatMap (fun b => [true, b]))[2 * j]'(by rw [hflat_len]; omega) = true := by
      intro bs; induction bs with
      | nil => intro j hj; simp at hj
      | cons b bs ih =>
        intro j hj; cases j with
        | zero => simp [List.flatMap_cons]
        | succ j =>
          have := ih j (by simp at hj; omega)
          simpa [List.flatMap_cons, show 2 * (j + 1) = 2 * j + 2 by omega] using this
    have hflat_odd : ∀ (bs : List Bool) (j : Nat) (hj : j < bs.length),
        (bs.flatMap (fun b => [true, b]))[2 * j + 1]'(by rw [hflat_len]; omega) = bs[j]'hj := by
      intro bs; induction bs with
      | nil => intro j hj; simp at hj
      | cons b bs ih =>
        intro j hj; cases j with
        | zero => simp [List.flatMap_cons]
        | succ j =>
          have := ih j (by simp at hj; omega)
          simpa [List.flatMap_cons, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using this
    apply List.ext_getElem
    · simp [List.length_append, hflat_len, nBits, kBits]; omega
    · intro i hi1 hi2
      by_cases h1 : i < 2 * s
      · have hlen1 : i < (nBits.flatMap (fun b => [true, b])).length := by
          rw [hflat_len]; simp [nBits]; omega
        rw [List.getElem_append_left (by rw [List.length_append, hflat_len]; simp [nBits]; omega),
            List.getElem_append_left hlen1]
        by_cases hpar : i % 2 = 0
        · have hi_eq : i = 2 * (i / 2) := by omega
          have hje := heven (i / 2) (by omega)
          unfold asgOfList at hje
          rw [dif_pos (by omega)] at hje
          have he := hflat_even nBits (i / 2) (by simp [nBits]; omega)
          calc x[i] = x[2 * (i / 2)]'(by omega) := by congr 1
            _ = true := hje
            _ = (nBits.flatMap (fun b => [true, b]))[2 * (i / 2)]'(by rw [hflat_len]; simp [nBits]; omega) := he.symm
            _ = (nBits.flatMap (fun b => [true, b]))[i]'hlen1 := by congr 1; exact hi_eq.symm
        · have hi_eq : i = 2 * (i / 2) + 1 := by omega
          have ho := hflat_odd nBits (i / 2) (by simp [nBits]; omega)
          have hn : nBits[i / 2]'(by simp [nBits]; omega) = x[2 * (i / 2) + 1]'(by omega) := by
            simp [nBits]
          calc x[i] = x[2 * (i / 2) + 1]'(by omega) := by congr 1
            _ = nBits[i / 2]'(by simp [nBits]; omega) := hn.symm
            _ = (nBits.flatMap (fun b => [true, b]))[2 * (i / 2) + 1]'(by rw [hflat_len]; simp [nBits]; omega) := ho.symm
            _ = (nBits.flatMap (fun b => [true, b]))[i]'hlen1 := by congr 1; exact hi_eq.symm
      · by_cases h2 : i = 2 * s
        · subst h2
          unfold asgOfList at hd0; rw [dif_pos (by omega)] at hd0
          rw [List.getElem_append_left (by rw [List.length_append, hflat_len]; simp [nBits]),
              List.getElem_append_right (by rw [hflat_len]; simp [nBits])]
          simp [hflat_len, nBits, hd0]
        · by_cases h3 : i = 2 * s + 1
          · subst h3
            unfold asgOfList at hd1; rw [dif_pos (by omega)] at hd1
            rw [List.getElem_append_left (by rw [List.length_append, hflat_len]; simp [nBits]),
                List.getElem_append_right (by rw [hflat_len]; simp [nBits])]
            simp [hflat_len, nBits, hd1]
          · rw [List.getElem_append_right (by rw [List.length_append, hflat_len]; simp [nBits]; omega)]
            simp [List.length_append, hflat_len, nBits, kBits, show 2 * s + 2 + (i - (2 * s + 2)) = i by omega]
  have hncN : NoTrailingFalse nBits = true := by
    rw [noTrailingFalse_iff_last]
    by_cases hs0 : s = 0
    · left; subst hs0; rfl
    · right
      refine ⟨by simp [nBits]; omega, ?_⟩
      simp only [hs0, ↓reduceIte] at hcanN
      unfold asgOfList at hcanN
      rw [dif_pos (by omega)] at hcanN
      simpa [nBits] using hcanN
  have hncK : NoTrailingFalse kBits = true := by
    rw [noTrailingFalse_iff_last]
    by_cases hkn : 2 * s + 2 = x.length
    · left; simp [kBits, hkn]
    · right
      refine ⟨by simp [kBits]; omega, ?_⟩
      simp only [hkn, ↓reduceIte] at hcanK
      unfold asgOfList at hcanK
      rw [dif_pos (by omega)] at hcanK
      have hidx : 2 * s + 2 + (x.length - (2 * s + 2) - 1) = x.length - 1 := by omega
      simpa [kBits, hidx] using hcanK
  have hparse : parsePairBits x = some (PostProc.decodeNatBits nBits, PostProc.decodeNatBits kBits) := by
    unfold parsePairBits
    rw [hx_eq]
    have hp : parsePairPrefix (nBits.flatMap (fun b => [true, b]) ++ [false, false] ++ kBits) =
        some (nBits, kBits) := by
      clear hx_eq hncN hncK
      induction nBits with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, parsePairPrefix, ih]
    rw [hp]; simp [hncN, hncK]
  have hx_pb := (parsePairBits_eq_some_iff x (PostProc.decodeNatBits nBits) (PostProc.decodeNatBits kBits)).mp hparse
  have hN_eq : PostProc.decodeNatBits nBits = oddVal (asgOfList x) s := by
    have hdec := decodeNatBits_eq_oddVal nBits ([false, false] ++ kBits)
    have hx_eq2 : nBits.flatMap (fun b => [true, b]) ++ ([false, false] ++ kBits) = x := by
      simp [hx_eq, List.append_assoc]
    rw [hx_eq2] at hdec
    simpa [nBits] using hdec
  have hK_eq : PostProc.decodeNatBits kBits = val (asgOfList x) (2 * s + 2) (x.length - (2 * s + 2)) := by
    have hdec := decodeNatBits_eq_val_drop kBits (2 * s + 2) x (by simp [kBits]; omega)
      (fun i hi => by simp [kBits])
    simpa [kBits] using hdec
  rw [← hN_eq, ← hK_eq]
  exact hx_pb

/-! ## 2. Clean-ancilla `andChainAux` specification (public) -/

theorem andChainAux_eq_decide (A p : Nat) : ∀ (k : Nat), 1 ≤ k → Out A k p k →
    ∀ (σ : Asg), (∀ i, p ≤ i → i < p + k → σ i = false) →
    run (andChainAux A p k) σ (p + (k - 1)) = decide (∀ j, j < k → σ (A + j) = true)
  | 0, hk, _, _, _ => by omega
  | 1, _, hAp, σ, hz => by
    unfold andChainAux
    simp only [run_cons, run_nil, AG.step, Nat.sub_self, Nat.add_zero, ite_true,
      hz p (Nat.le_refl p) (by omega), Bool.false_xor]
    cases h : σ A
    · symm; apply decide_eq_false; intro hall
      have := hall 0 (by omega); simp [h] at this
    · symm; apply decide_eq_true; intro j hj
      have hj0 : j = 0 := by omega
      subst hj0; simpa using h
  | k + 2, _, hAp, σ, hz => by
    have hOutSub : Out A (k + 1) p (k + 1) := by dsimp only [Out] at hAp ⊢; omega
    have ih := andChainAux_eq_decide A p (k + 1) (by omega) hOutSub σ (fun i a b => hz i a (by omega))
    have hfrA : run (andChainAux A p (k + 1)) σ (A + (k + 1)) = σ (A + (k + 1)) :=
      run_frame (andChainAux_writes A p (k + 1)) σ (by dsimp only [Out] at hAp; omega)
    have hfrP : run (andChainAux A p (k + 1)) σ (p + (k + 1)) = false := by
      rw [run_frame (andChainAux_writes A p (k + 1)) σ (by omega)]
      exact hz (p + (k + 1)) (by omega) (by omega)
    change run (andChainAux A p (k + 1) ++ [.ccx (p + k) (A + (k + 1)) (p + (k + 1))]) σ (p + (k + 1)) = _
    rw [run_append]
    simp only [run_cons, run_nil, AG.step, ite_true, hfrP, hfrA, Bool.false_xor]
    have hih' : run (andChainAux A p (k + 1)) σ (p + k) = decide (∀ j, j < k + 1 → σ (A + j) = true) := by
      simpa using ih
    rw [hih']
    by_cases hall : ∀ j, j < k + 1 → σ (A + j) = true
    · simp only [decide_eq_true hall, Bool.true_and]
      cases hlast : σ (A + (k + 1))
      · symm; apply decide_eq_false; intro h2
        have := h2 (k + 1) (by omega); rw [hlast] at this; contradiction
      · symm; apply decide_eq_true; intro j hj
        by_cases hjeq : j = k + 1
        · subst hjeq; exact hlast
        · exact hall j (by omega)
    · simp only [decide_eq_false hall, Bool.false_and]
      symm; apply decide_eq_false; intro h2
      exact hall (fun j hj => h2 j (by omega))

/-! ## 3. Reversible `AG` circuit `parsePairG` -/

/-- Workspace size for `parsePairG n`: `2 * n + 8` ancilla wires reused across all `s < n / 2`.
    Layout at base `p`:
    - `p .. p + n + 3` (`n + 4` wires): flag buffer (`s + 4` flags used at step `s`)
    - `p + n + 4 .. p + 2 * n + 7` (`n + 4` wires): AND-chain buffer (`s + 4` wires used at step `s`),
      with control output at `p + n + 4 + (s + 3)`. -/
def parsePairSize (n : Nat) : Nat := 2 * n + 8

/-- Copy even input wires `0, 2, ..., 2 * (s - 1)` into flag wires `pFl, pFl + 1, ..., pFl + s - 1`. -/
def evenCopyG : Nat → Nat → List AG
  | 0, _ => []
  | j + 1, pFl => evenCopyG j pFl ++ [.cx (2 * j) (pFl + j)]

/-- Conditionally copy odd input wires `1, 3, ..., 2 * (s - 1) + 1` into `Nb .. Nb + s - 1`
    controlled by wire `ctrl`. -/
def oddCCopyG (ctrl Nb : Nat) : Nat → List AG
  | 0 => []
  | j + 1 => oddCCopyG ctrl Nb j ++ [.ccx ctrl (2 * j + 1) (Nb + j)]

/-- Compute the `s + 4` boolean flags of `splitPred σ n s` into zeroed wires `p .. p + s + 3`. -/
def parseStepFlags (n s p : Nat) : List AG :=
  evenCopyG s p ++
  [.cx (2 * s) (p + s), .x (p + s),
   .cx (2 * s + 1) (p + s + 1), .x (p + s + 1)] ++
  (if s = 0 then [.x (p + s + 2)] else [.cx (2 * (s - 1) + 1) (p + s + 2)]) ++
  (if 2 * s + 2 = n then [.x (p + s + 3)] else [.cx (n - 1) (p + s + 3)])

/-- Forward half of one step: compute `splitPred σ n s` into wire `p + n + 4 + (s + 3)`. -/
def parseStepFwd (n s p : Nat) : List AG :=
  parseStepFlags n s p ++ andChainAux p (p + n + 4) (s + 4)

/-- Copy phase of one step: controlled on `ctrl = p + n + 4 + (s + 3)`, XOR `true` into `vOut`,
    odd wires into `Nb .. Nb + s - 1`, and tail wires `2 * s + 2 .. n - 1` into `Kb ..`. -/
def parseStepCopy (n s Nb Kb vOut p : Nat) : List AG :=
  let ctrl := p + n + 4 + (s + 3)
  [.cx ctrl vOut] ++
  oddCCopyG ctrl Nb s ++
  ccopyG ctrl (2 * s + 2) Kb (n - (2 * s + 2))

/-- One complete Bennett compute–copy–uncompute step at split index `s`. -/
def parsePairStepG (n s Nb Kb vOut p : Nat) : List AG :=
  parseStepFwd n s p ++ parseStepCopy n s Nb Kb vOut p ++ (parseStepFwd n s p).reverse

/-- Loop `parsePairStepG` over `s = 0 .. m - 1`. -/
def parsePairLoopG (n Nb Kb vOut p : Nat) : Nat → List AG
  | 0 => []
  | m + 1 => parsePairLoopG n Nb Kb vOut p m ++ parsePairStepG n m Nb Kb vOut p

/-- Clean-ancilla reversible `AG` parser for `parsePairBits` on `n`-bit inputs `0 .. n - 1`. -/
def parsePairG (n Nb Kb vOut p : Nat) : List AG :=
  parsePairLoopG n Nb Kb vOut p (n / 2)

/-! ## 4. Gate-count bounds (`≤ 12 * (n + 1) ^ 2`) -/

theorem length_evenCopyG (pFl : Nat) : ∀ s, (evenCopyG s pFl).length = s
  | 0 => rfl
  | j + 1 => by simp [evenCopyG, length_evenCopyG pFl j]

theorem length_oddCCopyG (ctrl Nb : Nat) : ∀ s, (oddCCopyG ctrl Nb s).length = s
  | 0 => rfl
  | j + 1 => by simp [oddCCopyG, length_oddCCopyG ctrl Nb j]

theorem length_parseStepFlags (n s p : Nat) : (parseStepFlags n s p).length = s + 6 := by
  unfold parseStepFlags
  simp only [List.length_append, length_evenCopyG, List.length_cons, List.length_nil]
  split <;> split <;> simp <;> omega

theorem length_parseStepFwd (n s p : Nat) : (parseStepFwd n s p).length = 2 * s + 10 := by
  unfold parseStepFwd
  rw [List.length_append, length_parseStepFlags, length_andChainAux]
  omega

theorem length_parsePairStepG (n s Nb Kb vOut p : Nat) (hs : 2 * s + 2 ≤ n) :
    (parsePairStepG n s Nb Kb vOut p).length ≤ 3 * n + 21 := by
  unfold parsePairStepG parseStepCopy
  simp only [List.length_append, List.length_reverse, length_parseStepFwd,
    List.length_cons, List.length_nil, length_oddCCopyG, length_ccopyG]
  omega

theorem length_parsePairLoopG (n Nb Kb vOut p : Nat) : ∀ m, 2 * m ≤ n →
    (parsePairLoopG n Nb Kb vOut p m).length ≤ m * (3 * n + 21)
  | 0, _ => by simp [parsePairLoopG]
  | m + 1, hm => by
    have ih := length_parsePairLoopG n Nb Kb vOut p m (by omega)
    have hstep := length_parsePairStepG n m Nb Kb vOut p (by omega)
    simp only [parsePairLoopG, List.length_append]
    have hmul : (m + 1) * (3 * n + 21) = m * (3 * n + 21) + (3 * n + 21) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **PROVED.** Quadratic gate count for `parsePairG`: `≤ 12 * (n + 1) ^ 2`. -/
theorem length_parsePairG_poly (n Nb Kb vOut p : Nat) :
    (parsePairG n Nb Kb vOut p).length ≤ 12 * (n + 1) ^ 2 := by
  unfold parsePairG
  have h := length_parsePairLoopG n Nb Kb vOut p (n / 2) (by omega)
  have h1 : n / 2 * (3 * n + 21) ≤ (n + 1) * (12 * (n + 1)) := by
    cases n with
    | zero => simp
    | succ m =>
      have ha' : (m + 1) / 2 ≤ m + 2 := by omega
      have hb' : 3 * (m + 1) + 21 ≤ 12 * (m + 2) := by omega
      exact Nat.mul_le_mul ha' hb'
  have hsq : (n + 1) * (12 * (n + 1)) = 12 * (n + 1) ^ 2 := by
    rw [Nat.pow_two, Nat.mul_left_comm]
  omega

/-! ## 5. Writes, Touch, and Validity -/

theorem evenCopyG_writes (pFl : Nat) : ∀ s,
    WritesIn (fun i => pFl ≤ i ∧ i < pFl + s) (evenCopyG s pFl)
  | 0 => fun _ h => by simp [evenCopyG] at h
  | j + 1 => writes_append
      (fun g hg => by have := evenCopyG_writes pFl j g hg; omega)
      (fun g hg => by simp at hg; subst hg; simp [AG.tgt])

theorem evenCopyG_touch (n pFl : Nat) : ∀ s, 2 * s ≤ n →
    Touch (fun i => i < n ∨ (pFl ≤ i ∧ i < pFl + s)) (evenCopyG s pFl)
  | 0, _ => fun _ h => by simp [evenCopyG] at h
  | j + 1, hj => touch_append
      (touch_mono (fun i hi => by rcases hi with h | ⟨a, b⟩; exact Or.inl h; exact Or.inr ⟨a, by omega⟩)
        (evenCopyG_touch n pFl j (by omega)))
      (fun g hg => by simp at hg; subst hg; simp [AG.all]; omega)

theorem evenCopyG_valid (n pFl : Nat) (hp : n ≤ pFl) : ∀ s, 2 * s ≤ n →
    Valid (evenCopyG s pFl)
  | 0, _ => fun _ h => by simp [evenCopyG] at h
  | j + 1, hj => valid_append (evenCopyG_valid n pFl hp j (by omega))
      (fun g hg => by simp at hg; subst hg; simp [AG.ok]; omega)

theorem oddCCopyG_writes (ctrl Nb : Nat) : ∀ s,
    WritesIn (fun i => Nb ≤ i ∧ i < Nb + s) (oddCCopyG ctrl Nb s)
  | 0 => fun _ h => by simp [oddCCopyG] at h
  | j + 1 => writes_append
      (fun g hg => by have := oddCCopyG_writes ctrl Nb j g hg; omega)
      (fun g hg => by simp at hg; subst hg; simp [AG.tgt])

theorem oddCCopyG_valid (ctrl Nb n : Nat) (hN : n ≤ Nb) (hctrl : ctrl < Nb ∨ Nb + n ≤ ctrl) :
    ∀ s, 2 * s ≤ n → Valid (oddCCopyG ctrl Nb s)
  | 0, _ => fun _ h => by simp [oddCCopyG] at h
  | j + 1, hj => valid_append (oddCCopyG_valid ctrl Nb n hN hctrl j (by omega))
      (fun g hg => by simp at hg; subst hg; simp [AG.ok]; omega)

theorem parseStepFlags_writes (n s p : Nat) (_hs : 2 * s + 2 ≤ n) :
    WritesIn (fun i => p ≤ i ∧ i < p + s + 4) (parseStepFlags n s p) := by
  unfold parseStepFlags
  refine writes_append (writes_append (writes_append ?_ ?_) ?_) ?_
  · exact fun g hg => by have := evenCopyG_writes p s g hg; omega
  · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [AG.tgt] <;> omega
  · split <;> (intro g hg; simp at hg; subst hg; simp [AG.tgt]; omega)
  · split <;> (intro g hg; simp at hg; subst hg; simp [AG.tgt]; omega)

theorem parseStepFwd_writes (n s p : Nat) (hs : 2 * s + 2 ≤ n) :
    WritesIn (fun i => p ≤ i ∧ i < p + parsePairSize n) (parseStepFwd n s p) := by
  unfold parseStepFwd parsePairSize
  refine writes_append
    (fun g hg => by have := parseStepFlags_writes n s p hs g hg; omega)
    (fun g hg => by have := andChainAux_writes p (p + n + 4) (s + 4) g hg; omega)

theorem parseStepFwd_touch (n s p : Nat) (hs : 2 * s + 2 ≤ n) :
    Touch (fun i => i < n ∨ (p ≤ i ∧ i < p + parsePairSize n)) (parseStepFwd n s p) := by
  unfold parseStepFwd parseStepFlags parsePairSize
  refine touch_append (touch_append (touch_append (touch_append ?_ ?_) ?_) ?_) ?_
  · exact touch_mono (fun i hi => by rcases hi with h | ⟨a, b⟩; exact Or.inl h; exact Or.inr ⟨a, by omega⟩)
      (evenCopyG_touch n p s (by omega))
  · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [AG.all] <;> omega
  · split <;> (intro g hg; simp at hg; subst hg; simp [AG.all]; omega)
  · split <;> (intro g hg; simp at hg; subst hg; simp [AG.all]; omega)
  · exact touch_mono (fun i hi => by rcases hi with ⟨a, b⟩ | ⟨a, b⟩ <;> exact Or.inr ⟨by omega, by omega⟩)
      (andChainAux_touch p (p + n + 4) (s + 4))

theorem parseStepFwd_valid (n s p : Nat) (hs : 2 * s + 2 ≤ n) (hp : n ≤ p) :
    Valid (parseStepFwd n s p) := by
  unfold parseStepFwd parseStepFlags
  refine valid_append (valid_append (valid_append (valid_append ?_ ?_) ?_) ?_) ?_
  · exact evenCopyG_valid n p hp s (by omega)
  · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [AG.ok] <;> omega
  · split <;> (intro g hg; simp at hg; subst hg; simp [AG.ok]; try omega)
  · split <;> (intro g hg; simp at hg; subst hg; simp [AG.ok]; try omega)
  · exact andChainAux_valid p (p + n + 4) (s + 4) (by dsimp only [Out]; omega)

theorem parsePairStepG_valid (n s Nb Kb vOut p : Nat) (hs : 2 * s + 2 ≤ n)
    (hp : n ≤ p) (hN : n ≤ Nb) (hK : n ≤ Kb)
    (hNP : Out Nb n p (parsePairSize n)) (hKP : Out Kb n p (parsePairSize n))
    (hvP : vOut < p ∨ p + parsePairSize n ≤ vOut) :
    Valid (parsePairStepG n s Nb Kb vOut p) := by
  have hv := parseStepFwd_valid n s p hs hp
  dsimp only [Out, parsePairSize] at hNP hKP hvP
  unfold parsePairStepG parseStepCopy
  refine valid_append (valid_append hv ?_) (valid_reverse hv)
  refine valid_append (valid_append ?_ ?_) ?_
  · intro g hg; simp at hg; subst hg; simp [AG.ok]; omega
  · exact oddCCopyG_valid _ Nb n hN (by omega) s (by omega)
  · exact ccopyG_valid _ (2 * s + 2) Kb (n - (2 * s + 2)) (by omega) (by omega)

/-- **PROVED.** `parsePairG` is a valid `AG` circuit (no gate shares target with its controls). -/
theorem parsePairG_valid (n Nb Kb vOut p : Nat)
    (hp : n ≤ p) (hN : n ≤ Nb) (hK : n ≤ Kb)
    (hNP : Out Nb n p (parsePairSize n)) (hKP : Out Kb n p (parsePairSize n))
    (hvP : vOut < p ∨ p + parsePairSize n ≤ vOut) :
    Valid (parsePairG n Nb Kb vOut p) := by
  unfold parsePairG
  have hloop : ∀ m, 2 * m ≤ n → Valid (parsePairLoopG n Nb Kb vOut p m) := by
    intro m
    induction m with
    | zero => intro _ _ h; simp [parsePairLoopG] at h
    | succ m ih =>
      intro hm
      exact valid_append (ih (by omega))
        (parsePairStepG_valid n m Nb Kb vOut p (by omega) hp hN hK hNP hKP hvP)
  exact hloop (n / 2) (by omega)

/-! ## 6. Exact reversible functional specification -/

private theorem evenCopyG_spec (n pFl : Nat) (hp : n ≤ pFl) : ∀ (s : Nat), 2 * s ≤ n →
    ∀ (σ : Asg), (∀ j, j < s → σ (pFl + j) = false) →
    (∀ i, ¬ (pFl ≤ i ∧ i < pFl + s) → run (evenCopyG s pFl) σ i = σ i) ∧
    (∀ j, j < s → run (evenCopyG s pFl) σ (pFl + j) = σ (2 * j))
  | 0, _, _, _ => ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | s + 1, hs, σ, hz => by
    obtain ⟨hfr, hval⟩ := evenCopyG_spec n pFl hp s (by omega) σ (fun j hj => hz j (by omega))
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · unfold evenCopyG; rw [run_append]; simp only [run_cons, run_nil, AG.step]
      have hne : i ≠ pFl + s := by omega
      simp only [hne, ite_false]
      exact hfr i (by omega)
    · unfold evenCopyG; rw [run_append]; simp only [run_cons, run_nil, AG.step]
      by_cases hjs : j = s
      · subst hjs
        simp only [ite_true, hfr (pFl + j) (by omega), hz j (by omega), Bool.false_xor,
          hfr (2 * j) (by omega)]
      · have hne : pFl + j ≠ pFl + s := by omega
        simp only [hne, ite_false]
        exact hval j (by omega)

private theorem oddCCopyG_spec (ctrl Nb n : Nat) (hN : n ≤ Nb) (hctrl : ctrl < Nb ∨ Nb + n ≤ ctrl) :
    ∀ (s : Nat), 2 * s ≤ n → ∀ (σ : Asg) (i : Nat),
    run (oddCCopyG ctrl Nb s) σ i =
      if Nb ≤ i ∧ i < Nb + s then σ i ^^ (σ ctrl && σ (2 * (i - Nb) + 1)) else σ i
  | 0, _, σ, i => by simp [oddCCopyG, run]; omega
  | s + 1, hs, σ, i => by
    unfold oddCCopyG; rw [run_append]; simp only [run_cons, run_nil, AG.step]
    have ih := oddCCopyG_spec ctrl Nb n hN hctrl s (by omega) σ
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

private theorem parseStepFwd_spec (n s p : Nat) (hs : 2 * s + 2 ≤ n) (hp : n ≤ p)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + parsePairSize n → σ i = false) :
    run (parseStepFwd n s p) σ (p + n + 4 + (s + 3)) = splitPred σ n s := by
  have hz' : ∀ i, p ≤ i → i < p + 2 * n + 8 → σ i = false := by
    intro i a b; exact hz i a (by unfold parsePairSize; omega)
  let σ1 := run (evenCopyG s p) σ
  obtain ⟨hfr1, hval1⟩ := evenCopyG_spec n p hp s (by omega) σ (fun j hj => hz' (p + j) (by omega) (by omega))
  -- Evaluate the 4 flag wires after parseStepFlags
  let σ2 := run (parseStepFlags n s p) σ
  have hfl_even : ∀ j, j < s → σ2 (p + j) = σ (2 * j) := by
    intro j hj
    show run (parseStepFlags n s p) σ (p + j) = σ (2 * j)
    unfold parseStepFlags
    rw [run_append, run_append, run_append]
    have h4 : ∀ (τ : Asg), run (if 2 * s + 2 = n then [.x (p + s + 3)] else [.cx (n - 1) (p + s + 3)]) τ (p + j) = τ (p + j) := by
      intro τ; split <;> (simp only [run_cons, run_nil, AG.step, show p + j ≠ p + s + 3 by omega, ite_false])
    have h3 : ∀ (τ : Asg), run (if s = 0 then [.x (p + s + 2)] else [.cx (2 * (s - 1) + 1) (p + s + 2)]) τ (p + j) = τ (p + j) := by
      intro τ; split <;> (simp only [run_cons, run_nil, AG.step, show p + j ≠ p + s + 2 by omega, ite_false])
    rw [h4, h3]
    simp only [run_cons, run_nil, AG.step, show p + j ≠ p + s by omega, show p + j ≠ p + s + 1 by omega, ite_false]
    exact hval1 j hj
  have hfl_d0 : σ2 (p + s) = !(σ (2 * s)) := by
    show run (parseStepFlags n s p) σ (p + s) = !(σ (2 * s))
    unfold parseStepFlags
    rw [run_append, run_append, run_append]
    have h4 : ∀ (τ : Asg), run (if 2 * s + 2 = n then [.x (p + s + 3)] else [.cx (n - 1) (p + s + 3)]) τ (p + s) = τ (p + s) := by
      intro τ; split <;> (simp only [run_cons, run_nil, AG.step, show p + s ≠ p + s + 3 by omega, ite_false])
    have h3 : ∀ (τ : Asg), run (if s = 0 then [.x (p + s + 2)] else [.cx (2 * (s - 1) + 1) (p + s + 2)]) τ (p + s) = τ (p + s) := by
      intro τ; split <;> (simp only [run_cons, run_nil, AG.step, show p + s ≠ p + s + 2 by omega, ite_false])
    rw [h4, h3]
    simp only [run_cons, run_nil, AG.step, show p + s ≠ p + s + 1 by omega, ite_false, ite_true]
    rw [hfr1 (p + s) (by omega), hz' (p + s) (by omega) (by omega), Bool.false_xor,
      hfr1 (2 * s) (by omega)]
  have hfl_d1 : σ2 (p + (s + 1)) = !(σ (2 * s + 1)) := by
    show run (parseStepFlags n s p) σ (p + (s + 1)) = !(σ (2 * s + 1))
    unfold parseStepFlags
    rw [run_append, run_append, run_append]
    have h4 : ∀ (τ : Asg), run (if 2 * s + 2 = n then [.x (p + s + 3)] else [.cx (n - 1) (p + s + 3)]) τ (p + (s + 1)) = τ (p + (s + 1)) := by
      intro τ; split <;> (simp only [run_cons, run_nil, AG.step, show p + (s + 1) ≠ p + s + 3 by omega, ite_false])
    have h3 : ∀ (τ : Asg), run (if s = 0 then [.x (p + s + 2)] else [.cx (2 * (s - 1) + 1) (p + s + 2)]) τ (p + (s + 1)) = τ (p + (s + 1)) := by
      intro τ; split <;> (simp only [run_cons, run_nil, AG.step, show p + (s + 1) ≠ p + s + 2 by omega, ite_false])
    rw [h4, h3, show p + (s + 1) = p + s + 1 by omega]
    simp only [run_cons, run_nil, AG.step, show p + s + 1 ≠ p + s by omega,
      show 2 * s + 1 ≠ p + s by omega, ite_false, ite_true]
    rw [hfr1 (p + s + 1) (by omega), hz' (p + s + 1) (by omega) (by omega), Bool.false_xor,
      hfr1 (2 * s + 1) (by omega)]
  have hfl_cN : σ2 (p + (s + 2)) = (if s = 0 then true else σ (2 * (s - 1) + 1)) := by
    show run (parseStepFlags n s p) σ (p + (s + 2)) = _
    unfold parseStepFlags
    rw [run_append, run_append, run_append]
    have h4 : ∀ (τ : Asg), run (if 2 * s + 2 = n then [.x (p + s + 3)] else [.cx (n - 1) (p + s + 3)]) τ (p + (s + 2)) = τ (p + (s + 2)) := by
      intro τ; split <;> (simp only [run_cons, run_nil, AG.step, show p + (s + 2) ≠ p + s + 3 by omega, ite_false])
    rw [h4, show p + (s + 2) = p + s + 2 by omega]
    by_cases hs0 : s = 0
    · subst hs0
      simp only [↓reduceIte, run_cons, run_nil, AG.step, evenCopyG,
        show p + 0 + 2 ≠ p + 0 by omega, show p + 0 + 2 ≠ p + 0 + 1 by omega, ite_false, ite_true]
      rw [hz' (p + 0 + 2) (by omega) (by omega)]; rfl
    · simp only [hs0, ↓reduceIte, run_cons, run_nil, AG.step,
        show p + s + 2 ≠ p + s by omega, show p + s + 2 ≠ p + s + 1 by omega,
        show 2 * (s - 1) + 1 ≠ p + s by omega, show 2 * (s - 1) + 1 ≠ p + s + 1 by omega,
        ite_false, ite_true]
      rw [hfr1 (p + s + 2) (by omega), hz' (p + s + 2) (by omega) (by omega), Bool.false_xor,
        hfr1 (2 * (s - 1) + 1) (by omega)]
  have hfl_cK : σ2 (p + (s + 3)) = (if 2 * s + 2 = n then true else σ (n - 1)) := by
    show run (parseStepFlags n s p) σ (p + (s + 3)) = _
    unfold parseStepFlags
    rw [run_append]
    rw [show p + (s + 3) = p + s + 3 by omega]
    have hfr_pre : ∀ (i : Nat), (i < n ∨ i = p + s + 3) →
        run (evenCopyG s p ++ [.cx (2 * s) (p + s), .x (p + s), .cx (2 * s + 1) (p + s + 1), .x (p + s + 1)] ++
          (if s = 0 then [.x (p + s + 2)] else [.cx (2 * (s - 1) + 1) (p + s + 2)])) σ i = σ i := by
      intro i hi
      refine run_frame (Q := fun j => p ≤ j ∧ j < p + s + 3) ?_ σ (by omega)
      refine writes_append (writes_append ?_ ?_) ?_
      · exact fun g hg => by have := evenCopyG_writes p s g hg; omega
      · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> simp [AG.tgt] <;> omega
      · split <;> (intro g hg; simp at hg; subst hg; simp [AG.tgt]; omega)
    by_cases hkn : 2 * s + 2 = n
    · simp only [hkn, ↓reduceIte, run_cons, run_nil, AG.step, ite_true]
      rw [hfr_pre (p + s + 3) (Or.inr rfl), hz' (p + s + 3) (by omega) (by omega)]; rfl
    · simp only [hkn, ↓reduceIte, run_cons, run_nil, AG.step, ite_true]
      rw [hfr_pre (p + s + 3) (Or.inr rfl), hz' (p + s + 3) (by omega) (by omega), Bool.false_xor,
        hfr_pre (n - 1) (Or.inl (by omega))]
  have hσ2_and_zero : ∀ i, p + n + 4 ≤ i → i < p + n + 4 + (s + 4) → σ2 i = false := by
    intro i a b
    show run (parseStepFlags n s p) σ i = false
    rw [run_frame (parseStepFlags_writes n s p hs) σ (by omega)]
    exact hz' i (by omega) (by omega)
  -- Now apply andChainAux_eq_decide
  unfold parseStepFwd
  rw [run_append]
  have hand := andChainAux_eq_decide p (p + n + 4) (s + 4) (by omega) (by dsimp only [Out]; omega) σ2 hσ2_and_zero
  rw [show p + n + 4 + (s + 3) = p + n + 4 + (s + 4 - 1) by omega, hand]
  unfold splitPred
  by_cases hsp : (∀ j, j < s → σ (2 * j) = true) ∧ (!σ (2 * s)) = true ∧ (!σ (2 * s + 1)) = true ∧
      (if s = 0 then true else σ (2 * (s - 1) + 1)) = true ∧
      (if 2 * s + 2 = n then true else σ (n - 1)) = true
  · rcases hsp with ⟨h1, h2, h3, h4, h5⟩
    have hL : ∀ j, j < s + 4 → σ2 (p + j) = true := by
      intro j hj
      by_cases hj1 : j < s
      · rw [hfl_even j hj1]; exact h1 j hj1
      · have hcases : j = s ∨ j = s + 1 ∨ j = s + 2 ∨ j = s + 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [hfl_d0]; exact h2
        · rw [hfl_d1]; exact h3
        · rw [hfl_cN]; exact h4
        · rw [hfl_cK]; exact h5
    rw [decide_eq_true hL, decide_eq_true h1, h2, h3, h4, h5]; rfl
  · have hL : ¬ (∀ j, j < s + 4 → σ2 (p + j) = true) := by
      intro hall
      apply hsp
      refine ⟨fun j hj => by rw [← hfl_even j hj]; exact hall j (by omega),
        by rw [← hfl_d0]; exact hall s (by omega),
        by rw [← hfl_d1]; exact hall (s + 1) (by omega),
        by rw [← hfl_cN]; exact hall (s + 2) (by omega),
        by rw [← hfl_cK]; exact hall (s + 3) (by omega)⟩
    rw [decide_eq_false hL]
    symm
    cases h : (decide (∀ j, j < s → σ (2 * j) = true) && !σ (2 * s) && !σ (2 * s + 1) &&
      (if s = 0 then true else σ (2 * (s - 1) + 1)) && (if 2 * s + 2 = n then true else σ (n - 1)))
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hsp ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **PROVED.** Exact reversible specification of one step `parsePairStepG`:
    - restores all input wires `0 .. n - 1` and all workspace wires `p .. p + parsePairSize n - 1`;
    - when `splitPred σ n s = false`, acts as the identity on EVERY wire;
    - when `splitPred σ n s = true`, XORs `true` into `vOut`, `σ (2*j+1)` into `Nb + j` (`j < s`),
      and `σ (2*s+2+i)` into `Kb + i` (`i < n - (2*s+2)`), leaving all other wires unchanged. -/
theorem parsePairStepG_spec (n s Nb Kb vOut p : Nat) (hs : 2 * s + 2 ≤ n)
    (hp : n ≤ p) (hN : n ≤ Nb) (hK : n ≤ Kb) (hvN_in : n ≤ vOut)
    (hNP : Out Nb n p (parsePairSize n)) (hKP : Out Kb n p (parsePairSize n))
    (hNK : Out Nb n Kb n)
    (hvP : vOut < p ∨ p + parsePairSize n ≤ vOut)
    (hvN : vOut < Nb ∨ Nb + n ≤ vOut) (hvK : vOut < Kb ∨ Kb + n ≤ vOut)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + parsePairSize n → σ i = false) :
    run (parsePairStepG n s Nb Kb vOut p) σ = fun i =>
      if i = vOut then σ vOut ^^ splitPred σ n s
      else if Nb ≤ i ∧ i < Nb + s then σ i ^^ (splitPred σ n s && σ (2 * (i - Nb) + 1))
      else if Kb ≤ i ∧ i < Kb + (n - (2 * s + 2)) then
        σ i ^^ (splitPred σ n s && σ (2 * s + 2 + (i - Kb)))
      else σ i := by
  have hP := parseStepFwd_touch n s p hs
  have hv := parseStepFwd_valid n s p hs hp
  have hC : WritesIn (fun i => i = vOut ∨ (Nb ≤ i ∧ i < Nb + s) ∨
      (Kb ≤ i ∧ i < Kb + (n - (2 * s + 2)))) (parseStepCopy n s Nb Kb vOut p) := by
    unfold parseStepCopy
    refine writes_append (writes_append ?_ ?_) ?_
    · intro g hg; simp at hg; subst hg; exact Or.inl rfl
    · exact fun g hg => Or.inr (Or.inl (oddCCopyG_writes _ Nb s g hg))
    · exact fun g hg => Or.inr (Or.inr (ccopyG_writes _ _ Kb _ g hg))
  have hPQ : ∀ i, (i < n ∨ (p ≤ i ∧ i < p + parsePairSize n)) →
      ¬ (i = vOut ∨ (Nb ≤ i ∧ i < Nb + s) ∨ (Kb ≤ i ∧ i < Kb + (n - (2 * s + 2)))) := by
    intro i hi hq
    dsimp only [Out, parsePairSize] at hNP hKP hNK hvP hi
    rcases hi with h | ⟨_, _⟩ <;> rcases hq with rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  obtain ⟨hbenP, hbenQ⟩ := bennett hP hv hC hPQ σ
  have hctrl_val := parseStepFwd_spec n s p hs hp σ hz
  have hfr_fwd : ∀ i, ¬ (p ≤ i ∧ i < p + parsePairSize n) → run (parseStepFwd n s p) σ i = σ i :=
    fun i hi => run_frame (parseStepFwd_writes n s p hs) σ hi
  funext i
  by_cases hiP : i < n ∨ (p ≤ i ∧ i < p + parsePairSize n)
  · have hnotQ := hPQ i hiP
    have hi_ne_v : i ≠ vOut := fun h => hnotQ (Or.inl h)
    have hi_not_N : ¬ (Nb ≤ i ∧ i < Nb + s) := fun h => hnotQ (Or.inr (Or.inl h))
    have hi_not_K : ¬ (Kb ≤ i ∧ i < Kb + (n - (2 * s + 2))) := fun h => hnotQ (Or.inr (Or.inr h))
    simp only [hi_ne_v, hi_not_N, hi_not_K, ite_false]
    exact hbenP i hiP
  · unfold parsePairStepG
    rw [hbenQ i hiP]
    dsimp only [parsePairSize] at hiP
    set σf := run (parseStepFwd n s p) σ
    set ctrl := p + n + 4 + (s + 3)
    have hσf_ctrl : σf ctrl = splitPred σ n s := hctrl_val
    have hfr_σf : ∀ j, ¬ (p ≤ j ∧ j < p + (2 * n + 8)) → σf j = σ j := hfr_fwd
    unfold parseStepCopy
    rw [run_append, run_append]
    dsimp only [Out, parsePairSize] at hNP hKP hNK hvP hvN hvK
    have hcc := ccopyG_spec ctrl (2 * s + 2) Kb (n - (2 * s + 2)) (by omega) (by omega)
      (run (oddCCopyG ctrl Nb s) (run [.cx ctrl vOut] σf)) i
    rw [hcc]
    have hodd := oddCCopyG_spec ctrl Nb n hN (by omega) s (by omega) (run [.cx ctrl vOut] σf)
    have hvstep : ∀ j, run [.cx ctrl vOut] σf j = if j = vOut then σf vOut ^^ σf ctrl else σf j := by
      intro j; by_cases hj : j = vOut <;> simp [hj, run, AG.step]
    by_cases hiv : i = vOut
    · subst hiv
      have h1 : ¬ (Kb ≤ i ∧ i < Kb + (n - (2 * s + 2))) := by omega
      have h2 : ¬ (Nb ≤ i ∧ i < Nb + s) := by omega
      simp only [h1, h2, ite_false, ite_true, hodd i, hvstep i, hσf_ctrl, hfr_σf i (by omega)]
    · by_cases hiN : Nb ≤ i ∧ i < Nb + s
      · have h1 : ¬ (Kb ≤ i ∧ i < Kb + (n - (2 * s + 2))) := by omega
        have h2 : ctrl ≠ vOut := by omega
        have h3 : 2 * (i - Nb) + 1 ≠ vOut := by omega
        simp [hiv, h1, hiN, hodd i, hvstep i, hvstep ctrl, hvstep (2 * (i - Nb) + 1),
          h2, h3, hσf_ctrl, hfr_σf i (by omega), hfr_σf (2 * (i - Nb) + 1) (by omega)]
      · by_cases hiK : Kb ≤ i ∧ i < Kb + (n - (2 * s + 2))
        · have h1 : ¬ (Nb ≤ ctrl ∧ ctrl < Nb + s) := by omega
          have h2 : ¬ (Nb ≤ 2 * s + 2 + (i - Kb) ∧ 2 * s + 2 + (i - Kb) < Nb + s) := by omega
          have h3 : ctrl ≠ vOut := by omega
          have h4 : 2 * s + 2 + (i - Kb) ≠ vOut := by omega
          simp [hiv, hiN, hiK, hodd i, hodd ctrl, hodd (2 * s + 2 + (i - Kb)),
            h1, h2, hvstep i, hvstep ctrl, hvstep (2 * s + 2 + (i - Kb)), h3, h4,
            hσf_ctrl, hfr_σf i (by omega), hfr_σf (2 * s + 2 + (i - Kb)) (by omega)]
        · simp only [hiv, hiN, hiK, ite_false, hodd i, hvstep i, hfr_σf i (by omega)]

/-- **PROVED.** Exact reversible specification of `parsePairG` on any `n`-bit input `x`:
    - If `x = pairBits N k`, then `run (parsePairG n Nb Kb vOut p) σ` sets
      `vOut = true`, `val Nb n = N`, `val Kb n = k`, and restores all input wires `0 .. n - 1`
      and workspace wires `p .. p + parsePairSize n - 1`.
    - If `parsePairBits x = none`, then `run (parsePairG n Nb Kb vOut p) σ = σ` (identity on
      every wire, so `vOut = false`, `val Nb n = 0`, `val Kb n = 0`). -/
theorem parsePairG_spec (x : List Bool) (Nb Kb vOut p : Nat)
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
    let σ' := run (parsePairG x.length Nb Kb vOut p) σ
    (∀ i, i < x.length → σ' i = σ i) ∧
    (∀ i, p ≤ i → i < p + parsePairSize x.length → σ' i = false) ∧
    (∀ N k, x = pairBits N k →
      σ' vOut = true ∧ val σ' Nb x.length = N ∧ val σ' Kb x.length = k) ∧
    (parsePairBits x = none → σ' = σ) := by
  set n := x.length
  have hsp_congr : ∀ (τ1 τ2 : Asg) (s : Nat), 2 * s + 2 ≤ n →
      (∀ i, i < n → τ1 i = τ2 i) → splitPred τ1 n s = splitPred τ2 n s := by
    intro τ1 τ2 s hs h
    unfold splitPred
    have ha : (∀ j, j < s → τ1 (2 * j) = true) ↔ (∀ j, j < s → τ2 (2 * j) = true) :=
      ⟨fun hf j hj => by rw [← h (2 * j) (by omega)]; exact hf j hj,
       fun hf j hj => by rw [h (2 * j) (by omega)]; exact hf j hj⟩
    rw [decide_eq_decide.mpr ha, h (2 * s) (by omega), h (2 * s + 1) (by omega)]
    congr 1
    · congr 1
      by_cases hs0 : s = 0
      · simp [hs0]
      · simp [hs0, h (2 * (s - 1) + 1) (by omega)]
    · by_cases hkn : 2 * s + 2 = n
      · simp [hkn]
      · simp [hkn, h (n - 1) (by omega)]
  have hloop : ∀ (m : Nat), 2 * m ≤ n →
      let τ := run (parsePairLoopG n Nb Kb vOut p m) σ
      (∀ i, i < n → τ i = σ i) ∧
      (∀ i, p ≤ i → i < p + parsePairSize n → τ i = false) ∧
      ((∀ s, s < m → splitPred (asgOfList x) n s = false) → τ = σ) ∧
      (∀ s, s < m → splitPred (asgOfList x) n s = true →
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
      set τm := run (parsePairLoopG n Nb Kb vOut p m) σ
      have hstep := parsePairStepG_spec n m Nb Kb vOut p (by omega) hp hN hK hvN_in hNP hKP hNK
        hvP hvN hvK τm hzp_m
      have hsp_m : splitPred τm n m = splitPred (asgOfList x) n m :=
        hsp_congr τm (asgOfList x) m (by omega) (fun i hi => by rw [hin_m i hi, hin i hi])
      have hrun_eq : run (parsePairLoopG n Nb Kb vOut p (m + 1)) σ = run (parsePairStepG n m Nb Kb vOut p) τm := by
        simp [parsePairLoopG, run_append, τm]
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
        have hm_f : splitPred (asgOfList x) n m = false := hall m (Nat.lt_succ_self m)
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
          have hprev : ∀ s', s' < s → splitPred (asgOfList x) n s' = false := by
            intro s' hs'
            cases h : splitPred (asgOfList x) n s'
            · rfl
            · exfalso; have := splitPred_unique h hsp_s; omega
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
          have hm_f : splitPred (asgOfList x) n m = false := by
            cases h : splitPred (asgOfList x) n m
            · rfl
            · exfalso; have := splitPred_unique hsp_s h; omega
          have hτm := hsome_m s hslt hsp_s
          funext i
          simp only [hm_f, Bool.xor_false, Bool.false_and]
          rw [show (if i = vOut then τm vOut else if Nb ≤ i ∧ i < Nb + m then τm i
              else if Kb ≤ i ∧ i < Kb + (n - (2 * m + 2)) then τm i else τm i) = τm i by
            by_cases h1 : i = vOut
            · subst h1; simp
            · simp only [h1, ite_false]; by_cases h2 : Nb ≤ i ∧ i < Nb + m <;> simp [h2], hτm]
  obtain ⟨hIn, hP, hNone, hSome⟩ := hloop (n / 2) (by omega)
  dsimp only [parsePairG]
  refine ⟨hIn, hP, ?_, ?_⟩
  · intro N k hx
    have hpb := pairBits_splitPred N k
    rw [← hx] at hpb
    rcases hpb with ⟨hlen, hsp, hodd, hvalK⟩
    set s := (encodeNatBits N).length
    have hs_lt : s < n / 2 := by omega
    have hσ' := hSome s hs_lt hsp
    dsimp only [Out] at hNK
    refine ⟨?_, ?_, ?_⟩
    · rw [hσ']; simp
    · have hNlt : N < 2 ^ n := by
        have h1 : N < 2 ^ s := by rw [← hodd]; exact oddVal_lt_pow _ s
        have h2 : 2 ^ s ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.lt_of_lt_of_le h1 h2
      rw [val_natBit n Nb N _ (fun t ht => by
        rw [hσ']
        have hne_v : Nb + t ≠ vOut := by omega
        simp only [hne_v, ite_false]
        by_cases hts : t < s
        · have h1 : Nb ≤ Nb + t ∧ Nb + t < Nb + s := by omega
          simp [h1, hin (2 * t + 1) (by omega), ← hodd, natBit_oddVal (asgOfList x) s t hts]
        · have h1 : ¬ (Nb ≤ Nb + t ∧ Nb + t < Nb + s) := by omega
          have h2 : ¬ (Kb ≤ Nb + t ∧ Nb + t < Kb + (n - (2 * s + 2))) := by omega
          simp only [h1, h2, ite_false, hzN (Nb + t) (by omega) (by omega)]
          have hNlt_s : N < 2 ^ s := by rw [← hodd]; exact oddVal_lt_pow _ s
          have hpow : 2 ^ s ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
          unfold natBit
          rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hNlt_s hpow)]; rfl), Nat.mod_eq_of_lt hNlt]
    · have hklt : k < 2 ^ n := by
        have h1 : k < 2 ^ (n - (2 * s + 2)) := by rw [← hvalK]; exact val_lt _ _ _
        have h2 : 2 ^ (n - (2 * s + 2)) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.lt_of_lt_of_le h1 h2
      rw [val_natBit n Kb k _ (fun t ht => by
        rw [hσ']
        have hne_v : Kb + t ≠ vOut := by omega
        have hnotN : ¬ (Nb ≤ Kb + t ∧ Kb + t < Nb + s) := by omega
        simp only [hne_v, hnotN, ite_false]
        by_cases htk : t < n - (2 * s + 2)
        · have h1 : Kb ≤ Kb + t ∧ Kb + t < Kb + (n - (2 * s + 2)) := by omega
          simp only [h1, and_self, ite_true, show Kb + t - Kb = t by omega]
          rw [hin (2 * s + 2 + t) (by omega), ← hvalK,
            natBit_val (asgOfList x) (2 * s + 2) (x.length - (2 * s + 2)) t htk]
        · have h1 : ¬ (Kb ≤ Kb + t ∧ Kb + t < Kb + (n - (2 * s + 2))) := by omega
          simp only [h1, ite_false, hzK (Kb + t) (by omega) (by omega)]
          have hklt_d : k < 2 ^ (n - (2 * s + 2)) := by rw [← hvalK]; exact val_lt _ _ _
          have hpow : 2 ^ (n - (2 * s + 2)) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
          unfold natBit
          rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hklt_d hpow)]; rfl), Nat.mod_eq_of_lt hklt]
  · intro hnone
    apply hNone
    intro s hs
    cases h : splitPred (asgOfList x) n s
    · rfl
    · exfalso
      have hpb := eq_pairBits_of_splitPred (by omega) h
      have hsome := (parsePairBits_eq_some_iff x _ _).mpr hpb
      rw [hsome] at hnone
      cases hnone

end PvsBQP.Stage4.ParseAG
