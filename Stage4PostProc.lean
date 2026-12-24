import Stage4PolySize

/-!
# Stage 4 Step 3C (part 1): Canonical `pairBits` parser, `H`-free post-processing bridge,
and reversible `AG` divisor-verification circuits

This file builds three core pieces toward `ReversiblePostProcOpen`:

## Proved here (zero `sorry`, standard axioms only)

### 1. Canonical `pairBits` parser (`parsePairBits`)
* `decodeNatBits` — inverse of `encodeNatBits` (`UniformPvsBQP.lean`).
* `encodeNatBits_noTrailingFalse` — canonical binary encoding has no trailing `false`.
* `decodeNatBits_encodeNatBits` — `decodeNatBits (encodeNatBits n) = n`.
* `encodeNatBits_decodeNatBits` — any bit-list with no trailing `false` equals
  `encodeNatBits (decodeNatBits bs)`.
* `parsePairBits_eq_some_iff` — `parsePairBits x = some (N, k) ↔ x = pairBits N k`.
* `pairBits_inj` — `pairBits` is injective.
* `pairBits_bounds` — `x = pairBits N k` implies `N < 2 ^ (x.length / 2)` and `k < 2 ^ x.length`.

### 2. General `H`-free Quantum Post-Processing Bridge
* `evalQGates_hfree` — any `HFree` gate list acts by amplitude pullback without changing
  `hadamards`.
* `sumOver_pullback` — `sumOver m (fun bs => f (pullback gs bs)) = sumOver m f`.
* `acceptWeight_hfree_postproc` — for any `st : QState m`, any `HFree` post-processing
  circuit `gsPost` computing `P : Bits m → Bool` onto wire `out`,
  `acceptWeight (evalQGates gsPost st) out = sumOver m (fun bs => if P bs then (st.amp bs).natAbs ^ 2 else 0)`.
* `accepts_hfree_postproc` / `rejects_hfree_postproc` — direct bridge from Born-rule
  success weight to `PvsBQP.accepts` / `PvsBQP.rejects`.
* `rejects_of_sound_postproc` — zero false-positive error (`P bs = false` everywhere ⇒
  `acceptWeight = 0` ⇒ `rejects`).

### 3. Reversible `AG` sub-circuits for `FactoringLang`
* `andChainAux` — reversible `n`-way AND chain (`O(n)` gates, `O(n)` ancillas) with exact spec,
  `Valid`, `WritesIn`, `Touch`, and linear length `length_andChainAux`.
* `isZeroG` — clean-ancilla reversible `n`-bit zero test (`val σ A n = 0`), built from
  `notG` + `andChainAux` (`≤ 4 * n + 1` gates), with exact spec `isZeroG_spec`.
* `evenFactor_sound` — if `N % 2 = 0 ∧ 4 ≤ N ∧ 2 ≤ k`, then `2` witnesses
  `FactoringLang (pairBits N k)`.
* `divisorWitness_sound` — if `2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0`, then `g` witnesses
  `FactoringLang (pairBits N k)`.

Nothing here claims `P = BQP` or closes `FactoringInUniformBQPOpen` yet.
-/

namespace PvsBQP
namespace Stage4
namespace PostProc

open Stage4.Arith Stage4.PolySize

/-! ## 1. Canonical `pairBits` parser -/

/-- Decode LSB-first bit list to `Nat`. -/
def decodeNatBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNatBits bs

/-- Predicate: a bit list has no trailing `false` (the canonical image of `encodeNatBits`). -/
def NoTrailingFalse : List Bool → Bool
  | [] => true
  | [b] => b
  | _ :: b2 :: rest => NoTrailingFalse (b2 :: rest)

private theorem encodeNatBitsAux_eq_of_gt : ∀ (fuel n : Nat), n < fuel →
    encodeNatBitsAux fuel n = encodeNatBitsAux (n + 1) n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, 0, _ => rfl
  | fuel + 1, n + 1, h => by
    have hne : ((n + 1 == 0) = false) := rfl
    show (if (n + 1 == 0) then [] else ((n + 1) % 2 == 1) :: encodeNatBitsAux fuel ((n + 1) / 2)) =
         (if (n + 1 == 0) then [] else ((n + 1) % 2 == 1) :: encodeNatBitsAux (n + 1) ((n + 1) / 2))
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    congr 1
    have hlt1 : (n + 1) / 2 < fuel := by omega
    have hlt2 : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
    rw [encodeNatBitsAux_eq_of_gt fuel ((n + 1) / 2) hlt1,
        encodeNatBitsAux_eq_of_gt (n + 1) ((n + 1) / 2) hlt2]

theorem encodeNatBits_zero : encodeNatBits 0 = [] := rfl

theorem encodeNatBits_pos (n : Nat) (hn : 0 < n) :
    encodeNatBits n = (n % 2 == 1) :: encodeNatBits (n / 2) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    have hne : ((m + 1 == 0) = false) := rfl
    unfold encodeNatBits
    show (if (m + 1 == 0) then [] else ((m + 1) % 2 == 1) :: encodeNatBitsAux (m + 1) ((m + 1) / 2)) = _
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    congr 1
    exact encodeNatBitsAux_eq_of_gt (m + 1) ((m + 1) / 2)
      (Nat.div_lt_self (Nat.succ_pos m) (by decide))

theorem decodeNatBits_encodeNatBits : ∀ n : Nat, decodeNatBits (encodeNatBits n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      rw [encodeNatBits_pos (m + 1) (Nat.succ_pos m), decodeNatBits,
          ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))]
      have hmod : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one (m + 1)
      rcases hmod with h | h <;> simp [h] <;> omega

theorem encodeNatBits_noTrailingFalse : ∀ n : Nat, NoTrailingFalse (encodeNatBits n) = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      rw [encodeNatBits_pos (m + 1) (Nat.succ_pos m)]
      by_cases h1 : (m + 1) / 2 = 0
      · have hm : m = 0 := by omega
        subst hm; rfl
      · have hpos : 0 < (m + 1) / 2 := Nat.pos_of_ne_zero h1
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
        have hih := ih ((m + 1) / 2) hlt
        rw [encodeNatBits_pos ((m + 1) / 2) hpos] at hih ⊢
        simpa [NoTrailingFalse] using hih

theorem decodeNatBits_eq_zero_of_canonical : ∀ bs : List Bool,
    NoTrailingFalse bs = true → decodeNatBits bs = 0 → bs = []
  | [], _, _ => rfl
  | [false], hc, _ => by simp [NoTrailingFalse] at hc
  | [true], _, hd => by simp [decodeNatBits] at hd
  | b1 :: b2 :: rest, hc, hd => by
    change (if b1 then 1 else 0) + 2 * decodeNatBits (b2 :: rest) = 0 at hd
    have hd2 : decodeNatBits (b2 :: rest) = 0 := by cases b1 <;> simp at hd <;> omega
    have hc2 : NoTrailingFalse (b2 :: rest) = true := hc
    have := decodeNatBits_eq_zero_of_canonical (b2 :: rest) hc2 hd2
    contradiction

theorem encodeNatBits_decodeNatBits : ∀ bs : List Bool,
    NoTrailingFalse bs = true → encodeNatBits (decodeNatBits bs) = bs
  | [], _ => rfl
  | [b], hc => by
    cases b
    · simp [NoTrailingFalse] at hc
    · rfl
  | b1 :: b2 :: rest, hc => by
    have hc2 : NoTrailingFalse (b2 :: rest) = true := hc
    have hne : decodeNatBits (b2 :: rest) ≠ 0 := by
      intro h0
      have := decodeNatBits_eq_zero_of_canonical (b2 :: rest) hc2 h0
      contradiction
    have hdef : decodeNatBits (b1 :: b2 :: rest) = (if b1 then 1 else 0) + 2 * decodeNatBits (b2 :: rest) := rfl
    have hpos : 0 < decodeNatBits (b1 :: b2 :: rest) := by
      rw [hdef]; cases b1 <;> simp <;> omega
    rw [encodeNatBits_pos _ hpos]
    have hdiv : decodeNatBits (b1 :: b2 :: rest) / 2 = decodeNatBits (b2 :: rest) := by
      rw [hdef]; cases b1 <;> simp <;> omega
    have hmod : (decodeNatBits (b1 :: b2 :: rest) % 2 == 1) = b1 := by
      rw [hdef]; cases b1 <;> simp [Nat.add_mul_mod_self_left]
    rw [hmod, hdiv, encodeNatBits_decodeNatBits (b2 :: rest) hc2]

/-- Parse the `true`-tagged prefix `(encodeNatBits N).flatMap (fun b => [true, b]) ++ [false, false]`
    followed by the raw `encodeNatBits k` suffix. -/
def parsePairPrefix : List Bool → Option (List Bool × List Bool)
  | true :: b :: rest =>
    match parsePairPrefix rest with
    | some (nBits, kBits) => some (b :: nBits, kBits)
    | none => none
  | false :: false :: kBits => some ([], kBits)
  | _ => none

/-- Canonical parser for `pairBits N k`: returns `some (N, k)` iff `x = pairBits N k`. -/
def parsePairBits (x : List Bool) : Option (Nat × Nat) :=
  match parsePairPrefix x with
  | some (nBits, kBits) =>
    if NoTrailingFalse nBits && NoTrailingFalse kBits then
      some (decodeNatBits nBits, decodeNatBits kBits)
    else none
  | none => none

private theorem parsePairPrefix_sound : ∀ (x nBits kBits : List Bool),
    parsePairPrefix x = some (nBits, kBits) →
    x = nBits.flatMap (fun b => [true, b]) ++ [false, false] ++ kBits
  | [], _, _, h => by simp [parsePairPrefix] at h
  | [b], _, _, h => by cases b <;> simp [parsePairPrefix] at h
  | false :: true :: _, _, _, h => by simp [parsePairPrefix] at h
  | false :: false :: rest, nBits, kBits, h => by
    simp only [parsePairPrefix, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | true :: b :: rest, nBits, kBits, h => by
    simp only [parsePairPrefix] at h
    cases hp : parsePairPrefix rest with
    | none => rw [hp] at h; contradiction
    | some p =>
      rw [hp] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := parsePairPrefix_sound rest p.1 p.2 hp
      simp [ih]

private theorem parsePairPrefix_complete : ∀ (nBits kBits : List Bool),
    parsePairPrefix (nBits.flatMap (fun b => [true, b]) ++ [false, false] ++ kBits) =
      some (nBits, kBits)
  | [], kBits => rfl
  | b :: nBits, kBits => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, parsePairPrefix]
    rw [parsePairPrefix_complete nBits kBits]

/-- **PROVED.** Exact round-trip characterization of `pairBits`:
    `parsePairBits x = some (N, k) ↔ x = pairBits N k`. -/
theorem parsePairBits_eq_some_iff (x : List Bool) (N k : Nat) :
    parsePairBits x = some (N, k) ↔ x = pairBits N k := by
  constructor
  · intro h
    unfold parsePairBits at h
    cases hp : parsePairPrefix x with
    | none => rw [hp] at h; contradiction
    | some p =>
      rw [hp] at h
      rcases p with ⟨nBits, kBits⟩
      cases hc1 : NoTrailingFalse nBits <;> cases hc2 : NoTrailingFalse kBits
      · simp [hc1, hc2] at h
      · simp [hc1, hc2] at h
      · simp [hc1, hc2] at h
      · simp [hc1, hc2] at h
        rcases h with ⟨rfl, rfl⟩
        unfold pairBits
        rw [encodeNatBits_decodeNatBits nBits hc1, encodeNatBits_decodeNatBits kBits hc2]
        exact parsePairPrefix_sound x nBits kBits hp
  · intro hx
    subst hx
    unfold parsePairBits pairBits
    rw [parsePairPrefix_complete]
    dsimp only
    rw [encodeNatBits_noTrailingFalse, encodeNatBits_noTrailingFalse]
    simp [decodeNatBits_encodeNatBits]

theorem pairBits_inj {N1 k1 N2 k2 : Nat} (h : pairBits N1 k1 = pairBits N2 k2) :
    N1 = N2 ∧ k1 = k2 := by
  have h1 : parsePairBits (pairBits N1 k1) = some (N1, k1) :=
    (parsePairBits_eq_some_iff (pairBits N1 k1) N1 k1).mpr rfl
  have h2 : parsePairBits (pairBits N1 k1) = some (N2, k2) :=
    (parsePairBits_eq_some_iff (pairBits N1 k1) N2 k2).mpr h
  rw [h1] at h2
  injection h2 with hpair
  exact Prod.mk.inj hpair

theorem decodeNatBits_lt_two_pow : ∀ bs : List Bool, decodeNatBits bs < 2 ^ bs.length
  | [] => by simp [decodeNatBits]
  | b :: bs => by
    simp only [decodeNatBits, List.length_cons]
    have ih := decodeNatBits_lt_two_pow bs
    rw [Nat.pow_succ]
    cases b <;> simp <;> omega

private theorem length_flatMap_pair : ∀ bs : List Bool,
    (bs.flatMap (fun b => [true, b])).length = 2 * bs.length
  | [] => rfl
  | b :: bs => by simp [length_flatMap_pair bs]; omega

/-- **PROVED.** Bit-width bounds for `pairBits N k`: `N < 2 ^ (x.length / 2)` and
    `k < 2 ^ x.length`. -/
theorem pairBits_bounds {x : List Bool} {N k : Nat} (h : x = pairBits N k) :
    N < 2 ^ (x.length / 2) ∧ k < 2 ^ x.length := by
  subst h
  unfold pairBits
  have hlen : ((encodeNatBits N).flatMap (fun b => [true, b]) ++ [false, false] ++ encodeNatBits k).length =
      2 * (encodeNatBits N).length + 2 + (encodeNatBits k).length := by
    simp only [List.length_append, List.length_cons, List.length_nil, length_flatMap_pair]
  rw [hlen]
  have hN := decodeNatBits_lt_two_pow (encodeNatBits N)
  rw [decodeNatBits_encodeNatBits] at hN
  have hk := decodeNatBits_lt_two_pow (encodeNatBits k)
  rw [decodeNatBits_encodeNatBits] at hk
  refine ⟨Nat.lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by omega)),
          Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-! ## 2. General `H`-free Quantum Post-Processing Bridge -/

theorem forward_pullback {m : Nat} : ∀ (gs : List (QGate m)) (bs : Bits m),
    forward gs (pullback gs bs) = bs
  | [], _ => rfl
  | g :: gs, bs => by
    show forward gs (gbit g (gbit g (pullback gs bs))) = bs
    rw [gbit_invol, forward_pullback gs]

theorem evalQGates_hfree {m : Nat} : ∀ (gs : List (QGate m)), HFree gs → ∀ st : QState m,
    evalQGates gs st = ⟨fun bs => st.amp (pullback gs bs), st.hadamards⟩
  | [], _, st => rfl
  | g :: gs, hH, st => by
    have hg : isH g = false := hH g List.mem_cons_self
    have hgs : HFree gs := fun g' h' => hH g' (List.mem_cons_of_mem _ h')
    show evalQGates gs (applyQGate g st) = _
    rw [applyQGate_perm g hg, evalQGates_hfree gs hgs]
    rfl

theorem sumOver_congr {m : Nat} {f g : Bits m → Nat} (h : ∀ bs, f bs = g bs) :
    sumOver m f = sumOver m g := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
    simp only [sumOver]
    rw [ih (fun bs => h (.cons false bs)), ih (fun bs => h (.cons true bs))]

private theorem sumOver_add {m : Nat} (a b : Bits m → Nat) :
    sumOver m a + sumOver m b = sumOver m (fun bs => a bs + b bs) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOver]
    rw [← ih, ← ih]; omega

private theorem sumOver_flip : ∀ {m : Nat} (t : Fin m) (f : Bits m → Nat),
    sumOver m (fun bs => f (bs.flip t)) = sumOver m f
  | 0, t, _ => Fin.elim0 t
  | m + 1, ⟨0, _⟩, f => by
    simp only [sumOver, Bits.flip, Bits.set, Bits.get]
    exact Nat.add_comm _ _
  | m + 1, ⟨t + 1, ht⟩, f => by
    simp only [sumOver]
    have h0 : ∀ bs : Bits m, f (Bits.flip (.cons false bs) ⟨t + 1, ht⟩) =
        f (.cons false (bs.flip ⟨t, Nat.lt_of_succ_lt_succ ht⟩)) := fun _ => rfl
    have h1 : ∀ bs : Bits m, f (Bits.flip (.cons true bs) ⟨t + 1, ht⟩) =
        f (.cons true (bs.flip ⟨t, Nat.lt_of_succ_lt_succ ht⟩)) := fun _ => rfl
    rw [sumOver_congr h0, sumOver_congr h1,
        sumOver_flip ⟨t, Nat.lt_of_succ_lt_succ ht⟩ (fun bs => f (.cons false bs)),
        sumOver_flip ⟨t, Nat.lt_of_succ_lt_succ ht⟩ (fun bs => f (.cons true bs))]

private theorem sumOver_cnot : ∀ {m : Nat} (c t : Fin m) (_h : c ≠ t) (f : Bits m → Nat),
    sumOver m (fun bs => f (if bs.get c then bs.flip t else bs)) = sumOver m f
  | 0, c, _, _, _ => Fin.elim0 c
  | m + 1, ⟨0, _⟩, ⟨0, _⟩, h, _ => absurd rfl h
  | m + 1, ⟨0, _⟩, ⟨t + 1, ht⟩, _, f => by
    simp only [sumOver, Bits.get, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (sumOver m (fun bs => f (.cons false bs)) + ·)
      (sumOver_flip ⟨t, Nat.lt_of_succ_lt_succ ht⟩ (fun bs => f (.cons true bs)))
  | m + 1, ⟨c + 1, hc⟩, ⟨0, _⟩, _, f => by
    simp only [sumOver, Bits.get]
    rw [sumOver_add, sumOver_congr (g := fun bs => f (.cons false bs) + f (.cons true bs)) (fun bs => by
      cases bs.get ⟨c, Nat.lt_of_succ_lt_succ hc⟩
      · rfl
      · exact Nat.add_comm _ _), ← sumOver_add]
  | m + 1, ⟨c + 1, hc⟩, ⟨t + 1, ht⟩, h, f => by
    simp only [sumOver]
    have hne : (⟨c, Nat.lt_of_succ_lt_succ hc⟩ : Fin m) ≠ ⟨t, Nat.lt_of_succ_lt_succ ht⟩ := by
      intro e; apply h; exact Fin.ext (congrArg (·.val + 1) e)
    have h0 : ∀ bs : Bits m,
        f (if Bits.get (.cons false bs) ⟨c + 1, hc⟩ then Bits.flip (.cons false bs) ⟨t + 1, ht⟩
           else .cons false bs) =
        f (.cons false (if bs.get ⟨c, Nat.lt_of_succ_lt_succ hc⟩
                        then bs.flip ⟨t, Nat.lt_of_succ_lt_succ ht⟩ else bs)) := fun bs => by
      cases hget : bs.get ⟨c, Nat.lt_of_succ_lt_succ hc⟩ <;> simp [Bits.get, hget] <;> rfl
    have h1 : ∀ bs : Bits m,
        f (if Bits.get (.cons true bs) ⟨c + 1, hc⟩ then Bits.flip (.cons true bs) ⟨t + 1, ht⟩
           else .cons true bs) =
        f (.cons true (if bs.get ⟨c, Nat.lt_of_succ_lt_succ hc⟩
                       then bs.flip ⟨t, Nat.lt_of_succ_lt_succ ht⟩ else bs)) := fun bs => by
      cases hget : bs.get ⟨c, Nat.lt_of_succ_lt_succ hc⟩ <;> simp [Bits.get, hget] <;> rfl
    rw [sumOver_congr h0, sumOver_congr h1]
    rw [sumOver_cnot ⟨c, Nat.lt_of_succ_lt_succ hc⟩ ⟨t, Nat.lt_of_succ_lt_succ ht⟩ hne
          (fun bs => f (.cons false bs)),
        sumOver_cnot ⟨c, Nat.lt_of_succ_lt_succ hc⟩ ⟨t, Nat.lt_of_succ_lt_succ ht⟩ hne
          (fun bs => f (.cons true bs))]

private theorem sumOver_toffoli : ∀ {m : Nat} (c1 c2 t : Fin m) (_h1 : c1 ≠ t) (_h2 : c2 ≠ t)
    (f : Bits m → Nat), sumOver m (fun bs => f (toffoliBit c1 c2 t bs)) = sumOver m f
  | 0, c1, _, _, _, _, _ => Fin.elim0 c1
  | m + 1, ⟨0, _⟩, _, ⟨0, _⟩, h1, _, _ => absurd rfl h1
  | m + 1, _, ⟨0, _⟩, ⟨0, _⟩, _, h2, _ => absurd rfl h2
  | m + 1, ⟨0, _⟩, ⟨0, _⟩, ⟨t + 1, ht⟩, _, _, f => by
    simp only [sumOver, toffoliBit, Bits.get, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (sumOver m (fun bs => f (.cons false bs)) + ·)
      (sumOver_flip ⟨t, Nat.lt_of_succ_lt_succ ht⟩ (fun bs => f (.cons true bs)))
  | m + 1, ⟨0, _⟩, ⟨c2 + 1, hc2⟩, ⟨t + 1, ht⟩, _, h2, f => by
    simp only [sumOver, toffoliBit, Bits.get, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    have hne : (⟨c2, Nat.lt_of_succ_lt_succ hc2⟩ : Fin m) ≠ ⟨t, Nat.lt_of_succ_lt_succ ht⟩ := by
      intro e; apply h2; exact Fin.ext (congrArg (·.val + 1) e)
    have h1 : ∀ bs : Bits m,
        f (if bs.get ⟨c2, Nat.lt_of_succ_lt_succ hc2⟩ then Bits.flip (.cons true bs) ⟨t + 1, ht⟩
           else .cons true bs) =
        f (.cons true (if bs.get ⟨c2, Nat.lt_of_succ_lt_succ hc2⟩
                       then bs.flip ⟨t, Nat.lt_of_succ_lt_succ ht⟩ else bs)) := fun bs => by
      cases hget : bs.get ⟨c2, Nat.lt_of_succ_lt_succ hc2⟩ <;> simp <;> rfl
    rw [sumOver_congr h1]
    exact congrArg (sumOver m (fun bs => f (.cons false bs)) + ·)
      (sumOver_cnot ⟨c2, Nat.lt_of_succ_lt_succ hc2⟩ ⟨t, Nat.lt_of_succ_lt_succ ht⟩ hne
        (fun bs => f (.cons true bs)))
  | m + 1, ⟨c1 + 1, hc1⟩, ⟨0, _⟩, ⟨t + 1, ht⟩, h1, _, f => by
    simp only [sumOver, toffoliBit, Bits.get, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    have hne : (⟨c1, Nat.lt_of_succ_lt_succ hc1⟩ : Fin m) ≠ ⟨t, Nat.lt_of_succ_lt_succ ht⟩ := by
      intro e; apply h1; exact Fin.ext (congrArg (·.val + 1) e)
    have h1' : ∀ bs : Bits m,
        f (if bs.get ⟨c1, Nat.lt_of_succ_lt_succ hc1⟩ then Bits.flip (.cons true bs) ⟨t + 1, ht⟩
           else .cons true bs) =
        f (.cons true (if bs.get ⟨c1, Nat.lt_of_succ_lt_succ hc1⟩
                       then bs.flip ⟨t, Nat.lt_of_succ_lt_succ ht⟩ else bs)) := fun bs => by
      cases hget : bs.get ⟨c1, Nat.lt_of_succ_lt_succ hc1⟩ <;> simp <;> rfl
    rw [sumOver_congr h1']
    exact congrArg (sumOver m (fun bs => f (.cons false bs)) + ·)
      (sumOver_cnot ⟨c1, Nat.lt_of_succ_lt_succ hc1⟩ ⟨t, Nat.lt_of_succ_lt_succ ht⟩ hne
        (fun bs => f (.cons true bs)))
  | m + 1, ⟨c1 + 1, hc1⟩, ⟨c2 + 1, hc2⟩, ⟨0, _⟩, _, _, f => by
    simp only [sumOver, toffoliBit, Bits.get]
    rw [sumOver_add, sumOver_congr (g := fun bs => f (.cons false bs) + f (.cons true bs)) (fun bs => by
      cases bs.get ⟨c1, Nat.lt_of_succ_lt_succ hc1⟩ <;>
      cases bs.get ⟨c2, Nat.lt_of_succ_lt_succ hc2⟩
      · rfl
      · rfl
      · rfl
      · exact Nat.add_comm _ _), ← sumOver_add]
  | m + 1, ⟨c1 + 1, hc1⟩, ⟨c2 + 1, hc2⟩, ⟨t + 1, ht⟩, h1, h2, f => by
    simp only [sumOver]
    have hne1 : (⟨c1, Nat.lt_of_succ_lt_succ hc1⟩ : Fin m) ≠ ⟨t, Nat.lt_of_succ_lt_succ ht⟩ := by
      intro e; apply h1; exact Fin.ext (congrArg (·.val + 1) e)
    have hne2 : (⟨c2, Nat.lt_of_succ_lt_succ hc2⟩ : Fin m) ≠ ⟨t, Nat.lt_of_succ_lt_succ ht⟩ := by
      intro e; apply h2; exact Fin.ext (congrArg (·.val + 1) e)
    have h0 : ∀ bs : Bits m,
        f (toffoliBit ⟨c1 + 1, hc1⟩ ⟨c2 + 1, hc2⟩ ⟨t + 1, ht⟩ (.cons false bs)) =
        f (.cons false (toffoliBit ⟨c1, Nat.lt_of_succ_lt_succ hc1⟩ ⟨c2, Nat.lt_of_succ_lt_succ hc2⟩
          ⟨t, Nat.lt_of_succ_lt_succ ht⟩ bs)) := fun bs => by
      unfold toffoliBit
      cases h1' : bs.get ⟨c1, Nat.lt_of_succ_lt_succ hc1⟩ <;>
      cases h2' : bs.get ⟨c2, Nat.lt_of_succ_lt_succ hc2⟩ <;>
      simp [Bits.get, h1', h2'] <;> rfl
    have h1'' : ∀ bs : Bits m,
        f (toffoliBit ⟨c1 + 1, hc1⟩ ⟨c2 + 1, hc2⟩ ⟨t + 1, ht⟩ (.cons true bs)) =
        f (.cons true (toffoliBit ⟨c1, Nat.lt_of_succ_lt_succ hc1⟩ ⟨c2, Nat.lt_of_succ_lt_succ hc2⟩
          ⟨t, Nat.lt_of_succ_lt_succ ht⟩ bs)) := fun bs => by
      unfold toffoliBit
      cases h1' : bs.get ⟨c1, Nat.lt_of_succ_lt_succ hc1⟩ <;>
      cases h2' : bs.get ⟨c2, Nat.lt_of_succ_lt_succ hc2⟩ <;>
      simp [Bits.get, h1', h2'] <;> rfl
    rw [sumOver_congr h0, sumOver_congr h1'']
    rw [sumOver_toffoli ⟨c1, Nat.lt_of_succ_lt_succ hc1⟩ ⟨c2, Nat.lt_of_succ_lt_succ hc2⟩
          ⟨t, Nat.lt_of_succ_lt_succ ht⟩ hne1 hne2 (fun bs => f (.cons false bs)),
        sumOver_toffoli ⟨c1, Nat.lt_of_succ_lt_succ hc1⟩ ⟨c2, Nat.lt_of_succ_lt_succ hc2⟩
          ⟨t, Nat.lt_of_succ_lt_succ ht⟩ hne1 hne2 (fun bs => f (.cons true bs))]

theorem sumOver_gbit {m : Nat} (g : QGate m) (f : Bits m → Nat) :
    sumOver m (fun bs => f (gbit g bs)) = sumOver m f := by
  cases g with
  | x t => exact sumOver_flip t f
  | cnot c t h => exact sumOver_cnot c t h f
  | toffoli c1 c2 t h1 h2 => exact sumOver_toffoli c1 c2 t h1 h2 f
  | h _ => rfl

theorem sumOver_pullback {m : Nat} : ∀ (gs : List (QGate m)) (f : Bits m → Nat),
    sumOver m (fun bs => f (pullback gs bs)) = sumOver m f
  | [], _ => rfl
  | g :: gs, f => by
    show sumOver m (fun bs => f (gbit g (pullback gs bs))) = sumOver m f
    rw [sumOver_pullback gs (fun x => f (gbit g x)), sumOver_gbit g f]

/-- **PROVED.** Exact acceptance-weight formula for `H`-free reversible post-processing:
    running any `H`-free circuit `gsPost` that writes `P bs` onto wire `out` yields
    `acceptWeight = ∑_{P bs = true} |st.amp bs|^2`. -/
theorem acceptWeight_hfree_postproc {m : Nat} (gsPost : List (QGate m)) (hH : HFree gsPost)
    (st : QState m) (out : Fin m) (P : Bits m → Bool)
    (hspec : ∀ bs, (forward gsPost bs).get out = P bs) :
    acceptWeight (evalQGates gsPost st) out =
      sumOver m (fun bs => if P bs then (st.amp bs).natAbs ^ 2 else 0) := by
  rw [evalQGates_hfree gsPost hH st]
  unfold acceptWeight
  have hrew : ∀ bs : Bits m,
      (if bs.get out then (st.amp (pullback gsPost bs)).natAbs ^ 2 else 0) =
      (if P (pullback gsPost bs) then (st.amp (pullback gsPost bs)).natAbs ^ 2 else 0) := by
    intro bs
    rw [← hspec (pullback gsPost bs), forward_pullback]
  rw [sumOver_congr hrew]
  exact sumOver_pullback gsPost (fun bs => if P bs then (st.amp bs).natAbs ^ 2 else 0)

/-- **PROVED.** `PvsBQP.accepts` from an `H`-free post-processor with Born-rule weight `≥ 2/3`. -/
theorem accepts_hfree_postproc {m : Nat} (gsPost : List (QGate m)) (hH : HFree gsPost)
    (st : QState m) (out : Fin m) (P : Bits m → Bool)
    (hspec : ∀ bs, (forward gsPost bs).get out = P bs)
    (hw : 3 * sumOver m (fun bs => if P bs then (st.amp bs).natAbs ^ 2 else 0) ≥
          2 * 2 ^ st.hadamards) :
    accepts (evalQGates gsPost st) out := by
  unfold accepts
  rw [acceptWeight_hfree_postproc gsPost hH st out P hspec, evalQGates_hfree gsPost hH st]
  exact hw

/-- **PROVED.** `PvsBQP.rejects` from an `H`-free post-processor with Born-rule weight `≤ 1/3`. -/
theorem rejects_hfree_postproc {m : Nat} (gsPost : List (QGate m)) (hH : HFree gsPost)
    (st : QState m) (out : Fin m) (P : Bits m → Bool)
    (hspec : ∀ bs, (forward gsPost bs).get out = P bs)
    (hw : 3 * sumOver m (fun bs => if P bs then (st.amp bs).natAbs ^ 2 else 0) ≤
          2 ^ st.hadamards) :
    rejects (evalQGates gsPost st) out := by
  unfold rejects
  rw [acceptWeight_hfree_postproc gsPost hH st out P hspec, evalQGates_hfree gsPost hH st]
  exact hw

/-- **PROVED (one-sided soundness).** If `P bs = false` on all basis states (e.g., when a
    verified-divisor post-processor runs on a NO instance of `FactoringLang`), `acceptWeight = 0`
    and `PvsBQP.rejects` holds with zero false-positive error. -/
theorem rejects_of_sound_postproc {m : Nat} (gsPost : List (QGate m)) (hH : HFree gsPost)
    (st : QState m) (out : Fin m) (P : Bits m → Bool)
    (hspec : ∀ bs, (forward gsPost bs).get out = P bs)
    (hfalse : ∀ bs, P bs = false) :
    rejects (evalQGates gsPost st) out := by
  refine rejects_hfree_postproc gsPost hH st out P hspec ?_
  have hz : sumOver m (fun bs => if P bs then (st.amp bs).natAbs ^ 2 else 0) = 0 := by
    rw [sumOver_congr (g := fun _ => 0) (fun bs => by simp [hfalse bs]), sumOver_zero]
  rw [hz, Nat.mul_zero]
  exact Nat.zero_le _

/-! ## 3. Reversible `AG` sub-circuits for `FactoringLang` -/

/-- Forward `n`-way AND chain into zeroed scratch `p .. p + n - 1`:
    for `n ≥ 1`, wire `p + (n - 1)` becomes `⋀_{i < n} σ(A + i)`. -/
def andChainAux (A p : Nat) : Nat → List AG
  | 0 => []
  | 1 => [.cx A p]
  | k + 2 => andChainAux A p (k + 1) ++ [.ccx (p + k) (A + (k + 1)) (p + (k + 1))]

theorem length_andChainAux (A p : Nat) : ∀ n : Nat, (andChainAux A p n).length = n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by simp [andChainAux, length_andChainAux A p (k + 1)]

theorem andChainAux_writes (A p : Nat) : ∀ n : Nat,
    WritesIn (fun i => p ≤ i ∧ i < p + n) (andChainAux A p n)
  | 0 => fun _ h => by simp [andChainAux] at h
  | 1 => fun g hg => by simp [andChainAux] at hg; subst hg; simp [AG.tgt]
  | k + 2 => by
    refine writes_append (writes_mono (fun i h => by omega) (andChainAux_writes A p (k + 1))) ?_
    intro g hg; simp at hg; subst hg; simp only [AG.tgt]; omega

theorem andChainAux_touch (A p : Nat) : ∀ n : Nat,
    Touch (fun i => (p ≤ i ∧ i < p + n) ∨ (A ≤ i ∧ i < A + n)) (andChainAux A p n)
  | 0 => fun _ h => by simp [andChainAux] at h
  | 1 => fun g hg => by
    simp [andChainAux] at hg; subst hg; simp [AG.all]
  | k + 2 => by
    refine touch_append (touch_mono (fun i h => by omega) (andChainAux_touch A p (k + 1))) ?_
    intro g hg; simp at hg; subst hg; simp only [AG.all]; omega

theorem andChainAux_valid (A p : Nat) : ∀ n : Nat, Out A n p n → Valid (andChainAux A p n)
  | 0, _ => fun _ h => by simp [andChainAux] at h
  | 1, hout => fun g hg => by
    unfold Out at hout; simp [andChainAux] at hg; subst hg; simp [AG.ok]; omega
  | k + 2, hout => by
    unfold Out at hout
    refine valid_append (andChainAux_valid A p (k + 1) (by unfold Out; omega)) ?_
    intro g hg; simp at hg; subst hg; simp [AG.ok]; omega

private def allTrue (σ : Asg) (A : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => allTrue σ A k && σ (A + k)

theorem andChainAux_spec (A p : Nat) : ∀ (n : Nat), 1 ≤ n → Out A n p n →
    ∀ σ : Asg, (∀ i, p ≤ i → i < p + n → σ i = false) →
    run (andChainAux A p n) σ (p + (n - 1)) = allTrue σ A n
  | 0, h1, _, _, _ => absurd h1 (by omega)
  | 1, _, hout, σ, hz => by
    unfold Out at hout
    simp only [andChainAux, run, List.foldl_cons, List.foldl_nil, AG.step, allTrue]
    have h0 : σ p = false := hz p (by omega) (by omega)
    simp [h0]
  | k + 2, _, hout, σ, hz => by
    unfold Out at hout
    simp only [andChainAux, run_append]
    set σ1 := run (andChainAux A p (k + 1)) σ
    have hprev : σ1 (p + k) = allTrue σ A (k + 1) :=
      andChainAux_spec A p (k + 1) (by omega) (by unfold Out; omega) σ
        (fun i a b => hz i a (by omega))
    have hfrA : σ1 (A + (k + 1)) = σ (A + (k + 1)) :=
      run_frame (andChainAux_writes A p (k + 1)) σ (by omega)
    have hfrP : σ1 (p + (k + 1)) = false := by
      have h1 := run_frame (andChainAux_writes A p (k + 1)) σ (i := p + (k + 1)) (by omega)
      rw [show σ1 (p + (k + 1)) = σ (p + (k + 1)) from h1]
      exact hz (p + (k + 1)) (by omega) (by omega)
    simp only [run, List.foldl_cons, List.foldl_nil, AG.step, show k + 2 - 1 = k + 1 by omega,
      ↓reduceIte, hprev, hfrA, hfrP, Bool.false_xor, allTrue]

/-- Clean-ancilla `n`-bit zero test: XORs `decide (val σ A n = 0)` into target wire `t`,
    leaving `A` and all `n` scratch wires at `p .. p + n - 1` restored. -/
def isZeroG (A t n p : Nat) : List AG :=
  if n = 0 then [.x t]
  else
    notG A n ++ andChainAux A p n ++ [.cx (p + (n - 1)) t] ++
      (andChainAux A p n).reverse ++ notG A n

theorem length_isZeroG (A t n p : Nat) : (isZeroG A t n p).length ≤ 4 * n + 1 := by
  unfold isZeroG
  split
  · simp
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse,
      length_notG, length_andChainAux]
    omega

private theorem allTrue_not_iff_val_zero (σ : Asg) (A : Nat) : ∀ n : Nat,
    allTrue (fun i => if A ≤ i ∧ i < A + n then !(σ i) else σ i) A n = decide (val σ A n = 0)
  | 0 => rfl
  | k + 1 => by
    have hsub : ∀ j, j < k →
        (if A ≤ A + j ∧ A + j < A + (k + 1) then !(σ (A + j)) else σ (A + j)) = !(σ (A + j)) := by
      intro j hj; rw [ite_eq_left (by omega)]
    have hsub2 : ∀ j, j < k →
        (if A ≤ A + j ∧ A + j < A + k then !(σ (A + j)) else σ (A + j)) = !(σ (A + j)) := by
      intro j hj; rw [ite_eq_left (by omega)]
    have hall : ∀ (f g : Asg) (m : Nat), (∀ j, j < m → f (A + j) = g (A + j)) →
        allTrue f A m = allTrue g A m := by
      intro f g m; induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hfg; simp only [allTrue, ihm (fun j hj => hfg j (by omega)), hfg m (Nat.lt_succ_self m)]
    simp only [allTrue]
    rw [hall _ (fun i => if A ≤ i ∧ i < A + k then !(σ i) else σ i) k
          (fun j hj => by rw [hsub j hj, hsub2 j hj]),
        allTrue_not_iff_val_zero σ A k, ite_eq_left (by omega)]
    have hval_split : ∀ (B m : Nat),
        val σ B (m + 1) = val σ B m + (σ (B + m)).toNat * 2 ^ m := by
      intro B m; induction m generalizing B with
      | zero => simp [val]
      | succ m ihm =>
        show (σ B).toNat + 2 * val σ (B + 1) (m + 1) =
             (σ B).toNat + 2 * val σ (B + 1) m + (σ (B + (m + 1))).toNat * 2 ^ (m + 1)
        rw [ihm (B + 1), show B + 1 + m = B + (m + 1) by omega, Nat.mul_add, Nat.pow_succ]
        cases σ (B + (m + 1)) <;> simp <;> omega
    rw [hval_split A k]
    cases h0 : decide (val σ A k = 0) <;> cases hbit : σ (A + k) <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h0 ⊢
    · simp [h0]
    · have := Nat.two_pow_pos k; simp
    · simp [h0]
    · have := Nat.two_pow_pos k; simp

/-- **PROVED.** Exact bit-level specification of `isZeroG`: XORs `decide (val σ A n = 0)`
    into `t` and restores every other wire (including `A` and scratch `p .. p + n - 1`). -/
theorem isZeroG_spec (A t n p : Nat) (hAp : Out A n p n)
    (htA : t < A ∨ A + n ≤ t) (htp : t < p ∨ p + n ≤ t)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + n → σ i = false) :
    run (isZeroG A t n p) σ = fun i =>
      if i = t then σ t ^^ decide (val σ A n = 0) else σ i := by
  unfold isZeroG
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte, val, decide_true, Bool.xor_true]
    funext i; simp only [run, List.foldl_cons, List.foldl_nil, AG.step]
    by_cases hi : i = t <;> simp [hi]
  · simp only [hn, ↓reduceIte]
    have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    set σ1 := run (notG A n) σ
    have hσ1 : σ1 = fun i => if A ≤ i ∧ i < A + n then !(σ i) else σ i := by
      funext i; exact notG_spec A n σ i
    have hσ1z : ∀ i, p ≤ i → i < p + n → σ1 i = false := by
      intro i hi1 hi2
      unfold Out at hAp
      rw [show σ1 i = (if A ≤ i ∧ i < A + n then !(σ i) else σ i) from congrFun hσ1 i,
          ite_eq_right (by omega)]
      exact hz i hi1 hi2
    have hchain := andChainAux_spec A p n h1 hAp σ1 hσ1z
    have hall : allTrue σ1 A n = decide (val σ A n = 0) := by
      rw [hσ1]; exact allTrue_not_iff_val_zero σ A n
    rw [hall] at hchain
    have hvalid := andChainAux_valid A p n hAp
    have hfr_t : run (andChainAux A p n) σ1 t = σ1 t :=
      run_frame (andChainAux_writes A p n) σ1 (by omega)
    have hσ1t : σ1 t = σ t := by rw [show σ1 t = (if A ≤ t ∧ t < A + n then !(σ t) else σ t) from congrFun hσ1 t, ite_eq_right (by omega)]
    rw [run_append, run_append, run_append, run_append]
    set σ2 := run (andChainAux A p n) σ1
    set σ3 := run [.cx (p + (n - 1)) t] σ2
    have hσ3 : σ3 = fun i => if i = t then σ t ^^ decide (val σ A n = 0) else σ2 i := by
      funext i
      simp only [σ3, run, List.foldl_cons, List.foldl_nil, AG.step]
      by_cases hi : i = t
      · subst hi; simp [hfr_t, hσ1t, hchain]
      · simp [hi]
    have hrev_t : ∀ i, i ≠ t → run (andChainAux A p n).reverse σ3 i = σ1 i := by
      intro i hi
      have hsame : ∀ j, j ≠ t → σ3 j = σ2 j := fun j hj => by rw [show σ3 j = (if j = t then σ t ^^ decide (val σ A n = 0) else σ2 j) from congrFun hσ3 j, ite_eq_right hj]
      have hdep : ∀ L : List AG, Touch (fun j => j ≠ t) L →
          ∀ τ1 τ2 : Asg, (∀ j, j ≠ t → τ1 j = τ2 j) → ∀ j, j ≠ t → run L τ1 j = run L τ2 j := by
        intro L
        induction L with
        | nil => intro _ τ1 τ2 heq; exact heq
        | cons g L ih =>
          intro hT τ1 τ2 heq
          have hg := hT g List.mem_cons_self
          have hL : Touch (fun j => j ≠ t) L := fun g' hg' => hT g' (List.mem_cons_of_mem _ hg')
          refine ih hL (g.step τ1) (g.step τ2) (fun j hj => ?_)
          cases g with
          | x a =>
            simp only [AG.step]
            by_cases hja : j = a
            · subst hja; simp [heq j hj]
            · simp [hja, heq j hj]
          | cx c a =>
            simp only [AG.all] at hg
            simp only [AG.step]
            by_cases hja : j = a
            · subst hja; simp [heq j hj, heq c hg.1]
            · simp [hja, heq j hj]
          | ccx c1 c2 a =>
            simp only [AG.all] at hg
            simp only [AG.step]
            by_cases hja : j = a
            · subst hja; simp [heq j hj, heq c1 hg.1, heq c2 hg.2.1]
            · simp [hja, heq j hj]
      have hT : Touch (fun j => j ≠ t) (andChainAux A p n).reverse :=
        touch_mono (fun j hj => by
          rcases hj with hj | hj <;> omega)
          (fun g hg => andChainAux_touch A p n g (List.mem_reverse.mp hg))
      rw [hdep _ hT σ3 σ2 hsame i hi]
      exact congrFun (run_reverse hvalid σ1) i
    have hrev_at_t : run (andChainAux A p n).reverse σ3 t = (σ t ^^ decide (val σ A n = 0)) := by
      have hfr : run (andChainAux A p n).reverse σ3 t = σ3 t :=
        run_frame (writes_reverse (andChainAux_writes A p n)) σ3 (by omega)
      rw [hfr, show σ3 t = (if t = t then σ t ^^ decide (val σ A n = 0) else σ2 t) from congrFun hσ3 t]
      simp
    funext i
    rw [notG_spec]
    by_cases hi : i = t
    · subst hi; rw [ite_eq_right (by omega), hrev_at_t, ite_eq_left rfl]
    · rw [hrev_t i hi, show σ1 i = (if A ≤ i ∧ i < A + n then !(σ i) else σ i) from congrFun hσ1 i, ite_eq_right hi]
      by_cases hA : A ≤ i ∧ i < A + n <;> simp [hA]

/-! ## 4. Soundness of classical witnesses for `FactoringLang` -/

/-- **PROVED.** Even-number witness soundness: if `N ≥ 4` is even and `2 ≤ k`,
    then `pairBits N k ∈ FactoringLang`. -/
theorem evenFactor_sound (N k : Nat) (hN : 4 ≤ N) (heven : N % 2 = 0) (hk : 2 ≤ k) :
    FactoringLang (pairBits N k) :=
  ⟨N, k, rfl, 2, Nat.le_refl 2, hk, by omega, Nat.dvd_of_mod_eq_zero heven⟩

/-- **PROVED.** Verified-divisor witness soundness: if `2 ≤ g ≤ k`, `g < N`, and `N % g = 0`,
    then `pairBits N k ∈ FactoringLang`. -/
theorem divisorWitness_sound (N k g : Nat) (h2 : 2 ≤ g) (hgk : g ≤ k) (hgN : g < N)
    (hdvd : N % g = 0) :
    FactoringLang (pairBits N k) :=
  ⟨N, k, rfl, g, h2, hgk, hgN, Nat.dvd_of_mod_eq_zero hdvd⟩

end PostProc
end Stage4
end PvsBQP
