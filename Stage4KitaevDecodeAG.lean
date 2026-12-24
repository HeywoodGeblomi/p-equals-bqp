import Stage4WidthSweep
import Stage4PostProcUnifiedAG

/-!
# Stage 4, Gap A2: Reversible `AG` Kitaev Decoder (`kitaevDecodeG`), Tight-Width Selector (`selectTightWidthG`), and `FactorSuccess` Bridge

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

set_option linter.unusedSimpArgs false

namespace PvsBQP
namespace Stage4
namespace KitaevDecodeAG

open Kitaev Arith PolySize BaseSelectNA WidthSweep PostProc PostProcUnifiedAG SweepAG

/-! ## Part 1: Exact `Nat` Kitaev Decoder & Equivalence to `Kitaev.decode` -/

/-- The 5 sign bits at one level computed purely via unsigned `Nat` comparisons on
    `(S, kc, ks)`, where `e.a = 2 * kc - S` and `e.b = 2 * ks - S`:
    `(0 < ellZ 0 e, 0 < ellZ 1 e, 0 < ellZ 2 e, 0 < ellZ 3 e, ellZ 0 e < 0)`. -/
def levelSigns (S kc ks : Nat) : Bool × Bool × Bool × Bool × Bool :=
  (decide (S + 1 ≤ 2 * kc),
   decide (S + 1 ≤ kc + ks),
   decide (S + 1 ≤ 2 * ks),
   decide (kc + 1 ≤ ks),
   decide (2 * kc + 1 ≤ S))

/-- The 5 sign bits of an `Est`. -/
def estSigns (e : Est) : Bool × Bool × Bool × Bool × Bool :=
  (decide (0 < ellZ 0 e),
   decide (0 < ellZ 1 e),
   decide (0 < ellZ 2 e),
   decide (0 < ellZ 3 e),
   decide (ellZ 0 e < 0))

theorem estSigns_of_counts (S kc ks : Nat) :
    estSigns ⟨2 * (kc : Int) - (S : Int), 2 * (ks : Int) - (S : Int)⟩ = levelSigns S kc ks := by
  unfold estSigns levelSigns ellZ
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega)

/-- `baseSector` as a pure Boolean function of its 4 sign bits. -/
def baseSectorFlags (s0 s1 s2 s3 : Bool) : Nat :=
  if s0 then
    if s1 then
      if s2 then (if s3 then 1 else 0) else 7
    else 6
  else
    if s1 then 2
    else if s2 then 3
    else if s3 then 4 else 5

theorem baseSectorFlags_eq (e : Est) :
    let (s0, s1, s2, s3, _) := estSigns e
    baseSectorFlags s0 s1 s2 s3 = baseSector e := by
  unfold estSigns baseSectorFlags baseSector
  simp only [decide_eq_true_eq]

theorem baseSectorFlags_lt (s0 s1 s2 s3 : Bool) : baseSectorFlags s0 s1 s2 s3 < 8 := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> decide

/-- One step bit (0 = select `u0`, 1 = select `u0 + 1/2`) from the top 3 bits `(t0, t1, t2)`
    of the current dyadic numerator and the 5 level sign bits. -/
def stepBitFlags (t0 t1 t2 s0 s1 s2 s3 s0neg : Bool) : Bool :=
  match t2, t1, t0 with
  | false, false, false => !s0
  | false, false, true  => !s1
  | false, true,  false => !s1
  | false, true,  true  => !s2
  | true,  false, false => !s2
  | true,  false, true  => !s3
  | true,  true,  false => !s3
  | true,  true,  true  => !s0neg

/-- Pure `Nat` bottom-up Kitaev decoder loop: starts with a `k`-bit numerator `v < 2^k`
    representing `v / 2^k` and appends `j` higher bits from levels `j-1, ..., 0`. -/
def decodeNatFrom (ests : Nat → Est) : Nat → Nat → Nat → Nat
  | 0, _, v => v
  | j + 1, k, v =>
    let (s0, s1, s2, s3, s0neg) := estSigns (ests j)
    let b := stepBitFlags (natBit v (k - 3)) (natBit v (k - 2)) (natBit v (k - 1))
      s0 s1 s2 s3 s0neg
    decodeNatFrom ests j (k + 1) (v + b.toNat * 2 ^ k)

/-- Pure `Nat` Kitaev decoder returning the `(L + 3)`-bit numerator `c` with
    `decode L ests = c / 2^(L + 3)`. -/
def decodeNat (L : Nat) (ests : Nat → Est) : Nat :=
  let (s0, s1, s2, s3, _) := estSigns (ests (L - 1))
  decodeNatFrom ests (L - 1) 4 (2 * baseSectorFlags s0 s1 s2 s3 + 1)

/-- Pure `Nat` Kitaev decoder on a raw outcome bitstring `os`. -/
def kitaevDecodeNat (S L : Nat) (os : List Bool) : Nat :=
  decodeNat L (estsOf S L os)

theorem decodeNatFrom_lt (ests : Nat → Est) :
    ∀ (j k v : Nat), v < 2 ^ k → decodeNatFrom ests j k v < 2 ^ (k + j)
  | 0, k, v, hv => by simpa [decodeNatFrom] using hv
  | j + 1, k, v, hv => by
    simp only [decodeNatFrom]
    set b := stepBitFlags (natBit v (k - 3)) (natBit v (k - 2)) (natBit v (k - 1))
      (estSigns (ests j)).1 (estSigns (ests j)).2.1 (estSigns (ests j)).2.2.1
      (estSigns (ests j)).2.2.2.1 (estSigns (ests j)).2.2.2.2
    have hv' : v + b.toNat * 2 ^ k < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      cases b <;> simp <;> omega
    have h := decodeNatFrom_lt ests j (k + 1) (v + b.toNat * 2 ^ k) hv'
    rwa [show k + 1 + j = k + (j + 1) by omega] at h

theorem decodeNatFrom_odd (ests : Nat → Est) :
    ∀ (j k v : Nat), 1 ≤ k → v % 2 = 1 → decodeNatFrom ests j k v % 2 = 1
  | 0, _, v, _, hv => hv
  | j + 1, k, v, hk, hv => by
    simp only [decodeNatFrom]
    apply decodeNatFrom_odd ests j (k + 1) _ (by omega)
    have h2 : 2 ∣ 2 ^ k := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 (2 ^ k')
    obtain ⟨m, hm⟩ := h2
    rw [hm, Nat.mul_left_comm]; omega

private theorem top3_decomp {k v : Nat} (hk : 4 ≤ k) (hv : v < 2 ^ k) :
    v / 2 ^ (k - 3) =
      (natBit v (k - 3)).toNat + 2 * (natBit v (k - 2)).toNat + 4 * (natBit v (k - 1)).toNat ∧
    v / 2 ^ (k - 3) < 8 := by
  have hk3 : k = (k - 3) + 3 := by omega
  have hlt8 : v / 2 ^ (k - 3) < 8 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    have h8 : 8 * 2 ^ (k - 3) = 2 ^ k := by
      rw [Nat.mul_comm]
      change 2 ^ (k - 3) * 2 ^ 3 = 2 ^ k
      rw [← Nat.pow_add, ← hk3]
    omega
  have h0 : natBit v (k - 3) = ((v / 2 ^ (k - 3)) % 2 == 1) := rfl
  have h1 : natBit v (k - 2) = (((v / 2 ^ (k - 3)) / 2) % 2 == 1) := by
    unfold natBit
    rw [show k - 2 = (k - 3) + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  have h2 : natBit v (k - 1) = (((v / 2 ^ (k - 3)) / 4) % 2 == 1) := by
    unfold natBit
    rw [show k - 1 = (k - 3) + 2 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  rw [h0, h1, h2]
  refine ⟨?_, hlt8⟩
  generalize v / 2 ^ (k - 3) = t at hlt8
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem rat_two_pow_eq (m : Nat) : (2 : Rat) ^ m = ((2 ^ m : Nat) : Rat) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Rat.pow_succ, Nat.pow_succ]; push_cast; rw [ih]

private theorem nearestOct_dyadic {k v : Nat} (hk : 4 ≤ k) (_hv : v < 2 ^ k) :
    nearestOct (((v : Nat) : Rat) / (2 : Rat) ^ k / 2) =
      ((((v / 2 ^ (k - 3) + 1) / 2 : Nat) : Int)) := by
  unfold nearestOct
  set t := v / 2 ^ (k - 3)
  set r := v % 2 ^ (k - 3)
  set d := (t + 1) / 2
  set P := 2 ^ (k - 3)
  have hdiv : v = P * t + r := (Nat.div_add_mod v P).symm
  have hr : r < P := Nat.mod_lt v (Nat.two_pow_pos _)
  have hpow1 : (2 : Rat) ^ k = (P : Rat) * 8 := by
    rw [show k = (k - 3) + 1 + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ, Rat.pow_succ,
      rat_two_pow_eq]
    grind
  have hpos : (0 : Rat) < (P : Rat) := by exact_mod_cast Nat.two_pow_pos (k - 3)
  have hne : (P : Rat) ≠ 0 := by grind
  have hval : 8 * (((v : Nat) : Rat) / (2 : Rat) ^ k / 2) + 1 / 2 =
      ((v + P : Nat) : Rat) / (2 * (P : Rat)) := by
    rw [hpow1]; push_cast; grind
  rw [hval]
  have hloNat : d * (2 * P) ≤ v + P := by
    rw [hdiv]
    have h1 : 2 * d ≤ t + 1 := by omega
    have h2 : (2 * d) * P ≤ (t + 1) * P := Nat.mul_le_mul_right P h1
    have h3 : d * (2 * P) = (2 * d) * P := by rw [Nat.mul_comm d (2 * P), Nat.mul_assoc, Nat.mul_comm P d, ← Nat.mul_assoc]
    have h4 : (t + 1) * P = P * t + P := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t P]
    omega
  have hhiNat : v + P < (d + 1) * (2 * P) := by
    rw [hdiv]
    have h1 : t + 1 ≤ 2 * d + 1 := by omega
    have h2 : (t + 1) * P ≤ (2 * d + 1) * P := Nat.mul_le_mul_right P h1
    have h3 : (t + 1) * P = P * t + P := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t P]
    have h4 : (2 * d + 1) * P + P = (d + 1) * (2 * P) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm d (2 * P)]
      rw [Nat.mul_assoc, Nat.mul_comm P d, ← Nat.mul_assoc]
      omega
    omega
  set q := ((v + P : Nat) : Rat) / (2 * (P : Rat))
  have h2p : (0 : Rat) < 2 * (P : Rat) := by grind
  have hinv := (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := 2 * (P : Rat))).mpr h2p
  have hlo : ((d : Int) : Rat) ≤ q := by
    have hc : ((d * (2 * P) : Nat) : Rat) ≤ ((v + P : Nat) : Rat) := by exact_mod_cast hloNat
    push_cast at hc ⊢
    have hm := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hc (by grind : (0 : Rat) ≤ (2 * (P : Rat))⁻¹)
    have hq : q = ((v + P : Nat) : Rat) * (2 * (P : Rat))⁻¹ := Rat.div_def _ _
    have hcancel : (d : Rat) * (2 * (P : Rat)) * (2 * (P : Rat))⁻¹ = (d : Rat) := by grind
    rw [hq]; push_cast; grind
  have hhi : q < (((d : Int) + 1 : Int) : Rat) := by
    have hc : ((v + P : Nat) : Rat) < (((d + 1) * (2 * P) : Nat) : Rat) := by exact_mod_cast hhiNat
    push_cast at hc ⊢
    have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hc hinv
    have hq : q = ((v + P : Nat) : Rat) * (2 * (P : Rat))⁻¹ := Rat.div_def _ _
    have hcancel : ((d : Rat) + 1) * (2 * (P : Rat)) * (2 * (P : Rat))⁻¹ = (d : Rat) + 1 := by grind
    rw [hq]; push_cast; grind
  have hf1 := Rat.floor_le q
  have hf2 := Rat.lt_floor_add_one q
  generalize hqf : q.floor = qf at hf1 hf2
  generalize hq : q = qv at hlo hhi hf1 hf2
  have hge : (d : Int) ≤ qf := by
    have hlt : ((d : Int) : Rat) < ((qf + 1 : Int) : Rat) := by
      have h1 : (d : Rat) < (qf : Rat) + 1 := by push_cast at hlo hf2; grind
      push_cast; exact h1
    have := Lean.Grind.OrderedRing.lt_of_intCast_lt_intCast (R := Rat) (d : Int) (qf + 1) hlt
    omega
  have hle : qf ≤ (d : Int) := by
    have hlt : (qf : Rat) < (((d : Int) + 1 : Int) : Rat) := by
      have h1 : (qf : Rat) < (d : Rat) + 1 := by push_cast at hf1 hhi; grind
      push_cast; exact h1
    have := Lean.Grind.OrderedRing.lt_of_intCast_lt_intCast (R := Rat) qf ((d : Int) + 1) hlt
    omega
  omega

private theorem step_branch (P : Prop) [Decidable P] (v k : Nat) :
    (if P then ((v : Nat) : Rat) / (2 : Rat) ^ k / 2
     else ((v : Nat) : Rat) / (2 : Rat) ^ k / 2 + 1 / 2) =
    (((v + (!decide P).toNat * 2 ^ k : Nat) : Rat) / (2 : Rat) ^ (k + 1)) := by
  have hpow : (2 : Rat) ^ (k + 1) = (2 : Rat) ^ k * 2 := Rat.pow_succ 2 k
  have hp : (0 : Rat) < (2 : Rat) ^ k := Rat.pow_pos rfl
  have hne : (2 : Rat) ^ k ≠ 0 := by grind
  by_cases hP : P <;> simp [hP, hpow] <;> push_cast <;> grind

private theorem stepSelect_dyadic {k v : Nat} (hk : 4 ≤ k) (hv : v < 2 ^ k) (e : Est) :
    let (s0, s1, s2, s3, s0neg) := estSigns e
    let b := stepBitFlags (natBit v (k - 3)) (natBit v (k - 2)) (natBit v (k - 1))
      s0 s1 s2 s3 s0neg
    stepSelect (((v : Nat) : Rat) / (2 : Rat) ^ k) e =
      (((v + b.toNat * 2 ^ k : Nat) : Rat) / (2 : Rat) ^ (k + 1)) := by
  dsimp only
  unfold stepSelect
  simp only [nearestOct_dyadic hk hv]
  have ⟨ht, _⟩ := top3_decomp hk hv
  cases h0 : natBit v (k - 3) <;> cases h1 : natBit v (k - 2) <;> cases h2 : natBit v (k - 1) <;>
    simp only [h0, h1, h2, Bool.toNat_false, Bool.toNat_true] at ht ⊢ <;>
    rw [ht] <;>
    simp only [stepBitFlags, estSigns]
  all_goals exact step_branch _ v k

theorem decodeNatFrom_eq_decodeFrom (ests : Nat → Est) :
    ∀ (j k v : Nat), 4 ≤ k → v < 2 ^ k →
      ((decodeNatFrom ests j k v : Nat) : Rat) / (2 : Rat) ^ (k + j) =
        decodeFrom ests j (((v : Nat) : Rat) / (2 : Rat) ^ k)
  | 0, k, v, _, _ => by simp [decodeNatFrom, decodeFrom]
  | j + 1, k, v, hk, hv => by
    simp only [decodeNatFrom, decodeFrom]
    rw [stepSelect_dyadic hk hv (ests j)]
    set b := stepBitFlags (natBit v (k - 3)) (natBit v (k - 2)) (natBit v (k - 1))
      (estSigns (ests j)).1 (estSigns (ests j)).2.1 (estSigns (ests j)).2.2.1
      (estSigns (ests j)).2.2.2.1 (estSigns (ests j)).2.2.2.2
    have hv' : v + b.toNat * 2 ^ k < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; cases b <;> simp <;> omega
    have ih := decodeNatFrom_eq_decodeFrom ests j (k + 1) (v + b.toNat * 2 ^ k) (by omega) hv'
    rwa [show k + 1 + j = k + (j + 1) by omega] at ih

/-- **PROVED.** Exact dyadic equivalence between `kitaevDecodeNat` and `Kitaev.decode`:
    `kitaevDecodeNat S L os / 2^(L + 3) = decode L (estsOf S L os)`. -/
theorem kitaevDecodeNat_eq_decode (S L : Nat) (hL : 0 < L) (os : List Bool) :
    ((kitaevDecodeNat S L os : Nat) : Rat) / (2 : Rat) ^ (L + 3) =
      decode L (estsOf S L os) := by
  unfold kitaevDecodeNat decodeNat decode
  set e := estsOf S L os (L - 1)
  have hbs : baseSectorFlags (estSigns e).1 (estSigns e).2.1 (estSigns e).2.2.1
      (estSigns e).2.2.2.1 = baseSector e := baseSectorFlags_eq e
  have hlt : 2 * baseSectorFlags (estSigns e).1 (estSigns e).2.1 (estSigns e).2.2.1
      (estSigns e).2.2.2.1 + 1 < 2 ^ 4 := by
    have := baseSectorFlags_lt (estSigns e).1 (estSigns e).2.1 (estSigns e).2.2.1
      (estSigns e).2.2.2.1
    omega
  have h := decodeNatFrom_eq_decodeFrom (estsOf S L os) (L - 1) 4 _ (by omega) hlt
  rw [show 4 + (L - 1) = L + 3 by omega] at h
  rw [h, hbs]
  congr 1
  unfold baseCenter
  push_cast
  rfl

/-- **PROVED.** `kitaevDecodeNat S L os < 2 ^ (L + 3)`. -/
theorem kitaevDecodeNat_lt (S L : Nat) (hL : 0 < L) (os : List Bool) :
    kitaevDecodeNat S L os < 2 ^ (L + 3) := by
  unfold kitaevDecodeNat decodeNat
  set e := estsOf S L os (L - 1)
  have hlt : 2 * baseSectorFlags (estSigns e).1 (estSigns e).2.1 (estSigns e).2.2.1
      (estSigns e).2.2.2.1 + 1 < 2 ^ 4 := by
    have := baseSectorFlags_lt (estSigns e).1 (estSigns e).2.1 (estSigns e).2.2.1
      (estSigns e).2.2.2.1
    omega
  have h := decodeNatFrom_lt (estsOf S L os) (L - 1) 4 _ hlt
  rwa [show 4 + (L - 1) = L + 3 by omega] at h

/-- **PROVED.** `kitaevDecodeNat S L os` is always odd. -/
theorem kitaevDecodeNat_odd (S L : Nat) (os : List Bool) :
    kitaevDecodeNat S L os % 2 = 1 := by
  unfold kitaevDecodeNat decodeNat
  exact decodeNatFrom_odd (estsOf S L os) (L - 1) 4 _ (by omega) (by omega)

/-- **PROVED.** `kitaevDecodeNat S L os` is always coprime to `2 ^ (L + 3)`. -/
theorem kitaevDecodeNat_coprime (S L : Nat) (os : List Bool) :
    Nat.gcd (kitaevDecodeNat S L os) (2 ^ (L + 3)) = 1 := by
  have hodd : Nat.Coprime (kitaevDecodeNat S L os) 2 := by
    rw [Nat.Coprime, Nat.gcd_comm]
    have h := kitaevDecodeNat_odd S L os
    have : Nat.gcd 2 (kitaevDecodeNat S L os) = Nat.gcd (kitaevDecodeNat S L os % 2) 2 :=
      Nat.gcd_rec 2 _
    rw [this, h]; decide
  exact hodd.pow_right (L + 3)


/-! ## Part 2: Reusable Clean-Ancilla `AG` Primitives -/

/-- In-place controlled increment `acc := (acc + ctrl) mod 2^cw` using `cw` clean scratch wires
    `p .. p + cw - 1`, restoring all scratch wires to `false` and preserving `ctrl`. -/
def cincG (ctrl acc : Nat) : Nat → Nat → List AG
  | 0, _ => []
  | 1, _ => [.cx ctrl acc]
  | k + 2, p =>
      [.ccx ctrl acc p] ++
      cincG p (acc + 1) (k + 1) (p + 1) ++
      [.ccx ctrl acc p, .cx ctrl acc]

theorem length_cincG_le : ∀ (ctrl acc cw p : Nat), (cincG ctrl acc cw p).length ≤ 3 * cw
  | _, _, 0, _ => by simp [cincG]
  | _, _, 1, _ => by simp [cincG]
  | ctrl, acc, k + 2, p => by
    simp only [cincG, List.length_append, List.length_cons, List.length_nil]
    have ih := length_cincG_le p (acc + 1) (k + 1) (p + 1)
    omega

theorem cincG_touch : ∀ (ctrl acc cw p : Nat),
    Touch (fun i => i = ctrl ∨ (acc ≤ i ∧ i < acc + cw) ∨ (p ≤ i ∧ i < p + cw))
      (cincG ctrl acc cw p)
  | _, _, 0, _ => fun _ h => by simp [cincG] at h
  | ctrl, acc, 1, _ => by
    intro g hg; simp only [cincG, List.mem_singleton] at hg; subst hg
    simp [AG.all]
  | ctrl, acc, k + 2, p => by
    unfold cincG
    refine touch_append (touch_append ?_ ?_) ?_
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp only [AG.all]
      simp [AG.all]
    · exact touch_mono (fun i hi => by rcases hi with h | h | h <;> omega)
        (cincG_touch p (acc + 1) (k + 1) (p + 1))
    · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl <;> simp only [AG.all]
      · simp [AG.all]
      · simp [AG.all]

theorem cincG_valid : ∀ (ctrl acc cw p : Nat),
    (ctrl < acc ∨ acc + cw ≤ ctrl) →
    (ctrl < p ∨ p + cw ≤ ctrl) →
    Out acc cw p cw →
    Valid (cincG ctrl acc cw p)
  | _, _, 0, _, _, _, _ => fun _ h => by simp [cincG] at h
  | ctrl, acc, 1, _, hca, _, _ => by
    intro g hg; simp only [cincG, List.mem_singleton] at hg; subst hg
    simp only [AG.ok]; omega
  | ctrl, acc, k + 2, p, hca, hcp, hap => by
    unfold cincG
    unfold Out at hap
    refine valid_append (valid_append ?_ ?_) ?_
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp only [AG.ok]
      exact ⟨by omega, by omega⟩
    · exact cincG_valid p (acc + 1) (k + 1) (p + 1) (by omega) (by omega) (by unfold Out; omega)
    · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl <;> simp only [AG.ok]
      · exact ⟨by omega, by omega⟩
      · omega

theorem cincG_spec : ∀ (ctrl acc cw p : Nat),
    (ctrl < acc ∨ acc + cw ≤ ctrl) →
    (ctrl < p ∨ p + cw ≤ ctrl) →
    Out acc cw p cw →
    ∀ (σ : Asg), (∀ i, p ≤ i → i < p + cw → σ i = false) →
      val (run (cincG ctrl acc cw p) σ) acc cw =
        (val σ acc cw + (σ ctrl).toNat) % 2 ^ cw ∧
      ∀ i, ¬ (acc ≤ i ∧ i < acc + cw) → run (cincG ctrl acc cw p) σ i = σ i
  | _, _, 0, _, _, _, _, σ, _ => ⟨by simp [cincG, val, Nat.mod_one], fun _ _ => rfl⟩
  | ctrl, acc, 1, _, hca, _, _, σ, _ => by
    refine ⟨?_, ?_⟩
    · simp only [cincG, run_cons, run_nil, AG.step, val, ↓reduceIte]
      cases σ acc <;> cases σ ctrl <;> decide
    · intro i hi
      simp only [cincG, run_cons, run_nil, AG.step]
      rw [ite_f (by omega)]
  | ctrl, acc, k + 2, p, hca, hcp, hap, σ, hz => by
    unfold Out at hap
    set σ1 := run [AG.ccx ctrl acc p] σ
    have hσ1 : ∀ i, σ1 i = if i = p then (σ ctrl && σ acc) else σ i := by
      intro i
      simp only [σ1, run_cons, run_nil, AG.step]
      by_cases hi : i = p
      · rw [hi, ite_t rfl, ite_t rfl, hz p (Nat.le_refl _) (by omega), Bool.false_xor]
      · rw [ite_f hi, ite_f hi]
    have hih := cincG_spec p (acc + 1) (k + 1) (p + 1) (by omega) (by omega)
      (by unfold Out; omega) σ1 (fun i h1 h2 => by
        rw [hσ1 i, ite_f (by omega)]; exact hz i (by omega) (by omega))
    set σ2 := run (cincG p (acc + 1) (k + 1) (p + 1)) σ1
    have hσ2_out : ∀ i, ¬ (acc + 1 ≤ i ∧ i < acc + 1 + (k + 1)) → σ2 i = σ1 i := hih.2
    have hσ2_val : val σ2 (acc + 1) (k + 1) = (val σ1 (acc + 1) (k + 1) + (σ1 p).toNat) % 2 ^ (k + 1) :=
      hih.1
    have hval1 : val σ1 (acc + 1) (k + 1) = val σ (acc + 1) (k + 1) :=
      val_congr (fun i h1 h2 => by rw [hσ1 i, ite_f (by omega)])
    have hctrl2 : σ2 ctrl = σ ctrl := by
      rw [hσ2_out ctrl (by omega), hσ1 ctrl, ite_f (by omega)]
    have hacc2 : σ2 acc = σ acc := by
      rw [hσ2_out acc (by omega), hσ1 acc, ite_f (by omega)]
    have hp2 : σ2 p = (σ ctrl && σ acc) := by
      rw [hσ2_out p (by omega), hσ1 p, ite_t rfl]
    have hrun : ∀ i, run (cincG ctrl acc (k + 2) p) σ i =
        if i = acc then σ acc ^^ σ ctrl
        else if i = p then false
        else σ2 i := by
      intro i
      unfold cincG
      rw [run_append, run_append]
      change run [AG.ccx ctrl acc p, AG.cx ctrl acc] σ2 i = _
      simp only [run_cons, run_nil, AG.step]
      have hpa : acc ≠ p := by omega
      have hcp' : ctrl ≠ p := by omega
      by_cases ha : i = acc
      · rw [ha, ite_t rfl, ite_t rfl, ite_f hpa, ite_f hcp', hctrl2, hacc2]
      · by_cases hp : i = p
        · rw [hp, ite_f hpa.symm, ite_f hpa.symm, ite_t rfl, ite_t rfl, hctrl2, hacc2, hp2, Bool.xor_self]
        · rw [ite_f ha, ite_f ha, ite_f hp, ite_f hp]
    refine ⟨?_, ?_⟩
    · have hval_hi : val (run (cincG ctrl acc (k + 2) p) σ) (acc + 1) (k + 1) =
          val σ2 (acc + 1) (k + 1) :=
        val_congr (fun i h1 h2 => by rw [hrun i, ite_f (by omega), ite_f (by omega)])
      change (run (cincG ctrl acc (k + 2) p) σ acc).toNat +
          2 * val (run (cincG ctrl acc (k + 2) p) σ) (acc + 1) (k + 1) =
        ((σ acc).toNat + 2 * val σ (acc + 1) (k + 1) + (σ ctrl).toNat) % 2 ^ (k + 2)
      rw [hrun acc, ite_t rfl, hval_hi, hσ2_val, hval1, hσ1 p, ite_t rfl]
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      set hi := val σ (acc + 1) (k + 1)
      have hhi : hi < 2 ^ (k + 1) := val_lt σ (acc + 1) (k + 1)
      cases σ acc <;> cases σ ctrl <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_true,
        Bool.not_false, Bool.and_false, Bool.and_true, Bool.false_and, Bool.toNat_false,
        Bool.toNat_true, Nat.add_zero]
      · rw [Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt (by omega)]
      · by_cases htop : hi + 1 = 2 ^ (k + 1)
        · rw [htop, Nat.mod_self]
          have : 1 + 2 * hi + 1 = 2 * 2 ^ (k + 1) := by omega
          rw [this, Nat.mod_self]
        · have hlt : hi + 1 < 2 ^ (k + 1) := by omega
          rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
    · intro i hi
      rw [hrun i, ite_f (by omega)]
      by_cases hp : i = p
      · rw [hp, ite_t rfl, hz p (Nat.le_refl _) (by omega)]
      · rw [ite_f hp, hσ2_out i (by omega), hσ1 i, ite_f hp]

/-- Count `false` bits in `S` wires `src .. src + S - 1`, adding the tally mod `2^cw`
    into `dst .. dst + cw - 1`, preserving `src` and restoring scratch `p .. p + cw - 1`. -/
def tallyFalseG (src dst : Nat) : Nat → Nat → Nat → List AG
  | 0, _, _ => []
  | S + 1, cw, p =>
      ([.x src] ++ cincG src dst cw p ++ [.x src]) ++ tallyFalseG (src + 1) dst S cw p

theorem length_tallyFalseG_le : ∀ (src dst S cw p : Nat),
    (tallyFalseG src dst S cw p).length ≤ S * (3 * cw + 2)
  | _, _, 0, _, _ => by simp [tallyFalseG]
  | src, dst, S + 1, cw, p => by
    simp only [tallyFalseG, List.length_append, List.length_cons, List.length_nil]
    have h1 := length_cincG_le src dst cw p
    have h2 := length_tallyFalseG_le (src + 1) dst S cw p
    rw [Nat.succ_mul]
    omega

theorem tallyFalseG_touch : ∀ (src dst S cw p : Nat),
    Touch (fun i => (src ≤ i ∧ i < src + S) ∨ (dst ≤ i ∧ i < dst + cw) ∨ (p ≤ i ∧ i < p + cw))
      (tallyFalseG src dst S cw p)
  | _, _, 0, _, _ => fun _ h => by simp [tallyFalseG] at h
  | src, dst, S + 1, cw, p => by
    unfold tallyFalseG
    refine touch_append (touch_append (touch_append ?_ ?_) ?_) ?_
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp only [AG.all]; omega
    · exact touch_mono (fun i hi => by rcases hi with h | h | h <;> omega)
        (cincG_touch src dst cw p)
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp only [AG.all]; omega
    · exact touch_mono (fun i hi => by rcases hi with h | h | h <;> omega)
        (tallyFalseG_touch (src + 1) dst S cw p)

theorem tallyFalseG_valid : ∀ (src dst S cw p : Nat),
    Out src S dst cw → Out src S p cw → Out dst cw p cw →
    Valid (tallyFalseG src dst S cw p)
  | _, _, 0, _, _, _, _, _ => fun _ h => by simp [tallyFalseG] at h
  | src, dst, S + 1, cw, p, hsd, hsp, hdp => by
    unfold Out at hsd hsp hdp
    unfold tallyFalseG
    refine valid_append (valid_append (valid_append ?_ ?_) ?_) ?_
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; trivial
    · exact cincG_valid src dst cw p (by omega) (by omega) (by unfold Out; omega)
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; trivial
    · exact tallyFalseG_valid (src + 1) dst S cw p (by unfold Out; omega) (by unfold Out; omega)
        (by unfold Out; omega)

/-- Read `n` consecutive wires `src .. src + n - 1` of `σ` as a `List Bool`. -/
def readBits (σ : Asg) : Nat → Nat → List Bool
  | _, 0 => []
  | src, n + 1 => σ src :: readBits σ (src + 1) n

theorem readBits_length (σ : Asg) : ∀ (src n : Nat), (readBits σ src n).length = n
  | _, 0 => rfl
  | src, n + 1 => by simp [readBits, readBits_length σ (src + 1) n]

theorem readBits_take (σ : Asg) : ∀ (src m n : Nat),
    (readBits σ src (m + n)).take m = readBits σ src m
  | _, 0, _ => rfl
  | src, m + 1, n => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp [readBits, readBits_take σ (src + 1) m n]

theorem readBits_drop (σ : Asg) : ∀ (src m n : Nat),
    (readBits σ src (m + n)).drop m = readBits σ (src + m) n
  | _, 0, _ => by simp [readBits]
  | src, m + 1, n => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [readBits, List.drop_succ_cons]
    rw [readBits_drop σ (src + 1) m n, show src + 1 + m = src + (m + 1) by omega]

theorem tallyFalseG_spec : ∀ (src dst S cw p : Nat),
    Out src S dst cw → Out src S p cw → Out dst cw p cw →
    ∀ (σ : Asg), (∀ i, p ≤ i → i < p + cw → σ i = false) →
      val (run (tallyFalseG src dst S cw p) σ) dst cw =
        (val σ dst cw + cntF (readBits σ src S)) % 2 ^ cw ∧
      ∀ i, ¬ (dst ≤ i ∧ i < dst + cw) → run (tallyFalseG src dst S cw p) σ i = σ i
  | _, dst, 0, cw, _, _, _, _, σ, _ =>
    ⟨by simp [tallyFalseG, readBits, cntF, Nat.mod_eq_of_lt (val_lt σ dst cw)], fun _ _ => rfl⟩
  | src, dst, S + 1, cw, p, hsd, hsp, hdp, σ, hz => by
    unfold Out at hsd hsp hdp
    set σ1 := run [AG.x src] σ
    have hσ1 : ∀ i, σ1 i = if i = src then !σ src else σ i := by
      intro i; by_cases hi : i = src <;> simp [σ1, run_cons, run_nil, AG.step, hi]
    have hinc := cincG_spec src dst cw p (by omega) (by omega) (by unfold Out; omega) σ1
      (fun i h1 h2 => by rw [hσ1 i, ite_f (by omega)]; exact hz i h1 h2)
    set σ2 := run (cincG src dst cw p) σ1
    set σ3 := run [AG.x src] σ2
    have hσ3_out : ∀ i, ¬ (dst ≤ i ∧ i < dst + cw) → σ3 i = σ i := by
      intro i hi
      simp only [σ3, run_cons, run_nil, AG.step]
      by_cases hs : i = src
      · rw [hs, ite_t rfl, hinc.2 src (by omega), hσ1 src, ite_t rfl, Bool.not_not]
      · rw [ite_f hs, hinc.2 i hi, hσ1 i, ite_f hs]
    have hσ3_val : val σ3 dst cw = (val σ dst cw + (!σ src).toNat) % 2 ^ cw := by
      have h32 : val σ3 dst cw = val σ2 dst cw :=
        val_congr (fun i h1 h2 => by
          simp only [σ3, run_cons, run_nil, AG.step, ite_f (show i ≠ src by omega)])
      have h10 : val σ1 dst cw = val σ dst cw :=
        val_congr (fun i h1 h2 => by rw [hσ1 i, ite_f (by omega)])
      rw [h32, hinc.1, h10, hσ1 src, ite_t rfl]
    have hih := tallyFalseG_spec (src + 1) dst S cw p (by unfold Out; omega) (by unfold Out; omega)
      (by unfold Out; omega) σ3 (fun i h1 h2 => by rw [hσ3_out i (by omega)]; exact hz i h1 h2)
    have hrb : readBits σ3 (src + 1) S = readBits σ (src + 1) S := by
      have hcongr : ∀ (a n : Nat), (∀ j, a ≤ j → j < a + n → σ3 j = σ j) →
          readBits σ3 a n = readBits σ a n := by
        intro a n
        induction n generalizing a with
        | zero => intro _; rfl
        | succ m ih =>
          intro h
          simp only [readBits, h a (Nat.le_refl _) (by omega),
            ih (a + 1) (fun j h1 h2 => h j (by omega) (by omega))]
      exact hcongr (src + 1) S (fun j h1 h2 => hσ3_out j (by omega))
    have hrun : run (tallyFalseG src dst (S + 1) cw p) σ =
        run (tallyFalseG (src + 1) dst S cw p) σ3 := by
      simp only [tallyFalseG, run_append]; rfl
    rw [hrun]
    refine ⟨?_, ?_⟩
    · rw [hih.1, hrb, hσ3_val, Nat.mod_add_mod]
      simp only [readBits]
      cases σ src <;> simp [cntF] <;> congr 1 <;> omega
    · intro i hi
      rw [hih.2 i hi, hσ3_out i hi]

/-- XOR the low `cw` bits of a compile-time constant `x` into `dst .. dst + cw - 1`. -/
def loadConstG (x dst : Nat) : Nat → List AG
  | 0 => []
  | k + 1 => loadConstG x dst k ++ if natBit x k then [.x (dst + k)] else []

theorem length_loadConstG_le (x dst : Nat) : ∀ (cw : Nat), (loadConstG x dst cw).length ≤ cw
  | 0 => by simp [loadConstG]
  | k + 1 => by
    simp only [loadConstG, List.length_append]
    have ih := length_loadConstG_le x dst k
    cases natBit x k <;> simp <;> omega

theorem loadConstG_touch (x dst : Nat) : ∀ (cw : Nat),
    Touch (fun i => dst ≤ i ∧ i < dst + cw) (loadConstG x dst cw)
  | 0 => fun _ h => by simp [loadConstG] at h
  | k + 1 => by
    unfold loadConstG
    refine touch_append (touch_mono (fun i hi => by omega) (loadConstG_touch x dst k)) ?_
    cases natBit x k
    · intro g hg; simp at hg
    · intro g hg; simp only [↓reduceIte, List.mem_singleton] at hg; subst hg; simp only [AG.all]; omega

theorem loadConstG_valid (x dst : Nat) : ∀ (cw : Nat), Valid (loadConstG x dst cw)
  | 0 => fun _ h => by simp [loadConstG] at h
  | k + 1 => by
    unfold loadConstG
    refine valid_append (loadConstG_valid x dst k) ?_
    cases natBit x k
    · intro g hg; simp at hg
    · intro g hg; simp only [↓reduceIte, List.mem_singleton] at hg; subst hg; trivial

theorem loadConstG_spec (x dst : Nat) : ∀ (cw : Nat) (σ : Asg) (i : Nat),
    run (loadConstG x dst cw) σ i =
      if dst ≤ i ∧ i < dst + cw then σ i ^^ natBit x (i - dst) else σ i
  | 0, σ, i => by simp only [loadConstG, run_nil, Nat.add_zero]; rw [ite_f (by omega)]
  | k + 1, σ, i => by
    unfold loadConstG
    rw [run_append]
    cases hb : natBit x k
    · simp only [Bool.false_eq_true, ↓reduceIte, run_nil]
      rw [loadConstG_spec x dst k σ i]
      by_cases hlt : dst ≤ i ∧ i < dst + k
      · rw [ite_t hlt, ite_t (by omega)]
      · by_cases heq : i = dst + k
        · subst heq; simp [hb]
        · rw [ite_f hlt, ite_f (by omega)]
    · simp only [↓reduceIte, run_cons, run_nil, AG.step]
      by_cases heq : i = dst + k
      · subst heq
        rw [ite_t rfl, loadConstG_spec x dst k σ (dst + k), ite_f (by omega), ite_t (by omega)]
        simp [hb]
      · rw [ite_f heq, loadConstG_spec x dst k σ i]
        by_cases hlt : dst ≤ i ∧ i < dst + k
        · rw [ite_t hlt, ite_t (by omega)]
        · rw [ite_f hlt, ite_f (by omega)]

theorem loadConstG_val (x dst cw : Nat) (hx : x < 2 ^ cw) (σ : Asg)
    (hz : ∀ i, dst ≤ i → i < dst + cw → σ i = false) :
    val (run (loadConstG x dst cw) σ) dst cw = x := by
  have hbits : ∀ j, j < cw → run (loadConstG x dst cw) σ (dst + j) = natBit x j := by
    intro j hj
    rw [loadConstG_spec x dst cw σ (dst + j), ite_t (by omega),
      hz (dst + j) (by omega) (by omega), Nat.add_sub_cancel_left, Bool.false_xor]
  clear hz
  generalize run (loadConstG x dst cw) σ = τ at hbits ⊢
  induction cw generalizing x dst with
  | zero => simp [val]; omega
  | succ k ih =>
    simp only [val]
    have h0 := hbits 0 (Nat.succ_pos k)
    simp only [Nat.add_zero, natBit, Nat.pow_zero, Nat.div_one] at h0
    rw [h0]
    have hhi := ih (x / 2) (dst + 1) (by rw [Nat.pow_succ] at hx; omega) (fun j hj => by
      have := hbits (j + 1) (by omega)
      rw [show dst + (j + 1) = dst + 1 + j by omega] at this
      rw [this]
      simp only [natBit, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul])
    rw [hhi]
    cases hodd : (x % 2 == 1) <;> simp_all <;> omega

/-- Clean-ancilla comparator flag: XORs `decide (val σ B cw ≤ val σ A cw)` into `out`,
    preserving `A, B` and restoring all `geqSize cw = 3 * cw + 1` scratch wires at `p`. -/
def geqFlagG (A B out cw p : Nat) : List AG :=
  geqG A B cw p ++ [.cx (p + 2 * cw) out] ++ (geqG A B cw p).reverse

theorem length_geqG_le (A B cw p : Nat) : (geqG A B cw p).length ≤ 14 * cw + 1 := by
  unfold geqG
  simp only [List.length_append, List.length_cons, List.length_nil]
  have h1 : (copyG B p cw).length = cw := by
    induction cw generalizing B p with
    | zero => rfl
    | succ k ih => simp [copyG, ih]
  have h2 : (notG p cw).length = cw := by
    clear h1
    induction cw generalizing p with
    | zero => rfl
    | succ k ih => simp [notG, ih]
  have h3 : (addG A p (p + cw) (p + 2 * cw + 1) cw).length = 6 * cw := by
    have ha : ∀ (a b c s n : Nat), (addG a b c s n).length = 6 * n := by
      intro a b c s n
      induction n generalizing a b c s with
      | zero => rfl
      | succ k ih => simp [addG, ih]; omega
    exact ha _ _ _ _ _
  omega

theorem length_geqFlagG_le (A B out cw p : Nat) :
    (geqFlagG A B out cw p).length ≤ 28 * cw + 3 := by
  unfold geqFlagG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  have h := length_geqG_le A B cw p
  omega

theorem geqFlagG_touch (A B out cw p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + geqSize cw) ∨ i = out ∨
      (A ≤ i ∧ i < A + cw) ∨ (B ≤ i ∧ i < B + cw)) (geqFlagG A B out cw p) := by
  unfold geqFlagG
  have ht : Touch (fun i => (p ≤ i ∧ i < p + geqSize cw) ∨ i = out ∨
      (A ≤ i ∧ i < A + cw) ∨ (B ≤ i ∧ i < B + cw)) (geqG A B cw p) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))) (geqG_touch A B cw p)
  refine touch_append (touch_append ht ?_) (touch_reverse ht)
  intro g hg; simp only [List.mem_singleton] at hg; subst hg
  simp only [AG.all, geqSize]; exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inr (Or.inl trivial)⟩

theorem geqFlagG_valid (A B out cw p : Nat)
    (hA : Out A cw p (geqSize cw)) (hB : Out B cw p (geqSize cw))
    (hout : out < p ∨ p + geqSize cw ≤ out) :
    Valid (geqFlagG A B out cw p) := by
  unfold geqFlagG
  have hv := geqG_valid A B cw p hA hB
  refine valid_append (valid_append hv ?_) (valid_reverse hv)
  intro g hg; simp only [List.mem_singleton] at hg; subst hg
  simp only [AG.ok, geqSize] at *; omega

theorem geqFlagG_spec (A B out cw p : Nat)
    (hA : Out A cw p (geqSize cw)) (hB : Out B cw p (geqSize cw))
    (houtP : out < p ∨ p + geqSize cw ≤ out)
    (houtA : out < A ∨ A + cw ≤ out) (houtB : out < B ∨ B + cw ≤ out)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + geqSize cw → σ i = false) :
    run (geqFlagG A B out cw p) σ = fun i =>
      if i = out then σ out ^^ decide (val σ B cw ≤ val σ A cw) else σ i := by
  have hv := geqG_valid A B cw p hA hB
  have hgs := geq_spec A B cw p σ hA hB hz
  have htouch : Touch (fun i => i ≠ out) (geqG A B cw p) :=
    touch_mono (fun i hi => by rcases hi with h | h | h <;> omega) (geqG_touch A B cw p)
  have hwrites : WritesIn (fun i => i ≠ out) (geqG A B cw p).reverse :=
    writes_of_touch (touch_reverse htouch)
  set σ1 := run (geqG A B cw p) σ
  have hout1 : σ1 out = σ out := hgs.1 out (by omega)
  have hflag : σ1 (p + 2 * cw) = decide (val σ B cw ≤ val σ A cw) := hgs.2.1
  unfold geqFlagG
  rw [run_append, run_append]
  set σ2 := run [AG.cx (p + 2 * cw) out] σ1
  have hσ2 : ∀ i, σ2 i = if i = out then σ out ^^ decide (val σ B cw ≤ val σ A cw) else σ1 i := by
    intro i; simp only [σ2, run_cons, run_nil, AG.step]
    by_cases hi : i = out
    · rw [hi, ite_t rfl, ite_t rfl, hout1, hflag]
    · rw [ite_f hi, ite_f hi]
  funext i
  by_cases hi : i = out
  · rw [hi, run_frame hwrites σ2 (by simp), hσ2 out, ite_t rfl, ite_t rfl]
  · rw [ite_f hi]
    have hloc := run_local (touch_reverse htouch) (σ := σ2) (τ := σ1)
      (fun j hj => by rw [hσ2 j, ite_f hj]) i hi
    rw [hloc]
    exact congrFun (run_reverse hv σ) i

private theorem run_pol_x (c : Nat) (b : Bool) (τ : Asg) (j : Nat) :
    run (if b then [] else [AG.x c]) τ j =
      if j = c then (if b then τ c else !τ c) else τ j := by
  by_cases h : j = c <;> cases b <;> simp [run_cons, run_nil, AG.step, h]

private theorem run_pol_x_rev (c : Nat) (b : Bool) (τ : Asg) (j : Nat) :
    run (if b then [] else [AG.x c]).reverse τ j =
      if j = c then (if b then τ c else !τ c) else τ j := by
  by_cases h : j = c <;> cases b <;> simp [run_cons, run_nil, AG.step, h]

/-- 2-controlled X with polarity bits `b0, b1` (0 scratch wires, ≤ 5 gates). -/
def mctrl2G (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (tgt : Nat) : List AG :=
  let pre := (if b0 then [] else [.x c0]) ++ (if b1 then [] else [.x c1])
  pre ++ [.ccx c0 c1 tgt] ++ pre.reverse

theorem length_mctrl2G_le (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (tgt : Nat) :
    (mctrl2G c0 b0 c1 b1 tgt).length ≤ 5 := by
  unfold mctrl2G; cases b0 <;> cases b1 <;> simp

theorem mctrl2G_touch (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (tgt : Nat) :
    Touch (fun i => i = c0 ∨ i = c1 ∨ i = tgt) (mctrl2G c0 b0 c1 b1 tgt) := by
  unfold mctrl2G
  have hp : Touch (fun i => i = c0 ∨ i = c1 ∨ i = tgt)
      ((if b0 then [] else [.x c0]) ++ (if b1 then [] else [.x c1])) := by
    refine touch_append ?_ ?_
    · cases b0 <;> (intro g hg; simp at hg; try (subst hg; simp [AG.all]))
    · cases b1 <;> (intro g hg; simp at hg; try (subst hg; simp [AG.all]))
  refine touch_append (touch_append hp ?_) (touch_reverse hp)
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.all]

theorem mctrl2G_valid (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (tgt : Nat)
    (h0t : c0 ≠ tgt) (h1t : c1 ≠ tgt) :
    Valid (mctrl2G c0 b0 c1 b1 tgt) := by
  unfold mctrl2G
  have hp : Valid ((if b0 then [] else [.x c0]) ++ (if b1 then [] else [.x c1])) := by
    refine valid_append ?_ ?_
    · cases b0 <;> (intro g hg; simp at hg; try (subst hg; trivial))
    · cases b1 <;> (intro g hg; simp at hg; try (subst hg; trivial))
  refine valid_append (valid_append hp ?_) (valid_reverse hp)
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.ok, h0t, h1t]

theorem mctrl2G_spec (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (tgt : Nat)
    (h01 : c0 ≠ c1) (h0t : c0 ≠ tgt) (h1t : c1 ≠ tgt) (σ : Asg) :
    run (mctrl2G c0 b0 c1 b1 tgt) σ = fun i =>
      if i = tgt then σ tgt ^^ ((σ c0 == b0) && (σ c1 == b1)) else σ i := by
  let pre := (if b0 then [] else [AG.x c0]) ++ (if b1 then [] else [AG.x c1])
  have hpre : ∀ (τ : Asg) (i : Nat), run pre τ i =
      if i = c0 then (if b0 then τ c0 else !τ c0)
      else if i = c1 then (if b1 then τ c1 else !τ c1)
      else τ i := by
    intro τ i
    simp only [pre, run_append, run_pol_x]
    by_cases h0 : i = c0
    · subst h0; simp [h01]
    · by_cases h1 : i = c1
      · subst h1; simp [h01.symm]
      · simp [h0, h1]
  have hpre_rev : ∀ (τ : Asg), run pre.reverse τ = run pre τ := by
    intro τ; funext i
    rw [hpre τ i]
    simp only [pre, List.reverse_append, run_append, run_pol_x_rev]
    by_cases h0 : i = c0
    · subst h0; simp [h01]
    · by_cases h1 : i = c1
      · subst h1; simp [h01.symm]
      · simp [h0, h1]
  unfold mctrl2G
  change run (pre ++ [AG.ccx c0 c1 tgt] ++ pre.reverse) σ = _
  rw [run_append, run_append, hpre_rev]
  set σ1 := run pre σ
  have ht1 : σ1 tgt = σ tgt := by rw [show σ1 tgt = run pre σ tgt from rfl, hpre]; simp [h0t.symm, h1t.symm]
  have hc0 : σ1 c0 = (σ c0 == b0) := by
    rw [show σ1 c0 = run pre σ c0 from rfl, hpre]; simp; cases b0 <;> cases σ c0 <;> decide
  have hc1 : σ1 c1 = (σ c1 == b1) := by
    rw [show σ1 c1 = run pre σ c1 from rfl, hpre]; simp [h01.symm]; cases b1 <;> cases σ c1 <;> decide
  funext i
  rw [hpre]
  simp only [run_cons, run_nil, AG.step]
  by_cases hi : i = tgt
  · rw [hi, ite_t rfl, ite_f h0t.symm, ite_f h1t.symm, ite_t rfl, ht1, hc0, hc1]
  · rw [ite_f hi, ite_f h0t, ite_f h1t, ite_f hi]
    by_cases h0 : i = c0
    · rw [h0]; simp only [↓reduceIte, show σ1 c0 = run pre σ c0 from rfl, hpre]; cases b0 <;> simp
    · by_cases h1 : i = c1
      · rw [h1]; simp only [show c1 ≠ c0 from h01.symm, ↓reduceIte, show σ1 c1 = run pre σ c1 from rfl, hpre]; cases b1 <;> simp
      · simp [h0, h1, show σ1 i = run pre σ i from rfl, hpre]

/-- 3-controlled X with polarity bits `b0, b1, b2` using 1 clean scratch wire `p` (≤ 9 gates). -/
def mctrl3G (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (c2 : Nat) (b2 : Bool)
    (tgt p : Nat) : List AG :=
  let pre := (if b0 then [] else [.x c0]) ++ (if b1 then [] else [.x c1]) ++
    (if b2 then [] else [.x c2])
  pre ++ [.ccx c0 c1 p, .ccx p c2 tgt, .ccx c0 c1 p] ++ pre.reverse

theorem length_mctrl3G_le (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (c2 : Nat) (b2 : Bool)
    (tgt p : Nat) : (mctrl3G c0 b0 c1 b1 c2 b2 tgt p).length ≤ 9 := by
  unfold mctrl3G; cases b0 <;> cases b1 <;> cases b2 <;> simp

theorem mctrl3G_touch (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (c2 : Nat) (b2 : Bool)
    (tgt p : Nat) :
    Touch (fun i => i = c0 ∨ i = c1 ∨ i = c2 ∨ i = tgt ∨ i = p)
      (mctrl3G c0 b0 c1 b1 c2 b2 tgt p) := by
  unfold mctrl3G
  have hp : Touch (fun i => i = c0 ∨ i = c1 ∨ i = c2 ∨ i = tgt ∨ i = p)
      ((if b0 then [] else [.x c0]) ++ (if b1 then [] else [.x c1]) ++ (if b2 then [] else [.x c2])) := by
    refine touch_append (touch_append ?_ ?_) ?_
    · cases b0 <;> (intro g hg; simp at hg; try (subst hg; simp [AG.all]))
    · cases b1 <;> (intro g hg; simp at hg; try (subst hg; simp [AG.all]))
    · cases b2 <;> (intro g hg; simp at hg; try (subst hg; simp [AG.all]))
  refine touch_append (touch_append hp ?_) (touch_reverse hp)
  intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp [AG.all]

theorem mctrl3G_valid (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (c2 : Nat) (b2 : Bool)
    (tgt p : Nat)
    (h0p : c0 ≠ p) (h1p : c1 ≠ p)
    (hpt : p ≠ tgt) (h2t : c2 ≠ tgt) :
    Valid (mctrl3G c0 b0 c1 b1 c2 b2 tgt p) := by
  unfold mctrl3G
  have hp : Valid ((if b0 then [] else [.x c0]) ++ (if b1 then [] else [.x c1]) ++
      (if b2 then [] else [.x c2])) := by
    refine valid_append (valid_append ?_ ?_) ?_
    · cases b0 <;> (intro g hg; simp at hg; try (subst hg; trivial))
    · cases b1 <;> (intro g hg; simp at hg; try (subst hg; trivial))
    · cases b2 <;> (intro g hg; simp at hg; try (subst hg; trivial))
  refine valid_append (valid_append hp ?_) (valid_reverse hp)
  intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp [AG.ok, h0p, h1p, hpt, h2t]

theorem mctrl3G_spec (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (c2 : Nat) (b2 : Bool)
    (tgt p : Nat)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (h0t : c0 ≠ tgt) (h1t : c1 ≠ tgt) (h2t : c2 ≠ tgt)
    (h0p : c0 ≠ p) (h1p : c1 ≠ p) (h2p : c2 ≠ p) (hpt : p ≠ tgt)
    (σ : Asg) (hz : σ p = false) :
    run (mctrl3G c0 b0 c1 b1 c2 b2 tgt p) σ = fun i =>
      if i = tgt then σ tgt ^^ ((σ c0 == b0) && (σ c1 == b1) && (σ c2 == b2)) else σ i := by
  let pre := (if b0 then [] else [AG.x c0]) ++ (if b1 then [] else [AG.x c1]) ++
    (if b2 then [] else [AG.x c2])
  have hpre : ∀ (τ : Asg) (i : Nat), run pre τ i =
      if i = c0 then (if b0 then τ c0 else !τ c0)
      else if i = c1 then (if b1 then τ c1 else !τ c1)
      else if i = c2 then (if b2 then τ c2 else !τ c2)
      else τ i := by
    intro τ i
    simp only [pre, run_append, run_pol_x]
    by_cases h0 : i = c0
    · subst h0; simp [h01, h02]
    · by_cases h1 : i = c1
      · subst h1; simp [h01.symm, h12]
      · by_cases h2 : i = c2
        · subst h2; simp [h02.symm, h12.symm]
        · simp [h0, h1, h2]
  have hpre_rev : ∀ (τ : Asg), run pre.reverse τ = run pre τ := by
    intro τ; funext i
    rw [hpre τ i]
    simp only [pre, List.reverse_append, run_append, run_pol_x_rev]
    by_cases h0 : i = c0
    · subst h0; simp [h01, h02]
    · by_cases h1 : i = c1
      · subst h1; simp [h01.symm, h12]
      · by_cases h2 : i = c2
        · subst h2; simp [h02.symm, h12.symm]
        · simp [h0, h1, h2]
  unfold mctrl3G
  change run (pre ++ [AG.ccx c0 c1 p, AG.ccx p c2 tgt, AG.ccx c0 c1 p] ++ pre.reverse) σ = _
  rw [run_append, run_append, hpre_rev]
  set σ1 := run pre σ
  have hp1 : σ1 p = false := by
    rw [show σ1 p = run pre σ p from rfl, hpre σ p]
    simp [h0p.symm, h1p.symm, h2p.symm, hz]
  have ht1 : σ1 tgt = σ tgt := by
    rw [show σ1 tgt = run pre σ tgt from rfl, hpre σ tgt]
    simp [h0t.symm, h1t.symm, h2t.symm]
  have hmid : ∀ i, run [AG.ccx c0 c1 p, AG.ccx p c2 tgt, AG.ccx c0 c1 p] σ1 i =
      if i = tgt then σ1 tgt ^^ (σ1 c0 && σ1 c1 && σ1 c2) else σ1 i := by
    intro i
    simp only [run_cons, run_nil, AG.step]
    by_cases hi : i = tgt
    · subst hi; simp [hpt.symm, h0p, h1p, h2p, hp1]
    · by_cases hp : i = p
      · subst hp; simp [hpt, h0p, h1p, h0t, h1t, h2t, hp1, Bool.xor_self]
      · simp [hi, hp]
  funext i
  rw [hpre]
  by_cases hi : i = tgt
  · subst hi
    simp only [h0t.symm, h1t.symm, h2t.symm, ↓reduceIte]
    rw [hmid i, ite_t rfl, ht1]
    have hc0 : σ1 c0 = (σ c0 == b0) := by
      rw [show σ1 c0 = run pre σ c0 from rfl, hpre σ c0]; simp; cases b0 <;> cases σ c0 <;> decide
    have hc1 : σ1 c1 = (σ c1 == b1) := by
      rw [show σ1 c1 = run pre σ c1 from rfl, hpre σ c1]; simp [h01.symm]; cases b1 <;> cases σ c1 <;> decide
    have hc2 : σ1 c2 = (σ c2 == b2) := by
      rw [show σ1 c2 = run pre σ c2 from rfl, hpre σ c2]; simp [h02.symm, h12.symm]; cases b2 <;> cases σ c2 <;> decide
    rw [hc0, hc1, hc2]
  · simp only [hi, ↓reduceIte]
    have hm := hmid i; rw [ite_f hi] at hm
    rw [hmid c0, ite_f h0t, hmid c1, ite_f h1t, hmid c2, ite_f h2t, hm]
    by_cases h0 : i = c0
    · rw [h0]; simp only [↓reduceIte, show σ1 c0 = run pre σ c0 from rfl, hpre σ c0]; cases b0 <;> simp
    · by_cases h1 : i = c1
      · rw [h1]; simp only [show c1 ≠ c0 from h01.symm, ↓reduceIte, show σ1 c1 = run pre σ c1 from rfl, hpre σ c1]; cases b1 <;> simp
      · by_cases h2 : i = c2
        · rw [h2]; simp only [show c2 ≠ c0 from h02.symm, show c2 ≠ c1 from h12.symm, ↓reduceIte, show σ1 c2 = run pre σ c2 from rfl, hpre σ c2]; cases b2 <;> simp
        · simp [h0, h1, h2, show σ1 i = run pre σ i from rfl, hpre σ i]

/-- 4-controlled X with polarity bits `b0, b1, b2, b3` using 2 clean scratch wires `p, p + 1`
    (≤ 13 gates). -/
def mctrl4G (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (c2 : Nat) (b2 : Bool)
    (c3 : Nat) (b3 : Bool) (tgt p : Nat) : List AG :=
  let pre := (if b0 then [] else [.x c0]) ++ (if b1 then [] else [.x c1]) ++
    (if b2 then [] else [.x c2]) ++ (if b3 then [] else [.x c3])
  pre ++ [.ccx c0 c1 p, .ccx p c2 (p + 1), .ccx (p + 1) c3 tgt,
    .ccx p c2 (p + 1), .ccx c0 c1 p] ++ pre.reverse

theorem length_mctrl4G_le (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (c2 : Nat) (b2 : Bool)
    (c3 : Nat) (b3 : Bool) (tgt p : Nat) :
    (mctrl4G c0 b0 c1 b1 c2 b2 c3 b3 tgt p).length ≤ 13 := by
  unfold mctrl4G; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp

theorem mctrl4G_touch (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (c2 : Nat) (b2 : Bool)
    (c3 : Nat) (b3 : Bool) (tgt p : Nat) :
    Touch (fun i => i = c0 ∨ i = c1 ∨ i = c2 ∨ i = c3 ∨ i = tgt ∨ i = p ∨ i = p + 1)
      (mctrl4G c0 b0 c1 b1 c2 b2 c3 b3 tgt p) := by
  unfold mctrl4G
  have hp : Touch (fun i => i = c0 ∨ i = c1 ∨ i = c2 ∨ i = c3 ∨ i = tgt ∨ i = p ∨ i = p + 1)
      ((if b0 then [] else [.x c0]) ++ (if b1 then [] else [.x c1]) ++
       (if b2 then [] else [.x c2]) ++ (if b3 then [] else [.x c3])) := by
    refine touch_append (touch_append (touch_append ?_ ?_) ?_) ?_
    · cases b0 <;> (intro g hg; simp at hg; try (subst hg; simp [AG.all]))
    · cases b1 <;> (intro g hg; simp at hg; try (subst hg; simp [AG.all]))
    · cases b2 <;> (intro g hg; simp at hg; try (subst hg; simp [AG.all]))
    · cases b3 <;> (intro g hg; simp at hg; try (subst hg; simp [AG.all]))
  refine touch_append (touch_append hp ?_) (touch_reverse hp)
  intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [AG.all]

theorem mctrl4G_valid (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (c2 : Nat) (b2 : Bool)
    (c3 : Nat) (b3 : Bool) (tgt p : Nat)
    (h0p : c0 ≠ p) (h1p : c1 ≠ p)
    (h2p1 : c2 ≠ p + 1)
    (hp1t : p + 1 ≠ tgt) (h3t : c3 ≠ tgt) :
    Valid (mctrl4G c0 b0 c1 b1 c2 b2 c3 b3 tgt p) := by
  unfold mctrl4G
  have hp : Valid ((if b0 then [] else [.x c0]) ++ (if b1 then [] else [.x c1]) ++
      (if b2 then [] else [.x c2]) ++ (if b3 then [] else [.x c3])) := by
    refine valid_append (valid_append (valid_append ?_ ?_) ?_) ?_
    · cases b0 <;> (intro g hg; simp at hg; try (subst hg; trivial))
    · cases b1 <;> (intro g hg; simp at hg; try (subst hg; trivial))
    · cases b2 <;> (intro g hg; simp at hg; try (subst hg; trivial))
    · cases b3 <;> (intro g hg; simp at hg; try (subst hg; trivial))
  refine valid_append (valid_append hp ?_) (valid_reverse hp)
  intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    simp [AG.ok, h0p, h1p, h2p1, hp1t, h3t, show p ≠ p + 1 by omega]

theorem mctrl4G_spec (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (c2 : Nat) (b2 : Bool)
    (c3 : Nat) (b3 : Bool) (tgt p : Nat)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h03 : c0 ≠ c3) (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    (h0t : c0 ≠ tgt) (h1t : c1 ≠ tgt) (h2t : c2 ≠ tgt) (h3t : c3 ≠ tgt)
    (h0p : c0 ≠ p) (h1p : c1 ≠ p) (h2p : c2 ≠ p) (h3p : c3 ≠ p) (hpt : p ≠ tgt)
    (h0p1 : c0 ≠ p + 1) (h1p1 : c1 ≠ p + 1) (h2p1 : c2 ≠ p + 1) (h3p1 : c3 ≠ p + 1)
    (hp1t : p + 1 ≠ tgt)
    (σ : Asg) (hz0 : σ p = false) (hz1 : σ (p + 1) = false) :
    run (mctrl4G c0 b0 c1 b1 c2 b2 c3 b3 tgt p) σ = fun i =>
      if i = tgt then
        σ tgt ^^ ((σ c0 == b0) && (σ c1 == b1) && (σ c2 == b2) && (σ c3 == b3))
      else σ i := by
  let pre := (if b0 then [] else [AG.x c0]) ++ (if b1 then [] else [AG.x c1]) ++
    (if b2 then [] else [AG.x c2]) ++ (if b3 then [] else [AG.x c3])
  have hpre : ∀ (τ : Asg) (i : Nat), run pre τ i =
      if i = c0 then (if b0 then τ c0 else !τ c0)
      else if i = c1 then (if b1 then τ c1 else !τ c1)
      else if i = c2 then (if b2 then τ c2 else !τ c2)
      else if i = c3 then (if b3 then τ c3 else !τ c3)
      else τ i := by
    intro τ i
    simp only [pre, run_append, run_pol_x]
    by_cases h0 : i = c0
    · subst h0; simp [h01, h02, h03]
    · by_cases h1 : i = c1
      · subst h1; simp [h01.symm, h12, h13]
      · by_cases h2 : i = c2
        · subst h2; simp [h02.symm, h12.symm, h23]
        · by_cases h3 : i = c3
          · subst h3; simp [h03.symm, h13.symm, h23.symm]
          · simp [h0, h1, h2, h3]
  have hpre_rev : ∀ (τ : Asg), run pre.reverse τ = run pre τ := by
    intro τ; funext i
    rw [hpre τ i]
    simp only [pre, List.reverse_append, run_append, run_pol_x_rev]
    by_cases h0 : i = c0
    · subst h0; simp [h01, h02, h03]
    · by_cases h1 : i = c1
      · subst h1; simp [h01.symm, h12, h13]
      · by_cases h2 : i = c2
        · subst h2; simp [h02.symm, h12.symm, h23]
        · by_cases h3 : i = c3
          · subst h3; simp [h03.symm, h13.symm, h23.symm]
          · simp [h0, h1, h2, h3]
  unfold mctrl4G
  change run (pre ++ [AG.ccx c0 c1 p, AG.ccx p c2 (p + 1), AG.ccx (p + 1) c3 tgt,
    AG.ccx p c2 (p + 1), AG.ccx c0 c1 p] ++ pre.reverse) σ = _
  rw [run_append, run_append, hpre_rev]
  set σ1 := run pre σ
  have hp0 : σ1 p = false := by
    rw [show σ1 p = run pre σ p from rfl, hpre σ p]
    simp [h0p.symm, h1p.symm, h2p.symm, h3p.symm, hz0]
  have hp1 : σ1 (p + 1) = false := by
    rw [show σ1 (p + 1) = run pre σ (p + 1) from rfl, hpre σ (p + 1)]
    simp [h0p1.symm, h1p1.symm, h2p1.symm, h3p1.symm, hz1]
  have ht1 : σ1 tgt = σ tgt := by
    rw [show σ1 tgt = run pre σ tgt from rfl, hpre σ tgt]
    simp [h0t.symm, h1t.symm, h2t.symm, h3t.symm]
  have hmid : ∀ i, run [AG.ccx c0 c1 p, AG.ccx p c2 (p + 1), AG.ccx (p + 1) c3 tgt,
      AG.ccx p c2 (p + 1), AG.ccx c0 c1 p] σ1 i =
      if i = tgt then σ1 tgt ^^ (σ1 c0 && σ1 c1 && σ1 c2 && σ1 c3) else σ1 i := by
    intro i
    simp only [run_cons, run_nil, AG.step]
    have hpp : p ≠ p + 1 := by omega
    by_cases hi : i = tgt
    · subst hi; simp [hpt.symm, hp1t.symm, hpp, hpp.symm, h0p, h1p, h2p, h3p, h0p1, h1p1, h2p1, h3p1, hp0, hp1]
    · by_cases hp : i = p
      · subst hp; simp [hpt, hp1t, hpp, hpp.symm, h0p, h1p, h2p, h3p, h0p1, h1p1, h2p1, h3p1, h0t, h1t, h2t, h3t, hp0, hp1, Bool.xor_self]
      · by_cases hq : i = p + 1
        · subst hq; simp [hpt, hp1t, hpp, hpp.symm, h0p, h1p, h2p, h3p, h0p1, h1p1, h2p1, h3p1, h0t, h1t, h2t, h3t, hp0, hp1, Bool.xor_self]
        · simp [hi, hp, hq]
  funext i
  rw [hpre]
  by_cases hi : i = tgt
  · subst hi
    simp only [h0t.symm, h1t.symm, h2t.symm, h3t.symm, ↓reduceIte]
    rw [hmid i, ite_t rfl, ht1]
    have hc0 : σ1 c0 = (σ c0 == b0) := by
      rw [show σ1 c0 = run pre σ c0 from rfl, hpre σ c0]; simp; cases b0 <;> cases σ c0 <;> decide
    have hc1 : σ1 c1 = (σ c1 == b1) := by
      rw [show σ1 c1 = run pre σ c1 from rfl, hpre σ c1]; simp [h01.symm]; cases b1 <;> cases σ c1 <;> decide
    have hc2 : σ1 c2 = (σ c2 == b2) := by
      rw [show σ1 c2 = run pre σ c2 from rfl, hpre σ c2]; simp [h02.symm, h12.symm]; cases b2 <;> cases σ c2 <;> decide
    have hc3 : σ1 c3 = (σ c3 == b3) := by
      rw [show σ1 c3 = run pre σ c3 from rfl, hpre σ c3]; simp [h03.symm, h13.symm, h23.symm]; cases b3 <;> cases σ c3 <;> decide
    rw [hc0, hc1, hc2, hc3]
  · simp only [hi, ↓reduceIte]
    have hm := hmid i; rw [ite_f hi] at hm
    rw [hmid c0, ite_f h0t, hmid c1, ite_f h1t, hmid c2, ite_f h2t, hmid c3, ite_f h3t, hm]
    by_cases h0 : i = c0
    · rw [h0]; simp only [↓reduceIte, show σ1 c0 = run pre σ c0 from rfl, hpre σ c0]; cases b0 <;> simp
    · by_cases h1 : i = c1
      · rw [h1]; simp only [show c1 ≠ c0 from h01.symm, ↓reduceIte, show σ1 c1 = run pre σ c1 from rfl, hpre σ c1]; cases b1 <;> simp
      · by_cases h2 : i = c2
        · rw [h2]; simp only [show c2 ≠ c0 from h02.symm, show c2 ≠ c1 from h12.symm, ↓reduceIte, show σ1 c2 = run pre σ c2 from rfl, hpre σ c2]; cases b2 <;> simp
        · by_cases h3 : i = c3
          · rw [h3]; simp only [show c3 ≠ c0 from h03.symm, show c3 ≠ c1 from h13.symm, show c3 ≠ c2 from h23.symm, ↓reduceIte, show σ1 c3 = run pre σ c3 from rfl, hpre σ c3]; cases b3 <;> simp
          · simp [h0, h1, h2, h3, show σ1 i = run pre σ i from rfl, hpre σ i]


/-! ## Part 3: Reversible `AG` Kitaev Decoder (`kitaevDecodeG`) -/

/-- Minimal counter width `cw` with `2 * S + 1 < 2 ^ cw`. -/
def kitaevCounterWidth (S : Nat) : Nat := Nat.log2 (2 * S + 1) + 1

theorem kitaevCounterWidth_spec (S : Nat) : 2 * S + 1 < 2 ^ kitaevCounterWidth S := by
  unfold kitaevCounterWidth
  exact Nat.lt_log2_self

theorem kitaevCounterWidth_ge_two (S : Nat) (hS : 1 ≤ S) : 2 ≤ kitaevCounterWidth S := by
  have h := kitaevCounterWidth_spec S
  by_contra hlt
  have : kitaevCounterWidth S = 0 ∨ kitaevCounterWidth S = 1 := by omega
  rcases this with h0 | h0 <;> rw [h0] at h <;> simp at h <;> omega

/-- Scratch workspace size for `kitaevDecodeG` (reused across all `L` levels!). -/
def kitaevDecodeSize (cw : Nat) : Nat := 7 * cw + 6

def kdOffF0 : Nat := 0
def kdOffF1 : Nat := 1
def kdOffF2 : Nat := 2
def kdOffF3 : Nat := 3
def kdOffF4 : Nat := 4
def kdOffKc : Nat := 5
def kdOffKs (cw : Nat) : Nat := 5 + cw
def kdOffAux (cw : Nat) : Nat := 5 + 2 * cw
def kdOffCst (cw : Nat) : Nat := 5 + 3 * cw
def kdOffWork (cw : Nat) : Nat := 5 + 4 * cw

private theorem length_addG_eq : ∀ (a b c s n : Nat), (addG a b c s n).length = 6 * n
  | _, _, _, _, 0 => rfl
  | a, b, c, s, k + 1 => by simp [addG, length_addG_eq (a + 1) (b + 1) (c + 1) (s + 1) k]; omega

private theorem length_copyG_eq : ∀ (s d n : Nat), (copyG s d n).length = n
  | _, _, 0 => rfl
  | s, d, k + 1 => by simp [copyG, length_copyG_eq (s + 1) (d + 1) k]

private theorem length_addCleanG_eq (a b c s o n : Nat) :
    (addCleanG a b c s o n).length = 13 * n + 1 := by
  unfold addCleanG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
    length_addG_eq, length_copyG_eq]
  omega

private theorem addCleanG_touch (a b c s o n : Nat) :
    Touch (fun i => (a ≤ i ∧ i < a + n) ∨ (b ≤ i ∧ i < b + n) ∨
      (c ≤ i ∧ i ≤ c + n) ∨ (s ≤ i ∧ i < s + n) ∨ (o ≤ i ∧ i ≤ o + n))
      (addCleanG a b c s o n) := by
  unfold addCleanG
  have ha : Touch (fun i => (a ≤ i ∧ i < a + n) ∨ (b ≤ i ∧ i < b + n) ∨
      (c ≤ i ∧ i ≤ c + n) ∨ (s ≤ i ∧ i < s + n) ∨ (o ≤ i ∧ i ≤ o + n)) (addG a b c s n) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))) (addG_touch a b c s n)
  refine touch_append (touch_append ha (touch_append ?_ ?_)) (touch_reverse ha)
  · exact touch_mono (fun i hi => by
      rcases hi with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩)))) (copyG_touch s o n)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp only [AG.all]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨by omega, Nat.le_refl _⟩)),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, Nat.le_refl _⟩)))⟩

private theorem addCleanG_valid (a b c s o n : Nat) (hd : DisjAdd a b c s n)
    (hso : s + n ≤ o ∨ o + n + 1 ≤ s) (hco : c + n + 1 ≤ o ∨ o + n + 1 ≤ c) :
    Valid (addCleanG a b c s o n) := by
  unfold addCleanG
  have ha := addG_valid a b c s n hd
  refine valid_append (valid_append ha (valid_append ?_ ?_)) (valid_reverse ha)
  · exact copyG_valid s o n (by omega)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp only [AG.ok]; omega

/-- Forward pass for one Kitaev level: tallies `kc = cntF (cos block)` into `kcReg` and
    `ks = cntF (sin block)` into `ksReg`, then computes the 5 unsigned sign flags
    `(s0, s1, s2, s3, s0neg)` into `p + 0 .. p + 4`, uncomputing all temporary registers
    `auxReg, cstReg, work` back to `false`. -/
def levelFlagsFwdG (osCos osSin S cw p : Nat) : List AG :=
  let kc := p + kdOffKc
  let ks := p + kdOffKs cw
  let aux := p + kdOffAux cw
  let cst := p + kdOffCst cw
  let work := p + kdOffWork cw
  -- 1. Tally cos and sin false-counts
  tallyFalseG osCos kc S cw work ++
  tallyFalseG osSin ks S cw work ++
  -- 2. Load S + 1 into cst, compute s0 (S+1 ≤ 2*kc), s1 (S+1 ≤ kc+ks), s2 (S+1 ≤ 2*ks)
  loadConstG (S + 1) cst cw ++
  -- 2a. s0: aux := 2 * kc (left shift by 1), compare cst ≤ aux, uncompute aux
  copyG kc (aux + 1) (cw - 1) ++
  geqFlagG aux cst (p + kdOffF0) cw work ++
  copyG kc (aux + 1) (cw - 1) ++
  -- 2b. s1: aux := kc + ks, compare cst ≤ aux, uncompute aux
  addCleanG kc ks work (work + cw) aux (cw - 1) ++
  geqFlagG aux cst (p + kdOffF1) cw work ++
  (addCleanG kc ks work (work + cw) aux (cw - 1)).reverse ++
  -- 2c. s2: aux := 2 * ks, compare cst ≤ aux, uncompute aux
  copyG ks (aux + 1) (cw - 1) ++
  geqFlagG aux cst (p + kdOffF2) cw work ++
  copyG ks (aux + 1) (cw - 1) ++
  -- Uncompute S + 1 from cst
  loadConstG (S + 1) cst cw ++
  -- 3. s3: kc + 1 ≤ ks  ↔  ¬(ks ≤ kc)
  [.x (p + kdOffF3)] ++
  geqFlagG kc ks (p + kdOffF3) cw work ++
  -- 4. s0neg: 2 * kc < S  ↔  ¬(S ≤ 2 * kc)
  loadConstG S cst cw ++
  copyG kc (aux + 1) (cw - 1) ++
  [.x (p + kdOffF4)] ++
  geqFlagG aux cst (p + kdOffF4) cw work ++
  copyG kc (aux + 1) (cw - 1) ++
  loadConstG S cst cw

theorem length_levelFlagsFwdG_le (osCos osSin S cw p : Nat) :
    (levelFlagsFwdG osCos osSin S cw p).length ≤
      S * (6 * cw + 4) + 176 * cw + 20 := by
  unfold levelFlagsFwdG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  have h1 := length_tallyFalseG_le osCos (p + kdOffKc) S cw (p + kdOffWork cw)
  have h2 := length_tallyFalseG_le osSin (p + kdOffKs cw) S cw (p + kdOffWork cw)
  have h3 := length_loadConstG_le (S + 1) (p + kdOffCst cw) cw
  have h4 := length_loadConstG_le S (p + kdOffCst cw) cw
  have h5 := length_copyG_eq (p + kdOffKc) (p + kdOffAux cw + 1) (cw - 1)
  have h6 := length_copyG_eq (p + kdOffKs cw) (p + kdOffAux cw + 1) (cw - 1)
  have h7 := length_addCleanG_eq (p + kdOffKc) (p + kdOffKs cw) (p + kdOffWork cw)
    (p + kdOffWork cw + cw) (p + kdOffAux cw) (cw - 1)
  have h8 := length_geqFlagG_le (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF0) cw (p + kdOffWork cw)
  have h9 := length_geqFlagG_le (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF1) cw (p + kdOffWork cw)
  have h10 := length_geqFlagG_le (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF2) cw (p + kdOffWork cw)
  have h11 := length_geqFlagG_le (p + kdOffKc) (p + kdOffKs cw) (p + kdOffF3) cw (p + kdOffWork cw)
  have h12 := length_geqFlagG_le (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF4) cw (p + kdOffWork cw)
  have hS : S * (3 * cw + 2) + S * (3 * cw + 2) = S * (6 * cw + 4) := by
    rw [← Nat.mul_add]; congr 1; omega
  omega


theorem levelFlagsFwdG_touch (osCos osSin S cw p : Nat) (hcw : 2 ≤ cw) :
    Touch (fun i => (osCos ≤ i ∧ i < osCos + S) ∨ (osSin ≤ i ∧ i < osSin + S) ∨
      (p ≤ i ∧ i < p + kitaevDecodeSize cw))
      (levelFlagsFwdG osCos osSin S cw p) := by
  let P : Nat → Prop := fun i => (osCos ≤ i ∧ i < osCos + S) ∨ (osSin ≤ i ∧ i < osSin + S) ∨
    (p ≤ i ∧ i < p + kitaevDecodeSize cw)
  have ht1 : Touch P (tallyFalseG osCos (p + kdOffKc) S cw (p + kdOffWork cw)) :=
    touch_mono (fun i hi => by
      dsimp only [P, kdOffKc, kdOffWork, kitaevDecodeSize] at hi ⊢
      rcases hi with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩))
      (tallyFalseG_touch osCos (p + kdOffKc) S cw (p + kdOffWork cw))
  have ht2 : Touch P (tallyFalseG osSin (p + kdOffKs cw) S cw (p + kdOffWork cw)) :=
    touch_mono (fun i hi => by
      dsimp only [P, kdOffKs, kdOffWork, kitaevDecodeSize] at hi ⊢
      rcases hi with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩))
      (tallyFalseG_touch osSin (p + kdOffKs cw) S cw (p + kdOffWork cw))
  have hlc1 : Touch P (loadConstG (S + 1) (p + kdOffCst cw) cw) :=
    touch_mono (fun i hi => by
      dsimp only [P, kdOffCst, kitaevDecodeSize] at hi ⊢
      exact Or.inr (Or.inr ⟨by omega, by omega⟩))
      (loadConstG_touch (S + 1) (p + kdOffCst cw) cw)
  have hlc2 : Touch P (loadConstG S (p + kdOffCst cw) cw) :=
    touch_mono (fun i hi => by
      dsimp only [P, kdOffCst, kitaevDecodeSize] at hi ⊢
      exact Or.inr (Or.inr ⟨by omega, by omega⟩))
      (loadConstG_touch S (p + kdOffCst cw) cw)
  have hcp1 : Touch P (copyG (p + kdOffKc) (p + kdOffAux cw + 1) (cw - 1)) :=
    touch_mono (fun i hi => by
      dsimp only [P, kdOffKc, kdOffAux, kitaevDecodeSize] at hi ⊢
      exact Or.inr (Or.inr (by rcases hi with h | h <;> omega)))
      (copyG_touch (p + kdOffKc) (p + kdOffAux cw + 1) (cw - 1))
  have hcp2 : Touch P (copyG (p + kdOffKs cw) (p + kdOffAux cw + 1) (cw - 1)) :=
    touch_mono (fun i hi => by
      dsimp only [P, kdOffKs, kdOffAux, kitaevDecodeSize] at hi ⊢
      exact Or.inr (Or.inr (by rcases hi with h | h <;> omega)))
      (copyG_touch (p + kdOffKs cw) (p + kdOffAux cw + 1) (cw - 1))
  have hadd : Touch P (addCleanG (p + kdOffKc) (p + kdOffKs cw) (p + kdOffWork cw)
      (p + kdOffWork cw + cw) (p + kdOffAux cw) (cw - 1)) :=
    touch_mono (fun i hi => by
      dsimp only [P, kdOffKc, kdOffKs, kdOffAux, kdOffWork, kitaevDecodeSize] at hi ⊢
      exact Or.inr (Or.inr (by rcases hi with h | h | h | h | h <;> omega)))
      (addCleanG_touch (p + kdOffKc) (p + kdOffKs cw) (p + kdOffWork cw) (p + kdOffWork cw + cw)
        (p + kdOffAux cw) (cw - 1))
  have hg0 : Touch P (geqFlagG (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF0) cw (p + kdOffWork cw)) :=
    touch_mono (fun i hi => by
      dsimp only [P, kdOffF0, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at hi ⊢
      exact Or.inr (Or.inr (by rcases hi with h | h | h | h <;> omega)))
      (geqFlagG_touch (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF0) cw (p + kdOffWork cw))
  have hg1 : Touch P (geqFlagG (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF1) cw (p + kdOffWork cw)) :=
    touch_mono (fun i hi => by
      dsimp only [P, kdOffF1, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at hi ⊢
      exact Or.inr (Or.inr (by rcases hi with h | h | h | h <;> omega)))
      (geqFlagG_touch (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF1) cw (p + kdOffWork cw))
  have hg2 : Touch P (geqFlagG (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF2) cw (p + kdOffWork cw)) :=
    touch_mono (fun i hi => by
      dsimp only [P, kdOffF2, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at hi ⊢
      exact Or.inr (Or.inr (by rcases hi with h | h | h | h <;> omega)))
      (geqFlagG_touch (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF2) cw (p + kdOffWork cw))
  have hg3 : Touch P (geqFlagG (p + kdOffKc) (p + kdOffKs cw) (p + kdOffF3) cw (p + kdOffWork cw)) :=
    touch_mono (fun i hi => by
      dsimp only [P, kdOffF3, kdOffKc, kdOffKs, kdOffWork, geqSize, kitaevDecodeSize] at hi ⊢
      exact Or.inr (Or.inr (by rcases hi with h | h | h | h <;> omega)))
      (geqFlagG_touch (p + kdOffKc) (p + kdOffKs cw) (p + kdOffF3) cw (p + kdOffWork cw))
  have hg4 : Touch P (geqFlagG (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF4) cw (p + kdOffWork cw)) :=
    touch_mono (fun i hi => by
      dsimp only [P, kdOffF4, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at hi ⊢
      exact Or.inr (Or.inr (by rcases hi with h | h | h | h <;> omega)))
      (geqFlagG_touch (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF4) cw (p + kdOffWork cw))
  have hx3 : Touch P [AG.x (p + kdOffF3)] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    simp only [AG.all, P, kdOffF3, kitaevDecodeSize]; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hx4 : Touch P [AG.x (p + kdOffF4)] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    simp only [AG.all, P, kdOffF4, kitaevDecodeSize]; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  unfold levelFlagsFwdG
  exact touch_append (touch_append (touch_append (touch_append (touch_append (touch_append
    (touch_append (touch_append (touch_append (touch_append (touch_append (touch_append
    (touch_append (touch_append (touch_append (touch_append (touch_append (touch_append
    (touch_append (touch_append ht1 ht2) hlc1) hcp1) hg0) hcp1) hadd) hg1) (touch_reverse hadd))
    hcp2) hg2) hcp2) hlc1) hx3) hg3) hlc2) hcp1) hx4) hg4) hcp1) hlc2

theorem levelFlagsFwdG_valid (osCos osSin S cw p : Nat) (hcw : 2 ≤ cw)
    (hCos : Out osCos S p (kitaevDecodeSize cw))
    (hSin : Out osSin S p (kitaevDecodeSize cw)) :
    Valid (levelFlagsFwdG osCos osSin S cw p) := by
  unfold Out kitaevDecodeSize at hCos hSin
  have hv1 := tallyFalseG_valid osCos (p + kdOffKc) S cw (p + kdOffWork cw)
    (by unfold Out kdOffKc; omega) (by unfold Out kdOffWork; omega)
    (by unfold Out kdOffKc kdOffWork; omega)
  have hv2 := tallyFalseG_valid osSin (p + kdOffKs cw) S cw (p + kdOffWork cw)
    (by unfold Out kdOffKs; omega) (by unfold Out kdOffWork; omega)
    (by unfold Out kdOffKs kdOffWork; omega)
  have hlc1 := loadConstG_valid (S + 1) (p + kdOffCst cw) cw
  have hlc2 := loadConstG_valid S (p + kdOffCst cw) cw
  have hcp1 := copyG_valid (p + kdOffKc) (p + kdOffAux cw + 1) (cw - 1)
    (by unfold kdOffKc kdOffAux; omega)
  have hcp2 := copyG_valid (p + kdOffKs cw) (p + kdOffAux cw + 1) (cw - 1)
    (by unfold kdOffKs kdOffAux; omega)
  have hadd := addCleanG_valid (p + kdOffKc) (p + kdOffKs cw) (p + kdOffWork cw)
    (p + kdOffWork cw + cw) (p + kdOffAux cw) (cw - 1)
    (by unfold DisjAdd kdOffKc kdOffKs kdOffWork; omega)
    (by unfold kdOffAux kdOffWork; omega) (by unfold kdOffAux kdOffWork; omega)
  have hg0 := geqFlagG_valid (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF0) cw (p + kdOffWork cw)
    (by unfold Out kdOffAux kdOffWork geqSize; omega)
    (by unfold Out kdOffCst kdOffWork geqSize; omega) (by unfold kdOffF0 kdOffWork geqSize; omega)
  have hg1 := geqFlagG_valid (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF1) cw (p + kdOffWork cw)
    (by unfold Out kdOffAux kdOffWork geqSize; omega)
    (by unfold Out kdOffCst kdOffWork geqSize; omega) (by unfold kdOffF1 kdOffWork geqSize; omega)
  have hg2 := geqFlagG_valid (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF2) cw (p + kdOffWork cw)
    (by unfold Out kdOffAux kdOffWork geqSize; omega)
    (by unfold Out kdOffCst kdOffWork geqSize; omega) (by unfold kdOffF2 kdOffWork geqSize; omega)
  have hg3 := geqFlagG_valid (p + kdOffKc) (p + kdOffKs cw) (p + kdOffF3) cw (p + kdOffWork cw)
    (by unfold Out kdOffKc kdOffWork geqSize; omega)
    (by unfold Out kdOffKs kdOffWork geqSize; omega) (by unfold kdOffF3 kdOffWork geqSize; omega)
  have hg4 := geqFlagG_valid (p + kdOffAux cw) (p + kdOffCst cw) (p + kdOffF4) cw (p + kdOffWork cw)
    (by unfold Out kdOffAux kdOffWork geqSize; omega)
    (by unfold Out kdOffCst kdOffWork geqSize; omega) (by unfold kdOffF4 kdOffWork geqSize; omega)
  have hx3 : Valid [AG.x (p + kdOffF3)] := fun g hg => by simp at hg; subst hg; trivial
  have hx4 : Valid [AG.x (p + kdOffF4)] := fun g hg => by simp at hg; subst hg; trivial
  unfold levelFlagsFwdG
  exact valid_append (valid_append (valid_append (valid_append (valid_append (valid_append
    (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append
    (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append
    (valid_append (valid_append hv1 hv2) hlc1) hcp1) hg0) hcp1) hadd) hg1) (valid_reverse hadd))
    hcp2) hg2) hcp2) hlc1) hx3) hg3) hlc2) hcp1) hx4) hg4) hcp1) hlc2

private theorem val_shift1_of_copyG (src dst cw : Nat) (hcw : 2 ≤ cw)
    (hdisj : src + (cw - 1) ≤ dst + 1 ∨ dst + 1 + (cw - 1) ≤ src)
    (σ : Asg) (hz : ∀ i, dst ≤ i → i < dst + cw → σ i = false) :
    val (run (copyG src (dst + 1) (cw - 1)) σ) dst cw = 2 * val σ src (cw - 1) := by
  have h0 : run (copyG src (dst + 1) (cw - 1)) σ dst = false := by
    rw [copyG_spec src (dst + 1) (cw - 1) hdisj σ dst, ite_f (by omega)]
    exact hz dst (Nat.le_refl _) (by omega)
  have hhi : val (run (copyG src (dst + 1) (cw - 1)) σ) (dst + 1) (cw - 1) = val σ src (cw - 1) := by
    have hbits : ∀ j, j < cw - 1 →
        run (copyG src (dst + 1) (cw - 1)) σ (dst + 1 + j) = σ (src + j) := by
      intro j hj
      rw [copyG_spec src (dst + 1) (cw - 1) hdisj σ (dst + 1 + j), ite_t (by omega),
        hz (dst + 1 + j) (by omega) (by omega), Bool.false_xor]
      congr 1; omega
    clear hz h0 hdisj
    generalize run (copyG src (dst + 1) (cw - 1)) σ = τ at hbits ⊢
    generalize cw - 1 = m at hbits ⊢
    induction m generalizing src dst with
    | zero => rfl
    | succ k ih =>
      simp only [val]
      have h0' := hbits 0 (Nat.succ_pos k)
      simp only [Nat.add_zero] at h0'
      rw [h0', ih (src + 1) (dst + 1) (fun j hj => by
        have := hbits (j + 1) (by omega)
        rwa [show dst + 1 + (j + 1) = dst + 1 + 1 + j by omega,
          show src + (j + 1) = src + 1 + j by omega] at this)]
  obtain ⟨m, hm⟩ : ∃ m, cw = m + 1 := ⟨cw - 1, by omega⟩
  subst hm
  simp only [val, Nat.add_sub_cancel] at h0 hhi ⊢
  rw [h0, hhi]
  simp

private theorem val_trunc_eq {σ : Asg} {reg cw x : Nat} (hcw : 1 ≤ cw)
    (hval : val σ reg cw = x) (hx : x < 2 ^ (cw - 1)) :
    val σ reg (cw - 1) = x := by
  obtain ⟨m, rfl⟩ : ∃ m, cw = m + 1 := ⟨cw - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hx ⊢
  rw [val_top] at hval
  cases htop : σ (reg + m)
  · simp [htop] at hval; exact hval
  · simp [htop] at hval; omega

theorem levelFlagsFwdG_spec (osCos osSin S cw p : Nat) (hcw : 2 ≤ cw)
    (hS : 2 * S + 1 < 2 ^ cw)
    (hCos : Out osCos S p (kitaevDecodeSize cw))
    (hSin : Out osSin S p (kitaevDecodeSize cw))
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + kitaevDecodeSize cw → σ i = false) :
    let kc := cntF (readBits σ osCos S)
    let ks := cntF (readBits σ osSin S)
    let (s0, s1, s2, s3, s0neg) := levelSigns S kc ks
    let σ' := run (levelFlagsFwdG osCos osSin S cw p) σ
    σ' (p + kdOffF0) = s0 ∧
    σ' (p + kdOffF1) = s1 ∧
    σ' (p + kdOffF2) = s2 ∧
    σ' (p + kdOffF3) = s3 ∧
    σ' (p + kdOffF4) = s0neg ∧
    (∀ i, p + kdOffAux cw ≤ i → i < p + kitaevDecodeSize cw → σ' i = false) ∧
    (∀ i, ¬ (p ≤ i ∧ i < p + kitaevDecodeSize cw) → σ' i = σ i) := by
  intro kc ks
  have hkc_le : kc ≤ S := by
    have hc : ∀ l : List Bool, cntF l ≤ l.length := by
      intro l; induction l with
      | nil => simp [cntF]
      | cons b t ih => cases b <;> simp [cntF] <;> omega
    simpa [readBits_length] using hc (readBits σ osCos S)
  have hks_le : ks ≤ S := by
    have hc : ∀ l : List Bool, cntF l ≤ l.length := by
      intro l; induction l with
      | nil => simp [cntF]
      | cons b t ih => cases b <;> simp [cntF] <;> omega
    simpa [readBits_length] using hc (readBits σ osSin S)
  have hS_lt_half : S < 2 ^ (cw - 1) := by
    have hpow : 2 ^ cw = 2 * 2 ^ (cw - 1) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
    omega
  have hS1_lt : S + 1 < 2 ^ cw := by omega
  have hS_lt : S < 2 ^ cw := by omega
  unfold Out kitaevDecodeSize at hCos hSin
  -- Helper to track assignment across each sub-step
  let kcR := p + kdOffKc
  let ksR := p + kdOffKs cw
  let aux := p + kdOffAux cw
  let cst := p + kdOffCst cw
  let work := p + kdOffWork cw
  -- Step 1a: tally cos into kcR
  set σ1 := run (tallyFalseG osCos kcR S cw work) σ
  have h1 := tallyFalseG_spec osCos kcR S cw work (by unfold Out kcR kdOffKc; omega)
    (by unfold Out work kdOffWork; omega) (by unfold Out kcR work kdOffKc kdOffWork; omega) σ
    (fun i h1 h2 => hz i (by unfold work kdOffWork at h1; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega))
  have hkc_val1 : val σ1 kcR cw = kc := by
    have hz0 : val σ kcR cw = 0 := by
      apply val_zero; intro j hj1 hj2; exact hz j (by dsimp only [kcR, kdOffKc] at hj1; omega)
        (by dsimp only [kcR, kdOffKc, kitaevDecodeSize] at hj2 ⊢; omega)
    rw [show σ1 = run (tallyFalseG osCos kcR S cw work) σ from rfl, h1.1, hz0, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega)]
  have hσ1_out : ∀ i, ¬ (kcR ≤ i ∧ i < kcR + cw) → σ1 i = σ i := h1.2
  -- Step 1b: tally sin into ksR
  set σ2 := run (tallyFalseG osSin ksR S cw work) σ1
  have h2 := tallyFalseG_spec osSin ksR S cw work (by unfold Out ksR kdOffKs; omega)
    (by unfold Out work kdOffWork; omega) (by unfold Out ksR work kdOffKs kdOffWork; omega) σ1
    (fun i h1 h2 => by
      rw [hσ1_out i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
      exact hz i (by unfold work kdOffWork at h1; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega))
  have hrb_sin : readBits σ1 osSin S = readBits σ osSin S := by
    have hc : ∀ a n, (∀ j, a ≤ j → j < a + n → σ1 j = σ j) → readBits σ1 a n = readBits σ a n := by
      intro a n; induction n generalizing a with
      | zero => intro _; rfl
      | succ m ih => intro h; simp [readBits, h a (Nat.le_refl _) (by omega),
          ih (a + 1) (fun j h1 h2 => h j (by omega) (by omega))]
    exact hc osSin S (fun j h1 h2 => hσ1_out j (by unfold kcR kdOffKc; omega))
  have hks_val2 : val σ2 ksR cw = ks := by
    have hz0 : val σ1 ksR cw = 0 := by
      apply val_zero; intro j hj1 hj2
      rw [hσ1_out j (by dsimp only [kcR, ksR, kdOffKc, kdOffKs] at hj1 hj2 ⊢; omega)]
      exact hz j (by dsimp only [ksR, kdOffKs] at hj1; omega)
        (by dsimp only [ksR, kdOffKs, kitaevDecodeSize] at hj2 ⊢; omega)
    rw [show σ2 = run (tallyFalseG osSin ksR S cw work) σ1 from rfl, h2.1, hz0, hrb_sin,
      Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have hσ2_out : ∀ i, ¬ (ksR ≤ i ∧ i < ksR + cw) → σ2 i = σ1 i := h2.2
  have hkc_val2 : val σ2 kcR cw = kc := by
    rw [val_congr (fun i h1 h2 => hσ2_out i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)), hkc_val1]
  have hσ2_clean : ∀ i, ¬ (kcR ≤ i ∧ i < kcR + 2 * cw) → σ2 i = σ i := by
    intro i hi
    rw [hσ2_out i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
      hσ1_out i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
  -- Step 2: load S + 1 into cst
  set σ3 := run (loadConstG (S + 1) cst cw) σ2
  have hσ3_spec : ∀ i, σ3 i = if cst ≤ i ∧ i < cst + cw then natBit (S + 1) (i - cst) else σ2 i := by
    intro i
    rw [show σ3 = run (loadConstG (S + 1) cst cw) σ2 from rfl, loadConstG_spec]
    by_cases hc : cst ≤ i ∧ i < cst + cw
    · rw [ite_t hc, ite_t hc, hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
        hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
        Bool.false_xor]
    · rw [ite_f hc, ite_f hc]
  have hcst_val3 : val σ3 cst cw = S + 1 :=
    loadConstG_val (S + 1) cst cw hS1_lt σ2 (fun i h1 h2 => by
      rw [hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
      exact hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega))
  -- Step 2a: s0 via copyG kcR (aux+1) (cw-1) ++ geqFlagG aux cst f0 cw work ++ copyG
  let c2a := copyG kcR (aux + 1) (cw - 1) ++ geqFlagG aux cst (p + kdOffF0) cw work ++
    copyG kcR (aux + 1) (cw - 1)
  set σ4 := run c2a σ3
  have hσ4 : ∀ i, σ4 i = if i = p + kdOffF0 then decide (S + 1 ≤ 2 * kc) else σ3 i := by
    set τ1 := run (copyG kcR (aux + 1) (cw - 1)) σ3
    have hτ1 : ∀ i, τ1 i = if aux + 1 ≤ i ∧ i < aux + 1 + (cw - 1) then σ3 (kcR + (i - (aux + 1))) else σ3 i := by
      intro i
      rw [show τ1 = run (copyG kcR (aux + 1) (cw - 1)) σ3 from rfl,
        copyG_spec kcR (aux + 1) (cw - 1) (by unfold kcR aux kdOffKc kdOffAux; omega)]
      by_cases h : aux + 1 ≤ i ∧ i < aux + 1 + (cw - 1)
      · rw [ite_t h, ite_t h, hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          Bool.false_xor]
      · rw [ite_f h, ite_f h]
    have haux_val : val τ1 aux cw = 2 * kc := by
      rw [show τ1 = run (copyG kcR (aux + 1) (cw - 1)) σ3 from rfl,
        val_shift1_of_copyG kcR aux cw hcw (by unfold kcR aux kdOffKc kdOffAux; omega) σ3
          (fun i h1 h2 => by
            rw [hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
              hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
            exact hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega))]
      have hkc3 : val σ3 kcR cw = kc := by
        rw [val_congr (fun i h1 h2 => by rw [hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]),
          hkc_val2]
      rw [val_trunc_eq (by omega) hkc3 (by omega)]
    have hcst_τ1 : val τ1 cst cw = S + 1 := by
      rw [val_congr (fun i h1 h2 => by rw [hτ1 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]),
        hcst_val3]
    have hgf := geqFlagG_spec aux cst (p + kdOffF0) cw work
      (by unfold Out aux work kdOffAux kdOffWork geqSize; omega)
      (by unfold Out cst work kdOffCst kdOffWork geqSize; omega)
      (by unfold work kdOffWork kdOffF0 geqSize; omega)
      (by unfold aux kdOffAux kdOffF0; omega)
      (by unfold cst kdOffCst kdOffF0; omega) τ1
      (fun i h1 h2 => by
        rw [hτ1 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
        exact hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega))
    intro i
    have hstep : σ4 i = run (copyG kcR (aux + 1) (cw - 1)) (run (geqFlagG aux cst (p + kdOffF0) cw work) τ1) i := by
      simp only [σ4, c2a, τ1, run_append]
    rw [hstep, hgf, copyG_spec kcR (aux + 1) (cw - 1) (by unfold kcR aux kdOffKc kdOffAux; omega)]
    by_cases hf : i = p + kdOffF0
    · rw [hf, ite_f (by unfold aux kdOffAux kdOffF0; omega), ite_t rfl, ite_t rfl,
        haux_val, hcst_τ1, hτ1 (p + kdOffF0), ite_f (by unfold aux kdOffAux kdOffF0; omega),
        hσ3_spec (p + kdOffF0), ite_f (by unfold cst kdOffCst kdOffF0; omega),
        hσ2_clean (p + kdOffF0) (by unfold kcR kdOffKc kdOffF0; omega),
        hz (p + kdOffF0) (by unfold kdOffF0; omega) (by unfold kdOffF0 kitaevDecodeSize; omega),
        Bool.false_xor]
    · rw [ite_f hf]
      by_cases ha : aux + 1 ≤ i ∧ i < aux + 1 + (cw - 1)
      · rw [ite_t ha, ite_f hf, ite_f (by unfold kcR kdOffKc kdOffF0; omega),
          hτ1 i, ite_t ha, hτ1 (kcR + (i - (aux + 1))), ite_f (by dsimp only [kcR, aux, kdOffKc, kdOffAux] at ha ⊢; omega),
          Bool.xor_self]
        rw [hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
      · rw [ite_f ha, ite_f hf, hτ1 i, ite_f ha]
  -- Step 2b: s1 via addCleanG ++ geqFlagG ++ addCleanG.reverse
  let c2b := addCleanG kcR ksR work (work + cw) aux (cw - 1) ++
    geqFlagG aux cst (p + kdOffF1) cw work ++
    (addCleanG kcR ksR work (work + cw) aux (cw - 1)).reverse
  set σ5 := run c2b σ4
  have hσ5 : ∀ i, σ5 i = if i = p + kdOffF1 then decide (S + 1 ≤ kc + ks) else σ4 i := by
    have hadd_v := addCleanG_valid kcR ksR work (work + cw) aux (cw - 1)
      (by unfold DisjAdd kcR ksR work kdOffKc kdOffKs kdOffWork; omega)
      (by unfold aux work kdOffAux kdOffWork; omega)
      (by unfold aux work kdOffAux kdOffWork; omega)
    have hadd_t : Touch (fun i => i ≠ p + kdOffF1) (addCleanG kcR ksR work (work + cw) aux (cw - 1)) :=
      touch_mono (fun i hi => by
        dsimp only [kcR, ksR, work, aux, kdOffKc, kdOffKs, kdOffWork, kdOffAux, kdOffF1] at hi ⊢
        rcases hi with h | h | h | h | h <;> omega)
        (addCleanG_touch kcR ksR work (work + cw) aux (cw - 1))
    have hadd_s := addClean_spec kcR ksR work (work + cw) aux (cw - 1)
      (by unfold DisjAdd kcR ksR work kdOffKc kdOffKs kdOffWork; omega)
      (by unfold kcR ksR work aux kdOffKc kdOffKs kdOffWork kdOffAux; omega) σ4
      (fun i h1 h2 => by
        rw [hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
        exact hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega))
      (fun i h1 h2 => by
        rw [hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
        exact hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega))
      (fun i h1 h2 => by
        rw [hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
        exact hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega))
    set τ1 := run (addCleanG kcR ksR work (work + cw) aux (cw - 1)) σ4
    have haux_val : val τ1 aux cw = kc + ks := by
      have hkc4 : val σ4 kcR (cw - 1) = kc := by
        have hkc4' : val σ4 kcR cw = kc := by
          rw [val_congr (fun i h1 h2 => by
            rw [hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
              hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]), hkc_val2]
        exact val_trunc_eq (by omega) hkc4' (by omega)
      have hks4 : val σ4 ksR (cw - 1) = ks := by
        have hks4' : val σ4 ksR cw = ks := by
          rw [val_congr (fun i h1 h2 => by
            rw [hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
              hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]), hks_val2]
        exact val_trunc_eq (by omega) hks4' (by omega)
      have h1' := hadd_s.1
      rw [show (cw - 1) + 1 = cw by omega] at h1'
      rw [h1', hkc4, hks4]
    have hcst_τ1 : val τ1 cst cw = S + 1 := by
      rw [val_congr (fun i h1 h2 => by
        rw [hadd_s.2 i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]), hcst_val3]
    have hgf := geqFlagG_spec aux cst (p + kdOffF1) cw work
      (by unfold Out aux work kdOffAux kdOffWork geqSize; omega)
      (by unfold Out cst work kdOffCst kdOffWork geqSize; omega)
      (by unfold work kdOffWork kdOffF1 geqSize; omega)
      (by unfold aux kdOffAux kdOffF1; omega)
      (by unfold cst kdOffCst kdOffF1; omega) τ1
      (fun i h1 h2 => by
        rw [hadd_s.2 i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
        exact hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega))
    intro i
    have hstep : σ5 i = run (addCleanG kcR ksR work (work + cw) aux (cw - 1)).reverse
      (run (geqFlagG aux cst (p + kdOffF1) cw work) τ1) i := by
      simp only [σ5, c2b, τ1, run_append]
    rw [hstep, hgf]
    by_cases hf : i = p + kdOffF1
    · rw [hf, run_frame (writes_of_touch (touch_reverse hadd_t)) _ (by simp), ite_t rfl, ite_t rfl,
        haux_val, hcst_τ1, hadd_s.2 (p + kdOffF1) (by unfold aux kdOffAux kdOffF1; omega),
        hσ4 (p + kdOffF1), ite_f (by unfold kdOffF0 kdOffF1; omega),
        hσ3_spec (p + kdOffF1), ite_f (by unfold cst kdOffCst kdOffF1; omega),
        hσ2_clean (p + kdOffF1) (by unfold kcR kdOffKc kdOffF1; omega),
        hz (p + kdOffF1) (by unfold kdOffF1; omega) (by unfold kdOffF1 kitaevDecodeSize; omega),
        Bool.false_xor]
    · rw [ite_f hf]
      have hloc := run_local (touch_reverse hadd_t)
        (σ := fun j => if j = p + kdOffF1 then τ1 (p + kdOffF1) ^^ decide (val τ1 cst cw ≤ val τ1 aux cw) else τ1 j)
        (τ := τ1) (fun j hj => by rw [ite_f hj]) i hf
      rw [hloc]
      exact congrFun (run_reverse hadd_v σ4) i
  -- Step 2c: s2 via copyG ksR (aux+1) (cw-1) ++ geqFlagG aux cst f2 cw work ++ copyG
  let c2c := copyG ksR (aux + 1) (cw - 1) ++ geqFlagG aux cst (p + kdOffF2) cw work ++
    copyG ksR (aux + 1) (cw - 1)
  set σ6 := run c2c σ5
  have hσ6 : ∀ i, σ6 i = if i = p + kdOffF2 then decide (S + 1 ≤ 2 * ks) else σ5 i := by
    set τ1 := run (copyG ksR (aux + 1) (cw - 1)) σ5
    have hτ1 : ∀ i, τ1 i = if aux + 1 ≤ i ∧ i < aux + 1 + (cw - 1) then σ5 (ksR + (i - (aux + 1))) else σ5 i := by
      intro i
      rw [show τ1 = run (copyG ksR (aux + 1) (cw - 1)) σ5 from rfl,
        copyG_spec ksR (aux + 1) (cw - 1) (by unfold ksR aux kdOffKs kdOffAux; omega)]
      by_cases h : aux + 1 ≤ i ∧ i < aux + 1 + (cw - 1)
      · rw [ite_t h, ite_t h, hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          Bool.false_xor]
      · rw [ite_f h, ite_f h]
    have haux_val : val τ1 aux cw = 2 * ks := by
      rw [show τ1 = run (copyG ksR (aux + 1) (cw - 1)) σ5 from rfl,
        val_shift1_of_copyG ksR aux cw hcw (by unfold ksR aux kdOffKs kdOffAux; omega) σ5
          (fun i h1 h2 => by
            rw [hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
              hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
              hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
              hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
            exact hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega))]
      have hks5 : val σ5 ksR cw = ks := by
        rw [val_congr (fun i h1 h2 => by
          rw [hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]), hks_val2]
      rw [val_trunc_eq (by omega) hks5 (by omega)]
    have hcst_τ1 : val τ1 cst cw = S + 1 := by
      rw [val_congr (fun i h1 h2 => by
        rw [hτ1 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]), hcst_val3]
    have hgf := geqFlagG_spec aux cst (p + kdOffF2) cw work
      (by unfold Out aux work kdOffAux kdOffWork geqSize; omega)
      (by unfold Out cst work kdOffCst kdOffWork geqSize; omega)
      (by unfold work kdOffWork kdOffF2 geqSize; omega)
      (by unfold aux kdOffAux kdOffF2; omega)
      (by unfold cst kdOffCst kdOffF2; omega) τ1
      (fun i h1 h2 => by
        rw [hτ1 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
        exact hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega))
    intro i
    have hstep : σ6 i = run (copyG ksR (aux + 1) (cw - 1)) (run (geqFlagG aux cst (p + kdOffF2) cw work) τ1) i := by
      simp only [σ6, c2c, τ1, run_append]
    rw [hstep, hgf, copyG_spec ksR (aux + 1) (cw - 1) (by unfold ksR aux kdOffKs kdOffAux; omega)]
    by_cases hf : i = p + kdOffF2
    · rw [hf, ite_f (by unfold aux kdOffAux kdOffF2; omega), ite_t rfl, ite_t rfl,
        haux_val, hcst_τ1, hτ1 (p + kdOffF2), ite_f (by unfold aux kdOffAux kdOffF2; omega),
        hσ5 (p + kdOffF2), ite_f (by unfold kdOffF1 kdOffF2; omega),
        hσ4 (p + kdOffF2), ite_f (by unfold kdOffF0 kdOffF2; omega),
        hσ3_spec (p + kdOffF2), ite_f (by unfold cst kdOffCst kdOffF2; omega),
        hσ2_clean (p + kdOffF2) (by unfold kcR kdOffKc kdOffF2; omega),
        hz (p + kdOffF2) (by unfold kdOffF2; omega) (by unfold kdOffF2 kitaevDecodeSize; omega),
        Bool.false_xor]
    · rw [ite_f hf]
      by_cases ha : aux + 1 ≤ i ∧ i < aux + 1 + (cw - 1)
      · rw [ite_t ha, ite_f hf, ite_f (by unfold ksR kdOffKs kdOffF2; omega),
          hτ1 i, ite_t ha, hτ1 (ksR + (i - (aux + 1))), ite_f (by dsimp only [ksR, aux, kdOffKs, kdOffAux] at ha ⊢; omega),
          Bool.xor_self]
        rw [hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
      · rw [ite_f ha, ite_f hf, hτ1 i, ite_f ha]
  -- Step 2d: uncompute S + 1 from cst
  set σ7 := run (loadConstG (S + 1) cst cw) σ6
  have hσ7 : ∀ i, σ7 i = if cst ≤ i ∧ i < cst + cw then false else σ6 i := by
    intro i
    rw [show σ7 = run (loadConstG (S + 1) cst cw) σ6 from rfl, loadConstG_spec]
    by_cases hc : cst ≤ i ∧ i < cst + cw
    · rw [ite_t hc, ite_t hc, hσ6 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
        hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
        hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
        hσ3_spec i, ite_t hc, Bool.xor_self]
    · rw [ite_f hc, ite_f hc]
  -- Step 3: s3 via [.x f3] ++ geqFlagG kcR ksR f3 cw work
  set σ8 := run ([AG.x (p + kdOffF3)] ++ geqFlagG kcR ksR (p + kdOffF3) cw work) σ7
  have hσ8 : ∀ i, σ8 i = if i = p + kdOffF3 then decide (kc + 1 ≤ ks) else σ7 i := by
    set τ1 := run [AG.x (p + kdOffF3)] σ7
    have hτ1 : ∀ i, τ1 i = if i = p + kdOffF3 then true else σ7 i := by
      intro i; simp only [τ1, run_cons, run_nil, AG.step]
      by_cases hf : i = p + kdOffF3
      · rw [hf, ite_t rfl, ite_t rfl, hσ7 (p + kdOffF3), ite_f (by unfold cst kdOffCst kdOffF3; omega),
          hσ6 (p + kdOffF3), ite_f (by unfold kdOffF2 kdOffF3; omega),
          hσ5 (p + kdOffF3), ite_f (by unfold kdOffF1 kdOffF3; omega),
          hσ4 (p + kdOffF3), ite_f (by unfold kdOffF0 kdOffF3; omega),
          hσ3_spec (p + kdOffF3), ite_f (by unfold cst kdOffCst kdOffF3; omega),
          hσ2_clean (p + kdOffF3) (by unfold kcR kdOffKc kdOffF3; omega),
          hz (p + kdOffF3) (by unfold kdOffF3; omega) (by unfold kdOffF3 kitaevDecodeSize; omega)]; rfl
      · rw [ite_f hf, ite_f hf]
    have hkc_τ1 : val τ1 kcR cw = kc := by
      rw [val_congr (fun i h1 h2 => by
        rw [hτ1 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ7 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ6 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]), hkc_val2]
    have hks_τ1 : val τ1 ksR cw = ks := by
      rw [val_congr (fun i h1 h2 => by
        rw [hτ1 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ7 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ6 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]), hks_val2]
    have hgf := geqFlagG_spec kcR ksR (p + kdOffF3) cw work
      (by unfold Out kcR work kdOffKc kdOffWork geqSize; omega)
      (by unfold Out ksR work kdOffKs kdOffWork geqSize; omega)
      (by unfold work kdOffWork kdOffF3 geqSize; omega)
      (by unfold kcR kdOffKc kdOffF3; omega)
      (by unfold ksR kdOffKs kdOffF3; omega) τ1
      (fun i h1 h2 => by
        rw [hτ1 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ7 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ6 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
        exact hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega))
    intro i
    have hstep : σ8 i = run (geqFlagG kcR ksR (p + kdOffF3) cw work) τ1 i := by
      simp only [σ8, τ1, run_append]
    rw [hstep, hgf]
    dsimp only
    by_cases hf : i = p + kdOffF3
    · rw [hf, ite_t rfl, ite_t rfl, hτ1 (p + kdOffF3), ite_t rfl, hkc_τ1, hks_τ1, Bool.true_xor]
      apply Bool.eq_iff_iff.mpr; simp; omega
    · rw [ite_f hf, ite_f hf, hτ1 i, ite_f hf]
  -- Step 4: s0neg via loadConstG S cst ++ copyG kcR (aux+1) ++ [.x f4] ++ geqFlagG aux cst f4 ++ copyG ++ loadConstG S cst
  let c4 := loadConstG S cst cw ++ copyG kcR (aux + 1) (cw - 1) ++ [AG.x (p + kdOffF4)] ++
    geqFlagG aux cst (p + kdOffF4) cw work ++ copyG kcR (aux + 1) (cw - 1) ++ loadConstG S cst cw
  set σ9 := run c4 σ8
  have hσ9 : ∀ i, σ9 i = if i = p + kdOffF4 then decide (2 * kc + 1 ≤ S) else σ8 i := by
    set τ1 := run (loadConstG S cst cw) σ8
    have hτ1 : ∀ i, τ1 i = if cst ≤ i ∧ i < cst + cw then natBit S (i - cst) else σ8 i := by
      intro i
      rw [show τ1 = run (loadConstG S cst cw) σ8 from rfl, loadConstG_spec]
      by_cases hc : cst ≤ i ∧ i < cst + cw
      · rw [ite_t hc, ite_t hc, hσ8 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ7 i, ite_t hc, Bool.false_xor]
      · rw [ite_f hc, ite_f hc]
    have hcst_τ1 : val τ1 cst cw = S :=
      loadConstG_val S cst cw hS_lt σ8 (fun i h1 h2 => by
        rw [hσ8 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega), hσ7 i, ite_t ⟨h1, h2⟩])
    set τ2 := run (copyG kcR (aux + 1) (cw - 1)) τ1
    have hτ2 : ∀ i, τ2 i = if aux + 1 ≤ i ∧ i < aux + 1 + (cw - 1) then τ1 (kcR + (i - (aux + 1))) else τ1 i := by
      intro i
      rw [show τ2 = run (copyG kcR (aux + 1) (cw - 1)) τ1 from rfl,
        copyG_spec kcR (aux + 1) (cw - 1) (by unfold kcR aux kdOffKc kdOffAux; omega)]
      by_cases h : aux + 1 ≤ i ∧ i < aux + 1 + (cw - 1)
      · rw [ite_t h, ite_t h, hτ1 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ8 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ7 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ6 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          Bool.false_xor]
      · rw [ite_f h, ite_f h]
    have haux_τ2 : val τ2 aux cw = 2 * kc := by
      rw [show τ2 = run (copyG kcR (aux + 1) (cw - 1)) τ1 from rfl,
        val_shift1_of_copyG kcR aux cw hcw (by unfold kcR aux kdOffKc kdOffAux; omega) τ1
          (fun i h1 h2 => by
            rw [hτ1 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
              hσ8 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
              hσ7 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
              hσ6 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
              hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
              hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
              hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
              hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
            exact hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega))]
      have hkc_τ1 : val τ1 kcR cw = kc := by
        rw [val_congr (fun i h1 h2 => by
          rw [hτ1 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hσ8 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hσ7 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hσ6 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]), hkc_val2]
      rw [val_trunc_eq (by omega) hkc_τ1 (by omega)]
    set τ3 := run [AG.x (p + kdOffF4)] τ2
    have hτ3 : ∀ i, τ3 i = if i = p + kdOffF4 then true else τ2 i := by
      intro i; simp only [τ3, run_cons, run_nil, AG.step]
      by_cases hf : i = p + kdOffF4
      · rw [hf, ite_t rfl, ite_t rfl, hτ2 (p + kdOffF4), ite_f (by unfold aux kdOffAux kdOffF4; omega),
          hτ1 (p + kdOffF4), ite_f (by unfold cst kdOffCst kdOffF4; omega),
          hσ8 (p + kdOffF4), ite_f (by unfold kdOffF3 kdOffF4; omega),
          hσ7 (p + kdOffF4), ite_f (by unfold cst kdOffCst kdOffF4; omega),
          hσ6 (p + kdOffF4), ite_f (by unfold kdOffF2 kdOffF4; omega),
          hσ5 (p + kdOffF4), ite_f (by unfold kdOffF1 kdOffF4; omega),
          hσ4 (p + kdOffF4), ite_f (by unfold kdOffF0 kdOffF4; omega),
          hσ3_spec (p + kdOffF4), ite_f (by unfold cst kdOffCst kdOffF4; omega),
          hσ2_clean (p + kdOffF4) (by unfold kcR kdOffKc kdOffF4; omega),
          hz (p + kdOffF4) (by unfold kdOffF4; omega) (by unfold kdOffF4 kitaevDecodeSize; omega)]; rfl
      · rw [ite_f hf, ite_f hf]
    have haux_τ3 : val τ3 aux cw = 2 * kc := by
      rw [val_congr (fun i h1 h2 => by rw [hτ3 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]), haux_τ2]
    have hcst_τ3 : val τ3 cst cw = S := by
      rw [val_congr (fun i h1 h2 => by
        rw [hτ3 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hτ2 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]), hcst_τ1]
    have hgf := geqFlagG_spec aux cst (p + kdOffF4) cw work
      (by unfold Out aux work kdOffAux kdOffWork geqSize; omega)
      (by unfold Out cst work kdOffCst kdOffWork geqSize; omega)
      (by unfold work kdOffWork kdOffF4 geqSize; omega)
      (by unfold aux kdOffAux kdOffF4; omega)
      (by unfold cst kdOffCst kdOffF4; omega) τ3
      (fun i h1 h2 => by
        rw [hτ3 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hτ2 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hτ1 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ8 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ7 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ6 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
        exact hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega))
    intro i
    have hstep : σ9 i = run (loadConstG S cst cw)
      (run (copyG kcR (aux + 1) (cw - 1)) (run (geqFlagG aux cst (p + kdOffF4) cw work) τ3)) i := by
      simp only [σ9, c4, τ3, τ2, τ1, run_append]
    rw [hstep, hgf, loadConstG_spec, copyG_spec kcR (aux + 1) (cw - 1) (by unfold kcR aux kdOffKc kdOffAux; omega)]
    by_cases hf : i = p + kdOffF4
    · rw [hf, ite_f (by unfold cst kdOffCst kdOffF4; omega), ite_f (by unfold aux kdOffAux kdOffF4; omega),
        ite_t rfl, ite_t rfl, hτ3 (p + kdOffF4), ite_t rfl, haux_τ3, hcst_τ3, Bool.true_xor]
      apply Bool.eq_iff_iff.mpr; simp; omega
    · rw [ite_f hf]
      by_cases hc : cst ≤ i ∧ i < cst + cw
      · rw [ite_t hc, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega), ite_f hf,
          hτ3 i, ite_f hf, hτ2 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
          hτ1 i, ite_t hc, Bool.xor_self]
        rw [hσ8 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega), hσ7 i, ite_t hc]
      · rw [ite_f hc]
        by_cases ha : aux + 1 ≤ i ∧ i < aux + 1 + (cw - 1)
        · rw [ite_t ha, ite_f hf, ite_f (by unfold kcR kdOffKc kdOffF4; omega),
            hτ3 i, ite_f hf, hτ3 (kcR + (i - (aux + 1))), ite_f (by unfold kcR kdOffKc kdOffF4; omega),
            hτ2 i, ite_t ha, hτ2 (kcR + (i - (aux + 1))), ite_f (by dsimp only [kcR, aux, kdOffKc, kdOffAux] at ha ⊢; omega),
            Bool.xor_self]
          rw [hσ8 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hσ7 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hσ6 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
            hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
        · rw [ite_f ha, ite_f hf, hτ3 i, ite_f hf, hτ2 i, ite_f ha, hτ1 i, ite_f hc]
  -- Combine all steps
  have htot : run (levelFlagsFwdG osCos osSin S cw p) σ = σ9 := by
    dsimp only [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, c4, c2c, c2b, c2a, levelFlagsFwdG,
      kcR, ksR, aux, cst, work]
    simp only [run_append]
  rw [htot]
  dsimp only [levelSigns]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hσ9, ite_f (by unfold kdOffF0 kdOffF4; omega),
      hσ8, ite_f (by unfold kdOffF0 kdOffF3; omega),
      hσ7, ite_f (by unfold cst kdOffCst kdOffF0; omega),
      hσ6, ite_f (by unfold kdOffF0 kdOffF2; omega),
      hσ5, ite_f (by unfold kdOffF0 kdOffF1; omega),
      hσ4, ite_t rfl]
  · rw [hσ9, ite_f (by unfold kdOffF1 kdOffF4; omega),
      hσ8, ite_f (by unfold kdOffF1 kdOffF3; omega),
      hσ7, ite_f (by unfold cst kdOffCst kdOffF1; omega),
      hσ6, ite_f (by unfold kdOffF1 kdOffF2; omega),
      hσ5, ite_t rfl]
  · rw [hσ9, ite_f (by unfold kdOffF2 kdOffF4; omega),
      hσ8, ite_f (by unfold kdOffF2 kdOffF3; omega),
      hσ7, ite_f (by unfold cst kdOffCst kdOffF2; omega),
      hσ6, ite_t rfl]
  · rw [hσ9, ite_f (by unfold kdOffF3 kdOffF4; omega),
      hσ8, ite_t rfl]
  · rw [hσ9, ite_t rfl]
  · intro i hi1 hi2
    rw [hσ9 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
      hσ8 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
      hσ7 i]
    by_cases hc : cst ≤ i ∧ i < cst + cw
    · rw [ite_t hc]
    · rw [ite_f hc,
        hσ6 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
        hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
        hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
        hσ3_spec i, ite_f hc,
        hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]
      exact hz i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega) hi2
  · intro i hi
    rw [hσ9 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
      hσ8 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
      hσ7 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
      hσ6 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
      hσ5 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
      hσ4 i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
      hσ3_spec i, ite_f (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega),
      hσ2_clean i (by dsimp only [kcR, ksR, aux, cst, work, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffKc, kdOffKs, kdOffAux, kdOffCst, kdOffWork, geqSize, kitaevDecodeSize] at *; omega)]


/-- Write the 3 bits of `baseSectorFlags` into `b0, b1, b2` (XORed), reading `f0..f3`
    and using 2 clean scratch wires `p, p + 1` (≤ 110 gates). -/
def baseSectorG (f0 f1 f2 f3 b0 b1 b2 p : Nat) : List AG :=
  mctrl4G f0 true  f1 true  f2 true  f3 true  b0 p ++
  mctrl3G f0 true  f1 true  f2 false b0 p ++
  mctrl3G f0 true  f1 true  f2 false b1 p ++
  mctrl3G f0 true  f1 true  f2 false b2 p ++
  mctrl2G f0 true  f1 false b1 ++
  mctrl2G f0 true  f1 false b2 ++
  mctrl2G f0 false f1 true  b1 ++
  mctrl3G f0 false f1 false f2 true  b0 p ++
  mctrl3G f0 false f1 false f2 true  b1 p ++
  mctrl4G f0 false f1 false f2 false f3 true  b2 p ++
  mctrl4G f0 false f1 false f2 false f3 false b0 p ++
  mctrl4G f0 false f1 false f2 false f3 false b2 p

theorem length_baseSectorG_le (f0 f1 f2 f3 b0 b1 b2 p : Nat) :
    (baseSectorG f0 f1 f2 f3 b0 b1 b2 p).length ≤ 112 := by
  unfold baseSectorG
  simp only [List.length_append]
  have h1 := length_mctrl4G_le f0 true f1 true f2 true f3 true b0 p
  have h2 := length_mctrl3G_le f0 true f1 true f2 false b0 p
  have h3 := length_mctrl3G_le f0 true f1 true f2 false b1 p
  have h4 := length_mctrl3G_le f0 true f1 true f2 false b2 p
  have h5 := length_mctrl2G_le f0 true f1 false b1
  have h6 := length_mctrl2G_le f0 true f1 false b2
  have h7 := length_mctrl2G_le f0 false f1 true b1
  have h8 := length_mctrl3G_le f0 false f1 false f2 true b0 p
  have h9 := length_mctrl3G_le f0 false f1 false f2 true b1 p
  have h10 := length_mctrl4G_le f0 false f1 false f2 false f3 true b2 p
  have h11 := length_mctrl4G_le f0 false f1 false f2 false f3 false b0 p
  have h12 := length_mctrl4G_le f0 false f1 false f2 false f3 false b2 p
  omega

theorem baseSectorG_touch (f0 f1 f2 f3 b0 b1 b2 p : Nat) :
    Touch (fun i => i = f0 ∨ i = f1 ∨ i = f2 ∨ i = f3 ∨ i = b0 ∨ i = b1 ∨ i = b2 ∨
      i = p ∨ i = p + 1) (baseSectorG f0 f1 f2 f3 b0 b1 b2 p) := by
  let P : Nat → Prop := fun i => i = f0 ∨ i = f1 ∨ i = f2 ∨ i = f3 ∨ i = b0 ∨ i = b1 ∨ i = b2 ∨
    i = p ∨ i = p + 1
  unfold baseSectorG
  have hm1 : Touch P (mctrl4G f0 true f1 true f2 true f3 true b0 p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl4G_touch _ _ _ _ _ _ _ _ _ _)
  have hm2 : Touch P (mctrl3G f0 true f1 true f2 false b0 p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl3G_touch _ _ _ _ _ _ _ _)
  have hm3 : Touch P (mctrl3G f0 true f1 true f2 false b1 p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl3G_touch _ _ _ _ _ _ _ _)
  have hm4 : Touch P (mctrl3G f0 true f1 true f2 false b2 p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl3G_touch _ _ _ _ _ _ _ _)
  have hm5 : Touch P (mctrl2G f0 true f1 false b1) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl <;> simp) (mctrl2G_touch _ _ _ _ _)
  have hm6 : Touch P (mctrl2G f0 true f1 false b2) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl <;> simp) (mctrl2G_touch _ _ _ _ _)
  have hm7 : Touch P (mctrl2G f0 false f1 true b1) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl <;> simp) (mctrl2G_touch _ _ _ _ _)
  have hm8 : Touch P (mctrl3G f0 false f1 false f2 true b0 p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl3G_touch _ _ _ _ _ _ _ _)
  have hm9 : Touch P (mctrl3G f0 false f1 false f2 true b1 p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl3G_touch _ _ _ _ _ _ _ _)
  have hm10 : Touch P (mctrl4G f0 false f1 false f2 false f3 true b2 p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl4G_touch _ _ _ _ _ _ _ _ _ _)
  have hm11 : Touch P (mctrl4G f0 false f1 false f2 false f3 false b0 p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl4G_touch _ _ _ _ _ _ _ _ _ _)
  have hm12 : Touch P (mctrl4G f0 false f1 false f2 false f3 false b2 p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl4G_touch _ _ _ _ _ _ _ _ _ _)
  exact touch_append (touch_append (touch_append (touch_append (touch_append (touch_append
    (touch_append (touch_append (touch_append (touch_append (touch_append hm1 hm2) hm3) hm4) hm5) hm6)
    hm7) hm8) hm9) hm10) hm11) hm12

theorem baseSectorG_valid (f0 f1 f2 f3 b0 b1 b2 p : Nat)
    (hfp : f0 ≠ p ∧ f1 ≠ p ∧ f2 ≠ p + 1 ∧ f3 ≠ p + 1)
    (hfb : (f0 ≠ b0 ∧ f0 ≠ b1 ∧ f0 ≠ b2) ∧ (f1 ≠ b0 ∧ f1 ≠ b1 ∧ f1 ≠ b2) ∧
      (f2 ≠ b0 ∧ f2 ≠ b1 ∧ f2 ≠ b2) ∧ (f3 ≠ b0 ∧ f3 ≠ b1 ∧ f3 ≠ b2))
    (hpb : (p ≠ b0 ∧ p ≠ b1 ∧ p ≠ b2) ∧ (p + 1 ≠ b0 ∧ p + 1 ≠ b1 ∧ p + 1 ≠ b2)) :
    Valid (baseSectorG f0 f1 f2 f3 b0 b1 b2 p) := by
  unfold baseSectorG
  exact valid_append (valid_append (valid_append (valid_append (valid_append (valid_append
    (valid_append (valid_append (valid_append (valid_append (valid_append
      (mctrl4G_valid _ _ _ _ _ _ _ _ _ _ hfp.1 hfp.2.1 hfp.2.2.1 hpb.2.1 hfb.2.2.2.1)
      (mctrl3G_valid _ _ _ _ _ _ _ _ hfp.1 hfp.2.1 hpb.1.1 hfb.2.2.1.1))
      (mctrl3G_valid _ _ _ _ _ _ _ _ hfp.1 hfp.2.1 hpb.1.2.1 hfb.2.2.1.2.1))
      (mctrl3G_valid _ _ _ _ _ _ _ _ hfp.1 hfp.2.1 hpb.1.2.2 hfb.2.2.1.2.2))
      (mctrl2G_valid _ _ _ _ _ hfb.1.2.1 hfb.2.1.2.1))
      (mctrl2G_valid _ _ _ _ _ hfb.1.2.2 hfb.2.1.2.2))
      (mctrl2G_valid _ _ _ _ _ hfb.1.2.1 hfb.2.1.2.1))
      (mctrl3G_valid _ _ _ _ _ _ _ _ hfp.1 hfp.2.1 hpb.1.1 hfb.2.2.1.1))
      (mctrl3G_valid _ _ _ _ _ _ _ _ hfp.1 hfp.2.1 hpb.1.2.1 hfb.2.2.1.2.1))
      (mctrl4G_valid _ _ _ _ _ _ _ _ _ _ hfp.1 hfp.2.1 hfp.2.2.1 hpb.2.2.2 hfb.2.2.2.2.2))
      (mctrl4G_valid _ _ _ _ _ _ _ _ _ _ hfp.1 hfp.2.1 hfp.2.2.1 hpb.2.1 hfb.2.2.2.1))
      (mctrl4G_valid _ _ _ _ _ _ _ _ _ _ hfp.1 hfp.2.1 hfp.2.2.1 hpb.2.2.2 hfb.2.2.2.2.2)

theorem baseSectorG_spec (f0 f1 f2 f3 b0 b1 b2 p : Nat)
    (hff : f0 ≠ f1 ∧ f0 ≠ f2 ∧ f0 ≠ f3 ∧ f1 ≠ f2 ∧ f1 ≠ f3 ∧ f2 ≠ f3)
    (hbb : b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2)
    (hfb : (f0 ≠ b0 ∧ f0 ≠ b1 ∧ f0 ≠ b2) ∧ (f1 ≠ b0 ∧ f1 ≠ b1 ∧ f1 ≠ b2) ∧
      (f2 ≠ b0 ∧ f2 ≠ b1 ∧ f2 ≠ b2) ∧ (f3 ≠ b0 ∧ f3 ≠ b1 ∧ f3 ≠ b2))
    (hfp : (f0 ≠ p ∧ f1 ≠ p ∧ f2 ≠ p ∧ f3 ≠ p) ∧
      (f0 ≠ p + 1 ∧ f1 ≠ p + 1 ∧ f2 ≠ p + 1 ∧ f3 ≠ p + 1))
    (hpb : (p ≠ b0 ∧ p ≠ b1 ∧ p ≠ b2) ∧ (p + 1 ≠ b0 ∧ p + 1 ≠ b1 ∧ p + 1 ≠ b2))
    (σ : Asg) (hz0 : σ p = false) (hz1 : σ (p + 1) = false) :
    let sec := baseSectorFlags (σ f0) (σ f1) (σ f2) (σ f3)
    run (baseSectorG f0 f1 f2 f3 b0 b1 b2 p) σ = fun i =>
      if i = b0 then σ b0 ^^ natBit sec 0
      else if i = b1 then σ b1 ^^ natBit sec 1
      else if i = b2 then σ b2 ^^ natBit sec 2
      else σ i := by
  intro sec
  unfold baseSectorG
  simp only [run_append]
  rw [mctrl4G_spec f0 true f1 true f2 true f3 true b0 p hff.1 hff.2.1 hff.2.2.1 hff.2.2.2.1
    hff.2.2.2.2.1 hff.2.2.2.2.2 hfb.1.1 hfb.2.1.1 hfb.2.2.1.1 hfb.2.2.2.1 hfp.1.1 hfp.1.2.1
    hfp.1.2.2.1 hfp.1.2.2.2 hpb.1.1 hfp.2.1 hfp.2.2.1 hfp.2.2.2.1 hfp.2.2.2.2 hpb.2.1 σ hz0 hz1]
  rw [mctrl3G_spec f0 true f1 true f2 false b0 p hff.1 hff.2.1 hff.2.2.2.1 hfb.1.1 hfb.2.1.1
    hfb.2.2.1.1 hfp.1.1 hfp.1.2.1 hfp.1.2.2.1 hpb.1.1 _ (by simp [hpb.1.1, hz0])]
  rw [mctrl3G_spec f0 true f1 true f2 false b1 p hff.1 hff.2.1 hff.2.2.2.1 hfb.1.2.1 hfb.2.1.2.1
    hfb.2.2.1.2.1 hfp.1.1 hfp.1.2.1 hfp.1.2.2.1 hpb.1.2.1 _ (by simp [hpb.1.1, hz0])]
  rw [mctrl3G_spec f0 true f1 true f2 false b2 p hff.1 hff.2.1 hff.2.2.2.1 hfb.1.2.2 hfb.2.1.2.2
    hfb.2.2.1.2.2 hfp.1.1 hfp.1.2.1 hfp.1.2.2.1 hpb.1.2.2 _ (by simp [hpb.1.1, hpb.1.2.1, hz0])]
  rw [mctrl2G_spec f0 true f1 false b1 hff.1 hfb.1.2.1 hfb.2.1.2.1]
  rw [mctrl2G_spec f0 true f1 false b2 hff.1 hfb.1.2.2 hfb.2.1.2.2]
  rw [mctrl2G_spec f0 false f1 true b1 hff.1 hfb.1.2.1 hfb.2.1.2.1]
  rw [mctrl3G_spec f0 false f1 false f2 true b0 p hff.1 hff.2.1 hff.2.2.2.1 hfb.1.1 hfb.2.1.1
    hfb.2.2.1.1 hfp.1.1 hfp.1.2.1 hfp.1.2.2.1 hpb.1.1 _ (by simp [hpb.1.1, hpb.1.2.1, hpb.1.2.2, hz0])]
  rw [mctrl3G_spec f0 false f1 false f2 true b1 p hff.1 hff.2.1 hff.2.2.2.1 hfb.1.2.1 hfb.2.1.2.1
    hfb.2.2.1.2.1 hfp.1.1 hfp.1.2.1 hfp.1.2.2.1 hpb.1.2.1 _ (by simp [hpb.1.1, hpb.1.2.1, hpb.1.2.2, hz0])]
  rw [mctrl4G_spec f0 false f1 false f2 false f3 true b2 p hff.1 hff.2.1 hff.2.2.1 hff.2.2.2.1
    hff.2.2.2.2.1 hff.2.2.2.2.2 hfb.1.2.2 hfb.2.1.2.2 hfb.2.2.1.2.2 hfb.2.2.2.2.2 hfp.1.1 hfp.1.2.1
    hfp.1.2.2.1 hfp.1.2.2.2 hpb.1.2.2 hfp.2.1 hfp.2.2.1 hfp.2.2.2.1 hfp.2.2.2.2 hpb.2.2.2 _
    (by simp [hpb.1.1, hpb.1.2.1, hpb.1.2.2, hz0]) (by simp [hpb.2.1, hpb.2.2.1, hpb.2.2.2, hz1])]
  rw [mctrl4G_spec f0 false f1 false f2 false f3 false b0 p hff.1 hff.2.1 hff.2.2.1 hff.2.2.2.1
    hff.2.2.2.2.1 hff.2.2.2.2.2 hfb.1.1 hfb.2.1.1 hfb.2.2.1.1 hfb.2.2.2.1 hfp.1.1 hfp.1.2.1
    hfp.1.2.2.1 hfp.1.2.2.2 hpb.1.1 hfp.2.1 hfp.2.2.1 hfp.2.2.2.1 hfp.2.2.2.2 hpb.2.1 _
    (by simp [hpb.1.1, hpb.1.2.1, hpb.1.2.2, hz0]) (by simp [hpb.2.1, hpb.2.2.1, hpb.2.2.2, hz1])]
  rw [mctrl4G_spec f0 false f1 false f2 false f3 false b2 p hff.1 hff.2.1 hff.2.2.1 hff.2.2.2.1
    hff.2.2.2.2.1 hff.2.2.2.2.2 hfb.1.2.2 hfb.2.1.2.2 hfb.2.2.1.2.2 hfb.2.2.2.2.2 hfp.1.1 hfp.1.2.1
    hfp.1.2.2.1 hfp.1.2.2.2 hpb.1.2.2 hfp.2.1 hfp.2.2.1 hfp.2.2.2.1 hfp.2.2.2.2 hpb.2.2.2 _
    (by simp [hpb.1.1, hpb.1.2.1, hpb.1.2.2, hz0]) (by simp [hpb.2.1, hpb.2.2.1, hpb.2.2.2, hz1])]
  funext i
  simp only [hfb.1.1, hfb.1.2.1, hfb.1.2.2, hfb.2.1.1, hfb.2.1.2.1, hfb.2.1.2.2,
    hfb.2.2.1.1, hfb.2.2.1.2.1, hfb.2.2.1.2.2, hfb.2.2.2.1, hfb.2.2.2.2.1, hfb.2.2.2.2.2,
    hbb.1, hbb.2.1, hbb.2.2, hbb.1.symm, hbb.2.1.symm, hbb.2.2.symm, ↓reduceIte]
  by_cases hi0 : i = b0
  · subst hi0
    simp only [hbb.1, hbb.2.1, hbb.1.symm, hbb.2.1.symm, ↓reduceIte, sec]
    cases σ f0 <;> cases σ f1 <;> cases σ f2 <;> cases σ f3 <;> cases σ i <;> decide
  · by_cases hi1 : i = b1
    · subst hi1
      simp only [hi0, hbb.2.2, hbb.2.2.symm, ↓reduceIte, sec]
      cases σ f0 <;> cases σ f1 <;> cases σ f2 <;> cases σ f3 <;> cases σ i <;> decide
    · by_cases hi2 : i = b2
      · subst hi2
        simp only [hi0, hi1, ↓reduceIte, sec]
        cases σ f0 <;> cases σ f1 <;> cases σ f2 <;> cases σ f3 <;> cases σ i <;> decide
      · simp only [hi0, hi1, hi2, ↓reduceIte]

/-- Write one step bit `stepBitFlags (σ t0) (σ t1) (σ t2) (σ f0) (σ f1) (σ f2) (σ f3) (σ f4)`
    into `tgt` (XORed), using 2 clean scratch wires `p, p + 1` (≤ 104 gates). -/
def stepBitG (t0 t1 t2 f0 f1 f2 f3 f4 tgt p : Nat) : List AG :=
  mctrl4G t0 false t1 false t2 false f0 false tgt p ++
  mctrl4G t0 true  t1 false t2 false f1 false tgt p ++
  mctrl4G t0 false t1 true  t2 false f1 false tgt p ++
  mctrl4G t0 true  t1 true  t2 false f2 false tgt p ++
  mctrl4G t0 false t1 false t2 true  f2 false tgt p ++
  mctrl4G t0 true  t1 false t2 true  f3 false tgt p ++
  mctrl4G t0 false t1 true  t2 true  f3 false tgt p ++
  mctrl4G t0 true  t1 true  t2 true  f4 false tgt p

theorem length_stepBitG_le (t0 t1 t2 f0 f1 f2 f3 f4 tgt p : Nat) :
    (stepBitG t0 t1 t2 f0 f1 f2 f3 f4 tgt p).length ≤ 104 := by
  unfold stepBitG
  simp only [List.length_append]
  have h1 := length_mctrl4G_le t0 false t1 false t2 false f0 false tgt p
  have h2 := length_mctrl4G_le t0 true  t1 false t2 false f1 false tgt p
  have h3 := length_mctrl4G_le t0 false t1 true  t2 false f1 false tgt p
  have h4 := length_mctrl4G_le t0 true  t1 true  t2 false f2 false tgt p
  have h5 := length_mctrl4G_le t0 false t1 false t2 true  f2 false tgt p
  have h6 := length_mctrl4G_le t0 true  t1 false t2 true  f3 false tgt p
  have h7 := length_mctrl4G_le t0 false t1 true  t2 true  f3 false tgt p
  have h8 := length_mctrl4G_le t0 true  t1 true  t2 true  f4 false tgt p
  omega

theorem stepBitG_touch (t0 t1 t2 f0 f1 f2 f3 f4 tgt p : Nat) :
    Touch (fun i => i = t0 ∨ i = t1 ∨ i = t2 ∨ i = f0 ∨ i = f1 ∨ i = f2 ∨ i = f3 ∨ i = f4 ∨
      i = tgt ∨ i = p ∨ i = p + 1) (stepBitG t0 t1 t2 f0 f1 f2 f3 f4 tgt p) := by
  let P : Nat → Prop := fun i => i = t0 ∨ i = t1 ∨ i = t2 ∨ i = f0 ∨ i = f1 ∨ i = f2 ∨ i = f3 ∨
    i = f4 ∨ i = tgt ∨ i = p ∨ i = p + 1
  unfold stepBitG
  have hm1 : Touch P (mctrl4G t0 false t1 false t2 false f0 false tgt p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl4G_touch _ _ _ _ _ _ _ _ _ _)
  have hm2 : Touch P (mctrl4G t0 true t1 false t2 false f1 false tgt p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl4G_touch _ _ _ _ _ _ _ _ _ _)
  have hm3 : Touch P (mctrl4G t0 false t1 true t2 false f1 false tgt p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl4G_touch _ _ _ _ _ _ _ _ _ _)
  have hm4 : Touch P (mctrl4G t0 true t1 true t2 false f2 false tgt p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl4G_touch _ _ _ _ _ _ _ _ _ _)
  have hm5 : Touch P (mctrl4G t0 false t1 false t2 true f2 false tgt p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl4G_touch _ _ _ _ _ _ _ _ _ _)
  have hm6 : Touch P (mctrl4G t0 true t1 false t2 true f3 false tgt p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl4G_touch _ _ _ _ _ _ _ _ _ _)
  have hm7 : Touch P (mctrl4G t0 false t1 true t2 true f3 false tgt p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl4G_touch _ _ _ _ _ _ _ _ _ _)
  have hm8 : Touch P (mctrl4G t0 true t1 true t2 true f4 false tgt p) :=
    touch_mono (fun i hi => by dsimp only [P]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (mctrl4G_touch _ _ _ _ _ _ _ _ _ _)
  exact touch_append (touch_append (touch_append (touch_append (touch_append (touch_append
    (touch_append hm1 hm2) hm3) hm4) hm5) hm6) hm7) hm8

theorem stepBitG_valid (t0 t1 t2 f0 f1 f2 f3 f4 tgt p : Nat)
    (htp : t0 ≠ p ∧ t1 ≠ p ∧ t2 ≠ p + 1 ∧ p + 1 ≠ tgt)
    (hft : f0 ≠ tgt ∧ f1 ≠ tgt ∧ f2 ≠ tgt ∧ f3 ≠ tgt ∧ f4 ≠ tgt) :
    Valid (stepBitG t0 t1 t2 f0 f1 f2 f3 f4 tgt p) := by
  unfold stepBitG
  exact valid_append (valid_append (valid_append (valid_append (valid_append (valid_append
    (valid_append
      (mctrl4G_valid _ _ _ _ _ _ _ _ _ _ htp.1 htp.2.1 htp.2.2.1 htp.2.2.2 hft.1)
      (mctrl4G_valid _ _ _ _ _ _ _ _ _ _ htp.1 htp.2.1 htp.2.2.1 htp.2.2.2 hft.2.1))
      (mctrl4G_valid _ _ _ _ _ _ _ _ _ _ htp.1 htp.2.1 htp.2.2.1 htp.2.2.2 hft.2.1))
      (mctrl4G_valid _ _ _ _ _ _ _ _ _ _ htp.1 htp.2.1 htp.2.2.1 htp.2.2.2 hft.2.2.1))
      (mctrl4G_valid _ _ _ _ _ _ _ _ _ _ htp.1 htp.2.1 htp.2.2.1 htp.2.2.2 hft.2.2.1))
      (mctrl4G_valid _ _ _ _ _ _ _ _ _ _ htp.1 htp.2.1 htp.2.2.1 htp.2.2.2 hft.2.2.2.1))
      (mctrl4G_valid _ _ _ _ _ _ _ _ _ _ htp.1 htp.2.1 htp.2.2.1 htp.2.2.2 hft.2.2.2.1))
      (mctrl4G_valid _ _ _ _ _ _ _ _ _ _ htp.1 htp.2.1 htp.2.2.1 htp.2.2.2 hft.2.2.2.2)

theorem stepBitG_spec (t0 t1 t2 f0 f1 f2 f3 f4 tgt p : Nat)
    (htt : t0 ≠ t1 ∧ t0 ≠ t2 ∧ t1 ≠ t2)
    (htf : (t0 ≠ f0 ∧ t0 ≠ f1 ∧ t0 ≠ f2 ∧ t0 ≠ f3 ∧ t0 ≠ f4) ∧
      (t1 ≠ f0 ∧ t1 ≠ f1 ∧ t1 ≠ f2 ∧ t1 ≠ f3 ∧ t1 ≠ f4) ∧
      (t2 ≠ f0 ∧ t2 ≠ f1 ∧ t2 ≠ f2 ∧ t2 ≠ f3 ∧ t2 ≠ f4))
    (htgt : t0 ≠ tgt ∧ t1 ≠ tgt ∧ t2 ≠ tgt ∧ f0 ≠ tgt ∧ f1 ≠ tgt ∧ f2 ≠ tgt ∧ f3 ≠ tgt ∧ f4 ≠ tgt)
    (hp0 : t0 ≠ p ∧ t1 ≠ p ∧ t2 ≠ p ∧ f0 ≠ p ∧ f1 ≠ p ∧ f2 ≠ p ∧ f3 ≠ p ∧ f4 ≠ p ∧ p ≠ tgt)
    (hp1 : t0 ≠ p + 1 ∧ t1 ≠ p + 1 ∧ t2 ≠ p + 1 ∧ f0 ≠ p + 1 ∧ f1 ≠ p + 1 ∧ f2 ≠ p + 1 ∧
      f3 ≠ p + 1 ∧ f4 ≠ p + 1 ∧ p + 1 ≠ tgt)
    (σ : Asg) (hz0 : σ p = false) (hz1 : σ (p + 1) = false) :
    run (stepBitG t0 t1 t2 f0 f1 f2 f3 f4 tgt p) σ = fun i =>
      if i = tgt then
        σ tgt ^^ stepBitFlags (σ t0) (σ t1) (σ t2) (σ f0) (σ f1) (σ f2) (σ f3) (σ f4)
      else σ i := by
  unfold stepBitG
  simp only [run_append]
  rw [mctrl4G_spec t0 false t1 false t2 false f0 false tgt p htt.1 htt.2.1 htf.1.1 htt.2.2 htf.2.1.1
    htf.2.2.1 htgt.1 htgt.2.1 htgt.2.2.1 htgt.2.2.2.1 hp0.1 hp0.2.1 hp0.2.2.1 hp0.2.2.2.1
    hp0.2.2.2.2.2.2.2.2 hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1 hp1.2.2.2.2.2.2.2.2 σ hz0 hz1]
  rw [mctrl4G_spec t0 true t1 false t2 false f1 false tgt p htt.1 htt.2.1 htf.1.2.1 htt.2.2 htf.2.1.2.1
    htf.2.2.2.1 htgt.1 htgt.2.1 htgt.2.2.1 htgt.2.2.2.2.1 hp0.1 hp0.2.1 hp0.2.2.1 hp0.2.2.2.2.1
    hp0.2.2.2.2.2.2.2.2 hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2 _
    (by simp [hp0.2.2.2.2.2.2.2.2, hz0]) (by simp [hp1.2.2.2.2.2.2.2.2, hz1])]
  rw [mctrl4G_spec t0 false t1 true t2 false f1 false tgt p htt.1 htt.2.1 htf.1.2.1 htt.2.2 htf.2.1.2.1
    htf.2.2.2.1 htgt.1 htgt.2.1 htgt.2.2.1 htgt.2.2.2.2.1 hp0.1 hp0.2.1 hp0.2.2.1 hp0.2.2.2.2.1
    hp0.2.2.2.2.2.2.2.2 hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2 _
    (by simp [hp0.2.2.2.2.2.2.2.2, hz0]) (by simp [hp1.2.2.2.2.2.2.2.2, hz1])]
  rw [mctrl4G_spec t0 true t1 true t2 false f2 false tgt p htt.1 htt.2.1 htf.1.2.2.1 htt.2.2 htf.2.1.2.2.1
    htf.2.2.2.2.1 htgt.1 htgt.2.1 htgt.2.2.1 htgt.2.2.2.2.2.1 hp0.1 hp0.2.1 hp0.2.2.1 hp0.2.2.2.2.2.1
    hp0.2.2.2.2.2.2.2.2 hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2 _
    (by simp [hp0.2.2.2.2.2.2.2.2, hz0]) (by simp [hp1.2.2.2.2.2.2.2.2, hz1])]
  rw [mctrl4G_spec t0 false t1 false t2 true f2 false tgt p htt.1 htt.2.1 htf.1.2.2.1 htt.2.2 htf.2.1.2.2.1
    htf.2.2.2.2.1 htgt.1 htgt.2.1 htgt.2.2.1 htgt.2.2.2.2.2.1 hp0.1 hp0.2.1 hp0.2.2.1 hp0.2.2.2.2.2.1
    hp0.2.2.2.2.2.2.2.2 hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2 _
    (by simp [hp0.2.2.2.2.2.2.2.2, hz0]) (by simp [hp1.2.2.2.2.2.2.2.2, hz1])]
  rw [mctrl4G_spec t0 true t1 false t2 true f3 false tgt p htt.1 htt.2.1 htf.1.2.2.2.1 htt.2.2 htf.2.1.2.2.2.1
    htf.2.2.2.2.2.1 htgt.1 htgt.2.1 htgt.2.2.1 htgt.2.2.2.2.2.2.1 hp0.1 hp0.2.1 hp0.2.2.1 hp0.2.2.2.2.2.2.1
    hp0.2.2.2.2.2.2.2.2 hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2 _
    (by simp [hp0.2.2.2.2.2.2.2.2, hz0]) (by simp [hp1.2.2.2.2.2.2.2.2, hz1])]
  rw [mctrl4G_spec t0 false t1 true t2 true f3 false tgt p htt.1 htt.2.1 htf.1.2.2.2.1 htt.2.2 htf.2.1.2.2.2.1
    htf.2.2.2.2.2.1 htgt.1 htgt.2.1 htgt.2.2.1 htgt.2.2.2.2.2.2.1 hp0.1 hp0.2.1 hp0.2.2.1 hp0.2.2.2.2.2.2.1
    hp0.2.2.2.2.2.2.2.2 hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2 _
    (by simp [hp0.2.2.2.2.2.2.2.2, hz0]) (by simp [hp1.2.2.2.2.2.2.2.2, hz1])]
  rw [mctrl4G_spec t0 true t1 true t2 true f4 false tgt p htt.1 htt.2.1 htf.1.2.2.2.2 htt.2.2 htf.2.1.2.2.2.2
    htf.2.2.2.2.2.2 htgt.1 htgt.2.1 htgt.2.2.1 htgt.2.2.2.2.2.2.2 hp0.1 hp0.2.1 hp0.2.2.1 hp0.2.2.2.2.2.2.2.1
    hp0.2.2.2.2.2.2.2.2 hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2 _
    (by simp [hp0.2.2.2.2.2.2.2.2, hz0]) (by simp [hp1.2.2.2.2.2.2.2.2, hz1])]
  funext i
  simp only [htgt.1, htgt.2.1, htgt.2.2.1, htgt.2.2.2.1, htgt.2.2.2.2.1, htgt.2.2.2.2.2.1,
    htgt.2.2.2.2.2.2.1, htgt.2.2.2.2.2.2.2, ↓reduceIte]
  by_cases hi : i = tgt
  · subst hi
    simp only [↓reduceIte, stepBitFlags]
    cases σ t0 <;> cases σ t1 <;> cases σ t2 <;> simp
  · simp only [hi, ↓reduceIte]

/-- Base level (`j = L - 1`): computes `baseSector` into `cBase + 1 .. cBase + 3` and
    Bennett-uncomputes all `kitaevDecodeSize cw` scratch wires back to `false`. -/
def kitaevBaseLevelG (osBase cBase S L cw p : Nat) : List AG :=
  let j := L - 1
  let fwd := levelFlagsFwdG (osBase + (2 * j) * S) (osBase + (2 * j + 1) * S) S cw p
  fwd ++
  baseSectorG (p + kdOffF0) (p + kdOffF1) (p + kdOffF2) (p + kdOffF3)
    (cBase + 1) (cBase + 2) (cBase + 3) (p + kdOffWork cw) ++
  fwd.reverse

/-- Step `m` (`1 ≤ m ≤ L - 1`, processing level `j = L - 1 - m`): computes bit `m + 3` of
    `cBase` from bits `m, m + 1, m + 2` and level-`j` outcomes, uncomputing all scratch. -/
def kitaevStepLevelG (osBase cBase S L cw p m : Nat) : List AG :=
  let j := L - 1 - m
  let fwd := levelFlagsFwdG (osBase + (2 * j) * S) (osBase + (2 * j + 1) * S) S cw p
  fwd ++
  stepBitG (cBase + m) (cBase + m + 1) (cBase + m + 2)
    (p + kdOffF0) (p + kdOffF1) (p + kdOffF2) (p + kdOffF3) (p + kdOffF4)
    (cBase + m + 3) (p + kdOffWork cw) ++
  fwd.reverse

/-- Loop over steps `m = 1 .. k`. -/
def kitaevDecodeLoopG (osBase cBase S L cw p : Nat) : Nat → List AG
  | 0 => []
  | k + 1 => kitaevDecodeLoopG osBase cBase S L cw p k ++
      kitaevStepLevelG osBase cBase S L cw p (k + 1)

/-- **Reversible H-free clean-ancilla Kitaev decoder (`kitaevDecodeG`):**
    Reads `2 * L * S` outcome wires at `osBase`, writes the `(L + 3)`-bit dyadic numerator
    `c = kitaevDecodeNat S L os` (with `Q = 2 ^ (L + 3)`) into `cBase .. cBase + L + 2`,
    preserves `osBase` and all external wires, and restores all `kitaevDecodeSize cw = 7 * cw + 6`
    scratch wires at `p` to `false`. -/
def kitaevDecodeG (osBase cBase S L cw p : Nat) : List AG :=
  [.x cBase] ++
  kitaevBaseLevelG osBase cBase S L cw p ++
  kitaevDecodeLoopG osBase cBase S L cw p (L - 1)

/-- **PROVED.** Explicit polynomial gate-count bound for `kitaevDecodeG`. -/
theorem length_kitaevDecodeG_poly (osBase cBase S L cw p : Nat) (hL : 0 < L) :
    (kitaevDecodeG osBase cBase S L cw p).length ≤
      L * (S * (12 * cw + 8) + 352 * cw + 155) + 1 := by
  have hloop : ∀ k, (kitaevDecodeLoopG osBase cBase S L cw p k).length ≤
      k * (S * (12 * cw + 8) + 352 * cw + 155) := by
    intro k
    induction k with
    | zero => simp [kitaevDecodeLoopG]
    | succ k ih =>
      unfold kitaevDecodeLoopG kitaevStepLevelG
      simp only [List.length_append, List.length_reverse]
      have hf := length_levelFlagsFwdG_le (osBase + 2 * (L - 1 - (k + 1)) * S)
        (osBase + (2 * (L - 1 - (k + 1)) + 1) * S) S cw p
      have hs := length_stepBitG_le (cBase + (k + 1)) (cBase + (k + 1) + 1) (cBase + (k + 1) + 2)
        (p + kdOffF0) (p + kdOffF1) (p + kdOffF2) (p + kdOffF3) (p + kdOffF4)
        (cBase + (k + 1) + 3) (p + kdOffWork cw)
      have h2S : 2 * (S * (6 * cw + 4)) = S * (12 * cw + 8) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 S, Nat.mul_assoc]; congr 1; omega
      rw [Nat.succ_mul k]
      omega
  unfold kitaevDecodeG kitaevBaseLevelG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  have hf := length_levelFlagsFwdG_le (osBase + 2 * (L - 1) * S)
    (osBase + (2 * (L - 1) + 1) * S) S cw p
  have hb := length_baseSectorG_le (p + kdOffF0) (p + kdOffF1) (p + kdOffF2) (p + kdOffF3)
    (cBase + 1) (cBase + 2) (cBase + 3) (p + kdOffWork cw)
  have hl := hloop (L - 1)
  have h2S : 2 * (S * (6 * cw + 4)) = S * (12 * cw + 8) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 S, Nat.mul_assoc]; congr 1; omega
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have hLsub : L'.succ - 1 = L' := Nat.succ_sub_one L'
  rw [hLsub] at hl hf ⊢
  rw [Nat.succ_mul L']
  omega

theorem kitaevDecodeG_touch (osBase cBase S L cw p : Nat) (hL : 0 < L) (hcw : 2 ≤ cw) :
    Touch (fun i => (osBase ≤ i ∧ i < osBase + 2 * L * S) ∨
      (cBase ≤ i ∧ i < cBase + (L + 3)) ∨
      (p ≤ i ∧ i < p + kitaevDecodeSize cw))
      (kitaevDecodeG osBase cBase S L cw p) := by
  let P : Nat → Prop := fun i => (osBase ≤ i ∧ i < osBase + 2 * L * S) ∨
    (cBase ≤ i ∧ i < cBase + (L + 3)) ∨ (p ≤ i ∧ i < p + kitaevDecodeSize cw)
  have hfwd_touch : ∀ j, j < L →
      Touch P (levelFlagsFwdG (osBase + (2 * j) * S) (osBase + (2 * j + 1) * S) S cw p) := by
    intro j hj
    refine touch_mono (fun i hi => ?_)
      (levelFlagsFwdG_touch (osBase + (2 * j) * S) (osBase + (2 * j + 1) * S) S cw p hcw)
    dsimp only [P]
    have h2j : (2 * j + 2) * S ≤ 2 * L * S := Nat.mul_le_mul_right S (by omega)
    have h2j1 : (2 * j + 1) * S + S = (2 * j + 2) * S := by rw [← Nat.add_one_mul]
    have h2j0 : (2 * j) * S + S ≤ (2 * j + 2) * S := by
      have := Nat.mul_le_mul_right S (show 2 * j + 1 ≤ 2 * j + 2 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    rcases hi with h | h | h
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr h)
  have hbase : Touch P (kitaevBaseLevelG osBase cBase S L cw p) := by
    unfold kitaevBaseLevelG
    have hf := hfwd_touch (L - 1) (by omega)
    refine touch_append (touch_append hf ?_) (touch_reverse hf)
    refine touch_mono (fun i hi => ?_) (baseSectorG_touch _ _ _ _ _ _ _ _)
    dsimp only [P, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffWork, kitaevDecodeSize] at hi ⊢
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hloop : ∀ k, k ≤ L - 1 → Touch P (kitaevDecodeLoopG osBase cBase S L cw p k) := by
    intro k hk
    induction k with
    | zero => intro _ h; simp [kitaevDecodeLoopG] at h
    | succ k ih =>
      unfold kitaevDecodeLoopG kitaevStepLevelG
      have hf := hfwd_touch (L - 1 - (k + 1)) (by omega)
      refine touch_append (ih (by omega)) (touch_append (touch_append hf ?_) (touch_reverse hf))
      refine touch_mono (fun i hi => ?_) (stepBitG_touch _ _ _ _ _ _ _ _ _ _)
      dsimp only [P, kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffWork, kitaevDecodeSize] at hi ⊢
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  unfold kitaevDecodeG
  refine touch_append (touch_append ?_ hbase) (hloop (L - 1) (Nat.le_refl _))
  intro g hg; simp only [List.mem_singleton] at hg; subst hg
  simp only [AG.all, P]; exact Or.inr (Or.inl ⟨Nat.le_refl _, by omega⟩)

theorem kitaevDecodeG_valid (osBase cBase S L cw p : Nat) (hL : 0 < L) (hcw : 2 ≤ cw)
    (hOsP : Out osBase (2 * L * S) p (kitaevDecodeSize cw))
    (hCP : Out cBase (L + 3) p (kitaevDecodeSize cw)) :
    Valid (kitaevDecodeG osBase cBase S L cw p) := by
  unfold Out kitaevDecodeSize at hOsP hCP
  have hfwd_valid : ∀ j, j < L →
      Valid (levelFlagsFwdG (osBase + (2 * j) * S) (osBase + (2 * j + 1) * S) S cw p) := by
    intro j hj
    have h2j : (2 * j + 2) * S ≤ 2 * L * S := Nat.mul_le_mul_right S (by omega)
    have h2j1 : (2 * j + 1) * S + S = (2 * j + 2) * S := by rw [← Nat.add_one_mul]
    have h2j0 : (2 * j) * S + S ≤ (2 * j + 2) * S := by
      have := Nat.mul_le_mul_right S (show 2 * j + 1 ≤ 2 * j + 2 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    exact levelFlagsFwdG_valid _ _ S cw p hcw
      (by unfold Out kitaevDecodeSize; omega) (by unfold Out kitaevDecodeSize; omega)
  have hbase : Valid (kitaevBaseLevelG osBase cBase S L cw p) := by
    unfold kitaevBaseLevelG
    have hf := hfwd_valid (L - 1) (by omega)
    refine valid_append (valid_append hf ?_) (valid_reverse hf)
    exact baseSectorG_valid _ _ _ _ _ _ _ _
      (by dsimp only [kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffWork]; omega)
      (by dsimp only [kdOffF0, kdOffF1, kdOffF2, kdOffF3]; omega)
      (by dsimp only [kdOffWork]; omega)
  have hloop : ∀ k, k ≤ L - 1 → Valid (kitaevDecodeLoopG osBase cBase S L cw p k) := by
    intro k hk
    induction k with
    | zero => intro _ h; simp [kitaevDecodeLoopG] at h
    | succ k ih =>
      unfold kitaevDecodeLoopG kitaevStepLevelG
      have hf := hfwd_valid (L - 1 - (k + 1)) (by omega)
      refine valid_append (ih (by omega)) (valid_append (valid_append hf ?_) (valid_reverse hf))
      exact stepBitG_valid _ _ _ _ _ _ _ _ _ _
        (by dsimp only [kdOffWork]; omega)
        (by dsimp only [kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4]; omega)
  unfold kitaevDecodeG
  refine valid_append (valid_append ?_ hbase) (hloop (L - 1) (Nat.le_refl _))
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; trivial

private theorem blockCounts_readBits (σ : Asg) (S : Nat) :
    ∀ (n base k : Nat), k < n →
      (blockCounts S n (readBits σ base (n * S))).getD k 0 = cntF (readBits σ (base + k * S) S)
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, base, k, hk => by
    have hmul : (n + 1) * S = S + n * S := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul]
    simp only [blockCounts, readBits_take, readBits_drop]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.getD_cons_succ]
      rw [blockCounts_readBits σ S n (base + S) k' (by omega)]
      congr 2; rw [Nat.succ_mul]; omega

private theorem estSigns_estsOf_readBits (σ : Asg) (osBase S L j : Nat) (hj : j < L) :
    estSigns (estsOf S L (readBits σ osBase (2 * L * S)) j) =
      levelSigns S (cntF (readBits σ (osBase + (2 * j) * S) S))
                   (cntF (readBits σ (osBase + (2 * j + 1) * S) S)) := by
  unfold estsOf
  rw [blockCounts_readBits σ S (2 * L) osBase (2 * j) (by omega),
      blockCounts_readBits σ S (2 * L) osBase (2 * j + 1) (by omega)]
  exact estSigns_of_counts S _ _

private theorem kitaevBaseLevelG_spec (osBase cBase S L cw p : Nat) (hL : 0 < L) (hcw : 2 ≤ cw)
    (hS : 2 * S + 1 < 2 ^ cw)
    (hOsP : Out osBase (2 * L * S) p (kitaevDecodeSize cw))
    (hCP : Out cBase (L + 3) p (kitaevDecodeSize cw))
    (hOsC : Out osBase (2 * L * S) cBase (L + 3))
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + kitaevDecodeSize cw → σ i = false) :
    let os := readBits σ osBase (2 * L * S)
    let (s0, s1, s2, s3, _) := estSigns (estsOf S L os (L - 1))
    let sec := baseSectorFlags s0 s1 s2 s3
    run (kitaevBaseLevelG osBase cBase S L cw p) σ = fun i =>
      if i = cBase + 1 then σ (cBase + 1) ^^ natBit sec 0
      else if i = cBase + 2 then σ (cBase + 2) ^^ natBit sec 1
      else if i = cBase + 3 then σ (cBase + 3) ^^ natBit sec 2
      else σ i := by
  intro os
  dsimp only
  unfold Out at hOsP hCP hOsC; unfold kitaevDecodeSize at hOsP hCP
  set j := L - 1
  have hj : j < L := by omega
  have h2j : (2 * j + 2) * S ≤ 2 * L * S := Nat.mul_le_mul_right S (by omega)
  have h2j1 : (2 * j + 1) * S + S = (2 * j + 2) * S := by rw [← Nat.add_one_mul]
  have h2j0 : (2 * j) * S + S ≤ (2 * j + 2) * S := by
    have := Nat.mul_le_mul_right S (show 2 * j + 1 ≤ 2 * j + 2 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  set fwd := levelFlagsFwdG (osBase + (2 * j) * S) (osBase + (2 * j + 1) * S) S cw p
  have hfv : Valid fwd := levelFlagsFwdG_valid _ _ S cw p hcw
    (by unfold Out kitaevDecodeSize; omega) (by unfold Out kitaevDecodeSize; omega)
  have hft : Touch (fun i => i ≠ cBase + 1 ∧ i ≠ cBase + 2 ∧ i ≠ cBase + 3) fwd :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
      · dsimp only [kitaevDecodeSize] at h; exact ⟨by omega, by omega, by omega⟩)
      (levelFlagsFwdG_touch _ _ S cw p hcw)
  have hfs := levelFlagsFwdG_spec (osBase + (2 * j) * S) (osBase + (2 * j + 1) * S) S cw p hcw hS
    (by unfold Out kitaevDecodeSize; omega) (by unfold Out kitaevDecodeSize; omega) σ hz
  set σ1 := run fwd σ
  have hsigns : estSigns (estsOf S L os j) =
      levelSigns S (cntF (readBits σ (osBase + (2 * j) * S) S))
                   (cntF (readBits σ (osBase + (2 * j + 1) * S) S)) :=
    estSigns_estsOf_readBits σ osBase S L j hj
  have hbody := baseSectorG_spec (p + kdOffF0) (p + kdOffF1) (p + kdOffF2) (p + kdOffF3)
    (cBase + 1) (cBase + 2) (cBase + 3) (p + kdOffWork cw)
    (by dsimp only [kdOffF0, kdOffF1, kdOffF2, kdOffF3]; omega)
    (by omega)
    (by dsimp only [kdOffF0, kdOffF1, kdOffF2, kdOffF3]; omega)
    (by dsimp only [kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffWork]; omega)
    (by dsimp only [kdOffWork]; omega) σ1
    (hfs.2.2.2.2.2.1 (p + kdOffWork cw) (by dsimp only [kdOffAux, kdOffWork]; omega)
      (by dsimp only [kdOffWork, kitaevDecodeSize]; omega))
    (hfs.2.2.2.2.2.1 (p + kdOffWork cw + 1) (by dsimp only [kdOffAux, kdOffWork]; omega)
      (by dsimp only [kdOffWork, kitaevDecodeSize]; omega))
  set σ2 := run (baseSectorG (p + kdOffF0) (p + kdOffF1) (p + kdOffF2) (p + kdOffF3)
    (cBase + 1) (cBase + 2) (cBase + 3) (p + kdOffWork cw)) σ1
  have hsec : baseSectorFlags (σ1 (p + kdOffF0)) (σ1 (p + kdOffF1)) (σ1 (p + kdOffF2))
      (σ1 (p + kdOffF3)) =
      baseSectorFlags (estSigns (estsOf S L os j)).1 (estSigns (estsOf S L os j)).2.1
        (estSigns (estsOf S L os j)).2.2.1 (estSigns (estsOf S L os j)).2.2.2.1 := by
    dsimp only [σ1, fwd]; rw [hsigns, hfs.1, hfs.2.1, hfs.2.2.1, hfs.2.2.2.1]
  have hc1 : σ1 (cBase + 1) = σ (cBase + 1) := hfs.2.2.2.2.2.2 (cBase + 1) (by unfold kitaevDecodeSize; omega)
  have hc2 : σ1 (cBase + 2) = σ (cBase + 2) := hfs.2.2.2.2.2.2 (cBase + 2) (by unfold kitaevDecodeSize; omega)
  have hc3 : σ1 (cBase + 3) = σ (cBase + 3) := hfs.2.2.2.2.2.2 (cBase + 3) (by unfold kitaevDecodeSize; omega)
  have hrun : run (kitaevBaseLevelG osBase cBase S L cw p) σ = run fwd.reverse σ2 := by
    unfold kitaevBaseLevelG; simp only [run_append]; rfl
  rw [hrun]
  funext i
  by_cases hi1 : i = cBase + 1
  · subst hi1
    rw [run_frame (writes_of_touch (touch_reverse hft)) σ2 (by simp), ite_t rfl]
    have hb := congrFun hbody (cBase + 1)
    rw [show σ2 (cBase + 1) = _ from hb, ite_t rfl, hc1, hsec]
  · by_cases hi2 : i = cBase + 2
    · subst hi2
      rw [run_frame (writes_of_touch (touch_reverse hft)) σ2 (by simp), ite_f hi1, ite_t rfl]
      have hb := congrFun hbody (cBase + 2)
      rw [show σ2 (cBase + 2) = _ from hb, ite_f hi1, ite_t rfl, hc2, hsec]
    · by_cases hi3 : i = cBase + 3
      · subst hi3
        rw [run_frame (writes_of_touch (touch_reverse hft)) σ2 (by simp), ite_f hi1, ite_f hi2, ite_t rfl]
        have hb := congrFun hbody (cBase + 3)
        rw [show σ2 (cBase + 3) = _ from hb, ite_f hi1, ite_f hi2, ite_t rfl, hc3, hsec]
      · rw [ite_f hi1, ite_f hi2, ite_f hi3]
        have hloc := run_local (touch_reverse hft) (σ := σ2) (τ := σ1) (fun r hr => by
          have hb := congrFun hbody r
          rw [show σ2 r = _ from hb, ite_f hr.1, ite_f hr.2.1, ite_f hr.2.2]) i ⟨hi1, hi2, hi3⟩
        rw [hloc]
        exact congrFun (run_reverse hfv σ) i

private theorem kitaevStepLevelG_spec (osBase cBase S L cw p m : Nat) (hL : 0 < L) (hcw : 2 ≤ cw)
    (hm1 : 1 ≤ m) (hmL : m ≤ L - 1) (hS : 2 * S + 1 < 2 ^ cw)
    (hOsP : Out osBase (2 * L * S) p (kitaevDecodeSize cw))
    (hCP : Out cBase (L + 3) p (kitaevDecodeSize cw))
    (hOsC : Out osBase (2 * L * S) cBase (L + 3))
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + kitaevDecodeSize cw → σ i = false) :
    let os := readBits σ osBase (2 * L * S)
    let (s0, s1, s2, s3, s0neg) := estSigns (estsOf S L os (L - 1 - m))
    let b := stepBitFlags (σ (cBase + m)) (σ (cBase + m + 1)) (σ (cBase + m + 2))
      s0 s1 s2 s3 s0neg
    run (kitaevStepLevelG osBase cBase S L cw p m) σ = fun i =>
      if i = cBase + m + 3 then σ (cBase + m + 3) ^^ b else σ i := by
  intro os
  dsimp only
  unfold Out at hOsP hCP hOsC; unfold kitaevDecodeSize at hOsP hCP
  set j := L - 1 - m
  have hj : j < L := by omega
  have h2j : (2 * j + 2) * S ≤ 2 * L * S := Nat.mul_le_mul_right S (by omega)
  have h2j1 : (2 * j + 1) * S + S = (2 * j + 2) * S := by rw [← Nat.add_one_mul]
  have h2j0 : (2 * j) * S + S ≤ (2 * j + 2) * S := by
    have := Nat.mul_le_mul_right S (show 2 * j + 1 ≤ 2 * j + 2 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  set fwd := levelFlagsFwdG (osBase + (2 * j) * S) (osBase + (2 * j + 1) * S) S cw p
  have hfv : Valid fwd := levelFlagsFwdG_valid _ _ S cw p hcw
    (by unfold Out kitaevDecodeSize; omega) (by unfold Out kitaevDecodeSize; omega)
  have hft : Touch (fun i => i ≠ cBase + m + 3) fwd :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h
      · omega
      · omega
      · dsimp only [kitaevDecodeSize] at h; omega)
      (levelFlagsFwdG_touch _ _ S cw p hcw)
  have hfs := levelFlagsFwdG_spec (osBase + (2 * j) * S) (osBase + (2 * j + 1) * S) S cw p hcw hS
    (by unfold Out kitaevDecodeSize; omega) (by unfold Out kitaevDecodeSize; omega) σ hz
  set σ1 := run fwd σ
  have hsigns : estSigns (estsOf S L os j) =
      levelSigns S (cntF (readBits σ (osBase + (2 * j) * S) S))
                   (cntF (readBits σ (osBase + (2 * j + 1) * S) S)) :=
    estSigns_estsOf_readBits σ osBase S L j hj
  have hbody := stepBitG_spec (cBase + m) (cBase + m + 1) (cBase + m + 2)
    (p + kdOffF0) (p + kdOffF1) (p + kdOffF2) (p + kdOffF3) (p + kdOffF4)
    (cBase + m + 3) (p + kdOffWork cw)
    (by omega)
    (by dsimp only [kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4]; omega)
    (by dsimp only [kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4]; omega)
    (by dsimp only [kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffWork]; omega)
    (by dsimp only [kdOffF0, kdOffF1, kdOffF2, kdOffF3, kdOffF4, kdOffWork]; omega) σ1
    (hfs.2.2.2.2.2.1 (p + kdOffWork cw) (by dsimp only [kdOffAux, kdOffWork]; omega)
      (by dsimp only [kdOffWork, kitaevDecodeSize]; omega))
    (hfs.2.2.2.2.2.1 (p + kdOffWork cw + 1) (by dsimp only [kdOffAux, kdOffWork]; omega)
      (by dsimp only [kdOffWork, kitaevDecodeSize]; omega))
  set σ2 := run (stepBitG (cBase + m) (cBase + m + 1) (cBase + m + 2)
    (p + kdOffF0) (p + kdOffF1) (p + kdOffF2) (p + kdOffF3) (p + kdOffF4)
    (cBase + m + 3) (p + kdOffWork cw)) σ1
  have ht0 : σ1 (cBase + m) = σ (cBase + m) := hfs.2.2.2.2.2.2 _ (by unfold kitaevDecodeSize; omega)
  have ht1 : σ1 (cBase + m + 1) = σ (cBase + m + 1) := hfs.2.2.2.2.2.2 _ (by unfold kitaevDecodeSize; omega)
  have ht2 : σ1 (cBase + m + 2) = σ (cBase + m + 2) := hfs.2.2.2.2.2.2 _ (by unfold kitaevDecodeSize; omega)
  have ht3 : σ1 (cBase + m + 3) = σ (cBase + m + 3) := hfs.2.2.2.2.2.2 _ (by unfold kitaevDecodeSize; omega)
  have hbit : stepBitFlags (σ1 (cBase + m)) (σ1 (cBase + m + 1)) (σ1 (cBase + m + 2))
      (σ1 (p + kdOffF0)) (σ1 (p + kdOffF1)) (σ1 (p + kdOffF2)) (σ1 (p + kdOffF3)) (σ1 (p + kdOffF4)) =
      stepBitFlags (σ (cBase + m)) (σ (cBase + m + 1)) (σ (cBase + m + 2))
        (estSigns (estsOf S L os j)).1 (estSigns (estsOf S L os j)).2.1
        (estSigns (estsOf S L os j)).2.2.1 (estSigns (estsOf S L os j)).2.2.2.1
        (estSigns (estsOf S L os j)).2.2.2.2 := by
    dsimp only [σ1, fwd] at ht0 ht1 ht2 ⊢; rw [hsigns, ht0, ht1, ht2, hfs.1, hfs.2.1, hfs.2.2.1, hfs.2.2.2.1, hfs.2.2.2.2.1]
  have hrun : run (kitaevStepLevelG osBase cBase S L cw p m) σ = run fwd.reverse σ2 := by
    unfold kitaevStepLevelG; simp only [run_append]; rfl
  rw [hrun]
  funext i
  by_cases hi : i = cBase + m + 3
  · subst hi
    rw [run_frame (writes_of_touch (touch_reverse hft)) σ2 (by simp), ite_t rfl]
    have hb := congrFun hbody (cBase + m + 3)
    rw [show σ2 (cBase + m + 3) = _ from hb, ite_t rfl, ht3, hbit]
  · rw [ite_f hi]
    have hloc := run_local (touch_reverse hft) (σ := σ2) (τ := σ1) (fun r hr => by
      have hb := congrFun hbody r
      rw [show σ2 r = _ from hb, ite_f hr]) i hi
    rw [hloc]
    exact congrFun (run_reverse hfv σ) i

private theorem natBit_add_pow (v k : Nat) (hv : v < 2 ^ k) (b : Bool) (r : Nat) :
    natBit (v + b.toNat * 2 ^ k) r =
      if r < k then natBit v r else if r = k then b else false := by
  by_cases hrk : r < k
  · rw [ite_t hrk]
    unfold natBit
    have hdvd2 : 2 * 2 ^ r ∣ 2 ^ k := by
      have : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hdvd2
    have hdiv : (v + b.toNat * (2 * 2 ^ r * q)) / 2 ^ r = v / 2 ^ r + 2 * (b.toNat * q) := by
      have h1 : b.toNat * (2 * 2 ^ r * q) = (2 * (b.toNat * q)) * 2 ^ r := by
        rw [Nat.mul_comm 2 (2 ^ r), Nat.mul_assoc, Nat.mul_comm (2 ^ r) (2 * q), ← Nat.mul_assoc,
          ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm b.toNat 2]
      rw [h1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r)]
    rw [hq, hdiv]; congr 1; omega
  · rw [ite_f hrk]
    by_cases hreq : r = k
    · subst hreq; rw [ite_t rfl]
      unfold natBit
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos r), Nat.div_eq_of_lt hv, Nat.zero_add]
      cases b <;> decide
    · rw [ite_f hreq]
      unfold natBit
      have hlt : v + b.toNat * 2 ^ k < 2 ^ r := by
        have h1 : v + b.toNat * 2 ^ k < 2 ^ (k + 1) := by
          rw [Nat.pow_succ]; cases b <;> simp <;> omega
        exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.div_eq_of_lt hlt]; decide

private theorem decodeNatFrom_split (ests : Nat → Est) :
    ∀ (m j k v : Nat),
      decodeNatFrom ests (m + j) k v =
        decodeNatFrom ests j (k + m) (decodeNatFrom (fun t => ests (t + j)) m k v)
  | 0, j, k, v => by simp [decodeNatFrom]
  | m + 1, j, k, v => by
    rw [show m + 1 + j = (m + j) + 1 by omega]
    simp only [decodeNatFrom]
    rw [decodeNatFrom_split ests m j (k + 1) _, show k + 1 + m = k + (m + 1) by omega]

/-- **PROVED.** Exact clean-ancilla functional specification of `kitaevDecodeG`:
    writes the `(L + 3)`-bit integer `kitaevDecodeNat S L (readBits σ osBase (2 * L * S))`
    into `cBase .. cBase + (L + 3) - 1`, preserves `osBase` and all external wires, and
    restores all `kitaevDecodeSize cw = 7 * cw + 6` scratch wires at `p` to `false`. -/
theorem kitaevDecodeG_spec (osBase cBase S L cw p : Nat) (hL : 0 < L) (hcw : 2 ≤ cw)
    (hS : 2 * S + 1 < 2 ^ cw)
    (hOsP : Out osBase (2 * L * S) p (kitaevDecodeSize cw))
    (hCP : Out cBase (L + 3) p (kitaevDecodeSize cw))
    (hOsC : Out osBase (2 * L * S) cBase (L + 3))
    (σ : Asg)
    (hzP : ∀ i, p ≤ i → i < p + kitaevDecodeSize cw → σ i = false)
    (hzC : ∀ i, cBase ≤ i → i < cBase + (L + 3) → σ i = false) :
    let os := readBits σ osBase (2 * L * S)
    let c := kitaevDecodeNat S L os
    let σ' := run (kitaevDecodeG osBase cBase S L cw p) σ
    val σ' cBase (L + 3) = c ∧
    (∀ i, ¬ (cBase ≤ i ∧ i < cBase + (L + 3)) → σ' i = σ i) := by
  intro os c
  dsimp only
  -- After [.x cBase] ++ kitaevBaseLevelG:
  set σ0 := run ([AG.x cBase] ++ kitaevBaseLevelG osBase cBase S L cw p) σ
  have hc_def : c = decodeNat L (estsOf S L os) := rfl
  generalize hests : estsOf S L os = ests at hc_def
  let v0 := 2 * baseSectorFlags (estSigns (ests (L - 1))).1 (estSigns (ests (L - 1))).2.1
      (estSigns (ests (L - 1))).2.2.1 (estSigns (ests (L - 1))).2.2.2.1 + 1
  have hv0_lt : v0 < 2 ^ 4 := by
    have := baseSectorFlags_lt (estSigns (ests (L - 1))).1 (estSigns (ests (L - 1))).2.1
      (estSigns (ests (L - 1))).2.2.1 (estSigns (ests (L - 1))).2.2.2.1
    omega
  have hσ0 : ∀ i, σ0 i =
      if cBase ≤ i ∧ i < cBase + 4 then natBit v0 (i - cBase) else σ i := by
    set σx := run [AG.x cBase] σ
    have hσx : ∀ i, σx i = if i = cBase then true else σ i := by
      intro i; simp only [σx, run_cons, run_nil, AG.step]
      by_cases h : i = cBase
      · rw [h, ite_t rfl, ite_t rfl, hzC cBase (Nat.le_refl _) (by omega)]; rfl
      · rw [ite_f h, ite_f h]
    have hrb_x : readBits σx osBase (2 * L * S) = os := by
      have hc : ∀ a n, (∀ j, a ≤ j → j < a + n → σx j = σ j) → readBits σx a n = readBits σ a n := by
        intro a n; induction n generalizing a with
        | zero => intro _; rfl
        | succ m ih => intro h; simp [readBits, h a (Nat.le_refl _) (by omega),
            ih (a + 1) (fun j h1 h2 => h j (by omega) (by omega))]
      exact hc osBase (2 * L * S) (fun j h1 h2 => by
        rw [hσx j, ite_f (by unfold Out at hOsC; omega)])
    have hbase := kitaevBaseLevelG_spec osBase cBase S L cw p hL hcw hS hOsP hCP hOsC σx
      (fun i h1 h2 => by rw [hσx i, ite_f (by unfold Out at hCP; omega)]; exact hzP i h1 h2)
    intro i
    have hstep : σ0 i = run (kitaevBaseLevelG osBase cBase S L cw p) σx i := by
      simp only [σ0, σx, run_append]
    rw [hstep, hbase]
    simp only [hrb_x, hests]
    have hnat_odd : ∀ (x r : Nat), natBit (2 * x + 1) (r + 1) = natBit x r := by
      intro x r; unfold natBit
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, ← Nat.div_div_eq_div_mul]
      have : (2 * x + 1) / 2 = x := by omega
      rw [this]
    have hnat0 : natBit v0 0 = true := by unfold natBit v0; simp
    have hnat1 : natBit v0 1 = natBit (baseSectorFlags (estSigns (ests (L - 1))).1
        (estSigns (ests (L - 1))).2.1 (estSigns (ests (L - 1))).2.2.1
        (estSigns (ests (L - 1))).2.2.2.1) 0 := hnat_odd _ 0
    have hnat2 : natBit v0 2 = natBit (baseSectorFlags (estSigns (ests (L - 1))).1
        (estSigns (ests (L - 1))).2.1 (estSigns (ests (L - 1))).2.2.1
        (estSigns (ests (L - 1))).2.2.2.1) 1 := hnat_odd _ 1
    have hnat3 : natBit v0 3 = natBit (baseSectorFlags (estSigns (ests (L - 1))).1
        (estSigns (ests (L - 1))).2.1 (estSigns (ests (L - 1))).2.2.1
        (estSigns (ests (L - 1))).2.2.2.1) 2 := hnat_odd _ 2
    by_cases h0 : i = cBase
    · rw [h0, ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_t (by omega),
        Nat.sub_self, hnat0, hσx cBase, ite_t rfl]
    · by_cases h1 : i = cBase + 1
      · rw [h1, ite_t rfl, ite_t (by omega), Nat.add_sub_cancel_left, hnat1,
          hσx (cBase + 1), ite_f (by omega), hzC (cBase + 1) (by omega) (by omega), Bool.false_xor]
        rfl
      · by_cases h2 : i = cBase + 2
        · rw [h2, ite_f (by omega), ite_t rfl, ite_t (by omega), Nat.add_sub_cancel_left, hnat2,
            hσx (cBase + 2), ite_f (by omega), hzC (cBase + 2) (by omega) (by omega), Bool.false_xor]
          rfl
        · by_cases h3 : i = cBase + 3
          · rw [h3, ite_f (by omega), ite_f (by omega), ite_t rfl, ite_t (by omega),
              Nat.add_sub_cancel_left, hnat3,
              hσx (cBase + 3), ite_f (by omega), hzC (cBase + 3) (by omega) (by omega), Bool.false_xor]
            rfl
          · rw [ite_f h1, ite_f h2, ite_f h3, ite_f (by omega), hσx i, ite_f h0]
  -- Induction on loop steps k ≤ L - 1
  have hloop : ∀ k, k ≤ L - 1 →
      ∀ i, run (kitaevDecodeLoopG osBase cBase S L cw p k) σ0 i =
        if cBase ≤ i ∧ i < cBase + (4 + k) then
          natBit (decodeNatFrom (fun t => ests (t + (L - 1 - k))) k 4 v0) (i - cBase)
        else σ i := by
    intro k hk
    induction k with
    | zero =>
      intro i
      simp only [kitaevDecodeLoopG, run_nil, decodeNatFrom, Nat.add_zero]
      exact hσ0 i
    | succ k ih =>
      intro i
      set σk := run (kitaevDecodeLoopG osBase cBase S L cw p k) σ0
      have hσk := ih (by omega)
      set vk := decodeNatFrom (fun t => ests (t + (L - 1 - k))) k 4 v0
      have hvk_lt : vk < 2 ^ (4 + k) := decodeNatFrom_lt _ k 4 v0 hv0_lt
      have hrb_k : readBits σk osBase (2 * L * S) = os := by
        have hc : ∀ a n, (∀ j, a ≤ j → j < a + n → σk j = σ j) → readBits σk a n = readBits σ a n := by
          intro a n; induction n generalizing a with
          | zero => intro _; rfl
          | succ m ihm => intro h; simp [readBits, h a (Nat.le_refl _) (by omega),
              ihm (a + 1) (fun j h1 h2 => h j (by omega) (by omega))]
        exact hc osBase (2 * L * S) (fun j h1 h2 => by
          rw [hσk j, ite_f (by unfold Out at hOsC; omega)])
      have hstep := kitaevStepLevelG_spec osBase cBase S L cw p (k + 1) hL hcw (by omega) hk hS
        hOsP hCP hOsC σk (fun j h1 h2 => by
          rw [hσk j, ite_f (by unfold Out at hCP; omega)]; exact hzP j h1 h2)
      have hrun : run (kitaevDecodeLoopG osBase cBase S L cw p (k + 1)) σ0 i =
          run (kitaevStepLevelG osBase cBase S L cw p (k + 1)) σk i := by
        simp only [kitaevDecodeLoopG, σk, run_append]
      rw [hrun, hstep]
      simp only [hrb_k, hests]
      -- Show v_{k+1} = vk + b.toNat * 2 ^ (4 + k)
      have hvk1 : decodeNatFrom (fun t => ests (t + (L - 1 - (k + 1)))) (k + 1) 4 v0 =
          vk + (stepBitFlags (natBit vk (k + 1)) (natBit vk (k + 2)) (natBit vk (k + 3))
            (estSigns (ests (L - 1 - (k + 1)))).1 (estSigns (ests (L - 1 - (k + 1)))).2.1
            (estSigns (ests (L - 1 - (k + 1)))).2.2.1 (estSigns (ests (L - 1 - (k + 1)))).2.2.2.1
            (estSigns (ests (L - 1 - (k + 1)))).2.2.2.2).toNat * 2 ^ (4 + k) := by
        have hsp := decodeNatFrom_split (fun t => ests (t + (L - 1 - (k + 1)))) k 1 4 v0
        have hfn : (fun t => ests (t + 1 + (L - 1 - (k + 1)))) = (fun t => ests (t + (L - 1 - k))) := by
          funext t
          have ht : t + 1 + (L - 1 - (k + 1)) = t + (L - 1 - k) := by omega
          rw [ht]
        rw [hfn] at hsp
        rw [hsp]
        simp only [decodeNatFrom, Nat.zero_add, show 4 + k - 3 = k + 1 by omega,
          show 4 + k - 2 = k + 2 by omega, show 4 + k - 1 = k + 3 by omega, vk]
      have ht0 : σk (cBase + (k + 1)) = natBit vk (k + 1) := by
        rw [hσk _, ite_t (by omega), Nat.add_sub_cancel_left]
      have ht1 : σk (cBase + (k + 1) + 1) = natBit vk (k + 2) := by
        rw [hσk _, ite_t (by omega), show (cBase + (k + 1) + 1) - cBase = k + 2 by omega]
      have ht2 : σk (cBase + (k + 1) + 2) = natBit vk (k + 3) := by
        rw [hσk _, ite_t (by omega), show (cBase + (k + 1) + 2) - cBase = k + 3 by omega]
      have ht3 : σk (cBase + (k + 1) + 3) = false := by
        rw [hσk _, ite_f (by omega)]; exact hzC _ (by omega) (by omega)
      rw [hvk1, ht0, ht1, ht2, ht3, Bool.false_xor]
      by_cases heq : i = cBase + (k + 1) + 3
      · rw [heq, ite_t rfl, ite_t (by omega), natBit_add_pow vk (4 + k) hvk_lt _ _,
          ite_f (by omega), ite_t (by omega)]; rfl
      · rw [ite_f heq, hσk i]
        by_cases hlt : cBase ≤ i ∧ i < cBase + (4 + k)
        · rw [ite_t hlt, ite_t (by omega), natBit_add_pow vk (4 + k) hvk_lt _ _, ite_t (by omega)]
        · rw [ite_f hlt, ite_f (by omega)]
  have hfinal := hloop (L - 1) (Nat.le_refl _)
  simp only [Nat.sub_self, Nat.add_zero] at hfinal
  have h4L : 4 + (L - 1) = L + 3 := by omega
  rw [h4L] at hfinal
  have hrun : ∀ i, run (kitaevDecodeG osBase cBase S L cw p) σ i =
      if cBase ≤ i ∧ i < cBase + (L + 3) then natBit c (i - cBase) else σ i := by
    intro i
    have h1 : run (kitaevDecodeG osBase cBase S L cw p) σ i =
        run (kitaevDecodeLoopG osBase cBase S L cw p (L - 1)) σ0 i := by
      unfold kitaevDecodeG; simp only [σ0, run_append]
    rw [h1, hfinal i, hc_def]
    rfl
  refine ⟨?_, ?_⟩
  · have hbits : ∀ j, j < L + 3 → run (kitaevDecodeG osBase cBase S L cw p) σ (cBase + j) = natBit c j := by
      intro j hj; rw [hrun (cBase + j), ite_t (by omega), Nat.add_sub_cancel_left]
    have hclt : c < 2 ^ (L + 3) := kitaevDecodeNat_lt S L hL os
    generalize run (kitaevDecodeG osBase cBase S L cw p) σ = τ at hbits ⊢
    generalize L + 3 = m at hbits hclt ⊢
    have hval_bits : ∀ (m cv cb : Nat), (∀ j, j < m → τ (cb + j) = natBit cv j) →
        cv < 2 ^ m → val τ cb m = cv := by
      intro m
      induction m with
      | zero => intro cv _ _ hlt; simp [val]; omega
      | succ m ih =>
        intro cv cb hb hlt
        simp only [val]
        have h0 := hb 0 (Nat.succ_pos m)
        simp only [Nat.add_zero, natBit, Nat.pow_zero, Nat.div_one] at h0
        rw [h0]
        have hhi := ih (cv / 2) (cb + 1) (fun j hj => by
          have := hb (j + 1) (by omega)
          rw [show cb + (j + 1) = cb + 1 + j by omega] at this
          rw [this]
          simp only [natBit, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul])
          (by rw [Nat.pow_succ] at hlt; omega)
        rw [hhi]
        cases hodd : (cv % 2 == 1) <;> simp_all <;> omega
    exact hval_bits m c cBase hbits hclt
  · intro i hi
    rw [hrun i, ite_f hi]

/-- **PROVED.** Direct rational equivalence between the register output of `kitaevDecodeG`
    and `Kitaev.decode L (estsOf S L os)`. -/
theorem kitaevDecodeG_eq_decode (osBase cBase S L cw p : Nat) (hL : 0 < L) (hcw : 2 ≤ cw)
    (hS : 2 * S + 1 < 2 ^ cw)
    (hOsP : Out osBase (2 * L * S) p (kitaevDecodeSize cw))
    (hCP : Out cBase (L + 3) p (kitaevDecodeSize cw))
    (hOsC : Out osBase (2 * L * S) cBase (L + 3))
    (σ : Asg)
    (hzP : ∀ i, p ≤ i → i < p + kitaevDecodeSize cw → σ i = false)
    (hzC : ∀ i, cBase ≤ i → i < cBase + (L + 3) → σ i = false) :
    ((val (run (kitaevDecodeG osBase cBase S L cw p) σ) cBase (L + 3) : Nat) : Rat) /
      (2 : Rat) ^ (L + 3) =
      decode L (estsOf S L (readBits σ osBase (2 * L * S))) := by
  rw [(kitaevDecodeG_spec osBase cBase S L cw p hL hcw hS hOsP hCP hOsC σ hzP hzC).1]
  exact kitaevDecodeNat_eq_decode S L hL (readBits σ osBase (2 * L * S))


/-! ## Part 4: Reversible Tight-Width Selector (`selectTightWidthG`) -/

/-- Tight bit-width predicate matching `Stage4WidthSweep.tight_params`:
    `2 ^ (w' - 1) < N ∧ N ≤ 2 ^ w'`. -/
def isTightWidth (N w' : Nat) : Prop :=
  2 ^ (w' - 1) < N ∧ N ≤ 2 ^ w'

instance (N w' : Nat) : Decidable (isTightWidth N w') := by
  unfold isTightWidth; infer_instance

/-- Uniqueness of the tight bit-width `w'` for any `N`. -/
theorem isTightWidth_unique {N w1 w2 : Nat}
    (h1 : isTightWidth N w1) (h2 : isTightWidth N w2) : w1 = w2 := by
  rcases h1 with ⟨hl1, hu1⟩
  rcases h2 with ⟨hl2, hu2⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : w1 ≤ w2 - 1 := by omega
    have hpow : 2 ^ w1 ≤ 2 ^ (w2 - 1) := Nat.pow_le_pow_right (by omega) hle
    omega
  · have hle : w2 ≤ w1 - 1 := by omega
    have hpow : 2 ^ w2 ≤ 2 ^ (w1 - 1) := Nat.pow_le_pow_right (by omega) hle
    omega

/-- Existence, membership in `candWidths n`, and exact `tight_params` tie-in. -/
theorem isTightWidth_exists_unique_mem_candWidths {N m k n : Nat}
    (hNeq : N = m * k) (hm : 3 ≤ m) (hk : 3 ≤ k) (hcop : Nat.Coprime m k)
    (hNn : N < 2 ^ (n / 2)) :
    ∃ w, w ∈ WidthSweep.candWidths n ∧ isTightWidth N w ∧
      (∀ w', isTightWidth N w' → w' = w) ∧
      (N < 2 ^ w ∧ Nat.log2 N + 1 = w ∧ numLevels N = WidthSweep.sweepL w ∧
        10 * (Nat.log2 N + 1) = WidthSweep.sweepK w) := by
  have hN9 : 9 ≤ N := by subst hNeq; exact Nat.mul_le_mul hm hk
  let w := Nat.log2 N + 1
  have hN0 : N ≠ 0 := by omega
  have hlt : N < 2 ^ w := Nat.lt_log2_self
  have hge : 2 ^ (w - 1) ≤ N := by
    have : w - 1 = Nat.log2 N := by omega
    rw [this]; exact Nat.log2_self_le hN0
  have hne : N ≠ 2 ^ (w - 1) := WidthSweep.ne_two_pow_of_coprime_factors hNeq hm hk hcop
  have htight : isTightWidth N w := ⟨by omega, by omega⟩
  have hmem : w ∈ WidthSweep.candWidths n :=
    WidthSweep.tight_width_mem_candWidths hNeq hm hk htight.2 htight.1 hNn
  have htp := WidthSweep.tight_params hNeq hm hk hcop htight.2 htight.1
  exact ⟨w, hmem, htight, fun w' hw' => isTightWidth_unique hw' htight, htp⟩

/-- Workspace size for `tightWidthFlagG` and `selectTightWidthG` on an `m`-bit modulus:
    2 flags (`fLo`, `fHi`), `m`-bit constant register, and `geqSize m = 3 * m + 1` comparator work. -/
def tightWidthSize (m : Nat) : Nat := 4 * m + 3

/-- Forward half of `tightWidthFlagG`: computes `fLo = [2^(w'-1)+1 ≤ N]` at `p + 0` and
    `fHi = [N ≤ 2^w']` at `p + 1`, leaving `p + 2 .. p + 4*m + 2` restored to `false`. -/
def tightWidthFlagFwdG (Nb w' m p : Nat) : List AG :=
  loadConstG (2 ^ (w' - 1) + 1) (p + 2) m ++
  geqFlagG Nb (p + 2) (p + 0) m (p + m + 2) ++
  (loadConstG (2 ^ (w' - 1) + 1) (p + 2) m).reverse ++
  loadConstG (2 ^ w') (p + 2) m ++
  geqFlagG (p + 2) Nb (p + 1) m (p + m + 2) ++
  (loadConstG (2 ^ w') (p + 2) m).reverse

/-- Clean-ancilla reversible flag circuit flipping `out` iff `isTightWidth (val σ Nb m) w'`. -/
def tightWidthFlagG (Nb out w' m p : Nat) : List AG :=
  tightWidthFlagFwdG Nb w' m p ++ [.ccx (p + 0) (p + 1) out] ++ (tightWidthFlagFwdG Nb w' m p).reverse

/-- Loop computing tight-width flags for candidate widths `2, 3, ..., k + 1` into
    `outBase, outBase + 1, ..., outBase + k - 1`. -/
def selectTightWidthLoopG (Nb outBase m p : Nat) : Nat → List AG
  | 0 => []
  | k + 1 => selectTightWidthLoopG Nb outBase m p k ++ tightWidthFlagG Nb (outBase + k) (k + 2) m p

/-- **Reversible tight-width selector (`selectTightWidthG`).**
    For `candWidths n = [2, ..., n]` (length `n - 1`), flips wire `outBase + (w' - 2)` iff
    `isTightWidth (val σ Nb m) w'`, preserving `Nb` and restoring all `tightWidthSize m = 4 * m + 3`
    scratch wires at `p` to `false`. -/
def selectTightWidthG (Nb outBase n m p : Nat) : List AG :=
  selectTightWidthLoopG Nb outBase m p (n - 1)

theorem length_tightWidthFlagFwdG_le (Nb w' m p : Nat) :
    (tightWidthFlagFwdG Nb w' m p).length ≤ 60 * m + 6 := by
  unfold tightWidthFlagFwdG
  simp only [List.length_append, List.length_reverse]
  have h1 := length_loadConstG_le (2 ^ (w' - 1) + 1) (p + 2) m
  have h2 := length_geqFlagG_le Nb (p + 2) (p + 0) m (p + m + 2)
  have h3 := length_loadConstG_le (2 ^ w') (p + 2) m
  have h4 := length_geqFlagG_le (p + 2) Nb (p + 1) m (p + m + 2)
  omega

theorem length_tightWidthFlagG_le (Nb out w' m p : Nat) :
    (tightWidthFlagG Nb out w' m p).length ≤ 120 * m + 13 := by
  unfold tightWidthFlagG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  have hf := length_tightWidthFlagFwdG_le Nb w' m p
  omega

/-- **PROVED.** Explicit polynomial gate-count bound for `selectTightWidthG`. -/
theorem length_selectTightWidthG_poly (Nb outBase n m p : Nat) :
    (selectTightWidthG Nb outBase n m p).length ≤ (n - 1) * (120 * m + 13) := by
  have hloop : ∀ k, (selectTightWidthLoopG Nb outBase m p k).length ≤ k * (120 * m + 13) := by
    intro k
    induction k with
    | zero => simp [selectTightWidthLoopG]
    | succ k ih =>
      unfold selectTightWidthLoopG
      simp only [List.length_append]
      have hf := length_tightWidthFlagG_le Nb (outBase + k) (k + 2) m p
      rw [Nat.succ_mul k]
      omega
  exact hloop (n - 1)

private theorem tightWidthFlagFwdG_touch (Nb w' m p : Nat) :
    Touch (fun i => (Nb ≤ i ∧ i < Nb + m) ∨ (p ≤ i ∧ i < p + tightWidthSize m))
      (tightWidthFlagFwdG Nb w' m p) := by
  let P : Nat → Prop := fun i => (Nb ≤ i ∧ i < Nb + m) ∨ (p ≤ i ∧ i < p + tightWidthSize m)
  have hlo : Touch P (loadConstG (2 ^ (w' - 1) + 1) (p + 2) m) :=
    touch_mono (fun i hi => Or.inr (by unfold tightWidthSize; omega)) (loadConstG_touch _ _ _)
  have hhi : Touch P (loadConstG (2 ^ w') (p + 2) m) :=
    touch_mono (fun i hi => Or.inr (by unfold tightWidthSize; omega)) (loadConstG_touch _ _ _)
  have hg1 : Touch P (geqFlagG Nb (p + 2) (p + 0) m (p + m + 2)) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h | h
      · exact Or.inr (by unfold tightWidthSize; unfold geqSize at h; omega)
      · exact Or.inr (by unfold tightWidthSize; omega)
      · exact Or.inl h
      · exact Or.inr (by unfold tightWidthSize; omega))
      (geqFlagG_touch _ _ _ _ _)
  have hg2 : Touch P (geqFlagG (p + 2) Nb (p + 1) m (p + m + 2)) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h | h
      · exact Or.inr (by unfold tightWidthSize; unfold geqSize at h; omega)
      · exact Or.inr (by unfold tightWidthSize; omega)
      · exact Or.inr (by unfold tightWidthSize; omega)
      · exact Or.inl h)
      (geqFlagG_touch _ _ _ _ _)
  unfold tightWidthFlagFwdG
  exact touch_append (touch_append (touch_append (touch_append (touch_append hlo hg1)
    (touch_reverse hlo)) hhi) hg2) (touch_reverse hhi)

private theorem tightWidthFlagFwdG_valid (Nb w' m p : Nat)
    (hNP : Out Nb m p (tightWidthSize m)) :
    Valid (tightWidthFlagFwdG Nb w' m p) := by
  unfold Out tightWidthSize at hNP
  have hlo : Valid (loadConstG (2 ^ (w' - 1) + 1) (p + 2) m) := loadConstG_valid _ _ _
  have hhi : Valid (loadConstG (2 ^ w') (p + 2) m) := loadConstG_valid _ _ _
  have hg1 : Valid (geqFlagG Nb (p + 2) (p + 0) m (p + m + 2)) :=
    geqFlagG_valid Nb (p + 2) (p + 0) m (p + m + 2)
      (by unfold Out geqSize; omega) (by unfold Out geqSize; omega) (by unfold geqSize; omega)
  have hg2 : Valid (geqFlagG (p + 2) Nb (p + 1) m (p + m + 2)) :=
    geqFlagG_valid (p + 2) Nb (p + 1) m (p + m + 2)
      (by unfold Out geqSize; omega) (by unfold Out geqSize; omega) (by unfold geqSize; omega)
  unfold tightWidthFlagFwdG
  exact valid_append (valid_append (valid_append (valid_append (valid_append hlo hg1)
    (valid_reverse hlo)) hhi) hg2) (valid_reverse hhi)

private theorem tightWidthFlagFwdG_spec (Nb w' m p : Nat) (hw' : 2 ≤ w') (hwm : w' < m)
    (hNP : Out Nb m p (tightWidthSize m))
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + tightWidthSize m → σ i = false) :
    let σ' := run (tightWidthFlagFwdG Nb w' m p) σ
    σ' (p + 0) = decide (2 ^ (w' - 1) < val σ Nb m) ∧
    σ' (p + 1) = decide (val σ Nb m ≤ 2 ^ w') ∧
    (∀ i, p + 2 ≤ i → i < p + tightWidthSize m → σ' i = false) ∧
    (∀ i, ¬ (p ≤ i ∧ i < p + tightWidthSize m) → σ' i = σ i) := by
  unfold Out tightWidthSize at hNP
  have hlo_lt : 2 ^ (w' - 1) + 1 < 2 ^ m := by
    have h1 : 2 ^ (w' - 1) < 2 ^ w' := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : 2 ^ w' < 2 ^ m := Nat.pow_lt_pow_right (by omega) hwm
    omega
  have hhi_lt : 2 ^ w' < 2 ^ m := Nat.pow_lt_pow_right (by omega) hwm
  have hval_eq : ∀ (τ1 τ2 : Asg), (∀ i, Nb ≤ i → i < Nb + m → τ1 i = τ2 i) →
      val τ1 Nb m = val τ2 Nb m := by
    intro τ1 τ2 h
    have aux : ∀ b k, (∀ i, b ≤ i → i < b + k → τ1 i = τ2 i) → val τ1 b k = val τ2 b k := by
      intro b k; induction k generalizing b with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk; simp only [val]
        rw [hk b (Nat.le_refl _) (by omega), ih (b + 1) (fun i h1 h2 => hk i (by omega) (by omega))]
    exact aux Nb m h
  -- Step 1: load 2^(w'-1)+1
  set σ1 := run (loadConstG (2 ^ (w' - 1) + 1) (p + 2) m) σ
  have hσ1 : ∀ i, σ1 i = if p + 2 ≤ i ∧ i < p + 2 + m then natBit (2 ^ (w' - 1) + 1) (i - (p + 2)) else σ i := by
    intro i; dsimp only [σ1]; rw [loadConstG_spec]
    by_cases h : p + 2 ≤ i ∧ i < p + 2 + m
    · rw [ite_t h, ite_t h, hz i (by omega) (by unfold tightWidthSize; omega), Bool.false_xor]
    · rw [ite_f h, ite_f h]
  have hσ1_cst : val σ1 (p + 2) m = 2 ^ (w' - 1) + 1 :=
    loadConstG_val (2 ^ (w' - 1) + 1) (p + 2) m hlo_lt σ
      (fun i h1 h2 => hz i (by omega) (by unfold tightWidthSize; omega))
  have hσ1_N : val σ1 Nb m = val σ Nb m :=
    hval_eq σ1 σ (fun i h1 h2 => by rw [hσ1 i, ite_f (by omega)])
  -- Step 2: geqFlagG Nb (p+2) (p+0)
  set σ2 := run (geqFlagG Nb (p + 2) (p + 0) m (p + m + 2)) σ1
  have hσ2 : σ2 = fun i => if i = p + 0 then σ1 (p + 0) ^^ decide (val σ1 (p + 2) m ≤ val σ1 Nb m) else σ1 i :=
    geqFlagG_spec Nb (p + 2) (p + 0) m (p + m + 2)
      (by unfold Out geqSize; omega) (by unfold Out geqSize; omega) (by unfold geqSize; omega)
      (by omega) (by omega)
      σ1 (fun i h1 h2 => by
        rw [hσ1 i, ite_f (by omega)]; exact hz i (by omega) (by unfold tightWidthSize; unfold geqSize at h2; omega))
  -- Step 3: uncompute load 2^(w'-1)+1
  set σ3 := run (loadConstG (2 ^ (w' - 1) + 1) (p + 2) m).reverse σ2
  have hσ3 : ∀ i, σ3 i = if i = p + 0 then decide (2 ^ (w' - 1) < val σ Nb m) else σ i := by
    intro i
    have hload_self : ∀ τ, run (loadConstG (2 ^ (w' - 1) + 1) (p + 2) m).reverse τ =
        fun j => if p + 2 ≤ j ∧ j < p + 2 + m then τ j ^^ natBit (2 ^ (w' - 1) + 1) (j - (p + 2)) else τ j := by
      intro τ
      have hrv := run_reverse (loadConstG_valid (2 ^ (w' - 1) + 1) (p + 2) m)
        (fun j => if p + 2 ≤ j ∧ j < p + 2 + m then τ j ^^ natBit (2 ^ (w' - 1) + 1) (j - (p + 2)) else τ j)
      have hfwd : run (loadConstG (2 ^ (w' - 1) + 1) (p + 2) m)
          (fun j => if p + 2 ≤ j ∧ j < p + 2 + m then τ j ^^ natBit (2 ^ (w' - 1) + 1) (j - (p + 2)) else τ j) = τ := by
        funext j; rw [loadConstG_spec]
        by_cases hj : p + 2 ≤ j ∧ j < p + 2 + m
        · rw [ite_t hj, ite_t hj]; cases τ j <;> cases natBit (2 ^ (w' - 1) + 1) (j - (p + 2)) <;> rfl
        · rw [ite_f hj, ite_f hj]
      rw [hfwd] at hrv; exact hrv
    dsimp only [σ3]; rw [hload_self σ2, hσ2]; dsimp only
    by_cases h0 : i = p + 0
    · rw [h0, ite_f (by omega), ite_t rfl, ite_t rfl, hσ1 (p + 0), ite_f (by omega),
        hz (p + 0) (by omega) (by unfold tightWidthSize; omega), Bool.false_xor, hσ1_cst, hσ1_N]
      have hdec : (2 ^ (w' - 1) + 1 ≤ val σ Nb m) ↔ (2 ^ (w' - 1) < val σ Nb m) := by omega
      simp only [decide_eq_decide]; exact hdec
    · rw [ite_f h0, ite_f h0]
      by_cases hm_i : p + 2 ≤ i ∧ i < p + 2 + m
      · rw [ite_t hm_i, hσ1 i, ite_t hm_i]
        have hz_i := hz i (by omega) (by unfold tightWidthSize; omega)
        rw [hz_i]; cases natBit (2 ^ (w' - 1) + 1) (i - (p + 2)) <;> rfl
      · rw [ite_f hm_i, hσ1 i, ite_f hm_i]
  -- Step 4: load 2^w'
  set σ4 := run (loadConstG (2 ^ w') (p + 2) m) σ3
  have hσ4 : ∀ i, σ4 i = if p + 2 ≤ i ∧ i < p + 2 + m then natBit (2 ^ w') (i - (p + 2)) else σ3 i := by
    intro i; dsimp only [σ4]; rw [loadConstG_spec]
    by_cases h : p + 2 ≤ i ∧ i < p + 2 + m
    · rw [ite_t h, ite_t h, hσ3 i, ite_f (by omega),
        hz i (by omega) (by unfold tightWidthSize; omega), Bool.false_xor]
    · rw [ite_f h, ite_f h]
  have hσ4_cst : val σ4 (p + 2) m = 2 ^ w' :=
    loadConstG_val (2 ^ w') (p + 2) m hhi_lt σ3 (fun i h1 h2 => by
      rw [hσ3 i, ite_f (by omega)]; exact hz i (by omega) (by unfold tightWidthSize; omega))
  have hσ4_N : val σ4 Nb m = val σ Nb m :=
    hval_eq σ4 σ (fun i h1 h2 => by rw [hσ4 i, ite_f (by omega), hσ3 i, ite_f (by omega)])
  -- Step 5: geqFlagG (p+2) Nb (p+1)
  set σ5 := run (geqFlagG (p + 2) Nb (p + 1) m (p + m + 2)) σ4
  have hσ5 : σ5 = fun i => if i = p + 1 then σ4 (p + 1) ^^ decide (val σ4 Nb m ≤ val σ4 (p + 2) m) else σ4 i :=
    geqFlagG_spec (p + 2) Nb (p + 1) m (p + m + 2)
      (by unfold Out geqSize; omega) (by unfold Out geqSize; omega) (by unfold geqSize; omega)
      (by omega) (by omega)
      σ4 (fun i h1 h2 => by
        rw [hσ4 i, ite_f (by omega), hσ3 i, ite_f (by omega)]
        exact hz i (by omega) (by unfold tightWidthSize; unfold geqSize at h2; omega))
  -- Step 6: uncompute load 2^w'
  set σ6 := run (loadConstG (2 ^ w') (p + 2) m).reverse σ5
  have hσ6 : ∀ i, σ6 i =
      if i = p + 0 then decide (2 ^ (w' - 1) < val σ Nb m)
      else if i = p + 1 then decide (val σ Nb m ≤ 2 ^ w')
      else σ i := by
    intro i
    have hload_self : ∀ τ, run (loadConstG (2 ^ w') (p + 2) m).reverse τ =
        fun j => if p + 2 ≤ j ∧ j < p + 2 + m then τ j ^^ natBit (2 ^ w') (j - (p + 2)) else τ j := by
      intro τ
      have hrv := run_reverse (loadConstG_valid (2 ^ w') (p + 2) m)
        (fun j => if p + 2 ≤ j ∧ j < p + 2 + m then τ j ^^ natBit (2 ^ w') (j - (p + 2)) else τ j)
      have hfwd : run (loadConstG (2 ^ w') (p + 2) m)
          (fun j => if p + 2 ≤ j ∧ j < p + 2 + m then τ j ^^ natBit (2 ^ w') (j - (p + 2)) else τ j) = τ := by
        funext j; rw [loadConstG_spec]
        by_cases hj : p + 2 ≤ j ∧ j < p + 2 + m
        · rw [ite_t hj, ite_t hj]; cases τ j <;> cases natBit (2 ^ w') (j - (p + 2)) <;> rfl
        · rw [ite_f hj, ite_f hj]
      rw [hfwd] at hrv; exact hrv
    dsimp only [σ6]; rw [hload_self σ5, hσ5]; dsimp only
    by_cases h0 : i = p + 0
    · rw [h0, ite_f (by omega), ite_f (by omega), ite_t rfl, hσ4 (p + 0), ite_f (by omega), hσ3 (p + 0), ite_t rfl]
    · by_cases h1 : i = p + 1
      · rw [h1, ite_f (by omega), ite_t rfl, ite_f (by omega), ite_t rfl, hσ4 (p + 1), ite_f (by omega),
          hσ3 (p + 1), ite_f (by omega), hz (p + 1) (by omega) (by unfold tightWidthSize; omega),
          Bool.false_xor, hσ4_cst, hσ4_N]
      · rw [ite_f h0, ite_f h1, ite_f h1]
        by_cases hm_i : p + 2 ≤ i ∧ i < p + 2 + m
        · rw [ite_t hm_i, hσ4 i, ite_t hm_i]
          have hz_i := hz i (by omega) (by unfold tightWidthSize; omega)
          rw [hz_i]; cases natBit (2 ^ w') (i - (p + 2)) <;> rfl
        · rw [ite_f hm_i, hσ4 i, ite_f hm_i, hσ3 i, ite_f h0]
  have hrun : run (tightWidthFlagFwdG Nb w' m p) σ = σ6 := by
    unfold tightWidthFlagFwdG; simp only [σ6, σ5, σ4, σ3, σ2, σ1, run_append]
  rw [hrun]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hσ6 (p + 0), ite_t rfl]
  · rw [hσ6 (p + 1), ite_f (by omega), ite_t rfl]
  · intro i h1 h2
    rw [hσ6 i, ite_f (by omega), ite_f (by omega)]
    exact hz i (by omega) h2
  · intro i hi
    rw [hσ6 i, ite_f (by unfold tightWidthSize at hi; omega), ite_f (by unfold tightWidthSize at hi; omega)]

theorem tightWidthFlagG_touch (Nb out w' m p : Nat) :
    Touch (fun i => (Nb ≤ i ∧ i < Nb + m) ∨ i = out ∨ (p ≤ i ∧ i < p + tightWidthSize m))
      (tightWidthFlagG Nb out w' m p) := by
  let P : Nat → Prop := fun i => (Nb ≤ i ∧ i < Nb + m) ∨ i = out ∨ (p ≤ i ∧ i < p + tightWidthSize m)
  have hf : Touch P (tightWidthFlagFwdG Nb w' m p) :=
    touch_mono (fun i hi => by
      rcases hi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)) (tightWidthFlagFwdG_touch Nb w' m p)
  have hc : Touch P [.ccx (p + 0) (p + 1) out] := by
    intro g hg; simp at hg; subst hg
    exact ⟨Or.inr (Or.inr (by unfold tightWidthSize; omega)),
      Or.inr (Or.inr (by unfold tightWidthSize; omega)), Or.inr (Or.inl rfl)⟩
  unfold tightWidthFlagG
  exact touch_append (touch_append hf hc) (touch_reverse hf)

theorem tightWidthFlagG_valid (Nb out w' m p : Nat)
    (hNP : Out Nb m p (tightWidthSize m)) (hOP : out < p ∨ p + tightWidthSize m ≤ out) :
    Valid (tightWidthFlagG Nb out w' m p) := by
  have hf := tightWidthFlagFwdG_valid Nb w' m p hNP
  have hc : Valid [.ccx (p + 0) (p + 1) out] := by
    intro g hg; simp at hg; subst hg
    unfold tightWidthSize at hOP; simp only [AG.ok]; omega
  unfold tightWidthFlagG
  exact valid_append (valid_append hf hc) (valid_reverse hf)

theorem tightWidthFlagG_spec (Nb out w' m p : Nat) (hw' : 2 ≤ w') (hwm : w' < m)
    (hNP : Out Nb m p (tightWidthSize m))
    (hNO : out < Nb ∨ Nb + m ≤ out)
    (hOP : out < p ∨ p + tightWidthSize m ≤ out)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + tightWidthSize m → σ i = false) :
    run (tightWidthFlagG Nb out w' m p) σ = fun i =>
      if i = out then σ out ^^ decide (isTightWidth (val σ Nb m) w') else σ i := by
  set fwd := tightWidthFlagFwdG Nb w' m p
  have hfv : Valid fwd := tightWidthFlagFwdG_valid Nb w' m p hNP
  have hft : Touch (fun i => i ≠ out) fwd :=
    touch_mono (fun i hi => by rcases hi with h | h <;> omega) (tightWidthFlagFwdG_touch Nb w' m p)
  have hfs := tightWidthFlagFwdG_spec Nb w' m p hw' hwm hNP σ hz
  set σ1 := run fwd σ
  set σ2 := run [.ccx (p + 0) (p + 1) out] σ1
  have hσ2 : σ2 = fun i => if i = out then σ1 out ^^ (σ1 (p + 0) && σ1 (p + 1)) else σ1 i := by
    funext j; by_cases hj : j = out <;> simp [σ2, run_cons, run_nil, AG.step, hj]
  have hflag : (σ1 (p + 0) && σ1 (p + 1)) = decide (isTightWidth (val σ Nb m) w') := by
    dsimp only [σ1, fwd]; rw [hfs.1, hfs.2.1]; unfold isTightWidth; simp [Bool.and_eq_true]
  have hout1 : σ1 out = σ out := hfs.2.2.2 out (by omega)
  have hrun : run (tightWidthFlagG Nb out w' m p) σ = run fwd.reverse σ2 := by
    unfold tightWidthFlagG; simp only [σ2, σ1, fwd, run_append]
  rw [hrun]
  funext i
  by_cases hi : i = out
  · rw [hi, run_frame (writes_of_touch (touch_reverse hft)) σ2 (by simp), ite_t rfl, hσ2]; dsimp only; rw [ite_t rfl, hout1, hflag]
  · rw [ite_f hi]
    have hloc := run_local (touch_reverse hft) (σ := σ2) (τ := σ1)
      (fun r hr => by rw [hσ2]; dsimp only; rw [ite_f hr]) i hi
    rw [hloc]
    exact congrFun (run_reverse hfv σ) i

theorem selectTightWidthG_touch (Nb outBase n m p : Nat) :
    Touch (fun i => (Nb ≤ i ∧ i < Nb + m) ∨ (outBase ≤ i ∧ i < outBase + (n - 1)) ∨
      (p ≤ i ∧ i < p + tightWidthSize m))
      (selectTightWidthG Nb outBase n m p) := by
  let P : Nat → Prop := fun i => (Nb ≤ i ∧ i < Nb + m) ∨
    (outBase ≤ i ∧ i < outBase + (n - 1)) ∨ (p ≤ i ∧ i < p + tightWidthSize m)
  have hloop : ∀ k, k ≤ n - 1 → Touch P (selectTightWidthLoopG Nb outBase m p k) := by
    intro k hk
    induction k with
    | zero => intro g hg; simp [selectTightWidthLoopG] at hg
    | succ k ih =>
      unfold selectTightWidthLoopG
      exact touch_append (ih (by omega))
        (touch_mono (fun i hi => by
          rcases hi with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr h))
          (tightWidthFlagG_touch Nb (outBase + k) (k + 2) m p))
  exact hloop (n - 1) (Nat.le_refl _)

theorem selectTightWidthG_valid (Nb outBase n m p : Nat)
    (hNP : Out Nb m p (tightWidthSize m)) (hOP : Out outBase (n - 1) p (tightWidthSize m)) :
    Valid (selectTightWidthG Nb outBase n m p) := by
  unfold Out at hOP
  have hloop : ∀ k, k ≤ n - 1 → Valid (selectTightWidthLoopG Nb outBase m p k) := by
    intro k hk
    induction k with
    | zero => intro g hg; simp [selectTightWidthLoopG] at hg
    | succ k ih =>
      unfold selectTightWidthLoopG
      exact valid_append (ih (by omega))
        (tightWidthFlagG_valid Nb (outBase + k) (k + 2) m p hNP (by omega))
  exact hloop (n - 1) (Nat.le_refl _)

/-- **PROVED (Exact specification of `selectTightWidthG`).**
    Given an `m`-bit modulus at `Nb` with `n < m` (so `2 ^ w' < 2 ^ m` for all `w' ∈ [2, n]`),
    `selectTightWidthG Nb outBase n m p` XORs `decide (isTightWidth (val σ Nb m) (k + 2))`
    into wire `outBase + k` for every `0 ≤ k < n - 1` (corresponding to `w' = k + 2 ∈ candWidths n`),
    preserves `Nb` and all external wires, and restores all `4 * m + 3` scratch wires at `p` to `false`. -/
theorem selectTightWidthG_spec (Nb outBase n m p : Nat) (hnm : n < m)
    (hNP : Out Nb m p (tightWidthSize m))
    (hNO : Out Nb m outBase (n - 1))
    (hOP : Out outBase (n - 1) p (tightWidthSize m))
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + tightWidthSize m → σ i = false) :
    run (selectTightWidthG Nb outBase n m p) σ = fun i =>
      if outBase ≤ i ∧ i < outBase + (n - 1) then
        σ i ^^ decide (isTightWidth (val σ Nb m) (i - outBase + 2))
      else σ i := by
  unfold Out at hNO hOP
  have hval_eq : ∀ (τ1 τ2 : Asg), (∀ i, Nb ≤ i → i < Nb + m → τ1 i = τ2 i) →
      val τ1 Nb m = val τ2 Nb m := by
    intro τ1 τ2 h
    have aux : ∀ b k, (∀ i, b ≤ i → i < b + k → τ1 i = τ2 i) → val τ1 b k = val τ2 b k := by
      intro b k; induction k generalizing b with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk; simp only [val]
        rw [hk b (Nat.le_refl _) (by omega), ih (b + 1) (fun i h1 h2 => hk i (by omega) (by omega))]
    exact aux Nb m h
  have hloop : ∀ k, k ≤ n - 1 →
      run (selectTightWidthLoopG Nb outBase m p k) σ = fun i =>
        if outBase ≤ i ∧ i < outBase + k then
          σ i ^^ decide (isTightWidth (val σ Nb m) (i - outBase + 2))
        else σ i := by
    intro k hk
    induction k with
    | zero =>
      unfold selectTightWidthLoopG; funext i; simp only [run_nil, Nat.add_zero]
      rw [ite_f (by omega)]
    | succ k ih =>
      unfold selectTightWidthLoopG
      rw [run_append, ih (by omega)]
      set σk : Asg := fun i =>
        if outBase ≤ i ∧ i < outBase + k then
          σ i ^^ decide (isTightWidth (val σ Nb m) (i - outBase + 2))
        else σ i
      have hzk : ∀ i, p ≤ i → i < p + tightWidthSize m → σk i = false := fun i h1 h2 => by
        dsimp only [σk]; rw [ite_f (by omega)]; exact hz i h1 h2
      have hNk : val σk Nb m = val σ Nb m :=
        hval_eq σk σ (fun i h1 h2 => by dsimp only [σk]; rw [ite_f (by omega)])
      rw [tightWidthFlagG_spec Nb (outBase + k) (k + 2) m p (by omega) (by omega)
        hNP (by omega) (by omega) σk hzk, hNk]
      funext i
      by_cases heq : i = outBase + k
      · subst heq
        rw [ite_t rfl, ite_t (by omega)]
        dsimp only [σk]
        rw [ite_f (by omega), Nat.add_sub_cancel_left]
      · rw [ite_f heq]
        dsimp only [σk]
        by_cases hlt : outBase ≤ i ∧ i < outBase + k
        · rw [ite_t hlt, ite_t (by omega)]
        · rw [ite_f hlt, ite_f (by omega)]
  exact hloop (n - 1) (Nat.le_refl _)


/-! ## Part 5: Exact Bridge from `FactorSuccess` to `Stage4PostProcUnifiedAG` -/

private def euRec : List Nat → Nat → Nat → Nat × Nat
  | [], u0, u1 => (u0, u1)
  | q :: qs, u0, u1 => euRec qs u1 (u0 + u1 * q)

private theorem euRec_eq_evalMat : ∀ (qs : List Nat) (u0 u1 : Nat),
    euRec qs u0 u1 =
      (u0 * (evalMat qs).k' + u1 * (evalMat qs).h',
       u0 * (evalMat qs).k + u1 * (evalMat qs).h)
  | [], u0, u1 => by simp [euRec, evalMat]
  | q :: qs, u0, u1 => by
    simp only [euRec, evalMat]
    rw [euRec_eq_evalMat qs u1 (u0 + u1 * q)]
    congr 1
    · rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      omega
    · rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      omega

private theorem euRec_zero_one (qs : List Nat) :
    (euRec qs 0 1).1 = (evalMat (0 :: qs)).k' ∧
    (euRec qs 0 1).2 = (evalMat (0 :: qs)).k := by
  rw [euRec_eq_evalMat]
  simp [evalMat]

private theorem euRec_ge_of_cfTerms : ∀ (qs suf : List Nat) (r0 r1 u0 u1 : Nat),
    cfTerms r0 r1 = qs ++ suf → r1 ≤ r0 → u0 ≤ u1 →
    u1 ≤ (euRec qs u0 u1).2
  | [], _, _, _, _, _, _, _, _ => Nat.le_refl _
  | q :: qs, suf, r0, r1, u0, u1, hcf, hle, hu => by
    have hr1 : 0 < r1 := by
      cases r1 with
      | zero => simp [cfTerms] at hcf
      | succ _ => exact Nat.succ_pos _
    rw [cfTerms_pos hr1] at hcf
    injection hcf with hq htail
    have hq1 : 1 ≤ q := by rw [← hq]; exact Nat.div_pos hle hr1
    have hrem_le : r0 % r1 ≤ r1 := Nat.le_of_lt (Nat.mod_lt r0 hr1)
    have hstep_le : u1 ≤ u0 + u1 * q := by
      have : u1 * 1 ≤ u1 * q := Nat.mul_le_mul_left u1 hq1
      omega
    have hih := euRec_ge_of_cfTerms qs suf r1 (r0 % r1) u1 (u0 + u1 * q) htail hrem_le hstep_le
    exact Nat.le_trans hstep_le hih

private theorem euIter_succ_right (Q : Nat) : ∀ (t : Nat) (s : ES),
    euIter Q (t + 1) s = euStep Q (euIter Q t s)
  | 0, _ => rfl
  | t + 1, s => euIter_succ_right Q t (euStep Q s)

private theorem euIter_add (Q : Nat) : ∀ (a b : Nat) (s : ES),
    euIter Q (a + b) s = euIter Q b (euIter Q a s)
  | 0, b, s => by simp [euIter]
  | a + 1, b, s => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact euIter_add Q a b (euStep Q s)

private theorem euIter_fix_r1 (Q : Nat) : ∀ (t : Nat) (s : ES), s.r1 = 0 →
    euIter Q t s = s
  | 0, _, _ => rfl
  | t + 1, s, h => by
    show euIter Q t (euStep Q s) = s
    have hs : euStep Q s = s := by unfold euStep; simp [h]
    rw [hs]
    exact euIter_fix_r1 Q t s h

private theorem euIter_of_cfTerms_prefix (Q : Nat) :
    ∀ (qs suf : List Nat) (r0 r1 u0 u1 : Nat) (par : Bool),
      cfTerms r0 r1 = qs ++ suf → r1 ≤ r0 → u0 ≤ u1 → (euRec qs u0 u1).2 < Q →
      (euIter Q qs.length ⟨r0, r1, u0, u1, par⟩).u0 = (euRec qs u0 u1).1 ∧
      (euIter Q qs.length ⟨r0, r1, u0, u1, par⟩).u1 = (euRec qs u0 u1).2 ∧
      (suf ≠ [] → (euIter Q qs.length ⟨r0, r1, u0, u1, par⟩).r1 ≠ 0)
  | [], suf, r0, r1, u0, u1, par, hcf, _, _, _ => by
    refine ⟨rfl, rfl, fun hsuf hr1 => ?_⟩
    subst hr1; simp [cfTerms] at hcf; exact hsuf hcf
  | q :: qs, suf, r0, r1, u0, u1, par, hcf, hle, hu, hltQ => by
    have hr1 : 0 < r1 := by
      cases r1 with
      | zero => simp [cfTerms] at hcf
      | succ _ => exact Nat.succ_pos _
    rw [cfTerms_pos hr1] at hcf
    injection hcf with hq htail
    have hq1 : 1 ≤ q := by rw [← hq]; exact Nat.div_pos hle hr1
    have hrem_le : r0 % r1 ≤ r1 := Nat.le_of_lt (Nat.mod_lt r0 hr1)
    have hstep_le : u1 ≤ u0 + u1 * q := by
      have : u1 * 1 ≤ u1 * q := Nat.mul_le_mul_left u1 hq1
      omega
    have hnext_lt : u0 + u1 * q < Q := by
      have hge := euRec_ge_of_cfTerms qs suf r1 (r0 % r1) u1 (u0 + u1 * q) htail hrem_le hstep_le
      exact Nat.lt_of_le_of_lt hge hltQ
    have hstep : euStep Q ⟨r0, r1, u0, u1, par⟩ = ⟨r1, r0 % r1, u1, u0 + u1 * q, !par⟩ := by
      unfold euStep
      have hne : r1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, hq, Nat.mod_eq_of_lt hnext_lt]
    simp only [List.length_cons, euIter, hstep, euRec]
    exact euIter_of_cfTerms_prefix Q qs suf r1 (r0 % r1) u1 (u0 + u1 * q) (!par)
      htail hrem_le hstep_le hltQ

/-- **PROVED.** Every convergent `s / r` of `c / Q` with `Nat.gcd c Q = 1`, `0 < c < Q`,
    `2 ≤ r < Q`, and `Q < 2 ^ b` appears as `(euIter Q t (euStart Q c)).u0 = r` for some
    step `t < 2 * b + 1`. -/
theorem convergent_in_euIter {Q c s r b : Nat}
    (hcQ : c < Q) (hcop : Nat.gcd c Q = 1)
    (hconv : IsConvergent c Q s r) (hrQ : r < Q) (hQb : Q < 2 ^ b) :
    ∃ t, t < 2 * b + 1 ∧ (euIter Q t (euStart Q c)).u0 = r := by
  rcases hconv with ⟨pre, suf, hpre_ne, hcf, _, hk⟩
  have hQ0 : 0 < Q := by omega
  have hcf0 : cfTerms c Q = 0 :: cfTerms Q c := by
    rw [cfTerms_pos hQ0, Nat.div_eq_of_lt hcQ, Nat.mod_eq_of_lt hcQ]
  rw [hcf0] at hcf
  cases pre with
  | nil => exact absurd rfl hpre_ne
  | cons a qs =>
    simp only [List.cons_append] at hcf
    injection hcf with ha htail
    subst ha
    have hsuf_ne : suf ≠ [] := by
      intro hnil
      subst hnil
      simp only [List.append_nil] at htail
      have hpre_eq : 0 :: qs = cfTerms c Q := by rw [hcf0, htail]
      rw [hpre_eq] at hk
      have hfull := (evalMat_cfTerms c Q hQ0 hcop).2
      omega
    have hrec_k : (euRec qs 0 1).2 = r := by
      rw [(euRec_zero_one qs).2, hk]
    have hpref := euIter_of_cfTerms_prefix Q qs suf Q c 0 1 true htail (by omega) (by omega)
      (by rw [hrec_k]; exact hrQ)
    have hr1_ne : (euIter Q qs.length (euStart Q c)).r1 ≠ 0 := hpref.2.2 hsuf_ne
    have hlen_lt : qs.length < 2 * b := by
      by_contra hge
      have hle : 2 * b ≤ qs.length := by omega
      have hdone : (euIter Q (2 * b) (euStart Q c)).r1 = 0 :=
        euIter_done Q b (euStart Q c) (Or.inr hcQ) hQb
      have hsplit : qs.length = 2 * b + (qs.length - 2 * b) := by omega
      rw [hsplit, euIter_add, euIter_fix_r1 Q _ _ hdone] at hr1_ne
      exact hr1_ne hdone
    refine ⟨qs.length + 1, by omega, ?_⟩
    rw [euIter_succ_right]
    unfold euStep
    simp only [hr1_ne, ↓reduceIte]
    unfold euStart; rw [hpref.2.1, hrec_k]

private theorem rat_div_floor_zero {c Q : Nat} (hQ : 0 < Q) (hcQ : c < Q) :
    ((c : Rat) / (Q : Rat)).floor = 0 := by
  have hQ0 : (0 : Rat) < (Q : Rat) := by exact_mod_cast hQ
  have hQne : (Q : Rat) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have h0 : (0 : Rat) ≤ (c : Rat) / (Q : Rat) := by
    by_contra hlt
    have hlt' : (c : Rat) / (Q : Rat) < 0 := Rat.not_le.mp hlt
    have hmul : ((c : Rat) / (Q : Rat)) * (Q : Rat) < 0 * (Q : Rat) :=
      Rat.mul_lt_mul_of_pos_right hlt' hQ0
    rw [Rat.div_mul_cancel hQne, Rat.zero_mul] at hmul
    have hc0 : (0 : Rat) ≤ (c : Rat) := by exact_mod_cast Nat.zero_le c
    exact Rat.not_lt.mpr hc0 hmul
  have h1 : (c : Rat) / (Q : Rat) < 1 := by
    have hclt : (c : Rat) < (Q : Rat) := by exact_mod_cast hcQ
    have hmul : ((c : Rat) / (Q : Rat)) * (Q : Rat) < 1 * (Q : Rat) := by
      rw [Rat.div_mul_cancel hQne, Rat.one_mul]; exact hclt
    by_contra hge
    have hle : (1 : Rat) ≤ (c : Rat) / (Q : Rat) := Rat.not_lt.mp hge
    have hmul2 : 1 * (Q : Rat) ≤ ((c : Rat) / (Q : Rat)) * (Q : Rat) :=
      Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hQ0)
    exact Rat.not_lt.mpr hmul2 hmul
  have hfl1 := Rat.floor_le ((c : Rat) / (Q : Rat))
  have hfl2 := Rat.lt_floor_add_one ((c : Rat) / (Q : Rat))
  have hlt1 : (((c : Rat) / (Q : Rat)).floor : Rat) < ((1 : Int) : Rat) := Std.lt_of_le_of_lt hfl1 h1
  have hgt0 : ((0 : Int) : Rat) < (((c : Rat) / (Q : Rat)).floor + 1 : Int) :=
    Std.lt_of_le_of_lt h0 hfl2
  have hi1 : ((c : Rat) / (Q : Rat)).floor < 1 := by exact_mod_cast hlt1
  have hi0 : 0 < ((c : Rat) / (Q : Rat)).floor + 1 := by exact_mod_cast hgt0
  omega

private theorem nat_mul_eq_of_rat_div_eq {p q c Q : Nat} (hq : 0 < q) (hQ : 0 < Q)
    (heq : (p : Rat) / (q : Rat) = (c : Rat) / (Q : Rat)) : p * Q = c * q := by
  have hq0 : (q : Rat) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hQ0 : (Q : Rat) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have h1 : ((p : Rat) / (q : Rat)) * ((q : Rat) * (Q : Rat)) =
      ((c : Rat) / (Q : Rat)) * ((q : Rat) * (Q : Rat)) := congrArg (· * ((q : Rat) * (Q : Rat))) heq
  have hlhs : ((p : Rat) / (q : Rat)) * ((q : Rat) * (Q : Rat)) = ((p * Q : Nat) : Rat) := by
    rw [← Rat.mul_assoc, Rat.div_mul_cancel hq0]; push_cast; rfl
  have hrhs : ((c : Rat) / (Q : Rat)) * ((q : Rat) * (Q : Rat)) = ((c * q : Nat) : Rat) := by
    rw [Rat.mul_comm (q : Rat) (Q : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel hQ0]; push_cast; rfl
  rw [hlhs, hrhs] at h1
  exact_mod_cast h1

private theorem gcd_mod_sub_one {N x : Nat} (hx : 1 ≤ x % N) :
    Nat.gcd N (x % N - 1) = Nat.gcd (x - 1) N := by
  have hdm : x = N * (x / N) + x % N := (Nat.div_add_mod x N).symm
  have hsub : x - 1 = (x % N - 1) + N * (x / N) := by omega
  rw [Nat.gcd_comm (x - 1) N, hsub, Nat.mul_comm N (x / N), Nat.gcd_comm N (x % N - 1 + x / N * N), Nat.gcd_add_mul_right_left, Nat.gcd_comm]

private theorem pow_mod_ne_zero_of_coprime {N a e : Nat} (hN : 2 ≤ N) (hcop : Nat.gcd a N = 1) :
    a ^ e % N ≠ 0 := by
  intro h0
  have hdvd : N ∣ a ^ e := Nat.dvd_of_mod_eq_zero h0
  have hcop_pow : Nat.Coprime (a ^ e) N := Nat.Coprime.pow_left e hcop
  have h1 : N ∣ 1 := by
    have := hcop_pow.symm.dvd_of_dvd_mul_left (by simpa using hdvd : N ∣ a ^ e * 1)
    exact this
  have := Nat.le_of_dvd (by omega) h1
  omega

/-- **PROVED (Coprime Kitaev → `isShorCFWitness` bridge).**
    Under `KitSuccess T (ord a N) S (numLevels N) os` for a good base `a`, the integer
    numerator `c = kitaevDecodeNat S (numLevels N) os` (with `Q = 2 ^ (numLevels N + 3)`)
    yields a continued-fraction step `t < 2 * (numLevels N + 4) + 1` whose denominator
    `(euIter Q t (euStart Q c)).u0` equals `ord a N`, giving a nontrivial divisor
    `g = Nat.gcd N (a ^ (q / 2) % N - 1)` of `N` (and `isShorCFWitness N k a Q c t`
    whenever `g ≤ k`). -/
theorem kitSuccess_to_cfDenom {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] (T : Analytic.TrigModel F)
    {N a S : Nat} (hN : 2 ≤ N) (hg : IsGoodBase N a) (hS : 0 < S) (os : List Bool)
    (hkit : KitSuccess T (ord a N) S (numLevels N) os) :
    let L := numLevels N
    let c := kitaevDecodeNat S L os
    let Q := 2 ^ (L + 3)
    ∃ t, t < 2 * (L + 4) + 1 ∧
      (euIter Q t (euStart Q c)).u0 = ord a N ∧
      (let g := Nat.gcd N (a ^ ((euIter Q t (euStart Q c)).u0 / 2) % N - 1)
       2 ≤ g ∧ g < N ∧ N % g = 0 ∧ g = Nat.gcd (a ^ (ord a N / 2) - 1) N) := by
  intro L c Q
  have hL : 0 < L := by unfold L numLevels; omega
  have hQ0 : 0 < Q := Nat.two_pow_pos (L + 3)
  have hcQ : c < Q := kitaevDecodeNat_lt S L hL os
  have hcop : Nat.gcd c Q = 1 := kitaevDecodeNat_coprime S L os
  obtain ⟨s, p, q, hs0, hsr, _, hq0, _, heq_dec, hconv_pq, hfac2, hfacN, hfacDvd⟩ :=
    kitSuccess_factor T hN hg S hS os hkit
  have hQcast : ((Q : Nat) : Rat) = (2 : Rat) ^ (L + 3) := by
    show (((2 ^ (L + 3) : Nat) : Rat)) = (2 : Rat) ^ (L + 3)
    push_cast; rfl
  have hdec : decode L (estsOf S L os) = (c : Rat) / (Q : Rat) := by
    rw [hQcast]; exact (kitaevDecodeNat_eq_decode S L hL os).symm
  rw [hdec, rat_div_floor_zero hQ0 hcQ] at heq_dec
  have hsub0 : (c : Rat) / (Q : Rat) - ((0 : Int) : Rat) = (c : Rat) / (Q : Rat) := by grind
  rw [hsub0] at heq_dec
  have hmul : p * Q = c * q := nat_mul_eq_of_rat_div_eq hq0 hQ0 heq_dec
  have hcf_eq : cfTerms p q = cfTerms c Q := by
    rw [← cfTerms_scale hQ0 p q, Nat.mul_comm Q p, hmul, Nat.mul_comm c q,
      Nat.mul_comm Q q, cfTerms_scale hq0 c Q]
  have hconv_cQ : IsConvergent c Q s (ord a N) := by
    rcases hconv_pq with ⟨pre, suf, hne, hcf, hh, hk⟩
    exact ⟨pre, suf, hne, by rw [← hcf_eq]; exact hcf, hh, hk⟩
  have hr_le_N : ord a N ≤ N := (ord_spec hN hg.1).2.1
  have hN_lt_Q : N < Q := by
    have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    have h2 : Nat.log2 N + 1 < L + 3 := by unfold L numLevels; omega
    have h3 : 2 ^ (Nat.log2 N + 1) < 2 ^ (L + 3) := Nat.pow_lt_pow_right (by omega) h2
    exact Nat.lt_trans h1 h3
  have hrQ : ord a N < Q := Nat.lt_of_le_of_lt hr_le_N hN_lt_Q
  have hQb : Q < 2 ^ (L + 4) := Nat.pow_lt_pow_right (by omega) (by omega)
  obtain ⟨t, ht, hu0⟩ := convergent_in_euIter hcQ hcop hconv_cQ hrQ hQb
  refine ⟨t, ht, hu0, ?_⟩
  rw [hu0]
  have hmod_ne : a ^ (ord a N / 2) % N ≠ 0 := pow_mod_ne_zero_of_coprime hN hg.1
  have hgcd_eq : Nat.gcd N (a ^ (ord a N / 2) % N - 1) = Nat.gcd (a ^ (ord a N / 2) - 1) N :=
    gcd_mod_sub_one (by omega)
  rw [hgcd_eq]
  exact ⟨hfac2, hfacN, Nat.mod_eq_zero_of_dvd hfacDvd, rfl⟩

/-- **PROVED (Exact bridge from `FactorSuccess` to `isUnifiedShorWitness` for single-split `k = N - 1`).**
    Every accepting `(a, os)` under `Stage4.FactorSuccess T N S a os` satisfies
    `isUnifiedShorWitness N (N - 1) a (2 ^ (numLevels N + 3)) (kitaevDecodeNat S (numLevels N) os) w (2 * (numLevels N + 4) + 1)`,
    directly feeding `Stage4PostProcUnifiedAG.shorPostProcUnifiedG_complete`. -/
theorem factorSuccess_to_unifiedShorWitness_singleSplit {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (T : Analytic.TrigModel F) {N S a : Nat} (hN : 2 ≤ N) (hS : 0 < S) (os : List Bool) (w : Nat)
    (hfs : FactorSuccess T N S a os) :
    PostProcUnifiedAG.isUnifiedShorWitness N (N - 1) a
      (2 ^ (numLevels N + 3)) (kitaevDecodeNat S (numLevels N) os) w
      (2 * (numLevels N + 4) + 1) := by
  rcases hfs with ⟨ha2, haN, hng⟩ | ⟨_, _, hg, hkit⟩
  · have hpos : 0 < Nat.gcd N a := Nat.gcd_pos_of_pos_left a (by omega)
    have h2 : 2 ≤ Nat.gcd N a := by rw [Nat.gcd_comm] at hng; omega
    have hlt : Nat.gcd N a < N := Nat.lt_of_le_of_lt (Nat.gcd_le_right N (by omega)) haN
    exact PostProcUnifiedAG.shorPostProcUnifiedG_complete_gcd N (N - 1) a _ _ w _ h2 (by omega) hlt
  · obtain ⟨t, ht, _, h2, hlt, hmod, _⟩ := kitSuccess_to_cfDenom T hN hg hS os hkit
    exact PostProcUnifiedAG.shorPostProcUnifiedG_complete_cf N (N - 1) a _ _ w _ t ht
      ⟨h2, by omega, hlt, hmod⟩

/-- **PROVED (General `k` bridge from `FactorSuccess` to `isUnifiedShorWitness` and `FactoringLang`).**
    For any threshold `k`, if the divisor produced by `FactorSuccess` is `≤ k`, then
    `isUnifiedShorWitness` (and hence `FactoringLang (pairBits N k)` via `shorPostProcUnifiedG_sound`)
    holds at `c = kitaevDecodeNat S (numLevels N) os`, `Q = 2 ^ (numLevels N + 3)`,
    `T = 2 * (numLevels N + 4) + 1`. -/
theorem factorSuccess_to_unifiedShorWitness_of_le_k {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (T : Analytic.TrigModel F) {N k S a : Nat} (hN : 2 ≤ N) (hS : 0 < S) (os : List Bool) (w : Nat)
    (hfs : FactorSuccess T N S a os)
    (hlek : (Nat.gcd N a ≠ 1 → Nat.gcd N a ≤ k) ∧
            (IsGoodBase N a → Nat.gcd (a ^ (ord a N / 2) - 1) N ≤ k)) :
    PostProcUnifiedAG.isUnifiedShorWitness N k a
      (2 ^ (numLevels N + 3)) (kitaevDecodeNat S (numLevels N) os) w
      (2 * (numLevels N + 4) + 1) ∧
    FactoringLang (pairBits N k) := by
  have hwit : PostProcUnifiedAG.isUnifiedShorWitness N k a
      (2 ^ (numLevels N + 3)) (kitaevDecodeNat S (numLevels N) os) w
      (2 * (numLevels N + 4) + 1) := by
    rcases hfs with ⟨ha2, haN, hng⟩ | ⟨_, _, hg, hkit⟩
    · have hng' : Nat.gcd N a ≠ 1 := by rwa [Nat.gcd_comm]
      have hpos : 0 < Nat.gcd N a := Nat.gcd_pos_of_pos_left a (by omega)
      have h2 : 2 ≤ Nat.gcd N a := by omega
      have hlt : Nat.gcd N a < N := Nat.lt_of_le_of_lt (Nat.gcd_le_right N (by omega)) haN
      exact PostProcUnifiedAG.shorPostProcUnifiedG_complete_gcd N k a _ _ w _ h2 (hlek.1 hng') hlt
    · obtain ⟨t, ht, _, h2, hlt, hmod, heqg⟩ := kitSuccess_to_cfDenom T hN hg hS os hkit
      exact PostProcUnifiedAG.shorPostProcUnifiedG_complete_cf N k a _ _ w _ t ht
        ⟨h2, by rw [heqg]; exact hlek.2 hg, hlt, hmod⟩
  exact ⟨hwit, PostProcUnifiedAG.shorPostProcUnifiedG_sound N k a _ _ w _ hwit⟩

end KitaevDecodeAG
end Stage4
end PvsBQP
