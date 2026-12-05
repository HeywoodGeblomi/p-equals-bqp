import CircleConstruct

/-!
# Stage 3: the Cauchy reals in core Lean, and `trig_model_exists` (proved)

`CReal` is the quotient of Cauchy sequences of rationals by "difference tends to 0", with
POINTWISE `+`, `*`, `-` (so the ring laws are pointwise rational identities), inverse
pointwise on sequences not tending to 0, and `x ≤ y ⟺ ∀ ε > 0, eventually xₙ ≤ yₙ + ε`.
We give it the `Lean.Grind` ordered-field structure used throughout the repository
(`Field`, `LE`, `LT`, `Std.IsLinearOrder`, `Std.LawfulOrderLT`, `OrderedRing`) and prove it
is Archimedean and complete at geometric rates (`CompleteArch CReal`).  Combined with
`CircleConstruct` and `TrigCircle` this gives

  `trig_model_exists : ∃ F … , Nonempty (TrigModel F)`  — PROVED, standard axioms only.
-/

open Lean.Grind

namespace PvsBQP
namespace Analytic
namespace CRealImpl

/-! ### Rational helpers -/

theorem qmul_bd {u v a b : Rat} (hu1 : -a ≤ u) (hu2 : u ≤ a) (hv1 : -b ≤ v) (hv2 : v ≤ b) :
    -(a * b) ≤ u * v ∧ u * v ≤ a * b := by
  have ha : 0 ≤ a := by grind
  have hb : 0 ≤ b := by grind
  rcases (Std.le_total : (0 : Rat) ≤ u ∨ u ≤ 0) with h | h
  · have p1 := OrderedRing.mul_le_mul_of_nonneg_left hv2 h
    have p2 := OrderedRing.mul_le_mul_of_nonneg_left hv1 h
    have p3 := OrderedRing.mul_le_mul_of_nonneg_right hu2 hb
    have p4 : u * b ≤ a * b := p3
    constructor <;> grind
  · have p1 := OrderedRing.mul_le_mul_of_nonpos_left hv2 h
    have p2 := OrderedRing.mul_le_mul_of_nonpos_left hv1 h
    have p3 := OrderedRing.mul_le_mul_of_nonneg_right hu1 hb
    constructor <;> grind

theorem qhalf_pos {ε : Rat} (h : 0 < ε) : 0 < ε / 2 := by grind

/-- Rational Archimedes: `B / 2^n ≤ ε` for large `n`. -/
theorem q_arch {B ε : Rat} (hε : 0 < ε) : ∃ n : Nat, B ≤ ε * (2 : Rat) ^ n := by
  have hB : ∃ m : Nat, B / ε ≤ (m : Rat) := by
    refine ⟨(B / ε).floor.toNat + 1, ?_⟩
    have h1 := Rat.lt_floor_add_one (B / ε)
    have : ((B / ε).floor : Rat) ≤ (((B / ε).floor.toNat : Nat) : Rat) := by
      have := Int.self_le_toNat (B / ε).floor
      exact_mod_cast this
    push_cast at h1 ⊢; grind
  obtain ⟨m, hm⟩ := hB
  refine ⟨m, ?_⟩
  have h2 := nat_lt_two_pow (F := Rat) m
  have : B = ε * (B / ε) := by grind
  rw [this]
  have := OrderedRing.mul_le_mul_of_nonneg_left (show B / ε ≤ (2 : Rat) ^ m by grind)
    (show 0 ≤ ε by grind)
  exact this

/-! ### Cauchy sequences -/

def IsCau (f : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → f m - f n ≤ ε

structure CauSeq where
  f : Nat → Rat
  cau : IsCau f

def Equiv (a b : CauSeq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ n, N ≤ n → a.f n - b.f n ≤ ε ∧ b.f n - a.f n ≤ ε

theorem equiv_refl (a : CauSeq) : Equiv a a := fun ε hε => ⟨0, fun n _ => by constructor <;> grind⟩

theorem equiv_symm {a b : CauSeq} (h : Equiv a b) : Equiv b a := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => ⟨(hN n hn).2, (hN n hn).1⟩⟩

theorem equiv_trans {a b c : CauSeq} (h1 : Equiv a b) (h2 : Equiv b c) : Equiv a c := fun ε hε => by
  obtain ⟨N1, h1⟩ := h1 (ε / 2) (qhalf_pos hε)
  obtain ⟨N2, h2⟩ := h2 (ε / 2) (qhalf_pos hε)
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have a := h1 n (by omega)
  have b := h2 n (by omega)
  constructor <;> grind

instance setoid : Setoid CauSeq where
  r := Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

theorem cau_bdd (a : CauSeq) : ∃ B : Rat, 0 < B ∧ ∀ n, -B ≤ a.f n ∧ a.f n ≤ B := by
  obtain ⟨N, hN⟩ := a.cau 1 (by grind)
  have pre : ∀ M : Nat, ∃ B : Rat, 0 ≤ B ∧ ∀ i, i ≤ M → -B ≤ a.f i ∧ a.f i ≤ B := by
    intro M
    induction M with
    | zero =>
      refine ⟨if 0 ≤ a.f 0 then a.f 0 else -a.f 0, by split <;> grind, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this; split <;> constructor <;> grind
    | succ M ih =>
      obtain ⟨B, hB, hb⟩ := ih
      refine ⟨B + (if 0 ≤ a.f (M + 1) then a.f (M + 1) else -a.f (M + 1)),
        by split <;> grind, fun i hi => ?_⟩
      by_cases h : i ≤ M
      · have := hb i h; split <;> constructor <;> grind
      · have : i = M + 1 := by omega
        subst this; split <;> constructor <;> grind
  obtain ⟨B, hB, hb⟩ := pre N
  refine ⟨B + 1, by grind, fun n => ?_⟩
  by_cases h : n ≤ N
  · have := hb n h; constructor <;> grind
  · have h1 := hN n N (by omega) (by omega)
    have h2 := hN N n (by omega) (by omega)
    have := hb N (by omega)
    constructor <;> grind

def const (q : Rat) : CauSeq := ⟨fun _ => q, fun ε hε => ⟨0, fun _ _ _ _ => by grind⟩⟩

def add (a b : CauSeq) : CauSeq := ⟨fun n => a.f n + b.f n, fun ε hε => by
  obtain ⟨N1, h1⟩ := a.cau (ε / 2) (qhalf_pos hε)
  obtain ⟨N2, h2⟩ := b.cau (ε / 2) (qhalf_pos hε)
  refine ⟨N1 + N2, fun m n hm hn => ?_⟩
  have := h1 m n (by omega) (by omega)
  have := h2 m n (by omega) (by omega)
  grind⟩

def neg (a : CauSeq) : CauSeq := ⟨fun n => -a.f n, fun ε hε => by
  obtain ⟨N, h⟩ := a.cau ε hε
  exact ⟨N, fun m n hm hn => by have := h n m hn hm; grind⟩⟩

/-- Two-sided Cauchy bound. -/
theorem cau2 (a : CauSeq) {ε : Rat} (hε : 0 < ε) :
    ∃ N, ∀ m n, N ≤ m → N ≤ n → -ε ≤ a.f m - a.f n ∧ a.f m - a.f n ≤ ε := by
  obtain ⟨N, h⟩ := a.cau ε hε
  exact ⟨N, fun m n hm hn => ⟨by have := h n m hn hm; grind, h m n hm hn⟩⟩

def mul (a b : CauSeq) : CauSeq := ⟨fun n => a.f n * b.f n, fun ε hε => by
  obtain ⟨A, hA, ha⟩ := cau_bdd a
  obtain ⟨B, hB, hb⟩ := cau_bdd b
  obtain ⟨N1, h1⟩ := cau2 b (ε := ε / (2 * A)) (by
    have := Field.IsOrdered.inv_pos_iff.mpr (show (0 : Rat) < 2 * A by grind)
    rw [Rat.div_def]; exact OrderedRing.mul_pos hε this)
  obtain ⟨N2, h2⟩ := cau2 a (ε := ε / (2 * B)) (by
    have := Field.IsOrdered.inv_pos_iff.mpr (show (0 : Rat) < 2 * B by grind)
    rw [Rat.div_def]; exact OrderedRing.mul_pos hε this)
  refine ⟨N1 + N2, fun m n hm hn => ?_⟩
  obtain ⟨u1, u2⟩ := h1 m n (by omega) (by omega)
  obtain ⟨v1, v2⟩ := h2 m n (by omega) (by omega)
  obtain ⟨a1, a2⟩ := ha m
  obtain ⟨b1, b2⟩ := hb n
  have p := qmul_bd a1 a2 u1 u2
  have q := qmul_bd b1 b2 v1 v2
  have e1 : A * (ε / (2 * A)) = ε / 2 := by grind
  have e2 : B * (ε / (2 * B)) = ε / 2 := by grind
  have e : a.f m * b.f m - a.f n * b.f n =
      a.f m * (b.f m - b.f n) + b.f n * (a.f m - a.f n) := by grind
  rw [e]; grind⟩

theorem add_respects {a a' b b' : CauSeq} (ha : Equiv a a') (hb : Equiv b b') :
    Equiv (add a b) (add a' b') := fun ε hε => by
  obtain ⟨N1, h1⟩ := ha (ε / 2) (qhalf_pos hε)
  obtain ⟨N2, h2⟩ := hb (ε / 2) (qhalf_pos hε)
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have := h1 n (by omega); have := h2 n (by omega)
  simp only [add]; constructor <;> grind

theorem neg_respects {a a' : CauSeq} (ha : Equiv a a') : Equiv (neg a) (neg a') := fun ε hε => by
  obtain ⟨N, h⟩ := ha ε hε
  exact ⟨N, fun n hn => by have := h n hn; simp only [neg]; constructor <;> grind⟩

theorem mul_respects {a a' b b' : CauSeq} (ha : Equiv a a') (hb : Equiv b b') :
    Equiv (mul a b) (mul a' b') := fun ε hε => by
  obtain ⟨A, hA, hA'⟩ := cau_bdd a
  obtain ⟨B, hB, hB'⟩ := cau_bdd b'
  obtain ⟨N1, h1⟩ := hb (ε / (2 * A)) (by
    have := Field.IsOrdered.inv_pos_iff.mpr (show (0 : Rat) < 2 * A by grind)
    rw [Rat.div_def]; exact OrderedRing.mul_pos hε this)
  obtain ⟨N2, h2⟩ := ha (ε / (2 * B)) (by
    have := Field.IsOrdered.inv_pos_iff.mpr (show (0 : Rat) < 2 * B by grind)
    rw [Rat.div_def]; exact OrderedRing.mul_pos hε this)
  refine ⟨N1 + N2, fun n hn => ?_⟩
  obtain ⟨u2, u1⟩ := h1 n (by omega)
  obtain ⟨v2, v1⟩ := h2 n (by omega)
  obtain ⟨a1, a2⟩ := hA' n
  obtain ⟨b1, b2⟩ := hB' n
  have p := qmul_bd a1 a2 (show -(ε / (2 * A)) ≤ b.f n - b'.f n by grind) u2
  have q := qmul_bd b1 b2 (show -(ε / (2 * B)) ≤ a.f n - a'.f n by grind) v2
  have e1 : A * (ε / (2 * A)) = ε / 2 := by grind
  have e2 : B * (ε / (2 * B)) = ε / 2 := by grind
  have e : a.f n * b.f n - a'.f n * b'.f n =
      a.f n * (b.f n - b'.f n) + b'.f n * (a.f n - a'.f n) := by grind
  simp only [mul]
  constructor <;> grind

/-! ### Inverse -/

theorem equiv_zero_iff (a : CauSeq) : Equiv a (const 0) ↔
    ∀ ε : Rat, 0 < ε → ∃ N, ∀ n, N ≤ n → a.f n ≤ ε ∧ -ε ≤ a.f n := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => by have := hN n hn; simp only [const] at this; constructor <;> grind⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => by have := hN n hn; simp only [const]; constructor <;> grind⟩

/-- A sequence not tending to `0` is eventually bounded away from `0` with a fixed sign. -/
theorem away (a : CauSeq) (h : ¬ Equiv a (const 0)) : ∃ δ : Rat, 0 < δ ∧ ∃ N,
    (∀ n, N ≤ n → δ ≤ a.f n) ∨ (∀ n, N ≤ n → a.f n ≤ -δ) := by
  rw [equiv_zero_iff] at h
  have : ∃ ε : Rat, 0 < ε ∧ ∀ N, ∃ n, N ≤ n ∧ (ε < a.f n ∨ a.f n < -ε) := by
    false_or_by_contra
    rename_i hc
    apply h
    intro ε hε
    false_or_by_contra
    rename_i hN
    apply hc
    refine ⟨ε, hε, fun N => ?_⟩
    false_or_by_contra
    rename_i hn
    apply hN
    exact ⟨N, fun n hnN => by
      have : ¬ (ε < a.f n ∨ a.f n < -ε) := fun h' => hn ⟨n, hnN, h'⟩
      constructor <;> grind⟩
  obtain ⟨ε, hε, hfreq⟩ := this
  obtain ⟨N0, hN0⟩ := cau2 a (ε := ε / 2) (qhalf_pos hε)
  obtain ⟨n, hn, hbig⟩ := hfreq N0
  refine ⟨ε / 2, qhalf_pos hε, N0, ?_⟩
  rcases hbig with hb | hb
  · left; intro m hm; have := hN0 m n hm hn; grind
  · right; intro m hm; have := hN0 m n hm hn; grind

theorem inv_bd {δ x : Rat} (hδ : 0 < δ) (h : δ ≤ x ∨ x ≤ -δ) : -δ⁻¹ ≤ x⁻¹ ∧ x⁻¹ ≤ δ⁻¹ := by
  have hδi : 0 < δ⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hδ
  have e1 : δ * δ⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  rcases h with h | h
  · have hx : 0 < x := by grind
    have hxi : 0 < x⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hx
    have e2 : x * x⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    have p := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ x⁻¹ by grind)
    have q := OrderedRing.mul_le_mul_of_nonneg_left (show δ * x⁻¹ ≤ 1 by grind)
      (show 0 ≤ δ⁻¹ by grind)
    have e3 : δ⁻¹ * (δ * x⁻¹) = x⁻¹ := by
      rw [← Semiring.mul_assoc, CommSemiring.mul_comm δ⁻¹ δ, e1, Semiring.one_mul]
    rw [e3] at q
    constructor <;> grind
  · have hx : x < 0 := by grind
    have hxi : x⁻¹ < 0 := Field.IsOrdered.inv_neg_iff.mpr hx
    have e2 : x * x⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    have p := OrderedRing.mul_le_mul_of_nonneg_right (show δ ≤ -x by grind)
      (show 0 ≤ -x⁻¹ by grind)
    have q := OrderedRing.mul_le_mul_of_nonneg_left (show δ * -x⁻¹ ≤ 1 by grind)
      (show 0 ≤ δ⁻¹ by grind)
    have e3 : δ⁻¹ * (δ * -x⁻¹) = -x⁻¹ := by
      rw [← Semiring.mul_assoc, CommSemiring.mul_comm δ⁻¹ δ, e1, Semiring.one_mul]
    rw [e3] at q
    constructor <;> grind

theorem away2 (a : CauSeq) (h : ¬ Equiv a (const 0)) :
    ∃ δ : Rat, 0 < δ ∧ ∃ N, ∀ n, N ≤ n → δ ≤ a.f n ∨ a.f n ≤ -δ := by
  obtain ⟨δ, hδ, N, h1 | h2⟩ := away a h
  · exact ⟨δ, hδ, N, fun n hn => Or.inl (h1 n hn)⟩
  · exact ⟨δ, hδ, N, fun n hn => Or.inr (h2 n hn)⟩

def invSeq (a : CauSeq) (h : ¬ Equiv a (const 0)) : CauSeq := ⟨fun n => (a.f n)⁻¹, fun ε hε => by
  obtain ⟨δ, hδ, N0, hN0⟩ := away2 a h
  have hδi : 0 < δ⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hδ
  obtain ⟨N1, hN1⟩ := cau2 a (ε := ε * (δ * δ)) (OrderedRing.mul_pos hε (OrderedRing.mul_pos hδ hδ))
  refine ⟨N0 + N1, fun m n hm hn => ?_⟩
  have am := hN0 m (by omega)
  have an := hN0 n (by omega)
  have im := inv_bd hδ am
  have inn := inv_bd hδ an
  obtain ⟨c1, c2⟩ := hN1 n m (by omega) (by omega)
  have hm0 : a.f m ≠ 0 := by rcases am with h | h <;> grind
  have hn0 : a.f n ≠ 0 := by rcases an with h | h <;> grind
  have e : (a.f m)⁻¹ - (a.f n)⁻¹ = (a.f n - a.f m) * ((a.f m)⁻¹ * (a.f n)⁻¹) := by
    have := Field.mul_inv_cancel hm0
    have := Field.mul_inv_cancel hn0
    grind
  have p := qmul_bd im.1 im.2 inn.1 inn.2
  have q := qmul_bd c1 c2 p.1 p.2
  have e2 : ε * (δ * δ) * (δ⁻¹ * δ⁻¹) = ε := by
    have := Field.mul_inv_cancel (show δ ≠ 0 by grind); grind
  show (a.f m)⁻¹ - (a.f n)⁻¹ ≤ ε
  rw [e]; grind⟩

open Classical in
noncomputable def inv (a : CauSeq) : CauSeq :=
  if h : Equiv a (const 0) then const 0 else invSeq a h

theorem inv_respects {a a' : CauSeq} (ha : Equiv a a') : Equiv (inv a) (inv a') := by
  by_cases h : Equiv a (const 0)
  · have h' : Equiv a' (const 0) := equiv_trans (equiv_symm ha) h
    unfold inv; simp only [h, h', ↓reduceDIte]; exact equiv_refl _
  · have h' : ¬ Equiv a' (const 0) := fun h' => h (equiv_trans ha h')
    unfold inv; simp only [h, h', ↓reduceDIte]
    intro ε hε
    obtain ⟨δ, hδ, N0, hN0⟩ := away2 a h
    obtain ⟨δ', hδ', N0', hN0'⟩ := away2 a' h'
    have hδi : 0 < δ⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hδ
    have hδi' : 0 < δ'⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hδ'
    obtain ⟨N1, hN1⟩ := ha (ε * (δ * δ')) (OrderedRing.mul_pos hε (OrderedRing.mul_pos hδ hδ'))
    refine ⟨N0 + N0' + N1, fun n hn => ?_⟩
    have an := hN0 n (by omega)
    have an' := hN0' n (by omega)
    have i1 := inv_bd hδ an
    have i2 := inv_bd hδ' an'
    obtain ⟨c2, c1⟩ := hN1 n (by omega)
    have h0 : a.f n ≠ 0 := by rcases an with h | h <;> grind
    have h0' : a'.f n ≠ 0 := by rcases an' with h | h <;> grind
    have e : (a.f n)⁻¹ - (a'.f n)⁻¹ = (a'.f n - a.f n) * ((a.f n)⁻¹ * (a'.f n)⁻¹) := by
      have := Field.mul_inv_cancel h0
      have := Field.mul_inv_cancel h0'
      grind
    have p := qmul_bd i1.1 i1.2 i2.1 i2.2
    have q := qmul_bd (show -(ε * (δ * δ')) ≤ a'.f n - a.f n by grind) c1 p.1 p.2
    have e2 : ε * (δ * δ') * (δ⁻¹ * δ'⁻¹) = ε := by
      have := Field.mul_inv_cancel (show δ ≠ 0 by grind)
      have := Field.mul_inv_cancel (show δ' ≠ 0 by grind)
      grind
    show (a.f n)⁻¹ - (a'.f n)⁻¹ ≤ ε ∧ (a'.f n)⁻¹ - (a.f n)⁻¹ ≤ ε
    rw [e]; constructor <;> grind

/-! ### The quotient `CReal` and its field structure -/

end CRealImpl

/-- The Cauchy reals. -/
def CReal : Type := Quotient CRealImpl.setoid

namespace CReal
open CRealImpl

def mk (a : CauSeq) : CReal := Quotient.mk CRealImpl.setoid a

theorem mk_eq {a b : CauSeq} (h : ∀ n, a.f n = b.f n) : mk a = mk b :=
  Quotient.sound (fun ε _ => ⟨0, fun n _ => by rw [h n]; constructor <;> grind⟩)

@[elab_as_elim] theorem ind {motive : CReal → Prop} (h : ∀ a, motive (mk a)) (x : CReal) : motive x :=
  Quotient.ind h x

def ofRat (q : Rat) : CReal := mk (const q)

instance : Add CReal := ⟨Quotient.lift₂ (fun a b => mk (add a b))
  (fun _ _ _ _ h1 h2 => Quotient.sound (add_respects h1 h2))⟩
instance : Mul CReal := ⟨Quotient.lift₂ (fun a b => mk (mul a b))
  (fun _ _ _ _ h1 h2 => Quotient.sound (mul_respects h1 h2))⟩
instance : Neg CReal := ⟨Quotient.lift (fun a => mk (neg a))
  (fun _ _ h => Quotient.sound (neg_respects h))⟩
instance : Sub CReal := ⟨fun x y => x + -y⟩
noncomputable instance : Inv CReal := ⟨Quotient.lift (fun a => mk (inv a))
  (fun _ _ h => Quotient.sound (inv_respects h))⟩
noncomputable instance : Div CReal := ⟨fun x y => x * y⁻¹⟩
instance : NatCast CReal := ⟨fun n => ofRat n⟩
instance : IntCast CReal := ⟨fun i => ofRat i⟩
instance (n : Nat) : OfNat CReal n := ⟨ofRat n⟩

def npowR (x : CReal) : Nat → CReal
  | 0 => 1
  | n + 1 => npowR x n * x

instance : HPow CReal Nat CReal := ⟨npowR⟩
instance : SMul Nat CReal := ⟨fun n x => (n : CReal) * x⟩
instance : SMul Int CReal := ⟨fun i x => (i : CReal) * x⟩

noncomputable def zpowR (x : CReal) : Int → CReal
  | .ofNat n => x ^ n
  | .negSucc n => (x ^ (n + 1))⁻¹

noncomputable instance : HPow CReal Int CReal := ⟨zpowR⟩

@[simp] theorem mk_add (a b : CauSeq) : mk a + mk b = mk (add a b) := rfl
@[simp] theorem mk_mul (a b : CauSeq) : mk a * mk b = mk (mul a b) := rfl
@[simp] theorem mk_neg (a : CauSeq) : -mk a = mk (neg a) := rfl
@[simp] theorem mk_sub (a b : CauSeq) : mk a - mk b = mk (add a (neg b)) := rfl
@[simp] theorem mk_inv (a : CauSeq) : (mk a)⁻¹ = mk (inv a) := rfl
theorem ofNat_def (n : Nat) : (OfNat.ofNat n : CReal) = ofRat n := rfl
theorem natCast_def (n : Nat) : (n : CReal) = ofRat n := rfl
theorem intCast_def (i : Int) : (i : CReal) = ofRat i := rfl

theorem zero_def : (0 : CReal) = ofRat 0 := by rw [ofNat_def]; rfl
theorem one_def : (1 : CReal) = ofRat 1 := by rw [ofNat_def]; rfl

theorem inv_const {q : Rat} (hq : q ≠ 0) : (ofRat q)⁻¹ = ofRat q⁻¹ := by
  have h : ¬ Equiv (const q) (const 0) := by
    intro h
    rcases (Std.le_total : (0 : Rat) ≤ q ∨ q ≤ 0) with hq' | hq'
    · obtain ⟨N, hN⟩ := h (q / 2) (by grind)
      have := hN N (Nat.le_refl _); simp only [const] at this; grind
    · obtain ⟨N, hN⟩ := h (-q / 2) (by grind)
      have := hN N (Nat.le_refl _); simp only [const] at this; grind
  show mk (inv (const q)) = mk (const q⁻¹)
  unfold inv; simp only [h, ↓reduceDIte]
  exact mk_eq (fun n => rfl)

macro "pw" : tactic => `(tactic| (simp only [zero_def, one_def, natCast_def, intCast_def, ofRat,
  mk_add, mk_mul, mk_neg, mk_sub]; apply mk_eq; intro n; simp only [add, mul, neg, const]; grind))

theorem not_equiv_of_ne {a : CauSeq} (h : mk a ≠ 0) : ¬ Equiv a (const 0) := fun he =>
  h (by rw [zero_def]; exact Quotient.sound he)

theorem mul_inv_cancel' {x : CReal} : x ≠ 0 → x * x⁻¹ = 1 := by
  induction x using ind with
  | h a =>
    intro hx
    have h := not_equiv_of_ne hx
    rw [mk_inv, mk_mul, one_def]
    apply Quotient.sound
    intro ε hε
    obtain ⟨δ, hδ, N, hN⟩ := away2 a h
    refine ⟨N, fun n hn => ?_⟩
    have h0 : a.f n ≠ 0 := by rcases hN n hn with h' | h' <;> grind
    have e := Field.mul_inv_cancel h0
    unfold inv; simp only [h, ↓reduceDIte]
    simp only [mul, invSeq, const]
    constructor <;> grind

theorem zero_ne_one' : (0 : CReal) ≠ 1 := by
  rw [zero_def, one_def]
  intro h
  have := Quotient.exact h
  obtain ⟨N, hN⟩ := this (1 / 2) (by grind)
  have := hN N (Nat.le_refl _)
  simp only [const] at this; grind

theorem inv_zero' : (0 : CReal)⁻¹ = 0 := by
  rw [zero_def]
  show mk (inv (const 0)) = mk (const 0)
  unfold inv; simp only [equiv_refl, ↓reduceDIte]

theorem inv_one' : (1 : CReal)⁻¹ = 1 := by
  rw [one_def, inv_const (by grind)]
  congr 1; grind

theorem inv_inv' (x : CReal) : x⁻¹⁻¹ = x := by
  induction x using ind with
  | h a =>
    rw [mk_inv, mk_inv]
    by_cases h : Equiv a (const 0)
    · unfold inv; simp only [h, equiv_refl, ↓reduceDIte]
      exact (Quotient.sound h).symm
    · have h2 : ¬ Equiv (invSeq a h) (const 0) := by
        intro h2
        apply zero_ne_one'
        have e1 : mk a * (mk a)⁻¹ = 1 := mul_inv_cancel' (fun h3 => h (Quotient.exact
          (show mk a = mk (const 0) by rw [h3, zero_def]; rfl)))
        rw [mk_inv] at e1
        unfold inv at e1; simp only [h, ↓reduceDIte] at e1
        rw [← e1, zero_def]
        have hm := mul_respects (equiv_refl a) h2
        have hz : Equiv (mul a (const 0)) (const 0) :=
          Quotient.exact (mk_eq (a := mul a (const 0)) (b := const 0)
            (fun n => by simp only [mul, const]; grind))
        exact Quotient.sound (equiv_symm (equiv_trans hm hz))
      unfold inv; simp only [h, h2, ↓reduceDIte]
      exact mk_eq (fun n => by simp only [invSeq]; grind)

noncomputable instance instField : Lean.Grind.Field CReal where
  add_zero := by intro a; induction a using ind; pw
  add_comm := by intro a b; induction a using ind; induction b using ind; pw
  add_assoc := by
    intro a b c; induction a using ind; induction b using ind; induction c using ind; pw
  mul_assoc := by
    intro a b c; induction a using ind; induction b using ind; induction c using ind; pw
  mul_one := by intro a; induction a using ind; pw
  one_mul := by intro a; induction a using ind; pw
  left_distrib := by
    intro a b c; induction a using ind; induction b using ind; induction c using ind; pw
  right_distrib := by
    intro a b c; induction a using ind; induction b using ind; induction c using ind; pw
  zero_mul := by intro a; induction a using ind; pw
  mul_zero := by intro a; induction a using ind; pw
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := by
    intro a
    show ofRat ((a + 1 : Nat) : Rat) = ofRat (a : Rat) + ofRat ((1 : Nat) : Rat)
    simp only [ofRat, mk_add]; apply mk_eq; intro n; simp only [add, const]; push_cast; grind
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := by intro a; induction a using ind; pw
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := by
    intro i a; induction a using ind
    show ofRat ((-i : Int) : Rat) * _ = -(ofRat (i : Rat) * _)
    simp only [ofRat, mk_mul, mk_neg]; apply mk_eq; intro n; simp only [mul, neg, const]
    push_cast; grind
  zsmul_natCast_eq_nsmul := by
    intro n a
    show ofRat (((n : Int)) : Rat) * a = ofRat (n : Rat) * a
    congr 2
  intCast_ofNat := by
    intro n
    show ofRat (((OfNat.ofNat n : Int)) : Rat) = ofRat ((n : Nat) : Rat)
    congr 1
  intCast_neg := by
    intro i
    show ofRat ((-i : Int) : Rat) = -ofRat (i : Rat)
    simp only [ofRat, mk_neg]; apply mk_eq; intro n; simp only [neg, const]; push_cast; rfl
  mul_comm := by intro a b; induction a using ind; induction b using ind; pw
  div_eq_mul_inv := fun _ _ => rfl
  zero_ne_one := zero_ne_one'
  inv_zero := inv_zero'
  mul_inv_cancel := mul_inv_cancel'
  zpow_zero := fun _ => rfl
  zpow_succ := fun _ _ => rfl
  zpow_neg := by
    intro a n
    rcases n with n | n
    · rcases n with _ | n
      · show a ^ (0 : Nat) = (a ^ (0 : Nat))⁻¹
        show (1 : CReal) = (1 : CReal)⁻¹
        rw [inv_one']
      · rfl
    · show a ^ (n + 1) = ((a ^ (n + 1))⁻¹)⁻¹
      rw [inv_inv']

/-! ### Order -/

/-- `a ≤ b` eventually up to every `ε > 0`. -/
def Le (a b : CauSeq) : Prop := ∀ ε : Rat, 0 < ε → ∃ N, ∀ n, N ≤ n → a.f n ≤ b.f n + ε

theorem le_respects {a a' b b' : CauSeq} (ha : Equiv a a') (hb : Equiv b b') (h : Le a b) :
    Le a' b' := by
  intro ε hε
  obtain ⟨N1, h1⟩ := ha (ε / 3) (by grind)
  obtain ⟨N2, h2⟩ := hb (ε / 3) (by grind)
  obtain ⟨N3, h3⟩ := h (ε / 3) (by grind)
  refine ⟨N1 + N2 + N3, fun n hn => ?_⟩
  have := h1 n (by omega); have := h2 n (by omega); have := h3 n (by omega); grind

theorem not_le_imp {a b : CauSeq} (h : ¬ Le a b) :
    ∃ δ : Rat, 0 < δ ∧ ∃ N, ∀ n, N ≤ n → b.f n + δ ≤ a.f n := by
  have : ∃ ε : Rat, 0 < ε ∧ ∀ N, ∃ n, N ≤ n ∧ b.f n + ε < a.f n := by
    apply Classical.byContradiction; intro hc; apply h; intro ε hε
    apply Classical.byContradiction; intro hN
    exact hc ⟨ε, hε, fun N => by
      apply Classical.byContradiction; intro hn; apply hN; exact ⟨N, fun n hn' => by
        apply Classical.byContradiction; intro hlt; exact hn ⟨n, hn', by grind⟩⟩⟩
  obtain ⟨ε, hε, hf⟩ := this
  obtain ⟨Na, ha⟩ := cau2 a (ε := ε / 4) (by grind)
  obtain ⟨Nb, hb⟩ := cau2 b (ε := ε / 4) (by grind)
  obtain ⟨n, hn, hbig⟩ := hf (Na + Nb)
  refine ⟨ε / 2, by grind, Na + Nb, fun m hm => ?_⟩
  have := ha m n (by omega) (by omega); have := hb m n (by omega) (by omega); grind

theorem exists_mk (x : CReal) : ∃ a, mk a = x := Quotient.exists_rep x

instance : LE CReal := ⟨Quotient.lift₂ Le (fun _ _ _ _ h1 h2 =>
  propext ⟨le_respects h1 h2, le_respects (equiv_symm h1) (equiv_symm h2)⟩)⟩
instance : LT CReal := ⟨fun x y => x ≤ y ∧ ¬ y ≤ x⟩

theorem mk_le {a b : CauSeq} : mk a ≤ mk b ↔ Le a b := Iff.rfl

theorem mk_lt {a b : CauSeq} : mk a < mk b ↔
    ∃ δ : Rat, 0 < δ ∧ ∃ N, ∀ n, N ≤ n → a.f n + δ ≤ b.f n := by
  constructor
  · intro ⟨_, h⟩; exact not_le_imp h
  · intro ⟨δ, hδ, N, hN⟩
    refine ⟨fun ε hε => ⟨N, fun n hn => by have := hN n hn; grind⟩, fun hle => ?_⟩
    obtain ⟨N', h'⟩ := hle (δ / 2) (by grind)
    have := h' (N + N') (by omega); have := hN (N + N') (by omega); grind

instance instLinearOrder : Std.IsLinearOrder CReal where
  le_refl := by
    intro x; obtain ⟨a, rfl⟩ := exists_mk x
    exact fun ε hε => ⟨0, fun n _ => by grind⟩
  le_trans := by
    intro x y z h1 h2
    obtain ⟨a, rfl⟩ := exists_mk x; obtain ⟨b, rfl⟩ := exists_mk y; obtain ⟨c, rfl⟩ := exists_mk z
    intro ε hε
    obtain ⟨N1, k1⟩ := h1 (ε / 2) (by grind)
    obtain ⟨N2, k2⟩ := h2 (ε / 2) (by grind)
    exact ⟨N1 + N2, fun n hn => by have := k1 n (by omega); have := k2 n (by omega); grind⟩
  le_antisymm := by
    intro x y h1 h2
    obtain ⟨a, rfl⟩ := exists_mk x; obtain ⟨b, rfl⟩ := exists_mk y
    apply Quotient.sound
    intro ε hε
    obtain ⟨N1, k1⟩ := h1 ε hε
    obtain ⟨N2, k2⟩ := h2 ε hε
    exact ⟨N1 + N2, fun n hn => by
      have := k1 n (by omega); have := k2 n (by omega); constructor <;> grind⟩
  le_total := by
    intro x y
    obtain ⟨a, rfl⟩ := exists_mk x; obtain ⟨b, rfl⟩ := exists_mk y
    by_cases h : Le a b
    · exact Or.inl h
    · obtain ⟨δ, hδ, N, hN⟩ := not_le_imp h
      exact Or.inr (fun ε hε => ⟨N, fun n hn => by have := hN n hn; grind⟩)

instance : Std.LawfulOrderLT CReal := ⟨fun _ _ => Iff.rfl⟩

theorem zero_lt_one' : (0 : CReal) < 1 := by
  rw [zero_def, one_def]
  exact mk_lt.mpr ⟨1 / 2, by grind, 0, fun n _ => by simp only [const]; grind⟩

theorem pos_mk {c : CauSeq} (h : (0 : CReal) < mk c) :
    ∃ δ : Rat, 0 < δ ∧ ∃ N, ∀ n, N ≤ n → δ ≤ c.f n := by
  rw [zero_def] at h
  obtain ⟨δ, hδ, N, hN⟩ := mk_lt.mp h
  exact ⟨δ, hδ, N, fun n hn => by have := hN n hn; simp only [const] at this; grind⟩

instance instOrderedRing : Lean.Grind.OrderedRing CReal where
  add_le_left_iff := by
    intro x y z
    obtain ⟨a, rfl⟩ := exists_mk x; obtain ⟨b, rfl⟩ := exists_mk y; obtain ⟨c, rfl⟩ := exists_mk z
    show Le a b ↔ Le (add a c) (add b c)
    constructor
    · intro h ε hε; obtain ⟨N, hN⟩ := h ε hε
      exact ⟨N, fun n hn => by have := hN n hn; simp only [add]; grind⟩
    · intro h ε hε; obtain ⟨N, hN⟩ := h ε hε
      exact ⟨N, fun n hn => by have := hN n hn; simp only [add] at this; grind⟩
  zero_lt_one := zero_lt_one'
  mul_lt_mul_of_pos_left := by
    intro x y z hxy hz
    obtain ⟨a, rfl⟩ := exists_mk x; obtain ⟨b, rfl⟩ := exists_mk y; obtain ⟨c, rfl⟩ := exists_mk z
    obtain ⟨δ1, hδ1, N1, h1⟩ := pos_mk hz
    obtain ⟨δ2, hδ2, N2, h2⟩ := mk_lt.mp hxy
    rw [mk_mul, mk_mul]
    refine mk_lt.mpr ⟨δ1 * δ2, OrderedRing.mul_pos hδ1 hδ2, N1 + N2, fun n hn => ?_⟩
    have k1 := h1 n (by omega); have k2 := h2 n (by omega)
    have p1 := OrderedRing.mul_le_mul_of_nonneg_left (show δ2 ≤ b.f n - a.f n by grind)
      (show 0 ≤ c.f n by grind)
    have p2 := OrderedRing.mul_le_mul_of_nonneg_right k1 (show 0 ≤ δ2 by grind)
    simp only [mul]; grind
  mul_lt_mul_of_pos_right := by
    intro x y z hxy hz
    obtain ⟨a, rfl⟩ := exists_mk x; obtain ⟨b, rfl⟩ := exists_mk y; obtain ⟨c, rfl⟩ := exists_mk z
    obtain ⟨δ1, hδ1, N1, h1⟩ := pos_mk hz
    obtain ⟨δ2, hδ2, N2, h2⟩ := mk_lt.mp hxy
    rw [mk_mul, mk_mul]
    refine mk_lt.mpr ⟨δ1 * δ2, OrderedRing.mul_pos hδ1 hδ2, N1 + N2, fun n hn => ?_⟩
    have k1 := h1 n (by omega); have k2 := h2 n (by omega)
    have p1 := OrderedRing.mul_le_mul_of_nonneg_left (show δ2 ≤ b.f n - a.f n by grind)
      (show 0 ≤ c.f n by grind)
    have p2 := OrderedRing.mul_le_mul_of_nonneg_right k1 (show 0 ≤ δ2 by grind)
    simp only [mul]; grind

/-! ### Archimedean property and geometric-rate completeness -/

theorem ofRat_mul (p q : Rat) : ofRat p * ofRat q = ofRat (p * q) := mk_eq (fun _ => rfl)
theorem ofRat_neg (p : Rat) : -ofRat p = ofRat (-p) := mk_eq (fun _ => rfl)

theorem two_pow' : ∀ n : Nat, (2 : CReal) ^ n = ofRat ((2 : Rat) ^ n)
  | 0 => by
    show (1 : CReal) = _
    rw [one_def, Semiring.pow_zero]
  | n + 1 => by
    show (2 : CReal) ^ n * 2 = _
    rw [two_pow' n, show (2 : CReal) = ofRat 2 from rfl, ofRat_mul, Semiring.pow_succ]

theorem tw_eq (n : Nat) : (tw n : CReal) = ofRat (tw n) := by
  unfold tw
  rw [two_pow', inv_const (by have := two_pow_pos (F := Rat) n; grind)]

theorem rat_le_of_eps {x y : Rat} (h : ∀ ε : Rat, 0 < ε → x ≤ y + ε) : x ≤ y := by
  apply Classical.byContradiction; intro hc; have := h ((x - y) / 2) (by grind); grind

theorem tw_small {D ε : Rat} (hε : 0 < ε) : ∃ N, D * tw N ≤ ε := by
  obtain ⟨N, hN⟩ := q_arch (B := D) hε
  refine ⟨N, ?_⟩
  have hp := two_pow_pos (F := Rat) N
  have e : (2 : Rat) ^ N * tw N = 1 := Field.mul_inv_cancel (by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right hN
    (show (0 : Rat) ≤ tw N by have := tw_pos (F := Rat) N; grind)
  generalize (2 : Rat) ^ N = p at *
  have e2 : ε * p * tw N = ε := by rw [Semiring.mul_assoc, e, Semiring.mul_one]
  grind

theorem tw_le {a b : Nat} (h : a ≤ b) : tw b ≤ (tw a : Rat) := by
  have := tw_anti (F := Rat) a (b - a)
  rwa [show a + (b - a) = b by omega] at this

theorem arch' (x : CReal) : ∃ n : Nat, x < (n : CReal) := by
  obtain ⟨a, rfl⟩ := exists_mk x
  obtain ⟨B, hB, hb⟩ := cau_bdd a
  obtain ⟨n, hn⟩ := q_arch (B := B + 1) (ε := 1) (by grind)
  refine ⟨2 ^ n, ?_⟩
  rw [natCast_def]
  refine mk_lt.mpr ⟨1, by grind, 0, fun k _ => ?_⟩
  have := (hb k).2
  simp only [const]; push_cast; grind

theorem complete' (x : Nat → CReal) (C : CReal) (_hC : 0 ≤ C)
    (h : ∀ n m, n ≤ m → -(C * tw n) ≤ x m - x n ∧ x m - x n ≤ C * tw n) :
    ∃ L K, 0 ≤ K ∧ Conv x L K := by
  obtain ⟨B, hB⟩ := arch' C
  have hB0 : (0 : Rat) ≤ (B : Rat) := by grind
  have hBC : ∀ n m, n ≤ m →
      -(ofRat ((B : Rat) * tw n)) ≤ x m - x n ∧ x m - x n ≤ ofRat ((B : Rat) * tw n) := by
    intro n m hnm
    have k := h n m hnm
    have t := tw_pos (F := CReal) n
    have p := OrderedRing.mul_le_mul_of_nonneg_right hB.1 (show (0 : CReal) ≤ tw n by grind)
    have e : ofRat ((B : Rat) * tw n) = (B : CReal) * tw n := by
      rw [natCast_def, tw_eq, ofRat_mul]
    rw [e]; constructor <;> grind
  let r : Nat → CauSeq := fun n => Classical.choose (exists_mk (x n))
  have hr : ∀ n, mk (r n) = x n := fun n => Classical.choose_spec (exists_mk (x n))
  have hstep : ∀ n m, n ≤ m → ∀ ε : Rat, 0 < ε → ∃ N, ∀ k, N ≤ k →
      -((B : Rat) * tw n) - ε ≤ (r m).f k - (r n).f k ∧
      (r m).f k - (r n).f k ≤ (B : Rat) * tw n + ε := by
    intro n m hnm ε hε
    have k := hBC n m hnm
    rw [← hr m, ← hr n, mk_sub] at k
    obtain ⟨N1, h1⟩ := (k.1 : Le (neg (const _)) (add (r m) (neg (r n)))) ε hε
    obtain ⟨N2, h2⟩ := (k.2 : Le (add (r m) (neg (r n))) (const _)) ε hε
    refine ⟨N1 + N2, fun k' hk => ?_⟩
    have a1 := h1 k' (by omega); have a2 := h2 k' (by omega)
    simp only [add, neg, const] at a1 a2
    constructor <;> grind
  let M : Nat → Nat := fun n => Classical.choose ((r n).cau (tw n) (tw_pos n))
  have hM : ∀ n j k, M n ≤ j → M n ≤ k → (r n).f j - (r n).f k ≤ tw n :=
    fun n => Classical.choose_spec ((r n).cau (tw n) (tw_pos n))
  let ℓ : Nat → Rat := fun n => (r n).f (M n)
  have hℓ : ∀ n m, n ≤ m → ℓ m - ℓ n ≤ ((B : Rat) + 2) * tw n ∧
      ℓ n - ℓ m ≤ ((B : Rat) + 2) * tw n := by
    intro n m hnm
    have tm := tw_le hnm
    constructor
    · apply rat_le_of_eps; intro ε hε
      obtain ⟨N, hN⟩ := hstep n m hnm ε hε
      have a1 := hM m (M m) (N + M n + M m) (Nat.le_refl _) (by omega)
      have a2 := hM n (N + M n + M m) (M n) (by omega) (Nat.le_refl _)
      have a3 := hN (N + M n + M m) (by omega)
      grind
    · apply rat_le_of_eps; intro ε hε
      obtain ⟨N, hN⟩ := hstep n m hnm ε hε
      have a1 := hM m (N + M n + M m) (M m) (by omega) (Nat.le_refl _)
      have a2 := hM n (M n) (N + M n + M m) (Nat.le_refl _) (by omega)
      have a3 := hN (N + M n + M m) (by omega)
      grind
  have hℓc : IsCau ℓ := by
    intro ε hε
    obtain ⟨N, hN⟩ := tw_small (D := (B : Rat) + 2) hε
    refine ⟨N, fun m n hm hn => ?_⟩
    rcases Nat.le_total m n with hmn | hmn
    · have a := (hℓ m n hmn).2
      have b := OrderedRing.mul_le_mul_of_nonneg_left (tw_le hm) (show (0 : Rat) ≤ B + 2 by grind)
      grind
    · have a := (hℓ n m hmn).1
      have b := OrderedRing.mul_le_mul_of_nonneg_left (tw_le hn) (show (0 : Rat) ≤ B + 2 by grind)
      grind
  refine ⟨mk ⟨ℓ, hℓc⟩, ofRat ((B : Rat) + 3), ?_, fun n => ?_⟩
  · rw [zero_def]
    exact fun ε hε => ⟨0, fun _ _ => by simp only [const]; grind⟩
  · rw [tw_eq, ← hr n, ofRat_mul, ofRat_neg, mk_sub]
    constructor
    · show Le (const _) (add ⟨ℓ, hℓc⟩ (neg (r n)))
      intro ε hε
      refine ⟨n + M n, fun k hk => ?_⟩
      have a := hℓ n k (by omega)
      have b := hM n k (M n) (by omega) (Nat.le_refl _)
      simp only [add, neg, const]; grind
    · show Le (add ⟨ℓ, hℓc⟩ (neg (r n))) (const _)
      intro ε hε
      refine ⟨n + M n, fun k hk => ?_⟩
      have a := hℓ n k (by omega)
      have b := hM n (M n) k (Nat.le_refl _) (by omega)
      simp only [add, neg, const]; grind

/-- The Cauchy reals are Archimedean and complete at geometric rates. -/
theorem completeArch : CompleteArch CReal := ⟨arch', complete'⟩

end CReal

/-- A concrete `TrigModel` over the Cauchy reals: `cosT θ = cos(2πθ)`, `sinT θ = sin(2πθ)`,
built from the dyadic circle (`CircleConstruct`) and `TrigCircle`. -/
noncomputable def creal_trigModel : TrigModel CReal :=
  (circleHom CReal.completeArch).toTrigModel

/-- `trig_model_exists` (formerly OPEN in `ShorAnalytic`): PROVED. -/
theorem trig_model_exists : ∃ (F : Type) (_ : Lean.Grind.Field F) (_ : LE F) (_ : LT F)
    (_ : Std.IsLinearOrder F) (_ : Std.LawfulOrderLT F) (_ : Lean.Grind.OrderedRing F),
    Nonempty (TrigModel F) :=
  ⟨CReal, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨creal_trigModel⟩⟩

end Analytic
end PvsBQP
