import KitaevClosure
import KitaevCompose
import KitaevJoint
import Hoeffding

/-!
# Stage 3 end to end: one Kitaev run against abstract controlled-`U` (proved)

* `kitaev_single_run` / `kitaev_single_run_56` — for ANY exact gate lists `gsOf k`
  implementing controlled-`U^k` (`ImplementsCtrl` w.r.t. `powInv πinv k`), `πinv` injective of
  order `r` on the orbit of `x₁`: the composed circuit `buildK gsOf (kitSched S L)` on `|x₁⟩`
  (`kitaev_composition` + `kitaev_joint_law`), measured on its `2LS` control wires, lands in
  the success event `KitSuccess` (some coprime eigen-index `s` with every block count within
  `S/16` of its mean) with probability `≥ #{0<s<r, gcd(s,r)=1}/r · (1 - 2L·2(255/256)^S)`,
  hence `≥ (5/6)·#{…}/r` for `S ≥ 256 μ`, `24 L ≤ 2^μ`.  Product measure over outcome strings
  (`ssum`), per-block Binomial law (`ssum_block`), Hoeffding per block, union bound by a
  product inequality (`allGood_mass`).
* `kitSuccess_factor` — on every string in `KitSuccess` the classical decoder on the measured
  counts recovers a convergent of `s/r` and the good base splits `N` (`stage3_core`).
* `stage3_single_run` — the above for `U = ` modular multiplication: ANY `ctrlU a j` with
  `ImplementsCtrl (ctrlU a j) (mulInvPerm N a j w)`; `mulInvPerm N a j w = powInv
  (mulInvPerm N a 0 w) (2^j)`, injectivity, and order `ord a N` on the orbit of `|1⟩` are
  proved here.  No mod-exp circuit is built (Stage 4).
* `amplify_arith` — `n x ≥ 2 ⇒ 3 (1 - x)^n ≤ 1`.
* `stage3ClosureOpen_degenerate` — `Stage3ClosureOpen` (in `KitaevClosure.lean`) is PROVABLE
  WITHOUT ANY QUANTUM CONTENT: `factorOut` may depend on `N`, so a one-ancilla circuit that
  flips its output bit plus a classically chosen factor of `N` satisfies it.  It is therefore
  NOT a meaningful Shor target; it is retired in favour of `Stage3AmplifiedOpen` below.
  This theorem is a statement about that Prop, not a quantum factoring result.

`CoprimeDensityOpen` (φ(r) ≥ r/(log₂ r + 1)) is CLOSED in `CoprimeDensity.lean`, and
`Stage3AmplifiedOpen` (`K ≤ 3(log₂ N + 1)` independent runs reach success probability `2/3`)
is CLOSED in `Stage3Amplified.lean`.  Remaining work is Stage 4 (see there).
-/

set_option linter.unusedSectionVars false

namespace PvsBQP
namespace Kitaev

open Lean.Grind Analytic RealEnc

section Strings
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- Sum over all Boolean strings of length `n`. -/
def ssum : (n : Nat) → (List Bool → F) → F
  | 0, g => g []
  | n + 1, g => ssum n (fun os => g (false :: os)) + ssum n (fun os => g (true :: os))

theorem ssum_congr : ∀ (n : Nat) (g h : List Bool → F),
    (∀ os, os.length = n → g os = h os) → ssum n g = ssum n h
  | 0, g, h, H => H [] rfl
  | n + 1, g, h, H => by
    simp only [ssum]
    rw [ssum_congr n _ _ (fun os ho => H (false :: os) (by simp [ho])),
      ssum_congr n (fun os => g (true :: os)) _ (fun os ho => H (true :: os) (by simp [ho]))]

theorem ssum_le : ∀ (n : Nat) (g h : List Bool → F),
    (∀ os, os.length = n → g os ≤ h os) → ssum n g ≤ ssum n h
  | 0, g, h, H => H [] rfl
  | n + 1, g, h, H => by
    simp only [ssum]
    have h1 := ssum_le n (fun os => g (false :: os)) (fun os => h (false :: os))
      (fun os ho => H (false :: os) (by simp [ho]))
    have h2 := ssum_le n (fun os => g (true :: os)) (fun os => h (true :: os))
      (fun os ho => H (true :: os) (by simp [ho]))
    grind

theorem ssum_zero : ∀ (n : Nat), ssum n (fun _ => (0 : F)) = 0
  | 0 => rfl
  | n + 1 => by simp only [ssum]; rw [ssum_zero n]; grind

theorem ssum_nonneg (n : Nat) (g : List Bool → F) (H : ∀ os, os.length = n → 0 ≤ g os) :
    0 ≤ ssum n g := by
  have := ssum_le n (fun _ => 0) g H
  rwa [ssum_zero] at this

theorem ssum_mul_left (c : F) : ∀ (n : Nat) (g : List Bool → F),
    ssum n (fun os => c * g os) = c * ssum n g
  | 0, g => rfl
  | n + 1, g => by
    simp only [ssum]
    rw [ssum_mul_left c n (fun os => g (false :: os)), ssum_mul_left c n (fun os => g (true :: os))]
    grind

theorem ssum_mul_right (c : F) (n : Nat) (g : List Bool → F) :
    ssum n (fun os => g os * c) = ssum n g * c := by
  rw [ssum_congr n _ (fun os => c * g os) (fun os _ => by grind), ssum_mul_left]; grind

theorem ssum_append : ∀ (n₁ n₂ : Nat) (g : List Bool → F),
    ssum (n₁ + n₂) g = ssum n₁ (fun a => ssum n₂ (fun b => g (a ++ b)))
  | 0, n₂, g => by rw [Nat.zero_add]; rfl
  | n₁ + 1, n₂, g => by
    rw [Nat.succ_add]
    simp only [ssum]
    rw [ssum_append n₁ n₂ (fun os => g (false :: os)), ssum_append n₁ n₂ (fun os => g (true :: os))]
    rfl

theorem ssum_fsum : ∀ (n r : Nat) (g : Nat → List Bool → F),
    ssum n (fun os => fsum (fun s => g s os) r) = fsum (fun s => ssum n (g s)) r
  | 0, r, g => rfl
  | n + 1, r, g => by
    simp only [ssum]
    rw [ssum_fsum n r (fun s os => g s (false :: os)), ssum_fsum n r (fun s os => g s (true :: os)),
      ← fsum_add]

theorem fsum_le_F {f g : Nat → F} : ∀ {n : Nat}, (∀ j, j < n → f j ≤ g j) → fsum f n ≤ fsum g n
  | 0, _ => by simp only [fsum]; grind
  | n + 1, h => by
    simp only [fsum]
    have := fsum_le_F (n := n) (fun j hj => h j (by omega))
    have := h n (by omega)
    grind

end Strings

section Blocks
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- Test value `v = cos/sin(2π k s/r)` of test `t = (k, isSin)`. -/
def testV (T : TrigModel F) (r s : Nat) (t : Nat × Bool) : F :=
  if t.2 then T.sinT (((t.1 * s : Nat) : Rat) / (r : Rat))
  else T.cosT (((t.1 * s : Nat) : Rat) / (r : Rat))

/-- Probability of outcome `0` (`false`) of test `t`: `(1 + v)/2`. -/
def p0 (T : TrigModel F) (r s : Nat) (t : Nat × Bool) : F := (1 + testV T r s t) / 2

theorem bernProd_cons' (T : TrigModel F) (r s : Nat) (t : Nat × Bool) (ts : List (Nat × Bool))
    (o : Bool) (os : List Bool) :
    bernProd T r s (t :: ts) (o :: os) =
      (if o then 1 - p0 T r s t else p0 T r s t) * bernProd T r s ts os := by
  obtain ⟨k, b⟩ := t
  show (if o then (1 - _) / 2 else (1 + _) / 2) * _ = _
  unfold p0 testV
  cases o <;> cases b <;> simp <;> grind

theorem bernProd_nil (T : TrigModel F) (r s : Nat) (os : List Bool) :
    bernProd T r s [] os = 1 := by cases os <;> rfl

theorem bernProd_append (T : TrigModel F) (r s : Nat) :
    ∀ (ts₁ ts₂ : List (Nat × Bool)) (os₁ os₂ : List Bool), os₁.length = ts₁.length →
      bernProd T r s (ts₁ ++ ts₂) (os₁ ++ os₂) = bernProd T r s ts₁ os₁ * bernProd T r s ts₂ os₂
  | [], ts₂, [], os₂, _ => by rw [bernProd_nil]; simp; grind
  | t :: ts₁, ts₂, o :: os₁, os₂, h => by
    rw [List.cons_append, List.cons_append, bernProd_cons', bernProd_cons',
      bernProd_append T r s ts₁ ts₂ os₁ os₂ (by simpa using h)]
    grind
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

theorem testV_sq (T : TrigModel F) (r s : Nat) (t : Nat × Bool) : testV T r s t ^ 2 ≤ 1 := by
  have hp := T.pythag (((t.1 * s : Nat) : Rat) / (r : Rat))
  have h1 : 0 ≤ T.cosT (((t.1 * s : Nat) : Rat) / (r : Rat)) ^ 2 := by
    exact OrderedRing.sq_nonneg
  have h2 : 0 ≤ T.sinT (((t.1 * s : Nat) : Rat) / (r : Rat)) ^ 2 := by
    exact OrderedRing.sq_nonneg
  unfold testV; split <;> grind

theorem abs_le_one_of_sq {v : F} (h : v ^ 2 ≤ 1) : -1 ≤ v ∧ v ≤ 1 := by
  rw [Semiring.pow_two] at h
  constructor
  · apply Classical.byContradiction; intro hc
    have hv : v < -1 := by grind
    have : 1 < v * v := by
      have h3 : 0 < -1 - v := by grind
      have := OrderedRing.mul_pos h3 h3
      grind
    grind
  · apply Classical.byContradiction; intro hc
    have hv : 1 < v := by grind
    have : 1 < v * v := by
      have h3 : 0 < v - 1 := by grind
      have := OrderedRing.mul_pos h3 h3
      grind
    grind

theorem p0_bounds (T : TrigModel F) (r s : Nat) (t : Nat × Bool) :
    0 ≤ p0 T r s t ∧ p0 T r s t ≤ 1 := by
  have := abs_le_one_of_sq (testV_sq T r s t)
  unfold p0; constructor <;> grind

theorem bernProd_nonneg (T : TrigModel F) (r s : Nat) :
    ∀ (ts : List (Nat × Bool)) (os : List Bool), 0 ≤ bernProd T r s ts os
  | [], os => by rw [bernProd_nil]; grind
  | _ :: _, [] => by show (0 : F) ≤ 1; grind
  | t :: ts, o :: os => by
    rw [bernProd_cons']
    have h := bernProd_nonneg T r s ts os
    have hb := p0_bounds T r s t
    have hf : 0 ≤ (if o then 1 - p0 T r s t else p0 T r s t) := by split <;> grind
    exact OrderedRing.mul_nonneg hf h

/-- Number of `false` (outcome-0) results. -/
def cntF : List Bool → Nat
  | [] => 0
  | false :: os => cntF os + 1
  | true :: os => cntF os

/-- A block of `S` identical tests: the outcome-0 count is `Binomial(S, p0)`. -/
theorem ssum_block (T : TrigModel F) (r s : Nat) (t : Nat × Bool) :
    ∀ (S : Nat) (f : Nat → F),
      ssum S (fun os => bernProd T r s (List.replicate S t) os * f (cntF os)) =
        bexp (p0 T r s t) S f
  | 0, f => by show bernProd T r s [] [] * f 0 = f 0; rw [bernProd_nil]; grind
  | S + 1, f => by
    simp only [ssum]
    simp only [List.replicate_succ, bernProd_cons', cntF]
    simp only [ite_true]
    rw [ssum_congr S _ (fun os => p0 T r s t * (bernProd T r s (List.replicate S t) os *
        (fun k => f (k + 1)) (cntF os))) (fun os _ => by grind),
      ssum_congr S (fun os => (1 - p0 T r s t) * bernProd T r s (List.replicate S t) os *
        f (cntF os)) (fun os => (1 - p0 T r s t) * (bernProd T r s (List.replicate S t) os *
        f (cntF os))) (fun os _ => by grind),
      ssum_mul_left, ssum_mul_left, ssum_block T r s t S f]
    have h2 := ssum_block T r s t S (fun k => f (k + 1))
    dsimp only
    rw [h2]
    show _ = (1 - p0 T r s t) * bexp (p0 T r s t) S f + p0 T r s t * bexp (p0 T r s t) S _
    grind

theorem bexp_one_sub (p : F) : ∀ (S : Nat) (f : Nat → F),
    bexp p S (fun k => 1 - f k) = 1 - bexp p S f
  | 0, f => rfl
  | S + 1, f => by
    show (1 - p) * bexp p S (fun k => 1 - f k) + p * bexp p S (fun k => 1 - f (k + 1)) = 1 -
      ((1 - p) * bexp p S f + p * bexp p S (fun k => f (k + 1)))
    rw [bexp_one_sub p S f, bexp_one_sub p S (fun k => f (k + 1))]; grind

end Blocks
section Product
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast
open Classical

/-- `{0,1}`-indicator of a proposition. -/
noncomputable def ind (P : Prop) : F := if P then 1 else 0

theorem ind_nonneg (P : Prop) : (0 : F) ≤ ind P := by unfold ind; split <;> grind

theorem ind_le_one (P : Prop) : ind P ≤ (1 : F) := by unfold ind; split <;> grind

theorem ind_pos {P : Prop} (h : P) : (ind P : F) = 1 := by unfold ind; simp [h]

theorem ind_neg {P : Prop} (h : ¬P) : (ind P : F) = 0 := by unfold ind; simp [h]

theorem ind_and (P Q : Prop) : (ind (P ∧ Q) : F) = ind P * ind Q := by
  unfold ind; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ] <;> grind

theorem ind_mono {P Q : Prop} (h : P → Q) : (ind P : F) ≤ ind Q := by
  unfold ind; by_cases hP : P
  · simp [hP, h hP]
  · simp only [hP, ite_false]; split <;> grind

/-- The schedule: `S` copies of each test type in `bl`, in order. -/
def schedTs (S : Nat) : List (Nat × Bool) → List (Nat × Bool)
  | [] => []
  | t :: bl => List.replicate S t ++ schedTs S bl

/-- Outcome-0 count of a block within `S/16` of its mean `S·p0`. -/
def GoodCount (T : TrigModel F) (r s S : Nat) (t : Nat × Bool) (c : Nat) : Prop :=
  -((S : F) / 16) < (c : F) - (S : F) * p0 T r s t ∧ (c : F) - (S : F) * p0 T r s t < (S : F) / 16

/-- Every block of the outcome string has a good count. -/
def AllGood (T : TrigModel F) (r s S : Nat) : List (Nat × Bool) → List Bool → Prop
  | [], _ => True
  | t :: bl, os => GoodCount T r s S t (cntF (os.take S)) ∧ AllGood T r s S bl (os.drop S)

theorem sq_le_sq_of_not_near {a x : F} (ha : 0 ≤ a) (h : ¬(-a < x ∧ x < a)) : a ^ 2 ≤ x ^ 2 := by
  rw [Semiring.pow_two, Semiring.pow_two]
  by_cases hx : a ≤ x
  · have h1 := OrderedRing.mul_le_mul_of_nonneg_left hx ha
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right hx (by grind : (0 : F) ≤ x)
    grind
  · have hy : a ≤ -x := by grind
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hy ha
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right hy (by grind : (0 : F) ≤ -x)
    grind

/-- Hoeffding for one block: `Pr[good] ≥ 1 - 2 (255/256)^S`. -/
theorem block_good (T : TrigModel F) (r s S : Nat) (t : Nat × Bool) :
    1 - 2 * (255 / 256 : F) ^ S ≤ bexp (p0 T r s t) S (fun c => ind (GoodCount T r s S t c)) := by
  have hb := p0_bounds T r s t
  have h := estimate_failure_hoeffding hb.1 hb.2 S (fun c => 1 - ind (GoodCount T r s S t c))
    (fun k => by have := ind_le_one (F := F) (GoodCount T r s S t k); grind)
    (fun k => by
      by_cases hg : GoodCount T r s S t k
      · left; unfold ind; simp [hg]; grind
      · right
        refine ⟨by have := ind_nonneg (F := F) (GoodCount T r s S t k); grind, ?_⟩
        have hS : (0 : F) ≤ (S : F) / 16 := by
          have : (0 : F) ≤ (S : F) := OrderedRing.natCast_nonneg
          grind
        exact sq_le_sq_of_not_near hS hg)
  rw [bexp_one_sub] at h
  grind

theorem prod_bound {G A ε k : F} (hG : 1 - ε ≤ G) (hG0 : 0 ≤ G) (hA : 1 - k * ε ≤ A)
    (hA0 : 0 ≤ A) (hε : 0 ≤ ε) (hk : 0 ≤ k) : 1 - (k + 1) * ε ≤ G * A := by
  by_cases h : 0 ≤ 1 - k * ε
  · have h1 := OrderedRing.mul_le_mul_of_nonneg_left hA hG0
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right hG h
    have h3 : 0 ≤ k * ε * ε := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hk hε) hε
    grind
  · have := OrderedRing.mul_nonneg hG0 hA0
    have h3 : 0 ≤ ε := hε
    grind

theorem schedTs_length (S : Nat) : ∀ bl, (schedTs S bl).length = S * bl.length
  | [] => rfl
  | t :: bl => by simp [schedTs, schedTs_length S bl, Nat.mul_succ]; omega

/-- **All blocks good with probability `≥ 1 - |bl| · 2 (255/256)^S`** (fixed eigen-index `s`;
    product measure over the outcome string; Hoeffding per block, union bound). -/
theorem allGood_mass (T : TrigModel F) (r s S : Nat) : ∀ bl : List (Nat × Bool),
    1 - (bl.length : F) * (2 * (255 / 256 : F) ^ S) ≤
      ssum (schedTs S bl).length
        (fun os => bernProd T r s (schedTs S bl) os * ind (AllGood T r s S bl os))
  | [] => by
    show _ ≤ bernProd T r s [] [] * ind True
    rw [bernProd_nil]; unfold ind; simp
    rw [Semiring.natCast_zero]; grind
  | t :: bl => by
    have ih := allGood_mass T r s S bl
    have hlen : (schedTs S (t :: bl)).length = S + (schedTs S bl).length := by
      simp [schedTs]
    rw [hlen, ssum_append]
    rw [ssum_congr S _ (fun a => (bernProd T r s (List.replicate S t) a *
        ind (GoodCount T r s S t (cntF a))) * ssum (schedTs S bl).length
        (fun b => bernProd T r s (schedTs S bl) b * ind (AllGood T r s S bl b))) (fun a ha => by
          rw [← ssum_mul_left]
          refine ssum_congr _ _ _ (fun b _ => ?_)
          show bernProd T r s (List.replicate S t ++ schedTs S bl) (a ++ b) *
            ind (GoodCount T r s S t (cntF ((a ++ b).take S)) ∧
              AllGood T r s S bl ((a ++ b).drop S)) = _
          have ht : (a ++ b).take S = a := by rw [← ha]; simp
          have hd : (a ++ b).drop S = b := by rw [← ha]; simp
          rw [ht, hd, ind_and, bernProd_append T r s _ _ a b (by simp [ha])]
          grind)]
    rw [ssum_mul_right, ssum_block T r s t S (fun c => ind (GoodCount T r s S t c))]
    have hb := p0_bounds T r s t
    have hε : (0 : F) ≤ 2 * (255 / 256 : F) ^ S := by
      have := hpow_nonneg (F := F) (x := 255 / 256) (by grind) S
      grind
    have hG0 := bexp_nonneg hb.1 hb.2 S (fun c => ind (GoodCount T r s S t c))
      (fun c => ind_nonneg _)
    have hA0 := ssum_nonneg (schedTs S bl).length
      (fun os => bernProd T r s (schedTs S bl) os * ind (AllGood T r s S bl os))
      (fun os _ => OrderedRing.mul_nonneg (bernProd_nonneg T r s _ _) (ind_nonneg _))
    have := prod_bound (block_good T r s S t) hG0 ih hA0 hε
      (OrderedRing.natCast_nonneg (a := bl.length))
    have hc : ((t :: bl).length : F) = (bl.length : F) + 1 := by
      simp only [List.length_cons]; rw [Semiring.natCast_add, Semiring.natCast_one]
    rw [hc]; exact this

end Product
section Run
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- Kitaev level blocks: cos-test then sin-test with `k = 2^j`, `j = j₀, …, j₀ + L - 1`. -/
def kitBlocks : Nat → Nat → List (Nat × Bool)
  | _, 0 => []
  | j, L + 1 => (2 ^ j, false) :: (2 ^ j, true) :: kitBlocks (j + 1) L

theorem kitBlocks_length : ∀ j L, (kitBlocks j L).length = 2 * L
  | _, 0 => rfl
  | j, L + 1 => by simp [kitBlocks, kitBlocks_length (j + 1) L]; omega

/-- The concrete single-run Kitaev schedule: `S` shots of each of the `2L` tests. -/
def kitSched (S L : Nat) : List (Nat × Bool) := schedTs S (kitBlocks 0 L)

/-- Outcome-0 counts of the first `n` blocks of `S` shots. -/
def blockCounts (S : Nat) : Nat → List Bool → List Nat
  | 0, _ => []
  | n + 1, os => cntF (os.take S) :: blockCounts S n (os.drop S)

/-- Integer estimates `(2 k_cos - S, 2 k_sin - S)` at level `j`, read off the outcome string. -/
def estsOf (S L : Nat) (os : List Bool) (j : Nat) : Est :=
  ⟨2 * ((blockCounts S (2 * L) os).getD (2 * j) 0 : Int) - S,
   2 * ((blockCounts S (2 * L) os).getD (2 * j + 1) 0 : Int) - S⟩

theorem allGood_levels (T : TrigModel F) (r s S : Nat) : ∀ (L j₀ : Nat) (os : List Bool),
    AllGood T r s S (kitBlocks j₀ L) os → ∀ i, i < L →
      GoodCount T r s S (2 ^ (j₀ + i), false) ((blockCounts S (2 * L) os).getD (2 * i) 0) ∧
      GoodCount T r s S (2 ^ (j₀ + i), true) ((blockCounts S (2 * L) os).getD (2 * i + 1) 0)
  | 0, _, _, _, i, hi => absurd hi (by omega)
  | L + 1, j₀, os, h, i, hi => by
    obtain ⟨h1, h2, h3⟩ := h
    have hbc : blockCounts S (2 * (L + 1)) os =
        cntF (os.take S) :: cntF ((os.drop S).take S) ::
          blockCounts S (2 * L) ((os.drop S).drop S) := by
      rw [show 2 * (L + 1) = 2 * L + 1 + 1 by omega]; rfl
    rw [hbc]
    cases i with
    | zero => simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, List.getD_cons_zero,
        List.getD_cons_succ]; exact ⟨h1, h2⟩
    | succ i =>
      have := allGood_levels T r s S L (j₀ + 1) _ h3 i (by omega)
      rw [show j₀ + (i + 1) = j₀ + 1 + i by omega,
        show 2 * (i + 1) = 2 * i + 1 + 1 by omega, show 2 * i + 1 + 1 + 1 = 2 * i + 1 + 1 + 1 from rfl]
      simp only [List.getD_cons_succ]
      exact this

/-- Success event of one run: for SOME eigen-index `s` coprime to `r` with `0 < s < r`, every
    block count is within `S/16` of its `s`-mean. -/
def KitSuccess (T : TrigModel F) (r S L : Nat) (os : List Bool) : Prop :=
  ∃ s, 0 < s ∧ s < r ∧ Nat.gcd s r = 1 ∧ AllGood T r s S (kitBlocks 0 L) os

theorem theta_eq (j s r : Nat) :
    (((2 ^ j * s : Nat) : Rat) / (r : Rat)) = (2 : Rat) ^ j * ((s : Rat) / (r : Rat)) := by
  rw [Rat.div_def, Rat.div_def, ← Rat.mul_assoc]; push_cast; rfl

/-- **Success ⇒ factor (proved).**  On every outcome string in the success event, the
    classical decoder applied to `estsOf` recovers a convergent of `s/r` and the good base
    splits `N` (this is `stage3_core`, fed with the run's counts). -/
theorem kitSuccess_factor (T : TrigModel F) {N a : Nat} (hN : 2 ≤ N) (hg : IsGoodBase N a)
    (S : Nat) (hS : 0 < S) (os : List Bool)
    (h : KitSuccess T (ord a N) S (numLevels N) os) :
    ∃ s p q : Nat, 0 < s ∧ s < ord a N ∧ Nat.gcd s (ord a N) = 1 ∧ 0 < q ∧ p < q ∧
      (p : Rat) / q = decode (numLevels N) (estsOf S (numLevels N) os) -
        (decode (numLevels N) (estsOf S (numLevels N) os)).floor ∧
      IsConvergent p q s (ord a N) ∧
      (2 ≤ Nat.gcd (a ^ (ord a N / 2) - 1) N ∧ Nat.gcd (a ^ (ord a N / 2) - 1) N < N ∧
        Nat.gcd (a ^ (ord a N / 2) - 1) N ∣ N) := by
  obtain ⟨s, hs, hsr, hcop, hall⟩ := h
  have hlev := allGood_levels T (ord a N) s S (numLevels N) 0 os hall
  obtain ⟨p, q, hq, hpq, he, hc, hf⟩ := stage3_core T hN hg s hs hsr hcop S hS
    (estsOf S (numLevels N) os) (fun j hj => by
      obtain ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hlev j hj
      simp only [Nat.zero_add] at c1 c2 d1 d2
      unfold p0 testV at c1 c2 d1 d2
      simp only [ite_true, theta_eq] at c1 c2 d1 d2
      exact ⟨close_of_count S _ _ c1 c2, close_of_count S _ _ d1 d2⟩)
  exact ⟨s, p, q, hs, hsr, hcop, hq, hpq, he, hc, hf⟩

/-- **One Kitaev run, end to end against abstract `U` (proved).**  `gsOf k` are ANY exact
    circuits implementing controlled-`U^k` (`ImplementsCtrl` w.r.t. `powInv πinv k`) for the
    powers in the schedule, where `πinv` is injective and has order `r` on the orbit of `x₁`.
    Run the composed circuit `buildK gsOf (kitSched S L)` on `|x₁⟩` and measure the `2LS`
    control wires.  Then the probability (normalised branch weight `branchWeightK / 2^h`,
    summed over all outcome strings) of the success event `KitSuccess` is at least
    `(#{0 < s < r, gcd(s,r) = 1} / r) · (1 - 2L · 2 (255/256)^S)`. -/
theorem kitaev_single_run (T : TrigModel F) {m : Nat} (gsOf : Nat → List (QGate (m + 1)))
    (πinv : Bits m → Bits m) (x₁ : Bits m) (r : Nat)
    (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r)
    (hord : ∀ k, 0 < k → k < r → Nat.repeat πinv k x₁ ≠ x₁) (hrep : Nat.repeat πinv r x₁ = x₁)
    (S L : Nat) (hU : ∀ p ∈ kitSched S L, ImplementsCtrl (gsOf p.1) (powInv πinv p.1)) :
    (1 / (r : F)) * fsum (fun s => (ind (0 < s ∧ Nat.gcd s r = 1) : F)) r *
        (1 - ((2 * L : Nat) : F) * (2 * (255 / 256 : F) ^ S)) ≤
      ssum (kitSched S L).length (fun os =>
        ((branchWeightK (kitSched S L).length os
            (evalQGates (buildK gsOf (kitSched S L))
              (inputK (kitSched S L).length (CState.basis x₁))) : Nat) : F) /
          (((2 ^ (evalQGates (buildK gsOf (kitSched S L))
              (inputK (kitSched S L).length (CState.basis x₁))).hadamards : Nat)) : F) *
        ind (KitSuccess T r S L os)) := by
  generalize hts : kitSched S L = ts at hU ⊢
  have hcomp := kitaev_composition gsOf πinv ts hU
  -- per-string probability = uniform mixture of Bernoulli products
  rw [ssum_congr ts.length _ (fun os => (1 / (r : F)) *
      fsum (fun s => bernProd T r s ts os * ind (KitSuccess T r S L os)) r) (fun os hl => by
    rw [hcomp os hl (CState.basis x₁), buildK_hadamards gsOf πinv ts hU os hl (CState.basis x₁)]
    have hJ : (cNormSqState (branchState πinv ts os (CState.basis x₁)) : F) /
        ((2 ^ (branchState πinv ts os (CState.basis x₁)).hadamards : Nat) : F) =
        (1 / (r : F)) * ((List.range r).map fun s => bernProd T r s ts os).foldl (· + ·) 0 :=
      kitaev_joint_law T m πinv x₁ r hinj hr0 hord hrep ts os hl
    rw [hJ, foldl_range_eq, fsum_mul_right]; grind)]
  rw [ssum_mul_left, ssum_fsum]
  have hr : (0 : F) ≤ 1 / (r : F) := by
    have : (0 : F) < (r : F) := OrderedRing.pos_natCast_of_pos r hr0
    have := (Field.IsOrdered.inv_pos_iff (a := (r : F))).mpr this
    rw [Field.div_eq_mul_inv (α := F)]; grind
  rw [Semiring.mul_assoc, ← fsum_mul_right]
  apply OrderedRing.mul_le_mul_of_nonneg_left _ hr
  apply fsum_le_F
  intro s _
  by_cases hc : 0 < s ∧ Nat.gcd s r = 1
  · have hs : s < r := by
      apply Classical.byContradiction; intro hsr
      have : s = r ∨ r < s := by omega
      rcases this with h | h
      · subst h; rw [Nat.gcd_self] at hc; omega
      · omega
    rw [ind_pos hc, Semiring.one_mul]
    have hm := allGood_mass T r s S (kitBlocks 0 L)
    rw [kitBlocks_length] at hm
    subst hts
    refine Std.le_trans hm (ssum_le _ _ _ (fun os _ => ?_))
    apply OrderedRing.mul_le_mul_of_nonneg_left _ (bernProd_nonneg T r s _ _)
    exact ind_mono (fun hA => ⟨s, hc.1, hs, hc.2, hA⟩)
  · rw [ind_neg hc, Semiring.zero_mul]
    exact ssum_nonneg _ _ (fun os _ =>
      OrderedRing.mul_nonneg (bernProd_nonneg T r s _ _) (ind_nonneg _))

/-- The same bound with the Hoeffding shot count: `24 L ≤ 2^μ`, `S ≥ 256 μ` gives
    `Pr[success] ≥ (5/6) · #{0 < s < r, gcd(s,r) = 1} / r`. -/
theorem kitaev_single_run_56 (T : TrigModel F) {m : Nat} (gsOf : Nat → List (QGate (m + 1)))
    (πinv : Bits m → Bits m) (x₁ : Bits m) (r : Nat)
    (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r)
    (hord : ∀ k, 0 < k → k < r → Nat.repeat πinv k x₁ ≠ x₁) (hrep : Nat.repeat πinv r x₁ = x₁)
    (S L μ : Nat) (hL : 24 * L ≤ 2 ^ μ) (hS : 256 * μ ≤ S)
    (hU : ∀ p ∈ kitSched S L, ImplementsCtrl (gsOf p.1) (powInv πinv p.1)) :
    (5 / 6 : F) * ((1 / (r : F)) * fsum (fun s => (ind (0 < s ∧ Nat.gcd s r = 1) : F)) r) ≤
      ssum (kitSched S L).length (fun os =>
        ((branchWeightK (kitSched S L).length os
            (evalQGates (buildK gsOf (kitSched S L))
              (inputK (kitSched S L).length (CState.basis x₁))) : Nat) : F) /
          (((2 ^ (evalQGates (buildK gsOf (kitSched S L))
              (inputK (kitSched S L).length (CState.basis x₁))).hadamards : Nat)) : F) *
        ind (KitSuccess T r S L os)) := by
  have h := kitaev_single_run T gsOf πinv x₁ r hinj hr0 hord hrep S L hU
  have hu := union_bound_hoeffding (F := F) L μ S hL hS
  have hX : (0 : F) ≤ (1 / (r : F)) * fsum (fun s => (ind (0 < s ∧ Nat.gcd s r = 1) : F)) r := by
    have : (0 : F) < (r : F) := OrderedRing.pos_natCast_of_pos r hr0
    have := (Field.IsOrdered.inv_pos_iff (a := (r : F))).mpr this
    refine OrderedRing.mul_nonneg ?_ ?_
    · rw [Field.div_eq_mul_inv (α := F)]; grind
    · have := fsum_le_F (f := fun _ => (0 : F))
        (g := fun s => (ind (0 < s ∧ Nat.gcd s r = 1) : F)) (n := r) (fun j _ => ind_nonneg _)
      rwa [fsum_zero] at this
  have h56 : (5 / 6 : F) ≤ 1 - ((2 * L : Nat) : F) * (2 * (255 / 256 : F) ^ S) := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left h56 hX
  refine Std.le_trans ?_ (Std.le_trans this h)
  grind

end Run

/-! ### Instantiating `U` with modular multiplication (`mulInvPerm`) -/

section Concrete

theorem ite_t {P : Prop} [Decidable P] {α : Type} (h : P) (a b : α) :
    (if P then a else b) = a := by simp [h]

theorem ite_f {P : Prop} [Decidable P] {α : Type} (h : ¬P) (a b : α) :
    (if P then a else b) = b := by simp [h]

theorem bitsNat_natBits : ∀ (w y : Nat), y < 2 ^ w → bitsNat (natBits w y) = y
  | 0, y, h => by simp at h; subst h; rfl
  | w + 1, y, h => by
    show (if (y % 2 == 1) = true then 1 else 0) + 2 * bitsNat (natBits w (y / 2)) = y
    rw [bitsNat_natBits w (y / 2) (by rw [Nat.pow_succ] at h; omega)]
    have := Nat.mod_two_eq_zero_or_one y
    rcases this with h2 | h2 <;> simp [h2] <;> omega

theorem natBits_bitsNat : ∀ {w : Nat} (x : Bits w), natBits w (bitsNat x) = x
  | 0, .nil => rfl
  | w + 1, .cons b rest => by
    show Bits.cons ((((if b then 1 else 0) + 2 * bitsNat rest) % 2 == 1))
      (natBits w (((if b then 1 else 0) + 2 * bitsNat rest) / 2)) = _
    have h1 : ((if b then 1 else 0) + 2 * bitsNat rest) / 2 = bitsNat rest := by
      cases b <;> simp <;> omega
    rw [h1, natBits_bitsNat rest]
    cases b <;> simp <;> omega

theorem powInv_comm {m : Nat} (f : Bits m → Bits m) : ∀ k x, powInv f k (f x) = f (powInv f k x)
  | 0, _ => rfl
  | k + 1, x => powInv_comm f k (f x)

theorem repeat_eq_powInv {m : Nat} (f : Bits m → Bits m) : ∀ k x, Nat.repeat f k x = powInv f k x
  | 0, _ => rfl
  | k + 1, x => by
    show f (Nat.repeat f k x) = powInv f k (f x)
    rw [repeat_eq_powInv f k x, powInv_comm]

theorem powInv_mulInv {N a w : Nat} (hNw : N ≤ 2 ^ w) : ∀ (k : Nat) (x : Bits w),
    powInv (mulInvPerm N a 0 w) k x =
      if bitsNat x < N then natBits w (((a ^ (ord a N - 1)) ^ k * bitsNat x) % N) else x
  | 0, x => by
    by_cases hx : bitsNat x < N
    · rw [ite_t hx, Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hx, natBits_bitsNat]; rfl
    · rw [ite_f hx]; rfl
  | k + 1, x => by
    show powInv (mulInvPerm N a 0 w) k (mulInvPerm N a 0 w x) = _
    rw [powInv_mulInv hNw k]
    by_cases hx : bitsNat x < N
    · have hN0 : 0 < N := by omega
      have hy : (a ^ ((ord a N - 1) * 2 ^ 0) * bitsNat x) % N < N := Nat.mod_lt _ hN0
      have e : mulInvPerm N a 0 w x = natBits w ((a ^ ((ord a N - 1) * 2 ^ 0) * bitsNat x) % N) := by
        unfold mulInvPerm; rw [ite_t hx]
      rw [e, bitsNat_natBits w _ (by omega), ite_t hy, ite_t hx, Nat.mul_mod_mod,
        Nat.pow_zero, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_succ]
    · have e : mulInvPerm N a 0 w x = x := by unfold mulInvPerm; rw [ite_f hx]
      rw [e, ite_f hx, ite_f hx]

theorem mulInvPerm_eq_powInv {N a w : Nat} (hNw : N ≤ 2 ^ w) (j : Nat) :
    mulInvPerm N a j w = powInv (mulInvPerm N a 0 w) (2 ^ j) := by
  funext x
  rw [powInv_mulInv hNw, ← Nat.pow_mul]
  rfl

theorem coprime_pred_self {o : Nat} (ho : 1 ≤ o) : Nat.Coprime o (o - 1) := by
  have h1 : Nat.gcd o (o - 1) ∣ o := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd o (o - 1) ∣ o - 1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd o (o - 1) ∣ o - (o - 1) := Nat.dvd_sub h1 h2
  rw [show o - (o - 1) = 1 by omega] at h3
  exact Nat.dvd_one.mp h3

/-- `a · a^(ord - 1) ≡ 1`. -/
theorem mul_inv_mod {N a : Nat} (hN : 2 ≤ N) (hcop : Nat.Coprime a N) (z : Nat) :
    (a * (a ^ (ord a N - 1) * z)) % N = z % N := by
  obtain ⟨o1, _, o3, _⟩ := ord_spec hN hcop
  rw [← Nat.mul_assoc, ← Nat.pow_succ', Nat.succ_eq_add_one, show ord a N - 1 + 1 = ord a N by omega, Nat.mul_mod,
    o3, Nat.one_mul, Nat.mod_mod]

theorem mulInvPerm_inj {N a w : Nat} (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w) (hcop : Nat.Coprime a N) :
    ∀ x y : Bits w, mulInvPerm N a 0 w x = mulInvPerm N a 0 w y → x = y := by
  intro x y h
  have hN0 : 0 < N := by omega
  unfold mulInvPerm at h
  simp only [Nat.pow_zero, Nat.mul_one] at h
  by_cases hx : bitsNat x < N <;> by_cases hy : bitsNat y < N
  · rw [ite_t hx, ite_t hy] at h
    have hb := congrArg bitsNat h
    rw [bitsNat_natBits w _ (by have := Nat.mod_lt (a ^ (ord a N - 1) * bitsNat x) hN0; omega),
      bitsNat_natBits w _ (by have := Nat.mod_lt (a ^ (ord a N - 1) * bitsNat y) hN0; omega)] at hb
    have := congrArg (fun z => (a * z) % N) hb
    simp only [Nat.mul_mod_mod, mul_inv_mod hN hcop, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hy] at this
    rw [← natBits_bitsNat x, ← natBits_bitsNat y, this]
  · rw [ite_t hx, ite_f hy] at h
    have hb := congrArg bitsNat h
    rw [bitsNat_natBits w _ (by have := Nat.mod_lt (a ^ (ord a N - 1) * bitsNat x) hN0; omega)] at hb
    have := Nat.mod_lt (a ^ (ord a N - 1) * bitsNat x) hN0
    omega
  · rw [ite_f hx, ite_t hy] at h
    have hb := congrArg bitsNat h
    rw [bitsNat_natBits w _ (by have := Nat.mod_lt (a ^ (ord a N - 1) * bitsNat y) hN0; omega)] at hb
    have := Nat.mod_lt (a ^ (ord a N - 1) * bitsNat y) hN0
    omega
  · rw [ite_f hx, ite_f hy] at h; exact h

theorem mulInv_orbit {N a w : Nat} (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w) (k : Nat) :
    Nat.repeat (mulInvPerm N a 0 w) k (natBits w 1) =
      natBits w ((a ^ (ord a N - 1)) ^ k % N) := by
  rw [repeat_eq_powInv, powInv_mulInv hNw, bitsNat_natBits w 1 (by omega), ite_t (by omega : 1 < N),
    Nat.mul_one]

theorem mulInv_order {N a w : Nat} (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w) (hcop : Nat.Coprime a N) :
    (∀ k, 0 < k → k < ord a N → Nat.repeat (mulInvPerm N a 0 w) k (natBits w 1) ≠ natBits w 1) ∧
      Nat.repeat (mulInvPerm N a 0 w) (ord a N) (natBits w 1) = natBits w 1 := by
  obtain ⟨o1, _, _, _⟩ := ord_spec hN hcop
  have hN0 : 0 < N := by omega
  constructor
  · intro k hk0 hk h
    rw [mulInv_orbit hN hNw] at h
    have hb := congrArg bitsNat h
    rw [bitsNat_natBits w _ (by have := Nat.mod_lt ((a ^ (ord a N - 1)) ^ k) hN0; omega),
      bitsNat_natBits w 1 (by omega), ← Nat.pow_mul,
      pow_mod_eq_one_iff_ord_dvd hN hcop] at hb
    have := (coprime_pred_self o1).dvd_of_dvd_mul_left hb
    have := Nat.le_of_dvd hk0 this
    omega
  · rw [mulInv_orbit hN hNw, ← Nat.pow_mul,
      (pow_mod_eq_one_iff_ord_dvd hN hcop _).mpr ⟨ord a N - 1, Nat.mul_comm _ _⟩]

theorem mem_kitBlocks : ∀ (j₀ L : Nat) (p : Nat × Bool), p ∈ kitBlocks j₀ L → ∃ j, p.1 = 2 ^ j
  | _, 0, p, h => by simp [kitBlocks] at h
  | j₀, L + 1, p, h => by
    simp only [kitBlocks, List.mem_cons] at h
    rcases h with h | h | h
    · exact ⟨j₀, by rw [h]⟩
    · exact ⟨j₀, by rw [h]⟩
    · exact mem_kitBlocks (j₀ + 1) L p h

theorem mem_kitBlocks_level : ∀ (j₀ L : Nat) (p : Nat × Bool), p ∈ kitBlocks j₀ L →
    ∃ j, p.1 = 2 ^ j ∧ j₀ ≤ j ∧ j < j₀ + L
  | _, 0, p, h => by simp [kitBlocks] at h
  | j₀, L + 1, p, h => by
    simp only [kitBlocks, List.mem_cons] at h
    rcases h with h | h | h
    · exact ⟨j₀, by rw [h]; exact ⟨rfl, Nat.le_refl _, by omega⟩⟩
    · exact ⟨j₀, by rw [h]; exact ⟨rfl, Nat.le_refl _, by omega⟩⟩
    · obtain ⟨j, hj, hlo, hhi⟩ := mem_kitBlocks_level (j₀ + 1) L p h
      exact ⟨j, hj, by omega, by omega⟩

theorem mem_schedTs (S : Nat) : ∀ (bl : List (Nat × Bool)) (p : Nat × Bool),
    p ∈ schedTs S bl → p ∈ bl
  | [], p, h => by simp [schedTs] at h
  | t :: bl, p, h => by
    simp only [schedTs, List.mem_append, List.mem_replicate] at h
    rcases h with ⟨_, h⟩ | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_schedTs S bl p h)

end Concrete

section ConcreteRun
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **Stage 3 single run for modular multiplication (proved, relative to ANY exact
    controlled-`U_a^{2^j}` circuits).**  Data width `w` with `N ≤ 2^w`, base `a` a good base,
    `ctrlU a j` ANY gate lists with `ImplementsCtrl (ctrlU a j) (mulInvPerm N a j w)`.
    The circuit `buildK (fun k => ctrlU a (log₂ k)) (kitSched S L)` on `|1⟩` then satisfies:
    (i) `Pr[KitSuccess] ≥ (5/6) · #{0 < s < r, gcd(s, r) = 1} / r` with `r = ord a N`, and
    (ii) on EVERY outcome string in `KitSuccess`, the decoder on the measured counts
    recovers a convergent of `s/r` and `gcd(a^(r/2) - 1, N)` is a nontrivial factor of `N`. -/
theorem stage3_single_run (T : TrigModel F) {N a w : Nat} (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w)
    (hg : IsGoodBase N a) (ctrlU : Nat → Nat → List (QGate (w + 1)))
    (hU : ∀ j, ImplementsCtrl (ctrlU a j) (mulInvPerm N a j w))
    (S μ : Nat) (hL : 24 * numLevels N ≤ 2 ^ μ) (hS : 256 * μ ≤ S) :
    (5 / 6 : F) * ((1 / (ord a N : F)) *
        fsum (fun s => (ind (0 < s ∧ Nat.gcd s (ord a N) = 1) : F)) (ord a N)) ≤
      ssum (kitSched S (numLevels N)).length (fun os =>
        ((branchWeightK (kitSched S (numLevels N)).length os
            (evalQGates (buildK (fun k => ctrlU a (Nat.log2 k)) (kitSched S (numLevels N)))
              (inputK (kitSched S (numLevels N)).length (CState.basis (natBits w 1)))) : Nat) : F) /
          (((2 ^ (evalQGates (buildK (fun k => ctrlU a (Nat.log2 k)) (kitSched S (numLevels N)))
              (inputK (kitSched S (numLevels N)).length
                (CState.basis (natBits w 1)))).hadamards : Nat)) : F) *
        ind (KitSuccess T (ord a N) S (numLevels N) os)) ∧
    ∀ os, KitSuccess T (ord a N) S (numLevels N) os →
      ∃ s p q : Nat, 0 < s ∧ s < ord a N ∧ Nat.gcd s (ord a N) = 1 ∧ 0 < q ∧ p < q ∧
        (p : Rat) / q = decode (numLevels N) (estsOf S (numLevels N) os) -
          (decode (numLevels N) (estsOf S (numLevels N) os)).floor ∧
        IsConvergent p q s (ord a N) ∧
        (2 ≤ Nat.gcd (a ^ (ord a N / 2) - 1) N ∧ Nat.gcd (a ^ (ord a N / 2) - 1) N < N ∧
          Nat.gcd (a ^ (ord a N / 2) - 1) N ∣ N) := by
  have hcop : Nat.Coprime a N := hg.1
  obtain ⟨o1, _, _, _⟩ := ord_spec hN hcop
  have hS0 : 0 < S := by
    have : 1 ≤ μ := by
      apply Classical.byContradiction; intro h0
      have : μ = 0 := by omega
      subst this; unfold numLevels at hL; simp at hL; omega
    omega
  have hord := mulInv_order hN hNw hcop
  refine ⟨kitaev_single_run_56 T (fun k => ctrlU a (Nat.log2 k)) (mulInvPerm N a 0 w)
    (natBits w 1) (ord a N) (mulInvPerm_inj hN hNw hcop) o1 hord.1 hord.2 S (numLevels N) μ hL hS
    (fun p hp => ?_), fun os h => kitSuccess_factor T hN hg S hS0 os h⟩
  obtain ⟨j, hj⟩ := mem_kitBlocks 0 _ p (mem_schedTs S _ p hp)
  show ImplementsCtrl (ctrlU a (Nat.log2 p.1)) (powInv (mulInvPerm N a 0 w) p.1)
  rw [hj, Nat.log2_two_pow, ← mulInvPerm_eq_powInv hNw]
  exact hU j

end ConcreteRun

section Degenerate
open Classical in
noncomputable def trivFactor (N : Nat) : Nat :=
  if h : ∃ d, 2 ≤ d ∧ d < N ∧ d ∣ N then Classical.choose h else 0

def trivCircuit : QuantumCircuit 0 := ⟨1, [QGate.x ⟨0, by omega⟩], ⟨0, by omega⟩⟩

theorem trivCircuit_accepts : accepts (runQuantum trivCircuit .nil) trivCircuit.output := by
  show 3 * acceptWeight _ _ ≥ 2 * 2 ^ 0
  unfold acceptWeight runQuantum trivCircuit evalQGates
  simp [sumOver, applyQGate, basisState, Bits.flip, Bits.padZeros]
  decide

theorem trivFactor_spec {N m n : Nat} (hN : N = m * n) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    2 ≤ trivFactor N ∧ trivFactor N < N ∧ trivFactor N ∣ N := by
  have hlt : m < N := by
    subst hN; exact Nat.lt_of_lt_of_le (by omega : m < m * 3) (Nat.mul_le_mul_left m hn)
  have hex : ∃ d, 2 ≤ d ∧ d < N ∧ d ∣ N := ⟨m, by omega, hlt, ⟨n, hN⟩⟩
  unfold trivFactor
  split
  · exact Classical.choose_spec ‹_›
  · exact absurd hex ‹_›

theorem stage3ClosureOpen_degenerate : Stage3ClosureOpen :=
  ⟨fun _ _ _ => trivCircuit, fun N _ _ _ => trivFactor N,
    fun _ _ _ _ hN hm hn _ _ _ _ _ => ⟨trivCircuit_accepts, fun _ _ _ => trivFactor_spec hN hm hn⟩⟩


end Degenerate

/-! ### Amplification arithmetic and the residual OPEN statements -/

section Amplify
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **Amplification arithmetic (proved).**  If one run succeeds with probability `≥ x` and
    `n x ≥ 2`, then `n` independent runs ALL fail with probability `(1 - x)^n ≤ 1/3`
    (via `(1 - x)^n (1 + x)^n = (1 - x²)^n ≤ 1` and Bernoulli `(1 + x)^n ≥ 1 + n x`). -/
theorem amplify_arith {x : F} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : Nat) (hn : 2 ≤ (n : F) * x) :
    3 * (1 - x) ^ n ≤ 1 := by
  have hb := bernoulli_ge hx0 n
  have hsq0 : 0 ≤ 1 - x * x := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hx1 hx0; grind
  have hsq : (1 - x * x) ^ n ≤ 1 ^ n := hpow_le_pow hsq0 (by
    have := OrderedRing.mul_nonneg hx0 hx0; grind) n
  rw [hone_pow, show 1 - x * x = (1 - x) * (1 + x) by grind, hmul_pow] at hsq
  have hp0 : 0 ≤ (1 - x) ^ n := hpow_nonneg (by grind) n
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hb hp0
  have h3 : 3 ≤ 1 + (n : F) * x := by grind
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left h3 hp0
  grind

end Amplify

/-- CLOSED by `coprime_density` (`CoprimeDensity.lean`).  Formerly OPEN (number theory,
    Stage 3 residual R1).  `φ(r) ≥ r / (log₂ r + 1)`, counted as the
    eigen-indices `0 < s < r` coprime to `r` (true: `φ(r)/r = ∏_{p ∣ r} (1 - 1/p) ≥ 1/(ω(r)+1)`
    and `ω(r) ≤ log₂ r`).  With `stage3_single_run` it makes one run succeed with probability
    `≥ (5/6)/(log₂ N + 1)`, so `K = 3 (log₂ N + 1)` independent runs reach `2/3`
    (`amplify_arith`).  (This is an `Ω(1/log r)` floor, not a constant one.) -/
def CoprimeDensityOpen : Prop :=
  ∀ r : Nat, 2 ≤ r →
    r ≤ (Nat.log2 r + 1) *
      ((List.range r).filter (fun s => decide (0 < s ∧ Nat.gcd s r = 1))).length

/-- Sum over `K` outcome strings of length `n` each. -/
def kssum {F : Type} [Field F] (n : Nat) : Nat → (List (List Bool) → F) → F
  | 0, g => g []
  | K + 1, g => ssum n (fun os => kssum n K (fun oss => g (os :: oss)))

/-- The outcome law of one `stage3_single_run` circuit (normalised branch weight). -/
noncomputable def runLaw {F : Type} [Field F] (N a w S : Nat)
    (ctrlU : Nat → Nat → List (QGate (w + 1))) (os : List Bool) : F :=
  letI := Semiring.natCast (α := F)
  ((branchWeightK (kitSched S (numLevels N)).length os
      (evalQGates (buildK (fun k => ctrlU a (Nat.log2 k)) (kitSched S (numLevels N)))
        (inputK (kitSched S (numLevels N)).length (CState.basis (natBits w 1)))) : Nat) : F) /
    (((2 ^ (evalQGates (buildK (fun k => ctrlU a (Nat.log2 k)) (kitSched S (numLevels N)))
        (inputK (kitSched S (numLevels N)).length
          (CState.basis (natBits w 1)))).hadamards : Nat)) : F)

/-- CLOSED by `stage3_amplified` (`Stage3Amplified.lean`).  Formerly OPEN (Stage 3
    residual R2, distribution level).  `K ≤ 3 (log₂ N + 1)` INDEPENDENT runs of
    the `stage3_single_run` circuit (product law over `K` outcome strings) contain at least one
    successful run with probability `≥ 2/3`.  Remaining proof obligations: `CoprimeDensityOpen`;
    total mass `Σ_os runLaw = 1`; the product/complement algebra over `kssum`; then
    `amplify_arith`.  (Realising the `K` runs as ONE circuit on `K` fresh data registers, the
    reversible post-processing that sets an output bit, random base selection, uniformity
    in `N`, and the concrete mod-exp `ctrlU` are further, Stage 4 items.) -/
def Stage3AmplifiedOpen : Prop :=
  ∀ (F : Type) [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
    [OrderedRing F] (T : TrigModel F) (N a w : Nat), 2 ≤ N → N ≤ 2 ^ w → IsGoodBase N a →
    ∀ ctrlU : Nat → Nat → List (QGate (w + 1)),
      (∀ j, ImplementsCtrl (ctrlU a j) (mulInvPerm N a j w)) →
      ∃ S K : Nat, K ≤ 3 * (Nat.log2 N + 1) ∧ S ≤ 256 * (Nat.log2 (24 * numLevels N) + 1) ∧
        (2 / 3 : F) ≤ kssum (kitSched S (numLevels N)).length K (fun oss =>
          (oss.map (runLaw (F := F) N a w S ctrlU)).foldl (· * ·) 1 *
            ind (∃ os ∈ oss, KitSuccess T (ord a N) S (numLevels N) os))

end Kitaev
end PvsBQP
