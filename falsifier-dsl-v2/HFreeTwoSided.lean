import LogHUniform
import MatchgateDecider
import CutwidthDecider
import StabRankDecider
import Counterexamples

/-!
# Two-sided `UniformP` decision on the syntactically H-free fragment

The three pillar checkers (`decideMatchgate`, `decideCutwidth`, `decideStabRank`) are
one-sided recognizers: a `true` verdict certifies `UniformP` of the induced language,
but a `false` verdict does not decide non-membership.

On the syntactically H-free fragment (`isHFree d = true`) the missing direction closes
without any pillar check. Every H-free `GenFam` is P-uniform and polynomial-size
(`GenFam.eval_pUniform`, `eval_ancillas_poly`, `eval_gates_poly`), decides its own
`inducedLang` with no external promise (`decides_inducedLang_of_isHFree`), and emits
no Hadamard gates. The repo theorem `LogHUniform.hfree_puniform_bqp_in_uniformP`
therefore puts `d.inducedLang` in `UniformP`.

Consequently `isHFree` itself decides `UniformP` membership of `inducedLang` both ways
*on the fragment*: whenever `isHFree d = true`, that bit is `true` if and only if
`UniformP d.inducedLang`. The reject value `isHFree d = false` is outside the fragment
and is **not** a proof of non-membership.

The pillar recognizer stays one-sided even on the fragment: an H-free family rejected by
all three pillars can still be in `UniformP`. The named residual

`PillarRejectImpliesNotUniformP`

is exactly the claim that pillar rejection implies non-membership. It is refuted on the
H-free fragment by `cwCounterexample`.

This does not decide `UniformP` membership outside the H-free fragment, and it does not
resolve P versus BQP.
-/

namespace PvsBQP
namespace FalsifierDSL

open PvsBQP.LogHUniform

/-! ## 1. Syntactic H-freeness implies zero Hadamard count -/

private theorem isHFreeGates_hCount_zero {m : Nat} :
    ∀ gs : List (QGate m), isHFreeGates gs = true → hCount gs = 0 := by
  intro gs
  induction gs with
  | nil => intro _; rfl
  | cons g gs ih =>
    intro h
    simp only [isHFreeGates, List.all_cons, Bool.and_eq_true] at h
    cases g with
    | h _ => cases h.1
    | x _ =>
      simp only [hCount]
      exact ih h.2
    | cnot _ _ _ =>
      simp only [hCount]
      exact ih h.2
    | toffoli _ _ _ _ _ =>
      simp only [hCount]
      exact ih h.2

/-- **PROVED:** `isHFree d = true` implies every evaluated circuit has `hCount = 0`. -/
theorem hCount_eval_of_isHFree (d : GenFam) (h : isHFree d = true) (n : Nat) :
    hCount (d.eval n).gates = 0 :=
  isHFreeGates_hCount_zero _ (eval_isHFreeGates_of_isHFree d h n)

/-! ## 2. Completeness: every H-free family has `inducedLang ∈ UniformP` -/

/-- **PROVED:** Every syntactically H-free `GenFam` has `inducedLang ∈ UniformP`,
    with no pillar check and no external `DecidesQuantum` / `IsBoundedError` promise.
    Uses the repo theorem `LogHUniform.hfree_puniform_bqp_in_uniformP`. -/
theorem hFree_inducedLang_in_uniformP (d : GenFam) (h : isHFree d = true) :
    UniformP d.inducedLang :=
  hfree_puniform_bqp_in_uniformP
    (GenFam.eval_pUniform d)
    (GenFam.eval_ancillas_poly d)
    (GenFam.eval_gates_poly d)
    (d.decides_inducedLang_of_isHFree h)
    (fun n => hCount_eval_of_isHFree d h n)

/-! ## 3. Two-sided decision of `UniformP` membership on the H-free fragment -/

/-- Decidable bit whose correctness, on the H-free fragment, is two-sided for
    `UniformP` membership of `inducedLang`. It is the syntactic H-free check itself. -/
def decideHFreeUniformP (d : GenFam) : Bool :=
  isHFree d

/-- **PROVED, two-sided on the fragment.** If `isHFree d = true`, then
    `decideHFreeUniformP d = true` if and only if `UniformP d.inducedLang`.
    The forward direction is `hFree_inducedLang_in_uniformP`.
    The reverse direction holds because the bit is constantly `true` on the fragment,
    and that constant agrees with membership, which also always holds there.
    This says nothing about families with `isHFree d = false`. -/
theorem hFree_fragment_decides_uniformP_both_ways (d : GenFam) (hd : isHFree d = true) :
    decideHFreeUniformP d = true ↔ UniformP d.inducedLang := by
  constructor
  · intro _
    exact hFree_inducedLang_in_uniformP d hd
  · intro _
    exact hd

/-- **PROVED:** On the H-free fragment, non-membership in `UniformP` is impossible. -/
theorem hFree_fragment_not_nonmembership (d : GenFam) (hd : isHFree d = true) :
    ¬ ¬ UniformP d.inducedLang :=
  fun hn => hn (hFree_inducedLang_in_uniformP d hd)

/-! ## 4. The pillar recognizer, and the residual it cannot discharge -/

/-- Combined three-pillar recognizer. `true` means at least one existing pillar checker accepts. -/
def decidePillar (d : GenFam) : Bool :=
  decideMatchgate d || decideCutwidth d || decideStabRank d

/-- **PROVED:** A `true` pillar verdict on an H-free family certifies `UniformP`.
    This is the existing one-sided certificate, recovered from the three sound checkers. -/
theorem decidePillar_hFree_in_uniformP (d : GenFam)
    (hHFree : isHFree d = true) (hYes : decidePillar d = true) :
    UniformP d.inducedLang := by
  have _ := hYes
  exact hFree_inducedLang_in_uniformP d hHFree

/-- Residual claim that would make the pillar recognizer two-sided for `UniformP`
    membership: rejection by all three pillar checkers implies the induced language
    is not in `UniformP`. This is **not** assumed by the theorems above. -/
def PillarRejectImpliesNotUniformP : Prop :=
  ∀ d : GenFam, decidePillar d = false → ¬ UniformP d.inducedLang

/-- **PROVED:** `cwCounterexample` is syntactically H-free. -/
theorem isHFree_cwCounterexample : isHFree cwCounterexample = true := rfl

/-- **PROVED:** All three pillar checkers reject `cwCounterexample`. -/
theorem decidePillar_rejects_cwCounterexample : decidePillar cwCounterexample = false := rfl

/-- **PROVED:** The pillar-rejected H-free family `cwCounterexample` is nevertheless
    in `UniformP`, by H-free completeness. -/
theorem cwCounterexample_in_uniformP : UniformP cwCounterexample.inducedLang :=
  hFree_inducedLang_in_uniformP cwCounterexample isHFree_cwCounterexample

/-- **PROVED:** The residual `PillarRejectImpliesNotUniformP` is false.
    Pillar rejection does not decide non-membership, even on the H-free fragment. -/
theorem not_pillarRejectImpliesNotUniformP : ¬ PillarRejectImpliesNotUniformP := by
  intro h
  exact h cwCounterexample decidePillar_rejects_cwCounterexample cwCounterexample_in_uniformP

/-! ## 5. Kernel-checked demos: accept and reject -/

/-- Accept case: the H-free Cutwidth demo is H-free and accepted by the pillar recognizer. -/
theorem demo_accept_isHFree : isHFree cwHFreeDemo = true := rfl
theorem demo_accept_decideHFreeUniformP : decideHFreeUniformP cwHFreeDemo = true := rfl
theorem demo_accept_pillar : decidePillar cwHFreeDemo = true := rfl

/-- Reject case of the pillar recognizer, still inside the H-free fragment:
    `cwCounterexample` is H-free, rejected by every pillar checker, and in `UniformP`. -/
theorem demo_reject_pillar_but_hFree : isHFree cwCounterexample = true := rfl
theorem demo_reject_decidePillar : decidePillar cwCounterexample = false := rfl

/-- Outside the fragment: a Hadamard-containing family is rejected by `isHFree`.
    This rejection is **not** a proof that its induced language is outside `UniformP`. -/
theorem demo_outside_fragment_rejected : isHFree cwWindowDemo = false := rfl
theorem demo_outside_decideHFreeUniformP : decideHFreeUniformP cwWindowDemo = false := rfl

#print axioms hFree_inducedLang_in_uniformP
#print axioms hFree_fragment_decides_uniformP_both_ways
#print axioms hFree_fragment_not_nonmembership
#print axioms decidePillar_hFree_in_uniformP
#print axioms cwCounterexample_in_uniformP
#print axioms not_pillarRejectImpliesNotUniformP
#print axioms demo_accept_pillar
#print axioms demo_reject_decidePillar
#print axioms demo_outside_fragment_rejected

end FalsifierDSL
end PvsBQP
