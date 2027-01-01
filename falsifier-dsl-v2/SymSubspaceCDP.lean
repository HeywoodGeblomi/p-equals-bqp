import SymSubspaceDecider
import LogHUniform

/-!
**Deprecated (wired to `main`):** Standalone duplicate pillar decider; bridged and
subsumed by `MainPillarCDPS.lean` (which wires `CDPS` directly onto `main`'s 8
`BenchmarkSuite.*CDP` checkers in `PvsBQP.PillarDSL`). Retained without deletion for
backward compatibility of the `GenFam` syntactic helpers and zero-promise compilers.

# Symmetric-Subspace pillar: two-sided decision on the canonical `symSeq` fragment

`decideSymSubspace` was a one-sided recognizer. This file closes its reject side on a
precisely stated fragment and says exactly what the reject side decides.

**Fragment.** `IsCanonicalSymSeqFamily d`: every block of `d` is a `.symSeq` block.

**What is decided both ways on the fragment.** The *canonical symmetric presentation*
property `CanonicalSymPresentation d`: at every input length `n`, the symmetric
operations literally written in `d`'s `.symSeq` blocks are valid at width
`n + ancillas n`. On the fragment,

  `decideSymSubspace d = true ↔ CanonicalSymPresentation d`.

So a `false` verdict on the fragment means exactly: some written symmetric operation is
invalid at some input length (all-triples CCZ below 3 wires, or any other symmetric
operation below 2 wires).

**What is NOT decided.** The reject side does not decide `¬ IsSymSubspaceFamily d.eval`,
and it does not decide `¬ UniformP d.inducedLang`.
* `symSubspaceTooNarrow` is on the fragment, rejected, yet its evaluated family *is* a
  symmetric-subspace family (at width 2 the all-triples CCZ emits no gates, and from
  width 3 on it is valid).
* `symWidthOneX` is on the fragment, rejected, yet its induced language is in `UniformP`
  (it is H-free, so the repository's H-free simulation applies).

This is structural completeness for the canonical presentation, not full `UniformP`
non-membership. Nothing here resolves P versus BQP.
-/

namespace PvsBQP
namespace FalsifierDSL

open PvsBQP.SymSubspaceCore
open PvsBQP.SymSubspaceUniform

/-! ## 1. The fragment and the canonical presentation property -/

/-- Boolean test: is this block a canonical `.symSeq` block? -/
def GenBlock.isSymSeq : GenBlock → Bool
  | .symSeq _ => true
  | _ => false

/-- Decidable test for the canonical `symSeq`-only fragment. -/
def isCanonicalSymSeqFamily (d : GenFam) : Bool :=
  d.blocks.all GenBlock.isSymSeq

/-- **The fragment:** families whose generator blocks are all `.symSeq` blocks. -/
def IsCanonicalSymSeqFamily (d : GenFam) : Prop :=
  ∀ b ∈ d.blocks, ∃ ops, b = .symSeq ops

instance (d : GenFam) : Decidable (IsCanonicalSymSeqFamily d) :=
  decidable_of_iff (isCanonicalSymSeqFamily d = true) <| by
    unfold isCanonicalSymSeqFamily
    rw [List.all_eq_true]
    constructor
    · intro h b hb
      have hb' := h b hb
      cases b <;> simp [GenBlock.isSymSeq] at hb'
      case symSeq ops => exact ⟨ops, rfl⟩
    · intro h b hb
      obtain ⟨ops, rfl⟩ := h b hb
      rfl

/-- **Canonical symmetric presentation.** At every input length, the symmetric
    operations written in `d` are valid at the total width of that length.
    (For blocks other than `.symSeq`, `GenBlock.symOps` contributes nothing, so this
    property is only meaningful together with the fragment hypothesis.) -/
def CanonicalSymPresentation (d : GenFam) : Prop :=
  ∀ n, ValidSymOps (n + d.actualAncillas n)
    (d.blocks.flatMap (GenBlock.symOps (n + d.actualAncillas n)))

/-! ## 2. Two-sided decision of the canonical presentation on the fragment -/

/-- **PROVED, two-sided on the fragment.** On canonical `symSeq`-only families,
    `decideSymSubspace` accepts if and only if the written symmetric operations form a
    valid canonical symmetric presentation at every input length.

    Forward: an accept certifies the canonical presentation (and hence
    `IsSymSubspaceFamily`, see `decideSymSubspace_sound`).
    Reverse: if the canonical presentation holds, the checker accepts.
    Contrapositively, a reject on the fragment means some written symmetric operation
    is invalid at some input length. It does **not** mean the evaluated family fails to
    be a symmetric-subspace family (see `symSubspace_reject_not_structural_nonmembership`). -/
theorem decideSymSubspace_iff_canonicalPresentation (d : GenFam)
    (hs : IsCanonicalSymSeqFamily d) :
    decideSymSubspace d = true ↔ CanonicalSymPresentation d :=
  decideSymSubspace_iff_canonical d hs

/-- An accepted family is on the fragment: every non-`.symSeq` block is rejected. -/
theorem canonical_of_decideSymSubspace (d : GenFam) (h : decideSymSubspace d = true) :
    IsCanonicalSymSeqFamily d := by
  intro b hb
  have hbb := List.all_eq_true.mp h b hb
  cases b <;> try simp [isSymSubspaceBlock] at hbb
  case symSeq ops => exact ⟨ops, rfl⟩

/-- **PROVED, two-sided with no fragment hypothesis.** The checker accepts exactly the
    families that are on the canonical `symSeq` fragment and have a valid canonical
    symmetric presentation. -/
theorem decideSymSubspace_iff_fragment_and_canonicalPresentation (d : GenFam) :
    decideSymSubspace d = true ↔
      IsCanonicalSymSeqFamily d ∧ CanonicalSymPresentation d := by
  constructor
  · intro h
    have hs := canonical_of_decideSymSubspace d h
    exact ⟨hs, (decideSymSubspace_iff_canonicalPresentation d hs).mp h⟩
  · rintro ⟨hs, hc⟩
    exact (decideSymSubspace_iff_canonicalPresentation d hs).mpr hc

/-- On the fragment, a valid canonical presentation certifies semantic
    symmetric-subspace membership. -/
theorem canonicalPresentation_isSymSubspaceFamily (d : GenFam)
    (hs : IsCanonicalSymSeqFamily d) (hc : CanonicalSymPresentation d) :
    IsSymSubspaceFamily d.eval :=
  decideSymSubspace_sound d ((decideSymSubspace_iff_canonicalPresentation d hs).mpr hc)

/-! ## 3. The reject side does not decide structural non-membership -/

private theorem tooNarrow_anc (n : Nat) : symSubspaceTooNarrow.actualAncillas n = 2 := by
  simp [GenFam.actualAncillas, symSubspaceTooNarrow, PolySpec.eval]

/-- The evaluated circuit of `symSubspaceTooNarrow`, with its ancilla count exposed. -/
private def tooNarrowShape (n a : Nat) (ha : 0 < n + a) : QuantumCircuit n :=
  { ancillas := a
    gates := symSubspaceTooNarrow.blocks.flatMap (GenBlock.emit (m := n + a) n)
    output :=
      if h : symSubspaceTooNarrow.outputExpr.eval (n + a) 0 < n + a then
        ⟨symSubspaceTooNarrow.outputExpr.eval (n + a) 0, h⟩
      else ⟨0, ha⟩ }

private theorem tooNarrowShape_congr (n a b : Nat) (ha : 0 < n + a)
    (hb : 0 < n + b) (hab : a = b) :
    tooNarrowShape n a ha = tooNarrowShape n b hb := by
  subst hab
  rfl

private theorem tooNarrow_eval_shape (n : Nat) (hpos : 0 < n + 2) :
    symSubspaceTooNarrow.eval n = tooNarrowShape n 2 hpos := by
  change tooNarrowShape n (symSubspaceTooNarrow.actualAncillas n)
    (symSubspaceTooNarrow.actualAncillas_pos n) = _
  exact tooNarrowShape_congr n _ 2 _ hpos (tooNarrow_anc n)

/-- `symSubspaceTooNarrow` is on the canonical `symSeq` fragment. -/
theorem tooNarrow_canonical : IsCanonicalSymSeqFamily symSubspaceTooNarrow := by
  intro b hb
  simp [symSubspaceTooNarrow] at hb
  subst hb
  exact ⟨[.symAllCCZ], rfl⟩

/-- **PROVED:** the rejected too-narrow family is nevertheless a symmetric-subspace family.
    At width 2 its all-triples CCZ emits no gates (the empty operation list witnesses the
    circuit); at every width ≥ 3 the written CCZ is itself valid. -/
theorem tooNarrow_isSymSubspaceFamily : IsSymSubspaceFamily symSubspaceTooNarrow.eval := by
  intro n
  show SymSubspaceCore.IsSymSubspaceCircuit (symSubspaceTooNarrow.eval n)
  have hpos : 0 < n + 2 := by omega
  rw [tooNarrow_eval_shape n hpos]
  show ∃ ops : List (SymOp (n + 2)),
    (tooNarrowShape n 2 hpos).gates = opsGates ops ∧ ValidSymOps (n + 2) ops
  have hccz : (tooNarrowShape n 2 hpos).gates = (SymOp.symAllCCZ (m := n + 2)).gates := by
    simp [tooNarrowShape, symSubspaceTooNarrow, GenBlock.emit, SymGen.emit]
  rw [hccz]
  cases n with
  | zero =>
    refine ⟨[], ?_, ?_⟩
    · simp [SymOp.gates, List.finRange, orderedTriples, orderedPairs, opsGates]
      rfl
    · intro op hop
      simp at hop
  | succ k =>
    refine ⟨[.symAllCCZ], ?_, ?_⟩
    · simp [opsGates]; rfl
    · intro op hop
      simp at hop
      subst hop
      show 3 ≤ k + 1 + 2
      omega

/-- The residual claim "a symmetric-subspace reject on the fragment is not a
    symmetric-subspace family". -/
def SymRejectImpliesNotSymSubspaceFamily : Prop :=
  ∀ d : GenFam, IsCanonicalSymSeqFamily d → decideSymSubspace d = false →
    ¬ IsSymSubspaceFamily d.eval

/-- **PROVED:** that residual is false. `symSubspaceTooNarrow` is on the fragment,
    rejected, and a symmetric-subspace family. -/
theorem symSubspace_reject_not_structural_nonmembership :
    ¬ SymRejectImpliesNotSymSubspaceFamily := by
  intro h
  exact h symSubspaceTooNarrow tooNarrow_canonical
    decideSymSubspace_rejects_tooNarrow tooNarrow_isSymSubspaceFamily

/-! ## 4. The reject side does not decide `UniformP` non-membership -/

/-- One wire at input length zero, carrying a single global X. -/
def symWidthOneX : GenFam where
  ancSpec := { coeff := 0, degree := 0, minConst := 1 }
  outputExpr := .const 0
  globalWires := []
  blocks := [.symSeq [.symAllX]]

theorem symWidthOneX_canonical : IsCanonicalSymSeqFamily symWidthOneX := by
  intro b hb
  simp [symWidthOneX] at hb
  subst hb
  exact ⟨[.symAllX], rfl⟩

theorem decideSymSubspace_rejects_widthOneX :
    decideSymSubspace symWidthOneX = false := rfl

private theorem widthOneX_anc (n : Nat) : symWidthOneX.actualAncillas n = 1 := by
  simp [GenFam.actualAncillas, symWidthOneX, PolySpec.eval]

private def widthOneXShape (n a : Nat) (ha : 0 < n + a) : QuantumCircuit n :=
  { ancillas := a
    gates := symWidthOneX.blocks.flatMap (GenBlock.emit (m := n + a) n)
    output :=
      if h : symWidthOneX.outputExpr.eval (n + a) 0 < n + a then
        ⟨symWidthOneX.outputExpr.eval (n + a) 0, h⟩
      else ⟨0, ha⟩ }

private theorem widthOneXShape_congr (n a b : Nat) (ha : 0 < n + a)
    (hb : 0 < n + b) (hab : a = b) :
    widthOneXShape n a ha = widthOneXShape n b hb := by
  subst hab
  rfl

private theorem widthOneX_eval_shape (n : Nat) (hpos : 0 < n + 1) :
    symWidthOneX.eval n = widthOneXShape n 1 hpos := by
  change widthOneXShape n (symWidthOneX.actualAncillas n)
    (symWidthOneX.actualAncillas_pos n) = _
  exact widthOneXShape_congr n _ 1 _ hpos (widthOneX_anc n)

private theorem widthOneX_shape_gates (n : Nat) (hpos : 0 < n + 1) :
    (widthOneXShape n 1 hpos).gates = (List.finRange (n + 1)).map QGate.x := by
  simp [widthOneXShape, symWidthOneX, GenBlock.emit, SymGen.emit, SymOp.gates]

private theorem hCount_map_x {m : Nat} (l : List (Fin m)) :
    hCount (l.map QGate.x) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hCount, ih]

private theorem isHFreeGates_map_x {m : Nat} (l : List (Fin m)) :
    isHFreeGates (l.map QGate.x) = true := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [isHFreeGates]

theorem widthOneX_hCount (n : Nat) : hCount (symWidthOneX.eval n).gates = 0 := by
  have hpos : 0 < n + 1 := by omega
  rw [widthOneX_eval_shape n hpos, widthOneX_shape_gates]
  exact hCount_map_x _

theorem widthOneX_boundedError : IsBoundedError symWidthOneX.eval := by
  intro x
  have hpos : 0 < x.length + 1 := by omega
  rw [widthOneX_eval_shape x.length hpos]
  apply boundedError_of_hFree
  rw [widthOneX_shape_gates]
  exact isHFreeGates_map_x _

/-- **PROVED:** the rejected width-one global-X family has induced language in `UniformP`,
    by the repository's H-free simulation (no Hadamard gates are emitted). -/
theorem widthOneX_in_uniformP : UniformP symWidthOneX.inducedLang :=
  LogHUniform.hfree_puniform_bqp_in_uniformP
    (GenFam.eval_pUniform symWidthOneX)
    (GenFam.eval_ancillas_poly symWidthOneX)
    (GenFam.eval_gates_poly symWidthOneX)
    (symWidthOneX.decides_inducedLang widthOneX_boundedError)
    widthOneX_hCount

/-- The residual claim "a symmetric-subspace reject on the fragment has induced language
    outside `UniformP`". -/
def SymRejectImpliesNotUniformP : Prop :=
  ∀ d : GenFam, IsCanonicalSymSeqFamily d → decideSymSubspace d = false →
    ¬ UniformP d.inducedLang

/-- **PROVED:** that residual is false. `symWidthOneX` is on the fragment, rejected,
    and its induced language is in `UniformP`. -/
theorem symSubspace_reject_not_uniformP_nonmembership :
    ¬ SymRejectImpliesNotUniformP := by
  intro h
  exact h symWidthOneX symWidthOneX_canonical
    decideSymSubspace_rejects_widthOneX widthOneX_in_uniformP

/-! ## 5. Kernel-checked demos: accept and genuine reject on the fragment -/

/-- Accept demo: the repository witness family, split across two `.symSeq` blocks. -/
theorem demo_accept_fragment : isCanonicalSymSeqFamily symSubspaceDemo = true := rfl
theorem demo_accept_decide : decideSymSubspace symSubspaceDemo = true := rfl

/-- Genuine reject demo on the fragment: a `symSeq`-only family whose all-triples CCZ
    is written at minimum width 2. The completeness theorem says this reject means the
    written canonical presentation is invalid; it does not mean non-membership. -/
theorem demo_reject_fragment : isCanonicalSymSeqFamily symSubspaceTooNarrow = true := rfl
theorem demo_reject_decide : decideSymSubspace symSubspaceTooNarrow = false := rfl

/-- Second reject demo on the fragment: width-one global X. -/
theorem demo_reject_widthOneX_fragment : isCanonicalSymSeqFamily symWidthOneX = true := rfl
theorem demo_reject_widthOneX_decide : decideSymSubspace symWidthOneX = false := rfl

/-- Outside the fragment: a mixed family is rejected because of its non-`.symSeq` block,
    which the fragment theorem does not interpret. -/
theorem demo_outside_fragment : isCanonicalSymSeqFamily symSubspaceMixed = false := rfl

#print axioms decideSymSubspace_iff_canonicalPresentation
#print axioms decideSymSubspace_iff_fragment_and_canonicalPresentation
#print axioms canonicalPresentation_isSymSubspaceFamily
#print axioms tooNarrow_isSymSubspaceFamily
#print axioms symSubspace_reject_not_structural_nonmembership
#print axioms widthOneX_in_uniformP
#print axioms symSubspace_reject_not_uniformP_nonmembership
#print axioms demo_accept_decide
#print axioms demo_reject_decide
#print axioms demo_reject_widthOneX_decide

end FalsifierDSL
end PvsBQP
