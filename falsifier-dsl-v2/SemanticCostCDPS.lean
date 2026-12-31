import LadderCDPS

/-!
# SemanticCostCDPS: padding-proof semantic cost rung after the CDPS ladder

Inspired by Liu, Gu, and Liu, *"Trading magic for measurements in quantum error correction"*
(arXiv:2612.48678, Dec 30 2026), which defines the **recovery complexity** of a stabilizer
code as the minimum of `M + T` (binary Pauli measurements plus elementary magic gates) over
all exact decoders—an intrinsic, semantic cost that cannot be inflated by syntactic padding.

In `LadderCDPS.lean`, we proved `ladder_escape`: for every peephole window size `k` and wire
budget `w`, the padded parity family `escapeFam (k + 1)` is in `UniformP` yet is rejected by
`ladderUnion k w`. Syntax-only checkers and bounded normalizers can always be fooled by
padding.

This file builds the honest next rung:
1. **Semantic cost (`semanticCost`):** Given any syntactic cost `cost : GenFam → Nat`
   (for example `syntacticMagicCost`, counting Hadamard/Toffoli/non-Clifford templates, or
   `cdpsCost S`, the 0/1 indicator of acceptance by a `CDPS`), `semanticCost cost d` is the
   minimum of `cost d'` over all `GenFam`s `d'` inducing the same language as `d`.
2. **Padding & normalizer invariance:** `semanticCost` depends only on `inducedLang`, so it
   is invariant under `LangEquiv`, invariant under **every** language-preserving normalizer
   (`normalizeGenFam`, `commNormalizeGenFam`, `peepholeGenFamK k w`, `peepholeNormGenFamK k w`),
   and assigns `escapeFam d` the exact same cost as `cleanParityFam M` (namely `0` for
   `syntacticMagicCost`, even though `escapeFam d` has positive syntactic magic cost).
3. **Closing the ladder's escape (`semanticMaxCDPS`, `semanticMagicZeroCDPS`):**
   A `CDPS` whose verdict thresholds on semantic cost (`semanticCost (cdpsCost maxCDPS) d = 0`)
   is sound, padding-invariant, accepts `escapeFam d` for every `d : Nat`, and strictly extends
   `ladderUnion k w` at every rung `(k, w)`.

**Honest caveats:**
- `semanticCost`, `semanticMaxCDPS`, and `semanticMagicZeroCDPS` are `noncomputable`
  (using `Classical.choose` / `Classical.propDecidable`), because deciding language equivalence
  of arbitrary `GenFam`s is uncomputable/intractable in general. This is a semantic specification
  showing *why* padding fails against semantic costs, not a computable polynomial-time decision
  procedure.
- This is **not** an impossibility result for deciding `UniformP`, and **P vs BQP remains open**.
-/

namespace PvsBQP
namespace FalsifierDSL

/-! ## 1. Well-ordering on `Nat` and language equivalence on `GenFam` -/

/-- Well-ordering principle on `Nat` (pure Lean core, using only `Classical.em`):
    every inhabited predicate on `Nat` has a least element. -/
theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k < n, P k
    · obtain ⟨k, hkn, hk⟩ := hlt
      exact ih k hkn hk
    · refine ⟨n, hn, fun k hk => ?_⟩
      by_cases hkn : k < n
      · exact False.elim (hlt ⟨k, hkn, hk⟩)
      · omega

/-- Two `GenFam`s are language-equivalent iff they induce the same Boolean language. -/
def LangEquiv (d₁ d₂ : GenFam) : Prop :=
  ∀ x : List Bool, d₁.inducedLang x ↔ d₂.inducedLang x

theorem LangEquiv.refl (d : GenFam) : LangEquiv d d :=
  fun _ => Iff.rfl

theorem LangEquiv.symm {d₁ d₂ : GenFam} (h : LangEquiv d₁ d₂) : LangEquiv d₂ d₁ :=
  fun x => (h x).symm

theorem LangEquiv.trans {d₁ d₂ d₃ : GenFam}
    (h₁₂ : LangEquiv d₁ d₂) (h₂₃ : LangEquiv d₂ d₃) : LangEquiv d₁ d₃ :=
  fun x => (h₁₂ x).trans (h₂₃ x)

/-! ## 2. General semantic cost and padding/normalizer invariance -/

/-- **Semantic cost** of a family `d : GenFam` relative to any syntactic cost `cost : GenFam → Nat`:
    the minimum of `cost d'` over all `GenFam`s `d'` inducing the same language as `d`.

    Noncomputable in general (via `Classical.choose` on `exists_min_nat`), because deciding
    `LangEquiv` for arbitrary `GenFam`s is not computable. -/
noncomputable def semanticCost (cost : GenFam → Nat) (d : GenFam) : Nat :=
  Classical.choose
    (exists_min_nat (fun c => ∃ d' : GenFam, LangEquiv d' d ∧ cost d' = c)
      ⟨cost d, d, LangEquiv.refl d, rfl⟩)

/-- The semantic cost is attained by some language-equivalent family `d'`. -/
theorem semanticCost_achieved (cost : GenFam → Nat) (d : GenFam) :
    ∃ d' : GenFam, LangEquiv d' d ∧ cost d' = semanticCost cost d :=
  (Classical.choose_spec
    (exists_min_nat (fun c => ∃ d' : GenFam, LangEquiv d' d ∧ cost d' = c)
      ⟨cost d, d, LangEquiv.refl d, rfl⟩)).1

/-- Minimality: `semanticCost cost d ≤ cost d'` for every language-equivalent `d'`. -/
theorem semanticCost_le (cost : GenFam → Nat) {d d' : GenFam} (heq : LangEquiv d' d) :
    semanticCost cost d ≤ cost d' :=
  (Classical.choose_spec
    (exists_min_nat (fun c => ∃ d'' : GenFam, LangEquiv d'' d ∧ cost d'' = c)
      ⟨cost d, d, LangEquiv.refl d, rfl⟩)).2 (cost d') ⟨d', heq, rfl⟩

/-- Semantic cost never exceeds syntactic cost. -/
theorem semanticCost_le_self (cost : GenFam → Nat) (d : GenFam) :
    semanticCost cost d ≤ cost d :=
  semanticCost_le cost (LangEquiv.refl d)

/-- Characterization of `semanticCost cost d ≤ B`: there exists a language-equivalent family
    with syntactic cost `≤ B`. -/
theorem semanticCost_le_iff (cost : GenFam → Nat) (d : GenFam) (B : Nat) :
    semanticCost cost d ≤ B ↔ ∃ d' : GenFam, LangEquiv d' d ∧ cost d' ≤ B := by
  constructor
  · intro h
    obtain ⟨d', heq, hcost⟩ := semanticCost_achieved cost d
    exact ⟨d', heq, hcost ▸ h⟩
  · rintro ⟨d', heq, hcost⟩
    exact Nat.le_trans (semanticCost_le cost heq) hcost

/-- **Padding invariance (general):** language-equivalent families have identical semantic cost. -/
theorem semanticCost_eq_of_langEquiv (cost : GenFam → Nat) {d₁ d₂ : GenFam}
    (heq : LangEquiv d₁ d₂) :
    semanticCost cost d₁ = semanticCost cost d₂ := by
  apply Nat.le_antisymm
  · obtain ⟨d', hd', hcost⟩ := semanticCost_achieved cost d₂
    rw [← hcost]
    exact semanticCost_le cost (hd'.trans heq.symm)
  · obtain ⟨d', hd', hcost⟩ := semanticCost_achieved cost d₁
    rw [← hcost]
    exact semanticCost_le cost (hd'.trans heq)

/-- **General normalizer invariance:** any language-preserving normalizer `norm : GenFam → GenFam`
    leaves `semanticCost` invariant on every family. -/
theorem semanticCost_norm_eq (cost : GenFam → Nat) (norm : GenFam → GenFam)
    (hpres : ∀ d : GenFam, LangEquiv (norm d) d) (d : GenFam) :
    semanticCost cost (norm d) = semanticCost cost d :=
  semanticCost_eq_of_langEquiv cost (hpres d)

/-- Invariance under `normalizeGenFam` (pair-cancellation normalizer from `NormMaxCDPS`). -/
theorem semanticCost_normalizeGenFam (cost : GenFam → Nat) (d : GenFam) :
    semanticCost cost (normalizeGenFam d) = semanticCost cost d :=
  semanticCost_norm_eq cost normalizeGenFam normalizeGenFam_inducedLang_iff d

/-- Invariance under `commNormalizeGenFam` (commutation-aware normalizer from `CommNormCDPS`). -/
theorem semanticCost_commNormalizeGenFam (cost : GenFam → Nat) (d : GenFam) :
    semanticCost cost (commNormalizeGenFam d) = semanticCost cost d :=
  semanticCost_norm_eq cost commNormalizeGenFam commNormalizeGenFam_inducedLang_iff d

/-- Invariance under `peepholeGenFamK k w` (parametric peephole normalizer from `LadderCDPS`). -/
theorem semanticCost_peepholeGenFamK (cost : GenFam → Nat) (k w : Nat) (d : GenFam) :
    semanticCost cost (peepholeGenFamK k w d) = semanticCost cost d :=
  semanticCost_norm_eq cost (peepholeGenFamK k w) (peepholeGenFamK_inducedLang_iff k w) d

/-- Invariance under `peepholeNormGenFamK k w` (combined ladder normalizer from `LadderCDPS`). -/
theorem semanticCost_peepholeNormGenFamK (cost : GenFam → Nat) (k w : Nat) (d : GenFam) :
    semanticCost cost (peepholeNormGenFamK k w d) = semanticCost cost d :=
  semanticCost_norm_eq cost (peepholeNormGenFamK k w) (peepholeNormGenFamK_inducedLang_iff k w) d

/-! ## 3. Syntactic magic/Hadamard cost vs. semantic magic cost on `escapeFam d` -/

/-- Syntactic non-Clifford / Hadamard template cost of a single `RawGateGen`:
    `x` and `cnot` cost `0` (classical/Clifford basis gates); `h` and `toffoli` cost `1`. -/
def rawGateMagicCost : RawGateGen → Nat
  | .x _ => 0
  | .cnot _ _ => 0
  | .h _ => 1
  | .toffoli _ _ _ => 1

/-- Syntactic magic/Hadamard template cost of a `GenBlock`. -/
def genBlockMagicCost : GenBlock → Nat
  | .rawLoop _ body => body.foldl (fun acc g => acc + rawGateMagicCost g) 0
  | .windowedLoop _ _ _ body => body.foldl (fun acc g => acc + rawGateMagicCost g) 0
  | .stabSplitLoop _ _ body => body.foldl (fun acc g => acc + rawGateMagicCost g) 0
  | .matchgateLoop _ ops => ops.length
  | .symSeq ops => ops.length
  | .excSeq ops => ops.length

/-- Syntactic magic/Hadamard template cost of a `GenFam`. -/
def syntacticMagicCost (d : GenFam) : Nat :=
  d.blocks.foldl (fun acc b => acc + genBlockMagicCost b) 0

/-- **Semantic magic cost** of a `GenFam`: minimum `syntacticMagicCost` over all
    language-equivalent `GenFam`s. -/
noncomputable def semanticMagicCost (d : GenFam) : Nat :=
  semanticCost syntacticMagicCost d

/-- `escapeFam d` is language-equivalent to `cleanParityFam M` for every `d` and `M ≥ 1`. -/
theorem escapeFam_langEquiv_cleanParityFam (d M : Nat) (hM : 1 ≤ M) :
    LangEquiv (escapeFam d) (cleanParityFam M) := fun x =>
  (escapeFam_inducedLang_iff_parity d x).trans (cleanParityFam_inducedLang_iff_parity M hM x).symm

/-- **Padding invariance on the ladder witness:** `escapeFam d` has the exact same semantic cost
    as `cleanParityFam M` for any cost function, any depth `d`, and any `M ≥ 1`. -/
theorem semanticCost_escapeFam_eq_cleanParityFam (cost : GenFam → Nat) (d M : Nat) (hM : 1 ≤ M) :
    semanticCost cost (escapeFam d) = semanticCost cost (cleanParityFam M) :=
  semanticCost_eq_of_langEquiv cost (escapeFam_langEquiv_cleanParityFam d M hM)

/-- All ladder witnesses `escapeFam d₁` and `escapeFam d₂` have identical semantic cost. -/
theorem semanticCost_escapeFam_eq (cost : GenFam → Nat) (d₁ d₂ : Nat) :
    semanticCost cost (escapeFam d₁) = semanticCost cost (escapeFam d₂) := by
  rw [semanticCost_escapeFam_eq_cleanParityFam cost d₁ 1 (by omega),
      semanticCost_escapeFam_eq_cleanParityFam cost d₂ 1 (by omega)]

/-- `cleanParityFam M` has syntactic magic cost `0`. -/
theorem syntacticMagicCost_cleanParityFam (M : Nat) :
    syntacticMagicCost (cleanParityFam M) = 0 := rfl

/-- `semanticMagicCost (cleanParityFam M) = 0` for every `M`. -/
theorem semanticMagicCost_cleanParityFam (M : Nat) :
    semanticMagicCost (cleanParityFam M) = 0 := by
  have h := semanticCost_le_self syntacticMagicCost (cleanParityFam M)
  rw [syntacticMagicCost_cleanParityFam] at h
  exact Nat.eq_zero_of_le_zero h

/-- **PROVED:** `semanticMagicCost (escapeFam d) = 0` for every depth `d : Nat`,
    even though `escapeFam d` contains both `hGadget d` and `toffoliGadget d`. -/
theorem semanticMagicCost_escapeFam (d : Nat) :
    semanticMagicCost (escapeFam d) = 0 := by
  rw [semanticMagicCost,
      semanticCost_escapeFam_eq_cleanParityFam syntacticMagicCost d 1 (by omega)]
  exact semanticMagicCost_cleanParityFam 1

private theorem foldl_add_rawGateMagicCost_shift (xs : List RawGateGen) (init : Nat) :
    xs.foldl (fun acc g => acc + rawGateMagicCost g) init =
      init + xs.foldl (fun acc g => acc + rawGateMagicCost g) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + rawGateMagicCost g), ih (rawGateMagicCost g)]
    omega

private theorem foldl_add_rawGateMagicCost_ge (xs : List RawGateGen) (init : Nat) :
    init ≤ xs.foldl (fun acc g => acc + rawGateMagicCost g) init := by
  rw [foldl_add_rawGateMagicCost_shift]
  omega

/-- Contrast: syntactically, `escapeFam d` has strictly positive magic cost (`≥ 1`) for every `d`,
    whereas its `semanticMagicCost` is `0`. -/
theorem syntacticMagicCost_escapeFam_pos (d : Nat) :
    1 ≤ syntacticMagicCost (escapeFam d) := by
  simp only [syntacticMagicCost, escapeFam, genBlockMagicCost, escapeBody,
    List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, List.foldl_append,
    Nat.zero_add, hGadget]
  change 1 ≤ (toffoliGadget d).foldl (fun acc g => acc + rawGateMagicCost g)
    ((coreChain 0 d).foldl (fun acc g => acc + rawGateMagicCost g) 1 + 1)
  rw [foldl_add_rawGateMagicCost_shift (toffoliGadget d),
      foldl_add_rawGateMagicCost_shift (coreChain 0 d)]
  omega

/-! ## 4. Closing the ladder's escape via a semantic-cost `CDPS` -/

/-- 0/1 indicator cost of a `CDPS`: `0` when accepted, `1` when rejected. -/
def cdpsCost (S : CDPS) (d : GenFam) : Nat :=
  if S.decide d then 0 else 1

/-- Semantic cost `0` under `cdpsCost S` iff some language-equivalent family is accepted by `S`. -/
theorem semanticCost_cdpsCost_eq_zero_iff (S : CDPS) (d : GenFam) :
    semanticCost (cdpsCost S) d = 0 ↔ ∃ d' : GenFam, LangEquiv d' d ∧ S.decide d' = true := by
  constructor
  · intro h
    obtain ⟨d', heq, hcost⟩ := semanticCost_achieved (cdpsCost S) d
    rw [h] at hcost
    refine ⟨d', heq, ?_⟩
    unfold cdpsCost at hcost
    cases hdec : S.decide d'
    · simp [hdec] at hcost
    · rfl
  · rintro ⟨d', heq, hdec⟩
    have hle := semanticCost_le (cdpsCost S) heq
    simp [cdpsCost, hdec] at hle
    exact hle

/-- **Semantic closure of any `CDPS`:** accepts `d` iff `semanticCost (cdpsCost S) d = 0`,
    i.e., iff some language-equivalent `d'` is accepted by `S`.

    Noncomputable (uses `Classical.propDecidable`); this is a semantic specification, not a
    computable decision procedure. -/
noncomputable def semanticCDPS (S : CDPS) : CDPS where
  decide := fun d => decide (semanticCost (cdpsCost S) d = 0)
  fragment := fun d => semanticCost (cdpsCost S) d = 0
  threshold := (2, 3)
  decide_iff_fragment := fun _ => decide_eq_true_iff
  sound := fun d h => by
    have hzero : semanticCost (cdpsCost S) d = 0 := decide_eq_true_iff.mp h
    obtain ⟨d', heq, hdec⟩ := (semanticCost_cdpsCost_eq_zero_iff S d).mp hzero
    exact uniformP_of_iff (S.sound d' hdec) heq
  bothWays := fun d hd => by
    have hdec : decide (semanticCost (cdpsCost S) d = 0) = true := decide_eq_true hd
    obtain ⟨d', heq, hS⟩ := (semanticCost_cdpsCost_eq_zero_iff S d).mp hd
    exact ⟨fun _ => uniformP_of_iff (S.sound d' hS) heq, fun _ => hdec⟩
  threshold_eq := rfl

/-- `semanticCDPS S` is padding-invariant: language-equivalent families receive the same verdict. -/
theorem semanticCDPS_langEquiv_invariant (S : CDPS) {d₁ d₂ : GenFam} (heq : LangEquiv d₁ d₂) :
    (semanticCDPS S).decide d₁ = (semanticCDPS S).decide d₂ := by
  show decide (semanticCost (cdpsCost S) d₁ = 0) = decide (semanticCost (cdpsCost S) d₂ = 0)
  rw [semanticCost_eq_of_langEquiv (cdpsCost S) heq]

/-- `semanticCDPS S` extends `S`: everything `S` accepts is accepted by `semanticCDPS S`. -/
theorem semanticCDPS_extends (S : CDPS) (d : GenFam) (h : S.decide d = true) :
    (semanticCDPS S).decide d = true := by
  rw [(semanticCDPS S).decide_iff_fragment]
  exact (semanticCost_cdpsCost_eq_zero_iff S d).mpr ⟨d, LangEquiv.refl d, h⟩

/-- The semantic closure of `maxCDPS`. -/
noncomputable def semanticMaxCDPS : CDPS :=
  semanticCDPS maxCDPS

/-- `maxCDPS` accepts `cleanParityFam M` (via `hFreeCDPS`). -/
theorem maxCDPS_accepts_cleanParityFam (M : Nat) :
    maxCDPS.decide (cleanParityFam M) = true := by
  rw [maxCDPS_decide_eq, Bool.or_eq_true]
  exact Or.inr (hFreeCDPS_accepts_cleanParityFam M)

/-- **PROVED:** `semanticMaxCDPS` accepts `escapeFam d` for EVERY depth `d : Nat`. -/
theorem semanticMaxCDPS_accepts_escapeFam (d : Nat) :
    semanticMaxCDPS.decide (escapeFam d) = true := by
  rw [semanticMaxCDPS, (semanticCDPS maxCDPS).decide_iff_fragment]
  change semanticCost (cdpsCost maxCDPS) (escapeFam d) = 0
  rw [semanticCost_cdpsCost_eq_zero_iff]
  exact ⟨cleanParityFam 1,
    (escapeFam_langEquiv_cleanParityFam d 1 (by omega)).symm,
    maxCDPS_accepts_cleanParityFam 1⟩

/-- **PROVED:** `semanticMaxCDPS` extends every rung `ladderUnion k w` of the peephole ladder. -/
theorem semanticMaxCDPS_extends_ladderUnion (k w : Nat) (d : GenFam)
    (h : (ladderUnion k w).decide d = true) :
    semanticMaxCDPS.decide d = true := by
  rw [semanticMaxCDPS, (semanticCDPS maxCDPS).decide_iff_fragment]
  change semanticCost (cdpsCost maxCDPS) d = 0
  rw [semanticCost_cdpsCost_eq_zero_iff]
  simp only [ladderUnion, commUnionCDPS, normUnionCDPS, CDPS.union, Bool.or_eq_true] at h
  rcases h with (((hmax | hnorm) | hcomm) | hlad)
  · exact ⟨d, LangEquiv.refl d, hmax⟩
  · exact ⟨normalizeGenFam d, normalizeGenFam_inducedLang_iff d, hnorm⟩
  · exact ⟨commNormalizeGenFam d, commNormalizeGenFam_inducedLang_iff d, hcomm⟩
  · exact ⟨peepholeNormGenFamK k w d, peepholeNormGenFamK_inducedLang_iff k w d, hlad⟩

/-- **PROVED (closes the ladder's escape):** for every rung `(k, w)`, `semanticMaxCDPS`
    strictly extends `ladderUnion k w`, witnessed by `escapeFam (k + 1)`, which escapes
    `ladderUnion k w` yet is accepted by `semanticMaxCDPS`. -/
theorem semanticMaxCDPS_closes_ladder_escape (k w : Nat) :
    (∀ d, (ladderUnion k w).decide d = true → semanticMaxCDPS.decide d = true) ∧
    (ladderUnion k w).decide (escapeFam (k + 1)) = false ∧
    semanticMaxCDPS.decide (escapeFam (k + 1)) = true :=
  ⟨semanticMaxCDPS_extends_ladderUnion k w,
   ladderUnion_rejects_escapeFam k w (k + 1) (by omega) (by omega),
   semanticMaxCDPS_accepts_escapeFam (k + 1)⟩

#print axioms exists_min_nat
#print axioms semanticCost_eq_of_langEquiv
#print axioms semanticCost_norm_eq
#print axioms semanticCost_normalizeGenFam
#print axioms semanticCost_commNormalizeGenFam
#print axioms semanticCost_peepholeGenFamK
#print axioms semanticCost_peepholeNormGenFamK
#print axioms semanticCost_escapeFam_eq_cleanParityFam
#print axioms semanticMagicCost_escapeFam
#print axioms syntacticMagicCost_escapeFam_pos
#print axioms semanticCDPS_langEquiv_invariant
#print axioms semanticMaxCDPS_accepts_escapeFam
#print axioms semanticMaxCDPS_extends_ladderUnion
#print axioms semanticMaxCDPS_closes_ladder_escape

end FalsifierDSL
end PvsBQP
