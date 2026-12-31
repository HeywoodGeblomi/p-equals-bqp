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


/-! ## 5. Faithful Liu–Gu–Liu magic-plus-measurements bound for the distance-`d` repetition code

In arXiv:2612.48678 (Observation 1, Observation 2, Theorem 1, Appendix A.1), Liu, Gu, and Liu
prove that for any `[[n, k, d]]` stabilizer code, exact recovery at radius `t = ⌊(d-1)/2⌋`
requires `M + T = Ω(d)` even with adaptive interleaving of `M` binary Pauli measurements and
`T` elementary magic gates. Their core mechanism is algebraic degree over `𝔽₂`:
1. Clifford gates compute only affine (degree `≤ 1`) Boolean functions.
2. Any exact decoder of the distance-`d` repetition code at radius `t = ⌊(d-1)/2⌋` computes a
   Boolean function of `𝔽₂`-degree at least `t + 1 = ⌈d/2⌉`.
3. An adaptive protocol with `M` binary Pauli (affine) measurements and `T` elementary magic
   (AND/Toffoli) gates computes a Boolean function of `𝔽₂`-degree at most `M + T + 1`.

Below we formalize this entire argument **unconditionally and sorry-free** for the distance-`d`
bit-flip repetition code, proving both the lower bound `⌊(d-1)/2⌋ ≤ M + T` and the matching
upper bound `repCodeRecoveryComplexity d ≤ d`. We then state the general `[[n, k, d]]`
stabilizer-code bound of Theorem 1 as an explicit hypothesis `structure` (not an axiom).
-/

/-! ### 5a. Multilinear polynomials over `𝔽₂` and XOR over subcubes -/

/-- A multilinear polynomial over `𝔽₂` on `d` Boolean variables: an XOR-sum of monomials,
    each monomial represented as a list of variable indices. -/
abbrev Poly (d : Nat) := List (List (Fin d))

/-- Evaluate a monomial (AND of its variables; empty monomial evaluates to `true`). -/
def evalMono {d : Nat} (m : List (Fin d)) (x : Fin d → Bool) : Bool :=
  m.all (fun i => x i)

/-- Evaluate a polynomial over `𝔽₂` (XOR of its monomials). -/
def evalPoly {d : Nat} (p : Poly d) (x : Fin d → Bool) : Bool :=
  p.foldl (fun acc m => xor acc (evalMono m x)) false

/-- Syntactic degree of a polynomial: maximum length of any monomial in `p`. -/
def polyDeg {d : Nat} (p : Poly d) : Nat :=
  p.foldl (fun acc m => max acc m.length) 0

/-- Update a single coordinate of a Boolean assignment `x : Fin d → Bool`. -/
def setBit {d : Nat} (x : Fin d → Bool) (i : Fin d) (b : Bool) : Fin d → Bool :=
  fun j => if j = i then b else x j

/-- Hamming weight of `x : Fin d → Bool`. -/
def hammingWeight {d : Nat} (x : Fin d → Bool) : Nat :=
  (List.finRange d).countP (fun i => x i)

private theorem setBit_same {d : Nat} (x : Fin d → Bool) (i : Fin d) (b : Bool) :
    setBit x i b i = b := by
  simp [setBit]

private theorem setBit_ne {d : Nat} (x : Fin d → Bool) {i j : Fin d} (h : j ≠ i) (b : Bool) :
    setBit x i b j = x j := by
  simp [setBit, h]

private theorem setBit_setBit_same {d : Nat} (x : Fin d → Bool) (i : Fin d) (b₁ b₂ : Bool) :
    setBit (setBit x i b₁) i b₂ = setBit x i b₂ := by
  funext j
  by_cases h : j = i <;> simp [setBit, h]

private theorem setBit_comm {d : Nat} (x : Fin d → Bool) {i j : Fin d} (h : i ≠ j)
    (b₁ b₂ : Bool) :
    setBit (setBit x i b₁) j b₂ = setBit (setBit x j b₂) i b₁ := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [setBit, h]
  · by_cases hkj : k = j
    · subst hkj; simp [setBit, Ne.symm h]
    · simp [setBit, hki, hkj]

private theorem evalPoly_foldl_shift {d : Nat} (p : Poly d) (x : Fin d → Bool) (init : Bool) :
    p.foldl (fun acc m => xor acc (evalMono m x)) init =
      xor init (evalPoly p x) := by
  induction p generalizing init with
  | nil => simp [evalPoly]
  | cons m ms ih =>
    simp only [evalPoly, List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (evalMono m x)), ih (evalMono m x), Bool.xor_assoc]

private theorem evalPoly_cons {d : Nat} (m : List (Fin d)) (ms : Poly d) (x : Fin d → Bool) :
    evalPoly (m :: ms) x = xor (evalMono m x) (evalPoly ms x) := by
  simp only [evalPoly, List.foldl_cons, Bool.false_xor]
  exact evalPoly_foldl_shift ms x (evalMono m x)

private theorem evalPoly_append {d : Nat} (p₁ p₂ : Poly d) (x : Fin d → Bool) :
    evalPoly (p₁ ++ p₂) x = xor (evalPoly p₁ x) (evalPoly p₂ x) := by
  induction p₁ with
  | nil => simp [evalPoly]
  | cons m ms ih =>
    simp only [List.cons_append, evalPoly_cons, ih, Bool.xor_assoc]

private theorem polyDeg_foldl_shift {d : Nat} (p : Poly d) (init : Nat) :
    p.foldl (fun acc m => max acc m.length) init = max init (polyDeg p) := by
  induction p generalizing init with
  | nil => simp [polyDeg]
  | cons m ms ih =>
    simp only [polyDeg, List.foldl_cons, Nat.zero_max]
    rw [ih (max init m.length), ih m.length, Nat.max_assoc]

private theorem polyDeg_cons {d : Nat} (m : List (Fin d)) (ms : Poly d) :
    polyDeg (m :: ms) = max m.length (polyDeg ms) := by
  simp only [polyDeg, List.foldl_cons, Nat.zero_max]
  exact polyDeg_foldl_shift ms m.length

private theorem polyDeg_append {d : Nat} (p₁ p₂ : Poly d) :
    polyDeg (p₁ ++ p₂) = max (polyDeg p₁) (polyDeg p₂) := by
  induction p₁ with
  | nil => simp [polyDeg]
  | cons m ms ih =>
    simp only [List.cons_append, polyDeg_cons, ih, Nat.max_assoc]

/-- Multiply two `𝔽₂`-polynomials by distributing monomial concatenation. -/
def polyMul {d : Nat} (p₁ p₂ : Poly d) : Poly d :=
  p₁.flatMap (fun m₁ => p₂.map (fun m₂ => m₁ ++ m₂))

private theorem evalMono_append {d : Nat} (m₁ m₂ : List (Fin d)) (x : Fin d → Bool) :
    evalMono (m₁ ++ m₂) x = (evalMono m₁ x && evalMono m₂ x) := by
  simp [evalMono, List.all_append]

private theorem evalPoly_map_append {d : Nat} (m₁ : List (Fin d)) (p₂ : Poly d) (x : Fin d → Bool) :
    evalPoly (p₂.map (fun m₂ => m₁ ++ m₂)) x = (evalMono m₁ x && evalPoly p₂ x) := by
  induction p₂ with
  | nil => simp [evalPoly]
  | cons m₂ ms ih =>
    simp only [List.map_cons, evalPoly_cons, evalMono_append, ih]
    cases evalMono m₁ x <;> simp

theorem evalPoly_polyMul {d : Nat} (p₁ p₂ : Poly d) (x : Fin d → Bool) :
    evalPoly (polyMul p₁ p₂) x = (evalPoly p₁ x && evalPoly p₂ x) := by
  induction p₁ with
  | nil => simp [polyMul, evalPoly]
  | cons m₁ ms ih =>
    simp only [polyMul, List.flatMap_cons, evalPoly_append, evalPoly_map_append, evalPoly_cons]
    have hih : evalPoly (polyMul ms p₂) x = (evalPoly ms x && evalPoly p₂ x) := ih
    rw [← polyMul, hih]
    cases evalPoly p₂ x <;> simp

private theorem polyDeg_map_append {d : Nat} (m₁ : List (Fin d)) (p₂ : Poly d) :
    polyDeg (p₂.map (fun m₂ => m₁ ++ m₂)) ≤ m₁.length + polyDeg p₂ := by
  induction p₂ with
  | nil => simp [polyDeg]
  | cons m₂ ms ih =>
    simp only [List.map_cons, polyDeg_cons, List.length_append]
    omega

theorem polyDeg_polyMul_le {d : Nat} (p₁ p₂ : Poly d) :
    polyDeg (polyMul p₁ p₂) ≤ polyDeg p₁ + polyDeg p₂ := by
  induction p₁ with
  | nil => simp [polyMul, polyDeg]
  | cons m₁ ms ih =>
    simp only [polyMul, List.flatMap_cons, polyDeg_append, polyDeg_cons]
    have h1 := polyDeg_map_append m₁ p₂
    have h2 : polyDeg (polyMul ms p₂) ≤ polyDeg ms + polyDeg p₂ := ih
    rw [← polyMul]
    omega

/-! ### 5b. Subcube XOR and the `𝔽₂`-degree lower bound (Liu–Gu–Liu Observation 2) -/

/-- XOR of `f` over all `2^|S|` assignments obtained by varying coordinates in `S`. -/
def xorOverSubset {d : Nat} (f : (Fin d → Bool) → Bool) :
    List (Fin d) → (Fin d → Bool) → Bool
  | [], base => f base
  | i :: rest, base =>
    xor (xorOverSubset f rest (setBit base i false))
        (xorOverSubset f rest (setBit base i true))

private theorem xorOverSubset_xor {d : Nat} (f g : (Fin d → Bool) → Bool)
    (S : List (Fin d)) (base : Fin d → Bool) :
    xorOverSubset (fun x => xor (f x) (g x)) S base =
      xor (xorOverSubset f S base) (xorOverSubset g S base) := by
  induction S generalizing base with
  | nil => rfl
  | cons i rest ih =>
    simp only [xorOverSubset, ih]
    cases xorOverSubset f rest (setBit base i false) <;>
    cases xorOverSubset g rest (setBit base i false) <;>
    cases xorOverSubset f rest (setBit base i true) <;>
    cases xorOverSubset g rest (setBit base i true) <;> rfl

private theorem xorOverSubset_const_false {d : Nat} (S : List (Fin d)) (base : Fin d → Bool) :
    xorOverSubset (fun _ => false) S base = false := by
  induction S generalizing base with
  | nil => rfl
  | cons _ rest ih => simp [xorOverSubset, ih]

private theorem xorOverSubset_congr_indep {d : Nat} (f : (Fin d → Bool) → Bool) (i : Fin d)
    (hind : ∀ x, f (setBit x i false) = f (setBit x i true))
    (S : List (Fin d)) (base : Fin d → Bool) :
    xorOverSubset f S (setBit base i false) = xorOverSubset f S (setBit base i true) := by
  induction S generalizing base with
  | nil => exact hind base
  | cons j rest ih =>
    simp only [xorOverSubset]
    by_cases hji : j = i
    · subst hji
      simp [setBit_setBit_same]
    · rw [setBit_comm base (Ne.symm hji), setBit_comm base (Ne.symm hji),
          setBit_comm base (Ne.symm hji), setBit_comm base (Ne.symm hji),
          ih (setBit base j false), ih (setBit base j true)]

private theorem xorOverSubset_eq_false_of_indep {d : Nat} (f : (Fin d → Bool) → Bool)
    (i : Fin d) (hind : ∀ x, f (setBit x i false) = f (setBit x i true))
    (S : List (Fin d)) (hi : i ∈ S) (base : Fin d → Bool) :
    xorOverSubset f S base = false := by
  induction S generalizing base with
  | nil => simp at hi
  | cons j rest ih =>
    simp only [List.mem_cons] at hi
    simp only [xorOverSubset]
    rcases hi with rfl | hmem
    · rw [xorOverSubset_congr_indep f i hind rest base, Bool.xor_self]
    · rw [ih hmem (setBit base j false), ih hmem (setBit base j true)]; rfl

private theorem evalMono_indep_of_not_mem {d : Nat} (m : List (Fin d)) (i : Fin d) (hi : i ∉ m)
    (x : Fin d → Bool) :
    evalMono m (setBit x i false) = evalMono m (setBit x i true) := by
  induction m with
  | nil => rfl
  | cons j rest ih =>
    simp only [List.mem_cons, not_or] at hi
    simp only [evalMono, List.all_cons]
    have h1 : setBit x i false j = setBit x i true j := by
      rw [setBit_ne x (Ne.symm hi.1), setBit_ne x (Ne.symm hi.1)]
    rw [h1]
    have h2 := ih hi.2
    simp only [evalMono] at h2
    rw [h2]

private theorem exists_mem_not_mem_of_lt_length {α : Type} [DecidableEq α] :
    ∀ (S m : List α), S.Nodup → m.length < S.length → ∃ i ∈ S, i ∉ m
  | [], _, _, hlt => by simp at hlt
  | a :: S, m, hnd, hlt => by
    by_cases ham : a ∈ m
    · have hnd' : S.Nodup := (List.nodup_cons.mp hnd).2
      have han : a ∉ S := (List.nodup_cons.mp hnd).1
      have hlen : (m.erase a).length < S.length := by
        have h1 := List.length_erase_of_mem ham
        have h2 : 0 < m.length := List.length_pos_of_mem ham
        simp only [List.length_cons] at hlt
        omega
      obtain ⟨i, hiS, him⟩ := exists_mem_not_mem_of_lt_length S (m.erase a) hnd' hlen
      refine ⟨i, List.mem_cons_of_mem a hiS, ?_⟩
      intro hi_in_m
      have hne : i ≠ a := fun h => han (h ▸ hiS)
      exact him ((List.mem_erase_of_ne hne).mpr hi_in_m)
    · exact ⟨a, List.mem_cons_self, ham⟩

private theorem xorOverSubset_poly_eq_false {d : Nat} (p : Poly d) (S : List (Fin d))
    (hnd : S.Nodup) (hdeg : polyDeg p < S.length) (base : Fin d → Bool) :
    xorOverSubset (evalPoly p) S base = false := by
  induction p with
  | nil => exact xorOverSubset_const_false S base
  | cons m ms ih =>
    simp only [polyDeg_cons] at hdeg
    have hfun : evalPoly (m :: ms) = fun x => xor (evalMono m x) (evalPoly ms x) :=
      funext (evalPoly_cons m ms)
    rw [hfun, xorOverSubset_xor]
    obtain ⟨i, hiS, him⟩ := exists_mem_not_mem_of_lt_length S m hnd (by omega)
    rw [xorOverSubset_eq_false_of_indep (evalMono m) i (evalMono_indep_of_not_mem m i him) S hiS base,
        ih (by omega)]
    rfl

/-- Set all coordinates in `S` to `true` on top of `base`. -/
def setAll {d : Nat} (base : Fin d → Bool) : List (Fin d) → (Fin d → Bool)
  | [] => base
  | i :: rest => setAll (setBit base i true) rest

private theorem xorOverSubset_all_false {d : Nat} (f : (Fin d → Bool) → Bool)
    (S : List (Fin d)) (base : Fin d → Bool)
    (hzero : ∀ y : Fin d → Bool, (∀ j, j ∉ S → y j = base j) → f y = false) :
    xorOverSubset f S base = false := by
  induction S generalizing base with
  | nil => exact hzero base (fun _ _ => rfl)
  | cons i rest ih =>
    simp only [xorOverSubset]
    have h0 : xorOverSubset f rest (setBit base i false) = false := by
      apply ih
      intro y hy
      apply hzero y
      intro j hj
      simp only [List.mem_cons, not_or] at hj
      rw [hy j hj.2, setBit_ne base hj.1]
    have h1 : xorOverSubset f rest (setBit base i true) = false := by
      apply ih
      intro y hy
      apply hzero y
      intro j hj
      simp only [List.mem_cons, not_or] at hj
      rw [hy j hj.2, setBit_ne base hj.1]
    rw [h0, h1]; rfl

private theorem xorOverSubset_minimal_true {d : Nat} (f : (Fin d → Bool) → Bool)
    (S : List (Fin d)) (hnd : S.Nodup) (base : Fin d → Bool)
    (htop : f (setAll base S) = true)
    (hstrict : ∀ y : Fin d → Bool,
      (∀ j, j ∉ S → y j = base j) → (∃ j ∈ S, y j = false) → f y = false) :
    xorOverSubset f S base = true := by
  induction S generalizing base with
  | nil => exact htop
  | cons i rest ih =>
    have hni : i ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
    simp only [xorOverSubset]
    have hfalse : xorOverSubset f rest (setBit base i false) = false := by
      apply xorOverSubset_all_false
      intro y hy
      apply hstrict y
      · intro j hj
        simp only [List.mem_cons, not_or] at hj
        rw [hy j hj.2, setBit_ne base hj.1]
      · refine ⟨i, List.mem_cons_self, ?_⟩
        rw [hy i hni, setBit_same]
    have htrue : xorOverSubset f rest (setBit base i true) = true := by
      apply ih hnd' (setBit base i true) htop
      intro y hy ⟨j, hjrest, hjf⟩
      apply hstrict y
      · intro k hk
        simp only [List.mem_cons, not_or] at hk
        rw [hy k hk.2, setBit_ne base hk.1]
      · exact ⟨j, List.mem_cons_of_mem i hjrest, hjf⟩
    rw [hfalse, htrue]; rfl

private theorem setAll_spec {d : Nat} (base : Fin d → Bool) (S : List (Fin d)) (j : Fin d) :
    setAll base S j = if j ∈ S then true else base j := by
  induction S generalizing base with
  | nil => simp [setAll]
  | cons i rest ih =>
    simp only [setAll, ih, List.mem_cons]
    by_cases hjr : j ∈ rest
    · simp [hjr]
    · by_cases hji : j = i
      · subst hji; simp [hjr, setBit_same]
      · simp [hjr, hji, setBit_ne base hji]

private theorem countP_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (himp : ∀ a ∈ l, p a = true → q a = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    have hx := himp x List.mem_cons_self
    have hxs := ih (fun z hz => himp z (List.mem_cons_of_mem x hz))
    cases hp : p x <;> cases hq : q x
    · simp; omega
    · simp; omega
    · exact False.elim (by simpa [hq] using hx hp)
    · simp; omega

private theorem countP_lt_of_imp_and_strict {α : Type} (l : List α) (p q : α → Bool)
    (himp : ∀ a ∈ l, p a = true → q a = true)
    (hstrict : ∃ a ∈ l, q a = true ∧ p a = false) :
    l.countP p < l.countP q := by
  induction l with
  | nil =>
    rcases hstrict with ⟨_, hmem, _⟩
    simp at hmem
  | cons x xs ih =>
    simp only [List.countP_cons]
    rcases hstrict with ⟨a, ha, hqa, hpa⟩
    simp only [List.mem_cons] at ha
    rcases ha with rfl | haxs
    · rw [hqa, hpa]
      have hle := countP_le_of_imp xs p q (fun z hz => himp z (List.mem_cons_of_mem a hz))
      simp; omega
    · have hih := ih (fun z hz => himp z (List.mem_cons_of_mem x hz)) ⟨a, haxs, hqa, hpa⟩
      have hx := himp x List.mem_cons_self
      cases hp : p x <;> cases hq : q x
      · simp; omega
      · simp; omega
      · exact False.elim (by simpa [hq] using hx hp)
      · simp; omega

/-- **PROVED (Liu–Gu–Liu Observation 2 for repetition/threshold functions):**
    Any `𝔽₂`-polynomial `p` that vanishes on all inputs of Hamming weight `≤ t` and
    evaluates to `true` on at least one input must have `polyDeg p ≥ t + 1`. -/
theorem polyDeg_ge_of_vanishes_le {d t : Nat} (p : Poly d)
    (hvanish : ∀ x : Fin d → Bool, hammingWeight x ≤ t → evalPoly p x = false)
    (hpos : ∃ x : Fin d → Bool, evalPoly p x = true) :
    t + 1 ≤ polyDeg p := by
  have hex : ∃ w, ∃ x : Fin d → Bool, hammingWeight x = w ∧ evalPoly p x = true := by
    obtain ⟨x, hx⟩ := hpos
    exact ⟨hammingWeight x, x, rfl, hx⟩
  obtain ⟨w₀, ⟨x₀, hw₀, hx₀⟩, hmin⟩ := exists_min_nat _ hex
  have hgt : t < w₀ := by
    by_contra hle
    have := hvanish x₀ (by omega)
    rw [hx₀] at this
    cases this
  let S : List (Fin d) := (List.finRange d).filter (fun i => x₀ i)
  have hnd : S.Nodup := List.Pairwise.filter _ (List.nodup_finRange d)
  have hlen : S.length = w₀ := by
    rw [← hw₀, hammingWeight, List.countP_eq_length_filter]
  have htop : setAll (fun _ => false) S = x₀ := by
    funext j
    rw [setAll_spec]
    have hmem : j ∈ S ↔ x₀ j = true := by
      simp [S, List.mem_filter, List.mem_finRange]
    by_cases h : x₀ j = true
    · simp [hmem.mpr h, h]
    · have hf : x₀ j = false := Bool.eq_false_iff.mpr h
      have hnm : j ∉ S := fun hm => h (hmem.mp hm)
      simp [hnm, hf]
  have hxor_true : xorOverSubset (evalPoly p) S (fun _ => false) = true := by
    apply xorOverSubset_minimal_true (evalPoly p) S hnd (fun _ => false)
    · rw [htop]; exact hx₀
    · intro y hy ⟨j, hjS, hjf⟩
      have hlt_wt : hammingWeight y < w₀ := by
        rw [← hw₀, hammingWeight, hammingWeight]
        apply countP_lt_of_imp_and_strict (List.finRange d) y x₀
        · intro a _ hya
          by_contra hna
          have hnm : a ∉ S := by simp [S, List.mem_filter, hna]
          have := hy a hnm
          rw [hya] at this; cases this
        · refine ⟨j, List.mem_finRange j, ?_, hjf⟩
          exact (List.mem_filter.mp hjS).2
      cases hyt : evalPoly p y
      · rfl
      · have := hmin (hammingWeight y) ⟨y, rfl, hyt⟩
        omega
  by_contra hdeg_lt
  have hxor_false : xorOverSubset (evalPoly p) S (fun _ => false) = false :=
    xorOverSubset_poly_eq_false p S hnd (by omega) (fun _ => false)
  rw [hxor_true] at hxor_false
  cases hxor_false

/-! ### 5c. Adaptive Measurement + Magic decoder model and distance-`d` repetition code bound -/

/-- Exact recovery specification for the distance-`d` bit-flip repetition code at full
    correction radius `t = ⌊(d-1)/2⌋`:
    - any word within Hamming distance `t` of `0^d` decodes to `false`,
    - any word within Hamming distance `t` of `1^d` (i.e. weight `≥ d - t`) decodes to `true`. -/
def IsExactRepCodeDecoder (d : Nat) (f : (Fin d → Bool) → Bool) : Prop :=
  (∀ x : Fin d → Bool, hammingWeight x ≤ (d - 1) / 2 → f x = false) ∧
  (∀ x : Fin d → Bool, d - (d - 1) / 2 ≤ hammingWeight x → f x = true)

/-- Adaptive Measurement + Magic decoder on `d` syndrome/physical bits, faithfully modeling
    Liu–Gu–Liu (arXiv:2612.48678) adaptive interleaving:
    - `affine p hp`: Clifford/affine Boolean computation (`deg ≤ 1`, cost `0`).
    - `cliffordXor a b`: Clifford XOR of two sub-computations.
    - `measure q hq onFalse onTrue`: binary Pauli/affine measurement of `q` (`deg ≤ 1`),
      adaptively branching to `onFalse` or `onTrue` (costs `+1` measurement).
    - `magicAnd a b`: elementary magic gate (Toffoli/AND) multiplying two sub-computations
      (costs `+1` magic gate). -/
inductive AdaptiveDecoder (d : Nat) where
  | affine (p : Poly d) (hp : polyDeg p ≤ 1)
  | cliffordXor (a b : AdaptiveDecoder d)
  | measure (q : Poly d) (hq : polyDeg q ≤ 1) (onFalse onTrue : AdaptiveDecoder d)
  | magicAnd (a b : AdaptiveDecoder d)

/-- Semantics of an `AdaptiveDecoder`. -/
def AdaptiveDecoder.eval {d : Nat} : AdaptiveDecoder d → (Fin d → Bool) → Bool
  | .affine p _, x => evalPoly p x
  | .cliffordXor a b, x => xor (a.eval x) (b.eval x)
  | .measure q _ onFalse onTrue, x => if evalPoly q x then onTrue.eval x else onFalse.eval x
  | .magicAnd a b, x => a.eval x && b.eval x

/-- Worst-case number of binary Pauli measurements `M`. -/
def AdaptiveDecoder.maxM {d : Nat} : AdaptiveDecoder d → Nat
  | .affine _ _ => 0
  | .cliffordXor a b => a.maxM + b.maxM
  | .measure _ _ onFalse onTrue => 1 + max onFalse.maxM onTrue.maxM
  | .magicAnd a b => a.maxM + b.maxM

/-- Worst-case number of elementary magic gates `T`. -/
def AdaptiveDecoder.maxT {d : Nat} : AdaptiveDecoder d → Nat
  | .affine _ _ => 0
  | .cliffordXor a b => a.maxT + b.maxT
  | .measure _ _ onFalse onTrue => max onFalse.maxT onTrue.maxT
  | .magicAnd a b => 1 + a.maxT + b.maxT

/-- Worst-case combined cost `M + T` along any execution branch. -/
def AdaptiveDecoder.totalCost {d : Nat} : AdaptiveDecoder d → Nat
  | .affine _ _ => 0
  | .cliffordXor a b => a.totalCost + b.totalCost
  | .measure _ _ onFalse onTrue => 1 + max onFalse.totalCost onTrue.totalCost
  | .magicAnd a b => 1 + a.totalCost + b.totalCost

theorem AdaptiveDecoder.totalCost_le_maxM_add_maxT {d : Nat} (D : AdaptiveDecoder d) :
    D.totalCost ≤ D.maxM + D.maxT := by
  induction D with
  | affine _ _ => simp [totalCost, maxM, maxT]
  | cliffordXor a b iha ihb => simp [totalCost, maxM, maxT]; omega
  | measure q _ f t ihf iht => simp [totalCost, maxM, maxT]; omega
  | magicAnd a b iha ihb => simp [totalCost, maxM, maxT]; omega

/-- **PROVED (Liu–Gu–Liu Appendix A.1 degree upper bound):**
    Every `AdaptiveDecoder d` computes an `𝔽₂`-polynomial of degree at most `D.totalCost + 1`
    (and hence at most `D.maxM + D.maxT + 1`). -/
theorem AdaptiveDecoder.exists_poly_deg_le {d : Nat} (D : AdaptiveDecoder d) :
    ∃ p : Poly d, (∀ x, evalPoly p x = D.eval x) ∧ polyDeg p ≤ D.totalCost + 1 := by
  induction D with
  | affine p hp =>
    exact ⟨p, fun _ => rfl, by simp [totalCost]; omega⟩
  | cliffordXor a b iha ihb =>
    obtain ⟨pa, hea, hda⟩ := iha
    obtain ⟨pb, heb, hdb⟩ := ihb
    refine ⟨pa ++ pb, fun x => ?_, ?_⟩
    · simp [eval, evalPoly_append, hea, heb]
    · rw [polyDeg_append]; simp [totalCost]; omega
  | measure q hq f t ihf iht =>
    obtain ⟨pf, hef, hdf⟩ := ihf
    obtain ⟨pt, het, hdt⟩ := iht
    refine ⟨pf ++ polyMul q (pt ++ pf), fun x => ?_, ?_⟩
    · simp only [eval, evalPoly_append, evalPoly_polyMul, hef, het]
      cases evalPoly q x <;> cases f.eval x <;> cases t.eval x <;> rfl
    · rw [polyDeg_append]
      have hmul := polyDeg_polyMul_le q (pt ++ pf)
      rw [polyDeg_append] at hmul
      simp [totalCost]; omega
  | magicAnd a b iha ihb =>
    obtain ⟨pa, hea, hda⟩ := iha
    obtain ⟨pb, heb, hdb⟩ := ihb
    refine ⟨polyMul pa pb, fun x => ?_, ?_⟩
    · simp [eval, evalPoly_polyMul, hea, heb]
    · have hmul := polyDeg_polyMul_le pa pb
      simp [totalCost]; omega

private theorem countP_const_true {α : Type} (l : List α) :
    l.countP (fun _ => true) = l.length := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [List.countP_cons, ih]

private theorem hammingWeight_allTrue (d : Nat) :
    hammingWeight (fun _ : Fin d => true) = d := by
  rw [hammingWeight, countP_const_true, List.length_finRange]

/-- **PROVED (Faithful repetition-code magic-plus-measurements bound):**
    For every distance `d ≥ 1` and every exact radius-`⌊(d-1)/2⌋` adaptive decoder
    `D : AdaptiveDecoder d` of the distance-`d` bit-flip repetition code:
    `⌊(d-1)/2⌋ ≤ D.totalCost ≤ D.maxM + D.maxT`,
    and consequently `d ≤ 2 * (D.maxM + D.maxT) + 2`. -/
theorem repCode_adaptive_recovery_cost_ge (d : Nat) (hd : 1 ≤ d) (D : AdaptiveDecoder d)
    (hexact : IsExactRepCodeDecoder d D.eval) :
    (d - 1) / 2 ≤ D.totalCost ∧
    (d - 1) / 2 ≤ D.maxM + D.maxT ∧
    d ≤ 2 * (D.maxM + D.maxT) + 2 := by
  obtain ⟨p, hp_eval, hp_deg⟩ := D.exists_poly_deg_le
  have hvanish : ∀ x, hammingWeight x ≤ (d - 1) / 2 → evalPoly p x = false := by
    intro x hx
    rw [hp_eval]
    exact hexact.1 x hx
  have hpos : ∃ x : Fin d → Bool, evalPoly p x = true := by
    refine ⟨fun _ => true, ?_⟩
    rw [hp_eval]
    apply hexact.2
    rw [hammingWeight_allTrue]
    omega
  have hdeg_ge := polyDeg_ge_of_vanishes_le p hvanish hpos
  have hle := D.totalCost_le_maxM_add_maxT
  omega

/-! ### 5d. Semantic recovery complexity `repCodeRecoveryComplexity d` (upper + lower bounds) -/

/-- Build a measurement-only decision tree on the remaining coordinates `l` that outputs
    `f` on every input (cost `M = l.length, T = 0`). -/
def fullMeasureTree {d : Nat} (f : (Fin d → Bool) → Bool) :
    List (Fin d) → (Fin d → Bool) → AdaptiveDecoder d
  | [], assign =>
    if f assign then .affine [[]] (by simp [polyDeg])
    else .affine [] (by simp [polyDeg])
  | i :: rest, assign =>
    .measure [[i]] (by simp [polyDeg])
      (fullMeasureTree f rest (setBit assign i false))
      (fullMeasureTree f rest (setBit assign i true))

private theorem fullMeasureTree_totalCost {d : Nat} (f : (Fin d → Bool) → Bool)
    (l : List (Fin d)) (assign : Fin d → Bool) :
    (fullMeasureTree f l assign).totalCost = l.length := by
  induction l generalizing assign with
  | nil =>
    simp only [fullMeasureTree]
    split <;> rfl
  | cons i rest ih =>
    simp only [fullMeasureTree, AdaptiveDecoder.totalCost, ih, List.length_cons]
    omega

private theorem fullMeasureTree_eval {d : Nat} (f : (Fin d → Bool) → Bool)
    (l : List (Fin d)) (assign x : Fin d → Bool)
    (hagree : ∀ j, j ∉ l → assign j = x j) :
    (fullMeasureTree f l assign).eval x = f x := by
  induction l generalizing assign with
  | nil =>
    have heq : assign = x := funext fun j => hagree j (by simp)
    subst heq
    simp only [fullMeasureTree]
    cases hf : f assign <;> simp [AdaptiveDecoder.eval, evalPoly, evalMono]
  | cons i rest ih =>
    simp only [fullMeasureTree, AdaptiveDecoder.eval, evalPoly, evalMono,
      List.foldl_cons, List.foldl_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.false_xor]
    cases hxi : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih
      intro j hj
      by_cases hji : j = i
      · subst hji; rw [setBit_same, hxi]
      · rw [setBit_ne assign hji]
        exact hagree j (by simp [hji, hj])
    · simp only [↓reduceIte]
      apply ih
      intro j hj
      by_cases hji : j = i
      · subst hji; rw [setBit_same, hxi]
      · rw [setBit_ne assign hji]
        exact hagree j (by simp [hji, hj])

/-- Every distance-`d` repetition code (`d ≥ 1`) admits an exact `AdaptiveDecoder d` of total cost `d`. -/
theorem exists_exact_repCode_decoder (d : Nat) (hd : 1 ≤ d) :
    ∃ D : AdaptiveDecoder d, IsExactRepCodeDecoder d D.eval ∧ D.totalCost ≤ d := by
  let maj : (Fin d → Bool) → Bool := fun x => decide ((d - 1) / 2 < hammingWeight x)
  refine ⟨fullMeasureTree maj (List.finRange d) (fun _ => false), ?_, ?_⟩
  · have hev : ∀ x, (fullMeasureTree maj (List.finRange d) (fun _ => false)).eval x = maj x :=
      fun x => fullMeasureTree_eval maj (List.finRange d) (fun _ => false) x
        (fun j hj => False.elim (hj (List.mem_finRange j)))
    constructor
    · intro x hx
      rw [hev x]
      simp [maj]; omega
    · intro x hx
      rw [hev x]
      simp [maj]; omega
  · rw [fullMeasureTree_totalCost, List.length_finRange]
    exact Nat.le_refl d

/-- **Semantic recovery complexity** of the distance-`d` repetition code (`d ≥ 1`, analogous to
    `ℛ_t(𝒞)` in Liu–Gu–Liu arXiv:2612.48678): the minimum worst-case `M + T` over all exact
    radius-`⌊(d-1)/2⌋` adaptive decoders. -/
noncomputable def repCodeRecoveryComplexity (d : Nat) (hd : 1 ≤ d) : Nat :=
  Classical.choose
    (exists_min_nat (fun c => ∃ D : AdaptiveDecoder d, IsExactRepCodeDecoder d D.eval ∧ D.totalCost = c)
      (by obtain ⟨D, hD, _⟩ := exists_exact_repCode_decoder d hd; exact ⟨D.totalCost, D, hD, rfl⟩))

/-- **PROVED (`Θ(d)` scaling for the distance-`d` repetition code):**
    For every `d ≥ 1`, the semantic recovery complexity of the distance-`d` bit-flip repetition
    code satisfies `⌊(d-1)/2⌋ ≤ repCodeRecoveryComplexity d hd ≤ d`. -/
theorem repCodeRecoveryComplexity_bounds (d : Nat) (hd : 1 ≤ d) :
    (d - 1) / 2 ≤ repCodeRecoveryComplexity d hd ∧ repCodeRecoveryComplexity d hd ≤ d := by
  unfold repCodeRecoveryComplexity
  have hspec := Classical.choose_spec
    (exists_min_nat (fun c => ∃ D : AdaptiveDecoder d, IsExactRepCodeDecoder d D.eval ∧ D.totalCost = c)
      (by obtain ⟨D, hD, _⟩ := exists_exact_repCode_decoder d hd; exact ⟨D.totalCost, D, hD, rfl⟩))
  constructor
  · obtain ⟨D, hD, hcost⟩ := hspec.1
    rw [← hcost]
    exact (repCode_adaptive_recovery_cost_ge d hd D hD).1
  · obtain ⟨D, hD, hle⟩ := exists_exact_repCode_decoder d hd
    exact Nat.le_trans (hspec.2 D.totalCost ⟨D, hD, rfl⟩) hle

/-! ### 5e. General `[[n, k, d]]` stabilizer-code bound (explicit hypothesis structure, NOT an axiom) -/

/-- Explicit hypothesis structure capturing Theorem 1 of Liu, Gu, and Liu (arXiv:2612.48678)
    for a general `[[n, k, d]]` stabilizer code with `k ≥ 1` and `d ≥ 3`.
    Stated as a `structure` parameter (NOT a Lean axiom) so downstream consequences remain
    explicitly conditional on the full quantum stabilizer-code theorem. -/
structure StabilizerRecoveryHypothesis where
  n : Nat
  k : Nat
  d : Nat
  hk : 1 ≤ k
  hd : 3 ≤ d
  /-- Abstract predicate: there exists an exact radius-`⌊(d-1)/2⌋` adaptive decoder
      using at most `M` binary Pauli measurements and `T` elementary magic gates. -/
  hasExactDecoder : Nat → Nat → Prop
  /-- At least one exact decoder exists. -/
  inhabited : ∃ M T, hasExactDecoder M T
  /-- Liu–Gu–Liu Theorem 1 (Eq. 1): `M + T ≥ 2t` universally (with `t = ⌊(d-1)/2⌋`),
      and `M + T ≥ 2t + k` when `2^M ≤ t`. -/
  theorem1_base : ∀ M T, hasExactDecoder M T → 2 * ((d - 1) / 2) ≤ M + T
  theorem1_lowM : ∀ M T, hasExactDecoder M T → 2 ^ M ≤ (d - 1) / 2 →
    2 * ((d - 1) / 2) + k ≤ M + T

/-- Semantic recovery complexity `ℛ_t(𝒞) := min { M + T | hasExactDecoder M T }` of any
    stabilizer code satisfying `StabilizerRecoveryHypothesis`. -/
noncomputable def StabilizerRecoveryHypothesis.recoveryComplexity
    (H : StabilizerRecoveryHypothesis) : Nat :=
  Classical.choose
    (exists_min_nat (fun c => ∃ M T, H.hasExactDecoder M T ∧ M + T = c)
      (by obtain ⟨M, T, h⟩ := H.inhabited; exact ⟨M + T, M, T, h, rfl⟩))

/-- Conditional consequence of `StabilizerRecoveryHypothesis`:
    `ℛ_t(𝒞) ≥ 2 * ⌊(d-1)/2⌋`, and `d - 2 ≤ ℛ_t(𝒞)`. -/
theorem StabilizerRecoveryHypothesis.recoveryComplexity_ge
    (H : StabilizerRecoveryHypothesis) :
    2 * ((H.d - 1) / 2) ≤ H.recoveryComplexity ∧ H.d - 2 ≤ H.recoveryComplexity := by
  unfold StabilizerRecoveryHypothesis.recoveryComplexity
  have hspec := Classical.choose_spec
    (exists_min_nat (fun c => ∃ M T, H.hasExactDecoder M T ∧ M + T = c)
      (by obtain ⟨M, T, h⟩ := H.inhabited; exact ⟨M + T, M, T, h, rfl⟩))
  obtain ⟨M, T, hdec, hsum⟩ := hspec.1
  have hbase := H.theorem1_base M T hdec
  have hd := H.hd
  omega

#print axioms polyDeg_ge_of_vanishes_le
#print axioms AdaptiveDecoder.exists_poly_deg_le
#print axioms repCode_adaptive_recovery_cost_ge
#print axioms exists_exact_repCode_decoder
#print axioms repCodeRecoveryComplexity_bounds
#print axioms StabilizerRecoveryHypothesis.recoveryComplexity_ge

end FalsifierDSL
end PvsBQP
