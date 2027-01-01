import MaxCDPS
import StabRankDecider

/-!
# AmbidextrousCDPS: Ambidextrous Register CDPS, Five Distinguished Constants, and Prime Peat

This artifact gathers three items requested by Heywood into one tight, sorry-free Lean file
on `falsifier-dsl-v2`, using his terminology:
* **lurch-launch** = instantiation (constructing the concrete syntactic fragment, checker,
  witness, and data structures),
* **land-latch** = formalization (proving soundness, exactness on the fragment, witness
  nontriviality, and bracket non-integrality in Lean's kernel).

## 1. Ambidextrous register (lurch-launch & land-latch)
An **ambidextrous register** partitions a family's wires into two disjoint lanes:
* **Arithmetic lane `A`**: the family's persistent global wires (`d.globalWires`).
* **Boolean lane `B`**: all wires statically disjoint from `A` (`wireExprDisjointFrom`).

Ordinary `x` and `cnot` gates must keep each lane closed (no cross-lane `cnot`).
The **only** gates allowed to bridge lane `A` and lane `B` are **Toffoli** and **H**.
To land-latch soundness (`decideAmbidextrous d = true → UniformP d.inducedLang`), we
require the bridging Toffoli/H gates to satisfy the bridge-budget check `decideWidenedCDP`,
which certifies `UniformP` via the existing widened pillars in `WidenedCDP.lean`:
* `SplitLogToffoli` (`compileSplitLogToffoli`, classical-then-Clifford phase separation),
* `LogToffoli` (`compileLogToffoli`, constant Toffoli bridge budget),
* `LogHadamard` (`LogHadamardCompiler.compile`, constant Hadamard bridge budget).

**Honest attribution:** `ambidextrousCDPS` does **not** prove a new classical simulation
algorithm; it is a syntactic specialization of `widenedCDPS` whose soundness is certified
by `decideWidenedCDP_in_uniformP`. Its concrete witness `ambidextrousWitness` has
`ambidextrousCDPS.decide = true` (by `rfl`), induces a nontrivial language in `UniformP`,
and is strictly incomparable with `fullPillarCDPS`, `constToffoliCDPS`, and `hFreeCDPS`.

## 2. Five distinguished constants (`π`, `e`, `e^π`, `π^e`, `log π`)
This repository is pure Lean 4 without Mathlib (no `Real.pi`, `Real.exp`, `Real.log`).
We therefore encode the five constants as documented data (`fiveDistinguishedConstants`)
with an explicit `ArithStatus` enum and literature citations—**not** as axioms and **not**
as claimed theorems over `ℝ`:
* `π`, `e`, `e^π` are transcendental (Lindemann 1882; Hermite 1873; Gelfond–Schneider 1934).
* `π^e` and `log π` (natural log) are **OPEN**: not even known to be irrational.
* All five are non-integers. We prove `all_five_nonInteger_of_bracket`: each constant's
  standard decimal rational bracket `(loNum/den, hiNum/den)` lies strictly between
  consecutive integers `floorVal` and `floorVal + 1`, so no integer falls inside it.

## 3. Prime peat (open geometric question, not a claim)
Section 3 records Heywood's **prime peat** metaphor strictly as an open geometric question
(`PrimePeatOpenQuestion : Prop`), with no axiom, no sorry, and no claim of truth or falsity.

**Honest caveat:** Completeness of `ambidextrousCDPS` is per fragment. A `false` verdict
means "outside the ambidextrous fragment", not "outside `P`". `P` vs `BQP` stays open.
-/

namespace PvsBQP
namespace FalsifierDSL

/-! ## 1. Ambidextrous Register: Lurch-Launch (Instantiation) & Land-Latch (Formalization) -/

/-- Wire expression statically inside the **Arithmetic lane `A`** (`laneA = d.globalWires`). -/
def wireInArithLane (laneA : List Nat) : WireExpr → Bool
  | .const k => laneA.contains k
  | _ => false

/-- Wire expression statically inside the **Boolean lane `B`** (disjoint from `laneA` for
    every input length `n` and loop index `i`, assuming total width `m ≥ minM`). -/
def wireInBoolLane (laneA : List Nat) (minM : Nat) (w : WireExpr) : Bool :=
  wireExprDisjointFrom laneA minM w

/-- A raw gate keeps the Arithmetic lane `A` and Boolean lane `B` closed:
    * `x t` stays inside `A` or inside `B`;
    * `cnot c t` stays strictly inside `A` or strictly inside `B` (no cross-lane `cnot`).
    `h` and `toffoli` are classified separately as bridge gates. -/
def RawGateGen.isLaneClosed (laneA : List Nat) (minM : Nat) : RawGateGen → Bool
  | .x t => wireInArithLane laneA t || wireInBoolLane laneA minM t
  | .cnot c t =>
      (wireInArithLane laneA c && wireInArithLane laneA t) ||
      (wireInBoolLane laneA minM c && wireInBoolLane laneA minM t)
  | .h _ => false
  | .toffoli _ _ _ => false

/-- The two gates permitted to bridge Arithmetic lane `A` and Boolean lane `B`:
    **Toffoli** and **H**. -/
def RawGateGen.isBridgeGate : RawGateGen → Bool
  | .h _ => true
  | .toffoli _ _ _ => true
  | _ => false

/-- A raw gate obeys the ambidextrous-register discipline iff it either keeps each lane
    closed (`x`, intra-lane `cnot`) or is a Toffoli/H bridge gate. -/
def RawGateGen.isAmbidextrousOK (laneA : List Nat) (minM : Nat) (g : RawGateGen) : Bool :=
  g.isLaneClosed laneA minM || g.isBridgeGate

/-- Block-level ambidextrous check: `rawLoop` blocks whose body gates all obey the
    ambidextrous-register lane/bridge discipline. -/
def GenBlock.isAmbidextrousOK (laneA : List Nat) (minM : Nat) : GenBlock → Bool
  | .rawLoop _ body => body.all (RawGateGen.isAmbidextrousOK laneA minM)
  | _ => false

/-- Syntactic ambidextrous-register structure check on `GenFam`:
    1. Non-empty, duplicate-free Arithmetic lane `A = d.globalWires`;
    2. Every block obeys the lane-closure + Toffoli/H-bridge discipline. -/
def isAmbidextrousRegister (d : GenFam) : Bool :=
  !d.globalWires.isEmpty &&
  listNodupNat d.globalWires &&
  d.blocks.all (GenBlock.isAmbidextrousOK d.globalWires d.ancSpec.minConst)

/-- Decider for the ambidextrous-register CDPS fragment:
    ambidextrous lane/bridge structure AND a certified bridge budget (`decideWidenedCDP`,
    backed by `SplitLogToffoli`, `LogToffoli`, and `LogHadamard`). -/
def decideAmbidextrous (d : GenFam) : Bool :=
  isAmbidextrousRegister d && decideWidenedCDP d

/-- **LAND-LATCH (Soundness):** every family accepted by `decideAmbidextrous` induces a
    language in `UniformP`, certified via `decideWidenedCDP_in_uniformP`. -/
theorem ambidextrous_in_uniformP (d : GenFam) (h : decideAmbidextrous d = true) :
    UniformP d.inducedLang := by
  simp only [decideAmbidextrous, Bool.and_eq_true] at h
  exact decideWidenedCDP_in_uniformP d h.2

/-- Both-ways exactness on the ambidextrous fragment. -/
theorem ambidextrous_decides_uniformP_both_ways (d : GenFam)
    (h : decideAmbidextrous d = true) :
    decideAmbidextrous d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => ambidextrous_in_uniformP d h, fun _ => h⟩

/-- The **ambidextrous-register CDPS** instance. -/
def ambidextrousCDPS : CDPS :=
  CDPS.ofChecker decideAmbidextrous ambidextrous_in_uniformP
    ambidextrous_decides_uniformP_both_ways

/-- Horizon law: `ambidextrousCDPS.decide d = true ↔ ambidextrousCDPS.fragment d`. -/
theorem ambidextrousCDPS_decide_iff_fragment (d : GenFam) :
    ambidextrousCDPS.decide d = true ↔ ambidextrousCDPS.fragment d :=
  ambidextrousCDPS.decide_iff_fragment d

/-- Soundness exported directly on `ambidextrousCDPS`. -/
theorem ambidextrousCDPS_sound (d : GenFam) (h : ambidextrousCDPS.decide d = true) :
    UniformP d.inducedLang :=
  ambidextrousCDPS.sound d h

/-! ### Concrete Nontrivial Accepted Witness & Incomparability -/

/-- **LURCH-LAUNCH (Concrete witness):** an ambidextrous family with:
    * `ancSpec = 2` (ancillas on wires `0, 1`; for `n ≥ 1`, input bit `x[0]` is wire `2`);
    * Arithmetic lane `A = [0, 2]`; Boolean lane `B` = wire `1` and `loopPlus 3` (`≥ 3`);
    * Block 1 (`n` iterations): intra-lane-A `cnot 2 0`, intra-lane-B `x (i + 3)`, and
      Toffoli bridge `toffoli 2 0 1` from lane `A` into lane `B`;
    * Block 2 (`1` iteration): Hadamard bridge `h 1` on lane `B`.
    * Output wire `2` (`x[0]` for `n ≥ 1`) is never targeted by any gate. -/
def ambidextrousWitness : GenFam where
  ancSpec := { coeff := 0, degree := 0, minConst := 2 }
  outputExpr := .const 2
  globalWires := [0, 2]
  blocks := [
    .rawLoop { coeff := 1, degree := 1, minConst := 0 } [
      .cnot (.const 2) (.const 0),
      .x (.loopPlus 3),
      .toffoli (.const 2) (.const 0) (.const 1)
    ],
    .rawLoop { coeff := 0, degree := 0, minConst := 1 } [
      .h (.const 1)
    ]
  ]

/-- `ambidextrousCDPS` accepts `ambidextrousWitness` by `rfl`. -/
theorem ambidextrousCDPS_accepts_witness :
    ambidextrousCDPS.decide ambidextrousWitness = true := rfl

/-- Therefore `ambidextrousWitness.inducedLang` is in `UniformP`. -/
theorem ambidextrousWitness_in_uniformP :
    UniformP ambidextrousWitness.inducedLang :=
  ambidextrousCDPS_sound ambidextrousWitness ambidextrousCDPS_accepts_witness

private theorem ambidextrousWitness_anc (n : Nat) :
    ambidextrousWitness.actualAncillas n = 2 := rfl

private theorem ambidextrousWitness_output (n : Nat) (hn : 1 ≤ n) :
    (ambidextrousWitness.eval n).output.val = 2 := by
  unfold GenFam.eval
  simp only [ambidextrousWitness_anc]
  have hm : 2 < n + 2 := by omega
  change (if h : 2 < n + 2 then (⟨2, h⟩ : Fin (n + 2)) else _).val = 2
  simp [hm]

private theorem emit_cnot_avoids {m : Nat} (o : Fin m) (i : Nat) (c t : WireExpr)
    (ho : o.val = 2) (ht : t.eval m i ≠ 2) :
    AvoidsTarget o ((RawGateGen.cnot c t).emit (m := m) i) := by
  intro g hg
  simp only [RawGateGen.emit] at hg
  split at hg
  · split at hg
    · simp only [List.mem_singleton] at hg
      subst hg
      rename_i hc ht' _
      simp only [finWire] at *
      split at ht'
      · simp only [Option.some.injEq] at ht'
        intro heq
        have hval : t.eval m i = o.val := by rw [← heq]; exact congrArg Fin.val ht'
        exact ht (hval.trans ho)
      · cases ht'
    · simp at hg
  · simp at hg

private theorem emit_x_avoids {m : Nat} (o : Fin m) (i : Nat) (t : WireExpr)
    (ho : o.val = 2) (ht : t.eval m i ≠ 2) :
    AvoidsTarget o ((RawGateGen.x t).emit (m := m) i) := by
  intro g hg
  simp only [RawGateGen.emit] at hg
  split at hg
  · simp only [List.mem_singleton] at hg
    subst hg
    rename_i ht'
    simp only [finWire] at *
    split at ht'
    · simp only [Option.some.injEq] at ht'
      intro heq
      have hval : t.eval m i = o.val := by rw [← heq]; exact congrArg Fin.val ht'
      exact ht (hval.trans ho)
    · cases ht'
  · simp at hg

private theorem emit_toffoli_avoids_two {m : Nat} (o : Fin m) (i : Nat) (c1 c2 t : WireExpr)
    (ho : o.val = 2) (ht : t.eval m i ≠ 2) :
    AvoidsTarget o ((RawGateGen.toffoli c1 c2 t).emit (m := m) i) := by
  intro g hg
  simp only [RawGateGen.emit] at hg
  split at hg
  · split at hg
    · simp only [List.mem_singleton] at hg
      subst hg
      rename_i _ _ ht' _
      simp only [finWire] at *
      split at ht'
      · simp only [Option.some.injEq] at ht'
        intro heq
        have hval : t.eval m i = o.val := by rw [← heq]; exact congrArg Fin.val ht'
        exact ht (hval.trans ho)
      · cases ht'
    · simp at hg
  · simp at hg

private theorem emit_h_avoids_two {m : Nat} (o : Fin m) (i : Nat) (t : WireExpr)
    (ho : o.val = 2) (ht : t.eval m i ≠ 2) :
    AvoidsTarget o ((RawGateGen.h t).emit (m := m) i) := by
  intro g hg
  simp only [RawGateGen.emit] at hg
  split at hg
  · simp only [List.mem_singleton] at hg
    subst hg
    rename_i ht'
    simp only [finWire] at *
    split at ht'
    · simp only [Option.some.injEq] at ht'
      intro heq
      have hval : t.eval m i = o.val := by rw [← heq]; exact congrArg Fin.val ht'
      exact ht (hval.trans ho)
    · cases ht'
  · simp at hg

private theorem ambidextrousWitness_avoids (n : Nat) (hn : 1 ≤ n) :
    AvoidsTarget (ambidextrousWitness.eval n).output (ambidextrousWitness.eval n).gates := by
  have hout := ambidextrousWitness_output n hn
  show AvoidsTarget _ ((ambidextrousWitness.blocks).flatMap
    (GenBlock.emit (m := n + ambidextrousWitness.actualAncillas n) n))
  apply avoidsTarget_flatMap
  intro b hb
  simp only [ambidextrousWitness, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · simp only [GenBlock.emit]
    apply avoidsTarget_flatMap
    intro i _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply avoidsTarget_append
    · exact emit_cnot_avoids _ _ _ _ hout (by simp [WireExpr.eval])
    · apply avoidsTarget_append
      · exact emit_x_avoids _ _ _ hout (by simp [WireExpr.eval])
      · exact emit_toffoli_avoids_two _ _ _ _ _ hout (by simp [WireExpr.eval])
  · simp only [GenBlock.emit]
    apply avoidsTarget_flatMap
    intro i _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact emit_h_avoids_two _ _ _ hout (by simp [WireExpr.eval])

/-- On `[true]`, `ambidextrousWitness` accepts (output wire `2` carries `x[0] = true`). -/
theorem ambidextrousWitness_accepts_true :
    ambidextrousWitness.inducedLang [true] := by
  show accepts (runQuantum (ambidextrousWitness.eval 1) (Bits.ofList [true]))
    (ambidextrousWitness.eval 1).output
  rw [accepts_iff_of_avoidsTarget _ _ (ambidextrousWitness_avoids 1 (by decide))]
  decide

/-- On `[false]`, `ambidextrousWitness` rejects (output wire `2` carries `x[0] = false`). -/
theorem ambidextrousWitness_rejects_false :
    ¬ ambidextrousWitness.inducedLang [false] := by
  show ¬ accepts (runQuantum (ambidextrousWitness.eval 1) (Bits.ofList [false]))
    (ambidextrousWitness.eval 1).output
  rw [accepts_iff_of_avoidsTarget _ _ (ambidextrousWitness_avoids 1 (by decide))]
  decide

/-- **LAND-LATCH (Nontriviality):** `ambidextrousWitness.inducedLang` accepts some input
    and rejects some input. -/
theorem ambidextrousWitness_nontrivial :
    (∃ x : List Bool, ambidextrousWitness.inducedLang x) ∧
    (∃ y : List Bool, ¬ ambidextrousWitness.inducedLang y) :=
  ⟨⟨[true], ambidextrousWitness_accepts_true⟩, ⟨[false], ambidextrousWitness_rejects_false⟩⟩

/-- `ambidextrousWitness` is rejected by `fullPillarCDPS`, `constToffoliCDPS`, and
    `hFreeCDPS` (all by `rfl`), while `ambidextrousCDPS` rejects `emptyAncillaOutput`
    (empty arithmetic lane) and `mgHouse4LinearDemo` (non-`rawLoop` block).
    Hence `ambidextrousCDPS` is strictly incomparable with each of those three systems. -/
theorem fullPillarCDPS_rejects_ambidextrousWitness :
    fullPillarCDPS.decide ambidextrousWitness = false := rfl

theorem constToffoliCDPS_rejects_ambidextrousWitness :
    constToffoliCDPS.decide ambidextrousWitness = false := rfl

theorem hFreeCDPS_rejects_ambidextrousWitness :
    hFreeCDPS.decide ambidextrousWitness = false := rfl

theorem ambidextrousCDPS_rejects_emptyAncillaOutput :
    ambidextrousCDPS.decide emptyAncillaOutput = false := rfl

theorem ambidextrousCDPS_rejects_mgHouse4LinearDemo :
    ambidextrousCDPS.decide mgHouse4LinearDemo = false := rfl

theorem fullPillarCDPS_accepts_mgHouse4LinearDemo :
    fullPillarCDPS.decide mgHouse4LinearDemo = true := rfl

/-! ## 2. Five Distinguished Constants (`π`, `e`, `e^π`, `π^e`, `log π`) -/

/-- Accurate arithmetic status in the mathematical literature.
    Note: `openIrrationality` explicitly means **not even known to be irrational**;
    we never claim `π^e` or `log π` is irrational or transcendental. -/
inductive ArithStatus where
  | transcendental
  | openIrrationality
  deriving DecidableEq, Repr

/-- Documented entry for one of the five distinguished constants, with its literature
    status, citation, and a standard decimal rational bracket `(loNum/den, hiNum/den)`
    lying strictly between consecutive integers `floorVal` and `floorVal + 1`.

    **Honesty note:** Because this repository does not depend on Mathlib, the transcendental
    classifications and decimal brackets are recorded as documented data, **not** proved as
    theorems over `ℝ` and **not** introduced as axioms. What IS proved in Lean below is
    `no_int_in_bracket`: every rational bracket strictly between `floorVal` and `floorVal + 1`
    contains no integer. -/
structure DistinguishedConstant where
  name : String
  symbol : String
  status : ArithStatus
  citation : String
  floorVal : Int
  loNum : Int
  hiNum : Int
  den : Nat
  deriving DecidableEq, Repr

def constPi : DistinguishedConstant where
  name := "pi"
  symbol := "π"
  status := .transcendental
  citation := "Lindemann (1882): π is transcendental (hence irrational and non-integer)."
  floorVal := 3
  loNum := 314
  hiNum := 315
  den := 100

def constE : DistinguishedConstant where
  name := "e"
  symbol := "e"
  status := .transcendental
  citation := "Hermite (1873): e is transcendental (hence irrational and non-integer)."
  floorVal := 2
  loNum := 271
  hiNum := 272
  den := 100

def constEPi : DistinguishedConstant where
  name := "e_pow_pi"
  symbol := "e^π"
  status := .transcendental
  citation := "Gelfond–Schneider (1934): e^π = (-1)^(-i) is transcendental (Gelfond's constant)."
  floorVal := 23
  loNum := 2314
  hiNum := 2315
  den := 100

def constPiE : DistinguishedConstant where
  name := "pi_pow_e"
  symbol := "π^e"
  status := .openIrrationality
  citation := "OPEN: π^e ≈ 22.459... is non-integer, but not even known to be irrational."
  floorVal := 22
  loNum := 2245
  hiNum := 2246
  den := 100

def constLogPi : DistinguishedConstant where
  name := "log_pi"
  symbol := "log π"
  status := .openIrrationality
  citation := "OPEN: log π (natural log) ≈ 1.1447... is non-integer, but not even known to be irrational."
  floorVal := 1
  loNum := 114
  hiNum := 115
  den := 100

/-- The distinguished set of five constants: `{π, e, e^π, π^e, log π}`. -/
def fiveDistinguishedConstants : List DistinguishedConstant :=
  [constPi, constE, constEPi, constPiE, constLogPi]

theorem fiveDistinguishedConstants_length :
    fiveDistinguishedConstants.length = 5 := rfl

/-- Exact integer-arithmetic condition stating that `(loNum/den, hiNum/den)` is a valid
    non-empty open rational interval strictly inside `(floorVal, floorVal + 1)`. -/
def DistinguishedConstant.bracketExcludesInts (c : DistinguishedConstant) : Prop :=
  0 < c.den ∧
  c.floorVal * (c.den : Int) < c.loNum ∧
  c.loNum < c.hiNum ∧
  c.hiNum < (c.floorVal + 1) * (c.den : Int)

/-- **PROVED:** if a constant's bracket lies strictly inside `(floorVal, floorVal + 1)`,
    then no integer `z` lies in the closed interval `[loNum/den, hiNum/den]`. -/
theorem no_int_in_bracket (c : DistinguishedConstant) (hc : c.bracketExcludesInts) :
    ∀ z : Int, ¬ (c.loNum ≤ z * (c.den : Int) ∧ z * (c.den : Int) ≤ c.hiNum) := by
  rcases hc with ⟨hden, hlo, _, hhi⟩
  intro z ⟨hzlo, hzhi⟩
  have h1 : c.floorVal * (c.den : Int) < z * (c.den : Int) := Int.lt_of_lt_of_le hlo hzlo
  have h2 : z * (c.den : Int) < (c.floorVal + 1) * (c.den : Int) := Int.lt_of_le_of_lt hzhi hhi
  have hd : (0 : Int) < (c.den : Int) := by omega
  have hlt1 : c.floorVal < z := by
    by_contra h
    have hle : z ≤ c.floorVal := Int.not_lt.mp h
    have hmul : z * (c.den : Int) ≤ c.floorVal * (c.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hd)
    omega
  have hlt2 : z < c.floorVal + 1 := by
    by_contra h
    have hle : c.floorVal + 1 ≤ z := Int.not_lt.mp h
    have hmul : (c.floorVal + 1) * (c.den : Int) ≤ z * (c.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hd)
    omega
  omega

/-- **PROVED:** all five distinguished constants have valid non-integer brackets. -/
theorem all_five_brackets_exclude_ints :
    ∀ c ∈ fiveDistinguishedConstants, c.bracketExcludesInts := by
  intro c hc
  simp only [fiveDistinguishedConstants, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

/-- **PROVED:** no integer lies in any of the five constants' rational brackets. -/
theorem all_five_nonInteger_of_bracket :
    ∀ c ∈ fiveDistinguishedConstants, ∀ z : Int,
      ¬ (c.loNum ≤ z * (c.den : Int) ∧ z * (c.den : Int) ≤ c.hiNum) :=
  fun c hc => no_int_in_bracket c (all_five_brackets_exclude_ints c hc)

/-- Exactly 3 of the 5 are known transcendental (`π, e, e^π`), and 2 are open (`π^e, log π`). -/
theorem distinguished_status_counts :
    (fiveDistinguishedConstants.filter (fun c => c.status == .transcendental)).length = 3 ∧
    (fiveDistinguishedConstants.filter (fun c => c.status == .openIrrationality)).length = 2 :=
  ⟨rfl, rfl⟩

/-! ## 3. Prime Peat: Open Geometric Question (Not a Claim)

Heywood's **prime peat** metaphor pictures prime-indexed structure as a compressed,
layered geometric substrate ("peat") underneath arithmetic-to-Boolean register bridges:
as layers accumulate, local syntactic normalizers see only shallow windows, whereas a
global geometric invariant might track the accumulated depth of irreducible prime-like
obstructions.

**Status: OPEN GEOMETRIC QUESTION, NOT A CLAIM.**
We introduce no axiom, no sorry, and no assertion of truth or falsity. Below is a single
`Prop` definition stating the open question cleanly inside the `CDPS` framework:
does there exist a computable geometric invariant `Φ : GenFam → Nat` (a "peat depth")
that strictly refines `ambidextrousCDPS` while remaining sound for `UniformP`?
-/

/-- **OPEN QUESTION (not a claim, not an axiom):** whether there exists a computable
    geometric depth invariant `Φ : GenFam → Nat` whose zero-depth stratum strictly extends
    `ambidextrousCDPS` while remaining sound for `UniformP`. -/
def PrimePeatOpenQuestion : Prop :=
  ∃ Φ : GenFam → Nat,
    (∀ d : GenFam, ambidextrousCDPS.decide d = true → Φ d = 0) ∧
    (∃ d : GenFam, ambidextrousCDPS.decide d = false ∧ Φ d = 0) ∧
    (∀ d : GenFam, Φ d = 0 → UniformP d.inducedLang)

/-! ## 4. Axiom checks -/

#print axioms ambidextrousCDPS
#print axioms ambidextrousCDPS_sound
#print axioms ambidextrousWitness_in_uniformP
#print axioms ambidextrousWitness_nontrivial
#print axioms all_five_nonInteger_of_bracket

end FalsifierDSL
end PvsBQP
