import Stage4BaseSelectNA
import Stage4PostProc
import DeferredMeasurement

/-!
# Stage 4: width-sweep, input-length-indexed `kRunCircuitNA` wrapper (Gap A1)

`Stage4BaseSelectNA.kRunCircuitNA w L S K` has a gate list free of classical `N`, but its
parameters `w`, `L = numLevels N`, `S`, `K` still depend on `N`.  This module removes that
dependence: every parameter is computed from the input bit-length `n` and a candidate width
`w'`, and the circuit `widthSweepCircuit n` runs, in disjoint parallel, one
`kRunCircuitNA w' (sweepL w') (sweepS n) (sweepK w')` block for every candidate width
`w' ∈ [2, n]`.

Nothing here claims `P = BQP` or closes `FactoringInUniformBQPOpen`.
-/

set_option linter.unusedSectionVars false

namespace PvsBQP
namespace Stage4
namespace WidthSweep

open RealEnc Kitaev Lean.Grind Analytic Arith PolySize BaseSelectNA PostProc

/-! ## 1. Uniform parameters -/

/-- Level count used for candidate width `w'`: `2 w' + 1`. -/
def sweepL (w' : Nat) : Nat := 2 * w' + 1

/-- Shot count used for input length `n`: `6144 * (2 n + 3)`. -/
def sweepS (n : Nat) : Nat := 6144 * (2 * n + 3)

/-- Run count used for candidate width `w'`: `10 * w'`. -/
def sweepK (w' : Nat) : Nat := 10 * w'

/-- Candidate widths `[2, n]`. -/
def candWidths (n : Nat) : List Nat := List.range' 2 (n - 1)

theorem mem_candWidths {n w : Nat} : w ∈ candWidths n ↔ 2 ≤ w ∧ w ≤ n := by
  unfold candWidths
  rw [List.mem_range'_1]
  omega

theorem candWidths_nodup (n : Nat) : (candWidths n).Nodup := List.nodup_range'

theorem candWidths_length (n : Nat) : (candWidths n).length = n - 1 := List.length_range'

/-! ### Exact relation between `numLevels N`, `K`, and the tight width -/

/-- A product of two coprime factors `≥ 3` is never a power of two. -/
theorem ne_two_pow_of_coprime_factors {N m k w : Nat} (hNeq : N = m * k) (hm : 3 ≤ m)
    (hk : 3 ≤ k) (hcop : Nat.Coprime m k) : N ≠ 2 ^ w := by
  intro h
  have hmN : m ∣ 2 ^ w := ⟨k, by rw [← h, hNeq]⟩
  have hkN : k ∣ 2 ^ w := ⟨m, by rw [← h, hNeq, Nat.mul_comm]⟩
  have h2m : 2 ∣ m := by
    by_cases hodd : m % 2 = 1
    · exfalso
      have hc : Nat.Coprime 2 m := by
        show Nat.gcd 2 m = 1
        rw [Nat.gcd_rec, hodd]; rfl
      have := Nat.Coprime.eq_one_of_dvd (hc.symm.pow_right w) hmN
      omega
    · omega
  have h2k : 2 ∣ k := by
    by_cases hodd : k % 2 = 1
    · exfalso
      have hc : Nat.Coprime 2 k := by
        show Nat.gcd 2 k = 1
        rw [Nat.gcd_rec, hodd]; rfl
      have := Nat.Coprime.eq_one_of_dvd (hc.symm.pow_right w) hkN
      omega
    · omega
  exact Nat.not_coprime_of_dvd_of_dvd (by decide) h2m h2k hcop

/-- **Exact parameter relation.**  For `N = m·k` with coprime `m, k ≥ 3` and tight width
    `2^(w-1) < N ≤ 2^w`: `N < 2^w`, `⌊log₂ N⌋ + 1 = w`, `numLevels N = 2 w + 1 = sweepL w`,
    and the amplification count `10 (⌊log₂ N⌋ + 1) = 10 w = sweepK w`. -/
theorem tight_params {N m k w : Nat} (hNeq : N = m * k) (hm : 3 ≤ m) (hk : 3 ≤ k)
    (hcop : Nat.Coprime m k) (hNw : N ≤ 2 ^ w) (hTight : 2 ^ (w - 1) < N) :
    N < 2 ^ w ∧ Nat.log2 N + 1 = w ∧ numLevels N = sweepL w ∧
      10 * (Nat.log2 N + 1) = sweepK w := by
  have hN0 : N ≠ 0 := by subst hNeq; exact Nat.mul_ne_zero (by omega) (by omega)
  have hlt : N < 2 ^ w := by
    have := ne_two_pow_of_coprime_factors (w := w) hNeq hm hk hcop
    omega
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · simp at hlt; omega
    · exact h
  have hup : Nat.log2 N < w := (Nat.log2_lt hN0).2 hlt
  have hlo : w - 1 ≤ Nat.log2 N := (Nat.le_log2 hN0).2 (Nat.le_of_lt hTight)
  have hlog : Nat.log2 N + 1 = w := by omega
  refine ⟨hlt, hlog, ?_, ?_⟩
  · unfold numLevels sweepL; omega
  · unfold sweepK; omega


/-! ## 2. Width-sweep circuit: disjoint parallel blocks over candidate widths -/

/-- Wire count of the block for candidate width `w'` and input length `n`. -/
abbrev blockWires (n w' : Nat) : Nat :=
  step1WiresNA w' (sweepL w') (sweepS n) * sweepK w'

/-- Gate list of the block for candidate width `w'`: depends only on `(n, w')`. -/
def blockCircuit (n w' : Nat) : List (QGate (blockWires n w')) :=
  kRunCircuitNA w' (sweepL w') (sweepS n) (sweepK w')

/-- Initial state of the block for candidate width `w'` with `|N>` loaded in every copy's
    `icNr w'` register (the input `N` enters only through the initial basis state). -/
def blockInit (N n w' : Nat) : QState (blockWires n w') :=
  kRunInitNA N w' (sweepL w') (sweepS n) (sweepK w')

/-- Total wires of the blocks for the widths in `ws`. -/
def sweepWiresFrom (n : Nat) : List Nat → Nat
  | [] => 0
  | w' :: ws => sweepWiresFrom n ws + blockWires n w'

/-- Parallel composition of the blocks for the widths in `ws` (depends only on `n`). -/
def sweepCircuitFrom (n : Nat) : (ws : List Nat) → List (QGate (sweepWiresFrom n ws))
  | [] => []
  | w' :: ws =>
    (blockCircuit n w').map (embedLeft (sweepWiresFrom n ws)) ++
      (sweepCircuitFrom n ws).map (liftN (blockWires n w'))

/-- Initial tensor state of the blocks for the widths in `ws`. -/
def sweepInitFrom (N n : Nat) : (ws : List Nat) → QState (sweepWiresFrom n ws)
  | [] => { amp := fun _ => 1, hadamards := 0 }
  | w' :: ws => tensorQ (blockInit N n w') (sweepInitFrom N n ws)

/-- Total wire count of the width-sweep circuit for input length `n`. -/
abbrev widthSweepWires (n : Nat) : Nat := sweepWiresFrom n (candWidths n)

/-- **The width-sweep circuit**, indexed purely by the input bit-length `n`: disjoint parallel
    copies of `kRunCircuitNA w' (sweepL w') (sweepS n) (sweepK w')` for all `w' ∈ [2, n]`. -/
def widthSweepCircuit (n : Nat) : List (QGate (widthSweepWires n)) :=
  sweepCircuitFrom n (candWidths n)

/-- Initial state of the width-sweep circuit (depends on `N` only through loaded basis data). -/
def widthSweepInit (N n : Nat) : QState (widthSweepWires n) :=
  sweepInitFrom N n (candWidths n)

/-- Final state of the width-sweep circuit. -/
def widthSweepState (N n : Nat) : QState (widthSweepWires n) :=
  evalQGates (widthSweepCircuit n) (widthSweepInit N n)

/-- Final state of the blocks for the widths in `ws`. -/
def sweepStateFrom (N n : Nat) (ws : List Nat) : QState (sweepWiresFrom n ws) :=
  evalQGates (sweepCircuitFrom n ws) (sweepInitFrom N n ws)

/-- Final state of one block. -/
def blockState (N n w' : Nat) : QState (blockWires n w') :=
  kRunStateNA N w' (sweepL w') (sweepS n) (sweepK w')

/-- **PROVED.** The sweep circuit acts block-wise: its final state is the tensor product of the
    final block states. -/
theorem sweepStateFrom_eq_tensor (N n : Nat) : ∀ ws : List Nat,
    sweepStateFrom N n ws =
      match ws with
      | [] => { amp := fun _ => 1, hadamards := 0 }
      | w' :: ws => tensorQ (blockState N n w') (sweepStateFrom N n ws)
  | [] => rfl
  | w' :: ws => by
    show evalQGates (_ ++ _) (tensorQ _ _) = tensorQ _ _
    rw [evalQGates_tensor]
    rfl


/-! ## 3. Squared norms: tensor factorisation, basis states, norm conservation -/

/-- Sum over a tensor index set factorises. -/
theorem sumOver_tensor_mul {m1 m2 : Nat} (f : Bits m1 → Nat) (g : Bits m2 → Nat) :
    ∀ (k : Nat), m1 = k →
      sumOver (m2 + m1) (fun bs => f (bitsTake m1 bs) * g (bitsDrop m1 bs)) =
        sumOver m1 f * sumOver m2 g := by
  intro k
  induction k generalizing m1 with
  | zero =>
    intro hk
    subst hk
    show sumOver m2 (fun bs => f .nil * g bs) = f .nil * sumOver m2 g
    exact sumOver_mul_left _ _
  | succ k ih =>
    intro hk
    subst hk
    show sumOver (m2 + k + 1) _ = _
    simp only [sumOver]
    have e1 : sumOver (m2 + k) (fun bs => f (bitsTake (k + 1) (.cons false bs)) *
        g (bitsDrop (k + 1) (.cons false bs))) =
        sumOver k (fun bs => f (.cons false bs)) * sumOver m2 g :=
      ih (m1 := k) (fun bs => f (.cons false bs)) rfl
    have e2 : sumOver (m2 + k) (fun bs => f (bitsTake (k + 1) (.cons true bs)) *
        g (bitsDrop (k + 1) (.cons true bs))) =
        sumOver k (fun bs => f (.cons true bs)) * sumOver m2 g :=
      ih (m1 := k) (fun bs => f (.cons true bs)) rfl
    rw [e1, e2, ← Nat.add_mul]

theorem stateNormSq_tensor {m1 m2 : Nat} (st1 : QState m1) (st2 : QState m2) :
    stateNormSq (tensorQ st1 st2) = stateNormSq st1 * stateNormSq st2 := by
  unfold stateNormSq
  simp only [tensorQ, Int.natAbs_mul, Nat.mul_pow]
  exact sumOver_tensor_mul (m2 := m2) (fun bs => (st1.amp bs).natAbs ^ 2) (fun bs => (st2.amp bs).natAbs ^ 2) m1 rfl

theorem sumOver_ite_eq_local {m : Nat} (target : Bits m) (v : Nat) :
    ∀ (k : Nat), k = m → sumOver m (fun bs => if bs = target then v else 0) = v
  | 0, hk => by subst hk; cases target; simp [sumOver]
  | k + 1, hk => by
    subst hk
    cases target with
    | cons b rest =>
      simp only [sumOver]
      cases b
      · have h1 : (fun bs : Bits k => if (Bits.cons false bs) = .cons false rest then v else 0) =
            fun bs => if bs = rest then v else 0 := by
          funext bs; by_cases h : bs = rest <;> simp [h]
        have h2 : (fun bs : Bits k => if (Bits.cons true bs) = .cons false rest then v else 0) =
            fun _ => 0 := by funext bs; simp
        rw [h1, h2, sumOver_ite_eq_local rest v k rfl, sumOver_zero]; omega
      · have h1 : (fun bs : Bits k => if (Bits.cons false bs) = .cons true rest then v else 0) =
            fun _ => 0 := by funext bs; simp
        have h2 : (fun bs : Bits k => if (Bits.cons true bs) = .cons true rest then v else 0) =
            fun bs => if bs = rest then v else 0 := by
          funext bs; by_cases h : bs = rest <;> simp [h]
        rw [h1, h2, sumOver_ite_eq_local rest v k rfl, sumOver_zero]; omega

theorem stateNormSq_of_basis {m : Nat} (st : QState m) (s0 : Bits m)
    (h : ∀ bs, st.amp bs = if bs = s0 then 1 else 0) : stateNormSq st = 1 := by
  unfold stateNormSq
  have : (fun bs => (st.amp bs).natAbs ^ 2) = fun bs => if bs = s0 then 1 else 0 := by
    funext bs; rw [h bs]; by_cases hb : bs = s0 <;> simp [hb]
  rw [this]
  exact sumOver_ite_eq_local s0 1 m rfl

theorem hCount_eq_zero_of_isXIn {m : Nat} {P : Nat → Prop} :
    ∀ (lx : List (QGate m)), (∀ g ∈ lx, isXIn P g) → hCount lx = 0
  | [], _ => rfl
  | g :: gs, h => by
    have hg := h g List.mem_cons_self
    have hrest := hCount_eq_zero_of_isXIn gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    cases g <;> simp [isXIn] at hg <;> simp [hCount, hrest]


/-- Classical permutation gates are bijective on basis strings (they are involutions). -/
theorem gbit_injective {m : Nat} (g : QGate m) (_hg : isH g = false) {a b : Bits m}
    (h : gbit g a = gbit g b) : a = b := by
  have := congrArg (gbit g) h
  rwa [gbit_invol, gbit_invol] at this

theorem applyQGate_basis_perm {m : Nat} (g : QGate m) (hg : isH g = false) (st : QState m)
    (s0 : Bits m) (h : ∀ bs, st.amp bs = if bs = s0 then 1 else 0) :
    ∀ bs, (applyQGate g st).amp bs = if bs = gbit g s0 then 1 else 0 := by
  intro bs
  rw [applyQGate_perm g hg]
  show st.amp (gbit g bs) = _
  rw [h]
  by_cases hb : bs = gbit g s0
  · subst hb; simp [gbit_invol]
  · have : gbit g bs ≠ s0 := fun e => hb (by rw [← gbit_invol g bs, e])
    simp [hb, this]

theorem evalQGates_basis_perm {m : Nat} :
    ∀ (gs : List (QGate m)), HFree gs → ∀ (st : QState m) (s0 : Bits m),
      (∀ bs, st.amp bs = if bs = s0 then 1 else 0) →
      ∃ s1, ∀ bs, (evalQGates gs st).amp bs = if bs = s1 then 1 else 0
  | [], _, st, s0, h => ⟨s0, h⟩
  | g :: gs, hH, st, s0, h => by
    have hg : isH g = false := hH g List.mem_cons_self
    have hgs : HFree gs := fun g' h' => hH g' (List.mem_cons_of_mem _ h')
    show ∃ s1, ∀ bs, (evalQGates gs (applyQGate g st)).amp bs = if bs = s1 then 1 else 0
    exact evalQGates_basis_perm gs hgs _ _ (applyQGate_basis_perm g hg st s0 h)

theorem isH_false_of_isXIn {m : Nat} {P : Nat → Prop} {g : QGate m} (h : isXIn P g) :
    isH g = false := by
  cases g <;> simp [isXIn] at h <;> rfl

private theorem liftGate_isH {m : Nat} (g : QGate m) : isH (liftGate g) = isH g := by
  cases g <;> rfl

private theorem liftN_isH {m : Nat} : ∀ (k : Nat) (g : QGate m), isH (liftN k g) = isH g
  | 0, g => rfl
  | k + 1, g => by simp only [liftN, liftGate_isH, liftN_isH k g]

/-- The loader consists only of X gates, hence is H-free. -/
theorem loadNrLifted_hfree (N w n : Nat) : HFree (loadNrLifted N w n) := by
  intro g hg
  unfold loadNrLifted at hg
  obtain ⟨g1, hg1, rfl⟩ := List.mem_map.mp hg
  obtain ⟨g2, hg2, rfl⟩ := List.mem_map.mp hg1
  rw [liftN_isH, liftGate_isH]
  exact isH_false_of_isXIn (loadNrQ_isXIn N w g2 hg2)

theorem loadNrLifted_hadamards (N w n : Nat) (st : QState ((w + kIC w) + 1 + 1 + n)) :
    (evalQGates (loadNrLifted N w n) st).hadamards = st.hadamards := by
  have key : ∀ (gs : List (QGate ((w + kIC w) + 1 + 1 + n))), HFree gs →
      ∀ st, (evalQGates gs st).hadamards = st.hadamards := by
    intro gs
    induction gs with
    | nil => intro _ _; rfl
    | cons g gs ih =>
      intro hH st
      have hg := hH g List.mem_cons_self
      show (evalQGates gs (applyQGate g st)).hadamards = _
      rw [ih (fun g' h' => hH g' (List.mem_cons_of_mem _ h'))]
      cases g <;> simp_all [isH, applyQGate]
  exact key _ (loadNrLifted_hfree N w n) st

theorem baseSelectInitNA_basis (N w n : Nat) :
    ∃ s0, ∀ bs, (baseSelectInitNA N w n).amp bs = if bs = s0 then 1 else 0 := by
  unfold baseSelectInitNA baseSelectInit
  exact evalQGates_basis_perm _ (loadNrLifted_hfree N w n) _ _ (inputK_basis_amp w n 0)

theorem blockInit_normSq (N n w' : Nat) : stateNormSq (blockInit N n w') = 1 := by
  obtain ⟨s0, hs0⟩ := baseSelectInitNA_basis N w' (kitSched (sweepS n) (sweepL w')).length
  unfold blockInit kRunInitNA
  exact stateNormSq_of_basis _ _ (packState_basis_amp _ s0 hs0 _)

theorem blockInit_hadamards (N n w' : Nat) : (blockInit N n w').hadamards = 0 := by
  unfold blockInit kRunInitNA
  rw [packState_hadamards]
  unfold baseSelectInitNA baseSelectInit
  rw [loadNrLifted_hadamards]
  unfold inputK
  rw [padState_hadamards]
  rfl


theorem hCount_eq_countH {m : Nat} : ∀ gs : List (QGate m), hCount gs = countH gs
  | [] => rfl
  | g :: gs => by
    have ih := hCount_eq_countH gs
    cases g <;> simp [hCount, countH, isH, ih] <;> omega

theorem blockState_normSq (N n w' : Nat) :
    stateNormSq (blockState N n w') = 2 ^ (blockState N n w').hadamards := by
  have hinit : stateNormSq (kRunInitNA N w' (sweepL w') (sweepS n) (sweepK w')) = 1 :=
    blockInit_normSq N n w'
  have hhad0 : (kRunInitNA N w' (sweepL w') (sweepS n) (sweepK w')).hadamards = 0 :=
    blockInit_hadamards N n w'
  show stateNormSq (evalQGates (kRunCircuitNA w' (sweepL w') (sweepS n) (sweepK w'))
      (kRunInitNA N w' (sweepL w') (sweepS n) (sweepK w'))) = _
  unfold blockState kRunStateNA
  rw [evalQGates_stateNormSq, hinit, Nat.mul_one, evalQGates_hadamards, hhad0, Nat.zero_add,
    hCount_eq_countH]

/-- The sweep final state is the squared-norm multiple of its Hadamard count (norm conservation
    across all blocks, including non-tight widths). -/
theorem sweepStateFrom_normSq (N n : Nat) : ∀ ws : List Nat,
    stateNormSq (sweepStateFrom N n ws) = 2 ^ (sweepStateFrom N n ws).hadamards
  | [] => rfl
  | w' :: ws => by
    rw [sweepStateFrom_eq_tensor]
    show stateNormSq (tensorQ (blockState N n w') (sweepStateFrom N n ws)) =
      2 ^ (tensorQ (blockState N n w') (sweepStateFrom N n ws)).hadamards
    rw [stateNormSq_tensor, blockState_normSq, sweepStateFrom_normSq N n ws]
    show _ = 2 ^ ((blockState N n w').hadamards + (sweepStateFrom N n ws).hadamards)
    rw [Nat.pow_add]


/-! ## 4. Marginal weights of a designated width block -/

/-- `kJointWeight` with the level count `L` as an explicit parameter (equal to `kJointWeight`
    when `L = numLevels N`). -/
def kJointWeightL (w L S : Nat) :
    (K : Nat) → List (Nat × List Bool) → QState (step1WiresNA w L S * K) → Nat
  | 0, _, st => (st.amp .nil).natAbs ^ 2
  | _ + 1, [], _ => 0
  | K + 1, (a, os) :: runs, st =>
    sumOver ((w + kIC w) + 1 + 1) (fun x =>
      if inBranchA w (kitSched S L).length a (withPrefix os (kitSched S L).length x) then
        kJointWeightL w L S K runs
          { amp := fun r => st.amp (padBits (step1WiresNA w L S)
              (withPrefix os (kitSched S L).length x) r)
            hadamards := st.hadamards }
      else 0)

theorem kJointWeightL_numLevels (N w S K : Nat) (runs : List (Nat × List Bool))
    (st : QState (step1WiresNA w (numLevels N) S * K)) :
    kJointWeightL w (numLevels N) S K runs st = kJointWeight N w S K runs st := by
  induction K generalizing runs with
  | zero => rfl
  | succ K ih =>
    cases runs with
    | nil => rfl
    | cons r rs =>
      obtain ⟨a, os⟩ := r
      simp only [kJointWeightL, kJointWeight]
      apply sumOver_congr
      intro x
      split
      · exact ih rs _
      · rfl

/-- Scaling the amplitudes of a state by `c` scales `kJointWeightL` by `|c|²`. -/
theorem kJointWeightL_scale (w L S : Nat) :
    ∀ (K : Nat) (runs : List (Nat × List Bool)) (c : Int) (st : QState (step1WiresNA w L S * K)),
      kJointWeightL w L S K runs { amp := fun r => c * st.amp r, hadamards := st.hadamards } =
        c.natAbs ^ 2 * kJointWeightL w L S K runs st
  | 0, _, c, st => by simp only [kJointWeightL, Int.natAbs_mul, Nat.mul_pow]
  | K + 1, [], _, _ => by simp [kJointWeightL]
  | K + 1, (a, os) :: runs, c, st => by
    simp only [kJointWeightL]
    rw [← sumOver_mul_left]
    apply sumOver_congr
    intro x
    split
    · exact kJointWeightL_scale w L S K runs c
          { amp := fun r => st.amp (padBits (step1WiresNA w L S)
              (withPrefix os (kitSched S L).length x) r), hadamards := st.hadamards }
    · simp

/-- Marginal weight of outcome list `runs` on the (first) block of width `wt`, summing the
    squared amplitudes over all other blocks' wires. -/
def margWeightFrom (n wt : Nat) (runs : List (Nat × List Bool)) :
    (ws : List Nat) → QState (sweepWiresFrom n ws) → Nat
  | [], _ => 0
  | w' :: ws, st =>
    if w' = wt then
      sumOver (sweepWiresFrom n ws) (fun r =>
        kJointWeightL w' (sweepL w') (sweepS n) (sweepK w') runs
          { amp := fun x => st.amp (padBits (blockWires n w') x r), hadamards := st.hadamards })
    else
      sumOver (blockWires n w') (fun x =>
        margWeightFrom n wt runs ws
          { amp := fun r => st.amp (padBits (blockWires n w') x r), hadamards := st.hadamards })

/-- Scaling lemma for the marginal weight. -/
theorem margWeightFrom_scale (n wt : Nat) (runs : List (Nat × List Bool)) :
    ∀ (ws : List Nat) (c : Int) (st : QState (sweepWiresFrom n ws)),
      margWeightFrom n wt runs ws { amp := fun b => c * st.amp b, hadamards := st.hadamards } =
        c.natAbs ^ 2 * margWeightFrom n wt runs ws st
  | [], _, _ => by simp [margWeightFrom]
  | w' :: ws, c, st => by
    simp only [margWeightFrom]
    split
    · rw [← sumOver_mul_left]
      apply sumOver_congr
      intro r
      exact kJointWeightL_scale w' (sweepL w') (sweepS n) (sweepK w') runs c
        { amp := fun x => st.amp (padBits (blockWires n w') x r), hadamards := st.hadamards }
    · rw [← sumOver_mul_left]
      apply sumOver_congr
      intro x
      exact margWeightFrom_scale n wt runs ws c
        { amp := fun r => st.amp (padBits (blockWires n w') x r), hadamards := st.hadamards }


theorem sumOver_mul_right_local {m : Nat} (f : Bits m → Nat) (k : Nat) :
    sumOver m (fun bs => f bs * k) = sumOver m f * k := by
  rw [Nat.mul_comm, ← sumOver_mul_left]
  apply sumOver_congr
  intro bs
  exact Nat.mul_comm _ _

theorem kJointWeightL_had_indep (w L S : Nat) :
    ∀ (K : Nat) (runs : List (Nat × List Bool)) (amp : Bits (step1WiresNA w L S * K) → Int)
      (h1 h2 : Nat), kJointWeightL w L S K runs ⟨amp, h1⟩ = kJointWeightL w L S K runs ⟨amp, h2⟩
  | 0, _, _, _, _ => rfl
  | K + 1, [], _, _, _ => rfl
  | K + 1, (a, os) :: runs, amp, h1, h2 => by
    simp only [kJointWeightL]
    apply sumOver_congr
    intro x
    split
    · exact kJointWeightL_had_indep w L S K runs _ h1 h2
    · rfl

theorem margWeightFrom_had_indep (n wt : Nat) (runs : List (Nat × List Bool)) :
    ∀ (ws : List Nat) (amp : Bits (sweepWiresFrom n ws) → Int) (h1 h2 : Nat),
      margWeightFrom n wt runs ws ⟨amp, h1⟩ = margWeightFrom n wt runs ws ⟨amp, h2⟩
  | [], _, _, _ => rfl
  | w' :: ws, amp, h1, h2 => by
    simp only [margWeightFrom]
    split
    · apply sumOver_congr
      intro r
      exact kJointWeightL_had_indep w' (sweepL w') (sweepS n) (sweepK w') runs _ h1 h2
    · apply sumOver_congr
      intro x
      exact margWeightFrom_had_indep n wt runs ws _ h1 h2

theorem kJointWeightL_congr_amp (w L S K : Nat) (runs : List (Nat × List Bool)) (c : Int)
    (st st' : QState (step1WiresNA w L S * K)) (h : ∀ b, st.amp b = c * st'.amp b) :
    kJointWeightL w L S K runs st = c.natAbs ^ 2 * kJointWeightL w L S K runs st' := by
  have hind : kJointWeightL w L S K runs st =
      kJointWeightL w L S K runs { amp := st.amp, hadamards := st'.hadamards } :=
    kJointWeightL_had_indep w L S K runs st.amp _ _
  have hs : ({ amp := st.amp, hadamards := st'.hadamards } : QState (step1WiresNA w L S * K)) =
      { amp := fun b => c * st'.amp b, hadamards := st'.hadamards } :=
    QState.ext' h rfl
  rw [hind, hs]
  exact kJointWeightL_scale w L S K runs c st'

theorem margWeightFrom_congr_amp (n wt : Nat) (runs : List (Nat × List Bool)) :
    ∀ (ws : List Nat) (c : Int) (st st' : QState (sweepWiresFrom n ws)),
      (∀ b, st.amp b = c * st'.amp b) →
      margWeightFrom n wt runs ws st = c.natAbs ^ 2 * margWeightFrom n wt runs ws st'
  | [], _, _, _, _ => by simp [margWeightFrom]
  | ws, c, st, st', h => by
    have hind : margWeightFrom n wt runs ws st =
        margWeightFrom n wt runs ws { amp := st.amp, hadamards := st'.hadamards } :=
      margWeightFrom_had_indep n wt runs ws st.amp _ _
    have hs : ({ amp := st.amp, hadamards := st'.hadamards } : QState (sweepWiresFrom n ws)) =
        { amp := fun b => c * st'.amp b, hadamards := st'.hadamards } :=
      QState.ext' h rfl
    rw [hind, hs]
    exact margWeightFrom_scale n wt runs ws c st'

/-- Head block selected: the marginal weight of a tensor state is the block weight times the
    squared norm of the remaining blocks. -/
theorem margWeightFrom_tensor_head (n wt : Nat) (runs : List (Nat × List Bool)) (ws : List Nat)
    (st1 : QState (blockWires n wt)) (st2 : QState (sweepWiresFrom n ws)) :
    margWeightFrom n wt runs (wt :: ws) (tensorQ st1 st2) =
      kJointWeightL wt (sweepL wt) (sweepS n) (sweepK wt) runs st1 * stateNormSq st2 := by
  simp only [margWeightFrom, ↓reduceIte]
  have hpt : ∀ r : Bits (sweepWiresFrom n ws),
      kJointWeightL wt (sweepL wt) (sweepS n) (sweepK wt) runs
        { amp := fun x => (tensorQ st1 st2).amp (padBits (blockWires n wt) x r),
          hadamards := (tensorQ st1 st2).hadamards } =
      (st2.amp r).natAbs ^ 2 * kJointWeightL wt (sweepL wt) (sweepS n) (sweepK wt) runs st1 := by
    intro r
    apply kJointWeightL_congr_amp
    intro b
    simp only [tensorQ, bitsTake_padBits, bitsDrop_padBits]
    exact Int.mul_comm _ _
  rw [sumOver_congr hpt, sumOver_mul_right_local]
  unfold stateNormSq
  exact Nat.mul_comm _ _

/-- Head block not selected: the marginal weight of a tensor state is the head's squared norm
    times the marginal weight of the remaining blocks. -/
theorem margWeightFrom_tensor_tail (n wt w' : Nat) (hne : w' ≠ wt)
    (runs : List (Nat × List Bool)) (ws : List Nat)
    (st1 : QState (blockWires n w')) (st2 : QState (sweepWiresFrom n ws)) :
    margWeightFrom n wt runs (w' :: ws) (tensorQ st1 st2) =
      stateNormSq st1 * margWeightFrom n wt runs ws st2 := by
  simp only [margWeightFrom, hne, ↓reduceIte]
  have hpt : ∀ x : Bits (blockWires n w'),
      margWeightFrom n wt runs ws
        { amp := fun r => (tensorQ st1 st2).amp (padBits (blockWires n w') x r),
          hadamards := (tensorQ st1 st2).hadamards } =
      (st1.amp x).natAbs ^ 2 * margWeightFrom n wt runs ws st2 := by
    intro x
    apply margWeightFrom_congr_amp
    intro b
    simp only [tensorQ, bitsTake_padBits, bitsDrop_padBits]
  rw [sumOver_congr hpt, sumOver_mul_right_local]
  rfl


/-- **Exact marginalisation.** If `wt ∈ ws` and `ws` has no duplicates, the marginal weight of
    `runs` on the width-`wt` block of the sweep final state equals the block's own joint weight
    times `2 ^ (Hadamards of all the other blocks)`. -/
theorem margWeightFrom_sweepState (N n wt : Nat) (runs : List (Nat × List Bool)) :
    ∀ ws : List Nat, ws.Nodup → wt ∈ ws →
      ∃ E : Nat, margWeightFrom n wt runs ws (sweepStateFrom N n ws) =
          kJointWeightL wt (sweepL wt) (sweepS n) (sweepK wt) runs (blockState N n wt) * 2 ^ E ∧
        (sweepStateFrom N n ws).hadamards = (blockState N n wt).hadamards + E
  | [], _, h => by simp at h
  | w' :: ws, hnd, hmem => by
    have hnd' : ws.Nodup := (List.nodup_cons.mp hnd).2
    have hnotin : w' ∉ ws := (List.nodup_cons.mp hnd).1
    rw [sweepStateFrom_eq_tensor]
    by_cases hw : w' = wt
    · subst hw
      refine ⟨(sweepStateFrom N n ws).hadamards, ?_, ?_⟩
      · rw [margWeightFrom_tensor_head, sweepStateFrom_normSq]
      · rfl
    · have hmem' : wt ∈ ws := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm hw
        · exact h
      obtain ⟨E, hE1, hE2⟩ := margWeightFrom_sweepState N n wt runs ws hnd' hmem'
      refine ⟨(blockState N n w').hadamards + E, ?_, ?_⟩
      · rw [margWeightFrom_tensor_tail n wt w' hw, blockState_normSq, hE1, Nat.pow_add]
        ac_rfl
      · show (blockState N n w').hadamards + (sweepStateFrom N n ws).hadamards = _
        rw [hE2]
        omega


/-! ## 5. Parameter bounds from the input length -/

/-- Tight width lies in `[2, n]` whenever `N = m·k` with `m, k ≥ 3` and `N < 2 ^ (n / 2)`
    (the latter holds for `n = (pairBits N k).length` by `pairBits_bounds`). -/
theorem tight_width_mem_candWidths {N m k n w : Nat} (hNeq : N = m * k) (hm : 3 ≤ m)
    (hk : 3 ≤ k) (hNw : N ≤ 2 ^ w) (hTight : 2 ^ (w - 1) < N) (hNn : N < 2 ^ (n / 2)) :
    w ∈ candWidths n := by
  rw [mem_candWidths]
  have h9 : 9 ≤ N := by subst hNeq; exact Nat.mul_le_mul hm hk
  have hw : 4 ≤ w := by
    revert hTight hNw
    match w with
    | 0 => intro hle h; have eu : 2 ^ 0 = 1 := rfl; have e : 2 ^ (0 - 1) = 1 := rfl; rw [e] at h; rw [eu] at hle; omega
    | 1 => intro hle h; have eu : 2 ^ 1 = 2 := rfl; have e : 2 ^ (1 - 1) = 1 := rfl; rw [e] at h; rw [eu] at hle; omega
    | 2 => intro hle h; have eu : 2 ^ 2 = 4 := rfl; have e : 2 ^ (2 - 1) = 2 := rfl; rw [e] at h; rw [eu] at hle; omega
    | 3 => intro hle h; have eu : 2 ^ 3 = 8 := rfl; have e : 2 ^ (3 - 1) = 4 := rfl; rw [e] at h; rw [eu] at hle; omega
    | _ + 4 => intro _ _; omega
  have h1 : 2 ^ (w - 1) < 2 ^ (n / 2) := Nat.lt_trans hTight hNn
  have h2 : w - 1 < n / 2 := (Nat.pow_lt_pow_iff_right (by decide)).1 h1
  omega

/-- `sweepS n` dominates the shot requirement of the amplified factoring theorem for every `N`
    whose tight width is at most `n` (indeed for every `N`, via `μ = 24 (2n + 3)`). -/
theorem sweepS_spec (n w : Nat) (hw : w ≤ n) :
    ∃ μ : Nat, 24 * sweepL w ≤ 2 ^ μ ∧ 256 * μ ≤ sweepS n := by
  refine ⟨24 * (2 * n + 3), ?_, ?_⟩
  · have h1 : 24 * sweepL w ≤ 24 * (2 * n + 3) := by unfold sweepL; omega
    have h2 : 24 * (2 * n + 3) < 2 ^ (24 * (2 * n + 3)) := Nat.lt_two_pow_self
    omega
  · unfold sweepS; omega


/-! ## 6. The `≥ 2/3` amplified factoring bound for the width-sweep circuit -/

/-- Marginal weight of the run-outcome list `runs` on the width-`w` block of the width-sweep
    final state. -/
def widthSweepMargWeight (N n w : Nat) (runs : List (Nat × List Bool)) : Nat :=
  margWeightFrom n w runs (candWidths n) (widthSweepState N n)

/-- Born-rule law of the width-`w` block, read marginally from the width-sweep output. -/
noncomputable def widthSweepLaw {F : Type} [Field F] (N n w : Nat)
    (runs : List (Nat × List Bool)) : F :=
  letI := Semiring.natCast (α := F)
  ((widthSweepMargWeight N n w runs : Nat) : F) /
    ((2 ^ (widthSweepState N n).hadamards : Nat) : F)

theorem kJointWeightL_eq_of_level (N n w : Nat) (runs : List (Nat × List Bool))
    (hL : numLevels N = sweepL w) :
    kJointWeightL w (sweepL w) (sweepS n) (sweepK w) runs (blockState N n w) =
      kJointWeight N w (sweepS n) (sweepK w) runs
        (kRunStateNA N w (numLevels N) (sweepS n) (sweepK w)) := by
  rw [← kJointWeightL_numLevels N w (sweepS n) (sweepK w) runs]
  unfold blockState
  rw [hL]

theorem blockState_hadamards_eq (N n w : Nat) (hL : numLevels N = sweepL w) :
    (blockState N n w).hadamards =
      (kRunStateNA N w (numLevels N) (sweepS n) (sweepK w)).hadamards := by
  unfold blockState
  rw [hL]

section Prob
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **PROVED.** On the tight-width block, the marginal law of the width-sweep circuit equals
    exactly the `K`-run joint law `kJointLawNA` of `kRunCircuitNA`. -/
theorem widthSweepLaw_eq_kJointLawNA {N m k n w : Nat} (hNeq : N = m * k) (hm : 3 ≤ m)
    (hk : 3 ≤ k) (hcop : Nat.Coprime m k) (hNw : N ≤ 2 ^ w) (hTight : 2 ^ (w - 1) < N)
    (hNn : N < 2 ^ (n / 2)) (runs : List (Nat × List Bool)) :
    widthSweepLaw (F := F) N n w runs = kJointLawNA (F := F) N w (sweepS n) (sweepK w) runs := by
  obtain ⟨_, _, hL, _⟩ := tight_params hNeq hm hk hcop hNw hTight
  have hmem := tight_width_mem_candWidths hNeq hm hk hNw hTight hNn
  obtain ⟨E, hE1, hE2⟩ := margWeightFrom_sweepState N n w runs (candWidths n)
    (candWidths_nodup n) hmem
  unfold widthSweepLaw widthSweepMargWeight widthSweepState widthSweepCircuit widthSweepInit kJointLawNA
  rw [show evalQGates (sweepCircuitFrom n (candWidths n)) (sweepInitFrom N n (candWidths n)) =
    sweepStateFrom N n (candWidths n) from rfl, hE1, hE2]
  have hblk : kJointWeightL w (sweepL w) (sweepS n) (sweepK w) runs (blockState N n w) =
      kJointWeight N w (sweepS n) (sweepK w) runs (kRunStateNA N w (numLevels N) (sweepS n) (sweepK w)) :=
    kJointWeightL_eq_of_level N n w runs hL
  have hbh : (blockState N n w).hadamards =
      (kRunStateNA N w (numLevels N) (sweepS n) (sweepK w)).hadamards :=
    blockState_hadamards_eq N n w hL
  rw [hblk, hbh, Nat.pow_add]
  simp only [Semiring.natCast_mul, Semiring.natCast_pow, Field.div_eq_mul_inv]
  have hE0 : (((2 : Nat) ^ E : Nat) : F) ≠ 0 := by
    have := OrderedRing.pos_natCast_of_pos (R := F) _ (Nat.two_pow_pos E)
    intro h; rw [h] at this; grind
  have hD0 : (((2 : Nat) ^ (kRunStateNA N w (numLevels N) (sweepS n) (sweepK w)).hadamards : Nat) : F) ≠ 0 := by
    have := OrderedRing.pos_natCast_of_pos (R := F) _
      (Nat.two_pow_pos (kRunStateNA N w (numLevels N) (sweepS n) (sweepK w)).hadamards)
    intro h; rw [h] at this; grind
  have hcancel : (((2 : Nat) ^ E : Nat) : F)⁻¹ * (((2 : Nat) ^ E : Nat) : F) = 1 :=
    Field.inv_mul_cancel hE0
  grind



private theorem kRunSum_congr_ws (w n : Nat) : ∀ (K : Nat) (f g : List (Nat × List Bool) → F),
    (∀ runs, runs.length = K → f runs = g runs) →
    kRunSum w n K f = kRunSum w n K g
  | 0, _, _, h => h [] rfl
  | K + 1, f, g, h => by
    simp only [kRunSum]
    apply fsum_congr; intro a _
    apply ssum_congr; intro os _
    exact kRunSum_congr_ws w n K _ _ (fun runs hl => h ((a, os) :: runs) (by simp [hl]))

/-- **PROVED.** `≥ 2/3` amplified factoring success for the width-sweep circuit
    `widthSweepCircuit n`, whose gate list depends only on the input bit-length `n`:
    the success probability is read from the marginal law of the tight-width block `w`. -/
theorem widthSweepCircuit_factoring_ge_two_thirds (T : TrigModel F) {N m k n w : Nat}
    (hNeq : N = m * k) (hm : 3 ≤ m) (hk : 3 ≤ k) (hcop : Nat.Coprime m k)
    (hNw : N ≤ 2 ^ w) (hTight : 2 ^ (w - 1) < N) (hNn : N < 2 ^ (n / 2)) :
    (2 / 3 : F) ≤
      kRunSum w (kitSched (sweepS n) (numLevels N)).length (sweepK w) (fun runs =>
        widthSweepLaw (F := F) N n w runs *
        ind (∃ r ∈ runs, FactorSuccess T N (sweepS n) r.1 r.2)) ∧
    ∀ runs : List (Nat × List Bool), (∃ r ∈ runs, FactorSuccess T N (sweepS n) r.1 r.2) →
      ∃ g, 2 ≤ g ∧ g < N ∧ g ∣ N := by
  obtain ⟨_, hlog, hL, hK⟩ := tight_params hNeq hm hk hcop hNw hTight
  have hwn : w ≤ n := (mem_candWidths.mp (tight_width_mem_candWidths hNeq hm hk hNw hTight hNn)).2
  obtain ⟨μ, hμL, hμS⟩ := sweepS_spec n w hwn
  rw [← hL] at hμL
  have h := stage4_krunNA_amplified_factoring (F := F) T hNeq hm hk hcop hNw hTight
    (sweepS n) μ hμL hμS
  refine ⟨?_, h.2⟩
  have hKeq : 10 * (Nat.log2 N + 1) = sweepK w := hK
  have hmain := h.1
  simp only [hKeq] at hmain
  refine Std.le_trans hmain (Std.le_of_eq ?_)
  symm
  apply kRunSum_congr_ws
  intro runs _
  rw [widthSweepLaw_eq_kJointLawNA hNeq hm hk hcop hNw hTight hNn runs]



/-- **PROVED.** Version of the `≥ 2/3` bound stated directly for an input `x = pairBits N k`
    of length `n` (using `pairBits_bounds`: `N < 2 ^ (x.length / 2)`). -/
theorem widthSweepCircuit_factoring_ge_two_thirds_pairBits (T : TrigModel F) {N m k : Nat}
    {x : List Bool} (hx : x = pairBits N k)
    (hNeq : N = m * k) (hm : 3 ≤ m) (hk : 3 ≤ k) (hcop : Nat.Coprime m k)
    {w : Nat} (hNw : N ≤ 2 ^ w) (hTight : 2 ^ (w - 1) < N) :
    (2 / 3 : F) ≤
      kRunSum w (kitSched (sweepS x.length) (numLevels N)).length (sweepK w) (fun runs =>
        widthSweepLaw (F := F) N x.length w runs *
        ind (∃ r ∈ runs, FactorSuccess T N (sweepS x.length) r.1 r.2)) ∧
    ∀ runs : List (Nat × List Bool), (∃ r ∈ runs, FactorSuccess T N (sweepS x.length) r.1 r.2) →
      ∃ g, 2 ≤ g ∧ g < N ∧ g ∣ N :=
  widthSweepCircuit_factoring_ge_two_thirds T hNeq hm hk hcop hNw hTight (pairBits_bounds hx).1


end Prob

/-! ## 7. Polynomial bounds indexed by the input length `n` -/

private theorem countH_append_ws {m : Nat} (a b : List (QGate m)) :
    countH (a ++ b) = countH a + countH b := by
  induction a with
  | nil => simp [countH]
  | cons g rest ih => cases g <;> simp [countH, ih, Nat.add_assoc]

private theorem countH_map_liftN_ws {m : Nat} :
    ∀ (k : Nat) (gs : List (QGate m)), countH (gs.map (liftN k)) = countH gs
  | 0, gs => by
    have : gs.map (liftN 0) = gs := by
      induction gs with
      | nil => rfl
      | cons g rest ih => simp [liftN]
    rw [this]
  | k + 1, gs => by
    have : gs.map (liftN (k + 1)) = (gs.map (liftN k)).map liftGate := by
      rw [List.map_map]; rfl
    have hlg : ∀ (l : List (QGate (m + k))), countH (l.map liftGate) = countH l := by
      intro l
      induction l with
      | nil => rfl
      | cons g rest ih => cases g <;> simp [liftGate, countH, isH, ih]
    rw [this, hlg, countH_map_liftN_ws k gs]

private theorem countH_map_embedLeft_ws {m1 : Nat} :
    ∀ (m2 : Nat) (gs : List (QGate m1)), countH (gs.map (embedLeft m2)) = countH gs
  | _, [] => rfl
  | m2, g :: gs => by
    cases g <;> simp [embedLeft, countH, isH, countH_map_embedLeft_ws m2 gs]

/-- Gate count of one `baseSelectCircuitNA` block at the sweep parameters. -/
theorem baseSelectCircuitNA_sweep_length_le (n w' : Nat) :
    (baseSelectCircuitNA w' (sweepL w') (sweepS n)).length ≤ w' + 9732 * sweepS n * (w' + 1) ^ 4 := by
  unfold baseSelectCircuitNA
  rw [List.length_append]
  have hH := length_hadamardA w' (kitSched (sweepS n) (sweepL w')).length
  have hB : (buildK (fun K => ctrlUICRegNA (Nat.log2 K) w') (kitSched (sweepS n) (sweepL w'))).length ≤
      (kitSched (sweepS n) (sweepL w')).length * (1614 * (w' + 1) ^ 3 + 8) := by
    refine buildK_length_le _ _ _ (fun p hp => ?_)
    have hlt := mem_kitSched_log2 (sweepS n) (sweepL w') p hp
    refine ctrlUICRegNA_length_poly (Nat.log2 p.1) w' ?_
    unfold jBudget sweepL at *
    omega
  have hlen : (kitSched (sweepS n) (sweepL w')).length = 2 * sweepL w' * sweepS n :=
    length_kitSched _ _
  have hB2 : (buildK (fun K => ctrlUICRegNA (Nat.log2 K) w') (kitSched (sweepS n) (sweepL w'))).length ≤
      2 * sweepL w' * sweepS n * (1614 * (w' + 1) ^ 3 + 8) := by
    rw [← hlen]; exact hB
  have hL3 : sweepL w' ≤ 3 * (w' + 1) := by unfold sweepL; omega
  have h1c : 1 ≤ (w' + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hstep : 2 * sweepL w' * sweepS n * (1614 * (w' + 1) ^ 3 + 8) ≤
      (6 * (w' + 1) * sweepS n) * (1622 * (w' + 1) ^ 3) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have heq : (6 * (w' + 1) * sweepS n) * (1622 * (w' + 1) ^ 3) = 9732 * sweepS n * (w' + 1) ^ 4 := by
    have hp4 : (w' + 1) * (w' + 1) ^ 3 = (w' + 1) ^ 4 := by rw [Nat.mul_comm]; rfl
    calc (6 * (w' + 1) * sweepS n) * (1622 * (w' + 1) ^ 3)
        = (6 * 1622) * sweepS n * ((w' + 1) * (w' + 1) ^ 3) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 9732 * sweepS n * (w' + 1) ^ 4 := by rw [hp4]
  omega

theorem blockCircuit_length_le (n w' : Nat) :
    (blockCircuit n w').length ≤ sweepK w' * (w' + 9732 * sweepS n * (w' + 1) ^ 4) := by
  unfold blockCircuit kRunCircuitNA
  rw [length_packCircuit]
  exact Nat.mul_le_mul_left _ (baseSelectCircuitNA_sweep_length_le n w')

theorem blockCircuit_countH (n w' : Nat) :
    countH (blockCircuit n w') = sweepK w' * (w' + 6 * sweepL w' * sweepS n) :=
  kRunCircuitNA_countH w' (sweepL w') (sweepS n) (sweepK w')

theorem sweepCircuitFrom_length (n : Nat) : ∀ ws : List Nat,
    (sweepCircuitFrom n ws).length = (ws.map (fun w' => (blockCircuit n w').length)).sum
  | [] => rfl
  | w' :: ws => by
    show (List.map (embedLeft (sweepWiresFrom n ws)) (blockCircuit n w') ++
        List.map (liftN (blockWires n w')) (sweepCircuitFrom n ws)).length = _
    rw [List.length_append, List.length_map, List.length_map, sweepCircuitFrom_length n ws]
    simp only [List.map_cons, List.sum_cons]

theorem sweepCircuitFrom_countH (n : Nat) : ∀ ws : List Nat,
    countH (sweepCircuitFrom n ws) = (ws.map (fun w' => countH (blockCircuit n w'))).sum
  | [] => rfl
  | w' :: ws => by
    show countH (List.map (embedLeft (sweepWiresFrom n ws)) (blockCircuit n w') ++
        List.map (liftN (blockWires n w')) (sweepCircuitFrom n ws)) = _
    rw [countH_append_ws, countH_map_embedLeft_ws, countH_map_liftN_ws, sweepCircuitFrom_countH n ws]
    simp only [List.map_cons, List.sum_cons]

theorem sweepWiresFrom_eq_sum (n : Nat) : ∀ ws : List Nat,
    sweepWiresFrom n ws = (ws.map (blockWires n)).sum
  | [] => rfl
  | w' :: ws => by
    simp only [sweepWiresFrom, sweepWiresFrom_eq_sum n ws, List.map_cons, List.sum_cons]
    omega


private theorem sum_map_le_length_mul {α : Type} (f : α → Nat) (B : Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := sum_map_le_length_mul f B xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.succ_mul]
    omega

theorem candWidths_le {n w' : Nat} (h : w' ∈ candWidths n) : w' ≤ n :=
  (mem_candWidths.mp h).2

/-- Wire count of one block, bounded by `739110 (n + 1) ^ 4` for candidate widths `w' ≤ n`. -/
theorem blockWires_le (n w' : Nat) (hw : w' ≤ n) : blockWires n w' ≤ 739110 * (n + 1) ^ 4 := by
  have hk := kIC_le w'
  have hlen : (kitSched (sweepS n) (sweepL w')).length = 2 * sweepL w' * sweepS n :=
    length_kitSched _ _
  show (w' + kIC w' + 1 + 1 + (kitSched (sweepS n) (sweepL w')).length) * sweepK w' ≤ _
  rw [hlen]
  have hW : w' + 1 ≤ n + 1 := by omega
  have hS : sweepS n ≤ 18432 * (n + 1) := by unfold sweepS; omega
  have hL : sweepL w' ≤ 2 * (w' + 1) := by unfold sweepL; omega
  have hK : sweepK w' ≤ 10 * (w' + 1) := by unfold sweepK; omega
  have hcube : (w' + 1) ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left hW 3
  have h1 : w' + 1 ≤ (n + 1) ^ 3 := by
    have : n + 1 ≤ (n + 1) ^ 3 := by
      have h2 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      calc n + 1 = (n + 1) * 1 := by omega
        _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ h2
        _ = (n + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
    omega
  have hsq : (w' + 1) * (n + 1) ≤ (n + 1) ^ 3 := by
    have h2 : (w' + 1) * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ hW
    have h3 : (n + 1) * (n + 1) ≤ (n + 1) ^ 3 := by
      have : (n + 1) * (n + 1) = (n + 1) ^ 2 := by rw [Nat.pow_two]
      rw [this]
      calc (n + 1) ^ 2 = (n + 1) ^ 2 * 1 := by omega
        _ ≤ (n + 1) ^ 2 * (n + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (n + 1) ^ 3 := by rw [← Nat.pow_succ]
    omega
  -- per-run wires
  have hrun : w' + kIC w' + 1 + 1 + 2 * sweepL w' * sweepS n ≤ 73911 * (n + 1) ^ 3 := by
    have a1 : kIC w' ≤ 178 * (n + 1) ^ 3 := Nat.le_trans hk (Nat.mul_le_mul_left _ hcube)
    have a2 : 2 * sweepL w' * sweepS n ≤ 2 * (2 * (w' + 1)) * (18432 * (n + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) hS
    have a3 : 2 * (2 * (w' + 1)) * (18432 * (n + 1)) = 73728 * ((w' + 1) * (n + 1)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have a4 : 73728 * ((w' + 1) * (n + 1)) ≤ 73728 * (n + 1) ^ 3 := Nat.mul_le_mul_left _ hsq
    omega
  calc (w' + kIC w' + 1 + 1 + 2 * sweepL w' * sweepS n) * sweepK w'
      ≤ (73911 * (n + 1) ^ 3) * (10 * (w' + 1)) := Nat.mul_le_mul hrun hK
    _ ≤ (73911 * (n + 1) ^ 3) * (10 * (n + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW)
    _ = 739110 * (n + 1) ^ 4 := by
      have h4 : (n + 1) ^ 3 * (n + 1) = (n + 1) ^ 4 := by rw [← Nat.pow_succ]
      calc (73911 * (n + 1) ^ 3) * (10 * (n + 1))
          = 739110 * ((n + 1) ^ 3 * (n + 1)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 739110 * (n + 1) ^ 4 := by rw [h4]

/-- **PROVED.** Total wire count of `widthSweepCircuit n` is at most `739110 (n + 1) ^ 5`. -/
theorem widthSweepWires_poly (n : Nat) : widthSweepWires n ≤ 739110 * (n + 1) ^ 5 := by
  show sweepWiresFrom n (candWidths n) ≤ _
  rw [sweepWiresFrom_eq_sum]
  have h := sum_map_le_length_mul (blockWires n) (739110 * (n + 1) ^ 4) (candWidths n)
    (fun x hx => blockWires_le n x (candWidths_le hx))
  have hlen : (candWidths n).length ≤ n + 1 := by rw [candWidths_length]; omega
  calc ((candWidths n).map (blockWires n)).sum
      ≤ (candWidths n).length * (739110 * (n + 1) ^ 4) := h
    _ ≤ (n + 1) * (739110 * (n + 1) ^ 4) := Nat.mul_le_mul_right _ hlen
    _ = 739110 * (n + 1) ^ 5 := by
      have h5 : (n + 1) * (n + 1) ^ 4 = (n + 1) ^ 5 := by rw [Nat.mul_comm]; rw [← Nat.pow_succ]
      calc (n + 1) * (739110 * (n + 1) ^ 4) = 739110 * ((n + 1) * (n + 1) ^ 4) := by
            simp only [Nat.mul_assoc, Nat.mul_comm]
        _ = 739110 * (n + 1) ^ 5 := by rw [h5]


/-- Gate count of one block, bounded by `1793802250 (n + 1) ^ 6` for candidate widths `w' ≤ n`. -/
theorem blockCircuit_length_le_poly (n w' : Nat) (hw : w' ≤ n) :
    (blockCircuit n w').length ≤ 1793802250 * (n + 1) ^ 6 := by
  have hb := blockCircuit_length_le n w'
  have hW : w' + 1 ≤ n + 1 := by omega
  have hS : sweepS n ≤ 18432 * (n + 1) := by unfold sweepS; omega
  have hK : sweepK w' ≤ 10 * (w' + 1) := by unfold sweepK; omega
  have h4 : (w' + 1) ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left hW 4
  have hinner : w' + 9732 * sweepS n * (w' + 1) ^ 4 ≤ 179380225 * (n + 1) ^ 5 := by
    have a1 : 9732 * sweepS n * (w' + 1) ^ 4 ≤ 9732 * (18432 * (n + 1)) * (n + 1) ^ 4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) h4
    have a2 : 9732 * (18432 * (n + 1)) * (n + 1) ^ 4 = 179380224 * ((n + 1) * (n + 1) ^ 4) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have a3 : (n + 1) * (n + 1) ^ 4 = (n + 1) ^ 5 := by rw [Nat.mul_comm]; rw [← Nat.pow_succ]
    have a4 : n + 1 ≤ (n + 1) ^ 5 := by
      calc n + 1 = (n + 1) * 1 := by omega
        _ ≤ (n + 1) * (n + 1) ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
        _ = (n + 1) ^ 5 := a3
    omega
  calc (blockCircuit n w').length
      ≤ sweepK w' * (w' + 9732 * sweepS n * (w' + 1) ^ 4) := hb
    _ ≤ (10 * (w' + 1)) * (179380225 * (n + 1) ^ 5) := Nat.mul_le_mul hK hinner
    _ ≤ (10 * (n + 1)) * (179380225 * (n + 1) ^ 5) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hW)
    _ = 1793802250 * (n + 1) ^ 6 := by
      have h6 : (n + 1) * (n + 1) ^ 5 = (n + 1) ^ 6 := by rw [Nat.mul_comm]; rw [← Nat.pow_succ]
      calc (10 * (n + 1)) * (179380225 * (n + 1) ^ 5)
          = 1793802250 * ((n + 1) * (n + 1) ^ 5) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 1793802250 * (n + 1) ^ 6 := by rw [h6]

/-- **PROVED.** Total gate count of `widthSweepCircuit n` is at most `1793802250 (n + 1) ^ 7`. -/
theorem widthSweepCircuit_length_poly (n : Nat) :
    (widthSweepCircuit n).length ≤ 1793802250 * (n + 1) ^ 7 := by
  show (sweepCircuitFrom n (candWidths n)).length ≤ _
  rw [sweepCircuitFrom_length]
  have h := sum_map_le_length_mul (fun w' => (blockCircuit n w').length)
    (1793802250 * (n + 1) ^ 6) (candWidths n)
    (fun x hx => blockCircuit_length_le_poly n x (candWidths_le hx))
  have hlen : (candWidths n).length ≤ n + 1 := by rw [candWidths_length]; omega
  calc ((candWidths n).map (fun w' => (blockCircuit n w').length)).sum
      ≤ (candWidths n).length * (1793802250 * (n + 1) ^ 6) := h
    _ ≤ (n + 1) * (1793802250 * (n + 1) ^ 6) := Nat.mul_le_mul_right _ hlen
    _ = 1793802250 * (n + 1) ^ 7 := by
      have h7 : (n + 1) * (n + 1) ^ 6 = (n + 1) ^ 7 := by rw [Nat.mul_comm]; rw [← Nat.pow_succ]
      calc (n + 1) * (1793802250 * (n + 1) ^ 6) = 1793802250 * ((n + 1) * (n + 1) ^ 6) := by
            simp only [Nat.mul_assoc, Nat.mul_comm]
        _ = 1793802250 * (n + 1) ^ 7 := by rw [h7]

/-- **PROVED.** Exact Hadamard count of the width-sweep circuit:
    `∑_{w' = 2}^{n} sweepK w' · (w' + 6 · sweepL w' · sweepS n)`. -/
theorem widthSweepCircuit_countH (n : Nat) :
    countH (widthSweepCircuit n) =
      ((candWidths n).map (fun w' => sweepK w' * (w' + 6 * sweepL w' * sweepS n))).sum := by
  show countH (sweepCircuitFrom n (candWidths n)) = _
  rw [sweepCircuitFrom_countH]
  congr 1
  apply List.map_congr_left
  intro w' _
  exact blockCircuit_countH n w'


end WidthSweep
end Stage4
end PvsBQP
