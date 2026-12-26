import StabRankCore
import TableauToffoliUniform
import LogToffoliUniform

/-!
# P-Uniform Adaptive Stabilizer-Rank Simulation (`StabRankUniform`)

This module lifts the exact stabilizer-rank / Z-orthogonal control-wire splitting theory from
`StabRankCore` to full **P-uniform (`UniformP`)** classical simulation, proves a strict
separation witness defeating `normalizeConeTableau` (and all 7 prior normalizers in the repo!),
and establishes the tightened irreducible open residual `StabRankCoreCompressionOpen`.

## Main results
1. **`LogStabSplit` & oblivious classical compiler `compileStabSplit`:**
   For any circuit `c` whose safe Z-orthogonal Toffoli-control wires `ws = safeSplitWires c`
   eliminate all Toffolis across all `2^{ws.length}` Clifford branches, `compileStabSplit c`
   is an oblivious `ClassicalCircuit n` of size `poly(n, 2^{ws.length})` that exactly decides
   `c` (`compileStabSplit_correct`, `compileStabSplit_size_poly`).
2. **P-uniform `BitArrayRM` emitter `stabSplitEmitter` & `UniformP` theorems:**
   - `compileStabSplit_pUniform`, `logStabSplit_in_uniformP`,
     `normalizeConeTableau_logStabSplit_in_uniformP`.
3. **Strict separation witness `stabRankWitnessFamily`:**
   Defeats `LogHadamard`, `LogToffoli`, `SplitLogToffoli`, and ALL 8 prior normalizers
   (`normalizeConeH` through `normalizeConeTableau`) simultaneously while collapsing to
   stabilizer rank 2 under `stabRankDecomp` and residing unconditionally in `UniformP`
   (`stabRankWitnessFamily_strict_separation`).
4. **Tightened irreducible open residual `StabRankCoreCompressionOpen`:**
   Exact biconditionals `StabRankCoreCompressionOpen ↔ NormalizedConeTableauCoreCompressionOpen
   ↔ InterleavedInterferenceCompressionOpen ↔ P_eq_BQP_uniform` (leaving `P_eq_BQP_uniform`
   honestly open).
-/

namespace PvsBQP
namespace StabRankUniform

open PvsBQP.StabRankCore
open PvsBQP.TableauToffoliCore
open PvsBQP.TableauToffoliUniform
open PvsBQP.LogToffoliUniform
open PvsBQP.CliffordUniform
open PvsBQP.SparseHadamardAttack
open PvsBQP.InterferenceAttack
open PvsBQP.FinalInterferenceAttack
open PvsBQP.PropZXCore
open LHC

/-! ## 1. Canonical Safe Split Wires `safeSplitWires`, `LogStabSplit` & Simultaneous Conditioning -/

/-- Whether wire `w` appears as a control of some Toffoli gate in `gs`. -/
def isToffoliControl {m : Nat} (w : Fin m) (gs : List (QGate m)) : Bool :=
  gs.any fun g =>
    match g with
    | .toffoli a b _ _ _ => decide (a = w) || decide (b = w)
    | _ => false

/-- Canonical deduplicated list of safe Z-orthogonal Toffoli-control split wires of `c`. -/
def safeSplitWires {n : Nat} (c : QuantumCircuit n) : List (Fin (n + c.ancillas)) :=
  (List.finRange (n + c.ancillas)).filter fun w =>
    isSafeSplitWire c w && isToffoliControl w c.gates

theorem safeSplitWires_nodup {n : Nat} (c : QuantumCircuit n) :
    (safeSplitWires c).Nodup :=
  (List.nodup_finRange (n + c.ancillas)).filter _

theorem safeSplitWires_safe {n : Nat} (c : QuantumCircuit n) :
    ∀ w ∈ safeSplitWires c, isSafeSplitWire c w = true := by
  intro w hw
  unfold safeSplitWires at hw
  rw [List.mem_filter] at hw
  exact (Bool.and_eq_true _ _).mp hw.2 |>.1

/-- **`LogStabSplit`**: the family has `O(log n)` safe Z-orthogonal Toffoli-control split
    wires, and splitting on them eliminates every Toffoli in every Clifford branch. -/
def LogStabSplit (f : QuantumFamily) : Prop :=
  (∃ a b : Nat, ∀ n, (safeSplitWires (f n)).length ≤ a * Nat.log2 n + b) ∧
  (∀ n, ∀ br ∈ condBranches (f n) (safeSplitWires (f n)), toffoliCount br.gates = 0)

/-- Simultaneous forward conditioning of `gs` on split-wire set `inW` with assignment `val`
    and live `seenH` flags. -/
def condFwdGates {m : Nat} (inW val : Fin m → Bool) :
    (Fin m → Bool) → List (QGate m) → List (QGate m)
  | _, [] => []
  | seenH, g :: rest =>
    match g with
    | .h t =>
      if inW t then
        let seenH' := fun u => if u = t then true else seenH u
        (if val t then [.x t] else []) ++ condFwdGates inW val seenH' rest
      else
        .h t :: condFwdGates inW val seenH rest
    | .x t => .x t :: condFwdGates inW val seenH rest
    | .cnot c t hct =>
      if inW c then
        (if seenH c && val c then [.x t] else []) ++ condFwdGates inW val seenH rest
      else
        .cnot c t hct :: condFwdGates inW val seenH rest
    | .toffoli a b t ha hb =>
      if inW a then
        if inW b then
          (if seenH a && val a && seenH b && val b then [.x t] else []) ++
            condFwdGates inW val seenH rest
        else
          (if seenH a && val a then [.cnot b t hb] else []) ++
            condFwdGates inW val seenH rest
      else if inW b then
        (if seenH b && val b then [.cnot a t ha] else []) ++
          condFwdGates inW val seenH rest
      else
        .toffoli a b t ha hb :: condFwdGates inW val seenH rest

/-- Simultaneous reverse conditioning of `gsRev` (the reversed gate list) with live `afterH`
    flags (initialized to `true` at the end of the circuit and flipped to `false` upon passing
    the unique `.h w`). -/
def condRevGates {m : Nat} (inW val : Fin m → Bool) :
    (Fin m → Bool) → List (QGate m) → List (QGate m)
  | _, [] => []
  | afterH, g :: rest =>
    match g with
    | .h t =>
      if inW t then
        let afterH' := fun u => if u = t then false else afterH u
        (if val t then [.x t] else []) ++ condRevGates inW val afterH' rest
      else
        .h t :: condRevGates inW val afterH rest
    | .x t => .x t :: condRevGates inW val afterH rest
    | .cnot c t hct =>
      if inW c then
        (if afterH c && val c then [.x t] else []) ++ condRevGates inW val afterH rest
      else
        .cnot c t hct :: condRevGates inW val afterH rest
    | .toffoli a b t ha hb =>
      if inW a then
        if inW b then
          (if afterH a && val a && afterH b && val b then [.x t] else []) ++
            condRevGates inW val afterH rest
        else
          (if afterH a && val a then [.cnot b t hb] else []) ++
            condRevGates inW val afterH rest
      else if inW b then
        (if afterH b && val b then [.cnot a t ha] else []) ++
          condRevGates inW val afterH rest
      else
        .toffoli a b t ha hb :: condRevGates inW val afterH rest

/-- Extract bit `idx` of `k` (true iff `(k / 2^idx) % 2 = 1`). -/
def bitOfNat (k idx : Nat) : Bool :=
  decide ((k / 2 ^ idx) % 2 = 1)

/-- Assignment function for branch index `k` given split-wire list `ws`:
    `ws[j]` receives `bitOfNat k j`. -/
def assignOfK {m : Nat} (ws : List (Fin m)) (k : Nat) (u : Fin m) : Bool :=
  match ws.idxOf? u with
  | some j => bitOfNat k j
  | none => false

/-- Membership predicate for `ws`. -/
def inListB {m : Nat} (ws : List (Fin m)) (u : Fin m) : Bool :=
  ws.any (fun w => decide (w = u))

theorem inListB_eq_true {m : Nat} (ws : List (Fin m)) (u : Fin m) :
    inListB ws u = true ↔ u ∈ ws := by
  unfold inListB
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩

theorem condFwdGates_congr {m : Nat} {inW1 inW2 val1 val2 s1 s2 : Fin m → Bool}
    (hW : ∀ u, inW1 u = inW2 u) (hV : ∀ u, inW1 u = true → val1 u = val2 u)
    (hS : ∀ u, inW1 u = true → s1 u = s2 u) (gs : List (QGate m)) :
    condFwdGates inW1 val1 s1 gs = condFwdGates inW2 val2 s2 gs := by
  induction gs generalizing s1 s2 with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | h t =>
      simp only [condFwdGates, hW t]
      cases hwt : inW2 t with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1; exact ih hS
      | true =>
        have hwt1 : inW1 t = true := by rw [hW t]; exact hwt
        simp only [↓reduceIte, hV t hwt1]
        congr 1
        apply ih
        intro u hu
        by_cases hut : u = t
        · subst hut; simp
        · simp [hut, hS u hu]
    | x t =>
      simp only [condFwdGates]; congr 1; exact ih hS
    | cnot c t hct =>
      simp only [condFwdGates, hW c]
      cases hwc : inW2 c with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; exact ih hS
      | true =>
        have hwc1 : inW1 c = true := by rw [hW c]; exact hwc
        simp only [↓reduceIte, hV c hwc1, hS c hwc1]; congr 1; exact ih hS
    | toffoli a b t ha hb =>
      simp only [condFwdGates, hW a, hW b]
      cases hwa : inW2 a with
      | false =>
        cases hwb : inW2 b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; exact ih hS
        | true =>
          have hwb1 : inW1 b = true := by rw [hW b]; exact hwb
          simp only [Bool.false_eq_true, ↓reduceIte, hV b hwb1, hS b hwb1]; congr 1; exact ih hS
      | true =>
        have hwa1 : inW1 a = true := by rw [hW a]; exact hwa
        cases hwb : inW2 b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hV a hwa1, hS a hwa1]; congr 1; exact ih hS
        | true =>
          have hwb1 : inW1 b = true := by rw [hW b]; exact hwb
          simp only [↓reduceIte, hV a hwa1, hS a hwa1, hV b hwb1, hS b hwb1]; congr 1; exact ih hS

theorem condFwdGates_step_condGatesOn {m : Nat} (w : Fin m) (vw : Bool)
    (inW val : Fin m → Bool) (hw : inW w = false)
    (hnoT : ∀ u, inW u = true → ∀ g ∈ ([] : List (QGate m)), gateTargetsZ u g = false)
    (seenH : Fin m → Bool) (seenHw : Bool) (gs : List (QGate m))
    (hnoTgs : ∀ g ∈ gs, gateTargetsZ w g = false) :
    condFwdGates inW val seenH (condGatesOn w vw seenHw gs) =
      condFwdGates (fun u => if u = w then true else inW u)
        (fun u => if u = w then vw else val u)
        (fun u => if u = w then seenHw else seenH u) gs := by
  have _ := hnoT
  induction gs generalizing seenH seenHw with
  | nil => rfl
  | cons g rest ih =>
    have hnoT_g : gateTargetsZ w g = false := hnoTgs g (List.Mem.head _)
    have hnoT_r : ∀ g' ∈ rest, gateTargetsZ w g' = false := fun g' hg' => hnoTgs g' (List.Mem.tail _ hg')
    cases g with
    | h t =>
      by_cases htw : t = w
      · subst htw
        simp only [condGatesOn, condFwdGates, ↓reduceIte]
        have hrec := ih seenH true hnoT_r
        have hcongr : condFwdGates (fun u => if u = t then true else inW u)
            (fun u => if u = t then vw else val u)
            (fun u => if u = t then true else if u = t then seenHw else seenH u) rest =
          condFwdGates (fun u => if u = t then true else inW u)
            (fun u => if u = t then vw else val u)
            (fun u => if u = t then true else seenH u) rest := by
          apply condFwdGates_congr (fun _ => rfl) (fun _ _ => rfl)
          intro u _; by_cases hut : u = t <;> simp [hut]
        rw [hcongr]
        cases vw with
        | false => simpa using hrec
        | true => simpa [condFwdGates] using congrArg (.x t :: ·) hrec
      · simp only [condGatesOn, condFwdGates, htw, ↓reduceIte]
        cases hwt : inW t with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact congrArg (.h t :: ·) (ih seenH seenHw hnoT_r)
        | true =>
          simp only [↓reduceIte]
          have hrec := ih (fun u => if u = t then true else seenH u) seenHw hnoT_r
          have hcongr : condFwdGates (fun u => if u = w then true else inW u)
              (fun u => if u = w then vw else val u)
              (fun u => if u = t then true else if u = w then seenHw else seenH u) rest =
            condFwdGates (fun u => if u = w then true else inW u)
              (fun u => if u = w then vw else val u)
              (fun u => if u = w then seenHw else if u = t then true else seenH u) rest := by
            apply condFwdGates_congr (fun _ => rfl) (fun _ _ => rfl)
            intro u _
            by_cases hut : u = t
            · subst hut; simp [htw]
            · simp [hut]
          cases val t <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
          · rw [hcongr]; exact hrec
          · congr 1; rw [hcongr]; exact hrec
    | x t =>
      simp only [condGatesOn, condFwdGates]
      exact congrArg (.x t :: ·) (ih seenH seenHw hnoT_r)
    | cnot c t hct =>
      by_cases hcw : c = w
      · subst hcw
        simp only [condGatesOn, condFwdGates, ↓reduceIte]
        have hrec := ih seenH seenHw hnoT_r
        cases seenHw <;> cases vw <;> simp [condFwdGates, hrec]
      · simp only [condGatesOn, condFwdGates, hcw, ↓reduceIte]
        cases hwc : inW c with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact congrArg (.cnot c t hct :: ·) (ih seenH seenHw hnoT_r)
        | true =>
          simp only [↓reduceIte]
          have hrec := ih seenH seenHw hnoT_r
          cases seenH c <;> cases val c <;> simp [hrec]
    | toffoli a b t ha hb =>
      by_cases haw : a = w
      · subst haw
        simp only [condGatesOn, condFwdGates, ↓reduceIte]
        have hrec := ih seenH seenHw hnoT_r
        by_cases hbw : b = a
        · subst hbw
          simp only [↓reduceIte]
          cases seenHw <;> cases vw <;> simp [condFwdGates, hrec]
        · simp only [hbw, ↓reduceIte]
          cases hwb : inW b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases seenHw <;> cases vw <;> simp [condFwdGates, hwb, hrec]
          | true =>
            simp only [↓reduceIte]
            cases seenHw <;> cases vw <;> cases hsb : seenH b <;> cases hvb : val b <;>
              simp [condFwdGates, hwb, hsb, hvb, hrec]
      · by_cases hbw : b = w
        · subst hbw
          simp only [condGatesOn, condFwdGates, haw, ↓reduceIte]
          have hrec := ih seenH seenHw hnoT_r
          cases hwa : inW a with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases seenHw <;> cases vw <;> simp [condFwdGates, hwa, hrec]
          | true =>
            simp only [↓reduceIte]
            cases hsa : seenH a <;> cases hva : val a <;> cases seenHw <;> cases vw <;>
              simp [condFwdGates, hwa, hsa, hva, hrec]
        · simp only [condGatesOn, condFwdGates, haw, hbw, ↓reduceIte]
          have hrec := ih seenH seenHw hnoT_r
          cases hwa : inW a <;> cases hwb : inW b <;>
            simp [hrec]

theorem condFwdGates_eq_condGatesList {m : Nat} (ws : List (Fin m)) (hnd : ws.Nodup)
    (val : Fin m → Bool) (gs : List (QGate m))
    (hnoT : ∀ w ∈ ws, ∀ g ∈ gs, gateTargetsZ w g = false) :
    condGatesList gs (ws.map fun w => (w, val w)) =
      condFwdGates (inListB ws) val (fun _ => false) gs := by
  induction ws generalizing gs with
  | nil =>
    have h0 : ∀ gs' : List (QGate m), condFwdGates (fun _ => false) val (fun _ => false) gs' = gs' := by
      intro gs'; induction gs' with
      | nil => rfl
      | cons g rest ih => cases g <;> simp [condFwdGates, ih]
    exact (h0 gs).symm
  | cons w rest ih =>
    cases hnd with
    | cons hwNotIn hndRest =>
      simp only [List.map_cons, condGatesList]
      have hnoT_w : ∀ g ∈ gs, gateTargetsZ w g = false := hnoT w (List.Mem.head _)
      have hnoT_rest : ∀ u ∈ rest, ∀ g ∈ condGatesOn w (val w) false gs, gateTargetsZ u g = false := by
        intro u hu
        have hne : u ≠ w := (hwNotIn u hu).symm
        exact gateTargetsZ_condGatesOn_ne hne (val w) false gs (hnoT u (List.Mem.tail _ hu))
      rw [ih hndRest (condGatesOn w (val w) false gs) hnoT_rest]
      have hwFalse : inListB rest w = false := by
        cases h : inListB rest w with
        | false => rfl
        | true =>
          have hmem := (inListB_eq_true rest w).mp h
          exact False.elim (hwNotIn w hmem rfl)
      rw [condFwdGates_step_condGatesOn w (val w) (inListB rest) val hwFalse (by intro _ _ g hg; cases hg)
        (fun _ => false) false gs hnoT_w]
      apply condFwdGates_congr
      · intro u; simp only [inListB, List.any_cons]; by_cases huw : u = w
        · subst huw; simp
        · simp [huw, Ne.symm huw]
      · intro u _; by_cases huw : u = w <;> simp [huw]
      · intro u _; by_cases huw : u = w <;> simp [huw]

theorem condRevGates_append {m : Nat} (inW val : Fin m → Bool)
    (afterH : Fin m → Bool) (l1 l2 : List (QGate m)) :
    condRevGates inW val afterH (l1 ++ l2) =
      condRevGates inW val afterH l1 ++
        condRevGates inW val (fun u => if inW u && decide (0 < hCountOn u l1) then false else afterH u) l2 := by
  induction l1 generalizing afterH with
  | nil =>
    simp only [List.nil_append, condRevGates]
    have h0 : (fun u : Fin m => if (inW u && decide (0 < hCountOn u [])) = true then false else afterH u) = afterH := by
      funext u; simp [hCountOn]
    rw [h0]
  | cons g rest ih =>
    cases g with
    | h t =>
      simp only [List.cons_append, condRevGates]
      cases hwt : inW t with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append]
        congr 1
        rw [ih afterH]
        congr 1
        have heq : (fun u => if (inW u && decide (0 < hCountOn u rest)) = true then false else afterH u) =
            (fun u => if (inW u && decide (0 < hCountOn u (.h t :: rest))) = true then false else afterH u) := by
          funext u
          by_cases hut : u = t
          · subst hut; simp [hwt]
          · simp [hCountOn, Ne.symm hut]
        rw [heq]
      | true =>
        simp only [↓reduceIte, List.append_assoc]
        congr 1
        rw [ih (fun u => if u = t then false else afterH u)]
        congr 1
        have heq : (fun u => if (inW u && decide (0 < hCountOn u rest)) = true then false
              else if u = t then false else afterH u) =
            (fun u => if (inW u && decide (0 < hCountOn u (.h t :: rest))) = true then false else afterH u) := by
          funext u
          by_cases hut : u = t
          · subst hut; simp [hwt, hCountOn]
          · simp [hut, hCountOn, Ne.symm hut]
        rw [heq]
    | x t =>
      simp only [List.cons_append, condRevGates, hCountOn]
      exact congrArg (.x t :: ·) (ih afterH)
    | cnot c t hct =>
      simp only [List.cons_append, condRevGates, hCountOn]
      cases hwc : inW c with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append]
        exact congrArg (.cnot c t hct :: ·) (ih afterH)
      | true =>
        simp only [↓reduceIte, List.append_assoc]
        exact congrArg _ (ih afterH)
    | toffoli a b t ha hb =>
      simp only [List.cons_append, condRevGates, hCountOn]
      cases hwa : inW a <;> cases hwb : inW b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.append_assoc, ih afterH] <;> rfl

theorem hCountOn_reverse {m : Nat} (u : Fin m) (gs : List (QGate m)) :
    hCountOn u gs.reverse = hCountOn u gs := by
  have happ : ∀ l1 l2 : List (QGate m), hCountOn u (l1 ++ l2) = hCountOn u l1 + hCountOn u l2 := by
    intro l1 l2; induction l1 with
    | nil => simp [hCountOn]
    | cons g r ih => cases g <;> simp [hCountOn, ih] <;> omega
  induction gs with
  | nil => rfl
  | cons g r ih =>
    rw [List.reverse_cons, happ, ih]
    cases g <;> simp [hCountOn] <;> omega

theorem condFwdGates_reverse_eq_condRevGates {m : Nat} (inW val : Fin m → Bool)
    (gs : List (QGate m)) (seenH : Fin m → Bool)
    (hcnt : ∀ w, inW w = true → (seenH w = false ∧ hCountOn w gs = 1) ∨ (seenH w = true ∧ hCountOn w gs = 0)) :
    (condFwdGates inW val seenH gs).reverse =
      condRevGates inW val (fun _ => true) gs.reverse := by
  induction gs generalizing seenH with
  | nil => rfl
  | cons g rest ih =>
    rw [List.reverse_cons, condRevGates_append]
    cases g with
    | h t =>
      cases hwt : inW t with
      | false =>
        have hcnt' : ∀ w, inW w = true →
            (seenH w = false ∧ hCountOn w rest = 1) ∨ (seenH w = true ∧ hCountOn w rest = 0) := by
          intro w hw
          have htw : t ≠ w := fun heq => by subst heq; simp [hwt] at hw
          simpa [hCountOn, htw] using hcnt w hw
        simp only [condFwdGates, condRevGates, hwt, Bool.false_eq_true, ↓reduceIte,
          List.reverse_cons, ih seenH hcnt']
      | true =>
        have hcnt' : ∀ w, inW w = true →
            ((if w = t then true else seenH w) = false ∧ hCountOn w rest = 1) ∨
            ((if w = t then true else seenH w) = true ∧ hCountOn w rest = 0) := by
          intro w hw
          by_cases hwt' : w = t
          · subst hwt'
            rcases hcnt w hw with ⟨_, hc⟩ | ⟨_, hc⟩
            · simp only [hCountOn, ↓reduceIte] at hc
              exact Or.inr ⟨by simp, by omega⟩
            · simp [hCountOn] at hc
          · have htw : t ≠ w := Ne.symm hwt'
            simpa [hwt', hCountOn, htw] using hcnt w hw
        simp only [condFwdGates, condRevGates, hwt, ↓reduceIte, List.reverse_append,
          ih (fun u => if u = t then true else seenH u) hcnt']
        cases val t <;> simp
    | x t =>
      have hcnt' : ∀ w, inW w = true →
          (seenH w = false ∧ hCountOn w rest = 1) ∨ (seenH w = true ∧ hCountOn w rest = 0) :=
        fun w hw => by simpa [hCountOn] using hcnt w hw
      simp only [condFwdGates, condRevGates, List.reverse_cons, ih seenH hcnt']
    | cnot c t hct =>
      have hcnt' : ∀ w, inW w = true →
          (seenH w = false ∧ hCountOn w rest = 1) ∨ (seenH w = true ∧ hCountOn w rest = 0) :=
        fun w hw => by simpa [hCountOn] using hcnt w hw
      cases hwc : inW c with
      | false =>
        simp only [condFwdGates, condRevGates, hwc, Bool.false_eq_true, ↓reduceIte,
          List.reverse_cons, ih seenH hcnt']
      | true =>
        have hflag : (if (true && decide (0 < hCountOn c rest.reverse)) = true then false else true) = seenH c := by
          rw [hCountOn_reverse]
          rcases hcnt' c hwc with ⟨hs, hc⟩ | ⟨hs, hc⟩ <;> simp [hs, hc]
        simp only [condFwdGates, condRevGates, hwc, ↓reduceIte, List.reverse_append, ih seenH hcnt']
        rw [hflag]; cases seenH c <;> cases val c <;> simp
    | toffoli a b t ha hb =>
      have hcnt' : ∀ w, inW w = true →
          (seenH w = false ∧ hCountOn w rest = 1) ∨ (seenH w = true ∧ hCountOn w rest = 0) :=
        fun w hw => by simpa [hCountOn] using hcnt w hw
      cases hwa : inW a with
      | false =>
        cases hwb : inW b with
        | false =>
          simp only [condFwdGates, condRevGates, hwa, hwb, Bool.false_eq_true, ↓reduceIte,
            List.reverse_cons, ih seenH hcnt']
        | true =>
          have hfb : (if (true && decide (0 < hCountOn b rest.reverse)) = true then false else true) = seenH b := by
            rw [hCountOn_reverse]
            rcases hcnt' b hwb with ⟨hs, hc⟩ | ⟨hs, hc⟩ <;> simp [hs, hc]
          simp only [condFwdGates, condRevGates, hwa, hwb, Bool.false_eq_true, ↓reduceIte,
            List.reverse_append, ih seenH hcnt']
          rw [hfb]; cases seenH b <;> cases val b <;> simp
      | true =>
        have hfa : (if (true && decide (0 < hCountOn a rest.reverse)) = true then false else true) = seenH a := by
          rw [hCountOn_reverse]
          rcases hcnt' a hwa with ⟨hs, hc⟩ | ⟨hs, hc⟩ <;> simp [hs, hc]
        cases hwb : inW b with
        | false =>
          simp only [condFwdGates, condRevGates, hwa, hwb, Bool.false_eq_true, ↓reduceIte,
            List.reverse_append, ih seenH hcnt']
          rw [hfa]; cases seenH a <;> cases val a <;> simp
        | true =>
          have hfb : (if (true && decide (0 < hCountOn b rest.reverse)) = true then false else true) = seenH b := by
            rw [hCountOn_reverse]
            rcases hcnt' b hwb with ⟨hs, hc⟩ | ⟨hs, hc⟩ <;> simp [hs, hc]
          simp only [condFwdGates, condRevGates, hwa, hwb, ↓reduceIte,
            List.reverse_append, ih seenH hcnt']
          rw [hfa, hfb]; cases seenH a <;> cases val a <;> cases seenH b <;> cases val b <;> simp

/-! ## 2. Oblivious Classical Compiler `compileStabSplit` & Exact Correctness -/

/-- The `k`-th conditioned reverse gate list for circuit `c` and its `safeSplitWires c`. -/
def branchRevGates {n : Nat} (c : QuantumCircuit n) (k : Nat) : List (QGate (n + c.ancillas)) :=
  condRevGates (inListB (safeSplitWires c)) (assignOfK (safeSplitWires c) k) (fun _ => true) c.gates.reverse

/-- The `k`-th conditioned forward gate list for circuit `c` and its `safeSplitWires c`. -/
def branchFwdGates {n : Nat} (c : QuantumCircuit n) (k : Nat) : List (QGate (n + c.ancillas)) :=
  condFwdGates (inListB (safeSplitWires c)) (assignOfK (safeSplitWires c) k) (fun _ => false) c.gates

theorem branchFwdGates_reverse_eq {n : Nat} (c : QuantumCircuit n) (k : Nat) :
    (branchFwdGates c k).reverse = branchRevGates c k := by
  apply condFwdGates_reverse_eq_condRevGates
  intro w hw
  have hmem := (inListB_eq_true (safeSplitWires c) w).mp hw
  have hsafe := safeSplitWires_safe c w hmem
  simp only [isSafeSplitWire, Bool.and_eq_true, decide_eq_true_eq] at hsafe
  exact Or.inl ⟨rfl, hsafe.1.2⟩

theorem idxOf?_cons_eq {α : Type} [BEq α] [LawfulBEq α] (a : α) (l : List α) :
    (a :: l).idxOf? a = some 0 := by
  simp [List.idxOf?, List.findIdx?_cons]

theorem idxOf?_cons_ne {α : Type} [BEq α] [LawfulBEq α] {a b : α} (hne : b ≠ a) (l : List α) :
    (a :: l).idxOf? b = (l.idxOf? b).map (· + 1) := by
  have hbeq : (a == b) = false := beq_false_of_ne hne.symm
  simp only [List.idxOf?, List.findIdx?_cons, hbeq]
  cases l.findIdx? (· == b) <;> rfl

/-- Exact sum equivalence between `condGatesBranches gs ws` and `List.range (2^ws.length)`. -/
theorem condGatesBranches_sum_eq_range {m : Nat} (f : List (QGate m) → Int)
    (ws : List (Fin m)) (hnd : ws.Nodup) (gs : List (QGate m))
    (hnoT : ∀ w ∈ ws, ∀ g ∈ gs, gateTargetsZ w g = false) :
    ((condGatesBranches gs ws).map f).sum =
      ((List.range (2 ^ ws.length)).map (fun k =>
        f (condFwdGates (inListB ws) (assignOfK ws k) (fun _ => false) gs))).sum := by
  induction ws generalizing gs with
  | nil =>
    have h0 : condFwdGates (inListB ([] : List (Fin m))) (assignOfK [] 0) (fun _ => false) gs = gs := by
      simpa [condGatesList] using
        (condFwdGates_eq_condGatesList [] List.nodup_nil (assignOfK [] 0) gs (fun _ h => by cases h)).symm
    simp [condGatesBranches, h0]
  | cons w rest ih =>
    cases hnd with
    | cons hwNotIn hndRest =>
      simp only [condGatesBranches, List.map_append, List.sum_append, List.length_cons, Nat.pow_succ]
      have hnoT_w : ∀ g ∈ gs, gateTargetsZ w g = false := hnoT w (List.Mem.head _)
      have hnoT_F : ∀ u ∈ rest, ∀ g ∈ condGatesOn w false false gs, gateTargetsZ u g = false :=
        fun u hu => gateTargetsZ_condGatesOn_ne (hwNotIn u hu).symm false false gs (hnoT u (List.Mem.tail _ hu))
      have hnoT_T : ∀ u ∈ rest, ∀ g ∈ condGatesOn w true false gs, gateTargetsZ u g = false :=
        fun u hu => gateTargetsZ_condGatesOn_ne (hwNotIn u hu).symm true false gs (hnoT u (List.Mem.tail _ hu))
      rw [ih hndRest (condGatesOn w false false gs) hnoT_F,
          ih hndRest (condGatesOn w true false gs) hnoT_T]
      -- Split List.range (2^rest.length * 2) into even (2*k) and odd (2*k+1) indices!
      have heven_odd : ∀ (N : Nat) (g : Nat → Int),
          ((List.range (N * 2)).map g).sum =
            ((List.range N).map (fun k => g (2 * k))).sum +
            ((List.range N).map (fun k => g (2 * k + 1))).sum := by
        intro N g
        induction N with
        | zero => simp
        | succ k ihk =>
          rw [Nat.succ_mul, show k * 2 + 2 = (k * 2 + 1) + 1 from rfl]
          rw [List.range_succ, List.range_succ, List.map_append, List.map_append,
            List.sum_append, List.sum_append, ihk]
          rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
          simp only [List.map_singleton, List.sum_singleton]
          have h1 : k * 2 = 2 * k := Nat.mul_comm k 2
          rw [h1]
          omega
      rw [heven_odd (2 ^ rest.length)]
      have hwFalse : inListB rest w = false := by
        cases h : inListB rest w with
        | false => rfl
        | true => exact False.elim (hwNotIn w ((inListB_eq_true rest w).mp h) rfl)
      have hmatch : ∀ (b : Bool) (k : Nat),
          condFwdGates (inListB rest) (assignOfK rest k) (fun _ => false) (condGatesOn w b false gs) =
          condFwdGates (inListB (w :: rest)) (assignOfK (w :: rest) (2 * k + if b then 1 else 0)) (fun _ => false) gs := by
        intro b k
        rw [condFwdGates_step_condGatesOn w b (inListB rest) (assignOfK rest k) hwFalse
          (fun _ _ g hg => by cases hg) (fun _ => false) false gs hnoT_w]
        apply condFwdGates_congr
        · intro u; simp only [inListB, List.any_cons]; by_cases huw : u = w
          · subst huw; simp
          · simp [huw, Ne.symm huw]
        · intro u _
          by_cases huw : u = w
          · subst huw
            simp only [↓reduceIte, assignOfK, idxOf?_cons_eq, bitOfNat, Nat.pow_zero, Nat.div_one]
            cases b with
            | false => simp
            | true => simp
          · simp only [huw, ↓reduceIte, assignOfK, idxOf?_cons_ne huw]
            cases hidx : rest.idxOf? u with
            | none => rfl
            | some j =>
              simp only [Option.map_some, bitOfNat]
              have hdiv : (2 * k + if b then 1 else 0) / 2 ^ (j + 1) = k / 2 ^ j := by
                rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
                congr 1
                cases b <;> simp <;> omega
              exact congrArg (fun d => decide (d % 2 = 1)) hdiv.symm
        · intro u _; by_cases huw : u = w <;> simp [huw]
      congr 1
      · apply congrArg List.sum
        apply List.map_congr_left
        intro k _
        simpa using congrArg f (hmatch false k)
      · apply congrArg List.sum
        apply List.map_congr_left
        intro k _
        simpa using congrArg f (hmatch true k)

/-- Every branch `branchFwdGates c k` is a member of `condGatesBranches c.gates (safeSplitWires c)`. -/
theorem branchFwdGates_mem_condGatesBranches {n : Nat} (c : QuantumCircuit n) (k : Nat)
    (hk : k < 2 ^ (safeSplitWires c).length) :
    branchFwdGates c k ∈ condGatesBranches c.gates (safeSplitWires c) := by
  have haux : ∀ (ws : List (Fin (n + c.ancillas))) (gs : List (QGate (n + c.ancillas))) (k : Nat),
      ws.Nodup → (∀ w ∈ ws, ∀ g ∈ gs, gateTargetsZ w g = false) → k < 2 ^ ws.length →
      condFwdGates (inListB ws) (assignOfK ws k) (fun _ => false) gs ∈ condGatesBranches gs ws := by
    intro ws
    induction ws with
    | nil =>
      intro gs k _ _ _
      have h0 : condFwdGates (inListB ([] : List (Fin (n + c.ancillas)))) (assignOfK [] k) (fun _ => false) gs = gs := by
        simpa [condGatesList] using
          (condFwdGates_eq_condGatesList [] List.nodup_nil (assignOfK [] k) gs (fun _ h => by cases h)).symm
      simp [condGatesBranches, h0]
    | cons w rest ih =>
      intro gs k hnd hnoT hk'
      cases hnd with
      | cons hwNotIn hndRest =>
        have hnoT_w : ∀ g ∈ gs, gateTargetsZ w g = false := hnoT w (List.Mem.head _)
        have hlt : k / 2 < 2 ^ rest.length := by
          simp only [List.length_cons, Nat.pow_succ] at hk'; omega
        have hwFalse : inListB rest w = false := by
          cases h : inListB rest w with
          | false => rfl
          | true => exact False.elim (hwNotIn w ((inListB_eq_true rest w).mp h) rfl)
        let b : Bool := decide (k % 2 = 1)
        have hnoT_b : ∀ u ∈ rest, ∀ g ∈ condGatesOn w b false gs, gateTargetsZ u g = false :=
          fun u hu => gateTargetsZ_condGatesOn_ne (hwNotIn u hu).symm b false gs (hnoT u (List.Mem.tail _ hu))
        have hmem := ih (condGatesOn w b false gs) (k / 2) hndRest hnoT_b hlt
        have heq : condFwdGates (inListB rest) (assignOfK rest (k / 2)) (fun _ => false) (condGatesOn w b false gs) =
            condFwdGates (inListB (w :: rest)) (assignOfK (w :: rest) k) (fun _ => false) gs := by
          rw [condFwdGates_step_condGatesOn w b (inListB rest) (assignOfK rest (k / 2)) hwFalse
            (fun _ _ g hg => by cases hg) (fun _ => false) false gs hnoT_w]
          apply condFwdGates_congr
          · intro u; simp only [inListB, List.any_cons]; by_cases huw : u = w
            · subst huw; simp
            · simp [huw, Ne.symm huw]
          · intro u _
            by_cases huw : u = w
            · subst huw; simp [assignOfK, idxOf?_cons_eq, bitOfNat, b]
            · simp only [huw, ↓reduceIte, assignOfK, idxOf?_cons_ne huw]
              cases hidx : rest.idxOf? u with
              | none => rfl
              | some j =>
                simp only [Option.map_some, bitOfNat]
                have hdiv : k / 2 ^ (j + 1) = k / 2 / 2 ^ j := by
                  rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
                exact congrArg (fun d => decide (d % 2 = 1)) hdiv.symm
          · intro u _; by_cases huw : u = w <;> simp [huw]
        rw [heq] at hmem
        simp only [condGatesBranches, List.mem_append]
        cases hb : b
        · exact Or.inl (by simpa [hb] using hmem)
        · exact Or.inr (by simpa [hb] using hmem)
  apply haux (safeSplitWires c) c.gates k (safeSplitWires_nodup c) _ hk
  intro w hw
  have hsafe := safeSplitWires_safe c w hw
  simp only [isSafeSplitWire, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hsafe
  exact hsafe.2

/-! ### Layout & Oblivious Classical Circuit `compileStabSplit` -/

section Layout
variable {n : Nat} (c : QuantumCircuit n)

def Ms : Nat := n + c.ancillas
def Ss : Nat := (safeSplitWires c).length
def Vs : Nat := 2 ^ Ss c
def Ns : Nat := 2 * Vs c + 1
def Rs : Nat := 3 * Ms c + 14
def Qs : Nat := Ns c + Rs c
def XEs : Nat := 1 + Vs c * Qs c
def OUTs : Nat := XEs c + Ns c
def As : Nat := OUTs c + 1
def Ws : Nat := n + As c

/-- Output acceptance predicate: final one-hot index `i < V` iff `∑_k evalPauliBasis < 0`
    iff `stabSplitSimExp > 0`. -/
def goodPosS (V i : Nat) : Bool := decide (i < V)

/-- Per-branch classical circuit gadget for stabilizer-rank branch `k < 2^s` (with `T = 0`). -/
def stabBranchStepNG (k : Nat) : List NG :=
  let M := n + c.ancillas
  let N := Ns c
  let Q := Qs c
  let X := 1 + k * Q
  let Y := X + N
  let S := Y + 3 + 3 * M
  notG (Y + 1 + M + c.output.val) ++
  notG (Y + 2 + 3 * M) ++
  backBNG M Y S (branchRevGates c k) 0 0 ++
  (List.range n).flatMap (fun i => andG (Y + 1 + M + c.ancillas + i) (As c + i) Y) ++
  notG (Y + 1 + 2 * M) ++
  (List.range M).flatMap (fun i =>
    notG (Y + 1 + i) ++
    andG (Y + 1 + 2 * M + i) (Y + 1 + i) (Y + 1 + 2 * M + i + 1) ++
    notG (Y + 1 + i)) ++
  andG (Y + 2 + 3 * M) (Y + 1 + 3 * M) (S + 6) ++
  copyG Y (S + 7) ++ notG (S + 7) ++
  andG (S + 6) (S + 7) (S + 8) ++
  copyG (S + 6) (S + 9) ++ copyG (S + 8) (S + 9) ++
  copyG (S + 6) (S + 10) ++ notG (S + 10) ++
  (List.range N).flatMap (cellGates N X Q (S + 7))

/-- Full classical gate list for `compileStabSplit c`. -/
def compileStabSplitNG : List NG :=
  notG (1 + Vs c) ++
  (List.range (Vs c)).flatMap (stabBranchStepNG c) ++
  outGates (XEs c) (Ns c) (OUTs c) (goodPosS (Vs c))

/-- Compiled oblivious classical circuit for `c` via Z-orthogonal stabilizer-rank splitting. -/
def compileStabSplit : ClassicalCircuit n where
  ancillas := As c
  gates := (compileStabSplitNG c).filterMap (NG.toCG (Ws c))
  output := ⟨OUTs c, by unfold As; omega⟩

end Layout

/-! ### Correctness & Polynomial Size of `compileStabSplit` -/

private theorem ite_pos' {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ite_neg' {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

private theorem dite_pos' {α : Type} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by simp [h]

theorem evalBranchRev_toffoliFree {m : Nat} (gs : List (QGate m)) (ht : toffoliCount gs = 0)
    (st : BState m) :
    evalBranchRev gs 0 st = { active := st.active, p := gs.foldl (fun acc g => conjGate g acc) st.p } := by
  induction gs generalizing st with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | x t =>
      simp only [toffoliCount] at ht
      simpa [evalBranchRev, LogToffoliUniform.stepBranch] using ih ht { active := st.active, p := conjGate (.x t) st.p }
    | cnot c t hct =>
      simp only [toffoliCount] at ht
      simpa [evalBranchRev, LogToffoliUniform.stepBranch] using ih ht { active := st.active, p := conjGate (.cnot c t hct) st.p }
    | h t =>
      simp only [toffoliCount] at ht
      simpa [evalBranchRev, LogToffoliUniform.stepBranch] using ih ht { active := st.active, p := conjGate (.h t) st.p }
    | toffoli _ _ _ _ _ => simp [toffoliCount] at ht

theorem toffoliCount_reverse' {m : Nat} (gs : List (QGate m)) :
    toffoliCount gs.reverse = toffoliCount gs :=
  toffoliCount_reverse gs

/-- Exact per-branch specification for `stabBranchStepNG c k` when `branchRevGates c k` is Toffoli-free. -/
theorem stabBranchStepNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n) (k v : Nat)
    (hk : k < Vs c) (hv : v < Ns c)
    (ht : toffoliCount (branchRevGates c k) = 0)
    (hv' : shiftPos
      (noX (backConj (branchFwdGates c k) (pauliZ c.output)))
      (!(xor (backConj (branchFwdGates c k) (pauliZ c.output)).sign
        (bitDot (backConj (branchFwdGates c k) (pauliZ c.output)).z
          (x.padZeros c.ancillas).get))) v < Ns c)
    (hpos : noX (backConj (branchFwdGates c k) (pauliZ c.output)) = true →
      !(xor (backConj (branchFwdGates c k) (pauliZ c.output)).sign
        (bitDot (backConj (branchFwdGates c k) (pauliZ c.output)).z
          (x.padZeros c.ancillas).get)) = false → 1 ≤ v)
    (e : Env) (hz : e 0 = false)
    (hin : ∀ i : Fin n, e (As c + i.val) = x.get i)
    (hreg : ∀ i, i < Ns c → e (1 + k * Qs c + i) = decide (i = v))
    (hfresh : ∀ i, 1 + k * Qs c + Ns c ≤ i → i < 1 + (k + 1) * Qs c + Ns c → e i = false) :
    let pf := backConj (branchFwdGates c k) (pauliZ c.output)
    let mt := noX pf
    let same := !(xor pf.sign (bitDot pf.z (x.padZeros c.ancillas).get))
    (∀ i, i < Ns c → runN (Ws c) (stabBranchStepNG c k) e (1 + (k + 1) * Qs c + i) =
      decide (i = shiftPos mt same v)) ∧
    (∀ q, (q < 1 + k * Qs c + Ns c ∨ 1 + (k + 1) * Qs c + Ns c ≤ q) →
      runN (Ws c) (stabBranchStepNG c k) e q = e q) := by
  intro pf mt same
  let M := n + c.ancillas
  let N := Ns c
  let Q := Qs c
  let X := 1 + k * Q
  let Y := X + N
  let S := Y + 3 + 3 * M
  have hMo : c.output.val < M := c.output.isLt
  have hMdef : M = n + c.ancillas := rfl
  have hNdef : N = Ns c := rfl
  have hQdef : Q = Qs c := rfl
  have hXdef : X = 1 + k * Qs c := rfl
  have hYdef : Y = X + N := rfl
  have hSdef : S = Y + 3 + 3 * M := rfl
  have hQeq : 1 + (k + 1) * Qs c = X + Q := by simp only [X, Q, Nat.succ_mul]; omega
  have hYS : S + 11 = X + Q := by simp only [S, Y, Q, Qs, Rs, M, Ms, N]; omega
  have hXW : X + Q + N ≤ Ws c := by
    have h1 : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right (Qs c) (Nat.succ_le_of_lt hk)
    have h2 : X + Q = 1 + (k + 1) * Qs c := hQeq.symm
    unfold Ws As OUTs XEs; omega
  have hXAs : X + Q + N ≤ As c := by
    have h1 : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right (Qs c) (Nat.succ_le_of_lt hk)
    have h2 : X + Q = 1 + (k + 1) * Qs c := hQeq.symm
    unfold As OUTs XEs; omega
  unfold stabBranchStepNG
  simp only [runN_append]
  -- Stage 1: init pz[output] and act[0]
  have rInit1 := notG_run (W := Ws c) (t := Y + 1 + M + c.output.val) e hz (by omega) (by omega)
  generalize he1 : runN (Ws c) (notG (Y + 1 + M + c.output.val)) e = e1 at rInit1 ⊢
  have hz1 : e1 0 = false := by rw [rInit1 0, ite_neg' (by omega)]; exact hz
  have rInit2 := notG_run (W := Ws c) (t := Y + 2 + 3 * M) e1 hz1 (by omega) (by omega)
  generalize he2 : runN (Ws c) (notG (Y + 2 + 3 * M)) e1 = e2 at rInit2 ⊢
  have hinv0 : BlockInv 0 Y S 0 { active := true, p := pauliZ c.output } e e2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rInit2 0, ite_neg' (by omega)]; exact hz1
    · rw [rInit2 Y, ite_neg' (by omega), rInit1 Y, ite_neg' (by omega)]
      exact hfresh Y (by omega) (by omega)
    · intro i
      have hiLt : i.val < M := i.isLt
      rw [rInit2 _, ite_neg' (by omega), rInit1 _, ite_neg' (by omega)]
      exact hfresh (Y + 1 + i.val) (by omega) (by omega)
    · intro i
      have hiLt : i.val < M := i.isLt
      rw [rInit2 _, ite_neg' (by omega), rInit1 _]
      by_cases hi : i = c.output
      · subst hi
        rw [ite_pos' (by omega), hfresh (Y + 1 + M + c.output.val) (by omega) (by omega)]
        simp [pauliZ]
      · have hne : Y + 1 + (n + c.ancillas) + i.val ≠ Y + 1 + M + c.output.val := fun h => hi (Fin.ext (by omega))
        rw [ite_neg' hne, hfresh (Y + 1 + (n + c.ancillas) + i.val) (by omega) (by omega)]
        simp [pauliZ, hi]
    · intro i hi
      rw [rInit2 _, ite_neg' (by omega), rInit1 _, ite_neg' (by omega)]
      exact hfresh (Y + 1 + 2 * M + i) (by omega) (by omega)
    · rw [Nat.add_zero, rInit2 _, ite_pos' (by omega), rInit1 _, ite_neg' (by omega),
        hfresh (Y + 2 + 3 * M) (by omega) (by omega)]
      rfl
    · intro j hj1 hj2; omega
    · intro i hi
      rw [rInit2 _, ite_neg' (by omega), rInit1 _, ite_neg' (by omega)]
      exact hfresh (S + i) (by omega) (by omega)
    · intro q hq
      rw [rInit2 q, ite_neg' (by omega), rInit1 q, ite_neg' (by omega)]
  -- Stage 2: backBNG
  have hback := backBNG_run (W := Ws c) (M := M) (T := 0) (Y := Y) (S := S)
    (by omega) (by simp only [S]; omega) (by omega) (branchRevGates c k) 0 0
    { active := true, p := pauliZ c.output } e e2 (by change 0 + toffoliCount (branchRevGates c k) ≤ 0; rw [ht]; exact Nat.le_refl 0) hinv0
  have hev : evalBranchRev (branchRevGates c k) 0 { active := true, p := pauliZ c.output } =
      { active := true, p := pf } := by
    rw [evalBranchRev_toffoliFree (branchRevGates c k) ht]
    have hrev : branchRevGates c k = (branchFwdGates c k).reverse := (branchFwdGates_reverse_eq c k).symm
    simp only [pf, backConj, hrev]
  change BlockInv 0 Y S (0 + toffoliCount (branchRevGates c k)) _ e _ at hback
  rw [ht, Nat.zero_add, hev] at hback
  generalize he3 : runN (Ws c) (backBNG M Y S (branchRevGates c k) 0 0) e2 = e3 at hback ⊢
  rcases hback with ⟨hz3, hsg3, hpx3, hpz3, hnoxZ3, hact3, _, hscr3, hout3⟩
  -- Stage 3: dot product with input x
  have hdot := loop_inv (W := Ws c) (fun i => andG (Y + 1 + M + c.ancillas + i) (As c + i) Y)
    (fun j e' =>
      e' 0 = false ∧
      e' Y = xor pf.sign (CliffordUniform.prefixDot pf.z x j) ∧
      (∀ q, q ≠ Y → e' q = e3 q)) n e3
    ⟨hz3, by rw [CliffordUniform.prefixDot, Bool.xor_false]; exact hsg3, fun _ _ => rfl⟩
    (fun j e' hj ⟨hz', hY', hrest'⟩ => by
      have hlt : c.ancillas + j < n + c.ancillas := by omega
      have hWdef : Ws c = n + As c := rfl
      have r1 := andG_run (W := Ws c) (a := Y + 1 + M + c.ancillas + j) (b := As c + j) (t := Y) e'
        hz' (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [r1 0, ite_neg' (by omega)]; exact hz'
      · rw [r1 Y, ite_pos' rfl, hY', hrest' _ (by omega), hrest' _ (by omega),
          show Y + 1 + M + c.ancillas + j = Y + 1 + M + (⟨c.ancillas + j, hlt⟩ : Fin M).val by dsimp; omega,
          hpz3 ⟨c.ancillas + j, hlt⟩, hout3 (As c + j) (Or.inr (by omega)),
          hin ⟨j, hj⟩]
        simp only [CliffordUniform.prefixDot, hj, ↓reduceDIte]
        cases pf.sign <;> cases CliffordUniform.prefixDot pf.z x j <;>
          cases pf.z ⟨c.ancillas + j, hlt⟩ <;> cases x.get ⟨j, hj⟩ <;> rfl
      · intro q hq; rw [r1 q, ite_neg' hq]; exact hrest' q hq)
  generalize he4 : runN (Ws c) ((List.range n).flatMap fun i => andG (Y + 1 + M + c.ancillas + i) (As c + i) Y) e3 = e4 at hdot ⊢
  rcases hdot with ⟨hz4, hY4, hrest4⟩
  have hY4_bit : e4 Y = xor pf.sign (bitDot pf.z (x.padZeros c.ancillas).get) := by
    rw [← CliffordUniform.xorFin_padZeros_aux x c.ancillas pf.z] at hY4
    exact hY4
  -- Stage 4: noX check
  have rNoxInit := notG_run (W := Ws c) (t := Y + 1 + 2 * M) e4 hz4 (by omega) (by omega)
  generalize he5 : runN (Ws c) (notG (Y + 1 + 2 * M)) e4 = e5 at rNoxInit ⊢
  have hz5 : e5 0 = false := by rw [rNoxInit 0, ite_neg' (by omega)]; exact hz4
  have hnox := loop_inv (W := Ws c)
    (fun i => notG (Y + 1 + i) ++ andG (Y + 1 + 2 * M + i) (Y + 1 + i) (Y + 1 + 2 * M + i + 1) ++ notG (Y + 1 + i))
    (fun j e' =>
      e' 0 = false ∧
      e' (Y + 1 + 2 * M + j) = (List.range j).all (fun i => if h : i < M then !pf.x ⟨i, h⟩ else true) ∧
      (∀ q, (q < Y + 1 + 2 * M ∨ Y + 1 + 2 * M + j < q) → e' q = e5 q)) M e5
    ⟨hz5, by
      rw [Nat.add_zero, rNoxInit _, ite_pos' rfl, hrest4 _ (by omega)]
      have hz0 := hnoxZ3 0 (Nat.zero_le M)
      rw [Nat.add_zero] at hz0
      rw [hz0]; rfl,
     fun _ _ => rfl⟩
    (fun j e' hj ⟨hz', hacc', hrest'⟩ => by
      simp only [runN_append]
      have r1 := notG_run (W := Ws c) (t := Y + 1 + j) e' hz' (by omega) (by omega)
      generalize ea : runN (Ws c) (notG (Y + 1 + j)) e' = e_a at r1 ⊢
      have hza : e_a 0 = false := by rw [r1 0, ite_neg' (by omega)]; exact hz'
      have r2 := andG_run (W := Ws c) (a := Y + 1 + 2 * M + j) (b := Y + 1 + j) (t := Y + 1 + 2 * M + j + 1)
        e_a hza (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      generalize eb : runN (Ws c) (andG (Y + 1 + 2 * M + j) (Y + 1 + j) (Y + 1 + 2 * M + j + 1)) e_a = e_b at r2 ⊢
      have hzb : e_b 0 = false := by rw [r2 0, ite_neg' (by omega)]; exact hza
      have r3 := notG_run (W := Ws c) (t := Y + 1 + j) e_b hzb (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [r3 0, ite_neg' (by omega)]; exact hzb
      · rw [r3 _, ite_neg' (by omega), r2 _, ite_pos' (by omega),
          r1 _, ite_neg' (by omega), r1 _, ite_neg' (by omega), r1 _, ite_pos' rfl,
          hrest' (Y + 1 + 2 * M + j + 1) (Or.inr (by omega)),
          rNoxInit _ , ite_neg' (by omega), hrest4 _ (by omega),
          show Y + 1 + 2 * M + j + 1 = Y + 1 + 2 * M + (j + 1) by omega, hnoxZ3 (j + 1) (by omega),
          Bool.false_xor, hacc',
          hrest' (Y + 1 + j) (Or.inl (by omega)), rNoxInit _, ite_neg' (by omega),
          hrest4 _ (by omega),
          show Y + 1 + j = Y + 1 + (⟨j, hj⟩ : Fin M).val from rfl, hpx3 ⟨j, hj⟩]
        simp only [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hj, ↓reduceDIte]
      · intro q hq
        by_cases hqj : q = Y + 1 + j
        · subst hqj
          rw [r3 _, ite_pos' rfl, r2 _, ite_neg' (by omega), r1 _, ite_pos' rfl, Bool.not_not]
          exact hrest' _ (Or.inl (by omega))
        · rw [r3 q, ite_neg' hqj, r2 q, ite_neg' (by omega), r1 q, ite_neg' hqj]
          exact hrest' q (by omega))
  generalize he6 : runN (Ws c) ((List.range M).flatMap fun i =>
    notG (Y + 1 + i) ++ andG (Y + 1 + 2 * M + i) (Y + 1 + i) (Y + 1 + 2 * M + i + 1) ++ notG (Y + 1 + i)) e5 = e6 at hnox ⊢
  rcases hnox with ⟨hz6, hnox6, hrest6⟩
  have hnox6_eq : e6 (Y + 1 + 3 * M) = mt := by
    rw [show Y + 1 + 3 * M = Y + 1 + 2 * M + M by omega]; exact hnox6
  have hY6 : e6 Y = xor pf.sign (bitDot pf.z (x.padZeros c.ancillas).get) := by
    rw [hrest6 Y (Or.inl (by omega)), rNoxInit Y, ite_neg' (by omega), hY4_bit]
  have hact6 : e6 (Y + 2 + 3 * M) = true := by
    rw [hrest6 _ (Or.inr (by omega)), rNoxInit _, ite_neg' (by omega), hrest4 _ (by omega)]
    simpa [M] using hact3
  have hscr6 : ∀ q, S ≤ q → q < S + 11 → e6 q = false := by
    intro q hq1 hq2
    rw [hrest6 q (Or.inr (by omega)), rNoxInit q, ite_neg' (by omega), hrest4 q (by omega)]
    have hqs := hscr3 (q - S) (by omega)
    rwa [show S + (q - S) = q by omega] at hqs
  have hout6 : ∀ q, (q < Y ∨ S + 11 ≤ q) → e6 q = e q := by
    intro q hq
    rw [hrest6 q (by omega), rNoxInit q, ite_neg' (by omega), hrest4 q (by omega), hout3 q hq]
  -- Stage 5: control flags S+6 .. S+10
  have rC1 := andG_run (W := Ws c) (a := Y + 2 + 3 * M) (b := Y + 1 + 3 * M) (t := S + 6) e6 hz6
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  generalize hc1 : runN (Ws c) (andG (Y + 2 + 3 * M) (Y + 1 + 3 * M) (S + 6)) e6 = ec1 at rC1 ⊢
  have hzc1 : ec1 0 = false := by rw [rC1 0, ite_neg' (by omega)]; exact hz6
  have rC2 := copyG_run (W := Ws c) (a := Y) (t := S + 7) ec1 hzc1 (by omega) (by omega) (by omega) (by omega)
  generalize hc2 : runN (Ws c) (copyG Y (S + 7)) ec1 = ec2 at rC2 ⊢
  have hzc2 : ec2 0 = false := by rw [rC2 0, ite_neg' (by omega)]; exact hzc1
  have rC3 := notG_run (W := Ws c) (t := S + 7) ec2 hzc2 (by omega) (by omega)
  generalize hc3 : runN (Ws c) (notG (S + 7)) ec2 = ec3 at rC3 ⊢
  have hzc3 : ec3 0 = false := by rw [rC3 0, ite_neg' (by omega)]; exact hzc2
  have rC4 := andG_run (W := Ws c) (a := S + 6) (b := S + 7) (t := S + 8) ec3 hzc3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  generalize hc4 : runN (Ws c) (andG (S + 6) (S + 7) (S + 8)) ec3 = ec4 at rC4 ⊢
  have hzc4 : ec4 0 = false := by rw [rC4 0, ite_neg' (by omega)]; exact hzc3
  have rC5 := copyG_run (W := Ws c) (a := S + 6) (t := S + 9) ec4 hzc4 (by omega) (by omega) (by omega) (by omega)
  generalize hc5 : runN (Ws c) (copyG (S + 6) (S + 9)) ec4 = ec5 at rC5 ⊢
  have hzc5 : ec5 0 = false := by rw [rC5 0, ite_neg' (by omega)]; exact hzc4
  have rC6 := copyG_run (W := Ws c) (a := S + 8) (t := S + 9) ec5 hzc5 (by omega) (by omega) (by omega) (by omega)
  generalize hc6 : runN (Ws c) (copyG (S + 8) (S + 9)) ec5 = ec6 at rC6 ⊢
  have hzc6 : ec6 0 = false := by rw [rC6 0, ite_neg' (by omega)]; exact hzc5
  have rC7 := copyG_run (W := Ws c) (a := S + 6) (t := S + 10) ec6 hzc6 (by omega) (by omega) (by omega) (by omega)
  generalize hc7 : runN (Ws c) (copyG (S + 6) (S + 10)) ec6 = ec7 at rC7 ⊢
  have hzc7 : ec7 0 = false := by rw [rC7 0, ite_neg' (by omega)]; exact hzc6
  have rC8 := notG_run (W := Ws c) (t := S + 10) ec7 hzc7 (by omega) (by omega)
  generalize hc8 : runN (Ws c) (notG (S + 10)) ec7 = ec8 at rC8 ⊢
  have hzc8 : ec8 0 = false := by rw [rC8 0, ite_neg' (by omega)]; exact hzc7
  have hS6 : ec1 (S + 6) = mt := by
    rw [rC1 _, ite_pos' rfl, hscr6 _ (by omega) (by omega), hact6, hnox6_eq]; simp
  have hS7 : ec3 (S + 7) = same := by
    rw [rC3 _, ite_pos' rfl, rC2 _, ite_pos' rfl, rC1 _, ite_neg' (by omega),
      rC1 _, ite_neg' (by omega), hscr6 _ (by omega) (by omega), hY6]; simp [same]
  have hS8 : ec8 (S + 8) = (mt && same) := by
    rw [rC8 _, ite_neg' (by omega), rC7 _, ite_neg' (by omega), rC6 _, ite_neg' (by omega),
      rC5 _, ite_neg' (by omega), rC4 _, ite_pos' rfl,
      rC3 _, ite_neg' (by omega), rC2 _, ite_neg' (by omega), rC1 _, ite_neg' (by omega),
      hscr6 _ (by omega) (by omega), rC3 _, ite_neg' (by omega), rC2 _, ite_neg' (by omega),
      hS6, hS7]; simp
  have hS9 : ec8 (S + 9) = (mt && !same) := by
    rw [rC8 _, ite_neg' (by omega), rC7 _, ite_neg' (by omega), rC6 _, ite_pos' rfl,
      rC5 _, ite_pos' rfl, rC4 _, ite_neg' (by omega), rC3 _, ite_neg' (by omega),
      rC2 _, ite_neg' (by omega), rC1 _, ite_neg' (by omega), hscr6 _ (by omega) (by omega),
      rC4 _, ite_neg' (by omega), rC3 _, ite_neg' (by omega), rC2 _, ite_neg' (by omega), hS6,
      rC5 _, ite_neg' (by omega), rC4 _, ite_pos' rfl,
      rC3 _, ite_neg' (by omega), rC2 _, ite_neg' (by omega), rC1 _, ite_neg' (by omega),
      hscr6 _ (by omega) (by omega), rC3 _, ite_neg' (by omega), rC2 _, ite_neg' (by omega),
      hS6, hS7]
    cases mt <;> cases same <;> rfl
  have hS10 : ec8 (S + 10) = !mt := by
    rw [rC8 _, ite_pos' rfl, rC7 _, ite_pos' rfl,
      rC6 _, ite_neg' (by omega), rC5 _, ite_neg' (by omega), rC4 _, ite_neg' (by omega),
      rC3 _, ite_neg' (by omega), rC2 _, ite_neg' (by omega), rC1 _, ite_neg' (by omega),
      hscr6 _ (by omega) (by omega),
      rC6 _, ite_neg' (by omega), rC5 _, ite_neg' (by omega), rC4 _, ite_neg' (by omega),
      rC3 _, ite_neg' (by omega), rC2 _, ite_neg' (by omega), hS6]; simp
  have houtC : ∀ q, (q < Y ∨ S + 11 ≤ q) → ec8 q = e q := by
    intro q hq
    rw [rC8 q, ite_neg' (by omega), rC7 q, ite_neg' (by omega), rC6 q, ite_neg' (by omega),
      rC5 q, ite_neg' (by omega), rC4 q, ite_neg' (by omega), rC3 q, ite_neg' (by omega),
      rC2 q, ite_neg' (by omega), rC1 q, ite_neg' (by omega)]
    exact hout6 q hq
  -- Stage 6: shift one-hot register via cellGates
  have hcells := loop_inv (W := Ws c) (cellGates N X Q (S + 7))
    (fun j e' =>
      (∀ i, i < j → e' (X + Q + i) = decide (i = shiftPos mt same v)) ∧
      (∀ q, (q < X + Q ∨ X + Q + j ≤ q) → e' q = ec8 q)) N ec8
    ⟨fun _ hi => by omega, fun _ _ => rfl⟩
    (fun j e' hj ⟨I1, I2⟩ => by
      unfold cellGates
      simp only [runN_append]
      have hz' : e' 0 = false := by rw [I2 0 (Or.inl (by omega))]; exact hzc8
      have c1 := andCond_run (W := Ws c) (0 < j) (a := S + 7 + 1) (b := X + j - 1) (t := X + Q + j) e' hz'
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      generalize h1 : runN (Ws c) (if 0 < j then andG (S + 7 + 1) (X + j - 1) (X + Q + j) else []) e' = ea at c1 ⊢
      have hza : ea 0 = false := by rw [c1 0, ite_neg' (by omega)]; exact hz'
      have c2 := andCond_run (W := Ws c) (j + 1 < N) (a := S + 7 + 2) (b := X + j + 1) (t := X + Q + j) ea hza
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      generalize h2 : runN (Ws c) (if j + 1 < N then andG (S + 7 + 2) (X + j + 1) (X + Q + j) else []) ea = eb at c2 ⊢
      have hzb : eb 0 = false := by rw [c2 0, ite_neg' (by omega)]; exact hza
      have c3 := andG_run (W := Ws c) (a := S + 7 + 3) (b := X + j) (t := X + Q + j) eb hzb
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨fun i hi => ?_, fun q hq => ?_⟩
      · rw [c3 _]
        by_cases hij : i = j
        · subst hij
          rw [ite_pos' rfl, c2 (X + Q + i), ite_pos' rfl, c1 (X + Q + i), ite_pos' rfl,
              c2 (S + 7 + 3), ite_neg' (by omega), c2 (X + i), ite_neg' (by omega),
              c1 (S + 7 + 2), ite_neg' (by omega), c1 (X + i + 1), ite_neg' (by omega),
              c1 (S + 7 + 3), ite_neg' (by omega), c1 (X + i), ite_neg' (by omega)]
          rw [I2 (X + Q + i) (by omega), houtC (X + Q + i) (by omega), hfresh (X + Q + i) (by omega) (by omega)]
          rw [I2 (S + 7 + 1) (by omega), show S + 7 + 1 = S + 8 by omega, hS8,
              I2 (S + 7 + 2) (by omega), show S + 7 + 2 = S + 9 by omega, hS9,
              I2 (S + 7 + 3) (by omega), show S + 7 + 3 = S + 10 by omega, hS10]
          rw [I2 (X + i) (by omega), houtC (X + i) (by omega), hreg i hj]
          have hxm1 : (decide (0 < i) && (mt && same) && e' (X + i - 1)) =
              (decide (0 < i) && (mt && same) && decide (i - 1 = v)) := by
            by_cases h0i : 0 < i
            · rw [I2 (X + i - 1) (by omega), houtC (X + i - 1) (by omega),
                  show X + i - 1 = X + (i - 1) by omega, hreg (i - 1) (by omega)]
            · simp [h0i]
          have hxp1 : (decide (i + 1 < N) && (mt && !same) && e' (X + i + 1)) =
              (decide (i + 1 < N) && (mt && !same) && decide (i + 1 = v)) := by
            by_cases hni : i + 1 < N
            · rw [I2 (X + i + 1) (by omega), houtC (X + i + 1) (by omega),
                  show X + i + 1 = X + (i + 1) by omega, hreg (i + 1) hni]
            · simp [hni]
          rw [hxm1, hxp1]
          exact cell_value mt same v N i hv hv' (fun h1 h2 => hpos h1 (by
            simp only [same] at h2
            cases hxor : xor pf.sign (bitDot pf.z (x.padZeros c.ancillas).get) <;> simp [hxor] at h2 ⊢))
        · rw [ite_neg' (by omega), c2 _, ite_neg' (by omega), c1 _, ite_neg' (by omega)]
          exact I1 i (by omega)
      · rw [c3 q, ite_neg' (by omega), c2 q, ite_neg' (by omega), c1 q, ite_neg' (by omega)]
        exact I2 q (by omega))
  obtain ⟨hC1, hC2⟩ := hcells
  refine ⟨fun i hi => ?_, fun q hq => ?_⟩
  · rw [hQeq]; exact hC1 i hi
  · have hq' : q < X + Q ∨ X + Q + N ≤ q := by omega
    rw [hC2 q hq', houtC q (by omega)]

/-- Partial sum of Gottesman–Knill Pauli expectations over the first `j` branches. -/
def stabPartialSum {n : Nat} (c : QuantumCircuit n) (x : Bits n) (j : Nat) : Int :=
  ((List.range j).map (fun k =>
    evalPauliBasis (backConj (branchFwdGates c k) (pauliZ c.output)) (x.padZeros c.ancillas))).sum

theorem stabPartialSum_bound {n : Nat} (c : QuantumCircuit n) (x : Bits n) (j : Nat) :
    -(j : Int) ≤ stabPartialSum c x j ∧ stabPartialSum c x j ≤ (j : Int) := by
  induction j with
  | zero => simp [stabPartialSum]
  | succ k ih =>
    simp only [stabPartialSum, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton] at ih ⊢
    have h1 : -1 ≤ evalPauliBasis (backConj (branchFwdGates c k) (pauliZ c.output)) (x.padZeros c.ancillas) ∧
        evalPauliBasis (backConj (branchFwdGates c k) (pauliZ c.output)) (x.padZeros c.ancillas) ≤ 1 := by
      unfold evalPauliBasis
      split
      · omega
      · cases xor _ _ <;> simp [sgn]
    omega

/-- **EXACT EVALUATION OF `compileStabSplit c` ON INPUT `x`.** -/
theorem compileStabSplit_eval {n : Nat} (c : QuantumCircuit n)
    (hcliff : ∀ br ∈ condBranches c (safeSplitWires c), toffoliCount br.gates = 0) (x : Bits n) :
    evalClassical (compileStabSplit c) x =
      decide (0 < stabSplitSimExp (condBranches c (safeSplitWires c)) x) := by
  have hbridge : evalClassical (compileStabSplit c) x =
      runN (Ws c) (compileStabSplitNG c) (envOf (x.padZeros (As c))) (OUTs c) := by
    unfold evalClassical compileStabSplit
    have hOW : OUTs c < Ws c := by unfold Ws As; omega
    have h := congrFun (envOf_bridge (W := Ws c) (compileStabSplitNG c) (x.padZeros (As c))) (OUTs c)
    change (if h : OUTs c < Ws c then _ else false) = _ at h
    rw [dite_pos' hOW] at h
    exact h
  rw [hbridge]
  unfold compileStabSplitNG
  simp only [runN_append]
  let e0 := envOf (x.padZeros (As c))
  have he0_anc : ∀ i, i < As c → e0 i = false := by
    intro i hi
    have hlt : i < n + As c := by omega
    simp only [e0, envOf, hlt, ↓reduceDIte]
    rw [Bits.get_padZeros]; simp [hi]
  have he0_in : ∀ i : Fin n, e0 (As c + i.val) = x.get i := by
    intro i
    have hlt : As c + i.val < n + As c := by omega
    simp only [e0, envOf, hlt, ↓reduceDIte]
    rw [Bits.get_padZeros]
    have hnot : ¬ (As c + i.val < As c) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  have hVpos : 1 ≤ Vs c := Nat.pow_pos (by decide)
  have hinit := notG_run (W := Ws c) (t := 1 + Vs c) e0 (he0_anc 0 (by unfold As OUTs XEs Ns; omega))
    (by unfold Ws As OUTs XEs Ns; omega) (by omega)
  generalize he1 : runN (Ws c) (notG (1 + Vs c)) e0 = e1 at hinit ⊢
  let pos (j : Nat) : Nat := (Vs c + stabPartialSum c x j).toNat
  have hpos_eq : ∀ j, j ≤ Vs c → ((pos j : Nat) : Int) = (Vs c : Int) + stabPartialSum c x j := by
    intro j hj; have hb := stabPartialSum_bound c x j; dsimp only [pos]; omega
  have hloop := loop_inv (W := Ws c) (stabBranchStepNG c)
    (fun j e' =>
      e' 0 = false ∧
      (∀ i : Fin n, e' (As c + i.val) = x.get i) ∧
      (∀ i, i < Ns c → e' (1 + j * Qs c + i) = decide (i = pos j)) ∧
      (∀ i, 1 + j * Qs c + Ns c ≤ i → i < As c → e' i = false)) (Vs c) e1
    ⟨by rw [hinit 0, ite_neg' (by omega)]; exact he0_anc 0 (by unfold As OUTs XEs Ns; omega),
     fun i => by rw [hinit _, ite_neg' (by unfold As OUTs XEs Ns; omega)]; exact he0_in i,
     fun i hi => by
       rw [Nat.zero_mul, Nat.add_zero, hinit (1 + i)]
       have hp0 : pos 0 = Vs c := by simp [pos, stabPartialSum]
       rw [hp0]
       have h1A : 1 + i < As c := by
         have : 1 ≤ Vs c * Qs c := Nat.mul_pos hVpos (by unfold Qs Ns; omega)
         unfold Ns at hi; unfold As OUTs XEs Ns; omega
       by_cases h : i = Vs c
       · subst h; rw [ite_pos' rfl, he0_anc _ h1A]; simp
       · rw [ite_neg' (by omega), he0_anc _ h1A]; simp [h],
     fun i hi1 hi2 => by
       rw [hinit i, ite_neg' (by unfold Ns at hi1; omega)]
       exact he0_anc i hi2⟩
    (fun k e' hk ⟨hz', hin', hreg', hfr'⟩ => by
      have hbf_mem : branchFwdGates c k ∈ condGatesBranches c.gates (safeSplitWires c) :=
        branchFwdGates_mem_condGatesBranches c k (show k < 2 ^ (safeSplitWires c).length from hk)
      have hpk_le : k ≤ Vs c := by omega
      have hbf_tf : toffoliCount (branchFwdGates c k) = 0 := by
        have hmem : (⟨c.ancillas, branchFwdGates c k, c.output⟩ : QuantumCircuit n) ∈
            condBranches c (safeSplitWires c) := by
          unfold condBranches; exact List.mem_map.mpr ⟨branchFwdGates c k, hbf_mem, rfl⟩
        exact hcliff _ hmem
      have hrev_tf : toffoliCount (branchRevGates c k) = 0 := by
        rw [← branchFwdGates_reverse_eq, toffoliCount_reverse']; exact hbf_tf
      have hpk : ((pos k : Nat) : Int) = (Vs c : Int) + stabPartialSum c x k := hpos_eq k (by omega)
      have hpk1 : ((pos (k + 1) : Nat) : Int) = (Vs c : Int) + stabPartialSum c x (k + 1) := hpos_eq (k + 1) (by omega)
      have hstep_sum : stabPartialSum c x (k + 1) = stabPartialSum c x k +
          evalPauliBasis (backConj (branchFwdGates c k) (pauliZ c.output)) (x.padZeros c.ancillas) := by
        simp [stabPartialSum, List.range_succ]
      have hshift_eq : shiftPos
          (noX (backConj (branchFwdGates c k) (pauliZ c.output)))
          (!(xor (backConj (branchFwdGates c k) (pauliZ c.output)).sign
            (bitDot (backConj (branchFwdGates c k) (pauliZ c.output)).z
              (x.padZeros c.ancillas).get))) (pos k) = pos (k + 1) := by
        have h1 := shiftPos_evalBState
          { active := true, p := backConj (branchFwdGates c k) (pauliZ c.output) }
          (x.padZeros c.ancillas) (pos k) (fun _ _ _ => by
            have hb := stabPartialSum_bound c x k; omega)
        simp only [Bool.true_and] at h1
        have h2 : evalBState { active := true, p := backConj (branchFwdGates c k) (pauliZ c.output) }
            (x.padZeros c.ancillas) =
            evalPauliBasis (backConj (branchFwdGates c k) (pauliZ c.output)) (x.padZeros c.ancillas) := by
          simp [evalBState]
        rw [h2] at h1
        omega
      have hv_lt : pos k < Ns c := by have hb := stabPartialSum_bound c x k; unfold Ns; omega
      have hv'_lt : pos (k + 1) < Ns c := by have hb := stabPartialSum_bound c x (k + 1); unfold Ns; omega
      have hspec := stabBranchStepNG_spec c x k (pos k) hk hv_lt hrev_tf
        (by rw [hshift_eq]; exact hv'_lt)
        (fun _ _ => by have hb := stabPartialSum_bound c x k; omega)
        e' hz' hin' hreg' (fun i hi1 hi2 => hfr' i hi1 (by
          have : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right (Qs c) (Nat.succ_le_of_lt hk)
          unfold As OUTs XEs; omega))
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hspec.2 0 (Or.inl (by unfold Ns; omega))]; exact hz'
      · intro i
        rw [hspec.2 (As c + i.val) (Or.inr (by
          have : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right (Qs c) (Nat.succ_le_of_lt hk)
          unfold As OUTs XEs; omega))]
        exact hin' i
      · intro i hi; rw [hspec.1 i hi, hshift_eq]
      · intro i hi1 hi2
        rw [hspec.2 i (Or.inr hi1)]
        exact hfr' i (by have : k * Qs c ≤ (k + 1) * Qs c := Nat.mul_le_mul_right (Qs c) (by omega); omega) hi2)
  generalize he2 : runN (Ws c) ((List.range (Vs c)).flatMap (stabBranchStepNG c)) e1 = e2 at hloop ⊢
  rcases hloop with ⟨hz2, _, hreg2, hfr2⟩
  have hvf : pos (Vs c) < Ns c := by
    have hb := stabPartialSum_bound c x (Vs c)
    have hp := hpos_eq (Vs c) (Nat.le_refl _)
    unfold Ns; omega
  have hout := outGates_spec (W := Ws c) (XEs c) (Ns c) (OUTs c) (pos (Vs c))
    (goodPosS (Vs c)) e2 hz2
    (by unfold OUTs; omega) (by unfold Ws As; omega)
    hvf (fun i hi => hreg2 i hi)
    (hfr2 (OUTs c) (by unfold OUTs XEs; omega) (by unfold As; omega))
  rw [hout]
  have hsum_neg : stabSplitSimExp (condBranches c (safeSplitWires c)) x = -stabPartialSum c x (Vs c) := by
    unfold stabSplitSimExp condBranches
    rw [List.map_map]
    have hnoT : ∀ w ∈ safeSplitWires c, ∀ g ∈ c.gates, gateTargetsZ w g = false := by
      intro w hw
      have hs := safeSplitWires_safe c w hw
      simp only [isSafeSplitWire, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hs
      exact hs.2
    have hceq := condGatesBranches_sum_eq_range
      (fun gs => -evalPauliBasis (backConj gs (pauliZ c.output)) (x.padZeros c.ancillas))
      (safeSplitWires c) (safeSplitWires_nodup c) c.gates hnoT
    change ((condGatesBranches c.gates (safeSplitWires c)).map
      (fun gs => -evalPauliBasis (backConj gs (pauliZ c.output)) (x.padZeros c.ancillas))).sum = _
    rw [hceq]
    unfold stabPartialSum Vs Ss branchFwdGates
    have hnegSum : ∀ l : List Int, (l.map (-·)).sum = -l.sum := by
      intro l; induction l with
      | nil => simp
      | cons a r ih => simp [ih]; omega
    rw [← hnegSum, List.map_map]
    rfl
  have hpV : ((pos (Vs c) : Nat) : Int) = (Vs c : Int) + stabPartialSum c x (Vs c) := hpos_eq (Vs c) (Nat.le_refl _)
  unfold goodPosS
  rw [hsum_neg]
  by_cases h : pos (Vs c) < Vs c
  · have h2 : 0 < -stabPartialSum c x (Vs c) := by omega
    rw [decide_eq_true h, decide_eq_true h2]
  · have h2 : ¬ (0 < -stabPartialSum c x (Vs c)) := by omega
    rw [decide_eq_false h, decide_eq_false h2]

/-- **EXACT BQP CORRECTNESS OF `compileStabSplit c`.** -/
theorem compileStabSplit_correct {n : Nat} (c : QuantumCircuit n)
    (hcliff : ∀ br ∈ condBranches c (safeSplitWires c), toffoliCount br.gates = 0) (x : Bits n) :
    (accepts (runQuantum c x) c.output → evalClassical (compileStabSplit c) x = true) ∧
    (rejects (runQuantum c x) c.output → evalClassical (compileStabSplit c) x = false) := by
  have hev := compileStabSplit_eval c hcliff x
  have hdec := stabSplitSimExp_accept_reject c (safeSplitWires c) (safeSplitWires_nodup c)
    (safeSplitWires_safe c) hcliff x
  rw [hev]
  exact ⟨fun h => decide_eq_true (hdec.1 h), fun h => decide_eq_false (by have := hdec.2 h; omega)⟩

theorem branchRevGates_length_le {n : Nat} (c : QuantumCircuit n) (k : Nat) :
    (branchRevGates c k).length ≤ c.gates.length := by
  have haux : ∀ (inW val afterH : Fin (n + c.ancillas) → Bool) (gs : List (QGate (n + c.ancillas))),
      (condRevGates inW val afterH gs).length ≤ gs.length := by
    intro inW val afterH gs
    induction gs generalizing afterH with
    | nil => simp [condRevGates]
    | cons g rest ih =>
      cases g with
      | h t =>
        simp only [condRevGates, List.length_cons]
        split
        · simp only [List.length_append]
          have := ih (fun u => if u = t then false else afterH u)
          cases val t <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_singleton] <;> omega
        · simp only [List.length_cons]; have := ih afterH; omega
      | x t => simp only [condRevGates, List.length_cons]; have := ih afterH; omega
      | cnot a t h =>
        simp only [condRevGates, List.length_cons]
        split
        · simp only [List.length_append]; have := ih afterH
          cases afterH a && val a <;> simp <;> omega
        · simp only [List.length_cons]; have := ih afterH; omega
      | toffoli a b t ha hb =>
        simp only [condRevGates, List.length_cons]
        have := ih afterH
        cases inW a <;> cases inW b <;> simp only [Bool.false_eq_true, ↓reduceIte,
          List.length_cons, List.length_append]
        · omega
        · cases afterH b && val b <;> simp <;> omega
        · cases afterH a && val a <;> simp <;> omega
        · cases (afterH a && val a && afterH b && val b) <;> simp <;> omega
  have h := haux (inListB (safeSplitWires c)) (assignOfK (safeSplitWires c) k) (fun _ => true) c.gates.reverse
  simpa [branchRevGates, List.length_reverse] using h

theorem stabBranchStepNG_length_le {n : Nat} (c : QuantumCircuit n) (k : Nat) :
    (stabBranchStepNG c k).length ≤
      244 * c.gates.length + 14 * Ms c + 24 * Ns c + 60 := by
  unfold stabBranchStepNG
  simp only [List.length_append]
  have h1 : (notG (1 + k * Qs c + Ns c + 1 + Ms c + c.output.val)).length = 1 := rfl
  have h2 : (notG (1 + k * Qs c + Ns c + 2 + 3 * Ms c)).length = 1 := rfl
  have h3 : (backBNG (n + c.ancillas) (1 + k * Qs c + Ns c) (1 + k * Qs c + Ns c + 3 + 3 * Ms c)
      (branchRevGates c k) 0 0).length ≤ 60 * (branchRevGates c k).length :=
    backBNG_length_le (n + c.ancillas) (1 + k * Qs c + Ns c) (1 + k * Qs c + Ns c + 3 + 3 * Ms c) (branchRevGates c k) 0 0
  have h3' : 60 * (branchRevGates c k).length ≤ 244 * c.gates.length := by
    have := branchRevGates_length_le c k; omega
  have h4 : ((List.range n).flatMap fun i =>
      andG (1 + k * Qs c + Ns c + 1 + Ms c + c.ancillas + i) (As c + i) (1 + k * Qs c + Ns c)).length ≤ 6 * n := by
    have hfl := flatMap_length_le (List.range n)
      (fun i => andG (1 + k * Qs c + Ns c + 1 + Ms c + c.ancillas + i) (As c + i) (1 + k * Qs c + Ns c)) 6
      (fun _ _ => by simp [andG])
    simpa [List.length_range] using hfl
  have h5 : (notG (1 + k * Qs c + Ns c + 1 + 2 * Ms c)).length = 1 := rfl
  have h6 : ((List.range (Ms c)).flatMap fun i =>
      notG (1 + k * Qs c + Ns c + 1 + i) ++
      andG (1 + k * Qs c + Ns c + 1 + 2 * Ms c + i) (1 + k * Qs c + Ns c + 1 + i)
        (1 + k * Qs c + Ns c + 1 + 2 * Ms c + i + 1) ++
      notG (1 + k * Qs c + Ns c + 1 + i)).length ≤ 8 * Ms c := by
    have hfl := flatMap_length_le (List.range (Ms c)) (fun i => notG (1 + k * Qs c + Ns c + 1 + i) ++ andG (1 + k * Qs c + Ns c + 1 + 2 * Ms c + i) (1 + k * Qs c + Ns c + 1 + i) (1 + k * Qs c + Ns c + 1 + 2 * Ms c + i + 1) ++ notG (1 + k * Qs c + Ns c + 1 + i)) 8 (fun _ _ => by simp only [List.length_append, notG, andG, List.length_cons, List.length_nil]; omega)
    simpa [List.length_range] using hfl
  have h7 : ((List.range (Ns c)).flatMap
      (cellGates (Ns c) (1 + k * Qs c) (Qs c) (1 + k * Qs c + Ns c + 3 + 3 * Ms c + 7))).length ≤ 24 * Ns c := by
    have hfl := flatMap_length_le (List.range (Ns c)) (cellGates (Ns c) (1 + k * Qs c) (Qs c) (1 + k * Qs c + Ns c + 3 + 3 * Ms c + 7)) 24 (fun i _ => by
      unfold cellGates; split <;> split <;> simp only [List.length_append, andG, List.length_cons, List.length_nil] <;> omega)
    simpa [List.length_range] using hfl
  have hMs : n ≤ Ms c := by unfold Ms; omega
  have hMeq : n + c.ancillas = Ms c := rfl
  simp only [hMeq, copyG, notG, andG, List.length_cons, List.length_nil] at *
  omega

theorem polyBounded_Vs {f : QuantumFamily} (hLog : LogStabSplit f) :
    PolyBounded (fun n => Vs (f n)) := by
  obtain ⟨c0, d0, hS⟩ := hLog.1
  have hpow := PolyBounded.scale (2 ^ d0)
    (SparseHadamardAttack.constPow_log2_poly (2 ^ c0) (f := fun n => n) ⟨1, 1, fun n => by simp⟩)
  refine PolyBounded.mono (fun n => ?_) hpow
  unfold Vs Ss
  calc 2 ^ (safeSplitWires (f n)).length
      ≤ 2 ^ (c0 * Nat.log2 n + d0) := Nat.pow_le_pow_right (by decide) (hS n)
    _ = 2 ^ (c0 * Nat.log2 n) * 2 ^ d0 := Nat.pow_add 2 _ _
    _ = 2 ^ d0 * (2 ^ c0) ^ Nat.log2 n := by rw [Nat.mul_comm, Nat.pow_mul]
    _ ≤ 2 ^ d0 * (2 ^ c0) ^ (Nat.log2 n + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (Nat.le_succ _))

/-- **POLYNOMIAL SIZE OF `compileStabSplit` FOR EVERY `LogStabSplit` POLY-SIZE FAMILY.** -/
theorem compileStabSplit_size_poly (f : QuantumFamily)
    (hanc : PolyBounded (fun n => (f n).ancillas))
    (hsz : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogStabSplit f) :
    PolyBounded (fun n => (compileStabSplit (f n)).ancillas) ∧
    PolyBounded (fun n => (compileStabSplit (f n)).gates.length) := by
  have hV : PolyBounded (fun n => Vs (f n)) := polyBounded_Vs hLog
  have hM : PolyBounded (fun n => Ms (f n)) := by
    show PolyBounded (fun n => n + (f n).ancillas)
    exact PolyBounded.add ⟨1, 1, fun n => by simp⟩ hanc
  have hN : PolyBounded (fun n => Ns (f n)) := by
    show PolyBounded (fun n => 2 * Vs (f n) + 1)
    exact PolyBounded.add (PolyBounded.scale 2 hV) (PolyBounded.const 1)
  have hR : PolyBounded (fun n => Rs (f n)) := by
    show PolyBounded (fun n => 3 * Ms (f n) + 14)
    exact PolyBounded.add (PolyBounded.scale 3 hM) (PolyBounded.const 14)
  have hQ : PolyBounded (fun n => Qs (f n)) := PolyBounded.add hN hR
  have hXE : PolyBounded (fun n => XEs (f n)) :=
    PolyBounded.add (PolyBounded.const 1) (PolyBounded.mul hV hQ)
  have hA : PolyBounded (fun n => As (f n)) :=
    PolyBounded.add (PolyBounded.add hXE hN) (PolyBounded.const 1)
  refine ⟨hA, ?_⟩
  have hG : PolyBounded (fun n => 1 + Vs (f n) * (244 * (f n).gates.length + 14 * Ms (f n) + 24 * Ns (f n) + 60) + 4 * Ns (f n)) :=
    PolyBounded.add
      (PolyBounded.add (PolyBounded.const 1)
        (PolyBounded.mul hV
          (PolyBounded.add
            (PolyBounded.add
              (PolyBounded.add (PolyBounded.scale 244 hsz) (PolyBounded.scale 14 hM))
              (PolyBounded.scale 24 hN))
            (PolyBounded.const 60))))
      (PolyBounded.scale 4 hN)
  apply PolyBounded.mono _ hG
  intro n
  have hfm : ((compileStabSplit (f n)).gates).length ≤ (compileStabSplitNG (f n)).length :=
    List.length_filterMap_le _ _
  apply Nat.le_trans hfm
  unfold compileStabSplitNG
  simp only [List.length_append]
  have h1 : (notG (1 + Vs (f n))).length = 1 := rfl
  have h2 : ((List.range (Vs (f n))).flatMap (stabBranchStepNG (f n))).length ≤
      (244 * (f n).gates.length + 14 * Ms (f n) + 24 * Ns (f n) + 60) * Vs (f n) := by
    have hfl := flatMap_length_le (List.range (Vs (f n))) (stabBranchStepNG (f n)) _
      (fun k _ => stabBranchStepNG_length_le (f n) k)
    simpa [List.length_range] using hfl
  have h3 : (outGates (XEs (f n)) (Ns (f n)) (OUTs (f n)) (goodPosS (Vs (f n)))).length ≤ 4 * Ns (f n) := by
    unfold outGates
    have hfl := flatMap_length_le (List.range (Ns (f n))) (fun i => if goodPosS (Vs (f n)) i then copyG (XEs (f n) + i) (OUTs (f n)) else []) 4 (fun i _ => by
      cases goodPosS (Vs (f n)) i <;> simp only [copyG, List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte] <;> omega)
    simpa [List.length_range] using hfl
  rw [Nat.mul_comm] at h2
  omega


/-! ## 3. Strict-Separation Witness `stabRankWitnessFamily`

On `n` input bits with `3` ancillas (`a0 = 0, a1 = 1, a2 = 2`, `output = a2`), the circuit:
  `[.h a0, .h a1] ++ repeatBellBlock a0 a1 a2 (4 * (n + 1)) ++ [.x a2]`
where `repeatBellBlock` repeats `[.toffoli a0 a1 a2, .h a2]` `4 * (n + 1)` times:
- Prepares `|+⟩ ⊗ |+⟩ ⊗ |0⟩` on `(a0, a1, a2)`.
- Every single-qubit propagator (`propBasis`, `propPlus`, `propZX`), every commutation/Hadamard/cone
  pass (`reduceH`, `reduceHT`, `cancelCommuting`, `cancelCommutingAll`, `pruneBackwardCone`),
  AND the entangled stabilizer-tableau eliminator (`tableauElim`) leave EVERY gate untouched:
  at the first Toffoli, `a0` and `a1` are in `|+⟩ ⊗ |+⟩`, so `±Z_{a0}`, `±Z_{a1}`, `±Z_{a0} Z_{a1}`,
  and `+X_{a2}` are all `.unknown`!
- Thus ALL EIGHT prior normalizers (`normalizeConeH`, `normalizeConeHT`, `normalizeConeBasisHT`,
  `normalizeConeCommute`, `normalizeConeCascade`, `normalizeConePlus`, `normalizeConeZX`, AND
  `normalizeConeTableau`) are the EXACT IDENTITY on `stabRankWitnessFamily n`, leaving
  `4 * n + 4` Toffolis and `4 * n + 6` Hadamards untouched!
- Yet under adaptive stabilizer-rank decomposition (`stabRankDecomp`), it collapses to **stabilizer
  rank 2** (2 Clifford branches, 0 Toffolis), and under safe split-wire conditioning
  (`safeSplitWires = [a0, a1]`), it satisfies `LogStabSplit` unconditionally! -/

private theorem fin3_ne_sr {m i j : Nat} (hi : i < m) (hj : j < m) (h : i ≠ j) :
    (⟨i, hi⟩ : Fin m) ≠ ⟨j, hj⟩ :=
  fun heq => h (Fin.mk.inj heq)

/-- Explicit P-uniform poly-size stabilizer-rank strict-separation witness family. -/
def stabRankWitnessFamily : QuantumFamily := fun n =>
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  let h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  { ancillas := 3
    gates := [.h a0, .h a1] ++
      repeatBellBlock a0 a1 a2 h02 h12 (4 * (n + 1)) ++
      [.x a2]
    output := a2 }

/-- Language decided by `stabRankWitnessFamily` (all-accept). -/
def stabRankWitnessLang : Language := fun _ => True

private theorem repeatBellBlock_counts_sr {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k,
      hCount (repeatBellBlock a0 a1 a2 h02 h12 k) = k ∧
      toffoliCount (repeatBellBlock a0 a1 a2 h02 h12 k) = k ∧
      (repeatBellBlock a0 a1 a2 h02 h12 k).length = 2 * k := by
  intro k; induction k with
  | zero => simp [repeatBellBlock, hCount, toffoliCount]
  | succ k ih =>
    simp only [repeatBellBlock, hCount, toffoliCount, List.length_cons]
    omega

private theorem hCount_append_sr {m : Nat} (l1 l2 : List (QGate m)) :
    hCount (l1 ++ l2) = hCount l1 + hCount l2 := by
  induction l1 with
  | nil => simp [hCount]
  | cons g rest ih => cases g <;> simp [hCount, ih] <;> omega

private theorem toffoliCount_append_sr {m : Nat} (l1 l2 : List (QGate m)) :
    toffoliCount (l1 ++ l2) = toffoliCount l1 + toffoliCount l2 := by
  induction l1 with
  | nil => simp [toffoliCount]
  | cons g rest ih => cases g <;> simp [toffoliCount, ih] <;> omega

theorem stabRankWitnessFamily_counts (n : Nat) :
    hCount (stabRankWitnessFamily n).gates = 4 * n + 6 ∧
    toffoliCount (stabRankWitnessFamily n).gates = 4 * n + 4 ∧
    postHToffoliCount (stabRankWitnessFamily n) = 4 * n + 4 := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have hrc := repeatBellBlock_counts_sr a0 a1 a2 h02 h12 (4 * (n + 1))
  have hH : hCount (stabRankWitnessFamily n).gates = 4 * n + 6 := by
    unfold stabRankWitnessFamily; dsimp only
    rw [hCount_append_sr, hCount_append_sr, hrc.1]; simp [hCount]; omega
  have hT : toffoliCount (stabRankWitnessFamily n).gates = 4 * n + 4 := by
    unfold stabRankWitnessFamily; dsimp only
    rw [toffoliCount_append_sr, toffoliCount_append_sr, hrc.2.1]; simp [toffoliCount]; omega
  have hSplit : postHToffoliCount (stabRankWitnessFamily n) = 4 * n + 4 := by
    unfold postHToffoliCount
    have hsp : (splitAtFirstH (stabRankWitnessFamily n).gates).2 = (stabRankWitnessFamily n).gates := by
      simp [stabRankWitnessFamily, splitAtFirstH]
    rw [hsp, hT]
  exact ⟨hH, hT, hSplit⟩

theorem stabRankWitnessFamily_anc_poly :
    PolyBounded (fun n => (stabRankWitnessFamily n).ancillas) :=
  PolyBounded.const 3

theorem stabRankWitnessFamily_gates_poly :
    PolyBounded (fun n => (stabRankWitnessFamily n).gates.length) := by
  refine ⟨16, 1, fun n => ?_⟩
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have hlen : (stabRankWitnessFamily n).gates.length = 8 * n + 11 := by
    unfold stabRankWitnessFamily; dsimp only
    rw [List.length_append, List.length_append, (repeatBellBlock_counts_sr a0 a1 a2 h02 h12 (4 * (n + 1))).2.2]
    simp; omega
  simp only [hlen, Nat.pow_one]; omega

/-! ### Exact Semantics: `stabRankWitnessFamily` Decides `fun _ => True` with Probability 1 -/

private theorem evalQGates_append_sr {m : Nat} (g1 g2 : List (QGate m)) (st : QState m) :
    evalQGates (g1 ++ g2) st = evalQGates g2 (evalQGates g1 st) :=
  List.foldl_append

private theorem repeatBellBlock_add {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (j k : Nat) :
    repeatBellBlock a0 a1 a2 h02 h12 (j + k) =
      repeatBellBlock a0 a1 a2 h02 h12 j ++ repeatBellBlock a0 a1 a2 h02 h12 k := by
  induction j with
  | zero => simp [repeatBellBlock]
  | succ j ih =>
    rw [Nat.succ_add]
    simp only [repeatBellBlock, List.cons_append, ih]

private theorem bits_set_flip_false {m : Nat} (bs : Bits m) (i : Fin m) :
    (bs.set i false).flip i = bs.set i true := by
  apply Bits.ext; intro j
  by_cases h : j = i
  · subst h; simp [Bits.get_flip, Bits.get_set]
  · simp [Bits.get_flip_ne _ (Ne.symm h), Bits.get_set_ne _ (Ne.symm h) _]

private theorem bits_set_flip_true {m : Nat} (bs : Bits m) (i : Fin m) :
    (bs.set i true).flip i = bs.set i false := by
  apply Bits.ext; intro j
  by_cases h : j = i
  · subst h; simp [Bits.get_flip, Bits.get_set]
  · simp [Bits.get_flip_ne _ (Ne.symm h), Bits.get_set_ne _ (Ne.symm h) _]

private theorem bits_set_self_of_get {m : Nat} (bs : Bits m) (i : Fin m) (v : Bool)
    (h : bs.get i = v) : bs.set i v = bs := by
  apply Bits.ext; intro j
  by_cases hj : j = i
  · subst hj; simp [Bits.get_set, h]
  · rw [Bits.get_set_ne _ (Ne.symm hj) v]

/-- One copy of `[.toffoli a0 a1 a2, .h a2]` in terms of the `a2 = 0` and `a2 = 1` components. -/
private theorem evalQGates_bellBlock1 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (st : QState m) (bs : Bits m) :
    (evalQGates [.toffoli a0 a1 a2 h02 h12, .h a2] st).amp bs =
      let c := bs.get a0 && bs.get a1
      let v0 := st.amp (bs.set a2 false)
      let v1 := st.amp (bs.set a2 true)
      if bs.get a2 = false then
        if c then v1 + v0 else v0 + v1
      else
        if c then v1 - v0 else v0 - v1 := by
  have hs0 : ∀ b : Bool, (bs.set a2 b).get a0 = bs.get a0 :=
    fun b => Bits.get_set_ne bs h02.symm b
  have hs1 : ∀ b : Bool, (bs.set a2 b).get a1 = bs.get a1 :=
    fun b => Bits.get_set_ne bs h12.symm b
  simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]; rw [hs0 false, hs1 false, hs0 true, hs1 true, bits_set_flip_false, bits_set_flip_true]
  cases bs.get a2 <;> cases bs.get a0 <;> cases bs.get a1 <;> simp

/-- Four copies of `[.toffoli a0 a1 a2, .h a2]` act as `±4 · I` on states with `a2 = |0⟩`. -/
private theorem evalQGates_repeatBellBlock4 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (st : QState m)
    (hz : ∀ bs, bs.get a2 = true → st.amp bs = 0) :
    (evalQGates (repeatBellBlock a0 a1 a2 h02 h12 4) st).hadamards = st.hadamards + 4 ∧
    (∀ bs, (evalQGates (repeatBellBlock a0 a1 a2 h02 h12 4) st).amp bs =
      if bs.get a2 = false then
        if (bs.get a0 && bs.get a1) then -(4 * st.amp bs) else 4 * st.amp bs
      else 0) := by
  have hblk : repeatBellBlock a0 a1 a2 h02 h12 4 =
      [.toffoli a0 a1 a2 h02 h12, .h a2] ++
      [.toffoli a0 a1 a2 h02 h12, .h a2] ++
      [.toffoli a0 a1 a2 h02 h12, .h a2] ++
      [.toffoli a0 a1 a2 h02 h12, .h a2] := rfl
  refine ⟨by simp [repeatBellBlock, evalQGates, applyQGate], fun bs => ?_⟩
  rw [hblk, evalQGates_append_sr, evalQGates_append_sr, evalQGates_append_sr]
  set s1 := evalQGates [.toffoli a0 a1 a2 h02 h12, .h a2] st
  set s2 := evalQGates [.toffoli a0 a1 a2 h02 h12, .h a2] s1
  set s3 := evalQGates [.toffoli a0 a1 a2 h02 h12, .h a2] s2
  have hs0 : ∀ (x : Bits m) (b : Bool), (x.set a2 b).get a0 = x.get a0 :=
    fun x b => Bits.get_set_ne x h02.symm b
  have hs1 : ∀ (x : Bits m) (b : Bool), (x.set a2 b).get a1 = x.get a1 :=
    fun x b => Bits.get_set_ne x h12.symm b
  have hss : ∀ (x : Bits m) (b1 b2 : Bool), (x.set a2 b1).set a2 b2 = x.set a2 b2 := by
    intro x b1 b2; apply Bits.ext; intro j
    by_cases hj : j = a2
    · subst hj; simp [Bits.get_set]
    · simp [Bits.get_set_ne _ (Ne.symm hj) _]
  have h1 : ∀ x : Bits m, s1.amp x =
      if x.get a2 = false then st.amp (x.set a2 false)
      else if (x.get a0 && x.get a1) then -(st.amp (x.set a2 false)) else st.amp (x.set a2 false) := by
    intro x
    rw [evalQGates_bellBlock1]
    have hz1 : st.amp (x.set a2 true) = 0 := hz _ (by simp [Bits.get_set])
    rw [hz1]
    cases x.get a2 <;> cases x.get a0 <;> cases x.get a1 <;> simp
  have h2 : ∀ x : Bits m, s2.amp x =
      if x.get a2 = false then
        if (x.get a0 && x.get a1) then 0 else 2 * st.amp (x.set a2 false)
      else
        if (x.get a0 && x.get a1) then -(2 * st.amp (x.set a2 false)) else 0 := by
    intro x
    rw [evalQGates_bellBlock1, h1, h1]
    simp only [Bits.get_set, hs0, hs1, hss]
    cases x.get a2 <;> cases x.get a0 <;> cases x.get a1 <;> simp <;> omega
  have h3 : ∀ x : Bits m, s3.amp x =
      if x.get a2 = false then
        if (x.get a0 && x.get a1) then -(2 * st.amp (x.set a2 false)) else 2 * st.amp (x.set a2 false)
      else
        if (x.get a0 && x.get a1) then -(2 * st.amp (x.set a2 false)) else 2 * st.amp (x.set a2 false) := by
    intro x
    rw [evalQGates_bellBlock1, h2, h2]
    simp only [Bits.get_set, hs0, hs1, hss]
    cases x.get a2 <;> cases x.get a0 <;> cases x.get a1 <;> simp <;> omega
  rw [evalQGates_bellBlock1, h3, h3]
  simp only [Bits.get_set, hs0, hs1, hss]
  cases hb2 : bs.get a2
  · rw [bits_set_self_of_get bs a2 false hb2]
    cases bs.get a0 <;> cases bs.get a1 <;> simp <;> omega
  · cases bs.get a0 <;> cases bs.get a1 <;> simp <;> omega

private theorem evalQGates_repeatBellBlock4_mul {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k (st : QState m),
      (∀ bs, bs.get a2 = true → st.amp bs = 0) →
      (evalQGates (repeatBellBlock a0 a1 a2 h02 h12 (4 * k)) st).hadamards = st.hadamards + 4 * k ∧
      (∀ bs, (evalQGates (repeatBellBlock a0 a1 a2 h02 h12 (4 * k)) st).amp bs =
        if bs.get a2 = false then
          if (bs.get a0 && bs.get a1) then ((-4 : Int) ^ k) * st.amp bs else ((4 : Int) ^ k) * st.amp bs
        else 0) := by
  intro k; induction k with
  | zero =>
    intro st hz
    refine ⟨by simp [repeatBellBlock, evalQGates], fun bs => ?_⟩
    simp only [repeatBellBlock, evalQGates, Int.pow_zero, Int.one_mul]
    cases h : bs.get a2
    · simp
    · simp [hz bs h]
  | succ k ih =>
    intro st hz
    have hsplit : 4 * (k + 1) = 4 * k + 4 := by omega
    rw [hsplit, repeatBellBlock_add, evalQGates_append_sr]
    obtain ⟨hh1, ha1⟩ := ih st hz
    have hz1 : ∀ bs, bs.get a2 = true →
        (evalQGates (repeatBellBlock a0 a1 a2 h02 h12 (4 * k)) st).amp bs = 0 := by
      intro bs hb2; rw [ha1 bs, hb2]; simp
    obtain ⟨hh2, ha2⟩ := evalQGates_repeatBellBlock4 a0 a1 a2 h02 h12 _ hz1
    refine ⟨by omega, fun bs => ?_⟩
    rw [ha2 bs, ha1 bs]
    cases hb2 : bs.get a2 <;> cases hb0 : bs.get a0 <;> cases hb1 : bs.get a1
    · simp [Int.pow_succ, Int.mul_assoc, Int.mul_comm]
    · simp [Int.pow_succ, Int.mul_assoc, Int.mul_comm]
    · simp [Int.pow_succ, Int.mul_assoc, Int.mul_comm]
    · simp only [Bool.and_self, ↓reduceIte, Int.pow_succ]
      have hneg : -(4 * ((-4 : Int) ^ k * st.amp bs)) = (-4 : Int) ^ k * (-4) * st.amp bs := by
        calc -(4 * ((-4 : Int) ^ k * st.amp bs))
            = (-4 : Int) * ((-4 : Int) ^ k * st.amp bs) := by rw [Int.neg_mul]
          _ = ((-4 : Int) * (-4 : Int) ^ k) * st.amp bs := by rw [Int.mul_assoc]
          _ = ((-4 : Int) ^ k * (-4 : Int)) * st.amp bs := by rw [Int.mul_comm (-4 : Int)]
      exact hneg
    · simp
    · simp
    · simp
    · simp

theorem stabRankWitnessFamily_decides :
    DecidesQuantum stabRankWitnessFamily stabRankWitnessLang := by
  intro w
  let n := w.length
  let x := Bits.ofList w
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  constructor
  · intro _
    unfold accepts runQuantum acceptWeight stabRankWitnessFamily
    dsimp only
    rw [evalQGates_append_sr, evalQGates_append_sr]
    let st0 := evalQGates [.h a0, .h a1] (basisState (x.padZeros 3))
    have hz0 : ∀ bs : Bits (n + 3), bs.get a2 = true → st0.amp bs = 0 := by
      intro bs hb2
      have hpad2 : (x.padZeros 3).get a2 = false := rfl
      have hne0 : ∀ b : Bits (n + 3), b.get a2 = true → b ≠ x.padZeros 3 := by
        intro b hb heq; rw [heq, hpad2] at hb; exact Bool.false_ne_true hb
      have hset2 : ∀ (b : Bits (n + 3)) (w : Fin (n + 3)) (v : Bool),
          w ≠ a2 → b.get a2 = true → (b.set w v).get a2 = true := by
        intro b w v hw hb; rw [Bits.get_set_ne _ hw v]; exact hb
      simp only [st0, evalQGates, List.foldl_cons, List.foldl_nil, applyQGate, basisState]
      have ha := hne0 _ (hset2 _ a0 false h02 (hset2 _ a1 false h12 hb2))
      have hb := hne0 _ (hset2 _ a0 true  h02 (hset2 _ a1 false h12 hb2))
      have hc := hne0 _ (hset2 _ a0 false h02 (hset2 _ a1 true  h12 hb2))
      have hd := hne0 _ (hset2 _ a0 true  h02 (hset2 _ a1 true  h12 hb2))
      simp [ha, hb, hc, hd]
    obtain ⟨_, haB⟩ := evalQGates_repeatBellBlock4_mul a0 a1 a2 h02 h12 (n + 1) st0 hz0
    let stB := evalQGates (repeatBellBlock a0 a1 a2 h02 h12 (4 * (n + 1))) st0
    let stF := evalQGates [.x a2] stB
    have hzeroFalse : ∀ bs : Bits (n + 3), bs.get a2 = false → stF.amp bs = 0 := by
      intro bs hb2
      simp only [stF, evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]
      rw [haB (bs.flip a2), Bits.get_flip]; simp [hb2]
    have hsumEq : sumOver (n + 3) (fun bs => if bs.get a2 then (stF.amp bs).natAbs ^ 2 else 0) =
        sumOver (n + 3) (fun bs => (stF.amp bs).natAbs ^ 2) := by
      apply sumOver_congr; intro bs
      cases h : bs.get a2
      · simp [hzeroFalse bs h]
      · simp
    have hnorm : stateNormSq stF = 2 ^ stF.hadamards :=
      evalQGates_norm_preserving [.x a2] stB
        (evalQGates_norm_preserving (repeatBellBlock a0 a1 a2 h02 h12 (4 * (n + 1))) st0
          (evalQGates_norm_preserving [.h a0, .h a1] (basisState (x.padZeros 3))
            (by rw [stateNormSq_basisState]; rfl)))
    change 3 * sumOver (n + 3) (fun bs => if bs.get a2 then (stF.amp bs).natAbs ^ 2 else 0) ≥
        2 * 2 ^ stF.hadamards
    rw [hsumEq]
    change 3 * stateNormSq stF ≥ 2 * 2 ^ stF.hadamards
    rw [hnorm]; omega
  · intro hFalse; exact False.elim (hFalse trivial)

/-! ### Exact Stabilizer-Rank Collapse (`stabRankDecomp` length = 2) and `LogStabSplit` -/

private theorem stabRankLoop_repeatBellBlock_known {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k (br : StabBranch m),
      br.zKnown a0 = some false ∨ (br.zKnown a0 = some true ∧ br.zKnown a1 = none) →
      (stabRankLoop (repeatBellBlock a0 a1 a2 h02 h12 k) [br]).length = 1 := by
  intro k; induction k with
  | zero => intro br _; simp [repeatBellBlock, stabRankLoop]
  | succ k ih =>
    intro br hk
    simp only [repeatBellBlock, stabRankLoop, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases hk with h0 | h1
    · have hstep : StabRankCore.stepBranch (.toffoli a0 a1 a2 h02 h12) br = [br] := by
        simp [StabRankCore.stepBranch, h0]
      rw [hstep]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, StabRankCore.stepBranch]
      have hk' : (updateZKnown (.h a2) br.zKnown) a0 = some false := by
        simp [updateZKnown, h02, h0]
      exact ih _ (Or.inl hk')
    · rcases h1 with ⟨h10, h11⟩
      have hstep : StabRankCore.stepBranch (.toffoli a0 a1 a2 h02 h12) br =
          [{ steps := br.steps ++ [.gate (.cnot a1 a2 h12)]
             zKnown := updateZKnown (.cnot a1 a2 h12) br.zKnown }] := by
        simp [StabRankCore.stepBranch, h10, h11]
      rw [hstep]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, StabRankCore.stepBranch]
      have hk0 : (updateZKnown (.h a2) (updateZKnown (.cnot a1 a2 h12) br.zKnown)) a0 = some true := by
        simp [updateZKnown, h02, h10]
      have hk1 : (updateZKnown (.h a2) (updateZKnown (.cnot a1 a2 h12) br.zKnown)) a1 = none := by
        simp [updateZKnown, h12, h11]
      exact ih _ (Or.inr ⟨hk0, hk1⟩)

private theorem stabRankLoop_cons_single {m : Nat} (br : StabBranch m) (a2 : Fin m) :
    (stabRankLoop [.x a2] [br]).length = 1 := by
  simp [stabRankLoop, StabRankCore.stepBranch]

private theorem stabRankLoop_append_brs {m : Nat} (gs : List (QGate m)) (brs1 brs2 : List (StabBranch m)) :
    stabRankLoop gs (brs1 ++ brs2) = stabRankLoop gs brs1 ++ stabRankLoop gs brs2 := by
  induction gs generalizing brs1 brs2 with
  | nil => rfl
  | cons g rest ih =>
    simp only [stabRankLoop, List.flatMap_append]
    exact ih _ _

private theorem stabRankLoop_append_gs {m : Nat} (g1 g2 : List (QGate m)) (brs : List (StabBranch m)) :
    stabRankLoop (g1 ++ g2) brs = stabRankLoop g2 (stabRankLoop g1 brs) := by
  induction g1 generalizing brs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.cons_append, stabRankLoop]
    exact ih _

private theorem stabRankLoop_repeatBellBlock_known_x {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (k : Nat) (br : StabBranch m)
    (hk : br.zKnown a0 = some false ∨ (br.zKnown a0 = some true ∧ br.zKnown a1 = none)) :
    (stabRankLoop (repeatBellBlock a0 a1 a2 h02 h12 k ++ [.x a2]) [br]).length = 1 := by
  rw [stabRankLoop_append_gs]
  have h1 := stabRankLoop_repeatBellBlock_known a0 a1 a2 h02 h12 k br hk
  cases hres : stabRankLoop (repeatBellBlock a0 a1 a2 h02 h12 k) [br] with
  | nil => rw [hres] at h1; simp at h1
  | cons b bs =>
    rw [hres] at h1
    cases bs with
    | nil => exact stabRankLoop_cons_single b a2
    | cons _ _ => simp at h1

/-- `stabRankDecomp` collapses `stabRankWitnessFamily n` to **exact stabilizer rank 2**
(2 Clifford branches, 0 Toffolis) for every `n`! -/
theorem stabRankWitnessFamily_stabRank_eq_two (n : Nat) :
    (stabRankDecomp (stabRankWitnessFamily n)).length = 2 := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  unfold stabRankDecomp stabRankWitnessFamily; dsimp only
  rw [show 4 * (n + 1) = 1 + (4 * n + 3) by omega, repeatBellBlock_add]
  simp only [List.append_assoc]
  change (stabRankLoop (.h a0 :: .h a1 :: .toffoli a0 a1 a2 h02 h12 :: .h a2 ::
      (repeatBellBlock a0 a1 a2 h02 h12 (4 * n + 3) ++ [.x a2]))
    [{ steps := [], zKnown := initZKnown 3 }]).length = 2
  simp only [stabRankLoop, List.flatMap_cons, List.flatMap_nil, List.append_nil, StabRankCore.stepBranch]
  have hz0 : (updateZKnown (.h a1) (updateZKnown (.h a0) (initZKnown 3))) a0 = none := by
    simp [updateZKnown, h01]
  have hz1 : (updateZKnown (.h a1) (updateZKnown (.h a0) (initZKnown 3))) a1 = none := by
    simp [updateZKnown]
  rw [hz0, hz1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, StabRankCore.stepBranch]
  rw [stabRankLoop_append_brs, List.length_append]
  have hb0 : (updateZKnown (.h a2) (setZKnown a0 false (updateZKnown (.h a1) (updateZKnown (.h a0) (initZKnown 3))))) a0 = some false := by
    simp [updateZKnown, setZKnown, h02]
  have hb10 : (updateZKnown (.h a2) (updateZKnown (.cnot a1 a2 h12) (setZKnown a0 true (updateZKnown (.h a1) (updateZKnown (.h a0) (initZKnown 3)))))) a0 = some true := by
    simp [updateZKnown, setZKnown, h02]
  have hb11 : (updateZKnown (.h a2) (updateZKnown (.cnot a1 a2 h12) (setZKnown a0 true (updateZKnown (.h a1) (updateZKnown (.h a0) (initZKnown 3)))))) a1 = none := by
    simp [updateZKnown, setZKnown, h12, h01.symm]
  rw [stabRankLoop_repeatBellBlock_known_x a0 a1 a2 h02 h12 (4 * n + 3) _ (Or.inl hb0),
      stabRankLoop_repeatBellBlock_known_x a0 a1 a2 h02 h12 (4 * n + 3) _ (Or.inr ⟨hb10, hb11⟩)]

private theorem hCountOn_repeatBellBlock_ne {m : Nat} (a0 a1 a2 w : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (hw : w ≠ a2) :
    ∀ k, hCountOn w (repeatBellBlock a0 a1 a2 h02 h12 k) = 0 := by
  intro k; induction k with
  | zero => simp [repeatBellBlock, hCountOn]
  | succ k ih =>
    simp [repeatBellBlock, hCountOn, hw.symm, ih]

private theorem gateTargetsZ_repeatBellBlock_ne {m : Nat} (a0 a1 a2 w : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (hw : w ≠ a2) :
    ∀ k, ∀ g ∈ repeatBellBlock a0 a1 a2 h02 h12 k, gateTargetsZ w g = false := by
  intro k; induction k with
  | zero => intro g hg; simp [repeatBellBlock] at hg
  | succ k ih =>
    intro g hg
    simp only [repeatBellBlock, List.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · simp [gateTargetsZ, hw.symm]
    · simp [gateTargetsZ]
    · exact ih g hg

private theorem isToffoliControl_repeatBellBlock_a0 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (k : Nat) :
    isToffoliControl a0 (repeatBellBlock a0 a1 a2 h02 h12 (k + 1)) = true := by
  simp [repeatBellBlock, isToffoliControl]

private theorem isToffoliControl_repeatBellBlock_ne {m : Nat} (a0 a1 a2 w : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (hw0 : w ≠ a0) (hw1 : w ≠ a1) :
    ∀ k, isToffoliControl w (repeatBellBlock a0 a1 a2 h02 h12 k) = false := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    unfold isToffoliControl at ih ⊢
    simp [repeatBellBlock, hw0.symm, hw1.symm, ih]

private theorem isToffoliControl_append {m : Nat} (w : Fin m) (l1 l2 : List (QGate m)) :
    isToffoliControl w (l1 ++ l2) = (isToffoliControl w l1 || isToffoliControl w l2) := by
  simp [isToffoliControl, List.any_append]

private theorem hCountOn_append {m : Nat} (w : Fin m) (l1 l2 : List (QGate m)) :
    hCountOn w (l1 ++ l2) = hCountOn w l1 + hCountOn w l2 := by
  induction l1 with
  | nil => simp [hCountOn]
  | cons g rest ih =>
    cases g <;> simp [hCountOn, ih] <;> omega

private theorem condGatesOn_preserves_allToffoliCtrl {m : Nat} (a0 w : Fin m) (val : Bool) :
    ∀ (afterH : Bool) (gs : List (QGate m)),
      (∀ g ∈ gs, ∀ a b t ha hb, g = .toffoli a b t ha hb → a = a0 ∨ b = a0) →
      (∀ g ∈ condGatesOn w val afterH gs, ∀ a b t ha hb, g = .toffoli a b t ha hb → a = a0 ∨ b = a0) ∧
      (w = a0 → toffoliCount (condGatesOn w val afterH gs) = 0) := by
  intro afterH gs; induction gs generalizing afterH with
  | nil => intro _; exact ⟨fun g hg => by simp [condGatesOn] at hg, fun _ => rfl⟩
  | cons g rest ih =>
    intro hAll
    have hRest : ∀ g' ∈ rest, ∀ a b t ha hb, g' = .toffoli a b t ha hb → a = a0 ∨ b = a0 :=
      fun g' hg' => hAll g' (List.mem_cons_of_mem _ hg')
    cases g with
    | x t =>
      have ⟨h1, h2⟩ := ih afterH hRest
      refine ⟨fun g' hg' => ?_, fun hw => by simp [condGatesOn, toffoliCount, h2 hw]⟩
      simp only [condGatesOn, List.mem_cons] at hg'
      rcases hg' with rfl | hg'
      · intro _ _ _ _ _ h; cases h
      · exact h1 g' hg'
    | h t =>
      by_cases ht : t = w
      · have ⟨h1, h2⟩ := ih true hRest
        refine ⟨fun g' hg' => ?_, fun hw => ?_⟩
        · cases val <;> simp [condGatesOn, ht] at hg'
          · exact h1 g' hg'
          · rcases hg' with rfl | hg'
            · intro _ _ _ _ _ h; cases h
            · exact h1 g' hg'
        · cases val <;> simp [condGatesOn, ht, toffoliCount, h2 hw]
      · have ⟨h1, h2⟩ := ih afterH hRest
        refine ⟨fun g' hg' => ?_, fun hw => by simp [condGatesOn, ht, toffoliCount, h2 hw]⟩
        simp only [condGatesOn, ht, ↓reduceIte, List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · intro _ _ _ _ _ h; cases h
        · exact h1 g' hg'
    | cnot c t h =>
      have ⟨h1, h2⟩ := ih afterH hRest
      by_cases hc : c = w
      · refine ⟨fun g' hg' => ?_, fun hw => ?_⟩
        · cases afterH <;> cases val <;> simp [condGatesOn, hc] at hg'
          · exact h1 g' hg'
          · exact h1 g' hg'
          · exact h1 g' hg'
          · rcases hg' with rfl | hg'
            · intro _ _ _ _ _ h; cases h
            · exact h1 g' hg'
        · cases afterH <;> cases val <;> simp [condGatesOn, hc, toffoliCount, h2 hw]
      · refine ⟨fun g' hg' => ?_, fun hw => by simp [condGatesOn, hc, toffoliCount, h2 hw]⟩
        simp only [condGatesOn, hc, ↓reduceIte, List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · intro _ _ _ _ _ h; cases h
        · exact h1 g' hg'
    | toffoli a b t ha hb =>
      have hab0 := hAll (.toffoli a b t ha hb) (List.mem_cons_self ..) a b t ha hb rfl
      have ⟨h1, h2⟩ := ih afterH hRest
      by_cases ha' : a = w
      · by_cases hb' : b = w
        · refine ⟨fun g' hg' => ?_, fun hw => ?_⟩
          · cases afterH <;> cases val <;> simp [condGatesOn, ha', hb'] at hg'
            · exact h1 g' hg'
            · exact h1 g' hg'
            · exact h1 g' hg'
            · rcases hg' with rfl | hg'
              · intro _ _ _ _ _ h; cases h
              · exact h1 g' hg'
          · cases afterH <;> cases val <;> simp [condGatesOn, ha', hb', toffoliCount, h2 hw]
        · refine ⟨fun g' hg' => ?_, fun hw => ?_⟩
          · cases afterH <;> cases val <;> simp [condGatesOn, ha', hb'] at hg'
            · exact h1 g' hg'
            · exact h1 g' hg'
            · exact h1 g' hg'
            · rcases hg' with rfl | hg'
              · intro _ _ _ _ _ h; cases h
              · exact h1 g' hg'
          · cases afterH <;> cases val <;> simp [condGatesOn, ha', hb', toffoliCount, h2 hw]
      · by_cases hb' : b = w
        · refine ⟨fun g' hg' => ?_, fun hw => ?_⟩
          · cases afterH <;> cases val <;> simp [condGatesOn, ha', hb'] at hg'
            · exact h1 g' hg'
            · exact h1 g' hg'
            · exact h1 g' hg'
            · rcases hg' with rfl | hg'
              · intro _ _ _ _ _ h; cases h
              · exact h1 g' hg'
          · cases afterH <;> cases val <;> simp [condGatesOn, ha', hb', toffoliCount, h2 hw]
        · refine ⟨fun g' hg' => ?_, fun hw => ?_⟩
          · simp only [condGatesOn, ha', hb', ↓reduceIte, List.mem_cons] at hg'
            rcases hg' with rfl | hg'
            · intro a' b' t' ha'' hb'' h; cases h; exact hab0
            · exact h1 g' hg'
          · subst hw
            rcases hab0 with rfl | rfl
            · exact absurd rfl ha'
            · exact absurd rfl hb'

private theorem condGatesOn_toffoliCount_zero {m : Nat} (w : Fin m) (val : Bool) :
    ∀ (afterH : Bool) (gs : List (QGate m)),
      toffoliCount gs = 0 → toffoliCount (condGatesOn w val afterH gs) = 0 := by
  intro afterH gs; induction gs generalizing afterH with
  | nil => intro _; rfl
  | cons g rest ih =>
    intro h0
    cases g with
    | x t => simp [toffoliCount] at h0; simp [condGatesOn, toffoliCount, ih afterH h0]
    | h t =>
      simp [toffoliCount] at h0
      by_cases ht : t = w
      · cases val <;> simp [condGatesOn, ht, toffoliCount, ih true h0]
      · simp [condGatesOn, ht, toffoliCount, ih afterH h0]
    | cnot c t h =>
      simp [toffoliCount] at h0
      by_cases hc : c = w
      · cases afterH <;> cases val <;> simp [condGatesOn, hc, toffoliCount, ih _ h0]
      · simp [condGatesOn, hc, toffoliCount, ih afterH h0]
    | toffoli a b t ha hb => simp [toffoliCount] at h0

private theorem condGatesBranches_toffoliCount_zero_of_zero {m : Nat} (ws : List (Fin m)) :
    ∀ (gs0 : List (QGate m)), toffoliCount gs0 = 0 →
      ∀ g ∈ condGatesBranches gs0 ws, toffoliCount g = 0 := by
  induction ws with
  | nil => intro gs0 h0 g hg; simp [condGatesBranches] at hg; subst hg; exact h0
  | cons w rest ih =>
    intro gs0 h0 g hg
    simp only [condGatesBranches, List.mem_append] at hg
    rcases hg with h | h
    · exact ih _ (condGatesOn_toffoliCount_zero w false false gs0 h0) g h
    · exact ih _ (condGatesOn_toffoliCount_zero w true false gs0 h0) g h

private theorem condGatesBranches_toffoliCount_zero_of_mem {m : Nat} (a0 : Fin m)
    (ws : List (Fin m)) :
    a0 ∈ ws → ∀ (gs0 : List (QGate m)),
      (∀ g ∈ gs0, ∀ a b t ha hb, g = .toffoli a b t ha hb → a = a0 ∨ b = a0) →
      ∀ g ∈ condGatesBranches gs0 ws, toffoliCount g = 0 := by
  induction ws with
  | nil => intro hmem; simp at hmem
  | cons w rest ih =>
    intro hmem gs0 hAll g hg
    simp only [condGatesBranches, List.mem_append] at hg
    by_cases hw : w = a0
    · rcases hg with h | h
      · exact condGatesBranches_toffoliCount_zero_of_zero rest _
          ((condGatesOn_preserves_allToffoliCtrl a0 w false false gs0 hAll).2 hw) g h
      · exact condGatesBranches_toffoliCount_zero_of_zero rest _
          ((condGatesOn_preserves_allToffoliCtrl a0 w true false gs0 hAll).2 hw) g h
    · have hmem' : a0 ∈ rest := by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · exact absurd rfl hw
        · exact hmem'
      rcases hg with h | h
      · exact ih hmem' _ (condGatesOn_preserves_allToffoliCtrl a0 w false false gs0 hAll).1 g h
      · exact ih hmem' _ (condGatesOn_preserves_allToffoliCtrl a0 w true false gs0 hAll).1 g h


/-- `stabRankWitnessFamily` satisfies `LogStabSplit` with `safeSplitWires = [a0, a1]` (length 2)! -/
theorem stabRankWitnessFamily_logStabSplit : LogStabSplit stabRankWitnessFamily := by
  refine ⟨⟨0, 2, fun n => ?_⟩, fun n => ?_⟩
  · let a0 : Fin (n + 3) := ⟨0, by omega⟩
    let a1 : Fin (n + 3) := ⟨1, by omega⟩
    let a2 : Fin (n + 3) := ⟨2, by omega⟩
    have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
    have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
    let c : QuantumCircuit n :=
      { ancillas := 3
        gates := [.h a0, .h a1] ++ repeatBellBlock a0 a1 a2 h02 h12 (4 * (n + 1)) ++ [.x a2]
        output := a2 }
    change (safeSplitWires c).length ≤ 0 * Nat.log2 n + 2
    have hsub : safeSplitWires c ⊆ [a0, a1] := by
      intro w hw
      simp only [safeSplitWires, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true] at hw
      by_cases hw0 : w = a0
      · subst hw0; simp
      · by_cases hw1 : w = a1
        · subst hw1; simp
        · exfalso
          have hfalse : isToffoliControl w c.gates = false := by
            dsimp only [c]
            rw [isToffoliControl_append, isToffoliControl_append,
                isToffoliControl_repeatBellBlock_ne a0 a1 a2 w h02 h12 hw0 hw1]
            simp [isToffoliControl]
          rw [hfalse] at hw
          exact Bool.false_ne_true hw.2
    have hlen : (safeSplitWires c).length ≤ ([a0, a1] : List (Fin (n + 3))).length :=
      (safeSplitWires_nodup c).length_le_of_subset hsub
    simpa using hlen
  · let a0 : Fin (n + 3) := ⟨0, by omega⟩
    let a1 : Fin (n + 3) := ⟨1, by omega⟩
    let a2 : Fin (n + 3) := ⟨2, by omega⟩
    have h01 : a0 ≠ a1 := fin3_ne_sr (by omega) (by omega) (by omega)
    have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
    have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
    let c : QuantumCircuit n :=
      { ancillas := 3
        gates := [.h a0, .h a1] ++ repeatBellBlock a0 a1 a2 h02 h12 (4 * (n + 1)) ++ [.x a2]
        output := a2 }
    change ∀ br ∈ condBranches c (safeSplitWires c), toffoliCount br.gates = 0
    have ha0_safe : isSafeSplitWire c a0 = true := by
      simp only [isSafeSplitWire, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨by show (0 : Nat) < 3; omega, h02⟩, ?_⟩, ?_⟩
      · dsimp only [c]
        rw [hCountOn_append, hCountOn_append, hCountOn_repeatBellBlock_ne a0 a1 a2 a0 h02 h12 h02]
        simp [hCountOn, h01.symm]
      · intro g hg
        dsimp only [c] at hg
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with ((rfl | rfl) | hg) | rfl
        · simp [gateTargetsZ]
        · simp [gateTargetsZ]
        · simp [gateTargetsZ_repeatBellBlock_ne a0 a1 a2 a0 h02 h12 h02 _ g hg]
        · simp [gateTargetsZ, h02.symm]
    have ha0_ctrl : isToffoliControl a0 c.gates = true := by
      dsimp only [c]
      rw [isToffoliControl_append, isToffoliControl_append]
      have h4 : 4 * (n + 1) = (4 * n + 3) + 1 := by omega
      rw [h4, isToffoliControl_repeatBellBlock_a0]; simp [isToffoliControl]
    have ha0_mem : a0 ∈ safeSplitWires c := by
      simp [safeSplitWires, ha0_safe, ha0_ctrl]
    have hAll : ∀ g ∈ c.gates,
        ∀ a b t ha hb, g = .toffoli a b t ha hb → a = a0 ∨ b = a0 := by
      intro g hg a b t ha hb heq
      subst heq
      dsimp only [c] at hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with ((h | h) | hg) | h
      · cases h
      · cases h
      · have hrep : ∀ k, ∀ g' ∈ repeatBellBlock a0 a1 a2 h02 h12 k,
            ∀ a' b' t' ha' hb', g' = .toffoli a' b' t' ha' hb' → a' = a0 ∨ b' = a0 := by
          intro k; induction k with
          | zero => intro _ h'; simp [repeatBellBlock] at h'
          | succ k ih =>
            intro g' hg' a' b' t' ha' hb' h'
            simp only [repeatBellBlock, List.mem_cons] at hg'
            rcases hg' with rfl | rfl | hg'
            · cases h'; exact Or.inl rfl
            · cases h'
            · exact ih g' hg' a' b' t' ha' hb' h'
        exact hrep _ _ hg a b t ha hb rfl
      · cases h
    intro br hbr
    simp only [condBranches, List.mem_map] at hbr
    obtain ⟨gs, hgs, rfl⟩ := hbr
    exact condGatesBranches_toffoliCount_zero_of_mem a0 _ ha0_mem _ hAll gs hgs


open ElimZeroCtrlUniform CancelAdjTUniform NormalizeConeHTUniform PropBasisCore PropBasisUniform
open CommuteCancelCore CommuteCancelUniform CascadeCore CascadeUniform
open PropPlusCore PropPlusUniform PropZXCore PropZXUniform

private theorem repeatBellBlock_four_succ {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (n : Nat) :
    [.h a0, .h a1] ++ repeatBellBlock a0 a1 a2 h02 h12 (4 * (n + 1)) ++ [.x a2] =
      .h a0 :: .h a1 :: .toffoli a0 a1 a2 h02 h12 :: .h a2 ::
        (repeatBellBlock a0 a1 a2 h02 h12 (4 * n + 3) ++ [.x a2]) := by
  rw [show 4 * (n + 1) = 1 + (4 * n + 3) by omega, repeatBellBlock_add]
  simp [repeatBellBlock]

/-! ### Exact Fixed-Point Proofs for ALL EIGHT Prior Normalizers
(`normalizeConeH`, `normalizeConeHT`, `normalizeConeBasisHT`, `normalizeConeCommute`,
`normalizeConeCascade`, `normalizeConePlus`, `normalizeConeZX`, AND `normalizeConeTableau`) -/

private theorem elimZeroCtrl_repeatBellBlock_sr {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (z : Fin m → Bool), z a0 = false → z a1 = false → z a2 = false →
      elimZeroCtrl z (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail) =
        repeatBellBlock a0 a1 a2 h02 h12 k ++ elimZeroCtrl z tail := by
  intro k; induction k with
  | zero => intro z _ _ _; rfl
  | succ k ih =>
    intro z h0 h1 h2
    have hclr2 : clearMask z a2 = z := by
      funext w; unfold clearMask; by_cases h : w = a2 <;> simp [h, h2]
    simp only [repeatBellBlock, List.cons_append, elimZeroCtrl, h0, h1, hclr2, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    rw [ih z h0 h1 h2]

private theorem elimZeroCtrl_stabRankWitnessFamily (n : Nat) :
    elimZeroCtrl (initZeroMask n 3) (stabRankWitnessFamily n).gates =
      (stabRankWitnessFamily n).gates := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  unfold stabRankWitnessFamily; dsimp only
  rw [repeatBellBlock_four_succ]
  let z2 := clearMask (clearMask (initZeroMask n 3) a0) a1
  have hz2_0 : z2 a0 = false := by simp [z2, clearMask, h01]
  have hz2_1 : z2 a1 = false := by simp [z2, clearMask]
  let z3 := clearMask z2 a2
  have hz3_0 : z3 a0 = false := by simp [z3, clearMask, h02, hz2_0]
  have hz3_1 : z3 a1 = false := by simp [z3, clearMask, h12, hz2_1]
  have hz3_2 : z3 a2 = false := by simp [z3, clearMask]
  have hclr3 : clearMask z3 a2 = z3 := by
    funext w; unfold clearMask; by_cases h : w = a2 <;> simp [h, hz3_2]
  rw [elimZeroCtrl, elimZeroCtrl]
  change _ :: _ :: elimZeroCtrl z2 _ = _
  rw [elimZeroCtrl, hz2_0, hz2_1]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [elimZeroCtrl]
  change _ :: _ :: _ :: _ :: elimZeroCtrl (clearMask z3 a2) _ = _
  rw [hclr3, elimZeroCtrl_repeatBellBlock_sr a0 a1 a2 h02 h12 [.x a2] (4 * n + 3) z3 hz3_0 hz3_1 hz3_2]
  rw [elimZeroCtrl, elimZeroCtrl]

private theorem cancelAdjTAux_repeatBellBlock_sr {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k (rest : List (QGate m)),
      cancelAdjTAux (.h a2 :: rest) (repeatBellBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
        (.h a2 :: rest).reverse ++ repeatBellBlock a0 a1 a2 h02 h12 k ++ [.x a2] := by
  intro k; induction k with
  | zero =>
    intro rest
    simp [repeatBellBlock, cancelAdjTAux, sameQGate, List.append_assoc]
  | succ k ih =>
    intro rest
    simp only [repeatBellBlock, List.cons_append, cancelAdjTAux, sameQGate, Bool.false_eq_true, ↓reduceIte]
    rw [ih]
    simp [List.append_assoc]

private theorem cancelAdjT_stabRankWitnessFamily (n : Nat) :
    cancelAdjT (stabRankWitnessFamily n).gates = (stabRankWitnessFamily n).gates := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  unfold cancelAdjT stabRankWitnessFamily; dsimp only
  rw [repeatBellBlock_four_succ]
  simp only [cancelAdjTAux, sameQGate, Bool.false_eq_true, ↓reduceIte]
  rw [cancelAdjTAux_repeatBellBlock_sr a0 a1 a2 h02 h12 (4 * n + 3)]
  simp [a0, a1, a2]

private theorem propBasisGates_repeatBellBlock_sr {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (s : Fin m → WireState), s a0 = .unknown → s a1 = .unknown → s a2 = .unknown →
      propBasisGates s (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail) =
        repeatBellBlock a0 a1 a2 h02 h12 k ++ propBasisGates s tail := by
  intro k; induction k with
  | zero => intro s _ _ _; rfl
  | succ k ih =>
    intro s h0 h1 h2
    have hdu2 : dirtyState s a2 = s := by
      funext w; unfold dirtyState updState; by_cases h : w = a2 <;> simp [h, h2]
    simp only [repeatBellBlock, List.cons_append, propBasisGates, h0, h1, hdu2]
    exact congrArg _ (congrArg _ (ih s h0 h1 h2))

theorem propBasis_stabRankWitnessFamily (n : Nat) :
    propBasis (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  unfold propBasis stabRankWitnessFamily
  congr 1; dsimp only
  rw [repeatBellBlock_four_succ]
  let s2 := dirtyState (dirtyState (initBasisMask n 3) a0) a1
  have hs2_0 : s2 a0 = .unknown := by simp [s2, dirtyState, updState, h01]
  have hs2_1 : s2 a1 = .unknown := by simp [s2, dirtyState, updState]
  let s3 := dirtyState s2 a2
  have hs3_0 : s3 a0 = .unknown := by simp [s3, dirtyState, updState, h02, hs2_0]
  have hs3_1 : s3 a1 = .unknown := by simp [s3, dirtyState, updState, h12, hs2_1]
  have hs3_2 : s3 a2 = .unknown := by simp [s3, dirtyState, updState]
  have hdu3 : dirtyState s3 a2 = s3 := by
    funext w; unfold dirtyState updState; by_cases h : w = a2 <;> simp [h, hs3_2]
  rw [propBasisGates, propBasisGates]
  change _ :: _ :: propBasisGates s2 _ = _
  rw [propBasisGates, hs2_0, hs2_1]; dsimp only
  rw [propBasisGates, hdu3]
  rw [propBasisGates_repeatBellBlock_sr a0 a1 a2 h02 h12 [.x a2] (4 * n + 3) s3 hs3_0 hs3_1 hs3_2]
  rw [propBasisGates]; rfl

private theorem propPlusGates_repeatBellBlock_sr {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (s : Fin m → WireState4), s a0 = .unknown → s a1 = .unknown → s a2 = .unknown →
      propPlusGates s (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail) =
        repeatBellBlock a0 a1 a2 h02 h12 k ++ propPlusGates s tail := by
  intro k; induction k with
  | zero => intro s _ _ _; rfl
  | succ k ih =>
    intro s h0 h1 h2
    have hdu0 : dirtyState4 s a0 = s := by funext w; unfold dirtyState4 updState4; by_cases h : w = a0 <;> simp [h, h0]
    have hdu1 : dirtyState4 s a1 = s := by funext w; unfold dirtyState4 updState4; by_cases h : w = a1 <;> simp [h, h1]
    have hdu2 : dirtyState4 s a2 = s := by funext w; unfold dirtyState4 updState4; by_cases h : w = a2 <;> simp [h, h2]
    have hhu2 : hadState4 s a2 = s := by funext w; unfold hadState4 updState4; by_cases h : w = a2 <;> simp [h, h2, WireState4.had]
    simp only [repeatBellBlock, List.cons_append, propPlusGates, h0, h1, h2, hdu0, hdu1, hdu2, hhu2]
    exact congrArg _ (congrArg _ (ih s h0 h1 h2))

theorem propPlus_stabRankWitnessFamily (n : Nat) :
    propPlus (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  unfold propPlus stabRankWitnessFamily
  congr 1; dsimp only
  rw [repeatBellBlock_four_succ]
  let s0 := initMask4 n 3
  have ha0_0 : s0 a0 = .zero := by simp [s0, initMask4, a0]
  have ha1_0 : s0 a1 = .zero := by simp [s0, initMask4, a1]
  have ha2_0 : s0 a2 = .zero := by simp [s0, initMask4, a2]
  let s2 := hadState4 (hadState4 s0 a0) a1
  have hs2_0 : s2 a0 = .plus := by simp [s2, hadState4, updState4, h01, ha0_0, WireState4.had]
  have hs2_1 : s2 a1 = .plus := by simp [s2, hadState4, updState4, h01.symm, ha1_0, WireState4.had]
  have hs2_2 : s2 a2 = .zero := by simp [s2, hadState4, updState4, h02.symm, h12.symm, ha2_0]
  let s3 := dirtyState4 (dirtyState4 (dirtyState4 s2 a0) a1) a2
  have hs3_0 : s3 a0 = .unknown := by simp [s3, dirtyState4, updState4, h02, h01]
  have hs3_1 : s3 a1 = .unknown := by simp [s3, dirtyState4, updState4, h12]
  have hs3_2 : s3 a2 = .unknown := by simp [s3, dirtyState4, updState4]
  have hhu3 : hadState4 s3 a2 = s3 := by funext w; unfold hadState4 updState4; by_cases h : w = a2 <;> simp [h, hs3_2, WireState4.had]
  rw [propPlusGates, propPlusGates]
  change _ :: _ :: propPlusGates s2 _ = _
  rw [propPlusGates, hs2_0, hs2_1, hs2_2]; dsimp only
  rw [propPlusGates, hhu3]
  rw [propPlusGates_repeatBellBlock_sr a0 a1 a2 h02 h12 [.x a2] (4 * n + 3) s3 hs3_0 hs3_1 hs3_2]
  rw [propPlusGates, hs3_2]; rfl

private theorem propZXGates_repeatBellBlock_sr {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (s : Fin m → WireState5), s a0 = .unknown → s a1 = .unknown → s a2 = .unknown →
      propZXGates s (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail) =
        repeatBellBlock a0 a1 a2 h02 h12 k ++ propZXGates s tail := by
  intro k; induction k with
  | zero => intro s _ _ _; rfl
  | succ k ih =>
    intro s h0 h1 h2
    have hdu0 : dirtyState5 s a0 = s := by funext w; unfold dirtyState5 updState5; by_cases h : w = a0 <;> simp [h, h0]
    have hdu1 : dirtyState5 s a1 = s := by funext w; unfold dirtyState5 updState5; by_cases h : w = a1 <;> simp [h, h1]
    have hkm2 : keepMinusState5 s a2 = s := by
      funext w; unfold keepMinusState5 updState5; by_cases h : w = a2 <;> simp [h, h2, WireState5.keepMinus]
    have hhu2 : hadState5 s a2 = s := by funext w; unfold hadState5 updState5; by_cases h : w = a2 <;> simp [h, h2, WireState5.had]
    simp only [repeatBellBlock, List.cons_append, propZXGates, h0, h1, h2, hdu0, hdu1, hkm2, hhu2]
    exact congrArg _ (congrArg _ (ih s h0 h1 h2))

theorem propZX_stabRankWitnessFamily (n : Nat) :
    propZX (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  unfold propZX stabRankWitnessFamily
  congr 1; dsimp only
  rw [repeatBellBlock_four_succ]
  let s0 := initMask5 n 3
  have ha0_0 : s0 a0 = .zero := by simp [s0, initMask5, a0]
  have ha1_0 : s0 a1 = .zero := by simp [s0, initMask5, a1]
  have ha2_0 : s0 a2 = .zero := by simp [s0, initMask5, a2]
  let s2 := hadState5 (hadState5 s0 a0) a1
  have hs2_0 : s2 a0 = .plus := by simp [s2, hadState5, updState5, h01, ha0_0, WireState5.had]
  have hs2_1 : s2 a1 = .plus := by simp [s2, hadState5, updState5, h01.symm, ha1_0, WireState5.had]
  have hs2_2 : s2 a2 = .zero := by simp [s2, hadState5, updState5, h02.symm, h12.symm, ha2_0]
  let s3 := keepMinusState5 (dirtyState5 (dirtyState5 s2 a0) a1) a2
  have hs3_0 : s3 a0 = .unknown := by simp [s3, keepMinusState5, dirtyState5, updState5, h02, h01]
  have hs3_1 : s3 a1 = .unknown := by simp [s3, keepMinusState5, dirtyState5, updState5, h12]
  have hs3_2 : s3 a2 = .unknown := by
    simp [s3, keepMinusState5, dirtyState5, updState5, h02.symm, h12.symm, hs2_2, WireState5.keepMinus]
  have hhu3 : hadState5 s3 a2 = s3 := by funext w; unfold hadState5 updState5; by_cases h : w = a2 <;> simp [h, hs3_2, WireState5.had]
  rw [propZXGates, propZXGates]
  change _ :: _ :: propZXGates s2 _ = _
  rw [propZXGates, hs2_0, hs2_1, hs2_2]; dsimp only
  rw [propZXGates, hhu3]
  rw [propZXGates_repeatBellBlock_sr a0 a1 a2 h02 h12 [.x a2] (4 * n + 3) s3 hs3_0 hs3_1 hs3_2]
  rw [propZXGates, hs3_2]; rfl

/-- `tableauElim` is the EXACT IDENTITY on `stabRankWitnessFamily n`:
at the first Toffoli, `acc = [.h a0, .h a1]`, so `±Z_{a0}`, `±Z_{a1}`, `±Z_{a0} Z_{a1}`,
and `+X_{a2}` are all `.unknown`, returning `.keep` and leaving all `4*(n+1)` Toffolis untouched! -/
theorem tableauElim_stabRankWitnessFamily (n : Nat) :
    tableauElim (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  unfold tableauElim tableauElimGates stabRankWitnessFamily
  congr 1; dsimp only
  rw [repeatBellBlock_four_succ]
  simp only [tableauElimLoop, List.nil_append, List.cons_append]
  have hq0 : queryStab 3 [.h a0, .h a1] (pauliZ a0) = .unknown := by
    have hx : (backConj [.h a0, .h a1] (pauliZ a0)).x a0 = true := by
      simp [backConj, conjGate, pauliZ, h01]
    unfold queryStab
    have hnot : isAncillaOnlyZ 3 (backConj [.h a0, .h a1] (pauliZ a0)) = false := by
      unfold isAncillaOnlyZ
      rw [List.all_eq_false]
      exact ⟨a0, List.mem_finRange a0, by simp [hx]⟩
    simp [hnot]
  have hq1 : queryStab 3 [.h a0, .h a1] (pauliZ a1) = .unknown := by
    have hx : (backConj [.h a0, .h a1] (pauliZ a1)).x a1 = true := by
      simp [backConj, conjGate, pauliZ, h01.symm]
    unfold queryStab
    have hnot : isAncillaOnlyZ 3 (backConj [.h a0, .h a1] (pauliZ a1)) = false := by
      unfold isAncillaOnlyZ
      rw [List.all_eq_false]
      exact ⟨a1, List.mem_finRange a1, by simp [hx]⟩
    simp [hnot]
  have hqZZ : queryStab 3 [.h a0, .h a1] (pauliZZ a0 a1) = .unknown := by
    have hx : (backConj [.h a0, .h a1] (pauliZZ a0 a1)).x a0 = true := by
      simp [backConj, conjGate, pauliZZ, h01]
    unfold queryStab
    have hnot : isAncillaOnlyZ 3 (backConj [.h a0, .h a1] (pauliZZ a0 a1)) = false := by
      unfold isAncillaOnlyZ
      rw [List.all_eq_false]
      exact ⟨a0, List.mem_finRange a0, by simp [hx]⟩
    simp [hnot]
  have hqX2 : queryStab 3 [.h a0, .h a1] (pauliX a2) = .unknown := by
    have hx : (backConj [.h a0, .h a1] (pauliX a2)).x a2 = true := by
      simp [backConj, conjGate, pauliX, h02.symm, h12.symm]
    unfold queryStab
    have hnot : isAncillaOnlyZ 3 (backConj [.h a0, .h a1] (pauliX a2)) = false := by
      unfold isAncillaOnlyZ
      rw [List.all_eq_false]
      exact ⟨a2, List.mem_finRange a2, by simp [hx]⟩
    simp [hnot]
  have hdec : decideToffoliAction 3 [.h a0, .h a1] a0 a1 a2 = .keep := by
    simp [decideToffoliAction, hq0, hq1, hqZZ, hqX2]
  rw [hdec]


private theorem cancelCommutingAux_repeatBellBlock_sr {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k (rest : List (QGate m)),
      cancelCommutingAux (.h a2 :: rest) (repeatBellBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
        (.h a2 :: rest).reverse ++ repeatBellBlock a0 a1 a2 h02 h12 k ++ [.x a2] := by
  intro k; induction k with
  | zero =>
    intro rest
    have hnone : tryCancelComm (.x a2) (.h a2 :: rest) = none := by
      simp [tryCancelComm, sameQGate, gatesCommute, gateTouches]
    simp [repeatBellBlock, cancelCommutingAux, hnone, List.append_assoc]
  | succ k ih =>
    intro rest
    have htNone : tryCancelComm (.toffoli a0 a1 a2 h02 h12) (.h a2 :: rest) = none := by
      simp [tryCancelComm, sameQGate, gatesCommute, gateTouches]
    have hhNone : tryCancelComm (.h a2) (.toffoli a0 a1 a2 h02 h12 :: .h a2 :: rest) = none := by
      simp [tryCancelComm, sameQGate, gatesCommute, gateTouches]
    simp only [repeatBellBlock, List.cons_append, cancelCommutingAux, htNone, hhNone]
    rw [ih]
    simp [List.append_assoc]

private theorem cancelCommutingAllAux_repeatBellBlock_sr {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k (rest : List (QGate m)),
      cancelCommutingAllAux (.h a2 :: rest) (repeatBellBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
        (.h a2 :: rest).reverse ++ repeatBellBlock a0 a1 a2 h02 h12 k ++ [.x a2] := by
  intro k; induction k with
  | zero =>
    intro rest
    have hnone : tryCancelCommAll (.x a2) (.h a2 :: rest) = none := by
      simp [tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches]
    simp [repeatBellBlock, cancelCommutingAllAux, hnone, List.append_assoc]
  | succ k ih =>
    intro rest
    have htNone : tryCancelCommAll (.toffoli a0 a1 a2 h02 h12) (.h a2 :: rest) = none := by
      simp [tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches]
    have hhNone : tryCancelCommAll (.h a2) (.toffoli a0 a1 a2 h02 h12 :: .h a2 :: rest) = none := by
      simp [tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches]
    simp only [repeatBellBlock, List.cons_append, cancelCommutingAllAux, htNone, hhNone]
    rw [ih]
    simp [List.append_assoc]

theorem cancelCommuting_stabRankWitnessFamily (n : Nat) :
    cancelCommuting (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  unfold cancelCommuting cancelCommutingGates stabRankWitnessFamily
  congr 1; dsimp only
  rw [repeatBellBlock_four_succ]
  have h1None : tryCancelComm (.h a1) [.h a0] = none := by
    simp [tryCancelComm, sameQGate, gatesCommute]
  have htNone : tryCancelComm (.toffoli a0 a1 a2 h02 h12) [.h a1, .h a0] = none := by
    simp [tryCancelComm, sameQGate, gatesCommute, gateTouches]
  have hhNone : tryCancelComm (.h a2) [.toffoli a0 a1 a2 h02 h12, .h a1, .h a0] = none := by
    simp [tryCancelComm, sameQGate, gatesCommute, gateTouches]
  rw [cancelCommutingAux, tryCancelComm, cancelCommutingAux, h1None,
      cancelCommutingAux, htNone, cancelCommutingAux, hhNone]
  rw [cancelCommutingAux_repeatBellBlock_sr a0 a1 a2 h02 h12 (4 * n + 3)]
  simp [a0, a1, a2]

theorem cancelCommutingAll_stabRankWitnessFamily (n : Nat) :
    cancelCommutingAll (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  unfold cancelCommutingAll cancelCommutingAllGates stabRankWitnessFamily
  congr 1; dsimp only
  rw [repeatBellBlock_four_succ]
  have h1None : tryCancelCommAll (.h a1) [.h a0] = none := by
    simp [tryCancelCommAll, sameQGateAll, gatesCommute, h01]
  have htNone : tryCancelCommAll (.toffoli a0 a1 a2 h02 h12) [.h a1, .h a0] = none := by
    simp [tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches]
  have hhNone : tryCancelCommAll (.h a2) [.toffoli a0 a1 a2 h02 h12, .h a1, .h a0] = none := by
    simp [tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches]
  rw [cancelCommutingAllAux, tryCancelCommAll, cancelCommutingAllAux, h1None,
      cancelCommutingAllAux, htNone, cancelCommutingAllAux, hhNone]
  rw [cancelCommutingAllAux_repeatBellBlock_sr a0 a1 a2 h02 h12 (4 * n + 3)]
  simp [a0, a1, a2]

private theorem elimHCNOTH_repeatBellBlock_sr {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, elimHCNOTH (repeatBellBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
      repeatBellBlock a0 a1 a2 h02 h12 k ++ [.x a2] := by
  intro k; induction k with
  | zero => simp [repeatBellBlock, elimHCNOTH]
  | succ k ih =>
    cases k with
    | zero => simp [repeatBellBlock, elimHCNOTH]
    | succ j =>
  cases j with
      | zero => simp [repeatBellBlock, elimHCNOTH, matchHCNOTH]
      | succ j' =>
        simp only [repeatBellBlock, List.cons_append] at ih ⊢
        simp only [elimHCNOTH, matchHCNOTH]
        exact congrArg _ (congrArg _ ih)

private theorem slideCancelHOut_repeatBellBlock_sr {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, slideCancelHOut a2 (repeatBellBlock a0 a1 a2 h02 h12 k ++ [.x a2]) =
      repeatBellBlock a0 a1 a2 h02 h12 k ++ [.x a2] := by
  intro k; induction k with
  | zero =>
    simp only [repeatBellBlock, List.nil_append]
    rw [slideCancelHOut]; congr 1; rw [slideCancelHOut]
  | succ k ih =>
    simp only [repeatBellBlock, List.cons_append]
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]
    cases k with
    | zero =>
      simp only [repeatBellBlock, List.nil_append] at ih ⊢
      have hs : splitFirstTouching a2 [.x a2] = some ([], .x a2, []) := by
        simp [splitFirstTouching, touchesGate]
      rw [hs]; dsimp only; exact congrArg _ ih
    | succ j =>
      simp only [repeatBellBlock, List.cons_append] at ih ⊢
      have hs : splitFirstTouching a2
          (.toffoli a0 a1 a2 h02 h12 :: .h a2 :: (repeatBellBlock a0 a1 a2 h02 h12 j ++ [.x a2])) =
          some ([], .toffoli a0 a1 a2 h02 h12,
            .h a2 :: (repeatBellBlock a0 a1 a2 h02 h12 j ++ [.x a2])) := by
        simp [splitFirstTouching, touchesGate]
      rw [hs]; dsimp only; exact congrArg _ ih

theorem reduceH_stabRankWitnessFamily (n : Nat) :
    reduceH (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  unfold reduceH stabRankWitnessFamily
  congr 1; dsimp only
  let tail := repeatBellBlock a0 a1 a2 h02 h12 (4 * (n + 1)) ++ [.x a2]
  have h4 : tail = .toffoli a0 a1 a2 h02 h12 :: .h a2 ::
      (repeatBellBlock a0 a1 a2 h02 h12 (4 * n + 3) ++ [.x a2]) := by
    dsimp only [tail]
    rw [show 4 * (n + 1) = 1 + (4 * n + 3) by omega, repeatBellBlock_add]
    simp [repeatBellBlock]
  have helim : elimHCNOTH ([.h a0, .h a1] ++ tail) = [.h a0, .h a1] ++ tail := by
    have ht : elimHCNOTH tail = tail := elimHCNOTH_repeatBellBlock_sr a0 a1 a2 h02 h12 (4 * (n + 1))
    have h5 : ∃ g5 g6 rest, repeatBellBlock a0 a1 a2 h02 h12 (4 * n + 3) ++ [.x a2] = g5 :: g6 :: rest := by
      rw [show 4 * n + 3 = (4 * n + 2) + 1 by omega]; exact ⟨_, _, _, rfl⟩
    obtain ⟨g5, g6, rest, h5⟩ := h5
    rw [h4, h5] at ht
    simp only [List.cons_append, List.nil_append]
    rw [h4, h5]
    simp only [elimHCNOTH, matchHCNOTH]
    exact congrArg _ (congrArg _ ht)
  have hslide : slideCancelHOut a2 ([.h a0, .h a1] ++ tail) = [.h a0, .h a1] ++ tail := by

    simp only [List.cons_append, List.nil_append]
    rw [slideCancelHOut]
    have hs0 : splitFirstTouching a0 (.h a1 :: tail) =
        some ([.h a1], .toffoli a0 a1 a2 h02 h12,
          .h a2 :: (repeatBellBlock a0 a1 a2 h02 h12 (4 * n + 3) ++ [.x a2])) := by
      rw [h4]; simp [splitFirstTouching, touchesGate, h01.symm]
    rw [hs0]; dsimp only; congr 1
    rw [slideCancelHOut]
    have hs1 : splitFirstTouching a1 tail =
        some ([], .toffoli a0 a1 a2 h02 h12,
          .h a2 :: (repeatBellBlock a0 a1 a2 h02 h12 (4 * n + 3) ++ [.x a2])) := by
      rw [h4]; simp [splitFirstTouching, touchesGate]
    rw [hs1]; dsimp only; congr 1
    exact slideCancelHOut_repeatBellBlock_sr a0 a1 a2 h02 h12 (4 * (n + 1))
  have hstrip : stripTrailing a2 ([.h a0, .h a1] ++ tail) = [.h a0, .h a1] ++ tail := by
    unfold stripTrailing; dsimp [tail]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.append_assoc, dropLeadingNe, QGate.target, beq_self_eq_true, ↓reduceIte,
      List.reverse_reverse]
  change stripTrailing a2 (slideCancelHOut a2 (elimHCNOTH _)) = _
  rw [show ([.h a0, .h a1] ++ repeatBellBlock a0 a1 a2 h02 h12 (4 * (n + 1)) ++ [.x a2]) =
      [.h a0, .h a1] ++ tail by simp [tail]]
  rw [helim, hslide, hstrip]

private theorem pruneBackwardConeAux_repeatBellBlock_sr {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) (live : Fin m → Bool)
    (hTail : pruneBackwardConeAux tail (fun q => decide (q = a2)) = (tail, live))
    (hl0 : live a0 = true) (hl1 : live a1 = true) (hl2 : live a2 = true) :
    ∀ k, pruneBackwardConeAux (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail) (fun q => decide (q = a2)) =
      (repeatBellBlock a0 a1 a2 h02 h12 k ++ tail, live) := by
  have haddH : addTouched (.h a2) live = live := by
    funext w; unfold addTouched; by_cases h : w = a2 <;> simp [h, gateTouches, hl2]
  have haddT : addTouched (.toffoli a0 a1 a2 h02 h12) live = live := by
    funext w; unfold addTouched
    by_cases h0 : w = a0; · subst h0; simp [gateTouches, hl0]
    by_cases h1 : w = a1; · subst h1; simp [gateTouches, hl1]
    by_cases h2 : w = a2; · subst h2; simp [gateTouches, hl2]
    simp [gateTouches, h0, h1, h2]
  intro k; induction k with
  | zero => exact hTail
  | succ k ih =>
    simp only [repeatBellBlock, List.cons_append, pruneBackwardConeAux, ih]
    simp only [gateTouchesLive, hl0, hl1, hl2, Bool.or_self, ↓reduceIte, haddH, haddT]

theorem pruneBackwardCone_stabRankWitnessFamily (n : Nat) :
    pruneBackwardCone (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne_sr (by omega) (by omega) (by omega)
  unfold pruneBackwardCone pruneBackwardConeGates stabRankWitnessFamily
  congr 1; dsimp only
  let live0 : Fin (n + 3) → Bool := fun q => decide (q = a2)
  have haddX0 : addTouched (.x a2) live0 = live0 := by
    funext w; unfold addTouched live0; by_cases h : w = a2 <;> simp [h, gateTouches]
  have haddH0 : addTouched (.h a2) live0 = live0 := by
    funext w; unfold addTouched live0; by_cases h : w = a2 <;> simp [h, gateTouches]
  let live3 := addTouched (.toffoli a0 a1 a2 h02 h12) live0
  have hTail : pruneBackwardConeAux [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] live0 =
      ([.toffoli a0 a1 a2 h02 h12, .h a2, .x a2], live3) := by
    simp [pruneBackwardConeAux, gateTouchesLive, live0, haddX0, haddH0, live3]
  have hl0 : live3 a0 = true := by simp [live3, addTouched, gateTouches]
  have hl1 : live3 a1 = true := by simp [live3, addTouched, gateTouches]
  have hl2 : live3 a2 = true := by simp [live3, addTouched, gateTouches]
  have hadd0 : addTouched (.h a0) live3 = live3 := by
    funext w; unfold addTouched; by_cases h : w = a0 <;> simp [h, gateTouches, hl0]
  have hadd1 : addTouched (.h a1) live3 = live3 := by
    funext w; unfold addTouched; by_cases h : w = a1 <;> simp [h, gateTouches, hl1]
  have hBlock := pruneBackwardConeAux_repeatBellBlock_sr a0 a1 a2 h02 h12
    [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] live3 hTail hl0 hl1 hl2 (4 * n + 3)
  have hrew : [.h a0, .h a1] ++ repeatBellBlock a0 a1 a2 h02 h12 (4 * (n + 1)) ++ [.x a2] =
      .h a0 :: .h a1 :: (repeatBellBlock a0 a1 a2 h02 h12 (4 * n + 3) ++
        [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) := by
    rw [show 4 * (n + 1) = (4 * n + 3) + 1 by omega, repeatBellBlock_add]
    simp [repeatBellBlock, List.append_assoc]
  rw [hrew]
  have hAll : pruneBackwardConeAux (.h a0 :: .h a1 ::
      (repeatBellBlock a0 a1 a2 h02 h12 (4 * n + 3) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2])) live0 =
      (.h a0 :: .h a1 ::
        (repeatBellBlock a0 a1 a2 h02 h12 (4 * n + 3) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]), live3) := by
    rw [pruneBackwardConeAux, pruneBackwardConeAux, hBlock]
    simp only [gateTouchesLive, hl0, hl1, ↓reduceIte, hadd0, hadd1]
  exact congrArg Prod.fst hAll

theorem normalizeConeH_stabRankWitnessFamily (n : Nat) :
    normalizeConeH (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  unfold normalizeConeH
  rw [reduceH_stabRankWitnessFamily, pruneBackwardCone_stabRankWitnessFamily]

theorem normalizeConeHT_stabRankWitnessFamily (n : Nat) :
    normalizeConeHT (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  unfold normalizeConeHT reduceHT
  have h1 : ({ ancillas := (stabRankWitnessFamily n).ancillas
               gates := cancelAdjT (elimZeroCtrl (initZeroMask n (stabRankWitnessFamily n).ancillas)
                 (stabRankWitnessFamily n).gates)
               output := (stabRankWitnessFamily n).output } : QuantumCircuit n) =
             stabRankWitnessFamily n := by
    have he := elimZeroCtrl_stabRankWitnessFamily n
    have hc := cancelAdjT_stabRankWitnessFamily n
    change ({ ancillas := 3,
              gates := cancelAdjT (elimZeroCtrl (initZeroMask n 3) (stabRankWitnessFamily n).gates),
              output := ⟨2, by omega⟩ } : QuantumCircuit n) =
           { ancillas := 3, gates := (stabRankWitnessFamily n).gates, output := ⟨2, by omega⟩ }
    congr 1; rw [he]; exact hc
  rw [h1, reduceH_stabRankWitnessFamily, pruneBackwardCone_stabRankWitnessFamily]

theorem normalizeConeBasisHT_stabRankWitnessFamily (n : Nat) :
    normalizeConeBasisHT (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  unfold normalizeConeBasisHT reduceBasisHT
  have hpb : (propBasis (stabRankWitnessFamily n)).gates = (stabRankWitnessFamily n).gates := by
    have h := propBasis_stabRankWitnessFamily n
    exact eq_of_heq (by
      have haux : ∀ (c1 c2 : QuantumCircuit n), c1 = c2 → c1.gates ≍ c2.gates := by
        intro c1 c2 heq; subst heq; exact HEq.rfl
      exact haux _ _ h)
  have h1 : ({ ancillas := (stabRankWitnessFamily n).ancillas
               gates := cancelAdjT (propBasis (stabRankWitnessFamily n)).gates
               output := (stabRankWitnessFamily n).output } : QuantumCircuit n) =
             stabRankWitnessFamily n := by
    change ({ ancillas := 3,
              gates := cancelAdjT (propBasis (stabRankWitnessFamily n)).gates,
              output := ⟨2, by omega⟩ } : QuantumCircuit n) =
           { ancillas := 3, gates := (stabRankWitnessFamily n).gates, output := ⟨2, by omega⟩ }
    congr 1; rw [hpb]; exact cancelAdjT_stabRankWitnessFamily n
  rw [h1, reduceH_stabRankWitnessFamily, pruneBackwardCone_stabRankWitnessFamily]

theorem normalizeConeCommute_stabRankWitnessFamily (n : Nat) :
    normalizeConeCommute (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  unfold normalizeConeCommute reduceCommuteBasisHT
  rw [propBasis_stabRankWitnessFamily, cancelCommuting_stabRankWitnessFamily,
      reduceH_stabRankWitnessFamily, pruneBackwardCone_stabRankWitnessFamily]

theorem normalizeConeCascade_stabRankWitnessFamily (n : Nat) :
    normalizeConeCascade (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  unfold normalizeConeCascade reduceCascade
  rw [propBasis_stabRankWitnessFamily, cancelCommutingAll_stabRankWitnessFamily,
      propBasis_stabRankWitnessFamily, cancelCommutingAll_stabRankWitnessFamily,
      reduceH_stabRankWitnessFamily, pruneBackwardCone_stabRankWitnessFamily]

theorem normalizeConePlus_stabRankWitnessFamily (n : Nat) :
    normalizeConePlus (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  unfold normalizeConePlus reducePlusCascade
  rw [propPlus_stabRankWitnessFamily, cancelCommutingAll_stabRankWitnessFamily,
      propPlus_stabRankWitnessFamily, cancelCommutingAll_stabRankWitnessFamily,
      reduceH_stabRankWitnessFamily, pruneBackwardCone_stabRankWitnessFamily]

theorem normalizeConeZX_stabRankWitnessFamily (n : Nat) :
    normalizeConeZX (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  unfold normalizeConeZX reduceZXCascade
  rw [propZX_stabRankWitnessFamily, cancelCommutingAll_stabRankWitnessFamily,
      propZX_stabRankWitnessFamily, cancelCommutingAll_stabRankWitnessFamily,
      reduceH_stabRankWitnessFamily, pruneBackwardCone_stabRankWitnessFamily]

/-- **ALL EIGHT prior normalizers** — including `normalizeConeTableau` — leave
`stabRankWitnessFamily n` 100% unchanged! -/
theorem normalizeConeTableau_stabRankWitnessFamily (n : Nat) :
    normalizeConeTableau (stabRankWitnessFamily n) = stabRankWitnessFamily n := by
  unfold normalizeConeTableau
  rw [tableauElim_stabRankWitnessFamily, normalizeConeZX_stabRankWitnessFamily]


/-! ### P-Uniformity of `stabRankWitnessFamily` -/

private theorem encodeQuantumGates_append_sr {m : Nat} (l1 l2 : List (QGate m)) :
    encodeQuantumGates (l1 ++ l2) = encodeQuantumGates l1 ++ encodeQuantumGates l2 := by
  induction l1 with
  | nil => simp [encodeQuantumGates]
  | cons g rest ih => simp [encodeQuantumGates, ih, List.append_assoc]

open RM in
theorem stabRankWitnessFamily_pUniform : PUniformQuantum stabRankWitnessFamily := by
  let emitConst : Nat → Stmt NR := fun v =>
    .seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))
  let emitH : Nat → Stmt NR := fun w =>
    .seq (.emit .gH) (.seq (emitConst w) (.emit .sep))
  let emitX : Nat → Stmt NR := fun w =>
    .seq (.emit .gX) (.seq (emitConst w) (.emit .sep))
  let emitT012 : Stmt NR :=
    .seq (.emit .gToffoli)
      (.seq (emitConst 0) (.seq (.emit .sep)
        (.seq (emitConst 1) (.seq (.emit .sep)
          (.seq (emitConst 2) (.emit .sep))))))
  let emitBlock : Stmt NR := .seq emitT012 (emitH 2)
  let emit4Blocks : Stmt NR := .seq (.seq emitBlock emitBlock) (.seq emitBlock emitBlock)
  let prog : Stmt NR :=
    .seq (emitConst 3) (.seq (.emit .sep)
      (.seq (emitConst 2) (.seq (.emit .sep)
        (.seq (emitH 0) (.seq (emitH 1)
          (.seq emit4Blocks
            (.seq (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) emit4Blocks))
              (emitX 2))))))))
  have hEmitConst : ∀ (v : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 → v ≤ 10 →
      Runs (k := NR) [] (emitConst v) ρ p ρ p (cb 10 350 2) (encodeNat v) := by
    intro v ρ p hc htmp hv
    have r1 := setE_spec (w := []) 10 rCTmp (by decide) (.const v)
      ⟨fun r hr => by simp [Ex.regs] at hr, by simp [Ex.need]⟩
      ρ p hc (by simp [Ex.AllLe, hv]) (by omega)
    let ρ1 := setR ρ rCTmp v
    have hc1 : Clean ρ1 := hc.setR rCTmp (by decide) v
    have r2 := emitN_spec (w := []) 10 rCTmp (by decide) (by decide) ρ1 p
      (hc1 rEy (by decide)) (hc1 rEq (by decide)) (hc1 rEb (by decide)) (hc1 rEt (by decide))
      (by simp [ρ1, hv])
    have r3 := clear_spec (w := []) rCTmp ρ1 p
    have hclr : setR ρ1 rCTmp 0 = ρ := by
      simp only [ρ1, setR_setR]; exact setR_of_eq ρ rCTmp 0 htmp
    rw [hclr] at r3
    have hall := r1.seq (r2.seq r3)
    have hOut : [] ++ (encodeNat (ρ1 rCTmp) ++ []) = encodeNat v := by simp [ρ1]
    rw [hOut] at hall
    exact hall.mono (by unfold cb; simp only [Ex.cc, Ex.dd, ρ1, setR_same, Nat.zero_max, Nat.pow_one]; omega)
  have hEmitH : ∀ (n w : Nat) (hw : w < n + 3) (hw10 : w ≤ 10) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] (emitH w) ρ p ρ p (cb 10 400 2)
        (encodeQuantumGate (.h ⟨w, hw⟩ : QGate (n + 3))) := by
    intro n w hw hw10 ρ p hc htmp
    have hall := (Runs.emit (k := NR) (w := []) .gH ρ p).seq
      ((hEmitConst w ρ p hc htmp hw10).seq (Runs.emit .sep ρ p))
    have hout : [.gH] ++ (encodeNat w ++ [.sep]) = encodeQuantumGate (.h ⟨w, hw⟩ : QGate (n + 3)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall; exact hall.mono (by unfold cb; omega)
  have hEmitX : ∀ (n w : Nat) (hw : w < n + 3) (hw10 : w ≤ 10) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] (emitX w) ρ p ρ p (cb 10 400 2)
        (encodeQuantumGate (.x ⟨w, hw⟩ : QGate (n + 3))) := by
    intro n w hw hw10 ρ p hc htmp
    have hall := (Runs.emit (k := NR) (w := []) .gX ρ p).seq
      ((hEmitConst w ρ p hc htmp hw10).seq (Runs.emit .sep ρ p))
    have hout : [.gX] ++ (encodeNat w ++ [.sep]) = encodeQuantumGate (.x ⟨w, hw⟩ : QGate (n + 3)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall; exact hall.mono (by unfold cb; omega)
  have hEmitT : ∀ (n : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] emitT012 ρ p ρ p (cb 10 1200 2)
        (encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)) : QGate (n + 3))) := by
    intro n ρ p hc htmp
    have hall := (Runs.emit (k := NR) (w := []) .gToffoli ρ p).seq
      ((hEmitConst 0 ρ p hc htmp (by omega)).seq
        ((Runs.emit .sep ρ p).seq
          ((hEmitConst 1 ρ p hc htmp (by omega)).seq
            ((Runs.emit .sep ρ p).seq
              ((hEmitConst 2 ρ p hc htmp (by omega)).seq (Runs.emit .sep ρ p))))))
    have hout : [.gToffoli] ++ (encodeNat 0 ++ ([.sep] ++ (encodeNat 1 ++ ([.sep] ++ (encodeNat 2 ++ [.sep]))))) =
        encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)) : QGate (n + 3)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall; exact hall.mono (by unfold cb; omega)
  have hEmitBlock : ∀ (n : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] emitBlock ρ p ρ p (cb 10 1700 2)
        (encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)),
          .h ⟨2, by omega⟩]) := by
    intro n ρ p hc htmp
    have hall := (hEmitT n ρ p hc htmp).seq (hEmitH n 2 (by omega) (by omega) ρ p hc htmp)
    have hout : encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)) : QGate (n + 3)) ++
        encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) =
        encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)),
          .h ⟨2, by omega⟩] := by simp [encodeQuantumGates]
    rw [hout] at hall; exact hall.mono (by unfold cb; omega)
  have hEmit4Blocks : ∀ (n : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] emit4Blocks ρ p ρ p (cb 10 7000 2)
        (encodeQuantumGates (m := n + 3) (repeatBellBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)) 4)) := by
    intro n ρ p hc htmp
    have r2 := (hEmitBlock n ρ p hc htmp).seq (hEmitBlock n ρ p hc htmp)
    have r4 := r2.seq r2
    have hout :
        (encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)), .h ⟨2, by omega⟩] ++
          encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)), .h ⟨2, by omega⟩]) ++
        (encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)), .h ⟨2, by omega⟩] ++
          encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)), .h ⟨2, by omega⟩]) =
        encodeQuantumGates (m := n + 3) (repeatBellBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)) 4) := by
      simp [repeatBellBlock, encodeQuantumGates, List.append_assoc]
    rw [hout] at r4; exact r4.mono (by unfold cb; omega)
  have hLoop : ∀ (n k : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 → ρ (0 : Rg) = k →
      Runs (k := NR) [] (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) emit4Blocks))
        ρ p (setR ρ (0 : Rg) 0) p (k * (cb 10 7100 2) + 2)
        (encodeQuantumGates (m := n + 3) (repeatBellBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)) (4 * k))) := by
    intro n k; induction k with
    | zero =>
      intro ρ p _ _ h0
      have hEq : setR ρ (0 : Rg) 0 = ρ := setR_of_eq ρ (0 : Rg) 0 h0
      rw [hEq]; simp [repeatBellBlock, encodeQuantumGates]
      exact ⟨2, Nat.le_refl _, .whileZ h0⟩
    | succ k ih =>
      intro ρ p hc htmp hk
      have hNZ : ρ (0 : Rg) ≠ 0 := by omega
      have rDec := Runs.dec (w := []) (0 : Rg) ρ p
      let ρ1 := setR ρ (0 : Rg) k
      have hDecEq : setR ρ (0 : Rg) (ρ (0 : Rg) - 1) = ρ1 := by simp [ρ1, hk]
      rw [hDecEq] at rDec
      have hc1 : Clean ρ1 := hc.setR (0 : Rg) (by decide) k
      have htmp1 : ρ1 rCTmp = 0 := by dsimp [ρ1]; rw [setR_other _ _ (by decide)]; exact htmp
      have rBody := rDec.seq (hEmit4Blocks n ρ1 p hc1 htmp1)
      have rRest := ih ρ1 p hc1 htmp1 (by simp [ρ1])
      have hSet0 : setR ρ1 (0 : Rg) 0 = setR ρ (0 : Rg) 0 := by simp [ρ1]
      rw [hSet0] at rRest
      obtain ⟨c1, hc1', he1⟩ := rBody
      obtain ⟨c2, hc2', he2⟩ := rRest
      have hOut : ([] ++ encodeQuantumGates (m := n + 3) (repeatBellBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)) 4)) ++
          encodeQuantumGates (m := n + 3) (repeatBellBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)) (4 * k)) =
          encodeQuantumGates (m := n + 3) (repeatBellBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)) (4 * (k + 1))) := by
        rw [List.nil_append, ← encodeQuantumGates_append_sr, ← repeatBellBlock_add,
            show 4 + 4 * k = 4 * (k + 1) by omega]
      refine Runs.out (⟨c1 + c2 + 4, ?_, .whileS hNZ he1 he2⟩ : Runs _ _ _ _ _ _ ((k + 1) * cb 10 7100 2 + 2) _) hOut
      rw [Nat.succ_mul]; unfold cb at hc1' hc2' ⊢; omega
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hcost : PolyBounded (fun n => n * cb 10 7100 2 + cb 10 12000 2) :=
    PolyBounded.add
      (PolyBounded.mul hn (PolyBounded.const (cb 10 7100 2)))
      (PolyBounded.const (cb 10 12000 2))
  unfold PUniformQuantum
  refine polyTime_compose polyTimeComputable_nil prog
    (fun n => encodeQuantumCircuit (stabRankWitnessFamily n))
    (fun n => n * cb 10 7100 2 + cb 10 12000 2) hcost ?_
  intro n
  let ρ0 := regs0 NR n
  have hc0 : Clean ρ0 := fun s hs => by
    simp only [ρ0, regs0]
    split
    · rename_i h; have : s = ⟨0, by decide⟩ := Fin.ext h; subst this; simp [scratch] at hs
    · rfl
  have htmp0 : ρ0 rCTmp = 0 := by simp [ρ0, regs0]
  have hN0 : ρ0 (0 : Rg) = n := rfl
  let ρ1 := setR ρ0 (0 : Rg) 0
  have hc1 : Clean ρ1 := hc0.setR (0 : Rg) (by decide) 0
  have htmp1 : ρ1 rCTmp = 0 := by dsimp [ρ1]; rw [setR_other _ _ (by decide)]; exact htmp0
  have rAll :=
    (hEmitConst 3 ρ0 0 hc0 htmp0 (by omega)).seq
      ((Runs.emit .sep ρ0 0).seq
        ((hEmitConst 2 ρ0 0 hc0 htmp0 (by omega)).seq
          ((Runs.emit .sep ρ0 0).seq
            ((hEmitH n 0 (by omega) (by omega) ρ0 0 hc0 htmp0).seq
              ((hEmitH n 1 (by omega) (by omega) ρ0 0 hc0 htmp0).seq
                ((hEmit4Blocks n ρ0 0 hc0 htmp0).seq
                  ((hLoop n n ρ0 0 hc0 htmp0 hN0).seq
                    (hEmitX n 2 (by omega) (by omega) ρ1 0 hc1 htmp1))))))))
  have hOutEq :
      encodeNat 3 ++ ([.sep] ++ (encodeNat 2 ++ ([.sep] ++
        (encodeQuantumGate (.h ⟨0, by omega⟩ : QGate (n + 3)) ++
          (encodeQuantumGate (.h ⟨1, by omega⟩ : QGate (n + 3)) ++
            (encodeQuantumGates (m := n + 3) (repeatBellBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
                (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)) 4) ++
              (encodeQuantumGates (m := n + 3) (repeatBellBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
                  (fin3_ne_sr (by omega) (by omega) (by omega)) (fin3_ne_sr (by omega) (by omega) (by omega)) (4 * n)) ++
                encodeQuantumGate (.x ⟨2, by omega⟩ : QGate (n + 3))))))))) =
      encodeQuantumCircuit (stabRankWitnessFamily n) := by
    unfold encodeQuantumCircuit stabRankWitnessFamily; dsimp only
    rw [encodeQuantumGates_append_sr, encodeQuantumGates_append_sr,
        show 4 * (n + 1) = 4 + 4 * n by omega, repeatBellBlock_add, encodeQuantumGates_append_sr]
    simp [encodeHeader, encodeQuantumGates, List.append_assoc]
  rw [hOutEq] at rAll
  obtain ⟨c, hc, he⟩ := rAll
  refine ⟨ρ1, 0, c, ?_, he⟩
  have hcb : cb 10 350 2 + (1 + (cb 10 350 2 + (1 + (cb 10 400 2 + (cb 10 400 2 +
      (cb 10 7000 2 + (2 + cb 10 400 2))))))) ≤ cb 10 12000 2 := by unfold cb; omega
  omega


/-! ## 4. P-Uniform `RM.Stmt NR` Emitter for `compileStabSplit`

We reuse the exact `RM.Stmt NR` (`NR = 63`) framework and proved Clifford/branch macros from
`LogToffoliUniform` (`ltHeader`, `ltStepX`, `ltStepC`, `ltStepH`, `ltDot`, `ltNox`, `ltCells`,
`ltOutStage`, `halve`, `scan`, `pow2`, `CliffordUniform.skipHdr`).
The only new subroutines are:
- `srCheckSplit`: checks `isSafeSplitWire c w && isToffoliControl w c.gates` in a single `scan`.
- `srCountSplit` & `srSetup`: counts `Ss c = (safeSplitWires c).length` and sets up `SRG c`.
- `srFetchGate`: fetches gate `c.gates[rem]` into `(srTag, srA1, srA2, srA3)` so subsequent
  wire queries can `.rewind` and `scan` with zero tape-head conflict.
- `srQueryWire`: computes `(isSplit, val, afterH)` for wire `w` at gate index `rem` in branch `k`.
- `srBack` & `srBranchBody` & `stabSplitEmitter`: emits `encodeClassicalCircuit (compileStabSplit c)`! -/

section StabSplitEmitter

open RM CliffordUniform LogToffoliUniform

abbrev srTag     : Rg := 40
abbrev srA1      : Rg := 41
abbrev srA2      : Rg := 42
abbrev srA3      : Rg := 43
abbrev srIsSplit : Rg := 60
abbrev srVal     : Rg := 61
abbrev srAfterH  : Rg := 62
abbrev srIdx     : Rg := 63

/-- Global layout register file `SRG c` for `compileStabSplit c`. -/
def SRG {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR
    (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Ss c)) rM (Ms c)) rK (Vs c))
    rR (Rs c)) rV (Vs c)) rNN (Ns c)) rQ (Qs c)) rX0 1) rXE (XEs c))
    rOC (OUTs c)) rA (As c)) rW (Ws c)

theorem SRG_val {n : Nat} (c : QuantumCircuit n) (r : Rg) : SRG c r =
    if r = rW then Ws c else if r = rA then As c else if r = rOC then OUTs c
    else if r = rXE then XEs c else if r = rX0 then 1 else if r = rQ then Qs c
    else if r = rNN then Ns c else if r = rV then Vs c else if r = rR then Rs c
    else if r = rK then Vs c else if r = rM then Ms c else if r = rH then Ss c
    else if r = rOQ then c.output.val else if r = rANC then c.ancillas
    else init0 n r := by
  simp only [SRG, setR]

@[simp] theorem SRG_N   {n : Nat} (c : QuantumCircuit n) : SRG c rN   = n := by simp (config := {decide := true}) [SRG_val, init0]
@[simp] theorem SRG_ANC {n : Nat} (c : QuantumCircuit n) : SRG c rANC = c.ancillas := by simp (config := {decide := true}) [SRG_val]
@[simp] theorem SRG_OQ  {n : Nat} (c : QuantumCircuit n) : SRG c rOQ  = c.output.val := by simp (config := {decide := true}) [SRG_val]
@[simp] theorem SRG_H   {n : Nat} (c : QuantumCircuit n) : SRG c rH   = Ss c := by simp (config := {decide := true}) [SRG_val]
@[simp] theorem SRG_M   {n : Nat} (c : QuantumCircuit n) : SRG c rM   = Ms c := by simp (config := {decide := true}) [SRG_val]
@[simp] theorem SRG_K   {n : Nat} (c : QuantumCircuit n) : SRG c rK   = Vs c := by simp (config := {decide := true}) [SRG_val]
@[simp] theorem SRG_R   {n : Nat} (c : QuantumCircuit n) : SRG c rR   = Rs c := by simp (config := {decide := true}) [SRG_val]
@[simp] theorem SRG_V   {n : Nat} (c : QuantumCircuit n) : SRG c rV   = Vs c := by simp (config := {decide := true}) [SRG_val]
@[simp] theorem SRG_NN  {n : Nat} (c : QuantumCircuit n) : SRG c rNN  = Ns c := by simp (config := {decide := true}) [SRG_val]
@[simp] theorem SRG_Q   {n : Nat} (c : QuantumCircuit n) : SRG c rQ   = Qs c := by simp (config := {decide := true}) [SRG_val]
@[simp] theorem SRG_X0  {n : Nat} (c : QuantumCircuit n) : SRG c rX0  = 1 := by simp (config := {decide := true}) [SRG_val]
@[simp] theorem SRG_XE  {n : Nat} (c : QuantumCircuit n) : SRG c rXE  = XEs c := by simp (config := {decide := true}) [SRG_val]
@[simp] theorem SRG_OC  {n : Nat} (c : QuantumCircuit n) : SRG c rOC  = OUTs c := by simp (config := {decide := true}) [SRG_val]
@[simp] theorem SRG_A   {n : Nat} (c : QuantumCircuit n) : SRG c rA   = As c := by simp (config := {decide := true}) [SRG_val]
@[simp] theorem SRG_W   {n : Nat} (c : QuantumCircuit n) : SRG c rW   = Ws c := by simp (config := {decide := true}) [SRG_val]

theorem SRG_hi {n : Nat} (c : QuantumCircuit n) (r : Rg) (h : 15 ≤ r.val) : SRG c r = 0 := by
  rw [SRG_val]
  have : ∀ s : Rg, s.val < 15 → r ≠ s := fun s hs e => by rw [e] at h; omega
  simp only [this rW (by decide), this rA (by decide), this rOC (by decide), this rXE (by decide),
    this rX0 (by decide), this rQ (by decide), this rNN (by decide), this rV (by decide),
    this rR (by decide), this rK (by decide), this rM (by decide), this rH (by decide),
    this rOQ (by decide), this rANC (by decide), ↓reduceIte, init0]
  have : r.val ≠ 0 := by omega
  simp [this]

theorem SRG_clean {n : Nat} (c : QuantumCircuit n) : Clean (SRG c) :=
  fun s hs => SRG_hi c s (by revert s; decide)

theorem sr_bounds {n : Nat} (c : QuantumCircuit n) :
    1 ≤ Vs c ∧ Ms c ≤ As c ∧ Vs c ≤ As c ∧ Ss c ≤ Ms c ∧ Ss c ≤ Vs c ∧
    Rs c ≤ As c ∧ Ns c ≤ As c ∧ Qs c ≤ As c ∧ XEs c ≤ As c ∧ OUTs c ≤ As c := by
  have hV : 1 ≤ Vs c := Nat.two_pow_pos _
  have hSV : Ss c ≤ Vs c := Nat.le_of_lt Nat.lt_two_pow_self
  have hSM : Ss c ≤ Ms c := by
    unfold Ss Ms safeSplitWires
    calc (List.filter _ (List.finRange (n + c.ancillas))).length
        ≤ (List.finRange (n + c.ancillas)).length := List.length_filter_le _ _
      _ = n + c.ancillas := List.length_finRange
  have hQA : Qs c ≤ As c := by
    have h1 : Qs c ≤ Vs c * Qs c := Nat.le_mul_of_pos_left _ hV
    unfold As OUTs XEs; omega
  have hRA : Rs c ≤ As c := by unfold Qs at hQA; omega
  have hNA : Ns c ≤ As c := by unfold Qs at hQA; omega
  have hMA : Ms c ≤ As c := by unfold Rs at hRA; omega
  refine ⟨hV, hMA, ?_, hSM, hSV, hRA, hNA, hQA, ?_, ?_⟩
  · unfold As OUTs XEs Ns; omega
  · unfold As OUTs; omega
  · unfold As; omega

/-! ### 4.1 Checking `w ∈ safeSplitWires c` (`srCheckSplit`) and Layout Setup (`srSetup`) -/

/-- Expression `|a - b|` (0 iff `a = b`). -/
def eDiffReg (a b : Rg) : Ex NR := .add (.sub (.reg a) (.reg b)) (.sub (.reg b) (.reg a))

theorem eDiffReg_ok (a b : Rg) (ha : a ∉ scratch) (hb : b ∉ scratch) :
    Good (eDiffReg a b) := by
  refine ⟨fun r hr => ?_, by simp [eDiffReg, Ex.need]⟩
  simp only [eDiffReg, Ex.regs, List.mem_append, List.mem_singleton] at hr
  rcases hr with (rfl | rfl) | (rfl | rfl) <;> assumption

theorem eDiffReg_eval (a b : Rg) (ρ : Regs NR) :
    (eDiffReg a b).eval ρ = 0 ↔ ρ a = ρ b := by
  simp only [eDiffReg, Ex.eval]; omega

/-- Scan step for `srCheckSplit rWire`: given wire `w = ρ rWire`, accumulates:
- `rJ`  += 1 on `.h t` when `t = w`
- `rPW` += 1 on `.x t` / `.cnot _ t` / `.toffoli _ _ t` when `t = w`
- `rKK` += 1 on `.toffoli c1 c2 _` when `c1 = w ∨ c2 = w` -/
def srCheckScan (rWire : Rg) : Stmt NR :=
  scan
    (ifE (eDiffReg rG3 rWire) (.inc rPW) .skip)
    (ifE (eDiffReg rG3 rWire) (.inc rPW) .skip)
    (.seq (ifE (eDiffReg rG3 rWire) (.inc rPW) .skip)
      (.seq (ifE (eDiffReg rG1 rWire) (.inc rKK) .skip)
        (ifE (eDiffReg rG2 rWire) (.inc rKK) .skip)))
    (ifE (eDiffReg rG3 rWire) (.inc rJ) .skip)

/-- Skip the 2-number quantum circuit header using `rFL` (never touches `rC1`/`rC2`/`rC3`). -/
def srSkipHdr : Stmt NR :=
  .seq (readN rFL) (.seq (clear rFL) (.seq (readN rFL) (clear rFL)))

/-- Checks `isSafeSplitWire c w && isToffoliControl w c.gates` for `w = ρ rWire`,
writing `0` or `1` into `srIsSplit` (which must start at `0`), leaving `rJ, rPW, rKK` at `0`. -/
def srCheckSplit (rWire : Rg) : Stmt NR :=
  .seq .rewind
    (.seq srSkipHdr
      (.seq (srCheckScan rWire)
        (.seq
          (ifE (.sub (.reg rANC) (.reg rWire)) .skip
            (ifE (eDiffReg rWire rOQ) .skip
              (ifE (.add (.sub (.reg rJ) (.const 1)) (.sub (.const 1) (.reg rJ)))
                (ifE (.reg rPW)
                  (ifE (.reg rKK) .skip (.inc srIsSplit))
                  .skip)
                .skip)))
          (.seq (clear rJ) (.seq (clear rPW) (clear rKK))))))

/-- State triple `(hCnt, tgtCnt, ctrlCnt)` accumulated by `srCheckScan`. -/
def nxChk {m : Nat} (w : Fin m) : QGate m → Nat × Nat × Nat → Nat × Nat × Nat
  | .x t, (h, p, k) => (h, if t = w then p + 1 else p, k)
  | .cnot _ t _, (h, p, k) => (h, if t = w then p + 1 else p, k)
  | .toffoli c1 c2 t _ _, (h, p, k) =>
    (h, if t = w then p + 1 else p,
      (if c1 = w then 1 else 0) + (if c2 = w then 1 else 0) + k)
  | .h t, (h, p, k) => (if t = w then h + 1 else h, p, k)

private theorem scanFold_nxChk {m : Nat} (w : Fin m) :
    ∀ (gs : List (QGate m)) (h p k : Nat),
      let r := scanFold (nxChk w) gs (h, p, k)
      r.1 = h + hCountOn w gs ∧
      (r.2.1 = 0 ↔ p = 0 ∧ gs.all (fun g => !gateTargetsZ w g) = true) ∧
      (r.2.2 ≠ 0 ↔ k ≠ 0 ∨ isToffoliControl w gs = true) ∧
      r.1 ≤ h + gs.length ∧ r.2.1 ≤ p + gs.length ∧ r.2.2 ≤ k + 2 * gs.length := by
  intro gs; induction gs with
  | nil =>
    intro h p k
    simp [scanFold, hCountOn, isToffoliControl]
  | cons g rest ih =>
    intro h p k
    cases g with
    | x t =>
      have ⟨h1, h2, h3, b1, b2, b3⟩ := ih h (if t = w then p + 1 else p) k
      simp only [scanFold, nxChk, hCountOn, List.all_cons, isToffoliControl, List.any_cons,
        List.length_cons, Bool.and_eq_true, Bool.not_eq_true', Bool.false_or]; rw [gateTargetsZ]
      by_cases htw : t = w
      · subst htw
        simp only [↓reduceIte, decide_true, Bool.true_eq_false, and_false, false_and] at h1 h2 h3 b1 b2 b3 ⊢
        exact ⟨h1, ⟨fun hz => by have := h2.mp hz; omega, fun hf => False.elim hf⟩, h3, by omega, by omega, by omega⟩
      · simp only [htw, ↓reduceIte, decide_false, true_and] at h1 h2 h3 b1 b2 b3 ⊢
        exact ⟨h1, h2, h3, by omega, by omega, by omega⟩
    | cnot c t _ =>
      have ⟨h1, h2, h3, b1, b2, b3⟩ := ih h (if t = w then p + 1 else p) k
      simp only [scanFold, nxChk, hCountOn, List.all_cons, isToffoliControl, List.any_cons,
        List.length_cons, Bool.and_eq_true, Bool.not_eq_true', Bool.false_or]; rw [gateTargetsZ]
      by_cases htw : t = w
      · subst htw
        simp only [↓reduceIte, decide_true, Bool.true_eq_false, and_false, false_and] at h1 h2 h3 b1 b2 b3 ⊢
        exact ⟨h1, ⟨fun hz => by have := h2.mp hz; omega, fun hf => False.elim hf⟩, h3, by omega, by omega, by omega⟩
      · simp only [htw, ↓reduceIte, decide_false, true_and] at h1 h2 h3 b1 b2 b3 ⊢
        exact ⟨h1, h2, h3, by omega, by omega, by omega⟩
    | toffoli c1 c2 t _ _ =>
      have ⟨h1, h2, h3, b1, b2, b3⟩ :=
        ih h (if t = w then p + 1 else p) ((if c1 = w then 1 else 0) + (if c2 = w then 1 else 0) + k)
      simp only [scanFold, nxChk, hCountOn, List.all_cons, isToffoliControl, List.any_cons,
        List.length_cons, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
        decide_eq_true_eq]; rw [gateTargetsZ]
      refine ⟨h1, ?_, ?_, by omega, ?_, ?_⟩
      · by_cases htw : t = w
        · subst htw
          simp only [↓reduceIte, decide_true, Bool.true_eq_false, and_false, false_and] at h2 ⊢
          exact ⟨fun hz => by have := h2.mp hz; omega, fun hf => False.elim hf⟩
        · simp only [htw, ↓reduceIte, decide_false, true_and] at h2 ⊢
          exact h2
      · rw [h3]
        by_cases h1w : c1 = w <;> by_cases h2w : c2 = w <;>
          simp only [h1w, h2w, ↓reduceIte, true_or, or_true, false_or, or_false]
        · exact ⟨fun _ => trivial, fun _ => Or.inl (by omega)⟩
        · exact ⟨fun _ => trivial, fun _ => Or.inl (by omega)⟩
        · exact ⟨fun _ => trivial, fun _ => Or.inl (by omega)⟩
        · simp only [Nat.zero_add]; rfl
      · by_cases htw : t = w <;> simp only [htw, ↓reduceIte] at b2 ⊢ <;> omega
      · by_cases h1w : c1 = w <;> by_cases h2w : c2 = w <;>
          simp only [h1w, h2w, ↓reduceIte] at b3 ⊢ <;> omega
    | h t =>
      have ⟨h1, h2, h3, b1, b2, b3⟩ := ih (if t = w then h + 1 else h) p k
      simp only [scanFold, nxChk, hCountOn, List.all_cons, isToffoliControl, List.any_cons,
        List.length_cons, Bool.false_or]; rw [gateTargetsZ]; simp only [Bool.not_false, Bool.true_and]
      by_cases htw : t = w
      · subst htw; simp only [↓reduceIte] at h1 h2 h3 b1 b2 b3 ⊢
        exact ⟨by omega, h2, h3, by omega, by omega, by omega⟩
      · simp only [htw, ↓reduceIte] at h1 h2 h3 b1 b2 b3 ⊢
        exact ⟨by omega, h2, h3, by omega, by omega, by omega⟩

private theorem srCheckScan_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n)
    (B : Nat) (rWire : Rg) (hwSc : rWire ∉ scratch)
    (hneFL : rWire ≠ rFL) (hneG1 : rWire ≠ rG1) (hneG2 : rWire ≠ rG2) (hneG3 : rWire ≠ rG3)
    (hneJ : rWire ≠ rJ) (hnePW : rWire ≠ rPW) (hneKK : rWire ≠ rKK)
    (σ : Regs NR) (hc : Clean σ)
    (hFL : σ rFL = 0) (hG1 : σ rG1 = 0) (hG2 : σ rG2 = 0) (hG3 : σ rG3 = 0)
    (hJ : σ rJ = 0) (hPW : σ rPW = 0) (hKK : σ rKK = 0)
    (wire : Fin (n + c.ancillas)) (hWire : σ rWire = wire.val)
    (pre : List OutSym) (hpre : w = pre ++ encodeQuantumGates c.gates)
    (hB : n + c.ancillas + 2 * c.gates.length + 10 ≤ B) :
    let res := scanFold (nxChk wire) c.gates (0, 0, 0)
    Runs w (srCheckScan rWire) σ pre.length
      (setR (setR (setR σ rJ res.1) rPW res.2.1) rKK res.2.2) w.length (cb B 6000 3) [] := by
  have hm : n + c.ancillas ≤ B := by omega
  have hlen : c.gates.length + 1 ≤ B := by omega
  have hOutNil : ∀ (gs : List (QGate (n + c.ancillas))) (st : Nat × Nat × Nat),
      scanOut (fun (_ : QGate (n + c.ancillas)) (_ : Nat × Nat × Nat) => ([] : List OutSym))
        (nxChk wire) gs st = [] := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons _ _ ih => intro _; rw [scanOut, ih]; rfl
  have hIncIf : ∀ (rA rDst : Rg) (haSc : rA ∉ scratch) (hdSc : rDst ∉ scratch)
      (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rA ≤ B → ρ rWire ≤ B →
      Runs w (ifE (eDiffReg rA rWire) (.inc rDst) .skip) ρ p
        (if ρ rA = ρ rWire then setR ρ rDst (ρ rDst + 1) else ρ) p (cb B 1600 2) [] := by
    intro rA rDst haSc hdSc ρ p hcρ hA hW
    have hok := eDiffReg_ok rA rWire haSc hwSc
    have hrun := ifE_spec (w := w) B (eDiffReg rA rWire) (.inc rDst) .skip ρ
      (if ρ rA = ρ rWire then setR ρ rDst (ρ rDst + 1) else ρ) p p 1 []
      (hcρ rCF (by decide)) hcρ.tz
      (fun r hr => by
        have hns := hok.1 r hr
        intro hm; exact hns (by
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hm
          · decide
          · exact tmps_sub r hm))
      hok.2 (by simp only [eDiffReg, Ex.AllLe, Ex.eval]; omega)
      (fun h0 => by
        have heq := (eDiffReg_eval rA rWire ρ).mp h0
        simp only [heq, ↓reduceIte]; exact Runs.inc rDst ρ p)
      (fun hne => by
        have hne' : ρ rA ≠ ρ rWire := fun heq => hne ((eDiffReg_eval rA rWire ρ).mpr heq)
        simp only [hne', ↓reduceIte]; exact (Runs.skip ρ p).mono (Nat.zero_le _))
    exact hrun.mono (by
      have h1 : (eDiffReg rA rWire).cc ≤ 1000 := by simp [eDiffReg, Ex.cc]
      have h2 : (eDiffReg rA rWire).dd ≤ 2 := by simp [eDiffReg, Ex.dd]
      have hc1 := cb_d (B := B) (c := (eDiffReg rA rWire).cc) h2
      have hc2 : cb B (eDiffReg rA rWire).cc 2 ≤ cb B 1000 2 := cb_c h1
      have hc3 : 6 * B + 6 + 1 ≤ cb B 10 2 := by
        have := cb_d (B := B) (c := 10) (show 1 ≤ 2 by decide)
        unfold cb at this ⊢; simp only [Nat.pow_one] at this; omega
      unfold cb at hc1 hc2 hc3 ⊢; omega)
  have h := scan_spec (w := w) B 5000 2 (by decide)
    (ifE (eDiffReg rG3 rWire) (.inc rPW) .skip)
    (ifE (eDiffReg rG3 rWire) (.inc rPW) .skip)
    (.seq (ifE (eDiffReg rG3 rWire) (.inc rPW) .skip)
      (.seq (ifE (eDiffReg rG1 rWire) (.inc rKK) .skip)
        (ifE (eDiffReg rG2 rWire) (.inc rKK) .skip)))
    (ifE (eDiffReg rG3 rWire) (.inc rJ) .skip)
    (fun st => setR (setR (setR σ rJ st.1) rPW st.2.1) rKK st.2.2)
    (nxChk wire) (fun _ _ => [])
    (fun st => ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
    (fun st => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other] <;> assumption)
    hm
    (fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ st t p _ => by
      let ρ := setR (setR (setR (setR (setR σ rJ st.1) rPW st.2.1) rKK st.2.2) rFL 1) rG3 t.val
      have hcρ : Clean ρ := ((((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hG3v : ρ rG3 = t.val := by simp only [ρ, setR_same]
      have hWv : ρ rWire = wire.val := by
        simp only [ρ, setR_other _ _ hneG3, setR_other _ _ hneFL,
          setR_other _ _ hneKK, setR_other _ _ hnePW, setR_other _ _ hneJ, hWire]
      have r := hIncIf rG3 rPW (by decide) (by decide) ρ p hcρ (by omega) (by omega)
      have hfin : (if ρ rG3 = ρ rWire then setR ρ rPW (ρ rPW + 1) else ρ) =
          setR (setR (setR (setR (setR σ rJ (nxChk wire (.x t) st).1)
            rPW (nxChk wire (.x t) st).2.1) rKK (nxChk wire (.x t) st).2.2) rFL 1) rG3 t.val := by
        rw [hG3v, hWv]
        have hPWv : ρ rPW = st.2.1 := by simp (disch := decide) only [ρ, setR_other, setR_same]
        by_cases htw : t = wire
        · subst htw; simp only [↓reduceIte, nxChk, hPWv]
          funext u; by_cases hu : u = rPW
          · subst hu; simp (disch := decide) only [ρ, setR_same, setR_other]
          · simp only [ρ, setR_other _ _ hu]
            by_cases hu3 : u = rG3; · subst hu3; simp only [setR_same]
            simp only [setR_other _ _ hu3]
            by_cases huF : u = rFL; · subst huF; simp only [setR_same]
            simp only [setR_other _ _ huF]
            by_cases huK : u = rKK; · subst huK; simp only [setR_same]
            simp only [setR_other _ _ huK, setR_other _ _ hu]
        · have hne : t.val ≠ wire.val := fun h => htw (Fin.ext h)
          simp only [hne, htw, ↓reduceIte, nxChk]; rfl
      rw [hfin] at r; exact r.mono (cb_c (c' := 5000) (by decide)))
    (fun _ st c1 t _ p _ => by
      let ρ := setR (setR (setR (setR (setR (setR σ rJ st.1) rPW st.2.1) rKK st.2.2) rFL 1) rG1 c1.val) rG3 t.val
      have hcρ : Clean ρ := (((((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hG3v : ρ rG3 = t.val := by simp only [ρ, setR_same]
      have hWv : ρ rWire = wire.val := by
        simp only [ρ, setR_other _ _ hneG3, setR_other _ _ hneG1, setR_other _ _ hneFL,
          setR_other _ _ hneKK, setR_other _ _ hnePW, setR_other _ _ hneJ, hWire]
      have r := hIncIf rG3 rPW (by decide) (by decide) ρ p hcρ (by omega) (by omega)
      have hfin : (if ρ rG3 = ρ rWire then setR ρ rPW (ρ rPW + 1) else ρ) =
          setR (setR (setR (setR (setR (setR σ rJ (nxChk wire (.cnot c1 t ‹_›) st).1)
            rPW (nxChk wire (.cnot c1 t ‹_›) st).2.1) rKK (nxChk wire (.cnot c1 t ‹_›) st).2.2) rFL 1) rG1 c1.val) rG3 t.val := by
        rw [hG3v, hWv]
        have hPWv : ρ rPW = st.2.1 := by simp (disch := decide) only [ρ, setR_other, setR_same]
        by_cases htw : t = wire
        · subst htw; simp only [↓reduceIte, nxChk, hPWv]
          funext u; by_cases hu : u = rPW
          · subst hu; simp (disch := decide) only [ρ, setR_same, setR_other]
          · simp only [ρ, setR_other _ _ hu]
            by_cases hu3 : u = rG3; · subst hu3; simp only [setR_same]
            simp only [setR_other _ _ hu3]
            by_cases hu1 : u = rG1; · subst hu1; simp only [setR_same]
            simp only [setR_other _ _ hu1]
            by_cases huF : u = rFL; · subst huF; simp only [setR_same]
            simp only [setR_other _ _ huF]
            by_cases huK : u = rKK; · subst huK; simp only [setR_same]
            simp only [setR_other _ _ huK, setR_other _ _ hu]
        · have hne : t.val ≠ wire.val := fun h => htw (Fin.ext h)
          simp only [hne, htw, ↓reduceIte, nxChk]; rfl
      rw [hfin] at r; exact r.mono (cb_c (c' := 5000) (by decide)))
    (fun _ st c1 c2 t _ _ p _ => by
      let ρ := setR (setR (setR (setR (setR (setR (setR σ rJ st.1) rPW st.2.1) rKK st.2.2) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val
      have hcρ : Clean ρ := ((((((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hWv : ρ rWire = wire.val := by
        simp only [ρ, setR_other _ _ hneG3, setR_other _ _ hneG2, setR_other _ _ hneG1,
          setR_other _ _ hneFL, setR_other _ _ hneKK, setR_other _ _ hnePW, setR_other _ _ hneJ, hWire]
      have hG3v : ρ rG3 = t.val := by simp only [ρ, setR_same]
      have r1 := hIncIf rG3 rPW (by decide) (by decide) ρ p hcρ (by omega) (by omega)
      set ρ1 := if ρ rG3 = ρ rWire then setR ρ rPW (ρ rPW + 1) else ρ
      have hc1 : Clean ρ1 := by
        dsimp [ρ1]; split
        · exact hcρ.setR _ (by decide) _
        · exact hcρ
      have hG1v1 : ρ1 rG1 = c1.val := by
        dsimp [ρ1]; split <;> simp (disch := decide) only [ρ, setR_other, setR_same]
      have hWv1 : ρ1 rWire = wire.val := by
        dsimp [ρ1]; split
        · rw [setR_other _ _ hnePW, hWv]
        · exact hWv
      have r2 := hIncIf rG1 rKK (by decide) (by decide) ρ1 p hc1 (by omega) (by omega)
      set ρ2 := if ρ1 rG1 = ρ1 rWire then setR ρ1 rKK (ρ1 rKK + 1) else ρ1
      have hc2 : Clean ρ2 := by
        dsimp [ρ2]; split
        · exact hc1.setR _ (by decide) _
        · exact hc1
      have hG2v2 : ρ2 rG2 = c2.val := by
        dsimp [ρ2, ρ1]; split <;> split <;> simp (disch := decide) only [ρ, setR_other, setR_same]
      have hWv2 : ρ2 rWire = wire.val := by
        dsimp [ρ2]; split
        · rw [setR_other _ _ hneKK, hWv1]
        · exact hWv1
      have r3 := hIncIf rG2 rKK (by decide) (by decide) ρ2 p hc2 (by omega) (by omega)
      have hall := r1.seq (r2.seq r3)
      have hfin : (if ρ2 rG2 = ρ2 rWire then setR ρ2 rKK (ρ2 rKK + 1) else ρ2) =
          setR (setR (setR (setR (setR (setR (setR σ rJ (nxChk wire (.toffoli c1 c2 t ‹_› ‹_›) st).1)
            rPW (nxChk wire (.toffoli c1 c2 t ‹_› ‹_›) st).2.1) rKK (nxChk wire (.toffoli c1 c2 t ‹_› ‹_›) st).2.2) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val := by
        have hPWv : ρ rPW = st.2.1 := by simp (disch := decide) only [ρ, setR_other, setR_same]
        have hKKv : ρ rKK = st.2.2 := by simp (disch := decide) only [ρ, setR_other, setR_same]
        have hρ1 : ρ1 = setR ρ rPW (if t = wire then st.2.1 + 1 else st.2.1) := by
          dsimp only [ρ1]; rw [hG3v, hWv, hPWv]
          by_cases htw : t = wire
          · subst htw; simp
          · have hne : t.val ≠ wire.val := fun h => htw (Fin.ext h)
            simp only [hne, htw, ↓reduceIte]; exact (setR_of_eq ρ rPW st.2.1 hPWv).symm
        have hKK1 : ρ1 rKK = st.2.2 := by rw [hρ1, setR_other _ _ (by decide), hKKv]
        have hρ2 : ρ2 = setR ρ1 rKK (st.2.2 + if c1 = wire then 1 else 0) := by
          dsimp only [ρ2]; rw [hG1v1, hWv1, hKK1]
          by_cases h1w : c1 = wire
          · subst h1w; simp
          · have hne : c1.val ≠ wire.val := fun h => h1w (Fin.ext h)
            simp only [hne, h1w, ↓reduceIte, Nat.add_zero]; exact (setR_of_eq ρ1 rKK st.2.2 hKK1).symm
        have hKK2 : ρ2 rKK = st.2.2 + if c1 = wire then 1 else 0 := by rw [hρ2, setR_same]
        have hρ3 : (if ρ2 rG2 = ρ2 rWire then setR ρ2 rKK (ρ2 rKK + 1) else ρ2) =
            setR ρ2 rKK ((if c1 = wire then 1 else 0) + (if c2 = wire then 1 else 0) + st.2.2) := by
          rw [hG2v2, hWv2, hKK2]
          by_cases h2w : c2 = wire
          · subst h2w; simp only [↓reduceIte]; congr 1; omega
          · have hne : c2.val ≠ wire.val := fun h => h2w (Fin.ext h)
            simp only [hne, h2w, ↓reduceIte, Nat.add_zero]
            have heq : (if c1 = wire then 1 else 0) + st.2.2 = st.2.2 + if c1 = wire then 1 else 0 := by omega
            rw [heq]; exact (setR_of_eq ρ2 rKK _ hKK2).symm
        rw [hρ3, hρ2, hρ1]
        simp only [nxChk]
        funext u
        by_cases huK : u = rKK
        · subst huK; simp (disch := decide) only [ρ, setR_same, setR_other]
        · simp only [setR_other _ _ huK]
          by_cases huP : u = rPW
          · subst huP; simp (disch := decide) only [ρ, setR_same, setR_other]
          · simp only [ρ, setR_other _ _ huP]
            by_cases hu3 : u = rG3; · subst hu3; simp only [setR_same]
            simp only [setR_other _ _ hu3]
            by_cases hu2 : u = rG2; · subst hu2; simp only [setR_same]
            simp only [setR_other _ _ hu2]
            by_cases hu1 : u = rG1; · subst hu1; simp only [setR_same]
            simp only [setR_other _ _ hu1]
            by_cases huF : u = rFL; · subst huF; simp only [setR_same]
            simp only [setR_other _ _ huF, setR_other _ _ huK, setR_other _ _ huP]
      rw [hfin] at hall
      simpa using hall.mono (by unfold cb; omega))
    (fun _ st t p _ => by
      let ρ := setR (setR (setR (setR (setR σ rJ st.1) rPW st.2.1) rKK st.2.2) rFL 1) rG3 t.val
      have hcρ : Clean ρ := ((((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hG3v : ρ rG3 = t.val := by simp only [ρ, setR_same]
      have hWv : ρ rWire = wire.val := by
        simp only [ρ, setR_other _ _ hneG3, setR_other _ _ hneFL,
          setR_other _ _ hneKK, setR_other _ _ hnePW, setR_other _ _ hneJ, hWire]
      have r := hIncIf rG3 rJ (by decide) (by decide) ρ p hcρ (by omega) (by omega)
      have hfin : (if ρ rG3 = ρ rWire then setR ρ rJ (ρ rJ + 1) else ρ) =
          setR (setR (setR (setR (setR σ rJ (nxChk wire (.h t) st).1)
            rPW (nxChk wire (.h t) st).2.1) rKK (nxChk wire (.h t) st).2.2) rFL 1) rG3 t.val := by
        rw [hG3v, hWv]
        have hJv : ρ rJ = st.1 := by simp (disch := decide) only [ρ, setR_other, setR_same]
        by_cases htw : t = wire
        · subst htw; simp only [↓reduceIte, nxChk, hJv]
          funext u; by_cases hu : u = rJ
          · subst hu; simp (disch := decide) only [ρ, setR_same, setR_other]
          · simp only [ρ, setR_other _ _ hu]
            by_cases hu3 : u = rG3; · subst hu3; simp only [setR_same]
            simp only [setR_other _ _ hu3]
            by_cases huF : u = rFL; · subst huF; simp only [setR_same]
            simp only [setR_other _ _ huF]
            by_cases huK : u = rKK; · subst huK; simp only [setR_same]
            simp only [setR_other _ _ huK]
            by_cases huP : u = rPW; · subst huP; simp only [setR_same]
            simp only [setR_other _ _ huP, setR_other _ _ hu]
        · have hne : t.val ≠ wire.val := fun h => htw (Fin.ext h)
          simp only [hne, htw, ↓reduceIte, nxChk]; rfl
      rw [hfin] at r; exact r.mono (cb_c (c' := 5000) (by decide)))
    c.gates (0, 0, 0) pre hpre hlen trivial
  rw [hOutNil, setR_of_eq _ _ _ hJ, setR_of_eq _ _ _ hPW, setR_of_eq _ _ _ hKK] at h
  exact h.mono (cb_c (by omega))

private theorem srSkipHdr_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (hc : Clean σ) (hFL : σ rFL = 0)
    (hB : 10 * (n + c.ancillas) + 100 + (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) srSkipHdr σ 0 σ (encodeHeader c.ancillas c.output.val).length
      (cb B 600 2) [] := by
  let w := encodeQuantumCircuit c
  have r1 := readN_spec (w := w) B rFL (by decide) σ hc hFL []
    (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) c.ancillas
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by omega)
  let p1 := (encodeNat c.ancillas ++ [OutSym.sep]).length
  rw [show ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 = p1 by simp [p1]] at r1
  have c1 := clear_spec (w := w) rFL (setR σ rFL c.ancillas) p1
  have h1 : setR (setR σ rFL c.ancillas) rFL 0 = σ := by
    funext u; by_cases hu : u = rFL <;> simp [hu, setR, hFL]
  have h1v : (setR σ rFL c.ancillas) rFL = c.ancillas := setR_same σ rFL c.ancillas
  rw [h1, h1v] at c1
  have r2 := readN_spec (w := w) B rFL (by decide) σ hc hFL
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by have := c.output.isLt; omega)
  let ph := (encodeHeader c.ancillas c.output.val).length
  rw [show p1 + (encodeNat c.output.val).length + 1 = ph by simp [ph, p1, encodeHeader]; omega] at r2
  have c2 := clear_spec (w := w) rFL (setR σ rFL c.output.val) ph
  have h2 : setR (setR σ rFL c.output.val) rFL 0 = σ := by
    funext u; by_cases hu : u = rFL <;> simp [hu, setR, hFL]
  have h2v : (setR σ rFL c.output.val) rFL = c.output.val := setR_same σ rFL c.output.val
  rw [h2, h2v] at c2
  refine ((r1.seq (c1.seq (r2.seq c2))).mono ?_).out (by simp)
  have hd1 := cb_d (B := B) (c := 50) (show 1 ≤ 2 by decide)
  have hoq := c.output.isLt
  unfold cb at hd1 ⊢; simp only [Nat.pow_one] at hd1; omega

private theorem ifE_sr {w : List OutSym} (B : Nat) (e : Ex NR) (hg : Good e)
    (hcc : e.cc ≤ 500) (hdd : e.dd ≤ 2) (A B' : Stmt NR) (ρ ρ' : Regs NR) (p p' C : Nat)
    (o : List OutSym) (hc : Clean ρ) (hl : e.AllLe ρ B)
    (hA : e.eval ρ = 0 → Runs w A ρ p ρ' p' C o)
    (hB : e.eval ρ ≠ 0 → Runs w B' ρ p ρ' p' C o) :
    Runs w (ifE e A B') ρ p ρ' p' (cb B 600 2 + C) o := by
  have hr : ∀ r ∈ e.regs, r ∉ rCF :: tmps := fun r hr hm =>
    hg.1 r hr (by
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · decide
      · exact tmps_sub r hm)
  have h := ifE_spec (w := w) B e A B' ρ ρ' p p' C o (hc rCF (by decide)) hc.tz hr hg.2 hl hA hB
  refine h.mono ?_
  have hc1 := cb_d (B := B) (c := e.cc) hdd
  have hc2 : cb B e.cc 2 ≤ cb B 500 2 := cb_c hcc
  have hc3 : 6 * B + 6 ≤ cb B 10 2 := by
    have := cb_d (B := B) (c := 10) (show 1 ≤ 2 by decide)
    unfold cb at this ⊢; simp only [Nat.pow_one] at this; omega
  unfold cb at hc1 hc2 hc3 ⊢; omega

/-- `srCheckSplit rWire` sets `srIsSplit` to `1` iff
    `isSafeSplitWire c wire && isToffoliControl wire c.gates = true`, leaving
    `rJ, rPW, rKK, rFL, rG1, rG2, rG3` at `0` and tape head at `w.length`. -/
private theorem srCheckSplit_spec {n : Nat} (c : QuantumCircuit n)
    (B : Nat) (rWire : Rg) (hwSc : rWire ∉ scratch)
    (hneFL : rWire ≠ rFL) (hneG1 : rWire ≠ rG1) (hneG2 : rWire ≠ rG2) (hneG3 : rWire ≠ rG3)
    (hneJ : rWire ≠ rJ) (hnePW : rWire ≠ rPW) (hneKK : rWire ≠ rKK)
    (hneIS : rWire ≠ srIsSplit)
    (σ : Regs NR) (hc : Clean σ)
    (hANC : σ rANC = c.ancillas) (hOQ : σ rOQ = c.output.val)
    (hFL : σ rFL = 0) (hG1 : σ rG1 = 0) (hG2 : σ rG2 = 0) (hG3 : σ rG3 = 0)
    (hJ : σ rJ = 0) (hPW : σ rPW = 0) (hKK : σ rKK = 0) (hIS : σ srIsSplit = 0)
    (wire : Fin (n + c.ancillas)) (hWire : σ rWire = wire.val)
    (p : Nat) (hp : p ≤ B)
    (hB : 10 * (n + c.ancillas) + 10 * c.gates.length + 100 + (encodeQuantumCircuit c).length ≤ B) :
    let b := isSafeSplitWire c wire && isToffoliControl wire c.gates
    Runs (encodeQuantumCircuit c) (srCheckSplit rWire) σ p
      (setR σ srIsSplit (if b then 1 else 0)) (encodeQuantumCircuit c).length (cb B 12000 3) [] := by
  intro b
  let w := encodeQuantumCircuit c
  have hpre : w = encodeHeader c.ancillas c.output.val ++ encodeQuantumGates c.gates := rfl
  have hrew := Runs.rewind (w := w) σ p
  have hsk := srSkipHdr_spec c B σ hc hFL (by omega)
  have hsc := srCheckScan_spec (w := w) c B rWire hwSc hneFL hneG1 hneG2 hneG3 hneJ hnePW hneKK
    σ hc hFL hG1 hG2 hG3 hJ hPW hKK wire hWire (encodeHeader c.ancillas c.output.val) hpre (by omega)
  let res := scanFold (nxChk wire) c.gates (0, 0, 0)
  have ⟨hr1, hr2, hr3, hb1, hb2, hb3⟩ := scanFold_nxChk wire c.gates 0 0 0
  simp only [Nat.zero_add, true_and, ne_eq, not_true_eq_false, false_or] at hr1 hr2 hr3 hb1 hb2 hb3
  change res.1 = hCountOn wire c.gates at hr1
  change res.2.1 = 0 ↔ (c.gates.all fun g => !gateTargetsZ wire g) = true at hr2
  change res.2.2 ≠ 0 ↔ isToffoliControl wire c.gates = true at hr3
  change res.1 ≤ c.gates.length at hb1
  change res.2.1 ≤ c.gates.length at hb2
  change res.2.2 ≤ 2 * c.gates.length at hb3
  set ρ := setR (setR (setR σ rJ res.1) rPW res.2.1) rKK res.2.2
  have hcρ : Clean ρ := ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hρANC : ρ rANC = c.ancillas := by simp (disch := decide) only [ρ, setR_other, hANC]
  have hρOQ : ρ rOQ = c.output.val := by simp (disch := decide) only [ρ, setR_other, hOQ]
  have hρW : ρ rWire = wire.val := by
    simp only [ρ, setR_other _ _ hneKK, setR_other _ _ hnePW, setR_other _ _ hneJ, hWire]
  have hρJ : ρ rJ = res.1 := by simp (disch := decide) only [ρ, setR_other, setR_same]
  have hρPW : ρ rPW = res.2.1 := by simp (disch := decide) only [ρ, setR_other, setR_same]
  have hρKK : ρ rKK = res.2.2 := by simp only [ρ, setR_same]
  have hρIS : ρ srIsSplit = 0 := by simp (disch := decide) only [ρ, setR_other, hIS]
  have hIf : Runs w
      (ifE (.sub (.reg rANC) (.reg rWire)) .skip
        (ifE (eDiffReg rWire rOQ) .skip
          (ifE (.add (.sub (.reg rJ) (.const 1)) (.sub (.const 1) (.reg rJ)))
            (ifE (.reg rPW)
              (ifE (.reg rKK) .skip (.inc srIsSplit))
              .skip)
            .skip)))
      ρ w.length (setR ρ srIsSplit (if b then 1 else 0)) w.length (cb B 3500 2) [] := by
    have hSub1 : Good (.sub (.reg rANC) (.reg rWire)) := by
      refine ⟨fun r hr => ?_, by simp [Ex.need]⟩
      simp only [Ex.regs, List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl
      · decide
      · exact hwSc
    have hSub1cc : (Ex.sub (.reg rANC) (.reg rWire)).cc ≤ 500 := by simp [Ex.cc]
    have hSub1dd : (Ex.sub (.reg rANC) (.reg rWire)).dd ≤ 2 := by simp [Ex.dd]
    refine (ifE_sr B _ hSub1 hSub1cc hSub1dd _ _ ρ _ w.length w.length (cb B 2800 2) [] hcρ
      (by simp only [Ex.AllLe, hρANC, hρW]; omega) ?_ ?_).mono (by unfold cb; omega)
    · intro h0
      simp only [Ex.eval, hρANC, hρW] at h0
      have hb : b = false := by
        simp only [b, isSafeSplitWire, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        left; left; left; left; omega
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, setR_of_eq ρ srIsSplit 0 hρIS]
      exact (Runs.skip ρ w.length).mono (Nat.zero_le _)
    · intro hne
      simp only [Ex.eval, hρANC, hρW] at hne
      have hwlt : wire.val < c.ancillas := by omega
      have hD2 := eDiffReg_ok rWire rOQ hwSc (by decide)
      have hD2cc : (eDiffReg rWire rOQ).cc ≤ 500 := by simp [eDiffReg, Ex.cc]
      have hD2dd : (eDiffReg rWire rOQ).dd ≤ 2 := by simp [eDiffReg, Ex.dd]
      refine (ifE_sr B _ hD2 hD2cc hD2dd _ _ ρ _ w.length w.length (cb B 2100 2) [] hcρ
        (by simp only [eDiffReg, Ex.AllLe, Ex.eval, hρW, hρOQ]; have := c.output.isLt; omega) ?_ ?_).mono (by unfold cb; omega)
      · intro h0
        have heq : wire = c.output := Fin.ext (by have := (eDiffReg_eval rWire rOQ ρ).mp h0; rw [hρW, hρOQ] at this; exact this)
        have hb : b = false := by
          simp only [b, isSafeSplitWire, heq, ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and]
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, setR_of_eq ρ srIsSplit 0 hρIS]
        exact (Runs.skip ρ w.length).mono (Nat.zero_le _)
      · intro hne2
        have hwne : wire ≠ c.output := fun heq => hne2 ((eDiffReg_eval rWire rOQ ρ).mpr (by rw [hρW, hρOQ, heq]))
        refine (ifE_sr B _ (by decide) (by decide) (by decide) _ _ ρ _ w.length w.length (cb B 1400 2) [] hcρ
          (by simp only [Ex.AllLe, Ex.eval, hρJ]; omega) ?_ ?_).mono (by unfold cb; omega)
        · intro h0
          simp only [Ex.eval, hρJ] at h0
          have hh1 : hCountOn wire c.gates = 1 := by omega
          refine (ifE_sr B _ (by decide) (by decide) (by decide) _ _ ρ _ w.length w.length (cb B 700 2) [] hcρ
            (by simp only [Ex.AllLe, hρPW]; omega) ?_ ?_).mono (by unfold cb; omega)
          · intro h0p
            simp only [Ex.eval, hρPW] at h0p
            have hall := hr2.mp h0p
            refine (ifE_sr B _ (by decide) (by decide) (by decide) _ _ ρ _ w.length w.length 1 [] hcρ
              (by simp only [Ex.AllLe, hρKK]; omega) ?_ ?_).mono (by
                have hc1 := cb_d (B := B) (c := 1) (show 0 ≤ 2 by decide)
                unfold cb at hc1 ⊢; simp only [Nat.pow_zero, Nat.mul_one] at hc1; omega)
            · intro h0k
              simp only [Ex.eval, hρKK] at h0k
              have hnk : isToffoliControl wire c.gates = false := by
                cases hc' : isToffoliControl wire c.gates with
                | false => rfl
                | true => exfalso; exact (hr3.mpr hc') h0k
              have hb : b = false := by simp [b, hnk]
              rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, setR_of_eq ρ srIsSplit 0 hρIS]
              exact (Runs.skip ρ w.length).mono (Nat.zero_le _)
            · intro hnek
              simp only [Ex.eval, hρKK] at hnek
              have hk : isToffoliControl wire c.gates = true := hr3.mp hnek
              have hb : b = true := by
                simp [b, isSafeSplitWire, hwlt, hwne, hh1, hall, hk]
              rw [hb]; simp only [↓reduceIte]
              have hinc := Runs.inc (w := w) srIsSplit ρ w.length
              rw [hρIS] at hinc; exact hinc
          · intro hnep
            simp only [Ex.eval, hρPW] at hnep
            have hnall : c.gates.all (fun g => !gateTargetsZ wire g) = false := by
              cases hc' : c.gates.all (fun g => !gateTargetsZ wire g) with
              | false => rfl
              | true => exfalso; exact hnep (hr2.mpr hc')
            have hb : b = false := by simp [b, isSafeSplitWire, hnall]
            rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, setR_of_eq ρ srIsSplit 0 hρIS]
            exact (Runs.skip ρ w.length).mono (Nat.zero_le _)
        · intro hne3
          simp only [Ex.eval, hρJ] at hne3
          have hnh1 : hCountOn wire c.gates ≠ 1 := by omega
          have hb : b = false := by simp [b, isSafeSplitWire, hnh1]
          rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, setR_of_eq ρ srIsSplit 0 hρIS]
          exact (Runs.skip ρ w.length).mono (Nat.zero_le _)
  let ρ1 := setR ρ srIsSplit (if b then 1 else 0)
  have hclJ := clear_spec (w := w) rJ ρ1 w.length
  have hclP := clear_spec (w := w) rPW (setR ρ1 rJ 0) w.length
  have hclK := clear_spec (w := w) rKK (setR (setR ρ1 rJ 0) rPW 0) w.length
  have hρ1J : ρ1 rJ = res.1 := by simp (disch := decide) only [ρ1, setR_other, hρJ]
  have hρ1P : (setR ρ1 rJ 0) rPW = res.2.1 := by simp (disch := decide) only [ρ1, setR_other, hρPW]
  have hρ1K : (setR (setR ρ1 rJ 0) rPW 0) rKK = res.2.2 := by simp (disch := decide) only [ρ1, setR_other, hρKK]
  have hFinEq : setR (setR (setR ρ1 rJ 0) rPW 0) rKK 0 = setR σ srIsSplit (if b then 1 else 0) := by
    funext u
    by_cases hu : u = srIsSplit
    · subst hu; simp (disch := decide) only [ρ1, ρ, setR_same, setR_other]
    · by_cases huK : u = rKK
      · subst huK; simp (disch := decide) only [setR_same, setR_other, hKK]
      · by_cases huP : u = rPW
        · subst huP; simp (disch := decide) only [setR_same, setR_other, hPW]
        · by_cases huJ : u = rJ
          · subst huJ; simp (disch := decide) only [setR_same, setR_other, hJ]
          · simp only [ρ1, ρ, setR_other _ _ huK, setR_other _ _ huP, setR_other _ _ huJ, setR_other _ _ hu]
  have hcl := hclJ.seq (hclP.seq hclK)
  rw [hFinEq] at hcl
  have hall := hrew.seq (hsk.seq (hsc.seq (hIf.seq hcl)))
  refine (hall.mono ?_).out (by simp)
  rw [hρ1J, hρ1P, hρ1K]
  have h1 := cb_d (B := B) (c := 3500) (show 2 ≤ 3 by decide)
  have h2 := cb_d (B := B) (c := 600) (show 2 ≤ 3 by decide)
  have h3 := cb_d (B := B) (c := 500) (show 1 ≤ 3 by decide)
  unfold cb at h1 h2 h3 ⊢; simp only [Nat.pow_one] at h3
  omega

/-- Helper: counting split wires in `0 .. k - 1` equals `((safeSplitWires c).filter (·.val < k)).length`. -/
private theorem countSplit_lt_eq {n : Nat} (c : QuantumCircuit n) (k : Nat) (hk : k ≤ n + c.ancillas) :
    ((List.range k).filter (fun i =>
      if hi : i < n + c.ancillas then
        isSafeSplitWire c ⟨i, hi⟩ && isToffoliControl ⟨i, hi⟩ c.gates
      else false)).length =
    ((safeSplitWires c).filter (fun w => decide (w.val < k))).length := by
  unfold safeSplitWires
  have hmap : List.finRange (n + c.ancillas) =
      (List.range (n + c.ancillas)).pmap Fin.mk (fun _ h => List.mem_range.mp h) := by
    apply List.ext_getElem <;> simp
  rw [hmap, List.filter_filter]
  have hlen : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < n + c.ancillas),
      ((l.pmap Fin.mk hl).filter (fun w =>
        decide (w.val < k) && (isSafeSplitWire c w && isToffoliControl w c.gates))).length =
      (l.filter (fun i =>
        (if hi : i < n + c.ancillas then
          isSafeSplitWire c ⟨i, hi⟩ && isToffoliControl ⟨i, hi⟩ c.gates
        else false) && decide (i < k))).length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a as ih =>
      intro hl
      have ha := hl a (List.mem_cons_self ..)
      simp only [List.pmap, List.filter_cons, ha, ↓reduceDIte, Bool.and_comm (decide (a < k))]
      cases (isSafeSplitWire c ⟨a, ha⟩ && isToffoliControl ⟨a, ha⟩ c.gates) && decide (a < k) <;>
        simp [ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))]
  rw [hlen (List.range (n + c.ancillas)) (fun _ h => List.mem_range.mp h)]
  have hsplit : List.range (n + c.ancillas) = List.range k ++ (List.range (n + c.ancillas - k)).map (· + k) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_range]
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hsplit, List.filter_append, List.length_append]
  have hleft : (List.range k).filter (fun i =>
      (if hi : i < n + c.ancillas then
        isSafeSplitWire c ⟨i, hi⟩ && isToffoliControl ⟨i, hi⟩ c.gates
      else false) && decide (i < k)) =
      (List.range k).filter (fun i =>
      if hi : i < n + c.ancillas then
        isSafeSplitWire c ⟨i, hi⟩ && isToffoliControl ⟨i, hi⟩ c.gates
      else false) := by
    apply List.filter_congr
    intro i hi
    have hik : i < k := List.mem_range.mp hi
    simp [hik]
  have hright : ((List.range (n + c.ancillas - k)).map (· + k)).filter (fun i =>
      (if hi : i < n + c.ancillas then
        isSafeSplitWire c ⟨i, hi⟩ && isToffoliControl ⟨i, hi⟩ c.gates
      else false) && decide (i < k)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    obtain ⟨j, _, rfl⟩ := hi
    simp [show ¬(j + k < k) by omega]
  rw [hleft, hright]; simp

private theorem countSplit_eq_Ss {n : Nat} (c : QuantumCircuit n) :
    ((List.range (n + c.ancillas)).filter (fun i =>
      if hi : i < n + c.ancillas then
        isSafeSplitWire c ⟨i, hi⟩ && isToffoliControl ⟨i, hi⟩ c.gates
      else false)).length = Ss c := by
  rw [countSplit_lt_eq c (n + c.ancillas) (Nat.le_refl _)]
  have hall : (safeSplitWires c).filter (fun w => decide (w.val < n + c.ancillas)) = safeSplitWires c := by
    rw [List.filter_eq_self]
    intro w _; simp [w.isLt]
  rw [hall]; rfl

/-- Count `Ss c = (safeSplitWires c).length` into `rH` by looping `rI1 = 0 .. rM - 1`. -/
def srCountSplit : Stmt NR :=
  .seq (setE rC1 (.reg rM))
    (.seq (.whileNZ rC1
      (.seq (srCheckSplit rI1)
        (.seq (ifE (.reg srIsSplit) .skip (.seq (.inc rH) (clear srIsSplit)))
          (.seq (.inc rI1) (.dec rC1)))))
      (clear rI1))

private theorem srCountSplit_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (hc : Clean σ)
    (hANC : σ rANC = c.ancillas) (hOQ : σ rOQ = c.output.val)
    (hM : σ rM = n + c.ancillas) (hH : σ rH = 0)
    (hI1 : σ rI1 = 0) (hC1 : σ rC1 = 0)
    (hFL : σ rFL = 0) (hG1 : σ rG1 = 0) (hG2 : σ rG2 = 0) (hG3 : σ rG3 = 0)
    (hJ : σ rJ = 0) (hPW : σ rPW = 0) (hKK : σ rKK = 0) (hIS : σ srIsSplit = 0)
    (p : Nat) (hp : p ≤ B)
    (hB : 10 * (n + c.ancillas) + 10 * c.gates.length + 100 + (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) srCountSplit σ p
      (setR σ rH (Ss c)) (if n + c.ancillas = 0 then p else (encodeQuantumCircuit c).length)
      (cb B 20000 4) [] := by
  let w := encodeQuantumCircuit c
  let M := n + c.ancillas
  let pred : Nat → Bool := fun i =>
    if hi : i < M then isSafeSplitWire c ⟨i, hi⟩ && isToffoliControl ⟨i, hi⟩ c.gates else false
  let cnt : Nat → Nat := fun k => ((List.range k).filter pred).length
  have hcnt0 : cnt 0 = 0 := rfl
  have hcntS : ∀ k, cnt (k + 1) = cnt k + if pred k then 1 else 0 := fun k => by
    simp only [cnt, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
      List.filter_nil]
    cases pred k <;> simp
  have hs1 := setE_to (w := w) B rC1 (by decide) (.reg rM) (by decide) σ p hc
    (by simp only [Ex.AllLe, hM]; omega) hC1 M (by simp [Ex.eval, hM]; rfl) (by decide)
  have hloop : ∀ (rem k p0 : Nat), p0 ≤ B → k + rem = M →
      Runs w (.whileNZ rC1
        (.seq (srCheckSplit rI1)
          (.seq (ifE (.reg srIsSplit) .skip (.seq (.inc rH) (clear srIsSplit)))
            (.seq (.inc rI1) (.dec rC1)))))
        (setR (setR (setR σ rC1 rem) rI1 k) rH (cnt k)) p0
        (setR (setR (setR σ rC1 0) rI1 M) rH (cnt M))
        (if rem = 0 then p0 else w.length)
        (rem * cb B 15000 3 + 2) [] := by
    intro rem; induction rem with
    | zero =>
      intro k p0 _ hkm
      have hkM : k = M := by omega
      subst hkM
      simp only [↓reduceIte, Nat.zero_mul, Nat.zero_add]
      have h0 : (setR (setR (setR σ rC1 0) rI1 M) rH (cnt M)) rC1 = 0 := by
        simp (disch := decide) only [setR_other, setR_same]
      exact ⟨2, by omega, Exec.whileZ h0⟩
    | succ rem ih =>
      intro k p0 hp0 hkm
      have hklt : k < M := by omega
      let ρ := setR (setR (setR σ rC1 (rem + 1)) rI1 k) rH (cnt k)
      have hρC : ρ rC1 ≠ 0 := by simp (disch := decide) only [ρ, setR_other, setR_same]; omega
      have hcρ : Clean ρ := ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hchk := srCheckSplit_spec c B rI1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) ρ hcρ
        (by simp (disch := decide) only [ρ, setR_other, hANC])
        (by simp (disch := decide) only [ρ, setR_other, hOQ])
        (by simp (disch := decide) only [ρ, setR_other, hFL])
        (by simp (disch := decide) only [ρ, setR_other, hG1])
        (by simp (disch := decide) only [ρ, setR_other, hG2])
        (by simp (disch := decide) only [ρ, setR_other, hG3])
        (by simp (disch := decide) only [ρ, setR_other, hJ])
        (by simp (disch := decide) only [ρ, setR_other, hPW])
        (by simp (disch := decide) only [ρ, setR_other, hKK])
        (by simp (disch := decide) only [ρ, setR_other, hIS])
        ⟨k, hklt⟩ (by simp (disch := decide) only [ρ, setR_other, setR_same]) p0 hp0 hB
      let b := isSafeSplitWire c ⟨k, hklt⟩ && isToffoliControl ⟨k, hklt⟩ c.gates
      have hpb : pred k = b := by dsimp only [pred, b]; simp [hklt]
      let ρ1 := setR ρ srIsSplit (if b then 1 else 0)
      have hcρ1 : Clean ρ1 := hcρ.setR _ (by decide) _
      have hρ1IS : ρ1 srIsSplit = if b then 1 else 0 := by simp only [ρ1, setR_same]
      have hρ1H : ρ1 rH = cnt k := by simp (disch := decide) only [ρ1, ρ, setR_other, setR_same]
      have hif : Runs w (ifE (.reg srIsSplit) .skip (.seq (.inc rH) (clear srIsSplit)))
          ρ1 w.length (setR (setR ρ1 rH (cnt (k + 1))) srIsSplit 0) w.length (cb B 700 2) [] := by
        refine (ifE_sr B (.reg srIsSplit) (by decide) (by decide) (by decide) _ _ ρ1 _ w.length w.length 10 [] hcρ1
          (by simp only [Ex.AllLe, hρ1IS]; split <;> omega) ?_ ?_).mono (by
            have h1 := cb_d (B := B) (c := 10) (show 0 ≤ 2 by decide)
            unfold cb at h1 ⊢; simp only [Nat.pow_zero, Nat.mul_one] at h1; omega)
        · intro h0
          simp only [Ex.eval, hρ1IS] at h0
          have hbf : b = false := by cases hb : b <;> simp [hb] at h0 ⊢
          have heq : setR (setR ρ1 rH (cnt (k + 1))) srIsSplit 0 = ρ1 := by
            rw [hcntS, hpb, hbf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [setR_of_eq _ _ _ hρ1H, setR_of_eq _ _ _ (by rw [hρ1IS, hbf]; rfl)]
          rw [heq]; exact (Runs.skip ρ1 w.length).mono (Nat.zero_le _)
        · intro hne
          simp only [Ex.eval, hρ1IS] at hne
          have hbt : b = true := by cases hb : b <;> simp [hb] at hne ⊢
          have hinc := Runs.inc (w := w) rH ρ1 w.length
          have hcl := clear_spec (w := w) srIsSplit (setR ρ1 rH (ρ1 rH + 1)) w.length
          have h1 : (setR ρ1 rH (ρ1 rH + 1)) srIsSplit = 1 := by
            simp (disch := decide) only [setR_other, hρ1IS, hbt, ↓reduceIte]
          rw [h1] at hcl
          have h2 : ρ1 rH + 1 = cnt (k + 1) := by rw [hρ1H, hcntS, hpb, hbt]; simp
          rw [h2] at hinc hcl
          exact (hinc.seq hcl).mono (by omega)
      let ρ2 := setR (setR ρ1 rH (cnt (k + 1))) srIsSplit 0
      have hincI := Runs.inc (w := w) rI1 ρ2 w.length
      have hdecC := Runs.dec (w := w) rC1 (setR ρ2 rI1 (ρ2 rI1 + 1)) w.length
      have hρ2I : ρ2 rI1 = k := by simp (disch := decide) only [ρ2, ρ1, ρ, setR_other, setR_same]
      have hρ2C : (setR ρ2 rI1 (ρ2 rI1 + 1)) rC1 = rem + 1 := by
        simp (disch := decide) only [ρ2, ρ1, ρ, setR_other, setR_same]
      have hStepEq : setR (setR ρ2 rI1 (ρ2 rI1 + 1)) rC1 ((setR ρ2 rI1 (ρ2 rI1 + 1)) rC1 - 1) =
          setR (setR (setR σ rC1 rem) rI1 (k + 1)) rH (cnt (k + 1)) := by
        rw [hρ2C, hρ2I, Nat.add_sub_cancel]
        funext u
        by_cases huC : u = rC1
        · subst huC; simp (disch := decide) only [setR_same, setR_other]
        · by_cases huI : u = rI1
          · subst huI; simp (disch := decide) only [setR_same, setR_other]
          · by_cases huH : u = rH
            · subst huH; simp (disch := decide) only [ρ2, setR_same, setR_other]
            · by_cases huIS : u = srIsSplit
              · subst huIS; simp (disch := decide) only [ρ2, setR_same, setR_other, hIS]
              · simp only [ρ2, ρ1, ρ, setR_other _ _ huC, setR_other _ _ huI,
                  setR_other _ _ huH, setR_other _ _ huIS]
      have hbody := hchk.seq (hif.seq (hincI.seq hdecC))
      rw [hStepEq] at hbody
      have hrest := ih (k + 1) w.length (by unfold w; omega) (by omega)
      have hpos : (if rem = 0 then w.length else w.length) = w.length := by split <;> rfl
      rw [hpos] at hrest
      have ⟨c1, hc1, he1⟩ := hbody.out (out' := []) (by simp)
      have ⟨c2, hc2, he2⟩ := hrest
      have hstep : Runs w (.whileNZ rC1 (.seq (srCheckSplit rI1) (.seq (ifE (.reg srIsSplit) .skip (.seq (.inc rH) (clear srIsSplit))) (.seq (.inc rI1) (.dec rC1))))) ρ p0 (setR (setR (setR σ rC1 0) rI1 M) rH (cnt M)) w.length (c1 + c2 + 4) ([] ++ []) := ⟨c1 + c2 + 4, Nat.le_refl _, Exec.whileS hρC he1 he2⟩
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      refine (hstep.mono ?_).out (by simp)
      have hd := cb_d (B := B) (c := 700) (show 2 ≤ 3 by decide)
      have hd0 := cb_d (B := B) (c := 10) (show 0 ≤ 3 by decide)
      rw [Nat.succ_mul]
      unfold cb at hc1 hc2 hd hd0 ⊢; simp only [Nat.pow_zero, Nat.mul_one] at hd0; omega
  have hl0 := hloop M 0 p hp (by omega)
  have hInitEq : setR (setR (setR σ rC1 M) rI1 0) rH (cnt 0) = setR σ rC1 M := by
    rw [hcnt0, setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other, hH]),
      setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other, hI1])]
  rw [hInitEq] at hl0
  have hclI := clear_spec (w := w) rI1 (setR (setR (setR σ rC1 0) rI1 M) rH (cnt M))
    (if M = 0 then p else w.length)
  have hI1v : (setR (setR (setR σ rC1 0) rI1 M) rH (cnt M)) rI1 = M := by
    simp (disch := decide) only [setR_other, setR_same]
  have hFinEq : setR (setR (setR (setR σ rC1 0) rI1 M) rH (cnt M)) rI1 0 = setR σ rH (Ss c) := by
    have hcntM : cnt M = Ss c := countSplit_eq_Ss c
    rw [hcntM]
    funext u
    by_cases huI : u = rI1
    · subst huI; simp (disch := decide) only [setR_same, setR_other, hI1]
    · by_cases huH : u = rH
      · subst huH; simp (disch := decide) only [setR_same, setR_other]
      · by_cases huC : u = rC1
        · subst huC; simp (disch := decide) only [setR_same, setR_other, hC1]
        · simp only [setR_other _ _ huI, setR_other _ _ huH, setR_other _ _ huC]
  rw [hFinEq] at hclI
  have hall := hs1.seq (hl0.seq hclI)
  refine (hall.mono ?_).out (by simp)
  rw [hI1v]
  have hMB : M ≤ B + 1 := by omega
  have hmul : M * cb B 15000 3 ≤ cb B 15000 4 := by
    unfold cb
    have hpow : (B + 1) ^ 4 = (B + 1) ^ 3 * (B + 1) := Nat.pow_succ (B + 1) 3
    rw [hpow]
    calc M * (15000 * (B + 1) ^ 3)
        ≤ (B + 1) * (15000 * (B + 1) ^ 3) := Nat.mul_le_mul_right _ hMB
      _ = 15000 * ((B + 1) ^ 3 * (B + 1)) := by
          rw [Nat.mul_comm (B + 1) _, Nat.mul_assoc]
  have hd2 := cb_d (B := B) (c := 600) (show 2 ≤ 4 by decide)
  have hd1 := cb_d (B := B) (c := 10) (show 1 ≤ 4 by decide)
  unfold cb at hmul hd2 hd1 ⊢; simp only [Nat.pow_one] at hd1; omega

def eSR_R : Ex NR := .add (.mul (.const 3) (.reg rM)) (.const 14)

def srLayout : Stmt NR :=
  .seq pow2
    (.seq (setE rR eSR_R)
      (.seq (setE rV (.reg rK))
        (.seq (setE rNN eLT_N)
          (.seq (setE rQ eLT_Q)
            (.seq (setE rX0 (.const 1))
              (.seq (setE rXE eLT_XE)
                (.seq (setE rOC eLT_OC)
                  (.seq (setE rA eLT_A) (setE rW eLT_W)))))))))

def srSetup : Stmt NR :=
  .seq .rewind
    (.seq (readN rANC)
      (.seq (readN rOQ)
        (.seq (setE rM eLT_M)
          (.seq srCountSplit srLayout))))

private theorem srLayout_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + As c) + 100 ≤ B) :
    Runs w srLayout
      (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rM (Ms c)) rH (Ss c)) p
      (SRG c) p (cb B 7000 2) [] := by
  obtain ⟨hV, hMA, hVA, hSM, hSV, hRA, hNA, hQA, hXEA, hOCA⟩ := sr_bounds c
  have hc0 : Clean (init0 n) := fun s hs => by
    unfold init0
    have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
    simp [this]
  have hz0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have hN0 : init0 n rN = n := rfl
  let ρ4 := setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rM (Ms c)) rH (Ss c)
  have hc4 : Clean ρ4 := (((hc0.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have h4_N : ρ4 rN = n := by simp (disch := decide) only [ρ4, setR_other, hN0]
  have h4_M : ρ4 rM = Ms c := by simp (disch := decide) only [ρ4, setR_other, setR_same]
  have h4_H : ρ4 rH = Ss c := by simp only [ρ4, setR_same]
  have h4_hi : ∀ r : Rg, 5 ≤ r.val → ρ4 r = 0 := fun r hr => by
    have h1 : r ≠ rH := fun e => by rw [e] at hr; revert hr; decide
    have h2 : r ≠ rM := fun e => by rw [e] at hr; revert hr; decide
    have h3 : r ≠ rOQ := fun e => by rw [e] at hr; revert hr; decide
    have h4 : r ≠ rANC := fun e => by rw [e] at hr; revert hr; decide
    have h5 : r ≠ rN := fun e => by rw [e] at hr; revert hr; decide
    simp only [ρ4, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, hz0 r h5]
  have s2 := pow2_spec (w := w) B ρ4 p hc4 (h4_hi rK (by decide)) (h4_hi rC1 (by decide))
    (Ss c) h4_H (by unfold Vs at hVA; omega) (by omega)
  let ρ5 := setR ρ4 rK (Vs c)
  have hc5 : Clean ρ5 := hc4.setR _ (by decide) _
  have s3 := setE_to (w := w) B rR (by decide) eSR_R (by decide) ρ5 p hc5
    (by simp only [eSR_R, Ex.AllLe, Ex.eval, ρ5, setR_other _ _ (show rM ≠ rK by decide), h4_M]; omega)
    (by simp (disch := decide) only [ρ5, setR_other]; exact h4_hi rR (by decide))
    (Rs c) (by simp only [eSR_R, Ex.eval, ρ5, setR_other _ _ (show rM ≠ rK by decide), h4_M]; unfold Rs; omega) (by decide)
  let ρ6 := setR ρ5 rR (Rs c)
  have hc6 : Clean ρ6 := hc5.setR _ (by decide) _
  have s4 := setE_to (w := w) B rV (by decide) (.reg rK) (by decide) ρ6 p hc6
    (by simp (disch := decide) only [Ex.AllLe, ρ6, ρ5, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ6, ρ5, setR_other]; exact h4_hi rV (by decide))
    (Vs c) (by simp (disch := decide) only [Ex.eval, ρ6, ρ5, setR_other, setR_same]) (by decide)
  let ρ7 := setR ρ6 rV (Vs c)
  have hc7 : Clean ρ7 := hc6.setR _ (by decide) _
  have s5 := setE_to (w := w) B rNN (by decide) eLT_N (by decide) ρ7 p hc7
    (by simp (disch := decide) only [eLT_N, Ex.AllLe, Ex.eval, ρ7, setR_same]; omega)
    (by simp (disch := decide) only [ρ7, ρ6, ρ5, setR_other]; exact h4_hi rNN (by decide))
    (Ns c) (by simp (disch := decide) only [eLT_N, Ex.eval, ρ7, setR_same]; unfold Ns; omega) (by decide)
  let ρ8 := setR ρ7 rNN (Ns c)
  have hc8 : Clean ρ8 := hc7.setR _ (by decide) _
  have s6 := setE_to (w := w) B rQ (by decide) eLT_Q (by decide) ρ8 p hc8
    (by simp (disch := decide) only [eLT_Q, Ex.AllLe, Ex.eval, ρ8, ρ7, ρ6, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ5, setR_other]; exact h4_hi rQ (by decide))
    (Qs c) (by simp (disch := decide) only [eLT_Q, Ex.eval, ρ8, ρ7, ρ6, setR_other, setR_same]; rfl) (by decide)
  let ρ9 := setR ρ8 rQ (Qs c)
  have hc9 : Clean ρ9 := hc8.setR _ (by decide) _
  have s7 := setE_to (w := w) B rX0 (by decide) (.const 1) (by decide) ρ9 p hc9
    (by simp only [Ex.AllLe]; omega)
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, ρ5, setR_other]; exact h4_hi rX0 (by decide))
    1 rfl (by decide)
  let ρ10 := setR ρ9 rX0 1
  have hc10 : Clean ρ10 := hc9.setR _ (by decide) _
  have s8 := setE_to (w := w) B rXE (by decide) eLT_XE (by decide) ρ10 p hc10
    (by simp (disch := decide) only [eLT_XE, Ex.AllLe, Ex.eval, ρ10, ρ9, ρ8, ρ7, setR_other, setR_same]; unfold XEs at hXEA; omega)
    (by simp (disch := decide) only [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other]; exact h4_hi rXE (by decide))
    (XEs c) (by simp (disch := decide) only [eLT_XE, Ex.eval, ρ10, ρ9, ρ8, ρ7, setR_other, setR_same]; rfl) (by decide)
  let ρ11 := setR ρ10 rXE (XEs c)
  have hc11 : Clean ρ11 := hc10.setR _ (by decide) _
  have s9 := setE_to (w := w) B rOC (by decide) eLT_OC (by decide) ρ11 p hc11
    (by simp (disch := decide) only [eLT_OC, Ex.AllLe, Ex.eval, ρ11, ρ10, ρ9, ρ8, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other]; exact h4_hi rOC (by decide))
    (OUTs c) (by simp (disch := decide) only [eLT_OC, Ex.eval, ρ11, ρ10, ρ9, ρ8, setR_other, setR_same]; rfl) (by decide)
  let ρ12 := setR ρ11 rOC (OUTs c)
  have hc12 : Clean ρ12 := hc11.setR _ (by decide) _
  have s10 := setE_to (w := w) B rA (by decide) eLT_A (by decide) ρ12 p hc12
    (by simp (disch := decide) only [eLT_A, Ex.AllLe, Ex.eval, ρ12, setR_same]; omega)
    (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other]; exact h4_hi rA (by decide))
    (As c) (by simp (disch := decide) only [eLT_A, Ex.eval, ρ12, setR_same]; rfl) (by decide)
  let ρ13 := setR ρ12 rA (As c)
  have hc13 : Clean ρ13 := hc12.setR _ (by decide) _
  have h13_N : ρ13 rN = n := by simp (disch := decide) only [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, h4_N]
  have s11 := setE_to (w := w) B rW (by decide) eLT_W (by decide) ρ13 p hc13
    (by simp only [eLT_W, Ex.AllLe, Ex.eval, h13_N, ρ13, setR_same]; omega)
    (by simp (disch := decide) only [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other]; exact h4_hi rW (by decide))
    (Ws c) (by simp only [eLT_W, Ex.eval, h13_N, ρ13, setR_same]; rfl) (by decide)
  have hswap : ρ4 = setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Ss c)) rM (Ms c) := by
    funext u
    by_cases huH : u = rH
    · subst huH; simp (disch := decide) only [ρ4, setR_same, setR_other]
    · by_cases huM : u = rM
      · subst huM; simp (disch := decide) only [ρ4, setR_same, setR_other]
      · simp only [ρ4, setR_other _ _ huH, setR_other _ _ huM]
  have hfin : setR ρ13 rW (Ws c) = SRG c := by
    dsimp only [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5]
    rw [hswap]; rfl
  have hall := s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq s11))))))))
  rw [hfin] at hall
  exact (hall.mono (by unfold cb; omega)).out (by simp)

private theorem srSetup_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) srSetup (init0 n) (encodeQuantumCircuit c).length
      (SRG c) (if n + c.ancillas = 0 then (encodeHeader c.ancillas c.output.val).length else (encodeQuantumCircuit c).length)
      (cb B 35000 4) [] := by
  let w := encodeQuantumCircuit c
  obtain ⟨_, hMA, _, _, _, _, _, _, _, _⟩ := sr_bounds c
  have hG : c.gates.length + 1 ≤ B := by
    have := CliffordUniform.length_le_encodeQuantumCircuit c; omega
  have hc0 : Clean (init0 n) := fun s hs => by
    unfold init0
    have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
    simp [this]
  have hz0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have r0 := Runs.rewind (w := w) (init0 n) w.length
  have r1 := readN_spec (w := w) B rANC (by decide) (init0 n) hc0 (hz0 rANC (by decide)) []
    (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) c.ancillas
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by unfold Ms at hMA; omega)
  let p1 := (encodeNat c.ancillas ++ [OutSym.sep]).length
  rw [show ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 = p1 by simp [p1]] at r1
  let ρ1 := setR (init0 n) rANC c.ancillas
  have hc1 : Clean ρ1 := hc0.setR rANC (by decide) _
  have r2 := readN_spec (w := w) B rOQ (by decide) ρ1 hc1
    (by simp (disch := decide) only [ρ1, setR_other]; exact hz0 rOQ (by decide))
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by have := c.output.isLt; unfold Ms at hMA; omega)
  let ph := (encodeHeader c.ancillas c.output.val).length
  rw [show p1 + (encodeNat c.output.val).length + 1 = ph by simp [ph, p1, encodeHeader]; omega] at r2
  let ρ2 := setR ρ1 rOQ c.output.val
  have hc2 : Clean ρ2 := hc1.setR rOQ (by decide) _
  have hphB : ph ≤ B := by
    have : ph ≤ w.length := by simp [ph, w, encodeQuantumCircuit]
    unfold w at this; omega
  have hSetM := setE_to (w := w) B rM (by decide) eLT_M (by decide) ρ2 ph hc2
    (by simp (disch := decide) only [eLT_M, Ex.AllLe, Ex.eval, ρ2, ρ1, setR_other, setR_same]; unfold init0; simp; unfold Ms at hMA; omega)
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rM (by decide))
    (Ms c) (by simp (disch := decide) only [eLT_M, Ex.eval, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  let ρ3 := setR ρ2 rM (Ms c)
  have hc3 : Clean ρ3 := hc2.setR rM (by decide) _
  have hG2 : c.gates.length ≤ (encodeQuantumCircuit c).length := by have := CliffordUniform.length_le_encodeQuantumCircuit c; omega
  have rCnt := srCountSplit_spec c B ρ3 hc3
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same])
    (by simp (disch := decide) only [ρ3, ρ2, setR_other, setR_same])
    (by simp only [ρ3, setR_same]; rfl)
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hz0 rH (by decide))
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hz0 rI1 (by decide))
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hz0 rC1 (by decide))
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hz0 rFL (by decide))
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hz0 rG1 (by decide))
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hz0 rG2 (by decide))
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hz0 rG3 (by decide))
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hz0 rJ (by decide))
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hz0 rPW (by decide))
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hz0 rKK (by decide))
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hz0 srIsSplit (by decide))
    ph hphB (by unfold Ms at hMA; omega)
  have rLay := srLayout_spec (w := w) c B
    (if n + c.ancillas = 0 then ph else w.length) (by omega)
  refine ((r0.seq (r1.seq (r2.seq (hSetM.seq (rCnt.seq rLay))))).mono ?_).out (by simp)
  have hrew : w.length + 2 ≤ cb B 3 4 :=
    Nat.le_trans (by omega) (Nat.le_trans (cb_lin (B := B) 1 2 (show w.length ≤ B by unfold w; omega)) (cb_d (by omega)))
  have h200 : cb B 200 2 ≤ cb B 200 4 := cb_d (by omega)
  have h600 : cb B 600 2 ≤ cb B 600 4 := cb_d (by omega)
  have h7000 : cb B 7000 2 ≤ cb B 7000 4 := cb_d (by omega)
  unfold cb at hrew h200 h600 h7000 ⊢; omega

/-! ### 4.2 Header & Initial One-Hot Emission -/

private theorem srHeader_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + As c) + 100 + (encodeQuantumCircuit c).length ≤ B) (p : Nat) :
    Runs (encodeQuantumCircuit c) ltHeader (SRG c) p (SRG c) p (cb B 1000 2)
      (encodeHeader (As c) (OUTs c)) := by
  let w := encodeQuantumCircuit c
  obtain ⟨_, _, _, _, _, _, _, _, _, hOCA⟩ := sr_bounds c
  have hz : ∀ r ∈ scratch, SRG c r = 0 := SRG_clean c
  have e1 := emitN_spec (w := w) B rA (by decide) (by decide) (SRG c) p
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (by rw [SRG_A]; omega)
  have e2 := Runs.emit (w := w) .sep (SRG c) p
  have e3 := emitN_spec (w := w) B rOC (by decide) (by decide) (SRG c) p
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (by rw [SRG_OC]; omega)
  have e4 := Runs.emit (w := w) .sep (SRG c) p
  refine ((e1.seq (e2.seq (e3.seq e4))).mono ?_).out ?_
  · have h1 : cb B 104 1 ≤ cb B 104 2 := cb_d (by omega)
    have h2 : 1 ≤ cb B 1 2 := le_cb B 1 2
    unfold cb at h1 h2 ⊢; omega
  · simp [encodeHeader, SRG_A, SRG_OC]

private theorem srInitOH_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + As c) + 100 + (encodeQuantumCircuit c).length ≤ B) (p : Nat) :
    Runs (encodeQuantumCircuit c) (notM eInitOH) (SRG c) p (SRG c) p (cb B 4000 2)
      (E (Ws c) (notG (1 + Vs c))) := by
  let w := encodeQuantumCircuit c
  obtain ⟨_, _, hVA, _, _, _, _, _, _, _⟩ := sr_bounds c
  have h := notM_spec (w := w) B eInitOH small_eInitOH (SRG c) p (SRG_clean c)
    (by simp only [eInitOH, Ex.AllLe, Ex.eval, SRG_V]; omega)
    (by simp only [eInitOH, Ex.eval, SRG_V, SRG_W]; unfold Ws; omega)
  rw [SRG_W] at h
  exact (h.mono (by unfold cb; omega)).out (by simp [eInitOH, Ex.eval, SRG_V])


abbrev srNG  : Rg := 17
abbrev srCur : Rg := 18

/-! ### 4.3 Gate Fetcher `srFetchGate` -/

def gateTag {m : Nat} : QGate m → Nat
  | .x _ => 1
  | .cnot _ _ _ => 2
  | .toffoli _ _ _ _ _ => 3
  | .h _ => 4

def gateArg1 {m : Nat} : QGate m → Nat
  | .x _ => 0
  | .cnot c _ _ => c.val
  | .toffoli a _ _ _ _ => a.val
  | .h _ => 0

def gateArg2 {m : Nat} : QGate m → Nat
  | .x _ => 0
  | .cnot _ _ _ => 0
  | .toffoli _ b _ _ _ => b.val
  | .h _ => 0

def gateArg3 {m : Nat} : QGate m → Nat
  | .x t => t.val
  | .cnot _ t _ => t.val
  | .toffoli _ _ t _ _ => t.val
  | .h t => t.val

/-- Fetch gate `c.gates[rem]` (where `rem = ρ srNG`) into `(srTag, srA1, srA2, srA3)`,
    leaving `srCur = 0` and tape head at `w.length`. -/
def srFetchGate : Stmt NR :=
  .seq .rewind
    (.seq srSkipHdr
      (.seq
        (scan
          (.seq (ifE (eDiffReg srCur srNG)
            (.seq (.inc srTag) (setE srA3 (.reg rG3))) .skip) (.inc srCur))
          (.seq (ifE (eDiffReg srCur srNG)
            (.seq (.inc srTag) (.seq (.inc srTag)
              (.seq (setE srA1 (.reg rG1)) (setE srA3 (.reg rG3))))) .skip) (.inc srCur))
          (.seq (ifE (eDiffReg srCur srNG)
            (.seq (.inc srTag) (.seq (.inc srTag) (.seq (.inc srTag)
              (.seq (setE srA1 (.reg rG1)) (.seq (setE srA2 (.reg rG2)) (setE srA3 (.reg rG3))))))) .skip) (.inc srCur))
          (.seq (ifE (eDiffReg srCur srNG)
            (.seq (.inc srTag) (.seq (.inc srTag) (.seq (.inc srTag) (.seq (.inc srTag)
              (setE srA3 (.reg rG3)))))) .skip) (.inc srCur)))
        (clear srCur)))

private def nxFetch {m : Nat} (rem : Nat) (g : QGate m) (st : Nat × Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat × Nat :=
  if st.1 = rem then (st.1 + 1, gateTag g, gateArg1 g, gateArg2 g, gateArg3 g)
  else (st.1 + 1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2)

private theorem scanFold_nxFetch {m : Nat} (rem : Nat) :
    ∀ (gs : List (QGate m)) (cur t a1 a2 a3 : Nat),
      scanFold (nxFetch rem) gs (cur, t, a1, a2, a3) =
        if h : cur ≤ rem ∧ rem < cur + gs.length then
          let g := gs[rem - cur]'(by omega)
          (cur + gs.length, gateTag g, gateArg1 g, gateArg2 g, gateArg3 g)
        else
          (cur + gs.length, t, a1, a2, a3) := by
  intro gs; induction gs with
  | nil =>
    intro cur t a1 a2 a3
    simp only [scanFold, List.length_nil, Nat.add_zero]
    rw [dite_eq_right (by omega)]
  | cons g rest ih =>
    intro cur t a1 a2 a3
    simp only [scanFold, nxFetch, List.length_cons]
    by_cases hcr : cur = rem
    · subst hcr
      simp only [↓reduceIte, ih]
      have hnot : ¬(cur + 1 ≤ cur ∧ cur < cur + 1 + rest.length) := by omega
      have hyes : cur ≤ cur ∧ cur < cur + (rest.length + 1) := by omega
      simp only [hnot, hyes, ↓reduceDIte, Nat.sub_self, List.getElem_cons_zero]
      congr 1; omega
    · simp only [hcr, ↓reduceIte, ih]
      by_cases h1 : cur + 1 ≤ rem ∧ rem < cur + 1 + rest.length
      · have h2 : cur ≤ rem ∧ rem < cur + (rest.length + 1) := by omega
        rw [dite_eq_left h1, dite_eq_left h2]
        have hidx : rem - cur = (rem - (cur + 1)) + 1 := by omega
        have hget : (g :: rest)[rem - cur]'(by simp; omega) = rest[rem - (cur + 1)]'(by omega) := by
          simp [hidx]
        simp only [hget, show cur + 1 + rest.length = cur + (rest.length + 1) by omega]
      · have h2 : ¬(cur ≤ rem ∧ rem < cur + (rest.length + 1)) := by omega
        rw [dite_eq_right h1, dite_eq_right h2]
        simp only [show cur + 1 + rest.length = cur + (rest.length + 1) by omega]

private theorem srFetchGate_spec {n : Nat} (c : QuantumCircuit n) (B rem : Nat)
    (hrem : rem < c.gates.length)
    (σ : Regs NR) (hc : Clean σ)
    (hNG : σ srNG = rem) (hCur : σ srCur = 0)
    (hTag : σ srTag = 0) (hA1 : σ srA1 = 0) (hA2 : σ srA2 = 0) (hA3 : σ srA3 = 0)
    (hFL : σ rFL = 0) (hG1 : σ rG1 = 0) (hG2 : σ rG2 = 0) (hG3 : σ rG3 = 0)
    (p : Nat) (hp : p ≤ B)
    (hB : 10 * (n + c.ancillas) + 10 * c.gates.length + 100 + (encodeQuantumCircuit c).length ≤ B) :
    let g := c.gates[rem]
    Runs (encodeQuantumCircuit c) srFetchGate σ p
      (setR (setR (setR (setR σ srTag (gateTag g)) srA1 (gateArg1 g)) srA2 (gateArg2 g)) srA3 (gateArg3 g))
      (encodeQuantumCircuit c).length (cb B 10000 3) [] := by
  intro g
  let w := encodeQuantumCircuit c
  have hpre : w = encodeHeader c.ancillas c.output.val ++ encodeQuantumGates c.gates := rfl
  have hm : n + c.ancillas ≤ B := by omega
  have hlen : c.gates.length + 1 ≤ B := by omega
  have hOutNil : ∀ (gs : List (QGate (n + c.ancillas))) (st : Nat × Nat × Nat × Nat × Nat),
      scanOut (fun (_ : QGate (n + c.ancillas)) (_ : Nat × Nat × Nat × Nat × Nat) => ([] : List OutSym))
        (nxFetch rem) gs st = [] := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons _ _ ih => intro _; rw [scanOut, ih]; rfl
  let St : Nat × Nat × Nat × Nat × Nat → Regs NR := fun st =>
    setR (setR (setR (setR (setR σ srCur st.1) srTag st.2.1) srA1 st.2.2.1) srA2 st.2.2.2.1) srA3 st.2.2.2.2
  have hSt_clean : ∀ st, Clean (St st) := fun st =>
    ((((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hInv : ∀ (gs : List (QGate (n + c.ancillas))) (st : Nat × Nat × Nat × Nat × Nat),
      (st.1 + gs.length ≤ c.gates.length ∧ (st.1 ≤ rem → st.2 = (0, 0, 0, 0))) →
      ∀ (a : QGate (n + c.ancillas)) (rest : List (QGate (n + c.ancillas))),
        gs = a :: rest →
        (nxFetch rem a st).1 + rest.length ≤ c.gates.length ∧
          ((nxFetch rem a st).1 ≤ rem → (nxFetch rem a st).2 = (0, 0, 0, 0)) := by
    intro gs st ⟨h1, h2⟩ a rest hgs
    subst hgs; simp only [List.length_cons] at h1
    unfold nxFetch
    by_cases hcr : st.1 = rem
    · simp only [hcr, ↓reduceIte]; exact ⟨by omega, fun h => by omega⟩
    · simp only [hcr, ↓reduceIte]; exact ⟨by omega, fun h => h2 (by omega)⟩
  have hrew := Runs.rewind (w := w) σ p
  have hsk := srSkipHdr_spec c B σ hc hFL (by omega)
  have hsc := scan_spec (w := w) B 6000 2 (by decide)
    (.seq (ifE (eDiffReg srCur srNG) (.seq (.inc srTag) (setE srA3 (.reg rG3))) .skip) (.inc srCur))
    (.seq (ifE (eDiffReg srCur srNG) (.seq (.inc srTag) (.seq (.inc srTag)
      (.seq (setE srA1 (.reg rG1)) (setE srA3 (.reg rG3))))) .skip) (.inc srCur))
    (.seq (ifE (eDiffReg srCur srNG) (.seq (.inc srTag) (.seq (.inc srTag) (.seq (.inc srTag)
      (.seq (setE srA1 (.reg rG1)) (.seq (setE srA2 (.reg rG2)) (setE srA3 (.reg rG3))))))) .skip) (.inc srCur))
    (.seq (ifE (eDiffReg srCur srNG) (.seq (.inc srTag) (.seq (.inc srTag) (.seq (.inc srTag) (.seq (.inc srTag)
      (setE srA3 (.reg rG3)))))) .skip) (.inc srCur))
    St (nxFetch rem) (fun _ _ => []) hSt_clean
    (fun st => by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [St, setR_other] <;> assumption)
    hm
    (fun gs st => st.1 + gs.length ≤ c.gates.length ∧ (st.1 ≤ rem → st.2 = (0, 0, 0, 0)))
    (fun a rest st h => hInv (a :: rest) st h a rest rfl)
    -- X case
    (fun rest st t p0 ⟨h1, h2⟩ => by
      let ρ := setR (setR (St st) rFL 1) rG3 t.val
      have hcρ : Clean ρ := ((hSt_clean st).setR _ (by decide) _).setR _ (by decide) _
      have hCurv : ρ srCur = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hNGv : ρ srNG = rem := by simp (disch := decide) only [ρ, St, setR_other, hNG]
      have hG3v : ρ rG3 = t.val := by simp only [ρ, setR_same]
      have hif := ifE_sr (w := w) B (eDiffReg srCur srNG) (by decide) (by decide) (by decide)
        (.seq (.inc srTag) (setE srA3 (.reg rG3))) .skip ρ
        (if st.1 = rem then setR (setR ρ srTag 1) srA3 t.val else ρ) p0 p0 (cb B 700 2) [] hcρ
        (by simp only [eDiffReg, Ex.AllLe, Ex.eval, hCurv, hNGv]; simp only [List.length_cons] at h1; omega)
        (fun h0 => by
          have heq : st.1 = rem := by have := (eDiffReg_eval srCur srNG ρ).mp h0; rw [hCurv, hNGv] at this; exact this
          have hz := h2 (by omega)
          have hT0 : ρ srTag = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]; exact congrArg Prod.fst hz
          have hA30 : ρ srA3 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]; exact congrArg (fun x => x.2.2.2) hz
          simp only [heq, ↓reduceIte]
          have s1 := Runs.inc (w := w) srTag ρ p0
          rw [hT0] at s1
          have s2 := setE_to (w := w) B srA3 (by decide) (.reg rG3) (by decide) (setR ρ srTag 1) p0
            (hcρ.setR _ (by decide) _) (by simp (disch := decide) only [Ex.AllLe, setR_other, hG3v]; omega)
            (by simp (disch := decide) only [setR_other, hA30]) t.val
            (by simp (disch := decide) only [Ex.eval, setR_other, hG3v]) (by decide)
          exact (s1.seq s2).mono (by
            have h1' := cb_d (B := B) (c := 1) (show 0 ≤ 2 by decide)
            unfold cb at h1' ⊢; simp only [Nat.pow_zero, Nat.mul_one] at h1'; omega))
        (fun hne => by
          have hne' : st.1 ≠ rem := fun heq => hne ((eDiffReg_eval srCur srNG ρ).mpr (by rw [hCurv, hNGv, heq]))
          simp only [hne', ↓reduceIte]; exact (Runs.skip ρ p0).mono (Nat.zero_le _))
      let ρ' := if st.1 = rem then setR (setR ρ srTag 1) srA3 t.val else ρ
      have hinc := Runs.inc (w := w) srCur ρ' p0
      have hfin : setR ρ' srCur (ρ' srCur + 1) = setR (setR (St (nxFetch rem (.x t) st)) rFL 1) rG3 t.val := by
        dsimp only [ρ', nxFetch]
        by_cases hcr : st.1 = rem
        · have hz := h2 (by omega)
          have hz1 : st.2.2.1 = 0 := congrArg (fun x => x.2.1) hz
          have hz2 : st.2.2.2.1 = 0 := congrArg (fun x => x.2.2.1) hz
          simp only [hcr, ↓reduceIte, gateTag, gateArg1, gateArg2, gateArg3]
          have hC' : (setR (setR ρ srTag 1) srA3 t.val) srCur = rem := by
            simp (disch := decide) only [setR_other, hCurv, hcr]
          rw [hC']
          funext u
          by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA3 : u = srA3; · subst huA3; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases huA2 : u = srA2; · subst huA2; simp (disch := decide) only [ρ, St, setR_same, setR_other, hz2]
          by_cases huA1 : u = srA1; · subst huA1; simp (disch := decide) only [ρ, St, setR_same, setR_other, hz1]
          by_cases huT : u = srTag; · subst huT; simp (disch := decide) only [St, setR_same, setR_other]
          simp only [ρ, St, setR_other _ _ huC, setR_other _ _ hu3, setR_other _ _ huF,
            setR_other _ _ huA3, setR_other _ _ huA2, setR_other _ _ huA1, setR_other _ _ huT]
        · simp only [hcr, ↓reduceIte, hCurv]
          funext u
          by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA3 : u = srA3; · subst huA3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA2 : u = srA2; · subst huA2; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA1 : u = srA1; · subst huA1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huT : u = srTag; · subst huT; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          simp only [ρ, St, setR_other _ _ huC, setR_other _ _ hu3, setR_other _ _ huF,
            setR_other _ _ huA3, setR_other _ _ huA2, setR_other _ _ huA1, setR_other _ _ huT]
      rw [hfin] at hinc
      refine ((hif.seq hinc).mono ?_).out (by simp)
      have h1' := cb_d (B := B) (c := 1) (show 0 ≤ 2 by decide)
      unfold cb at h1' ⊢; simp only [Nat.pow_zero, Nat.mul_one] at h1'; omega)
    -- CNOT case
    (fun rest st c1 t _ p0 ⟨h1, h2⟩ => by
      let ρ := setR (setR (setR (St st) rFL 1) rG1 c1.val) rG3 t.val
      have hcρ : Clean ρ := (((hSt_clean st).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hCurv : ρ srCur = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hNGv : ρ srNG = rem := by simp (disch := decide) only [ρ, St, setR_other, hNG]
      have hG1v : ρ rG1 = c1.val := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hG3v : ρ rG3 = t.val := by simp only [ρ, setR_same]
      have hif := ifE_sr (w := w) B (eDiffReg srCur srNG) (by decide) (by decide) (by decide)
        (.seq (.inc srTag) (.seq (.inc srTag) (.seq (setE srA1 (.reg rG1)) (setE srA3 (.reg rG3))))) .skip ρ
        (if st.1 = rem then setR (setR (setR ρ srTag 2) srA1 c1.val) srA3 t.val else ρ) p0 p0 (cb B 1400 2) [] hcρ
        (by simp only [eDiffReg, Ex.AllLe, Ex.eval, hCurv, hNGv]; simp only [List.length_cons] at h1; omega)
        (fun h0 => by
          have heq : st.1 = rem := by have := (eDiffReg_eval srCur srNG ρ).mp h0; rw [hCurv, hNGv] at this; exact this
          have hz := h2 (by omega)
          have hT0 : ρ srTag = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]; exact congrArg Prod.fst hz
          have hA10 : ρ srA1 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]; exact congrArg (fun x => x.2.1) hz
          have hA30 : ρ srA3 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]; exact congrArg (fun x => x.2.2.2) hz
          simp only [heq, ↓reduceIte]
          have s1 := Runs.inc (w := w) srTag ρ p0; rw [hT0] at s1
          have s2 := Runs.inc (w := w) srTag (setR ρ srTag 1) p0
          have s2' : setR (setR ρ srTag 1) srTag ((setR ρ srTag 1) srTag + 1) = setR ρ srTag 2 := by
            funext u; by_cases hu : u = srTag <;> simp [hu, setR]
          rw [s2'] at s2
          have s3 := setE_to (w := w) B srA1 (by decide) (.reg rG1) (by decide) (setR ρ srTag 2) p0
            (hcρ.setR _ (by decide) _) (by simp (disch := decide) only [Ex.AllLe, setR_other, hG1v]; omega)
            (by simp (disch := decide) only [setR_other, hA10]) c1.val
            (by simp (disch := decide) only [Ex.eval, setR_other, hG1v]) (by decide)
          have s4 := setE_to (w := w) B srA3 (by decide) (.reg rG3) (by decide) (setR (setR ρ srTag 2) srA1 c1.val) p0
            ((hcρ.setR _ (by decide) _).setR _ (by decide) _)
            (by simp (disch := decide) only [Ex.AllLe, setR_other, hG3v]; omega)
            (by simp (disch := decide) only [setR_other, hA30]) t.val
            (by simp (disch := decide) only [Ex.eval, setR_other, hG3v]) (by decide)
          exact ((s1.seq (s2.seq (s3.seq s4))).mono (by
            have h1' := cb_d (B := B) (c := 2) (show 0 ≤ 2 by decide)
            unfold cb at h1' ⊢; simp only [Nat.pow_zero, Nat.mul_one] at h1'; omega)).out (by simp))
        (fun hne => by
          have hne' : st.1 ≠ rem := fun heq => hne ((eDiffReg_eval srCur srNG ρ).mpr (by rw [hCurv, hNGv, heq]))
          simp only [hne', ↓reduceIte]; exact (Runs.skip ρ p0).mono (Nat.zero_le _))
      let ρ' := if st.1 = rem then setR (setR (setR ρ srTag 2) srA1 c1.val) srA3 t.val else ρ
      have hinc := Runs.inc (w := w) srCur ρ' p0
      have hfin : setR ρ' srCur (ρ' srCur + 1) = setR (setR (setR (St (nxFetch rem (.cnot c1 t ‹_›) st)) rFL 1) rG1 c1.val) rG3 t.val := by
        dsimp only [ρ', nxFetch]
        by_cases hcr : st.1 = rem
        · have hz := h2 (by omega)
          have hz2 : st.2.2.2.1 = 0 := congrArg (fun x => x.2.2.1) hz
          simp only [hcr, ↓reduceIte, gateTag, gateArg1, gateArg2, gateArg3]
          have hC' : (setR (setR (setR ρ srTag 2) srA1 c1.val) srA3 t.val) srCur = rem := by
            simp (disch := decide) only [setR_other, hCurv, hcr]
          rw [hC']
          funext u
          by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases hu1 : u = rG1; · subst hu1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA3 : u = srA3; · subst huA3; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases huA2 : u = srA2; · subst huA2; simp (disch := decide) only [ρ, St, setR_same, setR_other, hz2]
          by_cases huA1 : u = srA1; · subst huA1; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases huT : u = srTag; · subst huT; simp (disch := decide) only [St, setR_same, setR_other]
          simp only [ρ, St, setR_other _ _ huC, setR_other _ _ hu3, setR_other _ _ hu1, setR_other _ _ huF,
            setR_other _ _ huA3, setR_other _ _ huA2, setR_other _ _ huA1, setR_other _ _ huT]
        · simp only [hcr, ↓reduceIte, hCurv]
          funext u
          by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases hu1 : u = rG1; · subst hu1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA3 : u = srA3; · subst huA3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA2 : u = srA2; · subst huA2; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA1 : u = srA1; · subst huA1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huT : u = srTag; · subst huT; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          simp only [ρ, St, setR_other _ _ huC, setR_other _ _ hu3, setR_other _ _ hu1, setR_other _ _ huF,
            setR_other _ _ huA3, setR_other _ _ huA2, setR_other _ _ huA1, setR_other _ _ huT]
      rw [hfin] at hinc
      refine ((hif.seq hinc).mono ?_).out (by simp)
      have h1' := cb_d (B := B) (c := 1) (show 0 ≤ 2 by decide)
      unfold cb at h1' ⊢; simp only [Nat.pow_zero, Nat.mul_one] at h1'; omega)
    -- Toffoli case
    (fun rest st c1 c2 t _ _ p0 ⟨h1, h2⟩ => by
      let ρ := setR (setR (setR (setR (St st) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val
      have hcρ : Clean ρ := ((((hSt_clean st).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hCurv : ρ srCur = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hNGv : ρ srNG = rem := by simp (disch := decide) only [ρ, St, setR_other, hNG]
      have hG1v : ρ rG1 = c1.val := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hG2v : ρ rG2 = c2.val := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hG3v : ρ rG3 = t.val := by simp only [ρ, setR_same]
      have hif := ifE_sr (w := w) B (eDiffReg srCur srNG) (by decide) (by decide) (by decide)
        (.seq (.inc srTag) (.seq (.inc srTag) (.seq (.inc srTag)
          (.seq (setE srA1 (.reg rG1)) (.seq (setE srA2 (.reg rG2)) (setE srA3 (.reg rG3))))))) .skip ρ
        (if st.1 = rem then setR (setR (setR (setR ρ srTag 3) srA1 c1.val) srA2 c2.val) srA3 t.val else ρ)
        p0 p0 (cb B 2100 2) [] hcρ
        (by simp only [eDiffReg, Ex.AllLe, Ex.eval, hCurv, hNGv]; simp only [List.length_cons] at h1; omega)
        (fun h0 => by
          have heq : st.1 = rem := by have := (eDiffReg_eval srCur srNG ρ).mp h0; rw [hCurv, hNGv] at this; exact this
          have hz := h2 (by omega)
          have hT0 : ρ srTag = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]; exact congrArg Prod.fst hz
          have hA10 : ρ srA1 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]; exact congrArg (fun x => x.2.1) hz
          have hA20 : ρ srA2 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]; exact congrArg (fun x => x.2.2.1) hz
          have hA30 : ρ srA3 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]; exact congrArg (fun x => x.2.2.2) hz
          simp only [heq, ↓reduceIte]
          have s1 := Runs.inc (w := w) srTag ρ p0; rw [hT0] at s1
          have s2 := Runs.inc (w := w) srTag (setR ρ srTag 1) p0
          have s2' : setR (setR ρ srTag 1) srTag ((setR ρ srTag 1) srTag + 1) = setR ρ srTag 2 := by
            funext u; by_cases hu : u = srTag <;> simp [hu, setR]
          rw [s2'] at s2
          have s3 := Runs.inc (w := w) srTag (setR ρ srTag 2) p0
          have s3' : setR (setR ρ srTag 2) srTag ((setR ρ srTag 2) srTag + 1) = setR ρ srTag 3 := by
            funext u; by_cases hu : u = srTag <;> simp [hu, setR]
          rw [s3'] at s3
          have s4 := setE_to (w := w) B srA1 (by decide) (.reg rG1) (by decide) (setR ρ srTag 3) p0
            (hcρ.setR _ (by decide) _) (by simp (disch := decide) only [Ex.AllLe, setR_other, hG1v]; omega)
            (by simp (disch := decide) only [setR_other, hA10]) c1.val
            (by simp (disch := decide) only [Ex.eval, setR_other, hG1v]) (by decide)
          have s5 := setE_to (w := w) B srA2 (by decide) (.reg rG2) (by decide) (setR (setR ρ srTag 3) srA1 c1.val) p0
            ((hcρ.setR _ (by decide) _).setR _ (by decide) _)
            (by simp (disch := decide) only [Ex.AllLe, setR_other, hG2v]; omega)
            (by simp (disch := decide) only [setR_other, hA20]) c2.val
            (by simp (disch := decide) only [Ex.eval, setR_other, hG2v]) (by decide)
          have s6 := setE_to (w := w) B srA3 (by decide) (.reg rG3) (by decide) (setR (setR (setR ρ srTag 3) srA1 c1.val) srA2 c2.val) p0
            (((hcρ.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
            (by simp (disch := decide) only [Ex.AllLe, setR_other, hG3v]; omega)
            (by simp (disch := decide) only [setR_other, hA30]) t.val
            (by simp (disch := decide) only [Ex.eval, setR_other, hG3v]) (by decide)
          exact ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq s6))))).mono (by
            have h1' := cb_d (B := B) (c := 3) (show 0 ≤ 2 by decide)
            unfold cb at h1' ⊢; simp only [Nat.pow_zero, Nat.mul_one] at h1'; omega)).out (by simp))
        (fun hne => by
          have hne' : st.1 ≠ rem := fun heq => hne ((eDiffReg_eval srCur srNG ρ).mpr (by rw [hCurv, hNGv, heq]))
          simp only [hne', ↓reduceIte]; exact (Runs.skip ρ p0).mono (Nat.zero_le _))
      let ρ' := if st.1 = rem then setR (setR (setR (setR ρ srTag 3) srA1 c1.val) srA2 c2.val) srA3 t.val else ρ
      have hinc := Runs.inc (w := w) srCur ρ' p0
      have hfin : setR ρ' srCur (ρ' srCur + 1) = setR (setR (setR (setR (St (nxFetch rem (.toffoli c1 c2 t ‹_› ‹_›) st)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val := by
        dsimp only [ρ', nxFetch]
        by_cases hcr : st.1 = rem
        · simp only [hcr, ↓reduceIte, gateTag, gateArg1, gateArg2, gateArg3]
          have hC' : (setR (setR (setR (setR ρ srTag 3) srA1 c1.val) srA2 c2.val) srA3 t.val) srCur = rem := by
            simp (disch := decide) only [setR_other, hCurv, hcr]
          rw [hC']
          funext u
          by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases hu2 : u = rG2; · subst hu2; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases hu1 : u = rG1; · subst hu1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA3 : u = srA3; · subst huA3; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases huA2 : u = srA2; · subst huA2; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases huA1 : u = srA1; · subst huA1; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases huT : u = srTag; · subst huT; simp (disch := decide) only [St, setR_same, setR_other]
          simp only [ρ, St, setR_other _ _ huC, setR_other _ _ hu3, setR_other _ _ hu2, setR_other _ _ hu1, setR_other _ _ huF,
            setR_other _ _ huA3, setR_other _ _ huA2, setR_other _ _ huA1, setR_other _ _ huT]
        · simp only [hcr, ↓reduceIte, hCurv]
          funext u
          by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases hu2 : u = rG2; · subst hu2; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases hu1 : u = rG1; · subst hu1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA3 : u = srA3; · subst huA3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA2 : u = srA2; · subst huA2; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA1 : u = srA1; · subst huA1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huT : u = srTag; · subst huT; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          simp only [ρ, St, setR_other _ _ huC, setR_other _ _ hu3, setR_other _ _ hu2, setR_other _ _ hu1, setR_other _ _ huF,
            setR_other _ _ huA3, setR_other _ _ huA2, setR_other _ _ huA1, setR_other _ _ huT]
      rw [hfin] at hinc
      refine ((hif.seq hinc).mono ?_).out (by simp)
      have h1' := cb_d (B := B) (c := 1) (show 0 ≤ 2 by decide)
      unfold cb at h1' ⊢; simp only [Nat.pow_zero, Nat.mul_one] at h1'; omega)
    -- H case
    (fun rest st t p0 ⟨h1, h2⟩ => by
      let ρ := setR (setR (St st) rFL 1) rG3 t.val
      have hcρ : Clean ρ := ((hSt_clean st).setR _ (by decide) _).setR _ (by decide) _
      have hCurv : ρ srCur = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hNGv : ρ srNG = rem := by simp (disch := decide) only [ρ, St, setR_other, hNG]
      have hG3v : ρ rG3 = t.val := by simp only [ρ, setR_same]
      have hif := ifE_sr (w := w) B (eDiffReg srCur srNG) (by decide) (by decide) (by decide)
        (.seq (.inc srTag) (.seq (.inc srTag) (.seq (.inc srTag) (.seq (.inc srTag) (setE srA3 (.reg rG3)))))) .skip ρ
        (if st.1 = rem then setR (setR ρ srTag 4) srA3 t.val else ρ) p0 p0 (cb B 700 2) [] hcρ
        (by simp only [eDiffReg, Ex.AllLe, Ex.eval, hCurv, hNGv]; simp only [List.length_cons] at h1; omega)
        (fun h0 => by
          have heq : st.1 = rem := by have := (eDiffReg_eval srCur srNG ρ).mp h0; rw [hCurv, hNGv] at this; exact this
          have hz := h2 (by omega)
          have hT0 : ρ srTag = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]; exact congrArg Prod.fst hz
          have hA30 : ρ srA3 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]; exact congrArg (fun x => x.2.2.2) hz
          simp only [heq, ↓reduceIte]
          have s1 := Runs.inc (w := w) srTag ρ p0; rw [hT0] at s1
          have s2 := Runs.inc (w := w) srTag (setR ρ srTag 1) p0
          have s2' : setR (setR ρ srTag 1) srTag ((setR ρ srTag 1) srTag + 1) = setR ρ srTag 2 := by
            funext u; by_cases hu : u = srTag <;> simp [hu, setR]
          rw [s2'] at s2
          have s3 := Runs.inc (w := w) srTag (setR ρ srTag 2) p0
          have s3' : setR (setR ρ srTag 2) srTag ((setR ρ srTag 2) srTag + 1) = setR ρ srTag 3 := by
            funext u; by_cases hu : u = srTag <;> simp [hu, setR]
          rw [s3'] at s3
          have s4 := Runs.inc (w := w) srTag (setR ρ srTag 3) p0
          have s4' : setR (setR ρ srTag 3) srTag ((setR ρ srTag 3) srTag + 1) = setR ρ srTag 4 := by
            funext u; by_cases hu : u = srTag <;> simp [hu, setR]
          rw [s4'] at s4
          have s5 := setE_to (w := w) B srA3 (by decide) (.reg rG3) (by decide) (setR ρ srTag 4) p0
            (hcρ.setR _ (by decide) _) (by simp (disch := decide) only [Ex.AllLe, setR_other, hG3v]; omega)
            (by simp (disch := decide) only [setR_other, hA30]) t.val
            (by simp (disch := decide) only [Ex.eval, setR_other, hG3v]) (by decide)
          exact ((s1.seq (s2.seq (s3.seq (s4.seq s5)))).mono (by
            have h1' := cb_d (B := B) (c := 4) (show 0 ≤ 2 by decide)
            unfold cb at h1' ⊢; simp only [Nat.pow_zero, Nat.mul_one] at h1'; omega)).out (by simp))
        (fun hne => by
          have hne' : st.1 ≠ rem := fun heq => hne ((eDiffReg_eval srCur srNG ρ).mpr (by rw [hCurv, hNGv, heq]))
          simp only [hne', ↓reduceIte]; exact (Runs.skip ρ p0).mono (Nat.zero_le _))
      let ρ' := if st.1 = rem then setR (setR ρ srTag 4) srA3 t.val else ρ
      have hinc := Runs.inc (w := w) srCur ρ' p0
      have hfin : setR ρ' srCur (ρ' srCur + 1) = setR (setR (St (nxFetch rem (.h t) st)) rFL 1) rG3 t.val := by
        dsimp only [ρ', nxFetch]
        by_cases hcr : st.1 = rem
        · have hz := h2 (by omega)
          have hz1 : st.2.2.1 = 0 := congrArg (fun x => x.2.1) hz
          have hz2 : st.2.2.2.1 = 0 := congrArg (fun x => x.2.2.1) hz
          simp only [hcr, ↓reduceIte, gateTag, gateArg1, gateArg2, gateArg3]
          have hC' : (setR (setR ρ srTag 4) srA3 t.val) srCur = rem := by
            simp (disch := decide) only [setR_other, hCurv, hcr]
          rw [hC']
          funext u
          by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA3 : u = srA3; · subst huA3; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases huA2 : u = srA2; · subst huA2; simp (disch := decide) only [ρ, St, setR_same, setR_other, hz2]
          by_cases huA1 : u = srA1; · subst huA1; simp (disch := decide) only [ρ, St, setR_same, setR_other, hz1]
          by_cases huT : u = srTag; · subst huT; simp (disch := decide) only [St, setR_same, setR_other]
          simp only [ρ, St, setR_other _ _ huC, setR_other _ _ hu3, setR_other _ _ huF,
            setR_other _ _ huA3, setR_other _ _ huA2, setR_other _ _ huA1, setR_other _ _ huT]
        · simp only [hcr, ↓reduceIte, hCurv]
          funext u
          by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA3 : u = srA3; · subst huA3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA2 : u = srA2; · subst huA2; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA1 : u = srA1; · subst huA1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huT : u = srTag; · subst huT; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          simp only [ρ, St, setR_other _ _ huC, setR_other _ _ hu3, setR_other _ _ huF,
            setR_other _ _ huA3, setR_other _ _ huA2, setR_other _ _ huA1, setR_other _ _ huT]
      rw [hfin] at hinc
      refine ((hif.seq hinc).mono ?_).out (by simp)
      have h1' := cb_d (B := B) (c := 1) (show 0 ≤ 2 by decide)
      unfold cb at h1' ⊢; simp only [Nat.pow_zero, Nat.mul_one] at h1'; omega)
    c.gates (0, 0, 0, 0, 0) (encodeHeader c.ancillas c.output.val) hpre hlen ⟨by omega, fun _ => rfl⟩
  rw [hOutNil, scanFold_nxFetch] at hsc
  have hcond : 0 ≤ rem ∧ rem < 0 + c.gates.length := by omega
  rw [dite_eq_left hcond] at hsc
  simp only [Nat.sub_zero, Nat.zero_add] at hsc
  have hSt0 : St (0, 0, 0, 0, 0) = σ := by
    dsimp only [St]
    rw [setR_of_eq _ _ _ hCur, setR_of_eq _ _ _ hTag, setR_of_eq _ _ _ hA1,
      setR_of_eq _ _ _ hA2, setR_of_eq _ _ _ hA3]
  rw [hSt0] at hsc
  let ρEnd := St (c.gates.length, gateTag g, gateArg1 g, gateArg2 g, gateArg3 g)
  have hcl := clear_spec (w := w) srCur ρEnd w.length
  have hCurEnd : ρEnd srCur = c.gates.length := by simp (disch := decide) only [ρEnd, St, setR_other, setR_same]
  have hFinEq : setR ρEnd srCur 0 =
      setR (setR (setR (setR σ srTag (gateTag g)) srA1 (gateArg1 g)) srA2 (gateArg2 g)) srA3 (gateArg3 g) := by
    funext u
    by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [setR_same, setR_other, hCur]
    by_cases huA3 : u = srA3; · subst huA3; simp (disch := decide) only [ρEnd, St, setR_same, setR_other]
    by_cases huA2 : u = srA2; · subst huA2; simp (disch := decide) only [ρEnd, St, setR_same, setR_other]
    by_cases huA1 : u = srA1; · subst huA1; simp (disch := decide) only [ρEnd, St, setR_same, setR_other]
    by_cases huT : u = srTag; · subst huT; simp (disch := decide) only [ρEnd, St, setR_same, setR_other]
    simp only [ρEnd, St, setR_other _ _ huC, setR_other _ _ huA3, setR_other _ _ huA2, setR_other _ _ huA1, setR_other _ _ huT]
  rw [hFinEq] at hcl
  refine ((hrew.seq (hsk.seq (hsc.seq hcl))).mono ?_).out (by simp)
  rw [hCurEnd]
  have h1 := cb_d (B := B) (c := 600) (show 2 ≤ 3 by decide)
  have h2 := cb_d (B := B) (c := 100) (show 1 ≤ 3 by decide)
  unfold cb at h1 h2 ⊢; simp only [Nat.pow_one, show (2 : Nat) + 1 = 3 from rfl] at h2 ⊢; omega


/-! ### 4.4 Wire Query Subroutine `srQueryWire` -/

/-- Helper: in any strictly increasing `Fin m` list, `idxOf? w = some (count of elements < w)`. -/
private theorem idxOf?_eq_count_lt_of_sorted {m : Nat} :
    ∀ (l : List (Fin m)) (w : Fin m),
      l.Pairwise (fun a b => a.val < b.val) → w ∈ l →
      l.idxOf? w = some ((l.filter (fun u => decide (u.val < w.val))).length) := by
  intro l; induction l with
  | nil => intro w _ h; cases h
  | cons a rest ih =>
    intro w hpw hmem
    rw [List.pairwise_cons] at hpw
    obtain ⟨hlt, hpw'⟩ := hpw
    by_cases haw : a = w
    · subst haw
      rw [idxOf?_cons_eq]
      have hnil : (a :: rest).filter (fun u => decide (u.val < a.val)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · simp
        · have := hlt u hu; simp [show ¬(u.val < a.val) by omega]
      rw [hnil]; rfl
    · rw [idxOf?_cons_ne (Ne.symm haw)]
      have hmem' : w ∈ rest := by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | h'
        · exact absurd rfl haw
        · exact h'
      have halt : a.val < w.val := hlt w hmem'
      rw [ih w hpw' hmem']
      simp only [Option.map_some, List.filter_cons, halt, decide_true, ↓reduceIte, List.length_cons]

private theorem finRange_pairwise_lt (m : Nat) :
    (List.finRange m).Pairwise (fun a b => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [hij]

private theorem safeSplitWires_idxOf?_eq_count_lt {n : Nat} (c : QuantumCircuit n)
    (w : Fin (n + c.ancillas)) (hw : w ∈ safeSplitWires c) :
    (safeSplitWires c).idxOf? w =
      some (((safeSplitWires c).filter (fun u => decide (u.val < w.val))).length) :=
  idxOf?_eq_count_lt_of_sorted (safeSplitWires c) w
    ((finRange_pairwise_lt (n + c.ancillas)).filter _) hw

/-- Count split wires `u < w` into `srIdx` (using `rI2, rC2`). -/
def srCountIdx (rWire : Rg) : Stmt NR :=
  .seq (setE rC2 (.reg rWire))
    (.seq (.whileNZ rC2
      (.seq (srCheckSplit rI2)
        (.seq (ifE (.reg srIsSplit) .skip (.seq (.inc srIdx) (clear srIsSplit)))
          (.seq (.inc rI2) (.dec rC2)))))
      (clear rI2))

private theorem srCountIdx_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (rWire : Rg) (hwSc : rWire ∉ scratch)
    (σ : Regs NR) (hc : Clean σ)
    (hANC : σ rANC = c.ancillas) (hOQ : σ rOQ = c.output.val)
    (hI2 : σ rI2 = 0) (hC2 : σ rC2 = 0) (hIdx : σ srIdx = 0) (hIS : σ srIsSplit = 0)
    (hFL : σ rFL = 0) (hG1 : σ rG1 = 0) (hG2 : σ rG2 = 0) (hG3 : σ rG3 = 0)
    (hJ : σ rJ = 0) (hPW : σ rPW = 0) (hKK : σ rKK = 0)
    (wire : Fin (n + c.ancillas)) (hWire : σ rWire = wire.val)
    (p : Nat) (hp : p ≤ B)
    (hB : 10 * (n + c.ancillas) + 10 * c.gates.length + 100 + (encodeQuantumCircuit c).length ≤ B) :
    let idx := ((safeSplitWires c).filter (fun u => decide (u.val < wire.val))).length
    Runs (encodeQuantumCircuit c) (srCountIdx rWire) σ p
      (setR σ srIdx idx) (if wire.val = 0 then p else (encodeQuantumCircuit c).length)
      (cb B 20000 4) [] := by
  intro idx
  let w := encodeQuantumCircuit c
  let M := n + c.ancillas
  let pred : Nat → Bool := fun i =>
    if hi : i < M then isSafeSplitWire c ⟨i, hi⟩ && isToffoliControl ⟨i, hi⟩ c.gates else false
  let cnt : Nat → Nat := fun k => ((List.range k).filter pred).length
  have hcnt0 : cnt 0 = 0 := rfl
  have hcntS : ∀ k, cnt (k + 1) = cnt k + if pred k then 1 else 0 := fun k => by
    simp only [cnt, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
      List.filter_nil]
    cases pred k <;> simp
  have hGoodW : Good (.reg rWire) := ⟨fun r hr => by simp only [Ex.regs, List.mem_singleton] at hr; exact hr ▸ hwSc, by simp [Ex.need]⟩
  have hs1 := setE_to (w := w) B rC2 (by decide) (.reg rWire) hGoodW σ p hc
    (by simp only [Ex.AllLe, hWire]; have := wire.isLt; omega) hC2 wire.val
    (by simp [Ex.eval, hWire]) (by simp [Ex.cc, Ex.dd])
  have hloop : ∀ (rem k p0 : Nat), p0 ≤ B → k + rem = wire.val →
      Runs w (.whileNZ rC2
        (.seq (srCheckSplit rI2)
          (.seq (ifE (.reg srIsSplit) .skip (.seq (.inc srIdx) (clear srIsSplit)))
            (.seq (.inc rI2) (.dec rC2)))))
        (setR (setR (setR σ rC2 rem) rI2 k) srIdx (cnt k)) p0
        (setR (setR (setR σ rC2 0) rI2 wire.val) srIdx (cnt wire.val))
        (if rem = 0 then p0 else w.length)
        (rem * cb B 15000 3 + 2) [] := by
    intro rem; induction rem with
    | zero =>
      intro k p0 _ hkm
      have hkW : k = wire.val := by omega
      subst hkW
      simp only [↓reduceIte, Nat.zero_mul, Nat.zero_add]
      have h0 : (setR (setR (setR σ rC2 0) rI2 wire.val) srIdx (cnt wire.val)) rC2 = 0 := by
        simp (disch := decide) only [setR_other, setR_same]
      exact ⟨2, by omega, Exec.whileZ h0⟩
    | succ rem ih =>
      intro k p0 hp0 hkm
      have hklt : k < M := by have := wire.isLt; omega
      let ρ := setR (setR (setR σ rC2 (rem + 1)) rI2 k) srIdx (cnt k)
      have hρC : ρ rC2 ≠ 0 := by simp (disch := decide) only [ρ, setR_other, setR_same]; omega
      have hcρ : Clean ρ := ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hchk := srCheckSplit_spec c B rI2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) ρ hcρ
        (by simp (disch := decide) only [ρ, setR_other, hANC])
        (by simp (disch := decide) only [ρ, setR_other, hOQ])
        (by simp (disch := decide) only [ρ, setR_other, hFL])
        (by simp (disch := decide) only [ρ, setR_other, hG1])
        (by simp (disch := decide) only [ρ, setR_other, hG2])
        (by simp (disch := decide) only [ρ, setR_other, hG3])
        (by simp (disch := decide) only [ρ, setR_other, hJ])
        (by simp (disch := decide) only [ρ, setR_other, hPW])
        (by simp (disch := decide) only [ρ, setR_other, hKK])
        (by simp (disch := decide) only [ρ, setR_other, hIS])
        ⟨k, hklt⟩ (by simp (disch := decide) only [ρ, setR_other, setR_same]) p0 hp0 hB
      let b := isSafeSplitWire c ⟨k, hklt⟩ && isToffoliControl ⟨k, hklt⟩ c.gates
      have hpb : pred k = b := by dsimp only [pred, b]; simp [hklt]
      let ρ1 := setR ρ srIsSplit (if b then 1 else 0)
      have hcρ1 : Clean ρ1 := hcρ.setR _ (by decide) _
      have hρ1IS : ρ1 srIsSplit = if b then 1 else 0 := by simp only [ρ1, setR_same]
      have hρ1Idx : ρ1 srIdx = cnt k := by simp (disch := decide) only [ρ1, ρ, setR_other, setR_same]
      have hif : Runs w (ifE (.reg srIsSplit) .skip (.seq (.inc srIdx) (clear srIsSplit)))
          ρ1 w.length (setR (setR ρ1 srIdx (cnt (k + 1))) srIsSplit 0) w.length (cb B 700 2) [] := by
        refine (ifE_sr B (.reg srIsSplit) (by decide) (by decide) (by decide) _ _ ρ1 _ w.length w.length 10 [] hcρ1
          (by simp only [Ex.AllLe, hρ1IS]; split <;> omega) ?_ ?_).mono (by
            have h1 := cb_d (B := B) (c := 10) (show 0 ≤ 2 by decide)
            unfold cb at h1 ⊢; simp only [Nat.pow_zero, Nat.mul_one] at h1; omega)
        · intro h0
          simp only [Ex.eval, hρ1IS] at h0
          have hbf : b = false := by cases hb : b <;> simp [hb] at h0 ⊢
          have heq : setR (setR ρ1 srIdx (cnt (k + 1))) srIsSplit 0 = ρ1 := by
            rw [hcntS, hpb, hbf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [setR_of_eq _ _ _ hρ1Idx, setR_of_eq _ _ _ (by rw [hρ1IS, hbf]; rfl)]
          rw [heq]; exact (Runs.skip ρ1 w.length).mono (Nat.zero_le _)
        · intro hne
          simp only [Ex.eval, hρ1IS] at hne
          have hbt : b = true := by cases hb : b <;> simp [hb] at hne ⊢
          have hinc := Runs.inc (w := w) srIdx ρ1 w.length
          have hcl := clear_spec (w := w) srIsSplit (setR ρ1 srIdx (ρ1 srIdx + 1)) w.length
          have h1 : (setR ρ1 srIdx (ρ1 srIdx + 1)) srIsSplit = 1 := by
            simp (disch := decide) only [setR_other, hρ1IS, hbt, ↓reduceIte]
          rw [h1] at hcl
          have h2 : ρ1 srIdx + 1 = cnt (k + 1) := by rw [hρ1Idx, hcntS, hpb, hbt]; simp
          rw [h2] at hinc hcl
          exact (hinc.seq hcl).mono (by omega)
      let ρ2 := setR (setR ρ1 srIdx (cnt (k + 1))) srIsSplit 0
      have hincI := Runs.inc (w := w) rI2 ρ2 w.length
      have hdecC := Runs.dec (w := w) rC2 (setR ρ2 rI2 (ρ2 rI2 + 1)) w.length
      have hρ2I : ρ2 rI2 = k := by simp (disch := decide) only [ρ2, ρ1, ρ, setR_other, setR_same]
      have hρ2C : (setR ρ2 rI2 (ρ2 rI2 + 1)) rC2 = rem + 1 := by
        simp (disch := decide) only [ρ2, ρ1, ρ, setR_other, setR_same]
      have hStepEq : setR (setR ρ2 rI2 (ρ2 rI2 + 1)) rC2 ((setR ρ2 rI2 (ρ2 rI2 + 1)) rC2 - 1) =
          setR (setR (setR σ rC2 rem) rI2 (k + 1)) srIdx (cnt (k + 1)) := by
        rw [hρ2C, hρ2I, Nat.add_sub_cancel]
        funext u
        by_cases huC : u = rC2; · subst huC; simp (disch := decide) only [setR_same, setR_other]
        by_cases huI : u = rI2; · subst huI; simp (disch := decide) only [setR_same, setR_other]
        by_cases huIdx : u = srIdx; · subst huIdx; simp (disch := decide) only [ρ2, setR_same, setR_other]
        by_cases huIS : u = srIsSplit; · subst huIS; simp (disch := decide) only [ρ2, setR_same, setR_other, hIS]
        simp only [ρ2, ρ1, ρ, setR_other _ _ huC, setR_other _ _ huI, setR_other _ _ huIdx, setR_other _ _ huIS]
      have hbody := hchk.seq (hif.seq (hincI.seq hdecC))
      rw [hStepEq] at hbody
      have hrest := ih (k + 1) w.length (by unfold w; omega) (by omega)
      have hpos : (if rem = 0 then w.length else w.length) = w.length := by split <;> rfl
      rw [hpos] at hrest
      have ⟨c1, hc1, he1⟩ := hbody.out (out' := []) (by simp)
      have ⟨c2, hc2, he2⟩ := hrest
      have hstep : Runs w (.whileNZ rC2
        (.seq (srCheckSplit rI2)
          (.seq (ifE (.reg srIsSplit) .skip (.seq (.inc srIdx) (clear srIsSplit)))
            (.seq (.inc rI2) (.dec rC2)))))
        ρ p0 (setR (setR (setR σ rC2 0) rI2 wire.val) srIdx (cnt wire.val)) w.length (c1 + c2 + 4) ([] ++ []) :=
        ⟨c1 + c2 + 4, Nat.le_refl _, Exec.whileS hρC he1 he2⟩
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      refine (hstep.mono ?_).out (by simp)
      have hd := cb_d (B := B) (c := 700) (show 2 ≤ 3 by decide)
      have hd0 := cb_d (B := B) (c := 10) (show 0 ≤ 3 by decide)
      rw [Nat.succ_mul]
      unfold cb at hc1 hc2 hd hd0 ⊢; simp only [Nat.pow_zero, Nat.mul_one] at hd0; omega
  have hl0 := hloop wire.val 0 p hp (by omega)
  have hInitEq : setR (setR (setR σ rC2 wire.val) rI2 0) srIdx (cnt 0) = setR σ rC2 wire.val := by
    rw [hcnt0, setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other, hIdx]),
      setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other, hI2])]
  rw [hInitEq] at hl0
  have hclI := clear_spec (w := w) rI2 (setR (setR (setR σ rC2 0) rI2 wire.val) srIdx (cnt wire.val))
    (if wire.val = 0 then p else w.length)
  have hI2v : (setR (setR (setR σ rC2 0) rI2 wire.val) srIdx (cnt wire.val)) rI2 = wire.val := by
    simp (disch := decide) only [setR_other, setR_same]
  have hFinEq : setR (setR (setR (setR σ rC2 0) rI2 wire.val) srIdx (cnt wire.val)) rI2 0 = setR σ srIdx idx := by
    have hcntW : cnt wire.val = idx := countSplit_lt_eq c wire.val (Nat.le_of_lt wire.isLt)
    rw [hcntW]
    funext u
    by_cases huI : u = rI2; · subst huI; simp (disch := decide) only [setR_same, setR_other, hI2]
    by_cases huIdx : u = srIdx; · subst huIdx; simp (disch := decide) only [setR_same, setR_other]
    by_cases huC : u = rC2; · subst huC; simp (disch := decide) only [setR_same, setR_other, hC2]
    simp only [setR_other _ _ huI, setR_other _ _ huIdx, setR_other _ _ huC]
  rw [hFinEq] at hclI
  refine ((hs1.seq (hl0.seq hclI)).mono ?_).out (by simp)
  rw [hI2v]
  have hWB : wire.val ≤ B + 1 := by have := wire.isLt; omega
  have hmul : wire.val * cb B 15000 3 ≤ cb B 15000 4 := by
    unfold cb
    rw [Nat.pow_succ (B + 1) 3]
    calc wire.val * (15000 * (B + 1) ^ 3)
        ≤ (B + 1) * (15000 * (B + 1) ^ 3) := Nat.mul_le_mul_right _ hWB
      _ = 15000 * ((B + 1) ^ 3 * (B + 1)) := by rw [Nat.mul_comm (B + 1) _, Nat.mul_assoc]
  have hd2 := cb_d (B := B) (c := 620) (show 2 ≤ 4 by decide)
  have hd1 := cb_d (B := B) (c := 10) (show 1 ≤ 4 by decide)
  have hwlt := wire.isLt
  unfold cb at hmul hd2 hd1 ⊢; simp only [Nat.pow_one] at hd1; omega

/-- Extract bit `idx = ρ srIdx` of `k = ρ rI1` into `srVal`, clearing `srIdx`. -/
def srExtractBit : Stmt NR :=
  .seq (setE rKK (.reg rI1))
    (.seq (.whileNZ srIdx
      (.seq (.dec srIdx) (.seq (halve rKK rB2 rB1) (.seq (move rB2 rKK) (clear rB1)))))
      (.seq (halve rKK rB2 srVal) (clear rB2)))

private theorem srExtractBit_spec {w : List OutSym} (B k idx : Nat)
    (σ : Regs NR) (hc : Clean σ)
    (hI1 : σ rI1 = k) (hIdx : σ srIdx = idx)
    (hKK : σ rKK = 0) (hB1 : σ rB1 = 0) (hB2 : σ rB2 = 0) (hVal : σ srVal = 0)
    (p : Nat) (hkB : k ≤ B) (hidxB : idx ≤ B) :
    Runs w srExtractBit σ p
      (setR (setR σ srIdx 0) srVal (if bitOfNat k idx then 1 else 0)) p (cb B 2000 2) [] := by
  have hs1 := setE_to (w := w) B rKK (by decide) (.reg rI1) (by decide) σ p hc
    (by simp only [Ex.AllLe, hI1]; omega) hKK k (by simp [Ex.eval, hI1]) (by decide)
  -- Loop invariant: after halving `rKK` `j` times, `rKK = v / 2^j`
  have hloop : ∀ (rem v : Nat), v ≤ B →
      Runs w (.whileNZ srIdx
        (.seq (.dec srIdx) (.seq (halve rKK rB2 rB1) (.seq (move rB2 rKK) (clear rB1)))))
        (setR (setR σ rKK v) srIdx rem) p
        (setR (setR σ rKK (v / 2 ^ rem)) srIdx 0) p
        (rem * (30 * B + 20) + 2) [] := by
    intro rem; induction rem with
    | zero =>
      intro v _
      simp only [Nat.pow_zero, Nat.div_one, Nat.zero_mul, Nat.zero_add]
      exact ⟨2, by omega, Exec.whileZ (by simp only [setR_same])⟩
    | succ rem ih =>
      intro v hv
      let ρ := setR (setR σ rKK v) srIdx (rem + 1)
      have hρNZ : ρ srIdx ≠ 0 := by simp only [ρ, setR_same]; omega
      have hdec := Runs.dec (w := w) srIdx ρ p
      have hdecEq : setR ρ srIdx (ρ srIdx - 1) = setR (setR σ rKK v) srIdx rem := by
        simp only [ρ, setR_same, Nat.add_sub_cancel]
        funext u; by_cases hu : u = srIdx <;> simp [hu, setR]
      rw [hdecEq] at hdec
      let ρ1 := setR (setR σ rKK v) srIdx rem
      have hhal := halve_spec (w := w) rKK rB2 rB1 (by decide) (by decide) (by decide) ρ1 p
        (by simp (disch := decide) only [ρ1, setR_other, hB2])
        (by simp (disch := decide) only [ρ1, setR_other, hB1])
      have hρ1K : ρ1 rKK = v := by simp (disch := decide) only [ρ1, setR_other, setR_same]
      rw [hρ1K] at hhal
      let ρ2 := setR (setR (setR ρ1 rKK 0) rB2 (v / 2)) rB1 (v % 2)
      have hmov := move_spec (w := w) rB2 rKK (by decide) ρ2 p
      have hρ2K : ρ2 rKK = 0 := by simp (disch := decide) only [ρ2, setR_other, setR_same]
      have hρ2B2 : ρ2 rB2 = v / 2 := by simp (disch := decide) only [ρ2, setR_other, setR_same]
      rw [hρ2K, hρ2B2, Nat.zero_add] at hmov
      let ρ3 := setR (setR ρ2 rB2 0) rKK (v / 2)
      have hcl := clear_spec (w := w) rB1 ρ3 p
      have hρ3B1 : ρ3 rB1 = v % 2 := by simp (disch := decide) only [ρ3, ρ2, setR_other, setR_same]
      rw [hρ3B1] at hcl
      have hStepEq : setR ρ3 rB1 0 = setR (setR σ rKK (v / 2)) srIdx rem := by
        funext u
        by_cases huB1 : u = rB1; · subst huB1; simp (disch := decide) only [setR_same, setR_other, hB1]
        by_cases huK : u = rKK; · subst huK; simp (disch := decide) only [ρ3, setR_same, setR_other]
        by_cases huB2 : u = rB2; · subst huB2; simp (disch := decide) only [ρ3, setR_same, setR_other, hB2]
        by_cases huI : u = srIdx; · subst huI; simp (disch := decide) only [ρ3, ρ2, ρ1, setR_same, setR_other]
        simp only [ρ3, ρ2, ρ1, setR_other _ _ huB1, setR_other _ _ huK, setR_other _ _ huB2, setR_other _ _ huI]
      rw [hStepEq] at hcl
      have hbody := hdec.seq (hhal.seq (hmov.seq hcl))
      have hrest := ih (v / 2) (by omega)
      have hdiv : (v / 2) / 2 ^ rem = v / 2 ^ (rem + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hdiv] at hrest
      have ⟨c1, hc1, he1⟩ := hbody.out (out' := []) (by simp)
      have ⟨c2, hc2, he2⟩ := hrest
      have hstep : Runs w (.whileNZ srIdx
        (.seq (.dec srIdx) (.seq (halve rKK rB2 rB1) (.seq (move rB2 rKK) (clear rB1)))))
        ρ p (setR (setR σ rKK (v / 2 ^ (rem + 1))) srIdx 0) p (c1 + c2 + 4) ([] ++ []) :=
        ⟨c1 + c2 + 4, Nat.le_refl _, Exec.whileS hρNZ he1 he2⟩
      refine (hstep.mono ?_).out (by simp)
      rw [Nat.succ_mul]; omega
  have hl0 := hloop idx k hkB
  have hInitEq : setR (setR σ rKK k) srIdx idx = setR σ rKK k :=
    setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other, hIdx])
  rw [hInitEq] at hl0
  let ρE := setR (setR σ rKK (k / 2 ^ idx)) srIdx 0
  have hhalF := halve_spec (w := w) rKK rB2 srVal (by decide) (by decide) (by decide) ρE p
    (by simp (disch := decide) only [ρE, setR_other, hB2])
    (by simp (disch := decide) only [ρE, setR_other, hVal])
  have hρEK : ρE rKK = k / 2 ^ idx := by simp (disch := decide) only [ρE, setR_other, setR_same]
  rw [hρEK] at hhalF
  let ρF := setR (setR (setR ρE rKK 0) rB2 ((k / 2 ^ idx) / 2)) srVal ((k / 2 ^ idx) % 2)
  have hclF := clear_spec (w := w) rB2 ρF p
  have hρFB2 : ρF rB2 = (k / 2 ^ idx) / 2 := by simp (disch := decide) only [ρF, setR_other, setR_same]
  rw [hρFB2] at hclF
  have hBitEq : (k / 2 ^ idx) % 2 = if bitOfNat k idx then 1 else 0 := by
    unfold bitOfNat; by_cases h : (k / 2 ^ idx) % 2 = 1 <;> simp [h] <;> omega
  have hFinEq : setR ρF rB2 0 = setR (setR σ srIdx 0) srVal (if bitOfNat k idx then 1 else 0) := by
    rw [← hBitEq]
    funext u
    by_cases huB2 : u = rB2; · subst huB2; simp (disch := decide) only [setR_same, setR_other, hB2]
    by_cases huV : u = srVal; · subst huV; simp (disch := decide) only [ρF, setR_same, setR_other]
    by_cases huK : u = rKK; · subst huK; simp (disch := decide) only [ρF, setR_same, setR_other, hKK]
    by_cases huI : u = srIdx; · subst huI; simp (disch := decide) only [ρF, ρE, setR_same, setR_other]
    simp only [ρF, ρE, setR_other _ _ huB2, setR_other _ _ huV, setR_other _ _ huK, setR_other _ _ huI]
  rw [hFinEq] at hclF
  refine ((hs1.seq (hl0.seq (hhalF.seq hclF))).mono ?_).out (by simp)
  have hdivB : k / 2 ^ idx ≤ B := Nat.le_trans (Nat.div_le_self _ _) hkB
  have hmul : idx * (30 * B + 20) ≤ 30 * (B + 1) ^ 2 := by
    have h1 : 30 * B + 20 ≤ 30 * (B + 1) := by omega
    calc idx * (30 * B + 20) ≤ (B + 1) * (30 * (B + 1)) := Nat.mul_le_mul (by omega) h1
      _ = 30 * ((B + 1) * (B + 1)) := by rw [Nat.mul_comm (B + 1) _, Nat.mul_assoc]
      _ = 30 * (B + 1) ^ 2 := by rw [Nat.pow_two]
  have hd1 := cb_d (B := B) (c := 50) (show 1 ≤ 2 by decide)
  unfold cb at hd1 ⊢; simp only [Nat.pow_one] at hd1; omega

/-- Check `hCountOn wire (c.gates.drop (rem + 1)) = 0` into `srAfterH` (`1` iff `afterH = true`). -/
def srCheckAfterH (rWire : Rg) : Stmt NR :=
  .seq .rewind
    (.seq srSkipHdr
      (.seq
        (scan
          (.inc srCur)
          (.inc srCur)
          (.inc srCur)
          (.seq (ifE (eDiffReg rG3 rWire)
            (ifE (.sub (.reg srCur) (.reg srNG)) .skip (.inc srAfterH)) .skip) (.inc srCur)))
        (.seq (clear srCur)
          (ifE (.reg srAfterH) (.inc srAfterH) (clear srAfterH)))))

private def nxAfterH {m : Nat} (w : Fin m) (rem : Nat) (g : QGate m) (st : Nat × Nat) : Nat × Nat :=
  match g with
  | .h t => (st.1 + 1, if t = w ∧ rem < st.1 then st.2 + 1 else st.2)
  | _ => (st.1 + 1, st.2)

private theorem scanFold_nxAfterH {m : Nat} (w : Fin m) (rem : Nat) :
    ∀ (gs : List (QGate m)) (cur cnt : Nat),
      let r := scanFold (nxAfterH w rem) gs (cur, cnt)
      r.1 = cur + gs.length ∧
      r.2 = cnt + hCountOn w (gs.drop (rem + 1 - cur)) ∧
      r.2 ≤ cnt + gs.length := by
  intro gs; induction gs with
  | nil => intro cur cnt; simp [scanFold, hCountOn]
  | cons g rest ih =>
    intro cur cnt
    cases g with
    | x _ | cnot _ _ _ | toffoli _ _ _ _ _ =>
      have ⟨h1, h2, h3⟩ := ih (cur + 1) cnt
      simp only [scanFold, nxAfterH, List.length_cons] at h1 h2 h3 ⊢
      refine ⟨by omega, ?_, by omega⟩
      by_cases hrc : rem < cur
      · have h0 : rem + 1 - cur = 0 := by omega
        have h0' : rem + 1 - (cur + 1) = 0 := by omega
        rw [h0'] at h2; rw [h0]; simp [hCountOn, h2]
      · have hpos : rem + 1 - cur = (rem + 1 - (cur + 1)) + 1 := by omega
        rw [hpos, List.drop_succ_cons]; exact h2
    | h t =>
      have ⟨h1, h2, h3⟩ := ih (cur + 1) (if t = w ∧ rem < cur then cnt + 1 else cnt)
      simp only [scanFold, nxAfterH, List.length_cons] at h1 h2 h3 ⊢
      refine ⟨by omega, ?_, ?_⟩
      · by_cases hrc : rem < cur
        · have h0 : rem + 1 - cur = 0 := by omega
          have h0' : rem + 1 - (cur + 1) = 0 := by omega
          rw [h0'] at h2; rw [h0]
          simp only [List.drop_zero, hCountOn, hrc, and_true] at h2 ⊢
          by_cases htw : t = w <;> simp [htw] at h2 ⊢ <;> omega
        · have hpos : rem + 1 - cur = (rem + 1 - (cur + 1)) + 1 := by omega
          rw [hpos, List.drop_succ_cons]
          simp only [hrc, and_false, ↓reduceIte] at h2 ⊢; exact h2
      · by_cases hcond : t = w ∧ rem < cur <;> simp [hcond] at h3 ⊢ <;> omega

private theorem srCheckAfterH_spec {n : Nat} (c : QuantumCircuit n) (B rem : Nat)
    (rWire : Rg) (hwSc : rWire ∉ scratch)
    (hneFL : rWire ≠ rFL) (hneG3 : rWire ≠ rG3) (hneCur : rWire ≠ srCur) (hneAH : rWire ≠ srAfterH)
    (σ : Regs NR) (hc : Clean σ)
    (hNG : σ srNG = rem) (hCur : σ srCur = 0) (hAH : σ srAfterH = 0)
    (hFL : σ rFL = 0) (hG1 : σ rG1 = 0) (hG2 : σ rG2 = 0) (hG3 : σ rG3 = 0)
    (wire : Fin (n + c.ancillas)) (hWire : σ rWire = wire.val)
    (hrem : rem < c.gates.length)
    (p : Nat) (hp : p ≤ B)
    (hB : 10 * (n + c.ancillas) + 10 * c.gates.length + 100 + (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) (srCheckAfterH rWire) σ p
      (setR σ srAfterH (if hCountOn wire (c.gates.drop (rem + 1)) = 0 then 1 else 0))
      (encodeQuantumCircuit c).length (cb B 10000 3) [] := by
  let w := encodeQuantumCircuit c
  have hpre : w = encodeHeader c.ancillas c.output.val ++ encodeQuantumGates c.gates := rfl
  have hm : n + c.ancillas ≤ B := by omega
  have hlen : c.gates.length + 1 ≤ B := by omega
  have hOutNil : ∀ (gs : List (QGate (n + c.ancillas))) (st : Nat × Nat),
      scanOut (fun (_ : QGate (n + c.ancillas)) (_ : Nat × Nat) => ([] : List OutSym))
        (nxAfterH wire rem) gs st = [] := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons _ _ ih => intro _; rw [scanOut, ih]; rfl
  let St : Nat × Nat → Regs NR := fun st => setR (setR σ srCur st.1) srAfterH st.2
  have hSt_clean : ∀ st, Clean (St st) := fun st => (hc.setR _ (by decide) _).setR _ (by decide) _
  have hrew := Runs.rewind (w := w) σ p
  have hsk := srSkipHdr_spec c B σ hc hFL (by omega)
  have hsc := scan_spec (w := w) B 3000 2 (by decide)
    (.inc srCur) (.inc srCur) (.inc srCur)
    (.seq (ifE (eDiffReg rG3 rWire) (ifE (.sub (.reg srCur) (.reg srNG)) .skip (.inc srAfterH)) .skip) (.inc srCur))
    St (nxAfterH wire rem) (fun _ _ => []) hSt_clean
    (fun st => by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [St, setR_other] <;> assumption)
    hm
    (fun gs st => st.1 + gs.length ≤ c.gates.length)
    (fun a rest st h => by simp only [List.length_cons] at h; cases a <;> simp [nxAfterH] <;> omega)
    -- X case
    (fun _ st t p0 _ => by
      have hi := Runs.inc (w := w) srCur (setR (setR (St st) rFL 1) rG3 t.val) p0
      have hfin : setR (setR (setR (St st) rFL 1) rG3 t.val) srCur ((setR (setR (St st) rFL 1) rG3 t.val) srCur + 1) =
          setR (setR (St (nxAfterH wire rem (.x t) st)) rFL 1) rG3 t.val := by
        have hcv : (setR (setR (St st) rFL 1) rG3 t.val) srCur = st.1 := by simp (disch := decide) only [St, setR_other, setR_same]
        rw [hcv]; simp only [nxAfterH]
        funext u
        by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [St, setR_same, setR_other]
        by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [St, setR_same, setR_other]
        by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [St, setR_same, setR_other]
        by_cases huA : u = srAfterH; · subst huA; simp (disch := decide) only [St, setR_same, setR_other]
        simp only [St, setR_other _ _ huC, setR_other _ _ huA, setR_other _ _ hu3, setR_other _ _ huF]
      rw [hfin] at hi; exact hi.mono (Nat.le_trans (by decide) (le_cb B 3000 2)))
    -- CNOT case
    (fun _ st c1 t _ p0 _ => by
      have hi := Runs.inc (w := w) srCur (setR (setR (setR (St st) rFL 1) rG1 c1.val) rG3 t.val) p0
      have hfin : setR (setR (setR (setR (St st) rFL 1) rG1 c1.val) rG3 t.val) srCur
            ((setR (setR (setR (St st) rFL 1) rG1 c1.val) rG3 t.val) srCur + 1) =
          setR (setR (setR (St (nxAfterH wire rem (.cnot c1 t ‹_›) st)) rFL 1) rG1 c1.val) rG3 t.val := by
        have hcv : (setR (setR (setR (St st) rFL 1) rG1 c1.val) rG3 t.val) srCur = st.1 := by simp (disch := decide) only [St, setR_other, setR_same]
        rw [hcv]; simp only [nxAfterH]
        funext u
        by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [St, setR_same, setR_other]
        by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [St, setR_same, setR_other]
        by_cases hu1 : u = rG1; · subst hu1; simp (disch := decide) only [St, setR_same, setR_other]
        by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [St, setR_same, setR_other]
        by_cases huA : u = srAfterH; · subst huA; simp (disch := decide) only [St, setR_same, setR_other]
        simp only [St, setR_other _ _ huC, setR_other _ _ huA, setR_other _ _ hu3, setR_other _ _ hu1, setR_other _ _ huF]
      rw [hfin] at hi; exact hi.mono (Nat.le_trans (by decide) (le_cb B 3000 2)))
    -- Toffoli case
    (fun _ st c1 c2 t _ _ p0 _ => by
      have hi := Runs.inc (w := w) srCur (setR (setR (setR (setR (St st) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) p0
      have hfin : setR (setR (setR (setR (setR (St st) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) srCur
            ((setR (setR (setR (setR (St st) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) srCur + 1) =
          setR (setR (setR (setR (St (nxAfterH wire rem (.toffoli c1 c2 t ‹_› ‹_›) st)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val := by
        have hcv : (setR (setR (setR (setR (St st) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) srCur = st.1 := by simp (disch := decide) only [St, setR_other, setR_same]
        rw [hcv]; simp only [nxAfterH]
        funext u
        by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [St, setR_same, setR_other]
        by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [St, setR_same, setR_other]
        by_cases hu2 : u = rG2; · subst hu2; simp (disch := decide) only [St, setR_same, setR_other]
        by_cases hu1 : u = rG1; · subst hu1; simp (disch := decide) only [St, setR_same, setR_other]
        by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [St, setR_same, setR_other]
        by_cases huA : u = srAfterH; · subst huA; simp (disch := decide) only [St, setR_same, setR_other]
        simp only [St, setR_other _ _ huC, setR_other _ _ huA, setR_other _ _ hu3, setR_other _ _ hu2, setR_other _ _ hu1, setR_other _ _ huF]
      rw [hfin] at hi; exact hi.mono (Nat.le_trans (by decide) (le_cb B 3000 2)))
    -- H case
    (fun rest st t p0 h1 => by
      let ρ := setR (setR (St st) rFL 1) rG3 t.val
      have hcρ : Clean ρ := ((hSt_clean st).setR _ (by decide) _).setR _ (by decide) _
      have hG3v : ρ rG3 = t.val := by simp only [ρ, setR_same]
      have hWv : ρ rWire = wire.val := by
        simp only [ρ, St, setR_other _ _ hneG3, setR_other _ _ hneFL, setR_other _ _ hneAH, setR_other _ _ hneCur, hWire]
      have hCurv : ρ srCur = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hNGv : ρ srNG = rem := by simp (disch := decide) only [ρ, St, setR_other, hNG]
      have hAHv : ρ srAfterH = st.2 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hD := eDiffReg_ok rG3 rWire (by decide) hwSc
      have hDcc : (eDiffReg rG3 rWire).cc ≤ 500 := by simp [eDiffReg, Ex.cc]
      have hDdd : (eDiffReg rG3 rWire).dd ≤ 2 := by simp [eDiffReg, Ex.dd]
      have hif := ifE_sr (w := w) B (eDiffReg rG3 rWire) hD hDcc hDdd
        (ifE (.sub (.reg srCur) (.reg srNG)) .skip (.inc srAfterH)) .skip ρ
        (if t = wire ∧ rem < st.1 then setR ρ srAfterH (st.2 + 1) else ρ) p0 p0 (cb B 700 2) [] hcρ
        (by simp only [eDiffReg, Ex.AllLe, Ex.eval, hG3v, hWv]; have := t.isLt; have := wire.isLt; omega)
        (fun h0 => by
          have htw : t = wire := Fin.ext (by have := (eDiffReg_eval rG3 rWire ρ).mp h0; rw [hG3v, hWv] at this; exact this)
          refine (ifE_sr (w := w) B (.sub (.reg srCur) (.reg srNG)) (by decide) (by decide) (by decide)
            .skip (.inc srAfterH) ρ _ p0 p0 1 [] hcρ
            (by simp only [Ex.AllLe, hCurv, hNGv]; simp only [List.length_cons] at h1; omega)
            (fun h0' => by
              simp only [Ex.eval, hCurv, hNGv] at h0'
              have hnr : ¬(rem < st.1) := by omega
              simp only [htw, hnr, and_false, ↓reduceIte]; exact (Runs.skip ρ p0).mono (Nat.zero_le _))
            (fun hne' => by
              simp only [Ex.eval, hCurv, hNGv] at hne'
              have hlt : rem < st.1 := by omega
              simp only [htw, hlt, and_self, ↓reduceIte]
              have hi := Runs.inc (w := w) srAfterH ρ p0; rw [hAHv] at hi; exact hi)).mono (by
                have h1' := cb_d (B := B) (c := 1) (show 0 ≤ 2 by decide)
                unfold cb at h1' ⊢; simp only [Nat.pow_zero, Nat.mul_one] at h1'; omega))
        (fun hne => by
          have hntw : t ≠ wire := fun e => hne ((eDiffReg_eval rG3 rWire ρ).mpr (by rw [hG3v, hWv, e]))
          simp only [hntw, false_and, ↓reduceIte]; exact (Runs.skip ρ p0).mono (Nat.zero_le _))
      let ρ' := if t = wire ∧ rem < st.1 then setR ρ srAfterH (st.2 + 1) else ρ
      have hinc := Runs.inc (w := w) srCur ρ' p0
      have hfin : setR ρ' srCur (ρ' srCur + 1) = setR (setR (St (nxAfterH wire rem (.h t) st)) rFL 1) rG3 t.val := by
        dsimp only [ρ', nxAfterH]
        by_cases hcnd : t = wire ∧ rem < st.1
        · simp only [hcnd, and_self, ↓reduceIte]
          have hcv : (setR ρ srAfterH (st.2 + 1)) srCur = st.1 := by simp (disch := decide) only [setR_other, hCurv]
          rw [hcv]
          funext u
          by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [ρ, St, setR_same, setR_other, hcnd.1]
          by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA : u = srAfterH; · subst huA; simp (disch := decide) only [St, setR_same, setR_other]
          simp only [ρ, St, setR_other _ _ huC, setR_other _ _ hu3, setR_other _ _ huF, setR_other _ _ huA]
        · simp only [hcnd, ↓reduceIte, hCurv]
          funext u
          by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [St, setR_same, setR_other]
          by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases huA : u = srAfterH; · subst huA; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          simp only [ρ, St, setR_other _ _ huC, setR_other _ _ hu3, setR_other _ _ huF, setR_other _ _ huA]
      rw [hfin] at hinc
      refine ((hif.seq hinc).mono ?_).out (by simp)
      have h1' := cb_d (B := B) (c := 1) (show 0 ≤ 2 by decide)
      unfold cb at h1' ⊢; simp only [Nat.pow_zero, Nat.mul_one] at h1'; omega)
    c.gates (0, 0) (encodeHeader c.ancillas c.output.val) hpre hlen (by omega)
  have ⟨hf1, hf2, hf3⟩ := scanFold_nxAfterH wire rem c.gates 0 0
  simp only [Nat.zero_add, Nat.sub_zero] at hf1 hf2 hf3
  rw [hOutNil] at hsc
  have hSt0 : St (0, 0) = σ := by
    dsimp only [St]; rw [setR_of_eq _ _ _ hCur, setR_of_eq _ _ _ hAH]
  rw [hSt0] at hsc
  let res := scanFold (nxAfterH wire rem) c.gates (0, 0)
  have hresEq : St res = setR (setR σ srCur c.gates.length) srAfterH (hCountOn wire (c.gates.drop (rem + 1))) := by
    simp only [St, res, hf1, hf2]
  rw [show scanFold (nxAfterH wire rem) c.gates (0, 0) = res from rfl, hresEq] at hsc
  let ρ1 := setR (setR σ srCur c.gates.length) srAfterH (hCountOn wire (c.gates.drop (rem + 1)))
  have hclC := clear_spec (w := w) srCur ρ1 w.length
  have hρ1C : ρ1 srCur = c.gates.length := by simp (disch := decide) only [ρ1, setR_other, setR_same]
  have hρ1Cl : setR ρ1 srCur 0 = setR σ srAfterH (hCountOn wire (c.gates.drop (rem + 1))) := by
    funext u
    by_cases huC : u = srCur; · subst huC; simp (disch := decide) only [setR_same, setR_other, hCur]
    by_cases huA : u = srAfterH; · subst huA; simp (disch := decide) only [ρ1, setR_same, setR_other]
    simp only [ρ1, setR_other _ _ huC, setR_other _ _ huA]
  rw [hρ1Cl] at hclC
  let ρ2 := setR σ srAfterH (hCountOn wire (c.gates.drop (rem + 1)))
  have hhcB : hCountOn wire (c.gates.drop (rem + 1)) ≤ c.gates.length := by
    change res.2 ≤ c.gates.length at hf3; change res.2 = hCountOn wire (c.gates.drop (rem + 1)) at hf2; omega
  have hflip := ifE_sr (w := w) B (.reg srAfterH) (by decide) (by decide) (by decide)
    (.inc srAfterH) (clear srAfterH) ρ2
    (setR σ srAfterH (if hCountOn wire (c.gates.drop (rem + 1)) = 0 then 1 else 0))
    w.length w.length (6 * B + 5) [] (hc.setR _ (by decide) _)
    (by simp only [Ex.AllLe, ρ2, setR_same]; omega)
    (fun h0 => by
      simp only [Ex.eval, ρ2, setR_same] at h0
      simp only [h0, ↓reduceIte]
      have hi := Runs.inc (w := w) srAfterH ρ2 w.length
      have heq : setR ρ2 srAfterH (ρ2 srAfterH + 1) = setR σ srAfterH 1 := by
        simp only [ρ2, setR_same, h0, Nat.zero_add]
        funext u; by_cases hu : u = srAfterH <;> simp [hu, setR]
      rw [heq] at hi; exact hi.mono (by omega))
    (fun hne => by
      simp only [Ex.eval, ρ2, setR_same] at hne
      simp only [hne, ↓reduceIte]
      have hcl := clear_spec (w := w) srAfterH ρ2 w.length
      have heq : setR ρ2 srAfterH 0 = setR σ srAfterH 0 := by
        funext u; by_cases hu : u = srAfterH <;> simp [hu, ρ2, setR]
      have hv : ρ2 srAfterH = hCountOn wire (c.gates.drop (rem + 1)) := setR_same ..
      rw [heq, hv] at hcl; exact hcl.mono (by omega))
  refine ((hrew.seq (hsk.seq (hsc.seq (hclC.seq hflip)))).mono ?_).out (by simp)
  rw [hρ1C]
  have h1 := cb_d (B := B) (c := 600) (show 2 ≤ 3 by decide)
  have h2 := cb_d (B := B) (c := 100) (show 1 ≤ 3 by decide)
  unfold cb at h1 h2 ⊢; simp only [Nat.pow_one, show (2 : Nat) + 1 = 3 from rfl] at h2 ⊢; omega

/-- Full wire query: sets `(srIsSplit, srVal, srAfterH)` for wire `w = ρ rWire`,
    branch `k = ρ rI1`, gate index `rem = ρ srNG`. -/
def srQueryWire (rWire : Rg) : Stmt NR :=
  .seq (srCheckSplit rWire)
    (ifE (.reg srIsSplit) .skip
      (.seq (clear srIsSplit)
        (.seq (srCountIdx rWire)
          (.seq srExtractBit
            (.seq (srCheckAfterH rWire) (.inc srIsSplit))))))

private theorem srQueryWire_spec {n : Nat} (c : QuantumCircuit n) (B k rem : Nat)
    (rWire : Rg) (hwSc : rWire ∉ scratch)
    (hneFL : rWire ≠ rFL) (hneG1 : rWire ≠ rG1) (hneG2 : rWire ≠ rG2) (hneG3 : rWire ≠ rG3)
    (hneJ : rWire ≠ rJ) (hnePW : rWire ≠ rPW) (hneKK : rWire ≠ rKK)
    (hneIS : rWire ≠ srIsSplit) (hneVal : rWire ≠ srVal) (hneAH : rWire ≠ srAfterH)
    (hneCur : rWire ≠ srCur)
    (σ : Regs NR) (hc : Clean σ)
    (hANC : σ rANC = c.ancillas) (hOQ : σ rOQ = c.output.val)
    (hI1 : σ rI1 = k) (hNG : σ srNG = rem)
    (hI2 : σ rI2 = 0) (hC2 : σ rC2 = 0) (hIdx : σ srIdx = 0)
    (hIS : σ srIsSplit = 0) (hVal : σ srVal = 0) (hAH : σ srAfterH = 0)
    (hCur : σ srCur = 0) (hB1 : σ rB1 = 0) (hB2 : σ rB2 = 0)
    (hFL : σ rFL = 0) (hG1 : σ rG1 = 0) (hG2 : σ rG2 = 0) (hG3 : σ rG3 = 0)
    (hJ : σ rJ = 0) (hPW : σ rPW = 0) (hKK : σ rKK = 0)
    (wire : Fin (n + c.ancillas)) (hWire : σ rWire = wire.val)
    (hkB : k ≤ B) (hrem : rem < c.gates.length)
    (p : Nat) (hp : p ≤ B)
    (hB : 10 * (n + c.ancillas) + 10 * c.gates.length + 100 + (encodeQuantumCircuit c).length ≤ B) :
    let inW := inListB (safeSplitWires c) wire
    let val := assignOfK (safeSplitWires c) k wire
    let afH := decide (hCountOn wire (c.gates.drop (rem + 1)) = 0)
    Runs (encodeQuantumCircuit c) (srQueryWire rWire) σ p
      (setR (setR (setR σ srIsSplit (if inW then 1 else 0)) srVal (if inW && val then 1 else 0))
        srAfterH (if inW && afH then 1 else 0))
      (encodeQuantumCircuit c).length (cb B 60000 4) [] := by
  intro inW val afH
  let w := encodeQuantumCircuit c
  have hchk := srCheckSplit_spec c B rWire hwSc hneFL hneG1 hneG2 hneG3 hneJ hnePW hneKK hneIS
    σ hc hANC hOQ hFL hG1 hG2 hG3 hJ hPW hKK hIS wire hWire p hp hB
  let b := isSafeSplitWire c wire && isToffoliControl wire c.gates
  have hbinW : b = inW := by
    cases hb : b
    · symm; rw [Bool.eq_false_iff]; intro ht
      have hmem := (inListB_eq_true (safeSplitWires c) wire).mp ht
      simp only [safeSplitWires, List.mem_filter, List.mem_finRange, true_and] at hmem
      dsimp only [b] at hb; rw [hmem] at hb; cases hb
    · symm; exact (inListB_eq_true (safeSplitWires c) wire).mpr (by
        simp only [safeSplitWires, List.mem_filter, List.mem_finRange, true_and]; exact hb)
  let ρ1 := setR σ srIsSplit (if b then 1 else 0)
  have hc1 : Clean ρ1 := hc.setR _ (by decide) _
  have hif := ifE_sr (w := w) B (.reg srIsSplit) (by decide) (by decide) (by decide)
    .skip
    (.seq (clear srIsSplit) (.seq (srCountIdx rWire) (.seq srExtractBit (.seq (srCheckAfterH rWire) (.inc srIsSplit)))))
    ρ1
    (setR (setR (setR σ srIsSplit (if inW then 1 else 0)) srVal (if inW && val then 1 else 0))
      srAfterH (if inW && afH then 1 else 0))
    w.length w.length (cb B 45000 4) [] hc1
    (by simp only [Ex.AllLe, ρ1, setR_same]; split <;> omega)
    (fun h0 => by
      simp only [Ex.eval, ρ1, setR_same] at h0
      have hbf : b = false := by cases hb : b <;> simp [hb] at h0 ⊢
      have hinF : inW = false := by rw [← hbinW, hbf]
      have heq : setR (setR (setR σ srIsSplit (if inW then 1 else 0)) srVal (if inW && val then 1 else 0))
          srAfterH (if inW && afH then 1 else 0) = ρ1 := by
        simp only [hinF, Bool.false_eq_true, Bool.false_and, ↓reduceIte, ρ1, hbf]
        rw [setR_of_eq _ _ _ hIS, setR_of_eq _ _ _ hVal, setR_of_eq _ _ _ hAH]
      rw [heq]; exact (Runs.skip ρ1 w.length).mono (Nat.zero_le _))
    (fun hne => by
      simp only [Ex.eval, ρ1, setR_same] at hne
      have hbt : b = true := by cases hb : b <;> simp [hb] at hne ⊢
      have hinT : inW = true := by rw [← hbinW, hbt]
      have hmem : wire ∈ safeSplitWires c := (inListB_eq_true (safeSplitWires c) wire).mp hinT
      -- 1. clear srIsSplit -> back to σ
      have s1 := clear_spec (w := w) srIsSplit ρ1 w.length
      have hρ1IS : ρ1 srIsSplit = 1 := by simp [ρ1, hbt]
      have h1eq : setR ρ1 srIsSplit 0 = σ := by
        funext u; by_cases hu : u = srIsSplit <;> simp [hu, ρ1, setR, hIS]
      rw [hρ1IS, h1eq] at s1
      -- 2. srCountIdx -> sets srIdx = idx
      let idx := ((safeSplitWires c).filter (fun u => decide (u.val < wire.val))).length
      have s2 := srCountIdx_spec c B rWire hwSc
        σ hc hANC hOQ hI2 hC2 hIdx hIS hFL hG1 hG2 hG3 hJ hPW hKK wire hWire w.length (by unfold w; omega) hB
      let p2 := if wire.val = 0 then w.length else w.length
      have hp2 : p2 = w.length := by dsimp [p2]; split <;> rfl
      rw [show (if wire.val = 0 then w.length else w.length) = w.length from hp2] at s2
      -- 3. srExtractBit -> sets srVal = if bitOfNat k idx then 1 else 0, clears srIdx
      have hidxB : idx ≤ B := by
        have : idx ≤ (safeSplitWires c).length := List.length_filter_le _ _
        have : (safeSplitWires c).length ≤ n + c.ancillas := by
          unfold safeSplitWires
          calc (List.filter _ (List.finRange (n + c.ancillas))).length
              ≤ (List.finRange (n + c.ancillas)).length := List.length_filter_le _ _
            _ = n + c.ancillas := List.length_finRange
        omega
      have s3 := srExtractBit_spec (w := w) B k idx (setR σ srIdx idx) (hc.setR _ (by decide) _)
        (by simp (disch := decide) only [setR_other, hI1])
        (setR_same ..)
        (by simp (disch := decide) only [setR_other, hKK])
        (by simp (disch := decide) only [setR_other, hB1])
        (by simp (disch := decide) only [setR_other, hB2])
        (by simp (disch := decide) only [setR_other, hVal])
        w.length hkB hidxB
      have hvalEq : bitOfNat k idx = val := by
        dsimp only [val, assignOfK]
        rw [safeSplitWires_idxOf?_eq_count_lt c wire hmem]
      have h3eq : setR (setR (setR σ srIdx idx) srIdx 0) srVal (if bitOfNat k idx then 1 else 0) =
          setR σ srVal (if val then 1 else 0) := by
        rw [hvalEq]
        funext u
        by_cases huV : u = srVal; · subst huV; simp only [setR_same]
        by_cases huI : u = srIdx; · subst huI; simp (disch := decide) only [setR_same, setR_other, hIdx]
        simp only [setR_other _ _ huV, setR_other _ _ huI]
      rw [h3eq] at s3
      -- 4. srCheckAfterH -> sets srAfterH
      let ρ3 := setR σ srVal (if val then 1 else 0)
      have s4 := srCheckAfterH_spec c B rem rWire hwSc hneFL hneG3 hneCur hneAH
        ρ3 (hc.setR _ (by decide) _)
        (by simp (disch := decide) only [ρ3, setR_other, hNG])
        (by simp (disch := decide) only [ρ3, setR_other, hCur])
        (by simp (disch := decide) only [ρ3, setR_other, hAH])
        (by simp (disch := decide) only [ρ3, setR_other, hFL])
        (by simp (disch := decide) only [ρ3, setR_other, hG1])
        (by simp (disch := decide) only [ρ3, setR_other, hG2])
        (by simp (disch := decide) only [ρ3, setR_other, hG3])
        wire (by simp only [ρ3, setR_other _ _ hneVal, hWire]) hrem w.length (by unfold w; omega) hB
      -- 5. .inc srIsSplit
      let ρ4 := setR ρ3 srAfterH (if hCountOn wire (c.gates.drop (rem + 1)) = 0 then 1 else 0)
      have s5 := Runs.inc (w := w) srIsSplit ρ4 w.length
      have hFinEq : setR ρ4 srIsSplit (ρ4 srIsSplit + 1) =
          setR (setR (setR σ srIsSplit (if inW then 1 else 0)) srVal (if inW && val then 1 else 0))
            srAfterH (if inW && afH then 1 else 0) := by
        have hρ4IS : ρ4 srIsSplit = 0 := by simp (disch := decide) only [ρ4, ρ3, setR_other, hIS]
        rw [hρ4IS, hinT]
        simp only [Bool.true_and, ↓reduceIte, Nat.zero_add]
        have hafEq : (if hCountOn wire (c.gates.drop (rem + 1)) = 0 then 1 else 0) = if afH then 1 else 0 := by
          dsimp only [afH]; by_cases h : hCountOn wire (c.gates.drop (rem + 1)) = 0 <;> simp [h]
        funext u
        by_cases huA : u = srAfterH; · subst huA; simp (disch := decide) only [ρ4, setR_same, setR_other, hafEq]
        by_cases huV : u = srVal; · subst huV; simp (disch := decide) only [ρ4, ρ3, setR_same, setR_other]
        by_cases huI : u = srIsSplit; · subst huI; simp (disch := decide) only [setR_same, setR_other]
        simp only [ρ4, ρ3, setR_other _ _ huA, setR_other _ _ huV, setR_other _ _ huI]
      rw [hFinEq] at s5
      refine ((s1.seq (s2.seq (s3.seq (s4.seq s5)))).mono ?_).out (by simp)
      have h2 := cb_d (B := B) (c := 2000) (show 2 ≤ 4 by decide)
      have h3 := cb_d (B := B) (c := 10000) (show 3 ≤ 4 by decide)
      have h0 := cb_d (B := B) (c := 10) (show 0 ≤ 4 by decide)
      unfold cb at h2 h3 h0 ⊢; simp only [Nat.pow_zero, Nat.mul_one] at h0; omega)
  refine ((hchk.seq hif).mono ?_).out (by simp)
  have h1 := cb_d (B := B) (c := 12000) (show 3 ≤ 4 by decide)
  have h2 := cb_d (B := B) (c := 600) (show 2 ≤ 4 by decide)
  unfold cb at h1 h2 ⊢; omega


/-! ### 4.5 Per-Branch Base State `SRBrBase`, Gate Emission, and Reverse Pass `srBack` -/

def eSR_S : Ex NR := .add (.add (.reg RM.rY) (.const 3)) (.mul (.const 3) (.reg rM))

/-- Per-branch register state for branch `k < Vs c` (with `rI1 = k`, `rC1 = Vs c - k`,
    `rX = 1 + k * Qs c`, `RM.rY = X + Ns c`, `rS = Y + 3 + 3 * Ms c`). -/
def SRBrBase {n : Nat} (c : QuantumCircuit n) (k : Nat) : Regs NR :=
  let X := 1 + k * Qs c
  let Y := X + Ns c
  let S := Y + 3 + 3 * Ms c
  setR (setR (setR (setR (setR (SRG c) rI1 k) rC1 (Vs c - k)) rX X) RM.rY Y) rS S

private theorem SRBrBase_clean {n : Nat} (c : QuantumCircuit n) (k : Nat) :
    Clean (SRBrBase c k) :=
  ((((SRG_clean c).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _ |>.setR _ (by decide) _

private theorem SRBrBase_val_lt {n : Nat} (c : QuantumCircuit n) (k : Nat) (r : Rg) (hr : r.val < 15) :
    SRBrBase c k r = SRG c r := by
  have h1 : r ≠ rS := fun e => by rw [e] at hr; revert hr; decide
  have h2 : r ≠ RM.rY := fun e => by rw [e] at hr; revert hr; decide
  have h3 : r ≠ rX := fun e => by rw [e] at hr; revert hr; decide
  have h4 : r ≠ rC1 := fun e => by rw [e] at hr; revert hr; decide
  have h5 : r ≠ rI1 := fun e => by rw [e] at hr; revert hr; decide
  simp only [SRBrBase, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3,
    setR_other _ _ h4, setR_other _ _ h5]

private theorem SRBrBase_hi0 {n : Nat} (c : QuantumCircuit n) (k : Nat) (r : Rg)
    (h15 : 15 ≤ r.val) (hS : r ≠ rS) (hY : r ≠ RM.rY) (hX : r ≠ rX) (hC1 : r ≠ rC1) (hI1 : r ≠ rI1) :
    SRBrBase c k r = 0 := by
  simp only [SRBrBase, setR_other _ _ hS, setR_other _ _ hY, setR_other _ _ hX,
    setR_other _ _ hC1, setR_other _ _ hI1, SRG_hi c r h15]

/-- Single-gate conditioned reverse output list (matching `condRevGates`). -/
def stepCondRev {m : Nat} (inW val afterH : Fin m → Bool) : QGate m → List (QGate m)
  | .h t => if inW t then (if val t then [.x t] else []) else [.h t]
  | .x t => [.x t]
  | .cnot c t hct => if inW c then (if afterH c && val c then [.x t] else []) else [.cnot c t hct]
  | .toffoli a b t ha hb =>
    if inW a then
      if inW b then (if afterH a && val a && afterH b && val b then [.x t] else [])
      else (if afterH a && val a then [.cnot b t hb] else [])
    else if inW b then (if afterH b && val b then [.cnot a t ha] else [])
    else [.toffoli a b t ha hb]

private theorem condRevGates_afterH_congr {m : Nat} (inW val : Fin m → Bool)
    {ah1 ah2 : Fin m → Bool} (h : ∀ u, inW u = true → ah1 u = ah2 u) :
    ∀ gs, condRevGates inW val ah1 gs = condRevGates inW val ah2 gs := by
  intro gs; induction gs generalizing ah1 ah2 with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | x t => simp only [condRevGates, ih h]
    | h t =>
      simp only [condRevGates]
      by_cases ht : inW t = true
      · simp only [ht, ↓reduceIte]
        congr 1; apply ih
        intro u hu; by_cases hut : u = t <;> simp [hut, h u hu]
      · simp only [Bool.not_eq_true] at ht
        simp only [ht, Bool.false_eq_true, ↓reduceIte]
        congr 1; exact ih h
    | cnot c t hct =>
      simp only [condRevGates]
      by_cases hc : inW c = true
      · simp only [hc, ↓reduceIte, h c hc, ih h]
      · simp only [Bool.not_eq_true] at hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte, ih h]
    | toffoli a b t ha hb =>
      simp only [condRevGates]
      by_cases ha' : inW a = true <;> by_cases hb' : inW b = true
      · simp only [ha', hb', ↓reduceIte, h a ha', h b hb', ih h]
      · simp only [Bool.not_eq_true] at hb'
        simp only [ha', hb', Bool.false_eq_true, ↓reduceIte, h a ha', ih h]
      · simp only [Bool.not_eq_true] at ha'
        simp only [ha', hb', Bool.false_eq_true, ↓reduceIte, h b hb', ih h]
      · simp only [Bool.not_eq_true] at ha' hb'
        simp only [ha', hb', Bool.false_eq_true, ↓reduceIte, ih h]

/-- Live `afterH` flag function before processing `c.gates[rem - 1]` (i.e., after
    processing `c.gates.drop rem` in reverse). -/
def afterHBefore {n : Nat} (c : QuantumCircuit n) (rem : Nat) (u : Fin (n + c.ancillas)) : Bool :=
  decide (hCountOn u (c.gates.drop rem) = 0)

private theorem condRevGates_take_reverse_succ {n : Nat} (c : QuantumCircuit n) (k rem : Nat)
    (hrem : rem < c.gates.length) :
    let inW := inListB (safeSplitWires c)
    let val := assignOfK (safeSplitWires c) k
    condRevGates inW val (afterHBefore c (rem + 1)) (c.gates.take (rem + 1)).reverse =
      stepCondRev inW val (afterHBefore c (rem + 1)) c.gates[rem] ++
      condRevGates inW val (afterHBefore c rem) (c.gates.take rem).reverse := by
  intro inW val
  have htake : (c.gates.take (rem + 1)).reverse = c.gates[rem] :: (c.gates.take rem).reverse := by
    rw [List.take_succ_eq_append_getElem hrem, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
  have hdrop : c.gates.drop rem = c.gates[rem] :: c.gates.drop (rem + 1) :=
    List.drop_eq_getElem_cons hrem
  rw [htake]
  cases hg : c.gates[rem] with
  | x t =>
    simp only [condRevGates, stepCondRev, List.singleton_append]
    congr 1; apply condRevGates_afterH_congr
    intro u _; simp only [afterHBefore, hdrop, hg, hCountOn]
  | cnot a t hat =>
    simp only [condRevGates, stepCondRev]
    by_cases ha : inW a = true
    · simp only [ha, ↓reduceIte]; congr 1
      apply condRevGates_afterH_congr
      intro u _; simp only [afterHBefore, hdrop, hg, hCountOn]
    · simp only [Bool.not_eq_true] at ha
      simp only [ha, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
      congr 1; apply condRevGates_afterH_congr
      intro u _; simp only [afterHBefore, hdrop, hg, hCountOn]
  | toffoli a b t ha hb =>
    simp only [condRevGates, stepCondRev]
    have hcongr : condRevGates inW val (afterHBefore c (rem + 1)) (c.gates.take rem).reverse =
        condRevGates inW val (afterHBefore c rem) (c.gates.take rem).reverse := by
      apply condRevGates_afterH_congr
      intro u _; simp only [afterHBefore, hdrop, hg, hCountOn]
    by_cases ha' : inW a = true <;> by_cases hb' : inW b = true <;>
      simp [ha', hb', hcongr]
  | h t =>
    simp only [condRevGates, stepCondRev]
    by_cases ht : inW t = true
    · simp only [ht, ↓reduceIte]; congr 1
      apply condRevGates_afterH_congr
      intro u _
      by_cases hut : u = t
      · subst hut
        simp only [↓reduceIte, afterHBefore, hdrop, hg, hCountOn]
        symm; rw [decide_eq_false_iff_not]; omega
      · simp only [hut, Ne.symm hut, ↓reduceIte, afterHBefore, hdrop, hg, hCountOn, Nat.zero_add]
    · simp only [Bool.not_eq_true] at ht
      simp only [ht, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
      congr 1; apply condRevGates_afterH_congr
      intro u hu
      have hut : u ≠ t := fun e => by rw [e] at hu; rw [ht] at hu; cases hu
      simp only [afterHBefore, hdrop, hg, hCountOn, Ne.symm hut, ↓reduceIte, Nat.zero_add]

private theorem backBNG_append_tf {M Y S : Nat} :
    ∀ (a b : List (QGate M)), toffoliCount a = 0 →
      backBNG M Y S (a ++ b) 0 0 = backBNG M Y S a 0 0 ++ backBNG M Y S b 0 0 := by
  intro a; induction a with
  | nil => intro b _; rfl
  | cons g rest ih =>
    intro b ht
    cases g with
    | x t | cnot _ _ _ | h _ =>
      simp only [toffoliCount] at ht
      simp only [List.cons_append, backBNG, List.append_assoc, ih b ht]
    | toffoli _ _ _ _ _ =>
      simp only [toffoliCount] at ht; omega

private theorem toffoliCount_append' {m : Nat} (a b : List (QGate m)) :
    toffoliCount (a ++ b) = toffoliCount a + toffoliCount b := by
  induction a with
  | nil => simp [toffoliCount]
  | cons g rest ih => cases g <;> simp [toffoliCount, ih] <;> omega

/-- Wire address expressions using arbitrary register `r`. -/
def eSR_X (r : Rg) : Ex NR := .add (.add (.reg RM.rY) (.const 1)) (.reg r)
def eSR_Z (r : Rg) : Ex NR := .add (.add (.add (.reg RM.rY) (.const 1)) (.reg rM)) (.reg r)

private theorem sm_eSR_X (r : Rg) (hr : r ∉ scratch) : Small (eSR_X r) := by
  refine ⟨by simp [eSR_X, Ex.cc], by simp [eSR_X, Ex.dd], ⟨fun u hu => ?_, by simp [eSR_X, Ex.need]⟩⟩
  simp only [eSR_X, Ex.regs, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · decide
  · exact hr

private theorem sm_eSR_Z (r : Rg) (hr : r ∉ scratch) : Small (eSR_Z r) := by
  refine ⟨by simp [eSR_Z, Ex.cc], by simp [eSR_Z, Ex.dd], ⟨fun u hu => ?_, by simp [eSR_Z, Ex.need]⟩⟩
  simp only [eSR_Z, Ex.regs, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hu
  rcases hu with (rfl | rfl) | rfl
  · decide
  · decide
  · exact hr

def srEmitX (rt : Rg) : Stmt NR := copyM (eSR_Z rt) eY
def srEmitC (rc rt : Rg) : Stmt NR := .seq (copyM (eSR_X rc) (eSR_X rt)) (copyM (eSR_Z rt) (eSR_Z rc))
def srEmitH (rt : Rg) : Stmt NR :=
  .seq (andM (eSR_X rt) (eSR_Z rt) eY)
    (.seq (copyM (eSR_X rt) (eSR_Z rt))
      (.seq (copyM (eSR_Z rt) (eSR_X rt)) (copyM (eSR_X rt) (eSR_Z rt))))

private theorem srEmitX_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (rt : Rg) (hrt : rt ∉ scratch) (ρ : Regs NR) (hc : Clean ρ)
    (hY : ρ RM.rY = 1 + k * Qs c + Ns c) (hM : ρ rM = Ms c) (hW : ρ rW = Ws c)
    (t : Fin (n + c.ancillas)) (ht : ρ rt = t.val) (p : Nat)
    (hk : k < Vs c)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    let Y := 1 + k * Qs c + Ns c
    Runs w (srEmitX rt) ρ p ρ p (cb B 6000 2)
      (E (Ws c) (stepBNG (Ms c) Y (Y + 3 + 3 * Ms c) (.x t) 0 0)) := by
  intro Y
  have hYW : Y + 3 + 3 * Ms c ≤ Ws c := by
    have h1 : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right _ hk
    simp only [Y, Ws, As, OUTs, XEs, Qs, Rs, Nat.succ_mul] at h1 ⊢; omega
  have hmt : t.val < Ms c := t.isLt
  have h := copyM_spec (w := w) B (eSR_Z rt) eY (sm_eSR_Z rt hrt) sm_eY ρ p hc
    (by simp only [eSR_Z, Ex.AllLe, Ex.eval, hY, hM, ht]; unfold Ws at hYW; omega)
    (by simp only [eY, Ex.AllLe, hY]; unfold Ws at hYW; omega)
    (by simp only [eSR_Z, eY, Ex.eval, hY, hM, ht, hW]; unfold Ws at hYW ⊢; omega)
  rw [hW] at h
  exact h.out (by simp only [eSR_Z, eY, Ex.eval, hY, hM, ht, stepBNG, Y])

private theorem srEmitC_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (rc rt : Rg) (hrc : rc ∉ scratch) (hrt : rt ∉ scratch) (ρ : Regs NR) (hc : Clean ρ)
    (hY : ρ RM.rY = 1 + k * Qs c + Ns c) (hM : ρ rM = Ms c) (hW : ρ rW = Ws c)
    (a t : Fin (n + c.ancillas)) (hat : a ≠ t) (ha : ρ rc = a.val) (ht : ρ rt = t.val) (p : Nat)
    (hk : k < Vs c)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    let Y := 1 + k * Qs c + Ns c
    Runs w (srEmitC rc rt) ρ p ρ p (cb B 12000 2)
      (E (Ws c) (stepBNG (Ms c) Y (Y + 3 + 3 * Ms c) (.cnot a t hat) 0 0)) := by
  intro Y
  have hYW : Y + 3 + 3 * Ms c ≤ Ws c := by
    have h1 : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right _ hk
    simp only [Y, Ws, As, OUTs, XEs, Qs, Rs, Nat.succ_mul] at h1 ⊢; omega
  have hma : a.val < Ms c := a.isLt
  have hmt : t.val < Ms c := t.isLt
  have h1 := copyM_spec (w := w) B (eSR_X rc) (eSR_X rt) (sm_eSR_X rc hrc) (sm_eSR_X rt hrt) ρ p hc
    (by simp only [eSR_X, Ex.AllLe, Ex.eval, hY, ha]; unfold Ws at hYW; omega)
    (by simp only [eSR_X, Ex.AllLe, Ex.eval, hY, ht]; unfold Ws at hYW; omega)
    (by simp only [eSR_X, Ex.eval, hY, ha, ht, hW]; unfold Ws at hYW ⊢; omega)
  have h2 := copyM_spec (w := w) B (eSR_Z rt) (eSR_Z rc) (sm_eSR_Z rt hrt) (sm_eSR_Z rc hrc) ρ p hc
    (by simp only [eSR_Z, Ex.AllLe, Ex.eval, hY, hM, ht]; unfold Ws at hYW; omega)
    (by simp only [eSR_Z, Ex.AllLe, Ex.eval, hY, hM, ha]; unfold Ws at hYW; omega)
    (by simp only [eSR_Z, Ex.eval, hY, hM, ht, ha, hW]; unfold Ws at hYW ⊢; omega)
  rw [hW] at h1 h2
  exact ((h1.seq h2).mono (by unfold cb; omega)).out (by
    simp only [← E_append, eSR_X, eSR_Z, Ex.eval, hY, hM, ha, ht, stepBNG, Y])

private theorem srEmitH_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (rt : Rg) (hrt : rt ∉ scratch) (ρ : Regs NR) (hc : Clean ρ)
    (hY : ρ RM.rY = 1 + k * Qs c + Ns c) (hM : ρ rM = Ms c) (hW : ρ rW = Ws c)
    (t : Fin (n + c.ancillas)) (ht : ρ rt = t.val) (p : Nat)
    (hk : k < Vs c)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    let Y := 1 + k * Qs c + Ns c
    Runs w (srEmitH rt) ρ p ρ p (cb B 24000 2)
      (E (Ws c) (stepBNG (Ms c) Y (Y + 3 + 3 * Ms c) (.h t) 0 0)) := by
  intro Y
  have hYW : Y + 3 + 3 * Ms c ≤ Ws c := by
    have h1 : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right _ hk
    simp only [Y, Ws, As, OUTs, XEs, Qs, Rs, Nat.succ_mul] at h1 ⊢; omega
  have hmt : t.val < Ms c := t.isLt
  have hAX : (eSR_X rt).AllLe ρ B := by simp only [eSR_X, Ex.AllLe, Ex.eval, hY, ht]; unfold Ws at hYW; omega
  have hAZ : (eSR_Z rt).AllLe ρ B := by simp only [eSR_Z, Ex.AllLe, Ex.eval, hY, hM, ht]; unfold Ws at hYW; omega
  have hAY : eY.AllLe ρ B := by simp only [eY, Ex.AllLe, hY]; unfold Ws at hYW; omega
  have hSum3 : (eSR_X rt).eval ρ + (eSR_Z rt).eval ρ + eY.eval ρ + ρ rW + 3 ≤ B := by
    simp only [eSR_X, eSR_Z, eY, Ex.eval, hY, hM, ht, hW]; unfold Ws at hYW ⊢; omega
  have hSum2 : 2 * (eSR_X rt).eval ρ + (eSR_Z rt).eval ρ + ρ rW + 3 ≤ B := by
    simp only [eSR_X, eSR_Z, Ex.eval, hY, hM, ht, hW]; unfold Ws at hYW ⊢; omega
  have hSum2' : 2 * (eSR_Z rt).eval ρ + (eSR_X rt).eval ρ + ρ rW + 3 ≤ B := by
    simp only [eSR_X, eSR_Z, Ex.eval, hY, hM, ht, hW]; unfold Ws at hYW ⊢; omega
  have s1 := andM_spec (w := w) B (eSR_X rt) (eSR_Z rt) eY (sm_eSR_X rt hrt) (sm_eSR_Z rt hrt) sm_eY ρ p hc hAX hAZ hAY hSum3
  have s2 := copyM_spec (w := w) B (eSR_X rt) (eSR_Z rt) (sm_eSR_X rt hrt) (sm_eSR_Z rt hrt) ρ p hc hAX hAZ hSum2
  have s3 := copyM_spec (w := w) B (eSR_Z rt) (eSR_X rt) (sm_eSR_Z rt hrt) (sm_eSR_X rt hrt) ρ p hc hAZ hAX hSum2'
  have s4 := copyM_spec (w := w) B (eSR_X rt) (eSR_Z rt) (sm_eSR_X rt hrt) (sm_eSR_Z rt hrt) ρ p hc hAX hAZ hSum2
  rw [hW] at s1 s2 s3 s4
  exact ((s1.seq (s2.seq (s3.seq s4))).mono (by unfold cb; omega)).out (by
    simp only [← E_append, eSR_X, eSR_Z, eY, Ex.eval, hY, hM, ht, stepBNG, Y, List.append_assoc])

/-- Clear the 3 wire-query result registers `(srIsSplit, srVal, srAfterH)`. -/
def srClearQuery : Stmt NR :=
  .seq (clear srIsSplit) (.seq (clear srVal) (clear srAfterH))

private theorem srClearQuery_spec {w : List OutSym} (σ : Regs NR) (p : Nat)
    (h1 : σ srIsSplit ≤ 1) (h2 : σ srVal ≤ 1) (h3 : σ srAfterH ≤ 1) :
    Runs w srClearQuery σ p (setR (setR (setR σ srIsSplit 0) srVal 0) srAfterH 0) p 30 [] := by
  have c1 := clear_spec (w := w) srIsSplit σ p
  have c2 := clear_spec (w := w) srVal (setR σ srIsSplit 0) p
  have c3 := clear_spec (w := w) srAfterH (setR (setR σ srIsSplit 0) srVal 0) p
  have hv2 : (setR σ srIsSplit 0) srVal = σ srVal := setR_other _ _ (by decide)
  have hv3 : (setR (setR σ srIsSplit 0) srVal 0) srAfterH = σ srAfterH := by
    simp (disch := decide) only [setR_other]
  rw [hv2] at c2; rw [hv3] at c3
  exact ((c1.seq (c2.seq c3)).mono (by omega)).out (by simp)

/-- Dispatch fetched gate `(srTag, srA1, srA2, srA3)` at `rem = ρ srNG`, `k = ρ rI1`. -/
def srDispatchGate : Stmt NR :=
  -- srTag = 1 (X)
  ifE (.sub (.reg srTag) (.const 1)) (srEmitX srA3)
    -- srTag = 2 (CNOT)
    (ifE (.sub (.reg srTag) (.const 2))
      (.seq (srQueryWire srA1)
        (.seq
          (ifE (.reg srIsSplit)
            (srEmitC srA1 srA3)
            (ifE (.reg srAfterH) .skip
              (ifE (.reg srVal) .skip (srEmitX srA3))))
          srClearQuery))
      -- srTag = 3 (Toffoli)
      (ifE (.sub (.reg srTag) (.const 3))
        (.seq (srQueryWire srA1)
          (ifE (.reg srIsSplit)
            -- a not split: clear query, query b
            (.seq srClearQuery
              (.seq (srQueryWire srA2)
                (.seq
                  (ifE (.reg srIsSplit) .skip
                    (ifE (.reg srAfterH) .skip
                      (ifE (.reg srVal) .skip (srEmitC srA1 srA3))))
                  srClearQuery)))
            -- a is split: check active (srAfterH != 0 && srVal != 0)
            (ifE (.reg srAfterH)
              srClearQuery
              (ifE (.reg srVal)
                srClearQuery
                (.seq srClearQuery
                  (.seq (srQueryWire srA2)
                    (.seq
                      (ifE (.reg srIsSplit)
                        (srEmitC srA2 srA3)
                        (ifE (.reg srAfterH) .skip
                          (ifE (.reg srVal) .skip (srEmitX srA3))))
                      srClearQuery)))))))
        -- srTag = 4 (H)
        (.seq (srQueryWire srA3)
          (.seq
            (ifE (.reg srIsSplit)
              (srEmitH srA3)
              (ifE (.reg srVal) .skip (srEmitX srA3)))
            srClearQuery))))

/-- Clear fetched gate registers `(srTag, srA1, srA2, srA3)`. -/
def srClearGate : Stmt NR :=
  .seq (clear srTag) (.seq (clear srA1) (.seq (clear srA2) (clear srA3)))

/-- One reverse-pass step: `rem := rem - 1; fetch; dispatch; clearGate`. -/
def srBackBody : Stmt NR :=
  .seq (.dec srNG) (.seq srFetchGate (.seq srDispatchGate srClearGate))

/-- Full reverse pass for branch `k`: counts gates into `srNG` and loops `srBackBody`. -/
def srBack : Stmt NR :=
  .seq .rewind (.seq srSkipHdr (.seq (scan (.inc srNG) (.inc srNG) (.inc srNG) (.inc srNG)) (.whileNZ srNG srBackBody)))


private theorem srDispatchGate_spec {n : Nat} (c : QuantumCircuit n) (B k rem : Nat)
    (hk : k < Vs c) (hrem : rem < c.gates.length)
    (hTF : toffoliCount (stepCondRev (inListB (safeSplitWires c)) (assignOfK (safeSplitWires c) k)
      (afterHBefore c (rem + 1)) c.gates[rem]) = 0)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    let g := c.gates[rem]
    let Y := 1 + k * Qs c + Ns c
    let S := Y + 3 + 3 * Ms c
    let ρ := setR (setR (setR (setR (setR (SRBrBase c k) srNG rem)
      srTag (gateTag g)) srA1 (gateArg1 g)) srA2 (gateArg2 g)) srA3 (gateArg3 g)
    Runs (encodeQuantumCircuit c) srDispatchGate ρ (encodeQuantumCircuit c).length
      ρ (encodeQuantumCircuit c).length (cb B 150000 4)
      (E (Ws c) (backBNG (Ms c) Y S
        (stepCondRev (inListB (safeSplitWires c)) (assignOfK (safeSplitWires c) k)
          (afterHBefore c (rem + 1)) g) 0 0)) := by
  intro g Y S ρ
  let w := encodeQuantumCircuit c
  let inW := inListB (safeSplitWires c)
  let val := assignOfK (safeSplitWires c) k
  let afH := afterHBefore c (rem + 1)
  obtain ⟨_, hMA, hVA, _, _, _, _, _, _, _⟩ := sr_bounds c
  have hG : c.gates.length ≤ (encodeQuantumCircuit c).length := by
    have := CliffordUniform.length_le_encodeQuantumCircuit c; omega
  have hBq : 10 * (n + c.ancillas) + 10 * c.gates.length + 100 + w.length ≤ B := by
    dsimp only [w] at hG ⊢; unfold Ms at hMA; omega
  have hcρ : Clean ρ := (((((SRBrBase_clean c k).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hρTag : ρ srTag = gateTag g := by simp (disch := decide) only [ρ, setR_other, setR_same]
  have hρA1 : ρ srA1 = gateArg1 g := by simp (disch := decide) only [ρ, setR_other, setR_same]
  have hρA2 : ρ srA2 = gateArg2 g := by simp (disch := decide) only [ρ, setR_other, setR_same]
  have hρA3 : ρ srA3 = gateArg3 g := by simp only [ρ, setR_same]
  have hρNG : ρ srNG = rem := by simp (disch := decide) only [ρ, setR_other, setR_same]
  have hρI1 : ρ rI1 = k := by dsimp only [ρ, SRBrBase]; simp (disch := decide) only [setR_other, setR_same]
  have hρY : ρ RM.rY = Y := by dsimp only [ρ, SRBrBase]; simp (disch := decide) only [setR_other, setR_same]; rfl
  have hρM : ρ rM = Ms c := by simp (disch := decide) only [ρ, setR_other]; rw [SRBrBase_val_lt c k rM (by decide), SRG_M]
  have hρW : ρ rW = Ws c := by simp (disch := decide) only [ρ, setR_other]; rw [SRBrBase_val_lt c k rW (by decide), SRG_W]
  have hρANC : ρ rANC = c.ancillas := by simp (disch := decide) only [ρ, setR_other]; rw [SRBrBase_val_lt c k rANC (by decide), SRG_ANC]
  have hρOQ : ρ rOQ = c.output.val := by simp (disch := decide) only [ρ, setR_other]; rw [SRBrBase_val_lt c k rOQ (by decide), SRG_OQ]
  have hρ0 : ∀ r : Rg, 15 ≤ r.val → r ≠ rS → r ≠ RM.rY → r ≠ rX → r ≠ rC1 → r ≠ rI1 →
      r ≠ srNG → r ≠ srTag → r ≠ srA1 → r ≠ srA2 → r ≠ srA3 → ρ r = 0 := by
    intro r h15 hS hY hX hC1 hI1 hN hT h1 h2 h3
    simp only [ρ, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ hT, setR_other _ _ hN]
    exact SRBrBase_hi0 c k r h15 hS hY hX hC1 hI1
  have hQ : ∀ (rWire : Rg) (hwSc : rWire ∉ scratch)
      (hneFL : rWire ≠ rFL) (hneG1 : rWire ≠ rG1) (hneG2 : rWire ≠ rG2) (hneG3 : rWire ≠ rG3)
      (hneJ : rWire ≠ rJ) (hnePW : rWire ≠ rPW) (hneKK : rWire ≠ rKK)
      (hneIS : rWire ≠ srIsSplit) (hneVal : rWire ≠ srVal) (hneAH : rWire ≠ srAfterH) (hneCur : rWire ≠ srCur)
      (wire : Fin (n + c.ancillas)), ρ rWire = wire.val →
      Runs w (srQueryWire rWire) ρ w.length
        (setR (setR (setR ρ srIsSplit (if inW wire then 1 else 0))
          srVal (if inW wire && val wire then 1 else 0))
          srAfterH (if inW wire && afH wire then 1 else 0))
        w.length (cb B 60000 4) [] := fun rWire hwSc hneFL hneG1 hneG2 hneG3 hneJ hnePW hneKK hneIS hneVal hneAH hneCur wire hW =>
    srQueryWire_spec c B k rem rWire hwSc hneFL hneG1 hneG2 hneG3 hneJ hnePW hneKK hneIS hneVal hneAH hneCur
      ρ hcρ hρANC hρOQ hρI1 hρNG
      (hρ0 rI2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 rC2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 srIdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 srIsSplit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 srVal (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 srAfterH (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 srCur (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 rB1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 rB2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 rFL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 rG1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 rG2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 rG3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 rJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 rPW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hρ0 rKK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      wire hW (by omega) hrem w.length (by unfold w; omega) hBq
  have hClearBack : ∀ (b1 b2 b3 : Bool),
      Runs w srClearQuery
        (setR (setR (setR ρ srIsSplit (if b1 then 1 else 0)) srVal (if b2 then 1 else 0)) srAfterH (if b3 then 1 else 0))
        w.length ρ w.length 30 [] := fun b1 b2 b3 => by
    have hcl := srClearQuery_spec (w := w)
      (setR (setR (setR ρ srIsSplit (if b1 then 1 else 0)) srVal (if b2 then 1 else 0)) srAfterH (if b3 then 1 else 0))
      w.length
      (by simp (disch := decide) only [setR_other, setR_same]; split <;> omega)
      (by simp (disch := decide) only [setR_other, setR_same]; split <;> omega)
      (by simp only [setR_same]; split <;> omega)
    have heq : setR (setR (setR (setR (setR (setR ρ srIsSplit (if b1 then 1 else 0)) srVal (if b2 then 1 else 0)) srAfterH (if b3 then 1 else 0))
        srIsSplit 0) srVal 0) srAfterH 0 = ρ := by
      have hz1 : ρ srIsSplit = 0 := hρ0 srIsSplit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hz2 : ρ srVal = 0 := hρ0 srVal (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hz3 : ρ srAfterH = 0 := hρ0 srAfterH (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      funext u
      by_cases hu3 : u = srAfterH; · subst hu3; simp only [setR_same, hz3]
      by_cases hu2 : u = srVal; · subst hu2; simp (disch := decide) only [setR_same, setR_other, hz2]
      by_cases hu1 : u = srIsSplit; · subst hu1; simp (disch := decide) only [setR_same, setR_other, hz1]
      simp only [setR_other _ _ hu3, setR_other _ _ hu2, setR_other _ _ hu1]
    rw [heq] at hcl; exact hcl
  have hd2 : ∀ c0, cb B c0 2 ≤ cb B c0 4 := fun _ => cb_d (by decide)
  have hd0 : cb B 30 0 ≤ cb B 30 4 := cb_d (by decide)
  have h30 : 30 ≤ cb B 30 4 := by unfold cb at hd0 ⊢; simp only [Nat.pow_zero, Nat.mul_one] at hd0; exact hd0
  have hTagB : ρ srTag ≤ B := by rw [hρTag]; cases g <;> simp [gateTag] <;> omega
  -- Outer branch 1: srTag - 1 = 0?
  refine (ifE_sr (w := w) B (.sub (.reg srTag) (.const 1)) (by decide) (by decide) (by decide)
    _ _ ρ ρ w.length w.length (cb B 148000 4) _ hcρ
    (by simp only [Ex.AllLe]; omega) ?_ ?_).mono (by have := hd2 600; unfold cb at this ⊢; omega)
  · -- srTag = 1 => g = .x t
    intro h0
    simp only [Ex.eval, hρTag] at h0
    cases hg : g with
    | cnot _ _ _ => simp [hg, gateTag] at h0
    | toffoli _ _ _ _ _ => simp [hg, gateTag] at h0
    | h _ => simp [hg, gateTag] at h0
    | x t =>
      simp only [stepCondRev, backBNG, List.append_nil]
      have hx := srEmitX_spec (w := w) c B k srA3 (by decide) ρ hcρ hρY hρM hρW t (by rw [hρA3, hg]; rfl) w.length hk hB
      exact hx.mono (by have := hd2 6000; unfold cb at this ⊢; omega)
  · -- srTag >= 2
    intro hne1
    refine (ifE_sr (w := w) B (.sub (.reg srTag) (.const 2)) (by decide) (by decide) (by decide)
      _ _ ρ ρ w.length w.length (cb B 146000 4) _ hcρ
      (by simp only [Ex.AllLe]; omega) ?_ ?_).mono (by have := hd2 600; unfold cb at this ⊢; omega)
    · -- srTag = 2 => g = .cnot a t hat
      intro h0
      simp only [Ex.eval, hρTag] at h0 hne1
      cases hg : g with
      | x _ => simp [hg, gateTag] at hne1
      | toffoli _ _ _ _ _ => simp [hg, gateTag] at h0
      | h _ => simp [hg, gateTag] at h0
      | cnot a t hat =>
        have hq := hQ srA1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a (by rw [hρA1, hg]; rfl)
        let ρq := setR (setR (setR ρ srIsSplit (if inW a then 1 else 0)) srVal (if inW a && val a then 1 else 0)) srAfterH (if inW a && afH a then 1 else 0)
        have hcq : Clean ρq := ((hcρ.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
        have hqY : ρq RM.rY = Y := by simp (disch := decide) only [ρq, setR_other, hρY]
        have hqM : ρq rM = Ms c := by simp (disch := decide) only [ρq, setR_other, hρM]
        have hqW : ρq rW = Ws c := by simp (disch := decide) only [ρq, setR_other, hρW]
        have hqA1 : ρq srA1 = a.val := by simp (disch := decide) only [ρq, setR_other, hρA1, hg, gateArg1]
        have hqA3 : ρq srA3 = t.val := by simp (disch := decide) only [ρq, setR_other, hρA3, hg, gateArg3]
        have hbr : Runs w (ifE (.reg srIsSplit) (srEmitC srA1 srA3)
            (ifE (.reg srAfterH) .skip (ifE (.reg srVal) .skip (srEmitX srA3))))
            ρq w.length ρq w.length (cb B 20000 2)
            (E (Ws c) (backBNG (Ms c) Y S (stepCondRev inW val afH (.cnot a t hat)) 0 0)) := by
          refine (ifE_sr (w := w) B (.reg srIsSplit) (by decide) (by decide) (by decide)
            _ _ ρq ρq w.length w.length (cb B 15000 2) _ hcq
            (by simp (disch := decide) only [Ex.AllLe, ρq, setR_other, setR_same]; split <;> omega)
            (fun h0i => by
              simp (disch := decide) only [Ex.eval, ρq, setR_other, setR_same] at h0i
              have hia : inW a = false := by cases h : inW a <;> simp [h] at h0i ⊢
              simp only [stepCondRev, hia, Bool.false_eq_true, ↓reduceIte, backBNG, List.append_nil]
              exact (srEmitC_spec (w := w) c B k srA1 srA3 (by decide) (by decide) ρq hcq hqY hqM hqW a t hat hqA1 hqA3 w.length hk hB).mono (by unfold cb; omega))
            (fun hnei => by
              simp (disch := decide) only [Ex.eval, ρq, setR_other, setR_same] at hnei
              have hia : inW a = true := by cases h : inW a <;> simp [h] at hnei ⊢
              refine (ifE_sr (w := w) B (.reg srAfterH) (by decide) (by decide) (by decide)
                _ _ ρq ρq w.length w.length (cb B 10000 2) _ hcq
                (by simp only [Ex.AllLe, ρq, setR_same]; split <;> omega)
                (fun h0a => by
                  simp only [Ex.eval, ρq, setR_same, hia, Bool.true_and] at h0a
                  have haf : afH a = false := by cases h : afH a <;> simp [h] at h0a ⊢
                  simp only [stepCondRev, hia, haf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, backBNG, E_nil]
                  exact (Runs.skip ρq w.length).mono (Nat.zero_le _))
                (fun hnea => by
                  simp only [Ex.eval, ρq, setR_same, hia, Bool.true_and] at hnea
                  have haf : afH a = true := by cases h : afH a <;> simp [h] at hnea ⊢
                  refine (ifE_sr (w := w) B (.reg srVal) (by decide) (by decide) (by decide)
                    _ _ ρq ρq w.length w.length (cb B 6000 2) _ hcq
                    (by simp (disch := decide) only [Ex.AllLe, ρq, setR_other, setR_same]; split <;> omega)
                    (fun h0v => by
                      simp (disch := decide) only [Ex.eval, ρq, setR_other, setR_same, hia, Bool.true_and] at h0v
                      have hvf : val a = false := by cases h : val a <;> simp [h] at h0v ⊢
                      simp only [stepCondRev, hia, haf, hvf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, backBNG, E_nil]
                      exact (Runs.skip ρq w.length).mono (Nat.zero_le _))
                    (fun hnev => by
                      simp (disch := decide) only [Ex.eval, ρq, setR_other, setR_same, hia, Bool.true_and] at hnev
                      have hvt : val a = true := by cases h : val a <;> simp [h] at hnev ⊢
                      simp only [stepCondRev, hia, haf, hvt, Bool.and_self, ↓reduceIte, backBNG, List.append_nil]
                      exact (srEmitX_spec (w := w) c B k srA3 (by decide) ρq hcq hqY hqM hqW t hqA3 w.length hk hB).mono (by unfold cb; omega))).mono (by unfold cb; omega))).mono (by unfold cb; omega))).mono (by unfold cb; omega)
        have hcl := hClearBack (inW a) (inW a && val a) (inW a && afH a)
        refine ((hq.seq (hbr.seq hcl)).mono ?_).out (by simp; rfl)
        have := hd2 20000; unfold cb at this h30 ⊢; omega
    · -- srTag >= 3
      intro hne2
      refine (ifE_sr (w := w) B (.sub (.reg srTag) (.const 3)) (by decide) (by decide) (by decide)
        _ _ ρ ρ w.length w.length (cb B 144000 4) _ hcρ
        (by simp only [Ex.AllLe]; omega) ?_ ?_).mono (by have := hd2 600; unfold cb at this ⊢; omega)
      · -- srTag = 3 => g = .toffoli a b t ha hb
        intro h0
        simp only [Ex.eval, hρTag] at h0 hne1 hne2
        cases hg : g with
        | x _ => simp [hg, gateTag] at hne1
        | cnot _ _ _ => simp [hg, gateTag] at hne2
        | h _ => simp [hg, gateTag] at h0
        | toffoli a b t ha hb =>
          change toffoliCount (stepCondRev inW val afH g) = 0 at hTF
          rw [hg] at hTF
          have hq1 := hQ srA1 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a (by rw [hρA1, hg]; rfl)
          let ρq1 := setR (setR (setR ρ srIsSplit (if inW a then 1 else 0)) srVal (if inW a && val a then 1 else 0)) srAfterH (if inW a && afH a then 1 else 0)
          have hcq1 : Clean ρq1 := ((hcρ.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
          have hcl1 := hClearBack (inW a) (inW a && val a) (inW a && afH a)
          -- Branch on inW a
          have hbr1 : Runs w
              (ifE (.reg srIsSplit)
                (.seq srClearQuery (.seq (srQueryWire srA2) (.seq
                  (ifE (.reg srIsSplit) .skip (ifE (.reg srAfterH) .skip (ifE (.reg srVal) .skip (srEmitC srA1 srA3))))
                  srClearQuery)))
                (ifE (.reg srAfterH) srClearQuery
                  (ifE (.reg srVal) srClearQuery
                    (.seq srClearQuery (.seq (srQueryWire srA2) (.seq
                      (ifE (.reg srIsSplit) (srEmitC srA2 srA3) (ifE (.reg srAfterH) .skip (ifE (.reg srVal) .skip (srEmitX srA3))))
                      srClearQuery))))))
              ρq1 w.length ρ w.length (cb B 83000 4)
              (E (Ws c) (backBNG (Ms c) Y S (stepCondRev inW val afH (.toffoli a b t ha hb)) 0 0)) := by
            refine (ifE_sr (w := w) B (.reg srIsSplit) (by decide) (by decide) (by decide)
              _ _ ρq1 ρ w.length w.length (cb B 82000 4) _ hcq1
              (by simp (disch := decide) only [Ex.AllLe, ρq1, setR_other, setR_same]; split <;> omega)
              (fun h0i1 => by
                -- a not split
                simp (disch := decide) only [Ex.eval, ρq1, setR_other, setR_same] at h0i1
                have hia : inW a = false := by cases h : inW a <;> simp [h] at h0i1 ⊢
                have hq2 := hQ srA2 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b (by rw [hρA2, hg]; rfl)
                let ρq2 := setR (setR (setR ρ srIsSplit (if inW b then 1 else 0)) srVal (if inW b && val b then 1 else 0)) srAfterH (if inW b && afH b then 1 else 0)
                have hcq2 : Clean ρq2 := ((hcρ.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
                have hq2Y : ρq2 RM.rY = Y := by simp (disch := decide) only [ρq2, setR_other, hρY]
                have hq2M : ρq2 rM = Ms c := by simp (disch := decide) only [ρq2, setR_other, hρM]
                have hq2W : ρq2 rW = Ws c := by simp (disch := decide) only [ρq2, setR_other, hρW]
                have hq2A1 : ρq2 srA1 = a.val := by simp (disch := decide) only [ρq2, setR_other, hρA1, hg, gateArg1]
                have hq2A3 : ρq2 srA3 = t.val := by simp (disch := decide) only [ρq2, setR_other, hρA3, hg, gateArg3]
                have hbr2 : Runs w (ifE (.reg srIsSplit) .skip (ifE (.reg srAfterH) .skip (ifE (.reg srVal) .skip (srEmitC srA1 srA3))))
                    ρq2 w.length ρq2 w.length (cb B 20000 2)
                    (E (Ws c) (backBNG (Ms c) Y S (stepCondRev inW val afH (.toffoli a b t ha hb)) 0 0)) := by
                  refine (ifE_sr (w := w) B (.reg srIsSplit) (by decide) (by decide) (by decide)
                    _ _ ρq2 ρq2 w.length w.length (cb B 15000 2) _ hcq2
                    (by simp (disch := decide) only [Ex.AllLe, ρq2, setR_other, setR_same]; split <;> omega)
                    (fun h0i2 => by
                      simp (disch := decide) only [Ex.eval, ρq2, setR_other, setR_same] at h0i2
                      have hib : inW b = false := by cases h : inW b <;> simp [h] at h0i2 ⊢
                      simp only [stepCondRev, hia, hib, Bool.false_eq_true, ↓reduceIte, toffoliCount] at hTF
                      omega)
                    (fun hnei2 => by
                      simp (disch := decide) only [Ex.eval, ρq2, setR_other, setR_same] at hnei2
                      have hib : inW b = true := by cases h : inW b <;> simp [h] at hnei2 ⊢
                      refine (ifE_sr (w := w) B (.reg srAfterH) (by decide) (by decide) (by decide)
                        _ _ ρq2 ρq2 w.length w.length (cb B 14000 2) _ hcq2
                        (by simp only [Ex.AllLe, ρq2, setR_same]; split <;> omega)
                        (fun h0a2 => by
                          simp only [Ex.eval, ρq2, setR_same, hib, Bool.true_and] at h0a2
                          have haf : afH b = false := by cases h : afH b <;> simp [h] at h0a2 ⊢
                          simp only [stepCondRev, hia, hib, haf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, backBNG, E_nil]
                          exact (Runs.skip ρq2 w.length).mono (Nat.zero_le _))
                        (fun hnea2 => by
                          simp only [Ex.eval, ρq2, setR_same, hib, Bool.true_and] at hnea2
                          have haf : afH b = true := by cases h : afH b <;> simp [h] at hnea2 ⊢
                          refine (ifE_sr (w := w) B (.reg srVal) (by decide) (by decide) (by decide)
                            _ _ ρq2 ρq2 w.length w.length (cb B 12000 2) _ hcq2
                            (by simp (disch := decide) only [Ex.AllLe, ρq2, setR_other, setR_same]; split <;> omega)
                            (fun h0v2 => by
                              simp (disch := decide) only [Ex.eval, ρq2, setR_other, setR_same, hib, Bool.true_and] at h0v2
                              have hvf : val b = false := by cases h : val b <;> simp [h] at h0v2 ⊢
                              simp only [stepCondRev, hia, hib, haf, hvf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, backBNG, E_nil]
                              exact (Runs.skip ρq2 w.length).mono (Nat.zero_le _))
                            (fun hnev2 => by
                              simp (disch := decide) only [Ex.eval, ρq2, setR_other, setR_same, hib, Bool.true_and] at hnev2
                              have hvt : val b = true := by cases h : val b <;> simp [h] at hnev2 ⊢
                              simp only [stepCondRev, hia, hib, haf, hvt, Bool.and_self, Bool.false_eq_true, ↓reduceIte, backBNG, List.append_nil]
                              exact srEmitC_spec (w := w) c B k srA1 srA3 (by decide) (by decide) ρq2 hcq2 hq2Y hq2M hq2W a t ha hq2A1 hq2A3 w.length hk hB)).mono (by unfold cb; omega))).mono (by unfold cb; omega))).mono (by unfold cb; omega)
                have hcl2 := hClearBack (inW b) (inW b && val b) (inW b && afH b)
                refine ((hcl1.seq (hq2.seq (hbr2.seq hcl2))).mono ?_).out (by simp)
                have := hd2 20000; unfold cb at this h30 ⊢; omega)
              (fun hnei1 => by
                -- a is split
                simp (disch := decide) only [Ex.eval, ρq1, setR_other, setR_same] at hnei1
                have hia : inW a = true := by cases h : inW a <;> simp [h] at hnei1 ⊢
                refine (ifE_sr (w := w) B (.reg srAfterH) (by decide) (by decide) (by decide)
                  _ _ ρq1 ρ w.length w.length (cb B 81000 4) _ hcq1
                  (by simp only [Ex.AllLe, ρq1, setR_same]; split <;> omega)
                  (fun h0a1 => by
                    simp only [Ex.eval, ρq1, setR_same, hia, Bool.true_and] at h0a1
                    have haf : afH a = false := by cases h : afH a <;> simp [h] at h0a1 ⊢
                    have hnil : stepCondRev inW val afH (.toffoli a b t ha hb) = [] := by
                      cases hb' : inW b <;> simp [stepCondRev, hia, haf, hb']
                    exact (hcl1.mono (by unfold cb at h30 ⊢; omega)).out (by dsimp only [Ms]; rw [hnil]; rfl))
                  (fun hnea1 => by
                    simp only [Ex.eval, ρq1, setR_same, hia, Bool.true_and] at hnea1
                    have haf : afH a = true := by cases h : afH a <;> simp [h] at hnea1 ⊢
                    refine (ifE_sr (w := w) B (.reg srVal) (by decide) (by decide) (by decide)
                      _ _ ρq1 ρ w.length w.length (cb B 80000 4) _ hcq1
                      (by simp (disch := decide) only [Ex.AllLe, ρq1, setR_other, setR_same]; split <;> omega)
                      (fun h0v1 => by
                        simp (disch := decide) only [Ex.eval, ρq1, setR_other, setR_same, hia, Bool.true_and] at h0v1
                        have hvf : val a = false := by cases h : val a <;> simp [h] at h0v1 ⊢
                        have hnil : stepCondRev inW val afH (.toffoli a b t ha hb) = [] := by
                          cases hb' : inW b <;> simp [stepCondRev, hia, haf, hvf, hb']
                        exact (hcl1.mono (by unfold cb at h30 ⊢; omega)).out (by dsimp only [Ms]; rw [hnil]; rfl))
                      (fun hnev1 => by
                        simp (disch := decide) only [Ex.eval, ρq1, setR_other, setR_same, hia, Bool.true_and] at hnev1
                        have hvt : val a = true := by cases h : val a <;> simp [h] at hnev1 ⊢
                        have hq2 := hQ srA2 (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b (by rw [hρA2, hg]; rfl)
                        let ρq2 := setR (setR (setR ρ srIsSplit (if inW b then 1 else 0)) srVal (if inW b && val b then 1 else 0)) srAfterH (if inW b && afH b then 1 else 0)
                        have hcq2 : Clean ρq2 := ((hcρ.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
                        have hq2Y : ρq2 RM.rY = Y := by simp (disch := decide) only [ρq2, setR_other, hρY]
                        have hq2M : ρq2 rM = Ms c := by simp (disch := decide) only [ρq2, setR_other, hρM]
                        have hq2W : ρq2 rW = Ws c := by simp (disch := decide) only [ρq2, setR_other, hρW]
                        have hq2A2 : ρq2 srA2 = b.val := by simp (disch := decide) only [ρq2, setR_other, hρA2, hg, gateArg2]
                        have hq2A3 : ρq2 srA3 = t.val := by simp (disch := decide) only [ρq2, setR_other, hρA3, hg, gateArg3]
                        have hbr2 : Runs w (ifE (.reg srIsSplit) (srEmitC srA2 srA3)
                            (ifE (.reg srAfterH) .skip (ifE (.reg srVal) .skip (srEmitX srA3))))
                            ρq2 w.length ρq2 w.length (cb B 18000 2)
                            (E (Ws c) (backBNG (Ms c) Y S (stepCondRev inW val afH (.toffoli a b t ha hb)) 0 0)) := by
                          refine (ifE_sr (w := w) B (.reg srIsSplit) (by decide) (by decide) (by decide)
                            _ _ ρq2 ρq2 w.length w.length (cb B 15000 2) _ hcq2
                            (by simp (disch := decide) only [Ex.AllLe, ρq2, setR_other, setR_same]; split <;> omega)
                            (fun h0i2 => by
                              simp (disch := decide) only [Ex.eval, ρq2, setR_other, setR_same] at h0i2
                              have hib : inW b = false := by cases h : inW b <;> simp [h] at h0i2 ⊢
                              simp only [stepCondRev, hia, hib, haf, hvt, Bool.and_self, Bool.false_eq_true, ↓reduceIte, backBNG, List.append_nil]
                              exact (srEmitC_spec (w := w) c B k srA2 srA3 (by decide) (by decide) ρq2 hcq2 hq2Y hq2M hq2W b t hb hq2A2 hq2A3 w.length hk hB).mono (by unfold cb; omega))
                            (fun hnei2 => by
                              simp (disch := decide) only [Ex.eval, ρq2, setR_other, setR_same] at hnei2
                              have hib : inW b = true := by cases h : inW b <;> simp [h] at hnei2 ⊢
                              refine (ifE_sr (w := w) B (.reg srAfterH) (by decide) (by decide) (by decide)
                                _ _ ρq2 ρq2 w.length w.length (cb B 10000 2) _ hcq2
                                (by simp only [Ex.AllLe, ρq2, setR_same]; split <;> omega)
                                (fun h0a2 => by
                                  simp only [Ex.eval, ρq2, setR_same, hib, Bool.true_and] at h0a2
                                  have haf2 : afH b = false := by cases h : afH b <;> simp [h] at h0a2 ⊢
                                  simp only [stepCondRev, hia, hib, haf, hvt, haf2, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, backBNG, E_nil]
                                  exact (Runs.skip ρq2 w.length).mono (Nat.zero_le _))
                                (fun hnea2 => by
                                  simp only [Ex.eval, ρq2, setR_same, hib, Bool.true_and] at hnea2
                                  have haf2 : afH b = true := by cases h : afH b <;> simp [h] at hnea2 ⊢
                                  refine (ifE_sr (w := w) B (.reg srVal) (by decide) (by decide) (by decide)
                                    _ _ ρq2 ρq2 w.length w.length (cb B 6000 2) _ hcq2
                                    (by simp (disch := decide) only [Ex.AllLe, ρq2, setR_other, setR_same]; split <;> omega)
                                    (fun h0v2 => by
                                      simp (disch := decide) only [Ex.eval, ρq2, setR_other, setR_same, hib, Bool.true_and] at h0v2
                                      have hvf2 : val b = false := by cases h : val b <;> simp [h] at h0v2 ⊢
                                      simp only [stepCondRev, hia, hib, haf, hvt, haf2, hvf2, Bool.and_false, Bool.false_eq_true, ↓reduceIte, backBNG, E_nil]
                                      exact (Runs.skip ρq2 w.length).mono (Nat.zero_le _))
                                    (fun hnev2 => by
                                      simp (disch := decide) only [Ex.eval, ρq2, setR_other, setR_same, hib, Bool.true_and] at hnev2
                                      have hvt2 : val b = true := by cases h : val b <;> simp [h] at hnev2 ⊢
                                      simp only [stepCondRev, hia, hib, haf, hvt, haf2, hvt2, Bool.and_self, ↓reduceIte, backBNG, List.append_nil]
                                      exact (srEmitX_spec (w := w) c B k srA3 (by decide) ρq2 hcq2 hq2Y hq2M hq2W t hq2A3 w.length hk hB).mono (by unfold cb; omega))).mono (by unfold cb; omega))).mono (by unfold cb; omega))).mono (by unfold cb; omega)
                        have hcl2 := hClearBack (inW b) (inW b && val b) (inW b && afH b)
                        refine ((hcl1.seq (hq2.seq (hbr2.seq hcl2))).mono ?_).out (by simp)
                        have := hd2 18000; unfold cb at this h30 ⊢; omega)).mono (by have := hd2 600; unfold cb at this ⊢; omega))).mono (by have := hd2 600; unfold cb at this ⊢; omega))).mono (by have := hd2 600; unfold cb at this ⊢; omega)
          exact ((hq1.seq hbr1).mono (by unfold cb; omega)).out (by simp; rfl)
      · -- srTag = 4 => g = .h t
        intro hne3
        simp only [Ex.eval, hρTag] at hne1 hne2 hne3
        cases hg : g with
        | x _ => simp [hg, gateTag] at hne1
        | cnot _ _ _ => simp [hg, gateTag] at hne2
        | toffoli _ _ _ _ _ => simp [hg, gateTag] at hne3
        | h t =>
          have hq := hQ srA3 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t (by rw [hρA3, hg]; rfl)
          let ρq := setR (setR (setR ρ srIsSplit (if inW t then 1 else 0)) srVal (if inW t && val t then 1 else 0)) srAfterH (if inW t && afH t then 1 else 0)
          have hcq : Clean ρq := ((hcρ.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
          have hqY : ρq RM.rY = Y := by simp (disch := decide) only [ρq, setR_other, hρY]
          have hqM : ρq rM = Ms c := by simp (disch := decide) only [ρq, setR_other, hρM]
          have hqW : ρq rW = Ws c := by simp (disch := decide) only [ρq, setR_other, hρW]
          have hqA3 : ρq srA3 = t.val := by simp (disch := decide) only [ρq, setR_other, hρA3, hg, gateArg3]
          have hbr : Runs w (ifE (.reg srIsSplit) (srEmitH srA3) (ifE (.reg srVal) .skip (srEmitX srA3)))
              ρq w.length ρq w.length (cb B 30000 2)
              (E (Ws c) (backBNG (Ms c) Y S (stepCondRev inW val afH (.h t)) 0 0)) := by
            refine (ifE_sr (w := w) B (.reg srIsSplit) (by decide) (by decide) (by decide)
              _ _ ρq ρq w.length w.length (cb B 26000 2) _ hcq
              (by simp (disch := decide) only [Ex.AllLe, ρq, setR_other, setR_same]; split <;> omega)
              (fun h0i => by
                simp (disch := decide) only [Ex.eval, ρq, setR_other, setR_same] at h0i
                have hit : inW t = false := by cases h : inW t <;> simp [h] at h0i ⊢
                simp only [stepCondRev, hit, Bool.false_eq_true, ↓reduceIte, backBNG, List.append_nil]
                exact (srEmitH_spec (w := w) c B k srA3 (by decide) ρq hcq hqY hqM hqW t hqA3 w.length hk hB).mono (by unfold cb; omega))
              (fun hnei => by
                simp (disch := decide) only [Ex.eval, ρq, setR_other, setR_same] at hnei
                have hit : inW t = true := by cases h : inW t <;> simp [h] at hnei ⊢
                refine (ifE_sr (w := w) B (.reg srVal) (by decide) (by decide) (by decide)
                  _ _ ρq ρq w.length w.length (cb B 6000 2) _ hcq
                  (by simp (disch := decide) only [Ex.AllLe, ρq, setR_other, setR_same]; split <;> omega)
                  (fun h0v => by
                    simp (disch := decide) only [Ex.eval, ρq, setR_other, setR_same, hit, Bool.true_and] at h0v
                    have hvf : val t = false := by cases h : val t <;> simp [h] at h0v ⊢
                    simp only [stepCondRev, hit, hvf, Bool.false_eq_true, ↓reduceIte, backBNG, E_nil]
                    exact (Runs.skip ρq w.length).mono (Nat.zero_le _))
                  (fun hnev => by
                    simp (disch := decide) only [Ex.eval, ρq, setR_other, setR_same, hit, Bool.true_and] at hnev
                    have hvt : val t = true := by cases h : val t <;> simp [h] at hnev ⊢
                    simp only [stepCondRev, hit, hvt, ↓reduceIte, backBNG, List.append_nil]
                    exact (srEmitX_spec (w := w) c B k srA3 (by decide) ρq hcq hqY hqM hqW t hqA3 w.length hk hB).mono (by unfold cb; omega))).mono (by unfold cb; omega))).mono (by unfold cb; omega)
          have hcl := hClearBack (inW t) (inW t && val t) (inW t && afH t)
          refine ((hq.seq (hbr.seq hcl)).mono ?_).out (by simp; rfl)
          have := hd2 30000; unfold cb at this h30 ⊢; omega

private theorem srBack_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (hk : k < Vs c) (hTF : toffoliCount (branchFwdGates c k) = 0) (p : Nat) (hp : p ≤ B)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    let Y := 1 + k * Qs c + Ns c
    let S := Y + 3 + 3 * Ms c
    Runs (encodeQuantumCircuit c) srBack (SRBrBase c k) p (SRBrBase c k) (encodeQuantumCircuit c).length
      (cb B 200000 5) (E (Ws c) (backBNG (Ms c) Y S (branchRevGates c k) 0 0)) := by
  intro Y S
  let w := encodeQuantumCircuit c
  let inW := inListB (safeSplitWires c)
  let val := assignOfK (safeSplitWires c) k
  obtain ⟨_, hMA, _, _, _, _, _, _, _, _⟩ := sr_bounds c
  have hG : c.gates.length ≤ w.length := by
    have := CliffordUniform.length_le_encodeQuantumCircuit c; unfold w; omega
  have hBq : 10 * (n + c.ancillas) + 10 * c.gates.length + 100 + w.length ≤ B := by
    dsimp only [w] at hG ⊢; unfold Ms at hMA; omega
  have hRevTF : toffoliCount (branchRevGates c k) = 0 := by
    rw [← branchFwdGates_reverse_eq c k, toffoliCount_reverse']; exact hTF
  have hrew := Runs.rewind (w := w) (SRBrBase c k) p
  have hsk := srSkipHdr_spec c B (SRBrBase c k) (SRBrBase_clean c k)
    (SRBrBase_hi0 c k rFL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by unfold Ms at hMA; omega)
  -- Count gates into srNG
  have hcnt : Runs w (scan (.inc srNG) (.inc srNG) (.inc srNG) (.inc srNG))
      (SRBrBase c k) (encodeHeader c.ancillas c.output.val).length
      (setR (SRBrBase c k) srNG c.gates.length) w.length (cb B 1000 3) [] := by
    have hnx : ∀ (gs : List (QGate (n + c.ancillas))) (a : Nat),
        scanFold (fun (_ : QGate (n + c.ancillas)) x => x + 1) gs a = a + gs.length := by
      intro gs; induction gs with
      | nil => intro _; simp [scanFold]
      | cons _ _ ih => intro a; simp [scanFold, ih]; omega
    have hout : ∀ (gs : List (QGate (n + c.ancillas))) (a : Nat),
        scanOut (fun (_ : QGate (n + c.ancillas)) (_ : Nat) => ([] : List OutSym)) (fun _ x => x + 1) gs a = [] := by
      intro gs; induction gs with
      | nil => intro _; rfl
      | cons _ _ ih => intro _; rw [scanOut, ih]; rfl
    have hsc := scan_spec (w := w) B 10 2 (by decide) (.inc srNG) (.inc srNG) (.inc srNG) (.inc srNG)
      (fun a => setR (SRBrBase c k) srNG a) (fun _ a => a + 1) (fun _ _ => [])
      (fun a => (SRBrBase_clean c k).setR _ (by decide) _)
      (fun a => by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other] <;>
          exact SRBrBase_hi0 c k _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by unfold Ms at hMA; omega) (fun _ _ => True) (fun _ _ _ _ => trivial)
      (fun _ a t p0 _ => by
        have hi := Runs.inc (w := w) srNG (setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG3 t.val) p0
        have hfin : setR (setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG3 t.val) srNG
              ((setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG3 t.val) srNG + 1) =
            setR (setR (setR (SRBrBase c k) srNG (a + 1)) rFL 1) rG3 t.val := by
          have hv : (setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG3 t.val) srNG = a := by simp (disch := decide) only [setR_other, setR_same]
          rw [hv]; funext u
          by_cases hu : u = srNG; · subst hu; simp (disch := decide) only [setR_same, setR_other]
          by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [setR_same, setR_other]
          by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [setR_same, setR_other]
          simp only [setR_other _ _ hu, setR_other _ _ hu3, setR_other _ _ huF]
        rw [hfin] at hi; exact hi.mono (Nat.le_trans (by decide) (le_cb B 10 2)))
      (fun _ a c1 t _ p0 _ => by
        have hi := Runs.inc (w := w) srNG (setR (setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG1 c1.val) rG3 t.val) p0
        have hfin : setR (setR (setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG1 c1.val) rG3 t.val) srNG
              ((setR (setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG1 c1.val) rG3 t.val) srNG + 1) =
            setR (setR (setR (setR (SRBrBase c k) srNG (a + 1)) rFL 1) rG1 c1.val) rG3 t.val := by
          have hv : (setR (setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG1 c1.val) rG3 t.val) srNG = a := by simp (disch := decide) only [setR_other, setR_same]
          rw [hv]; funext u
          by_cases hu : u = srNG; · subst hu; simp (disch := decide) only [setR_same, setR_other]
          by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [setR_same, setR_other]
          by_cases hu1 : u = rG1; · subst hu1; simp (disch := decide) only [setR_same, setR_other]
          by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [setR_same, setR_other]
          simp only [setR_other _ _ hu, setR_other _ _ hu3, setR_other _ _ hu1, setR_other _ _ huF]
        rw [hfin] at hi; exact hi.mono (Nat.le_trans (by decide) (le_cb B 10 2)))
      (fun _ a c1 c2 t _ _ p0 _ => by
        have hi := Runs.inc (w := w) srNG (setR (setR (setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) p0
        have hfin : setR (setR (setR (setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) srNG
              ((setR (setR (setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) srNG + 1) =
            setR (setR (setR (setR (setR (SRBrBase c k) srNG (a + 1)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val := by
          have hv : (setR (setR (setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) srNG = a := by simp (disch := decide) only [setR_other, setR_same]
          rw [hv]; funext u
          by_cases hu : u = srNG; · subst hu; simp (disch := decide) only [setR_same, setR_other]
          by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [setR_same, setR_other]
          by_cases hu2 : u = rG2; · subst hu2; simp (disch := decide) only [setR_same, setR_other]
          by_cases hu1 : u = rG1; · subst hu1; simp (disch := decide) only [setR_same, setR_other]
          by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [setR_same, setR_other]
          simp only [setR_other _ _ hu, setR_other _ _ hu3, setR_other _ _ hu2, setR_other _ _ hu1, setR_other _ _ huF]
        rw [hfin] at hi; exact hi.mono (Nat.le_trans (by decide) (le_cb B 10 2)))
      (fun _ a t p0 _ => by
        have hi := Runs.inc (w := w) srNG (setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG3 t.val) p0
        have hfin : setR (setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG3 t.val) srNG
              ((setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG3 t.val) srNG + 1) =
            setR (setR (setR (SRBrBase c k) srNG (a + 1)) rFL 1) rG3 t.val := by
          have hv : (setR (setR (setR (SRBrBase c k) srNG a) rFL 1) rG3 t.val) srNG = a := by simp (disch := decide) only [setR_other, setR_same]
          rw [hv]; funext u
          by_cases hu : u = srNG; · subst hu; simp (disch := decide) only [setR_same, setR_other]
          by_cases hu3 : u = rG3; · subst hu3; simp (disch := decide) only [setR_same, setR_other]
          by_cases huF : u = rFL; · subst huF; simp (disch := decide) only [setR_same, setR_other]
          simp only [setR_other _ _ hu, setR_other _ _ hu3, setR_other _ _ huF]
        rw [hfin] at hi; exact hi.mono (Nat.le_trans (by decide) (le_cb B 10 2)))
      c.gates 0 (encodeHeader c.ancillas c.output.val) rfl (by omega) trivial
    rw [hnx, hout, Nat.zero_add,
      setR_of_eq _ _ _ (SRBrBase_hi0 c k srNG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))] at hsc
    exact hsc.mono (by simp only [show (2 : Nat) + 1 = 3 from rfl]; unfold cb; omega)
  -- While loop over rem = c.gates.length down to 0
  have hloop : ∀ (rem : Nat), rem ≤ c.gates.length →
      toffoliCount (condRevGates inW val (afterHBefore c rem) (c.gates.take rem).reverse) = 0 →
      Runs w (.whileNZ srNG srBackBody)
        (setR (SRBrBase c k) srNG rem) w.length
        (SRBrBase c k) w.length
        (rem * cb B 170000 4 + 2)
        (E (Ws c) (backBNG (Ms c) Y S
          (condRevGates inW val (afterHBefore c rem) (c.gates.take rem).reverse) 0 0)) := by
    intro rem; induction rem with
    | zero =>
      intro _ _
      simp only [List.take_zero, List.reverse_nil, condRevGates, backBNG, E_nil, Nat.zero_mul, Nat.zero_add]
      have h0 : (setR (SRBrBase c k) srNG 0) srNG = 0 := setR_same ..
      have heq : setR (SRBrBase c k) srNG 0 = SRBrBase c k :=
        setR_of_eq _ _ _ (SRBrBase_hi0 c k srNG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      rw [heq]
      exact ⟨2, by omega, Exec.whileZ (by rw [← heq]; exact h0)⟩
    | succ rem ih =>
      intro hle htfS
      have hrem : rem < c.gates.length := by omega
      have hsplit := condRevGates_take_reverse_succ c k rem hrem
      change condRevGates inW val (afterHBefore c (rem + 1)) (c.gates.take (rem + 1)).reverse =
        stepCondRev inW val (afterHBefore c (rem + 1)) c.gates[rem] ++
        condRevGates inW val (afterHBefore c rem) (c.gates.take rem).reverse at hsplit
      rw [hsplit, toffoliCount_append'] at htfS
      have htfStep : toffoliCount (stepCondRev inW val (afterHBefore c (rem + 1)) c.gates[rem]) = 0 := by omega
      have htfRest : toffoliCount (condRevGates inW val (afterHBefore c rem) (c.gates.take rem).reverse) = 0 := by omega
      let ρ0 := setR (SRBrBase c k) srNG (rem + 1)
      have hρ0NZ : ρ0 srNG ≠ 0 := by simp only [ρ0, setR_same]; omega
      -- 1. dec srNG
      have s1 := Runs.dec (w := w) srNG ρ0 w.length
      have h1eq : setR ρ0 srNG (ρ0 srNG - 1) = setR (SRBrBase c k) srNG rem := by
        simp only [ρ0, setR_same, Nat.add_sub_cancel]
        funext u; by_cases hu : u = srNG <;> simp [hu, setR]
      rw [h1eq] at s1
      -- 2. srFetchGate
      let ρ1 := setR (SRBrBase c k) srNG rem
      have s2 := srFetchGate_spec c B rem hrem ρ1 ((SRBrBase_clean c k).setR _ (by decide) _)
        (setR_same ..)
        (by simp (disch := decide) only [ρ1, setR_other]; exact SRBrBase_hi0 c k srCur (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by simp (disch := decide) only [ρ1, setR_other]; exact SRBrBase_hi0 c k srTag (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by simp (disch := decide) only [ρ1, setR_other]; exact SRBrBase_hi0 c k srA1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by simp (disch := decide) only [ρ1, setR_other]; exact SRBrBase_hi0 c k srA2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by simp (disch := decide) only [ρ1, setR_other]; exact SRBrBase_hi0 c k srA3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by simp (disch := decide) only [ρ1, setR_other]; exact SRBrBase_hi0 c k rFL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by simp (disch := decide) only [ρ1, setR_other]; exact SRBrBase_hi0 c k rG1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by simp (disch := decide) only [ρ1, setR_other]; exact SRBrBase_hi0 c k rG2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by simp (disch := decide) only [ρ1, setR_other]; exact SRBrBase_hi0 c k rG3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        w.length (by unfold w; omega) hBq
      -- 3. srDispatchGate
      have s3 := srDispatchGate_spec c B k rem hk hrem htfStep hB
      -- 4. srClearGate
      let g := c.gates[rem]
      let ρ2 := setR (setR (setR (setR ρ1 srTag (gateTag g)) srA1 (gateArg1 g)) srA2 (gateArg2 g)) srA3 (gateArg3 g)
      have hcT := clear_spec (w := w) srTag ρ2 w.length
      have hc1 := clear_spec (w := w) srA1 (setR ρ2 srTag 0) w.length
      have hc2 := clear_spec (w := w) srA2 (setR (setR ρ2 srTag 0) srA1 0) w.length
      have hc3 := clear_spec (w := w) srA3 (setR (setR (setR ρ2 srTag 0) srA1 0) srA2 0) w.length
      have hvT : ρ2 srTag = gateTag g := by simp (disch := decide) only [ρ2, setR_other, setR_same]
      have hv1 : (setR ρ2 srTag 0) srA1 = gateArg1 g := by simp (disch := decide) only [ρ2, setR_other, setR_same]
      have hv2 : (setR (setR ρ2 srTag 0) srA1 0) srA2 = gateArg2 g := by simp (disch := decide) only [ρ2, setR_other, setR_same]
      have hv3 : (setR (setR (setR ρ2 srTag 0) srA1 0) srA2 0) srA3 = gateArg3 g := by simp (disch := decide) only [ρ2, setR_other, setR_same]
      rw [hvT] at hcT; rw [hv1] at hc1; rw [hv2] at hc2; rw [hv3] at hc3
      have hclEq : setR (setR (setR (setR ρ2 srTag 0) srA1 0) srA2 0) srA3 0 = ρ1 := by
        funext u
        by_cases hu3 : u = srA3; · subst hu3; simp (disch := decide) only [ρ1, setR_same, setR_other]; exact (SRBrBase_hi0 c k srA3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm
        by_cases hu2 : u = srA2; · subst hu2; simp (disch := decide) only [ρ1, setR_same, setR_other]; exact (SRBrBase_hi0 c k srA2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm
        by_cases hu1 : u = srA1; · subst hu1; simp (disch := decide) only [ρ1, setR_same, setR_other]; exact (SRBrBase_hi0 c k srA1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm
        by_cases huT : u = srTag; · subst huT; simp (disch := decide) only [ρ1, setR_same, setR_other]; exact (SRBrBase_hi0 c k srTag (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm
        simp only [ρ2, setR_other _ _ hu3, setR_other _ _ hu2, setR_other _ _ hu1, setR_other _ _ huT]
      have s4 := hcT.seq (hc1.seq (hc2.seq hc3))
      rw [hclEq] at s4
      have hbody := s1.seq (s2.seq (s3.seq s4))
      have hrest := ih (by omega) htfRest
      have ⟨c1, hc1', he1⟩ := hbody.out (out' := E (Ws c) (backBNG (Ms c) Y S (stepCondRev inW val (afterHBefore c (rem + 1)) g) 0 0)) (by simp; rfl)
      have ⟨c2, hc2', he2⟩ := hrest
      have hstep : Runs w (.whileNZ srNG srBackBody) ρ0 w.length (SRBrBase c k) w.length (c1 + c2 + 4)
          (E (Ws c) (backBNG (Ms c) Y S (stepCondRev inW val (afterHBefore c (rem + 1)) g) 0 0) ++
           E (Ws c) (backBNG (Ms c) Y S (condRevGates inW val (afterHBefore c rem) (c.gates.take rem).reverse) 0 0)) :=
        ⟨c1 + c2 + 4, Nat.le_refl _, Exec.whileS hρ0NZ he1 he2⟩
      refine (hstep.mono ?_).out ?_
      · have hgtB : gateTag g ≤ 4 := by cases g <;> simp [gateTag]
        have ha1B : gateArg1 g ≤ n + c.ancillas := by cases g with | cnot a _ _ => exact Nat.le_of_lt a.isLt | toffoli a _ _ _ _ => exact Nat.le_of_lt a.isLt | _ => simp [gateArg1]
        have ha2B : gateArg2 g ≤ n + c.ancillas := by cases g with | toffoli _ b _ _ _ => exact Nat.le_of_lt b.isLt | _ => simp [gateArg2]
        have ha3B : gateArg3 g ≤ n + c.ancillas := by cases g with | x t => simp only [gateArg3]; exact Nat.le_of_lt t.isLt | cnot _ t _ => simp only [gateArg3]; exact Nat.le_of_lt t.isLt | toffoli _ _ t _ _ => simp only [gateArg3]; exact Nat.le_of_lt t.isLt | h t => simp only [gateArg3]; exact Nat.le_of_lt t.isLt
        have hd3 := cb_d (B := B) (c := 10000) (show 3 ≤ 4 by decide)
        have hd1 := cb_d (B := B) (c := 100) (show 1 ≤ 4 by decide)
        rw [Nat.succ_mul]
        unfold cb at hc1' hc2' hd3 hd1 ⊢; simp only [Nat.pow_one] at hd1; unfold Ms at hMA; omega
      · dsimp only [g, Ms]; rw [← E_append, ← backBNG_append_tf _ _ htfStep, ← hsplit]
  have hInitAH : afterHBefore c c.gates.length = fun _ => true := by
    funext u; simp [afterHBefore, List.drop_length, hCountOn]
  have hInitEq : condRevGates inW val (afterHBefore c c.gates.length) (c.gates.take c.gates.length).reverse =
      branchRevGates c k := by
    rw [hInitAH, List.take_length]; rfl
  have hl := hloop c.gates.length (Nat.le_refl _) (by rw [hInitEq]; exact hRevTF)
  have hl' := hl.out (out' := E (Ws c) (backBNG (Ms c) Y S (branchRevGates c k) 0 0)) (by dsimp only [Ms]; rw [hInitEq])
  refine ((hrew.seq (hsk.seq (hcnt.seq hl'))).mono ?_).out (by simp)
  have hmul : c.gates.length * cb B 170000 4 ≤ cb B 170000 5 := by
    unfold cb
    rw [Nat.pow_succ (B + 1) 4]
    calc c.gates.length * (170000 * (B + 1) ^ 4)
        ≤ (B + 1) * (170000 * (B + 1) ^ 4) := Nat.mul_le_mul_right _ (by omega)
      _ = 170000 * ((B + 1) ^ 4 * (B + 1)) := by rw [Nat.mul_comm (B + 1) _, Nat.mul_assoc]
  have hd2 := cb_d (B := B) (c := 600) (show 2 ≤ 5 by decide)
  have hd3 := cb_d (B := B) (c := 1000) (show 3 ≤ 5 by decide)
  have hd1 := cb_d (B := B) (c := 10) (show 1 ≤ 5 by decide)
  unfold cb at hmul hd2 hd3 hd1 ⊢; simp only [Nat.pow_one] at hd1; omega



/-! ### 4.6 Per-Branch Post-Pass, Branch Loop, Output Stage, and Full P-Uniform Emitter -/

def srCtrl : Stmt NR :=
  .seq (andM eInitAct eNoxM eS6)
    (.seq (copyM eY eS7)
      (.seq (notM eS7)
        (.seq (andM eS6 eS7 eS8)
          (.seq (copyM eS6 eS9)
            (.seq (copyM eS8 eS9)
              (.seq (copyM eS6 eS10) (notM eS10)))))))

def eSR_BrX : Ex NR := .add (.const 1) (.mul (.reg rI1) (.reg rQ))
def eSR_BrY : Ex NR := .add (.reg rX) (.reg rNN)
def eSR_BrS : Ex NR := .add (.add (.reg RM.rY) (.const 3)) (.mul (.const 3) (.reg rM))

def srBranchBody : Stmt NR :=
  .seq (setE rX eSR_BrX)
    (.seq (setE RM.rY eSR_BrY)
      (.seq (setE rS eSR_BrS)
        (.seq (notM eInitZ)
          (.seq (notM eInitAct)
            (.seq srBack
              (.seq ltDot
                (.seq ltNox
                  (.seq srCtrl
                    (.seq ltCells
                      (.seq (clear rS) (.seq (clear RM.rY) (clear rX))))))))))))

def srBranchStage : Stmt NR := loopE rI1 rC1 (.reg rV) srBranchBody

def eGoodS : Ex NR := .sub (.add (.reg rI1) (.const 1)) (.reg rV)

def srOutStage : Stmt NR :=
  loopE rI1 rC1 (.reg rNN) (ifE eGoodS (copyM LogToffoliUniform.eXEI LogToffoliUniform.eOC) .skip)

/-- **The full P-uniform emitter for `compileStabSplit`.** -/
def srEmitter : Stmt NR :=
  .seq srSetup (.seq ltHeader (.seq (notM eInitOH) (.seq srBranchStage srOutStage)))

private theorem srDot_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat) (p : Nat)
    (hk : k < Vs c)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    let Y := 1 + k * Qs c + Ns c
    Runs (encodeQuantumCircuit c) ltDot (SRBrBase c k) p (SRBrBase c k) p (cb B 16000 3)
      (E (Ws c) ((List.range n).flatMap fun i => andG (Y + 1 + Ms c + c.ancillas + i) (As c + i) Y)) := by
  intro Y
  let w := encodeQuantumCircuit c
  obtain ⟨_, hMA, _, _, _, _, hNA, _, _, _⟩ := sr_bounds c
  have hYW : Y + 3 + 3 * Ms c ≤ Ws c := by
    have h1 : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right _ hk
    simp only [Y, Ws, As, OUTs, XEs, Qs, Rs, Nat.succ_mul] at h1 ⊢; omega
  have h4W : 4 * Ws c + 10 ≤ B := by unfold Ws; omega
  have h := loopE_spec (w := w) B rI3 rC3 (by decide) (by decide) (by decide)
    (.reg rN) (by decide) (andM eDotZ eDotX eY) (SRBrBase c k) p (SRBrBase_clean c k)
    (SRBrBase_hi0 c k rI3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (SRBrBase_hi0 c k rC3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp only [Ex.AllLe, SRBrBase_val_lt c k rN (by decide), SRG_N]; omega)
    15000 2 (by decide)
    (fun i => E (Ws c) (andG (Y + 1 + Ms c + c.ancillas + i) (As c + i) Y))
    (fun i hi => by
      simp only [Ex.eval, SRBrBase_val_lt c k rN (by decide), SRG_N] at hi
      let ρ := setR (setR (SRBrBase c k) rI3 i) rC3 (n - i)
      have hρc : Clean ρ := ((SRBrBase_clean c k).setR _ (by decide) _).setR _ (by decide) _
      have hY : ρ RM.rY = Y := by dsimp only [ρ, SRBrBase]; simp (disch := decide) only [setR_other, setR_same]; rfl
      have hM : ρ rM = Ms c := by simp (disch := decide) only [ρ, setR_other, SRBrBase_val_lt c k rM (by decide), SRG_M]
      have hANC : ρ rANC = c.ancillas := by simp (disch := decide) only [ρ, setR_other, SRBrBase_val_lt c k rANC (by decide), SRG_ANC]
      have hA : ρ rA = As c := by simp (disch := decide) only [ρ, setR_other, SRBrBase_val_lt c k rA (by decide), SRG_A]
      have hW : ρ rW = Ws c := by simp (disch := decide) only [ρ, setR_other, SRBrBase_val_lt c k rW (by decide), SRG_W]
      have hI3 : ρ rI3 = i := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hm := andM_spec (w := w) B eDotZ eDotX eY sm_eDotZ sm_eDotX sm_eY ρ p hρc
        (by simp only [eDotZ, Ex.AllLe, Ex.eval, hY, hM, hANC, hI3]; unfold Ws at hYW; unfold Ms at hYW ⊢; omega)
        (by simp only [eDotX, Ex.AllLe, Ex.eval, hA, hI3]; unfold Ws at hYW; omega)
        (by simp only [eY, Ex.AllLe, hY]; unfold Ws at hYW; omega)
        (by simp only [eDotZ, eDotX, eY, Ex.eval, hY, hM, hANC, hA, hI3, hW]; unfold Ws at hYW; unfold Ms at hYW ⊢; omega)
      rw [hW] at hm
      exact (hm.mono (by unfold cb; omega)).out (by simp only [eDotZ, eDotX, eY, Ex.eval, hY, hM, hANC, hA, hI3]))
  simp only [Ex.eval, SRBrBase_val_lt c k rN (by decide), SRG_N] at h
  exact (h.mono (cb_c (by decide))).out (by simp [E_flatMap])

private theorem srNox_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat) (p : Nat)
    (hk : k < Vs c)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    let Y := 1 + k * Qs c + Ns c
    Runs (encodeQuantumCircuit c) ltNox (SRBrBase c k) p (SRBrBase c k) p (cb B 26000 3)
      (E (Ws c) (notG (Y + 1 + 2 * Ms c) ++
        (List.range (Ms c)).flatMap fun i =>
          notG (Y + 1 + i) ++
          andG (Y + 1 + 2 * Ms c + i) (Y + 1 + i) (Y + 1 + 2 * Ms c + i + 1) ++
          notG (Y + 1 + i))) := by
  intro Y
  let w := encodeQuantumCircuit c
  obtain ⟨_, hMA, _, _, _, _, _, _, _, _⟩ := sr_bounds c
  have hYW : Y + 3 + 3 * Ms c ≤ Ws c := by
    have h1 : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right _ hk
    simp only [Y, Ws, As, OUTs, XEs, Qs, Rs, Nat.succ_mul] at h1 ⊢; omega
  have h4W : 4 * Ws c + 10 ≤ B := by unfold Ws; omega
  have hY0 : SRBrBase c k RM.rY = Y := by dsimp only [SRBrBase]; simp (disch := decide) only [setR_other, setR_same]; rfl
  have hM0 : SRBrBase c k rM = Ms c := by rw [SRBrBase_val_lt c k rM (by decide), SRG_M]
  have hW0 : SRBrBase c k rW = Ws c := by rw [SRBrBase_val_lt c k rW (by decide), SRG_W]
  have s1 := notM_spec (w := w) B LogToffoliUniform.eNox0 LogToffoliUniform.sm_eNox0 (SRBrBase c k) p (SRBrBase_clean c k)
    (by simp only [LogToffoliUniform.eNox0, Ex.AllLe, Ex.eval, hY0, hM0]; unfold Ws at hYW; omega)
    (by simp only [LogToffoliUniform.eNox0, Ex.eval, hY0, hM0, hW0]; omega)
  rw [hW0] at s1
  have s1' := s1.out (out' := E (Ws c) (notG (Y + 1 + 2 * Ms c))) (by simp only [LogToffoliUniform.eNox0, Ex.eval, hY0, hM0])
  have s2 := loopE_spec (w := w) B rI3 rC3 (by decide) (by decide) (by decide)
    (.reg rM) (by decide) (.seq (notM LogToffoliUniform.eXi) (.seq (andM LogToffoliUniform.eNoxI LogToffoliUniform.eXi LogToffoliUniform.eNoxI1) (notM LogToffoliUniform.eXi)))
    (SRBrBase c k) p (SRBrBase_clean c k)
    (SRBrBase_hi0 c k rI3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (SRBrBase_hi0 c k rC3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp only [Ex.AllLe, hM0]; omega)
    21000 2 (by decide)
    (fun i => E (Ws c) (notG (Y + 1 + i) ++
      andG (Y + 1 + 2 * Ms c + i) (Y + 1 + i) (Y + 1 + 2 * Ms c + i + 1) ++ notG (Y + 1 + i)))
    (fun i hi => by
      simp only [Ex.eval, hM0] at hi
      let ρ := setR (setR (SRBrBase c k) rI3 i) rC3 (Ms c - i)
      have hρc : Clean ρ := ((SRBrBase_clean c k).setR _ (by decide) _).setR _ (by decide) _
      have hY : ρ RM.rY = Y := by simp (disch := decide) only [ρ, setR_other, hY0]
      have hM : ρ rM = Ms c := by simp (disch := decide) only [ρ, setR_other, hM0]
      have hW : ρ rW = Ws c := by simp (disch := decide) only [ρ, setR_other, hW0]
      have hI3 : ρ rI3 = i := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have m1 := notM_spec (w := w) B LogToffoliUniform.eXi LogToffoliUniform.sm_eXi ρ p hρc
        (by simp only [LogToffoliUniform.eXi, Ex.AllLe, Ex.eval, hY, hI3]; unfold Ws at hYW; omega)
        (by simp only [LogToffoliUniform.eXi, Ex.eval, hY, hI3, hW]; omega)
      have m2 := andM_spec (w := w) B LogToffoliUniform.eNoxI LogToffoliUniform.eXi LogToffoliUniform.eNoxI1 LogToffoliUniform.sm_eNoxI LogToffoliUniform.sm_eXi LogToffoliUniform.sm_eNoxI1 ρ p hρc
        (by simp only [LogToffoliUniform.eNoxI, LogToffoliUniform.eNox0, Ex.AllLe, Ex.eval, hY, hM, hI3]; unfold Ws at hYW; omega)
        (by simp only [LogToffoliUniform.eXi, Ex.AllLe, Ex.eval, hY, hI3]; unfold Ws at hYW; omega)
        (by simp only [LogToffoliUniform.eNoxI1, LogToffoliUniform.eNoxI, LogToffoliUniform.eNox0, Ex.AllLe, Ex.eval, hY, hM, hI3]; unfold Ws at hYW; omega)
        (by simp only [LogToffoliUniform.eNoxI, LogToffoliUniform.eNoxI1, LogToffoliUniform.eNox0, LogToffoliUniform.eXi, Ex.eval, hY, hM, hI3, hW]; omega)
      rw [hW] at m1 m2
      refine ((m1.seq (m2.seq m1)).mono (by unfold cb; omega)).out ?_
      simp only [LogToffoliUniform.eXi, LogToffoliUniform.eNoxI, LogToffoliUniform.eNoxI1, LogToffoliUniform.eNox0, Ex.eval, hY, hM, hI3, E_append, List.append_assoc])
  simp only [Ex.eval, hM0] at s2
  refine ((s1'.seq s2).mono ?_).out (by simp [E_append, E_flatMap])
  have h1 : cb B 3000 2 ≤ cb B 3000 3 := cb_d (by omega)
  simp only [Ex.cc, show (2 : Nat) + 1 = 3 from rfl]
  unfold cb at h1 ⊢; omega

private theorem srCtrl_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat) (p : Nat)
    (hk : k < Vs c)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    let Y := 1 + k * Qs c + Ns c
    let S := Y + 3 + 3 * Ms c
    Runs (encodeQuantumCircuit c) srCtrl (SRBrBase c k) p (SRBrBase c k) p (cb B 50000 2)
      (E (Ws c) (andG (Y + 2 + 3 * Ms c) (Y + 1 + 3 * Ms c) (S + 6) ++
        copyG Y (S + 7) ++ notG (S + 7) ++
        andG (S + 6) (S + 7) (S + 8) ++
        copyG (S + 6) (S + 9) ++ copyG (S + 8) (S + 9) ++
        copyG (S + 6) (S + 10) ++ notG (S + 10))) := by
  intro Y S
  let w := encodeQuantumCircuit c
  have hSW : S + 11 ≤ Ws c := by
    have h1 : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right _ hk
    simp only [S, Y, Ws, As, OUTs, XEs, Qs, Rs, Nat.succ_mul] at h1 ⊢; omega
  have h4W : 4 * Ws c + 10 ≤ B := by unfold Ws; omega
  have hc := SRBrBase_clean c k
  have hY : SRBrBase c k RM.rY = Y := by dsimp only [SRBrBase]; simp (disch := decide) only [setR_other, setR_same]; rfl
  have hS : SRBrBase c k rS = S := by dsimp only [SRBrBase]; simp only [setR_same]; rfl
  have hM : SRBrBase c k rM = Ms c := by rw [SRBrBase_val_lt c k rM (by decide), SRG_M]
  have hW : SRBrBase c k rW = Ws c := by rw [SRBrBase_val_lt c k rW (by decide), SRG_W]
  have hY_all : eY.AllLe (SRBrBase c k) B := by simp only [eY, Ex.AllLe, hY]; unfold S Ws at hSW; omega
  have hIA_all : eInitAct.AllLe (SRBrBase c k) B := by simp only [eInitAct, Ex.AllLe, Ex.eval, hY, hM]; unfold S Ws at hSW; omega
  have hNM_all : eNoxM.AllLe (SRBrBase c k) B := by simp only [eNoxM, Ex.AllLe, Ex.eval, hY, hM]; unfold S Ws at hSW; omega
  have hS6_all : eS6.AllLe (SRBrBase c k) B := by simp only [eS6, Ex.AllLe, Ex.eval, hS]; unfold Ws at hSW; omega
  have hS7_all : eS7.AllLe (SRBrBase c k) B := by simp only [eS7, Ex.AllLe, Ex.eval, hS]; unfold Ws at hSW; omega
  have hS8_all : eS8.AllLe (SRBrBase c k) B := by simp only [eS8, Ex.AllLe, Ex.eval, hS]; unfold Ws at hSW; omega
  have hS9_all : eS9.AllLe (SRBrBase c k) B := by simp only [eS9, Ex.AllLe, Ex.eval, hS]; unfold Ws at hSW; omega
  have hS10_all : eS10.AllLe (SRBrBase c k) B := by simp only [eS10, Ex.AllLe, Ex.eval, hS]; unfold Ws at hSW; omega
  have m1 := andM_spec (w := w) B eInitAct eNoxM eS6 sm_eInitAct sm_eNoxM sm_eS6 (SRBrBase c k) p hc hIA_all hNM_all hS6_all
    (by simp only [eInitAct, eNoxM, eS6, Ex.eval, hY, hM, hS, hW]; unfold S at hSW ⊢; omega)
  have m2 := copyM_spec (w := w) B eY eS7 sm_eY sm_eS7 (SRBrBase c k) p hc hY_all hS7_all
    (by simp only [eY, eS7, Ex.eval, hY, hS, hW]; unfold S at hSW ⊢; omega)
  have m3 := notM_spec (w := w) B eS7 sm_eS7 (SRBrBase c k) p hc hS7_all (by simp only [eS7, Ex.eval, hS, hW]; omega)
  have m4 := andM_spec (w := w) B eS6 eS7 eS8 sm_eS6 sm_eS7 sm_eS8 (SRBrBase c k) p hc hS6_all hS7_all hS8_all
    (by simp only [eS6, eS7, eS8, Ex.eval, hS, hW]; omega)
  have m5 := copyM_spec (w := w) B eS6 eS9 sm_eS6 sm_eS9 (SRBrBase c k) p hc hS6_all hS9_all
    (by simp only [eS6, eS9, Ex.eval, hS, hW]; omega)
  have m6 := copyM_spec (w := w) B eS8 eS9 sm_eS8 sm_eS9 (SRBrBase c k) p hc hS8_all hS9_all
    (by simp only [eS8, eS9, Ex.eval, hS, hW]; omega)
  have m7 := copyM_spec (w := w) B eS6 eS10 sm_eS6 sm_eS10 (SRBrBase c k) p hc hS6_all hS10_all
    (by simp only [eS6, eS10, Ex.eval, hS, hW]; omega)
  have m8 := notM_spec (w := w) B eS10 sm_eS10 (SRBrBase c k) p hc hS10_all (by simp only [eS10, Ex.eval, hS, hW]; omega)
  rw [hW] at m1 m2 m3 m4 m5 m6 m7 m8
  refine ((m1.seq (m2.seq (m3.seq (m4.seq (m5.seq (m6.seq (m7.seq m8))))))).mono (by unfold cb; omega)).out ?_
  simp only [eInitAct, eNoxM, eY, eS6, eS7, eS8, eS9, eS10, Ex.eval, hY, hM, hS, E_append, List.append_assoc]

private theorem srCells_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat) (p : Nat)
    (hk : k < Vs c)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    let X := 1 + k * Qs c
    let Y := X + Ns c
    let S := Y + 3 + 3 * Ms c
    Runs (encodeQuantumCircuit c) ltCells (SRBrBase c k) p (SRBrBase c k) p (cb B 50000 3)
      (E (Ws c) ((List.range (Ns c)).flatMap (cellGates (Ns c) X (Qs c) (S + 7)))) := by
  intro X Y S
  let w := encodeQuantumCircuit c
  obtain ⟨_, _, _, _, _, _, hNA, hQA, _, _⟩ := sr_bounds c
  have hXQW : X + Qs c + Ns c ≤ Ws c := by
    have h1 : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right _ hk
    simp only [X, Ws, As, OUTs, XEs, Nat.succ_mul] at h1 ⊢; omega
  have hSW : S + 11 ≤ Ws c := by
    have h1 : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right _ hk
    simp only [S, Y, X, Ws, As, OUTs, XEs, Qs, Rs, Nat.succ_mul] at h1 ⊢; omega
  have h4W : 4 * Ws c + 10 ≤ B := by unfold Ws; omega
  have hX0 : SRBrBase c k rX = X := by dsimp only [SRBrBase]; simp (disch := decide) only [setR_other, setR_same]; rfl
  have hS0 : SRBrBase c k rS = S := by dsimp only [SRBrBase]; simp only [setR_same]; rfl
  have hNN0 : SRBrBase c k rNN = Ns c := by rw [SRBrBase_val_lt c k rNN (by decide), SRG_NN]
  have hQ0 : SRBrBase c k rQ = Qs c := by rw [SRBrBase_val_lt c k rQ (by decide), SRG_Q]
  have hW0 : SRBrBase c k rW = Ws c := by rw [SRBrBase_val_lt c k rW (by decide), SRG_W]
  have h := loopE_spec (w := w) B rI3 rC3 (by decide) (by decide) (by decide)
    (.reg rNN) (by decide) ltSegC (SRBrBase c k) p (SRBrBase_clean c k)
    (SRBrBase_hi0 c k rI3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (SRBrBase_hi0 c k rC3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp only [Ex.AllLe, hNN0]; omega)
    46000 2 (by decide)
    (fun i => E (Ws c) (cellGates (Ns c) X (Qs c) (S + 7) i))
    (fun i hi => by
      simp only [Ex.eval, hNN0] at hi
      let ρ := setR (setR (SRBrBase c k) rI3 i) rC3 (Ns c - i)
      have hρc : Clean ρ := ((SRBrBase_clean c k).setR _ (by decide) _).setR _ (by decide) _
      have hX : ρ rX = X := by simp (disch := decide) only [ρ, setR_other, hX0]
      have hS : ρ rS = S := by simp (disch := decide) only [ρ, setR_other, hS0]
      have hNN : ρ rNN = Ns c := by simp (disch := decide) only [ρ, setR_other, hNN0]
      have hQ : ρ rQ = Qs c := by simp (disch := decide) only [ρ, setR_other, hQ0]
      have hW : ρ rW = Ws c := by simp (disch := decide) only [ρ, setR_other, hW0]
      have hI3 : ρ rI3 = i := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hXQ_all : eCellXQ.AllLe ρ B := by simp only [eCellXQ, Ex.AllLe, Ex.eval, hX, hQ, hI3]; unfold Ws at hXQW; omega
      have hXm1_all : eCellXm1.AllLe ρ B := by simp only [eCellXm1, Ex.AllLe, Ex.eval, hX, hI3]; unfold Ws at hXQW; omega
      have hXp1_all : eCellXp1.AllLe ρ B := by simp only [eCellXp1, Ex.AllLe, Ex.eval, hX, hI3]; unfold Ws at hXQW; omega
      have hXC_all : eCellX.AllLe ρ B := by simp only [eCellX, Ex.AllLe, Ex.eval, hX, hI3]; unfold Ws at hXQW; omega
      have hS8_all : eS8.AllLe ρ B := by simp only [eS8, Ex.AllLe, Ex.eval, hS]; unfold Ws at hSW; omega
      have hS9_all : eS9.AllLe ρ B := by simp only [eS9, Ex.AllLe, Ex.eval, hS]; unfold Ws at hSW; omega
      have hS10_all : eS10.AllLe ρ B := by simp only [eS10, Ex.AllLe, Ex.eval, hS]; unfold Ws at hSW; omega
      have s1 : Runs w (ifE (.reg rI3) .skip (andM eS8 eCellXm1 eCellXQ)) ρ p ρ p (cb B 15000 2)
          (E (Ws c) (if 0 < i then andG (S + 7 + 1) (X + i - 1) (X + Qs c + i) else [])) := by
        refine (ifE_sr (w := w) B (.reg rI3) (by decide) (by decide) (by decide)
          .skip (andM eS8 eCellXm1 eCellXQ) ρ ρ p p (cb B 14000 2) _ hρc
          (by simp only [Ex.AllLe, hI3]; omega)
          (fun h0 => by
            simp only [Ex.eval, hI3] at h0
            exact ((Runs.skip ρ p).mono (Nat.zero_le _)).out (by simp [h0, E, encodeClassicalGates]))
          (fun hnz => by
            simp only [Ex.eval, hI3] at hnz
            have hm := andM_spec (w := w) B eS8 eCellXm1 eCellXQ sm_eS8 sm_eCellXm1 sm_eCellXQ ρ p hρc
              hS8_all hXm1_all hXQ_all
              (by simp only [eS8, eCellXm1, eCellXQ, Ex.eval, hS, hX, hQ, hI3, hW]; omega)
            rw [hW] at hm
            exact (hm.mono (by unfold cb; omega)).out (by simp [show 0 < i by omega, eS8, eCellXm1, eCellXQ, Ex.eval, hS, hX, hQ, hI3]))).mono (by unfold cb; omega)
      have s2 : Runs w (ifE eCellNi1 .skip (andM eS9 eCellXp1 eCellXQ)) ρ p ρ p (cb B 15000 2)
          (E (Ws c) (if i + 1 < Ns c then andG (S + 7 + 2) (X + i + 1) (X + Qs c + i) else [])) := by
        refine (ifE_sr (w := w) B eCellNi1 (by decide) (by decide) (by decide)
          .skip (andM eS9 eCellXp1 eCellXQ) ρ ρ p p (cb B 14000 2) _ hρc
          (by simp only [eCellNi1, Ex.AllLe, Ex.eval, hNN, hI3]; omega)
          (fun h0 => by
            simp only [eCellNi1, Ex.eval, hNN, hI3] at h0
            exact ((Runs.skip ρ p).mono (Nat.zero_le _)).out (by simp [show ¬(i + 1 < Ns c) by omega, E, encodeClassicalGates]))
          (fun hnz => by
            simp only [eCellNi1, Ex.eval, hNN, hI3] at hnz
            have hm := andM_spec (w := w) B eS9 eCellXp1 eCellXQ sm_eS9 sm_eCellXp1 sm_eCellXQ ρ p hρc
              hS9_all hXp1_all hXQ_all
              (by simp only [eS9, eCellXp1, eCellXQ, Ex.eval, hS, hX, hQ, hI3, hW]; omega)
            rw [hW] at hm
            exact (hm.mono (by unfold cb; omega)).out (by simp [show i + 1 < Ns c by omega, eS9, eCellXp1, eCellXQ, Ex.eval, hS, hX, hQ, hI3]))).mono (by unfold cb; omega)
      have s3 := andM_spec (w := w) B eS10 eCellX eCellXQ sm_eS10 sm_eCellX sm_eCellXQ ρ p hρc
        hS10_all hXC_all hXQ_all
        (by simp only [eS10, eCellX, eCellXQ, Ex.eval, hS, hX, hQ, hI3, hW]; omega)
      rw [hW] at s3
      refine ((s1.seq (s2.seq s3)).mono (by unfold cb; omega)).out ?_
      simp only [cellGates, eS10, eCellX, eCellXQ, Ex.eval, hS, hX, hQ, hI3, E_append, List.append_assoc])
  simp only [Ex.eval, hNN0] at h
  exact (h.mono (cb_c (by decide))).out (by simp [E_flatMap])

private theorem srBranchBody_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (hk : k < Vs c) (hTF : toffoliCount (branchFwdGates c k) = 0)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    let w := encodeQuantumCircuit c
    let ρ0 := setR (setR (SRG c) rI1 k) rC1 (Vs c - k)
    Runs w srBranchBody ρ0 w.length ρ0 w.length (cb B 360000 5)
      (E (Ws c) (stabBranchStepNG c k)) := by
  intro w ρ0
  obtain ⟨_, hMA, hVA, _, _, _, hNA, hQA, _, _⟩ := sr_bounds c
  let X := 1 + k * Qs c
  let Y := X + Ns c
  let S := Y + 3 + 3 * Ms c
  have hYW : Y + 3 + 3 * Ms c ≤ Ws c := by
    have h1 : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right _ hk
    simp only [Y, X, Ws, As, OUTs, XEs, Qs, Rs, Nat.succ_mul] at h1 ⊢; omega
  have h4W : 4 * Ws c + 10 ≤ B := by unfold Ws; omega
  have hρ0c : Clean ρ0 := ((SRG_clean c).setR _ (by decide) _).setR _ (by decide) _
  have hSetX := setE_to (w := w) B rX (by decide) eSR_BrX (by decide) ρ0 w.length hρ0c
    (by simp (disch := decide) only [eSR_BrX, Ex.AllLe, Ex.eval, ρ0, setR_other, setR_same, SRG_Q]
        have h1 : k * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right _ (Nat.le_of_lt hk)
        have h2 : Vs c * Qs c ≤ As c := by unfold As OUTs XEs; omega
        omega)
    (by simp (disch := decide) only [ρ0, setR_other]; exact SRG_hi c rX (by decide))
    X (by simp (disch := decide) only [eSR_BrX, Ex.eval, ρ0, setR_other, setR_same, SRG_Q]; rfl) (by decide)
  let ρ1 := setR ρ0 rX X
  have hρ1c : Clean ρ1 := hρ0c.setR _ (by decide) _
  have hSetY := setE_to (w := w) B RM.rY (by decide) eSR_BrY (by decide) ρ1 w.length hρ1c
    (by simp (disch := decide) only [eSR_BrY, Ex.AllLe, Ex.eval, ρ1, ρ0, setR_other, setR_same, SRG_NN]; dsimp only [Y, X] at hYW ⊢; unfold Ws at hYW; omega)
    (by simp (disch := decide) only [ρ1, ρ0, setR_other]; exact SRG_hi c RM.rY (by decide))
    Y (by simp (disch := decide) only [eSR_BrY, Ex.eval, ρ1, ρ0, setR_other, setR_same, SRG_NN]; rfl) (by decide)
  let ρ2 := setR ρ1 RM.rY Y
  have hρ2c : Clean ρ2 := hρ1c.setR _ (by decide) _
  have hSetS := setE_to (w := w) B rS (by decide) eSR_BrS (by decide) ρ2 w.length hρ2c
    (by simp (disch := decide) only [eSR_BrS, Ex.AllLe, Ex.eval, ρ2, ρ1, ρ0, setR_other, setR_same, SRG_M]; dsimp only [S, Y, X] at hYW ⊢; unfold Ws at hYW; omega)
    (by simp (disch := decide) only [ρ2, ρ1, ρ0, setR_other]; exact SRG_hi c rS (by decide))
    S (by simp (disch := decide) only [eSR_BrS, Ex.eval, ρ2, ρ1, ρ0, setR_other, setR_same, SRG_M]; rfl) (by decide)
  have hBaseEq : setR ρ2 rS S = SRBrBase c k := rfl
  rw [hBaseEq] at hSetS
  have hY0 : SRBrBase c k RM.rY = Y := by dsimp only [SRBrBase]; simp (disch := decide) only [setR_other, setR_same]; rfl
  have hM0 : SRBrBase c k rM = Ms c := by rw [SRBrBase_val_lt c k rM (by decide), SRG_M]
  have hOQ0 : SRBrBase c k rOQ = c.output.val := by rw [SRBrBase_val_lt c k rOQ (by decide), SRG_OQ]
  have hW0 : SRBrBase c k rW = Ws c := by rw [SRBrBase_val_lt c k rW (by decide), SRG_W]
  have sIZ := notM_spec (w := w) B eInitZ sm_eInitZ (SRBrBase c k) w.length (SRBrBase_clean c k)
    (by simp only [eInitZ, Ex.AllLe, Ex.eval, hY0, hM0, hOQ0]; have := c.output.isLt; unfold Ws at hYW; unfold Ms at hYW ⊢; omega)
    (by simp only [eInitZ, Ex.eval, hY0, hM0, hOQ0, hW0]; have := c.output.isLt; unfold Ms at hYW ⊢; omega)
  rw [hW0] at sIZ
  have sIZ' := sIZ.out (out' := E (Ws c) (notG (Y + 1 + Ms c + c.output.val))) (by simp only [eInitZ, Ex.eval, hY0, hM0, hOQ0])
  have sIA := notM_spec (w := w) B eInitAct sm_eInitAct (SRBrBase c k) w.length (SRBrBase_clean c k)
    (by simp only [eInitAct, Ex.AllLe, Ex.eval, hY0, hM0]; unfold Ws at hYW; omega)
    (by simp only [eInitAct, Ex.eval, hY0, hM0, hW0]; omega)
  rw [hW0] at sIA
  have sIA' := sIA.out (out' := E (Ws c) (notG (Y + 2 + 3 * Ms c))) (by simp only [eInitAct, Ex.eval, hY0, hM0])
  have sBk := srBack_spec c B k hk hTF w.length (by unfold w; omega) hB
  have sDt := srDot_spec c B k w.length hk hB
  have sNx := srNox_spec c B k w.length hk hB
  have sCt := srCtrl_spec c B k w.length hk hB
  have sCl := srCells_spec c B k w.length hk hB
  have hclS := clear_spec (w := w) rS (SRBrBase c k) w.length
  have hclY := clear_spec (w := w) RM.rY (setR (SRBrBase c k) rS 0) w.length
  have hclX := clear_spec (w := w) rX (setR (setR (SRBrBase c k) rS 0) RM.rY 0) w.length
  have hSval : SRBrBase c k rS = S := by dsimp only [SRBrBase]; simp only [setR_same]; rfl
  have hYval : (setR (SRBrBase c k) rS 0) RM.rY = Y := by simp (disch := decide) only [setR_other, hY0]
  have hXval : (setR (setR (SRBrBase c k) rS 0) RM.rY 0) rX = X := by
    simp (disch := decide) only [SRBrBase, setR_other, setR_same]; rfl
  have hEndEq : setR (setR (setR (SRBrBase c k) rS 0) RM.rY 0) rX 0 = ρ0 := by
    funext u
    by_cases huX : u = rX; · subst huX; simp (disch := decide) only [ρ0, setR_same, setR_other]; exact (SRG_hi c rX (by decide)).symm
    by_cases huY : u = RM.rY; · subst huY; simp (disch := decide) only [ρ0, setR_same, setR_other]; exact (SRG_hi c RM.rY (by decide)).symm
    by_cases huS : u = rS; · subst huS; simp (disch := decide) only [ρ0, setR_same, setR_other]; exact (SRG_hi c rS (by decide)).symm
    simp only [SRBrBase, ρ0, setR_other _ _ huX, setR_other _ _ huY, setR_other _ _ huS]
  have sClAll := hclS.seq (hclY.seq hclX)
  rw [hEndEq] at sClAll
  refine ((hSetX.seq (hSetY.seq (hSetS.seq (sIZ'.seq (sIA'.seq (sBk.seq (sDt.seq (sNx.seq (sCt.seq (sCl.seq sClAll)))))))))).mono ?_).out ?_
  · have hd2_620 := cb_d (B := B) (c := 620) (show 2 ≤ 5 by decide)
    have hd2_3000 := cb_d (B := B) (c := 3000) (show 2 ≤ 5 by decide)
    have hd2_50000 := cb_d (B := B) (c := 50000) (show 2 ≤ 5 by decide)
    have hd3_16000 := cb_d (B := B) (c := 16000) (show 3 ≤ 5 by decide)
    have hd3_26000 := cb_d (B := B) (c := 26000) (show 3 ≤ 5 by decide)
    have hd3_50000 := cb_d (B := B) (c := 50000) (show 3 ≤ 5 by decide)
    have hd1_100 := cb_d (B := B) (c := 100) (show 1 ≤ 5 by decide)
    rw [hSval, hYval, hXval]
    unfold cb at hd2_620 hd2_3000 hd2_50000 hd3_16000 hd3_26000 hd3_50000 hd1_100 ⊢
    simp only [Nat.pow_one] at hd1_100
    dsimp only [S, Y, X] at hYW ⊢; unfold Ws at hYW; omega
  · dsimp only [X, Y, S]; simp only [stabBranchStepNG, Ms, E_append, List.nil_append, List.append_nil, List.append_assoc]

private theorem srBranchStage_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hcliff : ∀ br ∈ condBranches c (safeSplitWires c), toffoliCount br.gates = 0)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w srBranchStage (SRG c) w.length (SRG c) w.length (cb B 370000 6)
      (E (Ws c) ((List.range (Vs c)).flatMap (stabBranchStepNG c))) := by
  intro w
  obtain ⟨_, _, hVA, _, _, _, _, _, _, _⟩ := sr_bounds c
  have h := loopE_spec (w := w) B rI1 rC1 (by decide) (by decide) (by decide)
    (.reg rV) (by decide) srBranchBody (SRG c) w.length (SRG_clean c)
    (SRG_hi c rI1 (by decide)) (SRG_hi c rC1 (by decide))
    (by simp only [Ex.AllLe, SRG_V]; omega)
    360000 5 (by decide)
    (fun k => E (Ws c) (stabBranchStepNG c k))
    (fun k hk => by
      simp only [Ex.eval, SRG_V] at hk
      have hbf_mem : branchFwdGates c k ∈ condGatesBranches c.gates (safeSplitWires c) :=
        branchFwdGates_mem_condGatesBranches c k (show k < 2 ^ (safeSplitWires c).length from hk)
      have hTF : toffoliCount (branchFwdGates c k) = 0 :=
        hcliff ⟨c.ancillas, branchFwdGates c k, c.output⟩ (List.mem_map.mpr ⟨branchFwdGates c k, hbf_mem, rfl⟩)
      exact srBranchBody_spec c B k hk hTF hB)
  simp only [Ex.eval, SRG_V] at h
  exact (h.mono (cb_c (by decide))).out (by simp [E_flatMap])

private theorem srOutStage_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) (p : Nat) :
    Runs (encodeQuantumCircuit c) srOutStage (SRG c) p (SRG c) p (cb B 8000 3)
      (E (Ws c) (outGates (XEs c) (Ns c) (OUTs c) (goodPosS (Vs c)))) := by
  let w := encodeQuantumCircuit c
  obtain ⟨_, _, hVA, _, _, _, hNA, _, hXEA, hOCA⟩ := sr_bounds c
  have h4W : 4 * Ws c + 10 ≤ B := by unfold Ws; omega
  have h := loopE_spec (w := w) B rI1 rC1 (by decide) (by decide) (by decide)
    (.reg rNN) (by decide) (ifE eGoodS (copyM LogToffoliUniform.eXEI LogToffoliUniform.eOC) .skip) (SRG c) p (SRG_clean c)
    (SRG_hi c rI1 (by decide)) (SRG_hi c rC1 (by decide))
    (by simp only [Ex.AllLe, SRG_NN]; omega)
    7000 2 (by decide)
    (fun i => E (Ws c) (if goodPosS (Vs c) i then copyG (XEs c + i) (OUTs c) else []))
    (fun i hi => by
      simp only [Ex.eval, SRG_NN] at hi
      let ρ := setR (setR (SRG c) rI1 i) rC1 (Ns c - i)
      have hρc : Clean ρ := ((SRG_clean c).setR _ (by decide) _).setR _ (by decide) _
      have hI1 : ρ rI1 = i := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hV : ρ rV = Vs c := by simp (disch := decide) only [ρ, setR_other, SRG_V]
      have hXE : ρ rXE = XEs c := by simp (disch := decide) only [ρ, setR_other, SRG_XE]
      have hOC : ρ rOC = OUTs c := by simp (disch := decide) only [ρ, setR_other, SRG_OC]
      have hW : ρ rW = Ws c := by simp (disch := decide) only [ρ, setR_other, SRG_W]
      have hG_all : eGoodS.AllLe ρ B := by simp only [eGoodS, Ex.AllLe, Ex.eval, hI1, hV]; omega
      refine (ifE_sr (w := w) B eGoodS (by decide) (by decide) (by decide)
        (copyM LogToffoliUniform.eXEI LogToffoliUniform.eOC) .skip ρ ρ p p (cb B 6000 2) _ hρc hG_all
        (fun h0 => by
          simp only [eGoodS, Ex.eval, hI1, hV] at h0
          have hgp : goodPosS (Vs c) i = true := by unfold goodPosS; simp only [decide_eq_true_eq]; omega
          have hm := copyM_spec (w := w) B LogToffoliUniform.eXEI LogToffoliUniform.eOC LogToffoliUniform.sm_eXEI LogToffoliUniform.sm_eOC ρ p hρc
            (by simp only [LogToffoliUniform.eXEI, Ex.AllLe, Ex.eval, hXE, hI1]; omega)
            (by simp only [LogToffoliUniform.eOC, Ex.AllLe, hOC]; omega)
            (by simp only [LogToffoliUniform.eXEI, LogToffoliUniform.eOC, Ex.eval, hXE, hI1, hOC, hW]; unfold Ws As OUTs; omega)
          rw [hW] at hm
          exact hm.out (by simp only [hgp, ↓reduceIte, LogToffoliUniform.eXEI, LogToffoliUniform.eOC, Ex.eval, hXE, hI1, hOC]))
        (fun hnz => by
          simp only [eGoodS, Ex.eval, hI1, hV] at hnz
          have hgp : goodPosS (Vs c) i = false := by unfold goodPosS; simp only [decide_eq_false_iff_not]; omega
          exact ((Runs.skip ρ p).mono (Nat.zero_le _)).out (by simp [hgp, E, encodeClassicalGates]))).mono (by unfold cb; omega))
  simp only [Ex.eval, SRG_NN] at h
  exact (h.mono (cb_c (by decide))).out (by simp [outGates, E_flatMap])

/-- **FULL EMITTER SPECIFICATION.** `srEmitter` computes `encodeClassicalCircuit (compileStabSplit c)`
    from `encodeQuantumCircuit c` in `O(B^6)` register-machine steps. -/
theorem srEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hcliff : ∀ br ∈ condBranches c (safeSplitWires c), toffoliCount br.gates = 0)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) srEmitter (init0 n) (encodeQuantumCircuit c).length
      (SRG c) (encodeQuantumCircuit c).length (cb B 420000 6)
      (encodeClassicalCircuit (compileStabSplit c)) := by
  let L := (encodeQuantumCircuit c).length
  have hMne : n + c.ancillas ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) c.output.isLt)
  have s1 := srSetup_spec c B hB
  simp only [hMne, ↓reduceIte] at s1
  have s2 := srHeader_spec c B (by omega) L
  have s3 := srInitOH_spec c B (by omega) L
  have s4 := srBranchStage_spec c B hcliff hB
  have s5 := srOutStage_spec c B hB L
  refine ((s1.seq (s2.seq (s3.seq (s4.seq s5)))).mono ?_).out ?_
  · have a1 : cb B 35000 4 ≤ cb B 35000 6 := cb_d (by omega)
    have a2 : cb B 1000 2 ≤ cb B 1000 6 := cb_d (by omega)
    have a3 : cb B 4000 2 ≤ cb B 4000 6 := cb_d (by omega)
    have a5 : cb B 8000 3 ≤ cb B 8000 6 := cb_d (by omega)
    unfold cb at a1 a2 a3 a5 ⊢; omega
  · show [] ++ (encodeHeader (As c) (OUTs c) ++ (E (Ws c) (notG (1 + Vs c)) ++
        (E (Ws c) ((List.range (Vs c)).flatMap (stabBranchStepNG c)) ++
          E (Ws c) (outGates (XEs c) (Ns c) (OUTs c) (goodPosS (Vs c)))))) =
        encodeHeader (As c) (OUTs c) ++ E (Ws c) (compileStabSplitNG c)
    simp only [compileStabSplitNG, E_append, List.nil_append, List.append_assoc]

private theorem PolyBounded.pow6 {f : Nat → Nat} (hf : PolyBounded f) :
    PolyBounded (fun n => f n ^ 6) := by
  have h4 := CliffordUniform.PolyBounded.pow4 hf
  have h5 := PolyBounded.mul hf h4
  have h6 := PolyBounded.mul hf h5
  exact PolyBounded.mono (fun n => by
    show f n ^ 6 ≤ f n * (f n * f n ^ 4)
    have : f n ^ 6 = f n * (f n * f n ^ 4) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm _ (f n), Nat.mul_comm (f n ^ 4) (f n)]
    omega) h6

/-- **PROVED.** `compileStabSplit` preserves P-uniformity on every polynomial-size
    `LogStabSplit` quantum circuit family (with arbitrary Hadamard count and arbitrary
    Toffoli count, provided `O(log n)` safe Z-orthogonal Toffoli-control split wires
    eliminate all Toffolis). -/
theorem compileStabSplit_pUniform (f : QuantumFamily) (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogStabSplit f) :
    PUniformClassical (fun n => compileStabSplit (f n)) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hA : PolyBounded (fun n => As (f n)) :=
    (compileStabSplit_size_poly f hAnc hGates hLog).1
  have hB : PolyBounded (fun n => 100 * (n + As (f n)) + 100 + 20 * Lb n + 1) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add
      (PolyBounded.scale 100 (PolyBounded.add hn hA)) (PolyBounded.const 100))
      (PolyBounded.scale 20 hLb)) (PolyBounded.const 1)
  have hcost : PolyBounded (fun n => cb (100 * (n + As (f n)) + 100 + 20 * Lb n) 420000 6) :=
    PolyBounded.mono (fun n => Nat.le_refl _) (PolyBounded.scale 420000 (PolyBounded.pow6 hB))
  unfold PUniformClassical
  refine polyTime_compose hU srEmitter
    (fun n => encodeClassicalCircuit (compileStabSplit (f n))) _ hcost ?_
  intro n
  obtain ⟨cost, hle, hexec⟩ :=
    srEmitter_spec (f n) (100 * (n + As (f n)) + 100 + 20 * Lb n) (hLog.2 n)
      (by have := hlen n; omega)
  exact ⟨SRG (f n), _, cost, hle, hexec⟩

/-- **PROVED (unconditional).** Every language decided by a P-uniform polynomial-size
    `LogStabSplit` quantum circuit family belongs to `UniformP`. -/
theorem logStabSplit_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLog : LogStabSplit f) :
    UniformP L := by
  have hSize := compileStabSplit_size_poly f hAnc hGates hLog
  refine ⟨fun n => compileStabSplit (f n),
    compileStabSplit_pUniform f hU hAnc hGates hLog,
    hSize.1, hSize.2, ?_⟩
  intro x
  have hcorr := compileStabSplit_correct (f x.length) (hLog.2 x.length) (Bits.ofList x)
  constructor
  · intro hL; exact hcorr.1 ((hDec x).1 hL)
  · intro ha
    apply Classical.byContradiction
    intro hn
    have hf := hcorr.2 ((hDec x).2 hn)
    rw [ha] at hf; cases hf

/-- **PROVED (composed with `normalizeConeTableau`).** Every language decided by a P-uniform
    polynomial-size quantum circuit family whose `normalizeConeTableau` normal form satisfies
    `LogStabSplit` belongs to `UniformP`. -/
theorem normalizeConeTableau_logStabSplit_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLog : LogStabSplit (fun n => normalizeConeTableau (f n))) :
    UniformP L := by
  refine logStabSplit_in_uniformP
    (TableauToffoliUniform.normalizeConeTableau_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => TableauToffoliCore.normalizeConeTableau_gates_le (f n)) hGates)
    (TableauToffoliCore.normalizeConeTableau_decides hDec)
    hLog

end StabSplitEmitter


/-! ## 5. Strict Separation Witness Over `normalizeConeTableau` (and All 8 Prior Normalizers) -/

/-- **STRICT SEPARATION (PROVED).**
    `LogStabSplit` / `compileStabSplit` strictly beats `LogHadamard`, `LogToffoli`,
    `SplitLogToffoli`, `normalizeConeH`, `normalizeConeHT`, `normalizeConeBasisHT`,
    `normalizeConeCommute`, `normalizeConeCascade`, `normalizeConePlus`,
    `normalizeConeZX`, AND `normalizeConeTableau` simultaneously on the explicit
    P-uniform poly-size family `stabRankWitnessFamily`, collapsing it to stabilizer
    rank 2 (`LogStabSplit`) and placing its language in `UniformP`. -/
theorem stabRankWitnessFamily_strict_separation :
    PUniformQuantum stabRankWitnessFamily ∧
    PolyBounded (fun n => (stabRankWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (stabRankWitnessFamily n).gates.length) ∧
    DecidesQuantum stabRankWitnessFamily stabRankWitnessLang ∧
    ¬ LogHadamard stabRankWitnessFamily ∧
    ¬ LogToffoli stabRankWitnessFamily ∧
    ¬ SplitLogToffoli stabRankWitnessFamily ∧
    ¬ LogHadamard (fun n => normalizeConeH (stabRankWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeH (stabRankWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeHT (stabRankWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeHT (stabRankWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeBasisHT (stabRankWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeBasisHT (stabRankWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeCommute (stabRankWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeCommute (stabRankWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeCascade (stabRankWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeCascade (stabRankWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConePlus (stabRankWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConePlus (stabRankWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeZX (stabRankWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeZX (stabRankWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeTableau (stabRankWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeTableau (stabRankWitnessFamily n)) ∧
    (∀ n, (stabRankDecomp (stabRankWitnessFamily n)).length = 2) ∧
    LogStabSplit stabRankWitnessFamily ∧
    LogStabSplit (fun n => normalizeConeTableau (stabRankWitnessFamily n)) ∧
    UniformP stabRankWitnessLang := by
  have hNoLog : ∀ (g : Nat → Nat), (∀ n, 1 ≤ n → 2 * n ≤ g n) →
      ¬ ∃ c d, ∀ n, g n ≤ c * Nat.log2 n + d := by
    rintro g hg ⟨c, d, hbd⟩
    have hlin : ∀ t, 2 * t + 1 ≤ 2 ^ (t + 4) := by
      intro t; induction t with
      | zero => decide
      | succ k ih =>
        have h1 : 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
          rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        have h2 : 2 ≤ 2 ^ (k + 4) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    let k := c + d + 1
    let N := 2 ^ (k + 4)
    have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
    have hlog : Nat.log2 N = k + 4 := Nat.log2_two_pow
    have h1 := hg N hN1
    have h2 := hbd N
    rw [hlog] at h2
    have hmul : c * (k + 4) + d < 2 * N := by
      have hsq : ∀ m, m * (m + 5) < 2 * 2 ^ (m + 4) := by
        intro m; induction m with
        | zero => decide
        | succ t ih =>
          have hp : 2 ^ (t + 1 + 4) = 2 * 2 ^ (t + 4) := by
            rw [show t + 1 + 4 = (t + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          have hlin' := hlin t
          have hmul1 : (t + 1) * (t + 1 + 5) = t * (t + 5) + (2 * t + 6) := by
            rw [show t + 1 + 5 = (t + 5) + 1 by omega, Nat.mul_succ, Nat.succ_mul]; omega
          have h2 : 8 ≤ 2 ^ (t + 4) := by
            calc 8 = 2 ^ 3 := by decide
              _ ≤ 2 ^ (t + 4) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      have hc : c ≤ k := by omega
      have hle1 : c * (k + 4) ≤ k * (k + 4) := Nat.mul_le_mul_right _ hc
      have hle2 : k * (k + 4) + d ≤ k * (k + 5) := by
        have : k * (k + 5) = k * (k + 4) + k := by rw [Nat.mul_succ]
        omega
      have hlt := hsq k
      omega
    omega
  have hNotLogH : ¬ LogHadamard stabRankWitnessFamily :=
    hNoLog _ (fun n _ => by have := (stabRankWitnessFamily_counts n).1; omega)
  have hNotLogT : ¬ LogToffoli stabRankWitnessFamily :=
    hNoLog _ (fun n _ => by have := (stabRankWitnessFamily_counts n).2.1; omega)
  have hNotSplit : ¬ SplitLogToffoli stabRankWitnessFamily :=
    hNoLog _ (fun n _ => by have := (stabRankWitnessFamily_counts n).2.2; omega)
  have hNotConeH_LogH : ¬ LogHadamard (fun n => normalizeConeH (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConeH_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).1; omega)
  have hNotConeH_Split : ¬ SplitLogToffoli (fun n => normalizeConeH (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConeH_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).2.2; omega)
  have hNotConeHT_LogH : ¬ LogHadamard (fun n => normalizeConeHT (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConeHT_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).1; omega)
  have hNotConeHT_Split : ¬ SplitLogToffoli (fun n => normalizeConeHT (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConeHT_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).2.2; omega)
  have hNotConeBasis_LogH : ¬ LogHadamard (fun n => normalizeConeBasisHT (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConeBasisHT_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).1; omega)
  have hNotConeBasis_Split : ¬ SplitLogToffoli (fun n => normalizeConeBasisHT (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConeBasisHT_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).2.2; omega)
  have hNotConeComm_LogH : ¬ LogHadamard (fun n => normalizeConeCommute (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConeCommute_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).1; omega)
  have hNotConeComm_Split : ¬ SplitLogToffoli (fun n => normalizeConeCommute (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConeCommute_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).2.2; omega)
  have hNotConeCasc_LogH : ¬ LogHadamard (fun n => normalizeConeCascade (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConeCascade_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).1; omega)
  have hNotConeCasc_Split : ¬ SplitLogToffoli (fun n => normalizeConeCascade (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConeCascade_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).2.2; omega)
  have hNotConePlus_LogH : ¬ LogHadamard (fun n => normalizeConePlus (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConePlus_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).1; omega)
  have hNotConePlus_Split : ¬ SplitLogToffoli (fun n => normalizeConePlus (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConePlus_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).2.2; omega)
  have hNotConeZX_LogH : ¬ LogHadamard (fun n => normalizeConeZX (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConeZX_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).1; omega)
  have hNotConeZX_Split : ¬ SplitLogToffoli (fun n => normalizeConeZX (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConeZX_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).2.2; omega)
  have hNotConeTab_LogH : ¬ LogHadamard (fun n => normalizeConeTableau (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConeTableau_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).1; omega)
  have hNotConeTab_Split : ¬ SplitLogToffoli (fun n => normalizeConeTableau (stabRankWitnessFamily n)) :=
    hNoLog _ (fun n _ => by dsimp only; rw [normalizeConeTableau_stabRankWitnessFamily]; have := (stabRankWitnessFamily_counts n).2.2; omega)
  have hTabLogStab : LogStabSplit (fun n => normalizeConeTableau (stabRankWitnessFamily n)) := by
    have heq : (fun n => normalizeConeTableau (stabRankWitnessFamily n)) = stabRankWitnessFamily :=
      funext normalizeConeTableau_stabRankWitnessFamily
    rw [heq]; exact stabRankWitnessFamily_logStabSplit
  have hInP : UniformP stabRankWitnessLang :=
    normalizeConeTableau_logStabSplit_in_uniformP
      stabRankWitnessFamily_pUniform
      stabRankWitnessFamily_anc_poly
      stabRankWitnessFamily_gates_poly
      stabRankWitnessFamily_decides
      hTabLogStab
  exact ⟨stabRankWitnessFamily_pUniform, stabRankWitnessFamily_anc_poly,
    stabRankWitnessFamily_gates_poly, stabRankWitnessFamily_decides,
    hNotLogH, hNotLogT, hNotSplit,
    hNotConeH_LogH, hNotConeH_Split,
    hNotConeHT_LogH, hNotConeHT_Split,
    hNotConeBasis_LogH, hNotConeBasis_Split,
    hNotConeComm_LogH, hNotConeComm_Split,
    hNotConeCasc_LogH, hNotConeCasc_Split,
    hNotConePlus_LogH, hNotConePlus_Split,
    hNotConeZX_LogH, hNotConeZX_Split,
    hNotConeTab_LogH, hNotConeTab_Split,
    stabRankWitnessFamily_stabRank_eq_two,
    stabRankWitnessFamily_logStabSplit,
    hTabLogStab, hInP⟩

/-! ## 6. Tightened Irreducible Open Residual: `StabRankCoreCompressionOpen` -/

/-- **TIGHTEST IRREDUCIBLE OPEN RESIDUAL.**
    Every P-uniform poly-size quantum family whose `normalizeConeTableau` normal form
    still fails `SplitLogToffoli`, `LogHadamard`, AND `LogStabSplit` can be compressed
    to a P-uniform poly-size `SplitLogToffoli` family deciding the same language.
    (`P_eq_BQP_uniform` remains honestly open.) -/
def StabRankCoreCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ SplitLogToffoli (fun n => normalizeConeTableau (f n)) →
    ¬ LogHadamard (fun n => normalizeConeTableau (f n)) →
    ¬ LogStabSplit (fun n => normalizeConeTableau (f n)) →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

/-- **EXACT BICONDITIONAL (PROVED).**
    `StabRankCoreCompressionOpen ↔ NormalizedConeTableauCoreCompressionOpen`. -/
theorem stabRankCoreCompression_iff_normalizedConeTableauCoreCompression :
    StabRankCoreCompressionOpen ↔ NormalizedConeTableauCoreCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec hSplit hLogH
    by_cases hLogS : LogStabSplit (fun n => normalizeConeTableau (f n))
    · have hInP : UniformP L :=
        normalizeConeTableau_logStabSplit_in_uniformP hunif hanc hsz hdec hLogS
      obtain ⟨cf, hcfU, hcfAnc, hcfSz, hcfDec⟩ := hInP
      refine ⟨compileFamily cf,
        pUniform_compile cf hcfU,
        hcfAnc,
        PolyBounded.mono (fun n => by
          show (compileGates (cf n).gates).length ≤ 2 * (cf n).gates.length
          rw [compileGates_length]; exact Nat.le_refl _) (PolyBounded.scale 2 hcfSz),
        ?_,
        ⟨0, 0, fun n => by
          have h0 : hCount (compileGates (cf n).gates) = 0 := compileGates_hCount (cf n).gates
          have hnil : (splitAtFirstH (compileGates (cf n).gates)).2 = [] := by
            have haux : ∀ gs : List (QGate (n + (cf n).ancillas)), hCount gs = 0 → (splitAtFirstH gs).2 = [] := by
              intro gs; induction gs with
              | nil => intro _; rfl
              | cons g rest ih =>
                intro h0'
                cases g with
                | h _ => simp [hCount] at h0'
                | x _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0')
                | cnot _ _ _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0')
                | toffoli _ _ _ _ _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0')
            exact haux (compileGates (cf n).gates) h0
          show toffoliCount (splitAtFirstH (compileGates (cf n).gates)).2 ≤ 0 * Nat.log2 n + 0
          rw [hnil]; simp [toffoliCount]⟩⟩
      intro x
      have hd := hcfDec x
      have hw := acceptWeight_compile (cf x.length) (Bits.ofList x)
      have hh := hadamards_compile (cf x.length) (Bits.ofList x)
      constructor
      · intro hL
        have hev : evalClassical (cf x.length) (Bits.ofList x) = true := hd.mp hL
        show accepts (runQuantum (compileCircuit (cf x.length)) (Bits.ofList x)) (compileCircuit (cf x.length)).output
        unfold accepts; rw [hw, hh, hev]; decide
      · intro hNotL
        have hev : evalClassical (cf x.length) (Bits.ofList x) = false := by
          cases h : evalClassical (cf x.length) (Bits.ofList x)
          · rfl
          · exact False.elim (hNotL (hd.mpr h))
        show rejects (runQuantum (compileCircuit (cf x.length)) (Bits.ofList x)) (compileCircuit (cf x.length)).output
        unfold rejects; rw [hw, hh, hev]; decide
    · exact hCore L f hunif hanc hsz hdec hSplit hLogH hLogS
  · intro hTab L f hunif hanc hsz hdec hSplit hLogH _
    exact hTab L f hunif hanc hsz hdec hSplit hLogH

/-- **EXACT BICONDITIONAL (PROVED).**
    `StabRankCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen`. -/
theorem stabRankCoreCompression_iff_interleavedInterference :
    StabRankCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen :=
  stabRankCoreCompression_iff_normalizedConeTableauCoreCompression.trans
    normalizedConeTableauCoreCompression_iff_interleavedInterference

/-- **EXACT BICONDITIONAL (PROVED).**
    `StabRankCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem stabRankCoreCompression_iff_P_eq_BQP :
    StabRankCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  stabRankCoreCompression_iff_interleavedInterference.trans
    interleavedInterferenceCompression_iff_P_eq_BQP

end StabRankUniform
end PvsBQP
