import CutwidthCore
import CutwidthUniform
import FalsifierDSL

/-!
**Deprecated (wired to `main`):** Standalone duplicate pillar decider; bridged and
subsumed by `MainPillarCDPS.lean` (which wires `CDPS` directly onto `main`'s 8
`BenchmarkSuite.*CDP` checkers in `PvsBQP.PillarDSL`). Retained without deletion for
backward compatibility of the `GenFam` syntactic helpers and zero-promise compilers.

# Decidable Cutwidth Pillar Checker on `GenFam` (`CutwidthDecider`)

Compiled and wired to `PvsBQP.CutwidthCore.cutwidth`,
`PvsBQP.CutwidthCore.cutwidth_le_of_forall`, and `PvsBQP.CutwidthUniform.logCutwidth_in_uniformP`
(v2.3.0, commit `74e7b5f`).

Note: `TreewidthUniform.logTreewidth_of_logCutwidth` immediately lifts `decideCutwidth_sound`
to `LogTreewidth d.eval` (Pillar 7); we omit `import TreewidthUniform` here to keep the
transitive build footprint minimal.

**Strengthening note:** `decideCutwidth` requires `d.blocks.length ≤ 1` in addition to
`isWindowedBlock`, rejecting multi-sweep families (such as `Counterexamples.cwCounterexample`)
where all wires remain live between sweeps.
-/

namespace PvsBQP
namespace FalsifierDSL

open PvsBQP.CutwidthCore
open PvsBQP.CutwidthUniform

/-! ## 1. Finite Window-Localization Checkers -/

/-- Whether a `WireExpr` stays either inside the declared constant-size `globalWires` set
    or inside the current iteration's sliding window `[stride * i, stride * i + window.b)`. -/
def wireInWindow (globals : List Nat) (stride : Nat) (win : LogBound) : WireExpr → Bool
  | .const k => globals.contains k
  | .loopPlus off => decide (stride = 1 ∧ off < win.b)
  | .stridePlus s off => decide (s = stride ∧ off < win.b)
  | .lastAncilla => true  -- counted as +1 in the constant slack

/-- Check that a single raw gate template touches only wires in the sliding window or `globals`. -/
def RawGateGen.inWindow (globals : List Nat) (stride : Nat) (win : LogBound) : RawGateGen → Bool
  | .x t => wireInWindow globals stride win t
  | .h t => wireInWindow globals stride win t
  | .cnot c t => wireInWindow globals stride win c && wireInWindow globals stride win t
  | .toffoli c1 c2 t =>
      wireInWindow globals stride win c1 &&
      wireInWindow globals stride win c2 &&
      wireInWindow globals stride win t

/-- Check that a single `GenBlock` is a well-formed sliding-window block with `1 ≤ stride`. -/
def isWindowedBlock (globals : List Nat) : GenBlock → Bool
  | .windowedLoop _ stride win body =>
      decide (1 ≤ stride) && body.all (RawGateGen.inWindow globals stride win)
  | _ => false

/-- **Total, terminating, sound decision procedure for the Cutwidth pillar on `GenFam`.**
    Requires at most one sliding-window block (preventing cross-sweep wire liveness blowup)
    and checks all gate templates in a single linear pass: `O(|body|)`. -/
def decideCutwidth (d : GenFam) : Bool :=
  decide (d.blocks.length ≤ 1) && d.blocks.all (isWindowedBlock d.globalWires)

/-- Prop wrapper with an automatic `Decidable` instance. -/
def IsDSLCutwidth (d : GenFam) : Prop :=
  decideCutwidth d = true

instance (d : GenFam) : Decidable (IsDSLCutwidth d) :=
  inferInstanceAs (Decidable (decideCutwidth d = true))

/-! ## 2. Explicit Logarithmic Bound Extraction -/

/-- Extract the explicit `(a, b)` witness for `LogCutwidth` directly from the finite AST `d`. -/
def extractCutwidthBound (d : GenFam) : LogBound :=
  let (maxA, maxB) := d.blocks.foldl (fun (accA, accB) blk =>
    match blk with
    | .windowedLoop _ _ win _ => (max accA win.a, max accB win.b)
    | _ => (accA, accB)) (0, 0)
  { a := maxA, b := maxB + d.globalWires.length + 5 }

/-! ## 3. Soundness Against `CutwidthUniform.logCutwidth_in_uniformP` -/

private theorem wireInWindow_spec {m : Nat} (globals : List Nat) (stride : Nat) (win : LogBound)
    (i : Nat) (e : WireExpr) (h : wireInWindow globals stride win e = true) :
    e.eval m i ∈ globals ∨ e.eval m i = m - 1 ∨
      (stride * i ≤ e.eval m i ∧ e.eval m i < stride * i + win.b) := by
  cases e with
  | const k =>
    left
    simp only [wireInWindow, List.contains_eq_mem, decide_eq_true_eq] at h
    exact h
  | loopPlus off =>
    right; right
    simp only [wireInWindow, decide_eq_true_eq] at h
    simp only [WireExpr.eval]
    rcases h with ⟨rfl, hoff⟩
    omega
  | stridePlus s off =>
    right; right
    simp only [wireInWindow, decide_eq_true_eq] at h
    simp only [WireExpr.eval]
    rcases h with ⟨rfl, hoff⟩
    omega
  | lastAncilla =>
    right; left
    rfl

private theorem finWire_eq_some {m : Nat} {v : Nat} {w : Fin m}
    (h : finWire m v = some w) : w.val = v := by
  simp only [finWire] at h
  split at h
  · cases h; rfl
  · cases h

private theorem gateTouches_rawEmit_inWindow {m : Nat} (globals : List Nat) (stride : Nat)
    (win : LogBound) (i : Nat) (rg : RawGateGen) (g : QGate m) (w : Fin m)
    (hin : rg.inWindow globals stride win = true)
    (hmem : g ∈ rg.emit (m := m) i)
    (htouch : gateTouches w g = true) :
    w.val ∈ globals ∨ w.val = m - 1 ∨ (stride * i ≤ w.val ∧ w.val < stride * i + win.b) := by
  cases rg with
  | x t =>
    simp only [RawGateGen.inWindow] at hin
    simp only [RawGateGen.emit] at hmem
    cases ht : finWire m (t.eval m i) with
    | none => simp [ht] at hmem
    | some tw =>
      simp only [ht, List.mem_singleton] at hmem; subst hmem
      simp only [gateTouches, decide_eq_true_eq] at htouch; subst htouch
      rw [finWire_eq_some ht]
      exact wireInWindow_spec globals stride win i t hin
  | h t =>
    simp only [RawGateGen.inWindow] at hin
    simp only [RawGateGen.emit] at hmem
    cases ht : finWire m (t.eval m i) with
    | none => simp [ht] at hmem
    | some tw =>
      simp only [ht, List.mem_singleton] at hmem; subst hmem
      simp only [gateTouches, decide_eq_true_eq] at htouch; subst htouch
      rw [finWire_eq_some ht]
      exact wireInWindow_spec globals stride win i t hin
  | cnot c t =>
    simp only [RawGateGen.inWindow, Bool.and_eq_true] at hin
    simp only [RawGateGen.emit] at hmem
    cases hc : finWire m (c.eval m i) with
    | none => simp [hc] at hmem
    | some cw =>
      cases ht : finWire m (t.eval m i) with
      | none => simp [hc, ht] at hmem
      | some tw =>
        simp only [hc, ht] at hmem
        split at hmem
        · simp only [List.mem_singleton] at hmem; subst hmem
          simp only [gateTouches, Bool.or_eq_true, decide_eq_true_eq] at htouch
          rcases htouch with rfl | rfl
          · rw [finWire_eq_some hc]; exact wireInWindow_spec globals stride win i c hin.1
          · rw [finWire_eq_some ht]; exact wireInWindow_spec globals stride win i t hin.2
        · simp at hmem
  | toffoli c1 c2 t =>
    simp only [RawGateGen.inWindow, Bool.and_eq_true] at hin
    simp only [RawGateGen.emit] at hmem
    cases hc1 : finWire m (c1.eval m i) with
    | none => simp [hc1] at hmem
    | some c1w =>
      cases hc2 : finWire m (c2.eval m i) with
      | none => simp [hc1, hc2] at hmem
      | some c2w =>
        cases ht : finWire m (t.eval m i) with
        | none => simp [hc1, hc2, ht] at hmem
        | some tw =>
          simp only [hc1, hc2, ht] at hmem
          split at hmem
          · simp only [List.mem_singleton] at hmem; subst hmem
            simp only [gateTouches, Bool.or_eq_true, decide_eq_true_eq] at htouch
            rcases htouch with (rfl | rfl) | rfl
            · rw [finWire_eq_some hc1]; exact wireInWindow_spec globals stride win i c1 hin.1.1
            · rw [finWire_eq_some hc2]; exact wireInWindow_spec globals stride win i c2 hin.1.2
            · rw [finWire_eq_some ht]; exact wireInWindow_spec globals stride win i t hin.2
          · simp at hmem

private theorem flatMap_split_at {α β : Type} (xs : List α) (f : α → List β) (t : Nat)
    (ht : t < (xs.flatMap f).length) :
    ∃ (pre : List α) (a : α) (suf : List α),
      xs = pre ++ a :: suf ∧
      (∀ g ∈ (xs.flatMap f).take t, g ∈ (pre ++ [a]).flatMap f) ∧
      (∀ g ∈ (xs.flatMap f).drop t, g ∈ (a :: suf).flatMap f) ∧
      (∃ g ∈ f a, (xs.flatMap f)[t]? = some g) := by
  induction xs generalizing t with
  | nil => simp at ht
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append] at ht ⊢
    by_cases hlt : t < (f x).length
    · refine ⟨[], x, rest, rfl, ?_, ?_, ?_⟩
      · intro g hg
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hg
        simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact List.mem_of_mem_take hg
      · intro g hg
        exact List.mem_of_mem_drop hg
      · refine ⟨(f x)[t], List.getElem_mem hlt, ?_⟩
        rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    · have hge : (f x).length ≤ t := Nat.le_of_not_lt hlt
      have ht' : t - (f x).length < (rest.flatMap f).length := by omega
      rcases ih (t - (f x).length) ht' with ⟨pre, a, suf, hxs, htake, hdrop, g, hgfa, hget⟩
      refine ⟨x :: pre, a, suf, by simp [hxs], ?_, ?_, ?_⟩
      · intro y hy
        rw [List.take_append] at hy
        simp only [List.cons_append, List.flatMap_cons, List.mem_append] at hy ⊢
        rcases hy with hy1 | hy2
        · left; exact List.mem_of_mem_take hy1
        · right; exact htake y hy2
      · intro y hy
        rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append] at hy
        exact hdrop y hy
      · refine ⟨g, hgfa, ?_⟩
        rw [List.getElem?_append_right hge]
        exact hget

private theorem range_split_le {K : Nat} {pre suf : List Nat} {i0 : Nat}
    (heq : List.range K = pre ++ i0 :: suf) :
    (∀ i1 ∈ pre ++ [i0], i1 ≤ i0) ∧ (∀ i2 ∈ i0 :: suf, i0 ≤ i2) := by
  have hi0_idx : i0 = pre.length := by
    have hlen : pre.length < (List.range K).length := by
      rw [heq, List.length_append, List.length_cons]; omega
    have hget1 : (List.range K)[pre.length] = pre.length := by
      rw [List.getElem_range]
    have hget2 : (List.range K)[pre.length] = i0 := by
      simp [heq]
    omega
  constructor
  · intro i1 hi1
    simp only [List.mem_append, List.mem_singleton] at hi1
    rcases hi1 with hp | rfl
    · rcases List.getElem_of_mem hp with ⟨idx, hidx, rfl⟩
      have hidxK : idx < (List.range K).length := by
        rw [heq, List.length_append, List.length_cons]; omega
      have h1 : (List.range K)[idx] = idx := by simp
      have h2 : (List.range K)[idx] = pre[idx] := by
        simp [heq, List.getElem_append_left hidx]
      omega
    · exact Nat.le_refl _
  · intro i2 hi2
    simp only [List.mem_cons] at hi2
    rcases hi2 with rfl | hs
    · exact Nat.le_refl _
    · rcases List.getElem_of_mem hs with ⟨idx, hidx, rfl⟩
      have hidxK : pre.length + 1 + idx < (List.range K).length := by
        rw [heq, List.length_append, List.length_cons]; omega
      have h1 : (List.range K)[pre.length + 1 + idx] = pre.length + 1 + idx := by simp
      have h2 : (List.range K)[pre.length + 1 + idx] = suf[idx] := by
        simp only [heq]
        rw [List.getElem_append_right (by omega)]
        have : pre.length + 1 + idx - pre.length = idx + 1 := by omega
        simp [this]
      omega

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, l2, hnd, hsub => by
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hnd' : a ∉ xs ∧ xs.Nodup := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ xs, x ∈ l2.erase a := fun x hx => by
      have hne : x ≠ a := fun h => hnd'.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset xs (l2.erase a) hnd'.2 hsub'
    have herase : (l2.erase a).length + 1 = l2.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- **PROVED (sorry-free):** Under the strengthened `decideCutwidth` (single sliding-window
    block), every working frontier has length at most `(extractCutwidthBound d).eval n`. -/
theorem workFrontier_le_of_decideCutwidth (d : GenFam) (h : decideCutwidth d = true) (n : Nat) :
    ∀ t < (d.eval n).gates.length,
      (workFrontier (d.eval n) t).length ≤ (extractCutwidthBound d).eval n := by
  intro t ht
  simp only [decideCutwidth, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hlen, hall⟩
  cases hb : d.blocks with
  | nil =>
    simp only [GenFam.eval, hb, List.flatMap_nil, List.length_nil] at ht
    omega
  | cons blk rest =>
    rw [hb, List.length_cons] at hlen
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    simp only [hb, List.all_cons, List.all_nil, Bool.and_true] at hall
    cases blk with
    | matchgateLoop _ _ => simp [isWindowedBlock] at hall
    | rawLoop _ _ => simp [isWindowedBlock] at hall
    | stabSplitLoop _ _ _ => simp [isWindowedBlock] at hall
    | symSeq _ => simp [isWindowedBlock] at hall
    | excSeq _ => simp [isWindowedBlock] at hall
    | windowedLoop iters stride win body =>
      simp only [isWindowedBlock, Bool.and_eq_true, decide_eq_true_eq] at hall
      rcases hall with ⟨hstride, hbody⟩
      set m := n + d.actualAncillas n
      let chunk : Nat → List (QGate m) := fun i => body.flatMap (RawGateGen.emit (m := m) i)
      have hgates : (d.eval n).gates = (List.range (iters.eval n)).flatMap chunk := by
        simp [GenFam.eval, hb, GenBlock.emit, chunk]
      have ht' : t < ((List.range (iters.eval n)).flatMap chunk).length := by
        rw [← hgates]; exact ht
      rcases flatMap_split_at (List.range (iters.eval n)) chunk t ht' with
        ⟨pre, i0, suf, hrange, htake, hdrop, g0, hg0, hget0⟩
      rcases range_split_le hrange with ⟨hle, hge⟩
      have hchunk_touch : ∀ i g (w : Fin m), g ∈ chunk i → gateTouches w g = true →
          w.val ∈ d.globalWires ∨ w.val = m - 1 ∨
            (stride * i ≤ w.val ∧ w.val < stride * i + win.b) := by
        intro i g w hmem htouch
        rcases List.mem_flatMap.mp hmem with ⟨rg, hrg, hg⟩
        exact gateTouches_rawEmit_inWindow d.globalWires stride win i rg g w
          (List.all_eq_true.mp hbody rg hrg) hg htouch
      let U : List Nat :=
        (d.eval n).output.val :: (m - 1) ::
          (d.globalWires ++ (List.range win.b).map (fun k => stride * i0 + k))
      have hsub : ∀ v ∈ (workFrontier (d.eval n) t).map Fin.val, v ∈ U := by
        intro v hv
        rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
        simp only [workFrontier, List.mem_filter] at hw
        have hwp := hw.2
        simp only [workPred, Bool.or_eq_true] at hwp
        have hmemU : w.val = (d.eval n).output.val ∨ w.val = m - 1 ∨ w.val ∈ d.globalWires ∨
            (stride * i0 ≤ w.val ∧ w.val < stride * i0 + win.b) := by
          rcases hwp with hact | hcur
          · simp only [activePred, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hact
            rcases hact with ⟨htakeW, hdropW | hout⟩
            · simp only [gatesTouch, List.any_eq_true] at htakeW hdropW
              rcases htakeW with ⟨g1, hg1, htg1⟩
              rcases hdropW with ⟨g2, hg2, htg2⟩
              rw [hgates] at hg1 hg2
              have hg1' := htake g1 hg1
              have hg2' := hdrop g2 hg2
              rcases List.mem_flatMap.mp hg1' with ⟨i1, hi1, hg1c⟩
              rcases List.mem_flatMap.mp hg2' with ⟨i2, hi2, hg2c⟩
              have hi1_le : i1 ≤ i0 := hle i1 hi1
              have hi2_ge : i0 ≤ i2 := hge i2 hi2
              rcases hchunk_touch i1 g1 w hg1c htg1 with h1g | h1m | ⟨_, h1hi⟩
              · right; right; left; exact h1g
              · right; left; exact h1m
              · rcases hchunk_touch i2 g2 w hg2c htg2 with h2g | h2m | ⟨h2lo, _⟩
                · right; right; left; exact h2g
                · right; left; exact h2m
                · right; right; right
                  have hm1 : stride * i1 ≤ stride * i0 := Nat.mul_le_mul_left stride hi1_le
                  have hm2 : stride * i0 ≤ stride * i2 := Nat.mul_le_mul_left stride hi2_ge
                  omega
            · left; exact congrArg Fin.val hout
          · have hget' : (d.eval n).gates[t]? = some g0 := by rw [hgates]; exact hget0
            rw [hget'] at hcur; dsimp only at hcur
            rcases hchunk_touch i0 g0 w hg0 hcur with h0g | h0m | h0win
            · right; right; left; exact h0g
            · right; left; exact h0m
            · right; right; right; exact h0win
        simp only [U, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
        rcases hmemU with h1 | h2 | h3 | ⟨hlo, hhi⟩
        · left; exact h1
        · right; left; exact h2
        · right; right; left; exact h3
        · right; right; right
          exact ⟨w.val - stride * i0, by omega, by omega⟩
      have hnd : ((workFrontier (d.eval n) t).map Fin.val).Nodup := by
        have hndW : (workFrontier (d.eval n) t).Nodup :=
          (List.nodup_finRange m).filter _
        exact hndW.map Fin.val (fun _ _ hne heq => hne (Fin.ext heq))
      have hlen_le := nodup_length_le_of_subset _ U hnd hsub
      rw [List.length_map] at hlen_le
      have hUlen : U.length = 2 + d.globalWires.length + win.b := by
        simp [U, List.length_append, List.length_map, List.length_range]
        omega
      have hbound : (extractCutwidthBound d).eval n =
          win.a * Nat.log2 n + (win.b + d.globalWires.length + 5) := by
        simp [extractCutwidthBound, LogBound.eval, hb]
      omega

/-- **PROVED (sorry-free):** Soundness of `decideCutwidth` with respect to
    `CutwidthUniform.LogCutwidth`, using the real `CutwidthCore.cutwidth_le_of_forall` lemma. -/
theorem decideCutwidth_sound (d : GenFam) (h : decideCutwidth d = true) :
    LogCutwidth d.eval := by
  let lb := extractCutwidthBound d
  refine ⟨lb.a, lb.b, fun n => ?_⟩
  exact cutwidth_le_of_forall (d.eval n) (lb.a * Nat.log2 n + lb.b)
    (workFrontier_le_of_decideCutwidth d h n)

/-- **End-to-end soundness (general external language):** A `true` verdict from
    `decideCutwidth d` plus `DecidesQuantum` fires the repo's real `logCutwidth_in_uniformP`. -/
theorem dsl_cutwidth_in_uniformP {L : Language} (d : GenFam)
    (hDec : DecidesQuantum d.eval L)
    (hYes : decideCutwidth d = true) :
    UniformP L :=
  logCutwidth_in_uniformP
    (GenFam.eval_pUniform d)
    (GenFam.eval_ancillas_poly d)
    (GenFam.eval_gates_poly d)
    hDec
    (decideCutwidth_sound d hYes)

/-- **Tightened-seam soundness (canonical induced language):** Requires only `IsBoundedError`. -/
theorem dsl_cutwidth_inducedLang_in_uniformP (d : GenFam)
    (hGap : IsBoundedError d.eval)
    (hYes : decideCutwidth d = true) :
    UniformP d.inducedLang :=
  dsl_cutwidth_in_uniformP d (d.decides_inducedLang hGap) hYes

/-- **Zero-promise soundness (H-free fragment):** Discharges `DecidesQuantum` inside the DSL. -/
theorem dsl_cutwidth_hFree_in_uniformP (d : GenFam)
    (hHFree : isHFree d = true)
    (hYes : decideCutwidth d = true) :
    UniformP d.inducedLang :=
  dsl_cutwidth_in_uniformP d (d.decides_inducedLang_of_isHFree hHFree) hYes

/-! ## 4. Worked Examples -/

/-- Toy DSL family: linear sweep of Toffoli + H gates inside a constant width-4 sliding window,
    writing into global output wire `0`. -/
def cwWindowDemo : GenFam where
  ancSpec := { coeff := 1, degree := 1, minConst := 4 }
  outputExpr := .const 0
  globalWires := [0]
  blocks :=
    [ .windowedLoop
        { coeff := 1, degree := 1, minConst := 0 }
        1
        { a := 0, b := 4 }
        [ .toffoli (.loopPlus 0) (.loopPlus 1) (.loopPlus 2)
        , .h (.loopPlus 2)
        , .cnot (.loopPlus 2) (.const 0)
        ]
    ]

/-- Kernel-checked finite decision on `cwWindowDemo`. -/
theorem decideCutwidth_cwWindowDemo : decideCutwidth cwWindowDemo = true := rfl

/-- H-free windowed Toffoli ladder: both `decideCutwidth` and `isHFree` pass, firing
    `dsl_cutwidth_hFree_in_uniformP` with ZERO external semantic promise. -/
def cwHFreeDemo : GenFam where
  ancSpec := { coeff := 1, degree := 1, minConst := 4 }
  outputExpr := .const 0
  globalWires := [0]
  blocks :=
    [ .windowedLoop
        { coeff := 1, degree := 1, minConst := 0 }
        1
        { a := 0, b := 4 }
        [ .toffoli (.loopPlus 0) (.loopPlus 1) (.loopPlus 2)
        , .cnot (.loopPlus 2) (.const 0)
        ]
    ]

theorem decideCutwidth_cwHFreeDemo : decideCutwidth cwHFreeDemo = true := rfl
theorem isHFree_cwHFreeDemo : isHFree cwHFreeDemo = true := rfl

/-- Zero-promise `UniformP` certificate for `cwHFreeDemo.inducedLang`. -/
theorem cwHFreeDemo_in_uniformP : UniformP cwHFreeDemo.inducedLang :=
  dsl_cutwidth_hFree_in_uniformP cwHFreeDemo isHFree_cwHFreeDemo decideCutwidth_cwHFreeDemo

end FalsifierDSL
end PvsBQP
