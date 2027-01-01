import StabRankCore
import StabRankUniform
import FalsifierDSL

/-!
**Deprecated (wired to `main`):** Standalone duplicate pillar decider; bridged and
subsumed by `MainPillarCDPS.lean` (which wires `CDPS` directly onto `main`'s 8
`BenchmarkSuite.*CDP` checkers in `PvsBQP.PillarDSL`). Retained without deletion for
backward compatibility of the `GenFam` syntactic helpers and zero-promise compilers.

# Decidable StabRank Pillar Checker on `GenFam` (`StabRankDecider`)

Compiled and wired to `PvsBQP.StabRankCore.isSafeSplitWire`,
`PvsBQP.StabRankCore.condBranches`, `PvsBQP.StabRankUniform.LogStabSplit`, and
`PvsBQP.StabRankUniform.logStabSplit_in_uniformP` (v2.3.0, commit `74e7b5f`).

**Strengthening note:** To close the unsoundness exhibited by `Counterexamples.stCounterexample`
(where a loop-indexed `.h (.loopPlus 2)` created `O(n)` undeclared safe split wires),
`decideStabRank` additionally requires:
1. `2 ≤ iters.coeff + iters.minConst` (so the loop runs at least twice for every `n`),
2. every `.h` inside `body` targets a constant wire `.const k` (so any non-declared wire hit
   by `H` in `body` receives `≥ 2` Hadamards and is never a `safeSplitWire`),
3. epilogue `.rawLoop` blocks are H-free (preventing undeclared single-H split wires there),
4. `d.outputExpr` is statically in-bounds and disjoint from `ws` (so the out-of-bounds
   fallback to wire `0` cannot collide with `0 ∈ ws`).
-/

namespace PvsBQP
namespace FalsifierDSL

open PvsBQP.StabRankCore
open PvsBQP.StabRankUniform

/-! ## 1. Finite Syntactic Checkers for Z-Orthogonal Safe-Split Blocks -/

/-- Whether a list of `Nat` has no duplicate entries (total, `O(k²)`). -/
def listNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNodupNat xs

/-- Conservative static check that `WireExpr` can NEVER evaluate to `w` for any `n, i`. -/
def wireExprDisjointFrom (ws : List Nat) (minM : Nat) : WireExpr → Bool
  | .const k => !ws.contains k
  | .loopPlus off => ws.all (fun w => decide (w < off))
  | .stridePlus _ off => ws.all (fun w => decide (w < off))
  | .lastAncilla => ws.all (fun w => decide (w + 1 < minM))

/-- Static check that `outputExpr` is in-bounds for all `n` and disjoint from `ws`. -/
def outputInBoundsAndDisjoint (ws : List Nat) (minM : Nat) : WireExpr → Bool
  | .const k => decide (k < minM) && !ws.contains k
  | .lastAncilla => decide (0 < minM) && ws.all (fun w => decide (w + 1 < minM))
  | _ => false

/-- Whether a `WireExpr` is literally `.const w` for some `w ∈ ws`. -/
def wireExprInConstList (ws : List Nat) : WireExpr → Bool
  | .const k => ws.contains k
  | _ => false

/-- Check that a raw gate template neither Hadamards nor Z-targets any wire in `ws`. -/
def RawGateGen.preservesSplitWires (ws : List Nat) (minM : Nat) : RawGateGen → Bool
  | .x t => wireExprDisjointFrom ws minM t
  | .h t => wireExprDisjointFrom ws minM t
  | .cnot _ t => wireExprDisjointFrom ws minM t
  | .toffoli _ _ t => wireExprDisjointFrom ws minM t

/-- Check that any `.h` gate in a loop body targets a loop-invariant `.const k` wire. -/
def RawGateGen.isConstH : RawGateGen → Bool
  | .h (.const _) => true
  | .h _ => false
  | _ => true

/-- Check that every Toffoli in `body` has at least one control in `ws`. -/
def RawGateGen.toffoliCoveredBy (ws : List Nat) : RawGateGen → Bool
  | .toffoli c1 c2 _ => wireExprInConstList ws c1 || wireExprInConstList ws c2
  | _ => true

/-- Check that a gate template is Toffoli-free (for optional post-loop Clifford epilogues). -/
def RawGateGen.isToffoliFree : RawGateGen → Bool
  | .toffoli _ _ _ => false
  | _ => true

/-- Collect the declared split wires from a `GenFam` (from its leading `.stabSplitLoop`). -/
def declaredSplitWires (d : GenFam) : List Nat :=
  match d.blocks with
  | .stabSplitLoop _ ws _ :: _ => ws
  | _ => []

/-- Extract the explicit constant upper bound `{ a := 0, b := |splitWires| }` for `LogStabSplit`. -/
def extractStabSplitBound (d : GenFam) : LogBound :=
  { a := 0, b := (declaredSplitWires d).length }

/-- **Total, terminating, sound decision procedure for the StabRank (`LogStabSplit`) pillar on `GenFam`.**
    Accepts a `.stabSplitLoop iters ws body` with `iters ≥ 2` and loop-invariant `.h (.const _)`,
    optionally followed by Toffoli-free, H-free `.rawLoop` epilogue blocks. -/
def decideStabRank (d : GenFam) : Bool :=
  let minM := d.ancSpec.minConst
  match d.blocks with
  | .stabSplitLoop iters ws body :: rest =>
      decide (2 ≤ iters.coeff + iters.minConst) &&
      listNodupNat ws &&
      ws.all (fun w => decide (w < minM)) &&
      outputInBoundsAndDisjoint ws minM d.outputExpr &&
      body.all (RawGateGen.preservesSplitWires ws minM) &&
      body.all RawGateGen.isConstH &&
      body.all (RawGateGen.toffoliCoveredBy ws) &&
      rest.all fun
        | .rawLoop _ epBody =>
            epBody.all (RawGateGen.preservesSplitWires ws minM) &&
            epBody.all RawGateGen.isToffoliFree &&
            epBody.all RawGateGen.isHFree
        | _ => false
  | _ => false

/-- Prop wrapper with an automatic `Decidable` instance. -/
def IsDSLStabRank (d : GenFam) : Prop :=
  decideStabRank d = true

instance (d : GenFam) : Decidable (IsDSLStabRank d) :=
  inferInstanceAs (Decidable (decideStabRank d = true))

/-! ## 2. Soundness Proofs Against `StabRankUniform.logStabSplit_in_uniformP` -/

private theorem finWire_eq_some' {m : Nat} {v : Nat} {w : Fin m}
    (h : finWire m v = some w) : w.val = v := by
  simp only [finWire] at h
  split at h
  · cases h; rfl
  · cases h

private theorem hCountOn_append {m : Nat} (w : Fin m) (l1 l2 : List (QGate m)) :
    hCountOn w (l1 ++ l2) = hCountOn w l1 + hCountOn w l2 := by
  induction l1 with
  | nil => simp [hCountOn]
  | cons g rest ih =>
    cases g <;> simp only [List.cons_append, hCountOn, ih] <;> omega

private theorem hCountOn_zero_of_noH {m : Nat} (w : Fin m) (gs : List (QGate m))
    (h : ∀ g ∈ gs, ∀ t, g ≠ QGate.h t) : hCountOn w gs = 0 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have hg := h g (List.mem_cons_self ..)
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem g hx))
    cases g with
    | h t => exact absurd rfl (hg t)
    | x _ => simpa [hCountOn] using hrest
    | cnot _ _ _ => simpa [hCountOn] using hrest
    | toffoli _ _ _ _ _ => simpa [hCountOn] using hrest

private theorem hCountOn_zero_of_ne {m : Nat} (w : Fin m) (gs : List (QGate m))
    (h : ∀ t, QGate.h t ∈ gs → t ≠ w) : hCountOn w gs = 0 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have hrest := ih (fun t ht => h t (List.mem_cons_of_mem g ht))
    cases g with
    | h t =>
      have hne : t ≠ w := h t (List.mem_cons_self ..)
      simp [hCountOn, hne, hrest]
    | x _ => simpa [hCountOn] using hrest
    | cnot _ _ _ => simpa [hCountOn] using hrest
    | toffoli _ _ _ _ _ => simpa [hCountOn] using hrest

private theorem hCountOn_flatMap_const {α : Type} {m : Nat} (w : Fin m)
    (xs : List α) (f : α → List (QGate m)) (k : Nat)
    (hk : ∀ x ∈ xs, hCountOn w (f x) = k) :
    hCountOn w (xs.flatMap f) = xs.length * k := by
  induction xs with
  | nil => simp [hCountOn]
  | cons x rest ih =>
    simp only [List.flatMap_cons, hCountOn_append, List.length_cons,
      hk x (List.mem_cons_self ..), ih (fun y hy => hk y (List.mem_cons_of_mem x hy))]
    rw [Nat.succ_mul]
    omega

private theorem rawEmit_hCountOn_constH {m : Nat} (w : Fin m) (rg : RawGateGen)
    (hch : rg.isConstH = true) (i : Nat) :
    hCountOn w (rg.emit (m := m) i) = hCountOn w (rg.emit (m := m) 0) := by
  cases rg with
  | h e =>
    cases e with
    | const k => rfl
    | loopPlus _ => simp [RawGateGen.isConstH] at hch
    | stridePlus _ _ => simp [RawGateGen.isConstH] at hch
    | lastAncilla => simp [RawGateGen.isConstH] at hch
  | x t =>
    have h1 : hCountOn w ((RawGateGen.x t).emit (m := m) i) = 0 :=
      hCountOn_zero_of_noH w _ (fun g hg u => by
        simp only [RawGateGen.emit] at hg
        cases hfw : finWire m (t.eval m i) <;> simp [hfw] at hg
        subst hg; intro hc; cases hc)
    have h2 : hCountOn w ((RawGateGen.x t).emit (m := m) 0) = 0 :=
      hCountOn_zero_of_noH w _ (fun g hg u => by
        simp only [RawGateGen.emit] at hg
        cases hfw : finWire m (t.eval m 0) <;> simp [hfw] at hg
        subst hg; intro hc; cases hc)
    omega
  | cnot c t =>
    have hz : ∀ j, hCountOn w ((RawGateGen.cnot c t).emit (m := m) j) = 0 := fun j =>
      hCountOn_zero_of_noH w _ (fun g hg u => by
        simp only [RawGateGen.emit] at hg
        cases hc : finWire m (c.eval m j) <;> simp [hc] at hg
        cases ht : finWire m (t.eval m j) <;> simp [ht] at hg
        rcases hg with ⟨_, rfl⟩; intro h; cases h)
    rw [hz i, hz 0]
  | toffoli c1 c2 t =>
    have hz : ∀ j, hCountOn w ((RawGateGen.toffoli c1 c2 t).emit (m := m) j) = 0 := fun j =>
      hCountOn_zero_of_noH w _ (fun g hg u => by
        simp only [RawGateGen.emit] at hg
        cases h1 : finWire m (c1.eval m j) <;> simp [h1] at hg
        cases h2 : finWire m (c2.eval m j) <;> simp [h2] at hg
        cases ht : finWire m (t.eval m j) <;> simp [ht] at hg
        rcases hg with ⟨_, rfl⟩; intro h; cases h)
    rw [hz i, hz 0]

private theorem body_hCountOn_constH {m : Nat} (w : Fin m) (body : List RawGateGen)
    (hch : body.all RawGateGen.isConstH = true) (i : Nat) :
    hCountOn w (body.flatMap (RawGateGen.emit (m := m) i)) =
      hCountOn w (body.flatMap (RawGateGen.emit (m := m) 0)) := by
  induction body with
  | nil => rfl
  | cons rg rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hch
    simp only [List.flatMap_cons, hCountOn_append,
      rawEmit_hCountOn_constH w rg hch.1 i, ih hch.2]

private theorem hCountOn_preamble_not_mem {m : Nat} (w : Fin m) (ws : List Nat)
    (hnot : w.val ∉ ws) :
    hCountOn w (ws.flatMap (fun u => (RawGateGen.h (.const u)).emit (m := m) 0)) = 0 := by
  apply hCountOn_zero_of_ne
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨u, hu, hmem⟩
  simp only [RawGateGen.emit, WireExpr.eval] at hmem
  cases hfw : finWire m u with
  | none => simp [hfw] at hmem
  | some uw =>
    simp only [hfw, List.mem_singleton] at hmem
    cases hmem
    intro heq
    subst heq
    exact hnot (finWire_eq_some' hfw ▸ hu)

private theorem hCountOn_preamble_mem {m : Nat} (w : Fin m) (ws : List Nat)
    (hnd : listNodupNat ws = true) (hmem : w.val ∈ ws) :
    hCountOn w (ws.flatMap (fun u => (RawGateGen.h (.const u)).emit (m := m) 0)) = 1 := by
  induction ws with
  | nil => cases hmem
  | cons u rest ih =>
    simp only [listNodupNat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hnd
    simp only [List.flatMap_cons, hCountOn_append]
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · have h1 : hCountOn w ((RawGateGen.h (.const w.val)).emit (m := m) 0) = 1 := by
        simp [RawGateGen.emit, finWire, WireExpr.eval, w.isLt, hCountOn]
      have h2 := hCountOn_preamble_not_mem w rest hnd.1
      omega
    · have hne : u ≠ w.val := fun heq => hnd.1 (heq ▸ hrest)
      have h1 : hCountOn w ((RawGateGen.h (.const u)).emit (m := m) 0) = 0 := by
        apply hCountOn_zero_of_ne
        intro t ht
        simp only [RawGateGen.emit, WireExpr.eval] at ht
        cases hfw : finWire m u with
        | none => simp [hfw] at ht
        | some uw =>
          simp only [hfw, List.mem_singleton] at ht; cases ht
          intro heq; subst heq; exact hne (finWire_eq_some' hfw).symm
      have h2 := ih hnd.2 hrest
      omega

private theorem rawEmit_noH_of_isHFree {m : Nat} (rg : RawGateGen) (hf : rg.isHFree = true)
    (i : Nat) (g : QGate m) (hg : g ∈ rg.emit (m := m) i) (t : Fin m) : g ≠ QGate.h t := by
  cases rg with
  | h _ => simp [RawGateGen.isHFree] at hf
  | x e =>
    simp only [RawGateGen.emit] at hg
    cases hfw : finWire m (e.eval m i) <;> simp [hfw] at hg
    subst hg; intro h; cases h
  | cnot c e =>
    simp only [RawGateGen.emit] at hg
    cases hc : finWire m (c.eval m i) <;> simp [hc] at hg
    cases ht : finWire m (e.eval m i) <;> simp [ht] at hg
    rcases hg with ⟨_, rfl⟩; intro h; cases h
  | toffoli c1 c2 e =>
    simp only [RawGateGen.emit] at hg
    cases h1 : finWire m (c1.eval m i) <;> simp [h1] at hg
    cases h2 : finWire m (c2.eval m i) <;> simp [h2] at hg
    cases ht : finWire m (e.eval m i) <;> simp [ht] at hg
    rcases hg with ⟨_, rfl⟩; intro h; cases h

private theorem polySpec_eval_ge_coeff_add_min (p : PolySpec) (n : Nat) :
    p.coeff + p.minConst ≤ p.eval n := by
  simp only [PolySpec.eval]
  have hpow : 1 ≤ (n + 1) ^ p.degree := Nat.one_le_pow p.degree (n + 1) (Nat.succ_pos n)
  have hmul : p.coeff * 1 ≤ p.coeff * (n + 1) ^ p.degree := Nat.mul_le_mul_left p.coeff hpow
  omega

private theorem nodup_length_le_of_subset' {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, l2, hnd, hsub => by
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hnd' : a ∉ xs ∧ xs.Nodup := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ xs, x ∈ l2.erase a := fun x hx => by
      have hne : x ≠ a := fun h => hnd'.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset' xs (l2.erase a) hnd'.2 hsub'
    have herase : (l2.erase a).length + 1 = l2.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- **PROVED (sorry-free):** Under the strengthened `decideStabRank`, every wire in
    `safeSplitWires (d.eval n)` must belong to the declared `ws`, so its length is at most
    `ws.length = (extractStabSplitBound d).eval n`. -/
theorem safeSplitWires_len_of_decideStabRank (d : GenFam) (h : decideStabRank d = true) (n : Nat) :
    (safeSplitWires (d.eval n)).length ≤ (extractStabSplitBound d).eval n := by
  simp only [decideStabRank] at h
  cases hb : d.blocks with
  | nil => simp [hb] at h
  | cons blk rest =>
    rw [hb] at h
    cases blk with
    | matchgateLoop _ _ => simp at h
    | windowedLoop _ _ _ _ => simp at h
    | rawLoop _ _ => simp at h
    | symSeq _ => simp at h
    | excSeq _ => simp at h
    | stabSplitLoop iters ws body =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨hiters, _⟩, _⟩, _⟩, _⟩, hconstH⟩, _⟩, hrest⟩
      let m := n + (d.eval n).ancillas
      have hgates : (d.eval n).gates =
          ws.flatMap (fun u => (RawGateGen.h (.const u)).emit (m := m) 0) ++
          (List.range (iters.eval n)).flatMap (fun i => body.flatMap (RawGateGen.emit (m := m) i)) ++
          rest.flatMap (GenBlock.emit (m := m) n) := by
        dsimp only [m]; simp only [GenFam.eval, hb, List.flatMap_cons, GenBlock.emit, List.flatMap_map]; rfl
      have hsub : ∀ v ∈ (safeSplitWires (d.eval n)).map Fin.val, v ∈ ws := by
        intro v hv
        rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
        by_contra hnot
        simp only [safeSplitWires, List.mem_filter, Bool.and_eq_true] at hw
        have hsafe := hw.2.1
        simp only [isSafeSplitWire, Bool.and_eq_true, decide_eq_true_eq] at hsafe
        have hh1 : hCountOn w (d.eval n).gates = 1 := hsafe.1.2
        rw [hgates, hCountOn_append, hCountOn_append] at hh1
        have hpre : hCountOn w (ws.flatMap (fun u => (RawGateGen.h (.const u)).emit (m := m) 0)) = 0 :=
          hCountOn_preamble_not_mem w ws hnot
        have hep : hCountOn w (rest.flatMap (GenBlock.emit (m := m) n)) = 0 := by
          apply hCountOn_zero_of_noH
          intro g hg t
          rcases List.mem_flatMap.mp hg with ⟨eb, heb, hge⟩
          have hebSpec := List.all_eq_true.mp hrest eb heb
          cases eb with
          | rawLoop eIters epBody =>
            simp only [Bool.and_eq_true] at hebSpec
            simp only [GenBlock.emit] at hge
            rcases List.mem_flatMap.mp hge with ⟨i, _, hgi⟩
            rcases List.mem_flatMap.mp hgi with ⟨rg, hrg, hgr⟩
            exact rawEmit_noH_of_isHFree rg (List.all_eq_true.mp hebSpec.2 rg hrg) i g hgr t
          | matchgateLoop _ _ => simp at hebSpec
          | windowedLoop _ _ _ _ => simp at hebSpec
          | stabSplitLoop _ _ _ => simp at hebSpec
          | symSeq _ => simp at hebSpec
          | excSeq _ => simp at hebSpec
        set k := hCountOn w (body.flatMap (RawGateGen.emit (m := m) 0))
        have hloop : hCountOn w
            ((List.range (iters.eval n)).flatMap (fun i => body.flatMap (RawGateGen.emit (m := m) i))) =
            iters.eval n * k := by
          have := hCountOn_flatMap_const w (List.range (iters.eval n))
            (fun i => body.flatMap (RawGateGen.emit (m := m) i)) k
            (fun i _ => body_hCountOn_constH w body hconstH i)
          simpa [List.length_range] using this
        rw [hpre, hloop, hep] at hh1
        have hge2 : 2 ≤ iters.eval n :=
          Nat.le_trans hiters (polySpec_eval_ge_coeff_add_min iters n)
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · rw [hk0] at hh1; omega
        · have hmul : iters.eval n ≤ iters.eval n * k := by
            have := Nat.mul_le_mul_left (iters.eval n) hkpos
            simpa using this
          omega
      have hnd : ((safeSplitWires (d.eval n)).map Fin.val).Nodup :=
        (safeSplitWires_nodup (d.eval n)).map Fin.val (fun _ _ hne heq => hne (Fin.ext heq))
      have hle := nodup_length_le_of_subset' _ ws hnd hsub
      rw [List.length_map] at hle
      simpa [extractStabSplitBound, declaredSplitWires, LogBound.eval, hb] using hle

/-! ### Helper lemmas for `condBranches_toffoliFree_of_decideStabRank` -/

private theorem condGatesOn_toffoli_mem {m : Nat} (w : Fin m) (val seenH : Bool)
    (gs : List (QGate m)) {a b t : Fin m} {ha : a ≠ t} {hb : b ≠ t}
    (hmem : QGate.toffoli a b t ha hb ∈ condGatesOn w val seenH gs) :
    QGate.toffoli a b t ha hb ∈ gs ∧ a ≠ w ∧ b ≠ w := by
  induction gs generalizing seenH with
  | nil => simp [condGatesOn] at hmem
  | cons g rest ih =>
    cases g with
    | h u =>
      simp only [condGatesOn] at hmem
      split at hmem
      · rw [List.mem_append] at hmem
        rcases hmem with h1 | h2
        · split at h1 <;> simp at h1
        · rcases ih _ h2 with ⟨hm, hne1, hne2⟩
          exact ⟨List.mem_cons_of_mem _ hm, hne1, hne2⟩
      · simp only [List.mem_cons] at hmem
        rcases hmem with h1 | h2
        · cases h1
        · rcases ih _ h2 with ⟨hm, hne1, hne2⟩
          exact ⟨List.mem_cons_of_mem _ hm, hne1, hne2⟩
    | x u =>
      simp only [condGatesOn, List.mem_cons] at hmem
      rcases hmem with h1 | h2
      · cases h1
      · rcases ih _ h2 with ⟨hm, hne1, hne2⟩
        exact ⟨List.mem_cons_of_mem _ hm, hne1, hne2⟩
    | cnot c u hcu =>
      simp only [condGatesOn] at hmem
      split at hmem
      · rw [List.mem_append] at hmem
        rcases hmem with h1 | h2
        · split at h1 <;> simp at h1
        · rcases ih _ h2 with ⟨hm, hne1, hne2⟩
          exact ⟨List.mem_cons_of_mem _ hm, hne1, hne2⟩
      · simp only [List.mem_cons] at hmem
        rcases hmem with h1 | h2
        · cases h1
        · rcases ih _ h2 with ⟨hm, hne1, hne2⟩
          exact ⟨List.mem_cons_of_mem _ hm, hne1, hne2⟩
    | toffoli a' b' t' ha' hb' =>
      simp only [condGatesOn] at hmem
      split at hmem
      · rw [List.mem_append] at hmem
        rcases hmem with h1 | h2
        · split at h1
          · split at h1 <;> simp at h1
          · simp at h1
        · rcases ih _ h2 with ⟨hm, hne1, hne2⟩
          exact ⟨List.mem_cons_of_mem _ hm, hne1, hne2⟩
      · split at hmem
        · rw [List.mem_append] at hmem
          rcases hmem with h1 | h2
          · split at h1 <;> simp at h1
          · rcases ih _ h2 with ⟨hm, hne1, hne2⟩
            exact ⟨List.mem_cons_of_mem _ hm, hne1, hne2⟩
        · simp only [List.mem_cons] at hmem
          rcases hmem with h1 | h2
          · cases h1
            exact ⟨List.mem_cons_self .., ‹_›, ‹_›⟩
          · rcases ih _ h2 with ⟨hm, hne1, hne2⟩
            exact ⟨List.mem_cons_of_mem _ hm, hne1, hne2⟩

private theorem condGatesBranches_toffoli_mem {m : Nat} (sws : List (Fin m)) (gs : List (QGate m))
    (brGs : List (QGate m)) (hbr : brGs ∈ condGatesBranches gs sws)
    {a b t : Fin m} {ha : a ≠ t} {hb : b ≠ t}
    (hmem : QGate.toffoli a b t ha hb ∈ brGs) :
    QGate.toffoli a b t ha hb ∈ gs ∧ a ∉ sws ∧ b ∉ sws := by
  induction sws generalizing gs with
  | nil =>
    simp only [condGatesBranches, List.mem_singleton] at hbr
    subst hbr
    exact ⟨hmem, List.not_mem_nil, List.not_mem_nil⟩
  | cons w rest ih =>
    simp only [condGatesBranches, List.mem_append] at hbr
    rcases hbr with h0 | h1
    · rcases ih (condGatesOn w false false gs) h0 with ⟨hm, hna, hnb⟩
      rcases condGatesOn_toffoli_mem w false false gs hm with ⟨hg, haw, hbw⟩
      exact ⟨hg, by simp [haw, hna], by simp [hbw, hnb]⟩
    · rcases ih (condGatesOn w true false gs) h1 with ⟨hm, hna, hnb⟩
      rcases condGatesOn_toffoli_mem w true false gs hm with ⟨hg, haw, hbw⟩
      exact ⟨hg, by simp [haw, hna], by simp [hbw, hnb]⟩

private theorem toffoliCount_eq_zero_of_no_toffoli {m : Nat} (gs : List (QGate m))
    (h : ∀ a b t ha hb, QGate.toffoli a b t ha hb ∉ gs) : toffoliCount gs = 0 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have hrest := ih (fun a b t ha hb hm => h a b t ha hb (List.mem_cons_of_mem g hm))
    cases g with
    | x _ => simpa [toffoliCount] using hrest
    | h _ => simpa [toffoliCount] using hrest
    | cnot _ _ _ => simpa [toffoliCount] using hrest
    | toffoli a b t ha hb => exact absurd (List.mem_cons_self ..) (h a b t ha hb)

private theorem wireExprDisjointFrom_spec {m : Nat} (ws : List Nat) (minM : Nat) (e : WireExpr)
    (h : wireExprDisjointFrom ws minM e = true) (hmin : minM ≤ m) (i : Nat)
    (u : Nat) (hu : u ∈ ws) : e.eval m i ≠ u := by
  cases e with
  | const k =>
    simp only [wireExprDisjointFrom, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    simp only [WireExpr.eval]
    intro heq; exact h (heq ▸ hu)
  | loopPlus off =>
    have hlt : u < off := by
      have := List.all_eq_true.mp h u hu
      simpa [decide_eq_true_eq] using this
    simp only [WireExpr.eval]; omega
  | stridePlus s off =>
    have hlt : u < off := by
      have := List.all_eq_true.mp h u hu
      simpa [decide_eq_true_eq] using this
    simp only [WireExpr.eval]; omega
  | lastAncilla =>
    have hlt : u + 1 < minM := by
      have := List.all_eq_true.mp h u hu
      simpa [decide_eq_true_eq] using this
    simp only [WireExpr.eval]; omega

private theorem rawEmit_preserves_not_h_and_not_targetZ {m : Nat} (ws : List Nat) (minM : Nat)
    (hmin : minM ≤ m) (rg : RawGateGen) (hp : rg.preservesSplitWires ws minM = true)
    (i : Nat) (u : Fin m) (hu : u.val ∈ ws) (g : QGate m) (hg : g ∈ rg.emit (m := m) i) :
    g ≠ QGate.h u ∧ gateTargetsZ u g = false := by
  cases rg with
  | x e =>
    simp only [RawGateGen.preservesSplitWires] at hp
    simp only [RawGateGen.emit] at hg
    cases hfw : finWire m (e.eval m i) <;> simp [hfw] at hg
    subst hg
    have hne : e.eval m i ≠ u.val := wireExprDisjointFrom_spec ws minM e hp hmin i u.val hu
    refine ⟨(by intro h; cases h), ?_⟩
    simp only [gateTargetsZ, decide_eq_false_iff_not]; exact fun heq => hne ((finWire_eq_some' hfw).symm.trans (congrArg Fin.val heq))
  | h e =>
    simp only [RawGateGen.preservesSplitWires] at hp
    simp only [RawGateGen.emit] at hg
    cases hfw : finWire m (e.eval m i) <;> simp [hfw] at hg
    subst hg
    have hne : e.eval m i ≠ u.val := wireExprDisjointFrom_spec ws minM e hp hmin i u.val hu
    refine ⟨?_, rfl⟩
    intro hc; cases hc
    exact hne (finWire_eq_some' hfw).symm
  | cnot c e =>
    simp only [RawGateGen.preservesSplitWires] at hp
    simp only [RawGateGen.emit] at hg
    cases hc : finWire m (c.eval m i) <;> simp [hc] at hg
    cases ht : finWire m (e.eval m i) <;> simp [ht] at hg
    rcases hg with ⟨_, rfl⟩
    have hne : e.eval m i ≠ u.val := wireExprDisjointFrom_spec ws minM e hp hmin i u.val hu
    refine ⟨(by intro h; cases h), ?_⟩
    simp only [gateTargetsZ, decide_eq_false_iff_not]; exact fun heq => hne ((finWire_eq_some' ht).symm.trans (congrArg Fin.val heq))
  | toffoli c1 c2 e =>
    simp only [RawGateGen.preservesSplitWires] at hp
    simp only [RawGateGen.emit] at hg
    cases h1 : finWire m (c1.eval m i) <;> simp [h1] at hg
    cases h2 : finWire m (c2.eval m i) <;> simp [h2] at hg
    cases ht : finWire m (e.eval m i) <;> simp [ht] at hg
    rcases hg with ⟨_, rfl⟩
    have hne : e.eval m i ≠ u.val := wireExprDisjointFrom_spec ws minM e hp hmin i u.val hu
    refine ⟨(by intro h; cases h), ?_⟩
    simp only [gateTargetsZ, decide_eq_false_iff_not]; exact fun heq => hne ((finWire_eq_some' ht).symm.trans (congrArg Fin.val heq))

private theorem rawEmit_noToffoli_of_isToffoliFree {m : Nat} (rg : RawGateGen)
    (hf : rg.isToffoliFree = true) (i : Nat) {a b t : Fin m} {ha : a ≠ t} {hb : b ≠ t} :
    QGate.toffoli a b t ha hb ∉ rg.emit (m := m) i := by
  cases rg with
  | toffoli _ _ _ => simp [RawGateGen.isToffoliFree] at hf
  | x e =>
    intro hm; simp only [RawGateGen.emit] at hm
    cases hfw : finWire m (e.eval m i) <;> simp [hfw] at hm
  | h e =>
    intro hm; simp only [RawGateGen.emit] at hm
    cases hfw : finWire m (e.eval m i) <;> simp [hfw] at hm
  | cnot c e =>
    intro hm; simp only [RawGateGen.emit] at hm
    cases hc : finWire m (c.eval m i) <;> simp [hc] at hm
    cases ht : finWire m (e.eval m i) <;> simp [ht] at hm

private theorem rawEmit_toffoli_covered {m : Nat} (ws : List Nat) (rg : RawGateGen)
    (hcov : rg.toffoliCoveredBy ws = true) (i : Nat) {a b t : Fin m} {ha : a ≠ t} {hb : b ≠ t}
    (hm : QGate.toffoli a b t ha hb ∈ rg.emit (m := m) i) :
    a.val ∈ ws ∨ b.val ∈ ws := by
  cases rg with
  | x e =>
    simp only [RawGateGen.emit] at hm
    cases hfw : finWire m (e.eval m i) <;> simp [hfw] at hm
  | h e =>
    simp only [RawGateGen.emit] at hm
    cases hfw : finWire m (e.eval m i) <;> simp [hfw] at hm
  | cnot c e =>
    simp only [RawGateGen.emit] at hm
    cases hc : finWire m (c.eval m i) <;> simp [hc] at hm
    cases ht : finWire m (e.eval m i) <;> simp [ht] at hm
  | toffoli c1 c2 e =>
    simp only [RawGateGen.toffoliCoveredBy, Bool.or_eq_true] at hcov
    simp only [RawGateGen.emit] at hm
    cases h1 : finWire m (c1.eval m i) <;> simp [h1] at hm
    cases h2 : finWire m (c2.eval m i) <;> simp [h2] at hm
    cases ht : finWire m (e.eval m i) <;> simp [ht] at hm
    rcases hm with ⟨rfl, rfl, _, rfl⟩
    rcases hcov with hc1 | hc2
    · left
      cases c1 with
      | const k =>
        simp only [wireExprInConstList, List.contains_eq_mem, decide_eq_true_eq] at hc1
        rw [finWire_eq_some' h1]; exact hc1
      | loopPlus _ => simp [wireExprInConstList] at hc1
      | stridePlus _ _ => simp [wireExprInConstList] at hc1
      | lastAncilla => simp [wireExprInConstList] at hc1
    · right
      cases c2 with
      | const k =>
        simp only [wireExprInConstList, List.contains_eq_mem, decide_eq_true_eq] at hc2
        rw [finWire_eq_some' h2]; exact hc2
      | loopPlus _ => simp [wireExprInConstList] at hc2
      | stridePlus _ _ => simp [wireExprInConstList] at hc2
      | lastAncilla => simp [wireExprInConstList] at hc2

/-- **PROVED (sorry-free):** Under the strengthened `decideStabRank`, conditioning `d.eval n`
    on `safeSplitWires (d.eval n)` eliminates every Toffoli in every Clifford branch. -/
theorem condBranches_toffoliFree_of_decideStabRank (d : GenFam) (h : decideStabRank d = true) (n : Nat) :
    ∀ br ∈ condBranches (d.eval n) (safeSplitWires (d.eval n)), toffoliCount br.gates = 0 := by
  simp only [decideStabRank] at h
  cases hb : d.blocks with
  | nil => simp [hb] at h
  | cons blk rest =>
    rw [hb] at h
    cases blk with
    | matchgateLoop _ _ => simp at h
    | windowedLoop _ _ _ _ => simp at h
    | rawLoop _ _ => simp at h
    | symSeq _ => simp at h
    | excSeq _ => simp at h
    | stabSplitLoop iters ws body =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨_, hnd⟩, hwsLt⟩, hout⟩, hpres⟩, _⟩, hcov⟩, hrest⟩
      let m := n + (d.eval n).ancillas
      have hminAnc : d.ancSpec.minConst ≤ d.actualAncillas n := by
        have h1 : d.ancSpec.minConst ≤ d.ancSpec.eval n := by simp [PolySpec.eval]
        unfold GenFam.actualAncillas; split <;> omega
      have hminM : d.ancSpec.minConst ≤ m := by dsimp only [m, GenFam.eval]; omega
      have hgates : (d.eval n).gates =
          ws.flatMap (fun u => (RawGateGen.h (.const u)).emit (m := m) 0) ++
          (List.range (iters.eval n)).flatMap (fun i => body.flatMap (RawGateGen.emit (m := m) i)) ++
          rest.flatMap (GenBlock.emit (m := m) n) := by
        dsimp only [m]; simp only [GenFam.eval, hb, List.flatMap_cons, GenBlock.emit, List.flatMap_map]; rfl
      intro br hbr
      simp only [condBranches, List.mem_map] at hbr
      rcases hbr with ⟨brGs, hbrGs, rfl⟩
      apply toffoliCount_eq_zero_of_no_toffoli
      intro a b t ha hb' hmem
      rcases condGatesBranches_toffoli_mem _ _ brGs hbrGs hmem with ⟨hgIn, hna, hnb⟩
      have hctrl : a.val ∈ ws ∨ b.val ∈ ws := by
        rw [hgates] at hgIn
        rcases List.mem_append.mp hgIn with h12 | hep
        · rcases List.mem_append.mp h12 with hpre | hloop
          · rcases List.mem_flatMap.mp hpre with ⟨u, _, hgu⟩
            simp only [RawGateGen.emit, WireExpr.eval] at hgu
            cases hfw : finWire m u <;> simp [hfw] at hgu
          · rcases List.mem_flatMap.mp hloop with ⟨i, _, hgi⟩
            rcases List.mem_flatMap.mp hgi with ⟨rg, hrg, hgr⟩
            exact rawEmit_toffoli_covered ws rg (List.all_eq_true.mp hcov rg hrg) i hgr
        · rcases List.mem_flatMap.mp hep with ⟨eb, heb, hge⟩
          have hebSpec := List.all_eq_true.mp hrest eb heb
          cases eb with
          | rawLoop eIters epBody =>
            simp only [Bool.and_eq_true] at hebSpec
            simp only [GenBlock.emit] at hge
            rcases List.mem_flatMap.mp hge with ⟨i, _, hgi⟩
            rcases List.mem_flatMap.mp hgi with ⟨rg, hrg, hgr⟩
            exact absurd hgr (rawEmit_noToffoli_of_isToffoliFree rg (List.all_eq_true.mp hebSpec.1.2 rg hrg) i)
          | matchgateLoop _ _ => simp at hebSpec
          | windowedLoop _ _ _ _ => simp at hebSpec
          | stabSplitLoop _ _ _ => simp at hebSpec
          | symSeq _ => simp at hebSpec
          | excSeq _ => simp at hebSpec
      have hsafe_of_ws : ∀ (u : Fin (n + (d.eval n).ancillas)), u.val ∈ ws →
          isToffoliControl u (d.eval n).gates = true →
          u ∈ safeSplitWires (d.eval n) := by
        intro u hu hctrlU
        simp only [safeSplitWires, List.mem_filter, Bool.and_eq_true]
        refine ⟨List.mem_finRange u, ?_, hctrlU⟩
        simp only [isSafeSplitWire, Bool.and_eq_true, decide_eq_true_eq]
        have huLtMin : u.val < d.ancSpec.minConst := by
          simpa [decide_eq_true_eq] using List.all_eq_true.mp hwsLt u.val hu
        have huAnc : u.val < (d.eval n).ancillas := Nat.lt_of_lt_of_le huLtMin hminAnc
        have huOut : u ≠ (d.eval n).output := by
          intro heq
          have hval : u.val = (d.eval n).output.val := congrArg Fin.val heq
          cases hoe : d.outputExpr with
          | const k =>
            rw [hoe] at hout
            simp only [outputInBoundsAndDisjoint, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hout
            have hkm : k < m := Nat.lt_of_lt_of_le hout.1 hminM
            have hov : (d.eval n).output.val = k := by
              dsimp only [m, GenFam.eval] at hkm
              simp [GenFam.eval, hoe, WireExpr.eval, hkm]
            exact hout.2 (hov ▸ hval ▸ hu)
          | lastAncilla =>
            rw [hoe] at hout
            simp only [outputInBoundsAndDisjoint, Bool.and_eq_true, decide_eq_true_eq] at hout
            have hpos : 0 < m := Nat.lt_of_lt_of_le hout.1 hminM
            have hlt : m - 1 < m := by omega
            have hov : (d.eval n).output.val = m - 1 := by
              dsimp only [m, GenFam.eval] at hlt ⊢
              simp [GenFam.eval, hoe, WireExpr.eval, hlt]
            have hu1 : u.val + 1 < d.ancSpec.minConst := by
              simpa [decide_eq_true_eq] using List.all_eq_true.mp hout.2 u.val hu
            omega
          | loopPlus _ => rw [hoe] at hout; simp [outputInBoundsAndDisjoint] at hout
          | stridePlus _ _ => rw [hoe] at hout; simp [outputInBoundsAndDisjoint] at hout
        have hh1 : hCountOn u (d.eval n).gates = 1 := by
          rw [hgates, hCountOn_append, hCountOn_append]
          have hpre := hCountOn_preamble_mem u ws hnd hu
          have hloop : hCountOn u
              ((List.range (iters.eval n)).flatMap (fun i => body.flatMap (RawGateGen.emit (m := m) i))) = 0 := by
            apply hCountOn_zero_of_ne
            intro t ht
            rcases List.mem_flatMap.mp ht with ⟨i, _, hti⟩
            rcases List.mem_flatMap.mp hti with ⟨rg, hrg, hgr⟩
            intro heq; rw [heq] at hgr
            exact (rawEmit_preserves_not_h_and_not_targetZ ws d.ancSpec.minConst hminM rg
              (List.all_eq_true.mp hpres rg hrg) i u hu _ hgr).1 rfl
          have hep : hCountOn u (rest.flatMap (GenBlock.emit (m := m) n)) = 0 := by
            apply hCountOn_zero_of_noH
            intro g hg t
            rcases List.mem_flatMap.mp hg with ⟨eb, heb, hge⟩
            have hebSpec := List.all_eq_true.mp hrest eb heb
            cases eb with
            | rawLoop eIters epBody =>
              simp only [Bool.and_eq_true] at hebSpec
              simp only [GenBlock.emit] at hge
              rcases List.mem_flatMap.mp hge with ⟨i, _, hgi⟩
              rcases List.mem_flatMap.mp hgi with ⟨rg, hrg, hgr⟩
              exact rawEmit_noH_of_isHFree rg (List.all_eq_true.mp hebSpec.2 rg hrg) i g hgr t
            | matchgateLoop _ _ => simp at hebSpec
            | windowedLoop _ _ _ _ => simp at hebSpec
            | stabSplitLoop _ _ _ => simp at hebSpec
            | symSeq _ => simp at hebSpec
            | excSeq _ => simp at hebSpec
          omega
        have hnoZ : (d.eval n).gates.all (fun g => !gateTargetsZ u g) = true := by
          rw [List.all_eq_true]
          intro g hg
          simp only [Bool.not_eq_true']
          rw [hgates] at hg
          rcases List.mem_append.mp hg with h12 | hep
          · rcases List.mem_append.mp h12 with hpre | hloop
            · rcases List.mem_flatMap.mp hpre with ⟨v, _, hgv⟩
              simp only [RawGateGen.emit, WireExpr.eval] at hgv
              cases hfw : finWire m v <;> simp [hfw] at hgv
              rw [hgv]; rfl
            · rcases List.mem_flatMap.mp hloop with ⟨i, _, hgi⟩
              rcases List.mem_flatMap.mp hgi with ⟨rg, hrg, hgr⟩
              exact (rawEmit_preserves_not_h_and_not_targetZ ws d.ancSpec.minConst hminM rg
                (List.all_eq_true.mp hpres rg hrg) i u hu g hgr).2
          · rcases List.mem_flatMap.mp hep with ⟨eb, heb, hge⟩
            have hebSpec := List.all_eq_true.mp hrest eb heb
            cases eb with
            | rawLoop eIters epBody =>
              simp only [Bool.and_eq_true] at hebSpec
              simp only [GenBlock.emit] at hge
              rcases List.mem_flatMap.mp hge with ⟨i, _, hgi⟩
              rcases List.mem_flatMap.mp hgi with ⟨rg, hrg, hgr⟩
              exact (rawEmit_preserves_not_h_and_not_targetZ ws d.ancSpec.minConst hminM rg
                (List.all_eq_true.mp hebSpec.1.1 rg hrg) i u hu g hgr).2
            | matchgateLoop _ _ => simp at hebSpec
            | windowedLoop _ _ _ _ => simp at hebSpec
            | stabSplitLoop _ _ _ => simp at hebSpec
            | symSeq _ => simp at hebSpec
            | excSeq _ => simp at hebSpec
        exact ⟨⟨⟨huAnc, huOut⟩, hh1⟩, hnoZ⟩
      rcases hctrl with haWs | hbWs
      · apply hna
        apply hsafe_of_ws a haWs
        simp only [isToffoliControl, List.any_eq_true]
        exact ⟨QGate.toffoli a b t ha hb', hgIn, by simp⟩
      · apply hnb
        apply hsafe_of_ws b hbWs
        simp only [isToffoliControl, List.any_eq_true]
        exact ⟨QGate.toffoli a b t ha hb', hgIn, by simp⟩

/-- **PROVED (sorry-free):** Soundness of `decideStabRank` with respect to
    `StabRankUniform.LogStabSplit`. -/
theorem decideStabRank_sound (d : GenFam) (h : decideStabRank d = true) :
    LogStabSplit d.eval := by
  let lb := extractStabSplitBound d
  exact ⟨⟨lb.a, lb.b, fun n => safeSplitWires_len_of_decideStabRank d h n⟩,
    fun n => condBranches_toffoliFree_of_decideStabRank d h n⟩

/-- **End-to-end soundness (general external language):** A `true` verdict from
    `decideStabRank d` plus `DecidesQuantum` fires the repo's real `logStabSplit_in_uniformP`. -/
theorem dsl_stabRank_in_uniformP {L : Language} (d : GenFam)
    (hDec : DecidesQuantum d.eval L)
    (hYes : decideStabRank d = true) :
    UniformP L :=
  logStabSplit_in_uniformP
    (GenFam.eval_pUniform d)
    (GenFam.eval_ancillas_poly d)
    (GenFam.eval_gates_poly d)
    hDec
    (decideStabRank_sound d hYes)

/-- **Tightened-seam soundness (canonical induced language):** Requires only `IsBoundedError`. -/
theorem dsl_stabRank_inducedLang_in_uniformP (d : GenFam)
    (hGap : IsBoundedError d.eval)
    (hYes : decideStabRank d = true) :
    UniformP d.inducedLang :=
  dsl_stabRank_in_uniformP d (d.decides_inducedLang hGap) hYes

/-- **Zero-promise soundness (H-free fragment):** Discharges `DecidesQuantum` inside the DSL. -/
theorem dsl_stabRank_hFree_in_uniformP (d : GenFam)
    (hHFree : isHFree d = true)
    (hYes : decideStabRank d = true) :
    UniformP d.inducedLang :=
  dsl_stabRank_in_uniformP d (d.decides_inducedLang_of_isHFree hHFree) hYes

/-! ## 3. Worked Example: Repo `stabRankWitnessFamily` Modeled in `GenFamDSL` -/

/-- Models `StabRankUniform.stabRankWitnessFamily`:
    - 3 ancillas (`a0 = 0, a1 = 1, a2 = 2`, output `a2 = 2`),
    - `splitWires = [0]` (stabilizer rank `2^1 = 2`, since `a1` receives repeated `H` in the loop),
    - `4 * (n + 1)` Bell-Toffoli iterations `[.toffoli a0 a1 a2, .h a1]`,
    - epilogue `.x a2`. -/
def stabRankDemo : GenFam where
  ancSpec := { coeff := 0, degree := 0, minConst := 3 }
  outputExpr := .const 2
  globalWires := [0, 1, 2]
  blocks :=
    [ .stabSplitLoop
        { coeff := 4, degree := 1, minConst := 0 }
        [0]
        [ .toffoli (.const 0) (.const 1) (.const 2)
        , .h (.const 1)
        ]
    , .rawLoop
        { coeff := 0, degree := 0, minConst := 1 }
        [ .x (.const 2) ]
    ]

/-- Kernel-checked finite decision on `stabRankDemo`: `decideStabRank stabRankDemo = true`
    and `extractStabSplitBound stabRankDemo = { a := 0, b := 1 }` (stabilizer rank `≤ 2`). -/
theorem decideStabRank_stabRankDemo : decideStabRank stabRankDemo = true := rfl
theorem extractStabSplitBound_stabRankDemo :
    extractStabSplitBound stabRankDemo = { a := 0, b := 1 } := rfl

end FalsifierDSL
end PvsBQP
