import NormMaxCDPS

/-!
# CommNormCDPS: a commutation-aware gate-cancellation normalizer in front of `maxCDPS`

`NormMaxCDPS.lean` put an adjacent self-inverse cancellation normalizer (`cancelPairs`) in front
of `maxCDPS` and exhibited `commutingRejectWitness`: an exact `n`-bit parity circuit padded with
`H 0; X 1; H 0; X 1` and `Toffoli 1 2 0; X 0; Toffoli 1 2 0; X 0`. Because the cancelling pairs
are separated by commuting gates, `normUnionCDPS` still rejects it.

This file upgrades the normalizer to a **commutation-aware cancellation pass**
(`commCancel` / `commNormalizeGenFam`) and places it in front of `maxCDPS`:

1. **Syntactic commutation (`wireExprNeq`, `gatesCommute`):**
   - `wireExprNeq` certifies two `WireExpr`s evaluate to distinct wires for all `m, i`
     (distinct constants, distinct offsets on `loopPlus`, or equal stride with distinct offsets
     on `stridePlus`; otherwise conservatively returns `false`).
   - `gatesCommute` certifies semantic commutation of two `RawGateGen`s across:
     (a) identical gates,
     (b) `H` with any gate whose wires are all syntactically disjoint from `H`'s wire, and
     (c) any two classical gates (`X`, `CNOT`, `Toffoli`) whenever neither gate's target can
         hit the other gate's controls (including disjoint wires, `X` on a `CNOT`/`Toffoli`
         target, and shared-target or shared-control `CNOT`/`Toffoli` pairs).
2. **Commutation-aware cancellation (`cancelFromStack`, `commCancel`, `commNormalizeGenFam`):**
   Single-pass stack reducer over every `List RawGateGen` loop body (`rawLoop`, `windowedLoop`,
   `stabSplitLoop`). Each incoming gate searches back through commuting gates on the stack for
   an identical self-inverse partner and cancels the pair.
3. **Semantic preservation (`commNormalizeGenFam_inducedLang_iff`):**
   Proves `(commNormalizeGenFam d).inducedLang x ↔ d.inducedLang x` for every `d : GenFam` and
   `x : List Bool`, handling `H²` via exact dyadic rescaling (`scalePow2`).
4. **Normalized CDPS (`commNormCDPS`, `commUnionCDPS`):**
   - `commNormCDPS` runs `maxCDPS` on `commNormalizeGenFam d`, inheriting soundness and
     both-ways completeness on the preimage fragment with no bounded-error promise.
   - `commUnionCDPS := CDPS.union normUnionCDPS commNormCDPS` conservatively extends
     `normUnionCDPS` (`commUnion_extends_normUnion`) and **strictly** widens it
     (`commUnionCDPS_strictly_extends_normUnionCDPS`): `commutingRejectWitness` is now
     accepted by `rfl` (`commUnionCDPS_accepts_commutingRejectWitness`).
5. **Honest next horizon (`conjRejectWitness`):**
   Commutation-aware pair cancellation still cannot see through non-commuting conjugation
   identities. Padding exact `n`-bit parity with `H 0; CNOT 0 1; X 0; CNOT 0 1; X 0; X 1; H 0`
   (where `CNOT 0 1; X 0; CNOT 0 1; X 0; X 1 = I`) and
   `Toffoli 1 2 0; X 1; Toffoli 1 2 0; X 1; CNOT 2 0` (which equals `I`) leaves the loop body
   completely unchanged under both `cancelPairs` and `commCancel`. Thus `commUnionCDPS` rejects
   `conjRejectWitness`, even though it computes exact `n`-bit parity and lies in `UniformP`,
   proving `¬ RejectImpliesNotUniformP commUnionCDPS`.

   More generally, every purely syntactic normalizer sits on a ladder: any fixed set of local
   rewrite rules has a semantic-identity padding gadget that escapes it.

## Honest caveat
Completeness is **per fragment** (here, the union of `normUnionCDPS.fragment` and the preimage
of `maxCDPS.fragment` under `commNormalizeGenFam`). A `false` verdict means only that the
family lies outside this normalized union, **not** that its language lies outside `P`. None of
this resolves `P` vs `BQP`.
-/

namespace PvsBQP
namespace FalsifierDSL

/-! ## 1. Syntactic wire disjointness and gate commutation -/

/-- Conservative syntactic test that two `WireExpr`s evaluate to distinct wire indices
    for every circuit width `m` and loop index `i`. -/
def wireExprNeq : WireExpr → WireExpr → Bool
  | .const k1, .const k2 => k1 != k2
  | .loopPlus o1, .loopPlus o2 => o1 != o2
  | .stridePlus s1 o1, .stridePlus s2 o2 => s1 == s2 && o1 != o2
  | _, _ => false

private theorem beq_comm_local {α : Type} [DecidableEq α] (a b : α) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

theorem wireExprNeq_symm (e1 e2 : WireExpr) :
    wireExprNeq e1 e2 = wireExprNeq e2 e1 := by
  cases e1 <;> cases e2 <;> simp [wireExprNeq, Bool.and_comm, bne_comm, beq_comm_local]

theorem wireExprNeq_sound {e1 e2 : WireExpr} (h : wireExprNeq e1 e2 = true) (m i : Nat) :
    e1.eval m i ≠ e2.eval m i := by
  cases e1 <;> cases e2 <;> simp [wireExprNeq, WireExpr.eval] at h ⊢
  · exact h
  · omega
  · rcases h with ⟨rfl, hne⟩
    intro heq
    exact hne (Nat.add_left_cancel heq)

/-- All wire expressions mentioned by a `RawGateGen`. -/
def RawGateGen.wires : RawGateGen → List WireExpr
  | .x t => [t]
  | .h t => [t]
  | .cnot c t => [c, t]
  | .toffoli c1 c2 t => [c1, c2, t]

/-- Conservative syntactic test that `w` is distinct from every wire in `ws`. -/
def wireNotIn (w : WireExpr) (ws : List WireExpr) : Bool :=
  ws.all (wireExprNeq w)

/-- Conservative syntactic test that two `RawGateGen`s commute semantically for all `m, i`.
    Covers:
    - identical gates,
    - `H` with any gate on syntactically disjoint wires,
    - any two classical gates (`X`, `CNOT`, `Toffoli`) whose targets cannot hit each other's
      controls (including disjoint wires, `X` on a `CNOT`/`Toffoli` target, and shared-target
      or shared-control `CNOT`/`Toffoli` pairs). -/
def gatesCommute (g1 g2 : RawGateGen) : Bool :=
  if g1 == g2 then true
  else match g1, g2 with
  | .h w1, .h w2 => wireExprNeq w1 w2
  | .h w, g => wireNotIn w g.wires
  | g, .h w => wireNotIn w g.wires
  | .x _, .x _ => true
  | .x t, .cnot c t' => t == t' || wireExprNeq t c
  | .cnot c t', .x t => t == t' || wireExprNeq t c
  | .x t, .toffoli c1 c2 t' => t == t' || (wireExprNeq t c1 && wireExprNeq t c2)
  | .toffoli c1 c2 t', .x t => t == t' || (wireExprNeq t c1 && wireExprNeq t c2)
  | .cnot c1 t1, .cnot c2 t2 =>
    (t1 == t2 || wireExprNeq t1 c2) && (t2 == t1 || wireExprNeq t2 c1)
  | .cnot c t1, .toffoli a1 a2 t2 =>
    (t1 == t2 || (wireExprNeq t1 a1 && wireExprNeq t1 a2)) &&
    (t2 == t1 || wireExprNeq t2 c)
  | .toffoli a1 a2 t2, .cnot c t1 =>
    (t1 == t2 || (wireExprNeq t1 a1 && wireExprNeq t1 a2)) &&
    (t2 == t1 || wireExprNeq t2 c)
  | .toffoli a1 a2 t1, .toffoli b1 b2 t2 =>
    (t1 == t2 || (wireExprNeq t1 b1 && wireExprNeq t1 b2)) &&
    (t2 == t1 || (wireExprNeq t2 a1 && wireExprNeq t2 a2))

theorem gatesCommute_symm (g1 g2 : RawGateGen) :
    gatesCommute g1 g2 = gatesCommute g2 g1 := by
  by_cases h : g1 = g2
  · subst h; rfl
  · have h12 : (g1 == g2) = false := beq_false_of_ne h
    have h21 : (g2 == g1) = false := beq_false_of_ne (Ne.symm h)
    cases g1 <;> cases g2 <;>
      simp [gatesCommute, h12, h21, wireExprNeq_symm, Bool.and_comm, beq_comm_local]

/-! ## 2. Commutation-aware stack cancellation normalizer -/

/-- Search back through the stack `acc` (most recent gate at the head) for an identical
    partner `g`, sliding past gates that provably commute with `g`. If found, remove that
    partner and return `some acc'`; otherwise return `none`. -/
def cancelFromStack (g : RawGateGen) : List RawGateGen → Option (List RawGateGen)
  | [] => none
  | a :: rest =>
    if g == a then
      some rest
    else if gatesCommute g a then
      match cancelFromStack g rest with
      | some rest' => some (a :: rest')
      | none => none
    else
      none

/-- Single-pass commutation-aware stack reducer over a `List RawGateGen`. -/
def commCancelStep (acc : List RawGateGen) : List RawGateGen → List RawGateGen
  | [] => acc.reverse
  | g :: gs =>
    match cancelFromStack g acc with
    | some acc' => commCancelStep acc' gs
    | none => commCancelStep (g :: acc) gs

/-- Cancel identical self-inverse `RawGateGen` pairs separated only by commuting gates. -/
def commCancel (body : List RawGateGen) : List RawGateGen :=
  commCancelStep [] body

/-- Apply `commCancel` to every `RawGateGen` loop body inside a `GenBlock`. -/
def commNormalizeGenBlock : GenBlock → GenBlock
  | .windowedLoop iters stride window body => .windowedLoop iters stride window (commCancel body)
  | .stabSplitLoop iters splitWires body => .stabSplitLoop iters splitWires (commCancel body)
  | .rawLoop iters body => .rawLoop iters (commCancel body)
  | b => b

/-- Normalize a `GenFam` by running commutation-aware pair cancellation on every raw-gate block. -/
def commNormalizeGenFam (d : GenFam) : GenFam :=
  { d with blocks := d.blocks.map commNormalizeGenBlock }

/-! ## 3. Bit-vector and `applyQGate` commutation lemmas -/

private theorem evalQGates_append_comm {m : Nat} (a b : List (QGate m)) (st : QState m) :
    evalQGates (a ++ b) st = evalQGates b (evalQGates a st) := by
  simp [evalQGates, List.foldl_append]

private theorem bits_get_set_self {m : Nat} (bs : Bits m) (a : Fin m) (v : Bool) :
    (bs.set a v).get a = v := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    cases bs with
    | cons hd tl =>
      cases a using Fin.cases with
      | zero => rfl
      | succ a' => exact ih tl a'

private theorem bits_get_flip_self {m : Nat} (bs : Bits m) (a : Fin m) :
    (bs.flip a).get a = !bs.get a := by
  unfold Bits.flip
  exact bits_get_set_self bs a (!bs.get a)

private theorem bits_get_flip_ne {m : Nat} (bs : Bits m) {a b : Fin m} (hab : a ≠ b) :
    (bs.flip a).get b = bs.get b :=
  Bits.get_set_ne bs hab _

private theorem bits_set_set_ne_comm {m : Nat} (bs : Bits m) {a b : Fin m} (hab : a ≠ b)
    (va vb : Bool) : (bs.set a va).set b vb = (bs.set b vb).set a va := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    cases bs with
    | cons hd tl =>
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact absurd rfl hab
        | succ b' => rfl
      | succ a' =>
        cases b using Fin.cases with
        | zero => rfl
        | succ b' =>
          have hab' : a' ≠ b' := fun h => hab (congrArg Fin.succ h)
          show Bits.cons hd ((tl.set a' va).set b' vb) = Bits.cons hd ((tl.set b' vb).set a' va)
          rw [ih tl hab']

private theorem bits_flip_set_ne_comm {m : Nat} (bs : Bits m) {a b : Fin m} (hab : a ≠ b)
    (vb : Bool) : (bs.flip a).set b vb = (bs.set b vb).flip a := by
  unfold Bits.flip
  rw [bits_set_set_ne_comm bs hab, Bits.get_set_ne bs (Ne.symm hab)]

private theorem bits_flip_flip_comm {m : Nat} (bs : Bits m) (a b : Fin m) :
    (bs.flip a).flip b = (bs.flip b).flip a := by
  by_cases hab : a = b
  · subst hab; rfl
  · unfold Bits.flip
    rw [bits_set_set_ne_comm bs hab, Bits.get_set_ne bs (Ne.symm hab), Bits.get_set_ne bs hab]

/-- `H a` and `H b` commute when `a ≠ b`. -/
theorem applyQGate_h_h_comm {m : Nat} (a b : Fin m) (hab : a ≠ b) (st : QState m) :
    applyQGate (.h a) (applyQGate (.h b) st) = applyQGate (.h b) (applyQGate (.h a) st) := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have hgaF : (bs.set b false).get a = bs.get a := Bits.get_set_ne bs (Ne.symm hab) false
    have hgaT : (bs.set b true).get a = bs.get a := Bits.get_set_ne bs (Ne.symm hab) true
    have hgbF : (bs.set a false).get b = bs.get b := Bits.get_set_ne bs hab false
    have hgbT : (bs.set a true).get b = bs.get b := Bits.get_set_ne bs hab true
    have hsFF : (bs.set a false).set b false = (bs.set b false).set a false :=
      bits_set_set_ne_comm bs hab false false
    have hsFT : (bs.set a false).set b true = (bs.set b true).set a false :=
      bits_set_set_ne_comm bs hab false true
    have hsTF : (bs.set a true).set b false = (bs.set b false).set a true :=
      bits_set_set_ne_comm bs hab true false
    have hsTT : (bs.set a true).set b true = (bs.set b true).set a true :=
      bits_set_set_ne_comm bs hab true true
    cases hga : bs.get a <;> cases hgb : bs.get b <;>
      simp [hgaF, hgaT, hgbF, hgbT, hga, hgb, hsFF, hsFT, hsTF, hsTT] <;> omega

/-- `H a` and `CNOT c t` commute when `a ≠ c` and `a ≠ t`. -/
theorem applyQGate_h_cnot_comm {m : Nat} (a c t : Fin m) (hct : c ≠ t)
    (hac : a ≠ c) (hat : a ≠ t) (st : QState m) :
    applyQGate (.h a) (applyQGate (.cnot c t hct) st) =
      applyQGate (.cnot c t hct) (applyQGate (.h a) st) := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have hgcF : (bs.set a false).get c = bs.get c := Bits.get_set_ne bs hac false
    have hgcT : (bs.set a true).get c = bs.get c := Bits.get_set_ne bs hac true
    have hgaF : (bs.flip t).get a = bs.get a := Bits.get_set_ne bs (Ne.symm hat) _
    have hfsF : (bs.flip t).set a false = (bs.set a false).flip t :=
      bits_flip_set_ne_comm bs (Ne.symm hat) false
    have hfsT : (bs.flip t).set a true = (bs.set a true).flip t :=
      bits_flip_set_ne_comm bs (Ne.symm hat) true
    cases hgc : bs.get c <;> cases hga : bs.get a <;>
      simp [hgcF, hgcT, hgaF, hfsF, hfsT, hgc, hga]

/-- `H a` and `Toffoli c1 c2 t` commute when `a ∉ {c1, c2, t}`. -/
theorem applyQGate_h_toffoli_comm {m : Nat} (a c1 c2 t : Fin m)
    (h1 : c1 ≠ t) (h2 : c2 ≠ t) (ha1 : a ≠ c1) (ha2 : a ≠ c2) (hat : a ≠ t) (st : QState m) :
    applyQGate (.h a) (applyQGate (.toffoli c1 c2 t h1 h2) st) =
      applyQGate (.toffoli c1 c2 t h1 h2) (applyQGate (.h a) st) := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have hgc1F : (bs.set a false).get c1 = bs.get c1 := Bits.get_set_ne bs ha1 false
    have hgc1T : (bs.set a true).get c1 = bs.get c1 := Bits.get_set_ne bs ha1 true
    have hgc2F : (bs.set a false).get c2 = bs.get c2 := Bits.get_set_ne bs ha2 false
    have hgc2T : (bs.set a true).get c2 = bs.get c2 := Bits.get_set_ne bs ha2 true
    have hgaF : (bs.flip t).get a = bs.get a := Bits.get_set_ne bs (Ne.symm hat) _
    have hfsF : (bs.flip t).set a false = (bs.set a false).flip t :=
      bits_flip_set_ne_comm bs (Ne.symm hat) false
    have hfsT : (bs.flip t).set a true = (bs.set a true).flip t :=
      bits_flip_set_ne_comm bs (Ne.symm hat) true
    cases hgc1 : bs.get c1 <;> cases hgc2 : bs.get c2 <;> cases hga : bs.get a <;>
      simp [hgc1F, hgc1T, hgc2F, hgc2T, hgaF, hfsF, hfsT, hgc1, hgc2, hga]

/-- `X a` and `X b` always commute. -/
theorem applyQGate_x_x_comm {m : Nat} (a b : Fin m) (st : QState m) :
    applyQGate (.x a) (applyQGate (.x b) st) = applyQGate (.x b) (applyQGate (.x a) st) := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    rw [bits_flip_flip_comm]

/-- `X a` and `CNOT c t` commute whenever `a ≠ c`. -/
theorem applyQGate_x_cnot_comm {m : Nat} (a c t : Fin m) (hct : c ≠ t) (hac : a ≠ c)
    (st : QState m) :
    applyQGate (.x a) (applyQGate (.cnot c t hct) st) =
      applyQGate (.cnot c t hct) (applyQGate (.x a) st) := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have hgc : (bs.flip a).get c = bs.get c := Bits.get_set_ne bs hac _
    cases hc : bs.get c <;> simp [hgc, hc, bits_flip_flip_comm]

/-- `X a` and `Toffoli c1 c2 t` commute whenever `a ≠ c1` and `a ≠ c2`. -/
theorem applyQGate_x_toffoli_comm {m : Nat} (a c1 c2 t : Fin m)
    (h1 : c1 ≠ t) (h2 : c2 ≠ t) (ha1 : a ≠ c1) (ha2 : a ≠ c2) (st : QState m) :
    applyQGate (.x a) (applyQGate (.toffoli c1 c2 t h1 h2) st) =
      applyQGate (.toffoli c1 c2 t h1 h2) (applyQGate (.x a) st) := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have hgc1 : (bs.flip a).get c1 = bs.get c1 := Bits.get_set_ne bs ha1 _
    have hgc2 : (bs.flip a).get c2 = bs.get c2 := Bits.get_set_ne bs ha2 _
    cases hc1 : bs.get c1 <;> cases hc2 : bs.get c2 <;> simp [hgc1, hgc2, hc1, hc2, bits_flip_flip_comm]

/-- `CNOT c1 t1` and `CNOT c2 t2` commute whenever `t1 ≠ c2` and `t2 ≠ c1`. -/
theorem applyQGate_cnot_cnot_comm {m : Nat} (c1 t1 c2 t2 : Fin m)
    (h1 : c1 ≠ t1) (h2 : c2 ≠ t2) (ht1c2 : t1 ≠ c2) (ht2c1 : t2 ≠ c1) (st : QState m) :
    applyQGate (.cnot c1 t1 h1) (applyQGate (.cnot c2 t2 h2) st) =
      applyQGate (.cnot c2 t2 h2) (applyQGate (.cnot c1 t1 h1) st) := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have hg1 : (bs.flip t2).get c1 = bs.get c1 := Bits.get_set_ne bs ht2c1 _
    have hg2 : (bs.flip t1).get c2 = bs.get c2 := Bits.get_set_ne bs ht1c2 _
    cases hc1 : bs.get c1 <;> cases hc2 : bs.get c2 <;> simp [hg1, hg2, hc1, hc2, bits_flip_flip_comm]

/-- `CNOT c t1` and `Toffoli a1 a2 t2` commute whenever `t1 ∉ {a1, a2}` and `t2 ≠ c`. -/
theorem applyQGate_cnot_toffoli_comm {m : Nat} (c t1 a1 a2 t2 : Fin m)
    (hc : c ≠ t1) (ha1 : a1 ≠ t2) (ha2 : a2 ≠ t2)
    (ht1a1 : t1 ≠ a1) (ht1a2 : t1 ≠ a2) (ht2c : t2 ≠ c) (st : QState m) :
    applyQGate (.cnot c t1 hc) (applyQGate (.toffoli a1 a2 t2 ha1 ha2) st) =
      applyQGate (.toffoli a1 a2 t2 ha1 ha2) (applyQGate (.cnot c t1 hc) st) := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have hgc : (bs.flip t2).get c = bs.get c := Bits.get_set_ne bs ht2c _
    have hga1 : (bs.flip t1).get a1 = bs.get a1 := Bits.get_set_ne bs ht1a1 _
    have hga2 : (bs.flip t1).get a2 = bs.get a2 := Bits.get_set_ne bs ht1a2 _
    cases h1 : bs.get c <;> cases h2 : bs.get a1 <;> cases h3 : bs.get a2 <;>
      simp [hgc, hga1, hga2, h1, h2, h3, bits_flip_flip_comm]

/-- `Toffoli a1 a2 t1` and `Toffoli b1 b2 t2` commute whenever `t1 ∉ {b1, b2}` and
    `t2 ∉ {a1, a2}`. -/
theorem applyQGate_toffoli_toffoli_comm {m : Nat} (a1 a2 t1 b1 b2 t2 : Fin m)
    (ha1 : a1 ≠ t1) (ha2 : a2 ≠ t1) (hb1 : b1 ≠ t2) (hb2 : b2 ≠ t2)
    (ht1b1 : t1 ≠ b1) (ht1b2 : t1 ≠ b2) (ht2a1 : t2 ≠ a1) (ht2a2 : t2 ≠ a2) (st : QState m) :
    applyQGate (.toffoli a1 a2 t1 ha1 ha2) (applyQGate (.toffoli b1 b2 t2 hb1 hb2) st) =
      applyQGate (.toffoli b1 b2 t2 hb1 hb2) (applyQGate (.toffoli a1 a2 t1 ha1 ha2) st) := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have hga1 : (bs.flip t2).get a1 = bs.get a1 := Bits.get_set_ne bs ht2a1 _
    have hga2 : (bs.flip t2).get a2 = bs.get a2 := Bits.get_set_ne bs ht2a2 _
    have hgb1 : (bs.flip t1).get b1 = bs.get b1 := Bits.get_set_ne bs ht1b1 _
    have hgb2 : (bs.flip t1).get b2 = bs.get b2 := Bits.get_set_ne bs ht1b2 _
    cases h1 : bs.get a1 <;> cases h2 : bs.get a2 <;> cases h3 : bs.get b1 <;> cases h4 : bs.get b2 <;>
      simp [hga1, hga2, hgb1, hgb2, h1, h2, h3, h4, bits_flip_flip_comm]

private theorem finWire_ne_of_eval_ne {m : Nat} {k1 k2 : Nat} {w1 w2 : Fin m}
    (h1 : finWire m k1 = some w1) (h2 : finWire m k2 = some w2) (hne : k1 ≠ k2) :
    w1 ≠ w2 := by
  simp only [finWire] at h1 h2
  split at h1 <;> try cases h1
  split at h2 <;> try cases h2
  intro heq
  exact hne (congrArg Fin.val heq)

private theorem finWire_eq_of_expr_eq {m i : Nat} {e1 e2 : WireExpr} {w1 w2 : Fin m}
    (h1 : finWire m (e1.eval m i) = some w1) (h2 : finWire m (e2.eval m i) = some w2)
    (heq : e1 = e2) : w1 = w2 := by
  subst heq
  rw [h1] at h2
  exact Option.some.inj h2

/-- Soundness of `gatesCommute`: whenever `gatesCommute g1 g2 = true`, emitting `g1` then `g2`
    produces the exact same `QState` as emitting `g2` then `g1`. -/
theorem emit_comm {m : Nat} (i : Nat) {g1 g2 : RawGateGen}
    (h : gatesCommute g1 g2 = true) (st : QState m) :
    evalQGates (g1.emit (m := m) i ++ g2.emit (m := m) i) st =
      evalQGates (g2.emit (m := m) i ++ g1.emit (m := m) i) st := by
  by_cases heq : g1 = g2
  · subst heq; rfl
  · have hbeq : (g1 == g2) = false := beq_false_of_ne heq
    cases g1 with
    | x t1 =>
      cases g2 with
      | x t2 =>
        simp only [RawGateGen.emit]
        cases h1 : finWire m (t1.eval m i) <;> cases h2 : finWire m (t2.eval m i) <;>
          simp [evalQGates, applyQGate_x_x_comm]
      | h w2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte, wireNotIn,
          RawGateGen.wires, List.all_cons, List.all_nil, Bool.and_true] at h
        simp only [RawGateGen.emit]
        cases h1 : finWire m (t1.eval m i) with
        | none => simp
        | some w1 =>
          cases h2 : finWire m (w2.eval m i) with
          | none => simp
          | some w2' =>
            have hne : w2' ≠ w1 := finWire_ne_of_eval_ne h2 h1 (wireExprNeq_sound h m i)
            simp only [List.cons_append, List.nil_append, evalQGates, List.foldl_cons, List.foldl_nil]
            exact (applyQGate_x_h_comm w1 w2' (Ne.symm hne) st).symm
      | cnot c2 t2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
          beq_iff_eq] at h
        simp only [RawGateGen.emit]
        cases h1 : finWire m (t1.eval m i) with
        | none => simp
        | some w1 =>
          cases hc2 : finWire m (c2.eval m i) with
          | none => simp
          | some c2w =>
            cases ht2 : finWire m (t2.eval m i) with
            | none => simp
            | some t2w =>
              by_cases hct : c2w ≠ t2w
              · have hne : w1 ≠ c2w := by
                  rcases h with rfl | hneq
                  · rw [finWire_eq_of_expr_eq h1 ht2 rfl]; exact Ne.symm hct
                  · exact finWire_ne_of_eval_ne h1 hc2 (wireExprNeq_sound hneq m i)
                simp only [dite_eq_left_of_eq_true (eq_true hct), List.cons_append, List.nil_append, evalQGates,
                  List.foldl_cons, List.foldl_nil]
                exact (applyQGate_x_cnot_comm w1 c2w t2w hct hne st).symm
              · simp [hct]
      | toffoli a1 a2 t2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq] at h
        simp only [RawGateGen.emit]
        cases h1 : finWire m (t1.eval m i) with
        | none => simp
        | some w1 =>
          cases ha1 : finWire m (a1.eval m i) with
          | none => simp
          | some a1w =>
            cases ha2 : finWire m (a2.eval m i) with
            | none => simp
            | some a2w =>
              cases ht2 : finWire m (t2.eval m i) with
              | none => simp
              | some t2w =>
                by_cases hct : a1w ≠ t2w ∧ a2w ≠ t2w
                · have ⟨hne1, hne2⟩ : w1 ≠ a1w ∧ w1 ≠ a2w := by
                    rcases h with rfl | ⟨hn1, hn2⟩
                    · rw [finWire_eq_of_expr_eq h1 ht2 rfl]
                      exact ⟨Ne.symm hct.1, Ne.symm hct.2⟩
                    · exact ⟨finWire_ne_of_eval_ne h1 ha1 (wireExprNeq_sound hn1 m i),
                        finWire_ne_of_eval_ne h1 ha2 (wireExprNeq_sound hn2 m i)⟩
                  simp only [dite_eq_left_of_eq_true (eq_true hct), List.cons_append, List.nil_append, evalQGates,
                    List.foldl_cons, List.foldl_nil]
                  exact (applyQGate_x_toffoli_comm w1 a1w a2w t2w hct.1 hct.2 hne1 hne2 st).symm
                · simp [hct]
    | h w1 =>
      cases g2 with
      | x t2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte, wireNotIn,
          RawGateGen.wires, List.all_cons, List.all_nil, Bool.and_true] at h
        simp only [RawGateGen.emit]
        cases h1 : finWire m (w1.eval m i) with
        | none => simp
        | some w1' =>
          cases h2 : finWire m (t2.eval m i) with
          | none => simp
          | some w2 =>
            have hne : w1' ≠ w2 := finWire_ne_of_eval_ne h1 h2 (wireExprNeq_sound h m i)
            simp only [List.cons_append, List.nil_append, evalQGates, List.foldl_cons, List.foldl_nil]
            exact applyQGate_x_h_comm w2 w1' (Ne.symm hne) st
      | h w2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte] at h
        simp only [RawGateGen.emit]
        cases h1 : finWire m (w1.eval m i) with
        | none => simp
        | some w1' =>
          cases h2 : finWire m (w2.eval m i) with
          | none => simp
          | some w2' =>
            have hne : w1' ≠ w2' := finWire_ne_of_eval_ne h1 h2 (wireExprNeq_sound h m i)
            simp only [List.cons_append, List.nil_append, evalQGates, List.foldl_cons, List.foldl_nil]
            exact (applyQGate_h_h_comm w1' w2' hne st).symm
      | cnot c2 t2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte, wireNotIn,
          RawGateGen.wires, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
        simp only [RawGateGen.emit]
        cases h1 : finWire m (w1.eval m i) with
        | none => simp
        | some w1' =>
          cases hc2 : finWire m (c2.eval m i) with
          | none => simp
          | some c2w =>
            cases ht2 : finWire m (t2.eval m i) with
            | none => simp
            | some t2w =>
              by_cases hct : c2w ≠ t2w
              · have hne1 : w1' ≠ c2w := finWire_ne_of_eval_ne h1 hc2 (wireExprNeq_sound h.1 m i)
                have hne2 : w1' ≠ t2w := finWire_ne_of_eval_ne h1 ht2 (wireExprNeq_sound h.2 m i)
                simp only [dite_eq_left_of_eq_true (eq_true hct), List.cons_append, List.nil_append, evalQGates,
                  List.foldl_cons, List.foldl_nil]
                exact (applyQGate_h_cnot_comm w1' c2w t2w hct hne1 hne2 st).symm
              · simp [hct]
      | toffoli a1 a2 t2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte, wireNotIn,
          RawGateGen.wires, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
        simp only [RawGateGen.emit]
        cases h1 : finWire m (w1.eval m i) with
        | none => simp
        | some w1' =>
          cases ha1 : finWire m (a1.eval m i) with
          | none => simp
          | some a1w =>
            cases ha2 : finWire m (a2.eval m i) with
            | none => simp
            | some a2w =>
              cases ht2 : finWire m (t2.eval m i) with
              | none => simp
              | some t2w =>
                by_cases hct : a1w ≠ t2w ∧ a2w ≠ t2w
                · have hne1 : w1' ≠ a1w := finWire_ne_of_eval_ne h1 ha1 (wireExprNeq_sound h.1 m i)
                  have hne2 : w1' ≠ a2w := finWire_ne_of_eval_ne h1 ha2 (wireExprNeq_sound h.2.1 m i)
                  have hne3 : w1' ≠ t2w := finWire_ne_of_eval_ne h1 ht2 (wireExprNeq_sound h.2.2 m i)
                  simp only [dite_eq_left_of_eq_true (eq_true hct), List.cons_append, List.nil_append, evalQGates,
                    List.foldl_cons, List.foldl_nil]
                  exact (applyQGate_h_toffoli_comm w1' a1w a2w t2w hct.1 hct.2 hne1 hne2 hne3 st).symm
                · simp [hct]
    | cnot c1 t1 =>
      cases g2 with
      | x t2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
          beq_iff_eq] at h
        simp only [RawGateGen.emit]
        cases hc1 : finWire m (c1.eval m i) with
        | none => simp
        | some c1w =>
          cases ht1 : finWire m (t1.eval m i) with
          | none => simp
          | some t1w =>
            cases h2 : finWire m (t2.eval m i) with
            | none => simp
            | some w2 =>
              by_cases hct : c1w ≠ t1w
              · have hne : w2 ≠ c1w := by
                  rcases h with rfl | hneq
                  · rw [finWire_eq_of_expr_eq h2 ht1 rfl]; exact Ne.symm hct
                  · exact finWire_ne_of_eval_ne h2 hc1 (wireExprNeq_sound hneq m i)
                simp only [dite_eq_left_of_eq_true (eq_true hct), List.cons_append, List.nil_append, evalQGates,
                  List.foldl_cons, List.foldl_nil]
                exact applyQGate_x_cnot_comm w2 c1w t1w hct hne st
              · simp [hct]
      | h w2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte, wireNotIn,
          RawGateGen.wires, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
        simp only [RawGateGen.emit]
        cases hc1 : finWire m (c1.eval m i) with
        | none => simp
        | some c1w =>
          cases ht1 : finWire m (t1.eval m i) with
          | none => simp
          | some t1w =>
            cases h2 : finWire m (w2.eval m i) with
            | none => simp
            | some w2' =>
              by_cases hct : c1w ≠ t1w
              · have hne1 : w2' ≠ c1w := finWire_ne_of_eval_ne h2 hc1 (wireExprNeq_sound h.1 m i)
                have hne2 : w2' ≠ t1w := finWire_ne_of_eval_ne h2 ht1 (wireExprNeq_sound h.2 m i)
                simp only [dite_eq_left_of_eq_true (eq_true hct), List.cons_append, List.nil_append, evalQGates,
                  List.foldl_cons, List.foldl_nil]
                exact applyQGate_h_cnot_comm w2' c1w t1w hct hne1 hne2 st
              · simp [hct]
      | cnot c2 t2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          Bool.or_eq_true, beq_iff_eq] at h
        simp only [RawGateGen.emit]
        cases hc1 : finWire m (c1.eval m i) with
        | none => simp
        | some c1w =>
          cases ht1 : finWire m (t1.eval m i) with
          | none => simp
          | some t1w =>
            cases hc2 : finWire m (c2.eval m i) with
            | none => simp
            | some c2w =>
              cases ht2 : finWire m (t2.eval m i) with
              | none => simp
              | some t2w =>
                by_cases hct1 : c1w ≠ t1w
                · by_cases hct2 : c2w ≠ t2w
                  · have ht1c2 : t1w ≠ c2w := by
                      rcases h.1 with rfl | hneq
                      · rw [finWire_eq_of_expr_eq ht1 ht2 rfl]; exact Ne.symm hct2
                      · exact finWire_ne_of_eval_ne ht1 hc2 (wireExprNeq_sound hneq m i)
                    have ht2c1 : t2w ≠ c1w := by
                      rcases h.2 with rfl | hneq
                      · rw [finWire_eq_of_expr_eq ht2 ht1 rfl]; exact Ne.symm hct1
                      · exact finWire_ne_of_eval_ne ht2 hc1 (wireExprNeq_sound hneq m i)
                    simp only [dite_eq_left_of_eq_true (eq_true hct1), dite_eq_left_of_eq_true (eq_true hct2),
                      List.cons_append, List.nil_append, evalQGates, List.foldl_cons, List.foldl_nil]
                    exact (applyQGate_cnot_cnot_comm c1w t1w c2w t2w hct1 hct2 ht1c2 ht2c1 st).symm
                  · simp [hct1, hct2]
                · simp [hct1]
      | toffoli a1 a2 t2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          Bool.or_eq_true, beq_iff_eq] at h
        simp only [RawGateGen.emit]
        cases hc1 : finWire m (c1.eval m i) with
        | none => simp
        | some c1w =>
          cases ht1 : finWire m (t1.eval m i) with
          | none => simp
          | some t1w =>
            cases ha1 : finWire m (a1.eval m i) with
            | none => simp
            | some a1w =>
              cases ha2 : finWire m (a2.eval m i) with
              | none => simp
              | some a2w =>
                cases ht2 : finWire m (t2.eval m i) with
                | none => simp
                | some t2w =>
                  by_cases hct1 : c1w ≠ t1w
                  · by_cases hct2 : a1w ≠ t2w ∧ a2w ≠ t2w
                    · have ⟨ht1a1, ht1a2⟩ : t1w ≠ a1w ∧ t1w ≠ a2w := by
                        rcases h.1 with rfl | ⟨hn1, hn2⟩
                        · rw [finWire_eq_of_expr_eq ht1 ht2 rfl]
                          exact ⟨Ne.symm hct2.1, Ne.symm hct2.2⟩
                        · exact ⟨finWire_ne_of_eval_ne ht1 ha1 (wireExprNeq_sound hn1 m i),
                            finWire_ne_of_eval_ne ht1 ha2 (wireExprNeq_sound hn2 m i)⟩
                      have ht2c1 : t2w ≠ c1w := by
                        rcases h.2 with rfl | hneq
                        · rw [finWire_eq_of_expr_eq ht2 ht1 rfl]; exact Ne.symm hct1
                        · exact finWire_ne_of_eval_ne ht2 hc1 (wireExprNeq_sound hneq m i)
                      simp only [dite_eq_left_of_eq_true (eq_true hct1), dite_eq_left_of_eq_true (eq_true hct2),
                        List.cons_append, List.nil_append, evalQGates, List.foldl_cons, List.foldl_nil]
                      exact (applyQGate_cnot_toffoli_comm c1w t1w a1w a2w t2w hct1 hct2.1 hct2.2
                        ht1a1 ht1a2 ht2c1 st).symm
                    · simp [hct1, hct2]
                  · simp [hct1]
    | toffoli a1 a2 t1 =>
      cases g2 with
      | x t2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq] at h
        simp only [RawGateGen.emit]
        cases ha1 : finWire m (a1.eval m i) with
        | none => simp
        | some a1w =>
          cases ha2 : finWire m (a2.eval m i) with
          | none => simp
          | some a2w =>
            cases ht1 : finWire m (t1.eval m i) with
            | none => simp
            | some t1w =>
              cases h2 : finWire m (t2.eval m i) with
              | none => simp
              | some w2 =>
                by_cases hct : a1w ≠ t1w ∧ a2w ≠ t1w
                · have ⟨hne1, hne2⟩ : w2 ≠ a1w ∧ w2 ≠ a2w := by
                    rcases h with rfl | ⟨hn1, hn2⟩
                    · rw [finWire_eq_of_expr_eq h2 ht1 rfl]
                      exact ⟨Ne.symm hct.1, Ne.symm hct.2⟩
                    · exact ⟨finWire_ne_of_eval_ne h2 ha1 (wireExprNeq_sound hn1 m i),
                        finWire_ne_of_eval_ne h2 ha2 (wireExprNeq_sound hn2 m i)⟩
                  simp only [dite_eq_left_of_eq_true (eq_true hct), List.cons_append, List.nil_append, evalQGates,
                    List.foldl_cons, List.foldl_nil]
                  exact applyQGate_x_toffoli_comm w2 a1w a2w t1w hct.1 hct.2 hne1 hne2 st
                · simp [hct]
      | h w2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte, wireNotIn,
          RawGateGen.wires, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
        simp only [RawGateGen.emit]
        cases ha1 : finWire m (a1.eval m i) with
        | none => simp
        | some a1w =>
          cases ha2 : finWire m (a2.eval m i) with
          | none => simp
          | some a2w =>
            cases ht1 : finWire m (t1.eval m i) with
            | none => simp
            | some t1w =>
              cases h2 : finWire m (w2.eval m i) with
              | none => simp
              | some w2' =>
                by_cases hct : a1w ≠ t1w ∧ a2w ≠ t1w
                · have hne1 : w2' ≠ a1w := finWire_ne_of_eval_ne h2 ha1 (wireExprNeq_sound h.1 m i)
                  have hne2 : w2' ≠ a2w := finWire_ne_of_eval_ne h2 ha2 (wireExprNeq_sound h.2.1 m i)
                  have hne3 : w2' ≠ t1w := finWire_ne_of_eval_ne h2 ht1 (wireExprNeq_sound h.2.2 m i)
                  simp only [dite_eq_left_of_eq_true (eq_true hct), List.cons_append, List.nil_append, evalQGates,
                    List.foldl_cons, List.foldl_nil]
                  exact applyQGate_h_toffoli_comm w2' a1w a2w t1w hct.1 hct.2 hne1 hne2 hne3 st
                · simp [hct]
      | cnot c2 t2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          Bool.or_eq_true, beq_iff_eq] at h
        simp only [RawGateGen.emit]
        cases ha1 : finWire m (a1.eval m i) with
        | none => simp
        | some a1w =>
          cases ha2 : finWire m (a2.eval m i) with
          | none => simp
          | some a2w =>
            cases ht1 : finWire m (t1.eval m i) with
            | none => simp
            | some t1w =>
              cases hc2 : finWire m (c2.eval m i) with
              | none => simp
              | some c2w =>
                cases ht2 : finWire m (t2.eval m i) with
                | none => simp
                | some t2w =>
                  by_cases hct1 : a1w ≠ t1w ∧ a2w ≠ t1w
                  · by_cases hct2 : c2w ≠ t2w
                    · have ⟨ht2a1, ht2a2⟩ : t2w ≠ a1w ∧ t2w ≠ a2w := by
                        rcases h.1 with rfl | ⟨hn1, hn2⟩
                        · rw [finWire_eq_of_expr_eq ht2 ht1 rfl]
                          exact ⟨Ne.symm hct1.1, Ne.symm hct1.2⟩
                        · exact ⟨finWire_ne_of_eval_ne ht2 ha1 (wireExprNeq_sound hn1 m i),
                            finWire_ne_of_eval_ne ht2 ha2 (wireExprNeq_sound hn2 m i)⟩
                      have ht1c2 : t1w ≠ c2w := by
                        rcases h.2 with rfl | hneq
                        · rw [finWire_eq_of_expr_eq ht1 ht2 rfl]; exact Ne.symm hct2
                        · exact finWire_ne_of_eval_ne ht1 hc2 (wireExprNeq_sound hneq m i)
                      simp only [dite_eq_left_of_eq_true (eq_true hct1), dite_eq_left_of_eq_true (eq_true hct2),
                        List.cons_append, List.nil_append, evalQGates, List.foldl_cons, List.foldl_nil]
                      exact applyQGate_cnot_toffoli_comm c2w t2w a1w a2w t1w hct2 hct1.1 hct1.2
                        ht2a1 ht2a2 ht1c2 st
                    · simp [hct1, hct2]
                  · simp [hct1]
      | toffoli b1 b2 t2 =>
        simp only [gatesCommute, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          Bool.or_eq_true, beq_iff_eq] at h
        simp only [RawGateGen.emit]
        cases ha1 : finWire m (a1.eval m i) with
        | none => simp
        | some a1w =>
          cases ha2 : finWire m (a2.eval m i) with
          | none => simp
          | some a2w =>
            cases ht1 : finWire m (t1.eval m i) with
            | none => simp
            | some t1w =>
              cases hb1 : finWire m (b1.eval m i) with
              | none => simp
              | some b1w =>
                cases hb2 : finWire m (b2.eval m i) with
                | none => simp
                | some b2w =>
                  cases ht2 : finWire m (t2.eval m i) with
                  | none => simp
                  | some t2w =>
                    by_cases hct1 : a1w ≠ t1w ∧ a2w ≠ t1w
                    · by_cases hct2 : b1w ≠ t2w ∧ b2w ≠ t2w
                      · have ⟨ht1b1, ht1b2⟩ : t1w ≠ b1w ∧ t1w ≠ b2w := by
                          rcases h.1 with rfl | ⟨hn1, hn2⟩
                          · rw [finWire_eq_of_expr_eq ht1 ht2 rfl]
                            exact ⟨Ne.symm hct2.1, Ne.symm hct2.2⟩
                          · exact ⟨finWire_ne_of_eval_ne ht1 hb1 (wireExprNeq_sound hn1 m i),
                              finWire_ne_of_eval_ne ht1 hb2 (wireExprNeq_sound hn2 m i)⟩
                        have ⟨ht2a1, ht2a2⟩ : t2w ≠ a1w ∧ t2w ≠ a2w := by
                          rcases h.2 with rfl | ⟨hn1, hn2⟩
                          · rw [finWire_eq_of_expr_eq ht2 ht1 rfl]
                            exact ⟨Ne.symm hct1.1, Ne.symm hct1.2⟩
                          · exact ⟨finWire_ne_of_eval_ne ht2 ha1 (wireExprNeq_sound hn1 m i),
                              finWire_ne_of_eval_ne ht2 ha2 (wireExprNeq_sound hn2 m i)⟩
                        simp only [dite_eq_left_of_eq_true (eq_true hct1), dite_eq_left_of_eq_true (eq_true hct2),
                          List.cons_append, List.nil_append, evalQGates, List.foldl_cons, List.foldl_nil]
                        exact (applyQGate_toffoli_toffoli_comm a1w a2w t1w b1w b2w t2w
                          hct1.1 hct1.2 hct2.1 hct2.2 ht1b1 ht1b2 ht2a1 ht2a2 st).symm
                      · simp [hct1, hct2]
                    · simp [hct1]

/-! ## 4. Semantic preservation of `commNormalizeGenFam` -/

theorem cancelFromStack_eval {m : Nat} (i : Nat) (g : RawGateGen)
    (acc acc' : List RawGateGen) (h : cancelFromStack g acc = some acc') :
    ∃ k : Nat, ∀ st : QState m,
      evalQGates ((acc.reverse ++ [g]).flatMap (RawGateGen.emit (m := m) i)) st =
        scalePow2 k (evalQGates (acc'.reverse.flatMap (RawGateGen.emit (m := m) i)) st) := by
  induction acc generalizing acc' with
  | nil => simp [cancelFromStack] at h
  | cons a rest ih =>
    simp only [cancelFromStack] at h
    by_cases hga : g == a
    · simp only [hga, ↓reduceIte, Option.some.injEq] at h
      subst h
      have heq : g = a := eq_of_beq hga
      subst heq
      obtain ⟨k0, hk0⟩ := emit_self_cancel (m := m) i g
      refine ⟨k0, fun st => ?_⟩
      have hlist : (g :: rest).reverse ++ [g] = rest.reverse ++ [g, g] := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hlist, List.flatMap_append, evalQGates_append_comm]
      have hgg : ([g, g] : List RawGateGen).flatMap (RawGateGen.emit (m := m) i) =
          g.emit (m := m) i ++ g.emit (m := m) i := by simp
      rw [hgg, hk0]
    · simp only [hga, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcomm : gatesCommute g a
      · simp only [hcomm, ↓reduceIte] at h
        cases hrec : cancelFromStack g rest with
        | none => simp [hrec] at h
        | some rest' =>
          simp only [hrec, Option.some.injEq] at h
          subst h
          obtain ⟨k, hk⟩ := ih rest' hrec
          refine ⟨k, fun st => ?_⟩
          have hcomm' : gatesCommute a g = true := by rw [gatesCommute_symm]; exact hcomm
          have h1 : (a :: rest).reverse ++ [g] = rest.reverse ++ [a, g] := by
            simp [List.reverse_cons, List.append_assoc]
          have h2 : (a :: rest').reverse = rest'.reverse ++ [a] := by
            simp [List.reverse_cons]
          rw [h1, h2, List.flatMap_append, List.flatMap_append,
            evalQGates_append_comm, evalQGates_append_comm]
          have hag : ([a, g] : List RawGateGen).flatMap (RawGateGen.emit (m := m) i) =
              a.emit (m := m) i ++ g.emit (m := m) i := by simp
          have hga' : ([g, a] : List RawGateGen).flatMap (RawGateGen.emit (m := m) i) =
              g.emit (m := m) i ++ a.emit (m := m) i := by simp
          rw [hag, emit_comm i hcomm', ← hga']
          have hsplit : ([g, a] : List RawGateGen).flatMap (RawGateGen.emit (m := m) i) =
              ([g] : List RawGateGen).flatMap (RawGateGen.emit (m := m) i) ++
                ([a] : List RawGateGen).flatMap (RawGateGen.emit (m := m) i) := by simp
          rw [hsplit, evalQGates_append_comm]
          have hinner : evalQGates (([g] : List RawGateGen).flatMap (RawGateGen.emit (m := m) i))
              (evalQGates (rest.reverse.flatMap (RawGateGen.emit (m := m) i)) st) =
              evalQGates ((rest.reverse ++ [g]).flatMap (RawGateGen.emit (m := m) i)) st := by
            rw [List.flatMap_append, evalQGates_append_comm]
          rw [hinner, hk, evalQGates_scalePow2]
      · simp [hcomm] at h

theorem commCancelStep_eval {m : Nat} (i : Nat) (gs acc : List RawGateGen) :
    ∃ k : Nat, ∀ st : QState m,
      evalQGates ((acc.reverse ++ gs).flatMap (RawGateGen.emit (m := m) i)) st =
        scalePow2 k (evalQGates ((commCancelStep acc gs).flatMap (RawGateGen.emit (m := m) i)) st) := by
  induction gs generalizing acc with
  | nil =>
    refine ⟨0, fun st => ?_⟩
    simp only [List.append_nil, commCancelStep, scalePow2_zero]
  | cons g gs ih =>
    simp only [commCancelStep]
    cases hcan : cancelFromStack g acc with
    | some acc' =>
      obtain ⟨k0, hk0⟩ := cancelFromStack_eval (m := m) i g acc acc' hcan
      obtain ⟨k1, hk1⟩ := ih acc'
      refine ⟨k0 + k1, fun st => ?_⟩
      have hlist : acc.reverse ++ g :: gs = (acc.reverse ++ [g]) ++ gs := by
        simp [List.append_assoc]
      rw [hlist, List.flatMap_append, evalQGates_append_comm, hk0, evalQGates_scalePow2,
        ← evalQGates_append_comm, ← List.flatMap_append, hk1, scalePow2_add]
    | none =>
      have hlist : acc.reverse ++ g :: gs = (g :: acc).reverse ++ gs := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hlist]
      exact ih (g :: acc)

theorem commCancel_eval {m : Nat} (i : Nat) (body : List RawGateGen) :
    ∃ k : Nat, ∀ st : QState m,
      evalQGates (body.flatMap (RawGateGen.emit (m := m) i)) st =
        scalePow2 k (evalQGates ((commCancel body).flatMap (RawGateGen.emit (m := m) i)) st) := by
  simpa [commCancel] using commCancelStep_eval (m := m) i body []

private theorem evalQGates_flatMap_scalePow2_comm {α : Type} {m : Nat}
    (f g : α → List (QGate m))
    (hfg : ∀ a, ∃ k : Nat, ∀ st : QState m, evalQGates (f a) st = scalePow2 k (evalQGates (g a) st))
    (xs : List α) :
    ∃ k : Nat, ∀ st : QState m,
      evalQGates (xs.flatMap f) st = scalePow2 k (evalQGates (xs.flatMap g) st) := by
  induction xs with
  | nil =>
    exact ⟨0, fun st => (scalePow2_zero st).symm⟩
  | cons x xs ih =>
    obtain ⟨k1, hk1⟩ := hfg x
    obtain ⟨k2, hk2⟩ := ih
    refine ⟨k1 + k2, fun st => ?_⟩
    simp only [List.flatMap_cons, evalQGates_append_comm]
    rw [hk1, evalQGates_scalePow2, hk2, scalePow2_add]

theorem commNormalizeGenBlock_eval {m : Nat} (n : Nat) (b : GenBlock) :
    ∃ k : Nat, ∀ st : QState m,
      evalQGates (b.emit (m := m) n) st =
        scalePow2 k (evalQGates ((commNormalizeGenBlock b).emit (m := m) n) st) := by
  cases b with
  | matchgateLoop iters ops =>
    exact ⟨0, fun st => (scalePow2_zero _).symm⟩
  | symSeq ops =>
    exact ⟨0, fun st => (scalePow2_zero _).symm⟩
  | excSeq ops =>
    exact ⟨0, fun st => (scalePow2_zero _).symm⟩
  | windowedLoop iters stride window body =>
    simp only [commNormalizeGenBlock, GenBlock.emit]
    exact evalQGates_flatMap_scalePow2_comm
      (fun i => body.flatMap (RawGateGen.emit (m := m) i))
      (fun i => (commCancel body).flatMap (RawGateGen.emit (m := m) i))
      (fun i => commCancel_eval i body)
      (List.range (iters.eval n))
  | rawLoop iters body =>
    simp only [commNormalizeGenBlock, GenBlock.emit]
    exact evalQGates_flatMap_scalePow2_comm
      (fun i => body.flatMap (RawGateGen.emit (m := m) i))
      (fun i => (commCancel body).flatMap (RawGateGen.emit (m := m) i))
      (fun i => commCancel_eval i body)
      (List.range (iters.eval n))
  | stabSplitLoop iters splitWires body =>
    simp only [commNormalizeGenBlock, GenBlock.emit]
    obtain ⟨k, hk⟩ := evalQGates_flatMap_scalePow2_comm
      (fun i => body.flatMap (RawGateGen.emit (m := m) i))
      (fun i => (commCancel body).flatMap (RawGateGen.emit (m := m) i))
      (fun i => commCancel_eval i body)
      (List.range (iters.eval n))
    refine ⟨k, fun st => ?_⟩
    rw [evalQGates_append_comm, evalQGates_append_comm]
    exact hk _

theorem commNormalizeGenFam_runQuantum (d : GenFam) (n : Nat) :
    ∃ k : Nat, ∀ x : Bits n,
      runQuantum (d.eval n) x = scalePow2 k (runQuantum ((commNormalizeGenFam d).eval n) x) := by
  obtain ⟨k, hk⟩ := evalQGates_flatMap_scalePow2_comm
    (fun b => GenBlock.emit (m := n + d.actualAncillas n) n b)
    (fun b => GenBlock.emit (m := n + d.actualAncillas n) n (commNormalizeGenBlock b))
    (fun b => commNormalizeGenBlock_eval n b)
    d.blocks
  refine ⟨k, fun x => ?_⟩
  show evalQGates (d.blocks.flatMap (GenBlock.emit (m := n + d.actualAncillas n) n))
      (basisState (x.padZeros (d.actualAncillas n))) =
    scalePow2 k (evalQGates ((d.blocks.map commNormalizeGenBlock).flatMap
      (GenBlock.emit (m := n + d.actualAncillas n) n))
      (basisState (x.padZeros (d.actualAncillas n))))
  rw [List.flatMap_map]
  exact hk _

/-- **PROVED:** `commNormalizeGenFam` preserves the induced language of every `GenFam`
    on every input `x`. -/
theorem commNormalizeGenFam_inducedLang_iff (d : GenFam) (x : List Bool) :
    (commNormalizeGenFam d).inducedLang x ↔ d.inducedLang x := by
  change accepts (runQuantum ((commNormalizeGenFam d).eval x.length) (Bits.ofList x))
      ((commNormalizeGenFam d).eval x.length).output ↔
    accepts (runQuantum (d.eval x.length) (Bits.ofList x))
      (d.eval x.length).output
  obtain ⟨k, hk⟩ := commNormalizeGenFam_runQuantum d x.length
  have hrun := hk (Bits.ofList x)
  have hout : ((commNormalizeGenFam d).eval x.length).output = (d.eval x.length).output := rfl
  rw [hout, hrun]
  exact (accepts_scalePow2 k
    (runQuantum ((commNormalizeGenFam d).eval x.length) (Bits.ofList x))
    (d.eval x.length).output).symm

/-! ## 5. `commNormCDPS` and `commUnionCDPS` -/

/-- `maxCDPS` preceded by the commutation-aware gate-cancellation normalizer. -/
def commNormCDPS : CDPS where
  decide := fun d => maxCDPS.decide (commNormalizeGenFam d)
  fragment := fun d => maxCDPS.fragment (commNormalizeGenFam d)
  threshold := (2, 3)
  decide_iff_fragment := fun d => maxCDPS.decide_iff_fragment (commNormalizeGenFam d)
  sound := fun d h =>
    uniformP_of_iff (maxCDPS.sound (commNormalizeGenFam d) h) (commNormalizeGenFam_inducedLang_iff d)
  bothWays := fun d hd => by
    have hdec : maxCDPS.decide (commNormalizeGenFam d) = true :=
      (maxCDPS.decide_iff_fragment (commNormalizeGenFam d)).2 hd
    exact ⟨fun h => uniformP_of_iff (maxCDPS.sound (commNormalizeGenFam d) h)
      (commNormalizeGenFam_inducedLang_iff d), fun _ => hdec⟩
  threshold_eq := rfl

theorem commNormCDPS_sound (d : GenFam) (h : commNormCDPS.decide d = true) :
    UniformP d.inducedLang :=
  commNormCDPS.sound d h

theorem commNormCDPS_decides_uniformP_both_ways (d : GenFam) (hd : commNormCDPS.fragment d) :
    commNormCDPS.decide d = true ↔ UniformP d.inducedLang :=
  commNormCDPS.bothWays d hd

/-- Conservative union of `normUnionCDPS` and `commNormCDPS`. -/
def commUnionCDPS : CDPS :=
  CDPS.union normUnionCDPS commNormCDPS

theorem commUnionCDPS_sound (d : GenFam) (h : commUnionCDPS.decide d = true) :
    UniformP d.inducedLang :=
  commUnionCDPS.sound d h

theorem commUnionCDPS_decides_uniformP_both_ways (d : GenFam) (hd : commUnionCDPS.fragment d) :
    commUnionCDPS.decide d = true ↔ UniformP d.inducedLang :=
  commUnionCDPS.bothWays d hd

/-- `commUnionCDPS` conservatively extends `normUnionCDPS`. -/
theorem commUnion_extends_normUnion (d : GenFam) (h : normUnionCDPS.decide d = true) :
    commUnionCDPS.decide d = true := by
  simp [commUnionCDPS, CDPS.union, h]

/-! ## 6. Payoff: `commutingRejectWitness` is now accepted, proving strictness -/

/-- `commNormalizeGenFam` strips the commuting-separated pairs of `commutingRejectWitness`
    and yields `parityCleanFam` by `rfl`. -/
theorem commNormalizeGenFam_commutingRejectWitness :
    commNormalizeGenFam commutingRejectWitness = parityCleanFam := rfl

/-- `commNormCDPS` accepts `commutingRejectWitness` by `rfl`. -/
theorem commNormCDPS_accepts_commutingRejectWitness :
    commNormCDPS.decide commutingRejectWitness = true := rfl

/-- `commUnionCDPS` accepts `commutingRejectWitness` by `rfl`. -/
theorem commUnionCDPS_accepts_commutingRejectWitness :
    commUnionCDPS.decide commutingRejectWitness = true := rfl

/-- **PROVED:** `commUnionCDPS` strictly extends `normUnionCDPS`, witnessed by
    `commutingRejectWitness`. -/
theorem commUnionCDPS_strictly_extends_normUnionCDPS :
    (∀ d : GenFam, normUnionCDPS.decide d = true → commUnionCDPS.decide d = true) ∧
      (∃ d : GenFam, normUnionCDPS.decide d = false ∧ commUnionCDPS.decide d = true) :=
  ⟨commUnion_extends_normUnion,
    ⟨commutingRejectWitness, normUnionCDPS_rejects_commutingRejectWitness,
      commUnionCDPS_accepts_commutingRejectWitness⟩⟩

/-! ## 7. Honest next horizon: non-commuting conjugation escapes `commUnionCDPS` -/

private def conjBody : List RawGateGen := [
  .cnot (.loopPlus 3) (.const 0),
  .h (.const 0),
  .cnot (.const 0) (.const 1),
  .x (.const 0),
  .cnot (.const 0) (.const 1),
  .x (.const 0),
  .x (.const 1),
  .h (.const 0),
  .toffoli (.const 1) (.const 2) (.const 0),
  .x (.const 1),
  .toffoli (.const 1) (.const 2) (.const 0),
  .x (.const 1),
  .cnot (.const 2) (.const 0)
]

/-- Nontrivial `UniformP` witness (exact `n`-bit parity) that escapes `commUnionCDPS`:
    the `H 0` pair is separated by the non-commuting identity `CNOT 0 1; X 0; CNOT 0 1; X 0; X 1`,
    and the `Toffoli 1 2 0` pair is separated by `X 1` (which hits a control wire) and cancelled
    by `CNOT 2 0`. Neither `cancelPairs` nor `commCancel` can remove a single gate. -/
def conjRejectWitness : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 3 }
  outputExpr := .const 0
  globalWires := []
  blocks := [
    .rawLoop { coeff := 1, degree := 1, minConst := 0 } conjBody
  ]
}

/-- `normalizeGenFam` leaves `conjRejectWitness` completely unchanged. -/
theorem normalizeGenFam_conjRejectWitness :
    normalizeGenFam conjRejectWitness = conjRejectWitness := rfl

/-- `commNormalizeGenFam` leaves `conjRejectWitness` completely unchanged. -/
theorem commNormalizeGenFam_conjRejectWitness :
    commNormalizeGenFam conjRejectWitness = conjRejectWitness := rfl

/-- `commUnionCDPS` rejects `conjRejectWitness`. -/
theorem commUnionCDPS_rejects_conjRejectWitness :
    commUnionCDPS.decide conjRejectWitness = false := rfl

/-- `CNOT c t; X c; CNOT c t; X c; X t = I`. -/
private theorem cnot_x_conj_id {m : Nat} (c t : Fin m) (hct : c ≠ t) (st : QState m) :
    applyQGate (.x t) (applyQGate (.x c) (applyQGate (.cnot c t hct)
      (applyQGate (.x c) (applyQGate (.cnot c t hct) st)))) = st := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have hgt : (bs.flip t).get c = bs.get c := bits_get_flip_ne bs (Ne.symm hct)
    have hgc : ((bs.flip t).flip c).get c = !bs.get c := by
      rw [bits_get_flip_self, hgt]
    have hgtc : (((bs.flip t).flip c).flip t).get c = !bs.get c := by
      rw [bits_get_flip_ne _ (Ne.symm hct), hgc]
    have hgcc : ((((bs.flip t).flip c).flip t).flip c).get c = bs.get c := by
      rw [bits_get_flip_self, hgtc, Bool.not_not]
    have hgc2 : (((bs.flip t).flip c).flip c).get c = bs.get c := by
      rw [bits_flip_flip, hgt]
    cases hc : bs.get c
    · simp only [hgc, hgcc, hc, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      rw [bits_flip_flip_comm (bs.flip t) c t, bits_flip_flip, bits_flip_flip]
    · simp only [hgc, hgc2, hc, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      rw [bits_flip_flip, bits_flip_flip]

/-- `Toffoli c1 c2 t; X c1; Toffoli c1 c2 t; X c1; CNOT c2 t = I`. -/
private theorem toffoli_x_conj_id {m : Nat} (c1 c2 t : Fin m)
    (h1 : c1 ≠ t) (h2 : c2 ≠ t) (h12 : c1 ≠ c2) (st : QState m) :
    applyQGate (.cnot c2 t h2) (applyQGate (.x c1) (applyQGate (.toffoli c1 c2 t h1 h2)
      (applyQGate (.x c1) (applyQGate (.toffoli c1 c2 t h1 h2) st)))) = st := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have h2c1 : (bs.flip c1).get c2 = bs.get c2 := bits_get_flip_ne bs h12
    cases hc2 : bs.get c2
    · simp [hc2, h2c1, bits_flip_flip]
    · cases hc1 : bs.get c1
      · simp only [hc2, ↓reduceIte, bits_get_flip_self, bits_get_flip_ne _ h12,
          bits_get_flip_ne _ (Ne.symm h1), bits_get_flip_ne _ (Ne.symm h2),
          hc1, Bool.not_false, Bool.not_true, Bool.and_self, Bool.false_and,
          Bool.false_eq_true]
        rw [bits_flip_flip_comm (bs.flip t) c1 t, bits_flip_flip, bits_flip_flip]
      · simp [hc2, hc1, bits_get_flip_self, bits_get_flip_ne _ h12,
          bits_get_flip_ne _ (Ne.symm h1), bits_get_flip_ne _ (Ne.symm h2), bits_flip_flip]

private def cleanParityBodyComm : List RawGateGen := [.cnot (.loopPlus 3) (.const 0)]

private theorem conjBody_eval {m : Nat} (hm : 3 ≤ m) (i : Nat) (st : QState m) :
    evalQGates (conjBody.flatMap (RawGateGen.emit (m := m) i)) st =
      scalePow2 1 (evalQGates (cleanParityBodyComm.flatMap (RawGateGen.emit (m := m) i)) st) := by
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  have h2 : 2 < m := by omega
  have hfw0 : finWire m 0 = some ⟨0, h0⟩ := by simp [finWire, h0]
  have hfw1 : finWire m 1 = some ⟨1, h1⟩ := by simp [finWire, h1]
  have hfw2 : finWire m 2 = some ⟨2, h2⟩ := by simp [finWire, h2]
  have h01 : (⟨0, h0⟩ : Fin m) ≠ ⟨1, h1⟩ := by intro h; cases h
  have h10 : (⟨1, h1⟩ : Fin m) ≠ ⟨0, h0⟩ := by intro h; cases h
  have h20 : (⟨2, h2⟩ : Fin m) ≠ ⟨0, h0⟩ := by intro h; cases h
  have h12 : (⟨1, h1⟩ : Fin m) ≠ ⟨2, h2⟩ := by intro h; cases h
  have hneT : (⟨1, h1⟩ : Fin m) ≠ ⟨0, h0⟩ ∧ (⟨2, h2⟩ : Fin m) ≠ ⟨0, h0⟩ := ⟨h10, h20⟩
  simp only [conjBody, cleanParityBodyComm, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [evalQGates_append_comm]
  set st1 := evalQGates (RawGateGen.emit (m := m) i (.cnot (.loopPlus 3) (.const 0))) st
  simp only [RawGateGen.emit, WireExpr.eval, hfw0, hfw1, hfw2]
  simp only [dite_eq_left_of_eq_true (eq_true h01), dite_eq_left_of_eq_true (eq_true hneT),
    dite_eq_left_of_eq_true (eq_true h20), List.cons_append, List.nil_append, evalQGates,
    List.foldl_cons, List.foldl_nil]
  rw [cnot_x_conj_id ⟨0, h0⟩ ⟨1, h1⟩ h01 (applyQGate (.h ⟨0, h0⟩) st1)]
  rw [applyQGate_h_h ⟨0, h0⟩ st1]
  rw [applyQGate_scalePow2, applyQGate_scalePow2, applyQGate_scalePow2,
    applyQGate_scalePow2, applyQGate_scalePow2]
  rw [toffoli_x_conj_id ⟨1, h1⟩ ⟨2, h2⟩ ⟨0, h0⟩ h10 h20 h12 st1]

private theorem conjLoop_eval {m : Nat} (hm : 3 ≤ m) (is : List Nat) (st : QState m) :
    evalQGates (is.flatMap fun i => conjBody.flatMap (RawGateGen.emit (m := m) i)) st =
      scalePow2 is.length
        (evalQGates (is.flatMap fun i => cleanParityBodyComm.flatMap (RawGateGen.emit (m := m) i)) st) := by
  induction is generalizing st with
  | nil => simp [evalQGates, scalePow2_zero]
  | cons i rest ih =>
    simp only [List.flatMap_cons, List.length_cons]
    rw [evalQGates_append_comm, evalQGates_append_comm, conjBody_eval hm i st,
      evalQGates_scalePow2, ih, scalePow2_add, Nat.add_comm 1 rest.length]

private theorem conjRejectWitness_anc (n : Nat) :
    conjRejectWitness.actualAncillas n = 3 := by
  simp [GenFam.actualAncillas, conjRejectWitness, PolySpec.eval]

private theorem parityCleanFam_anc_comm (n : Nat) :
    parityCleanFam.actualAncillas n = 3 := by
  simp [GenFam.actualAncillas, parityCleanFam, PolySpec.eval]

theorem conjRejectWitness_runQuantum (n : Nat) (x : Bits n) :
    runQuantum (conjRejectWitness.eval n) x =
      scalePow2 (n + 1) (runQuantum (parityCleanFam.eval n) x) := by
  have hm : 3 ≤ n + conjRejectWitness.actualAncillas n := by
    rw [conjRejectWitness_anc]; omega
  have hgs : (conjRejectWitness.eval n).gates =
      ((List.range (n + 1)).flatMap fun i =>
        conjBody.flatMap (RawGateGen.emit (m := n + conjRejectWitness.actualAncillas n) i)) := by
    simp [GenFam.eval, conjRejectWitness, GenBlock.emit, PolySpec.eval, conjBody]
  have hgc : (parityCleanFam.eval n).gates =
      ((List.range (n + 1)).flatMap fun i =>
        cleanParityBodyComm.flatMap (RawGateGen.emit (m := n + parityCleanFam.actualAncillas n) i)) := by
    simp [GenFam.eval, parityCleanFam, GenBlock.emit, PolySpec.eval, cleanParityBodyComm]
  show evalQGates (conjRejectWitness.eval n).gates
      (basisState (x.padZeros (conjRejectWitness.actualAncillas n))) =
    scalePow2 (n + 1) (evalQGates (parityCleanFam.eval n).gates
      (basisState (x.padZeros (parityCleanFam.actualAncillas n))))
  rw [hgs, hgc]
  have h := conjLoop_eval hm (List.range (n + 1))
    (basisState (x.padZeros (conjRejectWitness.actualAncillas n)))
  rw [List.length_range] at h
  exact h

/-- `conjRejectWitness` and `parityCleanFam` induce the exact same language. -/
theorem conjRejectWitness_inducedLang_iff_clean (x : List Bool) :
    conjRejectWitness.inducedLang x ↔ parityCleanFam.inducedLang x := by
  change accepts (runQuantum (conjRejectWitness.eval x.length) (Bits.ofList x))
      (conjRejectWitness.eval x.length).output ↔
    accepts (runQuantum (parityCleanFam.eval x.length) (Bits.ofList x))
      (parityCleanFam.eval x.length).output
  have hout : (conjRejectWitness.eval x.length).output =
      (parityCleanFam.eval x.length).output := rfl
  rw [hout, conjRejectWitness_runQuantum]
  exact accepts_scalePow2 (x.length + 1)
    (runQuantum (parityCleanFam.eval x.length) (Bits.ofList x))
    (parityCleanFam.eval x.length).output

/-- **PROVED:** `conjRejectWitness` computes exact `n`-bit parity. -/
theorem conjRejectWitness_inducedLang_iff_parity (x : List Bool) :
    conjRejectWitness.inducedLang x ↔ x.foldl xor false = true :=
  (conjRejectWitness_inducedLang_iff_clean x).trans
    (parityCleanFam_inducedLang_iff_parity x)

/-- **PROVED:** `conjRejectWitness.inducedLang` is in `UniformP`. -/
theorem conjRejectWitness_in_uniformP : UniformP conjRejectWitness.inducedLang := by
  apply uniformP_of_iff
    (hFree_inducedLang_in_uniformP parityCleanFam hFreeCDPS_accepts_parityCleanFam)
  intro x
  exact (conjRejectWitness_inducedLang_iff_clean x).symm

/-- For every length `n ≥ 1`, `conjRejectWitness` accepts at least one input and rejects at least one. -/
theorem conjRejectWitness_nontrivial_at_length (n : Nat) (hn : 1 ≤ n) :
    ∃ x y : List Bool, x.length = n ∧ y.length = n ∧
      conjRejectWitness.inducedLang x ∧ ¬ conjRejectWitness.inducedLang y := by
  obtain ⟨x, y, hx, hy, hax, hny⟩ := strongRejectWitness_nontrivial_at_length n hn
  refine ⟨x, y, hx, hy, ?_, ?_⟩
  · rw [conjRejectWitness_inducedLang_iff_clean, ← strongRejectWitness_inducedLang_iff_clean]
    exact hax
  · rw [conjRejectWitness_inducedLang_iff_clean, ← strongRejectWitness_inducedLang_iff_clean]
    exact hny

/-- `conjRejectWitness.inducedLang` is neither empty nor total. -/
theorem conjRejectWitness_nontrivial :
    (∃ x, conjRejectWitness.inducedLang x) ∧ (∃ y, ¬ conjRejectWitness.inducedLang y) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := strongRejectWitness_nontrivial
  refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩
  · rw [conjRejectWitness_inducedLang_iff_clean, ← strongRejectWitness_inducedLang_iff_clean]
    exact hx
  · rw [conjRejectWitness_inducedLang_iff_clean, ← strongRejectWitness_inducedLang_iff_clean]
    exact hy

/-- **PROVED:** even after adding the commutation-aware cancellation normalizer, the forbidden
    inference "reject ⇒ not in `UniformP`" remains false for `commUnionCDPS`, witnessed by
    the nontrivial exact-parity family `conjRejectWitness`. -/
theorem not_commUnionCDPS_rejectImpliesNotUniformP :
    ¬ RejectImpliesNotUniformP commUnionCDPS := by
  intro h
  exact h conjRejectWitness commUnionCDPS_rejects_conjRejectWitness
    conjRejectWitness_in_uniformP

#print axioms commNormalizeGenFam_inducedLang_iff
#print axioms commNormCDPS_sound
#print axioms commNormCDPS_decides_uniformP_both_ways
#print axioms commUnionCDPS_sound
#print axioms commUnionCDPS_decides_uniformP_both_ways
#print axioms commUnion_extends_normUnion
#print axioms commUnionCDPS_accepts_commutingRejectWitness
#print axioms commUnionCDPS_strictly_extends_normUnionCDPS
#print axioms conjRejectWitness_in_uniformP
#print axioms conjRejectWitness_inducedLang_iff_parity
#print axioms conjRejectWitness_nontrivial_at_length
#print axioms not_commUnionCDPS_rejectImpliesNotUniformP

end FalsifierDSL
end PvsBQP
