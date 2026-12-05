import SimAcceptGap

/-!
# Log-Hadamard path-sum circuit compiler (correctness and size)

`compile : QuantumCircuit n → ClassicalCircuit n` is an oblivious classical (NAND-XOR) circuit
that computes `simAccept`, i.e. the repo's acceptance test `3 W ≥ 2 · 2^h` with
`W = Σ_{b1,b2 ∈ {0,1}^h} [s(b1) = s(b2) ∧ s(b1)_out] σ(b1) σ(b2)` (`pairWeight`).

* Branch stage (`K = 2^h` regions): copy the input, simulate X/CNOT/Toffoli classically; at the
  `j`-th `H t` with branch bit `b_j`, XOR `wire[t] && b_j` into the region's sign wire, move
  `wire[t]` into a fresh garbage wire and set `wire[t] := b_j`.
* Pair stage (`K²` blocks): equality bits, an AND chain for
  `match = (s(b1) = s(b2)) && s(b1)[out]`, `same = (σ1 = σ2)`, and a one-hot counter of length
  `N = 2K² + 1` (offset `V = K²`) shifted up on `match && same`, down on `match && !same`.
* Output: XOR of the counter cells `i` with `3 (i - V) ≥ 2 · 2^h` (exactly one cell is set).

Deviation from the binary-counter plan: the counter is one-hot, so the pair stage is
`O(K² · (M + K²)) = O(4^h · M + 16^h)` gates instead of `O(4^h (M + h))`. That is still
polynomial under `LogHadamard`, and makes the arithmetic proof a one-cell shift argument.

Headline results (PROVED, core Lean, no `sorry`):
* `LHC.compile_correct : evalClassical (compile c) x = simAccept c x` (every circuit).
* `LHC.compile_size_le`: closed-form ancilla / gate bounds in `4^h`, `n`, `M`, `g`.
* `LHC.compile_size_poly`: polynomial size under polynomial ancillas/gates and `LogHadamard`.
* `LHC.logHCircuitCompiler : LogHCircuitCompiler`.
* `logHadamard_bqp_in_P_nonUniform`: log-Hadamard BQP families decide languages in `P/poly`.

The `uniform` field of `LogHCompiler` (a polynomial-time `MultiTapeDTM` emitting
`encodeClassicalCircuit (compile (f n))`), hence `SimAcceptTMGap`, is PROVED separately in
`LogHUniform.lean` (`LogHUniform.compile_pUniform`, `LogHUniform.simAcceptTMGap`).
-/

namespace PvsBQP
namespace LHC

/-! ## A. Nat-indexed NAND layer and its bridge to `ClassicalGate` -/

abbrev Env := Nat → Bool

def upd (e : Env) (t : Nat) (v : Bool) : Env := fun i => if i = t then v else e i

@[simp] theorem upd_apply (e : Env) (t : Nat) (v : Bool) (i : Nat) :
    upd e t v i = if i = t then v else e i := rfl

/-- `t ^= !(a && b)` on Nat wires. -/
structure NG where
  a : Nat
  b : Nat
  t : Nat

def NG.ok (W : Nat) (g : NG) : Prop := g.a < W ∧ g.b < W ∧ g.t < W ∧ g.a ≠ g.t ∧ g.b ≠ g.t

instance (W : Nat) (g : NG) : Decidable (g.ok W) := by unfold NG.ok; infer_instance

/-- Gates that are not well formed for width `W` are skipped (they are also dropped by the
    bridge to `ClassicalGate`). -/
def NG.eval (W : Nat) (g : NG) (e : Env) : Env :=
  if g.ok W then upd e g.t (e g.t ^^ !(e g.a && e g.b)) else e

def runN (W : Nat) (gs : List NG) (e : Env) : Env := gs.foldl (fun e g => g.eval W e) e

@[simp] theorem runN_nil (W : Nat) (e : Env) : runN W [] e = e := rfl

theorem runN_cons (W : Nat) (g : NG) (gs : List NG) (e : Env) :
    runN W (g :: gs) e = runN W gs (g.eval W e) := rfl

theorem runN_append (W : Nat) (a b : List NG) (e : Env) :
    runN W (a ++ b) e = runN W b (runN W a e) := by
  simp [runN, List.foldl_append]

def NG.cg {W : Nat} (g : NG) (h : g.ok W) : ClassicalGate W :=
  ⟨⟨g.a, h.1⟩, ⟨g.b, h.2.1⟩, ⟨g.t, h.2.2.1⟩,
    fun e => h.2.2.2.1 (congrArg Fin.val e), fun e => h.2.2.2.2 (congrArg Fin.val e)⟩

def NG.toCG (W : Nat) (g : NG) : Option (ClassicalGate W) :=
  if h : g.ok W then some (g.cg h) else none

def envOf {W : Nat} (s : Bits W) : Env := fun i => if h : i < W then s.get ⟨i, h⟩ else false

theorem Bits.get_flip {m : Nat} (s : Bits m) (t i : Fin m) :
    (s.flip t).get i = if i = t then !s.get t else s.get i := by
  unfold Bits.flip
  by_cases h : i = t
  · subst h; simp [Bits.get_set_same]
  · rw [ite_eq_right h, Bits.get_set_ne s (fun e => h e.symm)]

theorem flip_ite_get {W : Nat} (s : Bits W) (c : Bool) (t i : Fin W) :
    ((if c = true then s.flip t else s).flip t).get i = if i = t then (s.get t ^^ !c) else s.get i := by
  cases c
  · simp only [Bool.false_eq_true, ite_false, Bits.get_flip]
    by_cases h : i = t <;> simp [h]
  · simp only [ite_true, Bits.get_flip]
    by_cases h : i = t
    · subst h; simp
    · simp [h]

theorem evalCG_get {W : Nat} (cg : ClassicalGate W) (s : Bits W) (i : Fin W) :
    (evalClassicalGate cg s).get i =
      if i = cg.out then (s.get cg.out ^^ !(s.get cg.in1 && s.get cg.in2)) else s.get i := by
  unfold evalClassicalGate toffoliBit
  exact flip_ite_get s _ cg.out i

theorem envOf_evalCG {W : Nat} (g : NG) (h : g.ok W) (s : Bits W) :
    envOf (evalClassicalGate (g.cg h) s) = g.eval W (envOf s) := by
  funext i
  have ha : g.a < W := h.1
  have hb : g.b < W := h.2.1
  have ht : g.t < W := h.2.2.1
  simp only [NG.eval, ite_eq_left h, upd_apply, envOf]
  by_cases hi : i < W
  · rw [dite_eq_left hi, evalCG_get]
    have e1 : (g.cg h).out = ⟨g.t, ht⟩ := rfl
    have e2 : (g.cg h).in1 = ⟨g.a, ha⟩ := rfl
    have e3 : (g.cg h).in2 = ⟨g.b, hb⟩ := rfl
    rw [e1, e2, e3, dite_eq_left ha, dite_eq_left hb, dite_eq_left ht]
    by_cases hit : i = g.t
    · subst hit; simp
    · have hne : (⟨i, hi⟩ : Fin W) ≠ ⟨g.t, ht⟩ := fun e => hit (congrArg Fin.val e)
      rw [ite_eq_right hne, ite_eq_right hit, dite_eq_left hi]
  · have : i ≠ g.t := fun e => hi (e ▸ ht)
    simp [this, hi]

theorem envOf_bridge {W : Nat} (gs : List NG) (s : Bits W) :
    envOf (evalClassicalGates (gs.filterMap (NG.toCG W)) s) = runN W gs (envOf s) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    by_cases h : g.ok W
    · have e1 : (g :: gs).filterMap (NG.toCG W) = g.cg h :: gs.filterMap (NG.toCG W) := by
        rw [List.filterMap_cons, NG.toCG, dite_eq_left h]
      rw [e1]
      show envOf (evalClassicalGates _ (evalClassicalGate _ s)) = _
      rw [ih, runN_cons, envOf_evalCG g h]
    · have e1 : (g :: gs).filterMap (NG.toCG W) = gs.filterMap (NG.toCG W) := by
        rw [List.filterMap_cons, NG.toCG, dite_eq_right h]
      rw [e1, ih, runN_cons]
      simp [NG.eval, h]

theorem length_filterMap_le {α β : Type} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filterMap_cons]
    cases f a <;> simp <;> omega

theorem Bits.get_padZeros {m : Nat} (x : Bits m) :
    ∀ (k i : Nat) (h : i < m + k),
      (x.padZeros k).get ⟨i, h⟩ = if hi : i < k then false else x.get ⟨i - k, by omega⟩ := by
  intro k
  induction k with
  | zero => intro i h; simp [Bits.padZeros]
  | succ k ih =>
    intro i h
    cases i with
    | zero => show (Bits.cons false (x.padZeros k)).get ⟨0, h⟩ = _; simp; rfl
    | succ i =>
      show (Bits.cons false (x.padZeros k)).get ⟨i + 1, h⟩ = _
      simp only [Bits.get]
      rw [ih i (by omega)]
      by_cases hi : i < k
      · rw [dite_eq_left hi, dite_eq_left (by omega)]
      · rw [dite_eq_right hi, dite_eq_right (by omega)]
        congr 2
        omega

/-! ## B. XOR macros over a zero wire `0`, and a loop-invariant lemma -/

/-- `t ^= 1`. -/
def notG (t : Nat) : List NG := [⟨0, 0, t⟩]
/-- `t ^= a`. -/
def copyG (a t : Nat) : List NG := [⟨a, a, t⟩, ⟨0, 0, t⟩]
/-- `t ^= a && b`. -/
def andG (a b t : Nat) : List NG := [⟨a, b, t⟩, ⟨0, 0, t⟩]

theorem notG_run {W t : Nat} (e : Env) (hz : e 0 = false) (ht : t < W) (h0 : 0 < t) (i : Nat) :
    runN W (notG t) e i = if i = t then !e t else e i := by
  have hok : NG.ok W ⟨0, 0, t⟩ := ⟨by simp; omega, by simp; omega, ht, by simp; omega, by simp; omega⟩
  simp only [notG, runN_cons, runN_nil, NG.eval, ite_eq_left hok, upd_apply, hz]
  by_cases hi : i = t <;> simp [hi]

theorem copyG_run {W a t : Nat} (e : Env) (hz : e 0 = false) (ha : a < W) (ht : t < W)
    (hat : a ≠ t) (h0 : 0 < t) (i : Nat) :
    runN W (copyG a t) e i = if i = t then (e t ^^ e a) else e i := by
  have hok1 : NG.ok W ⟨a, a, t⟩ := ⟨ha, ha, ht, hat, hat⟩
  have hok2 : NG.ok W ⟨0, 0, t⟩ := ⟨by simp; omega, by simp; omega, ht, by simp; omega, by simp; omega⟩
  have h0t : (0 : Nat) ≠ t := by omega
  simp only [copyG, runN_cons, runN_nil, NG.eval, ite_eq_left hok1, ite_eq_left hok2, upd_apply, ite_eq_right h0t, hz]
  by_cases hi : i = t
  · subst hi; cases e i <;> cases e a <;> simp
  · simp [hi]

theorem andG_run {W a b t : Nat} (e : Env) (hz : e 0 = false) (ha : a < W) (hb : b < W)
    (ht : t < W) (hat : a ≠ t) (hbt : b ≠ t) (h0 : 0 < t) (i : Nat) :
    runN W (andG a b t) e i = if i = t then (e t ^^ (e a && e b)) else e i := by
  have hok1 : NG.ok W ⟨a, b, t⟩ := ⟨ha, hb, ht, hat, hbt⟩
  have hok2 : NG.ok W ⟨0, 0, t⟩ := ⟨by simp; omega, by simp; omega, ht, by simp; omega, by simp; omega⟩
  have h0t : (0 : Nat) ≠ t := by omega
  simp only [andG, runN_cons, runN_nil, NG.eval, ite_eq_left hok1, ite_eq_left hok2, upd_apply, ite_eq_right h0t, hz]
  by_cases hi : i = t
  · subst hi; cases e i <;> cases e a <;> cases e b <;> simp
  · simp [hi]

theorem loop_inv {W : Nat} (G : Nat → List NG) (I : Nat → Env → Prop) (K : Nat) (e : Env)
    (h0 : I 0 e) (hs : ∀ k e, k < K → I k e → I (k + 1) (runN W (G k) e)) :
    I K (runN W ((List.range K).flatMap G) e) := by
  induction K with
  | zero => simpa using h0
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, runN_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hs K _ (by omega) (ih (fun k e hk => hs k e (by omega)))

theorem length_flatMap_le {α β : Type} (G : α → List β) (l : List α) (c : Nat)
    (h : ∀ a, (G a).length ≤ c) : (l.flatMap G).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h a
    omega

/-! ## C. Hadamard branches indexed by `k < 2^h` -/

/-- Deterministic run along one Hadamard branch: final basis state and sign bit
    (`true` = negative). At the `j`-th `H t` the branch bit `b_j` is chosen, the sign flips by
    `s_t && b_j`, and wire `t` is set to `b_j`. -/
def branchRun {m : Nat} : List (QGate m) → List Bool → Bits m → Bits m × Bool
  | [], _, s => (s, false)
  | .x t :: gs, bs, s => branchRun gs bs (s.flip t)
  | .cnot c t _ :: gs, bs, s => branchRun gs bs (cnotBit c t s)
  | .toffoli c1 c2 t _ _ :: gs, bs, s => branchRun gs bs (toffoliBit c1 c2 t s)
  | .h t :: gs, bs, s =>
    ((branchRun gs bs.tail (s.set t (bs.headD false))).1,
      (branchRun gs bs.tail (s.set t (bs.headD false))).2 ^^ (s.get t && bs.headD false))

/-- Branch bits of branch number `k` (most significant bit = first Hadamard). -/
def bitsOf : Nat → Nat → List Bool
  | 0, _ => []
  | h + 1, k => if k < 2 ^ h then false :: bitsOf h k else true :: bitsOf h (k - 2 ^ h)

def sig {m : Nat} (r : Bits m × Bool) : Bits m × Int := (r.1, if r.2 then -1 else 1)

/-- **Branch enumeration.** `paths` lists exactly the `2^h` branches `k ↦ branchRun (bitsOf h k)`. -/
theorem paths_eq_branches {m : Nat} (gs : List (QGate m)) :
    ∀ s : Bits m, paths gs s =
      (List.range (2 ^ hCount gs)).map (fun k => sig (branchRun gs (bitsOf (hCount gs) k) s)) := by
  induction gs with
  | nil => intro s; rfl
  | cons g gs ih =>
    intro s
    cases g with
    | x t => exact ih (s.flip t)
    | cnot c t _ => exact ih (cnotBit c t s)
    | toffoli c1 c2 t _ _ => exact ih (toffoliBit c1 c2 t s)
    | h t =>
      show paths gs (s.set t false) ++
          (paths gs (s.set t true)).map (fun p => (p.1, (if s.get t then -1 else 1) * p.2)) =
        (List.range (2 ^ (hCount gs + 1))).map _
      have hc : hCount (QGate.h t :: gs) = hCount gs + 1 := rfl
      rw [hc, ih, ih, Nat.pow_succ, Nat.mul_two, List.range_add, List.map_append, List.map_map,
        List.map_map]
      congr 1
      · apply List.map_congr_left
        intro k hk
        have hk' : k < 2 ^ hCount gs := List.mem_range.mp hk
        simp [sig, branchRun, bitsOf, hk']
      · apply List.map_congr_left
        intro k _
        have hk' : ¬ (2 ^ hCount gs + k < 2 ^ hCount gs) := by omega
        simp only [Function.comp, sig, branchRun, bitsOf, hk', ite_false, List.headD_cons,
          List.tail_cons, Nat.add_sub_cancel_left, Bool.and_true]
        congr 1
        cases s.get t <;> cases (branchRun gs (bitsOf (hCount gs) k) (s.set t true)).2 <;> simp

/-- Signed contribution of an ordered pair of branches to the acceptance weight. -/
def delta {m : Nat} (out : Fin m) (p q : Bits m × Int) : Int :=
  if p.1 = q.1 ∧ p.1.get out = true then p.2 * q.2 else 0

theorem pairWeight_map_range {m : Nat} (K : Nat) (F : Nat → Bits m × Int) (out : Fin m) :
    pairWeight ((List.range K).map F) out =
      ((List.range K).map fun k1 => ((List.range K).map fun k2 => delta out (F k1) (F k2)).sum).sum := by
  simp only [pairWeight, delta, List.map_map]
  rfl


/-! ## D. Branch stage: one branch simulated in its own wire region -/

/-- Gates simulating branch `bs` of `gs` in the region at base `Y`: state wires `Y + q`
    (`q < M`), sign wire `Y + M`, fresh garbage wires `Y + M + 1 + j`, one per Hadamard. -/
def simGates (M Y : Nat) : List (QGate M) → List Bool → Nat → List NG
  | [], _, _ => []
  | .x t :: gs, bs, j => notG (Y + t.val) ++ simGates M Y gs bs j
  | .cnot c t _ :: gs, bs, j => copyG (Y + c.val) (Y + t.val) ++ simGates M Y gs bs j
  | .toffoli c1 c2 t _ _ :: gs, bs, j =>
    andG (Y + c1.val) (Y + c2.val) (Y + t.val) ++ simGates M Y gs bs j
  | .h t :: gs, bs, j =>
    (if bs.headD false then copyG (Y + t.val) (Y + M) else []) ++
      copyG (Y + t.val) (Y + M + 1 + j) ++ copyG (Y + M + 1 + j) (Y + t.val) ++
      (if bs.headD false then notG (Y + t.val) else []) ++ simGates M Y gs bs.tail (j + 1)

theorem simGates_length (M Y : Nat) (gs : List (QGate M)) :
    ∀ bs j, (simGates M Y gs bs j).length ≤ 7 * gs.length := by
  induction gs with
  | nil => intro bs j; simp [simGates]
  | cons g gs ih =>
    intro bs j
    cases g with
    | x t => have := ih bs j; simp only [simGates, notG, List.length_append, List.length_cons,
        List.length_nil]; omega
    | cnot c t _ => have := ih bs j; simp only [simGates, copyG, List.length_append,
        List.length_cons, List.length_nil]; omega
    | toffoli c1 c2 t _ _ => have := ih bs j; simp only [simGates, andG, List.length_append,
        List.length_cons, List.length_nil]; omega
    | h t =>
      have := ih bs.tail (j + 1)
      simp only [simGates, List.length_append, List.length_cons, copyG]
      cases bs.headD false <;> simp [notG] <;> omega

theorem Bits.get_set {m : Nat} (s : Bits m) (t i : Fin m) (v : Bool) :
    (s.set t v).get i = if i = t then v else s.get i := by
  by_cases h : i = t
  · subst h; simp [Bits.get_set_same]
  · rw [ite_eq_right h, Bits.get_set_ne s (fun e => h e.symm)]

theorem fin_ne_of_val {M : Nat} {q : Nat} (hq : q < M) (t : Fin M) (h : q ≠ t.val) :
    (⟨q, hq⟩ : Fin M) ≠ t := fun e => h (congrArg Fin.val e)

/-- **Branch simulation.** -/
theorem simGates_spec (W M Y : Nat) (gs : List (QGate M)) :
    ∀ (bs : List Bool) (s : Bits M) (j : Nat) (e : Env),
      e 0 = false → 0 < Y → Y + M + 1 + j + hCount gs ≤ W →
      (∀ q (hq : q < M), e (Y + q) = s.get ⟨q, hq⟩) →
      (∀ jj, j ≤ jj → jj < j + hCount gs → e (Y + M + 1 + jj) = false) →
      (∀ q (hq : q < M), runN W (simGates M Y gs bs j) e (Y + q) =
          (branchRun gs bs s).1.get ⟨q, hq⟩) ∧
      runN W (simGates M Y gs bs j) e (Y + M) = (e (Y + M) ^^ (branchRun gs bs s).2) ∧
      (∀ i, (i < Y ∨ Y + M + 1 + j + hCount gs ≤ i) → runN W (simGates M Y gs bs j) e i = e i) := by
  induction gs with
  | nil =>
    intro bs s j e _ _ _ hreg _
    refine ⟨fun q hq => hreg q hq, by simp [simGates, branchRun], fun i _ => rfl⟩
  | cons g gs ih =>
    intro bs s j e hz hY hW hreg hgar
    cases g with
    | x t =>
      simp only [hCount] at hW hgar ⊢
      have ht := t.isLt
      simp only [simGates, runN_append]
      have h1 := notG_run (W := W) (t := Y + t.val) e hz (by omega) (by omega)
      generalize runN W (notG (Y + t.val)) e = e1 at h1 ⊢
      obtain ⟨A1, A2, A3⟩ := ih bs (s.flip t) j e1 (by rw [h1, ite_eq_right (by omega)]; exact hz) hY hW
        (fun q hq => by
          rw [h1, hreg q hq, Bits.get_flip]
          by_cases hqt : q = t.val
          · subst hqt; simp [hreg]
          · simp [hqt, fin_ne_of_val hq t hqt])
        (fun jj h1' h2' => by rw [h1]; simp only [ite_eq_right (show Y + M + 1 + jj ≠ Y + t.val by omega)];
                              exact hgar jj h1' h2')
      refine ⟨A1, ?_, fun i hi => ?_⟩
      · rw [A2, h1, ite_eq_right (by omega)]; rfl
      · rw [A3 i hi, h1, ite_eq_right (by omega)]
    | cnot c t hct =>
      simp only [hCount] at hW hgar ⊢
      have ht := t.isLt
      have hcl := c.isLt
      have hne : c.val ≠ t.val := fun e => hct (Fin.ext e)
      simp only [simGates, runN_append]
      have h1 := copyG_run (W := W) e hz (a := Y + c.val) (t := Y + t.val) (by omega) (by omega)
        (by omega) (by omega)
      generalize runN W (copyG (Y + c.val) (Y + t.val)) e = e1 at h1 ⊢
      obtain ⟨A1, A2, A3⟩ := ih bs (cnotBit c t s) j e1 (by rw [h1, ite_eq_right (by omega)]; exact hz) hY hW
        (fun q hq => by
          rw [h1]
          unfold cnotBit
          by_cases hqt : q = t.val
          · subst hqt
            rw [ite_eq_left rfl, hreg _ hcl, hreg _ hq]
            cases hsc : s.get c
            · simp
            · simp [Bits.get_flip]
          · rw [ite_eq_right (show Y + q ≠ Y + t.val by omega), hreg q hq]
            cases hsc : s.get c
            · simp
            · simp [Bits.get_flip, fin_ne_of_val hq t hqt])
        (fun jj h1' h2' => by rw [h1]; simp only [ite_eq_right (show Y + M + 1 + jj ≠ Y + t.val by omega)];
                              exact hgar jj h1' h2')
      refine ⟨A1, ?_, fun i hi => ?_⟩
      · rw [A2, h1, ite_eq_right (by omega)]; rfl
      · rw [A3 i hi, h1, ite_eq_right (by omega)]
    | toffoli c1 c2 t h1' h2' =>
      simp only [hCount] at hW hgar ⊢
      have ht := t.isLt
      have hc1 := c1.isLt
      have hc2 := c2.isLt
      have hne1 : c1.val ≠ t.val := fun e => h1' (Fin.ext e)
      have hne2 : c2.val ≠ t.val := fun e => h2' (Fin.ext e)
      simp only [simGates, runN_append]
      have h1 := andG_run (W := W) e hz (a := Y + c1.val) (b := Y + c2.val) (t := Y + t.val)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      generalize runN W (andG (Y + c1.val) (Y + c2.val) (Y + t.val)) e = e1 at h1 ⊢
      obtain ⟨A1, A2, A3⟩ := ih bs (toffoliBit c1 c2 t s) j e1 (by rw [h1, ite_eq_right (by omega)]; exact hz) hY hW
        (fun q hq => by
          rw [h1]
          unfold toffoliBit
          by_cases hqt : q = t.val
          · subst hqt
            rw [ite_eq_left rfl, hreg _ hc1, hreg _ hc2, hreg _ hq]
            cases hsc : (s.get c1 && s.get c2)
            · simp
            · simp [Bits.get_flip]
          · rw [ite_eq_right (show Y + q ≠ Y + t.val by omega), hreg q hq]
            cases hsc : (s.get c1 && s.get c2)
            · simp
            · simp [Bits.get_flip, fin_ne_of_val hq t hqt])
        (fun jj h1' h2' => by rw [h1]; simp only [ite_eq_right (show Y + M + 1 + jj ≠ Y + t.val by omega)];
                              exact hgar jj h1' h2')
      refine ⟨A1, ?_, fun i hi => ?_⟩
      · rw [A2, h1, ite_eq_right (by omega)]; rfl
      · rw [A3 i hi, h1, ite_eq_right (by omega)]
    | h t =>
      simp only [hCount] at hW hgar ⊢
      have ht := t.isLt
      have hG : e (Y + M + 1 + j) = false := hgar j (by omega) (by omega)
      have hst : e (Y + t.val) = s.get t := hreg t.val ht
      simp only [simGates, runN_append]
      -- common tail after the optional sign update
      have core : ∀ (b : Bool) (e0 : Env), e0 0 = false →
          (∀ q (hq : q < M), e0 (Y + q) = s.get ⟨q, hq⟩) → e0 (Y + M + 1 + j) = false →
          (∀ jj, j + 1 ≤ jj → jj < j + 1 + hCount gs → e0 (Y + M + 1 + jj) = false) →
          let e4 := runN W (if b then notG (Y + t.val) else [])
            (runN W (copyG (Y + M + 1 + j) (Y + t.val)) (runN W (copyG (Y + t.val) (Y + M + 1 + j)) e0))
          (∀ q (hq : q < M), runN W (simGates M Y gs bs.tail (j + 1)) e4 (Y + q) =
              (branchRun gs bs.tail (s.set t b)).1.get ⟨q, hq⟩) ∧
          runN W (simGates M Y gs bs.tail (j + 1)) e4 (Y + M) =
              (e0 (Y + M) ^^ (branchRun gs bs.tail (s.set t b)).2) ∧
          (∀ i, (i < Y ∨ Y + M + 1 + j + (hCount gs + 1) ≤ i) →
              runN W (simGates M Y gs bs.tail (j + 1)) e4 i = e0 i) := by
        intro b e0 hz0 hreg0 hG0 hgar0
        have h1 := copyG_run (W := W) e0 hz0 (a := Y + t.val) (t := Y + M + 1 + j) (by omega)
          (by omega) (by omega) (by omega)
        generalize runN W (copyG (Y + t.val) (Y + M + 1 + j)) e0 = e1 at h1
        have hz1 : e1 0 = false := by rw [h1, ite_eq_right (by omega)]; exact hz0
        have h2 := copyG_run (W := W) e1 hz1 (a := Y + M + 1 + j) (t := Y + t.val) (by omega)
          (by omega) (by omega) (by omega)
        generalize runN W (copyG (Y + M + 1 + j) (Y + t.val)) e1 = e2 at h2
        have hz2 : e2 0 = false := by rw [h2, ite_eq_right (by omega)]; exact hz1
        have h2t : e2 (Y + t.val) = false := by
          rw [h2, ite_eq_left rfl, h1, h1, ite_eq_right (by omega), ite_eq_left rfl, hG0]; simp
        have h3 : ∀ i, runN W (if b then notG (Y + t.val) else []) e2 i =
            if i = Y + t.val then b else e2 i := by
          intro i
          cases b
          · simp only [Bool.false_eq_true, ite_false, runN_nil]
            by_cases hi : i = Y + t.val
            · subst hi; simp [h2t]
            · simp [hi]
          · simp only [ite_true]
            rw [notG_run e2 hz2 (by omega) (by omega)]
            by_cases hi : i = Y + t.val
            · subst hi; simp [h2t]
            · simp [hi]
        generalize runN W (if b then notG (Y + t.val) else []) e2 = e4 at h3
        have hfar : ∀ i, i ≠ Y + t.val → i ≠ Y + M + 1 + j → e4 i = e0 i := by
          intro i hi1 hi2
          rw [h3, ite_eq_right hi1, h2, ite_eq_right hi1, h1, ite_eq_right hi2]
        obtain ⟨A1, A2, A3⟩ := ih bs.tail (s.set t b) (j + 1) e4
          (by rw [hfar 0 (by omega) (by omega)]; exact hz0) hY (by omega)
          (fun q hq => by
            rw [Bits.get_set]
            by_cases hqt : q = t.val
            · subst hqt; rw [h3, ite_eq_left rfl, ite_eq_left rfl]
            · rw [ite_eq_right (fin_ne_of_val hq t hqt), hfar _ (by omega) (by omega), hreg0 q hq])
          (fun jj h1' h2' => by rw [hfar _ (by omega) (by omega)]; exact hgar0 jj h1' h2')
        refine ⟨A1, ?_, fun i hi => ?_⟩
        · rw [A2, hfar _ (by omega) (by omega)]
        · rw [A3 i (by omega), hfar _ (by omega) (by omega)]
      cases hb : bs.headD false
      · simp only [Bool.false_eq_true, ↓reduceIte, runN_nil]
        obtain ⟨A1, A2, A3⟩ := core false e hz hreg hG (fun jj h1' h2' => hgar jj (by omega) (by omega))
        simp only [Bool.false_eq_true, ↓reduceIte, runN_nil] at A1 A2 A3
        refine ⟨fun q hq => ?_, ?_, A3⟩
        · rw [A1 q hq]; simp only [branchRun, hb]
        · rw [A2]; simp only [branchRun, hb, Bool.and_false, Bool.xor_false]
      · simp only [↓reduceIte]
        have h0 := copyG_run (W := W) e hz (a := Y + t.val) (t := Y + M) (by omega) (by omega)
          (by omega) (by omega)
        generalize runN W (copyG (Y + t.val) (Y + M)) e = e0 at h0 ⊢
        have hfar0 : ∀ i, i ≠ Y + M → e0 i = e i := fun i hi => by rw [h0, ite_eq_right hi]
        obtain ⟨A1, A2, A3⟩ := core true e0 (by rw [hfar0 0 (by omega)]; exact hz)
          (fun q hq => by rw [hfar0 _ (by omega)]; exact hreg q hq)
          (by rw [hfar0 _ (by omega)]; exact hG)
          (fun jj h1' h2' => by rw [hfar0 _ (by omega)]; exact hgar jj (by omega) (by omega))
        simp only [↓reduceIte] at A1 A2 A3
        refine ⟨fun q hq => ?_, ?_, fun i hi => ?_⟩
        · rw [A1 q hq]; simp only [branchRun, hb]
        · rw [A2, h0, ite_eq_left rfl, hst]
          simp only [branchRun, hb, Bool.and_true]
          cases e (Y + M) <;> cases s.get t <;> simp
        · rw [A3 i hi, hfar0 _ (by omega)]


/-! ## E. Branch stage: all `K` branches, region `k` at base `1 + k * R` -/

theorem mul_add_le_mul {a b R : Nat} (h : a < b) : a * R + R ≤ b * R := by
  have := Nat.mul_le_mul_right R (show a + 1 ≤ b from h)
  rw [Nat.succ_mul] at this
  exact this

/-- Copy the input (wires `A + i`) into the region's `x`-wires, then simulate. -/
def branchGates (n anc A Y : Nat) (gs : List (QGate (n + anc))) (bs : List Bool) : List NG :=
  (List.range n).flatMap (fun i => copyG (A + i) (Y + anc + i)) ++ simGates (n + anc) Y gs bs 0

def branchStage (n anc A R K : Nat) (gs : List (QGate (n + anc))) (bits : Nat → List Bool) :
    List NG :=
  (List.range K).flatMap (fun k => branchGates n anc A (1 + k * R) gs (bits k))

theorem branchGates_spec (W n anc A Y : Nat) (gs : List (QGate (n + anc))) (bs : List Bool)
    (x : Bits n) (e : Env) (hz : e 0 = false) (hY : 0 < Y)
    (hR : Y + (n + anc) + 1 + hCount gs ≤ A) (hW : A + n ≤ W)
    (hfresh : ∀ i, Y ≤ i → i < Y + (n + anc) + 1 + hCount gs → e i = false)
    (hin : ∀ i (hi : i < n), e (A + i) = x.get ⟨i, hi⟩) :
    (∀ q (hq : q < n + anc), runN W (branchGates n anc A Y gs bs) e (Y + q) =
        (branchRun gs bs (x.padZeros anc)).1.get ⟨q, hq⟩) ∧
    runN W (branchGates n anc A Y gs bs) e (Y + (n + anc)) = (branchRun gs bs (x.padZeros anc)).2 ∧
    (∀ i, (i < Y ∨ Y + (n + anc) + 1 + hCount gs ≤ i) → runN W (branchGates n anc A Y gs bs) e i = e i) := by
  unfold branchGates
  rw [runN_append]
  -- copy loop
  have hcopy := loop_inv (W := W) (fun i => copyG (A + i) (Y + anc + i))
    (fun k e' => (∀ i (hi : i < n), i < k → e' (Y + anc + i) = x.get ⟨i, hi⟩) ∧
      (∀ w, (w < Y + anc ∨ Y + anc + k ≤ w) → e' w = e w)) n e
    ⟨fun i _ h => absurd h (Nat.not_lt_zero _), fun w _ => rfl⟩
    (fun k e' hk ⟨I1, I2⟩ => by
      have hz' : e' 0 = false := by rw [I2 0 (by omega)]; exact hz
      have h1 := copyG_run (W := W) e' hz' (a := A + k) (t := Y + anc + k) (by omega) (by omega)
        (by omega) (by omega)
      refine ⟨fun i hi hik => ?_, fun w hw => ?_⟩
      · rw [h1]
        by_cases hik' : i = k
        · subst hik'
          rw [ite_eq_left rfl, I2 _ (by omega), I2 _ (by omega), hfresh _ (by omega) (by omega),
            hin i hi]
          simp
        · rw [ite_eq_right (by omega)]; exact I1 i hi (by omega)
      · rw [h1, ite_eq_right (by omega)]; exact I2 w (by omega))
  generalize runN W ((List.range n).flatMap fun i => copyG (A + i) (Y + anc + i)) e = e1 at hcopy
  obtain ⟨C1, C2⟩ := hcopy
  have hz1 : e1 0 = false := by rw [C2 0 (by omega)]; exact hz
  obtain ⟨A1, A2, A3⟩ := simGates_spec W (n + anc) Y gs bs (x.padZeros anc) 0 e1 hz1 hY (by omega)
    (fun q hq => by
      rw [Bits.get_padZeros]
      by_cases hqa : q < anc
      · rw [dite_eq_left hqa, C2 _ (by omega), hfresh _ (by omega) (by omega)]
      · rw [dite_eq_right hqa]
        have := C1 (q - anc) (by omega) (by omega)
        rw [show Y + anc + (q - anc) = Y + q by omega] at this
        rw [this])
    (fun jj _ h2 => by rw [C2 _ (by omega)]; exact hfresh _ (by omega) (by omega))
  refine ⟨A1, ?_, fun i hi => ?_⟩
  · rw [A2, C2 _ (by omega), hfresh _ (by omega) (by omega), Bool.false_xor]
  · rw [A3 i (by omega), C2 i (by omega)]

theorem branchStage_spec (W n anc A R K : Nat) (gs : List (QGate (n + anc)))
    (bits : Nat → List Bool) (x : Bits n) (e : Env)
    (hR : R = n + anc + 1 + hCount gs) (hA : 1 + K * R ≤ A) (hW : A + n ≤ W)
    (hz : ∀ i, i < A → e i = false) (hin : ∀ i (hi : i < n), e (A + i) = x.get ⟨i, hi⟩) :
    let eB := runN W (branchStage n anc A R K gs bits) e
    (∀ k, k < K → ∀ q (hq : q < n + anc),
        eB (1 + k * R + q) = (branchRun gs (bits k) (x.padZeros anc)).1.get ⟨q, hq⟩) ∧
    (∀ k, k < K → eB (1 + k * R + (n + anc)) = (branchRun gs (bits k) (x.padZeros anc)).2) ∧
    (∀ i, (i = 0 ∨ 1 + K * R ≤ i) → eB i = e i) := by
  intro eB
  have h := loop_inv (W := W) (fun k => branchGates n anc A (1 + k * R) gs (bits k))
    (fun k e' => (∀ k', k' < k → ∀ q (hq : q < n + anc),
        e' (1 + k' * R + q) = (branchRun gs (bits k') (x.padZeros anc)).1.get ⟨q, hq⟩) ∧
      (∀ k', k' < k → e' (1 + k' * R + (n + anc)) = (branchRun gs (bits k') (x.padZeros anc)).2) ∧
      (∀ i, (i = 0 ∨ 1 + k * R ≤ i) → e' i = e i)) K e
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl⟩
    (fun k e' hk ⟨I1, I2, I3⟩ => by
      have hkR := mul_add_le_mul (R := R) hk
      obtain ⟨B1, B2, B3⟩ := branchGates_spec W n anc A (1 + k * R) gs (bits k) x e'
        (by rw [I3 0 (by omega)]; exact hz 0 (by omega)) (by omega) (by omega) hW
        (fun i h1 h2 => by rw [I3 i (by omega)]; exact hz i (by omega))
        (fun i hi => by rw [I3 _ (by omega)]; exact hin i hi)
      refine ⟨fun k' hk' q hq => ?_, fun k' hk' => ?_, fun i hi => ?_⟩
      · by_cases hkk : k' = k
        · subst hkk; exact B1 q hq
        · have := mul_add_le_mul (R := R) (show k' < k by omega)
          rw [B3 _ (by omega)]; exact I1 k' (by omega) q hq
      · by_cases hkk : k' = k
        · subst hkk; exact B2
        · have := mul_add_le_mul (R := R) (show k' < k by omega)
          rw [B3 _ (by omega)]; exact I2 k' (by omega)
      · have : 1 + (k + 1) * R = 1 + k * R + R := by rw [Nat.succ_mul]; omega
        rw [B3 i (by omega)]; exact I3 i (by omega))
  exact h


/-! ## F. Pair gadget: compare two branches and shift a one-hot counter -/

theorem xor3_run {W a b t : Nat} (e : Env) (hz : e 0 = false) (ha : a < W) (hb : b < W)
    (ht : t < W) (hat : a ≠ t) (hbt : b ≠ t) (h0 : 0 < t) (i : Nat) :
    runN W (copyG a t ++ copyG b t ++ notG t) e i = if i = t then !(e t ^^ e a ^^ e b) else e i := by
  rw [runN_append, runN_append]
  have h1 := copyG_run (W := W) e hz ha ht hat h0
  generalize runN W (copyG a t) e = e1 at h1
  have hz1 : e1 0 = false := by rw [h1, ite_eq_right (by omega)]; exact hz
  have h2 := copyG_run (W := W) e1 hz1 hb ht hbt h0
  generalize runN W (copyG b t) e1 = e2 at h2
  have hz2 : e2 0 = false := by rw [h2, ite_eq_right (by omega)]; exact hz1
  rw [notG_run e2 hz2 ht h0]
  by_cases hi : i = t
  · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, h2, ite_eq_left rfl, h1, h1, ite_eq_left rfl, ite_eq_right hbt]
  · rw [ite_eq_right hi, ite_eq_right hi, h2, ite_eq_right hi, h1, ite_eq_right hi]

theorem copy2_run {W a b t : Nat} (e : Env) (hz : e 0 = false) (ha : a < W) (hb : b < W)
    (ht : t < W) (hat : a ≠ t) (hbt : b ≠ t) (h0 : 0 < t) (i : Nat) :
    runN W (copyG a t ++ copyG b t) e i = if i = t then (e t ^^ e a ^^ e b) else e i := by
  rw [runN_append]
  have h1 := copyG_run (W := W) e hz ha ht hat h0
  generalize runN W (copyG a t) e = e1 at h1
  have hz1 : e1 0 = false := by rw [h1, ite_eq_right (by omega)]; exact hz
  rw [copyG_run e1 hz1 hb ht hbt h0]
  by_cases hi : i = t
  · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, h1, h1, ite_eq_left rfl, ite_eq_right hbt]
  · rw [ite_eq_right hi, ite_eq_right hi, h1, ite_eq_right hi]

theorem copyNot_run {W a t : Nat} (e : Env) (hz : e 0 = false) (ha : a < W)
    (ht : t < W) (hat : a ≠ t) (h0 : 0 < t) (i : Nat) :
    runN W (copyG a t ++ notG t) e i = if i = t then !(e t ^^ e a) else e i := by
  rw [runN_append]
  have h1 := copyG_run (W := W) e hz ha ht hat h0
  generalize runN W (copyG a t) e = e1 at h1
  have hz1 : e1 0 = false := by rw [h1, ite_eq_right (by omega)]; exact hz
  rw [notG_run e1 hz1 ht h0]
  by_cases hi : i = t
  · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, h1, ite_eq_left rfl]
  · rw [ite_eq_right hi, ite_eq_right hi, h1, ite_eq_right hi]

theorem andCond_run {W a b t : Nat} (c : Prop) [Decidable c] (e : Env) (hz : e 0 = false)
    (ha : a < W) (hb : b < W) (ht : t < W) (hat : a ≠ t) (hbt : b ≠ t) (h0 : 0 < t) (i : Nat) :
    runN W (if c then andG a b t else []) e i =
      if i = t then (e t ^^ (decide c && e a && e b)) else e i := by
  by_cases hc : c
  · rw [ite_eq_left hc, andG_run e hz ha hb ht hat hbt h0]
    by_cases hi : i = t <;> simp [hi, hc]
  · rw [ite_eq_right hc]
    by_cases hi : i = t
    · subst hi; simp [hc]
    · simp [hi]

/-- One register cell `i` of the shifted counter. -/
def cellGates (N X Q S i : Nat) : List NG :=
  (if 0 < i then andG (S + 1) (X + i - 1) (X + Q + i) else []) ++
    (if i + 1 < N then andG (S + 2) (X + i + 1) (X + Q + i) else []) ++
    andG (S + 3) (X + i) (X + Q + i)

/-- Pair gadget at block base `X` comparing the branches at bases `b1`, `b2`.
    Block layout: current one-hot register `X + i` (`i < N`), equality bits `X + N + i`,
    AND chain `X + N + M + i` (`i ≤ M`), then `same`, `plus`, `minus`, `stay`; the next
    register is at `X + Q + i` with `Q = N + 2M + 5`. -/
def pairGates (M out N X b1 b2 : Nat) : List NG :=
  let D := X + N
  let Aa := X + N + M
  let S := X + N + 2 * M + 1
  let Q := N + 2 * M + 5
  (List.range M).flatMap (fun i => copyG (b1 + i) (D + i) ++ copyG (b2 + i) (D + i) ++ notG (D + i)) ++
  copyG (b1 + out) Aa ++
  (List.range M).flatMap (fun i => andG (Aa + i) (D + i) (Aa + i + 1)) ++
  (copyG (b1 + M) S ++ copyG (b2 + M) S ++ notG S) ++
  andG (Aa + M) S (S + 1) ++
  (copyG (Aa + M) (S + 2) ++ copyG (S + 1) (S + 2)) ++
  (copyG (Aa + M) (S + 3) ++ notG (S + 3)) ++
  (List.range N).flatMap (cellGates N X Q S)

theorem Bits.ext_get {m : Nat} : ∀ (u w : Bits m), (∀ i, u.get i = w.get i) → u = w := by
  intro u w h
  induction u with
  | nil => cases w; rfl
  | cons b u ih =>
    cases w with
    | cons b' w =>
      have h0 := h ⟨0, by omega⟩
      simp only [Bits.get] at h0
      rw [h0, ih w (fun i => by
        have := h i.succ
        exact this)]

/-- The shifted register position. -/
def shiftPos (mt same : Bool) (v : Nat) : Nat := if mt then (if same then v + 1 else v - 1) else v

theorem cell_value (mt same : Bool) (v N i : Nat) (hv : v < N) (hv' : shiftPos mt same v < N)
    (hpos : mt = true → same = false → 1 ≤ v) :
    ((false ^^ (decide (0 < i) && (mt && same) && decide (i - 1 = v))) ^^
        (decide (i + 1 < N) && (mt && !same) && decide (i + 1 = v)) ^^
        (!mt && decide (i = v))) = decide (i = shiftPos mt same v) := by
  cases mt <;> cases same <;> simp only [shiftPos] at hv' ⊢ <;> simp
  · have := hpos rfl rfl
    by_cases h : i + 1 = v
    · simp [h]; omega
    · simp [h]; omega
  · by_cases h : i = v + 1
    · simp [h]
    · simp [h]; omega

theorem pairGates_spec (W M out N X b1 b2 : Nat) (u w : Bits M) (hout : out < M) (v : Nat)
    (e : Env) (hz : e 0 = false)
    (hb1 : b1 + M < X) (hb2 : b2 + M < X) (hW : X + (N + 2 * M + 5) + N ≤ W)
    (hu : ∀ q (hq : q < M), e (b1 + q) = u.get ⟨q, hq⟩)
    (hw : ∀ q (hq : q < M), e (b2 + q) = w.get ⟨q, hq⟩)
    (hreg : ∀ i, i < N → e (X + i) = decide (i = v))
    (hfresh : ∀ i, X + N ≤ i → i < X + (N + 2 * M + 5) + N → e i = false)
    (hv : v < N)
    (hv' : shiftPos (decide (u = w ∧ u.get ⟨out, hout⟩ = true)) (e (b1 + M) == e (b2 + M)) v < N)
    (hpos : decide (u = w ∧ u.get ⟨out, hout⟩ = true) = true → (e (b1 + M) == e (b2 + M)) = false →
      1 ≤ v) :
    (∀ i, i < N → runN W (pairGates M out N X b1 b2) e (X + (N + 2 * M + 5) + i) =
        decide (i = shiftPos (decide (u = w ∧ u.get ⟨out, hout⟩ = true)) (e (b1 + M) == e (b2 + M)) v)) ∧
    (∀ i, (i < X + N ∨ X + (N + 2 * M + 5) + N ≤ i) → runN W (pairGates M out N X b1 b2) e i = e i) := by
  unfold pairGates
  simp only [runN_append]
  -- equality bits
  have hd := loop_inv (W := W)
    (fun i => copyG (b1 + i) (X + N + i) ++ copyG (b2 + i) (X + N + i) ++ notG (X + N + i))
    (fun k e' => (∀ i, i < k → e' (X + N + i) = !(e (b1 + i) ^^ e (b2 + i))) ∧
      (∀ z, (z < X + N ∨ X + N + k ≤ z) → e' z = e z)) M e
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    (fun k e' hk ⟨I1, I2⟩ => by
      have hz' : e' 0 = false := by rw [I2 0 (by omega)]; exact hz
      have h1 := xor3_run (W := W) e' hz' (a := b1 + k) (b := b2 + k) (t := X + N + k)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨fun i hi => ?_, fun z hz2 => ?_⟩
      · rw [h1]
        by_cases hik : i = k
        · subst hik
          rw [ite_eq_left rfl, I2 _ (by omega), I2 _ (by omega), I2 _ (by omega),
            hfresh _ (by omega) (by omega), Bool.false_xor]
        · rw [ite_eq_right (by omega)]; exact I1 i (by omega)
      · rw [h1, ite_eq_right (by omega)]; exact I2 z (by omega))
  generalize he1 : runN W ((List.range M).flatMap fun i =>
    copyG (b1 + i) (X + N + i) ++ copyG (b2 + i) (X + N + i) ++ notG (X + N + i)) e = e1 at hd
  obtain ⟨D1, D2⟩ := hd
  have hz1 : e1 0 = false := by rw [D2 0 (by omega)]; exact hz
  -- a_0
  have ha0 := copyG_run (W := W) e1 hz1 (a := b1 + out) (t := X + N + M) (by omega) (by omega)
    (by omega) (by omega)
  generalize he2 : runN W (copyG (b1 + out) (X + N + M)) e1 = e2 at ha0
  have hz2 : e2 0 = false := by rw [ha0, ite_eq_right (by omega)]; exact hz1
  -- AND chain
  have hc := loop_inv (W := W)
    (fun i => andG (X + N + M + i) (X + N + i) (X + N + M + i + 1))
    (fun k e' => (e' (X + N + M + k) =
        (e (b1 + out) && (List.range k).all fun i => !(e (b1 + i) ^^ e (b2 + i)))) ∧
      (∀ z, (z < X + N + M + 1 ∨ X + N + M + k + 1 ≤ z) → e' z = e2 z)) M e2
    ⟨by rw [Nat.add_zero, ha0, ite_eq_left rfl, D2 _ (by omega), D2 _ (by omega), hfresh _ (by omega) (by omega)]; simp,
     fun _ _ => rfl⟩
    (fun k e' hk ⟨I1, I2⟩ => by
      have hz' : e' 0 = false := by rw [I2 0 (by omega)]; exact hz2
      have h1 := andG_run (W := W) e' hz' (a := X + N + M + k) (b := X + N + k)
        (t := X + N + M + k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨?_, fun z hz3 => ?_⟩
      · have f1 : e' (X + N + M + k + 1) = false := by
          rw [I2 _ (by omega), ha0, ite_eq_right (by omega), D2 _ (by omega)]
          exact hfresh _ (by omega) (by omega)
        have f2 : e' (X + N + k) = !(e (b1 + k) ^^ e (b2 + k)) := by
          rw [I2 _ (by omega), ha0, ite_eq_right (by omega)]; exact D1 k hk
        rw [show X + N + M + (k + 1) = X + N + M + k + 1 by omega, h1, ite_eq_left rfl, f1, I1, f2,
          List.range_succ, List.all_append]
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.false_xor, Bool.and_assoc]
      · rw [h1, ite_eq_right (by omega)]; exact I2 z (by omega))
  generalize he3 : runN W ((List.range M).flatMap fun i =>
    andG (X + N + M + i) (X + N + i) (X + N + M + i + 1)) e2 = e3 at hc
  obtain ⟨Cm, C2⟩ := hc
  have hz3 : e3 0 = false := by rw [C2 0 (by omega), ha0, ite_eq_right (by omega)]; exact hz1
  have hfar3 : ∀ z, (z < X + N ∨ X + N + 2 * M + 1 ≤ z) → e3 z = e z := by
    intro z hz'
    rw [C2 z (by omega), ha0, ite_eq_right (by omega), D2 z (by omega)]
  have hmatch : e3 (X + N + M + M) = decide (u = w ∧ u.get ⟨out, hout⟩ = true) := by
    rw [Cm, hu out hout]
    have hall : ((List.range M).all fun i => !(e (b1 + i) ^^ e (b2 + i))) = decide (u = w) := by
      by_cases huw : u = w
      · subst huw
        rw [decide_eq_true rfl, List.all_eq_true]
        intro i hi
        have hi' := List.mem_range.mp hi
        rw [hu i hi', hw i hi']; simp
      · rw [decide_eq_false huw]
        apply Bool.eq_false_iff.mpr
        intro hall
        apply huw
        apply Bits.ext_get
        intro ⟨i, hi⟩
        have := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
        rw [hu i hi, hw i hi] at this
        cases hu' : u.get ⟨i, hi⟩ <;> cases hw' : w.get ⟨i, hi⟩ <;> simp_all
    rw [hall]
    cases u.get ⟨out, hout⟩ <;> by_cases huw : u = w <;> simp [huw]
  generalize hMT : decide (u = w ∧ u.get ⟨out, hout⟩ = true) = mt at hmatch hv' hpos ⊢
  generalize hSM : (e (b1 + M) == e (b2 + M)) = same at hv' hpos ⊢
  -- same
  have hs := xor3_run (W := W) e3 hz3 (a := b1 + M) (b := b2 + M) (t := X + N + 2 * M + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  generalize he4 : runN W (copyG (b1 + M) (X + N + 2 * M + 1) ++ copyG (b2 + M) (X + N + 2 * M + 1) ++
    notG (X + N + 2 * M + 1)) e3 = e4 at hs
  have hz4 : e4 0 = false := by rw [hs, ite_eq_right (by omega)]; exact hz3
  have hsame : e4 (X + N + 2 * M + 1) = same := by
    rw [hs, ite_eq_left rfl, hfar3 _ (by omega), hfar3 _ (by omega), hfar3 _ (by omega),
      hfresh _ (by omega) (by omega), ← hSM]
    cases e (b1 + M) <;> cases e (b2 + M) <;> rfl
  -- plus
  have hp := andG_run (W := W) e4 hz4 (a := X + N + M + M) (b := X + N + 2 * M + 1)
    (t := X + N + 2 * M + 1 + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  generalize he5 : runN W (andG (X + N + M + M) (X + N + 2 * M + 1) (X + N + 2 * M + 1 + 1)) e4 = e5 at hp
  have hz5 : e5 0 = false := by rw [hp, ite_eq_right (by omega)]; exact hz4
  have hm4 : e4 (X + N + M + M) = mt := by rw [hs, ite_eq_right (by omega), hmatch]
  have hplus : e5 (X + N + 2 * M + 1 + 1) = (mt && same) := by
    rw [hp, ite_eq_left rfl, hm4, hsame, hs, ite_eq_right (by omega), hfar3 _ (by omega),
      hfresh _ (by omega) (by omega), Bool.false_xor]
  -- minus
  have hmi := copy2_run (W := W) e5 hz5 (a := X + N + M + M) (b := X + N + 2 * M + 1 + 1)
    (t := X + N + 2 * M + 1 + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  generalize he6 : runN W (copyG (X + N + M + M) (X + N + 2 * M + 1 + 2) ++
    copyG (X + N + 2 * M + 1 + 1) (X + N + 2 * M + 1 + 2)) e5 = e6 at hmi
  have hz6 : e6 0 = false := by rw [hmi, ite_eq_right (by omega)]; exact hz5
  have hm5 : e5 (X + N + M + M) = mt := by rw [hp, ite_eq_right (by omega), hm4]
  have hminus : e6 (X + N + 2 * M + 1 + 2) = (mt && !same) := by
    rw [hmi, ite_eq_left rfl, hm5, hplus, hp, ite_eq_right (by omega), hs, ite_eq_right (by omega),
      hfar3 _ (by omega), hfresh _ (by omega) (by omega)]
    cases mt <;> cases same <;> rfl
  -- stay
  have hst := copyNot_run (W := W) e6 hz6 (a := X + N + M + M) (t := X + N + 2 * M + 1 + 3)
    (by omega) (by omega) (by omega) (by omega)
  generalize he7 : runN W (copyG (X + N + M + M) (X + N + 2 * M + 1 + 3) ++ notG (X + N + 2 * M + 1 + 3)) e6
    = e7 at hst
  have hz7 : e7 0 = false := by rw [hst, ite_eq_right (by omega)]; exact hz6
  have hm6 : e6 (X + N + M + M) = mt := by rw [hmi, ite_eq_right (by omega), hm5]
  have hstay : e7 (X + N + 2 * M + 1 + 3) = !mt := by
    rw [hst, ite_eq_left rfl, hm6, hmi, ite_eq_right (by omega), hp, ite_eq_right (by omega), hs, ite_eq_right (by omega),
      hfar3 _ (by omega), hfresh _ (by omega) (by omega)]
    cases mt <;> rfl
  have hfar7 : ∀ z, (z < X + N ∨ X + N + 2 * M + 5 ≤ z) → e7 z = e z := by
    intro z hz'
    rw [hst, ite_eq_right (by omega), hmi, ite_eq_right (by omega), hp, ite_eq_right (by omega), hs, ite_eq_right (by omega),
      hfar3 z (by omega)]
  have hpl7 : e7 (X + N + 2 * M + 1 + 1) = (mt && same) := by
    rw [hst, ite_eq_right (by omega), hmi, ite_eq_right (by omega), hplus]
  have hmi7 : e7 (X + N + 2 * M + 1 + 2) = (mt && !same) := by
    rw [hst, ite_eq_right (by omega), hminus]
  -- register cells
  have hr := loop_inv (W := W) (cellGates N X (N + 2 * M + 5) (X + N + 2 * M + 1))
    (fun k e' => (∀ i, i < k → e' (X + (N + 2 * M + 5) + i) = decide (i = shiftPos mt same v)) ∧
      (∀ z, (z < X + (N + 2 * M + 5) ∨ X + (N + 2 * M + 5) + k ≤ z) → e' z = e7 z)) N e7
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    (fun k e' hk ⟨I1, I2⟩ => by
      have hz' : e' 0 = false := by rw [I2 0 (by omega)]; exact hz7
      unfold cellGates
      rw [runN_append, runN_append]
      have g1 := andCond_run (W := W) (0 < k) e' hz' (a := X + N + 2 * M + 1 + 1) (b := X + k - 1)
        (t := X + (N + 2 * M + 5) + k) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
      generalize runN W (if 0 < k then andG (X + N + 2 * M + 1 + 1) (X + k - 1)
        (X + (N + 2 * M + 5) + k) else []) e' = f1 at g1
      have hzf1 : f1 0 = false := by rw [g1, ite_eq_right (by omega)]; exact hz'
      have g2 := andCond_run (W := W) (k + 1 < N) f1 hzf1 (a := X + N + 2 * M + 1 + 2)
        (b := X + k + 1) (t := X + (N + 2 * M + 5) + k) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      generalize runN W (if k + 1 < N then andG (X + N + 2 * M + 1 + 2) (X + k + 1)
        (X + (N + 2 * M + 5) + k) else []) f1 = f2 at g2
      have hzf2 : f2 0 = false := by rw [g2, ite_eq_right (by omega)]; exact hzf1
      have g3 := andG_run (W := W) f2 hzf2 (a := X + N + 2 * M + 1 + 3) (b := X + k)
        (t := X + (N + 2 * M + 5) + k) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
      refine ⟨fun i hi => ?_, fun z hz2 => ?_⟩
      · rw [g3]
        by_cases hik : i = k
        · subst hik
          rw [ite_eq_left rfl, g2, ite_eq_left rfl, g2, ite_eq_right (by omega), g2, ite_eq_right (by omega), g1, ite_eq_left rfl,
            g1, ite_eq_right (by omega), g1, ite_eq_right (by omega), g1, ite_eq_right (by omega), g1, ite_eq_right (by omega),
            I2 _ (by omega), I2 _ (by omega), I2 _ (by omega), I2 _ (by omega), I2 _ (by omega),
            I2 _ (by omega), I2 _ (by omega), hpl7, hmi7, hstay]
          have hf : e7 (X + (N + 2 * M + 5) + i) = false := by
            rw [hfar7 _ (by omega)]; exact hfresh _ (by omega) (by omega)
          rw [hf]
          have r1 : 0 < i → e7 (X + i - 1) = decide (i - 1 = v) := fun h => by
            rw [hfar7 _ (by omega), show X + i - 1 = X + (i - 1) by omega]; exact hreg _ (by omega)
          have r2 : i + 1 < N → e7 (X + i + 1) = decide (i + 1 = v) := fun h => by
            rw [hfar7 _ (by omega)]; exact hreg _ h
          have r3 : e7 (X + i) = decide (i = v) := by rw [hfar7 _ (by omega)]; exact hreg _ hk
          rw [r3]
          have hpos' : mt = true → same = false → 1 ≤ v := hpos
          rw [← cell_value mt same v N i hv hv' hpos']
          by_cases c1 : 0 < i <;> by_cases c2 : i + 1 < N <;>
            simp only [c1, c2, decide_true, decide_false, Bool.true_and, Bool.false_and,
              r1, r2, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
        · rw [ite_eq_right (by omega), g2, ite_eq_right (by omega), g1, ite_eq_right (by omega)]
          exact I1 i (by omega)
      · rw [g3, ite_eq_right (by omega), g2, ite_eq_right (by omega), g1, ite_eq_right (by omega)]
        exact I2 z (by omega))
  simp only [runN_append] at he4 he6 he7
  rw [he4, he5, he6, he7]
  obtain ⟨R1, R2⟩ := hr
  refine ⟨R1, fun i hi => ?_⟩
  rw [R2 i (by omega), hfar7 i (by omega)]


/-! ## G. Pair stage: all ordered pairs, one block of `Q` wires per pair -/

def pairStage (M out N Q R : Nat) : List (Nat × Nat) → Nat → List NG
  | [], _ => []
  | (k1, k2) :: ps, X => pairGates M out N X (1 + k1 * R) (1 + k2 * R) ++ pairStage M out N Q R ps (X + Q)

/-- Signed pair contribution in terms of branch states and sign bits. -/
def pdelta {M : Nat} (out : Fin M) (st : Nat → Bits M) (sg : Nat → Bool) (pr : Nat × Nat) : Int :=
  delta out (sig (st pr.1, sg pr.1)) (sig (st pr.2, sg pr.2))

theorem shiftPos_int {M : Nat} (out : Fin M) (u w : Bits M) (s1 s2 : Bool) (v : Nat)
    (hpos : decide (u = w ∧ u.get out = true) = true → (s1 == s2) = false → 1 ≤ v) :
    ((shiftPos (decide (u = w ∧ u.get out = true)) (s1 == s2) v : Nat) : Int) =
      (v : Int) + delta out (sig (u, s1)) (sig (w, s2)) := by
  unfold shiftPos delta sig
  by_cases hm : u = w ∧ u.get out = true
  · obtain ⟨huw, ho⟩ := hm
    subst huw
    have hpos' : (s1 == s2) = false → 1 ≤ v := fun h => hpos (by simp [ho]) h
    simp only [ho, and_self, decide_true, ite_true]
    cases s1 <;> cases s2 <;> simp at hpos' ⊢ <;> omega
  · simp only [ite_false, hm]
    simp

theorem pairStage_spec (W M N Q R K : Nat) (out : Fin M) (st : Nat → Bits M) (sg : Nat → Bool)
    (hQ : Q = N + 2 * M + 5) (hRM : M + 1 ≤ R) :
    ∀ (ps : List (Nat × Nat)) (X v : Nat) (e : Env),
      e 0 = false → 1 + K * R ≤ X → X + ps.length * Q + N ≤ W →
      (∀ pr ∈ ps, pr.1 < K ∧ pr.2 < K) →
      (∀ k, k < K → ∀ q (hq : q < M), e (1 + k * R + q) = (st k).get ⟨q, hq⟩) →
      (∀ k, k < K → e (1 + k * R + M) = sg k) →
      (∀ i, i < N → e (X + i) = decide (i = v)) →
      (∀ i, X + N ≤ i → i < X + ps.length * Q + N → e i = false) →
      ps.length ≤ v → v + ps.length < N →
      (∃ vf : Nat, (vf : Int) = v + (ps.map (pdelta out st sg)).sum ∧ vf < N ∧
        ∀ i, i < N → runN W (pairStage M out N Q R ps X) e (X + ps.length * Q + i) = decide (i = vf)) ∧
      (∀ i, (i < X + N ∨ X + ps.length * Q + N ≤ i) → runN W (pairStage M out N Q R ps X) e i = e i) := by
  intro ps
  induction ps with
  | nil =>
    intro X v e _ _ _ _ _ _ hreg _ _ hv
    refine ⟨⟨v, by simp, by simpa using hv, fun i hi => by simpa [pairStage] using hreg i hi⟩, fun _ _ => rfl⟩
  | cons pr ps ih =>
    obtain ⟨k1, k2⟩ := pr
    intro X v e hz hX hW hks hst hsg hreg hfresh hv1 hv2
    have hk1 := (hks (k1, k2) (List.mem_cons_self ..)).1
    have hk2 := (hks (k1, k2) (List.mem_cons_self ..)).2
    have hb1 := mul_add_le_mul (R := R) (show k1 < K from hk1)
    have hb2 := mul_add_le_mul (R := R) (show k2 < K from hk2)
    have hlen : (List.length ((k1, k2) :: ps)) * Q = ps.length * Q + Q := by
      rw [List.length_cons, Nat.succ_mul]
    rw [hlen] at hW hfresh ⊢
    simp only [pairStage, runN_append]
    have hpos : decide (st k1 = st k2 ∧ (st k1).get out = true) = true →
        (e (1 + k1 * R + M) == e (1 + k2 * R + M)) = false → 1 ≤ v := fun _ _ => by
      simp at hv1; omega
    have hv' : shiftPos (decide (st k1 = st k2 ∧ (st k1).get ⟨out.val, out.isLt⟩ = true))
        (e (1 + k1 * R + M) == e (1 + k2 * R + M)) v < N := by
      unfold shiftPos; simp at hv2; split <;> (try split) <;> omega
    obtain ⟨P1, P2⟩ := pairGates_spec W M out.val N X (1 + k1 * R) (1 + k2 * R) (st k1) (st k2)
      out.isLt v e hz (by omega) (by omega) (by omega)
      (hst k1 hk1) (hst k2 hk2) hreg (fun i h1 h2 => hfresh i h1 (by omega))
      (by simp at hv2; omega) hv' hpos
    rw [← hQ] at P1 P2
    generalize runN W (pairGates M out.val N X (1 + k1 * R) (1 + k2 * R)) e = e1 at P1 P2 ⊢
    generalize hv1' : shiftPos (decide (st k1 = st k2 ∧ (st k1).get ⟨out.val, out.isLt⟩ = true))
      (e (1 + k1 * R + M) == e (1 + k2 * R + M)) v = v1 at P1 hv'
    have hvint : (v1 : Int) = v + pdelta out st sg (k1, k2) := by
      rw [← hv1', hsg k1 hk1, hsg k2 hk2]
      exact shiftPos_int out (st k1) (st k2) (sg k1) (sg k2) v
        (fun a b => hpos a (by rw [hsg k1 hk1, hsg k2 hk2]; exact b))
    have hv1r : v1 ≤ v + 1 ∧ v ≤ v1 + 1 := by
      rw [← hv1']; unfold shiftPos; split <;> (try split) <;> omega
    obtain ⟨Q1, Q2⟩ := ih (X + Q) v1 e1 (by rw [P2 0 (by omega)]; exact hz) (by omega) (by omega)
      (fun pr hpr => hks pr (List.mem_cons_of_mem _ hpr))
      (fun k hk q hq => by rw [P2 _ (by have := mul_add_le_mul (R := R) hk; omega)]; exact hst k hk q hq)
      (fun k hk => by rw [P2 _ (by have := mul_add_le_mul (R := R) hk; omega)]; exact hsg k hk)
      (fun i hi => P1 i hi)
      (fun i h1 h2 => by rw [P2 i (by omega)]; exact hfresh i (by omega) (by omega))
      (by simp at hv1; omega) (by simp at hv2; omega)
    obtain ⟨vf, hvf1, hvf2, hvf3⟩ := Q1
    refine ⟨⟨vf, ?_, hvf2, fun i hi => ?_⟩, fun i hi => ?_⟩
    · rw [hvf1, hvint, List.map_cons, List.sum_cons]; omega
    · rw [show X + (ps.length * Q + Q) + i = X + Q + ps.length * Q + i by omega]; exact hvf3 i hi
    · rw [Q2 i (by omega), P2 i (by omega)]


/-! ## H. Output stage, the compiler, and correctness -/

def outGates (XE N OUT : Nat) (good : Nat → Bool) : List NG :=
  (List.range N).flatMap (fun i => if good i then copyG (XE + i) OUT else [])

theorem outGates_spec (W XE N OUT vf : Nat) (good : Nat → Bool) (e : Env) (hz : e 0 = false)
    (hO : XE + N ≤ OUT) (hW : OUT < W) (hvf : vf < N)
    (hreg : ∀ i, i < N → e (XE + i) = decide (i = vf)) (hout : e OUT = false) :
    runN W (outGates XE N OUT good) e OUT = good vf := by
  unfold outGates
  have h := loop_inv (W := W) (fun i => if good i then copyG (XE + i) OUT else [])
    (fun k e' => e' OUT = (decide (vf < k) && good vf) ∧ ∀ z, z ≠ OUT → e' z = e z) N e
    ⟨by rw [hout]; simp, fun _ _ => rfl⟩
    (fun k e' hk ⟨I1, I2⟩ => by
      have hz' : e' 0 = false := by rw [I2 0 (by omega)]; exact hz
      by_cases hg : good k
      · simp only [hg, ite_true]
        have h1 := copyG_run (W := W) e' hz' (a := XE + k) (t := OUT) (by omega) hW (by omega)
          (by omega)
        refine ⟨?_, fun z hz2 => by rw [h1, ite_eq_right hz2]; exact I2 z hz2⟩
        rw [h1, ite_eq_left rfl, I1, I2 _ (by omega), hreg k hk]
        by_cases hkv : k = vf
        · subst hkv; simp [hg]
        · have : decide (vf < k + 1) = decide (vf < k) := by
            by_cases h' : vf < k
            · rw [decide_eq_true h', decide_eq_true (by omega)]
            · rw [decide_eq_false h', decide_eq_false (by omega)]
          rw [this, decide_eq_false hkv, Bool.xor_false]
      · simp only [hg, Bool.false_eq_true, ite_false, runN_nil]
        refine ⟨?_, I2⟩
        rw [I1]
        by_cases hkv : k = vf
        · subst hkv; simp [hg]
        · have : decide (vf < k + 1) = decide (vf < k) := by
            by_cases h' : vf < k
            · rw [decide_eq_true h', decide_eq_true (by omega)]
            · rw [decide_eq_false h', decide_eq_false (by omega)]
          rw [this])
  rw [h.1, decide_eq_true hvf, Bool.true_and]

/-- All ordered pairs `(k1, k2)` with `k1, k2 < K`. -/
def pairList (K : Nat) : List (Nat × Nat) :=
  (List.range K).flatMap (fun k1 => (List.range K).map (fun k2 => (k1, k2)))

theorem pairList_length (K : Nat) : (pairList K).length = K * K := by
  unfold pairList
  have : ∀ l : List Nat, (l.flatMap (fun k1 => (List.range K).map (fun k2 => (k1, k2)))).length =
      l.length * K := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih]; simp [Nat.succ_mul]; omega
  rw [this, List.length_range]

theorem pairList_mem {K : Nat} : ∀ pr ∈ pairList K, pr.1 < K ∧ pr.2 < K := by
  intro pr h
  unfold pairList at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨k1, hk1, k2, hk2, rfl⟩ := h
  exact ⟨hk1, hk2⟩

theorem sum_flatMap_pairs (l1 l2 : List Nat) (f : Nat × Nat → Int) :
    ((l1.flatMap (fun k1 => l2.map (fun k2 => (k1, k2)))).map f).sum =
      (l1.map fun k1 => (l2.map fun k2 => f (k1, k2)).sum).sum := by
  induction l1 with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
      List.map_map]
    rfl

theorem sum_pairList (K : Nat) (f : Nat × Nat → Int) :
    ((pairList K).map f).sum =
      ((List.range K).map fun k1 => ((List.range K).map fun k2 => f (k1, k2)).sum).sum :=
  sum_flatMap_pairs _ _ f

/-- Accepting register positions: `3 (i - V) ≥ 2 · 2^h`. -/
def goodPos (V h : Nat) (i : Nat) : Bool := decide (3 * ((i : Int) - V) ≥ ((2 * 2 ^ h : Nat) : Int))

section Layout
variable {n : Nat} (c : QuantumCircuit n)

def Mc : Nat := n + c.ancillas
def Hc : Nat := hCount c.gates
def Kc : Nat := 2 ^ Hc c
def Rc : Nat := Mc c + 1 + Hc c
def Vc : Nat := Kc c * Kc c
def Nc : Nat := 2 * Vc c + 1
def Qc : Nat := Nc c + 2 * Mc c + 5
def X0c : Nat := 1 + Kc c * Rc c
def XEc : Nat := X0c c + Vc c * Qc c
def OUTc : Nat := XEc c + Nc c
def Ac : Nat := OUTc c + 1

/-- The compiled NAND program (before dropping to `ClassicalGate`). -/
def compileNG : List NG :=
  branchStage n c.ancillas (Ac c) (Rc c) (Kc c) c.gates (bitsOf (Hc c)) ++
  notG (X0c c + Vc c) ++
  pairStage (Mc c) c.output.val (Nc c) (Qc c) (Rc c) (pairList (Kc c)) (X0c c) ++
  outGates (XEc c) (Nc c) (OUTc c) (goodPos (Vc c) (Hc c))

end Layout

/-- **The log-Hadamard path-sum compiler** (quantum circuit ↦ classical NAND circuit). -/
def compile {n : Nat} (c : QuantumCircuit n) : ClassicalCircuit n where
  ancillas := Ac c
  gates := (compileNG c).filterMap (NG.toCG (n + Ac c))
  output := ⟨OUTc c, by unfold Ac; omega⟩

theorem pairWeight_eq_pairList {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    pairWeight (paths c.gates (x.padZeros c.ancillas)) c.output =
      ((pairList (Kc c)).map (pdelta c.output
        (fun k => (branchRun c.gates (bitsOf (Hc c) k) (x.padZeros c.ancillas)).1)
        (fun k => (branchRun c.gates (bitsOf (Hc c) k) (x.padZeros c.ancillas)).2))).sum := by
  rw [paths_eq_branches, pairWeight_map_range, sum_pairList]
  rfl

/-- **Correctness of the compiler** (every circuit, any Hadamard count). -/
theorem compile_correct {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    evalClassical (compile c) x = simAccept c x := by
  -- abbreviations
  have hW : OUTc c < n + Ac c := by unfold Ac; omega
  have hev : evalClassical (compile c) x =
      runN (n + Ac c) (compileNG c) (envOf (x.padZeros (Ac c))) (OUTc c) := by
    rw [← envOf_bridge]
    show _ = (if h : OUTc c < n + Ac c then _ else false)
    rw [dite_eq_left hW]; rfl
  rw [hev]
  generalize hE0 : envOf (x.padZeros (Ac c)) = e0
  have e0lo : ∀ i, i < Ac c → e0 i = false := by
    intro i hi; rw [← hE0]; unfold envOf
    rw [dite_eq_left (by omega), Bits.get_padZeros, dite_eq_left hi]
  have e0in : ∀ i (hi : i < n), e0 (Ac c + i) = x.get ⟨i, hi⟩ := by
    intro i hi; rw [← hE0]; unfold envOf
    rw [dite_eq_left (by omega), Bits.get_padZeros, dite_eq_right (by omega)]
    congr 2; omega
  -- layout facts
  have hK : 1 ≤ Kc c := Nat.one_le_two_pow
  have hX0 : X0c c = 1 + Kc c * Rc c := rfl
  have hXE : XEc c = X0c c + Vc c * Qc c := rfl
  have hOUT : OUTc c = XEc c + Nc c := rfl
  have hA : Ac c = OUTc c + 1 := rfl
  have hN : Nc c = 2 * Vc c + 1 := rfl
  have hQ : Qc c = Nc c + 2 * Mc c + 5 := rfl
  have hR : Rc c = n + c.ancillas + 1 + hCount c.gates := rfl
  have hMc : Mc c = n + c.ancillas := rfl
  unfold compileNG
  simp only [runN_append]
  -- stage 1: branches
  obtain ⟨B1, B2, B3⟩ := branchStage_spec (n + Ac c) n c.ancillas (Ac c) (Rc c) (Kc c) c.gates
    (bitsOf (Hc c)) x e0 hR (by omega) (by omega) e0lo e0in
  generalize runN (n + Ac c) (branchStage n c.ancillas (Ac c) (Rc c) (Kc c) c.gates (bitsOf (Hc c))) e0
    = e1 at B1 B2 B3 ⊢
  -- stage 2: initial register one-hot at V
  have hz1 : e1 0 = false := by rw [B3 0 (Or.inl rfl)]; exact e0lo 0 (by omega)
  have h2 := notG_run (W := n + Ac c) (t := X0c c + Vc c) e1 hz1 (by omega) (by omega)
  generalize runN (n + Ac c) (notG (X0c c + Vc c)) e1 = e2 at h2 ⊢
  have far2 : ∀ i, i ≠ X0c c + Vc c → e2 i = e1 i := fun i hi => by rw [h2, ite_eq_right hi]
  -- stage 3: pairs
  have hlen : (pairList (Kc c)).length = Vc c := pairList_length (Kc c)
  obtain ⟨⟨vf, hvf1, hvf2, hvf3⟩, P2⟩ := pairStage_spec (n + Ac c) (Mc c) (Nc c) (Qc c) (Rc c)
    (Kc c) c.output
    (fun k => (branchRun c.gates (bitsOf (Hc c) k) (x.padZeros c.ancillas)).1)
    (fun k => (branchRun c.gates (bitsOf (Hc c) k) (x.padZeros c.ancillas)).2) hQ (by omega)
    (pairList (Kc c)) (X0c c) (Vc c) e2
    (by rw [far2 0 (by omega)]; exact hz1) (by omega) (by rw [hlen]; omega) pairList_mem
    (fun k hk q hq => by
      have := mul_add_le_mul (R := Rc c) hk
      rw [far2 _ (by omega)]; exact B1 k hk q hq)
    (fun k hk => by
      have := mul_add_le_mul (R := Rc c) hk
      rw [far2 _ (by omega)]; exact B2 k hk)
    (fun i hi => by
      rw [h2]
      by_cases hiv : i = Vc c
      · subst hiv; rw [ite_eq_left rfl, B3 _ (by omega), e0lo _ (by omega)]; simp
      · rw [ite_eq_right (by omega), B3 _ (by omega), e0lo _ (by omega), decide_eq_false hiv])
    (fun i h1 h2' => by
      rw [hlen] at h2'
      rw [far2 _ (by omega), B3 _ (by omega)]; exact e0lo _ (by omega))
    (by rw [hlen]; omega) (by rw [hlen]; omega)
  rw [hlen] at hvf3 P2
  generalize runN (n + Ac c) (pairStage (Mc c) c.output.val (Nc c) (Qc c) (Rc c) (pairList (Kc c))
    (X0c c)) e2 = e3 at hvf3 P2 ⊢
  -- stage 4: output
  rw [outGates_spec (n + Ac c) (XEc c) (Nc c) (OUTc c) vf _ e3
    (by rw [P2 0 (by omega), far2 0 (by omega)]; exact hz1) (by omega) hW hvf2
    (fun i hi => by rw [hXE]; exact hvf3 i hi)
    (by rw [P2 _ (by omega), far2 _ (by omega), B3 _ (by omega)]; exact e0lo _ (by omega))]
  -- compare with simAccept
  unfold simAccept goodPos
  rw [pairWeight_eq_pairList]
  have hvf1' : (vf : Int) = ((Vc c : Nat) : Int) + ((pairList (Kc c)).map (pdelta (M := n + c.ancillas)
      c.output
      (fun k => (branchRun c.gates (bitsOf (Hc c) k) (x.padZeros c.ancillas)).1)
      (fun k => (branchRun c.gates (bitsOf (Hc c) k) (x.padZeros c.ancillas)).2))).sum := hvf1
  rw [show ((vf : Int) - (Vc c : Nat)) = ((pairList (Kc c)).map (pdelta c.output
      (fun k => (branchRun c.gates (bitsOf (Hc c) k) (x.padZeros c.ancillas)).1)
      (fun k => (branchRun c.gates (bitsOf (Hc c) k) (x.padZeros c.ancillas)).2))).sum by omega]
  rfl


/-! ## I. Size -/

theorem branchGates_length (n anc A Y : Nat) (gs : List (QGate (n + anc))) (bs : List Bool) :
    (branchGates n anc A Y gs bs).length ≤ 2 * n + 7 * gs.length := by
  unfold branchGates
  rw [List.length_append]
  have h1 := length_flatMap_le (fun i => copyG (A + i) (Y + anc + i)) (List.range n) 2
    (fun _ => by simp [copyG])
  have h2 := simGates_length (n + anc) Y gs bs 0
  rw [List.length_range] at h1
  omega

theorem pairGates_length (M out N X b1 b2 : Nat) :
    (pairGates M out N X b1 b2).length ≤ 7 * M + 16 + 6 * N := by
  unfold pairGates
  simp only [List.length_append]
  have h1 := length_flatMap_le (fun i => copyG (b1 + i) (X + N + i) ++ copyG (b2 + i) (X + N + i) ++
    notG (X + N + i)) (List.range M) 5 (fun _ => by simp [copyG, notG])
  have h2 := length_flatMap_le (fun i => andG (X + N + M + i) (X + N + i) (X + N + M + i + 1))
    (List.range M) 2 (fun _ => by simp [andG])
  have h3 := length_flatMap_le (cellGates N X (N + 2 * M + 5) (X + N + 2 * M + 1)) (List.range N) 6
    (fun i => by
      unfold cellGates
      simp only [List.length_append]
      split <;> split <;> simp [andG])
  simp only [List.length_range] at h1 h2 h3
  simp only [copyG, notG, andG, List.length_cons, List.length_nil] at h1 h2 h3 ⊢
  omega

theorem pairStage_length (M out N Q R : Nat) :
    ∀ (ps : List (Nat × Nat)) (X : Nat),
      (pairStage M out N Q R ps X).length ≤ ps.length * (7 * M + 16 + 6 * N) := by
  intro ps
  induction ps with
  | nil => intro X; simp [pairStage]
  | cons pr ps ih =>
    intro X
    obtain ⟨k1, k2⟩ := pr
    simp only [pairStage, List.length_append]
    rw [List.length_cons, Nat.succ_mul]
    have := ih (X + Q)
    have := pairGates_length M out N X (1 + k1 * R) (1 + k2 * R)
    omega

theorem compileNG_length {n : Nat} (c : QuantumCircuit n) :
    (compileNG c).length ≤
      Kc c * (2 * n + 7 * c.gates.length) + 1 + Vc c * (7 * Mc c + 16 + 6 * Nc c) + 2 * Nc c := by
  unfold compileNG
  simp only [List.length_append]
  have h1 := length_flatMap_le (fun k => branchGates n c.ancillas (Ac c) (1 + k * Rc c) c.gates
    (bitsOf (Hc c) k)) (List.range (Kc c)) (2 * n + 7 * c.gates.length)
    (fun k => branchGates_length _ _ _ _ _ _)
  have h2 := pairStage_length (Mc c) c.output.val (Nc c) (Qc c) (Rc c) (pairList (Kc c)) (X0c c)
  have h3 := length_flatMap_le (fun i => if goodPos (Vc c) (Hc c) i then copyG (XEc c + i) (OUTc c)
    else []) (List.range (Nc c)) 2 (fun i => by split <;> simp [copyG])
  rw [pairList_length] at h2
  simp only [List.length_range] at h1 h3
  have e1 : (branchStage n c.ancillas (Ac c) (Rc c) (Kc c) c.gates (bitsOf (Hc c))).length ≤
      Kc c * (2 * n + 7 * c.gates.length) := h1
  have e3 : (outGates (XEc c) (Nc c) (OUTc c) (goodPos (Vc c) (Hc c))).length ≤ Nc c * 2 := h3
  simp only [notG, List.length_cons, List.length_nil]
  have : Kc c * Kc c = Vc c := rfl
  rw [this] at h2
  omega

theorem compile_gates_length {n : Nat} (c : QuantumCircuit n) :
    (compile c).gates.length ≤
      Kc c * (2 * n + 7 * c.gates.length) + 1 + Vc c * (7 * Mc c + 16 + 6 * Nc c) + 2 * Nc c :=
  Nat.le_trans (length_filterMap_le _ _) (compileNG_length c)

theorem compile_ancillas {n : Nat} (c : QuantumCircuit n) :
    (compile c).ancillas = 1 + Kc c * Rc c + Vc c * Qc c + Nc c + 1 := rfl

theorem Kc_le_Vc {n : Nat} (c : QuantumCircuit n) : Kc c ≤ Vc c := by
  have : 1 ≤ Kc c := Nat.one_le_two_pow
  have := Nat.mul_le_mul_left (Kc c) this
  unfold Vc; omega

theorem Vc_eq {n : Nat} (c : QuantumCircuit n) : Vc c = 4 ^ hCount c.gates := by
  unfold Vc Kc Hc
  rw [← Nat.mul_pow]

theorem Hc_le_Vc {n : Nat} (c : QuantumCircuit n) : Hc c ≤ Vc c := by
  have h1 : Hc c < Kc c := Nat.lt_two_pow_self
  have := Kc_le_Vc c
  omega

/-- **Closed-form size bounds.** With `K = 2^h`, `V = K² = 4^h`, `N = 2V + 1`, `M` quantum
    wires and `g` quantum gates:
    gates ≤ `K (2n + 7g) + 1 + V (7M + 16 + 6N) + 2N`,
    ancillas = `1 + K (M + 1 + h) + V (N + 2M + 5) + N + 1`. Both are
    `O(4^h · (n + g + M) + 16^h)`. -/
theorem compile_size_le {n : Nat} (c : QuantumCircuit n) (P : Nat) (hP : 4 ^ hCount c.gates ≤ P) :
    (compile c).ancillas ≤ 1 + P * ((n + c.ancillas) + 1 + P) +
        P * (2 * P + 1 + 2 * (n + c.ancillas) + 5) + (2 * P + 1) + 1 ∧
    (compile c).gates.length ≤ P * (2 * n + 7 * c.gates.length) + 1 +
        P * (7 * (n + c.ancillas) + 16 + 6 * (2 * P + 1)) + 2 * (2 * P + 1) := by
  have hV : Vc c ≤ P := by rw [Vc_eq]; exact hP
  have hK : Kc c ≤ P := Nat.le_trans (Kc_le_Vc c) hV
  have hH : Hc c ≤ P := Nat.le_trans (Hc_le_Vc c) hV
  have hN : Nc c ≤ 2 * P + 1 := by unfold Nc; omega
  have hMc : Mc c = n + c.ancillas := rfl
  constructor
  · rw [compile_ancillas]
    have a1 : Kc c * Rc c ≤ P * ((n + c.ancillas) + 1 + P) :=
      Nat.mul_le_mul hK (by unfold Rc; omega)
    have a2 : Vc c * Qc c ≤ P * (2 * P + 1 + 2 * (n + c.ancillas) + 5) :=
      Nat.mul_le_mul hV (by unfold Qc; omega)
    omega
  · have := compile_gates_length c
    have a1 : Kc c * (2 * n + 7 * c.gates.length) ≤ P * (2 * n + 7 * c.gates.length) :=
      Nat.mul_le_mul_right _ hK
    have a2 : Vc c * (7 * Mc c + 16 + 6 * Nc c) ≤ P * (7 * (n + c.ancillas) + 16 + 6 * (2 * P + 1)) :=
      Nat.mul_le_mul hV (by omega)
    omega

theorem compile_size_poly (f : QuantumFamily)
    (hAnc : PolyBounded (fun n => (f n).ancillas)) (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogHadamard f) :
    PolyBounded (fun n => (compile (f n)).ancillas) ∧
      PolyBounded (fun n => (compile (f n)).gates.length) := by
  obtain ⟨c, d, hcd⟩ := hLog
  have hP : PolyBounded (fun n => 4 ^ d * (n + 1) ^ (2 * c)) :=
    PolyBounded.mul (PolyBounded.const _) (PolyBounded.succ_pow _)
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hM : PolyBounded (fun n => n + (f n).ancillas) := PolyBounded.add hn hAnc
  have hb := fun n => compile_size_le (f n) _ (four_pow_logHadamard_le (hcd n))
  constructor
  · refine PolyBounded.mono (fun n => (hb n).1) ?_
    exact PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.const 1)
      (PolyBounded.mul hP (PolyBounded.add (PolyBounded.add hM (PolyBounded.const 1)) hP)))
      (PolyBounded.mul hP (PolyBounded.add (PolyBounded.add
        (PolyBounded.add (PolyBounded.scale 2 hP) (PolyBounded.const 1)) (PolyBounded.scale 2 hM))
        (PolyBounded.const 5))))
      (PolyBounded.add (PolyBounded.scale 2 hP) (PolyBounded.const 1))) (PolyBounded.const 1)
  · refine PolyBounded.mono (fun n => (hb n).2) ?_
    exact PolyBounded.add (PolyBounded.add (PolyBounded.add
      (PolyBounded.mul hP (PolyBounded.add (PolyBounded.scale 2 hn) (PolyBounded.scale 7 hGates)))
      (PolyBounded.const 1))
      (PolyBounded.mul hP (PolyBounded.add (PolyBounded.add (PolyBounded.scale 7 hM)
        (PolyBounded.const 16)) (PolyBounded.scale 6 (PolyBounded.add (PolyBounded.scale 2 hP)
          (PolyBounded.const 1))))))
      (PolyBounded.scale 2 (PolyBounded.add (PolyBounded.scale 2 hP) (PolyBounded.const 1)))

/-! ## J. Filling the compiler interface; log-Hadamard BQP ⊆ P/poly -/

/-- **PROVED.** The non-uniform half of `LogHCompiler`. -/
def logHCircuitCompiler : LogHCircuitCompiler where
  compile := compile
  correct := compile_correct
  size := compile_size_poly

end LHC

/-- **PROVED (unconditional).** Bounded-error quantum families with polynomially many
    ancillas and gates and `O(log n)` Hadamard gates decide languages in `P/poly`. -/
theorem logHadamard_bqp_in_P_nonUniform {f : QuantumFamily} {L : Language}
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) (hD : DecidesQuantum f L)
    (hLog : LogHadamard f) : P Uniformity.nonUniform L :=
  logHadamard_in_P_nonUniform_of_compiler LHC.logHCircuitCompiler hAnc hGates hD hLog


end PvsBQP
