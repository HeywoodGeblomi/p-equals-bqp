import Stage3Amplified
import UniformPvsBQP

/-!
# Stage 4 interface: controlled-`U` circuits as classical reversible computations

PROVED here:
* `implementsCtrl_hfree` — `ImplementsCtrl gs πinv` forces `gs` to be `H`-free (the `H` gate
  increments the `hadamards` counter, `ctrlPerm` does not).
* `evalC_perm` — an `H`-free gate list acts on complex-encoded states by pulling back along
  a classical bit map (`pullback`); `pullback_forward` — it inverts the forward run.
* `implementsCtrl_of_forward` — `ImplementsCtrl gs πinv` follows from a purely CLASSICAL
  statement about the forward bit action of `gs` (control `0` fixed, `|1,y⟩ ↦ |1, π y⟩`,
  `π ∘ πinv = id`).  So Stage 4 item 1 is reduced to verifying classical reversible
  arithmetic circuits bit-by-bit.

FINDING (flagged, see `AncillaFreeObstructionOpen`): with NO ancillas, `ImplementsCtrl` for
`mulInvPerm` is in general UNSATISFIABLE.  An implementing list is `H`-free, so a product of
`X`/`CNOT`/`Toffoli` permutations of the `2^(w+1)` basis states; on `≥ 4` wires each is an EVEN
permutation, while `ctrlPerm (mulInvPerm N a j w)` has the parity of `mulInvPerm N a j w`.
For `N = 21`, `a = 11` (a good base: order `6`, `11³ ≡ 8 ≢ -1`), `j = 0`, `w = 5`:
`mulInvPerm` is `x ↦ 2x mod 21` on `x < 21`, cycles `(1 2 4 8 16 11)(5 10 20 19 17 13)`,
`(3 6 12)(9 18 15)`, `(7 14)` — an ODD permutation.  Hence `stage3_single_run` /
`stage3_amplified` (whose hypothesis is `∀ j, ImplementsCtrl (ctrlU a j) (mulInvPerm N a j w)`)
are vacuous for such instances; Stage 4 must work on a data register padded with ancillas
(`KitaevCleanAncillaOpen` below).

OPEN (unused `Prop`s, nothing assumes them): `AncillaFreeObstructionOpen`,
`KitaevCleanAncillaOpen`, `ModMulCircuitOpen`, `FactoringInUniformBQPOpen`.
Nothing here proves `P = BQP` or that factoring is in `BQP`.
-/

namespace PvsBQP
namespace Stage4

open RealEnc Kitaev Lean.Grind Analytic

/-- Classical bit action of a permutation gate (`H` acts as the identity here; it is excluded
    by `HFree`). -/
def gbit {m : Nat} : QGate m → Bits m → Bits m
  | .x t => fun s => s.flip t
  | .cnot c t _ => fun s => if s.get c then s.flip t else s
  | .toffoli c1 c2 t _ _ => toffoliBit c1 c2 t
  | .h _ => id

def isH {m : Nat} : QGate m → Bool
  | .h _ => true
  | _ => false

/-- No Hadamard gates. -/
def HFree {m : Nat} (gs : List (QGate m)) : Prop := ∀ g ∈ gs, isH g = false

/-- Pull-back map: `(evalC gs ψ)(bs) = ψ(pullback gs bs)` for `H`-free `gs`. -/
def pullback {m : Nat} (gs : List (QGate m)) (bs : Bits m) : Bits m :=
  gs.foldr (fun g acc => gbit g acc) bs

/-- Forward classical run of the reversible circuit on a basis input. -/
def forward {m : Nat} (gs : List (QGate m)) (bs : Bits m) : Bits m :=
  gs.foldl (fun s g => gbit g s) bs

theorem applyQGate_perm {m : Nat} (g : QGate m) (hg : isH g = false) (st : QState m) :
    applyQGate g st = ⟨fun bs => st.amp (gbit g bs), st.hadamards⟩ := by
  cases g with
  | x t => rfl
  | cnot c t h =>
    show QState.mk _ _ = QState.mk _ _
    congr 1; funext bs; simp only [gbit]; split <;> rfl
  | toffoli c1 c2 t h1 h2 =>
    show QState.mk _ _ = QState.mk _ _
    congr 1; funext bs; simp only [gbit, toffoliBit]; split <;> rfl
  | h t => simp [isH] at hg

theorem evalC_perm {m : Nat} : ∀ (gs : List (QGate m)), HFree gs → ∀ ψ : CState m,
    evalC gs ψ = ⟨fun bs => ψ.re (pullback gs bs), fun bs => ψ.im (pullback gs bs), ψ.hadamards⟩
  | [], _, ψ => rfl
  | g :: gs, hH, ψ => by
    have hg : isH g = false := hH g List.mem_cons_self
    have hgs : HFree gs := fun g' h' => hH g' (List.mem_cons_of_mem _ h')
    show evalC gs (applyC g ψ) = _
    have e : applyC g ψ = ⟨fun bs => ψ.re (gbit g bs), fun bs => ψ.im (gbit g bs), ψ.hadamards⟩ := by
      unfold applyC
      rw [applyQGate_perm g hg, applyQGate_perm g hg]
    rw [e, evalC_perm gs hgs]
    rfl

theorem gbit_invol {m : Nat} (g : QGate m) (s : Bits m) : gbit g (gbit g s) = s := by
  cases g with
  | x t => exact Bits.flip_flip s t
  | cnot c t h =>
    simp only [gbit]
    by_cases hc : s.get c = true
    · have : (s.flip t).get c = true := by
        unfold Bits.flip; rw [Bits.get_set_ne s (Ne.symm h)]; exact hc
      simp [hc, this, Bits.flip_flip]
    · simp [hc]
  | toffoli c1 c2 t h1 h2 => exact toffoliBit_involutive c1 c2 t h1 h2 s
  | h t => rfl

theorem pullback_forward {m : Nat} : ∀ (gs : List (QGate m)) (bs : Bits m),
    pullback gs (forward gs bs) = bs
  | [], _ => rfl
  | g :: gs, bs => by
    show gbit g (pullback gs (forward gs (gbit g bs))) = bs
    rw [pullback_forward gs, gbit_invol]

/-- **Reduction of `ImplementsCtrl` to classical reversible computation (proved).**  An
    `H`-free gate list whose forward bit action fixes every control-`0` input and maps
    `|1, y⟩ ↦ |1, π y⟩` implements controlled-`U` for `πinv` a left inverse of `π`... (here:
    `π (πinv x) = x`). -/
theorem implementsCtrl_of_forward {m : Nat} (gs : List (QGate (m + 1)))
    (π πinv : Bits m → Bits m) (hH : HFree gs)
    (h0 : ∀ x, forward gs (.cons false x) = .cons false x)
    (h1 : ∀ y, forward gs (.cons true y) = .cons true (π y))
    (hinv : ∀ x, π (πinv x) = x) : ImplementsCtrl gs πinv := by
  intro ψ
  have p0 : ∀ x, pullback gs (.cons false x) = .cons false x := fun x => by
    conv => lhs; rw [← h0 x]
    exact pullback_forward gs _
  have p1 : ∀ x, pullback gs (.cons true x) = .cons true (πinv x) := fun x => by
    conv => lhs; rw [← hinv x, ← h1 (πinv x)]
    exact pullback_forward gs _
  rw [evalC_perm gs hH]
  unfold ctrlPerm
  congr 1 <;> funext bs <;> cases bs with
  | cons b x => cases b <;> simp [p0, p1]


theorem applyC_hadamards {m : Nat} (g : QGate m) (ψ : CState m) :
    (applyC g ψ).hadamards = ψ.hadamards + (if isH g then 1 else 0) := by
  cases g <;> rfl

/-- Number of `H` gates. -/
def countH {m : Nat} : List (QGate m) → Nat
  | [] => 0
  | g :: gs => (if isH g then 1 else 0) + countH gs

theorem evalC_hadamards {m : Nat} : ∀ (gs : List (QGate m)) (ψ : CState m),
    (evalC gs ψ).hadamards = ψ.hadamards + countH gs
  | [], ψ => rfl
  | g :: gs, ψ => by
    show (evalC gs (applyC g ψ)).hadamards = _
    rw [evalC_hadamards gs, applyC_hadamards]; simp only [countH]; omega

theorem hfree_of_countH {m : Nat} : ∀ gs : List (QGate m), countH gs = 0 → HFree gs
  | [], _ => fun _ h => by simp at h
  | g :: gs, h => by
    simp only [countH] at h
    intro g' hg'
    rcases List.mem_cons.mp hg' with e | e
    · subst e; revert h; cases isH g' <;> simp
    · exact hfree_of_countH gs (by omega) g' e

/-- **`ImplementsCtrl` forces an `H`-free circuit (proved).** -/
theorem implementsCtrl_hfree {m : Nat} (gs : List (QGate (m + 1))) (πinv : Bits m → Bits m)
    (h : ImplementsCtrl gs πinv) : HFree gs := by
  have := congrArg CState.hadamards (h ⟨fun _ => 0, fun _ => 0, 0⟩)
  rw [evalC_hadamards] at this
  exact hfree_of_countH gs (by simp [ctrlPerm] at this; omega)

/-! ### OPEN statements for Stage 4 (unused; nothing assumes them) -/

/-- OPEN (obstruction, flagged).  No exact ancilla-free controlled circuit exists for
    `mulInvPerm 21 11 0 5` (odd permutation vs. even gates; see the module docstring).  A
    proof needs permutation parity (sign) on `Bits m` and the evenness of `X`/`CNOT`/`Toffoli`
    on `≥ 4` wires. -/
def AncillaFreeObstructionOpen : Prop :=
  ∀ gs : List (QGate (5 + 1)), ¬ ImplementsCtrl gs (mulInvPerm 21 11 0 5)

/-- Clean-ancilla specification of a controlled modular multiplier on `k` leading ancilla wires
    (`Bits.padZeros` puts the zeros in front): forward bit action fixes control `0`
    on every input and maps `|1, 0^k, x⟩ ↦ |1, 0^k, π x⟩`. -/
def CleanCtrlSpec {w : Nat} (k : Nat) (gs : List (QGate (w + k + 1))) (π : Bits w → Bits w) :
    Prop :=
  HFree gs ∧ (∀ x, forward gs (.cons false x) = .cons false x) ∧
    ∀ x : Bits w, forward gs (.cons true (x.padZeros k)) = .cons true ((π x).padZeros k)

/-- Forward modular multiplication `x ↦ a^(2^j) x mod N` on `x < N` (identity on `x ≥ N`);
    `mulInvPerm N a j w` is its inverse for `a` coprime to `N`. -/
def mulPerm (N a j w : Nat) (x : Bits w) : Bits w :=
  if bitsNat x < N then natBits w ((a ^ (2 ^ j) * bitsNat x) % N) else x

/-- OPEN (Stage 3 with clean ancillas; Stage 4 item 1, interface half).  The single-run bound
    of `stage3_single_run`, part (i), for circuits meeting only the clean-ancilla spec.  Needs
    a per-test version of `kitaev_composition` (each test with its own permutation agreeing with
    `πinv^(2^j)` on the orbit of `|0^k, 1⟩`) plus the `OnOrbit` support lemmas of
    `KitaevJoint`. -/
def KitaevCleanAncillaOpen : Prop :=
  ∀ (F : Type) [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
    [OrderedRing F] (T : TrigModel F) (N a w k : Nat), 2 ≤ N → N ≤ 2 ^ w → IsGoodBase N a →
    ∀ ctrlU : Nat → List (QGate (w + k + 1)),
      (∀ j, CleanCtrlSpec k (ctrlU j) (mulPerm N a j w)) →
      ∀ S μ : Nat, 24 * numLevels N ≤ 2 ^ μ → 256 * μ ≤ S →
      letI := Lean.Grind.Semiring.natCast (α := F)
      (5 / 6 : F) * ((1 / (ord a N : F)) *
          fsum (fun s => (ind (0 < s ∧ Nat.gcd s (ord a N) = 1) : F)) (ord a N)) ≤
        ssum (kitSched S (numLevels N)).length (fun os =>
          ((branchWeightK (kitSched S (numLevels N)).length os
              (evalQGates (buildK (fun k' => ctrlU (Nat.log2 k')) (kitSched S (numLevels N)))
                (inputK (kitSched S (numLevels N)).length
                  (CState.basis ((natBits w 1).padZeros k)))) : Nat) : F) /
            (((2 ^ (evalQGates (buildK (fun k' => ctrlU (Nat.log2 k')) (kitSched S (numLevels N)))
                (inputK (kitSched S (numLevels N)).length
                  (CState.basis ((natBits w 1).padZeros k)))).hadamards : Nat)) : F) *
          ind (KitSuccess T (ord a N) S (numLevels N) os))

/-- OPEN (Stage 4 item 1, arithmetic half).  Polynomial-size clean-ancilla controlled modular
    multipliers.  (For a UNIFORM family the circuit must take `N` and `a` from input registers
    rather than hard-coding them; this statement is the weaker hard-coded version.) -/
def ModMulCircuitOpen : Prop :=
  ∃ (k : Nat → Nat) (ctrlU : (N a j w : Nat) → List (QGate (w + k w + 1))) (c d : Nat),
    ∀ N a j w, 2 ≤ N → N ≤ 2 ^ w → Nat.Coprime a N →
      (ctrlU N a j w).length ≤ c * (w + j + 1) ^ d ∧
      CleanCtrlSpec (k w) (ctrlU N a j w) (mulPerm N a j w)

/-- Self-delimiting encoding of a pair `(N, k)`. -/
def pairBits (N k : Nat) : List Bool :=
  (encodeNatBits N).flatMap (fun b => [true, b]) ++ [false, false] ++ encodeNatBits k

/-- Decision version of factoring: `N` has a nontrivial factor `≤ k`. -/
def FactoringLang : Language := fun x =>
  ∃ N k, x = pairBits N k ∧ ∃ d, 2 ≤ d ∧ d ≤ k ∧ d < N ∧ d ∣ N

/-- OPEN (Stage 4 headline).  Factoring (decision version) is in P-uniform `BQP`.  Not proved:
    see `Stage4Interface.lean` docstring and the Stage 4 status in the README. -/
def FactoringInUniformBQPOpen : Prop := BQP Uniformity.pUniform FactoringLang

end Stage4
end PvsBQP
