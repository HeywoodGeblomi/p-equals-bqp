import InterferenceAttackCore
import SparseHadamardAttack

/-!
# Final Interference Attack — Core Semantics, BPP Decomposition & Feynman Path-Sum

This module strengthens the classical simulation & reduction core of `p-equals-bqp` in
three directions:

1. **Exact quantum backward causal light-cone pruning (`pruneBackwardCone`)**:
   Walks gates backward from `live = {c.output}`, keeping a gate iff it touches at least
   one live qubit (and adding all qubits touched by a kept gate to `live`).
   Proves exact reduced-density-matrix preservation (`RDMEq`), exact acceptance-weight
   preservation (`pruneBackwardCone_acceptWeight`), decision preservation, and monotonicity
   of `gates.length`, `hCount`, `toffoliCount`, and `postHToffoliCount`.
   Also defines composed normalizers `normalizeConeH := pruneBackwardCone ∘ reduceH` and
   `normalizeConeHT := pruneBackwardCone ∘ reduceHT`.

2. **Exact BPP-vs-Interference structural decomposition (`UniformBPP`)**:
   Formalizes `UniformBPP` inside the exact `QuantumCircuit` model (a single non-interleaved
   prefix layer of Hadamards on distinct ancillas followed by a Hadamard-free classical
   `{X, CNOT, Toffoli}` circuit), proves `UniformP ⊆ UniformBPP ⊆ UniformBQP`, and proves
   the exact two-factor decomposition
     `P_eq_BQP_uniform ↔ DerandomizationOpen ∧ DeinterferenceOpen`.

3. **Exact `ℤ`-valued Feynman path-sum representation (`feynmanAmp`)**:
   Proves that for every `{X, CNOT, Toffoli, H}` circuit, every exact dyadic amplitude
   `(evalQGates gs (basisState s0)).amp target` equals the exact `±1` integer Feynman
   path sum over `Bits (hCount gs)`, yielding `acceptWeight_eq_feynmanAcceptWeight`.
-/

namespace PvsBQP
namespace FinalInterferenceAttack

open PvsBQP.SparseHadamardAttack
open PvsBQP.InterferenceAttack

/-! ## 1. Elementary `Bits` & `sumOverInt` Infrastructure -/

theorem Bits.ext {m : Nat} {a b : Bits m} (h : ∀ q : Fin m, a.get q = b.get q) : a = b := by
  induction a with
  | nil =>
    cases b with
    | nil => rfl
  | cons x xs ih =>
    cases b with
    | cons y ys =>
      have h0 : x = y := h ⟨0, Nat.zero_lt_succ _⟩
      have hr : xs = ys := ih (fun q => h q.succ)
      rw [h0, hr]

def Bits.allFalse : (m : Nat) → Bits m
  | 0 => .nil
  | m + 1 => .cons false (Bits.allFalse m)

/-- Exact integer sum over all `2^m` computational basis states. -/
def sumOverInt : (m : Nat) → (Bits m → Int) → Int
  | 0, f => f .nil
  | m + 1, f =>
    sumOverInt m (fun bs => f (.cons false bs)) +
    sumOverInt m (fun bs => f (.cons true bs))

theorem sumOverInt_congr {m : Nat} {f g : Bits m → Int} (h : ∀ bs, f bs = g bs) :
    sumOverInt m f = sumOverInt m g := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
    simp only [sumOverInt]
    rw [ih (fun bs => h (.cons false bs)), ih (fun bs => h (.cons true bs))]

theorem sumOverInt_zero {m : Nat} : sumOverInt m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumOverInt, ih]

theorem sumOverInt_add {m : Nat} (f g : Bits m → Int) :
    sumOverInt m (fun bs => f bs + g bs) = sumOverInt m f + sumOverInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverInt, ih]
    omega

theorem sumOverInt_sub {m : Nat} (f g : Bits m → Int) :
    sumOverInt m (fun bs => f bs - g bs) = sumOverInt m f - sumOverInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverInt, ih]
    omega

theorem sumOverInt_mul_left {m : Nat} (c : Int) (f : Bits m → Int) :
    sumOverInt m (fun bs => c * f bs) = c * sumOverInt m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverInt, ih, Int.mul_add]

theorem sumOver_toInt (m : Nat) (f : Bits m → Nat) :
    (sumOver m f : Int) = sumOverInt m (fun bs => (f bs : Int)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOver, sumOverInt, Int.natCast_add, ih]

theorem sumOverInt_split {m : Nat} (t : Fin m) (f : Bits m → Int) :
    sumOverInt m f =
      sumOverInt m (fun bs => if bs.get t then 0 else f (bs.set t false) + f (bs.set t true)) := by
  induction m with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    cases t with
    | mk idx hidx =>
      cases idx with
      | zero =>
        simp only [sumOverInt, Bits.get, Bits.set, Bool.false_eq_true, ↓reduceIte,
          sumOverInt_zero, Int.add_zero, sumOverInt_add]
      | succ k =>
        simp only [sumOverInt, Bits.get, Bits.set]
        rw [ih ⟨k, Nat.lt_of_succ_lt_succ hidx⟩ (fun bs => f (.cons false bs)),
            ih ⟨k, Nat.lt_of_succ_lt_succ hidx⟩ (fun bs => f (.cons true bs))]

theorem sumOverInt_double_half {m : Nat} (t : Fin m) (f : Bits m → Int)
    (hIndep : ∀ bs : Bits m, f (bs.set t true) = f (bs.set t false)) :
    sumOverInt m f = 2 * sumOverInt m (fun bs => if bs.get t then 0 else f (bs.set t false)) := by
  rw [sumOverInt_split t f, ← sumOverInt_mul_left]
  apply sumOverInt_congr
  intro bs
  cases bs.get t with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hIndep bs]
    omega

theorem sumOverInt_flip {m : Nat} (t : Fin m) (f : Bits m → Int) :
    sumOverInt m (fun bs => f (bs.flip t)) = sumOverInt m f := by
  rw [sumOverInt_split t (fun bs => f (bs.flip t)), sumOverInt_split t f]
  apply sumOverInt_congr
  intro bs
  cases bs.get t with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bits.flip, Bits.get_set_same,
      Bool.not_false, Bool.not_true, Bits.set_set_same]
    omega

theorem sumOverInt_cnot {m : Nat} (c t : Fin m) (h : c ≠ t) (f : Bits m → Int) :
    sumOverInt m (fun bs => f (if bs.get c then bs.flip t else bs)) = sumOverInt m f := by
  rw [sumOverInt_split t (fun bs => f (if bs.get c then bs.flip t else bs)), sumOverInt_split t f]
  apply sumOverInt_congr
  intro bs
  cases bs.get t with
  | true => rfl
  | false =>
    have hcF : (bs.set t false).get c = bs.get c := Bits.get_set_ne bs h.symm false
    have hcT : (bs.set t true).get c = bs.get c := Bits.get_set_ne bs h.symm true
    simp only [Bool.false_eq_true, ↓reduceIte, hcF, hcT]
    cases bs.get c with
    | false => rfl
    | true =>
      simp only [↓reduceIte, Bits.flip, Bits.get_set_same, Bool.not_false, Bool.not_true,
        Bits.set_set_same]
      omega

theorem sumOverInt_toffoli {m : Nat} (c1 c2 t : Fin m) (h1 : c1 ≠ t) (h2 : c2 ≠ t)
    (f : Bits m → Int) :
    sumOverInt m (fun bs => f (if bs.get c1 && bs.get c2 then bs.flip t else bs)) =
      sumOverInt m f := by
  rw [sumOverInt_split t (fun bs => f (if bs.get c1 && bs.get c2 then bs.flip t else bs)),
      sumOverInt_split t f]
  apply sumOverInt_congr
  intro bs
  cases bs.get t with
  | true => rfl
  | false =>
    have hc1F : (bs.set t false).get c1 = bs.get c1 := Bits.get_set_ne bs h1.symm false
    have hc1T : (bs.set t true).get c1 = bs.get c1 := Bits.get_set_ne bs h1.symm true
    have hc2F : (bs.set t false).get c2 = bs.get c2 := Bits.get_set_ne bs h2.symm false
    have hc2T : (bs.set t true).get c2 = bs.get c2 := Bits.get_set_ne bs h2.symm true
    simp only [Bool.false_eq_true, ↓reduceIte, hc1F, hc1T, hc2F, hc2T]
    cases (bs.get c1 && bs.get c2) with
    | false => rfl
    | true =>
      simp only [↓reduceIte, Bits.flip, Bits.get_set_same, Bool.not_false, Bool.not_true,
        Bits.set_set_same]
      omega

theorem int_hadamard_inner (a b c d : Int) :
    (a + b) * (c + d) + (a - b) * (c - d) = 2 * (a * c + b * d) := by
  have h1 : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : (a - b) * (c - d) = a * c - a * d - b * c + b * d := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [h1, h2, Int.mul_add]
  omega

/-! ## 2. Exact Quantum Backward Causal Light-Cone Pruning (`pruneBackwardCone`) -/

/-- Whether gate `g` touches qubit `q` (either as target or as a control). -/
def gateTouches {m : Nat} (g : QGate m) (q : Fin m) : Bool :=
  match g with
  | .x t => decide (q = t)
  | .cnot c t _ => decide (q = c) || decide (q = t)
  | .toffoli c1 c2 t _ _ => decide (q = c1) || decide (q = c2) || decide (q = t)
  | .h t => decide (q = t)

/-- Whether gate `g` touches at least one qubit in `live`. -/
def gateTouchesLive {m : Nat} (g : QGate m) (live : Fin m → Bool) : Bool :=
  match g with
  | .x t => live t
  | .cnot c t _ => live c || live t
  | .toffoli c1 c2 t _ _ => live c1 || live c2 || live t
  | .h t => live t

theorem gateTouchesLive_false_iff {m : Nat} (g : QGate m) (live : Fin m → Bool) :
    gateTouchesLive g live = false ↔ ∀ q, gateTouches g q = true → live q = false := by
  cases g with
  | x t =>
    simp only [gateTouchesLive, gateTouches, decide_eq_true_eq]
    constructor
    · intro h q hq; subst hq; exact h
    · intro h; exact h t rfl
  | h t =>
    simp only [gateTouchesLive, gateTouches, decide_eq_true_eq]
    constructor
    · intro h q hq; subst hq; exact h
    · intro h; exact h t rfl
  | cnot c t _ =>
    simp only [gateTouchesLive, gateTouches, Bool.or_eq_false_iff, Bool.or_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hc, ht⟩ q (rfl | rfl) <;> assumption
    · intro h; exact ⟨h c (Or.inl rfl), h t (Or.inr rfl)⟩
  | toffoli c1 c2 t _ _ =>
    simp only [gateTouchesLive, gateTouches, Bool.or_eq_false_iff, Bool.or_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, ht⟩ q ((rfl | rfl) | rfl) <;> assumption
    · intro h
      exact ⟨⟨h c1 (Or.inl (Or.inl rfl)), h c2 (Or.inl (Or.inr rfl))⟩, h t (Or.inr rfl)⟩

/-- Add all qubits touched by `g` to `live`. -/
def addTouched {m : Nat} (g : QGate m) (live : Fin m → Bool) : Fin m → Bool :=
  fun q => live q || gateTouches g q

/-- Backward light-cone pass: returns `(keptGates, liveBefore)`. -/
def pruneBackwardConeAux {m : Nat} :
    List (QGate m) → (Fin m → Bool) → List (QGate m) × (Fin m → Bool)
  | [], live => ([], live)
  | g :: rest, live =>
    let (rest', liveAfter) := pruneBackwardConeAux rest live
    if gateTouchesLive g liveAfter then
      (g :: rest', addTouched g liveAfter)
    else
      (rest', liveAfter)

/-- Prune all gates outside the exact quantum backward causal light-cone of `out`. -/
def pruneBackwardConeGates {m : Nat} (out : Fin m) (gs : List (QGate m)) : List (QGate m) :=
  (pruneBackwardConeAux gs (fun q => decide (q = out))).1

/-- Exact quantum backward causal light-cone pruning compiler on circuits. -/
def pruneBackwardCone {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n where
  ancillas := c.ancillas
  gates := pruneBackwardConeGates c.output c.gates
  output := c.output

/-- Merge live qubits from `u` with environment qubits from `env`. -/
def mergeBits : {m : Nat} → (Fin m → Bool) → Bits m → Bits m → Bits m
  | 0, _, .nil, .nil => .nil
  | _ + 1, live, .cons u ur, .cons e er =>
    .cons (if live ⟨0, Nat.zero_lt_succ _⟩ then u else e)
      (mergeBits (fun i => live i.succ) ur er)

theorem mergeBits_get {m : Nat} (live : Fin m → Bool) (u e : Bits m) (q : Fin m) :
    (mergeBits live u e).get q = if live q then u.get q else e.get q := by
  induction m with
  | zero => exact Fin.elim0 q
  | succ m ih =>
    cases u with
    | cons u0 ur =>
      cases e with
      | cons e0 er =>
        cases q with
        | mk idx hidx =>
          cases idx with
          | zero => rfl
          | succ k =>
            exact ih (fun i => live i.succ) ur er ⟨k, Nat.lt_of_succ_lt_succ hidx⟩

theorem mergeBits_set_live {m : Nat} (live : Fin m → Bool) (u e : Bits m) (q : Fin m)
    (hq : live q = true) (v : Bool) :
    (mergeBits live u e).set q v = mergeBits live (u.set q v) e := by
  apply Bits.ext
  intro i
  by_cases hi : i = q
  · subst hi; simp [Bits.get_set_same, mergeBits_get, hq]
  · rw [Bits.get_set_ne _ (Ne.symm hi), mergeBits_get, mergeBits_get,
      Bits.get_set_ne _ (Ne.symm hi)]

theorem mergeBits_set_env {m : Nat} (live : Fin m → Bool) (u e : Bits m) (q : Fin m)
    (hq : live q = false) (v : Bool) :
    (mergeBits live u e).set q v = mergeBits live u (e.set q v) := by
  apply Bits.ext
  intro i
  by_cases hi : i = q
  · subst hi; simp [Bits.get_set_same, mergeBits_get, hq]
  · rw [Bits.get_set_ne _ (Ne.symm hi), mergeBits_get, mergeBits_get,
      Bits.get_set_ne _ (Ne.symm hi)]

theorem mergeBits_flip_live {m : Nat} (live : Fin m → Bool) (u e : Bits m) (q : Fin m)
    (hq : live q = true) :
    (mergeBits live u e).flip q = mergeBits live (u.flip q) e := by
  unfold Bits.flip
  rw [mergeBits_get, hq]; simp only [↓reduceIte]; exact mergeBits_set_live live u e q hq _

theorem mergeBits_flip_env {m : Nat} (live : Fin m → Bool) (u e : Bits m) (q : Fin m)
    (hq : live q = false) :
    (mergeBits live u e).flip q = mergeBits live u (e.flip q) := by
  unfold Bits.flip
  rw [mergeBits_get, hq]; simp only [Bool.false_eq_true, ↓reduceIte]; exact mergeBits_set_env live u e q hq _

/-- Unnormalized exact integer reduced density matrix entry on `live`. -/
def rdm {m : Nat} (live : Fin m → Bool) (st : QState m) (u w : Bits m) : Int :=
  sumOverInt m (fun env => st.amp (mergeBits live u env) * st.amp (mergeBits live w env))

/-- Equality of normalized reduced density matrices on `live`. -/
def RDMEq {m : Nat} (live : Fin m → Bool) (s1 s2 : QState m) : Prop :=
  ∀ u w : Bits m,
    rdm live s1 u w * ((2 ^ s2.hadamards : Nat) : Int) =
    rdm live s2 u w * ((2 ^ s1.hadamards : Nat) : Int)

theorem RDMEq.refl {m : Nat} (live : Fin m → Bool) (s : QState m) : RDMEq live s s :=
  fun _ _ => rfl

theorem RDMEq.trans {m : Nat} {live : Fin m → Bool} {s1 s2 s3 : QState m}
    (h12 : RDMEq live s1 s2) (h23 : RDMEq live s2 s3) : RDMEq live s1 s3 := by
  intro u w
  have hpow : ((2 ^ s2.hadamards : Nat) : Int) ≠ 0 := by
    have hp : 0 < 2 ^ s2.hadamards := Nat.pow_pos (by decide : 0 < 2)
    omega
  apply Int.eq_of_mul_eq_mul_right hpow
  calc rdm live s1 u w * (2 ^ s3.hadamards : Nat) * (2 ^ s2.hadamards : Nat)
      = (rdm live s1 u w * (2 ^ s2.hadamards : Nat)) * (2 ^ s3.hadamards : Nat) := by
        rw [Int.mul_assoc, Int.mul_comm ((2 ^ s3.hadamards : Nat) : Int), ← Int.mul_assoc]
    _ = (rdm live s2 u w * (2 ^ s1.hadamards : Nat)) * (2 ^ s3.hadamards : Nat) := by
        rw [h12 u w]
    _ = (rdm live s2 u w * (2 ^ s3.hadamards : Nat)) * (2 ^ s1.hadamards : Nat) := by
        rw [Int.mul_assoc, Int.mul_comm ((2 ^ s1.hadamards : Nat) : Int), ← Int.mul_assoc]
    _ = (rdm live s3 u w * (2 ^ s2.hadamards : Nat)) * (2 ^ s1.hadamards : Nat) := by
        rw [h23 u w]
    _ = rdm live s3 u w * (2 ^ s1.hadamards : Nat) * (2 ^ s2.hadamards : Nat) := by
        rw [Int.mul_assoc, Int.mul_comm ((2 ^ s2.hadamards : Nat) : Int), ← Int.mul_assoc]

theorem mergeBits_add_one {m : Nat} (live : Fin m → Bool) (q : Fin m) (hq : live q = false)
    (u env : Bits m) (b : Bool) :
    mergeBits live u (env.set q b) =
      mergeBits (fun i => live i || decide (i = q)) (u.set q b) env := by
  apply Bits.ext
  intro i
  by_cases hi : i = q
  · subst hi
    simp only [mergeBits_get, hq, Bool.false_eq_true, ↓reduceIte, Bits.get_set_same,
      Bool.false_or, decide_true]
  · simp only [mergeBits_get, Bits.get_set_ne _ (Ne.symm hi), decide_eq_false hi, Bool.or_false]

/-- Partial trace over a single qubit `q ∉ live`: exact integer identity. -/
theorem rdm_trace_one {m : Nat} (live : Fin m → Bool) (q : Fin m) (hq : live q = false)
    (st : QState m) (u w : Bits m) :
    2 * rdm live st u w =
      rdm (fun i => live i || decide (i = q)) st (u.set q false) (w.set q false) +
      rdm (fun i => live i || decide (i = q)) st (u.set q true) (w.set q true) := by
  let live' : Fin m → Bool := fun i => live i || decide (i = q)
  have hL : rdm live st u w =
      sumOverInt m (fun env => if env.get q then 0 else
        st.amp (mergeBits live' (u.set q false) env) *
          st.amp (mergeBits live' (w.set q false) env) +
        st.amp (mergeBits live' (u.set q true) env) *
          st.amp (mergeBits live' (w.set q true) env)) := by
    unfold rdm
    rw [sumOverInt_split q]
    apply sumOverInt_congr
    intro env
    cases env.get q with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte,
        mergeBits_add_one live q hq u env false, mergeBits_add_one live q hq w env false,
        mergeBits_add_one live q hq u env true, mergeBits_add_one live q hq w env true]
      rfl
  have hIndep : ∀ b : Bool, ∀ env : Bits m,
      st.amp (mergeBits live' (u.set q b) (env.set q true)) *
        st.amp (mergeBits live' (w.set q b) (env.set q true)) =
      st.amp (mergeBits live' (u.set q b) (env.set q false)) *
        st.amp (mergeBits live' (w.set q b) (env.set q false)) := by
    intro b env
    have hq' : live' q = true := by simp [live']
    have heq : ∀ x : Bits m, mergeBits live' x (env.set q true) = mergeBits live' x (env.set q false) := by
      intro x
      apply Bits.ext
      intro i
      by_cases hi : i = q
      · subst hi; simp [mergeBits_get, hq']
      · simp [mergeBits_get, Bits.get_set_ne _ (Ne.symm hi)]
    rw [heq, heq]
  have hR0 : rdm live' st (u.set q false) (w.set q false) =
      2 * sumOverInt m (fun env => if env.get q then 0 else
        st.amp (mergeBits live' (u.set q false) env) *
          st.amp (mergeBits live' (w.set q false) env)) := by
    unfold rdm
    rw [sumOverInt_double_half q _ (hIndep false)]
    congr 1
    apply sumOverInt_congr
    intro env
    cases h : env.get q with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hset : env.set q false = env := by rw [← h, Bits.set_get]
      rw [hset]
  have hR1 : rdm live' st (u.set q true) (w.set q true) =
      2 * sumOverInt m (fun env => if env.get q then 0 else
        st.amp (mergeBits live' (u.set q true) env) *
          st.amp (mergeBits live' (w.set q true) env)) := by
    unfold rdm
    rw [sumOverInt_double_half q _ (hIndep true)]
    congr 1
    apply sumOverInt_congr
    intro env
    cases h : env.get q with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hset : env.set q false = env := by rw [← h, Bits.set_get]
      rw [hset]
  rw [hR0, hR1, hL, ← Int.mul_add, ← sumOverInt_add]
  congr 1
  apply sumOverInt_congr
  intro env
  cases env.get q <;> simp

/-- Tracing out a single qubit preserves `RDMEq`. -/
theorem RDMEq.drop_one {m : Nat} {live : Fin m → Bool} (q : Fin m) {s1 s2 : QState m}
    (h : RDMEq (fun i => live i || decide (i = q)) s1 s2) :
    RDMEq live s1 s2 := by
  by_cases hq : live q = true
  · have hmask : (fun i => live i || decide (i = q)) = live := by
      funext i
      by_cases hi : i = q
      · subst hi; simp [hq]
      · simp [hi]
    rwa [hmask] at h
  · have hqf : live q = false := by cases hx : live q <;> simp_all
    intro u w
    have h2 : (2 : Int) ≠ 0 := by decide
    apply Int.eq_of_mul_eq_mul_left h2
    calc 2 * (rdm live s1 u w * (2 ^ s2.hadamards : Nat))
        = (2 * rdm live s1 u w) * (2 ^ s2.hadamards : Nat) := (Int.mul_assoc ..).symm
      _ = (rdm (fun i => live i || decide (i = q)) s1 (u.set q false) (w.set q false) +
           rdm (fun i => live i || decide (i = q)) s1 (u.set q true) (w.set q true)) *
          (2 ^ s2.hadamards : Nat) := by rw [rdm_trace_one live q hqf]
      _ = rdm (fun i => live i || decide (i = q)) s1 (u.set q false) (w.set q false) *
            (2 ^ s2.hadamards : Nat) +
          rdm (fun i => live i || decide (i = q)) s1 (u.set q true) (w.set q true) *
            (2 ^ s2.hadamards : Nat) := Int.add_mul ..
      _ = rdm (fun i => live i || decide (i = q)) s2 (u.set q false) (w.set q false) *
            (2 ^ s1.hadamards : Nat) +
          rdm (fun i => live i || decide (i = q)) s2 (u.set q true) (w.set q true) *
            (2 ^ s1.hadamards : Nat) := by rw [h, h]
      _ = (rdm (fun i => live i || decide (i = q)) s2 (u.set q false) (w.set q false) +
           rdm (fun i => live i || decide (i = q)) s2 (u.set q true) (w.set q true)) *
          (2 ^ s1.hadamards : Nat) := (Int.add_mul ..).symm
      _ = (2 * rdm live s2 u w) * (2 ^ s1.hadamards : Nat) := by rw [← rdm_trace_one live q hqf]
      _ = 2 * (rdm live s2 u w * (2 ^ s1.hadamards : Nat)) := Int.mul_assoc ..

/-- A gate completely disjoint from `live` leaves the reduced density matrix on `live` invariant. -/
theorem RDMEq_disjoint_gate {m : Nat} (live : Fin m → Bool) (g : QGate m)
    (hdisj : gateTouchesLive g live = false) (st : QState m) :
    RDMEq live (applyQGate g st) st := by
  cases g with
  | x t =>
    have ht : live t = false := hdisj
    intro u w
    have hrdm : rdm live (applyQGate (.x t) st) u w = rdm live st u w := by
      unfold rdm applyQGate
      dsimp only
      have := sumOverInt_flip t (fun env => st.amp (mergeBits live u env) * st.amp (mergeBits live w env))
      rw [← this]
      apply sumOverInt_congr
      intro env
      rw [mergeBits_flip_env live u env t ht, mergeBits_flip_env live w env t ht]
    rw [hrdm]; simp only [applyQGate]
  | cnot c t hct =>
    simp only [gateTouchesLive, Bool.or_eq_false_iff] at hdisj
    obtain ⟨hc, ht⟩ := hdisj
    intro u w
    have hrdm : rdm live (applyQGate (.cnot c t hct) st) u w = rdm live st u w := by
      unfold rdm applyQGate
      dsimp only
      have := sumOverInt_cnot c t hct (fun env => st.amp (mergeBits live u env) * st.amp (mergeBits live w env))
      rw [← this]
      apply sumOverInt_congr
      intro env
      rw [mergeBits_get live u env c, mergeBits_get live w env c, hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases env.get c with
      | false => rfl
      | true =>
        simp only [↓reduceIte, mergeBits_flip_env live u env t ht, mergeBits_flip_env live w env t ht]
    rw [hrdm]; simp only [applyQGate]
  | toffoli c1 c2 t h1 h2 =>
    simp only [gateTouchesLive, Bool.or_eq_false_iff] at hdisj
    obtain ⟨⟨hc1, hc2⟩, ht⟩ := hdisj
    intro u w
    have hrdm : rdm live (applyQGate (.toffoli c1 c2 t h1 h2) st) u w = rdm live st u w := by
      unfold rdm applyQGate
      dsimp only
      have := sumOverInt_toffoli c1 c2 t h1 h2
        (fun env => st.amp (mergeBits live u env) * st.amp (mergeBits live w env))
      rw [← this]
      apply sumOverInt_congr
      intro env
      rw [mergeBits_get live u env c1, mergeBits_get live w env c1, hc1,
          mergeBits_get live u env c2, mergeBits_get live w env c2, hc2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases (env.get c1 && env.get c2) with
      | false => rfl
      | true =>
        simp only [↓reduceIte, mergeBits_flip_env live u env t ht, mergeBits_flip_env live w env t ht]
    rw [hrdm]; simp only [applyQGate]
  | h t =>
    have ht : live t = false := hdisj
    intro u w
    have hrdm : rdm live (applyQGate (.h t) st) u w = 2 * rdm live st u w := by
      unfold rdm applyQGate
      dsimp only
      rw [sumOverInt_split t (fun env =>
          (if (mergeBits live u env).get t then st.amp ((mergeBits live u env).set t false) - st.amp ((mergeBits live u env).set t true)
           else st.amp ((mergeBits live u env).set t false) + st.amp ((mergeBits live u env).set t true)) *
          (if (mergeBits live w env).get t then st.amp ((mergeBits live w env).set t false) - st.amp ((mergeBits live w env).set t true)
           else st.amp ((mergeBits live w env).set t false) + st.amp ((mergeBits live w env).set t true))),
        sumOverInt_split t (fun env => st.amp (mergeBits live u env) * st.amp (mergeBits live w env)),
        ← sumOverInt_mul_left]
      apply sumOverInt_congr
      intro env
      cases env.get t with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte,
          mergeBits_get live u (env.set t false) t, mergeBits_get live w (env.set t false) t,
          mergeBits_get live u (env.set t true) t, mergeBits_get live w (env.set t true) t,
          ht, Bits.get_set_same,
          mergeBits_set_env live u _ t ht, mergeBits_set_env live w _ t ht,
          Bits.set_set_same]
        exact int_hadamard_inner _ _ _ _
    rw [hrdm]
    simp only [applyQGate, Nat.pow_succ, Int.natCast_mul]
    rw [Int.mul_assoc, Int.mul_comm (2 : Int) (rdm live st u w * ((2 ^ st.hadamards : Nat) : Int)),
        ← Int.mul_assoc]
    rfl

/-- A gate acting entirely inside `live` preserves `RDMEq live`. -/
theorem RDMEq_inside_gate {m : Nat} (live : Fin m → Bool) (g : QGate m)
    (hinside : ∀ q, gateTouches g q = true → live q = true)
    {s1 s2 : QState m} (heq : RDMEq live s1 s2) :
    RDMEq live (applyQGate g s1) (applyQGate g s2) := by
  cases g with
  | x t =>
    have ht : live t = true := hinside t (by simp [gateTouches])
    intro u w
    have hrdm : ∀ s : QState m, rdm live (applyQGate (.x t) s) u w = rdm live s (u.flip t) (w.flip t) := by
      intro s
      unfold rdm applyQGate
      dsimp only
      apply sumOverInt_congr
      intro env
      rw [mergeBits_flip_live live u env t ht, mergeBits_flip_live live w env t ht]
    rw [hrdm, hrdm]; simp only [applyQGate]
    exact heq (u.flip t) (w.flip t)
  | cnot c t hct =>
    have hc : live c = true := hinside c (by simp [gateTouches])
    have ht : live t = true := hinside t (by simp [gateTouches])
    intro u w
    have hrdm : ∀ s : QState m, rdm live (applyQGate (.cnot c t hct) s) u w =
        rdm live s (if u.get c then u.flip t else u) (if w.get c then w.flip t else w) := by
      intro s
      unfold rdm applyQGate
      dsimp only
      apply sumOverInt_congr
      intro env
      rw [mergeBits_get live u env c, mergeBits_get live w env c, hc]
      simp only [↓reduceIte]
      cases u.get c <;> cases w.get c <;>
        simp [mergeBits_flip_live live _ env t ht]
    rw [hrdm, hrdm]; simp only [applyQGate]
    exact heq _ _
  | toffoli c1 c2 t h1 h2 =>
    have hc1 : live c1 = true := hinside c1 (by simp [gateTouches])
    have hc2 : live c2 = true := hinside c2 (by simp [gateTouches])
    have ht : live t = true := hinside t (by simp [gateTouches])
    intro u w
    have hrdm : ∀ s : QState m, rdm live (applyQGate (.toffoli c1 c2 t h1 h2) s) u w =
        rdm live s (if u.get c1 && u.get c2 then u.flip t else u)
                   (if w.get c1 && w.get c2 then w.flip t else w) := by
      intro s
      unfold rdm applyQGate
      dsimp only
      apply sumOverInt_congr
      intro env
      rw [mergeBits_get live u env c1, mergeBits_get live w env c1, hc1,
          mergeBits_get live u env c2, mergeBits_get live w env c2, hc2]
      simp only [↓reduceIte]
      cases (u.get c1 && u.get c2) <;> cases (w.get c1 && w.get c2) <;>
        simp [mergeBits_flip_live live _ env t ht]
    rw [hrdm, hrdm]; simp only [applyQGate]
    exact heq _ _
  | h t =>
    have ht : live t = true := hinside t (by simp [gateTouches])
    intro u w
    have hrdm : ∀ s : QState m, rdm live (applyQGate (.h t) s) u w =
        (if u.get t then
          (if w.get t then
            rdm live s (u.set t false) (w.set t false) -
            rdm live s (u.set t false) (w.set t true) -
            rdm live s (u.set t true) (w.set t false) +
            rdm live s (u.set t true) (w.set t true)
          else
            rdm live s (u.set t false) (w.set t false) +
            rdm live s (u.set t false) (w.set t true) -
            rdm live s (u.set t true) (w.set t false) -
            rdm live s (u.set t true) (w.set t true))
        else
          (if w.get t then
            rdm live s (u.set t false) (w.set t false) -
            rdm live s (u.set t false) (w.set t true) +
            rdm live s (u.set t true) (w.set t false) -
            rdm live s (u.set t true) (w.set t true)
          else
            rdm live s (u.set t false) (w.set t false) +
            rdm live s (u.set t false) (w.set t true) +
            rdm live s (u.set t true) (w.set t false) +
            rdm live s (u.set t true) (w.set t true))) := by
      intro s
      unfold rdm applyQGate
      dsimp only
      cases hu : u.get t <;> cases hw : w.get t <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, ← sumOverInt_add, ← sumOverInt_sub]
        apply sumOverInt_congr
        intro env
        rw [mergeBits_get live u env t, mergeBits_get live w env t, ht, hu, hw]
        simp only [Bool.false_eq_true, ↓reduceIte,
          mergeBits_set_live live u env t ht, mergeBits_set_live live w env t ht]
        try rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        try rw [Int.sub_mul, Int.mul_add, Int.mul_add]
        try rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
        try rw [Int.add_mul, Int.mul_add, Int.mul_add]
        omega
    rw [hrdm, hrdm]; simp only [applyQGate, Nat.pow_succ, Int.natCast_mul]
    have h00 := heq (u.set t false) (w.set t false)
    have h01 := heq (u.set t false) (w.set t true)
    have h10 := heq (u.set t true) (w.set t false)
    have h11 := heq (u.set t true) (w.set t true)
    have htwo : ((2 : Nat) : Int) = 2 := rfl
    rw [htwo]
    have hl1 : ∀ a b c d e : Int,
        (a - b - c + d) * (e * 2) = (a * e - b * e - c * e + d * e) * 2 := by
      intro a b c d e; rw [← Int.mul_assoc]; congr 1; rw [Int.add_mul, Int.sub_mul, Int.sub_mul]
    have hl2 : ∀ a b c d e : Int,
        (a + b - c - d) * (e * 2) = (a * e + b * e - c * e - d * e) * 2 := by
      intro a b c d e; rw [← Int.mul_assoc]; congr 1; rw [Int.sub_mul, Int.sub_mul, Int.add_mul]
    have hl3 : ∀ a b c d e : Int,
        (a - b + c - d) * (e * 2) = (a * e - b * e + c * e - d * e) * 2 := by
      intro a b c d e; rw [← Int.mul_assoc]; congr 1; rw [Int.sub_mul, Int.add_mul, Int.sub_mul]
    have hl4 : ∀ a b c d e : Int,
        (a + b + c + d) * (e * 2) = (a * e + b * e + c * e + d * e) * 2 := by
      intro a b c d e; rw [← Int.mul_assoc]; congr 1; rw [Int.add_mul, Int.add_mul, Int.add_mul]
    cases u.get t <;> cases w.get t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hl4, hl4, h00, h01, h10, h11]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hl3, hl3, h00, h01, h10, h11]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hl2, hl2, h00, h01, h10, h11]
    · simp only [↓reduceIte]
      rw [hl1, hl1, h00, h01, h10, h11]

/-- Dropping all qubits added by `addTouched g live` preserves `RDMEq`. -/
theorem RDMEq.drop_addTouched {m : Nat} (g : QGate m) (live : Fin m → Bool) {s1 s2 : QState m}
    (h : RDMEq (addTouched g live) s1 s2) :
    RDMEq live s1 s2 := by
  cases g with
  | x t => exact RDMEq.drop_one t h
  | h t => exact RDMEq.drop_one t h
  | cnot c t _ =>
    have h' : RDMEq (fun i => (live i || decide (i = c)) || decide (i = t)) s1 s2 := by
      have hm : (fun i => (live i || decide (i = c)) || decide (i = t)) = addTouched (.cnot c t ‹_›) live := by
        funext i; simp [addTouched, gateTouches, Bool.or_assoc]
      rwa [hm]
    exact RDMEq.drop_one c (RDMEq.drop_one t h')
  | toffoli c1 c2 t _ _ =>
    have h' : RDMEq (fun i => ((live i || decide (i = c1)) || decide (i = c2)) || decide (i = t)) s1 s2 := by
      have hm : (fun i => ((live i || decide (i = c1)) || decide (i = c2)) || decide (i = t)) =
          addTouched (.toffoli c1 c2 t ‹_› ‹_›) live := by
        funext i; simp [addTouched, gateTouches, Bool.or_assoc]
      rwa [hm]
    exact RDMEq.drop_one c1 (RDMEq.drop_one c2 (RDMEq.drop_one t h'))

/-- Main inductive RDM preservation for `pruneBackwardConeAux`. -/
theorem evalQGates_pruneBackwardConeAux {m : Nat} (gs : List (QGate m)) (live : Fin m → Bool)
    {s1 s2 : QState m} (heq : RDMEq (pruneBackwardConeAux gs live).2 s1 s2) :
    RDMEq live (evalQGates (pruneBackwardConeAux gs live).1 s1) (evalQGates gs s2) := by
  induction gs generalizing s1 s2 with
  | nil => exact heq
  | cons g rest ih =>
    simp only [pruneBackwardConeAux] at heq ⊢
    cases ht : gateTouchesLive g (pruneBackwardConeAux rest live).2 with
    | true =>
      simp only [ht, ↓reduceIte] at heq ⊢
      have hinside : ∀ q, gateTouches g q = true → addTouched g (pruneBackwardConeAux rest live).2 q = true := by
        intro q hq; simp [addTouched, hq]
      have hstep : RDMEq (addTouched g (pruneBackwardConeAux rest live).2)
          (applyQGate g s1) (applyQGate g s2) :=
        RDMEq_inside_gate _ g hinside heq
      have hdrop : RDMEq (pruneBackwardConeAux rest live).2 (applyQGate g s1) (applyQGate g s2) :=
        RDMEq.drop_addTouched g _ hstep
      exact ih hdrop
    | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at heq ⊢
      have hdisj : RDMEq (pruneBackwardConeAux rest live).2 s2 (applyQGate g s2) := by
        intro u w
        exact (RDMEq_disjoint_gate _ g ht s2 u w).symm
      exact ih (heq.trans hdisj)

/-- Relating single-qubit RDM on `{out}` to `acceptWeight`. -/
theorem rdm_single_eq_two_acceptWeight {m : Nat} (out : Fin m) (st : QState m) :
    rdm (fun q => decide (q = out)) st ((Bits.allFalse m).set out true) ((Bits.allFalse m).set out true) =
      2 * (acceptWeight st out : Int) := by
  let u0 : Bits m := (Bits.allFalse m).set out true
  have hmerge : ∀ env : Bits m, mergeBits (fun q => decide (q = out)) u0 env = env.set out true := by
    intro env
    apply Bits.ext
    intro i
    by_cases hi : i = out
    · subst hi; simp [mergeBits_get, u0, Bits.get_set_same]
    · simp [mergeBits_get, hi, Bits.get_set_ne _ (Ne.symm hi)]
  have hsq : ∀ a : Int, a * a = ((a.natAbs ^ 2 : Nat) : Int) := by
    intro a
    cases a with
    | ofNat k => simp [Nat.pow_two]
    | negSucc k =>
      show Int.negSucc k * Int.negSucc k = (((k + 1) ^ 2 : Nat) : Int)
      have h1 : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
      rw [h1, Int.neg_mul_neg, Nat.pow_two, Int.natCast_mul]
  unfold rdm acceptWeight
  rw [sumOver_toInt, sumOverInt_split out (fun env => st.amp (mergeBits (fun q => decide (q = out)) u0 env) *
    st.amp (mergeBits (fun q => decide (q = out)) u0 env)),
    sumOverInt_split out (fun bs => ((if bs.get out then (st.amp bs).natAbs ^ 2 else 0 : Nat) : Int)),
    ← sumOverInt_mul_left]
  apply sumOverInt_congr
  intro env
  cases env.get out with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hmerge, Bits.set_set_same, Bits.get_set_same,
      Int.natCast_zero, Int.zero_add, hsq]
    omega

/-- **HEADLINE SEMANTIC THEOREM (PROVED).**
    `pruneBackwardCone` preserves exact normalized acceptance weight for every circuit `c` and input `x`. -/
theorem pruneBackwardCone_acceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (pruneBackwardCone c) x) (pruneBackwardCone c).output *
      2 ^ (runQuantum c x).hadamards =
    acceptWeight (runQuantum c x) c.output *
      2 ^ (runQuantum (pruneBackwardCone c) x).hadamards := by
  have hrdm : RDMEq (fun q => decide (q = c.output))
      (runQuantum (pruneBackwardCone c) x) (runQuantum c x) := by
    unfold runQuantum pruneBackwardCone pruneBackwardConeGates
    exact evalQGates_pruneBackwardConeAux c.gates _ (RDMEq.refl _ _)
  let u0 : Bits (n + c.ancillas) := (Bits.allFalse (n + c.ancillas)).set c.output true
  have h0 := hrdm u0 u0
  dsimp only [u0] at h0
  rw [rdm_single_eq_two_acceptWeight c.output (runQuantum (pruneBackwardCone c) x),
      rdm_single_eq_two_acceptWeight c.output (runQuantum c x)] at h0
  have h2 : (2 : Int) ≠ 0 := by decide
  have h1 : (acceptWeight (runQuantum (pruneBackwardCone c) x) c.output : Int) *
      ((2 ^ (runQuantum c x).hadamards : Nat) : Int) =
    (acceptWeight (runQuantum c x) c.output : Int) *
      ((2 ^ (runQuantum (pruneBackwardCone c) x).hadamards : Nat) : Int) := by
    apply Int.eq_of_mul_eq_mul_left h2
    rw [← Int.mul_assoc, ← Int.mul_assoc]
    exact h0
  exact Int.ofNat.inj (by
    change ((acceptWeight (runQuantum (pruneBackwardCone c) x) c.output *
      2 ^ (runQuantum c x).hadamards : Nat) : Int) =
      ((acceptWeight (runQuantum c x) c.output *
      2 ^ (runQuantum (pruneBackwardCone c) x).hadamards : Nat) : Int)
    rw [Int.natCast_mul, Int.natCast_mul]
    exact h1)

/-- **PROVED.** `pruneBackwardCone` preserves exact acceptance and rejection on every input. -/
theorem pruneBackwardCone_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (pruneBackwardCone c) x) (pruneBackwardCone c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (pruneBackwardCone c) x) (pruneBackwardCone c).output ↔
      rejects (runQuantum c x) c.output) := by
  have hw := pruneBackwardCone_acceptWeight c x
  have hp1 : 0 < 2 ^ (runQuantum c x).hadamards := Nat.pow_pos (by decide : 0 < 2)
  have hp2 : 0 < 2 ^ (runQuantum (pruneBackwardCone c) x).hadamards := Nat.pow_pos (by decide : 0 < 2)
  constructor
  · unfold accepts
    constructor <;> intro h
    · apply Nat.le_of_mul_le_mul_right _ hp2
      calc 2 * 2 ^ (runQuantum c x).hadamards * 2 ^ (runQuantum (pruneBackwardCone c) x).hadamards
          = 2 * 2 ^ (runQuantum (pruneBackwardCone c) x).hadamards * 2 ^ (runQuantum c x).hadamards := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (runQuantum c x).hadamards), ← Nat.mul_assoc]
        _ ≤ 3 * acceptWeight (runQuantum (pruneBackwardCone c) x) (pruneBackwardCone c).output *
              2 ^ (runQuantum c x).hadamards := Nat.mul_le_mul_right _ h
        _ = 3 * (acceptWeight (runQuantum (pruneBackwardCone c) x) (pruneBackwardCone c).output *
              2 ^ (runQuantum c x).hadamards) := Nat.mul_assoc ..
        _ = 3 * (acceptWeight (runQuantum c x) c.output *
              2 ^ (runQuantum (pruneBackwardCone c) x).hadamards) := by rw [hw]
        _ = 3 * acceptWeight (runQuantum c x) c.output *
              2 ^ (runQuantum (pruneBackwardCone c) x).hadamards := (Nat.mul_assoc ..).symm
    · apply Nat.le_of_mul_le_mul_right _ hp1
      calc 2 * 2 ^ (runQuantum (pruneBackwardCone c) x).hadamards * 2 ^ (runQuantum c x).hadamards
          = 2 * 2 ^ (runQuantum c x).hadamards * 2 ^ (runQuantum (pruneBackwardCone c) x).hadamards := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (runQuantum (pruneBackwardCone c) x).hadamards), ← Nat.mul_assoc]
        _ ≤ 3 * acceptWeight (runQuantum c x) c.output *
              2 ^ (runQuantum (pruneBackwardCone c) x).hadamards := Nat.mul_le_mul_right _ h
        _ = 3 * (acceptWeight (runQuantum c x) c.output *
              2 ^ (runQuantum (pruneBackwardCone c) x).hadamards) := Nat.mul_assoc ..
        _ = 3 * (acceptWeight (runQuantum (pruneBackwardCone c) x) (pruneBackwardCone c).output *
              2 ^ (runQuantum c x).hadamards) := by rw [hw]
        _ = 3 * acceptWeight (runQuantum (pruneBackwardCone c) x) (pruneBackwardCone c).output *
              2 ^ (runQuantum c x).hadamards := (Nat.mul_assoc ..).symm
  · unfold rejects
    constructor <;> intro h
    · apply Nat.le_of_mul_le_mul_right _ hp2
      calc 3 * acceptWeight (runQuantum c x) c.output * 2 ^ (runQuantum (pruneBackwardCone c) x).hadamards
          = 3 * (acceptWeight (runQuantum c x) c.output * 2 ^ (runQuantum (pruneBackwardCone c) x).hadamards) := Nat.mul_assoc ..
        _ = 3 * (acceptWeight (runQuantum (pruneBackwardCone c) x) (pruneBackwardCone c).output *
              2 ^ (runQuantum c x).hadamards) := by rw [hw]
        _ = 3 * acceptWeight (runQuantum (pruneBackwardCone c) x) (pruneBackwardCone c).output *
              2 ^ (runQuantum c x).hadamards := (Nat.mul_assoc ..).symm
        _ ≤ 2 ^ (runQuantum (pruneBackwardCone c) x).hadamards * 2 ^ (runQuantum c x).hadamards :=
            Nat.mul_le_mul_right _ h
        _ = 2 ^ (runQuantum c x).hadamards * 2 ^ (runQuantum (pruneBackwardCone c) x).hadamards :=
            Nat.mul_comm ..
    · apply Nat.le_of_mul_le_mul_right _ hp1
      calc 3 * acceptWeight (runQuantum (pruneBackwardCone c) x) (pruneBackwardCone c).output *
              2 ^ (runQuantum c x).hadamards
          = 3 * (acceptWeight (runQuantum (pruneBackwardCone c) x) (pruneBackwardCone c).output *
              2 ^ (runQuantum c x).hadamards) := Nat.mul_assoc ..
        _ = 3 * (acceptWeight (runQuantum c x) c.output *
              2 ^ (runQuantum (pruneBackwardCone c) x).hadamards) := by rw [hw]
        _ = 3 * acceptWeight (runQuantum c x) c.output *
              2 ^ (runQuantum (pruneBackwardCone c) x).hadamards := (Nat.mul_assoc ..).symm
        _ ≤ 2 ^ (runQuantum c x).hadamards * 2 ^ (runQuantum (pruneBackwardCone c) x).hadamards :=
            Nat.mul_le_mul_right _ h
        _ = 2 ^ (runQuantum (pruneBackwardCone c) x).hadamards * 2 ^ (runQuantum c x).hadamards :=
            Nat.mul_comm ..

/-- **PROVED.** `pruneBackwardCone` preserves language decision for every quantum family. -/
theorem pruneBackwardCone_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => pruneBackwardCone (f n)) L := by
  intro x
  have h := pruneBackwardCone_accepts_iff (f x.length) (Bits.ofList x)
  exact ⟨fun hl => h.1.mpr ((hD x).1 hl), fun hn => h.2.mpr ((hD x).2 hn)⟩

/-! ### Structural Monotonicity of `pruneBackwardCone` -/

theorem pruneBackwardConeAux_sublist {m : Nat} (gs : List (QGate m)) (live : Fin m → Bool) :
    (pruneBackwardConeAux gs live).1.Sublist gs := by
  induction gs with
  | nil => exact .slnil
  | cons g rest ih =>
    simp only [pruneBackwardConeAux]
    split
    · exact .cons_cons g ih
    · exact .cons g ih

theorem pruneBackwardCone_gates_le {n : Nat} (c : QuantumCircuit n) :
    (pruneBackwardCone c).gates.length ≤ c.gates.length :=
  (pruneBackwardConeAux_sublist c.gates _).length_le

theorem hCount_le_of_sublist {m : Nat} {a b : List (QGate m)} (h : a.Sublist b) :
    hCount a ≤ hCount b := by
  induction h with
  | slnil => exact Nat.le_refl 0
  | cons g _ ih =>
    cases g <;> simp [hCount] <;> omega
  | cons_cons g _ ih =>
    cases g <;> simp [hCount] <;> omega

theorem toffoliCount_le_of_sublist {m : Nat} {a b : List (QGate m)} (h : a.Sublist b) :
    toffoliCount a ≤ toffoliCount b := by
  induction h with
  | slnil => exact Nat.le_refl 0
  | cons g _ ih =>
    cases g <;> simp [toffoliCount] <;> omega
  | cons_cons g _ ih =>
    cases g <;> simp [toffoliCount] <;> omega

theorem splitAtFirstH_snd_sublist {m : Nat} {a b : List (QGate m)} (h : a.Sublist b) :
    (splitAtFirstH a).2.Sublist (splitAtFirstH b).2 := by
  induction h with
  | slnil => exact .slnil
  | @cons a b g hsub ih =>
    cases g with
    | h t =>
      simp only [splitAtFirstH]
      have hsub1 : (splitAtFirstH a).2.Sublist a := by
        conv => rhs; rw [← splitAtFirstH_append a]
        exact List.sublist_append_right _ _
      exact List.Sublist.trans hsub1 (.cons (.h t) hsub)
    | x t => simpa [splitAtFirstH] using ih
    | cnot c t hc => simpa [splitAtFirstH] using ih
    | toffoli c1 c2 t h1 h2 => simpa [splitAtFirstH] using ih
  | cons_cons g hsub ih =>
    cases g with
    | h t =>
      simp only [splitAtFirstH]
      exact .cons_cons (.h t) hsub
    | x t => simpa [splitAtFirstH] using ih
    | cnot c t hc => simpa [splitAtFirstH] using ih
    | toffoli c1 c2 t h1 h2 => simpa [splitAtFirstH] using ih

theorem pruneBackwardCone_hCount_le {n : Nat} (c : QuantumCircuit n) :
    hCount (pruneBackwardCone c).gates ≤ hCount c.gates :=
  hCount_le_of_sublist (pruneBackwardConeAux_sublist c.gates _)

theorem pruneBackwardCone_toffoliCount_le {n : Nat} (c : QuantumCircuit n) :
    toffoliCount (pruneBackwardCone c).gates ≤ toffoliCount c.gates :=
  toffoliCount_le_of_sublist (pruneBackwardConeAux_sublist c.gates _)

theorem pruneBackwardCone_postHToffoliCount_le {n : Nat} (c : QuantumCircuit n) :
    postHToffoliCount (pruneBackwardCone c) ≤ postHToffoliCount c :=
  toffoliCount_le_of_sublist (splitAtFirstH_snd_sublist (pruneBackwardConeAux_sublist c.gates _))

/-! ### Composed Normalizers: `normalizeConeH` and `normalizeConeHT` -/

/-- Composed P-uniform normalizer: `reduceH` followed by exact backward light-cone pruning. -/
def normalizeConeH {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  pruneBackwardCone (reduceH c)

/-- Full composed normalizer: `reduceHT` followed by exact backward light-cone pruning. -/
def normalizeConeHT {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  pruneBackwardCone (reduceHT c)

theorem normalizeConeH_gates_le {n : Nat} (c : QuantumCircuit n) :
    (normalizeConeH c).gates.length ≤ c.gates.length :=
  Nat.le_trans (pruneBackwardCone_gates_le (reduceH c)) (reduceH_gates_le c)

theorem normalizeConeH_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (normalizeConeH c) x) (normalizeConeH c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (normalizeConeH c) x) (normalizeConeH c).output ↔
      rejects (runQuantum c x) c.output) := by
  have h1 := pruneBackwardCone_accepts_iff (reduceH c) x
  have h2 := reduceH_accepts_iff c x
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem normalizeConeH_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => normalizeConeH (f n)) L :=
  pruneBackwardCone_decides (reduceH_decides hD)

theorem normalizeConeHT_gates_le {n : Nat} (c : QuantumCircuit n) :
    (normalizeConeHT c).gates.length ≤ c.gates.length :=
  Nat.le_trans (pruneBackwardCone_gates_le (reduceHT c)) (reduceHT_gates_le c)

theorem normalizeConeHT_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (normalizeConeHT c) x) (normalizeConeHT c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (normalizeConeHT c) x) (normalizeConeHT c).output ↔
      rejects (runQuantum c x) c.output) := by
  have h1 := pruneBackwardCone_accepts_iff (reduceHT c) x
  have h2 := reduceHT_accepts_iff c x
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem normalizeConeHT_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => normalizeConeHT (f n)) L :=
  pruneBackwardCone_decides (reduceHT_decides hD)

/-! ## 3. `UniformBPP` & Exact Two-Factor Decomposition of `P = BQP` -/

/-- A quantum circuit is a **classical randomized (BPP) circuit** iff its gate list splits
    into a single non-interleaved prefix layer of Hadamard coin-flips on distinct ancilla
    qubits (`q.val < c.ancillas`, matching `Bits.padZeros`) followed by a purely classical Hadamard-free `{X, CNOT, Toffoli}`
    post-processing circuit. -/
def IsBPPCircuit {n : Nat} (c : QuantumCircuit n) : Prop :=
  ∃ (coins post : List (QGate (n + c.ancillas))),
    c.gates = coins ++ post ∧
    (∀ g ∈ coins, ∃ t : Fin (n + c.ancillas), g = .h t ∧ t.val < c.ancillas) ∧
    (coins.map QGate.target).Nodup ∧
    hCount post = 0

/-- P-uniform classical bounded-error probabilistic polynomial time (`UniformBPP`),
    embedded directly inside the exact `QuantumCircuit` model. -/
def UniformBPP (L : Language) : Prop :=
  ∃ f : QuantumFamily,
    PUniformQuantum f ∧
    PolyBounded (fun n => (f n).ancillas) ∧
    PolyBounded (fun n => (f n).gates.length) ∧
    DecidesQuantum f L ∧
    ∀ n, IsBPPCircuit (f n)

theorem compileGates_hCount {m : Nat} (gs : List (ClassicalGate m)) :
    hCount (compileGates gs) = 0 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [compileGates, hCount_append', ih, Nat.add_zero]
    rfl

/-- **PROVED.** `UniformP ⊆ UniformBPP`: every deterministic classical circuit is a
    0-coin BPP circuit. -/
theorem uniformP_subset_uniformBPP : UniformP ⊆ UniformBPP := by
  intro L ⟨f, hU, hAnc, hGates, hDec⟩
  refine ⟨compileFamily f,
    pUniform_compile f hU,
    hAnc,
    PolyBounded.mono (fun n => by
      show (compileGates (f n).gates).length ≤ 2 * (f n).gates.length
      rw [compileGates_length]; exact Nat.le_refl _)
      (PolyBounded.scale 2 hGates),
    ?_,
    fun n => ⟨[], (compileCircuit (f n)).gates, rfl,
      fun _ h => absurd h List.not_mem_nil, List.nodup_nil,
      compileGates_hCount (f n).gates⟩⟩
  intro x
  have hd := hDec x
  have hw := acceptWeight_compile (f x.length) (Bits.ofList x)
  have hh := hadamards_compile (f x.length) (Bits.ofList x)
  constructor
  · intro hL
    have hev : evalClassical (f x.length) (Bits.ofList x) = true := hd.mp hL
    show accepts (runQuantum (compileCircuit (f x.length)) (Bits.ofList x)) (compileCircuit (f x.length)).output
    unfold accepts
    rw [hw, hh, hev]
    decide
  · intro hnL
    have hev : evalClassical (f x.length) (Bits.ofList x) = false := by
      cases h : evalClassical (f x.length) (Bits.ofList x)
      · rfl
      · exact False.elim (hnL (hd.mpr h))
    show rejects (runQuantum (compileCircuit (f x.length)) (Bits.ofList x)) (compileCircuit (f x.length)).output
    unfold rejects
    rw [hw, hh, hev]
    decide

/-- **PROVED.** `UniformBPP ⊆ UniformBQP`: every BPP circuit family is a BQP circuit family. -/
theorem uniformBPP_subset_uniformBQP : UniformBPP ⊆ UniformBQP := by
  intro L ⟨f, hU, hAnc, hGates, hDec, _⟩
  exact ⟨f, hU, hAnc, hGates, hDec⟩

/-- **PROVED.** Every BPP circuit has zero Toffolis in its Hadamard prefix layer
    (no interleaved `H–Toffoli–H` interference). -/
theorem bppCircuit_coinLayer_toffoliCount_zero {n : Nat} {c : QuantumCircuit n}
    {coins : List (QGate (n + c.ancillas))}
    (hCoins : ∀ g ∈ coins, ∃ t : Fin (n + c.ancillas), g = .h t ∧ t.val < c.ancillas) :
    toffoliCount coins = 0 := by
  induction coins with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨t, rfl, _⟩ := hCoins g (List.mem_cons_self ..)
    simp only [toffoliCount]
    exact ih (fun g' hg' => hCoins g' (List.mem_cons_of_mem _ hg'))

/-- **Open Seam A (Classical Derandomization)**: `UniformBPP ⊆ UniformP` (`P = BPP`). -/
def DerandomizationOpen : Prop :=
  UniformBPP ⊆ UniformP

/-- **Open Seam B (Quantum De-Interference)**: `UniformBQP ⊆ UniformBPP` (`BQP = BPP`). -/
def DeinterferenceOpen : Prop :=
  UniformBQP ⊆ UniformBPP

/-- **EXACT TWO-FACTOR DECOMPOSITION (PROVED).**
    `P_eq_BQP_uniform ↔ DerandomizationOpen ∧ DeinterferenceOpen`.
    Closing `UniformP = UniformBQP` requires simultaneously derandomizing classical
    `H^⊗r + classical-post` randomness (`P = BPP`) AND compressing genuine interleaved
    quantum interference into classical randomness (`BQP = BPP`). -/
theorem P_eq_BQP_iff_derand_and_deinterfere :
    P_eq_BQP_uniform ↔ DerandomizationOpen ∧ DeinterferenceOpen := by
  constructor
  · intro hEq
    have hSub : UniformBQP ⊆ UniformP := by
      intro L hL
      have h : UniformP = UniformBQP := hEq
      rw [h]; exact hL
    exact ⟨fun L hBPP => hSub L (uniformBPP_subset_uniformBQP L hBPP),
           fun L hBQP => uniformP_subset_uniformBPP L (hSub L hBQP)⟩
  · rintro ⟨hDerand, hDeint⟩
    show UniformP = UniformBQP
    funext L
    apply propext
    exact ⟨uniform_p_subset_bqp L, fun hBQP => hDerand L (hDeint L hBQP)⟩

/-! ## 4. Exact `ℤ`-Valued Feynman Path-Sum Representation -/

/-- Exact `hadamards` counter of `evalQGates`. -/
theorem evalQGates_hadamards {m : Nat} (gs : List (QGate m)) (st : QState m) :
    (evalQGates gs st).hadamards = st.hadamards + hCount gs := by
  induction gs generalizing st with
  | nil => simp [evalQGates, hCount]
  | cons g rest ih =>
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    rw [ih]
    cases g <;> simp [applyQGate, hCount] <;> omega

/-- Evaluate a single Feynman history `hist : Bits (hCount gs)` starting from basis state `s`,
    returning `(finalBasisState, ±1 phase)`. -/
def feynmanEval {m : Nat} :
    (gs : List (QGate m)) → Bits m → Bits (hCount gs) → Bits m × Int
  | [], s, .nil => (s, 1)
  | .x t :: rest, s, hist => feynmanEval rest (s.flip t) hist
  | .cnot c t _ :: rest, s, hist =>
    feynmanEval rest (if s.get c then s.flip t else s) hist
  | .toffoli c1 c2 t _ _ :: rest, s, hist =>
    feynmanEval rest (if s.get c1 && s.get c2 then s.flip t else s) hist
  | .h t :: rest, s, .cons b hist =>
    let (sEnd, ph) := feynmanEval rest (s.set t b) hist
    (sEnd, (if s.get t && b then -1 else 1) * ph)

/-- Exact integer Feynman path-sum amplitude from initial basis state `s0` to `target`. -/
def feynmanAmp {m : Nat} (gs : List (QGate m)) (s0 target : Bits m) : Int :=
  sumOverInt (hCount gs) (fun hist =>
    let res := feynmanEval gs s0 hist
    if res.1 = target then res.2 else 0)

theorem evalQGates_linearity_step {m : Nat} (gs : List (QGate m)) (s : QState m) (target : Bits m) :
    (evalQGates gs s).amp target =
      sumOverInt m (fun s0 => s.amp s0 * feynmanAmp gs s0 target) := by
  induction gs generalizing s with
  | nil =>
    have hdirac : ∀ s0 : Bits m,
        feynmanAmp ([] : List (QGate m)) s0 target = if s0 = target then 1 else 0 := by
      intro s0
      simp only [feynmanAmp, feynmanEval, sumOverInt, hCount]
      rfl
    simp only [evalQGates, List.foldl_nil, hdirac]
    have hsum : ∀ {k : Nat} (tgt : Bits k) (f : Bits k → Int),
        sumOverInt k (fun s0 => f s0 * (if s0 = tgt then 1 else 0)) = f tgt := by
      intro k tgt
      induction tgt with
      | nil => intro f; simp [sumOverInt]
      | @cons k' b rest ih' =>
        intro f
        cases b with
        | false =>
          simp only [sumOverInt]
          have hzero : sumOverInt k' (fun bs => f (.cons true bs) * (if Bits.cons true bs = Bits.cons false rest then 1 else 0)) = 0 := by
            calc _ = sumOverInt k' (fun _ => 0) := sumOverInt_congr (fun bs => by simp)
            _ = 0 := sumOverInt_zero
          rw [hzero, Int.add_zero]
          have hmatch : sumOverInt k' (fun bs => f (.cons false bs) * (if Bits.cons false bs = Bits.cons false rest then 1 else 0)) =
              sumOverInt k' (fun bs => f (.cons false bs) * (if bs = rest then 1 else 0)) := by
            apply sumOverInt_congr; intro bs; simp
          rw [hmatch]
          exact ih' (fun bs => f (.cons false bs))
        | true =>
          simp only [sumOverInt]
          have hzero : sumOverInt k' (fun bs => f (.cons false bs) * (if Bits.cons false bs = Bits.cons true rest then 1 else 0)) = 0 := by
            calc _ = sumOverInt k' (fun _ => 0) := sumOverInt_congr (fun bs => by simp)
            _ = 0 := sumOverInt_zero
          rw [hzero, Int.zero_add]
          have hmatch : sumOverInt k' (fun bs => f (.cons true bs) * (if Bits.cons true bs = Bits.cons true rest then 1 else 0)) =
              sumOverInt k' (fun bs => f (.cons true bs) * (if bs = rest then 1 else 0)) := by
            apply sumOverInt_congr; intro bs; simp
          rw [hmatch]
          exact ih' (fun bs => f (.cons true bs))
    exact (hsum target s.amp).symm
  | cons g rest ih =>
    change (evalQGates rest (applyQGate g s)).amp target = _
    rw [ih (applyQGate g s)]
    cases g with
    | x t =>
      have hamp : ∀ s0, feynmanAmp (.x t :: rest) s0 target = feynmanAmp rest (s0.flip t) target :=
        fun _ => rfl
      simp only [applyQGate, hamp]
      have := sumOverInt_flip t (fun s0 => s.amp (s0.flip t) * feynmanAmp rest s0 target)
      rw [← this]
      apply sumOverInt_congr
      intro s0
      rw [Bits.flip_flip]
    | cnot c t hct =>
      have hamp : ∀ s0, feynmanAmp (.cnot c t hct :: rest) s0 target =
          feynmanAmp rest (if s0.get c then s0.flip t else s0) target := fun _ => rfl
      simp only [applyQGate, hamp]
      have := sumOverInt_cnot c t hct
        (fun s0 => (if s0.get c then s.amp (s0.flip t) else s.amp s0) * feynmanAmp rest s0 target)
      rw [← this]
      apply sumOverInt_congr
      intro s0
      cases hc : s0.get c with
      | false => simp [hc]
      | true =>
        have hget : (s0.flip t).get c = true := by
          rw [Bits.flip, Bits.get_set_ne s0 hct.symm, hc]
        simp [hget, Bits.flip_flip]
    | toffoli c1 c2 t h1 h2 =>
      have hamp : ∀ s0, feynmanAmp (.toffoli c1 c2 t h1 h2 :: rest) s0 target =
          feynmanAmp rest (if s0.get c1 && s0.get c2 then s0.flip t else s0) target := fun _ => rfl
      simp only [applyQGate, hamp]
      have := sumOverInt_toffoli c1 c2 t h1 h2
        (fun s0 => (if s0.get c1 && s0.get c2 then s.amp (s0.flip t) else s.amp s0) *
          feynmanAmp rest s0 target)
      rw [← this]
      apply sumOverInt_congr
      intro s0
      cases hc : (s0.get c1 && s0.get c2) with
      | false => simp [hc]
      | true =>
        have hget1 : (s0.flip t).get c1 = s0.get c1 := Bits.get_set_ne s0 h1.symm _
        have hget2 : (s0.flip t).get c2 = s0.get c2 := Bits.get_set_ne s0 h2.symm _
        simp [hc, hget1, hget2, Bits.flip_flip]
    | h t =>
      have hamp : ∀ s0, feynmanAmp (.h t :: rest) s0 target =
          feynmanAmp rest (s0.set t false) target +
          (if s0.get t then -1 else 1) * feynmanAmp rest (s0.set t true) target := by
        intro s0
        unfold feynmanAmp
        simp only [hCount, sumOverInt, feynmanEval, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Int.one_mul, Bool.and_true]
        congr 1
        rw [← sumOverInt_mul_left]
        apply sumOverInt_congr
        intro hist
        cases (feynmanEval rest (s0.set t true) hist).1 == target <;>
        · split <;> simp
      simp only [applyQGate, hamp]
      rw [sumOverInt_split t (fun s0 =>
            (if s0.get t then s.amp (s0.set t false) - s.amp (s0.set t true)
             else s.amp (s0.set t false) + s.amp (s0.set t true)) * feynmanAmp rest s0 target),
          sumOverInt_split t (fun s0 =>
            s.amp s0 * (feynmanAmp rest (s0.set t false) target +
              (if s0.get t then -1 else 1) * feynmanAmp rest (s0.set t true) target))]
      apply sumOverInt_congr
      intro s0
      cases s0.get t with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bits.get_set_same, Bits.set_set_same]
        have hmul : ∀ a b x y : Int,
            (a + b) * x + (a - b) * y = a * (x + 1 * y) + b * (x + (-1) * y) := by
          intro a b x y
          rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul]
          have : (-1 : Int) * y = -y := by omega
          rw [this, Int.mul_neg]
          omega
        exact hmul _ _ _ _

/-- **HEADLINE FEYNMAN PATH-SUM THEOREM (PROVED).**
    Every exact dyadic amplitude of `evalQGates gs (basisState s0)` equals the exact
    `±1` integer Feynman path sum `feynmanAmp gs s0 target`. -/
theorem evalQGates_amp_eq_feynmanAmp {m : Nat} (gs : List (QGate m)) (s0 target : Bits m) :
    (evalQGates gs (basisState s0)).amp target = feynmanAmp gs s0 target := by
  rw [evalQGates_linearity_step]
  have hsum : ∀ {k : Nat} (src : Bits k) (f : Bits k → Int),
      sumOverInt k (fun bs => (if bs = src then 1 else 0) * f bs) = f src := by
    intro k src
    induction src with
    | nil => intro f; simp [sumOverInt]
    | @cons k' b rest ih =>
      intro f
      cases b with
      | false =>
        simp only [sumOverInt]
        have hzero : sumOverInt k' (fun bs => (if Bits.cons true bs = Bits.cons false rest then 1 else 0) * f (.cons true bs)) = 0 := by
          calc _ = sumOverInt k' (fun _ => 0) := sumOverInt_congr (fun bs => by simp)
            _ = 0 := sumOverInt_zero
        rw [hzero, Int.add_zero]
        have hmatch : sumOverInt k' (fun bs => (if Bits.cons false bs = Bits.cons false rest then 1 else 0) * f (.cons false bs)) =
            sumOverInt k' (fun bs => (if bs = rest then 1 else 0) * f (.cons false bs)) := by
          apply sumOverInt_congr; intro bs; simp
        rw [hmatch]
        exact ih (fun bs => f (.cons false bs))
      | true =>
        simp only [sumOverInt]
        have hzero : sumOverInt k' (fun bs => (if Bits.cons false bs = Bits.cons true rest then 1 else 0) * f (.cons false bs)) = 0 := by
          calc _ = sumOverInt k' (fun _ => 0) := sumOverInt_congr (fun bs => by simp)
            _ = 0 := sumOverInt_zero
        rw [hzero, Int.zero_add]
        have hmatch : sumOverInt k' (fun bs => (if Bits.cons true bs = Bits.cons true rest then 1 else 0) * f (.cons true bs)) =
            sumOverInt k' (fun bs => (if bs = rest then 1 else 0) * f (.cons true bs)) := by
          apply sumOverInt_congr; intro bs; simp
        rw [hmatch]
        exact ih (fun bs => f (.cons true bs))
  exact hsum s0 (fun bs => feynmanAmp gs bs target)

/-- Exact Feynman path-sum acceptance weight of a quantum circuit on input `x`. -/
def feynmanAcceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) : Nat :=
  sumOver (n + c.ancillas) (fun bs =>
    if bs.get c.output then
      (feynmanAmp c.gates (x.padZeros c.ancillas) bs).natAbs ^ 2
    else 0)

/-- **COROLLARY (PROVED).** `acceptWeight` equals `feynmanAcceptWeight` identically. -/
theorem acceptWeight_eq_feynmanAcceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum c x) c.output = feynmanAcceptWeight c x := by
  unfold acceptWeight runQuantum feynmanAcceptWeight
  have hcongr : ∀ (k : Nat) (f g : Bits k → Nat), (∀ bs, f bs = g bs) → sumOver k f = sumOver k g := by
    intro k f g h
    induction k with
    | zero => exact h .nil
    | succ k ih =>
      simp only [sumOver]
      rw [ih _ _ (fun bs => h (.cons false bs)), ih _ _ (fun bs => h (.cons true bs))]
  apply hcongr
  intro bs
  rw [evalQGates_amp_eq_feynmanAmp]

/-- **COROLLARY (PROVED).** Exact acceptance & rejection in terms of the `ℤ`-valued
    Feynman path sum and `2 ^ hCount c.gates`. -/
theorem accepts_iff_feynman {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    accepts (runQuantum c x) c.output ↔
      3 * feynmanAcceptWeight c x ≥ 2 * 2 ^ hCount c.gates := by
  unfold accepts
  rw [acceptWeight_eq_feynmanAcceptWeight, runQuantum, evalQGates_hadamards]
  simp [basisState]

theorem rejects_iff_feynman {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    rejects (runQuantum c x) c.output ↔
      3 * feynmanAcceptWeight c x ≤ 2 ^ hCount c.gates := by
  unfold rejects
  rw [acceptWeight_eq_feynmanAcceptWeight, runQuantum, evalQGates_hadamards]
  simp [basisState]

end FinalInterferenceAttack
end PvsBQP
