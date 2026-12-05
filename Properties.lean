import UniformPvsBQP

namespace PvsBQP

/-! ### 1. Pinned Uniform Open Question -/

/-- Open problem pinned to concrete P-uniformity (`Uniformity.pUniform`). -/
def P_eq_BQP_uniform : Prop :=
  UniformP = UniformBQP

/-! ### 2. Encoding Injectivity -/

def decodeNatBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNatBits bs

theorem decodeNatBits_encodeNatBitsAux :
    ∀ (fuel n : Nat), n < fuel → decodeNatBits (encodeNatBitsAux fuel n) = n
  | 0, _, h => by omega
  | fuel + 1, n, h => by
    unfold encodeNatBitsAux
    by_cases hn : n = 0
    · subst hn; rfl
    · simp only [beq_iff_eq, hn, ite_false, decodeNatBits]
      rw [decodeNatBits_encodeNatBitsAux fuel (n / 2) (by omega)]
      by_cases hm : n % 2 = 1 <;> simp [hm] <;> omega

theorem decodeNatBits_encodeNatBits (n : Nat) :
    decodeNatBits (encodeNatBits n) = n :=
  decodeNatBits_encodeNatBitsAux (n + 1) n (Nat.lt_succ_self n)

theorem lt_two_pow_encodeNatBitsAux :
    ∀ (fuel n : Nat), n < fuel → n < 2 ^ (encodeNatBitsAux fuel n).length
  | 0, _, h => by omega
  | fuel + 1, n, h => by
    unfold encodeNatBitsAux
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [beq_iff_eq, hn, ite_false, List.length_cons, Nat.pow_succ]
      have ih := lt_two_pow_encodeNatBitsAux fuel (n / 2) (by omega)
      omega

theorem lt_two_pow_encodeNatBits (n : Nat) :
    n < 2 ^ (encodeNatBits n).length :=
  lt_two_pow_encodeNatBitsAux (n + 1) n (Nat.lt_succ_self n)

theorem encodeNatBits_injective {a b : Nat} (h : encodeNatBits a = encodeNatBits b) :
    a = b := by
  have := congrArg decodeNatBits h
  rwa [decodeNatBits_encodeNatBits, decodeNatBits_encodeNatBits] at this

theorem bitMap_sep_inj :
    ∀ (xs ys : List Bool) (r₁ r₂ : List OutSym),
      xs.map OutSym.bit ++ .sep :: r₁ = ys.map OutSym.bit ++ .sep :: r₂ →
      xs = ys ∧ r₁ = r₂
  | [], [], r₁, r₂, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, r₁, r₂, h => by
    simp only [List.map_cons, List.cons_append] at h
    have ⟨hxy, hrest⟩ := List.cons.inj h
    have hEq : x = y := OutSym.bit.inj hxy
    have ⟨hxs, hr⟩ := bitMap_sep_inj xs ys r₁ r₂ hrest
    exact ⟨by rw [hEq, hxs], hr⟩

theorem encodeNat_sep_injective {a b : Nat} {r₁ r₂ : List OutSym}
    (h : encodeNat a ++ .sep :: r₁ = encodeNat b ++ .sep :: r₂) :
    a = b ∧ r₁ = r₂ := by
  have ⟨hbits, hr⟩ := bitMap_sep_inj (encodeNatBits a) (encodeNatBits b) r₁ r₂ h
  exact ⟨encodeNatBits_injective hbits, hr⟩

theorem encodeHeader_prefix_injective {a₁ o₁ a₂ o₂ : Nat} {r₁ r₂ : List OutSym}
    (h : encodeHeader a₁ o₁ ++ r₁ = encodeHeader a₂ o₂ ++ r₂) :
    a₁ = a₂ ∧ o₁ = o₂ ∧ r₁ = r₂ := by
  unfold encodeHeader at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  have ⟨ha, h1⟩ := encodeNat_sep_injective h
  have ⟨ho, hr⟩ := encodeNat_sep_injective h1
  exact ⟨ha, ho, hr⟩

theorem encodeClassicalGate_prefix_injective {m : Nat} (g₁ g₂ : ClassicalGate m)
    (r₁ r₂ : List OutSym)
    (h : encodeClassicalGate g₁ ++ r₁ = encodeClassicalGate g₂ ++ r₂) :
    g₁ = g₂ ∧ r₁ = r₂ := by
  unfold encodeClassicalGate at h
  simp only [List.cons_append, List.append_assoc, List.nil_append] at h
  have ⟨h1, t1⟩ := encodeNat_sep_injective (List.cons.inj h).2
  have ⟨h2, t2⟩ := encodeNat_sep_injective t1
  have ⟨h3, hr⟩ := encodeNat_sep_injective t2
  refine ⟨?_, hr⟩
  cases g₁ with | mk a₁ b₁ c₁ _ _ =>
  cases g₂ with | mk a₂ b₂ c₂ _ _ =>
  have ha : a₁ = a₂ := Fin.ext h1
  have hb : b₁ = b₂ := Fin.ext h2
  have hc : c₁ = c₂ := Fin.ext h3
  subst ha; subst hb; subst hc
  rfl

theorem encodeClassicalGates_injective {m : Nat} :
    ∀ {gs₁ gs₂ : List (ClassicalGate m)},
      encodeClassicalGates gs₁ = encodeClassicalGates gs₂ → gs₁ = gs₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encodeClassicalGates, encodeClassicalGate] at h
  | _ :: _, [], h => by simp [encodeClassicalGates, encodeClassicalGate] at h
  | g₁ :: gs₁, g₂ :: gs₂, h => by
    have ⟨hg, hgs⟩ := encodeClassicalGate_prefix_injective g₁ g₂
      (encodeClassicalGates gs₁) (encodeClassicalGates gs₂) h
    rw [hg, encodeClassicalGates_injective hgs]

theorem encodeClassicalCircuit_injective {n : Nat} {c₁ c₂ : ClassicalCircuit n}
    (h : encodeClassicalCircuit c₁ = encodeClassicalCircuit c₂) :
    c₁ = c₂ := by
  cases c₁ with | mk a₁ gs₁ o₁ =>
  cases c₂ with | mk a₂ gs₂ o₂ =>
  have ⟨ha, ho, hgs⟩ := encodeHeader_prefix_injective h
  subst ha
  have hEqGs := encodeClassicalGates_injective hgs
  have hEqO : o₁ = o₂ := Fin.ext ho
  subst hEqGs; subst hEqO
  rfl

theorem encodeQuantumGate_prefix_injective {m : Nat} (g₁ g₂ : QGate m)
    (r₁ r₂ : List OutSym)
    (h : encodeQuantumGate g₁ ++ r₁ = encodeQuantumGate g₂ ++ r₂) :
    g₁ = g₂ ∧ r₁ = r₂ := by
  cases g₁ <;> cases g₂ <;>
    simp only [encodeQuantumGate, List.cons_append, List.append_assoc, List.nil_append] at h
  · have ⟨ht, hr⟩ := encodeNat_sep_injective (List.cons.inj h).2
    exact ⟨congrArg QGate.x (Fin.ext ht), hr⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · have ⟨hc, t1⟩ := encodeNat_sep_injective (List.cons.inj h).2
    have ⟨ht, hr⟩ := encodeNat_sep_injective t1
    have hce := Fin.ext hc
    have hte := Fin.ext ht
    subst hce; subst hte
    exact ⟨rfl, hr⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · have ⟨h1, t1⟩ := encodeNat_sep_injective (List.cons.inj h).2
    have ⟨h2, t2⟩ := encodeNat_sep_injective t1
    have ⟨ht, hr⟩ := encodeNat_sep_injective t2
    have he1 := Fin.ext h1
    have he2 := Fin.ext h2
    have het := Fin.ext ht
    subst he1; subst he2; subst het
    exact ⟨rfl, hr⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · have ⟨ht, hr⟩ := encodeNat_sep_injective (List.cons.inj h).2
    exact ⟨congrArg QGate.h (Fin.ext ht), hr⟩

theorem encodeQuantumGates_injective {m : Nat} :
    ∀ {gs₁ gs₂ : List (QGate m)},
      encodeQuantumGates gs₁ = encodeQuantumGates gs₂ → gs₁ = gs₂
  | [], [], _ => rfl
  | [], g :: _, h => by cases g <;> simp [encodeQuantumGates, encodeQuantumGate] at h
  | g :: _, [], h => by cases g <;> simp [encodeQuantumGates, encodeQuantumGate] at h
  | g₁ :: gs₁, g₂ :: gs₂, h => by
    have ⟨hg, hgs⟩ := encodeQuantumGate_prefix_injective g₁ g₂
      (encodeQuantumGates gs₁) (encodeQuantumGates gs₂) h
    rw [hg, encodeQuantumGates_injective hgs]

theorem encodeQuantumCircuit_injective {n : Nat} {c₁ c₂ : QuantumCircuit n}
    (h : encodeQuantumCircuit c₁ = encodeQuantumCircuit c₂) :
    c₁ = c₂ := by
  cases c₁ with | mk a₁ gs₁ o₁ =>
  cases c₂ with | mk a₂ gs₂ o₂ =>
  have ⟨ha, ho, hgs⟩ := encodeHeader_prefix_injective h
  subst ha
  have hEqGs := encodeQuantumGates_injective hgs
  have hEqO : o₁ = o₂ := Fin.ext ho
  subst hEqGs; subst hEqO
  rfl

/-! ### 3. Norm Preservation of Quantum Amplitudes -/

/-- Unnormalized squared $\ell_2$ norm; true squared norm is `stateNormSq st / 2^st.hadamards`. -/
def stateNormSq {m : Nat} (st : QState m) : Nat :=
  sumOver m (fun bs => (st.amp bs).natAbs ^ 2)

theorem sumOver_congr {m : Nat} {f g : Bits m → Nat} (h : ∀ bs, f bs = g bs) :
    sumOver m f = sumOver m g := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
    simp only [sumOver]
    rw [ih (fun bs => h (.cons false bs)), ih (fun bs => h (.cons true bs))]

theorem sumOver_add {m : Nat} (f g : Bits m → Nat) :
    sumOver m (fun bs => f bs + g bs) = sumOver m f + sumOver m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOver]
    rw [ih (fun bs => f (.cons false bs)) (fun bs => g (.cons false bs)),
        ih (fun bs => f (.cons true bs)) (fun bs => g (.cons true bs))]
    omega

theorem sumOver_mul_left {m : Nat} (k : Nat) (f : Bits m → Nat) :
    sumOver m (fun bs => k * f bs) = k * sumOver m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOver]
    rw [ih (fun bs => f (.cons false bs)), ih (fun bs => f (.cons true bs)), Nat.mul_add]

theorem sumOver_le {m : Nat} {f g : Bits m → Nat} (h : ∀ bs, f bs ≤ g bs) :
    sumOver m f ≤ sumOver m g := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
    simp only [sumOver]
    exact Nat.add_le_add (ih (fun bs => h (.cons false bs))) (ih (fun bs => h (.cons true bs)))

theorem sumOver_flip {m : Nat} (t : Fin m) (f : Bits m → Nat) :
    sumOver m (fun bs => f (bs.flip t)) = sumOver m f := by
  induction m with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    cases t with
    | mk idx h =>
      cases idx with
      | zero =>
        simp only [sumOver, Bits.flip, Bits.get, Bits.set, Bool.not_false, Bool.not_true]
        exact Nat.add_comm _ _
      | succ k =>
        simp only [sumOver, Bits.flip, Bits.get, Bits.set]
        exact congr (congrArg (· + ·) (ih ⟨k, Nat.lt_of_succ_lt_succ h⟩ (fun bs => f (.cons false bs))))
          (ih ⟨k, Nat.lt_of_succ_lt_succ h⟩ (fun bs => f (.cons true bs)))

theorem sumOver_pair_wire {m : Nat} (t : Fin m) (f : Bits m → Nat) :
    sumOver m (fun bs => f (bs.set t false) + f (bs.set t true)) = 2 * sumOver m f := by
  induction m with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    cases t with
    | mk idx h =>
      cases idx with
      | zero =>
        simp only [sumOver, Bits.set]
        rw [sumOver_add]
        omega
      | succ k =>
        simp only [sumOver, Bits.set]
        rw [ih ⟨k, Nat.lt_of_succ_lt_succ h⟩ (fun bs => f (.cons false bs)),
            ih ⟨k, Nat.lt_of_succ_lt_succ h⟩ (fun bs => f (.cons true bs))]
        omega

theorem sumOver_ctrl_flip {m : Nat} (t : Fin m) (cond : Bits m → Bool)
    (hIndep : ∀ bs, cond (bs.flip t) = cond bs) (f : Bits m → Nat) :
    sumOver m (fun bs => f (if cond bs then bs.flip t else bs)) = sumOver m f := by
  let g : Bits m → Nat := fun bs => f (if cond bs then bs.flip t else bs)
  have h1 : sumOver m g + sumOver m (fun bs => g (bs.flip t)) =
      sumOver m f + sumOver m (fun bs => f (bs.flip t)) := by
    rw [← sumOver_add, ← sumOver_add]
    apply sumOver_congr
    intro bs
    dsimp [g]
    rw [hIndep bs, Bits.flip_flip]
    cases cond bs
    · rfl
    · exact Nat.add_comm _ _
  rw [sumOver_flip t g, sumOver_flip t f] at h1
  show sumOver m g = sumOver m f
  omega

theorem int_natAbs_sq (x : Int) : ((x.natAbs ^ 2 : Nat) : Int) = x * x := by
  rw [Nat.pow_two, Int.natCast_mul]
  cases x with
  | ofNat n => rfl
  | negSucc n =>
    simp [Int.natAbs, Int.negSucc_eq, Int.neg_mul, Int.mul_neg]

theorem parallelogram_natAbs (a b : Int) :
    (a + b).natAbs ^ 2 + (a - b).natAbs ^ 2 = 2 * (a.natAbs ^ 2 + b.natAbs ^ 2) := by
  apply Int.ofNat.inj
  show (((a + b).natAbs ^ 2 + (a - b).natAbs ^ 2 : Nat) : Int) =
    ((2 * (a.natAbs ^ 2 + b.natAbs ^ 2) : Nat) : Int)
  simp only [Int.natCast_add, Int.natCast_mul, int_natAbs_sq]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
      Int.mul_comm b a]
  omega

theorem applyQGate_norm_step {m : Nat} (g : QGate m) (st : QState m) :
    stateNormSq (applyQGate g st) =
      match g with
      | .h _ => 2 * stateNormSq st
      | _ => stateNormSq st := by
  cases g with
  | x t =>
    exact sumOver_flip t (fun bs => (st.amp bs).natAbs ^ 2)
  | cnot c t h =>
    have hEq : stateNormSq (applyQGate (.cnot c t h) st) =
        sumOver m (fun bs => (st.amp (if bs.get c then bs.flip t else bs)).natAbs ^ 2) := by
      apply sumOver_congr
      intro bs
      cases hc : bs.get c <;> simp [applyQGate, hc]
    rw [hEq]
    exact sumOver_ctrl_flip t (fun bs => bs.get c)
      (fun bs => Bits.get_set_ne bs h.symm _) (fun bs => (st.amp bs).natAbs ^ 2)
  | toffoli c1 c2 t h1 h2 =>
    have hEq : stateNormSq (applyQGate (.toffoli c1 c2 t h1 h2) st) =
        sumOver m (fun bs =>
          (st.amp (if bs.get c1 && bs.get c2 then bs.flip t else bs)).natAbs ^ 2) := by
      apply sumOver_congr
      intro bs
      cases hc : (bs.get c1 && bs.get c2) <;> simp only [applyQGate, hc] <;> rfl
    rw [hEq]
    refine sumOver_ctrl_flip t (fun bs => bs.get c1 && bs.get c2) ?_
      (fun bs => (st.amp bs).natAbs ^ 2)
    intro bs
    unfold Bits.flip
    rw [Bits.get_set_ne bs h1.symm _, Bits.get_set_ne bs h2.symm _]
  | h t =>
    let g : Bits m → Nat := fun bs => ((applyQGate (.h t) st).amp bs).natAbs ^ 2
    let f : Bits m → Nat := fun bs => (st.amp bs).natAbs ^ 2
    have hPair : sumOver m g + sumOver m (fun bs => g (bs.flip t)) =
        sumOver m (fun bs => 2 * (f (bs.set t false) + f (bs.set t true))) := by
      rw [← sumOver_add]
      apply sumOver_congr
      intro bs
      dsimp [g, f, applyQGate]
      have hget : (bs.flip t).get t = !(bs.get t) := by
        unfold Bits.flip; exact Bits.get_set_same bs t _
      have hf : (bs.flip t).set t false = bs.set t false := by
        unfold Bits.flip; exact Bits.set_set_same bs t _ false
      have ht : (bs.flip t).set t true = bs.set t true := by
        unfold Bits.flip; exact Bits.set_set_same bs t _ true
      rw [hget, hf, ht]
      cases bs.get t
      · simp only [Bool.not_false, ite_false, ite_true]
        exact parallelogram_natAbs (st.amp (bs.set t false)) (st.amp (bs.set t true))
      · simp only [Bool.not_true, ite_true, ite_false]
        rw [Nat.add_comm]
        exact parallelogram_natAbs (st.amp (bs.set t false)) (st.amp (bs.set t true))
    rw [sumOver_flip t g, sumOver_mul_left, sumOver_pair_wire] at hPair
    change sumOver m g = 2 * sumOver m f
    omega

theorem applyQGate_norm_preserving {m : Nat} (g : QGate m) (st : QState m)
    (hNorm : stateNormSq st = 2 ^ st.hadamards) :
    stateNormSq (applyQGate g st) = 2 ^ (applyQGate g st).hadamards := by
  rw [applyQGate_norm_step]
  cases g <;> simp [applyQGate, hNorm, Nat.pow_succ] <;> omega

theorem evalQGates_norm_preserving {m : Nat} (gs : List (QGate m)) :
    ∀ (st : QState m),
      stateNormSq st = 2 ^ st.hadamards →
      stateNormSq (evalQGates gs st) = 2 ^ (evalQGates gs st).hadamards := by
  induction gs with
  | nil => intro st h; exact h
  | cons g gs ih =>
    intro st h
    exact ih (applyQGate g st) (applyQGate_norm_preserving g st h)

theorem stateNormSq_basisState {m : Nat} (s : Bits m) :
    stateNormSq (basisState s) = 1 := by
  unfold stateNormSq basisState
  have h : (fun bs : Bits m => (if bs = s then (1 : Int) else 0).natAbs ^ 2) =
      (fun bs : Bits m => if bs = s then 1 else 0) := by
    funext bs
    by_cases heq : bs = s <;> simp [heq]
  rw [h, sumOver_ite_eq]

theorem runQuantum_norm_preserving {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    stateNormSq (runQuantum c x) = 2 ^ (runQuantum c x).hadamards := by
  apply evalQGates_norm_preserving
  rw [stateNormSq_basisState]; rfl

theorem acceptWeight_le_stateNormSq {m : Nat} (st : QState m) (out : Fin m) :
    acceptWeight st out ≤ stateNormSq st := by
  apply sumOver_le
  intro bs
  cases bs.get out <;> simp

theorem runQuantum_acceptWeight_le {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum c x) c.output ≤ 2 ^ (runQuantum c x).hadamards := by
  rw [← runQuantum_norm_preserving c x]
  exact acceptWeight_le_stateNormSq _ _

theorem accepts_not_rejects {m : Nat} (st : QState m) (out : Fin m) :
    accepts st out → ¬ rejects st out := by
  unfold accepts rejects
  intro ha hr
  have hpos : 0 < 2 ^ st.hadamards := Nat.pow_pos (by decide)
  omega

/-! ### 4. Standalone `3 * t` Compilation Time Bound -/

theorem compileMachine_time_bound {k : Nat} (M : MultiTapeDTM k)
    (n t : Nat) (ys : List OutSym)
    (hHalts : HaltsIn M ⟨M.start, initialTapes k n⟩ t ys) :
    ∃ t', t' ≤ 3 * t ∧
      HaltsIn (compileMachine M)
        ⟨(compileMachine M).start, initialTapes (k + 1) n⟩
        t' (compileStream .idle [] ys) := by
  have ⟨t', ht', hSim⟩ := compileMachine_sim M ⟨M.start, initialTapes k n⟩ t ys hHalts .idle []
  refine ⟨t', by simpa using ht', ?_⟩
  rw [initialTapes_succ]
  exact hSim

theorem compileMachine_circuit_time_bound {k n : Nat} (M : MultiTapeDTM k)
    (c : ClassicalCircuit n) (t : Nat)
    (hHalts : HaltsIn M ⟨M.start, initialTapes k n⟩ t (encodeClassicalCircuit c)) :
    ∃ t', t' ≤ 3 * t ∧
      HaltsIn (compileMachine M)
        ⟨(compileMachine M).start, initialTapes (k + 1) n⟩
        t' (encodeQuantumCircuit (compileCircuit c)) := by
  have ⟨t', ht', hSim⟩ := compileMachine_time_bound M n t (encodeClassicalCircuit c) hHalts
  rw [compileStream_encodeClassicalCircuit] at hSim
  exact ⟨t', ht', hSim⟩

/-! ### 5. Concrete `Factoring` Language and Decision-to-Search Reduction -/

def doubleBits : List Bool → List Bool
  | [] => []
  | b :: bs => b :: b :: doubleBits bs

def encodePairBits (N K : Nat) : List Bool :=
  doubleBits (encodeNatBits N) ++ false :: true :: encodeNatBits K

def decodePairBitsAux : List Bool → List Bool → Option (Nat × Nat)
  | acc, false :: true :: rest => some (decodeNatBits acc.reverse, decodeNatBits rest)
  | acc, false :: false :: rest => decodePairBitsAux (false :: acc) rest
  | acc, true :: true :: rest => decodePairBitsAux (true :: acc) rest
  | _, _ => none

def decodePairBits (xs : List Bool) : Option (Nat × Nat) :=
  decodePairBitsAux [] xs

theorem decodePairBitsAux_doubleBits (xs : List Bool) :
    ∀ (acc ys : List Bool),
      decodePairBitsAux acc (doubleBits xs ++ false :: true :: ys) =
      some (decodeNatBits (acc.reverse ++ xs), decodeNatBits ys) := by
  induction xs with
  | nil =>
    intro acc ys
    simp [doubleBits, decodePairBitsAux]
  | cons b xs ih =>
    intro acc ys
    cases b with
    | false =>
      change decodePairBitsAux (false :: acc) (doubleBits xs ++ false :: true :: ys) = _
      rw [ih (false :: acc) ys]
      simp [List.reverse_cons, List.append_assoc]
    | true =>
      change decodePairBitsAux (true :: acc) (doubleBits xs ++ false :: true :: ys) = _
      rw [ih (true :: acc) ys]
      simp [List.reverse_cons, List.append_assoc]

theorem decodePairBits_encodePairBits (N K : Nat) :
    decodePairBits (encodePairBits N K) = some (N, K) := by
  unfold decodePairBits encodePairBits
  rw [decodePairBitsAux_doubleBits]
  simp [decodeNatBits_encodeNatBits]

/-- Decision language `FACTORING`: `⟨N, K⟩` iff `N` has a nontrivial divisor `d ∈ [2, K]`. -/
def Factoring : Language := fun x =>
  match decodePairBits x with
  | some (N, K) => ∃ d : Nat, 2 ≤ d ∧ d ≤ K ∧ d < N ∧ d ∣ N
  | none => False

theorem Factoring_encodePairBits (N K : Nat) :
    Factoring (encodePairBits N K) ↔ ∃ d : Nat, 2 ≤ d ∧ d ≤ K ∧ d < N ∧ d ∣ N := by
  unfold Factoring
  rw [decodePairBits_encodePairBits]

/-- Binary-search factor extractor using `fuel` calls to a `Factoring` oracle. -/
def searchFactor (oracle : Nat → Nat → Bool) (N : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo ≥ hi then lo
    else
      let mid := (lo + hi) / 2
      match oracle N mid with
      | true => searchFactor oracle N fuel lo mid
      | false => searchFactor oracle N fuel (mid + 1) hi

/-- **Decision-to-search gap (NOT closed).** `findSmallestFactor` is an ordinary Lean function
    that calls an arbitrary `oracle : Nat → Nat → Bool`; in `factoring_search_prime_and_queries`
    the oracle is instantiated as circuit evaluation of a P-uniform family `f`. What is proved
    about it: correctness (`searchFactor_spec`), primality of the result, and the query bound
    `≤ (encodeNatBits N).length` (`findSmallestFactorQueries_le`). What is NOT proved: that
    the search itself is realized as a P-uniform classical family / polynomial-time machine,
    i.e. a single circuit family (or `MultiTapeDTM`) taking `N` and outputting the factor.
    That needs a compiled binary-search driver: `⌊log₂ N⌋ + 1` sequential oracle-circuit
    copies, with the bounds `lo`, `hi`, `mid` computed in-circuit (binary arithmetic and
    comparison gadgets; none were built for this search), plus a
    `RegisterMachine`/emitter proof for that driver in the style of `RM.emitter`. It is
    not a short lemma, so no machine is invented here. The `P_eq_BQP_uniform` and
    `UniformBQP Factoring` hypotheses of the theorems above are also still assumed. -/
def findSmallestFactor (oracle : Nat → Nat → Bool) (N : Nat) : Nat :=
  searchFactor oracle N (encodeNatBits N).length 2 (N - 1)

theorem searchFactor_spec (oracle : Nat → Nat → Bool) (N : Nat)
    (hOrc : ∀ K, oracle N K = true ↔ ∃ d, 2 ≤ d ∧ d ≤ K ∧ d < N ∧ d ∣ N) :
    ∀ (fuel lo hi : Nat),
      2 ≤ lo → lo ≤ hi → hi < N → hi - lo < 2 ^ fuel →
      (∃ d, 2 ≤ d ∧ d ≤ hi ∧ d < N ∧ d ∣ N) →
      (∀ d, 2 ≤ d → d < lo → ¬ d ∣ N) →
      let r := searchFactor oracle N fuel lo hi
      2 ≤ r ∧ r < N ∧ r ∣ N ∧ (∀ d, 2 ≤ d → d < r → ¬ d ∣ N) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi h2 hle hlt hfuel hUpper hLower
    have heq : hi = lo := by simp at hfuel; omega
    subst hi
    let ⟨d, hd2, hdle, _, hdiv⟩ := hUpper
    have hd : d = lo := Decidable.byContradiction fun hne =>
      hLower d hd2 (by omega) hdiv
    subst hd
    exact ⟨h2, hlt, hdiv, hLower⟩
  | succ fuel ih =>
    intro lo hi h2 hle hlt hfuel hUpper hLower
    unfold searchFactor
    by_cases hge : lo ≥ hi
    · simp only [hge, ite_true]
      have heq : hi = lo := by omega
      subst hi
      let ⟨d, hd2, hdle, _, hdiv⟩ := hUpper
      have hd : d = lo := Decidable.byContradiction fun hne =>
        hLower d hd2 (by omega) hdiv
      subst hd
      exact ⟨h2, hlt, hdiv, hLower⟩
    · simp only [hge, ite_false]
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
      cases hCall : oracle N ((lo + hi) / 2) with
      | true =>
        exact ih lo ((lo + hi) / 2) h2 (by omega) (by omega) (by omega)
          ((hOrc _).mp hCall) hLower
      | false =>
        refine ih ((lo + hi) / 2 + 1) hi (by omega) (by omega) hlt (by omega) hUpper ?_
        intro d hd2 hdlt hdiv
        have hTrue := (hOrc ((lo + hi) / 2)).mpr ⟨d, hd2, by omega, by omega, hdiv⟩
        rw [hCall] at hTrue
        exact Bool.false_ne_true hTrue

/-- If `UniformP = UniformBQP` and `Factoring ∈ UniformBQP` (the latter is a hypothesis),
    a P-uniform classical circuit family yields a binary search that, for every composite
    `N`, recovers the smallest divisor `r` of `N` with `r ≥ 2`. Correctness of that divisor is
    proved here. Primality of `r` and the oracle-query bound are proved separately in
    sections 6–7 (`smallest_divisor_isPrime`, `findSmallestFactorQueries_le`,
    `factoring_search_prime_and_queries`). -/
theorem factoring_search_of_p_eq_bqp
    (hShor : UniformBQP Factoring) (hEq : P_eq_BQP_uniform) :
    ∃ f : ClassicalFamily,
      PUniformClassical f ∧
      PolyBounded (fun n => (f n).ancillas) ∧
      PolyBounded (fun n => (f n).gates.length) ∧
      let oracle := fun N K =>
        evalClassical (f (encodePairBits N K).length) (Bits.ofList (encodePairBits N K))
      ∀ N : Nat, (∃ d, 2 ≤ d ∧ d < N ∧ d ∣ N) →
        let r := findSmallestFactor oracle N
        2 ≤ r ∧ r < N ∧ r ∣ N ∧ (∀ d, 2 ≤ d → d < r → ¬ d ∣ N) := by
  have hP : UniformP Factoring := by
    rw [hEq]
    exact hShor
  let ⟨f, hUnif, hAnc, hSize, hDec⟩ := hP
  refine ⟨f, hUnif, hAnc, hSize, ?_⟩
  intro oracle N ⟨d, hd2, hdlt, hdiv⟩
  have hOrc : ∀ K,
      evalClassical (f (encodePairBits N K).length) (Bits.ofList (encodePairBits N K)) = true ↔
      ∃ d, 2 ≤ d ∧ d ≤ K ∧ d < N ∧ d ∣ N := fun K => by
    rw [← Factoring_encodePairBits N K]
    exact (hDec (encodePairBits N K)).symm
  have hBitBound := lt_two_pow_encodeNatBits N
  exact searchFactor_spec _ N hOrc (encodeNatBits N).length 2 (N - 1)
    (by omega) (by omega) (by omega) (by omega)
    ⟨d, hd2, by omega, hdlt, hdiv⟩
    (fun _ h1 h2 => by omega)

/-! ### 6. Primality and Exact Oracle Query Bound -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem smallest_divisor_isPrime {N r : Nat}
    (hr2 : 2 ≤ r) (hrDiv : r ∣ N)
    (hMin : ∀ d, 2 ≤ d → d < r → ¬ d ∣ N) :
    IsPrime r := by
  refine ⟨hr2, ?_⟩
  intro d hdDiv
  let ⟨k, hk⟩ := hdDiv
  have hdPos : d ≠ 0 := by intro h0; subst h0; simp at hk; omega
  have hkPos : k ≠ 0 := by intro h0; subst h0; simp at hk; omega
  have hdLe : d ≤ r := by
    have h2 : d * 1 ≤ d * k := Nat.mul_le_mul_left d (by omega)
    rw [Nat.mul_one, ← hk] at h2
    exact h2
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases heq : d = r
    · exact Or.inr heq
    · exfalso
      let ⟨m, hm⟩ := hrDiv
      have hdDivN : d ∣ N := ⟨k * m, by rw [hm, hk, Nat.mul_assoc]⟩
      exact hMin d (by omega) (by omega) hdDivN

def searchFactorQueries (oracle : Nat → Nat → Bool) (N : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
    if lo ≥ hi then 0
    else
      let mid := (lo + hi) / 2
      match oracle N mid with
      | true => 1 + searchFactorQueries oracle N fuel lo mid
      | false => 1 + searchFactorQueries oracle N fuel (mid + 1) hi

def findSmallestFactorQueries (oracle : Nat → Nat → Bool) (N : Nat) : Nat :=
  searchFactorQueries oracle N (encodeNatBits N).length 2 (N - 1)

theorem searchFactorQueries_le_fuel (oracle : Nat → Nat → Bool) (N : Nat) :
    ∀ (fuel lo hi : Nat), searchFactorQueries oracle N fuel lo hi ≤ fuel
  | 0, _, _ => Nat.le_refl 0
  | fuel + 1, lo, hi => by
    unfold searchFactorQueries
    by_cases hge : lo ≥ hi
    · simp only [hge, ite_true]
      exact Nat.zero_le _
    · simp only [hge, ite_false]
      cases oracle N ((lo + hi) / 2) with
      | true =>
        have ih := searchFactorQueries_le_fuel oracle N fuel lo ((lo + hi) / 2)
        dsimp only
        omega
      | false =>
        have ih := searchFactorQueries_le_fuel oracle N fuel ((lo + hi) / 2 + 1) hi
        dsimp only
        omega

theorem findSmallestFactorQueries_le (oracle : Nat → Nat → Bool) (N : Nat) :
    findSmallestFactorQueries oracle N ≤ (encodeNatBits N).length :=
  searchFactorQueries_le_fuel oracle N (encodeNatBits N).length 2 (N - 1)

theorem two_pow_pred_encodeNatBitsAux_le :
    ∀ (fuel n : Nat), 1 ≤ n → n < fuel →
      2 ^ ((encodeNatBitsAux fuel n).length - 1) ≤ n
  | 0, _, _, h => by omega
  | fuel + 1, n, h1, hlt => by
    unfold encodeNatBitsAux
    have hn0 : n ≠ 0 := by omega
    simp only [beq_iff_eq, hn0, ite_false, List.length_cons, Nat.add_sub_cancel]
    by_cases hdiv : n / 2 = 0
    · cases fuel with
      | zero => simp [encodeNatBitsAux]; omega
      | succ f => simp [encodeNatBitsAux, hdiv]; omega
    · have ih := two_pow_pred_encodeNatBitsAux_le fuel (n / 2) (by omega) (by omega)
      have hlenPos : 1 ≤ (encodeNatBitsAux fuel (n / 2)).length := by
        cases fuel with
        | zero => omega
        | succ f =>
          unfold encodeNatBitsAux
          simp only [beq_iff_eq, hdiv, ite_false, List.length_cons]
          omega
      have hsub : (encodeNatBitsAux fuel (n / 2)).length =
          ((encodeNatBitsAux fuel (n / 2)).length - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      omega

/-- Confirms `(encodeNatBits N).length` is `⌊log₂ N⌋ + 1` for all `N ≥ 1`. -/
theorem two_pow_pred_encodeNatBits_le {N : Nat} (hN : 1 ≤ N) :
    2 ^ ((encodeNatBits N).length - 1) ≤ N :=
  two_pow_pred_encodeNatBitsAux_le (N + 1) N hN (Nat.lt_succ_self N)

/-! ### 7. Linking the Query Count to `searchFactor`, and the Combined Corollary -/

/-- `searchFactor` instrumented to return `(result, number of oracle calls)`; the count is
    incremented exactly at each `oracle N mid` call. -/
def searchFactorCounted (oracle : Nat → Nat → Bool) (N : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, lo, _ => (lo, 0)
  | fuel + 1, lo, hi =>
    if lo ≥ hi then (lo, 0)
    else
      let mid := (lo + hi) / 2
      match oracle N mid with
      | true =>
        let r := searchFactorCounted oracle N fuel lo mid
        (r.1, r.2 + 1)
      | false =>
        let r := searchFactorCounted oracle N fuel (mid + 1) hi
        (r.1, r.2 + 1)

/-- The instrumented search returns the same result as `searchFactor` and its count equals
    `searchFactorQueries`, so `searchFactorQueries` is the number of oracle calls that
    `searchFactor` actually makes. -/
theorem searchFactorCounted_spec (oracle : Nat → Nat → Bool) (N : Nat) :
    ∀ (fuel lo hi : Nat),
      (searchFactorCounted oracle N fuel lo hi).1 = searchFactor oracle N fuel lo hi ∧
      (searchFactorCounted oracle N fuel lo hi).2 = searchFactorQueries oracle N fuel lo hi
  | 0, lo, hi => ⟨rfl, rfl⟩
  | fuel + 1, lo, hi => by
    unfold searchFactorCounted searchFactor searchFactorQueries
    by_cases hge : lo ≥ hi
    · simp [hge]
    · simp only [hge, ite_false]
      cases oracle N ((lo + hi) / 2) with
      | true =>
        have ih := searchFactorCounted_spec oracle N fuel lo ((lo + hi) / 2)
        exact ⟨ih.1, by simp only [ih.2]; omega⟩
      | false =>
        have ih := searchFactorCounted_spec oracle N fuel ((lo + hi) / 2 + 1) hi
        exact ⟨ih.1, by simp only [ih.2]; omega⟩

/-- (Gap flag: the search driver `findSmallestFactor` is not compiled to a P-uniform family
    here; see the comment on `findSmallestFactor`. Only the oracle is a P-uniform family.)

    Combined statement: under `UniformP = UniformBQP` and `Factoring ∈ UniformBQP`
    (hypothesis), there is a P-uniform polynomial-size classical family whose binary search
    returns, for every composite `N`, the smallest divisor `r ≥ 2`, which is prime, using at
    most `(encodeNatBits N).length` oracle queries, where `2 ^ (length - 1) ≤ N`
    (i.e. at most `⌊log₂ N⌋ + 1`). -/
theorem factoring_search_prime_and_queries
    (hShor : UniformBQP Factoring) (hEq : P_eq_BQP_uniform) :
    ∃ f : ClassicalFamily,
      PUniformClassical f ∧
      PolyBounded (fun n => (f n).ancillas) ∧
      PolyBounded (fun n => (f n).gates.length) ∧
      let oracle := fun N K =>
        evalClassical (f (encodePairBits N K).length) (Bits.ofList (encodePairBits N K))
      ∀ N : Nat, (∃ d, 2 ≤ d ∧ d < N ∧ d ∣ N) →
        let r := findSmallestFactor oracle N
        (2 ≤ r ∧ r < N ∧ r ∣ N ∧ (∀ d, 2 ≤ d → d < r → ¬ d ∣ N)) ∧
        IsPrime r ∧
        (searchFactorCounted oracle N (encodeNatBits N).length 2 (N - 1)).1 = r ∧
        (searchFactorCounted oracle N (encodeNatBits N).length 2 (N - 1)).2
          ≤ (encodeNatBits N).length ∧
        2 ^ ((encodeNatBits N).length - 1) ≤ N := by
  let ⟨f, hU, hA, hS, hSpec⟩ := factoring_search_of_p_eq_bqp hShor hEq
  refine ⟨f, hU, hA, hS, ?_⟩
  intro oracle N hN
  have hSpecN := hSpec N hN
  let ⟨d, hd2, hdlt, _⟩ := hN
  have hCnt := searchFactorCounted_spec oracle N (encodeNatBits N).length 2 (N - 1)
  refine ⟨hSpecN, smallest_divisor_isPrime hSpecN.1 hSpecN.2.2.1 hSpecN.2.2.2, hCnt.1, ?_,
    two_pow_pred_encodeNatBits_le (by omega)⟩
  rw [hCnt.2]
  exact findSmallestFactorQueries_le oracle N

end PvsBQP
