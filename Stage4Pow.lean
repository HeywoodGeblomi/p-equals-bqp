import Stage4MulCircuit

/-!
# Stage 4, in-circuit powering, part 1: repeated squaring

From a base `a` held in a `w`-bit INPUT register and the modulus `N` in a register, the
circuit `powA` computes `a mod N` (a multiplication by the structural constant `1`) and then
squares `j` times, leaving `a^(2^j) mod N` in a register of its work area.  Nothing about `N`,
`a` or `j` is precomputed: the gate list depends only on `w`, `j` and register positions.
`powClean_spec` is the clean-ancilla version (Bennett): target `← a^(2^j) mod N`, all other
wires (work area included) restored.
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev

/-! ### `j` squarings -/

def sqG (Nr w : Nat) : Nat → Nat → Nat → List AG
  | _, 0, _ => []
  | Cb, j + 1, p => mulOutG Cb Cb w Nr (w + 1) p ++
      sqG Nr w (mulOutRes (w + 1) w p) j (p + mulOutSize (w + 1) w)

def sqRes (w : Nat) : Nat → Nat → Nat → Nat
  | Cb, 0, _ => Cb
  | _, j + 1, p => sqRes w (mulOutRes (w + 1) w p) j (p + mulOutSize (w + 1) w)

theorem sqRes_loc (w : Nat) : ∀ (Cb j p : Nat), sqRes w Cb j p = Cb ∨
    (p ≤ sqRes w Cb j p ∧ sqRes w Cb j p + (w + 1) ≤ p + j * mulOutSize (w + 1) w)
  | _, 0, _ => Or.inl rfl
  | Cb, j + 1, p => by
    right
    show p ≤ sqRes w (mulOutRes (w + 1) w p) j (p + mulOutSize (w + 1) w) ∧
      sqRes w (mulOutRes (w + 1) w p) j (p + mulOutSize (w + 1) w) + (w + 1) ≤
        p + (j + 1) * mulOutSize (w + 1) w
    have e : (j + 1) * mulOutSize (w + 1) w = j * mulOutSize (w + 1) w + mulOutSize (w + 1) w := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [e]
    have hl := mulOutRes_loc (w + 1) w p
    rcases sqRes_loc w (mulOutRes (w + 1) w p) j (p + mulOutSize (w + 1) w) with h | h
    · rw [h]; omega
    · omega

theorem sqG_writes (Nr w : Nat) : ∀ (Cb j p : Nat),
    WritesIn (fun i => p ≤ i ∧ i < p + j * mulOutSize (w + 1) w) (sqG Nr w Cb j p)
  | _, 0, _ => fun g hg => by simp [sqG] at hg
  | Cb, j + 1, p => by
    have e : (j + 1) * mulOutSize (w + 1) w = j * mulOutSize (w + 1) w + mulOutSize (w + 1) w := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [e]
    exact writes_append (writes_mono (fun i h => by omega) (mulOutG_writes _ _ _ _ _ _))
      (writes_mono (fun i h => by omega) (sqG_writes Nr w _ j _))

theorem sqG_touch (Nr w : Nat) : ∀ (Cb j p : Nat),
    Touch (fun i => (p ≤ i ∧ i < p + j * mulOutSize (w + 1) w) ∨ (Cb ≤ i ∧ i < Cb + (w + 1)) ∨
      (Nr ≤ i ∧ i < Nr + (w + 1))) (sqG Nr w Cb j p)
  | _, 0, _ => fun g hg => by simp [sqG] at hg
  | Cb, j + 1, p => by
    have e : (j + 1) * mulOutSize (w + 1) w = j * mulOutSize (w + 1) w + mulOutSize (w + 1) w := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [e]
    have hl := mulOutRes_loc (w + 1) w p
    exact touch_append (touch_mono (fun i h => by omega) (mulOutG_touch _ _ _ _ _ _))
      (touch_mono (fun i h => by omega) (sqG_touch Nr w _ j _))

theorem sqG_valid (Nr w : Nat) : ∀ (Cb j p : Nat), Out Cb (w + 1) p (j * mulOutSize (w + 1) w) →
    Out Nr (w + 1) p (j * mulOutSize (w + 1) w) → Valid (sqG Nr w Cb j p)
  | _, 0, _, _, _ => fun g hg => by simp [sqG] at hg
  | Cb, j + 1, p, hC, hN => by
    have e : (j + 1) * mulOutSize (w + 1) w = j * mulOutSize (w + 1) w + mulOutSize (w + 1) w := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [e] at hC hN
    unfold Out at hC hN
    have hl := mulOutRes_loc (w + 1) w p
    exact valid_append (mulOutG_valid _ _ _ _ _ _ (by unfold Out; omega) (by unfold Out; omega)
      (by unfold Out; omega))
      (sqG_valid Nr w _ j _ (by unfold Out; omega) (by unfold Out; omega))

theorem sq_pow_mod (C N j : Nat) : (C * C % N) ^ (2 ^ j) % N = C ^ (2 ^ (j + 1)) % N := by
  rw [← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul, show 2 ^ (j + 1) = 2 * 2 ^ j from Nat.pow_succ']

/-- **Repeated squaring (proved).**  `C < N ≤ 2^w` in register `Cb`: after `sqG`, the result
    register holds `C^(2^j) mod N`; only the zeroed region changes. -/
theorem sq_spec (Nr w : Nat) : ∀ (Cb j p : Nat) (σ : Asg),
    Out Cb (w + 1) p (j * mulOutSize (w + 1) w) → Out Nr (w + 1) p (j * mulOutSize (w + 1) w) →
    (∀ i, p ≤ i → i < p + j * mulOutSize (w + 1) w → σ i = false) →
    val σ Cb (w + 1) < val σ Nr (w + 1) → val σ Nr (w + 1) ≤ 2 ^ w →
    val (run (sqG Nr w Cb j p) σ) (sqRes w Cb j p) (w + 1) = val σ Cb (w + 1) ^ (2 ^ j) % val σ Nr (w + 1)
  | Cb, 0, p, σ, _, _, _, hC, _ => by
    show val σ Cb (w + 1) = _
    rw [Nat.pow_zero, Nat.pow_one, Nat.mod_eq_of_lt hC]
  | Cb, j + 1, p, σ, hCo, hNo, hz, hC, hNw => by
    have e : (j + 1) * mulOutSize (w + 1) w = j * mulOutSize (w + 1) w + mulOutSize (w + 1) w := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [e] at hCo hNo hz
    unfold Out at hCo hNo
    have hl := mulOutRes_loc (w + 1) w p
    have h2N : 2 * val σ Nr (w + 1) ≤ 2 ^ (w + 1) := by rw [Nat.pow_succ]; omega
    have m := mulOut_spec Cb Cb w Nr (w + 1) p (by unfold Out; omega) (by unfold Out; omega)
      (by unfold Out; omega) σ (fun i a b => hz i a (by omega)) hC h2N
    have hlow : val σ Cb w = val σ Cb (w + 1) := val_low _ _ _ (by omega)
    rw [hlow] at m
    obtain ⟨fr, hv⟩ := m
    show val (run (mulOutG Cb Cb w Nr (w + 1) p ++
      sqG Nr w (mulOutRes (w + 1) w p) j (p + mulOutSize (w + 1) w)) σ)
      (sqRes w (mulOutRes (w + 1) w p) j (p + mulOutSize (w + 1) w)) (w + 1) = _
    rw [run_append]
    have hN1 : val (run (mulOutG Cb Cb w Nr (w + 1) p) σ) Nr (w + 1) = val σ Nr (w + 1) :=
      val_congr (fun i a b => fr i (by omega))
    have hN2 : 0 < val σ Nr (w + 1) := by omega
    rw [sq_spec Nr w _ j _ _ (by unfold Out; omega) (by unfold Out; omega)
      (fun i a b => by rw [fr i (by omega)]; exact hz i (by omega) (by omega))
      (by rw [hv, hN1]; exact Nat.mod_lt _ hN2) (by rw [hN1]; exact hNw), hv, hN1, sq_pow_mod]

/-! ### `a mod N`, then square: `powA` -/

def powA (Ab Nr w j p : Nat) : List AG :=
  [AG.x p] ++ mulOutG p Ab w Nr (w + 1) (p + (w + 1)) ++
    sqG Nr w (mulOutRes (w + 1) w (p + (w + 1))) j (p + (w + 1) + mulOutSize (w + 1) w)

def powSize (w j : Nat) : Nat := (w + 1) + mulOutSize (w + 1) w + j * mulOutSize (w + 1) w

def powRes (w j p : Nat) : Nat :=
  sqRes w (mulOutRes (w + 1) w (p + (w + 1))) j (p + (w + 1) + mulOutSize (w + 1) w)

theorem powRes_loc (w j p : Nat) : p ≤ powRes w j p ∧ powRes w j p + (w + 1) ≤ p + powSize w j := by
  unfold powRes powSize
  have hl := mulOutRes_loc (w + 1) w (p + (w + 1))
  rcases sqRes_loc w (mulOutRes (w + 1) w (p + (w + 1))) j (p + (w + 1) + mulOutSize (w + 1) w)
    with h | h
  · rw [h]; omega
  · omega

theorem powA_writes (Ab Nr w j p : Nat) :
    WritesIn (fun i => p ≤ i ∧ i < p + powSize w j) (powA Ab Nr w j p) := by
  unfold powA powSize
  refine writes_append (writes_append ?_ ?_) ?_
  · intro g hg; simp at hg; subst hg; simp only [AG.tgt]; omega
  · exact writes_mono (fun i h => by omega) (mulOutG_writes _ _ _ _ _ _)
  · exact writes_mono (fun i h => by omega) (sqG_writes _ _ _ _ _)

theorem powA_touch (Ab Nr w j p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + powSize w j) ∨ (Ab ≤ i ∧ i < Ab + w) ∨
      (Nr ≤ i ∧ i < Nr + (w + 1))) (powA Ab Nr w j p) := by
  unfold powA powSize
  have hl := mulOutRes_loc (w + 1) w (p + (w + 1))
  refine touch_append (touch_append ?_ ?_) ?_
  · intro g hg; simp at hg; subst hg; simp only [AG.all]; omega
  · exact touch_mono (fun i h => by omega) (mulOutG_touch _ _ _ _ _ _)
  · exact touch_mono (fun i h => by omega) (sqG_touch _ _ _ _ _)

theorem powA_valid (Ab Nr w j p : Nat) (hA : Out Ab w p (powSize w j))
    (hN : Out Nr (w + 1) p (powSize w j)) : Valid (powA Ab Nr w j p) := by
  unfold powA
  unfold Out powSize at *
  have hl := mulOutRes_loc (w + 1) w (p + (w + 1))
  refine valid_append (valid_append ?_ ?_) ?_
  · intro g hg; simp at hg; subst hg; trivial
  · exact mulOutG_valid _ _ _ _ _ _ (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
  · exact sqG_valid _ _ _ _ _ (by unfold Out; omega) (by unfold Out; omega)

/-- **In-circuit powering (proved).**  Base `a` in a `w`-bit register (ANY value), modulus
    `N` in a `(w+1)`-bit register, `2 ≤ N ≤ 2^w`, zeroed region: `powA` leaves
    `a^(2^j) mod N` in register `powRes` and changes nothing outside its region. -/
theorem powA_spec (Ab Nr w j p : Nat) (σ : Asg) (hA : Out Ab w p (powSize w j))
    (hN : Out Nr (w + 1) p (powSize w j)) (hz : ∀ i, p ≤ i → i < p + powSize w j → σ i = false)
    (hN2 : 2 ≤ val σ Nr (w + 1)) (hNw : val σ Nr (w + 1) ≤ 2 ^ w) :
    (∀ i, ¬ (p ≤ i ∧ i < p + powSize w j) → run (powA Ab Nr w j p) σ i = σ i) ∧
    val (run (powA Ab Nr w j p) σ) (powRes w j p) (w + 1) =
      val σ Ab w ^ (2 ^ j) % val σ Nr (w + 1) := by
  refine ⟨fun i hi => run_frame (powA_writes _ _ _ _ _) σ hi, ?_⟩
  unfold Out powSize at *
  have hl := mulOutRes_loc (w + 1) w (p + (w + 1))
  have h2N : 2 * val σ Nr (w + 1) ≤ 2 ^ (w + 1) := by rw [Nat.pow_succ]; omega
  unfold powA powRes
  rw [run_append, run_append]
  -- the constant 1
  have s1 : ∀ i, run [AG.x p] σ i = if i = p then !σ i else σ i := fun i => rfl
  have v1 : val (run [AG.x p] σ) p (w + 1) = 1 := by
    show ((run [AG.x p] σ) p).toNat + 2 * val (run [AG.x p] σ) (p + 1) w = 1
    rw [s1, ite_t rfl, hz p (Nat.le_refl _) (by omega),
      val_zero (fun i a b => by rw [s1, ite_f (by omega)]; exact hz i (by omega) (by omega))]
    rfl
  have fr1 : ∀ i, i ≠ p → run [AG.x p] σ i = σ i := fun i h => by rw [s1, ite_f h]
  have vN1 : val (run [AG.x p] σ) Nr (w + 1) = val σ Nr (w + 1) :=
    val_congr (fun i a b => fr1 i (by omega))
  have vA1 : val (run [AG.x p] σ) Ab w = val σ Ab w := val_congr (fun i a b => fr1 i (by omega))
  obtain ⟨fr2, hv2⟩ := mulOut_spec p Ab w Nr (w + 1) (p + (w + 1)) (by unfold Out; omega)
    (by unfold Out; omega) (by unfold Out; omega) (run [AG.x p] σ)
    (fun i a b => by rw [fr1 i (by omega)]; exact hz i (by omega) (by omega))
    (by rw [v1, vN1]; omega) (by rw [vN1]; exact h2N)
  rw [v1, vA1, vN1, Nat.one_mul] at hv2
  have vN2 : val (run (mulOutG p Ab w Nr (w + 1) (p + (w + 1))) (run [AG.x p] σ)) Nr (w + 1) =
      val σ Nr (w + 1) := by
    rw [← vN1]; exact val_congr (fun i a b => fr2 i (by omega))
  rw [sq_spec Nr w _ j _ _ (by unfold Out; omega) (by unfold Out; omega)
    (fun i a b => by rw [fr2 i (by omega), fr1 i (by omega)]; exact hz i (by omega) (by omega))
    (by rw [hv2, vN2]; exact Nat.mod_lt _ (by omega)) (by rw [vN2]; exact hNw), hv2, vN2,
    ← Nat.pow_mod]

/-- **Clean-ancilla in-circuit powering (proved).**  Target register `Tb` (`w` bits, zero)
    receives `a^(2^j) mod N`; every other wire, including the whole work area, is restored. -/
theorem powClean_spec (Ab Nr Tb w j p : Nat) (σ : Asg) (hA : Out Ab w p (powSize w j))
    (hN : Out Nr (w + 1) p (powSize w j)) (hT : Out Tb w p (powSize w j))
    (hTA : Tb + w ≤ Ab ∨ Ab + w ≤ Tb) (hTN : Tb + w ≤ Nr ∨ Nr + (w + 1) ≤ Tb)
    (hz : ∀ i, p ≤ i → i < p + powSize w j → σ i = false)
    (hTz : ∀ i, Tb ≤ i → i < Tb + w → σ i = false)
    (hN2 : 2 ≤ val σ Nr (w + 1)) (hNw : val σ Nr (w + 1) ≤ 2 ^ w) :
    (∀ i, ¬ (Tb ≤ i ∧ i < Tb + w) →
      run (powA Ab Nr w j p ++ copyG (powRes w j p) Tb w ++ (powA Ab Nr w j p).reverse) σ i = σ i) ∧
    val (run (powA Ab Nr w j p ++ copyG (powRes w j p) Tb w ++ (powA Ab Nr w j p).reverse) σ) Tb w =
      val σ Ab w ^ (2 ^ j) % val σ Nr (w + 1) := by
  have hl := powRes_loc w j p
  unfold Out at hA hN hT
  have b := blk_spec (powRes w j p) Tb w (powA_touch Ab Nr w j p) (powA_valid Ab Nr w j p
    (by unfold Out; omega) (by unfold Out; omega)) (fun i a b => by omega) (fun i a b => by omega) σ
  obtain ⟨_, hv⟩ := powA_spec Ab Nr w j p σ (by unfold Out; omega) (by unfold Out; omega) hz hN2 hNw
  refine ⟨fun i hi => by rw [b, ite_f hi], ?_⟩
  have hlt : val σ Ab w ^ (2 ^ j) % val σ Nr (w + 1) < 2 ^ w :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hNw
  rw [← hv] at hlt ⊢
  rw [← val_low _ _ _ hlt]
  apply val_of_bits; intro i hi
  rw [b, ite_t (by omega), hTz _ (by omega) (by omega), Nat.add_sub_cancel_left]
  simp

/-! ### Gate counts -/

theorem length_mulOutG (Mb xb m Nr n p : Nat) : (mulOutG Mb xb m Nr n p).length = m * (33 * n + 6) :=
  length_mulLoopG _ _ _ _ _ _ _

theorem length_sqG (Nr w : Nat) : ∀ (Cb j p : Nat),
    (sqG Nr w Cb j p).length = j * (w * (33 * (w + 1) + 6))
  | _, 0, _ => by simp [sqG]
  | Cb, j + 1, p => by
    simp only [sqG, List.length_append, length_mulOutG, length_sqG Nr w _ j _]
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem length_powA (Ab Nr w j p : Nat) :
    (powA Ab Nr w j p).length = 1 + (j + 1) * (w * (33 * (w + 1) + 6)) := by
  simp only [powA, List.length_append, length_mulOutG, length_sqG, List.length_cons, List.length_nil]
  rw [Nat.add_mul, Nat.one_mul]; omega

end Arith
end Stage4
end PvsBQP
