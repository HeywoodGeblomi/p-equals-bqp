import Stage4Inv
import Stage4DivVerify
import Stage4ParseAG
import Stage4PolySize

/-!
# Stage 4: Clean-Ancilla Reversible `AG` GCD, Even-Factor, and GCD-Witness Circuits

Advances the reversible `AG` post-processing residual toward
`BQP Uniformity.pUniform FactoringLang`:

## Proved here (zero `sorry`, standard axioms only)
1. **Unconditional Euclidean GCD (`euStep_gcd`, `euIter_gcd`, `eu_gcd`)**:
   without assuming `Nat.gcd N a = 1`, `euIter N (2 * (w + 1)) (euStart N a)` terminates with
   `r1 = 0` and `r0 = Nat.gcd N a` for every `N ≤ 2 ^ w` and `a < N`.
2. **Clean-ancilla Bennett GCD (`gcdCleanG`, `gcdCleanG_spec`, `length_gcdCleanG_poly`)**:
   wraps `invInitG ++ euLoopG` in Bennett compute–copy–uncompute to XOR `Nat.gcd N a` into a
   target `(w + 1)`-bit register `Tb` while restoring all `gcdSize w ≤ 80 * (w + 1) ^ 3`
   scratch wires to `false`, in `O(w ^ 3)` `AG` gates.
3. **Clean-ancilla Even-Factor Check (`evenFactorCheckG`, `evenFactorCheckG_spec`,
   `evenFactorCheckG_sound`)**:
   computes `decide (4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k)` cleanly on `(w + 1)`-bit registers `Nb, Kb`
   (for `2 ≤ w`) in `O(w)` `AG` gates, and connects `true` directly to
   `FactoringLang (pairBits N k)`.
4. **Clean-ancilla GCD Divisor-Witness Check (`gcdWitnessCheckG`, `gcdWitnessCheckG_spec`,
   `gcdWitnessCheckG_sound`)**:
   composes `gcdCleanG` with `DivVerify.divCheckG` and uncomputes the temporary GCD register,
   flipping `out` iff `g = Nat.gcd N a` satisfies `2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0`
   (implying `FactoringLang (pairBits N k)` via `PostProc.divisorWitness_sound`),
   in `O(w ^ 3)` `AG` gates.
-/

namespace PvsBQP
namespace Stage4
namespace GcdAG

open Arith PostProc DivVerify ParseAG

private theorem natBit_val_eq (σ : Asg) : ∀ (b n k : Nat), k < n →
    natBit (val σ b n) k = σ (b + k)
  | _, 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | b, n + 1, 0, _ => by
    simp only [val, natBit, Nat.pow_zero, Nat.div_one, Nat.add_zero]
    cases σ b <;> simp
  | b, n + 1, k + 1, hk => by
    have hdiv : val σ b (n + 1) / 2 = val σ (b + 1) n := by
      simp only [val]; cases σ b <;> simp <;> omega
    have hbit : natBit (val σ b (n + 1)) (k + 1) = natBit (val σ (b + 1) n) k := by
      simp only [natBit, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul, hdiv]
    rw [hbit, natBit_val_eq σ (b + 1) n k (by omega), show b + 1 + k = b + (k + 1) by omega]

/-! ### Part 1: Unconditional Euclidean GCD via `euIter` -/

theorem euStep_gcd (N : Nat) (s : ES) :
    Nat.gcd (euStep N s).r0 (euStep N s).r1 = Nat.gcd s.r0 s.r1 := by
  unfold euStep
  by_cases h0 : s.r1 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [Nat.gcd_comm s.r1 (s.r0 % s.r1), ← Nat.gcd_rec s.r1 s.r0, Nat.gcd_comm]

theorem euIter_gcd (N : Nat) : ∀ (t : Nat) (s : ES),
    Nat.gcd (euIter N t s).r0 (euIter N t s).r1 = Nat.gcd s.r0 s.r1
  | 0, _ => rfl
  | t + 1, s => by
    show Nat.gcd (euIter N t (euStep N s)).r0 (euIter N t (euStep N s)).r1 = Nat.gcd s.r0 s.r1
    rw [euIter_gcd N t (euStep N s), euStep_gcd N s]

theorem eu_gcd (N a w : Nat) (hNw : N ≤ 2 ^ w) (ha : a < N) :
    (euIter N (invSteps w) (euStart N a)).r0 = Nat.gcd N a := by
  have hlt : (euStart N a).r0 < 2 ^ (w + 1) := by
    show N < 2 ^ (w + 1)
    rw [Nat.pow_succ]; omega
  have hdone : (euIter N (invSteps w) (euStart N a)).r1 = 0 :=
    euIter_done N (w + 1) (euStart N a) (Or.inr ha) hlt
  have hgcd := euIter_gcd N (invSteps w) (euStart N a)
  rw [hdone, Nat.gcd_zero_right] at hgcd
  exact hgcd

/-! ### Part 2: Clean-Ancilla Bennett `gcdCleanG` -/

/-- Scratch size for `gcdFwdG`: Euclidean state block plus `2(w+1)` Euclid loop steps. -/
def gcdSize (w : Nat) : Nat := invOutOff w

/-- Base address of the final `r0 = gcd(N, a)` register inside `gcdFwdG`. -/
def gcdRes (w p : Nat) : Nat := euBase w p (invSteps w) (p + invLoopOff w)

/-- Forward Euclidean computation of `gcd(N, a)` into `gcdRes w p`. -/
def gcdFwdG (Ab Nr w p : Nat) : List AG :=
  invInitG Ab Nr w p ++ euLoopG Nr w p (invSteps w) (p + invLoopOff w)

/-- Clean-ancilla Bennett GCD circuit: XORs `gcd(N, a)` into `Tb` (width `w + 1`) and
    restores all `gcdSize w` scratch wires at `p` to `false`. -/
def gcdCleanG (Ab Nr Tb w p : Nat) : List AG :=
  gcdFwdG Ab Nr w p ++ copyG (gcdRes w p) Tb (w + 1) ++ (gcdFwdG Ab Nr w p).reverse

theorem gcdRes_loc (w p : Nat) :
    p ≤ gcdRes w p ∧ gcdRes w p + (w + 1) ≤ p + gcdSize w := by
  have h := euBase_bound w p
  unfold gcdRes gcdSize invOutOff invLoopOff invStateSize at *
  omega

theorem gcdSize_le (w : Nat) : gcdSize w ≤ 80 * (w + 1) ^ 3 := by
  have h1 : gcdSize w ≤ invSize w := by unfold gcdSize invSize; omega
  exact Nat.le_trans h1 (PolySize.invSize_le w)

theorem gcdFwdG_writes (Ab Nr w p : Nat) :
    WritesIn (fun i => p ≤ i ∧ i < p + gcdSize w) (gcdFwdG Ab Nr w p) := by
  unfold gcdFwdG gcdSize invOutOff invLoopOff
  exact writes_append
    (writes_mono (fun i h => by omega) (invInitG_writes Ab Nr w p))
    (writes_mono (fun i h => by omega) (euLoopG_writes Nr w p (invSteps w) (p + invStateSize w)))

theorem gcdFwdG_touch (Ab Nr w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + gcdSize w) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (Nr ≤ i ∧ i < Nr + (w + 1))) (gcdFwdG Ab Nr w p) := by
  unfold gcdFwdG gcdSize invOutOff invLoopOff
  exact touch_append
    (touch_mono (fun i h => by
      rcases h with h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
      (invInitG_touch Ab Nr w p))
    (touch_mono (fun i h => by
      rcases h with h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by unfold invStateSize at *; omega⟩
      · exact Or.inr (Or.inr h))
      (euLoopG_touch Nr w p (invSteps w) (p + invStateSize w)))

theorem gcdFwdG_valid (Ab Nr w p : Nat)
    (hA : Out Ab (w + 1) p (gcdSize w)) (hN : Out Nr (w + 1) p (gcdSize w))
    (hAN : Ab + (w + 1) ≤ Nr ∨ Nr + (w + 1) ≤ Ab) :
    Valid (gcdFwdG Ab Nr w p) := by
  unfold gcdFwdG gcdSize invOutOff invLoopOff Out at *
  refine valid_append
    (invInitG_valid Ab Nr w p (by unfold Out; omega) (by unfold Out; omega) hAN)
    (euLoopG_valid Nr w p (invSteps w) (p + invStateSize w)
      (by unfold Out invStateSize; omega) (by unfold Out; omega))

theorem gcdCleanG_writes (Ab Nr Tb w p : Nat) :
    WritesIn (fun i => (p ≤ i ∧ i < p + gcdSize w) ∨ (Tb ≤ i ∧ i < Tb + (w + 1)))
      (gcdCleanG Ab Nr Tb w p) := by
  unfold gcdCleanG
  refine writes_append (writes_append
    (writes_mono (fun i h => Or.inl h) (gcdFwdG_writes Ab Nr w p))
    (writes_mono (fun i h => Or.inr h) (copyG_writes (gcdRes w p) Tb (w + 1))))
    (writes_mono (fun i h => Or.inl h)
      (fun g hg => gcdFwdG_writes Ab Nr w p g (List.mem_reverse.mp hg)))

theorem gcdCleanG_touch (Ab Nr Tb w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + gcdSize w) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (Nr ≤ i ∧ i < Nr + (w + 1)) ∨ (Tb ≤ i ∧ i < Tb + (w + 1)))
      (gcdCleanG Ab Nr Tb w p) := by
  unfold gcdCleanG
  have hr := gcdRes_loc w p
  refine touch_append (touch_append
    (touch_mono (fun i h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
      (gcdFwdG_touch Ab Nr w p))
    (touch_mono (fun i h => by
      rcases h with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inr h)))
      (copyG_touch (gcdRes w p) Tb (w + 1))))
    (touch_reverse (touch_mono (fun i h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
      (gcdFwdG_touch Ab Nr w p)))

theorem gcdCleanG_valid (Ab Nr Tb w p : Nat)
    (hA : Out Ab (w + 1) p (gcdSize w)) (hN : Out Nr (w + 1) p (gcdSize w))
    (hT : Out Tb (w + 1) p (gcdSize w))
    (hAN : Ab + (w + 1) ≤ Nr ∨ Nr + (w + 1) ≤ Ab) :
    Valid (gcdCleanG Ab Nr Tb w p) := by
  unfold gcdCleanG
  have hv := gcdFwdG_valid Ab Nr w p hA hN hAN
  have hr := gcdRes_loc w p
  unfold Out at hT
  exact valid_append (valid_append hv (copyG_valid (gcdRes w p) Tb (w + 1) (by omega)))
    (valid_reverse hv)

theorem length_gcdCleanG_poly (Ab Nr Tb w p : Nat) :
    (gcdCleanG Ab Nr Tb w p).length ≤ 6000 * (w + 1) ^ 3 := by
  unfold gcdCleanG gcdFwdG
  simp only [List.length_append, List.length_reverse, length_invInitG, length_euLoopG, length_copyG]
  have heu : euStepLen w ≤ 400 * (w + 1) ^ 2 := by
    unfold euStepLen
    have hdiv : (w + 1) * (11 * w + 15) ≤ 20 * (w + 1) ^ 2 := by
      calc (w + 1) * (11 * w + 15)
          ≤ (w + 1) * (20 * (w + 1)) := Nat.mul_le_mul_left (w + 1) (by omega)
        _ = 20 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    have hmul : (w + 1) * (33 * (w + 1) + 6) ≤ 40 * (w + 1) ^ 2 := by
      calc (w + 1) * (33 * (w + 1) + 6)
          ≤ (w + 1) * (40 * (w + 1)) := Nat.mul_le_mul_left (w + 1) (by omega)
        _ = 40 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    have h1 : (w + 1) ≤ (w + 1) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
    have h2 : 1 ≤ (w + 1) ^ 2 := Nat.le_trans (Nat.succ_pos w) h1
    omega
  have hloop : invSteps w * euStepLen w ≤ 800 * (w + 1) ^ 3 := by
    unfold invSteps
    calc 2 * (w + 1) * euStepLen w
        ≤ 2 * (w + 1) * (400 * (w + 1) ^ 2) := Nat.mul_le_mul_left _ heu
      _ = 800 * ((w + 1) ^ 2 * (w + 1)) := by
          rw [Nat.mul_assoc 2 (w + 1), Nat.mul_left_comm (w + 1) 400, ← Nat.mul_assoc 2 400,
            Nat.mul_comm (w + 1) ((w + 1) ^ 2)]
      _ = 800 * (w + 1) ^ 3 := by rfl
  have hlin : w + 1 ≤ (w + 1) ^ 3 := by
    have h1 : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
    calc w + 1 = (w + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (w + 1) * (w + 1) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = (w + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
  have h1 : 1 ≤ (w + 1) ^ 3 := Nat.le_trans (Nat.succ_pos w) hlin
  omega

/-- **PROVED.** `gcdCleanG` XORs `Nat.gcd N a` into `Tb` (width `w + 1`) cleanly,
    restoring all scratch wires to `false` and leaving all other wires unchanged. -/
theorem gcdCleanG_spec (Ab Nr Tb w p : Nat) (σ : Asg)
    (hA : Out Ab (w + 1) p (gcdSize w)) (hN : Out Nr (w + 1) p (gcdSize w))
    (hT : Out Tb (w + 1) p (gcdSize w))
    (hAN : Ab + (w + 1) ≤ Nr ∨ Nr + (w + 1) ≤ Ab)
    (hAT : Ab + (w + 1) ≤ Tb ∨ Tb + (w + 1) ≤ Ab)
    (hNT : Nr + (w + 1) ≤ Tb ∨ Tb + (w + 1) ≤ Nr)
    (hz : ∀ i, p ≤ i → i < p + gcdSize w → σ i = false)
    (hN2 : 2 ≤ val σ Nr (w + 1)) (hNw : val σ Nr (w + 1) ≤ 2 ^ w)
    (ha : val σ Ab (w + 1) < val σ Nr (w + 1)) :
    let N := val σ Nr (w + 1)
    let a := val σ Ab (w + 1)
    run (gcdCleanG Ab Nr Tb w p) σ = fun i =>
      if Tb ≤ i ∧ i < Tb + (w + 1) then σ i ^^ natBit (Nat.gcd N a) (i - Tb) else σ i := by
  intro N a
  have hA' : Ab + (w + 1) ≤ p ∨ p + invOutOff w ≤ Ab := hA
  have hN' : Nr + (w + 1) ≤ p ∨ p + invOutOff w ≤ Nr := hN
  have hT' : Tb + (w + 1) ≤ p ∨ p + invOutOff w ≤ Tb := hT
  have hfwd_val : val (run (gcdFwdG Ab Nr w p) σ) (gcdRes w p) (w + 1) = Nat.gcd N a := by
    unfold gcdFwdG
    rw [run_append]
    have hinit := invInit_spec Ab Nr w p σ
      (by unfold Out; unfold invOutOff invLoopOff at hA'; omega)
      (by unfold Out; unfold invOutOff invLoopOff at hN'; omega)
      hAN (fun i a1 a2 => hz i a1 (by unfold gcdSize invOutOff invLoopOff; omega))
    generalize hσ1 : run (invInitG Ab Nr w p) σ = σ1 at hinit
    have hNr1 : val σ1 Nr (w + 1) = N :=
      val_congr (fun i a1 a2 => hinit.1 i (by unfold invOutOff invLoopOff at hN'; omega))
    have hloop := euLoop_spec Nr w p (invSteps w) (p + invLoopOff w) σ1
      (by unfold Out invLoopOff invStateSize; omega)
      (by unfold Out; unfold invOutOff at hN'; omega)
      (fun i a1 a2 => by
        rw [hinit.1 i (by unfold invLoopOff at a1; omega)]
        exact hz i (by omega) (by unfold gcdSize invOutOff; omega))
      (by rw [hNr1]; exact hNw)
      (by rw [hinit.2]; exact hNw)
      (by rw [hinit.2]; exact Nat.le_trans (Nat.le_of_lt ha) hNw)
      (by rw [hinit.2, hNr1]; show 0 < N; omega)
      (by rw [hinit.2, hNr1]; show 1 < N; omega)
    have hst : stOf (run (euLoopG Nr w p (invSteps w) (p + invLoopOff w)) σ1)
        (gcdRes w p) w = euIter N (invSteps w) (euStart N a) := by
      unfold gcdRes
      rw [hloop.2, hNr1, hinit.2]
    have hr0 : val (run (euLoopG Nr w p (invSteps w) (p + invLoopOff w)) σ1) (gcdRes w p) (w + 1) =
        (euIter N (invSteps w) (euStart N a)).r0 := congrArg ES.r0 hst
    rw [hr0]
    exact eu_gcd N a w hNw ha
  have hv := gcdFwdG_valid Ab Nr w p hA hN hAN
  have hr := gcdRes_loc w p
  have hcopy_disj : gcdRes w p + (w + 1) ≤ Tb ∨ Tb + (w + 1) ≤ gcdRes w p := by
    unfold gcdSize at hr; omega
  have hben := bennett (P := fun i => (p ≤ i ∧ i < p + gcdSize w) ∨
      (Ab ≤ i ∧ i < Ab + (w + 1)) ∨ (Nr ≤ i ∧ i < Nr + (w + 1)))
    (Q := fun i => Tb ≤ i ∧ i < Tb + (w + 1))
    (gcdFwdG_touch Ab Nr w p) hv (copyG_writes (gcdRes w p) Tb (w + 1))
    (fun i hp hq => by
      unfold gcdSize at hp
      rcases hp with h | h | h <;> omega)
    σ
  unfold gcdCleanG
  funext i
  by_cases hi : Tb ≤ i ∧ i < Tb + (w + 1)
  · have hnotP : ¬ ((p ≤ i ∧ i < p + gcdSize w) ∨
        (Ab ≤ i ∧ i < Ab + (w + 1)) ∨ (Nr ≤ i ∧ i < Nr + (w + 1))) := by
      unfold gcdSize; omega
    rw [hben.2 i hnotP, copyG_spec (gcdRes w p) Tb (w + 1) hcopy_disj]
    simp [hi]
    have hTσ : run (gcdFwdG Ab Nr w p) σ i = σ i :=
      run_frame (gcdFwdG_writes Ab Nr w p) σ (by unfold gcdSize; omega)
    have hbit := natBit_val_eq (run (gcdFwdG Ab Nr w p) σ) (gcdRes w p) (w + 1) (i - Tb) (by omega)
    rw [hTσ, ← hbit, hfwd_val]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
    by_cases hP : (p ≤ i ∧ i < p + gcdSize w) ∨
        (Ab ≤ i ∧ i < Ab + (w + 1)) ∨ (Nr ≤ i ∧ i < Nr + (w + 1))
    · exact hben.1 i hP
    · rw [hben.2 i hP, copyG_spec (gcdRes w p) Tb (w + 1) hcopy_disj,
        ite_eq_right_iff.mpr (fun h => absurd h hi)]
      exact run_frame (gcdFwdG_writes Ab Nr w p) σ (fun h => hP (Or.inl h))

/-! ### Part 3: Clean-Ancilla Even-Factor Check (`evenFactorCheckG`) -/

def ecOff4 (_w : Nat) : Nat := 0
def ecOff2 (w : Nat) : Nat := w + 1
def ecOffG1 (w : Nat) : Nat := 2 * (w + 1)
def ecOffG2 (w : Nat) : Nat := ecOffG1 w + geqSize (w + 1)
def ecOffFl (w : Nat) : Nat := ecOffG2 w + geqSize (w + 1)
def ecOffAnd (w : Nat) : Nat := ecOffFl w + 3
def evenCheckSize (w : Nat) : Nat := ecOffAnd w + 3

def evenCheckFwd (Nb Kb w p : Nat) : List AG :=
  [AG.x (p + ecOff4 w + 2), AG.x (p + ecOff2 w + 1)] ++
  geqG Nb (p + ecOff4 w) (w + 1) (p + ecOffG1 w) ++
  geqG Kb (p + ecOff2 w) (w + 1) (p + ecOffG2 w) ++
  [AG.cx (p + ecOffG1 w + 2 * (w + 1)) (p + ecOffFl w),
   AG.cx Nb (p + ecOffFl w + 1),
   AG.x (p + ecOffFl w + 1),
   AG.cx (p + ecOffG2 w + 2 * (w + 1)) (p + ecOffFl w + 2)] ++
  andChainAux (p + ecOffFl w) (p + ecOffAnd w) 3

/-- Clean-ancilla Bennett even-factor check: flips `out` iff `4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k`. -/
def evenFactorCheckG (Nb Kb out w p : Nat) : List AG :=
  evenCheckFwd Nb Kb w p ++
  [AG.cx (p + ecOffAnd w + 2) out] ++
  (evenCheckFwd Nb Kb w p).reverse

theorem evenCheckSize_le (w : Nat) : evenCheckSize w ≤ 10 * (w + 1) + 10 := by
  unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize; omega

theorem length_evenFactorCheckG_poly (Nb Kb out w p : Nat) :
    (evenFactorCheckG Nb Kb out w p).length ≤ 36 * (w + 1) + 25 := by
  unfold evenFactorCheckG evenCheckFwd
  simp only [List.length_append, List.length_reverse, length_geqG, length_andChainAux,
    List.length_cons, List.length_nil]
  omega

theorem evenCheckFwd_writes (Nb Kb w p : Nat) (hw : 2 ≤ w) :
    WritesIn (fun i => p ≤ i ∧ i < p + evenCheckSize w) (evenCheckFwd Nb Kb w p) := by
  unfold evenCheckFwd evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 ecOff2 ecOff4 geqSize
  refine writes_append (writes_append (writes_append (writes_append ?_ ?_) ?_) ?_) ?_
  · intro g hg; simp at hg; rcases hg with rfl | rfl <;> simp [AG.tgt] <;> omega
  · exact writes_mono (fun i h => by unfold geqSize at h; omega) (geqG_writes _ _ _ _)
  · exact writes_mono (fun i h => by unfold geqSize at h; omega) (geqG_writes _ _ _ _)
  · intro g hg; simp at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [AG.tgt] <;> omega
  · exact writes_mono (fun i h => by omega) (andChainAux_writes _ _ _)

theorem evenCheckFwd_touch (Nb Kb w p : Nat) (hw : 2 ≤ w) :
    Touch (fun i => (p ≤ i ∧ i < p + evenCheckSize w) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Kb ≤ i ∧ i < Kb + (w + 1))) (evenCheckFwd Nb Kb w p) := by
  unfold evenCheckFwd evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 ecOff2 ecOff4 geqSize
  refine touch_append (touch_append (touch_append (touch_append ?_ ?_) ?_) ?_) ?_
  · intro g hg; simp at hg; rcases hg with rfl | rfl <;> simp [AG.all] <;> omega
  · exact touch_mono (fun i h => by
      unfold geqSize at h
      rcases h with h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl ⟨by omega, by omega⟩) (geqG_touch _ _ _ _)
  · exact touch_mono (fun i h => by
      unfold geqSize at h
      rcases h with h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inl ⟨by omega, by omega⟩) (geqG_touch _ _ _ _)
  · intro g hg; simp at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [AG.all] <;> omega
  · exact touch_mono (fun i h => by rcases h with h | h <;> exact Or.inl ⟨by omega, by omega⟩)
      (andChainAux_touch _ _ _)

theorem evenCheckFwd_valid (Nb Kb w p : Nat) (hw : 2 ≤ w)
    (hN : Out Nb (w + 1) p (evenCheckSize w)) (hK : Out Kb (w + 1) p (evenCheckSize w)) :
    Valid (evenCheckFwd Nb Kb w p) := by
  unfold evenCheckFwd evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 ecOff2 ecOff4 geqSize Out at *
  refine valid_append (valid_append (valid_append (valid_append ?_ ?_) ?_) ?_) ?_
  · intro g hg; simp at hg; rcases hg with rfl | rfl <;> trivial
  · exact geqG_valid _ _ _ _ (by unfold Out geqSize; omega) (by unfold Out geqSize; omega)
  · exact geqG_valid _ _ _ _ (by unfold Out geqSize; omega) (by unfold Out geqSize; omega)
  · intro g hg; simp at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [AG.ok] <;> omega
  · exact andChainAux_valid _ _ _ (by unfold Out; omega)

theorem evenFactorCheckG_writes (Nb Kb out w p : Nat) (hw : 2 ≤ w) :
    WritesIn (fun i => (p ≤ i ∧ i < p + evenCheckSize w) ∨ i = out)
      (evenFactorCheckG Nb Kb out w p) := by
  unfold evenFactorCheckG
  refine writes_append (writes_append
    (writes_mono (fun i h => Or.inl h) (evenCheckFwd_writes Nb Kb w p hw))
    (fun g hg => by simp at hg; subst hg; exact Or.inr rfl))
    (writes_mono (fun i h => Or.inl h)
      (fun g hg => evenCheckFwd_writes Nb Kb w p hw g (List.mem_reverse.mp hg)))

theorem evenFactorCheckG_touch (Nb Kb out w p : Nat) (hw : 2 ≤ w) :
    Touch (fun i => (p ≤ i ∧ i < p + evenCheckSize w) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Kb ≤ i ∧ i < Kb + (w + 1)) ∨ i = out)
      (evenFactorCheckG Nb Kb out w p) := by
  unfold evenFactorCheckG
  refine touch_append (touch_append
    (touch_mono (fun i h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
      (evenCheckFwd_touch Nb Kb w p hw))
    (fun g hg => by
      simp at hg; subst hg; simp only [AG.all]
      exact ⟨Or.inl ⟨by unfold ecOffAnd; omega, by unfold evenCheckSize; omega⟩,
        Or.inr (Or.inr (Or.inr trivial))⟩))
    (touch_reverse (touch_mono (fun i h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
      (evenCheckFwd_touch Nb Kb w p hw)))

theorem evenFactorCheckG_valid (Nb Kb out w p : Nat) (hw : 2 ≤ w)
    (hN : Out Nb (w + 1) p (evenCheckSize w)) (hK : Out Kb (w + 1) p (evenCheckSize w))
    (houtP : out < p ∨ p + evenCheckSize w ≤ out) :
    Valid (evenFactorCheckG Nb Kb out w p) := by
  unfold evenFactorCheckG
  have hv := evenCheckFwd_valid Nb Kb w p hw hN hK
  refine valid_append (valid_append hv ?_) (valid_reverse hv)
  intro g hg; simp at hg; subst hg; simp only [AG.ok]
  unfold evenCheckSize at houtP; omega

private theorem val_four_at (σ : Asg) (b w : Nat) (hw : 2 ≤ w)
    (h0 : σ b = false) (h1 : σ (b + 1) = false) (h2 : σ (b + 2) = true)
    (hr : ∀ i, b + 3 ≤ i → i < b + (w + 1) → σ i = false) :
    val σ b (w + 1) = 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 2 := ⟨w - 2, by omega⟩
  have hval : val σ b (m + 3) =
      (σ b).toNat + 2 * ((σ (b + 1)).toNat + 2 * ((σ (b + 2)).toNat + 2 * val σ (b + 3) m)) := rfl
  rw [hval, h0, h1, h2, val_zero (fun i a c => hr i a (by omega))]
  rfl

private theorem val_two_at' (σ : Asg) (b w : Nat) (hw : 2 ≤ w)
    (h0 : σ b = false) (h1 : σ (b + 1) = true)
    (hr : ∀ i, b + 2 ≤ i → i < b + (w + 1) → σ i = false) :
    val σ b (w + 1) = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
  have hval : val σ b (m + 2) =
      (σ b).toNat + 2 * ((σ (b + 1)).toNat + 2 * val σ (b + 2) m) := rfl
  rw [hval, h0, h1, val_zero (fun i a c => hr i a (by omega))]
  rfl

private theorem lsb_eq_mod2 (σ : Asg) (b w : Nat) :
    (!σ b) = decide (val σ b (w + 1) % 2 = 0) := by
  have hv : val σ b (w + 1) = (σ b).toNat + 2 * val σ (b + 1) w := rfl
  rw [hv]
  cases σ b <;> simp

set_option maxHeartbeats 2000000 in
/-- **PROVED.** `evenFactorCheckG` flips `out` iff `4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k`, cleanly
    restoring all scratch wires to `false`. -/
theorem evenFactorCheckG_spec (Nb Kb out w p : Nat) (hw : 2 ≤ w)
    (hN : Out Nb (w + 1) p (evenCheckSize w)) (hK : Out Kb (w + 1) p (evenCheckSize w))
    (houtP : out < p ∨ p + evenCheckSize w ≤ out)
    (houtN : out < Nb ∨ Nb + (w + 1) ≤ out) (houtK : out < Kb ∨ Kb + (w + 1) ≤ out)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + evenCheckSize w → σ i = false) :
    run (evenFactorCheckG Nb Kb out w p) σ = fun i =>
      if i = out then
        σ out ^^ decide (4 ≤ val σ Nb (w + 1) ∧ val σ Nb (w + 1) % 2 = 0 ∧
          2 ≤ val σ Kb (w + 1))
      else σ i := by
  have hN' : Nb + (w + 1) ≤ p ∨ p + evenCheckSize w ≤ Nb := hN
  have hK' : Kb + (w + 1) ≤ p ∨ p + evenCheckSize w ≤ Kb := hK
  have hN_sz : Nb + (w + 1) ≤ p ∨ p + (2 * (w + 1) + (3 * (w + 1) + 1) + (3 * (w + 1) + 1) + 3 + 3) ≤ Nb := by
    unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize at hN'; exact hN'
  have hK_sz : Kb + (w + 1) ≤ p ∨ p + (2 * (w + 1) + (3 * (w + 1) + 1) + (3 * (w + 1) + 1) + 3 + 3) ≤ Kb := by
    unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize at hK'; exact hK'
  have hfwd : run (evenCheckFwd Nb Kb w p) σ (p + ecOffAnd w + 2) =
      decide (4 ≤ val σ Nb (w + 1) ∧ val σ Nb (w + 1) % 2 = 0 ∧ 2 ≤ val σ Kb (w + 1)) := by
    unfold evenCheckFwd
    simp only [run_append]
    generalize hσ0 : run [AG.x (p + ecOff4 w + 2), AG.x (p + ecOff2 w + 1)] σ = σ0
    have hσ0_at : ∀ i, σ0 i =
        if i = p + ecOff2 w + 1 then !(if i = p + ecOff4 w + 2 then !σ i else σ i)
        else if i = p + ecOff4 w + 2 then !σ i else σ i := by
      intro i; rw [← hσ0]; rfl
    have hσ0_out : ∀ i, i ≠ p + ecOff4 w + 2 → i ≠ p + ecOff2 w + 1 → σ0 i = σ i := by
      intro i h1 h2; rw [hσ0_at]; simp [h1, h2]
    have hval4 : val σ0 (p + ecOff4 w) (w + 1) = 4 := by
      apply val_four_at σ0 (p + ecOff4 w) w hw
      · rw [hσ0_out _ (by unfold ecOff4; omega) (by unfold ecOff4 ecOff2; omega)]
        exact hz _ (by unfold ecOff4; omega) (by unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize ecOff4; omega)
      · rw [hσ0_out _ (by unfold ecOff4; omega) (by unfold ecOff4 ecOff2; omega)]
        exact hz _ (by unfold ecOff4; omega) (by unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize ecOff4; omega)
      · rw [hσ0_at]
        have hne : p + ecOff4 w + 2 ≠ p + ecOff2 w + 1 := by unfold ecOff4 ecOff2; omega
        have hz4 := hz (p + ecOff4 w + 2) (by unfold ecOff4; omega)
          (by unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize ecOff4; omega)
        simp only [hne, ↓reduceIte, hz4]
        rfl
      · intro i a b
        rw [hσ0_out _ (by unfold ecOff4 at *; omega) (by unfold ecOff4 ecOff2 at *; omega)]
        exact hz i (by unfold ecOff4 at *; omega) (by unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize ecOff4 at *; omega)
    have hval2 : val σ0 (p + ecOff2 w) (w + 1) = 2 := by
      apply val_two_at' σ0 (p + ecOff2 w) w hw
      · rw [hσ0_out _ (by unfold ecOff4 ecOff2; omega) (by unfold ecOff2; omega)]
        exact hz _ (by unfold ecOff2; omega) (by unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize ecOff2; omega)
      · rw [hσ0_at]
        have hne : p + ecOff2 w + 1 ≠ p + ecOff4 w + 2 := by unfold ecOff4 ecOff2; omega
        have hz2 := hz (p + ecOff2 w + 1) (by unfold ecOff2; omega)
          (by unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize ecOff2; omega)
        simp only [hne, ↓reduceIte, hz2]
        rfl
      · intro i a b
        rw [hσ0_out _ (by unfold ecOff4 ecOff2 at *; omega) (by unfold ecOff2 at *; omega)]
        exact hz i (by unfold ecOff2 at *; omega) (by unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize ecOff2 at *; omega)
    have hN0 : val σ0 Nb (w + 1) = val σ Nb (w + 1) :=
      val_congr (fun i a b => hσ0_out i
        (by unfold ecOff4; omega) (by unfold ecOff2; omega))
    have hK0 : val σ0 Kb (w + 1) = val σ Kb (w + 1) :=
      val_congr (fun i a b => hσ0_out i
        (by unfold ecOff4; omega) (by unfold ecOff2; omega))
    have hg1 := geq_spec Nb (p + ecOff4 w) (w + 1) (p + ecOffG1 w) σ0
      (by unfold Out ecOffG1 geqSize; omega)
      (by unfold Out ecOff4 ecOffG1 geqSize; omega)
      (fun i a b => by
        rw [hσ0_out i (by unfold ecOff4 ecOffG1 at *; omega) (by unfold ecOff2 ecOffG1 at *; omega)]
        exact hz i (by unfold ecOffG1 at *; omega)
          (by unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize at *; omega))
    generalize hσ1 : run (geqG Nb (p + ecOff4 w) (w + 1) (p + ecOffG1 w)) σ0 = σ1 at hg1
    have hg2 := geq_spec Kb (p + ecOff2 w) (w + 1) (p + ecOffG2 w) σ1
      (by unfold Out ecOffG2 ecOffG1 geqSize; omega)
      (by unfold Out ecOff2 ecOffG2 ecOffG1 geqSize; omega)
      (fun i a b => by
        rw [hg1.1 i (by unfold ecOffG2 ecOffG1 geqSize at *; omega),
          hσ0_out i (by unfold ecOff4 ecOffG2 ecOffG1 geqSize at *; omega)
            (by unfold ecOff2 ecOffG2 ecOffG1 geqSize at *; omega)]
        exact hz i (by unfold ecOffG2 ecOffG1 geqSize at *; omega)
          (by unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize at *; omega))
    generalize hσ2 : run (geqG Kb (p + ecOff2 w) (w + 1) (p + ecOffG2 w)) σ1 = σ2 at hg2
    have hK1 : val σ1 Kb (w + 1) = val σ Kb (w + 1) := by
      rw [← hK0]; exact val_congr (fun i a b => hg1.1 i
        (by unfold ecOffG1 geqSize; omega))
    have h2_1 : val σ1 (p + ecOff2 w) (w + 1) = 2 := by
      rw [← hval2]; exact val_congr (fun i a b => hg1.1 i
        (by unfold ecOff2 ecOffG1 geqSize at *; omega))
    have hf1_val : σ2 (p + ecOffG1 w + 2 * (w + 1)) = decide (4 ≤ val σ Nb (w + 1)) := by
      rw [hg2.1 _ (by unfold ecOffG2 ecOffG1 geqSize; omega), hg1.2.1, hN0, hval4]
    have hf2_val : σ2 (p + ecOffG2 w + 2 * (w + 1)) = decide (2 ≤ val σ Kb (w + 1)) := by
      rw [hg2.2.1, hK1, h2_1]
    have hNb2 : σ2 Nb = σ Nb := by
      rw [hg2.1 Nb (by unfold ecOffG2 ecOffG1 geqSize; omega),
        hg1.1 Nb (by unfold ecOffG1 geqSize; omega),
        hσ0_out Nb (by unfold ecOff4; omega) (by unfold ecOff2; omega)]
    have hfl_zero : ∀ i, p + ecOffFl w ≤ i → i < p + evenCheckSize w → σ2 i = false := by
      intro i a b
      rw [hg2.1 i (by unfold ecOffFl ecOffG2 geqSize at *; omega),
        hg1.1 i (by unfold ecOffFl ecOffG2 ecOffG1 geqSize at *; omega),
        hσ0_out i (by unfold ecOffFl ecOffG2 ecOffG1 geqSize ecOff4 at *; omega)
          (by unfold ecOffFl ecOffG2 ecOffG1 geqSize ecOff2 at *; omega)]
      exact hz i (by unfold ecOffFl ecOffG2 ecOffG1 geqSize at *; omega) b
    generalize hσ3 : run [AG.cx (p + ecOffG1 w + 2 * (w + 1)) (p + ecOffFl w),
      AG.cx Nb (p + ecOffFl w + 1), AG.x (p + ecOffFl w + 1),
      AG.cx (p + ecOffG2 w + 2 * (w + 1)) (p + ecOffFl w + 2)] σ2 = σ3
    have hfl0 : σ3 (p + ecOffFl w) = decide (4 ≤ val σ Nb (w + 1)) := by
      rw [← hσ3]
      simp only [run_cons, run_nil, AG.step]
      have h1 : p + ecOffFl w ≠ p + ecOffFl w + 2 := by omega
      have h2 : p + ecOffFl w ≠ p + ecOffFl w + 1 := by omega
      have hz0 := hfl_zero (p + ecOffFl w) (by omega) (by unfold evenCheckSize ecOffAnd; omega)
      simp only [h1, h2, ↓reduceIte, hz0, Bool.false_xor, hf1_val]
    have hfl1 : σ3 (p + ecOffFl w + 1) = decide (val σ Nb (w + 1) % 2 = 0) := by
      rw [← hσ3]
      simp only [run_cons, run_nil, AG.step]
      have h1 : p + ecOffFl w + 1 ≠ p + ecOffFl w + 2 := by omega
      have h2 : p + ecOffFl w + 1 ≠ p + ecOffFl w := by omega
      have h3 : Nb ≠ p + ecOffFl w := by unfold ecOffFl ecOffG2 ecOffG1 geqSize; omega
      have hz1 := hfl_zero (p + ecOffFl w + 1) (by omega) (by unfold evenCheckSize ecOffAnd; omega)
      simp only [h1, h2, h3, ↓reduceIte, hz1, Bool.false_xor, hNb2]
      exact lsb_eq_mod2 σ Nb w
    have hfl2 : σ3 (p + ecOffFl w + 2) = decide (2 ≤ val σ Kb (w + 1)) := by
      rw [← hσ3]
      simp only [run_cons, run_nil, AG.step]
      have h1 : p + ecOffFl w + 2 ≠ p + ecOffFl w + 1 := by omega
      have h2 : p + ecOffFl w + 2 ≠ p + ecOffFl w := by omega
      have h3 : p + ecOffG2 w + 2 * (w + 1) ≠ p + ecOffFl w + 1 := by unfold ecOffFl geqSize; omega
      have h4 : p + ecOffG2 w + 2 * (w + 1) ≠ p + ecOffFl w := by unfold ecOffFl geqSize; omega
      have hz2 := hfl_zero (p + ecOffFl w + 2) (by omega) (by unfold evenCheckSize ecOffAnd; omega)
      simp only [h1, h2, h3, h4, ↓reduceIte, hz2, Bool.false_xor, hf2_val]
    have hand_zero : ∀ i, p + ecOffAnd w ≤ i → i < p + ecOffAnd w + 3 → σ3 i = false := by
      intro i a b
      rw [← hσ3]
      simp only [run_cons, run_nil, AG.step]
      have h1 : i ≠ p + ecOffFl w + 2 := by unfold ecOffAnd at a; omega
      have h2 : i ≠ p + ecOffFl w + 1 := by unfold ecOffAnd at a; omega
      have h3 : i ≠ p + ecOffFl w := by unfold ecOffAnd at a; omega
      simp only [h1, h2, h3, ↓reduceIte]
      exact hfl_zero i (by unfold ecOffAnd at *; omega) (by unfold evenCheckSize at *; omega)
    have hand := andChainAux_eq_decide (p + ecOffFl w) (p + ecOffAnd w) 3 (by omega)
      (by unfold Out ecOffAnd; omega) σ3 hand_zero
    rw [hand]
    have h3 : (∀ j < 3, σ3 (p + ecOffFl w + j) = true) ↔
        (4 ≤ val σ Nb (w + 1) ∧ val σ Nb (w + 1) % 2 = 0 ∧ 2 ≤ val σ Kb (w + 1)) := by
      constructor
      · intro h
        have c0 := h 0 (by omega); simp only [Nat.add_zero, hfl0, decide_eq_true_eq] at c0
        have c1 := h 1 (by omega); simp only [hfl1, decide_eq_true_eq] at c1
        have c2 := h 2 (by omega); simp only [hfl2, decide_eq_true_eq] at c2
        exact ⟨c0, c1, c2⟩
      · rintro ⟨c0, c1, c2⟩ j hj
        have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl | rfl
        · simp only [Nat.add_zero, hfl0, decide_eq_true_eq]; exact c0
        · simp only [hfl1, decide_eq_true_eq]; exact c1
        · simp only [hfl2, decide_eq_true_eq]; exact c2
    by_cases hp : 4 ≤ val σ Nb (w + 1) ∧ val σ Nb (w + 1) % 2 = 0 ∧ 2 ≤ val σ Kb (w + 1)
    · rw [decide_eq_true hp]; exact decide_eq_true (h3.mpr hp)
    · rw [decide_eq_false hp]; exact decide_eq_false (fun h => hp (h3.mp h))
  have hv := evenCheckFwd_valid Nb Kb w p hw hN hK
  have hben := bennett (P := fun i => (p ≤ i ∧ i < p + evenCheckSize w) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Kb ≤ i ∧ i < Kb + (w + 1)))
    (Q := fun i => i = out)
    (Cp := [AG.cx (p + ecOffAnd w + 2) out])
    (evenCheckFwd_touch Nb Kb w p hw) hv
    (fun g hg => by rcases List.mem_singleton.mp hg with rfl; rfl)
    (fun i hp hq => by
      subst hq; rcases hp with h | h | h <;> omega)
    σ
  unfold evenFactorCheckG
  funext i
  by_cases hi : i = out
  · subst hi
    have hnotP : ¬ ((p ≤ i ∧ i < p + evenCheckSize w) ∨
        (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Kb ≤ i ∧ i < Kb + (w + 1))) := by omega
    rw [hben.2 i hnotP]
    simp only [↓reduceIte, run_cons, run_nil, AG.step]
    have houtσ : run (evenCheckFwd Nb Kb w p) σ i = σ i :=
      run_frame (evenCheckFwd_writes Nb Kb w p hw) σ (by omega)
    rw [houtσ, hfwd]
  · simp only [hi]
    by_cases hP : (p ≤ i ∧ i < p + evenCheckSize w) ∨
        (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Kb ≤ i ∧ i < Kb + (w + 1))
    · exact hben.1 i hP
    · rw [hben.2 i hP]
      simp only [run_cons, run_nil, AG.step, hi, ↓reduceIte]
      exact run_frame (evenCheckFwd_writes Nb Kb w p hw) σ (fun h => hP (Or.inl h))

/-- Soundness of `evenFactorCheckG`: if the clean check outputs `true`, then
    `FactoringLang (pairBits N k)`. -/
theorem evenFactorCheckG_sound (N k : Nat)
    (h : decide (4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k) = true) :
    FactoringLang (pairBits N k) := by
  simp only [decide_eq_true_eq] at h
  exact (factoringLang_even_iff N k h.1 h.2.1).mpr h.2.2

/-! ### Part 4: Clean-Ancilla GCD Divisor-Witness Check (`gcdWitnessCheckG`) -/

def gwOffGcd (w : Nat) : Nat := w + 1
def gwOffDiv (w : Nat) : Nat := w + 1 + gcdSize w
def gcdWitnessSize (w : Nat) : Nat := gwOffDiv w + divCheckSize w

/-- Clean-ancilla Bennett GCD divisor-witness circuit:
    computes `g = Nat.gcd N a` into `p`, checks `2 ≤ g ≤ k ∧ g < N ∧ N % g = 0` into `out`
    via `divCheckG`, and uncomputes `g` back to `0`. -/
def gcdWitnessCheckG (Nb Kb Ab out w p : Nat) : List AG :=
  gcdCleanG Ab Nb p w (p + gwOffGcd w) ++
  divCheckG Nb Kb p out w (p + gwOffDiv w) ++
  (gcdCleanG Ab Nb p w (p + gwOffGcd w)).reverse

theorem gcdWitnessSize_le (w : Nat) : gcdWitnessSize w ≤ 115 * (w + 1) ^ 3 := by
  unfold gcdWitnessSize gwOffDiv
  have hg := gcdSize_le w
  have hd := divCheckSize_le w
  have hlin : w + 1 ≤ (w + 1) ^ 3 := by
    have h1 : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
    calc w + 1 = (w + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (w + 1) * (w + 1) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = (w + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
  have hsq : (w + 1) ^ 2 ≤ (w + 1) ^ 3 := by
    rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have hd3 : divCheckSize w ≤ 32 * (w + 1) ^ 3 :=
    Nat.le_trans hd (Nat.mul_le_mul_left 32 hsq)
  omega

theorem length_gcdWitnessCheckG_poly (Nb Kb Ab out w p : Nat) :
    (gcdWitnessCheckG Nb Kb Ab out w p).length ≤ 14000 * (w + 1) ^ 3 := by
  unfold gcdWitnessCheckG
  simp only [List.length_append, List.length_reverse]
  have hg := length_gcdCleanG_poly Ab Nb p w (p + gwOffGcd w)
  have hd := length_divCheckG_poly Nb Kb p out w (p + gwOffDiv w)
  have hsq : (w + 1) ^ 2 ≤ (w + 1) ^ 3 := by
    rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have hlin : w + 1 ≤ (w + 1) ^ 3 := by
    have h1 : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
    calc w + 1 = (w + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (w + 1) * (w + 1) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = (w + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
  have h1 : 1 ≤ (w + 1) ^ 3 := Nat.le_trans (Nat.succ_pos w) hlin
  have hd3 : (divCheckG Nb Kb p out w (p + gwOffDiv w)).length ≤ 1000 * (w + 1) ^ 3 := by
    have hmul : 1000 * (w + 1) ^ 2 ≤ 1000 * (w + 1) ^ 3 := Nat.mul_le_mul_left 1000 hsq
    omega
  omega

theorem gcdWitnessCheckG_writes (Nb Kb Ab out w p : Nat) :
    WritesIn (fun i => (p ≤ i ∧ i < p + gcdWitnessSize w) ∨ i = out)
      (gcdWitnessCheckG Nb Kb Ab out w p) := by
  unfold gcdWitnessCheckG gcdWitnessSize gwOffDiv gwOffGcd
  refine writes_append (writes_append ?_ ?_) ?_
  · exact writes_mono (fun i h => by rcases h with h | h <;> exact Or.inl ⟨by omega, by omega⟩)
      (gcdCleanG_writes Ab Nb p w (p + (w + 1)))
  · unfold divCheckG
    refine writes_append (writes_append
      (writes_mono (fun i h => Or.inl ⟨by omega, by omega⟩)
        (divCheckFwd_writes Nb Kb p w (p + (w + 1 + gcdSize w))))
      (fun g hg => by simp at hg; subst hg; exact Or.inr rfl))
      (fun g hg => by
        have h := divCheckFwd_writes Nb Kb p w (p + (w + 1 + gcdSize w)) g (List.mem_reverse.mp hg)
        exact Or.inl ⟨by omega, by omega⟩)
  · intro g hg
    have h := gcdCleanG_writes Ab Nb p w (p + (w + 1)) g (List.mem_reverse.mp hg)
    rcases h with h | h <;> exact Or.inl ⟨by omega, by omega⟩

theorem gcdWitnessCheckG_valid (Nb Kb Ab out w p : Nat)
    (hN : Out Nb (w + 1) p (gcdWitnessSize w))
    (hK : Out Kb (w + 1) p (gcdWitnessSize w))
    (hA : Out Ab (w + 1) p (gcdWitnessSize w))
    (hAN : Ab + (w + 1) ≤ Nb ∨ Nb + (w + 1) ≤ Ab)
    (houtP : out < p ∨ p + gcdWitnessSize w ≤ out) :
    Valid (gcdWitnessCheckG Nb Kb Ab out w p) := by
  unfold gcdWitnessCheckG gcdWitnessSize gwOffDiv gwOffGcd Out at *
  have hv1 := gcdCleanG_valid Ab Nb p w (p + (w + 1))
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) hAN
  have hv2 := divCheckG_valid Nb Kb p out w (p + (w + 1 + gcdSize w))
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by omega)
  exact valid_append (valid_append hv1 hv2) (valid_reverse hv1)

private theorem val_eq_of_natBits (σ : Asg) (b : Nat) :
    ∀ (n v : Nat), v < 2 ^ n →
    (∀ j, j < n → σ (b + j) = natBit v j) →
    val σ b n = v
  | 0, v, hv, _ => by simp at hv; simp [val]; omega
  | n + 1, v, hv, hbits => by
    simp only [val]
    have h0 : σ b = natBit v 0 := by simpa using hbits 0 (Nat.succ_pos n)
    have hrec : val σ (b + 1) n = v / 2 := by
      apply val_eq_of_natBits σ (b + 1) n (v / 2)
      · rw [Nat.pow_succ, Nat.mul_comm] at hv; omega
      · intro j hj
        have hb := hbits (j + 1) (by omega)
        rw [show b + (j + 1) = b + 1 + j by omega] at hb
        rw [hb]
        simp only [natBit, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
    rw [h0, hrec]
    simp only [natBit, Nat.pow_zero, Nat.div_one]
    have hmod : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases hmod with hm | hm <;> simp [hm] <;> omega

/-- **PROVED.** `gcdWitnessCheckG` flips `out` iff `g = Nat.gcd N a` is a valid
    `FactoringLang` divisor witness (`2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0`), cleanly
    restoring all scratch wires to `false`. -/
theorem gcdWitnessCheckG_spec (Nb Kb Ab out w p : Nat) (hw : 1 ≤ w)
    (hN : Out Nb (w + 1) p (gcdWitnessSize w))
    (hK : Out Kb (w + 1) p (gcdWitnessSize w))
    (hA : Out Ab (w + 1) p (gcdWitnessSize w))
    (hAN : Ab + (w + 1) ≤ Nb ∨ Nb + (w + 1) ≤ Ab)
    (houtP : out < p ∨ p + gcdWitnessSize w ≤ out)
    (houtN : out < Nb ∨ Nb + (w + 1) ≤ out)
    (houtK : out < Kb ∨ Kb + (w + 1) ≤ out)
    (houtA : out < Ab ∨ Ab + (w + 1) ≤ out)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + gcdWitnessSize w → σ i = false)
    (hN2 : 2 ≤ val σ Nb (w + 1)) (hNw : val σ Nb (w + 1) ≤ 2 ^ w)
    (ha : val σ Ab (w + 1) < val σ Nb (w + 1)) :
    let N := val σ Nb (w + 1)
    let k := val σ Kb (w + 1)
    let g := Nat.gcd N (val σ Ab (w + 1))
    run (gcdWitnessCheckG Nb Kb Ab out w p) σ = fun i =>
      if i = out then
        σ out ^^ decide (2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0)
      else σ i := by
  intro N k g
  have hN' : Nb + (w + 1) ≤ p ∨ p + (w + 1 + gcdSize w + divCheckSize w) ≤ Nb := hN
  have hK' : Kb + (w + 1) ≤ p ∨ p + (w + 1 + gcdSize w + divCheckSize w) ≤ Kb := hK
  have hA' : Ab + (w + 1) ≤ p ∨ p + (w + 1 + gcdSize w + divCheckSize w) ≤ Ab := hA
  have houtP' : out < p ∨ p + (w + 1 + gcdSize w + divCheckSize w) ≤ out := houtP
  unfold gcdWitnessCheckG
  rw [run_append, run_append]
  have h1 := gcdCleanG_spec Ab Nb p w (p + gwOffGcd w) σ
    (by unfold Out gwOffGcd; omega)
    (by unfold Out gwOffGcd; omega)
    (by unfold Out gwOffGcd; omega)
    hAN (by omega) (by omega)
    (fun i a b => hz i (by unfold gwOffGcd at a; omega)
      (by unfold gcdWitnessSize gwOffDiv gwOffGcd at *; omega))
    hN2 hNw ha
  generalize hσ1 : run (gcdCleanG Ab Nb p w (p + gwOffGcd w)) σ = σ1 at h1
  have h1_at : ∀ i, σ1 i = if p ≤ i ∧ i < p + (w + 1) then σ i ^^ natBit g (i - p) else σ i :=
    fun i => congrFun h1 i
  have hN1 : val σ1 Nb (w + 1) = N :=
    val_congr (fun i a b => by rw [h1_at i]; simp [show ¬(p ≤ i ∧ i < p + (w + 1)) by omega])
  have hK1 : val σ1 Kb (w + 1) = k :=
    val_congr (fun i a b => by rw [h1_at i]; simp [show ¬(p ≤ i ∧ i < p + (w + 1)) by omega])
  have hG1 : val σ1 p (w + 1) = g := by
    have hg_le : g ≤ N := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left N _)
    have hg_lt : g < 2 ^ (w + 1) := by rw [Nat.pow_succ]; omega
    exact val_eq_of_natBits σ1 p (w + 1) g hg_lt (fun j hj => by
      rw [h1_at (p + j)]
      have hzj := hz (p + j) (by omega) (by unfold gcdWitnessSize gwOffDiv; omega)
      have hcond : p ≤ p + j ∧ p + j < p + (w + 1) := by omega
      simp [hcond, hzj])
  have hgw : val σ1 p (w + 1) ≤ 2 ^ w := by
    rw [hG1]
    exact Nat.le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left N _)) hNw
  have h2 := divCheckG_spec Nb Kb p out w (p + gwOffDiv w) hw
    (by unfold Out gwOffDiv; omega)
    (by unfold Out gwOffDiv; omega)
    (by unfold Out gwOffDiv; omega)
    (by unfold gwOffDiv; omega)
    houtN houtK (by omega)
    σ1
    (fun i a b => by
      rw [h1_at i]
      simp only [show ¬(p ≤ i ∧ i < p + (w + 1)) by unfold gwOffDiv at a; omega, ↓reduceIte]
      exact hz i (by unfold gwOffDiv at a; omega) (by unfold gcdWitnessSize at *; omega))
    hgw
  rw [h2, hN1, hK1, hG1]
  have hout1 : σ1 out = σ out := by
    rw [h1_at out]
    simp [show ¬(p ≤ out ∧ out < p + (w + 1)) by omega]
  rw [hout1]
  have hv1 := gcdCleanG_valid Ab Nb p w (p + gwOffGcd w)
    (by unfold Out gwOffGcd; omega)
    (by unfold Out gwOffGcd; omega)
    (by unfold Out gwOffGcd; omega) hAN
  have htouch1 : Touch (fun i => i ≠ out) (gcdCleanG Ab Nb p w (p + gwOffGcd w)).reverse :=
    touch_reverse (touch_mono (fun i hi => by
      unfold gwOffGcd at hi
      rcases hi with h | h | h | h <;> omega)
      (gcdCleanG_touch Ab Nb p w (p + gwOffGcd w)))
  have hwrites1 : WritesIn (fun i => i ≠ out) (gcdCleanG Ab Nb p w (p + gwOffGcd w)).reverse :=
    writes_of_touch htouch1
  set σ2 : Asg := fun i =>
    if i = out then σ out ^^ decide (2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0) else σ1 i
  funext i
  by_cases hi : i = out
  · subst hi
    rw [run_frame hwrites1 σ2 (by simp)]
    simp [σ2]
  · simp [hi]
    have hloc := run_local htouch1 (σ := σ2) (τ := σ1)
      (fun j hj => by simp [σ2, hj]) i hi
    rw [hloc, ← hσ1, run_reverse hv1 σ]

/-- Soundness of `gcdWitnessCheckG`: if the clean check outputs `true`, then
    `FactoringLang (pairBits N k)`. -/
theorem gcdWitnessCheckG_sound (N k a : Nat)
    (h : decide (2 ≤ Nat.gcd N a ∧ Nat.gcd N a ≤ k ∧ Nat.gcd N a < N ∧
      N % Nat.gcd N a = 0) = true) :
    FactoringLang (pairBits N k) := by
  simp only [decide_eq_true_eq] at h
  exact divisorWitness_sound N k (Nat.gcd N a) h.1 h.2.1 h.2.2.1 h.2.2.2

end GcdAG
end Stage4
end PvsBQP
