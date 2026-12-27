import SymSubspaceCore
import MatchgateUniform

/-!
# P-Uniform Permutation-Invariant / Dicke Subspace Simulation (`SymSubspaceUniform`)

This module compiles any canonical permutation-invariant (Dicke-subspace) quantum circuit family
`f : QuantumFamily` into an oblivious P-uniform polynomial-size classical Boolean circuit family
`fun n => compileSymSubspace (f n)` using the exact bi-symmetric Dicke-sector simulator from
`SymSubspaceCore`.

## Main results
1. **Oblivious polynomial-size Boolean circuit compiler (`compileSymSubspace`):**
   `compileSymSubspace_correct` and `compileSymSubspace_size_poly`.
2. **Full P-uniform `RM.Stmt NR` emitter (`symEmitter`):**
   `compileSymSubspace_pUniform`, `symSubspace_in_uniformP`, and
   `normalizeConeTableau_symSubspace_in_uniformP`.
3. **Strict triple-separation witness (`symSubspaceWitnessFamily`):**
   A P-uniform polynomial-size permutation-invariant family simultaneously escaping
   `StabRank` (`¬ LogStabSplit`, exponential `stabRankDecomp`),
   `Cutwidth` (`¬ LogCutwidth`, linear `cutwidth ≥ n + 3`), and
   `Matchgate` (`¬ IsMatchgateFamily`).
4. **Honest open frontier (`SymSubspaceCoreCompressionOpen`):**
   `symSubspaceCoreCompression_iff_matchgateCoreCompression` and
   `symSubspaceCoreCompression_iff_P_eq_BQP`, leaving `P_eq_BQP_uniform` honestly open.
-/

namespace PvsBQP
namespace SymSubspaceUniform

open PvsBQP
open PvsBQP.SymSubspaceCore
open PvsBQP.MatchgateCore
open PvsBQP.MatchgateUniform
open PvsBQP.CutwidthCore
open PvsBQP.CutwidthUniform
open PvsBQP.StabRankCore
open PvsBQP.StabRankUniform
open PvsBQP.TableauToffoliCore
open PvsBQP.InterferenceAttack
open PvsBQP.FinalInterferenceAttack
open LHC

/-! ## 1. Reusable `B`-Bit Multiplier (`mulRegG`) & 1D Krawtchouk Circuit (`kraw1DNG`) -/

/-- Scratch wire count for `mulRegG B`: `B` product-row regs + `(B + 1)` accumulators + `B` carry blocks. -/
def MULSTRIDE (B : Nat) : Nat := (2 * B + 1) * B + B * (4 * B + 1)

/-- Output register offset inside `mulRegG B` scratch: `acc[B]` sits at `scrBase + 2 * B * B`. -/
def mulOut (B scrBase : Nat) : Nat := scrBase + 2 * B * B

/-- `B`-bit two's-complement multiplier `x * y mod 2^B` in pure SSA `LHC.NG`.
    Reads `x` at `[xBase, xBase + B)` and `y` at `[yBase, yBase + B)`.
    Uses fresh zero scratch `[scrBase, scrBase + MULSTRIDE B)` and writes output to
    `[mulOut B scrBase, mulOut B scrBase + B)`. -/
def mulRegG (B xBase yBase scrBase : Nat) : List NG :=
  let C := 4 * B + 1
  (List.range B).flatMap fun j =>
    let partJ := scrBase + j * B
    let accJ  := scrBase + B * B + j * B
    let accJ1 := scrBase + B * B + (j + 1) * B
    let carJ  := scrBase + (2 * B + 1) * B + j * C
    ((List.range (B - j)).flatMap fun i =>
      andG (yBase + j) (xBase + i) (partJ + j + i)) ++
    addSubG B false accJ partJ accJ1 carJ

private theorem list_flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (K : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ K) : (l.flatMap f).length ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem mulRegG_length (B xBase yBase scrBase : Nat) :
    (mulRegG B xBase yBase scrBase).length ≤ B * (21 * B + 1) := by
  unfold mulRegG
  have h1 := list_flatMap_length_le (List.range B) (fun j =>
    let C := 4 * B + 1
    let partJ := scrBase + j * B
    let accJ  := scrBase + B * B + j * B
    let accJ1 := scrBase + B * B + (j + 1) * B
    let carJ  := scrBase + (2 * B + 1) * B + j * C
    ((List.range (B - j)).flatMap fun i =>
      andG (yBase + j) (xBase + i) (partJ + j + i)) ++
    addSubG B false accJ partJ accJ1 carJ) (21 * B + 1) (by
      intro j _
      simp only [List.length_append]
      have ha := list_flatMap_length_le (List.range (B - j))
        (fun i => andG (yBase + j) (xBase + i) (scrBase + j * B + j + i)) 2
        (fun _ _ => by simp [andG])
      rw [List.length_range] at ha
      have hb := addSubG_length B false (scrBase + B * B + j * B) (scrBase + j * B)
        (scrBase + B * B + (j + 1) * B) (scrBase + (2 * B + 1) * B + j * (4 * B + 1))
      omega)
  simpa [List.length_range] using h1

private theorem toTC_mul (B : Nat) (u v : Int) :
    toTC B (u * v) = (toTC B u * toTC B v) % 2 ^ B := by
  unfold toTC
  have hpos : (0 : Int) < ((2 ^ B : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  rw [Int.mul_emod u v]
  have hu0 : 0 ≤ u % ((2 ^ B : Nat) : Int) := Int.emod_nonneg u (by omega)
  have hv0 : 0 ≤ v % ((2 ^ B : Nat) : Int) := Int.emod_nonneg v (by omega)
  have hu : ((u % ((2 ^ B : Nat) : Int)).toNat : Int) = u % ((2 ^ B : Nat) : Int) := Int.toNat_of_nonneg hu0
  have hv : ((v % ((2 ^ B : Nat) : Int)).toNat : Int) = v % ((2 ^ B : Nat) : Int) := Int.toNat_of_nonneg hv0
  rw [← hu, ← hv, ← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]

private theorem testBit_shiftLeft_mod (j k x : Nat) :
    (x * 2 ^ j).testBit k = (if k < j then false else x.testBit (k - j)) := by
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases h : k < j
  · have hge : ¬ (j ≤ k) := by omega
    simp [h, hge]
  · have hge : j ≤ k := by omega
    simp [h, hge]

private theorem mul_prefix_sum (y : Nat) :
    ∀ k, (y % 2 ^ (k + 1)) = y % 2 ^ k + (if y.testBit k then 2 ^ k else 0) := by
  intro k
  have h1 : y % 2 ^ (k + 1) = y % 2 ^ k + 2 ^ k * ((y / 2 ^ k) % 2) := by
    have hdiv := Nat.div_add_mod y (2 ^ k)
    have hdiv2 := Nat.div_add_mod (y / 2 ^ k) 2
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hlt1 : y % 2 ^ k < 2 ^ k := Nat.mod_lt y (Nat.pow_pos (by decide))
    have hlt2 : (y / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hre : y = 2 ^ (k + 1) * ((y / 2 ^ k) / 2) + (y % 2 ^ k + 2 ^ k * ((y / 2 ^ k) % 2)) := by
      rw [hpow]
      calc y = 2 ^ k * (y / 2 ^ k) + y % 2 ^ k := hdiv.symm
        _ = 2 ^ k * (2 * ((y / 2 ^ k) / 2) + (y / 2 ^ k) % 2) + y % 2 ^ k := by rw [hdiv2]
        _ = 2 ^ k * 2 * ((y / 2 ^ k) / 2) + (y % 2 ^ k + 2 ^ k * ((y / 2 ^ k) % 2)) := by
            rw [Nat.mul_add, ← Nat.mul_assoc]; omega
    have hlt3 : y % 2 ^ k + 2 ^ k * ((y / 2 ^ k) % 2) < 2 ^ (k + 1) := by
      rw [hpow]
      have : (y / 2 ^ k) % 2 ≤ 1 := by omega
      have : 2 ^ k * ((y / 2 ^ k) % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ this
      omega
    conv => lhs; rw [hre]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt3]
  rw [h1]
  have htb : y.testBit k = decide ((y / 2 ^ k) % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    cases h : (y / 2 ^ k) % 2 with
    | zero => rfl
    | succ r =>
      have hlt2 : (y / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hr : r = 0 := by omega
      subst hr; rfl
  rw [htb]
  have hlt2 : (y / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (y / 2 ^ k) % 2 with
  | zero => simp
  | succ r =>
    have hr : r = 0 := by omega
    subst hr; simp

private theorem twoB1_mul (B : Nat) : (2 * B + 1) * B = B * B + B * B + B := by
  rw [Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_mul]

private theorem Bp1_mul (B : Nat) : (B + 1) * B = B * B + B := by
  rw [Nat.add_mul, Nat.one_mul]

theorem mulRegG_spec {W B xBase yBase scrBase : Nat} (u v : Int) (e : Env)
    (hz : e 0 = false)
    (hxW : xBase + B ≤ W) (hyW : yBase + B ≤ W)
    (hsW : scrBase + MULSTRIDE B ≤ W) (h0s : 0 < scrBase)
    (hxs : xBase + B ≤ scrBase ∨ scrBase + MULSTRIDE B ≤ xBase)
    (hys : yBase + B ≤ scrBase ∨ scrBase + MULSTRIDE B ≤ yBase)
    (heX : ∀ j < B, e (xBase + j) = (toTC B u).testBit j)
    (heY : ∀ j < B, e (yBase + j) = (toTC B v).testBit j)
    (heS : ∀ j < MULSTRIDE B, e (scrBase + j) = false) :
    let e' := runN W (mulRegG B xBase yBase scrBase) e
    (∀ j < B, e' (mulOut B scrBase + j) = (toTC B (u * v)).testBit j) ∧
    (∀ i, ¬(scrBase ≤ i ∧ i < scrBase + MULSTRIDE B) → e' i = e i) := by
  let C := 4 * B + 1
  have h2B1 := twoB1_mul B
  have hMS : MULSTRIDE B = (2 * B + 1) * B + B * C := rfl
  let stepF : Nat → List NG := fun j =>
    let partJ := scrBase + j * B
    let accJ  := scrBase + B * B + j * B
    let accJ1 := scrBase + B * B + (j + 1) * B
    let carJ  := scrBase + (2 * B + 1) * B + j * C
    ((List.range (B - j)).flatMap fun i =>
      andG (yBase + j) (xBase + i) (partJ + j + i)) ++
    addSubG B false accJ partJ accJ1 carJ
  let Inv (k : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    (∀ i, ¬(scrBase ≤ i ∧ i < scrBase + MULSTRIDE B) → ek i = e i) ∧
    (∀ j < B, ek (scrBase + B * B + k * B + j) = (toTC B ((toTC B u * ((toTC B v) % 2 ^ k) : Nat) : Int)).testBit j) ∧
    (∀ j, k ≤ j → j < B → ∀ i < B, ek (scrBase + j * B + i) = false) ∧
    (∀ j, k < j → j ≤ B → ∀ i < B, ek (scrBase + B * B + j * B + i) = false) ∧
    (∀ j, k ≤ j → j < B → ∀ i < C, ek (scrBase + (2 * B + 1) * B + j * C + i) = false)
  have hInv0 : Inv 0 e := by
    refine ⟨hz, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have h0 : toTC B ((toTC B u * ((toTC B v) % 2 ^ 0) : Nat) : Int) = 0 := by simp [toTC]
      rw [h0, Nat.zero_testBit]
      have hlt : B * B + 0 * B + j < MULSTRIDE B := by omega
      simpa [Nat.add_assoc] using heS (B * B + 0 * B + j) hlt
    · intro j _ hj i hi
      have h1 : (j + 1) * B ≤ B * B := Nat.mul_le_mul_right B hj
      rw [Nat.succ_mul] at h1
      have hlt : j * B + i < MULSTRIDE B := by omega
      simpa [Nat.add_assoc] using heS (j * B + i) hlt
    · intro j _ hj i hi
      have h1 : (B + j + 1) * B ≤ (2 * B + 1) * B := Nat.mul_le_mul_right B (by omega)
      rw [Nat.succ_mul, Nat.add_mul] at h1
      have hlt : B * B + j * B + i < MULSTRIDE B := by omega
      simpa [Nat.add_assoc] using heS (B * B + j * B + i) hlt
    · intro j _ hj i hi
      have h1 : (j + 1) * C ≤ B * C := Nat.mul_le_mul_right C hj
      rw [Nat.succ_mul] at h1
      have hlt : (2 * B + 1) * B + j * C + i < MULSTRIDE B := by omega
      simpa [Nat.add_assoc] using heS ((2 * B + 1) * B + j * C + i) hlt
  have hstep : ∀ k ek, k < B → Inv k ek → Inv (k + 1) (runN W (stepF k) ek) := by
    intro k ek hk ⟨hzk, hfr, hacc, hpart0, hacc0, hcar0⟩
    let partK := scrBase + k * B
    let accK  := scrBase + B * B + k * B
    let accK1 := scrBase + B * B + (k + 1) * B
    let carK  := scrBase + (2 * B + 1) * B + k * C
    have hkB : (k + 1) * B ≤ B * B := Nat.mul_le_mul_right B hk
    have hkBs : k * B + B ≤ B * B := by rw [← Nat.succ_mul]; exact hkB
    have hkC : (k + 1) * C ≤ B * C := Nat.mul_le_mul_right C hk
    have hkCs : k * C + C ≤ B * C := by rw [← Nat.succ_mul]; exact hkC
    -- Phase 1: fill partK
    let PInv (t : Nat) (ep : Env) : Prop :=
      ep 0 = false ∧
      (∀ i < t, ep (partK + k + i) = (ek (yBase + k) && ek (xBase + i))) ∧
      (∀ w, ¬(partK + k ≤ w ∧ w < partK + k + t) → ep w = ek w)
    have hP0 : PInv 0 ek := ⟨hzk, fun _ hi => by omega, fun _ _ => rfl⟩
    have hPloop := loop_inv (W := W) (fun i => andG (yBase + k) (xBase + i) (partK + k + i))
      PInv (B - k) ek hP0 (fun i ep hi ⟨hzp, hpdone, hpfr⟩ => by
        have hltMS : k * B + k + i < MULSTRIDE B := by omega
        have hltW : partK + k + i < W := by dsimp [partK]; omega
        have hne1 : yBase + k ≠ partK + k + i := by dsimp [partK]; omega
        have hne2 : xBase + i ≠ partK + k + i := by dsimp [partK]; omega
        have h0t : 0 < partK + k + i := by dsimp [partK]; omega
        refine ⟨?_, ?_, ?_⟩
        · rw [andG_run ep hzp (by omega) (by omega) hltW hne1 hne2 h0t 0,
            ite_eq_right (by omega)]; exact hzp
        · intro r hr
          rw [andG_run ep hzp (by omega) (by omega) hltW hne1 hne2 h0t (partK + k + r)]
          by_cases hri : r = i
          · subst hri
            have h0 : ep (partK + k + r) = false := by
              rw [hpfr (partK + k + r) (by omega)]
              have := hpart0 k (Nat.le_refl k) hk (k + r) (by omega)
              simpa [partK, Nat.add_assoc] using this
            have hy : ep (yBase + k) = ek (yBase + k) := hpfr _ (by dsimp [partK]; omega)
            have hx : ep (xBase + r) = ek (xBase + r) := hpfr _ (by dsimp [partK]; omega)
            rw [ite_eq_left rfl, h0, hy, hx, Bool.false_xor]
          · rw [ite_eq_right (by omega)]; exact hpdone r (by omega)
        · intro w hnw
          rw [andG_run ep hzp (by omega) (by omega) hltW hne1 hne2 h0t w,
            ite_eq_right (by omega)]
          exact hpfr w (by omega))
    let e1 := runN W ((List.range (B - k)).flatMap fun i => andG (yBase + k) (xBase + i) (partK + k + i)) ek
    have hPbits : ∀ j < B, e1 (partK + j) =
        (toTC B ((if (toTC B v).testBit k then toTC B u * 2 ^ k else 0 : Nat) : Int)).testBit j := by
      intro j hj
      have hy : ek (yBase + k) = (toTC B v).testBit k := by rw [hfr _ (by omega)]; exact heY k hk
      rw [toTC_ofNat, Nat.testBit_mod_two_pow]
      simp only [hj, decide_true, Bool.true_and]
      by_cases hjk : j < k
      · have hfr1 : e1 (partK + j) = ek (partK + j) := hPloop.2.2 (partK + j) (by omega)
        rw [hfr1, hpart0 k (Nat.le_refl k) hk j hj]
        cases (toTC B v).testBit k
        · simp
        · simp [testBit_shiftLeft_mod k j (toTC B u), hjk]
      · have hdone : e1 (partK + k + (j - k)) = (ek (yBase + k) && ek (xBase + (j - k))) :=
          hPloop.2.1 (j - k) (by omega)
        have hidx : partK + k + (j - k) = partK + j := by omega
        rw [hidx] at hdone
        rw [hdone, hy, hfr (xBase + (j - k)) (by omega), heX (j - k) (by omega)]
        cases (toTC B v).testBit k
        · simp
        · simp [testBit_shiftLeft_mod k j (toTC B u), hjk]
    -- Phase 2: addSubG accK + partK -> accK1
    let uVal : Int := ((toTC B u * ((toTC B v) % 2 ^ k) : Nat) : Int)
    let pVal : Int := ((if (toTC B v).testBit k then toTC B u * 2 ^ k else 0 : Nat) : Int)
    have hAdd := addSubG_spec (W := W) (B := B) false accK partK accK1 carK uVal pVal e1
      hPloop.1
      (by dsimp [accK]; omega)
      (by dsimp [partK]; omega)
      (by dsimp [accK1]; rw [Nat.succ_mul]; omega)
      (by dsimp [carK, C] at hkCs hMS ⊢; omega)
      (by dsimp [accK1]; omega) (by dsimp [carK]; omega)
      (by left; dsimp [accK, accK1]; rw [Nat.succ_mul]; omega)
      (by left; dsimp [partK, accK1]; rw [Nat.succ_mul]; omega)
      (by left; dsimp [accK, carK]; omega)
      (by left; dsimp [partK, carK]; omega)
      (by left; dsimp [accK1, carK]; rw [Nat.succ_mul]; omega)
      (fun j hj => by
        have h1 : e1 (accK + j) = ek (accK + j) :=
          hPloop.2.2 (accK + j) (by dsimp [accK, partK]; omega)
        rw [h1]; exact hacc j hj)
      hPbits
      (fun j hj => by
        have h1 : e1 (accK1 + j) = ek (accK1 + j) :=
          hPloop.2.2 (accK1 + j) (by dsimp [accK1, partK]; rw [Nat.succ_mul]; omega)
        rw [h1]; exact hacc0 (k + 1) (Nat.lt_succ_self k) hk j hj)
      (fun j hj => by
        have h1 : e1 (carK + j) = ek (carK + j) :=
          hPloop.2.2 (carK + j) (by dsimp [carK, partK]; omega)
        rw [h1]; exact hcar0 k (Nat.le_refl k) hk j hj)
    have hsum : uVal + pVal = ((toTC B u * ((toTC B v) % 2 ^ (k + 1)) : Nat) : Int) := by
      dsimp only [uVal, pVal]
      rw [mul_prefix_sum (toTC B v) k, Nat.mul_add]
      cases (toTC B v).testBit k <;> simp
    have hrun : runN W (stepF k) ek = runN W (addSubG B false accK partK accK1 carK) e1 := by
      dsimp only [stepF, e1]; rw [runN_append]
    rw [hrun]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hAdd.2 0 (by dsimp [accK1]; omega) (by dsimp [carK]; omega)]; exact hPloop.1
    · intro i hni
      rw [hAdd.2 i
        (by dsimp [accK1]; rw [Nat.succ_mul]; omega)
        (by dsimp [carK, C] at hkCs hMS ⊢; omega)]
      have h1 : e1 i = ek i := hPloop.2.2 i (by dsimp [partK]; omega)
      rw [h1]; exact hfr i hni
    · intro j hj
      have h1 := hAdd.1 j hj
      simp only [Bool.false_eq_true, ↓reduceIte, hsum] at h1
      exact h1
    · intro j hjk hj i hi
      have h1 : (k + 1) * B ≤ j * B := Nat.mul_le_mul_right B hjk
      rw [Nat.succ_mul] at h1
      have h2 : (j + 1) * B ≤ B * B := Nat.mul_le_mul_right B hj
      rw [Nat.succ_mul] at h2
      rw [hAdd.2 _ (by dsimp [accK1]; omega) (by dsimp [carK]; omega)]
      have h3 : e1 (scrBase + j * B + i) = ek (scrBase + j * B + i) :=
        hPloop.2.2 _ (by dsimp [partK]; omega)
      rw [h3]; exact hpart0 j (by omega) hj i hi
    · intro j hjk hj i hi
      have h1 : (k + 2) * B ≤ j * B := Nat.mul_le_mul_right B (by omega)
      rw [Nat.succ_mul] at h1
      have h2 : (B + j + 1) * B ≤ (2 * B + 1) * B := Nat.mul_le_mul_right B (by omega)
      rw [Nat.succ_mul, Nat.add_mul] at h2
      rw [hAdd.2 _ (by dsimp [accK1]; omega) (by dsimp [carK]; omega)]
      have h3 : e1 (scrBase + B * B + j * B + i) = ek (scrBase + B * B + j * B + i) :=
        hPloop.2.2 _ (by dsimp [partK]; omega)
      rw [h3]; exact hacc0 j (by omega) hj i hi
    · intro j hjk hj i hi
      have h1 : (k + 1) * C ≤ j * C := Nat.mul_le_mul_right C hjk
      rw [Nat.succ_mul] at h1
      rw [hAdd.2 _ (by dsimp [accK1]; rw [Nat.succ_mul]; omega) (by dsimp [carK, C] at h1 ⊢; omega)]
      have h2 : e1 (scrBase + (2 * B + 1) * B + j * C + i) = ek (scrBase + (2 * B + 1) * B + j * C + i) :=
        hPloop.2.2 _ (by dsimp [partK]; omega)
      rw [h2]; exact hcar0 j (by omega) hj i hi
  have hFinal := loop_inv (W := W) stepF Inv B e hInv0 hstep
  have hmulEq : runN W (mulRegG B xBase yBase scrBase) e = runN W ((List.range B).flatMap stepF) e := rfl
  rw [hmulEq]
  refine ⟨?_, hFinal.2.1⟩
  intro j hj
  have h1 := hFinal.2.2.1 j hj
  have hltV : toTC B v < 2 ^ B := toTC_lt B v
  rw [Nat.mod_eq_of_lt hltV, toTC_ofNat] at h1
  rw [toTC_mul]
  have h2BB : 2 * B * B = B * B + B * B := by rw [Nat.two_mul, Nat.add_mul]
  simpa [mulOut, h2BB, Nat.add_assoc] using h1


/-! ### 1b. Reusable 1D Krawtchouk Transform Gadget (`kraw1DNG`) -/

/-- Copy a `B`-bit register from `src` to `dst` (assuming `dst` is initially all-false). -/
def copyRegG (B src dst : Nat) : List NG :=
  (List.range B).flatMap fun j => copyG (src + j) (dst + j)

theorem copyRegG_length (B src dst : Nat) : (copyRegG B src dst).length = 2 * B := by
  unfold copyRegG
  induction B with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [copyG]; omega

theorem copyRegG_spec {W B src dst : Nat} (e : Env) (hz : e 0 = false)
    (hsW : src + B ≤ W) (hdW : dst + B ≤ W) (h0d : 0 < dst)
    (hsd : src + B ≤ dst ∨ dst + B ≤ src)
    (heD : ∀ j < B, e (dst + j) = false) :
    let e' := runN W (copyRegG B src dst) e
    (∀ j < B, e' (dst + j) = e (src + j)) ∧
    (∀ i, ¬(dst ≤ i ∧ i < dst + B) → e' i = e i) := by
  let Inv (k : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    (∀ j < k, ek (dst + j) = e (src + j)) ∧
    (∀ i, ¬(dst ≤ i ∧ i < dst + k) → ek i = e i)
  have h0 : Inv 0 e := ⟨hz, fun _ h => by omega, fun _ _ => rfl⟩
  have hloop := loop_inv (W := W) (fun j => copyG (src + j) (dst + j)) Inv B e h0 (fun j ek hj ⟨hzk, hdone, hfr⟩ => by
    refine ⟨?_, ?_, ?_⟩
    · rw [copyG_run ek hzk (by omega) (by omega) (by omega) (by omega) 0, ite_eq_right (by omega)]; exact hzk
    · intro r hr
      rw [copyG_run ek hzk (by omega) (by omega) (by omega) (by omega) (dst + r)]
      by_cases hrj : r = j
      · subst hrj
        rw [ite_eq_left rfl, hfr (dst + r) (by omega), heD r hj, hfr (src + r) (by omega), Bool.false_xor]
      · rw [ite_eq_right (by omega)]; exact hdone r (by omega)
    · intro i hni
      rw [copyG_run ek hzk (by omega) (by omega) (by omega) (by omega) i, ite_eq_right (by omega)]
      exact hfr i (by omega))
  exact ⟨hloop.2.1, hloop.2.2⟩

/-- Scratch wire size for `kraw1DNG S B len`:
    `(S + 1)` frames of `S * S` registers of `B` bits, plus `S` steps of `S * S` carry blocks of `4 * B + 1` bits. -/
def KRAWSTRIDE (S B : Nat) : Nat :=
  (S + 1) * S * S * B + S * S * S * (4 * B + 1)

/-- Frame offset inside `kraw1DNG` scratch for frame `r`, cell `(p, q)`. -/
def krawCell (S B scrBase r p q : Nat) : Nat :=
  scrBase + (r * S * S + p * S + q) * B

/-- Carry offset inside `kraw1DNG` scratch for step `r`, cell `(p, q)`. -/
def krawCar (S B scrBase r p q : Nat) : Nat :=
  scrBase + (S + 1) * S * S * B + (r * S * S + p * S + q) * (4 * B + 1)

/-- Oblivious 1D Krawtchouk transform gadget on `len` wires (`len < S`):
    reads `f(q)` from `srcBase + q * srcStep` for `q ≤ len`,
    writes `krawTransform len f p` to `dstBase + p * dstStep` for `p ≤ len`. -/
def kraw1DNG (S B len srcBase srcStep dstBase dstStep scrBase : Nat) : List NG :=
  -- Init frame 0: K[0, 0, q] = f(q) for q ≤ len
  ((List.range (len + 1)).flatMap fun q =>
    copyRegG B (srcBase + q * srcStep) (krawCell S B scrBase 0 0 q)) ++
  -- Steps r = 0 .. len - 1
  ((List.range len).flatMap fun r =>
    (List.range (r + 2)).flatMap fun p =>
      (List.range (len - r)).flatMap fun q =>
        if p ≤ r then
          addSubG B false
            (krawCell S B scrBase r p q)
            (krawCell S B scrBase r p (q + 1))
            (krawCell S B scrBase (r + 1) p q)
            (krawCar S B scrBase r p q)
        else
          addSubG B true
            (krawCell S B scrBase r r q)
            (krawCell S B scrBase r r (q + 1))
            (krawCell S B scrBase (r + 1) p q)
            (krawCar S B scrBase r p q)) ++
  -- Output: copy K[len, p, 0] to dst(p) for p ≤ len
  ((List.range (len + 1)).flatMap fun p =>
    copyRegG B (krawCell S B scrBase len p 0) (dstBase + p * dstStep))

theorem kraw1DNG_length_le (S B len srcBase srcStep dstBase dstStep scrBase : Nat) (hS : len < S) :
    (kraw1DNG S B len srcBase srcStep dstBase dstStep scrBase).length ≤
      4 * S * B + S * S * S * (19 * B + 1) := by
  unfold kraw1DNG
  simp only [List.length_append]
  have h1 : ((List.range (len + 1)).flatMap fun q =>
      copyRegG B (srcBase + q * srcStep) (krawCell S B scrBase 0 0 q)).length ≤ S * (2 * B) := by
    have h := list_flatMap_length_le (List.range (len + 1))
      (fun q => copyRegG B (srcBase + q * srcStep) (krawCell S B scrBase 0 0 q)) (2 * B)
      (fun q _ => Nat.le_of_eq (copyRegG_length _ _ _))
    rw [List.length_range] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))
  have h3 : ((List.range (len + 1)).flatMap fun p =>
      copyRegG B (krawCell S B scrBase len p 0) (dstBase + p * dstStep)).length ≤ S * (2 * B) := by
    have h := list_flatMap_length_le (List.range (len + 1))
      (fun p => copyRegG B (krawCell S B scrBase len p 0) (dstBase + p * dstStep)) (2 * B)
      (fun p _ => Nat.le_of_eq (copyRegG_length _ _ _))
    rw [List.length_range] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))
  have h2 : ((List.range len).flatMap fun r =>
      (List.range (r + 2)).flatMap fun p =>
        (List.range (len - r)).flatMap fun q =>
          if p ≤ r then
            addSubG B false (krawCell S B scrBase r p q) (krawCell S B scrBase r p (q + 1))
              (krawCell S B scrBase (r + 1) p q) (krawCar S B scrBase r p q)
          else
            addSubG B true (krawCell S B scrBase r r q) (krawCell S B scrBase r r (q + 1))
              (krawCell S B scrBase (r + 1) p q) (krawCar S B scrBase r p q)).length ≤
      S * S * S * (19 * B + 1) := by
    have hA := list_flatMap_length_le (List.range len)
      (fun r => (List.range (r + 2)).flatMap fun p =>
        (List.range (len - r)).flatMap fun q =>
          if p ≤ r then
            addSubG B false (krawCell S B scrBase r p q) (krawCell S B scrBase r p (q + 1))
              (krawCell S B scrBase (r + 1) p q) (krawCar S B scrBase r p q)
          else
            addSubG B true (krawCell S B scrBase r r q) (krawCell S B scrBase r r (q + 1))
              (krawCell S B scrBase (r + 1) p q) (krawCar S B scrBase r p q))
      (S * (S * (19 * B + 1))) (fun r hr => by
        rw [List.mem_range] at hr
        have hB := list_flatMap_length_le (List.range (r + 2))
          (fun p => (List.range (len - r)).flatMap fun q =>
            if p ≤ r then
              addSubG B false (krawCell S B scrBase r p q) (krawCell S B scrBase r p (q + 1))
                (krawCell S B scrBase (r + 1) p q) (krawCar S B scrBase r p q)
            else
              addSubG B true (krawCell S B scrBase r r q) (krawCell S B scrBase r r (q + 1))
                (krawCell S B scrBase (r + 1) p q) (krawCar S B scrBase r p q))
          (S * (19 * B + 1)) (fun p _ => by
            have hC := list_flatMap_length_le (List.range (len - r))
              (fun q => if p ≤ r then
                addSubG B false (krawCell S B scrBase r p q) (krawCell S B scrBase r p (q + 1))
                  (krawCell S B scrBase (r + 1) p q) (krawCar S B scrBase r p q)
              else
                addSubG B true (krawCell S B scrBase r r q) (krawCell S B scrBase r r (q + 1))
                  (krawCell S B scrBase (r + 1) p q) (krawCar S B scrBase r p q))
              (19 * B + 1) (fun q _ => by
                by_cases hpr : p ≤ r
                · simp only [hpr, ↓reduceIte]; exact addSubG_length B false _ _ _ _
                · simp only [hpr, ↓reduceIte]; exact addSubG_length B true _ _ _ _)
            rw [List.length_range] at hC
            exact Nat.le_trans hC (Nat.mul_le_mul_right _ (by omega)))
        rw [List.length_range] at hB
        exact Nat.le_trans hB (Nat.mul_le_mul_right _ (by omega)))
    rw [List.length_range] at hA
    have hmul : len * (S * (S * (19 * B + 1))) ≤ S * S * S * (19 * B + 1) := by
      have : len ≤ S := by omega
      calc len * (S * (S * (19 * B + 1)))
          ≤ S * (S * (S * (19 * B + 1))) := Nat.mul_le_mul_right _ this
        _ = S * S * S * (19 * B + 1) := by rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.le_trans hA hmul
  have h4 : S * (2 * B) + S * (2 * B) = 4 * S * B := by
    rw [← Nat.mul_add]; have : 2 * B + 2 * B = 4 * B := by omega
    rw [this, Nat.mul_comm S (4 * B), Nat.mul_assoc, Nat.mul_comm B S, ← Nat.mul_assoc]
  omega

private theorem krawCell_lt {S B r p q : Nat} (hr : r ≤ S) (hp : p < S) (hq : q < S) :
    (r * S * S + p * S + q) * B + B ≤ (S + 1) * S * S * B := by
  have h1 : r * S * S + p * S + q + 1 ≤ (S + 1) * S * S := by
    have hq1 : p * S + q + 1 ≤ S * S := by
      have : (p + 1) * S ≤ S * S := Nat.mul_le_mul_right S hp
      rw [Nat.succ_mul] at this; omega
    have hr1 : (r + 1) * (S * S) ≤ (S + 1) * (S * S) := Nat.mul_le_mul_right (S * S) (by omega)
    rw [Nat.succ_mul] at hr1
    rw [Nat.mul_assoc r S S, Nat.mul_assoc (S + 1) S S] at *
    omega
  have := Nat.mul_le_mul_right B h1
  rw [Nat.succ_mul] at this
  exact this

private theorem krawCar_lt {S B r p q : Nat} (hr : r < S) (hp : p < S) (hq : q < S) :
    (r * S * S + p * S + q) * (4 * B + 1) + (4 * B + 1) ≤ S * S * S * (4 * B + 1) := by
  have h1 : r * S * S + p * S + q + 1 ≤ S * S * S := by
    have hq1 : p * S + q + 1 ≤ S * S := by
      have : (p + 1) * S ≤ S * S := Nat.mul_le_mul_right S hp
      rw [Nat.succ_mul] at this; omega
    have hr1 : (r + 1) * (S * S) ≤ S * (S * S) := Nat.mul_le_mul_right (S * S) hr
    rw [Nat.succ_mul] at hr1
    rw [Nat.mul_assoc r S S, Nat.mul_assoc S S S] at *
    omega
  have := Nat.mul_le_mul_right (4 * B + 1) h1
  rw [Nat.succ_mul] at this
  exact this

private theorem krawIdx_inj {S r1 p1 q1 r2 p2 q2 : Nat}
    (hp1 : p1 < S) (hq1 : q1 < S) (hp2 : p2 < S) (hq2 : q2 < S)
    (heq : r1 * S * S + p1 * S + q1 = r2 * S * S + p2 * S + q2) :
    r1 = r2 ∧ p1 = p2 ∧ q1 = q2 := by
  have hS : 0 < S := by omega
  have h1 : p1 * S + q1 < S * S := by
    have : (p1 + 1) * S ≤ S * S := Nat.mul_le_mul_right S hp1
    rw [Nat.succ_mul] at this; omega
  have h2 : p2 * S + q2 < S * S := by
    have : (p2 + 1) * S ≤ S * S := Nat.mul_le_mul_right S hp2
    rw [Nat.succ_mul] at this; omega
  have hr : r1 = r2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (r1 + 1) * (S * S) ≤ r2 * (S * S) := Nat.mul_le_mul_right (S * S) hlt
      rw [Nat.succ_mul, ← Nat.mul_assoc, ← Nat.mul_assoc] at this; omega
    · have : (r2 + 1) * (S * S) ≤ r1 * (S * S) := Nat.mul_le_mul_right (S * S) hgt
      rw [Nat.succ_mul, ← Nat.mul_assoc, ← Nat.mul_assoc] at this; omega
  subst hr
  have hpq : p1 * S + q1 = p2 * S + q2 := by omega
  have hp : p1 = p2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (p1 + 1) * S ≤ p2 * S := Nat.mul_le_mul_right S hlt
      rw [Nat.succ_mul] at this; omega
    · have : (p2 + 1) * S ≤ p1 * S := Nat.mul_le_mul_right S hgt
      rw [Nat.succ_mul] at this; omega
  subst hp
  exact ⟨rfl, rfl, by omega⟩

theorem kraw1DNG_spec {W S B len srcBase srcStep dstBase dstStep scrBase : Nat}
    (f : Nat → Int) (e : Env) (hz : e 0 = false) (hS : len < S)
    (hStepD : B ≤ dstStep)
    (hSrcW : ∀ q ≤ len, srcBase + q * srcStep + B ≤ W)
    (hDstW : ∀ p ≤ len, dstBase + p * dstStep + B ≤ W)
    (h0D : ∀ p ≤ len, 0 < dstBase + p * dstStep)
    (hScrW : scrBase + KRAWSTRIDE S B ≤ W) (h0Scr : 0 < scrBase)
    (hSrcScr : ∀ q ≤ len, srcBase + q * srcStep + B ≤ scrBase ∨ scrBase + KRAWSTRIDE S B ≤ srcBase + q * srcStep)
    (hDstScr : ∀ p ≤ len, dstBase + p * dstStep + B ≤ scrBase ∨ scrBase + KRAWSTRIDE S B ≤ dstBase + p * dstStep)
    (heSrc : ∀ q ≤ len, ∀ j < B, e (srcBase + q * srcStep + j) = (toTC B (f q)).testBit j)
    (heDst : ∀ p ≤ len, ∀ j < B, e (dstBase + p * dstStep + j) = false)
    (heScr : ∀ j < KRAWSTRIDE S B, e (scrBase + j) = false) :
    let e' := runN W (kraw1DNG S B len srcBase srcStep dstBase dstStep scrBase) e
    (∀ p ≤ len, ∀ j < B, e' (dstBase + p * dstStep + j) = (toTC B (krawTransform len f p)).testBit j) ∧
    (∀ i, ¬(scrBase ≤ i ∧ i < scrBase + KRAWSTRIDE S B) →
      (∀ p ≤ len, ¬(dstBase + p * dstStep ≤ i ∧ i < dstBase + p * dstStep + B)) →
      e' i = e i) := by
  let g0 : Nat → Nat → Int := fun a b => if a = 0 then f b else 0
  let gR (r : Nat) : Nat → Nat → Int := krawIterFrom 0 r g0
  have hgR_succ : ∀ r, gR (r + 1) = krawStep r (gR r) := by
    intro r
    have hgen : ∀ k r0 (g : Nat → Nat → Int),
        krawIterFrom r0 (k + 1) g = krawStep (r0 + k) (krawIterFrom r0 k g) := by
      intro k
      induction k with
      | zero => intro r0 g; simp [krawIterFrom]
      | succ k ih =>
        intro r0 g
        calc krawIterFrom r0 (k + 2) g
            = krawIterFrom (r0 + 1) (k + 1) (krawStep r0 g) := rfl
          _ = krawStep (r0 + 1 + k) (krawIterFrom (r0 + 1) k (krawStep r0 g)) := ih (r0 + 1) (krawStep r0 g)
          _ = krawStep (r0 + (k + 1)) (krawIterFrom r0 (k + 1) g) := by
              have : r0 + 1 + k = r0 + (k + 1) := by omega
              rw [this]; rfl
    simpa [gR] using hgen r 0 g0
  -- Phase 1: Init frame 0
  let e1 := runN W ((List.range (len + 1)).flatMap fun q =>
    copyRegG B (srcBase + q * srcStep) (krawCell S B scrBase 0 0 q)) e
  let InitInv (t : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    (∀ q < t, ∀ j < B, ek (krawCell S B scrBase 0 0 q + j) = (toTC B (f q)).testBit j) ∧
    (∀ i, (∀ q < t, ¬(krawCell S B scrBase 0 0 q ≤ i ∧ i < krawCell S B scrBase 0 0 q + B)) → ek i = e i)
  have hI0 : InitInv 0 e := ⟨hz, fun _ h => by omega, fun _ _ => rfl⟩
  have hInit := loop_inv (W := W)
    (fun q => copyRegG B (srcBase + q * srcStep) (krawCell S B scrBase 0 0 q))
    InitInv (len + 1) e hI0 (fun q ek hq ⟨hzk, hdone, hfr⟩ => by
      have hclt := krawCell_lt (S := S) (B := B) (r := 0) (p := 0) (q := q) (by omega) (by omega) (by omega)
      have hks : KRAWSTRIDE S B = (S + 1) * S * S * B + S * S * S * (4 * B + 1) := rfl
      have hcp := copyRegG_spec (W := W) (B := B) (src := srcBase + q * srcStep)
        (dst := krawCell S B scrBase 0 0 q) ek hzk (hSrcW q (by omega))
        (by unfold krawCell; omega) (by unfold krawCell; omega)
        (by rcases hSrcScr q (by omega) with hL | hR
            · left; unfold krawCell; omega
            · right; unfold krawCell; omega)
        (fun j hj => by
          rw [hfr _ (fun q' hq' => by
            unfold krawCell
            have : (q' + 1) * B ≤ q * B := Nat.mul_le_mul_right B hq'
            rw [Nat.succ_mul] at this; simp; omega)]
          have hlt : (0 * S * S + 0 * S + q) * B + j < KRAWSTRIDE S B := by omega
          simpa [krawCell, Nat.add_assoc] using heScr _ hlt)
      refine ⟨?_, ?_, ?_⟩
      · rw [hcp.2 0 (by unfold krawCell; omega)]; exact hzk
      · intro r hr j hj
        by_cases hrq : r = q
        · subst hrq
          rw [hcp.1 j hj, hfr (srcBase + r * srcStep + j) (fun q' hq' => by
            rcases hSrcScr r (by omega) with hL | hR
            · unfold krawCell; omega
            · have hq'lt := krawCell_lt (S := S) (B := B) (r := 0) (p := 0) (q := q') (by omega) (by omega) (by omega)
              unfold krawCell; omega)]
          exact heSrc r (by omega) j hj
        · rw [hcp.2 (krawCell S B scrBase 0 0 r + j) (by
            unfold krawCell
            have : (r + 1) * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
            rw [Nat.succ_mul] at this; simp; omega)]
          exact hdone r (by omega) j hj
      · intro i hni
        rw [hcp.2 i (hni q (Nat.lt_succ_self q))]
        exact hfr i (fun q' hq' => hni q' (Nat.lt_succ_of_lt hq')))
  -- Phase 2: r = 0 .. len - 1
  let stepR (r : Nat) : List NG :=
    (List.range (r + 2)).flatMap fun p =>
      (List.range (len - r)).flatMap fun q =>
        if p ≤ r then
          addSubG B false (krawCell S B scrBase r p q) (krawCell S B scrBase r p (q + 1))
            (krawCell S B scrBase (r + 1) p q) (krawCar S B scrBase r p q)
        else
          addSubG B true (krawCell S B scrBase r r q) (krawCell S B scrBase r r (q + 1))
            (krawCell S B scrBase (r + 1) p q) (krawCar S B scrBase r p q)
  let RInv (r : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    (∀ i, ¬(scrBase ≤ i ∧ i < scrBase + KRAWSTRIDE S B) → ek i = e i) ∧
    (∀ p ≤ r, ∀ q ≤ len - r, ∀ j < B, ek (krawCell S B scrBase r p q + j) = (toTC B (gR r p q)).testBit j) ∧
    (∀ r', r < r' → r' ≤ S → ∀ p < S, ∀ q < S, ∀ j < B, ek (krawCell S B scrBase r' p q + j) = false) ∧
    (∀ r', r ≤ r' → r' < S → ∀ p < S, ∀ q < S, ∀ j < 4 * B + 1, ek (krawCar S B scrBase r' p q + j) = false)
  have hR0 : RInv 0 e1 := by
    have hks : KRAWSTRIDE S B = (S + 1) * S * S * B + S * S * S * (4 * B + 1) := rfl
    refine ⟨hInit.1, ?_, ?_, ?_, ?_⟩
    · intro i hni
      exact hInit.2.2 i (fun q hq => by
        have hclt := krawCell_lt (S := S) (B := B) (r := 0) (p := 0) (q := q) (by omega) (by omega) (by omega)
        unfold krawCell; omega)
    · intro p hp q hq j hj
      have hp0 : p = 0 := by omega
      subst hp0
      have h1 := hInit.2.1 q (by omega) j hj
      simpa [gR, krawIterFrom, g0] using h1
    · intro r' hr' hr'S p hp q hq j hj
      have hfr1 : e1 (krawCell S B scrBase r' p q + j) = e (krawCell S B scrBase r' p q + j) :=
        hInit.2.2 _ (fun q' hq' => by
          unfold krawCell
          have hlt : q' + 1 ≤ r' * S * S + p * S + q := by
            have h1 : 1 * (S * S) ≤ r' * (S * S) := Nat.mul_le_mul_right (S * S) hr'
            have h2 : q' + 1 ≤ S * S := by
              have : S * 1 ≤ S * S := Nat.mul_le_mul_left S (by omega)
              omega
            rw [Nat.one_mul, ← Nat.mul_assoc] at h1; omega
          have hmul := Nat.mul_le_mul_right B hlt
          rw [Nat.succ_mul] at hmul; simp; omega)
      rw [hfr1]
      have hclt := krawCell_lt (S := S) (B := B) hr'S hp hq
      have hlt : (r' * S * S + p * S + q) * B + j < KRAWSTRIDE S B := by omega
      simpa [krawCell, Nat.add_assoc] using heScr _ hlt
    · intro r' _ hr'S p hp q hq j hj
      have hfr1 : e1 (krawCar S B scrBase r' p q + j) = e (krawCar S B scrBase r' p q + j) :=
        hInit.2.2 _ (fun q' hq' => by
          have hclt := krawCell_lt (S := S) (B := B) (r := 0) (p := 0) (q := q') (by omega) (by omega) (by omega)
          unfold krawCell krawCar; omega)
      rw [hfr1]
      have hclt := krawCar_lt (S := S) (B := B) hr'S hp hq
      have hlt : (S + 1) * S * S * B + (r' * S * S + p * S + q) * (4 * B + 1) + j < KRAWSTRIDE S B := by omega
      simpa [krawCar, Nat.add_assoc] using heScr _ hlt
  have hRloop := loop_inv (W := W) stepR RInv len e1 hR0 (fun r ek hr ⟨hzk, hfr, htab, hfut, hcar⟩ => by
    have hks : KRAWSTRIDE S B = (S + 1) * S * S * B + S * S * S * (4 * B + 1) := rfl
    let cellF (p q : Nat) : List NG :=
      if p ≤ r then
        addSubG B false (krawCell S B scrBase r p q) (krawCell S B scrBase r p (q + 1))
          (krawCell S B scrBase (r + 1) p q) (krawCar S B scrBase r p q)
      else
        addSubG B true (krawCell S B scrBase r r q) (krawCell S B scrBase r r (q + 1))
          (krawCell S B scrBase (r + 1) p q) (krawCar S B scrBase r p q)
    let PInv (pMax : Nat) (ep : Env) : Prop :=
      ep 0 = false ∧
      (∀ i, ¬(scrBase ≤ i ∧ i < scrBase + KRAWSTRIDE S B) → ep i = e i) ∧
      (∀ p ≤ r, ∀ q ≤ len - r, ∀ j < B, ep (krawCell S B scrBase r p q + j) = (toTC B (gR r p q)).testBit j) ∧
      (∀ p < pMax, ∀ q < len - r, ∀ j < B, ep (krawCell S B scrBase (r + 1) p q + j) = (toTC B (gR (r + 1) p q)).testBit j) ∧
      (∀ p, pMax ≤ p → p < S → ∀ q < S, ∀ j < B, ep (krawCell S B scrBase (r + 1) p q + j) = false) ∧
      (∀ p, pMax ≤ p → p < S → ∀ q < S, ∀ j < 4 * B + 1, ep (krawCar S B scrBase r p q + j) = false) ∧
      (∀ r', r + 1 < r' → r' ≤ S → ∀ p < S, ∀ q < S, ∀ j < B, ep (krawCell S B scrBase r' p q + j) = false) ∧
      (∀ r', r < r' → r' < S → ∀ p < S, ∀ q < S, ∀ j < 4 * B + 1, ep (krawCar S B scrBase r' p q + j) = false)
    have hP0 : PInv 0 ek :=
      ⟨hzk, hfr, htab, fun _ h => by omega,
       fun p _ hp q hq j hj => hfut (r + 1) (Nat.lt_succ_self r) (by omega) p hp q hq j hj,
       fun p _ hp q hq j hj => hcar r (Nat.le_refl r) (by omega) p hp q hq j hj,
       fun r' hr' hr'S p hp q hq j hj => hfut r' (by omega) hr'S p hp q hq j hj,
       fun r' hr' hr'S p hp q hq j hj => hcar r' (by omega) hr'S p hp q hq j hj⟩
    have hPloop := loop_inv (W := W) (fun p => (List.range (len - r)).flatMap (cellF p)) PInv (r + 2) ek hP0
      (fun p ep hp ⟨hzp, hfrp, htabp, hdonep, hcur0, hcar0, hfutp, hcarfp⟩ => by
        let QInv (qMax : Nat) (eq : Env) : Prop :=
          eq 0 = false ∧
          (∀ i, ¬(scrBase ≤ i ∧ i < scrBase + KRAWSTRIDE S B) → eq i = e i) ∧
          (∀ p' ≤ r, ∀ q' ≤ len - r, ∀ j < B, eq (krawCell S B scrBase r p' q' + j) = (toTC B (gR r p' q')).testBit j) ∧
          (∀ p' < p, ∀ q' < len - r, ∀ j < B, eq (krawCell S B scrBase (r + 1) p' q' + j) = (toTC B (gR (r + 1) p' q')).testBit j) ∧
          (∀ q' < qMax, ∀ j < B, eq (krawCell S B scrBase (r + 1) p q' + j) = (toTC B (gR (r + 1) p q')).testBit j) ∧
          (∀ q', qMax ≤ q' → q' < S → ∀ j < B, eq (krawCell S B scrBase (r + 1) p q' + j) = false) ∧
          (∀ q', qMax ≤ q' → q' < S → ∀ j < 4 * B + 1, eq (krawCar S B scrBase r p q' + j) = false) ∧
          (∀ p', p < p' → p' < S → ∀ q' < S, ∀ j < B, eq (krawCell S B scrBase (r + 1) p' q' + j) = false) ∧
          (∀ p', p < p' → p' < S → ∀ q' < S, ∀ j < 4 * B + 1, eq (krawCar S B scrBase r p' q' + j) = false) ∧
          (∀ r', r + 1 < r' → r' ≤ S → ∀ p' < S, ∀ q' < S, ∀ j < B, eq (krawCell S B scrBase r' p' q' + j) = false) ∧
          (∀ r', r < r' → r' < S → ∀ p' < S, ∀ q' < S, ∀ j < 4 * B + 1, eq (krawCar S B scrBase r' p' q' + j) = false)
        have hQ0 : QInv 0 ep :=
          ⟨hzp, hfrp, htabp, hdonep, fun _ h => by omega,
           fun q' _ hq' j hj => hcur0 p (Nat.le_refl p) (by omega) q' hq' j hj,
           fun q' _ hq' j hj => hcar0 p (Nat.le_refl p) (by omega) q' hq' j hj,
           fun p' hp' hp'S q' hq' j hj => hcur0 p' (by omega) hp'S q' hq' j hj,
           fun p' hp' hp'S q' hq' j hj => hcar0 p' (by omega) hp'S q' hq' j hj,
           hfutp, hcarfp⟩
        have hQloop := loop_inv (W := W) (cellF p) QInv (len - r) ep hQ0
          (fun q eq hq ⟨hzq, hfrq, htabq, hdoneq, hqdone, hq0, hqc0, hp0, hpc0, hfutq, hcarfq⟩ => by
            have hpS : p < S := by omega
            have hqS : q < S := by omega
            have hq1S : q + 1 < S := by omega
            let ps := if p ≤ r then p else r
            let sub := decide (¬(p ≤ r))
            have hps_le : ps ≤ r := by dsimp [ps]; by_cases hpr : p ≤ r <;> simp [hpr] <;> omega
            have hpsS : ps < S := by omega
            have hcell_eq : cellF p q = addSubG B sub
                (krawCell S B scrBase r ps q) (krawCell S B scrBase r ps (q + 1))
                (krawCell S B scrBase (r + 1) p q) (krawCar S B scrBase r p q) := by
              dsimp [cellF, ps, sub]; by_cases hpr : p ≤ r <;> simp [hpr]
            have hclt_x := krawCell_lt (S := S) (B := B) (r := r) (p := ps) (q := q) (by omega) hpsS hqS
            have hclt_y := krawCell_lt (S := S) (B := B) (r := r) (p := ps) (q := q + 1) (by omega) hpsS hq1S
            have hclt_o := krawCell_lt (S := S) (B := B) (r := r + 1) (p := p) (q := q) (by omega) hpS hqS
            have hclt_c := krawCar_lt (S := S) (B := B) (r := r) (p := p) (q := q) (by omega) hpS hqS
            have hDisjRO : ∀ r1 p1 q1 r2 p2 q2, r1 < r2 → p1 < S → q1 < S → p2 < S → q2 < S →
                krawCell S B scrBase r1 p1 q1 + B ≤ krawCell S B scrBase r2 p2 q2 := by
              intro r1 p1 q1 r2 p2 q2 hr12 hp1 hq1 hp2 hq2
              unfold krawCell
              have h1 : p1 * S + q1 + 1 ≤ S * S := by
                have : (p1 + 1) * S ≤ S * S := Nat.mul_le_mul_right S hp1
                rw [Nat.succ_mul] at this; omega
              have h2 : (r1 + 1) * (S * S) ≤ r2 * (S * S) := Nat.mul_le_mul_right (S * S) hr12
              rw [Nat.succ_mul, ← Nat.mul_assoc, ← Nat.mul_assoc] at h2
              have h3 : r1 * S * S + p1 * S + q1 + 1 ≤ r2 * S * S + p2 * S + q2 := by omega
              have h4 := Nat.mul_le_mul_right B h3
              rw [Nat.succ_mul] at h4; omega
            have hDisjCellCar : ∀ r1 p1 q1 r2 p2 q2, r1 ≤ S → p1 < S → q1 < S →
                krawCell S B scrBase r1 p1 q1 + B ≤ krawCar S B scrBase r2 p2 q2 := by
              intro r1 p1 q1 r2 p2 q2 hr1 hp1 hq1
              have hlt := krawCell_lt (S := S) (B := B) hr1 hp1 hq1
              unfold krawCell krawCar; omega
            have hAdd := addSubG_spec (W := W) (B := B) sub
              (krawCell S B scrBase r ps q) (krawCell S B scrBase r ps (q + 1))
              (krawCell S B scrBase (r + 1) p q) (krawCar S B scrBase r p q)
              (gR r ps q) (gR r ps (q + 1)) eq hzq
              (by unfold krawCell; omega) (by unfold krawCell; omega)
              (by unfold krawCell; omega) (by unfold krawCar; omega)
              (by unfold krawCell; omega) (by unfold krawCar; omega)
              (Or.inl (hDisjRO r ps q (r + 1) p q (Nat.lt_succ_self r) hpsS hqS hpS hqS))
              (Or.inl (hDisjRO r ps (q + 1) (r + 1) p q (Nat.lt_succ_self r) hpsS hq1S hpS hqS))
              (Or.inl (hDisjCellCar r ps q r p q (by omega) hpsS hqS))
              (Or.inl (hDisjCellCar r ps (q + 1) r p q (by omega) hpsS hq1S))
              (Or.inl (hDisjCellCar (r + 1) p q r p q (by omega) hpS hqS))
              (htabq ps hps_le q (by omega))
              (htabq ps hps_le (q + 1) (by omega))
              (hq0 q (Nat.le_refl q) hqS)
              (hqc0 q (Nat.le_refl q) hqS)
            have hval : (if sub then gR r ps q - gR r ps (q + 1) else gR r ps q + gR r ps (q + 1)) = gR (r + 1) p q := by
              rw [hgR_succ]
              dsimp [krawStep, ps, sub]
              by_cases hpr : p ≤ r
              · simp [hpr]
              · have hpeq : p = r + 1 := by omega
                have hnr : ¬(r + 1 ≤ r) := by omega
                simp [hpeq, hnr]
            have hDisjSameCell : ∀ r1 p1 q1 r2 p2 q2, p1 < S → q1 < S → p2 < S → q2 < S →
                (r1 ≠ r2 ∨ p1 ≠ p2 ∨ q1 ≠ q2) →
                ∀ j < B, ¬(krawCell S B scrBase r2 p2 q2 ≤ krawCell S B scrBase r1 p1 q1 + j ∧
                           krawCell S B scrBase r1 p1 q1 + j < krawCell S B scrBase r2 p2 q2 + B) := by
              intro r1 p1 q1 r2 p2 q2 hp1 hq1 hp2 hq2 hne j hj
              unfold krawCell
              have hidxNe : r1 * S * S + p1 * S + q1 ≠ r2 * S * S + p2 * S + q2 := by
                intro heq
                have ⟨h1, h2, h3⟩ := krawIdx_inj hp1 hq1 hp2 hq2 heq
                rcases hne with h | h | h <;> exact h (by assumption)
              rcases Nat.lt_or_gt_of_ne hidxNe with hlt | hgt
              · have := Nat.mul_le_mul_right B hlt
                rw [Nat.succ_mul] at this; omega
              · have := Nat.mul_le_mul_right B hgt
                rw [Nat.succ_mul] at this; omega
            have hDisjSameCar : ∀ r1 p1 q1 r2 p2 q2, p1 < S → q1 < S → p2 < S → q2 < S →
                (r1 ≠ r2 ∨ p1 ≠ p2 ∨ q1 ≠ q2) →
                ∀ j < 4 * B + 1, ¬(krawCar S B scrBase r2 p2 q2 ≤ krawCar S B scrBase r1 p1 q1 + j ∧
                                   krawCar S B scrBase r1 p1 q1 + j < krawCar S B scrBase r2 p2 q2 + (4 * B + 1)) := by
              intro r1 p1 q1 r2 p2 q2 hp1 hq1 hp2 hq2 hne j hj
              unfold krawCar
              have hidxNe : r1 * S * S + p1 * S + q1 ≠ r2 * S * S + p2 * S + q2 := by
                intro heq
                have ⟨h1, h2, h3⟩ := krawIdx_inj hp1 hq1 hp2 hq2 heq
                rcases hne with h | h | h <;> exact h (by assumption)
              rcases Nat.lt_or_gt_of_ne hidxNe with hlt | hgt
              · have := Nat.mul_le_mul_right (4 * B + 1) hlt
                rw [Nat.succ_mul] at this; omega
              · have := Nat.mul_le_mul_right (4 * B + 1) hgt
                rw [Nat.succ_mul] at this; omega
            rw [hcell_eq]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hAdd.2 0 (by unfold krawCell; omega) (by unfold krawCar; omega)]; exact hzq
            · intro i hni
              rw [hAdd.2 i (by unfold krawCell; omega) (by unfold krawCar; omega)]
              exact hfrq i hni
            · intro p' hp' q' hq' j hj
              rw [hAdd.2 _ (hDisjSameCell r p' q' (r + 1) p q (by omega) (by omega) hpS hqS (Or.inl (by omega)) j hj)
                (by have := hDisjCellCar r p' q' r p q (by omega) (by omega) (by omega); omega)]
              exact htabq p' hp' q' hq' j hj
            · intro p' hp' q' hq' j hj
              rw [hAdd.2 _ (hDisjSameCell (r + 1) p' q' (r + 1) p q (by omega) (by omega) hpS hqS (Or.inr (Or.inl (by omega))) j hj)
                (by have := hDisjCellCar (r + 1) p' q' r p q (by omega) (by omega) (by omega); omega)]
              exact hdoneq p' hp' q' hq' j hj
            · intro q' hq' j hj
              by_cases hqq : q' = q
              · subst hqq; rw [hAdd.1 j hj, hval]
              · rw [hAdd.2 _ (hDisjSameCell (r + 1) p q' (r + 1) p q hpS (by omega) hpS hqS (Or.inr (Or.inr hqq)) j hj)
                  (by have := hDisjCellCar (r + 1) p q' r p q (by omega) hpS (by omega); omega)]
                exact hqdone q' (by omega) j hj
            · intro q' hq' hq'S j hj
              rw [hAdd.2 _ (hDisjSameCell (r + 1) p q' (r + 1) p q hpS hq'S hpS hqS (Or.inr (Or.inr (by omega))) j hj)
                (by have := hDisjCellCar (r + 1) p q' r p q (by omega) hpS hq'S; omega)]
              exact hq0 q' (by omega) hq'S j hj
            · intro q' hq' hq'S j hj
              rw [hAdd.2 _ (by have := hDisjCellCar (r + 1) p q r p q' (by omega) hpS hqS; omega)
                (hDisjSameCar r p q' r p q hpS hq'S hpS hqS (Or.inr (Or.inr (by omega))) j hj)]
              exact hqc0 q' (by omega) hq'S j hj
            · intro p' hp' hp'S q' hq'S j hj
              rw [hAdd.2 _ (hDisjSameCell (r + 1) p' q' (r + 1) p q hp'S hq'S hpS hqS (Or.inr (Or.inl (by omega))) j hj)
                (by have := hDisjCellCar (r + 1) p' q' r p q (by omega) hp'S hq'S; omega)]
              exact hp0 p' hp' hp'S q' hq'S j hj
            · intro p' hp' hp'S q' hq'S j hj
              rw [hAdd.2 _ (by have := hDisjCellCar (r + 1) p q r p' q' (by omega) hpS hqS; omega)
                (hDisjSameCar r p' q' r p q hp'S hq'S hpS hqS (Or.inr (Or.inl (by omega))) j hj)]
              exact hpc0 p' hp' hp'S q' hq'S j hj
            · intro r' hr' hr'S p' hp'S q' hq'S j hj
              rw [hAdd.2 _ (hDisjSameCell r' p' q' (r + 1) p q hp'S hq'S hpS hqS (Or.inl (by omega)) j hj)
                (by have := hDisjCellCar r' p' q' r p q hr'S hp'S hq'S; omega)]
              exact hfutq r' hr' hr'S p' hp'S q' hq'S j hj
            · intro r' hr' hr'S p' hp'S q' hq'S j hj
              rw [hAdd.2 _ (by have := hDisjCellCar (r + 1) p q r' p' q' (by omega) hpS hqS; omega)
                (hDisjSameCar r' p' q' r p q hp'S hq'S hpS hqS (Or.inl (by omega)) j hj)]
              exact hcarfq r' hr' hr'S p' hp'S q' hq'S j hj)
        refine ⟨hQloop.1, hQloop.2.1, hQloop.2.2.1, ?_, hQloop.2.2.2.2.2.2.2.1, hQloop.2.2.2.2.2.2.2.2.1,
                hQloop.2.2.2.2.2.2.2.2.2.1, hQloop.2.2.2.2.2.2.2.2.2.2⟩
        intro p' hp' q' hq' j hj
        by_cases hpp : p' = p
        · subst hpp; exact hQloop.2.2.2.2.1 q' hq' j hj
        · exact hQloop.2.2.2.1 p' (by omega) q' hq' j hj)
    refine ⟨hPloop.1, hPloop.2.1, ?_, hPloop.2.2.2.2.2.2.1, hPloop.2.2.2.2.2.2.2⟩
    intro p hp q hq j hj
    exact hPloop.2.2.2.1 p (by omega) q (by omega) j hj)
  -- Phase 3: Copy frame len, cell (p, 0) -> dst(p)
  let e2 := runN W ((List.range len).flatMap stepR) e1
  let OutInv (t : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    (∀ p < t, ∀ j < B, ek (dstBase + p * dstStep + j) = (toTC B (krawTransform len f p)).testBit j) ∧
    (∀ i, (∀ p < t, ¬(dstBase + p * dstStep ≤ i ∧ i < dstBase + p * dstStep + B)) → ek i = e2 i)
  have hO0 : OutInv 0 e2 := ⟨hRloop.1, fun _ h => by omega, fun _ _ => rfl⟩
  have hOut := loop_inv (W := W)
    (fun p => copyRegG B (krawCell S B scrBase len p 0) (dstBase + p * dstStep))
    OutInv (len + 1) e2 hO0 (fun p ek hp ⟨hzk, hdone, hfr⟩ => by
      have hclt := krawCell_lt (S := S) (B := B) (r := len) (p := p) (q := 0) (by omega) (by omega) (by omega)
      have hks : KRAWSTRIDE S B = (S + 1) * S * S * B + S * S * S * (4 * B + 1) := rfl
      have hcp := copyRegG_spec (W := W) (B := B) (src := krawCell S B scrBase len p 0)
        (dst := dstBase + p * dstStep) ek hzk
        (by unfold krawCell; omega) (hDstW p (by omega)) (h0D p (by omega))
        (by rcases hDstScr p (by omega) with hL | hR
            · right; unfold krawCell; omega
            · left; unfold krawCell; omega)
        (fun j hj => by
          rw [hfr _ (fun p' hp' => by
            have : (p' + 1) * dstStep ≤ p * dstStep := Nat.mul_le_mul_right dstStep hp'
            rw [Nat.succ_mul] at this; omega)]
          dsimp only [e2]; rw [hRloop.2.1 _ (by rcases hDstScr p (by omega) with hL | hR <;> omega)]
          exact heDst p (by omega) j hj)
      refine ⟨?_, ?_, ?_⟩
      · rw [hcp.2 0 (by have := h0D p (by omega); omega)]; exact hzk
      · intro r hr j hj
        by_cases hrp : r = p
        · subst hrp
          rw [hcp.1 j hj, hfr _ (fun p' hp' => by
            rcases hDstScr p' (by omega) with hL | hR
            · unfold krawCell; omega
            · unfold krawCell; omega)]
          have hkt := hRloop.2.2.1 r (by omega) 0 (by omega) j hj
          simpa [krawTransform, gR, g0] using hkt
        · rw [hcp.2 _ (by
            have : (r + 1) * dstStep ≤ p * dstStep := Nat.mul_le_mul_right dstStep (by omega)
            rw [Nat.succ_mul] at this; omega)]
          exact hdone r (by omega) j hj
      · intro i hni
        rw [hcp.2 i (hni p (Nat.lt_succ_self p))]
        exact hfr i (fun p' hp' => hni p' (Nat.lt_succ_of_lt hp')))
  have hrun : runN W (kraw1DNG S B len srcBase srcStep dstBase dstStep scrBase) e =
      runN W ((List.range (len + 1)).flatMap fun p =>
        copyRegG B (krawCell S B scrBase len p 0) (dstBase + p * dstStep)) e2 := by
    unfold kraw1DNG
    rw [runN_append, runN_append]
  rw [hrun]
  refine ⟨fun p hp j hj => hOut.2.1 p (by omega) j hj, ?_⟩
  intro i hniS hniD
  rw [hOut.2.2 i (fun p hp => hniD p (by omega))]
  exact hRloop.2.1 i hniS


/-! ## 2. Oblivious Polynomial-Size Boolean Circuit Compiler (`compileSymSubspace`) -/

section SymLayout

variable {n : Nat} (c : QuantumCircuit n)

/-- Total qubits `m = n + c.ancillas`. -/
def Msym : Nat := n + c.ancillas

/-- Grid side `S = M + 1`. -/
def Ssym : Nat := Msym c + 1

/-- Gate count `L = c.gates.length`. -/
def Lsym : Nat := c.gates.length

/-- Uniform two's-complement bit-width `B = 3 * M + 2 * L + 5`. -/
def Bsym : Nat := 3 * Msym c + 2 * Lsym c + 5

/-- Carry scratch width for `addSubG`. -/
def Csym : Nat := 4 * Bsym c + 1

/-- Number of cells in one `S × S` bi-symmetric table. -/
def CELLSsym : Nat := Ssym c * Ssym c

/-- Wire width of one `S × S` table of `B`-bit registers. -/
def TBYTESsym : Nat := CELLSsym c * Bsym c

/-- Wire width of one `kraw1DNG` scratch block. -/
def KSCRsym : Nat := KRAWSTRIDE (Ssym c) (Bsym c)

/-- Wire width of per-op scratch (enough for `symAllH`, `symAllZ`, `symAllCZ`, `symAllCCZ`, `symAllX`). -/
def OPSCRsym : Nat := 2 * Ssym c * KSCRsym c + TBYTESsym c

/-- Stride between consecutive table slots `t` and `t + 1`. -/
def STEPSTRIDEsym : Nat := TBYTESsym c + OPSCRsym c

/-- Wire width of one `mulRegG` scratch block. -/
def MULSsym : Nat := MULSTRIDE (Bsym c)

/-- Wire width of one cell's accept-weight accumulation block (3 muls + 1 add). -/
def ACCCELLsym : Nat := 3 * MULSsym c + Bsym c + Csym c

/-- Wire width of one `symAccBlockNG` (for fixed `w` and `bOut`). -/
def ACCSTRIDEsym : Nat :=
  Bsym c + CELLSsym c * ACCCELLsym c + 4 * Bsym c + 4 * Csym c + 1

/-- Wire width of one complete weight-`w` simulation slice. -/
def WSTRIDEsym : Nat :=
  (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2

/-- Stage 0 base (immediately after permanent zero register `[0, B)`). -/
def HWBASEsym : Nat := Bsym c

/-- Wire index for `hw[i, w]` (`0 ≤ i ≤ n`, `0 ≤ w ≤ n`). -/
def hwWire (i w : Nat) : Nat := HWBASEsym c + i * (n + 1) + w

/-- Wire index for `¬x_i` (`0 ≤ i < n`). -/
def notXWire (i : Nat) : Nat := HWBASEsym c + (n + 1) * (n + 1) + i

/-- Wire index for `¬bOut`. -/
def notOutWire : Nat := HWBASEsym c + (n + 1) * (n + 1) + n

/-- Stage 1 base: Pascal's triangle `binom[r, k]` (`0 ≤ r ≤ M`, `0 ≤ k ≤ M`). -/
def BINBASEsym : Nat := notOutWire c + 1

/-- Wire base for `B`-bit register `binom[r, k]`. -/
def binReg (r k : Nat) : Nat := BINBASEsym c + (r * Ssym c + k) * Bsym c

/-- Wire base for carry scratch of `binom[r, k]`. -/
def binCar (r k : Nat) : Nat := BINBASEsym c + TBYTESsym c + (r * Ssym c + k) * Csym c

/-- Stage 2 base: `n + 1` weight slices `w = 0 .. n`. -/
def SIMBASEsym : Nat := BINBASEsym c + TBYTESsym c + CELLSsym c * Csym c

/-- Base wire of weight-`w` slice. -/
def wBase (w : Nat) : Nat := SIMBASEsym c + w * WSTRIDEsym c

/-- Table `t` base inside weight-`w` slice. -/
def symTabBase (w t : Nat) : Nat := wBase c w + t * STEPSTRIDEsym c

/-- Cell `(a, b)` offset inside a table. -/
def symCellOff (a b : Nat) : Nat := (a * Ssym c + b) * Bsym c

/-- Op scratch base after table `t` inside weight-`w` slice. -/
def symOpScr (w t : Nat) : Nat := symTabBase c w t + TBYTESsym c

/-- Accept-weight block base inside weight-`w` slice (`bIdx = 0` for `false`, `1` for `true`). -/
def symAccBase (w bIdx : Nat) : Nat :=
  wBase c w + (Lsym c + 1) * STEPSTRIDEsym c + bIdx * ACCSTRIDEsym c

/-- Answer bit wire inside accept-weight block `(w, bIdx)`. -/
def symAnsWire (w bIdx : Nat) : Nat :=
  symAccBase c w bIdx + Bsym c + CELLSsym c * ACCCELLsym c + 4 * Bsym c + 4 * Csym c

/-- Selector wires `selF w` and `selT w`. -/
def symSelWire (w bIdx : Nat) : Nat :=
  wBase c w + (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + bIdx

/-- Final output wire `OUT`. -/
def OUTsym : Nat := SIMBASEsym c + (n + 1) * WSTRIDEsym c

/-- Total ancilla wires `A = OUT + 1`. -/
def Asym : Nat := OUTsym c + 1

/-- Total wires `W = n + A`. -/
def Wsym : Nat := n + Asym c

/-- Wire carrying `(x.padZeros c.ancillas).get c.output`. -/
def outBitWire : Nat :=
  if c.output.val < c.ancillas then 0 else Asym c + (c.output.val - c.ancillas)

/-! ### Stage 0: Input Hamming-Weight One-Hot DP & `¬bOut` -/

def hwStageNG : List NG :=
  notG (hwWire c 0 0) ++
  ((List.range n).flatMap fun i =>
    notG (notXWire c i) ++
    copyG (Asym c + i) (notXWire c i) ++
    ((List.range (n + 1)).flatMap fun w =>
      andG (notXWire c i) (hwWire c i w) (hwWire c (i + 1) w) ++
      if 0 < w then andG (Asym c + i) (hwWire c i (w - 1)) (hwWire c (i + 1) w) else [])) ++
  notG (notOutWire c) ++
  copyG (outBitWire c) (notOutWire c)

/-! ### Stage 1: Pascal's Triangle `binom[r, k]` -/

def pascalStageNG : List NG :=
  ((List.range (Ssym c)).flatMap fun r => notG (binReg c r 0)) ++
  ((List.range (Msym c)).flatMap fun r =>
    (List.range (Msym c)).flatMap fun k =>
      addSubG (Bsym c) false
        (binReg c r k) (binReg c r (k + 1))
        (binReg c (r + 1) (k + 1)) (binCar c r k))

/-! ### Stage 2: Per-Weight Simulation & Accept-Weight Comparison -/

/-- Negate or copy cell `(a, b)` depending on `neg : Bool`. -/
def symDiagCellNG (srcBase dstBase carBase : Nat) (neg : Bool) (a b : Nat) : List NG :=
  let src := srcBase + symCellOff c a b
  let dst := dstBase + symCellOff c a b
  let car := carBase + (a * Ssym c + b) * Csym c
  if neg then addSubG (Bsym c) true 0 src dst car
  else copyRegG (Bsym c) src dst

/-- One `SymOp` step on weight-`w` table `t` → `t + 1`. -/
def symOpStageNG (w t : Nat) (op : SymOp (Msym c)) : List NG :=
  let M := Msym c
  let S := Ssym c
  let B := Bsym c
  let srcBase := symTabBase c w t
  let dstBase := symTabBase c w (t + 1)
  let scrBase := symOpScr c w t
  match op with
  | .symAllX =>
    (List.range (w + 1)).flatMap fun a =>
      (List.range (M - w + 1)).flatMap fun b =>
        copyRegG B (srcBase + symCellOff c (w - a) ((M - w) - b))
          (dstBase + symCellOff c a b)
  | .symAllZ =>
    (List.range (w + 1)).flatMap fun a =>
      (List.range (M - w + 1)).flatMap fun b =>
        symDiagCellNG c srcBase dstBase scrBase (decide ((a + b) % 2 = 1)) a b
  | .symAllCZ =>
    (List.range (w + 1)).flatMap fun a =>
      (List.range (M - w + 1)).flatMap fun b =>
        symDiagCellNG c srcBase dstBase scrBase (decide (2 ≤ (a + b) % 4)) a b
  | .symAllCCZ =>
    (List.range (w + 1)).flatMap fun a =>
      (List.range (M - w + 1)).flatMap fun b =>
        symDiagCellNG c srcBase dstBase scrBase (decide ((a + b) % 4 = 3)) a b
  | .symAllH =>
    let scrA := scrBase
    let midBase := scrBase + S * KSCRsym c
    let scrB := midBase + TBYTESsym c
    -- Pass A: 1D Krawtchouk of length w along a, for each b ≤ M - w
    ((List.range (M - w + 1)).flatMap fun b =>
      kraw1DNG S B w (srcBase + b * B) (S * B) (midBase + b * B) (S * B) (scrA + b * KSCRsym c)) ++
    -- Pass B: 1D Krawtchouk of length M - w along b, for each a ≤ w
    ((List.range (w + 1)).flatMap fun a =>
      kraw1DNG S B (M - w) (midBase + a * S * B) B (dstBase + a * S * B) B (scrB + a * KSCRsym c))

/-- Simulate all parsed ops for weight `w`. -/
def symAllOpsNG (w : Nat) : Nat → List (SymOp (Msym c)) → List NG
  | _, [] => []
  | t, op :: rest => symOpStageNG c w t op ++ symAllOpsNG w (t + 1) rest

/-- Accept-weight accumulation and `3 * acc ≥ 2^(M * H + 1)` threshold check for `(w, bOut)`. -/
def symAccBlockNG (w T H : Nat) (bOut : Bool) : List NG :=
  let M := Msym c
  let S := Ssym c
  let B := Bsym c
  let C := Csym c
  let MULS := MULSsym c
  let bIdx := if bOut then 1 else 0
  let base := symAccBase c w bIdx
  let tabBase := symTabBase c w T
  let acc0 := base
  let cellBase (idx : Nat) : Nat := base + B + idx * ACCCELLsym c
  let accAt (idx : Nat) : Nat := if idx = 0 then acc0 else cellBase (idx - 1) + 3 * MULS
  let tailBase := base + B + CELLSsym c * ACCCELLsym c
  let twoAcc := tailBase
  let threeAcc := tailBase + B
  let thresh := tailBase + 2 * B
  let diff := tailBase + 3 * B
  let car0 := tailBase + 4 * B
  let ans := symAnsWire c w bIdx
  -- Loop over all cells (a, b) with 0 ≤ a < S, 0 ≤ b < S
  ((List.range S).flatMap fun a =>
    (List.range S).flatMap fun b =>
      let idx := a * S + b
      let cb := cellBase idx
      let mul1 := cb
      let mul2 := cb + MULS
      let mul3 := cb + 2 * MULS
      let nextAcc := cb + 3 * MULS
      let addCar := nextAcc + B
      let dReg := tabBase + symCellOff c a b
      let bin1Reg :=
        if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ M - w then binReg c (w - 1) (a - 1) else 0)
        else (if a ≤ w ∧ 0 < b ∧ b ≤ M - w then binReg c w a else 0)
      let bin2Reg :=
        if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ M - w then binReg c (M - w) b else 0)
        else (if a ≤ w ∧ 0 < b ∧ b ≤ M - w then binReg c (M - w - 1) (b - 1) else 0)
      mulRegG B dReg dReg mul1 ++
      mulRegG B bin1Reg bin2Reg mul2 ++
      mulRegG B (mulOut B mul2) (mulOut B mul1) mul3 ++
      addSubG B false (accAt idx) (mulOut B mul3) nextAcc addCar) ++
  -- Threshold comparison: 3 * acc - 2^(M * H + 1) ≥ 0
  addSubG B false (accAt (CELLSsym c)) (accAt (CELLSsym c)) twoAcc car0 ++
  addSubG B false twoAcc (accAt (CELLSsym c)) threeAcc (car0 + C) ++
  (if M * H + 1 < B then notG (thresh + (M * H + 1)) else []) ++
  addSubG B true threeAcc thresh diff (car0 + 2 * C) ++
  notG ans ++
  copyG (diff + (B - 1)) ans

/-- Complete simulation + accept + mux gates for weight `w`. -/
def symWeightBlockNG (w : Nat) (ops : List (SymOp (Msym c))) : List NG :=
  let T := ops.length
  let H := opsHCount ops
  notG (symTabBase c w 0 + symCellOff c w 0) ++
  symAllOpsNG c w 0 ops ++
  symAccBlockNG c w T H false ++
  symAccBlockNG c w T H true ++
  andG (notOutWire c) (symAnsWire c w 0) (symSelWire c w 0) ++
  andG (outBitWire c) (symAnsWire c w 1) (symSelWire c w 1) ++
  andG (hwWire c n w) (symSelWire c w 0) (OUTsym c) ++
  andG (hwWire c n w) (symSelWire c w 1) (OUTsym c)

/-- Complete NG gate list for `compileSymSubspace c`. -/
def compileSymSubspaceNG : List NG :=
  let ops := parseSymOps c.gates
  hwStageNG c ++
  pascalStageNG c ++
  ((List.range (n + 1)).flatMap fun w => symWeightBlockNG c w ops)

/-- Oblivious polynomial-size classical Boolean circuit simulating `c` via exact
    permutation-invariant Dicke-subspace evolution. -/
def compileSymSubspace : ClassicalCircuit n where
  ancillas := Asym c
  gates := (compileSymSubspaceNG c).filterMap (NG.toCG (Wsym c))
  output := ⟨OUTsym c, by unfold Asym; omega⟩

end SymLayout


/-! ## 2b. Exact Correctness & Polynomial-Size Proofs for `compileSymSubspace` -/

section SymCorrectness

private theorem choose2_mod2 (k : Nat) :
    choose2 k % 2 = if 2 ≤ k % 4 then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [choose2]
    have h4 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
    have h2 : (choose2 k + k) % 2 = (choose2 k % 2 + k % 2) % 2 := by omega
    rw [h2, ih, h4]
    have hk4 : k % 4 < 4 := Nat.mod_lt k (by decide)
    have hk2 : k % 2 = (k % 4) % 2 := by omega
    rw [hk2]
    by_cases h0 : k % 4 = 0
    · simp [h0]
    · by_cases h1 : k % 4 = 1
      · simp [h1]
      · by_cases h2' : k % 4 = 2
        · simp [h2']
        · have h3 : k % 4 = 3 := by omega
          simp [h3]

private theorem choose2_parity (k : Nat) :
    signInt (choose2 k) = if 2 ≤ k % 4 then -1 else 1 := by
  unfold signInt
  rw [choose2_mod2]
  by_cases h : 2 ≤ k % 4 <;> simp [h]

private theorem choose3_mod2 (k : Nat) :
    choose3 k % 2 = if k % 4 = 3 then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [choose3]
    have h4 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
    have h2 : (choose3 k + choose2 k) % 2 = (choose3 k % 2 + choose2 k % 2) % 2 := by omega
    rw [h2, ih, choose2_mod2, h4]
    have hk4 : k % 4 < 4 := Nat.mod_lt k (by decide)
    by_cases h0 : k % 4 = 0
    · simp [h0]
    · by_cases h1 : k % 4 = 1
      · simp [h1]
      · by_cases h2' : k % 4 = 2
        · simp [h2']
        · have h3 : k % 4 = 3 := by omega
          simp [h3]

private theorem choose3_parity (k : Nat) :
    signInt (choose3 k) = if k % 4 = 3 then -1 else 1 := by
  unfold signInt
  rw [choose3_mod2]
  by_cases h : k % 4 = 3 <;> simp [h]

private theorem toTC_signBit {B : Nat} (hB : 1 ≤ B) (v : Int) (hv : v.natAbs < 2 ^ (B - 1)) :
    (toTC B v).testBit (B - 1) = decide (v < 0) := by
  have hpow : 2 ^ B = 2 ^ (B - 1) * 2 := by
    have : B = (B - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
  have hpos : (0 : Int) < ((2 ^ B : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  have htb : ∀ x : Nat, x < 2 ^ B → x.testBit (B - 1) = decide (2 ^ (B - 1) ≤ x) := by
    intro x hx
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hdiv : x / 2 ^ (B - 1) < 2 := by
      have : x < 2 ^ (B - 1) * 2 := by omega
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    by_cases hge : 2 ^ (B - 1) ≤ x
    · have h1 : x / 2 ^ (B - 1) = 1 := by
        have : 1 ≤ x / 2 ^ (B - 1) := Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)) |>.mpr (by omega)
        omega
      simp [hge, h1]
    · have h0 : x / 2 ^ (B - 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hge, h0]
  rw [htb _ (toTC_lt B v)]
  unfold toTC
  by_cases hneg : v < 0
  · have hmod : v % ((2 ^ B : Nat) : Int) = ((2 ^ B : Nat) : Int) + v := by
      have h1 : 0 ≤ ((2 ^ B : Nat) : Int) + v := by omega
      have h2 : ((2 ^ B : Nat) : Int) + v < ((2 ^ B : Nat) : Int) := by omega
      have h3 : v = (-1) * ((2 ^ B : Nat) : Int) + (((2 ^ B : Nat) : Int) + v) := by omega
      conv => lhs; rw [h3]
      rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt h1 h2]
    rw [hmod]
    have hge : 2 ^ (B - 1) ≤ (((2 ^ B : Nat) : Int) + v).toNat := by omega
    simpa [hneg] using hge
  · have h0 : 0 ≤ v := by omega
    have hlt : v < ((2 ^ B : Nat) : Int) := by omega
    rw [Int.emod_eq_of_lt h0 hlt]
    have hlt2 : v.toNat < 2 ^ (B - 1) := by omega
    have hnge : ¬(2 ^ (B - 1) ≤ v.toNat) := by omega
    simp [hneg, hnge]

private theorem m_mul_opsHCount_parseSymOpsFuel_le (m fuel : Nat) (gs : List (QGate m)) :
    m * SymSubspaceCore.opsHCount (parseSymOpsFuel m fuel gs) ≤ gs.length + m := by
  induction fuel generalizing gs with
  | zero => simp [parseSymOpsFuel, SymSubspaceCore.opsHCount]
  | succ fuel ih =>
    cases gs with
    | nil => simp [parseSymOpsFuel, SymSubspaceCore.opsHCount]
    | cons g1 r1 =>
      cases g1 with
      | x t1 =>
        simp only [parseSymOpsFuel]
        by_cases hm : 2 ≤ m
        · simp only [hm, ↓reduceIte, SymSubspaceCore.opsHCount]
          have h := ih ((QGate.x t1 :: r1).drop m)
          rw [List.length_drop] at h; omega
        · simp [hm, SymSubspaceCore.opsHCount]
      | cnot _ _ _ => simp [parseSymOpsFuel, SymSubspaceCore.opsHCount]
      | toffoli _ _ _ _ _ => simp [parseSymOpsFuel, SymSubspaceCore.opsHCount]
      | h t1 =>
        cases r1 with
        | nil =>
          simp only [parseSymOpsFuel]
          by_cases hm : 2 ≤ m
          · simp only [hm, ↓reduceIte, SymSubspaceCore.opsHCount]
            have hnil : ([QGate.h t1]).drop m = [] := List.drop_eq_nil_of_le (by simp; omega)
            rw [hnil]
            have hz : SymSubspaceCore.opsHCount (parseSymOpsFuel m fuel []) = 0 := by
              cases fuel <;> simp [parseSymOpsFuel, SymSubspaceCore.opsHCount]
            rw [hz]; simp
          · simp [hm, SymSubspaceCore.opsHCount]
        | cons g2 r2 =>
          cases g2 with
          | x t2 =>
            simp only [parseSymOpsFuel]
            by_cases hm : 2 ≤ m
            · simp only [hm, ↓reduceIte, SymSubspaceCore.opsHCount]
              have h := ih ((QGate.h t1 :: QGate.x t2 :: r2).drop (3 * m))
              rw [List.length_drop] at h; omega
            · simp [hm, SymSubspaceCore.opsHCount]
          | cnot c2 t2 hct =>
            simp only [parseSymOpsFuel]
            by_cases hm : 2 ≤ m
            · simp only [hm, ↓reduceIte, SymSubspaceCore.opsHCount]
              have h := ih ((QGate.h t1 :: QGate.cnot c2 t2 hct :: r2).drop (3 * choose2 m))
              rw [List.length_drop] at h; omega
            · simp [hm, SymSubspaceCore.opsHCount]
          | toffoli c1 c2 t2 h1 h2 =>
            simp only [parseSymOpsFuel]
            by_cases hm : 3 ≤ m
            · simp only [hm, ↓reduceIte, SymSubspaceCore.opsHCount]
              have h := ih ((QGate.h t1 :: QGate.toffoli c1 c2 t2 h1 h2 :: r2).drop (3 * choose3 m))
              rw [List.length_drop] at h; omega
            · simp [hm, SymSubspaceCore.opsHCount]
          | h t2 =>
            simp only [parseSymOpsFuel]
            by_cases hm : 2 ≤ m
            · simp only [hm, ↓reduceIte, SymSubspaceCore.opsHCount, Nat.mul_add, Nat.mul_one]
              have h := ih ((QGate.h t1 :: QGate.h t2 :: r2).drop m)
              rw [List.length_drop] at h
              by_cases hlen : m ≤ (QGate.h t1 :: QGate.h t2 :: r2).length
              · omega
              · have hnil : (QGate.h t1 :: QGate.h t2 :: r2).drop m = [] :=
                  List.drop_eq_nil_of_le (by omega)
                rw [hnil] at h ⊢
                have hz : SymSubspaceCore.opsHCount (parseSymOpsFuel m fuel []) = 0 := by
                  cases fuel <;> simp [parseSymOpsFuel, SymSubspaceCore.opsHCount]
                rw [hz]; simp
            · simp [hm, SymSubspaceCore.opsHCount]

private theorem m_mul_opsHCount_parseSymOps_le {m : Nat} (gs : List (QGate m)) :
    m * SymSubspaceCore.opsHCount (parseSymOps gs) ≤ gs.length + m :=
  m_mul_opsHCount_parseSymOpsFuel_le m gs.length gs

private theorem hammingWeight_prefix {n : Nat} (x : Bits n) :
    let prefHW (k : Nat) : Nat := ((List.range k).filter fun i =>
      if h : i < n then x.get ⟨i, h⟩ else false).length
    prefHW 0 = 0 ∧
    (∀ k (hk : k < n), prefHW (k + 1) = prefHW k + if x.get ⟨k, hk⟩ then 1 else 0) ∧
    prefHW n = hammingWeight x := by
  dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · intro k hk
    rw [List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil, hk, ↓reduceDIte]
    cases x.get ⟨k, hk⟩ <;> rfl
  · induction x with
    | nil => rfl
    | @cons m b rest ih =>
      unfold hammingWeight
      have hsplit : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
        rw [List.range_succ_eq_map]
      rw [hsplit, List.filter_cons]
      have hmap : ((List.range m).map (· + 1)).filter
          (fun i => if h : i < m + 1 then (Bits.cons b rest).get ⟨i, h⟩ else false) =
          ((List.range m).filter (fun i => if h : i < m then rest.get ⟨i, h⟩ else false)).map (· + 1) := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro i hi
        rw [List.mem_range] at hi
        have h1 : i + 1 < m + 1 := by omega
        simp [hi, h1, Bits.get]
      cases b
      · simp only [Nat.zero_lt_succ, ↓reduceDIte, Bits.get, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [hmap, List.length_map, ih]
      · simp only [Nat.zero_lt_succ, ↓reduceDIte, Bits.get, ↓reduceIte]
        rw [List.length_cons, hmap, List.length_map, ih]; omega

private theorem hammingWeight_padZeros {n anc : Nat} (x : Bits n) :
    hammingWeight (x.padZeros anc) = hammingWeight x := by
  induction anc with
  | zero => rfl
  | succ a ih => simpa [Bits.padZeros, hammingWeight] using ih

private theorem padZeros_get_sym {n anc : Nat} (x : Bits n) (out : Fin (n + anc)) :
    (x.padZeros anc).get out =
      if h : out.val < anc then false else x.get ⟨out.val - anc, by omega⟩ := by
  induction anc with
  | zero =>
    simp only [Bits.padZeros, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]; rfl
  | succ a ih =>
    rcases out with ⟨v, hv⟩
    cases v with
    | zero =>
      simp only [Bits.padZeros, Bits.get, Nat.zero_lt_succ, ↓reduceDIte]
    | succ v' =>
      simp only [Bits.padZeros, Bits.get]
      have h1 := ih ⟨v', by omega⟩
      by_cases hlt : v' < a
      · have hlt' : v' + 1 < a + 1 := by omega
        simp only [hlt, ↓reduceDIte] at h1
        simp only [hlt', ↓reduceDIte]; exact h1
      · have hlt' : ¬(v' + 1 < a + 1) := by omega
        simp only [hlt, ↓reduceDIte] at h1
        simp only [hlt', ↓reduceDIte]
        have hsub : v' + 1 - (a + 1) = v' - a := by omega
        simpa [hsub] using h1

private theorem symCellOff_lt_TBYTES {n : Nat} (c : QuantumCircuit n) {a b : Nat}
    (ha : a < Ssym c) (hb : b < Ssym c) :
    symCellOff c a b + Bsym c ≤ TBYTESsym c := by
  unfold symCellOff TBYTESsym CELLSsym
  have h1 : a * Ssym c + b + 1 ≤ Ssym c * Ssym c := by
    have : (a + 1) * Ssym c ≤ Ssym c * Ssym c := Nat.mul_le_mul_right (Ssym c) ha
    rw [Nat.succ_mul] at this; omega
  have h2 := Nat.mul_le_mul_right (Bsym c) h1
  rw [Nat.succ_mul] at h2; exact h2

private theorem symCellOff_disj {n : Nat} (c : QuantumCircuit n) {a1 b1 a2 b2 : Nat}
    (hb1 : b1 < Ssym c) (hb2 : b2 < Ssym c) (hne : a1 ≠ a2 ∨ b1 ≠ b2) :
    symCellOff c a1 b1 + Bsym c ≤ symCellOff c a2 b2 ∨
    symCellOff c a2 b2 + Bsym c ≤ symCellOff c a1 b1 := by
  unfold symCellOff
  have hidx : a1 * Ssym c + b1 ≠ a2 * Ssym c + b2 := by
    intro heq
    by_cases ha : a1 = a2
    · subst ha; rcases hne with h | h; exact h rfl; exact h (by omega)
    · rcases Nat.lt_or_gt_of_ne ha with hlt | hgt
      · have : (a1 + 1) * Ssym c ≤ a2 * Ssym c := Nat.mul_le_mul_right (Ssym c) hlt
        rw [Nat.succ_mul] at this; omega
      · have : (a2 + 1) * Ssym c ≤ a1 * Ssym c := Nat.mul_le_mul_right (Ssym c) hgt
        rw [Nat.succ_mul] at this; omega
  rcases Nat.lt_or_gt_of_ne hidx with hlt | hgt
  · left; have := Nat.mul_le_mul_right (Bsym c) hlt; rw [Nat.succ_mul] at this; exact this
  · right; have := Nat.mul_le_mul_right (Bsym c) hgt; rw [Nat.succ_mul] at this; exact this

private theorem symLayout_order {n : Nat} (c : QuantumCircuit n) :
    0 < Bsym c ∧
    Bsym c = HWBASEsym c ∧
    HWBASEsym c + (n + 1) * (n + 1) + n + 1 = BINBASEsym c ∧
    BINBASEsym c + TBYTESsym c + CELLSsym c * Csym c = SIMBASEsym c ∧
    SIMBASEsym c + (n + 1) * WSTRIDEsym c = OUTsym c ∧
    OUTsym c + 1 = Asym c ∧
    n + Asym c = Wsym c := by
  refine ⟨by unfold Bsym; omega, rfl, ?_, rfl, rfl, rfl, rfl⟩
  unfold BINBASEsym notOutWire; omega

/-! ### Stage 0 Spec: `hwStageNG_spec` -/

theorem hwStageNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n) (e : Env)
    (hz : e 0 = false)
    (heIn : ∀ i (hi : i < n), e (Asym c + i) = x.get ⟨i, hi⟩)
    (heHW : ∀ i, HWBASEsym c ≤ i → i < BINBASEsym c → e i = false) :
    let e' := runN (Wsym c) (hwStageNG c) e
    e' 0 = false ∧
    (∀ w ≤ n, e' (hwWire c n w) = decide (hammingWeight x = w)) ∧
    e' (notOutWire c) = !((x.padZeros c.ancillas).get c.output) ∧
    (∀ i, ¬(HWBASEsym c ≤ i ∧ i < BINBASEsym c) → e' i = e i) := by
  have hord := symLayout_order c
  let prefHW (k : Nat) : Nat := ((List.range k).filter fun i =>
    if h : i < n then x.get ⟨i, h⟩ else false).length
  have hpref0 : prefHW 0 = 0 := (hammingWeight_prefix x).1
  have hprefS : ∀ k (hk : k < n), prefHW (k + 1) = prefHW k + if x.get ⟨k, hk⟩ then 1 else 0 := (hammingWeight_prefix x).2.1
  have hprefN : prefHW n = hammingWeight x := (hammingWeight_prefix x).2.2
  -- Step 1: notG (hwWire c 0 0)
  have h00_lt : hwWire c 0 0 < BINBASEsym c := by
    unfold hwWire BINBASEsym notOutWire
    have : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
    omega
  have h00_ge : HWBASEsym c ≤ hwWire c 0 0 := by unfold hwWire; omega
  let e0 := runN (Wsym c) (notG (hwWire c 0 0)) e
  have h00_W : hwWire c 0 0 < Wsym c := by omega
  have he0_run : ∀ i, e0 i = if i = hwWire c 0 0 then !e (hwWire c 0 0) else e i := fun i =>
    notG_run (W := Wsym c) e hz h00_W (by omega) i
  -- Step 2: loop i = 0 .. n - 1
  let stepI (i : Nat) : List NG :=
    notG (notXWire c i) ++
    copyG (Asym c + i) (notXWire c i) ++
    ((List.range (n + 1)).flatMap fun w =>
      andG (notXWire c i) (hwWire c i w) (hwWire c (i + 1) w) ++
      if 0 < w then andG (Asym c + i) (hwWire c i (w - 1)) (hwWire c (i + 1) w) else [])
  let IInv (k : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    (∀ i, ¬(HWBASEsym c ≤ i ∧ i < BINBASEsym c) → ek i = e i) ∧
    (∀ w ≤ n, ek (hwWire c k w) = decide (prefHW k = w)) ∧
    (∀ j, k < j → j ≤ n → ∀ w ≤ n, ek (hwWire c j w) = false) ∧
    (∀ j, k ≤ j → j < n → ek (notXWire c j) = false) ∧
    ek (notOutWire c) = false
  have hI0 : IInv 0 e0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [he0_run 0, ite_eq_right (by omega)]; exact hz
    · intro i hni; rw [he0_run i, ite_eq_right (by omega)]
    · intro w hw
      rw [he0_run (hwWire c 0 w)]
      by_cases hw0 : w = 0
      · subst hw0
        rw [ite_eq_left rfl, heHW _ h00_ge h00_lt, hpref0]; rfl
      · rw [ite_eq_right (by unfold hwWire; omega)]
        have hlt : hwWire c 0 w < BINBASEsym c := by
          unfold hwWire BINBASEsym notOutWire
          have : 1 * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos n)
          omega
        rw [heHW _ (by unfold hwWire; omega) hlt, hpref0]
        have : ¬(0 = w) := by omega
        simp [this]
    · intro j hj hjn w hw
      rw [he0_run (hwWire c j w), ite_eq_right (by
        unfold hwWire
        have : 1 * (n + 1) ≤ j * (n + 1) := Nat.mul_le_mul_right _ hj
        omega)]
      have hlt : hwWire c j w < BINBASEsym c := by
        unfold hwWire BINBASEsym notOutWire
        have : (j + 1) * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      exact heHW _ (by unfold hwWire; omega) hlt
    · intro j _ hjn
      rw [he0_run (notXWire c j), ite_eq_right (by
        unfold notXWire hwWire
        have : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
        omega)]
      exact heHW _ (by unfold notXWire; omega) (by unfold notXWire BINBASEsym notOutWire; omega)
    · rw [he0_run (notOutWire c), ite_eq_right (by
        unfold notOutWire hwWire
        have : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
        omega)]
      exact heHW _ (by unfold notOutWire; omega) (by unfold BINBASEsym; omega)
  have hIloop := loop_inv (W := Wsym c) stepI IInv n e0 hI0 (fun i ek hi ⟨hzk, hfr, hcur, hfut, hnx, hno⟩ => by
    have hnx_lt : notXWire c i < BINBASEsym c := by unfold notXWire BINBASEsym notOutWire; omega
    have hnx_ge : HWBASEsym c ≤ notXWire c i := by unfold notXWire; omega
    have hxi : ek (Asym c + i) = x.get ⟨i, hi⟩ := by
      rw [hfr (Asym c + i) (by omega)]; exact heIn i hi
    -- Sub-step A: notXWire c i := !x[i]
    let ea := runN (Wsym c) (notG (notXWire c i) ++ copyG (Asym c + i) (notXWire c i)) ek
    have hea : ∀ u, ea u = if u = notXWire c i then !(x.get ⟨i, hi⟩) else ek u := by
      intro u
      dsimp only [ea]
      rw [runN_append, copyG_run _ (by rw [notG_run ek hzk (by omega) (by omega) 0, ite_eq_right (by omega)]; exact hzk)
        (by omega) (by omega) (by omega) (by omega) u]
      by_cases hu : u = notXWire c i
      · subst hu
        rw [ite_eq_left rfl, notG_run ek hzk (by omega) (by omega) (notXWire c i), ite_eq_left rfl,
            notG_run ek hzk (by omega) (by omega) (Asym c + i), ite_eq_right (by omega),
            hnx i (Nat.le_refl i) hi, hxi]
        cases x.get ⟨i, hi⟩ <;> simp
      · rw [ite_eq_right hu, ite_eq_right hu, notG_run ek hzk (by omega) (by omega) u, ite_eq_right hu]
    -- Sub-step B: loop w = 0 .. n
    let stepW (w : Nat) : List NG :=
      andG (notXWire c i) (hwWire c i w) (hwWire c (i + 1) w) ++
      if 0 < w then andG (Asym c + i) (hwWire c i (w - 1)) (hwWire c (i + 1) w) else []
    let WInv (t : Nat) (ew : Env) : Prop :=
      ew 0 = false ∧
      (∀ u, ¬(HWBASEsym c ≤ u ∧ u < BINBASEsym c) → ew u = e u) ∧
      ew (notXWire c i) = !(x.get ⟨i, hi⟩) ∧
      (∀ w ≤ n, ew (hwWire c i w) = decide (prefHW i = w)) ∧
      (∀ w < t, ew (hwWire c (i + 1) w) = decide (prefHW (i + 1) = w)) ∧
      (∀ w, t ≤ w → w ≤ n → ew (hwWire c (i + 1) w) = false) ∧
      (∀ j, i + 1 < j → j ≤ n → ∀ w ≤ n, ew (hwWire c j w) = false) ∧
      (∀ j, i < j → j < n → ew (notXWire c j) = false) ∧
      ew (notOutWire c) = false
    have hW0 : WInv 0 ea := by
      have hhw_ne_nx : ∀ j ≤ n, ∀ w ≤ n, hwWire c j w ≠ notXWire c i := by
        intro j hj w hw
        unfold hwWire notXWire
        have : (j + 1) * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      refine ⟨by rw [hea 0, ite_eq_right (by omega)]; exact hzk,
              fun u hnu => by rw [hea u, ite_eq_right (by omega)]; exact hfr u hnu,
              by rw [hea (notXWire c i), ite_eq_left rfl],
              fun w hw => by rw [hea _, ite_eq_right (hhw_ne_nx i (by omega) w hw)]; exact hcur w hw,
              fun _ h => by omega,
              fun w _ hw => by rw [hea _, ite_eq_right (hhw_ne_nx (i + 1) (by omega) w hw)]; exact hfut (i + 1) (Nat.lt_succ_self i) (by omega) w hw,
              fun j hj hjn w hw => by rw [hea _, ite_eq_right (hhw_ne_nx j hjn w hw)]; exact hfut j (by omega) hjn w hw,
              fun j hj hjn => by rw [hea _, ite_eq_right (by unfold notXWire; omega)]; exact hnx j (by omega) hjn,
              by rw [hea _, ite_eq_right (by unfold notOutWire notXWire; omega)]; exact hno⟩
    have hWloop := loop_inv (W := Wsym c) stepW WInv (n + 1) ea hW0
      (fun w ew hw ⟨hzw, hfrw, hnxi, hcurw, hwdone, hw0, hfutw, hnxw, hnow⟩ => by
        have hhw_lt : ∀ j ≤ n, ∀ u ≤ n, hwWire c j u < BINBASEsym c := by
          intro j hj u hu
          unfold hwWire BINBASEsym notOutWire
          have : (j + 1) * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega
        have hhw_ne : ∀ j1 u1 j2 u2, u1 ≤ n → u2 ≤ n → (j1 ≠ j2 ∨ u1 ≠ u2) →
            hwWire c j1 u1 ≠ hwWire c j2 u2 := by
          intro j1 u1 j2 u2 hu1 hu2 hne heq
          unfold hwWire at heq
          by_cases hj : j1 = j2
          · subst hj; rcases hne with h | h; exact h rfl; exact h (by omega)
          · rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
            · have : (j1 + 1) * (n + 1) ≤ j2 * (n + 1) := Nat.mul_le_mul_right _ hlt
              rw [Nat.succ_mul] at this; omega
            · have : (j2 + 1) * (n + 1) ≤ j1 * (n + 1) := Nat.mul_le_mul_right _ hgt
              rw [Nat.succ_mul] at this; omega
        have ht_lt : hwWire c (i + 1) w < BINBASEsym c := hhw_lt (i + 1) (by omega) w (by omega)
        have ht_ge : HWBASEsym c ≤ hwWire c (i + 1) w := by unfold hwWire; omega
        have hne_nx : notXWire c i ≠ hwWire c (i + 1) w := by
          unfold notXWire hwWire
          have : (i + 2) * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega
        have hne_iw : hwWire c i w ≠ hwWire c (i + 1) w :=
          hhw_ne i w (i + 1) w (by omega) (by omega) (Or.inl (by omega))
        have hstep_run : ∀ u, runN (Wsym c) (stepW w) ew u =
            if u = hwWire c (i + 1) w then decide (prefHW (i + 1) = w) else ew u := by
          intro u
          dsimp only [stepW]
          rw [runN_append]
          let e1 := runN (Wsym c) (andG (notXWire c i) (hwWire c i w) (hwWire c (i + 1) w)) ew
          have he1 : ∀ v, e1 v = if v = hwWire c (i + 1) w then
              (!(x.get ⟨i, hi⟩) && decide (prefHW i = w)) else ew v := by
            intro v; dsimp only [e1]
            rw [andG_run ew hzw (by omega) (by have := hhw_lt i (by omega) w (by omega); omega)
              (by omega) hne_nx hne_iw (by omega) v]
            by_cases hv : v = hwWire c (i + 1) w
            · subst hv; rw [ite_eq_left rfl, ite_eq_left rfl, hw0 w (Nat.le_refl w) (by omega), hnxi, hcurw w (by omega), Bool.false_xor]
            · rw [ite_eq_right hv, ite_eq_right hv]
          by_cases hwpos : 0 < w
          · simp only [hwpos, ↓reduceIte]
            have hne_iw1 : hwWire c i (w - 1) ≠ hwWire c (i + 1) w :=
              hhw_ne i (w - 1) (i + 1) w (by omega) (by omega) (Or.inl (by omega))
            have hxiw : e1 (Asym c + i) = x.get ⟨i, hi⟩ := by
              rw [he1 (Asym c + i), ite_eq_right (by omega), hfrw _ (by omega)]; exact heIn i hi
            rw [andG_run e1 (by rw [he1 0, ite_eq_right (by omega)]; exact hzw)
              (by omega) (by have := hhw_lt i (by omega) (w - 1) (by omega); omega)
              (by omega) (by omega) hne_iw1 (by omega) u]
            by_cases hu : u = hwWire c (i + 1) w
            · subst hu
              rw [ite_eq_left rfl, ite_eq_left rfl, he1 (hwWire c (i + 1) w), ite_eq_left rfl,
                  hxiw, he1 (hwWire c i (w - 1)), ite_eq_right hne_iw1, hcurw (w - 1) (by omega),
                  hprefS i hi]
              cases x.get ⟨i, hi⟩
              · simp
              · simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_xor, ↓reduceIte]
                have hiff : (prefHW i = w - 1) ↔ (prefHW i + 1 = w) := by omega
                by_cases h : prefHW i = w - 1
                · have h1 : prefHW i + 1 = w := hiff.mp h
                  rw [decide_eq_true h, decide_eq_true h1]
                · have h1 : ¬(prefHW i + 1 = w) := fun hc => h (hiff.mpr hc)
                  rw [decide_eq_false h, decide_eq_false h1]
            · rw [ite_eq_right hu, ite_eq_right hu, he1 u, ite_eq_right hu]
          · simp only [hwpos, ↓reduceIte, runN_nil]
            change e1 u = _; rw [he1 u]
            by_cases hu : u = hwWire c (i + 1) w
            · subst hu
              rw [ite_eq_left rfl, ite_eq_left rfl, hprefS i hi]
              have hw0' : w = 0 := by omega
              subst hw0'
              cases x.get ⟨i, hi⟩ <;> simp
            · rw [ite_eq_right hu, ite_eq_right hu]
        refine ⟨by rw [hstep_run 0, ite_eq_right (by omega)]; exact hzw,
                fun u hnu => by rw [hstep_run u, ite_eq_right (by omega)]; exact hfrw u hnu,
                by rw [hstep_run _, ite_eq_right hne_nx]; exact hnxi,
                fun u hu => by rw [hstep_run _, ite_eq_right (hhw_ne i u (i + 1) w hu (by omega) (Or.inl (by omega)))]; exact hcurw u hu,
                fun u hu => by
                  rw [hstep_run _]
                  by_cases huw : u = w
                  · subst huw; rw [ite_eq_left rfl]
                  · rw [ite_eq_right (hhw_ne (i + 1) u (i + 1) w (by omega) (by omega) (Or.inr huw))]; exact hwdone u (by omega),
                fun u hu hun => by
                  rw [hstep_run _, ite_eq_right (hhw_ne (i + 1) u (i + 1) w hun (by omega) (Or.inr (by omega)))]; exact hw0 u (by omega) hun,
                fun j hj hjn u hu => by
                  rw [hstep_run _, ite_eq_right (hhw_ne j u (i + 1) w hu (by omega) (Or.inl (by omega)))]; exact hfutw j hj hjn u hu,
                fun j hj hjn => by
                  rw [hstep_run _, ite_eq_right (by
                    unfold notXWire hwWire
                    have : (i + 2) * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.succ_mul] at this; omega)]; exact hnxw j hj hjn,
                by rw [hstep_run _, ite_eq_right (by
                    unfold notOutWire hwWire
                    have : (i + 2) * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.succ_mul] at this; omega)]; exact hnow⟩)
    have hrunI : runN (Wsym c) (stepI i) ek = runN (Wsym c) ((List.range (n + 1)).flatMap stepW) ea := by
      dsimp only [stepI, ea]; rw [runN_append, runN_append]
    rw [hrunI]
    exact ⟨hWloop.1, hWloop.2.1, fun w hw => hWloop.2.2.2.2.1 w (by omega),
           hWloop.2.2.2.2.2.2.1, fun j hj hjn => hWloop.2.2.2.2.2.2.2.1 j (by omega) hjn,
           hWloop.2.2.2.2.2.2.2.2⟩)
  -- Step 3: notOutWire c := !bOut
  let e1 := runN (Wsym c) ((List.range n).flatMap stepI) e0
  have hno_ge : HWBASEsym c ≤ notOutWire c := by unfold notOutWire; omega
  have hno_lt : notOutWire c < BINBASEsym c := by unfold BINBASEsym; omega
  have hob_lt : outBitWire c < Wsym c := by
    unfold outBitWire
    by_cases h : c.output.val < c.ancillas
    · simp [h]; omega
    · simp [h]; have := c.output.isLt; omega
  have hob_ne : outBitWire c ≠ notOutWire c := by
    unfold outBitWire
    by_cases h : c.output.val < c.ancillas
    · simp [h]; omega
    · simp [h]; omega
  have hob_val : e1 (outBitWire c) = (x.padZeros c.ancillas).get c.output := by
    rw [padZeros_get_sym]
    unfold outBitWire
    by_cases h : c.output.val < c.ancillas
    · simp only [h, ↓reduceIte, ↓reduceDIte]; exact hIloop.1
    · simp only [h, ↓reduceIte, ↓reduceDIte]
      dsimp only [e1]; rw [hIloop.2.1 _ (by omega)]
      have hlt : c.output.val - c.ancillas < n := by have := c.output.isLt; omega
      exact heIn _ hlt
  have hrun : runN (Wsym c) (hwStageNG c) e =
      runN (Wsym c) (notG (notOutWire c) ++ copyG (outBitWire c) (notOutWire c)) e1 := by
    unfold hwStageNG
    rw [runN_append, runN_append, runN_append]
    rfl
  have hfin : ∀ u, runN (Wsym c) (notG (notOutWire c) ++ copyG (outBitWire c) (notOutWire c)) e1 u =
      if u = notOutWire c then !((x.padZeros c.ancillas).get c.output) else e1 u := by
    intro u
    rw [runN_append, copyG_run _ (by rw [notG_run e1 hIloop.1 (by omega) (by omega) 0, ite_eq_right (by omega)]; exact hIloop.1)
      hob_lt (by omega) hob_ne (by omega) u]
    by_cases hu : u = notOutWire c
    · subst hu
      rw [ite_eq_left rfl, notG_run e1 hIloop.1 (by omega) (by omega) (notOutWire c), ite_eq_left rfl,
          notG_run e1 hIloop.1 (by omega) (by omega) (outBitWire c), ite_eq_right hob_ne,
          show e1 (notOutWire c) = false from hIloop.2.2.2.2.2, hob_val]
      cases (x.padZeros c.ancillas).get c.output <;> simp
    · rw [ite_eq_right hu, ite_eq_right hu, notG_run e1 hIloop.1 (by omega) (by omega) u, ite_eq_right hu]
  rw [hrun]
  refine ⟨by rw [hfin 0, ite_eq_right (by omega)]; exact hIloop.1, ?_, ?_, ?_⟩
  · intro w hw
    rw [hfin (hwWire c n w), ite_eq_right (by
      unfold hwWire notOutWire
      have : (n + 1) * (n + 1) = n * (n + 1) + (n + 1) := by rw [Nat.succ_mul]
      omega)]
    dsimp only [e1]; rw [hIloop.2.2.1 w hw, hprefN]
  · rw [hfin (notOutWire c), ite_eq_left rfl]
  · intro i hni
    rw [hfin i, ite_eq_right (by omega)]
    exact hIloop.2.1 i hni

/-! ### Stage 1 Spec: `pascalStageNG_spec` -/

theorem pascalStageNG_spec {n : Nat} (c : QuantumCircuit n) (e : Env)
    (hz : e 0 = false)
    (heBin : ∀ i, BINBASEsym c ≤ i → i < SIMBASEsym c → e i = false) :
    let e' := runN (Wsym c) (pascalStageNG c) e
    e' 0 = false ∧
    (∀ r < Ssym c, ∀ k < Ssym c, ∀ j < Bsym c,
      e' (binReg c r k + j) = (toTC (Bsym c) (binom r k : Int)).testBit j) ∧
    (∀ i, ¬(BINBASEsym c ≤ i ∧ i < SIMBASEsym c) → e' i = e i) := by
  have hord := symLayout_order c
  have hB1 : 1 ≤ Bsym c := by omega
  have hBinLt : ∀ r < Ssym c, ∀ k < Ssym c, binReg c r k + Bsym c ≤ BINBASEsym c + TBYTESsym c := by
    intro r hr k hk
    have := symCellOff_lt_TBYTES c hr hk
    unfold binReg symCellOff at *; omega
  have hCarLt : ∀ r < Ssym c, ∀ k < Ssym c, binCar c r k + Csym c ≤ SIMBASEsym c := by
    intro r hr k hk
    unfold binCar SIMBASEsym CELLSsym
    have h1 : r * Ssym c + k + 1 ≤ Ssym c * Ssym c := by
      have : (r + 1) * Ssym c ≤ Ssym c * Ssym c := Nat.mul_le_mul_right _ hr
      rw [Nat.succ_mul] at this; omega
    have h2 := Nat.mul_le_mul_right (Csym c) h1
    rw [Nat.succ_mul] at h2; omega
  have hBinDisj : ∀ r1 k1 r2 k2, k1 < Ssym c → k2 < Ssym c → (r1 ≠ r2 ∨ k1 ≠ k2) →
      binReg c r1 k1 + Bsym c ≤ binReg c r2 k2 ∨ binReg c r2 k2 + Bsym c ≤ binReg c r1 k1 := by
    intro r1 k1 r2 k2 hk1 hk2 hne
    have := symCellOff_disj c hk1 hk2 hne
    unfold binReg symCellOff at *; omega
  have hCarDisj : ∀ r1 k1 r2 k2, k1 < Ssym c → k2 < Ssym c → (r1 ≠ r2 ∨ k1 ≠ k2) →
      binCar c r1 k1 + Csym c ≤ binCar c r2 k2 ∨ binCar c r2 k2 + Csym c ≤ binCar c r1 k1 := by
    intro r1 k1 r2 k2 hk1 hk2 hne
    unfold binCar
    have hidx : r1 * Ssym c + k1 ≠ r2 * Ssym c + k2 := by
      intro heq
      by_cases hr : r1 = r2
      · subst hr; rcases hne with h | h; exact h rfl; exact h (by omega)
      · rcases Nat.lt_or_gt_of_ne hr with hlt | hgt
        · have : (r1 + 1) * Ssym c ≤ r2 * Ssym c := Nat.mul_le_mul_right _ hlt
          rw [Nat.succ_mul] at this; omega
        · have : (r2 + 1) * Ssym c ≤ r1 * Ssym c := Nat.mul_le_mul_right _ hgt
          rw [Nat.succ_mul] at this; omega
    rcases Nat.lt_or_gt_of_ne hidx with hlt | hgt
    · left; have := Nat.mul_le_mul_right (Csym c) hlt; rw [Nat.succ_mul] at this; omega
    · right; have := Nat.mul_le_mul_right (Csym c) hgt; rw [Nat.succ_mul] at this; omega
  -- Phase 1: binReg c r 0 := 1
  let e1 := runN (Wsym c) ((List.range (Ssym c)).flatMap fun r => notG (binReg c r 0)) e
  let P1Inv (t : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    (∀ i, ¬(BINBASEsym c ≤ i ∧ i < SIMBASEsym c) → ek i = e i) ∧
    (∀ r < t, ∀ j < Bsym c, ek (binReg c r 0 + j) = (toTC (Bsym c) (1 : Int)).testBit j) ∧
    (∀ r, t ≤ r → r < Ssym c → ∀ j < Bsym c, ek (binReg c r 0 + j) = false) ∧
    (∀ r < Ssym c, ∀ k, 0 < k → k < Ssym c → ∀ j < Bsym c, ek (binReg c r k + j) = false) ∧
    (∀ r < Ssym c, ∀ k < Ssym c, ∀ j < Csym c, ek (binCar c r k + j) = false)
  have hP10 : P1Inv 0 e :=
    ⟨hz, fun _ _ => rfl, fun _ h => by omega,
     fun r _ hr j hj => heBin _ (by unfold binReg; omega) (by have := hBinLt r hr 0 (by unfold Ssym; omega); omega),
     fun r hr k _ hk j hj => heBin _ (by unfold binReg; omega) (by have := hBinLt r hr k hk; omega),
     fun r hr k hk j hj => heBin _ (by unfold binCar; omega) (by have := hCarLt r hr k hk; omega)⟩
  have hP1 := loop_inv (W := Wsym c) (fun r => notG (binReg c r 0)) P1Inv (Ssym c) e hP10
    (fun r ek hr ⟨hzk, hfr, hdone, hrem, hpos, hcar⟩ => by
      have hlt : binReg c r 0 < Wsym c := by have := hBinLt r hr 0 (by unfold Ssym; omega); omega
      have hge : 0 < binReg c r 0 := by unfold binReg; omega
      have h1bit : ∀ j < Bsym c, (toTC (Bsym c) (1 : Int)).testBit j = decide (j = 0) := by
        intro j hj
        have h1 : toTC (Bsym c) (1 : Int) = 1 := by
          unfold toTC
          have h2 : (1 : Int) < ((2 ^ Bsym c : Nat) : Int) := by
            have : 2 ≤ 2 ^ Bsym c := by
              calc 2 = 2 ^ 1 := rfl
                _ ≤ 2 ^ Bsym c := Nat.pow_le_pow_right (by decide) hB1
            omega
          rw [Int.emod_eq_of_lt (by decide) h2]; rfl
        rw [h1]; cases j with
        | zero => rfl
        | succ j' =>
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.succ_ne_zero, decide_false]
          have h2 : 1 < 2 ^ (j' + 1) := by
            have : 2 ^ 1 ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          rw [Nat.div_eq_of_lt h2]; rfl
      refine ⟨by rw [notG_run ek hzk hlt hge 0, ite_eq_right (by omega)]; exact hzk,
              fun i hni => by rw [notG_run ek hzk hlt hge i, ite_eq_right (by have := hBinLt r hr 0 (by unfold Ssym; omega); unfold binReg at *; omega)]; exact hfr i hni,
              fun r' hr' j hj => by
                rw [notG_run ek hzk hlt hge (binReg c r' 0 + j)]
                by_cases hrr : r' = r
                · subst hrr
                  rw [h1bit j hj]
                  by_cases hj0 : j = 0
                  · subst hj0; have h0 := hrem r' (Nat.le_refl r') hr 0 hj; simp only [Nat.add_zero] at h0 ⊢; simp [h0]
                  · rw [ite_eq_right (by omega), hrem r' (Nat.le_refl r') hr j hj]; simp [hj0]
                · rw [ite_eq_right (by have := hBinDisj r' 0 r 0 (by unfold Ssym; omega) (by unfold Ssym; omega) (Or.inl hrr); omega)]
                  exact hdone r' (by omega) j hj,
              fun r' hr' hr'S j hj => by
                rw [notG_run ek hzk hlt hge _, ite_eq_right (by have := hBinDisj r' 0 r 0 (by unfold Ssym; omega) (by unfold Ssym; omega) (Or.inl (by omega)); omega)]
                exact hrem r' (by omega) hr'S j hj,
              fun r' hr' k hk hkS j hj => by
                rw [notG_run ek hzk hlt hge _, ite_eq_right (by have := hBinDisj r' k r 0 hkS (by unfold Ssym; omega) (Or.inr (by omega)); omega)]
                exact hpos r' hr' k hk hkS j hj,
              fun r' hr' k hk j hj => by
                rw [notG_run ek hzk hlt hge _, ite_eq_right (by have := hBinLt r hr 0 (by unfold Ssym; omega); unfold binCar; omega)]
                exact hcar r' hr' k hk j hj⟩)
  -- Phase 2: Pascal recurrence r = 0 .. M - 1, k = 0 .. M - 1
  let RInv (rMax : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    (∀ i, ¬(BINBASEsym c ≤ i ∧ i < SIMBASEsym c) → ek i = e i) ∧
    (∀ r ≤ rMax, ∀ k < Ssym c, ∀ j < Bsym c, ek (binReg c r k + j) = (toTC (Bsym c) (binom r k : Int)).testBit j) ∧
    (∀ r, rMax < r → r < Ssym c → ∀ j < Bsym c, ek (binReg c r 0 + j) = (toTC (Bsym c) (1 : Int)).testBit j) ∧
    (∀ r, rMax < r → r < Ssym c → ∀ k, 0 < k → k < Ssym c → ∀ j < Bsym c, ek (binReg c r k + j) = false) ∧
    (∀ r, rMax ≤ r → r < Msym c → ∀ k < Msym c, ∀ j < Csym c, ek (binCar c r k + j) = false)
  have hR0 : RInv 0 e1 := by
    refine ⟨hP1.1, hP1.2.1, ?_, fun r _ hr j hj => hP1.2.2.1 r hr j hj,
            fun r _ hr k hk hkS j hj => hP1.2.2.2.2.1 r hr k hk hkS j hj,
            fun r _ hr k hk j hj => hP1.2.2.2.2.2 r (by unfold Ssym; omega) k (by unfold Ssym; omega) j hj⟩
    intro r hr k hk j hj
    have hr0 : r = 0 := by omega
    subst hr0
    cases k with
    | zero => simpa [binom] using hP1.2.2.1 0 (by unfold Ssym; omega) j hj
    | succ k' =>
      have h0 : toTC (Bsym c) (binom 0 (k' + 1) : Int) = 0 := by simp [binom, toTC]
      rw [h0, Nat.zero_testBit]
      exact hP1.2.2.2.2.1 0 (by unfold Ssym; omega) (k' + 1) (Nat.succ_pos k') hk j hj
  have hRloop := loop_inv (W := Wsym c)
    (fun r => (List.range (Msym c)).flatMap fun k =>
      addSubG (Bsym c) false (binReg c r k) (binReg c r (k + 1)) (binReg c (r + 1) (k + 1)) (binCar c r k))
    RInv (Msym c) e1 hR0
    (fun r ek hr ⟨hzk, hfr, hdone, hcol0, hfut, hcar⟩ => by
      let KInv (kMax : Nat) (eK : Env) : Prop :=
        eK 0 = false ∧
        (∀ i, ¬(BINBASEsym c ≤ i ∧ i < SIMBASEsym c) → eK i = e i) ∧
        (∀ r' ≤ r, ∀ k < Ssym c, ∀ j < Bsym c, eK (binReg c r' k + j) = (toTC (Bsym c) (binom r' k : Int)).testBit j) ∧
        (∀ k ≤ kMax, ∀ j < Bsym c, eK (binReg c (r + 1) k + j) = (toTC (Bsym c) (binom (r + 1) k : Int)).testBit j) ∧
        (∀ k, kMax < k → k < Ssym c → ∀ j < Bsym c, eK (binReg c (r + 1) k + j) = false) ∧
        (∀ r', r + 1 < r' → r' < Ssym c → ∀ j < Bsym c, eK (binReg c r' 0 + j) = (toTC (Bsym c) (1 : Int)).testBit j) ∧
        (∀ r', r + 1 < r' → r' < Ssym c → ∀ k, 0 < k → k < Ssym c → ∀ j < Bsym c, eK (binReg c r' k + j) = false) ∧
        (∀ k, kMax ≤ k → k < Msym c → ∀ j < Csym c, eK (binCar c r k + j) = false) ∧
        (∀ r', r < r' → r' < Msym c → ∀ k < Msym c, ∀ j < Csym c, eK (binCar c r' k + j) = false)
      have hK0 : KInv 0 ek :=
        ⟨hzk, hfr, hdone,
         fun k hk j hj => by
           have hk0 : k = 0 := by omega
           subst hk0; simpa [binom] using hcol0 (r + 1) (Nat.lt_succ_self r) (by unfold Ssym; omega) j hj,
         fun k hk hkS j hj => hfut (r + 1) (Nat.lt_succ_self r) (by unfold Ssym; omega) k hk hkS j hj,
         fun r' hr' hr'S j hj => hcol0 r' (by omega) hr'S j hj,
         fun r' hr' hr'S k hk hkS j hj => hfut r' (by omega) hr'S k hk hkS j hj,
         fun k _ hk j hj => hcar r (Nat.le_refl r) hr k hk j hj,
         fun r' hr' hr'M k hk j hj => hcar r' (by omega) hr'M k hk j hj⟩
      have hKloop := loop_inv (W := Wsym c)
        (fun k => addSubG (Bsym c) false (binReg c r k) (binReg c r (k + 1)) (binReg c (r + 1) (k + 1)) (binCar c r k))
        KInv (Msym c) ek hK0
        (fun k eK hk ⟨hzK, hfrK, hdoneK, hrowK, hrow0, hcol0K, hfutK, hcarK, hcarfK⟩ => by
          have hrS : r < Ssym c := by unfold Ssym; omega
          have hr1S : r + 1 < Ssym c := by unfold Ssym; omega
          have hkS : k < Ssym c := by unfold Ssym; omega
          have hk1S : k + 1 < Ssym c := by unfold Ssym; omega
          have hAdd := addSubG_spec (W := Wsym c) (B := Bsym c) false
            (binReg c r k) (binReg c r (k + 1)) (binReg c (r + 1) (k + 1)) (binCar c r k)
            (binom r k : Int) (binom r (k + 1) : Int) eK hzK
            (by have := hBinLt r hrS k hkS; omega)
            (by have := hBinLt r hrS (k + 1) hk1S; omega)
            (by have := hBinLt (r + 1) hr1S (k + 1) hk1S; omega)
            (by have := hCarLt r hrS k hkS; unfold Csym at *; omega)
            (by unfold binReg; omega) (by unfold binCar; omega)
            (hBinDisj r k (r + 1) (k + 1) hkS hk1S (Or.inl (by omega)))
            (hBinDisj r (k + 1) (r + 1) (k + 1) hk1S hk1S (Or.inl (by omega)))
            (Or.inl (by have := hBinLt r hrS k hkS; unfold binCar; omega))
            (Or.inl (by have := hBinLt r hrS (k + 1) hk1S; unfold binCar; omega))
            (Or.inl (by have := hBinLt (r + 1) hr1S (k + 1) hk1S; unfold binCar; omega))
            (hdoneK r (Nat.le_refl r) k hkS)
            (hdoneK r (Nat.le_refl r) (k + 1) hk1S)
            (hrow0 (k + 1) (Nat.lt_succ_self k) hk1S)
            (hcarK k (Nat.le_refl k) hk)
          have hval : ((binom r k : Int) + (binom r (k + 1) : Int)) = (binom (r + 1) (k + 1) : Int) := by
            simp [binom]
          refine ⟨by rw [hAdd.2 0 (by unfold binReg; omega) (by unfold binCar; omega)]; exact hzK,
                  fun i hni => by
                    rw [hAdd.2 i (by have := hBinLt (r + 1) hr1S (k + 1) hk1S; unfold binReg at *; omega)
                      (by have := hCarLt r hrS k hkS; unfold binCar Csym at *; omega)]
                    exact hfrK i hni,
                  fun r' hr' k' hk' j hj => by
                    rw [hAdd.2 _ (by have := hBinDisj r' k' (r + 1) (k + 1) hk' hk1S (Or.inl (by omega)); omega)
                      (by have := hBinLt r' (by omega) k' hk'; unfold binCar; omega)]
                    exact hdoneK r' hr' k' hk' j hj,
                  fun k' hk' j hj => by
                    by_cases hkk : k' = k + 1
                    · subst hkk
                      have h1 := hAdd.1 j hj
                      simp only [Bool.false_eq_true, ↓reduceIte, hval] at h1
                      exact h1
                    · rw [hAdd.2 _ (by have := hBinDisj (r + 1) k' (r + 1) (k + 1) (by omega) hk1S (Or.inr hkk); omega)
                        (by have := hBinLt (r + 1) hr1S k' (by omega); unfold binCar; omega)]
                      exact hrowK k' (by omega) j hj,
                  fun k' hk' hk'S j hj => by
                    rw [hAdd.2 _ (by have := hBinDisj (r + 1) k' (r + 1) (k + 1) hk'S hk1S (Or.inr (by omega)); omega)
                      (by have := hBinLt (r + 1) hr1S k' hk'S; unfold binCar; omega)]
                    exact hrow0 k' (by omega) hk'S j hj,
                  fun r' hr' hr'S j hj => by
                    rw [hAdd.2 _ (by have := hBinDisj r' 0 (r + 1) (k + 1) (by unfold Ssym; omega) hk1S (Or.inl (by omega)); omega)
                      (by have := hBinLt r' hr'S 0 (by unfold Ssym; omega); unfold binCar; omega)]
                    exact hcol0K r' hr' hr'S j hj,
                  fun r' hr' hr'S k' hk' hk'S j hj => by
                    rw [hAdd.2 _ (by have := hBinDisj r' k' (r + 1) (k + 1) hk'S hk1S (Or.inl (by omega)); omega)
                      (by have := hBinLt r' hr'S k' hk'S; unfold binCar; omega)]
                    exact hfutK r' hr' hr'S k' hk' hk'S j hj,
                  fun k' hk' hk'M j hj => by
                    rw [hAdd.2 _ (by have := hBinLt (r + 1) hr1S (k + 1) hk1S; unfold binCar; omega)
                      (by have := hCarDisj r k' r k (by unfold Ssym; omega) hkS (Or.inr (by omega)); unfold Csym at *; omega)]
                    exact hcarK k' (by omega) hk'M j hj,
                  fun r' hr' hr'M k' hk'M j hj => by
                    rw [hAdd.2 _ (by have := hBinLt (r + 1) hr1S (k + 1) hk1S; unfold binCar; omega)
                      (by have := hCarDisj r' k' r k (by unfold Ssym; omega) hkS (Or.inl (by omega)); unfold Csym at *; omega)]
                    exact hcarfK r' hr' hr'M k' hk'M j hj⟩)
      refine ⟨hKloop.1, hKloop.2.1, ?_, hKloop.2.2.2.2.2.1, hKloop.2.2.2.2.2.2.1,
              fun r' hr' hr'M k' hk'M j hj => hKloop.2.2.2.2.2.2.2.2 r' (by omega) hr'M k' hk'M j hj⟩
      intro r' hr' k' hk' j hj
      by_cases hrr : r' = r + 1
      · subst hrr; exact hKloop.2.2.2.1 k' (by unfold Ssym at hk'; omega) j hj
      · exact hKloop.2.2.1 r' (by omega) k' hk' j hj)
  have hrun : runN (Wsym c) (pascalStageNG c) e =
      runN (Wsym c) ((List.range (Msym c)).flatMap fun r =>
        (List.range (Msym c)).flatMap fun k =>
          addSubG (Bsym c) false (binReg c r k) (binReg c r (k + 1)) (binReg c (r + 1) (k + 1)) (binCar c r k)) e1 := by
    unfold pascalStageNG; rw [runN_append]
  rw [hrun]
  exact ⟨hRloop.1, fun r hr k hk j hj => hRloop.2.2.1 r (by unfold Ssym at hr; omega) k hk j hj, hRloop.2.1⟩


/-! ### Stage 2a Spec: `symOpStageNG_spec` & `symAllOpsNG_spec` -/

private theorem symTab_le_wEnd {n : Nat} (c : QuantumCircuit n) {w t : Nat} (ht : t ≤ Lsym c) :
    symTabBase c w t + TBYTESsym c ≤ wBase c w + (Lsym c + 1) * STEPSTRIDEsym c := by
  unfold symTabBase STEPSTRIDEsym
  have h1 : (t + 1) * (TBYTESsym c + OPSCRsym c) ≤ (Lsym c + 1) * (TBYTESsym c + OPSCRsym c) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at h1; omega

private theorem symTab_succ_eq {n : Nat} (c : QuantumCircuit n) (w t : Nat) :
    symTabBase c w (t + 1) = symOpScr c w t + OPSCRsym c := by
  dsimp only [symTabBase, symOpScr, STEPSTRIDEsym]
  rw [Nat.succ_mul]; omega

private theorem symCar_le_OPSCR {n : Nat} (c : QuantumCircuit n) :
    CELLSsym c * Csym c ≤ OPSCRsym c := by
  unfold OPSCRsym KSCRsym KRAWSTRIDE CELLSsym Csym
  have hS1 : 1 ≤ Ssym c := by unfold Ssym; omega
  have h1 : Ssym c * Ssym c ≤ Ssym c * Ssym c * Ssym c := by
    calc Ssym c * Ssym c = Ssym c * Ssym c * 1 := (Nat.mul_one _).symm
      _ ≤ Ssym c * Ssym c * Ssym c := Nat.mul_le_mul_left _ hS1
  have h2 : Ssym c * Ssym c * (4 * Bsym c + 1) ≤ Ssym c * Ssym c * Ssym c * (4 * Bsym c + 1) :=
    Nat.mul_le_mul_right _ h1
  have h3 : 1 * KRAWSTRIDE (Ssym c) (Bsym c) ≤ 2 * Ssym c * KRAWSTRIDE (Ssym c) (Bsym c) :=
    Nat.mul_le_mul_right _ (by omega)
  unfold KRAWSTRIDE at h3
  rw [Nat.one_mul] at h3; omega

theorem symOpStageNG_spec {n : Nat} (c : QuantumCircuit n) {w t : Nat}
    (hw : w ≤ n) (ht : t < Lsym c) (op : SymOp (Msym c))
    (D : Nat → Nat → Int) (e : Env)
    (hz : e 0 = false)
    (heZero : ∀ j < Bsym c, e j = false)
    (heSrc : ∀ a ≤ w, ∀ b ≤ Msym c - w, ∀ j < Bsym c,
      e (symTabBase c w t + symCellOff c a b + j) = (toTC (Bsym c) (D a b)).testBit j)
    (heScr : ∀ i, symOpScr c w t ≤ i → i < symTabBase c w (t + 1) + TBYTESsym c → e i = false) :
    let e' := runN (Wsym c) (symOpStageNG c w t op) e
    e' 0 = false ∧
    (∀ a ≤ w, ∀ b ≤ Msym c - w, ∀ j < Bsym c,
      e' (symTabBase c w (t + 1) + symCellOff c a b + j) =
        (toTC (Bsym c) (stepBiTable (Msym c) w op D a b)).testBit j) ∧
    (∀ i, ¬(symOpScr c w t ≤ i ∧ i < symTabBase c w (t + 1) + TBYTESsym c) → e' i = e i) := by
  have hord := symLayout_order c
  have hwM : w ≤ Msym c := by unfold Msym; omega
  have hTabEnd : symTabBase c w (t + 1) + TBYTESsym c ≤ OUTsym c := by
    have h1 := symTab_le_wEnd c (w := w) (t := t + 1) (by omega)
    have h2 : (w + 1) * WSTRIDEsym c ≤ (n + 1) * WSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at h2
    unfold OUTsym wBase WSTRIDEsym at *; omega
  have hScrGe : Bsym c ≤ symOpScr c w t := by
    unfold symOpScr symTabBase wBase; omega
  have hSuccEq := symTab_succ_eq c w t
  have hSrcLeScr : symTabBase c w t + TBYTESsym c = symOpScr c w t := rfl
  -- Helper for grid-based ops (symAllX, symAllZ, symAllCZ, symAllCCZ)
  have hDiagOp : ∀ (negFn : Nat → Nat → Bool) (valFn : Nat → Nat → Int),
      (∀ a ≤ w, ∀ b ≤ Msym c - w, valFn a b = if negFn a b then -D a b else D a b) →
      let gs := (List.range (w + 1)).flatMap fun a =>
        (List.range (Msym c - w + 1)).flatMap fun b =>
          symDiagCellNG c (symTabBase c w t) (symTabBase c w (t + 1)) (symOpScr c w t) (negFn a b) a b
      let e' := runN (Wsym c) gs e
      e' 0 = false ∧
      (∀ a ≤ w, ∀ b ≤ Msym c - w, ∀ j < Bsym c,
        e' (symTabBase c w (t + 1) + symCellOff c a b + j) = (toTC (Bsym c) (valFn a b)).testBit j) ∧
      (∀ i, ¬(symOpScr c w t ≤ i ∧ i < symTabBase c w (t + 1) + TBYTESsym c) → e' i = e i) := by
    intro negFn valFn hval
    let cellG (a b : Nat) : List NG :=
      symDiagCellNG c (symTabBase c w t) (symTabBase c w (t + 1)) (symOpScr c w t) (negFn a b) a b
    have hCarLe := symCar_le_OPSCR c
    have hCarLt : ∀ a < Ssym c, ∀ b < Ssym c,
        symOpScr c w t + (a * Ssym c + b) * Csym c + Csym c ≤ symTabBase c w (t + 1) := by
      intro a ha b hb
      have h1 : a * Ssym c + b + 1 ≤ CELLSsym c := by
        unfold CELLSsym
        have : (a + 1) * Ssym c ≤ Ssym c * Ssym c := Nat.mul_le_mul_right _ ha
        rw [Nat.succ_mul] at this; omega
      have h2 := Nat.mul_le_mul_right (Csym c) h1
      rw [Nat.succ_mul] at h2; omega
    have hCarDisj : ∀ a1 b1 a2 b2, b1 < Ssym c → b2 < Ssym c → (a1 ≠ a2 ∨ b1 ≠ b2) →
        (a1 * Ssym c + b1) * Csym c + Csym c ≤ (a2 * Ssym c + b2) * Csym c ∨
        (a2 * Ssym c + b2) * Csym c + Csym c ≤ (a1 * Ssym c + b1) * Csym c := by
      intro a1 b1 a2 b2 hb1 hb2 hne
      have hidx : a1 * Ssym c + b1 ≠ a2 * Ssym c + b2 := by
        intro heq
        by_cases ha : a1 = a2
        · subst ha; rcases hne with h | h; exact h rfl; exact h (by omega)
        · rcases Nat.lt_or_gt_of_ne ha with hlt | hgt
          · have : (a1 + 1) * Ssym c ≤ a2 * Ssym c := Nat.mul_le_mul_right _ hlt
            rw [Nat.succ_mul] at this; omega
          · have : (a2 + 1) * Ssym c ≤ a1 * Ssym c := Nat.mul_le_mul_right _ hgt
            rw [Nat.succ_mul] at this; omega
      rcases Nat.lt_or_gt_of_ne hidx with hlt | hgt
      · left; have := Nat.mul_le_mul_right (Csym c) hlt; rw [Nat.succ_mul] at this; exact this
      · right; have := Nat.mul_le_mul_right (Csym c) hgt; rw [Nat.succ_mul] at this; exact this
    let AInv (aMax : Nat) (ea : Env) : Prop :=
      ea 0 = false ∧
      (∀ i, ¬(symOpScr c w t ≤ i ∧ i < symTabBase c w (t + 1) + TBYTESsym c) → ea i = e i) ∧
      (∀ a < aMax, ∀ b ≤ Msym c - w, ∀ j < Bsym c,
        ea (symTabBase c w (t + 1) + symCellOff c a b + j) = (toTC (Bsym c) (valFn a b)).testBit j) ∧
      (∀ a, aMax ≤ a → a ≤ w → ∀ b ≤ Msym c - w, ∀ j < Bsym c,
        ea (symTabBase c w (t + 1) + symCellOff c a b + j) = false) ∧
      (∀ a, aMax ≤ a → a ≤ w → ∀ b ≤ Msym c - w, ∀ j < Csym c,
        ea (symOpScr c w t + (a * Ssym c + b) * Csym c + j) = false)
    have hA0 : AInv 0 e :=
      ⟨hz, fun _ _ => rfl, fun _ h => by omega,
       fun a _ ha b hb j hj => heScr _ (by omega) (by have := symCellOff_lt_TBYTES c (show a < Ssym c by unfold Ssym; omega) (show b < Ssym c by unfold Ssym; omega); omega),
       fun a _ ha b hb j hj => heScr _ (by omega) (by have := hCarLt a (by unfold Ssym; omega) b (by unfold Ssym; omega); omega)⟩
    have hAloop := loop_inv (W := Wsym c) (fun a => (List.range (Msym c - w + 1)).flatMap (cellG a))
      AInv (w + 1) e hA0 (fun a ea ha ⟨hza, hfra, hdonea, hremD, hremC⟩ => by
        let BInv (bMax : Nat) (eb : Env) : Prop :=
          eb 0 = false ∧
          (∀ i, ¬(symOpScr c w t ≤ i ∧ i < symTabBase c w (t + 1) + TBYTESsym c) → eb i = e i) ∧
          (∀ a' < a, ∀ b' ≤ Msym c - w, ∀ j < Bsym c,
            eb (symTabBase c w (t + 1) + symCellOff c a' b' + j) = (toTC (Bsym c) (valFn a' b')).testBit j) ∧
          (∀ b' < bMax, ∀ j < Bsym c,
            eb (symTabBase c w (t + 1) + symCellOff c a b' + j) = (toTC (Bsym c) (valFn a b')).testBit j) ∧
          (∀ b', bMax ≤ b' → b' ≤ Msym c - w → ∀ j < Bsym c,
            eb (symTabBase c w (t + 1) + symCellOff c a b' + j) = false) ∧
          (∀ b', bMax ≤ b' → b' ≤ Msym c - w → ∀ j < Csym c,
            eb (symOpScr c w t + (a * Ssym c + b') * Csym c + j) = false) ∧
          (∀ a', a < a' → a' ≤ w → ∀ b' ≤ Msym c - w, ∀ j < Bsym c,
            eb (symTabBase c w (t + 1) + symCellOff c a' b' + j) = false) ∧
          (∀ a', a < a' → a' ≤ w → ∀ b' ≤ Msym c - w, ∀ j < Csym c,
            eb (symOpScr c w t + (a' * Ssym c + b') * Csym c + j) = false)
        have hB0 : BInv 0 ea :=
          ⟨hza, hfra, hdonea, fun _ h => by omega,
           fun b' _ hb' j hj => hremD a (Nat.le_refl a) (by omega) b' hb' j hj,
           fun b' _ hb' j hj => hremC a (Nat.le_refl a) (by omega) b' hb' j hj,
           fun a' ha' ha'w b' hb' j hj => hremD a' (by omega) ha'w b' hb' j hj,
           fun a' ha' ha'w b' hb' j hj => hremC a' (by omega) ha'w b' hb' j hj⟩
        have hBloop := loop_inv (W := Wsym c) (cellG a) BInv (Msym c - w + 1) ea hB0
          (fun b eb hb ⟨hzb, hfrb, hdoneb, hrowb, hrowD0, hrowC0, hfutD, hfutC⟩ => by
            have haS : a < Ssym c := by unfold Ssym; omega
            have hbS : b < Ssym c := by unfold Ssym; omega
            have hdstLt := symCellOff_lt_TBYTES c haS hbS
            have hsrcLt := symCellOff_lt_TBYTES c haS hbS
            have hcarLt := hCarLt a haS b hbS
            let src := symTabBase c w t + symCellOff c a b
            let dst := symTabBase c w (t + 1) + symCellOff c a b
            let car := symOpScr c w t + (a * Ssym c + b) * Csym c
            have hstepCell :
                (∀ j < Bsym c, runN (Wsym c) (cellG a b) eb (dst + j) = (toTC (Bsym c) (valFn a b)).testBit j) ∧
                (∀ i, ¬(dst ≤ i ∧ i < dst + Bsym c) → ¬(car ≤ i ∧ i < car + Csym c) →
                  runN (Wsym c) (cellG a b) eb i = eb i) := by
              dsimp only [cellG, symDiagCellNG]
              rw [hval a (by omega) b (by omega)]
              cases hneg : negFn a b
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hcp := copyRegG_spec (W := Wsym c) (B := Bsym c) (src := src) (dst := dst) eb hzb
                  (by dsimp [src]; omega) (by dsimp [dst]; omega) (by dsimp [dst]; omega)
                  (Or.inl (by dsimp [src, dst]; omega)) (hrowD0 b (Nat.le_refl b) (by omega))
                refine ⟨fun j hj => ?_, fun i hi _ => hcp.2 i hi⟩
                rw [hcp.1 j hj, hfrb (src + j) (by dsimp [src]; omega)]
                exact heSrc a (by omega) b (by omega) j hj
              · simp only [↓reduceIte]
                have hAdd := addSubG_spec (W := Wsym c) (B := Bsym c) true 0 src dst car 0 (D a b) eb hzb
                  (by omega) (by dsimp [src]; omega) (by dsimp [dst]; omega)
                  (by dsimp [car]; unfold Csym at *; omega)
                  (by dsimp [dst]; omega) (by dsimp [car]; omega)
                  (Or.inl (by dsimp [dst]; omega)) (Or.inl (by dsimp [src, dst]; omega))
                  (Or.inl (by dsimp [car]; omega)) (Or.inl (by dsimp [src, car]; omega))
                  (Or.inr (by dsimp [dst, car]; unfold Csym at hcarLt ⊢; omega))
                  (fun j hj => by rw [hfrb (0 + j) (by omega)]; simp [toTC, heZero j hj])
                  (fun j hj => by rw [hfrb (src + j) (by omega)]; exact heSrc a (by omega) b (by omega) j hj)
                  (hrowD0 b (Nat.le_refl b) (by omega))
                  (hrowC0 b (Nat.le_refl b) (by omega))
                refine ⟨fun j hj => ?_, fun i hi1 hi2 => hAdd.2 i hi1 (by unfold Csym at hi2; exact hi2)⟩
                have h1 := hAdd.1 j hj
                simp only [↓reduceIte, Int.zero_sub] at h1
                exact h1
            refine ⟨by rw [hstepCell.2 0 (by dsimp [dst]; omega) (by dsimp [car]; omega)]; exact hzb,
                    fun i hni => by rw [hstepCell.2 i (by dsimp [dst]; omega) (by dsimp [car]; omega)]; exact hfrb i hni,
                    fun a' ha' b' hb' j hj => by
                      rw [hstepCell.2 _ (by rcases symCellOff_disj c (a1 := a') (b1 := b') (a2 := a) (b2 := b) (by unfold Ssym; omega) hbS (Or.inl (by omega)) with h | h <;> (dsimp [dst]; omega))
                        (by dsimp [car]; omega)]
                      exact hdoneb a' ha' b' hb' j hj,
                    fun b' hb' j hj => by
                      by_cases hbb : b' = b
                      · subst hbb; exact hstepCell.1 j hj
                      · rw [hstepCell.2 _ (by rcases symCellOff_disj c (a1 := a) (b1 := b') (a2 := a) (b2 := b) (by unfold Ssym; omega) hbS (Or.inr hbb) with h | h <;> (dsimp [dst]; omega))
                          (by dsimp [car]; omega)]
                        exact hrowb b' (by omega) j hj,
                    fun b' hb' hb'M j hj => by
                      rw [hstepCell.2 _ (by rcases symCellOff_disj c (a1 := a) (b1 := b') (a2 := a) (b2 := b) (by unfold Ssym; omega) hbS (Or.inr (by omega)) with h | h <;> (dsimp [dst]; omega))
                        (by dsimp [car]; omega)]
                      exact hrowD0 b' (by omega) hb'M j hj,
                    fun b' hb' hb'M j hj => by
                      rw [hstepCell.2 _ (by have := hCarLt a haS b' (by unfold Ssym; omega); dsimp [dst]; omega)
                        (by have := hCarDisj a b' a b (by unfold Ssym; omega) hbS (Or.inr (by omega)); dsimp [car]; omega)]
                      exact hrowC0 b' (by omega) hb'M j hj,
                    fun a' ha' ha'w b' hb' j hj => by
                      rw [hstepCell.2 _ (by rcases symCellOff_disj c (a1 := a') (b1 := b') (a2 := a) (b2 := b) (by unfold Ssym; omega) hbS (Or.inl (by omega)) with h | h <;> (dsimp [dst]; omega))
                        (by dsimp [car]; omega)]
                      exact hfutD a' ha' ha'w b' hb' j hj,
                    fun a' ha' ha'w b' hb' j hj => by
                      rw [hstepCell.2 _ (by have := hCarLt a' (by unfold Ssym; omega) b' (by unfold Ssym; omega); dsimp [dst]; omega)
                        (by have := hCarDisj a' b' a b (by unfold Ssym; omega) hbS (Or.inl (by omega)); dsimp [car]; omega)]
                      exact hfutC a' ha' ha'w b' hb' j hj⟩)
        refine ⟨hBloop.1, hBloop.2.1, ?_, hBloop.2.2.2.2.2.2.1, hBloop.2.2.2.2.2.2.2⟩
        intro a' ha' b' hb' j hj
        by_cases haa : a' = a
        · subst haa; exact hBloop.2.2.2.1 b' (by omega) j hj
        · exact hBloop.2.2.1 a' (by omega) b' hb' j hj)
    exact ⟨hAloop.1, fun a ha b hb j hj => hAloop.2.2.1 a (by omega) b hb j hj, hAloop.2.1⟩
  cases op with
  | symAllZ =>
    exact hDiagOp (fun a b => decide ((a + b) % 2 = 1)) (stepBiTable (Msym c) w .symAllZ D)
      (fun a _ b _ => by
        unfold stepBiTable signInt
        by_cases h : (a + b) % 2 = 1
        · simp [h]
        · have h0 : (a + b) % 2 = 0 := by omega
          simp [h0])
  | symAllCZ =>
    exact hDiagOp (fun a b => decide (2 ≤ (a + b) % 4)) (stepBiTable (Msym c) w .symAllCZ D)
      (fun a _ b _ => by
        simp only [stepBiTable]; rw [choose2_parity]
        by_cases h : 2 ≤ (a + b) % 4 <;> simp [h])
  | symAllCCZ =>
    exact hDiagOp (fun a b => decide ((a + b) % 4 = 3)) (stepBiTable (Msym c) w .symAllCCZ D)
      (fun a _ b _ => by
        simp only [stepBiTable]; rw [choose3_parity]
        by_cases h : (a + b) % 4 = 3 <;> simp [h])
  | symAllX =>
    let cellX (a b : Nat) : List NG :=
      copyRegG (Bsym c) (symTabBase c w t + symCellOff c (w - a) ((Msym c - w) - b))
        (symTabBase c w (t + 1) + symCellOff c a b)
    let AInv (aMax : Nat) (ea : Env) : Prop :=
      ea 0 = false ∧
      (∀ i, ¬(symOpScr c w t ≤ i ∧ i < symTabBase c w (t + 1) + TBYTESsym c) → ea i = e i) ∧
      (∀ a < aMax, ∀ b ≤ Msym c - w, ∀ j < Bsym c,
        ea (symTabBase c w (t + 1) + symCellOff c a b + j) = (toTC (Bsym c) (D (w - a) ((Msym c - w) - b))).testBit j) ∧
      (∀ a, aMax ≤ a → a ≤ w → ∀ b ≤ Msym c - w, ∀ j < Bsym c,
        ea (symTabBase c w (t + 1) + symCellOff c a b + j) = false)
    have hA0 : AInv 0 e :=
      ⟨hz, fun _ _ => rfl, fun _ h => by omega,
       fun a _ ha b hb j hj => heScr _ (by omega) (by have := symCellOff_lt_TBYTES c (show a < Ssym c by unfold Ssym; omega) (show b < Ssym c by unfold Ssym; omega); omega)⟩
    have hAloop := loop_inv (W := Wsym c) (fun a => (List.range (Msym c - w + 1)).flatMap (cellX a))
      AInv (w + 1) e hA0 (fun a ea ha ⟨hza, hfra, hdonea, hremD⟩ => by
        let BInv (bMax : Nat) (eb : Env) : Prop :=
          eb 0 = false ∧
          (∀ i, ¬(symOpScr c w t ≤ i ∧ i < symTabBase c w (t + 1) + TBYTESsym c) → eb i = e i) ∧
          (∀ a' < a, ∀ b' ≤ Msym c - w, ∀ j < Bsym c,
            eb (symTabBase c w (t + 1) + symCellOff c a' b' + j) = (toTC (Bsym c) (D (w - a') ((Msym c - w) - b'))).testBit j) ∧
          (∀ b' < bMax, ∀ j < Bsym c,
            eb (symTabBase c w (t + 1) + symCellOff c a b' + j) = (toTC (Bsym c) (D (w - a) ((Msym c - w) - b'))).testBit j) ∧
          (∀ b', bMax ≤ b' → b' ≤ Msym c - w → ∀ j < Bsym c,
            eb (symTabBase c w (t + 1) + symCellOff c a b' + j) = false) ∧
          (∀ a', a < a' → a' ≤ w → ∀ b' ≤ Msym c - w, ∀ j < Bsym c,
            eb (symTabBase c w (t + 1) + symCellOff c a' b' + j) = false)
        have hB0 : BInv 0 ea :=
          ⟨hza, hfra, hdonea, fun _ h => by omega,
           fun b' _ hb' j hj => hremD a (Nat.le_refl a) (by omega) b' hb' j hj,
           fun a' ha' ha'w b' hb' j hj => hremD a' (by omega) ha'w b' hb' j hj⟩
        have hBloop := loop_inv (W := Wsym c) (cellX a) BInv (Msym c - w + 1) ea hB0
          (fun b eb hb ⟨hzb, hfrb, hdoneb, hrowb, hrowD0, hfutD⟩ => by
            have haS : a < Ssym c := by unfold Ssym; omega
            have hbS : b < Ssym c := by unfold Ssym; omega
            have hdstLt := symCellOff_lt_TBYTES c haS hbS
            have hsrcLt := symCellOff_lt_TBYTES c (show w - a < Ssym c by unfold Ssym; omega)
              (show (Msym c - w) - b < Ssym c by unfold Ssym; omega)
            have hcp := copyRegG_spec (W := Wsym c) (B := Bsym c)
              (src := symTabBase c w t + symCellOff c (w - a) ((Msym c - w) - b))
              (dst := symTabBase c w (t + 1) + symCellOff c a b) eb hzb
              (by omega) (by omega) (by omega) (Or.inl (by omega))
              (hrowD0 b (Nat.le_refl b) (by omega))
            refine ⟨by rw [hcp.2 0 (by omega)]; exact hzb,
                    fun i hni => by rw [hcp.2 i (by omega)]; exact hfrb i hni,
                    fun a' ha' b' hb' j hj => by
                      rw [hcp.2 _ (by rcases symCellOff_disj c (a1 := a') (b1 := b') (a2 := a) (b2 := b) (by unfold Ssym; omega) hbS (Or.inl (by omega)) with h | h <;> omega)]
                      exact hdoneb a' ha' b' hb' j hj,
                    fun b' hb' j hj => by
                      by_cases hbb : b' = b
                      · subst hbb
                        rw [hcp.1 j hj, hfrb _ (by omega)]
                        exact heSrc (w - a) (by omega) ((Msym c - w) - b') (by omega) j hj
                      · rw [hcp.2 _ (by rcases symCellOff_disj c (a1 := a) (b1 := b') (a2 := a) (b2 := b) (by unfold Ssym; omega) hbS (Or.inr hbb) with h | h <;> omega)]
                        exact hrowb b' (by omega) j hj,
                    fun b' hb' hb'M j hj => by
                      rw [hcp.2 _ (by rcases symCellOff_disj c (a1 := a) (b1 := b') (a2 := a) (b2 := b) (by unfold Ssym; omega) hbS (Or.inr (by omega)) with h | h <;> omega)]
                      exact hrowD0 b' (by omega) hb'M j hj,
                    fun a' ha' ha'w b' hb' j hj => by
                      rw [hcp.2 _ (by rcases symCellOff_disj c (a1 := a') (b1 := b') (a2 := a) (b2 := b) (by unfold Ssym; omega) hbS (Or.inl (by omega)) with h | h <;> omega)]
                      exact hfutD a' ha' ha'w b' hb' j hj⟩)
        refine ⟨hBloop.1, hBloop.2.1, ?_, hBloop.2.2.2.2.2⟩
        intro a' ha' b' hb' j hj
        by_cases haa : a' = a
        · subst haa; exact hBloop.2.2.2.1 b' (by omega) j hj
        · exact hBloop.2.2.1 a' (by omega) b' hb' j hj)
    exact ⟨hAloop.1, fun a ha b hb j hj => hAloop.2.2.1 a (by omega) b hb j hj, hAloop.2.1⟩
  | symAllH =>
    let scrA := symOpScr c w t
    let midBase := scrA + Ssym c * KSCRsym c
    let scrB := midBase + TBYTESsym c
    have hMidEnd : midBase + TBYTESsym c = scrB := rfl
    have hScrBEnd : scrB + Ssym c * KSCRsym c = symTabBase c w (t + 1) := by
      dsimp only [scrB, midBase, scrA]; rw [hSuccEq]; unfold OPSCRsym
      have : 2 * Ssym c * KSCRsym c = Ssym c * KSCRsym c + Ssym c * KSCRsym c := by rw [Nat.two_mul, Nat.add_mul]
      omega
    -- Pass A: b = 0 .. M - w
    let midD (a b : Nat) : Int := krawTransform w (fun a' => D a' b) a
    let PAInv (bMax : Nat) (ea : Env) : Prop :=
      ea 0 = false ∧
      (∀ i, ¬(symOpScr c w t ≤ i ∧ i < symTabBase c w (t + 1) + TBYTESsym c) → ea i = e i) ∧
      (∀ a ≤ w, ∀ b < bMax, ∀ j < Bsym c, ea (midBase + symCellOff c a b + j) = (toTC (Bsym c) (midD a b)).testBit j) ∧
      (∀ a ≤ w, ∀ b, bMax ≤ b → b ≤ Msym c - w → ∀ j < Bsym c, ea (midBase + symCellOff c a b + j) = false) ∧
      (∀ b, bMax ≤ b → b ≤ Msym c - w → ∀ j < KSCRsym c, ea (scrA + b * KSCRsym c + j) = false) ∧
      (∀ i, scrB ≤ i → i < symTabBase c w (t + 1) + TBYTESsym c → ea i = false)
    have hPA0 : PAInv 0 e :=
      ⟨hz, fun _ _ => rfl, fun _ _ _ h => by omega,
       fun a ha b _ hb j hj => heScr _ (by dsimp [midBase, scrA]; omega)
         (by have := symCellOff_lt_TBYTES c (show a < Ssym c by unfold Ssym; omega) (show b < Ssym c by unfold Ssym; omega); omega),
       fun b _ hb j hj => heScr _ (by dsimp [scrA]; omega)
         (by have : (b + 1) * KSCRsym c ≤ Ssym c * KSCRsym c := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
             rw [Nat.succ_mul] at this; dsimp [midBase, scrA] at hScrBEnd ⊢; omega),
       fun i hi1 hi2 => heScr i (by dsimp [scrB, midBase, scrA] at *; omega) hi2⟩
    have hPAloop := loop_inv (W := Wsym c)
      (fun b => kraw1DNG (Ssym c) (Bsym c) w (symTabBase c w t + b * Bsym c) (Ssym c * Bsym c)
        (midBase + b * Bsym c) (Ssym c * Bsym c) (scrA + b * KSCRsym c))
      PAInv (Msym c - w + 1) e hPA0 (fun b ea hb ⟨hza, hfra, hdonea, hremM, hremSA, hremB⟩ => by
        have hbS : b < Ssym c := by unfold Ssym; omega
        have hStepD : Bsym c ≤ Ssym c * Bsym c := by
          calc Bsym c = 1 * Bsym c := (Nat.one_mul _).symm
            _ ≤ Ssym c * Bsym c := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
        have hOffA : ∀ a, b * Bsym c + a * (Ssym c * Bsym c) = symCellOff c a b := by
          intro a; unfold symCellOff; rw [Nat.add_mul, Nat.mul_assoc]; omega
        have hbK : (b + 1) * KSCRsym c ≤ Ssym c * KSCRsym c := Nat.mul_le_mul_right _ hbS
        rw [Nat.succ_mul] at hbK
        have hKeq : KRAWSTRIDE (Ssym c) (Bsym c) = KSCRsym c := rfl
        have hK := kraw1DNG_spec (W := Wsym c) (S := Ssym c) (B := Bsym c) (len := w)
          (srcBase := symTabBase c w t + b * Bsym c) (srcStep := Ssym c * Bsym c)
          (dstBase := midBase + b * Bsym c) (dstStep := Ssym c * Bsym c)
          (scrBase := scrA + b * KSCRsym c) (fun a => D a b) ea hza
          (by unfold Ssym; omega) hStepD
          (fun q hq => by
            have := symCellOff_lt_TBYTES c (show q < Ssym c by unfold Ssym; omega) hbS
            have ho := hOffA q; omega)
          (fun p hp => by
            have := symCellOff_lt_TBYTES c (show p < Ssym c by unfold Ssym; omega) hbS
            have ho := hOffA p; omega)
          (fun p hp => by dsimp [midBase, scrA]; omega)
          (by rw [hKeq]; omega) (by dsimp [scrA]; omega)
          (fun q hq => Or.inl (by
            have := symCellOff_lt_TBYTES c (show q < Ssym c by unfold Ssym; omega) hbS
            have ho := hOffA q; dsimp [scrA]; omega))
          (fun p hp => Or.inr (by rw [hKeq]; dsimp [midBase, scrA]; omega))
          (fun q hq j hj => by
            have ho := hOffA q
            have hlt := symCellOff_lt_TBYTES c (show q < Ssym c by unfold Ssym; omega) hbS
            have hidx : symTabBase c w t + b * Bsym c + q * (Ssym c * Bsym c) + j = symTabBase c w t + symCellOff c q b + j := by omega
            rw [hidx, hfra _ (by omega)]
            exact heSrc q hq b (by omega) j hj)
          (fun p hp j hj => by
            have ho := hOffA p
            have hidx : midBase + b * Bsym c + p * (Ssym c * Bsym c) + j = midBase + symCellOff c p b + j := by omega
            rw [hidx]; exact hremM p hp b (Nat.le_refl b) (by omega) j hj)
          (fun j hj => hremSA b (Nat.le_refl b) (by omega) j hj)
        refine ⟨by rw [hK.2 0 (by dsimp [scrA]; omega) (fun p _ => by dsimp [midBase, scrA]; omega)]; exact hza,
                fun i hni => by
                  rw [hK.2 i (by rw [hKeq]; dsimp [scrA]; omega)
                    (fun p hp => by have := symCellOff_lt_TBYTES c (show p < Ssym c by unfold Ssym; omega) hbS; have ho := hOffA p; dsimp [midBase, scrA] at *; omega)]
                  exact hfra i hni,
                fun a ha b' hb' j hj => by
                  by_cases hbb : b' = b
                  · subst hbb
                    have ho := hOffA a
                    have h1 := hK.1 a ha j hj
                    have hidx : midBase + b' * Bsym c + a * (Ssym c * Bsym c) + j = midBase + symCellOff c a b' + j := by omega
                    rw [hidx] at h1; exact h1
                  · rw [hK.2 _ (by rw [hKeq]; dsimp [midBase, scrA]; omega)
                      (fun p hp => by
                        rcases symCellOff_disj c (a1 := a) (b1 := b') (a2 := p) (b2 := b) (by unfold Ssym; omega) hbS (Or.inr hbb) with h | h <;> (have ho := hOffA p; omega))]
                    exact hdonea a ha b' (by omega) j hj,
                fun a ha b' hb' hb'M j hj => by
                  rw [hK.2 _ (by rw [hKeq]; dsimp [midBase, scrA]; omega)
                    (fun p hp => by
                      rcases symCellOff_disj c (a1 := a) (b1 := b') (a2 := p) (b2 := b) (by unfold Ssym; omega) hbS (Or.inr (by omega)) with h | h <;> (have ho := hOffA p; omega))]
                  exact hremM a ha b' (by omega) hb'M j hj,
                fun b' hb' hb'M j hj => by
                  have hdisj : (b + 1) * KSCRsym c ≤ b' * KSCRsym c := Nat.mul_le_mul_right _ hb'
                  rw [Nat.succ_mul] at hdisj
                  rw [hK.2 _ (by rw [hKeq]; dsimp [scrA]; omega)
                    (fun p hp => by
                      have hlt : (b' + 1) * KSCRsym c ≤ Ssym c * KSCRsym c := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
                      rw [Nat.succ_mul] at hlt; dsimp [midBase, scrA] at *; omega)]
                  exact hremSA b' (by omega) hb'M j hj,
                fun i hi1 hi2 => by
                  rw [hK.2 i (by rw [hKeq]; dsimp [scrB, midBase, scrA]; omega)
                    (fun p hp => by have := symCellOff_lt_TBYTES c (show p < Ssym c by unfold Ssym; omega) hbS; have ho := hOffA p; omega)]
                  exact hremB i hi1 hi2⟩)
    -- Pass B: a = 0 .. w
    let eMid := runN (Wsym c) ((List.range (Msym c - w + 1)).flatMap fun b =>
      kraw1DNG (Ssym c) (Bsym c) w (symTabBase c w t + b * Bsym c) (Ssym c * Bsym c)
        (midBase + b * Bsym c) (Ssym c * Bsym c) (scrA + b * KSCRsym c)) e
    let PBInv (aMax : Nat) (eb : Env) : Prop :=
      eb 0 = false ∧
      (∀ i, ¬(symOpScr c w t ≤ i ∧ i < symTabBase c w (t + 1) + TBYTESsym c) → eb i = e i) ∧
      (∀ a ≤ w, ∀ b ≤ Msym c - w, ∀ j < Bsym c, eb (midBase + symCellOff c a b + j) = (toTC (Bsym c) (midD a b)).testBit j) ∧
      (∀ a < aMax, ∀ b ≤ Msym c - w, ∀ j < Bsym c,
        eb (symTabBase c w (t + 1) + symCellOff c a b + j) = (toTC (Bsym c) (krawTransform (Msym c - w) (midD a) b)).testBit j) ∧
      (∀ a, aMax ≤ a → a ≤ w → ∀ b ≤ Msym c - w, ∀ j < Bsym c,
        eb (symTabBase c w (t + 1) + symCellOff c a b + j) = false) ∧
      (∀ a, aMax ≤ a → a ≤ w → ∀ j < KSCRsym c, eb (scrB + a * KSCRsym c + j) = false)
    have hPB0 : PBInv 0 eMid :=
      ⟨hPAloop.1, hPAloop.2.1, fun a ha b hb j hj => hPAloop.2.2.1 a ha b (by omega) j hj,
       fun _ h => by omega,
       fun a _ ha b hb j hj => hPAloop.2.2.2.2.2 _ (by omega)
         (by have := symCellOff_lt_TBYTES c (show a < Ssym c by unfold Ssym; omega) (show b < Ssym c by unfold Ssym; omega); omega),
       fun a _ ha j hj => hPAloop.2.2.2.2.2 _ (by omega)
         (by have : (a + 1) * KSCRsym c ≤ Ssym c * KSCRsym c := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
             rw [Nat.succ_mul] at this; omega)⟩
    have hPBloop := loop_inv (W := Wsym c)
      (fun a => kraw1DNG (Ssym c) (Bsym c) (Msym c - w) (midBase + a * Ssym c * Bsym c) (Bsym c)
        (symTabBase c w (t + 1) + a * Ssym c * Bsym c) (Bsym c) (scrB + a * KSCRsym c))
      PBInv (w + 1) eMid hPB0 (fun a eb ha ⟨hzb, hfrb, hmidb, hdoneb, hremD, hremSB⟩ => by
        have haS : a < Ssym c := by unfold Ssym; omega
        have hOffB : ∀ b, a * Ssym c * Bsym c + b * Bsym c = symCellOff c a b := by
          intro b; unfold symCellOff; rw [Nat.add_mul]
        have haK : (a + 1) * KSCRsym c ≤ Ssym c * KSCRsym c := Nat.mul_le_mul_right _ haS
        rw [Nat.succ_mul] at haK
        have hKeq : KRAWSTRIDE (Ssym c) (Bsym c) = KSCRsym c := rfl
        have hK := kraw1DNG_spec (W := Wsym c) (S := Ssym c) (B := Bsym c) (len := Msym c - w)
          (srcBase := midBase + a * Ssym c * Bsym c) (srcStep := Bsym c)
          (dstBase := symTabBase c w (t + 1) + a * Ssym c * Bsym c) (dstStep := Bsym c)
          (scrBase := scrB + a * KSCRsym c) (midD a) eb hzb
          (by unfold Ssym; omega) (Nat.le_refl _)
          (fun q hq => by
            have := symCellOff_lt_TBYTES c haS (show q < Ssym c by unfold Ssym; omega)
            have ho := hOffB q; omega)
          (fun p hp => by
            have := symCellOff_lt_TBYTES c haS (show p < Ssym c by unfold Ssym; omega)
            have ho := hOffB p; omega)
          (fun p hp => by omega)
          (by rw [hKeq]; omega) (by dsimp [scrB, midBase, scrA]; omega)
          (fun q hq => Or.inl (by
            have := symCellOff_lt_TBYTES c haS (show q < Ssym c by unfold Ssym; omega)
            have ho := hOffB q; omega))
          (fun p hp => Or.inr (by rw [hKeq]; omega))
          (fun q hq j hj => by
            have ho := hOffB q
            have hidx : midBase + a * Ssym c * Bsym c + q * Bsym c + j = midBase + symCellOff c a q + j := by omega
            rw [hidx]; exact hmidb a (by omega) q hq j hj)
          (fun p hp j hj => by
            have ho := hOffB p
            have hidx : symTabBase c w (t + 1) + a * Ssym c * Bsym c + p * Bsym c + j = symTabBase c w (t + 1) + symCellOff c a p + j := by omega
            rw [hidx]; exact hremD a (Nat.le_refl a) (by omega) p hp j hj)
          (fun j hj => hremSB a (Nat.le_refl a) (by omega) j hj)
        refine ⟨by rw [hK.2 0 (by dsimp [scrB, midBase, scrA]; omega) (fun p _ => by omega)]; exact hzb,
                fun i hni => by
                  rw [hK.2 i (by rw [hKeq]; dsimp [scrB, midBase, scrA]; omega)
                    (fun p hp => by have := symCellOff_lt_TBYTES c haS (show p < Ssym c by unfold Ssym; omega); have ho := hOffB p; omega)]
                  exact hfrb i hni,
                fun a' ha' b' hb' j hj => by
                  rw [hK.2 _ (by have := symCellOff_lt_TBYTES c (show a' < Ssym c by unfold Ssym; omega) (show b' < Ssym c by unfold Ssym; omega); omega)
                    (fun p hp => by have := symCellOff_lt_TBYTES c (show a' < Ssym c by unfold Ssym; omega) (show b' < Ssym c by unfold Ssym; omega); omega)]
                  exact hmidb a' ha' b' hb' j hj,
                fun a' ha' b' hb' j hj => by
                  by_cases haa : a' = a
                  · subst haa
                    have ho := hOffB b'
                    have h1 := hK.1 b' hb' j hj
                    have hidx : symTabBase c w (t + 1) + a' * Ssym c * Bsym c + b' * Bsym c + j = symTabBase c w (t + 1) + symCellOff c a' b' + j := by omega
                    rw [hidx] at h1; exact h1
                  · rw [hK.2 _ (by rw [hKeq]; omega)
                      (fun p hp => by
                        rcases symCellOff_disj c (a1 := a') (b1 := b') (a2 := a) (b2 := p) (by unfold Ssym; omega) (by unfold Ssym; omega) (Or.inl haa) with h | h <;> (have ho := hOffB p; omega))]
                    exact hdoneb a' (by omega) b' hb' j hj,
                fun a' ha' ha'w b' hb' j hj => by
                  rw [hK.2 _ (by rw [hKeq]; omega)
                    (fun p hp => by
                      rcases symCellOff_disj c (a1 := a') (b1 := b') (a2 := a) (b2 := p) (by unfold Ssym; omega) (by unfold Ssym; omega) (Or.inl (by omega)) with h | h <;> (have ho := hOffB p; omega))]
                  exact hremD a' (by omega) ha'w b' hb' j hj,
                fun a' ha' ha'w j hj => by
                  have hdisj : (a + 1) * KSCRsym c ≤ a' * KSCRsym c := Nat.mul_le_mul_right _ ha'
                  rw [Nat.succ_mul] at hdisj
                  rw [hK.2 _ (by rw [hKeq]; omega)
                    (fun p hp => by
                      have hlt : (a' + 1) * KSCRsym c ≤ Ssym c * KSCRsym c := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
                      rw [Nat.succ_mul] at hlt; omega)]
                  exact hremSB a' (by omega) ha'w j hj⟩)
    have hrun : runN (Wsym c) (symOpStageNG c w t .symAllH) e =
        runN (Wsym c) ((List.range (w + 1)).flatMap fun a =>
          kraw1DNG (Ssym c) (Bsym c) (Msym c - w) (midBase + a * Ssym c * Bsym c) (Bsym c)
            (symTabBase c w (t + 1) + a * Ssym c * Bsym c) (Bsym c) (scrB + a * KSCRsym c)) eMid := by
      unfold symOpStageNG; rw [runN_append]
    rw [hrun]
    refine ⟨hPBloop.1, ?_, hPBloop.2.1⟩
    intro a ha b hb j hj
    exact hPBloop.2.2.2.1 a (by omega) b hb j hj

theorem symAllOpsNG_spec {n : Nat} (c : QuantumCircuit n) {w : Nat} (hw : w ≤ n)
    (ops : List (SymOp (Msym c))) (t : Nat) (ht : t + ops.length ≤ Lsym c)
    (D : Nat → Nat → Int) (e : Env)
    (hz : e 0 = false)
    (heZero : ∀ j < Bsym c, e j = false)
    (heSrc : ∀ a ≤ w, ∀ b ≤ Msym c - w, ∀ j < Bsym c,
      e (symTabBase c w t + symCellOff c a b + j) = (toTC (Bsym c) (D a b)).testBit j)
    (heScr : ∀ i, symOpScr c w t ≤ i → i < symTabBase c w (t + ops.length) + TBYTESsym c → e i = false) :
    let e' := runN (Wsym c) (symAllOpsNG c w t ops) e
    e' 0 = false ∧
    (∀ a ≤ w, ∀ b ≤ Msym c - w, ∀ j < Bsym c,
      e' (symTabBase c w (t + ops.length) + symCellOff c a b + j) =
        (toTC (Bsym c) (runSymOpsFrom (Msym c) w ops D a b)).testBit j) ∧
    (∀ i, ¬(symOpScr c w t ≤ i ∧ i < symTabBase c w (t + ops.length) + TBYTESsym c) → e' i = e i) := by
  induction ops generalizing t D e with
  | nil =>
    refine ⟨hz, fun a ha b hb j hj => heSrc a ha b hb j hj, fun _ _ => rfl⟩
  | cons op rest ih =>
    simp only [List.length_cons] at ht heScr ⊢
    simp only [symAllOpsNG, runN_append, runSymOpsFrom]
    have hstep := symOpStageNG_spec c hw (show t < Lsym c by omega) op D e hz heZero heSrc
      (fun i hi1 hi2 => heScr i hi1 (by
        have hle : symTabBase c w (t + 1) ≤ symTabBase c w (t + (rest.length + 1)) := by
          unfold symTabBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        omega))
    let e1 := runN (Wsym c) (symOpStageNG c w t op) e
    have hle1 : symOpScr c w t ≤ symOpScr c w (t + 1) := by
      unfold symOpScr symTabBase; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) _
    have hle2 : symTabBase c w (t + 1) + TBYTESsym c = symOpScr c w (t + 1) := rfl
    have hrest := ih (t + 1) (by omega) (stepBiTable (Msym c) w op D) e1 hstep.1
      (fun j hj => by
        have hge : Bsym c ≤ symOpScr c w t := by have hord := symLayout_order c; unfold symOpScr symTabBase wBase; omega
        dsimp only [e1]; rw [hstep.2.2 j (by omega)]; exact heZero j hj)
      hstep.2.1
      (fun i hi1 hi2 => by
        dsimp only [e1]; rw [hstep.2.2 i (by omega)]
        have heq : t + 1 + rest.length = t + (rest.length + 1) := by omega
        rw [heq] at hi2
        exact heScr i (by omega) hi2)
    have heq : t + 1 + rest.length = t + (rest.length + 1) := by omega
    refine ⟨hrest.1, ?_, ?_⟩
    · intro a ha b hb j hj
      simpa [heq] using hrest.2.1 a ha b hb j hj
    · intro i hni
      change runN (Wsym c) (symAllOpsNG c w (t + 1) rest) e1 i = e i
      rw [hrest.2.2 i (by rw [heq]; omega)]
      dsimp only [e1]; rw [hstep.2.2 i (by
        have hle : symTabBase c w (t + 1) ≤ symTabBase c w (t + (rest.length + 1)) := by
          unfold symTabBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        omega)]

private def readRegNat (B base : Nat) (e : Env) : Nat :=
  (List.range B).foldl (fun acc j => if e (base + j) then acc + 2 ^ j else acc) 0

private theorem readRegNat_lt (B base : Nat) (e : Env) :
    readRegNat B base e < 2 ^ B := by
  unfold readRegNat
  suffices h : ∀ k, ((List.range k).foldl (fun acc j => if e (base + j) then acc + 2 ^ j else acc) 0) < 2 ^ k from h B
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
    split <;> omega

private theorem readRegNat_testBit (B base : Nat) (e : Env) :
    ∀ j < B, (readRegNat B base e).testBit j = e (base + j) := by
  suffices h : ∀ k, ∀ j < k,
      ((List.range k).foldl (fun acc i => if e (base + i) then acc + 2 ^ i else acc) 0).testBit j =
      e (base + j) from fun j hj => h B j hj
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (List.range k).foldl (fun acc i => if e (base + i) then acc + 2 ^ i else acc) 0
    have haccLt : acc < 2 ^ k := by
      have := readRegNat_lt k base e
      simpa [readRegNat, acc] using this
    by_cases hjk : j < k
    · by_cases hek : e (base + k)
      · simp only [hek, ↓reduceIte]
        have htb : (acc + 2 ^ k).testBit j = acc.testBit j := by
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
          have heven : 2 ^ (k - j) % 2 = 0 := by
            have hk1 : k - j = (k - j - 1) + 1 := by omega
            rw [hk1, Nat.pow_succ]; omega
          simp [Nat.add_mod, heven]
        rw [htb, ih j hjk]
      · simp only [hek, Bool.false_eq_true, ↓reduceIte]
        exact ih j hjk
    · have hjeq : j = k := by omega
      subst hjeq
      by_cases hek : e (base + j)
      · simp only [hek, ↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (acc + 2 ^ j) / 2 ^ j = 1 := by
          rw [Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt haccLt]
        rw [hdiv]; rfl
      · simp only [hek, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt haccLt]; rfl

private theorem env_as_toTC (B base : Nat) (e : Env) :
    ∃ v : Int, ∀ j < B, e (base + j) = (toTC B v).testBit j := by
  refine ⟨(readRegNat B base e : Int), fun j hj => ?_⟩
  have hlt := readRegNat_lt B base e
  have htc : toTC B (readRegNat B base e : Int) = readRegNat B base e := by
    unfold toTC
    have hmod : ((readRegNat B base e : Int) % (2 ^ B : Nat)) = (readRegNat B base e : Int) := by
      exact_mod_cast Nat.mod_eq_of_lt hlt
    rw [hmod]; rfl
  rw [htc, readRegNat_testBit B base e j hj]

private theorem sumNat_eq_range_foldl (k : Nat) (f : Nat → Nat) :
    sumNat k f = (List.range (k + 1)).foldl (fun acc i => acc + f i) 0 := by
  induction k with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [sumNat, ih]

private theorem symAcceptWeight_eq_grid {m w : Nat} (hw : w ≤ m) (bOut : Bool)
    (D : Nat → Nat → Int) :
    let S := m + 1
    let cellTerm (a b : Nat) : Nat :=
      if bOut then
        if 0 < a ∧ a ≤ w ∧ b ≤ m - w then binom (w - 1) (a - 1) * binom (m - w) b * (D a b).natAbs ^ 2 else 0
      else
        if a ≤ w ∧ 0 < b ∧ b ≤ m - w then binom w a * binom (m - w - 1) (b - 1) * (D a b).natAbs ^ 2 else 0
    symAcceptWeight m w bOut D =
      (List.range S).foldl (fun acc a =>
        acc + (List.range S).foldl (fun acc2 b => acc2 + cellTerm a b) 0) 0 := by
  intro S cellTerm
  have hrange_split : ∀ (r : Nat) (hr : r ≤ m) (g : Nat → Nat),
      (∀ i, r < i → i < S → g i = 0) →
      (List.range S).foldl (fun acc i => acc + g i) 0 = sumNat r g := by
    intro r hr g hzero
    rw [sumNat_eq_range_foldl]
    have hsplit : List.range S = List.range (r + 1) ++ (List.range (S - (r + 1))).map (fun j => r + 1 + j) := by
      have hS : S = (r + 1) + (S - (r + 1)) := by dsimp [S]; omega
      conv => lhs; rw [hS, List.range_add]
    rw [hsplit, List.foldl_append, List.foldl_map]
    suffices h : ∀ (l : List Nat) (init : Nat), (∀ j ∈ l, r + 1 + j < S) →
        l.foldl (fun acc j => acc + g (r + 1 + j)) init = init by
      exact h _ _ (fun j hj => by simp [List.mem_range] at hj; dsimp [S]; omega)
    intro l init hl
    induction l generalizing init with
    | nil => rfl
    | cons j js ih =>
      simp only [List.foldl_cons]
      have hz := hzero (r + 1 + j) (by omega) (hl j (List.mem_cons_self ..))
      rw [hz, Nat.add_zero]
      exact ih init (fun j' hj' => hl j' (List.mem_cons_of_mem j hj'))
  have houter : (List.range S).foldl (fun acc a =>
      acc + (List.range S).foldl (fun acc2 b => acc2 + cellTerm a b) 0) 0 =
      sumNat w (fun a => (List.range S).foldl (fun acc2 b => acc2 + cellTerm a b) 0) := by
    apply hrange_split w hw
    intro a ha _
    suffices h : ∀ (l : List Nat), (∀ b ∈ l, cellTerm a b = 0) →
        l.foldl (fun acc2 b => acc2 + cellTerm a b) 0 = 0 from
      h _ (fun b _ => by dsimp [cellTerm]; cases bOut <;> simp [show ¬(a ≤ w) by omega])
    intro l hl
    induction l with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldl_cons, hl b (List.mem_cons_self ..), Nat.add_zero]
      exact ih (fun b' hb' => hl b' (List.mem_cons_of_mem b hb'))
  rw [houter]
  unfold symAcceptWeight
  cases bOut with
  | true =>
    simp only [↓reduceIte]
    apply sumNat_congr; intro a ha
    by_cases ha0 : a = 0
    · subst ha0; simp only [↓reduceIte]
      suffices h : ∀ (l : List Nat), (∀ b ∈ l, cellTerm 0 b = 0) →
          l.foldl (fun acc2 b => acc2 + cellTerm 0 b) 0 = 0 from
        (h _ (fun b _ => by simp [cellTerm])).symm
      intro l hl
      induction l with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.foldl_cons, hl b (List.mem_cons_self ..), Nat.add_zero]
        exact ih (fun b' hb' => hl b' (List.mem_cons_of_mem b hb'))
    · simp only [ha0, ↓reduceIte]
      rw [hrange_split (m - w) (by omega) (cellTerm a) (fun b hb _ => by
        dsimp [cellTerm]; simp [show ¬(b ≤ m - w) by omega])]
      apply sumNat_congr; intro b hb
      dsimp [cellTerm]
      simp [show 0 < a by omega, ha, hb]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply sumNat_congr; intro a ha
    rw [hrange_split (m - w) (by omega) (cellTerm a) (fun b hb _ => by
      dsimp [cellTerm]; simp [show ¬(b ≤ m - w) by omega])]
    apply sumNat_congr; intro b hb
    dsimp [cellTerm]
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp only [hb0, ↓reduceIte, ha, hb, show 0 < b by omega, and_self]

private theorem int_mul_self_eq_natAbs_sq (d : Int) : d * d = ((d.natAbs ^ 2 : Nat) : Int) := by
  cases d with
  | ofNat k => simp [Nat.pow_two]
  | negSucc k =>
    rw [Int.negSucc_mul_negSucc, Int.natAbs_negSucc, Nat.pow_two]
    rfl

private theorem toTC_pow2_testBit {B k : Nat} (hk : k < B) (j : Nat) :
    (toTC B ((2 ^ k : Nat) : Int)).testBit j = decide (j = k) := by
  have hlt : 2 ^ k < 2 ^ B := Nat.pow_lt_pow_right (by decide) hk
  have htc : toTC B ((2 ^ k : Nat) : Int) = 2 ^ k := by
    unfold toTC
    have hmod : (((2 ^ k : Nat) : Int) % (2 ^ B : Nat)) = ((2 ^ k : Nat) : Int) := by
      exact_mod_cast Nat.mod_eq_of_lt hlt
    rw [hmod]; rfl
  rw [htc, Nat.testBit_two_pow]
  by_cases h : j = k
  · subst h; simp
  · have h' : k ≠ j := fun e => h e.symm
    simp [h, h']

private theorem toTC_zero (B : Nat) : toTC B 0 = 0 := by unfold toTC; simp

private def symAccCellNG {n : Nat} (c : QuantumCircuit n) (w T : Nat) (bOut : Bool) (a b : Nat) : List NG :=
  let M := Msym c
  let S := Ssym c
  let B := Bsym c
  let MULS := MULSsym c
  let bIdx := if bOut then 1 else 0
  let base := symAccBase c w bIdx
  let tabBase := symTabBase c w T
  let idx := a * S + b
  let cb := base + B + idx * ACCCELLsym c
  let accAt := if idx = 0 then base else base + B + (idx - 1) * ACCCELLsym c + 3 * MULS
  let mul1 := cb
  let mul2 := cb + MULS
  let mul3 := cb + 2 * MULS
  let nextAcc := cb + 3 * MULS
  let addCar := nextAcc + B
  let dReg := tabBase + symCellOff c a b
  let bin1Reg :=
    if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ M - w then binReg c (w - 1) (a - 1) else 0)
    else (if a ≤ w ∧ 0 < b ∧ b ≤ M - w then binReg c w a else 0)
  let bin2Reg :=
    if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ M - w then binReg c (M - w) b else 0)
    else (if a ≤ w ∧ 0 < b ∧ b ≤ M - w then binReg c (M - w - 1) (b - 1) else 0)
  mulRegG B dReg dReg mul1 ++
  mulRegG B bin1Reg bin2Reg mul2 ++
  mulRegG B (mulOut B mul2) (mulOut B mul1) mul3 ++
  addSubG B false accAt (mulOut B mul3) nextAcc addCar

private theorem symAccCellNG_spec {n : Nat} (c : QuantumCircuit n) {w : Nat} (hw : w ≤ n)
    (T : Nat) (hT : T ≤ Lsym c) (bOut : Bool) (D : Nat → Nat → Int)
    {a b : Nat} (ha : a < Ssym c) (hb : b < Ssym c) (accVal : Nat) (ek : Env)
    (hzk : ek 0 = false)
    (hkZ : ∀ j < Bsym c, ek j = false)
    (hkBin : ∀ r < Ssym c, ∀ k < Ssym c, ∀ j < Bsym c,
      ek (binReg c r k + j) = (toTC (Bsym c) (binom r k : Int)).testBit j)
    (hkTab : ∀ a' ≤ w, ∀ b' ≤ Msym c - w, ∀ j < Bsym c,
      ek (symTabBase c w T + symCellOff c a' b' + j) = (toTC (Bsym c) (D a' b')).testBit j)
    (hkAcc : ∀ j < Bsym c,
      ek ((if a * Ssym c + b = 0 then symAccBase c w (if bOut then 1 else 0)
        else symAccBase c w (if bOut then 1 else 0) + Bsym c + (a * Ssym c + b - 1) * ACCCELLsym c + 3 * MULSsym c) + j) =
        (toTC (Bsym c) (accVal : Int)).testBit j)
    (hkScr : ∀ i, symAccBase c w (if bOut then 1 else 0) + Bsym c + (a * Ssym c + b) * ACCCELLsym c ≤ i →
      i < symAccBase c w (if bOut then 1 else 0) + Bsym c + (a * Ssym c + b) * ACCCELLsym c + ACCCELLsym c → ek i = false) :
    let bIdx := if bOut then 1 else 0
    let base := symAccBase c w bIdx
    let cb := base + Bsym c + (a * Ssym c + b) * ACCCELLsym c
    let cellTerm : Nat :=
      if bOut then
        if 0 < a ∧ a ≤ w ∧ b ≤ Msym c - w then binom (w - 1) (a - 1) * binom (Msym c - w) b * (D a b).natAbs ^ 2 else 0
      else
        if a ≤ w ∧ 0 < b ∧ b ≤ Msym c - w then binom w a * binom (Msym c - w - 1) (b - 1) * (D a b).natAbs ^ 2 else 0
    let ek' := runN (Wsym c) (symAccCellNG c w T bOut a b) ek
    ek' 0 = false ∧
    (∀ j < Bsym c, ek' (cb + 3 * MULSsym c + j) = (toTC (Bsym c) ((accVal + cellTerm : Nat) : Int)).testBit j) ∧
    (∀ i, ¬(cb ≤ i ∧ i < cb + ACCCELLsym c) → ek' i = ek i) := by
  have hord := symLayout_order c
  let M := Msym c
  let S := Ssym c
  let B := Bsym c
  let C := Csym c
  let MULS := MULSsym c
  let bIdx := if bOut then 1 else 0
  let base := symAccBase c w bIdx
  let tabBase := symTabBase c w T
  let idx := a * S + b
  let cb := base + B + idx * ACCCELLsym c
  let accAt := if idx = 0 then base else base + B + (idx - 1) * ACCCELLsym c + 3 * MULS
  let mul1 := cb
  let mul2 := cb + MULS
  let mul3 := cb + 2 * MULS
  let nextAcc := cb + 3 * MULS
  let addCar := nextAcc + B
  let dReg := tabBase + symCellOff c a b
  have hMge : w ≤ M := by dsimp [M]; unfold Msym; omega
  have hAccEnd : base + ACCSTRIDEsym c ≤ Wsym c := by
    have hb1 : bIdx + 1 ≤ 2 := by dsimp [bIdx]; split <;> omega
    have hw1 : w + 1 ≤ n + 1 := by omega
    have h1 : (bIdx + 1) * ACCSTRIDEsym c ≤ 2 * ACCSTRIDEsym c := Nat.mul_le_mul_right _ hb1
    have h2 : (w + 1) * WSTRIDEsym c ≤ (n + 1) * WSTRIDEsym c := Nat.mul_le_mul_right _ hw1
    dsimp [base]; unfold symAccBase wBase WSTRIDEsym at *
    rw [Nat.succ_mul] at h1 h2; omega
  have hBBase : B ≤ base := by dsimp [B, base]; unfold symAccBase wBase; omega
  have hBinLtBase : ∀ r < S, ∀ k < S, binReg c r k + B ≤ base := by
    intro r hr k hk
    have := symCellOff_lt_TBYTES c hr hk
    dsimp [B, base]; unfold binReg symCellOff symAccBase wBase at *; omega
  have hTabLtBase : tabBase + TBYTESsym c ≤ base := by
    have hT1 : T + 1 ≤ Lsym c + 1 := by omega
    have hmul := Nat.mul_le_mul_right (STEPSTRIDEsym c) hT1
    dsimp [tabBase, base]; unfold symTabBase symAccBase STEPSTRIDEsym at *
    rw [Nat.succ_mul] at hmul; omega
  have hAccStride : ACCSTRIDEsym c = B + CELLSsym c * ACCCELLsym c + 4 * B + 4 * C + 1 := rfl
  have hAccCell : ACCCELLsym c = 3 * MULS + B + C := rfl
  have hidxLt : idx + 1 ≤ CELLSsym c := by
    have : (a + 1) * S ≤ S * S := Nat.mul_le_mul_right S ha
    rw [Nat.succ_mul] at this
    change a * S + b + 1 ≤ S * S; omega
  have hcbEnd : cb + ACCCELLsym c ≤ base + B + CELLSsym c * ACCCELLsym c := by
    have := Nat.mul_le_mul_right (ACCCELLsym c) hidxLt
    rw [Nat.succ_mul] at this
    change base + B + idx * ACCCELLsym c + ACCCELLsym c ≤ base + B + CELLSsym c * ACCCELLsym c
    omega
  have hcbW : cb + ACCCELLsym c ≤ Wsym c := by omega
  have haccAtLt : accAt + B ≤ cb := by
    dsimp [accAt, cb]
    by_cases h0 : idx = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have h2 : (idx - 1) * ACCCELLsym c + ACCCELLsym c = idx * ACCCELLsym c := by
        have : (idx - 1 + 1) * ACCCELLsym c = (idx - 1) * ACCCELLsym c + ACCCELLsym c := Nat.succ_mul (idx - 1) _
        rw [show idx - 1 + 1 = idx by omega] at this; omega
      omega
  have hdRegLt : dReg + B ≤ base := by
    have := symCellOff_lt_TBYTES c ha hb
    dsimp [dReg]; omega
  obtain ⟨dVal, hdVal⟩ : ∃ dVal : Int, (a ≤ w ∧ b ≤ M - w → dVal = D a b) ∧
      ∀ j < B, ek (dReg + j) = (toTC B dVal).testBit j := by
    by_cases hin : a ≤ w ∧ b ≤ M - w
    · exact ⟨D a b, fun _ => rfl, hkTab a hin.1 b hin.2⟩
    · obtain ⟨v, hv⟩ := env_as_toTC B dReg ek
      exact ⟨v, fun h => False.elim (hin h), hv⟩
  let bin1Reg :=
    if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ M - w then binReg c (w - 1) (a - 1) else 0)
    else (if a ≤ w ∧ 0 < b ∧ b ≤ M - w then binReg c w a else 0)
  let bin2Reg :=
    if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ M - w then binReg c (M - w) b else 0)
    else (if a ≤ w ∧ 0 < b ∧ b ≤ M - w then binReg c (M - w - 1) (b - 1) else 0)
  let b1Val : Nat :=
    if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ M - w then binom (w - 1) (a - 1) else 0)
    else (if a ≤ w ∧ 0 < b ∧ b ≤ M - w then binom w a else 0)
  let b2Val : Nat :=
    if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ M - w then binom (M - w) b else 0)
    else (if a ≤ w ∧ 0 < b ∧ b ≤ M - w then binom (M - w - 1) (b - 1) else 0)
  have hS_def : S = M + 1 := rfl
  have hbin1Lt : bin1Reg + B ≤ base := by
    dsimp only [bin1Reg]; cases bOut <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
    · exact hBinLtBase w (by omega) a (by omega)
    · omega
    · exact hBinLtBase (w - 1) (by omega) (a - 1) (by omega)
    · omega
  have hbin2Lt : bin2Reg + B ≤ base := by
    dsimp only [bin2Reg]; cases bOut <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
    · exact hBinLtBase (M - w - 1) (by omega) (b - 1) (by omega)
    · omega
    · exact hBinLtBase (M - w) (by omega) b (by omega)
    · omega
  have hbin1Eq : ∀ j < B, ek (bin1Reg + j) = (toTC B (b1Val : Int)).testBit j := by
    intro j hj
    dsimp only [bin1Reg, b1Val]; cases bOut <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
    · exact hkBin w (by omega) a (by omega) j hj
    · rw [Nat.zero_add, hkZ j hj]; simp [toTC_zero]
    · exact hkBin (w - 1) (by omega) (a - 1) (by omega) j hj
    · rw [Nat.zero_add, hkZ j hj]; simp [toTC_zero]
  have hbin2Eq : ∀ j < B, ek (bin2Reg + j) = (toTC B (b2Val : Int)).testBit j := by
    intro j hj
    dsimp only [bin2Reg, b2Val]; cases bOut <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
    · exact hkBin (M - w - 1) (by omega) (b - 1) (by omega) j hj
    · rw [Nat.zero_add, hkZ j hj]; simp [toTC_zero]
    · exact hkBin (M - w) (by omega) b (by omega) j hj
    · rw [Nat.zero_add, hkZ j hj]; simp [toTC_zero]
  have hmulOutLt : ∀ s, mulOut B s + B ≤ s + MULS := by
    intro s
    have h1 : MULS = (2 * B + 1) * B + B * (4 * B + 1) := rfl
    have h2 : mulOut B s = s + 2 * B * B := rfl
    have h3 : (2 * B + 1) * B = 2 * B * B + B := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hmulOutGe : ∀ s, s ≤ mulOut B s := fun s => by unfold mulOut; omega
  have hMS_eq : MULSTRIDE B = MULS := rfl
  have h4B1_eq : 4 * B + 1 = C := rfl
  have hcbBase : base ≤ cb := by dsimp [cb]; omega
  have h0cb : 0 < cb := by omega
  have hkScr' : ∀ i, cb ≤ i → i < cb + ACCCELLsym c → ek i = false := hkScr
  have hkAcc' : ∀ j < B, ek (accAt + j) = (toTC B (accVal : Int)).testBit j := hkAcc
  have hm1 := mulRegG_spec (W := Wsym c) (B := B) (xBase := dReg) (yBase := dReg) (scrBase := mul1)
    dVal dVal ek hzk (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) hdVal.2 hdVal.2
    (fun j hj => hkScr' (mul1 + j) (by omega) (by omega))
  let e1 := runN (Wsym c) (mulRegG B dReg dReg mul1) ek
  have hz1 : e1 0 = false := by dsimp [e1]; rw [hm1.2 0 (by omega)]; exact hzk
  have hm2 := mulRegG_spec (W := Wsym c) (B := B) (xBase := bin1Reg) (yBase := bin2Reg) (scrBase := mul2)
    (b1Val : Int) (b2Val : Int) e1 hz1 (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega))
    (fun j hj => by dsimp [e1]; rw [hm1.2 _ (by omega)]; exact hbin1Eq j hj)
    (fun j hj => by dsimp [e1]; rw [hm1.2 _ (by omega)]; exact hbin2Eq j hj)
    (fun j hj => by dsimp [e1]; rw [hm1.2 _ (by omega)]; exact hkScr' (mul2 + j) (by omega) (by omega))
  let e2 := runN (Wsym c) (mulRegG B bin1Reg bin2Reg mul2) e1
  have hz2 : e2 0 = false := by dsimp [e2]; rw [hm2.2 0 (by omega)]; exact hz1
  have hm1o := hmulOutLt mul1; have hm1g := hmulOutGe mul1
  have hm2o := hmulOutLt mul2; have hm2g := hmulOutGe mul2
  have hm3o := hmulOutLt mul3; have hm3g := hmulOutGe mul3
  have hm3 := mulRegG_spec (W := Wsym c) (B := B) (xBase := mulOut B mul2) (yBase := mulOut B mul1) (scrBase := mul3)
    ((b1Val : Int) * (b2Val : Int)) (dVal * dVal) e2 hz2
    (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega))
    hm2.1
    (fun j hj => by dsimp [e2]; rw [hm2.2 _ (by omega)]; exact hm1.1 j hj)
    (fun j hj => by
      dsimp [e2]; rw [hm2.2 _ (by omega)]; dsimp [e1]; rw [hm1.2 _ (by omega)]
      exact hkScr' (mul3 + j) (by omega) (by omega))
  let e3 := runN (Wsym c) (mulRegG B (mulOut B mul2) (mulOut B mul1) mul3) e2
  have hz3 : e3 0 = false := by dsimp [e3]; rw [hm3.2 0 (by omega)]; exact hz2
  have hadd := addSubG_spec (W := Wsym c) (B := B) false accAt (mulOut B mul3) nextAcc addCar
    (accVal : Int) (((b1Val : Int) * (b2Val : Int)) * (dVal * dVal)) e3 hz3
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (fun j hj => by
      dsimp [e3]; rw [hm3.2 _ (by omega)]; dsimp [e2]; rw [hm2.2 _ (by omega)]
      dsimp [e1]; rw [hm1.2 _ (by omega)]; exact hkAcc' j hj)
    hm3.1
    (fun j hj => by
      dsimp [e3]; rw [hm3.2 _ (by omega)]; dsimp [e2]; rw [hm2.2 _ (by omega)]
      dsimp [e1]; rw [hm1.2 _ (by omega)]; exact hkScr' (nextAcc + j) (by omega) (by omega))
    (fun j hj => by
      dsimp [e3]; rw [hm3.2 _ (by omega)]; dsimp [e2]; rw [hm2.2 _ (by omega)]
      dsimp [e1]; rw [hm1.2 _ (by omega)]; exact hkScr' (addCar + j) (by omega) (by omega))
  have hprod : ((b1Val : Int) * (b2Val : Int)) * (dVal * dVal) =
      ((if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ M - w then binom (w - 1) (a - 1) * binom (M - w) b * (D a b).natAbs ^ 2 else 0)
        else (if a ≤ w ∧ 0 < b ∧ b ≤ M - w then binom w a * binom (M - w - 1) (b - 1) * (D a b).natAbs ^ 2 else 0) : Nat) : Int) := by
    dsimp [b1Val, b2Val]
    cases bOut with
    | true =>
      simp only [↓reduceIte]
      by_cases hc : 0 < a ∧ a ≤ w ∧ b ≤ M - w
      · simp only [hc]
        rw [hdVal.1 ⟨hc.2.1, hc.2.2⟩, int_mul_self_eq_natAbs_sq]
        push_cast; rfl
      · simp [hc]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hc : a ≤ w ∧ 0 < b ∧ b ≤ M - w
      · simp only [hc]
        rw [hdVal.1 ⟨hc.1, hc.2.2⟩, int_mul_self_eq_natAbs_sq]
        push_cast; rfl
      · simp [hc]
  have hrunCell : runN (Wsym c) (symAccCellNG c w T bOut a b) ek =
      runN (Wsym c) (addSubG B false accAt (mulOut B mul3) nextAcc addCar) e3 := by
    unfold symAccCellNG
    rw [runN_append, runN_append, runN_append]
  rw [hrunCell]
  refine ⟨?_, ?_, ?_⟩
  · rw [hadd.2 0 (by omega) (by omega)]; exact hz3
  · intro j hj
    rw [hadd.1 j hj]
    simp only [Bool.false_eq_true, ↓reduceIte, hprod]
    push_cast; rfl
  · intro i hni
    have hni' : ¬(cb ≤ i ∧ i < cb + ACCCELLsym c) := hni
    rw [hadd.2 i (by omega) (by omega)]
    dsimp [e3]; rw [hm3.2 i (by omega)]
    dsimp [e2]; rw [hm2.2 i (by omega)]
    dsimp [e1]; rw [hm1.2 i (by omega)]

private theorem runN_flatMap_range {W : Nat} (k : Nat) (f : Nat → List NG)
    (Inv : Nat → Env → Prop) (e : Env) (h0 : Inv 0 e)
    (hstep : ∀ i < k, ∀ ei, Inv i ei → Inv (i + 1) (runN W (f i) ei)) :
    Inv k (runN W ((List.range k).flatMap f) e) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
    exact hstep k (Nat.lt_succ_self k) _ (ih (fun i hi ei hI => hstep i (Nat.lt_succ_of_lt hi) ei hI))

private theorem symAccLoopNG_spec {n : Nat} (c : QuantumCircuit n) {w : Nat} (hw : w ≤ n)
    (T : Nat) (hT : T ≤ Lsym c) (bOut : Bool) (D : Nat → Nat → Int) (e : Env)
    (hz : e 0 = false)
    (heZero : ∀ j < Bsym c, e j = false)
    (heBin : ∀ r < Ssym c, ∀ k < Ssym c, ∀ j < Bsym c,
      e (binReg c r k + j) = (toTC (Bsym c) (binom r k : Int)).testBit j)
    (heTab : ∀ a ≤ w, ∀ b ≤ Msym c - w, ∀ j < Bsym c,
      e (symTabBase c w T + symCellOff c a b + j) = (toTC (Bsym c) (D a b)).testBit j)
    (heScr : ∀ i, symAccBase c w (if bOut then 1 else 0) ≤ i →
      i < symAccBase c w (if bOut then 1 else 0) + ACCSTRIDEsym c → e i = false) :
    let bIdx := if bOut then 1 else 0
    let base := symAccBase c w bIdx
    let tailBase := base + Bsym c + CELLSsym c * ACCCELLsym c
    let accFin := if CELLSsym c = 0 then base else base + Bsym c + (CELLSsym c - 1) * ACCCELLsym c + 3 * MULSsym c
    let eLoop := runN (Wsym c) ((List.range (Ssym c)).flatMap fun a =>
      (List.range (Ssym c)).flatMap fun b => symAccCellNG c w T bOut a b) e
    eLoop 0 = false ∧
    (∀ j < Bsym c, eLoop (accFin + j) = (toTC (Bsym c) (symAcceptWeight (Msym c) w bOut D : Int)).testBit j) ∧
    (∀ i, ¬(base + Bsym c ≤ i ∧ i < tailBase) → eLoop i = e i) := by
  have hord := symLayout_order c
  let M := Msym c
  let S := Ssym c
  let B := Bsym c
  let C := Csym c
  let MULS := MULSsym c
  let bIdx := if bOut then 1 else 0
  let base := symAccBase c w bIdx
  let tabBase := symTabBase c w T
  let cellBase (idx : Nat) : Nat := base + B + idx * ACCCELLsym c
  let accAt (idx : Nat) : Nat := if idx = 0 then base else cellBase (idx - 1) + 3 * MULS
  let tailBase := base + B + CELLSsym c * ACCCELLsym c
  have hMge : w ≤ M := by dsimp [M]; unfold Msym; omega
  have hAccStride : ACCSTRIDEsym c = B + CELLSsym c * ACCCELLsym c + 4 * B + 4 * C + 1 := rfl
  have hBBase : B ≤ base := by dsimp [B, base]; unfold symAccBase wBase; omega
  have hBinLtBase : ∀ r < S, ∀ k < S, binReg c r k + B ≤ base := by
    intro r hr k hk
    have := symCellOff_lt_TBYTES c hr hk
    dsimp [B, base]; unfold binReg symCellOff symAccBase wBase at *; omega
  have hTabLtBase : tabBase + TBYTESsym c ≤ base := by
    have hT1 : T + 1 ≤ Lsym c + 1 := by omega
    have hmul := Nat.mul_le_mul_right (STEPSTRIDEsym c) hT1
    dsimp [tabBase, base]; unfold symTabBase symAccBase STEPSTRIDEsym at *
    rw [Nat.succ_mul] at hmul; omega
  have heScr' : ∀ i, base ≤ i → i < base + ACCSTRIDEsym c → e i = false := heScr
  let cellTerm (a b : Nat) : Nat :=
    if bOut then
      if 0 < a ∧ a ≤ w ∧ b ≤ M - w then binom (w - 1) (a - 1) * binom (M - w) b * (D a b).natAbs ^ 2 else 0
    else
      if a ≤ w ∧ 0 < b ∧ b ≤ M - w then binom w a * binom (M - w - 1) (b - 1) * (D a b).natAbs ^ 2 else 0
  let rowSum (a : Nat) : Nat := (List.range S).foldl (fun acc2 b => acc2 + cellTerm a b) 0
  let outerInv (a : Nat) (ea : Env) : Prop :=
    ea 0 = false ∧
    (∀ i, ¬(base + B ≤ i ∧ i < cellBase (a * S)) → ea i = e i) ∧
    (∀ j < B, ea (accAt (a * S) + j) = (toTC B (((List.range a).foldl (fun acc r => acc + rowSum r) 0 : Nat) : Int)).testBit j)
  have hOuter0 : outerInv 0 e := by
    refine ⟨hz, fun _ _ => rfl, fun j hj => ?_⟩
    simp only [Nat.zero_mul, List.range_zero, List.foldl_nil, accAt, ↓reduceIte]
    rw [heScr' (base + j) (by omega) (by omega)]
    simp [toTC_zero]
  have hOuter := runN_flatMap_range (W := Wsym c) S
    (fun a => (List.range S).flatMap (fun b => symAccCellNG c w T bOut a b)) outerInv e hOuter0 (by
      intro a ha ea ⟨hza, hfra, hacca⟩
      let accA := (List.range a).foldl (fun acc r => acc + rowSum r) 0
      let innerInv (b : Nat) (eb : Env) : Prop :=
        eb 0 = false ∧
        (∀ i, ¬(cellBase (a * S) ≤ i ∧ i < cellBase (a * S + b)) → eb i = ea i) ∧
        (∀ j < B, eb (accAt (a * S + b) + j) =
          (toTC B ((accA + (List.range b).foldl (fun acc2 k => acc2 + cellTerm a k) 0 : Nat) : Int)).testBit j)
      have hInner0 : innerInv 0 ea := ⟨hza, fun _ _ => rfl, by simpa [accA] using hacca⟩
      have hInner := runN_flatMap_range (W := Wsym c) S (fun b => symAccCellNG c w T bOut a b) innerInv ea hInner0 (by
        intro b hb eb ⟨hzb, hfrb, haccb⟩
        have hcbBase : base + B ≤ cellBase (a * S) := by dsimp [cellBase]; omega
        have hcbMono : cellBase (a * S) ≤ cellBase (a * S + b) := by
          dsimp [cellBase]
          have := Nat.mul_le_mul_right (ACCCELLsym c) (show a * S ≤ a * S + b by omega)
          omega
        have hidxLt : a * S + b + 1 ≤ CELLSsym c := by
          have : (a + 1) * S ≤ S * S := Nat.mul_le_mul_right S ha
          rw [Nat.succ_mul] at this
          change a * S + b + 1 ≤ S * S; omega
        have hcbEnd : cellBase (a * S + b) + ACCCELLsym c ≤ tailBase := by
          have := Nat.mul_le_mul_right (ACCCELLsym c) hidxLt
          rw [Nat.succ_mul] at this
          change base + B + (a * S + b) * ACCCELLsym c + ACCCELLsym c ≤ base + B + CELLSsym c * ACCCELLsym c
          omega
        have hstep := symAccCellNG_spec c hw T hT bOut D ha hb
          (accA + (List.range b).foldl (fun acc2 k => acc2 + cellTerm a k) 0) eb hzb
          (fun j hj => by
            rw [hfrb j (by omega), hfra j (by omega)]
            exact heZero j hj)
          (fun r hr k hk j hj => by
            have := hBinLtBase r hr k hk
            rw [hfrb _ (by omega), hfra _ (by omega)]
            exact heBin r hr k hk j hj)
          (fun a' ha' b' hb' j hj => by
            have := symCellOff_lt_TBYTES c (show a' < S by dsimp [S]; unfold Ssym; omega) (show b' < S by dsimp [S]; unfold Ssym; omega)
            rw [hfrb _ (by omega), hfra _ (by omega)]
            exact heTab a' ha' b' hb' j hj)
          haccb
          (fun i hi1 hi2 => by
            have hi1' : cellBase (a * S + b) ≤ i := hi1
            have hi2' : i < cellBase (a * S + b) + ACCCELLsym c := hi2
            rw [hfrb i (by omega), hfra i (by omega)]
            exact heScr' i (by omega) (by dsimp [tailBase] at hcbEnd; omega))
        have hnxt : cellBase (a * S + (b + 1)) = cellBase (a * S + b) + ACCCELLsym c := by
          have h1 : (a * S + (b + 1)) * ACCCELLsym c = (a * S + b) * ACCCELLsym c + ACCCELLsym c := by
            rw [← Nat.add_assoc]; exact Nat.succ_mul (a * S + b) (ACCCELLsym c)
          change base + B + (a * S + (b + 1)) * ACCCELLsym c = base + B + (a * S + b) * ACCCELLsym c + ACCCELLsym c
          omega
        refine ⟨hstep.1, ?_, ?_⟩
        · intro i hni
          have hniCell : ¬(cellBase (a * S + b) ≤ i ∧ i < cellBase (a * S + b) + ACCCELLsym c) := by omega
          rw [hstep.2.2 i hniCell]
          exact hfrb i (by omega)
        · intro j hj
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← Nat.add_assoc]
          have haccNext : accAt (a * S + b + 1) = cellBase (a * S + b) + 3 * MULS := by
            change (if a * S + b + 1 = 0 then base else cellBase (a * S + b + 1 - 1) + 3 * MULS) = _
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [haccNext, ← Nat.add_assoc]
          exact hstep.2.1 j hj)
      have heq : (a + 1) * S = a * S + S := Nat.succ_mul a S
      refine ⟨hInner.1, ?_, ?_⟩
      · intro i hni
        have hba : base + B ≤ cellBase (a * S) := by dsimp [cellBase]; omega
        rw [hInner.2.1 i (by rw [← heq]; intro h; exact hni ⟨by omega, h.2⟩)]
        exact hfra i (by
          have : cellBase (a * S) ≤ cellBase ((a + 1) * S) := by
            dsimp [cellBase]
            have := Nat.mul_le_mul_right (ACCCELLsym c) (show a * S ≤ (a + 1) * S by rw [heq]; omega)
            omega
          omega)
      · intro j hj
        rw [heq, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact hInner.2.2 j hj)
  refine ⟨hOuter.1, ?_, ?_⟩
  · intro j hj
    have hC : CELLSsym c = S * S := rfl
    have hTot : (List.range S).foldl (fun acc r => acc + rowSum r) 0 = symAcceptWeight M w bOut D :=
      (symAcceptWeight_eq_grid hMge bOut D).symm
    have hEq := hOuter.2.2 j hj
    rw [hTot] at hEq
    simpa only [hC] using hEq
  · intro i hni
    exact hOuter.2.1 i (by change ¬(base + B ≤ i ∧ i < base + B + (S * S) * ACCCELLsym c); exact hni)


private theorem symTailCore_spec (W B C accFin tailBase ans k accTot : Nat)
    (hC : C = 4 * B + 1) (hB1 : 1 ≤ B) (hk : k < B)
    (h0acc : 0 < accFin) (haccTail : accFin + B ≤ tailBase)
    (hans : ans = tailBase + 4 * B + 4 * C) (hW : tailBase + 4 * B + 4 * C + 1 ≤ W)
    (h3lt : 3 * accTot < 2 ^ (B - 1)) (hpowlt : 2 ^ k < 2 ^ (B - 1))
    (eLoop : Env) (hzL : eLoop 0 = false)
    (hLoopAcc : ∀ j < B, eLoop (accFin + j) = (toTC B (accTot : Int)).testBit j)
    (hLoopTail : ∀ i, tailBase ≤ i → i < tailBase + 4 * B + 4 * C + 1 → eLoop i = false) :
    let tailNG : List NG :=
      addSubG B false accFin accFin tailBase (tailBase + 4 * B) ++
      addSubG B false tailBase accFin (tailBase + B) (tailBase + 4 * B + C) ++
      (if k < B then notG (tailBase + 2 * B + k) else []) ++
      addSubG B true (tailBase + B) (tailBase + 2 * B) (tailBase + 3 * B) (tailBase + 4 * B + 2 * C) ++
      notG ans ++
      copyG (tailBase + 3 * B + (B - 1)) ans
    let e' := runN W tailNG eLoop
    e' 0 = false ∧
    e' ans = decide (3 * accTot ≥ 2 ^ k) ∧
    (∀ i, ¬(tailBase ≤ i ∧ i < tailBase + 4 * B + 4 * C + 1) → e' i = eLoop i) := by
  have h2acc := addSubG_spec (W := W) (B := B) false accFin accFin tailBase (tailBase + 4 * B)
    (accTot : Int) (accTot : Int) eLoop hzL
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    hLoopAcc hLoopAcc
    (fun j hj => hLoopTail (tailBase + j) (by omega) (by omega))
    (fun j hj => hLoopTail (tailBase + 4 * B + j) (by omega) (by omega))
  set eT1 := runN W (addSubG B false accFin accFin tailBase (tailBase + 4 * B)) eLoop
  have hzT1 : eT1 0 = false := (h2acc.2 0 (by omega) (by omega)).trans hzL
  have h3acc := addSubG_spec (W := W) (B := B) false tailBase accFin (tailBase + B) (tailBase + 4 * B + C)
    ((accTot : Int) + (accTot : Int)) (accTot : Int) eT1 hzT1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (by intro j hj; simpa using h2acc.1 j hj)
    (fun j hj => (h2acc.2 (accFin + j) (by omega) (by omega)).trans (hLoopAcc j hj))
    (fun j hj => (h2acc.2 (tailBase + B + j) (by omega) (by omega)).trans (hLoopTail (tailBase + B + j) (by omega) (by omega)))
    (fun j hj => (h2acc.2 (tailBase + 4 * B + C + j) (by omega) (by omega)).trans (hLoopTail (tailBase + 4 * B + C + j) (by omega) (by omega)))
  set eT2 := runN W (addSubG B false tailBase accFin (tailBase + B) (tailBase + 4 * B + C)) eT1
  have hzT2 : eT2 0 = false := (h3acc.2 0 (by omega) (by omega)).trans hzT1
  set eT3 := runN W (notG (tailBase + 2 * B + k)) eT2
  have hT3_run : ∀ i, eT3 i = if i = tailBase + 2 * B + k then !eT2 i else eT2 i := fun i => by
    dsimp [eT3]; rw [notG_run (W := W) eT2 hzT2 (by omega) (by omega)]; split <;> simp [*]
  have hzT3 : eT3 0 = false := by rw [hT3_run 0]; split; omega; exact hzT2
  have hThreshBits : ∀ j < B, eT3 (tailBase + 2 * B + j) = (toTC B ((2 ^ k : Nat) : Int)).testBit j := by
    intro j hj
    rw [hT3_run (tailBase + 2 * B + j), toTC_pow2_testBit hk j]
    have he2 : eT2 (tailBase + 2 * B + j) = false :=
      (h3acc.2 (tailBase + 2 * B + j) (by omega) (by omega)).trans
        ((h2acc.2 (tailBase + 2 * B + j) (by omega) (by omega)).trans
          (hLoopTail (tailBase + 2 * B + j) (by omega) (by omega)))
    rw [he2]
    by_cases hjk : j = k <;> simp [hjk]
  have hDiff := addSubG_spec (W := W) (B := B) true (tailBase + B) (tailBase + 2 * B) (tailBase + 3 * B) (tailBase + 4 * B + 2 * C)
    (((accTot : Int) + (accTot : Int)) + (accTot : Int)) ((2 ^ k : Nat) : Int) eT3 hzT3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (fun j hj => by
      have h3 : eT3 (tailBase + B + j) = eT2 (tailBase + B + j) := by rw [hT3_run]; split; omega; rfl
      rw [h3]; simpa using h3acc.1 j hj)
    hThreshBits
    (fun j hj => by
      have h3 : eT3 (tailBase + 3 * B + j) = eT2 (tailBase + 3 * B + j) := by rw [hT3_run]; split; omega; rfl
      exact h3.trans ((h3acc.2 (tailBase + 3 * B + j) (by omega) (by omega)).trans
        ((h2acc.2 (tailBase + 3 * B + j) (by omega) (by omega)).trans (hLoopTail (tailBase + 3 * B + j) (by omega) (by omega)))))
    (fun j hj => by
      have h3 : eT3 (tailBase + 4 * B + 2 * C + j) = eT2 (tailBase + 4 * B + 2 * C + j) := by rw [hT3_run]; split; omega; rfl
      exact h3.trans ((h3acc.2 (tailBase + 4 * B + 2 * C + j) (by omega) (by omega)).trans
        ((h2acc.2 (tailBase + 4 * B + 2 * C + j) (by omega) (by omega)).trans (hLoopTail (tailBase + 4 * B + 2 * C + j) (by omega) (by omega)))))
  set eT4 := runN W (addSubG B true (tailBase + B) (tailBase + 2 * B) (tailBase + 3 * B) (tailBase + 4 * B + 2 * C)) eT3
  have hzT4 : eT4 0 = false := (hDiff.2 0 (by omega) (by omega)).trans hzT3
  set eT5 := runN W (notG ans) eT4
  have hT5_run : ∀ i, eT5 i = if i = ans then !eT4 i else eT4 i := fun i => by
    dsimp [eT5]; rw [notG_run (W := W) eT4 hzT4 (by omega) (by omega)]; split <;> simp [*]
  have hzT5 : eT5 0 = false := by rw [hT5_run 0]; split; omega; exact hzT4
  set eT6 := runN W (copyG (tailBase + 3 * B + (B - 1)) ans) eT5
  have hT6_run : ∀ i, eT6 i = if i = ans then (eT5 ans != eT5 (tailBase + 3 * B + (B - 1))) else eT5 i := fun i => by
    dsimp [eT6]; rw [copyG_run (W := W) eT5 hzT5 (by omega) (by omega) (by omega) (by omega)]
  have hrunTail : runN W
      (addSubG B false accFin accFin tailBase (tailBase + 4 * B) ++
       addSubG B false tailBase accFin (tailBase + B) (tailBase + 4 * B + C) ++
       (if k < B then notG (tailBase + 2 * B + k) else []) ++
       addSubG B true (tailBase + B) (tailBase + 2 * B) (tailBase + 3 * B) (tailBase + 4 * B + 2 * C) ++
       notG ans ++
       copyG (tailBase + 3 * B + (B - 1)) ans) eLoop = eT6 := by
    simp only [hk, ↓reduceIte, runN_append, eT6, eT5, eT4, eT3, eT2, eT1]
  have hMag : (((3 * accTot : Nat) : Int) - ((2 ^ k : Nat) : Int)).natAbs < 2 ^ (B - 1) := by
    by_cases hle : 2 ^ k ≤ 3 * accTot
    · have : ((3 * accTot : Nat) : Int) - ((2 ^ k : Nat) : Int) = ((3 * accTot - 2 ^ k : Nat) : Int) := by omega
      rw [this, Int.natAbs_natCast]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) h3lt
    · have : ((3 * accTot : Nat) : Int) - ((2 ^ k : Nat) : Int) = -((2 ^ k - 3 * accTot : Nat) : Int) := by omega
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hpowlt
  rw [hrunTail]
  refine ⟨?_, ?_, ?_⟩
  · rw [hT6_run 0]; simp only [show ¬((0 : Nat) = ans) by omega, ↓reduceIte]; exact hzT5
  · rw [hT6_run ans, hT5_run ans, hT5_run (tailBase + 3 * B + (B - 1))]
    simp only [↓reduceIte, show ¬(tailBase + 3 * B + (B - 1) = ans) by omega]
    have hans0 : eT4 ans = false := by
      have h3 : eT3 ans = eT2 ans := by rw [hT3_run ans]; simp only [show ¬(ans = tailBase + 2 * B + k) by omega, ↓reduceIte]
      exact (hDiff.2 ans (by omega) (by omega)).trans
        (h3.trans ((h3acc.2 ans (by omega) (by omega)).trans
          ((h2acc.2 ans (by omega) (by omega)).trans (hLoopTail ans (by omega) (by omega)))))
    rw [hans0, Bool.not_false, Bool.true_bne]
    have hsign := hDiff.1 (B - 1) (by omega)
    simp only [↓reduceIte] at hsign
    have hvalEq : (((accTot : Int) + (accTot : Int)) + (accTot : Int)) - ((2 ^ k : Nat) : Int) =
        ((3 * accTot : Nat) : Int) - ((2 ^ k : Nat) : Int) := by omega
    rw [hvalEq] at hsign
    rw [hsign, toTC_signBit hB1 _ hMag]
    by_cases hge : 3 * accTot ≥ 2 ^ k
    · have hlt : ¬(((3 * accTot : Nat) : Int) - ((2 ^ k : Nat) : Int) < 0) := by omega
      rw [decide_eq_true hge, decide_eq_false hlt]; rfl
    · have hlt : (((3 * accTot : Nat) : Int) - ((2 ^ k : Nat) : Int) < 0) := by omega
      rw [decide_eq_false hge, decide_eq_true hlt]; rfl
  · intro i hni
    rw [hT6_run i, hT5_run i]
    simp only [show ¬(i = ans) by omega, ↓reduceIte]
    have h4 : eT4 i = eT3 i := hDiff.2 i (by omega) (by omega)
    have h3 : eT3 i = eT2 i := by rw [hT3_run i]; simp only [show ¬(i = tailBase + 2 * B + k) by omega, ↓reduceIte]
    have h2 : eT2 i = eT1 i := h3acc.2 i (by omega) (by omega)
    have h1 : eT1 i = eLoop i := h2acc.2 i (by omega) (by omega)
    exact h4.trans (h3.trans (h2.trans h1))

private theorem symAccTailNG_spec {n : Nat} (c : QuantumCircuit n) {w : Nat} (hw : w ≤ n)
    (_T H : Nat) (hMH : Msym c * H ≤ Lsym c + Msym c)
    (bOut : Bool) (accTot : Nat) (hAccBound : accTot ≤ 2 ^ (3 * Msym c + 2 * Lsym c))
    (eLoop : Env)
    (hzL : eLoop 0 = false)
    (hLoopAcc : ∀ j < Bsym c,
      eLoop ((if CELLSsym c = 0 then symAccBase c w (if bOut then 1 else 0)
        else symAccBase c w (if bOut then 1 else 0) + Bsym c + (CELLSsym c - 1) * ACCCELLsym c + 3 * MULSsym c) + j) =
        (toTC (Bsym c) (accTot : Int)).testBit j)
    (hLoopTail : ∀ i, symAccBase c w (if bOut then 1 else 0) + Bsym c + CELLSsym c * ACCCELLsym c ≤ i →
      i < symAccBase c w (if bOut then 1 else 0) + ACCSTRIDEsym c → eLoop i = false) :
    let bIdx := if bOut then 1 else 0
    let base := symAccBase c w bIdx
    let tailBase := base + Bsym c + CELLSsym c * ACCCELLsym c
    let accFin := if CELLSsym c = 0 then base else base + Bsym c + (CELLSsym c - 1) * ACCCELLsym c + 3 * MULSsym c
    let tailNG : List NG :=
      addSubG (Bsym c) false accFin accFin tailBase (tailBase + 4 * Bsym c) ++
      addSubG (Bsym c) false tailBase accFin (tailBase + Bsym c) (tailBase + 4 * Bsym c + Csym c) ++
      (if Msym c * H + 1 < Bsym c then notG (tailBase + 2 * Bsym c + (Msym c * H + 1)) else []) ++
      addSubG (Bsym c) true (tailBase + Bsym c) (tailBase + 2 * Bsym c) (tailBase + 3 * Bsym c) (tailBase + 4 * Bsym c + 2 * Csym c) ++
      notG (symAnsWire c w bIdx) ++
      copyG (tailBase + 3 * Bsym c + (Bsym c - 1)) (symAnsWire c w bIdx)
    let e' := runN (Wsym c) tailNG eLoop
    e' 0 = false ∧
    e' (symAnsWire c w bIdx) = decide (3 * accTot ≥ 2 * 2 ^ (Msym c * H)) ∧
    (∀ i, ¬(tailBase ≤ i ∧ i < base + ACCSTRIDEsym c) → e' i = eLoop i) := by
  have hord := symLayout_order c
  let bIdx := if bOut then 1 else 0
  let base := symAccBase c w bIdx
  let tailBase := base + Bsym c + CELLSsym c * ACCCELLsym c
  let accFin := if CELLSsym c = 0 then base else base + Bsym c + (CELLSsym c - 1) * ACCCELLsym c + 3 * MULSsym c
  have hAccEnd : base + ACCSTRIDEsym c ≤ Wsym c := by
    have hb1 : bIdx + 1 ≤ 2 := by dsimp [bIdx]; split <;> omega
    have hw1 : w + 1 ≤ n + 1 := by omega
    have h1 : (bIdx + 1) * ACCSTRIDEsym c ≤ 2 * ACCSTRIDEsym c := Nat.mul_le_mul_right _ hb1
    have h2 : (w + 1) * WSTRIDEsym c ≤ (n + 1) * WSTRIDEsym c := Nat.mul_le_mul_right _ hw1
    dsimp [base]; unfold symAccBase wBase WSTRIDEsym at *
    rw [Nat.succ_mul] at h1 h2; omega
  have hEndEq : tailBase + 4 * Bsym c + 4 * Csym c + 1 = base + ACCSTRIDEsym c := by
    dsimp [tailBase]; unfold ACCSTRIDEsym; omega
  have h0Base : 0 < base := by dsimp [base]; unfold symAccBase wBase; omega
  have h0acc : 0 < accFin := by dsimp [accFin]; split <;> omega
  have haccTail : accFin + Bsym c ≤ tailBase := by
    have hpos : 0 < CELLSsym c := by unfold CELLSsym Ssym; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hne : CELLSsym c ≠ 0 := by omega
    have hEq : accFin = base + Bsym c + (CELLSsym c - 1) * ACCCELLsym c + 3 * MULSsym c := by
      dsimp [accFin]; simp [hne]
    have h2 : (CELLSsym c - 1 + 1) * ACCCELLsym c = (CELLSsym c - 1) * ACCCELLsym c + ACCCELLsym c :=
      Nat.succ_mul (CELLSsym c - 1) (ACCCELLsym c)
    rw [show CELLSsym c - 1 + 1 = CELLSsym c by omega] at h2
    have hCell : ACCCELLsym c = 3 * MULSsym c + Bsym c + Csym c := rfl
    dsimp [tailBase]; omega
  have h3lt : 3 * accTot < 2 ^ (Bsym c - 1) := by
    have h1 : 3 * accTot ≤ 3 * 2 ^ (3 * Msym c + 2 * Lsym c) := Nat.mul_le_mul_left 3 hAccBound
    have h2 : 3 * 2 ^ (3 * Msym c + 2 * Lsym c) < 4 * 2 ^ (3 * Msym c + 2 * Lsym c) :=
      Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
    have h3 : 4 * 2 ^ (3 * Msym c + 2 * Lsym c) = 2 ^ (3 * Msym c + 2 * Lsym c + 2) := by
      have : (4 : Nat) = 2 ^ 2 := by decide
      rw [this, ← Nat.pow_add, Nat.add_comm 2]
    have h4 : 2 ^ (3 * Msym c + 2 * Lsym c + 2) ≤ 2 ^ (Bsym c - 1) :=
      Nat.pow_le_pow_right (by decide) (by unfold Bsym; omega)
    omega
  have hpowlt : 2 ^ (Msym c * H + 1) < 2 ^ (Bsym c - 1) :=
    Nat.pow_lt_pow_right (by decide) (by unfold Bsym; omega)
  have hCore := symTailCore_spec (Wsym c) (Bsym c) (Csym c) accFin tailBase (symAnsWire c w bIdx)
    (Msym c * H + 1) accTot rfl (by unfold Bsym; omega) (by unfold Bsym; omega) h0acc haccTail
    (by dsimp [tailBase, base]; unfold symAnsWire; omega) (by omega)
    h3lt hpowlt eLoop hzL hLoopAcc (fun i h1 h2 => hLoopTail i h1 (hEndEq ▸ h2))
  have hpow2 : 2 * 2 ^ (Msym c * H) = 2 ^ (Msym c * H + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  refine ⟨hCore.1, ?_, fun i hni => hCore.2.2 i (fun h => hni ⟨h.1, hEndEq ▸ h.2⟩)⟩
  simpa only [hpow2] using hCore.2.1

theorem symAccBlockNG_spec {n : Nat} (c : QuantumCircuit n) {w : Nat} (hw : w ≤ n)
    (ops : List (SymOp (Msym c))) (hT : ops.length ≤ Lsym c)
    (hMH : Msym c * opsHCount ops ≤ Lsym c + Msym c)
    (bOut : Bool) (e : Env)
    (hz : e 0 = false)
    (heZero : ∀ j < Bsym c, e j = false)
    (heBin : ∀ r < Ssym c, ∀ k < Ssym c, ∀ j < Bsym c,
      e (binReg c r k + j) = (toTC (Bsym c) (binom r k : Int)).testBit j)
    (heTab : ∀ a ≤ w, ∀ b ≤ Msym c - w, ∀ j < Bsym c,
      e (symTabBase c w ops.length + symCellOff c a b + j) =
        (toTC (Bsym c) (runSymOps (Msym c) w ops a b)).testBit j)
    (heScr : ∀ i, symAccBase c w (if bOut then 1 else 0) ≤ i →
      i < symAccBase c w (if bOut then 1 else 0) + ACCSTRIDEsym c → e i = false) :
    let bIdx := if bOut then 1 else 0
    let e' := runN (Wsym c) (symAccBlockNG c w ops.length (opsHCount ops) bOut) e
    e' 0 = false ∧
    e' (symAnsWire c w bIdx) =
      decide (3 * symAcceptWeight (Msym c) w bOut (runSymOps (Msym c) w ops) ≥
        2 * 2 ^ (Msym c * opsHCount ops)) ∧
    (∀ i, ¬(symAccBase c w bIdx ≤ i ∧ i < symAccBase c w bIdx + ACCSTRIDEsym c) → e' i = e i) := by
  let M := Msym c
  let S := Ssym c
  let B := Bsym c
  let C := Csym c
  let MULS := MULSsym c
  let T := ops.length
  let H := opsHCount ops
  let D := runSymOps M w ops
  let bIdx := if bOut then 1 else 0
  let base := symAccBase c w bIdx
  let tailBase := base + B + CELLSsym c * ACCCELLsym c
  let accFin := if CELLSsym c = 0 then base else base + B + (CELLSsym c - 1) * ACCCELLsym c + 3 * MULS
  have hMge : w ≤ M := by dsimp [M]; unfold Msym; omega
  have hAccStride : ACCSTRIDEsym c = B + CELLSsym c * ACCCELLsym c + 4 * B + 4 * C + 1 := rfl
  have hLoop := symAccLoopNG_spec c hw T hT bOut D e hz heZero heBin heTab heScr
  let eLoop := runN (Wsym c) ((List.range S).flatMap fun a => (List.range S).flatMap fun b => symAccCellNG c w T bOut a b) e
  have hAccBound : symAcceptWeight M w bOut D ≤ 2 ^ (3 * M + 2 * Lsym c) := by
    have h1 := symAcceptWeight_le hMge bOut ops
    have h2 : (2 ^ (M * H)) ^ 2 = 2 ^ (2 * (M * H)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have h3 : 2 ^ M * 2 ^ (2 * (M * H)) = 2 ^ (M + 2 * (M * H)) := by rw [← Nat.pow_add]
    have hMH' : M * H ≤ Lsym c + M := hMH
    have h4 : 2 ^ (M + 2 * (M * H)) ≤ 2 ^ (3 * M + 2 * Lsym c) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [D]; rw [h2, h3] at h1; exact Nat.le_trans h1 h4
  have hTail := symAccTailNG_spec c hw T H hMH bOut (symAcceptWeight M w bOut D) hAccBound eLoop
    hLoop.1 hLoop.2.1 (fun i hi1 hi2 => (hLoop.2.2 i (by omega)).trans (heScr i (by dsimp [tailBase, base, bIdx] at *; omega) hi2))
  have hRun : runN (Wsym c) (symAccBlockNG c w T H bOut) e =
      runN (Wsym c)
        (addSubG B false accFin accFin tailBase (tailBase + 4 * B) ++
         addSubG B false tailBase accFin (tailBase + B) (tailBase + 4 * B + C) ++
         (if M * H + 1 < B then notG (tailBase + 2 * B + (M * H + 1)) else []) ++
         addSubG B true (tailBase + B) (tailBase + 2 * B) (tailBase + 3 * B) (tailBase + 4 * B + 2 * C) ++
         notG (symAnsWire c w bIdx) ++
         copyG (tailBase + 3 * B + (B - 1)) (symAnsWire c w bIdx)) eLoop := by
    have hL : symAccBlockNG c w T H bOut =
        ((List.range S).flatMap fun a => (List.range S).flatMap fun b => symAccCellNG c w T bOut a b) ++
        addSubG B false accFin accFin tailBase (tailBase + 4 * B) ++
        addSubG B false tailBase accFin (tailBase + B) (tailBase + 4 * B + C) ++
        (if M * H + 1 < B then notG (tailBase + 2 * B + (M * H + 1)) else []) ++
        addSubG B true (tailBase + B) (tailBase + 2 * B) (tailBase + 3 * B) (tailBase + 4 * B + 2 * C) ++
        notG (symAnsWire c w bIdx) ++
        copyG (tailBase + 3 * B + (B - 1)) (symAnsWire c w bIdx) := rfl
    rw [hL]
    simp only [runN_append]
    rfl
  dsimp only
  rw [hRun]
  refine ⟨hTail.1, hTail.2.1, fun i hni => ?_⟩
  exact (hTail.2.2 i (by dsimp [tailBase, base, bIdx] at *; omega)).trans
    (hLoop.2.2 i (by dsimp [tailBase, base, bIdx] at *; omega))

theorem symWeightBlockNG_spec {n : Nat} (c : QuantumCircuit n) {w : Nat} (hw : w ≤ n)
    (ops : List (SymOp (Msym c))) (hT : ops.length ≤ Lsym c)
    (hMH : Msym c * opsHCount ops ≤ Lsym c + Msym c)
    (x : Bits n) (e : Env)
    (hz : e 0 = false)
    (heZero : ∀ j < Bsym c, e j = false)
    (heHW : e (hwWire c n w) = decide (hammingWeight x = w))
    (heOut : e (outBitWire c) = (x.padZeros c.ancillas).get c.output)
    (heNotOut : e (notOutWire c) = !((x.padZeros c.ancillas).get c.output))
    (heBin : ∀ r < Ssym c, ∀ k < Ssym c, ∀ j < Bsym c,
      e (binReg c r k + j) = (toTC (Bsym c) (binom r k : Int)).testBit j)
    (heSlice : ∀ i, wBase c w ≤ i → i < wBase c (w + 1) → e i = false) :
    let e' := runN (Wsym c) (symWeightBlockNG c w ops) e
    let s := x.padZeros c.ancillas
    let ansW := decide (3 * symAcceptWeight (Msym c) w (s.get c.output) (runSymOps (Msym c) w ops) ≥
      2 * 2 ^ (Msym c * opsHCount ops))
    e' 0 = false ∧
    e' (OUTsym c) = (e (OUTsym c) != (decide (hammingWeight x = w) && ansW)) ∧
    (∀ i, i ≠ OUTsym c → ¬(wBase c w ≤ i ∧ i < wBase c (w + 1)) → e' i = e i) := by
  have hord := symLayout_order c
  let M := Msym c
  let B := Bsym c
  let T := ops.length
  let H := opsHCount ops
  let s := x.padZeros c.ancillas
  have hMge : w ≤ M := by dsimp [M]; unfold Msym; omega
  have hwEnd : wBase c (w + 1) ≤ OUTsym c := by
    unfold wBase OUTsym
    have := Nat.mul_le_mul_right (WSTRIDEsym c) (show w + 1 ≤ n + 1 by omega)
    omega
  have hwSucc : wBase c (w + 1) = wBase c w + WSTRIDEsym c := by
    unfold wBase; rw [Nat.succ_mul]; omega
  have hwBaseGe : SIMBASEsym c ≤ wBase c w := by unfold wBase; omega
  have h0wBase : 0 < wBase c w := by omega
  have hinitWire : symTabBase c w 0 + symCellOff c w 0 < wBase c (w + 1) := by
    have h1 := symCellOff_lt_TBYTES c (show w < Ssym c by unfold Ssym; omega) (show 0 < Ssym c by unfold Ssym; omega)
    have h2 : symTabBase c w 0 = wBase c w := by unfold symTabBase; simp
    have h3 : TBYTESsym c ≤ WSTRIDEsym c := by
      unfold WSTRIDEsym STEPSTRIDEsym
      have : 1 * (TBYTESsym c + OPSCRsym c) ≤ (Lsym c + 1) * (TBYTESsym c + OPSCRsym c) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  let e1 := runN (Wsym c) (notG (symTabBase c w 0 + symCellOff c w 0)) e
  have he1 : ∀ i, e1 i = if i = symTabBase c w 0 + symCellOff c w 0 then !e i else e i := fun i => by
    dsimp [e1]
    rw [notG_run (W := Wsym c) e hz (by omega) (by unfold symTabBase; omega)]
    split <;> simp [*]
  have hz1 : e1 0 = false := by rw [he1 0]; simp [show (0 : Nat) ≠ symTabBase c w 0 + symCellOff c w 0 by unfold symTabBase; omega, hz]
  have he1Init : ∀ a ≤ w, ∀ b ≤ M - w, ∀ j < B,
      e1 (symTabBase c w 0 + symCellOff c a b + j) = (toTC B (initBiTable w a b)).testBit j := by
    intro a ha b hb j hj
    rw [he1]
    have hltW : symTabBase c w 0 + symCellOff c a b + j < wBase c (w + 1) := by
      have h1 := symCellOff_lt_TBYTES c (show a < Ssym c by unfold Ssym; omega) (show b < Ssym c by unfold Ssym; omega)
      have h2 : symTabBase c w 0 = wBase c w := by unfold symTabBase; simp
      have h3 : TBYTESsym c ≤ WSTRIDEsym c := by
        unfold WSTRIDEsym STEPSTRIDEsym
        have := Nat.mul_le_mul_right (TBYTESsym c + OPSCRsym c) (show 1 ≤ Lsym c + 1 by omega)
        omega
      omega
    have hzero : e (symTabBase c w 0 + symCellOff c a b + j) = false :=
      heSlice _ (by unfold symTabBase; omega) hltW
    rw [hzero]
    by_cases hwb : a = w ∧ b = 0
    · rcases hwb with ⟨rfl, rfl⟩
      have hinit1 : initBiTable a a 0 = 1 := by unfold initBiTable; simp
      rw [hinit1]
      have h1 : toTC B (1 : Int) = 1 := by
        unfold toTC
        have : (1 : Int) % ((2 ^ B : Nat) : Int) = 1 := by
          have : 1 < 2 ^ B := Nat.one_lt_pow (by omega) (by decide)
          exact_mod_cast Nat.mod_eq_of_lt this
        rw [this]; rfl
      rw [h1]
      cases j with
      | zero => simp
      | succ j' =>
        simp only [show symTabBase c a 0 + symCellOff c a 0 + (j' + 1) ≠ symTabBase c a 0 + symCellOff c a 0 by omega,
          ↓reduceIte, Nat.testBit_succ]
        simp
    · have hne : symTabBase c w 0 + symCellOff c a b + j ≠ symTabBase c w 0 + symCellOff c w 0 := by
        have hdisj := symCellOff_disj c (a1 := a) (b1 := b) (a2 := w) (b2 := 0)
          (show b < Ssym c by unfold Ssym; omega) (show 0 < Ssym c by unfold Ssym; omega)
          (by by_cases h1 : a = w
              · right; intro h2; exact hwb ⟨h1, h2⟩
              · left; exact h1)
        rcases hdisj with hle | hge <;> omega
      simp only [hne, ↓reduceIte]
      unfold initBiTable
      have hcond : ¬(a = w ∧ b = 0) := hwb
      simp [hcond, toTC_zero]
  have hAll := symAllOpsNG_spec c hw ops 0 (by simpa using hT) (initBiTable w) e1 hz1
    (fun j hj => by rw [he1 j]; simp only [show j ≠ symTabBase c w 0 + symCellOff c w 0 by unfold symTabBase; omega, ↓reduceIte]; exact heZero j hj)
    he1Init
    (fun i hi1 hi2 => by
      have hne : i ≠ symTabBase c w 0 + symCellOff c w 0 := by
        have := symCellOff_lt_TBYTES c (show w < Ssym c by unfold Ssym; omega) (show 0 < Ssym c by unfold Ssym; omega)
        unfold symOpScr at hi1; omega
      rw [he1 i]; simp only [hne, ↓reduceIte]
      have hltEnd : symTabBase c w (0 + ops.length) + TBYTESsym c ≤ wBase c (w + 1) := by
        have hT1 : 0 + ops.length + 1 ≤ Lsym c + 1 := by omega
        have hmul := Nat.mul_le_mul_right (STEPSTRIDEsym c) hT1
        rw [Nat.succ_mul] at hmul
        have hS1 : STEPSTRIDEsym c = TBYTESsym c + OPSCRsym c := rfl
        have hW1 : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl
        have hTB : symTabBase c w (0 + ops.length) = wBase c w + (0 + ops.length) * STEPSTRIDEsym c := rfl
        omega
      have hscr0 : symOpScr c w 0 = wBase c w + TBYTESsym c := by unfold symOpScr symTabBase; simp
      exact heSlice i (by omega) (by omega))
  let e2 := runN (Wsym c) (symAllOpsNG c w 0 ops) e1
  have hOpsEndLeAcc0 : symTabBase c w (0 + T) + TBYTESsym c ≤ symAccBase c w 0 := by
    have hT1 : 0 + T + 1 ≤ Lsym c + 1 := by omega
    have := Nat.mul_le_mul_right (STEPSTRIDEsym c) hT1
    unfold symTabBase symAccBase STEPSTRIDEsym at *
    rw [Nat.succ_mul] at this; omega
  have he2Eq : ∀ i, ¬(wBase c w ≤ i ∧ i < symAccBase c w 0) → e2 i = e i := fun i hni => by
    have hscr0 : symOpScr c w 0 = wBase c w + TBYTESsym c := by unfold symOpScr symTabBase; simp
    have hEnd : symTabBase c w (0 + ops.length) + TBYTESsym c ≤ symAccBase c w 0 := hOpsEndLeAcc0
    dsimp [e2]; rw [hAll.2.2 i (by omega)]
    rw [he1 i]; simp only [show i ≠ symTabBase c w 0 + symCellOff c w 0 by
      have := symCellOff_lt_TBYTES c (show w < Ssym c by unfold Ssym; omega) (show 0 < Ssym c by unfold Ssym; omega)
      have h0le : symTabBase c w 0 + TBYTESsym c ≤ symAccBase c w 0 := by
        unfold symTabBase symAccBase STEPSTRIDEsym
        have := Nat.mul_le_mul_right (TBYTESsym c + OPSCRsym c) (show 1 ≤ Lsym c + 1 by omega)
        omega
      unfold symTabBase at *; omega, ↓reduceIte]
  have hAcc0Ge : wBase c w ≤ symAccBase c w 0 := by unfold symAccBase; omega
  have hAcc1Eq : symAccBase c w 1 = symAccBase c w 0 + ACCSTRIDEsym c := by unfold symAccBase; omega
  have hSel0Eq : symSelWire c w 0 = symAccBase c w 1 + ACCSTRIDEsym c := by unfold symSelWire symAccBase; omega
  have hSel1Eq : symSelWire c w 1 = symSelWire c w 0 + 1 := by unfold symSelWire; omega
  have hSel1Lt : symSelWire c w 1 < wBase c (w + 1) := by unfold symSelWire WSTRIDEsym at *; omega
  have hAccF := symAccBlockNG_spec c hw ops hT hMH false e2 hAll.1
    (fun j hj => by rw [he2Eq j (by omega)]; exact heZero j hj)
    (fun r hr k hk j hj => by
      have := symCellOff_lt_TBYTES c hr hk
      rw [he2Eq _ (by unfold binReg symCellOff at *; omega)]
      exact heBin r hr k hk j hj)
    (by simpa [Nat.zero_add, runSymOps] using hAll.2.1)
    (fun i hi1 hi2 => by
      simp only [Bool.false_eq_true, ↓reduceIte] at hi1 hi2
      rw [he2Eq i (by omega)]
      exact heSlice i (by omega) (by omega))
  simp only [Bool.false_eq_true, ↓reduceIte] at hAccF
  let e3 := runN (Wsym c) (symAccBlockNG c w T H false) e2
  have hAccT := symAccBlockNG_spec c hw ops hT hMH true e3 hAccF.1
    (fun j hj => by
      dsimp [e3]; rw [hAccF.2.2 j (by omega), he2Eq j (by omega)]
      exact heZero j hj)
    (fun r hr k hk j hj => by
      have := symCellOff_lt_TBYTES c hr hk
      have hbinLt : binReg c r k + j < wBase c w := by unfold binReg symCellOff at *; omega
      dsimp [e3]; rw [hAccF.2.2 _ (by omega),
        he2Eq _ (by unfold binReg symCellOff at *; omega)]
      exact heBin r hr k hk j hj)
    (fun a ha b hb j hj => by
      have := symCellOff_lt_TBYTES c (show a < Ssym c by unfold Ssym; omega) (show b < Ssym c by unfold Ssym; omega)
      have hcellLt : symTabBase c w ops.length + symCellOff c a b + j < symAccBase c w 0 := by
        have hEnd : symTabBase c w ops.length + TBYTESsym c ≤ symAccBase c w 0 := by
          simpa only [Nat.zero_add] using hOpsEndLeAcc0
        omega
      dsimp [e3]; rw [hAccF.2.2 _ (by omega)]
      simpa [Nat.zero_add, runSymOps] using hAll.2.1 a ha b hb j hj)
    (fun i hi1 hi2 => by
      simp only [↓reduceIte] at hi1 hi2
      dsimp [e3]; rw [hAccF.2.2 i (by omega)]
      rw [he2Eq i (by omega)]
      exact heSlice i (by omega) (by omega))
  simp only [↓reduceIte] at hAccT
  let e4 := runN (Wsym c) (symAccBlockNG c w T H true) e3
  have hz4 : e4 0 = false := hAccT.1
  have he4Out : ∀ i, ¬(wBase c w ≤ i ∧ i < symSelWire c w 0) → e4 i = e i := fun i hni => by
    dsimp [e4]; rw [hAccT.2.2 i (by omega)]
    dsimp [e3]; rw [hAccF.2.2 i (by omega)]
    exact he2Eq i (by omega)
  have hAns0_lt : symAnsWire c w 0 < symAccBase c w 1 := by
    unfold symAnsWire symAccBase ACCSTRIDEsym; omega
  have hAns1_lt : symAnsWire c w 1 < symSelWire c w 0 := by
    unfold symAnsWire symAccBase symSelWire ACCSTRIDEsym; omega
  have hAnsF_val : e4 (symAnsWire c w 0) =
      decide (3 * symAcceptWeight M w false (runSymOps M w ops) ≥ 2 * 2 ^ (M * H)) := by
    dsimp [e4]; rw [hAccT.2.2 _ (by omega)]
    exact hAccF.2.1
  have hAnsT_val : e4 (symAnsWire c w 1) =
      decide (3 * symAcceptWeight M w true (runSymOps M w ops) ≥ 2 * 2 ^ (M * H)) :=
    hAccT.2.1
  have hNotOut_lt : notOutWire c < wBase c w := by have : notOutWire c + 1 = BINBASEsym c := rfl; omega
  have hOutBit_ne : ∀ k, wBase c w ≤ k → k < wBase c (w + 1) → outBitWire c ≠ k := fun k hk1 hk2 => by
    unfold outBitWire; split <;> omega
  have hHW_lt : hwWire c n w < wBase c w := by
    have h1 : hwWire c n w < notOutWire c := by
      unfold hwWire notOutWire
      have : n * (n + 1) + (n + 1) = (n + 1) * (n + 1) := (Nat.succ_mul n (n + 1)).symm
      omega
    omega
  let e5 := runN (Wsym c) (andG (notOutWire c) (symAnsWire c w 0) (symSelWire c w 0)) e4
  have he5 : ∀ i, e5 i = if i = symSelWire c w 0 then (e4 i != (e4 (notOutWire c) && e4 (symAnsWire c w 0))) else e4 i := fun i => by
    dsimp [e5]; rw [andG_run (W := Wsym c) e4 hz4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    split <;> simp [*]
  have hz5 : e5 0 = false := by rw [he5 0]; simp [show (0 : Nat) ≠ symSelWire c w 0 by omega, hz4]
  have hOutBitLtW : outBitWire c < Wsym c := by
    unfold outBitWire Wsym; split
    · omega
    · have := c.output.isLt; omega
  let e6 := runN (Wsym c) (andG (outBitWire c) (symAnsWire c w 1) (symSelWire c w 1)) e5
  have he6 : ∀ i, e6 i = if i = symSelWire c w 1 then (e5 i != (e5 (outBitWire c) && e5 (symAnsWire c w 1))) else e5 i := fun i => by
    dsimp [e6]
    rw [andG_run (W := Wsym c) e5 hz5 hOutBitLtW (by omega) (by omega)
      (hOutBit_ne _ (by omega) hSel1Lt) (by omega) (by omega)]
    split <;> simp [*]
  have hz6 : e6 0 = false := by rw [he6 0]; simp [show (0 : Nat) ≠ symSelWire c w 1 by omega, hz5]
  let e7 := runN (Wsym c) (andG (hwWire c n w) (symSelWire c w 0) (OUTsym c)) e6
  have he7 : ∀ i, e7 i = if i = OUTsym c then (e6 i != (e6 (hwWire c n w) && e6 (symSelWire c w 0))) else e6 i := fun i => by
    dsimp [e7]; rw [andG_run (W := Wsym c) e6 hz6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    split <;> simp [*]
  have hz7 : e7 0 = false := by rw [he7 0]; simp [show (0 : Nat) ≠ OUTsym c by omega, hz6]
  let e8 := runN (Wsym c) (andG (hwWire c n w) (symSelWire c w 1) (OUTsym c)) e7
  have he8 : ∀ i, e8 i = if i = OUTsym c then (e7 i != (e7 (hwWire c n w) && e7 (symSelWire c w 1))) else e7 i := fun i => by
    dsimp [e8]; rw [andG_run (W := Wsym c) e7 hz7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    split <;> simp [*]
  have hrunW : runN (Wsym c) (symWeightBlockNG c w ops) e = e8 := by
    unfold symWeightBlockNG
    rw [runN_append, runN_append, runN_append, runN_append, runN_append, runN_append, runN_append]
  rw [hrunW]
  refine ⟨?_, ?_, ?_⟩
  · rw [he8 0]; simp [show (0 : Nat) ≠ OUTsym c by omega, hz7]
  · rw [he8 (OUTsym c)]; simp only [↓reduceIte]
    rw [he7 (OUTsym c), he7 (hwWire c n w), he7 (symSelWire c w 1)]
    simp only [↓reduceIte, show hwWire c n w ≠ OUTsym c by omega, show symSelWire c w 1 ≠ OUTsym c by omega]
    rw [he6 (OUTsym c), he6 (hwWire c n w), he6 (symSelWire c w 0), he6 (symSelWire c w 1)]
    simp only [↓reduceIte, show OUTsym c ≠ symSelWire c w 1 by omega, show hwWire c n w ≠ symSelWire c w 1 by omega,
      show symSelWire c w 0 ≠ symSelWire c w 1 by omega]
    rw [he5 (OUTsym c), he5 (hwWire c n w), he5 (symSelWire c w 0), he5 (symSelWire c w 1),
      he5 (outBitWire c), he5 (symAnsWire c w 1)]
    simp only [show OUTsym c ≠ symSelWire c w 0 by omega, show hwWire c n w ≠ symSelWire c w 0 by omega,
      show symSelWire c w 1 ≠ symSelWire c w 0 by omega,
      hOutBit_ne (symSelWire c w 0) (by omega) (by omega), show symAnsWire c w 1 ≠ symSelWire c w 0 by omega, ↓reduceIte]
    rw [he4Out (OUTsym c) (by omega), he4Out (hwWire c n w) (by omega),
      he4Out (notOutWire c) (by omega), he4Out (outBitWire c) (by
        intro h; exact hOutBit_ne _ h.1 (by omega) rfl),
      he4Out (symSelWire c w 0) (by omega), he4Out (symSelWire c w 1) (by omega),
      heSlice (symSelWire c w 0) (by omega) (by omega), heSlice (symSelWire c w 1) (by omega) hSel1Lt,
      heHW, heOut, heNotOut, hAnsF_val, hAnsT_val]
    dsimp only [M, H]
    cases hs : (x.padZeros c.ancillas).get c.output <;> cases decide (hammingWeight x = w) <;> simp [Bool.false_bne, Bool.bne_false]
  · intro i hiOut hni
    rw [he8 i]; simp only [hiOut, ↓reduceIte]
    rw [he7 i]; simp only [hiOut, ↓reduceIte]
    rw [he6 i]; simp only [show i ≠ symSelWire c w 1 by omega, ↓reduceIte]
    rw [he5 i]; simp only [show i ≠ symSelWire c w 0 by omega, ↓reduceIte]
    exact he4Out i (by omega)

/-- **EXACT COMPILER CORRECTNESS.** -/
theorem compileSymSubspace_correct {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    evalClassical (compileSymSubspace c) x = symSubspaceSimAccept c (parseSymOps c.gates) x := by
  have hord := symLayout_order c
  let ops := parseSymOps c.gates
  have hT : ops.length ≤ Lsym c := parseSymOps_length_le c.gates
  have hMH : Msym c * opsHCount ops ≤ Lsym c + Msym c := m_mul_opsHCount_parseSymOps_le c.gates
  have hrun : evalClassical (compileSymSubspace c) x =
      runN (Wsym c) (compileSymSubspaceNG c) (envOf (x.padZeros (Asym c))) (OUTsym c) := by
    unfold evalClassical compileSymSubspace
    have hbr := envOf_bridge (W := Wsym c) (compileSymSubspaceNG c) (x.padZeros (Asym c))
    have hout : OUTsym c < Wsym c := by omega
    have h1 := congrFun hbr (OUTsym c)
    simp only [envOf, hout, ↓reduceDIte] at h1
    exact h1
  rw [hrun]
  unfold compileSymSubspaceNG
  rw [runN_append, runN_append]
  let e0 := envOf (x.padZeros (Asym c))
  have hZeroAnc : ∀ i < Asym c, e0 i = false := fun i hi => by
    dsimp [e0]; unfold envOf
    simp only [show i < n + Asym c by omega, ↓reduceDIte]
    rw [padZeros_get_sym]; simp [hi]
  have hIn : ∀ i (hi : i < n), e0 (Asym c + i) = x.get ⟨i, hi⟩ := fun i hi => by
    dsimp [e0]; unfold envOf
    simp only [show Asym c + i < n + Asym c by omega, ↓reduceDIte]
    rw [padZeros_get_sym]
    have hnot : ¬(Asym c + i < Asym c) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  have hOutBit0 : e0 (outBitWire c) = (x.padZeros c.ancillas).get c.output := by
    rw [padZeros_get_sym]
    unfold outBitWire
    split
    · exact hZeroAnc 0 (by omega)
    · exact hIn (c.output.val - c.ancillas) (by have := c.output.isLt; omega)
  have hHW := hwStageNG_spec c x e0 (hZeroAnc 0 (by omega)) hIn
    (fun i _ hi2 => hZeroAnc i (by omega))
  let e1 := runN (Wsym c) (hwStageNG c) e0
  have hPas := pascalStageNG_spec c e1 hHW.1
    (fun i hi1 hi2 => by dsimp [e1]; rw [hHW.2.2.2 i (by omega)]; exact hZeroAnc i (by omega))
  let e2 := runN (Wsym c) (pascalStageNG c) e1
  let s := x.padZeros c.ancillas
  let ansW (w : Nat) : Bool :=
    decide (3 * symAcceptWeight (Msym c) w (s.get c.output) (runSymOps (Msym c) w ops) ≥
      2 * 2 ^ (Msym c * opsHCount ops))
  let wInv (k : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    ek (OUTsym c) = (if hammingWeight x < k then ansW (hammingWeight x) else false) ∧
    (∀ i, i ≠ OUTsym c → ¬(SIMBASEsym c ≤ i ∧ i < wBase c k) → ek i = e2 i)
  have hW0 : wInv 0 e2 := by
    refine ⟨hPas.1, ?_, fun _ _ _ => rfl⟩
    simp only [Nat.not_lt_zero, ↓reduceIte]
    dsimp [e2]; rw [hPas.2.2 (OUTsym c) (by omega)]
    dsimp [e1]; rw [hHW.2.2.2 (OUTsym c) (by omega)]
    exact hZeroAnc (OUTsym c) (by omega)
  have hW := runN_flatMap_range (W := Wsym c) (n + 1) (fun w => symWeightBlockNG c w ops) wInv e2 hW0 (by
    intro w hw ek ⟨hzk, hkOut, hkFr⟩
    have hwBaseGe : SIMBASEsym c ≤ wBase c w := by unfold wBase; omega
    have hwEnd : wBase c (w + 1) ≤ OUTsym c := by
      unfold wBase OUTsym
      have := Nat.mul_le_mul_right (WSTRIDEsym c) (show w + 1 ≤ n + 1 by omega)
      omega
    have hwLeO : wBase c w ≤ OUTsym c := by
      have : wBase c w ≤ wBase c (w + 1) := by unfold wBase; rw [Nat.succ_mul]; omega
      omega
    have hstep := symWeightBlockNG_spec c (show w ≤ n by omega) ops hT hMH x ek hzk
      (fun j hj => by
        rw [hkFr j (by omega) (by omega)]
        dsimp [e2]; rw [hPas.2.2 j (by omega)]
        dsimp [e1]; rw [hHW.2.2.2 j (by omega)]
        exact hZeroAnc j (by omega))
      (by
        have hlt : hwWire c n w < BINBASEsym c := by
          unfold hwWire BINBASEsym notOutWire
          have : n * (n + 1) + (n + 1) = (n + 1) * (n + 1) := (Nat.succ_mul n (n + 1)).symm
          omega
        rw [hkFr _ (by omega) (by omega)]
        dsimp [e2]; rw [hPas.2.2 _ (by omega)]
        exact hHW.2.1 w (by omega))
      (by
        have hneO : outBitWire c ≠ OUTsym c := by unfold outBitWire; split <;> omega
        have hneS : ¬(SIMBASEsym c ≤ outBitWire c ∧ outBitWire c < wBase c w) := by
          unfold outBitWire; split <;> omega
        rw [hkFr _ hneO hneS]
        dsimp [e2]; rw [hPas.2.2 _ (by unfold outBitWire; split <;> omega)]
        dsimp [e1]; rw [hHW.2.2.2 _ (by unfold outBitWire; split <;> omega)]
        exact hOutBit0)
      (by
        have hlt : notOutWire c < BINBASEsym c := by unfold BINBASEsym; omega
        rw [hkFr _ (by omega) (by omega)]
        dsimp [e2]; rw [hPas.2.2 _ (by omega)]
        exact hHW.2.2.1)
      (fun r hr k hk j hj => by
        have := symCellOff_lt_TBYTES c hr hk
        rw [hkFr _ (by unfold binReg symCellOff at *; omega) (by unfold binReg symCellOff at *; omega)]
        exact hPas.2.1 r hr k hk j hj)
      (fun i hi1 hi2 => by
        rw [hkFr i (by omega) (by omega)]
        dsimp [e2]; rw [hPas.2.2 i (by omega)]
        dsimp [e1]; rw [hHW.2.2.2 i (by omega)]
        exact hZeroAnc i (by omega))
    refine ⟨hstep.1, ?_, ?_⟩
    · rw [hstep.2.1, hkOut]
      by_cases hlt : hammingWeight x < w
      · have hne : hammingWeight x ≠ w := by omega
        simp [hlt, show hammingWeight x < w + 1 by omega, hne]
      · by_cases heq : hammingWeight x = w
        · subst heq; simp only [hlt, ↓reduceIte, Nat.lt_succ_self, Bool.false_bne]; rfl
        · simp [hlt, heq, show ¬(hammingWeight x < w + 1) by omega]
    · intro i hiO hni
      rw [hstep.2.2 i hiO (by omega)]
      exact hkFr i hiO (by
        have : wBase c w ≤ wBase c (w + 1) := by unfold wBase; rw [Nat.succ_mul]; omega
        omega))
  rw [hW.2.1]
  have hhwLe : hammingWeight x < n + 1 := by
    have := hammingWeight_le x; omega
  simp only [hhwLe, ↓reduceIte]
  unfold symSubspaceSimAccept
  have hhwPad : hammingWeight (x.padZeros c.ancillas) = hammingWeight x := hammingWeight_padZeros x
  simp only [hhwPad, ansW, s, Msym, ops]; rfl

private theorem symOpStageNG_length_le {n : Nat} (c : QuantumCircuit n) {w : Nat} (hw : w ≤ Msym c)
    (t : Nat) (op : SymOp (Msym c)) :
    (symOpStageNG c w t op).length ≤
      2 * Ssym c * (4 * Ssym c * Bsym c + Ssym c * Ssym c * Ssym c * (20 * Bsym c)) +
      Ssym c * Ssym c * (20 * Bsym c) := by
  have hB1 : 1 ≤ Bsym c := by unfold Bsym; omega
  have hadd20 : ∀ (sub : Bool) (a b o k : Nat), (addSubG (Bsym c) sub a b o k).length ≤ 20 * Bsym c := by
    intro sub a b o k; have := addSubG_length (Bsym c) sub a b o k; omega
  have hdiag : ∀ (s d k : Nat) (neg : Bool) (a b : Nat),
      (symDiagCellNG c s d k neg a b).length ≤ 20 * Bsym c := by
    intro s d k neg a b; unfold symDiagCellNG
    cases neg with
    | true => exact hadd20 true 0 _ _ _
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [copyRegG_length]; omega
  have hgrid : ∀ (f : Nat → Nat → List NG), (∀ a b, (f a b).length ≤ 20 * Bsym c) →
      ((List.range (w + 1)).flatMap fun a => (List.range (Msym c - w + 1)).flatMap fun b => f a b).length ≤
        Ssym c * Ssym c * (20 * Bsym c) := by
    intro f hf
    have h1 := list_flatMap_length_le (List.range (w + 1)) (fun a => (List.range (Msym c - w + 1)).flatMap fun b => f a b)
      (Ssym c * (20 * Bsym c)) (fun a _ => by
        have hi := list_flatMap_length_le (List.range (Msym c - w + 1)) (fun b => f a b) (20 * Bsym c) (fun b _ => hf a b)
        simp only [List.length_range] at hi
        exact Nat.le_trans hi (Nat.mul_le_mul_right _ (by unfold Ssym; omega)))
    simp only [List.length_range] at h1
    have h2 : (w + 1) * (Ssym c * (20 * Bsym c)) ≤ Ssym c * Ssym c * (20 * Bsym c) := by
      calc (w + 1) * (Ssym c * (20 * Bsym c))
          ≤ Ssym c * (Ssym c * (20 * Bsym c)) := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
        _ = Ssym c * Ssym c * (20 * Bsym c) := by ac_rfl
    exact Nat.le_trans h1 h2
  cases op with
  | symAllX =>
    exact Nat.le_trans (hgrid (fun a b => copyRegG (Bsym c) (symTabBase c w t + symCellOff c (w - a) (Msym c - w - b)) (symTabBase c w (t + 1) + symCellOff c a b))
      (fun a b => by rw [copyRegG_length]; omega)) (Nat.le_add_left ..)
  | symAllZ =>
    exact Nat.le_trans (hgrid (fun a b => symDiagCellNG c (symTabBase c w t) (symTabBase c w (t + 1)) (symOpScr c w t) (decide ((a + b) % 2 = 1)) a b) (fun a b => hdiag ..)) (Nat.le_add_left ..)
  | symAllCZ =>
    exact Nat.le_trans (hgrid (fun a b => symDiagCellNG c (symTabBase c w t) (symTabBase c w (t + 1)) (symOpScr c w t) (decide (2 ≤ (a + b) % 4)) a b) (fun a b => hdiag ..)) (Nat.le_add_left ..)
  | symAllCCZ =>
    exact Nat.le_trans (hgrid (fun a b => symDiagCellNG c (symTabBase c w t) (symTabBase c w (t + 1)) (symOpScr c w t) (decide ((a + b) % 4 = 3)) a b) (fun a b => hdiag ..)) (Nat.le_add_left ..)
  | symAllH =>
    unfold symOpStageNG; simp only [List.length_append]
    have hkraw : ∀ (len s ss d ds sc : Nat), len < Ssym c →
        (kraw1DNG (Ssym c) (Bsym c) len s ss d ds sc).length ≤
          4 * Ssym c * Bsym c + Ssym c * Ssym c * Ssym c * (20 * Bsym c) := by
      intro len s ss d ds sc hlen
      have h1 := kraw1DNG_length_le (Ssym c) (Bsym c) len s ss d ds sc hlen
      have h2 : Ssym c * Ssym c * Ssym c * (19 * Bsym c + 1) ≤ Ssym c * Ssym c * Ssym c * (20 * Bsym c) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hA := list_flatMap_length_le (List.range (Msym c - w + 1))
      (fun b => kraw1DNG (Ssym c) (Bsym c) w (symTabBase c w t + b * Bsym c) (Ssym c * Bsym c)
        (symOpScr c w t + Ssym c * KSCRsym c + b * Bsym c) (Ssym c * Bsym c) (symOpScr c w t + b * KSCRsym c))
      (4 * Ssym c * Bsym c + Ssym c * Ssym c * Ssym c * (20 * Bsym c))
      (fun b _ => hkraw _ _ _ _ _ _ (by unfold Ssym; omega))
    have hB := list_flatMap_length_le (List.range (w + 1))
      (fun a => kraw1DNG (Ssym c) (Bsym c) (Msym c - w)
        (symOpScr c w t + Ssym c * KSCRsym c + a * Ssym c * Bsym c) (Bsym c)
        (symTabBase c w (t + 1) + a * Ssym c * Bsym c) (Bsym c)
        (symOpScr c w t + Ssym c * KSCRsym c + TBYTESsym c + a * KSCRsym c))
      (4 * Ssym c * Bsym c + Ssym c * Ssym c * Ssym c * (20 * Bsym c))
      (fun a _ => hkraw _ _ _ _ _ _ (by unfold Ssym; omega))
    simp only [List.length_range] at hA hB
    have hA' := Nat.le_trans hA (Nat.mul_le_mul_right _ (show Msym c - w + 1 ≤ Ssym c by unfold Ssym; omega))
    have hB' := Nat.le_trans hB (Nat.mul_le_mul_right _ (show w + 1 ≤ Ssym c by unfold Ssym; omega))
    have h2 : 2 * Ssym c * (4 * Ssym c * Bsym c + Ssym c * Ssym c * Ssym c * (20 * Bsym c)) =
        Ssym c * (4 * Ssym c * Bsym c + Ssym c * Ssym c * Ssym c * (20 * Bsym c)) +
        Ssym c * (4 * Ssym c * Bsym c + Ssym c * Ssym c * Ssym c * (20 * Bsym c)) := by
      rw [Nat.mul_assoc, Nat.two_mul]
    omega

private theorem symAllOpsNG_length_le {n : Nat} (c : QuantumCircuit n) {w : Nat} (hw : w ≤ Msym c)
    (t : Nat) (ops : List (SymOp (Msym c))) :
    (symAllOpsNG c w t ops).length ≤
      ops.length * (2 * Ssym c * (4 * Ssym c * Bsym c + Ssym c * Ssym c * Ssym c * (20 * Bsym c)) +
        Ssym c * Ssym c * (20 * Bsym c)) := by
  induction ops generalizing t with
  | nil => simp [symAllOpsNG]
  | cons op rest ih =>
    simp only [symAllOpsNG, List.length_append, List.length_cons]
    have h1 := symOpStageNG_length_le c hw t op
    have h2 := ih (t + 1)
    have hsm : (rest.length + 1) * (2 * Ssym c * (4 * Ssym c * Bsym c + Ssym c * Ssym c * Ssym c * (20 * Bsym c)) +
        Ssym c * Ssym c * (20 * Bsym c)) =
      rest.length * (2 * Ssym c * (4 * Ssym c * Bsym c + Ssym c * Ssym c * Ssym c * (20 * Bsym c)) +
        Ssym c * Ssym c * (20 * Bsym c)) +
      (2 * Ssym c * (4 * Ssym c * Bsym c + Ssym c * Ssym c * Ssym c * (20 * Bsym c)) +
        Ssym c * Ssym c * (20 * Bsym c)) := Nat.succ_mul _ _
    omega

private theorem symAccBlockNG_length_le {n : Nat} (c : QuantumCircuit n) (w T H : Nat) (bOut : Bool) :
    (symAccBlockNG c w T H bOut).length ≤
      Ssym c * Ssym c * (3 * (Bsym c * (21 * Bsym c + 1)) + 20 * Bsym c) + 60 * Bsym c + 4 := by
  have hB1 : 1 ≤ Bsym c := by unfold Bsym; omega
  have hadd20 : ∀ (sub : Bool) (a b o k : Nat), (addSubG (Bsym c) sub a b o k).length ≤ 20 * Bsym c := by
    intro sub a b o k; have := addSubG_length (Bsym c) sub a b o k; omega
  have hEq : symAccBlockNG c w T H bOut =
      ((List.range (Ssym c)).flatMap fun a => (List.range (Ssym c)).flatMap fun b => symAccCellNG c w T bOut a b) ++
      addSubG (Bsym c) false (if CELLSsym c = 0 then symAccBase c w (if bOut then 1 else 0) else symAccBase c w (if bOut then 1 else 0) + Bsym c + (CELLSsym c - 1) * ACCCELLsym c + 3 * MULSsym c)
        (if CELLSsym c = 0 then symAccBase c w (if bOut then 1 else 0) else symAccBase c w (if bOut then 1 else 0) + Bsym c + (CELLSsym c - 1) * ACCCELLsym c + 3 * MULSsym c)
        (symAccBase c w (if bOut then 1 else 0) + Bsym c + CELLSsym c * ACCCELLsym c)
        (symAccBase c w (if bOut then 1 else 0) + Bsym c + CELLSsym c * ACCCELLsym c + 4 * Bsym c) ++
      addSubG (Bsym c) false (symAccBase c w (if bOut then 1 else 0) + Bsym c + CELLSsym c * ACCCELLsym c)
        (if CELLSsym c = 0 then symAccBase c w (if bOut then 1 else 0) else symAccBase c w (if bOut then 1 else 0) + Bsym c + (CELLSsym c - 1) * ACCCELLsym c + 3 * MULSsym c)
        (symAccBase c w (if bOut then 1 else 0) + Bsym c + CELLSsym c * ACCCELLsym c + Bsym c)
        (symAccBase c w (if bOut then 1 else 0) + Bsym c + CELLSsym c * ACCCELLsym c + 4 * Bsym c + Csym c) ++
      (if Msym c * H + 1 < Bsym c then notG (symAccBase c w (if bOut then 1 else 0) + Bsym c + CELLSsym c * ACCCELLsym c + 2 * Bsym c + (Msym c * H + 1)) else []) ++
      addSubG (Bsym c) true (symAccBase c w (if bOut then 1 else 0) + Bsym c + CELLSsym c * ACCCELLsym c + Bsym c)
        (symAccBase c w (if bOut then 1 else 0) + Bsym c + CELLSsym c * ACCCELLsym c + 2 * Bsym c)
        (symAccBase c w (if bOut then 1 else 0) + Bsym c + CELLSsym c * ACCCELLsym c + 3 * Bsym c)
        (symAccBase c w (if bOut then 1 else 0) + Bsym c + CELLSsym c * ACCCELLsym c + 4 * Bsym c + 2 * Csym c) ++
      notG (symAnsWire c w (if bOut then 1 else 0)) ++
      copyG (symAccBase c w (if bOut then 1 else 0) + Bsym c + CELLSsym c * ACCCELLsym c + 3 * Bsym c + (Bsym c - 1)) (symAnsWire c w (if bOut then 1 else 0)) := rfl
  rw [hEq]
  simp only [List.length_append]
  have hLoop : ((List.range (Ssym c)).flatMap fun a => (List.range (Ssym c)).flatMap fun b =>
      symAccCellNG c w T bOut a b).length ≤
      Ssym c * (Ssym c * (3 * (Bsym c * (21 * Bsym c + 1)) + 20 * Bsym c)) := by
    have h1 := list_flatMap_length_le (List.range (Ssym c))
      (fun a => (List.range (Ssym c)).flatMap fun b => symAccCellNG c w T bOut a b)
      (Ssym c * (3 * (Bsym c * (21 * Bsym c + 1)) + 20 * Bsym c)) (fun a _ => by
        have hi := list_flatMap_length_le (List.range (Ssym c))
          (fun b => symAccCellNG c w T bOut a b)
          (3 * (Bsym c * (21 * Bsym c + 1)) + 20 * Bsym c) (fun b _ => by
            unfold symAccCellNG; simp only [List.length_append]
            have htot :
                (mulRegG (Bsym c) (symTabBase c w T + symCellOff c a b) (symTabBase c w T + symCellOff c a b)
                  (symAccBase c w (if bOut then 1 else 0) + Bsym c + (a * Ssym c + b) * ACCCELLsym c)).length +
                (mulRegG (Bsym c)
                  (if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ Msym c - w then binReg c (w - 1) (a - 1) else 0)
                   else (if a ≤ w ∧ 0 < b ∧ b ≤ Msym c - w then binReg c w a else 0))
                  (if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ Msym c - w then binReg c (Msym c - w) b else 0)
                   else (if a ≤ w ∧ 0 < b ∧ b ≤ Msym c - w then binReg c (Msym c - w - 1) (b - 1) else 0))
                  (symAccBase c w (if bOut then 1 else 0) + Bsym c + (a * Ssym c + b) * ACCCELLsym c + MULSsym c)).length +
                (mulRegG (Bsym c)
                  (mulOut (Bsym c) (symAccBase c w (if bOut then 1 else 0) + Bsym c + (a * Ssym c + b) * ACCCELLsym c + MULSsym c))
                  (mulOut (Bsym c) (symAccBase c w (if bOut then 1 else 0) + Bsym c + (a * Ssym c + b) * ACCCELLsym c))
                  (symAccBase c w (if bOut then 1 else 0) + Bsym c + (a * Ssym c + b) * ACCCELLsym c + 2 * MULSsym c)).length +
                (addSubG (Bsym c) false
                  (if a * Ssym c + b = 0 then symAccBase c w (if bOut then 1 else 0)
                   else symAccBase c w (if bOut then 1 else 0) + Bsym c + (a * Ssym c + b - 1) * ACCCELLsym c + 3 * MULSsym c)
                  (mulOut (Bsym c) (symAccBase c w (if bOut then 1 else 0) + Bsym c + (a * Ssym c + b) * ACCCELLsym c + 2 * MULSsym c))
                  (symAccBase c w (if bOut then 1 else 0) + Bsym c + (a * Ssym c + b) * ACCCELLsym c + 3 * MULSsym c)
                  (symAccBase c w (if bOut then 1 else 0) + Bsym c + (a * Ssym c + b) * ACCCELLsym c + 3 * MULSsym c + Bsym c)).length ≤
                Bsym c * (21 * Bsym c + 1) + Bsym c * (21 * Bsym c + 1) + Bsym c * (21 * Bsym c + 1) + 20 * Bsym c :=
              Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (mulRegG_length ..) (mulRegG_length ..)) (mulRegG_length ..)) (hadd20 ..)
            omega)
        simpa only [List.length_range] using hi)
    simpa only [List.length_range] using h1
  have hLoop' : Ssym c * (Ssym c * (3 * (Bsym c * (21 * Bsym c + 1)) + 20 * Bsym c)) =
      Ssym c * Ssym c * (3 * (Bsym c * (21 * Bsym c + 1)) + 20 * Bsym c) := by ac_rfl
  let bIdx := if bOut then 1 else 0
  let base := symAccBase c w bIdx
  let tail := base + Bsym c + CELLSsym c * ACCCELLsym c
  let accF := if CELLSsym c = 0 then base else base + Bsym c + (CELLSsym c - 1) * ACCCELLsym c + 3 * MULSsym c
  have t1 := hadd20 false accF accF tail (tail + 4 * Bsym c)
  have t2 := hadd20 false tail accF (tail + Bsym c) (tail + 4 * Bsym c + Csym c)
  have t3 : (if Msym c * H + 1 < Bsym c then notG (tail + 2 * Bsym c + (Msym c * H + 1)) else []).length ≤ 1 := by
    split
    · exact Nat.le_refl 1
    · exact Nat.zero_le 1
  have t4 := hadd20 true (tail + Bsym c) (tail + 2 * Bsym c) (tail + 3 * Bsym c) (tail + 4 * Bsym c + 2 * Csym c)
  have t5 : (notG (symAnsWire c w (if bOut then 1 else 0))).length = 1 := rfl
  have t6 : (copyG (symAccBase c w (if bOut then 1 else 0) + Bsym c + CELLSsym c * ACCCELLsym c + 3 * Bsym c + (Bsym c - 1)) (symAnsWire c w (if bOut then 1 else 0))).length = 2 := rfl
  dsimp only [bIdx, base, tail, accF] at t1 t2 t3 t4
  omega

/-- **POLYNOMIAL-SIZE BOUND FOR `compileSymSubspace`.** -/
theorem compileSymSubspace_size_poly (f : QuantumFamily)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PolyBounded (fun n => (compileSymSubspace (f n)).ancillas) ∧
    PolyBounded (fun n => (compileSymSubspace (f n)).gates.length) := by
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hM : PolyBounded (fun n => Msym (f n)) := PolyBounded.add hn hAnc
  have hS : PolyBounded (fun n => Ssym (f n)) := PolyBounded.add hM (PolyBounded.const 1)
  have hL : PolyBounded (fun n => Lsym (f n)) := hGates
  have hB : PolyBounded (fun n => Bsym (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.scale 3 hM) (PolyBounded.scale 2 hL)) (PolyBounded.const 5)
  have hC : PolyBounded (fun n => Csym (f n)) :=
    PolyBounded.add (PolyBounded.scale 4 hB) (PolyBounded.const 1)
  have hCELLS : PolyBounded (fun n => CELLSsym (f n)) := PolyBounded.mul hS hS
  have hTBYTES : PolyBounded (fun n => TBYTESsym (f n)) := PolyBounded.mul hCELLS hB
  have hKSCR : PolyBounded (fun n => KSCRsym (f n)) :=
    PolyBounded.add
      (PolyBounded.mul (PolyBounded.mul (PolyBounded.mul (PolyBounded.add hS (PolyBounded.const 1)) hS) hS) hB)
      (PolyBounded.mul (PolyBounded.mul (PolyBounded.mul hS hS) hS) hC)
  have hOPSCR : PolyBounded (fun n => OPSCRsym (f n)) :=
    PolyBounded.add (PolyBounded.mul (PolyBounded.scale 2 hS) hKSCR) hTBYTES
  have hSTEP : PolyBounded (fun n => STEPSTRIDEsym (f n)) := PolyBounded.add hTBYTES hOPSCR
  have hMULS : PolyBounded (fun n => MULSsym (f n)) :=
    PolyBounded.add
      (PolyBounded.mul (PolyBounded.add (PolyBounded.scale 2 hB) (PolyBounded.const 1)) hB)
      (PolyBounded.mul hB hC)
  have hACCCELL : PolyBounded (fun n => ACCCELLsym (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.scale 3 hMULS) hB) hC
  have hACCSTR : PolyBounded (fun n => ACCSTRIDEsym (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.add hB (PolyBounded.mul hCELLS hACCCELL))
      (PolyBounded.scale 4 hB)) (PolyBounded.scale 4 hC)) (PolyBounded.const 1)
  have hWSTR : PolyBounded (fun n => WSTRIDEsym (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.mul (PolyBounded.add hL (PolyBounded.const 1)) hSTEP)
      (PolyBounded.scale 2 hACCSTR)) (PolyBounded.const 2)
  have hn1 : PolyBounded (fun n => n + 1) := PolyBounded.add hn (PolyBounded.const 1)
  have hBINBASE : PolyBounded (fun n => BINBASEsym (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add hB (PolyBounded.mul hn1 hn1)) hn) (PolyBounded.const 1)
  have hSIMBASE : PolyBounded (fun n => SIMBASEsym (f n)) :=
    PolyBounded.add (PolyBounded.add hBINBASE hTBYTES) (PolyBounded.mul hCELLS hC)
  have hOUT : PolyBounded (fun n => OUTsym (f n)) :=
    PolyBounded.add hSIMBASE (PolyBounded.mul hn1 hWSTR)
  have hA : PolyBounded (fun n => Asym (f n)) := PolyBounded.add hOUT (PolyBounded.const 1)
  refine ⟨hA, ?_⟩
  have hOpBnd : PolyBounded (fun n =>
      2 * Ssym (f n) * (4 * Ssym (f n) * Bsym (f n) + Ssym (f n) * Ssym (f n) * Ssym (f n) * (20 * Bsym (f n))) +
      Ssym (f n) * Ssym (f n) * (20 * Bsym (f n))) :=
    PolyBounded.add
      (PolyBounded.mul (PolyBounded.scale 2 hS)
        (PolyBounded.add (PolyBounded.mul (PolyBounded.scale 4 hS) hB)
          (PolyBounded.mul (PolyBounded.mul (PolyBounded.mul hS hS) hS) (PolyBounded.scale 20 hB))))
      (PolyBounded.mul hCELLS (PolyBounded.scale 20 hB))
  have hAccBnd : PolyBounded (fun n =>
      Ssym (f n) * Ssym (f n) * (3 * (Bsym (f n) * (21 * Bsym (f n) + 1)) + 20 * Bsym (f n)) + 60 * Bsym (f n) + 4) :=
    PolyBounded.add (PolyBounded.add
      (PolyBounded.mul hCELLS (PolyBounded.add
        (PolyBounded.scale 3 (PolyBounded.mul hB (PolyBounded.add (PolyBounded.scale 21 hB) (PolyBounded.const 1))))
        (PolyBounded.scale 20 hB)))
      (PolyBounded.scale 60 hB)) (PolyBounded.const 4)
  have hTotBnd : PolyBounded (fun n =>
      (1 + n * (3 + (n + 1) * 4) + 3) +
      (Ssym (f n) + Msym (f n) * (Msym (f n) * (20 * Bsym (f n)))) +
      (n + 1) * (1 + Lsym (f n) * (2 * Ssym (f n) * (4 * Ssym (f n) * Bsym (f n) + Ssym (f n) * Ssym (f n) * Ssym (f n) * (20 * Bsym (f n))) +
        Ssym (f n) * Ssym (f n) * (20 * Bsym (f n))) +
        2 * (Ssym (f n) * Ssym (f n) * (3 * (Bsym (f n) * (21 * Bsym (f n) + 1)) + 20 * Bsym (f n)) + 60 * Bsym (f n) + 4) + 8)) :=
    PolyBounded.add (PolyBounded.add
      (PolyBounded.add (PolyBounded.add (PolyBounded.const 1)
        (PolyBounded.mul hn (PolyBounded.add (PolyBounded.const 3) (PolyBounded.mul hn1 (PolyBounded.const 4)))))
        (PolyBounded.const 3))
      (PolyBounded.add hS (PolyBounded.mul hM (PolyBounded.mul hM (PolyBounded.scale 20 hB)))))
      (PolyBounded.mul hn1 (PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.const 1)
        (PolyBounded.mul hL hOpBnd)) (PolyBounded.scale 2 hAccBnd)) (PolyBounded.const 8)))
  refine PolyBounded.mono (fun n => ?_) hTotBnd
  show ((compileSymSubspaceNG (f n)).filterMap (NG.toCG (Wsym (f n)))).length ≤ _
  have hfm : ((compileSymSubspaceNG (f n)).filterMap (NG.toCG (Wsym (f n)))).length ≤ (compileSymSubspaceNG (f n)).length :=
    List.length_filterMap_le _ _
  refine Nat.le_trans hfm ?_
  unfold compileSymSubspaceNG
  simp only [List.length_append]
  have hB1 : 1 ≤ Bsym (f n) := by unfold Bsym; omega
  have hHWL : (hwStageNG (f n)).length ≤ 1 + n * (3 + (n + 1) * 4) + 3 := by
    unfold hwStageNG; simp only [List.length_append]
    have h1 := list_flatMap_length_le (List.range n) (fun i =>
      notG (notXWire (f n) i) ++ copyG (Asym (f n) + i) (notXWire (f n) i) ++
      ((List.range (n + 1)).flatMap fun w =>
        andG (notXWire (f n) i) (hwWire (f n) i w) (hwWire (f n) (i + 1) w) ++
        if 0 < w then andG (Asym (f n) + i) (hwWire (f n) i (w - 1)) (hwWire (f n) (i + 1) w) else []))
      (3 + (n + 1) * 4) (fun i _ => by
        simp only [List.length_append]
        have hi := list_flatMap_length_le (List.range (n + 1)) (fun w =>
          andG (notXWire (f n) i) (hwWire (f n) i w) (hwWire (f n) (i + 1) w) ++
          if 0 < w then andG (Asym (f n) + i) (hwWire (f n) i (w - 1)) (hwWire (f n) (i + 1) w) else []) 4 (fun w _ => by
            simp only [List.length_append]
            have ha1 : (andG (notXWire (f n) i) (hwWire (f n) i w) (hwWire (f n) (i + 1) w)).length = 2 := rfl
            split
            · have ha2 : (andG (Asym (f n) + i) (hwWire (f n) i (w - 1)) (hwWire (f n) (i + 1) w)).length = 2 := rfl; omega
            · simp; omega)
        simp only [List.length_range] at hi
        have hnot : (notG (notXWire (f n) i)).length = 1 := rfl
        have hcp : (copyG (Asym (f n) + i) (notXWire (f n) i)).length = 2 := rfl
        omega)
    simp only [List.length_range] at h1
    have hn0 : (notG (hwWire (f n) 0 0)).length = 1 := rfl
    have hn1' : (notG (notOutWire (f n))).length = 1 := rfl
    have hcp1 : (copyG (outBitWire (f n)) (notOutWire (f n))).length = 2 := rfl
    omega
  have hPasL : (pascalStageNG (f n)).length ≤ Ssym (f n) + Msym (f n) * (Msym (f n) * (20 * Bsym (f n))) := by
    unfold pascalStageNG; simp only [List.length_append]
    have h1 := list_flatMap_length_le (List.range (Ssym (f n))) (fun r => notG (binReg (f n) r 0)) 1 (fun r _ => Nat.le_refl 1)
    have h2 := list_flatMap_length_le (List.range (Msym (f n)))
      (fun r => (List.range (Msym (f n))).flatMap fun k =>
        addSubG (Bsym (f n)) false (binReg (f n) r k) (binReg (f n) r (k + 1)) (binReg (f n) (r + 1) (k + 1)) (binCar (f n) r k))
      (Msym (f n) * (20 * Bsym (f n))) (fun r _ => by
        have hi := list_flatMap_length_le (List.range (Msym (f n)))
          (fun k => addSubG (Bsym (f n)) false (binReg (f n) r k) (binReg (f n) r (k + 1)) (binReg (f n) (r + 1) (k + 1)) (binCar (f n) r k))
          (20 * Bsym (f n)) (fun k _ => by
            have := addSubG_length (Bsym (f n)) false (binReg (f n) r k) (binReg (f n) r (k + 1)) (binReg (f n) (r + 1) (k + 1)) (binCar (f n) r k); omega)
        simpa only [List.length_range] using hi)
    simp only [List.length_range] at h1 h2; omega
  have hWL := list_flatMap_length_le (List.range (n + 1)) (fun w => symWeightBlockNG (f n) w (parseSymOps (f n).gates))
    (1 + Lsym (f n) * (2 * Ssym (f n) * (4 * Ssym (f n) * Bsym (f n) + Ssym (f n) * Ssym (f n) * Ssym (f n) * (20 * Bsym (f n))) +
      Ssym (f n) * Ssym (f n) * (20 * Bsym (f n))) +
      2 * (Ssym (f n) * Ssym (f n) * (3 * (Bsym (f n) * (21 * Bsym (f n) + 1)) + 20 * Bsym (f n)) + 60 * Bsym (f n) + 4) + 8)
    (fun w hw => by
      simp only [List.mem_range] at hw
      unfold symWeightBlockNG; simp only [List.length_append]
      have hA1 := symAllOpsNG_length_le (f n) (show w ≤ Msym (f n) by unfold Msym; omega) 0 (parseSymOps (f n).gates)
      have hT : (parseSymOps (f n).gates).length ≤ Lsym (f n) := parseSymOps_length_le (f n).gates
      have hA1' := Nat.le_trans hA1 (Nat.mul_le_mul_right _ hT)
      have hAF := symAccBlockNG_length_le (f n) w (parseSymOps (f n).gates).length (opsHCount (parseSymOps (f n).gates)) false
      have hAT := symAccBlockNG_length_le (f n) w (parseSymOps (f n).gates).length (opsHCount (parseSymOps (f n).gates)) true
      have hg0 : (notG (symTabBase (f n) w 0 + symCellOff (f n) w 0)).length = 1 := rfl
      have hg1 : (andG (notOutWire (f n)) (symAnsWire (f n) w 0) (symSelWire (f n) w 0)).length = 2 := rfl
      have hg2 : (andG (outBitWire (f n)) (symAnsWire (f n) w 1) (symSelWire (f n) w 1)).length = 2 := rfl
      have hg3 : (andG (hwWire (f n) n w) (symSelWire (f n) w 0) (OUTsym (f n))).length = 2 := rfl
      have hg4 : (andG (hwWire (f n) n w) (symSelWire (f n) w 1) (OUTsym (f n))).length = 2 := rfl
      show (notG (symTabBase (f n) w 0 + symCellOff (f n) w 0)).length +
        (symAllOpsNG (f n) w 0 (parseSymOps (f n).gates)).length +
        (symAccBlockNG (f n) w (parseSymOps (f n).gates).length (opsHCount (parseSymOps (f n).gates)) false).length +
        (symAccBlockNG (f n) w (parseSymOps (f n).gates).length (opsHCount (parseSymOps (f n).gates)) true).length +
        (andG (notOutWire (f n)) (symAnsWire (f n) w 0) (symSelWire (f n) w 0)).length +
        (andG (outBitWire (f n)) (symAnsWire (f n) w 1) (symSelWire (f n) w 1)).length +
        (andG (hwWire (f n) n w) (symSelWire (f n) w 0) (OUTsym (f n))).length +
        (andG (hwWire (f n) n w) (symSelWire (f n) w 1) (OUTsym (f n))).length ≤ _
      omega)
  simp only [List.length_range] at hWL
  show (hwStageNG (f n)).length + (pascalStageNG (f n)).length +
    ((List.range (n + 1)).flatMap fun w => symWeightBlockNG (f n) w (parseSymOps (f n).gates)).length ≤ _
  omega
end SymCorrectness


/-! ## 3. P-Uniform `RM.Stmt NR` Emitter for `compileSymSubspace` -/

section SymEmitter

open RM CliffordUniform LogToffoliUniform CutwidthUniform

-- Global layout registers (0..19, set once in symSetup, never modified thereafter):
abbrev symCH2  : Rg := 3
abbrev symS    : Rg := 8
abbrev symCH3  : Rg := 9
abbrev symMULS : Rg := 12
abbrev symSTEP : Rg := 16
abbrev symACC  : Rg := 17
abbrev symWSTR : Rg := 18
abbrev symSIM  : Rg := 19

-- Working registers (40..54, 59..63; disjoint from scratch = 20..39 and scan = 55..58):
abbrev symW    : Rg := 40
abbrev symWC   : Rg := 41
abbrev symA1   : Rg := 42
abbrev symA2   : Rg := 43
abbrev symT    : Rg := 44
abbrev symH    : Rg := 45
abbrev symL1   : Rg := 46
abbrev symL1C  : Rg := 47
abbrev symL2   : Rg := 48
abbrev symL2C  : Rg := 49
abbrev symL3   : Rg := 50
abbrev symL3C  : Rg := 51
abbrev symL4   : Rg := 52
abbrev symL4C  : Rg := 53
abbrev symA3   : Rg := 54
abbrev symA4   : Rg := 63

/-- Global layout register file `SYMG c` for `compileSymSubspace c`. -/
def SYMG {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  fun r =>
    match r.val with
    | 0 => n
    | 1 => c.ancillas
    | 2 => c.output.val
    | 3 => choose2 (Msym c)
    | 4 => Msym c
    | 5 => Lsym c
    | 6 => Bsym c
    | 7 => Csym c
    | 8 => Ssym c
    | 9 => choose3 (Msym c)
    | 10 => CELLSsym c
    | 11 => TBYTESsym c
    | 12 => MULSsym c
    | 13 => Asym c
    | 14 => Wsym c
    | 15 => OUTsym c
    | 16 => STEPSTRIDEsym c
    | 17 => ACCSTRIDEsym c
    | 18 => WSTRIDEsym c
    | 19 => SIMBASEsym c
    | _ => 0

private theorem SYMG_hi {n : Nat} (c : QuantumCircuit n) (r : Rg) (h : 20 ≤ r.val) :
    SYMG c r = 0 := by
  unfold SYMG
  rcases r with ⟨v, hv⟩
  dsimp only at h ⊢
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => omega
  | _ + 20 => rfl

private theorem SYMG_clean {n : Nat} (c : QuantumCircuit n) : Clean (SYMG c) :=
  fun s hs => SYMG_hi c s (by revert s; decide)

@[simp] private theorem SYMG_N {n : Nat} (c : QuantumCircuit n) : SYMG c rN = n := rfl
@[simp] private theorem SYMG_ANC {n : Nat} (c : QuantumCircuit n) : SYMG c rANC = c.ancillas := rfl
@[simp] private theorem SYMG_OQ {n : Nat} (c : QuantumCircuit n) : SYMG c rOQ = c.output.val := rfl
@[simp] private theorem SYMG_CH2 {n : Nat} (c : QuantumCircuit n) : SYMG c symCH2 = choose2 (Msym c) := rfl
@[simp] private theorem SYMG_M {n : Nat} (c : QuantumCircuit n) : SYMG c rM = Msym c := rfl
@[simp] private theorem SYMG_L {n : Nat} (c : QuantumCircuit n) : SYMG c cwL = Lsym c := rfl
@[simp] private theorem SYMG_B {n : Nat} (c : QuantumCircuit n) : SYMG c cwB = Bsym c := rfl
@[simp] private theorem SYMG_C {n : Nat} (c : QuantumCircuit n) : SYMG c cwC = Csym c := rfl
@[simp] private theorem SYMG_S {n : Nat} (c : QuantumCircuit n) : SYMG c symS = Ssym c := rfl
@[simp] private theorem SYMG_CH3 {n : Nat} (c : QuantumCircuit n) : SYMG c symCH3 = choose3 (Msym c) := rfl
@[simp] private theorem SYMG_CELLS {n : Nat} (c : QuantumCircuit n) : SYMG c cwCELLS = CELLSsym c := rfl
@[simp] private theorem SYMG_TBYTES {n : Nat} (c : QuantumCircuit n) : SYMG c cwTBYTES = TBYTESsym c := rfl
@[simp] private theorem SYMG_MULS {n : Nat} (c : QuantumCircuit n) : SYMG c symMULS = MULSsym c := rfl
@[simp] private theorem SYMG_A {n : Nat} (c : QuantumCircuit n) : SYMG c cwA = Asym c := rfl
@[simp] private theorem SYMG_W {n : Nat} (c : QuantumCircuit n) : SYMG c rW = Wsym c := rfl
@[simp] private theorem SYMG_OUT {n : Nat} (c : QuantumCircuit n) : SYMG c cwOUT = OUTsym c := rfl
@[simp] private theorem SYMG_STEP {n : Nat} (c : QuantumCircuit n) : SYMG c symSTEP = STEPSTRIDEsym c := rfl
@[simp] private theorem SYMG_ACC {n : Nat} (c : QuantumCircuit n) : SYMG c symACC = ACCSTRIDEsym c := rfl
@[simp] private theorem SYMG_WSTR {n : Nat} (c : QuantumCircuit n) : SYMG c symWSTR = WSTRIDEsym c := rfl
@[simp] private theorem SYMG_SIM {n : Nat} (c : QuantumCircuit n) : SYMG c symSIM = SIMBASEsym c := rfl

private theorem choose2_le_sq (m : Nat) : choose2 m ≤ m * m := by
  induction m with
  | zero => simp [choose2]
  | succ m ih =>
    simp only [choose2]
    have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      rw [Nat.succ_mul, Nat.mul_succ]; omega
    omega

private theorem choose3_le_cube (m : Nat) : choose3 m ≤ m * m * m := by
  induction m with
  | zero => simp [choose3]
  | succ m ih =>
    simp only [choose3]
    have h2 := choose2_le_sq m
    have : (m + 1) * (m + 1) * (m + 1) = m * m * m + 3 * (m * m) + 3 * m + 1 := by
      simp [Nat.add_mul, Nat.mul_add]; omega
    omega

private theorem sym_layout_bounds {n : Nat} (c : QuantumCircuit n) :
    Bsym c ≤ Asym c ∧ Csym c ≤ 5 * Asym c ∧ Ssym c ≤ Asym c ∧
    CELLSsym c ≤ Asym c ∧ TBYTESsym c ≤ Asym c ∧ MULSsym c ≤ Asym c ∧
    KSCRsym c ≤ Asym c ∧ STEPSTRIDEsym c ≤ Asym c ∧ ACCCELLsym c ≤ Asym c ∧
    ACCSTRIDEsym c ≤ Asym c ∧ WSTRIDEsym c ≤ Asym c ∧ BINBASEsym c ≤ Asym c ∧
    SIMBASEsym c ≤ Asym c ∧ OUTsym c ≤ Asym c ∧
    choose2 (Msym c) ≤ Asym c ∧ choose3 (Msym c) ≤ Asym c := by
  have hord := symLayout_order c
  have hWstr : WSTRIDEsym c ≤ Asym c := by
    have : 1 * WSTRIDEsym c ≤ (n + 1) * WSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
    omega
  have hStep : STEPSTRIDEsym c ≤ WSTRIDEsym c := by
    unfold WSTRIDEsym
    have : 1 * STEPSTRIDEsym c ≤ (Lsym c + 1) * STEPSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
    omega
  have hAcc : ACCSTRIDEsym c ≤ WSTRIDEsym c := by unfold WSTRIDEsym; omega
  have hAccCell : ACCCELLsym c ≤ ACCSTRIDEsym c := by
    unfold ACCSTRIDEsym
    have hpos : 1 ≤ CELLSsym c := by unfold CELLSsym Ssym; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have : 1 * ACCCELLsym c ≤ CELLSsym c * ACCCELLsym c := Nat.mul_le_mul_right _ hpos
    omega
  have hMuls : MULSsym c ≤ ACCCELLsym c := by unfold ACCCELLsym; omega
  have hKscr : KSCRsym c ≤ STEPSTRIDEsym c := by
    unfold STEPSTRIDEsym OPSCRsym
    have : 1 * KSCRsym c ≤ 2 * Ssym c * KSCRsym c := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
    omega
  have hB : Bsym c ≤ Asym c := by omega
  have hC : Csym c ≤ 5 * Asym c := by unfold Csym; omega
  have hTB : TBYTESsym c ≤ Asym c := by omega
  have hCL : CELLSsym c ≤ TBYTESsym c := by
    unfold TBYTESsym
    have hB1 : 1 ≤ Bsym c := by unfold Bsym; omega
    calc CELLSsym c = CELLSsym c * 1 := (Nat.mul_one _).symm
      _ ≤ CELLSsym c * Bsym c := Nat.mul_le_mul_left _ hB1
  have hS : Ssym c ≤ CELLSsym c := by
    unfold CELLSsym; exact Nat.le_mul_of_pos_right _ (by unfold Ssym; omega)
  have hch2 : choose2 (Msym c) ≤ CELLSsym c := by
    have h1 := choose2_le_sq (Msym c)
    unfold CELLSsym Ssym
    have h2 : Msym c * Msym c ≤ (Msym c + 1) * (Msym c + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hch3 : choose3 (Msym c) ≤ KSCRsym c := by
    have h1 := choose3_le_cube (Msym c)
    have h2 : Msym c * Msym c * Msym c ≤ Ssym c * Ssym c * Ssym c :=
      Nat.mul_le_mul (Nat.mul_le_mul (by unfold Ssym; omega) (by unfold Ssym; omega)) (by unfold Ssym; omega)
    have h3 : Ssym c * Ssym c * Ssym c ≤ KSCRsym c := by
      unfold KSCRsym KRAWSTRIDE
      have hB1 : 1 ≤ Bsym c := by unfold Bsym; omega
      have h4 : Ssym c * Ssym c * Ssym c ≤ (Ssym c + 1) * Ssym c * Ssym c :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have h5 : (Ssym c + 1) * Ssym c * Ssym c ≤ (Ssym c + 1) * Ssym c * Ssym c * Bsym c :=
        Nat.le_mul_of_pos_right _ hB1
      omega
    omega
  exact ⟨hB, hC, by omega, by omega, hTB, by omega, by omega, by omega, by omega, by omega,
    hWstr, by omega, by omega, by omega, by omega, by omega⟩

private theorem SYMG_le {n : Nat} (c : QuantumCircuit n) (r : Rg) :
    SYMG c r ≤ 5 * (n + c.ancillas + Asym c + c.gates.length + 10) := by
  have hb := sym_layout_bounds c
  have hM : Msym c = n + c.ancillas := rfl
  have hL : Lsym c = c.gates.length := rfl
  have hO : c.output.val < Msym c := c.output.isLt
  have hW : Wsym c = n + Asym c := rfl
  rcases r with ⟨v, hv⟩
  unfold SYMG
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 =>
    simp only; omega
  | _ + 20 => simp only; omega

private theorem sym_ex_eval_congr {e : Ex NR} {σ₁ σ₂ : Regs NR}
    (h : ∀ r ∈ e.regs, σ₁ r = σ₂ r) : e.eval σ₁ = e.eval σ₂ := by
  induction e with
  | const _ => rfl
  | reg r => exact h r (by simp [Ex.regs])
  | add a b iha ihb =>
    simp only [Ex.eval]
    rw [iha (fun r hr => h r (by simp [Ex.regs, hr])), ihb (fun r hr => h r (by simp [Ex.regs, hr]))]
  | sub a b iha ihb =>
    simp only [Ex.eval]
    rw [iha (fun r hr => h r (by simp [Ex.regs, hr])), ihb (fun r hr => h r (by simp [Ex.regs, hr]))]
  | mul a b iha ihb =>
    simp only [Ex.eval]
    rw [iha (fun r hr => h r (by simp [Ex.regs, hr])), ihb (fun r hr => h r (by simp [Ex.regs, hr]))]

private theorem sym_ex_allLe_congr {e : Ex NR} {σ₁ σ₂ : Regs NR} {B : Nat}
    (h : ∀ r ∈ e.regs, σ₁ r = σ₂ r) : e.AllLe σ₁ B ↔ e.AllLe σ₂ B := by
  induction e with
  | const _ => simp [Ex.AllLe]
  | reg r => simp [Ex.AllLe, h r (by simp [Ex.regs])]
  | add a b iha ihb =>
    have ha := sym_ex_eval_congr (e := a) (fun r hr => h r (by simp [Ex.regs, hr]))
    have hb := sym_ex_eval_congr (e := b) (fun r hr => h r (by simp [Ex.regs, hr]))
    simp only [Ex.AllLe, ha, hb, iha (fun r hr => h r (by simp [Ex.regs, hr])),
      ihb (fun r hr => h r (by simp [Ex.regs, hr]))]
  | sub a b iha ihb =>
    simp only [Ex.AllLe, iha (fun r hr => h r (by simp [Ex.regs, hr])),
      ihb (fun r hr => h r (by simp [Ex.regs, hr]))]
  | mul a b iha ihb =>
    have ha := sym_ex_eval_congr (e := a) (fun r hr => h r (by simp [Ex.regs, hr]))
    have hb := sym_ex_eval_congr (e := b) (fun r hr => h r (by simp [Ex.regs, hr]))
    simp only [Ex.AllLe, ha, hb, iha (fun r hr => h r (by simp [Ex.regs, hr])),
      ihb (fun r hr => h r (by simp [Ex.regs, hr]))]

/-- Phase 1A: read `ancillas`, `output`, compute `M`, and count `L = c.gates.length`. -/
def symReadHdr : Stmt NR := mgReadHdr

private def symBase0 {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rM (Msym c)) cwL (Lsym c)

private theorem symReadHdr_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w symReadHdr (init0 n) 0 (symBase0 c) w.length (cb B 6000 3) [] := by
  intro w
  have hc0 : Clean (init0 n) := fun s hs => by
    unfold init0
    have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
    simp [this]
  have hz0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have h1 := readN_spec (w := w) B rANC (by decide) (init0 n) hc0 (hz0 rANC (by decide)) []
    (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) c.ancillas
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by omega)
  let p1 := (encodeNat c.ancillas ++ [OutSym.sep]).length
  rw [show ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 = p1 by simp [p1]] at h1
  let ρ1 := setR (init0 n) rANC c.ancillas
  have hc1 : Clean ρ1 := hc0.setR rANC (by decide) _
  have h2 := readN_spec (w := w) B rOQ (by decide) ρ1 hc1
    (by simp (disch := decide) only [ρ1, setR_other]; exact hz0 rOQ (by decide))
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by have := c.output.isLt; omega)
  let ph := (encodeHeader c.ancillas c.output.val).length
  rw [show p1 + (encodeNat c.output.val).length + 1 = ph by simp [ph, p1, encodeHeader]; omega] at h2
  let ρ2 := setR ρ1 rOQ c.output.val
  have hc2 : Clean ρ2 := hc1.setR rOQ (by decide) _
  have h3 := setE_to (w := w) B rM (by decide) (.add (.reg rN) (.reg rANC)) (by decide) ρ2 ph hc2
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, setR_other, setR_same]; unfold init0; simp; omega)
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rM (by decide))
    (Msym c) (by simp (disch := decide) only [Ex.eval, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  let ρ3 := setR ρ2 rM (Msym c)
  have hc3 : Clean ρ3 := hc2.setR rM (by decide) _
  let St : Nat → Regs NR := fun k => setR ρ3 cwL k
  let nx : QGate (n + c.ancillas) → Nat → Nat := fun _ k => k + 1
  have hFold : ∀ (gs : List (QGate (n + c.ancillas))) (k : Nat),
      scanFold nx gs k = k + gs.length := by
    intro gs; induction gs with
    | nil => intro k; simp [scanFold]
    | cons _ rest ih => intro k; simp [scanFold, nx, ih]; omega
  have hStC : ∀ k, Clean (St k) := fun k => hc3.setR _ (by decide) _
  have hSt0 : ∀ k, St k rFL = 0 ∧ St k rG1 = 0 ∧ St k rG2 = 0 ∧ St k rG3 = 0 := fun k =>
    ⟨by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rFL (by decide),
     by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rG1 (by decide),
     by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rG2 (by decide),
     by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rG3 (by decide)⟩
  have hScan := scan_spec (w := w) (m := n + c.ancillas) B 10 2 (by decide)
    (.inc cwL) (.inc cwL) (.inc cwL) (.inc cwL)
    St nx (fun _ _ => []) hStC hSt0 (by omega) (fun _ _ => True)
    (fun _ _ _ _ => trivial)
    (fun _ k a p _ => by
      let τ := setR (setR (St k) rFL 1) rG3 a.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) = setR (setR (St (nx (.x a) k)) rFL 1) rG3 a.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ hf, setR_other _ _ hl]
      rw [hEq] at h; exact h.mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega))
    (fun _ k a b hne p _ => by
      let τ := setR (setR (setR (St k) rFL 1) rG1 a.val) rG3 b.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) = setR (setR (setR (St (nx (.cnot a b hne) k)) rFL 1) rG1 a.val) rG3 b.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h1 : u = rG1; · subst h1; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ h1, setR_other _ _ hf, setR_other _ _ hl]
      rw [hEq] at h; exact h.mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega))
    (fun _ k a b d h12 h13 p _ => by
      let τ := setR (setR (setR (setR (St k) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) = setR (setR (setR (setR (St (nx (.toffoli a b d h12 h13) k)) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h2 : u = rG2; · subst h2; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h1 : u = rG1; · subst h1; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ hf, setR_other _ _ hl]
      rw [hEq] at h; exact h.mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega))
    (fun _ k a p _ => by
      let τ := setR (setR (St k) rFL 1) rG3 a.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) = setR (setR (St (nx (.h a) k)) rFL 1) rG3 a.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ hf, setR_other _ _ hl]
      rw [hEq] at h; exact h.mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega))
    c.gates 0 (encodeHeader c.ancillas c.output.val)
    (by simp [w, encodeQuantumCircuit]) (by omega) trivial
  have hst0 : St 0 = ρ3 := setR_of_eq _ _ _ (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hz0 cwL (by decide))
  rw [hst0, hFold, Nat.zero_add] at hScan
  have hout0 : scanOut (fun _ _ => []) nx c.gates 0 = [] := by
    have : ∀ gs k, scanOut (fun _ _ => []) nx gs k = [] := by
      intro gs; induction gs with
      | nil => intro _; rfl
      | cons _ r ih => intro k; simp [scanOut, ih]
    exact this c.gates 0
  rw [hout0] at hScan
  refine ((h1.seq (h2.seq (h3.seq hScan))).mono ?_).out (by simp)
  have h1c := cb_d (B := B) (c := 200) (d := 2) (d' := 3) (by decide)
  have h3c := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
  change cb B 200 2 + (cb B 200 2 + (cb B 620 2 + cb B 910 3)) ≤ cb B 6000 3
  unfold cb at *; omega

/-- Phase 1B: compute `choose2 M` and `choose3 M` in `symCH2` and `symCH3`. -/
def symComputeChoose : Stmt NR :=
  .seq (setE symL1C (.reg rM))
    (.seq (.whileNZ symL1C
      (.seq (setE symL2 (.add (.reg symCH3) (.reg symCH2)))
        (.seq (clear symCH3)
          (.seq (setE symCH3 (.reg symL2))
            (.seq (clear symL2)
              (.seq (setE symL2 (.add (.reg symCH2) (.reg symL1)))
                (.seq (clear symCH2)
                  (.seq (setE symCH2 (.reg symL2))
                    (.seq (clear symL2)
                      (.seq (.inc symL1) (.dec symL1C)))))))))))
      (clear symL1))

private def symBase1 {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  setR (setR (symBase0 c) symCH2 (choose2 (Msym c))) symCH3 (choose3 (Msym c))

private theorem choose2_mono {a b : Nat} (h : a ≤ b) : choose2 a ≤ choose2 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [choose2]; omega

private theorem choose3_mono {a b : Nat} (h : a ≤ b) : choose3 a ≤ choose3 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [choose3]; omega

private theorem symComputeChoose_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) symComputeChoose (symBase0 c) p (symBase1 c) p (cb B 6000 3) [] := by
  let w := encodeQuantumCircuit c
  let M := Msym c
  have hb := sym_layout_bounds c
  have hz0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have hc0 : Clean (symBase0 c) := by
    have hinit : Clean (init0 n) := fun s hs => by
      unfold init0
      have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
      simp [this]
    exact (((hinit.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  let St : Nat → Regs NR := fun i =>
    setR (setR (setR (setR (symBase0 c) symL1 i) symL1C (M - i)) symCH2 (choose2 i)) symCH3 (choose3 i)
  have hInit := setE_to (w := w) B symL1C (by decide) (.reg rM) (by decide) (symBase0 c) p hc0
    (by simp (disch := decide) only [Ex.AllLe, symBase0, setR_other, setR_same]; unfold Msym; omega)
    (by simp (disch := decide) only [symBase0, setR_other]; exact hz0 symL1C (by decide))
    M (by simp (disch := decide) only [Ex.eval, symBase0, setR_other, setR_same]; rfl) (by decide)
  have hSt0 : setR (symBase0 c) symL1C M = St 0 := by
    funext u
    by_cases h1 : u = symCH3; · subst h1; simp (disch := decide) only [St, symBase0, setR_other, setR_same, choose3]; exact hz0 symCH3 (by decide)
    by_cases h2 : u = symCH2; · subst h2; simp (disch := decide) only [St, symBase0, setR_other, setR_same, choose2]; exact hz0 symCH2 (by decide)
    by_cases h3 : u = symL1C; · subst h3; simp (disch := decide) only [St, setR_other, setR_same, Nat.sub_zero]
    by_cases h4 : u = symL1; · subst h4; simp (disch := decide) only [St, symBase0, setR_other, setR_same]; exact hz0 symL1 (by decide)
    simp [St, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
  rw [hSt0] at hInit
  let body : Stmt NR :=
    .seq (setE symL2 (.add (.reg symCH3) (.reg symCH2)))
      (.seq (clear symCH3)
        (.seq (setE symCH3 (.reg symL2))
          (.seq (clear symL2)
            (.seq (setE symL2 (.add (.reg symCH2) (.reg symL1)))
              (.seq (clear symCH2)
                (.seq (setE symCH2 (.reg symL2))
                  (.seq (clear symL2)
                    (.seq (.inc symL1) (.dec symL1C)))))))))
  have hStep : ∀ i < M, Runs w body (St i) p (St (i + 1)) p (cb B 4000 2) [] := by
    intro i hi
    have hcI : Clean (St i) := (((hc0.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
    have hch2_le : choose2 (i + 1) ≤ B := by
      have h1 := choose2_mono (show i + 1 ≤ Msym c by unfold M at hi; omega); omega
    have hch3_le : choose3 (i + 1) ≤ B := by
      have h1 := choose3_mono (show i + 1 ≤ Msym c by unfold M at hi; omega); omega
    have hi_le : i ≤ B := by unfold M Msym at hi; omega
    have hch2i : choose2 i ≤ B := Nat.le_trans (choose2_mono (by omega)) hch2_le
    have hch3i : choose3 i ≤ B := Nat.le_trans (choose3_mono (by omega)) hch3_le
    have s1 := setE_to (w := w) B symL2 (by decide) (.add (.reg symCH3) (.reg symCH2)) (by decide) (St i) p hcI
      (by simp (disch := decide) only [Ex.AllLe, Ex.eval, St, setR_other, setR_same]
          simp only [choose3] at hch3_le; omega)
      (by simp (disch := decide) only [St, symBase0, setR_other]; exact hz0 symL2 (by decide))
      (choose3 (i + 1)) (by simp (disch := decide) only [Ex.eval, St, setR_other, setR_same]; rfl) (by decide)
    let τ1 := setR (St i) symL2 (choose3 (i + 1))
    have hc1 : Clean τ1 := hcI.setR _ (by decide) _
    have s2 := clear_spec (w := w) symCH3 τ1 p
    let τ2 := setR τ1 symCH3 0
    have hc2 : Clean τ2 := hc1.setR _ (by decide) _
    have s3 := setE_to (w := w) B symCH3 (by decide) (.reg symL2) (by decide) τ2 p hc2
      (by simp (disch := decide) only [Ex.AllLe, τ2, τ1, setR_other, setR_same]; exact hch3_le)
      (by simp [τ2, setR_same]) (choose3 (i + 1))
      (by simp (disch := decide) only [Ex.eval, τ2, τ1, setR_other, setR_same]) (by decide)
    let τ3 := setR τ2 symCH3 (choose3 (i + 1))
    have hc3 : Clean τ3 := hc2.setR _ (by decide) _
    have s4 := clear_spec (w := w) symL2 τ3 p
    let τ4 := setR τ3 symL2 0
    have hc4 : Clean τ4 := hc3.setR _ (by decide) _
    have s5 := setE_to (w := w) B symL2 (by decide) (.add (.reg symCH2) (.reg symL1)) (by decide) τ4 p hc4
      (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ4, τ3, τ2, τ1, St, setR_other, setR_same]
          simp only [choose2] at hch2_le; omega)
      (by simp [τ4, setR_same]) (choose2 (i + 1))
      (by simp (disch := decide) only [Ex.eval, τ4, τ3, τ2, τ1, St, setR_other, setR_same]; rfl) (by decide)
    let τ5 := setR τ4 symL2 (choose2 (i + 1))
    have hc5 : Clean τ5 := hc4.setR _ (by decide) _
    have s6 := clear_spec (w := w) symCH2 τ5 p
    let τ6 := setR τ5 symCH2 0
    have hc6 : Clean τ6 := hc5.setR _ (by decide) _
    have s7 := setE_to (w := w) B symCH2 (by decide) (.reg symL2) (by decide) τ6 p hc6
      (by simp (disch := decide) only [Ex.AllLe, τ6, τ5, setR_other, setR_same]; exact hch2_le)
      (by simp [τ6, setR_same]) (choose2 (i + 1))
      (by simp (disch := decide) only [Ex.eval, τ6, τ5, setR_other, setR_same]) (by decide)
    let τ7 := setR τ6 symCH2 (choose2 (i + 1))
    have s8 := clear_spec (w := w) symL2 τ7 p
    let τ8 := setR τ7 symL2 0
    have s9 : Runs w (.inc symL1) τ8 p (setR τ8 symL1 (τ8 symL1 + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc _ _ _⟩
    let τ9 := setR τ8 symL1 (τ8 symL1 + 1)
    have s10 : Runs w (.dec symL1C) τ9 p (setR τ9 symL1C (τ9 symL1C - 1)) p 2 [] := ⟨2, Nat.le_refl _, Exec.dec _ _ _⟩
    have hFin : setR τ9 symL1C (τ9 symL1C - 1) = St (i + 1) := by
      funext u
      by_cases h1 : u = symL1C; · subst h1; simp (disch := decide) only [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, St, setR_other, setR_same]; omega
      by_cases h2 : u = symL1; · subst h2; simp (disch := decide) only [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, St, setR_other, setR_same]
      by_cases h3 : u = symL2; · subst h3; simp (disch := decide) only [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, St, symBase0, setR_other, setR_same]; exact (hz0 symL2 (by decide)).symm
      by_cases h4 : u = symCH2; · subst h4; simp (disch := decide) only [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, St, setR_other, setR_same]
      by_cases h5 : u = symCH3; · subst h5; simp (disch := decide) only [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, St, setR_other, setR_same]
      simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, St, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5]
    rw [hFin] at s10
    have hτ1 : τ1 symCH3 = choose3 i := by simp (disch := decide) only [τ1, St, setR_other, setR_same]
    have hτ3 : τ3 symL2 = choose3 (i + 1) := by simp (disch := decide) only [τ3, τ2, τ1, setR_other, setR_same]
    have hτ5 : τ5 symCH2 = choose2 i := by simp (disch := decide) only [τ5, τ4, τ3, τ2, τ1, St, setR_other, setR_same]
    have hτ7 : τ7 symL2 = choose2 (i + 1) := by simp (disch := decide) only [τ7, τ6, τ5, setR_other, setR_same]
    refine ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq s10))))))))).mono ?_).out (by simp)
    rw [hτ1, hτ3, hτ5, hτ7]
    have hB1 : 1 ≤ B + 1 := by omega
    have hpow : B + 1 ≤ (B + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hB1
    unfold cb at *; omega
  have hLoop : ∀ k, k ≤ M → Runs w (.whileNZ symL1C body) (St (M - k)) p (St M) p (k * (cb B 4000 2 + 4) + 2) [] := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : St (M - 0) symL1C = 0 := by simp (disch := decide) only [St, setR_other, setR_same, Nat.sub_zero, Nat.sub_self]
      have hW : Runs w (.whileNZ symL1C body) (St (M - 0)) p (St (M - 0)) p 2 [] := ⟨2, Nat.le_refl _, Exec.whileZ h0⟩
      simpa using hW
    | succ k ih =>
      intro hk
      have hnz : St (M - (k + 1)) symL1C ≠ 0 := by
        simp (disch := decide) only [St, setR_other, setR_same]; omega
      have h1 := hStep (M - (k + 1)) (by omega)
      have hEq : M - (k + 1) + 1 = M - k := by omega
      rw [hEq] at h1
      have h2 := ih (by omega)
      obtain ⟨c1, hc1, hex1⟩ := h1
      obtain ⟨c2, hc2, hex2⟩ := h2
      refine ⟨c1 + c2 + 4, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · simpa using Exec.whileS hnz hex1 hex2
  have hL := hLoop M (Nat.le_refl M)
  rw [Nat.sub_self] at hL
  have hClr := clear_spec (w := w) symL1 (St M) p
  have hFin : setR (St M) symL1 0 = symBase1 c := by
    funext u
    by_cases h1 : u = symL1; · subst h1; simp (disch := decide) only [symBase1, symBase0, setR_other, setR_same]; exact (hz0 symL1 (by decide)).symm
    by_cases h2 : u = symL1C; · subst h2; simp (disch := decide) only [St, symBase1, symBase0, setR_other, setR_same, Nat.sub_self]; exact (hz0 symL1C (by decide)).symm
    by_cases h3 : u = symCH2; · subst h3; simp (disch := decide) only [St, symBase1, setR_other, setR_same]; rfl
    by_cases h4 : u = symCH3; · subst h4; simp (disch := decide) only [St, symBase1, setR_other, setR_same]; rfl
    simp [St, symBase1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
  rw [hFin] at hClr
  have hStM : St M symL1 = M := by simp (disch := decide) only [St, setR_other, setR_same]
  refine ((hInit.seq (hL.seq hClr)).mono ?_).out (by simp)
  rw [hStM]
  have hMle : M ≤ B := by unfold M Msym; omega
  have h1 : M * (cb B 4000 2 + 4) + 2 ≤ cb B 4005 3 := by
    unfold cb
    have hp : (B + 1) ^ 3 = (B + 1) * (B + 1) ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1a : M * (4000 * (B + 1) ^ 2 + 4) ≤ (B + 1) * (4000 * (B + 1) ^ 2 + 4) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2a : 4 ≤ (B + 1) ^ 2 := by
      have : 2 ≤ B + 1 := by omega
      have : (B + 1) ≤ (B + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h3a : (B + 1) * (4000 * (B + 1) ^ 2 + 4) ≤ (B + 1) * (4001 * (B + 1) ^ 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h4a : (B + 1) * (4001 * (B + 1) ^ 2) = 4001 * (B + 1) ^ 3 := by rw [hp]; ac_rfl
    have h5a : 1 ≤ (B + 1) ^ 3 := Nat.one_le_pow 3 (B + 1) (by omega)
    omega
  have hInitD := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
  have hClrD : 2 * M + 2 ≤ cb B 10 3 := by
    have : 2 * M + 2 ≤ 2 * (B + 1) := by omega
    have h1a := cb_d (B := B) (c := 2) (d := 1) (d' := 3) (by decide)
    unfold cb at *; rw [Nat.pow_one] at h1a; omega
  unfold cb at *; omega

/-- Phase 1C: compute all SymSubspace layout constants in registers `0..19`. -/
def symLayoutA : Stmt NR :=
  .seq (setE cwB (.add (.add (.mul (.const 3) (.reg rM)) (.mul (.const 2) (.reg cwL))) (.const 5)))
    (.seq (setE cwC (.add (.mul (.const 4) (.reg cwB)) (.const 1)))
      (.seq (setE symS (.add (.reg rM) (.const 1)))
        (.seq (setE cwCELLS (.mul (.reg symS) (.reg symS)))
          (.seq (setE cwTBYTES (.mul (.reg cwCELLS) (.reg cwB)))
            (.seq (setE symMULS (.add (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB))
                                      (.mul (.reg cwB) (.reg cwC))))
              (.seq (setE symL1 (.add (.mul (.add (.reg symS) (.const 1)) (.reg cwTBYTES))
                      (.mul (.reg symS) (.mul (.reg cwCELLS) (.reg cwC)))))
                (.seq (setE symSTEP (.mul (.const 2) (.add (.reg cwTBYTES) (.mul (.reg symS) (.reg symL1)))))
                  (clear symL1))))))))

def symLayoutB : Stmt NR :=
  .seq (setE symACC (.add (.add (.add (.add (.reg cwB)
          (.mul (.reg cwCELLS) (.add (.add (.mul (.const 3) (.reg symMULS)) (.reg cwB)) (.reg cwC))))
          (.mul (.const 4) (.reg cwB))) (.mul (.const 4) (.reg cwC))) (.const 1)))
    (.seq (setE symWSTR (.add (.add (.mul (.add (.reg cwL) (.const 1)) (.reg symSTEP))
            (.mul (.const 2) (.reg symACC))) (.const 2)))
      (.seq (setE symSIM (.add (.add (.add (.add (.add (.reg cwB)
              (.mul (.add (.reg rN) (.const 1)) (.add (.reg rN) (.const 1))))
              (.reg rN)) (.const 1)) (.reg cwTBYTES)) (.mul (.reg cwCELLS) (.reg cwC))))
        (.seq (setE cwOUT (.add (.reg symSIM) (.mul (.add (.reg rN) (.const 1)) (.reg symWSTR))))
          (.seq (setE cwA (.add (.reg cwOUT) (.const 1)))
            (setE rW (.add (.reg rN) (.reg cwA)))))))

def symLayout : Stmt NR := .seq symLayoutA symLayoutB

def symSetup : Stmt NR := .seq symReadHdr (.seq symComputeChoose symLayout)

private def symBase2 {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  setR (setR (setR (setR (setR (setR (setR (symBase1 c)
    cwB (Bsym c)) cwC (Csym c)) symS (Ssym c)) cwCELLS (CELLSsym c))
    cwTBYTES (TBYTESsym c)) symMULS (MULSsym c)) symSTEP (STEPSTRIDEsym c)

private theorem symLayoutA_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) symLayoutA (symBase1 c) p (symBase2 c) p (cb B 6000 2) [] := by
  have hz0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have hb := sym_layout_bounds c
  have hc0 : Clean (symBase1 c) := by
    have hinit : Clean (init0 n) := fun s hs => by
      unfold init0
      have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
      simp [this]
    exact (((((hinit.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hB_le : Bsym c ≤ B := by omega
  have hC_le : Csym c ≤ B := by omega
  have hS_le : Ssym c ≤ B := by omega
  have hCL_le : CELLSsym c ≤ B := by omega
  have hTB_le : TBYTESsym c ≤ B := by omega
  have hMUL_le : MULSsym c ≤ B := by omega
  have hSTEP_le : STEPSTRIDEsym c ≤ B := by omega
  have hKscr_le : KSCRsym c ≤ B := by omega
  let w := encodeQuantumCircuit c
  let ρ0 := symBase1 c
  have s1 := setE_to (w := w) B cwB (by decide)
    (.add (.add (.mul (.const 3) (.reg rM)) (.mul (.const 2) (.reg cwL))) (.const 5)) (by decide) ρ0 p hc0
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ0, symBase1, symBase0, setR_other, setR_same]
        unfold Bsym at hB_le; omega)
    (by simp (disch := decide) only [ρ0, symBase1, symBase0, setR_other]; exact hz0 cwB (by decide))
    (Bsym c) (by simp (disch := decide) only [Ex.eval, ρ0, symBase1, symBase0, setR_other, setR_same]; rfl) (by decide)
  let ρ1 := setR ρ0 cwB (Bsym c); have hc1 : Clean ρ1 := hc0.setR _ (by decide) _
  have s2 := setE_to (w := w) B cwC (by decide) (.add (.mul (.const 4) (.reg cwB)) (.const 1)) (by decide) ρ1 p hc1
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, setR_same]; unfold Csym at hC_le; omega)
    (by simp (disch := decide) only [ρ1, ρ0, symBase1, symBase0, setR_other]; exact hz0 cwC (by decide))
    (Csym c) (by simp (disch := decide) only [Ex.eval, ρ1, setR_same]; rfl) (by decide)
  let ρ2 := setR ρ1 cwC (Csym c); have hc2 : Clean ρ2 := hc1.setR _ (by decide) _
  have s3 := setE_to (w := w) B symS (by decide) (.add (.reg rM) (.const 1)) (by decide) ρ2 p hc2
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, ρ0, symBase1, symBase0, setR_other, setR_same]; unfold Ssym at hS_le; omega)
    (by simp (disch := decide) only [ρ2, ρ1, ρ0, symBase1, symBase0, setR_other]; exact hz0 symS (by decide))
    (Ssym c) (by simp (disch := decide) only [Ex.eval, ρ2, ρ1, ρ0, symBase1, symBase0, setR_other, setR_same]; rfl) (by decide)
  let ρ3 := setR ρ2 symS (Ssym c); have hc3 : Clean ρ3 := hc2.setR _ (by decide) _
  have s4 := setE_to (w := w) B cwCELLS (by decide) (.mul (.reg symS) (.reg symS)) (by decide) ρ3 p hc3
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ3, setR_same]; exact ⟨hCL_le, hS_le, hS_le⟩)
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, symBase1, symBase0, setR_other]; exact hz0 cwCELLS (by decide))
    (CELLSsym c) (by simp (disch := decide) only [Ex.eval, ρ3, setR_same]; rfl) (by decide)
  let ρ4 := setR ρ3 cwCELLS (CELLSsym c); have hc4 : Clean ρ4 := hc3.setR _ (by decide) _
  have s5 := setE_to (w := w) B cwTBYTES (by decide) (.mul (.reg cwCELLS) (.reg cwB)) (by decide) ρ4 p hc4
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; exact ⟨hTB_le, hCL_le, hB_le⟩)
    (by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, ρ0, symBase1, symBase0, setR_other]; exact hz0 cwTBYTES (by decide))
    (TBYTESsym c) (by simp (disch := decide) only [Ex.eval, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  let ρ5 := setR ρ4 cwTBYTES (TBYTESsym c); have hc5 : Clean ρ5 := hc4.setR _ (by decide) _
  have s6 := setE_to (w := w) B symMULS (by decide)
    (.add (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB)) (.mul (.reg cwB) (.reg cwC)))
    (by decide) ρ5 p hc5
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]
        unfold MULSsym MULSTRIDE at hMUL_le; unfold Csym; omega)
    (by simp (disch := decide) only [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, symBase1, symBase0, setR_other]; exact hz0 symMULS (by decide))
    (MULSsym c) (by simp (disch := decide) only [Ex.eval, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  let ρ6 := setR ρ5 symMULS (MULSsym c); have hc6 : Clean ρ6 := hc5.setR _ (by decide) _
  have hKscrEq : (Ssym c + 1) * TBYTESsym c + Ssym c * (CELLSsym c * Csym c) = KSCRsym c := by
    unfold KSCRsym KRAWSTRIDE TBYTESsym CELLSsym Csym; ac_rfl
  have hStepEq : 2 * (TBYTESsym c + Ssym c * KSCRsym c) = STEPSTRIDEsym c := by
    unfold STEPSTRIDEsym OPSCRsym; rw [Nat.mul_assoc]; omega
  have s7a := setE_to (w := w) B symL1 (by decide)
    (.add (.mul (.add (.reg symS) (.const 1)) (.reg cwTBYTES))
          (.mul (.reg symS) (.mul (.reg cwCELLS) (.reg cwC))))
    (by decide) ρ6 p hc6
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]
        have hK1 : (Ssym c + 1) * TBYTESsym c ≤ KSCRsym c := by rw [← hKscrEq]; omega
        have hK2 : Ssym c * (CELLSsym c * Csym c) ≤ KSCRsym c := by rw [← hKscrEq]; omega
        have hK3 : CELLSsym c * Csym c ≤ Ssym c * (CELLSsym c * Csym c) :=
          Nat.le_mul_of_pos_left _ (by unfold Ssym; omega)
        rw [hKscrEq]
        exact ⟨hKscr_le, ⟨by omega, ⟨by omega, hS_le, by omega⟩, hTB_le⟩,
               ⟨by omega, hS_le, ⟨by omega, hCL_le, hC_le⟩⟩⟩)
    (by simp (disch := decide) only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, symBase1, symBase0, setR_other]; exact hz0 symL1 (by decide))
    (KSCRsym c) (by simp (disch := decide) only [Ex.eval, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; exact hKscrEq) (by decide)
  let ρ6a := setR ρ6 symL1 (KSCRsym c); have hc6a : Clean ρ6a := hc6.setR _ (by decide) _
  have s7b := setE_to (w := w) B symSTEP (by decide)
    (.mul (.const 2) (.add (.reg cwTBYTES) (.mul (.reg symS) (.reg symL1))))
    (by decide) ρ6a p hc6a
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ6a, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]
        have hSK : Ssym c * KSCRsym c ≤ STEPSTRIDEsym c := by unfold STEPSTRIDEsym OPSCRsym; rw [Nat.mul_assoc]; omega
        rw [hStepEq]
        exact ⟨hSTEP_le, by omega, ⟨by omega, hTB_le, ⟨by omega, hS_le, hKscr_le⟩⟩⟩)
    (by simp (disch := decide) only [ρ6a, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, symBase1, symBase0, setR_other]; exact hz0 symSTEP (by decide))
    (STEPSTRIDEsym c) (by simp (disch := decide) only [Ex.eval, ρ6a, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; exact hStepEq) (by decide)
  let ρ6b := setR ρ6a symSTEP (STEPSTRIDEsym c)
  have s7c := clear_spec (w := w) symL1 ρ6b p
  have hρ6b_eq : setR ρ6b symL1 0 = symBase2 c := by
    funext u
    by_cases h1 : u = symL1
    · subst h1; simp (disch := decide) only [ρ6b, ρ6a, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, symBase2, symBase1, symBase0, setR_other, setR_same]; exact (hz0 symL1 (by decide)).symm
    · by_cases h2 : u = symSTEP
      · subst h2; simp (disch := decide) only [ρ6b, symBase2, setR_other, setR_same]
      · simp only [ρ6b, ρ6a, setR_other _ _ h1, setR_other _ _ h2]; simp only [symBase2, setR_other _ _ h2]; rfl
  rw [hρ6b_eq] at s7c
  have hρ6b_L1 : ρ6b symL1 = KSCRsym c := by simp (disch := decide) only [ρ6b, ρ6a, setR_other, setR_same]
  refine ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7a.seq (s7b.seq s7c)))))))).mono ?_).out (by simp)
  rw [hρ6b_L1]
  have hB1 : 1 ≤ B + 1 := by omega
  have hpow : B + 1 ≤ (B + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hB1
  unfold cb at *; omega

private theorem symLayoutB_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) symLayoutB (symBase2 c) p (SYMG c) p (cb B 6000 2) [] := by
  have hz0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have hb := sym_layout_bounds c
  have hord := symLayout_order c
  have hc7 : Clean (symBase2 c) := by
    have hinit : Clean (init0 n) := fun s hs => by
      unfold init0
      have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
      simp [this]
    have hc1 : Clean (symBase1 c) :=
      (((((hinit.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
    exact ((((((hc1.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hA_le : Asym c ≤ B := by omega
  have hL_le : Lsym c ≤ B := by unfold Lsym; omega
  have hB_le : Bsym c ≤ B := by omega
  have hC_le : Csym c ≤ B := by omega
  have hCL_le : CELLSsym c ≤ B := by omega
  have hMUL_le : MULSsym c ≤ B := by omega
  have hSTEP_le : STEPSTRIDEsym c ≤ B := by omega
  have hACC_le : ACCSTRIDEsym c ≤ B := by omega
  have hWSTR_le : WSTRIDEsym c ≤ B := by omega
  have hSIM_le : SIMBASEsym c ≤ B := by omega
  have hOUT_le : OUTsym c ≤ B := by omega
  have hW_le : Wsym c ≤ B := by unfold Wsym; omega
  let w := encodeQuantumCircuit c
  let ρ7 := symBase2 c
  have hinitN : init0 n rN = n := rfl
  have s8 := setE_to (w := w) B symACC (by decide)
    (.add (.add (.add (.add (.reg cwB)
      (.mul (.reg cwCELLS) (.add (.add (.mul (.const 3) (.reg symMULS)) (.reg cwB)) (.reg cwC))))
      (.mul (.const 4) (.reg cwB))) (.mul (.const 4) (.reg cwC))) (.const 1))
    (by decide) ρ7 p hc7
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ7, symBase2, setR_other, setR_same]
        have hAccC : 3 * MULSsym c + Bsym c + Csym c = ACCCELLsym c := rfl
        have hCA : CELLSsym c * ACCCELLsym c ≤ ACCSTRIDEsym c := by unfold ACCSTRIDEsym; omega
        have hAccC_le : ACCCELLsym c ≤ B := by omega
        have h3M : 3 * MULSsym c ≤ ACCCELLsym c := by unfold ACCCELLsym; omega
        unfold ACCSTRIDEsym at hACC_le; rw [hAccC]
        exact ⟨by omega, ⟨by omega, ⟨by omega, ⟨by omega, hB_le, ⟨by omega, hCL_le, ⟨hAccC_le, ⟨by omega, ⟨by omega, by omega, hMUL_le⟩, hB_le⟩, hC_le⟩⟩⟩, ⟨by omega, by omega, hB_le⟩⟩, ⟨by omega, by omega, hC_le⟩⟩, by omega⟩)
    (by simp (disch := decide) only [ρ7, symBase2, symBase1, symBase0, setR_other]; exact hz0 symACC (by decide))
    (ACCSTRIDEsym c) (by simp (disch := decide) only [Ex.eval, ρ7, symBase2, setR_other, setR_same]; rfl) (by decide)
  let ρ8 := setR ρ7 symACC (ACCSTRIDEsym c); have hc8 : Clean ρ8 := hc7.setR _ (by decide) _
  have s9 := setE_to (w := w) B symWSTR (by decide)
    (.add (.add (.mul (.add (.reg cwL) (.const 1)) (.reg symSTEP)) (.mul (.const 2) (.reg symACC))) (.const 2))
    (by decide) ρ8 p hc8
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ8, ρ7, symBase2, symBase1, symBase0, setR_other, setR_same]
        have hL1 : Lsym c + 1 ≤ B := by unfold Lsym; omega
        unfold WSTRIDEsym at hWSTR_le
        exact ⟨by omega, ⟨by omega, ⟨by omega, ⟨hL1, hL_le, by omega⟩, hSTEP_le⟩, ⟨by omega, by omega, hACC_le⟩⟩, by omega⟩)
    (by simp (disch := decide) only [ρ8, ρ7, symBase2, symBase1, symBase0, setR_other]; exact hz0 symWSTR (by decide))
    (WSTRIDEsym c) (by simp (disch := decide) only [Ex.eval, ρ8, ρ7, symBase2, symBase1, symBase0, setR_other, setR_same]; rfl) (by decide)
  let ρ9 := setR ρ8 symWSTR (WSTRIDEsym c); have hc9 : Clean ρ9 := hc8.setR _ (by decide) _
  have s10 := setE_to (w := w) B symSIM (by decide)
    (.add (.add (.add (.add (.add (.reg cwB) (.mul (.add (.reg rN) (.const 1)) (.add (.reg rN) (.const 1))))
      (.reg rN)) (.const 1)) (.reg cwTBYTES)) (.mul (.reg cwCELLS) (.reg cwC)))
    (by decide) ρ9 p hc9
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, setR_other, setR_same, hinitN]
        unfold SIMBASEsym BINBASEsym notOutWire HWBASEsym at hSIM_le; omega)
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, setR_other]; exact hz0 symSIM (by decide))
    (SIMBASEsym c) (by simp (disch := decide) only [Ex.eval, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, setR_other, setR_same, hinitN]; rfl) (by decide)
  let ρ10 := setR ρ9 symSIM (SIMBASEsym c); have hc10 : Clean ρ10 := hc9.setR _ (by decide) _
  have s11 := setE_to (w := w) B cwOUT (by decide)
    (.add (.reg symSIM) (.mul (.add (.reg rN) (.const 1)) (.reg symWSTR))) (by decide) ρ10 p hc10
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, setR_other, setR_same, hinitN]
        unfold OUTsym at hOUT_le; omega)
    (by simp (disch := decide) only [ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, setR_other]; exact hz0 cwOUT (by decide))
    (OUTsym c) (by simp (disch := decide) only [Ex.eval, ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, setR_other, setR_same, hinitN]; rfl) (by decide)
  let ρ11 := setR ρ10 cwOUT (OUTsym c); have hc11 : Clean ρ11 := hc10.setR _ (by decide) _
  have s12 := setE_to (w := w) B cwA (by decide) (.add (.reg cwOUT) (.const 1)) (by decide) ρ11 p hc11
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ11, setR_same]; unfold Asym at hA_le; omega)
    (by simp (disch := decide) only [ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, setR_other]; exact hz0 cwA (by decide))
    (Asym c) (by simp (disch := decide) only [Ex.eval, ρ11, setR_same]; rfl) (by decide)
  let ρ12 := setR ρ11 cwA (Asym c); have hc12 : Clean ρ12 := hc11.setR _ (by decide) _
  have s13 := setE_to (w := w) B rW (by decide) (.add (.reg rN) (.reg cwA)) (by decide) ρ12 p hc12
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, setR_other, setR_same, hinitN]
        unfold Wsym at hW_le; omega)
    (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, setR_other]; exact hz0 rW (by decide))
    (Wsym c) (by simp (disch := decide) only [Ex.eval, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, setR_other, setR_same, hinitN]; rfl) (by decide)
  have hFin : setR ρ12 rW (Wsym c) = SYMG c := by
    funext r
    rcases r with ⟨v, hv⟩
    by_cases h20 : 20 ≤ v
    · have hne : ∀ k : Rg, k.val < 20 → (⟨v, hv⟩ : Rg) ≠ k := fun k hk h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [SYMG_hi c ⟨v, hv⟩ h20]
      dsimp only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0]
      repeat rw [setR_other _ _ (hne _ (by decide))]
      exact hz0 _ (hne rN (by decide))
    · have hcase : ∀ (k : Rg), (⟨v, hv⟩ : Rg) = k → setR ρ12 rW (Wsym c) k = SYMG c k →
          setR ρ12 rW (Wsym c) ⟨v, hv⟩ = SYMG c ⟨v, hv⟩ := fun _ hk h => hk ▸ h
      match v with
      | 0  => exact hcase rN rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, SYMG, setR_other, hinitN]; rfl)
      | 1  => exact hcase rANC rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, SYMG, setR_other, setR_same]; rfl)
      | 2  => exact hcase rOQ rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, SYMG, setR_other, setR_same]; rfl)
      | 3  => exact hcase symCH2 rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, SYMG, setR_other, setR_same]; rfl)
      | 4  => exact hcase rM rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, SYMG, setR_other, setR_same]; rfl)
      | 5  => exact hcase cwL rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, symBase0, SYMG, setR_other, setR_same]; rfl)
      | 6  => exact hcase cwB rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, SYMG, setR_other, setR_same]; rfl)
      | 7  => exact hcase cwC rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, SYMG, setR_other, setR_same]; rfl)
      | 8  => exact hcase symS rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, SYMG, setR_other, setR_same]; rfl)
      | 9  => exact hcase symCH3 rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, symBase1, SYMG, setR_other, setR_same]; rfl)
      | 10 => exact hcase cwCELLS rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, SYMG, setR_other, setR_same]; rfl)
      | 11 => exact hcase cwTBYTES rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, SYMG, setR_other, setR_same]; rfl)
      | 12 => exact hcase symMULS rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, SYMG, setR_other, setR_same]; rfl)
      | 13 => exact hcase cwA rfl (by simp (disch := decide) only [ρ12, SYMG, setR_other, setR_same]; rfl)
      | 14 => exact hcase rW rfl (by simp (disch := decide) only [ρ12, SYMG, setR_same]; rfl)
      | 15 => exact hcase cwOUT rfl (by simp (disch := decide) only [ρ12, ρ11, SYMG, setR_other, setR_same]; rfl)
      | 16 => exact hcase symSTEP rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, symBase2, SYMG, setR_other, setR_same]; rfl)
      | 17 => exact hcase symACC rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, SYMG, setR_other, setR_same]; rfl)
      | 18 => exact hcase symWSTR rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, SYMG, setR_other, setR_same]; rfl)
      | 19 => exact hcase symSIM rfl (by simp (disch := decide) only [ρ12, ρ11, ρ10, SYMG, setR_other, setR_same]; rfl)
      | _ + 20 => omega
  rw [hFin] at s13
  refine ((s8.seq (s9.seq (s10.seq (s11.seq (s12.seq s13))))).mono ?_).out (by simp)
  unfold cb at *; omega

private theorem symLayout_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) symLayout (symBase1 c) p (SYMG c) p (cb B 12000 2) [] := by
  refine ((symLayoutA_spec c B p hB).seq (symLayoutB_spec c B p hB)).mono ?_ |>.out (by simp)
  unfold cb at *; omega

theorem symSetup_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) symSetup (init0 n) 0 (SYMG c) (encodeQuantumCircuit c).length
      (cb B 25000 3) [] := by
  have h1 := symReadHdr_spec c B hB
  have h2 := symComputeChoose_spec c B (encodeQuantumCircuit c).length hB
  have h3 := symLayout_spec c B (encodeQuantumCircuit c).length hB
  have h3d := cb_d (B := B) (c := 12000) (d := 2) (d' := 3) (by decide)
  refine ((h1.seq (h2.seq h3)).mono ?_).out (by simp)
  unfold cb at *; omega

/-- Phase 2: emit the classical circuit header `encodeHeader (Asym c) (OUTsym c)`. -/
def symHeader : Stmt NR := cwHeader

theorem symHeader_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) symHeader (SYMG c) p (SYMG c) p (cb B 4000 2)
      (encodeHeader (Asym c) (OUTsym c)) := by
  have hz := SYMG_clean c
  have hOUT_le : OUTsym c ≤ Asym c := by unfold Asym; omega
  have e1 := emitN_spec (w := encodeQuantumCircuit c) B cwA (by decide) (by decide) (SYMG c) p
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (by rw [SYMG_A]; omega)
  have e2 := Runs.emit (w := encodeQuantumCircuit c) .sep (SYMG c) p
  have e3 := emitN_spec (w := encodeQuantumCircuit c) B cwOUT (by decide) (by decide) (SYMG c) p
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (by rw [SYMG_OUT]; omega)
  have e4 := Runs.emit (w := encodeQuantumCircuit c) .sep (SYMG c) p
  exact ((e1.seq (e2.seq (e3.seq e4))).mono (by
    have h1 := le_cb B 10 2
    have hd1 := cb_d (B := B) (c := 1) (d := 1) (d' := 2) (by decide)
    unfold cb at *; omega)).out (by simp [SYMG_A, SYMG_OUT, encodeHeader])

/-- Reusable helper: emit `copyRegG B (eSrc.eval σ) (eDst.eval σ)` using `symA1, symA2, cwQ2, cwQ3`. -/
def symEmitCopyRegEx (eSrc eDst : Ex NR) : Stmt NR :=
  .seq (setE symA1 eSrc)
    (.seq (setE symA2 eDst)
      (.seq (cwEmitCopyReg symA1 symA2)
        (.seq (clear symA2) (clear symA1))))

private theorem symEmitCopyRegEx_spec {w : List OutSym} (B : Nat) (eSrc eDst : Ex NR)
    (hgS : Good eSrc) (hgD : Good eDst) (hdD : symA1 ∉ eDst.regs)
    (hccS : eSrc.cc + 20 ≤ 600 ∧ eSrc.dd ≤ 2) (hccD : eDst.cc + 20 ≤ 600 ∧ eDst.dd ≤ 2)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hz1 : σ symA1 = 0) (hz2 : σ symA2 = 0)
    (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0)
    (hBB : σ cwB ≤ B) (haS : eSrc.AllLe σ B) (haD : eDst.AllLe σ B)
    (hbd : 2 * (eSrc.eval σ + σ cwB) + (eDst.eval σ + σ cwB) + σ rW + 3 ≤ B) :
    Runs w (symEmitCopyRegEx eSrc eDst) σ p σ p (cb B 10000 3)
      (E (σ rW) (copyRegG (σ cwB) (eSrc.eval σ) (eDst.eval σ))) := by
  let vS := eSrc.eval σ; let vD := eDst.eval σ
  have hs1 := setE_to (w := w) B symA1 (by decide) eSrc hgS σ p hc haS hz1 vS rfl hccS
  let σ1 := setR σ symA1 vS; have hc1 : Clean σ1 := hc.setR _ (by decide) _
  have heqD : ∀ r ∈ eDst.regs, σ1 r = σ r := fun r hr => setR_other _ _ (fun h => hdD (h ▸ hr))
  have hs2 := setE_to (w := w) B symA2 (by decide) eDst hgD σ1 p hc1
    ((sym_ex_allLe_congr heqD).mpr haD) (by simp (disch := decide) only [σ1, setR_other, hz2])
    vD (sym_ex_eval_congr heqD) hccD
  let σ2 := setR σ1 symA2 vD; have hc2 : Clean σ2 := hc1.setR _ (by decide) _
  have hcp := cwEmitCopyReg_spec (w := w) B symA1 symA2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σ2 p hc2
    (by simp (disch := decide) only [σ2, σ1, setR_other, hQ2])
    (by simp (disch := decide) only [σ2, σ1, setR_other, hQ3])
    (by simp (disch := decide) only [σ2, σ1, setR_other, hBB])
    (by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; exact hbd)
  have hcl2 := clear_spec (w := w) symA2 σ2 p
  have hcl1 := clear_spec (w := w) symA1 (setR σ2 symA2 0) p
  have hfin : setR (setR σ2 symA2 0) symA1 0 = σ := by
    funext r
    by_cases h1 : r = symA1; · subst h1; simp [setR_same, hz1]
    by_cases h2 : r = symA2; · subst h2; simp [setR_other _ _ h1, setR_same, hz2]
    simp [σ2, σ1, setR_other _ _ h1, setR_other _ _ h2]
  rw [hfin] at hcl1
  have hσ2A2 : σ2 symA2 = vD := by simp [σ2, setR_same]
  have hσ2A1 : (setR σ2 symA2 0) symA1 = vS := by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]
  have hσ2W : σ2 rW = σ rW := by simp (disch := decide) only [σ2, σ1, setR_other]
  have hσ2B : σ2 cwB = σ cwB := by simp (disch := decide) only [σ2, σ1, setR_other]
  have hσ2S : σ2 symA1 = vS := by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]
  refine ((hs1.seq (hs2.seq (hcp.seq (hcl2.seq hcl1)))).mono ?_).out (by
    simp only [List.nil_append, List.append_nil, hσ2W, hσ2B, hσ2S, hσ2A2]; rfl)
  rw [hσ2A2, hσ2A1]
  have h1d := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
  have hB1 : 1 ≤ B + 1 := by omega
  have hpow : B + 1 ≤ (B + 1) ^ 3 := by
    calc B + 1 = (B + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (B + 1) ^ 3 := Nat.pow_le_pow_right hB1 (by decide)
  unfold cb at *; omega

/-- Reusable helper: emit `addSubG B sub eX eY eOut eCar` using `symA1, symA2, symA3, symA4, cwQ1..cwQ4`. -/
def symEmitAddSubEx (sub : Bool) (eX eY eOut eCar : Ex NR) : Stmt NR :=
  .seq (setE symA1 eX)
    (.seq (setE symA2 eY)
      (.seq (setE symA3 eOut)
        (.seq (setE symA4 eCar)
          (.seq (if sub then .seq (.inc cwQ1) (.seq (cwEmitAddSub cwQ1 symA1 symA2 symA3 symA4) (.dec cwQ1))
                 else cwEmitAddSub cwQ1 symA1 symA2 symA3 symA4)
            (.seq (clear symA4) (.seq (clear symA3) (.seq (clear symA2) (clear symA1))))))))

private theorem symEmitAddSubEx_spec {w : List OutSym} (B : Nat) (sub : Bool)
    (eX eY eOut eCar : Ex NR)
    (hgX : Good eX) (hgY : Good eY) (hgO : Good eOut) (hgC : Good eCar)
    (hdY : symA1 ∉ eY.regs)
    (hdO : symA1 ∉ eOut.regs ∧ symA2 ∉ eOut.regs)
    (hdC : symA1 ∉ eCar.regs ∧ symA2 ∉ eCar.regs ∧ symA3 ∉ eCar.regs)
    (hccX : eX.cc + 20 ≤ 600 ∧ eX.dd ≤ 2) (hccY : eY.cc + 20 ≤ 600 ∧ eY.dd ≤ 2)
    (hccO : eOut.cc + 20 ≤ 600 ∧ eOut.dd ≤ 2) (hccC : eCar.cc + 20 ≤ 600 ∧ eCar.dd ≤ 2)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hz1 : σ symA1 = 0) (hz2 : σ symA2 = 0) (hz3 : σ symA3 = 0) (hz4 : σ symA4 = 0)
    (hQ1 : σ cwQ1 = 0) (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0) (hQ4 : σ cwQ4 = 0)
    (hB1 : 1 ≤ B) (hBB : σ cwB ≤ B)
    (haX : eX.AllLe σ B) (haY : eY.AllLe σ B) (haO : eOut.AllLe σ B) (haC : eCar.AllLe σ B)
    (hbd : 3 * (eX.eval σ + eY.eval σ + eOut.eval σ + eCar.eval σ + 5 * σ cwB + 10) + σ rW + 10 ≤ B) :
    Runs w (symEmitAddSubEx sub eX eY eOut eCar) σ p σ p (cb B 70000 3)
      (E (σ rW) (addSubG (σ cwB) sub (eX.eval σ) (eY.eval σ) (eOut.eval σ) (eCar.eval σ))) := by
  let vX := eX.eval σ; let vY := eY.eval σ; let vO := eOut.eval σ; let vC := eCar.eval σ
  have hs1 := setE_to (w := w) B symA1 (by decide) eX hgX σ p hc haX hz1 vX rfl hccX
  let σ1 := setR σ symA1 vX; have hc1 : Clean σ1 := hc.setR _ (by decide) _
  have heqY : ∀ r ∈ eY.regs, σ1 r = σ r := fun r hr => setR_other _ _ (fun h => hdY (h ▸ hr))
  have hs2 := setE_to (w := w) B symA2 (by decide) eY hgY σ1 p hc1
    ((sym_ex_allLe_congr heqY).mpr haY) (by simp (disch := decide) only [σ1, setR_other, hz2])
    vY (sym_ex_eval_congr heqY) hccY
  let σ2 := setR σ1 symA2 vY; have hc2 : Clean σ2 := hc1.setR _ (by decide) _
  have heqO : ∀ r ∈ eOut.regs, σ2 r = σ r := fun r hr => by
    have h2 : r ≠ symA2 := fun h => hdO.2 (h ▸ hr)
    have h1 : r ≠ symA1 := fun h => hdO.1 (h ▸ hr)
    simp only [σ2, σ1, setR_other _ _ h2, setR_other _ _ h1]
  have hs3 := setE_to (w := w) B symA3 (by decide) eOut hgO σ2 p hc2
    ((sym_ex_allLe_congr heqO).mpr haO) (by simp (disch := decide) only [σ2, σ1, setR_other, hz3])
    vO (sym_ex_eval_congr heqO) hccO
  let σ3 := setR σ2 symA3 vO; have hc3 : Clean σ3 := hc2.setR _ (by decide) _
  have heqC : ∀ r ∈ eCar.regs, σ3 r = σ r := fun r hr => by
    have h3 : r ≠ symA3 := fun h => hdC.2.2 (h ▸ hr)
    have h2 : r ≠ symA2 := fun h => hdC.2.1 (h ▸ hr)
    have h1 : r ≠ symA1 := fun h => hdC.1 (h ▸ hr)
    simp only [σ3, σ2, σ1, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
  have hs4 := setE_to (w := w) B symA4 (by decide) eCar hgC σ3 p hc3
    ((sym_ex_allLe_congr heqC).mpr haC) (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hz4])
    vC (sym_ex_eval_congr heqC) hccC
  let σ4 := setR σ3 symA4 vC; have hc4 : Clean σ4 := hc3.setR _ (by decide) _
  have hEmit : Runs w (if sub then .seq (.inc cwQ1) (.seq (cwEmitAddSub cwQ1 symA1 symA2 symA3 symA4) (.dec cwQ1))
                        else cwEmitAddSub cwQ1 symA1 symA2 symA3 symA4)
      σ4 p σ4 p (cb B 65005 3) (E (σ rW) (addSubG (σ cwB) sub vX vY vO vC)) := by
    cases sub with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ha := cwEmitAddSub_spec (w := w) B cwQ1 symA1 symA2 symA3 symA4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) σ4 p hc4
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ2])
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ3])
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ4])
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ1]; omega)
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hBB])
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same]; exact hbd)
      refine (ha.mono (cb_c (by decide))).out ?_
      simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same, hQ1, ne_eq, not_true_eq_false, decide_false]
    | true =>
      simp only [↓reduceIte]
      have hinc : Runs w (.inc cwQ1) σ4 p (setR σ4 cwQ1 1) p 1 [] := by
        have h : Runs w (.inc cwQ1) σ4 p (setR σ4 cwQ1 (σ4 cwQ1 + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc _ _ _⟩
        have h0 : σ4 cwQ1 = 0 := by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ1]
        rw [h0] at h; exact h
      let σ4' := setR σ4 cwQ1 1
      have hc4' : Clean σ4' := hc4.setR _ (by decide) _
      have ha := cwEmitAddSub_spec (w := w) B cwQ1 symA1 symA2 symA3 symA4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) σ4' p hc4'
        (by simp (disch := decide) only [σ4', σ4, σ3, σ2, σ1, setR_other, hQ2])
        (by simp (disch := decide) only [σ4', σ4, σ3, σ2, σ1, setR_other, hQ3])
        (by simp (disch := decide) only [σ4', σ4, σ3, σ2, σ1, setR_other, hQ4])
        (by simp [σ4', setR_same]; omega)
        (by simp (disch := decide) only [σ4', σ4, σ3, σ2, σ1, setR_other, hBB])
        (by simp (disch := decide) only [σ4', σ4, σ3, σ2, σ1, setR_other, setR_same]; exact hbd)
      have hdec : Runs w (.dec cwQ1) σ4' p σ4 p 2 [] := by
        have h : Runs w (.dec cwQ1) σ4' p (setR σ4' cwQ1 (σ4' cwQ1 - 1)) p 2 [] := ⟨2, Nat.le_refl _, Exec.dec _ _ _⟩
        have hEq : setR σ4' cwQ1 (σ4' cwQ1 - 1) = σ4 := by
          funext r
          by_cases hr : r = cwQ1
          · subst hr; simp (disch := decide) only [σ4', σ4, σ3, σ2, σ1, setR_other, setR_same, hQ1]
          · simp [σ4', setR_other _ _ hr]
        rw [hEq] at h; exact h
      refine ((hinc.seq (ha.seq hdec)).mono ?_).out ?_
      · have h1 := Nat.one_le_pow 3 (B + 1) (by omega)
        unfold cb at *; omega
      · simp (disch := decide) only [List.nil_append, List.append_nil, σ4', σ4, σ3, σ2, σ1, setR_other, setR_same, ne_eq, Nat.one_ne_zero, not_false_eq_true, decide_true]
  have hcl4 := clear_spec (w := w) symA4 σ4 p
  have hcl3 := clear_spec (w := w) symA3 (setR σ4 symA4 0) p
  have hcl2 := clear_spec (w := w) symA2 (setR (setR σ4 symA4 0) symA3 0) p
  have hcl1 := clear_spec (w := w) symA1 (setR (setR (setR σ4 symA4 0) symA3 0) symA2 0) p
  have hfin : setR (setR (setR (setR σ4 symA4 0) symA3 0) symA2 0) symA1 0 = σ := by
    funext r
    by_cases h1 : r = symA1; · subst h1; simp [setR_same, hz1]
    by_cases h2 : r = symA2; · subst h2; simp [setR_other _ _ h1, setR_same, hz2]
    by_cases h3 : r = symA3; · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same, hz3]
    by_cases h4 : r = symA4; · subst h4; simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_same, hz4]
    simp [σ4, σ3, σ2, σ1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
  rw [hfin] at hcl1
  have hv4 : σ4 symA4 = vC := by simp [σ4, setR_same]
  have hv3 : (setR σ4 symA4 0) symA3 = vO := by simp (disch := decide) only [σ4, σ3, setR_other, setR_same]
  have hv2 : (setR (setR σ4 symA4 0) symA3 0) symA2 = vY := by simp (disch := decide) only [σ4, σ3, σ2, setR_other, setR_same]
  have hv1 : (setR (setR (setR σ4 symA4 0) symA3 0) symA2 0) symA1 = vX := by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same]
  refine ((hs1.seq (hs2.seq (hs3.seq (hs4.seq (hEmit.seq (hcl4.seq (hcl3.seq (hcl2.seq hcl1)))))))).mono ?_).out (by simp [vX, vY, vO, vC])
  rw [hv4, hv3, hv2, hv1]
  have h1d := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
  have hpow : B + 1 ≤ (B + 1) ^ 3 := by
    calc B + 1 = (B + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (B + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold cb at *; omega


private theorem sym_E_flatMap {α : Type} (W : Nat) (l : List α) (f : α → List NG) :
    E W (l.flatMap f) = l.flatMap (fun x => E W (f x)) := by
  induction l with
  | nil => rfl
  | cons a r ih => simp [List.flatMap_cons, E_append, ih]

private theorem sym_tmps_sub_scratch : ∀ t ∈ tmps, t ∈ scratch := by decide

/-- Phase 3A: emit `hwStageNG c` (Hamming-weight one-hot DP and `¬bOut`). -/
def symEmitHW : Stmt NR :=
  let eN1 : Ex NR := .add (.reg rN) (.const 1)
  let eNotXBase : Ex NR := .add (.reg cwB) (.mul eN1 eN1)
  let eNotX : Ex NR := .add eNotXBase (.reg symL1)
  let eNotOut : Ex NR := .add eNotXBase (.reg rN)
  let eHwCur : Ex NR := .add (.add (.reg cwB) (.mul (.reg symL1) eN1)) (.reg symL2)
  let eHwNext : Ex NR := .add (.add (.reg cwB) (.mul (.add (.reg symL1) (.const 1)) eN1)) (.reg symL2)
  let eHwPrev : Ex NR := .add (.add (.reg cwB) (.mul (.reg symL1) eN1)) (.sub (.reg symL2) (.const 1))
  let eInI : Ex NR := .add (.reg cwA) (.reg symL1)
  .seq (notM (.reg cwB))
    (.seq (loopE symL1 symL1C (.reg rN)
      (.seq (notM eNotX)
        (.seq (copyM eInI eNotX)
          (loopE symL2 symL2C eN1
            (.seq (andM eNotX eHwCur eHwNext)
              (ifE (.reg symL2) .skip (andM eInI eHwPrev eHwNext)))))))
      (.seq (notM eNotOut)
        (ifE (.sub (.reg rANC) (.reg rOQ))
          (copyM (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC))) eNotOut)
          (copyM (.const 0) eNotOut))))

theorem symEmitHW_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) symEmitHW (SYMG c) p (SYMG c) p (cb B 60000 4)
      (E (Wsym c) (hwStageNG c)) := by
  let w := encodeQuantumCircuit c
  have hz := SYMG_clean c
  have hord := symLayout_order c
  have hb := sym_layout_bounds c
  have hN1_le : n + 1 ≤ B := by omega
  have hW_le : Wsym c ≤ B := by unfold Wsym; omega
  have hM_le : Msym c ≤ B := by unfold Msym; omega
  have hNotXBase_le : Bsym c + (n + 1) * (n + 1) ≤ Asym c := by
    unfold HWBASEsym at hord; omega
  have hNotOut_le : notOutWire c ≤ Asym c := by
    unfold notOutWire HWBASEsym; omega
  have h1 := notM_spec (w := w) B (.reg cwB) (by decide) (SYMG c) p hz
    (by simp [Ex.AllLe]; omega)
    (by simp [Ex.eval]; omega)
  have hLoop := loopE_spec (w := w) B symL1 symL1C (by decide) (by decide) (by decide)
    (.reg rN) (by decide) _ (SYMG c) p hz
    (SYMG_hi c symL1 (by decide)) (SYMG_hi c symL1C (by decide))
    (by simp [Ex.AllLe]; omega) 25000 3 (by decide)
    (fun i => E (Wsym c) (notG (notXWire c i) ++ copyG (Asym c + i) (notXWire c i) ++
      ((List.range (n + 1)).flatMap fun ww =>
        andG (notXWire c i) (hwWire c i ww) (hwWire c (i + 1) ww) ++
        if 0 < ww then andG (Asym c + i) (hwWire c i (ww - 1)) (hwWire c (i + 1) ww) else [])))
    (by
      intro i hi
      simp only [Ex.eval, SYMG_N] at hi
      let σi := setR (setR (SYMG c) symL1 i) symL1C (n - i)
      have hci : Clean σi := (hz.setR _ (by decide) _).setR _ (by decide) _
      have hNotXi_le : notXWire c i ≤ Asym c := by unfold notXWire HWBASEsym; omega
      have hInI_le : Asym c + i ≤ Wsym c := by unfold Wsym; omega
      have hn1 := notM_spec (w := w) B
        (.add (.add (.reg cwB) (.mul (.add (.reg rN) (.const 1)) (.add (.reg rN) (.const 1)))) (.reg symL1))
        (by decide) σi p hci
        (by simp (disch := decide) [Ex.AllLe, Ex.eval, σi, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
        (by simp (disch := decide) [Ex.eval, σi, setR_other, setR_same]; omega)
      have hc1 := copyM_spec (w := w) B (.add (.reg cwA) (.reg symL1))
        (.add (.add (.reg cwB) (.mul (.add (.reg rN) (.const 1)) (.add (.reg rN) (.const 1)))) (.reg symL1))
        (by decide) (by decide) σi p hci
        (by simp (disch := decide) [Ex.AllLe, Ex.eval, σi, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
        (by simp (disch := decide) [Ex.AllLe, Ex.eval, σi, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
        (by simp (disch := decide) [Ex.eval, σi, setR_other, setR_same]; omega)
      have hIn := loopE_spec (w := w) B symL2 symL2C (by decide) (by decide) (by decide)
        (.add (.reg rN) (.const 1)) (by decide) _ σi p hci
        (by simp (disch := decide) only [σi, setR_other]; exact SYMG_hi c symL2 (by decide))
        (by simp (disch := decide) only [σi, setR_other]; exact SYMG_hi c symL2C (by decide))
        (by simp (disch := decide) [Ex.AllLe, Ex.eval, σi, setR_other]; (repeat (any_goals apply And.intro)); all_goals omega)
        15000 2 (by decide)
        (fun ww => E (Wsym c) (andG (notXWire c i) (hwWire c i ww) (hwWire c (i + 1) ww) ++
          if 0 < ww then andG (Asym c + i) (hwWire c i (ww - 1)) (hwWire c (i + 1) ww) else []))
        (by
          intro ww hww
          simp (disch := decide) [Ex.eval, σi, setR_other] at hww
          let σw := setR (setR σi symL2 ww) symL2C (n + 1 - ww)
          have hcw : Clean σw := (hci.setR _ (by decide) _).setR _ (by decide) _
          have hHw_le : ∀ j ≤ n, ∀ u ≤ n, hwWire c j u ≤ Asym c := fun j hj u hu => by
            unfold hwWire HWBASEsym
            have : j * (n + 1) + u ≤ n * (n + 1) + n := by
              have := Nat.mul_le_mul_right (n + 1) hj; omega
            have : n * (n + 1) + n < (n + 1) * (n + 1) := by
              rw [Nat.succ_mul, Nat.mul_succ]; omega
            omega
          have hHwC := hHw_le i (by omega) ww (by omega)
          have hHwN := hHw_le (i + 1) (by omega) ww (by omega)
          have hHwP := hHw_le i (by omega) (ww - 1) (by omega)
          have hMulI : i * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
          have hMulI1 : (i + 1) * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
          have ha1 := andM_spec (w := w) B
            (.add (.add (.reg cwB) (.mul (.add (.reg rN) (.const 1)) (.add (.reg rN) (.const 1)))) (.reg symL1))
            (.add (.add (.reg cwB) (.mul (.reg symL1) (.add (.reg rN) (.const 1)))) (.reg symL2))
            (.add (.add (.reg cwB) (.mul (.add (.reg symL1) (.const 1)) (.add (.reg rN) (.const 1)))) (.reg symL2))
            (by decide) (by decide) (by decide) σw p hcw
            (by simp (disch := decide) [Ex.AllLe, Ex.eval, σw, σi, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) [Ex.AllLe, Ex.eval, σw, σi, setR_other, setR_same]
                unfold hwWire HWBASEsym at hHwC; (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) [Ex.AllLe, Ex.eval, σw, σi, setR_other, setR_same]
                unfold hwWire HWBASEsym at hHwN; (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) [Ex.eval, σw, σi, setR_other, setR_same]
                unfold hwWire HWBASEsym at hHwC hHwN; omega)
          have hIf := ifE_spec (w := w) B (.reg symL2) .skip
            (andM (.add (.reg cwA) (.reg symL1))
              (.add (.add (.reg cwB) (.mul (.reg symL1) (.add (.reg rN) (.const 1)))) (.sub (.reg symL2) (.const 1)))
              (.add (.add (.reg cwB) (.mul (.add (.reg symL1) (.const 1)) (.add (.reg rN) (.const 1)))) (.reg symL2)))
            σw σw p p (cb B 6000 2)
            (if 0 < ww then E (Wsym c) (andG (Asym c + i) (hwWire c i (ww - 1)) (hwWire c (i + 1) ww)) else [])
            (hcw rCF (by decide)) (fun t ht => hcw t (sym_tmps_sub_scratch t ht))
            (by decide) (by decide)
            (by simp (disch := decide) only [Ex.AllLe, σw, setR_other, setR_same]; omega)
            (fun h0 => by
              simp (disch := decide) only [Ex.eval, σw, setR_other, setR_same] at h0
              subst h0; simp only [Nat.lt_irrefl, ↓reduceIte]
              exact (Runs.skip σw p).mono (Nat.le_trans (by omega) (le_cb B 6000 2)))
            (fun hnz => by
              simp (disch := decide) only [Ex.eval, σw, setR_other, setR_same] at hnz
              have hpos : 0 < ww := by omega
              simp only [hpos, ↓reduceIte]
              have ha2 := andM_spec (w := w) B (.add (.reg cwA) (.reg symL1))
                (.add (.add (.reg cwB) (.mul (.reg symL1) (.add (.reg rN) (.const 1)))) (.sub (.reg symL2) (.const 1)))
                (.add (.add (.reg cwB) (.mul (.add (.reg symL1) (.const 1)) (.add (.reg rN) (.const 1)))) (.reg symL2))
                (by decide) (by decide) (by decide) σw p hcw
                (by simp (disch := decide) [Ex.AllLe, Ex.eval, σw, σi, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
                (by simp (disch := decide) [Ex.AllLe, Ex.eval, σw, σi, setR_other, setR_same]
                    unfold hwWire HWBASEsym at hHwP; (repeat (any_goals apply And.intro)); all_goals omega)
                (by simp (disch := decide) [Ex.AllLe, Ex.eval, σw, σi, setR_other, setR_same]
                    unfold hwWire HWBASEsym at hHwN; (repeat (any_goals apply And.intro)); all_goals omega)
                (by simp (disch := decide) [Ex.eval, σw, σi, setR_other, setR_same]
                    unfold hwWire HWBASEsym at hHwP hHwN; omega)
              refine (ha2.mono (by unfold cb; omega)).out ?_
              simp (disch := decide) [Ex.eval, σw, σi, setR_other, setR_same]; rfl)
          refine ((ha1.seq hIf).mono ?_).out ?_
          · have h1 : cb B (Ex.reg symL2).cc (Ex.reg symL2).dd ≤ cb B 100 2 :=
              Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have h2 := cb_lin (B := B) 6 6 (Nat.le_refl B)
            have h3 := cb_d (B := B) (c := 12) (d := 1) (d' := 2) (by decide)
            unfold cb at *; omega
          · have hW_eq : σw rW = Wsym c := by simp (disch := decide) [σw, σi, setR_other]
            rw [hW_eq, E_append]
            have hEnil : E (Wsym c) [] = [] := rfl
            by_cases h0 : 0 < ww <;>
              simp (disch := decide) [h0, hEnil, Ex.eval, σw, σi, setR_other, setR_same, notXWire, hwWire, HWBASEsym])
      refine ((hn1.seq (hc1.seq hIn)).mono ?_).out ?_
      · have h1 := cb_d (B := B) (c := 3000) (d := 2) (d' := 3) (by decide)
        have h2 := cb_d (B := B) (c := 6000) (d := 2) (d' := 3) (by decide)
        have h3 : cb B (15000 + (Ex.add (.reg rN) (.const 1)).cc + 40) (2 + 1) ≤ cb B 15200 3 :=
          cb_c (by decide)
        unfold cb at *; omega
      · simp (disch := decide) [Ex.eval, σi, setR_other, setR_same]
        simp only [E_append, sym_E_flatMap]; rfl)
  have hNO := notM_spec (w := w) B
    (.add (.add (.reg cwB) (.mul (.add (.reg rN) (.const 1)) (.add (.reg rN) (.const 1)))) (.reg rN))
    (by decide) (SYMG c) p hz
    (by simp [Ex.AllLe, Ex.eval]; (repeat (any_goals apply And.intro)); all_goals omega)
    (by simp [Ex.eval]; unfold notOutWire HWBASEsym at hNotOut_le; omega)
  have hOutIf := ifE_spec (w := w) B (.sub (.reg rANC) (.reg rOQ))
    (copyM (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC)))
      (.add (.add (.reg cwB) (.mul (.add (.reg rN) (.const 1)) (.add (.reg rN) (.const 1)))) (.reg rN)))
    (copyM (.const 0)
      (.add (.add (.reg cwB) (.mul (.add (.reg rN) (.const 1)) (.add (.reg rN) (.const 1)))) (.reg rN)))
    (SYMG c) (SYMG c) p p (cb B 6000 2) (E (Wsym c) (copyG (outBitWire c) (notOutWire c)))
    (hz rCF (by decide)) (fun t ht => hz t (sym_tmps_sub_scratch t ht))
    (by decide) (by decide)
    (by simp [Ex.AllLe]; have := c.output.isLt; unfold Msym at this; omega)
    (fun h0 => by
      simp only [Ex.eval, SYMG_ANC, SYMG_OQ] at h0
      have hge : ¬(c.output.val < c.ancillas) := by omega
      have hob : outBitWire c = Asym c + (c.output.val - c.ancillas) := by unfold outBitWire; simp [hge]
      have hcc := copyM_spec (w := w) B (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC)))
        (.add (.add (.reg cwB) (.mul (.add (.reg rN) (.const 1)) (.add (.reg rN) (.const 1)))) (.reg rN))
        (by decide) (by decide) (SYMG c) p hz
        (by simp [Ex.AllLe, Ex.eval]; have := c.output.isLt; unfold Msym at this; (repeat (any_goals apply And.intro)); all_goals omega)
        (by simp [Ex.AllLe, Ex.eval]; (repeat (any_goals apply And.intro)); all_goals omega)
        (by simp [Ex.eval]; have := c.output.isLt; unfold Msym at this; unfold notOutWire HWBASEsym at hNotOut_le; omega)
      refine (hcc.mono (by unfold cb; omega)).out ?_
      simp [Ex.eval, hob]; rfl)
    (fun hnz => by
      simp only [Ex.eval, SYMG_ANC, SYMG_OQ] at hnz
      have hlt : c.output.val < c.ancillas := by omega
      have hob : outBitWire c = 0 := by unfold outBitWire; simp [hlt]
      have hcc := copyM_spec (w := w) B (.const 0)
        (.add (.add (.reg cwB) (.mul (.add (.reg rN) (.const 1)) (.add (.reg rN) (.const 1)))) (.reg rN))
        (by decide) (by decide) (SYMG c) p hz
        (by simp [Ex.AllLe])
        (by simp [Ex.AllLe, Ex.eval]; (repeat (any_goals apply And.intro)); all_goals omega)
        (by simp [Ex.eval]; unfold notOutWire HWBASEsym at hNotOut_le; omega)
      refine (hcc.mono (by unfold cb; omega)).out ?_
      simp [Ex.eval, hob]; rfl)
  refine ((h1.seq (hLoop.seq (hNO.seq hOutIf))).mono ?_).out ?_
  · have d1 := cb_d (B := B) (c := 3000) (d := 2) (d' := 4) (by decide)
    have d2 := cb_d (B := B) (c := 6000) (d := 2) (d' := 4) (by decide)
    have d3 : cb B (Ex.sub (.reg rANC) (.reg rOQ)).cc (Ex.sub (.reg rANC) (.reg rOQ)).dd ≤ cb B 100 4 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have d3b : cb B (25000 + (Ex.reg rN).cc + 40) (3 + 1) ≤ cb B 25200 4 := cb_c (by decide)
    have d4 := cb_lin (B := B) 6 6 (Nat.le_refl B)
    have d5 := cb_d (B := B) (c := 12) (d := 1) (d' := 4) (by decide)
    unfold cb at *; omega
  · simp [Ex.eval]
    unfold hwStageNG
    simp only [E_append, sym_E_flatMap, List.append_assoc, hwWire, notOutWire, HWBASEsym, Nat.zero_mul, Nat.add_zero]

/-- Phase 3B: emit `pascalStageNG c` (Pascal's triangle `binom[r, k]`). -/
def symEmitPascal : Stmt NR :=
  let eN1 : Ex NR := .add (.reg rN) (.const 1)
  let eBinBase : Ex NR := .add (.add (.add (.reg cwB) (.mul eN1 eN1)) (.reg rN)) (.const 1)
  .seq (setE symT eBinBase)
    (.seq (loopE symL1 symL1C (.reg symS)
        (notM (.add (.reg symT) (.mul (.mul (.reg symL1) (.reg symS)) (.reg cwB)))))
      (.seq (loopE symL1 symL1C (.reg rM)
          (loopE symL2 symL2C (.reg rM)
            (symEmitAddSubEx false
              (.add (.reg symT) (.mul (.add (.mul (.reg symL1) (.reg symS)) (.reg symL2)) (.reg cwB)))
              (.add (.reg symT) (.mul (.add (.mul (.reg symL1) (.reg symS)) (.add (.reg symL2) (.const 1))) (.reg cwB)))
              (.add (.reg symT) (.mul (.add (.mul (.add (.reg symL1) (.const 1)) (.reg symS)) (.add (.reg symL2) (.const 1))) (.reg cwB)))
              (.add (.add (.reg symT) (.reg cwTBYTES)) (.mul (.add (.mul (.reg symL1) (.reg symS)) (.reg symL2)) (.reg cwC))))))
        (clear symT)))

theorem symEmitPascal_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) symEmitPascal (SYMG c) p (SYMG c) p (cb B 100000 5)
      (E (Wsym c) (pascalStageNG c)) := by
  let w := encodeQuantumCircuit c
  have hz := SYMG_clean c
  have hord := symLayout_order c
  have hb := sym_layout_bounds c
  have hBin_le : BINBASEsym c ≤ Asym c := hb.2.2.2.2.2.2.2.2.2.2.2.1
  have hS_le : Ssym c ≤ Asym c := hb.2.2.1
  have hTB_le : TBYTESsym c ≤ Asym c := hb.2.2.2.2.1
  have hC_le : Csym c ≤ 5 * Asym c := hb.2.1
  have hW_le : Wsym c ≤ B := by unfold Wsym; omega
  have hM_le : Msym c ≤ B := by unfold Msym; omega
  have hSet := setE_to (w := w) B symT (by decide)
    (.add (.add (.add (.reg cwB) (.mul (.add (.reg rN) (.const 1)) (.add (.reg rN) (.const 1)))) (.reg rN)) (.const 1))
    (by decide) (SYMG c) p hz
    (by simp [Ex.AllLe, Ex.eval]; unfold BINBASEsym notOutWire HWBASEsym at hBin_le; (repeat (any_goals apply And.intro)); all_goals omega)
    (SYMG_hi c symT (by decide)) (BINBASEsym c) (by simp [Ex.eval]; rfl) (by decide)
  let σ0 := setR (SYMG c) symT (BINBASEsym c)
  have hc0 : Clean σ0 := hz.setR _ (by decide) _
  have hL1 := loopE_spec (w := w) B symL1 symL1C (by decide) (by decide) (by decide)
    (.reg symS) (by decide) _ σ0 p hc0
    (by simp (disch := decide) only [σ0, setR_other]; exact SYMG_hi c symL1 (by decide))
    (by simp (disch := decide) only [σ0, setR_other]; exact SYMG_hi c symL1C (by decide))
    (by simp (disch := decide) [Ex.AllLe, σ0, setR_other]; omega) 3000 2 (by decide)
    (fun r => E (Wsym c) (notG (binReg c r 0)))
    (by
      intro r hr
      simp (disch := decide) [Ex.eval, σ0, setR_other] at hr
      let σr := setR (setR σ0 symL1 r) symL1C (Ssym c - r)
      have hcr : Clean σr := (hc0.setR _ (by decide) _).setR _ (by decide) _
      have hrS : r * Ssym c ≤ CELLSsym c := by
        unfold CELLSsym; exact Nat.mul_le_mul_right _ (by omega)
      have hrSB : r * Ssym c * Bsym c ≤ TBYTESsym c := by
        unfold TBYTESsym; exact Nat.mul_le_mul_right _ hrS
      have hnm := notM_spec (w := w) B
        (.add (.reg symT) (.mul (.mul (.reg symL1) (.reg symS)) (.reg cwB)))
        (by decide) σr p hcr
        (by simp (disch := decide) [Ex.AllLe, Ex.eval, σr, σ0, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
        (by simp (disch := decide) [Ex.eval, σr, σ0, setR_other, setR_same]; omega)
      refine hnm.out ?_
      simp (disch := decide) [Ex.eval, σr, σ0, setR_other, setR_same]
      unfold binReg; simp)
  have hL2 := loopE_spec (w := w) B symL1 symL1C (by decide) (by decide) (by decide)
    (.reg rM) (by decide) _ σ0 p hc0
    (by simp (disch := decide) only [σ0, setR_other]; exact SYMG_hi c symL1 (by decide))
    (by simp (disch := decide) only [σ0, setR_other]; exact SYMG_hi c symL1C (by decide))
    (by simp (disch := decide) [Ex.AllLe, σ0, setR_other]; unfold Msym; omega) 75000 4 (by decide)
    (fun r => E (Wsym c) ((List.range (Msym c)).flatMap fun k =>
      addSubG (Bsym c) false (binReg c r k) (binReg c r (k + 1)) (binReg c (r + 1) (k + 1)) (binCar c r k)))
    (by
      intro r hr
      simp (disch := decide) [Ex.eval, σ0, setR_other] at hr
      let σr := setR (setR σ0 symL1 r) symL1C (Msym c - r)
      have hcr : Clean σr := (hc0.setR _ (by decide) _).setR _ (by decide) _
      have hIn := loopE_spec (w := w) B symL2 symL2C (by decide) (by decide) (by decide)
        (.reg rM) (by decide) _ σr p hcr
        (by simp (disch := decide) only [σr, σ0, setR_other]; exact SYMG_hi c symL2 (by decide))
        (by simp (disch := decide) only [σr, σ0, setR_other]; exact SYMG_hi c symL2C (by decide))
        (by simp (disch := decide) [Ex.AllLe, σr, σ0, setR_other]; unfold Msym; omega) 70000 3 (by decide)
        (fun k => E (Wsym c) (addSubG (Bsym c) false (binReg c r k) (binReg c r (k + 1)) (binReg c (r + 1) (k + 1)) (binCar c r k)))
        (by
          intro k hk
          simp (disch := decide) [Ex.eval, σr, σ0, setR_other] at hk
          let σk := setR (setR σr symL2 k) symL2C (Msym c - k)
          have hck : Clean σk := (hcr.setR _ (by decide) _).setR _ (by decide) _
          have hCell_le : ∀ a b, a < Ssym c → b < Ssym c → a * Ssym c + b < CELLSsym c := fun a b ha hb => by
            unfold CELLSsym
            have h1 : (a + 1) * Ssym c ≤ Ssym c * Ssym c := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at h1; omega
          have hIdx1 := hCell_le r k (by unfold Ssym; omega) (by unfold Ssym; omega)
          have hIdx2 := hCell_le r (k + 1) (by unfold Ssym; omega) (by unfold Ssym; omega)
          have hIdx3 := hCell_le (r + 1) (k + 1) (by unfold Ssym; omega) (by unfold Ssym; omega)
          have hMulB : ∀ idx < CELLSsym c, idx * Bsym c ≤ TBYTESsym c := fun idx hidx => by
            unfold TBYTESsym; exact Nat.mul_le_mul_right _ (by omega)
          have hMulC : (r * Ssym c + k) * Csym c ≤ CELLSsym c * Csym c :=
            Nat.mul_le_mul_right _ (by omega)
          have hCC_le : CELLSsym c * Csym c ≤ Asym c := by omega
          have hAdd := symEmitAddSubEx_spec (w := w) B false
            (.add (.reg symT) (.mul (.add (.mul (.reg symL1) (.reg symS)) (.reg symL2)) (.reg cwB)))
            (.add (.reg symT) (.mul (.add (.mul (.reg symL1) (.reg symS)) (.add (.reg symL2) (.const 1))) (.reg cwB)))
            (.add (.reg symT) (.mul (.add (.mul (.add (.reg symL1) (.const 1)) (.reg symS)) (.add (.reg symL2) (.const 1))) (.reg cwB)))
            (.add (.add (.reg symT) (.reg cwTBYTES)) (.mul (.add (.mul (.reg symL1) (.reg symS)) (.reg symL2)) (.reg cwC)))
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
            σk p hck
            (by simp (disch := decide) only [σk, σr, σ0, setR_other]; exact SYMG_hi c symA1 (by decide))
            (by simp (disch := decide) only [σk, σr, σ0, setR_other]; exact SYMG_hi c symA2 (by decide))
            (by simp (disch := decide) only [σk, σr, σ0, setR_other]; exact SYMG_hi c symA3 (by decide))
            (by simp (disch := decide) only [σk, σr, σ0, setR_other]; exact SYMG_hi c symA4 (by decide))
            (by simp (disch := decide) only [σk, σr, σ0, setR_other]; exact SYMG_hi c cwQ1 (by decide))
            (by simp (disch := decide) only [σk, σr, σ0, setR_other]; exact SYMG_hi c cwQ2 (by decide))
            (by simp (disch := decide) only [σk, σr, σ0, setR_other]; exact SYMG_hi c cwQ3 (by decide))
            (by simp (disch := decide) only [σk, σr, σ0, setR_other]; exact SYMG_hi c cwQ4 (by decide))
            (by omega)
            (by simp (disch := decide) [σk, σr, σ0, setR_other]; omega)
            (by simp (disch := decide) [Ex.AllLe, Ex.eval, σk, σr, σ0, setR_other, setR_same]
                have := hMulB _ hIdx1; (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) [Ex.AllLe, Ex.eval, σk, σr, σ0, setR_other, setR_same]
                have := hMulB _ hIdx2; (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) [Ex.AllLe, Ex.eval, σk, σr, σ0, setR_other, setR_same]
                have := hMulB _ hIdx3; (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) [Ex.AllLe, Ex.eval, σk, σr, σ0, setR_other, setR_same]
                (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) [Ex.eval, σk, σr, σ0, setR_other, setR_same]
                have := hMulB _ hIdx1; have := hMulB _ hIdx2; have := hMulB _ hIdx3; omega)
          refine hAdd.out ?_
          simp (disch := decide) [Ex.eval, σk, σr, σ0, setR_other, setR_same]; rfl)
      have hcc : cb B (70000 + (Ex.reg rM).cc + 40) (3 + 1) ≤ cb B 75000 4 := cb_c (by decide)
      refine (hIn.mono hcc).out ?_
      simp (disch := decide) [Ex.eval, σr, σ0, setR_other]
      rw [sym_E_flatMap])
  have hClr := clear_spec (w := w) symT σ0 p
  have hFin : setR σ0 symT 0 = SYMG c := by
    funext u
    by_cases h : u = symT
    · subst h; simp [setR_same, SYMG_hi c symT (by decide)]
    · simp [σ0, setR_other _ _ h]
  rw [hFin] at hClr
  have hσ0T : σ0 symT = BINBASEsym c := by simp [σ0, setR_same]
  refine ((hSet.seq (hL1.seq (hL2.seq hClr))).mono ?_).out ?_
  · rw [hσ0T]
    have d1 := cb_d (B := B) (c := 620) (d := 2) (d' := 5) (by decide)
    have d2 : cb B (3000 + (Ex.reg symS).cc + 40) (2 + 1) ≤ cb B 3200 5 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have d2b : cb B (75000 + (Ex.reg rM).cc + 40) (4 + 1) ≤ cb B 75200 5 := cb_c (by decide)
    have d3 := cb_lin (B := B) 6 2 (show BINBASEsym c ≤ B by omega)
    have d4 := cb_d (B := B) (c := 8) (d := 1) (d' := 5) (by decide)
    unfold cb at *; omega
  · simp (disch := decide) [Ex.eval, σ0, setR_other]
    unfold pascalStageNG
    rw [E_append, sym_E_flatMap, sym_E_flatMap]

/-- Reusable helper: emit `mulRegG (σ cwB) (σ rG1) (σ rG2) (σ rG3)`
    using `symL3, symL3C, symL4, symL4C, symA1..symA4, cwQ1..cwQ4`. -/
def symEmitMulReg : Stmt NR :=
  loopE symL3 symL3C (.reg cwB)
    (.seq
      (loopE symL4 symL4C (.sub (.reg cwB) (.reg symL3))
        (andM (.add (.reg rG2) (.reg symL3))
              (.add (.reg rG1) (.reg symL4))
              (.add (.add (.add (.reg rG3) (.mul (.reg symL3) (.reg cwB))) (.reg symL3)) (.reg symL4))))
      (symEmitAddSubEx false
        (.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.reg symL3) (.reg cwB)))
        (.add (.reg rG3) (.mul (.reg symL3) (.reg cwB)))
        (.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.add (.reg symL3) (.const 1)) (.reg cwB)))
        (.add (.add (.reg rG3) (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB)))
              (.mul (.reg symL3) (.reg cwC)))))

private theorem symEmitMulReg_spec {w : List OutSym} (B : Nat)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hL3 : σ symL3 = 0) (hL3C : σ symL3C = 0) (hL4 : σ symL4 = 0) (hL4C : σ symL4C = 0)
    (hz1 : σ symA1 = 0) (hz2 : σ symA2 = 0) (hz3 : σ symA3 = 0) (hz4 : σ symA4 = 0)
    (hQ1 : σ cwQ1 = 0) (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0) (hQ4 : σ cwQ4 = 0)
    (hB1 : 1 ≤ B) (hCeq : σ cwC = 4 * σ cwB + 1)
    (hbd : 20 * (σ rG1 + σ rG2 + σ rG3 + MULSTRIDE (σ cwB) + σ cwB + σ cwC + σ rW + 20) ≤ B) :
    Runs w symEmitMulReg σ p σ p (cb B 100000 4)
      (E (σ rW) (mulRegG (σ cwB) (σ rG1) (σ rG2) (σ rG3))) := by
  have hBB : σ cwB ≤ B := by omega
  have hMul_def : MULSTRIDE (σ cwB) = (2 * σ cwB + 1) * σ cwB + σ cwB * (4 * σ cwB + 1) := rfl
  have hLoop := loopE_spec (w := w) B symL3 symL3C (by decide) (by decide) (by decide)
    (.reg cwB) (by decide) _ σ p hc hL3 hL3C (by simp [Ex.AllLe]; omega) 90000 3 (by decide)
    (fun j => E (σ rW) (
      ((List.range (σ cwB - j)).flatMap fun i =>
        andG (σ rG2 + j) (σ rG1 + i) (σ rG3 + j * σ cwB + j + i)) ++
      addSubG (σ cwB) false
        (σ rG3 + σ cwB * σ cwB + j * σ cwB) (σ rG3 + j * σ cwB)
        (σ rG3 + σ cwB * σ cwB + (j + 1) * σ cwB)
        (σ rG3 + (2 * σ cwB + 1) * σ cwB + j * (4 * σ cwB + 1))))
    (by
      intro j hj
      simp only [Ex.eval] at hj
      let σj := setR (setR σ symL3 j) symL3C (σ cwB - j)
      have hcj : Clean σj := (hc.setR _ (by decide) _).setR _ (by decide) _
      have hBB_le : σ cwB * σ cwB ≤ MULSTRIDE (σ cwB) := by
        rw [hMul_def]
        have : σ cwB * σ cwB ≤ (2 * σ cwB + 1) * σ cwB := Nat.mul_le_mul_right _ (by omega)
        omega
      have hjB_le : j * σ cwB ≤ σ cwB * σ cwB := Nat.mul_le_mul_right _ (by omega)
      have hj1B_le : (j + 1) * σ cwB ≤ σ cwB * σ cwB := Nat.mul_le_mul_right _ (by omega)
      have hjC_le : j * σ cwC ≤ σ cwB * (4 * σ cwB + 1) := by rw [hCeq]; exact Nat.mul_le_mul_right _ (by omega)
      have h2B1B : (2 * σ cwB + 1) * σ cwB ≤ MULSTRIDE (σ cwB) := by rw [hMul_def]; omega
      have hIn := loopE_spec (w := w) B symL4 symL4C (by decide) (by decide) (by decide)
        (.sub (.reg cwB) (.reg symL3)) (by decide) _ σj p hcj
        (by simp (disch := decide) only [σj, setR_other, hL4])
        (by simp (disch := decide) only [σj, setR_other, hL4C])
        (by simp (disch := decide) only [Ex.AllLe, σj, setR_other, setR_same]; omega)
        6000 2 (by decide)
        (fun i => E (σ rW) (andG (σ rG2 + j) (σ rG1 + i) (σ rG3 + j * σ cwB + j + i)))
        (by
          intro i hi
          simp (disch := decide) only [Ex.eval, σj, setR_other, setR_same] at hi
          let σi := setR (setR σj symL4 i) symL4C (σ cwB - j - i)
          have hci : Clean σi := (hcj.setR _ (by decide) _).setR _ (by decide) _
          have ha := andM_spec (w := w) B
            (.add (.reg rG2) (.reg symL3)) (.add (.reg rG1) (.reg symL4))
            (.add (.add (.add (.reg rG3) (.mul (.reg symL3) (.reg cwB))) (.reg symL3)) (.reg symL4))
            (by decide) (by decide) (by decide) σi p hci
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σi, σj, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σi, σj, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σi, σj, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) only [Ex.eval, σi, σj, setR_other, setR_same]; omega)
          refine ha.out ?_
          simp (disch := decide) only [Ex.eval, σi, σj, setR_other, setR_same])
      have hAdd := symEmitAddSubEx_spec (w := w) B false
        (.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.reg symL3) (.reg cwB)))
        (.add (.reg rG3) (.mul (.reg symL3) (.reg cwB)))
        (.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.add (.reg symL3) (.const 1)) (.reg cwB)))
        (.add (.add (.reg rG3) (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB)))
              (.mul (.reg symL3) (.reg cwC)))
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        σj p hcj
        (by simp (disch := decide) only [σj, setR_other, hz1])
        (by simp (disch := decide) only [σj, setR_other, hz2])
        (by simp (disch := decide) only [σj, setR_other, hz3])
        (by simp (disch := decide) only [σj, setR_other, hz4])
        (by simp (disch := decide) only [σj, setR_other, hQ1])
        (by simp (disch := decide) only [σj, setR_other, hQ2])
        (by simp (disch := decide) only [σj, setR_other, hQ3])
        (by simp (disch := decide) only [σj, setR_other, hQ4])
        hB1 (by simp (disch := decide) only [σj, setR_other]; omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σj, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σj, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σj, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σj, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
        (by simp (disch := decide) only [Ex.eval, σj, setR_other, setR_same]; omega)
      refine ((hIn.seq hAdd).mono ?_).out ?_
      · have h1 : cb B (6000 + (Ex.sub (.reg cwB) (.reg symL3)).cc + 40) (2 + 1) ≤ cb B 6200 3 := cb_c (by decide)
        unfold cb at *; omega
      · simp (disch := decide) only [Ex.eval, σj, setR_other, setR_same, hCeq]
        rw [E_append, sym_E_flatMap])
  refine (hLoop.mono ?_).out ?_
  · exact cb_c (by decide)
  · simp only [Ex.eval]; unfold mulRegG; rw [sym_E_flatMap]

/-- Helper: compute `(symL3C) % 4` into `symL3`, clearing `symL3C` to 0. -/
def symMod4Loop : Stmt NR :=
  .whileNZ symL3C
    (.seq (.dec symL3C)
      (.ifZ symL3C (.inc symL3)
        (.seq (.dec symL3C)
          (.ifZ symL3C (.seq (.inc symL3) (.inc symL3))
            (.seq (.dec symL3C)
              (.ifZ symL3C (.seq (.inc symL3) (.seq (.inc symL3) (.inc symL3)))
                (.dec symL3C)))))))

private theorem symMod4Loop_spec {w : List OutSym} (σ : Regs NR) (p : Nat)
    (hz : σ symL3 = 0) :
    Runs w symMod4Loop σ p (setR (setR σ symL3C 0) symL3 (σ symL3C % 4)) p (8 * σ symL3C + 30) [] := by
  suffices ∀ (k : Nat) (τ : Regs NR), τ symL3C = k → τ symL3 = 0 →
      Runs w symMod4Loop τ p (setR (setR τ symL3C 0) symL3 (k % 4)) p (8 * k + 30) [] by
    exact this (σ symL3C) σ rfl hz
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro τ hk h0
    match k with
    | 0 =>
      have hW : Runs w symMod4Loop τ p τ p 2 [] := ⟨2, Nat.le_refl _, Exec.whileZ hk⟩
      have hEq : setR (setR τ symL3C 0) symL3 0 = τ := by
        rw [setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other, h0]), setR_of_eq _ _ _ hk]
      rw [Nat.zero_mod, hEq]; exact hW.mono (by omega)
    | 1 =>
      have hnz : τ symL3C ≠ 0 := by omega
      let τ1 := setR τ symL3C 0
      have hd1 : Exec w (.dec symL3C) τ p τ1 p 2 [] := by
        have h := Exec.dec (w := w) symL3C τ p; rw [hk] at h; exact h
      have h1z : τ1 symL3C = 0 := by simp [τ1, setR_same]
      have hi1 : Exec w (.inc symL3) τ1 p (setR τ1 symL3 1) p 1 [] := by
        have h := Exec.inc (w := w) symL3 τ1 p
        have hz1 : τ1 symL3 = 0 := by simp (disch := decide) only [τ1, setR_other, h0]
        rw [hz1] at h; exact h
      have hdone : Exec w symMod4Loop (setR τ1 symL3 1) p (setR τ1 symL3 1) p 2 [] :=
        Exec.whileZ (by simp (disch := decide) only [τ1, setR_other, setR_same])
      exact ⟨_, by omega, Exec.whileS hnz (Exec.seq hd1 (Exec.ifZT h1z hi1)) hdone⟩
    | 2 =>
      have hnz : τ symL3C ≠ 0 := by omega
      let τ1 := setR τ symL3C 1
      have hd1 : Exec w (.dec symL3C) τ p τ1 p 2 [] := by
        have h := Exec.dec (w := w) symL3C τ p; rw [hk] at h; exact h
      have h1nz : τ1 symL3C ≠ 0 := by simp [τ1, setR_same]
      let τ2 := setR τ symL3C 0
      have hd2 : Exec w (.dec symL3C) τ1 p τ2 p 2 [] := by
        have h := Exec.dec (w := w) symL3C τ1 p
        simp only [τ1, setR_same, setR_setR] at h; exact h
      have h2z : τ2 symL3C = 0 := by simp [τ2, setR_same]
      have hi1 : Exec w (.inc symL3) τ2 p (setR τ2 symL3 1) p 1 [] := by
        have h := Exec.inc (w := w) symL3 τ2 p
        have hz2 : τ2 symL3 = 0 := by simp (disch := decide) only [τ2, setR_other, h0]
        rw [hz2] at h; exact h
      have hi2 : Exec w (.inc symL3) (setR τ2 symL3 1) p (setR τ2 symL3 2) p 1 [] := by
        have h := Exec.inc (w := w) symL3 (setR τ2 symL3 1) p
        simp only [setR_same, setR_setR] at h; exact h
      have hdone : Exec w symMod4Loop (setR τ2 symL3 2) p (setR τ2 symL3 2) p 2 [] :=
        Exec.whileZ (by simp (disch := decide) only [τ2, setR_other, setR_same])
      exact ⟨_, by omega, Exec.whileS hnz (Exec.seq hd1 (Exec.ifZF h1nz (Exec.seq hd2 (Exec.ifZT h2z (Exec.seq hi1 hi2))))) hdone⟩
    | 3 =>
      have hnz : τ symL3C ≠ 0 := by omega
      let τ1 := setR τ symL3C 2
      have hd1 : Exec w (.dec symL3C) τ p τ1 p 2 [] := by
        have h := Exec.dec (w := w) symL3C τ p; rw [hk] at h; exact h
      have h1nz : τ1 symL3C ≠ 0 := by simp [τ1, setR_same]
      let τ2 := setR τ symL3C 1
      have hd2 : Exec w (.dec symL3C) τ1 p τ2 p 2 [] := by
        have h := Exec.dec (w := w) symL3C τ1 p
        simp only [τ1, setR_same, setR_setR] at h; exact h
      have h2nz : τ2 symL3C ≠ 0 := by simp [τ2, setR_same]
      let τ3 := setR τ symL3C 0
      have hd3 : Exec w (.dec symL3C) τ2 p τ3 p 2 [] := by
        have h := Exec.dec (w := w) symL3C τ2 p
        simp only [τ2, setR_same, setR_setR] at h; exact h
      have h3z : τ3 symL3C = 0 := by simp [τ3, setR_same]
      have hi1 : Exec w (.inc symL3) τ3 p (setR τ3 symL3 1) p 1 [] := by
        have h := Exec.inc (w := w) symL3 τ3 p
        have hz3 : τ3 symL3 = 0 := by simp (disch := decide) only [τ3, setR_other, h0]
        rw [hz3] at h; exact h
      have hi2 : Exec w (.inc symL3) (setR τ3 symL3 1) p (setR τ3 symL3 2) p 1 [] := by
        have h := Exec.inc (w := w) symL3 (setR τ3 symL3 1) p
        simp only [setR_same, setR_setR] at h; exact h
      have hi3 : Exec w (.inc symL3) (setR τ3 symL3 2) p (setR τ3 symL3 3) p 1 [] := by
        have h := Exec.inc (w := w) symL3 (setR τ3 symL3 2) p
        simp only [setR_same, setR_setR] at h; exact h
      have hdone : Exec w symMod4Loop (setR τ3 symL3 3) p (setR τ3 symL3 3) p 2 [] :=
        Exec.whileZ (by simp (disch := decide) only [τ3, setR_other, setR_same])
      exact ⟨_, by omega, Exec.whileS hnz (Exec.seq hd1 (Exec.ifZF h1nz (Exec.seq hd2 (Exec.ifZF h2nz (Exec.seq hd3 (Exec.ifZT h3z (Exec.seq hi1 (Exec.seq hi2 hi3)))))))) hdone⟩
    | k' + 4 =>
      have hnz : τ symL3C ≠ 0 := by omega
      let τ1 := setR τ symL3C (k' + 3)
      have hd1 : Exec w (.dec symL3C) τ p τ1 p 2 [] := by
        have h := Exec.dec (w := w) symL3C τ p; rw [hk] at h; exact h
      have h1nz : τ1 symL3C ≠ 0 := by simp [τ1, setR_same]
      let τ2 := setR τ symL3C (k' + 2)
      have hd2 : Exec w (.dec symL3C) τ1 p τ2 p 2 [] := by
        have h := Exec.dec (w := w) symL3C τ1 p
        simp only [τ1, setR_same, setR_setR] at h; exact h
      have h2nz : τ2 symL3C ≠ 0 := by simp [τ2, setR_same]
      let τ3 := setR τ symL3C (k' + 1)
      have hd3 : Exec w (.dec symL3C) τ2 p τ3 p 2 [] := by
        have h := Exec.dec (w := w) symL3C τ2 p
        simp only [τ2, setR_same, setR_setR] at h; exact h
      have h3nz : τ3 symL3C ≠ 0 := by simp [τ3, setR_same]
      let τ4 := setR τ symL3C k'
      have hd4 : Exec w (.dec symL3C) τ3 p τ4 p 2 [] := by
        have h := Exec.dec (w := w) symL3C τ3 p
        simp only [τ3, setR_same, setR_setR] at h; exact h
      obtain ⟨c2, hc2, hex2⟩ := ih k' (by omega) τ4 (by simp [τ4, setR_same])
        (by simp (disch := decide) only [τ4, setR_other, h0])
      have hEq : setR (setR τ4 symL3C 0) symL3 (k' % 4) = setR (setR τ symL3C 0) symL3 ((k' + 4) % 4) := by
        simp [τ4, Nat.add_mod_right]
      rw [hEq] at hex2
      exact ⟨_, by omega, Exec.whileS hnz (Exec.seq hd1 (Exec.ifZF h1nz (Exec.seq hd2 (Exec.ifZF h2nz (Exec.seq hd3 (Exec.ifZF h3nz hd4)))))) hex2⟩

/-- Krawtchouk Part 1 (init frame 0): assumes `rG1 = scrBase`, `rG2 = srcBase`,
    `symL2..symL3C, symA1..symA2, cwQ2..cwQ3 = 0`. -/
def symKrawInit (eLen : Ex NR) (stepIsSB : Bool) : Stmt NR :=
  loopE symL2 symL2C (.add eLen (.const 1))
    (if stepIsSB then
      .seq (setE symL3 (.mul (.reg symL2) (.reg symS)))
        (.seq (symEmitCopyRegEx (.add (.reg rG2) (.mul (.reg symL3) (.reg cwB)))
                                (.add (.reg rG1) (.mul (.reg symL2) (.reg cwB))))
          (clear symL3))
    else
      symEmitCopyRegEx (.add (.reg rG2) (.mul (.reg symL2) (.reg cwB)))
                       (.add (.reg rG1) (.mul (.reg symL2) (.reg cwB))))

/-- Krawtchouk Part 2 (DP steps `r, p, q`): assumes `rG1 = scrBase`, `rG2 = 0`,
    `symL2..symL4C, symA1..symA4, cwQ1..cwQ4 = 0`. -/
def symKrawSteps (eLen : Ex NR) : Stmt NR :=
  let eCellCur : Ex NR := .add (.reg rG1) (.mul (.add (.reg rG2) (.reg symL4)) (.reg cwB))
  let eCellCur1 : Ex NR := .add (.reg rG1) (.mul (.add (.add (.reg rG2) (.reg symL4)) (.const 1)) (.reg cwB))
  let eCellPrev : Ex NR := .add (.reg rG1) (.mul (.add (.sub (.reg rG2) (.reg symS)) (.reg symL4)) (.reg cwB))
  let eCellPrev1 : Ex NR := .add (.reg rG1) (.mul (.add (.add (.sub (.reg rG2) (.reg symS)) (.reg symL4)) (.const 1)) (.reg cwB))
  let eCellNext : Ex NR := .add (.reg rG1) (.mul (.add (.add (.reg rG2) (.reg cwCELLS)) (.reg symL4)) (.reg cwB))
  let eCar : Ex NR := .add (.add (.reg rG1) (.mul (.add (.reg symS) (.const 1)) (.reg cwTBYTES)))
                           (.mul (.add (.reg rG2) (.reg symL4)) (.reg cwC))
  loopE symL2 symL2C eLen
    (loopE symL3 symL3C (.add (.reg symL2) (.const 2))
      (.seq (setE rG2 (.add (.mul (.reg symL2) (.reg cwCELLS)) (.mul (.reg symL3) (.reg symS))))
        (.seq (loopE symL4 symL4C (.sub eLen (.reg symL2))
            (ifE (.sub (.reg symL3) (.reg symL2))
              (symEmitAddSubEx false eCellCur eCellCur1 eCellNext eCar)
              (symEmitAddSubEx true eCellPrev eCellPrev1 eCellNext eCar)))
          (clear rG2))))

/-- Krawtchouk Part 3 (output frame `len`): assumes `rG1 = scrBase`, `rG2 = dstBase`,
    `symL2..symL4, symA1..symA2, cwQ2..cwQ3 = 0`. -/
def symKrawOut (eLen : Ex NR) (stepIsSB : Bool) : Stmt NR :=
  loopE symL2 symL2C (.add eLen (.const 1))
    (.seq (setE symL3 (.add (.mul eLen (.reg cwCELLS)) (.mul (.reg symL2) (.reg symS))))
      (.seq (if stepIsSB then
          .seq (setE symL4 (.mul (.reg symL2) (.reg symS)))
            (.seq (symEmitCopyRegEx (.add (.reg rG1) (.mul (.reg symL3) (.reg cwB)))
                                    (.add (.reg rG2) (.mul (.reg symL4) (.reg cwB))))
              (clear symL4))
        else
          symEmitCopyRegEx (.add (.reg rG1) (.mul (.reg symL3) (.reg cwB)))
                           (.add (.reg rG2) (.mul (.reg symL2) (.reg cwB))))
        (clear symL3)))

private theorem symKrawInit_spec {w : List OutSym} (B : Nat) (eLen : Ex NR) (stepIsSB : Bool)
    (hgL : Good eLen)     (hccL : eLen.cc ≤ 100 ∧ eLen.dd ≤ 2 ∧ eLen.need ≤ 4)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hL2 : σ symL2 = 0) (hL2C : σ symL2C = 0) (hL3 : σ symL3 = 0)
    (hz1 : σ symA1 = 0) (hz2 : σ symA2 = 0) (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0)
    (haL : eLen.AllLe σ B) (hlenS : eLen.eval σ < σ symS)
    (hCL : σ cwCELLS = σ symS * σ symS) (hTB : σ cwTBYTES = σ cwCELLS * σ cwB)
    (hbd : 10 * (σ rG1 + σ rG2 + σ cwTBYTES + σ cwCELLS + σ symS + σ cwB + σ rW + 20) ≤ B) :
    Runs w (symKrawInit eLen stepIsSB) σ p σ p (cb B 15000 4)
      (E (σ rW) ((List.range (eLen.eval σ + 1)).flatMap fun q =>
        copyRegG (σ cwB) (σ rG2 + q * (if stepIsSB then σ symS * σ cwB else σ cwB))
          (krawCell (σ symS) (σ cwB) (σ rG1) 0 0 q))) := by
  let len := eLen.eval σ
  have hS_le : σ symS ≤ B := by omega
  have hB_le : σ cwB ≤ B := by omega
  have hG1_le : σ rG1 ≤ B := by omega
  have hG2_le : σ rG2 ≤ B := by omega
  have hTB_le : σ cwTBYTES ≤ B := by omega
  have hLoop := loopE_spec (w := w) B symL2 symL2C (by decide) (by decide) (by decide)
    (.add eLen (.const 1)) (by refine ⟨by intro r hr; simp [Ex.regs] at hr; exact hgL.1 r hr, by simp [Ex.need]; omega⟩)
    (if stepIsSB then
      .seq (setE symL3 (.mul (.reg symL2) (.reg symS)))
        (.seq (symEmitCopyRegEx (.add (.reg rG2) (.mul (.reg symL3) (.reg cwB)))
                                (.add (.reg rG1) (.mul (.reg symL2) (.reg cwB))))
          (clear symL3))
    else
      symEmitCopyRegEx (.add (.reg rG2) (.mul (.reg symL2) (.reg cwB)))
                       (.add (.reg rG1) (.mul (.reg symL2) (.reg cwB))))
    σ p hc hL2 hL2C (by simp [Ex.AllLe, Ex.eval, haL]; omega)
    12000 3 (by simp [Ex.dd]; omega)
    (fun q => E (σ rW) (copyRegG (σ cwB)
      (σ rG2 + q * (if stepIsSB then σ symS * σ cwB else σ cwB))
      (krawCell (σ symS) (σ cwB) (σ rG1) 0 0 q)))
    (by
      intro q hq
      simp only [Ex.eval] at hq
      let σq := setR (setR σ symL2 q) symL2C (len + 1 - q)
      have hcq : Clean σq := (hc.setR _ (by decide) _).setR _ (by decide) _
      have hqS_le : q * σ symS ≤ σ cwCELLS := by
        rw [hCL]; exact Nat.mul_le_mul_right _ (by omega)
      have hqSB_le : q * σ symS * σ cwB ≤ σ cwTBYTES := by
        rw [hTB]; exact Nat.mul_le_mul_right _ hqS_le
      have hqB_le : q * σ cwB ≤ σ cwTBYTES := by
        have : q ≤ σ cwCELLS := by
          have : 1 ≤ σ symS := by omega
          have : σ symS ≤ σ cwCELLS := by rw [hCL]; exact Nat.le_mul_of_pos_right _ this
          omega
        rw [hTB]; exact Nat.mul_le_mul_right _ this
      cases stepIsSB with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcp := symEmitCopyRegEx_spec (w := w) B
          (.add (.reg rG2) (.mul (.reg symL2) (.reg cwB)))
          (.add (.reg rG1) (.mul (.reg symL2) (.reg cwB)))
          (by decide) (by decide) (by decide) (by decide) (by decide)
          σq p hcq
          (by simp (disch := decide) only [σq, setR_other, hz1])
          (by simp (disch := decide) only [σq, setR_other, hz2])
          (by simp (disch := decide) only [σq, setR_other, hQ2])
          (by simp (disch := decide) only [σq, setR_other, hQ3])
          (by simp (disch := decide) only [σq, setR_other]; omega)
          (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σq, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
          (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σq, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
          (by simp (disch := decide) only [Ex.eval, σq, setR_other, setR_same]; omega)
        refine (hcp.mono (cb_c (by decide))).out ?_
        simp (disch := decide) only [Ex.eval, σq, setR_other, setR_same, krawCell, Nat.zero_mul, Nat.zero_add]
      | true =>
        simp only [↓reduceIte]
        have hs := setE_to (w := w) B symL3 (by decide) (.mul (.reg symL2) (.reg symS)) (by decide) σq p hcq
          (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σq, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
          (by simp (disch := decide) only [σq, setR_other, hL3])
          (q * σ symS) (by simp (disch := decide) only [Ex.eval, σq, setR_other, setR_same]) (by decide)
        let σq1 := setR σq symL3 (q * σ symS)
        have hcq1 : Clean σq1 := hcq.setR _ (by decide) _
        have hcp := symEmitCopyRegEx_spec (w := w) B
          (.add (.reg rG2) (.mul (.reg symL3) (.reg cwB)))
          (.add (.reg rG1) (.mul (.reg symL2) (.reg cwB)))
          (by decide) (by decide) (by decide) (by decide) (by decide)
          σq1 p hcq1
          (by simp (disch := decide) only [σq1, σq, setR_other, hz1])
          (by simp (disch := decide) only [σq1, σq, setR_other, hz2])
          (by simp (disch := decide) only [σq1, σq, setR_other, hQ2])
          (by simp (disch := decide) only [σq1, σq, setR_other, hQ3])
          (by simp (disch := decide) only [σq1, σq, setR_other]; omega)
          (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σq1, σq, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
          (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σq1, σq, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
          (by simp (disch := decide) only [Ex.eval, σq1, σq, setR_other, setR_same]; omega)
        have hcl := clear_spec (w := w) symL3 σq1 p
        have hfin : setR σq1 symL3 0 = σq := by
          rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σq, setR_other, hL3])]
        rw [hfin] at hcl
        have hq1_3 : σq1 symL3 = q * σ symS := by simp [σq1, setR_same]
        refine ((hs.seq (hcp.seq hcl)).mono ?_).out ?_
        · rw [hq1_3]
          have d1 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
          have d2 := cb_lin (B := B) 6 2 (show q * σ symS ≤ B by omega)
          have d3 := cb_d (B := B) (c := 8) (d := 1) (d' := 3) (by decide)
          unfold cb at *; omega
        · simp (disch := decide) only [Ex.eval, σq1, σq, setR_other, setR_same, List.nil_append, List.append_nil,
            krawCell, Nat.zero_mul, Nat.zero_add, Nat.mul_assoc])
  refine (hLoop.mono ?_).out ?_
  · have hcc : (Ex.add eLen (.const 1)).cc ≤ 150 := by simp [Ex.cc]; omega
    exact cb_c (by omega)
  · simp only [Ex.eval]; rw [sym_E_flatMap]

private theorem symKrawSteps_spec {w : List OutSym} (B : Nat) (eLen : Ex NR)
    (hgL : Good eLen)
    (hdL : symL2 ∉ eLen.regs ∧ symL2C ∉ eLen.regs ∧ symL3 ∉ eLen.regs ∧ symL3C ∉ eLen.regs ∧
           symL4 ∉ eLen.regs ∧ symL4C ∉ eLen.regs ∧ rG2 ∉ eLen.regs)
    (hccL : eLen.cc ≤ 100 ∧ eLen.dd ≤ 2 ∧ eLen.need ≤ 4)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hG2 : σ rG2 = 0)
    (hL2 : σ symL2 = 0) (hL2C : σ symL2C = 0) (hL3 : σ symL3 = 0) (hL3C : σ symL3C = 0)
    (hL4 : σ symL4 = 0) (hL4C : σ symL4C = 0)
    (hz1 : σ symA1 = 0) (hz2 : σ symA2 = 0) (hz3 : σ symA3 = 0) (hz4 : σ symA4 = 0)
    (hQ1 : σ cwQ1 = 0) (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0) (hQ4 : σ cwQ4 = 0)
    (hB1 : 1 ≤ B) (haL : eLen.AllLe σ B) (hlenS : eLen.eval σ < σ symS)
    (hCL : σ cwCELLS = σ symS * σ symS) (hTB : σ cwTBYTES = σ cwCELLS * σ cwB)
    (hCeq : σ cwC = 4 * σ cwB + 1)
    (hbd : 20 * (σ rG1 + KRAWSTRIDE (σ symS) (σ cwB) + σ cwTBYTES + σ cwCELLS + σ symS + σ cwB + σ cwC + σ rW + 20) ≤ B) :
    Runs w (symKrawSteps eLen) σ p σ p (cb B 100000 6)
      (E (σ rW) ((List.range (eLen.eval σ)).flatMap fun r =>
        (List.range (r + 2)).flatMap fun pp =>
          (List.range (eLen.eval σ - r)).flatMap fun q =>
            if pp ≤ r then
              addSubG (σ cwB) false
                (krawCell (σ symS) (σ cwB) (σ rG1) r pp q)
                (krawCell (σ symS) (σ cwB) (σ rG1) r pp (q + 1))
                (krawCell (σ symS) (σ cwB) (σ rG1) (r + 1) pp q)
                (krawCar (σ symS) (σ cwB) (σ rG1) r pp q)
            else
              addSubG (σ cwB) true
                (krawCell (σ symS) (σ cwB) (σ rG1) r r q)
                (krawCell (σ symS) (σ cwB) (σ rG1) r r (q + 1))
                (krawCell (σ symS) (σ cwB) (σ rG1) (r + 1) pp q)
                (krawCar (σ symS) (σ cwB) (σ rG1) r pp q))) := by
  let len := eLen.eval σ
  -- use σ symS and σ cwB directly so omega unifies all terms
  let eCellCur : Ex NR := .add (.reg rG1) (.mul (.add (.reg rG2) (.reg symL4)) (.reg cwB))
  let eCellCur1 : Ex NR := .add (.reg rG1) (.mul (.add (.add (.reg rG2) (.reg symL4)) (.const 1)) (.reg cwB))
  let eCellPrev : Ex NR := .add (.reg rG1) (.mul (.add (.sub (.reg rG2) (.reg symS)) (.reg symL4)) (.reg cwB))
  let eCellPrev1 : Ex NR := .add (.reg rG1) (.mul (.add (.add (.sub (.reg rG2) (.reg symS)) (.reg symL4)) (.const 1)) (.reg cwB))
  let eCellNext : Ex NR := .add (.reg rG1) (.mul (.add (.add (.reg rG2) (.reg cwCELLS)) (.reg symL4)) (.reg cwB))
  let eCar : Ex NR := .add (.add (.reg rG1) (.mul (.add (.reg symS) (.const 1)) (.reg cwTBYTES)))
                           (.mul (.add (.reg rG2) (.reg symL4)) (.reg cwC))
  have hKscr : KRAWSTRIDE (σ symS) (σ cwB) = (σ symS + 1) * σ cwTBYTES + σ symS * (σ cwCELLS * σ cwC) := by
    simp only [KRAWSTRIDE, hTB, hCL, hCeq, Nat.mul_assoc]
  have hLoopR := loopE_spec (w := w) B symL2 symL2C (by decide) (by decide) (by decide)
    eLen hgL _ σ p hc hL2 hL2C haL 90000 5 (by omega)
    (fun r => E (σ rW) ((List.range (r + 2)).flatMap fun pp =>
      (List.range (len - r)).flatMap fun q =>
        if pp ≤ r then
          addSubG (σ cwB) false (krawCell (σ symS) (σ cwB) (σ rG1) r pp q) (krawCell (σ symS) (σ cwB) (σ rG1) r pp (q + 1))
            (krawCell (σ symS) (σ cwB) (σ rG1) (r + 1) pp q) (krawCar (σ symS) (σ cwB) (σ rG1) r pp q)
        else
          addSubG (σ cwB) true (krawCell (σ symS) (σ cwB) (σ rG1) r r q) (krawCell (σ symS) (σ cwB) (σ rG1) r r (q + 1))
            (krawCell (σ symS) (σ cwB) (σ rG1) (r + 1) pp q) (krawCar (σ symS) (σ cwB) (σ rG1) r pp q)))
    (by
      intro r hr
      let σr := setR (setR σ symL2 r) symL2C (len - r)
      have hcr : Clean σr := (hc.setR _ (by decide) _).setR _ (by decide) _
      have heqLr : ∀ u ∈ eLen.regs, σr u = σ u := fun u hu => by
        have h1 : u ≠ symL2C := fun e => hdL.2.1 (e ▸ hu)
        have h2 : u ≠ symL2 := fun e => hdL.1 (e ▸ hu)
        simp only [σr, setR_other _ _ h1, setR_other _ _ h2]
      have hLoopP := loopE_spec (w := w) B symL3 symL3C (by decide) (by decide) (by decide)
        (.add (.reg symL2) (.const 2)) (by decide) _ σr p hcr
        (by simp (disch := decide) only [σr, setR_other, hL3])
        (by simp (disch := decide) only [σr, setR_other, hL3C])
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σr, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
        80000 4 (by decide)
        (fun pp => E (σ rW) ((List.range (len - r)).flatMap fun q =>
          if pp ≤ r then
            addSubG (σ cwB) false (krawCell (σ symS) (σ cwB) (σ rG1) r pp q) (krawCell (σ symS) (σ cwB) (σ rG1) r pp (q + 1))
              (krawCell (σ symS) (σ cwB) (σ rG1) (r + 1) pp q) (krawCar (σ symS) (σ cwB) (σ rG1) r pp q)
          else
            addSubG (σ cwB) true (krawCell (σ symS) (σ cwB) (σ rG1) r r q) (krawCell (σ symS) (σ cwB) (σ rG1) r r (q + 1))
              (krawCell (σ symS) (σ cwB) (σ rG1) (r + 1) pp q) (krawCar (σ symS) (σ cwB) (σ rG1) r pp q)))
        (by
          intro pp hpp
          simp (disch := decide) only [Ex.eval, σr, setR_other, setR_same] at hpp
          let σp := setR (setR σr symL3 pp) symL3C (r + 2 - pp)
          have hcp : Clean σp := (hcr.setR _ (by decide) _).setR _ (by decide) _
          have heqLp : ∀ u ∈ eLen.regs, σp u = σ u := fun u hu => by
            have h1 : u ≠ symL3C := fun e => hdL.2.2.2.1 (e ▸ hu)
            have h2 : u ≠ symL3 := fun e => hdL.2.2.1 (e ▸ hu)
            simp only [σp, setR_other _ _ h1, setR_other _ _ h2, heqLr u hu]
          have hrS : r * σ cwCELLS + pp * σ symS < σ symS * σ cwCELLS := by
            have h1 : pp * σ symS + σ symS ≤ (r + 2) * σ symS := by
              have := Nat.mul_le_mul_right (σ symS) (show pp + 1 ≤ r + 2 by omega)
              rw [Nat.succ_mul] at this; omega
            have h2 : (r + 1) * σ cwCELLS ≤ σ symS * σ cwCELLS := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at h2
            have h3 : pp * σ symS < σ cwCELLS := by
              rw [hCL]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            omega
          have hS_CL_le : σ symS * σ cwCELLS ≤ KRAWSTRIDE (σ symS) (σ cwB) := by
            rw [hKscr]
            have h1 : 1 ≤ σ cwC := by rw [hCeq]; omega
            have h2 : σ symS * σ cwCELLS ≤ σ symS * (σ cwCELLS * σ cwC) :=
              Nat.mul_le_mul_left (σ symS) (Nat.le_mul_of_pos_right _ h1)
            omega
          have hSetG2 := setE_to (w := w) B rG2 (by decide)
            (.add (.mul (.reg symL2) (.reg cwCELLS)) (.mul (.reg symL3) (.reg symS))) (by decide) σp p hcp
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σp, σr, setR_other, setR_same]
                (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) only [σp, σr, setR_other, hG2])
            (r * σ cwCELLS + pp * σ symS)
            (by simp (disch := decide) only [Ex.eval, σp, σr, setR_other, setR_same]) (by decide)
          let σg := setR σp rG2 (r * σ cwCELLS + pp * σ symS)
          have hcg : Clean σg := hcp.setR _ (by decide) _
          have heqLg : ∀ u ∈ eLen.regs, σg u = σ u := fun u hu => by
            have h1 : u ≠ rG2 := fun e => hdL.2.2.2.2.2.2 (e ▸ hu)
            simp only [σg, setR_other _ _ h1, heqLp u hu]
          have hLoopQ := loopE_spec (w := w) B symL4 symL4C (by decide) (by decide) (by decide)
            (.sub eLen (.reg symL2))
            (by refine ⟨by intro u hu; simp [Ex.regs] at hu; rcases hu with hu | rfl; exact hgL.1 u hu; decide, by simp [Ex.need]; omega⟩)
            _ σg p hcg
            (by simp (disch := decide) only [σg, σp, σr, setR_other, hL4])
            (by simp (disch := decide) only [σg, σp, σr, setR_other, hL4C])
            (by simp (disch := decide) only [Ex.AllLe, σg, σp, σr, setR_other, setR_same]
                exact ⟨(sym_ex_allLe_congr heqLg).mpr haL, by omega⟩)
            75000 3 (by simp [Ex.dd]; omega)
            (fun q => E (σ rW) (if pp ≤ r then
              addSubG (σ cwB) false (krawCell (σ symS) (σ cwB) (σ rG1) r pp q) (krawCell (σ symS) (σ cwB) (σ rG1) r pp (q + 1))
                (krawCell (σ symS) (σ cwB) (σ rG1) (r + 1) pp q) (krawCar (σ symS) (σ cwB) (σ rG1) r pp q)
            else
              addSubG (σ cwB) true (krawCell (σ symS) (σ cwB) (σ rG1) r r q) (krawCell (σ symS) (σ cwB) (σ rG1) r r (q + 1))
                (krawCell (σ symS) (σ cwB) (σ rG1) (r + 1) pp q) (krawCar (σ symS) (σ cwB) (σ rG1) r pp q)))
            (by
              intro q hq
              have hq_lt : q < len - r := by
                simp (disch := decide) only [Ex.eval, σg, σp, σr, setR_other, setR_same] at hq
                rw [sym_ex_eval_congr heqLg] at hq; exact hq
              have hEvalSub : (Ex.sub eLen (.reg symL2)).eval σg = len - r := by
                simp (disch := decide) only [Ex.eval, σg, σp, σr, setR_other, setR_same]
                rw [sym_ex_eval_congr heqLg]
              rw [hEvalSub]
              let σq := setR (setR σg symL4 q) symL4C (len - r - q)
              have hcq : Clean σq := (hcg.setR _ (by decide) _).setR _ (by decide) _
              have hIdx_lt : r * σ cwCELLS + pp * σ symS + q < σ symS * σ cwCELLS := by
                have h1 : pp * σ symS + q < σ cwCELLS := by
                  rw [hCL]
                  have : (pp + 1) * σ symS ≤ σ symS * σ symS := Nat.mul_le_mul_right (σ symS) (by omega)
                  rw [Nat.succ_mul] at this; omega
                have h2 : (r + 1) * σ cwCELLS ≤ σ symS * σ cwCELLS := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.succ_mul] at h2; omega
              have hIdx_B : ∀ idx ≤ (σ symS + 1) * σ cwCELLS, idx * σ cwB ≤ (σ symS + 1) * σ cwTBYTES := fun idx hidx => by
                rw [hTB, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right (σ cwB) hidx
              have hST_le : (σ symS + 1) * σ cwTBYTES ≤ KRAWSTRIDE (σ symS) (σ cwB) := by rw [hKscr]; omega
              have hSC_le : (r * σ cwCELLS + pp * σ symS + q) * σ cwC ≤ σ symS * (σ cwCELLS * σ cwC) := by
                rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
              have hSC_K : σ symS * (σ cwCELLS * σ cwC) ≤ KRAWSTRIDE (σ symS) (σ cwB) := by rw [hKscr]; omega
              have hCellB1 := hIdx_B (r * σ cwCELLS + pp * σ symS + q) (by have := Nat.mul_le_mul_right (σ cwCELLS) (show σ symS ≤ σ symS + 1 by omega); omega)
              have hCellB2 := hIdx_B (r * σ cwCELLS + pp * σ symS + q + 1) (by
                have h1 : (σ symS + 1) * σ cwCELLS = σ symS * σ cwCELLS + σ cwCELLS := by rw [Nat.succ_mul]
                have h2 : 1 ≤ σ cwCELLS := by rw [hCL]; exact Nat.mul_pos (by omega) (by omega)
                omega)
              have hCellB3 := hIdx_B (r * σ cwCELLS + pp * σ symS + σ cwCELLS + q) (by
                have h1 : (σ symS + 1) * σ cwCELLS = σ symS * σ cwCELLS + σ cwCELLS := by rw [Nat.succ_mul]
                omega)
              have hIf := ifE_spec (w := w) B (.sub (.reg symL3) (.reg symL2))
                (symEmitAddSubEx false eCellCur eCellCur1 eCellNext eCar)
                (symEmitAddSubEx true eCellPrev eCellPrev1 eCellNext eCar) σq σq p p (cb B 70000 3)
                (E (σ rW) (if pp ≤ r then
                  addSubG (σ cwB) false (krawCell (σ symS) (σ cwB) (σ rG1) r pp q) (krawCell (σ symS) (σ cwB) (σ rG1) r pp (q + 1))
                    (krawCell (σ symS) (σ cwB) (σ rG1) (r + 1) pp q) (krawCar (σ symS) (σ cwB) (σ rG1) r pp q)
                else
                  addSubG (σ cwB) true (krawCell (σ symS) (σ cwB) (σ rG1) r r q) (krawCell (σ symS) (σ cwB) (σ rG1) r r (q + 1))
                    (krawCell (σ symS) (σ cwB) (σ rG1) (r + 1) pp q) (krawCar (σ symS) (σ cwB) (σ rG1) r pp q)))
                (hcq rCF (by decide)) (fun t ht => hcq t (sym_tmps_sub_scratch t ht))
                (by decide) (by decide)
                (by simp (disch := decide) only [Ex.AllLe, σq, σg, σp, σr, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
                (fun h0 => by
                  simp (disch := decide) only [Ex.eval, σq, σg, σp, σr, setR_other, setR_same] at h0
                  have hle : pp ≤ r := by omega
                  simp only [hle, ↓reduceIte]
                  have ha := symEmitAddSubEx_spec (w := w) B false eCellCur eCellCur1 eCellNext eCar
                    (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide)
                    σq p hcq
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hz1])
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hz2])
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hz3])
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hz4])
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hQ1])
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hQ2])
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hQ3])
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hQ4])
                    hB1 (by simp (disch := decide) only [σq, σg, σp, σr, setR_other]; omega)
                    (by simp (disch := decide) only [eCellCur, Ex.AllLe, Ex.eval, σq, σg, σp, σr, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
                    (by simp (disch := decide) only [eCellCur1, Ex.AllLe, Ex.eval, σq, σg, σp, σr, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
                    (by simp (disch := decide) only [eCellNext, Ex.AllLe, Ex.eval, σq, σg, σp, σr, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
                    (by simp (disch := decide) only [eCar, Ex.AllLe, Ex.eval, σq, σg, σp, σr, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
                    (by simp (disch := decide) only [eCellCur, eCellCur1, eCellNext, eCar, Ex.eval, σq, σg, σp, σr, setR_other, setR_same]; omega)
                  refine ha.out ?_
                  simp (disch := decide) only [eCellCur, eCellCur1, eCellNext, eCar, Ex.eval, σq, σg, σp, σr, setR_other, setR_same]
                  unfold krawCell krawCar
                  have h1 : r * σ symS * σ symS = r * σ cwCELLS := by rw [hCL, Nat.mul_assoc]
                  have h2 : (r + 1) * σ symS * σ symS + pp * σ symS + q = r * σ cwCELLS + pp * σ symS + σ cwCELLS + q := by
                    rw [hCL, Nat.succ_mul, Nat.add_mul, Nat.mul_assoc]; omega
                  have h3 : (σ symS + 1) * σ symS * σ symS * σ cwB = (σ symS + 1) * σ cwTBYTES := by simp only [hTB, hCL, Nat.mul_assoc]
                  rw [h1, h2, h3, hCeq]; rfl)
                (fun hnz => by
                  simp (disch := decide) only [Ex.eval, σq, σg, σp, σr, setR_other, setR_same] at hnz
                  have hgt : ¬(pp ≤ r) := by omega
                  have hp_eq : pp = r + 1 := by omega
                  simp only [hgt, ↓reduceIte]
                  have hSubS : r * σ cwCELLS + pp * σ symS - σ symS = r * σ cwCELLS + r * σ symS := by
                    rw [hp_eq, Nat.succ_mul]; omega
                  have hCellP1 : (r * σ cwCELLS + pp * σ symS - σ symS + q) * σ cwB ≤ (σ symS + 1) * σ cwTBYTES := by
                    have : r * σ cwCELLS + pp * σ symS - σ symS + q ≤ r * σ cwCELLS + pp * σ symS + q := by omega
                    exact Nat.le_trans (Nat.mul_le_mul_right (σ cwB) this) hCellB1
                  have hCellP2 : (r * σ cwCELLS + pp * σ symS - σ symS + q + 1) * σ cwB ≤ (σ symS + 1) * σ cwTBYTES := by
                    have : r * σ cwCELLS + pp * σ symS - σ symS + q + 1 ≤ r * σ cwCELLS + pp * σ symS + q + 1 := by omega
                    exact Nat.le_trans (Nat.mul_le_mul_right (σ cwB) this) hCellB2
                  have ha := symEmitAddSubEx_spec (w := w) B true eCellPrev eCellPrev1 eCellNext eCar
                    (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide)
                    σq p hcq
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hz1])
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hz2])
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hz3])
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hz4])
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hQ1])
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hQ2])
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hQ3])
                    (by simp (disch := decide) only [σq, σg, σp, σr, setR_other, hQ4])
                    hB1 (by simp (disch := decide) only [σq, σg, σp, σr, setR_other]; omega)
                    (by simp (disch := decide) only [eCellPrev, Ex.AllLe, Ex.eval, σq, σg, σp, σr, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
                    (by simp (disch := decide) only [eCellPrev1, Ex.AllLe, Ex.eval, σq, σg, σp, σr, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
                    (by simp (disch := decide) only [eCellNext, Ex.AllLe, Ex.eval, σq, σg, σp, σr, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
                    (by simp (disch := decide) only [eCar, Ex.AllLe, Ex.eval, σq, σg, σp, σr, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
                    (by simp (disch := decide) only [eCellPrev, eCellPrev1, eCellNext, eCar, Ex.eval, σq, σg, σp, σr, setR_other, setR_same]; omega)
                  refine ha.out ?_
                  simp (disch := decide) only [eCellPrev, eCellPrev1, eCellNext, eCar, Ex.eval, σq, σg, σp, σr, setR_other, setR_same]
                  unfold krawCell krawCar
                  have h1 : r * σ symS * σ symS = r * σ cwCELLS := by rw [hCL, Nat.mul_assoc]
                  have h2 : (r + 1) * σ symS * σ symS + pp * σ symS + q = r * σ cwCELLS + pp * σ symS + σ cwCELLS + q := by
                    rw [hCL, Nat.succ_mul, Nat.add_mul, Nat.mul_assoc]; omega
                  have h3 : (σ symS + 1) * σ symS * σ symS * σ cwB = (σ symS + 1) * σ cwTBYTES := by simp only [hTB, hCL, Nat.mul_assoc]
                  rw [hSubS, h1, h2, h3, hCeq]; rfl)
              refine (hIf.mono ?_).out rfl
              have d1 : cb B (Ex.sub (.reg symL3) (.reg symL2)).cc (Ex.sub (.reg symL3) (.reg symL2)).dd ≤ cb B 100 3 :=
                Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
              have d2 := cb_lin (B := B) 6 6 (Nat.le_refl B)
              have d3 := cb_d (B := B) (c := 12) (d := 1) (d' := 3) (by decide)
              unfold cb at *; omega)
          have hClr := clear_spec (w := w) rG2 σg p
          have hfin : setR σg rG2 0 = σp := by
            rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σp, σr, setR_other, hG2])]
          rw [hfin] at hClr
          have hσg_G2 : σg rG2 = r * σ cwCELLS + pp * σ symS := by simp [σg, setR_same]
          refine ((hSetG2.seq (hLoopQ.seq hClr)).mono ?_).out ?_
          · rw [hσg_G2]
            have d1 := cb_d (B := B) (c := 620) (d := 2) (d' := 4) (by decide)
            have d2 : cb B (75000 + (Ex.sub eLen (.reg symL2)).cc + 40) (3 + 1) ≤ cb B 75300 4 := by
              have : (Ex.sub eLen (.reg symL2)).cc ≤ 200 := by simp [Ex.cc]; omega
              exact cb_c (by omega)
            have d3 := cb_lin (B := B) 6 2 (show r * σ cwCELLS + pp * σ symS ≤ B by omega)
            have d4 := cb_d (B := B) (c := 8) (d := 1) (d' := 4) (by decide)
            unfold cb at *; omega
          · simp only [List.nil_append, List.append_nil]
            have hEval : (Ex.sub eLen (.reg symL2)).eval σg = len - r := by
              simp (disch := decide) only [Ex.eval, σg, σp, σr, setR_other, setR_same]
              rw [sym_ex_eval_congr heqLg]
            rw [hEval, sym_E_flatMap])
      refine (hLoopP.mono ?_).out ?_
      · exact cb_c (by decide)
      · simp (disch := decide) only [Ex.eval, σr, setR_other, setR_same]; rw [sym_E_flatMap])
  refine (hLoopR.mono ?_).out ?_
  · exact cb_c (by omega)
  · rw [sym_E_flatMap]

private theorem symKrawOut_spec {w : List OutSym} (B : Nat) (eLen : Ex NR) (stepIsSB : Bool)
    (hgL : Good eLen) (hdL : symL2 ∉ eLen.regs ∧ symL2C ∉ eLen.regs ∧ symL3 ∉ eLen.regs ∧ symL4 ∉ eLen.regs)
    (hccL : eLen.cc ≤ 100 ∧ eLen.dd ≤ 2 ∧ eLen.need ≤ 4)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hL2 : σ symL2 = 0) (hL2C : σ symL2C = 0) (hL3 : σ symL3 = 0) (hL4 : σ symL4 = 0)
    (hz1 : σ symA1 = 0) (hz2 : σ symA2 = 0) (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0)
    (haL : eLen.AllLe σ B) (hlenS : eLen.eval σ < σ symS)
    (hBw1 : 1 ≤ σ cwB) (hCL : σ cwCELLS = σ symS * σ symS) (hTB : σ cwTBYTES = σ cwCELLS * σ cwB)
    (hbd : 20 * (σ rG1 + σ rG2 + KRAWSTRIDE (σ symS) (σ cwB) + σ cwTBYTES + σ cwCELLS + σ symS + σ cwB + σ rW + 20) ≤ B) :
    Runs w (symKrawOut eLen stepIsSB) σ p σ p (cb B 20000 4)
      (E (σ rW) ((List.range (eLen.eval σ + 1)).flatMap fun pp =>
        copyRegG (σ cwB) (krawCell (σ symS) (σ cwB) (σ rG1) (eLen.eval σ) pp 0)
          (σ rG2 + pp * (if stepIsSB then σ symS * σ cwB else σ cwB)))) := by
  let len := eLen.eval σ


  have hST_le : (σ symS + 1) * σ cwTBYTES ≤ KRAWSTRIDE (σ symS) (σ cwB) := by
    unfold KRAWSTRIDE; rw [hTB, hCL]; simp only [Nat.mul_assoc]; omega
  have hLoop := loopE_spec (w := w) B symL2 symL2C (by decide) (by decide) (by decide)
    (.add eLen (.const 1)) (by refine ⟨by intro r hr; simp [Ex.regs] at hr; exact hgL.1 r hr, by simp [Ex.need]; omega⟩)
    (.seq (setE symL3 (.add (.mul eLen (.reg cwCELLS)) (.mul (.reg symL2) (.reg symS))))
      (.seq (if stepIsSB then
          .seq (setE symL4 (.mul (.reg symL2) (.reg symS)))
            (.seq (symEmitCopyRegEx (.add (.reg rG1) (.mul (.reg symL3) (.reg cwB)))
                                    (.add (.reg rG2) (.mul (.reg symL4) (.reg cwB))))
              (clear symL4))
        else
          symEmitCopyRegEx (.add (.reg rG1) (.mul (.reg symL3) (.reg cwB)))
                           (.add (.reg rG2) (.mul (.reg symL2) (.reg cwB))))
        (clear symL3)))
    σ p hc hL2 hL2C (by simp [Ex.AllLe, Ex.eval, haL]; omega)
    15000 3 (by simp [Ex.dd]; omega)
    (fun pp => E (σ rW) (copyRegG (σ cwB) (krawCell (σ symS) (σ cwB) (σ rG1) len pp 0)
      (σ rG2 + pp * (if stepIsSB then σ symS * σ cwB else σ cwB))))
    (by
      intro pp hpp
      simp only [Ex.eval] at hpp
      let σp := setR (setR σ symL2 pp) symL2C (len + 1 - pp)
      have hcp : Clean σp := (hc.setR _ (by decide) _).setR _ (by decide) _
      have heqLp : ∀ u ∈ eLen.regs, σp u = σ u := fun u hu => by
        have h1 : u ≠ symL2C := fun e => hdL.2.1 (e ▸ hu)
        have h2 : u ≠ symL2 := fun e => hdL.1 (e ▸ hu)
        simp only [σp, setR_other _ _ h1, setR_other _ _ h2]
      have hIdx_le : len * σ cwCELLS + pp * σ symS ≤ (σ symS + 1) * σ cwCELLS := by
        have h1 : pp * σ symS ≤ σ cwCELLS := by rw [hCL]; exact Nat.mul_le_mul_right (σ symS) (by omega)
        have h2 : len * σ cwCELLS ≤ σ symS * σ cwCELLS := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul]; omega
      have hIdxB : (len * σ cwCELLS + pp * σ symS) * σ cwB ≤ (σ symS + 1) * σ cwTBYTES := by
        rw [hTB, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right (σ cwB) hIdx_le
      have hS_CL_le : (σ symS + 1) * σ cwCELLS ≤ (σ symS + 1) * σ cwTBYTES := by
        rw [hTB, ← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ hBw1
      have hSet3 := setE_to (w := w) B symL3 (by decide)
        (.add (.mul eLen (.reg cwCELLS)) (.mul (.reg symL2) (.reg symS)))
        (by refine ⟨by intro r hr; simp [Ex.regs] at hr; rcases hr with hr | rfl | rfl | rfl; exact hgL.1 r hr; all_goals decide, by simp [Ex.need]; omega⟩)
        σp p hcp
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σp, setR_other, setR_same]
            rw [sym_ex_eval_congr heqLp]; change _ ∧ (_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _)
            have hLenEq : eLen.eval σ = len := rfl
            rw [hLenEq]
            have h1 : pp * σ symS ≤ σ cwCELLS := by rw [hCL]; exact Nat.mul_le_mul_right (σ symS) (by omega)
            have h2 : len * σ cwCELLS ≤ σ symS * σ cwCELLS := Nat.mul_le_mul_right _ (by omega)
            have h3 : σ symS * σ cwCELLS ≤ (σ symS + 1) * σ cwCELLS := Nat.mul_le_mul_right _ (by omega)
            exact ⟨by omega, ⟨by omega, (sym_ex_allLe_congr heqLp).mpr haL, by omega⟩, ⟨by omega, by omega, by omega⟩⟩)
        (by simp (disch := decide) only [σp, setR_other, hL3])
        (len * σ cwCELLS + pp * σ symS)
        (by simp (disch := decide) only [Ex.eval, σp, setR_other, setR_same]; rw [sym_ex_eval_congr heqLp])
        (by simp [Ex.cc, Ex.dd]; omega)
      let σp1 := setR σp symL3 (len * σ cwCELLS + pp * σ symS)
      have hcp1 : Clean σp1 := hcp.setR _ (by decide) _
      have hpS_le : pp * σ symS ≤ σ cwCELLS := by rw [hCL]; exact Nat.mul_le_mul_right (σ symS) (by omega)
      have hpSB_le : pp * σ symS * σ cwB ≤ σ cwTBYTES := by rw [hTB]; exact Nat.mul_le_mul_right (σ cwB) hpS_le
      have hpB_le : pp * σ cwB ≤ σ cwTBYTES := by
        have : pp ≤ σ cwCELLS := by
          have : σ symS ≤ σ cwCELLS := by rw [hCL]; exact Nat.le_mul_of_pos_right _ (by omega)
          omega
        rw [hTB]; exact Nat.mul_le_mul_right (σ cwB) this
      have hMid : Runs w (if stepIsSB then
          .seq (setE symL4 (.mul (.reg symL2) (.reg symS)))
            (.seq (symEmitCopyRegEx (.add (.reg rG1) (.mul (.reg symL3) (.reg cwB)))
                                    (.add (.reg rG2) (.mul (.reg symL4) (.reg cwB))))
              (clear symL4))
        else
          symEmitCopyRegEx (.add (.reg rG1) (.mul (.reg symL3) (.reg cwB)))
                           (.add (.reg rG2) (.mul (.reg symL2) (.reg cwB))))
        σp1 p σp1 p (cb B 12000 3)
        (E (σ rW) (copyRegG (σ cwB) (krawCell (σ symS) (σ cwB) (σ rG1) len pp 0)
          (σ rG2 + pp * (if stepIsSB then σ symS * σ cwB else σ cwB)))) := by
        cases stepIsSB with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hcp := symEmitCopyRegEx_spec (w := w) B
            (.add (.reg rG1) (.mul (.reg symL3) (.reg cwB)))
            (.add (.reg rG2) (.mul (.reg symL2) (.reg cwB)))
            (by decide) (by decide) (by decide) (by decide) (by decide)
            σp1 p hcp1
            (by simp (disch := decide) only [σp1, σp, setR_other, hz1])
            (by simp (disch := decide) only [σp1, σp, setR_other, hz2])
            (by simp (disch := decide) only [σp1, σp, setR_other, hQ2])
            (by simp (disch := decide) only [σp1, σp, setR_other, hQ3])
            (by simp (disch := decide) only [σp1, σp, setR_other]; omega)
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σp1, σp, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σp1, σp, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) only [Ex.eval, σp1, σp, setR_other, setR_same]; omega)
          refine (hcp.mono (cb_c (by decide))).out ?_
          simp (disch := decide) only [Ex.eval, σp1, σp, setR_other, setR_same, krawCell, Nat.add_zero]
          rw [hCL, Nat.mul_assoc]
        | true =>
          simp only [↓reduceIte]
          have hs4 := setE_to (w := w) B symL4 (by decide) (.mul (.reg symL2) (.reg symS)) (by decide) σp1 p hcp1
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σp1, σp, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) only [σp1, σp, setR_other, hL4])
            (pp * σ symS) (by simp (disch := decide) only [Ex.eval, σp1, σp, setR_other, setR_same]) (by decide)
          let σp2 := setR σp1 symL4 (pp * σ symS)
          have hcp2 : Clean σp2 := hcp1.setR _ (by decide) _
          have hcp := symEmitCopyRegEx_spec (w := w) B
            (.add (.reg rG1) (.mul (.reg symL3) (.reg cwB)))
            (.add (.reg rG2) (.mul (.reg symL4) (.reg cwB)))
            (by decide) (by decide) (by decide) (by decide) (by decide)
            σp2 p hcp2
            (by simp (disch := decide) only [σp2, σp1, σp, setR_other, hz1])
            (by simp (disch := decide) only [σp2, σp1, σp, setR_other, hz2])
            (by simp (disch := decide) only [σp2, σp1, σp, setR_other, hQ2])
            (by simp (disch := decide) only [σp2, σp1, σp, setR_other, hQ3])
            (by simp (disch := decide) only [σp2, σp1, σp, setR_other]; omega)
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σp2, σp1, σp, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σp2, σp1, σp, setR_other, setR_same]; (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) only [Ex.eval, σp2, σp1, σp, setR_other, setR_same]; omega)
          have hcl4 := clear_spec (w := w) symL4 σp2 p
          have hfin4 : setR σp2 symL4 0 = σp1 := by
            rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σp1, σp, setR_other, hL4])]
          rw [hfin4] at hcl4
          have hσp2_4 : σp2 symL4 = pp * σ symS := by simp [σp2, setR_same]
          refine ((hs4.seq (hcp.seq hcl4)).mono ?_).out ?_
          · rw [hσp2_4]
            have d1 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
            have d2 := cb_lin (B := B) 6 2 (show pp * σ symS ≤ B by omega)
            have d3 := cb_d (B := B) (c := 8) (d := 1) (d' := 3) (by decide)
            unfold cb at *; omega
          · simp (disch := decide) only [Ex.eval, σp2, σp1, σp, setR_other, setR_same, List.nil_append, List.append_nil,
              krawCell, Nat.add_zero, Nat.mul_assoc]
            rw [hCL]
      have hcl3 := clear_spec (w := w) symL3 σp1 p
      have hfin3 : setR σp1 symL3 0 = σp := by
        rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σp, setR_other, hL3])]
      rw [hfin3] at hcl3
      have hσp1_3 : σp1 symL3 = len * σ cwCELLS + pp * σ symS := by simp [σp1, setR_same]
      refine ((hSet3.seq (hMid.seq hcl3)).mono ?_).out (by simp)
      rw [hσp1_3]
      have d1 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
      have d2 := cb_lin (B := B) 6 2 (show len * σ cwCELLS + pp * σ symS ≤ B by omega)
      have d3 := cb_d (B := B) (c := 8) (d := 1) (d' := 3) (by decide)
      unfold cb at *; omega)
  refine (hLoop.mono ?_).out ?_
  · have hcc : (Ex.add eLen (.const 1)).cc ≤ 150 := by simp [Ex.cc]; omega
    exact cb_c (by omega)
  · simp only [Ex.eval]; rw [sym_E_flatMap]


/-- Shared register context for per-op and accept-block emitters (regs 0..19 = SYMG c,
    working/scratch regs = 0; `symW`, `symWC`, `symT`, `symH`, and scan regs `55..58` arbitrary). -/
private structure SymCtx {n : Nat} (c : QuantumCircuit n) (σ : Regs NR) : Prop where
  clean : Clean σ
  hG : ∀ r : Rg, r.val ≤ 19 → σ r = SYMG c r
  hA1 : σ symA1 = 0
  hA2 : σ symA2 = 0
  hA3 : σ symA3 = 0
  hA4 : σ symA4 = 0
  hL1 : σ symL1 = 0
  hL1C : σ symL1C = 0
  hL2 : σ symL2 = 0
  hL2C : σ symL2C = 0
  hL3 : σ symL3 = 0
  hL3C : σ symL3C = 0
  hL4 : σ symL4 = 0
  hL4C : σ symL4C = 0
  hQ1 : σ cwQ1 = 0
  hQ2 : σ cwQ2 = 0
  hQ3 : σ cwQ3 = 0
  hQ4 : σ cwQ4 = 0

private theorem SymCtx.global_eq {n : Nat} {c : QuantumCircuit n} {σ : Regs NR}
    (h : SymCtx c σ) :
    σ rN = n ∧ σ rANC = c.ancillas ∧ σ rOQ = c.output.val ∧ σ symCH2 = choose2 (Msym c) ∧
    σ rM = Msym c ∧ σ cwL = Lsym c ∧ σ cwB = Bsym c ∧ σ cwC = Csym c ∧
    σ symS = Ssym c ∧ σ symCH3 = choose3 (Msym c) ∧ σ cwCELLS = CELLSsym c ∧
    σ cwTBYTES = TBYTESsym c ∧ σ symMULS = MULSsym c ∧ σ rA = Asym c ∧
    σ rW = Wsym c ∧ σ cwOUT = OUTsym c ∧ σ symSTEP = STEPSTRIDEsym c ∧
    σ symACC = ACCSTRIDEsym c ∧ σ symWSTR = WSTRIDEsym c ∧ σ symSIM = SIMBASEsym c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact h.hG _ (by decide)

private theorem sym_w_bounds {n : Nat} (c : QuantumCircuit n) (B w t : Nat)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B)
    (hw : w ≤ n) (ht : t ≤ Lsym c) :
    wBase c w ≤ OUTsym c ∧
    symTabBase c w t ≤ OUTsym c ∧
    (t < Lsym c → symTabBase c w (t + 1) ≤ OUTsym c ∧
      symOpScr c w t + OPSCRsym c ≤ OUTsym c ∧
      symTabBase c w t + TBYTESsym c ≤ OUTsym c ∧
      symTabBase c w (t + 1) + TBYTESsym c ≤ OUTsym c) ∧
    w * WSTRIDEsym c ≤ Asym c ∧
    t * STEPSTRIDEsym c ≤ WSTRIDEsym c ∧
    (t < Lsym c → (t + 1) * STEPSTRIDEsym c ≤ WSTRIDEsym c) ∧
    Bsym c ≤ Asym c ∧ Csym c ≤ 5 * Asym c ∧ Ssym c ≤ Asym c ∧
    CELLSsym c ≤ Asym c ∧ TBYTESsym c ≤ Asym c ∧ MULSsym c ≤ Asym c ∧
    KSCRsym c ≤ Asym c ∧ STEPSTRIDEsym c ≤ Asym c ∧ ACCCELLsym c ≤ Asym c ∧
    ACCSTRIDEsym c ≤ Asym c ∧ WSTRIDEsym c ≤ Asym c ∧ BINBASEsym c ≤ Asym c ∧
    SIMBASEsym c ≤ Asym c ∧ OUTsym c ≤ Asym c ∧ Wsym c ≤ 2 * Asym c + n ∧
    500 * Asym c ≤ B := by
  have lb := sym_layout_bounds c
  have h1 : (w + 1) * WSTRIDEsym c ≤ (n + 1) * WSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at h1
  have h2 : t * STEPSTRIDEsym c ≤ (Lsym c + 1) * STEPSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
  have hWstr_def : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl
  have hOut_def : OUTsym c = SIMBASEsym c + (n + 1) * WSTRIDEsym c := rfl
  have hA_def : Asym c = OUTsym c + 1 := rfl
  have hW_def : Wsym c = n + Asym c := rfl
  have hTab_def : symTabBase c w t = wBase c w + t * STEPSTRIDEsym c := rfl
  have hWb_def : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl
  have hStep_def : STEPSTRIDEsym c = TBYTESsym c + OPSCRsym c := rfl
  refine ⟨by omega, by omega, fun hlt => ?_, by omega, by omega, fun hlt => ?_,
    lb.1, lb.2.1, lb.2.2.1, lb.2.2.2.1, lb.2.2.2.2.1, lb.2.2.2.2.2.1,
    lb.2.2.2.2.2.2.1, lb.2.2.2.2.2.2.2.1, lb.2.2.2.2.2.2.2.2.1,
    lb.2.2.2.2.2.2.2.2.2.1, lb.2.2.2.2.2.2.2.2.2.2.1, lb.2.2.2.2.2.2.2.2.2.2.2.1,
    lb.2.2.2.2.2.2.2.2.2.2.2.2.1, lb.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by omega, by omega⟩
  · have h3 : (t + 1) * STEPSTRIDEsym c ≤ (Lsym c + 1) * STEPSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
    have h4 : (t + 1) * STEPSTRIDEsym c = t * STEPSTRIDEsym c + STEPSTRIDEsym c := Nat.succ_mul _ _
    have hLdef : Lsym c = c.gates.length := rfl
    have hTab1 : symTabBase c w (t + 1) = wBase c w + (t + 1) * STEPSTRIDEsym c := rfl
    have hScr : symOpScr c w t = symTabBase c w t + TBYTESsym c := rfl
    have h6 : (t + 1) * STEPSTRIDEsym c + TBYTESsym c ≤ (Lsym c + 1) * STEPSTRIDEsym c := by
      have : (t + 1 + 1) * STEPSTRIDEsym c ≤ (Lsym c + 1) * STEPSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; omega
    omega
  · have h3 : (t + 1) * STEPSTRIDEsym c ≤ (Lsym c + 1) * STEPSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
    omega

-- Shared base expressions
private abbrev eWBase : Ex NR := .add (.reg symSIM) (.mul (.reg symW) (.reg symWSTR))
private abbrev eTabBase : Ex NR := .add eWBase (.mul (.reg symT) (.reg symSTEP))
private abbrev eDstBase : Ex NR := .add eWBase (.mul (.add (.reg symT) (.const 1)) (.reg symSTEP))
private abbrev eOpScr : Ex NR := .add eTabBase (.reg cwTBYTES)
private abbrev eKSCR : Ex NR :=
  .add (.mul (.add (.reg symS) (.const 1)) (.reg cwTBYTES))
       (.mul (.reg symS) (.mul (.reg cwCELLS) (.reg cwC)))

/-- Emit `symOpStageNG c w t .symAllX`. -/
def symEmitAllX : Stmt NR :=
  let eSrc : Ex NR := .add eTabBase
    (.mul (.add (.mul (.sub (.reg symW) (.reg symL1)) (.reg symS))
                (.sub (.sub (.reg rM) (.reg symW)) (.reg symL2))) (.reg cwB))
  let eDst : Ex NR := .add eDstBase
    (.mul (.add (.mul (.reg symL1) (.reg symS)) (.reg symL2)) (.reg cwB))
  loopE symL1 symL1C (.add (.reg symW) (.const 1))
    (loopE symL2 symL2C (.add (.sub (.reg rM) (.reg symW)) (.const 1))
      (symEmitCopyRegEx eSrc eDst))

private theorem symEmitAllX_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat) (σ : Regs NR)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B)
    (hctx : SymCtx c σ) (hw : σ symW ≤ n) (ht : σ symT < Lsym c) :
    Runs (encodeQuantumCircuit c) symEmitAllX σ p σ p (cb B 15000 5)
      (E (Wsym c) (symOpStageNG c (σ symW) (σ symT) .symAllX)) := by
  let w := σ symW; let t := σ symT
  have hw_eq : σ symW = w := rfl
  have ht_eq : σ symT = t := rfl
  have hLdef : Lsym c = c.gates.length := rfl
  have hMdef : Msym c = n + c.ancillas := rfl
  have g := hctx.global_eq
  have bd := sym_w_bounds c B w t hB hw (by omega)
  have hlt := bd.2.2.1 ht
  have hMge : w ≤ Msym c := by unfold Msym; omega
  have hLoopA := loopE_spec (w := encodeQuantumCircuit c) B symL1 symL1C (by decide) (by decide) (by decide)
    (.add (.reg symW) (.const 1)) (by decide) _ σ p hctx.clean hctx.hL1 hctx.hL1C
    (by simp [Ex.AllLe, Ex.eval]; omega) 12000 4 (by decide)
    (fun a => E (Wsym c) ((List.range (Msym c - w + 1)).flatMap fun b =>
      copyRegG (Bsym c) (symTabBase c w t + symCellOff c (w - a) (Msym c - w - b))
        (symTabBase c w (t + 1) + symCellOff c a b)))
    (by
      intro a ha
      simp only [Ex.eval] at ha
      let σa := setR (setR σ symL1 a) symL1C (w + 1 - a)
      have hca : Clean σa := (hctx.clean.setR _ (by decide) _).setR _ (by decide) _
      have hLoopB := loopE_spec (w := encodeQuantumCircuit c) B symL2 symL2C (by decide) (by decide) (by decide)
        (.add (.sub (.reg rM) (.reg symW)) (.const 1)) (by decide) _ σa p hca
        (by simp (disch := decide) only [σa, setR_other, hctx.hL2])
        (by simp (disch := decide) only [σa, setR_other, hctx.hL2C])
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σa, setR_other, hw_eq, g.2.2.2.2.1]; omega)
        11000 3 (by decide)
        (fun b => E (Wsym c) (copyRegG (Bsym c) (symTabBase c w t + symCellOff c (w - a) (Msym c - w - b))
          (symTabBase c w (t + 1) + symCellOff c a b)))
        (by
          intro b hb
          simp (disch := decide) only [Ex.eval, σa, setR_other, hw_eq, g.2.2.2.2.1] at hb
          have hEvalB : (Ex.add (.sub (.reg rM) (.reg symW)) (.const 1)).eval σa = Msym c - w + 1 := by
            simp (disch := decide) only [Ex.eval, σa, setR_other, hw_eq, g.2.2.2.2.1]
          rw [hEvalB]
          let σb := setR (setR σa symL2 b) symL2C (Msym c - w + 1 - b)
          have hcb : Clean σb := (hca.setR _ (by decide) _).setR _ (by decide) _
          have hOff1 : ((w - a) * Ssym c + (Msym c - w - b)) * Bsym c ≤ TBYTESsym c := by
            have h1 : (w - a) * Ssym c + (Msym c - w - b) ≤ CELLSsym c := by
              unfold CELLSsym
              have : (w - a + 1) * Ssym c ≤ Ssym c * Ssym c := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
              rw [Nat.succ_mul] at this; unfold Ssym at *; omega
            unfold TBYTESsym; exact Nat.mul_le_mul_right _ h1
          have hOff2 : (a * Ssym c + b) * Bsym c ≤ TBYTESsym c := by
            have h1 : a * Ssym c + b ≤ CELLSsym c := by
              unfold CELLSsym
              have : (a + 1) * Ssym c ≤ Ssym c * Ssym c := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
              rw [Nat.succ_mul] at this; unfold Ssym at *; omega
            unfold TBYTESsym; exact Nat.mul_le_mul_right _ h1
          have hcp := symEmitCopyRegEx_spec (w := encodeQuantumCircuit c) B
            (.add eTabBase (.mul (.add (.mul (.sub (.reg symW) (.reg symL1)) (.reg symS))
              (.sub (.sub (.reg rM) (.reg symW)) (.reg symL2))) (.reg cwB)))
            (.add eDstBase (.mul (.add (.mul (.reg symL1) (.reg symS)) (.reg symL2)) (.reg cwB)))
            (by decide) (by decide) (by decide) (by decide) (by decide) σb p hcb
            (by simp (disch := decide) only [σb, σa, setR_other, hctx.hA1])
            (by simp (disch := decide) only [σb, σa, setR_other, hctx.hA2])
            (by simp (disch := decide) only [σb, σa, setR_other, hctx.hQ2])
            (by simp (disch := decide) only [σb, σa, setR_other, hctx.hQ3])
            (by simp (disch := decide) only [σb, σa, setR_other, g.2.2.2.2.2.2.1]; omega)
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σb, σa, setR_other, setR_same, hw_eq, ht_eq,
                  g.2.2.2.2.1, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
                have : (w - a) * Ssym c ≤ CELLSsym c := by unfold CELLSsym; exact Nat.mul_le_mul_right _ (by unfold Ssym; omega)
                have hWb : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl
                have hTb0 : symTabBase c w t = wBase c w + t * STEPSTRIDEsym c := rfl
                have hTb1 : symTabBase c w (t + 1) = wBase c w + (t + 1) * STEPSTRIDEsym c := rfl
                have : (w - a) * Ssym c + (Msym c - w - b) ≤ CELLSsym c := by
                  unfold CELLSsym
                  have h1 : (w - a + 1) * Ssym c ≤ Ssym c * Ssym c := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
                  rw [Nat.succ_mul] at h1; unfold Ssym at *; omega
                (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σb, σa, setR_other, setR_same, hw_eq, ht_eq,
                  g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
                have : a * Ssym c ≤ CELLSsym c := by unfold CELLSsym; exact Nat.mul_le_mul_right _ (by unfold Ssym; omega)
                have hWb : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl
                have hTb0 : symTabBase c w t = wBase c w + t * STEPSTRIDEsym c := rfl
                have hTb1 : symTabBase c w (t + 1) = wBase c w + (t + 1) * STEPSTRIDEsym c := rfl
                have : a * Ssym c + b ≤ CELLSsym c := by
                  unfold CELLSsym
                  have h1 : (a + 1) * Ssym c ≤ Ssym c * Ssym c := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
                  rw [Nat.succ_mul] at h1; unfold Ssym at *; omega
                have hts := bd.2.2.2.2.2.1 ht
                (repeat (any_goals apply And.intro)); all_goals omega)
            (by simp (disch := decide) only [Ex.eval, σb, σa, setR_other, setR_same, hw_eq, ht_eq,
                  g.2.2.2.2.1, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1,
                  g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
                have h1 : symTabBase c w t = SIMBASEsym c + w * WSTRIDEsym c + t * STEPSTRIDEsym c := rfl
                have h2 : symTabBase c w (t + 1) = SIMBASEsym c + w * WSTRIDEsym c + (t + 1) * STEPSTRIDEsym c := rfl
                omega)
          refine (hcp.mono (cb_c (c' := 11000) (by decide))).out ?_
          simp (disch := decide) only [Ex.eval, σb, σa, setR_other, setR_same, hw_eq, ht_eq,
            g.2.2.2.2.1, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1,
            g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
          rfl)
      refine (hLoopB.mono (cb_c (by decide))).out ?_
      simp (disch := decide) only [Ex.eval, σa, setR_other, hw_eq, g.2.2.2.2.1]
      rw [sym_E_flatMap])
  refine (hLoopA.mono (cb_c (by decide))).out ?_
  simp only [Ex.eval, symOpStageNG]
  rw [sym_E_flatMap]

/-- Emit diagonal op (`kind = 0`: `symAllZ`, `1`: `symAllCZ`, `2`: `symAllCCZ`). -/
def symEmitDiag (kind : Nat) : Stmt NR :=
  let eIdx : Ex NR := .add (.mul (.reg symL1) (.reg symS)) (.reg symL2)
  let eSrc : Ex NR := .add eTabBase (.mul eIdx (.reg cwB))
  let eDst : Ex NR := .add eDstBase (.mul eIdx (.reg cwB))
  let eCar : Ex NR := .add eOpScr (.mul eIdx (.reg cwC))
  let doCopy := symEmitCopyRegEx eSrc eDst
  let doNeg := symEmitAddSubEx true (.const 0) eSrc eDst eCar
  let body :=
    match kind with
    | 0 => ifE (.reg symL3) doCopy (ifE (.sub (.reg symL3) (.const 1)) doNeg (ifE (.sub (.reg symL3) (.const 2)) doCopy doNeg))
    | 1 => ifE (.sub (.reg symL3) (.const 1)) doCopy doNeg
    | _ => ifE (.sub (.reg symL3) (.const 2)) doCopy doNeg
  loopE symL1 symL1C (.add (.reg symW) (.const 1))
    (loopE symL2 symL2C (.add (.sub (.reg rM) (.reg symW)) (.const 1))
      (.seq (setE symL3C (.add (.reg symL1) (.reg symL2)))
        (.seq symMod4Loop
          (.seq body (clear symL3)))))

private theorem symEmitDiag_spec {n : Nat} (c : QuantumCircuit n) (B p kind : Nat) (σ : Regs NR)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B)
    (hctx : SymCtx c σ) (hw : σ symW ≤ n) (ht : σ symT < Lsym c) :
    Runs (encodeQuantumCircuit c) (symEmitDiag kind) σ p σ p (cb B 90000 5)
      (E (Wsym c) (symOpStageNG c (σ symW) (σ symT)
        (match kind with | 0 => .symAllZ | 1 => .symAllCZ | _ => .symAllCCZ))) := by
  let w := σ symW; let t := σ symT
  have hw_eq : σ symW = w := rfl
  have ht_eq : σ symT = t := rfl
  have hLdef : Lsym c = c.gates.length := rfl
  have hMdef : Msym c = n + c.ancillas := rfl
  have g := hctx.global_eq
  have bd := sym_w_bounds c B w t hB hw (by omega)
  have hlt := bd.2.2.1 ht
  have hMge : w ≤ Msym c := by unfold Msym; omega
  have hB1 : 1 ≤ B := by omega
  let eIdx : Ex NR := .add (.mul (.reg symL1) (.reg symS)) (.reg symL2)
  let eSrc : Ex NR := .add eTabBase (.mul eIdx (.reg cwB))
  let eDst : Ex NR := .add eDstBase (.mul eIdx (.reg cwB))
  let eCar : Ex NR := .add eOpScr (.mul eIdx (.reg cwC))
  let doCopy := symEmitCopyRegEx eSrc eDst
  let doNeg := symEmitAddSubEx true (.const 0) eSrc eDst eCar
  let negFn : Nat → Nat → Bool := fun a b =>
    match kind with
    | 0 => decide ((a + b) % 2 = 1)
    | 1 => decide (2 ≤ (a + b) % 4)
    | _ => decide ((a + b) % 4 = 3)
  have hLoopA := loopE_spec (w := encodeQuantumCircuit c) B symL1 symL1C (by decide) (by decide) (by decide)
    (.add (.reg symW) (.const 1)) (by decide) _ σ p hctx.clean hctx.hL1 hctx.hL1C
    (by simp [Ex.AllLe, Ex.eval]; omega) 85000 4 (by decide)
    (fun a => E (Wsym c) ((List.range (Msym c - w + 1)).flatMap fun b =>
      symDiagCellNG c (symTabBase c w t) (symTabBase c w (t + 1)) (symOpScr c w t) (negFn a b) a b))
    (by
      intro a ha
      simp only [Ex.eval] at ha
      let σa := setR (setR σ symL1 a) symL1C (w + 1 - a)
      have hca : Clean σa := (hctx.clean.setR _ (by decide) _).setR _ (by decide) _
      have hLoopB := loopE_spec (w := encodeQuantumCircuit c) B symL2 symL2C (by decide) (by decide) (by decide)
        (.add (.sub (.reg rM) (.reg symW)) (.const 1)) (by decide) _ σa p hca
        (by simp (disch := decide) only [σa, setR_other, hctx.hL2])
        (by simp (disch := decide) only [σa, setR_other, hctx.hL2C])
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σa, setR_other, hw_eq, g.2.2.2.2.1]; omega)
        80000 3 (by decide)
        (fun b => E (Wsym c) (symDiagCellNG c (symTabBase c w t) (symTabBase c w (t + 1)) (symOpScr c w t) (negFn a b) a b))
        (by
          intro b hb
          simp (disch := decide) only [Ex.eval, σa, setR_other, hw_eq, g.2.2.2.2.1] at hb
          have hEvalB : (Ex.add (.sub (.reg rM) (.reg symW)) (.const 1)).eval σa = Msym c - w + 1 := by
            simp (disch := decide) only [Ex.eval, σa, setR_other, hw_eq, g.2.2.2.2.1]
          rw [hEvalB]
          let σb := setR (setR σa symL2 b) symL2C (Msym c - w + 1 - b)
          have hcb : Clean σb := (hca.setR _ (by decide) _).setR _ (by decide) _
          have hSet3C := setE_to (w := encodeQuantumCircuit c) B symL3C (by decide)
            (.add (.reg symL1) (.reg symL2)) (by decide) σb p hcb
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σb, σa, setR_other, setR_same]; omega)
            (by simp (disch := decide) only [σb, σa, setR_other, hctx.hL3C])
            (a + b) (by simp (disch := decide) only [Ex.eval, σb, σa, setR_other, setR_same]) (by decide)
          let σc := setR σb symL3C (a + b)
          have hMod := symMod4Loop_spec (w := encodeQuantumCircuit c) σc p
            (by simp (disch := decide) only [σc, σb, σa, setR_other, hctx.hL3])
          have hσc3C : σc symL3C = a + b := by simp [σc, setR_same]
          rw [hσc3C] at hMod
          have hσd_eq : setR (setR σc symL3C 0) symL3 ((a + b) % 4) = setR σb symL3 ((a + b) % 4) := by
            rw [show setR σc symL3C 0 = σb from by
              rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σb, σa, setR_other, hctx.hL3C])]]
          rw [hσd_eq] at hMod
          let σd := setR σb symL3 ((a + b) % 4)
          have hcd : Clean σd := hcb.setR _ (by decide) _
          have hIdx_le : a * Ssym c + b ≤ CELLSsym c := by
            unfold CELLSsym
            have h1 : (a + 1) * Ssym c ≤ Ssym c * Ssym c := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
            rw [Nat.succ_mul] at h1; unfold Ssym at *; omega
          have hOffB : (a * Ssym c + b) * Bsym c ≤ TBYTESsym c := by
            unfold TBYTESsym; exact Nat.mul_le_mul_right _ hIdx_le
          have hOffC : (a * Ssym c + b) * Csym c ≤ KSCRsym c := by
            have h1 : (a * Ssym c + b) * Csym c ≤ CELLSsym c * Csym c := Nat.mul_le_mul_right _ hIdx_le
            have h2 : CELLSsym c * Csym c ≤ Ssym c * (CELLSsym c * Csym c) :=
              Nat.le_mul_of_pos_left _ (by unfold Ssym; omega)
            have h3 : Ssym c * (CELLSsym c * Csym c) ≤ KSCRsym c := by
              unfold KSCRsym KRAWSTRIDE CELLSsym Csym; simp only [Nat.mul_assoc]; omega
            omega
          have hCopy : Runs (encodeQuantumCircuit c) doCopy σd p σd p (cb B 10000 3)
              (E (Wsym c) (copyRegG (Bsym c) (symTabBase c w t + symCellOff c a b)
                (symTabBase c w (t + 1) + symCellOff c a b))) := by
            have hcp := symEmitCopyRegEx_spec (w := encodeQuantumCircuit c) B eSrc eDst
              (by decide) (by decide) (by decide) (by decide) (by decide) σd p hcd
              (by simp (disch := decide) only [σd, σb, σa, setR_other, hctx.hA1])
              (by simp (disch := decide) only [σd, σb, σa, setR_other, hctx.hA2])
              (by simp (disch := decide) only [σd, σb, σa, setR_other, hctx.hQ2])
              (by simp (disch := decide) only [σd, σb, σa, setR_other, hctx.hQ3])
              (by simp (disch := decide) only [σd, σb, σa, setR_other, g.2.2.2.2.2.2.1]; omega)
              (by simp (disch := decide) only [eSrc, eIdx, Ex.AllLe, Ex.eval, σd, σb, σa, setR_other, setR_same, hw_eq, ht_eq,
                    g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
                  have : a * Ssym c ≤ CELLSsym c := by unfold CELLSsym; exact Nat.mul_le_mul_right _ (by unfold Ssym; omega)
                  have hWb : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl
                  have hTb0 : symTabBase c w t = wBase c w + t * STEPSTRIDEsym c := rfl
                  have hTb1 : symTabBase c w (t + 1) = wBase c w + (t + 1) * STEPSTRIDEsym c := rfl
                  have hScr0 : symOpScr c w t = symTabBase c w t + TBYTESsym c := rfl
                  (repeat (any_goals apply And.intro)); all_goals omega)
              (by simp (disch := decide) only [eDst, eIdx, Ex.AllLe, Ex.eval, σd, σb, σa, setR_other, setR_same, hw_eq, ht_eq,
                    g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
                  have : a * Ssym c ≤ CELLSsym c := by unfold CELLSsym; exact Nat.mul_le_mul_right _ (by unfold Ssym; omega)
                  have hWb : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl
                  have hTb0 : symTabBase c w t = wBase c w + t * STEPSTRIDEsym c := rfl
                  have hTb1 : symTabBase c w (t + 1) = wBase c w + (t + 1) * STEPSTRIDEsym c := rfl
                  have hScr0 : symOpScr c w t = symTabBase c w t + TBYTESsym c := rfl
                  have hts := bd.2.2.2.2.2.1 ht
                  (repeat (any_goals apply And.intro)); all_goals omega)
              (by simp (disch := decide) only [eSrc, eDst, eIdx, Ex.eval, σd, σb, σa, setR_other, setR_same, hw_eq, ht_eq,
                    g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
                  have h1 : symTabBase c w t = SIMBASEsym c + w * WSTRIDEsym c + t * STEPSTRIDEsym c := rfl
                  have h2 : symTabBase c w (t + 1) = SIMBASEsym c + w * WSTRIDEsym c + (t + 1) * STEPSTRIDEsym c := rfl
                  omega)
            refine hcp.out ?_
            simp (disch := decide) only [eSrc, eDst, eIdx, Ex.eval, σd, σb, σa, setR_other, setR_same, hw_eq, ht_eq,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
            rfl
          have hNeg : Runs (encodeQuantumCircuit c) doNeg σd p σd p (cb B 70000 3)
              (E (Wsym c) (addSubG (Bsym c) true 0 (symTabBase c w t + symCellOff c a b)
                (symTabBase c w (t + 1) + symCellOff c a b) (symOpScr c w t + (a * Ssym c + b) * Csym c))) := by
            have ha := symEmitAddSubEx_spec (w := encodeQuantumCircuit c) B true (.const 0) eSrc eDst eCar
              (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) σd p hcd
              (by simp (disch := decide) only [σd, σb, σa, setR_other, hctx.hA1])
              (by simp (disch := decide) only [σd, σb, σa, setR_other, hctx.hA2])
              (by simp (disch := decide) only [σd, σb, σa, setR_other, hctx.hA3])
              (by simp (disch := decide) only [σd, σb, σa, setR_other, hctx.hA4])
              (by simp (disch := decide) only [σd, σb, σa, setR_other, hctx.hQ1])
              (by simp (disch := decide) only [σd, σb, σa, setR_other, hctx.hQ2])
              (by simp (disch := decide) only [σd, σb, σa, setR_other, hctx.hQ3])
              (by simp (disch := decide) only [σd, σb, σa, setR_other, hctx.hQ4])
              hB1 (by simp (disch := decide) only [σd, σb, σa, setR_other, g.2.2.2.2.2.2.1]; omega)
              (by simp [Ex.AllLe])
              (by simp (disch := decide) only [eSrc, eIdx, Ex.AllLe, Ex.eval, σd, σb, σa, setR_other, setR_same, hw_eq, ht_eq,
                    g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
                  have : a * Ssym c ≤ CELLSsym c := by unfold CELLSsym; exact Nat.mul_le_mul_right _ (by unfold Ssym; omega)
                  have hWb : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl
                  have hTb0 : symTabBase c w t = wBase c w + t * STEPSTRIDEsym c := rfl
                  have hTb1 : symTabBase c w (t + 1) = wBase c w + (t + 1) * STEPSTRIDEsym c := rfl
                  have hScr0 : symOpScr c w t = symTabBase c w t + TBYTESsym c := rfl
                  (repeat (any_goals apply And.intro)); all_goals omega)
              (by simp (disch := decide) only [eDst, eIdx, Ex.AllLe, Ex.eval, σd, σb, σa, setR_other, setR_same, hw_eq, ht_eq,
                    g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
                  have : a * Ssym c ≤ CELLSsym c := by unfold CELLSsym; exact Nat.mul_le_mul_right _ (by unfold Ssym; omega)
                  have hWb : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl
                  have hTb0 : symTabBase c w t = wBase c w + t * STEPSTRIDEsym c := rfl
                  have hTb1 : symTabBase c w (t + 1) = wBase c w + (t + 1) * STEPSTRIDEsym c := rfl
                  have hScr0 : symOpScr c w t = symTabBase c w t + TBYTESsym c := rfl
                  have hts := bd.2.2.2.2.2.1 ht
                  (repeat (any_goals apply And.intro)); all_goals omega)
              (by simp (disch := decide) only [eCar, eIdx, Ex.AllLe, Ex.eval, σd, σb, σa, setR_other, setR_same, hw_eq, ht_eq,
                    g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1,
                    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
                  have : a * Ssym c ≤ CELLSsym c := by unfold CELLSsym; exact Nat.mul_le_mul_right _ (by unfold Ssym; omega)
                  have hWb : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl
                  have hTb0 : symTabBase c w t = wBase c w + t * STEPSTRIDEsym c := rfl
                  have hTb1 : symTabBase c w (t + 1) = wBase c w + (t + 1) * STEPSTRIDEsym c := rfl
                  have hScr0 : symOpScr c w t = symTabBase c w t + TBYTESsym c := rfl
                  (repeat (any_goals apply And.intro)); all_goals omega)
              (by simp (disch := decide) only [eSrc, eDst, eCar, eIdx, Ex.eval, σd, σb, σa, setR_other, setR_same, hw_eq, ht_eq,
                    g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1,
                    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
                  have h1 : symTabBase c w t = SIMBASEsym c + w * WSTRIDEsym c + t * STEPSTRIDEsym c := rfl
                  have h2 : symTabBase c w (t + 1) = SIMBASEsym c + w * WSTRIDEsym c + (t + 1) * STEPSTRIDEsym c := rfl
                  have h3 : symOpScr c w t = symTabBase c w t + TBYTESsym c := rfl
                  omega)
            refine ha.out ?_
            simp (disch := decide) only [eSrc, eDst, eCar, eIdx, Ex.eval, σd, σb, σa, setR_other, setR_same, hw_eq, ht_eq,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
            rfl
          have hBody : Runs (encodeQuantumCircuit c)
              (match kind with
              | 0 => ifE (.reg symL3) doCopy (ifE (.sub (.reg symL3) (.const 1)) doNeg (ifE (.sub (.reg symL3) (.const 2)) doCopy doNeg))
              | 1 => ifE (.sub (.reg symL3) (.const 1)) doCopy doNeg
              | _ => ifE (.sub (.reg symL3) (.const 2)) doCopy doNeg)
              σd p σd p (cb B 75000 3)
              (E (Wsym c) (symDiagCellNG c (symTabBase c w t) (symTabBase c w (t + 1)) (symOpScr c w t) (negFn a b) a b)) := by
            have hlin3 : 6 * B + 6 ≤ cb B 12 3 :=
              Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
            have hcc3 : ∀ e : Ex NR, e.cc ≤ 100 → e.dd ≤ 2 → cb B e.cc e.dd ≤ cb B 100 3 := fun e hc hd =>
              Nat.le_trans (cb_c hc) (cb_d (by omega))
            have hm4 : (a + b) % 4 < 4 := Nat.mod_lt _ (by decide)
            have hσd3 : σd symL3 = (a + b) % 4 := by simp [σd, setR_same]
            dsimp only [negFn]; match kind with
            | 0 =>
              have hIf := ifE_spec (w := encodeQuantumCircuit c) B (.reg symL3) doCopy
                (ifE (.sub (.reg symL3) (.const 1)) doNeg (ifE (.sub (.reg symL3) (.const 2)) doCopy doNeg))
                σd σd p p (cb B 73000 3)
                (E (Wsym c) (symDiagCellNG c (symTabBase c w t) (symTabBase c w (t + 1)) (symOpScr c w t) (decide ((a + b) % 2 = 1)) a b))
                (hcd rCF (by decide)) (fun r hr => hcd r (sym_tmps_sub_scratch r hr))
                (by decide) (by decide) (by simp [Ex.AllLe, hσd3]; omega)
                (fun h0 => by
                  simp [Ex.eval, hσd3] at h0
                  have : (a + b) % 2 = 0 := by omega
                  simp [symDiagCellNG, this]; exact hCopy.mono (cb_c (by decide)))
                (fun hnz0 => by
                  simp [Ex.eval, hσd3] at hnz0
                  have hIf1 := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg symL3) (.const 1)) doNeg
                    (ifE (.sub (.reg symL3) (.const 2)) doCopy doNeg)
                    σd σd p p (cb B 72000 3)
                    (E (Wsym c) (symDiagCellNG c (symTabBase c w t) (symTabBase c w (t + 1)) (symOpScr c w t) (decide ((a + b) % 2 = 1)) a b))
                    (hcd rCF (by decide)) (fun r hr => hcd r (sym_tmps_sub_scratch r hr))
                    (by decide) (by decide) (by simp [Ex.AllLe, hσd3]; omega)
                    (fun h1 => by
                      simp [Ex.eval, hσd3] at h1
                      have : (a + b) % 2 = 1 := by omega
                      simp [symDiagCellNG, this]; exact hNeg.mono (cb_c (by decide)))
                    (fun hnz1 => by
                      simp [Ex.eval, hσd3] at hnz1
                      have hIf2 := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg symL3) (.const 2)) doCopy doNeg
                        σd σd p p (cb B 71000 3)
                        (E (Wsym c) (symDiagCellNG c (symTabBase c w t) (symTabBase c w (t + 1)) (symOpScr c w t) (decide ((a + b) % 2 = 1)) a b))
                        (hcd rCF (by decide)) (fun r hr => hcd r (sym_tmps_sub_scratch r hr))
                        (by decide) (by decide) (by simp [Ex.AllLe, hσd3]; omega)
                        (fun h2 => by
                          simp [Ex.eval, hσd3] at h2
                          have : (a + b) % 2 = 0 := by omega
                          simp [symDiagCellNG, this]; exact hCopy.mono (cb_c (by decide)))
                        (fun hnz2 => by
                          simp [Ex.eval, hσd3] at hnz2
                          have : (a + b) % 2 = 1 := by omega
                          simp [symDiagCellNG, this]; exact hNeg.mono (cb_c (by decide)))
                      have d1 := hcc3 (.sub (.reg symL3) (.const 2)) (by decide) (by decide)
                      refine hIf2.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin3 (Nat.le_refl _))) (by simp only [cb]; omega)))
                  have d1 := hcc3 (.sub (.reg symL3) (.const 1)) (by decide) (by decide)
                  refine hIf1.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin3 (Nat.le_refl _))) (by simp only [cb]; omega)))
              have d1 := hcc3 (.reg symL3) (by decide) (by decide)
              exact hIf.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin3 (Nat.le_refl _))) (by show cb B 100 3 + (cb B 12 3 + cb B 73000 3) ≤ cb B 75000 3; simp only [cb]; omega))
            | 1 =>
              have hIf := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg symL3) (.const 1)) doCopy doNeg
                σd σd p p (cb B 71000 3)
                (E (Wsym c) (symDiagCellNG c (symTabBase c w t) (symTabBase c w (t + 1)) (symOpScr c w t) (decide (2 ≤ (a + b) % 4)) a b))
                (hcd rCF (by decide)) (fun r hr => hcd r (sym_tmps_sub_scratch r hr))
                (by decide) (by decide) (by simp [Ex.AllLe, hσd3]; omega)
                (fun h1 => by
                  simp [Ex.eval, hσd3] at h1
                  have : ¬ 2 ≤ (a + b) % 4 := by omega
                  simp [symDiagCellNG, this]; exact hCopy.mono (cb_c (by decide)))
                (fun hnz1 => by
                  simp [Ex.eval, hσd3] at hnz1
                  have : 2 ≤ (a + b) % 4 := by omega
                  simp [symDiagCellNG, this]; exact hNeg.mono (cb_c (by decide)))
              have d1 := hcc3 (.sub (.reg symL3) (.const 1)) (by decide) (by decide)
              exact hIf.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin3 (Nat.le_refl _))) (by show cb B 100 3 + (cb B 12 3 + cb B 71000 3) ≤ cb B 75000 3; simp only [cb]; omega))
            | k + 2 =>
              have hIf := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg symL3) (.const 2)) doCopy doNeg
                σd σd p p (cb B 71000 3)
                (E (Wsym c) (symDiagCellNG c (symTabBase c w t) (symTabBase c w (t + 1)) (symOpScr c w t) (decide ((a + b) % 4 = 3)) a b))
                (hcd rCF (by decide)) (fun r hr => hcd r (sym_tmps_sub_scratch r hr))
                (by decide) (by decide) (by simp [Ex.AllLe, hσd3]; omega)
                (fun h2 => by
                  simp [Ex.eval, hσd3] at h2
                  have : (a + b) % 4 ≠ 3 := by omega
                  simp [symDiagCellNG, this]; exact hCopy.mono (cb_c (by decide)))
                (fun hnz2 => by
                  simp [Ex.eval, hσd3] at hnz2
                  have : (a + b) % 4 = 3 := by omega
                  simp [symDiagCellNG, this]; exact hNeg.mono (cb_c (by decide)))
              have d1 := hcc3 (.sub (.reg symL3) (.const 2)) (by decide) (by decide)
              exact hIf.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin3 (Nat.le_refl _))) (by show cb B 100 3 + (cb B 12 3 + cb B 71000 3) ≤ cb B 75000 3; simp only [cb]; omega))
          have hClr := clear_spec (w := encodeQuantumCircuit c) symL3 σd p
          have hfin : setR σd symL3 0 = σb := by
            rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σb, σa, setR_other, hctx.hL3])]
          rw [hfin] at hClr
          have hσd3' : σd symL3 = (a + b) % 4 := by simp [σd, setR_same]
          refine ((hSet3C.seq (hMod.seq (hBody.seq hClr))).mono ?_).out (by simp)
          rw [hσd3']
          have d1 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
          have d2 : 8 * (a + b) + 30 ≤ cb B 40 3 := by
            have : a + b ≤ B := by omega
            have hlin := cb_lin (B := B) 8 30 this
            exact Nat.le_trans hlin (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have d3 : 6 * ((a + b) % 4) + 2 ≤ cb B 30 3 := by
            have := one_le_pw B 3; unfold cb; omega
          unfold cb at *; omega)
      refine (hLoopB.mono (cb_c (by decide))).out ?_
      simp (disch := decide) only [Ex.eval, σa, setR_other, hw_eq, g.2.2.2.2.1]
      rw [sym_E_flatMap])
  refine (hLoopA.mono (cb_c (by decide))).out ?_
  rw [hw_eq, ht_eq]
  cases kind with
  | zero => simp only [Ex.eval, symOpStageNG, negFn]; rw [sym_E_flatMap]
  | succ k => cases k with
    | zero => simp only [Ex.eval, symOpStageNG, negFn]; rw [sym_E_flatMap]
    | succ k => simp only [Ex.eval, symOpStageNG, negFn]; rw [sym_E_flatMap]

/-- Helper: set `rDst` using `eKSCR` preloaded into `symL2` (which is cleared back to 0). -/
private def symSetWithKSCR (rDst : Rg) (e : Ex NR) : Stmt NR :=
  .seq (setE symL2 eKSCR) (.seq (setE rDst e) (clear symL2))

private theorem symSetWithKSCR_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (rDst : Rg) (hrDst : rDst ∉ scratch) (hrDstL2 : rDst ≠ symL2) (e : Ex NR)
    (hg : Good e) (hcc : e.cc + 20 ≤ 600 ∧ e.dd ≤ 2) (σ : Regs NR) (hc : Clean σ)
    (hG : ∀ r : Rg, r.val ≤ 19 → σ r = SYMG c r)
    (hL2 : σ symL2 = 0) (hDst : σ rDst = 0)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B)
    (ha : e.AllLe (setR σ symL2 (KSCRsym c)) B)
    (v : Nat) (hv : e.eval (setR σ symL2 (KSCRsym c)) = v) :
    Runs (encodeQuantumCircuit c) (symSetWithKSCR rDst e) σ p (setR σ rDst v) p (cb B 1300 2) [] := by
  have lb := sym_layout_bounds c
  have hKSCR_eq : (Ssym c + 1) * TBYTESsym c + Ssym c * (CELLSsym c * Csym c) = KSCRsym c := by
    unfold KSCRsym KRAWSTRIDE TBYTESsym CELLSsym Csym; simp only [Nat.mul_assoc]
  have hKSCR_part1 : (Ssym c + 1) * TBYTESsym c ≤ KSCRsym c := by omega
  have hKSCR_part2 : Ssym c * (CELLSsym c * Csym c) ≤ KSCRsym c := by omega
  have hCL_C : CELLSsym c * Csym c ≤ KSCRsym c := by
    have : 1 * (CELLSsym c * Csym c) ≤ Ssym c * (CELLSsym c * Csym c) := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
    omega
  have hS : σ symS = Ssym c := hG symS (by decide)
  have hTB : σ cwTBYTES = TBYTESsym c := hG cwTBYTES (by decide)
  have hCL : σ cwCELLS = CELLSsym c := hG cwCELLS (by decide)
  have hC : σ cwC = Csym c := hG cwC (by decide)
  have hs1 := setE_to (w := encodeQuantumCircuit c) B symL2 (by decide) eKSCR (by decide) σ p hc
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, hS, hTB, hCL, hC, hKSCR_eq]
        (repeat (any_goals apply And.intro)); all_goals omega)
    hL2 (KSCRsym c)
    (by simp (disch := decide) only [Ex.eval, hS, hTB, hCL, hC, hKSCR_eq]) (by decide)
  let σ1 := setR σ symL2 (KSCRsym c)
  have hc1 : Clean σ1 := hc.setR _ (by decide) _
  have hs2 := setE_to (w := encodeQuantumCircuit c) B rDst hrDst e hg σ1 p hc1 ha
    (by simp only [σ1, setR_other _ _ hrDstL2, hDst]) v hv hcc
  let σ2 := setR σ1 rDst v
  have hcl := clear_spec (w := encodeQuantumCircuit c) symL2 σ2 p
  have hfin : setR σ2 symL2 0 = setR σ rDst v := by
    funext r
    by_cases h1 : r = symL2
    · subst h1; simp [setR_same, setR_other _ _ (Ne.symm hrDstL2), hL2]
    · by_cases h2 : r = rDst
      · subst h2; simp [σ2, setR_other _ _ h1, setR_same]
      · simp [σ2, σ1, setR_other _ _ h1, setR_other _ _ h2]
  rw [hfin] at hcl
  have hσ2L2 : σ2 symL2 = KSCRsym c := by simp [σ2, σ1, setR_other _ _ (Ne.symm hrDstL2), setR_same]
  refine ((hs1.seq (hs2.seq hcl)).mono ?_).out (by simp)
  rw [hσ2L2]
  have hlin : 6 * KSCRsym c + 2 ≤ cb B 8 2 := Nat.le_trans (cb_lin 6 2 (by omega)) (cb_d (by decide))
  simp only [cb] at hlin ⊢; omega

/-- Emit `symOpStageNG c w t .symAllH` (Pass A along `a`, Pass B along `b`).
    Assumes `rG1 = 0, rG2 = 0`. -/
private def symEmitAllH_passA : Stmt NR :=
  let eScrA_b : Ex NR := .add eOpScr (.mul (.reg symL2) (.reg symL1))
  let eSrcA_b : Ex NR := .add eTabBase (.mul (.reg symL1) (.reg cwB))
  let eMidA_b : Ex NR := .add (.add eOpScr (.mul (.reg symL2) (.reg symS))) (.mul (.reg symL1) (.reg cwB))
  loopE symL1 symL1C (.add (.sub (.reg rM) (.reg symW)) (.const 1))
    (.seq (symSetWithKSCR rG1 eScrA_b)
      (.seq (setE rG2 eSrcA_b)
        (.seq (symKrawInit (.reg symW) true)
          (.seq (clear rG2)
            (.seq (symKrawSteps (.reg symW))
              (.seq (symSetWithKSCR rG2 eMidA_b)
                (.seq (symKrawOut (.reg symW) true)
                  (.seq (clear rG2) (clear rG1)))))))))

private def symEmitAllH_passB : Stmt NR :=
  let eScrB_a : Ex NR := .add (.add eOpScr (.reg cwTBYTES)) (.mul (.reg symL2) (.add (.reg symS) (.reg symL1)))
  let eMidB_a : Ex NR := .add (.add eOpScr (.mul (.reg symL2) (.reg symS))) (.mul (.mul (.reg symL1) (.reg symS)) (.reg cwB))
  let eDstB_a : Ex NR := .add eDstBase (.mul (.mul (.reg symL1) (.reg symS)) (.reg cwB))
  loopE symL1 symL1C (.add (.reg symW) (.const 1))
    (.seq (symSetWithKSCR rG1 eScrB_a)
      (.seq (symSetWithKSCR rG2 eMidB_a)
        (.seq (symKrawInit (.sub (.reg rM) (.reg symW)) false)
          (.seq (clear rG2)
            (.seq (symKrawSteps (.sub (.reg rM) (.reg symW)))
              (.seq (setE rG2 eDstB_a)
                (.seq (symKrawOut (.sub (.reg rM) (.reg symW)) false)
                  (.seq (clear rG2) (clear rG1)))))))))

def symEmitAllH : Stmt NR := .seq symEmitAllH_passA symEmitAllH_passB

private theorem symEmitAllH_passA_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat) (σ : Regs NR)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B)
    (hctx : SymCtx c σ) (hw : σ symW ≤ n) (ht : σ symT < Lsym c)
    (hG1 : σ rG1 = 0) (hG2 : σ rG2 = 0) :
    Runs (encodeQuantumCircuit c) symEmitAllH_passA σ p σ p (cb B 175000 7)
      (E (Wsym c) ((List.range (Msym c - σ symW + 1)).flatMap fun b =>
        kraw1DNG (Ssym c) (Bsym c) (σ symW)
          (symTabBase c (σ symW) (σ symT) + b * Bsym c) (Ssym c * Bsym c)
          (symOpScr c (σ symW) (σ symT) + Ssym c * KSCRsym c + b * Bsym c) (Ssym c * Bsym c)
          (symOpScr c (σ symW) (σ symT) + b * KSCRsym c))) := by
  let w := σ symW; let t := σ symT
  have hw_eq : σ symW = w := rfl
  have ht_eq : σ symT = t := rfl
  have hLdef : Lsym c = c.gates.length := rfl
  have hMdef : Msym c = n + c.ancillas := rfl
  have g := hctx.global_eq
  have bd := sym_w_bounds c B w t hB hw (by omega)
  have hlt := bd.2.2.1 ht
  have hMge : w ≤ Msym c := by unfold Msym; omega
  have hB1 : 1 ≤ B := by omega
  have hBw1 : 1 ≤ Bsym c := by unfold Bsym; omega
  have hS_KSCR : Ssym c * KSCRsym c ≤ OPSCRsym c := by
    unfold OPSCRsym
    have : 1 * (Ssym c * KSCRsym c) ≤ 2 * (Ssym c * KSCRsym c) := Nat.mul_le_mul_right _ (by decide)
    simp only [Nat.mul_assoc] at this ⊢; omega
  have hMid_le : symOpScr c w t + Ssym c * KSCRsym c + TBYTESsym c ≤ OUTsym c := by
    have hOp : OPSCRsym c = 2 * Ssym c * KSCRsym c + TBYTESsym c := rfl
    have : Ssym c * KSCRsym c ≤ 2 * Ssym c * KSCRsym c := by
      have h1 : 1 * (Ssym c * KSCRsym c) ≤ 2 * (Ssym c * KSCRsym c) := Nat.mul_le_mul_right _ (by decide)
      simp only [Nat.mul_assoc] at h1 ⊢; omega
    omega
  have hWb : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl
  have hTb0 : symTabBase c w t = wBase c w + t * STEPSTRIDEsym c := rfl
  have hTb1 : symTabBase c w (t + 1) = wBase c w + (t + 1) * STEPSTRIDEsym c := rfl
  have hScr0 : symOpScr c w t = symTabBase c w t + TBYTESsym c := rfl
  -- Pass A
  let eScrA_b : Ex NR := .add eOpScr (.mul (.reg symL2) (.reg symL1))
  let eSrcA_b : Ex NR := .add eTabBase (.mul (.reg symL1) (.reg cwB))
  let eMidA_b : Ex NR := .add (.add eOpScr (.mul (.reg symL2) (.reg symS))) (.mul (.reg symL1) (.reg cwB))
  have hPassA := loopE_spec (w := encodeQuantumCircuit c) B symL1 symL1C (by decide) (by decide) (by decide)
    (.add (.sub (.reg rM) (.reg symW)) (.const 1)) (by decide) _ σ p hctx.clean hctx.hL1 hctx.hL1C
    (by simp [Ex.AllLe, Ex.eval, g.2.2.2.2.1]; omega) 170000 6 (by decide)
    (fun b => E (Wsym c) (kraw1DNG (Ssym c) (Bsym c) w
      (symTabBase c w t + b * Bsym c) (Ssym c * Bsym c)
      (symOpScr c w t + Ssym c * KSCRsym c + b * Bsym c) (Ssym c * Bsym c)
      (symOpScr c w t + b * KSCRsym c)))
    (by
      intro b hb
      have hEvalB : (Ex.add (.sub (.reg rM) (.reg symW)) (.const 1)).eval σ = Msym c - w + 1 := by
        simp (disch := decide) only [Ex.eval, hw_eq, g.2.2.2.2.1]
      rw [hEvalB] at hb ⊢
      let σb := setR (setR σ symL1 b) symL1C (Msym c - w + 1 - b)
      have hcb : Clean σb := (hctx.clean.setR _ (by decide) _).setR _ (by decide) _
      have hGb : ∀ r : Rg, r.val ≤ 19 → σb r = SYMG c r := fun r hr => by
        simp only [σb, setR_other _ _ (show r ≠ symL1C by intro e; subst e; revert hr; decide),
          setR_other _ _ (show r ≠ symL1 by intro e; subst e; revert hr; decide), hctx.hG r hr]
      have hbK : b * KSCRsym c ≤ Ssym c * KSCRsym c := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
      have hbB : b * Bsym c ≤ TBYTESsym c := by
        unfold TBYTESsym CELLSsym
        have : b ≤ Ssym c * Ssym c := by
          have : Ssym c ≤ Ssym c * Ssym c := Nat.le_mul_of_pos_right _ (by unfold Ssym; omega)
          unfold Ssym at *; omega
        exact Nat.mul_le_mul_right _ this
      have hs1 := symSetWithKSCR_spec c B p rG1 (by decide) (by decide) eScrA_b (by decide) (by decide) σb hcb hGb
        (by simp (disch := decide) only [σb, setR_other, hctx.hL2])
        (by simp (disch := decide) only [σb, setR_other, hG1]) hB
        (by simp (disch := decide) only [eScrA_b, Ex.AllLe, Ex.eval, σb, setR_other, setR_same, hw_eq, ht_eq,
              g.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
            rw [Nat.mul_comm (KSCRsym c) b]
            (repeat (any_goals apply And.intro)); all_goals omega)
        (symOpScr c w t + b * KSCRsym c)
        (by simp (disch := decide) only [eScrA_b, Ex.eval, σb, setR_other, setR_same, hw_eq, ht_eq,
              g.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
            rw [Nat.mul_comm (KSCRsym c) b]; rfl)
      let σ1 := setR σb rG1 (symOpScr c w t + b * KSCRsym c)
      have hc1 : Clean σ1 := hcb.setR _ (by decide) _
      have hG1' : ∀ r : Rg, r.val ≤ 19 → σ1 r = SYMG c r := fun r hr => by
        simp only [σ1, setR_other _ _ (show r ≠ rG1 by intro e; subst e; revert hr; decide), hGb r hr]
      have hs2 := setE_to (w := encodeQuantumCircuit c) B rG2 (by decide) eSrcA_b (by decide) σ1 p hc1
        (by simp (disch := decide) only [eSrcA_b, Ex.AllLe, Ex.eval, σ1, σb, setR_other, setR_same, hw_eq, ht_eq,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
            (repeat (any_goals apply And.intro)); all_goals omega)
        (by simp (disch := decide) only [σ1, σb, setR_other, hG2])
        (symTabBase c w t + b * Bsym c)
        (by simp (disch := decide) only [eSrcA_b, Ex.eval, σ1, σb, setR_other, setR_same, hw_eq, ht_eq,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl) (by decide)
      let σ2 := setR σ1 rG2 (symTabBase c w t + b * Bsym c)
      have hc2 : Clean σ2 := hc1.setR _ (by decide) _
      have hKi := symKrawInit_spec (w := encodeQuantumCircuit c) B (.reg symW) true (by decide) (by decide) σ2 p hc2
        (by simp (disch := decide) only [σ2, σ1, σb, setR_other, hctx.hL2])
        (by simp (disch := decide) only [σ2, σ1, σb, setR_other, hctx.hL2C])
        (by simp (disch := decide) only [σ2, σ1, σb, setR_other, hctx.hL3])
        (by simp (disch := decide) only [σ2, σ1, σb, setR_other, hctx.hA1])
        (by simp (disch := decide) only [σ2, σ1, σb, setR_other, hctx.hA2])
        (by simp (disch := decide) only [σ2, σ1, σb, setR_other, hctx.hQ2])
        (by simp (disch := decide) only [σ2, σ1, σb, setR_other, hctx.hQ3])
        (by simp (disch := decide) only [Ex.AllLe, σ2, σ1, σb, setR_other, hw_eq]; omega)
        (by simp (disch := decide) only [Ex.eval, σ2, σ1, σb, setR_other, hw_eq, g.2.2.2.2.2.2.2.2.1]; unfold Ssym; omega)
        (by simp (disch := decide) only [σ2, σ1, σb, setR_other, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1]; rfl)
        (by simp (disch := decide) only [σ2, σ1, σb, setR_other, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1]; rfl)
        (by simp (disch := decide) only [σ2, σ1, σb, setR_other, setR_same,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
      have hcl2a := clear_spec (w := encodeQuantumCircuit c) rG2 σ2 p
      have hσ2_cl : setR σ2 rG2 0 = σ1 := by
        rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σ1, σb, setR_other, hG2])]
      rw [hσ2_cl] at hcl2a
      have hKs := symKrawSteps_spec (w := encodeQuantumCircuit c) B (.reg symW) (by decide) (by decide) (by decide) σ1 p hc1
        (by simp (disch := decide) only [σ1, σb, setR_other, hG2])
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hL2])
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hL2C])
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hL3])
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hL3C])
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hL4])
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hL4C])
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hA1])
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hA2])
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hA3])
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hA4])
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hQ1])
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hQ2])
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hQ3])
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hQ4])
        hB1 (by simp (disch := decide) only [Ex.AllLe, σ1, σb, setR_other, hw_eq]; omega)
        (by simp (disch := decide) only [Ex.eval, σ1, σb, setR_other, hw_eq, g.2.2.2.2.2.2.2.2.1]; unfold Ssym; omega)
        (by simp (disch := decide) only [σ1, σb, setR_other, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1]; rfl)
        (by simp (disch := decide) only [σ1, σb, setR_other, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1]; rfl)
        (by simp (disch := decide) only [σ1, σb, setR_other, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1]; rfl)
        (by simp (disch := decide) only [σ1, σb, setR_other, setR_same,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            have : KRAWSTRIDE (Ssym c) (Bsym c) = KSCRsym c := rfl; have : OPSCRsym c = 2 * Ssym c * KSCRsym c + TBYTESsym c := rfl; omega)
      have hs3 := symSetWithKSCR_spec c B p rG2 (by decide) (by decide) eMidA_b (by decide) (by decide) σ1 hc1 hG1'
        (by simp (disch := decide) only [σ1, σb, setR_other, hctx.hL2])
        (by simp (disch := decide) only [σ1, σb, setR_other, hG2]) hB
        (by simp (disch := decide) only [eMidA_b, Ex.AllLe, Ex.eval, σ1, σb, setR_other, setR_same, hw_eq, ht_eq,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
            rw [Nat.mul_comm (KSCRsym c) (Ssym c)]
            (repeat (any_goals apply And.intro)); all_goals omega)
        (symOpScr c w t + Ssym c * KSCRsym c + b * Bsym c)
        (by simp (disch := decide) only [eMidA_b, Ex.eval, σ1, σb, setR_other, setR_same, hw_eq, ht_eq,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
            rw [Nat.mul_comm (KSCRsym c) (Ssym c)]; rfl)
      let σ3 := setR σ1 rG2 (symOpScr c w t + Ssym c * KSCRsym c + b * Bsym c)
      have hc3 : Clean σ3 := hc1.setR _ (by decide) _
      have hKo := symKrawOut_spec (w := encodeQuantumCircuit c) B (.reg symW) true (by decide) (by decide) (by decide) σ3 p hc3
        (by simp (disch := decide) only [σ3, σ1, σb, setR_other, hctx.hL2])
        (by simp (disch := decide) only [σ3, σ1, σb, setR_other, hctx.hL2C])
        (by simp (disch := decide) only [σ3, σ1, σb, setR_other, hctx.hL3])
        (by simp (disch := decide) only [σ3, σ1, σb, setR_other, hctx.hL4])
        (by simp (disch := decide) only [σ3, σ1, σb, setR_other, hctx.hA1])
        (by simp (disch := decide) only [σ3, σ1, σb, setR_other, hctx.hA2])
        (by simp (disch := decide) only [σ3, σ1, σb, setR_other, hctx.hQ2])
        (by simp (disch := decide) only [σ3, σ1, σb, setR_other, hctx.hQ3])
        (by simp (disch := decide) only [Ex.AllLe, σ3, σ1, σb, setR_other, hw_eq]; omega)
        (by simp (disch := decide) only [Ex.eval, σ3, σ1, σb, setR_other, hw_eq, g.2.2.2.2.2.2.2.2.1]; unfold Ssym; omega)
        (by simp (disch := decide) only [σ3, σ1, σb, setR_other, g.2.2.2.2.2.2.1]; exact hBw1)
        (by simp (disch := decide) only [σ3, σ1, σb, setR_other, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1]; rfl)
        (by simp (disch := decide) only [σ3, σ1, σb, setR_other, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1]; rfl)
        (by simp (disch := decide) only [σ3, σ1, σb, setR_other, setR_same,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            have : KRAWSTRIDE (Ssym c) (Bsym c) = KSCRsym c := rfl; have : OPSCRsym c = 2 * Ssym c * KSCRsym c + TBYTESsym c := rfl; omega)
      have hcl2b := clear_spec (w := encodeQuantumCircuit c) rG2 σ3 p
      have hσ3_cl : setR σ3 rG2 0 = σ1 := by
        rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σ1, σb, setR_other, hG2])]
      rw [hσ3_cl] at hcl2b
      have hcl1 := clear_spec (w := encodeQuantumCircuit c) rG1 σ1 p
      have hσ1_cl : setR σ1 rG1 0 = σb := by
        rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σb, setR_other, hG1])]
      rw [hσ1_cl] at hcl1
      refine ((hs1.seq (hs2.seq (hKi.seq (hcl2a.seq (hKs.seq (hs3.seq (hKo.seq (hcl2b.seq hcl1)))))))).mono ?_).out ?_
      · have d0 := cb_d (B := B) (c := 1300) (d := 2) (d' := 6) (by decide)
        have d1 := cb_d (B := B) (c := 620) (d := 2) (d' := 6) (by decide)
        have d2 := cb_d (B := B) (c := 15000) (d := 4) (d' := 6) (by decide)
        have d3 := cb_d (B := B) (c := 20000) (d := 4) (d' := 6) (by decide)
        have d4 := cb_d (B := B) (c := 95000) (d := 6) (d' := 6) (by decide)
        have hlin1 : 6 * σ2 rG2 + 2 ≤ cb B 8 6 := Nat.le_trans (cb_lin 6 2 (by simp [σ2, setR_same]; omega)) (cb_d (by decide))
        have hlin2 : 6 * σ3 rG2 + 2 ≤ cb B 8 6 := Nat.le_trans (cb_lin 6 2 (by simp [σ3, setR_same]; omega)) (cb_d (by decide))
        have hlin3 : 6 * σ1 rG1 + 2 ≤ cb B 8 6 := Nat.le_trans (cb_lin 6 2 (by simp [σ1, setR_same]; omega)) (cb_d (by decide))
        simp only [cb] at d0 d1 d2 d3 d4 hlin1 hlin2 hlin3 ⊢; omega
      · simp (disch := decide) only [Ex.eval, σ3, σ2, σ1, σb, setR_other, setR_same, hw_eq,
          g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          List.nil_append, List.append_nil, ↓reduceIte]
        unfold kraw1DNG
        simp only [E_append, List.append_assoc])

  refine (hPassA.mono (cb_c (by decide))).out ?_
  simp (disch := decide) only [Ex.eval, hw_eq, g.2.2.2.2.1]
  rw [sym_E_flatMap]

private theorem symEmitAllH_passB_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat) (σ : Regs NR)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B)
    (hctx : SymCtx c σ) (hw : σ symW ≤ n) (ht : σ symT < Lsym c)
    (hG1 : σ rG1 = 0) (hG2 : σ rG2 = 0) :
    Runs (encodeQuantumCircuit c) symEmitAllH_passB σ p σ p (cb B 175000 7)
      (E (Wsym c) ((List.range (σ symW + 1)).flatMap fun a =>
        kraw1DNG (Ssym c) (Bsym c) (Msym c - σ symW)
          (symOpScr c (σ symW) (σ symT) + Ssym c * KSCRsym c + a * Ssym c * Bsym c) (Bsym c)
          (symTabBase c (σ symW) (σ symT + 1) + a * Ssym c * Bsym c) (Bsym c)
          (symOpScr c (σ symW) (σ symT) + Ssym c * KSCRsym c + TBYTESsym c + a * KSCRsym c))) := by
  let w := σ symW; let t := σ symT
  have hw_eq : σ symW = w := rfl
  have ht_eq : σ symT = t := rfl
  have hLdef : Lsym c = c.gates.length := rfl
  have hMdef : Msym c = n + c.ancillas := rfl
  have g := hctx.global_eq
  have bd := sym_w_bounds c B w t hB hw (by omega)
  have hlt := bd.2.2.1 ht
  have hMge : w ≤ Msym c := by unfold Msym; omega
  have hB1 : 1 ≤ B := by omega
  have hBw1 : 1 ≤ Bsym c := by unfold Bsym; omega
  have hS_KSCR : Ssym c * KSCRsym c ≤ OPSCRsym c := by
    unfold OPSCRsym
    have : 1 * (Ssym c * KSCRsym c) ≤ 2 * (Ssym c * KSCRsym c) := Nat.mul_le_mul_right _ (by decide)
    simp only [Nat.mul_assoc] at this ⊢; omega
  have hMid_le : symOpScr c w t + Ssym c * KSCRsym c + TBYTESsym c ≤ OUTsym c := by
    have hOp : OPSCRsym c = 2 * Ssym c * KSCRsym c + TBYTESsym c := rfl
    have : Ssym c * KSCRsym c ≤ 2 * Ssym c * KSCRsym c := by
      have h1 : 1 * (Ssym c * KSCRsym c) ≤ 2 * (Ssym c * KSCRsym c) := Nat.mul_le_mul_right _ (by decide)
      simp only [Nat.mul_assoc] at h1 ⊢; omega
    omega
  have hWb : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl
  have hTb0 : symTabBase c w t = wBase c w + t * STEPSTRIDEsym c := rfl
  have hTb1 : symTabBase c w (t + 1) = wBase c w + (t + 1) * STEPSTRIDEsym c := rfl
  have hScr0 : symOpScr c w t = symTabBase c w t + TBYTESsym c := rfl
  -- Pass B
  let eScrB_a : Ex NR := .add (.add eOpScr (.reg cwTBYTES)) (.mul (.reg symL2) (.add (.reg symS) (.reg symL1)))
  let eMidB_a : Ex NR := .add (.add eOpScr (.mul (.reg symL2) (.reg symS))) (.mul (.mul (.reg symL1) (.reg symS)) (.reg cwB))
  let eDstB_a : Ex NR := .add eDstBase (.mul (.mul (.reg symL1) (.reg symS)) (.reg cwB))
  have hPassB := loopE_spec (w := encodeQuantumCircuit c) B symL1 symL1C (by decide) (by decide) (by decide)
    (.add (.reg symW) (.const 1)) (by decide) _ σ p hctx.clean hctx.hL1 hctx.hL1C
    (by simp [Ex.AllLe, Ex.eval]; omega) 170000 6 (by decide)
    (fun a => E (Wsym c) (kraw1DNG (Ssym c) (Bsym c) (Msym c - w)
      (symOpScr c w t + Ssym c * KSCRsym c + a * Ssym c * Bsym c) (Bsym c)
      (symTabBase c w (t + 1) + a * Ssym c * Bsym c) (Bsym c)
      (symOpScr c w t + Ssym c * KSCRsym c + TBYTESsym c + a * KSCRsym c)))
    (by
      intro a ha
      simp only [Ex.eval] at ha
      let σa := setR (setR σ symL1 a) symL1C (w + 1 - a)
      have hca : Clean σa := (hctx.clean.setR _ (by decide) _).setR _ (by decide) _
      have hGa : ∀ r : Rg, r.val ≤ 19 → σa r = SYMG c r := fun r hr => by
        simp only [σa, setR_other _ _ (show r ≠ symL1C by intro e; subst e; revert hr; decide),
          setR_other _ _ (show r ≠ symL1 by intro e; subst e; revert hr; decide), hctx.hG r hr]
      have haK : a * KSCRsym c ≤ Ssym c * KSCRsym c := Nat.mul_le_mul_right _ (by unfold Ssym; omega)
      have haS : a * Ssym c ≤ CELLSsym c := by unfold CELLSsym; exact Nat.mul_le_mul_right _ (by unfold Ssym; omega)
      have haSB : a * Ssym c * Bsym c ≤ TBYTESsym c := by unfold TBYTESsym; exact Nat.mul_le_mul_right _ haS
      have hOp : OPSCRsym c = 2 * Ssym c * KSCRsym c + TBYTESsym c := rfl
      have h2SK : Ssym c * KSCRsym c + Ssym c * KSCRsym c = 2 * Ssym c * KSCRsym c := by
        rw [Nat.two_mul, Nat.add_mul]
      have hK_Sa : KSCRsym c * (Ssym c + a) = Ssym c * KSCRsym c + a * KSCRsym c := by
        rw [Nat.mul_add, Nat.mul_comm (KSCRsym c) (Ssym c), Nat.mul_comm (KSCRsym c) a]
      have hs1 := symSetWithKSCR_spec c B p rG1 (by decide) (by decide) eScrB_a (by decide) (by decide) σa hca hGa
        (by simp (disch := decide) only [σa, setR_other, hctx.hL2])
        (by simp (disch := decide) only [σa, setR_other, hG1]) hB
        (by simp (disch := decide) only [eScrB_a, Ex.AllLe, Ex.eval, σa, setR_other, setR_same, hw_eq, ht_eq,
              g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hK_Sa]
            (repeat (any_goals apply And.intro)); all_goals omega)
        (symOpScr c w t + Ssym c * KSCRsym c + TBYTESsym c + a * KSCRsym c)
        (by simp (disch := decide) only [eScrB_a, Ex.eval, σa, setR_other, setR_same, hw_eq, ht_eq,
              g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hK_Sa]
            omega)
      let σ1 := setR σa rG1 (symOpScr c w t + Ssym c * KSCRsym c + TBYTESsym c + a * KSCRsym c)
      have hc1 : Clean σ1 := hca.setR _ (by decide) _
      have hG1' : ∀ r : Rg, r.val ≤ 19 → σ1 r = SYMG c r := fun r hr => by
        simp only [σ1, setR_other _ _ (show r ≠ rG1 by intro e; subst e; revert hr; decide), hGa r hr]
      have hs2 := symSetWithKSCR_spec c B p rG2 (by decide) (by decide) eMidB_a (by decide) (by decide) σ1 hc1 hG1'
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hL2])
        (by simp (disch := decide) only [σ1, σa, setR_other, hG2]) hB
        (by simp (disch := decide) only [eMidB_a, Ex.AllLe, Ex.eval, σ1, σa, setR_other, setR_same, hw_eq, ht_eq,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
            rw [Nat.mul_comm (KSCRsym c) (Ssym c)]
            (repeat (any_goals apply And.intro)); all_goals omega)
        (symOpScr c w t + Ssym c * KSCRsym c + a * Ssym c * Bsym c)
        (by simp (disch := decide) only [eMidB_a, Ex.eval, σ1, σa, setR_other, setR_same, hw_eq, ht_eq,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
            rw [Nat.mul_comm (KSCRsym c) (Ssym c)]; rfl)
      let σ2 := setR σ1 rG2 (symOpScr c w t + Ssym c * KSCRsym c + a * Ssym c * Bsym c)
      have hc2 : Clean σ2 := hc1.setR _ (by decide) _
      have hKi := symKrawInit_spec (w := encodeQuantumCircuit c) B (.sub (.reg rM) (.reg symW)) false (by decide) (by decide) σ2 p hc2
        (by simp (disch := decide) only [σ2, σ1, σa, setR_other, hctx.hL2])
        (by simp (disch := decide) only [σ2, σ1, σa, setR_other, hctx.hL2C])
        (by simp (disch := decide) only [σ2, σ1, σa, setR_other, hctx.hL3])
        (by simp (disch := decide) only [σ2, σ1, σa, setR_other, hctx.hA1])
        (by simp (disch := decide) only [σ2, σ1, σa, setR_other, hctx.hA2])
        (by simp (disch := decide) only [σ2, σ1, σa, setR_other, hctx.hQ2])
        (by simp (disch := decide) only [σ2, σ1, σa, setR_other, hctx.hQ3])
        (by simp (disch := decide) only [Ex.AllLe, σ2, σ1, σa, setR_other, hw_eq, g.2.2.2.2.1]; omega)
        (by simp (disch := decide) only [Ex.eval, σ2, σ1, σa, setR_other, hw_eq, g.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1]; unfold Ssym; omega)
        (by simp (disch := decide) only [σ2, σ1, σa, setR_other, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1]; rfl)
        (by simp (disch := decide) only [σ2, σ1, σa, setR_other, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1]; rfl)
        (by simp (disch := decide) only [σ2, σ1, σa, setR_other, setR_same,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
      have hcl2a := clear_spec (w := encodeQuantumCircuit c) rG2 σ2 p
      have hσ2_cl : setR σ2 rG2 0 = σ1 := by
        rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σ1, σa, setR_other, hG2])]
      rw [hσ2_cl] at hcl2a
      have hKs := symKrawSteps_spec (w := encodeQuantumCircuit c) B (.sub (.reg rM) (.reg symW)) (by decide) (by decide) (by decide) σ1 p hc1
        (by simp (disch := decide) only [σ1, σa, setR_other, hG2])
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hL2])
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hL2C])
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hL3])
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hL3C])
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hL4])
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hL4C])
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hA1])
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hA2])
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hA3])
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hA4])
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hQ1])
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hQ2])
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hQ3])
        (by simp (disch := decide) only [σ1, σa, setR_other, hctx.hQ4])
        hB1 (by simp (disch := decide) only [Ex.AllLe, σ1, σa, setR_other, hw_eq, g.2.2.2.2.1]; omega)
        (by simp (disch := decide) only [Ex.eval, σ1, σa, setR_other, hw_eq, g.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1]; unfold Ssym; omega)
        (by simp (disch := decide) only [σ1, σa, setR_other, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1]; rfl)
        (by simp (disch := decide) only [σ1, σa, setR_other, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1]; rfl)
        (by simp (disch := decide) only [σ1, σa, setR_other, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1]; rfl)
        (by simp (disch := decide) only [σ1, σa, setR_other, setR_same,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            have : KRAWSTRIDE (Ssym c) (Bsym c) = KSCRsym c := rfl; have : OPSCRsym c = 2 * Ssym c * KSCRsym c + TBYTESsym c := rfl; omega)
      have hs3 := setE_to (w := encodeQuantumCircuit c) B rG2 (by decide) eDstB_a (by decide) σ1 p hc1
        (by simp (disch := decide) only [eDstB_a, Ex.AllLe, Ex.eval, σ1, σa, setR_other, setR_same, hw_eq, ht_eq,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
            have hts := bd.2.2.2.2.2.1 ht
            (repeat (any_goals apply And.intro)); all_goals omega)
        (by simp (disch := decide) only [σ1, σa, setR_other, hG2])
        (symTabBase c w (t + 1) + a * Ssym c * Bsym c)
        (by simp (disch := decide) only [eDstB_a, Ex.eval, σ1, σa, setR_other, setR_same, hw_eq, ht_eq,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl) (by decide)
      let σ3 := setR σ1 rG2 (symTabBase c w (t + 1) + a * Ssym c * Bsym c)
      have hc3 : Clean σ3 := hc1.setR _ (by decide) _
      have hKo := symKrawOut_spec (w := encodeQuantumCircuit c) B (.sub (.reg rM) (.reg symW)) false (by decide) (by decide) (by decide) σ3 p hc3
        (by simp (disch := decide) only [σ3, σ1, σa, setR_other, hctx.hL2])
        (by simp (disch := decide) only [σ3, σ1, σa, setR_other, hctx.hL2C])
        (by simp (disch := decide) only [σ3, σ1, σa, setR_other, hctx.hL3])
        (by simp (disch := decide) only [σ3, σ1, σa, setR_other, hctx.hL4])
        (by simp (disch := decide) only [σ3, σ1, σa, setR_other, hctx.hA1])
        (by simp (disch := decide) only [σ3, σ1, σa, setR_other, hctx.hA2])
        (by simp (disch := decide) only [σ3, σ1, σa, setR_other, hctx.hQ2])
        (by simp (disch := decide) only [σ3, σ1, σa, setR_other, hctx.hQ3])
        (by simp (disch := decide) only [Ex.AllLe, σ3, σ1, σa, setR_other, hw_eq, g.2.2.2.2.1]; omega)
        (by simp (disch := decide) only [Ex.eval, σ3, σ1, σa, setR_other, hw_eq, g.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1]; unfold Ssym; omega)
        (by simp (disch := decide) only [σ3, σ1, σa, setR_other, g.2.2.2.2.2.2.1]; exact hBw1)
        (by simp (disch := decide) only [σ3, σ1, σa, setR_other, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1]; rfl)
        (by simp (disch := decide) only [σ3, σ1, σa, setR_other, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1]; rfl)
        (by simp (disch := decide) only [σ3, σ1, σa, setR_other, setR_same,
              g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1,
              g.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            have : KRAWSTRIDE (Ssym c) (Bsym c) = KSCRsym c := rfl; have : OPSCRsym c = 2 * Ssym c * KSCRsym c + TBYTESsym c := rfl; omega)
      have hcl2b := clear_spec (w := encodeQuantumCircuit c) rG2 σ3 p
      have hσ3_cl : setR σ3 rG2 0 = σ1 := by
        rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σ1, σa, setR_other, hG2])]
      rw [hσ3_cl] at hcl2b
      have hcl1 := clear_spec (w := encodeQuantumCircuit c) rG1 σ1 p
      have hσ1_cl : setR σ1 rG1 0 = σa := by
        rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σa, setR_other, hG1])]
      rw [hσ1_cl] at hcl1
      refine ((hs1.seq (hs2.seq (hKi.seq (hcl2a.seq (hKs.seq (hs3.seq (hKo.seq (hcl2b.seq hcl1)))))))).mono ?_).out ?_
      · have d0 := cb_d (B := B) (c := 1300) (d := 2) (d' := 6) (by decide)
        have d1 := cb_d (B := B) (c := 620) (d := 2) (d' := 6) (by decide)
        have d2 := cb_d (B := B) (c := 15000) (d := 4) (d' := 6) (by decide)
        have d3 := cb_d (B := B) (c := 20000) (d := 4) (d' := 6) (by decide)
        have d4 := cb_d (B := B) (c := 95000) (d := 6) (d' := 6) (by decide)
        have hlin1 : 6 * σ2 rG2 + 2 ≤ cb B 8 6 := Nat.le_trans (cb_lin 6 2 (by simp [σ2, setR_same]; omega)) (cb_d (by decide))
        have hlin2 : 6 * σ3 rG2 + 2 ≤ cb B 8 6 := Nat.le_trans (cb_lin 6 2 (by simp [σ3, setR_same]; omega)) (cb_d (by decide))
        have hlin3 : 6 * σ1 rG1 + 2 ≤ cb B 8 6 := Nat.le_trans (cb_lin 6 2 (by simp [σ1, setR_same]; omega)) (cb_d (by decide))
        simp only [cb] at d0 d1 d2 d3 d4 hlin1 hlin2 hlin3 ⊢; omega
      · simp (disch := decide) only [Ex.eval, σ3, σ2, σ1, σa, setR_other, setR_same, hw_eq,
          g.2.2.2.2.1, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          List.nil_append, List.append_nil, Bool.false_eq_true, ↓reduceIte]
        unfold kraw1DNG
        simp only [E_append, List.append_assoc])

  refine (hPassB.mono (cb_c (by decide))).out ?_
  simp only [Ex.eval]
  rw [sym_E_flatMap]

private theorem symEmitAllH_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat) (σ : Regs NR)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B)
    (hctx : SymCtx c σ) (hw : σ symW ≤ n) (ht : σ symT < Lsym c)
    (hG1 : σ rG1 = 0) (hG2 : σ rG2 = 0) :
    Runs (encodeQuantumCircuit c) symEmitAllH σ p σ p (cb B 350000 7)
      (E (Wsym c) (symOpStageNG c (σ symW) (σ symT) .symAllH)) := by
  have hA := symEmitAllH_passA_spec c B p σ hB hctx hw ht hG1 hG2
  have hB' := symEmitAllH_passB_spec c B p σ hB hctx hw ht hG1 hG2
  refine ((hA.seq hB').mono (by simp only [cb]; omega)).out ?_
  simp only [symOpStageNG, E_append]

/-! ### Single-Pass FSM Op Scanner (`symEmitAllOps`) -/

private abbrev SymFsmState := Nat × Nat × Nat × Nat

private def symFsmNx (m : Nat) (g : QGate m) : SymFsmState → SymFsmState
  | (0, _, t, h) =>
    match g with
    | .x _ => if 2 ≤ m then (2, m - 1, t + 1, h) else (3, 0, t, h)
    | .h _ => if 2 ≤ m then (1, 0, t, h) else (3, 0, t, h)
    | _ => (3, 0, t, h)
  | (1, _, t, h) =>
    match g with
    | .x _ => (2, 3 * m - 2, t + 1, h)
    | .cnot _ _ _ => (2, 3 * choose2 m - 2, t + 1, h)
    | .toffoli _ _ _ _ _ => if 3 ≤ m then (2, 3 * choose3 m - 2, t + 1, h) else (3, 0, t, h)
    | .h _ => if m = 2 then (0, 0, t + 1, h + 1) else (2, m - 2, t + 1, h + 1)
  | (2, sk, t, h) =>
    if sk ≤ 1 then (0, 0, t, h) else (2, sk - 1, t, h)
  | (m3, _, t, h) => (m3, 0, t, h)

private def symFsmOut {n : Nat} (c : QuantumCircuit n) (w : Nat) (g : QGate (Msym c)) :
    SymFsmState → List OutSym
  | (0, _, t, _) =>
    match g with
    | .x _ => if 2 ≤ Msym c then E (Wsym c) (symOpStageNG c w t .symAllX) else []
    | _ => []
  | (1, _, t, _) =>
    match g with
    | .x _ => E (Wsym c) (symOpStageNG c w t .symAllZ)
    | .cnot _ _ _ => E (Wsym c) (symOpStageNG c w t .symAllCZ)
    | .toffoli _ _ _ _ _ => if 3 ≤ Msym c then E (Wsym c) (symOpStageNG c w t .symAllCCZ) else []
    | .h _ => E (Wsym c) (symOpStageNG c w t .symAllH)
  | _ => []

private def symFsmFinOut {n : Nat} (c : QuantumCircuit n) (w : Nat) : SymFsmState → List OutSym
  | (1, _, t, _) => E (Wsym c) (symOpStageNG c w t .symAllH)
  | _ => []

private def symFsmFinTH : SymFsmState → Nat × Nat
  | (1, _, t, h) => (t + 1, h + 1)
  | (_, _, t, h) => (t, h)

private theorem symFsm_dead {n : Nat} (c : QuantumCircuit n) (w : Nat) (gs : List (QGate (Msym c))) (t h : Nat) :
    scanFold (symFsmNx (Msym c)) gs (3, 0, t, h) = (3, 0, t, h) ∧
    scanOut (symFsmOut c w) (symFsmNx (Msym c)) gs (3, 0, t, h) = [] := by
  induction gs with
  | nil => simp [scanFold, scanOut]
  | cons g rest ih => simp [scanFold, scanOut, symFsmNx, symFsmOut, ih]

private theorem symFsm_skip {n : Nat} (c : QuantumCircuit n) (w : Nat) (k : Nat) (hk : 1 ≤ k) :
    ∀ (gs : List (QGate (Msym c))) (t h : Nat),
      (k ≤ gs.length →
        scanFold (symFsmNx (Msym c)) gs (2, k, t, h) = scanFold (symFsmNx (Msym c)) (gs.drop k) (0, 0, t, h) ∧
        scanOut (symFsmOut c w) (symFsmNx (Msym c)) gs (2, k, t, h) = scanOut (symFsmOut c w) (symFsmNx (Msym c)) (gs.drop k) (0, 0, t, h)) ∧
      (gs.length < k →
        symFsmFinOut c w (scanFold (symFsmNx (Msym c)) gs (2, k, t, h)) = [] ∧
        symFsmFinTH (scanFold (symFsmNx (Msym c)) gs (2, k, t, h)) = (t, h) ∧
        scanOut (symFsmOut c w) (symFsmNx (Msym c)) gs (2, k, t, h) = []) := by
  induction k with
  | zero => omega
  | succ k' ih =>
    intro gs t h
    cases gs with
    | nil =>
      refine ⟨fun hle => by simp at hle, fun _ => by simp [scanFold, scanOut, symFsmFinOut, symFsmFinTH]⟩
    | cons g rest =>
      cases k' with
      | zero =>
        simp [scanFold, scanOut, symFsmNx, symFsmOut]
      | succ k'' =>
        have h1 : ¬ (k'' + 2 ≤ 1) := by omega
        have hsub : k'' + 2 - 1 = k'' + 1 := by omega
        have hih := ih (by omega) rest t h
        refine ⟨fun hle => ?_, fun hlt => ?_⟩
        · simp only [scanFold, scanOut, symFsmNx, symFsmOut, h1, ↓reduceIte, hsub, List.nil_append, List.drop_succ_cons]
          exact hih.1 (by simp at hle; omega)
        · simp only [scanFold, scanOut, symFsmNx, symFsmOut, h1, ↓reduceIte, hsub, List.nil_append]
          exact hih.2 (by simp at hlt; omega)

private theorem sym_E_nil (W : Nat) : E W [] = [] := rfl

private theorem list_drop_pos_cons {α : Type} (a : α) (l : List α) {k : Nat} (hk : 1 ≤ k) :
    (a :: l).drop k = l.drop (k - 1) := by
  cases k with
  | zero => omega
  | succ k' => simp

private theorem list_drop_two_cons {α : Type} (a b : α) (l : List α) {k : Nat} (hk : 2 ≤ k) :
    (a :: b :: l).drop k = l.drop (k - 2) := by
  match k with
  | 0 | 1 => omega
  | k' + 2 => simp

private theorem symFsm_eq_parse {n : Nat} (c : QuantumCircuit n) (w : Nat) :
    ∀ (N : Nat) (gs : List (QGate (Msym c))) (fuel t h : Nat),
      gs.length ≤ N → gs.length ≤ fuel →
      scanOut (symFsmOut c w) (symFsmNx (Msym c)) gs (0, 0, t, h) ++
        symFsmFinOut c w (scanFold (symFsmNx (Msym c)) gs (0, 0, t, h)) =
        E (Wsym c) (symAllOpsNG c w t (parseSymOpsFuel (Msym c) fuel gs)) ∧
      symFsmFinTH (scanFold (symFsmNx (Msym c)) gs (0, 0, t, h)) =
        (t + (parseSymOpsFuel (Msym c) fuel gs).length, h + SymSubspaceCore.opsHCount (parseSymOpsFuel (Msym c) fuel gs)) := by
  intro N
  induction N with
  | zero =>
    intro gs fuel t h hlen _
    cases gs with
    | nil => cases fuel <;> simp [scanFold, scanOut, symFsmFinOut, symFsmFinTH, parseSymOpsFuel, symAllOpsNG, SymSubspaceCore.opsHCount]
    | cons _ _ => simp at hlen
  | succ N ih =>
    intro gs fuel t h hlen hfuel
    cases gs with
    | nil => cases fuel <;> simp [scanFold, scanOut, symFsmFinOut, symFsmFinTH, parseSymOpsFuel, symAllOpsNG, SymSubspaceCore.opsHCount]
    | cons g1 rest =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel' =>
        cases g1 with
        | x q1 =>
          by_cases hm : 2 ≤ Msym c
          · have hsk := symFsm_skip c w (Msym c - 1) (by omega) rest (t + 1) h
            have hdrop : (QGate.x q1 :: rest).drop (Msym c) = rest.drop (Msym c - 1) :=
              list_drop_pos_cons _ _ (by omega)
            by_cases hle : Msym c - 1 ≤ rest.length
            · have hrec := ih (rest.drop (Msym c - 1)) fuel' (t + 1) h
                (by simp at hlen ⊢; omega) (by simp at hfuel ⊢; omega)
              simp only [scanFold, scanOut, symFsmNx, symFsmOut, hm, ↓reduceIte, parseSymOpsFuel, hdrop,
                symAllOpsNG, SymSubspaceCore.opsHCount, List.length_cons]
              rw [(hsk.1 hle).1, (hsk.1 hle).2, List.append_assoc, hrec.1, hrec.2]
              exact ⟨by simp only [E_append], Prod.ext (by omega) (by omega)⟩
            · have hdrop2 : rest.drop (Msym c - 1) = [] := List.drop_eq_nil_of_le (by omega)
              have hnil : parseSymOpsFuel (Msym c) fuel' [] = [] := by cases fuel' <;> rfl
              simp only [scanFold, scanOut, symFsmNx, symFsmOut, hm, ↓reduceIte, parseSymOpsFuel, hdrop, hdrop2, hnil,
                symAllOpsNG, SymSubspaceCore.opsHCount, List.length_cons, List.length_nil, List.append_nil]
              rw [(hsk.2 (by omega)).1, (hsk.2 (by omega)).2.1, (hsk.2 (by omega)).2.2]
              simp
          · simp only [scanFold, scanOut, symFsmNx, symFsmOut, hm, ↓reduceIte, parseSymOpsFuel, symAllOpsNG,
              SymSubspaceCore.opsHCount, List.nil_append, List.length_nil, Nat.add_zero]
            rw [(symFsm_dead c w rest t h).1, (symFsm_dead c w rest t h).2]
            simp [symFsmFinOut, symFsmFinTH]
        | cnot c1 t1 h1 =>
          simp only [scanFold, scanOut, symFsmNx, symFsmOut, parseSymOpsFuel, symAllOpsNG,
            SymSubspaceCore.opsHCount, List.nil_append, List.length_nil, Nat.add_zero]
          rw [(symFsm_dead c w rest t h).1, (symFsm_dead c w rest t h).2]
          simp [symFsmFinOut, symFsmFinTH]
        | toffoli c1 c2 t1 h1 h2 =>
          simp only [scanFold, scanOut, symFsmNx, symFsmOut, parseSymOpsFuel, symAllOpsNG,
            SymSubspaceCore.opsHCount, List.nil_append, List.length_nil, Nat.add_zero]
          rw [(symFsm_dead c w rest t h).1, (symFsm_dead c w rest t h).2]
          simp [symFsmFinOut, symFsmFinTH]
        | h q1 =>
          by_cases hm : 2 ≤ Msym c
          · cases rest with
            | nil =>
              have hdrop : ([QGate.h q1] : List (QGate (Msym c))).drop (Msym c) = [] := List.drop_eq_nil_of_le (by simp; omega)
              have hnil : parseSymOpsFuel (Msym c) fuel' [] = [] := by cases fuel' <;> rfl
              simp [scanFold, scanOut, symFsmNx, symFsmOut, hm, symFsmFinOut, symFsmFinTH,
                parseSymOpsFuel, hdrop, hnil, symAllOpsNG, SymSubspaceCore.opsHCount]
            | cons g2 rest2 =>
              cases g2 with
              | x q2 =>
                have hsk := symFsm_skip c w (3 * Msym c - 2) (by omega) rest2 (t + 1) h
                have hdropEq : (QGate.h q1 :: QGate.x q2 :: rest2).drop (3 * Msym c) = rest2.drop (3 * Msym c - 2) :=
                  list_drop_two_cons _ _ _ (by omega)
                by_cases hle : 3 * Msym c - 2 ≤ rest2.length
                · have hrec := ih (rest2.drop (3 * Msym c - 2)) fuel' (t + 1) h
                    (by simp at hlen ⊢; omega) (by simp at hfuel ⊢; omega)
                  simp only [scanFold, scanOut, symFsmNx, symFsmOut, hm, ↓reduceIte, List.nil_append,
                    parseSymOpsFuel, hdropEq, symAllOpsNG, SymSubspaceCore.opsHCount, List.length_cons]
                  rw [(hsk.1 hle).1, (hsk.1 hle).2, List.append_assoc, hrec.1, hrec.2]
                  exact ⟨by simp only [E_append], Prod.ext (by omega) (by omega)⟩
                · have hdrop2 : rest2.drop (3 * Msym c - 2) = [] := List.drop_eq_nil_of_le (by omega)
                  have hnil : parseSymOpsFuel (Msym c) fuel' [] = [] := by cases fuel' <;> rfl
                  simp only [scanFold, scanOut, symFsmNx, symFsmOut, hm, ↓reduceIte, List.nil_append,
                    parseSymOpsFuel, hdropEq, hdrop2, hnil, symAllOpsNG, SymSubspaceCore.opsHCount,
                    List.length_cons, List.length_nil, List.append_nil]
                  rw [(hsk.2 (by omega)).1, (hsk.2 (by omega)).2.1, (hsk.2 (by omega)).2.2]
                  simp
              | cnot c1 t1 h1 =>
                have hch2_ge : 1 ≤ choose2 (Msym c) := by
                  have := choose2_mono hm; simp [choose2] at this; exact this
                have hsk := symFsm_skip c w (3 * choose2 (Msym c) - 2) (by omega) rest2 (t + 1) h
                have hdropEq : (QGate.h q1 :: QGate.cnot c1 t1 h1 :: rest2).drop (3 * choose2 (Msym c)) = rest2.drop (3 * choose2 (Msym c) - 2) :=
                  list_drop_two_cons _ _ _ (by omega)
                by_cases hle : 3 * choose2 (Msym c) - 2 ≤ rest2.length
                · have hrec := ih (rest2.drop (3 * choose2 (Msym c) - 2)) fuel' (t + 1) h
                    (by simp at hlen ⊢; omega) (by simp at hfuel ⊢; omega)
                  simp only [scanFold, scanOut, symFsmNx, symFsmOut, hm, ↓reduceIte, List.nil_append,
                    parseSymOpsFuel, hdropEq, symAllOpsNG, SymSubspaceCore.opsHCount, List.length_cons]
                  rw [(hsk.1 hle).1, (hsk.1 hle).2, List.append_assoc, hrec.1, hrec.2]
                  exact ⟨by simp only [E_append], Prod.ext (by omega) (by omega)⟩
                · have hdrop2 : rest2.drop (3 * choose2 (Msym c) - 2) = [] := List.drop_eq_nil_of_le (by omega)
                  have hnil : parseSymOpsFuel (Msym c) fuel' [] = [] := by cases fuel' <;> rfl
                  simp only [scanFold, scanOut, symFsmNx, symFsmOut, hm, ↓reduceIte, List.nil_append,
                    parseSymOpsFuel, hdropEq, hdrop2, hnil, symAllOpsNG, SymSubspaceCore.opsHCount,
                    List.length_cons, List.length_nil, List.append_nil]
                  rw [(hsk.2 (by omega)).1, (hsk.2 (by omega)).2.1, (hsk.2 (by omega)).2.2]
                  simp
              | toffoli c1 c2 t1 h1 h2 =>
                by_cases hm3 : 3 ≤ Msym c
                · have hch3_ge : 1 ≤ choose3 (Msym c) := by
                    have := choose3_mono hm3; simp [choose3] at this; exact this
                  have hsk := symFsm_skip c w (3 * choose3 (Msym c) - 2) (by omega) rest2 (t + 1) h
                  have hdropEq : (QGate.h q1 :: QGate.toffoli c1 c2 t1 h1 h2 :: rest2).drop (3 * choose3 (Msym c)) = rest2.drop (3 * choose3 (Msym c) - 2) :=
                    list_drop_two_cons _ _ _ (by omega)
                  by_cases hle : 3 * choose3 (Msym c) - 2 ≤ rest2.length
                  · have hrec := ih (rest2.drop (3 * choose3 (Msym c) - 2)) fuel' (t + 1) h
                      (by simp at hlen ⊢; omega) (by simp at hfuel ⊢; omega)
                    simp only [scanFold, scanOut, symFsmNx, symFsmOut, hm, hm3, ↓reduceIte, List.nil_append,
                      parseSymOpsFuel, hdropEq, symAllOpsNG, SymSubspaceCore.opsHCount, List.length_cons]
                    rw [(hsk.1 hle).1, (hsk.1 hle).2, List.append_assoc, hrec.1, hrec.2]
                    exact ⟨by simp only [E_append], Prod.ext (by omega) (by omega)⟩
                  · have hdrop2 : rest2.drop (3 * choose3 (Msym c) - 2) = [] := List.drop_eq_nil_of_le (by omega)
                    have hnil : parseSymOpsFuel (Msym c) fuel' [] = [] := by cases fuel' <;> rfl
                    simp only [scanFold, scanOut, symFsmNx, symFsmOut, hm, hm3, ↓reduceIte, List.nil_append,
                      parseSymOpsFuel, hdropEq, hdrop2, hnil, symAllOpsNG, SymSubspaceCore.opsHCount,
                      List.length_cons, List.length_nil, List.append_nil]
                    rw [(hsk.2 (by omega)).1, (hsk.2 (by omega)).2.1, (hsk.2 (by omega)).2.2]
                    simp
                · simp only [scanFold, scanOut, symFsmNx, symFsmOut, hm, hm3, ↓reduceIte, List.nil_append,
                    parseSymOpsFuel, symAllOpsNG, SymSubspaceCore.opsHCount, List.length_nil, Nat.add_zero]
                  rw [(symFsm_dead c w rest2 t h).1, (symFsm_dead c w rest2 t h).2]
                  simp [symFsmFinOut, symFsmFinTH]
              | h q2 =>
                have hdropEq : (QGate.h q1 :: QGate.h q2 :: rest2).drop (Msym c) = rest2.drop (Msym c - 2) :=
                  list_drop_two_cons _ _ _ hm
                by_cases hm2 : Msym c = 2
                · have hdrop2 : (QGate.h q1 :: QGate.h q2 :: rest2).drop (Msym c) = rest2 := by rw [hdropEq]; simp [hm2]
                  have hrec := ih rest2 fuel' (t + 1) (h + 1)
                    (by simp at hlen ⊢; omega) (by simp at hfuel ⊢; omega)
                  simp only [scanFold, scanOut, symFsmNx, symFsmOut, hm, ↓reduceIte, List.nil_append,
                    parseSymOpsFuel, hdrop2, symAllOpsNG, SymSubspaceCore.opsHCount, List.length_cons]
                  simp only [hm2, ↓reduceIte]
                  rw [List.append_assoc, hrec.1, hrec.2]
                  exact ⟨by simp only [E_append], Prod.ext (by omega) (by omega)⟩
                · have hsk := symFsm_skip c w (Msym c - 2) (by omega) rest2 (t + 1) (h + 1)
                  by_cases hle : Msym c - 2 ≤ rest2.length
                  · have hrec := ih (rest2.drop (Msym c - 2)) fuel' (t + 1) (h + 1)
                      (by simp at hlen ⊢; omega) (by simp at hfuel ⊢; omega)
                    simp only [scanFold, scanOut, symFsmNx, symFsmOut, hm, hm2, ↓reduceIte, List.nil_append,
                      parseSymOpsFuel, hdropEq, symAllOpsNG, SymSubspaceCore.opsHCount, List.length_cons]
                    rw [(hsk.1 hle).1, (hsk.1 hle).2, List.append_assoc, hrec.1, hrec.2]
                    exact ⟨by simp only [E_append], Prod.ext (by omega) (by omega)⟩
                  · have hdrop2 : rest2.drop (Msym c - 2) = [] := List.drop_eq_nil_of_le (by omega)
                    have hnil : parseSymOpsFuel (Msym c) fuel' [] = [] := by cases fuel' <;> rfl
                    simp only [scanFold, scanOut, symFsmNx, symFsmOut, hm, hm2, ↓reduceIte, List.nil_append,
                      parseSymOpsFuel, hdropEq, hdrop2, hnil, symAllOpsNG, SymSubspaceCore.opsHCount,
                      List.length_cons, List.length_nil, List.append_nil]
                    rw [(hsk.2 (by omega)).1, (hsk.2 (by omega)).2.1, (hsk.2 (by omega)).2.2]
                    simp
          · have hnot3 : ¬ 3 ≤ Msym c := by omega
            have hparse : parseSymOpsFuel (Msym c) (fuel' + 1) (QGate.h q1 :: rest) = [] := by
              cases rest with
              | nil => simp [parseSymOpsFuel, hm]
              | cons g2 rest2 => cases g2 <;> simp [parseSymOpsFuel, hm, hnot3]
            simp only [scanFold, scanOut, symFsmNx, symFsmOut, hm, ↓reduceIte, hparse, symAllOpsNG,
              SymSubspaceCore.opsHCount, List.nil_append, List.length_nil, Nat.add_zero]
            rw [(symFsm_dead c w rest t h).1, (symFsm_dead c w rest t h).2]
            simp [symFsmFinOut, symFsmFinTH]

private def symFsmReg {n : Nat} (c : QuantumCircuit n) (w : Nat) (st : SymFsmState) : Regs NR :=
  setR (setR (setR (setR (setR (setR (SYMG c) symW w) symWC (n + 1 - w))
    symT st.2.2.1) symH st.2.2.2) symL4 st.1) symL4C st.2.1

private def symFsmInv {n : Nat} (c : QuantumCircuit n) (gs : List (QGate (Msym c))) (st : SymFsmState) : Prop :=
  st.1 ≤ 3 ∧
  (st.1 = 1 → 2 ≤ Msym c) ∧
  (st.1 = 2 → 1 ≤ st.2.1) ∧
  (st.1 ≠ 2 → st.2.1 = 0) ∧
  st.2.1 ≤ 3 * Asym c ∧
  st.2.2.1 + gs.length + (if st.1 = 1 then 1 else 0) ≤ Lsym c ∧
  st.2.2.2 ≤ st.2.2.1

private theorem symFsmInv_nx {n : Nat} (c : QuantumCircuit n) (g : QGate (Msym c))
    (gs : List (QGate (Msym c))) (st : SymFsmState) (h : symFsmInv c (g :: gs) st) :
    symFsmInv c gs (symFsmNx (Msym c) g st) := by
  have lb := sym_layout_bounds c
  have hMS : Msym c ≤ Ssym c := by unfold Ssym; omega
  rcases st with ⟨mode, sk, t, hcnt⟩
  rcases h with ⟨hm, hm1, hsk1, hsk0, hskB, ht, hh⟩
  dsimp only at hm hm1 hsk1 hsk0 hskB ht hh
  simp only [List.length_cons] at ht
  match mode with
  | 0 =>
    simp only [Nat.zero_ne_one, ↓reduceIte, Nat.add_zero] at ht
    cases g with
    | x _ =>
      by_cases h2 : 2 ≤ Msym c
      · simp [symFsmNx, h2, symFsmInv]; omega
      · simp [symFsmNx, h2, symFsmInv]; omega
    | h _ =>
      by_cases h2 : 2 ≤ Msym c
      · simp [symFsmNx, h2, symFsmInv]; omega
      · simp [symFsmNx, h2, symFsmInv]; omega
    | cnot _ _ _ => simp [symFsmNx, symFsmInv]; omega
    | toffoli _ _ _ _ _ => simp [symFsmNx, symFsmInv]; omega
  | 1 =>
    simp only [↓reduceIte] at ht
    have h2 : 2 ≤ Msym c := hm1 rfl
    cases g with
    | x _ => simp [symFsmNx, symFsmInv]; omega
    | cnot _ _ _ =>
      have hch2 : 1 ≤ choose2 (Msym c) := by have := choose2_mono h2; simp [choose2] at this; exact this
      simp [symFsmNx, symFsmInv]; omega
    | toffoli _ _ _ _ _ =>
      by_cases h3 : 3 ≤ Msym c
      · have hch3 : 1 ≤ choose3 (Msym c) := by have := choose3_mono h3; simp [choose3] at this; exact this
        simp [symFsmNx, h3, symFsmInv]; omega
      · simp [symFsmNx, h3, symFsmInv]; omega
    | h _ =>
      by_cases heq2 : Msym c = 2
      · simp [symFsmNx, heq2, symFsmInv]; omega
      · simp [symFsmNx, heq2, symFsmInv]; omega
  | 2 =>
    simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte, Nat.add_zero] at ht
    by_cases hle1 : sk ≤ 1
    · simp [symFsmNx, hle1, symFsmInv]; omega
    · simp [symFsmNx, hle1, symFsmInv]; omega
  | k + 3 =>
    have hne1 : k + 3 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte, Nat.add_zero] at ht
    simp [symFsmNx, symFsmInv]; omega

-- Mode-dispatching wrapper for each gate handler in `scan`
private def symStep (onM0 onM1 : Stmt NR) : Stmt NR :=
  ifE (.reg symL4) onM0
    (ifE (.sub (.reg symL4) (.const 1)) onM1
      (ifE (.sub (.reg symL4) (.const 2))
        (.seq (.dec symL4C) (ifE (.reg symL4C) (clear symL4) .skip))
        .skip))

private def symStepX : Stmt NR :=
  symStep
    (ifE (.sub (.const 2) (.reg rM))
      (.seq symEmitAllX (.seq (.inc symT) (.seq (setE symL4 (.const 2)) (setE symL4C (.sub (.reg rM) (.const 1))))))
      (setE symL4 (.const 3)))
    (.seq (.dec symL4)
      (.seq (symEmitDiag 0)
        (.seq (.inc symT)
          (.seq (setE symL4 (.const 2))
            (setE symL4C (.sub (.mul (.const 3) (.reg rM)) (.const 2)))))))

private def symStepC : Stmt NR :=
  symStep
    (setE symL4 (.const 3))
    (.seq (.dec symL4)
      (.seq (symEmitDiag 1)
        (.seq (.inc symT)
          (.seq (setE symL4 (.const 2))
            (setE symL4C (.sub (.mul (.const 3) (.reg symCH2)) (.const 2)))))))

private def symStepT : Stmt NR :=
  symStep
    (setE symL4 (.const 3))
    (ifE (.sub (.const 3) (.reg rM))
      (.seq (.dec symL4)
        (.seq (symEmitDiag 2)
          (.seq (.inc symT)
            (.seq (setE symL4 (.const 2))
              (setE symL4C (.sub (.mul (.const 3) (.reg symCH3)) (.const 2)))))))
      (.seq (.inc symL4) (.inc symL4)))

private def symStepH : Stmt NR :=
  symStep
    (ifE (.sub (.const 2) (.reg rM)) (.inc symL4) (setE symL4 (.const 3)))
    (.seq (.dec symL4)
      (.seq symEmitAllH
        (.seq (.inc symT)
          (.seq (.inc symH)
            (ifE (.sub (.reg rM) (.const 2)) .skip
              (.seq (setE symL4 (.const 2)) (setE symL4C (.sub (.reg rM) (.const 2)))))))))

/-- Phase 4 (per weight `w`): rewind past header, run single-pass FSM `scan`,
    handle EOF `mode = 1` (`symAllH`), and clear `symL4, symL4C`, leaving
    `symT = (parseSymOps c.gates).length` and `symH = SymSubspaceCore.opsHCount (parseSymOps c.gates)`. -/
def symEmitAllOps : Stmt NR :=
  .seq .rewind
    (.seq (readN symA1)
      (.seq (clear symA1)
        (.seq (readN symA1)
          (.seq (clear symA1)
            (.seq (scan symStepX symStepC symStepT symStepH)
              (.seq (ifE (.sub (.reg symL4) (.const 1))
                  (ifE (.reg symL4) .skip (.seq (.dec symL4) (.seq symEmitAllH (.seq (.inc symT) (.inc symH)))))
                  .skip)
                (.seq (clear symL4) (clear symL4C))))))))

private theorem symFsmReg_clean {n : Nat} (c : QuantumCircuit n) (w : Nat) (st : SymFsmState) :
    Clean (symFsmReg c w st) := by
  unfold symFsmReg
  exact ((((((SYMG_clean c).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _

private theorem symFsmReg_scan0 {n : Nat} (c : QuantumCircuit n) (w : Nat) (st : SymFsmState) :
    symFsmReg c w st rFL = 0 ∧ symFsmReg c w st rG1 = 0 ∧ symFsmReg c w st rG2 = 0 ∧ symFsmReg c w st rG3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [symFsmReg, setR_other]; exact SYMG_hi c _ (by decide)

private theorem symFsm_ctx {n : Nat} (c : QuantumCircuit n) (w : Nat) (st : SymFsmState) (τ : Regs NR)
    (hm0 : st.1 = 0) (hsk0 : st.2.1 = 0)
    (hτ : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ r = symFsmReg c w st r) :
    SymCtx c τ := by
  have hG : ∀ r : Rg, r.val ≤ 19 → τ r = SYMG c r := fun r hr => by
    have hns : r ≠ rFL ∧ r ≠ rG1 ∧ r ≠ rG2 ∧ r ≠ rG3 ∧
               r ≠ symW ∧ r ≠ symWC ∧ r ≠ symT ∧ r ≠ symH ∧ r ≠ symL4 ∧ r ≠ symL4C := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals intro e; subst e; revert hr; decide
    rw [hτ r hns.1 hns.2.1 hns.2.2.1 hns.2.2.2.1]
    simp [symFsmReg, setR_other _ _ hns.2.2.2.2.1, setR_other _ _ hns.2.2.2.2.2.1,
      setR_other _ _ hns.2.2.2.2.2.2.1, setR_other _ _ hns.2.2.2.2.2.2.2.1,
      setR_other _ _ hns.2.2.2.2.2.2.2.2.1, setR_other _ _ hns.2.2.2.2.2.2.2.2.2]
  have hclean : Clean τ := fun s hs => by
    have hns : s ≠ rFL ∧ s ≠ rG1 ∧ s ≠ rG2 ∧ s ≠ rG3 := by revert s hs; decide
    rw [hτ s hns.1 hns.2.1 hns.2.2.1 hns.2.2.2]
    exact symFsmReg_clean c w st s hs
  refine ⟨hclean, hG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hτ _ (by decide) (by decide) (by decide) (by decide)]
    simp (disch := decide) only [symFsmReg, setR_other, setR_same, hm0, hsk0]
    try exact SYMG_hi c _ (by decide)

private theorem symFsm_ext {n : Nat} (c : QuantumCircuit n) (w : Nat) (st' : SymFsmState)
    (τ τ' σ : Regs NR)
    (hτ' : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ' r = symFsmReg c w st' r)
    (hScanEq : τ' rFL = τ rFL ∧ τ' rG1 = τ rG1 ∧ τ' rG2 = τ rG2 ∧ τ' rG3 = τ rG3)
    (hσ : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → σ r = symFsmReg c w st' r)
    (hσScan : σ rFL = τ rFL ∧ σ rG1 = τ rG1 ∧ σ rG2 = τ rG2 ∧ σ rG3 = τ rG3) :
    σ = τ' := by
  funext r
  by_cases e1 : r = rFL; · subst e1; rw [hσScan.1, hScanEq.1]
  by_cases e2 : r = rG1; · subst e2; rw [hσScan.2.1, hScanEq.2.1]
  by_cases e3 : r = rG2; · subst e3; rw [hσScan.2.2.1, hScanEq.2.2.1]
  by_cases e4 : r = rG3; · subst e4; rw [hσScan.2.2.2, hScanEq.2.2.2]
  rw [hσ r e1 e2 e3 e4, hτ' r e1 e2 e3 e4]

private theorem symStep_spec {n : Nat} (c : QuantumCircuit n) (B p w : Nat)
    (g : QGate (Msym c)) (rem : List (QGate (Msym c))) (st : SymFsmState)
    (onM0 onM1 : Stmt NR) (τ τ' : Regs NR)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B)
    (hInv : symFsmInv c (g :: rem) st)
    (hτ : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ r = symFsmReg c w st r)
    (hτ' : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ' r = symFsmReg c w (symFsmNx (Msym c) g st) r)
    (hScanEq : τ' rFL = τ rFL ∧ τ' rG1 = τ rG1 ∧ τ' rG2 = τ rG2 ∧ τ' rG3 = τ rG3)
    (hM0 : st.1 = 0 → Runs (encodeQuantumCircuit c) onM0 τ p τ' p (cb B 400000 7) (symFsmOut c w g st))
    (hM1 : st.1 = 1 → Runs (encodeQuantumCircuit c) onM1 τ p τ' p (cb B 400000 7) (symFsmOut c w g st)) :
    Runs (encodeQuantumCircuit c) (symStep onM0 onM1) τ p τ' p (cb B 450000 7) (symFsmOut c w g st) := by
  have lb := sym_layout_bounds c
  rcases st with ⟨mode, sk, t, hcnt⟩
  rcases hInv with ⟨hm, hm1, hsk1, hsk0, hskB, ht, hh⟩
  dsimp only at hm hm1 hsk1 hsk0 hskB ht hh
  have hclean : Clean τ := fun s hs => by
    have hns : s ≠ rFL ∧ s ≠ rG1 ∧ s ≠ rG2 ∧ s ≠ rG3 := by revert s hs; decide
    rw [hτ s hns.1 hns.2.1 hns.2.2.1 hns.2.2.2]
    exact symFsmReg_clean c w (mode, sk, t, hcnt) s hs
  have hτL4 : τ symL4 = mode := by
    rw [hτ symL4 (by decide) (by decide) (by decide) (by decide)]
    simp (disch := decide) only [symFsmReg, setR_other, setR_same]
  have hτL4C : τ symL4C = sk := by
    rw [hτ symL4C (by decide) (by decide) (by decide) (by decide)]
    simp only [symFsmReg, setR_same]
  have hlin7 : 6 * B + 6 ≤ cb B 12 7 :=
    Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hcc7 : ∀ e : Ex NR, e.cc ≤ 100 → e.dd ≤ 2 → cb B e.cc e.dd ≤ cb B 100 7 := fun e hc hd =>
    Nat.le_trans (cb_c hc) (cb_d (by omega))
  have hIf0 := ifE_spec (w := encodeQuantumCircuit c) B (.reg symL4) onM0
    (ifE (.sub (.reg symL4) (.const 1)) onM1
      (ifE (.sub (.reg symL4) (.const 2))
        (.seq (.dec symL4C) (ifE (.reg symL4C) (clear symL4) .skip)) .skip))
    τ τ' p p (cb B 440000 7) (symFsmOut c w g (mode, sk, t, hcnt))
    (hclean rCF (by decide)) (fun r hr => hclean r (sym_tmps_sub_scratch r hr))
    (by decide) (by decide) (by simp [Ex.AllLe, hτL4]; omega)
    (fun h0 => by
      simp [Ex.eval, hτL4] at h0
      exact (hM0 h0).mono (cb_c (by decide)))
    (fun hnz0 => by
      simp [Ex.eval, hτL4] at hnz0
      have hIf1 := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg symL4) (.const 1)) onM1
        (ifE (.sub (.reg symL4) (.const 2))
          (.seq (.dec symL4C) (ifE (.reg symL4C) (clear symL4) .skip)) .skip)
        τ τ' p p (cb B 430000 7) (symFsmOut c w g (mode, sk, t, hcnt))
        (hclean rCF (by decide)) (fun r hr => hclean r (sym_tmps_sub_scratch r hr))
        (by decide) (by decide) (by simp [Ex.AllLe, hτL4]; omega)
        (fun h1 => by
          simp [Ex.eval, hτL4] at h1
          exact (hM1 (by omega)).mono (cb_c (by decide)))
        (fun hnz1 => by
          simp [Ex.eval, hτL4] at hnz1
          have hIf2 := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg symL4) (.const 2))
            (.seq (.dec symL4C) (ifE (.reg symL4C) (clear symL4) .skip)) .skip
            τ τ' p p (cb B 420000 7) (symFsmOut c w g (mode, sk, t, hcnt))
            (hclean rCF (by decide)) (fun r hr => hclean r (sym_tmps_sub_scratch r hr))
            (by decide) (by decide) (by simp [Ex.AllLe, hτL4]; omega)
            (fun h2 => by
              simp [Ex.eval, hτL4] at h2
              have hm2 : mode = 2 := by omega
              subst hm2
              have hdec : Runs (encodeQuantumCircuit c) (.dec symL4C) τ p (setR τ symL4C (sk - 1)) p 2 [] := by
                have h := Runs.dec (w := encodeQuantumCircuit c) symL4C τ p
                rw [hτL4C] at h; exact h
              let τ1 := setR τ symL4C (sk - 1)
              have hc1 : Clean τ1 := hclean.setR _ (by decide) _
              have hIfSk := ifE_spec (w := encodeQuantumCircuit c) B (.reg symL4C) (clear symL4) .skip
                τ1 τ' p p (cb B 1000 7) []
                (hc1 rCF (by decide)) (fun r hr => hc1 r (sym_tmps_sub_scratch r hr))
                (by decide) (by decide) (by simp [Ex.AllLe, τ1, setR_same]; omega)
                (fun hskz => by
                  simp [Ex.eval, τ1, setR_same] at hskz
                  have hle1 : sk ≤ 1 := by omega
                  have hcl := clear_spec (w := encodeQuantumCircuit c) symL4 τ1 p
                  have hEq : setR τ1 symL4 0 = τ' := symFsm_ext c w (symFsmNx (Msym c) g (2, sk, t, hcnt)) τ τ' _ hτ' hScanEq
                    (fun r e1 e2 e3 e4 => by
                      by_cases er1 : r = symL4
                      · subst er1; simp (disch := decide) only [setR_same, symFsmNx, hle1, ↓reduceIte, symFsmReg, setR_other]
                      · by_cases er2 : r = symL4C
                        · subst er2; simp (disch := decide) only [setR_other _ _ er1, τ1, setR_same, hskz, symFsmNx, hle1, ↓reduceIte, symFsmReg]
                        · simp only [setR_other _ _ er1, τ1, setR_other _ _ er2]; rw [hτ r e1 e2 e3 e4]
                          simp only [symFsmNx, hle1, ↓reduceIte, symFsmReg, setR_other _ _ er1, setR_other _ _ er2])
                    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [τ1, setR_other])
                  rw [hEq] at hcl
                  have hτ1L4 : τ1 symL4 = 2 := by simp (disch := decide) only [τ1, setR_other, hτL4]
                  rw [hτ1L4] at hcl
                  exact hcl.mono (by have := one_le_pw B 7; simp only [cb]; omega))
                (fun hsknz => by
                  simp [Ex.eval, τ1, setR_same] at hsknz
                  have hgt1 : ¬ sk ≤ 1 := by omega
                  have hEq : τ1 = τ' := symFsm_ext c w (symFsmNx (Msym c) g (2, sk, t, hcnt)) τ τ' _ hτ' hScanEq
                    (fun r e1 e2 e3 e4 => by
                      by_cases er2 : r = symL4C
                      · subst er2; simp (disch := decide) only [τ1, setR_same, symFsmNx, hgt1, ↓reduceIte, symFsmReg]
                      · simp only [τ1, setR_other _ _ er2]; rw [hτ r e1 e2 e3 e4]
                        simp only [symFsmNx, hgt1, ↓reduceIte, symFsmReg, setR_other _ _ er2])
                    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [τ1, setR_other])
                  rw [hEq]
                  exact (Runs.skip (w := encodeQuantumCircuit c) τ' p).mono (by simp only [cb]; omega))
              have d1 := hcc7 (.reg symL4C) (by decide) (by decide)
              refine ((hdec.seq hIfSk).mono ?_).out (by simp [symFsmOut])
              exact Nat.le_trans (Nat.add_le_add (le_cb B 2 7) (Nat.add_le_add d1 (Nat.add_le_add hlin7 (Nat.le_refl _))))
                (by simp only [cb]; omega))
            (fun hnz2 => by
              simp [Ex.eval, hτL4] at hnz2
              have hm3 : mode = 3 := by omega
              subst hm3
              have hskz : sk = 0 := hsk0 (by decide)
              have hEq : τ = τ' := symFsm_ext c w (symFsmNx (Msym c) g (3, sk, t, hcnt)) τ τ' _ hτ' hScanEq
                (fun r e1 e2 e3 e4 => by
                  rw [hτ r e1 e2 e3 e4]
                  simp only [symFsmNx, symFsmReg, hskz])
                ⟨rfl, rfl, rfl, rfl⟩
              rw [hEq]
              exact ((Runs.skip (w := encodeQuantumCircuit c) τ' p).mono (by simp only [cb]; omega)).out (by simp [symFsmOut]))
          have d1 := hcc7 (.sub (.reg symL4) (.const 2)) (by decide) (by decide)
          exact hIf2.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin7 (Nat.le_refl _)))
            (by show cb B 100 7 + (cb B 12 7 + cb B 420000 7) ≤ cb B 430000 7; simp only [cb]; omega)))
      have d1 := hcc7 (.sub (.reg symL4) (.const 1)) (by decide) (by decide)
      exact hIf1.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin7 (Nat.le_refl _)))
        (by show cb B 100 7 + (cb B 12 7 + cb B 430000 7) ≤ cb B 440000 7; simp only [cb]; omega)))
  have d1 := hcc7 (.reg symL4) (by decide) (by decide)
  exact hIf0.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin7 (Nat.le_refl _)))
    (by show cb B 100 7 + (cb B 12 7 + cb B 440000 7) ≤ cb B 450000 7; simp only [cb]; omega))

theorem symEmitAllOps_spec {n : Nat} (c : QuantumCircuit n) (B p w : Nat)
    (hp : p ≤ (encodeQuantumCircuit c).length)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B)
    (hw : w ≤ n) :
    let σ0 := setR (setR (SYMG c) symW w) symWC (n + 1 - w)
    let ops := parseSymOps c.gates
    Runs (encodeQuantumCircuit c) symEmitAllOps σ0 p
      (setR (setR σ0 symT ops.length) symH (SymSubspaceCore.opsHCount ops))
      (encodeQuantumCircuit c).length (cb B 900000 8)
      (E (Wsym c) (symAllOpsNG c w 0 ops)) := by
  intro σ0 ops
  have lb := sym_layout_bounds c
  have hMS : Msym c ≤ Ssym c := by unfold Ssym; omega
  have hLdef : Lsym c = c.gates.length := rfl
  have hMdef : Msym c = n + c.ancillas := rfl
  have hc0 : Clean σ0 := ((SYMG_clean c).setR _ (by decide) _).setR _ (by decide) _
  have hRew : Runs (encodeQuantumCircuit c) .rewind σ0 p σ0 0 (p + 2) [] :=
    ⟨p + 2, Nat.le_refl _, Exec.rewind σ0 p⟩
  have hA1z : σ0 symA1 = 0 := by simp (disch := decide) only [σ0, setR_other]; exact SYMG_hi c _ (by decide)
  have hR1 := readN_spec (w := encodeQuantumCircuit c) B symA1 (by decide) σ0 hc0 hA1z []
    (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) c.ancillas
    (by simp [encodeQuantumCircuit, encodeHeader]) (by omega)
  let p1 := (encodeNat c.ancillas ++ [OutSym.sep]).length
  rw [show ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 = p1 by simp [p1]] at hR1
  have hCl1 := clear_spec (w := encodeQuantumCircuit c) symA1 (setR σ0 symA1 c.ancillas) p1
  rw [setR_setR, setR_of_eq _ _ _ hA1z] at hCl1
  have hR2 := readN_spec (w := encodeQuantumCircuit c) B symA1 (by decide) σ0 hc0 hA1z
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by simp [encodeQuantumCircuit, encodeHeader]) (by have := c.output.isLt; omega)
  let ph := (encodeHeader c.ancillas c.output.val).length
  rw [show p1 + (encodeNat c.output.val).length + 1 = ph by simp [ph, p1, encodeHeader]; omega] at hR2
  have hCl2 := clear_spec (w := encodeQuantumCircuit c) symA1 (setR σ0 symA1 c.output.val) ph
  rw [setR_setR, setR_of_eq _ _ _ hA1z] at hCl2
  have hσ0_fsm : σ0 = symFsmReg c w (0, 0, 0, 0) := by
    funext r
    simp only [symFsmReg]
    by_cases h1 : r = symL4C; · subst h1; simp (disch := decide) only [σ0, setR_other, setR_same]; exact SYMG_hi c _ (by decide)
    by_cases h2 : r = symL4; · subst h2; simp (disch := decide) only [σ0, setR_other, setR_same]; exact SYMG_hi c _ (by decide)
    by_cases h3 : r = symH; · subst h3; simp (disch := decide) only [σ0, setR_other, setR_same]; exact SYMG_hi c _ (by decide)
    by_cases h4 : r = symT; · subst h4; simp (disch := decide) only [σ0, setR_other, setR_same]; exact SYMG_hi c _ (by decide)
    simp [σ0, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
  have hlin7 : 6 * B + 6 ≤ cb B 12 7 :=
    Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hcc7 : ∀ e : Ex NR, e.cc ≤ 100 → e.dd ≤ 2 → cb B e.cc e.dd ≤ cb B 100 7 := fun e hc hd =>
    Nat.le_trans (cb_c hc) (cb_d (by omega))
  -- Scan over c.gates
  have hScan := scan_spec (w := encodeQuantumCircuit c) (m := Msym c) (α := SymFsmState) B 450000 7 (by decide)
    symStepX symStepC symStepT symStepH (symFsmReg c w) (symFsmNx (Msym c)) (symFsmOut c w)
    (symFsmReg_clean c w) (symFsmReg_scan0 c w) (by omega) (symFsmInv c) (symFsmInv_nx c)
    -- hX
    (fun gs st q1 p' hInv => by
      let τ := setR (setR (symFsmReg c w st) rFL 1) rG3 q1.val
      let τ' := setR (setR (symFsmReg c w (symFsmNx (Msym c) (.x q1) st)) rFL 1) rG3 q1.val
      have hτ : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ r = symFsmReg c w st r := fun r e1 _ _ e4 => by
        simp [τ, setR_other _ _ e4, setR_other _ _ e1]
      have hτ' : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ' r = symFsmReg c w (symFsmNx (Msym c) (.x q1) st) r := fun r e1 _ _ e4 => by
        simp [τ', setR_other _ _ e4, setR_other _ _ e1]
      have hSc : τ' rFL = τ rFL ∧ τ' rG1 = τ rG1 ∧ τ' rG2 = τ rG2 ∧ τ' rG3 = τ rG3 := by
        refine ⟨by simp (disch := decide) only [τ, τ', setR_other, setR_same], ?_, ?_, by simp only [τ, τ', setR_same]⟩
        · simp (disch := decide) only [τ, τ', setR_other]; rw [(symFsmReg_scan0 c w _).2.1, (symFsmReg_scan0 c w _).2.1]
        · simp (disch := decide) only [τ, τ', setR_other]; rw [(symFsmReg_scan0 c w _).2.2.1, (symFsmReg_scan0 c w _).2.2.1]
      refine symStep_spec c B p' w (.x q1) gs st _ _ τ τ' hB hInv hτ hτ' hSc (fun hm0 => ?_) (fun hm1 => ?_)
      · -- mode 0, X
        rcases st with ⟨mode, sk, t, hcnt⟩; dsimp only at hm0; subst hm0
        have hsk0 : sk = 0 := hInv.2.2.2.1 (by simp)
        have hctx : SymCtx c τ := symFsm_ctx c w (0, sk, t, hcnt) τ rfl hsk0 hτ
        have htlt : t < Lsym c := by have := hInv.2.2.2.2.2.1; dsimp only at this; simp at this; omega
        have hIf := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.const 2) (.reg rM))
          (.seq symEmitAllX (.seq (.inc symT) (.seq (setE symL4 (.const 2)) (setE symL4C (.sub (.reg rM) (.const 1))))))
          (setE symL4 (.const 3)) τ τ' p' p' (cb B 30000 7) (symFsmOut c w (.x q1) (0, sk, t, hcnt))
          (hctx.clean rCF (by decide)) (fun r hr => hctx.clean r (sym_tmps_sub_scratch r hr))
          (by decide) (by decide) (by simp [Ex.AllLe, hctx.global_eq.2.2.2.2.1]; omega)
          (fun h2 => by
            simp [Ex.eval, hctx.global_eq.2.2.2.2.1] at h2
            have hm2 : 2 ≤ Msym c := by omega
            have hX := symEmitAllX_spec c B p' τ hB hctx
              (by rw [hτ symW (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]; exact hw)
              (by rw [hτ symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]; exact htlt)
            have hInc : Runs (encodeQuantumCircuit c) (.inc symT) τ p' (setR τ symT (t + 1)) p' 1 [] := by
              have h := Runs.inc (w := encodeQuantumCircuit c) symT τ p'
              have : τ symT = t := by rw [hτ symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
              rw [this] at h; exact h
            let τ1 := setR τ symT (t + 1)
            have hc1 : Clean τ1 := hctx.clean.setR _ (by decide) _
            have hS4 := setE_to (w := encodeQuantumCircuit c) B symL4 (by decide) (.const 2) (by decide) τ1 p' hc1
              (by simp [Ex.AllLe]; omega) (by simp (disch := decide) only [τ1, setR_other, hctx.hL4]) 2 rfl (by decide)
            let τ2 := setR τ1 symL4 2
            have hc2 : Clean τ2 := hc1.setR _ (by decide) _
            have hS4C := setE_to (w := encodeQuantumCircuit c) B symL4C (by decide) (.sub (.reg rM) (.const 1)) (by decide) τ2 p' hc2
              (by simp (disch := decide) only [Ex.AllLe, τ2, τ1, setR_other, hctx.global_eq.2.2.2.2.1]; omega)
              (by simp (disch := decide) only [τ2, τ1, setR_other, hctx.hL4C])
              (Msym c - 1) (by simp (disch := decide) only [Ex.eval, τ2, τ1, setR_other, hctx.global_eq.2.2.2.2.1]) (by decide)
            have hEq : setR τ2 symL4C (Msym c - 1) = τ' := symFsm_ext c w (symFsmNx (Msym c) (.x q1) (0, sk, t, hcnt)) τ τ' _ hτ' hSc
              (fun r e1 e2 e3 e4 => by
                simp only [symFsmNx, hm2, ↓reduceIte, symFsmReg, τ2, τ1]
                by_cases r1 : r = symL4C; · subst r1; simp [setR_same]
                by_cases r2 : r = symL4; · subst r2; simp (disch := decide) only [setR_other, setR_same]
                by_cases r4 : r = symH; · subst r4; simp (disch := decide) only [setR_other, setR_same]; rw [hτ symH (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
                by_cases r3 : r = symT; · subst r3; simp (disch := decide) only [setR_other, setR_same]
                rw [setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r3, hτ r e1 e2 e3 e4]
                simp [symFsmReg, setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r4, setR_other _ _ r3])
              (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [τ2, τ1, setR_other])
            rw [hEq] at hS4C
            refine ((hX.seq (hInc.seq (hS4.seq hS4C))).mono ?_).out ?_
            · have d1 := cb_d (B := B) (c := 15000) (d := 5) (d' := 7) (by decide)
              have d2 := cb_d (B := B) (c := 620) (d := 2) (d' := 7) (by decide)
              have d3 := le_cb B 2 7
              simp only [cb] at d1 d2 d3 ⊢; omega
            · have hW' : τ symW = w := by rw [hτ symW (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
              have hT' : τ symT = t := by rw [hτ symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
              simp [symFsmOut, hm2, hW', hT'])
          (fun hlt2 => by
            simp [Ex.eval, hctx.global_eq.2.2.2.2.1] at hlt2
            have hm2 : ¬ 2 ≤ Msym c := by omega
            have hS4 := setE_to (w := encodeQuantumCircuit c) B symL4 (by decide) (.const 3) (by decide) τ p' hctx.clean
              (by simp [Ex.AllLe]; omega) hctx.hL4 3 rfl (by decide)
            have hEq : setR τ symL4 3 = τ' := symFsm_ext c w (symFsmNx (Msym c) (.x q1) (0, sk, t, hcnt)) τ τ' _ hτ' hSc
              (fun r e1 e2 e3 e4 => by
                simp only [symFsmNx, hm2, ↓reduceIte, symFsmReg]
                by_cases r1 : r = symL4; · subst r1; simp (disch := decide) only [setR_same, setR_other]
                by_cases r2 : r = symL4C; · subst r2; simp [setR_other _ _ r1, setR_same, hctx.hL4C]
                rw [setR_other _ _ r1, hτ r e1 e2 e3 e4]; simp [symFsmReg, setR_other _ _ r1, setR_other _ _ r2])
              (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other])
            rw [hEq] at hS4
            exact (hS4.mono (Nat.le_trans (cb_c (c' := 30000) (by decide)) (cb_d (d' := 7) (by decide)))).out (by simp [symFsmOut, hm2]))
        have d1 := hcc7 (.sub (.const 2) (.reg rM)) (by decide) (by decide)
        exact hIf.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin7 (Nat.le_refl _)))
          (by simp only [cb]; omega))
      · -- mode 1, X -> symAllZ
        rcases st with ⟨mode, sk, t, hcnt⟩; dsimp only at hm1; subst hm1
        have hsk0 : sk = 0 := hInv.2.2.2.1 (by simp)
        have htlt : t < Lsym c := by have := hInv.2.2.2.2.2.1; dsimp only at this; simp at this; omega
        have hDec : Runs (encodeQuantumCircuit c) (.dec symL4) τ p' (setR τ symL4 0) p' 2 [] := by
          have h := Runs.dec (w := encodeQuantumCircuit c) symL4 τ p'
          have : τ symL4 = 1 := by rw [hτ symL4 (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
          rw [this] at h; exact h
        let τ0 := setR τ symL4 0
        have hτ0 : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ0 r = symFsmReg c w (0, sk, t, hcnt) r := fun r e1 e2 e3 e4 => by
          by_cases r1 : r = symL4
          · subst r1; simp (disch := decide) only [τ0, setR_same, symFsmReg, setR_other]
          · by_cases r0 : r = symL4C
            · subst r0; simp (disch := decide) only [τ0, setR_other]; rw [hτ symL4C (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_same]
            · simp only [τ0, setR_other _ _ r1]; rw [hτ r e1 e2 e3 e4]; simp [symFsmReg, setR_other _ _ r0, setR_other _ _ r1]
        have hctx0 : SymCtx c τ0 := symFsm_ctx c w (0, sk, t, hcnt) τ0 rfl hsk0 hτ0
        have hZ := symEmitDiag_spec c B p' 0 τ0 hB hctx0
          (by rw [hτ0 symW (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]; exact hw)
          (by rw [hτ0 symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]; exact htlt)
        have hInc : Runs (encodeQuantumCircuit c) (.inc symT) τ0 p' (setR τ0 symT (t + 1)) p' 1 [] := by
          have h := Runs.inc (w := encodeQuantumCircuit c) symT τ0 p'
          have : τ0 symT = t := by rw [hτ0 symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
          rw [this] at h; exact h
        let τ1 := setR τ0 symT (t + 1)
        have hc1 : Clean τ1 := hctx0.clean.setR _ (by decide) _
        have hS4 := setE_to (w := encodeQuantumCircuit c) B symL4 (by decide) (.const 2) (by decide) τ1 p' hc1
          (by simp [Ex.AllLe]; omega) (by simp (disch := decide) only [τ1, setR_other, hctx0.hL4]) 2 rfl (by decide)
        let τ2 := setR τ1 symL4 2
        have hc2 : Clean τ2 := hc1.setR _ (by decide) _
        have hS4C := setE_to (w := encodeQuantumCircuit c) B symL4C (by decide) (.sub (.mul (.const 3) (.reg rM)) (.const 2)) (by decide) τ2 p' hc2
          (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ2, τ1, setR_other, hctx0.global_eq.2.2.2.2.1]; omega)
          (by simp (disch := decide) only [τ2, τ1, setR_other, hctx0.hL4C])
          (3 * Msym c - 2) (by simp (disch := decide) only [Ex.eval, τ2, τ1, setR_other, hctx0.global_eq.2.2.2.2.1]) (by decide)
        have hEq : setR τ2 symL4C (3 * Msym c - 2) = τ' := symFsm_ext c w (symFsmNx (Msym c) (.x q1) (1, sk, t, hcnt)) τ τ' _ hτ' hSc
          (fun r e1 e2 e3 e4 => by
            simp only [symFsmNx, symFsmReg, τ2, τ1, τ0]
            by_cases r1 : r = symL4C; · subst r1; simp [setR_same]
            by_cases r2 : r = symL4; · subst r2; simp (disch := decide) only [setR_other, setR_same]
            by_cases r4 : r = symH; · subst r4; simp (disch := decide) only [setR_other, setR_same]; rw [hτ symH (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
            by_cases r3 : r = symT; · subst r3; simp (disch := decide) only [setR_other, setR_same]
            rw [setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r3, setR_other _ _ r2, hτ r e1 e2 e3 e4]
            simp [symFsmReg, setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r4, setR_other _ _ r3])
          (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [τ2, τ1, τ0, setR_other])
        rw [hEq] at hS4C
        refine ((hDec.seq (hZ.seq (hInc.seq (hS4.seq hS4C)))).mono ?_).out ?_
        · have d1 := cb_d (B := B) (c := 90000) (d := 5) (d' := 7) (by decide)
          have d2 := cb_d (B := B) (c := 620) (d := 2) (d' := 7) (by decide)
          have d3 := le_cb B 2 7
          simp only [cb] at d1 d2 d3 ⊢; omega
        · have hW' : τ0 symW = w := by rw [hτ0 symW (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
          have hT' : τ0 symT = t := by rw [hτ0 symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
          simp [symFsmOut, hW', hT'])
    -- hC
    (fun gs st c1 t1 h1 p' hInv => by
      let τ := setR (setR (setR (symFsmReg c w st) rFL 1) rG1 c1.val) rG3 t1.val
      let τ' := setR (setR (setR (symFsmReg c w (symFsmNx (Msym c) (.cnot c1 t1 h1) st)) rFL 1) rG1 c1.val) rG3 t1.val
      have hτ : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ r = symFsmReg c w st r := fun r e1 e2 _ e4 => by
        simp [τ, setR_other _ _ e4, setR_other _ _ e2, setR_other _ _ e1]
      have hτ' : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ' r = symFsmReg c w (symFsmNx (Msym c) (.cnot c1 t1 h1) st) r := fun r e1 e2 _ e4 => by
        simp [τ', setR_other _ _ e4, setR_other _ _ e2, setR_other _ _ e1]
      have hSc : τ' rFL = τ rFL ∧ τ' rG1 = τ rG1 ∧ τ' rG2 = τ rG2 ∧ τ' rG3 = τ rG3 := by
        refine ⟨by simp (disch := decide) only [τ, τ', setR_other, setR_same], by simp (disch := decide) only [τ, τ', setR_other, setR_same], ?_, by simp only [τ, τ', setR_same]⟩
        simp (disch := decide) only [τ, τ', setR_other]; rw [(symFsmReg_scan0 c w _).2.2.1, (symFsmReg_scan0 c w _).2.2.1]
      refine symStep_spec c B p' w (.cnot c1 t1 h1) gs st _ _ τ τ' hB hInv hτ hτ' hSc (fun hm0 => ?_) (fun hm1 => ?_)
      · rcases st with ⟨mode, sk, t, hcnt⟩; dsimp only at hm0; subst hm0
        have hsk0 : sk = 0 := hInv.2.2.2.1 (by simp)
        have hctx : SymCtx c τ := symFsm_ctx c w (0, sk, t, hcnt) τ rfl hsk0 hτ
        have hS4 := setE_to (w := encodeQuantumCircuit c) B symL4 (by decide) (.const 3) (by decide) τ p' hctx.clean
          (by simp [Ex.AllLe]; omega) hctx.hL4 3 rfl (by decide)
        have hEq : setR τ symL4 3 = τ' := symFsm_ext c w (symFsmNx (Msym c) (.cnot c1 t1 h1) (0, sk, t, hcnt)) τ τ' _ hτ' hSc
          (fun r e1 e2 e3 e4 => by
            simp only [symFsmNx, symFsmReg]
            by_cases r1 : r = symL4; · subst r1; simp (disch := decide) only [setR_same, setR_other]
            by_cases r2 : r = symL4C; · subst r2; simp [setR_other _ _ r1, setR_same, hctx.hL4C]
            rw [setR_other _ _ r1, hτ r e1 e2 e3 e4]; simp [symFsmReg, setR_other _ _ r1, setR_other _ _ r2])
          (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other])
        rw [hEq] at hS4
        exact hS4.mono (Nat.le_trans (cb_c (c' := 400000) (by decide)) (cb_d (d := 2) (d' := 7) (by decide)))
      · rcases st with ⟨mode, sk, t, hcnt⟩; dsimp only at hm1; subst hm1
        have hsk0 : sk = 0 := hInv.2.2.2.1 (by simp)
        have htlt : t < Lsym c := by have := hInv.2.2.2.2.2.1; dsimp only at this; simp at this; omega
        have hDec : Runs (encodeQuantumCircuit c) (.dec symL4) τ p' (setR τ symL4 0) p' 2 [] := by
          have h := Runs.dec (w := encodeQuantumCircuit c) symL4 τ p'
          have : τ symL4 = 1 := by rw [hτ symL4 (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
          rw [this] at h; exact h
        let τ0 := setR τ symL4 0
        have hτ0 : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ0 r = symFsmReg c w (0, sk, t, hcnt) r := fun r e1 e2 e3 e4 => by
          by_cases r1 : r = symL4
          · subst r1; simp (disch := decide) only [τ0, setR_same, symFsmReg, setR_other]
          · by_cases r0 : r = symL4C
            · subst r0; simp (disch := decide) only [τ0, setR_other]; rw [hτ symL4C (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_same]
            · simp only [τ0, setR_other _ _ r1]; rw [hτ r e1 e2 e3 e4]; simp [symFsmReg, setR_other _ _ r0, setR_other _ _ r1]
        have hctx0 : SymCtx c τ0 := symFsm_ctx c w (0, sk, t, hcnt) τ0 rfl hsk0 hτ0
        have hCZ := symEmitDiag_spec c B p' 1 τ0 hB hctx0
          (by rw [hτ0 symW (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]; exact hw)
          (by rw [hτ0 symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]; exact htlt)
        have hInc : Runs (encodeQuantumCircuit c) (.inc symT) τ0 p' (setR τ0 symT (t + 1)) p' 1 [] := by
          have h := Runs.inc (w := encodeQuantumCircuit c) symT τ0 p'
          have : τ0 symT = t := by rw [hτ0 symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
          rw [this] at h; exact h
        let τ1 := setR τ0 symT (t + 1)
        have hc1 : Clean τ1 := hctx0.clean.setR _ (by decide) _
        have hS4 := setE_to (w := encodeQuantumCircuit c) B symL4 (by decide) (.const 2) (by decide) τ1 p' hc1
          (by simp [Ex.AllLe]; omega) (by simp (disch := decide) only [τ1, setR_other, hctx0.hL4]) 2 rfl (by decide)
        let τ2 := setR τ1 symL4 2
        have hc2 : Clean τ2 := hc1.setR _ (by decide) _
        have hS4C := setE_to (w := encodeQuantumCircuit c) B symL4C (by decide) (.sub (.mul (.const 3) (.reg symCH2)) (.const 2)) (by decide) τ2 p' hc2
          (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ2, τ1, setR_other, hctx0.global_eq.2.2.2.1]; omega)
          (by simp (disch := decide) only [τ2, τ1, setR_other, hctx0.hL4C])
          (3 * choose2 (Msym c) - 2) (by simp (disch := decide) only [Ex.eval, τ2, τ1, setR_other, hctx0.global_eq.2.2.2.1]) (by decide)
        have hEq : setR τ2 symL4C (3 * choose2 (Msym c) - 2) = τ' := symFsm_ext c w (symFsmNx (Msym c) (.cnot c1 t1 h1) (1, sk, t, hcnt)) τ τ' _ hτ' hSc
          (fun r e1 e2 e3 e4 => by
            simp only [symFsmNx, symFsmReg, τ2, τ1, τ0]
            by_cases r1 : r = symL4C; · subst r1; simp [setR_same]
            by_cases r2 : r = symL4; · subst r2; simp (disch := decide) only [setR_other, setR_same]
            by_cases r4 : r = symH; · subst r4; simp (disch := decide) only [setR_other, setR_same]; rw [hτ symH (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
            by_cases r3 : r = symT; · subst r3; simp (disch := decide) only [setR_other, setR_same]
            rw [setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r3, setR_other _ _ r2, hτ r e1 e2 e3 e4]
            simp [symFsmReg, setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r4, setR_other _ _ r3])
          (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [τ2, τ1, τ0, setR_other])
        rw [hEq] at hS4C
        refine ((hDec.seq (hCZ.seq (hInc.seq (hS4.seq hS4C)))).mono ?_).out ?_
        · have d1 := cb_d (B := B) (c := 90000) (d := 5) (d' := 7) (by decide)
          have d2 := cb_d (B := B) (c := 620) (d := 2) (d' := 7) (by decide)
          have d3 := le_cb B 2 7
          simp only [cb] at d1 d2 d3 ⊢; omega
        · have hW' : τ0 symW = w := by rw [hτ0 symW (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
          have hT' : τ0 symT = t := by rw [hτ0 symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
          simp [symFsmOut, hW', hT'])
    -- hT
    (fun gs st c1 c2 t1 h1 h2 p' hInv => by
      let τ := setR (setR (setR (setR (symFsmReg c w st) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t1.val
      let τ' := setR (setR (setR (setR (symFsmReg c w (symFsmNx (Msym c) (.toffoli c1 c2 t1 h1 h2) st)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t1.val
      have hτ : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ r = symFsmReg c w st r := fun r e1 e2 e3 e4 => by
        simp [τ, setR_other _ _ e4, setR_other _ _ e3, setR_other _ _ e2, setR_other _ _ e1]
      have hτ' : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ' r = symFsmReg c w (symFsmNx (Msym c) (.toffoli c1 c2 t1 h1 h2) st) r := fun r e1 e2 e3 e4 => by
        simp [τ', setR_other _ _ e4, setR_other _ _ e3, setR_other _ _ e2, setR_other _ _ e1]
      have hSc : τ' rFL = τ rFL ∧ τ' rG1 = τ rG1 ∧ τ' rG2 = τ rG2 ∧ τ' rG3 = τ rG3 := by
        refine ⟨by simp (disch := decide) only [τ, τ', setR_other, setR_same], by simp (disch := decide) only [τ, τ', setR_other, setR_same], by simp (disch := decide) only [τ, τ', setR_other, setR_same], by simp only [τ, τ', setR_same]⟩
      refine symStep_spec c B p' w (.toffoli c1 c2 t1 h1 h2) gs st _ _ τ τ' hB hInv hτ hτ' hSc (fun hm0 => ?_) (fun hm1 => ?_)
      · rcases st with ⟨mode, sk, t, hcnt⟩; dsimp only at hm0; subst hm0
        have hsk0 : sk = 0 := hInv.2.2.2.1 (by simp)
        have hctx : SymCtx c τ := symFsm_ctx c w (0, sk, t, hcnt) τ rfl hsk0 hτ
        have hS4 := setE_to (w := encodeQuantumCircuit c) B symL4 (by decide) (.const 3) (by decide) τ p' hctx.clean
          (by simp [Ex.AllLe]; omega) hctx.hL4 3 rfl (by decide)
        have hEq : setR τ symL4 3 = τ' := symFsm_ext c w (symFsmNx (Msym c) (.toffoli c1 c2 t1 h1 h2) (0, sk, t, hcnt)) τ τ' _ hτ' hSc
          (fun r e1 e2 e3 e4 => by
            simp only [symFsmNx, symFsmReg]
            by_cases r1 : r = symL4; · subst r1; simp (disch := decide) only [setR_same, setR_other]
            by_cases r2 : r = symL4C; · subst r2; simp [setR_other _ _ r1, setR_same, hctx.hL4C]
            rw [setR_other _ _ r1, hτ r e1 e2 e3 e4]; simp [symFsmReg, setR_other _ _ r1, setR_other _ _ r2])
          (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other])
        rw [hEq] at hS4
        exact hS4.mono (Nat.le_trans (cb_c (c' := 400000) (by decide)) (cb_d (d := 2) (d' := 7) (by decide)))
      · rcases st with ⟨mode, sk, t, hcnt⟩; dsimp only at hm1; subst hm1
        have hsk0 : sk = 0 := hInv.2.2.2.1 (by simp)
        have htlt : t < Lsym c := by have := hInv.2.2.2.2.2.1; dsimp only at this; simp at this; omega
        have hclean : Clean τ := fun s hs => by
          have hns : s ≠ rFL ∧ s ≠ rG1 ∧ s ≠ rG2 ∧ s ≠ rG3 := by revert s hs; decide
          rw [hτ s hns.1 hns.2.1 hns.2.2.1 hns.2.2.2]; exact symFsmReg_clean c w _ s hs
        have hτM : τ rM = Msym c := by rw [hτ rM (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other]; rfl
        have hIf := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.const 3) (.reg rM))
          (.seq (.dec symL4) (.seq (symEmitDiag 2) (.seq (.inc symT) (.seq (setE symL4 (.const 2)) (setE symL4C (.sub (.mul (.const 3) (.reg symCH3)) (.const 2)))))))
          (.seq (.inc symL4) (.inc symL4)) τ τ' p' p' (cb B 100000 7) (symFsmOut c w (.toffoli c1 c2 t1 h1 h2) (1, sk, t, hcnt))
          (hclean rCF (by decide)) (fun r hr => hclean r (sym_tmps_sub_scratch r hr))
          (by decide) (by decide) (by simp [Ex.AllLe, hτM]; omega)
          (fun h3 => by
            simp [Ex.eval, hτM] at h3
            have hm3 : 3 ≤ Msym c := by omega
            have hDec : Runs (encodeQuantumCircuit c) (.dec symL4) τ p' (setR τ symL4 0) p' 2 [] := by
              have h := Runs.dec (w := encodeQuantumCircuit c) symL4 τ p'
              have : τ symL4 = 1 := by rw [hτ symL4 (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
              rw [this] at h; exact h
            let τ0 := setR τ symL4 0
            have hτ0 : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ0 r = symFsmReg c w (0, sk, t, hcnt) r := fun r e1 e2 e3 e4 => by
              by_cases r1 : r = symL4
              · subst r1; simp (disch := decide) only [τ0, setR_same, symFsmReg, setR_other]
              · by_cases r0 : r = symL4C
                · subst r0; simp (disch := decide) only [τ0, setR_other]; rw [hτ symL4C (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_same]
                · simp only [τ0, setR_other _ _ r1]; rw [hτ r e1 e2 e3 e4]; simp [symFsmReg, setR_other _ _ r0, setR_other _ _ r1]
            have hctx0 : SymCtx c τ0 := symFsm_ctx c w (0, sk, t, hcnt) τ0 rfl hsk0 hτ0
            have hCCZ := symEmitDiag_spec c B p' 2 τ0 hB hctx0
              (by rw [hτ0 symW (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]; exact hw)
              (by rw [hτ0 symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]; exact htlt)
            have hInc : Runs (encodeQuantumCircuit c) (.inc symT) τ0 p' (setR τ0 symT (t + 1)) p' 1 [] := by
              have h := Runs.inc (w := encodeQuantumCircuit c) symT τ0 p'
              have : τ0 symT = t := by rw [hτ0 symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
              rw [this] at h; exact h
            let τ1 := setR τ0 symT (t + 1)
            have hc1 : Clean τ1 := hctx0.clean.setR _ (by decide) _
            have hS4 := setE_to (w := encodeQuantumCircuit c) B symL4 (by decide) (.const 2) (by decide) τ1 p' hc1
              (by simp [Ex.AllLe]; omega) (by simp (disch := decide) only [τ1, setR_other, hctx0.hL4]) 2 rfl (by decide)
            let τ2 := setR τ1 symL4 2
            have hc2 : Clean τ2 := hc1.setR _ (by decide) _
            have hS4C := setE_to (w := encodeQuantumCircuit c) B symL4C (by decide) (.sub (.mul (.const 3) (.reg symCH3)) (.const 2)) (by decide) τ2 p' hc2
              (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ2, τ1, setR_other, hctx0.global_eq.2.2.2.2.2.2.2.2.2.1]; omega)
              (by simp (disch := decide) only [τ2, τ1, setR_other, hctx0.hL4C])
              (3 * choose3 (Msym c) - 2) (by simp (disch := decide) only [Ex.eval, τ2, τ1, setR_other, hctx0.global_eq.2.2.2.2.2.2.2.2.2.1]) (by decide)
            have hEq : setR τ2 symL4C (3 * choose3 (Msym c) - 2) = τ' := symFsm_ext c w (symFsmNx (Msym c) (.toffoli c1 c2 t1 h1 h2) (1, sk, t, hcnt)) τ τ' _ hτ' hSc
              (fun r e1 e2 e3 e4 => by
                simp only [symFsmNx, hm3, ↓reduceIte, symFsmReg, τ2, τ1, τ0]
                by_cases r1 : r = symL4C; · subst r1; simp [setR_same]
                by_cases r2 : r = symL4; · subst r2; simp (disch := decide) only [setR_other, setR_same]
                by_cases r4 : r = symH; · subst r4; simp (disch := decide) only [setR_other, setR_same]; rw [hτ symH (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
                by_cases r3 : r = symT; · subst r3; simp (disch := decide) only [setR_other, setR_same]
                rw [setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r3, setR_other _ _ r2, hτ r e1 e2 e3 e4]
                simp [symFsmReg, setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r4, setR_other _ _ r3])
              (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [τ2, τ1, τ0, setR_other])
            rw [hEq] at hS4C
            refine ((hDec.seq (hCCZ.seq (hInc.seq (hS4.seq hS4C)))).mono ?_).out ?_
            · have d1 := cb_d (B := B) (c := 90000) (d := 5) (d' := 7) (by decide)
              have d2 := cb_d (B := B) (c := 620) (d := 2) (d' := 7) (by decide)
              have d3 := le_cb B 2 7
              simp only [cb] at d1 d2 d3 ⊢; omega
            · have hW' : τ0 symW = w := by rw [hτ0 symW (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
              have hT' : τ0 symT = t := by rw [hτ0 symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
              simp [symFsmOut, hm3, hW', hT'])
          (fun hlt3 => by
            simp [Ex.eval, hτM] at hlt3
            have hm3 : ¬ 3 ≤ Msym c := by omega
            have hI1 := Runs.inc (w := encodeQuantumCircuit c) symL4 τ p'
            have hI2 := Runs.inc (w := encodeQuantumCircuit c) symL4 (setR τ symL4 (τ symL4 + 1)) p'
            have hτL4 : τ symL4 = 1 := by rw [hτ symL4 (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
            have hEq : setR (setR τ symL4 (τ symL4 + 1)) symL4 (setR τ symL4 (τ symL4 + 1) symL4 + 1) = τ' :=
              symFsm_ext c w (symFsmNx (Msym c) (.toffoli c1 c2 t1 h1 h2) (1, sk, t, hcnt)) τ τ' _ hτ' hSc
                (fun r e1 e2 e3 e4 => by
                  simp only [symFsmNx, hm3, ↓reduceIte, symFsmReg, setR_setR, setR_same, hτL4]
                  by_cases r1 : r = symL4; · subst r1; simp (disch := decide) only [setR_same, setR_other]
                  by_cases r2 : r = symL4C
                  · subst r2; rw [setR_other _ _ r1, hτ symL4C (by decide) (by decide) (by decide) (by decide)]
                    simp (disch := decide) only [symFsmReg, setR_same, hsk0]
                  · rw [setR_other _ _ r1, hτ r e1 e2 e3 e4]; simp [symFsmReg, setR_other _ _ r1, setR_other _ _ r2])
                (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other])
            rw [hEq] at hI2
            exact ((hI1.seq hI2).mono (by have := one_le_pw B 7; simp only [cb]; omega)).out (by simp [symFsmOut, hm3]))
        have d1 := hcc7 (.sub (.const 3) (.reg rM)) (by decide) (by decide)
        exact hIf.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin7 (Nat.le_refl _)))
          (by simp only [cb]; omega)))
    -- hH
    (fun gs st q1 p' hInv => by
      let τ := setR (setR (symFsmReg c w st) rFL 1) rG3 q1.val
      let τ' := setR (setR (symFsmReg c w (symFsmNx (Msym c) (.h q1) st)) rFL 1) rG3 q1.val
      have hτ : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ r = symFsmReg c w st r := fun r e1 _ _ e4 => by
        simp [τ, setR_other _ _ e4, setR_other _ _ e1]
      have hτ' : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ' r = symFsmReg c w (symFsmNx (Msym c) (.h q1) st) r := fun r e1 _ _ e4 => by
        simp [τ', setR_other _ _ e4, setR_other _ _ e1]
      have hSc : τ' rFL = τ rFL ∧ τ' rG1 = τ rG1 ∧ τ' rG2 = τ rG2 ∧ τ' rG3 = τ rG3 := by
        refine ⟨by simp (disch := decide) only [τ, τ', setR_other, setR_same], ?_, ?_, by simp only [τ, τ', setR_same]⟩
        · simp (disch := decide) only [τ, τ', setR_other]; rw [(symFsmReg_scan0 c w _).2.1, (symFsmReg_scan0 c w _).2.1]
        · simp (disch := decide) only [τ, τ', setR_other]; rw [(symFsmReg_scan0 c w _).2.2.1, (symFsmReg_scan0 c w _).2.2.1]
      refine symStep_spec c B p' w (.h q1) gs st _ _ τ τ' hB hInv hτ hτ' hSc (fun hm0 => ?_) (fun hm1 => ?_)
      · rcases st with ⟨mode, sk, t, hcnt⟩; dsimp only at hm0; subst hm0
        have hsk0 : sk = 0 := hInv.2.2.2.1 (by simp)
        have hctx : SymCtx c τ := symFsm_ctx c w (0, sk, t, hcnt) τ rfl hsk0 hτ
        have hIf := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.const 2) (.reg rM))
          (.inc symL4) (setE symL4 (.const 3)) τ τ' p' p' (cb B 1000 7) []
          (hctx.clean rCF (by decide)) (fun r hr => hctx.clean r (sym_tmps_sub_scratch r hr))
          (by decide) (by decide) (by simp [Ex.AllLe, hctx.global_eq.2.2.2.2.1]; omega)
          (fun h2 => by
            simp [Ex.eval, hctx.global_eq.2.2.2.2.1] at h2
            have hm2 : 2 ≤ Msym c := by omega
            have hI := Runs.inc (w := encodeQuantumCircuit c) symL4 τ p'
            rw [hctx.hL4] at hI
            have hEq : setR τ symL4 1 = τ' := symFsm_ext c w (symFsmNx (Msym c) (.h q1) (0, sk, t, hcnt)) τ τ' _ hτ' hSc
              (fun r e1 e2 e3 e4 => by
                simp only [symFsmNx, hm2, ↓reduceIte, symFsmReg]
                by_cases r1 : r = symL4; · subst r1; simp (disch := decide) only [setR_same, setR_other]
                by_cases r2 : r = symL4C; · subst r2; simp [setR_other _ _ r1, setR_same, hctx.hL4C]
                rw [setR_other _ _ r1, hτ r e1 e2 e3 e4]; simp [symFsmReg, setR_other _ _ r1, setR_other _ _ r2])
              (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other])
            rw [hEq] at hI
            exact hI.mono (by have := one_le_pw B 7; simp only [cb]; omega))
          (fun hlt2 => by
            simp [Ex.eval, hctx.global_eq.2.2.2.2.1] at hlt2
            have hm2 : ¬ 2 ≤ Msym c := by omega
            have hS4 := setE_to (w := encodeQuantumCircuit c) B symL4 (by decide) (.const 3) (by decide) τ p' hctx.clean
              (by simp [Ex.AllLe]; omega) hctx.hL4 3 rfl (by decide)
            have hEq : setR τ symL4 3 = τ' := symFsm_ext c w (symFsmNx (Msym c) (.h q1) (0, sk, t, hcnt)) τ τ' _ hτ' hSc
              (fun r e1 e2 e3 e4 => by
                simp only [symFsmNx, hm2, ↓reduceIte, symFsmReg]
                by_cases r1 : r = symL4; · subst r1; simp (disch := decide) only [setR_same, setR_other]
                by_cases r2 : r = symL4C; · subst r2; simp [setR_other _ _ r1, setR_same, hctx.hL4C]
                rw [setR_other _ _ r1, hτ r e1 e2 e3 e4]; simp [symFsmReg, setR_other _ _ r1, setR_other _ _ r2])
              (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other])
            rw [hEq] at hS4
            exact hS4.mono (Nat.le_trans (cb_c (c' := 1000) (by decide)) (cb_d (d' := 7) (by decide))))
        have d1 := hcc7 (.sub (.const 2) (.reg rM)) (by decide) (by decide)
        exact hIf.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin7 (Nat.le_refl _)))
          (by simp only [cb]; omega))
      · rcases st with ⟨mode, sk, t, hcnt⟩; dsimp only at hm1; subst hm1
        have hsk0 : sk = 0 := hInv.2.2.2.1 (by simp)
        have h2M : 2 ≤ Msym c := hInv.2.1 rfl
        have htlt : t < Lsym c := by have := hInv.2.2.2.2.2.1; dsimp only at this; simp at this; omega
        have hDec : Runs (encodeQuantumCircuit c) (.dec symL4) τ p' (setR τ symL4 0) p' 2 [] := by
          have h := Runs.dec (w := encodeQuantumCircuit c) symL4 τ p'
          have : τ symL4 = 1 := by rw [hτ symL4 (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
          rw [this] at h; exact h
        let τ0 := setR τ symL4 0
        have hτ0 : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ0 r = symFsmReg c w (0, sk, t, hcnt) r := fun r e1 e2 e3 e4 => by
          by_cases r1 : r = symL4
          · subst r1; simp (disch := decide) only [τ0, setR_same, symFsmReg, setR_other]
          · by_cases r0 : r = symL4C
            · subst r0; simp (disch := decide) only [τ0, setR_other]; rw [hτ symL4C (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_same]
            · simp only [τ0, setR_other _ _ r1]; rw [hτ r e1 e2 e3 e4]; simp [symFsmReg, setR_other _ _ r0, setR_other _ _ r1]
        have hctx0 : SymCtx c τ0 := symFsm_ctx c w (0, sk, t, hcnt) τ0 rfl hsk0 hτ0
        have hG1z : τ0 rG1 = 0 := by simp (disch := decide) only [τ0, τ, setR_other]; exact (symFsmReg_scan0 c w _).2.1
        have hG2z : τ0 rG2 = 0 := by simp (disch := decide) only [τ0, τ, setR_other]; exact (symFsmReg_scan0 c w _).2.2.1
        have hAllH := symEmitAllH_spec c B p' τ0 hB hctx0
          (by rw [hτ0 symW (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]; exact hw)
          (by rw [hτ0 symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]; exact htlt)
          hG1z hG2z
        have hIncT : Runs (encodeQuantumCircuit c) (.inc symT) τ0 p' (setR τ0 symT (t + 1)) p' 1 [] := by
          have h := Runs.inc (w := encodeQuantumCircuit c) symT τ0 p'
          have : τ0 symT = t := by rw [hτ0 symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
          rw [this] at h; exact h
        let τ1 := setR τ0 symT (t + 1)
        have hIncH : Runs (encodeQuantumCircuit c) (.inc symH) τ1 p' (setR τ1 symH (hcnt + 1)) p' 1 [] := by
          have h := Runs.inc (w := encodeQuantumCircuit c) symH τ1 p'
          have : τ1 symH = hcnt := by
            simp (disch := decide) only [τ1, setR_other]
            rw [hτ0 symH (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
          rw [this] at h; exact h
        let τ2 := setR τ1 symH (hcnt + 1)
        have hc2 : Clean τ2 := (hctx0.clean.setR _ (by decide) _).setR _ (by decide) _
        have hIfM2 := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg rM) (.const 2)) .skip
          (.seq (setE symL4 (.const 2)) (setE symL4C (.sub (.reg rM) (.const 2)))) τ2 τ' p' p' (cb B 2000 7) []
          (hc2 rCF (by decide)) (fun r hr => hc2 r (sym_tmps_sub_scratch r hr))
          (by decide) (by decide) (by simp (disch := decide) only [Ex.AllLe, τ2, τ1, setR_other, hctx0.global_eq.2.2.2.2.1]; omega)
          (fun heq2 => by
            simp (disch := decide) only [Ex.eval, τ2, τ1, setR_other, hctx0.global_eq.2.2.2.2.1] at heq2
            have hm2 : Msym c = 2 := by omega
            have hEq : τ2 = τ' := symFsm_ext c w (symFsmNx (Msym c) (.h q1) (1, sk, t, hcnt)) τ τ' _ hτ' hSc
              (fun r e1 e2 e3 e4 => by
                simp only [symFsmNx, hm2, ↓reduceIte, symFsmReg, τ2, τ1, τ0]
                by_cases r1 : r = symH; · subst r1; simp (disch := decide) only [setR_same, setR_other]
                by_cases r2 : r = symT; · subst r2; simp (disch := decide) only [setR_other _ _ r1, setR_same, setR_other]
                by_cases r3 : r = symL4; · subst r3; simp (disch := decide) only [setR_other _ _ r1, setR_other _ _ r2, setR_same, setR_other]
                by_cases r4 : r = symL4C; · subst r4; simp (disch := decide) only [setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r3, setR_same]; rw [hτ symL4C (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_same, hsk0]
                rw [setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r3, hτ r e1 e2 e3 e4]
                simp [symFsmReg, setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r3, setR_other _ _ r4])
              (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [τ2, τ1, τ0, setR_other])
            rw [hEq]
            exact (Runs.skip (w := encodeQuantumCircuit c) τ' p').mono (by simp only [cb]; omega))
          (fun hne2 => by
            simp (disch := decide) only [Ex.eval, τ2, τ1, setR_other, hctx0.global_eq.2.2.2.2.1] at hne2
            have hm2 : Msym c ≠ 2 := by omega
            have hS4 := setE_to (w := encodeQuantumCircuit c) B symL4 (by decide) (.const 2) (by decide) τ2 p' hc2
              (by simp [Ex.AllLe]; omega) (by simp (disch := decide) only [τ2, τ1, setR_other, hctx0.hL4]) 2 rfl (by decide)
            let τ3 := setR τ2 symL4 2
            have hc3 : Clean τ3 := hc2.setR _ (by decide) _
            have hS4C := setE_to (w := encodeQuantumCircuit c) B symL4C (by decide) (.sub (.reg rM) (.const 2)) (by decide) τ3 p' hc3
              (by simp (disch := decide) only [Ex.AllLe, τ3, τ2, τ1, setR_other, hctx0.global_eq.2.2.2.2.1]; omega)
              (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hctx0.hL4C])
              (Msym c - 2) (by simp (disch := decide) only [Ex.eval, τ3, τ2, τ1, setR_other, hctx0.global_eq.2.2.2.2.1]) (by decide)
            have hEq : setR τ3 symL4C (Msym c - 2) = τ' := symFsm_ext c w (symFsmNx (Msym c) (.h q1) (1, sk, t, hcnt)) τ τ' _ hτ' hSc
              (fun r e1 e2 e3 e4 => by
                simp only [symFsmNx, hm2, ↓reduceIte, symFsmReg, τ3, τ2, τ1, τ0]
                by_cases r1 : r = symL4C; · subst r1; simp [setR_same]
                by_cases r2 : r = symL4; · subst r2; simp (disch := decide) only [setR_other, setR_same]
                by_cases r3 : r = symH; · subst r3; simp (disch := decide) only [setR_other, setR_same]
                by_cases r4 : r = symT; · subst r4; simp (disch := decide) only [setR_other, setR_same]
                rw [setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r3, setR_other _ _ r4, setR_other _ _ r2, hτ r e1 e2 e3 e4]
                simp [symFsmReg, setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r3, setR_other _ _ r4])
              (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [τ3, τ2, τ1, τ0, setR_other])
            rw [hEq] at hS4C
            refine (hS4.seq hS4C).mono ?_
            have d1 := cb_d (B := B) (c := 620) (d := 2) (d' := 7) (by decide)
            simp only [cb] at d1 ⊢; omega)
        refine ((hDec.seq (hAllH.seq (hIncT.seq (hIncH.seq hIfM2)))).mono ?_).out ?_
        · have d1 := hcc7 (.sub (.reg rM) (.const 2)) (by decide) (by decide)
          have d2 := le_cb B 2 7
          simp only [cb] at d1 d2 hlin7 ⊢; omega
        · have hW' : τ0 symW = w := by rw [hτ0 symW (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
          have hT' : τ0 symT = t := by rw [hτ0 symT (by decide) (by decide) (by decide) (by decide)]; simp (disch := decide) only [symFsmReg, setR_other, setR_same]
          simp [symFsmOut, hW', hT'])
    c.gates (0, 0, 0, 0) (encodeHeader c.ancillas c.output.val)
    rfl (by change c.gates.length + 1 ≤ B; have hLg : c.gates.length = Lsym c := rfl; rw [hLg]; omega)
    (by simp [symFsmInv, Lsym]; exact Nat.le_refl _)
  rw [← hσ0_fsm] at hScan
  -- Post-scan EOF mode=1 handler + clear symL4, symL4C
  let stF := scanFold (symFsmNx (Msym c)) c.gates (0, 0, 0, 0)
  have hInvF : symFsmInv c [] stF := by
    have hfold : ∀ (gs : List (QGate (Msym c))) (st : SymFsmState),
        symFsmInv c gs st → symFsmInv c [] (scanFold (symFsmNx (Msym c)) gs st) := by
      intro gs; induction gs with
      | nil => intro st h; exact h
      | cons g rest ih => intro st h; exact ih _ (symFsmInv_nx c g rest st h)
    exact hfold c.gates (0, 0, 0, 0) (by simp [symFsmInv, Lsym]; exact Nat.le_refl _)
  let σF := symFsmReg c w stF
  have hcF : Clean σF := symFsmReg_clean c w stF
  have hσFL4 : σF symL4 = stF.1 := by simp (disch := decide) only [σF, symFsmReg, setR_other, setR_same]
  have hσFL4C : σF symL4C = stF.2.1 := by simp only [σF, symFsmReg, setR_same]
  let σFin := setR (setR (setR (setR σ0 symT (symFsmFinTH stF).1) symH (symFsmFinTH stF).2) symL4 (if stF.1 = 1 then 0 else stF.1)) symL4C stF.2.1
  have hPost : Runs (encodeQuantumCircuit c)
      (ifE (.sub (.reg symL4) (.const 1))
        (ifE (.reg symL4) .skip (.seq (.dec symL4) (.seq symEmitAllH (.seq (.inc symT) (.inc symH)))))
        .skip)
      σF (encodeQuantumCircuit c).length σFin (encodeQuantumCircuit c).length (cb B 360000 7) (symFsmFinOut c w stF) := by
    rcases stF with ⟨mode, sk, t, hcnt⟩
    rcases hInvF with ⟨hm, hm1, hsk1, hsk0, hskB, ht, hh⟩
    dsimp only at hm hm1 hsk1 hsk0 hskB ht hh hσFL4 hσFL4C
    have hIf1 := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg symL4) (.const 1))
      (ifE (.reg symL4) .skip (.seq (.dec symL4) (.seq symEmitAllH (.seq (.inc symT) (.inc symH)))))
      .skip σF σFin (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length (cb B 355000 7)
      (symFsmFinOut c w (mode, sk, t, hcnt))
      (hcF rCF (by decide)) (fun r hr => hcF r (sym_tmps_sub_scratch r hr))
      (by decide) (by decide) (by simp [Ex.AllLe, hσFL4]; omega)
      (fun hle1 => by
        simp [Ex.eval, hσFL4] at hle1
        have hIf0 := ifE_spec (w := encodeQuantumCircuit c) B (.reg symL4) .skip
          (.seq (.dec symL4) (.seq symEmitAllH (.seq (.inc symT) (.inc symH))))
          σF σFin (encodeQuantumCircuit c).length (encodeQuantumCircuit c).length (cb B 352000 7)
          (symFsmFinOut c w (mode, sk, t, hcnt))
          (hcF rCF (by decide)) (fun r hr => hcF r (sym_tmps_sub_scratch r hr))
          (by decide) (by decide) (by simp [Ex.AllLe, hσFL4]; omega)
          (fun hm0 => by
            simp [Ex.eval, hσFL4] at hm0; subst hm0
            have hEq : σF = σFin := by
              funext r; simp only [σF, σFin, σ0, symFsmReg, symFsmFinTH, Nat.zero_ne_one, ↓reduceIte]
            rw [hEq]
            exact ((Runs.skip (w := encodeQuantumCircuit c) σFin _).mono (by simp only [cb]; omega)).out (by simp [symFsmFinOut]))
          (fun hnz0 => by
            simp [Ex.eval, hσFL4] at hnz0
            have hm1' : mode = 1 := by omega
            subst hm1'
            have hskz : sk = 0 := hsk0 (by decide)
            have htlt : t < Lsym c := by simp at ht; omega
            have hDec : Runs (encodeQuantumCircuit c) (.dec symL4) σF (encodeQuantumCircuit c).length (setR σF symL4 0) (encodeQuantumCircuit c).length 2 [] := by
              have h := Runs.dec (w := encodeQuantumCircuit c) symL4 σF (encodeQuantumCircuit c).length
              rw [hσFL4] at h; exact h
            let σF0 := setR σF symL4 0
            have hctxF0 : SymCtx c σF0 := symFsm_ctx c w (0, sk, t, hcnt) σF0 rfl hskz (fun r _ _ _ _ => by
              by_cases r1 : r = symL4
              · subst r1; simp (disch := decide) only [σF0, setR_same, symFsmReg, setR_other]
              · by_cases r0 : r = symL4C
                · subst r0; simp (disch := decide) only [σF0, σF, symFsmReg, setR_other, setR_same]
                · simp [σF0, σF, symFsmReg, setR_other _ _ r0, setR_other _ _ r1])
            have hAllH := symEmitAllH_spec c B (encodeQuantumCircuit c).length σF0 hB hctxF0
              (by simp (disch := decide) only [σF0, σF, symFsmReg, setR_other, setR_same]; exact hw)
              (by simp (disch := decide) only [σF0, σF, symFsmReg, setR_other, setR_same]; exact htlt)
              (by simp (disch := decide) only [σF0, σF, setR_other]; exact (symFsmReg_scan0 c w _).2.1)
              (by simp (disch := decide) only [σF0, σF, setR_other]; exact (symFsmReg_scan0 c w _).2.2.1)
            have hIncT : Runs (encodeQuantumCircuit c) (.inc symT) σF0 (encodeQuantumCircuit c).length (setR σF0 symT (t + 1)) (encodeQuantumCircuit c).length 1 [] := by
              have h := Runs.inc (w := encodeQuantumCircuit c) symT σF0 (encodeQuantumCircuit c).length
              have : σF0 symT = t := by simp (disch := decide) only [σF0, σF, symFsmReg, setR_other, setR_same]
              rw [this] at h; exact h
            let σF1 := setR σF0 symT (t + 1)
            have hIncH : Runs (encodeQuantumCircuit c) (.inc symH) σF1 (encodeQuantumCircuit c).length (setR σF1 symH (hcnt + 1)) (encodeQuantumCircuit c).length 1 [] := by
              have h := Runs.inc (w := encodeQuantumCircuit c) symH σF1 (encodeQuantumCircuit c).length
              have : σF1 symH = hcnt := by simp (disch := decide) only [σF1, σF0, σF, symFsmReg, setR_other, setR_same]
              rw [this] at h; exact h
            have hEq : setR σF1 symH (hcnt + 1) = σFin := by
              funext r; simp only [σF1, σF0, σF, σFin, σ0, symFsmReg, symFsmFinTH, ↓reduceIte]
              by_cases r1 : r = symL4C; · subst r1; simp (disch := decide) only [setR_same, setR_other]
              by_cases r2 : r = symL4; · subst r2; simp (disch := decide) only [setR_same, setR_other]
              by_cases r3 : r = symH; · subst r3; simp (disch := decide) only [setR_same, setR_other]
              by_cases r4 : r = symT; · subst r4; simp (disch := decide) only [setR_same, setR_other]
              simp [setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r3, setR_other _ _ r4]
            rw [hEq] at hIncH
            refine ((hDec.seq (hAllH.seq (hIncT.seq hIncH))).mono ?_).out ?_
            · have d2 := le_cb B 2 7; simp only [cb] at d2 ⊢; omega
            · simp (disch := decide) only [σF0, σF, symFsmReg, symFsmFinOut, setR_other, setR_same, List.nil_append, List.append_nil])
        have d1 := hcc7 (.reg symL4) (by decide) (by decide)
        exact hIf0.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin7 (Nat.le_refl _)))
          (by show cb B 100 7 + (cb B 12 7 + cb B 352000 7) ≤ cb B 355000 7; simp only [cb]; omega)))
      (fun hgt1 => by
        simp [Ex.eval, hσFL4] at hgt1
        have hne1 : mode ≠ 1 := by omega
        have hEq : σF = σFin := by
          funext r; simp only [σF, σFin, σ0, symFsmReg, symFsmFinTH, hne1, ↓reduceIte]
        rw [hEq]
        exact ((Runs.skip (w := encodeQuantumCircuit c) σFin _).mono (by simp only [cb]; omega)).out
          (by cases mode with | zero => omega | succ m' => cases m' with | zero => omega | succ _ => rfl))
    have d1 := hcc7 (.sub (.reg symL4) (.const 1)) (by decide) (by decide)
    exact hIf1.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin7 (Nat.le_refl _)))
      (by show cb B 100 7 + (cb B 12 7 + cb B 355000 7) ≤ cb B 360000 7; simp only [cb]; omega))
  have hClL4 := clear_spec (w := encodeQuantumCircuit c) symL4 σFin (encodeQuantumCircuit c).length
  have hClL4C := clear_spec (w := encodeQuantumCircuit c) symL4C (setR σFin symL4 0) (encodeQuantumCircuit c).length
  have hEqParse := symFsm_eq_parse c w c.gates.length c.gates c.gates.length 0 0 (Nat.le_refl _) (Nat.le_refl _)
  have hFinEq : setR (setR σFin symL4 0) symL4C 0 = setR (setR σ0 symT ops.length) symH (SymSubspaceCore.opsHCount ops) := by
    have hTH : symFsmFinTH stF = (ops.length, SymSubspaceCore.opsHCount ops) := by
      have := hEqParse.2; simp only [Nat.zero_add] at this; exact this
    funext r
    simp only [σFin, hTH]
    by_cases r1 : r = symL4C; · subst r1; simp (disch := decide) only [σ0, setR_same, setR_other]; exact (SYMG_hi c _ (by decide)).symm
    by_cases r2 : r = symL4; · subst r2; simp (disch := decide) only [σ0, setR_same, setR_other]; exact (SYMG_hi c _ (by decide)).symm
    simp [setR_other _ _ r1, setR_other _ _ r2]
  rw [hFinEq] at hClL4C
  refine ((hRew.seq (hR1.seq (hCl1.seq (hR2.seq (hCl2.seq (hScan.seq (hPost.seq (hClL4.seq hClL4C)))))))).mono ?_).out ?_
  · have d1 : p + 2 ≤ cb B 3 8 := Nat.le_trans (by simpa using cb_lin (B := B) 1 2 (show p ≤ B by omega)) (cb_d (d := 1) (d' := 8) (by decide))
    have d2 := cb_d (B := B) (c := 200) (d := 2) (d' := 8) (by decide)
    have d3 : 6 * (setR σ0 symA1 c.ancillas) symA1 + 2 ≤ cb B 8 8 :=
      Nat.le_trans (cb_lin 6 2 (by simp [setR_same]; omega)) (cb_d (by decide))
    have d4 : 6 * (setR σ0 symA1 c.output.val) symA1 + 2 ≤ cb B 8 8 :=
      Nat.le_trans (cb_lin 6 2 (by simp [setR_same]; have := c.output.isLt; omega)) (cb_d (by decide))
    have d5 : cb B (450000 + 900) (7 + 1) = cb B 450900 8 := rfl
    have d6 := cb_d (B := B) (c := 360000) (d := 7) (d' := 8) (by decide)
    have d7 : 6 * σFin symL4 + 2 ≤ cb B 8 8 :=
      Nat.le_trans (cb_lin 6 2 (by simp (disch := decide) only [σFin, setR_other, setR_same]; have := hInvF.1; split <;> omega)) (cb_d (d' := 8) (by decide))
    have d8 : 6 * (setR σFin symL4 0) symL4C + 2 ≤ cb B 8 8 :=
      Nat.le_trans (cb_lin 6 2 (by simp (disch := decide) only [σFin, setR_other, setR_same]; have := hInvF.2.2.2.2.1; omega)) (cb_d (d' := 8) (by decide))
    rw [d5]; simp only [cb] at d1 d2 d3 d4 d6 d7 d8 ⊢; omega
  · simp only [List.nil_append, List.append_nil]
    exact hEqParse.1

/-! ### Phase 5: Per-Weight Accept-Weight Accumulation & Threshold (`symEmitAccBlock`) -/

private theorem sym_ne_of_le19 {r s : Rg} (hr : r.val ≤ 19) (hs : 20 ≤ s.val) : r ≠ s := by
  intro h; subst h; omega

private theorem sym_opsHCount_le_length {m : Nat} (ops : List (SymOp m)) :
    SymSubspaceCore.opsHCount ops ≤ ops.length := by
  induction ops with
  | nil => simp [SymSubspaceCore.opsHCount]
  | cons op rest ih => cases op <;> simp [SymSubspaceCore.opsHCount] <;> omega

private abbrev eAccBase (bOut : Bool) : Ex NR :=
  if bOut then .add (.add eWBase (.mul (.add (.reg cwL) (.const 1)) (.reg symSTEP))) (.reg symACC)
  else .add eWBase (.mul (.add (.reg cwL) (.const 1)) (.reg symSTEP))

private abbrev eAccCell : Ex NR :=
  .add (.add (.mul (.const 3) (.reg symMULS)) (.reg cwB)) (.reg cwC)

private abbrev eBinBase : Ex NR :=
  .add (.add (.add (.reg cwB) (.mul (.add (.reg rN) (.const 1)) (.add (.reg rN) (.const 1)))) (.reg rN)) (.const 1)

private abbrev e2BB : Ex NR := .mul (.mul (.const 2) (.reg cwB)) (.reg cwB)

private def symAdvG3 : Stmt NR :=
  .seq (setE symA1 (.add (.reg rG3) (.reg symMULS)))
    (.seq (clear rG3) (.seq (setE rG3 (.reg symA1)) (clear symA1)))

private def symSetBinRegs (bOut : Bool) : Stmt NR :=
  let setPair (eR1 eK1 eR2 eK2 : Ex NR) : Stmt NR :=
    .seq (setE symA1 (.add (.mul eR1 (.reg symS)) eK1))
      (.seq (setE rG1 (.add eBinBase (.mul (.reg symA1) (.reg cwB))))
        (.seq (clear symA1)
          (.seq (setE symA1 (.add (.mul eR2 (.reg symS)) eK2))
            (.seq (setE rG2 (.add eBinBase (.mul (.reg symA1) (.reg cwB))))
              (clear symA1)))))
  if bOut then
    ifE (.sub (.const 1) (.reg symL1))
      (ifE (.sub (.reg symL1) (.reg symW))
        (ifE (.sub (.reg symL2) (.sub (.reg rM) (.reg symW)))
          (setPair (.sub (.reg symW) (.const 1)) (.sub (.reg symL1) (.const 1))
                   (.sub (.reg rM) (.reg symW)) (.reg symL2))
          .skip)
        .skip)
      .skip
  else
    ifE (.sub (.reg symL1) (.reg symW))
      (ifE (.sub (.const 1) (.reg symL2))
        (ifE (.sub (.reg symL2) (.sub (.reg rM) (.reg symW)))
          (setPair (.reg symW) (.reg symL1)
                   (.sub (.sub (.reg rM) (.reg symW)) (.const 1)) (.sub (.reg symL2) (.const 1)))
          .skip)
        .skip)
      .skip

/-- Emit `symAccBlockNG c w T H bOut` for the current weight `w = σ symW`,
    op count `T = σ symT`, and Hadamard count `H = σ symH`. -/
private def symEmitAccCellTail (bOut : Bool) : Stmt NR :=
  let eB : Ex NR := eAccBase bOut
  let ePrevAcc : Ex NR := .sub (.reg rG3) (.add (.add (.mul (.const 2) (.reg symMULS)) (.reg cwB)) (.reg cwC))
  let eMul3Out : Ex NR := .add (.reg rG3) e2BB
  let eNextAcc : Ex NR := .add (.reg rG3) (.reg symMULS)
  let eAddCar  : Ex NR := .add (.add (.reg rG3) (.reg symMULS)) (.reg cwB)
  .seq (setE rG1 (.add (.reg rG3) e2BB))
    (.seq (setE rG2 (.add (.sub (.reg rG3) (.reg symMULS)) e2BB))
      (.seq symAdvG3
        (.seq symEmitMulReg
          (.seq (clear rG2)
            (.seq (clear rG1)
              (.seq (ifE (.reg rFL)
                      (symEmitAddSubEx false eB eMul3Out eNextAcc eAddCar)
                      (symEmitAddSubEx false ePrevAcc eMul3Out eNextAcc eAddCar))
                (.seq (clear rG3) (clear rFL))))))))

private def symEmitAccCell (bOut : Bool) : Stmt NR :=
  let eB : Ex NR := eAccBase bOut
  .seq (setE rFL (.add (.mul (.reg symL1) (.reg symS)) (.reg symL2)))
    (.seq (setE rG3 (.add (.add eB (.reg cwB)) (.mul (.reg rFL) eAccCell)))
      (.seq (setE rG1 (.add eTabBase (.mul (.reg rFL) (.reg cwB))))
        (.seq (setE rG2 (.reg rG1))
          (.seq symEmitMulReg
            (.seq (clear rG2)
              (.seq (clear rG1)
                (.seq symAdvG3
                  (.seq (symSetBinRegs bOut)
                    (.seq symEmitMulReg
                      (.seq (clear rG2)
                        (.seq (clear rG1)
                          (symEmitAccCellTail bOut))))))))))))

def symEmitAccBlock (bOut : Bool) : Stmt NR :=
  let eB : Ex NR := eAccBase bOut
  let eTail : Ex NR := .add (.add eB (.reg cwB)) (.mul (.reg cwCELLS) eAccCell)
  let cellBody : Stmt NR := symEmitAccCell bOut
  let eLastAcc : Ex NR := .sub (.reg rG3) (.add (.reg cwB) (.reg cwC))
  let eThreeAcc : Ex NR := .add (.reg rG3) (.reg cwB)
  let eThresh : Ex NR := .add (.reg rG3) (.mul (.const 2) (.reg cwB))
  let eDiff : Ex NR := .add (.reg rG3) (.mul (.const 3) (.reg cwB))
  let eCar0 : Ex NR := .add (.reg rG3) (.mul (.const 4) (.reg cwB))
  let eAns : Ex NR := .add eCar0 (.mul (.const 4) (.reg cwC))
  let eMH : Ex NR := .mul (.reg rM) (.reg symH)
  let tailBody : Stmt NR :=
    .seq (setE rG3 eTail)
      (.seq (symEmitAddSubEx false eLastAcc eLastAcc (.reg rG3) eCar0)
        (.seq (symEmitAddSubEx false (.reg rG3) eLastAcc eThreeAcc (.add eCar0 (.reg cwC)))
          (.seq (ifE (.sub (.add eMH (.const 2)) (.reg cwB))
                  (notM (.add eThresh (.add eMH (.const 1))))
                  .skip)
            (.seq (symEmitAddSubEx true eThreeAcc eThresh eDiff (.add eCar0 (.mul (.const 2) (.reg cwC))))
              (.seq (notM eAns)
                (.seq (copyM (.add eDiff (.sub (.reg cwB) (.const 1))) eAns)
                  (clear rG3)))))))
  .seq (loopE symL1 symL1C (.reg symS) (loopE symL2 symL2C (.reg symS) cellBody)) tailBody

private theorem symAdvG3_spec {w : List OutSym} (B : Nat) (σ : Regs NR) (p : Nat)
    (hc : Clean σ) (hz1 : σ symA1 = 0)
    (hbd : σ rG3 + σ symMULS ≤ B) :
    Runs w symAdvG3 σ p (setR σ rG3 (σ rG3 + σ symMULS)) p (cb B 2000 2) [] := by
  have h1 := setE_to (w := w) B symA1 (by decide) (.add (.reg rG3) (.reg symMULS)) (by decide) σ p hc
    (by simp [Ex.AllLe, Ex.eval]; omega) hz1 (σ rG3 + σ symMULS) rfl (by decide)
  let σ1 := setR σ symA1 (σ rG3 + σ symMULS)
  have hc1 : Clean σ1 := hc.setR _ (by decide) _
  have h2 := clear_spec (w := w) rG3 σ1 p
  let σ2 := setR σ1 rG3 0
  have hc2 : Clean σ2 := hc1.setR _ (by decide) _
  have h3 := setE_to (w := w) B rG3 (by decide) (.reg symA1) (by decide) σ2 p hc2
    (by simp (disch := decide) only [Ex.AllLe, σ2, σ1, setR_other, setR_same]; omega)
    (by simp [σ2, setR_same]) (σ rG3 + σ symMULS)
    (by simp (disch := decide) only [Ex.eval, σ2, σ1, setR_other, setR_same]) (by decide)
  let σ3 := setR σ2 rG3 (σ rG3 + σ symMULS)
  have h4 := clear_spec (w := w) symA1 σ3 p
  have hfin : setR σ3 symA1 0 = setR σ rG3 (σ rG3 + σ symMULS) := by
    funext r
    by_cases r1 : r = symA1
    · subst r1; simp (disch := decide) only [setR_same, setR_other, hz1]
    by_cases r2 : r = rG3
    · subst r2; simp (disch := decide) only [σ3, setR_other, setR_same]
    simp [σ3, σ2, σ1, setR_other _ _ r1, setR_other _ _ r2]
  rw [hfin] at h4
  refine ((h1.seq (h2.seq (h3.seq h4))).mono ?_).out (by simp)
  have d1 : 6 * σ1 rG3 + 2 ≤ cb B 10 2 :=
    Nat.le_trans (cb_lin (B := B) 6 2 (by simp (disch := decide) only [σ1, setR_other]; omega))
      (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have d2 : 6 * σ3 symA1 + 2 ≤ cb B 10 2 :=
    Nat.le_trans (cb_lin (B := B) 6 2 (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same]; omega))
      (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  simp only [cb] at d1 d2 ⊢; omega

private theorem symSetBinRegs_spec {n : Nat} (c : QuantumCircuit n) (B p w : Nat) (bOut : Bool)
    (σ : Regs NR) (hc : Clean σ)
    (hG : ∀ r : Rg, r.val ≤ 19 → σ r = SYMG c r)
    (hW : σ symW = w) (hw : w ≤ n)
    (ha : σ symL1 < Ssym c) (hb : σ symL2 < Ssym c)
    (hz1 : σ symA1 = 0) (hg1 : σ rG1 = 0) (hg2 : σ rG2 = 0)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let a := σ symL1
    let b := σ symL2
    let M := Msym c
    let bin1 := if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ M - w then binReg c (w - 1) (a - 1) else 0)
                else (if a ≤ w ∧ 0 < b ∧ b ≤ M - w then binReg c w a else 0)
    let bin2 := if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ M - w then binReg c (M - w) b else 0)
                else (if a ≤ w ∧ 0 < b ∧ b ≤ M - w then binReg c (M - w - 1) (b - 1) else 0)
    Runs (encodeQuantumCircuit c) (symSetBinRegs bOut) σ p
      (setR (setR σ rG1 bin1) rG2 bin2) p (cb B 6000 3) [] := by
  intro a b M bin1 bin2
  have lb := sym_layout_bounds c
  have hord := symLayout_order c
  have hN : σ rN = n := hG rN (by decide)
  have hM : σ rM = Msym c := hG rM (by decide)
  have hB0 : σ cwB = Bsym c := hG cwB (by decide)
  have hS : σ symS = Ssym c := hG symS (by decide)
  have hBinEq : eBinBase.eval σ = BINBASEsym c := by
    simp only [Ex.eval, hN, hB0, BINBASEsym, notOutWire, HWBASEsym]
  have hBinAll : eBinBase.AllLe σ B := by
    have h1 : (n + 1) * (n + 1) ≤ BINBASEsym c := by unfold BINBASEsym notOutWire HWBASEsym; omega
    have h2 : Bsym c + (n + 1) * (n + 1) + n + 1 = BINBASEsym c := by unfold BINBASEsym notOutWire HWBASEsym; omega
    simp only [Ex.AllLe, Ex.eval, hN, hB0]
    omega
  have hPair : ∀ (eR1 eK1 eR2 eK2 : Ex NR),
      Good (.add (.mul eR1 (.reg symS)) eK1) → Good (.add (.mul eR2 (.reg symS)) eK2) →
      symA1 ∉ eR2.regs → symA1 ∉ eK2.regs → rG1 ∉ eR2.regs → rG1 ∉ eK2.regs →
      (Ex.add (.mul eR1 (.reg symS)) eK1).cc + 20 ≤ 600 ∧ (Ex.add (.mul eR1 (.reg symS)) eK1).dd ≤ 2 →
      (Ex.add (.mul eR2 (.reg symS)) eK2).cc + 20 ≤ 600 ∧ (Ex.add (.mul eR2 (.reg symS)) eK2).dd ≤ 2 →
      eR1.AllLe σ B → eK1.AllLe σ B → eR2.AllLe σ B → eK2.AllLe σ B →
      eR1.eval σ < Ssym c → eK1.eval σ < Ssym c → eR2.eval σ < Ssym c → eK2.eval σ < Ssym c →
      Runs (encodeQuantumCircuit c)
        (.seq (setE symA1 (.add (.mul eR1 (.reg symS)) eK1))
          (.seq (setE rG1 (.add eBinBase (.mul (.reg symA1) (.reg cwB))))
            (.seq (clear symA1)
              (.seq (setE symA1 (.add (.mul eR2 (.reg symS)) eK2))
                (.seq (setE rG2 (.add eBinBase (.mul (.reg symA1) (.reg cwB))))
                  (clear symA1))))))
        σ p (setR (setR σ rG1 (binReg c (eR1.eval σ) (eK1.eval σ))) rG2 (binReg c (eR2.eval σ) (eK2.eval σ))) p
        (cb B 4000 2) [] := by
    intro eR1 eK1 eR2 eK2 gPair1 gPair2 _ _ dG1R dG1K hcc1 hcc2 aR1 aK1 aR2 aK2 ltR1 ltK1 ltR2 ltK2
    have hidx1_lt : eR1.eval σ * Ssym c + eK1.eval σ < CELLSsym c := by
      have : eR1.eval σ * Ssym c + Ssym c ≤ Ssym c * Ssym c := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ltR1
      unfold CELLSsym; omega
    have hidx2_lt : eR2.eval σ * Ssym c + eK2.eval σ < CELLSsym c := by
      have : eR2.eval σ * Ssym c + Ssym c ≤ Ssym c * Ssym c := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ltR2
      unfold CELLSsym; omega
    have hbin1_le : binReg c (eR1.eval σ) (eK1.eval σ) ≤ SIMBASEsym c := by
      unfold binReg SIMBASEsym TBYTESsym
      have := Nat.mul_le_mul_right (Bsym c) (Nat.le_of_lt hidx1_lt); omega
    have hbin2_le : binReg c (eR2.eval σ) (eK2.eval σ) ≤ SIMBASEsym c := by
      unfold binReg SIMBASEsym TBYTESsym
      have := Nat.mul_le_mul_right (Bsym c) (Nat.le_of_lt hidx2_lt); omega
    let idx1 := eR1.eval σ * Ssym c + eK1.eval σ
    let idx2 := eR2.eval σ * Ssym c + eK2.eval σ
    have hs1 := setE_to (w := encodeQuantumCircuit c) B symA1 (by decide) (.add (.mul eR1 (.reg symS)) eK1)
      gPair1 σ p hc
      ⟨by simp [Ex.eval, hS]; omega,
       ⟨by simp [Ex.eval, hS]; omega, aR1, by simp [Ex.AllLe, hS]; omega⟩,
       aK1⟩
      hz1 idx1 (by simp [Ex.eval, hS, idx1]) hcc1
    let σ1 := setR σ symA1 idx1
    have hc1 : Clean σ1 := hc.setR _ (by decide) _
    have hB1Eq : ∀ r ∈ eBinBase.regs, σ1 r = σ r := fun r hr => setR_other _ _ (by revert r hr; decide)
    have hmul1_le : idx1 * Bsym c ≤ TBYTESsym c := Nat.mul_le_mul_right (Bsym c) (Nat.le_of_lt hidx1_lt)
    have hBinEval1 : eBinBase.eval σ1 = BINBASEsym c := (sym_ex_eval_congr hB1Eq).trans hBinEq
    have hs2 := setE_to (w := encodeQuantumCircuit c) B rG1 (by decide) (.add eBinBase (.mul (.reg symA1) (.reg cwB)))
      (by decide) σ1 p hc1
      ⟨by rw [hBinEval1]; simp [Ex.eval, σ1, setR_other _ _ (by decide : cwB ≠ symA1), setR_same, hB0, idx1]; unfold binReg at hbin1_le; omega,
       (sym_ex_allLe_congr hB1Eq).mpr hBinAll,
       ⟨by simp [Ex.eval, σ1, setR_other _ _ (by decide : cwB ≠ symA1), setR_same, hB0]; omega,
        by simp [Ex.AllLe, σ1, setR_same]; omega,
        by simp [Ex.AllLe, σ1, setR_other _ _ (by decide : cwB ≠ symA1), hB0]; omega⟩⟩
      (by simp (disch := decide) only [σ1, setR_other, hg1])
      (binReg c (eR1.eval σ) (eK1.eval σ))
      (by rw [show (Ex.add eBinBase (.mul (.reg symA1) (.reg cwB))).eval σ1 = eBinBase.eval σ1 + σ1 symA1 * σ1 cwB from rfl, hBinEval1]; simp [σ1, setR_other _ _ (by decide : cwB ≠ symA1), setR_same, hB0, idx1]; unfold binReg; rfl)
      (by decide)
    let σ2 := setR σ1 rG1 (binReg c (eR1.eval σ) (eK1.eval σ))
    have hc2 : Clean σ2 := hc1.setR _ (by decide) _
    have hs3 := clear_spec (w := encodeQuantumCircuit c) symA1 σ2 p
    let σ3 := setR σ2 symA1 0
    have hσ3_eq : σ3 = setR σ rG1 (binReg c (eR1.eval σ) (eK1.eval σ)) := by
      funext r
      by_cases r1 : r = symA1; · subst r1; simp (disch := decide) only [σ3, setR_same, setR_other, hz1]
      by_cases r2 : r = rG1; · subst r2; simp (disch := decide) only [σ3, σ2, setR_other, setR_same]
      simp [σ3, σ2, σ1, setR_other _ _ r1, setR_other _ _ r2]
    change Runs _ _ _ _ σ3 _ _ _ at hs3
    rw [hσ3_eq] at hs3
    let σ3' := setR σ rG1 (binReg c (eR1.eval σ) (eK1.eval σ))
    have hc3 : Clean σ3' := hc.setR _ (by decide) _
    have hR2Eq : ∀ r ∈ eR2.regs, σ3' r = σ r := fun r hr => setR_other _ _ (fun h => dG1R (h ▸ hr))
    have hK2Eq : ∀ r ∈ eK2.regs, σ3' r = σ r := fun r hr => setR_other _ _ (fun h => dG1K (h ▸ hr))
    have hs4 := setE_to (w := encodeQuantumCircuit c) B symA1 (by decide) (.add (.mul eR2 (.reg symS)) eK2)
      gPair2 σ3' p hc3
      ⟨by simp [Ex.eval, sym_ex_eval_congr hR2Eq, sym_ex_eval_congr hK2Eq, σ3', setR_other _ _ (by decide : symS ≠ rG1), hS]; omega,
       ⟨by simp [Ex.eval, sym_ex_eval_congr hR2Eq, σ3', setR_other _ _ (by decide : symS ≠ rG1), hS]; omega,
        (sym_ex_allLe_congr hR2Eq).mpr aR2,
        by simp [Ex.AllLe, σ3', setR_other _ _ (by decide : symS ≠ rG1), hS]; omega⟩,
       (sym_ex_allLe_congr hK2Eq).mpr aK2⟩
      (by simp (disch := decide) only [σ3', setR_other, hz1])
      idx2 (by simp [Ex.eval, sym_ex_eval_congr hR2Eq, sym_ex_eval_congr hK2Eq, σ3', setR_other _ _ (by decide : symS ≠ rG1), hS, idx2]) hcc2
    let σ4 := setR σ3' symA1 idx2
    have hc4 : Clean σ4 := hc3.setR _ (by decide) _
    have hB4Eq : ∀ r ∈ eBinBase.regs, σ4 r = σ r := fun r hr => by
      have h1 : r ≠ symA1 := by revert r hr; decide
      have h2 : r ≠ rG1 := by revert r hr; decide
      simp [σ4, σ3', setR_other _ _ h1, setR_other _ _ h2]
    have hmul2_le : idx2 * Bsym c ≤ TBYTESsym c := Nat.mul_le_mul_right (Bsym c) (Nat.le_of_lt hidx2_lt)
    have hBinEval4 : eBinBase.eval σ4 = BINBASEsym c := (sym_ex_eval_congr hB4Eq).trans hBinEq
    have hs5 := setE_to (w := encodeQuantumCircuit c) B rG2 (by decide) (.add eBinBase (.mul (.reg symA1) (.reg cwB)))
      (by decide) σ4 p hc4
      ⟨by rw [hBinEval4]; simp [Ex.eval, σ4, σ3', setR_other _ _ (by decide : cwB ≠ symA1), setR_other _ _ (by decide : cwB ≠ rG1), setR_same, hB0, idx2]; unfold binReg at hbin2_le; omega,
       (sym_ex_allLe_congr hB4Eq).mpr hBinAll,
       ⟨by simp [Ex.eval, σ4, σ3', setR_other _ _ (by decide : cwB ≠ symA1), setR_other _ _ (by decide : cwB ≠ rG1), setR_same, hB0]; omega,
        by simp [Ex.AllLe, σ4, setR_same]; omega,
        by simp [Ex.AllLe, σ4, σ3', setR_other _ _ (by decide : cwB ≠ symA1), setR_other _ _ (by decide : cwB ≠ rG1), hB0]; omega⟩⟩
      (by simp (disch := decide) only [σ4, σ3', setR_other, hg2])
      (binReg c (eR2.eval σ) (eK2.eval σ))
      (by rw [show (Ex.add eBinBase (.mul (.reg symA1) (.reg cwB))).eval σ4 = eBinBase.eval σ4 + σ4 symA1 * σ4 cwB from rfl, hBinEval4]; simp [σ4, σ3', setR_other _ _ (by decide : cwB ≠ symA1), setR_other _ _ (by decide : cwB ≠ rG1), setR_same, hB0, idx2]; unfold binReg; rfl)
      (by decide)
    let σ5 := setR σ4 rG2 (binReg c (eR2.eval σ) (eK2.eval σ))
    have hs6 := clear_spec (w := encodeQuantumCircuit c) symA1 σ5 p
    have hfin : setR σ5 symA1 0 = setR (setR σ rG1 (binReg c (eR1.eval σ) (eK1.eval σ))) rG2 (binReg c (eR2.eval σ) (eK2.eval σ)) := by
      funext r
      by_cases r1 : r = symA1; · subst r1; simp (disch := decide) only [setR_same, setR_other, hz1]
      by_cases r2 : r = rG2; · subst r2; simp (disch := decide) only [σ5, setR_other, setR_same]
      by_cases r3 : r = rG1; · subst r3; simp (disch := decide) only [σ5, σ4, σ3', setR_other, setR_same]
      simp [σ5, σ4, σ3', setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r3]
    rw [hfin] at hs6
    refine ((hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hs6))))).mono ?_).out (by simp)
    have dc1 : 6 * σ2 symA1 + 2 ≤ cb B 10 2 :=
      Nat.le_trans (cb_lin (B := B) 6 2 (by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; omega))
        (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    have dc2 : 6 * σ5 symA1 + 2 ≤ cb B 10 2 :=
      Nat.le_trans (cb_lin (B := B) 6 2 (by simp (disch := decide) only [σ5, σ4, setR_other, setR_same]; omega))
        (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    simp only [cb] at dc1 dc2 ⊢; omega
  have hSkip : setR (setR σ rG1 0) rG2 0 = σ := by
    funext r
    by_cases r1 : r = rG2; · subst r1; simp [setR_same, hg2]
    by_cases r2 : r = rG1; · subst r2; simp [setR_other _ _ r1, setR_same, hg1]
    simp [setR_other _ _ r1, setR_other _ _ r2]
  have hlin3 : 6 * B + 6 ≤ cb B 12 3 :=
    Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hcc3 : ∀ e : Ex NR, e.cc ≤ 100 → e.dd ≤ 2 → cb B e.cc e.dd ≤ cb B 100 3 := fun e h1 h2 =>
    Nat.le_trans (cb_c h1) (cb_d (by omega))
  cases bOut
  · simp only [symSetBinRegs, Bool.false_eq_true, ↓reduceIte]
    have hIf1 := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg symL1) (.reg symW))
      (ifE (.sub (.const 1) (.reg symL2))
        (ifE (.sub (.reg symL2) (.sub (.reg rM) (.reg symW))) _ .skip) .skip)
      .skip σ (setR (setR σ rG1 bin1) rG2 bin2) p p (cb B 5500 3) []
      (hc rCF (by decide)) (fun r hr => hc r (sym_tmps_sub_scratch r hr))
      (by decide) (by decide) (by simp [Ex.AllLe, hW]; omega)
      (fun h1 => by
        simp [Ex.eval, hW] at h1
        have haw : a ≤ w := by omega
        have hIf2 := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.const 1) (.reg symL2))
          (ifE (.sub (.reg symL2) (.sub (.reg rM) (.reg symW))) _ .skip)
          .skip σ (setR (setR σ rG1 bin1) rG2 bin2) p p (cb B 5000 3) []
          (hc rCF (by decide)) (fun r hr => hc r (sym_tmps_sub_scratch r hr))
          (by decide) (by decide) (by simp [Ex.AllLe]; omega)
          (fun h2 => by
            simp [Ex.eval] at h2
            have hb0 : 0 < b := by omega
            have hIf3 := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg symL2) (.sub (.reg rM) (.reg symW)))
              _ .skip σ (setR (setR σ rG1 bin1) rG2 bin2) p p (cb B 4500 3) []
              (hc rCF (by decide)) (fun r hr => hc r (sym_tmps_sub_scratch r hr))
              (by decide) (by decide) (by simp [Ex.AllLe, hM, hW]; unfold Msym; omega)
              (fun h3 => by
                simp [Ex.eval, hM, hW] at h3
                have hbmw : b ≤ M - w := by omega
                have hcond : a ≤ w ∧ 0 < b ∧ b ≤ M - w := ⟨haw, hb0, hbmw⟩
                have hp := hPair (.reg symW) (.reg symL1) (.sub (.sub (.reg rM) (.reg symW)) (.const 1)) (.sub (.reg symL2) (.const 1))
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)
                  (by simp [Ex.AllLe, hW]; omega) (by simp [Ex.AllLe]; omega)
                  (by simp [Ex.AllLe, hM, hW]; unfold Msym; omega) (by simp [Ex.AllLe]; omega)
                  (by simp [Ex.eval, hW]; unfold Ssym Msym; omega)
                  (by simp [Ex.eval]; exact ha)
                  (by simp [Ex.eval, hM, hW]; unfold Ssym; omega)
                  (by simp [Ex.eval]; omega)
                simp only [Ex.eval, hW, hM] at hp
                simp only [bin1, bin2, Bool.false_eq_true, ↓reduceIte, hcond]
                exact hp.mono (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
              (fun h3 => by
                simp [Ex.eval, hM, hW] at h3
                have hnc : ¬ (a ≤ w ∧ 0 < b ∧ b ≤ M - w) := by omega
                simp only [bin1, bin2, Bool.false_eq_true, ↓reduceIte, hnc, hSkip]
                exact (Runs.skip σ p).mono (by simp only [cb]; omega))
            have d3 := hcc3 (.sub (.reg symL2) (.sub (.reg rM) (.reg symW))) (by decide) (by decide)
            exact hIf3.mono (Nat.le_trans (Nat.add_le_add d3 (Nat.add_le_add hlin3 (Nat.le_refl _))) (by simp only [cb]; omega)))
          (fun h2 => by
            simp [Ex.eval] at h2
            have hnc : ¬ (a ≤ w ∧ 0 < b ∧ b ≤ M - w) := by omega
            simp only [bin1, bin2, Bool.false_eq_true, ↓reduceIte, hnc, hSkip]
            exact (Runs.skip σ p).mono (by simp only [cb]; omega))
        have d2 := hcc3 (.sub (.const 1) (.reg symL2)) (by decide) (by decide)
        exact hIf2.mono (Nat.le_trans (Nat.add_le_add d2 (Nat.add_le_add hlin3 (Nat.le_refl _))) (by simp only [cb]; omega)))
      (fun h1 => by
        simp [Ex.eval, hW] at h1
        have hnc : ¬ (a ≤ w ∧ 0 < b ∧ b ≤ M - w) := by omega
        simp only [bin1, bin2, Bool.false_eq_true, ↓reduceIte, hnc, hSkip]
        exact (Runs.skip σ p).mono (by simp only [cb]; omega))
    have d1 := hcc3 (.sub (.reg symL1) (.reg symW)) (by decide) (by decide)
    exact hIf1.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin3 (Nat.le_refl _))) (by simp only [cb]; omega))
  · simp only [symSetBinRegs, ↓reduceIte]
    have hIf1 := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.const 1) (.reg symL1))
      (ifE (.sub (.reg symL1) (.reg symW))
        (ifE (.sub (.reg symL2) (.sub (.reg rM) (.reg symW))) _ .skip) .skip)
      .skip σ (setR (setR σ rG1 bin1) rG2 bin2) p p (cb B 5500 3) []
      (hc rCF (by decide)) (fun r hr => hc r (sym_tmps_sub_scratch r hr))
      (by decide) (by decide) (by simp [Ex.AllLe]; omega)
      (fun h1 => by
        simp [Ex.eval] at h1
        have ha0 : 0 < a := by omega
        have hIf2 := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg symL1) (.reg symW))
          (ifE (.sub (.reg symL2) (.sub (.reg rM) (.reg symW))) _ .skip)
          .skip σ (setR (setR σ rG1 bin1) rG2 bin2) p p (cb B 5000 3) []
          (hc rCF (by decide)) (fun r hr => hc r (sym_tmps_sub_scratch r hr))
          (by decide) (by decide) (by simp [Ex.AllLe, hW]; omega)
          (fun h2 => by
            simp [Ex.eval, hW] at h2
            have haw : a ≤ w := by omega
            have hIf3 := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg symL2) (.sub (.reg rM) (.reg symW)))
              _ .skip σ (setR (setR σ rG1 bin1) rG2 bin2) p p (cb B 4500 3) []
              (hc rCF (by decide)) (fun r hr => hc r (sym_tmps_sub_scratch r hr))
              (by decide) (by decide) (by simp [Ex.AllLe, hM, hW]; unfold Msym; omega)
              (fun h3 => by
                simp [Ex.eval, hM, hW] at h3
                have hbmw : b ≤ M - w := by omega
                have hcond : 0 < a ∧ a ≤ w ∧ b ≤ M - w := ⟨ha0, haw, hbmw⟩
                have hp := hPair (.sub (.reg symW) (.const 1)) (.sub (.reg symL1) (.const 1)) (.sub (.reg rM) (.reg symW)) (.reg symL2)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)
                  (by simp [Ex.AllLe, hW]; omega) (by simp [Ex.AllLe]; omega)
                  (by simp [Ex.AllLe, hM, hW]; unfold Msym; omega) (by simp [Ex.AllLe]; omega)
                  (by simp [Ex.eval, hW]; unfold Ssym Msym; omega)
                  (by simp [Ex.eval]; omega)
                  (by simp [Ex.eval, hM, hW]; unfold Ssym; omega)
                  (by simp [Ex.eval]; exact hb)
                simp only [Ex.eval, hW, hM] at hp
                simp only [bin1, bin2, ↓reduceIte, hcond]
                exact hp.mono (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
              (fun h3 => by
                simp [Ex.eval, hM, hW] at h3
                have hnc : ¬ (0 < a ∧ a ≤ w ∧ b ≤ M - w) := by omega
                simp only [bin1, bin2, ↓reduceIte, hnc, hSkip]
                exact (Runs.skip σ p).mono (by simp only [cb]; omega))
            have d3 := hcc3 (.sub (.reg symL2) (.sub (.reg rM) (.reg symW))) (by decide) (by decide)
            exact hIf3.mono (Nat.le_trans (Nat.add_le_add d3 (Nat.add_le_add hlin3 (Nat.le_refl _))) (by simp only [cb]; omega)))
          (fun h2 => by
            simp [Ex.eval, hW] at h2
            have hnc : ¬ (0 < a ∧ a ≤ w ∧ b ≤ M - w) := by omega
            simp only [bin1, bin2, ↓reduceIte, hnc, hSkip]
            exact (Runs.skip σ p).mono (by simp only [cb]; omega))
        have d2 := hcc3 (.sub (.reg symL1) (.reg symW)) (by decide) (by decide)
        exact hIf2.mono (Nat.le_trans (Nat.add_le_add d2 (Nat.add_le_add hlin3 (Nat.le_refl _))) (by simp only [cb]; omega)))
      (fun h1 => by
        simp [Ex.eval] at h1
        have hnc : ¬ (0 < a ∧ a ≤ w ∧ b ≤ M - w) := by omega
        simp only [bin1, bin2, ↓reduceIte, hnc, hSkip]
        exact (Runs.skip σ p).mono (by simp only [cb]; omega))
    have d1 := hcc3 (.sub (.const 1) (.reg symL1)) (by decide) (by decide)
    exact hIf1.mono (Nat.le_trans (Nat.add_le_add d1 (Nat.add_le_add hlin3 (Nat.le_refl _))) (by simp only [cb]; omega))

private theorem symEmitAccCellTail_spec {n : Nat} (c : QuantumCircuit n) (B p w T a b : Nat) (bOut : Bool)
    (σb : Regs NR) (hcb : Clean σb)
    (hGb : ∀ r : Rg, r.val ≤ 19 → σb r = SYMG c r)
    (hWb : σb symW = w)
    (hZ_b : ∀ r : Rg, r ∈ ([rFL, rG1, rG2, rG3, symA1, symA2, symA3, symA4, symL3, symL3C, symL4, symL4C, cwQ1, cwQ2, cwQ3, cwQ4] : List Rg) → σb r = 0)
    (hw : w ≤ n) (hT : T ≤ Lsym c) (ha : a < Ssym c) (hb : b < Ssym c)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let bIdx := if bOut then 1 else 0
    let base := symAccBase c w bIdx
    let cellBase := fun idx : Nat => base + Bsym c + idx * ACCCELLsym c
    let accAt := fun idx : Nat => if idx = 0 then base else cellBase (idx - 1) + 3 * MULSsym c
    let idx := a * Ssym c + b
    let cb0 := cellBase idx
    let σ1 := setR σb rFL idx
    let σ5 := setR σ1 rG3 (cb0 + MULSsym c)
    Runs (encodeQuantumCircuit c) (symEmitAccCellTail bOut) σ5 p σb p (cb B 220000 4)
      (E (Wsym c) (
        mulRegG (Bsym c) (mulOut (Bsym c) (cb0 + MULSsym c)) (mulOut (Bsym c) cb0) (cb0 + 2 * MULSsym c) ++
        addSubG (Bsym c) false (accAt idx) (mulOut (Bsym c) (cb0 + 2 * MULSsym c)) (cb0 + 3 * MULSsym c) (cb0 + 3 * MULSsym c + Bsym c))) := by
  intro bIdx base cellBase accAt idx cb0 σ1 σ5
  have lb := sym_layout_bounds c
  have hord := symLayout_order c
  have hwb := sym_w_bounds c B w T hB hw hT
  have hB1 : 1 ≤ B := by omega
  have hBsym1 : 1 ≤ Bsym c := by unfold Bsym; omega
  let tailBase := base + Bsym c + CELLSsym c * ACCCELLsym c
  have hWstrEnd : wBase c w + WSTRIDEsym c ≤ OUTsym c := by
    have : (w + 1) * WSTRIDEsym c ≤ (n + 1) * WSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; unfold wBase OUTsym; omega
  have hTailEnd : tailBase + (4 * Bsym c + 4 * Csym c + 1) ≤ OUTsym c := by
    have h1 : tailBase + (4 * Bsym c + 4 * Csym c + 1) = base + ACCSTRIDEsym c := by
      dsimp only [tailBase]; unfold ACCSTRIDEsym; omega
    have h2 : base + ACCSTRIDEsym c ≤ wBase c w + WSTRIDEsym c := by
      dsimp only [base, bIdx]; unfold symAccBase WSTRIDEsym; cases bOut <;> simp <;> omega
    omega
  have hAccBaseEq : ∀ σ : Regs NR, (∀ r : Rg, r.val ≤ 19 → σ r = SYMG c r) → σ symW = w →
      (eAccBase bOut).eval σ = base ∧ (eAccBase bOut).AllLe σ B := by
    intro σ hG hW
    have hLS : (Lsym c + 1) * STEPSTRIDEsym c ≤ WSTRIDEsym c := by unfold WSTRIDEsym; omega
    have hWB : wBase c w ≤ OUTsym c := hwb.1
    have hSim := hG symSIM (by decide); have hWstr := hG symWSTR (by decide)
    have hL := hG cwL (by decide); have hStep := hG symSTEP (by decide); have hAcc := hG symACC (by decide)
    have hWstrDef : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl
    have hWBaseDef : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl
    have hLdef : Lsym c = c.gates.length := rfl
    cases bOut
    · constructor
      · simp [eAccBase, eWBase, Ex.eval, hSim, hWstr, hL, hStep, hW, base, bIdx, symAccBase, wBase, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP]
      · simp [eAccBase, eWBase, Ex.AllLe, Ex.eval, hSim, hWstr, hL, hStep, hW, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP]; omega
    · constructor
      · simp [eAccBase, eWBase, Ex.eval, hSim, hWstr, hL, hStep, hAcc, hW, base, bIdx, symAccBase, wBase, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP, SYMG_ACC]
      · simp [eAccBase, eWBase, Ex.AllLe, Ex.eval, hSim, hWstr, hL, hStep, hAcc, hW, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP, SYMG_ACC]; omega
  have hidx_lt : idx < CELLSsym c := by
    have : a * Ssym c + Ssym c ≤ Ssym c * Ssym c := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ha
    dsimp only [idx]; unfold CELLSsym; omega
  have hcb_le : cb0 + ACCCELLsym c ≤ tailBase := by
    have : (idx + 1) * ACCCELLsym c ≤ CELLSsym c * ACCCELLsym c := Nat.mul_le_mul_right _ hidx_lt
    rw [Nat.succ_mul] at this
    dsimp only [cb0, cellBase, tailBase]; omega
  have hc1 : Clean σ1 := hcb.setR _ (by decide) _
  have hG1 : ∀ r : Rg, r.val ≤ 19 → σ1 r = SYMG c r := fun r hr => by
    dsimp only [σ1]; rw [setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ rFL.val))]; exact hGb r hr
  have hc5 : Clean σ5 := hc1.setR _ (by decide) _
  have hG5 : ∀ r : Rg, r.val ≤ 19 → σ5 r = SYMG c r := fun r hr => by
    dsimp only [σ5]; rw [setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ rG3.val))]; exact hG1 r hr
  have h2BB_le : 2 * Bsym c * Bsym c ≤ MULSsym c := by
    unfold MULSsym MULSTRIDE; have := Nat.mul_le_mul_right (Bsym c) (show 2 * Bsym c ≤ 2 * Bsym c + 1 by omega); omega
  have hsG1_3 := setE_to (w := encodeQuantumCircuit c) B rG1 (by decide) (.add (.reg rG3) e2BB) (by decide) σ5 p hc5
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ5, setR_same, hG5 cwB (by decide), SYMG_B]
        have : 2 * Bsym c ≤ 2 * Bsym c * Bsym c := Nat.le_mul_of_pos_right _ hBsym1
        unfold ACCCELLsym at hcb_le; omega)
    (by simp (disch := decide) only [σ5, σ1, setR_other, hZ_b rG1 (by decide)])
    (mulOut (Bsym c) (cb0 + MULSsym c))
    (by simp (disch := decide) only [Ex.eval, σ5, setR_same, hG5 cwB (by decide), SYMG_B]; rfl) (by decide)
  let σ7 := setR σ5 rG1 (mulOut (Bsym c) (cb0 + MULSsym c))
  have hc7 : Clean σ7 := hc5.setR _ (by decide) _
  have hsG2_3 := setE_to (w := encodeQuantumCircuit c) B rG2 (by decide)
    (.add (.sub (.reg rG3) (.reg symMULS)) e2BB) (by decide) σ7 p hc7
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ7, setR_other, hG5 cwB (by decide), hG5 symMULS (by decide), SYMG_B, SYMG_MULS]
        simp (disch := decide) only [σ5, setR_same]
        have : 2 * Bsym c ≤ 2 * Bsym c * Bsym c := Nat.le_mul_of_pos_right _ hBsym1
        unfold ACCCELLsym at hcb_le; omega)
    (by simp (disch := decide) only [σ7, σ5, σ1, setR_other, hZ_b rG2 (by decide)])
    (mulOut (Bsym c) cb0)
    (by simp (disch := decide) only [Ex.eval, σ7, setR_other, hG5 cwB (by decide), hG5 symMULS (by decide), SYMG_B, SYMG_MULS]
        simp (disch := decide) only [σ5, setR_same, Nat.add_sub_cancel]; rfl)
    (by decide)
  let σ8 := setR σ7 rG2 (mulOut (Bsym c) cb0)
  have hc8 : Clean σ8 := hc7.setR _ (by decide) _
  have hAdv2 := symAdvG3_spec (w := encodeQuantumCircuit c) B σ8 p hc8
    (by simp (disch := decide) only [σ8, σ7, σ5, σ1, setR_other, hZ_b symA1 (by decide)])
    (by simp (disch := decide) only [σ8, σ7, setR_other, hG5 symMULS (by decide), SYMG_MULS]; simp (disch := decide) only [σ5, setR_same]; unfold ACCCELLsym at hcb_le; omega)
  have hAdv2_eq : setR σ8 rG3 (σ8 rG3 + σ8 symMULS) =
      setR (setR (setR σ1 rG3 (cb0 + 2 * MULSsym c)) rG1 (mulOut (Bsym c) (cb0 + MULSsym c))) rG2 (mulOut (Bsym c) cb0) := by
    funext r
    by_cases r1 : r = rG3
    · subst r1; simp (disch := decide) only [σ8, σ7, σ5, setR_same, setR_other, hG1 symMULS (by decide), SYMG_MULS]; omega
    by_cases r2 : r = rG2; · subst r2; simp (disch := decide) only [σ8, setR_other, setR_same]
    by_cases r3 : r = rG1; · subst r3; simp (disch := decide) only [σ8, σ7, setR_other, setR_same]
    simp [σ8, σ7, σ5, setR_other _ _ r1, setR_other _ _ r2, setR_other _ _ r3]
  rw [hAdv2_eq] at hAdv2
  let σ9 := setR σ1 rG3 (cb0 + 2 * MULSsym c)
  let σ9b := setR (setR σ9 rG1 (mulOut (Bsym c) (cb0 + MULSsym c))) rG2 (mulOut (Bsym c) cb0)
  have hc9 : Clean σ9 := hc1.setR _ (by decide) _
  have hc9b : Clean σ9b := (hc9.setR _ (by decide) _).setR _ (by decide) _
  have hG9 : ∀ r : Rg, r.val ≤ 19 → σ9 r = SYMG c r := fun r hr => by
    dsimp only [σ9]; rw [setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ rG3.val))]; exact hG1 r hr
  have hM3 := symEmitMulReg_spec (w := encodeQuantumCircuit c) B σ9b p hc9b
    (by simp (disch := decide) only [σ9b, σ9, σ1, setR_other, hZ_b symL3 (by decide)])
    (by simp (disch := decide) only [σ9b, σ9, σ1, setR_other, hZ_b symL3C (by decide)])
    (by simp (disch := decide) only [σ9b, σ9, σ1, setR_other, hZ_b symL4 (by decide)])
    (by simp (disch := decide) only [σ9b, σ9, σ1, setR_other, hZ_b symL4C (by decide)])
    (by simp (disch := decide) only [σ9b, σ9, σ1, setR_other, hZ_b symA1 (by decide)])
    (by simp (disch := decide) only [σ9b, σ9, σ1, setR_other, hZ_b symA2 (by decide)])
    (by simp (disch := decide) only [σ9b, σ9, σ1, setR_other, hZ_b symA3 (by decide)])
    (by simp (disch := decide) only [σ9b, σ9, σ1, setR_other, hZ_b symA4 (by decide)])
    (by simp (disch := decide) only [σ9b, σ9, σ1, setR_other, hZ_b cwQ1 (by decide)])
    (by simp (disch := decide) only [σ9b, σ9, σ1, setR_other, hZ_b cwQ2 (by decide)])
    (by simp (disch := decide) only [σ9b, σ9, σ1, setR_other, hZ_b cwQ3 (by decide)])
    (by simp (disch := decide) only [σ9b, σ9, σ1, setR_other, hZ_b cwQ4 (by decide)])
    hB1 (by simp (disch := decide) only [σ9b, setR_other, hG9 cwC (by decide), hG9 cwB (by decide), SYMG_B]; rfl)
    (by simp (disch := decide) only [σ9b, setR_other, setR_same, hG9 cwB (by decide), hG9 cwC (by decide), hG9 rW (by decide), SYMG_B, SYMG_C, SYMG_W]
        simp (disch := decide) only [σ9, setR_same]
        unfold mulOut; change 20 * (cb0 + MULSsym c + 2 * Bsym c * Bsym c + (cb0 + 2 * Bsym c * Bsym c) + (cb0 + 2 * MULSsym c) + MULSsym c + Bsym c + Csym c + Wsym c + 20) ≤ B
        unfold ACCCELLsym at hcb_le; omega)
  simp (disch := decide) only [σ9b, setR_other, setR_same, hG9 rW (by decide), hG9 cwB (by decide), SYMG_W, SYMG_B] at hM3
  simp (disch := decide) only [σ9, setR_same] at hM3
  have hclG2_3 := clear_spec (w := encodeQuantumCircuit c) rG2 σ9b p
  have h9a : setR σ9b rG2 0 = setR σ9 rG1 (mulOut (Bsym c) (cb0 + MULSsym c)) := by
    rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b rG2 (by decide)])]
  rw [h9a] at hclG2_3
  have hclG1_3 := clear_spec (w := encodeQuantumCircuit c) rG1 (setR σ9 rG1 (mulOut (Bsym c) (cb0 + MULSsym c))) p
  have h9b : setR (setR σ9 rG1 (mulOut (Bsym c) (cb0 + MULSsym c))) rG1 0 = σ9 := by
    rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b rG1 (by decide)])]
  rw [h9b] at hclG1_3
  have hAcc9 := hAccBaseEq σ9 hG9 (by simp (disch := decide) only [σ9, σ1, setR_other, hWb])
  have hAdd := ifE_spec (w := encodeQuantumCircuit c) B (.reg rFL)
    (symEmitAddSubEx false (eAccBase bOut) (.add (.reg rG3) e2BB) (.add (.reg rG3) (.reg symMULS)) (.add (.add (.reg rG3) (.reg symMULS)) (.reg cwB)))
    (symEmitAddSubEx false (.sub (.reg rG3) (.add (.add (.mul (.const 2) (.reg symMULS)) (.reg cwB)) (.reg cwC))) (.add (.reg rG3) e2BB) (.add (.reg rG3) (.reg symMULS)) (.add (.add (.reg rG3) (.reg symMULS)) (.reg cwB)))
    σ9 σ9 p p (cb B 70000 3)
    (E (Wsym c) (addSubG (Bsym c) false (accAt idx) (mulOut (Bsym c) (cb0 + 2 * MULSsym c)) (cb0 + 3 * MULSsym c) (cb0 + 3 * MULSsym c + Bsym c)))
    (hc9 rCF (by decide)) (fun r hr => hc9 r (sym_tmps_sub_scratch r hr))
    (by decide) (by decide) (by simp (disch := decide) only [Ex.AllLe, σ9, σ1, setR_other, setR_same]; omega)
    (fun h0 => by
      simp (disch := decide) only [Ex.eval, σ9, σ1, setR_other, setR_same] at h0
      have hA := symEmitAddSubEx_spec (w := encodeQuantumCircuit c) B false
        (eAccBase bOut) (.add (.reg rG3) e2BB) (.add (.reg rG3) (.reg symMULS)) (.add (.add (.reg rG3) (.reg symMULS)) (.reg cwB))
        (by cases bOut <;> decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by cases bOut <;> decide) (by decide) (by decide) (by decide)
        σ9 p hc9
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b symA1 (by decide)])
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b symA2 (by decide)])
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b symA3 (by decide)])
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b symA4 (by decide)])
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b cwQ1 (by decide)])
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b cwQ2 (by decide)])
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b cwQ3 (by decide)])
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b cwQ4 (by decide)])
        hB1 (by simp [hG9 cwB (by decide), SYMG_B]; omega)
        hAcc9.2
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ9, setR_same, hG9 cwB (by decide), SYMG_B]
            have : 2 * Bsym c ≤ 2 * Bsym c * Bsym c := Nat.le_mul_of_pos_right _ hBsym1
            have : 2 * Bsym c * Bsym c ≤ MULSsym c := by unfold MULSsym MULSTRIDE; have := Nat.mul_le_mul_right (Bsym c) (show 2 * Bsym c ≤ 2 * Bsym c + 1 by omega); omega
            unfold ACCCELLsym at hcb_le; omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ9, setR_same, hG9 symMULS (by decide), SYMG_MULS]; unfold ACCCELLsym at hcb_le; omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ9, setR_same, hG9 symMULS (by decide), hG9 cwB (by decide), SYMG_MULS, SYMG_B]; unfold ACCCELLsym at hcb_le; omega)
        (by simp (disch := decide) only [Ex.eval, hAcc9.1, σ9, setR_same, hG9 cwB (by decide), hG9 symMULS (by decide), hG9 rW (by decide), SYMG_B, SYMG_MULS, SYMG_W]
            have : 2 * Bsym c * Bsym c ≤ MULSsym c := by unfold MULSsym MULSTRIDE; have := Nat.mul_le_mul_right (Bsym c) (show 2 * Bsym c ≤ 2 * Bsym c + 1 by omega); omega
            unfold ACCCELLsym at hcb_le; omega)
      refine hA.out ?_
      simp (disch := decide) only [Ex.eval, hAcc9.1, σ9, setR_same, hG9 rW (by decide), hG9 cwB (by decide), hG9 symMULS (by decide), SYMG_W, SYMG_B, SYMG_MULS, accAt, h0, ↓reduceIte]
      have h3 : cb0 + 2 * MULSsym c + MULSsym c = cb0 + 3 * MULSsym c := by omega
      rw [h3]; rfl)
    (fun hnz => by
      simp (disch := decide) only [Ex.eval, σ9, σ1, setR_other, setR_same] at hnz
      have hPrevEq : cb0 + 2 * MULSsym c - (2 * MULSsym c + Bsym c + Csym c) = cellBase (idx - 1) + 3 * MULSsym c := by
        have hcb_succ : cb0 = cellBase (idx - 1) + ACCCELLsym c := by
          dsimp only [cb0, cellBase]
          have hmul : idx * ACCCELLsym c = (idx - 1) * ACCCELLsym c + ACCCELLsym c := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
          omega
        rw [hcb_succ]; unfold ACCCELLsym; omega
      have hA := symEmitAddSubEx_spec (w := encodeQuantumCircuit c) B false
        (.sub (.reg rG3) (.add (.add (.mul (.const 2) (.reg symMULS)) (.reg cwB)) (.reg cwC)))
        (.add (.reg rG3) e2BB) (.add (.reg rG3) (.reg symMULS)) (.add (.add (.reg rG3) (.reg symMULS)) (.reg cwB))
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        σ9 p hc9
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b symA1 (by decide)])
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b symA2 (by decide)])
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b symA3 (by decide)])
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b symA4 (by decide)])
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b cwQ1 (by decide)])
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b cwQ2 (by decide)])
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b cwQ3 (by decide)])
        (by simp (disch := decide) only [σ9, σ1, setR_other, hZ_b cwQ4 (by decide)])
        hB1 (by simp [hG9 cwB (by decide), SYMG_B]; omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ9, setR_same, hG9 symMULS (by decide), hG9 cwB (by decide), hG9 cwC (by decide), SYMG_MULS, SYMG_B, SYMG_C]
            unfold ACCCELLsym at hcb_le; omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ9, setR_same, hG9 cwB (by decide), SYMG_B]
            have : 2 * Bsym c ≤ 2 * Bsym c * Bsym c := Nat.le_mul_of_pos_right _ hBsym1
            have : 2 * Bsym c * Bsym c ≤ MULSsym c := by unfold MULSsym MULSTRIDE; have := Nat.mul_le_mul_right (Bsym c) (show 2 * Bsym c ≤ 2 * Bsym c + 1 by omega); omega
            unfold ACCCELLsym at hcb_le; omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ9, setR_same, hG9 symMULS (by decide), SYMG_MULS]; unfold ACCCELLsym at hcb_le; omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ9, setR_same, hG9 symMULS (by decide), hG9 cwB (by decide), SYMG_MULS, SYMG_B]; unfold ACCCELLsym at hcb_le; omega)
        (by simp (disch := decide) only [Ex.eval, σ9, setR_same, hG9 cwB (by decide), hG9 cwC (by decide), hG9 symMULS (by decide), hG9 rW (by decide), SYMG_B, SYMG_C, SYMG_MULS, SYMG_W]
            have : 2 * Bsym c * Bsym c ≤ MULSsym c := by unfold MULSsym MULSTRIDE; have := Nat.mul_le_mul_right (Bsym c) (show 2 * Bsym c ≤ 2 * Bsym c + 1 by omega); omega
            unfold ACCCELLsym at hcb_le; omega)
      refine hA.out ?_
      simp (disch := decide) only [Ex.eval, σ9, setR_same, hG9 rW (by decide), hG9 cwB (by decide), hG9 cwC (by decide), hG9 symMULS (by decide), SYMG_W, SYMG_B, SYMG_C, SYMG_MULS, accAt, hnz, ↓reduceIte, hPrevEq]
      have h3 : cb0 + 2 * MULSsym c + MULSsym c = cb0 + 3 * MULSsym c := by omega
      rw [h3]; rfl)
  have hclG3 := clear_spec (w := encodeQuantumCircuit c) rG3 σ9 p
  have h91 : setR σ9 rG3 0 = σ1 := by
    rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σ1, setR_other, hZ_b rG3 (by decide)])]
  rw [h91] at hclG3
  have hclFL := clear_spec (w := encodeQuantumCircuit c) rFL σ1 p
  have h1b : setR σ1 rFL 0 = σb := by
    rw [setR_setR, setR_of_eq _ _ _ (hZ_b rFL (by decide))]
  rw [h1b] at hclFL
  refine ((hsG1_3.seq (hsG2_3.seq (hAdv2.seq (hM3.seq (hclG2_3.seq (hclG1_3.seq (hAdd.seq (hclG3.seq hclFL)))))))).mono ?_).out ?_
  · have h6le : ∀ v ≤ B, 6 * v + 2 ≤ cb B 10 4 := fun v hv =>
      Nat.le_trans (cb_lin (B := B) 6 2 hv) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    have d620 := cb_d (B := B) (c := 620) (d := 2) (d' := 4) (by decide)
    have d2000 := cb_d (B := B) (c := 2000) (d := 2) (d' := 4) (by decide)
    have d70000 := cb_d (B := B) (c := 70000) (d := 3) (d' := 4) (by decide)
    have dIf : cb B (Ex.reg rFL).cc (Ex.reg rFL).dd ≤ cb B 100 4 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hlin4 : 6 * B + 6 ≤ cb B 12 4 :=
      Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    have c5 := h6le (σ9b rG2) (by simp [σ9b, setR_same]; unfold mulOut; unfold ACCCELLsym at hcb_le; omega)
    have c6 := h6le (setR σ9 rG1 (mulOut (Bsym c) (cb0 + MULSsym c)) rG1) (by simp [setR_same]; unfold mulOut; unfold ACCCELLsym at hcb_le; omega)
    have c7 := h6le (σ9 rG3) (by simp [σ9, setR_same]; unfold ACCCELLsym at hcb_le; omega)
    have c8 := h6le (σ1 rFL) (by simp [σ1, setR_same]; omega)
    simp only [cb] at d620 d2000 d70000 dIf hlin4 c5 c6 c7 c8 ⊢; omega
  · simp only [List.nil_append, List.append_nil]; rw [← E_append]

private theorem symEmitAccCell_spec {n : Nat} (c : QuantumCircuit n) (B p w T a b : Nat) (bOut : Bool)
    (σb : Regs NR) (hcb : Clean σb)
    (hGb : ∀ r : Rg, r.val ≤ 19 → σb r = SYMG c r)
    (hWb : σb symW = w) (hTb : σb symT = T)
    (hL1b : σb symL1 = a) (hL2b : σb symL2 = b)
    (hZ_b : ∀ r : Rg, r ∈ ([rFL, rG1, rG2, rG3, symA1, symA2, symA3, symA4, symL3, symL3C, symL4, symL4C, cwQ1, cwQ2, cwQ3, cwQ4] : List Rg) → σb r = 0)
    (hw : w ≤ n) (hT : T ≤ Lsym c) (ha : a < Ssym c) (hb : b < Ssym c)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let bIdx := if bOut then 1 else 0
    let base := symAccBase c w bIdx
    let cellBase := fun idx : Nat => base + Bsym c + idx * ACCCELLsym c
    let accAt := fun idx : Nat => if idx = 0 then base else cellBase (idx - 1) + 3 * MULSsym c
    let idx := a * Ssym c + b
    let cb0 := cellBase idx
    let dReg := symTabBase c w T + symCellOff c a b
    let bin1Reg :=
      if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ Msym c - w then binReg c (w - 1) (a - 1) else 0)
      else (if a ≤ w ∧ 0 < b ∧ b ≤ Msym c - w then binReg c w a else 0)
    let bin2Reg :=
      if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ Msym c - w then binReg c (Msym c - w) b else 0)
      else (if a ≤ w ∧ 0 < b ∧ b ≤ Msym c - w then binReg c (Msym c - w - 1) (b - 1) else 0)
    Runs (encodeQuantumCircuit c) (symEmitAccCell bOut) σb p σb p (cb B 450000 4)
      (E (Wsym c) (
        mulRegG (Bsym c) dReg dReg cb0 ++
        mulRegG (Bsym c) bin1Reg bin2Reg (cb0 + MULSsym c) ++
        mulRegG (Bsym c) (mulOut (Bsym c) (cb0 + MULSsym c)) (mulOut (Bsym c) cb0) (cb0 + 2 * MULSsym c) ++
        addSubG (Bsym c) false (accAt idx) (mulOut (Bsym c) (cb0 + 2 * MULSsym c)) (cb0 + 3 * MULSsym c) (cb0 + 3 * MULSsym c + Bsym c))) := by
  intro bIdx base cellBase accAt
  have lb := sym_layout_bounds c
  have hord := symLayout_order c
  have hwb := sym_w_bounds c B w T hB hw hT
  have hB1 : 1 ≤ B := by omega
  have hBsym1 : 1 ≤ Bsym c := by unfold Bsym; omega
  let tabBase := symTabBase c w T
  let tailBase := base + Bsym c + CELLSsym c * ACCCELLsym c
  have hWstrEnd : wBase c w + WSTRIDEsym c ≤ OUTsym c := by
    have : (w + 1) * WSTRIDEsym c ≤ (n + 1) * WSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; unfold wBase OUTsym; omega
  have hTailEnd : tailBase + (4 * Bsym c + 4 * Csym c + 1) ≤ OUTsym c := by
    have h1 : tailBase + (4 * Bsym c + 4 * Csym c + 1) = base + ACCSTRIDEsym c := by
      dsimp only [tailBase]; unfold ACCSTRIDEsym; omega
    have h2 : base + ACCSTRIDEsym c ≤ wBase c w + WSTRIDEsym c := by
      dsimp only [base, bIdx]; unfold symAccBase WSTRIDEsym; cases bOut <;> simp <;> omega
    omega
  have hAccBaseEq : ∀ σ : Regs NR, (∀ r : Rg, r.val ≤ 19 → σ r = SYMG c r) → σ symW = w →
      (eAccBase bOut).eval σ = base ∧ (eAccBase bOut).AllLe σ B := by
    intro σ hG hW
    have hWB : wBase c w ≤ OUTsym c := hwb.1
    have hSim := hG symSIM (by decide); have hWstr := hG symWSTR (by decide)
    have hL := hG cwL (by decide); have hStep := hG symSTEP (by decide); have hAcc := hG symACC (by decide)
    have hWstrDef : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl
    have hWBaseDef : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl
    have hLdef : Lsym c = c.gates.length := rfl
    cases bOut
    · constructor
      · simp [eAccBase, eWBase, Ex.eval, hSim, hWstr, hL, hStep, hW, base, bIdx, symAccBase, wBase, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP]
      · simp [eAccBase, eWBase, Ex.AllLe, Ex.eval, hSim, hWstr, hL, hStep, hW, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP]
        omega
    · constructor
      · simp [eAccBase, eWBase, Ex.eval, hSim, hWstr, hL, hStep, hAcc, hW, base, bIdx, symAccBase, wBase, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP, SYMG_ACC]
      · simp [eAccBase, eWBase, Ex.AllLe, Ex.eval, hSim, hWstr, hL, hStep, hAcc, hW, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP, SYMG_ACC]
        omega
  have h2BB_le : 2 * Bsym c * Bsym c ≤ MULSsym c := by
    unfold MULSsym MULSTRIDE
    have : (2 * Bsym c) * Bsym c ≤ (2 * Bsym c + 1) * Bsym c := Nat.mul_le_mul_right _ (by omega)
    omega
  let idx := a * Ssym c + b
  let cb0 := cellBase idx
  let dReg := tabBase + symCellOff c a b
  have hidx_lt : idx < CELLSsym c := by
    have : a * Ssym c + Ssym c ≤ Ssym c * Ssym c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ha
    unfold CELLSsym; omega
  have hcb_le : cb0 + ACCCELLsym c ≤ tailBase := by
    dsimp only [cb0, cellBase, tailBase]
    have : (idx + 1) * ACCCELLsym c ≤ CELLSsym c * ACCCELLsym c := Nat.mul_le_mul_right _ hidx_lt
    rw [Nat.succ_mul] at this; omega
  have hdReg_le : dReg ≤ OUTsym c := by
    have h1 : symCellOff c a b ≤ TBYTESsym c := by
      unfold symCellOff TBYTESsym; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hidx_lt)
    have h2 : tabBase + TBYTESsym c ≤ OUTsym c := by
      have h3 : T * STEPSTRIDEsym c + TBYTESsym c ≤ (Lsym c + 1) * STEPSTRIDEsym c := by
        have h4 : (T + 1) * STEPSTRIDEsym c ≤ (Lsym c + 1) * STEPSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h4; unfold STEPSTRIDEsym at h4 ⊢; omega
      have h5 : wBase c w + WSTRIDEsym c ≤ OUTsym c := by
        have : (w + 1) * WSTRIDEsym c ≤ (n + 1) * WSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; unfold wBase OUTsym; omega
      have hWstrDef : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl
      dsimp only [tabBase]; unfold symTabBase; omega
    dsimp only [dReg]; omega
  have hsFL := setE_to (w := encodeQuantumCircuit c) B rFL (by decide) (.add (.mul (.reg symL1) (.reg symS)) (.reg symL2))
    (by decide) σb p hcb
    (by simp [Ex.AllLe, Ex.eval, hL1b, hL2b, hGb symS (by decide), SYMG_S]; omega)
    (hZ_b rFL (by decide)) idx (by simp [Ex.eval, hL1b, hL2b, hGb symS (by decide), SYMG_S, idx]) (by decide)
  let σ1 := setR σb rFL idx
  have hc1 : Clean σ1 := hcb.setR _ (by decide) _
  have hG1 : ∀ r : Rg, r.val ≤ 19 → σ1 r = SYMG c r := fun r hr => by
    dsimp only [σ1]; rw [setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ rFL.val))]; exact hGb r hr
  have hAcc1 := hAccBaseEq σ1 hG1 (by simp (disch := decide) only [σ1, setR_other, hWb])
  have hAccCellAll1 : eAccCell.AllLe σ1 B := by
    have h3M : 3 * MULSsym c ≤ ACCCELLsym c := by unfold ACCCELLsym; omega
    have h3MB : 3 * MULSsym c + Bsym c ≤ ACCCELLsym c := by unfold ACCCELLsym; omega
    have h3MBC : 3 * MULSsym c + Bsym c + Csym c = ACCCELLsym c := rfl
    simp [Ex.AllLe, Ex.eval, hG1 symMULS (by decide), hG1 cwB (by decide), hG1 cwC (by decide), SYMG_MULS, SYMG_B, SYMG_C]; omega
  have hAccCellEq1 : eAccCell.eval σ1 = ACCCELLsym c := by
    simp [Ex.eval, hG1 symMULS (by decide), hG1 cwB (by decide), hG1 cwC (by decide), SYMG_MULS, SYMG_B, SYMG_C]; rfl
  have hFL1 : σ1 rFL = idx := by simp [σ1, setR_same]
  have hsG3 := setE_to (w := encodeQuantumCircuit c) B rG3 (by decide)
    (.add (.add (eAccBase bOut) (.reg cwB)) (.mul (.reg rFL) eAccCell)) (by cases bOut <;> decide) σ1 p hc1
    ⟨by rw [show Ex.eval σ1 (.add (eAccBase bOut) (.reg cwB)) = Ex.eval σ1 (eAccBase bOut) + σ1 cwB from rfl,
            show Ex.eval σ1 (.mul (.reg rFL) eAccCell) = σ1 rFL * Ex.eval σ1 eAccCell from rfl,
            hAcc1.1, hG1 cwB (by decide), SYMG_B, hFL1, hAccCellEq1]; change cb0 ≤ B; omega,
     ⟨by simp [Ex.eval, hAcc1.1, hG1 cwB (by decide), SYMG_B]; omega,
      hAcc1.2,
      by simp [Ex.AllLe, hG1 cwB (by decide), SYMG_B]; omega⟩,
     ⟨by rw [show Ex.eval σ1 (.reg rFL) = σ1 rFL from rfl, hFL1, hAccCellEq1]; dsimp only [cb0, cellBase] at hcb_le; omega,
      by simp [Ex.AllLe, hFL1]; omega,
      hAccCellAll1⟩⟩
    (by simp (disch := decide) only [σ1, setR_other, hZ_b rG3 (by decide)])
    cb0 (by rw [show Ex.eval σ1 (.add (.add (eAccBase bOut) (.reg cwB)) (.mul (.reg rFL) eAccCell)) =
                Ex.eval σ1 (eAccBase bOut) + σ1 cwB + σ1 rFL * Ex.eval σ1 eAccCell from rfl,
                hAcc1.1, hG1 cwB (by decide), SYMG_B, hFL1, hAccCellEq1]) (by cases bOut <;> decide)
  let σ2 := setR σ1 rG3 cb0
  have hc2 : Clean σ2 := hc1.setR _ (by decide) _
  have hG2 : ∀ r : Rg, r.val ≤ 19 → σ2 r = SYMG c r := fun r hr => by
    dsimp only [σ2]; rw [setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ rG3.val))]; exact hG1 r hr
  have hsG1_1 := setE_to (w := encodeQuantumCircuit c) B rG1 (by decide)
    (.add eTabBase (.mul (.reg rFL) (.reg cwB))) (by decide) σ2 p hc2
    (by have hTB_eq : SIMBASEsym c + w * WSTRIDEsym c + T * STEPSTRIDEsym c = tabBase := rfl
        have hOff_le : idx * Bsym c ≤ TBYTESsym c := Nat.mul_le_mul_right _ (Nat.le_of_lt hidx_lt)
        have hWB : wBase c w ≤ OUTsym c := hwb.1
        have hTB_le : tabBase ≤ OUTsym c := hwb.2.1
        have hW2 : σ2 symW = w := by simp (disch := decide) only [σ2, σ1, setR_other, hWb]
        have hT2 : σ2 symT = T := by simp (disch := decide) only [σ2, σ1, setR_other, hTb]
        have hFL2 : σ2 rFL = idx := by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]
        simp [Ex.AllLe, Ex.eval, hW2, hT2, hFL2, hG2 symSIM (by decide), hG2 symWSTR (by decide),
          hG2 symSTEP (by decide), hG2 cwB (by decide), SYMG_SIM, SYMG_WSTR, SYMG_STEP, SYMG_B]
        have hIdxOff : idx * Bsym c = symCellOff c a b := rfl
        have hIdxB : idx < CELLSsym c := hidx_lt
        have hT_le : T ≤ c.gates.length := hT
        unfold wBase at hWB; dsimp only [tabBase] at hTB_le; unfold symTabBase wBase at hTB_le
        dsimp only [dReg, tabBase] at hdReg_le; unfold symTabBase wBase at hdReg_le; omega)
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ_b rG1 (by decide)])
    dReg (by
      have hW2 : σ2 symW = w := by simp (disch := decide) only [σ2, σ1, setR_other, hWb]
      have hT2 : σ2 symT = T := by simp (disch := decide) only [σ2, σ1, setR_other, hTb]
      have hFL2 : σ2 rFL = idx := by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]
      simp [Ex.eval, hW2, hT2, hFL2, hG2 symSIM (by decide), hG2 symWSTR (by decide),
        hG2 symSTEP (by decide), hG2 cwB (by decide), SYMG_SIM, SYMG_WSTR, SYMG_STEP, SYMG_B]; rfl)
    (by decide)
  let σ3 := setR σ2 rG1 dReg
  have hc3 : Clean σ3 := hc2.setR _ (by decide) _
  have hsG2_1 := setE_to (w := encodeQuantumCircuit c) B rG2 (by decide) (.reg rG1) (by decide) σ3 p hc3
    (by simp [Ex.AllLe, σ3, setR_same]; omega)
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ_b rG2 (by decide)])
    dReg (by simp [Ex.eval, σ3, setR_same]) (by decide)
  let σ4 := setR σ3 rG2 dReg
  have hc4 : Clean σ4 := hc3.setR _ (by decide) _
  have hM1 := symEmitMulReg_spec (w := encodeQuantumCircuit c) B σ4 p hc4
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ_b symL3 (by decide)])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ_b symL3C (by decide)])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ_b symL4 (by decide)])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ_b symL4C (by decide)])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ_b symA1 (by decide)])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ_b symA2 (by decide)])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ_b symA3 (by decide)])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ_b symA4 (by decide)])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ_b cwQ1 (by decide)])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ_b cwQ2 (by decide)])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ_b cwQ3 (by decide)])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ_b cwQ4 (by decide)])
    hB1 (by simp (disch := decide) only [σ4, σ3, setR_other, hG2 cwC (by decide), hG2 cwB (by decide)]; rfl)
    (by simp (disch := decide) only [σ4, σ3, setR_other, setR_same, hG2 cwB (by decide), hG2 cwC (by decide), hG2 rW (by decide), SYMG_B, SYMG_C, SYMG_W]
        simp (disch := decide) only [σ2, setR_same]
        change 20 * (dReg + dReg + cb0 + MULSsym c + Bsym c + Csym c + Wsym c + 20) ≤ B; omega)
  simp (disch := decide) only [σ4, σ3, setR_other, setR_same, hG2 rW (by decide), hG2 cwB (by decide), SYMG_W, SYMG_B] at hM1
  simp (disch := decide) only [σ2, setR_same] at hM1
  have hclG2_1 := clear_spec (w := encodeQuantumCircuit c) rG2 σ4 p
  have h43 : setR σ4 rG2 0 = σ3 := by
    rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ_b rG2 (by decide)])]
  rw [h43] at hclG2_1
  have hclG1_1 := clear_spec (w := encodeQuantumCircuit c) rG1 σ3 p
  have h32 : setR σ3 rG1 0 = σ2 := by
    rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σ2, σ1, setR_other, hZ_b rG1 (by decide)])]
  rw [h32] at hclG1_1
  have hAdv1 := symAdvG3_spec (w := encodeQuantumCircuit c) B σ2 p hc2
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ_b symA1 (by decide)])
    (by simp (disch := decide) only [σ2, setR_same, hG2 symMULS (by decide), SYMG_MULS]; unfold ACCCELLsym at hcb_le; omega)
  have hAdv1_eq : setR σ2 rG3 (σ2 rG3 + σ2 symMULS) = setR σ1 rG3 (cb0 + MULSsym c) := by
    simp (disch := decide) only [σ2, setR_setR, setR_same, setR_other, hG1 symMULS (by decide), SYMG_MULS]
  rw [hAdv1_eq] at hAdv1
  let σ5 := setR σ1 rG3 (cb0 + MULSsym c)
  have hc5 : Clean σ5 := hc1.setR _ (by decide) _
  have hG5 : ∀ r : Rg, r.val ≤ 19 → σ5 r = SYMG c r := fun r hr => by
    dsimp only [σ5]; rw [setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ rG3.val))]; exact hG1 r hr
  have hBin := symSetBinRegs_spec c B p w bOut σ5 hc5 hG5
    (by simp (disch := decide) only [σ5, σ1, setR_other, hWb]) hw
    (by simp (disch := decide) only [σ5, σ1, setR_other, hL1b]; exact ha)
    (by simp (disch := decide) only [σ5, σ1, setR_other, hL2b]; exact hb)
    (by simp (disch := decide) only [σ5, σ1, setR_other, hZ_b symA1 (by decide)])
    (by simp (disch := decide) only [σ5, σ1, setR_other, hZ_b rG1 (by decide)])
    (by simp (disch := decide) only [σ5, σ1, setR_other, hZ_b rG2 (by decide)])
    hB
  simp (disch := decide) only [σ5, σ1, setR_other, hL1b, hL2b] at hBin
  let bin1Reg :=
    if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ Msym c - w then binReg c (w - 1) (a - 1) else 0)
    else (if a ≤ w ∧ 0 < b ∧ b ≤ Msym c - w then binReg c w a else 0)
  let bin2Reg :=
    if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ Msym c - w then binReg c (Msym c - w) b else 0)
    else (if a ≤ w ∧ 0 < b ∧ b ≤ Msym c - w then binReg c (Msym c - w - 1) (b - 1) else 0)
  have hbin_le : ∀ r k, r < Ssym c → k < Ssym c → binReg c r k ≤ SIMBASEsym c := fun r k hr hk => by
    unfold binReg SIMBASEsym TBYTESsym
    have hlt : r * Ssym c + k < CELLSsym c := by
      have : r * Ssym c + Ssym c ≤ Ssym c * Ssym c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
      unfold CELLSsym; omega
    have := Nat.mul_le_mul_right (Bsym c) (Nat.le_of_lt hlt); omega
  have hbin1_le : bin1Reg ≤ SIMBASEsym c := by
    dsimp only [bin1Reg]; cases bOut <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
    · exact hbin_le _ _ (by unfold Ssym Msym; omega) (by exact ha)
    · exact Nat.zero_le _
    · exact hbin_le _ _ (by unfold Ssym Msym; omega) (by omega)
    · exact Nat.zero_le _
  have hbin2_le : bin2Reg ≤ SIMBASEsym c := by
    dsimp only [bin2Reg]; cases bOut <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
    · exact hbin_le _ _ (by unfold Ssym; omega) (by omega)
    · exact Nat.zero_le _
    · exact hbin_le _ _ (by unfold Ssym; omega) (by exact hb)
    · exact Nat.zero_le _
  let σ6 := setR (setR σ5 rG1 bin1Reg) rG2 bin2Reg
  have hc6 : Clean σ6 := (hc5.setR _ (by decide) _).setR _ (by decide) _
  have hM2 := symEmitMulReg_spec (w := encodeQuantumCircuit c) B σ6 p hc6
    (by simp (disch := decide) only [σ6, σ5, σ1, setR_other, hZ_b symL3 (by decide)])
    (by simp (disch := decide) only [σ6, σ5, σ1, setR_other, hZ_b symL3C (by decide)])
    (by simp (disch := decide) only [σ6, σ5, σ1, setR_other, hZ_b symL4 (by decide)])
    (by simp (disch := decide) only [σ6, σ5, σ1, setR_other, hZ_b symL4C (by decide)])
    (by simp (disch := decide) only [σ6, σ5, σ1, setR_other, hZ_b symA1 (by decide)])
    (by simp (disch := decide) only [σ6, σ5, σ1, setR_other, hZ_b symA2 (by decide)])
    (by simp (disch := decide) only [σ6, σ5, σ1, setR_other, hZ_b symA3 (by decide)])
    (by simp (disch := decide) only [σ6, σ5, σ1, setR_other, hZ_b symA4 (by decide)])
    (by simp (disch := decide) only [σ6, σ5, σ1, setR_other, hZ_b cwQ1 (by decide)])
    (by simp (disch := decide) only [σ6, σ5, σ1, setR_other, hZ_b cwQ2 (by decide)])
    (by simp (disch := decide) only [σ6, σ5, σ1, setR_other, hZ_b cwQ3 (by decide)])
    (by simp (disch := decide) only [σ6, σ5, σ1, setR_other, hZ_b cwQ4 (by decide)])
    hB1 (by simp (disch := decide) only [σ6, setR_other, hG5 cwC (by decide), hG5 cwB (by decide), SYMG_B]; rfl)
    (by simp (disch := decide) only [σ6, setR_other, setR_same, hG5 cwB (by decide), hG5 cwC (by decide), hG5 rW (by decide), SYMG_B, SYMG_C, SYMG_W]
        simp (disch := decide) only [σ5, setR_same]
        change 20 * (bin1Reg + bin2Reg + (cb0 + MULSsym c) + MULSsym c + Bsym c + Csym c + Wsym c + 20) ≤ B
        unfold ACCCELLsym at hcb_le; omega)
  simp (disch := decide) only [σ6, setR_other, setR_same, hG5 rW (by decide), hG5 cwB (by decide), SYMG_W, SYMG_B] at hM2
  simp (disch := decide) only [σ5, setR_same] at hM2
  have hclG2_2 := clear_spec (w := encodeQuantumCircuit c) rG2 σ6 p
  have h65a : setR σ6 rG2 0 = setR σ5 rG1 bin1Reg := by
    rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σ5, σ1, setR_other, hZ_b rG2 (by decide)])]
  rw [h65a] at hclG2_2
  have hclG1_2 := clear_spec (w := encodeQuantumCircuit c) rG1 (setR σ5 rG1 bin1Reg) p
  have h65b : setR (setR σ5 rG1 bin1Reg) rG1 0 = σ5 := by
    rw [setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σ5, σ1, setR_other, hZ_b rG1 (by decide)])]
  rw [h65b] at hclG1_2
  have hTail := symEmitAccCellTail_spec c B p w T a b bOut σb hcb hGb hWb hZ_b hw hT ha hb hB
  refine ((hsFL.seq (hsG3.seq (hsG1_1.seq (hsG2_1.seq (hM1.seq (hclG2_1.seq (hclG1_1.seq
    (hAdv1.seq (hBin.seq (hM2.seq (hclG2_2.seq (hclG1_2.seq hTail)))))))))))).mono ?_).out ?_
  · have h6le : ∀ v ≤ B, 6 * v + 2 ≤ cb B 10 4 := fun v hv =>
      Nat.le_trans (cb_lin (B := B) 6 2 hv) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    have d620 := cb_d (B := B) (c := 620) (d := 2) (d' := 4) (by decide)
    have d2000 := cb_d (B := B) (c := 2000) (d := 2) (d' := 4) (by decide)
    have d6000 := cb_d (B := B) (c := 6000) (d := 3) (d' := 4) (by decide)
    have c1 := h6le (σ4 rG2) (by simp [σ4, setR_same]; omega)
    have c2 := h6le (σ3 rG1) (by simp [σ3, setR_same]; omega)
    have c3 := h6le (σ6 rG2) (by simp [σ6, setR_same]; omega)
    have c4 := h6le (setR σ5 rG1 bin1Reg rG1) (by simp [setR_same]; omega)
    simp only [cb] at d620 d2000 d6000 c1 c2 c3 c4 ⊢; omega
  · simp only [List.nil_append]; rw [← E_append, ← E_append]; congr 1; simp only [List.append_assoc]; rfl

theorem symEmitAccBlock_spec {n : Nat} (c : QuantumCircuit n) (B p w T H : Nat) (bOut : Bool)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B)
    (hw : w ≤ n) (hT : T ≤ Lsym c) (hH : H ≤ Lsym c) :
    let σ0 := setR (setR (setR (setR (SYMG c) symW w) symWC (n + 1 - w)) symT T) symH H
    Runs (encodeQuantumCircuit c) (symEmitAccBlock bOut) σ0 p σ0 p (cb B 800000 6)
      (E (Wsym c) (symAccBlockNG c w T H bOut)) := by
  intro σ0
  have lb := sym_layout_bounds c
  have hord := symLayout_order c
  have hwb := sym_w_bounds c B w T hB hw hT
  have hc0 : Clean σ0 := (((SYMG_clean c).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _ |>.setR _ (by decide) _
  have hG0 : ∀ r : Rg, r.val ≤ 19 → σ0 r = SYMG c r := fun r hr => by
    simp [σ0, setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ symH.val)),
      setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ symT.val)),
      setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ symWC.val)),
      setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ symW.val))]
  have hS0 : σ0 symS = Ssym c := hG0 symS (by decide)
  have hL10 : σ0 symL1 = 0 := by simp (disch := decide) only [σ0, setR_other]; exact SYMG_hi c _ (by decide)
  have hL1C0 : σ0 symL1C = 0 := by simp (disch := decide) only [σ0, setR_other]; exact SYMG_hi c _ (by decide)
  let bIdx := if bOut then 1 else 0
  let base := symAccBase c w bIdx
  let tabBase := symTabBase c w T
  let cellBase (idx : Nat) : Nat := base + Bsym c + idx * ACCCELLsym c
  let accAt (idx : Nat) : Nat := if idx = 0 then base else cellBase (idx - 1) + 3 * MULSsym c
  let tailBase := base + Bsym c + CELLSsym c * ACCCELLsym c
  have hBaseLe : base + ACCSTRIDEsym c ≤ OUTsym c := by
    have h1 : wBase c w + WSTRIDEsym c ≤ OUTsym c := by
      unfold wBase OUTsym
      have : (w + 1) * WSTRIDEsym c ≤ (n + 1) * WSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; omega
    have h2 : base + ACCSTRIDEsym c ≤ wBase c w + WSTRIDEsym c := by
      dsimp only [base, bIdx]; unfold symAccBase WSTRIDEsym; split <;> omega
    omega
  have hTailLe : tailBase + 4 * Bsym c + 4 * Csym c + 1 = base + ACCSTRIDEsym c := by
    dsimp only [tailBase]; unfold ACCSTRIDEsym; omega
  have hAccBaseEq : ∀ σ : Regs NR, (∀ r : Rg, r.val ≤ 19 → σ r = SYMG c r) → σ symW = w →
      (eAccBase bOut).eval σ = base ∧ (eAccBase bOut).AllLe σ B := by
    intro σ hG hW
    have hLS : (Lsym c + 1) * STEPSTRIDEsym c ≤ WSTRIDEsym c := by unfold WSTRIDEsym; omega
    have hWB : wBase c w ≤ OUTsym c := hwb.1
    have hWstrEnd : wBase c w + WSTRIDEsym c ≤ OUTsym c := by
      unfold wBase OUTsym
      have : (w + 1) * WSTRIDEsym c ≤ (n + 1) * WSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; omega
    have hSim := hG symSIM (by decide); have hWstr := hG symWSTR (by decide)
    have hL := hG cwL (by decide); have hStep := hG symSTEP (by decide); have hAcc := hG symACC (by decide)
    have hWstrDef : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl
    have hWBaseDef : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl
    have hLdef : Lsym c = c.gates.length := rfl
    cases bOut
    · constructor
      · simp [eAccBase, eWBase, Ex.eval, hSim, hWstr, hL, hStep, hW, base, bIdx, symAccBase, wBase, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP]
      · simp [eAccBase, eWBase, Ex.AllLe, Ex.eval, hSim, hWstr, hL, hStep, hW, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP]
        omega
    · constructor
      · simp [eAccBase, eWBase, Ex.eval, hSim, hWstr, hL, hStep, hAcc, hW, base, bIdx, symAccBase, wBase, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP, SYMG_ACC]
      · simp [eAccBase, eWBase, Ex.AllLe, Ex.eval, hSim, hWstr, hL, hStep, hAcc, hW, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP, SYMG_ACC]
        omega
  have h2BB_le : 2 * Bsym c * Bsym c ≤ MULSsym c := by
    unfold MULSsym MULSTRIDE
    have : (2 * Bsym c) * Bsym c ≤ (2 * Bsym c + 1) * Bsym c := Nat.mul_le_mul_right _ (by omega)
    omega
  have hB1 : 1 ≤ B := by omega
  have hBsym1 : 1 ≤ Bsym c := by unfold Bsym; omega
  have hLoopA := loopE_spec (w := encodeQuantumCircuit c) B symL1 symL1C (by decide) (by decide) (by decide)
    (.reg symS) (by decide) _ σ0 p hc0 hL10 hL1C0 (by simp [Ex.AllLe, hS0]; omega) 500000 5 (by decide)
    (fun a => E (Wsym c) ((List.range (Ssym c)).flatMap fun b =>
      let idx := a * Ssym c + b
      let cb := cellBase idx
      let dReg := tabBase + symCellOff c a b
      let bin1Reg :=
        if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ Msym c - w then binReg c (w - 1) (a - 1) else 0)
        else (if a ≤ w ∧ 0 < b ∧ b ≤ Msym c - w then binReg c w a else 0)
      let bin2Reg :=
        if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ Msym c - w then binReg c (Msym c - w) b else 0)
        else (if a ≤ w ∧ 0 < b ∧ b ≤ Msym c - w then binReg c (Msym c - w - 1) (b - 1) else 0)
      mulRegG (Bsym c) dReg dReg cb ++
      mulRegG (Bsym c) bin1Reg bin2Reg (cb + MULSsym c) ++
      mulRegG (Bsym c) (mulOut (Bsym c) (cb + MULSsym c)) (mulOut (Bsym c) cb) (cb + 2 * MULSsym c) ++
      addSubG (Bsym c) false (accAt idx) (mulOut (Bsym c) (cb + 2 * MULSsym c)) (cb + 3 * MULSsym c) (cb + 3 * MULSsym c + Bsym c)))
    (fun a ha => by
      simp only [Ex.eval, hS0] at ha
      let σa := setR (setR σ0 symL1 a) symL1C (Ssym c - a)
      have hca : Clean σa := (hc0.setR _ (by decide) _).setR _ (by decide) _
      have hGa : ∀ r : Rg, r.val ≤ 19 → σa r = SYMG c r := fun r hr => by
        simp [σa, setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ symL1C.val)),
          setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ symL1.val)), hG0 r hr]
      have hSa : σa symS = Ssym c := hGa symS (by decide)
      have hL2a : σa symL2 = 0 := by simp (disch := decide) only [σa, σ0, setR_other]; exact SYMG_hi c _ (by decide)
      have hL2Ca : σa symL2C = 0 := by simp (disch := decide) only [σa, σ0, setR_other]; exact SYMG_hi c _ (by decide)
      have hLoopB := loopE_spec (w := encodeQuantumCircuit c) B symL2 symL2C (by decide) (by decide) (by decide)
        (.reg symS) (by decide) _ σa p hca hL2a hL2Ca (by simp [Ex.AllLe, hSa]; omega) 450000 4 (by decide)
        (fun b => E (Wsym c) (
          let idx := a * Ssym c + b
          let cb := cellBase idx
          let dReg := tabBase + symCellOff c a b
          let bin1Reg :=
            if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ Msym c - w then binReg c (w - 1) (a - 1) else 0)
            else (if a ≤ w ∧ 0 < b ∧ b ≤ Msym c - w then binReg c w a else 0)
          let bin2Reg :=
            if bOut then (if 0 < a ∧ a ≤ w ∧ b ≤ Msym c - w then binReg c (Msym c - w) b else 0)
            else (if a ≤ w ∧ 0 < b ∧ b ≤ Msym c - w then binReg c (Msym c - w - 1) (b - 1) else 0)
          mulRegG (Bsym c) dReg dReg cb ++
          mulRegG (Bsym c) bin1Reg bin2Reg (cb + MULSsym c) ++
          mulRegG (Bsym c) (mulOut (Bsym c) (cb + MULSsym c)) (mulOut (Bsym c) cb) (cb + 2 * MULSsym c) ++
          addSubG (Bsym c) false (accAt idx) (mulOut (Bsym c) (cb + 2 * MULSsym c)) (cb + 3 * MULSsym c) (cb + 3 * MULSsym c + Bsym c)))
        (fun b hb => by
          simp only [Ex.eval, hSa] at hb
          let σb := setR (setR σa symL2 b) symL2C (Ssym c - b)
          have hcb : Clean σb := (hca.setR _ (by decide) _).setR _ (by decide) _
          have hGb : ∀ r : Rg, r.val ≤ 19 → σb r = SYMG c r := fun r hr => by
            simp [σb, setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ symL2C.val)),
              setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ symL2.val)), hGa r hr]
          have hWb : σb symW = w := by simp (disch := decide) only [σb, σa, σ0, setR_other, setR_same]
          have hTb : σb symT = T := by simp (disch := decide) only [σb, σa, σ0, setR_other, setR_same]
          have hL1b : σb symL1 = a := by simp (disch := decide) only [σb, σa, setR_other, setR_same]
          have hL2b : σb symL2 = b := by simp (disch := decide) only [σb, setR_other, setR_same]
          have hZ_b : ∀ r : Rg, r ∈ ([rFL, rG1, rG2, rG3, symA1, symA2, symA3, symA4, symL3, symL3C, symL4, symL4C, cwQ1, cwQ2, cwQ3, cwQ4] : List Rg) → σb r = 0 := by
            intro r hr
            have hne : r ≠ symL2C ∧ r ≠ symL2 ∧ r ≠ symL1C ∧ r ≠ symL1 ∧ r ≠ symH ∧ r ≠ symT ∧ r ≠ symWC ∧ r ≠ symW ∧ 20 ≤ r.val := by
              revert r hr; decide
            simp [σb, σa, σ0, setR_other _ _ hne.1, setR_other _ _ hne.2.1, setR_other _ _ hne.2.2.1,
              setR_other _ _ hne.2.2.2.1, setR_other _ _ hne.2.2.2.2.1, setR_other _ _ hne.2.2.2.2.2.1,
              setR_other _ _ hne.2.2.2.2.2.2.1, setR_other _ _ hne.2.2.2.2.2.2.2.1, SYMG_hi c r hne.2.2.2.2.2.2.2.2]
          exact symEmitAccCell_spec c B p w T a b bOut σb hcb hGb hWb hTb hL1b hL2b hZ_b hw hT ha hb hB)
      refine (hLoopB.mono (cb_c (by decide))).out ?_
      simp only [Ex.eval, hSa]; rw [sym_E_flatMap])
  have hAcc0 := hAccBaseEq σ0 hG0 (by simp (disch := decide) only [σ0, setR_other, setR_same])
  have hZ0 : ∀ r : Rg, r ∈ ([rG3, symA1, symA2, symA3, symA4, cwQ1, cwQ2, cwQ3, cwQ4] : List Rg) → σ0 r = 0 := by
    intro r hr
    have hne : r ≠ symH ∧ r ≠ symT ∧ r ≠ symWC ∧ r ≠ symW ∧ 20 ≤ r.val := by revert r hr; decide
    simp [σ0, setR_other _ _ hne.1, setR_other _ _ hne.2.1, setR_other _ _ hne.2.2.1, setR_other _ _ hne.2.2.2.1, SYMG_hi c r hne.2.2.2.2]
  have hAccCellAll0 : eAccCell.AllLe σ0 B := by
    have h3M : 3 * MULSsym c ≤ ACCCELLsym c := by unfold ACCCELLsym; omega
    have h3MB : 3 * MULSsym c + Bsym c ≤ ACCCELLsym c := by unfold ACCCELLsym; omega
    have h3MBC : 3 * MULSsym c + Bsym c + Csym c = ACCCELLsym c := rfl
    simp [Ex.AllLe, Ex.eval, hG0 symMULS (by decide), hG0 cwB (by decide), hG0 cwC (by decide), SYMG_MULS, SYMG_B, SYMG_C]; omega
  have hAccCellEq0 : eAccCell.eval σ0 = ACCCELLsym c := by
    simp [Ex.eval, hG0 symMULS (by decide), hG0 cwB (by decide), hG0 cwC (by decide), SYMG_MULS, SYMG_B, SYMG_C]; rfl
  have hsTail := setE_to (w := encodeQuantumCircuit c) B rG3 (by decide)
    (.add (.add (eAccBase bOut) (.reg cwB)) (.mul (.reg cwCELLS) eAccCell)) (by cases bOut <;> decide) σ0 p hc0
    ⟨by rw [show Ex.eval σ0 (.add (eAccBase bOut) (.reg cwB)) = Ex.eval σ0 (eAccBase bOut) + σ0 cwB from rfl,
            show Ex.eval σ0 (.mul (.reg cwCELLS) eAccCell) = σ0 cwCELLS * Ex.eval σ0 eAccCell from rfl,
            hAcc0.1, hG0 cwB (by decide), hG0 cwCELLS (by decide), SYMG_B, SYMG_CELLS, hAccCellEq0]; change tailBase ≤ B; omega,
     ⟨by simp [Ex.eval, hAcc0.1, hG0 cwB (by decide), SYMG_B]; omega,
      hAcc0.2,
      by simp [Ex.AllLe, hG0 cwB (by decide), SYMG_B]; omega⟩,
     ⟨by rw [show Ex.eval σ0 (.reg cwCELLS) = σ0 cwCELLS from rfl, hG0 cwCELLS (by decide), SYMG_CELLS, hAccCellEq0]; dsimp only [tailBase] at hTailLe; omega,
      by simp [Ex.AllLe, hG0 cwCELLS (by decide), SYMG_CELLS]; omega,
      hAccCellAll0⟩⟩
    (hZ0 rG3 (by decide)) tailBase
    (by rw [show Ex.eval σ0 (.add (.add (eAccBase bOut) (.reg cwB)) (.mul (.reg cwCELLS) eAccCell)) =
            Ex.eval σ0 (eAccBase bOut) + σ0 cwB + σ0 cwCELLS * Ex.eval σ0 eAccCell from rfl,
            hAcc0.1, hG0 cwB (by decide), hG0 cwCELLS (by decide), SYMG_B, SYMG_CELLS, hAccCellEq0]) (by cases bOut <;> decide)
  let σT := setR σ0 rG3 tailBase
  have hcT : Clean σT := hc0.setR _ (by decide) _
  have hGT : ∀ r : Rg, r.val ≤ 19 → σT r = SYMG c r := fun r hr => by
    dsimp only [σT]; rw [setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ rG3.val))]; exact hG0 r hr
  have hCellsPos : 1 ≤ CELLSsym c := by unfold CELLSsym Ssym; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hLastAccEq : tailBase - (Bsym c + Csym c) = accAt (CELLSsym c) := by
    have hnz : CELLSsym c ≠ 0 := by omega
    simp only [accAt, hnz, ↓reduceIte]
    dsimp only [tailBase, cellBase]
    have hmul : CELLSsym c * ACCCELLsym c = (CELLSsym c - 1) * ACCCELLsym c + ACCCELLsym c := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    unfold ACCCELLsym at hmul ⊢; omega
  have hT1 := symEmitAddSubEx_spec (w := encodeQuantumCircuit c) B false
    (.sub (.reg rG3) (.add (.reg cwB) (.reg cwC))) (.sub (.reg rG3) (.add (.reg cwB) (.reg cwC)))
    (.reg rG3) (.add (.reg rG3) (.mul (.const 4) (.reg cwB)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σT p hcT
    (by simp (disch := decide) only [σT, setR_other, hZ0 symA1 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 symA2 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 symA3 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 symA4 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 cwQ1 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 cwQ2 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 cwQ3 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 cwQ4 (by decide)])
    hB1 (by simp [hGT cwB (by decide), SYMG_B]; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σT, setR_same, hGT cwB (by decide), hGT cwC (by decide), SYMG_B, SYMG_C]; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σT, setR_same, hGT cwB (by decide), hGT cwC (by decide), SYMG_B, SYMG_C]; omega)
    (by simp [Ex.AllLe, σT, setR_same]; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σT, setR_same, hGT cwB (by decide), SYMG_B]; omega)
    (by simp (disch := decide) only [Ex.eval, σT, setR_same, hGT cwB (by decide), hGT cwC (by decide), hGT rW (by decide), SYMG_B, SYMG_C, SYMG_W]; omega)
  simp (disch := decide) only [Ex.eval, σT, setR_same, hGT rW (by decide), hGT cwB (by decide), hGT cwC (by decide), SYMG_W, SYMG_B, SYMG_C, hLastAccEq] at hT1
  have hT2 := symEmitAddSubEx_spec (w := encodeQuantumCircuit c) B false
    (.reg rG3) (.sub (.reg rG3) (.add (.reg cwB) (.reg cwC)))
    (.add (.reg rG3) (.reg cwB)) (.add (.add (.reg rG3) (.mul (.const 4) (.reg cwB))) (.reg cwC))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σT p hcT
    (by simp (disch := decide) only [σT, setR_other, hZ0 symA1 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 symA2 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 symA3 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 symA4 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 cwQ1 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 cwQ2 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 cwQ3 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 cwQ4 (by decide)])
    hB1 (by simp [hGT cwB (by decide), SYMG_B]; omega)
    (by simp [Ex.AllLe, σT, setR_same]; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σT, setR_same, hGT cwB (by decide), hGT cwC (by decide), SYMG_B, SYMG_C]; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σT, setR_same, hGT cwB (by decide), SYMG_B]; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σT, setR_same, hGT cwB (by decide), hGT cwC (by decide), SYMG_B, SYMG_C]; omega)
    (by simp (disch := decide) only [Ex.eval, σT, setR_same, hGT cwB (by decide), hGT cwC (by decide), hGT rW (by decide), SYMG_B, SYMG_C, SYMG_W]; omega)
  simp (disch := decide) only [Ex.eval, σT, setR_same, hGT rW (by decide), hGT cwB (by decide), hGT cwC (by decide), SYMG_W, SYMG_B, SYMG_C, hLastAccEq] at hT2
  have hHT : σT symH = H := by simp (disch := decide) only [σT, σ0, setR_other, setR_same]
  have hMH_le : Msym c * H ≤ Bsym c * Bsym c := by
    have : Msym c ≤ Bsym c := by unfold Bsym; omega
    have : H ≤ Bsym c := by unfold Bsym; omega
    exact Nat.mul_le_mul ‹_› ‹_›
  have hMH_le_Asym : Msym c * H ≤ Asym c := by
    have h1 : Bsym c * Bsym c ≤ MULSsym c := by
      unfold MULSsym MULSTRIDE
      have := Nat.mul_le_mul_right (Bsym c) (show Bsym c ≤ 2 * Bsym c + 1 by omega)
      omega
    omega
  have hT3 := ifE_spec (w := encodeQuantumCircuit c) B
    (.sub (.add (.mul (.reg rM) (.reg symH)) (.const 2)) (.reg cwB))
    (notM (.add (.add (.reg rG3) (.mul (.const 2) (.reg cwB))) (.add (.mul (.reg rM) (.reg symH)) (.const 1))))
    .skip σT σT p p (cb B 3000 2)
    (E (Wsym c) (if Msym c * H + 1 < Bsym c then notG (tailBase + 2 * Bsym c + (Msym c * H + 1)) else []))
    (hcT rCF (by decide)) (fun r hr => hcT r (sym_tmps_sub_scratch r hr))
    (by decide) (by decide)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, hGT rM (by decide), hGT cwB (by decide), hHT, SYMG_M, SYMG_B]; have : Msym c ≤ Asym c := by have hS := lb.2.2.1; unfold Ssym at hS; omega
        have : H ≤ c.gates.length := hH
        omega)
    (fun hlt => by
      simp (disch := decide) only [Ex.eval, hGT rM (by decide), hGT cwB (by decide), hHT, SYMG_M, SYMG_B] at hlt
      have hcond : Msym c * H + 1 < Bsym c := by omega
      simp only [hcond, ↓reduceIte]
      have hn := notM_spec (w := encodeQuantumCircuit c) B
        (.add (.add (.reg rG3) (.mul (.const 2) (.reg cwB))) (.add (.mul (.reg rM) (.reg symH)) (.const 1)))
        (by decide) σT p hcT
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σT, setR_same, hGT rM (by decide), hGT cwB (by decide), hHT, SYMG_M, SYMG_B]; have : Msym c ≤ Asym c := by have hS := lb.2.2.1; unfold Ssym at hS; omega
            have : H ≤ c.gates.length := hH
            omega)
        (by simp (disch := decide) only [Ex.eval, σT, setR_same, hGT rM (by decide), hGT cwB (by decide), hGT rW (by decide), hHT, SYMG_M, SYMG_B, SYMG_W]; omega)
      simpa (disch := decide) only [Ex.eval, σT, setR_same, hGT rW (by decide), hGT cwB (by decide), hGT rM (by decide), hHT, SYMG_W, SYMG_B, SYMG_M] using hn)
    (fun hge => by
      simp (disch := decide) only [Ex.eval, hGT rM (by decide), hGT cwB (by decide), hHT, SYMG_M, SYMG_B] at hge
      have hcond : ¬ (Msym c * H + 1 < Bsym c) := by omega
      simp only [hcond, ↓reduceIte]
      exact (Runs.skip σT p).mono (by simp only [cb]; omega))
  have hT4 := symEmitAddSubEx_spec (w := encodeQuantumCircuit c) B true
    (.add (.reg rG3) (.reg cwB)) (.add (.reg rG3) (.mul (.const 2) (.reg cwB)))
    (.add (.reg rG3) (.mul (.const 3) (.reg cwB)))
    (.add (.add (.reg rG3) (.mul (.const 4) (.reg cwB))) (.mul (.const 2) (.reg cwC)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σT p hcT
    (by simp (disch := decide) only [σT, setR_other, hZ0 symA1 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 symA2 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 symA3 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 symA4 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 cwQ1 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 cwQ2 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 cwQ3 (by decide)])
    (by simp (disch := decide) only [σT, setR_other, hZ0 cwQ4 (by decide)])
    hB1 (by simp [hGT cwB (by decide), SYMG_B]; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σT, setR_same, hGT cwB (by decide), SYMG_B]; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σT, setR_same, hGT cwB (by decide), SYMG_B]; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σT, setR_same, hGT cwB (by decide), SYMG_B]; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σT, setR_same, hGT cwB (by decide), hGT cwC (by decide), SYMG_B, SYMG_C]; omega)
    (by simp (disch := decide) only [Ex.eval, σT, setR_same, hGT cwB (by decide), hGT cwC (by decide), hGT rW (by decide), SYMG_B, SYMG_C, SYMG_W]; omega)
  simp (disch := decide) only [Ex.eval, σT, setR_same, hGT rW (by decide), hGT cwB (by decide), hGT cwC (by decide), SYMG_W, SYMG_B, SYMG_C] at hT4
  have hT5 := notM_spec (w := encodeQuantumCircuit c) B
    (.add (.add (.reg rG3) (.mul (.const 4) (.reg cwB))) (.mul (.const 4) (.reg cwC)))
    (by decide) σT p hcT
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σT, setR_same, hGT cwB (by decide), hGT cwC (by decide), SYMG_B, SYMG_C]; omega)
    (by simp (disch := decide) only [Ex.eval, σT, setR_same, hGT cwB (by decide), hGT cwC (by decide), hGT rW (by decide), SYMG_B, SYMG_C, SYMG_W]; omega)
  simp (disch := decide) only [Ex.eval, σT, setR_same, hGT rW (by decide), hGT cwB (by decide), hGT cwC (by decide), SYMG_W, SYMG_B, SYMG_C] at hT5
  have hT6 := copyM_spec (w := encodeQuantumCircuit c) B
    (.add (.add (.reg rG3) (.mul (.const 3) (.reg cwB))) (.sub (.reg cwB) (.const 1)))
    (.add (.add (.reg rG3) (.mul (.const 4) (.reg cwB))) (.mul (.const 4) (.reg cwC)))
    (by decide) (by decide) σT p hcT
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σT, setR_same, hGT cwB (by decide), SYMG_B]; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σT, setR_same, hGT cwB (by decide), hGT cwC (by decide), SYMG_B, SYMG_C]; omega)
    (by simp (disch := decide) only [Ex.eval, σT, setR_same, hGT cwB (by decide), hGT cwC (by decide), hGT rW (by decide), SYMG_B, SYMG_C, SYMG_W]; omega)
  simp (disch := decide) only [Ex.eval, σT, setR_same, hGT rW (by decide), hGT cwB (by decide), hGT cwC (by decide), SYMG_W, SYMG_B, SYMG_C] at hT6
  have hclT := clear_spec (w := encodeQuantumCircuit c) rG3 σT p
  have hT0 : setR σT rG3 0 = σ0 := by
    rw [setR_setR, setR_of_eq _ _ _ (hZ0 rG3 (by decide))]
  rw [hT0] at hclT
  refine ((hLoopA.seq (hsTail.seq (hT1.seq (hT2.seq (hT3.seq (hT4.seq (hT5.seq (hT6.seq hclT)))))))).mono ?_).out ?_
  · have d500k : cb B (500000 + (Ex.reg symS).cc + 40) (5 + 1) ≤ cb B 501000 6 := cb_c (by decide)
    have d620 := cb_d (B := B) (c := 620) (d := 2) (d' := 6) (by decide)
    have d70k := cb_d (B := B) (c := 70000) (d := 3) (d' := 6) (by decide)
    have d3k := cb_d (B := B) (c := 3000) (d := 2) (d' := 6) (by decide)
    have d6k := cb_d (B := B) (c := 6000) (d := 2) (d' := 6) (by decide)
    have dIf : cb B (Ex.sub (.add (.mul (.reg rM) (.reg symH)) (.const 2)) (.reg cwB)).cc
        (Ex.sub (.add (.mul (.reg rM) (.reg symH)) (.const 2)) (.reg cwB)).dd ≤ cb B 1000 6 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hlin6 : 6 * B + 6 ≤ cb B 12 6 :=
      Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    have hcl6 : 6 * σT rG3 + 2 ≤ cb B 10 6 :=
      Nat.le_trans (cb_lin (B := B) 6 2 (by simp [σT, setR_same]; omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    simp only [cb] at d500k d620 d70k d3k d6k dIf hlin6 hcl6 ⊢; omega
  · simp only [List.nil_append, List.append_nil, Ex.eval, hS0]
    rw [← sym_E_flatMap]
    simp only [symAccBlockNG, E_append, List.append_assoc]
    have hAnsEq : tailBase + 4 * Bsym c + 4 * Csym c = symAnsWire c w bIdx := by
      dsimp only [tailBase, base]; unfold symAnsWire; omega
    rw [hAnsEq]

/-! ### Phase 6: Complete Per-Weight Block & Top-Level Emitter (`symEmitter`) -/

/-- Emit `symWeightBlockNG c w (parseSymOps c.gates)` for `w = σ symW`. -/
def symEmitWeightBlock : Stmt NR :=
  let eInit : Ex NR := .add eWBase (.mul (.mul (.reg symW) (.reg symS)) (.reg cwB))
  let eN1 : Ex NR := .add (.reg rN) (.const 1)
  let eNotOut : Ex NR := .add (.add (.reg cwB) (.mul eN1 eN1)) (.reg rN)
  let eHwW : Ex NR := .add (.add (.reg cwB) (.mul (.reg rN) eN1)) (.reg symW)
  let eAccEnd : Ex NR := .add eWBase (.mul (.add (.reg cwL) (.const 1)) (.reg symSTEP))
  let eSel0 : Ex NR := .add eAccEnd (.mul (.const 2) (.reg symACC))
  let eSel1 : Ex NR := .add eSel0 (.const 1)
  let eAns0 : Ex NR := .sub (.add eAccEnd (.reg symACC)) (.const 1)
  let eAns1 : Ex NR := .sub eSel0 (.const 1)
  .seq (notM eInit)
    (.seq symEmitAllOps
      (.seq (symEmitAccBlock false)
        (.seq (symEmitAccBlock true)
          (.seq (andM eNotOut eAns0 eSel0)
            (.seq (ifE (.sub (.reg rANC) (.reg rOQ))
                    (andM (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC))) eAns1 eSel1)
                    (andM (.const 0) eAns1 eSel1))
              (.seq (andM eHwW eSel0 (.reg cwOUT))
                (.seq (andM eHwW eSel1 (.reg cwOUT))
                  (.seq (clear symT) (clear symH)))))))))

theorem symEmitWeightBlock_spec {n : Nat} (c : QuantumCircuit n) (B w : Nat)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B)
    (hw : w ≤ n) :
    let σ0 := setR (setR (SYMG c) symW w) symWC (n + 1 - w)
    let enc := encodeQuantumCircuit c
    Runs enc symEmitWeightBlock σ0 enc.length σ0 enc.length (cb B 2600000 8)
      (E (Wsym c) (symWeightBlockNG c w (parseSymOps c.gates))) := by
  intro σ0 enc
  have lb := sym_layout_bounds c
  have hord := symLayout_order c
  have hwb := sym_w_bounds c B w 0 hB hw (Nat.zero_le _)
  have hc0 : Clean σ0 := ((SYMG_clean c).setR _ (by decide) _).setR _ (by decide) _
  have hG0 : ∀ r : Rg, r.val ≤ 19 → σ0 r = SYMG c r := fun r hr => by
    simp [σ0, setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ symWC.val)),
      setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ symW.val))]
  have hW0 : σ0 symW = w := by simp (disch := decide) only [σ0, setR_other, setR_same]
  have hInitEq : symTabBase c w 0 + symCellOff c w 0 = wBase c w + w * Ssym c * Bsym c := by
    unfold symTabBase symCellOff; simp
  have hInitLe : wBase c w + w * Ssym c * Bsym c ≤ OUTsym c := by
    have h1 : w * Ssym c < CELLSsym c := by
      have hSpos : 0 < Ssym c := by unfold Ssym; omega
      have : w * Ssym c + Ssym c ≤ Ssym c * Ssym c := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by unfold Ssym Msym; omega)
      unfold CELLSsym; omega
    have h2 : w * Ssym c * Bsym c ≤ TBYTESsym c := by unfold TBYTESsym; exact Nat.mul_le_mul_right _ (Nat.le_of_lt h1)
    have h3 : wBase c w + WSTRIDEsym c ≤ OUTsym c := by
      have : (w + 1) * WSTRIDEsym c ≤ (n + 1) * WSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      unfold wBase OUTsym; omega
    have h4 : TBYTESsym c ≤ WSTRIDEsym c := by
      have h5 : TBYTESsym c ≤ STEPSTRIDEsym c := by unfold STEPSTRIDEsym; omega
      have h6 : STEPSTRIDEsym c ≤ WSTRIDEsym c := by
        unfold WSTRIDEsym
        have : 1 * STEPSTRIDEsym c ≤ (Lsym c + 1) * STEPSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    omega
  have h1 := notM_spec (w := enc) B (.add eWBase (.mul (.mul (.reg symW) (.reg symS)) (.reg cwB)))
    (by decide) σ0 enc.length hc0
    (by have h1' : w * Ssym c ≤ CELLSsym c := by
          unfold CELLSsym; exact Nat.mul_le_mul (by unfold Ssym Msym; omega) (Nat.le_refl _)
        have h2' : w * Ssym c * Bsym c ≤ TBYTESsym c := Nat.mul_le_mul_right _ h1'
        have hWB : wBase c w ≤ OUTsym c := hwb.1
        simp [Ex.AllLe, Ex.eval, hG0 symSIM (by decide), hG0 symWSTR (by decide), hG0 symS (by decide), hG0 cwB (by decide), hW0]
        unfold wBase at hWB hInitLe; omega)
    (by simp [Ex.eval, hG0 symSIM (by decide), hG0 symWSTR (by decide), hG0 symS (by decide), hG0 cwB (by decide), hG0 rW (by decide), hW0]
        unfold wBase at hInitLe; omega)
  simp (disch := decide) only [eWBase, Ex.eval, hG0 symSIM (by decide), hG0 symWSTR (by decide), hG0 symS (by decide), hG0 cwB (by decide), hG0 rW (by decide), hW0, SYMG_W, SYMG_B, SYMG_S, SYMG_SIM, SYMG_WSTR] at h1
  have h1' : Runs enc (notM (.add eWBase (.mul (.mul (.reg symW) (.reg symS)) (.reg cwB))))
      σ0 enc.length σ0 enc.length (cb B 3000 2) (E (Wsym c) (notG (symTabBase c w 0 + symCellOff c w 0))) := by
    rw [hInitEq]; exact h1
  have h2 := symEmitAllOps_spec c B enc.length w (Nat.le_refl _) hB hw
  let ops := parseSymOps c.gates
  let T := ops.length
  let H := SymSubspaceCore.opsHCount ops
  have hT_le : T ≤ Lsym c := SymSubspaceCore.parseSymOps_length_le c.gates
  have hH_le : H ≤ Lsym c := Nat.le_trans (sym_opsHCount_le_length ops) hT_le
  let σ1 := setR (setR σ0 symT T) symH H
  have hc1 : Clean σ1 := (hc0.setR _ (by decide) _).setR _ (by decide) _
  have hG1 : ∀ r : Rg, r.val ≤ 19 → σ1 r = SYMG c r := fun r hr => by
    simp [σ1, setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ symH.val)),
      setR_other _ _ (sym_ne_of_le19 hr (by decide : 20 ≤ symT.val)), hG0 r hr]
  have hW1 : σ1 symW = w := by simp (disch := decide) only [σ1, setR_other, hW0]
  have h3 := symEmitAccBlock_spec c B enc.length w T H false hB hw hT_le hH_le
  have h4 := symEmitAccBlock_spec c B enc.length w T H true hB hw hT_le hH_le
  have hWstrEnd : wBase c w + WSTRIDEsym c ≤ OUTsym c := by
    unfold wBase OUTsym
    have : (w + 1) * WSTRIDEsym c ≤ (n + 1) * WSTRIDEsym c := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; omega
  have hLS : (Lsym c + 1) * STEPSTRIDEsym c ≤ WSTRIDEsym c := by unfold WSTRIDEsym; omega
  have hAns0Eq : wBase c w + (Lsym c + 1) * STEPSTRIDEsym c + ACCSTRIDEsym c - 1 = symAnsWire c w 0 := by
    unfold symAnsWire symAccBase ACCSTRIDEsym; omega
  have hAns1Eq : wBase c w + (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c - 1 = symAnsWire c w 1 := by
    unfold symAnsWire symAccBase ACCSTRIDEsym; omega
  have hNotOutAll : (Ex.add (.add (.reg cwB) (.mul (.add (.reg rN) (.const 1)) (.add (.reg rN) (.const 1)))) (.reg rN)).AllLe σ1 B := by
    have h1' : (n + 1) * (n + 1) ≤ BINBASEsym c := by unfold BINBASEsym notOutWire HWBASEsym; omega
    have h2' : Bsym c + (n + 1) * (n + 1) + n < BINBASEsym c := by unfold BINBASEsym notOutWire HWBASEsym; omega
    simp [Ex.AllLe, Ex.eval, hG1 cwB (by decide), hG1 rN (by decide)]; omega
  have hHwWAll : (Ex.add (.add (.reg cwB) (.mul (.reg rN) (.add (.reg rN) (.const 1)))) (.reg symW)).AllLe σ1 B := by
    have h1' : n * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2' : Bsym c + (n + 1) * (n + 1) + n < BINBASEsym c := by unfold BINBASEsym notOutWire HWBASEsym; omega
    simp [Ex.AllLe, Ex.eval, hG1 cwB (by decide), hG1 rN (by decide), hW1]; omega
  have hAccEndAll : (Ex.add eWBase (.mul (.add (.reg cwL) (.const 1)) (.reg symSTEP))).AllLe σ1 B := by
    have hWB : wBase c w ≤ OUTsym c := hwb.1
    have hWstrDef : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl
    have hWBaseDef : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl
    have hLdef : Lsym c = c.gates.length := rfl
    simp [Ex.AllLe, Ex.eval, hG1 symSIM (by decide), hG1 symWSTR (by decide), hG1 cwL (by decide), hG1 symSTEP (by decide), hW1, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP]
    omega
  have hSel0All : (Ex.add (.add eWBase (.mul (.add (.reg cwL) (.const 1)) (.reg symSTEP))) (.mul (.const 2) (.reg symACC))).AllLe σ1 B := by
    refine ⟨by simp [Ex.eval, hG1 symSIM (by decide), hG1 symWSTR (by decide), hG1 cwL (by decide), hG1 symSTEP (by decide), hG1 symACC (by decide), hW1, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP, SYMG_ACC]
               have hWstrDef : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl; have hWBaseDef : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl; omega,
      hAccEndAll,
      ⟨by simp [Ex.eval, hG1 symACC (by decide), SYMG_ACC]; have hWstrDef : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl; omega,
       by simp [Ex.AllLe]; omega,
       by simp [Ex.AllLe, hG1 symACC (by decide), SYMG_ACC]; omega⟩⟩
  have hAns0All : (Ex.sub (.add (.add eWBase (.mul (.add (.reg cwL) (.const 1)) (.reg symSTEP))) (.reg symACC)) (.const 1)).AllLe σ1 B := by
    refine ⟨⟨by simp [Ex.eval, hG1 symSIM (by decide), hG1 symWSTR (by decide), hG1 cwL (by decide), hG1 symSTEP (by decide), hG1 symACC (by decide), hW1, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP, SYMG_ACC]
                have hWstrDef : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl; have hWBaseDef : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl; omega,
      hAccEndAll,
      by simp [Ex.AllLe, hG1 symACC (by decide), SYMG_ACC]; omega⟩,
      by simp [Ex.AllLe]; omega⟩
  have hAns1All : (Ex.sub (.add (.add eWBase (.mul (.add (.reg cwL) (.const 1)) (.reg symSTEP))) (.mul (.const 2) (.reg symACC))) (.const 1)).AllLe σ1 B :=
    ⟨hSel0All, by simp [Ex.AllLe]; omega⟩
  have hSel1All : (Ex.add (.add (.add eWBase (.mul (.add (.reg cwL) (.const 1)) (.reg symSTEP))) (.mul (.const 2) (.reg symACC))) (.const 1)).AllLe σ1 B :=
    ⟨by simp [Ex.eval, hG1 symSIM (by decide), hG1 symWSTR (by decide), hG1 cwL (by decide), hG1 symSTEP (by decide), hG1 symACC (by decide), hW1, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP, SYMG_ACC]
        have hWstrDef : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl; have hWBaseDef : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl; omega,
     hSel0All,
     by simp [Ex.AllLe]; omega⟩
  have h5 := andM_spec (w := enc) B _ _ _ (by decide) (by decide) (by decide) σ1 enc.length hc1
    hNotOutAll hAns0All hSel0All
    (by simp [Ex.eval, hG1 cwB (by decide), hG1 rN (by decide), hG1 rW (by decide), hG1 symSIM (by decide), hG1 symWSTR (by decide), hG1 cwL (by decide), hG1 symSTEP (by decide), hG1 symACC (by decide), hW1]
        have : Bsym c + (n + 1) * (n + 1) + n < BINBASEsym c := by unfold BINBASEsym notOutWire HWBASEsym; omega
        have hWstrDef : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl; have hWBaseDef : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl; omega)
  have h5' := h5.out (show E (σ1 rW) (andG _ _ _) = E (Wsym c) (andG (notOutWire c) (symAnsWire c w 0) (symSelWire c w 0)) by
    simp only [Ex.eval, hG1 cwB (by decide), hG1 rN (by decide), hG1 rW (by decide), hG1 symSIM (by decide), hG1 symWSTR (by decide), hG1 cwL (by decide), hG1 symSTEP (by decide), hG1 symACC (by decide), hW1, SYMG_W, SYMG_B, SYMG_N, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP, SYMG_ACC]
    have e1 : Bsym c + (n + 1) * (n + 1) + n = notOutWire c := rfl
    have e2 : SIMBASEsym c + w * WSTRIDEsym c + (Lsym c + 1) * STEPSTRIDEsym c + ACCSTRIDEsym c - 1 = symAnsWire c w 0 := hAns0Eq
    have e3 : SIMBASEsym c + w * WSTRIDEsym c + (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c = symSelWire c w 0 := by unfold symSelWire wBase; omega
    rw [e1, e2, e3])
  have h6 := ifE_spec (w := enc) B (.sub (.reg rANC) (.reg rOQ))
    (andM (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC))) _ _)
    (andM (.const 0) _ _) σ1 σ1 enc.length enc.length (cb B 6000 2)
    (E (Wsym c) (andG (outBitWire c) (symAnsWire c w 1) (symSelWire c w 1)))
    (hc1 rCF (by decide)) (fun r hr => hc1 r (sym_tmps_sub_scratch r hr))
    (by decide) (by decide) (by simp [Ex.AllLe, hG1 rANC (by decide), hG1 rOQ (by decide)]; have := c.output.isLt; omega)
    (fun hge => by
      simp [Ex.eval, hG1 rANC (by decide), hG1 rOQ (by decide)] at hge
      have hnc : ¬ c.output.val < c.ancillas := by omega
      have ha := andM_spec (w := enc) B (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC))) _ _
        (by decide) (by decide) (by decide) σ1 enc.length hc1
        (by simp [Ex.AllLe, Ex.eval, hG1 cwA (by decide), hG1 rOQ (by decide), hG1 rANC (by decide)]; have := c.output.isLt; omega)
        hAns1All hSel1All
        (by simp [Ex.eval, hG1 cwA (by decide), hG1 rOQ (by decide), hG1 rANC (by decide), hG1 rW (by decide), hG1 symSIM (by decide), hG1 symWSTR (by decide), hG1 cwL (by decide), hG1 symSTEP (by decide), hG1 symACC (by decide), hW1]
            have := c.output.isLt; have hWstrDef : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl; have hWBaseDef : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl; omega)
      refine ha.out ?_
      simp only [Ex.eval, hG1 cwA (by decide), hG1 rOQ (by decide), hG1 rANC (by decide), hG1 rW (by decide), hG1 symSIM (by decide), hG1 symWSTR (by decide), hG1 cwL (by decide), hG1 symSTEP (by decide), hG1 symACC (by decide), hW1, SYMG_W, SYMG_A, SYMG_OQ, SYMG_ANC, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP, SYMG_ACC]
      have e1 : Asym c + (c.output.val - c.ancillas) = outBitWire c := by unfold outBitWire; simp [hnc]
      have e2 : SIMBASEsym c + w * WSTRIDEsym c + (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c - 1 = symAnsWire c w 1 := hAns1Eq
      have e3 : SIMBASEsym c + w * WSTRIDEsym c + (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 1 = symSelWire c w 1 := rfl
      rw [e1, e2, e3])
    (fun hlt => by
      simp [Ex.eval, hG1 rANC (by decide), hG1 rOQ (by decide)] at hlt
      have hlt' : c.output.val < c.ancillas := by omega
      have ha := andM_spec (w := enc) B (.const 0) _ _ (by decide) (by decide) (by decide) σ1 enc.length hc1
        (by simp [Ex.AllLe]) hAns1All hSel1All
        (by simp [Ex.eval, hG1 rW (by decide), hG1 symSIM (by decide), hG1 symWSTR (by decide), hG1 cwL (by decide), hG1 symSTEP (by decide), hG1 symACC (by decide), hW1]
            have hWstrDef : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl; have hWBaseDef : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl; omega)
      refine ha.out ?_
      simp only [Ex.eval, hG1 rW (by decide), hG1 symSIM (by decide), hG1 symWSTR (by decide), hG1 cwL (by decide), hG1 symSTEP (by decide), hG1 symACC (by decide), hW1, SYMG_W, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP, SYMG_ACC]
      have e1 : 0 = outBitWire c := by unfold outBitWire; simp [hlt']
      have e2 : SIMBASEsym c + w * WSTRIDEsym c + (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c - 1 = symAnsWire c w 1 := hAns1Eq
      have e3 : SIMBASEsym c + w * WSTRIDEsym c + (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 1 = symSelWire c w 1 := rfl
      rw [e1, e2, e3])
  have h7 := andM_spec (w := enc) B _ _ (.reg cwOUT) (by decide) (by decide) (by decide) σ1 enc.length hc1
    hHwWAll hSel0All (by simp [Ex.AllLe, hG1 cwOUT (by decide)]; omega)
    (by simp [Ex.eval, hG1 cwB (by decide), hG1 rN (by decide), hG1 cwOUT (by decide), hG1 rW (by decide), hG1 symSIM (by decide), hG1 symWSTR (by decide), hG1 cwL (by decide), hG1 symSTEP (by decide), hG1 symACC (by decide), hW1]
        have : n * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
        have : Bsym c + (n + 1) * (n + 1) + n < BINBASEsym c := by unfold BINBASEsym notOutWire HWBASEsym; omega
        have hWstrDef : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl; have hWBaseDef : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl; omega)
  have h7' := h7.out (show E (σ1 rW) (andG _ _ _) = E (Wsym c) (andG (hwWire c n w) (symSelWire c w 0) (OUTsym c)) by
    simp only [Ex.eval, hG1 cwB (by decide), hG1 rN (by decide), hG1 cwOUT (by decide), hG1 rW (by decide), hG1 symSIM (by decide), hG1 symWSTR (by decide), hG1 cwL (by decide), hG1 symSTEP (by decide), hG1 symACC (by decide), hW1, SYMG_W, SYMG_B, SYMG_N, SYMG_OUT, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP, SYMG_ACC]
    have e1 : Bsym c + n * (n + 1) + w = hwWire c n w := rfl
    have e2 : SIMBASEsym c + w * WSTRIDEsym c + (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c = symSelWire c w 0 := by unfold symSelWire wBase; omega
    rw [e1, e2])
  have h8 := andM_spec (w := enc) B _ _ (.reg cwOUT) (by decide) (by decide) (by decide) σ1 enc.length hc1
    hHwWAll hSel1All (by simp [Ex.AllLe, hG1 cwOUT (by decide)]; omega)
    (by simp [Ex.eval, hG1 cwB (by decide), hG1 rN (by decide), hG1 cwOUT (by decide), hG1 rW (by decide), hG1 symSIM (by decide), hG1 symWSTR (by decide), hG1 cwL (by decide), hG1 symSTEP (by decide), hG1 symACC (by decide), hW1]
        have : n * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
        have : Bsym c + (n + 1) * (n + 1) + n < BINBASEsym c := by unfold BINBASEsym notOutWire HWBASEsym; omega
        have hWstrDef : WSTRIDEsym c = (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 2 := rfl; have hWBaseDef : wBase c w = SIMBASEsym c + w * WSTRIDEsym c := rfl; omega)
  have h8' := h8.out (show E (σ1 rW) (andG _ _ _) = E (Wsym c) (andG (hwWire c n w) (symSelWire c w 1) (OUTsym c)) by
    simp only [Ex.eval, hG1 cwB (by decide), hG1 rN (by decide), hG1 cwOUT (by decide), hG1 rW (by decide), hG1 symSIM (by decide), hG1 symWSTR (by decide), hG1 cwL (by decide), hG1 symSTEP (by decide), hG1 symACC (by decide), hW1, SYMG_W, SYMG_B, SYMG_N, SYMG_OUT, SYMG_SIM, SYMG_WSTR, SYMG_L, SYMG_STEP, SYMG_ACC]
    have e1 : Bsym c + n * (n + 1) + w = hwWire c n w := rfl
    have e2 : SIMBASEsym c + w * WSTRIDEsym c + (Lsym c + 1) * STEPSTRIDEsym c + 2 * ACCSTRIDEsym c + 1 = symSelWire c w 1 := rfl
    rw [e1, e2])
  have hclT := clear_spec (w := enc) symT σ1 enc.length
  let σ2 := setR σ1 symT 0
  have hclH := clear_spec (w := enc) symH σ2 enc.length
  have hFin : setR σ2 symH 0 = σ0 := by
    funext r
    by_cases r1 : r = symH; · subst r1; simp (disch := decide) only [σ0, setR_same, setR_other]; exact (SYMG_hi c _ (by decide)).symm
    by_cases r2 : r = symT; · subst r2; simp (disch := decide) only [σ2, σ0, setR_other, setR_same]; exact (SYMG_hi c _ (by decide)).symm
    simp [σ2, σ1, setR_other _ _ r1, setR_other _ _ r2]
  rw [hFin] at hclH
  refine ((h1'.seq (h2.seq (h3.seq (h4.seq (h5'.seq (h6.seq (h7'.seq (h8'.seq (hclT.seq hclH))))))))).mono ?_).out ?_
  · have d3k := cb_d (B := B) (c := 3000) (d := 2) (d' := 8) (by decide)
    have d6k := cb_d (B := B) (c := 6000) (d := 2) (d' := 8) (by decide)
    have d600k := cb_d (B := B) (c := 800000) (d := 6) (d' := 8) (by decide)
    have dIf : cb B (Ex.sub (.reg rANC) (.reg rOQ)).cc (Ex.sub (.reg rANC) (.reg rOQ)).dd ≤ cb B 1000 8 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hlin8 : 6 * B + 6 ≤ cb B 12 8 :=
      Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    have cT : 6 * σ1 symT + 2 ≤ cb B 10 8 :=
      Nat.le_trans (cb_lin (B := B) 6 2 (by simp (disch := decide) only [σ1, setR_other, setR_same]; unfold Lsym at hT_le; omega))
        (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    have cH : 6 * σ2 symH + 2 ≤ cb B 10 8 :=
      Nat.le_trans (cb_lin (B := B) 6 2 (by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; unfold Lsym at hH_le; omega))
        (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    simp only [cb] at d3k d6k d600k dIf hlin8 cT cH ⊢; omega
  · simp only [List.append_nil, symWeightBlockNG, E_append, List.append_assoc]; rfl

/-- **The full P-uniform register-machine emitter for `compileSymSubspace`.** -/
def symEmitter : Stmt NR :=
  .seq .rewind
    (.seq symSetup
      (.seq symHeader
        (.seq symEmitHW
          (.seq symEmitPascal
            (loopE symW symWC (.add (.reg rN) (.const 1)) symEmitWeightBlock)))))

/-- **FULL EMITTER SPECIFICATION.** `symEmitter` computes
    `encodeClassicalCircuit (compileSymSubspace c)` from `encodeQuantumCircuit c`
    in `O(B^9)` register-machine steps. -/
theorem symEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 500 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w symEmitter (init0 n) w.length (SYMG c) w.length (cb B 3000000 9)
      (encodeClassicalCircuit (compileSymSubspace c)) := by
  intro w
  have hB100 : 100 * (n + c.ancillas + Asym c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B := by omega
  have s0 := Runs.rewind (w := w) (init0 n) w.length
  have s1 := symSetup_spec c B hB100
  have s2 := symHeader_spec c B w.length hB100
  have s3 := symEmitHW_spec c B w.length hB100
  have s4 := symEmitPascal_spec c B w.length hB100
  have s5 := loopE_spec (w := w) B symW symWC (by decide) (by decide) (by decide)
    (.add (.reg rN) (.const 1)) (by decide) symEmitWeightBlock (SYMG c) w.length (SYMG_clean c)
    (SYMG_hi c symW (by decide)) (SYMG_hi c symWC (by decide))
    (by simp [Ex.AllLe, Ex.eval, SYMG_N]; omega) 2600000 8 (by decide)
    (fun wt => E (Wsym c) (symWeightBlockNG c wt (parseSymOps c.gates)))
    (fun wt hwt => by
      simp only [Ex.eval, SYMG_N] at hwt ⊢
      exact symEmitWeightBlock_spec c B wt hB (by omega))
  refine ((s0.seq (s1.seq (s2.seq (s3.seq (s4.seq s5))))).mono ?_).out ?_
  · have d0 : w.length + 2 ≤ cb B 3 9 :=
      Nat.le_trans (by simpa using cb_lin (B := B) 1 2 (show w.length ≤ B by simp only [w]; omega)) (cb_d (d := 1) (d' := 9) (by decide))
    have d1 := cb_d (B := B) (c := 25000) (d := 3) (d' := 9) (by decide)
    have d2 := cb_d (B := B) (c := 4000) (d := 2) (d' := 9) (by decide)
    have d3 := cb_d (B := B) (c := 60000) (d := 4) (d' := 9) (by decide)
    have d4 := cb_d (B := B) (c := 100000) (d := 5) (d' := 9) (by decide)
    have d5 : cb B (2600000 + ((Ex.reg rN).add (Ex.const 1)).cc + 40) (8 + 1) ≤ cb B 2601000 9 := cb_c (by decide)
    simp only [cb] at d0 d1 d2 d3 d4 d5 ⊢; omega
  · show [] ++ ([] ++ (encodeHeader (Asym c) (OUTsym c) ++ (E (Wsym c) (hwStageNG c) ++
        (E (Wsym c) (pascalStageNG c) ++
          (List.range (n + 1)).flatMap (fun wt => E (Wsym c) (symWeightBlockNG c wt (parseSymOps c.gates))))))) =
        encodeHeader (Asym c) (OUTsym c) ++ E (Wsym c) (compileSymSubspaceNG c)
    rw [← sym_E_flatMap]
    simp only [compileSymSubspaceNG, E_append, List.nil_append, List.append_assoc]; rfl

end SymEmitter

/-! ## 4. Top-Level P-Uniformity & `UniformP` Inclusion -/

/-- Family-level predicate asserting that every circuit `f n` in the quantum family
    is a valid canonical permutation-invariant (Dicke-subspace) circuit. -/
def IsSymSubspaceFamily (f : QuantumFamily) : Prop :=
  ∀ n, SymSubspaceCore.IsSymSubspaceCircuit (f n)

private theorem PolyBounded.pow9 {f : Nat → Nat} (hf : PolyBounded f) :
    PolyBounded (fun n => f n ^ 9) := by
  have h4 := CliffordUniform.PolyBounded.pow4 hf
  have h8 := PolyBounded.mul h4 h4
  have h9 := PolyBounded.mul h8 hf
  exact PolyBounded.mono (fun n => by
    show f n ^ 9 ≤ f n ^ 4 * f n ^ 4 * f n
    have : f n ^ 9 = f n ^ 4 * f n ^ 4 * f n := by
      rw [← Nat.pow_add, show 4 + 4 = 8 from rfl, ← Nat.pow_succ]
    rw [this]; exact Nat.le_refl _) h9

/-- **PROVED.** `compileSymSubspace` preserves P-uniformity on every polynomial-size
    quantum circuit family. -/
theorem compileSymSubspace_pUniform (f : QuantumFamily) (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformClassical (fun n => compileSymSubspace (f n)) := by
  have hSize := compileSymSubspace_size_poly f hAnc hGates
  have hAsym : PolyBounded (fun n => Asym (f n)) := hSize.1
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  let Bf : Nat → Nat := fun n =>
    500 * (n + (f n).ancillas + Asym (f n) + (f n).gates.length + Lb n + 100)
  have hBf : PolyBounded Bf :=
    PolyBounded.scale 500
      (PolyBounded.add
        (PolyBounded.add
          (PolyBounded.add
            (PolyBounded.add (PolyBounded.add ⟨1, 1, fun _ => by simp⟩ hAnc) hAsym) hGates)
          hLb)
        (PolyBounded.const 100))
  have hBf1 : PolyBounded (fun n => Bf n + 1) := PolyBounded.add hBf (PolyBounded.const 1)
  have hcost : PolyBounded (fun n => RM.cb (Bf n) 3000000 9) :=
    PolyBounded.mono (fun n => Nat.le_refl _) (PolyBounded.scale 3000000 (PolyBounded.pow9 hBf1))
  unfold PUniformClassical
  refine RM.polyTime_compose hU symEmitter
    (fun n => encodeClassicalCircuit (compileSymSubspace (f n))) _ hcost ?_
  intro n
  obtain ⟨cost, hle, hexec⟩ :=
    symEmitter_spec (f n) (Bf n) (by have := hlen n; dsimp only [Bf]; omega)
  exact ⟨SYMG (f n), _, cost, hle, hexec⟩

/-- **PROVED (unconditional).** Every language decided by a P-uniform polynomial-size
    permutation-invariant (Dicke-subspace) quantum circuit family belongs to `UniformP`. -/
theorem symSubspace_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSym : IsSymSubspaceFamily f) :
    UniformP L := by
  have hSize := compileSymSubspace_size_poly f hAnc hGates
  refine ⟨fun n => compileSymSubspace (f n),
    compileSymSubspace_pUniform f hU hAnc hGates,
    hSize.1, hSize.2, ?_⟩
  intro x
  have hcorr := compileSymSubspace_correct (f x.length) (Bits.ofList x)
  obtain ⟨ops, hgates, hvalid⟩ := hSym x.length
  have hparse : SymSubspaceCore.parseSymOps (f x.length).gates = ops := by
    rw [hgates, SymSubspaceCore.parseSymOps_opsGates ops hvalid]
  constructor
  · intro hL
    rw [hcorr, hparse]
    exact SymSubspaceCore.symSubspaceSimAccept_of_accepts (f x.length) ops hgates (Bits.ofList x) ((hDec x).1 hL)
  · intro ha
    apply Classical.byContradiction
    intro hn
    have hf := SymSubspaceCore.symSubspaceSimAccept_false_of_rejects (f x.length) ops hgates (Bits.ofList x) ((hDec x).2 hn)
    rw [hcorr, hparse, hf] at ha; cases ha

/-- **PROVED (composed with `normalizeConeTableau`).** Every language decided by a P-uniform
    polynomial-size quantum circuit family whose `normalizeConeTableau` normal form is a
    permutation-invariant (Dicke-subspace) circuit family belongs to `UniformP`. -/
theorem normalizeConeTableau_symSubspace_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSym : IsSymSubspaceFamily (fun n => normalizeConeTableau (f n))) :
    UniformP L := by
  refine symSubspace_in_uniformP
    (TableauToffoliUniform.normalizeConeTableau_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => TableauToffoliCore.normalizeConeTableau_gates_le (f n)) hGates)
    (TableauToffoliCore.normalizeConeTableau_decides hDec)
    hSym


/-! ## 5. Strict Triple-Separation Witness (`symSubspaceWitnessFamily`)

We construct an explicit polynomial-size canonical permutation-invariant (Dicke-subspace)
circuit family `symSubspaceWitnessFamily` on `m = n + 3` qubits (with 3 ancillas, output
qubit `0`) consisting of the 5-op sequence `[symAllH, symAllCCZ, symAllCCZ, symAllH, symAllX]`,
and prove:
1. It is a valid canonical `SymSubspace` family (`IsSymSubspaceFamily`), accepted verbatim by
   `parseSymOps` and `parseSymOpsOpt`, and decides the all-accept language `symWitnessLang`
   with probability 1.
2. It escapes **`StabRank`**: `¬ LogStabSplit` (every wire has an even Hadamard count so
   `safeSplitWires = []`, while `toffoliCount ≥ 2`) AND exponential adaptive stabilizer-rank
   decomposition (`2 ^ (n + 1) ≤ (stabRankDecomp (symSubspaceWitnessFamily n)).length`).
3. It escapes **`Cutwidth`**: `¬ LogCutwidth`, with linear cutwidth
   (`n + 3 ≤ cutwidth (symSubspaceWitnessFamily n)`).
4. It escapes **`Matchgate`**: `¬ IsMatchgateFamily` (in fact
   `∀ n, ¬ MatchgateCore.IsMatchgateCircuit (symSubspaceWitnessFamily n)` and
   `MatchgateCore.opsGates (MatchgateCore.parseMatchgate _) ≠ _`).
-/

/-- Canonical 5-op permutation-invariant sequence on `m = n + 3` qubits:
    `H^{⊗ m} · CCZ_{all} · CCZ_{all} · H^{⊗ m} · X^{⊗ m}`. -/
def symWitnessOps (n : Nat) : List (SymOp (n + 3)) :=
  [.symAllH, .symAllCCZ, .symAllCCZ, .symAllH, .symAllX]

/-- All-accept language decided with probability 1 by `symSubspaceWitnessFamily`. -/
def symWitnessLang : Language := fun _ => True

/-- Explicit polynomial-size canonical permutation-invariant (Dicke-subspace) witness family. -/
def symSubspaceWitnessFamily (n : Nat) : QuantumCircuit n :=
  { ancillas := 3
    gates := SymSubspaceCore.opsGates (symWitnessOps n)
    output := ⟨0, by omega⟩ }

theorem symWitnessOps_valid (n : Nat) : ValidSymOps (n + 3) (symWitnessOps n) := by
  intro op hop
  simp only [symWitnessOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl <;> simp [ValidSymOp]

/-- `symSubspaceWitnessFamily` is a canonical permutation-invariant (Dicke-subspace) family,
    accepted verbatim by `parseSymOps` and `parseSymOpsOpt`. -/
theorem symSubspaceWitnessFamily_in_symSubspace :
    IsSymSubspaceFamily symSubspaceWitnessFamily ∧
    (∀ n, SymSubspaceCore.parseSymOps (symSubspaceWitnessFamily n).gates = symWitnessOps n) ∧
    (∀ n, SymSubspaceCore.parseSymOpsOpt (symSubspaceWitnessFamily n).gates = some (symWitnessOps n)) := by
  refine ⟨fun n => ⟨symWitnessOps n, rfl, symWitnessOps_valid n⟩, ?_, ?_⟩
  · intro n
    exact SymSubspaceCore.parseSymOps_opsGates (symWitnessOps n) (symWitnessOps_valid n)
  · intro n
    exact SymSubspaceCore.parseSymOpsOpt_opsGates (symWitnessOps n) (symWitnessOps_valid n)

/-- Exact gate-length formula and polynomial-size bounds for `symSubspaceWitnessFamily`. -/
theorem symSubspaceWitnessFamily_gates_length (n : Nat) :
    (symSubspaceWitnessFamily n).gates.length =
      3 * (n + 3) + 6 * choose3 (n + 3) := by
  simp only [symSubspaceWitnessFamily, symWitnessOps, SymSubspaceCore.opsGates,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    SymOp.gates_length, SymOp.gateCount]
  omega

theorem symSubspaceWitnessFamily_poly :
    PolyBounded (fun n => (symSubspaceWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (symSubspaceWitnessFamily n).gates.length) := by
  refine ⟨PolyBounded.const 3, ?_⟩
  have h1 : PolyBounded (fun n => n + 3) :=
    PolyBounded.add ⟨1, 1, fun _ => by simp⟩ (PolyBounded.const 3)
  have h2 := PolyBounded.mul h1 h1
  have h3 := PolyBounded.mul h2 h1
  have hbound : PolyBounded (fun n => 3 * (n + 3) + 6 * ((n + 3) * (n + 3) * (n + 3))) :=
    PolyBounded.add (PolyBounded.scale 3 h1) (PolyBounded.scale 6 h3)
  refine PolyBounded.mono (fun n => ?_) hbound
  rw [symSubspaceWitnessFamily_gates_length]
  have hc3 : choose3 (n + 3) ≤ (n + 3) * (n + 3) * (n + 3) := by
    have hle : ∀ k, choose3 k ≤ k * k * k := by
      intro k
      induction k with
      | zero => simp [choose3]
      | succ k ih =>
        have hc2 : choose2 k ≤ k * k := by
          clear ih
          induction k with
          | zero => simp [choose2]
          | succ j ih2 =>
            simp only [choose2]
            have : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by
              rw [Nat.succ_mul, Nat.mul_succ]; omega
            omega
        simp only [choose3]
        have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
          rw [Nat.succ_mul, Nat.mul_succ]; omega
        have hstep : (k + 1) * (k + 1) * (k + 1) = k * k * k + 3 * (k * k) + 3 * k + 1 := by
          rw [hsq, Nat.mul_succ, Nat.add_mul, Nat.add_mul, Nat.one_mul]
          have : 2 * k * k = 2 * (k * k) := Nat.mul_assoc 2 k k
          omega
        omega
    exact hle (n + 3)
  omega

/-! ### 5.1 Deterministic Acceptance (`DecidesQuantum`) -/

private theorem bits_set_set_comm {m : Nat} (bs : Bits m) {i j : Fin m} (hne : i ≠ j)
    (v1 v2 : Bool) : (bs.set i v1).set j v2 = (bs.set j v2).set i v1 := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons b rest ih =>
    cases i with
    | mk ii hi =>
      cases j with
      | mk jj hj =>
        cases ii with
        | zero =>
          cases jj with
          | zero => exact absurd rfl hne
          | succ _ => rfl
        | succ ii' =>
          cases jj with
          | zero => rfl
          | succ jj' =>
            simp only [Bits.set]
            congr 1
            exact ih (fun h => hne (by cases h; rfl))

private theorem applyQGate_h_comm {m : Nat} (i j : Fin m) (hne : i ≠ j) (st : QState m) :
    (applyQGate (.h i) (applyQGate (.h j) st)).amp =
      (applyQGate (.h j) (applyQGate (.h i) st)).amp := by
  funext bs
  simp only [applyQGate, Bits.get_set_ne _ hne, Bits.get_set_ne _ hne.symm,
    bits_set_set_comm _ hne]
  cases bs.get i <;> cases bs.get j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem applyQGate_h_twice {m : Nat} (i : Fin m) (st : QState m) :
    (applyQGate (.h i) (applyQGate (.h i) st)).amp = fun bs => 2 * st.amp bs := by
  funext bs
  simp only [applyQGate, Bits.get_set_same, Bits.set_set_same]
  cases h : bs.get i
  · have hset : bs.set i false = bs := by rw [← h, Bits.set_get]
    simp only [Bool.false_eq_true, ↓reduceIte, hset]; omega
  · have hset : bs.set i true = bs := by rw [← h, Bits.set_get]
    simp only [Bool.false_eq_true, ↓reduceIte, hset]; omega

private theorem evalQGates_amp_congr {m : Nat} (gs : List (QGate m)) (s1 s2 : QState m)
    (h : s1.amp = s2.amp) : (evalQGates gs s1).amp = (evalQGates gs s2).amp := by
  induction gs generalizing s1 s2 with
  | nil => exact h
  | cons g r ih =>
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    apply ih
    cases g with
    | x t => funext bs; simp [applyQGate, h]
    | cnot c t _ => funext bs; simp [applyQGate, h]
    | toffoli c1 c2 t _ _ => funext bs; simp [applyQGate, h]
    | h t => funext bs; simp [applyQGate, h]

private theorem evalQGates_h_comm_list {m : Nat} (i : Fin m) (l : List (Fin m)) (hni : i ∉ l)
    (st : QState m) :
    (evalQGates (l.map QGate.h) (applyQGate (.h i) st)).amp =
      (applyQGate (.h i) (evalQGates (l.map QGate.h) st)).amp := by
  induction l generalizing st with
  | nil => rfl
  | cons j r ih =>
    have hne : i ≠ j := fun heq => hni (heq ▸ List.mem_cons_self ..)
    have hnr : i ∉ r := fun hm => hni (List.mem_cons_of_mem _ hm)
    have h1 := evalQGates_amp_congr (r.map QGate.h)
      (applyQGate (.h j) (applyQGate (.h i) st))
      (applyQGate (.h i) (applyQGate (.h j) st))
      (applyQGate_h_comm j i hne.symm st)
    change (evalQGates (r.map QGate.h) (applyQGate (.h j) (applyQGate (.h i) st))).amp =
      (applyQGate (.h i) (evalQGates (r.map QGate.h) (applyQGate (.h j) st))).amp
    rw [h1]
    exact ih hnr (applyQGate (.h j) st)

private theorem evalQGates_scale_amp {m : Nat} (gs : List (QGate m)) (k : Int) (st : QState m) :
    (evalQGates gs { amp := fun bs => k * st.amp bs, hadamards := st.hadamards }).amp =
      fun bs => k * (evalQGates gs st).amp bs := by
  induction gs generalizing st with
  | nil => rfl
  | cons g r ih =>
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    have h1 : applyQGate g { amp := fun bs => k * st.amp bs, hadamards := st.hadamards } =
        { amp := fun bs => k * (applyQGate g st).amp bs, hadamards := (applyQGate g st).hadamards } := by
      cases g with
      | x t => rfl
      | cnot ctrl t _ =>
        simp only [applyQGate, QState.mk.injEq, and_true]
        funext bs; cases bs.get ctrl <;> rfl
      | toffoli c1 c2 t _ _ =>
        simp only [applyQGate, QState.mk.injEq, and_true]
        funext bs; cases bs.get c1 && bs.get c2 <;> rfl
      | h t =>
        simp only [applyQGate, QState.mk.injEq, and_true]
        funext bs; cases bs.get t <;> simp [Int.mul_add, Int.mul_sub]
    rw [h1]; exact ih (applyQGate g st)

private theorem evalQGates_h_list_twice {m : Nat} (l : List (Fin m)) (hl : l.Nodup)
    (st : QState m) :
    (evalQGates (l.map QGate.h) (evalQGates (l.map QGate.h) st)).amp =
      fun bs => ((2 ^ l.length : Nat) : Int) * st.amp bs := by
  induction l generalizing st with
  | nil =>
    funext bs; simp [evalQGates]
  | cons i r ih =>
    have ⟨hni, hnr⟩ := List.nodup_cons.mp hl
    have hstep1 : evalQGates ((i :: r).map QGate.h) st =
        evalQGates (r.map QGate.h) (applyQGate (.h i) st) := rfl
    rw [hstep1]
    have hstep2 : evalQGates ((i :: r).map QGate.h) (evalQGates (r.map QGate.h) (applyQGate (.h i) st)) =
        evalQGates (r.map QGate.h) (applyQGate (.h i) (evalQGates (r.map QGate.h) (applyQGate (.h i) st))) := rfl
    rw [hstep2]
    have hcomm := (evalQGates_h_comm_list i r hni (applyQGate (.h i) st)).symm
    rw [evalQGates_amp_congr (r.map QGate.h) _ _ hcomm]
    have h2 : (applyQGate (.h i) (applyQGate (.h i) st)).amp =
        ({ amp := fun bs => (2 : Int) * st.amp bs, hadamards := st.hadamards } : QState m).amp :=
      applyQGate_h_twice i st
    rw [evalQGates_amp_congr (r.map QGate.h) _ _ (evalQGates_amp_congr (r.map QGate.h) _ _ h2)]
    rw [ih hnr]
    funext bs
    have hpow : ((2 ^ (i :: r).length : Nat) : Int) = ((2 ^ r.length : Nat) : Int) * (2 : Int) := by
      simp only [List.length_cons, Nat.pow_succ, Int.natCast_mul]; rfl
    rw [hpow, Int.mul_assoc]

private theorem signInt_mul_self (k : Nat) : signInt k * signInt k = 1 := by
  unfold signInt; split <;> decide

private theorem flipAll_flipAll {m : Nat} (bs : Bits m) : flipAll (flipAll bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [flipAll, ih]

private theorem evalQGates_symWitness (n : Nat) (x : Bits n) :
    let m := n + 3
    let s := x.padZeros 3
    (runQuantum (symSubspaceWitnessFamily n) x).amp =
      fun bs => ((2 ^ (2 * choose3 m + m) : Nat) : Int) * (basisState (flipAll s)).amp bs := by
  intro m s
  have hgates : (symSubspaceWitnessFamily n).gates =
      (SymOp.gates (m := m) .symAllH) ++
      (SymOp.gates (m := m) .symAllCCZ) ++
      (SymOp.gates (m := m) .symAllCCZ) ++
      (SymOp.gates (m := m) .symAllH) ++
      (SymOp.gates (m := m) .symAllX) := by
    simp [symSubspaceWitnessFamily, symWitnessOps, SymSubspaceCore.opsGates, List.append_assoc]
  change (evalQGates (m := m) (SymSubspaceCore.opsGates (symWitnessOps n)) (basisState s)).amp = _
  have hgates' : SymSubspaceCore.opsGates (symWitnessOps n) =
      (SymOp.gates (m := m) .symAllH) ++
      (SymOp.gates (m := m) .symAllCCZ) ++
      (SymOp.gates (m := m) .symAllCCZ) ++
      (SymOp.gates (m := m) .symAllH) ++
      (SymOp.gates (m := m) .symAllX) := hgates
  rw [hgates', SymSubspaceCore.evalQGates_append, SymSubspaceCore.evalQGates_append,
    SymSubspaceCore.evalQGates_append, SymSubspaceCore.evalQGates_append]
  let st0 := basisState s
  let st1 := evalQGates (SymOp.gates (m := m) .symAllH) st0
  let st2 := evalQGates (SymOp.gates (m := m) .symAllCCZ) st1
  let st3 := evalQGates (SymOp.gates (m := m) .symAllCCZ) st2
  let st4 := evalQGates (SymOp.gates (m := m) .symAllH) st3
  have h3_amp : st3.amp = fun bs => ((2 ^ (2 * choose3 m) : Nat) : Int) * st1.amp bs := by
    funext bs
    change (evalQGates (SymOp.gates .symAllCCZ) st2).amp bs = _
    rw [evalQGates_symAllCCZ]
    change _ = _
    have h2bs : st2.amp bs = ((2 ^ choose3 m : Nat) : Int) * signInt (choose3 (hammingWeight bs)) * st1.amp bs :=
      evalQGates_symAllCCZ st1 bs
    rw [h2bs]
    have hsign := signInt_mul_self (choose3 (hammingWeight bs))
    have hpow : ((2 ^ (2 * choose3 m) : Nat) : Int) = ((2 ^ choose3 m : Nat) : Int) * ((2 ^ choose3 m : Nat) : Int) := by
      rw [show 2 * choose3 m = choose3 m + choose3 m by omega, Nat.pow_add]; push_cast; rfl
    calc ((2 ^ choose3 m : Nat) : Int) * signInt (choose3 (hammingWeight bs)) *
          (((2 ^ choose3 m : Nat) : Int) * signInt (choose3 (hammingWeight bs)) * st1.amp bs)
        = (((2 ^ choose3 m : Nat) : Int) * ((2 ^ choose3 m : Nat) : Int)) *
          (signInt (choose3 (hammingWeight bs)) * signInt (choose3 (hammingWeight bs))) * st1.amp bs := by ac_rfl
      _ = ((2 ^ (2 * choose3 m) : Nat) : Int) * st1.amp bs := by rw [hpow, hsign, Int.mul_one]
  have h4_amp : st4.amp = fun bs => ((2 ^ (2 * choose3 m + m) : Nat) : Int) * st0.amp bs := by
    have h4a : st4.amp =
        (evalQGates (SymOp.gates (m := m) .symAllH)
          { amp := fun bs => ((2 ^ (2 * choose3 m) : Nat) : Int) * st1.amp bs, hadamards := st1.hadamards }).amp :=
      evalQGates_amp_congr _ st3 _ h3_amp
    rw [h4a, evalQGates_scale_amp]
    have hHH : (evalQGates (SymOp.gates (m := m) .symAllH) st1).amp =
        fun bs => ((2 ^ m : Nat) : Int) * st0.amp bs := by
      have h := evalQGates_h_list_twice (List.finRange m) (List.nodup_finRange m) st0
      rw [List.length_finRange] at h
      exact h
    rw [hHH]
    funext bs
    have hpow : ((2 ^ (2 * choose3 m + m) : Nat) : Int) =
        ((2 ^ (2 * choose3 m) : Nat) : Int) * ((2 ^ m : Nat) : Int) := by
      rw [Nat.pow_add]; push_cast; rfl
    rw [hpow, Int.mul_assoc]
  funext bs
  rw [evalQGates_symAllX]
  rw [congrFun h4_amp (flipAll bs)]
  have hba : st0.amp (flipAll bs) = (basisState (flipAll s)).amp bs := by
    simp only [st0, basisState]
    have hiff : flipAll bs = s ↔ bs = flipAll s := by
      constructor
      · intro h; rw [← h, flipAll_flipAll]
      · intro h; rw [h, flipAll_flipAll]
    by_cases h : bs = flipAll s
    · simp [h, flipAll_flipAll]
    · have h' : flipAll bs ≠ s := fun heq => h (hiff.mp heq)
      simp [h, h']
  rw [hba]

private theorem evalQGates_symWitness_hadamards (n : Nat) (x : Bits n) :
    (runQuantum (symSubspaceWitnessFamily n) x).hadamards =
      4 * choose3 (n + 3) + 2 * (n + 3) := by
  rw [hadamards_runQuantum]
  change hCount (SymSubspaceCore.opsGates (symWitnessOps n)) = _
  rw [SymSubspaceCore.hCount_opsGates]
  simp only [symWitnessOps, opsScaleExp, SymSubspaceCore.opsHCount, SymOp.scaleExp]
  omega

private theorem get_flipAll {m : Nat} (bs : Bits m) (i : Fin m) :
    (flipAll bs).get i = !(bs.get i) := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons b rest ih =>
    cases i with
    | mk idx h =>
      cases idx with
      | zero => rfl
      | succ k => exact ih ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- `symSubspaceWitnessFamily` decides `symWitnessLang` with probability 1. -/
theorem symSubspaceWitnessFamily_decides :
    DecidesQuantum symSubspaceWitnessFamily symWitnessLang := by
  intro x
  constructor
  · intro _
    unfold accepts
    let n := x.length
    let m := n + 3
    let s := (Bits.ofList x).padZeros 3
    let st : QState m := runQuantum (symSubspaceWitnessFamily n) (Bits.ofList x)
    have hamp := evalQGates_symWitness n (Bits.ofList x)
    have hhad := evalQGates_symWitness_hadamards n (Bits.ofList x)
    have hout : (flipAll s).get ⟨0, by omega⟩ = true := by
      have hs0 : s.get ⟨0, by omega⟩ = false := rfl
      rw [get_flipAll, hs0]; rfl
    have hacc_eq : acceptWeight st ⟨0, by omega⟩ = 2 ^ (4 * choose3 m + 2 * m) := by
      unfold acceptWeight
      have hfun : (fun bs : Bits m => if bs.get ⟨0, by omega⟩ then (st.amp bs).natAbs ^ 2 else 0) =
          (fun bs : Bits m => if bs = flipAll s then 2 ^ (4 * choose3 m + 2 * m) else 0) := by
        funext bs
        rw [congrFun hamp bs]
        by_cases heq : bs = flipAll s
        · subst heq
          dsimp only [s, m] at hout ⊢
          simp only [hout, basisState, ↓reduceIte, Int.mul_one, Int.natAbs_natCast]
          rw [← Nat.pow_mul, show (2 * choose3 (n + 3) + (n + 3)) * 2 = 4 * choose3 (n + 3) + 2 * (n + 3) by omega]
        · dsimp only [s, m] at heq ⊢
          simp only [basisState, heq, ↓reduceIte, Int.mul_zero, Int.natAbs_zero]
          split <;> rfl
      rw [hfun, sumOver_ite_eq]
    change 3 * acceptWeight st ⟨0, by omega⟩ ≥ 2 * 2 ^ st.hadamards
    dsimp only [m] at hacc_eq
    rw [hacc_eq, hhad]
    have hpos : 0 < 2 ^ (4 * choose3 (n + 3) + 2 * (n + 3)) := Nat.pow_pos (by omega)
    omega
  · intro h; exact absurd trivial h

/-! ### 5.2 Escapes `StabRank`: `¬ LogStabSplit` & Exponential `stabRankDecomp` -/

private theorem hCountOn_append {m : Nat} (w : Fin m) (g1 g2 : List (QGate m)) :
    hCountOn w (g1 ++ g2) = hCountOn w g1 + hCountOn w g2 := by
  induction g1 with
  | nil => simp [hCountOn]
  | cons g r ih => cases g <;> simp [hCountOn, ih] <;> omega

private theorem hCountOn_allH {m : Nat} (w : Fin m) :
    hCountOn w (SymOp.gates .symAllH) = 1 := by
  have h : ∀ l : List (Fin m), l.Nodup → w ∈ l → hCountOn w (l.map QGate.h) = 1 := by
    intro l hnd hmem
    have hzero : ∀ l' : List (Fin m), w ∉ l' → hCountOn w (l'.map QGate.h) = 0 := by
      intro l' hnm
      induction l' with
      | nil => rfl
      | cons a r ih =>
        have hne : a ≠ w := fun heq => hnm (heq ▸ List.mem_cons_self ..)
        simp [hCountOn, hne, ih (fun h => hnm (List.mem_cons_of_mem _ h))]
    induction l with
    | nil => cases hmem
    | cons a r ih =>
      have ⟨hna, hnr⟩ := List.nodup_cons.mp hnd
      by_cases haw : a = w
      · subst haw; simp [hCountOn, hzero r hna]
      · simp [hCountOn, haw, ih hnr ((List.mem_cons.mp hmem).resolve_left (Ne.symm haw))]
  exact h (List.finRange m) (List.nodup_finRange m) (List.mem_finRange w)

private theorem hCountOn_allX {m : Nat} (w : Fin m) :
    hCountOn w (SymOp.gates .symAllX) = 0 := by
  suffices ∀ l : List (Fin m), hCountOn w (l.map QGate.x) = 0 from this (List.finRange m)
  intro l; induction l with
  | nil => rfl
  | cons _ _ ih => simp [hCountOn, ih]

private theorem hCountOn_allCCZ_even {m : Nat} (w : Fin m) :
    hCountOn w (SymOp.gates .symAllCCZ) % 2 = 0 := by
  suffices ∀ (l : List (Fin m × Fin m × Fin m))
      (f : {t // t ∈ l} → List (QGate m)),
      (∀ x, hCountOn w (f x) % 2 = 0) →
      hCountOn w (l.attach.flatMap f) % 2 = 0 by
    refine this (orderedTriples (List.finRange m)) _ (fun ⟨t, ht⟩ => ?_)
    simp only [hCountOn]
    split <;> omega
  intro l f hf
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.attach_cons, List.flatMap_cons, hCountOn_append, List.flatMap_map]
    have h1 := hf ⟨a, List.mem_cons_self ..⟩
    have h2 := ih (fun x => f ⟨x.val, List.mem_cons_of_mem a x.property⟩)
      (fun x => hf ⟨x.val, List.mem_cons_of_mem a x.property⟩)
    omega

/-- Every wire in `symSubspaceWitnessFamily n` has an even Hadamard count, so
    `safeSplitWires (symSubspaceWitnessFamily n) = []`. -/
theorem symSubspaceWitnessFamily_safeSplitWires (n : Nat) :
    safeSplitWires (symSubspaceWitnessFamily n) = [] := by
  unfold safeSplitWires
  apply List.filter_eq_nil_iff.mpr
  intro w _ hboth
  have hs := ((Bool.and_eq_true _ _).mp hboth).1
  unfold isSafeSplitWire at hs
  have h1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hs).1).2
  have hgates : (symSubspaceWitnessFamily n).gates =
      SymOp.gates (m := n + 3) .symAllH ++
      SymOp.gates (m := n + 3) .symAllCCZ ++
      SymOp.gates (m := n + 3) .symAllCCZ ++
      SymOp.gates (m := n + 3) .symAllH ++
      SymOp.gates (m := n + 3) .symAllX := by
    simp [symSubspaceWitnessFamily, symWitnessOps, SymSubspaceCore.opsGates, List.append_assoc]
  let w' : Fin (n + 3) := w
  change hCountOn w' (SymSubspaceCore.opsGates (symWitnessOps n)) = 1 at h1
  have hgates' : SymSubspaceCore.opsGates (symWitnessOps n) =
      SymOp.gates (m := n + 3) .symAllH ++
      SymOp.gates (m := n + 3) .symAllCCZ ++
      SymOp.gates (m := n + 3) .symAllCCZ ++
      SymOp.gates (m := n + 3) .symAllH ++
      SymOp.gates (m := n + 3) .symAllX := hgates
  rw [hgates', hCountOn_append, hCountOn_append, hCountOn_append, hCountOn_append,
    hCountOn_allH, hCountOn_allX] at h1
  have he := hCountOn_allCCZ_even (m := n + 3) w'
  omega

private theorem toffoliCount_append {m : Nat} (g1 g2 : List (QGate m)) :
    toffoliCount (g1 ++ g2) = toffoliCount g1 + toffoliCount g2 := by
  induction g1 with
  | nil => simp [toffoliCount]
  | cons g r ih => cases g <;> simp [toffoliCount, ih] <;> omega

private theorem toffoliCount_allCCZ (m : Nat) :
    toffoliCount (SymOp.gates (m := m) .symAllCCZ) = choose3 m := by
  have h : ∀ (l : List (Fin m × Fin m × Fin m)) (hl : ∀ t ∈ l, t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2),
      toffoliCount (l.attach.flatMap fun ⟨t, ht⟩ =>
        have hne := hl t ht
        [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, QGate.h t.2.2]) = l.length := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a r ih =>
      simp only [List.attach_cons, List.flatMap_cons, toffoliCount_append, List.length_cons,
        List.flatMap_map]
      have h1 : toffoliCount [.h a.2.2, .toffoli a.1 a.2.1 a.2.2 (hl a (List.mem_cons_self ..)).1 (hl a (List.mem_cons_self ..)).2, .h a.2.2] = 1 := rfl
      rw [h1, ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))]
      omega
  have := h (orderedTriples (List.finRange m)) (fun t ht => orderedTriples_mem_ne (List.nodup_finRange m) ht)
  rw [orderedTriples_length, List.length_finRange] at this
  exact this

/-- `symSubspaceWitnessFamily` escapes `LogStabSplit`. -/
theorem symSubspaceWitnessFamily_not_logStabSplit :
    ¬ LogStabSplit symSubspaceWitnessFamily := by
  intro h
  have hb := h.2 0 (symSubspaceWitnessFamily 0) (by
    rw [symSubspaceWitnessFamily_safeSplitWires]
    simp [condBranches, condGatesBranches])
  have hgates : (symSubspaceWitnessFamily 0).gates =
      SymOp.gates (m := 3) .symAllH ++
      SymOp.gates (m := 3) .symAllCCZ ++
      SymOp.gates (m := 3) .symAllCCZ ++
      SymOp.gates (m := 3) .symAllH ++
      SymOp.gates (m := 3) .symAllX := by
    simp [symSubspaceWitnessFamily, symWitnessOps, SymSubspaceCore.opsGates, List.append_assoc]
  change toffoliCount (SymSubspaceCore.opsGates (symWitnessOps 0)) = 0 at hb
  have hgates' : SymSubspaceCore.opsGates (symWitnessOps 0) =
      SymOp.gates (m := 3) .symAllH ++
      SymOp.gates (m := 3) .symAllCCZ ++
      SymOp.gates (m := 3) .symAllCCZ ++
      SymOp.gates (m := 3) .symAllH ++
      SymOp.gates (m := 3) .symAllX := hgates
  rw [hgates', toffoliCount_append, toffoliCount_append, toffoliCount_append, toffoliCount_append,
    toffoliCount_allCCZ] at hb
  have hc3 : choose3 (0 + 3) = 1 := by decide
  omega

-- Exponential adaptive stabilizer-rank decomposition lower bound:
-- 2 ^ (n + 1) ≤ (stabRankDecomp (symSubspaceWitnessFamily n)).length.
private theorem sym_stepBranch_length_ge_one {m : Nat} (g : QGate m) (br : StabBranch m) :
    1 ≤ (StabRankCore.stepBranch g br).length := by
  cases g with
  | x _ | cnot _ _ _ | h _ => simp [StabRankCore.stepBranch]
  | toffoli a b _ _ _ =>
    simp only [StabRankCore.stepBranch]
    cases br.zKnown a with
    | none =>
      cases br.zKnown b with
      | none => simp
      | some vb => cases vb <;> simp
    | some va =>
      cases va with
      | false => simp
      | true =>
        cases br.zKnown b with
        | none => simp
        | some vb => cases vb <;> simp

private theorem sym_stabRankLoop_append {m : Nat} (g1 g2 : List (QGate m))
    (bs : List (StabBranch m)) :
    stabRankLoop (g1 ++ g2) bs = stabRankLoop g2 (stabRankLoop g1 bs) := by
  induction g1 generalizing bs with
  | nil => rfl
  | cons g r ih => exact ih _

private theorem sym_stabRankLoop_length_ge {m : Nat} (gs : List (QGate m))
    (bs : List (StabBranch m)) :
    bs.length ≤ (stabRankLoop gs bs).length := by
  induction gs generalizing bs with
  | nil => exact Nat.le_refl _
  | cons g r ih =>
    refine Nat.le_trans ?_ (ih _)
    clear ih r
    induction bs with
    | nil => exact Nat.le_refl 0
    | cons br rest ihr =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := sym_stepBranch_length_ge_one g br
      omega

private theorem sym_cczTriple_preserves_none {m : Nat} (a b c : Fin m)
    (h1 : a ≠ c) (h2 : b ≠ c) (w : Fin m) (hwa : w ≠ a)
    (bs : List (StabBranch m))
    (hnone : ∀ br ∈ bs, br.zKnown w = none) :
    ∀ br' ∈ stabRankLoop [.h c, .toffoli a b c h1 h2, .h c] bs, br'.zKnown w = none := by
  intro br' hbr'
  simp only [stabRankLoop] at hbr'
  obtain ⟨br2, hbr2, h3⟩ := List.mem_flatMap.mp hbr'
  obtain ⟨br1, hbr1, h2m⟩ := List.mem_flatMap.mp hbr2
  obtain ⟨br0, hbr0, h1m⟩ := List.mem_flatMap.mp hbr1
  simp only [StabRankCore.stepBranch, List.mem_singleton] at h1m h3
  subst h1m; subst h3
  by_cases hwc : w = c
  · subst hwc; simp [updateZKnown]
  · have hbr0w : br0.zKnown w = none := hnone br0 hbr0
    have hbr1w : (updateZKnown (.h c) br0.zKnown) w = none := by
      simp [updateZKnown, hwc, hbr0w]
    simp only [updateZKnown, hwc, ↓reduceIte]
    simp only [StabRankCore.stepBranch] at h2m
    cases hza : (updateZKnown (.h c) br0.zKnown) a with
    | some va =>
      cases va with
      | false =>
        simp only [hza, List.mem_singleton] at h2m; subst h2m; exact hbr1w
      | true =>
        cases hzb : (updateZKnown (.h c) br0.zKnown) b with
        | some vb =>
          cases vb with
          | false => simp only [hza, hzb, List.mem_singleton] at h2m; subst h2m; exact hbr1w
          | true =>
            simp only [hza, hzb, List.mem_singleton] at h2m; subst h2m
            dsimp only; simp only [updateZKnown, hwc, ↓reduceIte]; exact hbr0w
        | none =>
          simp only [hza, hzb, List.mem_singleton] at h2m; subst h2m
          dsimp only; simp only [updateZKnown, hwc, ↓reduceIte]; exact hbr0w
    | none =>
      cases hzb : (updateZKnown (.h c) br0.zKnown) b with
      | some vb =>
        cases vb with
        | false => simp only [hza, hzb, List.mem_singleton] at h2m; subst h2m; exact hbr1w
        | true =>
          simp only [hza, hzb, List.mem_singleton] at h2m; subst h2m
          dsimp only; simp only [updateZKnown, hwc, ↓reduceIte]; exact hbr0w
      | none =>
        simp only [hza, hzb, List.mem_cons, List.not_mem_nil, or_false] at h2m
        rcases h2m with rfl | rfl
        · dsimp only; simp only [setZKnown, hwa, ↓reduceIte]; exact hbr1w
        · dsimp only; simp only [updateZKnown, setZKnown, hwc, hwa, ↓reduceIte]; exact hbr0w

private theorem sym_cczTriple_doubles {m : Nat} (a b c : Fin m)
    (h1 : a ≠ c) (h2 : b ≠ c) (bs : List (StabBranch m))
    (ha : ∀ br ∈ bs, br.zKnown a = none)
    (hb : ∀ br ∈ bs, br.zKnown b = none) :
    2 * bs.length ≤ (stabRankLoop [.h c, .toffoli a b c h1 h2, .h c] bs).length := by
  simp only [stabRankLoop]
  have hmap1 : ∀ l : List (StabBranch m),
      (l.flatMap (StabRankCore.stepBranch (.h c))).length = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp [StabRankCore.stepBranch, ih]
  rw [hmap1]
  have hstep2 : ∀ l : List (StabBranch m),
      (∀ br ∈ l, br.zKnown a = none) → (∀ br ∈ l, br.zKnown b = none) →
      2 * l.length ≤ (l.flatMap (StabRankCore.stepBranch (.toffoli a b c h1 h2))).length := by
    intro l hla hlb
    induction l with
    | nil => simp
    | cons br r ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hbr_a := hla br (List.mem_cons_self ..)
      have hbr_b := hlb br (List.mem_cons_self ..)
      have hlen : (StabRankCore.stepBranch (.toffoli a b c h1 h2) br).length = 2 := by
        simp [StabRankCore.stepBranch, hbr_a, hbr_b]
      have ihr := ih (fun x hx => hla x (List.mem_cons_of_mem _ hx))
                     (fun x hx => hlb x (List.mem_cons_of_mem _ hx))
      omega
  have ha1 : ∀ br ∈ bs.flatMap (StabRankCore.stepBranch (.h c)), br.zKnown a = none := by
    intro br hbr
    obtain ⟨br0, hbr0, hm⟩ := List.mem_flatMap.mp hbr
    simp only [StabRankCore.stepBranch, List.mem_singleton] at hm; subst hm
    simp [updateZKnown, h1, ha br0 hbr0]
  have hb1 : ∀ br ∈ bs.flatMap (StabRankCore.stepBranch (.h c)), br.zKnown b = none := by
    intro br hbr
    obtain ⟨br0, hbr0, hm⟩ := List.mem_flatMap.mp hbr
    simp only [StabRankCore.stepBranch, List.mem_singleton] at hm; subst hm
    simp [updateZKnown, h2, hb br0 hbr0]
  have h2len := hstep2 _ ha1 hb1
  rw [hmap1] at h2len
  exact h2len

private theorem sym_stabRankLoop_allH_none {m : Nat} (l : List (Fin m))
    (bs : List (StabBranch m)) :
    ∀ br ∈ stabRankLoop (l.map QGate.h) bs, ∀ w ∈ l, br.zKnown w = none := by
  induction l generalizing bs with
  | nil => intro _ _ _ hw; cases hw
  | cons a r ih =>
    intro br hbr w hw
    simp only [List.map_cons, stabRankLoop] at hbr
    rcases List.mem_cons.mp hw with rfl | hwr
    · -- After .h a, zKnown a = none; subsequent .h x only keeps or sets none!
      have hpres : ∀ (l' : List (Fin m)) (bs' : List (StabBranch m)),
          (∀ br0 ∈ bs', br0.zKnown w = none) →
          ∀ br1 ∈ stabRankLoop (l'.map QGate.h) bs', br1.zKnown w = none := by
        intro l'
        induction l' with
        | nil => intro bs' h0 br1 h1; exact h0 br1 h1
        | cons x rx ihr =>
          intro bs' h0 br1 h1
          simp only [List.map_cons, stabRankLoop] at h1
          refine ihr _ (fun br2 h2 => ?_) br1 h1
          obtain ⟨br0, hbr0, hm⟩ := List.mem_flatMap.mp h2
          simp only [StabRankCore.stepBranch, List.mem_singleton] at hm; subst hm
          by_cases hwx : w = x
          · subst hwx; simp [updateZKnown]
          · simp [updateZKnown, hwx, h0 br0 hbr0]
      refine hpres r _ (fun br0 h0 => ?_) br hbr
      obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h0
      simp only [StabRankCore.stepBranch, List.mem_singleton] at hm; subst hm
      simp [updateZKnown]
    · exact ih _ br hbr w hwr

private theorem sym_stabRankLoop_cczList_double {m : Nat} (l : List (Fin m)) (hl : l.Nodup)
    (bs : List (StabBranch m))
    (hnone : ∀ br ∈ bs, ∀ w ∈ l, br.zKnown w = none) :
    2 ^ (l.length - 2) * bs.length ≤
      (stabRankLoop
        ((orderedTriples l).attach.flatMap fun ⟨t, ht⟩ =>
          have hne := orderedTriples_mem_ne hl ht
          [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, QGate.h t.2.2])
        bs).length := by
  induction l generalizing bs with
  | nil => simp [orderedTriples, stabRankLoop]
  | cons a rest ih =>
    have ⟨hna, hnr⟩ := List.nodup_cons.mp hl
    cases rest with
    | nil => simp [orderedTriples]; exact Nat.le_refl _
    | cons b rest2 =>
      have ⟨hnb, hnr2⟩ := List.nodup_cons.mp hnr
      cases rest2 with
      | nil => simp [orderedTriples, orderedPairs]; exact Nat.le_refl _
      | cons c rest3 =>
        -- Split orderedTriples (a :: b :: c :: rest3) into:
        --   (a, b, c) :: pairs_tail ++ orderedTriples (b :: c :: rest3)
        have htri : orderedTriples (a :: b :: c :: rest3) =
            (a, b, c) :: ((rest3.map (fun d => (a, b, d))) ++
              (orderedPairs (c :: rest3)).map (fun p => (a, p.1, p.2))) ++
              orderedTriples (b :: c :: rest3) := by
          simp [orderedTriples, orderedPairs, List.map_append, List.append_assoc]
        -- Helper to rewrite attach.flatMap over an append
        have hflat_split :
            ((orderedTriples (a :: b :: c :: rest3)).attach.flatMap fun ⟨t, ht⟩ =>
              have hne := orderedTriples_mem_ne hl ht
              [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, QGate.h t.2.2]) =
            [QGate.h c, QGate.toffoli a b c
              (fun h => hna (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)))
              (fun h => hnb (h ▸ List.mem_cons_self ..)), QGate.h c] ++
            (((rest3.map (fun d => (a, b, d))) ++
              (orderedPairs (c :: rest3)).map (fun p => (a, p.1, p.2))).attach.flatMap fun ⟨t, ht⟩ =>
              have ht' : t ∈ orderedTriples (a :: b :: c :: rest3) := by
                rw [htri]; exact List.mem_append_left _ (List.mem_cons_of_mem _ ht)
              have hne := orderedTriples_mem_ne hl ht'
              [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, QGate.h t.2.2]) ++
            ((orderedTriples (b :: c :: rest3)).attach.flatMap fun ⟨t, ht⟩ =>
              have hne := orderedTriples_mem_ne hnr ht
              [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, QGate.h t.2.2]) := by
          have hgen : ∀ (l1 l2 : List (Fin m × Fin m × Fin m))
              (h1 : ∀ t ∈ l1, t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
              (h2 : ∀ t ∈ l2, t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2),
              ((l1 ++ l2).attach.flatMap fun ⟨t, ht⟩ =>
                have hne : t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 :=
                  match List.mem_append.mp ht with
                  | .inl h => h1 t h
                  | .inr h => h2 t h
                [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, QGate.h t.2.2]) =
              (l1.attach.flatMap fun ⟨t, ht⟩ =>
                have hne := h1 t ht
                [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, QGate.h t.2.2]) ++
              (l2.attach.flatMap fun ⟨t, ht⟩ =>
                have hne := h2 t ht
                [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, QGate.h t.2.2]) := by
            intro l1 l2 h1 h2
            induction l1 with
            | nil => simp
            | cons x r1 ihr1 =>
              simp only [List.cons_append, List.attach_cons, List.flatMap_cons, List.flatMap_map,
                List.append_assoc]
              have hsub := ihr1 (fun t ht => h1 t (List.mem_cons_of_mem _ ht))
              simpa [List.append_assoc] using congrArg ([QGate.h x.2.2, QGate.toffoli x.1 x.2.1 x.2.2
                (h1 x (List.mem_cons_self ..)).1 (h1 x (List.mem_cons_self ..)).2, QGate.h x.2.2] ++ ·) hsub
          have habc : a ≠ c ∧ b ≠ c :=
            ⟨fun h => hna (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)),
             fun h => hnb (h ▸ List.mem_cons_self ..)⟩
          have hmid_ne : ∀ t ∈ (rest3.map (fun d => (a, b, d))) ++
              (orderedPairs (c :: rest3)).map (fun p => (a, p.1, p.2)),
              t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := fun t ht =>
            orderedTriples_mem_ne hl (by rw [htri]; exact List.mem_append_left _ (List.mem_cons_of_mem _ ht))
          have hhead_ne : ∀ t ∈ (a, b, c) :: ((rest3.map (fun d => (a, b, d))) ++
              (orderedPairs (c :: rest3)).map (fun p => (a, p.1, p.2))),
              t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := fun t ht =>
            match List.mem_cons.mp ht with
            | .inl heq => heq ▸ habc
            | .inr hm => hmid_ne t hm
          have htail_ne : ∀ t ∈ orderedTriples (b :: c :: rest3),
              t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := fun t ht => orderedTriples_mem_ne hnr ht
          have heq1 : ((orderedTriples (a :: b :: c :: rest3)).attach.flatMap fun ⟨t, ht⟩ =>
              have hne := orderedTriples_mem_ne hl ht
              [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, QGate.h t.2.2]) =
              ((((a, b, c) :: ((rest3.map (fun d => (a, b, d))) ++
                (orderedPairs (c :: rest3)).map (fun p => (a, p.1, p.2)))) ++
                orderedTriples (b :: c :: rest3)).attach.flatMap fun ⟨t, ht⟩ =>
                have hne : t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 :=
                  match List.mem_append.mp ht with
                  | .inl h => hhead_ne t h
                  | .inr h => htail_ne t h
                [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, QGate.h t.2.2]) := by
            have hcongr : ∀ (L1 L2 : List (Fin m × Fin m × Fin m)) (hL : L1 = L2)
                (p1 : ∀ t ∈ L1, t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
                (p2 : ∀ t ∈ L2, t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2),
                (L1.attach.flatMap fun ⟨t, ht⟩ =>
                  have hne := p1 t ht
                  [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, QGate.h t.2.2]) =
                (L2.attach.flatMap fun ⟨t, ht⟩ =>
                  have hne := p2 t ht
                  [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, QGate.h t.2.2]) := by
              intro L1 L2 hL p1 p2; subst hL; rfl
            exact hcongr _ _ htri
              (fun t ht => orderedTriples_mem_ne hl ht)
              (fun t ht => match List.mem_append.mp ht with
                | .inl h => hhead_ne t h
                | .inr h => htail_ne t h)
          rw [heq1, hgen _ _ hhead_ne htail_ne]
          simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map, List.append_assoc]
        rw [hflat_split, sym_stabRankLoop_append, sym_stabRankLoop_append]
        -- Step 1: (a, b, c) doubles bs.length and preserves zKnown w = none for all w ∈ b :: c :: rest3
        let bs1 := stabRankLoop [.h c, .toffoli a b c
          (fun h => hna (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (fun h => hnb (h ▸ List.mem_cons_self ..)), .h c] bs
        have hlen1 : 2 * bs.length ≤ bs1.length :=
          sym_cczTriple_doubles a b c _ _ bs
            (fun br hbr => hnone br hbr a (List.mem_cons_self ..))
            (fun br hbr => hnone br hbr b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have hnone1 : ∀ br ∈ bs1, ∀ w ∈ b :: c :: rest3, br.zKnown w = none := fun br hbr w hw =>
          sym_cczTriple_preserves_none a b c _ _ w (fun h => hna (h ▸ hw)) bs
            (fun br0 hbr0 => hnone br0 hbr0 w (List.mem_cons_of_mem _ hw)) br hbr
        -- Step 2: middle triples all have first component = a, so they preserve zKnown w = none for w ∈ b :: c :: rest3
        let midTriples := (rest3.map (fun d => (a, b, d))) ++
          (orderedPairs (c :: rest3)).map (fun p => (a, p.1, p.2))
        let midGates := midTriples.attach.flatMap fun ⟨t, ht⟩ =>
          have ht' : t ∈ orderedTriples (a :: b :: c :: rest3) := by
            rw [htri]; exact List.mem_append_left _ (List.mem_cons_of_mem _ ht)
          have hne := orderedTriples_mem_ne hl ht'
          [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, QGate.h t.2.2]
        let bs2 := stabRankLoop midGates bs1
        have hlen2 : bs1.length ≤ bs2.length := sym_stabRankLoop_length_ge midGates bs1
        have hmid_first : ∀ t ∈ midTriples, t.1 = a := by
          intro t ht
          rcases List.mem_append.mp ht with h1 | h2
          · obtain ⟨d, _, rfl⟩ := List.mem_map.mp h1; rfl
          · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h2; rfl
        have hnone2 : ∀ br ∈ bs2, ∀ w ∈ b :: c :: rest3, br.zKnown w = none := by
          have hloop : ∀ (ts : List (Fin m × Fin m × Fin m))
              (hfirst : ∀ t ∈ ts, t.1 = a)
              (hne_all : ∀ t ∈ ts, t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
              (bs0 : List (StabBranch m)),
              (∀ br ∈ bs0, ∀ w ∈ b :: c :: rest3, br.zKnown w = none) →
              ∀ br ∈ stabRankLoop (ts.attach.flatMap fun ⟨t, ht⟩ =>
                have hne := hne_all t ht
                [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 hne.1 hne.2, QGate.h t.2.2]) bs0,
                ∀ w ∈ b :: c :: rest3, br.zKnown w = none := by
            intro ts
            induction ts with
            | nil => intro _ _ bs0 h0 br hbr w hw; exact h0 br hbr w hw
            | cons t tr iht =>
              intro hfirst hne_all bs0 h0 br hbr w hw
              simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map, sym_stabRankLoop_append] at hbr
              refine iht (fun x hx => hfirst x (List.mem_cons_of_mem _ hx))
                (fun x hx => hne_all x (List.mem_cons_of_mem _ hx)) _ (fun br' hbr' w' hw' => ?_) br hbr w hw
              have hta : t.1 = a := hfirst t (List.mem_cons_self ..)
              have hwa : w' ≠ t.1 := by rw [hta]; exact fun h => hna (h ▸ hw')
              exact sym_cczTriple_preserves_none t.1 t.2.1 t.2.2 _ _ w' hwa bs0
                (fun br0 hbr0 => h0 br0 hbr0 w' hw') br' hbr'
          exact hloop midTriples hmid_first
            (fun t ht => orderedTriples_mem_ne hl (by rw [htri]; exact List.mem_append_left _ (List.mem_cons_of_mem _ ht)))
            bs1 hnone1
        -- Step 3: apply IH on b :: c :: rest3
        have h3 := ih hnr bs2 hnone2
        have hpow : 2 ^ ((a :: b :: c :: rest3).length - 2) = 2 ^ ((b :: c :: rest3).length - 2) * 2 := by
          simp only [List.length_cons]
          rw [show rest3.length + 1 + 1 + 1 - 2 = (rest3.length + 1 + 1 - 2) + 1 by omega, Nat.pow_succ]
        rw [hpow, Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hlen1 hlen2)) h3

/-- Exponential adaptive stabilizer-rank lower bound for `symSubspaceWitnessFamily`:
    `2 ^ (n + 1) ≤ (stabRankDecomp (symSubspaceWitnessFamily n)).length`. -/
theorem symSubspaceWitnessFamily_stabRank_ge (n : Nat) :
    2 ^ (n + 1) ≤ (stabRankDecomp (symSubspaceWitnessFamily n)).length := by
  unfold stabRankDecomp
  have hgates : (symSubspaceWitnessFamily n).gates =
      SymOp.gates (m := n + 3) .symAllH ++
      SymOp.gates (m := n + 3) .symAllCCZ ++
      (SymOp.gates (m := n + 3) .symAllCCZ ++
       SymOp.gates (m := n + 3) .symAllH ++
       SymOp.gates (m := n + 3) .symAllX) := by
    simp [symSubspaceWitnessFamily, symWitnessOps, SymSubspaceCore.opsGates, List.append_assoc]
  change 2 ^ (n + 1) ≤ (stabRankLoop (SymSubspaceCore.opsGates (symWitnessOps n))
    [{ steps := [], zKnown := initZKnown (m := n + 3) 3 }]).length
  have hgates' : SymSubspaceCore.opsGates (symWitnessOps n) =
      SymOp.gates (m := n + 3) .symAllH ++
      SymOp.gates (m := n + 3) .symAllCCZ ++
      (SymOp.gates (m := n + 3) .symAllCCZ ++
       SymOp.gates (m := n + 3) .symAllH ++
       SymOp.gates (m := n + 3) .symAllX) := hgates
  rw [hgates', sym_stabRankLoop_append]
  refine Nat.le_trans ?_ (sym_stabRankLoop_length_ge _ _)
  rw [sym_stabRankLoop_append]
  let bs0 : List (StabBranch (n + 3)) := [{ steps := [], zKnown := initZKnown 3 }]
  let bs1 := stabRankLoop (SymOp.gates (m := n + 3) .symAllH) bs0
  have hlen1 : 1 ≤ bs1.length := sym_stabRankLoop_length_ge _ bs0
  have hnone1 : ∀ br ∈ bs1, ∀ w ∈ List.finRange (n + 3), br.zKnown w = none :=
    sym_stabRankLoop_allH_none (List.finRange (n + 3)) bs0
  have h2 := sym_stabRankLoop_cczList_double (List.finRange (n + 3)) (List.nodup_finRange (n + 3)) bs1 hnone1
  rw [List.length_finRange, show n + 3 - 2 = n + 1 by omega] at h2
  have hmul : 2 ^ (n + 1) ≤ 2 ^ (n + 1) * bs1.length := Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.le_trans hmul h2

/-! ### 5.3 Escapes `Cutwidth`: Linear Cutwidth `≥ n + 3` & `¬ LogCutwidth` -/

private theorem gatesTouch_append {m : Nat} (w : Fin m) (g1 g2 : List (QGate m)) :
    CutwidthCore.gatesTouch w (g1 ++ g2) =
      (CutwidthCore.gatesTouch w g1 || CutwidthCore.gatesTouch w g2) := by
  simp [CutwidthCore.gatesTouch, List.any_append]

private theorem gatesTouch_allH {m : Nat} (w : Fin m) :
    CutwidthCore.gatesTouch w (SymOp.gates .symAllH) = true := by
  simp only [SymOp.gates, CutwidthCore.gatesTouch, List.any_eq_true]
  exact ⟨QGate.h w, List.mem_map_of_mem (List.mem_finRange w), by simp [CutwidthCore.gateTouches]⟩

private theorem gatesTouch_allX {m : Nat} (w : Fin m) :
    CutwidthCore.gatesTouch w (SymOp.gates .symAllX) = true := by
  simp only [SymOp.gates, CutwidthCore.gatesTouch, List.any_eq_true]
  exact ⟨QGate.x w, List.mem_map_of_mem (List.mem_finRange w), by simp [CutwidthCore.gateTouches]⟩

/-- Linear cutwidth lower bound for `symSubspaceWitnessFamily`:
    all `n + 3` qubits are simultaneously live right after the initial `symAllH`. -/
theorem symSubspaceWitnessFamily_cutwidth_ge (n : Nat) :
    n + 3 ≤ cutwidth (symSubspaceWitnessFamily n) := by
  let g1 : List (QGate (n + 3)) := SymOp.gates (m := n + 3) .symAllH
  let g2 : List (QGate (n + 3)) :=
    SymOp.gates (m := n + 3) .symAllCCZ ++ SymOp.gates (m := n + 3) .symAllCCZ ++
    SymOp.gates (m := n + 3) .symAllH ++ SymOp.gates (m := n + 3) .symAllX
  have hgates : (symSubspaceWitnessFamily n).gates = g1 ++ g2 := by
    simp [g1, g2, symSubspaceWitnessFamily, symWitnessOps, SymSubspaceCore.opsGates, List.append_assoc]
  have hlen1 : g1.length = n + 3 := by simp [g1, SymOp.gates_length, SymOp.gateCount]
  have hlt : n + 3 ≤ (symSubspaceWitnessFamily n).gates.length := by
    rw [symSubspaceWitnessFamily_gates_length]; omega
  have htake : (SymSubspaceCore.opsGates (symWitnessOps n)).take (n + 3) = g1 := by
    have hgates' : SymSubspaceCore.opsGates (symWitnessOps n) = g1 ++ g2 := hgates
    rw [hgates']; exact List.take_left' hlen1
  have hdrop : (SymSubspaceCore.opsGates (symWitnessOps n)).drop (n + 3) = g2 := by
    have hgates' : SymSubspaceCore.opsGates (symWitnessOps n) = g1 ++ g2 := hgates
    rw [hgates']; exact List.drop_left' hlen1
  have hpred : ∀ w : Fin (n + 3), CutwidthCore.activePred (symSubspaceWitnessFamily n) (n + 3) w = true := by
    intro w
    unfold CutwidthCore.activePred
    change CutwidthCore.gatesTouch w ((SymSubspaceCore.opsGates (symWitnessOps n)).take (n + 3)) &&
      (CutwidthCore.gatesTouch w ((SymSubspaceCore.opsGates (symWitnessOps n)).drop (n + 3)) ||
        decide (w = (⟨0, by omega⟩ : Fin (n + 3)))) = true
    rw [htake, hdrop, gatesTouch_allH]
    simp [g2, gatesTouch_append, gatesTouch_allX]
  have hfront : (CutwidthCore.activeFrontier (symSubspaceWitnessFamily n) (n + 3)).length = n + 3 := by
    unfold CutwidthCore.activeFrontier
    have hfilt : (List.finRange (n + 3)).filter (CutwidthCore.activePred (symSubspaceWitnessFamily n) (n + 3)) =
        List.finRange (n + 3) := by
      apply List.filter_eq_self.mpr; intro w _; exact hpred w
    change ((List.finRange (n + 3)).filter (CutwidthCore.activePred (symSubspaceWitnessFamily n) (n + 3))).length = n + 3
    rw [hfilt]
    exact List.length_finRange
  have hle := CutwidthCore.activeFrontier_le_cutwidth (symSubspaceWitnessFamily n) hlt
  omega

private theorem sym_not_log (g : Nat → Nat) (hg : ∀ n, n ≤ g n) :
    ¬ (∃ c d : Nat, ∀ n, g n ≤ c * Nat.log2 n + d) := by
  rintro ⟨c, d, h⟩
  have hquad : ∀ k : Nat, (k + 4) * (k + 4) ≤ 2 ^ (k + 4) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hp : 2 ^ (k + 1 + 4) = 2 ^ (k + 4) + 2 ^ (k + 4) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.pow_succ]; omega
      have he : (k + 1 + 4) * (k + 1 + 4) = (k + 4) * (k + 4) + (2 * (k + 4) + 1) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.succ_mul, Nat.mul_succ]; omega
      have hlin : 2 * (k + 4) + 1 ≤ (k + 4) * (k + 4) := by
        have := Nat.mul_le_mul_right (k + 4) (show 4 ≤ k + 4 by omega); omega
      rw [hp, he]; omega
  let k := c + d + 4
  have h1 := h (2 ^ k)
  have h2 := hg (2 ^ k)
  rw [Nat.log2_two_pow] at h1
  have hq : k * k ≤ 2 ^ k := hquad (c + d)
  have hd : d ≤ d * k := Nat.le_mul_of_pos_right d (by dsimp [k]; omega)
  have hsum : c * k + d * k = (c + d) * k := (Nat.add_mul c d k).symm
  have hlt : (c + d) * k + k = (c + d + 1) * k := by rw [Nat.succ_mul]
  have hle : (c + d + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by dsimp [k]; omega)
  have hk : 0 < k := by dsimp [k]; omega
  omega

/-- `symSubspaceWitnessFamily` escapes `LogCutwidth`. -/
theorem symSubspaceWitnessFamily_not_logCutwidth :
    ¬ LogCutwidth symSubspaceWitnessFamily :=
  sym_not_log _ (fun n => by have := symSubspaceWitnessFamily_cutwidth_ge n; omega)

/-! ### 5.4 Escapes `Matchgate`: `¬ IsMatchgateFamily` -/

private theorem finRange_first_two (n : Nat) :
    ∃ r, List.finRange (n + 3) = ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: r := by
  have hlen : 2 ≤ (List.finRange (n + 3)).length := by rw [List.length_finRange]; omega
  match h : List.finRange (n + 3) with
  | [] => rw [h] at hlen; simp at hlen
  | [_] => rw [h] at hlen; simp at hlen
  | a :: b :: r =>
    have ha : a = ⟨0, by omega⟩ := by
      have := List.getElem_finRange (n := n + 3) (i := 0) (by omega)
      simp only [h, List.getElem_cons_zero] at this; exact this
    have hb : b = ⟨1, by omega⟩ := by
      have := List.getElem_finRange (n := n + 3) (i := 1) (by omega)
      simp only [h, List.getElem_cons_succ, List.getElem_cons_zero] at this; exact this
    exact ⟨r, by rw [ha, hb]⟩

/-- No circuit `symSubspaceWitnessFamily n` is a canonical matchgate circuit
    (its initial `[H 0, H 1, ...]` prefix cannot begin any `MatchgateOp`). -/
private theorem matchgate_no_hh_prefix {m : Nat} (a b : Fin m) (tail : List (QGate m))
    (ops : List (MatchgateOp m)) :
    MatchgateCore.opsGates ops ≠ QGate.h a :: QGate.h b :: tail := by
  intro hgates
  cases ops with
  | nil => simp [MatchgateCore.opsGates] at hgates
  | cons op rest =>
    cases op with
    | mgX j => simp [MatchgateCore.opsGates, MatchgateCore.opGates] at hgates
    | mgZ j => simp [MatchgateCore.opsGates, MatchgateCore.opGates] at hgates
    | mgGHH j hj => simp [MatchgateCore.opsGates, MatchgateCore.opGates] at hgates
    | mgFSWAP j hj => simp [MatchgateCore.opsGates, MatchgateCore.opGates] at hgates
    | mgHouse4 j hj =>
      simp [MatchgateCore.opsGates, MatchgateCore.opGates, MatchgateCore.house4Gates,
        MatchgateCore.house4Gates5, MatchgateCore.pAllGates5, MatchgateCore.liftGate5] at hgates

/-- No circuit `symSubspaceWitnessFamily n` is a canonical matchgate circuit
    (its initial `[H 0, H 1, ...]` prefix cannot begin any `MatchgateOp`). -/
theorem symSubspaceWitnessFamily_not_matchgate (n : Nat) :
    ¬ MatchgateCore.IsMatchgateCircuit (symSubspaceWitnessFamily n) := by
  rintro ⟨ops, hgates, _⟩
  obtain ⟨r, hr⟩ := finRange_first_two n
  have hprefix : (SymSubspaceCore.opsGates (symWitnessOps n)) =
      QGate.h ⟨0, by omega⟩ :: QGate.h ⟨1, by omega⟩ ::
        (r.map QGate.h ++ SymSubspaceCore.opsGates [.symAllCCZ, .symAllCCZ, .symAllH, .symAllX]) := by
    simp [symWitnessOps, SymSubspaceCore.opsGates, SymOp.gates, hr]
  change SymSubspaceCore.opsGates (symWitnessOps n) = MatchgateCore.opsGates ops at hgates
  rw [hprefix] at hgates
  exact matchgate_no_hh_prefix _ _ _ ops hgates.symm

theorem symSubspaceWitnessFamily_parseMatchgate_mismatch (n : Nat) :
    MatchgateCore.opsGates (MatchgateCore.parseMatchgate (symSubspaceWitnessFamily n).gates) ≠
      (symSubspaceWitnessFamily n).gates := by
  intro heq
  obtain ⟨r, hr⟩ := finRange_first_two n
  have hprefix : (SymSubspaceCore.opsGates (symWitnessOps n)) =
      QGate.h ⟨0, by omega⟩ :: QGate.h ⟨1, by omega⟩ ::
        (r.map QGate.h ++ SymSubspaceCore.opsGates [.symAllCCZ, .symAllCCZ, .symAllH, .symAllX]) := by
    simp [symWitnessOps, SymSubspaceCore.opsGates, SymOp.gates, hr]
  change MatchgateCore.opsGates (MatchgateCore.parseMatchgate (SymSubspaceCore.opsGates (symWitnessOps n))) =
    SymSubspaceCore.opsGates (symWitnessOps n) at heq
  rw [hprefix] at heq
  exact matchgate_no_hh_prefix _ _ _ _ heq

theorem symSubspaceWitnessFamily_not_isMatchgateFamily :
    ¬ IsMatchgateFamily symSubspaceWitnessFamily :=
  fun h => symSubspaceWitnessFamily_not_matchgate 0 (h 0)

/-! ### 5.5 Combined Strict Triple-Separation Theorem -/

/-- **STRICT TRIPLE-SEPARATION WITNESS (PROVED).**
    `symSubspaceWitnessFamily` is a polynomial-size canonical permutation-invariant
    (Dicke-subspace) circuit family deciding `symWitnessLang` with probability 1, yet it
    simultaneously escapes ALL THREE orthogonal pillars:
    1. **`StabRank`**: `¬ LogStabSplit` and exponential adaptive stabilizer-rank
       decomposition (`≥ 2 ^ (n + 1)` branches);
    2. **`Cutwidth`**: `¬ LogCutwidth` and linear cutwidth (`≥ n + 3`);
    3. **`Matchgate`**: `¬ IsMatchgateFamily` (and `parseMatchgate` mismatch on every `n`). -/
theorem symSubspaceWitnessFamily_triple_separation :
    PolyBounded (fun n => (symSubspaceWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (symSubspaceWitnessFamily n).gates.length) ∧
    DecidesQuantum symSubspaceWitnessFamily symWitnessLang ∧
    IsSymSubspaceFamily symSubspaceWitnessFamily ∧
    (∀ n, SymSubspaceCore.parseSymOps (symSubspaceWitnessFamily n).gates = symWitnessOps n) ∧
    ¬ LogStabSplit symSubspaceWitnessFamily ∧
    (∀ n, 2 ^ (n + 1) ≤ (stabRankDecomp (symSubspaceWitnessFamily n)).length) ∧
    ¬ LogCutwidth symSubspaceWitnessFamily ∧
    (∀ n, n + 3 ≤ cutwidth (symSubspaceWitnessFamily n)) ∧
    ¬ IsMatchgateFamily symSubspaceWitnessFamily ∧
    (∀ n, MatchgateCore.opsGates (MatchgateCore.parseMatchgate (symSubspaceWitnessFamily n).gates) ≠
      (symSubspaceWitnessFamily n).gates) :=
  ⟨symSubspaceWitnessFamily_poly.1, symSubspaceWitnessFamily_poly.2,
   symSubspaceWitnessFamily_decides,
   symSubspaceWitnessFamily_in_symSubspace.1, symSubspaceWitnessFamily_in_symSubspace.2.1,
   symSubspaceWitnessFamily_not_logStabSplit, symSubspaceWitnessFamily_stabRank_ge,
   symSubspaceWitnessFamily_not_logCutwidth, symSubspaceWitnessFamily_cutwidth_ge,
   symSubspaceWitnessFamily_not_isMatchgateFamily,
   symSubspaceWitnessFamily_parseMatchgate_mismatch⟩

/-! ## 6. Honest Open Frontier: `SymSubspaceCoreCompressionOpen` -/

/-- **OPEN RESIDUAL.**
    Every P-uniform poly-size quantum family whose `normalizeConeTableau` normal form
    still fails `SplitLogToffoli`, `LogHadamard`, `LogStabSplit`, `LogCutwidth`,
    `IsMatchgateFamily`, AND `IsSymSubspaceFamily` can be compressed to a P-uniform
    poly-size `SplitLogToffoli` family deciding the same language.
    This proposition is not proved here; `P_eq_BQP_uniform` remains honestly open. -/
def SymSubspaceCoreCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ SplitLogToffoli (fun n => normalizeConeTableau (f n)) →
    ¬ LogHadamard (fun n => normalizeConeTableau (f n)) →
    ¬ LogStabSplit (fun n => normalizeConeTableau (f n)) →
    ¬ LogCutwidth (fun n => normalizeConeTableau (f n)) →
    ¬ IsMatchgateFamily (fun n => normalizeConeTableau (f n)) →
    ¬ IsSymSubspaceFamily (fun n => normalizeConeTableau (f n)) →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

/-- **EXACT BICONDITIONAL (PROVED).**
    `SymSubspaceCoreCompressionOpen ↔ MatchgateCoreCompressionOpen`. -/
theorem symSubspaceCoreCompression_iff_matchgateCoreCompression :
    SymSubspaceCoreCompressionOpen ↔ MatchgateCoreCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG
    by_cases hSym : IsSymSubspaceFamily (fun n => normalizeConeTableau (f n))
    · obtain ⟨g, hU, hA, hG, hD, hH⟩ :=
        uniformP_hfree_family
          (normalizeConeTableau_symSubspace_in_uniformP hunif hanc hsz hdec hSym)
      exact ⟨g, hU, hA, hG, hD, splitLogToffoli_of_hFree hH⟩
    · exact hCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hSym
  · intro hMG L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hNotMG _
    exact hMG L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hNotMG

/-- **EXACT BICONDITIONAL (PROVED).**
    `SymSubspaceCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem symSubspaceCoreCompression_iff_P_eq_BQP :
    SymSubspaceCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  symSubspaceCoreCompression_iff_matchgateCoreCompression.trans
    matchgateCoreCompression_iff_P_eq_BQP

end PvsBQP.SymSubspaceUniform
