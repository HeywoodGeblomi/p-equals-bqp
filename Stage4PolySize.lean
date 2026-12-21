import Stage4KRun
import RegisterMachine

/-!
# Stage 4 Step 3A: Polynomial wire/gate bounds for `kRunCircuit` and RM emitter bridge

This file discharges the polynomial-size obligations (`PolyBounded` wire count and
`PolyBounded` gate count) for the Stage 4 K-run factoring circuit `kRunCircuit`
(`Stage4KRun.lean`), computes its exact Hadamard-gate count, and provides the
zero-input `RM.Stmt → PolyTimeComputable` bridge (`polyTime_of_rm`) for the
eventual P-uniform circuit emitter.

## Proved here (zero `sorry`, standard axioms only)

### 1. Wire-count bounds
* `kIC_le` — `kIC w ≤ 178 * (w + 1) ^ 3`.
* `step1Wires_le` — for `N ≤ 2 ^ w`, `step1Wires N w S ≤ 180 * (w + 1) ^ 3 + 6 * (w + 1) * S`.
* `kRunWires_le` — for `N ≤ 2 ^ w`, `step1Wires N w S * K ≤ K * (180 * (w + 1) ^ 3 + 6 * (w + 1) * S)`.
* `kRunWires_polyBounded` — under the Stage 4 Step 2 schedule `S(w)`, `K(w)`, total wires are
  `PolyBounded` in `w` (`O(w⁴)`).

### 2. Gate-count bounds
* `powA_length_poly` — for `j ≤ jBudget w`, `(powA Ab Nr w j p).length ≤ 157 * (w + 1) ^ 3`.
* `setupICReg_length_poly` — for `j ≤ jBudget w`, `(setupICReg N j w).length ≤ 717 * (w + 1) ^ 3`.
* `ctrlUICReg_length_poly` — for `j ≤ jBudget w`, `(ctrlUICReg N j w).length ≤ 1614 * (w + 1) ^ 3`.
* `baseSelectCircuit_length_poly` — for `N ≤ 2 ^ w`,
  `(baseSelectCircuit N w S).length ≤ w + 9732 * S * (w + 1) ^ 4`.
* `kRunCircuit_length_poly` — for `N ≤ 2 ^ w`,
  `(kRunCircuit N w S K).length ≤ K * (w + 9732 * S * (w + 1) ^ 4)`.
* `kRunCircuit_polyBounded` — under the Stage 4 Step 2 schedule `S(w)`, `K(w)`, total gates are
  `PolyBounded` in `w` (`O(w⁶)`).

### 3. Exact Hadamard count
* `baseSelectCircuit_countH` — `countH (baseSelectCircuit N w S) = w + 6 * numLevels N * S`.
* `kRunCircuit_countH` — `countH (kRunCircuit N w S K) = K * (w + 6 * numLevels N * S)`.

### 4. Standalone RM emitter bridge
* `polyTimeComputable_nil` — the empty output stream `fun _ => []` is `PolyTimeComputable`.
* `polyTime_of_rm` — any `RM.Stmt R` running from empty input buffer `[]` with register `0 = n`
  in `PolyBounded` steps proves `PolyTimeComputable enc`.

### 5. Register-sourced `N` and `a` (closes `InputWireNOpen`)
* `setupICRegNA`, `mulLICRegNA`, `ctrlUICRegNA` — controlled modular multiplier depending
  ONLY on `(j, w)`, with zero classical `loadG` (both `N` and `a` read from registers).
* `ctrlUICRegNA_length_poly` — `(ctrlUICRegNA j w).length ≤ 1614 * (w + 1) ^ 3`.
* `mulLICRegNA_spec` — exact reversible specification on `envRegNA w c N a v`, preserving
  both `|N⟩` and `|a⟩` and restoring all workspace ancillas to `0`.

## Remaining residuals to `FactoringInUniformBQPOpen` (unused `Prop`s; nothing assumes them)
`FactoringInUniformBQPOpen := BQP Uniformity.pUniform FactoringLang` still requires:
1. `ReversiblePostProcOpen` — reversible in-circuit `pairBits` parser, even / prime-power
   classical checks, continued-fraction + GCD decoding, and recursive splitting to decide
   `FactoringLang` on a single output qubit (`DecidesQuantum`).
2. `RMEmitterFactorOpen` — an `RM.Stmt R` emitting `encodeQuantumCircuit (f n)` in
   `PolyBounded n` steps, closing `PUniformQuantum f` via `polyTime_of_rm`.

Nothing here claims `P = BQP` or `FactoringInUniformBQPOpen`.
-/

namespace PvsBQP
namespace Stage4
namespace PolySize

open RealEnc Kitaev Arith

/-! ## 1. Elementary arithmetic helpers for `(w + 1)^k` envelopes -/

private theorem u_le_sq (w : Nat) : w + 1 ≤ (w + 1) ^ 2 := by
  rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right (w + 1) (Nat.succ_pos w)

private theorem u_le_cube (w : Nat) : w + 1 ≤ (w + 1) ^ 3 := by
  have h1 := u_le_sq w
  have h2 : (w + 1) ^ 2 ≤ (w + 1) ^ 3 := by
    rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  exact Nat.le_trans h1 h2

private theorem sq_le_cube (w : Nat) : (w + 1) ^ 2 ≤ (w + 1) ^ 3 := by
  rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)

private theorem one_le_sq (w : Nat) : 1 ≤ (w + 1) ^ 2 :=
  Nat.le_trans (Nat.succ_pos w) (u_le_sq w)

private theorem one_le_cube (w : Nat) : 1 ≤ (w + 1) ^ 3 :=
  Nat.le_trans (Nat.succ_pos w) (u_le_cube w)

private theorem mul_sq_eq_cube (a b w : Nat) :
    a * (w + 1) * (b * (w + 1) ^ 2) = (a * b) * (w + 1) ^ 3 := by
  have h : (w + 1) * (w + 1) ^ 2 = (w + 1) ^ 3 := by
    rw [Nat.mul_comm]; rfl
  calc a * (w + 1) * (b * (w + 1) ^ 2)
      = a * ((w + 1) * (b * (w + 1) ^ 2)) := by rw [Nat.mul_assoc]
    _ = a * (b * ((w + 1) * (w + 1) ^ 2)) := by rw [Nat.mul_left_comm (w + 1) b]
    _ = (a * b) * ((w + 1) * (w + 1) ^ 2) := by rw [← Nat.mul_assoc]
    _ = (a * b) * (w + 1) ^ 3 := by rw [h]

private theorem mul_u_u_eq_sq (a b w : Nat) :
    a * (w + 1) * (b * (w + 1)) = (a * b) * (w + 1) ^ 2 := by
  have h : (w + 1) * (w + 1) = (w + 1) ^ 2 := (Nat.pow_two (w + 1)).symm
  calc a * (w + 1) * (b * (w + 1))
      = a * ((w + 1) * (b * (w + 1))) := by rw [Nat.mul_assoc]
    _ = a * (b * ((w + 1) * (w + 1))) := by rw [Nat.mul_left_comm (w + 1) b]
    _ = (a * b) * ((w + 1) * (w + 1)) := by rw [← Nat.mul_assoc]
    _ = (a * b) * (w + 1) ^ 2 := by rw [h]

/-! ## 2. Polynomial wire-count bounds -/

theorem stepSize_eq (n : Nat) : stepSize n = 13 * n + 4 := by
  unfold stepSize modaddSize; omega

theorem mulOutSize_le (w : Nat) : mulOutSize (w + 1) w ≤ 18 * (w + 1) ^ 2 := by
  unfold mulOutSize
  rw [stepSize_eq]
  have h1 : w * (13 * (w + 1) + 4) ≤ (w + 1) * (17 * (w + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (w + 1) * (17 * (w + 1)) = 17 * (w + 1) ^ 2 := by
    have := mul_u_u_eq_sq 1 17 w
    simpa [Nat.one_mul] using this
  have h3 := u_le_sq w
  omega

theorem kW_le (w : Nat) : kW w ≤ 24 * (w + 1) ^ 2 := by
  unfold kW coreWork
  have hm := mulOutSize_le w
  have hu := u_le_sq w
  omega

theorem powSize_jBudget_le (w : Nat) : powSize w (jBudget w) ≤ 73 * (w + 1) ^ 3 := by
  unfold powSize jBudget
  have hm := mulOutSize_le w
  have h1 : (2 * (w + 1) + 1) * mulOutSize (w + 1) w ≤ (3 * (w + 1)) * (18 * (w + 1) ^ 2) :=
    Nat.mul_le_mul (by omega) hm
  rw [mul_sq_eq_cube 3 18 w] at h1
  have hsq := sq_le_cube w
  have hu := u_le_cube w
  omega

theorem divSize_le (w : Nat) : divSize w (w + 1) ≤ 8 * (w + 1) ^ 2 := by
  unfold divSize divStepSize
  have h1 : (w + 1) * (5 * (w + 1) + 1) ≤ (w + 1) * (6 * (w + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : (w + 1) * (6 * (w + 1)) = 6 * (w + 1) ^ 2 := by
    have := mul_u_u_eq_sq 1 6 w
    simpa [Nat.one_mul] using this
  have hu := u_le_sq w
  omega

theorem euSize_le (w : Nat) : euSize w ≤ 35 * (w + 1) ^ 2 := by
  unfold euSize
  rw [stepSize_eq]
  have hd := divSize_le w
  have h1 : (w + 1) * (13 * (w + 1) + 4) ≤ (w + 1) * (17 * (w + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : (w + 1) * (17 * (w + 1)) = 17 * (w + 1) ^ 2 := by
    have := mul_u_u_eq_sq 1 17 w
    simpa [Nat.one_mul] using this
  have hu := u_le_sq w
  have h1sq := one_le_sq w
  omega

theorem invSize_le (w : Nat) : invSize w ≤ 80 * (w + 1) ^ 3 := by
  unfold invSize invOutOff invLoopOff invStateSize invSteps geqSize
  have he := euSize_le w
  have h1 : 2 * (w + 1) * euSize w ≤ 2 * (w + 1) * (35 * (w + 1) ^ 2) :=
    Nat.mul_le_mul_left _ he
  rw [mul_sq_eq_cube 2 35 w] at h1
  have hu := u_le_cube w
  have h1c := one_le_cube w
  omega

/-- **PROVED.** Ancilla budget `kIC w` is bounded by `178 * (w + 1) ^ 3`. -/
theorem kIC_le (w : Nat) : kIC w ≤ 178 * (w + 1) ^ 3 := by
  unfold kIC
  have h1 := kW_le w
  have h2 := powSize_jBudget_le w
  have h3 := invSize_le w
  have hsq := sq_le_cube w
  have hu := u_le_cube w
  omega

theorem length_schedTs (S : Nat) : ∀ bl : List (Nat × Bool),
    (schedTs S bl).length = bl.length * S
  | [] => by simp [schedTs]
  | t :: bl => by
    simp only [schedTs, List.length_append, List.length_replicate, List.length_cons,
      length_schedTs S bl]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem length_kitBlocks : ∀ (j₀ L : Nat), (kitBlocks j₀ L).length = 2 * L
  | _, 0 => by simp [kitBlocks]
  | j₀, L + 1 => by
    simp only [kitBlocks, List.length_cons, length_kitBlocks (j₀ + 1) L]
    omega

theorem length_kitSched (S L : Nat) : (kitSched S L).length = 2 * L * S := by
  unfold kitSched
  rw [length_schedTs, length_kitBlocks]

/-- **PROVED.** Single-run wire count `step1Wires N w S` for `N ≤ 2 ^ w`. -/
theorem step1Wires_le (N w S : Nat) (hNw : N ≤ 2 ^ w) :
    step1Wires N w S ≤ 180 * (w + 1) ^ 3 + 6 * (w + 1) * S := by
  unfold step1Wires
  rw [length_kitSched]
  have hk := kIC_le w
  have hL : numLevels N ≤ 3 * (w + 1) := by
    have := numLevels_le_jBudget N w hNw
    unfold jBudget at this; omega
  have hS : 2 * numLevels N * S ≤ 6 * (w + 1) * S := by
    have : 2 * numLevels N ≤ 6 * (w + 1) := by omega
    exact Nat.mul_le_mul_right S this
  have hu := u_le_cube w
  have h1c := one_le_cube w
  omega

/-- **PROVED.** Total wire count of `kRunCircuit N w S K` for `N ≤ 2 ^ w`. -/
theorem kRunWires_le (N w S K : Nat) (hNw : N ≤ 2 ^ w) :
    step1Wires N w S * K ≤ K * (180 * (w + 1) ^ 3 + 6 * (w + 1) * S) := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left K (step1Wires_le N w S hNw)

/-! ## 3. Polynomial gate-count bounds -/

theorem length_sqG (Nr w : Nat) : ∀ (Cb j p : Nat),
    (sqG Nr w Cb j p).length = j * (w * (33 * (w + 1) + 6))
  | _, 0, _ => by simp [sqG]
  | Cb, j + 1, p => by
    simp only [sqG, List.length_append, mulOutG, length_mulLoopG, length_sqG Nr w _ j]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem length_powA (Ab Nr w j p : Nat) :
    (powA Ab Nr w j p).length = 1 + (j + 1) * (w * (33 * (w + 1) + 6)) := by
  simp only [powA, List.length_append, List.length_cons, List.length_nil,
    mulOutG, length_mulLoopG, length_sqG]
  rw [Nat.add_mul, Nat.one_mul]; omega

theorem powA_length_poly (Ab Nr w j p : Nat) (hj : j ≤ jBudget w) :
    (powA Ab Nr w j p).length ≤ 157 * (w + 1) ^ 3 := by
  rw [length_powA]
  have hj' : j + 1 ≤ 4 * (w + 1) := by unfold jBudget at hj; omega
  have hw : w * (33 * (w + 1) + 6) ≤ (w + 1) * (39 * (w + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hw2 : (w + 1) * (39 * (w + 1)) = 39 * (w + 1) ^ 2 := by
    have := mul_u_u_eq_sq 1 39 w
    simpa [Nat.one_mul] using this
  have hmul : (j + 1) * (w * (33 * (w + 1) + 6)) ≤ 4 * (w + 1) * (39 * (w + 1) ^ 2) :=
    Nat.mul_le_mul hj' (by omega)
  rw [mul_sq_eq_cube 4 39 w] at hmul
  have h1c := one_le_cube w
  omega

theorem powCleanG_length_poly (Ab Nr Tb w j p : Nat) (hj : j ≤ jBudget w) :
    (powCleanG Ab Nr Tb w j p).length ≤ 315 * (w + 1) ^ 3 := by
  simp only [powCleanG, List.length_append, List.length_reverse, length_copyG]
  have hp := powA_length_poly Ab Nr w j p hj
  have hu := u_le_cube w
  omega

theorem invCleanG_length_poly (Ab Nr Tb w p : Nat) :
    (invCleanG Ab Nr Tb w p).length ≤ 401 * (w + 1) ^ 3 := by
  simp only [invCleanG, List.length_append, List.length_reverse, length_copyG]
  have hi := invA_length_poly Ab Nr w p
  have hu := u_le_cube w
  omega

theorem setupICReg_length_poly (N j w : Nat) (hj : j ≤ jBudget w) :
    (setupICReg N j w).length ≤ 717 * (w + 1) ^ 3 := by
  simp only [setupICReg, List.length_append]
  have hl := length_loadG (icNr w) N (w + 1)
  have hp := powCleanG_length_poly (icAb w) (icNr w) (icCr w) w j (icPow w) hj
  have hi := invCleanG_length_poly (icCr w) (icNr w) (icIr w) w (icInv w)
  have hu := u_le_cube w
  omega

theorem coreG_length_poly (q Nr Cr Ir xb o w : Nat) :
    (coreG q Nr Cr Ir xb o w (w + 1)).length ≤ 180 * (w + 1) ^ 3 := by
  rw [length_coreG]
  have hw : w * (33 * (w + 1) + 6) ≤ (w + 1) * (39 * (w + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hw2 : (w + 1) * (39 * (w + 1)) = 39 * (w + 1) ^ 2 := by
    have := mul_u_u_eq_sq 1 39 w
    simpa [Nat.one_mul] using this
  have hsq := sq_le_cube w
  have hu := u_le_cube w
  have h1c := one_le_cube w
  omega

theorem mulLICReg_length_poly (N j w : Nat) (hj : j ≤ jBudget w) :
    (mulLICReg N j w).length ≤ 1614 * (w + 1) ^ 3 := by
  simp only [mulLICReg, List.length_append, List.length_reverse]
  have hs := setupICReg_length_poly N j w hj
  have hc := coreG_length_poly 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w
  omega

/-- **PROVED.** Gate count of `ctrlUICReg N j w` is cubic in `w + 1` for all `j ≤ jBudget w`. -/
theorem ctrlUICReg_length_poly (N j w : Nat) (hj : j ≤ jBudget w) :
    (ctrlUICReg N j w).length ≤ 1614 * (w + 1) ^ 3 :=
  Nat.le_trans (length_compile _ _) (mulLICReg_length_poly N j w hj)

theorem length_cosTest {m : Nat} (gs : List (QGate (m + 1))) :
    (cosTest gs).length = gs.length + 2 := by
  simp [cosTest]

theorem length_sinTest {m : Nat} (gs : List (QGate (m + 1))) :
    (sinTest gs).length = gs.length + 6 := by
  simp [sinTest, cSdag]

theorem length_testGates_le {m : Nat} (gsOf : Nat → List (QGate (m + 1))) (t : Nat × Bool) :
    (testGates gsOf t).length ≤ (gsOf t.1).length + 6 := by
  unfold testGates
  split
  · rw [length_sinTest]; exact Nat.le_refl _
  · rw [List.length_map, length_cosTest]; omega

theorem length_swapGates (m n : Nat) : (swapGates m n).length = 2 := rfl

theorem buildK_length_le {m : Nat} (gsOf : Nat → List (QGate (m + 1))) (M : Nat) :
    ∀ (ts : List (Nat × Bool)), (∀ p ∈ ts, (gsOf p.1).length ≤ M) →
      (buildK gsOf ts).length ≤ ts.length * (M + 8)
  | [], _ => by simp [buildK]
  | t :: ts, h => by
    simp only [buildK, List.length_append, List.length_map, length_swapGates, List.length_cons]
    have ht := length_testGates_le gsOf t
    have hM := h t List.mem_cons_self
    have hrest := buildK_length_le gsOf M ts (fun p hp => h p (List.mem_cons_of_mem _ hp))
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem length_hadamardAAux (w n : Nat) : ∀ (k : Nat) (hk : k ≤ w),
    (hadamardAAux w n k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [hadamardAAux, List.length_append, List.length_cons, List.length_nil,
      length_hadamardAAux w n k (by omega)]

theorem length_hadamardA (w n : Nat) : (hadamardA w n).length = w :=
  length_hadamardAAux w n w (Nat.le_refl w)

private theorem mem_kitBlocks_log2 : ∀ (j₀ L : Nat) (p : Nat × Bool),
    p ∈ kitBlocks j₀ L → Nat.log2 p.1 < j₀ + L
  | _, 0, _, hp => by simp [kitBlocks] at hp
  | j₀, L + 1, p, hp => by
    simp only [kitBlocks, List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · rw [Nat.log2_two_pow]; omega
    · rw [Nat.log2_two_pow]; omega
    · have := mem_kitBlocks_log2 (j₀ + 1) L p hp; omega

private theorem mem_schedTs_mem (S : Nat) : ∀ (bl : List (Nat × Bool)) (p : Nat × Bool),
    p ∈ schedTs S bl → p ∈ bl
  | [], _, hp => by simp [schedTs] at hp
  | t :: bl, p, hp => by
    simp only [schedTs, List.mem_append, List.mem_replicate] at hp
    rcases hp with ⟨_, rfl⟩ | hp
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_schedTs_mem S bl p hp)

theorem mem_kitSched_log2 (S L : Nat) (p : Nat × Bool) (hp : p ∈ kitSched S L) :
    Nat.log2 p.1 < L := by
  have h := mem_kitBlocks_log2 0 L p (mem_schedTs_mem S (kitBlocks 0 L) p hp)
  omega

/-- **PROVED.** Gate count of `baseSelectCircuit N w S` for `N ≤ 2 ^ w`. -/
theorem baseSelectCircuit_length_poly (N w S : Nat) (hNw : N ≤ 2 ^ w) :
    (baseSelectCircuit N w S).length ≤ w + 9732 * S * (w + 1) ^ 4 := by
  unfold baseSelectCircuit
  rw [List.length_append]
  have hH := length_hadamardA w (kitSched S (numLevels N)).length
  have hL : numLevels N ≤ jBudget w := numLevels_le_jBudget N w hNw
  have hB : (buildK (fun K => ctrlUICReg N (Nat.log2 K) w) (kitSched S (numLevels N))).length ≤
      (kitSched S (numLevels N)).length * (1614 * (w + 1) ^ 3 + 8) := by
    refine buildK_length_le _ _ _ (fun p hp => ?_)
    have hlt := mem_kitSched_log2 S (numLevels N) p hp
    exact ctrlUICReg_length_poly N (Nat.log2 p.1) w (by omega)
  have hlen : (kitSched S (numLevels N)).length = 2 * numLevels N * S := length_kitSched S (numLevels N)
  have hB2 : (buildK (fun K => ctrlUICReg N (Nat.log2 K) w) (kitSched S (numLevels N))).length ≤ 2 * numLevels N * S * (1614 * (w + 1) ^ 3 + 8) := by rw [← hlen]; exact hB
  have hL3 : numLevels N ≤ 3 * (w + 1) := by unfold jBudget at hL; omega
  have h1c := one_le_cube w
  have hstep : 2 * numLevels N * S * (1614 * (w + 1) ^ 3 + 8) ≤
      (6 * (w + 1) * S) * (1622 * (w + 1) ^ 3) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right S (by omega)) (by omega)
  have heq : (6 * (w + 1) * S) * (1622 * (w + 1) ^ 3) = 9732 * S * (w + 1) ^ 4 := by
    have hp4 : (w + 1) * (w + 1) ^ 3 = (w + 1) ^ 4 := by
      rw [Nat.mul_comm]; rfl
    calc (6 * (w + 1) * S) * (1622 * (w + 1) ^ 3)
        = (6 * 1622) * S * ((w + 1) * (w + 1) ^ 3) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 9732 * S * (w + 1) ^ 4 := by rw [hp4]
  omega

theorem length_packCircuit {m : Nat} (gs : List (QGate m)) :
    ∀ K : Nat, (packCircuit gs K).length = K * gs.length
  | 0 => by simp [packCircuit]
  | K + 1 => by
    simp only [packCircuit, List.length_append, List.length_map, length_packCircuit gs K]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- **PROVED.** Gate count of `kRunCircuit N w S K` for `N ≤ 2 ^ w`. -/
theorem kRunCircuit_length_poly (N w S K : Nat) (hNw : N ≤ 2 ^ w) :
    (kRunCircuit N w S K).length ≤ K * (w + 9732 * S * (w + 1) ^ 4) := by
  unfold kRunCircuit
  rw [length_packCircuit]
  exact Nat.mul_le_mul_left K (baseSelectCircuit_length_poly N w S hNw)

/-! ## 4. `PolyBounded` packaging under the Stage 4 Step 2 schedule -/

/-- The Stage 4 Step 2 shot count as a function of bit-width `w` (upper-bounding
    `256 * (Nat.log2 (24 * numLevels N) + 1)` whenever `N ≤ 2 ^ w`). -/
def schedS (w : Nat) : Nat := 256 * (Nat.log2 (24 * (2 * w + 3)) + 1)

/-- The Stage 4 Step 2 run count `K(w) = 10 * (w + 1)` (covering `10 * (Nat.log2 N + 1)`
    whenever `N ≤ 2 ^ w`). -/
def schedK (w : Nat) : Nat := 10 * (w + 1)

private theorem nat_log2_le_self : ∀ n : Nat, Nat.log2 n ≤ n
  | 0 => by simp
  | n + 1 => by
    by_cases h : n + 1 < 2
    · have : n = 0 := by omega
      subst this; decide
    · rw [Nat.log2_def]
      have hge : 2 ≤ n + 1 := by omega
      simp only [hge, ↓reduceIte]
      have ih := nat_log2_le_self ((n + 1) / 2)
      omega

theorem schedS_le (w : Nat) : schedS w ≤ 18688 * (w + 1) := by
  unfold schedS
  have hl := nat_log2_le_self (24 * (2 * w + 3))
  omega

/-- **PROVED.** Total wire count of `kRunCircuit` under `(schedS w, schedK w)` is `PolyBounded`
    in `w` (uniformly over any `N(w) ≤ 2 ^ w`). -/
theorem kRunWires_polyBounded (Nof : Nat → Nat) (hN : ∀ w, Nof w ≤ 2 ^ w) :
    PolyBounded (fun w => step1Wires (Nof w) w (schedS w) * schedK w) := by
  refine ⟨1123080, 4, fun w => ?_⟩
  have hw := kRunWires_le (Nof w) w (schedS w) (schedK w) (hN w)
  have hS := schedS_le w
  have hK : schedK w = 10 * (w + 1) := rfl
  have h6S : 6 * (w + 1) * schedS w ≤ 6 * (w + 1) * (18688 * (w + 1)) :=
    Nat.mul_le_mul_left _ hS
  rw [mul_u_u_eq_sq 6 18688 w] at h6S
  have hsq := sq_le_cube w
  have hinner : 180 * (w + 1) ^ 3 + 6 * (w + 1) * schedS w ≤ 112308 * (w + 1) ^ 3 := by omega
  have hmul : 10 * (w + 1) * (180 * (w + 1) ^ 3 + 6 * (w + 1) * schedS w) ≤
      10 * (w + 1) * (112308 * (w + 1) ^ 3) :=
    Nat.mul_le_mul_left _ hinner
  have hp4 : 10 * (w + 1) * (112308 * (w + 1) ^ 3) = 1123080 * (w + 1) ^ 4 := by
    have h4 : (w + 1) * (w + 1) ^ 3 = (w + 1) ^ 4 := by rw [Nat.mul_comm]; rfl
    calc 10 * (w + 1) * (112308 * (w + 1) ^ 3)
        = (10 * 112308) * ((w + 1) * (w + 1) ^ 3) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 1123080 * (w + 1) ^ 4 := by rw [h4]
  dsimp only
  rw [hK] at hw ⊢
  omega

/-- **PROVED.** Total gate count of `kRunCircuit` under `(schedS w, schedK w)` is `PolyBounded`
    in `w` (uniformly over any `N(w) ≤ 2 ^ w`). -/
theorem kRunCircuit_polyBounded (Nof : Nat → Nat) (hN : ∀ w, Nof w ≤ 2 ^ w) :
    PolyBounded (fun w => (kRunCircuit (Nof w) w (schedS w) (schedK w)).length) := by
  refine ⟨1818716170, 6, fun w => ?_⟩
  have hg := kRunCircuit_length_poly (Nof w) w (schedS w) (schedK w) (hN w)
  have hS := schedS_le w
  have hK : schedK w = 10 * (w + 1) := rfl
  have hterm : 9732 * schedS w * (w + 1) ^ 4 ≤ 9732 * (18688 * (w + 1)) * (w + 1) ^ 4 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)
  have hp5 : 9732 * (18688 * (w + 1)) * (w + 1) ^ 4 = 181871616 * (w + 1) ^ 5 := by
    have h5 : (w + 1) * (w + 1) ^ 4 = (w + 1) ^ 5 := by rw [Nat.mul_comm]; rfl
    calc 9732 * (18688 * (w + 1)) * (w + 1) ^ 4
        = (9732 * 18688) * ((w + 1) * (w + 1) ^ 4) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 181871616 * (w + 1) ^ 5 := by rw [h5]
  have hw5 : w ≤ (w + 1) ^ 5 := by
    have h1 : w + 1 ≤ (w + 1) ^ 5 := by
      have : (w + 1) ^ 1 ≤ (w + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos w) (by omega)
      simpa using this
    omega
  have hinner : w + 9732 * schedS w * (w + 1) ^ 4 ≤ 181871617 * (w + 1) ^ 5 := by omega
  have hmul : 10 * (w + 1) * (w + 9732 * schedS w * (w + 1) ^ 4) ≤
      10 * (w + 1) * (181871617 * (w + 1) ^ 5) :=
    Nat.mul_le_mul_left _ hinner
  have hp6 : 10 * (w + 1) * (181871617 * (w + 1) ^ 5) = 1818716170 * (w + 1) ^ 6 := by
    have h6 : (w + 1) * (w + 1) ^ 5 = (w + 1) ^ 6 := by rw [Nat.mul_comm]; rfl
    calc 10 * (w + 1) * (181871617 * (w + 1) ^ 5)
        = (10 * 181871617) * ((w + 1) * (w + 1) ^ 5) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 1818716170 * (w + 1) ^ 6 := by rw [h6]
  dsimp only
  rw [hK] at hg ⊢
  omega

/-! ## 5. Exact Hadamard-gate count of `kRunCircuit` -/

private theorem countH_append {m : Nat} : ∀ (l1 l2 : List (QGate m)),
    countH (l1 ++ l2) = countH l1 + countH l2
  | [], _ => by simp [countH]
  | g :: l1, l2 => by
    simp only [List.cons_append, countH, countH_append l1 l2]
    omega

private theorem countH_map_liftGate {m : Nat} : ∀ (l : List (QGate m)),
    countH (l.map liftGate) = countH l
  | [] => rfl
  | g :: l => by
    simp only [List.map_cons, countH, countH_map_liftGate l]
    cases g <;> rfl

private theorem isH_liftGate {m : Nat} (g : QGate m) : isH (liftGate g) = isH g := by
  cases g <;> rfl

private theorem isH_liftN {m : Nat} : ∀ (n : Nat) (g : QGate m), isH (liftN n g) = isH g
  | 0, _ => rfl
  | n + 1, g => by simp only [liftN, isH_liftGate, isH_liftN n g]

private theorem countH_map_liftN {m : Nat} (n : Nat) : ∀ (l : List (QGate m)),
    countH (l.map (liftN n)) = countH l
  | [] => rfl
  | g :: l => by
    simp only [List.map_cons, countH, countH_map_liftN n l, isH_liftN]

private theorem countH_map_embedLeft {m1 m2 : Nat} : ∀ (l : List (QGate m1)),
    countH (l.map (embedLeft (m2 := m2))) = countH l
  | [] => rfl
  | g :: l => by
    simp only [List.map_cons, countH, countH_map_embedLeft l]
    cases g <;> rfl

theorem compile_countH (m : Nat) : ∀ (L : List AG), countH (compile m L) = 0
  | [] => rfl
  | g :: L => by
    show countH (AG.toQ m g ++ compile m L) = 0
    rw [countH_append, compile_countH m L]
    cases g with
    | x t => simp [AG.toQ]; split <;> rfl
    | cx c t => simp [AG.toQ]; split <;> rfl
    | ccx c1 c2 t => simp [AG.toQ]; split <;> rfl

theorem testGates_countH {m : Nat} (gsOf : Nat → List (QGate (m + 1))) (t : Nat × Bool)
    (h0 : countH (gsOf t.1) = 0) :
    countH (testGates gsOf t) = if t.2 then 4 else 2 := by
  unfold testGates
  cases hb : t.2 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, countH_map_liftGate, cosTest, countH_append, h0]
    rfl
  | true =>
    simp only [↓reduceIte, sinTest, countH_append, countH_map_liftGate, h0]
    rfl

private theorem countH_schedTs_sum (S : Nat) : ∀ (bl : List (Nat × Bool))
    {m : Nat} (gsOf : Nat → List (QGate (m + 1))),
    (∀ p ∈ bl, countH (gsOf p.1) = 0) →
    countH (buildK gsOf (schedTs S bl)) =
      S * (bl.foldl (fun acc p => acc + if p.2 then 4 else 2) 0) := by
  intro bl
  have hbuild : ∀ (m : Nat) (gsOf : Nat → List (QGate (m + 1))) (ts : List (Nat × Bool)),
      (∀ p ∈ ts, countH (gsOf p.1) = 0) →
      countH (buildK gsOf ts) = ts.foldl (fun acc p => acc + if p.2 then 4 else 2) 0 := by
    intro m gsOf ts
    have hfold : ∀ (ts : List (Nat × Bool)) (init : Nat),
        ts.foldl (fun acc p => acc + if p.2 then 4 else 2) init =
        init + ts.foldl (fun acc p => acc + if p.2 then 4 else 2) 0 := by
      intro ts
      induction ts with
      | nil => intro init; simp
      | cons t ts ih =>
        intro init
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih, ih (if t.2 then 4 else 2)]; omega
    induction ts with
    | nil => intro _; rfl
    | cons t ts ih =>
      intro h0
      simp only [buildK, countH_append, countH_map_liftN, countH_map_liftGate]
      have hsw : countH (swapGates m ts.length) = 0 := rfl
      rw [hsw, testGates_countH gsOf t (h0 t List.mem_cons_self),
          ih (fun p hp => h0 p (List.mem_cons_of_mem _ hp))]
      simp only [List.foldl_cons, Nat.zero_add]
      rw [hfold ts (if t.2 then 4 else 2)]; omega
  have hfold_add : ∀ (l1 l2 : List (Nat × Bool)) (init : Nat),
      (l1 ++ l2).foldl (fun acc p => acc + if p.2 then 4 else 2) init =
      l1.foldl (fun acc p => acc + if p.2 then 4 else 2) init +
      l2.foldl (fun acc p => acc + if p.2 then 4 else 2) 0 := by
    intro l1 l2
    induction l1 with
    | nil =>
      intro init; simp
      have : ∀ (l : List (Nat × Bool)) (a : Nat),
          l.foldl (fun acc p => acc + if p.2 then 4 else 2) a =
          a + l.foldl (fun acc p => acc + if p.2 then 4 else 2) 0 := by
        intro l; induction l with
        | nil => intro a; simp
        | cons x xs ihx =>
          intro a; simp only [List.foldl_cons, Nat.zero_add]
          rw [ihx, ihx (if x.2 then 4 else 2)]; omega
      exact this l2 init
    | cons x xs ih =>
      intro init; simp only [List.cons_append, List.foldl_cons]
      exact ih _
  have hrep : ∀ (k : Nat) (t : Nat × Bool),
      (List.replicate k t).foldl (fun acc p => acc + if p.2 then 4 else 2) 0 =
      k * (if t.2 then 4 else 2) := by
    intro k t
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, show t :: List.replicate k t = [t] ++ List.replicate k t from rfl,
          hfold_add, ih]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  intro m gsOf h0
  rw [hbuild m gsOf (schedTs S bl) (fun p hp => h0 p (mem_schedTs_mem S bl p hp))]
  induction bl with
  | nil => rfl
  | cons t bl ih =>
    simp only [schedTs]
    rw [hfold_add, hrep, ih (fun p hp => h0 p (List.mem_cons_of_mem _ hp))]
    have : (t :: bl).foldl (fun acc p => acc + if p.2 then 4 else 2) 0 =
        (if t.2 then 4 else 2) + bl.foldl (fun acc p => acc + if p.2 then 4 else 2) 0 := by
      rw [show t :: bl = [t] ++ bl from rfl, hfold_add]
      simp
    rw [this, Nat.mul_add]

private theorem fold_kitBlocks : ∀ (j₀ L : Nat),
    (kitBlocks j₀ L).foldl (fun acc p => acc + if p.2 then 4 else 2) 0 = 6 * L
  | _, 0 => rfl
  | j₀, L + 1 => by
    have hfold : ∀ (l : List (Nat × Bool)) (a : Nat),
        l.foldl (fun acc p => acc + if p.2 then 4 else 2) a =
        a + l.foldl (fun acc p => acc + if p.2 then 4 else 2) 0 := by
      intro l; induction l with
      | nil => intro a; simp
      | cons x xs ihx =>
        intro a; simp only [List.foldl_cons, Nat.zero_add]
        rw [ihx, ihx (if x.2 then 4 else 2)]; omega
    simp only [kitBlocks, List.foldl_cons, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [hfold, fold_kitBlocks (j₀ + 1) L]; omega

theorem hadamardAAux_countH (w n : Nat) : ∀ (k : Nat) (hk : k ≤ w),
    countH (hadamardAAux w n k hk) = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [hadamardAAux, countH_append, hadamardAAux_countH w n k (by omega)]
    rfl

theorem baseSelectCircuit_countH (N w S : Nat) :
    countH (baseSelectCircuit N w S) = w + 6 * numLevels N * S := by
  unfold baseSelectCircuit
  rw [countH_append]
  have hH : countH (hadamardA w (kitSched S (numLevels N)).length) = w :=
    hadamardAAux_countH w _ w (Nat.le_refl w)
  have hB : countH (buildK (fun K => ctrlUICReg N (Nat.log2 K) w) (kitSched S (numLevels N))) =
      6 * numLevels N * S := by
    unfold kitSched
    rw [countH_schedTs_sum S (kitBlocks 0 (numLevels N)) _ (fun p _ => compile_countH _ _),
        fold_kitBlocks]
    rw [Nat.mul_comm]
  rw [hH, hB]

theorem packCircuit_countH {m : Nat} (gs : List (QGate m)) :
    ∀ K : Nat, countH (packCircuit gs K) = K * countH gs
  | 0 => by simp [packCircuit, countH]
  | K + 1 => by
    simp only [packCircuit, countH_append, countH_map_embedLeft, countH_map_liftN,
      packCircuit_countH gs K]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- **PROVED.** Exact Hadamard count of `kRunCircuit N w S K`:
    `K * (w + 6 * numLevels N * S)`. -/
theorem kRunCircuit_countH (N w S K : Nat) :
    countH (kRunCircuit N w S K) = K * (w + 6 * numLevels N * S) := by
  unfold kRunCircuit
  rw [packCircuit_countH, baseSelectCircuit_countH]

/-! ## 6. Zero-input `RM.Stmt → PolyTimeComputable` emitter bridge -/

/-- Trivial 0-work-tape DTM that halts immediately on every input, emitting `[]`. -/
private def nilDTM : MultiTapeDTM 0 where
  State := Unit
  finiteState := ⟨1, fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ _ _ => rfl⟩
  start := ()
  step := fun _ _ => none

/-- **PROVED.** The empty output stream `fun _ => []` is `PolyTimeComputable`. -/
theorem polyTimeComputable_nil : PolyTimeComputable (fun _ => []) := by
  refine ⟨0, nilDTM, fun _ => 0, PolyBounded.const 0, fun n => ⟨0, Nat.le_refl 0, ?_⟩⟩
  exact HaltsIn.halt _ rfl

/-- **PROVED.** Standalone `RM` emitter theorem: any structured register-machine program `s`
    running from the empty buffer `[]` (cursor `0`, register `0 = n`) in `PolyBounded` steps
    produces a `PolyTimeComputable` output stream `enc`. -/
theorem polyTime_of_rm {R : Nat} (s : RM.Stmt R) (enc : Nat → List OutSym)
    (cost : Nat → Nat) (hcost : PolyBounded cost)
    (hrun : ∀ n, ∃ ρ p c, c ≤ cost n ∧ RM.Exec [] s (RM.regs0 R n) 0 ρ p c (enc n)) :
    PolyTimeComputable enc :=
  RM.polyTime_compose polyTimeComputable_nil s enc cost hcost hrun

/-! ## 7. Register-sourced `N` and `a`: `ctrlUICRegNA` (closes `InputWireNOpen`)

Removing the final classical `loadG (icNr w) N (w + 1)` from `setupICReg` yields
`setupICRegNA j w`, `mulLICRegNA j w`, and `ctrlUICRegNA j w` — parameterized ONLY by
`(j, w)`, with ZERO dependence on classical `N` or classical `a`.  Because
`mulLICReg N j w = loadG ++ mulLICRegNA j w ++ loadG.reverse`, the exact semantic spec
on states with `|N⟩` pre-loaded in `icNr w` and `|a⟩` pre-loaded in `icAb w` follows
directly from `mulLICReg_spec` (`Stage4RegA.lean`). -/

/-- Setup reading BOTH `N` from `icNr w` and `a` from `icAb w` (no classical `loadG`). -/
def setupICRegNA (j w : Nat) : List AG :=
  powCleanG (icAb w) (icNr w) (icCr w) w j (icPow w) ++
  invCleanG (icCr w) (icNr w) (icIr w) w (icInv w)

/-- Controlled modular multiplier independent of BOTH classical `N` and classical `a`. -/
def mulLICRegNA (j w : Nat) : List AG :=
  setupICRegNA j w ++
    coreG 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1) ++
    (setupICRegNA j w).reverse

/-- Compiled controlled-`U^{2^j}` gate list depending ONLY on `(j, w)`. -/
def ctrlUICRegNA (j w : Nat) : List (QGate (w + kIC w + 1)) :=
  compile (w + kIC w + 1) (mulLICRegNA j w)

theorem mulLICReg_eq_wrap_NA (N j w : Nat) :
    mulLICReg N j w =
      loadG (icNr w) N (w + 1) ++ mulLICRegNA j w ++ (loadG (icNr w) N (w + 1)).reverse := by
  unfold mulLICReg setupICReg mulLICRegNA setupICRegNA
  simp only [List.reverse_append, List.append_assoc]

theorem mulLICRegNA_valid (j w : Nat) (hj : j ≤ jBudget w) : Valid (mulLICRegNA j w) := by
  have hv := mulLICReg_valid 0 j w hj
  rw [mulLICReg_eq_wrap_NA] at hv
  intro g hg
  exact hv g (List.mem_append_left _ (List.mem_append_right _ hg))

theorem mulLICRegNA_touch (j w : Nat) (hj : j ≤ jBudget w) :
    Touch (fun i => i < w + kIC w + 1) (mulLICRegNA j w) := by
  have ht := mulLICReg_touch 0 j w hj
  rw [mulLICReg_eq_wrap_NA] at ht
  intro g hg
  exact ht g (List.mem_append_left _ (List.mem_append_right _ hg))

theorem mulLICRegNA_length_poly (j w : Nat) (hj : j ≤ jBudget w) :
    (mulLICRegNA j w).length ≤ 1614 * (w + 1) ^ 3 := by
  have hle := mulLICReg_length_poly 0 j w hj
  rw [mulLICReg_eq_wrap_NA, List.length_append, List.length_append] at hle
  omega

/-- **PROVED.** `ctrlUICRegNA j w` depends ONLY on `(j, w)` and has cubic gate count. -/
theorem ctrlUICRegNA_length_poly (j w : Nat) (hj : j ≤ jBudget w) :
    (ctrlUICRegNA j w).length ≤ 1614 * (w + 1) ^ 3 :=
  Nat.le_trans (length_compile _ _) (mulLICRegNA_length_poly j w hj)

theorem ctrlUICRegNA_countH (j w : Nat) : countH (ctrlUICRegNA j w) = 0 :=
  compile_countH _ _

/-- Basis assignment with control `c`, modulus `N` pre-loaded in `icNr w`, base `a`
    pre-loaded in `icAb w`, and data `v` in `icData w`. -/
def envRegNA (w : Nat) (c : Bool) (N a v : Nat) : Asg :=
  run (loadG (icNr w) N (w + 1)) (envOf (inpRegC w c a v))

/-- **PROVED (closes `InputWireNOpen`).** Exact classical reversible specification of
    `mulLICRegNA j w` on states with `|N⟩` in `icNr w` and `|a⟩` in `icAb w`:
    it multiplies the data register `v` by `a^(2^j) mod N` when `c = true`, acts as
    identity when `c = false`, leaves BOTH `|N⟩` and `|a⟩` unchanged, and restores all
    workspace ancillas to `0`. -/
theorem mulLICRegNA_spec (N a j w : Nat) (c : Bool) (v : Nat)
    (hN2 : 2 ≤ N) (hNw : N ≤ 2 ^ w) (hcop : Nat.Coprime a N)
    (hj : j ≤ jBudget w) (ha : a < N) (hv : v < N) :
    run (mulLICRegNA j w) (envRegNA w c N a v) =
      envRegNA w c N a (if c then (a ^ (2 ^ j) % N) * v % N else v) := by
  have hloadV : Valid (loadG (icNr w) N (w + 1)) := loadG_valid _ _ _
  have hspec0 := congrArg envOf (mulLICReg_spec N a j w c v hN2 hNw hcop hj ha hv)
  unfold ctrlUICReg at hspec0
  rw [envOf_forward_compile _ (mulLICReg_touch N j w hj) (mulLICReg_valid N j w hj)] at hspec0
  rw [mulLICReg_eq_wrap_NA, run_append, run_append] at hspec0
  have hcancel : ∀ σ : Asg,
      run (loadG (icNr w) N (w + 1)) (run (loadG (icNr w) N (w + 1)).reverse σ) = σ := by
    intro σ
    have h := run_reverse (fun g hg => hloadV g (List.mem_reverse.mp hg)) σ
    rw [List.reverse_reverse] at h
    exact h
  unfold envRegNA
  calc run (mulLICRegNA j w) (run (loadG (icNr w) N (w + 1)) (envOf (inpRegC w c a v)))
      = run (loadG (icNr w) N (w + 1))
          (run (loadG (icNr w) N (w + 1)).reverse
            (run (mulLICRegNA j w) (run (loadG (icNr w) N (w + 1)) (envOf (inpRegC w c a v))))) :=
        (hcancel _).symm
    _ = run (loadG (icNr w) N (w + 1))
          (envOf (inpRegC w c a (if c then (a ^ (2 ^ j) % N) * v % N else v))) := by
        rw [hspec0]

/-! ## 8. Remaining explicit residuals to `FactoringInUniformBQPOpen` (unused; nothing assumes them) -/

/-- OPEN (Stage 4 Step 3C). Reversible in-circuit post-processing for `FactoringLang`:
    `pairBits` parsing, even / prime-power classical checks, continued-fraction + GCD decoding,
    and recursive splitting to set a single decision qubit (`DecidesQuantum`). -/
def ReversiblePostProcOpen : Prop :=
  ∃ f : QuantumFamily,
    PolyBounded (fun n => (f n).ancillas) ∧
    PolyBounded (fun n => (f n).gates.length) ∧
    DecidesQuantum f FactoringLang

/-- OPEN (Stage 4 Step 3D). Polynomial-time `RM.Stmt` emitter producing
    `encodeQuantumCircuit (f n)` for a deciding factoring family `f`, closing
    `FactoringInUniformBQPOpen` via `polyTime_of_rm`. -/
def RMEmitterFactorOpen : Prop :=
  ∃ f : QuantumFamily,
    PUniformQuantum f ∧
    PolyBounded (fun n => (f n).ancillas) ∧
    PolyBounded (fun n => (f n).gates.length) ∧
    DecidesQuantum f FactoringLang

end PolySize
end Stage4
end PvsBQP
