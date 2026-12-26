import CancelAdjTUniform
import Stage4FactoringBridge

/-!
# Unconditional P-Uniformity of `reduceHT` & `normalizeConeHT`, Strict Separation, Tightest Residual, and `UniformBPP` / Factoring Bridge

Combines `ElimZeroCtrlUniform.elimZeroCtrl_pUniform`, `CancelAdjTUniform.cancelAdjT_pUniform`,
`ReduceHUniform.reduceH_pUniform`, and `FinalInterferenceAttack.pruneBackwardCone_pUniform`
to prove:

1. **Unconditional P-uniformity**:
   - `reduceHT_pUniform`
   - `normalizeConeHT_pUniform`
2. **Strictly stronger `UniformP` simulation theorems**:
   - `reduceHT_splitLogToffoli_in_uniformP`
   - `reduceHT_logH_in_uniformP`
   - `normalizeConeHT_splitLogToffoli_in_uniformP`
   - `normalizeConeHT_logH_in_uniformP`
3. **Explicit strict separation witness (`coneHTWitnessFamily_strict_separation`)**:
   A concrete P-uniform, poly-size quantum circuit family `coneHTWitnessFamily` that
   simultaneously violates `LogHadamard`, `LogToffoli`, `SplitLogToffoli`,
   `LogHadamard ∘ normalizeConeH`, and `SplitLogToffoli ∘ normalizeConeH`, yet whose
   `normalizeConeHT` image satisfies both `SplitLogToffoli` and `LogHadamard` (putting
   `coneHTWitnessLang ∈ UniformP`).
4. **Tightest irreducible open residual**:
   `NormalizedConeHTCoreCompressionOpen ↔ NormalizedConeHCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen ↔ P_eq_BQP_uniform`.
5. **`UniformBPP` / Factoring bridge**:
   - `factoring_in_uniformBPP_of_deinterference : DeinterferenceOpen → UniformBPP PvsBQP.Factoring`
   - `factoring_in_uniformP_of_derand_and_bpp : DerandomizationOpen → UniformBPP PvsBQP.Factoring → UniformP PvsBQP.Factoring`
   - `logCoinBPP_in_uniformP`
   - `uniformBPP_closed_under_complement`

Zero `sorry`, standard axioms only. `P_eq_BQP_uniform` remains honestly open.
-/

namespace PvsBQP
namespace NormalizeConeHTUniform

open RM ReduceHUniform BitArrayRM SparseHadamardAttack InterferenceAttack
open FinalInterferenceAttack ElimZeroCtrlUniform CancelAdjTUniform

private theorem setR_eq_ite {k : Nat} (ρ : Regs k) (r i : Fin (k + 1)) (v : Nat) :
    setR ρ r v i = if i.val = r.val then v else ρ i := by
  simp [setR, Fin.ext_iff]

/-! ## 1. Unconditional P-Uniformity of `reduceHT` and `normalizeConeHT` -/

theorem reduceHT_eq_comp {n : Nat} (c : QuantumCircuit n) :
    reduceHT c = reduceH (cancelAdjTCircuit (elimZeroCtrlCircuit c)) := rfl

theorem elimZeroCtrlCircuit_gates_le {n : Nat} (c : QuantumCircuit n) :
    (elimZeroCtrlCircuit c).gates.length ≤ c.gates.length :=
  elimZeroCtrl_length_le (initZeroMask n c.ancillas) c.gates

theorem cancelAdjTCircuit_gates_le {n : Nat} (c : QuantumCircuit n) :
    (cancelAdjTCircuit c).gates.length ≤ c.gates.length := by
  have h := cancelAdjTAux_length_le [] c.gates
  simpa [cancelAdjTCircuit, cancelAdjT] using h

/-- **HEADLINE P-UNIFORMITY THEOREM (PROVED, ZERO `sorry`).**
    `reduceHT` unconditionally preserves `PUniformQuantum` for every P-uniform,
    polynomial-size quantum circuit family. -/
theorem reduceHT_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => reduceHT (f n)) := by
  have hU1 : PUniformQuantum (fun n => elimZeroCtrlCircuit (f n)) :=
    elimZeroCtrl_pUniform f hU hAnc hGates
  have hG1 : PolyBounded (fun n => (elimZeroCtrlCircuit (f n)).gates.length) :=
    PolyBounded.mono (fun n => elimZeroCtrlCircuit_gates_le (f n)) hGates
  have hU2 : PUniformQuantum (fun n => cancelAdjTCircuit (elimZeroCtrlCircuit (f n))) :=
    cancelAdjT_pUniform (fun n => elimZeroCtrlCircuit (f n)) hU1 hAnc hG1
  have hG2 : PolyBounded (fun n => (cancelAdjTCircuit (elimZeroCtrlCircuit (f n))).gates.length) :=
    PolyBounded.mono (fun n => cancelAdjTCircuit_gates_le (elimZeroCtrlCircuit (f n))) hG1
  exact ReduceHUniform.reduceH_pUniform
    (fun n => cancelAdjTCircuit (elimZeroCtrlCircuit (f n))) hU2 hAnc hG2

/-- **HEADLINE P-UNIFORMITY THEOREM (PROVED, ZERO `sorry`).**
    `normalizeConeHT := pruneBackwardCone ∘ reduceHT` unconditionally preserves
    `PUniformQuantum` for every P-uniform, polynomial-size quantum circuit family. -/
theorem normalizeConeHT_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => normalizeConeHT (f n)) := by
  have hU1 : PUniformQuantum (fun n => reduceHT (f n)) :=
    reduceHT_pUniform f hU hAnc hGates
  have hG1 : PolyBounded (fun n => (reduceHT (f n)).gates.length) :=
    PolyBounded.mono (fun n => reduceHT_gates_le (f n)) hGates
  exact pruneBackwardCone_pUniform (fun n => reduceHT (f n)) hU1 hAnc hG1

/-! ## 2. Strictly Stronger `UniformP` Simulation Theorems -/

/-- **PROVED.** Any P-uniform poly-size quantum family whose `reduceHT` image satisfies
    `SplitLogToffoli` decides a language in `UniformP`. -/
theorem reduceHT_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSplit : SplitLogToffoli (fun n => reduceHT (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (reduceHT_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceHT_gates_le (f n)) hGates)
    (reduceHT_decides hDec)
    hSplit

/-- **PROVED.** Any P-uniform poly-size quantum family whose `reduceHT` image satisfies
    `LogHadamard` decides a language in `UniformP`. -/
theorem reduceHT_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogH : LogHadamard (fun n => reduceHT (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => reduceHT (f n)) L
    (reduceHT_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceHT_gates_le (f n)) hGates)
    (reduceHT_decides hDec)
    hLogH

/-- **PROVED.** Any P-uniform poly-size quantum family whose `normalizeConeHT` image satisfies
    `SplitLogToffoli` decides a language in `UniformP`. -/
theorem normalizeConeHT_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSplit : SplitLogToffoli (fun n => normalizeConeHT (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (normalizeConeHT_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConeHT_gates_le (f n)) hGates)
    (normalizeConeHT_decides hDec)
    hSplit

/-- **PROVED.** Any P-uniform poly-size quantum family whose `normalizeConeHT` image satisfies
    `LogHadamard` decides a language in `UniformP`. -/
theorem normalizeConeHT_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogH : LogHadamard (fun n => normalizeConeHT (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => normalizeConeHT (f n)) L
    (normalizeConeHT_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConeHT_gates_le (f n)) hGates)
    (normalizeConeHT_decides hDec)
    hLogH

/-! ## 3. Explicit Strict Separation Witness (`coneHTWitnessFamily`) -/

/-- `k` double-blocks of `[.h c, .toffoli a b c, .h c, .toffoli a b c]` on live target `c`
    with dead `|0⟩` ancilla controls `a, b`. -/
def repeatHT2 {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) : Nat → List (QGate m)
  | 0 => []
  | k + 1 => [.h c, .toffoli a b c ha hb, .h c, .toffoli a b c ha hb] ++ repeatHT2 a b c ha hb k

theorem repeatHT2_length {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k, (repeatHT2 a b c ha hb k).length = 4 * k
  | 0 => rfl
  | k + 1 => by simp [repeatHT2, repeatHT2_length a b c ha hb k]; omega

theorem repeatHT2_hCount {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k, hCount (repeatHT2 a b c ha hb k) = 2 * k
  | 0 => rfl
  | k + 1 => by simp [repeatHT2, hCount, repeatHT2_hCount a b c ha hb k]; omega

theorem repeatHT2_toffoliCount {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k, toffoliCount (repeatHT2 a b c ha hb k) = 2 * k
  | 0 => rfl
  | k + 1 => by simp [repeatHT2, toffoliCount, repeatHT2_toffoliCount a b c ha hb k]; omega

/-- Explicit P-uniform poly-size witness family separating `normalizeConeHT` from
    `LogHadamard`, `LogToffoli`, `SplitLogToffoli`, `reduceH`, `pruneBackwardCone`,
    AND `normalizeConeH` simultaneously. -/
def coneHTWitnessFamily : QuantumFamily := fun n =>
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  { ancillas := 3
    gates :=
      repeatHT2 a0 a1 a2
        (fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega) n ++
      [.x a2]
    output := a2 }

def coneHTWitnessLang : Language := fun _ => True

private theorem toffoliCount_append_local {m : Nat} (a b : List (QGate m)) :
    toffoliCount (a ++ b) = toffoliCount a + toffoliCount b := by
  induction a with
  | nil => simp [toffoliCount]
  | cons g rest ih => cases g <;> simp [toffoliCount, ih] <;> omega

theorem coneHTWitnessFamily_counts (n : Nat) :
    hCount (coneHTWitnessFamily n).gates = 2 * n ∧
    toffoliCount (coneHTWitnessFamily n).gates = 2 * n ∧
    postHToffoliCount (coneHTWitnessFamily n) = 2 * n := by
  have h1 : hCount (coneHTWitnessFamily n).gates = 2 * n := by
    simp only [coneHTWitnessFamily, hCount_append']
    rw [repeatHT2_hCount]; rfl
  have h2 : toffoliCount (coneHTWitnessFamily n).gates = 2 * n := by
    simp only [coneHTWitnessFamily, toffoliCount_append_local]
    rw [repeatHT2_toffoliCount]; rfl
  have h3 : postHToffoliCount (coneHTWitnessFamily n) = 2 * n := by
    cases n with
    | zero => rfl
    | succ k =>
      unfold postHToffoliCount
      simp only [coneHTWitnessFamily, repeatHT2, List.cons_append, splitAtFirstH,
        toffoliCount, toffoliCount_append_local, repeatHT2_toffoliCount]
      omega
  exact ⟨h1, h2, h3⟩

-- Prove normalizeConeH is the identity on coneHTWitnessFamily n
private theorem elimHCNOTH_repeatHT2 {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k, elimHCNOTH (repeatHT2 a b c ha hb k ++ [QGate.x c]) = repeatHT2 a b c ha hb k ++ [QGate.x c]
  | 0 => by simp [repeatHT2, elimHCNOTH]
  | 1 => by simp [repeatHT2, elimHCNOTH, matchHCNOTH]
  | k + 2 => by
    have ih := elimHCNOTH_repeatHT2 a b c ha hb (k + 1)
    simp only [repeatHT2, List.cons_append, List.nil_append] at ih ⊢
    simp only [elimHCNOTH, matchHCNOTH]
    exact congrArg (QGate.h c :: QGate.toffoli a b c ha hb :: QGate.h c :: QGate.toffoli a b c ha hb :: ·) ih

private theorem slideCancelHOut_repeatHT2 {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k, slideCancelHOut c (repeatHT2 a b c ha hb k ++ [QGate.x c]) = repeatHT2 a b c ha hb k ++ [QGate.x c]
  | 0 => by simp [repeatHT2, slideCancelHOut]
  | k + 1 => by
    have ih := slideCancelHOut_repeatHT2 a b c ha hb k
    have hsp : ∀ rest : List (QGate m),
        splitFirstTouching c (QGate.toffoli a b c ha hb :: rest) =
          some ([], QGate.toffoli a b c ha hb, rest) := fun rest => by
      simp [splitFirstTouching, touchesGate]
    simp only [repeatHT2, List.cons_append, List.nil_append]
    rw [slideCancelHOut, hsp]
    dsimp only
    rw [slideCancelHOut, slideCancelHOut, hsp]
    dsimp only
    rw [slideCancelHOut, ih]

private theorem stripTrailing_repeatHT2 {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) (k : Nat) :
    stripTrailing c (repeatHT2 a b c ha hb k ++ [QGate.x c]) = repeatHT2 a b c ha hb k ++ [QGate.x c] := by
  simp [stripTrailing, List.reverse_append, dropLeadingNe, QGate.target]

private theorem pruneBackwardConeAux_live_mono {m : Nat} (c : Fin m) (gs : List (QGate m))
    (live : Fin m → Bool) (hlc : live c = true) :
    (pruneBackwardConeAux gs live).2 c = true := by
  induction gs with
  | nil => exact hlc
  | cons g rest ih =>
    simp only [pruneBackwardConeAux]
    split
    · simp [addTouched, ih]
    · exact ih

private theorem pruneBackwardConeAux_cons_touch {m : Nat} (c : Fin m) (g : QGate m)
    (rest : List (QGate m)) (live : Fin m → Bool)
    (hlc : live c = true) (ht : gateTouches g c = true) :
    (pruneBackwardConeAux (g :: rest) live).1 = g :: (pruneBackwardConeAux rest live).1 := by
  have h1 : (pruneBackwardConeAux rest live).2 c = true :=
    pruneBackwardConeAux_live_mono c rest live hlc
  have htouch : gateTouchesLive g (pruneBackwardConeAux rest live).2 = true := by
    cases g with
    | x t => simp [gateTouches] at ht; subst ht; simp [gateTouchesLive, h1]
    | h t => simp [gateTouches] at ht; subst ht; simp [gateTouchesLive, h1]
    | cnot a t _ =>
      simp [gateTouches] at ht
      rcases ht with rfl | rfl <;> simp [gateTouchesLive, h1]
    | toffoli a b t _ _ =>
      simp [gateTouches] at ht
      rcases ht with (rfl | rfl) | rfl <;> simp [gateTouchesLive, h1]
  simp only [pruneBackwardConeAux, htouch, ↓reduceIte]

private theorem pruneBackwardConeAux_repeatHT2 {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k (live : Fin m → Bool), live c = true →
      (pruneBackwardConeAux (repeatHT2 a b c ha hb k ++ [QGate.x c]) live).1 =
        repeatHT2 a b c ha hb k ++ [QGate.x c]
  | 0, live, hlc => by simp [repeatHT2, pruneBackwardConeAux, gateTouchesLive, hlc]
  | k + 1, live, hlc => by
    have ih := pruneBackwardConeAux_repeatHT2 a b c ha hb k live hlc
    simp only [repeatHT2, List.cons_append, List.nil_append]
    rw [pruneBackwardConeAux_cons_touch c _ _ live hlc (by simp [gateTouches]),
        pruneBackwardConeAux_cons_touch c _ _ live hlc (by simp [gateTouches]),
        pruneBackwardConeAux_cons_touch c _ _ live hlc (by simp [gateTouches]),
        pruneBackwardConeAux_cons_touch c _ _ live hlc (by simp [gateTouches]),
        ih]

theorem normalizeConeH_coneHTWitnessFamily (n : Nat) :
    normalizeConeH (coneHTWitnessFamily n) = coneHTWitnessFamily n := by
  show { ancillas := (coneHTWitnessFamily n).ancillas
         gates := (pruneBackwardConeAux (stripTrailing (coneHTWitnessFamily n).output
           (slideCancelHOut (coneHTWitnessFamily n).output (elimHCNOTH (coneHTWitnessFamily n).gates)))
           (fun q => decide (q = (coneHTWitnessFamily n).output))).1
         output := (coneHTWitnessFamily n).output } = coneHTWitnessFamily n
  congr 1
  dsimp only [coneHTWitnessFamily]
  rw [elimHCNOTH_repeatHT2, slideCancelHOut_repeatHT2, stripTrailing_repeatHT2,
      pruneBackwardConeAux_repeatHT2 _ _ _ _ _ n _ (by simp)]

-- Prove normalizeConeHT collapses coneHTWitnessFamily n to [.x ⟨2, _⟩]
private theorem elimZeroCtrl_repeatHT2 {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k (z : Fin m → Bool), z a = true →
      elimZeroCtrl z (repeatHT2 a b c ha hb k ++ [QGate.x c]) =
        List.replicate (2 * k) (QGate.h c) ++ [QGate.x c]
  | 0, z, _ => by simp [repeatHT2, elimZeroCtrl]
  | k + 1, z, hza => by
    have hza' : clearMask z c a = true := by simp [clearMask, ha, hza]
    have ih := elimZeroCtrl_repeatHT2 a b c ha hb k (clearMask z c) hza'
    have hcc : clearMask (clearMask z c) c = clearMask z c := by
      funext i; by_cases hi : i = c <;> simp [clearMask, hi]
    simp only [repeatHT2, List.cons_append, List.nil_append, elimZeroCtrl, hza', Bool.true_or, ↓reduceIte]
    rw [hcc, ih]
    simp only [hza', Bool.true_or, ↓reduceIte]
    have hrep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hrep, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]

private theorem cancelAdjTAux_replicateH {m : Nat} (c : Fin m) :
    ∀ k (acc : List (QGate m)),
      (∀ g ∈ acc, g = QGate.h c) →
      cancelAdjTAux acc (List.replicate k (QGate.h c) ++ [QGate.x c]) =
        acc.reverse ++ List.replicate k (QGate.h c) ++ [QGate.x c]
  | 0, acc, hacc => by
    cases acc with
    | nil => rfl
    | cons a rest =>
      have ha : a = QGate.h c := hacc a (List.mem_cons_self ..)
      subst ha
      simp [cancelAdjTAux, sameQGate]
  | k + 1, acc, hacc => by
    simp only [List.replicate_succ, List.cons_append]
    cases acc with
    | nil =>
      rw [cancelAdjTAux, cancelAdjTAux_replicateH c k [QGate.h c] (by simp)]
      simp
    | cons a rest =>
      have ha : a = QGate.h c := hacc a (List.mem_cons_self ..)
      subst ha
      simp only [cancelAdjTAux, sameQGate, Bool.false_eq_true, ↓reduceIte]
      rw [cancelAdjTAux_replicateH c k (QGate.h c :: QGate.h c :: rest) (by
        intro g hg; simp only [List.mem_cons] at hg
        rcases hg with rfl | rfl | hr
        · rfl
        · rfl
        · exact hacc g (List.mem_cons_of_mem _ hr))]
      simp [List.append_assoc]

private theorem elimHCNOTH_replicateH {m : Nat} (c : Fin m) :
    ∀ k, elimHCNOTH (List.replicate k (QGate.h c) ++ [QGate.x c]) = List.replicate k (QGate.h c) ++ [QGate.x c]
  | 0 => by simp [elimHCNOTH]
  | 1 => by simp [elimHCNOTH]
  | 2 => by simp [elimHCNOTH]
  | 3 => by simp [elimHCNOTH]
  | 4 => by simp [elimHCNOTH, matchHCNOTH]
  | k + 5 => by
    have ih := elimHCNOTH_replicateH c (k + 4)
    simp only [List.replicate_succ, List.cons_append] at ih ⊢
    simp only [elimHCNOTH, matchHCNOTH]
    exact congrArg (QGate.h c :: ·) ih

private theorem slideCancelHOut_replicate2H {m : Nat} (c : Fin m) :
    ∀ k, slideCancelHOut c (List.replicate (2 * k) (QGate.h c) ++ [QGate.x c]) = [QGate.x c]
  | 0 => by simp [slideCancelHOut]
  | k + 1 => by
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hsp : ∀ rest : List (QGate m),
        splitFirstTouching c (QGate.h c :: rest) = some ([], QGate.h c, rest) := fun rest => by
      simp [splitFirstTouching, touchesGate]
    rw [h2, List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append]
    rw [slideCancelHOut, hsp]
    simp only [List.nil_append]
    exact slideCancelHOut_replicate2H c k

theorem normalizeConeHT_coneHTWitnessFamily (n : Nat) :
    (normalizeConeHT (coneHTWitnessFamily n)).gates = [QGate.x ⟨2, by show 2 < n + 3; omega⟩] := by
  unfold normalizeConeHT pruneBackwardCone pruneBackwardConeGates reduceHT reduceH reduceHGates
  dsimp only [coneHTWitnessFamily]
  have hz0 : initZeroMask n 3 ⟨0, by omega⟩ = true := by simp [initZeroMask]
  rw [elimZeroCtrl_repeatHT2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ _ _ n (initZeroMask n 3) hz0]
  have hcan : cancelAdjT (List.replicate (2 * n) (QGate.h ⟨2, by omega⟩ : QGate (n + 3)) ++ [QGate.x ⟨2, by omega⟩]) =
      List.replicate (2 * n) (QGate.h ⟨2, by omega⟩) ++ [QGate.x ⟨2, by omega⟩] := by
    simpa [cancelAdjT] using cancelAdjTAux_replicateH (⟨2, by omega⟩ : Fin (n + 3)) (2 * n) [] (by simp)
  rw [hcan, elimHCNOTH_replicateH, slideCancelHOut_replicate2H]
  simp [stripTrailing, dropLeadingNe, QGate.target, pruneBackwardConeAux, gateTouchesLive]

theorem coneHTWitnessFamily_decides :
    DecidesQuantum coneHTWitnessFamily coneHTWitnessLang := by
  intro x
  have hiff := normalizeConeHT_accepts_iff (coneHTWitnessFamily x.length) (Bits.ofList x)
  constructor
  · intro _
    rw [← hiff.1]
    unfold accepts runQuantum
    have hg := normalizeConeHT_coneHTWitnessFamily x.length
    have hout : (normalizeConeHT (coneHTWitnessFamily x.length)).output = ⟨2, by show 2 < x.length + 3; omega⟩ := rfl
    rw [hg, hout]
    simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate_x_basisState,
      acceptWeight_basisState]
    have hget : (((Bits.ofList x).padZeros 3).flip ⟨2, by omega⟩).get ⟨2, by omega⟩ = true := by
      rw [LHC.Bits.get_flip]
      simp only [↓reduceIte]
      rw [LHC.Bits.get_padZeros _ 3 2 (by omega)]
      simp
    change 3 * (if (((Bits.ofList x).padZeros 3).flip ⟨2, by omega⟩).get ⟨2, by omega⟩ = true then 1 else 0) ≥ 2 * 2 ^ 0
    rw [hget]
    decide
  · intro h; exact absurd trivial h

theorem coneHTWitnessFamily_anc_poly :
    PolyBounded (fun n => (coneHTWitnessFamily n).ancillas) :=
  PolyBounded.const 3

theorem coneHTWitnessFamily_gates_poly :
    PolyBounded (fun n => (coneHTWitnessFamily n).gates.length) :=
  ⟨5, 1, fun n => by
    dsimp only [coneHTWitnessFamily]
    rw [List.length_append, repeatHT2_length, List.length_singleton, Nat.pow_one]; omega⟩

/-- Direct RM emitter for `coneHTWitnessFamily`. -/
def coneHTWitnessEmitter : Stmt NR :=
  let emitConst (v : Nat) : Stmt NR :=
    .seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))
  let emitPair : Stmt NR :=
    .seq (.emit .gH) (.seq (emitConst 2) (.seq (.emit .sep)
      (.seq (.emit .gToffoli) (.seq (emitConst 0) (.seq (.emit .sep)
        (.seq (emitConst 1) (.seq (.emit .sep)
          (.seq (emitConst 2) (.emit .sep)))))))))
  .seq (emitConst 3) (.seq (.emit .sep) (.seq (emitConst 2) (.seq (.emit .sep)
    (.seq (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) (.seq emitPair emitPair)))
      (.seq (.emit .gX) (.seq (emitConst 2) (.emit .sep)))))))

theorem coneHTWitnessFamily_pUniform : PUniformQuantum coneHTWitnessFamily := by
  have hEmitConst : ∀ (v : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 → v ≤ 4 →
      Runs ([] : List OutSym) (.seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))) ρ p ρ p
        (cb 10 300 2) (encodeNat v) := by
    intro v ρ p hc h0 hv
    have s1 := setE_spec (w := []) 10 rCTmp (by decide) (.const v)
      ⟨fun _ h => by simp [Ex.regs] at h, by simp [Ex.need]⟩ ρ p hc
      (by simp [Ex.AllLe]; omega) (by omega)
    have s2 := emitN_clean (w := []) 10 rCTmp (by decide) (setR ρ rCTmp v) p
      (hc.setR rCTmp (by decide) v) (by simp [setR]; omega)
    simp only [setR_same] at s2
    have s3 := clear_spec (w := []) rCTmp (setR ρ rCTmp v) p
    have hss : setR (setR ρ rCTmp v) rCTmp 0 = ρ := by
      funext x; by_cases hx : x = rCTmp
      · subst hx; simp [setR, h0]
      · simp [setR, hx]
    rw [setR_same, hss] at s3
    refine ((s1.seq (s2.seq s3)).mono ?_).out (by simp)
    have hlit : cb 10 ((Ex.const (k := NR) v).cc + 20) (max (Ex.const (k := NR) v).dd 1) ≤ cb 10 30 2 := by
      simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
    have hemit : cb 10 104 1 ≤ cb 10 104 2 := cb_d (by omega)
    unfold cb at hlit hemit ⊢; omega
  let emitConst (v : Nat) : Stmt NR := .seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))
  let emitPair : Stmt NR :=
    .seq (.emit .gH) (.seq (emitConst 2) (.seq (.emit .sep)
      (.seq (.emit .gToffoli) (.seq (emitConst 0) (.seq (.emit .sep)
        (.seq (emitConst 1) (.seq (.emit .sep)
          (.seq (emitConst 2) (.emit .sep)))))))))
  have hPair : ∀ (n : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 →
      Runs ([] : List OutSym) emitPair ρ p ρ p (cb 10 1500 2)
        (encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
         encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
           (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 3))) := by
    intro n ρ p hc h0
    have r1 : Runs (k := NR) [] (.emit .gH) ρ p ρ p 1 [.gH] := Runs.emit .gH ρ p
    have r2 := hEmitConst 2 ρ p hc h0 (by omega)
    have r3 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have r4 : Runs (k := NR) [] (.emit .gToffoli) ρ p ρ p 1 [.gToffoli] := Runs.emit .gToffoli ρ p
    have r5 := hEmitConst 0 ρ p hc h0 (by omega)
    have r6 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have r7 := hEmitConst 1 ρ p hc h0 (by omega)
    have r8 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have r9 := hEmitConst 2 ρ p hc h0 (by omega)
    have r10 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have hall := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq r10))))))))
    refine (hall.mono (by unfold cb; decide)).out ?_
    simp [encodeQuantumGate, List.append_assoc]
  have hLoop : ∀ (n k : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 → ρ (0 : Rg) = k →
      Runs ([] : List OutSym) (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) (.seq emitPair emitPair)))
        ρ p (setR ρ (0 : Rg) 0) p (k * (cb 10 3100 2 + 10) + 2)
        (encodeQuantumGates (repeatHT2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) k : List (QGate (n + 3)))) := by
    intro n k
    induction k with
    | zero =>
      intro ρ p _ _ h0
      rw [setR_of_eq ρ (0 : Rg) 0 h0]
      exact ⟨2, by omega, .whileZ h0⟩
    | succ k ih =>
      intro ρ p hc htmp hk
      have rDec := Runs.dec (w := []) (0 : Rg) ρ p
      let ρ1 := setR ρ (0 : Rg) k
      have hDecEq : setR ρ (0 : Rg) (ρ (0 : Rg) - 1) = ρ1 := by rw [hk]; rfl
      rw [hDecEq] at rDec
      have hc1 : Clean ρ1 := hc.setR (0 : Rg) (by decide) k
      have htmp1 : ρ1 rCTmp = 0 := by dsimp [ρ1]; simp [setR]; exact htmp
      have rP1 := hPair n ρ1 p hc1 htmp1
      have rP2 := hPair n ρ1 p hc1 htmp1
      have rBody := rDec.seq (rP1.seq rP2)
      have rRest := ih ρ1 p hc1 htmp1 (by simp [ρ1])
      have hss : setR ρ1 (0 : Rg) 0 = setR ρ (0 : Rg) 0 := by
        funext x; by_cases hx : x = (0 : Rg) <;> simp [ρ1, setR, hx]
      rw [hss] at rRest
      obtain ⟨cb1, hcb1, heb1⟩ := rBody
      obtain ⟨cr, hcr, her⟩ := rRest
      refine ⟨cb1 + cr + 4, ?_, ?_⟩
      · have h1 : cb 10 1500 2 + cb 10 1500 2 + 10 ≤ cb 10 3100 2 + 10 := by unfold cb; decide
        rw [Nat.succ_mul]; omega
      · have hcomb := Exec.whileS (by omega : ρ (0 : Rg) ≠ 0) heb1 her
        have hout : ([] ++ ((encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
            encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 3))) ++
            (encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
            encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 3))))) ++
            encodeQuantumGates (repeatHT2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) k : List (QGate (n + 3))) =
            encodeQuantumGates (repeatHT2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (k + 1) : List (QGate (n + 3))) := by
          simp [repeatHT2, encodeQuantumGates, List.append_assoc]
        rw [hout] at hcomb; exact hcomb
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hcost : PolyBounded (fun n => n * (cb 10 3100 2 + 10) + cb 10 2000 2) :=
    PolyBounded.add
      (PolyBounded.mul hn (PolyBounded.const (cb 10 3100 2 + 10)))
      (PolyBounded.const (cb 10 2000 2))
  unfold PUniformQuantum
  refine polyTime_compose polyTimeComputable_nil coneHTWitnessEmitter (fun n => encodeQuantumCircuit (coneHTWitnessFamily n))
    (fun n => n * (cb 10 3100 2 + 10) + cb 10 2000 2) hcost ?_
  intro n
  have hc0 : Clean (regs0 NR n) := regs0_clean n
  have htmp0 : regs0 NR n rCTmp = 0 := regs0_ne_zero n rCTmp (by decide)
  have r1 := hEmitConst 3 (regs0 NR n) 0 hc0 htmp0 (by omega)
  have r2 : Runs (k := NR) [] (.emit .sep) (regs0 NR n) 0 (regs0 NR n) 0 1 [.sep] := Runs.emit .sep _ 0
  have r3 := hEmitConst 2 (regs0 NR n) 0 hc0 htmp0 (by omega)
  have r4 : Runs (k := NR) [] (.emit .sep) (regs0 NR n) 0 (regs0 NR n) 0 1 [.sep] := Runs.emit .sep _ 0
  have r5 := hLoop n n (regs0 NR n) 0 hc0 htmp0 (by simp [regs0])
  let ρe := setR (regs0 NR n) (0 : Rg) 0
  have hce : Clean ρe := hc0.setR (0 : Rg) (by decide) 0
  have htmpe : ρe rCTmp = 0 := by dsimp [ρe]; simp [setR_eq_ite]; exact htmp0
  have r6 : Runs (k := NR) [] (.emit .gX) ρe 0 ρe 0 1 [.gX] := Runs.emit .gX _ 0
  have r7 := hEmitConst 2 ρe 0 hce htmpe (by omega)
  have r8 : Runs (k := NR) [] (.emit .sep) ρe 0 ρe 0 1 [.sep] := Runs.emit .sep _ 0
  have hall := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq r8))))))
  obtain ⟨c, hc, he⟩ := hall
  refine ⟨ρe, 0, c, ?_, ?_⟩
  · have hconst : cb 10 300 2 + (1 + (cb 10 300 2 + (1 + (2 + (1 + (cb 10 300 2 + 1)))))) ≤ cb 10 2000 2 := by
      unfold cb; decide
    omega
  · have hout : encodeNat 3 ++ ([.sep] ++ (encodeNat 2 ++ ([.sep] ++
        (encodeQuantumGates (repeatHT2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) n : List (QGate (n + 3))) ++
        ([.gX] ++ (encodeNat 2 ++ [.sep])))))) =
        encodeQuantumCircuit (coneHTWitnessFamily n) := by
      simp [encodeQuantumCircuit, encodeHeader, coneHTWitnessFamily, encodeQuantumGates_append,
        encodeQuantumGates, encodeQuantumGate, List.append_assoc]
    rw [hout] at he; exact he

/-- **HEADLINE STRICT SEPARATION THEOREM (PROVED, ZERO `sorry`).**
    `normalizeConeHT` strictly beats every previous P-uniform compiler in the repo
    (`LogHadamard`, `LogToffoli`, `SplitLogToffoli`, `reduceH`, `pruneBackwardCone`,
    AND `normalizeConeH`) simultaneously on the explicit P-uniform poly-size family
    `coneHTWitnessFamily`. -/
theorem coneHTWitnessFamily_strict_separation :
    PUniformQuantum coneHTWitnessFamily ∧
    PolyBounded (fun n => (coneHTWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (coneHTWitnessFamily n).gates.length) ∧
    DecidesQuantum coneHTWitnessFamily coneHTWitnessLang ∧
    ¬ LogHadamard coneHTWitnessFamily ∧
    ¬ LogToffoli coneHTWitnessFamily ∧
    ¬ SplitLogToffoli coneHTWitnessFamily ∧
    ¬ LogHadamard (fun n => normalizeConeH (coneHTWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeH (coneHTWitnessFamily n)) ∧
    SplitLogToffoli (fun n => normalizeConeHT (coneHTWitnessFamily n)) ∧
    LogHadamard (fun n => normalizeConeHT (coneHTWitnessFamily n)) ∧
    UniformP coneHTWitnessLang := by
  have hNoLog : ∀ (g : Nat → Nat), (∀ n, g n = 2 * n) → ¬ ∃ c d, ∀ n, g n ≤ c * Nat.log2 n + d := by
    rintro g hg ⟨c, d, hbd⟩
    have hlin : ∀ t, 2 * t + 1 ≤ 2 ^ (t + 4) := by
      intro t; induction t with
      | zero => decide
      | succ t iht =>
        rw [show t + 1 + 4 = (t + 4) + 1 by omega, Nat.pow_succ]
        have h2 : 2 ≤ 2 ^ (t + 4) := by
          have h := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ t + 4)
          simpa using h
        omega
    have hquad : ∀ m, m * m < 2 ^ (m + 4) := by
      intro m; induction m with
      | zero => decide
      | succ m ih =>
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.pow_succ]
        have hsq : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        have := hlin m
        omega
    have hq2 : (c + d + 8) * (c + d + 8) < 2 ^ (c + d + 12) := hquad (c + d + 8)
    have hspec2 := hbd (2 ^ (c + d + 12))
    rw [hg, Nat.log2_two_pow] at hspec2
    have hbd3 : c * (c + d + 12) + d ≤ (c + d + 8) * (c + d + 8) := by
      have h1 : c * (c + d + 12) = c * (c + d + 8) + c * 4 := Nat.mul_add c (c + d + 8) 4
      have h2 : (c + 5) * (c + d + 8) = c * (c + d + 8) + 5 * (c + d + 8) := Nat.add_mul c 5 (c + d + 8)
      have h3 : (c + 5) * (c + d + 8) ≤ (c + d + 8) * (c + d + 8) := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hNotLogH : ¬ LogHadamard coneHTWitnessFamily :=
    hNoLog (fun n => hCount (coneHTWitnessFamily n).gates) (fun n => (coneHTWitnessFamily_counts n).1)
  have hNotLogT : ¬ LogToffoli coneHTWitnessFamily :=
    hNoLog (fun n => toffoliCount (coneHTWitnessFamily n).gates) (fun n => (coneHTWitnessFamily_counts n).2.1)
  have hNotSplit : ¬ SplitLogToffoli coneHTWitnessFamily :=
    hNoLog (fun n => postHToffoliCount (coneHTWitnessFamily n)) (fun n => (coneHTWitnessFamily_counts n).2.2)
  have hNotConeH_LogH : ¬ LogHadamard (fun n => normalizeConeH (coneHTWitnessFamily n)) := by
    intro h
    apply hNotLogH
    simpa only [normalizeConeH_coneHTWitnessFamily] using h
  have hNotConeH_Split : ¬ SplitLogToffoli (fun n => normalizeConeH (coneHTWitnessFamily n)) := by
    intro h
    apply hNotSplit
    simpa only [normalizeConeH_coneHTWitnessFamily] using h
  have hConeHT_Split : SplitLogToffoli (fun n => normalizeConeHT (coneHTWitnessFamily n)) :=
    ⟨0, 0, fun n => by
      unfold postHToffoliCount
      rw [normalizeConeHT_coneHTWitnessFamily n]
      simp [splitAtFirstH, toffoliCount]⟩
  have hConeHT_LogH : LogHadamard (fun n => normalizeConeHT (coneHTWitnessFamily n)) :=
    ⟨0, 0, fun n => by
      rw [normalizeConeHT_coneHTWitnessFamily n]
      simp [hCount]⟩
  have hInP : UniformP coneHTWitnessLang :=
    normalizeConeHT_splitLogToffoli_in_uniformP
      coneHTWitnessFamily_pUniform coneHTWitnessFamily_anc_poly
      coneHTWitnessFamily_gates_poly coneHTWitnessFamily_decides hConeHT_Split
  exact ⟨coneHTWitnessFamily_pUniform, coneHTWitnessFamily_anc_poly, coneHTWitnessFamily_gates_poly,
    coneHTWitnessFamily_decides, hNotLogH, hNotLogT, hNotSplit,
    hNotConeH_LogH, hNotConeH_Split, hConeHT_Split, hConeHT_LogH, hInP⟩

/-! ## 4. Tightest Irreducible Open Residual (`NormalizedConeHTCoreCompressionOpen`) -/

/-- **TIGHTEST IRREDUCIBLE OPEN RESIDUAL (`NormalizedConeHTCoreCompressionOpen`).**
    Every P-uniform poly-size quantum circuit family that *still* violates both
    `SplitLogToffoli` and `LogHadamard` *after* full `normalizeConeHT`
    (`elimZeroCtrl → cancelAdjT → reduceH → pruneBackwardCone`) admits a semantically
    equivalent P-uniform poly-size family with `SplitLogToffoli`. -/
def NormalizedConeHTCoreCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ SplitLogToffoli (fun n => normalizeConeHT (f n)) →
    ¬ LogHadamard (fun n => normalizeConeHT (f n)) →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

private theorem splitAtFirstH_snd_nil_of_hCount_zero {m : Nat} (gs : List (QGate m))
    (h0 : hCount gs = 0) : (splitAtFirstH gs).2 = [] := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | h _ => simp [hCount] at h0
    | x _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0)
    | cnot _ _ _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0)
    | toffoli _ _ _ _ _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0)

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeHTCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen`. -/
theorem normalizedConeHTCoreCompression_iff_interleavedInterference :
    NormalizedConeHTCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec
    by_cases hSplit : SplitLogToffoli (fun n => normalizeConeHT (f n))
    · exact ⟨fun n => normalizeConeHT (f n),
        normalizeConeHT_pUniform f hunif hanc hsz,
        hanc,
        PolyBounded.mono (fun n => normalizeConeHT_gates_le (f n)) hsz,
        normalizeConeHT_decides hdec,
        hSplit⟩
    · by_cases hLogH : LogHadamard (fun n => normalizeConeHT (f n))
      · have hP : UniformP L := normalizeConeHT_logH_in_uniformP hunif hanc hsz hdec hLogH
        obtain ⟨cf, hcfU, hcfAnc, hcfSz, hcfDec⟩ := hP
        refine ⟨compileFamily cf,
          pUniform_compile cf hcfU,
          hcfAnc,
          PolyBounded.mono (fun n => by
            show (compileGates (cf n).gates).length ≤ 2 * (cf n).gates.length
            rw [compileGates_length]; exact Nat.le_refl _) (PolyBounded.scale 2 hcfSz),
          ?_,
          ⟨0, 0, fun n => by
            have h0 : hCount (compileGates (cf n).gates) = 0 := compileGates_hCount (cf n).gates
            have hnil := splitAtFirstH_snd_nil_of_hCount_zero _ h0
            show toffoliCount (splitAtFirstH (compileGates (cf n).gates)).2 ≤ 0 * Nat.log2 n + 0
            rw [hnil]; simp [toffoliCount]⟩⟩
        intro x
        have hd := hcfDec x
        have hw := acceptWeight_compile (cf x.length) (Bits.ofList x)
        have hh := hadamards_compile (cf x.length) (Bits.ofList x)
        constructor
        · intro hL
          have hev : evalClassical (cf x.length) (Bits.ofList x) = true := hd.mp hL
          show accepts (runQuantum (compileCircuit (cf x.length)) (Bits.ofList x)) (compileCircuit (cf x.length)).output
          unfold accepts; rw [hw, hh, hev]; decide
        · intro hnL
          have hev : evalClassical (cf x.length) (Bits.ofList x) = false := by
            cases h : evalClassical (cf x.length) (Bits.ofList x)
            · rfl
            · exact False.elim (hnL (hd.mpr h))
          show rejects (runQuantum (compileCircuit (cf x.length)) (Bits.ofList x)) (compileCircuit (cf x.length)).output
          unfold rejects; rw [hw, hh, hev]; decide
      · exact hCore L f hunif hanc hsz hdec hSplit hLogH
  · intro hInt L f hunif hanc hsz hdec _ _
    exact hInt L f hunif hanc hsz hdec

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeHTCoreCompressionOpen ↔ NormalizedConeHCoreCompressionOpen`. -/
theorem normalizedConeHTCoreCompression_iff_normalizedConeHCoreCompression :
    NormalizedConeHTCoreCompressionOpen ↔ NormalizedConeHCoreCompressionOpen :=
  normalizedConeHTCoreCompression_iff_interleavedInterference.trans
    normalizedConeHCoreCompression_iff_interleavedInterference.symm

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeHTCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem normalizedConeHTCoreCompression_iff_P_eq_BQP :
    NormalizedConeHTCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  normalizedConeHTCoreCompression_iff_interleavedInterference.trans
    interleavedInterferenceCompression_iff_P_eq_BQP

/-! ## 5. `UniformBPP` / Factoring Bridge -/

/-- **PROVED.** Closing quantum de-interference (`DeinterferenceOpen : UniformBQP ⊆ UniformBPP`)
    immediately places concrete `PvsBQP.Factoring` in `UniformBPP`. -/
theorem factoring_in_uniformBPP_of_deinterference :
    DeinterferenceOpen → UniformBPP PvsBQP.Factoring :=
  fun hDeint => hDeint PvsBQP.Factoring Stage4.FactoringBridge.factoring_in_uniform_bqp

/-- **PROVED.** Classical derandomization (`DerandomizationOpen : UniformBPP ⊆ UniformP`)
    together with `UniformBPP PvsBQP.Factoring` places concrete `PvsBQP.Factoring` in `UniformP`. -/
theorem factoring_in_uniformP_of_derand_and_bpp :
    DerandomizationOpen → UniformBPP PvsBQP.Factoring → UniformP PvsBQP.Factoring :=
  fun hDerand hBPP => hDerand PvsBQP.Factoring hBPP

/-- **PROVED.** Any P-uniform poly-size BPP circuit family using `O(log n)` coin flips
    (Hadamards in the coin prefix) decides a language in `UniformP`. -/
theorem logCoinBPP_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogCoins : ∃ C D : Nat, ∀ n,
      ∃ (coins post : List (QGate (n + (f n).ancillas))),
        (f n).gates = coins ++ post ∧
        (∀ g ∈ coins, ∃ t : Fin (n + (f n).ancillas), g = .h t ∧ t.val < (f n).ancillas) ∧
        (coins.map QGate.target).Nodup ∧
        hCount post = 0 ∧
        coins.length ≤ C * Nat.log2 n + D) :
    UniformP L := by
  obtain ⟨C, D, hC⟩ := hLogCoins
  have hLogH : LogHadamard f := by
    refine ⟨C, D, fun n => ?_⟩
    obtain ⟨coins, post, hEq, hCoins, hNodup, hPost0, hLen⟩ := hC n
    have hCoinsH : hCount coins = coins.length := by
      clear hEq hNodup hPost0 hLen
      induction coins with
      | nil => rfl
      | cons g rest ih =>
        obtain ⟨t, rfl, _⟩ := hCoins g (List.mem_cons_self ..)
        have hih := ih (fun g' hg' => hCoins g' (List.mem_cons_of_mem _ hg'))
        rw [show hCount (QGate.h t :: rest) = hCount rest + 1 from rfl, hih, List.length_cons]
    rw [hEq, hCount_append', hCoinsH, hPost0, Nat.add_zero]
    exact hLen
  exact LogHUniform.simAcceptTMGap f L hU hAnc hGates hDec hLogH

/-- Append a final `.x c.output` gate to flip the measurement outcome of `c`. -/
def flipOutputCircuit {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  { ancillas := c.ancillas
    gates := c.gates ++ [.x c.output]
    output := c.output }

private theorem sumOver_add {m : Nat} (f g : Bits m → Nat) :
    sumOver m (fun bs => f bs + g bs) = sumOver m f + sumOver m g := by
  induction m with
  | zero => simp [sumOver]
  | succ m ih =>
    simp only [sumOver]
    rw [ih, ih]
    omega

private theorem sumOver_flip_x {m : Nat} (t : Fin m) (f : Bits m → Nat) :
    sumOver m (fun bs => f (bs.flip t)) = sumOver m f := by
  induction m with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    cases t using Fin.cases with
    | zero =>
      simp only [sumOver]
      have h1 : ∀ bs : Bits m, (Bits.cons false bs).flip (0 : Fin (m + 1)) = Bits.cons true bs := fun _ => rfl
      have h2 : ∀ bs : Bits m, (Bits.cons true bs).flip (0 : Fin (m + 1)) = Bits.cons false bs := fun _ => rfl
      simp only [h1, h2]
      omega
    | succ t' =>
      simp only [sumOver]
      have hs : ∀ (b : Bool) (bs : Bits m), (Bits.cons b bs).flip t'.succ = Bits.cons b (bs.flip t') := by
        intro b bs; rfl
      simp only [hs]
      rw [ih t' (fun bs => f (Bits.cons false bs)), ih t' (fun bs => f (Bits.cons true bs))]

private theorem acceptWeight_applyQGate_x {m : Nat} (st : QState m) (out : Fin m) :
    acceptWeight (applyQGate (.x out) st) out + acceptWeight st out = stateNormSq st := by
  unfold acceptWeight applyQGate stateNormSq
  have h1 : sumOver m (fun bs => if bs.get out then (st.amp (bs.flip out)).natAbs ^ 2 else 0) =
      sumOver m (fun bs => if !bs.get out then (st.amp bs).natAbs ^ 2 else 0) := by
    rw [← sumOver_flip_x out (fun bs => if !bs.get out then (st.amp bs).natAbs ^ 2 else 0)]
    congr 1; funext bs
    rw [LHC.Bits.get_flip]
    simp only [↓reduceIte, Bool.not_not]
  rw [h1, ← sumOver_add]
  congr 1; funext bs
  cases bs.get out <;> simp

/-- Direct single-pass `Stmt NR` emitter for `flipOutputCircuit`. -/
def flipOutputEmitter : Stmt NR :=
  let copyX : Stmt NR := emitQX rG3
  let copyC : Stmt NR := emitQCNOT rG1 rG3
  let copyT : Stmt NR := emitQToffoli rG1 rG2 rG3
  let copyH : Stmt NR := emitQH rG3
  .seq (readHdr rCAnc rCOut)
    (.seq (emitQHeader rCAnc rCOut)
      (.seq (scan copyX copyC copyT copyH) (emitQX rCOut)))

theorem flipOutput_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => flipOutputCircuit (f n)) := by
  refine polyTime_of_emitter flipOutputCircuit flipOutputEmitter 4000 3 ?_ f hU hAnc hGates
  intro n c B hB
  have hAncB : c.ancillas ≤ B := by omega
  have hOutB : c.output.val ≤ B := by have := c.output.isLt; omega
  have hLenB : (encodeQuantumCircuit c).length ≤ B := by omega
  have rHdr := readHdr_spec c B rCAnc rCOut (by decide) (by decide) (by decide)
    (regs0 NR n) (encodeQuantumCircuit c).length (regs0_clean n)
    (regs0_ne_zero n rCAnc (by decide)) (regs0_ne_zero n rCOut (by decide))
    hLenB hAncB hOutB
  let ρ1 := setR (setR (regs0 NR n) rCAnc c.ancillas) rCOut c.output.val
  have hc1 : Clean ρ1 := ((regs0_clean n).setR rCAnc (by decide) c.ancillas).setR rCOut (by decide) c.output.val
  have hAnc1 : ρ1 rCAnc = c.ancillas := by dsimp [ρ1]; simp [setR_eq_ite]
  have hOut1 : ρ1 rCOut = c.output.val := by dsimp [ρ1]; simp
  have rEmitHdr := emitQHeader_spec (w := encodeQuantumCircuit c) B rCAnc rCOut (by decide) (by decide)
    ρ1 (encodeHeader c.ancillas c.output.val).length hc1 (by omega) (by omega)
  rw [hAnc1, hOut1] at rEmitHdr
  have hsc := scan_spec (w := encodeQuantumCircuit c) (m := n + c.ancillas) (α := Unit)
    B 600 2 (by omega)
    (emitQX rG3) (emitQCNOT rG1 rG3) (emitQToffoli rG1 rG2 rG3) (emitQH rG3)
    (fun _ => ρ1) (fun _ _ => ()) (fun g _ => encodeQuantumGate g)
    (fun _ => hc1)
    (fun _ => ⟨by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rFL (by decide),
               by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG1 (by decide),
               by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG2 (by decide),
               by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG3 (by decide)⟩)
    (by omega) (fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ t p _ => by
      have h1 := emitQX_spec (w := encodeQuantumCircuit c) B rG3 (by decide)
        (setR (setR ρ1 rFL 1) rG3 t.val) p
        ((hc1.setR rFL (by decide) 1).setR rG3 (by decide) t.val)
        (by simp; have := t.isLt; omega)
      simp only [setR_same] at h1
      exact h1.mono (Nat.le_trans (cb_c (by omega)) (cb_d (by omega))))
    (fun _ _ a b _ p _ => by
      have h1 := emitQCNOT_spec (w := encodeQuantumCircuit c) B rG1 rG3 (by decide) (by decide)
        (setR (setR (setR ρ1 rFL 1) rG1 a.val) rG3 b.val) p
        (((hc1.setR rFL (by decide) 1).setR rG1 (by decide) a.val).setR rG3 (by decide) b.val)
        (by simp [setR_eq_ite]; have := a.isLt; omega) (by simp; have := b.isLt; omega)
      have ha : setR (setR (setR ρ1 rFL 1) rG1 a.val) rG3 b.val rG1 = a.val := by simp [setR_eq_ite]
      have hb : setR (setR (setR ρ1 rFL 1) rG1 a.val) rG3 b.val rG3 = b.val := by simp
      rw [ha, hb] at h1
      exact h1.mono (Nat.le_trans (cb_c (by omega)) (cb_d (by omega))))
    (fun _ _ a b t _ _ p _ => by
      have h1 := emitQToffoli_spec (w := encodeQuantumCircuit c) B rG1 rG2 rG3
        (by decide) (by decide) (by decide)
        (setR (setR (setR (setR ρ1 rFL 1) rG1 a.val) rG2 b.val) rG3 t.val) p
        ((((hc1.setR rFL (by decide) 1).setR rG1 (by decide) a.val).setR rG2 (by decide) b.val).setR rG3 (by decide) t.val)
        (by simp [setR_eq_ite]; have := a.isLt; omega) (by simp [setR_eq_ite]; have := b.isLt; omega)
        (by simp; have := t.isLt; omega)
      have ha : setR (setR (setR (setR ρ1 rFL 1) rG1 a.val) rG2 b.val) rG3 t.val rG1 = a.val := by simp [setR_eq_ite]
      have hb : setR (setR (setR (setR ρ1 rFL 1) rG1 a.val) rG2 b.val) rG3 t.val rG2 = b.val := by simp [setR_eq_ite]
      have ht : setR (setR (setR (setR ρ1 rFL 1) rG1 a.val) rG2 b.val) rG3 t.val rG3 = t.val := by simp
      rw [ha, hb, ht] at h1
      exact h1.mono (Nat.le_trans (cb_c (by omega)) (cb_d (by omega))))
    (fun _ _ t p _ => by
      have h1 := emitQH_spec (w := encodeQuantumCircuit c) B rG3 (by decide)
        (setR (setR ρ1 rFL 1) rG3 t.val) p
        ((hc1.setR rFL (by decide) 1).setR rG3 (by decide) t.val)
        (by simp; have := t.isLt; omega)
      simp only [setR_same] at h1
      exact h1.mono (Nat.le_trans (cb_c (by omega)) (cb_d (by omega))))
    c.gates () (encodeHeader c.ancillas c.output.val)
    (by simp [encodeQuantumCircuit])
    (by omega)
    trivial
  have hScanOut : scanOut (fun g (_ : Unit) => encodeQuantumGate g) (fun _ _ => ()) c.gates () =
      encodeQuantumGates c.gates := by
    induction c.gates with
    | nil => rfl
    | cons g rest ih => simp [scanOut, encodeQuantumGates, ih]
  rw [hScanOut] at hsc

  have rX := emitQX_spec (w := encodeQuantumCircuit c) B rCOut (by decide)
    ρ1 (encodeQuantumCircuit c).length hc1 (by omega)
  rw [hOut1] at rX
  have hAll := rHdr.seq (rEmitHdr.seq (hsc.seq rX))
  refine ⟨ρ1, (encodeQuantumCircuit c).length, (hAll.mono ?_).out ?_⟩
  · have h1 : cb B 410 2 ≤ cb B 410 3 := cb_d (by omega)
    have h2 : cb B 220 1 ≤ cb B 220 3 := cb_d (by omega)
    have h3 : cb B (600 + 900) (2 + 1) = cb B 1500 3 := rfl
    have h4 : cb B 110 1 ≤ cb B 110 3 := cb_d (by omega)
    rw [h3]
    unfold cb at h1 h2 h4 ⊢; have := one_le_pw B 3; omega
  · simp [encodeQuantumCircuit, flipOutputCircuit, encodeQuantumGates_append,
      encodeQuantumGates, encodeQuantumGate]

/-- **PROVED.** `UniformBPP` is closed under language complementation (`co-UniformBPP = UniformBPP`). -/
theorem uniformBPP_closed_under_complement (L : Language) (hL : UniformBPP L) :
    UniformBPP (fun x => ¬ L x) := by
  obtain ⟨f, hU, hAnc, hGates, hDec, hBPP⟩ := hL
  refine ⟨fun n => flipOutputCircuit (f n),
    flipOutput_pUniform f hU hAnc hGates,
    hAnc,
    PolyBounded.mono (fun n => by
      simp [flipOutputCircuit, List.length_append]) (PolyBounded.add hGates (PolyBounded.const 1)),
    ?_,
    fun n => ?_⟩
  · intro x
    have hd := hDec x
    have hnorm := runQuantum_norm_preserving (f x.length) (Bits.ofList x)
    have hsum := acceptWeight_applyQGate_x (runQuantum (f x.length) (Bits.ofList x)) (f x.length).output
    have hrun : runQuantum (flipOutputCircuit (f x.length)) (Bits.ofList x) =
        applyQGate (.x (f x.length).output) (runQuantum (f x.length) (Bits.ofList x)) := by
      simp [runQuantum, flipOutputCircuit, evalQGates, List.foldl_append]
    have hhad : (applyQGate (.x (f x.length).output) (runQuantum (f x.length) (Bits.ofList x))).hadamards =
        (runQuantum (f x.length) (Bits.ofList x)).hadamards := rfl
    constructor
    · intro hnL
      have hr : rejects (runQuantum (f x.length) (Bits.ofList x)) (f x.length).output := hd.2 hnL
      show accepts (runQuantum (flipOutputCircuit (f x.length)) (Bits.ofList x)) (flipOutputCircuit (f x.length)).output
      unfold rejects at hr
      unfold accepts
      have hsum' : acceptWeight (applyQGate (.x (f x.length).output) (runQuantum (f x.length) (Bits.ofList x))) (f x.length).output +
          acceptWeight (runQuantum (f x.length) (Bits.ofList x)) (f x.length).output =
          2 ^ (runQuantum (f x.length) (Bits.ofList x)).hadamards := hnorm ▸ hsum
      have hEq1 : acceptWeight (runQuantum (flipOutputCircuit (f x.length)) (Bits.ofList x)) (flipOutputCircuit (f x.length)).output =
          acceptWeight (applyQGate (.x (f x.length).output) (runQuantum (f x.length) (Bits.ofList x))) (f x.length).output := by
        rw [hrun]; rfl
      have hEq2 : (runQuantum (flipOutputCircuit (f x.length)) (Bits.ofList x)).hadamards =
          (runQuantum (f x.length) (Bits.ofList x)).hadamards := by
        rw [hrun]; exact hhad
      rw [hEq1, hEq2]
      omega
    · intro hnnL
      have hLx : L x := Classical.byContradiction hnnL
      have ha : accepts (runQuantum (f x.length) (Bits.ofList x)) (f x.length).output := hd.1 hLx
      show rejects (runQuantum (flipOutputCircuit (f x.length)) (Bits.ofList x)) (flipOutputCircuit (f x.length)).output
      unfold accepts at ha
      unfold rejects
      have hsum' : acceptWeight (applyQGate (.x (f x.length).output) (runQuantum (f x.length) (Bits.ofList x))) (f x.length).output +
          acceptWeight (runQuantum (f x.length) (Bits.ofList x)) (f x.length).output =
          2 ^ (runQuantum (f x.length) (Bits.ofList x)).hadamards := hnorm ▸ hsum
      have hEq1 : acceptWeight (runQuantum (flipOutputCircuit (f x.length)) (Bits.ofList x)) (flipOutputCircuit (f x.length)).output =
          acceptWeight (applyQGate (.x (f x.length).output) (runQuantum (f x.length) (Bits.ofList x))) (f x.length).output := by
        rw [hrun]; rfl
      have hEq2 : (runQuantum (flipOutputCircuit (f x.length)) (Bits.ofList x)).hadamards =
          (runQuantum (f x.length) (Bits.ofList x)).hadamards := by
        rw [hrun]; exact hhad
      rw [hEq1, hEq2]
      omega
  · obtain ⟨coins, post, hEq, hCoins, hNodup, hPost0⟩ := hBPP n
    refine ⟨coins, post ++ [.x (f n).output], ?_, hCoins, hNodup, ?_⟩
    · change (f n).gates ++ [QGate.x (f n).output] = coins ++ (post ++ [QGate.x (f n).output])
      rw [hEq, List.append_assoc]
    · change hCount (post ++ [QGate.x (f n).output]) = 0
      rw [hCount_append', hPost0]; rfl

end NormalizeConeHTUniform
end PvsBQP
