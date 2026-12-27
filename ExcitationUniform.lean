import ExcitationCore
import SymSubspaceUniform

/-!
# P-Uniform Bounded-Excitation / Hamming-Weight-`≤ 2` Subspace Simulation (`ExcitationUniform`)

This module compiles any canonical bounded-excitation (`≤ 2`) quantum circuit family
`f : QuantumFamily` into an oblivious P-uniform polynomial-size classical Boolean circuit
family `fun n => compileExcitation (f n)` using the exact `O(m²)` integer statevector
simulator from `ExcitationCore`.

## Main results
1. **Oblivious polynomial-size Boolean circuit compiler (`compileExcitation`):**
   `compileExcitation_correct` and `compileExcitation_size_poly`.
2. **Full P-uniform `RM.Stmt NR` emitter (`excEmitter`):**
   `compileExcitation_pUniform`, `excitation_in_uniformP`, and
   `normalizeConeTableau_excitation_in_uniformP`.
3. **Strict quadruple-separation witness (`excitationWitnessFamily`):**
   A P-uniform polynomial-size bounded-excitation family simultaneously escaping
   `StabRank` (`¬ LogStabSplit`), `Cutwidth` (`¬ LogCutwidth`, linear `cutwidth ≥ n + 4`),
   `Matchgate` (`¬ IsMatchgateFamily`), and `SymSubspace` (`¬ IsSymSubspaceFamily`).
4. **Honest open frontier (`ExcitationCoreCompressionOpen`):**
   `excitationCoreCompression_iff_symSubspaceCoreCompression` and
   `excitationCoreCompression_iff_P_eq_BQP`, leaving `P_eq_BQP_uniform` honestly open.
-/

namespace PvsBQP
namespace ExcitationUniform

open PvsBQP
open PvsBQP.ExcitationCore
open PvsBQP.SymSubspaceCore
open PvsBQP.SymSubspaceUniform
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

/-! ## 1. Bounded-Excitation Circuit Families & Oblivious Wire Layout -/

/-- Family-level predicate asserting that every circuit `f n` is a valid canonical
    bounded-excitation (`≤ 2`) subspace circuit. -/
def IsExcitationFamily (f : QuantumFamily) : Prop :=
  ∀ n, ExcitationCore.IsExcitationCircuit (f n)

/-- Conditional register-AND: XORs `cond && src[j]` into `dst[j]` for `j = 0 .. B - 1`. -/
def andRegG (B condWire src dst : Nat) : List NG :=
  (List.range B).flatMap fun j => andG condWire (src + j) (dst + j)

theorem andRegG_length (B condWire src dst : Nat) :
    (andRegG B condWire src dst).length = 2 * B := by
  unfold andRegG
  have hfm : ∀ l : List Nat, (l.flatMap fun j => andG condWire (src + j) (dst + j)).length = 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons _ r ih => rw [List.flatMap_cons, List.length_append, ih]; simp [andG]; omega
  rw [hfm, List.length_range]

theorem andRegG_spec {W B condWire src dst : Nat} (e : Env)
    (hz : e 0 = false) (hcW : condWire < W) (hsW : src + B ≤ W) (hdW : dst + B ≤ W)
    (h0d : 0 < dst)
    (hcd : condWire < dst ∨ dst + B ≤ condWire)
    (hsd : src + B ≤ dst ∨ dst + B ≤ src) :
    let e' := runN W (andRegG B condWire src dst) e
    (∀ j < B, e' (dst + j) = xor (e (dst + j)) (e condWire && e (src + j))) ∧
    (∀ i, ¬(dst ≤ i ∧ i < dst + B) → e' i = e i) := by
  let Inv (k : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    (∀ j < k, ek (dst + j) = xor (e (dst + j)) (e condWire && e (src + j))) ∧
    (∀ i, ¬(dst ≤ i ∧ i < dst + k) → ek i = e i)
  have h0 : Inv 0 e := ⟨hz, fun _ hj => by omega, fun _ _ => rfl⟩
  have hloop := loop_inv (W := W) (fun j => andG condWire (src + j) (dst + j)) Inv B e h0
    (fun k ek hk ⟨hzk, hdone, hfr⟩ => by
      have ha := fun i => andG_run (W := W) (a := condWire) (b := src + k) (t := dst + k)
        ek hzk hcW (by omega) (by omega) (by omega) (by omega) (by omega) i
      refine ⟨?_, ?_, ?_⟩
      · rw [ha 0]; simp [show 0 ≠ dst + k by omega, hzk]
      · intro j hj
        rw [ha (dst + j)]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, hfr (dst + j) (by omega), hfr condWire (by omega), hfr (src + j) (by omega)]
        · simp only [show dst + j ≠ dst + k by omega, ↓reduceIte]
          exact hdone j (by omega)
      · intro i hi
        rw [ha i]; simp [show i ≠ dst + k by omega, hfr i (by omega)])
  exact ⟨hloop.2.1, hloop.2.2⟩

/-- 2:1 signed-register multiplexer into zero-initialized `dst`:
    writes `if cond then srcT else srcF` when `e notCond = !(e cond)`. -/
def muxRegG (B condWire notCondWire srcT srcF dst : Nat) : List NG :=
  andRegG B condWire srcT dst ++ andRegG B notCondWire srcF dst

theorem muxRegG_length (B condWire notCondWire srcT srcF dst : Nat) :
    (muxRegG B condWire notCondWire srcT srcF dst).length = 4 * B := by
  simp [muxRegG, andRegG_length]; omega

theorem muxRegG_spec {W B condWire notCondWire srcT srcF dst : Nat} (e : Env)
    (hz : e 0 = false) (hcW : condWire < W) (hncW : notCondWire < W)
    (htW : srcT + B ≤ W) (hfW : srcF + B ≤ W) (hdW : dst + B ≤ W)
    (h0d : 0 < dst)
    (hcd : condWire < dst ∨ dst + B ≤ condWire)
    (hncd : notCondWire < dst ∨ dst + B ≤ notCondWire)
    (htd : srcT + B ≤ dst ∨ dst + B ≤ srcT)
    (hfd : srcF + B ≤ dst ∨ dst + B ≤ srcF)
    (hnot : e notCondWire = !(e condWire))
    (hd0 : ∀ j < B, e (dst + j) = false) :
    let e' := runN W (muxRegG B condWire notCondWire srcT srcF dst) e
    (∀ j < B, e' (dst + j) = if e condWire then e (srcT + j) else e (srcF + j)) ∧
    (∀ i, ¬(dst ≤ i ∧ i < dst + B) → e' i = e i) := by
  unfold muxRegG
  rw [runN_append]
  have h1 := andRegG_spec (W := W) (B := B) (condWire := condWire) (src := srcT) (dst := dst)
    e hz hcW htW hdW h0d hcd htd
  let e1 := runN W (andRegG B condWire srcT dst) e
  have hz1 : e1 0 = false := by dsimp [e1]; rw [h1.2 0 (by omega)]; exact hz
  have h2 := andRegG_spec (W := W) (B := B) (condWire := notCondWire) (src := srcF) (dst := dst)
    e1 hz1 hncW hfW hdW h0d hncd hfd
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · have hnc : e1 notCondWire = !(e condWire) := by
      dsimp [e1]; rw [h1.2 notCondWire (by omega)]; exact hnot
    have hsf : e1 (srcF + j) = e (srcF + j) := by
      dsimp [e1]; rw [h1.2 (srcF + j) (by omega)]
    rw [h2.1 j hj, hnc, hsf]
    dsimp only [e1]; rw [h1.1 j hj, hd0 j hj]
    cases e condWire <;> cases e (srcT + j) <;> cases e (srcF + j) <;> rfl
  · have h2i := h2.2 i hi; dsimp only [e1] at h2i; rw [h2i, h1.2 i hi]

section ExcLayout

variable {n : Nat} (c : QuantumCircuit n)

/-- Total number of qubits `m = n + c.ancillas`. -/
def Mexc : Nat := n + c.ancillas

/-- Number of raw gates `L = c.gates.length`. -/
def Lexc : Nat := c.gates.length

/-- Signed two's-complement bit-width `B = 2 * L + 2 * M + 10`. -/
def Bexc : Nat := 2 * Lexc c + 2 * Mexc c + 10

/-- Carry-scratch width for one `addSubG (Bexc c)` call. -/
def Cexc : Nat := 4 * Bexc c + 1

/-- Scratch width for one `mulRegG (Bexc c)` call. -/
def MULSexc : Nat := MULSTRIDE (Bexc c)

/-- Number of statevector cells: `1 + M + M * M`. -/
def CELLSexc : Nat := 1 + Mexc c + Mexc c * Mexc c

/-- Number of bit-wires in one `ExcState` table. -/
def TBYTESexc : Nat := CELLSexc c * Bexc c

/-- Per-cell scratch width for one op step: `3 + 2 * B + 2 * C`. -/
def PSCRexc : Nat := 3 + 2 * Bexc c + 2 * Cexc c

/-- Wire stride per op step: `TBYTES + CELLS * PSCR`. -/
def STEPSTRIDEexc : Nat := TBYTESexc c + CELLSexc c * PSCRexc c

/-- Permanent constant-1 wire (immediately after the `B`-bit all-zero register `[0, B)`). -/
def oneWireExc : Nat := Bexc c

/-- Precomputed inverted input wire `!(x.get i)` for `0 ≤ i < n`. -/
def notInWireExc (i : Nat) : Nat := Bexc c + 1 + i

/-- Base wire of the simulation tables (immediately after `[0, B + 1 + n)`). -/
def SIMBASEexc : Nat := Bexc c + 1 + n

/-- Base wire of the `ExcState` table before op step `t`. -/
def excTabBase (t : Nat) : Nat := SIMBASEexc c + t * STEPSTRIDEexc c

/-- Base wire of the scratch region during op step `t`. -/
def excStepScr (t : Nat) : Nat := excTabBase c t + TBYTESexc c

/-- Base wire of the accept-weight accumulation block (after all `L` possible op steps). -/
def ACCBASEexc : Nat := excTabBase c (Lexc c) + TBYTESexc c

/-- Per-cell wire stride inside `excAccBlockNG`: `mulRegG` + masked `B`-bit reg + nextAcc `B`-bit reg + carry `C`. -/
def ACCCELLexc : Nat := MULSexc c + 2 * Bexc c + Cexc c

/-- Tail base inside `excAccBlockNG` (for `3 * acc - 2^(H + 1)`). -/
def ACCTAILexc : Nat := ACCBASEexc c + Bexc c + CELLSexc c * ACCCELLexc c

/-- Classical output wire. -/
def OUTexc : Nat := ACCTAILexc c + 4 * Bexc c + 3 * Cexc c

/-- Total ancillas of `compileExcitation c`. -/
def Aexc : Nat := OUTexc c + 1

/-- Total wires of `compileExcitation c` (ancillas `0 .. Aexc - 1`, inputs `Aexc .. Aexc + n - 1`). -/
def Wexc : Nat := n + Aexc c

/-- Cell index in `0 .. CELLSexc - 1`. -/
def excCellOff (u : Nat) : Nat := u * Bexc c

/-- Statically-resolved wire holding `xor (s₀.get q) flipped`. -/
def excBitWire (q : Nat) (flipped : Bool) : Nat :=
  if q < c.ancillas then
    if flipped then oneWireExc c else 0
  else if q < Mexc c then
    if flipped then notInWireExc c (q - c.ancillas) else Aexc c + (q - c.ancillas)
  else 0

/-- Whether cell `u` flips wire `q`. -/
def cellFlips (u q : Nat) : Bool :=
  let M := Mexc c
  if u = 0 then false
  else if u ≤ M then decide (u - 1 = q)
  else
    let idx := u - 1 - M
    let i := idx / M
    let j := idx % M
    decide (i = q) || decide (j = q)

/-- Whether cell `u` is an active cell (vacuum, 1-excitation, or upper-triangular 2-excitation `i < j`). -/
def cellActive (u : Nat) : Bool :=
  let M := Mexc c
  if u = 0 then true
  else if u ≤ M then true
  else
    let idx := u - 1 - M
    decide (idx / M < idx % M)

/-- Partner cell index for `ExcOp.h q` at cell `u` (returns `0` with `useZero = true` if partner is out-of-subspace). -/
def hPartnerReg (tabBase u q : Nat) : Nat :=
  let M := Mexc c
  let B := Bexc c
  if u = 0 then tabBase + (1 + q) * B
  else if u ≤ M then
    let i := u - 1
    if i = q then tabBase
    else if i < q then tabBase + (1 + M + i * M + q) * B
    else tabBase + (1 + M + q * M + i) * B
  else
    let idx := u - 1 - M
    let i := idx / M
    let j := idx % M
    if i < j then
      if i = q then tabBase + (1 + j) * B
      else if j = q then tabBase + (1 + i) * B
      else 0
    else 0

/-- Source register for `ExcOp.swap a b` at cell `u`. -/
def swapSrcReg (tabBase u a b : Nat) : Nat :=
  let M := Mexc c
  let B := Bexc c
  let sw (k : Nat) : Nat := if k = a then b else if k = b then a else k
  if u = 0 then tabBase
  else if u ≤ M then
    tabBase + (1 + sw (u - 1)) * B
  else
    let idx := u - 1 - M
    let i := idx / M
    let j := idx % M
    if i < j then
      let si := sw i
      let sj := sw j
      if si < sj then tabBase + (1 + M + si * M + sj) * B
      else if sj < si then tabBase + (1 + M + sj * M + si) * B
      else 0
    else 0

/-- Initialization stage: set `oneWireExc = true`, `notInWireExc i = !(x.get i)`,
    and `amp0 = 1` at `excTabBase c 0`. -/
def excInitNG : List NG :=
  notG (oneWireExc c) ++
  ((List.range n).flatMap fun i =>
    notG (notInWireExc c i) ++ copyG (Aexc c + i) (notInWireExc c i)) ++
  notG (excTabBase c 0)

/-- Per-cell NG gates for diagonal phase op (`z`, `cz`, `ccz`) with condition wire `condW`
    already written (or directly given) and scratch base `scr`. -/
def excDiagCellNG (src dst scr condW : Nat) : List NG :=
  let B := Bexc c
  let C := Cexc c
  let notCond := scr + 2
  let valPos  := scr + 3
  let valNeg  := scr + 3 + B
  let car0    := scr + 3 + 2 * B
  let car1    := scr + 3 + 2 * B + C
  notG notCond ++ copyG condW notCond ++
  addSubG B false src src valPos car0 ++
  addSubG B true 0 valPos valNeg car1 ++
  muxRegG B condW notCond valNeg valPos dst

/-- Per-cell NG gates for one `ExcOp` at step `t` and cell `u`. -/
def excOpCellNG (t u : Nat) (op : ExcOp (Mexc c)) : List NG :=
  let B := Bexc c
  let C := Cexc c
  let srcTab := excTabBase c t
  let dstTab := excTabBase c (t + 1)
  let src := srcTab + u * B
  let dst := dstTab + u * B
  let scr := excStepScr c t + u * PSCRexc c
  if cellActive c u then
    match op with
    | .z q =>
      let wq := excBitWire c q.val (cellFlips c u q.val)
      excDiagCellNG c src dst scr wq
    | .cz a b _ =>
      let wa := excBitWire c a.val (cellFlips c u a.val)
      let wb := excBitWire c b.val (cellFlips c u b.val)
      let cond := scr + 1
      andG wa wb cond ++ excDiagCellNG c src dst scr cond
    | .ccz a b d _ _ =>
      let wa := excBitWire c a.val (cellFlips c u a.val)
      let wb := excBitWire c b.val (cellFlips c u b.val)
      let wd := excBitWire c d.val (cellFlips c u d.val)
      let tmp := scr
      let cond := scr + 1
      andG wa wb tmp ++ andG tmp wd cond ++ excDiagCellNG c src dst scr cond
    | .swap a b _ =>
      let srcS := swapSrcReg c srcTab u a.val b.val
      CutwidthUniform.copyRegG B srcS dst
    | .h q =>
      let wq := excBitWire c q.val (cellFlips c u q.val)
      let partner := hPartnerReg c srcTab u q.val
      let notCond := scr + 2
      let valSum  := scr + 3
      let valDiff := scr + 3 + B
      let car0    := scr + 3 + 2 * B
      let car1    := scr + 3 + 2 * B + C
      notG notCond ++ copyG wq notCond ++
      addSubG B false src partner valSum car0 ++
      addSubG B true partner src valDiff car1 ++
      muxRegG B wq notCond valDiff valSum dst
  else []

/-- Complete NG gates for one `ExcOp` at step `t`. -/
def excOpStageNG (t : Nat) (op : ExcOp (Mexc c)) : List NG :=
  (List.range (CELLSexc c)).flatMap fun u => excOpCellNG c t u op

/-- Complete NG gates for all ops in `ops` starting at step `t`. -/
def excAllOpsNG : Nat → List (ExcOp (Mexc c)) → List NG
  | _, [] => []
  | t, op :: rest => excOpStageNG c t op ++ excAllOpsNG (t + 1) rest

/-- Accept-weight accumulation and `3 * acc ≥ 2^(H + 1)` threshold check. -/
def excAccBlockNG (T H : Nat) : List NG :=
  let B := Bexc c
  let C := Cexc c
  let MULS := MULSexc c
  let CELLS := CELLSexc c
  let base := ACCBASEexc c
  let tabBase := excTabBase c T
  let acc0 := base
  let cellBase (u : Nat) : Nat := base + B + u * ACCCELLexc c
  let accAt (u : Nat) : Nat := if u = 0 then acc0 else cellBase (u - 1) + MULS + B
  let tailBase := ACCTAILexc c
  let twoAcc := tailBase
  let threeAcc := tailBase + B
  let thresh := tailBase + 2 * B
  let diff := tailBase + 3 * B
  let car0 := tailBase + 4 * B
  ((List.range CELLS).flatMap fun u =>
    let cb := cellBase u
    let mulBase := cb
    let masked := cb + MULS
    let nextAcc := cb + MULS + B
    let addCar := cb + MULS + 2 * B
    let aReg := tabBase + u * B
    let maskW := if cellActive c u then excBitWire c c.output.val (cellFlips c u c.output.val) else 0
    mulRegG B aReg aReg mulBase ++
    andRegG B maskW (mulOut B mulBase) masked ++
    addSubG B false (accAt u) masked nextAcc addCar) ++
  addSubG B false (accAt CELLS) (accAt CELLS) twoAcc car0 ++
  addSubG B false twoAcc (accAt CELLS) threeAcc (car0 + C) ++
  (if H + 1 < B then notG (thresh + (H + 1)) else []) ++
  addSubG B true threeAcc thresh diff (car0 + 2 * C) ++
  notG (OUTexc c) ++
  copyG (diff + (B - 1)) (OUTexc c)

/-- Complete NG gate list for `compileExcitation c`. -/
def compileExcitationNG : List NG :=
  let ops := parseExcOps c.gates
  excInitNG c ++
  excAllOpsNG c 0 ops ++
  excAccBlockNG c ops.length (opsHCount ops)

/-- Oblivious polynomial-size classical Boolean circuit simulating `c` via exact
    `O(m²)` bounded-excitation (`≤ 2`) subspace evolution. -/
def compileExcitation : ClassicalCircuit n where
  ancillas := Aexc c
  gates := (compileExcitationNG c).filterMap (NG.toCG (Wexc c))
  output := ⟨OUTexc c, by unfold Aexc; omega⟩

end ExcLayout

/-! ## 2. Exact Correctness & Polynomial-Size Proofs for `compileExcitation` -/

section ExcCorrectness

private theorem excLayout_order {n : Nat} (c : QuantumCircuit n) :
    10 ≤ Bexc c ∧
    1 ≤ CELLSexc c ∧
    Bexc c < SIMBASEexc c ∧
    SIMBASEexc c ≤ ACCBASEexc c ∧
    ACCBASEexc c + Bexc c + CELLSexc c * ACCCELLexc c = ACCTAILexc c ∧
    ACCTAILexc c + 4 * Bexc c + 3 * Cexc c = OUTexc c ∧
    OUTexc c < Aexc c ∧
    Aexc c + n = Wexc c := by
  have hB : 10 ≤ Bexc c := by unfold Bexc; omega
  have hC : 1 ≤ CELLSexc c := by unfold CELLSexc; omega
  have hSim : Bexc c < SIMBASEexc c := by unfold SIMBASEexc; omega
  have hAcc : SIMBASEexc c ≤ ACCBASEexc c := by unfold ACCBASEexc excTabBase; omega
  refine ⟨hB, hC, hSim, hAcc, rfl, rfl, by unfold Aexc; omega, by unfold Wexc; omega⟩

/-- Table encoding invariant: table at `tabBase` holds exact `B`-bit two's-complement
    amplitudes of `st : ExcState (Mexc c)`. -/
def ExcTableEnc {n : Nat} (c : QuantumCircuit n) (tabBase : Nat)
    (st : ExcState (Mexc c)) (e : Env) : Prop :=
  let B := Bexc c
  let M := Mexc c
  (∀ j < B, e (tabBase + j) = (toTC B st.amp0).testBit j) ∧
  (∀ i : Fin M, ∀ j < B, e (tabBase + (1 + i.val) * B + j) = (toTC B (st.amp1 i)).testBit j) ∧
  (∀ i j : Fin M, ∀ k < B,
    e (tabBase + (1 + M + i.val * M + j.val) * B + k) =
      (toTC B (if i.val < j.val then st.amp2 i j else 0)).testBit k)

/-- Constant-wire bank invariant: wire 0 is `false`, `[0, B)` is all `false`,
    `oneWireExc` is `true`, `notInWireExc i = !(x.get i)`, and inputs `Aexc + i = x.get i`. -/
def ExcBaseEnv {n : Nat} (c : QuantumCircuit n) (x : Bits n) (e : Env) : Prop :=
  (∀ j < Bexc c, e j = false) ∧
  e (oneWireExc c) = true ∧
  (∀ i (hi : i < n), e (notInWireExc c i) = !(x.get ⟨i, hi⟩)) ∧
  (∀ i (hi : i < n), e (Aexc c + i) = x.get ⟨i, hi⟩)

private theorem excBitWire_lt {n : Nat} (c : QuantumCircuit n) (q : Nat) (fl : Bool) :
    excBitWire c q fl < Wexc c := by
  have hord := excLayout_order c
  unfold excBitWire
  split
  · split
    · unfold oneWireExc; omega
    · omega
  · split
    · split
      · unfold notInWireExc Mexc at *; omega
      · unfold Mexc at *; omega
    · omega

private theorem excBitWire_not_in_sim {n : Nat} (c : QuantumCircuit n) (q : Nat) (fl : Bool)
    {lo hi : Nat} (hlo : SIMBASEexc c ≤ lo) (hhi : hi ≤ Aexc c) :
    excBitWire c q fl < lo ∨ hi ≤ excBitWire c q fl := by
  unfold excBitWire
  split
  · split
    · left; unfold oneWireExc SIMBASEexc at *; omega
    · left; unfold SIMBASEexc at *; omega
  · split
    · split
      · left; unfold notInWireExc SIMBASEexc Mexc at *; omega
      · right; omega
    · left; unfold SIMBASEexc at *; omega

private theorem excBitWire_val {n : Nat} (c : QuantumCircuit n) (x : Bits n) (e : Env)
    (hbase : ExcBaseEnv c x e) (q : Fin (Mexc c)) (fl : Bool) :
    e (excBitWire c q.val fl) = xor ((x.padZeros c.ancillas).get q) fl := by
  have hord := excLayout_order c
  unfold excBitWire
  by_cases hanc : q.val < c.ancillas
  · simp only [hanc, ite_true]
    rw [Bits.padZeros_get_anc x q hanc]
    cases fl
    · simp [hbase.1 0 (by omega)]
    · simp [hbase.2.1]
  · simp only [hanc, ite_false, q.isLt, ite_true]
    have hge : c.ancillas ≤ q.val := by omega
    rw [Bits.padZeros_get_in x q hge]
    have hlt : q.val - c.ancillas < n := by have := q.isLt; unfold Mexc at this; omega
    cases fl
    · simp [hbase.2.2.2 (q.val - c.ancillas) hlt]
    · simp [hbase.2.2.1 (q.val - c.ancillas) hlt]

private def excCellVal {n : Nat} (c : QuantumCircuit n) (u : Nat)
    (st : ExcState (Mexc c)) : Int :=
  let M := Mexc c
  if h0 : u = 0 then st.amp0
  else if h1 : u ≤ M then st.amp1 ⟨u - 1, by omega⟩
  else
    let idx := u - 1 - M
    if h2 : idx / M < M ∧ idx % M < M then
      if idx / M < idx % M then st.amp2 ⟨idx / M, h2.1⟩ ⟨idx % M, h2.2⟩ else 0
    else 0

private theorem excTableEnc_iff {n : Nat} (c : QuantumCircuit n) (tabBase : Nat)
    (st : ExcState (Mexc c)) (e : Env) :
    ExcTableEnc c tabBase st e ↔
      ∀ u < CELLSexc c, ∀ k < Bexc c,
        e (tabBase + u * Bexc c + k) = (toTC (Bexc c) (excCellVal c u st)).testBit k := by
  constructor
  · intro ⟨h0, h1, h2⟩ u hu k hk
    unfold excCellVal
    by_cases hu0 : u = 0
    · subst hu0; simpa using h0 k hk
    · by_cases hu1 : u ≤ Mexc c
      · simp only [hu0, hu1, ↓reduceDIte]
        have heq : 1 + (u - 1) = u := by omega
        have := h1 ⟨u - 1, by omega⟩ k hk
        simpa [heq] using this
      · simp only [hu0, hu1, ↓reduceDIte]
        have hMpos : 0 < Mexc c := by
          unfold CELLSexc at hu
          by_cases hM0 : Mexc c = 0
          · rw [hM0] at hu; omega
          · omega
        have hidx : u - 1 - Mexc c < Mexc c * Mexc c := by unfold CELLSexc at hu; omega
        have hdiv : (u - 1 - Mexc c) / Mexc c < Mexc c := Nat.div_lt_of_lt_mul hidx
        have hmod : (u - 1 - Mexc c) % Mexc c < Mexc c := Nat.mod_lt _ hMpos
        have hrecon : 1 + Mexc c + ((u - 1 - Mexc c) / Mexc c) * Mexc c +
            (u - 1 - Mexc c) % Mexc c = u := by
          have hd := Nat.div_add_mod (u - 1 - Mexc c) (Mexc c)
          rw [Nat.mul_comm] at hd; omega
        simp only [hdiv, hmod, and_self, ↓reduceDIte]
        have := h2 ⟨(u - 1 - Mexc c) / Mexc c, hdiv⟩ ⟨(u - 1 - Mexc c) % Mexc c, hmod⟩ k hk
        simpa [hrecon] using this
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have h := hall 0 (by unfold CELLSexc; omega) j hj
      simpa [excCellVal] using h
    · intro i j hj
      have h := hall (1 + i.val) (by unfold CELLSexc; omega) j hj
      have hne0 : 1 + i.val ≠ 0 := by omega
      have hle : 1 + i.val ≤ Mexc c := by omega
      simpa [excCellVal, hne0, hle] using h
    · intro i j k hk
      have hMpos : 0 < Mexc c := by have := i.isLt; omega
      have hlt_mul : i.val * Mexc c + j.val < Mexc c * Mexc c := by
        have hi : i.val + 1 ≤ Mexc c := i.isLt
        calc i.val * Mexc c + j.val < i.val * Mexc c + Mexc c := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * Mexc c := by rw [Nat.succ_mul]
          _ ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ hi
      have h := hall (1 + Mexc c + i.val * Mexc c + j.val) (by unfold CELLSexc; omega) k hk
      have hne0 : 1 + Mexc c + i.val * Mexc c + j.val ≠ 0 := by omega
      have hgt : ¬ (1 + Mexc c + i.val * Mexc c + j.val ≤ Mexc c) := by omega
      have hsub : 1 + Mexc c + i.val * Mexc c + j.val - 1 - Mexc c = i.val * Mexc c + j.val := by omega
      have hdiv : (i.val * Mexc c + j.val) / Mexc c = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (i.val * Mexc c + j.val) % Mexc c = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      simp only [excCellVal, hne0, hgt, ↓reduceDIte, hsub, hdiv, hmod,
        i.isLt, j.isLt, and_self] at h
      exact h

private theorem excInitNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n) (e0 : Env)
    (hZero : ∀ i < Aexc c, e0 i = false)
    (hIn : ∀ i (hi : i < n), e0 (Aexc c + i) = x.get ⟨i, hi⟩) :
    let e1 := runN (Wexc c) (excInitNG c) e0
    ExcBaseEnv c x e1 ∧
    ExcTableEnc c (excTabBase c 0) (excInit (Mexc c)) e1 ∧
    (∀ i, SIMBASEexc c + 1 ≤ i → i < Aexc c → e1 i = false) := by
  have hord := excLayout_order c
  unfold excInitNG
  rw [runN_append, runN_append]
  have h1 := fun i => notG_run (W := Wexc c) (t := oneWireExc c) e0 (hZero 0 (by omega))
    (by unfold oneWireExc; omega) (by unfold oneWireExc; omega) i
  let e1 := runN (Wexc c) (notG (oneWireExc c)) e0
  let Inv (k : Nat) (ek : Env) : Prop :=
    (∀ j < Bexc c, ek j = false) ∧
    ek (oneWireExc c) = true ∧
    (∀ i (hi : i < n), i < k → ek (notInWireExc c i) = !(x.get ⟨i, hi⟩)) ∧
    (∀ i, Bexc c + 1 + k ≤ i → i < Aexc c → ek i = false) ∧
    (∀ i (hi : i < n), ek (Aexc c + i) = x.get ⟨i, hi⟩)
  have hInv0 : Inv 0 e1 := by
    refine ⟨fun j hj => by dsimp [e1]; rw [h1 j]; simp [show j ≠ oneWireExc c by unfold oneWireExc; omega, hZero j (by omega)],
      by dsimp [e1]; rw [h1 (oneWireExc c)]; simp [hZero (oneWireExc c) (by unfold oneWireExc; omega)],
      fun _ _ hi => by omega,
      fun i hi1 hi2 => by dsimp [e1]; rw [h1 i]; simp [show i ≠ oneWireExc c by unfold oneWireExc; omega, hZero i hi2],
      fun i hi => by dsimp [e1]; rw [h1 (Aexc c + i)]; simp [show Aexc c + i ≠ oneWireExc c by unfold oneWireExc; omega, hIn i hi]⟩
  have hLoop := loop_inv (W := Wexc c)
    (fun i => notG (notInWireExc c i) ++ copyG (Aexc c + i) (notInWireExc c i))
    Inv n e1 hInv0 (fun k ek hk ⟨hz, hone, hnot, hfr, hin⟩ => by
      rw [runN_append]
      have ha := fun i => notG_run (W := Wexc c) (t := notInWireExc c k) ek (hz 0 (by omega))
        (by unfold notInWireExc SIMBASEexc at *; omega) (by unfold notInWireExc; omega) i
      let ek1 := runN (Wexc c) (notG (notInWireExc c k)) ek
      have hzk1 : ek1 0 = false := by dsimp [ek1]; rw [ha 0]; simp [show 0 ≠ notInWireExc c k by unfold notInWireExc; omega, hz 0 (by omega)]
      have hb := fun i => copyG_run (W := Wexc c) (a := Aexc c + k) (t := notInWireExc c k) ek1 hzk1
        (by omega) (by unfold notInWireExc SIMBASEexc at *; omega)
        (by unfold notInWireExc SIMBASEexc at *; omega) (by unfold notInWireExc; omega) i
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j hj; rw [hb j]; dsimp [ek1]; rw [ha j]
        simp [show j ≠ notInWireExc c k by unfold notInWireExc; omega, hz j hj]
      · rw [hb (oneWireExc c)]; dsimp [ek1]; rw [ha (oneWireExc c)]
        simp [show oneWireExc c ≠ notInWireExc c k by unfold oneWireExc notInWireExc; omega, hone]
      · intro i hin' hi
        rw [hb (notInWireExc c i)]; dsimp [ek1]; rw [ha (notInWireExc c i)]
        by_cases hik : i = k
        · subst hik
          have h0k : ek (notInWireExc c i) = false := hfr (notInWireExc c i) (by unfold notInWireExc; omega) (by unfold notInWireExc SIMBASEexc at *; omega)
          have hink : runN (Wexc c) (notG (notInWireExc c i)) ek (Aexc c + i) = x.get ⟨i, hin'⟩ := by
            rw [ha (Aexc c + i)]
            simp [show Aexc c + i ≠ notInWireExc c i by unfold notInWireExc SIMBASEexc at *; omega, hin i hin']
          rw [ha (notInWireExc c i)]; simp only [↓reduceIte, h0k, hink]; cases x.get ⟨i, hin'⟩ <;> rfl
        · have hne : notInWireExc c i ≠ notInWireExc c k := by unfold notInWireExc; omega
          simp [hne, hnot i hin' (by omega)]
      · intro i hi1 hi2; rw [hb i]; dsimp [ek1]; rw [ha i]
        simp [show i ≠ notInWireExc c k by unfold notInWireExc; omega, hfr i (by omega) hi2]
      · intro i hi; rw [hb (Aexc c + i)]; dsimp [ek1]; rw [ha (Aexc c + i)]
        simp [show Aexc c + i ≠ notInWireExc c k by unfold notInWireExc SIMBASEexc at *; omega, hin i hi])
  let e2 := runN (Wexc c) ((List.range n).flatMap fun i =>
    notG (notInWireExc c i) ++ copyG (Aexc c + i) (notInWireExc c i)) e1
  have h3 := fun i => notG_run (W := Wexc c) (t := excTabBase c 0) e2 (hLoop.1 0 (by omega))
    (by unfold excTabBase; omega) (by unfold excTabBase; omega) i
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j hj; rw [h3 j]; simp only [show j ≠ excTabBase c 0 by unfold excTabBase; omega, ↓reduceIte]; exact hLoop.1 j hj
  · rw [h3 (oneWireExc c)]; simp only [show oneWireExc c ≠ excTabBase c 0 by unfold oneWireExc excTabBase; omega, ↓reduceIte]; exact hLoop.2.1
  · intro i hi; rw [h3 (notInWireExc c i)]
    simp only [show notInWireExc c i ≠ excTabBase c 0 by unfold notInWireExc excTabBase SIMBASEexc; omega, ↓reduceIte]; exact hLoop.2.2.1 i hi hi
  · intro i hi; rw [h3 (Aexc c + i)]
    simp only [show Aexc c + i ≠ excTabBase c 0 by unfold excTabBase; omega, ↓reduceIte]; exact hLoop.2.2.2.2 i hi
  · rw [excTableEnc_iff]
    intro u hu k hk
    rw [h3 (excTabBase c 0 + u * Bexc c + k)]
    by_cases hu0 : u = 0
    · subst hu0
      by_cases hk0 : k = 0
      · subst hk0
        have hz0 : e2 (excTabBase c 0) = false := hLoop.2.2.2.1 (excTabBase c 0) (by unfold excTabBase SIMBASEexc; omega) (by unfold excTabBase; omega)
        have htc : (toTC (Bexc c) 1).testBit 0 = true := by
          unfold toTC
          have hmod : (1 : Int) % ((2 ^ Bexc c : Nat) : Int) = 1 := by
            have h2 : 2 ^ 1 ≤ 2 ^ Bexc c := Nat.pow_le_pow_right (by decide) (by omega)
            simp only [Nat.pow_one] at h2
            exact Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod]; decide
        simpa [excCellVal, excInit, hz0] using htc.symm
      · have hne : excTabBase c 0 + 0 * Bexc c + k ≠ excTabBase c 0 := by omega
        have hz : e2 (excTabBase c 0 + 0 * Bexc c + k) = false :=
          hLoop.2.2.2.1 _ (by unfold excTabBase SIMBASEexc; omega) (by
            have hT : excTabBase c 0 + TBYTESexc c ≤ ACCBASEexc c := by
              unfold ACCBASEexc excTabBase; omega
            have h1B : Bexc c ≤ TBYTESexc c := by
              unfold TBYTESexc; exact Nat.le_mul_of_pos_left _ hord.2.1
            omega)
        have htc : (toTC (Bexc c) 1).testBit k = false := by
          unfold toTC
          have hmod : (1 : Int) % ((2 ^ Bexc c : Nat) : Int) = 1 := by
            have h2 : 2 ^ 1 ≤ 2 ^ Bexc c := Nat.pow_le_pow_right (by decide) (by omega)
            simp only [Nat.pow_one] at h2
            exact Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod, show (1 : Int).toNat = 1 from rfl]
          cases k with
          | zero => exact False.elim (hk0 rfl)
          | succ r =>
            have h1lt : 1 < 2 ^ (r + 1) := by
              have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ r + 1 by omega)
              simp only [Nat.pow_one] at h2; omega
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1lt]
        simp only [hne, ↓reduceIte, hz, excCellVal, excInit, ↓reduceDIte, htc]
    · have hne : excTabBase c 0 + u * Bexc c + k ≠ excTabBase c 0 := by
        have : 1 * Bexc c ≤ u * Bexc c := Nat.mul_le_mul_right _ (by omega)
        omega
      have huB : u * Bexc c + k < TBYTESexc c := by
        unfold TBYTESexc
        have : u + 1 ≤ CELLSexc c := hu
        calc u * Bexc c + k < u * Bexc c + Bexc c := Nat.add_lt_add_left hk _
          _ = (u + 1) * Bexc c := by rw [Nat.succ_mul]
          _ ≤ CELLSexc c * Bexc c := Nat.mul_le_mul_right _ this
      have hT : excTabBase c 0 + TBYTESexc c ≤ ACCBASEexc c := by
        unfold ACCBASEexc excTabBase; omega
      have hz : e2 (excTabBase c 0 + u * Bexc c + k) = false :=
        hLoop.2.2.2.1 _ (by unfold excTabBase SIMBASEexc; omega) (by omega)
      have hval : excCellVal c u (excInit (Mexc c)) = 0 := by
        unfold excCellVal excInit
        simp only [hu0, ↓reduceDIte]
        split
        · rfl
        · split
          · split <;> rfl
          · rfl
      have htc0 : (toTC (Bexc c) 0).testBit k = false := by simp [toTC]
      simp [hne, hz, hval, htc0]
  · intro i hi1 hi2
    rw [h3 i]
    simp only [show i ≠ excTabBase c 0 by unfold excTabBase; omega, ↓reduceIte]
    exact hLoop.2.2.2.1 i (by unfold SIMBASEexc at hi1; omega) hi2

private theorem excDiagCellNG_spec {n : Nat} (c : QuantumCircuit n)
    {src dst scr condW : Nat} (v : Int) (e : Env)
    (hz : ∀ j < Bexc c, e j = false)
    (hsW : src + Bexc c ≤ Wexc c) (hdW : dst + Bexc c ≤ Wexc c)
    (hscrW : scr + PSCRexc c ≤ Wexc c) (hcW : condW < Wexc c)
    (h0d : 0 < dst) (h0scr : Bexc c ≤ scr)
    (_hsd : src + Bexc c ≤ dst ∨ dst + Bexc c ≤ src)
    (hsscr : src + Bexc c ≤ scr ∨ scr + PSCRexc c ≤ src)
    (hdscr : dst + Bexc c ≤ scr ∨ scr + PSCRexc c ≤ dst)
    (hcd : condW < dst ∨ dst + Bexc c ≤ condW)
    (hcscr : condW < scr + 2 ∨ scr + PSCRexc c ≤ condW)
    (heSrc : ∀ j < Bexc c, e (src + j) = (toTC (Bexc c) v).testBit j)
    (heDst : ∀ j < Bexc c, e (dst + j) = false)
    (heScr : ∀ j, 2 ≤ j → j < PSCRexc c → e (scr + j) = false) :
    let e' := runN (Wexc c) (excDiagCellNG c src dst scr condW) e
    (∀ j < Bexc c, e' (dst + j) = (toTC (Bexc c) (if e condW then -(2 * v) else 2 * v)).testBit j) ∧
    (∀ i, ¬(dst ≤ i ∧ i < dst + Bexc c) → ¬(scr + 2 ≤ i ∧ i < scr + PSCRexc c) → e' i = e i) := by
  have hord := excLayout_order c
  have hPdef : PSCRexc c = 3 + 2 * Bexc c + 2 * Cexc c := rfl
  have hCdef : Cexc c = 4 * Bexc c + 1 := rfl
  unfold excDiagCellNG
  rw [runN_append, runN_append, runN_append, runN_append]
  have h1 := fun i => notG_run (W := Wexc c) (t := scr + 2) e (hz 0 (by omega)) (by omega) (by omega) i
  let e1 := runN (Wexc c) (notG (scr + 2)) e
  have hz1 : e1 0 = false := by dsimp [e1]; rw [h1 0]; simp only [show 0 ≠ scr + 2 by omega, ↓reduceIte]; exact hz 0 (by omega)
  have h2 := fun i => copyG_run (W := Wexc c) (a := condW) (t := scr + 2) e1 hz1 hcW (by omega) (by omega) (by omega) i
  let e2 := runN (Wexc c) (copyG condW (scr + 2)) e1
  have hz2 : e2 0 = false := by dsimp [e2]; rw [h2 0]; simp only [show 0 ≠ scr + 2 by omega, ↓reduceIte]; exact hz1
  have he2_not : e2 (scr + 2) = !(e condW) := by
    dsimp [e2]; rw [h2 (scr + 2)]; dsimp [e1]; rw [h1 (scr + 2), h1 condW]
    have h02 : e (scr + 2) = false := heScr 2 (by omega) (by omega)
    simp [show condW ≠ scr + 2 by omega, h02]
  have he2_fr : ∀ i, i ≠ scr + 2 → e2 i = e i := fun i hi => by
    dsimp [e2]; rw [h2 i]; dsimp [e1]; rw [h1 i]; simp [hi]
  have h3 := addSubG_spec (W := Wexc c) (B := Bexc c) false src src (scr + 3) (scr + 3 + 2 * Bexc c) v v e2
    hz2 hsW hsW (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun j hj => by rw [he2_fr _ (by omega)]; exact heSrc j hj)
    (fun j hj => by rw [he2_fr _ (by omega)]; exact heSrc j hj)
    (fun j hj => by rw [he2_fr _ (by omega), Nat.add_assoc]; exact heScr (3 + j) (by omega) (by omega))
    (fun j hj => by rw [he2_fr _ (by omega)]; rw [show scr + 3 + 2 * Bexc c + j = scr + (3 + 2 * Bexc c + j) by omega]; exact heScr (3 + 2 * Bexc c + j) (by omega) (by omega))
  let e3 := runN (Wexc c) (addSubG (Bexc c) false src src (scr + 3) (scr + 3 + 2 * Bexc c)) e2
  have hz3 : e3 0 = false := by dsimp [e3]; rw [h3.2 0 (by omega) (by omega)]; exact hz2
  have h4 := addSubG_spec (W := Wexc c) (B := Bexc c) true 0 (scr + 3) (scr + 3 + Bexc c)
    (scr + 3 + 2 * Bexc c + Cexc c) 0 (v + v) e3
    hz3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun j hj => by
      dsimp [e3]; rw [Nat.zero_add, h3.2 j (by omega) (by omega), he2_fr j (by omega), hz j hj]; simp [toTC])
    (fun j hj => by dsimp [e3]; simpa using h3.1 j hj)
    (fun j hj => by
      dsimp [e3]; rw [h3.2 _ (by omega) (by omega), he2_fr _ (by omega)]
      have hidx : scr + 3 + Bexc c + j = scr + (3 + Bexc c + j) := by omega
      rw [hidx]; exact heScr (3 + Bexc c + j) (by omega) (by omega))
    (fun j hj => by
      dsimp [e3]; rw [h3.2 _ (by omega) (by omega), he2_fr _ (by omega)]
      have hidx : scr + 3 + 2 * Bexc c + Cexc c + j = scr + (3 + 2 * Bexc c + Cexc c + j) := by omega
      rw [hidx]; exact heScr (3 + 2 * Bexc c + Cexc c + j) (by omega) (by omega))
  let e4 := runN (Wexc c) (addSubG (Bexc c) true 0 (scr + 3) (scr + 3 + Bexc c)
    (scr + 3 + 2 * Bexc c + Cexc c)) e3
  have hz4 : e4 0 = false := by dsimp [e4]; rw [h4.2 0 (by omega) (by omega)]; exact hz3
  have he4_cond : e4 condW = e condW := by
    dsimp [e4]; rw [h4.2 condW (by omega) (by omega)]
    dsimp [e3]; rw [h3.2 condW (by omega) (by omega), he2_fr condW (by omega)]
  have he4_not : e4 (scr + 2) = !(e4 condW) := by
    rw [he4_cond]; dsimp [e4]; rw [h4.2 (scr + 2) (by omega) (by omega)]
    dsimp [e3]; rw [h3.2 (scr + 2) (by omega) (by omega), he2_not]
  have h5 := muxRegG_spec (W := Wexc c) (B := Bexc c) (condWire := condW) (notCondWire := scr + 2)
    (srcT := scr + 3 + Bexc c) (srcF := scr + 3) (dst := dst) e4
    hz4 hcW (by omega) (by omega) (by omega) hdW h0d hcd (by omega) (by omega) (by omega)
    he4_not (fun j hj => by
      dsimp [e4]; rw [h4.2 _ (by omega) (by omega)]
      dsimp [e3]; rw [h3.2 _ (by omega) (by omega), he2_fr _ (by omega), heDst j hj])
  refine ⟨fun j hj => ?_, fun i hid his => ?_⟩
  · rw [h5.1 j hj, he4_cond]
    have hpos : e4 (scr + 3 + j) = (toTC (Bexc c) (2 * v)).testBit j := by
      dsimp [e4]; rw [h4.2 _ (by omega) (by omega)]
      have := h3.1 j hj
      simpa [show v + v = 2 * v by omega] using this
    have hneg : e4 (scr + 3 + Bexc c + j) = (toTC (Bexc c) (-(2 * v))).testBit j := by
      have := h4.1 j hj
      simpa [show (0 : Int) - (v + v) = -(2 * v) by omega] using this
    rw [hpos, hneg]
    cases e condW <;> rfl
  · rw [h5.2 i hid]; dsimp [e4]; rw [h4.2 i (by omega) (by omega)]
    dsimp [e3]; rw [h3.2 i (by omega) (by omega), he2_fr i (by omega)]

private theorem excOpCellNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (t u : Nat) (ht : t < Lexc c) (hu : u < CELLSexc c) (op : ExcOp (Mexc c))
    (st : ExcState (Mexc c)) (e : Env)
    (hbase : ExcBaseEnv c x e)
    (hsrc : ExcTableEnc c (excTabBase c t) st e)
    (hdst0 : ∀ j < Bexc c, e (excTabBase c (t + 1) + u * Bexc c + j) = false)
    (hscr0 : ∀ j < PSCRexc c, e (excStepScr c t + u * PSCRexc c + j) = false) :
    let e' := runN (Wexc c) (excOpCellNG c t u op) e
    (∀ j < Bexc c, e' (excTabBase c (t + 1) + u * Bexc c + j) =
      (toTC (Bexc c) (excCellVal c u (applyExcOp (x.padZeros c.ancillas) op st))).testBit j) ∧
    (∀ i, ¬(excTabBase c (t + 1) + u * Bexc c ≤ i ∧ i < excTabBase c (t + 1) + (u + 1) * Bexc c) →
          ¬(excStepScr c t + u * PSCRexc c ≤ i ∧ i < excStepScr c t + (u + 1) * PSCRexc c) →
          e' i = e i) := by
  have hord := excLayout_order c
  have hB : 10 ≤ Bexc c := hord.1
  have hMdef : Mexc c = n + c.ancillas := rfl
  have hPdef : PSCRexc c = 3 + 2 * Bexc c + 2 * Cexc c := rfl
  have hCdef : Cexc c = 4 * Bexc c + 1 := rfl
  have hStepDef : STEPSTRIDEexc c = TBYTESexc c + CELLSexc c * PSCRexc c := rfl
  have hTabNext : excTabBase c (t + 1) = excStepScr c t + CELLSexc c * PSCRexc c := by
    have hsm : (t + 1) * STEPSTRIDEexc c = t * STEPSTRIDEexc c + STEPSTRIDEexc c := Nat.succ_mul t _
    unfold excStepScr excTabBase; rw [hsm, hStepDef]; omega
  have huB_le : (u + 1) * Bexc c ≤ TBYTESexc c := by
    unfold TBYTESexc; exact Nat.mul_le_mul_right _ hu
  have huP_le : (u + 1) * PSCRexc c ≤ CELLSexc c * PSCRexc c :=
    Nat.mul_le_mul_right _ hu
  have hTabNextEnd : excTabBase c (t + 1) + TBYTESexc c ≤ ACCBASEexc c := by
    unfold ACCBASEexc excTabBase
    have : (t + 1) * STEPSTRIDEexc c ≤ Lexc c * STEPSTRIDEexc c := Nat.mul_le_mul_right _ ht
    omega
  have hTabCurEnd : excTabBase c t + TBYTESexc c = excStepScr c t := rfl
  have hSimT : SIMBASEexc c ≤ excTabBase c t := by unfold excTabBase; omega
  have hSimS : SIMBASEexc c ≤ excStepScr c t := by unfold excStepScr excTabBase; omega
  have hSimNext : SIMBASEexc c ≤ excTabBase c (t + 1) := by unfold excTabBase; omega
  have hbw_out : ∀ q fl, excBitWire c q fl < SIMBASEexc c ∨ Aexc c ≤ excBitWire c q fl := fun q fl => excBitWire_not_in_sim c q fl (Nat.le_refl _) (Nat.le_refl _)
  have hsrc_u : ∀ k < Bexc c, e (excTabBase c t + u * Bexc c + k) =
      (toTC (Bexc c) (excCellVal c u st)).testBit k := (excTableEnc_iff c _ st e).mp hsrc u hu
  have hcell_bit : ∀ (q : Fin (Mexc c)), cellActive c u = true →
      e (excBitWire c q.val (cellFlips c u q.val)) =
        (if h0 : u = 0 then (x.padZeros c.ancillas).get q
         else if h1 : u ≤ Mexc c then bit1 (x.padZeros c.ancillas) ⟨u - 1, by omega⟩ q
         else
           let idx := u - 1 - Mexc c
           if h2 : idx / Mexc c < Mexc c ∧ idx % Mexc c < Mexc c then
             bit2 (x.padZeros c.ancillas) ⟨idx / Mexc c, h2.1⟩ ⟨idx % Mexc c, h2.2⟩ q
           else false) := by
    intro q _
    rw [excBitWire_val c x e hbase q]
    unfold cellFlips
    by_cases hu0 : u = 0
    · subst hu0; simp
    · by_cases hu1 : u ≤ Mexc c
      · simp only [hu0, hu1, ↓reduceIte, ↓reduceDIte]
        unfold bit1; congr 1
      · simp only [hu0, hu1, ↓reduceDIte]
        have hMpos : 0 < Mexc c := by have := q.isLt; omega
        have hidx : u - 1 - Mexc c < Mexc c * Mexc c := by unfold CELLSexc at hu; omega
        have hdiv : (u - 1 - Mexc c) / Mexc c < Mexc c := Nat.div_lt_of_lt_mul hidx
        have hmod : (u - 1 - Mexc c) % Mexc c < Mexc c := Nat.mod_lt _ hMpos
        simp only [hdiv, hmod, and_self, ↓reduceDIte]
        unfold bit2; congr 1
  unfold excOpCellNG
  by_cases hact : cellActive c u = true
  · simp only [hact, ite_true]
    have hmul_u1 : (u + 1) * Bexc c = u * Bexc c + Bexc c := Nat.succ_mul u (Bexc c)
    have hmul_p1 : (u + 1) * PSCRexc c = u * PSCRexc c + PSCRexc c := Nat.succ_mul u (PSCRexc c)
    cases op with
    | z q =>
      have hbw := hbw_out q.val (cellFlips c u q.val)
      have hbw2 := hbw_out q.val (cellFlips c u q.val)
      have hdiag := excDiagCellNG_spec c (src := excTabBase c t + u * Bexc c)
        (dst := excTabBase c (t + 1) + u * Bexc c) (scr := excStepScr c t + u * PSCRexc c)
        (condW := excBitWire c q.val (cellFlips c u q.val)) (excCellVal c u st) e
        hbase.1 (by omega) (by omega) (by omega) (excBitWire_lt c _ _)
        (by unfold excTabBase; omega) (by unfold excStepScr excTabBase; omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        hsrc_u hdst0 (fun j _ hj => hscr0 j hj)
      refine ⟨fun j hj => ?_, fun i hid his => hdiag.2 i (by omega) (by omega)⟩
      rw [hdiag.1 j hj, hcell_bit q hact]
      congr 2; unfold excCellVal applyExcOp
      by_cases hu0 : u = 0
      · subst hu0; simp only [↓reduceDIte]; rfl
      · by_cases hu1 : u ≤ Mexc c
        · simp only [hu0, hu1, ↓reduceDIte]; rfl
        · simp only [hu0, hu1, ↓reduceDIte]
          have hMpos : 0 < Mexc c := by have := q.isLt; omega
          have hidx : u - 1 - Mexc c < Mexc c * Mexc c := by unfold CELLSexc at hu; omega
          have hdiv : (u - 1 - Mexc c) / Mexc c < Mexc c := Nat.div_lt_of_lt_mul hidx
          have hmod : (u - 1 - Mexc c) % Mexc c < Mexc c := Nat.mod_lt _ hMpos
          have hlt : (u - 1 - Mexc c) / Mexc c < (u - 1 - Mexc c) % Mexc c := by
            unfold cellActive at hact; simp [hu0, hu1] at hact; exact hact
          simp only [hdiv, hmod, and_self, hlt, ↓reduceDIte, ↓reduceIte]; rfl
    | cz a b hab =>
      rw [runN_append]
      let scr := excStepScr c t + u * PSCRexc c
      let wa := excBitWire c a.val (cellFlips c u a.val)
      let wb := excBitWire c b.val (cellFlips c u b.val)
      have hba := hbw_out a.val (cellFlips c u a.val)
      have hbb := hbw_out b.val (cellFlips c u b.val)
      have hand := fun i => andG_run (W := Wexc c) (a := wa) (b := wb) (t := scr + 1) e
        (hbase.1 0 (by omega)) (excBitWire_lt c _ _) (excBitWire_lt c _ _) (by omega)
        (by omega) (by omega) (by omega) i
      let e1 := runN (Wexc c) (andG wa wb (scr + 1)) e
      have he1_c : e1 (scr + 1) = (e wa && e wb) := by
        dsimp [e1]; rw [hand (scr + 1)]; dsimp only [scr]; simp [hscr0 1 (by omega)]
      have he1_fr : ∀ i, i ≠ scr + 1 → e1 i = e i := fun i hi => by
        dsimp [e1]; rw [hand i]; simp [hi]
      have hdiag := excDiagCellNG_spec c (src := excTabBase c t + u * Bexc c)
        (dst := excTabBase c (t + 1) + u * Bexc c) (scr := scr) (condW := scr + 1)
        (excCellVal c u st) e1
        (fun j hj => by rw [he1_fr j (by omega)]; exact hbase.1 j hj)
        (by omega) (by omega) (by omega) (by omega)
        (by unfold excTabBase; omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun j hj => by rw [he1_fr _ (by omega)]; exact hsrc_u j hj)
        (fun j hj => by rw [he1_fr _ (by omega)]; exact hdst0 j hj)
        (fun j hj1 hj2 => by rw [he1_fr _ (by omega)]; exact hscr0 j hj2)
      refine ⟨fun j hj => ?_, fun i hid his => by rw [hdiag.2 i (by omega) (by omega), he1_fr i (by omega)]⟩
      rw [hdiag.1 j hj, he1_c, hcell_bit a hact, hcell_bit b hact]
      congr 2; unfold excCellVal applyExcOp
      by_cases hu0 : u = 0
      · subst hu0; simp only [↓reduceDIte]; rfl
      · by_cases hu1 : u ≤ Mexc c
        · simp only [hu0, hu1, ↓reduceDIte]; rfl
        · simp only [hu0, hu1, ↓reduceDIte]
          have hMpos : 0 < Mexc c := by have := a.isLt; omega
          have hidx : u - 1 - Mexc c < Mexc c * Mexc c := by unfold CELLSexc at hu; omega
          have hdiv : (u - 1 - Mexc c) / Mexc c < Mexc c := Nat.div_lt_of_lt_mul hidx
          have hmod : (u - 1 - Mexc c) % Mexc c < Mexc c := Nat.mod_lt _ hMpos
          have hlt : (u - 1 - Mexc c) / Mexc c < (u - 1 - Mexc c) % Mexc c := by
            unfold cellActive at hact; simp [hu0, hu1] at hact; exact hact
          simp only [hdiv, hmod, and_self, hlt, ↓reduceDIte, ↓reduceIte]; rfl
    | ccz a b d h1d h2d =>
      rw [runN_append, runN_append]
      let scr := excStepScr c t + u * PSCRexc c
      let wa := excBitWire c a.val (cellFlips c u a.val)
      let wb := excBitWire c b.val (cellFlips c u b.val)
      let wd := excBitWire c d.val (cellFlips c u d.val)
      have hba := hbw_out a.val (cellFlips c u a.val)
      have hbb := hbw_out b.val (cellFlips c u b.val)
      have hbd := hbw_out d.val (cellFlips c u d.val)
      have ha1 := fun i => andG_run (W := Wexc c) (a := wa) (b := wb) (t := scr) e
        (hbase.1 0 (by omega)) (excBitWire_lt c _ _) (excBitWire_lt c _ _) (by omega)
        (by omega) (by omega) (by omega) i
      let e1 := runN (Wexc c) (andG wa wb scr) e
      have hz1 : e1 0 = false := by dsimp [e1]; rw [ha1 0]; simp [show 0 ≠ scr by omega, hbase.1 0 (by omega)]
      have ha2 := fun i => andG_run (W := Wexc c) (a := scr) (b := wd) (t := scr + 1) e1
        hz1 (by omega) (excBitWire_lt c _ _) (by omega) (by omega) (by omega) (by omega) i
      let e2 := runN (Wexc c) (andG scr wd (scr + 1)) e1
      have he2_c : e2 (scr + 1) = (e wa && e wb && e wd) := by
        dsimp [e2]; rw [ha2 (scr + 1)]; dsimp [e1]; rw [ha1 (scr + 1), ha1 scr, ha1 wd]
        have hs0 : e scr = false := by simpa [scr] using hscr0 0 (by omega)
        have hs1 : e (scr + 1) = false := hscr0 1 (by omega)
        simp [show wd ≠ scr by omega, hs0, hs1]
      have he2_fr : ∀ i, i ≠ scr → i ≠ scr + 1 → e2 i = e i := fun i h0 h1 => by
        dsimp [e2]; rw [ha2 i]; dsimp [e1]; rw [ha1 i]; simp [h0, h1]
      have hdiag := excDiagCellNG_spec c (src := excTabBase c t + u * Bexc c)
        (dst := excTabBase c (t + 1) + u * Bexc c) (scr := scr) (condW := scr + 1)
        (excCellVal c u st) e2
        (fun j hj => by rw [he2_fr j (by omega) (by omega)]; exact hbase.1 j hj)
        (by omega) (by omega) (by omega) (by omega)
        (by unfold excTabBase; omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun j hj => by rw [he2_fr _ (by omega) (by omega)]; exact hsrc_u j hj)
        (fun j hj => by rw [he2_fr _ (by omega) (by omega)]; exact hdst0 j hj)
        (fun j hj1 hj2 => by rw [he2_fr _ (by omega) (by omega)]; exact hscr0 j hj2)
      refine ⟨fun j hj => ?_, fun i hid his => by rw [hdiag.2 i (by omega) (by omega), he2_fr i (by omega) (by omega)]⟩
      rw [hdiag.1 j hj, he2_c, hcell_bit a hact, hcell_bit b hact, hcell_bit d hact]
      congr 2; unfold excCellVal applyExcOp
      by_cases hu0 : u = 0
      · subst hu0; simp only [↓reduceDIte]; rfl
      · by_cases hu1 : u ≤ Mexc c
        · simp only [hu0, hu1, ↓reduceDIte]; rfl
        · simp only [hu0, hu1, ↓reduceDIte]
          have hMpos : 0 < Mexc c := by have := a.isLt; omega
          have hidx : u - 1 - Mexc c < Mexc c * Mexc c := by unfold CELLSexc at hu; omega
          have hdiv : (u - 1 - Mexc c) / Mexc c < Mexc c := Nat.div_lt_of_lt_mul hidx
          have hmod : (u - 1 - Mexc c) % Mexc c < Mexc c := Nat.mod_lt _ hMpos
          have hlt : (u - 1 - Mexc c) / Mexc c < (u - 1 - Mexc c) % Mexc c := by
            unfold cellActive at hact; simp [hu0, hu1] at hact; exact hact
          simp only [hdiv, hmod, and_self, hlt, ↓reduceDIte, ↓reduceIte]; rfl
    | swap a b hab =>
      have hsrcS_le : swapSrcReg c (excTabBase c t) u a.val b.val + Bexc c ≤ excStepScr c t := by
        unfold swapSrcReg
        by_cases hu0 : u = 0
        · simp only [hu0, ↓reduceIte]
          have : 1 * Bexc c ≤ TBYTESexc c := by unfold TBYTESexc; exact Nat.mul_le_mul_right _ hord.2.1
          rw [Nat.one_mul] at this; unfold excStepScr; omega
        · by_cases hu1 : u ≤ Mexc c
          · simp only [hu0, hu1, ↓reduceIte]
            set sw := if u - 1 = a.val then b.val else if u - 1 = b.val then a.val else u - 1
            have hsw_lt : sw < Mexc c := by
              dsimp [sw]; split; exact b.isLt; split; exact a.isLt; omega
            have hcell_lt : 1 + sw < CELLSexc c := by unfold CELLSexc; omega
            have h2 : (1 + sw + 1) * Bexc c ≤ TBYTESexc c := by
              unfold TBYTESexc; exact Nat.mul_le_mul_right _ hcell_lt
            rw [Nat.succ_mul] at h2; unfold excStepScr; omega
          · simp only [hu0, hu1, ↓reduceIte]
            have hMpos : 0 < Mexc c := by have := a.isLt; omega
            have hidx : u - 1 - Mexc c < Mexc c * Mexc c := by unfold CELLSexc at hu; omega
            have hdiv : (u - 1 - Mexc c) / Mexc c < Mexc c := Nat.div_lt_of_lt_mul hidx
            have hmod : (u - 1 - Mexc c) % Mexc c < Mexc c := Nat.mod_lt _ hMpos
            set si := if (u - 1 - Mexc c) / Mexc c = a.val then b.val
              else if (u - 1 - Mexc c) / Mexc c = b.val then a.val else (u - 1 - Mexc c) / Mexc c
            set sj := if (u - 1 - Mexc c) % Mexc c = a.val then b.val
              else if (u - 1 - Mexc c) % Mexc c = b.val then a.val else (u - 1 - Mexc c) % Mexc c
            have hsi : si < Mexc c := by dsimp [si]; split; exact b.isLt; split; exact a.isLt; exact hdiv
            have hsj : sj < Mexc c := by dsimp [sj]; split; exact b.isLt; split; exact a.isLt; exact hmod
            have hgoal : (if si < sj then excTabBase c t + (1 + Mexc c + si * Mexc c + sj) * Bexc c
                else if sj < si then excTabBase c t + (1 + Mexc c + sj * Mexc c + si) * Bexc c else 0) + Bexc c ≤ excStepScr c t := by
              by_cases h1lt : si < sj
              · simp only [h1lt, ↓reduceIte]
                have hcell_lt : 1 + Mexc c + si * Mexc c + sj < CELLSexc c := by
                  unfold CELLSexc
                  have h1 : (si + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ hsi
                  rw [Nat.succ_mul] at h1; omega
                have h2 : (1 + Mexc c + si * Mexc c + sj + 1) * Bexc c ≤ TBYTESexc c := by
                  unfold TBYTESexc; exact Nat.mul_le_mul_right _ hcell_lt
                rw [Nat.succ_mul] at h2; unfold excStepScr; omega
              · by_cases h2lt : sj < si
                · simp only [h1lt, h2lt, ↓reduceIte]
                  have hcell_lt : 1 + Mexc c + sj * Mexc c + si < CELLSexc c := by
                    unfold CELLSexc
                    have h1 : (sj + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ hsj
                    rw [Nat.succ_mul] at h1; omega
                  have h2 : (1 + Mexc c + sj * Mexc c + si + 1) * Bexc c ≤ TBYTESexc c := by
                    unfold TBYTESexc; exact Nat.mul_le_mul_right _ hcell_lt
                  rw [Nat.succ_mul] at h2; unfold excStepScr; omega
                · simp only [h1lt, h2lt, ↓reduceIte]; unfold excStepScr excTabBase; omega
            have hlt_cell : (u - 1 - Mexc c) / Mexc c < (u - 1 - Mexc c) % Mexc c := by
              unfold cellActive at hact; simp [hu0, hu1] at hact; exact hact
            simp only [hlt_cell, ↓reduceIte]
            exact hgoal
      have hcp := CutwidthUniform.copyRegG_spec (W := Wexc c) (B := Bexc c)
        (src := swapSrcReg c (excTabBase c t) u a.val b.val)
        (dst := excTabBase c (t + 1) + u * Bexc c) e
        (hbase.1 0 (by omega)) (by omega) (by omega) (by unfold excTabBase; omega) (by omega) hdst0
      refine ⟨fun j hj => ?_, fun i hid _ => hcp.2 i (by omega)⟩
      rw [hcp.1 j hj]
      unfold swapSrcReg excCellVal applyExcOp
      by_cases hu0 : u = 0
      · subst hu0; simpa using hsrc.1 j hj
      · by_cases hu1 : u ≤ Mexc c
        · simp only [hu0, ite_false, hu1, ite_true, ↓reduceDIte]
          have hswFin : ∀ (f : Fin (Mexc c)), (swapFin a b f).val =
              if f.val = a.val then b.val else if f.val = b.val then a.val else f.val := by
            intro f; unfold swapFin
            by_cases ha' : f = a
            · subst ha'; simp
            · have ha'' : f.val ≠ a.val := fun h => ha' (Fin.ext h)
              by_cases hb' : f = b
              · subst hb'; simp [ha', ha'']
              · have hb'' : f.val ≠ b.val := fun h => hb' (Fin.ext h)
                simp [ha', ha'', hb', hb'']
          have hsw_eq := hswFin ⟨u - 1, by omega⟩
          dsimp only at hsw_eq
          rw [← hsw_eq]; exact hsrc.2.1 (swapFin a b ⟨u - 1, by omega⟩) j hj
        · simp only [hu0, hu1, ↓reduceDIte]
          have hMpos : 0 < Mexc c := by have := a.isLt; omega
          have hidx : u - 1 - Mexc c < Mexc c * Mexc c := by unfold CELLSexc at hu; omega
          have hdiv : (u - 1 - Mexc c) / Mexc c < Mexc c := Nat.div_lt_of_lt_mul hidx
          have hmod : (u - 1 - Mexc c) % Mexc c < Mexc c := Nat.mod_lt _ hMpos
          have hlt : (u - 1 - Mexc c) / Mexc c < (u - 1 - Mexc c) % Mexc c := by
            unfold cellActive at hact; simp [hu0, hu1] at hact; exact hact
          simp only [hdiv, hmod, and_self, ↓reduceDIte, hlt, ite_true]
          let fi : Fin (Mexc c) := ⟨(u - 1 - Mexc c) / Mexc c, hdiv⟩
          let fj : Fin (Mexc c) := ⟨(u - 1 - Mexc c) % Mexc c, hmod⟩
          have hswFin : ∀ (f : Fin (Mexc c)), (swapFin a b f).val =
              if f.val = a.val then b.val else if f.val = b.val then a.val else f.val := by
            intro f; unfold swapFin
            by_cases ha' : f = a
            · subst ha'; simp
            · have ha'' : f.val ≠ a.val := fun h => ha' (Fin.ext h)
              by_cases hb' : f = b
              · subst hb'; simp [ha', ha'']
              · have hb'' : f.val ≠ b.val := fun h => hb' (Fin.ext h)
                simp [ha', ha'', hb', hb'']
          have hswi := hswFin fi
          have hswj := hswFin fj
          dsimp only [fi, fj] at hswi hswj
          rw [← hswi, ← hswj]; unfold getAmp2
          by_cases h1' : (swapFin a b fi).val < (swapFin a b fj).val
          · have h1'' : (swapFin a b ⟨(u - 1 - Mexc c) / Mexc c, hdiv⟩).val < (swapFin a b ⟨(u - 1 - Mexc c) % Mexc c, hmod⟩).val := h1'
            simp only [h1'', ↓reduceIte]
            have hread := hsrc.2.2 (swapFin a b fi) (swapFin a b fj) j hj
            simpa [h1'] using hread
          · by_cases h2' : (swapFin a b fj).val < (swapFin a b fi).val
            · have h1'' : ¬(swapFin a b ⟨(u - 1 - Mexc c) / Mexc c, hdiv⟩).val < (swapFin a b ⟨(u - 1 - Mexc c) % Mexc c, hmod⟩).val := h1'
              have h2'' : (swapFin a b ⟨(u - 1 - Mexc c) % Mexc c, hmod⟩).val < (swapFin a b ⟨(u - 1 - Mexc c) / Mexc c, hdiv⟩).val := h2'
              simp only [h1'', h2'', ↓reduceIte]
              have hread := hsrc.2.2 (swapFin a b fj) (swapFin a b fi) j hj
              simpa [h2'] using hread
            · exfalso
              have heq : swapFin a b fi = swapFin a b fj := Fin.ext (by omega)
              have hne : fi ≠ fj := fun h => by have := congrArg Fin.val h; dsimp [fi, fj] at this; omega
              have hinv : ∀ f : Fin (Mexc c), swapFin a b (swapFin a b f) = f := by
                intro f; unfold swapFin; by_cases hfa : f = a
                · subst hfa; simp [hab.symm]
                · by_cases hfb : f = b
                  · subst hfb; simp
                  · simp [hfa, hfb]
              have hinv' := congrArg (swapFin a b) heq
              rw [hinv, hinv] at hinv'
              exact hne hinv'
    | h q =>
      let scr := excStepScr c t + u * PSCRexc c
      let wq := excBitWire c q.val (cellFlips c u q.val)
      let partner := hPartnerReg c (excTabBase c t) u q.val
      have hbw := hbw_out q.val (cellFlips c u q.val)
      have hbw2 := hbw_out q.val (cellFlips c u q.val)
      have hp_le : partner + Bexc c ≤ excStepScr c t := by
        dsimp only [partner]; unfold hPartnerReg
        by_cases hu0 : u = 0
        · simp only [hu0, ite_true]
          have : (1 + q.val + 1) * Bexc c ≤ TBYTESexc c := by
            unfold TBYTESexc CELLSexc; exact Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega
        · by_cases hu1 : u ≤ Mexc c
          · simp only [hu0, ite_false, hu1, ite_true]
            split
            · have : Bexc c ≤ TBYTESexc c := by unfold TBYTESexc; exact Nat.le_mul_of_pos_left _ hord.2.1
              omega
            · split
              · have hcell_lt : 1 + Mexc c + (u - 1) * Mexc c + q.val < CELLSexc c := by
                  unfold CELLSexc
                  have h1 : (u - 1 + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.succ_mul] at h1; omega
                have : ((1 + Mexc c + (u - 1) * Mexc c + q.val) + 1) * Bexc c ≤ TBYTESexc c := by unfold TBYTESexc; exact Nat.mul_le_mul_right _ hcell_lt
                rw [Nat.succ_mul] at this; omega
              · have hcell_lt : 1 + Mexc c + q.val * Mexc c + (u - 1) < CELLSexc c := by
                  unfold CELLSexc
                  have h1 : (q.val + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ q.isLt
                  rw [Nat.succ_mul] at h1; omega
                have : ((1 + Mexc c + q.val * Mexc c + (u - 1)) + 1) * Bexc c ≤ TBYTESexc c := by unfold TBYTESexc; exact Nat.mul_le_mul_right _ hcell_lt
                rw [Nat.succ_mul] at this; omega
          · simp only [hu0, ite_false, hu1]
            have hMpos : 0 < Mexc c := by have := q.isLt; omega
            have hidx : u - 1 - Mexc c < Mexc c * Mexc c := by unfold CELLSexc at hu; omega
            have hdiv : (u - 1 - Mexc c) / Mexc c < Mexc c := Nat.div_lt_of_lt_mul hidx
            have hmod : (u - 1 - Mexc c) % Mexc c < Mexc c := Nat.mod_lt _ hMpos
            split
            · split
              · have : (1 + (u - 1 - Mexc c) % Mexc c + 1) * Bexc c ≤ TBYTESexc c := by
                  unfold TBYTESexc CELLSexc; exact Nat.mul_le_mul_right _ (by omega)
                rw [Nat.succ_mul] at this; omega
              · split
                · have : (1 + (u - 1 - Mexc c) / Mexc c + 1) * Bexc c ≤ TBYTESexc c := by
                    unfold TBYTESexc CELLSexc; exact Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.succ_mul] at this; omega
                · unfold excStepScr excTabBase; omega
            · unfold excStepScr excTabBase; omega
      let pVal : Int :=
        if h0 : u = 0 then st.amp1 q
        else if h1 : u ≤ Mexc c then
          if (⟨u - 1, by omega⟩ : Fin (Mexc c)) = q then st.amp0 else getAmp2 st ⟨u - 1, by omega⟩ q
        else
          let idx := u - 1 - Mexc c
          if h2 : idx / Mexc c < Mexc c ∧ idx % Mexc c < Mexc c then
            if idx / Mexc c < idx % Mexc c then
              if (⟨idx / Mexc c, h2.1⟩ : Fin (Mexc c)) = q then st.amp1 ⟨idx % Mexc c, h2.2⟩
              else if (⟨idx % Mexc c, h2.2⟩ : Fin (Mexc c)) = q then st.amp1 ⟨idx / Mexc c, h2.1⟩
              else 0
            else 0
          else 0
      have hp_enc : ∀ k < Bexc c, e (partner + k) = (toTC (Bexc c) pVal).testBit k := by
        intro k hk
        dsimp only [partner, pVal]; unfold hPartnerReg
        by_cases hu0 : u = 0
        · subst hu0; simpa using hsrc.2.1 q k hk
        · by_cases hu1 : u ≤ Mexc c
          · simp only [hu0, ite_false, hu1, ite_true, ↓reduceDIte]
            by_cases heq : u - 1 = q.val
            · have hf : (⟨u - 1, by omega⟩ : Fin (Mexc c)) = q := Fin.ext heq
              simp only [heq, ite_true]; exact hsrc.1 k hk
            · have hf : (⟨u - 1, by omega⟩ : Fin (Mexc c)) ≠ q := fun e => heq (congrArg Fin.val e)
              simp only [heq, ite_false, hf]; unfold getAmp2
              by_cases hlt : u - 1 < q.val
              · simp only [hlt, ite_true]
                have := hsrc.2.2 ⟨u - 1, by omega⟩ q k hk
                simpa [hlt] using this
              · have hgt : q.val < u - 1 := by omega
                simp only [hlt, ite_false, hgt, ite_true]
                have := hsrc.2.2 q ⟨u - 1, by omega⟩ k hk
                simpa [hgt] using this
          · simp only [hu0, hu1, ↓reduceDIte]
            have hMpos : 0 < Mexc c := by have := q.isLt; omega
            have hidx : u - 1 - Mexc c < Mexc c * Mexc c := by unfold CELLSexc at hu; omega
            have hdiv : (u - 1 - Mexc c) / Mexc c < Mexc c := Nat.div_lt_of_lt_mul hidx
            have hmod : (u - 1 - Mexc c) % Mexc c < Mexc c := Nat.mod_lt _ hMpos
            have hlt : (u - 1 - Mexc c) / Mexc c < (u - 1 - Mexc c) % Mexc c := by
              unfold cellActive at hact; simp [hu0, hu1] at hact; exact hact
            simp only [hdiv, hmod, and_self, ↓reduceDIte, hlt, ite_true]
            by_cases hiq : (u - 1 - Mexc c) / Mexc c = q.val
            · have hf : (⟨(u - 1 - Mexc c) / Mexc c, hdiv⟩ : Fin (Mexc c)) = q := Fin.ext hiq
              simp only [hiq, ite_true]; exact hsrc.2.1 ⟨(u - 1 - Mexc c) % Mexc c, hmod⟩ k hk
            · have hf : (⟨(u - 1 - Mexc c) / Mexc c, hdiv⟩ : Fin (Mexc c)) ≠ q :=
                fun e => hiq (congrArg Fin.val e)
              by_cases hjq : (u - 1 - Mexc c) % Mexc c = q.val
              · have hfj : (⟨(u - 1 - Mexc c) % Mexc c, hmod⟩ : Fin (Mexc c)) = q := Fin.ext hjq
                simp only [hiq, ite_false, hf, hjq, ite_true]
                exact hsrc.2.1 ⟨(u - 1 - Mexc c) / Mexc c, hdiv⟩ k hk
              · have hfj : (⟨(u - 1 - Mexc c) % Mexc c, hmod⟩ : Fin (Mexc c)) ≠ q :=
                  fun e => hjq (congrArg Fin.val e)
                simp only [hiq, ite_false, hf, hjq, hfj, Nat.zero_add, hbase.1 k hk, toTC]
                simp
      rw [runN_append, runN_append, runN_append, runN_append]
      have h1 := fun i => notG_run (W := Wexc c) (t := scr + 2) e (hbase.1 0 (by omega)) (by omega) (by omega) i
      let e1 := runN (Wexc c) (notG (scr + 2)) e
      have hz1 : e1 0 = false := by dsimp [e1]; rw [h1 0]; simp [hbase.1 0 (by omega)]
      have h2 := fun i => copyG_run (W := Wexc c) (a := wq) (t := scr + 2) e1 hz1 (excBitWire_lt c _ _) (by omega) (by omega) (by omega) i
      let e2 := runN (Wexc c) (copyG wq (scr + 2)) e1
      have hz2 : e2 0 = false := by dsimp [e2]; rw [h2 0]; simp [hz1]
      have he2_not : e2 (scr + 2) = !(e wq) := by
        dsimp [e2]; rw [h2 (scr + 2)]; dsimp [e1]; rw [h1 (scr + 2), h1 wq]
        have hs2 : e (scr + 2) = false := hscr0 2 (by omega)
        simp [show wq ≠ scr + 2 by omega, hs2]
      have he2_fr : ∀ i, i ≠ scr + 2 → e2 i = e i := fun i hi => by
        dsimp [e2]; rw [h2 i]; dsimp [e1]; rw [h1 i]; simp [hi]
      have h3 := addSubG_spec (W := Wexc c) (B := Bexc c) false (excTabBase c t + u * Bexc c) partner
        (scr + 3) (scr + 3 + 2 * Bexc c) (excCellVal c u st) pVal e2
        hz2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun j hj => by rw [he2_fr _ (by omega)]; exact hsrc_u j hj)
        (fun j hj => by rw [he2_fr _ (by omega)]; exact hp_enc j hj)
        (fun j hj => by rw [he2_fr _ (by omega), Nat.add_assoc]; exact hscr0 (3 + j) (by omega))
        (fun j hj => by rw [he2_fr _ (by omega), show scr + 3 + 2 * Bexc c + j = scr + (3 + 2 * Bexc c + j) by omega]; exact hscr0 (3 + 2 * Bexc c + j) (by omega))
      let e3 := runN (Wexc c) (addSubG (Bexc c) false (excTabBase c t + u * Bexc c) partner
        (scr + 3) (scr + 3 + 2 * Bexc c)) e2
      have hz3 : e3 0 = false := by dsimp [e3]; rw [h3.2 0 (by omega) (by omega)]; exact hz2
      have h4 := addSubG_spec (W := Wexc c) (B := Bexc c) true partner (excTabBase c t + u * Bexc c)
        (scr + 3 + Bexc c) (scr + 3 + 2 * Bexc c + Cexc c) pVal (excCellVal c u st) e3
        hz3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun j hj => by dsimp [e3]; rw [h3.2 _ (by omega) (by omega), he2_fr _ (by omega)]; exact hp_enc j hj)
        (fun j hj => by dsimp [e3]; rw [h3.2 _ (by omega) (by omega), he2_fr _ (by omega)]; exact hsrc_u j hj)
        (fun j hj => by dsimp [e3]; rw [h3.2 _ (by omega) (by omega), he2_fr _ (by omega), show scr + 3 + Bexc c + j = scr + (3 + Bexc c + j) by omega]; exact hscr0 (3 + Bexc c + j) (by omega))
        (fun j hj => by dsimp [e3]; rw [h3.2 _ (by omega) (by omega), he2_fr _ (by omega), show scr + 3 + 2 * Bexc c + Cexc c + j = scr + (3 + 2 * Bexc c + Cexc c + j) by omega]; exact hscr0 (3 + 2 * Bexc c + Cexc c + j) (by omega))
      let e4 := runN (Wexc c) (addSubG (Bexc c) true partner (excTabBase c t + u * Bexc c)
        (scr + 3 + Bexc c) (scr + 3 + 2 * Bexc c + Cexc c)) e3
      have hz4 : e4 0 = false := by dsimp [e4]; rw [h4.2 0 (by omega) (by omega)]; exact hz3
      have he4_wq : e4 wq = e wq := by
        dsimp [e4]; rw [h4.2 wq (by omega) (by omega)]
        dsimp [e3]; rw [h3.2 wq (by omega) (by omega), he2_fr wq (by omega)]
      have he4_not : e4 (scr + 2) = !(e4 wq) := by
        rw [he4_wq]; dsimp [e4]; rw [h4.2 (scr + 2) (by omega) (by omega)]
        dsimp [e3]; rw [h3.2 (scr + 2) (by omega) (by omega), he2_not]
      have h5 := muxRegG_spec (W := Wexc c) (B := Bexc c) (condWire := wq) (notCondWire := scr + 2)
        (srcT := scr + 3 + Bexc c) (srcF := scr + 3) (dst := excTabBase c (t + 1) + u * Bexc c) e4
        hz4 (excBitWire_lt c _ _) (by omega) (by omega) (by omega) (by omega)
        (by unfold excTabBase; omega) (by omega) (by omega) (by omega) (by omega) he4_not
        (fun j hj => by
          dsimp [e4]; rw [h4.2 _ (by omega) (by omega)]
          dsimp [e3]; rw [h3.2 _ (by omega) (by omega), he2_fr _ (by omega), hdst0 j hj])
      refine ⟨fun j hj => ?_, fun i hid his => by
        rw [h5.2 i (by omega)]; dsimp [e4]; rw [h4.2 i (by omega) (by omega)]
        dsimp [e3]; rw [h3.2 i (by omega) (by omega), he2_fr i (by omega)]⟩
      rw [h5.1 j hj, he4_wq]
      have hsum : e4 (scr + 3 + j) = (toTC (Bexc c) (excCellVal c u st + pVal)).testBit j := by
        dsimp [e4]; rw [h4.2 _ (by omega) (by omega)]; simpa using h3.1 j hj
      have hdiff : e4 (scr + 3 + Bexc c + j) = (toTC (Bexc c) (pVal - excCellVal c u st)).testBit j := by
        simpa using h4.1 j hj
      rw [hsum, hdiff, hcell_bit q hact]
      have hval_eq : (if (if h0 : u = 0 then (x.padZeros c.ancillas).get q
            else if h1 : u ≤ Mexc c then bit1 (x.padZeros c.ancillas) ⟨u - 1, by omega⟩ q
            else
              let idx := u - 1 - Mexc c
              if h2 : idx / Mexc c < Mexc c ∧ idx % Mexc c < Mexc c then
                bit2 (x.padZeros c.ancillas) ⟨idx / Mexc c, h2.1⟩ ⟨idx % Mexc c, h2.2⟩ q
              else false) = true
          then pVal - excCellVal c u st else excCellVal c u st + pVal) =
          excCellVal c u (applyExcOp (x.padZeros c.ancillas) (.h q) st) := by
        dsimp only [pVal]; unfold excCellVal applyExcOp
        by_cases hu0 : u = 0
        · subst hu0; simp only [↓reduceDIte]; rfl
        · by_cases hu1 : u ≤ Mexc c
          · simp only [hu0, hu1, ↓reduceDIte]; rfl
          · simp only [hu0, hu1, ↓reduceDIte]
            have hMpos : 0 < Mexc c := by have := q.isLt; omega
            have hidx : u - 1 - Mexc c < Mexc c * Mexc c := by unfold CELLSexc at hu; omega
            have hdiv : (u - 1 - Mexc c) / Mexc c < Mexc c := Nat.div_lt_of_lt_mul hidx
            have hmod : (u - 1 - Mexc c) % Mexc c < Mexc c := Nat.mod_lt _ hMpos
            have hlt : (u - 1 - Mexc c) / Mexc c < (u - 1 - Mexc c) % Mexc c := by
              unfold cellActive at hact; simp [hu0, hu1] at hact; exact hact
            simp only [hdiv, hmod, and_self, hlt, ↓reduceDIte, ↓reduceIte]; rfl
      rw [← hval_eq]
      cases (if h0 : u = 0 then (x.padZeros c.ancillas).get q
        else if h1 : u ≤ Mexc c then bit1 (x.padZeros c.ancillas) ⟨u - 1, by omega⟩ q
        else
          let idx := u - 1 - Mexc c
          if h2 : idx / Mexc c < Mexc c ∧ idx % Mexc c < Mexc c then
            bit2 (x.padZeros c.ancillas) ⟨idx / Mexc c, h2.1⟩ ⟨idx % Mexc c, h2.2⟩ q
          else false) <;> rfl
  · simp only [hact, Bool.false_eq_true, ↓reduceIte, runN_nil]
    refine ⟨fun j hj => ?_, fun _ _ _ => trivial⟩
    rw [hdst0 j hj]
    have hval0 : excCellVal c u (applyExcOp (x.padZeros c.ancillas) op st) = 0 := by
      unfold cellActive at hact
      unfold excCellVal
      by_cases hu0 : u = 0
      · subst hu0; simp at hact
      · by_cases hu1 : u ≤ Mexc c
        · simp [hu0, hu1] at hact
        · simp only [hu0, hu1, ↓reduceDIte]
          simp only [hu0, ite_false, hu1, decide_eq_true_eq] at hact
          split
          · by_cases hlt' : (u - 1 - Mexc c) / Mexc c < (u - 1 - Mexc c) % Mexc c
            · exact absurd hlt' hact
            · simp
          · rfl
    rw [hval0]; simp [toTC]

private theorem excOpStageNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (t : Nat) (ht : t < Lexc c) (op : ExcOp (Mexc c))
    (st : ExcState (Mexc c)) (e : Env)
    (hbase : ExcBaseEnv c x e)
    (hsrc : ExcTableEnc c (excTabBase c t) st e)
    (hfresh : ∀ i, excStepScr c t ≤ i → i < Aexc c → e i = false) :
    let e' := runN (Wexc c) (excOpStageNG c t op) e
    ExcBaseEnv c x e' ∧
    ExcTableEnc c (excTabBase c (t + 1)) (applyExcOp (x.padZeros c.ancillas) op st) e' ∧
    (∀ i, excStepScr c (t + 1) ≤ i → i < Aexc c → e' i = false) := by
  have hord := excLayout_order c
  have hTabNext : excTabBase c (t + 1) = excStepScr c t + CELLSexc c * PSCRexc c := by
    have hsm : (t + 1) * STEPSTRIDEexc c = t * STEPSTRIDEexc c + STEPSTRIDEexc c := Nat.succ_mul t _
    unfold excStepScr excTabBase; rw [hsm]; unfold STEPSTRIDEexc; omega
  have hStepNext : excStepScr c (t + 1) = excTabBase c (t + 1) + TBYTESexc c := rfl
  let Inv (k : Nat) (ek : Env) : Prop :=
    ExcBaseEnv c x ek ∧
    ExcTableEnc c (excTabBase c t) st ek ∧
    (∀ u < k, ∀ j < Bexc c, ek (excTabBase c (t + 1) + u * Bexc c + j) =
      (toTC (Bexc c) (excCellVal c u (applyExcOp (x.padZeros c.ancillas) op st))).testBit j) ∧
    (∀ i, excStepScr c t + k * PSCRexc c ≤ i → i < excTabBase c (t + 1) → ek i = false) ∧
    (∀ i, excTabBase c (t + 1) + k * Bexc c ≤ i → i < Aexc c → ek i = false)
  have hInv0 : Inv 0 e :=
    ⟨hbase, hsrc, fun _ hu => by omega,
     fun i hi1 hi2 => hfresh i (by omega) (by
       have hTabNextEnd : excTabBase c (t + 1) + TBYTESexc c ≤ ACCBASEexc c := by
         unfold ACCBASEexc excTabBase
         have : (t + 1) * STEPSTRIDEexc c ≤ Lexc c * STEPSTRIDEexc c := Nat.mul_le_mul_right _ ht
         omega
       omega),
     fun i hi1 hi2 => hfresh i (by omega) hi2⟩
  have hLoop := loop_inv (W := Wexc c) (fun u => excOpCellNG c t u op) Inv (CELLSexc c) e hInv0
    (fun k ek hk ⟨hb, hs, hdone, hfs, hfd⟩ => by
      have hmul_k1 : (k + 1) * Bexc c = k * Bexc c + Bexc c := Nat.succ_mul k (Bexc c)
      have hmul_p1 : (k + 1) * PSCRexc c = k * PSCRexc c + PSCRexc c := Nat.succ_mul k (PSCRexc c)
      have hTabNextEnd : excTabBase c (t + 1) + TBYTESexc c ≤ ACCBASEexc c := by
        unfold ACCBASEexc excTabBase
        have : (t + 1) * STEPSTRIDEexc c ≤ Lexc c * STEPSTRIDEexc c := Nat.mul_le_mul_right _ ht
        omega
      have hkB_le : (k + 1) * Bexc c ≤ TBYTESexc c := by
        unfold TBYTESexc; exact Nat.mul_le_mul_right _ hk
      have hkP_le : (k + 1) * PSCRexc c ≤ CELLSexc c * PSCRexc c := Nat.mul_le_mul_right _ hk
      have hc := excOpCellNG_spec c x t k ht hk op st ek hb hs
        (fun j hj => hfd _ (by omega) (by omega))
        (fun j hj => hfs _ (by omega) (by omega))
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro j hj; rw [hc.2 j (by unfold excTabBase; omega) (by unfold excStepScr excTabBase; omega)]; exact hb.1 j hj
      · rw [hc.2 (oneWireExc c) (by unfold oneWireExc excTabBase SIMBASEexc; omega)
            (by unfold oneWireExc excStepScr excTabBase SIMBASEexc; omega)]; exact hb.2.1
      · intro i hi; rw [hc.2 (notInWireExc c i) (by unfold notInWireExc excTabBase SIMBASEexc; omega)
            (by unfold notInWireExc excStepScr excTabBase SIMBASEexc; omega)]; exact hb.2.2.1 i hi
      · intro i hi; rw [hc.2 (Aexc c + i) (by omega) (by omega)]; exact hb.2.2.2 i hi
      · rw [excTableEnc_iff]
        intro u hu j hj
        have huB : (u + 1) * Bexc c ≤ TBYTESexc c := by unfold TBYTESexc; exact Nat.mul_le_mul_right _ hu
        rw [Nat.succ_mul] at huB
        rw [hc.2 _ (by unfold excStepScr at hTabNext; omega) (by unfold excStepScr; omega)]
        exact (excTableEnc_iff c _ st ek).mp hs u hu j hj
      · intro u hu j hj
        by_cases huk : u = k
        · subst huk; exact hc.1 j hj
        · have hlt : u < k := by omega
          have huB : (u + 1) * Bexc c ≤ k * Bexc c := Nat.mul_le_mul_right _ hlt
          rw [Nat.succ_mul] at huB
          rw [hc.2 _ (by omega) (by omega)]
          exact hdone u hlt j hj
      · intro i hi1 hi2
        rw [hc.2 i (by omega) (by omega)]
        exact hfs i (by omega) hi2
      · intro i hi1 hi2
        rw [hc.2 i (by omega) (by omega)]
        exact hfd i (by omega) hi2)
  refine ⟨hLoop.1, (excTableEnc_iff c _ _ _).mpr hLoop.2.2.1, fun i hi1 hi2 => ?_⟩
  exact hLoop.2.2.2.2 i (by unfold excStepScr TBYTESexc at hi1; omega) hi2

private theorem excAllOpsNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (ops : List (ExcOp (Mexc c))) (t : Nat) (ht : t + ops.length ≤ Lexc c)
    (st : ExcState (Mexc c)) (e : Env)
    (hbase : ExcBaseEnv c x e)
    (hsrc : ExcTableEnc c (excTabBase c t) st e)
    (hfresh : ∀ i, excStepScr c t ≤ i → i < Aexc c → e i = false) :
    let e' := runN (Wexc c) (excAllOpsNG c t ops) e
    ExcBaseEnv c x e' ∧
    ExcTableEnc c (excTabBase c (t + ops.length)) (evalExcOps (x.padZeros c.ancillas) ops st) e' ∧
    (∀ i, excStepScr c (t + ops.length) ≤ i → i < Aexc c → e' i = false) := by
  induction ops generalizing t st e with
  | nil =>
    simpa [excAllOpsNG, evalExcOps] using ⟨hbase, hsrc, hfresh⟩
  | cons op rest ih =>
    simp only [List.length_cons] at ht
    simp only [excAllOpsNG, evalExcOps, List.foldl_cons, List.length_cons]
    rw [runN_append]
    have h1 := excOpStageNG_spec c x t (by omega) op st e hbase hsrc hfresh
    have h2 := ih (t + 1) (by omega) (applyExcOp (x.padZeros c.ancillas) op st) _ h1.1 h1.2.1 h1.2.2
    have hadd : t + 1 + rest.length = t + (rest.length + 1) := by omega
    rwa [hadd] at h2

private theorem m_plus_one_le_two_pow (m : Nat) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]; omega

private theorem excCells_le_two_pow (m : Nat) : 1 + m + m * m ≤ 2 ^ (2 * m) := by
  have h1 := m_plus_one_le_two_pow m
  have h2 : (m + 1) * (m + 1) ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h1 h1
  have h3 : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← Nat.pow_add, Nat.two_mul]
  have h4 : 1 + m + m * m ≤ (m + 1) * (m + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  omega

private theorem toTC_signBit_exc {B : Nat} (hB : 1 ≤ B) (v : Int) (hv : v.natAbs < 2 ^ (B - 1)) :
    (toTC B v).testBit (B - 1) = decide (v < 0) := by
  have hpow : 2 ^ B = 2 ^ (B - 1) * 2 := by
    have : B = (B - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
  by_cases hneg : v < 0
  · have hmod : v % ((2 ^ B : Nat) : Int) = ((2 ^ B - v.natAbs : Nat) : Int) := by
      have h1 : v = -((v.natAbs : Nat) : Int) := by
        have := Int.ofNat_natAbs_of_nonpos (by omega : v ≤ 0); omega
      have hlt : v.natAbs < 2 ^ B := by omega
      have hpos : 0 < v.natAbs := by omega
      have h2 : (-((v.natAbs : Nat) : Int)) = ((2 ^ B - v.natAbs : Nat) : Int) - ((2 ^ B : Nat) : Int) := by
        have hsub : ((2 ^ B - v.natAbs : Nat) : Int) = ((2 ^ B : Nat) : Int) - ((v.natAbs : Nat) : Int) :=
          Int.ofNat_sub (by omega)
        omega
      conv => lhs; rw [h1, h2, Int.sub_emod_right]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg (2 ^ B - v.natAbs)) (Int.ofNat_lt.mpr (show 2 ^ B - v.natAbs < 2 ^ B by omega))
    have hval : toTC B v = 2 ^ B - v.natAbs := by
      unfold toTC; rw [hmod, Int.toNat_natCast]
    have hge : 2 ^ (B - 1) ≤ 2 ^ B - v.natAbs := by omega
    have hlt2 : 2 ^ B - v.natAbs < 2 ^ (B - 1) * 2 := by omega
    have hdiv : (2 ^ B - v.natAbs) / 2 ^ (B - 1) = 1 :=
      Nat.div_eq_of_lt_le (by rw [Nat.one_mul]; omega) (by rw [show 1 + 1 = 2 from rfl, Nat.mul_comm]; omega)
    rw [hval, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    simp [hneg]
  · have hnonneg : 0 ≤ v := by omega
    have hval : toTC B v = v.natAbs := by
      unfold toTC
      have hmod : v % ((2 ^ B : Nat) : Int) = v :=
        Int.emod_eq_of_lt hnonneg (by have := Int.ofNat_lt.mpr (show v.natAbs < 2 ^ B by omega); rw [Int.ofNat_natAbs_of_nonneg hnonneg] at this; exact this)
      rw [hmod, ← Int.ofNat_natAbs_of_nonneg hnonneg]; exact Int.toNat_natCast v.natAbs
    have hdiv : v.natAbs / 2 ^ (B - 1) = 0 := Nat.div_eq_of_lt hv
    rw [hval, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    simp [hneg]

private theorem excCell_foldl_eq {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (st : ExcState (Mexc c)) :
    (List.range (CELLSexc c)).foldl (fun acc u =>
      acc + if cellActive c u && (if h0 : u = 0 then (x.padZeros c.ancillas).get c.output
        else if h1 : u ≤ Mexc c then bit1 (x.padZeros c.ancillas) ⟨u - 1, by unfold Mexc at h1; omega⟩ c.output
        else
          let idx := u - 1 - Mexc c
          if h2 : idx / Mexc c < Mexc c ∧ idx % Mexc c < Mexc c then
            bit2 (x.padZeros c.ancillas) ⟨idx / Mexc c, h2.1⟩ ⟨idx % Mexc c, h2.2⟩ c.output
          else false)
      then (excCellVal c u st).natAbs ^ 2 else 0) 0 =
    excAcceptWeight (x.padZeros c.ancillas) c.output st := by
  let M := Mexc c
  let s₀ : Bits M := x.padZeros c.ancillas
  let out : Fin M := c.output
  let term (u : Nat) : Nat :=
    if cellActive c u && (if h0 : u = 0 then s₀.get out
      else if h1 : u ≤ M then bit1 s₀ ⟨u - 1, by omega⟩ out
      else
        let idx := u - 1 - M
        if h2 : idx / M < M ∧ idx % M < M then
          bit2 s₀ ⟨idx / M, h2.1⟩ ⟨idx % M, h2.2⟩ out
        else false)
    then (excCellVal c u st).natAbs ^ 2 else 0
  have hrange_add : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_singleton,
          ← List.append_assoc, ih]
  have hsplit : List.range (CELLSexc c) =
      [0] ++ (List.range M).map (1 + ·) ++ (List.range (M * M)).map (1 + M + ·) := by
    unfold CELLSexc
    rw [hrange_add (1 + M) (M * M), hrange_add 1 M]
    simp [List.range_succ]
  change (List.range (CELLSexc c)).foldl (fun acc u => acc + term u) 0 = _
  rw [hsplit, List.foldl_append, List.foldl_append]
  have hfold_shift : ∀ {α : Type} (l : List α) (g : α → Nat) (init : Nat),
      l.foldl (fun acc a => acc + g a) init = init + l.foldl (fun acc a => acc + g a) 0 := by
    intro α l g; induction l with
    | nil => intro init; simp
    | cons a r ih =>
      intro init; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + g a), ih (g a)]; omega
  have h0 : ([0].foldl (fun acc u => acc + term u) 0) =
      if s₀.get out then st.amp0.natAbs ^ 2 else 0 := by
    simp [term, cellActive, excCellVal]
  have h1 : ((List.range M).map (1 + ·)).foldl (fun acc u => acc + term u) 0 =
      (List.finRange M).foldl (fun acc i => acc + if bit1 s₀ i out then (st.amp1 i).natAbs ^ 2 else 0) 0 := by
    have hmap : ∀ (k : Nat) (hk : k ≤ M),
        ((List.range k).map (1 + ·)).foldl (fun acc u => acc + term u) 0 =
        ((List.range k).attach.map fun ⟨i, hi⟩ => (⟨i, by have := List.mem_range.mp hi; omega⟩ : Fin M)).foldl
          (fun acc i => acc + if bit1 s₀ i out then (st.amp1 i).natAbs ^ 2 else 0) 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        conv => lhs; rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [ih (by omega)]
        have hfr : ((List.range (k + 1)).attach.map fun ⟨i, hi⟩ => (⟨i, by have := List.mem_range.mp hi; omega⟩ : Fin M)) =
            ((List.range k).attach.map fun ⟨i, hi⟩ => (⟨i, by have := List.mem_range.mp hi; omega⟩ : Fin M)) ++
            [⟨k, by omega⟩] := by
          apply List.ext_getElem
          · simp
          · intro idx h1' h2'
            simp only [List.length_map, List.length_attach, List.length_range] at h1'
            by_cases hlt : idx < k
            · simp [List.getElem_append_left, hlt]
            · have heq : idx = k := by omega
              subst heq; simp [List.getElem_append_right]
        rw [hfr, List.foldl_append, List.foldl_cons, List.foldl_nil]
        congr 1
        dsimp only [term, M]; unfold cellActive excCellVal
        have hle : 1 + k ≤ Mexc c := by dsimp [M] at hk; omega
        have hne0 : 1 + k ≠ 0 := by omega
        simp only [hne0, ↓reduceIte, hle, ↓reduceDIte, Bool.true_and, Nat.add_sub_cancel_left]
    rw [hmap M (Nat.le_refl M)]
    congr 1
    apply List.ext_getElem
    · simp
    · intro idx h1' h2'; simp
  have h2 : ((List.range (M * M)).map (1 + M + ·)).foldl (fun acc u => acc + term u) 0 =
      (List.finRange M).foldl (fun acc i =>
        (List.finRange M).foldl (fun acc2 j =>
          acc2 + if i.val < j.val ∧ bit2 s₀ i j out then (st.amp2 i j).natAbs ^ 2 else 0) acc) 0 := by
    have hMpos : 0 < M := by dsimp [M]; unfold Mexc; have := c.output.isLt; omega
    have hrow : ∀ (a : Nat) (ha : a ≤ M),
        ((List.range (a * M)).map (1 + M + ·)).foldl (fun acc u => acc + term u) 0 =
        ((List.range a).attach.map fun ⟨i, hi⟩ => (⟨i, by have := List.mem_range.mp hi; omega⟩ : Fin M)).foldl
          (fun acc i => (List.finRange M).foldl (fun acc2 j =>
            acc2 + if i.val < j.val ∧ bit2 s₀ i j out then (st.amp2 i j).natAbs ^ 2 else 0) acc) 0 := by
      intro a ha
      induction a with
      | zero => simp
      | succ a ih =>
        conv => lhs; rw [Nat.succ_mul, hrange_add (a * M) M, List.map_append, List.foldl_append]
        rw [ih (by omega)]
        have hfr : ((List.range (a + 1)).attach.map fun ⟨i, hi⟩ => (⟨i, by have := List.mem_range.mp hi; omega⟩ : Fin M)) =
            ((List.range a).attach.map fun ⟨i, hi⟩ => (⟨i, by have := List.mem_range.mp hi; omega⟩ : Fin M)) ++
            [⟨a, by omega⟩] := by
          apply List.ext_getElem
          · simp
          · intro idx h1' h2'
            simp only [List.length_map, List.length_attach, List.length_range] at h1'
            by_cases hlt : idx < a
            · simp [List.getElem_append_left, hlt]
            · have heq : idx = a := by omega
              subst heq; simp [List.getElem_append_right]
        rw [hfr, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hfold_shift, hfold_shift]; congr 1
        have hcol : ∀ (b : Nat) (hb : b ≤ M),
            (((List.range b).map (a * M + ·)).map (1 + M + ·)).foldl (fun acc u => acc + term u) 0 =
            ((List.range b).attach.map fun ⟨j, hj⟩ => (⟨j, by have := List.mem_range.mp hj; omega⟩ : Fin M)).foldl
              (fun acc2 j => acc2 + if a < j.val ∧ bit2 s₀ ⟨a, by omega⟩ j out then (st.amp2 ⟨a, by omega⟩ j).natAbs ^ 2 else 0) 0 := by
          intro b hb
          induction b with
          | zero => simp
          | succ b ihb =>
            conv => lhs; rw [List.range_succ, List.map_append, List.map_singleton, List.map_append, List.map_singleton,
                List.foldl_append, List.foldl_cons, List.foldl_nil, ihb (by omega)]
            have hfrb : ((List.range (b + 1)).attach.map fun ⟨j, hj⟩ => (⟨j, by have := List.mem_range.mp hj; omega⟩ : Fin M)) =
                ((List.range b).attach.map fun ⟨j, hj⟩ => (⟨j, by have := List.mem_range.mp hj; omega⟩ : Fin M)) ++
                [⟨b, by omega⟩] := by
              apply List.ext_getElem
              · simp
              · intro idx h1' h2'
                simp only [List.length_map, List.length_attach, List.length_range] at h1'
                by_cases hlt : idx < b
                · simp [List.getElem_append_left, hlt]
                · have heq : idx = b := by omega
                  subst heq; simp [List.getElem_append_right]
            rw [hfrb, List.foldl_append, List.foldl_cons, List.foldl_nil]
            congr 1
            dsimp only [term]; unfold cellActive excCellVal
            have hne0 : 1 + M + (a * M + b) ≠ 0 := by omega
            have hgt : ¬ (1 + M + (a * M + b) ≤ M) := by omega
            have hsub : 1 + M + (a * M + b) - 1 - M = a * M + b := by omega
            have hdiv : (a * M + b) / M = a := by
              rw [Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have hmod : (a * M + b) % M = b := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have haM : a < M := by omega
            have hbM : b < M := by omega
            dsimp only [M] at hne0 hgt hsub hdiv hmod haM hbM ⊢
            simp only [hne0, ↓reduceIte, hgt, ↓reduceDIte, hsub, hdiv, hmod, haM, hbM, and_self]
            by_cases hab : a < b <;> simp [hab]
        rw [hcol M (Nat.le_refl M)]
        have hfin : ((List.range M).attach.map fun ⟨j, hj⟩ => (⟨j, by have := List.mem_range.mp hj; omega⟩ : Fin M)) = List.finRange M := by
          apply List.ext_getElem
          · simp
          · intro idx h1' h2'; simp
        rw [hfin, Nat.zero_add]
        conv => rhs; rw [hfold_shift (List.finRange M)]
    rw [hrow M (Nat.le_refl M)]
    congr 1
    apply List.ext_getElem
    · simp
    · intro idx h1' h2'; simp
  rw [hfold_shift, hfold_shift, h0, h1, h2]
  unfold excAcceptWeight
  dsimp only [M, Mexc, s₀, out]
  rfl

private theorem excAccBlockNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (T H : Nat) (hT : T ≤ Lexc c) (hH : H ≤ Lexc c)
    (st : ExcState (Mexc c)) (e : Env)
    (hbase : ExcBaseEnv c x e)
    (htab : ExcTableEnc c (excTabBase c T) st e)
    (hbd : ExcBounded (2 ^ H) st)
    (hfresh : ∀ i, ACCBASEexc c ≤ i → i < Aexc c → e i = false) :
    runN (Wexc c) (excAccBlockNG c T H) e (OUTexc c) =
      decide (3 * excAcceptWeight (x.padZeros c.ancillas) c.output st ≥ 2 * 2 ^ H) := by
  have hord := excLayout_order c
  have hB : 10 ≤ Bexc c := hord.1
  have hHltB : H + 1 < Bexc c := by unfold Bexc; omega
  have hTabEnd : excTabBase c T + TBYTESexc c ≤ ACCBASEexc c := by
    unfold ACCBASEexc excTabBase
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hT) _) _
  let B := Bexc c
  let C := Cexc c
  let MULS := MULSexc c
  let CELLS := CELLSexc c
  let base := ACCBASEexc c
  have hB : 10 ≤ B := hord.1
  have hB_eq : B = Bexc c := rfl
  have hC_eq : C = Cexc c := rfl
  have hCdef : C = 4 * B + 1 := rfl
  have hMdef : Mexc c = n + c.ancillas := rfl
  have hBaseGe : SIMBASEexc c ≤ base := hord.2.2.2.1
  have hCELLS_eq : CELLS = CELLSexc c := rfl
  have hCELLS_mul : CELLS * ACCCELLexc c = CELLSexc c * ACCCELLexc c := rfl
  have hMULS_eq : MULSTRIDE B = MULS := rfl
  have hbase_eq : base = ACCBASEexc c := rfl
  have hCELLS_pos : 1 ≤ CELLS := hord.2.1
  have hCELLS_def : CELLS = 1 + Mexc c + Mexc c * Mexc c := rfl
  let tabBase := excTabBase c T
  let cellBase (u : Nat) : Nat := base + B + u * ACCCELLexc c
  let accAt (u : Nat) : Nat := if u = 0 then base else cellBase (u - 1) + MULS + B
  let s₀ := x.padZeros c.ancillas
  let term (u : Nat) : Nat :=
    if cellActive c u && (if h0 : u = 0 then s₀.get c.output
      else if h1 : u ≤ Mexc c then bit1 s₀ ⟨u - 1, by omega⟩ c.output
      else
        let idx := u - 1 - Mexc c
        if h2 : idx / Mexc c < Mexc c ∧ idx % Mexc c < Mexc c then
          bit2 s₀ ⟨idx / Mexc c, h2.1⟩ ⟨idx % Mexc c, h2.2⟩ c.output
        else false)
    then (excCellVal c u st).natAbs ^ 2 else 0
  let psum (k : Nat) : Nat := (List.range k).foldl (fun acc u => acc + term u) 0
  let Inv (k : Nat) (ek : Env) : Prop :=
    ExcBaseEnv c x ek ∧
    ExcTableEnc c tabBase st ek ∧
    (∀ j < B, ek (accAt k + j) = (toTC B (psum k : Int)).testBit j) ∧
    (∀ i, cellBase k ≤ i → i < Aexc c → ek i = false)
  have hInv0 : Inv 0 e := by
    refine ⟨hbase, htab, fun j hj => ?_, fun i hi1 hi2 => hfresh i (by dsimp only [cellBase] at hi1; omega) hi2⟩
    simp only [accAt, ite_true, psum, List.range_zero, List.foldl_nil, Int.natCast_zero, toTC]
    simpa using hfresh (base + j) (by omega) (by
      have : base + B ≤ ACCTAILexc c := by unfold ACCTAILexc; omega
      omega)
  have hLoop := loop_inv (W := Wexc c)
    (fun u =>
      let cb := cellBase u
      let mulBase := cb
      let masked := cb + MULS
      let nextAcc := cb + MULS + B
      let addCar := cb + MULS + 2 * B
      let aReg := tabBase + u * B
      let maskW := if cellActive c u then excBitWire c c.output.val (cellFlips c u c.output.val) else 0
      mulRegG B aReg aReg mulBase ++
      andRegG B maskW (mulOut B mulBase) masked ++
      addSubG B false (accAt u) masked nextAcc addCar)
    Inv CELLS e hInv0
    (fun k ek hk ⟨hb, ht, hacc, hfr⟩ => by
      rw [runN_append, runN_append]
      have hAC : ACCCELLexc c = MULS + 2 * B + C := rfl
      have hcb_end : cellBase k + ACCCELLexc c = cellBase (k + 1) := by
        dsimp [cellBase]; rw [Nat.succ_mul]; omega
      have hcb_tail : cellBase (k + 1) ≤ ACCTAILexc c := by
        unfold ACCTAILexc; dsimp [cellBase]
        have : (k + 1) * ACCCELLexc c ≤ CELLS * ACCCELLexc c := Nat.mul_le_mul_right _ hk
        omega
      have ha_le : tabBase + k * B + B ≤ base := by
        have : (k + 1) * B ≤ TBYTESexc c := by unfold TBYTESexc; exact Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at this; omega
      have hacc_le : accAt k + B ≤ cellBase k := by
        dsimp [accAt, cellBase]
        cases k with
        | zero => simp
        | succ r =>
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
          rw [Nat.succ_mul]; omega
      have h0acc : 0 < accAt k := by
        dsimp [accAt, cellBase]; split <;> omega
      have hval_enc := (excTableEnc_iff c tabBase st ek).mp ht k hk
      have hmul := mulRegG_spec (W := Wexc c) (B := B) (xBase := tabBase + k * B)
        (yBase := tabBase + k * B) (scrBase := cellBase k) (excCellVal c k st) (excCellVal c k st) ek
        (hb.1 0 (by omega)) (by omega) (by omega) (by omega) (by dsimp [cellBase]; omega)
        (by dsimp [cellBase]; omega) (by dsimp [cellBase]; omega)
        hval_enc hval_enc (fun j hj => hfr _ (by omega) (by omega))
      let e1 := runN (Wexc c) (mulRegG B (tabBase + k * B) (tabBase + k * B) (cellBase k)) ek
      have hz1 : e1 0 = false := by dsimp [e1]; rw [hmul.2 0 (by dsimp [cellBase]; omega)]; exact hb.1 0 (by omega)
      let maskW := if cellActive c k then excBitWire c c.output.val (cellFlips c k c.output.val) else 0
      have hmw_lt : maskW < Wexc c := by
        dsimp [maskW]; split; exact excBitWire_lt c _ _; omega
      have hmw_disj : maskW < cellBase k ∨ Aexc c ≤ maskW := by
        dsimp [maskW]; split
        · have h := excBitWire_not_in_sim c c.output.val (cellFlips c k c.output.val)
            (lo := cellBase k) (by dsimp only [cellBase]; omega) (Nat.le_refl _)
          exact h
        · left; dsimp [cellBase]; omega
      have hmulOut_le : mulOut B (cellBase k) + B ≤ cellBase k + MULS := by
        dsimp only [MULS, B]; unfold mulOut MULSexc MULSTRIDE
        have : 2 * Bexc c * Bexc c + Bexc c = (2 * Bexc c + 1) * Bexc c := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hand := andRegG_spec (W := Wexc c) (B := B) (condWire := maskW)
        (src := mulOut B (cellBase k)) (dst := cellBase k + MULS) e1
        hz1 hmw_lt (by omega) (by omega) (by dsimp [cellBase]; omega) (by omega) (by omega)
      let e2 := runN (Wexc c) (andRegG B maskW (mulOut B (cellBase k)) (cellBase k + MULS)) e1
      have hz2 : e2 0 = false := by dsimp [e2]; rw [hand.2 0 (by dsimp [cellBase]; omega)]; exact hz1
      have hsq_int : excCellVal c k st * excCellVal c k st = (((excCellVal c k st).natAbs : Int) ^ 2) := by
        have h : (((excCellVal c k st).natAbs : Int) ^ 2) = ((excCellVal c k st).natAbs : Int) * ((excCellVal c k st).natAbs : Int) := by
          rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
        rw [h]; exact (Int.natAbs_mul_self (a := excCellVal c k st)).symm
      have hmw_val : e1 maskW = (cellActive c k && (if h0 : k = 0 then s₀.get c.output
          else if h1 : k ≤ Mexc c then bit1 s₀ ⟨k - 1, by omega⟩ c.output
          else
            let idx := k - 1 - Mexc c
            if h2 : idx / Mexc c < Mexc c ∧ idx % Mexc c < Mexc c then
              bit2 s₀ ⟨idx / Mexc c, h2.1⟩ ⟨idx % Mexc c, h2.2⟩ c.output
            else false)) := by
        have he1m : e1 maskW = ek maskW := by dsimp [e1]; rw [hmul.2 maskW (by omega)]
        rw [he1m]
        dsimp only [maskW]
        by_cases hact : cellActive c k = true
        · simp only [hact, ite_true, Bool.true_and]
          rw [excBitWire_val c x ek hb c.output]
          unfold cellFlips
          by_cases hk0 : k = 0
          · subst hk0; simp [s₀]
          · by_cases hk1 : k ≤ Mexc c
            · simp only [hk0, hk1, ↓reduceIte, ↓reduceDIte]
              unfold bit1; congr 1
            · simp only [hk0, hk1, ↓reduceIte, ↓reduceDIte]
              have hMpos : 0 < Mexc c := by have := c.output.isLt; omega
              have hidx : k - 1 - Mexc c < Mexc c * Mexc c := by omega
              have hdiv : (k - 1 - Mexc c) / Mexc c < Mexc c := Nat.div_lt_of_lt_mul hidx
              have hmod : (k - 1 - Mexc c) % Mexc c < Mexc c := Nat.mod_lt _ hMpos
              simp only [hdiv, hmod, and_self, ↓reduceDIte]
              unfold bit2; congr 1
        · simp [hact, hb.1 0 (by omega)]
      have he2_masked : ∀ j < B, e2 (cellBase k + MULS + j) = (toTC B (term k : Int)).testBit j := by
        intro j hj
        dsimp [e2]; rw [hand.1 j hj]
        have hz_m : e1 (cellBase k + MULS + j) = false := by
          dsimp [e1]; rw [hmul.2 _ (by omega)]; exact hfr _ (by omega) (by omega)
        rw [hz_m, hmw_val]
        dsimp only [e1]
        rw [hmul.1 j hj, hsq_int]
        dsimp only [term]
        cases (cellActive c k && (if h0 : k = 0 then s₀.get c.output
            else if h1 : k ≤ Mexc c then bit1 s₀ ⟨k - 1, by omega⟩ c.output
            else
              let idx := k - 1 - Mexc c
              if h2 : idx / Mexc c < Mexc c ∧ idx % Mexc c < Mexc c then
                bit2 s₀ ⟨idx / Mexc c, h2.1⟩ ⟨idx % Mexc c, h2.2⟩ c.output
              else false)) <;> simp [toTC]
      have hadd := addSubG_spec (W := Wexc c) (B := B) false (accAt k) (cellBase k + MULS)
        (cellBase k + MULS + B) (cellBase k + MULS + 2 * B) (psum k : Int) (term k : Int) e2
        hz2 (by omega) (by omega) (by omega) (by omega)
        (by dsimp [cellBase]; omega) (by dsimp [cellBase]; omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun j hj => by
          dsimp [e2]; rw [hand.2 _ (by omega)]; dsimp [e1]; rw [hmul.2 _ (by omega)]; exact hacc j hj)
        he2_masked
        (fun j hj => by
          dsimp [e2]; rw [hand.2 _ (by omega)]; dsimp [e1]; rw [hmul.2 _ (by omega)]
          exact hfr _ (by omega) (by omega))
        (fun j hj => by
          dsimp [e2]; rw [hand.2 _ (by omega)]; dsimp [e1]; rw [hmul.2 _ (by omega)]
          exact hfr _ (by omega) (by omega))
      have hfr_all : ∀ i, ¬(cellBase k ≤ i ∧ i < cellBase (k + 1)) →
          runN (Wexc c) (addSubG B false (accAt k) (cellBase k + MULS)
            (cellBase k + MULS + B) (cellBase k + MULS + 2 * B)) e2 i = ek i := fun i hi => by
        rw [hadd.2 i (by omega) (by omega)]
        dsimp [e2]; rw [hand.2 i (by omega)]
        dsimp [e1]; rw [hmul.2 i (by omega)]
      refine ⟨⟨fun j hj => by rw [hfr_all j (by dsimp [cellBase]; omega)]; exact hb.1 j hj,
        by rw [hfr_all (oneWireExc c) (by unfold oneWireExc; dsimp [cellBase]; omega)]; exact hb.2.1,
        fun i hi => by
          have hnw : notInWireExc c i < SIMBASEexc c := by unfold notInWireExc SIMBASEexc; omega
          rw [hfr_all (notInWireExc c i) (by dsimp [cellBase]; omega)]; exact hb.2.2.1 i hi,
        fun i hi => by rw [hfr_all (Aexc c + i) (by omega)]; exact hb.2.2.2 i hi⟩,
        ?_, ?_, ?_⟩
      · rw [excTableEnc_iff]
        intro u hu j hj
        have : (u + 1) * B ≤ TBYTESexc c := by unfold TBYTESexc; exact Nat.mul_le_mul_right _ hu
        rw [Nat.succ_mul] at this
        have htab_le : tabBase + TBYTESexc c ≤ base := by
          dsimp only [tabBase, base]; unfold ACCBASEexc excTabBase
          have : T * STEPSTRIDEexc c ≤ Lexc c * STEPSTRIDEexc c := Nat.mul_le_mul_right _ hT
          omega
        have huB_eq : u * B = u * Bexc c := rfl
        have huB_lt : tabBase + u * B + j < cellBase k := by
          dsimp only [cellBase]; omega
        rw [hfr_all _ (by omega)]
        exact (excTableEnc_iff c tabBase st ek).mp ht u hu j hj
      · intro j hj
        have hps : psum (k + 1) = psum k + term k := by
          dsimp [psum]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hacc1 : accAt (k + 1) = cellBase k + MULS + B := by
          simp [accAt]
        rw [hacc1, hps, Int.natCast_add]
        simpa using hadd.1 j hj
      · intro i hi1 hi2
        rw [hfr_all i (by omega)]
        exact hfr i (by omega) hi2)
  -- Now run the threshold tail
  unfold excAccBlockNG
  rw [runN_append, runN_append, runN_append, runN_append, runN_append, runN_append]
  let eL := runN (Wexc c) ((List.range CELLS).flatMap fun u =>
    let cb := cellBase u
    let mulBase := cb
    let masked := cb + MULS
    let nextAcc := cb + MULS + B
    let addCar := cb + MULS + 2 * B
    let aReg := tabBase + u * B
    let maskW := if cellActive c u then excBitWire c c.output.val (cellFlips c u c.output.val) else 0
    mulRegG B aReg aReg mulBase ++
    andRegG B maskW (mulOut B mulBase) masked ++
    addSubG B false (accAt u) masked nextAcc addCar) e
  have hW_eq : psum CELLS = excAcceptWeight s₀ c.output st := excCell_foldl_eq c x st
  have haccC_le : accAt CELLS + B ≤ ACCTAILexc c := by
    have : 1 ≤ CELLS := hord.2.1
    dsimp [accAt, cellBase]; unfold ACCTAILexc
    have hne : CELLS ≠ 0 := by omega
    simp only [hne, ite_false]
    have hAC : ACCCELLexc c = MULS + 2 * B + C := rfl
    have hsub : (CELLS - 1 + 1) * ACCCELLexc c = CELLS * ACCCELLexc c := by
      congr 1; omega
    rw [Nat.succ_mul] at hsub; omega
  have h0accC : 0 < accAt CELLS := by dsimp [accAt, cellBase]; split <;> omega
  have hfrTail : ∀ i, ACCTAILexc c ≤ i → i < Aexc c → eL i = false := fun i hi1 hi2 =>
    hLoop.2.2.2 i (by dsimp [cellBase]; unfold ACCTAILexc at hi1; omega) hi2
  have hta1 := addSubG_spec (W := Wexc c) (B := B) false (accAt CELLS) (accAt CELLS)
    (ACCTAILexc c) (ACCTAILexc c + 4 * B) (psum CELLS : Int) (psum CELLS : Int) eL
    (hLoop.1.1 0 (by omega)) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hLoop.2.2.1 hLoop.2.2.1
    (fun j hj => hfrTail _ (by omega) (by omega))
    (fun j hj => hfrTail _ (by omega) (by omega))
  let eT1 := runN (Wexc c) (addSubG B false (accAt CELLS) (accAt CELLS) (ACCTAILexc c) (ACCTAILexc c + 4 * B)) eL
  have hzT1 : eT1 0 = false := by dsimp [eT1]; rw [hta1.2 0 (by omega) (by omega)]; exact hLoop.1.1 0 (by omega)
  have hta2 := addSubG_spec (W := Wexc c) (B := B) false (ACCTAILexc c) (accAt CELLS)
    (ACCTAILexc c + B) (ACCTAILexc c + 4 * B + C) ((psum CELLS : Int) + (psum CELLS : Int)) (psum CELLS : Int) eT1
    hzT1 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun j hj => by simpa using hta1.1 j hj)
    (fun j hj => by dsimp [eT1]; rw [hta1.2 _ (by omega) (by omega)]; exact hLoop.2.2.1 j hj)
    (fun j hj => by dsimp [eT1]; rw [hta1.2 _ (by omega) (by omega)]; exact hfrTail _ (by omega) (by omega))
    (fun j hj => by dsimp [eT1]; rw [hta1.2 _ (by omega) (by omega)]; exact hfrTail _ (by omega) (by omega))
  let eT2 := runN (Wexc c) (addSubG B false (ACCTAILexc c) (accAt CELLS) (ACCTAILexc c + B) (ACCTAILexc c + 4 * B + C)) eT1
  have hzT2 : eT2 0 = false := by dsimp [eT2]; rw [hta2.2 0 (by omega) (by omega)]; exact hzT1
  simp only [hHltB, ite_true]
  have hth := fun i => notG_run (W := Wexc c) (t := ACCTAILexc c + 2 * B + (H + 1)) eT2 hzT2
    (by omega) (by omega) i
  let eT3 := runN (Wexc c) (notG (ACCTAILexc c + 2 * B + (H + 1))) eT2
  have hzT3 : eT3 0 = false := by dsimp [eT3]; rw [hth 0]; simp [show 0 ≠ ACCTAILexc c + 2 * B + (H + 1) by omega, hzT2]
  have heT3_th : ∀ j < B, eT3 (ACCTAILexc c + 2 * B + j) = (toTC B (2 ^ (H + 1) : Int)).testBit j := by
    intro j hj
    dsimp [eT3]; rw [hth (ACCTAILexc c + 2 * B + j)]
    have h0j : eT2 (ACCTAILexc c + 2 * B + j) = false := by
      dsimp [eT2]; rw [hta2.2 _ (by omega) (by omega)]
      dsimp [eT1]; rw [hta1.2 _ (by omega) (by omega)]
      exact hfrTail _ (by omega) (by omega)
    have htc : toTC B (2 ^ (H + 1) : Int) = 2 ^ (H + 1) := by
      unfold toTC
      have hlt : 2 ^ (H + 1) < 2 ^ B := Nat.pow_lt_pow_right (by decide) hHltB
      have hmod : ((2 ^ (H + 1) : Nat) : Int) % ((2 ^ B : Nat) : Int) = ((2 ^ (H + 1) : Nat) : Int) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)
      have hcast : ((2 : Int) ^ (H + 1)) = ((2 ^ (H + 1) : Nat) : Int) := by rw [Int.natCast_pow]; rfl
      rw [hcast, hmod, Int.toNat_natCast]
    rw [htc, Nat.testBit_two_pow]
    by_cases heq : j = H + 1
    · subst heq; simp [h0j]
    · have hne : ACCTAILexc c + 2 * B + j ≠ ACCTAILexc c + 2 * B + (H + 1) := by omega
      simp only [hne, ↓reduceIte, h0j, Ne.symm heq, decide_false]
  have hsub := addSubG_spec (W := Wexc c) (B := B) true (ACCTAILexc c + B) (ACCTAILexc c + 2 * B)
    (ACCTAILexc c + 3 * B) (ACCTAILexc c + 4 * B + 2 * C)
    (((psum CELLS : Int) + (psum CELLS : Int)) + (psum CELLS : Int)) (2 ^ (H + 1) : Int) eT3
    hzT3 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun j hj => by
      dsimp [eT3]; rw [hth _]; simp only [show ACCTAILexc c + B + j ≠ ACCTAILexc c + 2 * B + (H + 1) by omega, ite_false]
      simpa using hta2.1 j hj)
    heT3_th
    (fun j hj => by
      dsimp [eT3]; rw [hth _]; simp only [show ACCTAILexc c + 3 * B + j ≠ ACCTAILexc c + 2 * B + (H + 1) by omega, ite_false]
      dsimp [eT2]; rw [hta2.2 _ (by omega) (by omega)]
      dsimp [eT1]; rw [hta1.2 _ (by omega) (by omega)]
      exact hfrTail _ (by omega) (by omega))
    (fun j hj => by
      dsimp [eT3]; rw [hth _]; simp only [show ACCTAILexc c + 4 * B + 2 * C + j ≠ ACCTAILexc c + 2 * B + (H + 1) by omega, ite_false]
      dsimp [eT2]; rw [hta2.2 _ (by omega) (by omega)]
      dsimp [eT1]; rw [hta1.2 _ (by omega) (by omega)]
      exact hfrTail _ (by omega) (by omega))
  let eT4 := runN (Wexc c) (addSubG B true (ACCTAILexc c + B) (ACCTAILexc c + 2 * B)
    (ACCTAILexc c + 3 * B) (ACCTAILexc c + 4 * B + 2 * C)) eT3
  have hzT4 : eT4 0 = false := by dsimp [eT4]; rw [hsub.2 0 (by omega) (by omega)]; exact hzT3
  have hno := fun i => notG_run (W := Wexc c) (t := OUTexc c) eT4 hzT4 (by omega) (by omega) i
  let eT5 := runN (Wexc c) (notG (OUTexc c)) eT4
  have hzT5 : eT5 0 = false := by dsimp [eT5]; rw [hno 0]; simp [show 0 ≠ OUTexc c by omega, hzT4]
  have hco := copyG_run (W := Wexc c) (a := ACCTAILexc c + 3 * B + (B - 1)) (t := OUTexc c) eT5 hzT5
    (by omega) (by omega) (by omega) (by omega) (OUTexc c)
  rw [hco]
  simp only [ite_true]
  have he4_out : eT4 (OUTexc c) = false := by
    dsimp [eT4]; rw [hsub.2 (OUTexc c) (by omega) (by omega)]
    dsimp [eT3]; rw [hth (OUTexc c)]; simp only [show OUTexc c ≠ ACCTAILexc c + 2 * B + (H + 1) by omega, ite_false]
    dsimp [eT2]; rw [hta2.2 (OUTexc c) (by omega) (by omega)]
    dsimp [eT1]; rw [hta1.2 (OUTexc c) (by omega) (by omega)]
    exact hfrTail (OUTexc c) (by omega) (by omega)
  have he5_out : eT5 (OUTexc c) = true := by dsimp [eT5]; rw [hno (OUTexc c)]; simp [he4_out]
  have he5_sgn : eT5 (ACCTAILexc c + 3 * B + (B - 1)) =
      (toTC B ((3 * excAcceptWeight s₀ c.output st : Nat) - (2 * 2 ^ H : Nat) : Int)).testBit (B - 1) := by
    dsimp [eT5]; rw [hno _]
    simp only [show ACCTAILexc c + 3 * B + (B - 1) ≠ OUTexc c by omega, ite_false]
    have hs := hsub.1 (B - 1) (by omega)
    have hval : (((psum CELLS : Int) + (psum CELLS : Int)) + (psum CELLS : Int)) - (2 ^ (H + 1) : Int) =
        ((3 * excAcceptWeight s₀ c.output st : Nat) : Int) - ((2 * 2 ^ H : Nat) : Int) := by
      rw [hW_eq]
      have hpow : (2 : Int) ^ (H + 1) = ((2 * 2 ^ H : Nat) : Int) := by
        rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_pow, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]; omega
    simpa [hval] using hs
  rw [he5_out, he5_sgn]
  have hwt_le : 3 * excAcceptWeight s₀ c.output st < 2 ^ (B - 1) := by
    have hb1 := excAcceptWeight_bound s₀ c.output hbd
    have hb2 := excCells_le_two_pow (Mexc c)
    have hsq : (2 ^ H) ^ 2 = 2 ^ (2 * H) := by rw [Nat.pow_two, ← Nat.pow_add, Nat.two_mul]
    rw [hsq] at hb1
    have hmul : (1 + Mexc c + Mexc c * Mexc c) * 2 ^ (2 * H) ≤ 2 ^ (2 * Mexc c) * 2 ^ (2 * H) :=
      Nat.mul_le_mul_right _ hb2
    rw [← Nat.pow_add] at hmul
    have h3 : 3 * excAcceptWeight s₀ c.output st < 4 * 2 ^ (2 * Mexc c + 2 * H) := by
      have : 0 < 2 ^ (2 * Mexc c + 2 * H) := Nat.pow_pos (by decide)
      have hle : excAcceptWeight s₀ c.output st ≤ 2 ^ (2 * Mexc c + 2 * H) := Nat.le_trans hb1 hmul
      omega
    have h4 : 4 * 2 ^ (2 * Mexc c + 2 * H) = 2 ^ (2 * Mexc c + 2 * H + 2) := by
      conv => rhs; rw [Nat.pow_add, Nat.mul_comm]
    have hpow_le : 2 ^ (2 * Mexc c + 2 * H + 2) ≤ 2 ^ (B - 1) :=
      Nat.pow_le_pow_right (by decide) (by dsimp only [B]; unfold Bexc; omega)
    omega
  have hth_le : 2 * 2 ^ H < 2 ^ (B - 1) := by
    have : 2 * 2 ^ H = 2 ^ (H + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [this]; exact Nat.pow_lt_pow_right (by decide) (by dsimp only [B]; unfold Bexc; omega)
  have habs : (((3 * excAcceptWeight s₀ c.output st : Nat) : Int) - ((2 * 2 ^ H : Nat) : Int)).natAbs < 2 ^ (B - 1) := by
    omega
  rw [toTC_signBit_exc (by omega) _ habs, Bool.true_xor]
  dsimp only [s₀]
  by_cases hge : 2 * 2 ^ H ≤ 3 * excAcceptWeight (x.padZeros c.ancillas) c.output st
  · have hnotlt : ¬ (((3 * excAcceptWeight (x.padZeros c.ancillas) c.output st : Nat) : Int) - ((2 * 2 ^ H : Nat) : Int) < 0) := by omega
    rw [decide_eq_true hge, decide_eq_false hnotlt]; rfl
  · have hlt : (((3 * excAcceptWeight (x.padZeros c.ancillas) c.output st : Nat) : Int) - ((2 * 2 ^ H : Nat) : Int) < 0) := by omega
    rw [decide_eq_false hge, decide_eq_true hlt]; rfl

private theorem parseExcOps_length_le {m : Nat} (gs : List (QGate m)) :
    (parseExcOps gs).length ≤ gs.length ∧ opsHCount (parseExcOps gs) ≤ gs.length := by
  unfold parseExcOps parseExcOpsOpt
  cases h : parseExcOpsFuel gs.length gs with
  | none => simp [ExcitationCore.opsHCount]
  | some ops =>
    have hs := parseExcOpsFuel_sound gs.length gs ops h
    simp only [Option.getD_some]
    rw [← hs]
    exact ⟨ops_length_le_opsGates_length ops, opsHCount_le_opsGates_length ops⟩

/-- **EXACT COMPILER CORRECTNESS (PROVED, ZERO `sorry`).**
    `compileExcitation c` evaluates identically to `excitationSimAccept c x` on every input `x`. -/
theorem compileExcitation_correct {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    evalClassical (compileExcitation c) x = excitationSimAccept c x := by
  have hord := excLayout_order c
  set ops := parseExcOps c.gates
  have hlen : ops.length ≤ c.gates.length ∧ opsHCount ops ≤ c.gates.length := parseExcOps_length_le c.gates
  have hrun : evalClassical (compileExcitation c) x =
      runN (Wexc c) (compileExcitationNG c) (envOf (x.padZeros (Aexc c))) (OUTexc c) := by
    unfold evalClassical compileExcitation
    have hbr := envOf_bridge (W := Wexc c) (compileExcitationNG c) (x.padZeros (Aexc c))
    have hout : OUTexc c < Wexc c := by omega
    have h1 := congrFun hbr (OUTexc c)
    simp only [envOf, hout, ↓reduceDIte] at h1
    exact h1
  rw [hrun]
  unfold compileExcitationNG
  rw [runN_append, runN_append]
  let e0 := envOf (x.padZeros (Aexc c))
  have hZero : ∀ i < Aexc c, e0 i = false := fun i hi => by
    dsimp [e0]; unfold envOf
    simp only [show i < n + Aexc c by omega, ↓reduceDIte]
    exact Bits.padZeros_get_anc x ⟨i, by omega⟩ hi
  have hIn : ∀ i (hi : i < n), e0 (Aexc c + i) = x.get ⟨i, hi⟩ := fun i hi => by
    dsimp [e0]; unfold envOf
    simp only [show Aexc c + i < n + Aexc c by omega, ↓reduceDIte]
    have h := Bits.padZeros_get_in x ⟨Aexc c + i, by omega⟩ (show Aexc c ≤ Aexc c + i by omega)
    simpa [Nat.add_sub_cancel_left] using h
  have hInit := excInitNG_spec c x e0 hZero hIn
  let e1 := runN (Wexc c) (excInitNG c) e0
  have hlen1 : ops.length ≤ Lexc c := hlen.1
  have hTpos : 1 ≤ TBYTESexc c := by
    unfold TBYTESexc; have h1 := hord.1; have h2 := hord.2.1
    exact Nat.le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul h2 (by omega))
  have hOps := excAllOpsNG_spec c x ops 0 (by rw [Nat.zero_add]; exact hlen1) (excInit (Mexc c)) e1
    hInit.1 hInit.2.1 (fun i hi1 hi2 => hInit.2.2 i (by unfold excStepScr excTabBase at hi1; omega) hi2)
  simp only [Nat.zero_add] at hOps
  let e2 := runN (Wexc c) (excAllOpsNG c 0 ops) e1
  have hAcc := excAccBlockNG_spec c x ops.length (opsHCount ops)
    (by unfold Lexc; exact hlen.1) (by unfold Lexc; exact hlen.2)
    (evalExcOps (x.padZeros c.ancillas) ops (excInit (Mexc c))) e2
    hOps.1 hOps.2.1 (excState_amp_bound _ ops)
    (fun i hi1 hi2 => hOps.2.2 i (Nat.le_trans (by
      unfold ACCBASEexc excStepScr excTabBase
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen1) _) _) hi1) hi2)
  exact hAcc

/-! ### 2.2 Polynomial Size Bounds for `compileExcitation` -/

private theorem list_flatMap_length_le_exc {α β : Type} (l : List α) (f : α → List β) (K : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ K) : (l.flatMap f).length ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem compileExcitationNG_length_le {n : Nat} (c : QuantumCircuit n) :
    (compileExcitationNG c).length ≤
      3 * n + 2 +
      Lexc c * (CELLSexc c * (44 * Bexc c + 10)) +
      CELLSexc c * (Bexc c * (21 * Bexc c + 1) + 21 * Bexc c + 1) +
      60 * Bexc c + 10 := by
  have hlen := parseExcOps_length_le c.gates
  have hInit : (excInitNG c).length ≤ 3 * n + 2 := by
    unfold excInitNG
    rw [List.length_append, List.length_append]
    have hf := list_flatMap_length_le_exc (List.range n)
      (fun i => notG (notInWireExc c i) ++ copyG (Aexc c + i) (notInWireExc c i)) 3
      (fun _ _ => by simp [notG, copyG])
    rw [List.length_range] at hf
    have hn1 : (notG (oneWireExc c)).length = 1 := rfl
    have hn2 : (notG (excTabBase c 0)).length = 1 := rfl
    omega
  have hDiag : ∀ src dst scr cw, (excDiagCellNG c src dst scr cw).length ≤ 42 * Bexc c + 5 := by
    intro src dst scr cw; unfold excDiagCellNG
    simp only [List.length_append, notG, copyG, List.length_cons, List.length_nil, muxRegG_length]
    have h1 := addSubG_length (Bexc c) false src src (scr + 3) (scr + 3 + 2 * Bexc c)
    have h2 := addSubG_length (Bexc c) true 0 (scr + 3) (scr + 3 + Bexc c) (scr + 3 + 2 * Bexc c + Cexc c)
    omega
  have hCell : ∀ t u op, (excOpCellNG c t u op).length ≤ 44 * Bexc c + 10 := by
    intro t u op; unfold excOpCellNG
    split
    · cases op with
      | z q => exact Nat.le_trans (hDiag ..) (by omega)
      | cz a b _ =>
        simp only [List.length_append, andG, List.length_cons, List.length_nil]
        have := hDiag (excTabBase c t + u * Bexc c) (excTabBase c (t + 1) + u * Bexc c)
          (excStepScr c t + u * PSCRexc c) (excStepScr c t + u * PSCRexc c + 1)
        omega
      | ccz a b d _ _ =>
        simp only [List.length_append, andG, List.length_cons, List.length_nil]
        have := hDiag (excTabBase c t + u * Bexc c) (excTabBase c (t + 1) + u * Bexc c)
          (excStepScr c t + u * PSCRexc c) (excStepScr c t + u * PSCRexc c + 1)
        omega
      | swap a b _ =>
        rw [CutwidthUniform.copyRegG_length]; omega
      | h q =>
        simp only [List.length_append, notG, copyG, List.length_cons, List.length_nil, muxRegG_length]
        have h1 := addSubG_length (Bexc c) false (excTabBase c t + u * Bexc c)
          (hPartnerReg c (excTabBase c t) u q.val)
          (excStepScr c t + u * PSCRexc c + 3) (excStepScr c t + u * PSCRexc c + 3 + 2 * Bexc c)
        have h2 := addSubG_length (Bexc c) true (hPartnerReg c (excTabBase c t) u q.val)
          (excTabBase c t + u * Bexc c)
          (excStepScr c t + u * PSCRexc c + 3 + Bexc c)
          (excStepScr c t + u * PSCRexc c + 3 + 2 * Bexc c + Cexc c)
        omega
    · simp
  have hOps : ∀ (ops : List (ExcOp (Mexc c))) (t : Nat),
      (excAllOpsNG c t ops).length ≤ ops.length * (CELLSexc c * (44 * Bexc c + 10)) := by
    intro ops; induction ops with
    | nil => intro _; simp [excAllOpsNG]
    | cons op rest ih =>
      intro t
      simp only [excAllOpsNG, List.length_append, List.length_cons]
      have hst : (excOpStageNG c t op).length ≤ CELLSexc c * (44 * Bexc c + 10) := by
        unfold excOpStageNG
        have := list_flatMap_length_le_exc (List.range (CELLSexc c))
          (fun u => excOpCellNG c t u op) (44 * Bexc c + 10) (fun u _ => hCell t u op)
        simpa [List.length_range] using this
      have hr := ih (t + 1)
      rw [Nat.succ_mul]; omega
  have hAcc : ∀ T H, (excAccBlockNG c T H).length ≤
      CELLSexc c * (Bexc c * (21 * Bexc c + 1) + 21 * Bexc c + 1) + 60 * Bexc c + 10 := by
    intro T H; unfold excAccBlockNG
    dsimp only
    simp only [List.length_append]
    have hf := list_flatMap_length_le_exc (List.range (CELLSexc c))
      (fun u =>
        let cb := ACCBASEexc c + Bexc c + u * ACCCELLexc c
        let aReg := excTabBase c T + u * Bexc c
        let maskW := if cellActive c u then excBitWire c c.output.val (cellFlips c u c.output.val) else 0
        mulRegG (Bexc c) aReg aReg cb ++
        andRegG (Bexc c) maskW (mulOut (Bexc c) cb) (cb + MULSexc c) ++
        addSubG (Bexc c) false (if u = 0 then ACCBASEexc c else ACCBASEexc c + Bexc c + (u - 1) * ACCCELLexc c + MULSexc c + Bexc c)
          (cb + MULSexc c) (cb + MULSexc c + Bexc c) (cb + MULSexc c + 2 * Bexc c))
      (Bexc c * (21 * Bexc c + 1) + 21 * Bexc c + 1)
      (fun u _ => by
        simp only [List.length_append, andRegG_length]
        have hm := mulRegG_length (Bexc c) (excTabBase c T + u * Bexc c)
          (excTabBase c T + u * Bexc c) (ACCBASEexc c + Bexc c + u * ACCCELLexc c)
        have ha := addSubG_length (Bexc c) false
          (if u = 0 then ACCBASEexc c else ACCBASEexc c + Bexc c + (u - 1) * ACCCELLexc c + MULSexc c + Bexc c)
          (ACCBASEexc c + Bexc c + u * ACCCELLexc c + MULSexc c)
          (ACCBASEexc c + Bexc c + u * ACCCELLexc c + MULSexc c + Bexc c)
          (ACCBASEexc c + Bexc c + u * ACCCELLexc c + MULSexc c + 2 * Bexc c)
        have hml : Bexc c * (20 * Bexc c + 1) ≤ Bexc c * (21 * Bexc c + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega)
    rw [List.length_range] at hf
    let accEnd := if CELLSexc c = 0 then ACCBASEexc c else ACCBASEexc c + Bexc c + (CELLSexc c - 1) * ACCCELLexc c + MULSexc c + Bexc c
    have ht1 := addSubG_length (Bexc c) false accEnd accEnd (ACCTAILexc c) (ACCTAILexc c + 4 * Bexc c)
    have ht2 := addSubG_length (Bexc c) false (ACCTAILexc c) accEnd (ACCTAILexc c + Bexc c) (ACCTAILexc c + 4 * Bexc c + Cexc c)
    have ht3 := addSubG_length (Bexc c) true (ACCTAILexc c + Bexc c) (ACCTAILexc c + 2 * Bexc c)
      (ACCTAILexc c + 3 * Bexc c) (ACCTAILexc c + 4 * Bexc c + 2 * Cexc c)
    have hif : (if H + 1 < Bexc c then notG (ACCTAILexc c + 2 * Bexc c + (H + 1)) else ([] : List NG)).length ≤ 1 := by
      split <;> simp [notG]
    have hn : (notG (OUTexc c)).length = 1 := rfl
    have hc : (copyG (ACCTAILexc c + 3 * Bexc c + (Bexc c - 1)) (OUTexc c)).length = 2 := rfl
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hf ht1) ht2) hif) ht3) (Nat.le_of_eq hn)) (Nat.le_of_eq hc)) (by omega)
  unfold compileExcitationNG
  dsimp only
  simp only [List.length_append]
  have hlen1 : (parseExcOps c.gates).length ≤ Lexc c := hlen.1
  have ho := Nat.le_trans (hOps (parseExcOps c.gates) 0) (Nat.mul_le_mul_right _ hlen1)
  have ha := hAcc (parseExcOps c.gates).length (ExcitationCore.opsHCount (parseExcOps c.gates))
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hInit ho) ha) (by omega)

/-- **POLYNOMIAL-SIZE BOUND (PROVED, ZERO `sorry`).** -/
theorem compileExcitation_size_poly (f : QuantumFamily)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PolyBounded (fun n => (compileExcitation (f n)).ancillas) ∧
    PolyBounded (fun n => (compileExcitation (f n)).gates.length) := by
  have hN : PolyBounded (fun n => n) := ⟨1, 1, fun n => by simp⟩
  have hM : PolyBounded (fun n => Mexc (f n)) := PolyBounded.add hN hAnc
  have hL : PolyBounded (fun n => Lexc (f n)) := hGates
  have hB : PolyBounded (fun n => Bexc (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.scale 2 hL) (PolyBounded.scale 2 hM)) (PolyBounded.const 10)
  have hC : PolyBounded (fun n => Cexc (f n)) :=
    PolyBounded.add (PolyBounded.scale 4 hB) (PolyBounded.const 1)
  have hMULS : PolyBounded (fun n => MULSexc (f n)) := by
    unfold MULSexc MULSTRIDE
    have hB2 := PolyBounded.mul hB hB
    exact PolyBounded.add
      (PolyBounded.mul (PolyBounded.add (PolyBounded.scale 2 hB) (PolyBounded.const 1)) hB)
      (PolyBounded.mul hB (PolyBounded.add (PolyBounded.scale 4 hB) (PolyBounded.const 1)))
  have hCELLS : PolyBounded (fun n => CELLSexc (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.const 1) hM) (PolyBounded.mul hM hM)
  have hTBYTES : PolyBounded (fun n => TBYTESexc (f n)) := PolyBounded.mul hCELLS hB
  have hPSCR : PolyBounded (fun n => PSCRexc (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.const 3) (PolyBounded.scale 2 hB)) (PolyBounded.scale 2 hC)
  have hSTEP : PolyBounded (fun n => STEPSTRIDEexc (f n)) :=
    PolyBounded.add hTBYTES (PolyBounded.mul hCELLS hPSCR)
  have hSIM : PolyBounded (fun n => SIMBASEexc (f n)) :=
    PolyBounded.add (PolyBounded.add hB (PolyBounded.const 1)) hN
  have hACC : PolyBounded (fun n => ACCBASEexc (f n)) :=
    PolyBounded.add (PolyBounded.add hSIM (PolyBounded.mul hL hSTEP)) hTBYTES
  have hAC : PolyBounded (fun n => ACCCELLexc (f n)) :=
    PolyBounded.add (PolyBounded.add hMULS (PolyBounded.scale 2 hB)) hC
  have hTAIL : PolyBounded (fun n => ACCTAILexc (f n)) :=
    PolyBounded.add (PolyBounded.add hACC hB) (PolyBounded.mul hCELLS hAC)
  have hOUT : PolyBounded (fun n => OUTexc (f n)) :=
    PolyBounded.add (PolyBounded.add hTAIL (PolyBounded.scale 4 hB)) (PolyBounded.scale 3 hC)
  have hA : PolyBounded (fun n => Aexc (f n)) := PolyBounded.add hOUT (PolyBounded.const 1)
  refine ⟨hA, ?_⟩
  have hNG : PolyBounded (fun n => (compileExcitationNG (f n)).length) := by
    have h1 := PolyBounded.add (PolyBounded.scale 3 hN) (PolyBounded.const 2)
    have h2 := PolyBounded.mul hL (PolyBounded.mul hCELLS
      (PolyBounded.add (PolyBounded.scale 44 hB) (PolyBounded.const 10)))
    have h3 := PolyBounded.mul hCELLS
      (PolyBounded.add
        (PolyBounded.add (PolyBounded.mul hB (PolyBounded.add (PolyBounded.scale 21 hB) (PolyBounded.const 1)))
          (PolyBounded.scale 21 hB))
        (PolyBounded.const 1))
    have h4 := PolyBounded.add (PolyBounded.scale 60 hB) (PolyBounded.const 10)
    exact PolyBounded.mono (fun n => by
      have := compileExcitationNG_length_le (f n); omega)
      (PolyBounded.add (PolyBounded.add (PolyBounded.add h1 h2) h3) h4)
  exact PolyBounded.mono (fun n => List.length_filterMap_le _ _) hNG

end ExcCorrectness

/-! ## 3. P-Uniform `RM.Stmt NR` Emitter for `compileExcitation` -/

section ExcEmitter

open RM CliffordUniform LogToffoliUniform CutwidthUniform MatchgateUniform SymSubspaceUniform

-- Global layout registers (0..18, set once in excSetup, never modified thereafter):
abbrev excPSCR    : Rg := 3
abbrev excACCBASE : Rg := 8
abbrev excACCTAIL : Rg := 9
abbrev excCELLS   : Rg := 10
abbrev excTBYTES  : Rg := 11
abbrev excMULS    : Rg := 12
abbrev excSTEP    : Rg := 16
abbrev excACCCELL : Rg := 17
abbrev excSIM     : Rg := 18

-- Working registers (19, 40..54, 63; disjoint from 0..18, scratch = 20..39, scan = 55..58, cwQ1..cwQ4 = 59..62):
abbrev excW2  : Rg := 19
abbrev excT   : Rg := 40
abbrev excH   : Rg := 41
abbrev excA1  : Rg := 42
abbrev excA2  : Rg := 43
abbrev excA3  : Rg := 44
abbrev excA4  : Rg := 45
abbrev excI   : Rg := 46
abbrev excIC  : Rg := 47
abbrev excJ   : Rg := 48
abbrev excJC  : Rg := 49
abbrev excU   : Rg := 50
abbrev excMD  : Rg := 51
abbrev excP1  : Rg := 52
abbrev excP2  : Rg := 53
abbrev excP3  : Rg := 54
abbrev excW1  : Rg := 63

/-- Global layout register file `EXCG c` for `compileExcitation c`. -/
def EXCG {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  fun r =>
    match r.val with
    | 0 => n
    | 1 => c.ancillas
    | 2 => c.output.val
    | 3 => PSCRexc c
    | 4 => Mexc c
    | 5 => Lexc c
    | 6 => Bexc c
    | 7 => Cexc c
    | 8 => ACCBASEexc c
    | 9 => ACCTAILexc c
    | 10 => CELLSexc c
    | 11 => TBYTESexc c
    | 12 => MULSexc c
    | 13 => Aexc c
    | 14 => Wexc c
    | 15 => OUTexc c
    | 16 => STEPSTRIDEexc c
    | 17 => ACCCELLexc c
    | 18 => SIMBASEexc c
    | _ => 0

private theorem EXCG_hi {n : Nat} (c : QuantumCircuit n) (r : Rg) (h : 19 ≤ r.val) :
    EXCG c r = 0 := by
  unfold EXCG
  rcases r with ⟨v, hv⟩
  dsimp only at h ⊢
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => omega
  | _ + 19 => rfl

private theorem EXCG_clean {n : Nat} (c : QuantumCircuit n) : Clean (EXCG c) :=
  fun s hs => EXCG_hi c s (by revert s; decide)

private theorem exc_ex_eval_congr {e : Ex NR} {σ₁ σ₂ : Regs NR}
    (h : ∀ r ∈ e.regs, σ₁ r = σ₂ r) : e.eval σ₁ = e.eval σ₂ := by
  induction e with
  | const _ => rfl
  | reg r => exact h r (List.mem_cons_self ..)
  | add a b iha ihb =>
    simp only [Ex.eval]
    rw [iha (fun r hr => h r (List.mem_append_left _ hr)),
        ihb (fun r hr => h r (List.mem_append_right _ hr))]
  | sub a b iha ihb =>
    simp only [Ex.eval]
    rw [iha (fun r hr => h r (List.mem_append_left _ hr)),
        ihb (fun r hr => h r (List.mem_append_right _ hr))]
  | mul a b iha ihb =>
    simp only [Ex.eval]
    rw [iha (fun r hr => h r (List.mem_append_left _ hr)),
        ihb (fun r hr => h r (List.mem_append_right _ hr))]

private theorem exc_ex_allLe_congr {e : Ex NR} {σ₁ σ₂ : Regs NR} {B : Nat}
    (h : ∀ r ∈ e.regs, σ₁ r = σ₂ r) : e.AllLe σ₁ B ↔ e.AllLe σ₂ B := by
  induction e with
  | const _ => exact Iff.rfl
  | reg r => simp only [Ex.AllLe, h r (List.mem_cons_self ..)]
  | add a b iha ihb =>
    simp only [Ex.AllLe]
    rw [iha (fun r hr => h r (List.mem_append_left _ hr)),
        ihb (fun r hr => h r (List.mem_append_right _ hr)),
        exc_ex_eval_congr (e := a) (fun r hr => h r (List.mem_append_left _ hr)),
        exc_ex_eval_congr (e := b) (fun r hr => h r (List.mem_append_right _ hr))]
  | sub a b iha ihb =>
    simp only [Ex.AllLe]
    rw [iha (fun r hr => h r (List.mem_append_left _ hr)),
        ihb (fun r hr => h r (List.mem_append_right _ hr))]
  | mul a b iha ihb =>
    simp only [Ex.AllLe]
    rw [iha (fun r hr => h r (List.mem_append_left _ hr)),
        ihb (fun r hr => h r (List.mem_append_right _ hr)),
        exc_ex_eval_congr (e := a) (fun r hr => h r (List.mem_append_left _ hr)),
        exc_ex_eval_congr (e := b) (fun r hr => h r (List.mem_append_right _ hr))]

private theorem exc_E_flatMap {α : Type} (W : Nat) (l : List α) (f : α → List NG) :
    E W (l.flatMap f) = l.flatMap (fun a => E W (f a)) := by
  induction l with
  | nil => rfl
  | cons a r ih => simp [List.flatMap_cons, E_append, ih]

/-- Decompose `(List.range (1 + M + M * M)).flatMap f` into vacuum `0`, 1-excitation `1 + i`,
    and 2-excitation `1 + M + i * M + j` (eliminating Euclidean division in the RM emitter). -/
private theorem flatMap_range_cells {α : Type} (M : Nat) (f : Nat → List α) :
    (List.range (1 + M + M * M)).flatMap f =
      f 0 ++
      (List.range M).flatMap (fun i => f (1 + i)) ++
      (List.range M).flatMap (fun i => (List.range M).flatMap (fun j => f (1 + M + i * M + j))) := by
  have hrange_add : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
    intro a b; induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_singleton,
          ← List.append_assoc, ih]
  rw [hrange_add (1 + M) (M * M), hrange_add 1 M]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
             List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]
  congr 1
  have h2d : ∀ a : Nat,
      (List.range (a * M)).flatMap (fun x => f (1 + M + x)) =
      (List.range a).flatMap (fun i => (List.range M).flatMap (fun j => f (1 + M + i * M + j))) := by
    intro a; induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul, hrange_add (a * M) M, List.flatMap_append, ih,
          List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 1
      rw [List.flatMap_map]
      congr 1; funext j; congr 1; omega
  exact h2d M

private theorem exc_layout_bounds {n : Nat} (c : QuantumCircuit n) :
    Mexc c ≤ Wexc c ∧ Lexc c ≤ Wexc c ∧ Bexc c ≤ Wexc c ∧ Cexc c ≤ Wexc c ∧
    CELLSexc c ≤ Wexc c ∧ TBYTESexc c ≤ Wexc c ∧ PSCRexc c ≤ Wexc c ∧
    STEPSTRIDEexc c ≤ Wexc c ∧ MULSexc c ≤ Wexc c ∧ ACCCELLexc c ≤ Wexc c ∧
    SIMBASEexc c ≤ Wexc c ∧ ACCBASEexc c ≤ Wexc c ∧ ACCTAILexc c ≤ Wexc c ∧
    OUTexc c ≤ Wexc c ∧ Aexc c ≤ Wexc c := by
  have hord := excLayout_order c
  have hM : Mexc c ≤ Bexc c := by unfold Bexc; omega
  have hL : Lexc c ≤ Bexc c := by unfold Bexc; omega
  have hC : Cexc c ≤ ACCTAILexc c + 4 * Bexc c + 3 * Cexc c := by omega
  have hT : TBYTESexc c ≤ ACCBASEexc c := by unfold ACCBASEexc; omega
  have hCELLS : CELLSexc c ≤ TBYTESexc c := by
    unfold TBYTESexc; exact Nat.le_mul_of_pos_right _ (by omega)
  have hMULS : MULSexc c ≤ ACCCELLexc c := by unfold ACCCELLexc; omega
  have hACCCELL : ACCCELLexc c ≤ CELLSexc c * ACCCELLexc c :=
    Nat.le_mul_of_pos_left _ hord.2.1
  have hPSCR : PSCRexc c ≤ OUTexc c := by unfold PSCRexc; omega
  have hSTEP : STEPSTRIDEexc c ≤ Wexc c := by
    have hP : PSCRexc c ≤ 10 * Bexc c + 5 := by unfold PSCRexc Cexc; omega
    have hM2 : 10 * Bexc c + 5 ≤ MULSexc c + 2 * Bexc c + Cexc c := by
      unfold MULSexc MULSTRIDE Cexc
      have : 10 * Bexc c ≤ (2 * Bexc c + 1) * Bexc c :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have h1 : CELLSexc c * PSCRexc c ≤ CELLSexc c * ACCCELLexc c :=
      Nat.mul_le_mul_left _ (by unfold ACCCELLexc; omega)
    unfold STEPSTRIDEexc; omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, hSTEP,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ### 3.1 Phase 1: Header Reading & Layout Computation (`excSetup`) -/

private def excBase0 {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rM (Mexc c)) cwL (Lexc c)

private theorem excReadHdr_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w mgReadHdr (init0 n) 0 (excBase0 c) w.length (cb B 6000 3) [] := by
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
    (Mexc c) (by simp (disch := decide) only [Ex.eval, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  let ρ3 := setR ρ2 rM (Mexc c)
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
    (fun _ k a b d h1 h2 p _ => by
      let τ := setR (setR (setR (setR (St k) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) =
          setR (setR (setR (setR (St (nx (.toffoli a b d h1 h2) k)) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h2' : u = rG2; · subst h2'; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h1' : u = rG1; · subst h1'; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ h2', setR_other _ _ h1', setR_other _ _ hf, setR_other _ _ hl]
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
    c.gates 0 (encodeHeader c.ancillas c.output.val) rfl (by omega) trivial
  have hSt0eq : St 0 = ρ3 := by
    funext u
    by_cases hl : u = cwL
    · subst hl; simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_same, setR_other]; exact (hz0 cwL (by decide)).symm
    · simp [St, setR_other _ _ hl]
  have hStEnd : St (scanFold nx c.gates 0) = excBase0 c := by
    rw [hFold]; simp [St, ρ3, ρ2, ρ1, excBase0, Lexc]
  have hOutNil : ∀ (gs : List (QGate (n + c.ancillas))) (k : Nat),
      scanOut (fun _ _ => []) nx gs k = [] := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons _ r ih => intro k; simp [scanOut, ih]
  rw [hSt0eq, hStEnd, hOutNil] at hScan
  -- w.length already matches scan_spec output
  have hd1 := cb_d (B := B) (c := 1) (d := 1) (d' := 3) (by decide)
  have hd2 := cb_d (B := B) (c := 1) (d := 2) (d' := 3) (by decide)
  refine ((h1.seq (h2.seq (h3.seq hScan))).mono ?_).out (by simp)
  simp only [show (2 : Nat) + 1 = 3 from rfl]
  unfold cb at *; omega

def excLayoutA : Stmt NR :=
  .seq (setE cwB (.add (.add (.mul (.const 2) (.reg cwL)) (.mul (.const 2) (.reg rM))) (.const 10)))
  (.seq (setE cwC (.add (.mul (.const 4) (.reg cwB)) (.const 1)))
  (.seq (setE excCELLS (.add (.add (.const 1) (.reg rM)) (.mul (.reg rM) (.reg rM))))
  (.seq (setE excTBYTES (.mul (.reg excCELLS) (.reg cwB)))
  (.seq (setE excPSCR (.add (.add (.const 3) (.mul (.const 2) (.reg cwB))) (.mul (.const 2) (.reg cwC))))
  (.seq (setE excSTEP (.add (.reg excTBYTES) (.mul (.reg excCELLS) (.reg excPSCR))))
        (setE excMULS (.add (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB))
                            (.mul (.reg cwB) (.reg cwC)))))))))

def excLayoutB : Stmt NR :=
  .seq (setE excACCCELL (.add (.add (.reg excMULS) (.mul (.const 2) (.reg cwB))) (.reg cwC)))
  (.seq (setE excSIM (.add (.add (.reg cwB) (.const 1)) (.reg rN)))
  (.seq (setE excACCBASE (.add (.add (.reg excSIM) (.mul (.reg cwL) (.reg excSTEP))) (.reg excTBYTES)))
  (.seq (setE excACCTAIL (.add (.add (.reg excACCBASE) (.reg cwB)) (.mul (.reg excCELLS) (.reg excACCCELL))))
  (.seq (setE cwOUT (.add (.add (.reg excACCTAIL) (.mul (.const 4) (.reg cwB))) (.mul (.const 3) (.reg cwC))))
  (.seq (setE cwA (.add (.reg cwOUT) (.const 1)))
        (setE rW (.add (.reg rN) (.reg cwA))))))))

def excSetup : Stmt NR := .seq mgReadHdr (.seq excLayoutA excLayoutB)

private def excBase1 {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  setR (setR (setR (setR (setR (setR (setR (excBase0 c)
    cwB (Bexc c)) cwC (Cexc c)) excCELLS (CELLSexc c)) excTBYTES (TBYTESexc c))
    excPSCR (PSCRexc c)) excSTEP (STEPSTRIDEexc c)) excMULS (MULSexc c)

private theorem excBase0_clean {n : Nat} (c : QuantumCircuit n) : Clean (excBase0 c) := by
  have hc0 : Clean (init0 n) := fun s hs => by
    unfold init0
    have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
    simp [this]
  exact (((hc0.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _

private theorem excBase0_zero {n : Nat} (c : QuantumCircuit n) (r : Rg)
    (h0 : r ≠ rN) (h1 : r ≠ rANC) (h2 : r ≠ rOQ) (h4 : r ≠ rM) (h5 : r ≠ cwL) :
    excBase0 c r = 0 := by
  simp only [excBase0, setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h2, setR_other _ _ h1]
  unfold init0
  have : r.val ≠ 0 := fun e => h0 (Fin.ext e)
  simp [this]

private theorem excLayoutA_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) excLayoutA (excBase0 c) p (excBase1 c) p (cb B 6000 2) [] := by
  have hbd := exc_layout_bounds c
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hc0 := excBase0_clean c
  have hM : excBase0 c rM = Mexc c := by simp (disch := decide) only [excBase0, setR_other, setR_same]
  have hL : excBase0 c cwL = Lexc c := by simp (disch := decide) only [excBase0, setR_same]
  have hBdef : 2 * Lexc c + 2 * Mexc c + 10 = Bexc c := rfl
  have hCdef : 4 * Bexc c + 1 = Cexc c := rfl
  have hCELLSdef : 1 + Mexc c + Mexc c * Mexc c = CELLSexc c := rfl
  have hPSCRdef : 3 + 2 * Bexc c + 2 * Cexc c = PSCRexc c := rfl
  have hSTEPdef : TBYTESexc c + CELLSexc c * PSCRexc c = STEPSTRIDEexc c := rfl
  have hMULSdef : (2 * Bexc c + 1) * Bexc c + Bexc c * Cexc c = MULSexc c := rfl
  have s1 := setE_to (w := encodeQuantumCircuit c) B cwB (by decide)
    (.add (.add (.mul (.const 2) (.reg cwL)) (.mul (.const 2) (.reg rM))) (.const 10)) (by decide)
    (excBase0 c) p hc0
    (by simp only [Ex.AllLe, Ex.eval, hL, hM]; omega)
    (excBase0_zero c cwB (by decide) (by decide) (by decide) (by decide) (by decide))
    (Bexc c) (by simp only [Ex.eval, hL, hM]; rfl) (by decide)
  let ρ1 := setR (excBase0 c) cwB (Bexc c)
  have hc1 : Clean ρ1 := hc0.setR _ (by decide) _
  have s2 := setE_to (w := encodeQuantumCircuit c) B cwC (by decide)
    (.add (.mul (.const 4) (.reg cwB)) (.const 1)) (by decide) ρ1 p hc1
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, setR_same]; omega)
    (by simp (disch := decide) only [ρ1, setR_other]; exact excBase0_zero c cwC (by decide) (by decide) (by decide) (by decide) (by decide))
    (Cexc c) (by simp (disch := decide) only [Ex.eval, ρ1, setR_same]; rfl) (by decide)
  let ρ2 := setR ρ1 cwC (Cexc c)
  have hc2 : Clean ρ2 := hc1.setR _ (by decide) _
  have s3 := setE_to (w := encodeQuantumCircuit c) B excCELLS (by decide)
    (.add (.add (.const 1) (.reg rM)) (.mul (.reg rM) (.reg rM))) (by decide) ρ2 p hc2
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, setR_other, hM]; omega)
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact excBase0_zero c excCELLS (by decide) (by decide) (by decide) (by decide) (by decide))
    (CELLSexc c) (by simp (disch := decide) only [Ex.eval, ρ2, ρ1, setR_other, hM]; rfl) (by decide)
  let ρ3 := setR ρ2 excCELLS (CELLSexc c)
  have hc3 : Clean ρ3 := hc2.setR _ (by decide) _
  have s4 := setE_to (w := encodeQuantumCircuit c) B excTBYTES (by decide)
    (.mul (.reg excCELLS) (.reg cwB)) (by decide) ρ3 p hc3
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ3, ρ2, ρ1, setR_other, setR_same]
        have : CELLSexc c * Bexc c = TBYTESexc c := rfl; omega)
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact excBase0_zero c excTBYTES (by decide) (by decide) (by decide) (by decide) (by decide))
    (TBYTESexc c) (by simp (disch := decide) only [Ex.eval, ρ3, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  let ρ4 := setR ρ3 excTBYTES (TBYTESexc c)
  have hc4 : Clean ρ4 := hc3.setR _ (by decide) _
  have s5 := setE_to (w := encodeQuantumCircuit c) B excPSCR (by decide)
    (.add (.add (.const 3) (.mul (.const 2) (.reg cwB))) (.mul (.const 2) (.reg cwC))) (by decide) ρ4 p hc4
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, setR_other]; exact excBase0_zero c excPSCR (by decide) (by decide) (by decide) (by decide) (by decide))
    (PSCRexc c) (by simp (disch := decide) only [Ex.eval, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  let ρ5 := setR ρ4 excPSCR (PSCRexc c)
  have hc5 : Clean ρ5 := hc4.setR _ (by decide) _
  have s6 := setE_to (w := encodeQuantumCircuit c) B excSTEP (by decide)
    (.add (.reg excTBYTES) (.mul (.reg excCELLS) (.reg excPSCR))) (by decide) ρ5 p hc5
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other]; exact excBase0_zero c excSTEP (by decide) (by decide) (by decide) (by decide) (by decide))
    (STEPSTRIDEexc c) (by simp (disch := decide) only [Ex.eval, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  let ρ6 := setR ρ5 excSTEP (STEPSTRIDEexc c)
  have hc6 : Clean ρ6 := hc5.setR _ (by decide) _
  have s7 := setE_to (w := encodeQuantumCircuit c) B excMULS (by decide)
    (.add (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB))
          (.mul (.reg cwB) (.reg cwC))) (by decide) ρ6 p hc6
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other]; exact excBase0_zero c excMULS (by decide) (by decide) (by decide) (by decide) (by decide))
    (MULSexc c) (by simp (disch := decide) only [Ex.eval, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  refine ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq s7)))))).mono ?_).out (by simp)
  unfold cb at *; omega

private theorem excLayoutB_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) excLayoutB (excBase1 c) p (EXCG c) p (cb B 6000 2) [] := by
  have hbd := exc_layout_bounds c
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hACdef : MULSexc c + 2 * Bexc c + Cexc c = ACCCELLexc c := rfl
  have hSIMdef : Bexc c + 1 + n = SIMBASEexc c := rfl
  have hACCdef : SIMBASEexc c + Lexc c * STEPSTRIDEexc c + TBYTESexc c = ACCBASEexc c := rfl
  have hTAILdef : ACCBASEexc c + Bexc c + CELLSexc c * ACCCELLexc c = ACCTAILexc c := rfl
  have hOUTdef : ACCTAILexc c + 4 * Bexc c + 3 * Cexc c = OUTexc c := rfl
  have hAdef : OUTexc c + 1 = Aexc c := rfl
  have hWdef : n + Aexc c = Wexc c := rfl
  have hc1 : Clean (excBase1 c) :=
    (((((((excBase0_clean c).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hN : excBase1 c rN = n := by simp (disch := decide) only [excBase1, excBase0, setR_other]; rfl
  have hL : excBase1 c cwL = Lexc c := by simp (disch := decide) only [excBase1, excBase0, setR_other, setR_same]
  have hB0 : excBase1 c cwB = Bexc c := by simp (disch := decide) only [excBase1, setR_other, setR_same]
  have hC0 : excBase1 c cwC = Cexc c := by simp (disch := decide) only [excBase1, setR_other, setR_same]
  have hCELLS0 : excBase1 c excCELLS = CELLSexc c := by simp (disch := decide) only [excBase1, setR_other, setR_same]
  have hTB0 : excBase1 c excTBYTES = TBYTESexc c := by simp (disch := decide) only [excBase1, setR_other, setR_same]
  have hSTEP0 : excBase1 c excSTEP = STEPSTRIDEexc c := by simp (disch := decide) only [excBase1, setR_other, setR_same]
  have hMULS0 : excBase1 c excMULS = MULSexc c := by simp (disch := decide) only [excBase1, setR_same]
  have hz1 : ∀ r : Rg, r ∈ ([excACCCELL, excSIM, excACCBASE, excACCTAIL, cwOUT, cwA, rW] : List Rg) →
      excBase1 c r = 0 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp (disch := decide) only [excBase1, setR_other]; exact excBase0_zero c _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases List.mem_cons.mp hr with rfl | hr
    · simp (disch := decide) only [excBase1, setR_other]; exact excBase0_zero c _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases List.mem_cons.mp hr with rfl | hr
    · simp (disch := decide) only [excBase1, setR_other]; exact excBase0_zero c _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases List.mem_cons.mp hr with rfl | hr
    · simp (disch := decide) only [excBase1, setR_other]; exact excBase0_zero c _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases List.mem_cons.mp hr with rfl | hr
    · simp (disch := decide) only [excBase1, setR_other]; exact excBase0_zero c _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases List.mem_cons.mp hr with rfl | hr
    · simp (disch := decide) only [excBase1, setR_other]; exact excBase0_zero c _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases List.mem_cons.mp hr with rfl | hr
    · simp (disch := decide) only [excBase1, setR_other]; exact excBase0_zero c _ (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hr
  have s1 := setE_to (w := encodeQuantumCircuit c) B excACCCELL (by decide)
    (.add (.add (.reg excMULS) (.mul (.const 2) (.reg cwB))) (.reg cwC)) (by decide) (excBase1 c) p hc1
    (by simp only [Ex.AllLe, Ex.eval, hMULS0, hB0, hC0]; omega)
    (hz1 excACCCELL (by decide))
    (ACCCELLexc c) (by simp only [Ex.eval, hMULS0, hB0, hC0]; rfl) (by decide)
  let ρ1 := setR (excBase1 c) excACCCELL (ACCCELLexc c)
  have hc2 : Clean ρ1 := hc1.setR _ (by decide) _
  have s2 := setE_to (w := encodeQuantumCircuit c) B excSIM (by decide)
    (.add (.add (.reg cwB) (.const 1)) (.reg rN)) (by decide) ρ1 p hc2
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, setR_other, hB0, hN]; omega)
    (by simp (disch := decide) only [ρ1, setR_other]; exact hz1 excSIM (by decide))
    (SIMBASEexc c) (by simp (disch := decide) only [Ex.eval, ρ1, setR_other, hB0, hN]; rfl) (by decide)
  let ρ2 := setR ρ1 excSIM (SIMBASEexc c)
  have hc3 : Clean ρ2 := hc2.setR _ (by decide) _
  have s3 := setE_to (w := encodeQuantumCircuit c) B excACCBASE (by decide)
    (.add (.add (.reg excSIM) (.mul (.reg cwL) (.reg excSTEP))) (.reg excTBYTES)) (by decide) ρ2 p hc3
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, setR_other, setR_same, hL, hSTEP0, hTB0]; omega)
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz1 excACCBASE (by decide))
    (ACCBASEexc c) (by simp (disch := decide) only [Ex.eval, ρ2, ρ1, setR_other, setR_same, hL, hSTEP0, hTB0]; rfl) (by decide)
  let ρ3 := setR ρ2 excACCBASE (ACCBASEexc c)
  have hc4 : Clean ρ3 := hc3.setR _ (by decide) _
  have s4 := setE_to (w := encodeQuantumCircuit c) B excACCTAIL (by decide)
    (.add (.add (.reg excACCBASE) (.reg cwB)) (.mul (.reg excCELLS) (.reg excACCCELL))) (by decide) ρ3 p hc4
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ3, ρ2, ρ1, setR_other, setR_same, hB0, hCELLS0]; omega)
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hz1 excACCTAIL (by decide))
    (ACCTAILexc c) (by simp (disch := decide) only [Ex.eval, ρ3, ρ2, ρ1, setR_other, setR_same, hB0, hCELLS0]; rfl) (by decide)
  let ρ4 := setR ρ3 excACCTAIL (ACCTAILexc c)
  have hc5 : Clean ρ4 := hc4.setR _ (by decide) _
  have s5 := setE_to (w := encodeQuantumCircuit c) B cwOUT (by decide)
    (.add (.add (.reg excACCTAIL) (.mul (.const 4) (.reg cwB))) (.mul (.const 3) (.reg cwC))) (by decide) ρ4 p hc5
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, hB0, hC0]; omega)
    (by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, setR_other]; exact hz1 cwOUT (by decide))
    (OUTexc c) (by simp (disch := decide) only [Ex.eval, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, hB0, hC0]; rfl) (by decide)
  let ρ5 := setR ρ4 cwOUT (OUTexc c)
  have hc6 : Clean ρ5 := hc5.setR _ (by decide) _
  have s6 := setE_to (w := encodeQuantumCircuit c) B cwA (by decide)
    (.add (.reg cwOUT) (.const 1)) (by decide) ρ5 p hc6
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ5, setR_same]; omega)
    (by simp (disch := decide) only [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other]; exact hz1 cwA (by decide))
    (Aexc c) (by simp (disch := decide) only [Ex.eval, ρ5, setR_same]; rfl) (by decide)
  let ρ6 := setR ρ5 cwA (Aexc c)
  have hc7 : Clean ρ6 := hc6.setR _ (by decide) _
  have s7 := setE_to (w := encodeQuantumCircuit c) B rW (by decide)
    (.add (.reg rN) (.reg cwA)) (by decide) ρ6 p hc7
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, hN]; omega)
    (by simp (disch := decide) only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other]; exact hz1 rW (by decide))
    (Wexc c) (by simp (disch := decide) only [Ex.eval, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, hN]; rfl) (by decide)
  let ρ7 := setR ρ6 rW (Wexc c)
  have hFin : ρ7 = EXCG c := by
    funext r
    rcases r with ⟨v, hv⟩
    by_cases h19 : 19 ≤ v
    · rw [EXCG_hi c ⟨v, hv⟩ h19]
      have hne : ∀ u : Rg, u.val < 19 → (⟨v, hv⟩ : Rg) ≠ u := fun u hu e => by
        have := congrArg Fin.val e; dsimp only at this; omega
      simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, excBase1, excBase0,
        setR_other _ _ (hne rW (by decide)), setR_other _ _ (hne cwA (by decide)),
        setR_other _ _ (hne cwOUT (by decide)), setR_other _ _ (hne excACCTAIL (by decide)),
        setR_other _ _ (hne excACCBASE (by decide)), setR_other _ _ (hne excSIM (by decide)),
        setR_other _ _ (hne excACCCELL (by decide)), setR_other _ _ (hne excMULS (by decide)),
        setR_other _ _ (hne excSTEP (by decide)), setR_other _ _ (hne excPSCR (by decide)),
        setR_other _ _ (hne excTBYTES (by decide)), setR_other _ _ (hne excCELLS (by decide)),
        setR_other _ _ (hne cwC (by decide)), setR_other _ _ (hne cwB (by decide)),
        setR_other _ _ (hne cwL (by decide)), setR_other _ _ (hne rM (by decide)),
        setR_other _ _ (hne rOQ (by decide)), setR_other _ _ (hne rANC (by decide))]
      unfold init0; simp [show v ≠ 0 by omega]
    · have hcase : ∀ (u : Rg), u.val = v → ρ7 u = EXCG c u → ρ7 ⟨v, hv⟩ = EXCG c ⟨v, hv⟩ := by
        intro u hu h; have : (⟨v, hv⟩ : Rg) = u := Fin.ext hu.symm; rw [this]; exact h
      match v with
      | 0 => exact hcase rN rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hN]; rfl)
      | 1 => exact hcase rANC rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, excBase1, excBase0, setR_other, setR_same]; rfl)
      | 2 => exact hcase rOQ rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, excBase1, excBase0, setR_other, setR_same]; rfl)
      | 3 => exact hcase excPSCR rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, excBase1, setR_other, setR_same]; rfl)
      | 4 => exact hcase rM rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, excBase1, excBase0, setR_other, setR_same]; rfl)
      | 5 => exact hcase cwL rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hL]; rfl)
      | 6 => exact hcase cwB rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hB0]; rfl)
      | 7 => exact hcase cwC rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hC0]; rfl)
      | 8 => exact hcase excACCBASE rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, setR_other, setR_same]; rfl)
      | 9 => exact hcase excACCTAIL rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, setR_other, setR_same]; rfl)
      | 10 => exact hcase excCELLS rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hCELLS0]; rfl)
      | 11 => exact hcase excTBYTES rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hTB0]; rfl)
      | 12 => exact hcase excMULS rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hMULS0]; rfl)
      | 13 => exact hcase cwA rfl (by simp (disch := decide) only [ρ7, ρ6, setR_other, setR_same]; rfl)
      | 14 => exact hcase rW rfl (by simp (disch := decide) only [ρ7, setR_same]; rfl)
      | 15 => exact hcase cwOUT rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, setR_other, setR_same]; rfl)
      | 16 => exact hcase excSTEP rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hSTEP0]; rfl)
      | 17 => exact hcase excACCCELL rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; rfl)
      | 18 => exact hcase excSIM rfl (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, setR_same]; rfl)
      | _ + 19 => omega
  change Runs (encodeQuantumCircuit c) (setE rW (.add (.reg rN) (.reg cwA))) ρ6 p ρ7 p _ [] at s7
  rw [hFin] at s7
  refine ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq s7)))))).mono ?_).out (by simp)
  unfold cb at *; omega

theorem excSetup_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) excSetup (init0 n) 0 (EXCG c) (encodeQuantumCircuit c).length
      (cb B 20000 3) [] := by
  have h1 := excReadHdr_spec c B hB
  have h2 := excLayoutA_spec c B (encodeQuantumCircuit c).length hB
  have h3 := excLayoutB_spec c B (encodeQuantumCircuit c).length hB
  have hd2 := cb_d (B := B) (c := 6000) (d := 2) (d' := 3) (by decide)
  refine ((h1.seq (h2.seq h3)).mono ?_).out (by simp)
  unfold cb at *; omega

/-! ### 3.2 Phase 2: Classical Circuit Header (`excHeader`) -/

def excHeader : Stmt NR := cwHeader

theorem excHeader_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) excHeader (EXCG c) p (EXCG c) p (cb B 4000 2)
      (encodeHeader (Aexc c) (OUTexc c)) := by
  have hz := EXCG_clean c
  have hOUT_le : OUTexc c ≤ Aexc c := by unfold Aexc; omega
  have e1 := emitN_spec (w := encodeQuantumCircuit c) B cwA (by decide) (by decide) (EXCG c) p
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (by show Aexc c ≤ B; omega)
  have e2 := Runs.emit (w := encodeQuantumCircuit c) .sep (EXCG c) p
  have e3 := emitN_spec (w := encodeQuantumCircuit c) B cwOUT (by decide) (by decide) (EXCG c) p
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (by show OUTexc c ≤ B; omega)
  have e4 := Runs.emit (w := encodeQuantumCircuit c) .sep (EXCG c) p
  exact ((e1.seq (e2.seq (e3.seq e4))).mono (by
    have h1 := le_cb B 10 2
    have hd1 := cb_d (B := B) (c := 1) (d := 1) (d' := 2) (by decide)
    unfold cb at *; omega)).out (by simp [EXCG, encodeHeader])

/-! ### 3.3 Phase 3: Initialization Stage (`excEmitInit`) -/

def excEmitInit : Stmt NR :=
  .seq (notM (.reg cwB))
  (.seq (loopE excI excIC (.reg rN)
          (.seq (notM (.add (.add (.reg cwB) (.const 1)) (.reg excI)))
                (copyM (.add (.reg cwA) (.reg excI)) (.add (.add (.reg cwB) (.const 1)) (.reg excI)))))
        (notM (.reg excSIM)))

theorem excEmitInit_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) excEmitInit (EXCG c) p (EXCG c) p (cb B 20000 3)
      (E (Wexc c) (excInitNG c)) := by
  have hbd := exc_layout_bounds c
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hGN : EXCG c rN = n := rfl
  have hGB : EXCG c cwB = Bexc c := rfl
  have hGA : EXCG c cwA = Aexc c := rfl
  have hGW : EXCG c rW = Wexc c := rfl
  have hGS : EXCG c excSIM = SIMBASEexc c := rfl
  have hc := EXCG_clean c
  have h1 := notM_spec (w := encodeQuantumCircuit c) B (.reg cwB) (by decide) (EXCG c) p hc
    (by simp only [Ex.AllLe, hGB]; omega) (by simp only [Ex.eval, hGB, hGW]; omega)
  have hLoop := loopE_spec (w := encodeQuantumCircuit c) B excI excIC (by decide) (by decide) (by decide)
    (.reg rN) (by decide)
    (.seq (notM (.add (.add (.reg cwB) (.const 1)) (.reg excI)))
          (copyM (.add (.reg cwA) (.reg excI)) (.add (.add (.reg cwB) (.const 1)) (.reg excI))))
    (EXCG c) p hc (EXCG_hi c excI (by decide)) (EXCG_hi c excIC (by decide))
    (by simp only [Ex.AllLe, hGN]; omega) 9000 2 (by decide)
    (fun k => E (Wexc c) (notG (notInWireExc c k) ++ copyG (Aexc c + k) (notInWireExc c k)))
    (fun k hk => by
      have hkN : k < n := by simpa only [Ex.eval, hGN] using hk
      let σk := setR (setR (EXCG c) excI k) excIC (Ex.eval (EXCG c) (.reg rN) - k)
      have hck : Clean σk := (hc.setR _ (by decide) _).setR _ (by decide) _
      have ha := notM_spec (w := encodeQuantumCircuit c) B
        (.add (.add (.reg cwB) (.const 1)) (.reg excI)) (by decide) σk p hck
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σk, setR_other, setR_same, hGB]; omega)
        (by simp (disch := decide) only [Ex.eval, σk, setR_other, setR_same, hGB, hGW]; omega)
      have hb := copyM_spec (w := encodeQuantumCircuit c) B
        (.add (.reg cwA) (.reg excI)) (.add (.add (.reg cwB) (.const 1)) (.reg excI))
        (by decide) (by decide) σk p hck
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σk, setR_other, setR_same, hGA]; omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σk, setR_other, setR_same, hGB]; omega)
        (by simp (disch := decide) only [Ex.eval, σk, setR_other, setR_same, hGA, hGB, hGW]; omega)
      refine ((ha.seq hb).mono ?_).out ?_
      · unfold cb; omega
      · simp (disch := decide) only [Ex.eval, σk, setR_other, setR_same, hGA, hGB, hGW, notInWireExc, E_append])
  have h3 := notM_spec (w := encodeQuantumCircuit c) B (.reg excSIM) (by decide) (EXCG c) p hc
    (by simp only [Ex.AllLe, hGS]; omega) (by simp only [Ex.eval, hGS, hGW]; omega)
  have hd2 := cb_d (B := B) (c := 3000) (d := 2) (d' := 3) (by decide)
  refine ((h1.seq (hLoop.seq h3)).mono ?_).out ?_
  · simp only [Ex.cc, show (2 : Nat) + 1 = 3 from rfl]; unfold cb at *; omega
  · simp [Ex.eval, hGN, hGB, hGS, hGW, excInitNG, oneWireExc, excTabBase, E_append, exc_E_flatMap, List.append_assoc]

/-! ### 3.4 Reusable Register-Operation Emitters -/

/-- Emit `CutwidthUniform.copyRegG (σ cwB) (eSrc.eval σ) (eDst.eval σ)` using `excA1, excA2, cwQ2, cwQ3`. -/
def excEmitCopyRegEx (eSrc eDst : Ex NR) : Stmt NR :=
  .seq (setE excA1 eSrc)
    (.seq (setE excA2 eDst)
      (.seq (cwEmitCopyReg excA1 excA2)
        (.seq (clear excA2) (clear excA1))))

private theorem excEmitCopyRegEx_spec {w : List OutSym} (B : Nat) (eSrc eDst : Ex NR)
    (hgS : Good eSrc) (hgD : Good eDst) (hdD : excA1 ∉ eDst.regs)
    (hccS : eSrc.cc + 20 ≤ 600 ∧ eSrc.dd ≤ 2) (hccD : eDst.cc + 20 ≤ 600 ∧ eDst.dd ≤ 2)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hz1 : σ excA1 = 0) (hz2 : σ excA2 = 0)
    (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0)
    (hBB : σ cwB ≤ B) (haS : eSrc.AllLe σ B) (haD : eDst.AllLe σ B)
    (hbd : 2 * (eSrc.eval σ + σ cwB) + (eDst.eval σ + σ cwB) + σ rW + 3 ≤ B) :
    Runs w (excEmitCopyRegEx eSrc eDst) σ p σ p (cb B 10000 3)
      (E (σ rW) (CutwidthUniform.copyRegG (σ cwB) (eSrc.eval σ) (eDst.eval σ))) := by
  let vS := eSrc.eval σ; let vD := eDst.eval σ
  have hs1 := setE_to (w := w) B excA1 (by decide) eSrc hgS σ p hc haS hz1 vS rfl hccS
  let σ1 := setR σ excA1 vS; have hc1 : Clean σ1 := hc.setR _ (by decide) _
  have heqD : ∀ r ∈ eDst.regs, σ1 r = σ r := fun r hr => setR_other _ _ (fun h => hdD (h ▸ hr))
  have hs2 := setE_to (w := w) B excA2 (by decide) eDst hgD σ1 p hc1
    ((exc_ex_allLe_congr heqD).mpr haD) (by simp (disch := decide) only [σ1, setR_other, hz2])
    vD (exc_ex_eval_congr heqD) hccD
  let σ2 := setR σ1 excA2 vD; have hc2 : Clean σ2 := hc1.setR _ (by decide) _
  have hcp := cwEmitCopyReg_spec (w := w) B excA1 excA2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σ2 p hc2
    (by simp (disch := decide) only [σ2, σ1, setR_other, hQ2])
    (by simp (disch := decide) only [σ2, σ1, setR_other, hQ3])
    (by simp (disch := decide) only [σ2, σ1, setR_other, hBB])
    (by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; exact hbd)
  have hcl2 := clear_spec (w := w) excA2 σ2 p
  have hcl1 := clear_spec (w := w) excA1 (setR σ2 excA2 0) p
  have hfin : setR (setR σ2 excA2 0) excA1 0 = σ := by
    funext r
    by_cases h1 : r = excA1; · subst h1; simp [setR_same, hz1]
    by_cases h2 : r = excA2; · subst h2; simp [setR_other _ _ h1, setR_same, hz2]
    simp [σ2, σ1, setR_other _ _ h1, setR_other _ _ h2]
  rw [hfin] at hcl1
  have hσ2A2 : σ2 excA2 = vD := by simp [σ2, setR_same]
  have hσ2A1 : (setR σ2 excA2 0) excA1 = vS := by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]
  have hσ2W : σ2 rW = σ rW := by simp (disch := decide) only [σ2, σ1, setR_other]
  have hσ2B : σ2 cwB = σ cwB := by simp (disch := decide) only [σ2, σ1, setR_other]
  have hσ2A1' : σ2 excA1 = vS := by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]
  rw [hσ2W, hσ2B, hσ2A1', hσ2A2] at hcp
  have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
  have hlin := cb_d (B := B) (c := 1) (d := 1) (d' := 3) (by decide)
  refine ((hs1.seq (hs2.seq (hcp.seq (hcl2.seq hcl1)))).mono ?_).out (by simp [vS, vD])
  rw [hσ2A2, hσ2A1]
  have hS : vS ≤ B := by omega
  have hD : vD ≤ B := by omega
  have h1 : 1 ≤ (B + 1) ^ 3 := one_le_pw B 3
  have hB1 : B + 1 ≤ (B + 1) ^ 3 := by simpa [cb] using hlin
  unfold cb at *; omega

/-- Emit `addSubG B sub eX eY eOut eCar` using `excA1..excA4, cwQ1..cwQ4`. -/
def excEmitAddSubEx (sub : Bool) (eX eY eOut eCar : Ex NR) : Stmt NR :=
  .seq (setE excA1 eX)
    (.seq (setE excA2 eY)
      (.seq (setE excA3 eOut)
        (.seq (setE excA4 eCar)
          (.seq (if sub then .seq (.inc cwQ1) (.seq (cwEmitAddSub cwQ1 excA1 excA2 excA3 excA4) (.dec cwQ1))
                 else cwEmitAddSub cwQ1 excA1 excA2 excA3 excA4)
            (.seq (clear excA4) (.seq (clear excA3) (.seq (clear excA2) (clear excA1))))))))

private theorem excEmitAddSubEx_spec {w : List OutSym} (B : Nat) (sub : Bool)
    (eX eY eOut eCar : Ex NR)
    (hgX : Good eX) (hgY : Good eY) (hgO : Good eOut) (hgC : Good eCar)
    (hdY : excA1 ∉ eY.regs)
    (hdO : excA1 ∉ eOut.regs ∧ excA2 ∉ eOut.regs)
    (hdC : excA1 ∉ eCar.regs ∧ excA2 ∉ eCar.regs ∧ excA3 ∉ eCar.regs)
    (hccX : eX.cc + 20 ≤ 600 ∧ eX.dd ≤ 2) (hccY : eY.cc + 20 ≤ 600 ∧ eY.dd ≤ 2)
    (hccO : eOut.cc + 20 ≤ 600 ∧ eOut.dd ≤ 2) (hccC : eCar.cc + 20 ≤ 600 ∧ eCar.dd ≤ 2)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hz1 : σ excA1 = 0) (hz2 : σ excA2 = 0) (hz3 : σ excA3 = 0) (hz4 : σ excA4 = 0)
    (hQ1 : σ cwQ1 = 0) (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0) (hQ4 : σ cwQ4 = 0)
    (hB1 : 1 ≤ B) (hBB : σ cwB ≤ B)
    (haX : eX.AllLe σ B) (haY : eY.AllLe σ B) (haO : eOut.AllLe σ B) (haC : eCar.AllLe σ B)
    (hbd : 6 * (eX.eval σ + eY.eval σ + eOut.eval σ + eCar.eval σ + 4 * σ cwB) + σ rW + 50 ≤ B) :
    Runs w (excEmitAddSubEx sub eX eY eOut eCar) σ p σ p (cb B 72000 3)
      (E (σ rW) (addSubG (σ cwB) sub (eX.eval σ) (eY.eval σ) (eOut.eval σ) (eCar.eval σ))) := by
  let vX := eX.eval σ; let vY := eY.eval σ; let vO := eOut.eval σ; let vC := eCar.eval σ
  have hs1 := setE_to (w := w) B excA1 (by decide) eX hgX σ p hc haX hz1 vX rfl hccX
  let σ1 := setR σ excA1 vX; have hc1 : Clean σ1 := hc.setR _ (by decide) _
  have heqY : ∀ r ∈ eY.regs, σ1 r = σ r := fun r hr => setR_other _ _ (fun h => hdY (h ▸ hr))
  have hs2 := setE_to (w := w) B excA2 (by decide) eY hgY σ1 p hc1
    ((exc_ex_allLe_congr heqY).mpr haY) (by simp (disch := decide) only [σ1, setR_other, hz2])
    vY (exc_ex_eval_congr heqY) hccY
  let σ2 := setR σ1 excA2 vY; have hc2 : Clean σ2 := hc1.setR _ (by decide) _
  have heqO : ∀ r ∈ eOut.regs, σ2 r = σ r := fun r hr => by
    have h2 : r ≠ excA2 := fun h => hdO.2 (h ▸ hr)
    have h1 : r ≠ excA1 := fun h => hdO.1 (h ▸ hr)
    simp only [σ2, σ1, setR_other _ _ h2, setR_other _ _ h1]
  have hs3 := setE_to (w := w) B excA3 (by decide) eOut hgO σ2 p hc2
    ((exc_ex_allLe_congr heqO).mpr haO) (by simp (disch := decide) only [σ2, σ1, setR_other, hz3])
    vO (exc_ex_eval_congr heqO) hccO
  let σ3 := setR σ2 excA3 vO; have hc3 : Clean σ3 := hc2.setR _ (by decide) _
  have heqC : ∀ r ∈ eCar.regs, σ3 r = σ r := fun r hr => by
    have h3 : r ≠ excA3 := fun h => hdC.2.2 (h ▸ hr)
    have h2 : r ≠ excA2 := fun h => hdC.2.1 (h ▸ hr)
    have h1 : r ≠ excA1 := fun h => hdC.1 (h ▸ hr)
    simp only [σ3, σ2, σ1, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
  have hs4 := setE_to (w := w) B excA4 (by decide) eCar hgC σ3 p hc3
    ((exc_ex_allLe_congr heqC).mpr haC) (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hz4])
    vC (exc_ex_eval_congr heqC) hccC
  let σ4 := setR σ3 excA4 vC; have hc4 : Clean σ4 := hc3.setR _ (by decide) _
  have hMid : Runs w (if sub then .seq (.inc cwQ1) (.seq (cwEmitAddSub cwQ1 excA1 excA2 excA3 excA4) (.dec cwQ1))
                      else cwEmitAddSub cwQ1 excA1 excA2 excA3 excA4) σ4 p σ4 p (cb B 66000 3)
      (E (σ rW) (addSubG (σ cwB) sub vX vY vO vC)) := by
    cases sub with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := cwEmitAddSub_spec (w := w) B cwQ1 excA1 excA2 excA3 excA4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) σ4 p hc4
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ2])
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ3])
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ4])
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ1]; omega)
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hBB])
        (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same]; omega)
      refine (h.mono (by unfold cb; omega)).out ?_
      have hne : (0 ≠ 0) ↔ False := by decide
      simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same, hQ1, hne, decide_false]
    | true =>
      simp only [↓reduceIte]
      have hi : Runs w (.inc cwQ1) σ4 p (setR σ4 cwQ1 1) p 1 [] := by
        have h : Runs w (.inc cwQ1) σ4 p (setR σ4 cwQ1 (σ4 cwQ1 + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwQ1 σ4 p⟩
        have hq : σ4 cwQ1 = 0 := by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hQ1]
        rw [hq] at h; exact h
      let σ4' := setR σ4 cwQ1 1
      have hc4' : Clean σ4' := hc4.setR _ (by decide) _
      have h := cwEmitAddSub_spec (w := w) B cwQ1 excA1 excA2 excA3 excA4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) σ4' p hc4'
        (by simp (disch := decide) only [σ4', σ4, σ3, σ2, σ1, setR_other, hQ2])
        (by simp (disch := decide) only [σ4', σ4, σ3, σ2, σ1, setR_other, hQ3])
        (by simp (disch := decide) only [σ4', σ4, σ3, σ2, σ1, setR_other, hQ4])
        (by simp (disch := decide) only [σ4', setR_same]; omega)
        (by simp (disch := decide) only [σ4', σ4, σ3, σ2, σ1, setR_other, hBB])
        (by simp (disch := decide) only [σ4', σ4, σ3, σ2, σ1, setR_other, setR_same]; omega)
      have hd : Runs w (.dec cwQ1) σ4' p σ4 p 2 [] := by
        have h0 : Runs w (.dec cwQ1) σ4' p (setR σ4' cwQ1 (σ4' cwQ1 - 1)) p 2 [] := ⟨2, Nat.le_refl _, Exec.dec cwQ1 σ4' p⟩
        have heq : setR σ4' cwQ1 (σ4' cwQ1 - 1) = σ4 := by
          funext r; by_cases hr : r = cwQ1
          · subst hr; simp (disch := decide) only [σ4', σ4, σ3, σ2, σ1, setR_same, setR_other, hQ1]
          · simp [σ4', setR_other _ _ hr]
        rw [heq] at h0; exact h0
      have h1 : 1 ≤ (B + 1) ^ 3 := one_le_pw B 3
      refine ((hi.seq (h.seq hd)).mono ?_).out ?_
      · unfold cb; omega
      · have hne : (1 ≠ 0) ↔ True := by decide
        simp (disch := decide) only [σ4', σ4, σ3, σ2, σ1, setR_other, setR_same, hne, decide_true, List.nil_append, List.append_nil]
  have hcl4 := clear_spec (w := w) excA4 σ4 p
  have hcl3 := clear_spec (w := w) excA3 (setR σ4 excA4 0) p
  have hcl2 := clear_spec (w := w) excA2 (setR (setR σ4 excA4 0) excA3 0) p
  have hcl1 := clear_spec (w := w) excA1 (setR (setR (setR σ4 excA4 0) excA3 0) excA2 0) p
  have hfin : setR (setR (setR (setR σ4 excA4 0) excA3 0) excA2 0) excA1 0 = σ := by
    funext r
    by_cases h1 : r = excA1; · subst h1; simp [setR_same, hz1]
    by_cases h2 : r = excA2; · subst h2; simp [setR_other _ _ h1, setR_same, hz2]
    by_cases h3 : r = excA3; · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same, hz3]
    by_cases h4 : r = excA4; · subst h4; simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_same, hz4]
    simp [σ4, σ3, σ2, σ1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
  rw [hfin] at hcl1
  have hv4 : σ4 excA4 = vC := by simp [σ4, setR_same]
  have hv3 : (setR σ4 excA4 0) excA3 = vO := by simp (disch := decide) only [σ4, σ3, setR_other, setR_same]
  have hv2 : (setR (setR σ4 excA4 0) excA3 0) excA2 = vY := by simp (disch := decide) only [σ4, σ3, σ2, setR_other, setR_same]
  have hv1 : (setR (setR (setR σ4 excA4 0) excA3 0) excA2 0) excA1 = vX := by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same]
  have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
  have hlin := cb_d (B := B) (c := 1) (d := 1) (d' := 3) (by decide)
  have h1 : 1 ≤ (B + 1) ^ 3 := one_le_pw B 3
  have hB1 : B + 1 ≤ (B + 1) ^ 3 := by simpa [cb] using hlin
  refine ((hs1.seq (hs2.seq (hs3.seq (hs4.seq (hMid.seq (hcl4.seq (hcl3.seq (hcl2.seq hcl1)))))))).mono ?_).out (by simp [vX, vY, vO, vC])
  rw [hv4, hv3, hv2, hv1]
  unfold cb at *; omega

/-- Emit `andRegG (σ cwB) (eCond.eval σ) (eSrc.eval σ) (eDst.eval σ)` using `excA1..excA3, cwQ2, cwQ3`. -/
def excEmitAndRegEx (eCond eSrc eDst : Ex NR) : Stmt NR :=
  .seq (setE excA1 eCond)
    (.seq (setE excA2 eSrc)
      (.seq (setE excA3 eDst)
        (.seq (loopE cwQ2 cwQ3 (.reg cwB)
                (andM (.reg excA1) (.add (.reg excA2) (.reg cwQ2)) (.add (.reg excA3) (.reg cwQ2))))
          (.seq (clear excA3) (.seq (clear excA2) (clear excA1))))))

private theorem excEmitAndRegEx_spec {w : List OutSym} (B : Nat) (eCond eSrc eDst : Ex NR)
    (hgC : Good eCond) (hgS : Good eSrc) (hgD : Good eDst)
    (hdS : excA1 ∉ eSrc.regs)
    (hdD : excA1 ∉ eDst.regs ∧ excA2 ∉ eDst.regs)
    (hccC : eCond.cc + 20 ≤ 600 ∧ eCond.dd ≤ 2)
    (hccS : eSrc.cc + 20 ≤ 600 ∧ eSrc.dd ≤ 2)
    (hccD : eDst.cc + 20 ≤ 600 ∧ eDst.dd ≤ 2)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hz1 : σ excA1 = 0) (hz2 : σ excA2 = 0) (hz3 : σ excA3 = 0)
    (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0)
    (hBB : σ cwB ≤ B)
    (haC : eCond.AllLe σ B) (haS : eSrc.AllLe σ B) (haD : eDst.AllLe σ B)
    (hbd : 2 * (eCond.eval σ + eSrc.eval σ + eDst.eval σ + 2 * σ cwB) + σ rW + 6 ≤ B) :
    Runs w (excEmitAndRegEx eCond eSrc eDst) σ p σ p (cb B 15000 3)
      (E (σ rW) (andRegG (σ cwB) (eCond.eval σ) (eSrc.eval σ) (eDst.eval σ))) := by
  let vC := eCond.eval σ; let vS := eSrc.eval σ; let vD := eDst.eval σ
  have hs1 := setE_to (w := w) B excA1 (by decide) eCond hgC σ p hc haC hz1 vC rfl hccC
  let σ1 := setR σ excA1 vC; have hc1 : Clean σ1 := hc.setR _ (by decide) _
  have heqS : ∀ r ∈ eSrc.regs, σ1 r = σ r := fun r hr => setR_other _ _ (fun h => hdS (h ▸ hr))
  have hs2 := setE_to (w := w) B excA2 (by decide) eSrc hgS σ1 p hc1
    ((exc_ex_allLe_congr heqS).mpr haS) (by simp (disch := decide) only [σ1, setR_other, hz2])
    vS (exc_ex_eval_congr heqS) hccS
  let σ2 := setR σ1 excA2 vS; have hc2 : Clean σ2 := hc1.setR _ (by decide) _
  have heqD : ∀ r ∈ eDst.regs, σ2 r = σ r := fun r hr => by
    have h2 : r ≠ excA2 := fun h => hdD.2 (h ▸ hr)
    have h1 : r ≠ excA1 := fun h => hdD.1 (h ▸ hr)
    simp only [σ2, σ1, setR_other _ _ h2, setR_other _ _ h1]
  have hs3 := setE_to (w := w) B excA3 (by decide) eDst hgD σ2 p hc2
    ((exc_ex_allLe_congr heqD).mpr haD) (by simp (disch := decide) only [σ2, σ1, setR_other, hz3])
    vD (exc_ex_eval_congr heqD) hccD
  let σ3 := setR σ2 excA3 vD; have hc3 : Clean σ3 := hc2.setR _ (by decide) _
  have hLoop := loopE_spec (w := w) B cwQ2 cwQ3 (by decide) (by decide) (by decide)
    (.reg cwB) (by decide)
    (andM (.reg excA1) (.add (.reg excA2) (.reg cwQ2)) (.add (.reg excA3) (.reg cwQ2)))
    σ3 p hc3
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hQ2])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hQ3])
    (by simp (disch := decide) only [Ex.AllLe, σ3, σ2, σ1, setR_other, hBB])
    6000 2 (by decide)
    (fun k => E (σ rW) (andG vC (vS + k) (vD + k)))
    (fun k hk => by
      have hkB : k < σ cwB := by simpa (disch := decide) only [Ex.eval, σ3, σ2, σ1, setR_other] using hk
      let σk := setR (setR σ3 cwQ2 k) cwQ3 (Ex.eval σ3 (.reg cwB) - k)
      have hck : Clean σk := (hc3.setR _ (by decide) _).setR _ (by decide) _
      have ha := andM_spec (w := w) B (.reg excA1) (.add (.reg excA2) (.reg cwQ2)) (.add (.reg excA3) (.reg cwQ2))
        (by decide) (by decide) (by decide) σk p hck
        (by simp (disch := decide) only [Ex.AllLe, σk, σ3, σ2, σ1, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σk, σ3, σ2, σ1, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σk, σ3, σ2, σ1, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [Ex.eval, σk, σ3, σ2, σ1, setR_other, setR_same]; omega)
      refine ha.out ?_
      simp (disch := decide) only [Ex.eval, σk, σ3, σ2, σ1, setR_other, setR_same])
  have hcl3 := clear_spec (w := w) excA3 σ3 p
  have hcl2 := clear_spec (w := w) excA2 (setR σ3 excA3 0) p
  have hcl1 := clear_spec (w := w) excA1 (setR (setR σ3 excA3 0) excA2 0) p
  have hfin : setR (setR (setR σ3 excA3 0) excA2 0) excA1 0 = σ := by
    funext r
    by_cases h1 : r = excA1; · subst h1; simp [setR_same, hz1]
    by_cases h2 : r = excA2; · subst h2; simp [setR_other _ _ h1, setR_same, hz2]
    by_cases h3 : r = excA3; · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same, hz3]
    simp [σ3, σ2, σ1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
  rw [hfin] at hcl1
  have hv3 : σ3 excA3 = vD := by simp [σ3, setR_same]
  have hv2 : (setR σ3 excA3 0) excA2 = vS := by simp (disch := decide) only [σ3, σ2, setR_other, setR_same]
  have hv1 : (setR (setR σ3 excA3 0) excA2 0) excA1 = vC := by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same]
  have hσ3B : σ3 cwB = σ cwB := by simp (disch := decide) only [σ3, σ2, σ1, setR_other]
  have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
  have hlin := cb_d (B := B) (c := 1) (d := 1) (d' := 3) (by decide)
  have h1 : 1 ≤ (B + 1) ^ 3 := one_le_pw B 3
  have hB1 : B + 1 ≤ (B + 1) ^ 3 := by simpa [cb] using hlin
  refine ((hs1.seq (hs2.seq (hs3.seq (hLoop.seq (hcl3.seq (hcl2.seq hcl1)))))).mono ?_).out ?_
  · rw [hv3, hv2, hv1]; simp only [Ex.cc, show (2 : Nat) + 1 = 3 from rfl]; unfold cb at *; omega
  · simp only [Ex.eval, hσ3B, andRegG, exc_E_flatMap, List.nil_append, List.append_nil, vC, vS, vD]

/-- Emit `muxRegG B eCond eNotCond eSrcT eSrcF eDst` using `excA1..excA3, cwQ2, cwQ3`. -/
def excEmitMuxRegEx (eCond eNotCond eSrcT eSrcF eDst : Ex NR) : Stmt NR :=
  .seq (excEmitAndRegEx eCond eSrcT eDst) (excEmitAndRegEx eNotCond eSrcF eDst)

private theorem excEmitMuxRegEx_spec {w : List OutSym} (B : Nat)
    (eCond eNotCond eSrcT eSrcF eDst : Ex NR)
    (hgC : Good eCond) (hgNC : Good eNotCond) (hgT : Good eSrcT) (hgF : Good eSrcF) (hgD : Good eDst)
    (hdT : excA1 ∉ eSrcT.regs) (hdF : excA1 ∉ eSrcF.regs)
    (hdD : excA1 ∉ eDst.regs ∧ excA2 ∉ eDst.regs)
    (hccC : eCond.cc + 20 ≤ 600 ∧ eCond.dd ≤ 2) (hccNC : eNotCond.cc + 20 ≤ 600 ∧ eNotCond.dd ≤ 2)
    (hccT : eSrcT.cc + 20 ≤ 600 ∧ eSrcT.dd ≤ 2) (hccF : eSrcF.cc + 20 ≤ 600 ∧ eSrcF.dd ≤ 2)
    (hccD : eDst.cc + 20 ≤ 600 ∧ eDst.dd ≤ 2)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hz1 : σ excA1 = 0) (hz2 : σ excA2 = 0) (hz3 : σ excA3 = 0)
    (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0)
    (hBB : σ cwB ≤ B)
    (haC : eCond.AllLe σ B) (haNC : eNotCond.AllLe σ B)
    (haT : eSrcT.AllLe σ B) (haF : eSrcF.AllLe σ B) (haD : eDst.AllLe σ B)
    (hbd : 2 * (eCond.eval σ + eNotCond.eval σ + eSrcT.eval σ + eSrcF.eval σ + eDst.eval σ + 2 * σ cwB) + σ rW + 6 ≤ B) :
    Runs w (excEmitMuxRegEx eCond eNotCond eSrcT eSrcF eDst) σ p σ p (cb B 32000 3)
      (E (σ rW) (muxRegG (σ cwB) (eCond.eval σ) (eNotCond.eval σ) (eSrcT.eval σ) (eSrcF.eval σ) (eDst.eval σ))) := by
  have h1 := excEmitAndRegEx_spec (w := w) B eCond eSrcT eDst hgC hgT hgD hdT hdD hccC hccT hccD
    σ p hc hz1 hz2 hz3 hQ2 hQ3 hBB haC haT haD (by omega)
  have h2 := excEmitAndRegEx_spec (w := w) B eNotCond eSrcF eDst hgNC hgF hgD hdF hdD hccNC hccF hccD
    σ p hc hz1 hz2 hz3 hQ2 hQ3 hBB haNC haF haD (by omega)
  refine ((h1.seq h2).mono (by unfold cb; omega)).out ?_
  simp only [muxRegG, E_append]

/-- Emit `mulRegG (σ cwB) (σ rG1) (σ rG2) (σ rG3)` using `excI, excIC, excJ, excJC, excA1..excA4, cwQ1..cwQ4`. -/
def excEmitMulReg : Stmt NR :=
  loopE excI excIC (.reg cwB)
    (.seq
      (loopE excJ excJC (.sub (.reg cwB) (.reg excI))
        (andM (.add (.reg rG2) (.reg excI))
              (.add (.reg rG1) (.reg excJ))
              (.add (.add (.add (.reg rG3) (.mul (.reg excI) (.reg cwB))) (.reg excI)) (.reg excJ))))
      (excEmitAddSubEx false
        (.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.reg excI) (.reg cwB)))
        (.add (.reg rG3) (.mul (.reg excI) (.reg cwB)))
        (.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.add (.reg excI) (.const 1)) (.reg cwB)))
        (.add (.add (.reg rG3) (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB)))
              (.mul (.reg excI) (.reg cwC)))))

private theorem excEmitMulReg_spec {w : List OutSym} (B : Nat)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hI : σ excI = 0) (hIC : σ excIC = 0) (hJ : σ excJ = 0) (hJC : σ excJC = 0)
    (hz1 : σ excA1 = 0) (hz2 : σ excA2 = 0) (hz3 : σ excA3 = 0) (hz4 : σ excA4 = 0)
    (hQ1 : σ cwQ1 = 0) (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0) (hQ4 : σ cwQ4 = 0)
    (hB1 : 1 ≤ B) (hCeq : σ cwC = 4 * σ cwB + 1)
    (hbd : 40 * (σ rG1 + σ rG2 + σ rG3 + MULSTRIDE (σ cwB) + σ cwB + σ cwC + σ rW + 20) ≤ B) :
    Runs w excEmitMulReg σ p σ p (cb B 110000 4)
      (E (σ rW) (mulRegG (σ cwB) (σ rG1) (σ rG2) (σ rG3))) := by
  have hBB : σ cwB ≤ B := by omega
  have hMul_def : MULSTRIDE (σ cwB) = (2 * σ cwB + 1) * σ cwB + σ cwB * (4 * σ cwB + 1) := rfl
  have hLoop := loopE_spec (w := w) B excI excIC (by decide) (by decide) (by decide)
    (.reg cwB) (by decide) _ σ p hc hI hIC (by simp [Ex.AllLe]; omega) 100000 3 (by decide)
    (fun k =>
      let B0 := σ cwB
      let pp := σ rG3 + k * B0
      let acc := σ rG3 + B0 * B0 + k * B0
      let nextAcc := σ rG3 + B0 * B0 + (k + 1) * B0
      let car := σ rG3 + (2 * B0 + 1) * B0 + k * (4 * B0 + 1)
      E (σ rW)
        (((List.range (B0 - k)).flatMap fun j => andG (σ rG2 + k) (σ rG1 + j) (pp + k + j)) ++
         addSubG B0 false acc pp nextAcc car))
    (fun k hk => by
      have hkB : k < σ cwB := by simpa [Ex.eval] using hk
      let σk := setR (setR σ excI k) excIC (Ex.eval σ (.reg cwB) - k)
      have hck : Clean σk := (hc.setR _ (by decide) _).setR _ (by decide) _
      have hB2_le : σ cwB * σ cwB ≤ MULSTRIDE (σ cwB) := by
        rw [hMul_def]; have : σ cwB * σ cwB ≤ (2 * σ cwB + 1) * σ cwB := Nat.mul_le_mul_right _ (by omega); omega
      have h2B1_le : (2 * σ cwB + 1) * σ cwB ≤ MULSTRIDE (σ cwB) := by rw [hMul_def]; omega
      have hkB_le : k * σ cwB ≤ σ cwB * σ cwB := Nat.mul_le_mul_right _ (by omega)
      have hk1B_le : (k + 1) * σ cwB ≤ σ cwB * σ cwB := Nat.mul_le_mul_right _ (by omega)
      have hkC_le : k * σ cwC ≤ σ cwB * (4 * σ cwB + 1) := by rw [hCeq]; exact Nat.mul_le_mul_right _ (by omega)
      have hBC_le : σ cwB * (4 * σ cwB + 1) ≤ MULSTRIDE (σ cwB) := by rw [hMul_def]; omega
      have hIn := loopE_spec (w := w) B excJ excJC (by decide) (by decide) (by decide)
        (.sub (.reg cwB) (.reg excI)) (by decide)
        (andM (.add (.reg rG2) (.reg excI))
              (.add (.reg rG1) (.reg excJ))
              (.add (.add (.add (.reg rG3) (.mul (.reg excI) (.reg cwB))) (.reg excI)) (.reg excJ)))
        σk p hck
        (by simp (disch := decide) only [σk, setR_other, hJ])
        (by simp (disch := decide) only [σk, setR_other, hJC])
        (by simp (disch := decide) only [Ex.AllLe, σk, setR_other, setR_same]; omega)
        6000 2 (by decide)
        (fun j => E (σ rW) (andG (σ rG2 + k) (σ rG1 + j) (σ rG3 + k * σ cwB + k + j)))
        (fun j hj => by
          have hjB : j < σ cwB - k := by simpa (disch := decide) only [Ex.eval, σk, setR_other, setR_same] using hj
          let σj := setR (setR σk excJ j) excJC (Ex.eval σk (.sub (.reg cwB) (.reg excI)) - j)
          have hcj : Clean σj := (hck.setR _ (by decide) _).setR _ (by decide) _
          have ha := andM_spec (w := w) B
            (.add (.reg rG2) (.reg excI))
            (.add (.reg rG1) (.reg excJ))
            (.add (.add (.add (.reg rG3) (.mul (.reg excI) (.reg cwB))) (.reg excI)) (.reg excJ))
            (by decide) (by decide) (by decide) σj p hcj
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σj, σk, setR_other, setR_same]; omega)
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σj, σk, setR_other, setR_same]; omega)
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σj, σk, setR_other, setR_same]; omega)
            (by simp (disch := decide) only [Ex.eval, σj, σk, setR_other, setR_same]; omega)
          refine ha.out ?_
          simp (disch := decide) only [Ex.eval, σj, σk, setR_other, setR_same])
      have hAdd := excEmitAddSubEx_spec (w := w) B false
        (.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.reg excI) (.reg cwB)))
        (.add (.reg rG3) (.mul (.reg excI) (.reg cwB)))
        (.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.add (.reg excI) (.const 1)) (.reg cwB)))
        (.add (.add (.reg rG3) (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB)))
              (.mul (.reg excI) (.reg cwC)))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) σk p hck
        (by simp (disch := decide) only [σk, setR_other, hz1])
        (by simp (disch := decide) only [σk, setR_other, hz2])
        (by simp (disch := decide) only [σk, setR_other, hz3])
        (by simp (disch := decide) only [σk, setR_other, hz4])
        (by simp (disch := decide) only [σk, setR_other, hQ1])
        (by simp (disch := decide) only [σk, setR_other, hQ2])
        (by simp (disch := decide) only [σk, setR_other, hQ3])
        (by simp (disch := decide) only [σk, setR_other, hQ4])
        hB1 (by simp (disch := decide) only [σk, setR_other, hBB])
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σk, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σk, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σk, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σk, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [Ex.eval, σk, setR_other, setR_same]; omega)
      refine ((hIn.seq hAdd).mono (by simp only [Ex.cc, show (2 : Nat) + 1 = 3 from rfl]; unfold cb; omega)).out ?_
      simp (disch := decide) only [Ex.eval, σk, setR_other, setR_same, hCeq, E_append, exc_E_flatMap])
  refine (hLoop.mono (by simp only [Ex.cc, show (3 : Nat) + 1 = 4 from rfl]; unfold cb; omega)).out ?_
  simp only [Ex.eval, mulRegG, exc_E_flatMap]

/-- Set register `dst` (starting at 0) to `excBitWire c q flipped` given `eQ = q` and `flipped`. -/
def excSetBitWire (dst : Rg) (eQ : Ex NR) (flipped : Bool) : Stmt NR :=
  ifE (.sub (.reg rANC) eQ)
    (if flipped
     then setE dst (.add (.add (.reg cwB) (.const 1)) (.sub eQ (.reg rANC)))
     else setE dst (.add (.reg cwA) (.sub eQ (.reg rANC))))
    (if flipped then setE dst (.reg cwB) else .skip)

private theorem exc_rCF_mem_scratch : rCF ∈ scratch := by decide
private theorem exc_tmps_sub_scratch : ∀ t ∈ tmps, t ∈ scratch := by decide

private theorem excSetBitWire_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (dst : Rg) (hds : dst ∉ scratch) (eQ : Ex NR) (hgQ : Good eQ)
    (hccQ : eQ.cc + 100 ≤ 600 ∧ eQ.dd ≤ 2) (hndQ : eQ.need ≤ 4) (flipped : Bool)
    (σ : Regs NR) (p : Nat) (hc : Clean σ) (hzd : σ dst = 0)
    (hANC : σ rANC = c.ancillas) (hB0 : σ cwB = Bexc c) (hA0 : σ cwA = Aexc c)
    (hQle : eQ.AllLe σ B) (hQm : eQ.eval σ < Mexc c)
    (hBbd : 10 * (n + c.ancillas + Aexc c + 20) ≤ B) :
    Runs w (excSetBitWire dst eQ flipped) σ p (setR σ dst (excBitWire c (eQ.eval σ) flipped)) p
      (cb B 2000 2) [] := by
  have hord := excLayout_order c
  have hBexc : Bexc c ≤ B := by omega
  have hAexc : Aexc c ≤ B := by omega
  let eCond : Ex NR := .sub (.reg rANC) eQ
  have hCond : eCond.AllLe σ B := by
    simp only [eCond, Ex.AllLe, hANC]; exact ⟨by omega, hQle⟩
  have hCondHr : ∀ r ∈ eCond.regs, r ∉ rCF :: tmps := by
    intro r hr
    simp only [eCond, Ex.regs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | hr
    · decide
    · have hns := hgQ.1 r hr
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hns exc_rCF_mem_scratch
      · exact hns (exc_tmps_sub_scratch r hm')
  have hCondNeed : eCond.need ≤ 6 := by simp only [eCond, Ex.need]; omega
  unfold excSetBitWire
  have hIf := ifE_spec (w := w) B eCond
    (if flipped then setE dst (.add (.add (.reg cwB) (.const 1)) (.sub eQ (.reg rANC)))
     else setE dst (.add (.reg cwA) (.sub eQ (.reg rANC))))
    (if flipped then setE dst (.reg cwB) else .skip)
    σ (setR σ dst (excBitWire c (eQ.eval σ) flipped)) p p
    (cb B 1000 2) []
    (hc rCF exc_rCF_mem_scratch) (fun t ht => hc t (exc_tmps_sub_scratch t ht))
    hCondHr hCondNeed hCond
    (fun hzero => by
      have hge : ¬ eQ.eval σ < c.ancillas := by simp only [eCond, Ex.eval, hANC] at hzero; omega
      have hbw : excBitWire c (eQ.eval σ) flipped =
          if flipped then Bexc c + 1 + (eQ.eval σ - c.ancillas) else Aexc c + (eQ.eval σ - c.ancillas) := by
        unfold excBitWire notInWireExc oneWireExc; simp [hge, hQm]
      rw [hbw]
      cases flipped with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hg : Good (.add (.reg cwA) (.sub eQ (.reg rANC))) := by
          refine ⟨fun r hr => ?_, by simp only [Ex.need]; omega⟩
          simp only [Ex.regs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | hr | rfl
          · decide
          · exact hgQ.1 r hr
          · decide
        have hs := setE_to (w := w) B dst hds (.add (.reg cwA) (.sub eQ (.reg rANC))) hg σ p hc
          (by simp only [Ex.AllLe, Ex.eval, hA0, hANC]
              exact ⟨by unfold Mexc at hQm; omega, hAexc, hQle, by omega⟩)
          hzd (Aexc c + (eQ.eval σ - c.ancillas))
          (by simp [Ex.eval, hA0, hANC]) (by simp only [Ex.cc, Ex.dd]; omega)
        exact hs.mono (cb_c (c' := 1000) (by decide))
      | true =>
        simp only [↓reduceIte]
        have hg : Good (.add (.add (.reg cwB) (.const 1)) (.sub eQ (.reg rANC))) := by
          refine ⟨fun r hr => ?_, by simp only [Ex.need]; omega⟩
          simp only [Ex.regs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | hr | rfl
          · decide
          · exact hgQ.1 r hr
          · decide
        have hs := setE_to (w := w) B dst hds (.add (.add (.reg cwB) (.const 1)) (.sub eQ (.reg rANC))) hg σ p hc
          (by simp only [Ex.AllLe, Ex.eval, hB0, hANC]
              exact ⟨by unfold Mexc at hQm; omega, ⟨by omega, hBexc, by omega⟩, hQle, by omega⟩)
          hzd (Bexc c + 1 + (eQ.eval σ - c.ancillas))
          (by simp [Ex.eval, hB0, hANC]) (by simp only [Ex.cc, Ex.dd]; omega)
        exact hs.mono (cb_c (c' := 1000) (by decide)))
    (fun hpos => by
      have hlt : eQ.eval σ < c.ancillas := by simp only [eCond, Ex.eval, hANC] at hpos; omega
      have hbw : excBitWire c (eQ.eval σ) flipped = if flipped then Bexc c else 0 := by
        unfold excBitWire oneWireExc; simp [hlt]
      rw [hbw]
      cases flipped with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : setR σ dst 0 = σ := by funext r; by_cases hr : r = dst; subst hr; simp [setR_same, hzd]; simp [setR_other _ _ hr]
        rw [heq]; exact ⟨0, Nat.zero_le _, Exec.skip σ p⟩
      | true =>
        simp only [↓reduceIte]
        have hs := setE_to (w := w) B dst hds (.reg cwB) (by decide) σ p hc
          (by simp [Ex.AllLe, hB0]; omega) hzd (Bexc c) (by simp [Ex.eval, hB0]) (by decide)
        exact hs.mono (cb_c (c' := 1000) (by decide)))
  have hcc : eCond.cc ≤ 570 ∧ eCond.dd ≤ 2 := by simp only [eCond, Ex.cc, Ex.dd]; omega
  have hd : cb B eCond.cc eCond.dd ≤ cb B 570 2 :=
    Nat.le_trans (cb_c hcc.1) (cb_d hcc.2)
  have hlin : 6 * B + 6 ≤ cb B 12 2 := by
    have h1 := cb_lin (B := B) 6 6 (Nat.le_refl B)
    have h2 := cb_d (B := B) (c := 12) (d := 1) (d' := 2) (by decide)
    unfold cb at *; omega
  exact hIf.mono (by unfold cb at *; omega)


/-! ### 3.5 Per-Cell & Per-Op Stage Emitters (`excEmitZ`, `excEmitCZ`, `excEmitCCZ`, `excEmitSwap`, `excEmitH`) -/

/-- Shared context invariant for op-stage and accumulation emitters. -/
private def ExcCtx {n : Nat} (c : QuantumCircuit n) (σ : Regs NR) : Prop :=
  (∀ r : Rg, r.val ≤ 18 → σ r = EXCG c r) ∧
  Clean σ ∧
  σ excA1 = 0 ∧ σ excA2 = 0 ∧ σ excA3 = 0 ∧ σ excA4 = 0 ∧
  σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧
  σ excW1 = 0 ∧ σ excW2 = 0 ∧ σ excU = 0

private def eExcSrcTab : Ex NR := .add (.reg excSIM) (.mul (.reg excT) (.reg excSTEP))
private def eExcDstTab : Ex NR := .add (.reg excSIM) (.mul (.add (.reg excT) (.const 1)) (.reg excSTEP))
private def eExcSrc : Ex NR := .add eExcSrcTab (.mul (.reg excU) (.reg cwB))
private def eExcDst : Ex NR := .add eExcDstTab (.mul (.reg excU) (.reg cwB))
private def eExcScr : Ex NR := .add (.add eExcSrcTab (.reg excTBYTES)) (.mul (.reg excU) (.reg excPSCR))

private theorem exc_cell_eval {n : Nat} (c : QuantumCircuit n) (σ : Regs NR)
    (hG : ∀ r : Rg, r.val ≤ 18 → σ r = EXCG c r) :
    eExcSrcTab.eval σ = excTabBase c (σ excT) ∧
    eExcDstTab.eval σ = excTabBase c (σ excT + 1) ∧
    eExcSrc.eval σ = excTabBase c (σ excT) + σ excU * Bexc c ∧
    eExcDst.eval σ = excTabBase c (σ excT + 1) + σ excU * Bexc c ∧
    eExcScr.eval σ = excStepScr c (σ excT) + σ excU * PSCRexc c := by
  have hSIM : σ excSIM = SIMBASEexc c := hG excSIM (by decide)
  have hSTEP : σ excSTEP = STEPSTRIDEexc c := hG excSTEP (by decide)
  have hB : σ cwB = Bexc c := hG cwB (by decide)
  have hTB : σ excTBYTES = TBYTESexc c := hG excTBYTES (by decide)
  have hPSCR : σ excPSCR = PSCRexc c := hG excPSCR (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [eExcSrcTab, eExcDstTab, eExcSrc, eExcDst, eExcScr, Ex.eval,
    hSIM, hSTEP, hB, hTB, hPSCR, excTabBase, excStepScr]

private theorem exc_cell_allLe {n : Nat} (c : QuantumCircuit n) (B : Nat) (σ : Regs NR)
    (hG : ∀ r : Rg, r.val ≤ 18 → σ r = EXCG c r)
    (ht : σ excT < Lexc c) (hu : σ excU < CELLSexc c)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    eExcSrcTab.AllLe σ B ∧ eExcDstTab.AllLe σ B ∧
    eExcSrc.AllLe σ B ∧ eExcDst.AllLe σ B ∧ eExcScr.AllLe σ B ∧
    excTabBase c (σ excT) + σ excU * Bexc c + Bexc c ≤ Wexc c ∧
    excTabBase c (σ excT + 1) + σ excU * Bexc c + Bexc c ≤ Wexc c ∧
    excStepScr c (σ excT) + σ excU * PSCRexc c + PSCRexc c ≤ Wexc c := by
  have hbd := exc_layout_bounds c
  have hord := excLayout_order c
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hSIM : σ excSIM = SIMBASEexc c := hG excSIM (by decide)
  have hSTEP : σ excSTEP = STEPSTRIDEexc c := hG excSTEP (by decide)
  have hB0 : σ cwB = Bexc c := hG cwB (by decide)
  have hTB : σ excTBYTES = TBYTESexc c := hG excTBYTES (by decide)
  have hPSCR : σ excPSCR = PSCRexc c := hG excPSCR (by decide)
  have hL : Lexc c = c.gates.length := rfl
  have ht1 : σ excT + 1 ≤ Lexc c := by omega
  have htS : σ excT * STEPSTRIDEexc c ≤ Lexc c * STEPSTRIDEexc c := Nat.mul_le_mul_right _ (by omega)
  have ht1S : (σ excT + 1) * STEPSTRIDEexc c ≤ Lexc c * STEPSTRIDEexc c := Nat.mul_le_mul_right _ ht1
  have huB : (σ excU + 1) * Bexc c ≤ TBYTESexc c := by
    unfold TBYTESexc; exact Nat.mul_le_mul_right _ (by omega)
  have huP : (σ excU + 1) * PSCRexc c ≤ CELLSexc c * PSCRexc c := Nat.mul_le_mul_right _ (by omega)
  have hACC : SIMBASEexc c + Lexc c * STEPSTRIDEexc c + TBYTESexc c = ACCBASEexc c := rfl
  have hSTEPd : TBYTESexc c + CELLSexc c * PSCRexc c = STEPSTRIDEexc c := rfl
  have hSrcLe : excTabBase c (σ excT) + σ excU * Bexc c + Bexc c ≤ Wexc c := by
    unfold excTabBase; rw [Nat.succ_mul] at huB; omega
  have hDstLe : excTabBase c (σ excT + 1) + σ excU * Bexc c + Bexc c ≤ Wexc c := by
    unfold excTabBase; rw [Nat.succ_mul] at huB; omega
  have hScrLe : excStepScr c (σ excT) + σ excU * PSCRexc c + PSCRexc c ≤ Wexc c := by
    unfold excStepScr excTabBase
    rw [Nat.succ_mul] at huP ht1S
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, hSrcLe, hDstLe, hScrLe⟩
  · simp only [eExcSrcTab, Ex.AllLe, Ex.eval, hSIM, hSTEP]; omega
  · simp only [eExcDstTab, Ex.AllLe, Ex.eval, hSIM, hSTEP]; omega
  · simp only [eExcSrc, eExcSrcTab, Ex.AllLe, Ex.eval, hSIM, hSTEP, hB0]
    unfold excTabBase at hSrcLe; omega
  · simp only [eExcDst, eExcDstTab, Ex.AllLe, Ex.eval, hSIM, hSTEP, hB0]
    unfold excTabBase at hDstLe; omega
  · simp only [eExcScr, eExcSrcTab, Ex.AllLe, Ex.eval, hSIM, hSTEP, hTB, hPSCR]
    unfold excStepScr excTabBase at hScrLe; omega

/-- Emit `excDiagCellNG c src dst scr condW` for the current cell `σ excU`.
    When `useScrCond = false`, `condW = σ excW1`; when `true`, `condW = scr + 1`. -/
def excEmitDiagCell (useScrCond : Bool) : Stmt NR :=
  let eCond : Ex NR := if useScrCond then .add eExcScr (.const 1) else .reg excW1
  let eNotCond : Ex NR := .add eExcScr (.const 2)
  let eValPos  : Ex NR := .add eExcScr (.const 3)
  let eValNeg  : Ex NR := .add eValPos (.reg cwB)
  let eCar0    : Ex NR := .add eValPos (.mul (.const 2) (.reg cwB))
  let eCar1    : Ex NR := .add eCar0 (.reg cwC)
  .seq (notM eNotCond)
  (.seq (copyM eCond eNotCond)
  (.seq (excEmitAddSubEx false eExcSrc eExcSrc eValPos eCar0)
  (.seq (excEmitAddSubEx true (.const 0) eValPos eValNeg eCar1)
        (excEmitMuxRegEx eCond eNotCond eValNeg eValPos eExcDst))))

private theorem excEmitDiagCell_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (useScrCond : Bool) (σ : Regs NR) (p : Nat)
    (hG : ∀ r : Rg, r.val ≤ 18 → σ r = EXCG c r) (hc : Clean σ)
    (hzA : σ excA1 = 0 ∧ σ excA2 = 0 ∧ σ excA3 = 0 ∧ σ excA4 = 0)
    (hzQ : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0)
    (ht : σ excT < Lexc c) (hu : σ excU < CELLSexc c)
    (hw1 : ¬ useScrCond → σ excW1 < Wexc c)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let src := excTabBase c (σ excT) + σ excU * Bexc c
    let dst := excTabBase c (σ excT + 1) + σ excU * Bexc c
    let scr := excStepScr c (σ excT) + σ excU * PSCRexc c
    let condW := if useScrCond then scr + 1 else σ excW1
    Runs w (excEmitDiagCell useScrCond) σ p σ p (cb B 200000 3)
      (E (Wexc c) (excDiagCellNG c src dst scr condW)) := by
  intro src dst scr condW
  have hbd := exc_layout_bounds c
  have hord := excLayout_order c
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hB0 : σ cwB = Bexc c := hG cwB (by decide)
  have hC0 : σ cwC = Cexc c := hG cwC (by decide)
  have hW0 : σ rW = Wexc c := hG rW (by decide)
  have hev := exc_cell_eval c σ hG
  have hal := exc_cell_allLe c B σ hG ht hu hB
  have hPSCR : PSCRexc c = 3 + 2 * Bexc c + 2 * Cexc c := rfl
  have hCdef : Cexc c = 4 * Bexc c + 1 := rfl
  have hCondLe : condW ≤ Wexc c := by
    dsimp only [condW]
    cases useScrCond with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_of_lt (hw1 (by decide))
    | true => simp only [↓reduceIte]; omega
  let eCond : Ex NR := if useScrCond then .add eExcScr (.const 1) else .reg excW1
  let eNotCond : Ex NR := .add eExcScr (.const 2)
  let eValPos  : Ex NR := .add eExcScr (.const 3)
  let eValNeg  : Ex NR := .add eValPos (.reg cwB)
  let eCar0    : Ex NR := .add eValPos (.mul (.const 2) (.reg cwB))
  let eCar1    : Ex NR := .add eCar0 (.reg cwC)
  have heCondEval : eCond.eval σ = condW := by
    cases useScrCond <;> simp [eCond, condW, scr, hev.2.2.2.2, Ex.eval]
  have heCondSmall : Small eCond := by cases useScrCond <;> decide
  have heCondGood : Good eCond := heCondSmall.2.2
  have heCondCC : eCond.cc + 20 ≤ 600 ∧ eCond.dd ≤ 2 := by cases useScrCond <;> decide
  have heCondAllLe : eCond.AllLe σ B := by
    cases useScrCond with
    | false => simp only [eCond, Bool.false_eq_true, ↓reduceIte, Ex.AllLe]; have := hw1 (by decide); omega
    | true =>
      simp only [eCond, ↓reduceIte, Ex.AllLe, Ex.eval, hev.2.2.2.2]
      exact ⟨by omega, hal.2.2.2.2.1, by omega⟩
  have hNotAllLe : eNotCond.AllLe σ B := by
    simp only [eNotCond, Ex.AllLe, Ex.eval, hev.2.2.2.2]; exact ⟨by omega, hal.2.2.2.2.1, by omega⟩
  have hPosAllLe : eValPos.AllLe σ B := by
    simp only [eValPos, Ex.AllLe, Ex.eval, hev.2.2.2.2]; exact ⟨by omega, hal.2.2.2.2.1, by omega⟩
  have hNegAllLe : eValNeg.AllLe σ B := by
    simp only [eValNeg, eValPos, Ex.AllLe, Ex.eval, hev.2.2.2.2, hB0]
    exact ⟨by omega, ⟨by omega, hal.2.2.2.2.1, by omega⟩, by omega⟩
  have hCar0AllLe : eCar0.AllLe σ B := by
    simp only [eCar0, eValPos, Ex.AllLe, Ex.eval, hev.2.2.2.2, hB0]
    exact ⟨by omega, ⟨by omega, hal.2.2.2.2.1, by omega⟩, ⟨by omega, by omega, by omega⟩⟩
  have hCar1AllLe : eCar1.AllLe σ B := by
    simp only [eCar1, eCar0, eValPos, Ex.AllLe, Ex.eval, hev.2.2.2.2, hB0, hC0]
    exact ⟨by omega, ⟨by omega, ⟨by omega, hal.2.2.2.2.1, by omega⟩, ⟨by omega, by omega, by omega⟩⟩, by omega⟩
  have h1 := notM_spec (w := w) B eNotCond (by decide) σ p hc hNotAllLe
    (by simp only [eNotCond, Ex.eval, hev.2.2.2.2, hW0]; omega)
  have h2 := copyM_spec (w := w) B eCond eNotCond heCondSmall (by decide) σ p hc heCondAllLe hNotAllLe
    (by simp only [heCondEval, eNotCond, Ex.eval, hev.2.2.2.2, hW0]; omega)
  have h3 := excEmitAddSubEx_spec (w := w) B false eExcSrc eExcSrc eValPos eCar0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σ p hc
    hzA.1 hzA.2.1 hzA.2.2.1 hzA.2.2.2 hzQ.1 hzQ.2.1 hzQ.2.2.1 hzQ.2.2.2
    (by omega) (by rw [hB0]; omega) hal.2.2.1 hal.2.2.1 hPosAllLe hCar0AllLe
    (by simp only [eValPos, eCar0, Ex.eval, hev.2.2.1, hev.2.2.2.2, hB0, hW0]; omega)
  have h4 := excEmitAddSubEx_spec (w := w) B true (.const 0) eValPos eValNeg eCar1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σ p hc
    hzA.1 hzA.2.1 hzA.2.2.1 hzA.2.2.2 hzQ.1 hzQ.2.1 hzQ.2.2.1 hzQ.2.2.2
    (by omega) (by rw [hB0]; omega) (by simp [Ex.AllLe]) hPosAllLe hNegAllLe hCar1AllLe
    (by simp only [eValPos, eValNeg, eCar1, eCar0, Ex.eval, hev.2.2.2.2, hB0, hC0, hW0]; omega)
  have h5 := excEmitMuxRegEx_spec (w := w) B eCond eNotCond eValNeg eValPos eExcDst
    heCondGood (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) heCondCC (by decide) (by decide) (by decide) (by decide)
    σ p hc hzA.1 hzA.2.1 hzA.2.2.1 hzQ.2.1 hzQ.2.2.1 (by rw [hB0]; omega)
    heCondAllLe hNotAllLe hNegAllLe hPosAllLe hal.2.2.2.1
    (by simp only [heCondEval, eNotCond, eValPos, eValNeg, Ex.eval, hev.2.2.2.1, hev.2.2.2.2, hB0, hW0]; omega)
  have hd2 := cb_d (B := B) (c := 9000) (d := 2) (d' := 3) (by decide)
  refine ((h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono ?_).out ?_
  · unfold cb at *; omega
  · simp only [excDiagCellNG, E_append, List.append_assoc, hW0, hB0, hC0, heCondEval,
      eNotCond, eValPos, eValNeg, eCar0, eCar1, Ex.eval, hev.2.2.1, hev.2.2.2.1, hev.2.2.2.2]
    rfl

/-- Emit `excBitWire c (σ rQ) (cellFlips c u (σ rQ))` into `dst` for region `regMode ∈ {0, 1, 2}`. -/
def excSetFlippedWire (dst rQ : Rg) (regMode : Nat) : Stmt NR :=
  match regMode with
  | 0 => excSetBitWire dst (.reg rQ) false
  | 1 =>
    ifE (.add (.sub (.reg rQ) (.reg excI)) (.sub (.reg excI) (.reg rQ)))
      (excSetBitWire dst (.reg rQ) true)
      (excSetBitWire dst (.reg rQ) false)
  | _ =>
    ifE (.add (.sub (.reg rQ) (.reg excI)) (.sub (.reg excI) (.reg rQ)))
      (excSetBitWire dst (.reg rQ) true)
      (ifE (.add (.sub (.reg rQ) (.reg excJ)) (.sub (.reg excJ) (.reg rQ)))
        (excSetBitWire dst (.reg rQ) true)
        (excSetBitWire dst (.reg rQ) false))

private theorem exc_cellFlips_regions {n : Nat} (c : QuantumCircuit n) (q : Nat) :
    cellFlips c 0 q = false ∧
    (∀ i < Mexc c, cellFlips c (1 + i) q = decide (i = q)) ∧
    (∀ i j, i < Mexc c → j < Mexc c → i < j →
      cellFlips c (1 + Mexc c + i * Mexc c + j) q = decide (i = q ∨ j = q)) := by
  refine ⟨by unfold cellFlips; simp, ?_, ?_⟩
  · intro i hi
    unfold cellFlips
    have h2 : 1 + i ≤ Mexc c := by omega
    simp [h2]
  · intro i j hi hj _
    unfold cellFlips
    have h2 : ¬ (1 + Mexc c + i * Mexc c + j ≤ Mexc c) := by omega
    have hsub : 1 + Mexc c + i * Mexc c + j - 1 - Mexc c = j + i * Mexc c := by omega
    have hdiv : (j + i * Mexc c) / Mexc c = i := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : (j + i * Mexc c) % Mexc c = j := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    simp [h2, hsub, hdiv, hmod]

private theorem exc_cellActive_regions {n : Nat} (c : QuantumCircuit n) :
    cellActive c 0 = true ∧
    (∀ i < Mexc c, cellActive c (1 + i) = true) ∧
    (∀ i j, i < Mexc c → j < Mexc c →
      cellActive c (1 + Mexc c + i * Mexc c + j) = decide (i < j)) := by
  refine ⟨by unfold cellActive; simp, ?_, ?_⟩
  · intro i hi; unfold cellActive; simp [show 1 + i ≤ Mexc c by omega]
  · intro i j hi hj
    unfold cellActive
    have h2 : ¬ (1 + Mexc c + i * Mexc c + j ≤ Mexc c) := by omega
    have hsub : 1 + Mexc c + i * Mexc c + j - 1 - Mexc c = j + i * Mexc c := by omega
    have hdiv : (j + i * Mexc c) / Mexc c = i := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : (j + i * Mexc c) % Mexc c = j := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    simp [h2, hsub, hdiv, hmod]

private def excFlipFor (regMode : Nat) (σ : Regs NR) (rQ : Rg) : Bool :=
  match regMode with
  | 0 => false
  | 1 => decide (σ excI = σ rQ)
  | _ => decide (σ excI = σ rQ ∨ σ excJ = σ rQ)

private theorem excSetFlippedWire_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (dst rQ : Rg) (hds : dst ∉ scratch) (hQs : rQ ∉ scratch)
    (regMode : Nat) (σ : Regs NR) (p : Nat)
    (hG : ∀ r : Rg, r.val ≤ 18 → σ r = EXCG c r) (hc : Clean σ) (hzd : σ dst = 0)
    (hQm : σ rQ < Mexc c)
    (hI : regMode ≠ 0 → σ excI < Mexc c)
    (hJ : 2 ≤ regMode → σ excJ < Mexc c ∧ σ excI < σ excJ)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs w (excSetFlippedWire dst rQ regMode) σ p
      (setR σ dst (excBitWire c (σ rQ) (excFlipFor regMode σ rQ))) p
      (cb B 6000 2) [] := by
  have hbd := exc_layout_bounds c
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hANC : σ rANC = c.ancillas := hG rANC (by decide)
  have hB0 : σ cwB = Bexc c := hG cwB (by decide)
  have hA0 : σ cwA = Aexc c := hG cwA (by decide)
  have hQgood : Good (.reg rQ) := ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; exact hQs, by simp [Ex.need]⟩
  have hQle : (.reg rQ : Ex NR).AllLe σ B := by simp only [Ex.AllLe]; omega
  have hBbd : 10 * (n + c.ancillas + Aexc c + 20) ≤ B := by omega
  have hSet : ∀ fl : Bool, Runs w (excSetBitWire dst (.reg rQ) fl) σ p (setR σ dst (excBitWire c (σ rQ) fl)) p (cb B 2000 2) [] := fun fl =>
    excSetBitWire_spec (w := w) c B dst hds (.reg rQ) hQgood (by simp [Ex.cc, Ex.dd]) (by simp [Ex.need]) fl
      σ p hc hzd hANC hB0 hA0 hQle hQm hBbd
  have hEqGood : ∀ (rK : Rg), rK ∉ scratch →
      ∀ r ∈ (Ex.add (.sub (.reg rQ) (.reg rK)) (.sub (.reg rK) (.reg rQ))).regs, r ∉ rCF :: tmps := by
    intro rK hKs r hr hm
    simp only [Ex.regs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hns : r ∉ scratch := by rcases hr with (rfl | rfl) | (rfl | rfl) <;> assumption
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hns exc_rCF_mem_scratch
    · exact hns (exc_tmps_sub_scratch r hm')
  have hlin : 6 * B + 6 ≤ cb B 12 2 := by
    have h1 := cb_lin (B := B) 6 6 (Nat.le_refl B)
    have h2 := cb_d (B := B) (c := 12) (d := 1) (d' := 2) (by decide)
    unfold cb at *; omega
  match regMode with
  | 0 =>
    exact (hSet false).mono (by unfold cb; omega)
  | 1 =>
    have hIm := hI (by decide)
    let eEqI : Ex NR := .add (.sub (.reg rQ) (.reg excI)) (.sub (.reg excI) (.reg rQ))
    have hIf := ifE_spec (w := w) B eEqI _ _ σ (setR σ dst (excBitWire c (σ rQ) (decide (σ excI = σ rQ)))) p p
      (cb B 2000 2) []
      (hc rCF exc_rCF_mem_scratch) (fun t ht => hc t (exc_tmps_sub_scratch t ht))
      (hEqGood excI (by decide)) (by simp [eEqI, Ex.need])
      (by simp only [eEqI, Ex.AllLe, Ex.eval]; omega)
      (fun hz => by
        have heq : σ excI = σ rQ := by simp only [eEqI, Ex.eval] at hz; omega
        simpa [heq] using hSet true)
      (fun hnz => by
        have hne : σ excI ≠ σ rQ := by simp only [eEqI, Ex.eval] at hnz; omega
        simpa [hne] using hSet false)
    have hcc : cb B eEqI.cc eEqI.dd ≤ cb B 400 2 := by
      have : eEqI.cc ≤ 400 ∧ eEqI.dd ≤ 2 := by simp [eEqI, Ex.cc, Ex.dd]
      exact Nat.le_trans (cb_c this.1) (cb_d this.2)
    exact hIf.mono (by unfold cb at *; omega)
  | k + 2 =>
    have hIm := hI (by omega)
    have ⟨hJm, _⟩ := hJ (by omega)
    let eEqI : Ex NR := .add (.sub (.reg rQ) (.reg excI)) (.sub (.reg excI) (.reg rQ))
    let eEqJ : Ex NR := .add (.sub (.reg rQ) (.reg excJ)) (.sub (.reg excJ) (.reg rQ))
    have hIf := ifE_spec (w := w) B eEqI _ _ σ
      (setR σ dst (excBitWire c (σ rQ) (decide (σ excI = σ rQ ∨ σ excJ = σ rQ)))) p p
      (cb B 4500 2) []
      (hc rCF exc_rCF_mem_scratch) (fun t ht => hc t (exc_tmps_sub_scratch t ht))
      (hEqGood excI (by decide)) (by simp [eEqI, Ex.need])
      (by simp only [eEqI, Ex.AllLe, Ex.eval]; omega)
      (fun hz => by
        have heq : σ excI = σ rQ := by simp only [eEqI, Ex.eval] at hz; omega
        simpa [heq] using (hSet true).mono (by unfold cb; omega))
      (fun hnz => by
        have hneI : σ excI ≠ σ rQ := by simp only [eEqI, Ex.eval] at hnz; omega
        have hIf2 := ifE_spec (w := w) B eEqJ _ _ σ
          (setR σ dst (excBitWire c (σ rQ) (decide (σ excI = σ rQ ∨ σ excJ = σ rQ)))) p p
          (cb B 2000 2) []
          (hc rCF exc_rCF_mem_scratch) (fun t ht => hc t (exc_tmps_sub_scratch t ht))
          (hEqGood excJ (by decide)) (by simp [eEqJ, Ex.need])
          (by simp only [eEqJ, Ex.AllLe, Ex.eval]; omega)
          (fun hz2 => by
            have heqJ : σ excJ = σ rQ := by simp only [eEqJ, Ex.eval] at hz2; omega
            simpa [heqJ] using hSet true)
          (fun hnz2 => by
            have hneJ : σ excJ ≠ σ rQ := by simp only [eEqJ, Ex.eval] at hnz2; omega
            simpa [hneI, hneJ] using hSet false)
        have hcc2 : cb B eEqJ.cc eEqJ.dd ≤ cb B 400 2 := by
          have : eEqJ.cc ≤ 400 ∧ eEqJ.dd ≤ 2 := by simp [eEqJ, Ex.cc, Ex.dd]
          exact Nat.le_trans (cb_c this.1) (cb_d this.2)
        exact hIf2.mono (by unfold cb at *; omega))
    have hcc1 : cb B eEqI.cc eEqI.dd ≤ cb B 400 2 := by
      have : eEqI.cc ≤ 400 ∧ eEqI.dd ≤ 2 := by simp [eEqI, Ex.cc, Ex.dd]
      exact Nat.le_trans (cb_c this.1) (cb_d this.2)
    exact hIf.mono (by unfold cb at *; omega)

/-- Generic 3-region cell loop over all `CELLSexc c = 1 + M + M * M` cells without division. -/
def excEmitCellLoop (body0 body1 body2 : Stmt NR) : Stmt NR :=
  .seq body0
    (.seq (loopE excI excIC (.reg rM)
            (.seq (setE excU (.add (.const 1) (.reg excI)))
                  (.seq body1 (clear excU))))
          (loopE excI excIC (.reg rM)
            (loopE excJ excJC (.reg rM)
              (ifE (.sub (.reg excJ) (.reg excI)) .skip
                (.seq (setE excU (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excI) (.reg rM))) (.reg excJ)))
                      (.seq body2 (clear excU)))))))

private theorem excEmitCellLoop_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B ca d : Nat)
    (hd : 2 ≤ d) (body0 body1 body2 : Stmt NR) (f : Nat → List NG)
    (hInactive : ∀ u, cellActive c u = false → f u = [])
    (σ : Regs NR) (p : Nat)
    (hG : ∀ r : Rg, r.val ≤ 18 → σ r = EXCG c r) (hc : Clean σ)
    (hI0 : σ excI = 0) (hIC0 : σ excIC = 0) (hJ0 : σ excJ = 0) (hJC0 : σ excJC = 0) (hU0 : σ excU = 0)
    (h0 : Runs w body0 σ p σ p (cb B ca d) (E (Wexc c) (f 0)))
    (h1 : ∀ i < Mexc c,
      let σ1 := setR (setR (setR σ excI i) excIC (Mexc c - i)) excU (1 + i)
      Runs w body1 σ1 p σ1 p (cb B ca d) (E (Wexc c) (f (1 + i))))
    (h2 : ∀ i < Mexc c, ∀ j < Mexc c, i < j →
      let σ2 := setR (setR (setR (setR (setR σ excI i) excIC (Mexc c - i)) excJ j) excJC (Mexc c - j))
                  excU (1 + Mexc c + i * Mexc c + j)
      Runs w body2 σ2 p σ2 p (cb B ca d) (E (Wexc c) (f (1 + Mexc c + i * Mexc c + j))))
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs w (excEmitCellLoop body0 body1 body2) σ p σ p (cb B (3 * ca + 4000) (d + 2))
      (E (Wexc c) ((List.range (CELLSexc c)).flatMap f)) := by
  have hbd := exc_layout_bounds c
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hM : σ rM = Mexc c := hG rM (by decide)
  have hCELLS : CELLSexc c = 1 + Mexc c + Mexc c * Mexc c := rfl
  have hd2 : cb B 620 2 ≤ cb B 620 d := cb_d hd
  have hlin : cb B 1 1 ≤ cb B 1 d := cb_d (by omega)
  have h1pw : 1 ≤ (B + 1) ^ d := one_le_pw B d
  have hBpw : B + 1 ≤ (B + 1) ^ d := by simpa [cb] using hlin
  -- Region 1 loop
  have hLoop1 := loopE_spec (w := w) B excI excIC (by decide) (by decide) (by decide)
    (.reg rM) (by decide) _ σ p hc hI0 hIC0 (by simp only [Ex.AllLe, hM]; omega)
    (ca + 800) d (by simp [Ex.dd]) (fun i => E (Wexc c) (f (1 + i)))
    (fun i hi => by
      have hiM : i < Mexc c := by simpa only [Ex.eval, hM] using hi
      let σi := setR (setR σ excI i) excIC (Ex.eval σ (.reg rM) - i)
      have hci : Clean σi := (hc.setR _ (by decide) _).setR _ (by decide) _
      have hs := setE_to (w := w) B excU (by decide) (.add (.const 1) (.reg excI)) (by decide) σi p hci
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σi, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [σi, setR_other, hU0])
        (1 + i) (by simp (disch := decide) only [Ex.eval, σi, setR_other, setR_same]) (by decide)
      have hbi := h1 i hiM
      have hEq1 : setR σi excU (1 + i) = setR (setR (setR σ excI i) excIC (Mexc c - i)) excU (1 + i) := by
        simp only [σi, Ex.eval, hM]
      rw [← hEq1] at hbi
      have hcl := clear_spec (w := w) excU (setR σi excU (1 + i)) p
      have hclr : setR (setR σi excU (1 + i)) excU 0 = σi := by
        funext r; by_cases hr : r = excU
        · subst hr; simp (disch := decide) only [σi, setR_same, setR_other, hU0]
        · simp [setR_other _ _ hr]
      rw [hclr] at hcl
      have huval : (setR σi excU (1 + i)) excU = 1 + i := by simp [setR_same]
      have h1i : 1 + i ≤ B := by omega
      refine ((hs.seq (hbi.seq hcl)).mono ?_).out (by simp)
      rw [huval]; simp only [cb, Nat.add_mul] at *; omega)
  -- Region 2 nested loop
  have hLoop2 := loopE_spec (w := w) B excI excIC (by decide) (by decide) (by decide)
    (.reg rM) (by decide) _ σ p hc hI0 hIC0 (by simp only [Ex.AllLe, hM]; omega)
    (ca + 1200) (d + 1) (by simp [Ex.dd])
    (fun i => (List.range (Mexc c)).flatMap fun j => E (Wexc c) (f (1 + Mexc c + i * Mexc c + j)))
    (fun i hi => by
      have hiM : i < Mexc c := by simpa only [Ex.eval, hM] using hi
      let σi := setR (setR σ excI i) excIC (Ex.eval σ (.reg rM) - i)
      have hci : Clean σi := (hc.setR _ (by decide) _).setR _ (by decide) _
      have hIn := loopE_spec (w := w) B excJ excJC (by decide) (by decide) (by decide)
        (.reg rM) (by decide) _ σi p hci
        (by simp (disch := decide) only [σi, setR_other, hJ0])
        (by simp (disch := decide) only [σi, setR_other, hJC0])
        (by simp (disch := decide) only [Ex.AllLe, σi, setR_other, hM]; omega)
        (ca + 1000) d (by simp [Ex.dd]) (fun j => E (Wexc c) (f (1 + Mexc c + i * Mexc c + j)))
        (fun j hj => by
          have hjM : j < Mexc c := by simpa (disch := decide) only [Ex.eval, σi, setR_other, hM] using hj
          let σj := setR (setR σi excJ j) excJC (Ex.eval σi (.reg rM) - j)
          have hcj : Clean σj := (hci.setR _ (by decide) _).setR _ (by decide) _
          have hIf := ifE_spec (w := w) B (.sub (.reg excJ) (.reg excI)) _ _ σj σj p p
            (cb B (ca + 900) d) (E (Wexc c) (f (1 + Mexc c + i * Mexc c + j)))
            (hcj rCF exc_rCF_mem_scratch) (fun t ht => hcj t (exc_tmps_sub_scratch t ht))
            (by decide) (by decide)
            (by simp (disch := decide) only [Ex.AllLe, σj, σi, setR_other, setR_same]; omega)
            (fun hz => by
              have hle : j ≤ i := by simp (disch := decide) only [Ex.eval, σj, σi, setR_other, setR_same] at hz; omega
              have hinact : cellActive c (1 + Mexc c + i * Mexc c + j) = false := by
                rw [(exc_cellActive_regions c).2.2 i j hiM hjM]; simp [show ¬ i < j by omega]
              have hfnil : f (1 + Mexc c + i * Mexc c + j) = [] := hInactive _ hinact
              rw [hfnil]
              exact ⟨0, Nat.zero_le _, Exec.skip σj p⟩)
            (fun hnz => by
              have hij : i < j := by simp (disch := decide) only [Ex.eval, σj, σi, setR_other, setR_same] at hnz; omega
              have huLt : 1 + Mexc c + i * Mexc c + j < CELLSexc c := by
                have : i * Mexc c + j < Mexc c * Mexc c := by
                  have h1 : (i + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ hiM
                  rw [Nat.succ_mul] at h1; omega
                omega
              have hs := setE_to (w := w) B excU (by decide)
                (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excI) (.reg rM))) (.reg excJ))
                (by decide) σj p hcj
                (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σj, σi, setR_other, setR_same, hM]; omega)
                (by simp (disch := decide) only [σj, σi, setR_other, hU0])
                (1 + Mexc c + i * Mexc c + j)
                (by simp (disch := decide) only [Ex.eval, σj, σi, setR_other, setR_same, hM]) (by decide)
              have hbij := h2 i hiM j hjM hij
              have hEq2 : setR σj excU (1 + Mexc c + i * Mexc c + j) =
                  setR (setR (setR (setR (setR σ excI i) excIC (Mexc c - i)) excJ j) excJC (Mexc c - j))
                    excU (1 + Mexc c + i * Mexc c + j) := by
                simp (disch := decide) only [σj, σi, Ex.eval, setR_other, hM]
              rw [← hEq2] at hbij
              have hcl := clear_spec (w := w) excU (setR σj excU (1 + Mexc c + i * Mexc c + j)) p
              have hclr : setR (setR σj excU (1 + Mexc c + i * Mexc c + j)) excU 0 = σj := by
                funext r; by_cases hr : r = excU
                · subst hr; simp (disch := decide) only [σj, σi, setR_same, setR_other, hU0]
                · simp [setR_other _ _ hr]
              rw [hclr] at hcl
              have huval : (setR σj excU (1 + Mexc c + i * Mexc c + j)) excU = 1 + Mexc c + i * Mexc c + j := by
                simp [setR_same]
              have huB : 1 + Mexc c + i * Mexc c + j ≤ B := by omega
              refine ((hs.seq (hbij.seq hcl)).mono ?_).out (by simp)
              rw [huval]; simp only [cb, Nat.add_mul] at *; omega)
          have hccSub : cb B (Ex.sub (.reg excJ) (.reg excI)).cc (Ex.sub (.reg excJ) (.reg excI)).dd ≤ cb B 50 d := by
            have : (Ex.sub (.reg excJ) (.reg excI) : Ex NR).cc ≤ 50 ∧ (Ex.sub (.reg excJ) (.reg excI) : Ex NR).dd ≤ d := by
              simp [Ex.cc, Ex.dd]; omega
            exact Nat.le_trans (cb_c this.1) (cb_d this.2)
          exact hIf.mono (by simp only [cb, Nat.add_mul] at *; omega))
      refine (hIn.mono (by simp only [Ex.cc, cb, Nat.add_mul]; omega)).out ?_
      simp (disch := decide) only [Ex.eval, σi, setR_other, hM])
  have hL0d : cb B ca d ≤ cb B ca (d + 2) := cb_d (by omega)
  have hL1d : cb B (ca + 800 + (Ex.reg rM : Ex NR).cc + 40) (d + 1) ≤ cb B (ca + 900) (d + 2) := by
    have hc1 : ca + 800 + (Ex.reg rM : Ex NR).cc + 40 ≤ ca + 900 := by simp [Ex.cc]
    exact Nat.le_trans (cb_c hc1) (cb_d (by omega))
  have hL2d : cb B (ca + 1200 + (Ex.reg rM : Ex NR).cc + 40) ((d + 1) + 1) ≤ cb B (ca + 1300) (d + 2) := by
    have hc2 : ca + 1200 + (Ex.reg rM : Ex NR).cc + 40 ≤ ca + 1300 := by simp [Ex.cc]
    exact Nat.le_trans (cb_c hc2) (cb_d (by omega))
  refine ((h0.seq (hLoop1.seq hLoop2)).mono ?_).out ?_
  · simp only [cb, Nat.add_mul, Nat.mul_assoc] at *; omega
  · rw [hCELLS, flatMap_range_cells, E_append, E_append, exc_E_flatMap, exc_E_flatMap]
    simp only [Ex.eval, hM, exc_E_flatMap, List.append_assoc]

/-- Emit `excOpStageNG c (σ excT) (.z q)` where `σ excP1 = q.val`. -/
def excEmitZ : Stmt NR :=
  excEmitCellLoop
    (.seq (excSetFlippedWire excW1 excP1 0) (.seq (excEmitDiagCell false) (clear excW1)))
    (.seq (excSetFlippedWire excW1 excP1 1) (.seq (excEmitDiagCell false) (clear excW1)))
    (.seq (excSetFlippedWire excW1 excP1 2) (.seq (excEmitDiagCell false) (clear excW1)))

theorem excEmitZ_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (q : Fin (Mexc c)) (σ : Regs NR) (p : Nat)
    (hCtx : ExcCtx c σ) (hI0 : σ excI = 0) (hIC0 : σ excIC = 0) (hJ0 : σ excJ = 0) (hJC0 : σ excJC = 0)
    (ht : σ excT < Lexc c) (hq : σ excP1 = q.val)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs w excEmitZ σ p σ p (cb B 700000 5)
      (E (Wexc c) (excOpStageNG c (σ excT) (.z q))) := by
  obtain ⟨hG, hc, hA1, hA2, hA3, hA4, hQ1, hQ2, hQ3, hQ4, hW1, hW2, hU0⟩ := hCtx
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hbody : ∀ (m : Nat) (τ : Regs NR),
      (∀ r : Rg, r.val ≤ 18 → τ r = EXCG c r) → Clean τ →
      (τ excA1 = 0 ∧ τ excA2 = 0 ∧ τ excA3 = 0 ∧ τ excA4 = 0) →
      (τ cwQ1 = 0 ∧ τ cwQ2 = 0 ∧ τ cwQ3 = 0 ∧ τ cwQ4 = 0) →
      τ excW1 = 0 → τ excT = σ excT → τ excP1 = q.val → τ excU < CELLSexc c →
      cellActive c (τ excU) = true →
      cellFlips c (τ excU) q.val =
        (match m with | 0 => false | 1 => decide (τ excI = q.val) | _ => decide (τ excI = q.val ∨ τ excJ = q.val)) →
      (m ≠ 0 → τ excI < Mexc c) → (2 ≤ m → τ excJ < Mexc c ∧ τ excI < τ excJ) →
      Runs w (.seq (excSetFlippedWire excW1 excP1 m) (.seq (excEmitDiagCell false) (clear excW1)))
        τ p τ p (cb B 220000 3) (E (Wexc c) (excOpCellNG c (σ excT) (τ excU) (.z q))) := by
    intro m τ hGτ hcτ hAτ hQτ hW1τ hTτ hP1τ hUτ hAct hFl hIm hJm
    have hbw := excSetFlippedWire_spec (w := w) c B excW1 excP1 (by decide) (by decide) m τ p
      hGτ hcτ hW1τ (by rw [hP1τ]; exact q.isLt) hIm hJm hB
    let wq := excBitWire c q.val (cellFlips c (τ excU) q.val)
    have hEqW : excBitWire c (τ excP1) (excFlipFor m τ excP1) = wq := by
      dsimp only [wq, excFlipFor]; rw [hP1τ, hFl]
    rw [hEqW] at hbw
    let τ1 := setR τ excW1 wq
    have hbwLt : wq < Wexc c := excBitWire_lt c q.val _
    have hdg := excEmitDiagCell_spec (w := w) c B false τ1 p
      (fun r hr => by dsimp only [τ1]; rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hGτ r hr)
      (hcτ.setR _ (by decide) _)
      ⟨by simp (disch := decide) only [τ1, setR_other, hAτ.1],
       by simp (disch := decide) only [τ1, setR_other, hAτ.2.1],
       by simp (disch := decide) only [τ1, setR_other, hAτ.2.2.1],
       by simp (disch := decide) only [τ1, setR_other, hAτ.2.2.2]⟩
      ⟨by simp (disch := decide) only [τ1, setR_other, hQτ.1],
       by simp (disch := decide) only [τ1, setR_other, hQτ.2.1],
       by simp (disch := decide) only [τ1, setR_other, hQτ.2.2.1],
       by simp (disch := decide) only [τ1, setR_other, hQτ.2.2.2]⟩
      (by simp (disch := decide) only [τ1, setR_other, hTτ]; exact ht)
      (by simp (disch := decide) only [τ1, setR_other]; exact hUτ)
      (fun _ => by simp only [τ1, setR_same]; exact hbwLt) hB
    have hcl := clear_spec (w := w) excW1 τ1 p
    have hclr : setR τ1 excW1 0 = τ := by
      funext r; by_cases hr : r = excW1; subst hr; simp [setR_same, hW1τ]; simp [τ1, setR_other _ _ hr]
    rw [hclr] at hcl
    have hd2 := cb_d (B := B) (c := 6000) (d := 2) (d' := 3) (by decide)
    have hlin := cb_d (B := B) (c := 1) (d := 1) (d' := 3) (by decide)
    have h1pw : 1 ≤ (B + 1) ^ 3 := one_le_pw B 3
    have hBpw : B + 1 ≤ (B + 1) ^ 3 := by simpa [cb] using hlin
    refine ((hbw.seq (hdg.seq hcl)).mono ?_).out ?_
    · have : τ1 excW1 = wq := by simp [τ1, setR_same]
      rw [this]; unfold cb at *; omega
    · simp (disch := decide) only [τ1, setR_other, setR_same, hTτ, excOpCellNG, hAct, ↓reduceIte,
        List.nil_append, List.append_nil, wq, Bool.false_eq_true]
  have hL := excEmitCellLoop_spec (w := w) c B 220000 3 (by decide) _ _ _ (fun u => excOpCellNG c (σ excT) u (.z q))
    (fun u hu => by simp [excOpCellNG, hu]) σ p hG hc hI0 hIC0 hJ0 hJC0 hU0
    (by have := hbody 0 σ hG hc ⟨hA1, hA2, hA3, hA4⟩ ⟨hQ1, hQ2, hQ3, hQ4⟩ hW1 rfl hq (by rw [hU0]; exact (excLayout_order c).2.1)
          (by rw [hU0]; exact (exc_cellActive_regions c).1) (by rw [hU0]; exact (exc_cellFlips_regions c q.val).1)
          (fun h => absurd rfl h) (fun h => by omega)
        rwa [hU0] at this)
    (fun i hi => by
      let σ1 := setR (setR (setR σ excI i) excIC (Mexc c - i)) excU (1 + i)
      exact hbody 1 σ1
        (fun r hr => by
          have h1 : r ≠ excU := fun e => by subst e; revert hr; decide
          have h2 : r ≠ excIC := fun e => by subst e; revert hr; decide
          have h3 : r ≠ excI := fun e => by subst e; revert hr; decide
          simp [σ1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, hG r hr])
        (((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
        ⟨by simp (disch := decide) only [σ1, setR_other, hA1], by simp (disch := decide) only [σ1, setR_other, hA2],
         by simp (disch := decide) only [σ1, setR_other, hA3], by simp (disch := decide) only [σ1, setR_other, hA4]⟩
        ⟨by simp (disch := decide) only [σ1, setR_other, hQ1], by simp (disch := decide) only [σ1, setR_other, hQ2],
         by simp (disch := decide) only [σ1, setR_other, hQ3], by simp (disch := decide) only [σ1, setR_other, hQ4]⟩
        (by simp (disch := decide) only [σ1, setR_other, hW1])
        (by simp (disch := decide) only [σ1, setR_other])
        (by simp (disch := decide) only [σ1, setR_other, hq])
        (by simp only [σ1, setR_same]; unfold CELLSexc; omega)
        (by simp only [σ1, setR_same]; exact (exc_cellActive_regions c).2.1 i hi)
        (by simp (disch := decide) only [σ1, setR_same, setR_other]; exact (exc_cellFlips_regions c q.val).2.1 i hi)
        (fun _ => by simp (disch := decide) only [σ1, setR_other, setR_same]; exact hi)
        (fun h => by omega))
    (fun i hi j hj hij => by
      let σ2 := setR (setR (setR (setR (setR σ excI i) excIC (Mexc c - i)) excJ j) excJC (Mexc c - j))
                  excU (1 + Mexc c + i * Mexc c + j)
      have huLt : 1 + Mexc c + i * Mexc c + j < CELLSexc c := by
        have h1 : (i + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ hi
        rw [Nat.succ_mul] at h1; unfold CELLSexc; omega
      exact hbody 2 σ2
        (fun r hr => by
          have h1 : r ≠ excU := fun e => by subst e; revert hr; decide
          have h2 : r ≠ excJC := fun e => by subst e; revert hr; decide
          have h3 : r ≠ excJ := fun e => by subst e; revert hr; decide
          have h4 : r ≠ excIC := fun e => by subst e; revert hr; decide
          have h5 : r ≠ excI := fun e => by subst e; revert hr; decide
          simp [σ2, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5, hG r hr])
        (((((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
        ⟨by simp (disch := decide) only [σ2, setR_other, hA1], by simp (disch := decide) only [σ2, setR_other, hA2],
         by simp (disch := decide) only [σ2, setR_other, hA3], by simp (disch := decide) only [σ2, setR_other, hA4]⟩
        ⟨by simp (disch := decide) only [σ2, setR_other, hQ1], by simp (disch := decide) only [σ2, setR_other, hQ2],
         by simp (disch := decide) only [σ2, setR_other, hQ3], by simp (disch := decide) only [σ2, setR_other, hQ4]⟩
        (by simp (disch := decide) only [σ2, setR_other, hW1])
        (by simp (disch := decide) only [σ2, setR_other])
        (by simp (disch := decide) only [σ2, setR_other, hq])
        (by simp only [σ2, setR_same]; exact huLt)
        (by simp only [σ2, setR_same]; rw [(exc_cellActive_regions c).2.2 i j hi hj]; simp [hij])
        (by simp (disch := decide) only [σ2, setR_same, setR_other]; exact (exc_cellFlips_regions c q.val).2.2 i j hi hj hij)
        (fun _ => by simp (disch := decide) only [σ2, setR_other, setR_same]; exact hi)
        (fun _ => by simp (disch := decide) only [σ2, setR_other, setR_same]; exact ⟨hj, hij⟩))
    hB
  exact hL.mono (cb_c (by decide))


/-- Emit `excOpStageNG c (σ excT) (.cz a b h)` where `σ excP2 = a.val` and `σ excP3 = b.val`. -/
def excEmitCZ : Stmt NR :=
  let body (m : Nat) : Stmt NR :=
    .seq (excSetFlippedWire excW1 excP2 m)
    (.seq (excSetFlippedWire excW2 excP3 m)
    (.seq (andM (.reg excW1) (.reg excW2) (.add eExcScr (.const 1)))
    (.seq (clear excW2)
    (.seq (clear excW1) (excEmitDiagCell true)))))
  excEmitCellLoop (body 0) (body 1) (body 2)

theorem excEmitCZ_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (a b : Fin (Mexc c)) (h : a ≠ b) (σ : Regs NR) (p : Nat)
    (hCtx : ExcCtx c σ) (hI0 : σ excI = 0) (hIC0 : σ excIC = 0) (hJ0 : σ excJ = 0) (hJC0 : σ excJC = 0)
    (ht : σ excT < Lexc c) (ha : σ excP2 = a.val) (hb : σ excP3 = b.val)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs w excEmitCZ σ p σ p (cb B 800000 5)
      (E (Wexc c) (excOpStageNG c (σ excT) (.cz a b h))) := by
  obtain ⟨hG, hc, hA1, hA2, hA3, hA4, hQ1, hQ2, hQ3, hQ4, hW1, hW2, hU0⟩ := hCtx
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hbody : ∀ (m : Nat) (τ : Regs NR),
      (∀ r : Rg, r.val ≤ 18 → τ r = EXCG c r) → Clean τ →
      (τ excA1 = 0 ∧ τ excA2 = 0 ∧ τ excA3 = 0 ∧ τ excA4 = 0) →
      (τ cwQ1 = 0 ∧ τ cwQ2 = 0 ∧ τ cwQ3 = 0 ∧ τ cwQ4 = 0) →
      τ excW1 = 0 → τ excW2 = 0 → τ excT = σ excT → τ excP2 = a.val → τ excP3 = b.val →
      τ excU < CELLSexc c → cellActive c (τ excU) = true →
      cellFlips c (τ excU) a.val = (match m with | 0 => false | 1 => decide (τ excI = a.val) | _ => decide (τ excI = a.val ∨ τ excJ = a.val)) →
      cellFlips c (τ excU) b.val = (match m with | 0 => false | 1 => decide (τ excI = b.val) | _ => decide (τ excI = b.val ∨ τ excJ = b.val)) →
      (m ≠ 0 → τ excI < Mexc c) → (2 ≤ m → τ excJ < Mexc c ∧ τ excI < τ excJ) →
      Runs w (.seq (excSetFlippedWire excW1 excP2 m)
              (.seq (excSetFlippedWire excW2 excP3 m)
              (.seq (andM (.reg excW1) (.reg excW2) (.add eExcScr (.const 1)))
              (.seq (clear excW2) (.seq (clear excW1) (excEmitDiagCell true))))))
        τ p τ p (cb B 250000 3) (E (Wexc c) (excOpCellNG c (σ excT) (τ excU) (.cz a b h))) := by
    intro m τ hGτ hcτ hAτ hQτ hW1τ hW2τ hTτ hP2τ hP3τ hUτ hAct hFla hFlb hIm hJm
    let wa := excBitWire c a.val (cellFlips c (τ excU) a.val)
    let wb := excBitWire c b.val (cellFlips c (τ excU) b.val)
    have hwaLt : wa < Wexc c := excBitWire_lt c a.val _
    have hwbLt : wb < Wexc c := excBitWire_lt c b.val _
    have hbwa := excSetFlippedWire_spec (w := w) c B excW1 excP2 (by decide) (by decide) m τ p
      hGτ hcτ hW1τ (by rw [hP2τ]; exact a.isLt) hIm hJm hB
    have hEqa : excBitWire c (τ excP2) (excFlipFor m τ excP2) = wa := by
      dsimp only [wa, excFlipFor]; rw [hP2τ, hFla]
    rw [hEqa] at hbwa
    let τ1 := setR τ excW1 wa
    have hG1 : ∀ r : Rg, r.val ≤ 18 → τ1 r = EXCG c r := fun r hr => by
      dsimp only [τ1]; rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hGτ r hr
    have hbwb := excSetFlippedWire_spec (w := w) c B excW2 excP3 (by decide) (by decide) m τ1 p
      hG1 (hcτ.setR _ (by decide) _)
      (by simp (disch := decide) only [τ1, setR_other, hW2τ])
      (by simp (disch := decide) only [τ1, setR_other, hP3τ]; exact b.isLt)
      (fun hm => by simp (disch := decide) only [τ1, setR_other]; exact hIm hm)
      (fun hm => by simp (disch := decide) only [τ1, setR_other]; exact hJm hm) hB
    have hEqb : excBitWire c (τ1 excP3) (excFlipFor m τ1 excP3) = wb := by
      dsimp only [wb, excFlipFor]
      have hp3 : τ1 excP3 = b.val := by simp (disch := decide) only [τ1, setR_other, hP3τ]
      have hi1 : τ1 excI = τ excI := by simp (disch := decide) only [τ1, setR_other]
      have hj1 : τ1 excJ = τ excJ := by simp (disch := decide) only [τ1, setR_other]
      rw [hp3, hi1, hj1, hFlb]
    rw [hEqb] at hbwb
    let τ2 := setR τ1 excW2 wb
    have hG2 : ∀ r : Rg, r.val ≤ 18 → τ2 r = EXCG c r := fun r hr => by
      dsimp only [τ2]; rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hG1 r hr
    have hev2 := exc_cell_eval c τ2 hG2
    have hal2 := exc_cell_allLe c B τ2 hG2
      (by simp (disch := decide) only [τ2, τ1, setR_other, hTτ]; exact ht)
      (by simp (disch := decide) only [τ2, τ1, setR_other]; exact hUτ) hB
    have hPSCR : PSCRexc c = 3 + 2 * Bexc c + 2 * Cexc c := rfl
    have hW0 : τ2 rW = Wexc c := hG2 rW (by decide)
    have hand := andM_spec (w := w) B (.reg excW1) (.reg excW2) (.add eExcScr (.const 1))
      (by decide) (by decide) (by decide) τ2 p ((hcτ.setR _ (by decide) _).setR _ (by decide) _)
      (by simp (disch := decide) only [Ex.AllLe, τ2, τ1, setR_other, setR_same]; omega)
      (by simp (disch := decide) only [Ex.AllLe, τ2, setR_same]; omega)
      (by simp only [Ex.AllLe, Ex.eval, hev2.2.2.2.2]; exact ⟨by omega, hal2.2.2.2.2.1, by omega⟩)
      (by have hWτ : τ rW = Wexc c := hGτ rW (by decide)
          have hscr := hal2.2.2.2.2.2.2.2
          simp (disch := decide) only [τ2, τ1, setR_other] at hscr
          simp (disch := decide) only [Ex.eval, τ2, τ1, setR_other, setR_same, hev2.2.2.2.2, hWτ]; omega)
    have hcl2 := clear_spec (w := w) excW2 τ2 p
    have hclr2 : setR τ2 excW2 0 = τ1 := by
      funext r; by_cases hr : r = excW2; subst hr; simp (disch := decide) only [τ1, setR_same, setR_other, hW2τ]; simp [τ2, setR_other _ _ hr]
    rw [hclr2] at hcl2
    have hcl1 := clear_spec (w := w) excW1 τ1 p
    have hclr1 : setR τ1 excW1 0 = τ := by
      funext r; by_cases hr : r = excW1; subst hr; simp [setR_same, hW1τ]; simp [τ1, setR_other _ _ hr]
    rw [hclr1] at hcl1
    have hdg := excEmitDiagCell_spec (w := w) c B true τ p hGτ hcτ hAτ hQτ
      (by rw [hTτ]; exact ht) hUτ (fun h => absurd rfl h) hB
    have hd2 := cb_d (B := B) (c := 18000) (d := 2) (d' := 3) (by decide)
    have hlin := cb_d (B := B) (c := 1) (d := 1) (d' := 3) (by decide)
    have h1pw : 1 ≤ (B + 1) ^ 3 := one_le_pw B 3
    have hBpw : B + 1 ≤ (B + 1) ^ 3 := by simpa [cb] using hlin
    refine ((hbwa.seq (hbwb.seq (hand.seq (hcl2.seq (hcl1.seq hdg))))).mono ?_).out ?_
    · have h1v : τ1 excW1 = wa := by simp [τ1, setR_same]
      have h2v : τ2 excW2 = wb := by simp [τ2, setR_same]
      rw [h1v, h2v]; unfold cb at *; omega
    · have hWτ : τ rW = Wexc c := hGτ rW (by decide)
      simp (disch := decide) only [τ2, τ1, setR_other, setR_same, hTτ, hWτ, hev2.2.2.2.2, Ex.eval,
        excOpCellNG, hAct, ↓reduceIte, E_append, List.nil_append, wa, wb]
  have hL := excEmitCellLoop_spec (w := w) c B 250000 3 (by decide) _ _ _ (fun u => excOpCellNG c (σ excT) u (.cz a b h))
    (fun u hu => by simp [excOpCellNG, hu]) σ p hG hc hI0 hIC0 hJ0 hJC0 hU0
    (by have := hbody 0 σ hG hc ⟨hA1, hA2, hA3, hA4⟩ ⟨hQ1, hQ2, hQ3, hQ4⟩ hW1 hW2 rfl ha hb
          (by rw [hU0]; exact (excLayout_order c).2.1) (by rw [hU0]; exact (exc_cellActive_regions c).1)
          (by rw [hU0]; exact (exc_cellFlips_regions c a.val).1) (by rw [hU0]; exact (exc_cellFlips_regions c b.val).1)
          (fun h => absurd rfl h) (fun h => by omega)
        rwa [hU0] at this)
    (fun i hi => by
      let σ1 := setR (setR (setR σ excI i) excIC (Mexc c - i)) excU (1 + i)
      exact hbody 1 σ1
        (fun r hr => by
          have h1 : r ≠ excU := fun e => by subst e; revert hr; decide
          have h2 : r ≠ excIC := fun e => by subst e; revert hr; decide
          have h3 : r ≠ excI := fun e => by subst e; revert hr; decide
          simp [σ1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, hG r hr])
        (((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
        ⟨by simp (disch := decide) only [σ1, setR_other, hA1], by simp (disch := decide) only [σ1, setR_other, hA2],
         by simp (disch := decide) only [σ1, setR_other, hA3], by simp (disch := decide) only [σ1, setR_other, hA4]⟩
        ⟨by simp (disch := decide) only [σ1, setR_other, hQ1], by simp (disch := decide) only [σ1, setR_other, hQ2],
         by simp (disch := decide) only [σ1, setR_other, hQ3], by simp (disch := decide) only [σ1, setR_other, hQ4]⟩
        (by simp (disch := decide) only [σ1, setR_other, hW1])
        (by simp (disch := decide) only [σ1, setR_other, hW2])
        (by simp (disch := decide) only [σ1, setR_other])
        (by simp (disch := decide) only [σ1, setR_other, ha])
        (by simp (disch := decide) only [σ1, setR_other, hb])
        (by simp only [σ1, setR_same]; unfold CELLSexc; omega)
        (by simp only [σ1, setR_same]; exact (exc_cellActive_regions c).2.1 i hi)
        (by simp (disch := decide) only [σ1, setR_same, setR_other]; exact (exc_cellFlips_regions c a.val).2.1 i hi)
        (by simp (disch := decide) only [σ1, setR_same, setR_other]; exact (exc_cellFlips_regions c b.val).2.1 i hi)
        (fun _ => by simp (disch := decide) only [σ1, setR_other, setR_same]; exact hi)
        (fun h => by omega))
    (fun i hi j hj hij => by
      let σ2 := setR (setR (setR (setR (setR σ excI i) excIC (Mexc c - i)) excJ j) excJC (Mexc c - j))
                  excU (1 + Mexc c + i * Mexc c + j)
      have huLt : 1 + Mexc c + i * Mexc c + j < CELLSexc c := by
        have h1 : (i + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ hi
        rw [Nat.succ_mul] at h1; unfold CELLSexc; omega
      exact hbody 2 σ2
        (fun r hr => by
          have h1 : r ≠ excU := fun e => by subst e; revert hr; decide
          have h2 : r ≠ excJC := fun e => by subst e; revert hr; decide
          have h3 : r ≠ excJ := fun e => by subst e; revert hr; decide
          have h4 : r ≠ excIC := fun e => by subst e; revert hr; decide
          have h5 : r ≠ excI := fun e => by subst e; revert hr; decide
          simp [σ2, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5, hG r hr])
        (((((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
        ⟨by simp (disch := decide) only [σ2, setR_other, hA1], by simp (disch := decide) only [σ2, setR_other, hA2],
         by simp (disch := decide) only [σ2, setR_other, hA3], by simp (disch := decide) only [σ2, setR_other, hA4]⟩
        ⟨by simp (disch := decide) only [σ2, setR_other, hQ1], by simp (disch := decide) only [σ2, setR_other, hQ2],
         by simp (disch := decide) only [σ2, setR_other, hQ3], by simp (disch := decide) only [σ2, setR_other, hQ4]⟩
        (by simp (disch := decide) only [σ2, setR_other, hW1])
        (by simp (disch := decide) only [σ2, setR_other, hW2])
        (by simp (disch := decide) only [σ2, setR_other])
        (by simp (disch := decide) only [σ2, setR_other, ha])
        (by simp (disch := decide) only [σ2, setR_other, hb])
        (by simp only [σ2, setR_same]; exact huLt)
        (by simp only [σ2, setR_same]; rw [(exc_cellActive_regions c).2.2 i j hi hj]; simp [hij])
        (by simp (disch := decide) only [σ2, setR_same, setR_other]; exact (exc_cellFlips_regions c a.val).2.2 i j hi hj hij)
        (by simp (disch := decide) only [σ2, setR_same, setR_other]; exact (exc_cellFlips_regions c b.val).2.2 i j hi hj hij)
        (fun _ => by simp (disch := decide) only [σ2, setR_other, setR_same]; exact hi)
        (fun _ => by simp (disch := decide) only [σ2, setR_other, setR_same]; exact ⟨hj, hij⟩))
    hB
  exact hL.mono (cb_c (by decide))

/-- Emit `excOpStageNG c (σ excT) (.ccz a b d h1 h2)` where `σ excP2 = a.val, σ excP3 = b.val, σ excP1 = d.val`. -/
def excEmitCCZ : Stmt NR :=
  let body (m : Nat) : Stmt NR :=
    .seq (excSetFlippedWire excW1 excP2 m)
    (.seq (excSetFlippedWire excW2 excP3 m)
    (.seq (andM (.reg excW1) (.reg excW2) eExcScr)
    (.seq (clear excW2)
    (.seq (clear excW1)
    (.seq (excSetFlippedWire excW1 excP1 m)
    (.seq (andM eExcScr (.reg excW1) (.add eExcScr (.const 1)))
    (.seq (clear excW1) (excEmitDiagCell true))))))))
  excEmitCellLoop (body 0) (body 1) (body 2)

theorem excEmitCCZ_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (a b d : Fin (Mexc c)) (h1 : a ≠ d) (h2 : b ≠ d) (σ : Regs NR) (p : Nat)
    (hCtx : ExcCtx c σ) (hI0 : σ excI = 0) (hIC0 : σ excIC = 0) (hJ0 : σ excJ = 0) (hJC0 : σ excJC = 0)
    (ht : σ excT < Lexc c) (ha : σ excP2 = a.val) (hb : σ excP3 = b.val) (hd : σ excP1 = d.val)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs w excEmitCCZ σ p σ p (cb B 850000 5)
      (E (Wexc c) (excOpStageNG c (σ excT) (.ccz a b d h1 h2))) := by
  obtain ⟨hG, hc, hA1, hA2, hA3, hA4, hQ1, hQ2, hQ3, hQ4, hW1, hW2, hU0⟩ := hCtx
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hbody : ∀ (m : Nat) (τ : Regs NR),
      (∀ r : Rg, r.val ≤ 18 → τ r = EXCG c r) → Clean τ →
      (τ excA1 = 0 ∧ τ excA2 = 0 ∧ τ excA3 = 0 ∧ τ excA4 = 0) →
      (τ cwQ1 = 0 ∧ τ cwQ2 = 0 ∧ τ cwQ3 = 0 ∧ τ cwQ4 = 0) →
      τ excW1 = 0 → τ excW2 = 0 → τ excT = σ excT → τ excP2 = a.val → τ excP3 = b.val → τ excP1 = d.val →
      τ excU < CELLSexc c → cellActive c (τ excU) = true →
      cellFlips c (τ excU) a.val = (match m with | 0 => false | 1 => decide (τ excI = a.val) | _ => decide (τ excI = a.val ∨ τ excJ = a.val)) →
      cellFlips c (τ excU) b.val = (match m with | 0 => false | 1 => decide (τ excI = b.val) | _ => decide (τ excI = b.val ∨ τ excJ = b.val)) →
      cellFlips c (τ excU) d.val = (match m with | 0 => false | 1 => decide (τ excI = d.val) | _ => decide (τ excI = d.val ∨ τ excJ = d.val)) →
      (m ≠ 0 → τ excI < Mexc c) → (2 ≤ m → τ excJ < Mexc c ∧ τ excI < τ excJ) →
      Runs w (.seq (excSetFlippedWire excW1 excP2 m)
              (.seq (excSetFlippedWire excW2 excP3 m)
              (.seq (andM (.reg excW1) (.reg excW2) eExcScr)
              (.seq (clear excW2) (.seq (clear excW1)
              (.seq (excSetFlippedWire excW1 excP1 m)
              (.seq (andM eExcScr (.reg excW1) (.add eExcScr (.const 1)))
              (.seq (clear excW1) (excEmitDiagCell true)))))))))
        τ p τ p (cb B 270000 3) (E (Wexc c) (excOpCellNG c (σ excT) (τ excU) (.ccz a b d h1 h2))) := by
    intro m τ hGτ hcτ hAτ hQτ hW1τ hW2τ hTτ hP2τ hP3τ hP1τ hUτ hAct hFla hFlb hFld hIm hJm
    let wa := excBitWire c a.val (cellFlips c (τ excU) a.val)
    let wb := excBitWire c b.val (cellFlips c (τ excU) b.val)
    let wd := excBitWire c d.val (cellFlips c (τ excU) d.val)
    have hwaLt : wa < Wexc c := excBitWire_lt c a.val _
    have hwbLt : wb < Wexc c := excBitWire_lt c b.val _
    have hwdLt : wd < Wexc c := excBitWire_lt c d.val _
    have hbwa := excSetFlippedWire_spec (w := w) c B excW1 excP2 (by decide) (by decide) m τ p
      hGτ hcτ hW1τ (by rw [hP2τ]; exact a.isLt) hIm hJm hB
    have hEqa : excBitWire c (τ excP2) (excFlipFor m τ excP2) = wa := by
      dsimp only [wa, excFlipFor]; rw [hP2τ, hFla]
    rw [hEqa] at hbwa
    let τ1 := setR τ excW1 wa
    have hG1 : ∀ r : Rg, r.val ≤ 18 → τ1 r = EXCG c r := fun r hr => by
      dsimp only [τ1]; rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hGτ r hr
    have hbwb := excSetFlippedWire_spec (w := w) c B excW2 excP3 (by decide) (by decide) m τ1 p
      hG1 (hcτ.setR _ (by decide) _)
      (by simp (disch := decide) only [τ1, setR_other, hW2τ])
      (by simp (disch := decide) only [τ1, setR_other, hP3τ]; exact b.isLt)
      (fun hm => by simp (disch := decide) only [τ1, setR_other]; exact hIm hm)
      (fun hm => by simp (disch := decide) only [τ1, setR_other]; exact hJm hm) hB
    have hEqb : excBitWire c (τ1 excP3) (excFlipFor m τ1 excP3) = wb := by
      dsimp only [wb, excFlipFor]
      have hp3 : τ1 excP3 = b.val := by simp (disch := decide) only [τ1, setR_other, hP3τ]
      have hi1 : τ1 excI = τ excI := by simp (disch := decide) only [τ1, setR_other]
      have hj1 : τ1 excJ = τ excJ := by simp (disch := decide) only [τ1, setR_other]
      rw [hp3, hi1, hj1, hFlb]
    rw [hEqb] at hbwb
    let τ2 := setR τ1 excW2 wb
    have hG2 : ∀ r : Rg, r.val ≤ 18 → τ2 r = EXCG c r := fun r hr => by
      dsimp only [τ2]; rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hG1 r hr
    have hev2 := exc_cell_eval c τ2 hG2
    have hal2 := exc_cell_allLe c B τ2 hG2
      (by simp (disch := decide) only [τ2, τ1, setR_other, hTτ]; exact ht)
      (by simp (disch := decide) only [τ2, τ1, setR_other]; exact hUτ) hB
    have hPSCR : PSCRexc c = 3 + 2 * Bexc c + 2 * Cexc c := rfl
    have hW0 : τ2 rW = Wexc c := hG2 rW (by decide)
    have hand1 := andM_spec (w := w) B (.reg excW1) (.reg excW2) eExcScr
      (by decide) (by decide) (by decide) τ2 p ((hcτ.setR _ (by decide) _).setR _ (by decide) _)
      (by simp (disch := decide) only [Ex.AllLe, τ2, τ1, setR_other, setR_same]; omega)
      (by simp (disch := decide) only [Ex.AllLe, τ2, setR_same]; omega) hal2.2.2.2.2.1
      (by have hWτ : τ rW = Wexc c := hGτ rW (by decide)
          have hscr := hal2.2.2.2.2.2.2.2
          simp (disch := decide) only [τ2, τ1, setR_other] at hscr
          simp (disch := decide) only [Ex.eval, τ2, τ1, setR_other, setR_same, hev2.2.2.2.2, hWτ]; omega)
    have hcl2 := clear_spec (w := w) excW2 τ2 p
    have hclr2 : setR τ2 excW2 0 = τ1 := by
      funext r; by_cases hr : r = excW2; subst hr; simp (disch := decide) only [τ1, setR_same, setR_other, hW2τ]; simp [τ2, setR_other _ _ hr]
    rw [hclr2] at hcl2
    have hcl1 := clear_spec (w := w) excW1 τ1 p
    have hclr1 : setR τ1 excW1 0 = τ := by
      funext r; by_cases hr : r = excW1; subst hr; simp [setR_same, hW1τ]; simp [τ1, setR_other _ _ hr]
    rw [hclr1] at hcl1
    have hbwd := excSetFlippedWire_spec (w := w) c B excW1 excP1 (by decide) (by decide) m τ p
      hGτ hcτ hW1τ (by rw [hP1τ]; exact d.isLt) hIm hJm hB
    have hEqd : excBitWire c (τ excP1) (excFlipFor m τ excP1) = wd := by
      dsimp only [wd, excFlipFor]; rw [hP1τ, hFld]
    rw [hEqd] at hbwd
    let τ3 := setR τ excW1 wd
    have hG3 : ∀ r : Rg, r.val ≤ 18 → τ3 r = EXCG c r := fun r hr => by
      dsimp only [τ3]; rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hGτ r hr
    have hev3 := exc_cell_eval c τ3 hG3
    have hal3 := exc_cell_allLe c B τ3 hG3
      (by simp (disch := decide) only [τ3, setR_other, hTτ]; exact ht)
      (by simp (disch := decide) only [τ3, setR_other]; exact hUτ) hB
    have hW3 : τ3 rW = Wexc c := hG3 rW (by decide)
    have hand2 := andM_spec (w := w) B eExcScr (.reg excW1) (.add eExcScr (.const 1))
      (by decide) (by decide) (by decide) τ3 p (hcτ.setR _ (by decide) _)
      hal3.2.2.2.2.1 (by simp only [Ex.AllLe, τ3, setR_same]; omega)
      (by simp only [Ex.AllLe, Ex.eval, hev3.2.2.2.2]; exact ⟨by omega, hal3.2.2.2.2.1, by omega⟩)
      (by have hWτ : τ rW = Wexc c := hGτ rW (by decide)
          have hscr := hal3.2.2.2.2.2.2.2
          simp (disch := decide) only [τ3, setR_other] at hscr
          simp (disch := decide) only [Ex.eval, τ3, setR_other, setR_same, hev3.2.2.2.2, hWτ]; omega)
    have hcl3 := clear_spec (w := w) excW1 τ3 p
    have hclr3 : setR τ3 excW1 0 = τ := by
      funext r; by_cases hr : r = excW1; subst hr; simp [setR_same, hW1τ]; simp [τ3, setR_other _ _ hr]
    rw [hclr3] at hcl3
    have hdg := excEmitDiagCell_spec (w := w) c B true τ p hGτ hcτ hAτ hQτ
      (by rw [hTτ]; exact ht) hUτ (fun h => absurd rfl h) hB
    have hd2 := cb_d (B := B) (c := 30000) (d := 2) (d' := 3) (by decide)
    have hlin := cb_d (B := B) (c := 1) (d := 1) (d' := 3) (by decide)
    have h1pw : 1 ≤ (B + 1) ^ 3 := one_le_pw B 3
    have hBpw : B + 1 ≤ (B + 1) ^ 3 := by simpa [cb] using hlin
    refine ((hbwa.seq (hbwb.seq (hand1.seq (hcl2.seq (hcl1.seq (hbwd.seq (hand2.seq (hcl3.seq hdg)))))))).mono ?_).out ?_
    · have h1v : τ1 excW1 = wa := by simp [τ1, setR_same]
      have h2v : τ2 excW2 = wb := by simp [τ2, setR_same]
      have h3v : τ3 excW1 = wd := by simp [τ3, setR_same]
      rw [h1v, h2v, h3v]; unfold cb at *; omega
    · have hWτ : τ rW = Wexc c := hGτ rW (by decide)
      simp (disch := decide) only [τ3, τ2, τ1, setR_other, setR_same, hTτ, hWτ,
        hev2.2.2.2.2, hev3.2.2.2.2, Ex.eval, excOpCellNG, hAct, ↓reduceIte, E_append,
        List.nil_append, List.append_assoc, wa, wb, wd]
  have hL := excEmitCellLoop_spec (w := w) c B 270000 3 (by decide) _ _ _ (fun u => excOpCellNG c (σ excT) u (.ccz a b d h1 h2))
    (fun u hu => by simp [excOpCellNG, hu]) σ p hG hc hI0 hIC0 hJ0 hJC0 hU0
    (by have := hbody 0 σ hG hc ⟨hA1, hA2, hA3, hA4⟩ ⟨hQ1, hQ2, hQ3, hQ4⟩ hW1 hW2 rfl ha hb hd
          (by rw [hU0]; exact (excLayout_order c).2.1) (by rw [hU0]; exact (exc_cellActive_regions c).1)
          (by rw [hU0]; exact (exc_cellFlips_regions c a.val).1) (by rw [hU0]; exact (exc_cellFlips_regions c b.val).1)
          (by rw [hU0]; exact (exc_cellFlips_regions c d.val).1)
          (fun h => absurd rfl h) (fun h => by omega)
        rwa [hU0] at this)
    (fun i hi => by
      let σ1 := setR (setR (setR σ excI i) excIC (Mexc c - i)) excU (1 + i)
      exact hbody 1 σ1
        (fun r hr => by
          have h1 : r ≠ excU := fun e => by subst e; revert hr; decide
          have h2 : r ≠ excIC := fun e => by subst e; revert hr; decide
          have h3 : r ≠ excI := fun e => by subst e; revert hr; decide
          simp [σ1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, hG r hr])
        (((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
        ⟨by simp (disch := decide) only [σ1, setR_other, hA1], by simp (disch := decide) only [σ1, setR_other, hA2],
         by simp (disch := decide) only [σ1, setR_other, hA3], by simp (disch := decide) only [σ1, setR_other, hA4]⟩
        ⟨by simp (disch := decide) only [σ1, setR_other, hQ1], by simp (disch := decide) only [σ1, setR_other, hQ2],
         by simp (disch := decide) only [σ1, setR_other, hQ3], by simp (disch := decide) only [σ1, setR_other, hQ4]⟩
        (by simp (disch := decide) only [σ1, setR_other, hW1])
        (by simp (disch := decide) only [σ1, setR_other, hW2])
        (by simp (disch := decide) only [σ1, setR_other])
        (by simp (disch := decide) only [σ1, setR_other, ha])
        (by simp (disch := decide) only [σ1, setR_other, hb])
        (by simp (disch := decide) only [σ1, setR_other, hd])
        (by simp only [σ1, setR_same]; unfold CELLSexc; omega)
        (by simp only [σ1, setR_same]; exact (exc_cellActive_regions c).2.1 i hi)
        (by simp (disch := decide) only [σ1, setR_same, setR_other]; exact (exc_cellFlips_regions c a.val).2.1 i hi)
        (by simp (disch := decide) only [σ1, setR_same, setR_other]; exact (exc_cellFlips_regions c b.val).2.1 i hi)
        (by simp (disch := decide) only [σ1, setR_same, setR_other]; exact (exc_cellFlips_regions c d.val).2.1 i hi)
        (fun _ => by simp (disch := decide) only [σ1, setR_other, setR_same]; exact hi)
        (fun h => by omega))
    (fun i hi j hj hij => by
      let σ2 := setR (setR (setR (setR (setR σ excI i) excIC (Mexc c - i)) excJ j) excJC (Mexc c - j))
                  excU (1 + Mexc c + i * Mexc c + j)
      have huLt : 1 + Mexc c + i * Mexc c + j < CELLSexc c := by
        have h1 : (i + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ hi
        rw [Nat.succ_mul] at h1; unfold CELLSexc; omega
      exact hbody 2 σ2
        (fun r hr => by
          have h1 : r ≠ excU := fun e => by subst e; revert hr; decide
          have h2 : r ≠ excJC := fun e => by subst e; revert hr; decide
          have h3 : r ≠ excJ := fun e => by subst e; revert hr; decide
          have h4 : r ≠ excIC := fun e => by subst e; revert hr; decide
          have h5 : r ≠ excI := fun e => by subst e; revert hr; decide
          simp [σ2, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5, hG r hr])
        (((((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
        ⟨by simp (disch := decide) only [σ2, setR_other, hA1], by simp (disch := decide) only [σ2, setR_other, hA2],
         by simp (disch := decide) only [σ2, setR_other, hA3], by simp (disch := decide) only [σ2, setR_other, hA4]⟩
        ⟨by simp (disch := decide) only [σ2, setR_other, hQ1], by simp (disch := decide) only [σ2, setR_other, hQ2],
         by simp (disch := decide) only [σ2, setR_other, hQ3], by simp (disch := decide) only [σ2, setR_other, hQ4]⟩
        (by simp (disch := decide) only [σ2, setR_other, hW1])
        (by simp (disch := decide) only [σ2, setR_other, hW2])
        (by simp (disch := decide) only [σ2, setR_other])
        (by simp (disch := decide) only [σ2, setR_other, ha])
        (by simp (disch := decide) only [σ2, setR_other, hb])
        (by simp (disch := decide) only [σ2, setR_other, hd])
        (by simp only [σ2, setR_same]; exact huLt)
        (by simp only [σ2, setR_same]; rw [(exc_cellActive_regions c).2.2 i j hi hj]; simp [hij])
        (by simp (disch := decide) only [σ2, setR_same, setR_other]; exact (exc_cellFlips_regions c a.val).2.2 i j hi hj hij)
        (by simp (disch := decide) only [σ2, setR_same, setR_other]; exact (exc_cellFlips_regions c b.val).2.2 i j hi hj hij)
        (by simp (disch := decide) only [σ2, setR_same, setR_other]; exact (exc_cellFlips_regions c d.val).2.2 i j hi hj hij)
        (fun _ => by simp (disch := decide) only [σ2, setR_other, setR_same]; exact hi)
        (fun _ => by simp (disch := decide) only [σ2, setR_other, setR_same]; exact ⟨hj, hij⟩))
    hB
  exact hL.mono (cb_c (by decide))


/-- Set `dst` (starting at 0) to `if σ rK = σ excP1 then σ excP2 else if σ rK = σ excP2 then σ excP1 else σ rK`. -/
def excSetSwapped (dst rK : Rg) : Stmt NR :=
  ifE (.add (.sub (.reg rK) (.reg excP1)) (.sub (.reg excP1) (.reg rK)))
    (setE dst (.reg excP2))
    (ifE (.add (.sub (.reg rK) (.reg excP2)) (.sub (.reg excP2) (.reg rK)))
      (setE dst (.reg excP1))
      (setE dst (.reg rK)))

private theorem excSetSwapped_spec {w : List OutSym} (B : Nat) (dst rK : Rg)
    (hds : dst ∉ scratch) (hKs : rK ∉ scratch) (σ : Regs NR) (p : Nat)
    (hc : Clean σ) (hzd : σ dst = 0)
    (hK : σ rK ≤ B) (hP1 : σ excP1 ≤ B) (hP2 : σ excP2 ≤ B) :
    let sw := if σ rK = σ excP1 then σ excP2 else if σ rK = σ excP2 then σ excP1 else σ rK
    Runs w (excSetSwapped dst rK) σ p (setR σ dst sw) p (cb B 3000 2) [] := by
  have hGood : ∀ r : Rg, r ∉ scratch → Good (.reg r) := fun r hr =>
    ⟨fun u hu => by simp [Ex.regs] at hu; subst hu; exact hr, by simp [Ex.need]⟩
  have hEqHr : ∀ rQ : Rg, rQ ∉ scratch →
      ∀ r ∈ (Ex.add (.sub (.reg rK) (.reg rQ)) (.sub (.reg rQ) (.reg rK))).regs, r ∉ rCF :: tmps := by
    intro rQ hQs r hr hm
    simp only [Ex.regs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hns : r ∉ scratch := by rcases hr with (rfl | rfl) | (rfl | rfl) <;> assumption
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hns exc_rCF_mem_scratch
    · exact hns (exc_tmps_sub_scratch r hm')
  have hlin : 6 * B + 6 ≤ cb B 12 2 := by
    have h1 := cb_lin (B := B) 6 6 (Nat.le_refl B)
    have h2 := cb_d (B := B) (c := 12) (d := 1) (d' := 2) (by decide)
    unfold cb at *; omega
  let e1 : Ex NR := .add (.sub (.reg rK) (.reg excP1)) (.sub (.reg excP1) (.reg rK))
  let e2 : Ex NR := .add (.sub (.reg rK) (.reg excP2)) (.sub (.reg excP2) (.reg rK))
  unfold excSetSwapped
  have hIf := ifE_spec (w := w) B e1 (setE dst (.reg excP2))
    (ifE e2 (setE dst (.reg excP1)) (setE dst (.reg rK))) σ
    (setR σ dst (if σ rK = σ excP1 then σ excP2 else if σ rK = σ excP2 then σ excP1 else σ rK)) p p
    (cb B 2000 2) []
    (hc rCF exc_rCF_mem_scratch) (fun t ht => hc t (exc_tmps_sub_scratch t ht))
    (hEqHr excP1 (by decide)) (by simp [e1, Ex.need])
    (by simp only [e1, Ex.AllLe, Ex.eval]; omega)
    (fun hz => by
      have heq : σ rK = σ excP1 := by simp only [e1, Ex.eval] at hz; omega
      rw [show (if σ rK = σ excP1 then σ excP2 else if σ rK = σ excP2 then σ excP1 else σ rK) = σ excP2 by simp [heq]]
      exact (setE_to (w := w) B dst hds (.reg excP2) (by decide) σ p hc (by simp [Ex.AllLe]; omega) hzd (σ excP2) rfl (by decide)).mono (cb_c (c' := 2000) (by decide)))
    (fun hnz => by
      have hne1 : σ rK ≠ σ excP1 := by simp only [e1, Ex.eval] at hnz; omega
      have hIf2 := ifE_spec (w := w) B e2 (setE dst (.reg excP1)) (setE dst (.reg rK)) σ
        (setR σ dst (if σ rK = σ excP1 then σ excP2 else if σ rK = σ excP2 then σ excP1 else σ rK)) p p
        (cb B 1000 2) []
        (hc rCF exc_rCF_mem_scratch) (fun t ht => hc t (exc_tmps_sub_scratch t ht))
        (hEqHr excP2 (by decide)) (by simp [e2, Ex.need])
        (by simp only [e2, Ex.AllLe, Ex.eval]; omega)
        (fun hz2 => by
          have heq2 : σ rK = σ excP2 := by simp only [e2, Ex.eval] at hz2; omega
          rw [show (if σ rK = σ excP1 then σ excP2 else if σ rK = σ excP2 then σ excP1 else σ rK) = σ excP1 by split <;> omega]
          exact (setE_to (w := w) B dst hds (.reg excP1) (by decide) σ p hc (by simp [Ex.AllLe]; omega) hzd (σ excP1) rfl (by decide)).mono (cb_c (c' := 1000) (by decide)))
        (fun hnz2 => by
          have hne2 : σ rK ≠ σ excP2 := by simp only [e2, Ex.eval] at hnz2; omega
          rw [show (if σ rK = σ excP1 then σ excP2 else if σ rK = σ excP2 then σ excP1 else σ rK) = σ rK by simp [hne1, hne2]]
          exact (setE_to (w := w) B dst hds (.reg rK) (hGood rK hKs) σ p hc (by simp [Ex.AllLe]; omega) hzd (σ rK) rfl (by simp [Ex.cc, Ex.dd])).mono (cb_c (c' := 1000) (by decide)))
      have hcc2 : cb B e2.cc e2.dd ≤ cb B 400 2 := by
        have : e2.cc ≤ 400 ∧ e2.dd ≤ 2 := by simp [e2, Ex.cc, Ex.dd]
        exact Nat.le_trans (cb_c this.1) (cb_d this.2)
      exact hIf2.mono (by unfold cb at *; omega))
  have hcc1 : cb B e1.cc e1.dd ≤ cb B 400 2 := by
    have : e1.cc ≤ 400 ∧ e1.dd ≤ 2 := by simp [e1, Ex.cc, Ex.dd]
    exact Nat.le_trans (cb_c this.1) (cb_d this.2)
  exact hIf.mono (by unfold cb at *; omega)

/-- Emit `excOpStageNG c (σ excT) (.swap a b h)` where `σ excP1 = a.val, σ excP2 = b.val`. -/
def excEmitSwap : Stmt NR :=
  excEmitCellLoop
    (excEmitCopyRegEx eExcSrcTab eExcDst)
    (.seq (excSetSwapped excW1 excI)
    (.seq (excEmitCopyRegEx (.add eExcSrcTab (.mul (.add (.const 1) (.reg excW1)) (.reg cwB))) eExcDst)
          (clear excW1)))
    (.seq (excSetSwapped excW1 excI)
    (.seq (excSetSwapped excW2 excJ)
    (.seq (ifE (.sub (.reg excW2) (.reg excW1))
            (ifE (.sub (.reg excW1) (.reg excW2))
              (excEmitCopyRegEx (.const 0) eExcDst)
              (.seq (setE excA4 (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excW2) (.reg rM))) (.reg excW1)))
              (.seq (excEmitCopyRegEx (.add eExcSrcTab (.mul (.reg excA4) (.reg cwB))) eExcDst)
                    (clear excA4))))
            (.seq (setE excA4 (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excW1) (.reg rM))) (.reg excW2)))
            (.seq (excEmitCopyRegEx (.add eExcSrcTab (.mul (.reg excA4) (.reg cwB))) eExcDst)
                  (clear excA4))))
    (.seq (clear excW2) (clear excW1)))))

theorem excEmitSwap_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (a b : Fin (Mexc c)) (h : a ≠ b) (σ : Regs NR) (p : Nat)
    (hCtx : ExcCtx c σ) (hI0 : σ excI = 0) (hIC0 : σ excIC = 0) (hJ0 : σ excJ = 0) (hJC0 : σ excJC = 0)
    (ht : σ excT < Lexc c) (ha : σ excP1 = a.val) (hb : σ excP2 = b.val)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs w excEmitSwap σ p σ p (cb B 120000 5)
      (E (Wexc c) (excOpStageNG c (σ excT) (.swap a b h))) := by
  obtain ⟨hG, hc, hA1, hA2, hA3, hA4, hQ1, hQ2, hQ3, hQ4, hW1, hW2, hU0⟩ := hCtx
  have hbd := exc_layout_bounds c
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hB0 : σ cwB = Bexc c := hG cwB (by decide)
  have hW0 : σ rW = Wexc c := hG rW (by decide)
  have hM0 : σ rM = Mexc c := hG rM (by decide)
  have hd2_3000 := cb_d (B := B) (c := 3000) (d := 2) (d' := 3) (by decide)
  have hd2_620 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
  have hd2_50 := cb_d (B := B) (c := 50) (d := 2) (d' := 3) (by decide)
  have hlin := cb_d (B := B) (c := 1) (d := 1) (d' := 3) (by decide)
  have h1pw : 1 ≤ (B + 1) ^ 3 := one_le_pw B 3
  have hBpw : B + 1 ≤ (B + 1) ^ 3 := by simpa [cb] using hlin
  have hCopyTab : ∀ (τ : Regs NR) (u' : Nat),
      (∀ r : Rg, r.val ≤ 18 → τ r = EXCG c r) → Clean τ →
      τ excA1 = 0 → τ excA2 = 0 → τ excA4 = 0 → τ cwQ2 = 0 → τ cwQ3 = 0 →
      τ excT = σ excT → τ excU < CELLSexc c → u' < CELLSexc c →
      ∀ (eU' : Ex NR), Good eU' → eU'.cc + 100 ≤ 600 → eU'.dd ≤ 2 →
        eU'.eval τ = u' → eU'.AllLe τ B →
        Runs w (.seq (setE excA4 eU')
                (.seq (excEmitCopyRegEx (.add eExcSrcTab (.mul (.reg excA4) (.reg cwB))) eExcDst) (clear excA4)))
          τ p τ p (cb B 13000 3)
          (E (Wexc c) (CutwidthUniform.copyRegG (Bexc c) (excTabBase c (σ excT) + u' * Bexc c)
            (excTabBase c (σ excT + 1) + τ excU * Bexc c))) := by
    intro τ u' hGτ hcτ hA1τ hA2τ hA4τ hQ2τ hQ3τ hTτ hUτ hu' eU' hgU hccU hddU hevU halU
    have hs := setE_to (w := w) B excA4 (by decide) eU' hgU τ p hcτ halU hA4τ u' hevU (by omega)
    let τ1 := setR τ excA4 u'
    have hG1 : ∀ r : Rg, r.val ≤ 18 → τ1 r = EXCG c r := fun r hr => by
      dsimp only [τ1]; rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hGτ r hr
    have hev1 := exc_cell_eval c τ1 hG1
    have hal1 := exc_cell_allLe c B τ1 hG1 (by simp (disch := decide) only [τ1, setR_other, hTτ]; exact ht)
      (by simp (disch := decide) only [τ1, setR_other]; exact hUτ) hB
    have hu'B : (u' + 1) * Bexc c ≤ TBYTESexc c := by unfold TBYTESexc; exact Nat.mul_le_mul_right _ (by omega)
    have hSrcLe : excTabBase c (σ excT) + u' * Bexc c + Bexc c ≤ Wexc c := by
      have htS : σ excT * STEPSTRIDEexc c ≤ Lexc c * STEPSTRIDEexc c := Nat.mul_le_mul_right _ (by omega)
      have hACC : SIMBASEexc c + Lexc c * STEPSTRIDEexc c + TBYTESexc c = ACCBASEexc c := rfl
      unfold excTabBase; rw [Nat.succ_mul] at hu'B; omega
    have hB1 : τ1 cwB = Bexc c := hG1 cwB (by decide)
    have hW1' : τ1 rW = Wexc c := hG1 rW (by decide)
    have hcp := excEmitCopyRegEx_spec (w := w) B (.add eExcSrcTab (.mul (.reg excA4) (.reg cwB))) eExcDst
      (by decide) (by decide) (by decide) (by decide) (by decide) τ1 p (hcτ.setR _ (by decide) _)
      (by simp (disch := decide) only [τ1, setR_other, hA1τ])
      (by simp (disch := decide) only [τ1, setR_other, hA2τ])
      (by simp (disch := decide) only [τ1, setR_other, hQ2τ])
      (by simp (disch := decide) only [τ1, setR_other, hQ3τ])
      (by rw [hB1]; omega)
      (by have hBτ : τ cwB = Bexc c := hGτ cwB (by decide)
          simp (disch := decide) only [Ex.AllLe, Ex.eval, hev1.1, τ1, setR_same, setR_other, hBτ, hTτ]
          exact ⟨by omega, hal1.1, by omega, by omega, by omega⟩)
      hal1.2.2.2.1
      (by have hBτ : τ cwB = Bexc c := hGτ cwB (by decide)
          have hWτ : τ rW = Wexc c := hGτ rW (by decide)
          simp (disch := decide) only [Ex.eval, hev1.1, hev1.2.2.2.1, τ1, setR_same, setR_other, hBτ, hWτ, hTτ]
          have := hal1.2.2.2.2.2.2.1
          simp (disch := decide) only [τ1, setR_other, hTτ] at this; omega)
    have hcl := clear_spec (w := w) excA4 τ1 p
    have hclr : setR τ1 excA4 0 = τ := by
      funext r; by_cases hr : r = excA4; subst hr; simp [setR_same, hA4τ]; simp [τ1, setR_other _ _ hr]
    rw [hclr] at hcl
    refine ((hs.seq (hcp.seq hcl)).mono ?_).out ?_
    · have : τ1 excA4 = u' := by simp [τ1, setR_same]
      rw [this]; unfold cb at *; omega
    · have hBτ : τ cwB = Bexc c := hGτ cwB (by decide)
      have hWτ : τ rW = Wexc c := hGτ rW (by decide)
      simp (disch := decide) only [Ex.eval, hev1.1, hev1.2.2.2.1, τ1, setR_same, setR_other, hBτ, hWτ, hTτ,
        List.nil_append, List.append_nil]
  have hL := excEmitCellLoop_spec (w := w) c B 30000 3 (by decide) _ _ _ (fun u => excOpCellNG c (σ excT) u (.swap a b h))
    (fun u hu => by simp [excOpCellNG, hu]) σ p hG hc hI0 hIC0 hJ0 hJC0 hU0
    (by -- Region 0: u = 0
      have hev := exc_cell_eval c σ hG
      have hal := exc_cell_allLe c B σ hG ht (by rw [hU0]; exact (excLayout_order c).2.1) hB
      have hcp := excEmitCopyRegEx_spec (w := w) B eExcSrcTab eExcDst
        (by decide) (by decide) (by decide) (by decide) (by decide) σ p hc hA1 hA2 hQ2 hQ3
        (by rw [hB0]; omega) hal.1 hal.2.2.2.1
        (by simp only [hev.1, hev.2.2.2.1, hB0, hW0, hU0, Nat.zero_mul, Nat.add_zero] at hal ⊢; omega)
      refine (hcp.mono (by unfold cb; omega)).out ?_
      simp only [hev.1, hev.2.2.2.1, hB0, hW0, hU0, excOpCellNG, (exc_cellActive_regions c).1,
        ↓reduceIte, swapSrcReg])
    (fun i hi => by -- Region 1: u = 1 + i
      let σ1 := setR (setR (setR σ excI i) excIC (Mexc c - i)) excU (1 + i)
      have hc1 : Clean σ1 := ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hG1 : ∀ r : Rg, r.val ≤ 18 → σ1 r = EXCG c r := fun r hr => by
        have h1 : r ≠ excU := fun e => by subst e; revert hr; decide
        have h2 : r ≠ excIC := fun e => by subst e; revert hr; decide
        have h3 : r ≠ excI := fun e => by subst e; revert hr; decide
        simp [σ1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, hG r hr]
      have hsw := excSetSwapped_spec (w := w) B excW1 excI (by decide) (by decide) σ1 p hc1
        (by simp (disch := decide) only [σ1, setR_other, hW1])
        (by simp (disch := decide) only [σ1, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [σ1, setR_other, ha]; exact Nat.le_trans (Nat.le_of_lt a.isLt) (by omega))
        (by simp (disch := decide) only [σ1, setR_other, hb]; exact Nat.le_trans (Nat.le_of_lt b.isLt) (by omega))
      let si := if i = a.val then b.val else if i = b.val then a.val else i
      have hsiLt : si < Mexc c := by dsimp only [si]; split; exact b.isLt; split; exact a.isLt; exact hi
      have hswEq : (if σ1 excI = σ1 excP1 then σ1 excP2 else if σ1 excI = σ1 excP2 then σ1 excP1 else σ1 excI) = si := by
        simp (disch := decide) only [σ1, setR_other, setR_same, ha, hb, si]
      change Runs w _ _ _ (setR σ1 excW1 _) _ _ _ at hsw; rw [hswEq] at hsw
      let σ1' := setR σ1 excW1 si
      have hG1' : ∀ r : Rg, r.val ≤ 18 → σ1' r = EXCG c r := fun r hr => by
        dsimp only [σ1']; rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hG1 r hr
      have hev1' := exc_cell_eval c σ1' hG1'
      have hal1' := exc_cell_allLe c B σ1' hG1'
        (by simp (disch := decide) only [σ1', σ1, setR_other]; exact ht)
        (by simp (disch := decide) only [σ1', σ1, setR_other, setR_same]; unfold CELLSexc; omega) hB
      have hB1' : σ1' cwB = Bexc c := hG1' cwB (by decide)
      have hW1' : σ1' rW = Wexc c := hG1' rW (by decide)
      have hSrcLe : excTabBase c (σ excT) + (1 + si) * Bexc c + Bexc c ≤ Wexc c := by
        have htS : σ excT * STEPSTRIDEexc c ≤ Lexc c * STEPSTRIDEexc c := Nat.mul_le_mul_right _ (by omega)
        have huB : (1 + si + 1) * Bexc c ≤ TBYTESexc c := by
          unfold TBYTESexc CELLSexc; exact Nat.mul_le_mul_right _ (by omega)
        have hACC : SIMBASEexc c + Lexc c * STEPSTRIDEexc c + TBYTESexc c = ACCBASEexc c := rfl
        unfold excTabBase; rw [Nat.succ_mul] at huB; omega
      have hcp := excEmitCopyRegEx_spec (w := w) B
        (.add eExcSrcTab (.mul (.add (.const 1) (.reg excW1)) (.reg cwB))) eExcDst
        (by decide) (by decide) (by decide) (by decide) (by decide) σ1' p (hc1.setR _ (by decide) _)
        (by simp (disch := decide) only [σ1', σ1, setR_other, hA1])
        (by simp (disch := decide) only [σ1', σ1, setR_other, hA2])
        (by simp (disch := decide) only [σ1', σ1, setR_other, hQ2])
        (by simp (disch := decide) only [σ1', σ1, setR_other, hQ3])
        (by rw [hB1']; omega)
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, hev1'.1, σ1', σ1, setR_same, setR_other, hB0]
            exact ⟨by omega, hal1'.1, by omega, ⟨by omega, by omega, by omega⟩, by omega⟩)
        hal1'.2.2.2.1
        (by simp (disch := decide) only [Ex.eval, hev1'.1, hev1'.2.2.2.1, σ1', σ1, setR_same, setR_other, hB0, hW0]
            have := hal1'.2.2.2.2.2.2.1
            simp (disch := decide) only [σ1', σ1, setR_other, setR_same] at this; omega)
      have hcl := clear_spec (w := w) excW1 σ1' p
      have hclr : setR σ1' excW1 0 = σ1 := by
        funext r; by_cases hr : r = excW1; subst hr; simp (disch := decide) only [σ1, setR_same, setR_other, hW1]; simp [σ1', setR_other _ _ hr]
      rw [hclr] at hcl
      refine ((hsw.seq (hcp.seq hcl)).mono ?_).out ?_
      · have : σ1' excW1 = si := by simp [σ1', setR_same]
        rw [this]; unfold cb at *; omega
      · simp (disch := decide) only [Ex.eval, hev1'.1, hev1'.2.2.2.1, σ1', σ1, setR_same, setR_other, hB0, hW0,
          excOpCellNG, (exc_cellActive_regions c).2.1 i hi, ↓reduceIte, swapSrcReg,
          show 1 + i ≠ 0 by omega, show 1 + i ≤ Mexc c by omega, Nat.add_sub_cancel_left,
          List.nil_append, List.append_nil, si])
    (fun i hi j hj hij => by -- Region 2: u = 1 + M + i * M + j, i < j
      let u := 1 + Mexc c + i * Mexc c + j
      have huLt : u < CELLSexc c := by
        have h1 : (i + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ hi
        rw [Nat.succ_mul] at h1; unfold CELLSexc; omega
      let σ2 := setR (setR (setR (setR (setR σ excI i) excIC (Mexc c - i)) excJ j) excJC (Mexc c - j)) excU u
      have hc2 : Clean σ2 := ((((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hG2 : ∀ r : Rg, r.val ≤ 18 → σ2 r = EXCG c r := fun r hr => by
        have h1 : r ≠ excU := fun e => by subst e; revert hr; decide
        have h2 : r ≠ excJC := fun e => by subst e; revert hr; decide
        have h3 : r ≠ excJ := fun e => by subst e; revert hr; decide
        have h4 : r ≠ excIC := fun e => by subst e; revert hr; decide
        have h5 : r ≠ excI := fun e => by subst e; revert hr; decide
        simp [σ2, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5, hG r hr]
      let si := if i = a.val then b.val else if i = b.val then a.val else i
      let sj := if j = a.val then b.val else if j = b.val then a.val else j
      have hsiLt : si < Mexc c := by dsimp only [si]; split; exact b.isLt; split; exact a.isLt; exact hi
      have hsjLt : sj < Mexc c := by dsimp only [sj]; split; exact b.isLt; split; exact a.isLt; exact hj
      have hsw1 := excSetSwapped_spec (w := w) B excW1 excI (by decide) (by decide) σ2 p hc2
        (by simp (disch := decide) only [σ2, setR_other, hW1])
        (by simp (disch := decide) only [σ2, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [σ2, setR_other, ha]; exact Nat.le_trans (Nat.le_of_lt a.isLt) (by omega))
        (by simp (disch := decide) only [σ2, setR_other, hb]; exact Nat.le_trans (Nat.le_of_lt b.isLt) (by omega))
      change Runs w _ _ _ (setR σ2 excW1 _) _ _ _ at hsw1
      rw [show (if σ2 excI = σ2 excP1 then σ2 excP2 else if σ2 excI = σ2 excP2 then σ2 excP1 else σ2 excI) = si by
        simp (disch := decide) only [σ2, setR_other, setR_same, ha, hb, si]] at hsw1
      let σ2a := setR σ2 excW1 si
      have hsw2 := excSetSwapped_spec (w := w) B excW2 excJ (by decide) (by decide) σ2a p (hc2.setR _ (by decide) _)
        (by simp (disch := decide) only [σ2a, σ2, setR_other, hW2])
        (by simp (disch := decide) only [σ2a, σ2, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [σ2a, σ2, setR_other, ha]; exact Nat.le_trans (Nat.le_of_lt a.isLt) (by omega))
        (by simp (disch := decide) only [σ2a, σ2, setR_other, hb]; exact Nat.le_trans (Nat.le_of_lt b.isLt) (by omega))
      change Runs w _ _ _ (setR σ2a excW2 _) _ _ _ at hsw2
      rw [show (if σ2a excJ = σ2a excP1 then σ2a excP2 else if σ2a excJ = σ2a excP2 then σ2a excP1 else σ2a excJ) = sj by
        simp (disch := decide) only [σ2a, σ2, setR_other, setR_same, ha, hb, sj]] at hsw2
      let σ2b := setR σ2a excW2 sj
      have hc2b : Clean σ2b := (hc2.setR _ (by decide) _).setR _ (by decide) _
      have hG2b : ∀ r : Rg, r.val ≤ 18 → σ2b r = EXCG c r := fun r hr => by
        dsimp only [σ2b, σ2a]
        rw [setR_other _ _ (fun e => by subst e; revert hr; decide),
            setR_other _ _ (fun e => by subst e; revert hr; decide)]
        exact hG2 r hr
      have hSwapReg : swapSrcReg c (excTabBase c (σ excT)) u a.val b.val =
          if si < sj then excTabBase c (σ excT) + (1 + Mexc c + si * Mexc c + sj) * Bexc c
          else if sj < si then excTabBase c (σ excT) + (1 + Mexc c + sj * Mexc c + si) * Bexc c
          else 0 := by
        unfold swapSrcReg
        have h2 : ¬ (u ≤ Mexc c) := by omega
        have hsub : u - 1 - Mexc c = j + i * Mexc c := by omega
        have hdiv : (j + i * Mexc c) / Mexc c = i := by
          rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
        have hmod : (j + i * Mexc c) % Mexc c = j := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
        simp [show u ≠ 0 by omega, h2, hsub, hdiv, hmod, hij, si, sj]
      have hIf := ifE_spec (w := w) B (.sub (.reg excW2) (.reg excW1)) _ _ σ2b σ2b p p
        (cb B 16000 3) (E (Wexc c) (CutwidthUniform.copyRegG (Bexc c) (swapSrcReg c (excTabBase c (σ excT)) u a.val b.val)
          (excTabBase c (σ excT + 1) + u * Bexc c)))
        (hc2b rCF exc_rCF_mem_scratch) (fun t ht => hc2b t (exc_tmps_sub_scratch t ht))
        (by decide) (by decide)
        (by simp (disch := decide) only [Ex.AllLe, σ2b, σ2a, setR_other, setR_same]; omega)
        (fun hz => by
          have hle : sj ≤ si := by simp (disch := decide) only [Ex.eval, σ2b, σ2a, setR_other, setR_same] at hz; omega
          have hIf2 := ifE_spec (w := w) B (.sub (.reg excW1) (.reg excW2)) _ _ σ2b σ2b p p
            (cb B 14000 3) (E (Wexc c) (CutwidthUniform.copyRegG (Bexc c) (swapSrcReg c (excTabBase c (σ excT)) u a.val b.val)
              (excTabBase c (σ excT + 1) + u * Bexc c)))
            (hc2b rCF exc_rCF_mem_scratch) (fun t ht => hc2b t (exc_tmps_sub_scratch t ht))
            (by decide) (by decide)
            (by simp (disch := decide) only [Ex.AllLe, σ2b, σ2a, setR_other, setR_same]; omega)
            (fun hz2 => by
              have hle2 : si ≤ sj := by simp (disch := decide) only [Ex.eval, σ2b, σ2a, setR_other, setR_same] at hz2; omega
              have hev2b := exc_cell_eval c σ2b hG2b
              have hal2b := exc_cell_allLe c B σ2b hG2b
                (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other]; exact ht)
                (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, setR_same]; exact huLt) hB
              have hB2b : σ2b cwB = Bexc c := hG2b cwB (by decide)
              have hW2b : σ2b rW = Wexc c := hG2b rW (by decide)
              have hcp := excEmitCopyRegEx_spec (w := w) B (.const 0) eExcDst
                (by decide) (by decide) (by decide) (by decide) (by decide) σ2b p hc2b
                (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, hA1])
                (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, hA2])
                (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, hQ2])
                (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, hQ3])
                (by rw [hB2b]; omega) (by simp [Ex.AllLe]) hal2b.2.2.2.1
                (by simp (disch := decide) only [Ex.eval, hev2b.2.2.2.1, σ2b, σ2a, σ2, setR_other, setR_same, hB0, hW0]
                    have := hal2b.2.2.2.2.2.2.1
                    simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, setR_same] at this; omega)
              refine (hcp.mono (by unfold cb; omega)).out ?_
              rw [hSwapReg]; simp (disch := decide) only [show ¬ si < sj by omega, show ¬ sj < si by omega,
                ↓reduceIte, Ex.eval, hev2b.2.2.2.1, σ2b, σ2a, σ2, setR_other, setR_same, hB0, hW0])
            (fun hnz2 => by
              have hsji : sj < si := by simp (disch := decide) only [Ex.eval, σ2b, σ2a, setR_other, setR_same] at hnz2; omega
              have hu'Lt : 1 + Mexc c + sj * Mexc c + si < CELLSexc c := by
                have h1 : (sj + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ hsjLt
                rw [Nat.succ_mul] at h1; unfold CELLSexc; omega
              have hcp := hCopyTab σ2b (1 + Mexc c + sj * Mexc c + si) hG2b hc2b
                (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, hA1])
                (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, hA2])
                (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, hA4])
                (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, hQ2])
                (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, hQ3])
                (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other])
                (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, setR_same]; exact huLt) hu'Lt
                (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excW2) (.reg rM))) (.reg excW1))
                (by decide) (by decide) (by decide)
                (by simp (disch := decide) only [Ex.eval, σ2b, σ2a, σ2, setR_other, setR_same, hM0])
                (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ2b, σ2a, σ2, setR_other, setR_same, hM0]; omega)
              refine (hcp.mono (by unfold cb; omega)).out ?_
              rw [hSwapReg]; simp (disch := decide) only [show ¬ si < sj by omega, hsji, ↓reduceIte,
                σ2b, σ2a, σ2, setR_other, setR_same])
          have hcc2 : cb B (Ex.sub (.reg excW1) (.reg excW2)).cc (Ex.sub (.reg excW1) (.reg excW2)).dd ≤ cb B 50 3 := by
            have : (Ex.sub (.reg excW1) (.reg excW2) : Ex NR).cc ≤ 50 ∧ (Ex.sub (.reg excW1) (.reg excW2) : Ex NR).dd ≤ 3 := by decide
            exact Nat.le_trans (cb_c this.1) (cb_d this.2)
          exact hIf2.mono (by unfold cb at *; omega))
        (fun hnz => by
          have hsij : si < sj := by simp (disch := decide) only [Ex.eval, σ2b, σ2a, setR_other, setR_same] at hnz; omega
          have hu'Lt : 1 + Mexc c + si * Mexc c + sj < CELLSexc c := by
            have h1 : (si + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ hsiLt
            rw [Nat.succ_mul] at h1; unfold CELLSexc; omega
          have hcp := hCopyTab σ2b (1 + Mexc c + si * Mexc c + sj) hG2b hc2b
            (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, hA1])
            (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, hA2])
            (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, hA4])
            (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, hQ2])
            (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, hQ3])
            (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other])
            (by simp (disch := decide) only [σ2b, σ2a, σ2, setR_other, setR_same]; exact huLt) hu'Lt
            (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excW1) (.reg rM))) (.reg excW2))
            (by decide) (by decide) (by decide)
            (by simp (disch := decide) only [Ex.eval, σ2b, σ2a, σ2, setR_other, setR_same, hM0])
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ2b, σ2a, σ2, setR_other, setR_same, hM0]; omega)
          refine (hcp.mono (by unfold cb; omega)).out ?_
          rw [hSwapReg]; simp (disch := decide) only [hsij, ↓reduceIte, σ2b, σ2a, σ2, setR_other, setR_same])
      have hcl2 := clear_spec (w := w) excW2 σ2b p
      have hclr2 : setR σ2b excW2 0 = σ2a := by
        funext r; by_cases hr : r = excW2; subst hr; simp (disch := decide) only [σ2a, σ2, setR_same, setR_other, hW2]; simp [σ2b, setR_other _ _ hr]
      rw [hclr2] at hcl2
      have hcl1 := clear_spec (w := w) excW1 σ2a p
      have hclr1 : setR σ2a excW1 0 = σ2 := by
        funext r; by_cases hr : r = excW1; subst hr; simp (disch := decide) only [σ2, setR_same, setR_other, hW1]; simp [σ2a, setR_other _ _ hr]
      rw [hclr1] at hcl1
      have hcc1 : cb B (Ex.sub (.reg excW2) (.reg excW1)).cc (Ex.sub (.reg excW2) (.reg excW1)).dd ≤ cb B 50 3 := by
        have : (Ex.sub (.reg excW2) (.reg excW1) : Ex NR).cc ≤ 50 ∧ (Ex.sub (.reg excW2) (.reg excW1) : Ex NR).dd ≤ 3 := by decide
        exact Nat.le_trans (cb_c this.1) (cb_d this.2)
      refine ((hsw1.seq (hsw2.seq (hIf.seq (hcl2.seq hcl1)))).mono ?_).out ?_
      · have h1v : σ2a excW1 = si := by simp [σ2a, setR_same]
        have h2v : σ2b excW2 = sj := by simp [σ2b, setR_same]
        rw [h1v, h2v]; unfold cb at *; omega
      · simp (disch := decide) only [excOpCellNG, (exc_cellActive_regions c).2.2 i j hi hj, hij, decide_true,
          ↓reduceIte, List.nil_append, List.append_nil, u])
    hB
  exact hL.mono (cb_c (by decide))


/-- Emit the Hadamard butterfly cell given `σ excW1 = wq` and `σ excW2 = partner`. -/
def excEmitHCell : Stmt NR :=
  let eNotCond : Ex NR := .add eExcScr (.const 2)
  let eValSum  : Ex NR := .add eExcScr (.const 3)
  let eValDiff : Ex NR := .add eValSum (.reg cwB)
  let eCar0    : Ex NR := .add eValSum (.mul (.const 2) (.reg cwB))
  let eCar1    : Ex NR := .add eCar0 (.reg cwC)
  .seq (notM eNotCond)
  (.seq (copyM (.reg excW1) eNotCond)
  (.seq (excEmitAddSubEx false eExcSrc (.reg excW2) eValSum eCar0)
  (.seq (excEmitAddSubEx true (.reg excW2) eExcSrc eValDiff eCar1)
        (excEmitMuxRegEx (.reg excW1) eNotCond eValDiff eValSum eExcDst))))

private theorem excEmitHCell_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat)
    (hG : ∀ r : Rg, r.val ≤ 18 → σ r = EXCG c r) (hc : Clean σ)
    (hzA : σ excA1 = 0 ∧ σ excA2 = 0 ∧ σ excA3 = 0 ∧ σ excA4 = 0)
    (hzQ : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0)
    (ht : σ excT < Lexc c) (hu : σ excU < CELLSexc c)
    (hw1 : σ excW1 < Wexc c) (hw2 : σ excW2 + Bexc c ≤ Wexc c)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let src := excTabBase c (σ excT) + σ excU * Bexc c
    let dst := excTabBase c (σ excT + 1) + σ excU * Bexc c
    let scr := excStepScr c (σ excT) + σ excU * PSCRexc c
    let notCond := scr + 2
    let valSum  := scr + 3
    let valDiff := scr + 3 + Bexc c
    let car0    := scr + 3 + 2 * Bexc c
    let car1    := scr + 3 + 2 * Bexc c + Cexc c
    Runs w excEmitHCell σ p σ p (cb B 200000 3)
      (E (Wexc c)
        (notG notCond ++ copyG (σ excW1) notCond ++
         addSubG (Bexc c) false src (σ excW2) valSum car0 ++
         addSubG (Bexc c) true (σ excW2) src valDiff car1 ++
         muxRegG (Bexc c) (σ excW1) notCond valDiff valSum dst)) := by
  intro src dst scr notCond valSum valDiff car0 car1
  have hbd := exc_layout_bounds c
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hB0 : σ cwB = Bexc c := hG cwB (by decide)
  have hC0 : σ cwC = Cexc c := hG cwC (by decide)
  have hW0 : σ rW = Wexc c := hG rW (by decide)
  have hev := exc_cell_eval c σ hG
  have hal := exc_cell_allLe c B σ hG ht hu hB
  have hPSCR : PSCRexc c = 3 + 2 * Bexc c + 2 * Cexc c := rfl
  have hCdef : Cexc c = 4 * Bexc c + 1 := rfl
  let eNotCond : Ex NR := .add eExcScr (.const 2)
  let eValSum  : Ex NR := .add eExcScr (.const 3)
  let eValDiff : Ex NR := .add eValSum (.reg cwB)
  let eCar0    : Ex NR := .add eValSum (.mul (.const 2) (.reg cwB))
  let eCar1    : Ex NR := .add eCar0 (.reg cwC)
  have hNotAllLe : eNotCond.AllLe σ B := by
    simp only [eNotCond, Ex.AllLe, Ex.eval, hev.2.2.2.2]; exact ⟨by omega, hal.2.2.2.2.1, by omega⟩
  have hSumAllLe : eValSum.AllLe σ B := by
    simp only [eValSum, Ex.AllLe, Ex.eval, hev.2.2.2.2]; exact ⟨by omega, hal.2.2.2.2.1, by omega⟩
  have hDiffAllLe : eValDiff.AllLe σ B := by
    simp only [eValDiff, eValSum, Ex.AllLe, Ex.eval, hev.2.2.2.2, hB0]
    exact ⟨by omega, ⟨by omega, hal.2.2.2.2.1, by omega⟩, by omega⟩
  have hCar0AllLe : eCar0.AllLe σ B := by
    simp only [eCar0, eValSum, Ex.AllLe, Ex.eval, hev.2.2.2.2, hB0]
    exact ⟨by omega, ⟨by omega, hal.2.2.2.2.1, by omega⟩, ⟨by omega, by omega, by omega⟩⟩
  have hCar1AllLe : eCar1.AllLe σ B := by
    simp only [eCar1, eCar0, eValSum, Ex.AllLe, Ex.eval, hev.2.2.2.2, hB0, hC0]
    exact ⟨by omega, ⟨by omega, ⟨by omega, hal.2.2.2.2.1, by omega⟩, ⟨by omega, by omega, by omega⟩⟩, by omega⟩
  have h1 := notM_spec (w := w) B eNotCond (by decide) σ p hc hNotAllLe
    (by simp only [eNotCond, Ex.eval, hev.2.2.2.2, hW0]; omega)
  have h2 := copyM_spec (w := w) B (.reg excW1) eNotCond (by decide) (by decide) σ p hc
    (by simp [Ex.AllLe]; omega) hNotAllLe
    (by simp only [eNotCond, Ex.eval, hev.2.2.2.2, hW0]; omega)
  have h3 := excEmitAddSubEx_spec (w := w) B false eExcSrc (.reg excW2) eValSum eCar0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σ p hc
    hzA.1 hzA.2.1 hzA.2.2.1 hzA.2.2.2 hzQ.1 hzQ.2.1 hzQ.2.2.1 hzQ.2.2.2
    (by omega) (by rw [hB0]; omega) hal.2.2.1 (by simp [Ex.AllLe]; omega) hSumAllLe hCar0AllLe
    (by simp only [eValSum, eCar0, Ex.eval, hev.2.2.1, hev.2.2.2.2, hB0, hW0]; omega)
  have h4 := excEmitAddSubEx_spec (w := w) B true (.reg excW2) eExcSrc eValDiff eCar1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σ p hc
    hzA.1 hzA.2.1 hzA.2.2.1 hzA.2.2.2 hzQ.1 hzQ.2.1 hzQ.2.2.1 hzQ.2.2.2
    (by omega) (by rw [hB0]; omega) (by simp [Ex.AllLe]; omega) hal.2.2.1 hDiffAllLe hCar1AllLe
    (by simp only [eValSum, eValDiff, eCar1, eCar0, Ex.eval, hev.2.2.1, hev.2.2.2.2, hB0, hC0, hW0]; omega)
  have h5 := excEmitMuxRegEx_spec (w := w) B (.reg excW1) eNotCond eValDiff eValSum eExcDst
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    σ p hc hzA.1 hzA.2.1 hzA.2.2.1 hzQ.2.1 hzQ.2.2.1 (by rw [hB0]; omega)
    (by simp [Ex.AllLe]; omega) hNotAllLe hDiffAllLe hSumAllLe hal.2.2.2.1
    (by simp only [eNotCond, eValSum, eValDiff, Ex.eval, hev.2.2.2.1, hev.2.2.2.2, hB0, hW0]; omega)
  have hd2 := cb_d (B := B) (c := 9000) (d := 2) (d' := 3) (by decide)
  refine ((h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono ?_).out ?_
  · unfold cb at *; omega
  · simp only [E_append, List.append_assoc, hW0, hB0, hC0,
      eNotCond, eValSum, eValDiff, eCar0, eCar1, Ex.eval, hev.2.2.1, hev.2.2.2.1, hev.2.2.2.2]
    rfl

/-- Emit `excOpStageNG c (σ excT) (.h q)` where `σ excP1 = q.val`. -/
def excEmitH : Stmt NR :=
  excEmitCellLoop
    -- Region 0: u = 0, partner = srcTab + (1 + q) * B
    (.seq (setE excW2 (.add eExcSrcTab (.mul (.add (.const 1) (.reg excP1)) (.reg cwB))))
    (.seq (excSetFlippedWire excW1 excP1 0)
    (.seq excEmitHCell (.seq (clear excW1) (clear excW2)))))
    -- Region 1: u = 1 + i
    (.seq (ifE (.add (.sub (.reg excI) (.reg excP1)) (.sub (.reg excP1) (.reg excI)))
            (setE excW2 eExcSrcTab)
            (ifE (.sub (.reg excP1) (.reg excI))
              (.seq (setE excA4 (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excP1) (.reg rM))) (.reg excI)))
              (.seq (setE excW2 (.add eExcSrcTab (.mul (.reg excA4) (.reg cwB)))) (clear excA4)))
              (.seq (setE excA4 (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excI) (.reg rM))) (.reg excP1)))
              (.seq (setE excW2 (.add eExcSrcTab (.mul (.reg excA4) (.reg cwB)))) (clear excA4)))))
    (.seq (excSetFlippedWire excW1 excP1 1)
    (.seq excEmitHCell (.seq (clear excW1) (clear excW2)))))
    -- Region 2: u = 1 + M + i * M + j, i < j
    (.seq (ifE (.add (.sub (.reg excI) (.reg excP1)) (.sub (.reg excP1) (.reg excI)))
            (setE excW2 (.add eExcSrcTab (.mul (.add (.const 1) (.reg excJ)) (.reg cwB))))
            (ifE (.add (.sub (.reg excJ) (.reg excP1)) (.sub (.reg excP1) (.reg excJ)))
              (setE excW2 (.add eExcSrcTab (.mul (.add (.const 1) (.reg excI)) (.reg cwB))))
              .skip))
    (.seq (excSetFlippedWire excW1 excP1 2)
    (.seq excEmitHCell (.seq (clear excW1) (clear excW2)))))

theorem excEmitH_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (q : Fin (Mexc c)) (σ : Regs NR) (p : Nat)
    (hCtx : ExcCtx c σ) (hI0 : σ excI = 0) (hIC0 : σ excIC = 0) (hJ0 : σ excJ = 0) (hJC0 : σ excJC = 0)
    (ht : σ excT < Lexc c) (hq : σ excP1 = q.val)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs w excEmitH σ p σ p (cb B 750000 5)
      (E (Wexc c) (excOpStageNG c (σ excT) (.h q))) := by
  obtain ⟨hG, hc, hA1, hA2, hA3, hA4, hQ1, hQ2, hQ3, hQ4, hW1, hW2, hU0⟩ := hCtx
  have hbd := exc_layout_bounds c
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hB0 : σ cwB = Bexc c := hG cwB (by decide)
  have hM0 : σ rM = Mexc c := hG rM (by decide)
  have hTabLe : ∀ u' < CELLSexc c, excTabBase c (σ excT) + u' * Bexc c + Bexc c ≤ Wexc c := by
    intro u' hu'
    have htS : σ excT * STEPSTRIDEexc c ≤ Lexc c * STEPSTRIDEexc c := Nat.mul_le_mul_right _ (by omega)
    have huB : (u' + 1) * Bexc c ≤ TBYTESexc c := by unfold TBYTESexc; exact Nat.mul_le_mul_right _ (by omega)
    have hACC : SIMBASEexc c + Lexc c * STEPSTRIDEexc c + TBYTESexc c = ACCBASEexc c := rfl
    unfold excTabBase; rw [Nat.succ_mul] at huB; omega
  have hRunTail : ∀ (m : Nat) (τ : Regs NR) (partner : Nat),
      (∀ r : Rg, r.val ≤ 18 → τ r = EXCG c r) → Clean τ →
      (τ excA1 = 0 ∧ τ excA2 = 0 ∧ τ excA3 = 0 ∧ τ excA4 = 0) →
      (τ cwQ1 = 0 ∧ τ cwQ2 = 0 ∧ τ cwQ3 = 0 ∧ τ cwQ4 = 0) →
      τ excW1 = 0 → τ excW2 = 0 → τ excT = σ excT → τ excP1 = q.val → τ excU < CELLSexc c →
      cellActive c (τ excU) = true →
      partner = hPartnerReg c (excTabBase c (σ excT)) (τ excU) q.val →
      partner + Bexc c ≤ Wexc c →
      cellFlips c (τ excU) q.val =
        (match m with | 0 => false | 1 => decide (τ excI = q.val) | _ => decide (τ excI = q.val ∨ τ excJ = q.val)) →
      (m ≠ 0 → τ excI < Mexc c) → (2 ≤ m → τ excJ < Mexc c ∧ τ excI < τ excJ) →
      Runs w (.seq (excSetFlippedWire excW1 excP1 m) (.seq excEmitHCell (.seq (clear excW1) (clear excW2))))
        (setR τ excW2 partner) p τ p (cb B 220000 3)
        (E (Wexc c) (excOpCellNG c (σ excT) (τ excU) (.h q))) := by
    intro m τ partner hGτ hcτ hAτ hQτ hW1τ hW2τ hTτ hP1τ hUτ hAct hPart hPartLe hFl hIm hJm
    let τ2 := setR τ excW2 partner
    have hc2 : Clean τ2 := hcτ.setR _ (by decide) _
    have hG2 : ∀ r : Rg, r.val ≤ 18 → τ2 r = EXCG c r := fun r hr => by
      dsimp only [τ2]; rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hGτ r hr
    let wq := excBitWire c q.val (cellFlips c (τ excU) q.val)
    have hbwLt : wq < Wexc c := excBitWire_lt c q.val _
    have hbw := excSetFlippedWire_spec (w := w) c B excW1 excP1 (by decide) (by decide) m τ2 p
      hG2 hc2 (by simp (disch := decide) only [τ2, setR_other, hW1τ])
      (by simp (disch := decide) only [τ2, setR_other, hP1τ]; exact q.isLt)
      (fun hm => by simp (disch := decide) only [τ2, setR_other]; exact hIm hm)
      (fun hm => by simp (disch := decide) only [τ2, setR_other]; exact hJm hm) hB
    have hEqW : excBitWire c (τ2 excP1) (excFlipFor m τ2 excP1) = wq := by
      dsimp only [wq, excFlipFor]
      have hp1 : τ2 excP1 = q.val := by simp (disch := decide) only [τ2, setR_other, hP1τ]
      have hi2 : τ2 excI = τ excI := by simp (disch := decide) only [τ2, setR_other]
      have hj2 : τ2 excJ = τ excJ := by simp (disch := decide) only [τ2, setR_other]
      rw [hp1, hi2, hj2, hFl]
    rw [hEqW] at hbw
    let τ1 := setR τ2 excW1 wq
    have hhc := excEmitHCell_spec (w := w) c B τ1 p
      (fun r hr => by dsimp only [τ1]; rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hG2 r hr)
      (hc2.setR _ (by decide) _)
      ⟨by simp (disch := decide) only [τ1, τ2, setR_other, hAτ.1],
       by simp (disch := decide) only [τ1, τ2, setR_other, hAτ.2.1],
       by simp (disch := decide) only [τ1, τ2, setR_other, hAτ.2.2.1],
       by simp (disch := decide) only [τ1, τ2, setR_other, hAτ.2.2.2]⟩
      ⟨by simp (disch := decide) only [τ1, τ2, setR_other, hQτ.1],
       by simp (disch := decide) only [τ1, τ2, setR_other, hQτ.2.1],
       by simp (disch := decide) only [τ1, τ2, setR_other, hQτ.2.2.1],
       by simp (disch := decide) only [τ1, τ2, setR_other, hQτ.2.2.2]⟩
      (by simp (disch := decide) only [τ1, τ2, setR_other, hTτ]; exact ht)
      (by simp (disch := decide) only [τ1, τ2, setR_other]; exact hUτ)
      (by simp only [τ1, setR_same]; exact hbwLt)
      (by simp (disch := decide) only [τ1, τ2, setR_other, setR_same]; exact hPartLe) hB
    have hcl1 := clear_spec (w := w) excW1 τ1 p
    have hclr1 : setR τ1 excW1 0 = τ2 := by
      funext r; by_cases hr : r = excW1; subst hr; simp (disch := decide) only [τ2, setR_same, setR_other, hW1τ]; simp [τ1, setR_other _ _ hr]
    rw [hclr1] at hcl1
    have hcl2 := clear_spec (w := w) excW2 τ2 p
    have hclr2 : setR τ2 excW2 0 = τ := by
      funext r; by_cases hr : r = excW2; subst hr; simp [setR_same, hW2τ]; simp [τ2, setR_other _ _ hr]
    rw [hclr2] at hcl2
    have hd2 := cb_d (B := B) (c := 6000) (d := 2) (d' := 3) (by decide)
    have hlin := cb_d (B := B) (c := 1) (d := 1) (d' := 3) (by decide)
    have h1pw : 1 ≤ (B + 1) ^ 3 := one_le_pw B 3
    have hBpw : B + 1 ≤ (B + 1) ^ 3 := by simpa [cb] using hlin
    refine ((hbw.seq (hhc.seq (hcl1.seq hcl2))).mono ?_).out ?_
    · have h1v : τ1 excW1 = wq := by simp [τ1, setR_same]
      have h2v : τ2 excW2 = partner := by simp [τ2, setR_same]
      rw [h1v, h2v]; unfold cb at *; omega
    · simp (disch := decide) only [τ1, τ2, setR_other, setR_same, hTτ, hPart, excOpCellNG, hAct, ↓reduceIte,
        List.nil_append, List.append_nil, wq]
  have hd2_2000 := cb_d (B := B) (c := 2000) (d := 2) (d' := 3) (by decide)
  have hd2_620 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
  have hlin := cb_d (B := B) (c := 1) (d := 1) (d' := 3) (by decide)
  have h1pw : 1 ≤ (B + 1) ^ 3 := one_le_pw B 3
  have hBpw : B + 1 ≤ (B + 1) ^ 3 := by simpa [cb] using hlin
  have hL := excEmitCellLoop_spec (w := w) c B 230000 3 (by decide) _ _ _ (fun u => excOpCellNG c (σ excT) u (.h q))
    (fun u hu => by simp [excOpCellNG, hu]) σ p hG hc hI0 hIC0 hJ0 hJC0 hU0
    (by -- Region 0: u = 0
      have hev := exc_cell_eval c σ hG
      have hal := exc_cell_allLe c B σ hG ht (by rw [hU0]; exact (excLayout_order c).2.1) hB
      have hpLe := hTabLe (1 + q.val) (by unfold CELLSexc; omega)
      have hs := setE_to (w := w) B excW2 (by decide)
        (.add eExcSrcTab (.mul (.add (.const 1) (.reg excP1)) (.reg cwB))) (by decide) σ p hc
        (by simp only [Ex.AllLe, Ex.eval, hev.1, hq, hB0]
            exact ⟨by omega, hal.1, by omega, ⟨by omega, by omega, by omega⟩, by omega⟩)
        hW2 (excTabBase c (σ excT) + (1 + q.val) * Bexc c)
        (by simp only [Ex.eval, hev.1, hq, hB0]) (by decide)
      have htl := hRunTail 0 σ (excTabBase c (σ excT) + (1 + q.val) * Bexc c)
        hG hc ⟨hA1, hA2, hA3, hA4⟩ ⟨hQ1, hQ2, hQ3, hQ4⟩ hW1 hW2 rfl hq
        (by rw [hU0]; exact (excLayout_order c).2.1) (by rw [hU0]; exact (exc_cellActive_regions c).1)
        (by rw [hU0]; simp [hPartnerReg]) hpLe
        (by rw [hU0]; exact (exc_cellFlips_regions c q.val).1) (fun h => absurd rfl h) (fun h => by omega)
      rw [hU0] at htl
      refine ((hs.seq htl).mono ?_).out (by simp)
      unfold cb at *; omega)
    (fun i hi => by -- Region 1: u = 1 + i
      let σ1 := setR (setR (setR σ excI i) excIC (Mexc c - i)) excU (1 + i)
      have hc1 : Clean σ1 := ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hG1 : ∀ r : Rg, r.val ≤ 18 → σ1 r = EXCG c r := fun r hr => by
        have h1 : r ≠ excU := fun e => by subst e; revert hr; decide
        have h2 : r ≠ excIC := fun e => by subst e; revert hr; decide
        have h3 : r ≠ excI := fun e => by subst e; revert hr; decide
        simp [σ1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, hG r hr]
      have hev1 := exc_cell_eval c σ1 hG1
      have hal1 := exc_cell_allLe c B σ1 hG1
        (by simp (disch := decide) only [σ1, setR_other]; exact ht)
        (by simp only [σ1, setR_same]; unfold CELLSexc; omega) hB
      let partner := hPartnerReg c (excTabBase c (σ excT)) (1 + i) q.val
      have hPartDef : partner =
          if i = q.val then excTabBase c (σ excT)
          else if i < q.val then excTabBase c (σ excT) + (1 + Mexc c + i * Mexc c + q.val) * Bexc c
          else excTabBase c (σ excT) + (1 + Mexc c + q.val * Mexc c + i) * Bexc c := by
        dsimp only [partner]; unfold hPartnerReg
        simp [show 1 + i ≤ Mexc c by omega]
      have hPartLe : partner + Bexc c ≤ Wexc c := by
        rw [hPartDef]
        split
        · have := hTabLe 0 (excLayout_order c).2.1; simpa using this
        · split
          · exact hTabLe (1 + Mexc c + i * Mexc c + q.val) (by
              have h1 : (i + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ hi
              rw [Nat.succ_mul] at h1; unfold CELLSexc; omega)
          · exact hTabLe (1 + Mexc c + q.val * Mexc c + i) (by
              have h1 : (q.val + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ q.isLt
              rw [Nat.succ_mul] at h1; unfold CELLSexc; omega)
      have hSetPart : Runs w
          (ifE (.add (.sub (.reg excI) (.reg excP1)) (.sub (.reg excP1) (.reg excI)))
            (setE excW2 eExcSrcTab)
            (ifE (.sub (.reg excP1) (.reg excI))
              (.seq (setE excA4 (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excP1) (.reg rM))) (.reg excI)))
              (.seq (setE excW2 (.add eExcSrcTab (.mul (.reg excA4) (.reg cwB)))) (clear excA4)))
              (.seq (setE excA4 (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excI) (.reg rM))) (.reg excP1)))
              (.seq (setE excW2 (.add eExcSrcTab (.mul (.reg excA4) (.reg cwB)))) (clear excA4)))))
          σ1 p (setR σ1 excW2 partner) p (cb B 3000 3) [] := by
        let eEq : Ex NR := .add (.sub (.reg excI) (.reg excP1)) (.sub (.reg excP1) (.reg excI))
        have hIf := ifE_spec (w := w) B eEq _ _ σ1 (setR σ1 excW2 partner) p p (cb B 2500 3) []
          (hc1 rCF exc_rCF_mem_scratch) (fun t ht => hc1 t (exc_tmps_sub_scratch t ht))
          (by decide) (by decide)
          (by simp (disch := decide) only [eEq, Ex.AllLe, Ex.eval, σ1, setR_other, setR_same, hq]; omega)
          (fun hz => by
            have heq : i = q.val := by simp (disch := decide) only [eEq, Ex.eval, σ1, setR_other, setR_same, hq] at hz; omega
            have hp : partner = excTabBase c (σ excT) := by rw [hPartDef]; simp [heq]
            rw [hp]
            have hs := setE_to (w := w) B excW2 (by decide) eExcSrcTab (by decide) σ1 p hc1 hal1.1
              (by simp (disch := decide) only [σ1, setR_other, hW2]) (excTabBase c (σ excT))
              (by simp (disch := decide) only [hev1.1, σ1, setR_other]) (by decide)
            exact hs.mono (by unfold cb at *; omega))
          (fun hnz => by
            have hne : i ≠ q.val := by simp (disch := decide) only [eEq, Ex.eval, σ1, setR_other, setR_same, hq] at hnz; omega
            have hSet2 : ∀ (u' : Nat) (eU' : Ex NR), Good eU' → eU'.cc + 100 ≤ 600 → eU'.dd ≤ 2 →
                u' < CELLSexc c → eU'.eval σ1 = u' → eU'.AllLe σ1 B →
                Runs w (.seq (setE excA4 eU') (.seq (setE excW2 (.add eExcSrcTab (.mul (.reg excA4) (.reg cwB)))) (clear excA4)))
                  σ1 p (setR σ1 excW2 (excTabBase c (σ excT) + u' * Bexc c)) p (cb B 2000 3) [] := by
              intro u' eU' hgU hccU hddU hu' hevU halU
              have hs1 := setE_to (w := w) B excA4 (by decide) eU' hgU σ1 p hc1 halU
                (by simp (disch := decide) only [σ1, setR_other, hA4]) u' hevU (by omega)
              let σ1a := setR σ1 excA4 u'
              have hG1a : ∀ r : Rg, r.val ≤ 18 → σ1a r = EXCG c r := fun r hr => by
                dsimp only [σ1a]; rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hG1 r hr
              have hev1a := exc_cell_eval c σ1a hG1a
              have hal1a := exc_cell_allLe c B σ1a hG1a
                (by simp (disch := decide) only [σ1a, σ1, setR_other]; exact ht)
                (by simp (disch := decide) only [σ1a, σ1, setR_other, setR_same]; unfold CELLSexc; omega) hB
              have huLe := hTabLe u' hu'
              have hs2 := setE_to (w := w) B excW2 (by decide)
                (.add eExcSrcTab (.mul (.reg excA4) (.reg cwB))) (by decide) σ1a p (hc1.setR _ (by decide) _)
                (by simp (disch := decide) only [Ex.AllLe, Ex.eval, hev1a.1, σ1a, σ1, setR_same, setR_other, hB0]
                    exact ⟨by omega, hal1a.1, by omega, by omega, by omega⟩)
                (by simp (disch := decide) only [σ1a, σ1, setR_other, hW2])
                (excTabBase c (σ excT) + u' * Bexc c)
                (by simp (disch := decide) only [Ex.eval, hev1a.1, σ1a, σ1, setR_same, setR_other, hB0]) (by decide)
              have hcl := clear_spec (w := w) excA4 (setR σ1a excW2 (excTabBase c (σ excT) + u' * Bexc c)) p
              have hclr : setR (setR σ1a excW2 (excTabBase c (σ excT) + u' * Bexc c)) excA4 0 =
                  setR σ1 excW2 (excTabBase c (σ excT) + u' * Bexc c) := by
                funext r
                by_cases h4 : r = excA4; · subst h4; simp (disch := decide) only [σ1, setR_same, setR_other, hA4]
                by_cases h2 : r = excW2; · subst h2; simp (disch := decide) only [setR_other _ _ h4, setR_same]
                simp [σ1a, setR_other _ _ h4, setR_other _ _ h2]
              rw [hclr] at hcl
              refine ((hs1.seq (hs2.seq hcl)).mono ?_).out (by simp)
              have : (setR σ1a excW2 (excTabBase c (σ excT) + u' * Bexc c)) excA4 = u' := by
                simp (disch := decide) only [σ1a, setR_other, setR_same]
              rw [this]; unfold cb at *; omega
            have hIf2 := ifE_spec (w := w) B (.sub (.reg excP1) (.reg excI)) _ _ σ1 (setR σ1 excW2 partner) p p (cb B 2000 3) []
              (hc1 rCF exc_rCF_mem_scratch) (fun t ht => hc1 t (exc_tmps_sub_scratch t ht))
              (by decide) (by decide)
              (by simp (disch := decide) only [Ex.AllLe, σ1, setR_other, setR_same, hq]; omega)
              (fun hz2 => by
                have hgt : q.val < i := by simp (disch := decide) only [Ex.eval, σ1, setR_other, setR_same, hq] at hz2; omega
                have hp : partner = excTabBase c (σ excT) + (1 + Mexc c + q.val * Mexc c + i) * Bexc c := by
                  rw [hPartDef]; simp [show i ≠ q.val by omega, show ¬ i < q.val by omega]
                rw [hp]
                have hu' : 1 + Mexc c + q.val * Mexc c + i < CELLSexc c := by
                  have h1 : (q.val + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ q.isLt
                  rw [Nat.succ_mul] at h1; unfold CELLSexc; omega
                exact hSet2 _ (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excP1) (.reg rM))) (.reg excI))
                  (by decide) (by decide) (by decide) hu'
                  (by simp (disch := decide) only [Ex.eval, σ1, setR_other, setR_same, hM0, hq])
                  (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ1, setR_other, setR_same, hM0, hq]; omega))
              (fun hnz2 => by
                have hlt : i < q.val := by simp (disch := decide) only [Ex.eval, σ1, setR_other, setR_same, hq] at hnz2; omega
                have hp : partner = excTabBase c (σ excT) + (1 + Mexc c + i * Mexc c + q.val) * Bexc c := by
                  rw [hPartDef]; simp [show i ≠ q.val by omega, hlt]
                rw [hp]
                have hu' : 1 + Mexc c + i * Mexc c + q.val < CELLSexc c := by
                  have h1 : (i + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ hi
                  rw [Nat.succ_mul] at h1; unfold CELLSexc; omega
                exact hSet2 _ (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excI) (.reg rM))) (.reg excP1))
                  (by decide) (by decide) (by decide) hu'
                  (by simp (disch := decide) only [Ex.eval, σ1, setR_other, setR_same, hM0, hq])
                  (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ1, setR_other, setR_same, hM0, hq]; omega))
            have hcc2 : cb B (Ex.sub (.reg excP1) (.reg excI)).cc (Ex.sub (.reg excP1) (.reg excI)).dd ≤ cb B 50 3 := by
              have : (Ex.sub (.reg excP1) (.reg excI) : Ex NR).cc ≤ 50 ∧ (Ex.sub (.reg excP1) (.reg excI) : Ex NR).dd ≤ 3 := by decide
              exact Nat.le_trans (cb_c this.1) (cb_d this.2)
            exact hIf2.mono (by unfold cb at *; omega))
        have hcc1 : cb B eEq.cc eEq.dd ≤ cb B 400 3 := by
          have : eEq.cc ≤ 400 ∧ eEq.dd ≤ 3 := by decide
          exact Nat.le_trans (cb_c this.1) (cb_d this.2)
        exact hIf.mono (by unfold cb at *; omega)
      have htl := hRunTail 1 σ1 partner hG1 hc1
        ⟨by simp (disch := decide) only [σ1, setR_other, hA1], by simp (disch := decide) only [σ1, setR_other, hA2],
         by simp (disch := decide) only [σ1, setR_other, hA3], by simp (disch := decide) only [σ1, setR_other, hA4]⟩
        ⟨by simp (disch := decide) only [σ1, setR_other, hQ1], by simp (disch := decide) only [σ1, setR_other, hQ2],
         by simp (disch := decide) only [σ1, setR_other, hQ3], by simp (disch := decide) only [σ1, setR_other, hQ4]⟩
        (by simp (disch := decide) only [σ1, setR_other, hW1])
        (by simp (disch := decide) only [σ1, setR_other, hW2])
        (by simp (disch := decide) only [σ1, setR_other])
        (by simp (disch := decide) only [σ1, setR_other, hq])
        (by simp only [σ1, setR_same]; unfold CELLSexc; omega)
        (by simp only [σ1, setR_same]; exact (exc_cellActive_regions c).2.1 i hi)
        (by simp only [σ1, setR_same]; rfl) hPartLe
        (by simp (disch := decide) only [σ1, setR_same, setR_other]; exact (exc_cellFlips_regions c q.val).2.1 i hi)
        (fun _ => by simp (disch := decide) only [σ1, setR_other, setR_same]; exact hi)
        (fun h => by omega)
      simp only [σ1, setR_same] at htl
      exact ((hSetPart.seq htl).mono (by unfold cb; omega)).out (by simp))
    (fun i hi j hj hij => by -- Region 2: u = 1 + M + i * M + j, i < j
      let u := 1 + Mexc c + i * Mexc c + j
      have huLt : u < CELLSexc c := by
        have h1 : (i + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ hi
        rw [Nat.succ_mul] at h1; unfold CELLSexc; omega
      let σ2 := setR (setR (setR (setR (setR σ excI i) excIC (Mexc c - i)) excJ j) excJC (Mexc c - j)) excU u
      have hc2 : Clean σ2 := ((((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hG2 : ∀ r : Rg, r.val ≤ 18 → σ2 r = EXCG c r := fun r hr => by
        have h1 : r ≠ excU := fun e => by subst e; revert hr; decide
        have h2 : r ≠ excJC := fun e => by subst e; revert hr; decide
        have h3 : r ≠ excJ := fun e => by subst e; revert hr; decide
        have h4 : r ≠ excIC := fun e => by subst e; revert hr; decide
        have h5 : r ≠ excI := fun e => by subst e; revert hr; decide
        simp [σ2, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5, hG r hr]
      have hev2 := exc_cell_eval c σ2 hG2
      have hal2 := exc_cell_allLe c B σ2 hG2
        (by simp (disch := decide) only [σ2, setR_other]; exact ht)
        (by simp only [σ2, setR_same]; exact huLt) hB
      let partner := hPartnerReg c (excTabBase c (σ excT)) u q.val
      have hPartDef : partner =
          if i = q.val then excTabBase c (σ excT) + (1 + j) * Bexc c
          else if j = q.val then excTabBase c (σ excT) + (1 + i) * Bexc c
          else 0 := by
        dsimp only [partner]; unfold hPartnerReg
        have h2 : ¬ (u ≤ Mexc c) := by omega
        have hsub : u - 1 - Mexc c = j + i * Mexc c := by omega
        have hdiv : (j + i * Mexc c) / Mexc c = i := by
          rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
        have hmod : (j + i * Mexc c) % Mexc c = j := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
        simp [show u ≠ 0 by omega, h2, hsub, hdiv, hmod, hij]
      have hPartLe : partner + Bexc c ≤ Wexc c := by
        rw [hPartDef]
        split
        · exact hTabLe (1 + j) (by unfold CELLSexc; omega)
        · split
          · exact hTabLe (1 + i) (by unfold CELLSexc; omega)
          · omega
      have hSetPart : Runs w
          (ifE (.add (.sub (.reg excI) (.reg excP1)) (.sub (.reg excP1) (.reg excI)))
            (setE excW2 (.add eExcSrcTab (.mul (.add (.const 1) (.reg excJ)) (.reg cwB))))
            (ifE (.add (.sub (.reg excJ) (.reg excP1)) (.sub (.reg excP1) (.reg excJ)))
              (setE excW2 (.add eExcSrcTab (.mul (.add (.const 1) (.reg excI)) (.reg cwB))))
              .skip))
          σ2 p (setR σ2 excW2 partner) p (cb B 3000 3) [] := by
        let eEqI : Ex NR := .add (.sub (.reg excI) (.reg excP1)) (.sub (.reg excP1) (.reg excI))
        let eEqJ : Ex NR := .add (.sub (.reg excJ) (.reg excP1)) (.sub (.reg excP1) (.reg excJ))
        have hIf := ifE_spec (w := w) B eEqI _ _ σ2 (setR σ2 excW2 partner) p p (cb B 2000 3) []
          (hc2 rCF exc_rCF_mem_scratch) (fun t ht => hc2 t (exc_tmps_sub_scratch t ht))
          (by decide) (by decide)
          (by simp (disch := decide) only [eEqI, Ex.AllLe, Ex.eval, σ2, setR_other, setR_same, hq]; omega)
          (fun hz => by
            have heq : i = q.val := by simp (disch := decide) only [eEqI, Ex.eval, σ2, setR_other, setR_same, hq] at hz; omega
            have hp : partner = excTabBase c (σ excT) + (1 + j) * Bexc c := by rw [hPartDef]; simp [heq]
            rw [hp]
            have huLe := hTabLe (1 + j) (by unfold CELLSexc; omega)
            have hs := setE_to (w := w) B excW2 (by decide)
              (.add eExcSrcTab (.mul (.add (.const 1) (.reg excJ)) (.reg cwB))) (by decide) σ2 p hc2
              (by simp (disch := decide) only [Ex.AllLe, Ex.eval, hev2.1, σ2, setR_other, setR_same, hB0]
                  exact ⟨by omega, hal2.1, by omega, ⟨by omega, by omega, by omega⟩, by omega⟩)
              (by simp (disch := decide) only [σ2, setR_other, hW2])
              (excTabBase c (σ excT) + (1 + j) * Bexc c)
              (by simp (disch := decide) only [Ex.eval, hev2.1, σ2, setR_other, setR_same, hB0]) (by decide)
            exact hs.mono (by unfold cb at *; omega))
          (fun hnz => by
            have hneI : i ≠ q.val := by simp (disch := decide) only [eEqI, Ex.eval, σ2, setR_other, setR_same, hq] at hnz; omega
            have hIf2 := ifE_spec (w := w) B eEqJ _ _ σ2 (setR σ2 excW2 partner) p p (cb B 1000 3) []
              (hc2 rCF exc_rCF_mem_scratch) (fun t ht => hc2 t (exc_tmps_sub_scratch t ht))
              (by decide) (by decide)
              (by simp (disch := decide) only [eEqJ, Ex.AllLe, Ex.eval, σ2, setR_other, setR_same, hq]; omega)
              (fun hz2 => by
                have heqJ : j = q.val := by simp (disch := decide) only [eEqJ, Ex.eval, σ2, setR_other, setR_same, hq] at hz2; omega
                have hp : partner = excTabBase c (σ excT) + (1 + i) * Bexc c := by rw [hPartDef]; simp [hneI, heqJ]
                rw [hp]
                have huLe := hTabLe (1 + i) (by unfold CELLSexc; omega)
                have hs := setE_to (w := w) B excW2 (by decide)
                  (.add eExcSrcTab (.mul (.add (.const 1) (.reg excI)) (.reg cwB))) (by decide) σ2 p hc2
                  (by simp (disch := decide) only [Ex.AllLe, Ex.eval, hev2.1, σ2, setR_other, setR_same, hB0]
                      exact ⟨by omega, hal2.1, by omega, ⟨by omega, by omega, by omega⟩, by omega⟩)
                  (by simp (disch := decide) only [σ2, setR_other, hW2])
                  (excTabBase c (σ excT) + (1 + i) * Bexc c)
                  (by simp (disch := decide) only [Ex.eval, hev2.1, σ2, setR_other, setR_same, hB0]) (by decide)
                exact hs.mono (by unfold cb at *; omega))
              (fun hnz2 => by
                have hneJ : j ≠ q.val := by simp (disch := decide) only [eEqJ, Ex.eval, σ2, setR_other, setR_same, hq] at hnz2; omega
                have hp : partner = 0 := by rw [hPartDef]; simp [hneI, hneJ]
                rw [hp]
                have heq0 : setR σ2 excW2 0 = σ2 := by
                  funext r; by_cases hr : r = excW2
                  · subst hr; simp (disch := decide) only [σ2, setR_same, setR_other, hW2]
                  · simp [setR_other _ _ hr]
                rw [heq0]; exact ⟨0, Nat.zero_le _, Exec.skip σ2 p⟩)
            have hcc2 : cb B eEqJ.cc eEqJ.dd ≤ cb B 400 3 := by
              have : eEqJ.cc ≤ 400 ∧ eEqJ.dd ≤ 3 := by decide
              exact Nat.le_trans (cb_c this.1) (cb_d this.2)
            exact hIf2.mono (by unfold cb at *; omega))
        have hcc1 : cb B eEqI.cc eEqI.dd ≤ cb B 400 3 := by
          have : eEqI.cc ≤ 400 ∧ eEqI.dd ≤ 3 := by decide
          exact Nat.le_trans (cb_c this.1) (cb_d this.2)
        exact hIf.mono (by unfold cb at *; omega)
      have htl := hRunTail 2 σ2 partner hG2 hc2
        ⟨by simp (disch := decide) only [σ2, setR_other, hA1], by simp (disch := decide) only [σ2, setR_other, hA2],
         by simp (disch := decide) only [σ2, setR_other, hA3], by simp (disch := decide) only [σ2, setR_other, hA4]⟩
        ⟨by simp (disch := decide) only [σ2, setR_other, hQ1], by simp (disch := decide) only [σ2, setR_other, hQ2],
         by simp (disch := decide) only [σ2, setR_other, hQ3], by simp (disch := decide) only [σ2, setR_other, hQ4]⟩
        (by simp (disch := decide) only [σ2, setR_other, hW1])
        (by simp (disch := decide) only [σ2, setR_other, hW2])
        (by simp (disch := decide) only [σ2, setR_other])
        (by simp (disch := decide) only [σ2, setR_other, hq])
        (by simp only [σ2, setR_same]; exact huLt)
        (by simp only [σ2, setR_same]; rw [(exc_cellActive_regions c).2.2 i j hi hj]; simp [hij])
        (by simp only [σ2, setR_same]; rfl) hPartLe
        (by simp (disch := decide) only [σ2, setR_same, setR_other]; exact (exc_cellFlips_regions c q.val).2.2 i j hi hj hij)
        (fun _ => by simp (disch := decide) only [σ2, setR_other, setR_same]; exact hi)
        (fun _ => by simp (disch := decide) only [σ2, setR_other, setR_same]; exact ⟨hj, hij⟩)
      rw [show σ2 excU = u from setR_same _ _ _] at htl
      exact ((hSetPart.seq htl).mono (by unfold cb; omega)).out (by simp [u]))
    hB
  exact hL.mono (cb_c (by decide))


/-! ### Phase 4: Two-Pass Greedy FSM Scanner for `parseExcOps c.gates` -/

/-- Pure state of the 8-mode excitation parser FSM:
    `(md, p1, p2, p3, t, h)` where `md ∈ {0..7}`. -/
private abbrev ExcFsmState := Nat × Nat × Nat × Nat × Nat × Nat

private def excFsmNx {m : Nat} (g : QGate m) (st : ExcFsmState) : ExcFsmState :=
  let (md, p1, p2, p3, t, h) := st
  match g with
  | .h q =>
    match md with
    | 0 => (1, q.val, 0, 0, t, h)
    | 1 => (1, q.val, 0, 0, t + 1, h + 1)
    | 2 => if q.val = p1 then (0, 0, 0, 0, t + 1, h + 2) else (7, 0, 0, 0, t, h)
    | 3 => if p1 = p3 ∧ p3 = q.val then (0, 0, 0, 0, t + 1, h + 2) else (7, 0, 0, 0, t, h)
    | 4 => if q.val = p1 then (0, 0, 0, 0, t + 1, h + 2) else (7, 0, 0, 0, t, h)
    | _ => (7, 0, 0, 0, t, h)
  | .x q =>
    match md with
    | 1 => if q.val = p1 then (2, p1, 0, 0, t, h) else (7, 0, 0, 0, t, h)
    | _ => (7, 0, 0, 0, t, h)
  | .cnot a b _ =>
    match md with
    | 0 => (5, a.val, b.val, 0, t, h)
    | 1 => (3, p1, a.val, b.val, t, h)
    | 3 => if a.val = p3 ∧ b.val = p2 then (6, b.val, a.val, 0, t + 1, h + 1) else (7, 0, 0, 0, t, h)
    | 5 => if a.val = p2 ∧ b.val = p1 then (6, p1, p2, 0, t, h) else (7, 0, 0, 0, t, h)
    | 6 => if a.val = p1 ∧ b.val = p2 then (0, 0, 0, 0, t + 1, h) else (7, 0, 0, 0, t, h)
    | _ => (7, 0, 0, 0, t, h)
  | .toffoli a b d _ _ =>
    match md with
    | 1 => if d.val = p1 then (4, p1, a.val, b.val, t, h) else (7, 0, 0, 0, t, h)
    | _ => (7, 0, 0, 0, t, h)

private def excFsmOut {n : Nat} (c : QuantumCircuit n) (g : QGate (Mexc c)) (st : ExcFsmState) : List OutSym :=
  let (md, p1, p2, p3, t, _) := st
  match g with
  | .h q =>
    match md with
    | 1 => if hp1 : p1 < Mexc c then E (Wexc c) (excOpStageNG c t (.h ⟨p1, hp1⟩)) else []
    | 2 => if q.val = p1 then E (Wexc c) (excOpStageNG c t (.z q)) else []
    | 3 => if h : p1 = p3 ∧ p3 = q.val ∧ p2 < Mexc c ∧ p2 ≠ q.val then
             E (Wexc c) (excOpStageNG c t (.cz ⟨p2, h.2.2.1⟩ q (fun e => h.2.2.2 (congrArg Fin.val e))))
           else []
    | 4 => if h : q.val = p1 ∧ p2 < Mexc c ∧ p3 < Mexc c ∧ p2 ≠ q.val ∧ p3 ≠ q.val then
             E (Wexc c) (excOpStageNG c t (.ccz ⟨p2, h.2.1⟩ ⟨p3, h.2.2.1⟩ q
               (fun e => h.2.2.2.1 (congrArg Fin.val e)) (fun e => h.2.2.2.2 (congrArg Fin.val e))))
           else []
    | _ => []
  | .cnot a b hne =>
    match md with
    | 3 => if _ : a.val = p3 ∧ b.val = p2 then
             if hp1 : p1 < Mexc c then E (Wexc c) (excOpStageNG c t (.h ⟨p1, hp1⟩)) else []
           else []
    | 6 => if _ : a.val = p1 ∧ b.val = p2 then
             E (Wexc c) (excOpStageNG c t (.swap a b hne))
           else []
    | _ => []
  | _ => []

private def excFsmFinOut {n : Nat} (c : QuantumCircuit n) (st : ExcFsmState) : List OutSym :=
  let (md, p1, _, _, t, _) := st
  if md = 1 then
    if hp1 : p1 < Mexc c then E (Wexc c) (excOpStageNG c t (.h ⟨p1, hp1⟩)) else []
  else []

private def excFsmFinTH (st : ExcFsmState) : Nat × Nat :=
  let (md, _, _, _, t, h) := st
  if md = 1 then (t + 1, h + 1) else (t, h)

private def excFsmValid (st : ExcFsmState) : Bool :=
  st.1 == 0 || st.1 == 1

private theorem excFsm_dead {n : Nat} (c : QuantumCircuit n) (gs : List (QGate (Mexc c))) (t h : Nat) :
    scanFold excFsmNx gs (7, 0, 0, 0, t, h) = (7, 0, 0, 0, t, h) ∧
    scanOut (excFsmOut c) excFsmNx gs (7, 0, 0, 0, t, h) = [] := by
  induction gs with
  | nil => simp [scanFold, scanOut]
  | cons g rest ih =>
    cases g <;> simp [scanFold, scanOut, excFsmNx, excFsmOut, ih]

private theorem excFsm_eq_parseExcOpsFuel {n : Nat} (c : QuantumCircuit n) :
    ∀ (fuel : Nat) (gs : List (QGate (Mexc c))) (t h : Nat), gs.length ≤ fuel →
      match parseExcOpsFuel fuel gs with
      | none => excFsmValid (scanFold excFsmNx gs (0, 0, 0, 0, t, h)) = false
      | some ops =>
        excFsmValid (scanFold excFsmNx gs (0, 0, 0, 0, t, h)) = true ∧
        scanOut (excFsmOut c) excFsmNx gs (0, 0, 0, 0, t, h) ++
          excFsmFinOut c (scanFold excFsmNx gs (0, 0, 0, 0, t, h)) =
          E (Wexc c) (excAllOpsNG c t ops) ∧
        excFsmFinTH (scanFold excFsmNx gs (0, 0, 0, 0, t, h)) =
          (t + ops.length, h + ExcitationCore.opsHCount ops) := by
  intro fuel
  induction fuel with
  | zero =>
    intro gs t h hlen
    cases gs with
    | nil => simp [parseExcOpsFuel, scanFold, scanOut, excFsmValid, excFsmFinOut, excFsmFinTH, excAllOpsNG, ExcitationCore.opsHCount]
    | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro gs t h hlen
    cases gs with
    | nil =>
      simp [parseExcOpsFuel, scanFold, scanOut, excFsmValid, excFsmFinOut, excFsmFinTH, excAllOpsNG, ExcitationCore.opsHCount]
    | cons g1 r1 =>
      cases g1 with
      | x q1 =>
        simp only [parseExcOpsFuel, scanFold, excFsmNx]
        rw [(excFsm_dead c r1 t h).1]; rfl
      | toffoli a1 b1 d1 h1 h2 =>
        simp only [parseExcOpsFuel, scanFold, excFsmNx]
        rw [(excFsm_dead c r1 t h).1]; rfl
      | cnot a1 b1 h1 =>
        cases r1 with
        | nil => simp [parseExcOpsFuel, scanFold, excFsmNx, excFsmValid]
        | cons g2 r2 =>
          cases g2 with
          | x _ | h _ | toffoli _ _ _ _ _ =>
            simp only [parseExcOpsFuel, scanFold, excFsmNx]
            rw [(excFsm_dead c r2 t h).1]; rfl
          | cnot a2 b2 h2 =>
            cases r2 with
            | nil =>
              by_cases hc2 : a2.val = b1.val ∧ b2.val = a1.val <;>
                simp [parseExcOpsFuel, scanFold, excFsmNx, hc2, excFsmValid]
            | cons g3 r3 =>
              cases g3 with
              | x _ | h _ | toffoli _ _ _ _ _ =>
                by_cases hc2 : a2.val = b1.val ∧ b2.val = a1.val <;>
                  simp [parseExcOpsFuel, scanFold, excFsmNx, hc2, (excFsm_dead c r3 t h).1, excFsmValid]
              | cnot a3 b3 h3 =>
                simp only [parseExcOpsFuel, scanFold, scanOut, excFsmNx, excFsmOut]
                by_cases hcond : a1 = b2 ∧ b2 = a3 ∧ b1 = a2 ∧ a2 = b3
                · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
                  have hsub := ih r3 (t + 1) h (by simp at hlen; omega)
                  simp only [true_and, ↓reduceIte, ↓reduceDIte, List.nil_append]
                  cases hp : parseExcOpsFuel fuel r3 with
                  | none => rw [hp] at hsub; simpa using hsub
                  | some ops =>
                    rw [hp] at hsub
                    rcases hsub with ⟨hv, hout, hth⟩
                    refine ⟨hv, ?_, ?_⟩
                    · simp only [excAllOpsNG, E_append, ← hout, List.append_assoc]
                    · simp only [ExcitationCore.opsHCount, ExcOp.hCount, List.length_cons, hth]
                      exact Prod.ext (by omega) (by omega)
                · have hnot : ¬ (a2.val = b1.val ∧ b2.val = a1.val ∧ a3.val = a1.val ∧ b3.val = b1.val) := by
                    intro ⟨e1, e2, e3, e4⟩
                    exact hcond ⟨Fin.ext e2.symm, Fin.ext (e2.trans e3.symm), Fin.ext e1.symm, Fin.ext (e1.trans e4.symm)⟩
                  simp only [hcond, ↓reduceIte]
                  by_cases h2 : a2.val = b1.val ∧ b2.val = a1.val
                  · have h3 : ¬ (a3.val = a1.val ∧ b3.val = b1.val) := fun h3 => hnot ⟨h2.1, h2.2, h3.1, h3.2⟩
                    simp only [h2.1, h2.2, true_and, ↓reduceIte, h3]
                    rw [(excFsm_dead c r3 t h).1]; rfl
                  · simp only [h2, ↓reduceIte]
                    rw [(excFsm_dead c r3 t h).1]; rfl
      | h q1 =>
        cases r1 with
        | nil =>
          simp [parseExcOpsFuel, scanFold, scanOut, excFsmNx, excFsmOut, excFsmValid,
            excFsmFinOut, excFsmFinTH, excAllOpsNG, ExcitationCore.opsHCount, ExcOp.hCount, q1.isLt]
        | cons g2 r2 =>
          cases g2 with
          | h q2 =>
            have hsub := ih (QGate.h q2 :: r2) (t + 1) (h + 1) (by simp at hlen; omega)
            simp only [parseExcOpsFuel, scanFold, scanOut, excFsmNx, excFsmOut, q1.isLt, ↓reduceDIte, List.nil_append] at hsub ⊢
            cases hp : parseExcOpsFuel fuel (QGate.h q2 :: r2) with
            | none => rw [hp] at hsub; simpa using hsub
            | some ops =>
              rw [hp] at hsub
              rcases hsub with ⟨hv, hout, hth⟩
              refine ⟨hv, ?_, ?_⟩
              · simp only [excAllOpsNG, E_append, List.append_assoc, ← hout]
              · simp only [ExcitationCore.opsHCount, ExcOp.hCount, List.length_cons, hth]
                exact Prod.ext (by omega) (by omega)
          | x q2 =>
            cases r2 with
            | nil =>
              have hnil : parseExcOpsFuel fuel [QGate.x q2] = none := by cases fuel <;> rfl
              by_cases hc2 : q2.val = q1.val <;>
                simp [parseExcOpsFuel, hnil, scanFold, excFsmNx, hc2, excFsmValid]
            | cons g3 r3 =>
              cases g3 with
              | x _ | cnot _ _ _ | toffoli _ _ _ _ _ =>
                have hno : ∀ g, parseExcOpsFuel fuel (QGate.x q2 :: g :: r3) = none := fun _ => by cases fuel <;> rfl
                by_cases hc2 : q2.val = q1.val <;>
                  simp [parseExcOpsFuel, hno, scanFold, excFsmNx, hc2, (excFsm_dead c r3 t h).1, excFsmValid]
              | h q3 =>
                simp only [parseExcOpsFuel, scanFold, scanOut, excFsmNx, excFsmOut]
                by_cases hcond : q1 = q2 ∧ q2 = q3
                · rcases hcond with ⟨rfl, rfl⟩
                  have hsub := ih r3 (t + 1) (h + 2) (by simp at hlen; omega)
                  simp only [true_and, ↓reduceIte, List.nil_append]
                  cases hp : parseExcOpsFuel fuel r3 with
                  | none => rw [hp] at hsub; simpa using hsub
                  | some ops =>
                    rw [hp] at hsub
                    rcases hsub with ⟨hv, hout, hth⟩
                    refine ⟨hv, ?_, ?_⟩
                    · simp only [excAllOpsNG, E_append, ← hout, List.append_assoc]
                    · simp only [ExcitationCore.opsHCount, ExcOp.hCount, List.length_cons, hth]
                      exact Prod.ext (by omega) (by omega)
                · simp only [hcond, ↓reduceIte]
                  by_cases h2 : q2.val = q1.val
                  · have h3 : q3.val ≠ q1.val := fun e => hcond ⟨Fin.ext h2.symm, Fin.ext (h2.trans e.symm)⟩
                    simp only [h2, h3, ↓reduceIte]
                    rw [(excFsm_dead c r3 t h).1]; rfl
                  · simp only [h2, ↓reduceIte]
                    rw [(excFsm_dead c r3 t h).1]; rfl
          | toffoli a2 b2 d2 h2a h2b =>
            cases r2 with
            | nil =>
              have hnil : parseExcOpsFuel fuel [QGate.toffoli a2 b2 d2 h2a h2b] = none := by cases fuel <;> rfl
              by_cases hc2 : d2.val = q1.val <;>
                simp [parseExcOpsFuel, hnil, scanFold, excFsmNx, hc2, excFsmValid]
            | cons g3 r3 =>
              cases g3 with
              | x _ | cnot _ _ _ | toffoli _ _ _ _ _ =>
                have hno : ∀ g, parseExcOpsFuel fuel (QGate.toffoli a2 b2 d2 h2a h2b :: g :: r3) = none := fun _ => by cases fuel <;> rfl
                by_cases hc2 : d2.val = q1.val <;>
                  simp [parseExcOpsFuel, hno, scanFold, excFsmNx, hc2, (excFsm_dead c r3 t h).1, excFsmValid]
              | h q3 =>
                simp only [parseExcOpsFuel, scanFold, scanOut, excFsmNx, excFsmOut]
                by_cases hcond : q1 = d2 ∧ d2 = q3
                · rcases hcond with ⟨rfl, rfl⟩
                  have hsub := ih r3 (t + 1) (h + 2) (by simp at hlen; omega)
                  have haNe : a2.val ≠ q1.val := fun e => h2a (Fin.ext e)
                  have hbNe : b2.val ≠ q1.val := fun e => h2b (Fin.ext e)
                  simp only [true_and, ↓reduceIte, a2.isLt, b2.isLt, haNe, hbNe, ne_eq, not_false_eq_true, ↓reduceDIte, List.nil_append]
                  cases hp : parseExcOpsFuel fuel r3 with
                  | none => rw [hp] at hsub; simpa using hsub
                  | some ops =>
                    rw [hp] at hsub
                    rcases hsub with ⟨hv, hout, hth⟩
                    refine ⟨hv, ?_, ?_⟩
                    · simp only [excAllOpsNG, E_append, ← hout, List.append_assoc]
                    · simp only [ExcitationCore.opsHCount, ExcOp.hCount, List.length_cons, hth]
                      exact Prod.ext (by omega) (by omega)
                · simp only [hcond, ↓reduceIte]
                  by_cases h2 : d2.val = q1.val
                  · have h3 : q3.val ≠ q1.val := fun e => hcond ⟨Fin.ext h2.symm, Fin.ext (h2.trans e.symm)⟩
                    simp only [h2, h3, ↓reduceIte]
                    rw [(excFsm_dead c r3 t h).1]; rfl
                  · simp only [h2, ↓reduceIte]
                    rw [(excFsm_dead c r3 t h).1]; rfl
          | cnot a2 b2 h2 =>
            cases r2 with
            | nil =>
              have hnil : parseExcOpsFuel fuel [QGate.cnot a2 b2 h2] = none := by cases fuel <;> rfl
              simp only [parseExcOpsFuel, hnil, Option.map_none, scanFold, excFsmNx]; rfl
            | cons g3 r3 =>
              cases g3 with
              | x q3 =>
                have hno : parseExcOpsFuel fuel (QGate.cnot a2 b2 h2 :: QGate.x q3 :: r3) = none := by cases fuel <;> rfl
                simp only [parseExcOpsFuel, hno, Option.map_none, scanFold, excFsmNx]
                rw [(excFsm_dead c r3 t h).1]; rfl
              | toffoli a3 b3 d3 h3a h3b =>
                have hno : parseExcOpsFuel fuel (QGate.cnot a2 b2 h2 :: QGate.toffoli a3 b3 d3 h3a h3b :: r3) = none := by cases fuel <;> rfl
                simp only [parseExcOpsFuel, hno, Option.map_none, scanFold, excFsmNx]
                rw [(excFsm_dead c r3 t h).1]; rfl
              | h q3 =>
                simp only [parseExcOpsFuel, scanFold, scanOut, excFsmNx, excFsmOut]
                by_cases hcond : q1 = b2 ∧ b2 = q3
                · rcases hcond with ⟨rfl, rfl⟩
                  have hsub := ih r3 (t + 1) (h + 2) (by simp at hlen; omega)
                  have haNe : a2.val ≠ q1.val := fun e => h2 (Fin.ext e)
                  simp only [true_and, ↓reduceIte, a2.isLt, haNe, ne_eq, not_false_eq_true, ↓reduceDIte, List.nil_append]
                  cases hp : parseExcOpsFuel fuel r3 with
                  | none => rw [hp] at hsub; simpa using hsub
                  | some ops =>
                    rw [hp] at hsub
                    rcases hsub with ⟨hv, hout, hth⟩
                    refine ⟨hv, ?_, ?_⟩
                    · simp only [excAllOpsNG, E_append, ← hout, List.append_assoc]
                    · simp only [ExcitationCore.opsHCount, ExcOp.hCount, List.length_cons, hth]
                      exact Prod.ext (by omega) (by omega)
                · simp only [hcond, ↓reduceIte]
                  have hnot : ¬ (q1.val = b2.val ∧ b2.val = q3.val) := fun ⟨e1, e2⟩ => hcond ⟨Fin.ext e1, Fin.ext e2⟩
                  simp only [hnot, ↓reduceIte]
                  rw [(excFsm_dead c r3 t h).1]; rfl
              | cnot a3 b3 h3 =>
                have hsub := ih (QGate.cnot a2 b2 h2 :: QGate.cnot a3 b3 h3 :: r3) (t + 1) (h + 1) (by simp at hlen; omega)
                simp only [parseExcOpsFuel, scanFold, scanOut, excFsmNx, excFsmOut, List.nil_append] at hsub ⊢
                by_cases h32 : a3.val = b2.val ∧ b3.val = a2.val
                · simp only [h32.1, h32.2, true_and, ↓reduceIte, q1.isLt, ↓reduceDIte] at hsub ⊢
                  cases hp : parseExcOpsFuel fuel (QGate.cnot a2 b2 h2 :: QGate.cnot a3 b3 h3 :: r3) with
                  | none => rw [hp] at hsub; simpa using hsub
                  | some ops =>
                    rw [hp] at hsub
                    rcases hsub with ⟨hv, hout, hth⟩
                    refine ⟨hv, ?_, ?_⟩
                    · simp only [excAllOpsNG, E_append, List.append_assoc, ← hout]
                    · simp only [ExcitationCore.opsHCount, ExcOp.hCount, List.length_cons, hth]
                      exact Prod.ext (by omega) (by omega)
                · simp only [h32, ↓reduceIte] at hsub ⊢
                  cases hp : parseExcOpsFuel fuel (QGate.cnot a2 b2 h2 :: QGate.cnot a3 b3 h3 :: r3) with
                  | none => rw [(excFsm_dead c r3 t h).1]; rfl
                  | some ops =>
                    rw [hp] at hsub
                    rw [(excFsm_dead c r3 (t + 1) (h + 1)).1] at hsub
                    exact absurd hsub.1 (by simp [excFsmValid])


private theorem excDstEq {w : List OutSym} {s : Stmt NR} {ρ ρ1 ρ2 : Regs NR} {p q C : Nat} {o : List OutSym}
    (h : Runs w s ρ p ρ1 q C o) (heq : ρ1 = ρ2) : Runs w s ρ p ρ2 q C o :=
  heq ▸ h

private def excFsmReg {n : Nat} (c : QuantumCircuit n) (st : ExcFsmState) : Regs NR :=
  let (md, p1, p2, p3, t, h) := st
  setR (setR (setR (setR (setR (setR (EXCG c) excMD md) excP1 p1) excP2 p2) excP3 p3) excT t) excH h

private def excFsmInv {n : Nat} (c : QuantumCircuit n) (gs : List (QGate (Mexc c)))
    (st : ExcFsmState) : Prop :=
  let (md, p1, p2, p3, t, h) := st
  md ≤ 7 ∧
  ((md = 1 ∨ md = 2 ∨ md = 3 ∨ md = 4 ∨ md = 5 ∨ md = 6) → p1 < Mexc c) ∧
  ((md = 3 ∨ md = 4 ∨ md = 5 ∨ md = 6) → p2 < Mexc c) ∧
  ((md = 3 ∨ md = 4) → p3 < Mexc c) ∧
  (md = 3 → p2 ≠ p3) ∧
  (md = 4 → p2 ≠ p1 ∧ p3 ≠ p1) ∧
  ((md = 5 ∨ md = 6) → p1 ≠ p2) ∧
  ((md = 0 ∨ md = 7) → p1 = 0 ∧ p2 = 0 ∧ p3 = 0) ∧
  ((md = 1 ∨ md = 2) → p2 = 0 ∧ p3 = 0) ∧
  ((md = 5 ∨ md = 6) → p3 = 0) ∧
  t + gs.length + (if md = 1 then 1 else 0) ≤ Lexc c ∧
  h ≤ 2 * t

private theorem excFsmInv_pBounds {n : Nat} (c : QuantumCircuit n) {gs : List (QGate (Mexc c))}
    {md p1 p2 p3 t h B : Nat} (hInv : excFsmInv c gs (md, p1, p2, p3, t, h)) (hM : Mexc c ≤ B) :
    p1 ≤ B ∧ p2 ≤ B ∧ p3 ≤ B := by
  rcases hInv with ⟨hmd, hp1, hp2, hp3, _, _, _, h07, h12, h56z, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · by_cases hm : md = 0 ∨ md = 7
    · have := h07 hm; omega
    · have := hp1 (by omega); omega
  · by_cases hm : md = 0 ∨ md = 7
    · have := h07 hm; omega
    · by_cases hm1 : md = 1 ∨ md = 2
      · have := h12 hm1; omega
      · have := hp2 (by omega); omega
  · by_cases hm : md = 3 ∨ md = 4
    · have := hp3 hm; omega
    · by_cases hm0 : md = 0 ∨ md = 7
      · have := h07 hm0; omega
      · by_cases hm1 : md = 1 ∨ md = 2
        · have := h12 hm1; omega
        · have := h56z (by omega); omega

private theorem excFsmInv_nx {n : Nat} (c : QuantumCircuit n) (g : QGate (Mexc c))
    (gs : List (QGate (Mexc c))) (st : ExcFsmState) (hInv : excFsmInv c (g :: gs) st) :
    excFsmInv c gs (excFsmNx g st) := by
  rcases st with ⟨md, p1, p2, p3, t, h⟩
  rcases hInv with ⟨hmd, hp1, hp2, hp3, h3ne, h4ne, h56ne, h07, h12, h56z, ht, hh⟩
  simp only [List.length_cons] at ht
  cases g with
  | h q =>
    match md with
    | 0 => simp [excFsmNx, excFsmInv, q.isLt]; simp at ht; omega
    | 1 => simp [excFsmNx, excFsmInv, q.isLt]; simp at ht; omega
    | 2 => by_cases hq : q.val = p1 <;> (simp [excFsmNx, hq, excFsmInv]; simp at ht; omega)
    | 3 => by_cases hq : p1 = p3 ∧ p3 = q.val <;> (simp [excFsmNx, hq, excFsmInv]; simp at ht; omega)
    | 4 => by_cases hq : q.val = p1 <;> (simp [excFsmNx, hq, excFsmInv]; simp at ht; omega)
    | k + 5 => simp [excFsmNx, excFsmInv]; simp at ht; omega
  | x q =>
    match md with
    | 1 =>
      by_cases hq : q.val = p1
      · simp [excFsmNx, hq, excFsmInv, hp1 (Or.inl rfl)]; simp at ht; omega
      · simp [excFsmNx, hq, excFsmInv]; simp at ht; omega
    | 0 | k + 2 => simp [excFsmNx, excFsmInv]; simp at ht; omega
  | cnot a b hne =>
    have hneV : a.val ≠ b.val := fun e => hne (Fin.ext e)
    match md with
    | 0 => simp [excFsmNx, excFsmInv, a.isLt, b.isLt, hneV]; simp at ht; omega
    | 1 => simp [excFsmNx, excFsmInv, hp1 (Or.inl rfl), a.isLt, b.isLt, hneV]; simp at ht; omega
    | 3 =>
      by_cases hq : a.val = p3 ∧ b.val = p2
      · simp [excFsmNx, hq, excFsmInv]; simp at ht; omega
      · simp [excFsmNx, hq, excFsmInv]; simp at ht; omega
    | 5 =>
      by_cases hq : a.val = p2 ∧ b.val = p1
      · simp [excFsmNx, hq, excFsmInv, hp1 (by omega), hp2 (by omega), h56ne (Or.inl rfl)]; simp at ht; omega
      · simp [excFsmNx, hq, excFsmInv]; simp at ht; omega
    | 6 =>
      by_cases hq : a.val = p1 ∧ b.val = p2 <;> (simp [excFsmNx, hq, excFsmInv]; simp at ht; omega)
    | 2 | 4 | k + 7 => simp [excFsmNx, excFsmInv]; simp at ht; omega
  | toffoli a b d h1 h2 =>
    have h1V : a.val ≠ d.val := fun e => h1 (Fin.ext e)
    have h2V : b.val ≠ d.val := fun e => h2 (Fin.ext e)
    match md with
    | 1 =>
      by_cases hq : d.val = p1
      · simp [excFsmNx, hq, excFsmInv, hp1 (Or.inl rfl), a.isLt, b.isLt]; simp at ht; omega
      · simp [excFsmNx, hq, excFsmInv]; simp at ht; omega
    | 0 | k + 2 => simp [excFsmNx, excFsmInv]; simp at ht; omega

private def eExcEq (a b : Ex NR) : Ex NR := .add (.sub a b) (.sub b a)
private def eExcEq2 (a b c d : Ex NR) : Ex NR := .add (eExcEq a b) (eExcEq c d)

private def excDead : Stmt NR :=
  .seq (setE excMD (.const 7)) (.seq (clear excP1) (.seq (clear excP2) (clear excP3)))

private def excReset0 : Stmt NR :=
  .seq (clear excMD) (.seq (clear excP1) (.seq (clear excP2) (clear excP3)))

private def optEmit (emit : Bool) (s : Stmt NR) : Stmt NR := if emit then s else .skip

private def excStepX : Stmt NR :=
  ifE (eExcEq (.reg excMD) (.const 1))
    (ifE (eExcEq (.reg rG3) (.reg excP1)) (setE excMD (.const 2)) excDead)
    excDead

private def excStepT : Stmt NR :=
  ifE (eExcEq (.reg excMD) (.const 1))
    (ifE (eExcEq (.reg rG3) (.reg excP1))
      (.seq (setE excMD (.const 4)) (.seq (setE excP2 (.reg rG1)) (setE excP3 (.reg rG2))))
      excDead)
    excDead

private def excStepC (emit : Bool) : Stmt NR :=
  ifE (.reg excMD)
    (.seq (setE excMD (.const 5)) (.seq (setE excP1 (.reg rG1)) (setE excP2 (.reg rG3))))
    (ifE (eExcEq (.reg excMD) (.const 1))
      (.seq (setE excMD (.const 3)) (.seq (setE excP2 (.reg rG1)) (setE excP3 (.reg rG3))))
      (ifE (eExcEq (.reg excMD) (.const 3))
        (ifE (eExcEq2 (.reg rG1) (.reg excP3) (.reg rG3) (.reg excP2))
          (.seq (optEmit emit excEmitH)
            (.seq (.inc excT) (.seq (.inc excH)
              (.seq (setE excMD (.const 6))
                (.seq (setE excP1 (.reg rG3))
                  (.seq (setE excP2 (.reg rG1)) (clear excP3)))))))
          excDead)
        (ifE (eExcEq (.reg excMD) (.const 5))
          (ifE (eExcEq2 (.reg rG1) (.reg excP2) (.reg rG3) (.reg excP1))
            (setE excMD (.const 6)) excDead)
          (ifE (eExcEq (.reg excMD) (.const 6))
            (ifE (eExcEq2 (.reg rG1) (.reg excP1) (.reg rG3) (.reg excP2))
              (.seq (optEmit emit excEmitSwap) (.seq (.inc excT) excReset0))
              excDead)
            excDead))))

private def excStepH (emit : Bool) : Stmt NR :=
  ifE (.reg excMD)
    (.seq (setE excMD (.const 1)) (setE excP1 (.reg rG3)))
    (ifE (eExcEq (.reg excMD) (.const 1))
      (.seq (optEmit emit excEmitH) (.seq (.inc excT) (.seq (.inc excH) (setE excP1 (.reg rG3)))))
      (ifE (eExcEq (.reg excMD) (.const 2))
        (ifE (eExcEq (.reg rG3) (.reg excP1))
          (.seq (optEmit emit excEmitZ) (.seq (.inc excT) (.seq (.inc excH) (.seq (.inc excH) excReset0))))
          excDead)
        (ifE (eExcEq (.reg excMD) (.const 3))
          (ifE (eExcEq2 (.reg excP1) (.reg excP3) (.reg excP3) (.reg rG3))
            (.seq (optEmit emit excEmitCZ) (.seq (.inc excT) (.seq (.inc excH) (.seq (.inc excH) excReset0))))
            excDead)
          (ifE (eExcEq (.reg excMD) (.const 4))
            (ifE (eExcEq (.reg rG3) (.reg excP1))
              (.seq (optEmit emit excEmitCCZ) (.seq (.inc excT) (.seq (.inc excH) (.seq (.inc excH) excReset0))))
              excDead)
            excDead))))

private def excRewindHdr : Stmt NR :=
  .seq .rewind (.seq (readN excA1) (.seq (clear excA1) (.seq (readN excA1) (clear excA1))))

private def excEmitPass2 : Stmt NR :=
  .seq excRewindHdr
    (.seq (scan excStepX (excStepC true) excStepT (excStepH true))
      (.seq (ifE (eExcEq (.reg excMD) (.const 1))
              (.seq excEmitH (.seq (.inc excT) (.inc excH))) .skip)
            excReset0))

/-- Phase 4: Two-pass greedy FSM scanner emitting `excAllOpsNG c 0 (parseExcOps c.gates)`
    and leaving `excT = (parseExcOps c.gates).length`, `excH = opsHCount (parseExcOps c.gates)`. -/
def excEmitAllOps : Stmt NR :=
  .seq excRewindHdr
    (.seq (scan excStepX (excStepC false) excStepT (excStepH false))
      (.seq (ifE (.reg excMD) (.inc excW1)
              (ifE (eExcEq (.reg excMD) (.const 1)) (.inc excW1) .skip))
        (.seq excReset0
          (.seq (clear excT)
            (.seq (clear excH)
              (ifE (.reg excW1) .skip (.seq (.dec excW1) excEmitPass2)))))))

private theorem excFsmReg_clean {n : Nat} (c : QuantumCircuit n) (st : ExcFsmState) :
    Clean (excFsmReg c st) := by
  rcases st with ⟨md, p1, p2, p3, t, h⟩
  unfold excFsmReg
  exact ((((((EXCG_clean c).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _

private theorem excFsmReg_scan0 {n : Nat} (c : QuantumCircuit n) (st : ExcFsmState) :
    excFsmReg c st rFL = 0 ∧ excFsmReg c st rG1 = 0 ∧ excFsmReg c st rG2 = 0 ∧ excFsmReg c st rG3 = 0 := by
  rcases st with ⟨md, p1, p2, p3, t, h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [excFsmReg, setR_other]; exact EXCG_hi c _ (by decide)

private theorem excFsm_ctx {n : Nat} (c : QuantumCircuit n) (st : ExcFsmState) (τ : Regs NR)
    (hτ : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 → τ r = excFsmReg c st r) :
    ExcCtx c τ ∧ τ excI = 0 ∧ τ excIC = 0 ∧ τ excJ = 0 ∧ τ excJC = 0 := by
  rcases st with ⟨md, p1, p2, p3, t, h⟩
  have hG : ∀ r : Rg, r.val ≤ 18 → τ r = EXCG c r := fun r hr => by
    have hns : r ≠ rFL ∧ r ≠ rG1 ∧ r ≠ rG2 ∧ r ≠ rG3 ∧
               r ≠ excMD ∧ r ≠ excP1 ∧ r ≠ excP2 ∧ r ≠ excP3 ∧ r ≠ excT ∧ r ≠ excH := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals intro e; subst e; revert hr; decide
    rw [hτ r hns.1 hns.2.1 hns.2.2.1 hns.2.2.2.1]
    simp [excFsmReg, setR_other _ _ hns.2.2.2.2.1, setR_other _ _ hns.2.2.2.2.2.1,
      setR_other _ _ hns.2.2.2.2.2.2.1, setR_other _ _ hns.2.2.2.2.2.2.2.1,
      setR_other _ _ hns.2.2.2.2.2.2.2.2.1, setR_other _ _ hns.2.2.2.2.2.2.2.2.2]
  have hc : Clean τ := fun s hs => by
    have hns : s ≠ rFL ∧ s ≠ rG1 ∧ s ≠ rG2 ∧ s ≠ rG3 := by revert s hs; decide
    rw [hτ s hns.1 hns.2.1 hns.2.2.1 hns.2.2.2]
    exact excFsmReg_clean c _ s hs
  have hz : ∀ r : Rg, r ≠ rFL → r ≠ rG1 → r ≠ rG2 → r ≠ rG3 →
      r ≠ excMD → r ≠ excP1 → r ≠ excP2 → r ≠ excP3 → r ≠ excT → r ≠ excH → 19 ≤ r.val → τ r = 0 :=
    fun r e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 hr => by
      rw [hτ r e1 e2 e3 e4]
      simp [excFsmReg, setR_other _ _ e5, setR_other _ _ e6, setR_other _ _ e7,
        setR_other _ _ e8, setR_other _ _ e9, setR_other _ _ e10]
      exact EXCG_hi c r hr
  refine ⟨⟨hG, hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals exact hz _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem excDead_spec {w : List OutSym} (B : Nat) (τ : Regs NR) (p : Nat)
    (hc : Clean τ) (hmd : τ excMD ≤ B) (hp1 : τ excP1 ≤ B) (hp2 : τ excP2 ≤ B) (hp3 : τ excP3 ≤ B)
    (hB : 10 ≤ B) :
    Runs w excDead τ p (setR (setR (setR (setR τ excMD 7) excP1 0) excP2 0) excP3 0) p (cb B 200 2) [] := by
  have h1 := setE_spec (w := w) B excMD (by decide) (.const 7) (by decide) τ p hc (by simp [Ex.AllLe]; omega) hmd
  have h2 := clear_spec (w := w) excP1 (setR τ excMD 7) p
  have h3 := clear_spec (w := w) excP2 (setR (setR τ excMD 7) excP1 0) p
  have h4 := clear_spec (w := w) excP3 (setR (setR (setR τ excMD 7) excP1 0) excP2 0) p
  refine ((h1.seq (h2.seq (h3.seq h4))).mono ?_).out (by simp)
  have hv1 : setR τ excMD 7 excP1 = τ excP1 := setR_other _ _ (by decide)
  have hv2 : setR (setR τ excMD 7) excP1 0 excP2 = τ excP2 := by simp (disch := decide) only [setR_other]
  have hv3 : setR (setR (setR τ excMD 7) excP1 0) excP2 0 excP3 = τ excP3 := by simp (disch := decide) only [setR_other]
  rw [hv1, hv2, hv3]
  have hlin1 : 18 * B + 6 ≤ cb B 30 2 :=
    Nat.le_trans (cb_lin (B := B) 18 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have h1c : cb B ((Ex.const 7 : Ex NR).cc + 20) (max (Ex.const 7 : Ex NR).dd 1) ≤ cb B 100 2 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  unfold cb at hlin1 h1c ⊢; omega

private theorem excReset0_spec {w : List OutSym} (B : Nat) (τ : Regs NR) (p : Nat)
    (hmd : τ excMD ≤ B) (hp1 : τ excP1 ≤ B) (hp2 : τ excP2 ≤ B) (hp3 : τ excP3 ≤ B) :
    Runs w excReset0 τ p (setR (setR (setR (setR τ excMD 0) excP1 0) excP2 0) excP3 0) p (cb B 100 2) [] := by
  have h1 := clear_spec (w := w) excMD τ p
  have h2 := clear_spec (w := w) excP1 (setR τ excMD 0) p
  have h3 := clear_spec (w := w) excP2 (setR (setR τ excMD 0) excP1 0) p
  have h4 := clear_spec (w := w) excP3 (setR (setR (setR τ excMD 0) excP1 0) excP2 0) p
  refine ((h1.seq (h2.seq (h3.seq h4))).mono ?_).out (by simp)
  have hv1 : setR τ excMD 0 excP1 = τ excP1 := setR_other _ _ (by decide)
  have hv2 : setR (setR τ excMD 0) excP1 0 excP2 = τ excP2 := by simp (disch := decide) only [setR_other]
  have hv3 : setR (setR (setR τ excMD 0) excP1 0) excP2 0 excP3 = τ excP3 := by simp (disch := decide) only [setR_other]
  rw [hv1, hv2, hv3]
  have hlin1 : 24 * B + 8 ≤ cb B 40 2 :=
    Nat.le_trans (cb_lin (B := B) 24 8 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at hlin1 ⊢; omega

private theorem excRewindHdr_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat) (hp : p ≤ B)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w excRewindHdr (EXCG c) p (EXCG c) (encodeHeader c.ancillas c.output.val).length (cb B 2000 3) [] := by
  intro w
  have hc := EXCG_clean c
  have hA1z : EXCG c excA1 = 0 := EXCG_hi c excA1 (by decide)
  have hOut : c.output.val ≤ n + c.ancillas := Nat.le_of_lt c.output.isLt
  have hEnc : w = encodeHeader c.ancillas c.output.val ++ encodeQuantumGates c.gates := rfl
  have hHdr : encodeHeader c.ancillas c.output.val =
      encodeNat c.ancillas ++ OutSym.sep :: (encodeNat c.output.val ++ OutSym.sep :: []) := by
    simp [encodeHeader]
  have hRw : Runs w .rewind (EXCG c) p (EXCG c) 0 (p + 2) [] :=
    ⟨p + 2, Nat.le_refl _, Exec.rewind _ _⟩
  have hR1 := readN_spec (w := w) B excA1 (by decide) (EXCG c) hc hA1z []
    (encodeNat c.output.val ++ OutSym.sep :: encodeQuantumGates c.gates) c.ancillas
    (by rw [hEnc, hHdr]; simp [List.append_assoc]) (by omega)
  simp only [List.length_nil] at hR1
  have hCl1 := clear_spec (w := w) excA1 (setR (EXCG c) excA1 c.ancillas) (0 + (encodeNat c.ancillas).length + 1)
  rw [setR_setR, setR_of_eq _ _ _ hA1z] at hCl1
  have hR2 := readN_spec (w := w) B excA1 (by decide) (EXCG c) hc hA1z
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by rw [hEnc, hHdr]; simp [List.append_assoc]) (by omega)
  have hCl2 := clear_spec (w := w) excA1 (setR (EXCG c) excA1 c.output.val)
    ((encodeNat c.ancillas ++ [OutSym.sep]).length + (encodeNat c.output.val).length + 1)
  rw [setR_setR, setR_of_eq _ _ _ hA1z] at hCl2
  have hp1 : 0 + (encodeNat c.ancillas).length + 1 = (encodeNat c.ancillas ++ [OutSym.sep]).length := by simp
  have hp2 : (encodeNat c.ancillas ++ [OutSym.sep]).length + (encodeNat c.output.val).length + 1 =
      (encodeHeader c.ancillas c.output.val).length := by simp [encodeHeader]; omega
  rw [hp1] at hR1 hCl1
  rw [hp2] at hR2 hCl2
  refine ((hRw.seq (hR1.seq (hCl1.seq (hR2.seq hCl2)))).mono ?_).out (by simp)
  have hd2 := cb_d (B := B) (c := 200) (d := 2) (d' := 3) (by decide)
  have hlin : 13 * B + 6 ≤ cb B 20 3 :=
    Nat.le_trans (cb_lin (B := B) 13 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  simp only [setR_same]; unfold cb at hd2 hlin ⊢; omega

private theorem excStepX_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (gs : List (QGate (Mexc c))) (st : ExcFsmState) (q : Fin (Mexc c)) (p : Nat)
    (hInv : excFsmInv c (.x q :: gs) st)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs w excStepX (setR (setR (excFsmReg c st) rFL 1) rG3 q.val) p
      (setR (setR (excFsmReg c (excFsmNx (.x q) st)) rFL 1) rG3 q.val) p (cb B 1000000 5) [] := by
  rcases st with ⟨md, p1, p2, p3, t, h⟩
  have ⟨hp1B, hp2B, hp3B⟩ := excFsmInv_pBounds c (B := B) hInv (by unfold Mexc; omega)
  rcases hInv with ⟨hmd, hp1, hp2, hp3, _, _, _, h07, h12, h56z, _, _⟩
  let τ := setR (setR (excFsmReg c (md, p1, p2, p3, t, h)) rFL 1) rG3 q.val
  have hc : Clean τ := ((excFsmReg_clean c _).setR _ (by decide) _).setR _ (by decide) _
  have hMDv : τ excMD = md := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hP1v : τ excP1 = p1 := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hP2v : τ excP2 = p2 := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hP3v : τ excP3 = p3 := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hG3v : τ rG3 = q.val := by simp [τ, setR_same]
  have hDead : Runs w excDead τ p (setR (setR (excFsmReg c (7, 0, 0, 0, t, h)) rFL 1) rG3 q.val) p (cb B 200 2) [] := by
    refine excDstEq (excDead_spec (w := w) B τ p hc (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
    funext r
    by_cases h1 : r = rG3; · subst h1; simp (disch := decide) only [τ, setR_other, setR_same]
    by_cases h2 : r = rFL; · subst h2; simp (disch := decide) only [τ, setR_other, setR_same]
    by_cases h3 : r = excP3; · subst h3; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases h4 : r = excP2; · subst h4; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases h5 : r = excP1; · subst h5; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases h6 : r = excMD; · subst h6; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases hH'' : r = excH; · subst hH''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
    by_cases hT'' : r = excT; · subst hT''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
    simp [τ, excFsmReg, setR_other _ _ hH'', setR_other _ _ hT'', setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5, setR_other _ _ h6]
  have hIf := ifE_spec (w := w) B (eExcEq (.reg excMD) (.const 1)) _ _ τ
    (setR (setR (excFsmReg c (excFsmNx (.x q) (md, p1, p2, p3, t, h))) rFL 1) rG3 q.val) p p (cb B 2000 2) []
    (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
    (by decide) (by decide)
    (by simp [eExcEq, Ex.AllLe, Ex.eval, hMDv]; omega)
    (fun hz => by
      have hm1 : md = 1 := by simp [eExcEq, Ex.eval, hMDv] at hz; omega
      subst hm1
      have hIf2 := ifE_spec (w := w) B (eExcEq (.reg rG3) (.reg excP1)) _ _ τ
        (setR (setR (excFsmReg c (excFsmNx (.x q) (1, p1, p2, p3, t, h))) rFL 1) rG3 q.val) p p (cb B 500 2) []
        (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
        (by decide) (by decide)
        (by simp [eExcEq, Ex.AllLe, Ex.eval, hG3v, hP1v]; have := q.isLt; unfold Mexc at this; omega)
        (fun hz2 => by
          have hq : q.val = p1 := by simp [eExcEq, Ex.eval, hG3v, hP1v] at hz2; omega
          have h12z := h12 (Or.inl rfl)
          have hs := setE_spec (w := w) B excMD (by decide) (.const 2) (by decide) τ p hc
            (by simp [Ex.AllLe]; omega) (by omega)
          refine excDstEq (hs.mono (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))) ?_
          rw [show excFsmNx (.x q) (1, p1, p2, p3, t, h) = (2, p1, 0, 0, t, h) by simp [excFsmNx, hq]]; simp only [Ex.eval]
          funext r
          by_cases h1 : r = rG3; · subst h1; simp (disch := decide) only [τ, setR_other, setR_same]
          by_cases h2 : r = rFL; · subst h2; simp (disch := decide) only [τ, setR_other, setR_same]
          by_cases h3 : r = excMD; · subst h3; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
          by_cases h4 : r = excP2; · subst h4; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same, h12z.1]
          by_cases h5 : r = excP3; · subst h5; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same, h12z.2]
          by_cases h6 : r = excP1; · subst h6; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
          by_cases hH'' : r = excH; · subst hH''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
          by_cases hT'' : r = excT; · subst hT''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
          simp [τ, excFsmReg, setR_other _ _ hH'', setR_other _ _ hT'', setR_other _ _ h6, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5])
        (fun hnz2 => by
          have hq : q.val ≠ p1 := by simp [eExcEq, Ex.eval, hG3v, hP1v] at hnz2; omega
          simp only [excFsmNx, hq, ↓reduceIte]
          exact hDead.mono (cb_c (by decide)))
      have hcc : cb B (eExcEq (.reg rG3) (.reg excP1)).cc (eExcEq (.reg rG3) (.reg excP1)).dd ≤ cb B 500 2 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have hlin2 : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
      exact hIf2.mono (by unfold cb at hcc hlin2 ⊢; omega))
    (fun hnz => by
      have hmne : md ≠ 1 := by simp [eExcEq, Ex.eval, hMDv] at hnz; omega
      have hnx : excFsmNx (.x q) (md, p1, p2, p3, t, h) = (7, 0, 0, 0, t, h) := by
        cases md with | zero => rfl | succ k => cases k with | zero => contradiction | succ _ => rfl
      rw [hnx]; exact hDead.mono (cb_c (by decide)))
  have hcc : cb B (eExcEq (.reg excMD) (.const 1)).cc (eExcEq (.reg excMD) (.const 1)).dd ≤ cb B 500 5 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hd2 := cb_d (B := B) (c := 2000) (d := 2) (d' := 5) (by decide)
  have hlin5 : 6 * B + 6 ≤ cb B 12 5 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  exact hIf.mono (by unfold cb at hcc hd2 hlin5 ⊢; omega)

private theorem excStepT_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (gs : List (QGate (Mexc c))) (st : ExcFsmState) (a b d : Fin (Mexc c)) (h1 : a ≠ d) (h2 : b ≠ d) (p : Nat)
    (hInv : excFsmInv c (.toffoli a b d h1 h2 :: gs) st)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs w excStepT (setR (setR (setR (setR (excFsmReg c st) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val) p
      (setR (setR (setR (setR (excFsmReg c (excFsmNx (.toffoli a b d h1 h2) st)) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val) p
      (cb B 1000000 5) [] := by
  rcases st with ⟨md, p1, p2, p3, t, h⟩
  have ⟨hp1B, hp2B, hp3B⟩ := excFsmInv_pBounds c (B := B) hInv (by unfold Mexc; omega)
  rcases hInv with ⟨hmd, hp1, hp2, hp3, _, _, _, h07, h12, h56z, _, _⟩
  let τ := setR (setR (setR (setR (excFsmReg c (md, p1, p2, p3, t, h)) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val
  have hc : Clean τ := ((((excFsmReg_clean c _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hMDv : τ excMD = md := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hP1v : τ excP1 = p1 := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hP2v : τ excP2 = p2 := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hP3v : τ excP3 = p3 := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hG1v : τ rG1 = a.val := by simp (disch := decide) only [τ, setR_other, setR_same]
  have hG2v : τ rG2 = b.val := by simp (disch := decide) only [τ, setR_other, setR_same]
  have hG3v : τ rG3 = d.val := by simp [τ, setR_same]
  have hDead : Runs w excDead τ p (setR (setR (setR (setR (excFsmReg c (7, 0, 0, 0, t, h)) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val) p (cb B 200 2) [] := by
    refine excDstEq (excDead_spec (w := w) B τ p hc (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
    funext r
    by_cases h1' : r = rG3; · subst h1'; simp (disch := decide) only [τ, setR_other, setR_same]
    by_cases h2' : r = rG2; · subst h2'; simp (disch := decide) only [τ, setR_other, setR_same]
    by_cases h3' : r = rG1; · subst h3'; simp (disch := decide) only [τ, setR_other, setR_same]
    by_cases h4' : r = rFL; · subst h4'; simp (disch := decide) only [τ, setR_other, setR_same]
    by_cases h5' : r = excP3; · subst h5'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases h6' : r = excP2; · subst h6'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases h7' : r = excP1; · subst h7'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases h8' : r = excMD; · subst h8'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases hH'' : r = excH; · subst hH''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
    by_cases hT'' : r = excT; · subst hT''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
    simp [τ, excFsmReg, setR_other _ _ hH'', setR_other _ _ hT'', setR_other _ _ h1', setR_other _ _ h2', setR_other _ _ h3', setR_other _ _ h4',
      setR_other _ _ h5', setR_other _ _ h6', setR_other _ _ h7', setR_other _ _ h8']
  have hIf := ifE_spec (w := w) B (eExcEq (.reg excMD) (.const 1)) _ _ τ
    (setR (setR (setR (setR (excFsmReg c (excFsmNx (.toffoli a b d h1 h2) (md, p1, p2, p3, t, h))) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val)
    p p (cb B 2000 2) []
    (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
    (by decide) (by decide)
    (by simp [eExcEq, Ex.AllLe, Ex.eval, hMDv]; omega)
    (fun hz => by
      have hm1 : md = 1 := by simp [eExcEq, Ex.eval, hMDv] at hz; omega
      subst hm1
      have hIf2 := ifE_spec (w := w) B (eExcEq (.reg rG3) (.reg excP1)) _ _ τ
        (setR (setR (setR (setR (excFsmReg c (excFsmNx (.toffoli a b d h1 h2) (1, p1, p2, p3, t, h))) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val)
        p p (cb B 1000 2) []
        (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
        (by decide) (by decide)
        (by simp [eExcEq, Ex.AllLe, Ex.eval, hG3v, hP1v]; have := d.isLt; unfold Mexc at this; omega)
        (fun hz2 => by
          have hd : d.val = p1 := by simp [eExcEq, Ex.eval, hG3v, hP1v] at hz2; omega
          have hs1 := setE_spec (w := w) B excMD (by decide) (.const 4) (by decide) τ p hc (by simp [Ex.AllLe]; omega) (by omega)
          have hs2 := setE_spec (w := w) B excP2 (by decide) (.reg rG1) (by decide) (setR τ excMD 4) p (hc.setR _ (by decide) _)
            (by simp (disch := decide) only [Ex.AllLe, setR_other, hG1v]; have := a.isLt; unfold Mexc at this; omega)
            (by simp (disch := decide) only [setR_other, hP2v]; omega)
          have hs3 := setE_spec (w := w) B excP3 (by decide) (.reg rG2) (by decide)
            (setR (setR τ excMD 4) excP2 (Ex.eval (setR τ excMD 4) (.reg rG1))) p
            ((hc.setR _ (by decide) _).setR _ (by decide) _)
            (by simp (disch := decide) only [Ex.AllLe, setR_other, hG2v]; have := b.isLt; unfold Mexc at this; omega)
            (by simp (disch := decide) only [setR_other, hP3v]; omega)
          refine excDstEq (((hs1.seq (hs2.seq hs3)).mono ?_).out (by simp)) ?_
          · have c1 : cb B ((Ex.const 4 : Ex NR).cc + 20) (max (Ex.const 4 : Ex NR).dd 1) ≤ cb B 200 2 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have c2 : cb B ((Ex.reg rG1 : Ex NR).cc + 20) (max (Ex.reg rG1 : Ex NR).dd 1) ≤ cb B 200 2 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have c3 : cb B ((Ex.reg rG2 : Ex NR).cc + 20) (max (Ex.reg rG2 : Ex NR).dd 1) ≤ cb B 200 2 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            unfold cb at c1 c2 c3 ⊢; omega
          · rw [show excFsmNx (.toffoli a b d h1 h2) (1, p1, p2, p3, t, h) = (4, p1, a.val, b.val, t, h) by simp [excFsmNx, hd]]; simp only [Ex.eval]
            funext r
            by_cases h1' : r = rG3; · subst h1'; simp (disch := decide) only [τ, setR_other, setR_same]
            by_cases h2' : r = rG2; · subst h2'; simp (disch := decide) only [τ, setR_other, setR_same]
            by_cases h3' : r = rG1; · subst h3'; simp (disch := decide) only [τ, setR_other, setR_same]
            by_cases h4' : r = rFL; · subst h4'; simp (disch := decide) only [τ, setR_other, setR_same]
            by_cases h5' : r = excP3; · subst h5'; simp (disch := decide) only [excFsmReg, setR_other, setR_same, hG2v]
            by_cases h6' : r = excP2; · subst h6'; simp (disch := decide) only [excFsmReg, setR_other, setR_same, hG1v]
            by_cases h7' : r = excMD; · subst h7'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
            by_cases h8' : r = excP1; · subst h8'; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
            by_cases hH'' : r = excH; · subst hH''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
            by_cases hT'' : r = excT; · subst hT''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
            simp [τ, excFsmReg, setR_other _ _ hH'', setR_other _ _ hT'', setR_other _ _ h8', setR_other _ _ h1', setR_other _ _ h2', setR_other _ _ h3', setR_other _ _ h4',
              setR_other _ _ h5', setR_other _ _ h6', setR_other _ _ h7'])
        (fun hnz2 => by
          have hd : d.val ≠ p1 := by simp [eExcEq, Ex.eval, hG3v, hP1v] at hnz2; omega
          simp only [excFsmNx, hd, ↓reduceIte]
          exact hDead.mono (cb_c (by decide)))
      have hcc : cb B (eExcEq (.reg rG3) (.reg excP1)).cc (eExcEq (.reg rG3) (.reg excP1)).dd ≤ cb B 500 2 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have hlin2 : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
      exact hIf2.mono (by unfold cb at hcc hlin2 ⊢; omega))
    (fun hnz => by
      have hmne : md ≠ 1 := by simp [eExcEq, Ex.eval, hMDv] at hnz; omega
      have hnx : excFsmNx (.toffoli a b d h1 h2) (md, p1, p2, p3, t, h) = (7, 0, 0, 0, t, h) := by
        cases md with | zero => rfl | succ k => cases k with | zero => contradiction | succ _ => rfl
      rw [hnx]; exact hDead.mono (cb_c (by decide)))
  have hcc : cb B (eExcEq (.reg excMD) (.const 1)).cc (eExcEq (.reg excMD) (.const 1)).dd ≤ cb B 500 5 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hd2 := cb_d (B := B) (c := 2000) (d := 2) (d' := 5) (by decide)
  have hlin5 : 6 * B + 6 ≤ cb B 12 5 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  exact hIf.mono (by unfold cb at hcc hd2 hlin5 ⊢; omega)

private theorem excStepC_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B : Nat) (emit : Bool)
    (gs : List (QGate (Mexc c))) (st : ExcFsmState) (a b : Fin (Mexc c)) (hne : a ≠ b) (p : Nat)
    (hInv : excFsmInv c (.cnot a b hne :: gs) st)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs w (excStepC emit) (setR (setR (setR (excFsmReg c st) rFL 1) rG1 a.val) rG3 b.val) p
      (setR (setR (setR (excFsmReg c (excFsmNx (.cnot a b hne) st)) rFL 1) rG1 a.val) rG3 b.val) p
      (cb B 1000000 5) (if emit then excFsmOut c (.cnot a b hne) st else []) := by
  rcases st with ⟨md, p1, p2, p3, t, h⟩
  have ⟨hp1B, hp2B, hp3B⟩ := excFsmInv_pBounds c (B := B) hInv (by unfold Mexc; omega)
  rcases hInv with ⟨hmd, hp1, hp2, hp3, h3ne, h4ne, h56ne, h07, h12, h56z, ht, hh⟩
  simp only [List.length_cons] at ht
  let τ := setR (setR (setR (excFsmReg c (md, p1, p2, p3, t, h)) rFL 1) rG1 a.val) rG3 b.val
  have hctx := excFsm_ctx c (md, p1, p2, p3, t, h) τ (fun r e1 e2 _ e4 => by simp [τ, setR_other _ _ e4, setR_other _ _ e2, setR_other _ _ e1])
  have hc : Clean τ := hctx.1.2.1
  have hMDv : τ excMD = md := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hP1v : τ excP1 = p1 := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hP2v : τ excP2 = p2 := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hP3v : τ excP3 = p3 := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hTv : τ excT = t := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hHv : τ excH = h := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hG1v : τ rG1 = a.val := by simp (disch := decide) only [τ, setR_other, setR_same]
  have hG3v : τ rG3 = b.val := by simp [τ, setR_same]
  have hDead : Runs w excDead τ p (setR (setR (setR (excFsmReg c (7, 0, 0, 0, t, h)) rFL 1) rG1 a.val) rG3 b.val) p (cb B 200 2) [] := by
    refine excDstEq (excDead_spec (w := w) B τ p hc (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
    funext r
    by_cases h1' : r = rG3; · subst h1'; simp (disch := decide) only [τ, setR_other, setR_same]
    by_cases h2' : r = rG1; · subst h2'; simp (disch := decide) only [τ, setR_other, setR_same]
    by_cases h3' : r = rFL; · subst h3'; simp (disch := decide) only [τ, setR_other, setR_same]
    by_cases h4' : r = excP3; · subst h4'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases h5' : r = excP2; · subst h5'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases h6' : r = excP1; · subst h6'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases h7' : r = excMD; · subst h7'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases hH'' : r = excH; · subst hH''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
    by_cases hT'' : r = excT; · subst hT''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
    simp [τ, excFsmReg, setR_other _ _ hH'', setR_other _ _ hT'', setR_other _ _ h1', setR_other _ _ h2', setR_other _ _ h3',
      setR_other _ _ h4', setR_other _ _ h5', setR_other _ _ h6', setR_other _ _ h7']
  have hC2 : cb B 200 2 ≤ cb B 800000 5 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hccEq : ∀ e : Ex NR, e.cc ≤ 500 → e.dd ≤ 2 → cb B e.cc e.dd ≤ cb B 1000 5 := fun e h1' h2' =>
    Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
  have hlin5 : 6 * B + 6 ≤ cb B 12 5 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hIf0 := ifE_spec (w := w) B (.reg excMD) _ _ τ
    (setR (setR (setR (excFsmReg c (excFsmNx (.cnot a b hne) (md, p1, p2, p3, t, h))) rFL 1) rG1 a.val) rG3 b.val)
    p p (cb B 960000 5) (if emit then excFsmOut c (.cnot a b hne) (md, p1, p2, p3, t, h) else [])
    (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
    (by decide) (by decide) (by simp [Ex.AllLe, hMDv]; omega)
    (fun hz0 => by
      have hm0 : md = 0 := by simpa [Ex.eval, hMDv] using hz0
      subst hm0
      have h0z := h07 (Or.inl rfl)
      have hs1 := setE_spec (w := w) B excMD (by decide) (.const 5) (by decide) τ p hc (by simp [Ex.AllLe]; omega) (by omega)
      have hs2 := setE_spec (w := w) B excP1 (by decide) (.reg rG1) (by decide) (setR τ excMD 5) p (hc.setR _ (by decide) _)
        (by simp (disch := decide) only [Ex.AllLe, setR_other, hG1v]; have := a.isLt; unfold Mexc at this; omega)
        (by simp (disch := decide) only [setR_other, hP1v]; omega)
      have hs3 := setE_spec (w := w) B excP2 (by decide) (.reg rG3) (by decide)
        (setR (setR τ excMD 5) excP1 (Ex.eval (setR τ excMD 5) (.reg rG1))) p
        ((hc.setR _ (by decide) _).setR _ (by decide) _)
        (by simp (disch := decide) only [Ex.AllLe, setR_other, hG3v]; have := b.isLt; unfold Mexc at this; omega)
        (by simp (disch := decide) only [setR_other, hP2v]; omega)
      refine excDstEq (((hs1.seq (hs2.seq hs3)).mono ?_).out (by simp [excFsmOut])) ?_
      · have d1 : cb B ((Ex.const 5 : Ex NR).cc + 20) (max (Ex.const 5 : Ex NR).dd 1) ≤ cb B 1000 5 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        have d2 : cb B ((Ex.reg rG1 : Ex NR).cc + 20) (max (Ex.reg rG1 : Ex NR).dd 1) ≤ cb B 1000 5 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        have d3 : cb B ((Ex.reg rG3 : Ex NR).cc + 20) (max (Ex.reg rG3 : Ex NR).dd 1) ≤ cb B 1000 5 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        unfold cb at d1 d2 d3 ⊢; omega
      · simp only [excFsmNx, Ex.eval]
        funext r
        by_cases h1' : r = rG3; · subst h1'; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h2' : r = rG1; · subst h2'; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h3' : r = rFL; · subst h3'; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h4' : r = excP3; · subst h4'; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same, h0z.2.2]
        by_cases h5' : r = excP2; · subst h5'; simp (disch := decide) only [excFsmReg, setR_other, setR_same, hG3v]
        by_cases h6' : r = excP1; · subst h6'; simp (disch := decide) only [excFsmReg, setR_other, setR_same, hG1v]
        by_cases h7' : r = excMD; · subst h7'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
        by_cases hH'' : r = excH; · subst hH''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
        by_cases hT'' : r = excT; · subst hT''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
        simp [τ, excFsmReg, setR_other _ _ hH'', setR_other _ _ hT'', setR_other _ _ h1', setR_other _ _ h2', setR_other _ _ h3',
          setR_other _ _ h4', setR_other _ _ h5', setR_other _ _ h6', setR_other _ _ h7'])
    (fun hnz0 => by
      have hmne0 : md ≠ 0 := by simpa [Ex.eval, hMDv] using hnz0
      have hIf1 := ifE_spec (w := w) B (eExcEq (.reg excMD) (.const 1)) _ _ τ
        (setR (setR (setR (excFsmReg c (excFsmNx (.cnot a b hne) (md, p1, p2, p3, t, h))) rFL 1) rG1 a.val) rG3 b.val)
        p p (cb B 920000 5) (if emit then excFsmOut c (.cnot a b hne) (md, p1, p2, p3, t, h) else [])
        (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
        (by decide) (by decide) (by simp [eExcEq, Ex.AllLe, Ex.eval, hMDv]; omega)
        (fun hz1 => by
          have hm1 : md = 1 := by simp [eExcEq, Ex.eval, hMDv] at hz1; omega
          subst hm1
          have hs1 := setE_spec (w := w) B excMD (by decide) (.const 3) (by decide) τ p hc (by simp [Ex.AllLe]; omega) (by omega)
          have hs2 := setE_spec (w := w) B excP2 (by decide) (.reg rG1) (by decide) (setR τ excMD 3) p (hc.setR _ (by decide) _)
            (by simp (disch := decide) only [Ex.AllLe, setR_other, hG1v]; have := a.isLt; unfold Mexc at this; omega)
            (by simp (disch := decide) only [setR_other, hP2v]; omega)
          have hs3 := setE_spec (w := w) B excP3 (by decide) (.reg rG3) (by decide)
            (setR (setR τ excMD 3) excP2 (Ex.eval (setR τ excMD 3) (.reg rG1))) p
            ((hc.setR _ (by decide) _).setR _ (by decide) _)
            (by simp (disch := decide) only [Ex.AllLe, setR_other, hG3v]; have := b.isLt; unfold Mexc at this; omega)
            (by simp (disch := decide) only [setR_other, hP3v]; omega)
          refine excDstEq (((hs1.seq (hs2.seq hs3)).mono ?_).out (by simp [excFsmOut])) ?_
          · have d1 : cb B ((Ex.const 3 : Ex NR).cc + 20) (max (Ex.const 3 : Ex NR).dd 1) ≤ cb B 1000 5 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have d2 : cb B ((Ex.reg rG1 : Ex NR).cc + 20) (max (Ex.reg rG1 : Ex NR).dd 1) ≤ cb B 1000 5 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have d3 : cb B ((Ex.reg rG3 : Ex NR).cc + 20) (max (Ex.reg rG3 : Ex NR).dd 1) ≤ cb B 1000 5 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            unfold cb at d1 d2 d3 ⊢; omega
          · simp only [excFsmNx, Ex.eval]
            funext r
            by_cases h1' : r = rG3; · subst h1'; simp (disch := decide) only [τ, setR_other, setR_same]
            by_cases h2' : r = rG1; · subst h2'; simp (disch := decide) only [τ, setR_other, setR_same]
            by_cases h3' : r = rFL; · subst h3'; simp (disch := decide) only [τ, setR_other, setR_same]
            by_cases h4' : r = excP3; · subst h4'; simp (disch := decide) only [excFsmReg, setR_other, setR_same, hG3v]
            by_cases h5' : r = excP2; · subst h5'; simp (disch := decide) only [excFsmReg, setR_other, setR_same, hG1v]
            by_cases h6' : r = excMD; · subst h6'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
            by_cases h7' : r = excP1; · subst h7'; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
            by_cases hH'' : r = excH; · subst hH''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
            by_cases hT'' : r = excT; · subst hT''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
            simp [τ, excFsmReg, setR_other _ _ hH'', setR_other _ _ hT'', setR_other _ _ h7', setR_other _ _ h1', setR_other _ _ h2', setR_other _ _ h3',
              setR_other _ _ h4', setR_other _ _ h5', setR_other _ _ h6'])
        (fun hnz1 => by
          have hmne1 : md ≠ 1 := by simp [eExcEq, Ex.eval, hMDv] at hnz1; omega
          have hIf3 := ifE_spec (w := w) B (eExcEq (.reg excMD) (.const 3)) _ _ τ
            (setR (setR (setR (excFsmReg c (excFsmNx (.cnot a b hne) (md, p1, p2, p3, t, h))) rFL 1) rG1 a.val) rG3 b.val)
            p p (cb B 880000 5) (if emit then excFsmOut c (.cnot a b hne) (md, p1, p2, p3, t, h) else [])
            (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
            (by decide) (by decide) (by simp [eExcEq, Ex.AllLe, Ex.eval, hMDv]; omega)
            (fun hz3 => by
              have hm3 : md = 3 := by simp [eExcEq, Ex.eval, hMDv] at hz3; omega
              subst hm3
              have hIf3c := ifE_spec (w := w) B (eExcEq2 (.reg rG1) (.reg excP3) (.reg rG3) (.reg excP2)) _ _ τ
                (setR (setR (setR (excFsmReg c (excFsmNx (.cnot a b hne) (3, p1, p2, p3, t, h))) rFL 1) rG1 a.val) rG3 b.val)
                p p (cb B 860000 5) (if emit then excFsmOut c (.cnot a b hne) (3, p1, p2, p3, t, h) else [])
                (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
                (by decide) (by decide)
                (by simp [eExcEq2, eExcEq, Ex.AllLe, Ex.eval, hG1v, hG3v, hP2v, hP3v]; have := a.isLt; have := b.isLt; unfold Mexc at *; omega)
                (fun hzc => by
                  have hcond : a.val = p3 ∧ b.val = p2 := by simp [eExcEq2, eExcEq, Ex.eval, hG1v, hG3v, hP2v, hP3v] at hzc; omega
                  have hp1Lt : p1 < Mexc c := hp1 (by omega)
                  have htLt : τ excT < Lexc c := by rw [hTv]; simp at ht; omega
                  have hEmit : Runs w (optEmit emit excEmitH) τ p τ p (cb B 750000 5)
                      (if emit then excFsmOut c (.cnot a b hne) (3, p1, p2, p3, t, h) else []) := by
                    cases emit with
                    | false => exact ⟨0, Nat.zero_le _, Exec.skip _ _⟩
                    | true =>
                      simp only [optEmit, ↓reduceIte, excFsmOut, hcond, and_self, hp1Lt, ↓reduceDIte]
                      have hh := excEmitH_spec (w := w) c B ⟨p1, hp1Lt⟩ τ p hctx.1 hctx.2.1 hctx.2.2.1 hctx.2.2.2.1 hctx.2.2.2.2 htLt hP1v hB
                      simpa [hTv] using hh
                  have hiT : Runs w (.inc excT) τ p (setR τ excT (t + 1)) p 1 [] := by
                    have := Runs.inc (w := w) excT τ p; rwa [hTv] at this
                  let τ1 := setR τ excT (t + 1)
                  have hiH : Runs w (.inc excH) τ1 p (setR τ1 excH (h + 1)) p 1 [] := by
                    have := Runs.inc (w := w) excH τ1 p; simpa [τ1, setR_other _ _ (by decide : excH ≠ excT), hHv] using this
                  let τ2 := setR τ1 excH (h + 1)
                  have hc2 : Clean τ2 := (hc.setR _ (by decide) _).setR _ (by decide) _
                  have hs1 := setE_spec (w := w) B excMD (by decide) (.const 6) (by decide) τ2 p hc2 (by simp [Ex.AllLe]; omega)
                    (by simp (disch := decide) only [τ2, τ1, setR_other, hMDv]; omega)
                  let τ3 := setR τ2 excMD 6
                  have hs2 := setE_spec (w := w) B excP1 (by decide) (.reg rG3) (by decide) τ3 p (hc2.setR _ (by decide) _)
                    (by simp (disch := decide) only [Ex.AllLe, τ3, τ2, τ1, setR_other, hG3v]; have := b.isLt; unfold Mexc at this; omega)
                    (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hP1v]; omega)
                  let τ4 := setR τ3 excP1 b.val
                  have hs2' : Runs w (setE excP1 (.reg rG3)) τ3 p τ4 p (cb B ((Ex.reg rG3 : Ex NR).cc + 20) (max (Ex.reg rG3 : Ex NR).dd 1)) [] := by
                    simpa [τ4, τ3, τ2, τ1, Ex.eval, setR_other _ _ (by decide : rG3 ≠ excMD), setR_other _ _ (by decide : rG3 ≠ excH), setR_other _ _ (by decide : rG3 ≠ excT), hG3v] using hs2
                  have hs3 := setE_spec (w := w) B excP2 (by decide) (.reg rG1) (by decide) τ4 p ((hc2.setR _ (by decide) _).setR _ (by decide) _)
                    (by simp (disch := decide) only [Ex.AllLe, τ4, τ3, τ2, τ1, setR_other, hG1v]; have := a.isLt; unfold Mexc at this; omega)
                    (by simp (disch := decide) only [τ4, τ3, τ2, τ1, setR_other, hP2v]; omega)
                  let τ5 := setR τ4 excP2 a.val
                  have hs3' : Runs w (setE excP2 (.reg rG1)) τ4 p τ5 p (cb B ((Ex.reg rG1 : Ex NR).cc + 20) (max (Ex.reg rG1 : Ex NR).dd 1)) [] := by
                    simpa [τ5, τ4, τ3, τ2, τ1, Ex.eval, setR_other _ _ (by decide : rG1 ≠ excP1), setR_other _ _ (by decide : rG1 ≠ excMD), setR_other _ _ (by decide : rG1 ≠ excH), setR_other _ _ (by decide : rG1 ≠ excT), hG1v] using hs3
                  have hcl := clear_spec (w := w) excP3 τ5 p
                  refine excDstEq (((hEmit.seq (hiT.seq (hiH.seq (hs1.seq (hs2'.seq (hs3'.seq hcl)))))).mono ?_).out (by simp)) ?_
                  · have d1 : cb B ((Ex.const 6 : Ex NR).cc + 20) (max (Ex.const 6 : Ex NR).dd 1) ≤ cb B 1000 5 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                    have d2 : cb B ((Ex.reg rG3 : Ex NR).cc + 20) (max (Ex.reg rG3 : Ex NR).dd 1) ≤ cb B 1000 5 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                    have d3 : cb B ((Ex.reg rG1 : Ex NR).cc + 20) (max (Ex.reg rG1 : Ex NR).dd 1) ≤ cb B 1000 5 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                    have hcl5 : 6 * τ5 excP3 + 2 ≤ cb B 1000 5 :=
                      Nat.le_trans (cb_lin (B := B) 6 2 (by simp (disch := decide) only [τ5, τ4, τ3, τ2, τ1, setR_other, hP3v]; omega))
                        (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                    have h1p : 2 ≤ cb B 2 5 := by unfold cb; have := one_le_pw B 5; omega
                    unfold cb at d1 d2 d3 hcl5 h1p ⊢; omega
                  · rw [show excFsmNx (.cnot a b hne) (3, p1, p2, p3, t, h) = (6, b.val, a.val, 0, t + 1, h + 1) by simp [excFsmNx, hcond]]
                    funext r
                    by_cases h1' : r = rG3; · subst h1'; simp (disch := decide) only [τ5, τ4, τ3, τ2, τ1, τ, setR_other, setR_same]
                    by_cases h2' : r = rG1; · subst h2'; simp (disch := decide) only [τ5, τ4, τ3, τ2, τ1, τ, setR_other, setR_same]
                    by_cases h3' : r = rFL; · subst h3'; simp (disch := decide) only [τ5, τ4, τ3, τ2, τ1, τ, setR_other, setR_same]
                    by_cases h4' : r = excP3; · subst h4'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
                    by_cases h5' : r = excP2; · subst h5'; simp (disch := decide) only [τ5, excFsmReg, setR_other, setR_same]
                    by_cases h6' : r = excP1; · subst h6'; simp (disch := decide) only [τ5, τ4, excFsmReg, setR_other, setR_same]
                    by_cases h7' : r = excMD; · subst h7'; simp (disch := decide) only [τ5, τ4, τ3, excFsmReg, setR_other, setR_same]
                    by_cases h8' : r = excH; · subst h8'; simp (disch := decide) only [τ5, τ4, τ3, τ2, excFsmReg, setR_other, setR_same]
                    by_cases h9' : r = excT; · subst h9'; simp (disch := decide) only [τ5, τ4, τ3, τ2, τ1, excFsmReg, setR_other, setR_same]
                    simp [τ5, τ4, τ3, τ2, τ1, τ, excFsmReg, setR_other _ _ h1', setR_other _ _ h2', setR_other _ _ h3',
                      setR_other _ _ h4', setR_other _ _ h5', setR_other _ _ h6', setR_other _ _ h7', setR_other _ _ h8', setR_other _ _ h9'])
                (fun hnzc => by
                  have hcond : ¬ (a.val = p3 ∧ b.val = p2) := by simp [eExcEq2, eExcEq, Ex.eval, hG1v, hG3v, hP2v, hP3v] at hnzc; omega
                  simp only [excFsmNx, excFsmOut, hcond, ↓reduceIte, ↓reduceDIte, ite_self]
                  exact hDead.mono (Nat.le_trans hC2 (cb_c (by decide))))
              have hcc := hccEq (eExcEq2 (.reg rG1) (.reg excP3) (.reg rG3) (.reg excP2)) (by decide) (by decide)
              exact hIf3c.mono (by unfold cb at hcc hlin5 ⊢; omega))
            (fun hnz3 => by
              have hmne3 : md ≠ 3 := by simp [eExcEq, Ex.eval, hMDv] at hnz3; omega
              have hIf5 := ifE_spec (w := w) B (eExcEq (.reg excMD) (.const 5)) _ _ τ
                (setR (setR (setR (excFsmReg c (excFsmNx (.cnot a b hne) (md, p1, p2, p3, t, h))) rFL 1) rG1 a.val) rG3 b.val)
                p p (cb B 800000 5) (if emit then excFsmOut c (.cnot a b hne) (md, p1, p2, p3, t, h) else [])
                (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
                (by decide) (by decide) (by simp [eExcEq, Ex.AllLe, Ex.eval, hMDv]; omega)
                (fun hz5 => by
                  have hm5 : md = 5 := by simp [eExcEq, Ex.eval, hMDv] at hz5; omega
                  subst hm5
                  have hIf5c := ifE_spec (w := w) B (eExcEq2 (.reg rG1) (.reg excP2) (.reg rG3) (.reg excP1)) _ _ τ
                    (setR (setR (setR (excFsmReg c (excFsmNx (.cnot a b hne) (5, p1, p2, p3, t, h))) rFL 1) rG1 a.val) rG3 b.val)
                    p p (cb B 2000 5) []
                    (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
                    (by decide) (by decide)
                    (by simp [eExcEq2, eExcEq, Ex.AllLe, Ex.eval, hG1v, hG3v, hP1v, hP2v]; have := a.isLt; have := b.isLt; unfold Mexc at *; omega)
                    (fun hzc => by
                      have hcond : a.val = p2 ∧ b.val = p1 := by simp [eExcEq2, eExcEq, Ex.eval, hG1v, hG3v, hP1v, hP2v] at hzc; omega
                      have hs := setE_spec (w := w) B excMD (by decide) (.const 6) (by decide) τ p hc (by simp [Ex.AllLe]; omega) (by omega)
                      refine excDstEq (hs.mono (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))) ?_
                      rw [show excFsmNx (.cnot a b hne) (5, p1, p2, p3, t, h) = (6, p1, p2, 0, t, h) by simp [excFsmNx, hcond]]; simp only [Ex.eval]
                      funext r
                      by_cases h1' : r = rG3; · subst h1'; simp (disch := decide) only [τ, setR_other, setR_same]
                      by_cases h2' : r = rG1; · subst h2'; simp (disch := decide) only [τ, setR_other, setR_same]
                      by_cases h3' : r = rFL; · subst h3'; simp (disch := decide) only [τ, setR_other, setR_same]
                      by_cases h4' : r = excMD; · subst h4'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
                      by_cases h5' : r = excP3; · subst h5'; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same, h56z (Or.inl rfl)]
                      by_cases h6' : r = excP2; · subst h6'; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
                      by_cases h7' : r = excP1; · subst h7'; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
                      by_cases hH'' : r = excH; · subst hH''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
                      by_cases hT'' : r = excT; · subst hT''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
                      simp [τ, excFsmReg, setR_other _ _ hH'', setR_other _ _ hT'', setR_other _ _ h7', setR_other _ _ h6', setR_other _ _ h1', setR_other _ _ h2', setR_other _ _ h3', setR_other _ _ h4', setR_other _ _ h5'])
                    (fun hnzc => by
                      have hcond : ¬ (a.val = p2 ∧ b.val = p1) := by simp [eExcEq2, eExcEq, Ex.eval, hG1v, hG3v, hP1v, hP2v] at hnzc; omega
                      simp only [excFsmNx, hcond, ↓reduceIte]
                      exact hDead.mono (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
                  have hcc := hccEq (eExcEq2 (.reg rG1) (.reg excP2) (.reg rG3) (.reg excP1)) (by decide) (by decide)
                  exact (hIf5c.mono (by unfold cb at hcc hlin5 ⊢; omega)).out (by simp [excFsmOut]))
                (fun hnz5 => by
                  have hmne5 : md ≠ 5 := by simp [eExcEq, Ex.eval, hMDv] at hnz5; omega
                  have hIf6 := ifE_spec (w := w) B (eExcEq (.reg excMD) (.const 6)) _ _ τ
                    (setR (setR (setR (excFsmReg c (excFsmNx (.cnot a b hne) (md, p1, p2, p3, t, h))) rFL 1) rG1 a.val) rG3 b.val)
                    p p (cb B 700000 5) (if emit then excFsmOut c (.cnot a b hne) (md, p1, p2, p3, t, h) else [])
                    (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
                    (by decide) (by decide) (by simp [eExcEq, Ex.AllLe, Ex.eval, hMDv]; omega)
                    (fun hz6 => by
                      have hm6 : md = 6 := by simp [eExcEq, Ex.eval, hMDv] at hz6; omega
                      subst hm6
                      have hIf6c := ifE_spec (w := w) B (eExcEq2 (.reg rG1) (.reg excP1) (.reg rG3) (.reg excP2)) _ _ τ
                        (setR (setR (setR (excFsmReg c (excFsmNx (.cnot a b hne) (6, p1, p2, p3, t, h))) rFL 1) rG1 a.val) rG3 b.val)
                        p p (cb B 600000 5) (if emit then excFsmOut c (.cnot a b hne) (6, p1, p2, p3, t, h) else [])
                        (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
                        (by decide) (by decide)
                        (by simp [eExcEq2, eExcEq, Ex.AllLe, Ex.eval, hG1v, hG3v, hP1v, hP2v]; have := a.isLt; have := b.isLt; unfold Mexc at *; omega)
                        (fun hzc => by
                          have hcond : a.val = p1 ∧ b.val = p2 := by simp [eExcEq2, eExcEq, Ex.eval, hG1v, hG3v, hP1v, hP2v] at hzc; omega
                          have htLt : τ excT < Lexc c := by rw [hTv]; simp at ht; omega
                          have hEmit : Runs w (optEmit emit excEmitSwap) τ p τ p (cb B 120000 5)
                              (if emit then excFsmOut c (.cnot a b hne) (6, p1, p2, p3, t, h) else []) := by
                            cases emit with
                            | false => exact ⟨0, Nat.zero_le _, Exec.skip _ _⟩
                            | true =>
                              simp only [optEmit, ↓reduceIte, excFsmOut, hcond, and_self, ↓reduceDIte]
                              have hh := excEmitSwap_spec (w := w) c B a b hne τ p hctx.1 hctx.2.1 hctx.2.2.1 hctx.2.2.2.1 hctx.2.2.2.2 htLt (by omega) (by omega) hB
                              simpa [hTv] using hh
                          have hiT : Runs w (.inc excT) τ p (setR τ excT (t + 1)) p 1 [] := by
                            have := Runs.inc (w := w) excT τ p; rwa [hTv] at this
                          let τ1 := setR τ excT (t + 1)
                          have hr0 := excReset0_spec (w := w) B τ1 p
                            (by simp (disch := decide) only [τ1, setR_other, hMDv]; omega)
                            (by simp (disch := decide) only [τ1, setR_other, hP1v]; omega)
                            (by simp (disch := decide) only [τ1, setR_other, hP2v]; omega)
                            (by simp (disch := decide) only [τ1, setR_other, hP3v]; omega)
                          refine excDstEq (((hEmit.seq (hiT.seq hr0)).mono ?_).out (by simp)) ?_
                          · have d100 := cb_d (B := B) (c := 100) (d := 2) (d' := 5) (by decide)
                            have h1p : 1 ≤ cb B 1 5 := by unfold cb; have := one_le_pw B 5; omega
                            unfold cb at d100 h1p ⊢; omega
                          · rw [show excFsmNx (.cnot a b hne) (6, p1, p2, p3, t, h) = (0, 0, 0, 0, t + 1, h) by simp [excFsmNx, hcond]]
                            funext r
                            by_cases h1' : r = rG3; · subst h1'; simp (disch := decide) only [τ1, τ, setR_other, setR_same]
                            by_cases h2' : r = rG1; · subst h2'; simp (disch := decide) only [τ1, τ, setR_other, setR_same]
                            by_cases h3' : r = rFL; · subst h3'; simp (disch := decide) only [τ1, τ, setR_other, setR_same]
                            by_cases h4' : r = excP3; · subst h4'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
                            by_cases h5' : r = excP2; · subst h5'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
                            by_cases h6' : r = excP1; · subst h6'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
                            by_cases h7' : r = excMD; · subst h7'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
                            by_cases h8' : r = excT; · subst h8'; simp (disch := decide) only [τ1, excFsmReg, setR_other, setR_same]
                            by_cases hH'' : r = excH; · subst hH''; simp (disch := decide) only [τ1, τ, excFsmReg, setR_other, setR_same]
                            simp [τ1, τ, excFsmReg, setR_other _ _ hH'', setR_other _ _ h1', setR_other _ _ h2', setR_other _ _ h3',
                              setR_other _ _ h4', setR_other _ _ h5', setR_other _ _ h6', setR_other _ _ h7', setR_other _ _ h8'])
                        (fun hnzc => by
                          have hcond : ¬ (a.val = p1 ∧ b.val = p2) := by simp [eExcEq2, eExcEq, Ex.eval, hG1v, hG3v, hP1v, hP2v] at hnzc; omega
                          simp only [excFsmNx, excFsmOut, hcond, ↓reduceIte, ↓reduceDIte, ite_self]
                          exact hDead.mono (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
                      have hcc := hccEq (eExcEq2 (.reg rG1) (.reg excP1) (.reg rG3) (.reg excP2)) (by decide) (by decide)
                      exact hIf6c.mono (by unfold cb at hcc hlin5 ⊢; omega))
                    (fun hnz6 => by
                      have hmne6 : md ≠ 6 := by simp [eExcEq, Ex.eval, hMDv] at hnz6; omega
                      have hnx : excFsmNx (.cnot a b hne) (md, p1, p2, p3, t, h) = (7, 0, 0, 0, t, h) ∧
                                 excFsmOut c (.cnot a b hne) (md, p1, p2, p3, t, h) = [] := by
                        match md with
                        | 0 | 1 | 3 | 5 | 6 => omega
                        | 2 | 4 | _ + 7 => exact ⟨rfl, rfl⟩
                      rw [hnx.1, hnx.2]; simp only [ite_self]
                      exact hDead.mono (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
                  have hcc := hccEq (eExcEq (.reg excMD) (.const 6)) (by decide) (by decide)
                  exact hIf6.mono (by unfold cb at hcc hlin5 ⊢; omega))
              have hcc := hccEq (eExcEq (.reg excMD) (.const 5)) (by decide) (by decide)
              exact hIf5.mono (by unfold cb at hcc hlin5 ⊢; omega))
          have hcc := hccEq (eExcEq (.reg excMD) (.const 3)) (by decide) (by decide)
          exact hIf3.mono (by unfold cb at hcc hlin5 ⊢; omega))
      have hcc := hccEq (eExcEq (.reg excMD) (.const 1)) (by decide) (by decide)
      exact hIf1.mono (by unfold cb at hcc hlin5 ⊢; omega))
  have hcc := hccEq (.reg excMD) (by decide) (by decide)
  exact hIf0.mono (by unfold cb at hcc hlin5 ⊢; omega)

private theorem excStepH_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B : Nat) (emit : Bool)
    (gs : List (QGate (Mexc c))) (st : ExcFsmState) (q : Fin (Mexc c)) (p : Nat)
    (hInv : excFsmInv c (.h q :: gs) st)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs w (excStepH emit) (setR (setR (excFsmReg c st) rFL 1) rG3 q.val) p
      (setR (setR (excFsmReg c (excFsmNx (.h q) st)) rFL 1) rG3 q.val) p
      (cb B 1000000 5) (if emit then excFsmOut c (.h q) st else []) := by
  rcases st with ⟨md, p1, p2, p3, t, h⟩
  have ⟨hp1B, hp2B, hp3B⟩ := excFsmInv_pBounds c (B := B) hInv (by unfold Mexc; omega)
  rcases hInv with ⟨hmd, hp1, hp2, hp3, h3ne, h4ne, h56ne, h07, h12, h56z, ht, hh⟩
  simp only [List.length_cons] at ht
  let τ := setR (setR (excFsmReg c (md, p1, p2, p3, t, h)) rFL 1) rG3 q.val
  have hctx := excFsm_ctx c (md, p1, p2, p3, t, h) τ (fun r e1 _ _ e4 => by simp [τ, setR_other _ _ e4, setR_other _ _ e1])
  have hc : Clean τ := hctx.1.2.1
  have hMDv : τ excMD = md := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hP1v : τ excP1 = p1 := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hP2v : τ excP2 = p2 := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hP3v : τ excP3 = p3 := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hTv : τ excT = t := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hHv : τ excH = h := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hG3v : τ rG3 = q.val := by simp [τ, setR_same]
  have hDead : Runs w excDead τ p (setR (setR (excFsmReg c (7, 0, 0, 0, t, h)) rFL 1) rG3 q.val) p (cb B 200 2) [] := by
    refine excDstEq (excDead_spec (w := w) B τ p hc (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
    funext r
    by_cases h1' : r = rG3; · subst h1'; simp (disch := decide) only [τ, setR_other, setR_same]
    by_cases h2' : r = rFL; · subst h2'; simp (disch := decide) only [τ, setR_other, setR_same]
    by_cases h3' : r = excP3; · subst h3'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases h4' : r = excP2; · subst h4'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases h5' : r = excP1; · subst h5'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases h6' : r = excMD; · subst h6'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases hH'' : r = excH; · subst hH''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
    by_cases hT'' : r = excT; · subst hT''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
    simp [τ, excFsmReg, setR_other _ _ hH'', setR_other _ _ hT'', setR_other _ _ h1', setR_other _ _ h2', setR_other _ _ h3',
      setR_other _ _ h4', setR_other _ _ h5', setR_other _ _ h6']
  have hccEq : ∀ e : Ex NR, e.cc ≤ 500 → e.dd ≤ 2 → cb B e.cc e.dd ≤ cb B 1000 5 := fun e h1' h2' =>
    Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
  have hlin5 : 6 * B + 6 ≤ cb B 12 5 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hFinish2 : Runs w (.seq (.inc excT) (.seq (.inc excH) (.seq (.inc excH) excReset0))) τ p
      (setR (setR (excFsmReg c (0, 0, 0, 0, t + 1, h + 2)) rFL 1) rG3 q.val) p (cb B 200 5) [] := by
    have hiT : Runs w (.inc excT) τ p (setR τ excT (t + 1)) p 1 [] := by
      have := Runs.inc (w := w) excT τ p; rwa [hTv] at this
    let τ1 := setR τ excT (t + 1)
    have hiH1 : Runs w (.inc excH) τ1 p (setR τ1 excH (h + 1)) p 1 [] := by
      have := Runs.inc (w := w) excH τ1 p; simpa [τ1, setR_other _ _ (by decide : excH ≠ excT), hHv] using this
    let τ2 := setR τ1 excH (h + 1)
    have hiH2 : Runs w (.inc excH) τ2 p (setR τ2 excH (h + 2)) p 1 [] := by
      have := Runs.inc (w := w) excH τ2 p; simpa [τ2, setR_same] using this
    let τ3 := setR τ2 excH (h + 2)
    have hr0 := excReset0_spec (w := w) B τ3 p
      (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hMDv]; omega)
      (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hP1v]; omega)
      (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hP2v]; omega)
      (by simp (disch := decide) only [τ3, τ2, τ1, setR_other, hP3v]; omega)
    refine excDstEq (((hiT.seq (hiH1.seq (hiH2.seq hr0))).mono ?_).out (by simp)) ?_
    · have d100 := cb_d (B := B) (c := 100) (d := 2) (d' := 5) (by decide)
      have h3p : 3 ≤ cb B 3 5 := by unfold cb; have := one_le_pw B 5; omega
      unfold cb at d100 h3p ⊢; omega
    · funext r
      by_cases h1' : r = rG3; · subst h1'; simp (disch := decide) only [τ3, τ2, τ1, τ, setR_other, setR_same]
      by_cases h2' : r = rFL; · subst h2'; simp (disch := decide) only [τ3, τ2, τ1, τ, setR_other, setR_same]
      by_cases h3' : r = excP3; · subst h3'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
      by_cases h4' : r = excP2; · subst h4'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
      by_cases h5' : r = excP1; · subst h5'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
      by_cases h6' : r = excMD; · subst h6'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
      by_cases h7' : r = excH; · subst h7'; simp (disch := decide) only [τ3, excFsmReg, setR_other, setR_same]
      by_cases h8' : r = excT; · subst h8'; simp (disch := decide) only [τ3, τ2, τ1, excFsmReg, setR_other, setR_same]
      simp [τ3, τ2, τ1, τ, excFsmReg, setR_other _ _ h1', setR_other _ _ h2', setR_other _ _ h3',
        setR_other _ _ h4', setR_other _ _ h5', setR_other _ _ h6', setR_other _ _ h7', setR_other _ _ h8']
  have hIf0 := ifE_spec (w := w) B (.reg excMD) _ _ τ
    (setR (setR (excFsmReg c (excFsmNx (.h q) (md, p1, p2, p3, t, h))) rFL 1) rG3 q.val)
    p p (cb B 980000 5) (if emit then excFsmOut c (.h q) (md, p1, p2, p3, t, h) else [])
    (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
    (by decide) (by decide) (by simp [Ex.AllLe, hMDv]; omega)
    (fun hz0 => by
      have hm0 : md = 0 := by simpa [Ex.eval, hMDv] using hz0
      subst hm0
      have h0z := h07 (Or.inl rfl)
      have hs1 := setE_spec (w := w) B excMD (by decide) (.const 1) (by decide) τ p hc (by simp [Ex.AllLe]; omega) (by omega)
      have hs2 := setE_spec (w := w) B excP1 (by decide) (.reg rG3) (by decide) (setR τ excMD 1) p (hc.setR _ (by decide) _)
        (by simp (disch := decide) only [Ex.AllLe, setR_other, hG3v]; have := q.isLt; unfold Mexc at this; omega)
        (by simp (disch := decide) only [setR_other, hP1v]; omega)
      refine excDstEq (((hs1.seq hs2).mono ?_).out (by simp [excFsmOut])) ?_
      · have d1 : cb B ((Ex.const 1 : Ex NR).cc + 20) (max (Ex.const 1 : Ex NR).dd 1) ≤ cb B 1000 5 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        have d2 : cb B ((Ex.reg rG3 : Ex NR).cc + 20) (max (Ex.reg rG3 : Ex NR).dd 1) ≤ cb B 1000 5 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        unfold cb at d1 d2 ⊢; omega
      · simp only [excFsmNx, Ex.eval]
        funext r
        by_cases h1' : r = rG3; · subst h1'; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h2' : r = rFL; · subst h2'; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h3' : r = excP3; · subst h3'; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same, h0z.2.2]
        by_cases h4' : r = excP2; · subst h4'; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same, h0z.2.1]
        by_cases h5' : r = excP1; · subst h5'; simp (disch := decide) only [excFsmReg, setR_other, setR_same, hG3v]
        by_cases h6' : r = excMD; · subst h6'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
        by_cases hH'' : r = excH; · subst hH''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
        by_cases hT'' : r = excT; · subst hT''; simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
        simp [τ, excFsmReg, setR_other _ _ hH'', setR_other _ _ hT'', setR_other _ _ h1', setR_other _ _ h2', setR_other _ _ h3',
          setR_other _ _ h4', setR_other _ _ h5', setR_other _ _ h6'])
    (fun hnz0 => by
      have hmne0 : md ≠ 0 := by simpa [Ex.eval, hMDv] using hnz0
      have hIf1 := ifE_spec (w := w) B (eExcEq (.reg excMD) (.const 1)) _ _ τ
        (setR (setR (excFsmReg c (excFsmNx (.h q) (md, p1, p2, p3, t, h))) rFL 1) rG3 q.val)
        p p (cb B 960000 5) (if emit then excFsmOut c (.h q) (md, p1, p2, p3, t, h) else [])
        (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
        (by decide) (by decide) (by simp [eExcEq, Ex.AllLe, Ex.eval, hMDv]; omega)
        (fun hz1 => by
          have hm1 : md = 1 := by simp [eExcEq, Ex.eval, hMDv] at hz1; omega
          subst hm1
          have h12z := h12 (Or.inl rfl)
          have hp1Lt : p1 < Mexc c := hp1 (Or.inl rfl)
          have htLt : τ excT < Lexc c := by rw [hTv]; simp at ht; omega
          have hEmit : Runs w (optEmit emit excEmitH) τ p τ p (cb B 750000 5)
              (if emit then excFsmOut c (.h q) (1, p1, p2, p3, t, h) else []) := by
            cases emit with
            | false => exact ⟨0, Nat.zero_le _, Exec.skip _ _⟩
            | true =>
              simp only [optEmit, ↓reduceIte, excFsmOut, hp1Lt, ↓reduceDIte]
              have hh := excEmitH_spec (w := w) c B ⟨p1, hp1Lt⟩ τ p hctx.1 hctx.2.1 hctx.2.2.1 hctx.2.2.2.1 hctx.2.2.2.2 htLt hP1v hB
              simpa [hTv] using hh
          have hiT : Runs w (.inc excT) τ p (setR τ excT (t + 1)) p 1 [] := by
            have := Runs.inc (w := w) excT τ p; rwa [hTv] at this
          let τ1 := setR τ excT (t + 1)
          have hiH : Runs w (.inc excH) τ1 p (setR τ1 excH (h + 1)) p 1 [] := by
            have := Runs.inc (w := w) excH τ1 p; simpa [τ1, setR_other _ _ (by decide : excH ≠ excT), hHv] using this
          let τ2 := setR τ1 excH (h + 1)
          have hs := setE_spec (w := w) B excP1 (by decide) (.reg rG3) (by decide) τ2 p
            ((hc.setR _ (by decide) _).setR _ (by decide) _)
            (by simp (disch := decide) only [Ex.AllLe, τ2, τ1, setR_other, hG3v]; have := q.isLt; unfold Mexc at this; omega)
            (by simp (disch := decide) only [τ2, τ1, setR_other, hP1v]; omega)
          refine excDstEq (((hEmit.seq (hiT.seq (hiH.seq hs))).mono ?_).out (by simp)) ?_
          · have d1 : cb B ((Ex.reg rG3 : Ex NR).cc + 20) (max (Ex.reg rG3 : Ex NR).dd 1) ≤ cb B 1000 5 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have h2p : 2 ≤ cb B 2 5 := by unfold cb; have := one_le_pw B 5; omega
            unfold cb at d1 h2p ⊢; omega
          · simp only [excFsmNx, Ex.eval]
            funext r
            by_cases h1' : r = rG3; · subst h1'; simp (disch := decide) only [τ2, τ1, τ, setR_other, setR_same]
            by_cases h2' : r = rFL; · subst h2'; simp (disch := decide) only [τ2, τ1, τ, setR_other, setR_same]
            by_cases h3' : r = excP3; · subst h3'; simp (disch := decide) only [τ2, τ1, τ, excFsmReg, setR_other, setR_same, h12z.2]
            by_cases h4' : r = excP2; · subst h4'; simp (disch := decide) only [τ2, τ1, τ, excFsmReg, setR_other, setR_same, h12z.1]
            by_cases h5' : r = excP1; · subst h5'; simp (disch := decide) only [τ2, τ1, excFsmReg, setR_other, setR_same, hG3v]
            by_cases h6' : r = excH; · subst h6'; simp (disch := decide) only [τ2, excFsmReg, setR_other, setR_same]
            by_cases h7' : r = excT; · subst h7'; simp (disch := decide) only [τ2, τ1, excFsmReg, setR_other, setR_same]
            by_cases h8' : r = excMD; · subst h8'; simp (disch := decide) only [τ2, τ1, τ, excFsmReg, setR_other, setR_same]
            simp [τ2, τ1, τ, excFsmReg, setR_other _ _ h8', setR_other _ _ h1', setR_other _ _ h2', setR_other _ _ h3',
              setR_other _ _ h4', setR_other _ _ h5', setR_other _ _ h6', setR_other _ _ h7'])
        (fun hnz1 => by
          have hmne1 : md ≠ 1 := by simp [eExcEq, Ex.eval, hMDv] at hnz1; omega
          have hIf2 := ifE_spec (w := w) B (eExcEq (.reg excMD) (.const 2)) _ _ τ
            (setR (setR (excFsmReg c (excFsmNx (.h q) (md, p1, p2, p3, t, h))) rFL 1) rG3 q.val)
            p p (cb B 940000 5) (if emit then excFsmOut c (.h q) (md, p1, p2, p3, t, h) else [])
            (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
            (by decide) (by decide) (by simp [eExcEq, Ex.AllLe, Ex.eval, hMDv]; omega)
            (fun hz2 => by
              have hm2 : md = 2 := by simp [eExcEq, Ex.eval, hMDv] at hz2; omega
              subst hm2
              have hIf2c := ifE_spec (w := w) B (eExcEq (.reg rG3) (.reg excP1)) _ _ τ
                (setR (setR (excFsmReg c (excFsmNx (.h q) (2, p1, p2, p3, t, h))) rFL 1) rG3 q.val)
                p p (cb B 750000 5) (if emit then excFsmOut c (.h q) (2, p1, p2, p3, t, h) else [])
                (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
                (by decide) (by decide) (by simp [eExcEq, Ex.AllLe, Ex.eval, hG3v, hP1v]; have := q.isLt; unfold Mexc at this; omega)
                (fun hzc => by
                  have hcond : q.val = p1 := by simp [eExcEq, Ex.eval, hG3v, hP1v] at hzc; omega
                  have htLt : τ excT < Lexc c := by rw [hTv]; simp at ht; omega
                  have hEmit : Runs w (optEmit emit excEmitZ) τ p τ p (cb B 700000 5)
                      (if emit then excFsmOut c (.h q) (2, p1, p2, p3, t, h) else []) := by
                    cases emit with
                    | false => exact ⟨0, Nat.zero_le _, Exec.skip _ _⟩
                    | true =>
                      simp only [optEmit, ↓reduceIte, excFsmOut, hcond, ↓reduceIte]
                      have hh := excEmitZ_spec (w := w) c B q τ p hctx.1 hctx.2.1 hctx.2.2.1 hctx.2.2.2.1 hctx.2.2.2.2 htLt (by omega) hB
                      simpa [hTv] using hh
                  have hSeq := ((hEmit.seq hFinish2).mono (C' := cb B 750000 5) (by unfold cb; omega)).out (List.append_nil _)
                  exact excDstEq hSeq (by rw [show excFsmNx (.h q) (2, p1, p2, p3, t, h) = (0, 0, 0, 0, t + 1, h + 2) by simp [excFsmNx, hcond]]))
                (fun hnzc => by
                  have hcond : q.val ≠ p1 := by simp [eExcEq, Ex.eval, hG3v, hP1v] at hnzc; omega
                  simp only [excFsmNx, excFsmOut, hcond, ↓reduceIte, ite_self]
                  exact hDead.mono (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
              have hcc := hccEq (eExcEq (.reg rG3) (.reg excP1)) (by decide) (by decide)
              exact hIf2c.mono (by unfold cb at hcc hlin5 ⊢; omega))
            (fun hnz2 => by
              have hmne2 : md ≠ 2 := by simp [eExcEq, Ex.eval, hMDv] at hnz2; omega
              have hIf3 := ifE_spec (w := w) B (eExcEq (.reg excMD) (.const 3)) _ _ τ
                (setR (setR (excFsmReg c (excFsmNx (.h q) (md, p1, p2, p3, t, h))) rFL 1) rG3 q.val)
                p p (cb B 920000 5) (if emit then excFsmOut c (.h q) (md, p1, p2, p3, t, h) else [])
                (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
                (by decide) (by decide) (by simp [eExcEq, Ex.AllLe, Ex.eval, hMDv]; omega)
                (fun hz3 => by
                  have hm3 : md = 3 := by simp [eExcEq, Ex.eval, hMDv] at hz3; omega
                  subst hm3
                  have hIf3c := ifE_spec (w := w) B (eExcEq2 (.reg excP1) (.reg excP3) (.reg excP3) (.reg rG3)) _ _ τ
                    (setR (setR (excFsmReg c (excFsmNx (.h q) (3, p1, p2, p3, t, h))) rFL 1) rG3 q.val)
                    p p (cb B 900000 5) (if emit then excFsmOut c (.h q) (3, p1, p2, p3, t, h) else [])
                    (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
                    (by decide) (by decide)
                    (by simp [eExcEq2, eExcEq, Ex.AllLe, Ex.eval, hG3v, hP1v, hP3v]; have := q.isLt; have := hp1 (by omega); have := hp3 (by omega); unfold Mexc at *; omega)
                    (fun hzc => by
                      have hcond : p1 = p3 ∧ p3 = q.val := by simp [eExcEq2, eExcEq, Ex.eval, hG3v, hP1v, hP3v] at hzc; omega
                      have hp2Lt : p2 < Mexc c := hp2 (by omega)
                      have hp2Ne : p2 ≠ q.val := by have := h3ne rfl; omega
                      have hfull : p1 = p3 ∧ p3 = q.val ∧ p2 < Mexc c ∧ p2 ≠ q.val := ⟨hcond.1, hcond.2, hp2Lt, hp2Ne⟩
                      have htLt : τ excT < Lexc c := by rw [hTv]; simp at ht; omega
                      have hEmit : Runs w (optEmit emit excEmitCZ) τ p τ p (cb B 800000 5)
                          (if emit then excFsmOut c (.h q) (3, p1, p2, p3, t, h) else []) := by
                        cases emit with
                        | false => exact ⟨0, Nat.zero_le _, Exec.skip _ _⟩
                        | true =>
                          simp only [optEmit, ↓reduceIte]
                          rw [show excFsmOut c (.h q) (3, p1, p2, p3, t, h) = E (Wexc c) (excOpStageNG c t (.cz ⟨p2, hp2Lt⟩ q (fun e => hp2Ne (congrArg Fin.val e)))) by simp [excFsmOut, hfull]]
                          have hh := excEmitCZ_spec (w := w) c B ⟨p2, hp2Lt⟩ q (fun e => hp2Ne (congrArg Fin.val e)) τ p
                            hctx.1 hctx.2.1 hctx.2.2.1 hctx.2.2.2.1 hctx.2.2.2.2 htLt hP2v (by omega) hB
                          simpa [hTv] using hh
                      have hSeq := ((hEmit.seq hFinish2).mono (C' := cb B 900000 5) (by unfold cb; omega)).out (List.append_nil _)
                      exact excDstEq hSeq (by rw [show excFsmNx (.h q) (3, p1, p2, p3, t, h) = (0, 0, 0, 0, t + 1, h + 2) by simp [excFsmNx, hcond]]))
                    (fun hnzc => by
                      have hcond : ¬ (p1 = p3 ∧ p3 = q.val) := by simp [eExcEq2, eExcEq, Ex.eval, hG3v, hP1v, hP3v] at hnzc; omega
                      have hnotfull : ¬ (p1 = p3 ∧ p3 = q.val ∧ p2 < Mexc c ∧ p2 ≠ q.val) := fun h' => hcond ⟨h'.1, h'.2.1⟩
                      simp only [excFsmNx, excFsmOut, hcond, hnotfull, ↓reduceIte, ↓reduceDIte, ite_self]
                      exact hDead.mono (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
                  have hcc := hccEq (eExcEq2 (.reg excP1) (.reg excP3) (.reg excP3) (.reg rG3)) (by decide) (by decide)
                  exact hIf3c.mono (by unfold cb at hcc hlin5 ⊢; omega))
                (fun hnz3 => by
                  have hmne3 : md ≠ 3 := by simp [eExcEq, Ex.eval, hMDv] at hnz3; omega
                  have hIf4 := ifE_spec (w := w) B (eExcEq (.reg excMD) (.const 4)) _ _ τ
                    (setR (setR (excFsmReg c (excFsmNx (.h q) (md, p1, p2, p3, t, h))) rFL 1) rG3 q.val)
                    p p (cb B 900000 5) (if emit then excFsmOut c (.h q) (md, p1, p2, p3, t, h) else [])
                    (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
                    (by decide) (by decide) (by simp [eExcEq, Ex.AllLe, Ex.eval, hMDv]; omega)
                    (fun hz4 => by
                      have hm4 : md = 4 := by simp [eExcEq, Ex.eval, hMDv] at hz4; omega
                      subst hm4
                      have hIf4c := ifE_spec (w := w) B (eExcEq (.reg rG3) (.reg excP1)) _ _ τ
                        (setR (setR (excFsmReg c (excFsmNx (.h q) (4, p1, p2, p3, t, h))) rFL 1) rG3 q.val)
                        p p (cb B 880000 5) (if emit then excFsmOut c (.h q) (4, p1, p2, p3, t, h) else [])
                        (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
                        (by decide) (by decide) (by simp [eExcEq, Ex.AllLe, Ex.eval, hG3v, hP1v]; have := q.isLt; unfold Mexc at this; omega)
                        (fun hzc => by
                          have hcond : q.val = p1 := by simp [eExcEq, Ex.eval, hG3v, hP1v] at hzc; omega
                          have hp2Lt : p2 < Mexc c := hp2 (by omega)
                          have hp3Lt : p3 < Mexc c := hp3 (by omega)
                          have hne4 := h4ne rfl
                          have hfull : q.val = p1 ∧ p2 < Mexc c ∧ p3 < Mexc c ∧ p2 ≠ q.val ∧ p3 ≠ q.val :=
                            ⟨hcond, hp2Lt, hp3Lt, by omega, by omega⟩
                          have htLt : τ excT < Lexc c := by rw [hTv]; simp at ht; omega
                          have hEmit : Runs w (optEmit emit excEmitCCZ) τ p τ p (cb B 850000 5)
                              (if emit then excFsmOut c (.h q) (4, p1, p2, p3, t, h) else []) := by
                            cases emit with
                            | false => exact ⟨0, Nat.zero_le _, Exec.skip _ _⟩
                            | true =>
                              simp only [optEmit, ↓reduceIte]
                              rw [show excFsmOut c (.h q) (4, p1, p2, p3, t, h) = E (Wexc c) (excOpStageNG c t (.ccz ⟨p2, hp2Lt⟩ ⟨p3, hp3Lt⟩ q (fun e => hfull.2.2.2.1 (congrArg Fin.val e)) (fun e => hfull.2.2.2.2 (congrArg Fin.val e)))) by simp [excFsmOut, hfull, hne4.1, hne4.2]]
                              have hh := excEmitCCZ_spec (w := w) c B ⟨p2, hp2Lt⟩ ⟨p3, hp3Lt⟩ q
                                (fun e => hfull.2.2.2.1 (congrArg Fin.val e)) (fun e => hfull.2.2.2.2 (congrArg Fin.val e))
                                τ p hctx.1 hctx.2.1 hctx.2.2.1 hctx.2.2.2.1 hctx.2.2.2.2 htLt hP2v hP3v (by omega) hB
                              simpa [hTv] using hh
                          have hSeq := ((hEmit.seq hFinish2).mono (C' := cb B 880000 5) (by unfold cb; omega)).out (List.append_nil _)
                          exact excDstEq hSeq (by rw [show excFsmNx (.h q) (4, p1, p2, p3, t, h) = (0, 0, 0, 0, t + 1, h + 2) by simp [excFsmNx, hcond]]))
                        (fun hnzc => by
                          have hcond : q.val ≠ p1 := by simp [eExcEq, Ex.eval, hG3v, hP1v] at hnzc; omega
                          have hnotfull : ¬ (q.val = p1 ∧ p2 < Mexc c ∧ p3 < Mexc c ∧ p2 ≠ q.val ∧ p3 ≠ q.val) := fun h' => hcond h'.1
                          rw [show excFsmNx (.h q) (4, p1, p2, p3, t, h) = (7, 0, 0, 0, t, h) by simp [excFsmNx, hcond]]
                          rw [show excFsmOut c (.h q) (4, p1, p2, p3, t, h) = [] by simp [excFsmOut, hnotfull]]
                          simp only [ite_self]
                          exact hDead.mono (Nat.le_trans (cb_c (by decide : 200 ≤ 880000)) (cb_d (by decide : 2 ≤ 5))))
                      have hcc := hccEq (eExcEq (.reg rG3) (.reg excP1)) (by decide) (by decide)
                      exact hIf4c.mono (by unfold cb at hcc hlin5 ⊢; omega))
                    (fun hnz4 => by
                      have hmne4 : md ≠ 4 := by simp [eExcEq, Ex.eval, hMDv] at hnz4; omega
                      have hnx : excFsmNx (.h q) (md, p1, p2, p3, t, h) = (7, 0, 0, 0, t, h) ∧
                                 excFsmOut c (.h q) (md, p1, p2, p3, t, h) = [] := by
                        match md with
                        | 0 | 1 | 2 | 3 | 4 => omega
                        | _ + 5 => exact ⟨rfl, rfl⟩
                      rw [hnx.1, hnx.2]; simp only [ite_self]
                      exact hDead.mono (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
                  have hcc := hccEq (eExcEq (.reg excMD) (.const 4)) (by decide) (by decide)
                  exact hIf4.mono (by unfold cb at hcc hlin5 ⊢; omega))
              have hcc := hccEq (eExcEq (.reg excMD) (.const 3)) (by decide) (by decide)
              exact hIf3.mono (by unfold cb at hcc hlin5 ⊢; omega))
          have hcc := hccEq (eExcEq (.reg excMD) (.const 2)) (by decide) (by decide)
          exact hIf2.mono (by unfold cb at hcc hlin5 ⊢; omega))
      have hcc := hccEq (eExcEq (.reg excMD) (.const 1)) (by decide) (by decide)
      exact hIf1.mono (by unfold cb at hcc hlin5 ⊢; omega))
  have hcc := hccEq (.reg excMD) (by decide) (by decide)
  exact hIf0.mono (by unfold cb at hcc hlin5 ⊢; omega)

private theorem excEmitPass2_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat) (hp : p ≤ B)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let fin := scanFold excFsmNx c.gates (0, 0, 0, 0, 0, 0)
    let (T, H) := excFsmFinTH fin
    Runs w excEmitPass2 (EXCG c) p (setR (setR (EXCG c) excT T) excH H) w.length (cb B 2000000 6)
      (scanOut (excFsmOut c) excFsmNx c.gates (0, 0, 0, 0, 0, 0) ++ excFsmFinOut c fin) := by
  intro w fin
  have hInitEq : EXCG c = excFsmReg c (0, 0, 0, 0, 0, 0) := by
    funext r; unfold excFsmReg
    by_cases h1 : r = excH; · subst h1; simp (disch := decide) only [setR_same]; exact (EXCG_hi c excH (by decide)).symm
    by_cases h2 : r = excT; · subst h2; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c excT (by decide)).symm
    by_cases h3 : r = excP3; · subst h3; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c excP3 (by decide)).symm
    by_cases h4 : r = excP2; · subst h4; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c excP2 (by decide)).symm
    by_cases h5 : r = excP1; · subst h5; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c excP1 (by decide)).symm
    by_cases h6 : r = excMD; · subst h6; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c excMD (by decide)).symm
    simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5, setR_other _ _ h6]
  have hInv0 : excFsmInv c c.gates (0, 0, 0, 0, 0, 0) := by
    simp [excFsmInv, Lexc]; exact Nat.le_refl _
  have hInvFin : excFsmInv c [] fin := by
    have hstep : ∀ gs st, excFsmInv c gs st → excFsmInv c [] (scanFold excFsmNx gs st) := by
      intro gs; induction gs with
      | nil => intro st h; exact h
      | cons g r ih => intro st h; exact ih _ (excFsmInv_nx c g r st h)
    exact hstep c.gates _ hInv0
  have hRw := excRewindHdr_spec c B p hp hB
  rw [hInitEq] at hRw
  have hScan := scan_spec (w := w) (m := Mexc c) (α := ExcFsmState) B 1000000 5 (by decide)
    excStepX (excStepC true) excStepT (excStepH true) (excFsmReg c) excFsmNx (excFsmOut c)
    (excFsmReg_clean c) (excFsmReg_scan0 c) (by unfold Mexc; omega) (excFsmInv c) (excFsmInv_nx c)
    (fun gs st q p' hI => excStepX_spec c B gs st q p' hI hB)
    (fun gs st a b hne p' hI => by simpa using excStepC_spec c B true gs st a b hne p' hI hB)
    (fun gs st a b d h1 h2 p' hI => excStepT_spec c B gs st a b d h1 h2 p' hI hB)
    (fun gs st q p' hI => by simpa using excStepH_spec c B true gs st q p' hI hB)
    c.gates (0, 0, 0, 0, 0, 0) (encodeHeader c.ancillas c.output.val) rfl (by change c.gates.length + 1 ≤ B; omega) hInv0
  rcases hfeq : fin with ⟨md, p1, p2, p3, t, h⟩
  rw [hfeq] at hInvFin
  have ⟨hp1B, hp2B, hp3B⟩ := excFsmInv_pBounds c (B := B) hInvFin (by unfold Mexc; omega)
  rcases hInvFin with ⟨hmd, hp1, hp2, hp3, _, _, _, h07, h12, h56z, ht, _⟩
  simp only [List.length_nil, Nat.add_zero] at ht
  let τ := excFsmReg c (md, p1, p2, p3, t, h)
  have hctx := excFsm_ctx c (md, p1, p2, p3, t, h) τ (fun _ _ _ _ _ => rfl)
  have hc : Clean τ := hctx.1.2.1
  have hMDv : τ excMD = md := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hP1v : τ excP1 = p1 := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hTv : τ excT = t := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hHv : τ excH = h := by simp (disch := decide) only [τ, excFsmReg, setR_same]
  let TH := excFsmFinTH (md, p1, p2, p3, t, h)
  have hEof := ifE_spec (w := w) B (eExcEq (.reg excMD) (.const 1)) _ _ τ
    (excFsmReg c (md, p1, p2, p3, TH.1, TH.2)) w.length w.length (cb B 760000 5)
    (excFsmFinOut c (md, p1, p2, p3, t, h))
    (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
    (by decide) (by decide) (by simp [eExcEq, Ex.AllLe, Ex.eval, hMDv]; omega)
    (fun hz => by
      have hm1 : md = 1 := by simp [eExcEq, Ex.eval, hMDv] at hz; omega
      subst hm1
      have hp1Lt : p1 < Mexc c := hp1 (Or.inl rfl)
      have htLt : τ excT < Lexc c := by rw [hTv]; simp at ht; omega
      have hH := excEmitH_spec (w := w) c B ⟨p1, hp1Lt⟩ τ w.length hctx.1 hctx.2.1 hctx.2.2.1 hctx.2.2.2.1 hctx.2.2.2.2 htLt hP1v hB
      have hiT : Runs w (.inc excT) τ w.length (setR τ excT (t + 1)) w.length 1 [] := by
        have := Runs.inc (w := w) excT τ w.length; rwa [hTv] at this
      let τ1 := setR τ excT (t + 1)
      have hiH : Runs w (.inc excH) τ1 w.length (setR τ1 excH (h + 1)) w.length 1 [] := by
        have := Runs.inc (w := w) excH τ1 w.length; simpa [τ1, setR_other _ _ (by decide : excH ≠ excT), hHv] using this
      refine excDstEq (((hH.seq (hiT.seq hiH)).mono ?_).out ?_) ?_
      · have h2p : 2 ≤ cb B 2 5 := by unfold cb; have := one_le_pw B 5; omega
        unfold cb at h2p ⊢; omega
      · simp [excFsmFinOut, hp1Lt, hTv]
      · simp only [TH, excFsmFinTH, ↓reduceIte]
        funext r
        by_cases h1' : r = excH; · subst h1'; simp (disch := decide) only [τ1, excFsmReg, setR_same]
        by_cases h2' : r = excT; · subst h2'; simp (disch := decide) only [τ1, τ, excFsmReg, setR_other, setR_same]
        simp [τ1, τ, excFsmReg, setR_other _ _ h1', setR_other _ _ h2'])
    (fun hnz => by
      have hmne : md ≠ 1 := by simp [eExcEq, Ex.eval, hMDv] at hnz; omega
      simp only [TH, excFsmFinTH, excFsmFinOut, hmne, ↓reduceIte]
      exact ⟨0, Nat.zero_le _, Exec.skip _ _⟩)
  have hr0 := excReset0_spec (w := w) B (excFsmReg c (md, p1, p2, p3, TH.1, TH.2)) w.length
    (by simp (disch := decide) only [excFsmReg, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [excFsmReg, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [excFsmReg, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [excFsmReg, setR_other, setR_same]; omega)
  have hFinEq : setR (setR (setR (setR (excFsmReg c (md, p1, p2, p3, TH.1, TH.2)) excMD 0) excP1 0) excP2 0) excP3 0 =
      setR (setR (EXCG c) excT TH.1) excH TH.2 := by
    funext r
    by_cases h1' : r = excH; · subst h1'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases h2' : r = excT; · subst h2'; simp (disch := decide) only [excFsmReg, setR_other, setR_same]
    by_cases h3' : r = excP3; · subst h3'; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c _ (by decide)).symm
    by_cases h4' : r = excP2; · subst h4'; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c _ (by decide)).symm
    by_cases h5' : r = excP1; · subst h5'; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c _ (by decide)).symm
    by_cases h6' : r = excMD; · subst h6'; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c _ (by decide)).symm
    simp [excFsmReg, setR_other _ _ h1', setR_other _ _ h2', setR_other _ _ h3', setR_other _ _ h4', setR_other _ _ h5', setR_other _ _ h6']
  rw [hFinEq] at hr0
  change Runs w (scan excStepX (excStepC true) excStepT (excStepH true)) (excFsmReg c (0, 0, 0, 0, 0, 0)) (encodeHeader c.ancillas c.output.val).length (excFsmReg c fin) w.length _ _ at hScan
  rw [hfeq] at hScan
  have hRun := hRw.seq (hScan.seq (hEof.seq hr0))
  change Runs w excEmitPass2 (EXCG c) p (setR (setR (EXCG c) excT TH.1) excH TH.2) w.length (cb B 2000000 6)
    (scanOut (excFsmOut c) excFsmNx c.gates (0, 0, 0, 0, 0, 0) ++ excFsmFinOut c (md, p1, p2, p3, t, h))
  rw [← hInitEq] at hRun
  refine (hRun.mono ?_).out (by simp only [List.nil_append, List.append_nil])
  have dRw := cb_d (B := B) (c := 2000) (d := 3) (d' := 6) (by decide)
  have dEof := cb_d (B := B) (c := 760000) (d := 5) (d' := 6) (by decide)
  have dCc : cb B (eExcEq (.reg excMD) (.const 1)).cc (eExcEq (.reg excMD) (.const 1)).dd ≤ cb B 1000 6 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have dR0 := cb_d (B := B) (c := 100) (d := 2) (d' := 6) (by decide)
  have hlin6 : 6 * B + 6 ≤ cb B 12 6 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have h51 : (B + 1) ^ (5 + 1) = (B + 1) ^ 6 := rfl
  unfold cb at dRw dEof dCc dR0 hlin6 ⊢; rw [h51]; omega

theorem excEmitAllOps_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat) (hp : p ≤ B)
    (hB : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let ops := parseExcOps c.gates
    Runs w excEmitAllOps (EXCG c) p (setR (setR (EXCG c) excT ops.length) excH (ExcitationCore.opsHCount ops))
      w.length (cb B 3500000 6) (E (Wexc c) (excAllOpsNG c 0 ops)) := by
  intro w ops
  have hInitEq : EXCG c = excFsmReg c (0, 0, 0, 0, 0, 0) := by
    funext r; unfold excFsmReg
    by_cases h1 : r = excH; · subst h1; simp (disch := decide) only [setR_same]; exact (EXCG_hi c excH (by decide)).symm
    by_cases h2 : r = excT; · subst h2; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c excT (by decide)).symm
    by_cases h3 : r = excP3; · subst h3; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c excP3 (by decide)).symm
    by_cases h4 : r = excP2; · subst h4; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c excP2 (by decide)).symm
    by_cases h5 : r = excP1; · subst h5; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c excP1 (by decide)).symm
    by_cases h6 : r = excMD; · subst h6; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c excMD (by decide)).symm
    simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5, setR_other _ _ h6]
  have hInv0 : excFsmInv c c.gates (0, 0, 0, 0, 0, 0) := by simp [excFsmInv, Lexc]; exact Nat.le_refl _
  let fin := scanFold excFsmNx c.gates (0, 0, 0, 0, 0, 0)
  have hInvFin : excFsmInv c [] fin := by
    have hstep : ∀ gs st, excFsmInv c gs st → excFsmInv c [] (scanFold excFsmNx gs st) := by
      intro gs; induction gs with
      | nil => intro st h; exact h
      | cons g r ih => intro st h; exact ih _ (excFsmInv_nx c g r st h)
    exact hstep c.gates _ hInv0
  have hRw := excRewindHdr_spec c B p hp hB
  have hScan1 := scan_spec (w := w) (m := Mexc c) (α := ExcFsmState) B 1000000 5 (by decide)
    excStepX (excStepC false) excStepT (excStepH false) (excFsmReg c) excFsmNx (fun _ _ => [])
    (excFsmReg_clean c) (excFsmReg_scan0 c) (by unfold Mexc; omega) (excFsmInv c) (excFsmInv_nx c)
    (fun gs st q p' hI => excStepX_spec c B gs st q p' hI hB)
    (fun gs st a b hne p' hI => by simpa using excStepC_spec c B false gs st a b hne p' hI hB)
    (fun gs st a b d h1 h2 p' hI => excStepT_spec c B gs st a b d h1 h2 p' hI hB)
    (fun gs st q p' hI => by simpa using excStepH_spec c B false gs st q p' hI hB)
    c.gates (0, 0, 0, 0, 0, 0) (encodeHeader c.ancillas c.output.val) rfl (by change c.gates.length + 1 ≤ B; omega) hInv0
  have hOutNil : scanOut (fun (_ : QGate (Mexc c)) (_ : ExcFsmState) => ([] : List OutSym)) excFsmNx c.gates (0, 0, 0, 0, 0, 0) = [] := by
    have : ∀ gs st, scanOut (fun (_ : QGate (Mexc c)) (_ : ExcFsmState) => ([] : List OutSym)) excFsmNx gs st = [] := by
      intro gs; induction gs with | nil => intro _; rfl | cons g r ih => intro st; simp [scanOut, ih]
    exact this _ _
  rw [hOutNil] at hScan1
  rcases hfeq : fin with ⟨md, p1, p2, p3, t, h⟩
  rw [hfeq] at hInvFin
  have ⟨hp1B, hp2B, hp3B⟩ := excFsmInv_pBounds c (B := B) hInvFin (by unfold Mexc; omega)
  rcases hInvFin with ⟨hmd, hp1, hp2, hp3, _, _, _, h07, h12, h56z, ht, hh⟩
  simp only [List.length_nil, Nat.add_zero] at ht
  let τ := excFsmReg c (md, p1, p2, p3, t, h)
  have hc : Clean τ := excFsmReg_clean c _
  have hMDv : τ excMD = md := by simp (disch := decide) only [τ, excFsmReg, setR_other, setR_same]
  have hW1v : τ excW1 = 0 := by simp (disch := decide) only [τ, excFsmReg, setR_other]; exact EXCG_hi c _ (by decide)
  let validVal : Nat := if excFsmValid (md, p1, p2, p3, t, h) then 1 else 0
  have hChk := ifE_spec (w := w) B (.reg excMD) _ _ τ (setR τ excW1 validVal) w.length w.length (cb B 1000 2) []
    (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
    (by decide) (by decide) (by simp [Ex.AllLe, hMDv]; omega)
    (fun hz0 => by
      have hm0 : md = 0 := by simpa [Ex.eval, hMDv] using hz0
      subst hm0
      have hi := Runs.inc (w := w) excW1 τ w.length
      rw [hW1v] at hi
      exact hi.mono (by unfold cb; have := one_le_pw B 2; omega))
    (fun hnz0 => by
      have hmne0 : md ≠ 0 := by simpa [Ex.eval, hMDv] using hnz0
      have hIf1 := ifE_spec (w := w) B (eExcEq (.reg excMD) (.const 1)) _ _ τ (setR τ excW1 validVal) w.length w.length (cb B 10 2) []
        (hc rCF exc_rCF_mem_scratch) (fun s hs => hc s (exc_tmps_sub_scratch s hs))
        (by decide) (by decide) (by simp [eExcEq, Ex.AllLe, Ex.eval, hMDv]; omega)
        (fun hz1 => by
          have hm1 : md = 1 := by simp [eExcEq, Ex.eval, hMDv] at hz1; omega
          subst hm1
          have hi := Runs.inc (w := w) excW1 τ w.length
          rw [hW1v] at hi
          exact hi.mono (by unfold cb; have := one_le_pw B 2; omega))
        (fun hnz1 => by
          have hmne1 : md ≠ 1 := by simp [eExcEq, Ex.eval, hMDv] at hnz1; omega
          have hv0 : validVal = 0 := by simp [validVal, excFsmValid, hmne0, hmne1]
          rw [hv0, setR_of_eq _ _ _ hW1v]
          exact ⟨0, Nat.zero_le _, Exec.skip _ _⟩)
      have hcc : cb B (eExcEq (.reg excMD) (.const 1)).cc (eExcEq (.reg excMD) (.const 1)).dd ≤ cb B 500 2 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have hlin2 : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
      exact hIf1.mono (by unfold cb at hcc hlin2 ⊢; omega))
  let τv := setR τ excW1 validVal
  have hr0 := excReset0_spec (w := w) B τv w.length
    (by simp (disch := decide) only [τv, setR_other, hMDv]; omega)
    (by simp (disch := decide) only [τv, τ, excFsmReg, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [τv, τ, excFsmReg, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [τv, τ, excFsmReg, setR_other, setR_same]; omega)
  let τr := setR (setR (setR (setR τv excMD 0) excP1 0) excP2 0) excP3 0
  have hclT := clear_spec (w := w) excT τr w.length
  have hclH := clear_spec (w := w) excH (setR τr excT 0) w.length
  have hBackEq : setR (setR τr excT 0) excH 0 = setR (EXCG c) excW1 validVal := by
    funext r
    by_cases h0' : r = excW1; · subst h0'; simp (disch := decide) only [τr, τv, setR_other, setR_same]
    by_cases h1' : r = excH; · subst h1'; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c _ (by decide)).symm
    by_cases h2' : r = excT; · subst h2'; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c _ (by decide)).symm
    by_cases h3' : r = excP3; · subst h3'; simp (disch := decide) only [τr, setR_other, setR_same]; exact (EXCG_hi c _ (by decide)).symm
    by_cases h4' : r = excP2; · subst h4'; simp (disch := decide) only [τr, setR_other, setR_same]; exact (EXCG_hi c _ (by decide)).symm
    by_cases h5' : r = excP1; · subst h5'; simp (disch := decide) only [τr, setR_other, setR_same]; exact (EXCG_hi c _ (by decide)).symm
    by_cases h6' : r = excMD; · subst h6'; simp (disch := decide) only [τr, setR_other, setR_same]; exact (EXCG_hi c _ (by decide)).symm
    simp [τr, τv, τ, excFsmReg, setR_other _ _ h0', setR_other _ _ h1', setR_other _ _ h2',
      setR_other _ _ h3', setR_other _ _ h4', setR_other _ _ h5', setR_other _ _ h6']
  rw [hBackEq] at hclH
  have hFsmEq := excFsm_eq_parseExcOpsFuel c c.gates.length c.gates 0 0 (Nat.le_refl _)
  have hcV : Clean (setR (EXCG c) excW1 validVal) := (EXCG_clean c).setR _ (by decide) _
  have hPass2Branch := ifE_spec (w := w) B (.reg excW1) _ _ (setR (EXCG c) excW1 validVal)
    (setR (setR (EXCG c) excT ops.length) excH (ExcitationCore.opsHCount ops)) w.length w.length
    (cb B 2050000 6) (E (Wexc c) (excAllOpsNG c 0 ops))
    (hcV rCF exc_rCF_mem_scratch) (fun s hs => hcV s (exc_tmps_sub_scratch s hs))
    (by decide) (by decide) (by simp [Ex.AllLe, setR_same, validVal]; split <;> omega)
    (fun hz => by
      have hv0 : validVal = 0 := by simpa [Ex.eval, setR_same] using hz
      have hnv : excFsmValid fin = false := by
        rw [hfeq]; cases hfv : excFsmValid (md, p1, p2, p3, t, h)
        · rfl
        · simp [validVal, hfv] at hv0
      have hNone : parseExcOpsOpt c.gates = none := by
        unfold parseExcOpsOpt
        cases hp : parseExcOpsFuel c.gates.length c.gates with
        | none => rfl
        | some ops' =>
          have hF := hFsmEq; unfold Mexc at hF; rw [hp] at hF; rw [hF.1] at hnv; cases hnv
      have hopsNil : ops = [] := by simp [ops, parseExcOps, hNone]
      rw [hopsNil]
      simp only [List.length_nil, ExcitationCore.opsHCount, excAllOpsNG, E_nil]
      have heq0 : setR (EXCG c) excW1 validVal = setR (setR (EXCG c) excT 0) excH 0 := by
        rw [hv0, setR_of_eq _ _ _ (EXCG_hi c _ (by decide)),
            setR_of_eq _ _ _ (EXCG_hi c _ (by decide)),
            setR_of_eq _ _ _ (EXCG_hi c _ (by decide))]
      rw [heq0]
      exact ⟨0, Nat.zero_le _, Exec.skip _ _⟩)
    (fun hnz => by
      have hv1 : validVal = 1 := by
        have : validVal ≠ 0 := by simpa [Ex.eval, setR_same] using hnz
        dsimp only [validVal] at this ⊢
        cases hfv : excFsmValid (md, p1, p2, p3, t, h)
        · simp [hfv] at this
        · simp
      have hval : excFsmValid fin = true := by
        rw [hfeq]; cases hfv : excFsmValid (md, p1, p2, p3, t, h)
        · simp [validVal, hfv] at hv1
        · rfl
      have hSome : parseExcOpsFuel c.gates.length c.gates = some ops := by
        cases hp : parseExcOpsFuel c.gates.length c.gates with
        | none => have hF := hFsmEq; unfold Mexc at hF; rw [hp] at hF; rw [hF] at hval; cases hval
        | some ops' => simp [ops, parseExcOps, parseExcOpsOpt, hp]
      have hFsm := hFsmEq
      unfold Mexc at hFsm
      rw [hSome] at hFsm
      have hdec : Runs w (.dec excW1) (setR (EXCG c) excW1 validVal) w.length (EXCG c) w.length 2 [] := by
        have := Runs.dec (w := w) excW1 (setR (EXCG c) excW1 validVal) w.length
        rw [setR_same, hv1, setR_setR, setR_of_eq _ _ _ (EXCG_hi c excW1 (by decide))] at this
        rw [hv1]; exact this
      have hp2 := excEmitPass2_spec c B w.length (by show (encodeQuantumCircuit c).length ≤ B; omega) hB
      dsimp only at hp2
      simp only [Nat.zero_add] at hFsm
      unfold Mexc at hp2
      rw [hFsm.2.2, hFsm.2.1] at hp2
      exact ((hdec.seq hp2).mono (by unfold cb; have := one_le_pw B 6; omega)).out (by simp))
  change Runs w (scan excStepX (excStepC false) excStepT (excStepH false)) (excFsmReg c (0, 0, 0, 0, 0, 0)) (encodeHeader c.ancillas c.output.val).length (excFsmReg c fin) w.length _ _ at hScan1
  rw [hfeq, ← hInitEq] at hScan1
  refine ((hRw.seq (hScan1.seq (hChk.seq (hr0.seq (hclT.seq (hclH.seq hPass2Branch)))))).mono ?_).out (by simp only [List.nil_append])
  have dRw := cb_d (B := B) (c := 2000) (d := 3) (d' := 6) (by decide)
  have dChk := cb_d (B := B) (c := 1000) (d := 2) (d' := 6) (by decide)
  have dR0 := cb_d (B := B) (c := 100) (d := 2) (d' := 6) (by decide)
  have dCc1 : cb B (Ex.reg excMD : Ex NR).cc (Ex.reg excMD : Ex NR).dd ≤ cb B 100 6 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have dCc2 : cb B (Ex.reg excW1 : Ex NR).cc (Ex.reg excW1 : Ex NR).dd ≤ cb B 100 6 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have dClT : 6 * τr excT + 2 ≤ cb B 20 6 :=
    Nat.le_trans (cb_lin (B := B) 6 2 (by simp (disch := decide) only [τr, τv, τ, excFsmReg, setR_other, setR_same]; unfold Lexc at ht; omega))
      (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have dClH : 6 * setR τr excT 0 excH + 2 ≤ cb B 20 6 :=
    Nat.le_trans (cb_lin (B := B) 6 2 (by simp (disch := decide) only [τr, τv, τ, excFsmReg, setR_other, setR_same]; unfold Lexc at ht; omega))
      (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hlin6 : 6 * B + 6 ≤ cb B 12 6 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have h51 : (B + 1) ^ (5 + 1) = (B + 1) ^ 6 := rfl
  unfold cb at dRw dChk dR0 dCc1 dCc2 dClT dClH hlin6 ⊢; rw [h51]; omega


/-! ### Phase 5: Accept-Weight Accumulation & Threshold Check (`excEmitAccBlock`) -/

private def eExcAccCellBase : Ex NR :=
  .add (.add (.reg excACCBASE) (.reg cwB)) (.mul (.reg excU) (.reg excACCCELL))

private def eExcAccAtPos : Ex NR :=
  .add (.add (.add (.add (.reg excACCBASE) (.reg cwB))
    (.mul (.sub (.reg excU) (.const 1)) (.reg excACCCELL))) (.reg excMULS)) (.reg cwB)

private def excEmitAccCell : Stmt NR :=
  .seq (setE rG1 eExcSrc)
    (.seq (setE rG2 eExcSrc)
      (.seq (setE rG3 eExcAccCellBase)
        (.seq excEmitMulReg
          (.seq (clear rG2)
            (.seq (clear rG1)
              (.seq (excEmitAndRegEx (.reg excW1)
                      (.add (.reg rG3) (.mul (.mul (.const 2) (.reg cwB)) (.reg cwB)))
                      (.add (.reg rG3) (.reg excMULS)))
                (.seq (ifE (.reg excU) (setE excW2 (.reg excACCBASE)) (setE excW2 eExcAccAtPos))
                  (.seq (excEmitAddSubEx false (.reg excW2)
                          (.add (.reg rG3) (.reg excMULS))
                          (.add (.add (.reg rG3) (.reg excMULS)) (.reg cwB))
                          (.add (.add (.reg rG3) (.reg excMULS)) (.mul (.const 2) (.reg cwB))))
                    (.seq (clear excW2) (clear rG3))))))))))

/-- Phase 5: Emit `excAccBlockNG c (σ excT) (σ excH)`. -/
def excEmitAccBlock : Stmt NR :=
  let setOutBit (fl : Bool) := excSetBitWire excW1 (.reg rOQ) fl
  let eAccEnd : Ex NR :=
    .add (.add (.add (.add (.reg excACCBASE) (.reg cwB))
      (.mul (.sub (.reg excCELLS) (.const 1)) (.reg excACCCELL))) (.reg excMULS)) (.reg cwB)
  let eCar0 : Ex NR := .add (.reg excACCTAIL) (.mul (.const 4) (.reg cwB))
  .seq (.seq (setOutBit false) (.seq excEmitAccCell (clear excW1)))
    (.seq (loopE excP1 excP2 (.reg rM)
            (.seq (setE excU (.add (.const 1) (.reg excP1)))
              (.seq (ifE (eExcEq (.reg excP1) (.reg rOQ)) (setOutBit true) (setOutBit false))
                (.seq excEmitAccCell (.seq (clear excW1) (clear excU))))))
      (.seq (loopE excP1 excP2 (.reg rM)
              (loopE excP3 excMD (.reg rM)
                (.seq (setE excU (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excP1) (.reg rM))) (.reg excP3)))
                  (.seq (ifE (.sub (.add (.reg excP1) (.const 1)) (.reg excP3))
                          (ifE (eExcEq (.reg excP1) (.reg rOQ)) (setOutBit true)
                            (ifE (eExcEq (.reg excP3) (.reg rOQ)) (setOutBit true) (setOutBit false)))
                          .skip)
                    (.seq excEmitAccCell (.seq (clear excW1) (clear excU)))))))
        (.seq (setE excW2 eAccEnd)
          (.seq (excEmitAddSubEx false (.reg excW2) (.reg excW2) (.reg excACCTAIL) eCar0)
            (.seq (excEmitAddSubEx false (.reg excACCTAIL) (.reg excW2)
                    (.add (.reg excACCTAIL) (.reg cwB)) (.add eCar0 (.reg cwC)))
              (.seq (ifE (.sub (.add (.reg excH) (.const 2)) (.reg cwB))
                      (notM (.add (.add (.reg excACCTAIL) (.mul (.const 2) (.reg cwB)))
                                  (.add (.reg excH) (.const 1))))
                      .skip)
                (.seq (excEmitAddSubEx true
                        (.add (.reg excACCTAIL) (.reg cwB))
                        (.add (.reg excACCTAIL) (.mul (.const 2) (.reg cwB)))
                        (.add (.reg excACCTAIL) (.mul (.const 3) (.reg cwB)))
                        (.add eCar0 (.mul (.const 2) (.reg cwC))))
                  (.seq (notM (.reg cwOUT))
                    (.seq (copyM (.add (.add (.reg excACCTAIL) (.mul (.const 3) (.reg cwB)))
                                       (.sub (.reg cwB) (.const 1)))
                                 (.reg cwOUT))
                          (clear excW2))))))))))

private theorem excEmitAccCell_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat)
    (hG : ∀ r : Rg, r.val ≤ 18 → σ r = EXCG c r) (hc : Clean σ)
    (hI : σ excI = 0) (hIC : σ excIC = 0) (hJ : σ excJ = 0) (hJC : σ excJC = 0)
    (hA : σ excA1 = 0 ∧ σ excA2 = 0 ∧ σ excA3 = 0 ∧ σ excA4 = 0)
    (hQ : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0)
    (hS : σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0) (hW2 : σ excW2 = 0)
    (ht : σ excT ≤ Lexc c) (hu : σ excU < CELLSexc c) (hW1 : σ excW1 ≤ Wexc c)
    (hB : 500 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let u := σ excU
    let B0 := Bexc c
    let MULS := MULSexc c
    let tabBase := excTabBase c (σ excT)
    let cb0 := ACCBASEexc c + B0 + u * ACCCELLexc c
    let accAtU := if u = 0 then ACCBASEexc c else ACCBASEexc c + B0 + (u - 1) * ACCCELLexc c + MULS + B0
    Runs w excEmitAccCell σ p σ p (cb B 250000 4)
      (E (Wexc c) (mulRegG B0 (tabBase + u * B0) (tabBase + u * B0) cb0 ++
                   andRegG B0 (σ excW1) (mulOut B0 cb0) (cb0 + MULS) ++
                   addSubG B0 false accAtU (cb0 + MULS) (cb0 + MULS + B0) (cb0 + MULS + 2 * B0))) := by
  intro u B0 MULS tabBase cb0 accAtU
  have hbd := exc_layout_bounds c
  have hord := excLayout_order c
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hSIM : σ excSIM = SIMBASEexc c := hG excSIM (by decide)
  have hSTEP : σ excSTEP = STEPSTRIDEexc c := hG excSTEP (by decide)
  have hB0 : σ cwB = B0 := hG cwB (by decide)
  have hC0 : σ cwC = Cexc c := hG cwC (by decide)
  have hW0 : σ rW = Wexc c := hG rW (by decide)
  have hAB : σ excACCBASE = ACCBASEexc c := hG excACCBASE (by decide)
  have hAC : σ excACCCELL = ACCCELLexc c := hG excACCCELL (by decide)
  have hMU : σ excMULS = MULS := hG excMULS (by decide)
  have hTabLe : tabBase + u * B0 ≤ ACCBASEexc c := by
    have h1 : tabBase ≤ excTabBase c (Lexc c) := by
      unfold tabBase excTabBase
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
    have h2 : u * B0 ≤ TBYTESexc c := by
      unfold TBYTESexc; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hu)
    unfold ACCBASEexc; omega
  have hCbLe : cb0 + ACCCELLexc c ≤ ACCTAILexc c := by
    have : (u + 1) * ACCCELLexc c ≤ CELLSexc c * ACCCELLexc c := Nat.mul_le_mul_right _ hu
    have hadd : u * ACCCELLexc c + ACCCELLexc c = (u + 1) * ACCCELLexc c := by rw [Nat.succ_mul]
    unfold cb0; omega
  have h2BB : 2 * B0 * B0 ≤ MULS := by
    unfold MULS MULSexc MULSTRIDE B0
    have : 2 * Bexc c * Bexc c ≤ (2 * Bexc c + 1) * Bexc c := Nat.mul_le_mul_right (Bexc c) (by omega)
    omega
  have hMulOutLe : mulOut B0 cb0 ≤ cb0 + MULS := by unfold mulOut; omega
  have hAccAtLe : accAtU ≤ ACCTAILexc c := by
    dsimp only [accAtU]
    split
    · omega
    · have : (u - 1) * ACCCELLexc c + MULS + B0 ≤ u * ACCCELLexc c := by
        have h2 : (u - 1) * ACCCELLexc c + ACCCELLexc c = u * ACCCELLexc c := by
          rw [← Nat.succ_mul]; congr 1; omega
        have h3 : MULS + B0 ≤ ACCCELLexc c := by unfold ACCCELLexc; omega
        omega
      omega
  have hSrcEv : eExcSrc.eval σ = tabBase + u * B0 := by
    simp only [eExcSrc, eExcSrcTab, Ex.eval, hSIM, hSTEP, hB0, tabBase, excTabBase, u]
  have hTabStep : σ excT * STEPSTRIDEexc c ≤ ACCBASEexc c := by
    have : SIMBASEexc c + σ excT * STEPSTRIDEexc c = tabBase := rfl; omega
  have hUB : σ excU * B0 ≤ ACCBASEexc c := by dsimp only [u] at hTabLe; omega
  have hUAC : σ excU * ACCCELLexc c ≤ ACCTAILexc c := by dsimp only [cb0, u] at hCbLe; omega
  have hSrcAll : eExcSrc.AllLe σ B := by
    simp only [eExcSrc, eExcSrcTab, Ex.AllLe, Ex.eval, hSIM, hSTEP, hB0]
    exact ⟨by omega, ⟨by omega, by omega, ⟨by omega, by omega, by omega⟩⟩, ⟨by omega, by omega, by omega⟩⟩
  have hs1 := setE_to (w := w) B rG1 (by decide) eExcSrc (by decide) σ p hc hSrcAll hS.1 (tabBase + u * B0) hSrcEv (by decide)
  let σ1 := setR σ rG1 (tabBase + u * B0)
  have hc1 : Clean σ1 := hc.setR _ (by decide) _
  have hs2 := setE_to (w := w) B rG2 (by decide) eExcSrc (by decide) σ1 p hc1
    (by simp (disch := decide) only [eExcSrc, eExcSrcTab, Ex.AllLe, Ex.eval, σ1, setR_other, hSIM, hSTEP, hB0]
        exact ⟨by omega, ⟨by omega, by omega, ⟨by omega, by omega, by omega⟩⟩, ⟨by omega, by omega, by omega⟩⟩)
    (by simp (disch := decide) only [σ1, setR_other, hS.2.1]) (tabBase + u * B0)
    (by simp (disch := decide) only [eExcSrc, eExcSrcTab, Ex.eval, σ1, setR_other, hSIM, hSTEP, hB0, tabBase, excTabBase, u]) (by decide)
  let σ2 := setR σ1 rG2 (tabBase + u * B0)
  have hc2 : Clean σ2 := hc1.setR _ (by decide) _
  have hs3 := setE_to (w := w) B rG3 (by decide) eExcAccCellBase (by decide) σ2 p hc2
    (by simp (disch := decide) only [eExcAccCellBase, Ex.AllLe, Ex.eval, σ2, σ1, setR_other, hAB, hB0, hAC]
        exact ⟨by omega, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩)
    (by simp (disch := decide) only [σ2, σ1, setR_other, hS.2.2]) cb0
    (by simp (disch := decide) only [eExcAccCellBase, Ex.eval, σ2, σ1, setR_other, hAB, hB0, hAC, cb0, u]) (by decide)
  let σ3 := setR σ2 rG3 cb0
  have hc3 : Clean σ3 := hc2.setR _ (by decide) _
  have hMul := excEmitMulReg_spec (w := w) B σ3 p hc3
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hI])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hIC])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hJ])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hJC])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hA.1])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hA.2.1])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hA.2.2.1])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hA.2.2.2])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hQ.1])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hQ.2.1])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hQ.2.2.1])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hQ.2.2.2])
    (by omega)
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hC0, hB0]; rfl)
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same, hB0, hC0, hW0]
        change 40 * ((tabBase + u * B0) + (tabBase + u * B0) + cb0 + MULSexc c + B0 + Cexc c + Wexc c + 20) ≤ B
        omega)
  simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same, hB0, hW0] at hMul
  have hcl2 := clear_spec (w := w) rG2 σ3 p
  have hcl1 := clear_spec (w := w) rG1 (setR σ3 rG2 0) p
  let σ4 := setR σ rG3 cb0
  have hσ4Eq : setR (setR σ3 rG2 0) rG1 0 = σ4 := by
    funext r
    by_cases h1 : r = rG1; · subst h1; simp (disch := decide) only [σ4, setR_other, setR_same, hS.1]
    by_cases h2 : r = rG2; · subst h2; simp (disch := decide) only [σ4, setR_other, setR_same, hS.2.1]
    by_cases h3 : r = rG3; · subst h3; simp (disch := decide) only [σ4, σ3, setR_other, setR_same]
    simp [σ4, σ3, σ2, σ1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
  rw [hσ4Eq] at hcl1
  have hc4 : Clean σ4 := hc.setR _ (by decide) _
  have hAnd := excEmitAndRegEx_spec (w := w) B (.reg excW1)
    (.add (.reg rG3) (.mul (.mul (.const 2) (.reg cwB)) (.reg cwB)))
    (.add (.reg rG3) (.reg excMULS))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) σ4 p hc4
    (by simp (disch := decide) only [σ4, setR_other, hA.1])
    (by simp (disch := decide) only [σ4, setR_other, hA.2.1])
    (by simp (disch := decide) only [σ4, setR_other, hA.2.2.1])
    (by simp (disch := decide) only [σ4, setR_other, hQ.2.1])
    (by simp (disch := decide) only [σ4, setR_other, hQ.2.2.1])
    (by simp (disch := decide) only [σ4, setR_other, hB0]; omega)
    (by simp (disch := decide) only [Ex.AllLe, σ4, setR_other]; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ4, setR_other, setR_same, hB0]
        unfold ACCCELLexc at hCbLe
        exact ⟨by omega, by omega, ⟨by omega, ⟨by omega, by omega, by omega⟩, by omega⟩⟩)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ4, setR_other, setR_same, hMU]; unfold ACCCELLexc at hCbLe; omega)
    (by simp (disch := decide) only [Ex.eval, σ4, setR_other, setR_same, hB0, hMU, hW0]
        unfold ACCCELLexc at hCbLe; omega)
  simp (disch := decide) only [Ex.eval, σ4, setR_other, setR_same, hB0, hMU, hW0] at hAnd
  have hSetW2 := ifE_spec (w := w) B (.reg excU) _ _ σ4 (setR σ4 excW2 accAtU) p p (cb B 620 2) []
    (hc4 rCF exc_rCF_mem_scratch) (fun s hs => hc4 s (exc_tmps_sub_scratch s hs))
    (by decide) (by decide) (by simp (disch := decide) only [Ex.AllLe, σ4, setR_other]; omega)
    (fun hz => by
      have hu0 : u = 0 := by simpa (disch := decide) only [Ex.eval, σ4, setR_other] using hz
      have ha0 : accAtU = ACCBASEexc c := by simp [accAtU, hu0]
      rw [ha0]
      exact setE_to (w := w) B excW2 (by decide) (.reg excACCBASE) (by decide) σ4 p hc4
        (by simp (disch := decide) only [Ex.AllLe, σ4, setR_other, hAB]; omega)
        (by simp (disch := decide) only [σ4, setR_other, hW2]) (ACCBASEexc c)
        (by simp (disch := decide) only [Ex.eval, σ4, setR_other, hAB]) (by decide))
    (fun hnz => by
      have huPos : u ≠ 0 := by simpa (disch := decide) only [Ex.eval, σ4, setR_other] using hnz
      have haPos : accAtU = ACCBASEexc c + B0 + (u - 1) * ACCCELLexc c + MULS + B0 := by simp [accAtU, huPos]
      rw [haPos]
      exact setE_to (w := w) B excW2 (by decide) eExcAccAtPos (by decide) σ4 p hc4
        (by simp (disch := decide) only [eExcAccAtPos, Ex.AllLe, Ex.eval, σ4, setR_other, hAB, hB0, hAC, hMU]
            have h1 : (σ excU - 1) * ACCCELLexc c ≤ σ excU * ACCCELLexc c := Nat.mul_le_mul_right _ (by omega)
            exact ⟨by omega, ⟨by omega, ⟨by omega, ⟨by omega, by omega, by omega⟩, ⟨by omega, ⟨by omega, by omega⟩, by omega⟩⟩, by omega⟩, by omega⟩)
        (by simp (disch := decide) only [σ4, setR_other, hW2])
        (ACCBASEexc c + B0 + (u - 1) * ACCCELLexc c + MULS + B0)
        (by simp (disch := decide) only [eExcAccAtPos, Ex.eval, σ4, setR_other, hAB, hB0, hAC, hMU, u]) (by decide))
  let σ5 := setR σ4 excW2 accAtU
  have hc5 : Clean σ5 := hc4.setR _ (by decide) _
  have hAdd := excEmitAddSubEx_spec (w := w) B false (.reg excW2)
    (.add (.reg rG3) (.reg excMULS))
    (.add (.add (.reg rG3) (.reg excMULS)) (.reg cwB))
    (.add (.add (.reg rG3) (.reg excMULS)) (.mul (.const 2) (.reg cwB)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σ5 p hc5
    (by simp (disch := decide) only [σ5, σ4, setR_other, hA.1])
    (by simp (disch := decide) only [σ5, σ4, setR_other, hA.2.1])
    (by simp (disch := decide) only [σ5, σ4, setR_other, hA.2.2.1])
    (by simp (disch := decide) only [σ5, σ4, setR_other, hA.2.2.2])
    (by simp (disch := decide) only [σ5, σ4, setR_other, hQ.1])
    (by simp (disch := decide) only [σ5, σ4, setR_other, hQ.2.1])
    (by simp (disch := decide) only [σ5, σ4, setR_other, hQ.2.2.1])
    (by simp (disch := decide) only [σ5, σ4, setR_other, hQ.2.2.2])
    (by omega) (by simp (disch := decide) only [σ5, σ4, setR_other, hB0]; omega)
    (by simp (disch := decide) only [Ex.AllLe, σ5, setR_same]; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ5, σ4, setR_other, setR_same, hMU]; unfold ACCCELLexc at hCbLe; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ5, σ4, setR_other, setR_same, hMU, hB0]; unfold ACCCELLexc at hCbLe; omega)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, σ5, σ4, setR_other, setR_same, hMU, hB0]; unfold ACCCELLexc at hCbLe; omega)
    (by simp (disch := decide) only [Ex.eval, σ5, σ4, setR_other, setR_same, hMU, hB0, hW0]; unfold ACCCELLexc at hCbLe; omega)
  simp (disch := decide) only [Ex.eval, σ5, σ4, setR_other, setR_same, hMU, hB0, hW0] at hAdd
  have hclW2 := clear_spec (w := w) excW2 σ5 p
  have hσ5Back : setR σ5 excW2 0 = σ4 := by
    rw [show σ5 = setR σ4 excW2 accAtU from rfl, setR_setR, setR_of_eq _ _ _ (by simp (disch := decide) only [σ4, setR_other, hW2])]
  rw [hσ5Back] at hclW2
  have hcl3 := clear_spec (w := w) rG3 σ4 p
  have hσ4Back : setR σ4 rG3 0 = σ := by
    rw [show σ4 = setR σ rG3 cb0 from rfl, setR_setR, setR_of_eq _ _ _ hS.2.2]
  rw [hσ4Back] at hcl3
  refine ((hs1.seq (hs2.seq (hs3.seq (hMul.seq (hcl2.seq (hcl1.seq (hAnd.seq (hSetW2.seq (hAdd.seq (hclW2.seq hcl3)))))))))).mono ?_).out ?_
  · have d620 := cb_d (B := B) (c := 620) (d := 2) (d' := 4) (by decide)
    have d15k := cb_d (B := B) (c := 15000) (d := 3) (d' := 4) (by decide)
    have d72k := cb_d (B := B) (c := 72000) (d := 3) (d' := 4) (by decide)
    have dCc : cb B (Ex.reg excU : Ex NR).cc (Ex.reg excU : Ex NR).dd ≤ cb B 100 4 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hlin4 : 30 * B + 20 ≤ cb B 50 4 :=
      Nat.le_trans (cb_lin (B := B) 30 20 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    have hv1 : σ3 rG2 ≤ B := by simp (disch := decide) only [σ3, σ2, setR_other, setR_same]; omega
    have hv2 : setR σ3 rG2 0 rG1 ≤ B := by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same]; omega
    have hv3 : σ5 excW2 ≤ B := by simp [σ5, setR_same]; omega
    have hv4 : σ4 rG3 ≤ B := by simp [σ4, setR_same]; omega
    unfold cb at d620 d15k d72k dCc hlin4 ⊢; omega
  · simp only [E_append, List.nil_append, List.append_nil, List.append_assoc, mulOut]


private theorem excEmitAccBlock_phaseC_spec {n : Nat} (c : QuantumCircuit n) (B p T H : Nat)
    (hT : T ≤ Lexc c)
    (hB : 500 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let σ0 := setR (setR (EXCG c) excT T) excH H
    let cellNG (u : Nat) : List NG :=
      let B0 := Bexc c
      let MULS := MULSexc c
      let tabBase := excTabBase c T
      let cb0 := ACCBASEexc c + B0 + u * ACCCELLexc c
      let accAtU := if u = 0 then ACCBASEexc c else ACCBASEexc c + B0 + (u - 1) * ACCCELLexc c + MULS + B0
      let maskW := if cellActive c u then excBitWire c c.output.val (cellFlips c u c.output.val) else 0
      mulRegG B0 (tabBase + u * B0) (tabBase + u * B0) cb0 ++
      andRegG B0 maskW (mulOut B0 cb0) (cb0 + MULS) ++
      addSubG B0 false accAtU (cb0 + MULS) (cb0 + MULS + B0) (cb0 + MULS + 2 * B0)
    Runs (encodeQuantumCircuit c) (loopE excP1 excP2 (.reg rM)
        (loopE excP3 excMD (.reg rM)
          (.seq (setE excU (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excP1) (.reg rM))) (.reg excP3)))
            (.seq (ifE (.sub (.add (.reg excP1) (.const 1)) (.reg excP3))
                    (ifE (eExcEq (.reg excP1) (.reg rOQ)) (excSetBitWire excW1 (.reg rOQ) true)
                      (ifE (eExcEq (.reg excP3) (.reg rOQ)) (excSetBitWire excW1 (.reg rOQ) true)
                        (excSetBitWire excW1 (.reg rOQ) false)))
                    .skip)
              (.seq excEmitAccCell (.seq (clear excW1) (clear excU)))))))
      σ0 p σ0 p (cb B 320000 6)
      ((List.range (Mexc c)).flatMap fun i =>
        (List.range (Mexc c)).flatMap fun j => E (Wexc c) (cellNG (1 + Mexc c + i * Mexc c + j))) := by
  intro σ0 cellNG
  have hbd := exc_layout_bounds c
  have hord := excLayout_order c
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hB0 : Bexc c ≤ B := by omega
  let w := encodeQuantumCircuit c
  have hG0 : ∀ r : Rg, r.val ≤ 18 → σ0 r = EXCG c r := fun r hr => by
    have h1 : r ≠ excH := fun e => by subst e; revert hr; decide
    have h2 : r ≠ excT := fun e => by subst e; revert hr; decide
    simp [σ0, setR_other _ _ h1, setR_other _ _ h2]
  have hG0_OQ : σ0 rOQ = c.output.val := hG0 rOQ (by decide)
  have hG0_M : σ0 rM = Mexc c := hG0 rM (by decide)
  have hc0 : Clean σ0 := ((EXCG_clean c).setR _ (by decide) _).setR _ (by decide) _
  have hZ0 : ∀ r : Rg, 19 ≤ r.val → r ≠ excT → r ≠ excH → σ0 r = 0 := fun r hr e1 e2 => by
    simp [σ0, setR_other _ _ e2, setR_other _ _ e1]; exact EXCG_hi c r hr
  have hOutLe : c.output.val < Mexc c := c.output.isLt
  have hBitLe : ∀ fl : Bool, excBitWire c c.output.val fl ≤ Wexc c := fun fl => by
    unfold excBitWire oneWireExc notInWireExc
    split <;> split <;> unfold SIMBASEexc at * <;> omega
  have hOuter := loopE_spec (w := w) B excP1 excP2 (by decide) (by decide) (by decide) (.reg rM) (by decide) _
    σ0 p hc0
    (hZ0 excP1 (by decide) (by decide) (by decide))
    (hZ0 excP2 (by decide) (by decide) (by decide))
    (by simp only [Ex.AllLe, hG0_M]; omega)
    300000 5 (by decide)
    (fun i => (List.range (Mexc c)).flatMap fun j => E (Wexc c) (cellNG (1 + Mexc c + i * Mexc c + j)))
    (fun i hi => by
      have hiM : i < Mexc c := by simpa only [Ex.eval, hG0_M] using hi
      let τi := setR (setR σ0 excP1 i) excP2 (Mexc c - i)
      have hτiEq : setR (setR σ0 excP1 i) excP2 (Ex.eval σ0 (.reg rM) - i) = τi := by simp [τi, Ex.eval, hG0_M]
      rw [hτiEq]
      have hInner := loopE_spec (w := w) B excP3 excMD (by decide) (by decide) (by decide) (.reg rM) (by decide) _
        τi p ((hc0.setR _ (by decide) _).setR _ (by decide) _)
        (by simp (disch := decide) only [τi, setR_other, hZ0 excP3 (by decide) (by decide) (by decide)])
        (by simp (disch := decide) only [τi, setR_other, hZ0 excMD (by decide) (by decide) (by decide)])
        (by simp (disch := decide) only [Ex.AllLe, τi, setR_other, hG0_M]; omega)
        280000 4 (by decide)
        (fun j => E (Wexc c) (cellNG (1 + Mexc c + i * Mexc c + j)))
        (fun j hj => by
          have hjM : j < Mexc c := by simpa (disch := decide) only [Ex.eval, τi, setR_other, hG0_M] using hj
          let u := 1 + Mexc c + i * Mexc c + j
          have huLt : u < CELLSexc c := by
            unfold u CELLSexc
            have : i * Mexc c + j < Mexc c * Mexc c := by
              have h1 : (i + 1) * Mexc c ≤ Mexc c * Mexc c := Nat.mul_le_mul_right _ hiM
              rw [Nat.succ_mul] at h1; omega
            omega
          let τ0 := setR (setR τi excP3 j) excMD (Mexc c - j)
          have hτ0Eq : setR (setR τi excP3 j) excMD (Ex.eval τi (.reg rM) - j) = τ0 := by
            simp (disch := decide) only [τ0, τi, Ex.eval, setR_other, hG0_M]
          rw [hτ0Eq]
          have hcτ0 : Clean τ0 := (((hc0.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
          have hSetU := setE_to (w := w) B excU (by decide)
            (.add (.add (.add (.const 1) (.reg rM)) (.mul (.reg excP1) (.reg rM))) (.reg excP3))
            (by decide) τ0 p hcτ0
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ0, τi, setR_other, setR_same, hG0_M]
                have hiMM : i * Mexc c ≤ CELLSexc c := by unfold u at huLt; omega
                exact ⟨by omega, ⟨by omega, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩, by omega⟩)
            (by simp (disch := decide) only [τ0, τi, setR_other, hZ0 excU (by decide) (by decide) (by decide)])
            u (by simp (disch := decide) only [Ex.eval, τ0, τi, setR_other, setR_same, hG0_M, u]) (by decide)
          let τ := setR τ0 excU u
          have hGτ : ∀ r : Rg, r.val ≤ 18 → τ r = EXCG c r := fun r hr => by
            have e1 : r ≠ excU := fun e => by subst e; revert hr; decide
            have e2 : r ≠ excMD := fun e => by subst e; revert hr; decide
            have e3 : r ≠ excP3 := fun e => by subst e; revert hr; decide
            have e4 : r ≠ excP2 := fun e => by subst e; revert hr; decide
            have e5 : r ≠ excP1 := fun e => by subst e; revert hr; decide
            simp [τ, τ0, τi, setR_other _ _ e1, setR_other _ _ e2, setR_other _ _ e3, setR_other _ _ e4, setR_other _ _ e5, hG0 r hr]
          have hGτ_OQ : τ rOQ = c.output.val := hGτ rOQ (by decide)
          have hcτ : Clean τ := hcτ0.setR _ (by decide) _
          have hZτ : ∀ r : Rg, 19 ≤ r.val → r ≠ excT → r ≠ excH → r ≠ excU → r ≠ excP1 → r ≠ excP2 → r ≠ excP3 → r ≠ excMD → τ r = 0 :=
            fun r hr e1 e2 e3 e4 e5 e6 e7 => by
              simp [τ, τ0, τi, setR_other _ _ e3, setR_other _ _ e7, setR_other _ _ e6, setR_other _ _ e5, setR_other _ _ e4, hZ0 r hr e1 e2]
          let mW := if cellActive c u then excBitWire c c.output.val (cellFlips c u c.output.val) else 0
          have hIf := ifE_spec (w := w) B (.sub (.add (.reg excP1) (.const 1)) (.reg excP3)) _ _ τ
            (setR τ excW1 mW) p p (cb B 6000 2) []
            (hcτ rCF exc_rCF_mem_scratch) (fun s hs => hcτ s (exc_tmps_sub_scratch s hs))
            (by decide) (by decide)
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ, τ0, τi, setR_other, setR_same]; omega)
            (fun hz => by
              have hij : i < j := by simp (disch := decide) only [Ex.eval, τ, τ0, τi, setR_other, setR_same] at hz; omega
              have hAct : cellActive c u = true := by rw [(exc_cellActive_regions c).2.2 i j hiM hjM]; simp [hij]
              have hFl : cellFlips c u c.output.val = decide (i = c.output.val ∨ j = c.output.val) :=
                (exc_cellFlips_regions c c.output.val).2.2 i j hiM hjM hij
              have hmW : mW = excBitWire c c.output.val (decide (i = c.output.val ∨ j = c.output.val)) := by
                simp [mW, hAct, hFl]
              rw [hmW]
              have hIf1 := ifE_spec (w := w) B (eExcEq (.reg excP1) (.reg rOQ)) _ _ τ
                (setR τ excW1 (excBitWire c c.output.val (decide (i = c.output.val ∨ j = c.output.val)))) p p (cb B 4000 2) []
                (hcτ rCF exc_rCF_mem_scratch) (fun s hs => hcτ s (exc_tmps_sub_scratch s hs))
                (by decide) (by decide)
                (by simp (disch := decide) only [eExcEq, Ex.AllLe, Ex.eval, τ, τ0, τi, setR_other, setR_same, hG0_OQ]; omega)
                (fun hz1 => by
                  have heq : i = c.output.val := by simp (disch := decide) only [eExcEq, Ex.eval, τ, τ0, τi, setR_other, setR_same, hG0_OQ] at hz1; omega
                  simp only [heq, true_or, decide_true]
                  have hsb := excSetBitWire_spec (w := w) c B excW1 (by decide) (.reg rOQ) (by decide) (by decide) (by decide) true τ p hcτ
                    (hZτ excW1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                    (hGτ rANC (by decide)) (hGτ cwB (by decide)) (hGτ cwA (by decide))
                    (by simp only [Ex.AllLe, hGτ_OQ]; omega) (by simp only [Ex.eval, hGτ_OQ]; exact hOutLe) (by omega)
                  exact (by simpa only [Ex.eval, hGτ_OQ] using hsb : Runs w _ τ p _ p (cb B 2000 2) []).mono (cb_c (by decide)))
                (fun hnz1 => by
                  have hne1 : i ≠ c.output.val := by simp (disch := decide) only [eExcEq, Ex.eval, τ, τ0, τi, setR_other, setR_same, hG0_OQ] at hnz1; omega
                  have hIf2 := ifE_spec (w := w) B (eExcEq (.reg excP3) (.reg rOQ)) _ _ τ
                    (setR τ excW1 (excBitWire c c.output.val (decide (i = c.output.val ∨ j = c.output.val)))) p p (cb B 2000 2) []
                    (hcτ rCF exc_rCF_mem_scratch) (fun s hs => hcτ s (exc_tmps_sub_scratch s hs))
                    (by decide) (by decide)
                    (by simp (disch := decide) only [eExcEq, Ex.AllLe, Ex.eval, τ, τ0, τi, setR_other, setR_same, hG0_OQ]; omega)
                    (fun hz2 => by
                      have heq2 : j = c.output.val := by simp (disch := decide) only [eExcEq, Ex.eval, τ, τ0, τi, setR_other, setR_same, hG0_OQ] at hz2; omega
                      simp only [heq2, or_true, decide_true]
                      have hsb := excSetBitWire_spec (w := w) c B excW1 (by decide) (.reg rOQ) (by decide) (by decide) (by decide) true τ p hcτ
                        (hZτ excW1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                        (hGτ rANC (by decide)) (hGτ cwB (by decide)) (hGτ cwA (by decide))
                        (by simp only [Ex.AllLe, hGτ_OQ]; omega) (by simp only [Ex.eval, hGτ_OQ]; exact hOutLe) (by omega)
                      simpa only [Ex.eval, hGτ_OQ] using hsb)
                    (fun hnz2 => by
                      have hne2 : j ≠ c.output.val := by simp (disch := decide) only [eExcEq, Ex.eval, τ, τ0, τi, setR_other, setR_same, hG0_OQ] at hnz2; omega
                      simp only [hne1, hne2, or_self, decide_false]
                      have hsb := excSetBitWire_spec (w := w) c B excW1 (by decide) (.reg rOQ) (by decide) (by decide) (by decide) false τ p hcτ
                        (hZτ excW1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                        (hGτ rANC (by decide)) (hGτ cwB (by decide)) (hGτ cwA (by decide))
                        (by simp only [Ex.AllLe, hGτ_OQ]; omega) (by simp only [Ex.eval, hGτ_OQ]; exact hOutLe) (by omega)
                      simpa only [Ex.eval, hGτ_OQ] using hsb)
                  have dCc2 : cb B (eExcEq (.reg excP3) (.reg rOQ)).cc (eExcEq (.reg excP3) (.reg rOQ)).dd ≤ cb B 500 2 :=
                    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                  have hlin2 : 6 * B + 6 ≤ cb B 12 2 :=
                    Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                  exact hIf2.mono (by unfold cb at dCc2 hlin2 ⊢; omega))
              have dCc1 : cb B (eExcEq (.reg excP1) (.reg rOQ)).cc (eExcEq (.reg excP1) (.reg rOQ)).dd ≤ cb B 500 2 :=
                Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
              have hlin2 : 6 * B + 6 ≤ cb B 12 2 :=
                Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
              exact hIf1.mono (by unfold cb at dCc1 hlin2 ⊢; omega))
            (fun hnz => by
              have hge : ¬ i < j := by simp (disch := decide) only [Ex.eval, τ, τ0, τi, setR_other, setR_same] at hnz; omega
              have hInact : cellActive c u = false := by rw [(exc_cellActive_regions c).2.2 i j hiM hjM]; simp [hge]
              have hmW0 : mW = 0 := by simp [mW, hInact]
              rw [hmW0, setR_of_eq _ _ _ (hZτ excW1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
              exact ⟨0, Nat.zero_le _, Exec.skip _ _⟩)
          let τ1 := setR τ excW1 mW
          have hmWLe : mW ≤ Wexc c := by dsimp only [mW]; split; exact hBitLe _; exact Nat.zero_le _
          have hC := excEmitAccCell_spec (w := w) c B τ1 p
            (fun r hr => by change setR τ excW1 _ r = EXCG c r; rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hGτ r hr)
            (hcτ.setR _ (by decide) _)
            (by simp (disch := decide) only [τ1, setR_other, hZτ excI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp (disch := decide) only [τ1, setR_other, hZτ excIC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp (disch := decide) only [τ1, setR_other, hZτ excJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp (disch := decide) only [τ1, setR_other, hZτ excJC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            ⟨by simp (disch := decide) only [τ1, setR_other, hZτ excA1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ excA2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ excA3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ excA4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
            ⟨by simp (disch := decide) only [τ1, setR_other, hZτ cwQ1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ cwQ2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ cwQ3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ cwQ4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
            ⟨by simp (disch := decide) only [τ1, setR_other, hZτ rG1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ rG2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ rG3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
            (by simp (disch := decide) only [τ1, setR_other, hZτ excW2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp (disch := decide) only [τ1, τ, τ0, τi, σ0, setR_other, setR_same]; exact hT)
            (by simp (disch := decide) only [τ1, τ, setR_other, setR_same]; exact huLt)
            (by simp only [τ1, setR_same]; exact hmWLe) hB
          have hclW := clear_spec (w := w) excW1 τ1 p
          rw [show setR τ1 excW1 0 = τ by simp only [τ1, setR_setR, setR_of_eq _ _ _ (hZτ excW1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]] at hclW
          have hclU := clear_spec (w := w) excU τ p
          have hτ0U : τ0 excU = 0 := by simp (disch := decide) only [τ0, τi, setR_other, hZ0 excU (by decide) (by decide) (by decide)]
          rw [show setR τ excU 0 = τ0 by rw [show τ = setR τ0 excU u from rfl, setR_setR, setR_of_eq τ0 excU 0 hτ0U]] at hclU
          refine ((hSetU.seq (hIf.seq (hC.seq (hclW.seq hclU)))).mono ?_).out ?_
          · have d620 := cb_d (B := B) (c := 620) (d := 2) (d' := 4) (by decide)
            have d6k := cb_d (B := B) (c := 6000) (d := 2) (d' := 4) (by decide)
            have dCc : cb B (Ex.sub (.add (.reg excP1) (.const 1)) (.reg excP3)).cc
                (Ex.sub (.add (.reg excP1) (.const 1)) (.reg excP3)).dd ≤ cb B 500 4 :=
              Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have hlin4 : 18 * B + 10 ≤ cb B 30 4 :=
              Nat.le_trans (cb_lin (B := B) 18 10 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
            have h1 : τ1 excW1 ≤ B := by simp only [τ1, setR_same]; omega
            have h2 : τ excU ≤ B := by simp [τ, setR_same]; omega
            unfold cb at d620 d6k dCc hlin4 ⊢; omega
          · simp only [List.nil_append, List.append_nil, τ1, τ, τ0, τi, σ0, setR_same,
              setR_other _ _ (by decide : excT ≠ excW1), setR_other _ _ (by decide : excT ≠ excU),
              setR_other _ _ (by decide : excT ≠ excMD), setR_other _ _ (by decide : excT ≠ excP3),
              setR_other _ _ (by decide : excT ≠ excP2), setR_other _ _ (by decide : excT ≠ excP1),
              setR_other _ _ (by decide : excT ≠ excH), setR_other _ _ (by decide : excU ≠ excW1), mW, cellNG, u])
      simp (disch := decide) only [Ex.eval, τi, setR_other, hG0_M] at hInner
      exact hInner.mono (cb_c (by decide)))
  simp only [Ex.eval, hG0_M] at hOuter
  exact hOuter.mono (cb_c (by decide))


private theorem excEmitAccBlock_tail_spec {n : Nat} (c : QuantumCircuit n) (B p T H : Nat)
    (hH : H ≤ 2 * Lexc c)
    (hB : 500 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let σ0 := setR (setR (EXCG c) excT T) excH H
    let accEnd := ACCBASEexc c + Bexc c + (CELLSexc c - 1) * ACCCELLexc c + MULSexc c + Bexc c
    let eAccEnd : Ex NR :=
      .add (.add (.add (.add (.reg excACCBASE) (.reg cwB))
        (.mul (.sub (.reg excCELLS) (.const 1)) (.reg excACCCELL))) (.reg excMULS)) (.reg cwB)
    let eCar0 : Ex NR := .add (.reg excACCTAIL) (.mul (.const 4) (.reg cwB))
    let twoAcc := ACCTAILexc c
    let threeAcc := ACCTAILexc c + Bexc c
    let thresh := ACCTAILexc c + 2 * Bexc c
    let diff := ACCTAILexc c + 3 * Bexc c
    let car0 := ACCTAILexc c + 4 * Bexc c
    Runs (encodeQuantumCircuit c)
      (.seq (setE excW2 eAccEnd)
        (.seq (excEmitAddSubEx false (.reg excW2) (.reg excW2) (.reg excACCTAIL) eCar0)
          (.seq (excEmitAddSubEx false (.reg excACCTAIL) (.reg excW2)
                  (.add (.reg excACCTAIL) (.reg cwB)) (.add eCar0 (.reg cwC)))
            (.seq (ifE (.sub (.add (.reg excH) (.const 2)) (.reg cwB))
                    (notM (.add (.add (.reg excACCTAIL) (.mul (.const 2) (.reg cwB))) (.add (.reg excH) (.const 1))))
                    .skip)
              (.seq (excEmitAddSubEx true
                      (.add (.reg excACCTAIL) (.reg cwB))
                      (.add (.reg excACCTAIL) (.mul (.const 2) (.reg cwB)))
                      (.add (.reg excACCTAIL) (.mul (.const 3) (.reg cwB)))
                      (.add eCar0 (.mul (.const 2) (.reg cwC))))
                (.seq (notM (.reg cwOUT))
                  (.seq (copyM (.add (.add (.reg excACCTAIL) (.mul (.const 3) (.reg cwB)))
                                     (.sub (.reg cwB) (.const 1)))
                               (.reg cwOUT))
                        (clear excW2))))))))
      σ0 p σ0 p (cb B 300000 6)
      (E (Wexc c) (
        addSubG (Bexc c) false accEnd accEnd twoAcc car0 ++
        addSubG (Bexc c) false twoAcc accEnd threeAcc (car0 + Cexc c) ++
        (if H + 1 < Bexc c then notG (thresh + (H + 1)) else []) ++
        addSubG (Bexc c) true threeAcc thresh diff (car0 + 2 * Cexc c) ++
        notG (OUTexc c) ++
        copyG (diff + (Bexc c - 1)) (OUTexc c))) := by
  intro σ0 accEnd eAccEnd eCar0 twoAcc threeAcc thresh diff car0
  have hbd := exc_layout_bounds c
  have hord := excLayout_order c
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hB0 : Bexc c ≤ B := by omega
  let w := encodeQuantumCircuit c
  have hG0 : ∀ r : Rg, r.val ≤ 18 → σ0 r = EXCG c r := fun r hr => by
    have h1 : r ≠ excH := fun e => by subst e; revert hr; decide
    have h2 : r ≠ excT := fun e => by subst e; revert hr; decide
    simp [σ0, setR_other _ _ h1, setR_other _ _ h2]
  have hG0_B : σ0 cwB = Bexc c := hG0 cwB (by decide)
  have hG0_AB : σ0 excACCBASE = ACCBASEexc c := hG0 excACCBASE (by decide)
  have hG0_CL : σ0 excCELLS = CELLSexc c := hG0 excCELLS (by decide)
  have hG0_AC : σ0 excACCCELL = ACCCELLexc c := hG0 excACCCELL (by decide)
  have hG0_MU : σ0 excMULS = MULSexc c := hG0 excMULS (by decide)
  have hc0 : Clean σ0 := ((EXCG_clean c).setR _ (by decide) _).setR _ (by decide) _
  have hZ0 : ∀ r : Rg, 19 ≤ r.val → r ≠ excT → r ≠ excH → σ0 r = 0 := fun r hr e1 e2 => by
    simp [σ0, setR_other _ _ e2, setR_other _ _ e1]; exact EXCG_hi c r hr
  have hAccEndLe : accEnd ≤ ACCTAILexc c := by
    have h1 : (CELLSexc c - 1) * ACCCELLexc c + ACCCELLexc c = CELLSexc c * ACCCELLexc c := by
      rw [← Nat.succ_mul]; congr 1; omega
    have h2 : MULSexc c + Bexc c ≤ ACCCELLexc c := by unfold ACCCELLexc; omega
    unfold accEnd; omega
  have hSetEnd := setE_to (w := w) B excW2 (by decide) eAccEnd (by decide) σ0 p hc0
    (by simp only [eAccEnd, Ex.AllLe, Ex.eval, hG0_AB, hG0_B, hG0_CL, hG0_AC, hG0_MU]
        have h1 : (CELLSexc c - 1) * ACCCELLexc c ≤ CELLSexc c * ACCCELLexc c := Nat.mul_le_mul_right _ (by omega)
        exact ⟨by omega, ⟨by omega, ⟨by omega, ⟨by omega, by omega, by omega⟩, ⟨by omega, ⟨by omega, by omega⟩, by omega⟩⟩, by omega⟩, by omega⟩)
    (hZ0 excW2 (by decide) (by decide) (by decide)) accEnd
    (by simp only [eAccEnd, Ex.eval, hG0_AB, hG0_B, hG0_CL, hG0_AC, hG0_MU, accEnd]) (by decide)
  let σT := setR σ0 excW2 accEnd
  have hcT : Clean σT := hc0.setR _ (by decide) _
  have hGT : ∀ r : Rg, r.val ≤ 18 → σT r = EXCG c r := fun r hr => by
    change setR σ0 excW2 accEnd r = EXCG c r
    rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hG0 r hr
  have hGT_B : σT cwB = Bexc c := hGT cwB (by decide)
  have hGT_C : σT cwC = Cexc c := hGT cwC (by decide)
  have hGT_W : σT rW = Wexc c := hGT rW (by decide)
  have hGT_AT : σT excACCTAIL = ACCTAILexc c := hGT excACCTAIL (by decide)
  have hGT_OUT : σT cwOUT = OUTexc c := hGT cwOUT (by decide)
  have hZT : ∀ r : Rg, 20 ≤ r.val → r ≠ excT → r ≠ excH → σT r = 0 := fun r hr e1 e2 => by
    have : r ≠ excW2 := fun e => by subst e; revert hr; decide
    change setR σ0 excW2 accEnd r = 0
    rw [setR_other _ _ this]; exact hZ0 r (by omega) e1 e2
  have hT1 := excEmitAddSubEx_spec (w := w) B false (.reg excW2) (.reg excW2) (.reg excACCTAIL) eCar0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σT p hcT
    (hZT excA1 (by decide) (by decide) (by decide)) (hZT excA2 (by decide) (by decide) (by decide))
    (hZT excA3 (by decide) (by decide) (by decide)) (hZT excA4 (by decide) (by decide) (by decide))
    (hZT cwQ1 (by decide) (by decide) (by decide)) (hZT cwQ2 (by decide) (by decide) (by decide))
    (hZT cwQ3 (by decide) (by decide) (by decide)) (hZT cwQ4 (by decide) (by decide) (by decide))
    (by omega) (by rw [hGT_B]; exact hB0)
    (by simp [Ex.AllLe, σT, setR_same]; omega) (by simp [Ex.AllLe, σT, setR_same]; omega)
    (by simp [Ex.AllLe, hGT_AT]; omega)
    (by simp [eCar0, Ex.AllLe, Ex.eval, hGT_AT, hGT_B]; omega)
    (by simp [eCar0, Ex.eval, σT, setR_same, hGT_AT, hGT_B, hGT_W]; omega)
  simp only [eCar0, Ex.eval, σT, setR_same, hGT_AT, hGT_B, hGT_W] at hT1
  have hT2 := excEmitAddSubEx_spec (w := w) B false (.reg excACCTAIL) (.reg excW2)
    (.add (.reg excACCTAIL) (.reg cwB)) (.add eCar0 (.reg cwC))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σT p hcT
    (hZT excA1 (by decide) (by decide) (by decide)) (hZT excA2 (by decide) (by decide) (by decide))
    (hZT excA3 (by decide) (by decide) (by decide)) (hZT excA4 (by decide) (by decide) (by decide))
    (hZT cwQ1 (by decide) (by decide) (by decide)) (hZT cwQ2 (by decide) (by decide) (by decide))
    (hZT cwQ3 (by decide) (by decide) (by decide)) (hZT cwQ4 (by decide) (by decide) (by decide))
    (by omega) (by rw [hGT_B]; exact hB0)
    (by simp [Ex.AllLe, hGT_AT]; omega) (by simp [Ex.AllLe, σT, setR_same]; omega)
    (by simp [Ex.AllLe, Ex.eval, hGT_AT, hGT_B]; omega)
    (by simp [eCar0, Ex.AllLe, Ex.eval, hGT_AT, hGT_B, hGT_C]; omega)
    (by simp [eCar0, Ex.eval, σT, setR_same, hGT_AT, hGT_B, hGT_C, hGT_W]; omega)
  simp only [eCar0, Ex.eval, σT, setR_same, hGT_AT, hGT_B, hGT_C, hGT_W] at hT2
  have hTHv : σT excH = H := by simp (disch := decide) only [σT, σ0, setR_other, setR_same]
  have hT3 := ifE_spec (w := w) B (.sub (.add (.reg excH) (.const 2)) (.reg cwB)) _ _ σT σT p p (cb B 3000 2)
    (E (Wexc c) (if H + 1 < Bexc c then notG (ACCTAILexc c + 2 * Bexc c + (H + 1)) else []))
    (hcT rCF exc_rCF_mem_scratch) (fun s hs => hcT s (exc_tmps_sub_scratch s hs))
    (by decide) (by decide)
    (by simp [Ex.AllLe, Ex.eval, hTHv, hGT_B]; unfold Lexc at hH; omega)
    (fun hz => by
      have hlt : H + 1 < Bexc c := by simp [Ex.eval, hTHv, hGT_B] at hz; omega
      simp only [hlt, ↓reduceIte]
      have hn := notM_spec (w := w) B (.add (.add (.reg excACCTAIL) (.mul (.const 2) (.reg cwB))) (.add (.reg excH) (.const 1)))
        (by decide) σT p hcT
        (by simp [Ex.AllLe, Ex.eval, hTHv, hGT_AT, hGT_B]; omega)
        (by simp [Ex.eval, hTHv, hGT_AT, hGT_B, hGT_W]; omega)
      simpa only [Ex.eval, hTHv, hGT_AT, hGT_B, hGT_W] using hn)
    (fun hnz => by
      have hge : ¬ H + 1 < Bexc c := by simp [Ex.eval, hTHv, hGT_B] at hnz; omega
      simp only [hge, ↓reduceIte, E_nil]
      exact ⟨0, Nat.zero_le _, Exec.skip _ _⟩)
  have hT4 := excEmitAddSubEx_spec (w := w) B true
    (.add (.reg excACCTAIL) (.reg cwB))
    (.add (.reg excACCTAIL) (.mul (.const 2) (.reg cwB)))
    (.add (.reg excACCTAIL) (.mul (.const 3) (.reg cwB)))
    (.add eCar0 (.mul (.const 2) (.reg cwC)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σT p hcT
    (hZT excA1 (by decide) (by decide) (by decide)) (hZT excA2 (by decide) (by decide) (by decide))
    (hZT excA3 (by decide) (by decide) (by decide)) (hZT excA4 (by decide) (by decide) (by decide))
    (hZT cwQ1 (by decide) (by decide) (by decide)) (hZT cwQ2 (by decide) (by decide) (by decide))
    (hZT cwQ3 (by decide) (by decide) (by decide)) (hZT cwQ4 (by decide) (by decide) (by decide))
    (by omega) (by rw [hGT_B]; exact hB0)
    (by simp [Ex.AllLe, Ex.eval, hGT_AT, hGT_B]; omega)
    (by simp [Ex.AllLe, Ex.eval, hGT_AT, hGT_B]; omega)
    (by simp [Ex.AllLe, Ex.eval, hGT_AT, hGT_B]; omega)
    (by simp [eCar0, Ex.AllLe, Ex.eval, hGT_AT, hGT_B, hGT_C]; omega)
    (by simp [eCar0, Ex.eval, σT, hGT_AT, hGT_B, hGT_C, hGT_W]; omega)
  simp only [eCar0, Ex.eval, σT, hGT_AT, hGT_B, hGT_C, hGT_W] at hT4
  have hT5 := notM_spec (w := w) B (.reg cwOUT) (by decide) σT p hcT
    (by simp [Ex.AllLe, hGT_OUT]; omega)
    (by simp [Ex.eval, hGT_OUT, hGT_W]; omega)
  simp only [Ex.eval, hGT_OUT, hGT_W] at hT5
  have hT6 := copyM_spec (w := w) B
    (.add (.add (.reg excACCTAIL) (.mul (.const 3) (.reg cwB))) (.sub (.reg cwB) (.const 1)))
    (.reg cwOUT) (by decide) (by decide) σT p hcT
    (by simp [Ex.AllLe, Ex.eval, hGT_AT, hGT_B]; omega)
    (by simp [Ex.AllLe, hGT_OUT]; omega)
    (by simp [Ex.eval, hGT_AT, hGT_B, hGT_OUT, hGT_W]; omega)
  simp only [Ex.eval, hGT_AT, hGT_B, hGT_OUT, hGT_W] at hT6
  have hClW2 := clear_spec (w := w) excW2 σT p
  rw [show setR σT excW2 0 = σ0 by simp only [σT, setR_setR, setR_of_eq _ _ _ (hZ0 excW2 (by decide) (by decide) (by decide))]] at hClW2
  refine ((hSetEnd.seq (hT1.seq (hT2.seq (hT3.seq (hT4.seq (hT5.seq (hT6.seq hClW2))))))).mono ?_).out ?_
  · have d620 := cb_d (B := B) (c := 620) (d := 2) (d' := 6) (by decide)
    have d72k := cb_d (B := B) (c := 72000) (d := 3) (d' := 6) (by decide)
    have d3k := cb_d (B := B) (c := 3000) (d := 2) (d' := 6) (by decide)
    have d6k := cb_d (B := B) (c := 6000) (d := 2) (d' := 6) (by decide)
    have dCc : cb B (Ex.sub (.add (.reg excH) (.const 2)) (.reg cwB)).cc
        (Ex.sub (.add (.reg excH) (.const 2)) (.reg cwB)).dd ≤ cb B 500 6 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hlin6 : 12 * B + 10 ≤ cb B 30 6 :=
      Nat.le_trans (cb_lin (B := B) 12 10 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    have hW2val : σT excW2 = accEnd := setR_same _ _ _
    rw [hW2val]
    unfold cb at d620 d72k d3k d6k dCc hlin6 ⊢; omega
  · simp only [E_append, List.nil_append, List.append_nil, List.append_assoc, twoAcc, threeAcc, thresh, diff, car0]

theorem excEmitAccBlock_spec {n : Nat} (c : QuantumCircuit n) (B p T H : Nat)
    (hT : T ≤ Lexc c) (hH : H ≤ 2 * Lexc c)
    (hB : 500 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let σ0 := setR (setR (EXCG c) excT T) excH H
    Runs (encodeQuantumCircuit c) excEmitAccBlock σ0 p σ0 p (cb B 1200000 6)
      (E (Wexc c) (excAccBlockNG c T H)) := by
  intro σ0
  have hbd := exc_layout_bounds c
  have hord := excLayout_order c
  have hWdef : Wexc c = n + Aexc c := rfl
  have hW : Wexc c ≤ B := by omega
  have hB0 : Bexc c ≤ B := by omega
  let w := encodeQuantumCircuit c
  let cellNG (u : Nat) : List NG :=
    let B0 := Bexc c
    let MULS := MULSexc c
    let tabBase := excTabBase c T
    let cb0 := ACCBASEexc c + B0 + u * ACCCELLexc c
    let accAtU := if u = 0 then ACCBASEexc c else ACCBASEexc c + B0 + (u - 1) * ACCCELLexc c + MULS + B0
    let maskW := if cellActive c u then excBitWire c c.output.val (cellFlips c u c.output.val) else 0
    mulRegG B0 (tabBase + u * B0) (tabBase + u * B0) cb0 ++
    andRegG B0 maskW (mulOut B0 cb0) (cb0 + MULS) ++
    addSubG B0 false accAtU (cb0 + MULS) (cb0 + MULS + B0) (cb0 + MULS + 2 * B0)
  have hG0 : ∀ r : Rg, r.val ≤ 18 → σ0 r = EXCG c r := fun r hr => by
    have h1 : r ≠ excH := fun e => by subst e; revert hr; decide
    have h2 : r ≠ excT := fun e => by subst e; revert hr; decide
    simp [σ0, setR_other _ _ h1, setR_other _ _ h2]
  have hG0_OQ : σ0 rOQ = c.output.val := hG0 rOQ (by decide)
  have hG0_M : σ0 rM = Mexc c := hG0 rM (by decide)
  have hG0_B : σ0 cwB = Bexc c := hG0 cwB (by decide)
  have hG0_C : σ0 cwC = Cexc c := hG0 cwC (by decide)
  have hG0_W : σ0 rW = Wexc c := hG0 rW (by decide)
  have hG0_OUT : σ0 cwOUT = OUTexc c := hG0 cwOUT (by decide)
  have hG0_AB : σ0 excACCBASE = ACCBASEexc c := hG0 excACCBASE (by decide)
  have hG0_AT : σ0 excACCTAIL = ACCTAILexc c := hG0 excACCTAIL (by decide)
  have hG0_CL : σ0 excCELLS = CELLSexc c := hG0 excCELLS (by decide)
  have hG0_AC : σ0 excACCCELL = ACCCELLexc c := hG0 excACCCELL (by decide)
  have hG0_MU : σ0 excMULS = MULSexc c := hG0 excMULS (by decide)
  have hc0 : Clean σ0 := ((EXCG_clean c).setR _ (by decide) _).setR _ (by decide) _
  have hZ0 : ∀ r : Rg, 19 ≤ r.val → r ≠ excT → r ≠ excH → σ0 r = 0 := fun r hr e1 e2 => by
    simp [σ0, setR_other _ _ e2, setR_other _ _ e1]; exact EXCG_hi c r hr
  have hOutLe : c.output.val < Mexc c := c.output.isLt
  have hBitLe : ∀ fl : Bool, excBitWire c c.output.val fl ≤ Wexc c := fun fl => by
    unfold excBitWire oneWireExc notInWireExc
    split <;> split <;> unfold SIMBASEexc at * <;> omega
  -- Helper: run excEmitAccCell; clear excW1 when excU = u and excW1 = maskW
  have hCellRun : ∀ (τ : Regs NR) (u : Nat),
      (∀ r : Rg, r.val ≤ 18 → τ r = EXCG c r) → Clean τ →
      τ excI = 0 → τ excIC = 0 → τ excJ = 0 → τ excJC = 0 →
      (τ excA1 = 0 ∧ τ excA2 = 0 ∧ τ excA3 = 0 ∧ τ excA4 = 0) →
      (τ cwQ1 = 0 ∧ τ cwQ2 = 0 ∧ τ cwQ3 = 0 ∧ τ cwQ4 = 0) →
      (τ rG1 = 0 ∧ τ rG2 = 0 ∧ τ rG3 = 0) → τ excW2 = 0 →
      τ excT = T → τ excU = u → u < CELLSexc c →
      τ excW1 = (if cellActive c u then excBitWire c c.output.val (cellFlips c u c.output.val) else 0) →
      Runs w (.seq excEmitAccCell (clear excW1)) τ p (setR τ excW1 0) p (cb B 260000 4)
        (E (Wexc c) (cellNG u)) := by
    intro τ u hG hc hI hIC hJ hJC hA hQ hS hW2 hTeq hUeq hu hW1eq
    have hW1le : τ excW1 ≤ Wexc c := by rw [hW1eq]; split; exact hBitLe _; exact Nat.zero_le _
    have hC := excEmitAccCell_spec (w := w) c B τ p hG hc hI hIC hJ hJC hA hQ hS hW2
      (by rw [hTeq]; exact hT) (by rw [hUeq]; exact hu) hW1le hB
    have hcl := clear_spec (w := w) excW1 τ p
    refine ((hC.seq hcl).mono ?_).out ?_
    · have hlin4 : 6 * B + 2 ≤ cb B 10 4 :=
        Nat.le_trans (cb_lin (B := B) 6 2 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
      unfold cb at hlin4 ⊢; omega
    · simp only [List.append_nil, hTeq, hUeq, hW1eq, cellNG]
  -- Phase A: u = 0
  have hPhA : Runs w (.seq (excSetBitWire excW1 (.reg rOQ) false) (.seq excEmitAccCell (clear excW1))) σ0 p
      σ0 p (cb B 270000 4) (E (Wexc c) (cellNG 0)) := by
    have hsb := excSetBitWire_spec (w := w) c B excW1 (by decide) (.reg rOQ) (by decide) (by decide) (by decide) false σ0 p hc0
      (hZ0 excW1 (by decide) (by decide) (by decide)) (hG0 rANC (by decide)) hG0_B (hG0 cwA (by decide))
      (by simp only [Ex.AllLe, hG0_OQ]; omega) (by simp only [Ex.eval, hG0_OQ]; exact hOutLe) (by omega)
    let τ1 := setR σ0 excW1 (excBitWire c c.output.val false)
    have hsb' : Runs w (excSetBitWire excW1 (.reg rOQ) false) σ0 p τ1 p (cb B 2000 2) [] := by
      simpa only [Ex.eval, hG0_OQ] using hsb
    have hst := hCellRun τ1 0
      (fun r hr => by change setR σ0 excW1 _ r = EXCG c r; rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hG0 r hr)
      (hc0.setR _ (by decide) _)
      (by simp (disch := decide) only [τ1, setR_other, hZ0 excI (by decide) (by decide) (by decide)])
      (by simp (disch := decide) only [τ1, setR_other, hZ0 excIC (by decide) (by decide) (by decide)])
      (by simp (disch := decide) only [τ1, setR_other, hZ0 excJ (by decide) (by decide) (by decide)])
      (by simp (disch := decide) only [τ1, setR_other, hZ0 excJC (by decide) (by decide) (by decide)])
      ⟨by simp (disch := decide) only [τ1, setR_other, hZ0 excA1 (by decide) (by decide) (by decide)],
       by simp (disch := decide) only [τ1, setR_other, hZ0 excA2 (by decide) (by decide) (by decide)],
       by simp (disch := decide) only [τ1, setR_other, hZ0 excA3 (by decide) (by decide) (by decide)],
       by simp (disch := decide) only [τ1, setR_other, hZ0 excA4 (by decide) (by decide) (by decide)]⟩
      ⟨by simp (disch := decide) only [τ1, setR_other, hZ0 cwQ1 (by decide) (by decide) (by decide)],
       by simp (disch := decide) only [τ1, setR_other, hZ0 cwQ2 (by decide) (by decide) (by decide)],
       by simp (disch := decide) only [τ1, setR_other, hZ0 cwQ3 (by decide) (by decide) (by decide)],
       by simp (disch := decide) only [τ1, setR_other, hZ0 cwQ4 (by decide) (by decide) (by decide)]⟩
      ⟨by simp (disch := decide) only [τ1, setR_other, hZ0 rG1 (by decide) (by decide) (by decide)],
       by simp (disch := decide) only [τ1, setR_other, hZ0 rG2 (by decide) (by decide) (by decide)],
       by simp (disch := decide) only [τ1, setR_other, hZ0 rG3 (by decide) (by decide) (by decide)]⟩
      (by simp (disch := decide) only [τ1, setR_other, hZ0 excW2 (by decide) (by decide) (by decide)])
      (by simp (disch := decide) only [τ1, σ0, setR_other, setR_same])
      (by simp (disch := decide) only [τ1, setR_other, hZ0 excU (by decide) (by decide) (by decide)])
      hord.2.1
      (by simp only [τ1, setR_same, (exc_cellActive_regions c).1, (exc_cellFlips_regions c c.output.val).1, ↓reduceIte])
    rw [show setR τ1 excW1 0 = σ0 by simp only [τ1, setR_setR, setR_of_eq _ _ _ (hZ0 excW1 (by decide) (by decide) (by decide))]] at hst
    have hd2 := cb_d (B := B) (c := 2000) (d := 2) (d' := 4) (by decide)
    exact ((hsb'.seq hst).mono (by unfold cb at hd2 ⊢; omega)).out (by simp)
  -- Phase B: u = 1 + i, i = 0 .. M - 1
  have hPhB : Runs w (loopE excP1 excP2 (.reg rM)
        (.seq (setE excU (.add (.const 1) (.reg excP1)))
          (.seq (ifE (eExcEq (.reg excP1) (.reg rOQ)) (excSetBitWire excW1 (.reg rOQ) true) (excSetBitWire excW1 (.reg rOQ) false))
            (.seq excEmitAccCell (.seq (clear excW1) (clear excU))))))
      σ0 p σ0 p (cb B 280000 5)
      ((List.range (Mexc c)).flatMap fun i => E (Wexc c) (cellNG (1 + i))) := by
    have hL := loopE_spec (w := w) B excP1 excP2 (by decide) (by decide) (by decide) (.reg rM) (by decide) _
      σ0 p hc0
      (hZ0 excP1 (by decide) (by decide) (by decide))
      (hZ0 excP2 (by decide) (by decide) (by decide))
      (by simp only [Ex.AllLe, hG0_M]; omega)
      275000 4 (by decide) (fun i => E (Wexc c) (cellNG (1 + i)))
      (fun i hi => by
        have hiM : i < Mexc c := by simpa only [Ex.eval, hG0_M] using hi
        let τ0 := setR (setR σ0 excP1 i) excP2 (Mexc c - i)
        have hτ0Eq : setR (setR σ0 excP1 i) excP2 (Ex.eval σ0 (.reg rM) - i) = τ0 := by simp [τ0, Ex.eval, hG0_M]
        rw [hτ0Eq]
        have hcτ0 : Clean τ0 := (hc0.setR _ (by decide) _).setR _ (by decide) _
        have hSetU := setE_to (w := w) B excU (by decide) (.add (.const 1) (.reg excP1)) (by decide) τ0 p hcτ0
          (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ0, setR_other, setR_same]; omega)
          (by simp (disch := decide) only [τ0, setR_other, hZ0 excU (by decide) (by decide) (by decide)])
          (1 + i) (by simp (disch := decide) only [Ex.eval, τ0, setR_other, setR_same]) (by decide)
        let τ := setR τ0 excU (1 + i)
        have hGτ : ∀ r : Rg, r.val ≤ 18 → τ r = EXCG c r := fun r hr => by
          have e1 : r ≠ excU := fun e => by subst e; revert hr; decide
          have e2 : r ≠ excP2 := fun e => by subst e; revert hr; decide
          have e3 : r ≠ excP1 := fun e => by subst e; revert hr; decide
          simp [τ, τ0, setR_other _ _ e1, setR_other _ _ e2, setR_other _ _ e3, hG0 r hr]
        have hGτ_OQ : τ rOQ = c.output.val := hGτ rOQ (by decide)
        have hcτ : Clean τ := hcτ0.setR _ (by decide) _
        have hZτ : ∀ r : Rg, 19 ≤ r.val → r ≠ excT → r ≠ excH → r ≠ excU → r ≠ excP1 → r ≠ excP2 → τ r = 0 :=
          fun r hr e1 e2 e3 e4 e5 => by simp [τ, τ0, setR_other _ _ e3, setR_other _ _ e5, setR_other _ _ e4, hZ0 r hr e1 e2]
        let fl := decide (i = c.output.val)
        have hIf := ifE_spec (w := w) B (eExcEq (.reg excP1) (.reg rOQ)) _ _ τ
          (setR τ excW1 (excBitWire c c.output.val fl)) p p (cb B 2000 2) []
          (hcτ rCF exc_rCF_mem_scratch) (fun s hs => hcτ s (exc_tmps_sub_scratch s hs))
          (by decide) (by decide)
          (by simp (disch := decide) only [eExcEq, Ex.AllLe, Ex.eval, τ, τ0, setR_other, setR_same, hG0_OQ]; omega)
          (fun hz => by
            have heq : i = c.output.val := by simp (disch := decide) only [eExcEq, Ex.eval, τ, τ0, setR_other, setR_same, hG0_OQ] at hz; omega
            have hfl : fl = true := by simp [fl, heq]
            rw [hfl]
            have hsb := excSetBitWire_spec (w := w) c B excW1 (by decide) (.reg rOQ) (by decide) (by decide) (by decide) true τ p hcτ
              (hZτ excW1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (hGτ rANC (by decide)) (hGτ cwB (by decide)) (hGτ cwA (by decide))
              (by simp only [Ex.AllLe, hGτ_OQ]; omega) (by simp only [Ex.eval, hGτ_OQ]; exact hOutLe) (by omega)
            simpa only [Ex.eval, hGτ_OQ] using hsb)
          (fun hnz => by
            have hne : i ≠ c.output.val := by simp (disch := decide) only [eExcEq, Ex.eval, τ, τ0, setR_other, setR_same, hG0_OQ] at hnz; omega
            have hfl : fl = false := by simp [fl, hne]
            rw [hfl]
            have hsb := excSetBitWire_spec (w := w) c B excW1 (by decide) (.reg rOQ) (by decide) (by decide) (by decide) false τ p hcτ
              (hZτ excW1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (hGτ rANC (by decide)) (hGτ cwB (by decide)) (hGτ cwA (by decide))
              (by simp only [Ex.AllLe, hGτ_OQ]; omega) (by simp only [Ex.eval, hGτ_OQ]; exact hOutLe) (by omega)
            simpa only [Ex.eval, hGτ_OQ] using hsb)
        let τ1 := setR τ excW1 (excBitWire c c.output.val fl)
        have hclU := clear_spec (w := w) excU τ p
        have hτ0U : τ0 excU = 0 := by simp (disch := decide) only [τ0, setR_other, hZ0 excU (by decide) (by decide) (by decide)]
        rw [show setR τ excU 0 = τ0 by rw [show τ = setR τ0 excU (1 + i) from rfl, setR_setR, setR_of_eq τ0 excU 0 hτ0U]] at hclU
        have hTail : Runs w (.seq excEmitAccCell (.seq (clear excW1) (clear excU))) τ1 p τ0 p (cb B 262000 4) (E (Wexc c) (cellNG (1 + i))) := by
          have hC := excEmitAccCell_spec (w := w) c B τ1 p
            (fun r hr => by change setR τ excW1 _ r = EXCG c r; rw [setR_other _ _ (fun e => by subst e; revert hr; decide)]; exact hGτ r hr)
            (hcτ.setR _ (by decide) _)
            (by simp (disch := decide) only [τ1, setR_other, hZτ excI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp (disch := decide) only [τ1, setR_other, hZτ excIC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp (disch := decide) only [τ1, setR_other, hZτ excJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp (disch := decide) only [τ1, setR_other, hZτ excJC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            ⟨by simp (disch := decide) only [τ1, setR_other, hZτ excA1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ excA2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ excA3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ excA4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
            ⟨by simp (disch := decide) only [τ1, setR_other, hZτ cwQ1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ cwQ2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ cwQ3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ cwQ4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
            ⟨by simp (disch := decide) only [τ1, setR_other, hZτ rG1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ rG2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
             by simp (disch := decide) only [τ1, setR_other, hZτ rG3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
            (by simp (disch := decide) only [τ1, setR_other, hZτ excW2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp (disch := decide) only [τ1, τ, τ0, σ0, setR_other, setR_same]; exact hT)
            (by simp (disch := decide) only [τ1, τ, setR_other, setR_same]; unfold CELLSexc; omega)
            (by simp only [τ1, setR_same]; exact hBitLe _) hB
          have hclW := clear_spec (w := w) excW1 τ1 p
          rw [show setR τ1 excW1 0 = τ by simp only [τ1, setR_setR, setR_of_eq _ _ _ (hZτ excW1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]] at hclW
          refine ((hC.seq (hclW.seq hclU)).mono ?_).out ?_
          · have hlin4 : 12 * B + 4 ≤ cb B 20 4 :=
              Nat.le_trans (cb_lin (B := B) 12 4 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
            have h1 : τ1 excW1 ≤ B := by simp only [τ1, setR_same]; have := hBitLe fl; omega
            have h2 : τ excU ≤ B := by simp [τ, setR_same]; omega
            unfold cb at hlin4 ⊢; omega
          · simp only [List.append_nil, τ1, τ, τ0, σ0, setR_same, setR_other _ _ (by decide : excT ≠ excW1),
              setR_other _ _ (by decide : excT ≠ excU), setR_other _ _ (by decide : excT ≠ excP2),
              setR_other _ _ (by decide : excT ≠ excP1), setR_other _ _ (by decide : excT ≠ excH),
              setR_other _ _ (by decide : excU ≠ excW1), (exc_cellActive_regions c).2.1 i hiM,
              (exc_cellFlips_regions c c.output.val).2.1 i hiM, ↓reduceIte, fl, cellNG]
        refine ((hSetU.seq (hIf.seq hTail)).mono ?_).out (by simp)
        have d620 := cb_d (B := B) (c := 620) (d := 2) (d' := 4) (by decide)
        have d2000 := cb_d (B := B) (c := 2000) (d := 2) (d' := 4) (by decide)
        have dCc : cb B (eExcEq (.reg excP1) (.reg rOQ)).cc (eExcEq (.reg excP1) (.reg rOQ)).dd ≤ cb B 500 4 :=
          Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        have hlin4 : 6 * B + 6 ≤ cb B 12 4 :=
          Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        unfold cb at d620 d2000 dCc hlin4 ⊢; omega)
    simp only [Ex.eval, hG0_M] at hL
    exact hL.mono (cb_c (by decide))
  -- Phase C: u = 1 + M + i * M + j, i = 0 .. M - 1, j = 0 .. M - 1
  have hPhC := excEmitAccBlock_phaseC_spec c B p T H hT hB
  -- Tail: set excW2 := accAt CELLS .. clear excW2
  have hTail := excEmitAccBlock_tail_spec c B p T H hH hB
  refine ((hPhA.seq (hPhB.seq (hPhC.seq hTail))).mono ?_).out ?_
  · have d270k := cb_d (B := B) (c := 270000) (d := 4) (d' := 6) (by decide)
    have d280k := cb_d (B := B) (c := 280000) (d := 5) (d' := 6) (by decide)
    unfold cb at d270k d280k ⊢; omega
  · have hNe0 : 1 + Mexc c + Mexc c * Mexc c ≠ 0 := by omega
    unfold excAccBlockNG
    simp only [E_append, exc_E_flatMap, CELLSexc, flatMap_range_cells, hNe0, ↓reduceIte, List.append_assoc, cellNG]

/-! ### Phase 6: Top-Level Emitter (`excEmitter`) -/

/-- Complete P-uniform register-machine emitter for `compileExcitation c`. -/
def excEmitter : Stmt NR :=
  .seq .rewind
    (.seq excSetup
      (.seq excHeader
        (.seq excEmitInit
          (.seq excEmitAllOps
            (.seq excEmitAccBlock
              (.seq (clear excT) (clear excH)))))))

theorem excEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 500 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w excEmitter (init0 n) w.length (EXCG c) w.length (cb B 5000000 6)
      (encodeClassicalCircuit (compileExcitation c)) := by
  intro w
  have hB100 : 100 * (n + c.ancillas + Aexc c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B := by omega
  let ops := parseExcOps c.gates
  have hTle : ops.length ≤ Lexc c := by
    unfold ops Lexc
    cases hp : parseExcOpsFuel c.gates.length c.gates with
    | none => simp [parseExcOps, parseExcOpsOpt, hp]
    | some ops' =>
      have heq : parseExcOps c.gates = ops' := by simp [parseExcOps, parseExcOpsOpt, hp]
      rw [heq]
      have hgates := parseExcOpsFuel_sound c.gates.length c.gates ops' hp
      have := ExcitationCore.ops_length_le_opsGates_length ops'
      rw [hgates] at this; exact this
  have hHle : ExcitationCore.opsHCount ops ≤ 2 * Lexc c := by
    unfold ops Lexc
    cases hp : parseExcOpsFuel c.gates.length c.gates with
    | none => simp [parseExcOps, parseExcOpsOpt, hp, ExcitationCore.opsHCount]
    | some ops' =>
      have heq : parseExcOps c.gates = ops' := by simp [parseExcOps, parseExcOpsOpt, hp]
      rw [heq]
      have hgates := parseExcOpsFuel_sound c.gates.length c.gates ops' hp
      have := ExcitationCore.opsHCount_le_opsGates_length ops'
      rw [hgates] at this; omega
  have h0 : Runs w .rewind (init0 n) w.length (init0 n) 0 (w.length + 2) [] :=
    ⟨w.length + 2, Nat.le_refl _, Exec.rewind _ _⟩
  have h1 := excSetup_spec c B hB100
  have h2 := excHeader_spec c B w.length hB100
  have h3 := excEmitInit_spec c B w.length hB100
  have h4 := excEmitAllOps_spec c B w.length (by show (encodeQuantumCircuit c).length ≤ B; omega) hB100
  have h5 := excEmitAccBlock_spec c B w.length ops.length (ExcitationCore.opsHCount ops) hTle hHle hB
  let σTH := setR (setR (EXCG c) excT ops.length) excH (ExcitationCore.opsHCount ops)
  have h6 := clear_spec (w := w) excT σTH w.length
  have h7 := clear_spec (w := w) excH (setR σTH excT 0) w.length
  have hBack : setR (setR σTH excT 0) excH 0 = EXCG c := by
    funext r
    by_cases h1' : r = excH; · subst h1'; simp (disch := decide) only [setR_same]; exact (EXCG_hi c excH (by decide)).symm
    by_cases h2' : r = excT; · subst h2'; simp (disch := decide) only [setR_other, setR_same]; exact (EXCG_hi c excT (by decide)).symm
    simp [σTH, setR_other _ _ h1', setR_other _ _ h2']
  rw [hBack] at h7
  refine ((h0.seq (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7))))))).mono ?_).out ?_
  · have d20k := cb_d (B := B) (c := 20000) (d := 3) (d' := 6) (by decide)
    have d4k := cb_d (B := B) (c := 4000) (d := 2) (d' := 6) (by decide)
    have hlin6 : 25 * B + 12 ≤ cb B 40 6 :=
      Nat.le_trans (cb_lin (B := B) 25 12 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    have hTv : σTH excT = ops.length := by simp (disch := decide) only [σTH, setR_other, setR_same]
    have hHv : setR σTH excT 0 excH = ExcitationCore.opsHCount ops := by simp (disch := decide) only [σTH, setR_other, setR_same]
    have hWL : w.length ≤ B := by show (encodeQuantumCircuit c).length ≤ B; omega
    rw [hTv, hHv]
    unfold Lexc at hTle hHle
    unfold cb at d20k d4k hlin6 ⊢; omega
  · simp only [encodeClassicalCircuit, compileExcitation, List.nil_append, List.append_nil]
    change encodeHeader (Aexc c) (OUTexc c) ++
      (E (Wexc c) (excInitNG c) ++
        (E (Wexc c) (excAllOpsNG c 0 ops) ++
         E (Wexc c) (excAccBlockNG c ops.length (ExcitationCore.opsHCount ops)))) =
      encodeHeader (Aexc c) (OUTexc c) ++ E (Wexc c) (compileExcitationNG c)
    rw [← E_append, ← E_append]; simp only [compileExcitationNG, List.append_assoc, ops]

end ExcEmitter

/-! ## 4. Main P-Uniform Collapse Theorems (`excitation_in_uniformP`) -/

/-- **PROVED.** `compileExcitation` preserves P-uniformity on every polynomial-size
    quantum circuit family. -/
theorem compileExcitation_pUniform (f : QuantumFamily) (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformClassical (fun n => compileExcitation (f n)) := by
  have hSize := compileExcitation_size_poly f hAnc hGates
  have hAexc : PolyBounded (fun n => Aexc (f n)) := hSize.1
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  let Bf : Nat → Nat := fun n =>
    500 * (n + (f n).ancillas + Aexc (f n) + (f n).gates.length + Lb n + 100)
  have hBf : PolyBounded Bf :=
    PolyBounded.scale 500
      (PolyBounded.add
        (PolyBounded.add
          (PolyBounded.add
            (PolyBounded.add (PolyBounded.add ⟨1, 1, fun _ => by simp⟩ hAnc) hAexc) hGates)
          hLb)
        (PolyBounded.const 100))
  have hBf1 : PolyBounded (fun n => Bf n + 1) := PolyBounded.add hBf (PolyBounded.const 1)
  have hBf3 : PolyBounded (fun n => (Bf n + 1) ^ 3) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_succ, Nat.pow_two]; exact Nat.le_refl _)
      (PolyBounded.mul (PolyBounded.mul hBf1 hBf1) hBf1)
  have hBf6 : PolyBounded (fun n => (Bf n + 1) ^ 6) :=
    PolyBounded.mono (fun n => by
      have : (Bf n + 1) ^ 6 = (Bf n + 1) ^ 3 * (Bf n + 1) ^ 3 := by
        rw [← Nat.pow_add]
      rw [this]; exact Nat.le_refl _) (PolyBounded.mul hBf3 hBf3)
  have hcost : PolyBounded (fun n => RM.cb (Bf n) 5000000 6) :=
    PolyBounded.mono (fun n => Nat.le_refl _) (PolyBounded.scale 5000000 hBf6)
  unfold PUniformClassical
  refine RM.polyTime_compose hU excEmitter
    (fun n => encodeClassicalCircuit (compileExcitation (f n))) _ hcost ?_
  intro n
  obtain ⟨cost, hle, hexec⟩ :=
    excEmitter_spec (f n) (Bf n) (by have := hlen n; dsimp only [Bf]; omega)
  exact ⟨EXCG (f n), _, cost, hle, hexec⟩

/-- **PROVED (unconditional).** Every language decided by a P-uniform polynomial-size
    canonical bounded-excitation (`≤ 2`) quantum circuit family belongs to `UniformP`. -/
theorem excitation_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hExc : IsExcitationFamily f) :
    UniformP L := by
  have hSize := compileExcitation_size_poly f hAnc hGates
  refine ⟨fun n => compileExcitation (f n),
    compileExcitation_pUniform f hU hAnc hGates,
    hSize.1, hSize.2, ?_⟩
  intro x
  have hcorr := compileExcitation_correct (f x.length) (Bits.ofList x)
  have hiff := ExcitationCore.excitationSimAccept_iff_accepts (f x.length) (Bits.ofList x) (hExc x.length)
  constructor
  · intro hL
    rw [hcorr]
    exact hiff.mpr ((hDec x).1 hL)
  · intro ha
    apply Classical.byContradiction
    intro hn
    rw [hcorr] at ha
    have hacc := hiff.mp ha
    have hrej := (hDec x).2 hn
    have hpow : 1 ≤ 2 ^ (runQuantum (f x.length) (Bits.ofList x)).hadamards := Nat.one_le_two_pow
    simp only [accepts, rejects] at hacc hrej
    omega

/-- **PROVED (composed with `normalizeConeTableau`).** Every language decided by a P-uniform
    polynomial-size quantum circuit family whose `normalizeConeTableau` normal form is a
    canonical bounded-excitation (`≤ 2`) circuit family belongs to `UniformP`. -/
theorem normalizeConeTableau_excitation_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hExc : IsExcitationFamily (fun n => normalizeConeTableau (f n))) :
    UniformP L := by
  refine excitation_in_uniformP
    (TableauToffoliUniform.normalizeConeTableau_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => TableauToffoliCore.normalizeConeTableau_gates_le (f n)) hGates)
    (TableauToffoliCore.normalizeConeTableau_decides hDec)
    hExc


/-! ## 5. Strict Quadruple-Separation Witness (`excitationWitnessFamily`)

We construct an explicit P-uniform polynomial-size canonical bounded-excitation (`≤ 2`)
circuit family `excitationWitnessFamily` on `m = n + 4` qubits (4 ancillas, output wire `0`)
consisting of two sweeps of `n + 2` asymmetric `CCZ` gates touching `output = 0`
(`2 * (n + 2)` asymmetric `CCZ` gates, `4 * (n + 2)` Hadamards, `2 * (n + 2)` Toffolis),
and prove:
1. It is P-uniform (`PUniformQuantum`), linear-size (`6 * (n + 2)` gates, 4 ancillas),
   decides `excWitnessLang` with probability 1, and is accepted verbatim by
   `IsExcitationFamily` / `parseExcOps` / `parseExcOpsOpt`.
2. It escapes **`StabRank`**: `¬ LogStabSplit` (`safeSplitWires = []`, while `toffoliCount = 2 * (n + 2) > 0`).
3. It escapes **`Cutwidth`**: `¬ LogCutwidth`, with linear cutwidth `n + 4 ≤ cutwidth (excitationWitnessFamily n)`.
4. It escapes **`Matchgate`**: `¬ IsMatchgateFamily` (in fact `∀ n, ¬ MatchgateCore.IsMatchgateCircuit (excitationWitnessFamily n)`).
5. It escapes **`SymSubspace`**: `¬ IsSymSubspaceFamily` (in fact `∀ n, ¬ SymSubspaceCore.IsSymSubspaceCircuit (excitationWitnessFamily n)`).
-/

/-- One asymmetric sweep of `n + 2` `CCZ` ops on `n + 4` qubits, all targeting output wire `0`:
    `CCZ(1, 2, 0), CCZ(2, 3, 0), ..., CCZ(n + 2, n + 3, 0)`. -/
def excWitnessSweep (n : Nat) : List (ExcOp (n + 4)) :=
  (List.finRange (n + 2)).map fun i =>
    ExcOp.ccz ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩ ⟨0, by omega⟩
      (by intro h; have := congrArg Fin.val h; simp at this)
      (by intro h; have := congrArg Fin.val h; simp at this)

/-- Two sweeps of `n + 2` asymmetric `CCZ` ops (`2 * (n + 2)` ops total). -/
def excWitnessOps (n : Nat) : List (ExcOp (n + 4)) :=
  excWitnessSweep n ++ excWitnessSweep n

/-- Empty language decided with probability 1 by `excitationWitnessFamily`. -/
def excWitnessLang : Language := fun _ => False

/-- Explicit P-uniform linear-size canonical bounded-excitation (`≤ 2`) witness family. -/
def excitationWitnessFamily (n : Nat) : QuantumCircuit n :=
  { ancillas := 4
    gates := ExcitationCore.opsGates (excWitnessOps n)
    output := ⟨0, by omega⟩ }

private theorem excTrackRun_ccz_list {m anc : Nat} (ops : List (ExcOp m))
    (hccz : ∀ op ∈ ops, ∃ a b c h1 h2, op = ExcOp.ccz a b c h1 h2) :
    excTrackRun anc .empty ops = some .empty := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨a, b, c, h1, h2, rfl⟩ := hccz op (List.mem_cons_self ..)
    simp only [excTrackRun, excTrackStep]
    exact ih (fun x hx => hccz x (List.mem_cons_of_mem _ hx))

private theorem excWitnessOps_all_ccz (n : Nat) :
    ∀ op ∈ excWitnessOps n, ∃ a b c h1 h2, op = ExcOp.ccz a b c h1 h2 := by
  intro op hop
  have hmem : op ∈ excWitnessSweep n := by
    rcases List.mem_append.mp hop with h | h <;> exact h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
  exact ⟨_, _, _, _, _, rfl⟩

theorem excWitnessOps_valid (n : Nat) : ValidExcOps 4 (excWitnessOps n) := by
  unfold ValidExcOps
  rw [excTrackRun_ccz_list (excWitnessOps n) (excWitnessOps_all_ccz n)]
  rfl

/-- `excitationWitnessFamily` is a canonical bounded-excitation (`≤ 2`) family,
    accepted verbatim by `parseExcOps` and `parseExcOpsOpt`. -/
theorem excitationWitnessFamily_in_excitation :
    IsExcitationFamily excitationWitnessFamily ∧
    (∀ n, ExcitationCore.parseExcOps (excitationWitnessFamily n).gates = excWitnessOps n) ∧
    (∀ n, ExcitationCore.parseExcOpsOpt (excitationWitnessFamily n).gates = some (excWitnessOps n)) := by
  refine ⟨fun n => ⟨excWitnessOps n, rfl, excWitnessOps_valid n⟩, ?_, ?_⟩
  · intro n; exact ExcitationCore.parseExcOps_opsGates (excWitnessOps n)
  · intro n; exact ExcitationCore.parseExcOpsOpt_opsGates (excWitnessOps n)

private theorem excOpsGates_eq_flatMap {m : Nat} (ops : List (ExcOp m)) :
    ExcitationCore.opsGates ops = ops.flatMap ExcOp.gates := by
  induction ops with
  | nil => rfl
  | cons op rest ih => simp [ExcitationCore.opsGates, ih]

private theorem excOpsGates_append {m : Nat} (l1 l2 : List (ExcOp m)) :
    ExcitationCore.opsGates (l1 ++ l2) = ExcitationCore.opsGates l1 ++ ExcitationCore.opsGates l2 := by
  simp [excOpsGates_eq_flatMap, List.flatMap_append]

private theorem excOpsGates_length_ccz {m : Nat} (ops : List (ExcOp m))
    (hccz : ∀ op ∈ ops, ∃ a b c h1 h2, op = ExcOp.ccz a b c h1 h2) :
    (ExcitationCore.opsGates ops).length = 3 * ops.length := by
  induction ops with
  | nil => simp [ExcitationCore.opsGates]
  | cons op rest ih =>
    obtain ⟨a, b, c, h1, h2, rfl⟩ := hccz op (List.mem_cons_self ..)
    simp only [ExcitationCore.opsGates, ExcOp.gates, List.length_append,
      List.length_cons, List.length_nil]
    have hrest := ih (fun x hx => hccz x (List.mem_cons_of_mem _ hx))
    omega

/-- Exact gate-length formula: `(excitationWitnessFamily n).gates.length = 6 * (n + 2)`. -/
theorem excitationWitnessFamily_gates_length (n : Nat) :
    (excitationWitnessFamily n).gates.length = 6 * (n + 2) := by
  simp only [excitationWitnessFamily]
  rw [excOpsGates_length_ccz (excWitnessOps n) (excWitnessOps_all_ccz n)]
  simp [excWitnessOps, excWitnessSweep]
  omega

/-- Polynomial-size bounds for `excitationWitnessFamily`. -/
theorem excitationWitnessFamily_poly :
    PolyBounded (fun n => (excitationWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (excitationWitnessFamily n).gates.length) := by
  refine ⟨PolyBounded.const 4, ?_⟩
  have hlin : PolyBounded (fun n => 6 * (n + 2)) :=
    PolyBounded.scale 6 (PolyBounded.add ⟨1, 1, fun _ => by simp⟩ (PolyBounded.const 2))
  exact PolyBounded.mono (fun n => by rw [excitationWitnessFamily_gates_length]; exact Nat.le_refl _) hlin

/-! ### 5.1 Gate Counts & Deterministic Acceptance (`DecidesQuantum`) -/

private theorem toffoliCount_append {m : Nat} (g1 g2 : List (QGate m)) :
    toffoliCount (g1 ++ g2) = toffoliCount g1 + toffoliCount g2 := by
  induction g1 with
  | nil => simp [toffoliCount]
  | cons g r ih => cases g <;> simp [toffoliCount, ih] <;> omega

private theorem hCount_append {m : Nat} (g1 g2 : List (QGate m)) :
    hCount (g1 ++ g2) = hCount g1 + hCount g2 := by
  induction g1 with
  | nil => simp [hCount]
  | cons g r ih => cases g <;> simp [hCount, ih] <;> omega

private theorem toffoliCount_ccz_ops {m : Nat} (ops : List (ExcOp m))
    (hccz : ∀ op ∈ ops, ∃ a b c h1 h2, op = ExcOp.ccz a b c h1 h2) :
    toffoliCount (ExcitationCore.opsGates ops) = ops.length := by
  induction ops with
  | nil => simp [ExcitationCore.opsGates, toffoliCount]
  | cons op rest ih =>
    obtain ⟨a, b, c, h1, h2, rfl⟩ := hccz op (List.mem_cons_self ..)
    simp only [ExcitationCore.opsGates, ExcOp.gates, toffoliCount_append]
    have h1 : toffoliCount ([.h c, .toffoli a b c h1 h2, .h c] : List (QGate m)) = 1 := rfl
    have hrest := ih (fun x hx => hccz x (List.mem_cons_of_mem _ hx))
    rw [h1, hrest]; simp [Nat.add_comm]

private theorem hCount_ccz_ops {m : Nat} (ops : List (ExcOp m))
    (hccz : ∀ op ∈ ops, ∃ a b c h1 h2, op = ExcOp.ccz a b c h1 h2) :
    hCount (ExcitationCore.opsGates ops) = 2 * ops.length := by
  induction ops with
  | nil => simp [ExcitationCore.opsGates, hCount]
  | cons op rest ih =>
    obtain ⟨a, b, c, h1, h2, rfl⟩ := hccz op (List.mem_cons_self ..)
    simp only [ExcitationCore.opsGates, ExcOp.gates, hCount_append]
    have h1 : hCount ([.h c, .toffoli a b c h1 h2, .h c] : List (QGate m)) = 2 := rfl
    have hrest := ih (fun x hx => hccz x (List.mem_cons_of_mem _ hx))
    rw [h1, hrest]; simp; omega

theorem excitationWitnessFamily_toffoliCount (n : Nat) :
    toffoliCount (excitationWitnessFamily n).gates = 2 * (n + 2) := by
  simp only [excitationWitnessFamily]
  rw [toffoliCount_ccz_ops (excWitnessOps n) (excWitnessOps_all_ccz n)]
  simp [excWitnessOps, excWitnessSweep]; omega

theorem excitationWitnessFamily_hCount (n : Nat) :
    hCount (excitationWitnessFamily n).gates = 4 * (n + 2) := by
  simp only [excitationWitnessFamily]
  rw [hCount_ccz_ops (excWitnessOps n) (excWitnessOps_all_ccz n)]
  simp [excWitnessOps, excWitnessSweep]; omega

private theorem evalQGates_ccz_ops_support {m : Nat} (s₀ : Bits m) (ops : List (ExcOp m))
    (hccz : ∀ op ∈ ops, ∃ a b c h1 h2, op = ExcOp.ccz a b c h1 h2)
    (st : QState m) (hsupp : ∀ bs : Bits m, bs ≠ s₀ → st.amp bs = 0) :
    ∀ bs : Bits m, bs ≠ s₀ → (evalQGates (ExcitationCore.opsGates ops) st).amp bs = 0 := by
  induction ops generalizing st with
  | nil => exact hsupp
  | cons op rest ih =>
    obtain ⟨a, b, c, h1, h2, rfl⟩ := hccz op (List.mem_cons_self ..)
    rw [show ExcitationCore.opsGates (.ccz a b c h1 h2 :: rest) =
      [.h c, .toffoli a b c h1 h2, .h c] ++ ExcitationCore.opsGates rest from rfl]
    rw [SymSubspaceCore.evalQGates_append]
    apply ih (fun x hx => hccz x (List.mem_cons_of_mem _ hx))
    intro bs hne
    rw [ExcitationCore.evalQGates_ccz]
    dsimp only
    rw [hsupp bs hne]
    split <;> simp

private theorem sumOver_zero {m : Nat} (f : Bits m → Nat) (hf : ∀ bs, f bs = 0) :
    sumOver m f = 0 := by
  induction m with
  | zero => simp [sumOver, hf]
  | succ m ih =>
    simp only [sumOver]
    rw [ih (fun bs => f (.cons false bs)) (fun bs => hf _),
        ih (fun bs => f (.cons true bs)) (fun bs => hf _)]

/-- `excitationWitnessFamily` decides `excWitnessLang` with probability 1
    (every input rejects with acceptance weight 0). -/
theorem excitationWitnessFamily_decides :
    DecidesQuantum excitationWitnessFamily excWitnessLang := by
  intro x
  refine ⟨fun h => False.elim h, fun _ => ?_⟩
  unfold rejects runQuantum acceptWeight
  have hsupp : ∀ bs : Bits (x.length + 4), bs ≠ (Bits.ofList x).padZeros 4 →
      (evalQGates (excitationWitnessFamily x.length).gates
        (basisState ((Bits.ofList x).padZeros 4))).amp bs = 0 :=
    evalQGates_ccz_ops_support ((Bits.ofList x).padZeros 4)
      (excWitnessOps x.length) (excWitnessOps_all_ccz x.length)
      (basisState ((Bits.ofList x).padZeros 4))
      (fun bs hne => by simp [basisState, hne])
  have hzero : sumOver (x.length + 4) (fun bs =>
      if bs.get (excitationWitnessFamily x.length).output then
        ((evalQGates (excitationWitnessFamily x.length).gates
          (basisState ((Bits.ofList x).padZeros 4))).amp bs).natAbs ^ 2
      else 0) = 0 := by
    apply sumOver_zero
    intro bs
    by_cases hEq : bs = (Bits.ofList x).padZeros 4
    · subst hEq
      have hget : ((Bits.ofList x).padZeros 4).get (excitationWitnessFamily x.length).output = false := rfl
      simp [hget]
    · rw [hsupp bs hEq]; split <;> simp
  change 3 * sumOver (x.length + 4) (fun bs =>
      if bs.get (excitationWitnessFamily x.length).output then
        ((evalQGates (excitationWitnessFamily x.length).gates
          (basisState ((Bits.ofList x).padZeros 4))).amp bs).natAbs ^ 2
      else 0) ≤ _
  rw [hzero]; simp

/-! ### 5.2 P-Uniformity of `excitationWitnessFamily` -/

section ExcWitnessPUniform

open RM CliffordUniform LogToffoliUniform CutwidthUniform MatchgateUniform SymSubspaceUniform

private theorem encodeQuantumGates_append_exc {m : Nat} (g1 g2 : List (QGate m)) :
    encodeQuantumGates (g1 ++ g2) = encodeQuantumGates g1 ++ encodeQuantumGates g2 := by
  induction g1 with
  | nil => simp [encodeQuantumGates]
  | cons g r ih => simp [encodeQuantumGates, ih, List.append_assoc]

private theorem encodeQuantumGates_flatMap_exc {α : Type} {m : Nat} (l : List α) (f : α → List (QGate m)) :
    encodeQuantumGates (l.flatMap f) = l.flatMap (fun x => encodeQuantumGates (f x)) := by
  induction l with
  | nil => simp [encodeQuantumGates]
  | cons x r ih => simp [List.flatMap_cons, encodeQuantumGates_append_exc, ih]

/-- `excitationWitnessFamily` is P-uniform (`PUniformQuantum`). -/
theorem excitationWitnessFamily_pUniform : PUniformQuantum excitationWitnessFamily := by
  let emitConst : Nat → Stmt NR := fun v =>
    .seq (setE excW1 (.const v)) (.seq (emitN excW1) (clear excW1))
  let emitH0 : Stmt NR :=
    .seq (.emit .gH) (.seq (emitConst 0) (.emit .sep))
  let emitCCZStep : Stmt NR :=
    .seq emitH0
      (.seq (.emit .gToffoli)
        (.seq (setE excW1 (.add (.reg excP1) (.const 1)))
          (.seq (emitN excW1)
            (.seq (clear excW1)
              (.seq (.emit .sep)
                (.seq (setE excW1 (.add (.reg excP1) (.const 2)))
                  (.seq (emitN excW1)
                    (.seq (clear excW1)
                      (.seq (.emit .sep)
                        (.seq (emitConst 0)
                          (.seq (.emit .sep) emitH0)))))))))))
  let emitSweep : Stmt NR :=
    loopE excP1 excP2 (.add (.reg (0 : Rg)) (.const 2)) emitCCZStep
  let prog : Stmt NR :=
    .seq (emitConst 4)
      (.seq (.emit .sep)
        (.seq (emitConst 0)
          (.seq (.emit .sep)
            (.seq emitSweep emitSweep))))
  have hEmitConst : ∀ (B v : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ excW1 = 0 → v ≤ 10 → 10 ≤ B →
      Runs (k := NR) [] (emitConst v) ρ p ρ p (cb B 800 2) (encodeNat v) := by
    intro B v ρ p hc hw1 hv hB10
    have hvB : v ≤ B := by omega
    have r1 := setE_to (w := []) B excW1 (by decide) (.const v)
      ⟨fun r hr => by simp [Ex.regs] at hr, by simp [Ex.need]⟩ ρ p hc
      (by simp [Ex.AllLe, hvB]) hw1 v rfl ⟨by simp [Ex.cc]; omega, by simp [Ex.dd]⟩
    let ρ1 := setR ρ excW1 v
    have hc1 : Clean ρ1 := hc.setR excW1 (by decide) v
    have r2 := emitN_spec (w := []) B excW1 (by decide) (by decide) ρ1 p
      (hc1 rEy (by decide)) (hc1 rEq (by decide)) (hc1 rEb (by decide)) (hc1 rEt (by decide))
      (by simp [ρ1, hvB])
    have r3 := clear_spec (w := []) excW1 ρ1 p
    have hclr : setR ρ1 excW1 0 = ρ := by
      simp only [ρ1, setR_setR]; exact setR_of_eq ρ excW1 0 hw1
    rw [hclr] at r3
    refine ((r1.seq (r2.seq r3)).mono ?_).out (by simp [ρ1])
    have hlin2 : 6 * v + 2 ≤ cb B 10 2 :=
      Nat.le_trans (by omega : 6 * v + 2 ≤ 6 * B + 2)
        (Nat.le_trans (cb_lin (B := B) 6 2 (Nat.le_refl B))
          (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    have d52 := cb_d (B := B) (c := 52) (d := 1) (d' := 2) (by decide)
    unfold cb at hlin2 d52 ⊢; simp only [ρ1, setR_same]; omega
  have hEmitH0 : ∀ (n B : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ excW1 = 0 → 10 ≤ B →
      Runs (k := NR) [] emitH0 ρ p ρ p (cb B 900 2)
        (encodeQuantumGate (.h ⟨0, by omega⟩ : QGate (n + 4))) := by
    intro n B ρ p hc hw1 hB10
    refine (((Runs.emit (k := NR) (w := []) .gH ρ p).seq
      ((hEmitConst B 0 ρ p hc hw1 (by omega) hB10).seq (Runs.emit .sep ρ p))).mono ?_).out ?_
    · have h1 : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      unfold cb; omega
    · simp [encodeQuantumGate]
  have hEmitSweep : ∀ (n B : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ (0 : Rg) = n → ρ excP1 = 0 → ρ excP2 = 0 → ρ excW1 = 0 → n + 10 ≤ B →
      Runs (k := NR) [] emitSweep ρ p ρ p (cb B 8000 3)
        (encodeQuantumGates (ExcitationCore.opsGates (excWitnessSweep n))) := by
    intro n B ρ p hc hN hP1 hP2 hW1 hBn
    let stepOut (i : Nat) : List OutSym :=
      if h : i < n + 2 then
        encodeQuantumGate (.h ⟨0, by omega⟩ : QGate (n + 4)) ++
        (encodeQuantumGate (.toffoli ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ ⟨0, by omega⟩
          (by intro heq; have := congrArg Fin.val heq; simp at this)
          (by intro heq; have := congrArg Fin.val heq; simp at this) : QGate (n + 4)) ++
         encodeQuantumGate (.h ⟨0, by omega⟩ : QGate (n + 4)))
      else []
    have hL := loopE_spec (w := []) B excP1 excP2 (by decide) (by decide) (by decide)
      (.add (.reg (0 : Rg)) (.const 2)) (by decide) emitCCZStep ρ p hc hP1 hP2
      (by simp [Ex.AllLe, Ex.eval, hN]; omega)
      5000 2 (by decide) stepOut
      (fun i hi => by
        have hiLt : i < n + 2 := by simpa [Ex.eval, hN] using hi
        let τ0 := setR (setR ρ excP1 i) excP2 (n + 2 - i)
        have hτ0Eq : setR (setR ρ excP1 i) excP2 (Ex.eval ρ (.add (.reg (0 : Rg)) (.const 2)) - i) = τ0 := by
          simp [τ0, Ex.eval, hN]
        rw [hτ0Eq]
        have hc0 : Clean τ0 := (hc.setR _ (by decide) _).setR _ (by decide) _
        have hW10 : τ0 excW1 = 0 := by simp (disch := decide) only [τ0, setR_other, hW1]
        have hP1v : τ0 excP1 = i := by simp (disch := decide) only [τ0, setR_other, setR_same]
        have hH1 := hEmitH0 n B τ0 p hc0 hW10 (by omega)
        have hS1 := setE_to (w := []) B excW1 (by decide) (.add (.reg excP1) (.const 1)) (by decide) τ0 p hc0
          (by simp [Ex.AllLe, Ex.eval, hP1v]; omega) hW10 (i + 1) (by simp [Ex.eval, hP1v]) (by decide)
        let τ1 := setR τ0 excW1 (i + 1)
        have hc1 : Clean τ1 := hc0.setR _ (by decide) _
        have hE1 := emitN_spec (w := []) B excW1 (by decide) (by decide) τ1 p
          (hc1 rEy (by decide)) (hc1 rEq (by decide)) (hc1 rEb (by decide)) (hc1 rEt (by decide))
          (by simp [τ1]; omega)
        have hC1 := clear_spec (w := []) excW1 τ1 p
        rw [show setR τ1 excW1 0 = τ0 by simp only [τ1, setR_setR, setR_of_eq τ0 excW1 0 hW10]] at hC1
        have hS2 := setE_to (w := []) B excW1 (by decide) (.add (.reg excP1) (.const 2)) (by decide) τ0 p hc0
          (by simp [Ex.AllLe, Ex.eval, hP1v]; omega) hW10 (i + 2) (by simp [Ex.eval, hP1v]) (by decide)
        let τ2 := setR τ0 excW1 (i + 2)
        have hc2 : Clean τ2 := hc0.setR _ (by decide) _
        have hE2 := emitN_spec (w := []) B excW1 (by decide) (by decide) τ2 p
          (hc2 rEy (by decide)) (hc2 rEq (by decide)) (hc2 rEb (by decide)) (hc2 rEt (by decide))
          (by simp [τ2]; omega)
        have hC2 := clear_spec (w := []) excW1 τ2 p
        rw [show setR τ2 excW1 0 = τ0 by simp only [τ2, setR_setR, setR_of_eq τ0 excW1 0 hW10]] at hC2
        have hE0 := hEmitConst B 0 τ0 p hc0 hW10 (by omega) (by omega)
        have hH2 := hEmitH0 n B τ0 p hc0 hW10 (by omega)
        refine ((hH1.seq ((Runs.emit .gToffoli τ0 p).seq
          (hS1.seq (hE1.seq (hC1.seq ((Runs.emit .sep τ0 p).seq
            (hS2.seq (hE2.seq (hC2.seq ((Runs.emit .sep τ0 p).seq
              (hE0.seq ((Runs.emit .sep τ0 p).seq hH2)))))))))))).mono ?_).out ?_
        · have hlin2 : 12 * B + 20 ≤ cb B 40 2 :=
            Nat.le_trans (cb_lin (B := B) 12 20 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have d52 := cb_d (B := B) (c := 52) (d := 1) (d' := 2) (by decide)
          have h1 : τ1 excW1 ≤ B := by simp [τ1]; omega
          have h2 : τ2 excW1 ≤ B := by simp [τ2]; omega
          unfold cb at hlin2 d52 ⊢; omega
        · simp [stepOut, hiLt, τ1, τ2, encodeQuantumGate, List.append_assoc])
    refine (hL.mono (cb_c (by decide))).out ?_
    rw [excOpsGates_eq_flatMap]
    simp only [Ex.eval, hN, excWitnessSweep, List.flatMap_map, encodeQuantumGates_flatMap_exc]
    have hfr : ∀ (k : Nat) (g : Nat → List OutSym),
        (List.finRange k).flatMap (fun i => g i.val) = (List.range k).flatMap g := by
      intro k g
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.range_succ, List.flatMap_append]
        simp only [Fin.val_castSucc, List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_last]
        rw [ih]
    rw [← hfr (n + 2) stepOut]
    congr 1; funext i
    simp [stepOut, i.isLt, ExcOp.gates, encodeQuantumGates]
  let Bf : Nat → Nat := fun n => n + 10
  have hBf : PolyBounded Bf := PolyBounded.add ⟨1, 1, fun _ => by simp⟩ (PolyBounded.const 10)
  have hBf1 : PolyBounded (fun n => Bf n + 1) := PolyBounded.add hBf (PolyBounded.const 1)
  have hBf3 : PolyBounded (fun n => (Bf n + 1) ^ 3) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_succ, Nat.pow_two]; exact Nat.le_refl _)
      (PolyBounded.mul (PolyBounded.mul hBf1 hBf1) hBf1)
  have hcost : PolyBounded (fun n => RM.cb (Bf n) 20000 3) :=
    PolyBounded.mono (fun n => Nat.le_refl _) (PolyBounded.scale 20000 hBf3)
  unfold PUniformQuantum
  refine RM.polyTime_compose polyTimeComputable_nil prog
    (fun n => encodeQuantumCircuit (excitationWitnessFamily n)) _ hcost ?_
  intro n
  let ρ0 := regs0 NR n
  have hc0 : Clean ρ0 := fun r hr => by
    have hne0 : r ≠ (0 : Rg) := fun e => by subst e; revert hr; decide
    simp [ρ0, regs0, hne0]
  have hW10 : ρ0 excW1 = 0 := by simp [ρ0, regs0]
  have hP10 : ρ0 excP1 = 0 := by simp [ρ0, regs0]
  have hP20 : ρ0 excP2 = 0 := by simp [ρ0, regs0]
  have hN0 : ρ0 (0 : Rg) = n := rfl
  have hB10 : 10 ≤ Bf n := by dsimp [Bf]; omega
  have hBn : n + 10 ≤ Bf n := by dsimp [Bf]; omega
  have rAll :=
    (hEmitConst (Bf n) 4 ρ0 0 hc0 hW10 (by omega) hB10).seq
      ((Runs.emit .sep ρ0 0).seq
        ((hEmitConst (Bf n) 0 ρ0 0 hc0 hW10 (by omega) hB10).seq
          ((Runs.emit .sep ρ0 0).seq
            ((hEmitSweep n (Bf n) ρ0 0 hc0 hN0 hP10 hP20 hW10 hBn).seq
              (hEmitSweep n (Bf n) ρ0 0 hc0 hN0 hP10 hP20 hW10 hBn)))))
  have rFinal : Runs (k := NR) [] prog ρ0 0 ρ0 0 (cb (Bf n) 20000 3)
      (encodeQuantumCircuit (excitationWitnessFamily n)) := by
    refine (rAll.mono ?_).out ?_
    · have d800 := cb_d (B := Bf n) (c := 800) (d := 2) (d' := 3) (by decide)
      have h1 : 1 ≤ (Bf n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      unfold cb at d800 ⊢; omega
    · simp only [encodeQuantumCircuit, encodeHeader, excitationWitnessFamily, excWitnessOps,
        excOpsGates_append, encodeQuantumGates_append_exc, List.append_assoc]
      rfl
  obtain ⟨cost, hle, hexec⟩ := rFinal
  exact ⟨ρ0, 0, cost, hle, hexec⟩

end ExcWitnessPUniform

/-! ### 5.3 Escape 1: `StabRank` (`¬ LogStabSplit`) -/

private theorem hCountOn_append {m : Nat} (w : Fin m) (g1 g2 : List (QGate m)) :
    StabRankCore.hCountOn w (g1 ++ g2) =
      StabRankCore.hCountOn w g1 + StabRankCore.hCountOn w g2 := by
  induction g1 with
  | nil => simp [StabRankCore.hCountOn]
  | cons g r ih => cases g <;> simp [StabRankCore.hCountOn, ih] <;> omega

private theorem hCountOn_ccz_ops_ne0 {n : Nat} (w : Fin (n + 4)) (hw : w ≠ ⟨0, by omega⟩)
    (ops : List (ExcOp (n + 4)))
    (hccz : ∀ op ∈ ops, ∃ (a b : Fin (n + 4)) (h1 : a ≠ ⟨0, by omega⟩) (h2 : b ≠ ⟨0, by omega⟩),
      op = ExcOp.ccz a b ⟨0, by omega⟩ h1 h2) :
    StabRankCore.hCountOn w (ExcitationCore.opsGates ops) = 0 := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨a, b, h1, h2, rfl⟩ := hccz op (List.mem_cons_self ..)
    simp only [ExcitationCore.opsGates, ExcOp.gates, hCountOn_append]
    have hne : (0 : Fin (n + 4)) ≠ w := hw.symm
    have hstep : StabRankCore.hCountOn w ([.h ⟨0, by omega⟩, .toffoli a b ⟨0, by omega⟩ h1 h2, .h ⟨0, by omega⟩] : List (QGate (n + 4))) = 0 := by
      simp [StabRankCore.hCountOn, hne]
    have hrest := ih (fun x hx => hccz x (List.mem_cons_of_mem _ hx))
    omega

private theorem excWitnessOps_target0 (n : Nat) :
    ∀ op ∈ excWitnessOps n, ∃ (a b : Fin (n + 4)) (h1 : a ≠ ⟨0, by omega⟩) (h2 : b ≠ ⟨0, by omega⟩),
      op = ExcOp.ccz a b ⟨0, by omega⟩ h1 h2 := by
  intro op hop
  have hmem : op ∈ excWitnessSweep n := by
    rcases List.mem_append.mp hop with h | h <;> exact h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
  exact ⟨_, _, _, _, rfl⟩

/-- Every wire of `excitationWitnessFamily n` fails `isSafeSplitWire`, so `safeSplitWires = []`. -/
theorem excitationWitnessFamily_safeSplitWires (n : Nat) :
    safeSplitWires (excitationWitnessFamily n) = [] := by
  unfold safeSplitWires
  rw [List.filter_eq_nil_iff]
  intro w _
  simp only [Bool.and_eq_true, not_and]
  intro hsafe
  unfold isSafeSplitWire at hsafe
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe
  have hne0 : w ≠ ⟨0, by omega⟩ := hsafe.1.1.2
  have hh1 : StabRankCore.hCountOn w (excitationWitnessFamily n).gates = 1 := hsafe.1.2
  have hh0 : StabRankCore.hCountOn w (excitationWitnessFamily n).gates = 0 :=
    hCountOn_ccz_ops_ne0 w hne0 (excWitnessOps n) (excWitnessOps_target0 n)
  omega

/-- `excitationWitnessFamily` escapes `LogStabSplit`. -/
theorem excitationWitnessFamily_not_logStabSplit :
    ¬ LogStabSplit excitationWitnessFamily := by
  intro h
  have hb := h.2 0 (excitationWitnessFamily 0) (by
    rw [excitationWitnessFamily_safeSplitWires]
    simp [condBranches, condGatesBranches])
  have h4 := excitationWitnessFamily_toffoliCount 0
  omega

/-! ### 5.4 Escape 2: `Cutwidth` (Linear Cutwidth `≥ n + 4` & `¬ LogCutwidth`) -/

private theorem gatesTouch_sweep {n : Nat} (w : Fin (n + 4)) :
    CutwidthCore.gatesTouch w (ExcitationCore.opsGates (excWitnessSweep n)) = true := by
  rw [excOpsGates_eq_flatMap]
  simp only [CutwidthCore.gatesTouch, List.any_eq_true, excWitnessSweep, List.flatMap_map]
  by_cases h0 : w.val = 0
  · refine ⟨QGate.h ⟨0, by omega⟩, ?_, by simp [CutwidthCore.gateTouches, Fin.ext_iff, h0]⟩
    rw [List.mem_flatMap]
    refine ⟨⟨0, by omega⟩, List.mem_finRange _, by simp [ExcOp.gates]⟩
  · by_cases h1 : w.val = 1
    · refine ⟨QGate.toffoli ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩
        (by intro h; have := congrArg Fin.val h; simp at this)
        (by intro h; have := congrArg Fin.val h; simp at this), ?_, ?_⟩
      · rw [List.mem_flatMap]
        refine ⟨⟨0, by omega⟩, List.mem_finRange _, by simp [ExcOp.gates]⟩
      · simp [CutwidthCore.gateTouches, Fin.ext_iff, h1]
    · have hw2 : 2 ≤ w.val := by omega
      have hidx : w.val - 2 < n + 2 := by omega
      refine ⟨QGate.toffoli ⟨w.val - 2 + 1, by omega⟩ ⟨w.val - 2 + 2, by omega⟩ ⟨0, by omega⟩
        (by intro h; have := congrArg Fin.val h; simp at this)
        (by intro h; have := congrArg Fin.val h; simp at this), ?_, ?_⟩
      · rw [List.mem_flatMap]
        refine ⟨⟨w.val - 2, hidx⟩, List.mem_finRange _, by simp [ExcOp.gates]⟩
      · simp only [CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq]
        left; right; ext; simp; omega

/-- Linear cutwidth lower bound for `excitationWitnessFamily`:
    all `n + 4` qubits are simultaneously live between the two `CCZ` sweeps. -/
theorem excitationWitnessFamily_cutwidth_ge (n : Nat) :
    n + 4 ≤ cutwidth (excitationWitnessFamily n) := by
  let g1 : List (QGate (n + 4)) := ExcitationCore.opsGates (excWitnessSweep n)
  have hgates : (excitationWitnessFamily n).gates = g1 ++ g1 := by
    simp [g1, excitationWitnessFamily, excWitnessOps, excOpsGates_append]
  have hlen1 : g1.length = 3 * (n + 2) := by
    rw [excOpsGates_length_ccz (excWitnessSweep n)
      (fun op hop => excWitnessOps_all_ccz n op (List.mem_append_left _ hop))]
    simp [excWitnessSweep]
  have hlt : 3 * (n + 2) ≤ (excitationWitnessFamily n).gates.length := by
    rw [excitationWitnessFamily_gates_length]; omega
  have htake : (ExcitationCore.opsGates (excWitnessOps n)).take (3 * (n + 2)) = g1 := by
    have hg : ExcitationCore.opsGates (excWitnessOps n) = g1 ++ g1 := hgates
    rw [hg, ← hlen1, List.take_left]
  have hdrop : (ExcitationCore.opsGates (excWitnessOps n)).drop (3 * (n + 2)) = g1 := by
    have hg : ExcitationCore.opsGates (excWitnessOps n) = g1 ++ g1 := hgates
    rw [hg, ← hlen1, List.drop_left]
  have hpred : ∀ w : Fin (n + 4), CutwidthCore.activePred (excitationWitnessFamily n) (3 * (n + 2)) w = true := by
    intro w
    unfold CutwidthCore.activePred
    change (CutwidthCore.gatesTouch w ((ExcitationCore.opsGates (excWitnessOps n)).take (3 * (n + 2))) &&
      (CutwidthCore.gatesTouch w ((ExcitationCore.opsGates (excWitnessOps n)).drop (3 * (n + 2))) ||
        decide (w = (⟨0, by omega⟩ : Fin (n + 4))))) = true
    rw [htake, hdrop]
    dsimp only [g1]
    rw [gatesTouch_sweep w]
    simp
  have hfront : (CutwidthCore.activeFrontier (excitationWitnessFamily n) (3 * (n + 2))).length = n + 4 := by
    unfold CutwidthCore.activeFrontier
    have hfilt : (List.finRange (n + 4)).filter (CutwidthCore.activePred (excitationWitnessFamily n) (3 * (n + 2))) =
        List.finRange (n + 4) := by
      apply List.filter_eq_self.mpr; intro w _; exact hpred w
    change ((List.finRange (n + 4)).filter (CutwidthCore.activePred (excitationWitnessFamily n) (3 * (n + 2)))).length = n + 4
    rw [hfilt]
    exact List.length_finRange
  have hle := CutwidthCore.activeFrontier_le_cutwidth (excitationWitnessFamily n) hlt
  omega

private theorem exc_not_log (g : Nat → Nat) (hg : ∀ n, n ≤ g n) :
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

/-- `excitationWitnessFamily` escapes `LogCutwidth`. -/
theorem excitationWitnessFamily_not_logCutwidth :
    ¬ LogCutwidth excitationWitnessFamily :=
  exc_not_log _ (fun n => by have := excitationWitnessFamily_cutwidth_ge n; omega)

/-! ### 5.5 Escape 3: `Matchgate` (`¬ IsMatchgateFamily`) -/

private theorem excWitness_prefix (n : Nat) :
    ∃ tail : List (QGate (n + 4)),
      (excitationWitnessFamily n).gates =
        QGate.h ⟨0, by omega⟩ ::
        QGate.toffoli ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩
          (by intro h; have := congrArg Fin.val h; simp at this)
          (by intro h; have := congrArg Fin.val h; simp at this) ::
        tail := by
  have hfr : ∃ r, List.finRange (n + 2) = ⟨0, by omega⟩ :: r := by
    have hlen : 1 ≤ (List.finRange (n + 2)).length := by rw [List.length_finRange]; omega
    match h : List.finRange (n + 2) with
    | [] => rw [h] at hlen; simp at hlen
    | a :: r =>
      have ha : a = ⟨0, by omega⟩ := by
        have := List.getElem_finRange (n := n + 2) (i := 0) (by omega)
        simp only [h, List.getElem_cons_zero] at this; exact this
      exact ⟨r, by rw [ha]⟩
  obtain ⟨r, hr⟩ := hfr
  refine ⟨QGate.h ⟨0, by omega⟩ ::
    ((r.map fun i => ExcOp.ccz ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩ ⟨0, by omega⟩
        (by intro h; have := congrArg Fin.val h; simp at this)
        (by intro h; have := congrArg Fin.val h; simp at this)).flatMap ExcOp.gates ++
     ExcitationCore.opsGates (excWitnessSweep n)), ?_⟩
  simp [excitationWitnessFamily, excWitnessOps, excWitnessSweep, excOpsGates_eq_flatMap,
    ExcOp.gates, hr]

private theorem matchgate_no_htoff_prefix {m : Nat} (a b c : Fin m) (h1 : a ≠ c) (h2 : b ≠ c)
    (tail : List (QGate m)) (ops : List (MatchgateOp m)) :
    MatchgateCore.opsGates ops ≠ QGate.h c :: QGate.toffoli a b c h1 h2 :: tail := by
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

theorem excitationWitnessFamily_not_matchgate (n : Nat) :
    ¬ MatchgateCore.IsMatchgateCircuit (excitationWitnessFamily n) := by
  rintro ⟨ops, hgates, _⟩
  obtain ⟨tail, hpre⟩ := excWitness_prefix n
  rw [hpre] at hgates
  exact matchgate_no_htoff_prefix _ _ _ _ _ tail ops hgates.symm

theorem excitationWitnessFamily_parseMatchgate_mismatch (n : Nat) :
    MatchgateCore.opsGates (MatchgateCore.parseMatchgate (excitationWitnessFamily n).gates) ≠
      (excitationWitnessFamily n).gates := by
  intro heq
  obtain ⟨tail, hpre⟩ := excWitness_prefix n
  rw [hpre] at heq
  exact matchgate_no_htoff_prefix _ _ _ _ _ tail _ heq

/-- `excitationWitnessFamily` escapes `Matchgate`. -/
theorem excitationWitnessFamily_not_isMatchgateFamily :
    ¬ IsMatchgateFamily excitationWitnessFamily :=
  fun h => excitationWitnessFamily_not_matchgate 0 (h 0)

/-! ### 5.6 Escape 4: `SymSubspace` (`¬ IsSymSubspaceFamily`) -/

private theorem finRange_first_three_exc (n : Nat) :
    ∃ r, List.finRange (n + 4) = ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: ⟨2, by omega⟩ :: r := by
  have hlen : 3 ≤ (List.finRange (n + 4)).length := by rw [List.length_finRange]; omega
  match h : List.finRange (n + 4) with
  | [] => rw [h] at hlen; simp at hlen
  | [_] => rw [h] at hlen; simp at hlen
  | [_, _] => rw [h] at hlen; simp at hlen
  | a :: b :: c :: r =>
    have ha : a = ⟨0, by omega⟩ := by
      have := List.getElem_finRange (n := n + 4) (i := 0) (by omega)
      simp only [h, List.getElem_cons_zero] at this; exact this
    have hb : b = ⟨1, by omega⟩ := by
      have := List.getElem_finRange (n := n + 4) (i := 1) (by omega)
      simp only [h, List.getElem_cons_succ, List.getElem_cons_zero] at this; exact this
    have hc : c = ⟨2, by omega⟩ := by
      have := List.getElem_finRange (n := n + 4) (i := 2) (by omega)
      simp only [h, List.getElem_cons_succ, List.getElem_cons_zero] at this; exact this
    exact ⟨r, by rw [ha, hb, hc]⟩

private theorem sym_no_h0_toff_prefix (n : Nat) (a b : Fin (n + 4))
    (h1 : a ≠ ⟨0, by omega⟩) (h2 : b ≠ ⟨0, by omega⟩)
    (tail : List (QGate (n + 4))) (ops : List (SymOp (n + 4))) :
    SymSubspaceCore.opsGates ops ≠
      QGate.h ⟨0, by omega⟩ :: QGate.toffoli a b ⟨0, by omega⟩ h1 h2 :: tail := by
  intro hgates
  obtain ⟨r, hr⟩ := finRange_first_three_exc n
  cases ops with
  | nil => simp [SymSubspaceCore.opsGates] at hgates
  | cons op rest =>
    cases op with
    | symAllX =>
      simp [SymSubspaceCore.opsGates, SymOp.gates, hr] at hgates
    | symAllZ =>
      simp [SymSubspaceCore.opsGates, SymOp.gates, hr] at hgates
    | symAllH =>
      simp [SymSubspaceCore.opsGates, SymOp.gates, hr] at hgates
    | symAllCZ =>
      have hcz : ∀ (L : List (Fin (n + 4) × Fin (n + 4))) (hp : ∀ p ∈ L, p.1 ≠ p.2)
          (a0 b0 : Fin (n + 4)) (r0 : List (Fin (n + 4) × Fin (n + 4))) (tl : List (QGate (n + 4))),
          L = (a0, b0) :: r0 →
          ((L.attach.flatMap fun (x : { p // p ∈ L }) => [QGate.h x.1.2, QGate.cnot x.1.1 x.1.2 (hp x.1 x.2), QGate.h x.1.2]) ++ tl).head? =
            some (QGate.h b0) := by
        intro L hp a0 b0 r0 tl hL; subst hL; rfl
      have hhead := congrArg List.head? hgates
      let f0 : Fin (n + 4) := ⟨0, by omega⟩
      let f1 : Fin (n + 4) := ⟨1, by omega⟩
      let f2 : Fin (n + 4) := ⟨2, by omega⟩
      have hL : orderedPairs (List.finRange (n + 4)) =
          (f0, f1) :: ((f2 :: r).map (fun b => (f0, b)) ++ orderedPairs (f1 :: f2 :: r)) := by
        rw [hr]; rfl
      have hlhs : (SymSubspaceCore.opsGates (.symAllCZ :: rest)).head? =
          some (QGate.h f1) :=
        hcz _ (fun p hp => orderedPairs_mem_ne (List.nodup_finRange (n + 4)) hp) f0 f1 _ _ hL
      rw [hlhs] at hhead
      simp only [List.head?_cons, Option.some.injEq, QGate.h.injEq, Fin.ext_iff, f1] at hhead
      omega
    | symAllCCZ =>
      have hccz : ∀ (L : List (Fin (n + 4) × Fin (n + 4) × Fin (n + 4)))
          (hp : ∀ t ∈ L, t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
          (a0 b0 c0 : Fin (n + 4)) (r0 : List (Fin (n + 4) × Fin (n + 4) × Fin (n + 4)))
          (tl : List (QGate (n + 4))),
          L = (a0, b0, c0) :: r0 →
          ((L.attach.flatMap fun (x : { t // t ∈ L }) =>
            [QGate.h x.1.2.2, QGate.toffoli x.1.1 x.1.2.1 x.1.2.2 (hp x.1 x.2).1 (hp x.1 x.2).2, QGate.h x.1.2.2]) ++ tl).head? =
            some (QGate.h c0) := by
        intro L hp a0 b0 c0 r0 tl hL; subst hL; rfl
      let f0 : Fin (n + 4) := ⟨0, by omega⟩
      let f1 : Fin (n + 4) := ⟨1, by omega⟩
      let f2 : Fin (n + 4) := ⟨2, by omega⟩
      have hhead := congrArg List.head? hgates
      have hL : orderedTriples (List.finRange (n + 4)) =
          (f0, f1, f2) ::
          (((r.map (fun c => (f1, c)) ++ orderedPairs (f2 :: r)).map
            (fun (p : Fin (n + 4) × Fin (n + 4)) => (f0, p.1, p.2))) ++
           orderedTriples (f1 :: f2 :: r)) := by
        rw [hr]; rfl
      have hlhs : (SymSubspaceCore.opsGates (.symAllCCZ :: rest)).head? =
          some (QGate.h f2) :=
        hccz _ (fun t ht => orderedTriples_mem_ne (List.nodup_finRange (n + 4)) ht) f0 f1 f2 _ _ hL
      rw [hlhs] at hhead
      simp only [List.head?_cons, Option.some.injEq, QGate.h.injEq, Fin.ext_iff, f2] at hhead
      omega

theorem excitationWitnessFamily_not_symSubspace (n : Nat) :
    ¬ SymSubspaceCore.IsSymSubspaceCircuit (excitationWitnessFamily n) := by
  rintro ⟨ops, hgates, _⟩
  obtain ⟨tail, hpre⟩ := excWitness_prefix n
  rw [hpre] at hgates
  exact sym_no_h0_toff_prefix n _ _ _ _ tail ops hgates.symm

theorem excitationWitnessFamily_parseSymOps_mismatch (n : Nat) :
    SymSubspaceCore.opsGates (SymSubspaceCore.parseSymOps (excitationWitnessFamily n).gates) ≠
      (excitationWitnessFamily n).gates := by
  intro heq
  obtain ⟨tail, hpre⟩ := excWitness_prefix n
  rw [hpre] at heq
  exact sym_no_h0_toff_prefix n _ _ _ _ tail _ heq

/-- `excitationWitnessFamily` escapes `SymSubspace`. -/
theorem excitationWitnessFamily_not_isSymSubspaceFamily :
    ¬ IsSymSubspaceFamily excitationWitnessFamily :=
  fun h => excitationWitnessFamily_not_symSubspace 0 (h 0)

/-! ### 5.7 Combined Strict Quadruple-Separation Theorem -/

/-- **PROVED (STRICT QUADRUPLE SEPARATION).**
    `excitationWitnessFamily` is a P-uniform linear-size deciding canonical bounded-excitation
    (`≤ 2`) family (with `2 * (n + 2)` asymmetric `CCZ` gates touching `output = 0`,
    `4 * (n + 2)` Hadamards, and `2 * (n + 2)` Toffolis) that simultaneously escapes
    `StabRank` (`¬ LogStabSplit`), `Cutwidth` (`¬ LogCutwidth`, `cutwidth ≥ n + 4`),
    `Matchgate` (`¬ IsMatchgateFamily`), and `SymSubspace` (`¬ IsSymSubspaceFamily`). -/
theorem excitationWitnessFamily_quadruple_separation :
    PUniformQuantum excitationWitnessFamily ∧
    PolyBounded (fun n => (excitationWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (excitationWitnessFamily n).gates.length) ∧
    DecidesQuantum excitationWitnessFamily excWitnessLang ∧
    IsExcitationFamily excitationWitnessFamily ∧
    (∀ n, ExcitationCore.parseExcOps (excitationWitnessFamily n).gates = excWitnessOps n) ∧
    (∀ n, toffoliCount (excitationWitnessFamily n).gates = 2 * (n + 2)) ∧
    (∀ n, hCount (excitationWitnessFamily n).gates = 4 * (n + 2)) ∧
    ¬ LogStabSplit excitationWitnessFamily ∧
    ¬ LogCutwidth excitationWitnessFamily ∧
    (∀ n, n + 4 ≤ cutwidth (excitationWitnessFamily n)) ∧
    ¬ IsMatchgateFamily excitationWitnessFamily ∧
    (∀ n, MatchgateCore.opsGates (MatchgateCore.parseMatchgate (excitationWitnessFamily n).gates) ≠
      (excitationWitnessFamily n).gates) ∧
    ¬ IsSymSubspaceFamily excitationWitnessFamily ∧
    (∀ n, SymSubspaceCore.opsGates (SymSubspaceCore.parseSymOps (excitationWitnessFamily n).gates) ≠
      (excitationWitnessFamily n).gates) :=
  ⟨excitationWitnessFamily_pUniform,
   excitationWitnessFamily_poly.1, excitationWitnessFamily_poly.2,
   excitationWitnessFamily_decides,
   excitationWitnessFamily_in_excitation.1, excitationWitnessFamily_in_excitation.2.1,
   excitationWitnessFamily_toffoliCount, excitationWitnessFamily_hCount,
   excitationWitnessFamily_not_logStabSplit,
   excitationWitnessFamily_not_logCutwidth, excitationWitnessFamily_cutwidth_ge,
   excitationWitnessFamily_not_isMatchgateFamily,
   excitationWitnessFamily_parseMatchgate_mismatch,
   excitationWitnessFamily_not_isSymSubspaceFamily,
   excitationWitnessFamily_parseSymOps_mismatch⟩

/-! ## 6. Honest Open Frontier: `ExcitationCoreCompressionOpen` -/

/-- **OPEN RESIDUAL.**
    Every P-uniform poly-size quantum family whose `normalizeConeTableau` normal form
    still fails `SplitLogToffoli`, `LogHadamard`, `LogStabSplit`, `LogCutwidth`,
    `IsMatchgateFamily`, `IsSymSubspaceFamily`, AND `IsExcitationFamily` can be
    compressed to a P-uniform poly-size `SplitLogToffoli` family deciding the same language.
    This proposition is not proved here; `P_eq_BQP_uniform` remains honestly open. -/
def ExcitationCoreCompressionOpen : Prop :=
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
    ¬ IsExcitationFamily (fun n => normalizeConeTableau (f n)) →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

/-- **EXACT BICONDITIONAL (PROVED).**
    `ExcitationCoreCompressionOpen ↔ SymSubspaceCoreCompressionOpen`. -/
theorem excitationCoreCompression_iff_symSubspaceCoreCompression :
    ExcitationCoreCompressionOpen ↔ SymSubspaceCoreCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hSym
    by_cases hExc : IsExcitationFamily (fun n => normalizeConeTableau (f n))
    · obtain ⟨g, hU, hA, hG, hD, hH⟩ :=
        uniformP_hfree_family
          (normalizeConeTableau_excitation_in_uniformP hunif hanc hsz hdec hExc)
      exact ⟨g, hU, hA, hG, hD, splitLogToffoli_of_hFree hH⟩
    · exact hCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hSym hExc
  · intro hSymCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hNotSym _
    exact hSymCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hNotSym

/-- **EXACT BICONDITIONAL (PROVED).**
    `ExcitationCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem excitationCoreCompression_iff_P_eq_BQP :
    ExcitationCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  excitationCoreCompression_iff_symSubspaceCoreCompression.trans
    symSubspaceCoreCompression_iff_P_eq_BQP

end PvsBQP.ExcitationUniform
