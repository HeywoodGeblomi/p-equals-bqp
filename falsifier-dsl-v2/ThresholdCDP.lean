import FalsifierDSL
import PillarCDP
import StabRankDecider
import MatchgateDecider

/-!
# Exact 2/3-Threshold Compilers & Full 4-Pillar CDPs (ThresholdCDP)

This file upgrades the remaining two pillars from PillarCDP.lean to zero-promise,
complete-on-fragment decision procedures for the intrinsic induced language
d.inducedLang (Pr[accept] >= 2/3):

1. StabRank (full pillar): compileStabSplit23 appends an exact XOR-cancellation
   tail stabCancel23NG to StabRankUniform.compileStabSplit, shifting the one-hot
   acceptance readout from Pr > 1/2 (i < V) to exact Pr >= 2/3 (3 * i <= 2 * V,
   i.e. 3 * stabSplitSimExp >= 2^s). P-uniformity composes srEmitter as a black box
   with a single-loop srCancelStage23.
2. Matchgate (full pillar, including mgHouse4): compileMatchgate23 replaces
   the final sign-bit readout of MatchgateUniform.compileMatchgate with an exact
   2/3-threshold comparator testing 3 * matchgateDiag + 4^h4 <= 0 (i.e.
   -3 * matchgateDiag - 4^h4 >= 0). Because every mgHouse4 expands to 115 raw
   gates containing 23 Toffoli gates (while mgX, mgZ, mgGHH, mgFSWAP contain 0
   Toffoli gates), whenever h4 > 0 we have ops.length < Lmg c, so the unused
   scratch region mgMidScr c ops.length inside Amg c hosts the 4 addSubG calls
   and single notG bit-load (2^(2 * h4) = 4^h4) with zero layout changes.
   P-uniformity reuses mgSetup..mgAllOps, counts h4 = toffoliCount / 23 via
   RMScan.scan, and emits the threshold readout via CutwidthUniform.cwEmitAddSub.
3. Full 4-pillar union (decideFullPillarCDP): combines decideCutwidth,
   decideSymSubspace, decideMatchgate, and decideStabRank into a single
   zero-promise complete-on-fragment CDP.

Honest caveat: completeness holds restricted to each accepted fragment (every family
in the fragment has d.inducedLang in UniformP). A false verdict only means "outside
the fragment", never computational hardness, and none of this resolves P vs BQP.
-/

namespace PvsBQP
namespace FalsifierDSL

open PvsBQP
open PvsBQP.MatchgateCore
open PvsBQP.MatchgateUniform
open PvsBQP.StabRankCore
open PvsBQP.StabRankUniform
open PvsBQP.CutwidthCore
open PvsBQP.CutwidthUniform
open PvsBQP.TableauToffoliCore
open PvsBQP.LogToffoliUniform
open PvsBQP.CliffordUniform
open PvsBQP.InterferenceAttack
open PvsBQP.FinalInterferenceAttack
open LHC
open RM

/-! ============================================================================
    PART 1: EXACT 2/3-THRESHOLD STABRANK COMPILER & COMPLETE-ON-FRAGMENT CDP
    ============================================================================ -/

/-- Exact 2/3-threshold classical acceptance predicate from the stabilizer-rank
    Clifford branch sum: 3 * stabSplitSimExp >= 2^s. -/
def stabSplitSimAccept23 {n : Nat} (c : QuantumCircuit n)
    (ws : List (Fin (n + c.ancillas))) (x : Bits n) : Bool :=
  decide (3 * stabSplitSimExp (condBranches c ws) x ≥ ((2 ^ ws.length : Nat) : Int))

/-- EXACT ZERO-PROMISE IFF FOR STABRANK:
    Whenever every branch in condBranches c ws is Toffoli-free (Clifford),
    stabSplitSimAccept23 c ws x = true <-> accepts (runQuantum c x) c.output
    holds unconditionally with NO IsBoundedError promise. -/
theorem stabSplitSimAccept23_iff_accepts {n : Nat} (c : QuantumCircuit n)
    (ws : List (Fin (n + c.ancillas))) (hws : ws.Nodup)
    (hsafe : ∀ w ∈ ws, isSafeSplitWire c w = true)
    (hcliff : ∀ b ∈ condBranches c ws, toffoliCount b.gates = 0)
    (x : Bits n) :
    stabSplitSimAccept23 c ws x = true ↔ accepts (runQuantum c x) c.output := by
  have hAW := condBranches_acceptWeight_and_hCount c ws hws hsafe x
  have hsumEq :
      2 * (acceptWeight (runQuantum c x) c.output : Int) =
        ((2 ^ (hCount c.gates - ws.length) : Nat) : Int) *
          (((condBranches c ws).length : Int) + stabSplitSimExp (condBranches c ws) x) := by
    have hbrs : ∀ (l : List (QuantumCircuit n)),
        (∀ b ∈ l, toffoliCount b.gates = 0) →
        (∀ b ∈ l, hCount b.gates = hCount c.gates - ws.length) →
        2 * ((l.map (fun b => acceptWeight (runQuantum b x) b.output)).sum : Int) =
          ((2 ^ (hCount c.gates - ws.length) : Nat) : Int) *
            ((l.length : Int) + stabSplitSimExp l x) := by
      intro l
      induction l with
      | nil => intro _ _; simp [stabSplitSimExp]
      | cons b rest ih =>
        intro hcl hh
        have hbcl := hcl b (List.Mem.head _)
        have hbh := hh b (List.Mem.head _)
        have hrec := ih (fun b' hb' => hcl b' (List.Mem.tail _ hb'))
          (fun b' hb' => hh b' (List.Mem.tail _ hb'))
        have h1 := clifford_two_acceptWeight_eq b hbcl x
        rw [hbh] at h1
        simp only [List.map_cons, List.sum_cons, Int.natCast_add, List.length_cons,
          stabSplitSimExp] at hrec ⊢
        grind
    rw [hAW.1]
    apply hbrs (condBranches c ws) hcliff
    intro b hb
    have := hAW.2 b hb
    omega
  have hlen : (condBranches c ws).length = 2 ^ ws.length := condBranches_length c ws
  have hh_ge : ws.length ≤ hCount c.gates := by
    cases hbrs : condBranches c ws with
    | nil =>
      have h0 := congrArg List.length hbrs
      rw [hlen, List.length_nil] at h0
      have : 0 < 2 ^ ws.length := Nat.pow_pos (by decide)
      omega
    | cons b _ =>
      have := hAW.2 b (hbrs ▸ List.Mem.head _)
      omega
  have hpow : (2 ^ (hCount c.gates - ws.length) : Nat) * (2 ^ ws.length : Nat) =
      2 ^ (runQuantum c x).hadamards := by
    rw [runQuantum_hadamards_eq_hCount, ← Nat.pow_add, Nat.sub_add_cancel hh_ge]
  have hposA : (0 : Int) < ((2 ^ (hCount c.gates - ws.length) : Nat) : Int) := by
    exact_mod_cast Nat.pow_pos (a := 2) (n := hCount c.gates - ws.length) (by decide)
  rw [hlen] at hsumEq
  unfold stabSplitSimAccept23 accepts
  rw [decide_eq_true_iff]
  constructor
  · intro hge
    have hmul : ((2 ^ (hCount c.gates - ws.length) : Nat) : Int) *
        (3 * stabSplitSimExp (condBranches c ws) x - ((2 ^ ws.length : Nat) : Int)) ≥ 0 :=
      Int.mul_nonneg (Int.le_of_lt hposA) (by omega)
    have haccI : 3 * (acceptWeight (runQuantum c x) c.output : Int) ≥
        2 * (((2 ^ (hCount c.gates - ws.length) : Nat) : Int) * ((2 ^ ws.length : Nat) : Int)) := by
      grind
    rw [← Int.natCast_mul, hpow] at haccI
    exact_mod_cast haccI
  · intro hacc
    have haccI : 3 * (acceptWeight (runQuantum c x) c.output : Int) ≥
        2 * ((2 ^ (runQuantum c x).hadamards : Nat) : Int) := by exact_mod_cast hacc
    rw [← hpow, Int.natCast_mul] at haccI
    have hmul : ((2 ^ (hCount c.gates - ws.length) : Nat) : Int) *
        (3 * stabSplitSimExp (condBranches c ws) x - ((2 ^ ws.length : Nat) : Int)) ≥ 0 := by
      grind
    by_contra hlt
    have hneg : ((2 ^ (hCount c.gates - ws.length) : Nat) : Int) *
        (3 * stabSplitSimExp (condBranches c ws) x - ((2 ^ ws.length : Nat) : Int)) < 0 :=
      Int.mul_neg_of_pos_of_neg hposA (by omega)
    omega

/-- Predicate selecting one-hot indices in (2V/3, V) to XOR-cancel from compileStabSplit. -/
def cancelGood23 (V i : Nat) : Bool :=
  decide (i < V ∧ 2 * V < 3 * i)

/-- XOR-cancellation tail turning goodPosS (Vs c) (i < V) into 3 * i <= 2 * V. -/
def stabCancel23NG {n : Nat} (c : QuantumCircuit n) : List NG :=
  outGates (XEs c) (Ns c) (OUTs c) (cancelGood23 (Vs c))

/-- Full classical gate list for the exact 2/3-threshold stabilizer-rank compiler. -/
def compileStabSplit23NG {n : Nat} (c : QuantumCircuit n) : List NG :=
  compileStabSplitNG c ++ stabCancel23NG c

/-- Oblivious polynomial-size classical Boolean circuit deciding accepts (>= 2/3)
    exactly on every LogStabSplit circuit with zero promise gap. -/
def compileStabSplit23 {n : Nat} (c : QuantumCircuit n) : ClassicalCircuit n where
  ancillas := As c
  gates := (compileStabSplit23NG c).filterMap (NG.toCG (Ws c))
  output := ⟨OUTs c, by unfold As; omega⟩

/-- Generalization of outGates_spec to arbitrary initial value e OUT:
    outGates XORs good vf into OUT and preserves all other wires. -/
private theorem outGates_xor_spec (W XE N OUT vf : Nat) (good : Nat → Bool) (e : Env)
    (hz : e 0 = false) (hO : XE + N ≤ OUT) (hW : OUT < W) (hvf : vf < N)
    (hreg : ∀ i, i < N → e (XE + i) = decide (i = vf)) :
    runN W (outGates XE N OUT good) e OUT = (e OUT ^^ good vf) ∧
    (∀ z, z ≠ OUT → runN W (outGates XE N OUT good) e z = e z) := by
  unfold outGates
  have h := loop_inv (W := W) (fun i => if good i then copyG (XE + i) OUT else [])
    (fun k e' => e' OUT = (e OUT ^^ (decide (vf < k) && good vf)) ∧ ∀ z, z ≠ OUT → e' z = e z)
    N e
    ⟨by simp, fun _ _ => rfl⟩
    (fun k e' hk ⟨I1, I2⟩ => by
      have hz' : e' 0 = false := by rw [I2 0 (by omega)]; exact hz
      by_cases hg : good k
      · simp only [hg, ite_true]
        have h1 := copyG_run (W := W) e' hz' (a := XE + k) (t := OUT) (by omega) hW (by omega)
          (by omega)
        refine ⟨?_, fun z hz2 => by rw [h1, ite_eq_right hz2]; exact I2 z hz2⟩
        rw [h1, ite_eq_left rfl, I1, I2 _ (by omega), hreg k hk]
        by_cases hkv : k = vf
        · subst hkv
          have hlt1 : decide (k < k + 1) = true := decide_eq_true (by omega)
          have hlt0 : decide (k < k) = false := decide_eq_false (by omega)
          rw [hlt1, hlt0]; simp [hg]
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
  refine ⟨?_, h.2⟩
  rw [h.1, decide_eq_true hvf, Bool.true_and]

private theorem goodPosS_xor_cancelGood23 (V vf : Nat) (hV : 1 ≤ V) :
    (goodPosS V vf ^^ cancelGood23 V vf) = decide (3 * vf ≤ 2 * V) := by
  unfold goodPosS cancelGood23
  by_cases h1 : 3 * vf ≤ 2 * V
  · have hlt : vf < V := by omega
    have hnot : ¬(vf < V ∧ 2 * V < 3 * vf) := by omega
    rw [decide_eq_true hlt, decide_eq_false hnot, decide_eq_true h1]; rfl
  · by_cases hlt : vf < V
    · have hboth : vf < V ∧ 2 * V < 3 * vf := ⟨hlt, by omega⟩
      rw [decide_eq_true hlt, decide_eq_true hboth, decide_eq_false h1]; rfl
    · have hnot : ¬(vf < V ∧ 2 * V < 3 * vf) := fun h => hlt h.1
      rw [decide_eq_false hlt, decide_eq_false hnot, decide_eq_false h1]; rfl

/-- EXACT 2/3-THRESHOLD EVALUATION OF compileStabSplit23 c. -/
theorem compileStabSplit23_eval {n : Nat} (c : QuantumCircuit n)
    (hcliff : ∀ br ∈ condBranches c (safeSplitWires c), toffoliCount br.gates = 0) (x : Bits n) :
    evalClassical (compileStabSplit23 c) x =
      stabSplitSimAccept23 c (safeSplitWires c) x := by
  have hbridge : evalClassical (compileStabSplit23 c) x =
      runN (Ws c) (compileStabSplit23NG c) (envOf (x.padZeros (As c))) (OUTs c) := by
    unfold evalClassical compileStabSplit23
    have hOW : OUTs c < Ws c := by unfold Ws As; omega
    have h := congrFun (envOf_bridge (W := Ws c) (compileStabSplit23NG c) (x.padZeros (As c))) (OUTs c)
    simp only [envOf, dite_eq_left hOW] at h
    exact h
  rw [hbridge]
  unfold compileStabSplit23NG compileStabSplitNG stabCancel23NG
  simp only [runN_append]
  let e0 := envOf (x.padZeros (As c))
  have he0_anc : ∀ i, i < As c → e0 i = false := by
    intro i hi
    have hlt : i < n + As c := by omega
    simp only [e0, envOf, hlt, ↓reduceDIte]
    rw [Bits.get_padZeros]; simp [hi]
  have he0_in : ∀ i : Fin n, e0 (As c + i.val) = x.get i := by
    intro i
    have hlt : As c + i.val < n + As c := by omega
    simp only [e0, envOf, hlt, ↓reduceDIte]
    rw [Bits.get_padZeros]
    have hnot : ¬ (As c + i.val < As c) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  have hVpos : 1 ≤ Vs c := Nat.pow_pos (by decide)
  have hinit := notG_run (W := Ws c) (t := 1 + Vs c) e0 (he0_anc 0 (by unfold As OUTs XEs Ns; omega))
    (by unfold Ws As OUTs XEs Ns; omega) (by omega)
  generalize he1 : runN (Ws c) (notG (1 + Vs c)) e0 = e1 at hinit ⊢
  let pos (j : Nat) : Nat := (Vs c + stabPartialSum c x j).toNat
  have hpos_eq : ∀ j, j ≤ Vs c → ((pos j : Nat) : Int) = (Vs c : Int) + stabPartialSum c x j := by
    intro j hj; have hb := stabPartialSum_bound c x j; dsimp only [pos]; omega
  have hloop := loop_inv (W := Ws c) (stabBranchStepNG c)
    (fun j e' =>
      e' 0 = false ∧
      (∀ i : Fin n, e' (As c + i.val) = x.get i) ∧
      (∀ i, i < Ns c → e' (1 + j * Qs c + i) = decide (i = pos j)) ∧
      (∀ i, 1 + j * Qs c + Ns c ≤ i → i < As c → e' i = false)) (Vs c) e1
    ⟨by rw [hinit 0, ite_eq_right (by omega)]; exact he0_anc 0 (by unfold As OUTs XEs Ns; omega),
     fun i => by rw [hinit _, ite_eq_right (by unfold As OUTs XEs Ns; omega)]; exact he0_in i,
     fun i hi => by
       rw [Nat.zero_mul, Nat.add_zero, hinit (1 + i)]
       have hp0 : pos 0 = Vs c := by simp [pos, stabPartialSum]
       rw [hp0]
       have h1A : 1 + i < As c := by
         have : 1 ≤ Vs c * Qs c := Nat.mul_pos hVpos (by unfold Qs Ns; omega)
         unfold Ns at hi; unfold As OUTs XEs Ns; omega
       by_cases h : i = Vs c
       · subst h; rw [ite_eq_left rfl, he0_anc _ h1A]; simp
       · rw [ite_eq_right (by omega), he0_anc _ h1A]; simp [h],
     fun i hi1 hi2 => by
       rw [hinit i, ite_eq_right (by unfold Ns at hi1; omega)]
       exact he0_anc i hi2⟩
    (fun k e' hk ⟨hz', hin', hreg', hfr'⟩ => by
      have hbf_mem : branchFwdGates c k ∈ condGatesBranches c.gates (safeSplitWires c) :=
        branchFwdGates_mem_condGatesBranches c k (show k < 2 ^ (safeSplitWires c).length from hk)
      have hbf_tf : toffoliCount (branchFwdGates c k) = 0 := by
        have hmem : (⟨c.ancillas, branchFwdGates c k, c.output⟩ : QuantumCircuit n) ∈
            condBranches c (safeSplitWires c) := by
          unfold condBranches; exact List.mem_map.mpr ⟨branchFwdGates c k, hbf_mem, rfl⟩
        exact hcliff _ hmem
      have hrev_tf : toffoliCount (branchRevGates c k) = 0 := by
        rw [← branchFwdGates_reverse_eq, toffoliCount_reverse']; exact hbf_tf
      have hpk : ((pos k : Nat) : Int) = (Vs c : Int) + stabPartialSum c x k := hpos_eq k (by omega)
      have hpk1 : ((pos (k + 1) : Nat) : Int) = (Vs c : Int) + stabPartialSum c x (k + 1) := hpos_eq (k + 1) (by omega)
      have hstep_sum : stabPartialSum c x (k + 1) = stabPartialSum c x k +
          evalPauliBasis (backConj (branchFwdGates c k) (pauliZ c.output)) (x.padZeros c.ancillas) := by
        simp [stabPartialSum, List.range_succ]
      have hshift_eq : shiftPos
          (noX (backConj (branchFwdGates c k) (pauliZ c.output)))
          (!(xor (backConj (branchFwdGates c k) (pauliZ c.output)).sign
            (bitDot (backConj (branchFwdGates c k) (pauliZ c.output)).z
              (x.padZeros c.ancillas).get))) (pos k) = pos (k + 1) := by
        have h1 := shiftPos_evalBState
          { active := true, p := backConj (branchFwdGates c k) (pauliZ c.output) }
          (x.padZeros c.ancillas) (pos k) (fun _ _ _ => by
            have hb := stabPartialSum_bound c x k; omega)
        simp only [Bool.true_and] at h1
        have h2 : evalBState { active := true, p := backConj (branchFwdGates c k) (pauliZ c.output) }
            (x.padZeros c.ancillas) =
            evalPauliBasis (backConj (branchFwdGates c k) (pauliZ c.output)) (x.padZeros c.ancillas) := by
          simp [evalBState]
        rw [h2] at h1
        omega
      have hv_lt : pos k < Ns c := by have hb := stabPartialSum_bound c x k; unfold Ns; omega
      have hv'_lt : pos (k + 1) < Ns c := by have hb := stabPartialSum_bound c x (k + 1); unfold Ns; omega
      have hspec := stabBranchStepNG_spec c x k (pos k) hk hv_lt hrev_tf
        (by rw [hshift_eq]; exact hv'_lt)
        (fun _ _ => by have hb := stabPartialSum_bound c x k; omega)
        e' hz' hin' hreg' (fun i hi1 hi2 => hfr' i hi1 (by
          have : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right (Qs c) (Nat.succ_le_of_lt hk)
          unfold As OUTs XEs; omega))
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hspec.2 0 (Or.inl (by unfold Ns; omega))]; exact hz'
      · intro i
        rw [hspec.2 (As c + i.val) (Or.inr (by
          have : (k + 1) * Qs c ≤ Vs c * Qs c := Nat.mul_le_mul_right (Qs c) (Nat.succ_le_of_lt hk)
          unfold As OUTs XEs; omega))]
        exact hin' i
      · intro i hi; rw [hspec.1 i hi, hshift_eq]
      · intro i hi1 hi2
        rw [hspec.2 i (Or.inr hi1)]
        exact hfr' i (by have : k * Qs c ≤ (k + 1) * Qs c := Nat.mul_le_mul_right (Qs c) (by omega); omega) hi2)
  generalize he2 : runN (Ws c) ((List.range (Vs c)).flatMap (stabBranchStepNG c)) e1 = e2 at hloop ⊢
  rcases hloop with ⟨hz2, _, hreg2, hfr2⟩
  have hps := hpos_eq (Vs c) (Nat.le_refl _)
  have hv_lt : pos (Vs c) < Ns c := by
    have hb := stabPartialSum_bound c x (Vs c); unfold Ns; omega
  have h1 := outGates_xor_spec (Ws c) (XEs c) (Ns c) (OUTs c) (pos (Vs c)) (goodPosS (Vs c))
    e2 hz2 (by unfold OUTs; omega) (by unfold Ws As; omega) hv_lt hreg2
  generalize he3 : runN (Ws c) (outGates (XEs c) (Ns c) (OUTs c) (goodPosS (Vs c))) e2 = e3 at h1 ⊢
  have he2_out : e2 (OUTs c) = false :=
    hfr2 (OUTs c) (by unfold OUTs XEs; omega) (by unfold As; omega)
  have he3_z : e3 0 = false := by rw [h1.2 0 (by unfold OUTs XEs; omega)]; exact hz2
  have he3_reg : ∀ i, i < Ns c → e3 (XEs c + i) = decide (i = pos (Vs c)) := fun i hi => by
    rw [h1.2 (XEs c + i) (by unfold OUTs; omega)]; exact hreg2 i hi
  have h2 := outGates_xor_spec (Ws c) (XEs c) (Ns c) (OUTs c) (pos (Vs c)) (cancelGood23 (Vs c))
    e3 he3_z (by unfold OUTs; omega) (by unfold Ws As; omega) hv_lt he3_reg
  rw [h2.1, h1.1, he2_out, Bool.false_xor, goodPosS_xor_cancelGood23 (Vs c) (pos (Vs c)) hVpos]
  have hsum_neg : stabSplitSimExp (condBranches c (safeSplitWires c)) x = -stabPartialSum c x (Vs c) := by
    unfold stabSplitSimExp condBranches
    rw [List.map_map]
    have hnoT : ∀ w ∈ safeSplitWires c, ∀ g ∈ c.gates, gateTargetsZ w g = false := by
      intro w hw
      have hs := safeSplitWires_safe c w hw
      simp only [isSafeSplitWire, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hs
      exact hs.2
    have hceq := condGatesBranches_sum_eq_range
      (fun gs => -evalPauliBasis (backConj gs (pauliZ c.output)) (x.padZeros c.ancillas))
      (safeSplitWires c) (safeSplitWires_nodup c) c.gates hnoT
    change ((condGatesBranches c.gates (safeSplitWires c)).map
      (fun gs => -evalPauliBasis (backConj gs (pauliZ c.output)) (x.padZeros c.ancillas))).sum = _
    rw [hceq]
    unfold stabPartialSum Vs Ss branchFwdGates
    have hnegSum : ∀ l : List Int, (l.map (-·)).sum = -l.sum := by
      intro l; induction l with
      | nil => simp
      | cons a r ih => simp [ih]; omega
    rw [← hnegSum, List.map_map]
    rfl
  unfold stabSplitSimAccept23
  change decide (3 * pos (Vs c) ≤ 2 * Vs c) =
    decide (3 * stabSplitSimExp (condBranches c (safeSplitWires c)) x ≥ ((2 ^ (safeSplitWires c).length : Nat) : Int))
  have hVs_eq : (2 ^ (safeSplitWires c).length : Nat) = Vs c := rfl
  rw [hVs_eq, hsum_neg]
  by_cases h : 3 * pos (Vs c) ≤ 2 * Vs c
  · have h2' : 3 * -stabPartialSum c x (Vs c) ≥ (Vs c : Int) := by omega
    rw [decide_eq_true h, decide_eq_true h2']
  · have h2' : ¬(3 * -stabPartialSum c x (Vs c) ≥ (Vs c : Int)) := by omega
    rw [decide_eq_false h, decide_eq_false h2']

/-- Polynomial-size bound for compileStabSplit23. -/
theorem compileStabSplit23_size_poly (f : QuantumFamily)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogStabSplit f) :
    PolyBounded (fun n => (compileStabSplit23 (f n)).ancillas) ∧
    PolyBounded (fun n => (compileStabSplit23 (f n)).gates.length) := by
  have hBase := compileStabSplit_size_poly f hAnc hGates hLog
  refine ⟨hBase.1, ?_⟩
  have hAdd : PolyBounded (fun n => (compileStabSplit (f n)).gates.length + 2 * As (f n)) :=
    PolyBounded.add hBase.2 (PolyBounded.scale 2 hBase.1)
  refine PolyBounded.mono (fun n => ?_) hAdd
  change ((compileStabSplitNG (f n) ++ stabCancel23NG (f n)).filterMap (NG.toCG (Ws (f n)))).length ≤ _
  rw [List.filterMap_append, List.length_append]
  have h1 : ((compileStabSplitNG (f n)).filterMap (NG.toCG (Ws (f n)))).length =
      (compileStabSplit (f n)).gates.length := rfl
  rw [h1]
  have h2 : ((stabCancel23NG (f n)).filterMap (NG.toCG (Ws (f n)))).length ≤
      (stabCancel23NG (f n)).length := List.length_filterMap_le _ _
  have h3 : (stabCancel23NG (f n)).length ≤ 2 * Ns (f n) := by
    unfold stabCancel23NG outGates
    have haux : ∀ l : List Nat,
        (l.flatMap (fun i => if cancelGood23 (Vs (f n)) i then copyG (XEs (f n) + i) (OUTs (f n)) else [])).length ≤
          2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons a r ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        by_cases hc : cancelGood23 (Vs (f n)) a = true
        · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
          have hlen : (copyG (XEs (f n) + a) (OUTs (f n))).length = 2 := rfl
          omega
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
          simp only [List.length_nil]; omega
    simpa [List.length_range] using haux (List.range (Ns (f n)))
  have hNA : Ns (f n) ≤ As (f n) := (sr_bounds (f n)).2.2.2.2.2.2.1
  omega

/-- RM condition expression testing cancelGood23 V i:
    zero iff i < V and 2 * V < 3 * i. -/
def eCancel23 : Ex NR :=
  .add (.sub (.add (.reg rI1) (.const 1)) (.reg rV))
       (.sub (.add (.mul (.const 2) (.reg rV)) (.const 1)) (.mul (.const 3) (.reg rI1)))

/-- RM cancellation stage appending stabCancel23NG c after srEmitter. -/
def srCancelStage23 : Stmt NR :=
  loopE rI1 rC1 (.reg rNN) (ifE eCancel23 (copyM LogToffoliUniform.eXEI LogToffoliUniform.eOC) .skip)

/-- Full P-uniform register-machine emitter for compileStabSplit23. -/
def srEmitter23 : Stmt NR := .seq srEmitter srCancelStage23

private theorem srCancelStage23_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) srCancelStage23 (SRG c) p (SRG c) p (cb B 10000 3)
      (E (Ws c) (stabCancel23NG c)) := by
  let w := encodeQuantumCircuit c
  obtain ⟨_, _, hVA, _, _, _, hNA, _, hXEA, hOCA⟩ := sr_bounds c
  have h4W : 4 * Ws c + 10 ≤ B := by unfold Ws; omega
  have hSRG_V : SRG c rV = Vs c := SRG_val c rV
  have hSRG_NN : SRG c rNN = Ns c := SRG_val c rNN
  have hSRG_XE : SRG c rXE = XEs c := SRG_val c rXE
  have hSRG_OC : SRG c rOC = OUTs c := SRG_val c rOC
  have hSRG_W : SRG c rW = Ws c := SRG_val c rW
  have h := loopE_spec (w := w) B rI1 rC1 (by decide) (by decide) (by decide)
    (.reg rNN) (by decide) (ifE eCancel23 (copyM LogToffoliUniform.eXEI LogToffoliUniform.eOC) .skip)
    (SRG c) p (SRG_clean c)
    (SRG_hi c rI1 (by decide)) (SRG_hi c rC1 (by decide))
    (by simp only [Ex.AllLe, hSRG_NN]; omega)
    9000 2 (by decide)
    (fun i => E (Ws c) (if cancelGood23 (Vs c) i then copyG (XEs c + i) (OUTs c) else []))
    (fun i hi => by
      simp only [Ex.eval, hSRG_NN] at hi
      let ρ := setR (setR (SRG c) rI1 i) rC1 (Ns c - i)
      have hρc : Clean ρ := ((SRG_clean c).setR _ (by decide) _).setR _ (by decide) _
      have hI1 : ρ rI1 = i := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hV : ρ rV = Vs c := by simp (disch := decide) only [ρ, setR_other, hSRG_V]
      have hXE : ρ rXE = XEs c := by simp (disch := decide) only [ρ, setR_other, hSRG_XE]
      have hOC : ρ rOC = OUTs c := by simp (disch := decide) only [ρ, setR_other, hSRG_OC]
      have hW : ρ rW = Ws c := by simp (disch := decide) only [ρ, setR_other, hSRG_W]
      have hG_all : eCancel23.AllLe ρ B := by
        simp only [eCancel23, Ex.AllLe, Ex.eval, hI1, hV]
        omega
      have hif := ifE_spec (w := w) B eCancel23
        (copyM LogToffoliUniform.eXEI LogToffoliUniform.eOC) .skip ρ ρ p p (cb B 6000 2)
        (E (Ws c) (if cancelGood23 (Vs c) i then copyG (XEs c + i) (OUTs c) else []))
        (hρc rCF (by decide)) hρc.tz (by decide) (by decide) hG_all
        (fun h0 => by
          simp only [eCancel23, Ex.eval, hI1, hV] at h0
          have hgp : cancelGood23 (Vs c) i = true := by
            unfold cancelGood23; simp only [decide_eq_true_eq]; omega
          have hm := copyM_spec (w := w) B LogToffoliUniform.eXEI LogToffoliUniform.eOC
            LogToffoliUniform.sm_eXEI LogToffoliUniform.sm_eOC ρ p hρc
            (by simp only [LogToffoliUniform.eXEI, Ex.AllLe, Ex.eval, hXE, hI1]; omega)
            (by simp only [LogToffoliUniform.eOC, Ex.AllLe, hOC]; omega)
            (by simp only [LogToffoliUniform.eXEI, LogToffoliUniform.eOC, Ex.eval, hXE, hI1, hOC, hW]; unfold Ws As OUTs; omega)
          rw [hW] at hm
          exact hm.out (by simp only [hgp, ↓reduceIte, LogToffoliUniform.eXEI, LogToffoliUniform.eOC, Ex.eval, hXE, hI1, hOC]))
        (fun hnz => by
          simp only [eCancel23, Ex.eval, hI1, hV] at hnz
          have hgp : cancelGood23 (Vs c) i = false := by
            unfold cancelGood23; simp only [decide_eq_false_iff_not]; omega
          exact ((Runs.skip ρ p).mono (Nat.zero_le _)).out (by simp [hgp, E, encodeClassicalGates]))
      refine hif.mono ?_
      have hcc_eq : cb B eCancel23.cc eCancel23.dd = cb B eCancel23.cc 2 := rfl
      have hcc : cb B eCancel23.cc eCancel23.dd ≤ cb B 2000 2 := by
        rw [hcc_eq]; exact cb_c (by decide)
      have hB2 : B + 1 ≤ (B + 1) ^ 2 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 2); simpa using this
      unfold cb at hcc ⊢; omega)
  simp only [Ex.eval, hSRG_NN] at h
  exact (h.mono (cb_c (by decide))).out (by simp [stabCancel23NG, outGates, E_flatMap])

theorem srEmitter23_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hcliff : ∀ br ∈ condBranches c (safeSplitWires c), toffoliCount br.gates = 0)
    (hB : 100 * (n + As c) + 100 + 20 * (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) srEmitter23 (init0 n) (encodeQuantumCircuit c).length
      (SRG c) (encodeQuantumCircuit c).length (cb B 430000 6)
      (encodeClassicalCircuit (compileStabSplit23 c)) := by
  have s1 := srEmitter_spec c B hcliff hB
  have s2 := srCancelStage23_spec c B (encodeQuantumCircuit c).length hB
  refine ((s1.seq s2).mono ?_).out ?_
  · have a2 : cb B 10000 3 ≤ cb B 10000 6 := cb_d (by decide)
    unfold cb at a2 ⊢; omega
  · show encodeHeader (As c) (OUTs c) ++ E (Ws c) (compileStabSplitNG c) ++ E (Ws c) (stabCancel23NG c) =
        encodeHeader (As c) (OUTs c) ++ E (Ws c) (compileStabSplit23NG c)
    simp only [compileStabSplit23NG, E_append, List.append_assoc]

private theorem poly_pow6 {f : Nat → Nat} (hf : PolyBounded f) :
    PolyBounded (fun n => f n ^ 6) := by
  have h2 := PolyBounded.mul hf hf
  have h4 := CliffordUniform.PolyBounded.pow4 hf
  have h6 := PolyBounded.mul h4 h2
  exact PolyBounded.mono (fun n => by
    show f n ^ 6 ≤ f n ^ 4 * (f n * f n)
    have : f n ^ 6 = f n ^ 4 * f n ^ 2 := by rw [← Nat.pow_add]
    rw [this, Nat.pow_two]; exact Nat.le_refl _) h6

/-- P-uniformity of compileStabSplit23 on every LogStabSplit family. -/
theorem compileStabSplit23_pUniform (f : QuantumFamily) (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogStabSplit f) :
    PUniformClassical (fun n => compileStabSplit23 (f n)) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hA : PolyBounded (fun n => As (f n)) :=
    (compileStabSplit_size_poly f hAnc hGates hLog).1
  have hB : PolyBounded (fun n => 100 * (n + As (f n)) + 100 + 20 * Lb n + 1) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add
      (PolyBounded.scale 100 (PolyBounded.add hn hA)) (PolyBounded.const 100))
      (PolyBounded.scale 20 hLb)) (PolyBounded.const 1)
  have hcost : PolyBounded (fun n => cb (100 * (n + As (f n)) + 100 + 20 * Lb n) 430000 6) :=
    PolyBounded.mono (fun n => Nat.le_refl _) (PolyBounded.scale 430000 (poly_pow6 hB))
  unfold PUniformClassical
  refine polyTime_compose hU srEmitter23
    (fun n => encodeClassicalCircuit (compileStabSplit23 (f n))) _ hcost ?_
  intro n
  obtain ⟨cost, hle, hexec⟩ :=
    srEmitter23_spec (f n) (100 * (n + As (f n)) + 100 + 20 * Lb n) (hLog.2 n)
      (by have := hlen n; omega)
  exact ⟨SRG (f n), _, cost, hle, hexec⟩

/-- PROVED (zero-promise, full StabRank pillar):
    Every GenFam accepted by decideStabRank has its intrinsic inducedLang in UniformP,
    with NO IsBoundedError or DecidesQuantum hypothesis. -/
theorem stabRank_inducedLang_in_uniformP (d : GenFam)
    (hYes : decideStabRank d = true) :
    UniformP d.inducedLang := by
  have hLog := decideStabRank_sound d hYes
  have hU := GenFam.eval_pUniform d
  have hAnc := GenFam.eval_ancillas_poly d
  have hGates := GenFam.eval_gates_poly d
  have hSize := compileStabSplit23_size_poly d.eval hAnc hGates hLog
  refine ⟨fun n => compileStabSplit23 (d.eval n),
    compileStabSplit23_pUniform d.eval hU hAnc hGates hLog,
    hSize.1, hSize.2, ?_⟩
  intro x
  change d.inducedLang x ↔
    evalClassical (compileStabSplit23 (d.eval x.length)) (Bits.ofList x) = true
  rw [compileStabSplit23_eval (d.eval x.length) (hLog.2 x.length) (Bits.ofList x)]
  exact (stabSplitSimAccept23_iff_accepts (d.eval x.length) (safeSplitWires (d.eval x.length))
    (safeSplitWires_nodup _) (safeSplitWires_safe _) (hLog.2 x.length) (Bits.ofList x)).symm

/-- PROVED, two-sided on the full StabRank fragment:
    On families accepted by decideStabRank,
    decideStabRank d = true <-> UniformP d.inducedLang. -/
theorem stabRank_decides_uniformP_both_ways (d : GenFam)
    (hd : decideStabRank d = true) :
    decideStabRank d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => stabRank_inducedLang_in_uniformP d hd, fun _ => hd⟩

/-! ============================================================================
    PART 2: EXACT 2/3-THRESHOLD MATCHGATE COMPILER (FULL PILLAR, WITH HOUSE4)
    ============================================================================ -/

/-- Exact 2/3-threshold classical acceptance predicate from the Majorana covariance diagonal:
    accepts iff 3 * matchgateDiag + 4^(opsHouse4Count ops) <= 0. -/
def matchgateSimAccept23 {n : Nat} (c : QuantumCircuit n)
    (ops : List (MatchgateOp (n + c.ancillas))) (x : Bits n) : Bool :=
  decide (3 * matchgateDiag c ops x + ((4 ^ opsHouse4Count ops : Nat) : Int) ≤ 0)

/-- EXACT ZERO-PROMISE IFF FOR FULL MATCHGATE (INCLUDING HOUSE4):
    matchgateSimAccept23 c ops x = true <-> accepts (runQuantum c x) c.output
    holds unconditionally for ALL canonical matchgate circuits (any opsHouse4Count). -/
theorem matchgateSimAccept23_iff_accepts {n : Nat} (c : QuantumCircuit n)
    (ops : List (MatchgateOp (n + c.ancillas)))
    (hgates : c.gates = MatchgateCore.opsGates ops)
    (hanc : 0 < opsHouse4Count ops → 0 < c.ancillas ∧ opsPreservesFirst ops = true)
    (x : Bits n) :
    matchgateSimAccept23 c ops x = true ↔ accepts (runQuantum c x) c.output := by
  have heq := matchgateAcceptWeight_eq c ops hgates hanc x
  have hhad := hadamards_runQuantum c x
  have hpos2 : (0 : Int) < ((2 ^ hCount c.gates : Nat) : Int) := by
    exact_mod_cast Nat.pow_pos (a := 2) (n := hCount c.gates) (by decide)
  have hpos4 : (0 : Int) < ((4 ^ opsHouse4Count ops : Nat) : Int) := by
    exact_mod_cast Nat.pow_pos (a := 4) (n := opsHouse4Count ops) (by decide)
  unfold matchgateSimAccept23 accepts
  rw [decide_eq_true_iff, hhad]
  constructor
  · intro hle
    have hmul : ((2 ^ hCount c.gates : Nat) : Int) *
        (3 * (((4 ^ opsHouse4Count ops : Nat) : Int) - matchgateDiag c ops x)) ≥
        ((2 ^ hCount c.gates : Nat) : Int) * (4 * ((4 ^ opsHouse4Count ops : Nat) : Int)) := by
      have h1 : 4 * ((4 ^ opsHouse4Count ops : Nat) : Int) ≤
          3 * (((4 ^ opsHouse4Count ops : Nat) : Int) - matchgateDiag c ops x) := by omega
      exact Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hpos2)
    have hmul2 : (2 * ((4 ^ opsHouse4Count ops : Nat) : Int)) *
        (3 * (acceptWeight (runQuantum c x) c.output : Int)) ≥
        (2 * ((4 ^ opsHouse4Count ops : Nat) : Int)) *
        (2 * ((2 ^ hCount c.gates : Nat) : Int)) := by
      grind
    have haccI : 3 * (acceptWeight (runQuantum c x) c.output : Int) ≥
        2 * ((2 ^ hCount c.gates : Nat) : Int) := by
      by_contra hlt
      have hneg : (2 * ((4 ^ opsHouse4Count ops : Nat) : Int)) *
          (3 * (acceptWeight (runQuantum c x) c.output : Int) -
            2 * ((2 ^ hCount c.gates : Nat) : Int)) < 0 :=
        Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      grind
    exact_mod_cast haccI
  · intro hacc
    have haccI : 3 * (acceptWeight (runQuantum c x) c.output : Int) ≥
        2 * ((2 ^ hCount c.gates : Nat) : Int) := by exact_mod_cast hacc
    have hmul : ((2 ^ hCount c.gates : Nat) : Int) *
        (-(3 * matchgateDiag c ops x + ((4 ^ opsHouse4Count ops : Nat) : Int))) ≥ 0 := by
      have h1 : (2 * ((4 ^ opsHouse4Count ops : Nat) : Int)) *
          (3 * (acceptWeight (runQuantum c x) c.output : Int) -
            2 * ((2 ^ hCount c.gates : Nat) : Int)) ≥ 0 :=
        Int.mul_nonneg (by omega) (by omega)
      grind
    by_contra hgt
    have hneg : ((2 ^ hCount c.gates : Nat) : Int) *
        (-(3 * matchgateDiag c ops x + ((4 ^ opsHouse4Count ops : Nat) : Int))) < 0 :=
      Int.mul_neg_of_pos_of_neg hpos2 (by omega)
    omega

/-- Exact number of Toffoli gates in one mgHouse4 expansion (23). -/
theorem toffoliCount_house4Gates5 : toffoliCount house4Gates5 = 23 := by decide

/-- Exact raw gate length of one mgHouse4 expansion (115). -/
theorem length_house4Gates5 : house4Gates5.length = 115 := by decide

private theorem toffoliCount_map_liftGate5 {m : Nat} (w : Fin 5 → Fin m)
    (hinj : ∀ i j : Fin 5, i ≠ j → w i ≠ w j) (gs : List (QGate 5)) :
    toffoliCount (gs.map (liftGate5 w hinj)) = toffoliCount gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    cases g <;> simp [liftGate5, toffoliCount, ih]

private theorem toffoliCount_append' {m : Nat} (a b : List (QGate m)) :
    toffoliCount (a ++ b) = toffoliCount a + toffoliCount b := by
  induction a with
  | nil => simp [toffoliCount]
  | cons g r ih => cases g <;> simp [toffoliCount, ih] <;> omega

/-- Every canonical matchgate op list has toffoliCount (opsGates ops) = 23 * opsHouse4Count ops. -/
theorem toffoliCount_opsGates {m : Nat} (ops : List (MatchgateOp m)) :
    toffoliCount (MatchgateCore.opsGates ops) = 23 * opsHouse4Count ops := by
  induction ops with
  | nil => simp [MatchgateCore.opsGates, opsHouse4Count, toffoliCount]
  | cons op r ih =>
    simp only [MatchgateCore.opsGates, opsHouse4Count, toffoliCount_append', ih]
    cases op with
    | mgX _ => simp [MatchgateCore.opGates, opIsHouse4, toffoliCount]
    | mgZ _ => simp [MatchgateCore.opGates, opIsHouse4, toffoliCount]
    | mgGHH _ _ => simp [MatchgateCore.opGates, opIsHouse4, toffoliCount]
    | mgFSWAP _ _ => simp [MatchgateCore.opGates, opIsHouse4, toffoliCount]
    | mgHouse4 j hj =>
      simp only [MatchgateCore.opGates, opIsHouse4, house4Gates, toffoliCount_map_liftGate5,
        toffoliCount_house4Gates5]
      omega

/-- Every canonical matchgate op list satisfies ops.length + 114 * opsHouse4Count ops <= (opsGates ops).length. -/
theorem ops_length_add_house4_le {m : Nat} (ops : List (MatchgateOp m)) :
    ops.length + 114 * opsHouse4Count ops ≤ (MatchgateCore.opsGates ops).length := by
  induction ops with
  | nil => simp [MatchgateCore.opsGates, opsHouse4Count]
  | cons op r ih =>
    simp only [MatchgateCore.opsGates, opsHouse4Count, List.length_append, List.length_cons]
    cases op with
    | mgX _ => simp [MatchgateCore.opGates, opIsHouse4]; omega
    | mgZ _ => simp [MatchgateCore.opGates, opIsHouse4]; omega
    | mgGHH _ _ => simp [MatchgateCore.opGates, opIsHouse4]; omega
    | mgFSWAP _ _ => simp [MatchgateCore.opGates, opIsHouse4]; omega
    | mgHouse4 j hj =>
      simp only [MatchgateCore.opGates, opIsHouse4, house4Gates, List.length_map, length_house4Gates5]
      omega

/-- Exact 2/3-threshold final readout gates for Matchgate.
    When h4 = 0 (or T >= Lmg c), emits mgFinalNG c T.
    When h4 > 0 and T < Lmg c, computes diff = -3 * d - 4^h4 in the unused
    scratch block mgMidScr c T and writes !(signBit diff) to OUTmg c. -/
def mgFinal23NG {n : Nat} (c : QuantumCircuit n) (T h4 : Nat) : List NG :=
  if h4 = 0 ∨ Lmg c ≤ T then
    mgFinalNG c T
  else
    let B := Bmg c
    let C := Cmg c
    let cell := mgTabBase c T + mgCellOff c c.output.val c.output.val
    let sb := mgMidScr c T
    let twoD := sb
    let threeD := sb + B
    let neg3D := sb + 2 * B
    let thr := sb + 3 * B
    let car0 := sb + 4 * B
    let car1 := car0 + C
    let car2 := car1 + C
    let car3 := car2 + C
    let diff := car3 + C
    addSubG B false cell cell twoD car0 ++
    addSubG B false twoD cell threeD car1 ++
    addSubG B true 0 threeD neg3D car2 ++
    notG (thr + 2 * h4) ++
    addSubG B true neg3D thr diff car3 ++
    notG (OUTmg c) ++
    copyG (diff + (B - 1)) (OUTmg c)

/-- Complete NG gate list for compileMatchgate23 c. -/
def compileMatchgate23NG {n : Nat} (c : QuantumCircuit n) : List NG :=
  let ops := parseMatchgate c.gates
  let h4 := toffoliCount c.gates / 23
  mgInitStageNG c ++ mgAllOpsNG c 0 ops ++ mgFinal23NG c ops.length h4

/-- Oblivious polynomial-size classical Boolean circuit deciding accepts (>= 2/3)
    exactly on every canonical Matchgate circuit (including mgHouse4) with zero promise. -/
def compileMatchgate23 {n : Nat} (c : QuantumCircuit n) : ClassicalCircuit n where
  ancillas := Amg c
  gates := (compileMatchgate23NG c).filterMap (NG.toCG (Wmg c))
  output := ⟨OUTmg c, by unfold Amg; omega⟩

private theorem toTC_signBit' {B : Nat} (hB : 1 ≤ B) (v : Int) (hv : v.natAbs < 2 ^ (B - 1)) :
    (toTC B v).testBit (B - 1) = decide (v < 0) := by
  have hpow : 2 ^ B = 2 * 2 ^ (B - 1) := by
    cases B with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have hlt := toTC_lt B v
  have htb : (toTC B v).testBit (B - 1) = decide (2 ^ (B - 1) ≤ toTC B v) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases hge : 2 ^ (B - 1) ≤ toTC B v
    · have hdiv : toTC B v / 2 ^ (B - 1) = 1 := by
        have h1 : 1 ≤ toTC B v / 2 ^ (B - 1) := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by omega)
        have h2 : toTC B v / 2 ^ (B - 1) < 2 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by omega)
        omega
      rw [hdiv, decide_eq_true hge]; rfl
    · have hdiv : toTC B v / 2 ^ (B - 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv, decide_eq_false hge]; rfl
  rw [htb]
  by_cases hneg : v < 0
  · have hval : toTC B v = 2 ^ B - v.natAbs := by
      unfold toTC
      have hv_eq : v = -((v.natAbs : Nat) : Int) := by omega
      have hlt_sub : 2 ^ B - v.natAbs < 2 ^ B := by omega
      have hmod : v % ((2 ^ B : Nat) : Int) = ((2 ^ B - v.natAbs : Nat) : Int) := by
        have h1 : v = ((2 ^ B - v.natAbs : Nat) : Int) + (-1 : Int) * ((2 ^ B : Nat) : Int) := by omega
        calc v % ((2 ^ B : Nat) : Int)
            = (((2 ^ B - v.natAbs : Nat) : Int) + (-1 : Int) * ((2 ^ B : Nat) : Int)) % ((2 ^ B : Nat) : Int) :=
              congrArg (· % ((2 ^ B : Nat) : Int)) h1
          _ = ((2 ^ B - v.natAbs : Nat) : Int) % ((2 ^ B : Nat) : Int) := Int.add_mul_emod_self_right _ _ _
          _ = ((2 ^ B - v.natAbs : Nat) : Int) := Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt_sub)
      rw [hmod]; exact Int.toNat_natCast _
    rw [hval, decide_eq_true hneg, decide_eq_true (by omega)]
  · have hval : toTC B v = v.natAbs := by
      unfold toTC
      have hv_eq : v = ((v.natAbs : Nat) : Int) := by omega
      have hlt_nat : v.natAbs < 2 ^ B := by omega
      have hmod : v % ((2 ^ B : Nat) : Int) = ((v.natAbs : Nat) : Int) := by
        rw [hv_eq]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt_nat)
      rw [hmod]; exact Int.toNat_natCast _
    rw [hval, decide_eq_false hneg, decide_eq_false (by omega)]

private theorem toTC_pow2_testBit {B k j : Nat} (hk : k < B) (_hj : j < B) :
    (toTC B ((2 ^ k : Nat) : Int)).testBit j = decide (j = k) := by
  have hval : toTC B ((2 ^ k : Nat) : Int) = 2 ^ k := by
    unfold toTC
    have hlt : 2 ^ k < 2 ^ B := Nat.pow_lt_pow_right (by decide) hk
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]
    exact Int.toNat_natCast _
  rw [hval, Nat.testBit_two_pow]
  by_cases h : j = k
  · subst h; simp
  · have h' : k ≠ j := fun heq => h heq.symm
    simp [h, h']

private theorem toTC_zero_testBit {B j : Nat} : (toTC B 0).testBit j = false := by
  have hval : toTC B 0 = 0 := by unfold toTC; simp
  rw [hval, Nat.zero_testBit]

private theorem mgCellOff_lt_TBYTES' {n : Nat} (c : QuantumCircuit n) {a b : Nat}
    (ha : a < Mmg c) (hb : b < Mmg c) : mgCellOff c a b + Bmg c ≤ TBYTESmg c := by
  unfold mgCellOff TBYTESmg CELLSmg
  have hidx : a * Mmg c + b + 1 ≤ Mmg c * Mmg c := by
    calc a * Mmg c + b + 1 ≤ a * Mmg c + Mmg c := by omega
      _ = (a + 1) * Mmg c := by rw [Nat.succ_mul]
      _ ≤ Mmg c * Mmg c := Nat.mul_le_mul_right _ ha
  have := Nat.mul_le_mul_right (Bmg c) hidx
  rw [Nat.add_mul, Nat.one_mul] at this
  exact this

private theorem mgTabBase_le_OUT' {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t ≤ Lmg c) :
    mgTabBase c t + TBYTESmg c ≤ OUTmg c := by
  unfold OUTmg mgTabBase
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _) _

private theorem mgMidScr_pscr_le_OUT {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t < Lmg c) :
    mgMidScr c t + PSCRmg c ≤ OUTmg c := by
  have hMpos : 1 ≤ Mmg c := Nat.lt_of_le_of_lt (Nat.zero_le _) c.output.isLt
  have hCpos : 1 ≤ CELLSmg c := by unfold CELLSmg; exact Nat.mul_pos hMpos hMpos
  have h1 : PSCRmg c ≤ CELLSmg c * PSCRmg c := by
    calc PSCRmg c = 1 * PSCRmg c := (Nat.one_mul _).symm
      _ ≤ CELLSmg c * PSCRmg c := Nat.mul_le_mul_right _ hCpos
  have h2 : mgMidScr c t + CELLSmg c * PSCRmg c ≤ mgTabBase c (t + 1) := by
    rw [← mgTabBase_succ c t]; unfold mgOutScr mgMidBase; omega
  have h3 : mgTabBase c (t + 1) ≤ OUTmg c := by
    have hle : t + 1 ≤ Lmg c := ht
    have := mgTabBase_le_OUT' c hle; omega
  omega

/-- Tight-frame version of mgAllOpsNG_spec: frames all wires outside
    [mgMidScr c t, mgMidScr c (t + ops.length)). -/
private theorem mgAllOpsNG_tight_spec {n : Nat} (c : QuantumCircuit n) :
    ∀ (ops : List (MatchgateOp (Mmg c))) (t : Nat), t + ops.length ≤ Lmg c →
      ∀ (M : Fin (Mmg c) → Fin (Mmg c) → Int) (e : Env),
      (∀ k < Bmg c, e k = false) →
      (∀ a b : Fin (Mmg c), ∀ k < Bmg c,
        e (mgTabBase c t + mgCellOff c a.val b.val + k) = (toTC (Bmg c) (M a b)).testBit k) →
      (∀ i, mgMidScr c t ≤ i → i < mgMidScr c (t + ops.length) → e i = false) →
      let e' := runN (Wmg c) (mgAllOpsNG c t ops) e
      (∀ a b : Fin (Mmg c), ∀ k < Bmg c,
        e' (mgTabBase c (t + ops.length) + mgCellOff c a.val b.val + k) =
          (toTC (Bmg c) (runCovMat ops M a b)).testBit k) ∧
      (∀ i, ¬(mgMidScr c t ≤ i ∧ i < mgMidScr c (t + ops.length)) → e' i = e i) := by
  intro ops
  induction ops with
  | nil =>
    intro t _ M e _ heSrc _
    simp only [mgAllOpsNG, runN_nil, List.length_nil, Nat.add_zero, runCovMat, List.foldl_nil]
    exact ⟨heSrc, fun _ _ => trivial⟩
  | cons op rest ih =>
    intro t ht M e hZeroReg heSrc hZeroFresh
    simp only [List.length_cons] at ht hZeroFresh
    simp only [mgAllOpsNG, runN_append, List.length_cons]
    have ht1 : t < Lmg c := by omega
    have hmono : ∀ a b : Nat, a ≤ b → mgMidScr c a ≤ mgMidScr c b := fun a b hab => by
      unfold mgMidScr mgTabBase
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _) _
    have hmid_le : mgMidScr c (t + 1) ≤ mgMidScr c (t + (rest.length + 1)) :=
      hmono (t + 1) (t + (rest.length + 1)) (by omega)
    have hmid_eq : mgTabBase c (t + 1) + TBYTESmg c = mgMidScr c (t + 1) := rfl
    have hstep := mgOpStageNG_spec c t ht1 op M e hZeroReg heSrc
      (fun i h1 h2 => hZeroFresh i h1 (by rw [hmid_eq] at h2; omega))
    let e1 := runN (Wmg c) (mgOpStageNG c t op) e
    have hZeroReg1 : ∀ k < Bmg c, e1 k = false := fun k hk => by
      dsimp only [e1]; rw [hstep.2 k (by unfold mgMidScr mgTabBase; omega)]; exact hZeroReg k hk
    have hZeroFresh1 : ∀ i, mgMidScr c (t + 1) ≤ i → i < mgMidScr c (t + 1 + rest.length) → e1 i = false := by
      intro i h1 h2
      dsimp only [e1]
      rw [hstep.2 i (by rw [hmid_eq]; omega)]
      have h0 : mgMidScr c t ≤ mgMidScr c (t + 1) := hmono t (t + 1) (Nat.le_succ t)
      have hidx : t + 1 + rest.length = t + (rest.length + 1) := by omega
      exact hZeroFresh i (by omega) (by rw [← hidx]; exact h2)
    have hrest := ih (t + 1) (by omega) (stepCovMat op M) e1 hZeroReg1 hstep.1 hZeroFresh1
    have hidx : t + 1 + rest.length = t + (rest.length + 1) := by omega
    rw [hidx] at hrest
    refine ⟨hrest.1, fun i hi => ?_⟩
    have h0 : mgMidScr c t ≤ mgMidScr c (t + 1) := hmono t (t + 1) (Nat.le_succ t)
    rw [hrest.2 i (by omega)]
    dsimp only [e1]
    rw [hstep.2 i (by rw [hmid_eq]; omega)]

/-- EXACT 2/3-THRESHOLD COMPILER CORRECTNESS FOR FULL MATCHGATE (INCLUDING HOUSE4). -/
theorem compileMatchgate23_correct {n : Nat} (c : QuantumCircuit n)
    (ops : List (MatchgateOp (n + c.ancillas)))
    (hgates : c.gates = MatchgateCore.opsGates ops) (x : Bits n) :
    evalClassical (compileMatchgate23 c) x = matchgateSimAccept23 c ops x := by
  have hparse : parseMatchgate c.gates = ops := by rw [hgates, parseMatchgate_opsGates]
  have hh4 : toffoliCount c.gates / 23 = opsHouse4Count ops := by
    rw [hgates, toffoliCount_opsGates]
    exact Nat.mul_div_cancel_left _ (by decide)
  have hTle : ops.length ≤ Lmg c := by
    rw [← hparse]; exact parseMatchgate_length_le c.gates
  have hrun : evalClassical (compileMatchgate23 c) x =
      runN (Wmg c) (compileMatchgate23NG c) (envOf (x.padZeros (Amg c))) (OUTmg c) := by
    unfold evalClassical compileMatchgate23
    have hbr := envOf_bridge (W := Wmg c) (compileMatchgate23NG c) (x.padZeros (Amg c))
    have hout : OUTmg c < Wmg c := by unfold Wmg Amg; omega
    have h1 := congrFun hbr (OUTmg c)
    simp only [envOf, dite_eq_left hout] at h1
    exact h1
  rw [hrun]
  unfold compileMatchgate23NG
  rw [hparse, hh4, runN_append, runN_append]
  let e0 := envOf (x.padZeros (Amg c))
  have hZeroAnc : ∀ i < Amg c, e0 i = false := fun i hi => by
    dsimp [e0]; unfold envOf
    simp only [show i < n + Amg c by omega, ↓reduceDIte]
    rw [Bits.get_padZeros]; simp [hi]
  have hIn : ∀ j (hj : j < n), e0 (Amg c + j) = x.get ⟨j, hj⟩ := fun j hj => by
    dsimp [e0]; unfold envOf
    simp only [show Amg c + j < n + Amg c by omega, ↓reduceDIte]
    rw [Bits.get_padZeros]
    have hnot : ¬ (Amg c + j < Amg c) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  have hInit := mgInitStageNG_spec c x e0 hZeroAnc hIn
  let e1 := runN (Wmg c) (mgInitStageNG c) e0
  have hZeroReg1 : ∀ k < Bmg c, e1 k = false := fun k hk => by
    dsimp only [e1]; rw [hInit.2 k (by unfold mgTabBase; omega)]
    exact hZeroAnc k (by unfold Amg OUTmg mgTabBase; omega)
  have hZeroFresh1 : ∀ i, mgMidScr c 0 ≤ i → i < mgMidScr c (0 + ops.length) → e1 i = false := by
    intro i h1 h2
    have hmid0 : mgTabBase c 0 + TBYTESmg c = mgMidScr c 0 := rfl
    have hmid_le : mgMidScr c (0 + ops.length) ≤ OUTmg c := by
      rw [Nat.zero_add]; unfold mgMidScr; exact mgTabBase_le_OUT' c hTle
    dsimp only [e1]; rw [hInit.2 i (by rw [hmid0]; omega)]
    exact hZeroAnc i (by unfold Amg; omega)
  have hOps := mgAllOpsNG_tight_spec c ops 0 (by rw [Nat.zero_add]; exact hTle)
    (initCovMat (Mmg c) (x.padZeros c.ancillas)) e1 hZeroReg1 hInit.1 hZeroFresh1
  let e2 := runN (Wmg c) (mgAllOpsNG c 0 ops) e1
  have hZeroReg2 : ∀ k < Bmg c, e2 k = false := fun k hk => by
    dsimp only [e2]; rw [hOps.2 k (by unfold mgMidScr mgTabBase; omega)]; exact hZeroReg1 k hk
  have hOps2 := hOps.2
  rw [Nat.zero_add] at hOps2
  have hOut2 : e2 (OUTmg c) = false := by
    have hmid_le : mgMidScr c ops.length ≤ OUTmg c := by
      unfold mgMidScr; exact mgTabBase_le_OUT' c hTle
    dsimp only [e2]; rw [hOps2 (OUTmg c) (fun ⟨_, hlt⟩ => Nat.not_lt.mpr hmid_le hlt)]
    dsimp only [e1]; rw [hInit.2 (OUTmg c) (by
      have := mgTabBase_le_OUT' c (t := 0) (Nat.zero_le _); omega)]
    exact hZeroAnc (OUTmg c) (by unfold Amg; omega)
  have hDiag2 : ∀ k < Bmg c,
      e2 (mgTabBase c ops.length + mgCellOff c c.output.val c.output.val + k) =
        (toTC (Bmg c) (matchgateDiag c ops x)).testBit k := by
    intro k hk
    have h1 := hOps.1 c.output c.output k hk
    rw [Nat.zero_add] at h1
    exact h1
  have hd_abs : (matchgateDiag c ops x).natAbs ≤ 64 ^ opsHouse4Count ops :=
    runCovMat_init_natAbs_le ops (x.padZeros c.ancillas) c.output c.output
  by_cases hzero : opsHouse4Count ops = 0
  · -- Case h4 = 0: mgFinal23NG = mgFinalNG
    unfold mgFinal23NG
    simp only [hzero, true_or, ↓reduceIte, mgFinalNG]
    have hcell_lt : mgTabBase c ops.length + mgCellOff c c.output.val c.output.val + (Bmg c - 1) < OUTmg c := by
      have h1 := mgTabBase_le_OUT' c hTle
      have h2 := mgCellOff_lt_TBYTES' c c.output.isLt c.output.isLt
      have hB1 : 1 ≤ Bmg c := by unfold Bmg; omega
      omega
    have hcp := copyG_run (W := Wmg c) e2 (hZeroReg2 0 (by unfold Bmg; omega))
      (a := mgTabBase c ops.length + mgCellOff c c.output.val c.output.val + (Bmg c - 1))
      (t := OUTmg c) (by unfold Wmg Amg; omega) (by unfold Wmg Amg; omega) (by omega)
      (by unfold OUTmg mgTabBase Bmg; omega) (OUTmg c)
    rw [hcp, ite_eq_left rfl, hOut2, Bool.false_xor, hDiag2 (Bmg c - 1) (by unfold Bmg; omega)]
    rw [hzero] at hd_abs
    have hlt_pow : (matchgateDiag c ops x).natAbs < 2 ^ (Bmg c - 1) := by
      have h1 : 2 ^ 1 ≤ 2 ^ (Bmg c - 1) := Nat.pow_le_pow_right (by decide) (by unfold Bmg; omega)
      simp only [Nat.pow_zero] at hd_abs; omega
    rw [toTC_signBit' (by unfold Bmg; omega) _ hlt_pow]
    unfold matchgateSimAccept23
    rw [hzero]
    by_cases hlt : matchgateDiag c ops x < 0
    · rw [decide_eq_true hlt, decide_eq_true (by simp; omega)]
    · rw [decide_eq_false hlt, decide_eq_false (by simp; omega)]
  · -- Case h4 > 0: ops.length < Lmg c, full 2/3-threshold circuit in mgMidScr c ops.length
    have hh4_pos : 0 < opsHouse4Count ops := Nat.pos_of_ne_zero hzero
    have hTlt : ops.length < Lmg c := by
      have hlen := ops_length_add_house4_le ops
      unfold Lmg; rw [hgates]; omega
    have hcond : ¬(opsHouse4Count ops = 0 ∨ Lmg c ≤ ops.length) := by omega
    unfold mgFinal23NG
    simp only [hcond, ↓reduceIte]
    let B := Bmg c
    let C := Cmg c
    let cell := mgTabBase c ops.length + mgCellOff c c.output.val c.output.val
    let sb := mgMidScr c ops.length
    let twoD := sb
    let threeD := sb + B
    let neg3D := sb + 2 * B
    let thr := sb + 3 * B
    let car0 := sb + 4 * B
    let car1 := car0 + C
    let car2 := car1 + C
    let car3 := car2 + C
    let diff := car3 + C
    let d := matchgateDiag c ops x
    let h4 := opsHouse4Count ops
    have hB_def : B = 6 * Lmg c + 5 := rfl
    have hC_def : C = 4 * B + 1 := rfl
    have hsb_OUT : sb + PSCRmg c ≤ OUTmg c := mgMidScr_pscr_le_OUT c hTlt
    have hPSCR : PSCRmg c = 4 * B + 5 * C := rfl
    have hOUT_W : OUTmg c < Wmg c := by unfold Wmg Amg; omega
    have hcell_sb : cell + B ≤ sb := by
      have := mgCellOff_lt_TBYTES' c c.output.isLt c.output.isLt
      dsimp only [cell, sb, B]; unfold mgMidScr; omega
    have hcell_B0 : B ≤ cell := by
      dsimp only [cell, B]; unfold mgTabBase; omega
    have hsb_zero : ∀ i, sb ≤ i → i < OUTmg c → e2 i = false := by
      intro i h1 h2
      dsimp only [e2]
      rw [hOps2 i (fun ⟨_, hlt⟩ => Nat.not_lt.mpr h1 hlt)]
      dsimp only [e1]
      have h0le : mgTabBase c 0 + TBYTESmg c ≤ sb := by
        dsimp only [sb]; unfold mgMidScr mgTabBase
        simp only [Nat.zero_mul, Nat.add_zero]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.zero_le _) _) _
      rw [hInit.2 i (by omega)]
      exact hZeroAnc i (by unfold Amg; omega)
    have hh4_le_L : h4 ≤ Lmg c := by
      have hlen := ops_length_add_house4_le ops
      dsimp only [h4]; unfold Lmg; rw [hgates]; omega
    have h2h4_lt_B : 2 * h4 < B := by omega
    simp only [runN_append]
    -- Step 1: twoD = d + d
    have s1 := addSubG_spec (W := Wmg c) (B := B) false cell cell twoD car0 d d e2
      (hZeroReg2 0 (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      hDiag2 hDiag2 (fun j hj => hsb_zero _ (by omega) (by omega)) (fun j hj => hsb_zero _ (by omega) (by omega))
    let e3 := runN (Wmg c) (addSubG B false cell cell twoD car0) e2
    have he3_z : ∀ k < B, e3 k = false := fun k hk => by
      dsimp only [e3]; rw [s1.2 k (by omega) (by omega)]; exact hZeroReg2 k hk
    have he3_cell : ∀ k < B, e3 (cell + k) = (toTC B d).testBit k := fun k hk => by
      dsimp only [e3]; rw [s1.2 _ (by omega) (by omega)]; exact hDiag2 k hk
    have he3_twoD : ∀ k < B, e3 (twoD + k) = (toTC B (d + d)).testBit k := fun k hk => by
      simpa using s1.1 k hk
    -- Step 2: threeD = (d + d) + d
    have s2 := addSubG_spec (W := Wmg c) (B := B) false twoD cell threeD car1 (d + d) d e3
      (he3_z 0 (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      he3_twoD he3_cell
      (fun j hj => by dsimp only [e3]; rw [s1.2 _ (by omega) (by omega)]; exact hsb_zero _ (by omega) (by omega))
      (fun j hj => by dsimp only [e3]; rw [s1.2 _ (by omega) (by omega)]; exact hsb_zero _ (by omega) (by omega))
    let e4 := runN (Wmg c) (addSubG B false twoD cell threeD car1) e3
    have he4_z : ∀ k < B, e4 k = false := fun k hk => by
      dsimp only [e4]; rw [s2.2 k (by omega) (by omega)]; exact he3_z k hk
    have he4_threeD : ∀ k < B, e4 (threeD + k) = (toTC B (d + d + d)).testBit k := fun k hk => by
      simpa using s2.1 k hk
    -- Step 3: neg3D = 0 - (d + d + d)
    have s3 := addSubG_spec (W := Wmg c) (B := B) true 0 threeD neg3D car2 0 (d + d + d) e4
      (he4_z 0 (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (fun j hj => by rw [Nat.zero_add, he4_z j hj, toTC_zero_testBit]) he4_threeD
      (fun j hj => by
        dsimp only [e4]; rw [s2.2 _ (by omega) (by omega)]
        dsimp only [e3]; rw [s1.2 _ (by omega) (by omega)]
        exact hsb_zero _ (by omega) (by omega))
      (fun j hj => by
        dsimp only [e4]; rw [s2.2 _ (by omega) (by omega)]
        dsimp only [e3]; rw [s1.2 _ (by omega) (by omega)]
        exact hsb_zero _ (by omega) (by omega))
    let e5 := runN (Wmg c) (addSubG B true 0 threeD neg3D car2) e4
    have he5_z : ∀ k < B, e5 k = false := fun k hk => by
      dsimp only [e5]; rw [s3.2 k (by omega) (by omega)]; exact he4_z k hk
    have he5_neg3D : ∀ k < B, e5 (neg3D + k) = (toTC B (0 - (d + d + d))).testBit k := fun k hk => by
      simpa using s3.1 k hk
    -- Step 4: thr = 2^(2 * h4) = 4^h4
    have s4 := notG_run (W := Wmg c) (t := thr + 2 * h4) e5 (he5_z 0 (by omega)) (by omega) (by omega)
    let e6 := runN (Wmg c) (notG (thr + 2 * h4)) e5
    have he6_z0 : e6 0 = false := by dsimp only [e6]; rw [s4 0, ite_eq_right (by omega)]; exact he5_z 0 (by omega)
    have he6_neg3D : ∀ k < B, e6 (neg3D + k) = (toTC B (0 - (d + d + d))).testBit k := fun k hk => by
      dsimp only [e6]; rw [s4 _, ite_eq_right (by omega)]; exact he5_neg3D k hk
    have he6_thr : ∀ k < B, e6 (thr + k) = (toTC B ((2 ^ (2 * h4) : Nat) : Int)).testBit k := fun k hk => by
      rw [toTC_pow2_testBit h2h4_lt_B hk]
      dsimp only [e6]; rw [s4 (thr + k)]
      have hprev : e5 (thr + k) = false := by
        dsimp only [e5]; rw [s3.2 _ (by omega) (by omega)]
        dsimp only [e4]; rw [s2.2 _ (by omega) (by omega)]
        dsimp only [e3]; rw [s1.2 _ (by omega) (by omega)]
        exact hsb_zero _ (by omega) (by omega)
      by_cases hkeq : k = 2 * h4
      · subst hkeq; rw [ite_eq_left rfl, hprev]; simp
      · rw [ite_eq_right (by omega), hprev, decide_eq_false hkeq]
    -- Step 5: diff = neg3D - thr = -3*d - 4^h4
    have s5 := addSubG_spec (W := Wmg c) (B := B) true neg3D thr diff car3
      (0 - (d + d + d)) ((2 ^ (2 * h4) : Nat) : Int) e6
      he6_z0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
      he6_neg3D he6_thr
      (fun j hj => by
        dsimp only [e6]; rw [s4 _, ite_eq_right (by omega)]
        dsimp only [e5]; rw [s3.2 _ (by omega) (by omega)]
        dsimp only [e4]; rw [s2.2 _ (by omega) (by omega)]
        dsimp only [e3]; rw [s1.2 _ (by omega) (by omega)]
        exact hsb_zero _ (by omega) (by omega))
      (fun j hj => by
        dsimp only [e6]; rw [s4 _, ite_eq_right (by omega)]
        dsimp only [e5]; rw [s3.2 _ (by omega) (by omega)]
        dsimp only [e4]; rw [s2.2 _ (by omega) (by omega)]
        dsimp only [e3]; rw [s1.2 _ (by omega) (by omega)]
        exact hsb_zero _ (by omega) (by omega))
    let e7 := runN (Wmg c) (addSubG B true neg3D thr diff car3) e6
    have he7_z0 : e7 0 = false := by dsimp only [e7]; rw [s5.2 0 (by omega) (by omega)]; exact he6_z0
    have he7_out : e7 (OUTmg c) = false := by
      dsimp only [e7]; rw [s5.2 (OUTmg c) (by omega) (by omega)]
      dsimp only [e6]; rw [s4 (OUTmg c), ite_eq_right (by omega)]
      dsimp only [e5]; rw [s3.2 (OUTmg c) (by omega) (by omega)]
      dsimp only [e4]; rw [s2.2 (OUTmg c) (by omega) (by omega)]
      dsimp only [e3]; rw [s1.2 (OUTmg c) (by omega) (by omega)]
      exact hOut2
    have he7_diff : e7 (diff + (B - 1)) =
        (toTC B (0 - (d + d + d) - ((2 ^ (2 * h4) : Nat) : Int))).testBit (B - 1) := by
      simpa using s5.1 (B - 1) (by omega)
    -- Step 6: OUT = !(signBit diff)
    have s6 := notG_run (W := Wmg c) (t := OUTmg c) e7 he7_z0 hOUT_W (by omega)
    let e8 := runN (Wmg c) (notG (OUTmg c)) e7
    have he8_z0 : e8 0 = false := by dsimp only [e8]; rw [s6 0, ite_eq_right (by omega)]; exact he7_z0
    have he8_out : e8 (OUTmg c) = true := by dsimp only [e8]; rw [s6 (OUTmg c), ite_eq_left rfl, he7_out]; rfl
    have he8_diff : e8 (diff + (B - 1)) = e7 (diff + (B - 1)) := by
      dsimp only [e8]; rw [s6 _, ite_eq_right (by omega)]
    have s7 := copyG_run (W := Wmg c) e8 he8_z0 (a := diff + (B - 1)) (t := OUTmg c)
      (by omega) hOUT_W (by omega) (by omega) (OUTmg c)
    rw [s7, ite_eq_left rfl, he8_out, Bool.true_xor, he8_diff, he7_diff]
    have hpow4 : (2 ^ (2 * h4) : Nat) = 4 ^ h4 := by rw [Nat.pow_mul]
    have hval_eq : (0 - (d + d + d) - ((2 ^ (2 * h4) : Nat) : Int)) = -(3 * d + ((4 ^ h4 : Nat) : Int)) := by
      rw [hpow4]; omega
    rw [hval_eq]
    have hbound : (-(3 * d + ((4 ^ h4 : Nat) : Int))).natAbs < 2 ^ (B - 1) := by
      have h4le64 : 4 ^ h4 ≤ 64 ^ h4 := Nat.pow_le_pow_left (by decide) h4
      have h64eq : 64 ^ h4 = 2 ^ (6 * h4) := by rw [Nat.pow_mul]
      have hmul4 : 4 * 2 ^ (6 * h4) = 2 ^ (6 * h4 + 2) := by
        rw [Nat.pow_add]; simp [Nat.mul_comm]
      have hpow_lt : 2 ^ (6 * h4 + 2) < 2 ^ (B - 1) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      have hd' : d.natAbs ≤ 64 ^ h4 := hd_abs
      have hnat : (-(3 * d + ((4 ^ h4 : Nat) : Int))).natAbs ≤ 3 * d.natAbs + 4 ^ h4 := by
        have h1 : (-(3 * d + ((4 ^ h4 : Nat) : Int))).natAbs = (3 * d + ((4 ^ h4 : Nat) : Int)).natAbs :=
          Int.natAbs_neg _
        rw [h1]
        have h2 := Int.natAbs_add_le (3 * d) ((4 ^ h4 : Nat) : Int)
        have h3 : (3 * d).natAbs = 3 * d.natAbs := by
          rw [Int.natAbs_mul]; rfl
        have h4a : (((4 ^ h4 : Nat) : Int)).natAbs = 4 ^ h4 := Int.natAbs_natCast _
        omega
      omega
    rw [toTC_signBit' (by omega) _ hbound]
    unfold matchgateSimAccept23
    dsimp only [d, h4]
    by_cases hle : 3 * matchgateDiag c ops x + ((4 ^ opsHouse4Count ops : Nat) : Int) ≤ 0
    · rw [decide_eq_false (by omega), decide_eq_true hle]; rfl
    · rw [decide_eq_true (by omega), decide_eq_false hle]; rfl

/-- Polynomial-size bound for compileMatchgate23. -/
theorem compileMatchgate23_size_poly (f : QuantumFamily)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PolyBounded (fun n => (compileMatchgate23 (f n)).ancillas) ∧
    PolyBounded (fun n => (compileMatchgate23 (f n)).gates.length) := by
  have hBase := compileMatchgate_size_poly f hAnc hGates
  refine ⟨hBase.1, ?_⟩
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hM : PolyBounded (fun n => n + (f n).ancillas) := PolyBounded.add hn hAnc
  have hB : PolyBounded (fun n => Bmg (f n)) := by
    unfold Bmg Lmg
    exact PolyBounded.add (PolyBounded.scale 6 hGates) (PolyBounded.const 5)
  have hCells : PolyBounded (fun n => CELLSmg (f n)) := PolyBounded.mul hM hM
  have hNG : PolyBounded (fun n => (compileMatchgateNG (f n)).length) :=
    PolyBounded.mono (fun n => compileMatchgateNG_length_le (f n))
      (PolyBounded.add
        (PolyBounded.add
          (PolyBounded.mul hCells (PolyBounded.add (PolyBounded.scale 2 hB) (PolyBounded.const 1)))
          (PolyBounded.mul hGates (PolyBounded.mul hCells (PolyBounded.add (PolyBounded.scale 200 hB) (PolyBounded.const 10)))))
        (PolyBounded.const 2))
  have hAdd : PolyBounded (fun n => (compileMatchgateNG (f n)).length + 100 * Bmg (f n) + 10) :=
    PolyBounded.add (PolyBounded.add hNG (PolyBounded.scale 100 hB)) (PolyBounded.const 10)
  refine PolyBounded.mono (fun n => ?_) hAdd
  unfold compileMatchgate23
  refine Nat.le_trans (List.length_filterMap_le _ _) ?_
  unfold compileMatchgate23NG compileMatchgateNG
  simp only [List.length_append]
  have hfin : (mgFinal23NG (f n) (parseMatchgate (f n).gates).length (toffoliCount (f n).gates / 23)).length ≤
      100 * Bmg (f n) + 10 := by
    unfold mgFinal23NG
    split
    · simp [mgFinalNG, copyG]
    · simp only [List.length_append, notG, copyG, List.length_cons, List.length_nil]
      have ha1 := addSubG_length (Bmg (f n)) false
        (mgTabBase (f n) (parseMatchgate (f n).gates).length + mgCellOff (f n) (f n).output.val (f n).output.val)
        (mgTabBase (f n) (parseMatchgate (f n).gates).length + mgCellOff (f n) (f n).output.val (f n).output.val)
        (mgMidScr (f n) (parseMatchgate (f n).gates).length)
        (mgMidScr (f n) (parseMatchgate (f n).gates).length + 4 * Bmg (f n))
      have ha2 := addSubG_length (Bmg (f n)) false
        (mgMidScr (f n) (parseMatchgate (f n).gates).length)
        (mgTabBase (f n) (parseMatchgate (f n).gates).length + mgCellOff (f n) (f n).output.val (f n).output.val)
        (mgMidScr (f n) (parseMatchgate (f n).gates).length + Bmg (f n))
        (mgMidScr (f n) (parseMatchgate (f n).gates).length + 4 * Bmg (f n) + Cmg (f n))
      have ha3 := addSubG_length (Bmg (f n)) true 0
        (mgMidScr (f n) (parseMatchgate (f n).gates).length + Bmg (f n))
        (mgMidScr (f n) (parseMatchgate (f n).gates).length + 2 * Bmg (f n))
        (mgMidScr (f n) (parseMatchgate (f n).gates).length + 4 * Bmg (f n) + Cmg (f n) + Cmg (f n))
      have ha4 := addSubG_length (Bmg (f n)) true
        (mgMidScr (f n) (parseMatchgate (f n).gates).length + 2 * Bmg (f n))
        (mgMidScr (f n) (parseMatchgate (f n).gates).length + 3 * Bmg (f n))
        (mgMidScr (f n) (parseMatchgate (f n).gates).length + 4 * Bmg (f n) + Cmg (f n) + Cmg (f n) + Cmg (f n) + Cmg (f n))
        (mgMidScr (f n) (parseMatchgate (f n).gates).length + 4 * Bmg (f n) + Cmg (f n) + Cmg (f n) + Cmg (f n))
      omega
  omega

/-! ### P-Uniform Register-Machine Emitter for compileMatchgate23 -/

private theorem MGG_hi' {n : Nat} (c : QuantumCircuit n) (r : Rg) (h : 18 ≤ r.val) : MGG c r = 0 := by
  unfold MGG; rcases r with ⟨v, hv⟩; dsimp only at h ⊢
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => omega
  | _ + 18 => rfl

private theorem MGG_clean' {n : Nat} (c : QuantumCircuit n) : Clean (MGG c) :=
  fun s hs => MGG_hi' c s (by revert s; decide)

/-- RM step for counting Toffoli gates modulo 23:
    increments cwTC; whenever cwTC = 23, clears cwTC and increments cwDW. -/
def mgCountH4StepT : Stmt NR :=
  .seq (.inc cwTC)
    (ifE (.add (.sub (.reg cwTC) (.const 23)) (.sub (.const 23) (.reg cwTC)))
      (.seq (clear cwTC) (.inc cwDW))
      .skip)

/-- RM pass over encodeQuantumCircuit c that computes cwDW = toffoliCount c.gates / 23
    while preserving cwTB and all MGG c registers. -/
def mgCountH4 : Stmt NR :=
  .seq .rewind
    (.seq (readN cwX1)
      (.seq (clear cwX1)
        (.seq (readN cwX1)
          (.seq (clear cwX1)
            (.seq (scan .skip .skip mgCountH4StepT .skip)
              (clear cwTC))))))

private theorem mgCountH4_spec {n : Nat} (c : QuantumCircuit n) (opsLen B p : Nat)
    (hp : p ≤ (encodeQuantumCircuit c).length)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w mgCountH4 (setR (MGG c) cwTB opsLen) p
      (setR (setR (MGG c) cwTB opsLen) cwDW (toffoliCount c.gates / 23)) w.length
      (cb B 10000 3) [] := by
  intro w
  let base := setR (MGG c) cwTB opsLen
  have hbc : Clean base := (MGG_clean' c).setR cwTB (by decide) _
  have hbX1 : base cwX1 = 0 := by simp (disch := decide) only [base, setR_other]; exact MGG_hi' c cwX1 (by decide)
  have hrew := Runs.rewind (w := w) base p
  have hr1 := readN_spec (w := w) B cwX1 (by decide) base hbc hbX1 []
    (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) c.ancillas
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by omega)
  let p1 := (encodeNat c.ancillas ++ [OutSym.sep]).length
  rw [show ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 = p1 by simp [p1]] at hr1
  have hcl1 := clear_spec (w := w) cwX1 (setR base cwX1 c.ancillas) p1
  have hcl1Eq : setR (setR base cwX1 c.ancillas) cwX1 0 = base := by
    simp only [setR_setR]; exact setR_of_eq _ _ _ hbX1
  rw [hcl1Eq] at hcl1
  have hr2 := readN_spec (w := w) B cwX1 (by decide) base hbc hbX1
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by have := c.output.isLt; omega)
  let ph := (encodeHeader c.ancillas c.output.val).length
  rw [show p1 + (encodeNat c.output.val).length + 1 = ph by simp [ph, p1, encodeHeader]; omega] at hr2
  have hcl2 := clear_spec (w := w) cwX1 (setR base cwX1 c.output.val) ph
  have hcl2Eq : setR (setR base cwX1 c.output.val) cwX1 0 = base := by
    simp only [setR_setR]; exact setR_of_eq _ _ _ hbX1
  rw [hcl2Eq] at hcl2
  let St : Nat → Regs NR := fun k => setR (setR base cwDW (k / 23)) cwTC (k % 23)
  let nx : QGate (n + c.ancillas) → Nat → Nat := fun g k =>
    match g with | .toffoli _ _ _ _ _ => k + 1 | _ => k
  have hSt0_eq : St 0 = base := by
    dsimp only [St]; simp only [Nat.zero_div, Nat.zero_mod]
    have hDW0 : base cwDW = 0 := by simp (disch := decide) only [base, setR_other]; exact MGG_hi' c cwDW (by decide)
    have hTC0 : base cwTC = 0 := by simp (disch := decide) only [base, setR_other]; exact MGG_hi' c cwTC (by decide)
    rw [setR_of_eq _ _ _ hDW0, setR_of_eq _ _ _ hTC0]
  have hfold : ∀ (gs : List (QGate (n + c.ancillas))) (k : Nat),
      scanFold nx gs k = k + toffoliCount gs := by
    intro gs; induction gs with
    | nil => intro k; simp [scanFold, toffoliCount]
    | cons g r ih =>
      intro k; cases g <;> simp [scanFold, nx, toffoliCount, ih] <;> omega
  have hout_nil : ∀ (gs : List (QGate (n + c.ancillas))) (k : Nat),
      scanOut (fun _ _ => ([] : List OutSym)) nx gs k = [] := by
    intro gs; induction gs with
    | nil => intro k; rfl
    | cons g r ih => intro k; simp [scanOut, ih]
  have htf_le : ∀ gs : List (QGate (n + c.ancillas)), toffoliCount gs ≤ gs.length := by
    intro gs; induction gs with
    | nil => simp [toffoliCount]
    | cons g r ih => cases g <;> simp [toffoliCount] <;> omega
  have hscan := scan_spec (w := w) (m := n + c.ancillas) (α := Nat) B 500 2 (by decide)
    .skip .skip mgCountH4StepT .skip St nx (fun _ _ => [])
    (fun k => (hbc.setR cwDW (by decide) _).setR cwTC (by decide) _)
    (fun k => ⟨by simp (disch := decide) only [St, base, setR_other]; exact MGG_hi' c rFL (by decide),
               by simp (disch := decide) only [St, base, setR_other]; exact MGG_hi' c rG1 (by decide),
               by simp (disch := decide) only [St, base, setR_other]; exact MGG_hi' c rG2 (by decide),
               by simp (disch := decide) only [St, base, setR_other]; exact MGG_hi' c rG3 (by decide)⟩)
    (by omega)
    (fun gs k => k + toffoliCount gs ≤ c.gates.length)
    (fun g gs k hk => by cases g <;> simp [nx, toffoliCount] at hk ⊢ <;> omega)
    (fun gs k t p' _ => (Runs.skip _ _).mono (Nat.zero_le _))
    (fun gs k c1 t h p' _ => (Runs.skip _ _).mono (Nat.zero_le _))
    (fun gs k c1 c2 t h1 h2 p' hk => by
      let ρ := setR (setR (setR (setR (St k) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val
      have hρc : Clean ρ := ((((hbc.setR cwDW (by decide) _).setR cwTC (by decide) _).setR rFL (by decide) _).setR rG1 (by decide) _).setR rG2 (by decide) _ |>.setR rG3 (by decide) _
      have hTC : ρ cwTC = k % 23 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hDW : ρ cwDW = k / 23 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hinc : Runs w (.inc cwTC) ρ p' (setR ρ cwTC (k % 23 + 1)) p' 1 [] := by
        have h : Runs w (.inc cwTC) ρ p' (setR ρ cwTC (ρ cwTC + 1)) p' 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwTC ρ p'⟩
        rwa [hTC] at h
      let ρ1 := setR ρ cwTC (k % 23 + 1)
      have hρ1c : Clean ρ1 := hρc.setR cwTC (by decide) _
      have hTC1 : ρ1 cwTC = k % 23 + 1 := by simp [ρ1, setR_same]
      let cond : Ex NR := .add (.sub (.reg cwTC) (.const 23)) (.sub (.const 23) (.reg cwTC))
      let ρ' := setR (setR (setR (setR (St (k + 1)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val
      have h1pw : 1 ≤ (B + 1) ^ 2 := one_le_pw B 2
      have hif := ifE_spec (w := w) B cond (.seq (clear cwTC) (.inc cwDW)) .skip ρ1 ρ' p' p' (cb B 200 2) []
        (hρ1c rCF (by decide)) hρ1c.tz (by decide) (by decide)
        (by simp [cond, Ex.AllLe, Ex.eval, hTC1]; omega)
        (fun h0 => by
          simp only [cond, Ex.eval, hTC1] at h0
          have hmod : k % 23 = 22 := by omega
          have hdiv1 : (k + 1) / 23 = k / 23 + 1 := by omega
          have hmod1 : (k + 1) % 23 = 0 := by omega
          have hcl := clear_spec (w := w) cwTC ρ1 p'
          let ρ2 := setR ρ1 cwTC 0
          have hinc2 : Runs w (.inc cwDW) ρ2 p' (setR ρ2 cwDW (k / 23 + 1)) p' 1 [] := by
            have h : Runs w (.inc cwDW) ρ2 p' (setR ρ2 cwDW (ρ2 cwDW + 1)) p' 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwDW ρ2 p'⟩
            have hDW2 : ρ2 cwDW = k / 23 := by simp (disch := decide) only [ρ2, ρ1, setR_other, hDW]
            rwa [hDW2] at h
          have hEq : setR ρ2 cwDW (k / 23 + 1) = ρ' := by
            funext r
            by_cases e3 : r = rG3; · subst e3; simp (disch := decide) only [ρ2, ρ1, ρ, ρ', setR_other, setR_same]
            by_cases e2 : r = rG2; · subst e2; simp (disch := decide) only [ρ2, ρ1, ρ, ρ', setR_other, setR_same]
            by_cases e1 : r = rG1; · subst e1; simp (disch := decide) only [ρ2, ρ1, ρ, ρ', setR_other, setR_same]
            by_cases ef : r = rFL; · subst ef; simp (disch := decide) only [ρ2, ρ1, ρ, ρ', setR_other, setR_same]
            by_cases ed : r = cwDW; · subst ed; simp (disch := decide) only [ρ2, ρ1, ρ, ρ', St, setR_other, setR_same, hdiv1]
            by_cases et : r = cwTC; · subst et; simp (disch := decide) only [ρ2, ρ1, ρ, ρ', St, setR_other, setR_same, hmod1]
            simp [ρ2, ρ1, ρ, ρ', St, setR_other _ _ e3, setR_other _ _ e2, setR_other _ _ e1,
              setR_other _ _ ef, setR_other _ _ ed, setR_other _ _ et]
          rw [hEq] at hinc2
          refine (hcl.seq hinc2).mono ?_
          have h1 : 6 * ρ1 cwTC + 2 + 1 ≤ 200 := by rw [hTC1]; omega
          unfold cb; omega)
        (fun hnz => by
          simp only [cond, Ex.eval, hTC1] at hnz
          have hlt22 : k % 23 < 22 := by omega
          have hdiv1 : (k + 1) / 23 = k / 23 := by omega
          have hmod1 : (k + 1) % 23 = k % 23 + 1 := by omega
          have hEq : ρ1 = ρ' := by
            funext r
            by_cases e3 : r = rG3; · subst e3; simp (disch := decide) only [ρ1, ρ, ρ', setR_other, setR_same]
            by_cases e2 : r = rG2; · subst e2; simp (disch := decide) only [ρ1, ρ, ρ', setR_other, setR_same]
            by_cases e1 : r = rG1; · subst e1; simp (disch := decide) only [ρ1, ρ, ρ', setR_other, setR_same]
            by_cases ef : r = rFL; · subst ef; simp (disch := decide) only [ρ1, ρ, ρ', setR_other, setR_same]
            by_cases ed : r = cwDW; · subst ed; simp (disch := decide) only [ρ1, ρ, ρ', St, setR_other, setR_same, hdiv1]
            by_cases et : r = cwTC; · subst et; simp (disch := decide) only [ρ1, ρ, ρ', St, setR_other, setR_same, hmod1]
            simp [ρ1, ρ, ρ', St, setR_other _ _ e3, setR_other _ _ e2, setR_other _ _ e1,
              setR_other _ _ ef, setR_other _ _ ed, setR_other _ _ et]
          rw [hEq]
          exact (Runs.skip ρ' p').mono (Nat.zero_le _))
      refine (hinc.seq hif).mono ?_
      have hcc_eq : cb B cond.cc cond.dd = cb B cond.cc 1 := rfl
      have hcc : cb B cond.cc cond.dd ≤ cb B 200 2 := by
        rw [hcc_eq]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have hB2 : B + 1 ≤ (B + 1) ^ 2 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 2); simpa using this
      unfold cb at hcc ⊢; omega)
    (fun gs k t p' _ => (Runs.skip _ _).mono (Nat.zero_le _))
    c.gates 0 (encodeHeader c.ancillas c.output.val)
    (by simp [w, encodeQuantumCircuit]) (by omega) (by rw [Nat.zero_add]; exact htf_le c.gates)
  rw [hSt0_eq, hfold, Nat.zero_add, hout_nil] at hscan
  have hclTC := clear_spec (w := w) cwTC (St (toffoliCount c.gates)) w.length
  have hclTCEq : setR (St (toffoliCount c.gates)) cwTC 0 =
      setR (setR (MGG c) cwTB opsLen) cwDW (toffoliCount c.gates / 23) := by
    dsimp only [St]; simp only [setR_setR]
    have hTC0 : (setR base cwDW (toffoliCount c.gates / 23)) cwTC = 0 := by
      simp (disch := decide) only [base, setR_other]; exact MGG_hi' c cwTC (by decide)
    exact setR_of_eq _ _ _ hTC0
  rw [hclTCEq] at hclTC
  refine ((hrew.seq (hr1.seq (hcl1.seq (hr2.seq (hcl2.seq (hscan.seq hclTC)))))).mono ?_).out (by simp)
  have hB3 : B + 1 ≤ (B + 1) ^ 3 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 3); simpa using this
  have h1 := cb_d (B := B) (c := 200) (d := 2) (d' := 3) (by decide)
  have hTC_le : St (toffoliCount c.gates) cwTC ≤ 23 := by
    dsimp only [St]; simp [setR_same]; omega
  have ha_le : (setR base cwX1 c.ancillas) cwX1 ≤ B := by simp [setR_same]; omega
  have ho_le : (setR base cwX1 c.output.val) cwX1 ≤ B := by simp [setR_same]; have := c.output.isLt; omega
  have h23 : (2 : Nat) + 1 = 3 := rfl
  rw [h23]
  unfold cb at h1 ⊢; omega

/-- Phase 5b part A: computes twoD = 2*d and threeD = 3*d, then prepares neg3D, car2, cwX4 = 1. -/
def mgFinal23BodyA : Stmt NR :=
  .seq (setE cwX1 (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE)))
                        (.mul (.add (.mul (.reg rOQ) (.reg rM)) (.reg rOQ)) (.reg cwB))))
    (.seq (setE cwX2 (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwTBYTES)))
      (.seq (setE cwX3 (.add (.reg cwX2) (.mul (.const 4) (.reg cwB))))
        (.seq (cwEmitAddSub cwX4 cwX1 cwX1 cwX2 cwX3)
          (.seq (setE cwX5 (.add (.reg cwX2) (.reg cwB)))
            (.seq (clear cwX3)
              (.seq (setE cwX3 (.add (.add (.reg cwX2) (.mul (.const 4) (.reg cwB))) (.reg cwC)))
                (.seq (cwEmitAddSub cwX4 cwX2 cwX1 cwX5 cwX3)
                  (.seq (clear cwX1)
                    (.seq (setE cwX1 (.add (.reg cwX2) (.mul (.const 2) (.reg cwB))))
                      (.seq (clear cwX3)
                        (.seq (setE cwX3 (.add (.add (.reg cwX2) (.mul (.const 4) (.reg cwB))) (.mul (.const 2) (.reg cwC))))
                          (.inc cwX4))))))))))))

/-- Phase 5b part B: computes neg3D = -3*d, thr = 4^h4, diff = -3*d - 4^h4, OUT = !(signBit diff),
    and clears all temporaries + cwTB + cwDW back to MGG c. -/
def mgClear7 : Stmt NR :=
  .seq (clear cwX1) (.seq (clear cwX2) (.seq (clear cwX3)
    (.seq (clear cwX4) (.seq (clear cwX5) (.seq (clear cwTB) (clear cwDW))))))

def mgFinal23BodyB : Stmt NR :=
  .seq (cwEmitAddSub cwX4 cwQ1 cwX5 cwX1 cwX3)
    (.seq (clear cwX5)
      (.seq (setE cwX5 (.add (.reg cwX2) (.mul (.const 3) (.reg cwB))))
        (.seq (notM (.add (.reg cwX5) (.mul (.const 2) (.reg cwDW))))
          (.seq (clear cwX3)
            (.seq (setE cwX3 (.add (.add (.reg cwX2) (.mul (.const 4) (.reg cwB))) (.mul (.const 3) (.reg cwC))))
              (.seq (clear cwX2)
                (.seq (setE cwX2 (.add (.reg cwX3) (.reg cwC)))
                  (.seq (cwEmitAddSub cwX4 cwX1 cwX5 cwX2 cwX3)
                    (.seq (notM (.reg cwOUT))
                      (.seq (copyM (.add (.reg cwX2) (.sub (.reg cwB) (.const 1))) (.reg cwOUT))
                        mgClear7))))))))))

def mgFinal23Body : Stmt NR := .seq mgFinal23BodyA mgFinal23BodyB

def mgFinal23Stage : Stmt NR :=
  ifE (.reg cwDW)
    (.seq (clear cwDW) mgFinalStage)
    (ifE (.sub (.reg cwL) (.reg cwTB))
      (.seq (clear cwDW) mgFinalStage)
      mgFinal23Body)

private theorem mgFinal23BodyA_spec {n : Nat} (c : QuantumCircuit n) (opsLen h4 B p : Nat)
    (hOps : opsLen < Lmg c) (_hh4_le : h4 ≤ Lmg c)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let Bc := Bmg c
    let Cc := Cmg c
    let cell := mgTabBase c opsLen + mgCellOff c c.output.val c.output.val
    let sb := mgMidScr c opsLen
    let ρMid := setR (setR (setR (setR (setR (setR (setR (MGG c) cwTB opsLen) cwDW h4)
      cwX1 (sb + 2 * Bc)) cwX2 sb) cwX3 (sb + 4 * Bc + 2 * Cc)) cwX4 1) cwX5 (sb + Bc)
    Runs (encodeQuantumCircuit c) mgFinal23BodyA
      (setR (setR (MGG c) cwTB opsLen) cwDW h4) p ρMid p (cb B 170000 3)
      (E (Wmg c) (addSubG Bc false cell cell sb (sb + 4 * Bc) ++
                  addSubG Bc false sb cell (sb + Bc) (sb + 4 * Bc + Cc))) := by
  intro Bc Cc cell sb ρMid
  let w := encodeQuantumCircuit c
  let ρ0 := setR (setR (MGG c) cwTB opsLen) cwDW h4
  have hc0 : Clean ρ0 := ((MGG_clean' c).setR cwTB (by decide) _).setR cwDW (by decide) _
  have hsb_OUT : sb + PSCRmg c ≤ OUTmg c := mgMidScr_pscr_le_OUT c hOps
  have hPSCR : PSCRmg c = 4 * Bc + 5 * Cc := rfl
  have hCc : Cc = 4 * Bc + 1 := rfl
  have hcell_sb : cell + Bc ≤ sb := by
    have := mgCellOff_lt_TBYTES' c c.output.isLt c.output.isLt
    dsimp only [cell, sb, Bc]; unfold mgMidScr; omega
  have hOUT_A : OUTmg c < Amg c := by unfold Amg; omega
  have hW_A : Wmg c = n + Amg c := rfl
  have hB_A : Bc ≤ Amg c := by unfold Amg OUTmg mgTabBase; omega
  have hTB_A : TBYTESmg c ≤ Amg c := by unfold Amg OUTmg; omega
  have hSTR_A : opsLen * STRIDEmg c ≤ Amg c := by
    have := mgTabBase_le_OUT' c (Nat.le_of_lt hOps); unfold mgTabBase Amg at *; omega
  have hSTR_B : STRIDEmg c ≤ Amg c := by
    have := mgTabBase_le_OUT' c (t := 1) (by omega); unfold mgTabBase at this; unfold Amg; simp at this; omega
  have hCL_le : c.output.val * Mmg c + c.output.val < CELLSmg c := by
    have ho := c.output.isLt; unfold CELLSmg
    calc c.output.val * Mmg c + c.output.val < c.output.val * Mmg c + Mmg c := Nat.add_lt_add_left ho _
      _ = (c.output.val + 1) * Mmg c := by rw [Nat.succ_mul]
      _ ≤ Mmg c * Mmg c := Nat.mul_le_mul_right _ ho
  have hCellOff_le : mgCellOff c c.output.val c.output.val ≤ TBYTESmg c := by
    have := mgCellOff_lt_TBYTES' c c.output.isLt c.output.isLt; omega
  have hM_le : Mmg c ≤ B := by unfold Mmg; omega
  have hCL_A : CELLSmg c ≤ TBYTESmg c := by
    unfold TBYTESmg; exact Nat.le_mul_of_pos_right _ (by unfold Bmg; omega)
  have gM : MGG c rM = Mmg c := rfl
  have gOQ : MGG c rOQ = c.output.val := rfl
  have gB : MGG c cwB = Bc := rfl
  have gC : MGG c cwC = Cc := rfl
  have gTB : MGG c cwTBYTES = TBYTESmg c := rfl
  have gSTR : MGG c cwSTRIDE = STRIDEmg c := rfl
  have gW : MGG c rW = Wmg c := rfl
  have s1 := setE_to (w := w) B cwX1 (by decide)
    (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE)))
          (.mul (.add (.mul (.reg rOQ) (.reg rM)) (.reg rOQ)) (.reg cwB)))
    (by decide) ρ0 p hc0
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ0, setR_other, setR_same, gB, gSTR, gOQ, gM]
        have ho := c.output.isLt
        have htab_le : Bc + opsLen * STRIDEmg c ≤ sb := by
          dsimp only [sb]; unfold mgMidScr mgTabBase; omega
        have hco : (c.output.val * Mmg c + c.output.val) * Bc ≤ TBYTESmg c := hCellOff_le
        unfold Lmg at hOps; omega)
    (by simp (disch := decide) only [ρ0, setR_other]; exact MGG_hi' c cwX1 (by decide)) cell
    (by simp (disch := decide) only [Ex.eval, ρ0, setR_other, setR_same, gB, gSTR, gOQ, gM]
        dsimp only [cell]; unfold mgTabBase mgCellOff; rfl)
    (by simp [Ex.cc, Ex.dd])
  let ρ1 := setR ρ0 cwX1 cell
  have hc1 : Clean ρ1 := hc0.setR cwX1 (by decide) _
  have s2 := setE_to (w := w) B cwX2 (by decide)
    (.add (.add (.reg cwB) (.mul (.reg cwTB) (.reg cwSTRIDE))) (.reg cwTBYTES))
    (by decide) ρ1 p hc1
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, ρ0, setR_other, setR_same, gB, gSTR, gTB]
        have htab_le : Bc + opsLen * STRIDEmg c + TBYTESmg c = sb := rfl
        unfold Lmg at hOps; omega)
    (by simp (disch := decide) only [ρ1, ρ0, setR_other]; exact MGG_hi' c cwX2 (by decide)) sb
    (by simp (disch := decide) only [Ex.eval, ρ1, ρ0, setR_other, setR_same, gB, gSTR, gTB]; rfl)
    (by simp [Ex.cc, Ex.dd])
  let ρ2 := setR ρ1 cwX2 sb
  have hc2 : Clean ρ2 := hc1.setR cwX2 (by decide) _
  have s3 := setE_to (w := w) B cwX3 (by decide)
    (.add (.reg cwX2) (.mul (.const 4) (.reg cwB)))
    (by decide) ρ2 p hc2
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, ρ0, setR_other, setR_same, gB]; omega)
    (by simp (disch := decide) only [ρ2, ρ1, ρ0, setR_other]; exact MGG_hi' c cwX3 (by decide)) (sb + 4 * Bc)
    (by simp (disch := decide) only [Ex.eval, ρ2, ρ1, ρ0, setR_other, setR_same, gB])
    (by simp [Ex.cc, Ex.dd])
  let ρ3 := setR ρ2 cwX3 (sb + 4 * Bc)
  have hc3 : Clean ρ3 := hc2.setR cwX3 (by decide) _
  have s4 := cwEmitAddSub_spec (w := w) B cwX4 cwX1 cwX1 cwX2 cwX3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ3 p hc3
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other]; exact MGG_hi' c cwQ2 (by decide))
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other]; exact MGG_hi' c cwQ3 (by decide))
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other]; exact MGG_hi' c cwQ4 (by decide))
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other, MGG_hi' c cwX4 (by decide)]; omega)
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other, gB]; omega)
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, gB, gW]; omega)
  have s4' : Runs w (cwEmitAddSub cwX4 cwX1 cwX1 cwX2 cwX3) ρ3 p ρ3 p (cb B 65000 3)
      (E (Wmg c) (addSubG Bc false cell cell sb (sb + 4 * Bc))) := by
    refine s4.out ?_
    simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, gW, gB, MGG_hi' c cwX4 (by decide)]
    rfl
  have s5 := setE_to (w := w) B cwX5 (by decide)
    (.add (.reg cwX2) (.reg cwB)) (by decide) ρ3 p hc3
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, gB]; omega)
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other]; exact MGG_hi' c cwX5 (by decide)) (sb + Bc)
    (by simp (disch := decide) only [Ex.eval, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, gB])
    (by simp [Ex.cc, Ex.dd])
  let ρ5 := setR ρ3 cwX5 (sb + Bc)
  have hc5 : Clean ρ5 := hc3.setR cwX5 (by decide) _
  have s6a := clear_spec (w := w) cwX3 ρ5 p
  let ρ6a := setR ρ5 cwX3 0
  have hc6a : Clean ρ6a := hc5.setR cwX3 (by decide) _
  have s6b := setE_to (w := w) B cwX3 (by decide)
    (.add (.add (.reg cwX2) (.mul (.const 4) (.reg cwB))) (.reg cwC)) (by decide) ρ6a p hc6a
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, gB, gC]; omega)
    (by simp [ρ6a, setR_same]) (sb + 4 * Bc + Cc)
    (by simp (disch := decide) only [Ex.eval, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, gB, gC])
    (by simp [Ex.cc, Ex.dd])
  let ρ6 := setR ρ6a cwX3 (sb + 4 * Bc + Cc)
  have hc6 : Clean ρ6 := hc6a.setR cwX3 (by decide) _
  have s7 := cwEmitAddSub_spec (w := w) B cwX4 cwX2 cwX1 cwX5 cwX3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ6 p hc6
    (by simp (disch := decide) only [ρ6, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other]; exact MGG_hi' c cwQ2 (by decide))
    (by simp (disch := decide) only [ρ6, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other]; exact MGG_hi' c cwQ3 (by decide))
    (by simp (disch := decide) only [ρ6, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other]; exact MGG_hi' c cwQ4 (by decide))
    (by simp (disch := decide) only [ρ6, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other]; rw [MGG_hi' c cwX4 (by decide)]; omega)
    (by simp (disch := decide) only [ρ6, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other, gB]; omega)
    (by simp (disch := decide) only [ρ6, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, gB, gW]; omega)
  have s7' : Runs w (cwEmitAddSub cwX4 cwX2 cwX1 cwX5 cwX3) ρ6 p ρ6 p (cb B 65000 3)
      (E (Wmg c) (addSubG Bc false sb cell (sb + Bc) (sb + 4 * Bc + Cc))) := by
    refine s7.out ?_
    simp (disch := decide) only [ρ6, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, gW, gB, MGG_hi' c cwX4 (by decide)]
    rfl
  have s8a := clear_spec (w := w) cwX1 ρ6 p
  let ρ8a := setR ρ6 cwX1 0
  have hc8a : Clean ρ8a := hc6.setR cwX1 (by decide) _
  have s8b := setE_to (w := w) B cwX1 (by decide)
    (.add (.reg cwX2) (.mul (.const 2) (.reg cwB))) (by decide) ρ8a p hc8a
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ8a, ρ6, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, gB]; omega)
    (by simp [ρ8a, setR_same]) (sb + 2 * Bc)
    (by simp (disch := decide) only [Ex.eval, ρ8a, ρ6, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, gB])
    (by simp [Ex.cc, Ex.dd])
  let ρ8b := setR ρ8a cwX1 (sb + 2 * Bc)
  have hc8b : Clean ρ8b := hc8a.setR cwX1 (by decide) _
  have s8c := clear_spec (w := w) cwX3 ρ8b p
  let ρ8c := setR ρ8b cwX3 0
  have hc8c : Clean ρ8c := hc8b.setR cwX3 (by decide) _
  have s8d := setE_to (w := w) B cwX3 (by decide)
    (.add (.add (.reg cwX2) (.mul (.const 4) (.reg cwB))) (.mul (.const 2) (.reg cwC))) (by decide) ρ8c p hc8c
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ8c, ρ8b, ρ8a, ρ6, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, gB, gC]; omega)
    (by simp [ρ8c, setR_same]) (sb + 4 * Bc + 2 * Cc)
    (by simp (disch := decide) only [Ex.eval, ρ8c, ρ8b, ρ8a, ρ6, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, gB, gC])
    (by simp [Ex.cc, Ex.dd])
  let ρ8d := setR ρ8c cwX3 (sb + 4 * Bc + 2 * Cc)
  have s8e : Runs w (.inc cwX4) ρ8d p ρMid p 1 [] := by
    have h : Runs w (.inc cwX4) ρ8d p (setR ρ8d cwX4 (ρ8d cwX4 + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwX4 ρ8d p⟩
    have h0 : ρ8d cwX4 = 0 := by
      simp (disch := decide) only [ρ8d, ρ8c, ρ8b, ρ8a, ρ6, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other]; exact MGG_hi' c cwX4 (by decide)
    have hEq : setR ρ8d cwX4 1 = ρMid := by
      funext r
      by_cases e1 : r = cwX5; · subst e1; simp (disch := decide) only [ρ8d, ρ8c, ρ8b, ρ8a, ρ6, ρ6a, ρ5, ρMid, setR_other, setR_same]
      by_cases e2 : r = cwX4; · subst e2; simp (disch := decide) only [ρMid, setR_other, setR_same]
      by_cases e3 : r = cwX3; · subst e3; simp (disch := decide) only [ρ8d, ρMid, setR_other, setR_same]
      by_cases e4 : r = cwX2; · subst e4; simp (disch := decide) only [ρ8d, ρ8c, ρ8b, ρ8a, ρ6, ρ6a, ρ5, ρ3, ρ2, ρMid, setR_other, setR_same]
      by_cases e5 : r = cwX1; · subst e5; simp (disch := decide) only [ρ8d, ρ8c, ρ8b, ρMid, setR_other, setR_same]
      simp [ρ8d, ρ8c, ρ8b, ρ8a, ρ6, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, ρMid,
        setR_other _ _ e1, setR_other _ _ e2, setR_other _ _ e3, setR_other _ _ e4, setR_other _ _ e5]
    rw [h0, Nat.zero_add, hEq] at h; exact h
  have hAll := s1.seq (s2.seq (s3.seq (s4'.seq (s5.seq (s6a.seq (s6b.seq (s7'.seq
    (s8a.seq (s8b.seq (s8c.seq (s8d.seq s8e)))))))))))
  refine (hAll.mono ?_).out (by simp [E_append])
  have d1 := cb_d (B := B) (c := 1200) (d := 2) (d' := 3) (by decide)
  have hB3 : B + 1 ≤ (B + 1) ^ 3 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 3); simpa using this
  have hcl_le : ρ5 cwX3 ≤ B ∧ ρ6 cwX1 ≤ B ∧ ρ8b cwX3 ≤ B := by
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [ρ8b, ρ8a, ρ6, ρ6a, ρ5, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same] <;> omega
  unfold cb at d1 ⊢; omega

private theorem mgClear7_spec {n : Nat} (c : QuantumCircuit n) (ρ : Regs NR) (p B : Nat)
    (hOff : ∀ r, r ≠ cwX1 → r ≠ cwX2 → r ≠ cwX3 → r ≠ cwX4 → r ≠ cwX5 → r ≠ cwTB → r ≠ cwDW → ρ r = MGG c r)
    (hLe : ρ cwX1 ≤ B ∧ ρ cwX2 ≤ B ∧ ρ cwX3 ≤ B ∧ ρ cwX4 ≤ B ∧ ρ cwX5 ≤ B ∧ ρ cwTB ≤ B ∧ ρ cwDW ≤ B) :
    Runs (encodeQuantumCircuit c) mgClear7 ρ p (MGG c) p (7 * (10 * B + 10)) [] := by
  have c1 := clear_spec (w := encodeQuantumCircuit c) cwX1 ρ p
  let σ1 := setR ρ cwX1 0
  have c2 := clear_spec (w := encodeQuantumCircuit c) cwX2 σ1 p
  let σ2 := setR σ1 cwX2 0
  have c3 := clear_spec (w := encodeQuantumCircuit c) cwX3 σ2 p
  let σ3 := setR σ2 cwX3 0
  have c4 := clear_spec (w := encodeQuantumCircuit c) cwX4 σ3 p
  let σ4 := setR σ3 cwX4 0
  have c5 := clear_spec (w := encodeQuantumCircuit c) cwX5 σ4 p
  let σ5 := setR σ4 cwX5 0
  have c6 := clear_spec (w := encodeQuantumCircuit c) cwTB σ5 p
  let σ6 := setR σ5 cwTB 0
  have c7 := clear_spec (w := encodeQuantumCircuit c) cwDW σ6 p
  have hEq : setR σ6 cwDW 0 = MGG c := by
    funext r
    by_cases e1 : r = cwDW; · subst e1; simp [setR_same]; exact (MGG_hi' c cwDW (by decide)).symm
    by_cases e2 : r = cwTB; · subst e2; simp (disch := decide) only [σ6, setR_other, setR_same]; exact (MGG_hi' c cwTB (by decide)).symm
    by_cases e3 : r = cwX5; · subst e3; simp (disch := decide) only [σ6, σ5, setR_other, setR_same]; exact (MGG_hi' c cwX5 (by decide)).symm
    by_cases e4 : r = cwX4; · subst e4; simp (disch := decide) only [σ6, σ5, σ4, setR_other, setR_same]; exact (MGG_hi' c cwX4 (by decide)).symm
    by_cases e5 : r = cwX3; · subst e5; simp (disch := decide) only [σ6, σ5, σ4, σ3, setR_other, setR_same]; exact (MGG_hi' c cwX3 (by decide)).symm
    by_cases e6 : r = cwX2; · subst e6; simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, setR_other, setR_same]; exact (MGG_hi' c cwX2 (by decide)).symm
    by_cases e7 : r = cwX1; · subst e7; simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other, setR_same]; exact (MGG_hi' c cwX1 (by decide)).symm
    simp only [σ6, σ5, σ4, σ3, σ2, σ1,
      setR_other _ _ e1, setR_other _ _ e2, setR_other _ _ e3, setR_other _ _ e4,
      setR_other _ _ e5, setR_other _ _ e6, setR_other _ _ e7]
    exact hOff r e7 e6 e5 e4 e3 e2 e1
  rw [hEq] at c7
  have hAll := c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq c7)))))
  refine (hAll.mono ?_).out (by simp)
  have h2 : σ1 cwX2 = ρ cwX2 := setR_other _ _ (by decide)
  have h3 : σ2 cwX3 = ρ cwX3 := by simp (disch := decide) only [σ2, σ1, setR_other]
  have h4 : σ3 cwX4 = ρ cwX4 := by simp (disch := decide) only [σ3, σ2, σ1, setR_other]
  have h5 : σ4 cwX5 = ρ cwX5 := by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other]
  have h6 : σ5 cwTB = ρ cwTB := by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other]
  have h7 : σ6 cwDW = ρ cwDW := by simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other]
  omega

private theorem mgFinal23BodyB_spec {n : Nat} (c : QuantumCircuit n) (opsLen h4 B p : Nat)
    (hOps : opsLen < Lmg c) (hh4_le : h4 ≤ Lmg c)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let Bc := Bmg c
    let Cc := Cmg c
    let sb := mgMidScr c opsLen
    let ρMid := setR (setR (setR (setR (setR (setR (setR (MGG c) cwTB opsLen) cwDW h4)
      cwX1 (sb + 2 * Bc)) cwX2 sb) cwX3 (sb + 4 * Bc + 2 * Cc)) cwX4 1) cwX5 (sb + Bc)
    Runs (encodeQuantumCircuit c) mgFinal23BodyB ρMid p (MGG c) p (cb B 170000 3)
      (E (Wmg c) (addSubG Bc true 0 (sb + Bc) (sb + 2 * Bc) (sb + 4 * Bc + 2 * Cc) ++
                  notG (sb + 3 * Bc + 2 * h4) ++
                  addSubG Bc true (sb + 2 * Bc) (sb + 3 * Bc) (sb + 4 * Bc + 4 * Cc) (sb + 4 * Bc + 3 * Cc) ++
                  notG (OUTmg c) ++
                  copyG (sb + 4 * Bc + 4 * Cc + (Bc - 1)) (OUTmg c))) := by
  intro Bc Cc sb ρMid
  let w := encodeQuantumCircuit c
  have hc8 : Clean ρMid :=
    (((((((MGG_clean' c).setR cwTB (by decide) _).setR cwDW (by decide) _).setR cwX1 (by decide) _).setR cwX2 (by decide) _).setR cwX3 (by decide) _).setR cwX4 (by decide) _).setR cwX5 (by decide) _
  have hsb_OUT : sb + PSCRmg c ≤ OUTmg c := mgMidScr_pscr_le_OUT c hOps
  have hPSCR : PSCRmg c = 4 * Bc + 5 * Cc := rfl
  have hCc : Cc = 4 * Bc + 1 := rfl
  have hOUT_A : OUTmg c < Amg c := by unfold Amg; omega
  have hW_A : Wmg c = n + Amg c := rfl
  have h2h4 : 2 * h4 < Bc := by dsimp only [Bc]; unfold Bmg; omega
  have gB : MGG c cwB = Bc := rfl
  have gC : MGG c cwC = Cc := rfl
  have gOUT : MGG c cwOUT = OUTmg c := rfl
  have gW : MGG c rW = Wmg c := rfl
  have s9 := cwEmitAddSub_spec (w := w) B cwX4 cwQ1 cwX5 cwX1 cwX3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ρMid p hc8
    (by simp (disch := decide) only [ρMid, setR_other]; exact MGG_hi' c cwQ2 (by decide))
    (by simp (disch := decide) only [ρMid, setR_other]; exact MGG_hi' c cwQ3 (by decide))
    (by simp (disch := decide) only [ρMid, setR_other]; exact MGG_hi' c cwQ4 (by decide))
    (by simp (disch := decide) only [ρMid, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρMid, setR_other, gB]; omega)
    (by simp (disch := decide) only [ρMid, setR_other, setR_same, gB, gW, MGG_hi' c cwQ1 (by decide)]; omega)
  have s9' : Runs w (cwEmitAddSub cwX4 cwQ1 cwX5 cwX1 cwX3) ρMid p ρMid p (cb B 65000 3)
      (E (Wmg c) (addSubG Bc true 0 (sb + Bc) (sb + 2 * Bc) (sb + 4 * Bc + 2 * Cc))) := by
    refine s9.out ?_
    simp (disch := decide) only [ρMid, setR_other, setR_same, gW, gB, MGG_hi' c cwQ1 (by decide),
      ne_eq, Nat.one_ne_zero, not_false_eq_true, decide_true]
  have s10a := clear_spec (w := w) cwX5 ρMid p
  let ρ10a := setR ρMid cwX5 0
  have hc10a : Clean ρ10a := hc8.setR cwX5 (by decide) _
  have s10b := setE_to (w := w) B cwX5 (by decide)
    (.add (.reg cwX2) (.mul (.const 3) (.reg cwB))) (by decide) ρ10a p hc10a
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ10a, ρMid, setR_other, setR_same, gB]; omega)
    (by simp [ρ10a, setR_same]) (sb + 3 * Bc)
    (by simp (disch := decide) only [Ex.eval, ρ10a, ρMid, setR_other, setR_same, gB])
    (by simp [Ex.cc, Ex.dd])
  let ρ10 := setR ρ10a cwX5 (sb + 3 * Bc)
  have hc10 : Clean ρ10 := hc10a.setR cwX5 (by decide) _
  have s10c := notM_spec (w := w) B (.add (.reg cwX5) (.mul (.const 2) (.reg cwDW))) (by decide) ρ10 p hc10
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ10, ρ10a, ρMid, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [Ex.eval, ρ10, ρ10a, ρMid, setR_other, setR_same, gW]; omega)
  have s10c' : Runs w (notM (.add (.reg cwX5) (.mul (.const 2) (.reg cwDW)))) ρ10 p ρ10 p (cb B 3000 2)
      (E (Wmg c) (notG (sb + 3 * Bc + 2 * h4))) := by
    refine s10c.out ?_
    simp (disch := decide) only [Ex.eval, ρ10, ρ10a, ρMid, setR_other, setR_same, gW]
  have s11a := clear_spec (w := w) cwX3 ρ10 p
  let ρ11a := setR ρ10 cwX3 0
  have hc11a : Clean ρ11a := hc10.setR cwX3 (by decide) _
  have s11b := setE_to (w := w) B cwX3 (by decide)
    (.add (.add (.reg cwX2) (.mul (.const 4) (.reg cwB))) (.mul (.const 3) (.reg cwC))) (by decide) ρ11a p hc11a
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ11a, ρ10, ρ10a, ρMid, setR_other, setR_same, gB, gC]; omega)
    (by simp [ρ11a, setR_same]) (sb + 4 * Bc + 3 * Cc)
    (by simp (disch := decide) only [Ex.eval, ρ11a, ρ10, ρ10a, ρMid, setR_other, setR_same, gB, gC])
    (by simp [Ex.cc, Ex.dd])
  let ρ11b := setR ρ11a cwX3 (sb + 4 * Bc + 3 * Cc)
  have hc11b : Clean ρ11b := hc11a.setR cwX3 (by decide) _
  have s11c := clear_spec (w := w) cwX2 ρ11b p
  let ρ11c := setR ρ11b cwX2 0
  have hc11c : Clean ρ11c := hc11b.setR cwX2 (by decide) _
  have s11d := setE_to (w := w) B cwX2 (by decide)
    (.add (.reg cwX3) (.reg cwC)) (by decide) ρ11c p hc11c
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, setR_same, gC]; omega)
    (by simp [ρ11c, setR_same]) (sb + 4 * Bc + 4 * Cc)
    (by simp (disch := decide) only [Ex.eval, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, setR_same, gC]; omega)
    (by simp [Ex.cc, Ex.dd])
  let ρ11 := setR ρ11c cwX2 (sb + 4 * Bc + 4 * Cc)
  have hc11 : Clean ρ11 := hc11c.setR cwX2 (by decide) _
  have s12 := cwEmitAddSub_spec (w := w) B cwX4 cwX1 cwX5 cwX2 cwX3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ11 p hc11
    (by simp (disch := decide) only [ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other]; exact MGG_hi' c cwQ2 (by decide))
    (by simp (disch := decide) only [ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other]; exact MGG_hi' c cwQ3 (by decide))
    (by simp (disch := decide) only [ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other]; exact MGG_hi' c cwQ4 (by decide))
    (by simp (disch := decide) only [ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, gB]; omega)
    (by simp (disch := decide) only [ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, setR_same, gB, gW]; omega)
  have s12' : Runs w (cwEmitAddSub cwX4 cwX1 cwX5 cwX2 cwX3) ρ11 p ρ11 p (cb B 65000 3)
      (E (Wmg c) (addSubG Bc true (sb + 2 * Bc) (sb + 3 * Bc) (sb + 4 * Bc + 4 * Cc) (sb + 4 * Bc + 3 * Cc))) := by
    refine s12.out ?_
    simp (disch := decide) only [ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, setR_same, gW, gB,
      ne_eq, Nat.one_ne_zero, not_false_eq_true, decide_true]
  have s13a := notM_spec (w := w) B (.reg cwOUT) (by decide) ρ11 p hc11
    (by simp (disch := decide) only [Ex.AllLe, ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, gOUT]; omega)
    (by simp (disch := decide) only [Ex.eval, ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, gOUT, gW]; omega)
  have s13a' : Runs w (notM (.reg cwOUT)) ρ11 p ρ11 p (cb B 3000 2) (E (Wmg c) (notG (OUTmg c))) := by
    refine s13a.out ?_
    simp (disch := decide) only [Ex.eval, ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, gOUT, gW]
  have s13b := copyM_spec (w := w) B (.add (.reg cwX2) (.sub (.reg cwB) (.const 1))) (.reg cwOUT)
    (by decide) (by decide) ρ11 p hc11
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, setR_same, gB]; omega)
    (by simp (disch := decide) only [Ex.AllLe, ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, gOUT]; omega)
    (by simp (disch := decide) only [Ex.eval, ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, setR_same, gB, gOUT, gW]; omega)
  have s13b' : Runs w (copyM (.add (.reg cwX2) (.sub (.reg cwB) (.const 1))) (.reg cwOUT)) ρ11 p ρ11 p (cb B 6000 2)
      (E (Wmg c) (copyG (sb + 4 * Bc + 4 * Cc + (Bc - 1)) (OUTmg c))) := by
    refine s13b.out ?_
    simp (disch := decide) only [Ex.eval, ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, setR_same, gB, gOUT, gW]
  have hClr := mgClear7_spec c ρ11 p B
    (fun r e1 e2 e3 e4 e5 e6 e7 => by
      simp only [ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid,
        setR_other _ _ e1, setR_other _ _ e2, setR_other _ _ e3, setR_other _ _ e4,
        setR_other _ _ e5, setR_other _ _ e6, setR_other _ _ e7])
    (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [ρ11, ρ11c, ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, setR_same] <;>
      (try unfold Lmg at hOps hh4_le) <;> omega)
  have hAll := s9'.seq (s10a.seq (s10b.seq (s10c'.seq (s11a.seq (s11b.seq (s11c.seq (s11d.seq
    (s12'.seq (s13a'.seq (s13b'.seq hClr))))))))))
  refine (hAll.mono ?_).out (by simp [E_append, List.append_assoc])
  have d1 := cb_d (B := B) (c := 1200) (d := 2) (d' := 3) (by decide)
  have d2 := cb_d (B := B) (c := 3000) (d := 2) (d' := 3) (by decide)
  have d3 := cb_d (B := B) (c := 6000) (d := 2) (d' := 3) (by decide)
  have hB3 : B + 1 ≤ (B + 1) ^ 3 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 3); simpa using this
  have hcl_le : ρMid cwX5 ≤ B ∧ ρ10 cwX3 ≤ B ∧ ρ11b cwX2 ≤ B := by
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [ρ11b, ρ11a, ρ10, ρ10a, ρMid, setR_other, setR_same] <;> omega
  unfold cb at d1 d2 d3 ⊢; omega

private theorem mgFinal23Body_spec {n : Nat} (c : QuantumCircuit n) (opsLen h4 B p : Nat)
    (hOps : opsLen < Lmg c) (hh4_pos : 0 < h4) (hh4_le : h4 ≤ Lmg c)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) mgFinal23Body
      (setR (setR (MGG c) cwTB opsLen) cwDW h4) p (MGG c) p (cb B 350000 3)
      (E (Wmg c) (mgFinal23NG c opsLen h4)) := by
  have sA := mgFinal23BodyA_spec c opsLen h4 B p hOps hh4_le hB
  have sB := mgFinal23BodyB_spec c opsLen h4 B p hOps hh4_le hB
  have hcond : ¬(h4 = 0 ∨ Lmg c ≤ opsLen) := by omega
  refine ((sA.seq sB).mono (by unfold cb; omega)).out ?_
  unfold mgFinal23NG
  simp only [hcond, ↓reduceIte, E_append, List.append_assoc]
  have h2C : mgMidScr c opsLen + 4 * Bmg c + Cmg c + Cmg c = mgMidScr c opsLen + 4 * Bmg c + 2 * Cmg c := by omega
  have h3C : mgMidScr c opsLen + 4 * Bmg c + Cmg c + Cmg c + Cmg c = mgMidScr c opsLen + 4 * Bmg c + 3 * Cmg c := by omega
  have h4C : mgMidScr c opsLen + 4 * Bmg c + Cmg c + Cmg c + Cmg c + Cmg c = mgMidScr c opsLen + 4 * Bmg c + 4 * Cmg c := by omega
  rw [h4C, h3C, h2C]

private theorem mgFinal23Stage_spec {n : Nat} (c : QuantumCircuit n) (opsLen h4 B p : Nat)
    (hOps : opsLen ≤ Lmg c) (hh4_le : h4 ≤ Lmg c)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) mgFinal23Stage
      (setR (setR (MGG c) cwTB opsLen) cwDW h4) p (MGG c) p (cb B 360000 3)
      (E (Wmg c) (mgFinal23NG c opsLen h4)) := by
  let w := encodeQuantumCircuit c
  let ρ0 := setR (setR (MGG c) cwTB opsLen) cwDW h4
  have hc0 : Clean ρ0 := ((MGG_clean' c).setR cwTB (by decide) _).setR cwDW (by decide) _
  have hclDW : Runs w (clear cwDW) ρ0 p (setR (MGG c) cwTB opsLen) p (6 * h4 + 2) [] := by
    have h := clear_spec (w := w) cwDW ρ0 p
    have hEq : setR ρ0 cwDW 0 = setR (MGG c) cwTB opsLen := by
      dsimp only [ρ0]; simp only [setR_setR]
      exact setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other]; exact MGG_hi' c cwDW (by decide))
    have hval : ρ0 cwDW = h4 := by simp [ρ0, setR_same]
    rwa [hEq, hval] at h
  have hFallback : ∀ (hcnd : h4 = 0 ∨ Lmg c ≤ opsLen),
      Runs w (.seq (clear cwDW) mgFinalStage) ρ0 p (MGG c) p (cb B 10000 3)
        (E (Wmg c) (mgFinal23NG c opsLen h4)) := by
    intro hcnd
    have hfin := mgFinalStage_spec c opsLen B p hOps hB
    refine ((hclDW.seq hfin).mono ?_).out ?_
    · have d1 := cb_d (B := B) (c := 8000) (d := 2) (d' := 3) (by decide)
      have hB3 : B + 1 ≤ (B + 1) ^ 3 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 3); simpa using this
      unfold Lmg at hh4_le; unfold cb at d1 ⊢; omega
    · unfold mgFinal23NG; simp [hcnd]
  have hif1 := ifE_spec (w := w) B (.reg cwDW) (.seq (clear cwDW) mgFinalStage)
    (ifE (.sub (.reg cwL) (.reg cwTB)) (.seq (clear cwDW) mgFinalStage) mgFinal23Body)
    ρ0 (MGG c) p p (cb B 355000 3) (E (Wmg c) (mgFinal23NG c opsLen h4))
    (hc0 rCF (by decide)) hc0.tz (by decide) (by decide)
    (by simp [Ex.AllLe, ρ0, setR_same]; unfold Lmg at hh4_le; omega)
    (fun hz => by
      simp only [Ex.eval, ρ0, setR_same] at hz
      exact (hFallback (Or.inl hz)).mono (cb_c (by decide)))
    (fun hnz => by
      simp only [Ex.eval, ρ0, setR_same] at hnz
      have hh4_pos : 0 < h4 := Nat.pos_of_ne_zero hnz
      have gL : MGG c cwL = Lmg c := rfl
      have hif2 := ifE_spec (w := w) B (.sub (.reg cwL) (.reg cwTB))
        (.seq (clear cwDW) mgFinalStage) mgFinal23Body
        ρ0 (MGG c) p p (cb B 350000 3) (E (Wmg c) (mgFinal23NG c opsLen h4))
        (hc0 rCF (by decide)) hc0.tz (by decide) (by decide)
        (by simp (disch := decide) only [Ex.AllLe, ρ0, setR_other, setR_same, gL]; unfold Lmg at hOps ⊢; omega)
        (fun hz2 => by
          simp (disch := decide) only [Ex.eval, ρ0, setR_other, setR_same, gL] at hz2
          exact (hFallback (Or.inr (by omega))).mono (cb_c (by decide)))
        (fun hnz2 => by
          simp (disch := decide) only [Ex.eval, ρ0, setR_other, setR_same, gL] at hnz2
          exact mgFinal23Body_spec c opsLen h4 B p (by omega) hh4_pos hh4_le hB)
      refine hif2.mono ?_
      have hcc_eq : cb B ((Ex.reg cwL).sub (.reg cwTB)).cc ((Ex.reg cwL).sub (.reg cwTB)).dd =
          cb B ((Ex.reg cwL).sub (.reg cwTB)).cc 1 := rfl
      have hcc : cb B ((Ex.reg cwL).sub (.reg cwTB)).cc ((Ex.reg cwL).sub (.reg cwTB)).dd ≤ cb B 4000 3 := by
        rw [hcc_eq]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have hB3 : B + 1 ≤ (B + 1) ^ 3 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 3); simpa using this
      unfold cb at hcc ⊢; omega)
  refine hif1.mono ?_
  have hcc_eq : cb B (Ex.reg cwDW).cc (Ex.reg cwDW).dd = cb B (Ex.reg cwDW).cc 1 := rfl
  have hcc : cb B (Ex.reg cwDW).cc (Ex.reg cwDW).dd ≤ cb B 4000 3 := by
    rw [hcc_eq]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hB3 : B + 1 ≤ (B + 1) ^ 3 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 3); simpa using this
  unfold cb at hcc ⊢; omega

/-- Full P-uniform register-machine emitter for compileMatchgate23. -/
def mgEmitter23 : Stmt NR :=
  .seq .rewind (.seq mgSetup (.seq mgHeader (.seq mgInitStage
    (.seq mgAllOps (.seq mgCountH4 mgFinal23Stage)))))

theorem mgEmitter23_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + c.ancillas + Amg c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w mgEmitter23 (init0 n) w.length (MGG c) w.length (cb B 1500000 6)
      (encodeClassicalCircuit (compileMatchgate23 c)) := by
  intro w
  have s0 := Runs.rewind (w := w) (init0 n) w.length
  have s1 := mgSetup_spec c B hB
  have s2 := mgHeader_spec c B w.length hB
  have s3 := mgInitStage_spec c B w.length hB
  have s4 := mgAllOps_spec c B w.length (Nat.le_refl _) hB
  have s5 := mgCountH4_spec c (parseMatchgate c.gates).length B w.length (Nat.le_refl _) hB
  have hh4_le : toffoliCount c.gates / 23 ≤ Lmg c := by
    have htf : ∀ gs : List (QGate (n + c.ancillas)), toffoliCount gs ≤ gs.length := by
      intro gs; induction gs with
      | nil => simp [toffoliCount]
      | cons g r ih => cases g <;> simp [toffoliCount] <;> omega
    have := htf c.gates; unfold Lmg; omega
  have s6 := mgFinal23Stage_spec c (parseMatchgate c.gates).length (toffoliCount c.gates / 23) B w.length
    (parseMatchgate_length_le c.gates) hh4_le hB
  refine ((s0.seq (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq s6)))))).mono ?_).out ?_
  · have hwB : w.length ≤ B := by dsimp only [w]; omega
    have hB6 : B + 1 ≤ (B + 1) ^ 6 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 6); simpa using this
    have a1 := cb_d (B := B) (c := 12000) (d := 3) (d' := 6) (by decide)
    have a2 := cb_d (B := B) (c := 4000) (d := 2) (d' := 6) (by decide)
    have a3 := cb_d (B := B) (c := 50000) (d := 5) (d' := 6) (by decide)
    have a5 := cb_d (B := B) (c := 10000) (d := 3) (d' := 6) (by decide)
    have a6 := cb_d (B := B) (c := 360000) (d := 3) (d' := 6) (by decide)
    unfold cb at *; omega
  · show [] ++ ([] ++ (encodeHeader (Amg c) (OUTmg c) ++ (E (Wmg c) (mgInitStageNG c) ++
        (E (Wmg c) (mgAllOpsNG c 0 (parseMatchgate c.gates)) ++
        ([] ++ E (Wmg c) (mgFinal23NG c (parseMatchgate c.gates).length (toffoliCount c.gates / 23))))))) =
        encodeHeader (Amg c) (OUTmg c) ++ E (Wmg c) (compileMatchgate23NG c)
    simp only [compileMatchgate23NG, E_append, List.nil_append, List.append_assoc]; rfl

/-- P-uniformity of compileMatchgate23 on every polynomial-size quantum circuit family. -/
theorem compileMatchgate23_pUniform (f : QuantumFamily) (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformClassical (fun n => compileMatchgate23 (f n)) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hA : PolyBounded (fun n => Amg (f n)) :=
    (compileMatchgate_size_poly f hAnc hGates).1
  let Bf : Nat → Nat := fun n => 100 * (n + (f n).ancillas + Amg (f n) + (f n).gates.length + Lb n + 100)
  have hBf1 : PolyBounded (fun n => Bf n + 1) :=
    PolyBounded.add
      (PolyBounded.scale 100 (PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.add
        (PolyBounded.add hn hAnc) hA) hGates) hLb) (PolyBounded.const 100)))
      (PolyBounded.const 1)
  have hcost : PolyBounded (fun n => cb (Bf n) 1500000 6) :=
    PolyBounded.mono (fun n => Nat.le_refl _) (PolyBounded.scale 1500000 (poly_pow6 hBf1))
  unfold PUniformClassical
  refine polyTime_compose hU mgEmitter23
    (fun n => encodeClassicalCircuit (compileMatchgate23 (f n))) _ hcost ?_
  intro n
  obtain ⟨cost, hle, hexec⟩ :=
    mgEmitter23_spec (f n) (Bf n) (by have := hlen n; dsimp only [Bf]; omega)
  exact ⟨MGG (f n), _, cost, hle, hexec⟩

/-- PROVED (zero-promise, full Matchgate pillar INCLUDING mgHouse4):
    Every GenFam accepted by decideMatchgate has its intrinsic inducedLang in UniformP,
    with NO IsBoundedError or DecidesQuantum hypothesis. -/
theorem matchgate_inducedLang_in_uniformP (d : GenFam)
    (hYes : decideMatchgate d = true) :
    UniformP d.inducedLang := by
  have hMG := decideMatchgate_sound d hYes
  have hU := GenFam.eval_pUniform d
  have hAnc := GenFam.eval_ancillas_poly d
  have hGates := GenFam.eval_gates_poly d
  have hSize := compileMatchgate23_size_poly d.eval hAnc hGates
  refine ⟨fun n => compileMatchgate23 (d.eval n),
    compileMatchgate23_pUniform d.eval hU hAnc hGates,
    hSize.1, hSize.2, ?_⟩
  intro x
  obtain ⟨ops, hgates, hinv⟩ := hMG x.length
  change d.inducedLang x ↔
    evalClassical (compileMatchgate23 (d.eval x.length)) (Bits.ofList x) = true
  rw [compileMatchgate23_correct (d.eval x.length) ops hgates (Bits.ofList x)]
  exact (matchgateSimAccept23_iff_accepts (d.eval x.length) ops hgates hinv (Bits.ofList x)).symm

/-- PROVED, two-sided on the FULL Matchgate fragment (including mgHouse4):
    On families accepted by decideMatchgate,
    decideMatchgate d = true <-> UniformP d.inducedLang. -/
theorem matchgate_decides_uniformP_both_ways (d : GenFam)
    (hd : decideMatchgate d = true) :
    decideMatchgate d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => matchgate_inducedLang_in_uniformP d hd, fun _ => hd⟩

/-! ============================================================================
    PART 3: FULL 4-PILLAR UNION CDP & WORKED DEMOS
    ============================================================================ -/

/-- Decidable syntactic union of ALL FOUR complete-on-fragment zero-promise pillar CDPs:
    Cutwidth ∪ SymSubspace ∪ Matchgate (full, with house4) ∪ StabRank (full). -/
def decideFullPillarCDP (d : GenFam) : Bool :=
  decideCutwidth d || decideSymSubspace d || decideMatchgate d || decideStabRank d

/-- PROVED (zero-promise, all 4 pillars):
    Every GenFam accepted by decideFullPillarCDP has UniformP d.inducedLang. -/
theorem fullPillarCDP_inducedLang_in_uniformP (d : GenFam)
    (hYes : decideFullPillarCDP d = true) :
    UniformP d.inducedLang := by
  unfold decideFullPillarCDP at hYes
  simp only [Bool.or_eq_true] at hYes
  rcases hYes with ((h1 | h2) | h3) | h4
  · exact cutwidth_inducedLang_in_uniformP d h1
  · exact symSubspace_inducedLang_in_uniformP d h2
  · exact matchgate_inducedLang_in_uniformP d h3
  · exact stabRank_inducedLang_in_uniformP d h4

/-- PROVED, two-sided on the full 4-pillar union fragment:
    On families accepted by decideFullPillarCDP,
    decideFullPillarCDP d = true <-> UniformP d.inducedLang. -/
theorem fullPillarCDP_decides_uniformP_both_ways (d : GenFam)
    (hd : decideFullPillarCDP d = true) :
    decideFullPillarCDP d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => fullPillarCDP_inducedLang_in_uniformP d hd, fun _ => hd⟩

/-! ### Worked Demos -/

/-- Non-Clifford house4-containing Matchgate demo (5 ancillas, mgHouse4 on wires 1..4
    preserving wire 0, plus mgGHH). Escapes decideMatchgateNoHouse4! -/
def mgHouse4Demo : GenFam where
  ancSpec := { coeff := 0, degree := 0, minConst := 5 }
  outputExpr := .const 1
  globalWires := [1, 2, 3, 4]
  blocks :=
    [ .matchgateLoop
        { coeff := 0, degree := 0, minConst := 1 }
        [ .mgHouse4 (.const 1)
        , .mgGHH (.const 1)
        ]
    ]

theorem demo_threshold_mgHouse4_usesHouse4 : usesHouse4 mgHouse4Demo = true := rfl
theorem demo_threshold_mgHouse4_escapes_noHouse4 : decideMatchgateNoHouse4 mgHouse4Demo = false := rfl
theorem demo_threshold_mgHouse4_matchgate : decideMatchgate mgHouse4Demo = true := rfl
theorem demo_threshold_mgHouse4_union : decideFullPillarCDP mgHouse4Demo = true := rfl

/-- Zero-promise UniformP certificate for the house4-containing mgHouse4Demo. -/
theorem mgHouse4Demo_inducedLang_in_uniformP : UniformP mgHouse4Demo.inducedLang :=
  matchgate_inducedLang_in_uniformP mgHouse4Demo demo_threshold_mgHouse4_matchgate

/-- Zero-promise UniformP certificate for stabRankDemo (no IsBoundedError needed). -/
theorem demo_threshold_stabRank : decideStabRank stabRankDemo = true := rfl
theorem demo_threshold_stabRank_union : decideFullPillarCDP stabRankDemo = true := rfl
theorem stabRankDemo_inducedLang_in_uniformP : UniformP stabRankDemo.inducedLang :=
  stabRank_inducedLang_in_uniformP stabRankDemo demo_threshold_stabRank

#print axioms stabSplitSimAccept23_iff_accepts
#print axioms compileStabSplit23_eval
#print axioms compileStabSplit23_pUniform
#print axioms stabRank_inducedLang_in_uniformP
#print axioms stabRank_decides_uniformP_both_ways
#print axioms matchgateSimAccept23_iff_accepts
#print axioms compileMatchgate23_correct
#print axioms compileMatchgate23_pUniform
#print axioms matchgate_inducedLang_in_uniformP
#print axioms matchgate_decides_uniformP_both_ways
#print axioms fullPillarCDP_inducedLang_in_uniformP
#print axioms fullPillarCDP_decides_uniformP_both_ways
#print axioms mgHouse4Demo_inducedLang_in_uniformP
#print axioms stabRankDemo_inducedLang_in_uniformP

end FalsifierDSL
end PvsBQP
