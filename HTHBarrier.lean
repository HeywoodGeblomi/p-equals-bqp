import UnifiedFrontier

/-!
# H–Toffoli–H Residual Impossibility & Oracle-Relativization Barrier (`HTHBarrier`)

This module upgrades the open-frontier remark on interleaved Hadamard–Toffoli–Hadamard
interference into a four-part machine-checked impossibility barrier:

- **Part A (`normalizeConeTableau` Exact Fixed-Point & Non-Collapse Barrier):**
  Constructs an explicit polynomial-size interleaved H–Toffoli–H circuit family
  `hthResidualFamily` and proves it is an **exact fixed point** of every normalization pass
  (`tableauElim`, `propZX`, `cancelCommutingAll`, `reduceH`, `pruneBackwardCone`) and
  therefore of the full composed normalizer `normalizeConeTableau`. Consequently,
  `normalizeConeTableau` leaves `2 * (n - 2)` Toffoli gates, `n - 2` Hadamard gates,
  `2 * n - 5` post-Hadamard Toffoli gates, and `2 * (n - 2)` H–Toffoli alternations
  completely uncollapsed.
- **Part B (Simultaneous 7-Pillar Parameter-Growth Impossibility):**
  Proves that `hthResidualFamily` simultaneously escapes **all seven** formalized
  classical-simulation pillars (`LogStabSplit`, `LogCutwidth`, `IsMatchgateFamily`,
  `IsSymSubspaceFamily`, `LogHeisenbergSplit`, `IsExcitationFamily`, `LogTreewidth`) as
  well as `SplitLogToffoli` and `LogHadamard`, both before and after `normalizeConeTableau`,
  with explicit linear lower bounds (`treewidth ≥ n`, `cutwidth ≥ n`,
  `heisenbergActiveSplits ≥ n - 2`). For `n ≥ 4` the family itself uses
  `2 * (n - 2)` Toffoli gates and `n - 2` Hadamard gates, which is `Θ(n)`
  and therefore super-logarithmic: these counts escape every `O(log n)` bound
  and every `O(1)` bound.
- **Part C (Formal Oracle-Relativization Barrier in Exact Dyadic Semantics):**
  Proves exact phase kickback and the exact `H^⊗n · O_f · H^⊗n` Walsh–Hadamard transform
  in `PvsBQP.QState`, yielding two machine-checked relativized query barriers:
  1. **Deutsch–Jozsa:** 1 quantum `H–Oracle–H` query decides constant vs. balanced oracles
     with exact probability 1 / 0, whereas any deterministic classical query algorithm
     (`QueryTree`) of depth `≤ 2^(n - 1)` must fail to distinguish some constant and
     balanced oracle pair.
  2. **Bernstein–Vazirani:** 1 quantum `H–Oracle–H` query recovers any secret `s : Bits n`
     with exact probability 1, whereas any deterministic classical query algorithm of depth
     `< n` must fail on some secret `s`.
- **Part D (`hth_residual_barrier` Master Theorem):**
  Bundles Parts A, B, and C into a single top-level machine-checked barrier theorem.
-/

namespace PvsBQP
namespace HTHBarrier

open PvsBQP
open PvsBQP.UnifiedFrontier
open PvsBQP.StabRankCore PvsBQP.StabRankUniform
open PvsBQP.CutwidthCore PvsBQP.CutwidthUniform
open PvsBQP.MatchgateCore PvsBQP.MatchgateUniform
open PvsBQP.SymSubspaceCore PvsBQP.SymSubspaceUniform
open PvsBQP.HeisenbergCore PvsBQP.HeisenbergUniform
open PvsBQP.ExcitationCore PvsBQP.ExcitationUniform
open PvsBQP.TreewidthCore PvsBQP.TreewidthUniform
open PvsBQP.TableauToffoliCore PvsBQP.PropZXCore PvsBQP.CascadeCore
open PvsBQP.CommuteCancelCore PvsBQP.SparseHadamardAttack
open PvsBQP.InterferenceAttack PvsBQP.FinalInterferenceAttack
open PvsBQP.CliffordUniform

/-! ## Part A: Interleaved H–Toffoli–H Residual Family & `normalizeConeTableau` Fixed Point -/

/-- Sliding-window Toffoli gate on wires `(i, i + 1, i + 2)` in an `n`-qubit circuit. -/
def hthTof (n i : Nat) (hi : i + 2 < n) : QGate (n + 0) :=
  .toffoli ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])

/-- Hadamard gate on wire `i + 2` interleaved after `hthTof n i`. -/
def hthH (n i : Nat) (hi : i + 2 < n) : QGate (n + 0) :=
  .h ⟨i + 2, by omega⟩

/-- Sweep 1: interleaved `Toffoli(i, i+1, i+2), H(i+2)` for `i = start, ..., start + fuel - 1`. -/
def hthSweep1 (n : Nat) : (start fuel : Nat) → (start + fuel + 1 < n) → List (QGate (n + 0))
  | _, 0, _ => []
  | s, f + 1, h =>
    hthTof n s (by omega) :: hthH n s (by omega) :: hthSweep1 n (s + 1) f (by omega)

/-- Sweep 2: second Toffoli ladder `Toffoli(i, i+1, i+2)` for `i = start, ..., start + fuel - 1`. -/
def hthSweep2 (n : Nat) : (start fuel : Nat) → (start + fuel + 1 < n) → List (QGate (n + 0))
  | _, 0, _ => []
  | s, f + 1, h =>
    hthTof n s (by omega) :: hthSweep2 n (s + 1) f (by omega)

/-- Full two-sweep interleaved H–Toffoli–H gate list on `n ≥ 4` wires. -/
def hthGates (n : Nat) (hn : 4 ≤ n) : List (QGate (n + 0)) :=
  hthSweep1 n 0 (n - 2) (by omega) ++ hthSweep2 n 0 (n - 2) (by omega)

/-- Main circuit for `n ≥ 4`: zero ancillas, two-sweep interleaved H–Toffoli–H gates. -/
def hthResidualCirc (n : Nat) (hn : 4 ≤ n) : QuantumCircuit n where
  ancillas := 0
  gates := hthGates n hn
  output := ⟨n - 1, by omega⟩

/-- Trivial empty-gate circuit for `n < 4`. -/
def hthTrivialCirc (n : Nat) : QuantumCircuit n where
  ancillas := 1
  gates := []
  output := ⟨0, by omega⟩

/-- Explicit polynomial-size interleaved H–Toffoli–H residual circuit family. -/
def hthResidualFamily (n : Nat) : QuantumCircuit n :=
  if hn : 4 ≤ n then hthResidualCirc n hn else hthTrivialCirc n

private theorem hthResidualFamily_of_ge {n : Nat} (hn : 4 ≤ n) :
    hthResidualFamily n = hthResidualCirc n hn := by
  simp only [hthResidualFamily, hn, ↓reduceDIte]

private theorem hthResidualFamily_of_lt {n : Nat} (hn : ¬ 4 ≤ n) :
    hthResidualFamily n = hthTrivialCirc n := by
  simp only [hthResidualFamily, hn, ↓reduceDIte]

/-- Number of adjacent `Toffoli ↔ H` alternations in a gate list. -/
def hthAlternationCount {m : Nat} : List (QGate m) → Nat
  | [] => 0
  | [_] => 0
  | .toffoli _ _ _ _ _ :: .h w :: rest => 1 + hthAlternationCount (.h w :: rest)
  | .h _ :: .toffoli a b t ha hb :: rest => 1 + hthAlternationCount (.toffoli a b t ha hb :: rest)
  | _ :: g2 :: rest => hthAlternationCount (g2 :: rest)

/-! ### Basic Gate-Count & Size Properties -/

private theorem hthSweep1_length (n s f : Nat) (h : s + f + 1 < n) :
    (hthSweep1 n s f h).length = 2 * f := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    simp only [hthSweep1, List.length_cons, ih (s + 1) (by omega)]
    omega

private theorem hthSweep2_length (n s f : Nat) (h : s + f + 1 < n) :
    (hthSweep2 n s f h).length = f := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    simp only [hthSweep2, List.length_cons, ih (s + 1) (by omega)]

private theorem hthSweep1_toffoliCount (n s f : Nat) (h : s + f + 1 < n) :
    toffoliCount (hthSweep1 n s f h) = f := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    simp only [hthSweep1, hthTof, hthH, toffoliCount, ih (s + 1) (by omega)]

private theorem hthSweep2_toffoliCount (n s f : Nat) (h : s + f + 1 < n) :
    toffoliCount (hthSweep2 n s f h) = f := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    simp only [hthSweep2, hthTof, toffoliCount, ih (s + 1) (by omega)]

private theorem hthSweep1_hCount (n s f : Nat) (h : s + f + 1 < n) :
    hCount (hthSweep1 n s f h) = f := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    simp only [hthSweep1, hthTof, hthH, hCount, ih (s + 1) (by omega)]

private theorem hthSweep2_hCount (n s f : Nat) (h : s + f + 1 < n) :
    hCount (hthSweep2 n s f h) = 0 := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    simp only [hthSweep2, hthTof, hCount, ih (s + 1) (by omega)]

theorem hthResidualFamily_gates_length {n : Nat} (hn : 4 ≤ n) :
    (hthResidualFamily n).gates.length = 3 * (n - 2) := by
  rw [hthResidualFamily_of_ge hn]
  simp only [hthResidualCirc, hthGates, List.length_append, hthSweep1_length, hthSweep2_length]
  omega

theorem hthResidualFamily_toffoliCount {n : Nat} (hn : 4 ≤ n) :
    toffoliCount (hthResidualFamily n).gates = 2 * (n - 2) := by
  rw [hthResidualFamily_of_ge hn]
  simp only [hthResidualCirc, hthGates, TableauToffoliCore.toffoliCount_append,
    hthSweep1_toffoliCount, hthSweep2_toffoliCount]
  omega

theorem hthResidualFamily_hCount {n : Nat} (hn : 4 ≤ n) :
    hCount (hthResidualFamily n).gates = n - 2 := by
  rw [hthResidualFamily_of_ge hn]
  simp only [hthResidualCirc, hthGates, hCount_append, hthSweep1_hCount, hthSweep2_hCount]
  omega

private theorem hthAlternationCount_sweep1_append (n s f : Nat) (h : s + f + 1 < n)
    (a b t : Fin (n + 0)) (ha : a ≠ t) (hb : b ≠ t) (tail : List (QGate (n + 0))) :
    hthAlternationCount (hthSweep1 n s f h ++ (.toffoli a b t ha hb :: tail)) =
      2 * f + hthAlternationCount (.toffoli a b t ha hb :: tail) := by
  induction f generalizing s with
  | zero => simp [hthSweep1]
  | succ f ih =>
    cases f with
    | zero =>
      simp only [hthSweep1, List.cons_append, List.nil_append, hthTof, hthH,
        hthAlternationCount]
      omega
    | succ f' =>
      have h1 := ih (s + 1) (by omega)
      simp only [hthSweep1, List.cons_append, hthTof, hthH, hthAlternationCount] at h1 ⊢
      omega

theorem hthResidualFamily_alternationCount_ge {n : Nat} (hn : 4 ≤ n) :
    2 * (n - 2) ≤ hthAlternationCount (hthResidualFamily n).gates := by
  rw [hthResidualFamily_of_ge hn]
  simp only [hthResidualCirc, hthGates]
  have h2 : n - 2 = (n - 3) + 1 := by omega
  have hsw2 : hthSweep2 n 0 (n - 2) (by omega) =
      hthTof n 0 (by omega) :: hthSweep2 n 1 (n - 3) (by omega) := by
    have : ∀ k (hk : 0 + k + 1 < n), k = (n - 3) + 1 →
        hthSweep2 n 0 k hk = hthTof n 0 (by omega) :: hthSweep2 n 1 (n - 3) (by omega) := by
      intro k hk heq; subst heq; rfl
    exact this (n - 2) (by omega) h2
  rw [hsw2]
  unfold hthTof
  rw [hthAlternationCount_sweep1_append]
  omega

theorem hthResidualFamily_postHToffoliCount {n : Nat} (hn : 4 ≤ n) :
    postHToffoliCount (hthResidualFamily n) = 2 * n - 5 := by
  rw [hthResidualFamily_of_ge hn]
  simp only [hthResidualCirc, postHToffoliCount, hthGates]
  have h1 : hthSweep1 n 0 (n - 2) (by omega) =
      hthTof n 0 (by omega) :: hthH n 0 (by omega) :: hthSweep1 n 1 (n - 3) (by omega) := by
    have : ∀ k (hk : 0 + k + 1 < n), k = (n - 3) + 1 →
        hthSweep1 n 0 k hk =
          hthTof n 0 (by omega) :: hthH n 0 (by omega) :: hthSweep1 n 1 (n - 3) (by omega) := by
      intro k hk heq; subst heq; rfl
    exact this (n - 2) (by omega) (by omega)
  rw [h1]
  simp only [List.cons_append, hthTof, hthH, splitAtFirstH, toffoliCount,
    TableauToffoliCore.toffoliCount_append, hthSweep1_toffoliCount, hthSweep2_toffoliCount]
  omega

theorem hthResidualFamily_poly :
    PolyBounded (fun n => (hthResidualFamily n).ancillas) ∧
    PolyBounded (fun n => (hthResidualFamily n).gates.length) := by
  constructor
  · refine ⟨1, 0, fun n => ?_⟩
    dsimp only
    by_cases hn : 4 ≤ n
    · rw [hthResidualFamily_of_ge hn]; simp [hthResidualCirc]
    · rw [hthResidualFamily_of_lt hn]; simp [hthTrivialCirc]
  · refine ⟨3, 1, fun n => ?_⟩
    dsimp only
    by_cases hn : 4 ≤ n
    · rw [hthResidualFamily_gates_length hn]; simp; omega
    · rw [hthResidualFamily_of_lt hn]; simp [hthTrivialCirc]

/-! ### Exact Fixed-Point Proofs for Every Pass of `normalizeConeTableau` -/

private theorem queryStab_zero_pauliZ {n : Nat} (a : Fin (n + 0)) :
    queryStab 0 ([] : List (QGate (n + 0))) (pauliZ a) = .unknown := by
  unfold queryStab
  have h : isAncillaOnlyZ 0 (backConj ([] : List (QGate (n + 0))) (pauliZ a)) = false := by
    cases h' : isAncillaOnlyZ 0 (backConj ([] : List (QGate (n + 0))) (pauliZ a)) with
    | false => rfl
    | true =>
      have hspec := (isAncillaOnlyZ_spec h' a).2 (Nat.zero_le _)
      simp [backConj, pauliZ] at hspec
  simp [h]

private theorem queryStab_zero_pauliX {n : Nat} (t : Fin (n + 0)) :
    queryStab 0 ([] : List (QGate (n + 0))) (pauliX t) = .unknown := by
  unfold queryStab
  have h : isAncillaOnlyZ 0 (backConj ([] : List (QGate (n + 0))) (pauliX t)) = false := by
    cases h' : isAncillaOnlyZ 0 (backConj ([] : List (QGate (n + 0))) (pauliX t)) with
    | false => rfl
    | true =>
      have hspec := (isAncillaOnlyZ_spec h' t).1
      simp [backConj, pauliX] at hspec
  simp [h]

private theorem queryStab_zero_pauliZZ {n : Nat} {a b : Fin (n + 0)} (hab : a ≠ b) :
    queryStab 0 ([] : List (QGate (n + 0))) (pauliZZ a b) = .unknown := by
  unfold queryStab
  have h : isAncillaOnlyZ 0 (backConj ([] : List (QGate (n + 0))) (pauliZZ a b)) = false := by
    cases h' : isAncillaOnlyZ 0 (backConj ([] : List (QGate (n + 0))) (pauliZZ a b)) with
    | false => rfl
    | true =>
      have hspec := (isAncillaOnlyZ_spec h' a).2 (Nat.zero_le _)
      simp [backConj, pauliZZ, hab] at hspec
  simp [h]

/-- `tableauElim` leaves `hthResidualFamily n` identically unchanged. -/
theorem tableauElim_hthResidualFamily (n : Nat) :
    tableauElim (hthResidualFamily n) = hthResidualFamily n := by
  by_cases hn : 4 ≤ n
  · rw [hthResidualFamily_of_ge hn]
    simp only [hthResidualCirc, tableauElim, tableauElimGates, hthGates]
    congr 1
    have h1 : hthSweep1 n 0 (n - 2) (by omega) =
        hthTof n 0 (by omega) :: hthH n 0 (by omega) :: hthSweep1 n 1 (n - 3) (by omega) := by
      have : ∀ k (hk : 0 + k + 1 < n), k = (n - 3) + 1 →
          hthSweep1 n 0 k hk =
            hthTof n 0 (by omega) :: hthH n 0 (by omega) :: hthSweep1 n 1 (n - 3) (by omega) := by
        intro k hk heq; subst heq; rfl
      exact this (n - 2) (by omega) (by omega)
    rw [h1, List.cons_append]
    unfold hthTof
    simp only [tableauElimLoop, decideToffoliAction, queryStab_zero_pauliZ,
      queryStab_zero_pauliX,
      queryStab_zero_pauliZZ (a := (⟨0, by omega⟩ : Fin (n + 0)))
        (b := (⟨1, by omega⟩ : Fin (n + 0))) (by simp [Fin.ext_iff])]
    rfl
  · rw [hthResidualFamily_of_lt hn]
    simp [hthTrivialCirc, tableauElim, tableauElimGates, tableauElimLoop]

private theorem propZXGates_unknown {m : Nat} (gs : List (QGate m)) :
    propZXGates (fun _ => WireState5.unknown) gs = gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | x t =>
      have hupd : flipState5 (fun _ : Fin m => WireState5.unknown) t = fun _ => .unknown := by
        funext i; unfold flipState5 updState5; by_cases h : i = t <;> simp [h, WireState5.flip]
      simp [propZXGates, hupd, ih]
    | h t =>
      have hupd : hadState5 (fun _ : Fin m => WireState5.unknown) t = fun _ => .unknown := by
        funext i; unfold hadState5 updState5; by_cases h : i = t <;> simp [h, WireState5.had]
      simp [propZXGates, hupd, ih]
    | cnot c t hct =>
      have hupd : keepMinusState5 (dirtyState5 (fun _ : Fin m => WireState5.unknown) c) t =
          fun _ => .unknown := by
        funext i
        unfold keepMinusState5 dirtyState5 updState5
        by_cases hi : i = t <;> by_cases hc : i = c <;> simp [hi, hc, WireState5.keepMinus]
      simp [propZXGates, hupd, ih]
    | toffoli a b t ha hb =>
      have hupd : keepMinusState5
          (dirtyState5 (dirtyState5 (fun _ : Fin m => WireState5.unknown) a) b) t =
          fun _ => .unknown := by
        funext i
        unfold keepMinusState5 dirtyState5 updState5
        by_cases hi : i = t <;> by_cases hb' : i = b <;> by_cases ha' : i = a <;>
          simp [hi, hb', ha', WireState5.keepMinus]
      simp [propZXGates, hupd, ih]

/-- `propZX` leaves `hthResidualFamily n` identically unchanged. -/
theorem propZX_hthResidualFamily (n : Nat) :
    propZX (hthResidualFamily n) = hthResidualFamily n := by
  by_cases hn : 4 ≤ n
  · rw [hthResidualFamily_of_ge hn]
    simp only [hthResidualCirc, propZX]
    have hinit : initMask5 n 0 = fun _ => WireState5.unknown := by
      funext i; simp [initMask5]
    rw [hinit, propZXGates_unknown]
  · rw [hthResidualFamily_of_lt hn]
    simp [hthTrivialCirc, propZX, propZXGates]

private theorem tryCancelCommAll_eq_none_of_not_same {m : Nat} (g : QGate m) :
    ∀ acc : List (QGate m), (∀ g' ∈ acc, sameQGateAll g' g = false) →
      tryCancelCommAll g acc = none
  | [], _ => rfl
  | g' :: rest, hall => by
    have h0 := hall g' (List.mem_cons_self ..)
    have hrec := tryCancelCommAll_eq_none_of_not_same g rest
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp [tryCancelCommAll, h0, hrec]

private theorem tryCancelCommAll_eq_none_of_blocked {m : Nat} (g b : QGate m)
    (pre suf : List (QGate m))
    (hpre : ∀ g' ∈ pre, sameQGateAll g' g = false)
    (hbsame : sameQGateAll b g = false)
    (hbcomm : gatesCommute b g = false) :
    tryCancelCommAll g (pre ++ b :: suf) = none := by
  induction pre with
  | nil =>
    simp [tryCancelCommAll, hbsame, hbcomm]
  | cons g' rest ih =>
    have h0 := hpre g' (List.mem_cons_self ..)
    have hrec := ih (fun x hx => hpre x (List.mem_cons_of_mem _ hx))
    simp [tryCancelCommAll, h0, hrec]

private theorem mem_hthSweep1_target {n s f : Nat} {h : s + f + 1 < n} {g : QGate (n + 0)}
    (hg : g ∈ hthSweep1 n s f h) :
    s + 2 ≤ g.target.val ∧ g.target.val < s + f + 2 := by
  induction f generalizing s with
  | zero => simp [hthSweep1] at hg
  | succ f ih =>
    simp only [hthSweep1, List.mem_cons] at hg
    rcases hg with rfl | rfl | hrest
    · simp [hthTof, QGate.target]
    · simp [hthH, QGate.target]
    · have := ih hrest; omega

private theorem sameQGateAll_target_eq {m : Nat} {g1 g2 : QGate m}
    (h : sameQGateAll g1 g2 = true) : g1.target = g2.target := by
  cases g1 <;> cases g2 <;> simp [sameQGateAll] at h ⊢
  · exact h
  · exact h.2
  · exact h.2.2
  · exact h

private theorem cancelCommutingAllAux_sweep1 (n s f : Nat) (h : s + f + 1 < n)
    (acc : List (QGate (n + 0)))
    (hacc : ∀ g ∈ acc, g.target.val < s + 2)
    (tail : List (QGate (n + 0))) :
    cancelCommutingAllAux acc (hthSweep1 n s f h ++ tail) =
      cancelCommutingAllAux ((hthSweep1 n s f h).reverse ++ acc) tail := by
  induction f generalizing s acc with
  | zero => simp [hthSweep1]
  | succ f ih =>
    simp only [hthSweep1, List.cons_append]
    have hnone1 : tryCancelCommAll (hthTof n s (by omega)) acc = none := by
      apply tryCancelCommAll_eq_none_of_not_same
      intro g' hg'
      cases hs : sameQGateAll g' (hthTof n s (by omega)) with
      | false => rfl
      | true =>
        have ht := sameQGateAll_target_eq hs
        have hlt := hacc g' hg'
        have hval : g'.target.val = s + 2 := by
          have := congrArg Fin.val ht
          simpa [hthTof, QGate.target] using this
        omega
    have hnone2 : tryCancelCommAll (hthH n s (by omega)) (hthTof n s (by omega) :: acc) = none := by
      apply tryCancelCommAll_eq_none_of_not_same
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hg'
      · simp [hthTof, hthH, sameQGateAll]
      · cases hs : sameQGateAll g' (hthH n s (by omega)) with
        | false => rfl
        | true =>
          have ht := sameQGateAll_target_eq hs
          have hlt := hacc g' hg'
          have hval : g'.target.val = s + 2 := by
            have := congrArg Fin.val ht
            simpa [hthH, QGate.target] using this
          omega
    simp only [cancelCommutingAllAux, hnone1, hnone2]
    have hacc' : ∀ g ∈ hthH n s (by omega) :: hthTof n s (by omega) :: acc,
        g.target.val < (s + 1) + 2 := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · simp [hthH, QGate.target]
      · rcases List.mem_cons.mp hg with rfl | hg
        · simp [hthTof, QGate.target]
        · have := hacc g hg; omega
    rw [ih (s + 1) (by omega) _ hacc']
    simp [List.reverse_cons, List.append_assoc]

private theorem hthSweep1_split (n s f : Nat) (h : s + f + 1 < n) (j : Nat) (hj : j < f) :
    hthSweep1 n s f h =
      hthSweep1 n s j (by omega) ++
      [hthTof n (s + j) (by omega), hthH n (s + j) (by omega)] ++
      hthSweep1 n (s + j + 1) (f - j - 1) (by omega) := by
  induction j generalizing s f with
  | zero =>
    cases f with
    | zero => omega
    | succ f' =>
      simp [hthSweep1]
  | succ j ih =>
    cases f with
    | zero => omega
    | succ f' =>
      have hrec := ih (s + 1) f' (by omega) (by omega)
      simp only [hthSweep1, List.cons_append]
      congr 1
      congr 1
      have he1 : s + (j + 1) = (s + 1) + j := by omega
      have he2 : f' + 1 - (j + 1) - 1 = f' - j - 1 := by omega
      simpa [he1, he2, List.append_assoc] using hrec

private theorem cancelCommutingAllAux_sweep2 (n : Nat) (hn : 4 ≤ n)
    (s f : Nat) (hsf : s + f = n - 2)
    (accPre : List (QGate (n + 0)))
    (hpre : ∀ g ∈ accPre, g.target.val < s + 2) :
    cancelCommutingAllAux (accPre ++ (hthSweep1 n 0 (n - 2) (by omega)).reverse)
      (hthSweep2 n s f (by omega)) =
      (hthSweep1 n 0 (n - 2) (by omega)) ++ accPre.reverse ++ hthSweep2 n s f (by omega) := by
  induction f generalizing s accPre with
  | zero =>
    simp [hthSweep2, cancelCommutingAllAux, List.reverse_append]
  | succ f ih =>
    simp only [hthSweep2]
    have hsplit := hthSweep1_split n 0 (n - 2) (by omega) s (by omega)
    have hrev : (hthSweep1 n 0 (n - 2) (by omega)).reverse =
        (hthSweep1 n (s + 1) (n - 2 - s - 1) (by omega)).reverse ++
        hthH n s (by omega) :: (hthTof n s (by omega) :: (hthSweep1 n 0 s (by omega)).reverse) := by
      rw [hsplit]
      simp [List.reverse_append, List.append_assoc]
    have hnone : tryCancelCommAll (hthTof n s (by omega))
        (accPre ++ (hthSweep1 n 0 (n - 2) (by omega)).reverse) = none := by
      rw [hrev, ← List.append_assoc]
      apply tryCancelCommAll_eq_none_of_blocked (hthTof n s (by omega)) (hthH n s (by omega))
      · intro g' hg'
        rcases List.mem_append.mp hg' with hp | hs1
        · cases hsame : sameQGateAll g' (hthTof n s (by omega)) with
          | false => rfl
          | true =>
            have ht := sameQGateAll_target_eq hsame
            have hlt := hpre g' hp
            have hval : g'.target.val = s + 2 := by
              have := congrArg Fin.val ht
              simpa [hthTof, QGate.target] using this
            omega
        · have hm := mem_hthSweep1_target (List.mem_reverse.mp hs1)
          cases hsame : sameQGateAll g' (hthTof n s (by omega)) with
          | false => rfl
          | true =>
            have ht := sameQGateAll_target_eq hsame
            have hval : g'.target.val = s + 2 := by
              have := congrArg Fin.val ht
              simpa [hthTof, QGate.target] using this
            omega
      · simp [hthH, hthTof, sameQGateAll]
      · simp [hthH, hthTof, gatesCommute, FinalInterferenceAttack.gateTouches]
    simp only [cancelCommutingAllAux, hnone]
    have hpre' : ∀ g ∈ hthTof n s (by omega) :: accPre, g.target.val < (s + 1) + 2 := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · simp [hthTof, QGate.target]
      · have := hpre g hg; omega
    have hrec := ih (s + 1) (by omega) (hthTof n s (by omega) :: accPre) hpre'
    simpa [List.cons_append, List.reverse_cons, List.append_assoc] using hrec

/-- `cancelCommutingAll` leaves `hthResidualFamily n` identically unchanged. -/
theorem cancelCommutingAll_hthResidualFamily (n : Nat) :
    cancelCommutingAll (hthResidualFamily n) = hthResidualFamily n := by
  by_cases hn : 4 ≤ n
  · rw [hthResidualFamily_of_ge hn]
    simp only [hthResidualCirc, cancelCommutingAll, cancelCommutingAllGates, hthGates]
    congr 1
    rw [cancelCommutingAllAux_sweep1 n 0 (n - 2) (by omega) [] (fun _ h => by cases h)]
    simpa using cancelCommutingAllAux_sweep2 n hn 0 (n - 2) (by omega) [] (fun _ h => by cases h)
  · rw [hthResidualFamily_of_lt hn]
    simp [hthTrivialCirc, cancelCommutingAll, cancelCommutingAllGates, cancelCommutingAllAux]

private theorem elimHCNOTH_of_no_cnot {m : Nat} :
    ∀ gs : List (QGate m), (∀ g ∈ gs, ∀ c t h, g ≠ .cnot c t h) → elimHCNOTH gs = gs
  | [], _ => by simp [elimHCNOTH]
  | [_], _ => by simp [elimHCNOTH]
  | [_, _], _ => by simp [elimHCNOTH]
  | [_, _, _], _ => by simp [elimHCNOTH]
  | [_, _, _, _], _ => by simp [elimHCNOTH]
  | g1 :: g2 :: g3 :: g4 :: g5 :: rest, hno => by
    rw [elimHCNOTH]
    have hg3 : ∀ c t h, g3 ≠ .cnot c t h := hno g3 (by simp)
    have hm : matchHCNOTH g1 g2 g3 g4 g5 = none := by
      cases g1 <;> cases g2 <;> cases g3 <;> cases g4 <;> cases g5 <;>
        first | rfl | (rename_i c t hct _ _; exact False.elim (hg3 c t hct rfl))
    rw [hm]
    dsimp only
    congr 1
    exact elimHCNOTH_of_no_cnot (g2 :: g3 :: g4 :: g5 :: rest)
      (fun g hg => hno g (List.mem_cons_of_mem _ hg))

private theorem hthSweep1_no_cnot (n s f : Nat) (h : s + f + 1 < n) :
    ∀ g ∈ hthSweep1 n s f h, ∀ c t hct, g ≠ .cnot c t hct := by
  induction f generalizing s with
  | zero => intro g hg; simp [hthSweep1] at hg
  | succ f ih =>
    intro g hg c t hct
    simp only [hthSweep1, List.mem_cons] at hg
    rcases hg with rfl | rfl | hr
    · simp [hthTof]
    · simp [hthH]
    · exact ih (s + 1) (by omega) g hr c t hct

private theorem hthSweep2_no_cnot (n s f : Nat) (h : s + f + 1 < n) :
    ∀ g ∈ hthSweep2 n s f h, ∀ c t hct, g ≠ .cnot c t hct := by
  induction f generalizing s with
  | zero => intro g hg; simp [hthSweep2] at hg
  | succ f ih =>
    intro g hg c t hct
    simp only [hthSweep2, List.mem_cons] at hg
    rcases hg with rfl | hr
    · simp [hthTof]
    · exact ih (s + 1) (by omega) g hr c t hct

private theorem slideCancelHOut_of_no_h {m : Nat} (out : Fin m) :
    ∀ gs : List (QGate m), (∀ g ∈ gs, ∀ w, g ≠ .h w) → slideCancelHOut out gs = gs
  | [], _ => by simp [slideCancelHOut]
  | .x t :: rest, hno => by
    rw [slideCancelHOut]
    congr 1
    exact slideCancelHOut_of_no_h out rest (fun g hg => hno g (List.mem_cons_of_mem _ hg))
  | .cnot c t hct :: rest, hno => by
    rw [slideCancelHOut]
    congr 1
    exact slideCancelHOut_of_no_h out rest (fun g hg => hno g (List.mem_cons_of_mem _ hg))
  | .toffoli a b t ha hb :: rest, hno => by
    rw [slideCancelHOut]
    congr 1
    exact slideCancelHOut_of_no_h out rest (fun g hg => hno g (List.mem_cons_of_mem _ hg))
  | .h w :: _, hno => False.elim (hno (.h w) (List.mem_cons_self ..) w rfl)

private theorem hthSweep2_no_h (n s f : Nat) (h : s + f + 1 < n) :
    ∀ g ∈ hthSweep2 n s f h, ∀ w, g ≠ .h w := by
  induction f generalizing s with
  | zero => intro g hg; simp [hthSweep2] at hg
  | succ f ih =>
    intro g hg w
    simp only [hthSweep2, List.mem_cons] at hg
    rcases hg with rfl | hr
    · simp [hthTof]
    · exact ih (s + 1) (by omega) g hr w

private theorem splitFirstTouching_sweep2_last (n s f : Nat) (h : s + f + 1 < n) (hf : 0 < f) :
    ∃ pre a b t ha hb suf,
      splitFirstTouching (⟨s + f + 1, h⟩ : Fin (n + 0)) (hthSweep2 n s f h) =
        some (pre, .toffoli a b t ha hb, suf) := by
  induction f generalizing s with
  | zero => omega
  | succ f ih =>
    cases f with
    | zero =>
      refine ⟨[], ⟨s, by omega⟩, ⟨s + 1, by omega⟩, ⟨s + 2, by omega⟩,
        by simp [Fin.ext_iff], by simp [Fin.ext_iff], [], ?_⟩
      simp [hthSweep2, hthTof, splitFirstTouching, touchesGate]
    | succ f' =>
      have ht : touchesGate (hthTof n s (by omega)) (⟨s + (f' + 1 + 1) + 1, h⟩ : Fin (n + 0)) = false := by
        simp [hthTof, touchesGate, Fin.ext_iff]
        omega
      have hrec := ih (s + 1) (by omega) (by omega)
      have heq : (⟨(s + 1) + (f' + 1) + 1, by omega⟩ : Fin (n + 0)) = ⟨s + (f' + 1 + 1) + 1, h⟩ := by
        ext; simp; omega
      rw [heq] at hrec
      obtain ⟨pre, a, b, t, ha, hb, suf, hsp⟩ := hrec
      refine ⟨hthTof n s (by omega) :: pre, a, b, t, ha, hb, suf, ?_⟩
      have hsw : hthSweep2 n s (f' + 1 + 1) h =
          hthTof n s (by omega) :: hthSweep2 n (s + 1) (f' + 1) (by omega) := rfl
      rw [hsw]; simp [splitFirstTouching, ht, hsp]

private theorem slideCancelHOut_sweep1_sweep2 (n : Nat) (hn : 4 ≤ n)
    (s f : Nat) (hsf : s + f = n - 2) :
    slideCancelHOut ⟨n - 1, by omega⟩
      (hthSweep1 n s f (by omega) ++ hthSweep2 n 0 (n - 2) (by omega)) =
      hthSweep1 n s f (by omega) ++ hthSweep2 n 0 (n - 2) (by omega) := by
  induction f generalizing s with
  | zero =>
    simp only [hthSweep1, List.nil_append]
    exact slideCancelHOut_of_no_h _ _ (hthSweep2_no_h n 0 (n - 2) (by omega))
  | succ f ih =>
    have hsw : hthSweep1 n s (f + 1) (by omega) =
        hthTof n s (by omega) :: hthH n s (by omega) :: hthSweep1 n (s + 1) f (by omega) := rfl
    rw [hsw, List.cons_append, List.cons_append]
    unfold hthTof
    rw [slideCancelHOut]
    congr 1
    unfold hthH
    rw [slideCancelHOut]
    cases f with
    | zero =>
      simp only [hthSweep1, List.nil_append]
      have hsp := splitFirstTouching_sweep2_last n 0 (n - 2) (by omega) (by omega)
      have heq : (⟨0 + (n - 2) + 1, by omega⟩ : Fin (n + 0)) = ⟨s + 2, by omega⟩ := by
        ext; simp; omega
      rw [heq] at hsp
      obtain ⟨pre, a, b, t, ha, hb, suf, hsp⟩ := hsp
      rw [hsp]
      dsimp only
      congr 1
      exact slideCancelHOut_of_no_h _ _ (hthSweep2_no_h n 0 (n - 2) (by omega))
    | succ f' =>
      have htouch : touchesGate (hthTof n (s + 1) (by omega)) (⟨s + 2, by omega⟩ : Fin (n + 0)) = true := by
        simp [hthTof, touchesGate]
      have hsp : splitFirstTouching (⟨s + 2, by omega⟩ : Fin (n + 0))
          (hthSweep1 n (s + 1) (f' + 1) (by omega) ++ hthSweep2 n 0 (n - 2) (by omega)) =
          some ([], hthTof n (s + 1) (by omega),
            hthH n (s + 1) (by omega) :: (hthSweep1 n (s + 2) f' (by omega) ++ hthSweep2 n 0 (n - 2) (by omega))) := by
        simp [hthSweep1, splitFirstTouching, htouch]
      rw [hsp]
      dsimp only [hthTof]
      congr 1
      exact ih (s + 1) (by omega)

private theorem hthSweep2_last (n s f : Nat) (h : s + f + 1 < n) (hf : 0 < f) :
    ∃ pre, hthSweep2 n s f h = pre ++ [hthTof n (s + f - 1) (by omega)] := by
  induction f generalizing s with
  | zero => omega
  | succ f ih =>
    cases f with
    | zero =>
      refine ⟨[], ?_⟩
      simp [hthSweep2, hthTof]
    | succ f' =>
      obtain ⟨pre, hp⟩ := ih (s + 1) (by omega) (by omega)
      refine ⟨hthTof n s (by omega) :: pre, ?_⟩
      simp only [hthSweep2, List.cons_append]
      congr 1
      have he : (s + 1) + (f' + 1) - 1 = s + (f' + 1 + 1) - 1 := by omega
      have hlast : hthTof n ((s + 1) + (f' + 1) - 1) (by omega) =
          hthTof n (s + (f' + 1 + 1) - 1) (by omega) := by
        simp only [hthTof, he]
      rw [← hlast]
      exact hp

/-- `reduceH` leaves `hthResidualFamily n` identically unchanged. -/
theorem reduceH_hthResidualFamily (n : Nat) :
    reduceH (hthResidualFamily n) = hthResidualFamily n := by
  by_cases hn : 4 ≤ n
  · rw [hthResidualFamily_of_ge hn]
    simp only [hthResidualCirc, reduceH, reduceHGates, hthGates]
    congr 1
    have helim : elimHCNOTH (hthSweep1 n 0 (n - 2) (by omega) ++ hthSweep2 n 0 (n - 2) (by omega)) =
        hthSweep1 n 0 (n - 2) (by omega) ++ hthSweep2 n 0 (n - 2) (by omega) := by
      apply elimHCNOTH_of_no_cnot
      intro g hg
      rcases List.mem_append.mp hg with h1 | h2
      · exact hthSweep1_no_cnot n 0 (n - 2) (by omega) g h1
      · exact hthSweep2_no_cnot n 0 (n - 2) (by omega) g h2
    rw [helim, slideCancelHOut_sweep1_sweep2 n hn 0 (n - 2) (by omega)]
    obtain ⟨pre, hp⟩ := hthSweep2_last n 0 (n - 2) (by omega) (by omega)
    rw [hp, ← List.append_assoc]
    have htar : (hthTof n (0 + (n - 2) - 1) (by omega)).target = ⟨n - 1, by omega⟩ := by
      ext; simp [hthTof, QGate.target]; omega
    unfold stripTrailing
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, dropLeadingNe, htar]
    simp [List.reverse_reverse]
  · rw [hthResidualFamily_of_lt hn]
    simp [hthTrivialCirc, reduceH, reduceHGates, elimHCNOTH, slideCancelHOut, stripTrailing]
    rfl

private theorem pruneBackwardConeAux_all_live {m : Nat} (gs : List (QGate m))
    (live : Fin m → Bool) (hall : ∀ w, live w = true) :
    pruneBackwardConeAux gs live = (gs, live) := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [pruneBackwardConeAux, ih]
    have htl : gateTouchesLive g live = true := by
      cases g <;> simp [gateTouchesLive, hall]
    have hadd : addTouched g live = live := by
      funext w; simp [addTouched, hall]
    simp [htl, hadd]

private theorem pruneBackwardConeAux_cons {m : Nat} (g : QGate m) (rest : List (QGate m))
    (live : Fin m → Bool) :
    pruneBackwardConeAux (g :: rest) live =
      if gateTouchesLive g (pruneBackwardConeAux rest live).2 then
        (g :: (pruneBackwardConeAux rest live).1,
         addTouched g (pruneBackwardConeAux rest live).2)
      else
        pruneBackwardConeAux rest live := rfl

private theorem pruneBackwardConeAux_sweep2 (n : Nat) (hn : 4 ≤ n)
    (s f : Nat) (hsf : s + f = n - 2) (hf : 0 < f) :
    (pruneBackwardConeAux (hthSweep2 n s f (by omega))
      (fun q => decide (q = (⟨n - 1, by omega⟩ : Fin (n + 0))))).1 =
      hthSweep2 n s f (by omega) ∧
    ∀ w : Fin (n + 0), s ≤ w.val →
      (pruneBackwardConeAux (hthSweep2 n s f (by omega))
        (fun q => decide (q = (⟨n - 1, by omega⟩ : Fin (n + 0))))).2 w = true := by
  induction f generalizing s with
  | zero => omega
  | succ f ih =>
    cases f with
    | zero =>
      have hsw : hthSweep2 n s 1 (by omega) = [hthTof n s (by omega)] := rfl
      rw [hsw, pruneBackwardConeAux_cons]
      have htar : (⟨s + 2, by omega⟩ : Fin (n + 0)) = ⟨n - 1, by omega⟩ := by
        ext; simp; omega
      have htl : gateTouchesLive (hthTof n s (by omega))
          (pruneBackwardConeAux [] (fun q => decide (q = (⟨n - 1, by omega⟩ : Fin (n + 0))))).2 = true := by
        simp [pruneBackwardConeAux, hthTof, gateTouchesLive, htar]
      simp only [htl, ↓reduceIte]
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [pruneBackwardConeAux, addTouched, hthTof, FinalInterferenceAttack.gateTouches,
        Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
      have hlt : w.val < n := w.isLt
      omega
    | succ f' =>
      obtain ⟨hkeep, hlive⟩ := ih (s + 1) (by omega) (by omega)
      have hsw : hthSweep2 n s (f' + 1 + 1) (by omega) =
          hthTof n s (by omega) :: hthSweep2 n (s + 1) (f' + 1) (by omega) := rfl
      rw [hsw, pruneBackwardConeAux_cons]
      have htl : gateTouchesLive (hthTof n s (by omega))
          (pruneBackwardConeAux (hthSweep2 n (s + 1) (f' + 1) (by omega))
            (fun q => decide (q = (⟨n - 1, by omega⟩ : Fin (n + 0))))).2 = true := by
        have h2 := hlive ⟨s + 2, by omega⟩ (by simp)
        simp only [hthTof, gateTouchesLive, h2, Bool.or_true]
      simp only [htl, ↓reduceIte]
      refine ⟨by rw [hkeep], fun w hw => ?_⟩
      by_cases hw' : s + 1 ≤ w.val
      · simp only [addTouched, hlive w hw', Bool.true_or]
      · have hws : w = ⟨s, by omega⟩ := by ext; simp; omega
        rw [hws]
        simp [addTouched, hthTof, FinalInterferenceAttack.gateTouches]

/-- `pruneBackwardCone` leaves `hthResidualFamily n` identically unchanged. -/
theorem pruneBackwardCone_hthResidualFamily (n : Nat) :
    pruneBackwardCone (hthResidualFamily n) = hthResidualFamily n := by
  by_cases hn : 4 ≤ n
  · rw [hthResidualFamily_of_ge hn]
    simp only [hthResidualCirc, pruneBackwardCone, pruneBackwardConeGates, hthGates]
    congr 1
    have happ : ∀ (g1 g2 : List (QGate (n + 0))) (live : Fin (n + 0) → Bool),
        pruneBackwardConeAux (g1 ++ g2) live =
          let r2 := pruneBackwardConeAux g2 live
          let r1 := pruneBackwardConeAux g1 r2.2
          (r1.1 ++ r2.1, r1.2) := by
      intro g1 g2 live
      induction g1 with
      | nil => simp [pruneBackwardConeAux]
      | cons g rest ih =>
        simp only [List.cons_append, pruneBackwardConeAux, ih]
        split <;> rfl
    rw [happ]
    obtain ⟨hkeep, hlive⟩ := pruneBackwardConeAux_sweep2 n hn 0 (n - 2) (by omega) (by omega)
    have hall : ∀ w : Fin (n + 0),
        (pruneBackwardConeAux (hthSweep2 n 0 (n - 2) (by omega))
          (fun q => decide (q = (⟨n - 1, by omega⟩ : Fin (n + 0))))).2 w = true :=
      fun w => hlive w (Nat.zero_le _)
    change (pruneBackwardConeAux (hthSweep1 n 0 (n - 2) (by omega))
      (pruneBackwardConeAux (hthSweep2 n 0 (n - 2) (by omega))
        (fun q => decide (q = (⟨n - 1, by omega⟩ : Fin (n + 0))))).2).1 ++
      (pruneBackwardConeAux (hthSweep2 n 0 (n - 2) (by omega))
        (fun q => decide (q = (⟨n - 1, by omega⟩ : Fin (n + 0))))).1 = _
    rw [pruneBackwardConeAux_all_live _ _ hall, hkeep]
  · rw [hthResidualFamily_of_lt hn]
    simp [hthTrivialCirc, pruneBackwardCone, pruneBackwardConeGates, pruneBackwardConeAux]

/-- **Part A Master Fixed-Point Theorem:**
    `normalizeConeTableau` leaves every circuit of `hthResidualFamily` identically unchanged. -/
theorem normalizeConeTableau_hthResidualFamily (n : Nat) :
    normalizeConeTableau (hthResidualFamily n) = hthResidualFamily n := by
  unfold normalizeConeTableau normalizeConeZX reduceZXCascade
  rw [tableauElim_hthResidualFamily,
      propZX_hthResidualFamily,
      cancelCommutingAll_hthResidualFamily,
      propZX_hthResidualFamily,
      cancelCommutingAll_hthResidualFamily,
      reduceH_hthResidualFamily,
      pruneBackwardCone_hthResidualFamily]

/-- **Part A Non-Collapse Lower Bounds:** `normalizeConeTableau` leaves `2(n - 2)` Toffolis,
    `n - 2` Hadamards, `2n - 5` post-Hadamard Toffolis, and `≥ 2(n - 2)` H–Toffoli
    alternations completely uncollapsed. -/
theorem normalizeConeTableau_hthResidualFamily_noncollapse {n : Nat} (hn : 4 ≤ n) :
    toffoliCount (normalizeConeTableau (hthResidualFamily n)).gates = 2 * (n - 2) ∧
    hCount (normalizeConeTableau (hthResidualFamily n)).gates = n - 2 ∧
    postHToffoliCount (normalizeConeTableau (hthResidualFamily n)) = 2 * n - 5 ∧
    2 * (n - 2) ≤ hthAlternationCount (normalizeConeTableau (hthResidualFamily n)).gates := by
  rw [normalizeConeTableau_hthResidualFamily]
  exact ⟨hthResidualFamily_toffoliCount hn,
         hthResidualFamily_hCount hn,
         hthResidualFamily_postHToffoliCount hn,
         hthResidualFamily_alternationCount_ge hn⟩

/-! ## Part B: Simultaneous 7-Pillar Parameter-Growth & Impossibility Barrier -/

private theorem not_log_of_linear_ge4 {g : Nat → Nat} {k : Nat}
    (hlin : ∀ n, 4 ≤ n → n - k ≤ g n) :
    ¬ ∃ a b : Nat, ∀ n, g n ≤ a * Nat.log2 n + b := by
  rintro ⟨a, b, hab⟩
  let m := a + b + k + 4
  have h2m : 4 ≤ 2 ^ m := by
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hge := hlin (2 ^ m) h2m
  have hle := hab (2 ^ m)
  have hlog : Nat.log2 (2 ^ m) = m := Nat.log2_two_pow
  rw [hlog] at hle
  have hpow3 : ∀ t : Nat, t * t + 5 * t + 1 ≤ 2 ^ (t + 4) := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      have h1 : 2 ^ (t + 1 + 4) = 2 * 2 ^ (t + 4) := by
        rw [show t + 1 + 4 = (t + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      by_cases ht : t ≤ 2
      · have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      · have : (t + 1) * (t + 1) + 5 * (t + 1) + 1 ≤ 2 * (t * t + 5 * t + 1) := by
          have e : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
          have h3t : 3 * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
          omega
        omega
  have h3 : (a + b + k) * (a + b + k) + 5 * (a + b + k) + 1 ≤ 2 ^ m := hpow3 (a + b + k)
  have hmul : a * m ≤ (a + b + k) * (a + b + k) + 4 * (a + b + k) := by
    have h1 : a * m ≤ (a + b + k) * m := Nat.mul_le_mul_right m (by omega)
    have h2 : (a + b + k) * m = (a + b + k) * (a + b + k) + (a + b + k) * 4 := by
      dsimp only [m]; rw [Nat.mul_add]
    omega
  omega

/-! ### Pillar 1 (`LogStabSplit`), `SplitLogToffoli`, and `LogHadamard` -/

theorem hthResidualFamily_not_splitLogToffoli :
    ¬ SplitLogToffoli hthResidualFamily := by
  apply not_log_of_linear_ge4 (k := 5)
  intro n hn
  rw [hthResidualFamily_postHToffoliCount hn]
  omega

theorem hthResidualFamily_not_logHadamard :
    ¬ LogHadamard hthResidualFamily := by
  apply not_log_of_linear_ge4 (k := 2)
  intro n hn
  rw [hthResidualFamily_hCount hn]
  omega

theorem hthResidualFamily_safeSplitWires_empty {n : Nat} (hn : 4 ≤ n) :
    safeSplitWires (hthResidualFamily n) = [] := by
  rw [hthResidualFamily_of_ge hn]
  unfold safeSplitWires
  apply List.filter_eq_nil_iff.mpr
  intro w _
  simp [hthResidualCirc, isSafeSplitWire]

private theorem mem_condBranches_nil {n : Nat} (c : QuantumCircuit n) :
    c ∈ condBranches c [] := by
  simp [condBranches, condGatesBranches]

theorem hthResidualFamily_not_logStabSplit :
    ¬ LogStabSplit hthResidualFamily := by
  rintro ⟨_, hbr⟩
  have h4 := hbr 4 (hthResidualFamily 4) (by
    rw [hthResidualFamily_safeSplitWires_empty (by omega)]
    exact mem_condBranches_nil _)
  have ht := hthResidualFamily_toffoliCount (n := 4) (by omega)
  omega

/-! ### Pillars 3, 4, 6 (`Matchgate`, `SymSubspace`, `Excitation`) -/

theorem hthResidualFamily_not_matchgate {n : Nat} (hn : 4 ≤ n) :
    ¬ MatchgateCore.IsMatchgateCircuit (hthResidualFamily n) := by
  rw [hthResidualFamily_of_ge hn]
  rintro ⟨ops, hgates, _⟩
  have h1 : hthSweep1 n 0 (n - 2) (by omega) =
      hthTof n 0 (by omega) :: hthH n 0 (by omega) :: hthSweep1 n 1 (n - 3) (by omega) := by
    have : ∀ k (hk : 0 + k + 1 < n), k = (n - 3) + 1 →
        hthSweep1 n 0 k hk =
          hthTof n 0 (by omega) :: hthH n 0 (by omega) :: hthSweep1 n 1 (n - 3) (by omega) := by
      intro k hk heq; subst heq; rfl
    exact this (n - 2) (by omega) (by omega)
  have hhead : (hthResidualCirc n hn).gates.head? = some (hthTof n 0 (by omega)) := by
    simp [hthResidualCirc, hthGates, h1]
  rw [hgates] at hhead
  cases ops with
  | nil => simp [MatchgateCore.opsGates] at hhead
  | cons op rest =>
    cases op with
    | mgX j =>
      simp only [MatchgateCore.opsGates, MatchgateCore.opGates, List.cons_append,
        List.nil_append, List.head?_cons, hthTof] at hhead
      cases hhead
    | mgZ j =>
      simp only [MatchgateCore.opsGates, MatchgateCore.opGates, List.cons_append,
        List.nil_append, List.head?_cons, hthTof] at hhead
      cases hhead
    | mgGHH j hj =>
      simp only [MatchgateCore.opsGates, MatchgateCore.opGates, List.cons_append,
        List.nil_append, List.head?_cons, hthTof] at hhead
      cases hhead
    | mgFSWAP j hj =>
      simp only [MatchgateCore.opsGates, MatchgateCore.opGates, List.cons_append,
        List.nil_append, List.head?_cons, hthTof] at hhead
      cases hhead
    | mgHouse4 j hj =>
      simp only [MatchgateCore.opsGates, MatchgateCore.opGates, MatchgateCore.house4Gates,
        MatchgateCore.house4Gates5, MatchgateCore.pAllGates5, MatchgateCore.liftGate5,
        List.map_cons, List.cons_append, List.nil_append, List.head?_cons, hthTof] at hhead
      cases hhead

theorem hthResidualFamily_not_isMatchgateFamily :
    ¬ IsMatchgateFamily hthResidualFamily :=
  fun h => hthResidualFamily_not_matchgate (n := 4) (by omega) (h 4)

private theorem sym_head_is_x_or_h {m : Nat} (hm : 6 ≤ m) (op : SymOp m)
    (restOps : List (SymOp m)) :
    (SymOp.gates op ++ SymSubspaceCore.opsGates restOps).head? = some (QGate.x ⟨0, by omega⟩) ∨
    (SymOp.gates op ++ SymSubspaceCore.opsGates restOps).head? = some (QGate.h ⟨0, by omega⟩) ∨
    (SymOp.gates op ++ SymSubspaceCore.opsGates restOps).head? = some (QGate.h ⟨1, by omega⟩) ∨
    (SymOp.gates op ++ SymSubspaceCore.opsGates restOps).head? = some (QGate.h ⟨2, by omega⟩) := by
  have hfr : ∃ a b c r', List.finRange m = a :: b :: c :: r' ∧
      a = ⟨0, by omega⟩ ∧ b = ⟨1, by omega⟩ ∧ c = ⟨2, by omega⟩ := by
    have hlen : (List.finRange m).length = m := List.length_finRange
    cases h0 : List.finRange m with
    | nil => simp [h0] at hlen; omega
    | cons a t1 =>
      cases t1 with
      | nil => simp [h0] at hlen; omega
      | cons b t2 =>
        cases t2 with
        | nil => simp [h0] at hlen; omega
        | cons c t3 =>
          have ha : a = ⟨0, by omega⟩ := by
            have hg := List.getElem_finRange (n := m) (i := 0) (by omega)
            simp only [h0, List.getElem_cons_zero] at hg; exact hg
          have hb : b = ⟨1, by omega⟩ := by
            have hg := List.getElem_finRange (n := m) (i := 1) (by omega)
            simp only [h0, List.getElem_cons_succ, List.getElem_cons_zero] at hg; exact hg
          have hc : c = ⟨2, by omega⟩ := by
            have hg := List.getElem_finRange (n := m) (i := 2) (by omega)
            simp only [h0, List.getElem_cons_succ, List.getElem_cons_zero] at hg; exact hg
          exact ⟨a, b, c, t3, rfl, ha, hb, hc⟩
  obtain ⟨a, b, c, r', hfr, rfl, rfl, rfl⟩ := hfr
  cases op with
  | symAllX => left; simp [SymOp.gates, hfr]
  | symAllZ => right; left; simp [SymOp.gates, hfr]
  | symAllH => right; left; simp [SymOp.gates, hfr]
  | symAllCZ =>
    have hp : ∃ restP, orderedPairs (List.finRange m) =
        (⟨0, by omega⟩, ⟨1, by omega⟩) :: restP := by
      rw [hfr]; exact ⟨_, rfl⟩
    obtain ⟨restP, hp⟩ := hp
    have hcz : ∀ (ps : List (Fin m × Fin m)) (hps : ∀ p ∈ ps, p.1 ≠ p.2),
        ps = (⟨0, by omega⟩, ⟨1, by omega⟩) :: restP →
        ((ps.attach.flatMap fun ⟨p, hp⟩ =>
          [QGate.h p.2, QGate.cnot p.1 p.2 (hps p hp), QGate.h p.2]) ++
          SymSubspaceCore.opsGates restOps).head? = some (QGate.h ⟨1, by omega⟩) := by
      rintro _ _ rfl; rfl
    right; right; left
    exact hcz _ (fun p hp => orderedPairs_mem_ne (List.nodup_finRange m) hp) hp
  | symAllCCZ =>
    have ht : ∃ restT, orderedTriples (List.finRange m) =
        (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩) :: restT := by
      rw [hfr]; exact ⟨_, rfl⟩
    obtain ⟨restT, ht⟩ := ht
    have hccz : ∀ (ts : List (Fin m × Fin m × Fin m))
        (hps : ∀ p ∈ ts, p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2),
        ts = (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩) :: restT →
        ((ts.attach.flatMap fun ⟨p, hp⟩ =>
          [QGate.h p.2.2, QGate.toffoli p.1 p.2.1 p.2.2 (hps p hp).1 (hps p hp).2,
            QGate.h p.2.2]) ++
          SymSubspaceCore.opsGates restOps).head? = some (QGate.h ⟨2, by omega⟩) := by
      rintro _ _ rfl; rfl
    right; right; right
    exact hccz _ (fun p hp => orderedTriples_mem_ne (List.nodup_finRange m) hp) ht

theorem hthResidualFamily_not_symSubspace {n : Nat} (hn : 6 ≤ n) :
    ¬ SymSubspaceCore.IsSymSubspaceCircuit (hthResidualFamily n) := by
  have hn4 : 4 ≤ n := by omega
  rw [hthResidualFamily_of_ge hn4]
  rintro ⟨ops, hgates, _⟩
  have h1 : hthSweep1 n 0 (n - 2) (by omega) =
      hthTof n 0 (by omega) :: hthH n 0 (by omega) :: hthSweep1 n 1 (n - 3) (by omega) := by
    have : ∀ k (hk : 0 + k + 1 < n), k = (n - 3) + 1 →
        hthSweep1 n 0 k hk =
          hthTof n 0 (by omega) :: hthH n 0 (by omega) :: hthSweep1 n 1 (n - 3) (by omega) := by
      intro k hk heq; subst heq; rfl
    exact this (n - 2) (by omega) (by omega)
  have hhead : (hthResidualCirc n hn4).gates.head? = some (hthTof n 0 (by omega)) := by
    simp [hthResidualCirc, hthGates, h1]
  cases ops with
  | nil =>
    rw [hgates] at hhead
    simp [SymSubspaceCore.opsGates] at hhead
  | cons op restOps =>
    have hsym := sym_head_is_x_or_h (m := n + (hthResidualCirc n hn4).ancillas)
      (by simp [hthResidualCirc]; omega) op restOps
    have hhead' : (SymOp.gates op ++ SymSubspaceCore.opsGates restOps).head? =
        (hthResidualCirc n hn4).gates.head? := by
      rw [hgates]; rfl
    rw [hhead', hhead] at hsym
    rcases hsym with h | h | h | h <;> (unfold hthTof at h; cases h)

theorem hthResidualFamily_not_isSymSubspaceFamily :
    ¬ IsSymSubspaceFamily hthResidualFamily :=
  fun h => hthResidualFamily_not_symSubspace (n := 6) (by omega) (h 6)

private theorem exc_reverse_head_is_h_or_cnot {m : Nat} :
    ∀ ops : List (ExcitationCore.ExcOp m),
      (ExcitationCore.opsGates ops).reverse = [] ∨
      ∃ g rest, (ExcitationCore.opsGates ops).reverse = g :: rest ∧
        ((∃ q, g = QGate.h q) ∨ (∃ a b h, g = QGate.cnot a b h)) := by
  intro ops
  induction ops with
  | nil => exact Or.inl rfl
  | cons op rest ih =>
    simp only [ExcitationCore.opsGates, List.reverse_append]
    rcases ih with h | ⟨g, r, h, hg⟩
    · rw [h, List.nil_append]
      cases op with
      | z q => exact Or.inr ⟨_, _, rfl, Or.inl ⟨q, rfl⟩⟩
      | cz a b hab => exact Or.inr ⟨_, _, rfl, Or.inl ⟨b, rfl⟩⟩
      | ccz a b c h1 h2 => exact Or.inr ⟨_, _, rfl, Or.inl ⟨c, rfl⟩⟩
      | swap a b hab => exact Or.inr ⟨_, _, rfl, Or.inr ⟨a, b, hab, rfl⟩⟩
      | h q => exact Or.inr ⟨_, _, rfl, Or.inl ⟨q, rfl⟩⟩
    · rw [h]
      exact Or.inr ⟨g, _, rfl, hg⟩

theorem hthResidualFamily_not_excitation {n : Nat} (hn : 4 ≤ n) :
    ¬ ExcitationCore.IsExcitationCircuit (hthResidualFamily n) := by
  rw [hthResidualFamily_of_ge hn]
  rintro ⟨ops, hgates, _⟩
  obtain ⟨pre, hp⟩ := hthSweep2_last n 0 (n - 2) (by omega) (by omega)
  have heq : (hthResidualCirc n hn).gates =
      (hthSweep1 n 0 (n - 2) (by omega) ++ pre) ++ [hthTof n (0 + (n - 2) - 1) (by omega)] := by
    simp only [hthResidualCirc, hthGates, hp, List.append_assoc]
  have hr := exc_reverse_head_is_h_or_cnot ops
  have hrev0 : (hthSweep1 n 0 (n - 2) (by omega) ++ pre ++
      [hthTof n (0 + (n - 2) - 1) (by omega)]).reverse =
      hthTof n (0 + (n - 2) - 1) (by omega) ::
        (pre.reverse ++ (hthSweep1 n 0 (n - 2) (by omega)).reverse) := by
    simp [List.reverse_append]
  have hrev : (hthResidualCirc n hn).gates.reverse =
      hthTof n (0 + (n - 2) - 1) (by omega) ::
        (pre.reverse ++ (hthSweep1 n 0 (n - 2) (by omega)).reverse) := by
    rw [heq]; exact hrev0
  rw [← hgates, hrev] at hr
  rcases hr with hr | ⟨g, rest, hr, hg⟩
  · cases hr
  · cases hr
    rcases hg with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> cases h

theorem hthResidualFamily_not_isExcitationFamily :
    ¬ IsExcitationFamily hthResidualFamily :=
  fun h => hthResidualFamily_not_excitation (n := 4) (by omega) (h 4)

/-! ### Pillar 5 (`LogHeisenbergSplit`) -/

private theorem hp_cons {m : Nat} (g : QGate m) (rest : List (QGate m)) (obs : PauliObs m) :
    heisenbergProp (g :: rest) obs =
      ((heisenbergStep g (heisenbergProp rest obs).1).1,
       (heisenbergProp rest obs).2 + (heisenbergStep g (heisenbergProp rest obs).1).2) := rfl

private theorem hp_append {m : Nat} (g1 g2 : List (QGate m)) (obs : PauliObs m) :
    heisenbergProp (g1 ++ g2) obs =
      ((heisenbergProp g1 (heisenbergProp g2 obs).1).1,
       (heisenbergProp g2 obs).2 + (heisenbergProp g1 (heisenbergProp g2 obs).1).2) := by
  induction g1 with
  | nil => simp [heisenbergProp]
  | cons g rest ih =>
    simp only [List.cons_append, hp_cons, ih]
    congr 1; omega

private theorem hp_mono_append {m : Nat} (g1 g2 : List (QGate m)) (obs : PauliObs m) :
    (heisenbergProp g2 obs).2 ≤ (heisenbergProp (g1 ++ g2) obs).2 := by
  rw [hp_append]; exact Nat.le_add_right _ _

private theorem toffoli_heisenberg_active_step {m : Nat} (a b t : Fin m)
    (ha : a ≠ t) (hb : b ≠ t) (hab : a ≠ b) (obs : PauliObs m)
    (ht : ∃ term ∈ obs, term.2.z t = true) :
    (∃ term ∈ (heisenbergStep (.toffoli a b t ha hb) obs).1, term.2.z b = true) ∧
    (heisenbergStep (.toffoli a b t ha hb) obs).2 = 1 := by
  obtain ⟨⟨c0, p0⟩, hmem, hz0⟩ := ht
  dsimp only at hz0
  have hact : isActiveToffoli (.toffoli a b t ha hb) obs = true := by
    unfold isActiveToffoli
    have h2 : obs.any (fun term => !toffoliCommutesPauli a b t term.2) = true :=
      List.any_eq_true.mpr ⟨(c0, p0), hmem, by simp [toffoliCommutesPauli, hz0]⟩
    have h1 : (!decide (a = b)) = true := by simp [hab]
    simp only [h1, h2, Bool.and_true]
  unfold heisenbergStep
  simp only [hact, ↓reduceIte]
  refine ⟨?_, by simp⟩
  have hba : ¬ b = a := Ne.symm hab
  have hbr : ∃ d ∈ toffoliDelta (p0.x a) (p0.x b) (p0.z t),
      (applyToffoliDelta a b t p0 d).2.z b = true := by
    rw [hz0]
    cases hxa : p0.x a <;> cases hxb : p0.x b <;> cases hzb : p0.z b
    · exact ⟨(1, false, false, true), by simp [toffoliDelta],
        by simp [applyToffoliDelta, hzb, hba]⟩
    · exact ⟨(1, false, false, false), by simp [toffoliDelta],
        by simp [applyToffoliDelta, hzb, hba]⟩
    · exact ⟨(1, true, false, true), by simp [toffoliDelta],
        by simp [applyToffoliDelta, hzb, hba]⟩
    · exact ⟨(1, false, false, false), by simp [toffoliDelta],
        by simp [applyToffoliDelta, hzb, hba]⟩
    · exact ⟨(1, false, false, true), by simp [toffoliDelta],
        by simp [applyToffoliDelta, hzb, hba]⟩
    · exact ⟨(1, false, false, false), by simp [toffoliDelta],
        by simp [applyToffoliDelta, hzb, hba]⟩
    · exact ⟨(-1, false, true, true), by simp [toffoliDelta],
        by simp [applyToffoliDelta, hzb, hba]⟩
    · exact ⟨(1, false, false, false), by simp [toffoliDelta],
        by simp [applyToffoliDelta, hzb, hba]⟩
  obtain ⟨d, hd, hdz⟩ := hbr
  let r := applyToffoliDelta a b t p0 d
  refine ⟨(c0 * r.1, r.2), ?_, hdz⟩
  unfold conjObsGate
  apply List.mem_flatMap.mpr
  refine ⟨(c0, p0), hmem, ?_⟩
  apply List.mem_map.mpr
  refine ⟨r, ?_, rfl⟩
  change r ∈ conjGateBranch (.toffoli a b t ha hb) p0
  simp only [conjGateBranch]
  have hnab : ¬ a = b := hab
  simp only [hnab, ↓reduceIte]
  exact List.mem_map.mpr ⟨d, hd, rfl⟩

private theorem hthSweep2_heisenberg (n : Nat) (s f : Nat) (h : s + f + 1 < n) (hf : 0 < f)
    (obs : PauliObs (n + 0))
    (hobs : ∃ term ∈ obs, term.2.z ⟨s + f + 1, h⟩ = true) :
    (∃ term ∈ (heisenbergProp (hthSweep2 n s f h) obs).1,
      term.2.z ⟨s + 1, by omega⟩ = true) ∧
    f ≤ (heisenbergProp (hthSweep2 n s f h) obs).2 := by
  induction f generalizing s with
  | zero => omega
  | succ f ih =>
    cases f with
    | zero =>
      simp only [hthSweep2, hp_cons, heisenbergProp]
      have hobs' : ∃ term ∈ obs, term.2.z ⟨s + 2, by omega⟩ = true := by
        simpa [show s + 1 + 1 = s + 2 by omega] using hobs
      have hstep := toffoli_heisenberg_active_step
        (⟨s, by omega⟩ : Fin (n + 0)) ⟨s + 1, by omega⟩ ⟨s + 2, by omega⟩
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) obs hobs'
      exact ⟨hstep.1, by simp [hthTof, hstep.2]⟩
    | succ f' =>
      have hobs' : ∃ term ∈ obs, term.2.z ⟨(s + 1) + (f' + 1) + 1, by omega⟩ = true := by
        have heq : (⟨(s + 1) + (f' + 1) + 1, by omega⟩ : Fin (n + 0)) =
            ⟨s + (f' + 1 + 1) + 1, h⟩ := by ext; simp; omega
        rw [heq]; exact hobs
      obtain ⟨hnext, hcnt⟩ := ih (s + 1) (by omega) (by omega) hobs'
      have hnext' : ∃ term ∈ (heisenbergProp (hthSweep2 n (s + 1) (f' + 1) (by omega)) obs).1,
          term.2.z ⟨s + 2, by omega⟩ = true := by
        have heq : (⟨s + 2, by omega⟩ : Fin (n + 0)) = ⟨(s + 1) + 1, by omega⟩ := by
          ext; simp
        rw [heq]; exact hnext
      have hstep := toffoli_heisenberg_active_step
        (⟨s, by omega⟩ : Fin (n + 0)) ⟨s + 1, by omega⟩ ⟨s + 2, by omega⟩
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (heisenbergProp (hthSweep2 n (s + 1) (f' + 1) (by omega)) obs).1 hnext'
      have hsplit : hthSweep2 n s (f' + 1 + 1) h =
          hthTof n s (by omega) :: hthSweep2 n (s + 1) (f' + 1) (by omega) := rfl
      rw [hsplit, hp_cons]
      refine ⟨hstep.1, ?_⟩
      change f' + 1 + 1 ≤
        (heisenbergProp (hthSweep2 n (s + 1) (f' + 1) (by omega)) obs).2 +
        (heisenbergStep (hthTof n s (by omega))
          (heisenbergProp (hthSweep2 n (s + 1) (f' + 1) (by omega)) obs).1).2
      unfold hthTof
      rw [hstep.2]
      omega

theorem hthResidualFamily_heisenbergActiveSplits_ge {n : Nat} (hn : 4 ≤ n) :
    n - 2 ≤ heisenbergActiveSplits (hthResidualFamily n) := by
  rw [hthResidualFamily_of_ge hn]
  simp only [hthResidualCirc, heisenbergActiveSplits, hthGates]
  have hm := hp_mono_append (hthSweep1 n 0 (n - 2) (by omega))
    (hthSweep2 n 0 (n - 2) (by omega)) [(1, pauliZ ⟨n - 1, by omega⟩)]
  have h0 : ∃ term ∈ ([(1, pauliZ (⟨n - 1, by omega⟩ : Fin (n + 0)))] : PauliObs (n + 0)),
      term.2.z ⟨0 + (n - 2) + 1, by omega⟩ = true := by
    refine ⟨(1, pauliZ ⟨n - 1, by omega⟩), by simp, ?_⟩
    have heq : (⟨0 + (n - 2) + 1, by omega⟩ : Fin (n + 0)) = ⟨n - 1, by omega⟩ := by
      ext; simp; omega
    rw [heq]; simp [pauliZ]
  have hsw := (hthSweep2_heisenberg n 0 (n - 2) (by omega) (by omega) _ h0).2
  omega

theorem hthResidualFamily_not_logHeisenbergSplit :
    ¬ LogHeisenbergSplit hthResidualFamily := by
  apply not_log_of_linear_ge4 (k := 2)
  intro n hn
  exact hthResidualFamily_heisenbergActiveSplits_ge hn

/-! ### Pillars 7 & 2 (`LogTreewidth` and `LogCutwidth`) -/

private theorem hthSweep2_touches_all (n : Nat) (hn : 4 ≤ n) (w : Fin (n + 0)) :
    gatesTouch w (hthSweep2 n 0 (n - 2) (by omega)) = true := by
  have haux : ∀ (s f : Nat) (h : s + f + 1 < n) (hf : 0 < f),
      s ≤ w.val → w.val ≤ s + f + 1 →
      gatesTouch w (hthSweep2 n s f h) = true := by
    intro s f
    induction f generalizing s with
    | zero => intro _ hf; omega
    | succ f ih =>
      intro h _ hlo hhi
      show gatesTouch w (hthTof n s (by omega) :: hthSweep2 n (s + 1) f (by omega)) = true
      rw [gatesTouch_cons]
      by_cases hw : w.val ≤ s + 2
      · have ht : CutwidthCore.gateTouches w (hthTof n s (by omega)) = true := by
          simp only [hthTof, CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq,
            Fin.ext_iff]
          omega
        simp [ht]
      · cases f with
        | zero => omega
        | succ f' =>
          have hrec := ih (s + 1) (by omega) (by omega) (by omega) (by omega)
          simp [hrec]
  exact haux 0 (n - 2) (by omega) (by omega) (Nat.zero_le _) (by omega)

private theorem gatesTouch_append_right {m : Nat} (w : Fin m) (l1 l2 : List (QGate m))
    (h2 : gatesTouch w l2 = true) : gatesTouch w (l1 ++ l2) = true := by
  rw [gatesTouch_append, h2, Bool.or_true]

private theorem hthSweep1_getElem_tof (n s f : Nat) (h : s + f + 1 < n)
    (j : Nat) (hj : j < f) :
    (hthSweep1 n s f h)[2 * j]? = some (hthTof n (s + j) (by omega)) := by
  induction j generalizing s f with
  | zero =>
    cases f with
    | zero => omega
    | succ f' => simp [hthSweep1]
  | succ j ih =>
    cases f with
    | zero => omega
    | succ f' =>
      have hrec := ih (s + 1) f' (by omega) (by omega)
      have he : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [he]
      simp only [hthSweep1, List.getElem?_cons_succ]
      have hs : (s + 1) + j = s + (j + 1) := by omega
      simpa [hs] using hrec

private theorem hthSweep1_getElem_h (n s f : Nat) (h : s + f + 1 < n)
    (j : Nat) (hj : j < f) :
    (hthSweep1 n s f h)[2 * j + 1]? = some (hthH n (s + j) (by omega)) := by
  induction j generalizing s f with
  | zero =>
    cases f with
    | zero => omega
    | succ f' => simp [hthSweep1]
  | succ j ih =>
    cases f with
    | zero => omega
    | succ f' =>
      have hrec := ih (s + 1) f' (by omega) (by omega)
      have he : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [he]
      simp only [hthSweep1, List.getElem?_cons_succ]
      have hs : (s + 1) + j = s + (j + 1) := by omega
      simpa [hs] using hrec

private theorem list_foldl_max_ge (l : List Nat) (acc : Nat) :
    acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons y rest ih =>
    obtain ⟨h1, h2⟩ := ih (max acc y)
    refine ⟨Nat.le_trans (Nat.le_max_left acc y) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right acc x) h1
    · exact h2 x hx

private theorem treewidth_ge_workBagAt {n : Nat} (c : QuantumCircuit n) (t : Nat)
    (ht : t < c.gates.length) :
    (workBagAt c t).length ≤ treewidth c := by
  unfold treewidth
  have hmem : (workBagAt c t).length ∈
      (List.range c.gates.length).map (fun i => (workBagAt c i).length) := by
    apply List.mem_map.mpr
    exact ⟨t, List.mem_range.mpr ht, rfl⟩
  exact (list_foldl_max_ge _ 0).2 _ hmem

private theorem stepParents_mem_of_touch {m : Nat} (own : Fin m → Option Nat) (g : QGate m)
    (u : Fin m) (hu : CutwidthCore.gateTouches u g = true) (s : Nat) (hown : own u = some s) :
    s ∈ stepParents own g := by
  rw [mem_stepParents_iff]
  exact ⟨u, hu, hown⟩

private theorem hthGates_getElem_tof (n : Nat) (hn : 4 ≤ n) (j : Nat) (hj : j < n - 2) :
    (hthGates n hn)[2 * j]? = some (hthTof n j (by omega)) := by
  unfold hthGates
  rw [List.getElem?_append_left (by rw [hthSweep1_length]; omega)]
  simpa using hthSweep1_getElem_tof n 0 (n - 2) (by omega) j hj

private theorem hthGates_getElem_h (n : Nat) (hn : 4 ≤ n) (j : Nat) (hj : j < n - 2) :
    (hthGates n hn)[2 * j + 1]? = some (hthH n j (by omega)) := by
  unfold hthGates
  rw [List.getElem?_append_left (by rw [hthSweep1_length]; omega)]
  simpa using hthSweep1_getElem_h n 0 (n - 2) (by omega) j hj

private theorem hthGates_drop_touches (n : Nat) (hn : 4 ≤ n) (t : Nat) (ht : t < 2 * (n - 2))
    (w : Fin (n + 0)) :
    gatesTouch w ((hthGates n hn).drop (t + 1)) = true := by
  unfold hthGates
  rw [List.drop_append_of_le_length (by rw [hthSweep1_length]; omega)]
  exact gatesTouch_append_right w _ _ (hthSweep2_touches_all n hn w)

private theorem gateTouches_hthTof (n k : Nat) (hk : k + 2 < n) (u : Fin (n + 0))
    (hu : u.val = k ∨ u.val = k + 1 ∨ u.val = k + 2) :
    CutwidthCore.gateTouches u (hthTof n k hk) = true := by
  simp only [hthTof, CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
  omega

private theorem ownerAt_succ_eq {n : Nat} (c : QuantumCircuit n) (t : Nat)
    (g : QGate (n + c.ancillas)) (hg : c.gates[t]? = some g) (w : Fin (n + c.ancillas)) :
    ownerAt c (t + 1) w = stepOwner c t (ownerAt c t) g w := by
  simp [ownerAt, hg]

private theorem hthResidualCirc_ownerAt_sweep1 (n : Nat) (hn : 4 ≤ n) (j : Nat) (hj : j < n - 2) :
    ∀ w : Fin (n + (hthResidualCirc n hn).ancillas), w.val ≤ j + 2 →
      ownerAt (hthResidualCirc n hn) (2 * j + 2) w = some (2 * j + 1) := by
  induction j with
  | zero =>
    intro w hw
    have hg0 : (hthResidualCirc n hn).gates[0]? = some (hthTof n 0 (by omega)) :=
      hthGates_getElem_tof n hn 0 (by omega)
    have hg1 : (hthResidualCirc n hn).gates[1]? = some (hthH n 0 (by omega)) :=
      hthGates_getElem_h n hn 0 (by omega)
    have hown1 : ∀ u : Fin (n + (hthResidualCirc n hn).ancillas), u.val ≤ 2 →
        ownerAt (hthResidualCirc n hn) 1 u = some 0 := by
      intro u hu
      rw [show (1 : Nat) = 0 + 1 from rfl, ownerAt_succ_eq (hthResidualCirc n hn) 0 _ hg0]
      unfold stepOwner
      have ht0 : CutwidthCore.gateTouches u (hthTof n 0 (by omega)) = true :=
        gateTouches_hthTof n 0 (by omega) u (by omega)
      have hwp : stepWorkPred (ownerAt (hthResidualCirc n hn) 0) (hthTof n 0 (by omega)) u = true := by
        simp [stepWorkPred, ht0]
      have hgt : gatesTouch u ((hthResidualCirc n hn).gates.drop 1) = true :=
        hthGates_drop_touches n hn 0 (by omega) u
      simp only [List.drop_one] at hgt
      simp [hwp, hgt]
    show ownerAt (hthResidualCirc n hn) 2 w = some 1
    rw [show (2 : Nat) = 1 + 1 from rfl, ownerAt_succ_eq (hthResidualCirc n hn) 1 _ hg1]
    unfold stepOwner
    have h2 : CutwidthCore.gateTouches (⟨2, by omega⟩ : Fin (n + 0)) (hthH n 0 (by omega)) = true := by
      simp [hthH, CutwidthCore.gateTouches]
    have hpar : 0 ∈ stepParents (ownerAt (hthResidualCirc n hn) 1) (hthH n 0 (by omega)) :=
      stepParents_mem_of_touch _ _ ⟨2, by omega⟩ h2 0 (hown1 _ (by simp))
    have hwp : stepWorkPred (ownerAt (hthResidualCirc n hn) 1) (hthH n 0 (by omega)) w = true := by
      simp [stepWorkPred, hown1 w hw, hpar]
    have hgt : gatesTouch w ((hthResidualCirc n hn).gates.drop 2) = true :=
      hthGates_drop_touches n hn 1 (by omega) w
    simp [hwp, hgt]
  | succ j ih =>
    intro w hw
    have hprev := ih (by omega)
    have hgT : (hthResidualCirc n hn).gates[2 * (j + 1)]? = some (hthTof n (j + 1) (by omega)) :=
      hthGates_getElem_tof n hn (j + 1) (by omega)
    have hgH : (hthResidualCirc n hn).gates[2 * (j + 1) + 1]? = some (hthH n (j + 1) (by omega)) :=
      hthGates_getElem_h n hn (j + 1) (by omega)
    have hownT : ∀ u : Fin (n + (hthResidualCirc n hn).ancillas), u.val ≤ j + 3 →
        ownerAt (hthResidualCirc n hn) (2 * (j + 1) + 1) u = some (2 * (j + 1)) := by
      intro u hu
      have heq : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [ownerAt_succ_eq (hthResidualCirc n hn) (2 * (j + 1)) _ hgT]
      unfold stepOwner
      have htouch_j2 : CutwidthCore.gateTouches (⟨j + 2, by omega⟩ : Fin (n + 0))
          (hthTof n (j + 1) (by omega)) = true := by
        simp [hthTof, CutwidthCore.gateTouches]
      have hpar : 2 * j + 1 ∈ stepParents (ownerAt (hthResidualCirc n hn) (2 * (j + 1)))
          (hthTof n (j + 1) (by omega)) :=
        stepParents_mem_of_touch _ _ ⟨j + 2, by omega⟩ htouch_j2 (2 * j + 1)
          (by rw [heq]; exact hprev _ (by simp))
      have hwp : stepWorkPred (ownerAt (hthResidualCirc n hn) (2 * (j + 1)))
          (hthTof n (j + 1) (by omega)) u = true := by
        by_cases hu' : u.val ≤ j + 2
        · simp [stepWorkPred, show ownerAt (hthResidualCirc n hn) (2 * (j + 1)) u = some (2 * j + 1)
            by rw [heq]; exact hprev u hu', hpar]
        · have ht : CutwidthCore.gateTouches u (hthTof n (j + 1) (by omega)) = true :=
            gateTouches_hthTof n (j + 1) (by omega) u (by omega)
          simp [stepWorkPred, ht]
      have hgt : gatesTouch u ((hthResidualCirc n hn).gates.drop (2 * (j + 1) + 1)) = true :=
        hthGates_drop_touches n hn (2 * (j + 1)) (by omega) u
      simp [hwp, hgt]
    show ownerAt (hthResidualCirc n hn) (2 * (j + 1) + 1 + 1) w = some (2 * (j + 1) + 1)
    rw [ownerAt_succ_eq (hthResidualCirc n hn) (2 * (j + 1) + 1) _ hgH]
    unfold stepOwner
    have htouch_j3 : CutwidthCore.gateTouches (⟨j + 3, by omega⟩ : Fin (n + 0))
        (hthH n (j + 1) (by omega)) = true := by
      simp [hthH, CutwidthCore.gateTouches]
    have hparH : 2 * (j + 1) ∈ stepParents (ownerAt (hthResidualCirc n hn) (2 * (j + 1) + 1))
        (hthH n (j + 1) (by omega)) :=
      stepParents_mem_of_touch _ _ ⟨j + 3, by omega⟩ htouch_j3 (2 * (j + 1)) (hownT _ (by simp))
    have hwpH : stepWorkPred (ownerAt (hthResidualCirc n hn) (2 * (j + 1) + 1))
        (hthH n (j + 1) (by omega)) w = true := by
      simp [stepWorkPred, hownT w hw, hparH]
    have hgtH : gatesTouch w ((hthResidualCirc n hn).gates.drop (2 * (j + 1) + 1 + 1)) = true :=
      hthGates_drop_touches n hn (2 * (j + 1) + 1) (by omega) w
    simp [hwpH, hgtH]

/-- **Linear Treewidth Lower Bound:** for every `n ≥ 4`, `treewidth (hthResidualFamily n) ≥ n`. -/
theorem hthResidualFamily_treewidth_ge {n : Nat} (hn : 4 ≤ n) :
    n ≤ treewidth (hthResidualFamily n) := by
  rw [hthResidualFamily_of_ge hn]
  let t := 2 * (n - 3) + 1
  have ht_lt : t < (hthResidualCirc n hn).gates.length := by
    have : (hthResidualCirc n hn).gates.length = 3 * (n - 2) := by
      simp only [hthResidualCirc, hthGates, List.length_append, hthSweep1_length, hthSweep2_length]
      omega
    omega
  have hge := treewidth_ge_workBagAt (hthResidualCirc n hn) t ht_lt
  have hg : (hthResidualCirc n hn).gates[t]? = some (hthH n (n - 3) (by omega)) :=
    hthGates_getElem_h n hn (n - 3) (by omega)
  have hlt_own : ∀ k (u : Fin (n + 0)) s, ownerAt (hthResidualCirc n hn) k u = some s → s < k := by
    intro k
    induction k with
    | zero => intro u s h; simp [ownerAt] at h
    | succ k ih =>
      intro u s h
      simp only [ownerAt] at h
      cases hgk : (hthResidualCirc n hn).gates[k]? with
      | none => rw [hgk] at h; exact Nat.lt_succ_of_lt (ih u s h)
      | some g =>
        rw [hgk] at h
        simp only [stepOwner] at h
        split at h
        · split at h
          · cases h; omega
          · cases h
        · exact Nat.lt_succ_of_lt (ih u s h)
  have hwp_all : ∀ w : Fin (n + (hthResidualCirc n hn).ancillas),
      stepWorkPred (ownerAt (hthResidualCirc n hn) t) (hthH n (n - 3) (by omega)) w = true := by
    intro w
    have hw : w.val ≤ (n - 3) + 2 := by
      have hlt : w.val < n := by simpa [hthResidualCirc] using w.isLt
      omega
    have hstep : ownerAt (hthResidualCirc n hn) (t + 1) w = some t :=
      hthResidualCirc_ownerAt_sweep1 n hn (n - 3) (by omega) w hw
    rw [ownerAt_succ_eq (hthResidualCirc n hn) t _ hg] at hstep
    unfold stepOwner at hstep
    cases hwp : stepWorkPred (ownerAt (hthResidualCirc n hn) t) (hthH n (n - 3) (by omega)) w with
    | true => rfl
    | false =>
      simp only [hwp, Bool.false_eq_true, ↓reduceIte] at hstep
      have := hlt_own t w t hstep
      omega
  have hlen : (workBagAt (hthResidualCirc n hn) t).length = n := by
    unfold workBagAt
    rw [hg]
    dsimp only
    unfold stepWorkBag
    rw [List.filter_eq_self.mpr (fun w _ => hwp_all w), List.length_finRange]
    rfl
  omega

/-- **Linear Cutwidth Lower Bound:** for every `n ≥ 4`, `cutwidth (hthResidualFamily n) ≥ n`. -/
theorem hthResidualFamily_cutwidth_ge {n : Nat} (hn : 4 ≤ n) :
    n ≤ cutwidth (hthResidualFamily n) :=
  Nat.le_trans (hthResidualFamily_treewidth_ge hn) (treewidth_le_cutwidth (hthResidualFamily n))

theorem hthResidualFamily_not_logTreewidth :
    ¬ LogTreewidth hthResidualFamily := by
  apply not_log_of_linear_ge4 (k := 0)
  intro n hn
  simpa using hthResidualFamily_treewidth_ge hn

theorem hthResidualFamily_not_logCutwidth :
    ¬ LogCutwidth hthResidualFamily :=
  fun h => hthResidualFamily_not_logTreewidth (logTreewidth_of_logCutwidth h)

/-! ### Part B Capstone: Simultaneous Escape of All 7 Pillars (+ `SplitLogToffoli`, `LogHadamard`) -/

/-- `hthResidualFamily` escapes the entire 7-pillar union before normalization. -/
theorem hthResidualFamily_not_inAnySevenPillar :
    ¬ InAnySevenPillar hthResidualFamily := by
  rintro (h | h | h | h | h | h | h)
  · exact hthResidualFamily_not_logStabSplit h
  · exact hthResidualFamily_not_logCutwidth h
  · exact hthResidualFamily_not_isMatchgateFamily h
  · exact hthResidualFamily_not_isSymSubspaceFamily h
  · exact hthResidualFamily_not_logHeisenbergSplit h
  · exact hthResidualFamily_not_isExcitationFamily h
  · exact hthResidualFamily_not_logTreewidth h

/-- `hthResidualFamily` escapes the entire 7-pillar union (plus `SplitLogToffoli` and
    `LogHadamard`) **after** `normalizeConeTableau`. -/
theorem hthResidualFamily_normalized_escapes_all :
    ¬ InAnySevenPillar (fun n => normalizeConeTableau (hthResidualFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeTableau (hthResidualFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeTableau (hthResidualFamily n)) := by
  have heq : (fun n => normalizeConeTableau (hthResidualFamily n)) = hthResidualFamily :=
    funext normalizeConeTableau_hthResidualFamily
  rw [heq]
  exact ⟨hthResidualFamily_not_inAnySevenPillar,
         hthResidualFamily_not_splitLogToffoli,
         hthResidualFamily_not_logHadamard⟩

/-- **Linear / super-logarithmic parameter growth:** for every bound `B : Nat`, there exists
    `n` such that `c := normalizeConeTableau (hthResidualFamily n)` exceeds `B` on every
    quantitative simulation parameter and violates all structural pillar predicates.
    For `n ≥ 4`, `hthResidualFamily` uses `2 * (n - 2)` Toffoli gates and `n - 2` Hadamard
    gates, i.e. `Θ(n)` and super-logarithmic growth, escaping every `O(log n)` bound and
    every `O(1)` bound. -/
theorem hthResidualFamily_escapes_any_bound (B : Nat) :
    ∃ n : Nat,
      let c := normalizeConeTableau (hthResidualFamily n)
      B < toffoliCount c.gates ∧
      B < hCount c.gates ∧
      B < postHToffoliCount c ∧
      B < heisenbergActiveSplits c ∧
      B < treewidth c ∧
      B < cutwidth c ∧
      B < hthAlternationCount c.gates ∧
      ¬ MatchgateCore.IsMatchgateCircuit c ∧
      ¬ SymSubspaceCore.IsSymSubspaceCircuit c ∧
      ¬ ExcitationCore.IsExcitationCircuit c ∧
      (∃ br ∈ condBranches c (safeSplitWires c), B < toffoliCount br.gates) := by
  refine ⟨B + 6, ?_⟩
  dsimp only
  rw [normalizeConeTableau_hthResidualFamily]
  have hn4 : 4 ≤ B + 6 := by omega
  have hn6 : 6 ≤ B + 6 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hthResidualFamily_toffoliCount hn4]; omega
  · rw [hthResidualFamily_hCount hn4]; omega
  · rw [hthResidualFamily_postHToffoliCount hn4]; omega
  · have := hthResidualFamily_heisenbergActiveSplits_ge hn4; omega
  · have := hthResidualFamily_treewidth_ge hn4; omega
  · have := hthResidualFamily_cutwidth_ge hn4; omega
  · have := hthResidualFamily_alternationCount_ge hn4; omega
  · exact hthResidualFamily_not_matchgate hn4
  · exact hthResidualFamily_not_symSubspace hn6
  · exact hthResidualFamily_not_excitation hn4
  · refine ⟨hthResidualFamily (B + 6), ?_, ?_⟩
    · rw [hthResidualFamily_safeSplitWires_empty hn4]; exact mem_condBranches_nil _
    · rw [hthResidualFamily_toffoliCount hn4]; omega

/-! ## Part C: Formal Oracle-Relativization Barrier (Exact Dyadic `H–Oracle–H` vs. Classical Queries) -/

/-- All-zero `n`-bit vector `0^n`. -/
def zeroBits : (n : Nat) → Bits n
  | 0 => .nil
  | n + 1 => .cons false (zeroBits n)

/-- Mod-2 inner product `x · y` on `Bits n`. -/
def dotBits : {n : Nat} → Bits n → Bits n → Bool
  | 0, .nil, .nil => false
  | _ + 1, .cons a x, .cons b y => xor (a && b) (dotBits x y)

/-- Exact signed sum over all `2^n` computational basis states. -/
def sumOverInt : (n : Nat) → (Bits n → Int) → Int
  | 0, f => f .nil
  | n + 1, f =>
    sumOverInt n (fun bs => f (.cons false bs)) +
    sumOverInt n (fun bs => f (.cons true bs))

/-- Exhaustive duplicate-free list of all `2^n` bit vectors in `Bits n`. -/
def allBits : (n : Nat) → List (Bits n)
  | 0 => [.nil]
  | n + 1 => (allBits n).map (.cons false) ++ (allBits n).map (.cons true)

/-- Exact phase oracle `O_f |x⟩ = (-1)^{f(x)} |x⟩` in `PvsBQP.QState`. -/
def applyPhaseOracle {n : Nat} (f : Bits n → Bool) (st : QState n) : QState n where
  amp := fun bs => if f bs then -st.amp bs else st.amp bs
  hadamards := st.hadamards

/-- Exact bit oracle `U_f |y, x⟩ = |y ⊕ f(x), x⟩` on `n + 1` qubits (wire 0 is target). -/
def applyBitOracle {n : Nat} (f : Bits n → Bool) (st : QState (n + 1)) : QState (n + 1) where
  amp := fun bs =>
    match bs with
    | .cons y x => if f x then st.amp (.cons (!y) x) else st.amp (.cons y x)
  hadamards := st.hadamards

/-- **Exact Phase Kickback:** applying the bit oracle `U_f` to `|−⟩ ⊗ |ψ⟩` applies
    `applyPhaseOracle f` to `|ψ⟩` while leaving the `|−⟩` ancilla unchanged. -/
theorem phase_kickback_exact {n : Nat} (f : Bits n → Bool) (st : QState n) :
    let minusTensor : QState (n + 1) :=
      { amp := fun bs => match bs with | .cons y x => if y then -st.amp x else st.amp x
        hadamards := st.hadamards + 1 }
    (applyBitOracle f minusTensor).amp =
      fun bs => match bs with
        | .cons y x => if y then -(applyPhaseOracle f st).amp x else (applyPhaseOracle f st).amp x := by
  funext bs
  cases bs with
  | cons y x =>
    cases y <;> cases hfx : f x <;> simp [applyBitOracle, applyPhaseOracle, hfx]

/-- `n`-qubit transversal Hadamard layer `H^⊗n`. -/
def hadamardLayer (n : Nat) : List (QGate n) :=
  (List.finRange n).map QGate.h

/-- 1-query quantum `H^⊗n · O_f · H^⊗n |0^n⟩` state. -/
def hOracleHState (n : Nat) (f : Bits n → Bool) : QState n :=
  evalQGates (hadamardLayer n)
    (applyPhaseOracle f (evalQGates (hadamardLayer n) (basisState (zeroBits n))))

private def liftSuccGate {n : Nat} : QGate n → QGate (n + 1)
  | .h t => .h t.succ
  | .x t => .x t.succ
  | .cnot c t h => .cnot c.succ t.succ (fun heq => h (Fin.succ_inj.mp heq))
  | .toffoli a b t ha hb => .toffoli a.succ b.succ t.succ
      (fun heq => ha (Fin.succ_inj.mp heq)) (fun heq => hb (Fin.succ_inj.mp heq))

private theorem evalQGates_cons_eq {m : Nat} (g : QGate m) (rest : List (QGate m)) (st : QState m) :
    evalQGates (g :: rest) st = evalQGates rest (applyQGate g st) := rfl

private theorem lift_h_evalQGates {n : Nat} (gs : List (QGate n)) (st : QState (n + 1))
    (b : Bool) (x : Bits n) :
    (evalQGates (gs.map liftSuccGate) st).amp (.cons b x) =
    (evalQGates gs { amp := fun u => st.amp (.cons b u), hadamards := st.hadamards }).amp x := by
  induction gs generalizing st with
  | nil => rfl
  | cons g rest ih =>
    rw [List.map_cons, evalQGates_cons_eq, evalQGates_cons_eq]
    rw [ih (applyQGate (liftSuccGate g) st)]
    congr 1
    cases g with
    | h t => rfl
    | x t => rfl
    | cnot c t h => rfl
    | toffoli a b t ha hb => rfl

private theorem hadamardLayer_succ (n : Nat) :
    hadamardLayer (n + 1) =
      .h ⟨0, Nat.zero_lt_succ n⟩ :: (hadamardLayer n).map liftSuccGate := by
  unfold hadamardLayer
  rw [List.finRange_succ, List.map_cons, List.map_map, List.map_map]
  rfl

private theorem evalQGates_hadamardLayer_hadamards (n : Nat) (st : QState n) :
    (evalQGates (hadamardLayer n) st).hadamards = st.hadamards + n := by
  have hlen : ∀ (gs : List (QGate n)) (s : QState n),
      (∀ g ∈ gs, ∃ t, g = .h t) → (evalQGates gs s).hadamards = s.hadamards + gs.length := by
    intro gs
    induction gs with
    | nil => intro s _; simp [evalQGates]
    | cons g rest ih =>
      intro s hall
      obtain ⟨t, rfl⟩ := hall g (List.mem_cons_self ..)
      rw [evalQGates_cons_eq]
      have h1 := ih (applyQGate (.h t) s) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have h2 : (applyQGate (.h t) s).hadamards = s.hadamards + 1 := rfl
      rw [h2] at h1
      simp only [List.length_cons]
      omega
  rw [hlen (hadamardLayer n) st (fun g hg => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg; exact ⟨t, rfl⟩)]
  simp [hadamardLayer]

private theorem sumOverInt_add {n : Nat} (f g : Bits n → Int) :
    sumOverInt n (fun x => f x + g x) = sumOverInt n f + sumOverInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumOverInt, ih]
    omega

private theorem sumOverInt_sub {n : Nat} (f g : Bits n → Int) :
    sumOverInt n (fun x => f x - g x) = sumOverInt n f - sumOverInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumOverInt, ih]
    omega

private theorem sumOverInt_congr {n : Nat} {f g : Bits n → Int} (h : ∀ x, f x = g x) :
    sumOverInt n f = sumOverInt n g := by
  induction n with
  | zero => exact h .nil
  | succ n ih =>
    simp only [sumOverInt, ih (fun x => h (.cons false x)), ih (fun x => h (.cons true x))]

/-- Exact Walsh–Hadamard transform of `evalQGates (hadamardLayer n)`. -/
theorem evalQGates_hadamardLayer_amp (n : Nat) (st : QState n) (y : Bits n) :
    (evalQGates (hadamardLayer n) st).amp y =
      sumOverInt n (fun x => if dotBits x y then -st.amp x else st.amp x) := by
  induction n with
  | zero =>
    cases y
    simp [hadamardLayer, evalQGates, sumOverInt, dotBits]
  | succ n ih =>
    cases y with
    | cons b yr =>
      rw [hadamardLayer_succ, evalQGates_cons_eq, lift_h_evalQGates, ih]
      simp only [applyQGate, Bits.get, Bits.set, sumOverInt]
      cases b with
      | false =>
        rw [← sumOverInt_add]
        apply sumOverInt_congr
        intro x
        cases hd : dotBits x yr <;> simp [dotBits, hd] <;> omega
      | true =>
        rw [← sumOverInt_add]
        apply sumOverInt_congr
        intro x
        cases hd : dotBits x yr <;> simp [dotBits, hd] <;> omega

private theorem sumOverInt_zero (m : Nat) : sumOverInt m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumOverInt, ih]

private theorem evalQGates_hadamardLayer_zeroBits (n : Nat) (x : Bits n) :
    (evalQGates (hadamardLayer n) (basisState (zeroBits n))).amp x = 1 := by
  rw [evalQGates_hadamardLayer_amp]
  induction n with
  | zero => cases x; simp [sumOverInt, dotBits, basisState, zeroBits]
  | succ n ih =>
    cases x with
    | cons b xr =>
      rw [sumOverInt]
      have hzero : sumOverInt n (fun bs =>
          if dotBits (.cons true bs) (.cons b xr) then
            -(basisState (zeroBits (n + 1))).amp (.cons true bs)
          else (basisState (zeroBits (n + 1))).amp (.cons true bs)) = 0 := by
        rw [sumOverInt_congr (g := fun _ => 0) (fun u => by simp [basisState, zeroBits])]
        exact sumOverInt_zero n
      rw [hzero, Int.add_zero]
      have hleft : sumOverInt n (fun bs =>
          if dotBits (.cons false bs) (.cons b xr) then
            -(basisState (zeroBits (n + 1))).amp (.cons false bs)
          else (basisState (zeroBits (n + 1))).amp (.cons false bs)) =
          sumOverInt n (fun bs =>
            if dotBits bs xr then -(basisState (zeroBits n)).amp bs
            else (basisState (zeroBits n)).amp bs) := by
        apply sumOverInt_congr
        intro u
        simp [dotBits, basisState, zeroBits]
      rw [hleft]
      exact ih xr

/-- **Exact 1-Query `H–Oracle–H` Amplitude Formula:**
    `(hOracleHState n f).amp y = ∑_x (-1)^{f(x) ⊕ (x · y)}` with `hadamards = 2 * n`. -/
theorem hOracleH_amp (n : Nat) (f : Bits n → Bool) (y : Bits n) :
    (hOracleHState n f).amp y =
      sumOverInt n (fun x => if xor (f x) (dotBits x y) then -1 else 1) ∧
    (hOracleHState n f).hadamards = 2 * n := by
  constructor
  · unfold hOracleHState
    rw [evalQGates_hadamardLayer_amp]
    apply sumOverInt_congr
    intro x
    simp only [applyPhaseOracle, evalQGates_hadamardLayer_zeroBits]
    cases f x <;> cases dotBits x y <;> simp
  · unfold hOracleHState
    rw [evalQGates_hadamardLayer_hadamards]
    simp only [applyPhaseOracle]
    rw [evalQGates_hadamardLayer_hadamards]
    simp [basisState]
    omega

/-! ### Classical Adaptive Query Decision Trees -/

/-- Deterministic adaptive classical query algorithm (decision tree) on `Bits n → Bool`. -/
inductive QueryTree (n : Nat) (α : Type) where
  | leaf (ans : α)
  | query (x : Bits n) (onFalse onTrue : QueryTree n α)

/-- Evaluation of a classical query tree on oracle `f : Bits n → Bool`. -/
def QueryTree.eval {n : Nat} {α : Type} : QueryTree n α → (Bits n → Bool) → α
  | .leaf a, _ => a
  | .query x onF onT, f => if f x then onT.eval f else onF.eval f

/-- Worst-case query depth of a classical query tree. -/
def QueryTree.depth {n : Nat} {α : Type} : QueryTree n α → Nat
  | .leaf _ => 0
  | .query _ onF onT => 1 + max onF.depth onT.depth

/-- List of inputs queried along the execution path on oracle `f`. -/
def QueryTree.trace {n : Nat} {α : Type} : QueryTree n α → (Bits n → Bool) → List (Bits n)
  | .leaf _, _ => []
  | .query x onF onT, f => x :: (if f x then onT.trace f else onF.trace f)

/-- List of all leaf outputs of a query tree. -/
def QueryTree.leaves {n : Nat} {α : Type} : QueryTree n α → List α
  | .leaf a => [a]
  | .query _ onF onT => onF.leaves ++ onT.leaves

private theorem QueryTree.trace_length_le {n : Nat} {α : Type}
    (t : QueryTree n α) (f : Bits n → Bool) :
    (t.trace f).length ≤ t.depth := by
  induction t with
  | leaf _ => simp [trace, depth]
  | query x onF onT ihF ihT =>
    simp only [trace, depth, List.length_cons]
    cases hfx : f x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have := Nat.le_max_left onF.depth onT.depth; omega
    · have := Nat.le_max_right onF.depth onT.depth; omega

private theorem QueryTree.eval_eq_of_agree {n : Nat} {α : Type}
    (t : QueryTree n α) (f g : Bits n → Bool)
    (hagree : ∀ x ∈ t.trace f, g x = f x) :
    t.eval g = t.eval f := by
  induction t with
  | leaf _ => rfl
  | query x onF onT ihF ihT =>
    have hx : g x = f x := hagree x (by simp [trace])
    simp only [eval, hx]
    cases hfx : f x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ihF (fun y hy => hagree y (by simp [trace, hfx, hy]))
    · exact ihT (fun y hy => hagree y (by simp [trace, hfx, hy]))

private theorem QueryTree.eval_mem_leaves {n : Nat} {α : Type}
    (t : QueryTree n α) (f : Bits n → Bool) :
    t.eval f ∈ t.leaves := by
  induction t with
  | leaf a => simp [eval, leaves]
  | query x onF onT ihF ihT =>
    simp only [eval, leaves, List.mem_append]
    cases f x <;> simp [ihF, ihT]

private theorem QueryTree.leaves_length_le {n : Nat} {α : Type} (t : QueryTree n α) :
    t.leaves.length ≤ 2 ^ t.depth := by
  induction t with
  | leaf _ => simp [leaves, depth]
  | query _ onF onT ihF ihT =>
    simp only [leaves, depth, List.length_append]
    have h1 : 2 ^ onF.depth ≤ 2 ^ max onF.depth onT.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h2 : 2 ^ onT.depth ≤ 2 ^ max onF.depth onT.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have h3 : 2 ^ (1 + max onF.depth onT.depth) = 2 * 2 ^ max onF.depth onT.depth := by
      rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    omega

/-! ### Helper Properties of `allBits` & `sumOver` -/

private theorem allBits_length (n : Nat) : (allBits n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allBits, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

private theorem mem_allBits {n : Nat} (x : Bits n) : x ∈ allBits n := by
  induction x with
  | nil => simp [allBits]
  | cons b r ih =>
    cases b <;> simp [allBits, ih]

private theorem nodup_map_cons {n : Nat} (b : Bool) {l : List (Bits n)} (hl : l.Nodup) :
    (l.map (Bits.cons b)).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hxs⟩
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    cases heq
    exact hx hy

private theorem allBits_nodup (n : Nat) : (allBits n).Nodup := by
  induction n with
  | zero => simp [allBits]
  | succ n ih =>
    simp only [allBits, List.nodup_append]
    refine ⟨nodup_map_cons false ih, nodup_map_cons true ih, ?_⟩
    intro x hx y hy heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    cases heq

private theorem sumOver_eq_sum_allBits {n : Nat} (g : Bits n → Nat) :
    sumOver n g = ((allBits n).map g).sum := by
  induction n with
  | zero => simp [sumOver, allBits]
  | succ n ih =>
    simp only [sumOver, allBits, List.map_append, List.sum_append, List.map_map, ih]
    rfl

private theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α]
    {a : α} {s : List α} (hs : s.Nodup) : a ∉ s.erase a := by
  induction s with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hb, hbs⟩ := List.nodup_cons.mp hs
    by_cases hba : b = a
    · subst hba; simpa using hb
    · rw [List.erase_cons_tail (by simp [hba])]
      intro hm
      rcases List.mem_cons.mp hm with rfl | hr
      · exact hba rfl
      · exact ih hbs hr

private theorem list_sum_ite_mem_of_nodup {α : Type} [DecidableEq α]
    (l s : List α) (hl : l.Nodup) (hsub : ∀ x ∈ s, x ∈ l) (hs : s.Nodup) :
    (l.map (fun x => if decide (x ∈ s) then 1 else 0)).sum = s.length := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons y _ => exact absurd (hsub y (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.sum_cons]
    by_cases has : a ∈ s
    · simp only [has, decide_true, ↓reduceIte]
      have hsub' : ∀ x ∈ s.erase a, x ∈ rest := by
        intro x hx
        have hne : x ≠ a := fun h => not_mem_erase_of_nodup hs (h ▸ hx)
        rcases List.mem_cons.mp (hsub x (List.mem_of_mem_erase hx)) with rfl | hr
        · exact absurd rfl hne
        · exact hr
      have hrec := ih (s.erase a) hrest hsub' (hs.erase a)
      have heq_map : rest.map (fun x => if decide (x ∈ s) then 1 else 0) =
          rest.map (fun x => if decide (x ∈ s.erase a) then 1 else 0) := by
        apply List.map_congr_left
        intro x hx
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        simp [List.mem_erase_of_ne hne]
      rw [heq_map, hrec, List.length_erase_of_mem has]
      have hpos : 0 < s.length := List.length_pos_of_mem has
      omega
    · simp only [has, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      apply ih s hrest _ hs
      intro x hx
      rcases List.mem_cons.mp (hsub x hx) with rfl | hr
      · exact absurd hx has
      · exact hr

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    (l s : List α) (hl : l.Nodup) (hsub : ∀ x ∈ l, x ∈ s) :
    l.length ≤ s.length := by
  induction l generalizing s with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
    have has : a ∈ s := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ rest, x ∈ s.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have h1 := ih (s.erase a) hrest hsub'
    rw [List.length_erase_of_mem has] at h1
    have hpos : 0 < s.length := List.length_pos_of_mem has
    simp only [List.length_cons]
    omega

private theorem exists_not_mem_of_length_lt {α : Type} [DecidableEq α]
    (l s : List α) (hl : l.Nodup) (hlt : s.length < l.length) :
    ∃ x ∈ l, x ∉ s := by
  by_contra hall
  have hsub : ∀ x ∈ l, x ∈ s := by
    intro x hx
    by_contra hns
    exact hall ⟨x, hx, hns⟩
  have hle := nodup_length_le_of_subset l s hl hsub
  omega

private theorem filter_not_mem_erase {α : Type} [DecidableEq α]
    (l : List α) (a : α) (rest : List α) (hl : l.Nodup) :
    l.filter (fun x => !decide (x ∈ a :: rest)) =
      (l.filter (fun x => !decide (x ∈ rest))).erase a := by
  induction l with
  | nil => rfl
  | cons b bs ihb =>
    obtain ⟨hb, hbs⟩ := List.nodup_cons.mp hl
    by_cases hbr : b ∈ rest
    · have h1 : (!decide (b ∈ a :: rest)) = false := by simp [hbr]
      have h2 : (!decide (b ∈ rest)) = false := by simp [hbr]
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact ihb hbs
    · by_cases hba : b = a
      · subst hba
        have h1 : (!decide (b ∈ b :: rest)) = false := by simp
        have h2 : (!decide (b ∈ rest)) = true := by simp [hbr]
        simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.erase_cons_head]
        apply List.filter_congr
        intro x hx
        have hne : x ≠ b := fun h => hb (h ▸ hx)
        simp [hne]
      · have h1 : (!decide (b ∈ a :: rest)) = true := by simp [hba, hbr]
        have h2 : (!decide (b ∈ rest)) = true := by simp [hbr]
        simp only [List.filter_cons, h1, h2, ↓reduceIte]
        rw [List.erase_cons_tail (by simp [hba]), ihb hbs]

private theorem filter_not_mem_length_ge {α : Type} [DecidableEq α]
    (l q : List α) (hl : l.Nodup) :
    l.length - q.length ≤ (l.filter (fun x => !decide (x ∈ q))).length := by
  induction q generalizing l with
  | nil =>
    have : l.filter (fun x => !decide (x ∈ ([] : List α))) = l := by
      apply List.filter_eq_self.mpr; intro _ _; simp
    rw [this]; simp
  | cons a rest ih =>
    have hsplit : (l.filter (fun x => !decide (x ∈ a :: rest))).length +
        (if a ∈ l.filter (fun x => !decide (x ∈ rest)) then 1 else 0) =
        (l.filter (fun x => !decide (x ∈ rest))).length := by
      rw [filter_not_mem_erase l a rest hl]
      by_cases ha : a ∈ l.filter (fun x => !decide (x ∈ rest))
      · simp only [ha, ↓reduceIte, List.length_erase_of_mem ha]
        have hpos : 0 < (l.filter (fun x => !decide (x ∈ rest))).length :=
          List.length_pos_of_mem ha
        omega
      · simp [ha, List.erase_of_not_mem ha]
    have hrec := ih l hl
    simp only [List.length_cons]
    split at hsplit <;> omega

/-! ### Part C.1: Deutsch–Jozsa Exponential Query Barrier (`1` vs. `≥ 2^(n-1) + 1`) -/

/-- A Boolean oracle `f : Bits n → Bool` is constant. -/
def IsConstant {n : Nat} (f : Bits n → Bool) : Prop :=
  ∀ x y : Bits n, f x = f y

/-- A Boolean oracle `f : Bits n → Bool` is balanced (`2^(n - 1)` true inputs). -/
def IsBalanced {n : Nat} (f : Bits n → Bool) : Prop :=
  sumOver n (fun x => if f x then 1 else 0) = 2 ^ (n - 1)

private theorem dotBits_zeroBits {n : Nat} (x : Bits n) : dotBits x (zeroBits n) = false := by
  induction x with
  | nil => rfl
  | cons b r ih => simp [dotBits, zeroBits, ih]

private theorem sumOverInt_const (n : Nat) (c : Int) :
    sumOverInt n (fun _ => c) = ((2 ^ n : Nat) : Int) * c := by
  induction n with
  | zero => simp [sumOverInt]
  | succ n ih =>
    simp only [sumOverInt, ih, Nat.pow_succ, Int.natCast_mul]
    have h2 : ((2 ^ n : Nat) : Int) * (2 : Int) * c =
        ((2 ^ n : Nat) : Int) * c + ((2 ^ n : Nat) : Int) * c := by
      rw [Int.mul_assoc, Int.mul_comm (2 : Int) c, ← Int.mul_assoc]
      omega
    exact h2.symm

private theorem sumOverInt_pm1_eq_sumOver {n : Nat} (f : Bits n → Bool) :
    sumOverInt n (fun x => if f x then (-1 : Int) else 1) =
      ((2 ^ n : Nat) : Int) - 2 * ((sumOver n (fun x => if f x then 1 else 0) : Nat) : Int) := by
  induction n with
  | zero =>
    cases hf : f .nil <;> simp [sumOverInt, sumOver, hf]
  | succ n ih =>
    simp only [sumOverInt, sumOver, ih (fun x => f (.cons false x)),
      ih (fun x => f (.cons true x)), Nat.pow_succ, Int.natCast_mul, Int.natCast_add]
    omega

/-- **Deutsch–Jozsa Quantum Constant Case (Exact Prob 1):**
    On any constant oracle, 1 quantum `H–Oracle–H` query yields `|0^n⟩` with exact probability 1. -/
theorem dj_quantum_constant_exact {n : Nat} {f : Bits n → Bool} (hf : IsConstant f) :
    ((hOracleHState n f).amp (zeroBits n)).natAbs ^ 2 = 2 ^ (hOracleHState n f).hadamards := by
  obtain ⟨hamp, hhad⟩ := hOracleH_amp n f (zeroBits n)
  rw [hamp, hhad]
  have hcongr : sumOverInt n (fun x => if xor (f x) (dotBits x (zeroBits n)) then (-1 : Int) else 1) =
      sumOverInt n (fun _ => if f (zeroBits n) then (-1 : Int) else 1) := by
    apply sumOverInt_congr
    intro x
    rw [dotBits_zeroBits, Bool.xor_false, hf x (zeroBits n)]
  rw [hcongr, sumOverInt_const]
  cases f (zeroBits n)
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_one, Int.natAbs_natCast]
    rw [Nat.pow_two, ← Nat.pow_add, show n + n = 2 * n by omega]
  · simp only [↓reduceIte, Int.mul_neg, Int.mul_one, Int.natAbs_neg, Int.natAbs_natCast]
    rw [Nat.pow_two, ← Nat.pow_add, show n + n = 2 * n by omega]

/-- **Deutsch–Jozsa Quantum Balanced Case (Exact Prob 0):**
    On any balanced oracle (`n ≥ 1`), 1 quantum `H–Oracle–H` query has amplitude 0 on `|0^n⟩`. -/
theorem dj_quantum_balanced_exact {n : Nat} (hn : 1 ≤ n) {f : Bits n → Bool} (hf : IsBalanced f) :
    (hOracleHState n f).amp (zeroBits n) = 0 := by
  obtain ⟨hamp, _⟩ := hOracleH_amp n f (zeroBits n)
  rw [hamp]
  have hcongr : sumOverInt n (fun x => if xor (f x) (dotBits x (zeroBits n)) then (-1 : Int) else 1) =
      sumOverInt n (fun x => if f x then (-1 : Int) else 1) := by
    apply sumOverInt_congr; intro x; rw [dotBits_zeroBits, Bool.xor_false]
  rw [hcongr, sumOverInt_pm1_eq_sumOver, hf]
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  rw [h2, Int.natCast_mul]
  omega

/-- **Deutsch–Jozsa Classical Exponential Query Lower Bound:**
    Any deterministic classical query algorithm of depth `≤ 2^(n - 1)` outputs the same answer
    on some constant oracle and some balanced oracle. -/
theorem dj_classical_query_lower_bound {n : Nat} (hn : 1 ≤ n)
    (t : QueryTree n Bool) (hd : t.depth ≤ 2 ^ (n - 1)) :
    ∃ (f_const f_bal : Bits n → Bool),
      IsConstant f_const ∧ IsBalanced f_bal ∧ t.eval f_const = t.eval f_bal := by
  let f_const : Bits n → Bool := fun _ => false
  let Q := t.trace f_const
  have hQlen : Q.length ≤ 2 ^ (n - 1) := Nat.le_trans (t.trace_length_le f_const) hd
  let S := (allBits n).filter (fun x => !decide (x ∈ Q))
  have h2 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.pow_succ]; omega
  have hSlen : 2 ^ (n - 1) ≤ S.length := by
    have hge := filter_not_mem_length_ge (allBits n) Q (allBits_nodup n)
    rw [allBits_length] at hge
    change 2 ^ (n - 1) ≤ ((allBits n).filter (fun x => !decide (x ∈ Q))).length
    omega
  let T := S.take (2 ^ (n - 1))
  let f_bal : Bits n → Bool := fun x => decide (x ∈ T)
  refine ⟨f_const, f_bal, fun _ _ => rfl, ?_, ?_⟩
  · unfold IsBalanced
    rw [sumOver_eq_sum_allBits]
    have hTnodup : T.Nodup :=
      ((allBits_nodup n).filter _).sublist (List.take_sublist _ _)
    have hTsub : ∀ x ∈ T, x ∈ allBits n := fun x _ => mem_allBits x
    have hsum := list_sum_ite_mem_of_nodup (allBits n) T (allBits_nodup n) hTsub hTnodup
    have hTlen : T.length = 2 ^ (n - 1) := by
      rw [List.length_take]; omega
    change ((allBits n).map (fun x => if decide (x ∈ T) = true then 1 else 0)).sum = 2 ^ (n - 1)
    rw [← hTlen]
    simpa using hsum
  · symm
    apply t.eval_eq_of_agree f_const f_bal
    intro x hx
    have hnotT : x ∉ T := by
      intro hxT
      have hxS : x ∈ S := List.mem_of_mem_take hxT
      have hnotQ := (List.mem_filter.mp hxS).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnotQ
      exact hnotQ hx
    simp [f_bal, f_const, hnotT]

/-- **Relativized Exponential Barrier (Deutsch–Jozsa):**
    No deterministic classical query algorithm of depth `≤ 2^(n - 1)` solves Deutsch–Jozsa,
    whereas 1 quantum `H–Oracle–H` query solves it with exact 1/0 probability. -/
theorem dj_relativized_exponential_barrier {n : Nat} (hn : 1 ≤ n) :
    (∀ f : Bits n → Bool, IsConstant f →
      ((hOracleHState n f).amp (zeroBits n)).natAbs ^ 2 = 2 ^ (hOracleHState n f).hadamards) ∧
    (∀ f : Bits n → Bool, IsBalanced f →
      (hOracleHState n f).amp (zeroBits n) = 0) ∧
    (∀ t : QueryTree n Bool, t.depth ≤ 2 ^ (n - 1) →
      ¬ (∀ f : Bits n → Bool, (IsConstant f → t.eval f = true) ∧
                              (IsBalanced f → t.eval f = false))) := by
  refine ⟨fun _ hf => dj_quantum_constant_exact hf,
          fun _ hf => dj_quantum_balanced_exact hn hf,
          fun t hd hsol => ?_⟩
  obtain ⟨fc, fb, hfc, hfb, heq⟩ := dj_classical_query_lower_bound hn t hd
  have h1 := (hsol fc).1 hfc
  have h2 := (hsol fb).2 hfb
  rw [h1, h2] at heq
  cases heq

/-! ### Part C.2: Bernstein–Vazirani Query Barrier (`1` vs. `≥ n`) -/

/-- Bernstein–Vazirani linear phase oracle `f_s(x) = s · x`. -/
def bvOracle {n : Nat} (s : Bits n) : Bits n → Bool :=
  fun x => dotBits s x

private theorem bv_sum_orthogonal : ∀ (n : Nat) (s y : Bits n),
    sumOverInt n (fun x => if xor (dotBits s x) (dotBits x y) then (-1 : Int) else 1) =
      if y = s then ((2 ^ n : Nat) : Int) else 0
  | 0, .nil, .nil => by simp [sumOverInt, dotBits]
  | n + 1, .cons b sr, .cons c yr => by
    simp only [sumOverInt, dotBits]
    have hfalse : sumOverInt n (fun u =>
        if xor (xor (b && false) (dotBits sr u)) (xor (false && c) (dotBits u yr))
        then (-1 : Int) else 1) =
        sumOverInt n (fun u => if xor (dotBits sr u) (dotBits u yr) then (-1 : Int) else 1) := by
      apply sumOverInt_congr; intro u; simp
    rw [hfalse, bv_sum_orthogonal n sr yr]
    by_cases hbc : c = b
    · subst hbc
      have htrue : sumOverInt n (fun u =>
          if xor (xor (c && true) (dotBits sr u)) (xor (true && c) (dotBits u yr))
          then (-1 : Int) else 1) =
          sumOverInt n (fun u => if xor (dotBits sr u) (dotBits u yr) then (-1 : Int) else 1) := by
        apply sumOverInt_congr
        intro u
        cases c <;> cases dotBits sr u <;> cases dotBits u yr <;> rfl
      rw [htrue, bv_sum_orthogonal n sr yr]
      by_cases hyr : yr = sr
      · subst hyr
        simp only [↓reduceIte, Nat.pow_succ, Int.natCast_mul]
        omega
      · have hne : Bits.cons c yr ≠ Bits.cons c sr := fun h => hyr (by cases h; rfl)
        simp [hyr, hne]
    · have htrue : sumOverInt n (fun u =>
          if xor (xor (b && true) (dotBits sr u)) (xor (true && c) (dotBits u yr))
          then (-1 : Int) else 1) =
          -sumOverInt n (fun u => if xor (dotBits sr u) (dotBits u yr) then (-1 : Int) else 1) := by
        have hneg : ∀ m (g : Bits m → Int), sumOverInt m (fun u => -g u) = -sumOverInt m g := by
          intro m; induction m with
          | zero => intro g; rfl
          | succ m ihm => intro g; simp [sumOverInt, ihm]; omega
        rw [← hneg]
        apply sumOverInt_congr
        intro u
        cases b <;> cases c <;> cases dotBits sr u <;> cases dotBits u yr <;>
          first | exact absurd rfl hbc | rfl
      rw [htrue, bv_sum_orthogonal n sr yr]
      have hne : Bits.cons c yr ≠ Bits.cons b sr := fun h => hbc (by cases h; rfl)
      simp only [hne, ↓reduceIte]
      split <;> omega

/-- **Bernstein–Vazirani Quantum 1-Query Exactness:**
    1 quantum `H–Oracle–H` query puts amplitude `2^n` on `|s⟩` and `0` everywhere else,
    recovering `s` with exact probability 1. -/
theorem bv_quantum_exact {n : Nat} (s y : Bits n) :
    (hOracleHState n (bvOracle s)).amp y = (if y = s then ((2 ^ n : Nat) : Int) else 0) ∧
    ((hOracleHState n (bvOracle s)).amp s).natAbs ^ 2 = 2 ^ (hOracleHState n (bvOracle s)).hadamards := by
  obtain ⟨hamp, hhad⟩ := hOracleH_amp n (bvOracle s) y
  obtain ⟨hamps, _⟩ := hOracleH_amp n (bvOracle s) s
  refine ⟨?_, ?_⟩
  · rw [hamp]; unfold bvOracle; exact bv_sum_orthogonal n s y
  · rw [hamps, hhad]
    unfold bvOracle
    rw [bv_sum_orthogonal n s s]
    simp only [↓reduceIte, Int.natAbs_natCast]
    rw [Nat.pow_two, ← Nat.pow_add, show n + n = 2 * n by omega]

/-- **Bernstein–Vazirani Classical Query Lower Bound:**
    Any deterministic classical query algorithm of depth `< n` fails to recover some secret `s`. -/
theorem bv_classical_query_lower_bound {n : Nat} (t : QueryTree n (Bits n)) (hd : t.depth < n) :
    ∃ s : Bits n, t.eval (bvOracle s) ≠ s := by
  have hlt : t.leaves.length < (allBits n).length := by
    rw [allBits_length]
    exact Nat.lt_of_le_of_lt t.leaves_length_le (Nat.pow_lt_pow_right (by omega) hd)
  obtain ⟨s, _, hns⟩ := exists_not_mem_of_length_lt (allBits n) t.leaves (allBits_nodup n) hlt
  refine ⟨s, fun heq => hns ?_⟩
  rw [← heq]
  exact t.eval_mem_leaves (bvOracle s)

/-- **Relativized Linear-vs-1 Barrier (Bernstein–Vazirani):**
    No deterministic classical query algorithm of depth `< n` recovers every secret `s : Bits n`,
    whereas 1 quantum `H–Oracle–H` query recovers `s` with exact probability 1. -/
theorem bv_relativized_linear_barrier (n : Nat) :
    (∀ s : Bits n,
      ((hOracleHState n (bvOracle s)).amp s).natAbs ^ 2 =
        2 ^ (hOracleHState n (bvOracle s)).hadamards) ∧
    (∀ t : QueryTree n (Bits n), t.depth < n →
      ¬ ∀ s : Bits n, t.eval (bvOracle s) = s) :=
  ⟨fun s => (bv_quantum_exact s s).2,
   fun t hd hsol => by
     obtain ⟨s, hs⟩ := bv_classical_query_lower_bound t hd
     exact hs (hsol s)⟩

/-! ## Part D: Top-Level `hth_residual_barrier` Master Theorem -/

/-- **Master H–Toffoli–H Residual Impossibility Barrier:**
    Combines:
    1. Exact `normalizeConeTableau` fixed-point & non-collapse on `hthResidualFamily`,
    2. Simultaneous escape of all 7 classical-simulation pillars (plus `SplitLogToffoli` and
       `LogHadamard`) both before and after `normalizeConeTableau`,
    3. Linear / super-logarithmic parameter growth on every quantitative simulation metric
       (`2 * (n - 2)` Toffoli gates and `n - 2` Hadamard gates for `n ≥ 4`, i.e. `Θ(n)`,
       escaping every `O(log n)` bound and every `O(1)` bound), and
    4. Exact relativized oracle query barriers for Deutsch–Jozsa (`1` vs. `≥ 2^(n-1) + 1`)
       and Bernstein–Vazirani (`1` vs. `≥ n`) in `PvsBQP.QState`. -/
theorem hth_residual_barrier :
    (∀ n, normalizeConeTableau (hthResidualFamily n) = hthResidualFamily n) ∧
    (∀ n, 4 ≤ n →
      toffoliCount (normalizeConeTableau (hthResidualFamily n)).gates = 2 * (n - 2) ∧
      hCount (normalizeConeTableau (hthResidualFamily n)).gates = n - 2 ∧
      postHToffoliCount (normalizeConeTableau (hthResidualFamily n)) = 2 * n - 5 ∧
      2 * (n - 2) ≤ hthAlternationCount (normalizeConeTableau (hthResidualFamily n)).gates) ∧
    ¬ InAnySevenPillar hthResidualFamily ∧
    ¬ InAnySevenPillar (fun n => normalizeConeTableau (hthResidualFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeTableau (hthResidualFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeTableau (hthResidualFamily n)) ∧
    (∀ B : Nat, ∃ n : Nat,
      let c := normalizeConeTableau (hthResidualFamily n)
      B < toffoliCount c.gates ∧ B < hCount c.gates ∧ B < postHToffoliCount c ∧
      B < heisenbergActiveSplits c ∧ B < treewidth c ∧ B < cutwidth c ∧
      B < hthAlternationCount c.gates) ∧
    (∀ n, 1 ≤ n →
      (∀ f : Bits n → Bool, IsConstant f →
        ((hOracleHState n f).amp (zeroBits n)).natAbs ^ 2 = 2 ^ (hOracleHState n f).hadamards) ∧
      (∀ f : Bits n → Bool, IsBalanced f →
        (hOracleHState n f).amp (zeroBits n) = 0) ∧
      (∀ t : QueryTree n Bool, t.depth ≤ 2 ^ (n - 1) →
        ¬ (∀ f : Bits n → Bool, (IsConstant f → t.eval f = true) ∧
                                (IsBalanced f → t.eval f = false)))) ∧
    (∀ n,
      (∀ s : Bits n,
        ((hOracleHState n (bvOracle s)).amp s).natAbs ^ 2 =
          2 ^ (hOracleHState n (bvOracle s)).hadamards) ∧
      (∀ t : QueryTree n (Bits n), t.depth < n →
        ¬ ∀ s : Bits n, t.eval (bvOracle s) = s)) :=
  ⟨normalizeConeTableau_hthResidualFamily,
   fun _ hn => normalizeConeTableau_hthResidualFamily_noncollapse hn,
   hthResidualFamily_not_inAnySevenPillar,
   hthResidualFamily_normalized_escapes_all.1,
   hthResidualFamily_normalized_escapes_all.2.1,
   hthResidualFamily_normalized_escapes_all.2.2,
   fun B => by
     obtain ⟨n, h1, h2, h3, h4, h5, h6, h7, _⟩ := hthResidualFamily_escapes_any_bound B
     exact ⟨n, h1, h2, h3, h4, h5, h6, h7⟩,
   fun _ hn => dj_relativized_exponential_barrier hn,
   bv_relativized_linear_barrier⟩

end HTHBarrier
end PvsBQP
