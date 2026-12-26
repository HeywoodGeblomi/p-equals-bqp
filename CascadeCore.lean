import CommuteCancelCore

/-!
# Full-Gate Non-Adjacent Commuting Self-Inverse Cancellation (`cancelCommutingAll`) & Cascaded Normalizer

Extends `CommuteCancelCore.cancelCommuting` to cancel all four self-inverse gate kinds
`{X, H, CNOT, Toffoli}` across commuting intervening gates, and cascades it with
`propBasis` so that cancelled Hadamards restore `|0⟩`/`|1⟩` basis knowledge for a
second basis-propagation pass:

- `sameQGateAll`: exact equality test on all four gate kinds `{X, H, CNOT, Toffoli}`.
- `cancelCommutingAll`: left-to-right non-adjacent commuting self-inverse cancellation
  pass over all four gate kinds. Unlike classical-only cancellation, cancelling an
  `H q` pair scales amplitudes by `2` and reduces `hadamards` by `2`, preserving
  normalized acceptance weights, `accepts`/`rejects`, and `DecidesQuantum` exactly.
- `reduceCascade := reduceH ∘ cancelCommutingAll ∘ propBasis ∘ cancelCommutingAll ∘ propBasis`.
- `normalizeConeCascade := pruneBackwardCone ∘ reduceCascade`.
-/

namespace PvsBQP
namespace CascadeCore

open PvsBQP.SparseHadamardAttack
open PvsBQP.InterferenceAttack
open PvsBQP.FinalInterferenceAttack
open PvsBQP.PropBasisCore
open PvsBQP.CommuteCancelCore

/-! ## 1. Full-Gate Self-Inverse Equality & Semantic Action -/

/-- Exact self-inverse equality test on all four gate kinds `{X, H, CNOT, Toffoli}`. -/
def sameQGateAll {m : Nat} : QGate m → QGate m → Bool
  | .x t1, .x t2 => decide (t1 = t2)
  | .h t1, .h t2 => decide (t1 = t2)
  | .cnot c1 t1 _, .cnot c2 t2 _ => decide (c1 = c2 ∧ t1 = t2)
  | .toffoli a1 b1 t1 _ _, .toffoli a2 b2 t2 _ _ => decide (a1 = a2 ∧ b1 = b2 ∧ t1 = t2)
  | _, _ => false

theorem sameQGateAll_symm {m : Nat} (g1 g2 : QGate m) :
    sameQGateAll g1 g2 = sameQGateAll g2 g1 := by
  cases g1 <;> cases g2 <;> simp [sameQGateAll, eq_comm]

/-- Number of Hadamard gates in a singleton gate (`1` for `H`, `0` otherwise). -/
def gateHCost {m : Nat} : QGate m → Nat
  | .h _ => 1
  | _ => 0

theorem hCount_singleton {m : Nat} (g : QGate m) :
    hCount [g] = gateHCost g := by
  cases g <;> rfl

theorem hCount_reverse_eq {m : Nat} (gs : List (QGate m)) :
    hCount gs.reverse = hCount gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    rw [List.reverse_cons, hCount_append, ih]
    cases g <;> simp [hCount] <;> omega

theorem gateHCost_eq_of_sameQGateAll {m : Nat} (g1 g2 : QGate m)
    (h : sameQGateAll g1 g2 = true) :
    gateHCost g1 = gateHCost g2 := by
  cases g1 <;> cases g2 <;> simp [sameQGateAll, gateHCost] at h ⊢

theorem applyQGate_selfInvAll_amp {m : Nat} (g1 g2 : QGate m)
    (h : sameQGateAll g1 g2 = true) (st : QState m) (bs : Bits m) :
    (applyQGate g2 (applyQGate g1 st)).amp bs = (2 : Int) ^ gateHCost g2 * st.amp bs := by
  cases g1 with
  | h t1 =>
    cases g2 with
    | h t2 =>
      simp only [sameQGateAll, decide_eq_true_eq] at h
      subst h
      simpa [gateHCost] using applyQGate_hh_amp t1 st bs
    | _ => simp [sameQGateAll] at h
  | x t1 =>
    cases g2 with
    | x t2 =>
      have hs : sameQGate (.x t1) (.x t2) = true := h
      rw [applyQGate_selfInv (.x t1) (.x t2) hs st]
      simp [gateHCost]
    | _ => simp [sameQGateAll] at h
  | cnot c1 t1 hc1 =>
    cases g2 with
    | cnot c2 t2 hc2 =>
      have hs : sameQGate (.cnot c1 t1 hc1) (.cnot c2 t2 hc2) = true := h
      rw [applyQGate_selfInv (.cnot c1 t1 hc1) (.cnot c2 t2 hc2) hs st]
      simp [gateHCost]
    | _ => simp [sameQGateAll] at h
  | toffoli a1 b1 t1 ha1 hb1 =>
    cases g2 with
    | toffoli a2 b2 t2 ha2 hb2 =>
      have hs : sameQGate (.toffoli a1 b1 t1 ha1 hb1) (.toffoli a2 b2 t2 ha2 hb2) = true := h
      rw [applyQGate_selfInv (.toffoli a1 b1 t1 ha1 hb1) (.toffoli a2 b2 t2 ha2 hb2) hs st]
      simp [gateHCost]
    | _ => simp [sameQGateAll] at h

/-! ## 2. Full-Gate Non-Adjacent Commuting Cancellation (`cancelCommutingAll`) -/

/-- Scan backward through the reversed surviving gate stack `acc`, commuting `g`
    leftward past gates satisfying `gatesCommute g' g = true` to cancel against the
    first matching `sameQGateAll g' g = true`. Returns `none` if blocked or unfound. -/
def tryCancelCommAll {m : Nat} (g : QGate m) : List (QGate m) → Option (List (QGate m))
  | [] => none
  | g' :: rest =>
    if sameQGateAll g' g then
      some rest
    else if gatesCommute g' g then
      match tryCancelCommAll g rest with
      | some rest' => some (g' :: rest')
      | none => none
    else
      none

/-- Left-to-right full-gate non-adjacent commuting self-inverse cancellation pass. -/
def cancelCommutingAllAux {m : Nat} : List (QGate m) → List (QGate m) → List (QGate m)
  | acc, [] => acc.reverse
  | acc, g :: gs =>
    match tryCancelCommAll g acc with
    | some acc' => cancelCommutingAllAux acc' gs
    | none => cancelCommutingAllAux (g :: acc) gs

/-- Full-gate non-adjacent commuting self-inverse cancellation on a gate list. -/
def cancelCommutingAllGates {m : Nat} (gs : List (QGate m)) : List (QGate m) :=
  cancelCommutingAllAux [] gs

/-- Circuit-level full-gate non-adjacent commuting self-inverse cancellation pass. -/
def cancelCommutingAll {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  { ancillas := c.ancillas
    gates := cancelCommutingAllGates c.gates
    output := c.output }

theorem tryCancelCommAll_length {m : Nat} (g : QGate m) :
    ∀ (acc acc' : List (QGate m)),
      tryCancelCommAll g acc = some acc' → acc'.length + 1 = acc.length := by
  intro acc
  induction acc with
  | nil => intro acc' h; simp [tryCancelCommAll] at h
  | cons g' rest ih =>
    intro acc' h
    simp only [tryCancelCommAll] at h
    split at h
    · cases h; simp
    · split at h
      · cases hrec : tryCancelCommAll g rest with
        | none => simp [hrec] at h
        | some rest' =>
          simp only [hrec, Option.some.injEq] at h
          subst h
          have := ih rest' hrec
          simp; omega
      · cases h

theorem cancelCommutingAllAux_length_le {m : Nat} (acc gs : List (QGate m)) :
    (cancelCommutingAllAux acc gs).length ≤ acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [cancelCommutingAllAux]
  | cons g rest ih =>
    simp only [cancelCommutingAllAux]
    cases htry : tryCancelCommAll g acc with
    | none =>
      have := ih (g :: acc)
      simp at this ⊢; omega
    | some acc' =>
      have hlen := tryCancelCommAll_length g acc acc' htry
      have := ih acc'
      simp at this ⊢; omega

theorem cancelCommutingAll_gates_le {n : Nat} (c : QuantumCircuit n) :
    (cancelCommutingAll c).gates.length ≤ c.gates.length := by
  have := cancelCommutingAllAux_length_le ([] : List (QGate (n + c.ancillas))) c.gates
  simpa [cancelCommutingAll, cancelCommutingAllGates] using this

theorem tryCancelCommAll_spec {m : Nat} (g : QGate m) :
    ∀ (acc acc' : List (QGate m)),
      tryCancelCommAll g acc = some acc' →
      hCount acc = hCount acc' + gateHCost g ∧
      ∀ (st : QState m) (bs : Bits m),
        (applyQGate g (evalQGates acc.reverse st)).amp bs =
          (2 : Int) ^ gateHCost g * (evalQGates acc'.reverse st).amp bs := by
  intro acc
  induction acc with
  | nil => intro acc' h; simp [tryCancelCommAll] at h
  | cons g' rest ih =>
    intro acc' h
    simp only [tryCancelCommAll] at h
    by_cases hsame : sameQGateAll g' g = true
    · simp only [hsame, ↓reduceIte, Option.some.injEq] at h
      subst h
      constructor
      · have hcost := gateHCost_eq_of_sameQGateAll g' g hsame
        cases g' <;> simp [hCount, gateHCost] at hcost ⊢ <;> omega
      · intro st bs
        rw [List.reverse_cons, evalQGates_append]
        change (applyQGate g (applyQGate g' (evalQGates rest.reverse st))).amp bs = _
        exact applyQGate_selfInvAll_amp g' g hsame (evalQGates rest.reverse st) bs
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcomm : gatesCommute g' g = true
      · simp only [hcomm, ↓reduceIte] at h
        cases hrec : tryCancelCommAll g rest with
        | none => simp [hrec] at h
        | some rest' =>
          simp only [hrec, Option.some.injEq] at h
          subst h
          obtain ⟨hh, hamp⟩ := ih rest' hrec
          constructor
          · cases g' <;> simp [hCount] <;> omega
          · intro st bs
            rw [List.reverse_cons, evalQGates_append, List.reverse_cons, evalQGates_append]
            change (applyQGate g (applyQGate g' (evalQGates rest.reverse st))).amp bs =
              (2 : Int) ^ gateHCost g * (applyQGate g' (evalQGates rest'.reverse st)).amp bs
            rw [applyQGate_commute g' g hcomm (evalQGates rest.reverse st)]
            have hst : (applyQGate g (evalQGates rest.reverse st)).amp =
                ((evalQGates rest'.reverse st).smul ((2 : Int) ^ gateHCost g)).amp :=
              funext (hamp st)
            have h1 := evalQGates_amp_congr [g'] _ _ hst
            have h2 := evalQGates_smul [g'] ((2 : Int) ^ gateHCost g) (evalQGates rest'.reverse st)
            have h3 : (evalQGates [g'] (applyQGate g (evalQGates rest.reverse st))).amp bs =
                ((evalQGates [g'] (evalQGates rest'.reverse st)).smul ((2 : Int) ^ gateHCost g)).amp bs := by
              rw [h1, h2]
            simpa [evalQGates, QState.smul] using h3
      · simp only [hcomm, Bool.false_eq_true, ↓reduceIte] at h
        cases h

theorem cancelCommutingAllAux_spec {m : Nat} (acc gs : List (QGate m)) :
    ∃ k : Nat,
      hCount (acc.reverse ++ gs) = hCount (cancelCommutingAllAux acc gs) + 2 * k ∧
      ∀ (st : QState m) (bs : Bits m),
        (evalQGates (acc.reverse ++ gs) st).amp bs =
          (2 : Int) ^ k * (evalQGates (cancelCommutingAllAux acc gs) st).amp bs := by
  induction gs generalizing acc with
  | nil =>
    refine ⟨0, ?_, fun st bs => ?_⟩
    · simp [cancelCommutingAllAux]
    · simp [cancelCommutingAllAux]
  | cons g rest ih =>
    simp only [cancelCommutingAllAux]
    cases htry : tryCancelCommAll g acc with
    | none =>
      obtain ⟨k, hk, hamp⟩ := ih (g :: acc)
      refine ⟨k, ?_, fun st bs => ?_⟩
      · have hrev : (g :: acc).reverse ++ rest = acc.reverse ++ g :: rest := by
          simp [List.reverse_cons, List.append_assoc]
        rw [← hrev]
        exact hk
      · have hrev : (g :: acc).reverse ++ rest = acc.reverse ++ g :: rest := by
          simp [List.reverse_cons, List.append_assoc]
        rw [← hrev]
        exact hamp st bs
    | some acc' =>
      obtain ⟨hh, hstep⟩ := tryCancelCommAll_spec g acc acc' htry
      obtain ⟨k, hk, hamp⟩ := ih acc'
      refine ⟨k + gateHCost g, ?_, fun st bs => ?_⟩
      · dsimp only
        rw [hCount_append, hCount_reverse_eq]
        rw [hCount_append, hCount_reverse_eq] at hk
        have hg : hCount (g :: rest) = gateHCost g + hCount rest := by
          cases g <;> simp [hCount, gateHCost] <;> omega
        omega
      · rw [evalQGates_append, evalQGates_cons]
        have hst : (applyQGate g (evalQGates acc.reverse st)).amp =
            ((evalQGates acc'.reverse st).smul ((2 : Int) ^ gateHCost g)).amp :=
          funext (hstep st)
        rw [evalQGates_amp_congr rest _ _ hst, evalQGates_smul]
        show (2 : Int) ^ gateHCost g * (evalQGates rest (evalQGates acc'.reverse st)).amp bs = _
        rw [← evalQGates_append, hamp st bs, ← Int.mul_assoc, ← Int.pow_add, Nat.add_comm]

theorem cancelCommutingAllGates_spec {m : Nat} (gs : List (QGate m)) :
    ∃ k : Nat,
      hCount gs = hCount (cancelCommutingAllGates gs) + 2 * k ∧
      ∀ (st : QState m) (bs : Bits m),
        (evalQGates gs st).amp bs =
          (2 : Int) ^ k * (evalQGates (cancelCommutingAllGates gs) st).amp bs := by
  simpa [cancelCommutingAllGates] using cancelCommutingAllAux_spec ([] : List (QGate m)) gs

private theorem evalQGates_hadamards_eq {m : Nat} (gs : List (QGate m)) (st : QState m) :
    (evalQGates gs st).hadamards = st.hadamards + hCount gs := by
  induction gs generalizing st with
  | nil => simp [evalQGates, hCount]
  | cons g rest ih =>
    rw [evalQGates_cons, ih]
    cases g <;> simp [applyQGate, hCount] <;> omega

theorem cancelCommutingAll_acceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (cancelCommutingAll c) x) (cancelCommutingAll c).output *
      2 ^ (runQuantum c x).hadamards =
    acceptWeight (runQuantum c x) c.output *
      2 ^ (runQuantum (cancelCommutingAll c) x).hadamards := by
  obtain ⟨k, hk, hamp⟩ := cancelCommutingAllGates_spec c.gates
  let st0 : QState (n + c.ancillas) := basisState (x.padZeros c.ancillas)
  have hW : acceptWeight (runQuantum c x) c.output =
      4 ^ k * acceptWeight (runQuantum (cancelCommutingAll c) x) (cancelCommutingAll c).output :=
    acceptWeight_scale (runQuantum c x) (runQuantum (cancelCommutingAll c) x) c.output k (hamp st0)
  have hH1 : (runQuantum c x).hadamards = hCount c.gates := by
    show (evalQGates c.gates st0).hadamards = hCount c.gates
    rw [evalQGates_hadamards_eq]; simp [st0, basisState]
  have hH2 : (runQuantum (cancelCommutingAll c) x).hadamards = hCount (cancelCommutingAllGates c.gates) := by
    show (evalQGates (cancelCommutingAllGates c.gates) st0).hadamards = hCount (cancelCommutingAllGates c.gates)
    rw [evalQGates_hadamards_eq]; simp [st0, basisState]
  have h4 : (4 : Nat) ^ k = 2 ^ (2 * k) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
  rw [hW, hH1, hH2, hk, Nat.pow_add, h4]
  ac_rfl

theorem cancelCommutingAll_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (cancelCommutingAll c) x) (cancelCommutingAll c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (cancelCommutingAll c) x) (cancelCommutingAll c).output ↔
      rejects (runQuantum c x) c.output) := by
  obtain ⟨k, hk, hamp⟩ := cancelCommutingAllGates_spec c.gates
  let st0 : QState (n + c.ancillas) := basisState (x.padZeros c.ancillas)
  have hW : acceptWeight (runQuantum c x) c.output =
      2 ^ (2 * k) * acceptWeight (runQuantum (cancelCommutingAll c) x) (cancelCommutingAll c).output := by
    have h4 : (4 : Nat) ^ k = 2 ^ (2 * k) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    rw [← h4]
    exact acceptWeight_scale (runQuantum c x) (runQuantum (cancelCommutingAll c) x) c.output k (hamp st0)
  have hH1 : (runQuantum c x).hadamards = hCount c.gates := by
    show (evalQGates c.gates st0).hadamards = hCount c.gates
    rw [evalQGates_hadamards_eq]; simp [st0, basisState]
  have hH2 : (runQuantum (cancelCommutingAll c) x).hadamards = hCount (cancelCommutingAllGates c.gates) := by
    show (evalQGates (cancelCommutingAllGates c.gates) st0).hadamards = hCount (cancelCommutingAllGates c.gates)
    rw [evalQGates_hadamards_eq]; simp [st0, basisState]
  have hpos : 0 < 2 ^ (2 * k) := Nat.pow_pos (by omega)
  constructor
  · unfold accepts
    rw [hW, hH1, hH2, hk, Nat.pow_add]
    constructor
    · intro h
      have h' := Nat.mul_le_mul_left (2 ^ (2 * k)) h
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h'
    · intro h
      have h' : 2 ^ (2 * k) * (2 * 2 ^ hCount (cancelCommutingAllGates c.gates)) ≤
          2 ^ (2 * k) * (3 * acceptWeight (runQuantum (cancelCommutingAll c) x) (cancelCommutingAll c).output) := by
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
      exact Nat.le_of_mul_le_mul_left h' hpos
  · unfold rejects
    rw [hW, hH1, hH2, hk, Nat.pow_add]
    constructor
    · intro h
      have h' := Nat.mul_le_mul_left (2 ^ (2 * k)) h
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h'
    · intro h
      have h' : 2 ^ (2 * k) * (3 * acceptWeight (runQuantum (cancelCommutingAll c) x) (cancelCommutingAll c).output) ≤
          2 ^ (2 * k) * 2 ^ hCount (cancelCommutingAllGates c.gates) := by
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
      exact Nat.le_of_mul_le_mul_left h' hpos

theorem cancelCommutingAll_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => cancelCommutingAll (f n)) L := by
  intro x
  have h1 := cancelCommutingAll_accepts_iff (f x.length) (Bits.ofList x)
  have h2 := hD x
  exact ⟨fun hL => h1.1.mpr (h2.1 hL), fun hL => h1.2.mpr (h2.2 hL)⟩

/-! ## 3. Cascaded Normalizers: `reduceCascade` & `normalizeConeCascade` -/

/-- Cascaded normalizer: `propBasis`, then full-gate `cancelCommutingAll`, then a second
    `propBasis` (exploiting newly restored `|0⟩`/`|1⟩` wires from cancelled `H` pairs),
    then `cancelCommutingAll` again, then `reduceH`. -/
def reduceCascade {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  reduceH (cancelCommutingAll (propBasis (cancelCommutingAll (propBasis c))))

/-- Full cone-pruned cascaded normalizer. -/
def normalizeConeCascade {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  pruneBackwardCone (reduceCascade c)

theorem reduceCascade_gates_le {n : Nat} (c : QuantumCircuit n) :
    (reduceCascade c).gates.length ≤ c.gates.length := by
  unfold reduceCascade
  exact Nat.le_trans (reduceH_gates_le _)
    (Nat.le_trans (cancelCommutingAll_gates_le _)
      (Nat.le_trans (propBasis_gates_le _)
        (Nat.le_trans (cancelCommutingAll_gates_le _) (propBasis_gates_le c))))

theorem reduceCascade_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (reduceCascade c) x) (reduceCascade c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (reduceCascade c) x) (reduceCascade c).output ↔
      rejects (runQuantum c x) c.output) := by
  unfold reduceCascade
  have h1 := reduceH_accepts_iff (cancelCommutingAll (propBasis (cancelCommutingAll (propBasis c)))) x
  have h2 := cancelCommutingAll_accepts_iff (propBasis (cancelCommutingAll (propBasis c))) x
  have h3 := propBasis_accepts_iff (cancelCommutingAll (propBasis c)) x
  have h4 := cancelCommutingAll_accepts_iff (propBasis c) x
  have h5 := propBasis_accepts_iff c x
  exact ⟨(((h1.1.trans h2.1).trans h3.1).trans h4.1).trans h5.1,
         (((h1.2.trans h2.2).trans h3.2).trans h4.2).trans h5.2⟩

theorem reduceCascade_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => reduceCascade (f n)) L := by
  intro x
  have h1 := reduceCascade_accepts_iff (f x.length) (Bits.ofList x)
  have h2 := hD x
  exact ⟨fun hL => h1.1.mpr (h2.1 hL), fun hL => h1.2.mpr (h2.2 hL)⟩

theorem normalizeConeCascade_gates_le {n : Nat} (c : QuantumCircuit n) :
    (normalizeConeCascade c).gates.length ≤ c.gates.length :=
  Nat.le_trans (pruneBackwardCone_gates_le (reduceCascade c)) (reduceCascade_gates_le c)

theorem normalizeConeCascade_acceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (normalizeConeCascade c) x) (normalizeConeCascade c).output *
      2 ^ (runQuantum (reduceCascade c) x).hadamards =
    acceptWeight (runQuantum (reduceCascade c) x) (reduceCascade c).output *
      2 ^ (runQuantum (normalizeConeCascade c) x).hadamards :=
  pruneBackwardCone_acceptWeight (reduceCascade c) x

theorem normalizeConeCascade_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (normalizeConeCascade c) x) (normalizeConeCascade c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (normalizeConeCascade c) x) (normalizeConeCascade c).output ↔
      rejects (runQuantum c x) c.output) := by
  have h1 := pruneBackwardCone_accepts_iff (reduceCascade c) x
  have h2 := reduceCascade_accepts_iff c x
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem normalizeConeCascade_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => normalizeConeCascade (f n)) L :=
  pruneBackwardCone_decides (reduceCascade_decides hD)

end CascadeCore
end PvsBQP
