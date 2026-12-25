import ReduceHUniformCore

/-!
# Pass 3: `stripTrailing` preserves `PUniformQuantum`

Two-scan `Stmt NR` emitter over `encodeQuantumCircuit c`:
1. Read header `(ancillas, output)`, scan `c.gates` to find the 1-based index of the last gate
   whose target equals `c.output` (which equals `(stripTrailing c.output c.gates).length`).
2. Emit the unchanged header, rewind past the header, and emit the first `last` gates.
-/

namespace PvsBQP
namespace ReduceHUniform

open RM SparseHadamardAttack

/-! ## Pure characterization of `stripTrailing` via left-to-right fold -/

def stripTrailingCircuit {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n where
  ancillas := c.ancillas
  gates := stripTrailing c.output c.gates
  output := c.output

def nxStrip1 {m : Nat} (out : Fin m) (g : QGate m) (st : Nat × Nat) : Nat × Nat :=
  (st.1 + 1, if g.target == out then st.1 + 1 else st.2)

theorem dropLeadingNe_append_of_mem {m : Nat} (out : Fin m) :
    ∀ (xs ys : List (QGate m)), (∃ g ∈ xs, g.target == out) →
      dropLeadingNe out (xs ++ ys) = dropLeadingNe out xs ++ ys
  | [], _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | g :: xs, ys, h => by
    simp only [List.cons_append, dropLeadingNe]
    split
    · rfl
    · rename_i hne
      apply dropLeadingNe_append_of_mem
      rcases h with ⟨g', hg', ht⟩
      rcases List.mem_cons.mp hg' with rfl | hmem
      · exact absurd ht hne
      · exact ⟨g', hmem, ht⟩

theorem dropLeadingNe_append_of_all_ne {m : Nat} (out : Fin m) :
    ∀ (xs ys : List (QGate m)), (∀ g ∈ xs, g.target ≠ out) →
      dropLeadingNe out (xs ++ ys) = dropLeadingNe out ys
  | [], _, _ => rfl
  | g :: xs, ys, hall => by
    have hne : (g.target == out) = false := beq_false_of_ne (hall g (List.mem_cons_self ..))
    simp only [List.cons_append, dropLeadingNe, hne]
    exact dropLeadingNe_append_of_all_ne out xs ys (fun g' hg' => hall g' (List.mem_cons_of_mem _ hg'))

theorem scanFold_nxStrip1_snd {m : Nat} (out : Fin m) :
    ∀ (gs : List (QGate m)) (idx last : Nat),
      (scanFold (nxStrip1 out) gs (idx, last)).2 =
        if ∃ g ∈ gs, g.target == out then idx + (stripTrailing out gs).length else last
  | [], idx, last => by simp [scanFold]
  | g :: rest, idx, last => by
    simp only [scanFold, nxStrip1]
    rw [scanFold_nxStrip1_snd out rest]
    by_cases hrest : ∃ g' ∈ rest, g'.target == out
    · have hall : ∃ g' ∈ g :: rest, g'.target == out := by
        rcases hrest with ⟨g', hg', ht⟩; exact ⟨g', List.mem_cons_of_mem _ hg', ht⟩
      have hrev : ∃ g' ∈ rest.reverse, g'.target == out := by
        rcases hrest with ⟨g', hg', ht⟩; exact ⟨g', List.mem_reverse.mpr hg', ht⟩
      have hst : stripTrailing out (g :: rest) = g :: stripTrailing out rest := by
        unfold stripTrailing
        rw [List.reverse_cons, dropLeadingNe_append_of_mem out rest.reverse [g] hrev, List.reverse_append]
        rfl
      simp only [hrest, hall, ↓reduceIte, hst, List.length_cons]
      omega
    · have hne_rest : ∀ g' ∈ rest.reverse, g'.target ≠ out := by
        intro g' hg' heq
        exact hrest ⟨g', List.mem_reverse.mp hg', by simp [heq]⟩
      have hst : stripTrailing out (g :: rest) = (dropLeadingNe out [g]).reverse := by
        unfold stripTrailing
        rw [List.reverse_cons, dropLeadingNe_append_of_all_ne out rest.reverse [g] hne_rest]
      by_cases hg : g.target == out
      · have hall : ∃ g' ∈ g :: rest, g'.target == out := ⟨g, List.mem_cons_self .., hg⟩
        simp only [hrest, hall, hg, ↓reduceIte, hst, dropLeadingNe, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.length_singleton]
      · have hnot : ¬ ∃ g' ∈ g :: rest, g'.target == out := by
          rintro ⟨g', hg', ht⟩
          rcases List.mem_cons.mp hg' with rfl | hmem
          · exact hg ht
          · exact hrest ⟨g', hmem, ht⟩
        have hgf : (g.target == out) = false := by cases h : g.target == out <;> simp_all
        simp only [hrest, hnot, hgf, ↓reduceIte, Bool.false_eq_true]

theorem scanFold_nxStrip1_zero {m : Nat} (out : Fin m) (gs : List (QGate m)) :
    (scanFold (nxStrip1 out) gs (0, 0)).2 = (stripTrailing out gs).length := by
  rw [scanFold_nxStrip1_snd]
  split
  · omega
  · rename_i hnot
    have hne : ∀ g ∈ gs.reverse, g.target ≠ out := by
      intro g hg heq
      exact hnot ⟨g, List.mem_reverse.mp hg, by simp [heq]⟩
    have hst : stripTrailing out gs = [] := by
      unfold stripTrailing
      have := dropLeadingNe_append_of_all_ne out gs.reverse [] hne
      simp only [List.append_nil, dropLeadingNe] at this
      rw [this]; rfl
    simp [hst]

theorem take_stripTrailing_length {m : Nat} (out : Fin m) (gs : List (QGate m)) :
    gs.take (stripTrailing out gs).length = stripTrailing out gs := by
  obtain ⟨suf, hsuf, _⟩ := stripTrailing_split out gs
  have h := congrArg (List.take (stripTrailing out gs).length) hsuf
  rw [List.take_left] at h
  exact h

def nxStrip2 {m : Nat} (_ : QGate m) (rem : Nat) : Nat := rem - 1

def outStrip2 {m : Nat} (g : QGate m) (rem : Nat) : List OutSym :=
  if rem = 0 then [] else encodeQuantumGate g

theorem scanOut_strip2 {m : Nat} :
    ∀ (gs : List (QGate m)) (rem : Nat),
      scanOut outStrip2 nxStrip2 gs rem = encodeQuantumGates (gs.take rem)
  | [], rem => by simp [scanOut, encodeQuantumGates]
  | g :: rest, 0 => by
    simp only [scanOut, outStrip2, nxStrip2, ↓reduceIte, Nat.zero_sub, List.nil_append, List.take_zero,
      encodeQuantumGates]
    exact scanOut_strip2 rest 0
  | g :: rest, rem + 1 => by
    simp only [scanOut, outStrip2, nxStrip2, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, List.take_succ_cons, encodeQuantumGates]
    rw [scanOut_strip2 rest rem]

/-! ## Register assignment and `Stmt NR` emitter for `stripTrailing` -/

private abbrev rAnc  : Rg := 1
private abbrev rOut  : Rg := 2
private abbrev rIdx  : Rg := 3
private abbrev rLast : Rg := 4
private abbrev rRem  : Rg := 5
private abbrev rSkip : Rg := 6

private def strip1Body : Stmt NR :=
  .seq (.inc rIdx) (ifE (eqE rG3 rOut) (setE rLast (.reg rIdx)) .skip)

private def stripScan1 : Stmt NR := scan strip1Body strip1Body strip1Body strip1Body

private def stripScan2 : Stmt NR :=
  scan
    (.ifZ rRem .skip (.seq (.dec rRem) (emitQX rG3)))
    (.ifZ rRem .skip (.seq (.dec rRem) (emitQCNOT rG1 rG3)))
    (.ifZ rRem .skip (.seq (.dec rRem) (emitQToffoli rG1 rG2 rG3)))
    (.ifZ rRem .skip (.seq (.dec rRem) (emitQH rG3)))

def stripEmitter : Stmt NR :=
  .seq (readHdr rAnc rOut)
    (.seq stripScan1
      (.seq (emitQHeader rAnc rOut)
        (.seq (setE rRem (.reg rLast))
          (.seq (skipHdr rSkip) stripScan2))))

section StripProof
variable {w : List OutSym}

private theorem strip1Body_spec (B : Nat) (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hIdxB : σ rIdx + 1 ≤ B) (hLastB : σ rLast ≤ B) (hOutB : σ rOut ≤ B) (hG3B : σ rG3 ≤ B) :
    Runs w strip1Body σ p
      (setR (setR σ rIdx (σ rIdx + 1)) rLast (if σ rG3 = σ rOut then σ rIdx + 1 else σ rLast))
      p (cb B 250 2) [] := by
  have h1 := Runs.inc (w := w) rIdx σ p
  let σ1 := setR σ rIdx (σ rIdx + 1)
  have hc1 : Clean σ1 := hc.setR rIdx (by decide) _
  have h2 := ifE_spec (w := w) B (eqE rG3 rOut) (setE rLast (.reg rIdx)) .skip σ1
    (setR σ1 rLast (if σ rG3 = σ rOut then σ rIdx + 1 else σ rLast)) p p (cb B 60 1) []
    (hc1 _ (by decide)) hc1.tz
    ((eqE_good rG3 rOut (by decide) (by decide)).out rCF (by decide) tmps tmps_sub)
    (by simp [eqE, Ex.need])
    (eqE_allLe rG3 rOut σ1 B (by simp (disch := decide) only [σ1, setR_other]; exact hG3B)
      (by simp (disch := decide) only [σ1, setR_other]; exact hOutB))
    (fun hzero => by
      have heq : σ rG3 = σ rOut := by
        have := (eqE_eq_zero_iff rG3 rOut σ1).mp hzero
        simp (disch := decide) only [σ1, setR_other] at this
        exact this
      have hs := setE_spec (w := w) B rLast (by decide) (.reg rIdx) (by decide) σ1 p hc1
        (by simp (disch := decide) only [Ex.AllLe, σ1, setR_same]; exact hIdxB)
        (by simp (disch := decide) only [σ1, setR_other]; exact hLastB)
      simp (disch := decide) only [Ex.eval, σ1, setR_same, heq, ↓reduceIte] at hs ⊢
      exact hs.mono (by simp only [Ex.cc, Ex.dd, Nat.max_self]; exact cb_c (by omega)))
    (fun hne => by
      have hne' : σ rG3 ≠ σ rOut := by
        intro h
        apply hne
        apply (eqE_eq_zero_iff rG3 rOut σ1).mpr
        simp (disch := decide) only [σ1, setR_other, h]
      simp only [hne', ↓reduceIte]
      have hsame : setR σ1 rLast (σ rLast) = σ1 :=
        setR_of_eq σ1 rLast (σ rLast) (by simp (disch := decide) only [σ1, setR_other])
      rw [hsame]
      exact (Runs.skip σ1 p).mono (Nat.zero_le _))
  refine ((h1.seq h2).mono ?_).out (by simp)
  have hcEq : cb B (eqE rG3 rOut).cc (eqE rG3 rOut).dd ≤ cb B 150 1 := by
    simp only [eqE, Ex.cc, Ex.dd, Nat.max_self]; exact cb_c (by omega)
  have h12 : cb B 150 1 ≤ cb B 150 2 := cb_d (by omega)
  have h60 : cb B 60 1 ≤ cb B 60 2 := cb_d (by omega)
  have h6B : 6 * B + 6 ≤ cb B 12 2 :=
    Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
  have h1le : 1 ≤ cb B 1 2 := le_cb B 1 2
  unfold cb at hcEq h12 h60 h6B h1le ⊢
  omega

theorem stripEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B) :
    ∃ ρ p, Runs (encodeQuantumCircuit c) stripEmitter (regs0 NR n)
      (encodeQuantumCircuit c).length ρ p (cb B 4000 3)
      (encodeQuantumCircuit (stripTrailingCircuit c)) := by
  let w := encodeQuantumCircuit c
  have hm : n + c.ancillas ≤ B := by omega
  have hout : c.output.val ≤ B := by have := c.output.isLt; omega
  have hAnc : c.ancillas ≤ B := by omega
  have hW : w.length ≤ B := by dsimp [w]; omega
  have hL : c.gates.length + 1 ≤ B := by omega
  -- Step 1: read header
  have s1 := readHdr_spec c B rAnc rOut (by decide) (by decide) (by decide)
    (regs0 NR n) w.length (regs0_clean n) (regs0_ne_zero n rAnc (by decide))
    (regs0_ne_zero n rOut (by decide)) hW hAnc hout
  let ρ1 := setR (setR (regs0 NR n) rAnc c.ancillas) rOut c.output.val
  have hc1 : Clean ρ1 := ((regs0_clean n).setR rAnc (by decide) _).setR rOut (by decide) _
  -- Step 2: stripScan1
  let St1 : Nat × Nat → Regs NR := fun st => setR (setR ρ1 rIdx st.1) rLast st.2
  have hw_split : w = encodeHeader c.ancillas c.output.val ++ encodeQuantumGates c.gates := rfl
  have hSt1c : ∀ st, Clean (St1 st) := fun st =>
    (hc1.setR rIdx (by decide) st.1).setR rLast (by decide) st.2
  have hSt10 : ∀ st, St1 st rFL = 0 ∧ St1 st rG1 = 0 ∧ St1 st rG2 = 0 ∧ St1 st rG3 = 0 := by
    intro st
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [St1, ρ1, setR_other] <;>
      exact regs0_ne_zero n _ (by decide)
  let ok1 : List (QGate (n + c.ancillas)) → Nat × Nat → Prop :=
    fun gs st => st.1 + gs.length ≤ c.gates.length ∧ st.2 ≤ st.1
  have hnx1 : ∀ g gs st, ok1 (g :: gs) st → ok1 gs (nxStrip1 c.output g st) := by
    intro g gs ⟨idx, last⟩ ⟨h1, h2⟩
    simp only [ok1, nxStrip1, List.length_cons] at h1 ⊢
    split <;> omega
  have hbody1 : ∀ (g : QGate (n + c.ancillas)) (gs : List (QGate (n + c.ancillas))) (st : Nat × Nat)
      (σ : Regs NR) (p : Nat),
      ok1 (g :: gs) st → Clean σ →
      σ rIdx = st.1 → σ rLast = st.2 → σ rOut = c.output.val → σ rG3 = g.target.val →
      Runs w strip1Body σ p
        (setR (setR σ rIdx (nxStrip1 c.output g st).1) rLast (nxStrip1 c.output g st).2)
        p (cb B 250 2) [] := by
    intro g gs ⟨idx, last⟩ σ p ⟨h1, h2⟩ hcσ hi hl ho hg3
    simp only [List.length_cons] at h1
    have hr := strip1Body_spec (w := w) B σ p hcσ (by omega) (by omega) (by omega)
      (by have := g.target.isLt; omega)
    have hcond : (if σ rG3 = σ rOut then σ rIdx + 1 else σ rLast) =
        (if g.target == c.output then idx + 1 else last) := by
      rw [hg3, ho, hi, hl]
      by_cases h : g.target = c.output
      · simp [h]
      · have hne : g.target.val ≠ c.output.val := fun hv => h (Fin.ext hv)
        simp [hne, beq_false_of_ne h]
    rw [hcond, hi] at hr
    exact hr
  have s2 := scan_spec (w := w) B 250 2 (by decide) strip1Body strip1Body strip1Body strip1Body
    St1 (nxStrip1 c.output) (fun _ _ => []) hSt1c hSt10 hm ok1 hnx1
    (fun gs st t p hok => by
      have hr := hbody1 (.x t) gs st _ p hok
        (((hSt1c st).setR rFL (by decide) 1).setR rG3 (by decide) t.val)
        (by simp (disch := decide) only [St1, setR_other, setR_same])
        (by simp (disch := decide) only [St1, setR_other, setR_same])
        (by simp (disch := decide) only [St1, ρ1, setR_other, setR_same])
        (by simp (disch := decide) only [setR_same, QGate.target])
      have hreg : setR (setR (setR (setR (St1 st) rFL 1) rG3 t.val) rIdx (nxStrip1 c.output (.x t) st).1)
          rLast (nxStrip1 c.output (.x t) st).2 =
          setR (setR (St1 (nxStrip1 c.output (.x t) st)) rFL 1) rG3 t.val := by
        funext j; simp only [St1, setR]; repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hreg] at hr; exact hr)
    (fun gs st c0 t h p hok => by
      have hr := hbody1 (.cnot c0 t h) gs st _ p hok
        ((((hSt1c st).setR rFL (by decide) 1).setR rG1 (by decide) c0.val).setR rG3 (by decide) t.val)
        (by simp (disch := decide) only [St1, setR_other, setR_same])
        (by simp (disch := decide) only [St1, setR_other, setR_same])
        (by simp (disch := decide) only [St1, ρ1, setR_other, setR_same])
        (by simp (disch := decide) only [setR_same, QGate.target])
      have hreg : setR (setR (setR (setR (setR (St1 st) rFL 1) rG1 c0.val) rG3 t.val)
          rIdx (nxStrip1 c.output (.cnot c0 t h) st).1) rLast (nxStrip1 c.output (.cnot c0 t h) st).2 =
          setR (setR (setR (St1 (nxStrip1 c.output (.cnot c0 t h) st)) rFL 1) rG1 c0.val) rG3 t.val := by
        funext j; simp only [St1, setR]; repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hreg] at hr; exact hr)
    (fun gs st c1 c2 t h1 h2 p hok => by
      have hr := hbody1 (.toffoli c1 c2 t h1 h2) gs st _ p hok
        (((((hSt1c st).setR rFL (by decide) 1).setR rG1 (by decide) c1.val).setR rG2 (by decide) c2.val).setR rG3 (by decide) t.val)
        (by simp (disch := decide) only [St1, setR_other, setR_same])
        (by simp (disch := decide) only [St1, setR_other, setR_same])
        (by simp (disch := decide) only [St1, ρ1, setR_other, setR_same])
        (by simp (disch := decide) only [setR_same, QGate.target])
      have hreg : setR (setR (setR (setR (setR (setR (St1 st) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val)
          rIdx (nxStrip1 c.output (.toffoli c1 c2 t h1 h2) st).1)
          rLast (nxStrip1 c.output (.toffoli c1 c2 t h1 h2) st).2 =
          setR (setR (setR (setR (St1 (nxStrip1 c.output (.toffoli c1 c2 t h1 h2) st)) rFL 1)
            rG1 c1.val) rG2 c2.val) rG3 t.val := by
        funext j; simp only [St1, setR]; repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hreg] at hr; exact hr)
    (fun gs st t p hok => by
      have hr := hbody1 (.h t) gs st _ p hok
        (((hSt1c st).setR rFL (by decide) 1).setR rG3 (by decide) t.val)
        (by simp (disch := decide) only [St1, setR_other, setR_same])
        (by simp (disch := decide) only [St1, setR_other, setR_same])
        (by simp (disch := decide) only [St1, ρ1, setR_other, setR_same])
        (by simp (disch := decide) only [setR_same, QGate.target])
      have hreg : setR (setR (setR (setR (St1 st) rFL 1) rG3 t.val) rIdx (nxStrip1 c.output (.h t) st).1)
          rLast (nxStrip1 c.output (.h t) st).2 =
          setR (setR (St1 (nxStrip1 c.output (.h t) st)) rFL 1) rG3 t.val := by
        funext j; simp only [St1, setR]; repeat (split <;> try (subst_vars; try rfl; try contradiction)); try rfl
      rw [hreg] at hr; exact hr)
    c.gates (0, 0) (encodeHeader c.ancillas c.output.val) hw_split hL (by simp [ok1])
  have hSt1_init : St1 (0, 0) = ρ1 := by
    simp only [St1]
    rw [setR_of_eq ρ1 rIdx 0 (by simp (disch := decide) only [ρ1, setR_other]; exact regs0_ne_zero n _ (by decide)),
      setR_of_eq ρ1 rLast 0 (by simp (disch := decide) only [ρ1, setR_other]; exact regs0_ne_zero n _ (by decide))]
  rw [hSt1_init] at s2
  have hscanOutNil : ∀ (gs : List (QGate (n + c.ancillas))) (a : Nat × Nat),
      scanOut (fun _ _ => ([] : List OutSym)) (nxStrip1 c.output) gs a = [] := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons _ _ ih => intro _; simp [scanOut, ih]
  rw [hscanOutNil] at s2
  let stEnd := scanFold (nxStrip1 c.output) c.gates (0, 0)
  have hLastEq : stEnd.2 = (stripTrailing c.output c.gates).length :=
    scanFold_nxStrip1_zero c.output c.gates
  have hLastB : stEnd.2 ≤ B := by
    rw [hLastEq]; have := stripTrailing_length c.output c.gates; omega
  -- Step 3: emit header
  have s3 := emitQHeader_spec (w := w) B rAnc rOut (by decide) (by decide) (St1 stEnd) w.length
    (hSt1c stEnd)
    (by simp (disch := decide) only [St1, ρ1, setR_other, setR_same]; exact hAnc)
    (by simp (disch := decide) only [St1, ρ1, setR_other, setR_same]; exact hout)
  simp (disch := decide) only [St1, ρ1, setR_other, setR_same] at s3
  -- Step 4: rRem := rLast
  have s4 := setE_spec (w := w) B rRem (by decide) (.reg rLast) (by decide) (St1 stEnd) w.length
    (hSt1c stEnd)
    (by simp (disch := decide) only [Ex.AllLe, St1, setR_same]; exact hLastB)
    (by simp (disch := decide) only [St1, ρ1, setR_other]; rw [regs0_ne_zero n _ (by decide)]; omega)
  simp (disch := decide) only [Ex.eval, St1, setR_same] at s4
  let ρ2 := setR (St1 stEnd) rRem stEnd.2
  have hc2 : Clean ρ2 := (hSt1c stEnd).setR rRem (by decide) stEnd.2
  -- Step 5: skipHdr
  have s5 := skipHdr_spec c B rSkip (by decide) ρ2 w.length hc2
    (by simp (disch := decide) only [ρ2, St1, ρ1, setR_other]; exact regs0_ne_zero n _ (by decide))
    hW hAnc hout
  -- Step 6: stripScan2
  let St2 : Nat → Regs NR := fun rem => setR (St1 stEnd) rRem rem
  have hSt2c : ∀ rem, Clean (St2 rem) := fun rem => (hSt1c stEnd).setR rRem (by decide) rem
  have hSt20 : ∀ rem, St2 rem rFL = 0 ∧ St2 rem rG1 = 0 ∧ St2 rem rG2 = 0 ∧ St2 rem rG3 = 0 := by
    intro rem
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [St2, St1, ρ1, setR_other] <;>
      exact regs0_ne_zero n _ (by decide)
  have s6 := scan_spec (w := w) B 350 2 (by decide)
    (.ifZ rRem .skip (.seq (.dec rRem) (emitQX rG3)))
    (.ifZ rRem .skip (.seq (.dec rRem) (emitQCNOT rG1 rG3)))
    (.ifZ rRem .skip (.seq (.dec rRem) (emitQToffoli rG1 rG2 rG3)))
    (.ifZ rRem .skip (.seq (.dec rRem) (emitQH rG3)))
    St2 nxStrip2 outStrip2 hSt2c hSt20 hm (fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun gs rem t p _ => by
      cases rem with
      | zero =>
        simp only [nxStrip2, outStrip2, Nat.zero_sub, ↓reduceIte]
        exact (Runs.ifZT (by simp (disch := decide) only [St2, setR_other, setR_same])
          (Runs.skip _ p)).mono (by have := le_cb B 10 2; unfold cb at *; omega)
      | succ rem' =>
        simp only [nxStrip2, outStrip2, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, encodeQuantumGate]
        have hd := Runs.dec (w := w) rRem (setR (setR (St2 (rem' + 1)) rFL 1) rG3 t.val) p
        have hreg : setR (setR (setR (St2 (rem' + 1)) rFL 1) rG3 t.val) rRem
            (setR (setR (St2 (rem' + 1)) rFL 1) rG3 t.val rRem - 1) =
            setR (setR (St2 rem') rFL 1) rG3 t.val := by
          funext j; simp only [St2, setR]; repeat (split <;> try (subst_vars; try rfl; try omega; try contradiction)); try rfl
        rw [hreg] at hd
        have he := emitQX_spec (w := w) B rG3 (by decide) (setR (setR (St2 rem') rFL 1) rG3 t.val) p
          (((hSt2c rem').setR rFL (by decide) 1).setR rG3 (by decide) t.val)
          (by simp only [setR_same]; have := t.isLt; omega)
        simp only [setR_same] at he
        refine ((Runs.ifZF (by simp (disch := decide) only [St2, setR_other, setR_same]; omega)
          (hd.seq he)).mono ?_).out (by simp)
        have h1 : cb B 110 1 ≤ cb B 110 2 := cb_d (by omega)
        have h2 : 1 ≤ cb B 1 2 := le_cb B 1 2
        unfold cb at h1 h2 ⊢; omega)
    (fun gs rem c0 t h p _ => by
      cases rem with
      | zero =>
        simp only [nxStrip2, outStrip2, Nat.zero_sub, ↓reduceIte]
        exact (Runs.ifZT (by simp (disch := decide) only [St2, setR_other, setR_same])
          (Runs.skip _ p)).mono (by have := le_cb B 10 2; unfold cb at *; omega)
      | succ rem' =>
        simp only [nxStrip2, outStrip2, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, encodeQuantumGate]
        have hd := Runs.dec (w := w) rRem
          (setR (setR (setR (St2 (rem' + 1)) rFL 1) rG1 c0.val) rG3 t.val) p
        have hreg : setR (setR (setR (setR (St2 (rem' + 1)) rFL 1) rG1 c0.val) rG3 t.val) rRem
            (setR (setR (setR (St2 (rem' + 1)) rFL 1) rG1 c0.val) rG3 t.val rRem - 1) =
            setR (setR (setR (St2 rem') rFL 1) rG1 c0.val) rG3 t.val := by
          funext j; simp only [St2, setR]; repeat (split <;> try (subst_vars; try rfl; try omega; try contradiction)); try rfl
        rw [hreg] at hd
        have he := emitQCNOT_spec (w := w) B rG1 rG3 (by decide) (by decide)
          (setR (setR (setR (St2 rem') rFL 1) rG1 c0.val) rG3 t.val) p
          ((((hSt2c rem').setR rFL (by decide) 1).setR rG1 (by decide) c0.val).setR rG3 (by decide) t.val)
          (by simp (disch := decide) only [setR_other, setR_same]; have := c0.isLt; omega)
          (by simp only [setR_same]; have := t.isLt; omega)
        simp (disch := decide) only [setR_other, setR_same] at he
        refine ((Runs.ifZF (by simp (disch := decide) only [St2, setR_other, setR_same]; omega)
          (hd.seq he)).mono ?_).out (by simp)
        have h1 : cb B 220 1 ≤ cb B 220 2 := cb_d (by omega)
        have h2 : 1 ≤ cb B 1 2 := le_cb B 1 2
        unfold cb at h1 h2 ⊢; omega)
    (fun gs rem c1 c2 t h1 h2 p _ => by
      cases rem with
      | zero =>
        simp only [nxStrip2, outStrip2, Nat.zero_sub, ↓reduceIte]
        exact (Runs.ifZT (by simp (disch := decide) only [St2, setR_other, setR_same])
          (Runs.skip _ p)).mono (by have := le_cb B 10 2; unfold cb at *; omega)
      | succ rem' =>
        simp only [nxStrip2, outStrip2, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, encodeQuantumGate]
        have hd := Runs.dec (w := w) rRem
          (setR (setR (setR (setR (St2 (rem' + 1)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) p
        have hreg : setR (setR (setR (setR (setR (St2 (rem' + 1)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) rRem
            (setR (setR (setR (setR (St2 (rem' + 1)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val rRem - 1) =
            setR (setR (setR (setR (St2 rem') rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val := by
          funext j; simp only [St2, setR]; repeat (split <;> try (subst_vars; try rfl; try omega; try contradiction)); try rfl
        rw [hreg] at hd
        have he := emitQToffoli_spec (w := w) B rG1 rG2 rG3 (by decide) (by decide) (by decide)
          (setR (setR (setR (setR (St2 rem') rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val) p
          (((((hSt2c rem').setR rFL (by decide) 1).setR rG1 (by decide) c1.val).setR rG2 (by decide) c2.val).setR rG3 (by decide) t.val)
          (by simp (disch := decide) only [setR_other, setR_same]; have := c1.isLt; omega)
          (by simp (disch := decide) only [setR_other, setR_same]; have := c2.isLt; omega)
          (by simp only [setR_same]; have := t.isLt; omega)
        simp (disch := decide) only [setR_other, setR_same] at he
        refine ((Runs.ifZF (by simp (disch := decide) only [St2, setR_other, setR_same]; omega)
          (hd.seq he)).mono ?_).out (by simp)
        have h1' : cb B 330 1 ≤ cb B 330 2 := cb_d (by omega)
        have h2' : 1 ≤ cb B 1 2 := le_cb B 1 2
        unfold cb at h1' h2' ⊢; omega)
    (fun gs rem t p _ => by
      cases rem with
      | zero =>
        simp only [nxStrip2, outStrip2, Nat.zero_sub, ↓reduceIte]
        exact (Runs.ifZT (by simp (disch := decide) only [St2, setR_other, setR_same])
          (Runs.skip _ p)).mono (by have := le_cb B 10 2; unfold cb at *; omega)
      | succ rem' =>
        simp only [nxStrip2, outStrip2, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, encodeQuantumGate]
        have hd := Runs.dec (w := w) rRem (setR (setR (St2 (rem' + 1)) rFL 1) rG3 t.val) p
        have hreg : setR (setR (setR (St2 (rem' + 1)) rFL 1) rG3 t.val) rRem
            (setR (setR (St2 (rem' + 1)) rFL 1) rG3 t.val rRem - 1) =
            setR (setR (St2 rem') rFL 1) rG3 t.val := by
          funext j; simp only [St2, setR]; repeat (split <;> try (subst_vars; try rfl; try omega; try contradiction)); try rfl
        rw [hreg] at hd
        have he := emitQH_spec (w := w) B rG3 (by decide) (setR (setR (St2 rem') rFL 1) rG3 t.val) p
          (((hSt2c rem').setR rFL (by decide) 1).setR rG3 (by decide) t.val)
          (by simp only [setR_same]; have := t.isLt; omega)
        simp only [setR_same] at he
        refine ((Runs.ifZF (by simp (disch := decide) only [St2, setR_other, setR_same]; omega)
          (hd.seq he)).mono ?_).out (by simp)
        have h1 : cb B 110 1 ≤ cb B 110 2 := cb_d (by omega)
        have h2 : 1 ≤ cb B 1 2 := le_cb B 1 2
        unfold cb at h1 h2 ⊢; omega)
    c.gates stEnd.2 (encodeHeader c.ancillas c.output.val) hw_split hL trivial
  have htake : c.gates.take stEnd.2 = stripTrailing c.output c.gates := by rw [hLastEq, take_stripTrailing_length]
  rw [scanOut_strip2, htake] at s6
  refine ⟨St2 (scanFold nxStrip2 c.gates stEnd.2), w.length, ?_⟩
  refine ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq s6))))).mono ?_).out ?_
  · have a1 : cb B 410 2 ≤ cb B 410 3 := cb_d (by omega)
    have a3 : cb B 220 1 ≤ cb B 220 3 := cb_d (by omega)
    have a4 : cb B ((Ex.reg rLast).cc + 20) (max (Ex.reg rLast).dd 1) ≤ cb B 60 3 := by
      simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
    have a5 : cb B 430 2 ≤ cb B 430 3 := cb_d (by omega)
    simp only [Nat.reduceAdd]; unfold cb at a1 a3 a4 a5 ⊢
    omega
  · simp [encodeQuantumCircuit, stripTrailingCircuit]

end StripProof

/-- **PROVED.** `stripTrailing` preserves `PUniformQuantum`. -/
theorem stripTrailing_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => stripTrailingCircuit (f n)) :=
  polyTime_of_emitter stripTrailingCircuit stripEmitter 4000 3
    (fun c B hB => stripEmitter_spec c B hB) f hU hAnc hGates

end ReduceHUniform
end PvsBQP