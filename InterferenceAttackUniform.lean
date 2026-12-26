import InterferenceAttackCore
import LogToffoliUniform
import Stage4FactoringBridge

/-!
# P-Uniform Classical Attack on the `UniformP = UniformBQP` Interference Seam

This module lifts `InterferenceAttackCore` to full P-uniformity (`UniformP`), unconditionally
refutes `LogToffoliConjecture`, isolates the exact irreducible residual seam
`InterleavedInterferenceCompressionOpen`, and establishes the Stage 4 Factoring litmus test.

## Main results (all proved, zero `sorry`, standard axioms only)
1. **Unconditional refutation of `LogToffoliConjecture`**:
   - `innerProdCircuit_pUniform`, `innerProdLang_in_uniformP : UniformP innerProdLang`
   - `not_logToffoliConjecture : ¬ LogToffoliConjecture` (showing raw Toffoli count is NOT
     equivalent to `P = BQP`; the true Toffoli-side barrier is *post-Hadamard* Toffoli count).
2. **P-uniform classical simulation strictly beyond `LogHUniform` and `LogToffoliUniform`**:
   - `splitLTEmitter_spec`, `compileSplitLogToffoli_pUniform`
   - `splitLogToffoli_in_uniformP`: every P-uniform polynomial-size `SplitLogToffoli` family
     (arbitrary `poly(n)` pre-Hadamard Toffolis + arbitrary `poly(n)` Hadamards + `O(log n)`
     post-Hadamard Toffolis) is in `UniformP`.
   - `classicalThenClifford_in_uniformP`: corollary for classical prefix + arbitrary Clifford suffix.
3. **Exact structural isolation of the irreducible residual seam**:
   - `InterleavedInterferenceCompressionOpen`: every `UniformBQP` language admits a P-uniform
     polynomial-size `SplitLogToffoli` deciding family.
   - `interleavedInterferenceCompression_iff_P_eq_BQP`:
     `InterleavedInterferenceCompressionOpen ↔ P_eq_BQP_uniform`.
   - `interleavedInterferenceCompression_iff_irreducibleHadamard`:
     `InterleavedInterferenceCompressionOpen ↔ IrreducibleHadamardCompressionOpen`.
4. **Stage 4 Factoring litmus test**:
   - `factoring_in_uniformP_of_irreducibleHadamard`
   - `factoring_in_uniformP_of_interleavedInterference`
   - `factoring_in_uniformP_of_splitLogToffoli`
-/

namespace PvsBQP
namespace InterferenceAttack

open RM LogToffoliUniform

/-! ## 1. Tape-independence lemma for `RM.Stmt` -/

/-- Decidable check that a structured register-machine statement never reads or moves the input tape. -/
def NoTape {k : Nat} : Stmt k → Bool
  | .skip | .inc _ | .dec _ | .emit _ => true
  | .seq a b => NoTape a && NoTape b
  | .whileNZ _ body => NoTape body
  | .ifZ _ a b => NoTape a && NoTape b
  | .ifSym _ _ _ | .adv | .rewind => false

theorem Exec.of_noTape {k : Nat} {w1 w2 : List OutSym} {s : Stmt k} {ρ ρ' : Regs k}
    {p1 p1' c : Nat} {out : List OutSym} (hnt : NoTape s = true)
    (he : Exec w1 s ρ p1 ρ' p1' c out) (p2 : Nat) :
    Exec w2 s ρ p2 ρ' p2 c out := by
  induction he generalizing p2 with
  | skip => exact Exec.skip _ _
  | inc => exact Exec.inc _ _ _
  | dec => exact Exec.dec _ _ _
  | emit => exact Exec.emit _ _ _
  | seq _ _ ih1 ih2 =>
    simp only [NoTape, Bool.and_eq_true] at hnt
    exact Exec.seq (ih1 hnt.1 p2) (ih2 hnt.2 p2)
  | whileZ h0 => exact Exec.whileZ h0
  | whileS hnz _ _ ih1 ih2 =>
    simp only [NoTape] at hnt
    exact Exec.whileS hnz (ih1 hnt p2) (ih2 hnt p2)
  | ifZT h0 _ ih =>
    simp only [NoTape, Bool.and_eq_true] at hnt
    exact Exec.ifZT h0 (ih hnt.1 p2)
  | ifZF hnz _ ih =>
    simp only [NoTape, Bool.and_eq_true] at hnt
    exact Exec.ifZF hnz (ih hnt.2 p2)
  | ifSymT => simp [NoTape] at hnt
  | ifSymF => simp [NoTape] at hnt
  | adv => simp [NoTape] at hnt
  | rewind => simp [NoTape] at hnt

theorem Runs.of_noTape {k : Nat} {w1 w2 : List OutSym} {s : Stmt k} {ρ ρ' : Regs k}
    {p1 p1' B : Nat} {out : List OutSym} (hnt : NoTape s = true)
    (hr : Runs w1 s ρ p1 ρ' p1' B out) (p2 : Nat) :
    Runs w2 s ρ p2 ρ' p2 B out := by
  obtain ⟨c, hc, he⟩ := hr
  exact ⟨c, hc, Exec.of_noTape hnt he p2⟩

/-! ## 2. `innerProdLang ∈ UniformP` and Unconditional Refutation of `LogToffoliConjecture` -/

/-- Trivial empty-output generator in `PolyTimeComputable` (0 steps). -/
theorem polyTimeComputable_nil : PolyTimeComputable (fun _ => ([] : List OutSym)) := by
  let M : MultiTapeDTM 0 :=
    { State := Unit
      finiteState := ⟨1, fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩
      start := ()
      step := fun _ _ => none }
  refine ⟨0, M, fun _ => 0, PolyBounded.const 0, fun n => ⟨0, Nat.le_refl 0, HaltsIn.halt _ rfl⟩⟩

private def eIP_W : Ex NR := .add (.reg rN) (.const 2)
private def eIP_A : Ex NR := .add (.const 2) (.mul (.const 2) (.reg rI1))
private def eIP_B : Ex NR := .add (.add (.const 2) (.mul (.const 2) (.reg rI1))) (.const 1)

private theorem sm_eIP_A : Small eIP_A := by decide
private theorem sm_eIP_B : Small eIP_B := by decide
private theorem sm_eIP_1 : Small (.const 1 : Ex NR) := by decide

/-- Compute `rC1 := rN / 2` via repeated subtraction by 2, using `rTmp` as scratch. -/
private def ipHalveN : Stmt NR :=
  .seq (setE rTmp (.reg rN))
    (.whileNZ rTmp (.seq (.dec rTmp) (.ifZ rTmp .skip (.seq (.dec rTmp) (.inc rC1)))))

private theorem ipHalveN_spec {w : List OutSym} (B n : Nat) (hB : n + 10 ≤ B)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ) (hN : ρ rN = n) (hTmp : ρ rTmp = 0) (hC1 : ρ rC1 = 0) :
    Runs w ipHalveN ρ p (setR ρ rC1 (n / 2)) p (cb B 650 2) [] := by
  have s1 := setE_to (w := w) B rTmp (by decide) (.reg rN) (by decide) ρ p hc
    (by simp [Ex.AllLe, hN]; omega) hTmp n (by simp [Ex.eval, hN]) (by decide)
  let Inv : Nat → Nat → Regs NR → Nat → Prop := fun k a σ q =>
    (a + 1) / 2 = k ∧ σ = setR (setR ρ rC1 ((n - a) / 2)) rTmp a ∧
    (a = 0 ∨ a % 2 = n % 2) ∧ a ≤ n ∧ q = p
  obtain ⟨a', σ', q', ⟨ha0, hσ', _, _, hq'⟩, hloop⟩ :=
    Runs.whileG (w := w) rTmp
      (.seq (.dec rTmp) (.ifZ rTmp .skip (.seq (.dec rTmp) (.inc rC1))))
      12 Inv (fun _ => [])
      (fun a σ q ⟨ha, hσ, _, _, _⟩ => by
        have ha' : a = 0 := by omega
        subst ha' hσ; exact ⟨by simp [setR_same], rfl⟩)
      (fun k a σ q ⟨ha, hσ, hmod, hle, hq⟩ => by
        subst hσ; subst hq
        have hapos : 1 ≤ a := by omega
        have hnz : setR (setR ρ rC1 ((n - a) / 2)) rTmp a rTmp ≠ 0 := by
          simp [setR_same]; omega
        refine ⟨hnz, ?_⟩
        match a with
        | 1 =>
          have hd := Runs.dec (w := w) rTmp (setR (setR ρ rC1 ((n - 1) / 2)) rTmp 1) q
          simp only [setR_same, Nat.sub_self, setR_setR] at hd
          have hif : Runs w (.ifZ rTmp .skip (.seq (.dec rTmp) (.inc rC1)))
              (setR (setR ρ rC1 ((n - 1) / 2)) rTmp 0) q
              (setR (setR ρ rC1 ((n - 1) / 2)) rTmp 0) q 2 [] :=
            ⟨2, Nat.le_refl _, Exec.ifZT (by simp [setR_same]) (Exec.skip _ _)⟩
          have heq : (n - 1) / 2 = (n - 0) / 2 := by rcases hmod with h0 | h1 <;> omega
          refine ⟨0, setR (setR ρ rC1 ((n - 0) / 2)) rTmp 0, q, [],
            ⟨by omega, rfl, Or.inl rfl, Nat.zero_le _, rfl⟩,
            by rw [← heq]; exact ((hd.seq hif).mono (by omega)).out (by simp), rfl⟩
        | m + 2 =>
          have hd1 := Runs.dec (w := w) rTmp (setR (setR ρ rC1 ((n - (m + 2)) / 2)) rTmp (m + 2)) q
          simp only [setR_same, setR_setR] at hd1
          have hd2 := Runs.dec (w := w) rTmp (setR (setR ρ rC1 ((n - (m + 2)) / 2)) rTmp (m + 1)) q
          simp only [setR_same, Nat.add_sub_cancel, setR_setR] at hd2
          have hi := Runs.inc (w := w) rC1 (setR (setR ρ rC1 ((n - (m + 2)) / 2)) rTmp m) q
          simp (disch := decide) only [setR_other, setR_same] at hi
          have hbody := hd2.seq hi
          have hif : Runs w (.ifZ rTmp .skip (.seq (.dec rTmp) (.inc rC1)))
              (setR (setR ρ rC1 ((n - (m + 2)) / 2)) rTmp (m + 1)) q
              (setR (setR (setR ρ rC1 ((n - (m + 2)) / 2)) rTmp m) rC1 ((n - (m + 2)) / 2 + 1)) q 7 [] := by
            obtain ⟨c, hc, he⟩ := hbody
            exact ⟨c + 4, by omega, Exec.ifZF (by simp [setR_same]) he⟩
          have hreg : setR (setR (setR ρ rC1 ((n - (m + 2)) / 2)) rTmp m) rC1 ((n - (m + 2)) / 2 + 1) =
              setR (setR ρ rC1 ((n - m) / 2)) rTmp m := by
            have hdiv : (n - (m + 2)) / 2 + 1 = (n - m) / 2 := by omega
            rw [hdiv]; regs_eq
          rw [hreg] at hif
          refine ⟨m, setR (setR ρ rC1 ((n - m) / 2)) rTmp m, q, [],
            ⟨by omega, rfl, by rcases hmod with h0 | h1 <;> omega, by omega, rfl⟩,
            ((hd1.seq hif).mono (by omega)).out (by simp), rfl⟩)
      ((n + 1) / 2) n (setR ρ rTmp n) p
      ⟨rfl, by rw [Nat.sub_self, Nat.zero_div, setR_of_eq _ _ _ hC1], Or.inr rfl, Nat.le_refl _, rfl⟩
  have ha0' : a' = 0 := by omega
  subst ha0' hσ' hq'
  have hfin : setR (setR ρ rC1 ((n - 0) / 2)) rTmp 0 = setR ρ rC1 (n / 2) := by
    rw [Nat.sub_zero]; funext r
    by_cases h1 : r = rTmp; · subst h1; simp (disch := decide) only [setR_same, setR_other, hTmp]
    by_cases h2 : r = rC1; · subst h2; simp (disch := decide) only [setR_same, setR_other]
    simp [setR_other _ _ h1, setR_other _ _ h2]
  rw [hfin] at hloop
  refine ((s1.seq hloop).mono ?_).out (by simp)
  have h1 : ((n + 1) / 2) * (12 + 4) + 2 ≤ cb B 20 2 := by unfold cb; grind
  unfold cb at h1 ⊢; omega

/-- Register-machine emitter for `encodeClassicalCircuit (innerProdCircuit n)`. -/
def innerProdEmitter : Stmt NR :=
  .seq (setE rW eIP_W)
    (.seq (.emit (.bit false))
      (.seq (.emit (.bit true))
        (.seq (.emit .sep)
          (.seq (.emit (.bit true))
          (.seq (.emit .sep)
            (.seq ipHalveN
              (.whileNZ rC1
                (.seq (andM eIP_A eIP_B (.const 1))
                  (.seq (.inc rI1) (.dec rC1))))))))))

theorem innerProdEmitter_spec (n : Nat) :
    let B := 4 * (n + 2) + 20
    Runs [] innerProdEmitter (init0 n) 0
      (setR (setR (setR (init0 n) rW (n + 2)) rI1 (n / 2)) rC1 0) 0
      (cb B 9000 3) (encodeClassicalCircuit (innerProdCircuit n)) := by
  intro B
  have hc0 : Clean (init0 n) := fun s hs => by
    unfold init0
    have : s.val ≠ 0 := fun e => by have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
    simp [this]
  have hz0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have sW := setE_to (w := []) B rW (by decide) eIP_W (by decide) (init0 n) 0 hc0
    (by simp [eIP_W, Ex.AllLe, Ex.eval, init0]; omega)
    (hz0 rW (by decide)) (n + 2) (by simp [eIP_W, Ex.eval, init0]) (by decide)
  let σ1 := setR (init0 n) rW (n + 2)
  have hc1 : Clean σ1 := hc0.setR rW (by decide) _
  have sH1a := Runs.emit (w := []) (OutSym.bit false) σ1 0
  have sH1b := Runs.emit (w := []) (OutSym.bit true) σ1 0
  have sH2 := Runs.emit (w := []) OutSym.sep σ1 0
  have sH3 := Runs.emit (w := []) (OutSym.bit true) σ1 0
  have sH4 := Runs.emit (w := []) OutSym.sep σ1 0
  have sHalve := ipHalveN_spec (w := []) B n (by omega) σ1 0 hc1
    (by simp (disch := decide) only [σ1, setR_other]; rfl)
    (by simp (disch := decide) only [σ1, setR_other]; exact hz0 rTmp (by decide))
    (by simp (disch := decide) only [σ1, setR_other]; exact hz0 rC1 (by decide))
  let Inv : Nat → Nat → Regs NR → Nat → Prop := fun rem a σ q =>
    a = rem ∧ rem ≤ n / 2 ∧
    σ = setR (setR σ1 rI1 (n / 2 - rem)) rC1 rem ∧ q = 0
  let Out : Nat → List OutSym := fun rem =>
    E (n + 2) ((List.range rem).flatMap (fun j =>
      LHC.andG (2 + 2 * (n / 2 - rem + j)) (2 + 2 * (n / 2 - rem + j) + 1) 1))
  obtain ⟨a', σ', q', ⟨ha0, _, hσ', hq'⟩, hloop⟩ :=
    Runs.whileG (w := []) rC1
      (.seq (andM eIP_A eIP_B (.const 1)) (.seq (.inc rI1) (.dec rC1)))
      (cb B 6500 2) Inv Out
      (fun a σ q ⟨ha, _, hσ, _⟩ => by
        subst ha hσ
        exact ⟨by simp [setR_same], by simp [Out, E, encodeClassicalGates]⟩)
      (fun rem a σ q ⟨ha, hle, hσ, hq⟩ => by
        subst ha hσ hq
        let j := n / 2 - (rem + 1)
        have hnz : setR (setR σ1 rI1 j) rC1 (rem + 1) rC1 ≠ 0 := by simp [setR_same]
        have hc : Clean (setR (setR σ1 rI1 j) rC1 (rem + 1)) :=
          (hc1.setR rI1 (by decide) _).setR rC1 (by decide) _
        have hI1 : setR (setR σ1 rI1 j) rC1 (rem + 1) rI1 = j := by
          simp (disch := decide) only [setR_other, setR_same]
        have hW : setR (setR σ1 rI1 j) rC1 (rem + 1) rW = n + 2 := by
          simp (disch := decide) only [setR_other, σ1, setR_same]
        have hm := andM_spec (w := []) B eIP_A eIP_B (.const 1) sm_eIP_A sm_eIP_B sm_eIP_1
          (setR (setR σ1 rI1 j) rC1 (rem + 1)) 0 hc
          (by simp [eIP_A, Ex.AllLe, Ex.eval, hI1]; omega)
          (by simp [eIP_B, Ex.AllLe, Ex.eval, hI1]; omega)
          (by simp [Ex.AllLe]; omega)
          (by simp [eIP_A, eIP_B, Ex.eval, hI1, hW]; omega)
        rw [hW] at hm
        have hinc := Runs.inc (w := []) rI1 (setR (setR σ1 rI1 j) rC1 (rem + 1)) 0
        have hdec := Runs.dec (w := []) rC1
          (setR (setR (setR σ1 rI1 j) rC1 (rem + 1)) rI1 (setR (setR σ1 rI1 j) rC1 (rem + 1) rI1 + 1)) 0
        have hstep := (hm.seq (hinc.seq hdec)).mono (by unfold cb; grind : _ ≤ cb B 6500 2)
        have hreg : setR (setR (setR (setR σ1 rI1 j) rC1 (rem + 1)) rI1
            (setR (setR σ1 rI1 j) rC1 (rem + 1) rI1 + 1)) rC1
            (setR (setR (setR σ1 rI1 j) rC1 (rem + 1)) rI1
              (setR (setR σ1 rI1 j) rC1 (rem + 1) rI1 + 1) rC1 - 1) =
            setR (setR σ1 rI1 (n / 2 - rem)) rC1 rem := by
          have hj1 : j + 1 = n / 2 - rem := by omega
          simp (disch := decide) only [setR_other, setR_same, Nat.add_sub_cancel, hj1]
          regs_eq
        rw [hreg] at hstep
        refine ⟨hnz, rem, _, 0, E (n + 2) (LHC.andG (2 + 2 * j) (2 + 2 * j + 1) 1),
          ⟨rfl, by omega, rfl, rfl⟩,
          hstep.out (by simp only [List.append_nil, eIP_A, eIP_B, Ex.eval, hI1]), ?_⟩
        have hout : Out (rem + 1) = E (n + 2) (LHC.andG (2 + 2 * j) (2 + 2 * j + 1) 1) ++ Out rem := by
          unfold Out
          rw [← E_append]
          congr 1
          rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          congr 1
          congr 1
          funext x
          have hx : n / 2 - (rem + 1) + x.succ = n / 2 - rem + x := by omega
          rw [hx]
        exact hout)
      (n / 2) (n / 2) (setR σ1 rC1 (n / 2)) 0
      ⟨rfl, Nat.le_refl _, by
        rw [Nat.sub_self]
        have hI1z : σ1 rI1 = 0 := by simp (disch := decide) only [σ1, setR_other]; exact hz0 rI1 (by decide)
        rw [setR_of_eq _ _ _ hI1z], rfl⟩
  subst ha0 hσ' hq'
  rw [Nat.sub_zero] at hloop
  have hall := sW.seq (sH1a.seq (sH1b.seq (sH2.seq (sH3.seq (sH4.seq (sHalve.seq hloop))))))
  refine (hall.mono ?_).out ?_
  · have h1 : cb B 620 2 ≤ cb B 620 3 := cb_d (by omega)
    have h2 : cb B 104 1 ≤ cb B 104 3 := cb_d (by omega)
    have h3 : cb B 650 2 ≤ cb B 650 3 := cb_d (by omega)
    have h4 : (n / 2) * (cb B 6500 2 + 4) + 2 ≤ cb B 6600 3 := by
      have : n / 2 + 1 ≤ B + 1 := by omega
      unfold cb
      have hB2 : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have h1 : 6500 * (B + 1) ^ 2 + 4 ≤ 6550 * (B + 1) ^ 2 := by omega
      have h2 : (n / 2) * (6500 * (B + 1) ^ 2 + 4) ≤ (B + 1) * (6550 * (B + 1) ^ 2) :=
        Nat.mul_le_mul (by omega) h1
      have h3 : (B + 1) * (6550 * (B + 1) ^ 2) + 2 ≤ (B + 1) * (6600 * (B + 1) ^ 2) := by grind
      calc (n / 2) * (6500 * (B + 1) ^ 2 + 4) + 2
          ≤ (B + 1) * (6600 * (B + 1) ^ 2) := by omega
        _ = 6600 * (B + 1) ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm _ (B + 1)]; grind
    have hB3 : 1 ≤ (B + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    unfold cb at h1 h2 h3 h4 ⊢; omega
  · simp only [List.nil_append, Out, Nat.sub_self, Nat.zero_add]
    unfold encodeClassicalCircuit encodeHeader innerProdCircuit E
    simp [encodeNat, encodeNatBits, encodeNatBitsAux, innerProdNG]

/-- **PROVED.** `innerProdCircuit` is P-uniform. -/
theorem innerProdCircuit_pUniform : PUniformClassical innerProdCircuit := by
  unfold PUniformClassical
  have hB : PolyBounded (fun n => 4 * (n + 2) + 20 + 1) :=
    ⟨30, 1, fun n => by show 4 * (n + 2) + 20 + 1 ≤ 30 * (n + 1) ^ 1; simp; omega⟩
  have hcost : PolyBounded (fun n => cb (4 * (n + 2) + 20) 9000 3) :=
    PolyBounded.mono (fun n => by unfold cb; show _ ≤ 9000 * ((4 * (n + 2) + 20 + 1) * ((4 * (n + 2) + 20 + 1) * (4 * (n + 2) + 20 + 1))); grind)
      (PolyBounded.scale 9000 (PolyBounded.mul hB (PolyBounded.mul hB hB)))
  refine polyTime_compose polyTimeComputable_nil innerProdEmitter
    (fun n => encodeClassicalCircuit (innerProdCircuit n)) _ hcost ?_
  intro n
  obtain ⟨cost, hle, hexec⟩ := innerProdEmitter_spec n
  exact ⟨_, _, cost, hle, hexec⟩

/-- **PROVED.** The mod-2 inner-product language `innerProdLang` belongs to `UniformP`. -/
theorem innerProdLang_in_uniformP : UniformP innerProdLang :=
  ⟨innerProdCircuit, innerProdCircuit_pUniform, innerProdCircuit_size_poly.1,
    innerProdCircuit_size_poly.2, innerProdCircuit_decides⟩

/-- **UNCONDITIONAL REFUTATION OF `LogToffoliConjecture`**:
    `innerProdLang ∈ UniformP ⊆ UniformBQP`, yet by `LogToffoliSimulation.innerProd_not_logToffoli`
    no `LogToffoli` quantum family (even non-uniform) can decide `innerProdLang`.
    Hence raw Toffoli count is NOT equivalent to `P = BQP`; the true Toffoli-side barrier is
    *post-Hadamard* Toffoli count (`SplitLogToffoli`). -/
theorem not_logToffoliConjecture : ¬ LogToffoliConjecture := by
  intro hConj
  have hBQP : UniformBQP innerProdLang := uniform_p_subset_bqp innerProdLang innerProdLang_in_uniformP
  obtain ⟨f, _, _, _, hDec, hLogT⟩ := hConj innerProdLang hBQP
  exact innerProd_not_logToffoli ⟨f, hDec, hLogT⟩

/-! ## 3. Verified P-Uniform Emitter for `compileSplitLogToffoli` -/

/-- Count post-Hadamard Toffoli gates (Toffolis occurring at or after the first `.h`) into `rH`,
    using `rI1` as a 0/1 flag (`0` = before first Hadamard, `1` = at/after first Hadamard). -/
def nxPostT {m : Nat} : QGate m → Nat × Nat → Nat × Nat
  | .h _, (t, _) => (t, 1)
  | .toffoli _ _ _ _ _, (t, fl) => (if fl = 0 then t else t + 1, fl)
  | .x _, st => st
  | .cnot _ _ _, st => st

theorem scanFold_nxPostT_flag1 {m : Nat} : ∀ (gs : List (QGate m)) (t : Nat),
    scanFold nxPostT gs (t, 1) = (t + toffoliCount gs, 1)
  | [], t => by simp [scanFold, toffoliCount]
  | g :: gs, t => by
    cases g <;> simp [scanFold, nxPostT, toffoliCount, scanFold_nxPostT_flag1 gs] <;> omega

theorem scanFold_nxPostT_flag0 {m : Nat} : ∀ (gs : List (QGate m)) (t : Nat),
    (scanFold nxPostT gs (t, 0)).1 = t + toffoliCount (splitAtFirstH gs).2 ∧
    (scanFold nxPostT gs (t, 0)).2 ≤ 1
  | [], t => by simp [scanFold, splitAtFirstH, toffoliCount]
  | g :: gs, t => by
    cases g with
    | h q =>
      simp only [scanFold, nxPostT, splitAtFirstH, toffoliCount]
      rw [scanFold_nxPostT_flag1 gs t]
      exact ⟨rfl, Nat.le_refl 1⟩
    | x q =>
      simpa [scanFold, nxPostT, splitAtFirstH] using scanFold_nxPostT_flag0 gs t
    | cnot c q h =>
      simpa [scanFold, nxPostT, splitAtFirstH] using scanFold_nxPostT_flag0 gs t
    | toffoli c1 c2 q h1 h2 =>
      simpa [scanFold, nxPostT, splitAtFirstH] using scanFold_nxPostT_flag0 gs t

theorem scanOut_nil_postT {m : Nat} : ∀ (gs : List (QGate m)) (a : Nat × Nat),
    scanOut (fun (_ : QGate m) (_ : Nat × Nat) => ([] : List OutSym)) nxPostT gs a = []
  | [], _ => rfl
  | _ :: gs, a => by rw [scanOut, scanOut_nil_postT gs]; rfl

def countPostT : Stmt NR :=
  .seq (scan .skip .skip (.ifZ rI1 .skip (.inc rH)) (.ifZ rI1 (.inc rI1) .skip)) (clear rI1)

theorem countPostT_spec {w : List OutSym} {m : Nat} (B : Nat) (σ : Regs NR) (hc : Clean σ)
    (hFL : σ rFL = 0) (hG1 : σ rG1 = 0) (hG2 : σ rG2 = 0) (hG3 : σ rG3 = 0)
    (hH : σ rH = 0) (hI1 : σ rI1 = 0) (hm : m ≤ B) (gs : List (QGate m)) (pre : List OutSym)
    (hw : w = pre ++ encodeQuantumGates gs) (hlen : gs.length + 1 ≤ B) :
    Runs w countPostT σ pre.length (setR σ rH (toffoliCount (splitAtFirstH gs).2)) w.length
      (cb B 950 3) [] := by
  let St : Nat × Nat → Regs NR := fun a => setR (setR σ rH a.1) rI1 a.2
  have hs := scan_spec (w := w) B 10 2 (by decide)
    .skip .skip (.ifZ rI1 .skip (.inc rH)) (.ifZ rI1 (.inc rI1) .skip)
    St nxPostT (fun _ _ => [])
    (fun a => (hc.setR _ (by decide) _).setR _ (by decide) _)
    (fun a => by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [St, setR_other] <;> assumption)
    hm (fun _ a => a.2 ≤ 1)
    (fun g a _ => by cases g <;> simp [nxPostT] <;> split <;> omega)
    (fun _ _ _ p _ => (Runs.skip _ p).mono (Nat.zero_le _))
    (fun _ _ _ _ _ p _ => (Runs.skip _ p).mono (Nat.zero_le _))
    (fun _ a c1 c2 t _ _ p _ => by
      let ρ := setR (setR (setR (setR (St a) rFL 1) rG1 c1) rG2 c2) rG3 t
      have hI : ρ rI1 = a.2 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      cases hfl : a.2 with
      | zero =>
        have h : Runs w (.ifZ rI1 .skip (.inc rH)) ρ p ρ p 2 [] :=
          ⟨2, Nat.le_refl _, Exec.ifZT (by rw [hI, hfl]) (Exec.skip _ _)⟩
        have hfin : ρ = setR (setR (setR (setR (St (nxPostT (.toffoli c1 c2 t ‹_› ‹_›) a)) rFL 1) rG1 c1) rG2 c2) rG3 t := by
          simp [ρ, St, nxPostT, hfl]
        rw [← hfin]
        exact h.mono (by unfold cb; grind)
      | succ f =>
        have hinc := Exec.inc (w := w) rH ρ p
        have h : Runs w (.ifZ rI1 .skip (.inc rH)) ρ p (setR ρ rH (ρ rH + 1)) p 5 [] :=
          ⟨5, Nat.le_refl _, Exec.ifZF (by rw [hI, hfl]; omega) hinc⟩
        have hfin : setR ρ rH (ρ rH + 1) =
            setR (setR (setR (setR (St (nxPostT (.toffoli c1 c2 t ‹_› ‹_›) a)) rFL 1) rG1 c1) rG2 c2) rG3 t := by
          simp (disch := decide) only [ρ, St, nxPostT, hfl, Nat.succ_ne_zero, ↓reduceIte, setR_other, setR_same]
          regs_eq
        rw [hfin] at h
        exact h.mono (by unfold cb; grind))
    (fun _ a t p ha => by
      let ρ := setR (setR (St a) rFL 1) rG3 t
      have hI : ρ rI1 = a.2 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      cases hfl : a.2 with
      | zero =>
        have h : Runs w (.ifZ rI1 (.inc rI1) .skip) ρ p (setR ρ rI1 (ρ rI1 + 1)) p 3 [] :=
          ⟨3, Nat.le_refl _, Exec.ifZT (by rw [hI, hfl]) (Exec.inc rI1 ρ p)⟩
        have hfin : setR ρ rI1 (ρ rI1 + 1) =
            setR (setR (St (nxPostT (.h t) a)) rFL 1) rG3 t := by
          simp (disch := decide) only [ρ, St, nxPostT, hfl, setR_other, setR_same]
          regs_eq
        rw [hfin] at h
        exact h.mono (by unfold cb; grind)
      | succ f =>
        have hf0 : f = 0 := by omega
        subst hf0
        have h : Runs w (.ifZ rI1 (.inc rI1) .skip) ρ p ρ p 4 [] :=
          ⟨4, Nat.le_refl _, Exec.ifZF (by rw [hI, hfl]; omega) (Exec.skip _ _)⟩
        have hfin : ρ = setR (setR (St (nxPostT (.h t) a)) rFL 1) rG3 t := by
          simp [ρ, St, nxPostT, hfl]
        rw [← hfin]
        exact h.mono (by unfold cb; grind))
    gs (0, 0) pre hw hlen (Nat.zero_le 1)
  have hst0 : St (0, 0) = σ := by
    simp only [St]; rw [setR_of_eq _ _ _ hH, setR_of_eq _ _ _ hI1]
  rw [hst0, scanOut_nil_postT] at hs
  obtain ⟨hf1, hf2⟩ := scanFold_nxPostT_flag0 gs 0
  rw [Nat.zero_add] at hf1
  have hcl := clear_spec (w := w) rI1 (St (scanFold nxPostT gs (0, 0))) w.length
  have hI1v : St (scanFold nxPostT gs (0, 0)) rI1 = (scanFold nxPostT gs (0, 0)).2 := by
    simp [St, setR_same]
  rw [hI1v] at hcl
  have hfin : setR (St (scanFold nxPostT gs (0, 0))) rI1 0 =
      setR σ rH (toffoliCount (splitAtFirstH gs).2) := by
    simp only [St, setR_setR, hf1]
    funext r
    by_cases h1 : r = rI1; · subst h1; simp (disch := decide) only [setR_same, setR_other, hI1]
    by_cases h2 : r = rH; · subst h2; simp (disch := decide) only [setR_same, setR_other]
    simp [setR_other _ _ h1, setR_other _ _ h2]
  rw [hfin] at hcl
  refine ((hs.seq hcl).mono ?_).out (by simp)
  unfold cb; grind


private theorem clifford_Ac_le_postAc {n : Nat} (c : QuantumCircuit n) :
    CliffordUniform.Ac c ≤ Ac (postCircuit c) := by
  have hRA : Rc (postCircuit c) ≤ Ac (postCircuit c) := (lt_bounds (postCircuit c)).2.2.2.2.2.2.1
  have h1 : 3 * (n + c.ancillas) + 4 ≤ Rc (postCircuit c) := by
    unfold Rc Mc postCircuit; dsimp only; omega
  unfold CliffordUniform.Ac; omega

/-! ### Prefix gate emitter (`compilePreNG (Ac cp) pre`) -/

private def ePreA : Ex NR := .add (.reg rA) (.reg rG1)
private def ePreB : Ex NR := .add (.reg rA) (.reg rG2)
private def ePreT : Ex NR := .add (.reg rA) (.reg rG3)

private theorem sm_ePreA : Small ePreA := by decide
private theorem sm_ePreB : Small ePreB := by decide
private theorem sm_ePreT : Small ePreT := by decide

private def nxPreFl {m : Nat} : QGate m → Nat → Nat
  | .h _, _ => 1
  | _, fl => fl

private def outPre {m : Nat} (W A2 : Nat) : QGate m → Nat → List OutSym
  | g, fl => if fl = 0 then E W (compilePreGateNG A2 g) else []

private theorem scanFold_nxPreFl_1 {m : Nat} : ∀ (gs : List (QGate m)),
    scanFold nxPreFl gs 1 = 1
  | [] => rfl
  | g :: gs => by cases g <;> simp [scanFold, nxPreFl, scanFold_nxPreFl_1 gs]

private theorem scanOut_outPre_1 {m : Nat} (W A2 : Nat) : ∀ (gs : List (QGate m)),
    scanOut (outPre W A2) nxPreFl gs 1 = []
  | [] => rfl
  | g :: gs => by
    cases g <;> simp [scanOut, outPre, nxPreFl, scanOut_outPre_1 W A2 gs]

private theorem scanOut_outPre_0 {m : Nat} (W A2 : Nat) : ∀ (gs : List (QGate m)),
    scanOut (outPre W A2) nxPreFl gs 0 = E W (compilePreNG A2 (splitAtFirstH gs).1) ∧
    scanFold nxPreFl gs 0 ≤ 1
  | [] => ⟨by simp [scanOut, splitAtFirstH, compilePreNG, E, encodeClassicalGates], Nat.zero_le 1⟩
  | g :: gs => by
    cases g with
    | h t =>
      refine ⟨?_, ?_⟩
      · simp [scanOut, outPre, nxPreFl, compilePreGateNG, splitAtFirstH, compilePreNG,
          scanOut_outPre_1 W A2 gs, E, encodeClassicalGates]
      · simp [scanFold, nxPreFl, scanFold_nxPreFl_1 gs]
    | x t =>
      obtain ⟨ho, hf⟩ := scanOut_outPre_0 W A2 gs
      exact ⟨by simp [scanOut, outPre, nxPreFl, splitAtFirstH, compilePreNG, E_append, ho],
        by simpa [scanFold, nxPreFl] using hf⟩
    | cnot c t h =>
      obtain ⟨ho, hf⟩ := scanOut_outPre_0 W A2 gs
      exact ⟨by simp [scanOut, outPre, nxPreFl, splitAtFirstH, compilePreNG, E_append, ho],
        by simpa [scanFold, nxPreFl] using hf⟩
    | toffoli c1 c2 t h1 h2 =>
      obtain ⟨ho, hf⟩ := scanOut_outPre_0 W A2 gs
      exact ⟨by simp [scanOut, outPre, nxPreFl, splitAtFirstH, compilePreNG, E_append, ho],
        by simpa [scanFold, nxPreFl] using hf⟩

/-- Emit `E (Wc cp) (compilePreNG (Ac cp) (splitAtFirstH c.gates).1)` starting from `LTG cp`
    on tape `w = encodeQuantumCircuit c`. -/
def emitPreStage : Stmt NR :=
  .seq .rewind
    (.seq CliffordUniform.skipHdr
      (.seq (scan
        (.ifZ rI1 (notM ePreT) .skip)
        (.ifZ rI1 (copyM ePreA ePreT) .skip)
        (.ifZ rI1 (andM ePreA ePreB ePreT) .skip)
        (.ifZ rI1 (.inc rI1) .skip))
        (clear rI1)))

theorem emitPreStage_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + c.ancillas + Ac (postCircuit c)) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (p : Nat) (hp : p ≤ (encodeQuantumCircuit c).length) :
    let cp := postCircuit c
    let w := encodeQuantumCircuit c
    Runs w emitPreStage (LTG cp) p (LTG cp) w.length (cb B 20000 3)
      (E (Wc cp) (compilePreNG (Ac cp) (splitAtFirstH c.gates).1)) := by
  intro cp w
  have hM : n + c.ancillas ≤ B := by omega
  have hG : c.gates.length + 1 ≤ B := by
    have := CliffordUniform.length_le_encodeQuantumCircuit c; omega
  have hWc : Wc cp = n + c.ancillas + Ac cp := rfl
  have hAc_eq : Ac cp = Ac (postCircuit c) := rfl
  have hBc : 100 * (n + CliffordUniform.Ac c) + 100 + w.length ≤ B := by
    have := clifford_Ac_le_postAc c; dsimp only [w] at *; omega
  have s0 := Runs.rewind (w := w) (LTG cp) p
  have s1 := CliffordUniform.skipHdr_spec c B hBc (LTG cp) (LTG_clean cp) (LTG_hi cp rC1 (by decide))
  let St : Nat → Regs NR := fun fl => setR (LTG cp) rI1 fl
  have h4W : 4 * Wc cp + 10 ≤ B := by rw [hWc, hAc_eq]; omega
  have hs := scan_spec (w := w) B 10000 2 (by decide)
    (.ifZ rI1 (notM ePreT) .skip)
    (.ifZ rI1 (copyM ePreA ePreT) .skip)
    (.ifZ rI1 (andM ePreA ePreB ePreT) .skip)
    (.ifZ rI1 (.inc rI1) .skip)
    St nxPreFl (outPre (Wc cp) (Ac cp))
    (fun fl => (LTG_clean cp).setR _ (by decide) _)
    (fun fl => by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [St, setR_other] <;> exact LTG_hi cp _ (by decide))
    hM (fun _ fl => fl ≤ 1)
    (fun g fl hfl => by cases g <;> simp [nxPreFl] <;> omega)
    (fun _ fl t q _ => by
      let ρ := setR (setR (St fl) rFL 1) rG3 t.val
      have hI : ρ rI1 = fl := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hA : ρ rA = Ac cp := by simp (disch := decide) only [ρ, St, setR_other, LTG_A]
      have hW : ρ rW = Wc cp := by simp (disch := decide) only [ρ, St, setR_other, LTG_W]
      have hT : ρ rG3 = t.val := by simp [ρ, setR_same]
      cases fl with
      | zero =>
        have hcρ : Clean ρ := (((LTG_clean cp).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
        have hm := notM_spec (w := w) B ePreT sm_ePreT ρ q hcρ
          (by simp [ePreT, Ex.AllLe, Ex.eval, hA, hT]; have := t.isLt; omega)
          (by simp [ePreT, Ex.eval, hA, hT, hW, hWc]; have := t.isLt; omega)
        rw [hW] at hm
        obtain ⟨cc, hcc, he⟩ := hm
        refine ⟨cc + 2, by unfold cb at hcc ⊢; grind, ?_⟩
        simpa [outPre, compilePreGateNG, nxPreFl, ePreT, Ex.eval, hA, hT] using Exec.ifZT hI he
      | succ f =>
        refine ⟨4, by unfold cb; grind, ?_⟩
        simpa [outPre, nxPreFl] using Exec.ifZF (by rw [hI]; omega) (Exec.skip ρ q))
    (fun _ fl a t _ q _ => by
      let ρ := setR (setR (setR (St fl) rFL 1) rG1 a.val) rG3 t.val
      have hI : ρ rI1 = fl := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hA : ρ rA = Ac cp := by simp (disch := decide) only [ρ, St, setR_other, LTG_A]
      have hW : ρ rW = Wc cp := by simp (disch := decide) only [ρ, St, setR_other, LTG_W]
      have h1 : ρ rG1 = a.val := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have h3 : ρ rG3 = t.val := by simp [ρ, setR_same]
      cases fl with
      | zero =>
        have hcρ : Clean ρ := ((((LTG_clean cp).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
        have hm := copyM_spec (w := w) B ePreA ePreT sm_ePreA sm_ePreT ρ q hcρ
          (by simp [ePreA, Ex.AllLe, Ex.eval, hA, h1]; have := a.isLt; omega)
          (by simp [ePreT, Ex.AllLe, Ex.eval, hA, h3]; have := t.isLt; omega)
          (by simp [ePreA, ePreT, Ex.eval, hA, h1, h3, hW, hWc]; have := a.isLt; have := t.isLt; omega)
        rw [hW] at hm
        obtain ⟨cc, hcc, he⟩ := hm
        refine ⟨cc + 2, by unfold cb at hcc ⊢; grind, ?_⟩
        simpa [outPre, compilePreGateNG, nxPreFl, ePreA, ePreT, Ex.eval, hA, h1, h3] using Exec.ifZT hI he
      | succ f =>
        refine ⟨4, by unfold cb; grind, ?_⟩
        simpa [outPre, nxPreFl] using Exec.ifZF (by rw [hI]; omega) (Exec.skip ρ q))
    (fun _ fl a b t _ _ q _ => by
      let ρ := setR (setR (setR (setR (St fl) rFL 1) rG1 a.val) rG2 b.val) rG3 t.val
      have hI : ρ rI1 = fl := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hA : ρ rA = Ac cp := by simp (disch := decide) only [ρ, St, setR_other, LTG_A]
      have hW : ρ rW = Wc cp := by simp (disch := decide) only [ρ, St, setR_other, LTG_W]
      have h1 : ρ rG1 = a.val := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have h2 : ρ rG2 = b.val := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have h3 : ρ rG3 = t.val := by simp [ρ, setR_same]
      cases fl with
      | zero =>
        have hcρ : Clean ρ := (((((LTG_clean cp).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
        have hm := andM_spec (w := w) B ePreA ePreB ePreT sm_ePreA sm_ePreB sm_ePreT ρ q hcρ
          (by simp [ePreA, Ex.AllLe, Ex.eval, hA, h1]; have := a.isLt; omega)
          (by simp [ePreB, Ex.AllLe, Ex.eval, hA, h2]; have := b.isLt; omega)
          (by simp [ePreT, Ex.AllLe, Ex.eval, hA, h3]; have := t.isLt; omega)
          (by simp [ePreA, ePreB, ePreT, Ex.eval, hA, h1, h2, h3, hW, hWc]; have := a.isLt; have := b.isLt; have := t.isLt; omega)
        rw [hW] at hm
        obtain ⟨cc, hcc, he⟩ := hm
        refine ⟨cc + 2, by unfold cb at hcc ⊢; grind, ?_⟩
        simpa [outPre, compilePreGateNG, nxPreFl, ePreA, ePreB, ePreT, Ex.eval, hA, h1, h2, h3] using Exec.ifZT hI he
      | succ f =>
        refine ⟨4, by unfold cb; grind, ?_⟩
        simpa [outPre, nxPreFl] using Exec.ifZF (by rw [hI]; omega) (Exec.skip ρ q))
    (fun _ fl t q hfl => by
      let ρ := setR (setR (St fl) rFL 1) rG3 t.val
      have hI : ρ rI1 = fl := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      cases fl with
      | zero =>
        have h : Runs w (.ifZ rI1 (.inc rI1) .skip) ρ q (setR ρ rI1 (ρ rI1 + 1)) q 3 [] :=
          ⟨3, Nat.le_refl _, Exec.ifZT hI (Exec.inc rI1 ρ q)⟩
        have hfin : setR ρ rI1 (ρ rI1 + 1) = setR (setR (St (nxPreFl (.h t) 0)) rFL 1) rG3 t.val := by
          simp (disch := decide) only [ρ, St, nxPreFl, setR_other, setR_same]; regs_eq
        rw [hfin] at h
        refine (h.mono (by unfold cb; grind)).out ?_
        simp [outPre, compilePreGateNG, E, encodeClassicalGates]
      | succ f =>
        have hf0 : f = 0 := by omega
        subst hf0
        have h : Runs w (.ifZ rI1 (.inc rI1) .skip) ρ q ρ q 4 [] :=
          ⟨4, Nat.le_refl _, Exec.ifZF (by rw [hI]; omega) (Exec.skip ρ q)⟩
        have hfin : ρ = setR (setR (St (nxPreFl (.h t) 1)) rFL 1) rG3 t.val := by
          simp [ρ, St, nxPreFl]
        rw [← hfin]
        exact (h.mono (by unfold cb; grind)).out (by simp [outPre]))
    c.gates 0 (encodeHeader c.ancillas c.output.val) rfl hG (Nat.zero_le 1)
  have hst0 : St 0 = LTG cp := setR_of_eq _ _ _ (LTG_hi cp rI1 (by decide))
  rw [hst0] at hs
  obtain ⟨ho, hf⟩ := scanOut_outPre_0 (Wc cp) (Ac cp) c.gates
  rw [ho] at hs
  have hcl := clear_spec (w := w) rI1 (St (scanFold nxPreFl c.gates 0)) w.length
  have hI1v : St (scanFold nxPreFl c.gates 0) rI1 = scanFold nxPreFl c.gates 0 := by simp [St, setR_same]
  rw [hI1v] at hcl
  have hfin : setR (St (scanFold nxPreFl c.gates 0)) rI1 0 = LTG cp := by
    simp only [St, setR_setR]; exact setR_of_eq _ _ _ (LTG_hi cp rI1 (by decide))
  rw [hfin] at hcl
  refine ((s0.seq (s1.seq (hs.seq hcl))).mono ?_).out (by simp)
  have h1 : p + 2 ≤ cb B 3 3 := by unfold cb; grind
  have h2 : cb B 200 1 ≤ cb B 200 3 := cb_d (by omega)
  have h3 : 6 * scanFold nxPreFl c.gates 0 + 2 ≤ cb B 10 3 := by unfold cb; grind
  unfold cb at h1 h2 h3 ⊢; grind

/-! ### Setup + header + prefix emission leading directly to `LTG (postCircuit c)` -/

private def eSplitAnc : Ex NR := .add (.reg rANC) (.reg rA)

/-- Setup stage for `compileSplitLogToffoli`:
    1. Parse `c.ancillas` and `c.output`, count post-H Toffolis into `rH`, run `ltLayout`;
    2. Emit `encodeHeader (c.ancillas + Ac cp) (OUTc cp)`;
    3. Transition registers to `LTG (postCircuit c)` (`rN := rM`, `rANC := 0`, `rW := rM + rA`);
    4. Emit `E (Wc cp) (compilePreNG (Ac cp) pre)`. -/
def splitSetupAndPre : Stmt NR :=
  .seq .rewind
    (.seq (readN rANC)
      (.seq (readN rOQ)
        (.seq countPostT
          (.seq ltLayout
            (.seq (setE rTmp eSplitAnc)
              (.seq (emitN rTmp)
                (.seq (.emit .sep)
                  (.seq (emitN rOC)
                    (.seq (.emit .sep)
                      (.seq (clear rTmp)
                        (.seq (clear rN)
                          (.seq (setE rN (.reg rM))
                            (.seq (clear rANC)
                              (.seq (clear rW)
                                (.seq (setE rW (.add (.reg rM) (.reg rA)))
                                  emitPreStage)))))))))))))))

theorem splitSetupAndPre_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + c.ancillas + Ac (postCircuit c)) + 100 + (encodeQuantumCircuit c).length ≤ B) :
    let cp := postCircuit c
    let w := encodeQuantumCircuit c
    Runs w splitSetupAndPre (init0 n) w.length (LTG cp) w.length (cb B 40000 3)
      (encodeHeader (splitAnc c) (OUTc cp) ++
        E (Wc cp) (compilePreNG (Ac cp) (splitAtFirstH c.gates).1)) := by
  intro cp w
  obtain ⟨_, _, hMA, _, _, _, _, _, _, _, hOCA, _⟩ := lt_bounds cp
  have hG : c.gates.length + 1 ≤ B := by
    have := CliffordUniform.length_le_encodeQuantumCircuit c; omega
  have hc0 : Clean (init0 n) := fun s hs => by
    unfold init0
    have : s.val ≠ 0 := fun e => by have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
    simp [this]
  have hz0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have r0 := Runs.rewind (w := w) (init0 n) w.length
  have r1 := readN_spec (w := w) B rANC (by decide) (init0 n) hc0 (hz0 rANC (by decide)) []
    (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) c.ancillas
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by omega)
  let p1 := (encodeNat c.ancillas ++ [OutSym.sep]).length
  rw [show ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 = p1 by simp [p1]] at r1
  let ρ1 := setR (init0 n) rANC c.ancillas
  have hc1 : Clean ρ1 := hc0.setR rANC (by decide) _
  have r2 := readN_spec (w := w) B rOQ (by decide) ρ1 hc1
    (by simp (disch := decide) only [ρ1, setR_other]; exact hz0 rOQ (by decide))
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by simp [w, encodeQuantumCircuit, encodeHeader, List.append_assoc])
    (by have := c.output.isLt; omega)
  let p2 := (encodeHeader c.ancillas c.output.val).length
  rw [show p1 + (encodeNat c.output.val).length + 1 = p2 by
    simp [p1, p2, encodeHeader, List.length_append]; omega] at r2
  let ρ2 := setR ρ1 rOQ c.output.val
  have hc2 : Clean ρ2 := hc1.setR rOQ (by decide) _
  have r3 := countPostT_spec (w := w) B ρ2 hc2
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rFL (by decide))
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rG1 (by decide))
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rG2 (by decide))
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rG3 (by decide))
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rH (by decide))
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rI1 (by decide))
    (by omega) c.gates (encodeHeader c.ancillas c.output.val) rfl hG
  -- Apply ltLayout_spec to cPostWithAnc = { ancillas := c.ancillas, gates := post, output := c.output }
  let cPA : QuantumCircuit n :=
    { ancillas := c.ancillas, gates := (splitAtFirstH c.gates).2, output := c.output }
  have hM_eq : Mc cPA = Mc cp := by simp [Mc, cPA, cp, postCircuit]
  have hT_eq : Tc cPA = Tc cp := rfl
  have hK_eq : Kc cPA = Kc cp := rfl
  have hV_eq : Vc cPA = Vc cp := rfl
  have hN_eq : Nc cPA = Nc cp := rfl
  have hR_eq : Rc cPA = Rc cp := by simp [Rc, hM_eq, hT_eq]
  have hQ_eq : Qc cPA = Qc cp := by simp [Qc, hN_eq, hR_eq]
  have hXE_eq : XEc cPA = XEc cp := by simp [XEc, hV_eq, hQ_eq]
  have hOC_eq : OUTc cPA = OUTc cp := by simp [OUTc, hXE_eq, hN_eq]
  have hA_eq : Ac cPA = Ac cp := by simp [Ac, hOC_eq]
  have hOCA : OUTc cp ≤ Ac cp := (lt_bounds cp).2.2.2.2.2.2.2.2.2.2.1
  have hB' : 100 * (n + c.ancillas + Ac cp) + 100 + w.length ≤ B := hB
  have r4 := ltLayout_spec (w := w) cPA B w.length (by rw [hA_eq]; omega)
  let ρ4 := LTG cPA
  have hc4 : Clean ρ4 := LTG_clean cPA
  have r5 := setE_to (w := w) B rTmp (by decide) eSplitAnc (by decide) ρ4 w.length hc4
    (by simp [eSplitAnc, Ex.AllLe, Ex.eval, ρ4, LTG_ANC, LTG_A, hA_eq, cPA]; omega)
    (LTG_hi cPA rTmp (by decide)) (splitAnc c)
    (by simp [eSplitAnc, Ex.eval, ρ4, LTG_ANC, LTG_A, cPA, hA_eq, splitAnc, cp]) (by decide)
  let ρ5 := setR ρ4 rTmp (splitAnc c)
  have hc5 : Clean ρ5 := hc4.setR rTmp (by decide) _
  have r6 := emitN_spec (w := w) B rTmp (by decide) (by decide) ρ5 w.length
    (hc5 _ (by decide)) (hc5 _ (by decide)) (hc5 _ (by decide)) (hc5 _ (by decide))
    (by simp [ρ5, setR_same, splitAnc]; omega)
  have r7 := Runs.emit (w := w) OutSym.sep ρ5 w.length
  have r8 := emitN_spec (w := w) B rOC (by decide) (by decide) ρ5 w.length
    (hc5 _ (by decide)) (hc5 _ (by decide)) (hc5 _ (by decide)) (hc5 _ (by decide))
    (by simp (disch := decide) only [ρ5, setR_other, ρ4, LTG_OC, hOC_eq]; omega)
  have r9 := Runs.emit (w := w) OutSym.sep ρ5 w.length
  have r10 := clear_spec (w := w) rTmp ρ5 w.length
  have h10_v : ρ5 rTmp = splitAnc c := by simp [ρ5, setR_same]
  rw [h10_v] at r10
  have h10_eq : setR ρ5 rTmp 0 = ρ4 := by
    simp only [ρ5, setR_setR]; exact setR_of_eq _ _ _ (LTG_hi cPA rTmp (by decide))
  rw [h10_eq] at r10
  -- Now transition ρ4 = LTG cPA to LTG cp: clear rN, set rN := M, clear rANC, clear rW, set rW := M + Ac cp
  have r11a := clear_spec (w := w) rN ρ4 w.length
  have h11a_v : ρ4 rN = n := LTG_N cPA
  rw [h11a_v] at r11a
  let ρ11a := setR ρ4 rN 0
  have hc11a : Clean ρ11a := hc4.setR rN (by decide) 0
  have r11 := setE_to (w := w) B rN (by decide) (.reg rM) (by decide) ρ11a w.length hc11a
    (by simp (disch := decide) only [Ex.AllLe, ρ11a, setR_other, ρ4, LTG_M, Mc, cPA]; omega)
    (by simp [ρ11a, setR_same]) (n + c.ancillas)
    (by simp (disch := decide) only [Ex.eval, ρ11a, setR_other, ρ4, LTG_M, Mc, cPA]) (by decide)
  let ρ11 := setR ρ4 rN (n + c.ancillas)
  have h11_eq : setR ρ11a rN (n + c.ancillas) = ρ11 := by simp [ρ11a, ρ11, setR_setR]
  rw [h11_eq] at r11
  have r12 := clear_spec (w := w) rANC ρ11 w.length
  have h12_v : ρ11 rANC = c.ancillas := by
    simp (disch := decide) only [ρ11, setR_other, ρ4, LTG_ANC, cPA]
  rw [h12_v] at r12
  let ρ12 := setR ρ11 rANC 0
  have hc12 : Clean ρ12 := (hc4.setR rN (by decide) _).setR rANC (by decide) _
  have r13a := clear_spec (w := w) rW ρ12 w.length
  have h13a_v : ρ12 rW = Wc cPA := by
    simp (disch := decide) only [ρ12, ρ11, setR_other, ρ4, LTG_W]
  rw [h13a_v] at r13a
  let ρ13a := setR ρ12 rW 0
  have hc13a : Clean ρ13a := hc12.setR rW (by decide) 0
  have r13 := setE_to (w := w) B rW (by decide) (.add (.reg rM) (.reg rA)) (by decide) ρ13a w.length hc13a
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ13a, ρ12, ρ11, setR_other, ρ4, LTG_M, LTG_A, Mc, cPA, hA_eq]; omega)
    (by simp [ρ13a, setR_same]) (Wc cp)
    (by simp (disch := decide) only [Ex.eval, ρ13a, ρ12, ρ11, setR_other, ρ4, LTG_M, LTG_A, Mc, cPA, hA_eq, Wc, cp, postCircuit]) (by decide)
  have h13_eq : setR ρ13a rW (Wc cp) = setR ρ12 rW (Wc cp) := by simp [ρ13a, setR_setR]
  rw [h13_eq] at r13
  have hLTG_eq : setR ρ12 rW (Wc cp) = LTG cp := by
    funext r
    by_cases hW : r = rW; · subst hW; simp [setR_same, LTG_W]
    by_cases hANC : r = rANC; · subst hANC; simp (disch := decide) only [setR_other, ρ12, setR_same, LTG_ANC, cp, postCircuit]
    by_cases hN : r = rN; · subst hN; simp (disch := decide) only [setR_other, ρ12, ρ11, setR_same, LTG_N, cp, postCircuit]
    simp only [setR_other _ _ hW, ρ12, setR_other _ _ hANC, ρ11, setR_other _ _ hN, ρ4]
    have hOQ : cPA.output.val = cp.output.val := rfl
    have hinit : init0 n r = init0 (n + c.ancillas) r := by
      unfold init0; have : r.val ≠ 0 := fun e => hN (Fin.ext e); simp [this]
    simp [LTG, setR, hW, hANC, hA_eq, hOC_eq, hXE_eq, hQ_eq, hN_eq, hV_eq, hR_eq, hK_eq, hM_eq, hT_eq, hinit]; rfl
  rw [hLTG_eq] at r13
  have r14 := emitPreStage_spec c B hB w.length (Nat.le_refl _)
  have hB3 : 1 ≤ (B + 1) ^ 3 := Nat.one_le_pow 3 (B + 1) (by omega)
  have hB1 : B + 1 ≤ (B + 1) ^ 3 := by
    calc B + 1 = (B + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (B + 1) * ((B + 1) * (B + 1)) := Nat.mul_le_mul_left _ (Nat.mul_pos (by omega) (by omega))
      _ = (B + 1) ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
  have a0 : w.length + 2 ≤ cb B 3 3 := by unfold cb; omega
  have a1 : cb B 200 2 ≤ cb B 200 3 := cb_d (by omega)
  have a2 : cb B 7000 2 ≤ cb B 7000 3 := cb_d (by omega)
  have a3 : cb B 620 2 ≤ cb B 620 3 := cb_d (by omega)
  have a4 : cb B 104 1 ≤ cb B 104 3 := cb_d (by omega)
  have a5 : 6 * splitAnc c + 2 ≤ cb B 8 3 := by unfold splitAnc cb; omega
  have a6 : 6 * c.ancillas + 2 ≤ cb B 8 3 := by unfold cb; omega
  have a7 : 6 * n + 2 ≤ cb B 8 3 := by unfold cb; omega
  have a8 : 6 * Wc cPA + 2 ≤ cb B 8 3 := by
    have : Wc cPA = n + Ac cp := by unfold Wc; rw [hA_eq]
    unfold cb; omega
  have hP2 := (r11a.seq (r11.seq (r12.seq (r13a.seq (r13.seq r14))))).mono (by
    unfold cb at a3 a6 a7 a8 ⊢; omega : _ ≤ cb B 22000 3)
  have hP1 := (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq (r10.seq hP2)))))).mono (by
    unfold cb at a3 a4 a5 ⊢; omega : _ ≤ cb B 24000 3)
  have hall := r0.seq (r1.seq (r2.seq (r3.seq (r4.seq hP1))))
  refine (hall.mono ?_).out ?_
  · unfold cb at a0 a1 a2 ⊢; omega
  · have h5t : ρ5 rTmp = splitAnc c := by simp [ρ5, setR_same]
    have h5o : ρ5 rOC = OUTc cp := by simp (disch := decide) only [ρ5, setR_other, ρ4, LTG_OC, hOC_eq]
    simp [h5t, h5o, encodeHeader, List.append_assoc]; rfl

/-! ### Backward conjugation over `post` inside `w = encodeQuantumCircuit c` -/

/-- Count `pre.length` into `rI1` and `post.length` into `rNG` using `rC1` as 0/1 flag. -/
private def nxSplitLen {m : Nat} : QGate m → Nat × Nat × Nat → Nat × Nat × Nat
  | .h _, (p, q, _) => (p, q + 1, 1)
  | _, (p, q, fl) => if fl = 0 then (p + 1, q, 0) else (p, q + 1, fl)

private theorem scanFold_nxSplitLen_1 {m : Nat} : ∀ (gs : List (QGate m)) (p q : Nat),
    scanFold nxSplitLen gs (p, q, 1) = (p, q + gs.length, 1)
  | [], p, q => by simp [scanFold]
  | g :: gs, p, q => by
    cases g <;> simp [scanFold, nxSplitLen, scanFold_nxSplitLen_1 gs] <;> omega

private theorem scanFold_nxSplitLen_0 {m : Nat} : ∀ (gs : List (QGate m)) (p q : Nat),
    (scanFold nxSplitLen gs (p, q, 0)).1 = p + (splitAtFirstH gs).1.length ∧
    (scanFold nxSplitLen gs (p, q, 0)).2.1 = q + (splitAtFirstH gs).2.length ∧
    (scanFold nxSplitLen gs (p, q, 0)).2.2 ≤ 1
  | [], p, q => by simp [scanFold, splitAtFirstH]
  | g :: gs, p, q => by
    cases g with
    | h t =>
      simp only [scanFold, nxSplitLen, splitAtFirstH, List.length_nil, List.length_cons]
      rw [scanFold_nxSplitLen_1 gs p (q + 1)]
      exact ⟨by simp, by simp; omega, Nat.le_refl 1⟩
    | x t =>
      have ih := scanFold_nxSplitLen_0 gs (p + 1) q
      simp only [scanFold, nxSplitLen, ↓reduceIte, splitAtFirstH, List.length_cons]
      exact ⟨by omega, ih.2.1, ih.2.2⟩
    | cnot c t h =>
      have ih := scanFold_nxSplitLen_0 gs (p + 1) q
      simp only [scanFold, nxSplitLen, ↓reduceIte, splitAtFirstH, List.length_cons]
      exact ⟨by omega, ih.2.1, ih.2.2⟩
    | toffoli c1 c2 t h1 h2 =>
      have ih := scanFold_nxSplitLen_0 gs (p + 1) q
      simp only [scanFold, nxSplitLen, ↓reduceIte, splitAtFirstH, List.length_cons]
      exact ⟨by omega, ih.2.1, ih.2.2⟩

private theorem scanOut_nil_splitLen {m : Nat} : ∀ (gs : List (QGate m)) (a : Nat × Nat × Nat),
    scanOut (fun (_ : QGate m) (_ : Nat × Nat × Nat) => ([] : List OutSym)) nxSplitLen gs a = []
  | [], _ => rfl
  | _ :: gs, a => by rw [scanOut, scanOut_nil_splitLen gs]; rfl

private def splitCountLens : Stmt NR :=
  .seq (scan
    (.ifZ rC1 (.inc rI1) (.inc rNG))
    (.ifZ rC1 (.inc rI1) (.inc rNG))
    (.ifZ rC1 (.inc rI1) (.inc rNG))
    (.seq (.ifZ rC1 (.inc rC1) .skip) (.inc rNG)))
    (clear rC1)

private theorem splitCountLens_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + c.ancillas + Ac (postCircuit c)) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (σ : Regs NR) (hc : Clean σ)
    (hFL : σ rFL = 0) (hG1 : σ rG1 = 0) (hG2 : σ rG2 = 0) (hG3 : σ rG3 = 0)
    (hI1 : σ rI1 = 0) (hNG : σ rNG = 0) (hC1 : σ rC1 = 0) :
    let w := encodeQuantumCircuit c
    Runs w splitCountLens σ (encodeHeader c.ancillas c.output.val).length
      (setR (setR σ rI1 (splitAtFirstH c.gates).1.length) rNG (splitAtFirstH c.gates).2.length)
      w.length (cb B 1000 3) [] := by
  intro w
  have hG : c.gates.length + 1 ≤ B := by
    have := CliffordUniform.length_le_encodeQuantumCircuit c; omega
  let St : Nat × Nat × Nat → Regs NR := fun a => setR (setR (setR σ rI1 a.1) rNG a.2.1) rC1 a.2.2
  have stepNonH : ∀ (g : QGate (n + c.ancillas)) (a : Nat × Nat × Nat) (ρ : Regs NR) (p : Nat),
      (∀ t, g ≠ .h t) → ρ rI1 = a.1 → ρ rNG = a.2.1 → ρ rC1 = a.2.2 →
      Runs w (.ifZ rC1 (.inc rI1) (.inc rNG)) ρ p
        (if a.2.2 = 0 then setR ρ rI1 (a.1 + 1) else setR ρ rNG (a.2.1 + 1)) p (cb B 10 2) [] := by
    intro g a ρ p _ h1 h2 h3
    cases hfl : a.2.2 with
    | zero =>
      have h : Runs w (.ifZ rC1 (.inc rI1) (.inc rNG)) ρ p (setR ρ rI1 (ρ rI1 + 1)) p 3 [] :=
        ⟨3, Nat.le_refl _, Exec.ifZT (by rw [h3, hfl]) (Exec.inc rI1 ρ p)⟩
      rw [h1] at h; simpa using h.mono (by unfold cb; grind)
    | succ f =>
      have h : Runs w (.ifZ rC1 (.inc rI1) (.inc rNG)) ρ p (setR ρ rNG (ρ rNG + 1)) p 5 [] :=
        ⟨5, Nat.le_refl _, Exec.ifZF (by rw [h3, hfl]; omega) (Exec.inc rNG ρ p)⟩
      rw [h2] at h; simpa using h.mono (by unfold cb; grind)
  have hs := scan_spec (w := w) B 10 2 (by decide)
    (.ifZ rC1 (.inc rI1) (.inc rNG)) (.ifZ rC1 (.inc rI1) (.inc rNG))
    (.ifZ rC1 (.inc rI1) (.inc rNG)) (.seq (.ifZ rC1 (.inc rC1) .skip) (.inc rNG))
    St nxSplitLen (fun _ _ => [])
    (fun a => ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
    (fun a => by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [St, setR_other] <;> assumption)
    (by omega) (fun _ a => a.2.2 ≤ 1)
    (fun g _ a ha => by cases g <;> dsimp [nxSplitLen] <;> (try split) <;> (try dsimp at ha ⊢) <;> omega)
    (fun _ a t p _ => by
      let ρ := setR (setR (St a) rFL 1) rG3 t.val
      have h := stepNonH (.x t) a ρ p (by intro _ h; cases h)
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
      have hfin : (if a.2.2 = 0 then setR ρ rI1 (a.1 + 1) else setR ρ rNG (a.2.1 + 1)) =
          setR (setR (St (nxSplitLen (.x t) a)) rFL 1) rG3 t.val := by
        cases hfl : a.2.2 <;> simp [ρ, St, nxSplitLen, hfl] <;> regs_eq
      rwa [hfin] at h)
    (fun _ a c1 t _ p _ => by
      let ρ := setR (setR (setR (St a) rFL 1) rG1 c1.val) rG3 t.val
      have h := stepNonH (.cnot c1 t ‹_›) a ρ p (by intro _ h; cases h)
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
      have hfin : (if a.2.2 = 0 then setR ρ rI1 (a.1 + 1) else setR ρ rNG (a.2.1 + 1)) =
          setR (setR (setR (St (nxSplitLen (.cnot c1 t ‹_›) a)) rFL 1) rG1 c1.val) rG3 t.val := by
        cases hfl : a.2.2 <;> simp [ρ, St, nxSplitLen, hfl] <;> regs_eq
      rwa [hfin] at h)
    (fun _ a c1 c2 t _ _ p _ => by
      let ρ := setR (setR (setR (setR (St a) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val
      have h := stepNonH (.toffoli c1 c2 t ‹_› ‹_›) a ρ p (by intro _ h; cases h)
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
      have hfin : (if a.2.2 = 0 then setR ρ rI1 (a.1 + 1) else setR ρ rNG (a.2.1 + 1)) =
          setR (setR (setR (setR (St (nxSplitLen (.toffoli c1 c2 t ‹_› ‹_›) a)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val := by
        cases hfl : a.2.2 <;> simp [ρ, St, nxSplitLen, hfl] <;> regs_eq
      rwa [hfin] at h)
    (fun _ a t p ha => by
      let ρ := setR (setR (St a) rFL 1) rG3 t.val
      have hC : ρ rC1 = a.2.2 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hN : ρ rNG = a.2.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      cases hfl : a.2.2 with
      | zero =>
        have h1 : Runs w (.ifZ rC1 (.inc rC1) .skip) ρ p (setR ρ rC1 1) p 3 [] := by
          have := Exec.ifZT (w := w) (b := .skip) (by rw [hC, hfl]) (Exec.inc rC1 ρ p)
          rw [hC, hfl] at this; exact ⟨3, Nat.le_refl _, this⟩
        have h2 := Runs.inc (w := w) rNG (setR ρ rC1 1) p
        have hfin : setR (setR ρ rC1 1) rNG (setR ρ rC1 1 rNG + 1) =
            setR (setR (St (nxSplitLen (.h t) a)) rFL 1) rG3 t.val := by
          have hNG' : setR ρ rC1 1 rNG = a.2.1 := by simp (disch := decide) only [setR_other, hN]
          rw [hNG']; funext r
          by_cases h1 : r = rG3; · subst h1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases h2 : r = rFL; · subst h2; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases h3 : r = rNG; · subst h3; simp (disch := decide) only [ρ, St, nxSplitLen, setR_same, setR_other]
          by_cases h4 : r = rC1; · subst h4; simp (disch := decide) only [ρ, St, nxSplitLen, setR_same, setR_other]
          by_cases h5 : r = rI1; · subst h5; simp (disch := decide) only [ρ, St, nxSplitLen, setR_same, setR_other]
          simp [ρ, St, nxSplitLen, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5]
        rw [hfin] at h2
        exact ((h1.seq h2).mono (by unfold cb; grind)).out (by simp)
      | succ f =>
        have hf0 : f = 0 := by omega
        subst hf0
        have h1 : Runs w (.ifZ rC1 (.inc rC1) .skip) ρ p ρ p 4 [] :=
          ⟨4, Nat.le_refl _, Exec.ifZF (by rw [hC, hfl]; omega) (Exec.skip ρ p)⟩
        have h2 := Runs.inc (w := w) rNG ρ p
        have hfin : setR ρ rNG (ρ rNG + 1) =
            setR (setR (St (nxSplitLen (.h t) a)) rFL 1) rG3 t.val := by
          rw [hN]; funext r
          by_cases h1 : r = rG3; · subst h1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases h2 : r = rFL; · subst h2; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases h3 : r = rNG; · subst h3; simp (disch := decide) only [ρ, St, nxSplitLen, setR_same, setR_other]
          by_cases h4 : r = rC1; · subst h4; simp (disch := decide) only [ρ, St, nxSplitLen, hfl, setR_same, setR_other]
          by_cases h5 : r = rI1; · subst h5; simp (disch := decide) only [ρ, St, nxSplitLen, setR_same, setR_other]
          simp [ρ, St, nxSplitLen, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5]
        rw [hfin] at h2
        exact ((h1.seq h2).mono (by unfold cb; grind)).out (by simp))
    c.gates (0, 0, 0) (encodeHeader c.ancillas c.output.val) rfl hG (Nat.zero_le 1)
  have hst0 : St (0, 0, 0) = σ := by
    simp only [St]; rw [setR_of_eq _ _ _ hI1, setR_of_eq _ _ _ hNG, setR_of_eq _ _ _ hC1]
  rw [hst0, scanOut_nil_splitLen] at hs
  obtain ⟨hf1, hf2, hf3⟩ := scanFold_nxSplitLen_0 c.gates 0 0
  rw [Nat.zero_add] at hf1 hf2
  have hcl := clear_spec (w := w) rC1 (St (scanFold nxSplitLen c.gates (0, 0, 0))) w.length
  have hCv : St (scanFold nxSplitLen c.gates (0, 0, 0)) rC1 = (scanFold nxSplitLen c.gates (0, 0, 0)).2.2 := by
    simp [St, setR_same]
  rw [hCv] at hcl
  have hfin : setR (St (scanFold nxSplitLen c.gates (0, 0, 0))) rC1 0 =
      setR (setR σ rI1 (splitAtFirstH c.gates).1.length) rNG (splitAtFirstH c.gates).2.length := by
    simp only [St, setR_setR, hf1, hf2]
    funext r
    by_cases h1 : r = rC1; · subst h1; simp (disch := decide) only [setR_same, setR_other, hC1]
    by_cases h2 : r = rNG; · subst h2; simp (disch := decide) only [setR_same, setR_other]
    by_cases h3 : r = rI1; · subst h3; simp (disch := decide) only [setR_same, setR_other]
    simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
  rw [hfin] at hcl
  refine ((hs.seq hcl).mono ?_).out (by simp)
  unfold cb; grind

private def eDiffSplit : Ex NR :=
  .add (.sub (.add (.reg rI1) (.reg rNG)) (.reg rCur))
       (.sub (.reg rCur) (.add (.reg rI1) (.reg rNG)))

private theorem good_eDiffSplit : Good eDiffSplit := by decide

private def splitIfEq (body : Stmt NR) : Stmt NR :=
  .seq (ifE eDiffSplit body .skip) (.inc rCur)

private def splitLTBackBody : Stmt NR :=
  .seq (.dec rNG) (.seq .rewind (.seq CliffordUniform.skipHdr
    (.seq (scan (splitIfEq ltStepX) (splitIfEq ltStepC) (splitIfEq ltStepT) (splitIfEq ltStepH))
      (clear rCur))))

/-- Backward Pauli conjugation over ONLY the post-Hadamard suffix `(splitAtFirstH c.gates).2`
    directly from tape `w = encodeQuantumCircuit c`. -/
def splitLTBack : Stmt NR :=
  .seq .rewind (.seq CliffordUniform.skipHdr
    (.seq splitCountLens (.seq (.whileNZ rNG splitLTBackBody) (clear rI1))))

private def isTof' {m : Nat} : QGate m → Bool
  | .toffoli _ _ _ _ _ => true
  | _ => false

private def nxBack' {m : Nat} (g : QGate m) (st : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if isTof' g then (st.1 + 1, st.2.1 + 1, st.2.2 / 4) else (st.1 + 1, st.2.1, st.2.2)

private theorem toffoliCount_drop_succ' {m : Nat} (gs : List (QGate m)) (i : Nat) (hi : i < gs.length) :
    toffoliCount (gs.drop i) = toffoliCount (gs.drop (i + 1)) + if isTof' gs[i] then 1 else 0 := by
  rw [List.drop_eq_getElem_cons hi]
  cases gs[i] <;> simp [toffoliCount, isTof'] <;> omega

private theorem splitLTBackBody_spec {n : Nat} (c : QuantumCircuit n) (B k rem j kk : Nat)
    (hB : 100 * (n + c.ancillas + Ac (postCircuit c)) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (hk : k < Vc (postCircuit c))
    (hrem : rem < (splitAtFirstH c.gates).2.length)
    (hj : j + (if isTof' ((splitAtFirstH c.gates).2[rem]) then 1 else 0) ≤ Tc (postCircuit c))
    (hkk : kk ≤ Vc (postCircuit c)) (p : Nat) (hp : p ≤ (encodeQuantumCircuit c).length) :
    let cp := postCircuit c
    let w := encodeQuantumCircuit c
    let P := (splitAtFirstH c.gates).1.length
    let M := Mc cp
    let X := 1 + k * Qc cp
    let Y := X + Nc cp
    let S := Y + 3 + 3 * M + Tc cp
    let g := (splitAtFirstH c.gates).2[rem]
    let j' := if isTof' g then j + 1 else j
    let kk' := if isTof' g then kk / 4 else kk
    Runs w splitLTBackBody
      (setR (setR (setR (setR (BrBase cp k) rI1 P) rNG (rem + 1)) rJ j) rKK kk) p
      (setR (setR (setR (setR (BrBase cp k) rI1 P) rNG rem) rJ j') rKK kk') w.length
      (cb B 207000 3) (E (Wc cp) (stepBNG M Y S g j (kk % 4))) := by
  intro cp w P M X Y S g j' kk'
  have hMn : M = n + c.ancillas := rfl
  have hM : M ≤ B := by omega
  have hG : c.gates.length + 1 ≤ B := by
    have := CliffordUniform.length_le_encodeQuantumCircuit c; omega
  have h4W : 4 * Wc cp + 10 ≤ B := by
    have : Wc cp = n + c.ancillas + Ac (postCircuit c) := rfl; omega
  have hSW : S + 11 ≤ Wc cp := by
    have h1 : (k + 1) * Qc cp ≤ Vc cp * Qc cp := Nat.mul_le_mul_right (Qc cp) hk
    simp only [S, Y, X, Wc, Ac, OUTc, XEc, Qc, Rc, Nat.succ_mul] at h1 ⊢; omega
  have hY_le : Y + 3 + 3 * M + Tc cp ≤ Wc cp := by dsimp [S] at hSW; omega
  have hBc : 100 * (n + CliffordUniform.Ac c) + 100 + w.length ≤ B := by
    have := clifford_Ac_le_postAc c; dsimp only [w] at *; omega
  have hP_rem : P + rem < c.gates.length := by
    have hlen := congrArg List.length (splitAtFirstH_append c.gates)
    rw [List.length_append] at hlen; dsimp [P]; omega
  have hgate_eq : c.gates[P + rem]'hP_rem = g := by
    have hsp := splitAtFirstH_append c.gates
    have h1 : ((splitAtFirstH c.gates).1 ++ (splitAtFirstH c.gates).2)[P + rem]'(by rw [hsp]; exact hP_rem) =
        (splitAtFirstH c.gates).2[rem]'hrem := by
      rw [List.getElem_append_right (by dsimp [P]; omega)]; congr 1; dsimp [P]; omega
    simpa [hsp] using h1
  let σ0 := setR (setR (setR (setR (BrBase cp k) rI1 P) rNG (rem + 1)) rJ j) rKK kk
  let σ1 := setR (setR (setR (setR (BrBase cp k) rI1 P) rNG rem) rJ j) rKK kk
  have s0 : Runs w (.dec rNG) σ0 p σ1 p 2 [] := by
    have hd := Runs.dec (w := w) rNG σ0 p
    have hreg : setR σ0 rNG (σ0 rNG - 1) = σ1 := by
      simp (disch := decide) only [σ0, σ1, setR_other, setR_same, Nat.add_sub_cancel]
      regs_eq
    rwa [hreg] at hd
  have hc1 : Clean σ1 :=
    ((((BrBase_clean cp k).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have s1 := Runs.rewind (w := w) σ1 p
  have s2 := CliffordUniform.skipHdr_spec c B hBc σ1 hc1
    (by simp (disch := decide) only [σ1, setR_other]
        exact BrBase_hi0 cp k rC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  -- Scan c.gates firing only at index targetIdx = P + rem
  let targetIdx := P + rem
  let St : Nat × Nat × Nat → Regs NR := fun st =>
    setR (setR (setR (setR (setR (BrBase cp k) rI1 P) rNG rem) rJ st.2.1) rKK st.2.2) rCur st.1
  let OutF : QGate (n + c.ancillas) → Nat × Nat × Nat → List OutSym := fun gg st =>
    if st.1 = targetIdx then E (Wc cp) (stepBNG M Y S gg st.2.1 (st.2.2 % 4)) else []
  let NxF : QGate (n + c.ancillas) → Nat × Nat × Nat → Nat × Nat × Nat := fun gg st =>
    if st.1 = targetIdx then nxBack' gg st else (st.1 + 1, st.2.1, st.2.2)
  have hSt0 : St (0, j, kk) = σ1 := by
    simp only [St, σ1]
    exact setR_of_eq _ _ _ (by
      simp (disch := decide) only [setR_other]
      exact BrBase_hi0 cp k rCur (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hStM : ∀ st, St st rM = M := fun st => by
    simp (disch := decide) only [St, setR_other, BrBase_val_lt cp k rM (by decide), LTG_M]; rfl
  have hStY : ∀ st, St st LogToffoliUniform.rY = Y := fun st => by
    simp (disch := decide) only [St, BrBase, Y, X, setR_other, setR_same]
  have hStS : ∀ st, St st rS = S := fun st => by
    simp (disch := decide) only [St, BrBase, S, Y, X, M, setR_other, setR_same]
  have hStW : ∀ st, St st rW = Wc cp := fun st => by
    simp (disch := decide) only [St, setR_other, BrBase_val_lt cp k rW (by decide), LTG_W]
  have hIfHelper : ∀ (body : Stmt NR) (ρ ρ' : Regs NR) (q : Nat) (o : List OutSym) (st : Nat × Nat × Nat),
      Clean ρ → ρ rI1 = P → ρ rNG = rem → ρ rCur = st.1 → st.1 ≤ c.gates.length →
      (st.1 = targetIdx → Runs w body ρ q ρ' q (cb B 200000 2) o) →
      (st.1 ≠ targetIdx → ρ' = ρ ∧ o = []) →
      ρ' rCur = st.1 →
      Runs w (splitIfEq body) ρ q (setR ρ' rCur (st.1 + 1)) q (cb B 203000 2) o := by
    intro body ρ ρ' q o st hρc hI hN hC hle hT hF hC'
    have hAll : eDiffSplit.AllLe ρ B := by
      simp [eDiffSplit, Ex.AllLe, Ex.eval, hI, hN, hC]; dsimp [P] at *; omega
    have hEval : eDiffSplit.eval ρ = 0 ↔ st.1 = targetIdx := by
      simp only [eDiffSplit, Ex.eval, hI, hN, hC, targetIdx]; omega
    have hif := ifE_spec (w := w) B eDiffSplit body .skip ρ ρ' q q (cb B 200000 2) o
      (hρc rCF (by decide)) (fun t ht => hρc t (by revert t ht; decide))
      (fun r hr hmem => good_eDiffSplit.1 r hr ((by decide : ∀ r : Rg, r ∈ rCF :: tmps → r ∈ scratch) r hmem))
      good_eDiffSplit.2 hAll
      (fun h0 => hT (hEval.mp h0))
      (fun hnz => by
        obtain ⟨rfl, rfl⟩ := hF (fun he => hnz (hEval.mpr he))
        exact (Runs.skip ρ' q).mono (Nat.zero_le _))
    have hinc := Runs.inc (w := w) rCur ρ' q
    rw [hC'] at hinc
    refine ((hif.seq hinc).mono ?_).out (by simp)
    have hcc : eDiffSplit.cc ≤ 500 := by decide
    have hdd : eDiffSplit.dd ≤ 2 := by decide
    have h1 : cb B (eDiffSplit.cc + 40) eDiffSplit.dd ≤ cb B 600 2 :=
      Nat.le_trans (cb_c (by omega)) (cb_d hdd)
    unfold cb at h1 ⊢; grind
  have hscan := scan_spec (w := w) B 203000 2 (by decide)
    (splitIfEq ltStepX) (splitIfEq ltStepC) (splitIfEq ltStepT) (splitIfEq ltStepH)
    St NxF OutF
    (fun st => (((((BrBase_clean cp k).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
    (fun st => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [St, setR_other] <;>
        exact BrBase_hi0 cp k _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    hM (fun gs st => gs = c.gates.drop st.1 ∧ st.1 ≤ c.gates.length ∧
        (st.1 ≤ targetIdx → st.2.1 = j ∧ st.2.2 = kk))
    (fun gg gs st ⟨hgs, hle, hpre⟩ => by
      have hlt : st.1 < c.gates.length := by
        by_contra hge
        have : c.gates.drop st.1 = [] := List.drop_eq_nil_of_le (by omega)
        rw [this] at hgs; cases hgs
      have hdrop : c.gates.drop (st.1 + 1) = (c.gates.drop st.1).tail := by
        rw [List.drop_eq_getElem_cons hlt]; rfl
      have hnx1 : (NxF gg st).1 = st.1 + 1 := by
        by_cases he : st.1 = targetIdx <;> cases gg <;> simp [NxF, nxBack', isTof', he]
      refine ⟨?_, ?_, ?_⟩
      · rw [hnx1, hdrop, ← hgs]; rfl
      · rw [hnx1]; omega
      · intro hle'
        rw [hnx1] at hle'
        have hne : st.1 ≠ targetIdx := by omega
        simp [NxF, hne]
        exact hpre (by omega))
    -- X case
    (fun gs st t q hok => by
      let ρ := setR (setR (St st) rFL 1) rG3 t.val
      have hρc : Clean ρ := (((((((BrBase_clean cp k).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have h := hIfHelper ltStepX ρ ρ q (OutF (.x t) st) st hρc
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same]) hok.2.1
        (fun hEq => by
          have ht := t.isLt
          have hY' : eY.AllLe ρ B := by simp (disch := decide) only [eY, Ex.AllLe, ρ, setR_other, hStY]; omega
          have hZt' : eZt.AllLe ρ B := by simp (disch := decide) only [eZt, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, hStY, hStM]; omega
          have hm := copyM_spec (w := w) B eZt eY sm_eZt sm_eY ρ q hρc hZt' hY'
            (by simp (disch := decide) only [eZt, eY, Ex.eval, ρ, setR_other, setR_same, hStY, hStM, hStW]; omega)
          rw [show ρ rW = Wc cp by simp (disch := decide) only [ρ, setR_other, hStW]] at hm
          exact (hm.mono (by unfold cb; grind)).out (by
            simp (disch := decide) only [OutF, hEq, ↓reduceIte, stepBNG, eZt, eY, Ex.eval, ρ, hStY, hStM, setR_other, setR_same]))
        (fun hNe => ⟨rfl, by simp [OutF, hNe]⟩)
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
      have hfin : setR ρ rCur (st.1 + 1) = setR (setR (St (NxF (.x t) st)) rFL 1) rG3 t.val := by
        have hnx : NxF (.x t) st = (st.1 + 1, st.2.1, st.2.2) := by
          by_cases he : st.1 = targetIdx <;> simp [NxF, nxBack', isTof', he]
        rw [hnx]; funext r
        by_cases h1 : r = rG3; · subst h1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
        by_cases h2 : r = rFL; · subst h2; simp (disch := decide) only [ρ, St, setR_same, setR_other]
        by_cases h3 : r = rCur; · subst h3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
        simp [ρ, St, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
      rwa [hfin] at h)
    -- CNOT case
    (fun gs st a t _ q hok => by
      let ρ := setR (setR (setR (St st) rFL 1) rG1 a.val) rG3 t.val
      have hρc : Clean ρ := ((((((((BrBase_clean cp k).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have h := hIfHelper ltStepC ρ ρ q (OutF (.cnot a t ‹_›) st) st hρc
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same]) hok.2.1
        (fun hEq => by
          have ha := a.isLt; have ht := t.isLt
          have hXa' : eXa.AllLe ρ B := by simp (disch := decide) only [eXa, Ex.AllLe, Ex.eval, ρ, hStY, setR_other, setR_same]; omega
          have hXt' : eXt.AllLe ρ B := by simp (disch := decide) only [eXt, Ex.AllLe, Ex.eval, ρ, hStY, setR_other, setR_same]; omega
          have hZa' : eZa.AllLe ρ B := by simp (disch := decide) only [eZa, Ex.AllLe, Ex.eval, ρ, hStY, hStM, setR_other, setR_same]; omega
          have hZt' : eZt.AllLe ρ B := by simp (disch := decide) only [eZt, Ex.AllLe, Ex.eval, ρ, hStY, hStM, setR_other, setR_same]; omega
          have m1 := copyM_spec (w := w) B eXa eXt sm_eXa sm_eXt ρ q hρc hXa' hXt'
            (by simp (disch := decide) only [eXa, eXt, Ex.eval, ρ, hStY, hStW, setR_other, setR_same]; omega)
          have m2 := copyM_spec (w := w) B eZt eZa sm_eZt sm_eZa ρ q hρc hZt' hZa'
            (by simp (disch := decide) only [eZt, eZa, Ex.eval, ρ, hStY, hStM, hStW, setR_other, setR_same]; omega)
          rw [show ρ rW = Wc cp by simp (disch := decide) only [ρ, setR_other, hStW]] at m1 m2
          exact ((m1.seq m2).mono (by unfold cb; grind)).out (by
            simp (disch := decide) only [← E_append, OutF, hEq, ↓reduceIte, stepBNG, eXa, eXt, eZa, eZt, Ex.eval, ρ, hStY, hStM, setR_other, setR_same]))
        (fun hNe => ⟨rfl, by simp [OutF, hNe]⟩)
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
      have hfin : setR ρ rCur (st.1 + 1) = setR (setR (setR (St (NxF (.cnot a t ‹_›) st)) rFL 1) rG1 a.val) rG3 t.val := by
        have hnx : NxF (.cnot a t ‹_›) st = (st.1 + 1, st.2.1, st.2.2) := by
          by_cases he : st.1 = targetIdx <;> simp [NxF, nxBack', isTof', he]
        rw [hnx]; funext r
        by_cases h1 : r = rG3; · subst h1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
        by_cases h2 : r = rG1; · subst h2; simp (disch := decide) only [ρ, St, setR_same, setR_other]
        by_cases h3 : r = rFL; · subst h3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
        by_cases h4 : r = rCur; · subst h4; simp (disch := decide) only [ρ, St, setR_same, setR_other]
        simp [ρ, St, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
      rwa [hfin] at h)
    -- Toffoli case
    (fun gs st a b t ha hb q hok => by
      let ρ := setR (setR (setR (setR (St st) rFL 1) rG1 a.val) rG2 b.val) rG3 t.val
      let ρ' := if st.1 = targetIdx then setR (setR ρ rKK (st.2.2 / 4)) rJ (st.2.1 + 1) else ρ
      have hρc : Clean ρ := (((((((((BrBase_clean cp k).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have h := hIfHelper ltStepT ρ ρ' q (OutF (.toffoli a b t ha hb) st) st hρc
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same]) hok.2.1
        (fun hEq => by
          obtain ⟨hj_eq, hkk_eq⟩ := hok.2.2 (by omega)
          have hgt : g = .toffoli a b t ha hb := by
            have h1 := hok.1; rw [hEq] at h1
            have h2 := List.drop_eq_getElem_cons hP_rem
            rw [h2, hgate_eq] at h1
            exact (List.cons.inj h1).1.symm
          have hj_lt : j < Tc cp := by change j + (if isTof' g = true then 1 else 0) ≤ Tc cp at hj; rw [hgt] at hj; simp [isTof'] at hj; omega
          have hρ' : ρ' = setR (setR ρ rKK (st.2.2 / 4)) rJ (st.2.1 + 1) := by simp [ρ', hEq]
          rw [hρ']
          have hstep := ltStepT_spec (w := w) (M := M) B Y S st.2.1 st.2.2 (Wc cp) a b t ha hb ρ q hρc
            (by simp (disch := decide) only [ρ, setR_other, hStM])
            (by simp (disch := decide) only [ρ, setR_other, hStY])
            (by simp (disch := decide) only [ρ, setR_other, hStS])
            (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
            (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
            (by simp (disch := decide) only [ρ, St, setR_other]; exact BrBase_hi0 cp k rTmp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by simp (disch := decide) only [ρ, St, setR_other]; exact BrBase_hi0 cp k rS0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by simp (disch := decide) only [ρ, St, setR_other]; exact BrBase_hi0 cp k rS1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by simp (disch := decide) only [ρ, setR_other, setR_same])
            (by simp (disch := decide) only [ρ, setR_other, setR_same])
            (by simp (disch := decide) only [ρ, setR_same])
            (by simp (disch := decide) only [ρ, setR_other, hStW])
            h4W (by rw [hkk_eq]; have := (lt_bounds cp).2.2.2.2.1; dsimp [cp] at *; omega) (by rw [hj_eq]; dsimp [S]; omega) hSW
          exact hstep.out (by simp [OutF, hEq, stepBNG]))
        (fun hNe => ⟨by simp [ρ', hNe], by simp [OutF, hNe]⟩)
        (by by_cases he : st.1 = targetIdx <;> simp (disch := decide) only [ρ', he, ↓reduceIte, ρ, St, setR_other, setR_same])
      have hfin : setR ρ' rCur (st.1 + 1) =
          setR (setR (setR (setR (St (NxF (.toffoli a b t ha hb) st)) rFL 1) rG1 a.val) rG2 b.val) rG3 t.val := by
        by_cases he : st.1 = targetIdx
        · have hnx : NxF (.toffoli a b t ha hb) st = (st.1 + 1, st.2.1 + 1, st.2.2 / 4) := by
            simp [NxF, nxBack', isTof', he]
          rw [hnx]; simp only [ρ', he, ↓reduceIte]; funext r
          by_cases h1 : r = rG3; · subst h1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases h2 : r = rG2; · subst h2; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases h3 : r = rG1; · subst h3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases h4 : r = rFL; · subst h4; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases h5 : r = rCur; · subst h5; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases h6 : r = rJ; · subst h6; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases h7 : r = rKK; · subst h7; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          simp [ρ, St, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5, setR_other _ _ h6, setR_other _ _ h7]
        · have hnx : NxF (.toffoli a b t ha hb) st = (st.1 + 1, st.2.1, st.2.2) := by
            simp [NxF, he]
          rw [hnx]; simp only [ρ', he, ↓reduceIte]; funext r
          by_cases h1 : r = rG3; · subst h1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases h2 : r = rG2; · subst h2; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases h3 : r = rG1; · subst h3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases h4 : r = rFL; · subst h4; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          by_cases h5 : r = rCur; · subst h5; simp (disch := decide) only [ρ, St, setR_same, setR_other]
          simp [ρ, St, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5]
      rwa [hfin] at h)
    -- H case
    (fun gs st t q hok => by
      let ρ := setR (setR (St st) rFL 1) rG3 t.val
      have hρc : Clean ρ := (((((((BrBase_clean cp k).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have h := hIfHelper ltStepH ρ ρ q (OutF (.h t) st) st hρc
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same]) hok.2.1
        (fun hEq => by
          have ht := t.isLt
          have hY' : eY.AllLe ρ B := by simp (disch := decide) only [eY, Ex.AllLe, ρ, setR_other, hStY]; omega
          have hXt' : eXt.AllLe ρ B := by simp (disch := decide) only [eXt, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, hStY]; omega
          have hZt' : eZt.AllLe ρ B := by simp (disch := decide) only [eZt, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, hStY, hStM]; omega
          have m1 := andM_spec (w := w) B eXt eZt eY sm_eXt sm_eZt sm_eY ρ q hρc hXt' hZt' hY'
            (by simp (disch := decide) only [eXt, eZt, eY, Ex.eval, ρ, hStY, hStM, hStW, setR_other, setR_same]; omega)
          have m2 := copyM_spec (w := w) B eXt eZt sm_eXt sm_eZt ρ q hρc hXt' hZt'
            (by simp (disch := decide) only [eXt, eZt, Ex.eval, ρ, hStY, hStM, hStW, setR_other, setR_same]; omega)
          have m3 := copyM_spec (w := w) B eZt eXt sm_eZt sm_eXt ρ q hρc hZt' hXt'
            (by simp (disch := decide) only [eXt, eZt, Ex.eval, ρ, hStY, hStM, hStW, setR_other, setR_same]; omega)
          have m4 := copyM_spec (w := w) B eXt eZt sm_eXt sm_eZt ρ q hρc hXt' hZt'
            (by simp (disch := decide) only [eXt, eZt, Ex.eval, ρ, hStY, hStM, hStW, setR_other, setR_same]; omega)
          rw [show ρ rW = Wc cp by simp (disch := decide) only [ρ, setR_other, hStW]] at m1 m2 m3 m4
          exact ((m1.seq (m2.seq (m3.seq m4))).mono (by unfold cb; grind)).out (by
            simp (disch := decide) only [← E_append, OutF, hEq, ↓reduceIte, stepBNG, eXt, eZt, eY, Ex.eval, ρ, hStY, hStM, setR_other, setR_same, List.append_assoc]))
        (fun hNe => ⟨rfl, by simp [OutF, hNe]⟩)
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
      have hfin : setR ρ rCur (st.1 + 1) = setR (setR (St (NxF (.h t) st)) rFL 1) rG3 t.val := by
        have hnx : NxF (.h t) st = (st.1 + 1, st.2.1, st.2.2) := by
          by_cases he : st.1 = targetIdx <;> simp [NxF, nxBack', isTof', he]
        rw [hnx]; funext r
        by_cases h1 : r = rG3; · subst h1; simp (disch := decide) only [ρ, St, setR_same, setR_other]
        by_cases h2 : r = rFL; · subst h2; simp (disch := decide) only [ρ, St, setR_same, setR_other]
        by_cases h3 : r = rCur; · subst h3; simp (disch := decide) only [ρ, St, setR_same, setR_other]
        simp [ρ, St, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
      rwa [hfin] at h)
    c.gates (0, j, kk) (encodeHeader c.ancillas c.output.val) rfl hG
    ⟨by simp, Nat.zero_le _, fun _ => ⟨rfl, rfl⟩⟩
  rw [hSt0] at hscan
  -- Compute scanFold and scanOut over c.gates
  have hfold_aux : ∀ (gs : List (QGate (n + c.ancillas))) (i a b : Nat),
      (∀ idx, idx < gs.length → i + idx ≠ targetIdx) →
      scanFold NxF gs (i, a, b) = (i + gs.length, a, b) ∧ scanOut OutF NxF gs (i, a, b) = [] := by
    intro gs
    induction gs with
    | nil => intro i a b _; simp [scanFold, scanOut]
    | cons x xs ih =>
      intro i a b hne
      have h0 : i ≠ targetIdx := by simpa using hne 0 (by simp)
      have hih := ih (i + 1) a b (fun idx hidx => by
        have := hne (idx + 1) (by simp; omega); omega)
      simp only [scanFold, scanOut, NxF, OutF, h0, ↓reduceIte, List.nil_append, List.length_cons]
      exact ⟨by rw [hih.1]; congr 1; omega, hih.2⟩
  have hsplit_gates : c.gates = c.gates.take targetIdx ++ g :: c.gates.drop (targetIdx + 1) := by
    have h1 := List.take_append_drop targetIdx c.gates
    rw [List.drop_eq_getElem_cons hP_rem, hgate_eq] at h1
    exact h1.symm
  have hscanFold_append : ∀ {m : Nat} {α : Type} (f : QGate m → α → α) (l1 l2 : List (QGate m)) (init : α),
      scanFold f (l1 ++ l2) init = scanFold f l2 (scanFold f l1 init) := by
    intro m α f l1
    induction l1 with
    | nil => intro _ _; rfl
    | cons x xs ih => intro l2 init; simp [scanFold, ih]
  have hscanOut_append : ∀ {m : Nat} {α : Type} (o : QGate m → α → List OutSym) (f : QGate m → α → α)
      (l1 l2 : List (QGate m)) (init : α),
      scanOut o f (l1 ++ l2) init = scanOut o f l1 init ++ scanOut o f l2 (scanFold f l1 init) := by
    intro m α o f l1
    induction l1 with
    | nil => intro _ _; rfl
    | cons x xs ih => intro l2 init; simp [scanOut, scanFold, ih, List.append_assoc]
  have htlt : targetIdx < c.gates.length := hP_rem
  have hplen : (c.gates.take targetIdx).length = targetIdx := List.length_take_of_le (by omega)
  have hpref := hfold_aux (c.gates.take targetIdx) 0 j kk (fun idx hidx => by have : (c.gates.take targetIdx).length = targetIdx := hplen; omega)
  have hsuf := hfold_aux (c.gates.drop (targetIdx + 1)) (targetIdx + 1) j' kk' (fun idx _ => by omega)
  have hnx_step : NxF g (targetIdx, j, kk) = (targetIdx + 1, j', kk') := by
    simp only [NxF, ↓reduceIte, nxBack']
    cases h : isTof' g <;> simp [j', kk', h]
  have hout_step : OutF g (targetIdx, j, kk) = E (Wc cp) (stepBNG M Y S g j (kk % 4)) := by
    simp only [OutF, ↓reduceIte]
  have hF_eq : scanFold NxF c.gates (0, j, kk) = (c.gates.length, j', kk') := by
    conv => lhs; rw [hsplit_gates]
    rw [hscanFold_append, hpref.1, Nat.zero_add, hplen]
    change scanFold NxF (c.gates.drop (targetIdx + 1)) (NxF g (targetIdx, j, kk)) = _
    rw [hnx_step, hsuf.1]
    have : targetIdx + 1 + (c.gates.drop (targetIdx + 1)).length = c.gates.length := by
      rw [List.length_drop]; omega
    rw [this]
  have hO_eq : scanOut OutF NxF c.gates (0, j, kk) = E (Wc cp) (stepBNG M Y S g j (kk % 4)) := by
    conv => lhs; rw [hsplit_gates]
    rw [hscanOut_append, hpref.2, hpref.1, Nat.zero_add, hplen, List.nil_append]
    change OutF g (targetIdx, j, kk) ++ scanOut OutF NxF (c.gates.drop (targetIdx + 1)) (NxF g (targetIdx, j, kk)) = _
    rw [hout_step, hnx_step, hsuf.2, List.append_nil]
  rw [hF_eq, hO_eq] at hscan
  have s3 := clear_spec (w := w) rCur (St (c.gates.length, j', kk')) w.length
  have hCurV : St (c.gates.length, j', kk') rCur = c.gates.length := by simp [St, setR_same]
  rw [hCurV] at s3
  have hfin : setR (St (c.gates.length, j', kk')) rCur 0 =
      setR (setR (setR (setR (BrBase cp k) rI1 P) rNG rem) rJ j') rKK kk' := by
    simp only [St, setR_setR]
    exact setR_of_eq _ _ _ (by
      simp (disch := decide) only [setR_other]
      exact BrBase_hi0 cp k rCur (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [hfin] at s3
  refine ((s0.seq (s1.seq (s2.seq (hscan.seq s3)))).mono ?_).out (by simp)
  have a1 : p + 2 ≤ cb B 3 3 := by unfold cb; grind
  have a2 : cb B 200 1 ≤ cb B 200 3 := cb_d (by omega)
  have a3 : 6 * c.gates.length + 2 ≤ cb B 8 3 := by unfold cb; grind
  unfold cb at a1 a2 a3 ⊢; grind

theorem splitLTBack_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (hB : 100 * (n + c.ancillas + Ac (postCircuit c)) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (hk : k < Vc (postCircuit c)) (p : Nat) (hp : p ≤ (encodeQuantumCircuit c).length) :
    let cp := postCircuit c
    let w := encodeQuantumCircuit c
    Runs w splitLTBack (setR (BrBase cp k) rKK k) p
      (setR (BrBase cp k) rJ (Tc cp)) w.length (cb B 212000 4)
      (E (Wc cp) (backBNG (Mc cp) (1 + k * Qc cp + Nc cp)
        (1 + k * Qc cp + Nc cp + 3 + 3 * Mc cp + Tc cp) cp.gates.reverse 0 k)) := by
  intro cp w
  let P := (splitAtFirstH c.gates).1.length
  let post := (splitAtFirstH c.gates).2
  let M := Mc cp
  let X := 1 + k * Qc cp
  let Y := X + Nc cp
  let S := Y + 3 + 3 * M + Tc cp
  have hG : c.gates.length ≤ B := by
    have := CliffordUniform.length_le_encodeQuantumCircuit c; omega
  have hBc : 100 * (n + CliffordUniform.Ac c) + 100 + w.length ≤ B := by
    have := clifford_Ac_le_postAc c; dsimp only [w] at *; omega
  have h0 : ∀ r : Rg, 15 ≤ r.val → r ≠ rS → r ≠ LogToffoliUniform.rY → r ≠ rX → r ≠ rC2 → r ≠ rI2 → BrBase cp k r = 0 :=
    fun r hr h1 h2 h3 h4 h5 => BrBase_hi0 cp k r hr h1 h2 h3 h4 h5
  let σ0 := setR (BrBase cp k) rKK k
  have hc0 : Clean σ0 := (BrBase_clean cp k).setR rKK (by decide) k
  have s0 := Runs.rewind (w := w) σ0 p
  have s1 := CliffordUniform.skipHdr_spec c B hBc σ0 hc0
    (by simp (disch := decide) only [σ0, setR_other]; exact h0 rC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s2 := splitCountLens_spec c B hB σ0 hc0
    (by simp (disch := decide) only [σ0, setR_other]; exact h0 rFL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp (disch := decide) only [σ0, setR_other]; exact h0 rG1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp (disch := decide) only [σ0, setR_other]; exact h0 rG2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp (disch := decide) only [σ0, setR_other]; exact h0 rG3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp (disch := decide) only [σ0, setR_other]; exact h0 rI1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp (disch := decide) only [σ0, setR_other]; exact h0 rNG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp (disch := decide) only [σ0, setR_other]; exact h0 rC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  let Inv : Nat → Nat → Regs NR → Nat → Prop := fun rem a ρ q =>
    rem = a ∧ a ≤ post.length ∧
    ρ = setR (setR (setR (setR (BrBase cp k) rI1 P) rNG a) rJ (toffoliCount (post.drop a)))
          rKK (k / 4 ^ toffoliCount (post.drop a)) ∧
    q = w.length
  let Out : Nat → List OutSym := fun a =>
    E (Wc cp) (backBNG M Y S (post.take a).reverse
      (toffoliCount (post.drop a)) (k / 4 ^ toffoliCount (post.drop a)))
  obtain ⟨a', ρ', q', ⟨ha'0, _, hρ', hq'⟩, hloop⟩ :=
    Runs.whileG (w := w) rNG splitLTBackBody (cb B 207000 3) Inv Out
      (fun a ρ q ⟨ha, _, hρ, _⟩ => by
        subst ha hρ
        exact ⟨by simp (disch := decide) only [setR_other, setR_same],
          by simp [Out, backBNG, E, encodeClassicalGates]⟩)
      (fun rem a ρ q ⟨ha, hle, hρ, hq⟩ => by
        subst ha hρ hq
        let j := toffoliCount (post.drop (rem + 1))
        let kk := k / 4 ^ j
        let g := post[rem]'(by omega)
        let j' := if isTof' g then j + 1 else j
        let kk' := if isTof' g then kk / 4 else kk
        have hj'_eq : j' = toffoliCount (post.drop rem) := by
          have := toffoliCount_drop_succ' post rem (by omega)
          cases htg : isTof' g <;> simp [j', j, g, htg, this]
        have hkk'_eq : kk' = k / 4 ^ toffoliCount (post.drop rem) := by
          rw [← hj'_eq]
          cases htg : isTof' g with
          | false => simp [kk', j', htg, kk]
          | true =>
            simp only [kk', j', htg, ↓reduceIte, kk]
            rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
        have hTrem : toffoliCount (post.drop rem) ≤ Tc cp := by
          have htot : toffoliCount post = toffoliCount (post.take rem) + toffoliCount (post.drop rem) := by
            rw [← toffoliCount_append, List.take_append_drop]
          change toffoliCount (post.drop rem) ≤ toffoliCount post; omega
        have hj_bound : j + (if isTof' (splitAtFirstH c.gates).2[rem] then 1 else 0) ≤ Tc cp := by
          have h1 := toffoliCount_drop_succ' post rem (by omega)
          dsimp only [j, post]; rw [← h1]; exact hTrem
        have hkk_bound : kk ≤ Vc cp := Nat.le_trans (Nat.div_le_self _ _) (Nat.le_of_lt hk)
        have hbody := splitLTBackBody_spec c B k rem j kk hB hk (by dsimp [post] at hle; omega) hj_bound hkk_bound w.length (Nat.le_refl _)
        have hnz : setR (setR (setR (setR (BrBase cp k) rI1 P) rNG (rem + 1)) rJ j) rKK kk rNG ≠ 0 := by
          simp (disch := decide) only [setR_other, setR_same]; omega
        refine ⟨hnz, rem, _, w.length, E (Wc cp) (stepBNG M Y S g j (kk % 4)),
          ⟨rfl, by omega, by rw [← hkk'_eq, ← hj'_eq], rfl⟩, hbody, ?_⟩
        have htake : (post.take (rem + 1)).reverse = g :: (post.take rem).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList, List.reverse_append]; rfl
        have hout : Out (rem + 1) = E (Wc cp) (stepBNG M Y S g j (kk % 4)) ++ Out rem := by
          unfold Out
          rw [← E_append]
          congr 1
          rw [htake]
          cases hg : g with
          | x t =>
            have hnt : isTof' g = false := by rw [hg]; rfl
            have hj1 : toffoliCount (post.drop rem) = j := by rw [← hj'_eq]; simp [j', hnt]
            simp only [backBNG, hj1]; rfl
          | cnot a b h =>
            have hnt : isTof' g = false := by rw [hg]; rfl
            have hj1 : toffoliCount (post.drop rem) = j := by rw [← hj'_eq]; simp [j', hnt]
            simp only [backBNG, hj1]; rfl
          | h t =>
            have hnt : isTof' g = false := by rw [hg]; rfl
            have hj1 : toffoliCount (post.drop rem) = j := by rw [← hj'_eq]; simp [j', hnt]
            simp only [backBNG, hj1]; rfl
          | toffoli a b t ha hb =>
            have hnt : isTof' g = true := by rw [hg]; rfl
            have hj1 : toffoliCount (post.drop rem) = j + 1 := by rw [← hj'_eq]; simp [j', hnt]
            have hkk1 : k / 4 ^ (j + 1) = kk / 4 := by
              rw [← hj1, ← hkk'_eq]; simp [kk', hnt]
            simp only [backBNG, hj1, hkk1]; rfl
        exact hout)
      post.length post.length
      (setR (setR σ0 rI1 P) rNG post.length) w.length
      ⟨rfl, Nat.le_refl _, by
        simp only [List.drop_length, toffoliCount, Nat.pow_zero, Nat.div_one, σ0]
        have hJ0 : BrBase cp k rJ = 0 := h0 rJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        funext r
        by_cases hKK : r = rKK; · subst hKK; simp (disch := decide) only [setR_same, setR_other]
        by_cases hNG : r = rNG; · subst hNG; simp (disch := decide) only [setR_same, setR_other]
        by_cases hI1 : r = rI1; · subst hI1; simp (disch := decide) only [setR_same, setR_other]
        by_cases hJ : r = rJ; · subst hJ; simp (disch := decide) only [setR_same, setR_other, hJ0]
        simp [setR_other _ _ hKK, setR_other _ _ hNG, setR_other _ _ hI1, setR_other _ _ hJ], rfl⟩
  subst ha'0 hρ' hq'
  have hcl := clear_spec (w := w) rI1
    (setR (setR (setR (setR (BrBase cp k) rI1 P) rNG 0) rJ (toffoliCount (post.drop 0)))
      rKK (k / 4 ^ toffoliCount (post.drop 0))) w.length
  have hI1v : setR (setR (setR (setR (BrBase cp k) rI1 P) rNG 0) rJ (toffoliCount (post.drop 0)))
      rKK (k / 4 ^ toffoliCount (post.drop 0)) rI1 = P := by
    simp (disch := decide) only [setR_other, setR_same]
  rw [hI1v] at hcl
  have hdiv0 : k / 4 ^ toffoliCount (post.drop 0) = 0 := by
    rw [List.drop_zero]
    have hV : 4 ^ toffoliCount post = Vc cp := (Vc_eq cp).symm
    rw [hV]; exact Nat.div_eq_of_lt hk
  have hfin : setR (setR (setR (setR (setR (BrBase cp k) rI1 P) rNG 0) rJ (toffoliCount (post.drop 0)))
      rKK (k / 4 ^ toffoliCount (post.drop 0))) rI1 0 = setR (BrBase cp k) rJ (Tc cp) := by
    rw [hdiv0, List.drop_zero]
    have hI1z := h0 rI1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hNGz := h0 rNG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hKKz := h0 rKK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    funext r
    by_cases hJ : r = rJ; · subst hJ; simp (disch := decide) only [setR_other, setR_same]; rfl
    by_cases hI1 : r = rI1; · subst hI1; simp (disch := decide) only [setR_other, setR_same, hI1z]
    by_cases hNG : r = rNG; · subst hNG; simp (disch := decide) only [setR_other, setR_same, hNGz]
    by_cases hKK : r = rKK; · subst hKK; simp (disch := decide) only [setR_other, setR_same, hKKz]
    simp [setR_other _ _ hJ, setR_other _ _ hI1, setR_other _ _ hNG, setR_other _ _ hKK]
  rw [hfin] at hcl
  have hall := s0.seq (s1.seq (s2.seq (hloop.seq hcl)))
  refine (hall.mono ?_).out ?_
  · have a0 : p + 2 ≤ cb B 3 4 := by unfold cb; grind
    have a1 : cb B 200 1 ≤ cb B 200 4 := cb_d (by omega)
    have a2 : cb B 1000 3 ≤ cb B 1000 4 := cb_d (by omega)
    have a3 : (post.length + 1) * (cb B 207000 3 + 4) ≤ cb B 208000 4 := by
      have hpl : post.length ≤ c.gates.length := by
        have h := congrArg List.length (splitAtFirstH_append c.gates)
        rw [List.length_append] at h; dsimp [post]; omega
      have : post.length + 1 ≤ B + 1 := by omega
      unfold cb
      have hB3 : 1 ≤ (B + 1) ^ 3 := Nat.one_le_pow 3 (B + 1) (by omega)
      calc (post.length + 1) * (207000 * (B + 1) ^ 3 + 4)
          ≤ (B + 1) * (208000 * (B + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
        _ = 208000 * (B + 1) ^ 4 := by rw [Nat.pow_succ]; grind
    have a4 : 6 * P + 2 ≤ cb B 8 4 := by
      have hPl : P ≤ c.gates.length := by
        have h := congrArg List.length (splitAtFirstH_append c.gates)
        rw [List.length_append] at h; dsimp [P]; omega
      unfold cb; grind
    unfold cb at a0 a1 a2 a3 a4 ⊢; grind
  · simp only [List.nil_append, List.append_nil, Out, List.take_length, List.drop_length,
      toffoliCount, Nat.pow_zero, Nat.div_one]
    rfl


private theorem noTape_ltDot : NoTape ltDot = true := by decide
private theorem noTape_ltNox : NoTape ltNox = true := by decide
private theorem noTape_ltCtrl : NoTape ltCtrl = true := by decide
private theorem noTape_ltCells : NoTape ltCells = true := by decide
private theorem noTape_ltInitOH : NoTape (notM eInitOH) = true := by decide
private theorem noTape_ltOutStage : NoTape ltOutStage = true := by decide

/-! ### Full branch stage and complete `splitLTEmitter` -/

def splitLTBranchBody : Stmt NR :=
  .seq (setE rX eBrX)
    (.seq (setE LogToffoliUniform.rY eBrY)
      (.seq (setE rS eBrS)
        (.seq (setE rKK (.reg rI2))
          (.seq (notM eInitZ)
            (.seq (notM eInitAct)
              (.seq splitLTBack
                (.seq (clear rJ)
                  (.seq ltDot
                    (.seq ltNox
                      (.seq ltCtrl
                        (.seq ltCells
                          (.seq (clear rS) (.seq (clear LogToffoliUniform.rY) (clear rX))))))))))))))

def splitLTBranchStage : Stmt NR := loopE rI2 rC2 (.reg rV) splitLTBranchBody

/-- **The full P-uniform emitter for `compileSplitLogToffoli`.** -/
def splitLTEmitter : Stmt NR :=
  .seq splitSetupAndPre (.seq (notM eInitOH) (.seq splitLTBranchStage ltOutStage))
private theorem length_encode_postCircuit_le {n : Nat} (c : QuantumCircuit n) :
    (encodeQuantumCircuit (postCircuit c)).length ≤ (encodeQuantumCircuit c).length := by
  have hsp : c.gates = (splitAtFirstH c.gates).1 ++ (splitAtFirstH c.gates).2 :=
    (splitAtFirstH_append c.gates).symm
  have hgates : (encodeQuantumGates (splitAtFirstH c.gates).2).length ≤ (encodeQuantumGates c.gates).length := by
    have key : ∀ (m : Nat) (a b : List (QGate m)),
        (encodeQuantumGates b).length ≤ (encodeQuantumGates (a ++ b)).length := by
      intro m a b
      induction a with
      | nil => exact Nat.le_refl _
      | cons g gs ih =>
        simp only [List.cons_append, encodeQuantumGates, List.length_append]
        omega
    conv => rhs; rw [hsp]
    exact key _ (splitAtFirstH c.gates).1 (splitAtFirstH c.gates).2
  have h0 : encodeNat 0 = [] := by decide
  simp only [encodeQuantumCircuit, postCircuit, encodeHeader, h0, List.nil_append,
    List.length_append, List.length_cons]
  omega

theorem splitLTBranchBody_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (hB : 100 * (n + c.ancillas + Ac (postCircuit c)) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (hk : k < Vc (postCircuit c)) (p : Nat) (hp : p ≤ (encodeQuantumCircuit c).length) :
    let cp := postCircuit c
    let w := encodeQuantumCircuit c
    Runs w splitLTBranchBody
      (setR (setR (LTG cp) rI2 k) rC2 (Vc cp - k)) p
      (setR (setR (LTG cp) rI2 k) rC2 (Vc cp - k)) w.length (cb B 310000 4)
      (E (Wc cp) (branchStepNG cp k)) := by
  intro cp w
  obtain ⟨hK, hV, hMA, hKV, hVA, hTK, hRA, hNA, hQA, hXEA, hOCA, _⟩ := lt_bounds cp
  let M := Mc cp
  let X := 1 + k * Qc cp
  let Y := X + Nc cp
  let S := Y + 3 + 3 * M + Tc cp
  have hXle : X ≤ Ac cp := by
    have h1 : (k + 1) * Qc cp ≤ Vc cp * Qc cp := Nat.mul_le_mul_right (Qc cp) hk
    simp only [X, Ac, OUTc, XEc, Nat.succ_mul] at h1 ⊢; omega
  have hYle : Y ≤ Ac cp := by
    have h1 : (k + 1) * Qc cp ≤ Vc cp * Qc cp := Nat.mul_le_mul_right (Qc cp) hk
    simp only [Y, X, Ac, OUTc, XEc, Qc, Nat.succ_mul] at h1 ⊢; omega
  have hSle : S + 11 ≤ Wc cp := by
    have h1 : (k + 1) * Qc cp ≤ Vc cp * Qc cp := Nat.mul_le_mul_right (Qc cp) hk
    simp only [S, Y, X, Wc, Ac, OUTc, XEc, Qc, Rc, Nat.succ_mul] at h1 ⊢; omega
  have hk' : k < Vc cp := hk
  have hcpA : cp.ancillas = 0 := rfl
  have hW_def : Wc cp = n + c.ancillas + Ac cp := rfl
  have hBcp : 100 * ((n + c.ancillas) + Ac cp) + 100 + (encodeQuantumCircuit cp).length ≤ B := by
    have := length_encode_postCircuit_le c; dsimp [cp] at *; omega
  let σ0 := setR (setR (LTG cp) rI2 k) rC2 (Vc cp - k)
  have hc0 : Clean σ0 := ((LTG_clean cp).setR rI2 (by decide) k).setR rC2 (by decide) (Vc cp - k)
  have h0hi : ∀ r : Rg, 15 ≤ r.val → r ≠ rI2 → r ≠ rC2 → σ0 r = 0 := fun r hr h1 h2 => by
    simp only [σ0, setR_other _ _ h2, setR_other _ _ h1]
    exact LTG_hi cp r hr
  have sX := setE_to (w := w) B rX (by decide) eBrX (by decide) σ0 p hc0
    (by simp (disch := decide) only [eBrX, Ex.AllLe, Ex.eval, σ0, setR_other, setR_same, LTG_Q]
        have : k * Qc cp ≤ Ac cp := by dsimp [X] at hXle; omega
        omega)
    (h0hi rX (by decide) (by decide) (by decide)) X
    (by simp (disch := decide) only [eBrX, Ex.eval, σ0, setR_other, setR_same, LTG_Q]; rfl) (by decide)
  let σ1 := setR σ0 rX X
  have hc1 : Clean σ1 := hc0.setR rX (by decide) X
  have sY := setE_to (w := w) B LogToffoliUniform.rY (by decide) eBrY (by decide) σ1 p hc1
    (by simp (disch := decide) only [eBrY, Ex.AllLe, Ex.eval, σ1, σ0, setR_other, setR_same, LTG_NN]; omega)
    (by simp (disch := decide) only [σ1, setR_other]; exact h0hi LogToffoliUniform.rY (by decide) (by decide) (by decide)) Y
    (by simp (disch := decide) only [eBrY, Ex.eval, σ1, σ0, setR_other, setR_same, LTG_NN]; rfl) (by decide)
  let σ2 := setR σ1 LogToffoliUniform.rY Y
  have hc2 : Clean σ2 := hc1.setR LogToffoliUniform.rY (by decide) Y
  have sS := setE_to (w := w) B rS (by decide) eBrS (by decide) σ2 p hc2
    (by simp (disch := decide) only [eBrS, Ex.AllLe, Ex.eval, σ2, σ1, σ0, setR_other, setR_same, LTG_M, LTG_H]
        dsimp [S, M] at hSle ⊢; omega)
    (by simp (disch := decide) only [σ2, σ1, setR_other]; exact h0hi rS (by decide) (by decide) (by decide)) S
    (by simp (disch := decide) only [eBrS, Ex.eval, σ2, σ1, σ0, setR_other, setR_same, LTG_M, LTG_H]; rfl) (by decide)
  have hBrBase : setR σ2 rS S = BrBase cp k := rfl
  rw [hBrBase] at sS
  have hcB : Clean (BrBase cp k) := BrBase_clean cp k
  have sKK := setE_to (w := w) B rKK (by decide) (.reg rI2) (by decide) (BrBase cp k) p hcB
    (by simp (disch := decide) only [Ex.AllLe, BrBase, setR_other, setR_same]; omega)
    (BrBase_hi0 cp k rKK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) k
    (by simp (disch := decide) only [Ex.eval, BrBase, setR_other, setR_same]) (by decide)
  let σB := setR (BrBase cp k) rKK k
  have hcσB : Clean σB := hcB.setR rKK (by decide) k
  have sIZ := notM_spec (w := w) B eInitZ sm_eInitZ σB p hcσB
    (by simp (disch := decide) only [eInitZ, Ex.AllLe, Ex.eval, σB, BrBase, setR_other, setR_same, LTG_M, LTG_OQ]
        have := cp.output.isLt; dsimp [S, M] at hSle ⊢; omega)
    (by simp (disch := decide) only [eInitZ, Ex.eval, σB, BrBase, setR_other, setR_same, LTG_M, LTG_OQ, LTG_W]
        have := cp.output.isLt; dsimp [S, M] at hSle ⊢; omega)
  rw [show σB rW = Wc cp by simp (disch := decide) only [σB, BrBase, setR_other, LTG_W]] at sIZ
  have sIA := notM_spec (w := w) B eInitAct sm_eInitAct σB p hcσB
    (by simp (disch := decide) only [eInitAct, Ex.AllLe, Ex.eval, σB, BrBase, setR_other, setR_same, LTG_M]
        dsimp [S, M] at hSle ⊢; omega)
    (by simp (disch := decide) only [eInitAct, Ex.eval, σB, BrBase, setR_other, setR_same, LTG_W, LTG_M]
        dsimp [S, M] at hSle ⊢; omega)
  rw [show σB rW = Wc cp by simp (disch := decide) only [σB, BrBase, setR_other, LTG_W]] at sIA
  have sBack := splitLTBack_spec c B k hB hk p hp
  have sClrJ := clear_spec (w := w) rJ (setR (BrBase cp k) rJ (Tc cp)) w.length
  rw [show setR (BrBase cp k) rJ (Tc cp) rJ = Tc cp by simp [setR_same]] at sClrJ
  rw [show setR (setR (BrBase cp k) rJ (Tc cp)) rJ 0 = BrBase cp k by
    rw [setR_setR]; exact setR_of_eq _ _ _ (BrBase_hi0 cp k rJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))] at sClrJ
  have sDot := Runs.of_noTape (w2 := w) noTape_ltDot (ltDot_spec cp B k hBcp hk w.length) w.length
  have sNox := Runs.of_noTape (w2 := w) noTape_ltNox (ltNox_spec cp B k hBcp hk w.length) w.length
  have sCtrl := Runs.of_noTape (w2 := w) noTape_ltCtrl (ltCtrl_spec cp B k hBcp hk w.length) w.length
  have sCells := Runs.of_noTape (w2 := w) noTape_ltCells (ltCells_spec cp B k hBcp hk w.length) w.length
  have sClrS := clear_spec (w := w) rS (BrBase cp k) w.length
  have hSV : BrBase cp k rS = S := by dsimp only [BrBase, S, Y, X, M]; simp only [setR_same]
  rw [hSV] at sClrS
  have hS0 : setR (BrBase cp k) rS 0 = σ2 := by
    simp only [BrBase, setR_setR]
    exact setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other]; exact h0hi rS (by decide) (by decide) (by decide))
  rw [hS0] at sClrS
  have sClrY := clear_spec (w := w) LogToffoliUniform.rY σ2 w.length
  have hYV : σ2 LogToffoliUniform.rY = Y := by simp [σ2, setR_same]
  rw [hYV] at sClrY
  have hY0 : setR σ2 LogToffoliUniform.rY 0 = σ1 := by
    simp only [σ2, setR_setR]
    exact setR_of_eq _ _ _ (by simp (disch := decide) only [σ1, setR_other]; exact h0hi LogToffoliUniform.rY (by decide) (by decide) (by decide))
  rw [hY0] at sClrY
  have sClrX := clear_spec (w := w) rX σ1 w.length
  have hXV : σ1 rX = X := by simp [σ1, setR_same]
  rw [hXV] at sClrX
  have hX0 : setR σ1 rX 0 = σ0 := by
    simp only [σ1, setR_setR]
    exact setR_of_eq _ _ _ (h0hi rX (by decide) (by decide) (by decide))
  rw [hX0] at sClrX
  have hB4 : 1 ≤ (B + 1) ^ 4 := Nat.one_le_pow 4 (B + 1) (by omega)
  have hB14 : B + 1 ≤ (B + 1) ^ 4 := by
    calc B + 1 = (B + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (B + 1) * (B + 1) ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow 3 (B + 1) (by omega))
      _ = (B + 1) ^ 4 := by rw [← Nat.pow_succ']
  have c620 : cb B 620 2 ≤ cb B 620 4 := cb_d (by omega)
  have c3000 : cb B 3000 2 ≤ cb B 3000 4 := cb_d (by omega)
  have cDot : cb B 6500 3 ≤ cb B 6500 4 := cb_d (by omega)
  have cNox : cb B 16000 3 ≤ cb B 16000 4 := cb_d (by omega)
  have cCtrl : cb B 45000 2 ≤ cb B 45000 4 := cb_d (by omega)
  have cCells : cb B 22000 3 ≤ cb B 22000 4 := cb_d (by omega)
  have cT : 6 * Tc cp + 2 ≤ cb B 8 4 := by unfold cb; omega
  have cS : 6 * S + 2 ≤ cb B 8 4 := by unfold cb; omega
  have cY : 6 * Y + 2 ≤ cb B 8 4 := by unfold cb; omega
  have cX : 6 * X + 2 ≤ cb B 8 4 := by unfold cb; omega
  have hTail := (sClrJ.seq (sDot.seq (sNox.seq (sCtrl.seq (sCells.seq (sClrS.seq (sClrY.seq sClrX))))))).mono (by
    unfold cb at cDot cNox cCtrl cCells cT cS cY cX ⊢; omega : _ ≤ cb B 91000 4)
  have hHead := sX.seq (sY.seq (sS.seq (sKK.seq (sIZ.seq (sIA.seq (sBack.seq hTail))))))
  refine (hHead.mono ?_).out ?_
  · have hB24 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have hb2 : 2 ≤ B + 1 := by omega
    have hsq4 : 4 ≤ (B + 1) ^ 2 := by
      have := Nat.pow_le_pow_left hb2 2
      simpa using this
    have hpow4 : (B + 1) ^ 4 = (B + 1) ^ 2 * (B + 1) ^ 2 := by
      rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add]
    have key : 8480 * (B + 1) ^ 2 ≤ 7000 * (B + 1) ^ 4 := by
      rw [hpow4]
      calc 8480 * (B + 1) ^ 2 ≤ 28000 * (B + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = 7000 * ((B + 1) ^ 2 * 4) := by omega
        _ ≤ 7000 * ((B + 1) ^ 2 * (B + 1) ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsq4)
    unfold cb at c620 c3000 ⊢; omega
  · have hBY : σB LogToffoliUniform.rY = 1 + k * Qc cp + Nc cp := by
      dsimp only [σB, BrBase]; simp (disch := decide) only [setR_other, setR_same]
    have hBM : σB rM = Mc cp := by
      simp (disch := decide) only [σB, setR_other, BrBase_val_lt cp k rM (by decide), LTG_M]
    have hBO : σB rOQ = cp.output.val := by
      simp (disch := decide) only [σB, setR_other, BrBase_val_lt cp k rOQ (by decide), LTG_OQ]
    dsimp only [cp] at *
    simp only [List.nil_append, List.append_nil, ← E_append, branchStepNG,
      eInitZ, eInitAct, Ex.eval, hBY, hBM, hBO, List.append_assoc]

theorem splitLTBranchStage_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + c.ancillas + Ac (postCircuit c)) + 100 + (encodeQuantumCircuit c).length ≤ B) :
    let cp := postCircuit c
    let w := encodeQuantumCircuit c
    Runs w splitLTBranchStage (LTG cp) w.length (LTG cp) w.length (cb B 320000 5)
      (E (Wc cp) ((List.range (Vc cp)).flatMap (branchStepNG cp))) := by
  intro cp w
  obtain ⟨_, _, _, _, hVA, _, _, _, _, _, _, _⟩ := lt_bounds cp
  have h := loopE_spec (w := w) B rI2 rC2 (by decide) (by decide) (by decide)
    (.reg rV) (by decide) splitLTBranchBody (LTG cp) w.length (LTG_clean cp)
    (LTG_hi cp rI2 (by decide)) (LTG_hi cp rC2 (by decide))
    (by simp only [Ex.AllLe, LTG_V]; dsimp only [cp] at *; omega)
    310000 4 (by decide)
    (fun k => E (Wc cp) (branchStepNG cp k))
    (fun k hk => by
      simp only [Ex.eval] at hk
      exact splitLTBranchBody_spec c B k hB hk w.length (Nat.le_refl _))
  simp only [Ex.eval, LTG_V] at h
  exact (h.mono (cb_c (by decide))).out (E_flatMap _ _ _).symm

/-- **PROVED.** Full register-machine correctness and polynomial step bound for `splitLTEmitter`. -/
theorem splitLTEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + c.ancillas + Ac (postCircuit c)) + 100 + (encodeQuantumCircuit c).length ≤ B) :
    let cp := postCircuit c
    let w := encodeQuantumCircuit c
    Runs w splitLTEmitter (init0 n) w.length (LTG cp) w.length (cb B 375000 5)
      (encodeClassicalCircuit (compileSplitLogToffoli c)) := by
  intro cp w
  have hBcp : 100 * ((n + c.ancillas) + Ac cp) + 100 + (encodeQuantumCircuit cp).length ≤ B := by
    have := length_encode_postCircuit_le c; dsimp [cp] at *; omega
  have r1 := splitSetupAndPre_spec c B hB
  have r2 := Runs.of_noTape (w2 := w) noTape_ltInitOH (ltInitOH_spec cp B hBcp w.length) w.length
  have r3 := splitLTBranchStage_spec c B hB
  have r4 := Runs.of_noTape (w2 := w) noTape_ltOutStage (ltOutStage_spec cp B hBcp w.length) w.length
  refine ((r1.seq (r2.seq (r3.seq r4))).mono ?_).out ?_
  · have c1 : cb B 40000 3 ≤ cb B 40000 5 := cb_d (by omega)
    have c2 : cb B 3000 2 ≤ cb B 3000 5 := cb_d (by omega)
    have c4 : cb B 8000 3 ≤ cb B 8000 5 := cb_d (by omega)
    unfold cb at c1 c2 c4 ⊢; omega
  · dsimp only [cp]
    simp only [encodeClassicalCircuit, compileSplitLogToffoli,
      compileSplitLogToffoliNG, compileLogToffoliNG, ← E_append, List.append_assoc]
    unfold splitWires
    rw [show n + splitAnc c = Wc (postCircuit c) from splitWires_eq c]
    rfl

/-! ## 4. P-Uniformity of `compileSplitLogToffoli` and `SplitLogToffoli ⊆ UniformP` -/

/-- **PROVED.** For any P-uniform, poly-size `SplitLogToffoli` quantum circuit family `f`,
    the compiled classical family `fun n => compileSplitLogToffoli (f n)` is `PUniformClassical`. -/
theorem compileSplitLogToffoli_pUniform {f : QuantumFamily}
    (hunif : PUniformQuantum f)
    (hanc : PolyBounded (fun n => (f n).ancillas))
    (hsz : PolyBounded (fun n => (f n).gates.length))
    (hsplit : SplitLogToffoli f) :
    PUniformClassical (fun n => compileSplitLogToffoli (f n)) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hunif
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hAc : PolyBounded (fun n => Ac (postCircuit (f n))) := by
    obtain ⟨cA, dA, hA⟩ := (compileSplitLogToffoli_size_poly f hanc hsz hsplit).1
    refine ⟨cA, dA, fun n => ?_⟩
    have := hA n
    simp only [compileSplitLogToffoli, splitAnc] at this
    dsimp only
    omega
  have hB : PolyBounded (fun n => 100 * (n + (f n).ancillas + Ac (postCircuit (f n))) + 100 + Lb n + 1) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add
      (PolyBounded.scale 100 (PolyBounded.add (PolyBounded.add hn hanc) hAc)) (PolyBounded.const 100)) hLb)
      (PolyBounded.const 1)
  have hB5 : PolyBounded (fun n => cb (100 * (n + (f n).ancillas + Ac (postCircuit (f n))) + 100 + Lb n) 375000 5) :=
    PolyBounded.mono (fun n => by
      unfold cb
      set b := 100 * (n + (f n).ancillas + Ac (postCircuit (f n))) + 100 + Lb n + 1
      show 375000 * b ^ 5 ≤ 375000 * (b * (b * (b * (b * b))))
      simp [Nat.pow_succ, Nat.mul_assoc])
      (PolyBounded.scale 375000 (PolyBounded.mul hB (PolyBounded.mul hB (PolyBounded.mul hB (PolyBounded.mul hB hB)))))
  unfold PUniformClassical
  refine polyTime_compose hunif splitLTEmitter
    (fun n => encodeClassicalCircuit (compileSplitLogToffoli (f n))) _ hB5 ?_
  intro n
  obtain ⟨cost, hle, hexec⟩ :=
    splitLTEmitter_spec (f n) (100 * (n + (f n).ancillas + Ac (postCircuit (f n))) + 100 + Lb n)
      (by have := hlen n; omega)
  exact ⟨_, _, cost, hle, hexec⟩

/-- **HEADLINE THEOREM (PROVED, ZERO `sorry`).**
    Every P-uniform, poly-size quantum circuit family with `O(log n)` post-Hadamard Toffolis
    (and arbitrarily many polynomial pre-Hadamard Toffolis + arbitrarily many polynomial
    Hadamards) decides a language in `UniformP`.

    Strictly generalizes BOTH `LogHUniform` (which requires `O(log n)` Hadamards)
    AND `LogToffoliUniform` (which requires `O(log n)` total Toffolis). -/
theorem splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hunif : PUniformQuantum f)
    (hanc : PolyBounded (fun n => (f n).ancillas))
    (hsz : PolyBounded (fun n => (f n).gates.length))
    (hdec : DecidesQuantum f L)
    (hsplit : SplitLogToffoli f) :
    UniformP L := by
  have hSize := compileSplitLogToffoli_size_poly f hanc hsz hsplit
  refine ⟨fun n => compileSplitLogToffoli (f n),
    compileSplitLogToffoli_pUniform hunif hanc hsz hsplit,
    hSize.1, hSize.2, ?_⟩
  intro x
  rw [compileSplitLogToffoli_correct]
  constructor
  · exact (hdec x).1
  · intro ha
    apply Classical.byContradiction
    intro hn
    exact accepts_not_rejects _ _ ha ((hdec x).2 hn)

/-- **COROLLARY (PROVED).** Classical-prefix (arbitrary poly Toffoli/CNOT/X) followed by
    arbitrary poly Clifford (Toffoli-free `{X, CNOT, H}`) is unconditionally in `UniformP`. -/
theorem classicalThenClifford_in_uniformP {L : Language} {f : QuantumFamily}
    (hunif : PUniformQuantum f)
    (hanc : PolyBounded (fun n => (f n).ancillas))
    (hsz : PolyBounded (fun n => (f n).gates.length))
    (hdec : DecidesQuantum f L)
    (hcliff : ∀ n, postHToffoliCount (f n) = 0) :
    UniformP L :=
  splitLogToffoli_in_uniformP hunif hanc hsz hdec ⟨0, 0, fun n => by rw [hcliff n]; exact Nat.zero_le _⟩

/-! ## 5. Exact Residual Seam Isolation & Factoring Litmus Test -/

/-- **THE EXACT IRREDUCIBLE INTERFERENCE SEAM (`InterleavedInterferenceCompressionOpen`).**
    Every P-uniform, poly-size quantum circuit family `f` admits a semantically equivalent
    P-uniform, poly-size quantum circuit family `f'` with `O(log n)` **post-Hadamard** Toffolis
    (`SplitLogToffoli f'`).

    Because `LogToffoliConjecture` is unconditionally FALSE (`not_logToffoliConjecture`) while
    `SplitLogToffoli ⊆ UniformP` (`splitLogToffoli_in_uniformP`), this is the sharpest possible
    Toffoli-resource compression seam: it allows arbitrary `poly(n)` classical Toffolis before the
    first Hadamard and arbitrary `poly(n)` Hadamards after it, isolating the exact remaining
    barrier to **interleaved `H–Toffoli–H` interference** (more than `O(log n)` Toffolis after
    the first Hadamard). -/
def InterleavedInterferenceCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

/-- **EXACT BICONDITIONAL (PROVED).**
    `InterleavedInterferenceCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem interleavedInterferenceCompression_iff_P_eq_BQP :
    InterleavedInterferenceCompressionOpen ↔ P_eq_BQP_uniform := by
  constructor
  · intro hComp
    show UniformP = UniformBQP
    funext L
    apply propext
    constructor
    · exact uniform_p_subset_bqp L
    · intro hL
      obtain ⟨f, hunif, hanc, hsz, hdec⟩ := hL
      obtain ⟨f', hunif', hanc', hsz', hdec', hsplit'⟩ := hComp L f hunif hanc hsz hdec
      exact splitLogToffoli_in_uniformP hunif' hanc' hsz' hdec' hsplit'
  · intro hPBQP L f hunif hanc hsz hdec
    have hB : UniformBQP L := ⟨f, hunif, hanc, hsz, hdec⟩
    have hP : UniformP L := by
      have hEq : UniformP = UniformBQP := hPBQP
      rw [hEq]
      exact hB
    obtain ⟨g, hU, hA, hG, hD, hH⟩ := uniformP_hfree_family hP
    exact ⟨g, hU, hA, hG, hD, splitLogToffoli_of_hFree hH⟩

/-- **EXACT BICONDITIONAL (PROVED).**
    `InterleavedInterferenceCompressionOpen ↔ SparseHadamardAttack.IrreducibleHadamardCompressionOpen`. -/
theorem interleavedInterferenceCompression_iff_irreducibleHadamard :
    InterleavedInterferenceCompressionOpen ↔
      SparseHadamardAttack.IrreducibleHadamardCompressionOpen :=
  interleavedInterferenceCompression_iff_P_eq_BQP.trans
    irreducibleHadamardCompression_iff_P_eq_BQP.symm

/-- **FACTORING LITMUS TEST 1 (PROVED).**
    Closing `IrreducibleHadamardCompressionOpen` puts integer factoring in `UniformP`. -/
theorem factoring_in_uniformP_of_irreducibleHadamard
    (h : SparseHadamardAttack.IrreducibleHadamardCompressionOpen) :
    UniformP PvsBQP.Factoring := by
  have hEq : UniformP = UniformBQP := irreducibleHadamardCompression_iff_P_eq_BQP.mp h
  rw [hEq]
  exact Stage4.FactoringBridge.factoring_in_uniform_bqp

/-- **FACTORING LITMUS TEST 2 (PROVED).**
    Closing `InterleavedInterferenceCompressionOpen` puts integer factoring in `UniformP`. -/
theorem factoring_in_uniformP_of_interleavedInterference
    (h : InterleavedInterferenceCompressionOpen) :
    UniformP PvsBQP.Factoring := by
  have hEq : UniformP = UniformBQP := interleavedInterferenceCompression_iff_P_eq_BQP.mp h
  rw [hEq]
  exact Stage4.FactoringBridge.factoring_in_uniform_bqp

/-- **FACTORING LITMUS TEST 3 (PROVED).**
    Even compressing the single factoring circuit family (or any equivalent P-uniform poly-size
    quantum family for `Factoring`) to `O(log n)` post-Hadamard Toffolis (`SplitLogToffoli`)
    immediately puts `PvsBQP.Factoring` in `UniformP`. -/
theorem factoring_in_uniformP_of_splitLogToffoli {f : QuantumFamily}
    (hunif : PUniformQuantum f)
    (hanc : PolyBounded (fun n => (f n).ancillas))
    (hsz : PolyBounded (fun n => (f n).gates.length))
    (hdec : DecidesQuantum f PvsBQP.Factoring)
    (hsplit : SplitLogToffoli f) :
    UniformP PvsBQP.Factoring :=
  splitLogToffoli_in_uniformP hunif hanc hsz hdec hsplit

end InterferenceAttack
end PvsBQP
