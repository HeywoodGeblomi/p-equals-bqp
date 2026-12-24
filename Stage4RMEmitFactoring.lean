/-
  Stage4RMEmitFactoring.lean — Gap B3 Uniform Assembly for `factoringFamily`

  Provides:
  - Section 1: `shiftUpAG`, `compile_shiftUp_mapQGate_ffWireMap`, `embedRange_mapQGate_ffWireMap`,
    and `shiftUpAG` translation-invariance lemmas for AG building blocks.
  - (Subsequent sections: `emitParsePairMapped`, `emitFfPrefix`, `emitLoadRoundOracle`,
    `emitExtractDivisor`, outer round loop, `factoringFamily_pUniform`, `factoringInUniformBQP`.)

  Zero `sorry`, zero `admit`, zero `native_decide`.
-/
import Stage4FactoringFamily
import Stage4RMEmitParse
import Stage4RMEmitRoundOracle
import Stage4RMEmitKitaev
import Stage4RMEmitRecSplit

namespace PvsBQP.Stage4.RMEmitFactoring

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.DivVerify
open PvsBQP.Stage4.RecSplitAG
open PvsBQP.Stage4.FactoringFamily
open PvsBQP.Stage4.OrderAG
open PvsBQP.Stage4.GcdAG
open PvsBQP.Stage4.CFAG
open PvsBQP.Stage4.PrimePowerAG
open PvsBQP.Stage4.KitaevDecodeAG
open PvsBQP.Stage4.BaseSelectNA
open PvsBQP.Stage4.WidthSweep
open PvsBQP.Stage4.PostProc
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitAnd
open PvsBQP.Stage4.ParseAG
open PvsBQP.Stage4.RMEmitParse
open PvsBQP.Stage4.RMEmitArith
open PvsBQP.Stage4.RMEmitDiv
open PvsBQP.Stage4.RMEmitDivFull
open PvsBQP.Stage4.RMEmitCtrlU
open PvsBQP.Stage4.RMEmitRoundOracle
open PvsBQP.Stage4.RMEmitKitaev
open PvsBQP.Stage4.RMEmitRecSplit

/-! ## 1. Wire-map shift lemmas (`shiftUpAG`, `ffWireMap`, `embedRange`) -/

/-- Shift every wire index of an `AG` gate upward by `d`. -/
def shiftUpAG (d : Nat) : AG → AG
  | .x t => .x (t + d)
  | .cx c t => .cx (c + d) (t + d)
  | .ccx a b t => .ccx (a + d) (b + d) (t + d)

theorem shiftUpAG_map_append (d : Nat) (L1 L2 : List AG) :
    (L1 ++ L2).map (shiftUpAG d) = L1.map (shiftUpAG d) ++ L2.map (shiftUpAG d) :=
  List.map_append

theorem shiftUpAG_map_reverse (d : Nat) (L : List AG) :
    L.reverse.map (shiftUpAG d) = (L.map (shiftUpAG d)).reverse :=
  List.map_reverse

theorem ffWireMap_of_ge (n i : Nat) (hge : n ≤ i) (hlt : i < ffTotalWires n) :
    ffWireMap n ⟨i, hlt⟩ = ⟨i - n, by have := ffTotalWires_ge_n n; omega⟩ := by
  unfold ffWireMap
  have hnot : ¬ (i < n) := by omega
  rw [dite_eq_right hnot]

theorem ffWireMap_of_lt (n i : Nat) (hlt : i < n) :
    ffWireMap n ⟨i, Nat.lt_of_lt_of_le hlt (ffTotalWires_ge_n n)⟩ =
      ⟨(ffTotalWires n - n) + i, by have := ffTotalWires_ge_n n; omega⟩ := by
  unfold ffWireMap
  rw [dite_eq_left hlt]

theorem ffWireMap_add (n i : Nat) (hlt : i + n < ffTotalWires n) :
    ffWireMap n ⟨i + n, hlt⟩ = ⟨i, by have := ffTotalWires_ge_n n; omega⟩ := by
  rw [ffWireMap_of_ge n (i + n) (by omega) hlt]
  apply Fin.ext; dsimp; omega

theorem toQ_shiftUp_mapQGate_ffWireMap (n : Nat) (g : AG)
    (h : g.all (fun i => i + n < ffTotalWires n)) :
    (AG.toQ (ffTotalWires n) (shiftUpAG n g)).map (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      AG.toQ (n + (ffTotalWires n - n)) g := by
  have hge := ffTotalWires_ge_n n
  cases g with
  | x t =>
    dsimp only [AG.all] at h
    have ht' : t < n + (ffTotalWires n - n) := by omega
    simp only [shiftUpAG, AG.toQ, h, ht', ↓reduceDIte, List.map_cons, List.map_nil, mapQGate]
    congr 1; congr 1; exact ffWireMap_add n t h
  | cx c t =>
    dsimp only [AG.all] at h
    have hc' : c < n + (ffTotalWires n - n) := by omega
    have ht' : t < n + (ffTotalWires n - n) := by omega
    simp only [shiftUpAG, AG.toQ]
    by_cases hne : c = t
    · subst hne
      have h1 : ¬ (c + n < ffTotalWires n ∧ c + n < ffTotalWires n ∧ c + n ≠ c + n) := by omega
      have h2 : ¬ (c < n + (ffTotalWires n - n) ∧ c < n + (ffTotalWires n - n) ∧ c ≠ c) := by omega
      rw [dite_eq_right h1, dite_eq_right h2]; rfl
    · have h1 : c + n < ffTotalWires n ∧ t + n < ffTotalWires n ∧ c + n ≠ t + n := ⟨h.1, h.2, by omega⟩
      have h2 : c < n + (ffTotalWires n - n) ∧ t < n + (ffTotalWires n - n) ∧ c ≠ t := ⟨hc', ht', hne⟩
      rw [dite_eq_left h1, dite_eq_left h2]
      simp only [List.map_cons, List.map_nil, mapQGate]
      congr 1
      have hfc := ffWireMap_add n c h.1
      have hft := ffWireMap_add n t h.2
      simp only [hfc, hft]
  | ccx a b t =>
    dsimp only [AG.all] at h
    have ha' : a < n + (ffTotalWires n - n) := by omega
    have hb' : b < n + (ffTotalWires n - n) := by omega
    have ht' : t < n + (ffTotalWires n - n) := by omega
    simp only [shiftUpAG, AG.toQ]
    by_cases hne : a ≠ t ∧ b ≠ t
    · have h1 : a + n < ffTotalWires n ∧ b + n < ffTotalWires n ∧ t + n < ffTotalWires n ∧
          a + n ≠ t + n ∧ b + n ≠ t + n := ⟨h.1, h.2.1, h.2.2, by omega, by omega⟩
      have h2 : a < n + (ffTotalWires n - n) ∧ b < n + (ffTotalWires n - n) ∧ t < n + (ffTotalWires n - n) ∧
          a ≠ t ∧ b ≠ t := ⟨ha', hb', ht', hne.1, hne.2⟩
      rw [dite_eq_left h1, dite_eq_left h2]
      simp only [List.map_cons, List.map_nil, mapQGate]
      congr 1
      have hfa := ffWireMap_add n a h.1
      have hfb := ffWireMap_add n b h.2.1
      have hft := ffWireMap_add n t h.2.2
      simp only [hfa, hfb, hft]
    · have h1 : ¬ (a + n < ffTotalWires n ∧ b + n < ffTotalWires n ∧ t + n < ffTotalWires n ∧
          a + n ≠ t + n ∧ b + n ≠ t + n) := by omega
      have h2 : ¬ (a < n + (ffTotalWires n - n) ∧ b < n + (ffTotalWires n - n) ∧ t < n + (ffTotalWires n - n) ∧
          a ≠ t ∧ b ≠ t) := by omega
      rw [dite_eq_right h1, dite_eq_right h2]; rfl

/-- Compiling a shifted-up `AG` list and mapping by `ffWireMap n` cancels the shift. -/
theorem compile_shiftUp_mapQGate_ffWireMap (n : Nat) (L : List AG)
    (hL : Touch (fun i => i + n < ffTotalWires n) L) :
    (compile (ffTotalWires n) (L.map (shiftUpAG n))).map (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      compile (n + (ffTotalWires n - n)) L := by
  induction L with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, compile, List.flatMap_cons, List.map_append]
    unfold compile at ih
    rw [toQ_shiftUp_mapQGate_ffWireMap n g (hL g (List.mem_cons_self ..)),
        ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]

/-- Mapping an `embedRange` gate at offset `off ≥ n` through `ffWireMap n` yields `embedRange (off - n)`. -/
theorem embedRange_mapQGate_ffWireMap (n off m0 : Nat)
    (hoff : n ≤ off) (hle : off + m0 ≤ ffTotalWires n) (g : QGate m0) :
    mapQGate (ffWireMap n) (ffWireMap_inj n) (embedRange off (ffTotalWires n) hle g) =
      embedRange (off - n) (n + (ffTotalWires n - n)) (by have := ffTotalWires_ge_n n; omega) g := by
  have hge := ffTotalWires_ge_n n
  have hwire : ∀ (i : Fin m0),
      ffWireMap n ⟨off + i.val, by omega⟩ = ⟨(off - n) + i.val, by omega⟩ := fun i => by
    rw [ffWireMap_of_ge n (off + i.val) (by omega) (by omega)]
    apply Fin.ext; dsimp; omega
  cases g with
  | x t => simp only [embedRange, mapQGate, hwire]
  | h t => simp only [embedRange, mapQGate, hwire]
  | cnot c t h => simp only [embedRange, mapQGate, hwire]
  | toffoli c1 c2 t h1 h2 => simp only [embedRange, mapQGate, hwire]

theorem ffRoundQ_mapQGate_ffWireMap (n s : Nat) (hs : s < ffR n) :
    (ffRoundQ n s hs).map (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      (roundOracleCircuit n).map
        (embedRange (ffQBlock n s - n) (n + (ffTotalWires n - n))
          (by have := ffQBlock_le n s hs; have := ffTotalWires_ge_n n; omega)) := by
  have hge : n ≤ ffQBlock n s := by
    unfold ffQBlock ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit
      ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb
    omega
  unfold ffRoundQ
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  exact embedRange_mapQGate_ffWireMap n (ffQBlock n s) (roundOracleWires n) hge (ffQBlock_le n s hs) g

/-! ### `shiftUpAG` translation-invariance for core AG builders -/

theorem shiftUpAG_copyG (d : Nat) : ∀ s dst m,
    (copyG s dst m).map (shiftUpAG d) = copyG (s + d) (dst + d) m
  | _, _, 0 => rfl
  | s, dst, m + 1 => by
    simp only [copyG, List.map_cons, shiftUpAG]
    rw [shiftUpAG_copyG d (s + 1) (dst + 1) m]
    simp only [Nat.add_right_comm]

theorem shiftUpAG_ccopyG (d q : Nat) : ∀ s dst m,
    (ccopyG q s dst m).map (shiftUpAG d) = ccopyG (q + d) (s + d) (dst + d) m
  | _, _, 0 => rfl
  | s, dst, m + 1 => by
    simp only [ccopyG, List.map_cons, shiftUpAG]
    rw [shiftUpAG_ccopyG d q (s + 1) (dst + 1) m]
    simp only [Nat.add_right_comm]

theorem shiftUpAG_andChainAux (d a c : Nat) : ∀ m,
    (andChainAux a c m).map (shiftUpAG d) = andChainAux (a + d) (c + d) m
  | 0 => rfl
  | 1 => by simp [andChainAux, shiftUpAG]
  | m + 2 => by
    unfold andChainAux
    rw [shiftUpAG_map_append, shiftUpAG_andChainAux d a c (m + 1)]
    simp only [List.map_cons, List.map_nil, shiftUpAG, Nat.add_right_comm]

theorem shiftUpAG_notG (d : Nat) : ∀ a m,
    (notG a m).map (shiftUpAG d) = notG (a + d) m
  | _, 0 => rfl
  | a, m + 1 => by
    simp only [notG, List.map_cons, shiftUpAG]
    rw [shiftUpAG_notG d (a + 1) m]
    simp only [Nat.add_right_comm]

theorem shiftUpAG_isZeroG (d a out m p : Nat) :
    (isZeroG a out m p).map (shiftUpAG d) = isZeroG (a + d) (out + d) m (p + d) := by
  unfold isZeroG
  split
  · simp [shiftUpAG]
  · simp only [shiftUpAG_map_append, shiftUpAG_map_reverse, shiftUpAG_notG,
      shiftUpAG_andChainAux, List.map_cons, List.map_nil, shiftUpAG, Nat.add_right_comm]

theorem shiftUpAG_loadCopyG (d MsBase cOff w' L S : Nat) :
    (loadCopyG MsBase cOff w' L S).map (shiftUpAG d) =
      loadCopyG (MsBase + d) (cOff + d) w' L S := by
  unfold loadCopyG
  simp only [shiftUpAG_map_append, List.map_cons, List.map_nil, shiftUpAG, shiftUpAG_copyG,
    Nat.add_right_comm]

theorem shiftUpAG_loadBlockG (d MsBase w' L S : Nat) : ∀ bOff K,
    (loadBlockG MsBase bOff w' L S K).map (shiftUpAG d) =
      loadBlockG (MsBase + d) (bOff + d) w' L S K
  | _, 0 => rfl
  | bOff, K + 1 => by
    unfold loadBlockG
    rw [shiftUpAG_map_append, shiftUpAG_loadCopyG, shiftUpAG_loadBlockG d MsBase w' L S _ K]
    simp only [Nat.add_right_comm]

theorem shiftUpAG_loadSweepG (d MsBase n : Nat) : ∀ sOff ws,
    (loadSweepG MsBase sOff n ws).map (shiftUpAG d) =
      loadSweepG (MsBase + d) (sOff + d) n ws
  | _, [] => rfl
  | sOff, w' :: ws => by
    unfold loadSweepG
    rw [shiftUpAG_map_append, shiftUpAG_loadBlockG, shiftUpAG_loadSweepG d MsBase n _ ws]
    simp only [Nat.add_right_comm]

theorem shiftUpAG_loadRoundOracleG (d MsBase qOff n : Nat) :
    (loadRoundOracleG MsBase qOff n).map (shiftUpAG d) =
      loadRoundOracleG (MsBase + d) (qOff + d) n :=
  shiftUpAG_loadSweepG d MsBase n qOff (candWidthsHalf n)


/-! ## 2. Mapped `parsePairG` bridge (`parsePairMappedG`) -/

/-- Map every wire index of an `AG` gate by `f : Nat → Nat`. -/
def mapAG (f : Nat → Nat) : AG → AG
  | .x t => .x (f t)
  | .cx c t => .cx (f c) (f t)
  | .ccx a b t => .ccx (f a) (f b) (f t)

/-- Wire index map on `Nat` corresponding to `ffWireMap n`. -/
def ffWireNat (n i : Nat) : Nat :=
  if i < n then (ffTotalWires n - n) + i else i - n

theorem ffWireMap_val_eq (n : Nat) (i : Fin (ffTotalWires n)) :
    (ffWireMap n i).val = ffWireNat n i.val := by
  unfold ffWireMap ffWireNat
  by_cases h : i.val < n
  · rw [dite_eq_left h, ite_eq_left h]
  · rw [dite_eq_right h, ite_eq_right h]

theorem ffWireNat_lt (n i : Nat) (hi : i < ffTotalWires n) :
    ffWireNat n i < n + (ffTotalWires n - n) := by
  have hge := ffTotalWires_ge_n n
  unfold ffWireNat; split <;> omega

theorem ffWireNat_inj (n i j : Nat) (hi : i < ffTotalWires n) (hj : j < ffTotalWires n)
    (heq : ffWireNat n i = ffWireNat n j) : i = j := by
  have hge := ffTotalWires_ge_n n
  unfold ffWireNat at heq
  by_cases h1 : i < n <;> by_cases h2 : j < n <;> simp only [h1, h2, ↓reduceIte] at heq <;> omega

theorem toQ_mapAG_ffWireMap (n : Nat) (g : AG) (h : g.all (fun i => i < ffTotalWires n)) :
    (AG.toQ (ffTotalWires n) g).map (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      AG.toQ (n + (ffTotalWires n - n)) (mapAG (ffWireNat n) g) := by
  cases g with
  | x t =>
    dsimp only [AG.all] at h
    have ht' := ffWireNat_lt n t h
    simp only [mapAG, AG.toQ, h, ht', ↓reduceDIte, List.map_cons, List.map_nil, mapQGate]
    congr 1; congr 1; apply Fin.ext; exact ffWireMap_val_eq n ⟨t, h⟩
  | cx c t =>
    dsimp only [AG.all] at h
    have hc' := ffWireNat_lt n c h.1
    have ht' := ffWireNat_lt n t h.2
    simp only [mapAG, AG.toQ]
    by_cases hne : c = t
    · subst hne
      have h1 : ¬ (c < ffTotalWires n ∧ c < ffTotalWires n ∧ c ≠ c) := by omega
      have h2 : ¬ (ffWireNat n c < n + (ffTotalWires n - n) ∧
          ffWireNat n c < n + (ffTotalWires n - n) ∧ ffWireNat n c ≠ ffWireNat n c) := by omega
      rw [dite_eq_right h1, dite_eq_right h2]; rfl
    · have hfn : ffWireNat n c ≠ ffWireNat n t := fun heq => hne (ffWireNat_inj n c t h.1 h.2 heq)
      have h1 : c < ffTotalWires n ∧ t < ffTotalWires n ∧ c ≠ t := ⟨h.1, h.2, hne⟩
      have h2 : ffWireNat n c < n + (ffTotalWires n - n) ∧
          ffWireNat n t < n + (ffTotalWires n - n) ∧ ffWireNat n c ≠ ffWireNat n t := ⟨hc', ht', hfn⟩
      rw [dite_eq_left h1, dite_eq_left h2]
      simp only [List.map_cons, List.map_nil, mapQGate]
      congr 1
      have hfc : ffWireMap n ⟨c, h.1⟩ = ⟨ffWireNat n c, hc'⟩ := Fin.ext (ffWireMap_val_eq n ⟨c, h.1⟩)
      have hft : ffWireMap n ⟨t, h.2⟩ = ⟨ffWireNat n t, ht'⟩ := Fin.ext (ffWireMap_val_eq n ⟨t, h.2⟩)
      simp only [hfc, hft]
  | ccx a b t =>
    dsimp only [AG.all] at h
    have ha' := ffWireNat_lt n a h.1
    have hb' := ffWireNat_lt n b h.2.1
    have ht' := ffWireNat_lt n t h.2.2
    simp only [mapAG, AG.toQ]
    by_cases hne : a ≠ t ∧ b ≠ t
    · have hfn1 : ffWireNat n a ≠ ffWireNat n t := fun heq => hne.1 (ffWireNat_inj n a t h.1 h.2.2 heq)
      have hfn2 : ffWireNat n b ≠ ffWireNat n t := fun heq => hne.2 (ffWireNat_inj n b t h.2.1 h.2.2 heq)
      have h1 : a < ffTotalWires n ∧ b < ffTotalWires n ∧ t < ffTotalWires n ∧ a ≠ t ∧ b ≠ t :=
        ⟨h.1, h.2.1, h.2.2, hne.1, hne.2⟩
      have h2 : ffWireNat n a < n + (ffTotalWires n - n) ∧
          ffWireNat n b < n + (ffTotalWires n - n) ∧
          ffWireNat n t < n + (ffTotalWires n - n) ∧
          ffWireNat n a ≠ ffWireNat n t ∧ ffWireNat n b ≠ ffWireNat n t :=
        ⟨ha', hb', ht', hfn1, hfn2⟩
      rw [dite_eq_left h1, dite_eq_left h2]
      simp only [List.map_cons, List.map_nil, mapQGate]
      congr 1
      have hfa : ffWireMap n ⟨a, h.1⟩ = ⟨ffWireNat n a, ha'⟩ := Fin.ext (ffWireMap_val_eq n ⟨a, h.1⟩)
      have hfb : ffWireMap n ⟨b, h.2.1⟩ = ⟨ffWireNat n b, hb'⟩ := Fin.ext (ffWireMap_val_eq n ⟨b, h.2.1⟩)
      have hft : ffWireMap n ⟨t, h.2.2⟩ = ⟨ffWireNat n t, ht'⟩ := Fin.ext (ffWireMap_val_eq n ⟨t, h.2.2⟩)
      simp only [hfa, hfb, hft]
    · have h1 : ¬ (a < ffTotalWires n ∧ b < ffTotalWires n ∧ t < ffTotalWires n ∧ a ≠ t ∧ b ≠ t) := by omega
      have h2 : ¬ (ffWireNat n a < n + (ffTotalWires n - n) ∧
          ffWireNat n b < n + (ffTotalWires n - n) ∧
          ffWireNat n t < n + (ffTotalWires n - n) ∧
          ffWireNat n a ≠ ffWireNat n t ∧ ffWireNat n b ≠ ffWireNat n t) := by
        intro ⟨_, _, _, hfn1, hfn2⟩
        exact hne ⟨fun heq => hfn1 (congrArg (ffWireNat n) heq),
                   fun heq => hfn2 (congrArg (ffWireNat n) heq)⟩
      rw [dite_eq_right h1, dite_eq_right h2]; rfl

/-- General `compile` commutation with `ffWireMap n` via `mapAG (ffWireNat n)`. -/
theorem compile_mapAG_ffWireMap (n : Nat) (L : List AG)
    (hL : Touch (fun i => i < ffTotalWires n) L) :
    (compile (ffTotalWires n) L).map (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      compile (n + (ffTotalWires n - n)) (L.map (mapAG (ffWireNat n))) := by
  induction L with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, compile, List.flatMap_cons, List.map_append]
    unfold compile at ih
    rw [toQ_mapAG_ffWireMap n g (hL g (List.mem_cons_self ..)),
        ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]


/-- Mapped version of `evenCopyG`: copies `inOff + 2*j` into `pFl + j`. -/
def evenCopyMappedG (inOff : Nat) : Nat → Nat → List AG
  | 0, _ => []
  | j + 1, pFl => evenCopyMappedG inOff j pFl ++ [.cx (inOff + 2 * j) (pFl + j)]

/-- Mapped version of `oddCCopyG`: controlled on `ctrl`, copies `inOff + 2*j + 1` into `Nb + j`. -/
def oddCCopyMappedG (inOff ctrl Nb : Nat) : Nat → List AG
  | 0 => []
  | j + 1 => oddCCopyMappedG inOff ctrl Nb j ++ [.ccx ctrl (inOff + 2 * j + 1) (Nb + j)]

/-- Mapped version of `parseStepFlags`. -/
def parseStepFlagsMapped (inOff n s p : Nat) : List AG :=
  evenCopyMappedG inOff s p ++
  [.cx (inOff + 2 * s) (p + s), .x (p + s),
   .cx (inOff + (2 * s + 1)) (p + s + 1), .x (p + s + 1)] ++
  (if s = 0 then [.x (p + s + 2)] else [.cx (inOff + (2 * (s - 1) + 1)) (p + s + 2)]) ++
  (if 2 * s + 2 = n then [.x (p + s + 3)] else [.cx (inOff + (n - 1)) (p + s + 3)])

/-- Mapped version of `parseStepFwd`. -/
def parseStepFwdMapped (inOff n s p : Nat) : List AG :=
  parseStepFlagsMapped inOff n s p ++ andChainAux p (p + n + 4) (s + 4)

/-- Mapped version of `parseStepCopy`. -/
def parseStepCopyMapped (inOff n s Nb Kb vOut p : Nat) : List AG :=
  let ctrl := p + n + 4 + (s + 3)
  [.cx ctrl vOut] ++
  oddCCopyMappedG inOff ctrl Nb s ++
  ccopyG ctrl (inOff + (2 * s + 2)) Kb (n - (2 * s + 2))

/-- Mapped version of `parsePairStepG`. -/
def parsePairStepMappedG (inOff n s Nb Kb vOut p : Nat) : List AG :=
  parseStepFwdMapped inOff n s p ++ parseStepCopyMapped inOff n s Nb Kb vOut p ++
    (parseStepFwdMapped inOff n s p).reverse

/-- Mapped version of `parsePairLoopG`. -/
def parsePairLoopMappedG (inOff n Nb Kb vOut p : Nat) : Nat → List AG
  | 0 => []
  | m + 1 => parsePairLoopMappedG inOff n Nb Kb vOut p m ++ parsePairStepMappedG inOff n m Nb Kb vOut p

/-- Mapped version of `parsePairG`. -/
def parsePairMappedG (inOff n Nb Kb vOut p : Nat) : List AG :=
  parsePairLoopMappedG inOff n Nb Kb vOut p (n / 2)

theorem ffWireNat_lt_eq (n i : Nat) (h : i < n) :
    ffWireNat n i = (ffTotalWires n - n) + i := by
  unfold ffWireNat; rw [ite_eq_left h]

theorem ffWireNat_ge_eq (n i : Nat) (h : n ≤ i) :
    ffWireNat n i = i - n := by
  unfold ffWireNat; rw [ite_eq_right (by omega)]

theorem mapAG_evenCopyG (n pFl : Nat) (hp : n ≤ pFl) : ∀ s, 2 * s ≤ n →
    (evenCopyG s pFl).map (mapAG (ffWireNat n)) =
      evenCopyMappedG (ffTotalWires n - n) s (pFl - n)
  | 0, _ => rfl
  | j + 1, hj => by
    unfold evenCopyG evenCopyMappedG
    rw [List.map_append, mapAG_evenCopyG n pFl hp j (by omega)]
    simp only [List.map_cons, List.map_nil, mapAG]
    rw [ffWireNat_lt_eq n (2 * j) (by omega), ffWireNat_ge_eq n (pFl + j) (by omega)]
    have : pFl + j - n = pFl - n + j := by omega
    rw [this]

theorem mapAG_oddCCopyG (n ctrl Nb : Nat) (hc : n ≤ ctrl) (hNb : n ≤ Nb) : ∀ s, 2 * s ≤ n →
    (oddCCopyG ctrl Nb s).map (mapAG (ffWireNat n)) =
      oddCCopyMappedG (ffTotalWires n - n) (ctrl - n) (Nb - n) s
  | 0, _ => rfl
  | j + 1, hj => by
    unfold oddCCopyG oddCCopyMappedG
    rw [List.map_append, mapAG_oddCCopyG n ctrl Nb hc hNb j (by omega)]
    simp only [List.map_cons, List.map_nil, mapAG]
    rw [ffWireNat_ge_eq n ctrl hc, ffWireNat_lt_eq n (2 * j + 1) (by omega),
        ffWireNat_ge_eq n (Nb + j) (by omega)]
    have h1 : Nb + j - n = Nb - n + j := by omega
    have h2 : ffTotalWires n - n + (2 * j + 1) = ffTotalWires n - n + 2 * j + 1 := by omega
    rw [h1, h2]

theorem mapAG_andChainAux (n a c : Nat) (ha : n ≤ a) (hc : n ≤ c) : ∀ m,
    (andChainAux a c m).map (mapAG (ffWireNat n)) = andChainAux (a - n) (c - n) m
  | 0 => rfl
  | 1 => by
    simp only [andChainAux, List.map_cons, List.map_nil, mapAG,
      ffWireNat_ge_eq n a ha, ffWireNat_ge_eq n c hc]
  | m + 2 => by
    unfold andChainAux
    rw [List.map_append, mapAG_andChainAux n a c ha hc (m + 1)]
    simp only [List.map_cons, List.map_nil, mapAG,
      ffWireNat_ge_eq n (c + m) (by omega),
      ffWireNat_ge_eq n (a + (m + 1)) (by omega),
      ffWireNat_ge_eq n (c + (m + 1)) (by omega)]
    congr 1; congr 1; congr 1 <;> omega

theorem mapAG_ccopyG_in (n ctrl : Nat) (hc : n ≤ ctrl) : ∀ s dst m,
    s + m ≤ n → n ≤ dst →
    (ccopyG ctrl s dst m).map (mapAG (ffWireNat n)) =
      ccopyG (ctrl - n) ((ffTotalWires n - n) + s) (dst - n) m
  | _, _, 0, _, _ => rfl
  | s, dst, m + 1, hs, hd => by
    unfold ccopyG
    simp only [List.map_cons, mapAG]
    rw [ffWireNat_ge_eq n ctrl hc, ffWireNat_lt_eq n s (by omega),
        ffWireNat_ge_eq n dst hd, mapAG_ccopyG_in n ctrl hc (s + 1) (dst + 1) m (by omega) (by omega)]
    have h1 : (ffTotalWires n - n) + (s + 1) = (ffTotalWires n - n) + s + 1 := by omega
    have h2 : dst + 1 - n = dst - n + 1 := by omega
    rw [h1, h2]

theorem mapAG_parsePairStepG (n s Nb Kb vOut p : Nat) (hs : 2 * s + 2 ≤ n)
    (hNb : n ≤ Nb) (hKb : n ≤ Kb) (hv : n ≤ vOut) (hp : n ≤ p) :
    (parsePairStepG n s Nb Kb vOut p).map (mapAG (ffWireNat n)) =
      parsePairStepMappedG (ffTotalWires n - n) n s (Nb - n) (Kb - n) (vOut - n) (p - n) := by
  have hfl : (parseStepFlags n s p).map (mapAG (ffWireNat n)) =
      parseStepFlagsMapped (ffTotalWires n - n) n s (p - n) := by
    unfold parseStepFlags parseStepFlagsMapped
    simp only [List.map_append]
    rw [mapAG_evenCopyG n p hp s (by omega)]
    congr 1
    · congr 1
      · congr 1
        simp only [List.map_cons, List.map_nil, mapAG,
          ffWireNat_lt_eq n (2 * s) (by omega),
          ffWireNat_lt_eq n (2 * s + 1) (by omega),
          ffWireNat_ge_eq n (p + s) (by omega),
          ffWireNat_ge_eq n (p + s + 1) (by omega)]
        have h1 : p + s - n = p - n + s := by omega
        have h2 : p + s + 1 - n = p - n + s + 1 := by omega
        rw [h1, h2]
      · split
        · simp only [List.map_cons, List.map_nil, mapAG, ffWireNat_ge_eq n (p + s + 2) (by omega)]
          have : p + s + 2 - n = p - n + s + 2 := by omega
          rw [this]
        · next hne =>
          simp only [List.map_cons, List.map_nil, mapAG,
            ffWireNat_lt_eq n (2 * (s - 1) + 1) (by omega),
            ffWireNat_ge_eq n (p + s + 2) (by omega)]
          have : p + s + 2 - n = p - n + s + 2 := by omega
          rw [this]
    · split
      · simp only [List.map_cons, List.map_nil, mapAG, ffWireNat_ge_eq n (p + s + 3) (by omega)]
        have : p + s + 3 - n = p - n + s + 3 := by omega
        rw [this]
      · simp only [List.map_cons, List.map_nil, mapAG,
          ffWireNat_lt_eq n (n - 1) (by omega),
          ffWireNat_ge_eq n (p + s + 3) (by omega)]
        have : p + s + 3 - n = p - n + s + 3 := by omega
        rw [this]
  have hfwd : (parseStepFwd n s p).map (mapAG (ffWireNat n)) =
      parseStepFwdMapped (ffTotalWires n - n) n s (p - n) := by
    unfold parseStepFwd parseStepFwdMapped
    rw [List.map_append, hfl, mapAG_andChainAux n p (p + n + 4) hp (by omega)]
    have : p + n + 4 - n = p - n + n + 4 := by omega
    rw [this]
  have hcp : (parseStepCopy n s Nb Kb vOut p).map (mapAG (ffWireNat n)) =
      parseStepCopyMapped (ffTotalWires n - n) n s (Nb - n) (Kb - n) (vOut - n) (p - n) := by
    unfold parseStepCopy parseStepCopyMapped
    simp only [List.map_append, List.map_cons, List.map_nil, mapAG]
    have hc : n ≤ p + n + 4 + (s + 3) := by omega
    have hceq : p + n + 4 + (s + 3) - n = p - n + n + 4 + (s + 3) := by omega
    rw [ffWireNat_ge_eq n _ hc, ffWireNat_ge_eq n vOut hv,
        mapAG_oddCCopyG n _ Nb hc hNb s (by omega),
        mapAG_ccopyG_in n _ hc (2 * s + 2) Kb (n - (2 * s + 2)) (by omega) hKb, hceq]
  unfold parsePairStepG parsePairStepMappedG
  rw [List.map_append, List.map_append, List.map_reverse, hfwd, hcp]

theorem mapAG_parsePairLoopG (n Nb Kb vOut p : Nat)
    (hNb : n ≤ Nb) (hKb : n ≤ Kb) (hv : n ≤ vOut) (hp : n ≤ p) :
    ∀ m, 2 * m ≤ n →
      (parsePairLoopG n Nb Kb vOut p m).map (mapAG (ffWireNat n)) =
        parsePairLoopMappedG (ffTotalWires n - n) n (Nb - n) (Kb - n) (vOut - n) (p - n) m
  | 0, _ => rfl
  | m + 1, hm => by
    unfold parsePairLoopG parsePairLoopMappedG
    rw [List.map_append, mapAG_parsePairLoopG n Nb Kb vOut p hNb hKb hv hp m (by omega),
        mapAG_parsePairStepG n m Nb Kb vOut p (by omega) hNb hKb hv hp]

theorem mapAG_parsePairG (n Nb Kb vOut p : Nat)
    (hNb : n ≤ Nb) (hKb : n ≤ Kb) (hv : n ≤ vOut) (hp : n ≤ p) :
    (parsePairG n Nb Kb vOut p).map (mapAG (ffWireNat n)) =
      parsePairMappedG (ffTotalWires n - n) n (Nb - n) (Kb - n) (vOut - n) (p - n) :=
  mapAG_parsePairLoopG n Nb Kb vOut p hNb hKb hv hp (n / 2) (by omega)

/-! ## 2c. `shiftUpAG` translation-invariance for Kitaev, RecSplit, ExtractDivisor, BFS, FinalCheck -/

private theorem add_shift_assoc (a b d : Nat) : a + d + b = (a + b) + d := by omega

theorem shiftUpAG_addG (d : Nat) : ∀ a b c s n,
    (addG a b c s n).map (shiftUpAG d) = addG (a + d) (b + d) (c + d) (s + d) n
  | _, _, _, _, 0 => rfl
  | a, b, c, s, n + 1 => by
    simp only [addG, List.map_append, List.map_cons, List.map_nil, shiftUpAG]
    rw [shiftUpAG_addG d (a + 1) (b + 1) (c + 1) (s + 1) n]
    simp only [Nat.add_right_comm]

theorem shiftUpAG_addCleanG (d a b c s o n : Nat) :
    (addCleanG a b c s o n).map (shiftUpAG d) =
      addCleanG (a + d) (b + d) (c + d) (s + d) (o + d) n := by
  unfold addCleanG
  simp only [List.map_append, List.map_reverse, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_addG, shiftUpAG_copyG, Nat.add_right_comm]

theorem shiftUpAG_loadG (d : Nat) : ∀ b V n,
    (loadG b V n).map (shiftUpAG d) = loadG (b + d) V n
  | _, _, 0 => rfl
  | b, V, n + 1 => by
    simp only [loadG, List.map_append]
    rw [shiftUpAG_loadG d (b + 1) (V / 2) n]
    cases natBit V 0 <;> simp [shiftUpAG, Nat.add_right_comm]

theorem shiftUpAG_selG (d z u t r n : Nat) :
    (selG z u t r n).map (shiftUpAG d) = selG (z + d) (u + d) (t + d) (r + d) n := by
  unfold selG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG, shiftUpAG_ccopyG]

theorem shiftUpAG_geqG (d A B n p : Nat) :
    (geqG A B n p).map (shiftUpAG d) = geqG (A + d) (B + d) n (p + d) := by
  unfold geqG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_copyG, shiftUpAG_notG, shiftUpAG_addG, Nat.add_right_comm]

theorem shiftUpAG_divStepG (d Xbit Rb Db w p : Nat) :
    (divStepG Xbit Rb Db w p).map (shiftUpAG d) =
      divStepG (Xbit + d) (Rb + d) (Db + d) w (p + d) := by
  unfold divStepG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_copyG, shiftUpAG_geqG, shiftUpAG_selG, Nat.add_right_comm]

theorem shiftUpAG_divLoopG (d Xb Db Qb w : Nat) : ∀ m Rb p,
    (divLoopG Xb Db Qb w m Rb p).map (shiftUpAG d) =
      divLoopG (Xb + d) (Db + d) (Qb + d) w m (Rb + d) (p + d)
  | 0, _, _ => rfl
  | m + 1, Rb, p => by
    simp only [divLoopG, List.map_append, List.map_cons, List.map_nil, shiftUpAG,
      shiftUpAG_divStepG]
    rw [shiftUpAG_divLoopG d Xb Db Qb w m (p + 4 * (w + 1) + 1) (p + divStepSize w)]
    simp only [Nat.add_right_comm]

theorem divRem_shift (w d : Nat) : ∀ m Rb p,
    divRem w m (Rb + d) (p + d) = divRem w m Rb p + d
  | 0, _, _ => rfl
  | m + 1, _, p => by
    simp only [divRem]
    rw [show p + d + 4 * (w + 1) + 1 = (p + 4 * (w + 1) + 1) + d by omega,
        show p + d + divStepSize w = (p + divStepSize w) + d by omega]
    exact divRem_shift w d m _ _

theorem divR_shift (w m p d : Nat) : divR w m (p + d) = divR w m p + d := by
  unfold divR
  rw [show p + d + (w + 1) + m = (p + (w + 1) + m) + d by omega]
  exact divRem_shift w d m p _

theorem divQ_shift (w p d : Nat) : divQ w (p + d) = divQ w p + d := by
  unfold divQ; omega

theorem shiftUpAG_divG (d Xb Db w m p : Nat) :
    (divG Xb Db w m p).map (shiftUpAG d) = divG (Xb + d) (Db + d) w m (p + d) := by
  unfold divG
  rw [shiftUpAG_divLoopG]
  simp only [Nat.add_right_comm]

theorem shiftUpAG_divCheckFwd (d Nb Kb Gb w p : Nat) :
    (divCheckFwd Nb Kb Gb w p).map (shiftUpAG d) =
      divCheckFwd (Nb + d) (Kb + d) (Gb + d) w (p + d) := by
  unfold divCheckFwd
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_loadG, shiftUpAG_geqG, shiftUpAG_divG, shiftUpAG_isZeroG, shiftUpAG_andChainAux]
  rw [show p + d + dcOffDiv w = (p + dcOffDiv w) + d by omega,
      divR_shift w (w + 1) (p + dcOffDiv w) d]
  simp only [Nat.add_right_comm]

theorem shiftUpAG_divCheckG (d Nb Kb Gb out w p : Nat) :
    (divCheckG Nb Kb Gb out w p).map (shiftUpAG d) =
      divCheckG (Nb + d) (Kb + d) (Gb + d) (out + d) w (p + d) := by
  unfold divCheckG
  simp only [List.map_append, List.map_reverse, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_divCheckFwd, Nat.add_right_comm]

theorem shiftUpAG_modaddG (d P Q Nr n p : Nat) :
    (modaddG P Q Nr n p).map (shiftUpAG d) = modaddG (P + d) (Q + d) (Nr + d) n (p + d) := by
  unfold modaddG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_addG, shiftUpAG_copyG, shiftUpAG_notG, shiftUpAG_selG, Nat.add_right_comm]

theorem shiftUpAG_mulLoopG (d Nr n : Nat) : ∀ Db Ab xb m p,
    (mulLoopG Nr n Db Ab xb m p).map (shiftUpAG d) =
      mulLoopG (Nr + d) n (Db + d) (Ab + d) (xb + d) m (p + d)
  | _, _, _, 0, _ => rfl
  | Db, Ab, xb, m + 1, p => by
    simp only [mulLoopG, List.map_append, shiftUpAG_ccopyG, shiftUpAG_modaddG]
    rw [shiftUpAG_mulLoopG d Nr n _ _ (xb + 1) m (p + stepSize n)]
    simp only [Nat.add_right_comm]

theorem mulRes_shift (n d : Nat) : ∀ Ab m p,
    mulRes n (Ab + d) m (p + d) = mulRes n Ab m p + d
  | _, 0, _ => rfl
  | _, m + 1, p => by
    simp only [mulRes]
    rw [show p + d + n + 5 * n + 2 = (p + n + 5 * n + 2) + d by omega,
        show p + d + stepSize n = (p + stepSize n) + d by omega]
    exact mulRes_shift n d _ m _

theorem shiftUpAG_mulOutG (d Mb xb m Nr n p : Nat) :
    (mulOutG Mb xb m Nr n p).map (shiftUpAG d) =
      mulOutG (Mb + d) (xb + d) m (Nr + d) n (p + d) := by
  unfold mulOutG
  rw [shiftUpAG_mulLoopG]
  simp only [Nat.add_right_comm]

theorem shiftUpAG_invInitG (d Ab Nr w p : Nat) :
    (invInitG Ab Nr w p).map (shiftUpAG d) = invInitG (Ab + d) (Nr + d) w (p + d) := by
  unfold invInitG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_copyG, Nat.add_right_comm]

theorem eD_shift (w p d : Nat) : eD w (p + d) = eD w p + d := by unfold eD; omega
theorem eM_shift (w p d : Nat) : eM w (p + d) = eM w p + d := by unfold eM eD; omega
theorem eS_shift (w p d : Nat) : eS w (p + d) = eS w p + d := by unfold eS eM eD; omega

theorem shiftUpAG_euStepG (d R0b R1b U0b U1b Pw Nr w p : Nat) :
    (euStepG R0b R1b U0b U1b Pw Nr w p).map (shiftUpAG d) =
      euStepG (R0b + d) (R1b + d) (U0b + d) (U1b + d) (Pw + d) (Nr + d) w (p + d) := by
  unfold euStepG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_geqG, shiftUpAG_divG, shiftUpAG_mulLoopG, shiftUpAG_selG,
    eD_shift, eM_shift, eS_shift, divQ_shift, divR_shift, mulRes_shift, Nat.add_right_comm]

theorem shiftUpAG_euLoopG (d Nr w : Nat) : ∀ Ib m p,
    (euLoopG Nr w Ib m p).map (shiftUpAG d) = euLoopG (Nr + d) w (Ib + d) m (p + d)
  | _, 0, _ => rfl
  | Ib, m + 1, p => by
    simp only [euLoopG, List.map_append, shiftUpAG_euStepG]
    rw [shiftUpAG_euLoopG d Nr w (eS w p) m (p + euSize w), eS_shift w p d]
    simp only [Nat.add_right_comm]

theorem euBase_shift (w d : Nat) : ∀ Ib m p,
    euBase w (Ib + d) m (p + d) = euBase w Ib m p + d
  | _, 0, _ => rfl
  | _, m + 1, p => by
    simp only [euBase]
    rw [eS_shift w p d, show p + d + euSize w = (p + euSize w) + d by omega]
    exact euBase_shift w d _ m _

theorem shiftUpAG_gcdFwdG (d Ab Nr w p : Nat) :
    (gcdFwdG Ab Nr w p).map (shiftUpAG d) = gcdFwdG (Ab + d) (Nr + d) w (p + d) := by
  unfold gcdFwdG
  simp only [List.map_append, shiftUpAG_invInitG, shiftUpAG_euLoopG, Nat.add_right_comm]

theorem gcdRes_shift (w p d : Nat) : gcdRes w (p + d) = gcdRes w p + d := by
  unfold gcdRes
  rw [show p + d + invLoopOff w = (p + invLoopOff w) + d by omega]
  exact euBase_shift w d p (invSteps w) (p + invLoopOff w)

theorem shiftUpAG_gcdCleanG (d Ab Nr Tb w p : Nat) :
    (gcdCleanG Ab Nr Tb w p).map (shiftUpAG d) =
      gcdCleanG (Ab + d) (Nr + d) (Tb + d) w (p + d) := by
  unfold gcdCleanG
  simp only [List.map_append, List.map_reverse, shiftUpAG_gcdFwdG, shiftUpAG_copyG, gcdRes_shift]

theorem shiftUpAG_mpStepG (d eBit accB sqB Nb w q : Nat) :
    (mpStepG eBit accB sqB Nb w q).map (shiftUpAG d) =
      mpStepG (eBit + d) (accB + d) (sqB + d) (Nb + d) w (q + d) := by
  unfold mpStepG
  simp only [List.map_append, shiftUpAG_mulOutG, shiftUpAG_selG]
  have hm : mulOutRes (w + 1) (w + 1) (q + d) = mulOutRes (w + 1) (w + 1) q + d := by
    unfold mulOutRes
    rw [show q + d + (w + 1) = (q + (w + 1)) + d by omega]
    exact mulRes_shift (w + 1) d _ (w + 1) _
  rw [hm]
  simp only [mpAccOut, Nat.add_right_comm]

theorem mpAccOut_shift (w q d : Nat) : mpAccOut w (q + d) = mpAccOut w q + d := by
  unfold mpAccOut; omega

theorem mpSqOut_shift (w q d : Nat) : mpSqOut w (q + d) = mpSqOut w q + d := by
  unfold mpSqOut mulOutRes
  rw [show q + d + mulOutSize (w + 1) (w + 1) + (w + 1) =
      (q + mulOutSize (w + 1) (w + 1) + (w + 1)) + d by omega,
      show q + mulOutSize (w + 1) (w + 1) + (w + 1) + d + (w + 1) =
      (q + mulOutSize (w + 1) (w + 1) + (w + 1) + (w + 1)) + d by omega]
  exact mulRes_shift (w + 1) d _ (w + 1) _

theorem shiftUpAG_mpLoopG (d Nb w : Nat) : ∀ Eb m accB sqB q,
    (mpLoopG Eb Nb w m accB sqB q).map (shiftUpAG d) =
      mpLoopG (Eb + d) (Nb + d) w m (accB + d) (sqB + d) (q + d)
  | _, 0, _, _, _ => rfl
  | Eb, m + 1, accB, sqB, q => by
    simp only [mpLoopG, List.map_append, shiftUpAG_mpStepG]
    rw [shiftUpAG_mpLoopG d Nb w (Eb + 1) m (mpAccOut w q) (mpSqOut w q) (q + mpStepSize w),
        mpAccOut_shift, mpSqOut_shift]
    simp only [Nat.add_right_comm]

theorem mpFinalAcc_shift (w d : Nat) : ∀ m accB q,
    mpFinalAcc w m (accB + d) (q + d) = mpFinalAcc w m accB q + d
  | 0, _, _ => rfl
  | m + 1, _, q => by
    simp only [mpFinalAcc]
    rw [mpAccOut_shift, show q + d + mpStepSize w = (q + mpStepSize w) + d by omega]
    exact mpFinalAcc_shift w d m _ _

theorem mpRes_shift (w m p d : Nat) : mpRes w m (p + d) = mpRes w m p + d := by
  unfold mpRes
  rw [show p + d + 2 * (w + 1) = (p + 2 * (w + 1)) + d by omega]
  exact mpFinalAcc_shift w d m p _

theorem shiftUpAG_mpFwdG (d Ab Eb Nb w m p : Nat) :
    (mpFwdG Ab Eb Nb w m p).map (shiftUpAG d) =
      mpFwdG (Ab + d) (Eb + d) (Nb + d) w m (p + d) := by
  unfold mpFwdG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_copyG, shiftUpAG_mpLoopG, Nat.add_right_comm]

theorem shiftUpAG_modPowCleanG (d Ab Eb Nb Tb w m p : Nat) :
    (modPowCleanG Ab Eb Nb Tb w m p).map (shiftUpAG d) =
      modPowCleanG (Ab + d) (Eb + d) (Nb + d) (Tb + d) w m (p + d) := by
  unfold modPowCleanG
  simp only [List.map_append, List.map_reverse, shiftUpAG_mpFwdG, shiftUpAG_copyG, mpRes_shift]

theorem shiftUpAG_dec1FwdG (d Yb w p : Nat) :
    (dec1FwdG Yb w p).map (shiftUpAG d) = dec1FwdG (Yb + d) w (p + d) := by
  unfold dec1FwdG
  simp only [List.map_append, shiftUpAG_isZeroG, shiftUpAG_notG, shiftUpAG_addG, shiftUpAG_selG,
    Nat.add_right_comm]

theorem shiftUpAG_dec1CleanG (d Yb Tb w p : Nat) :
    (dec1CleanG Yb Tb w p).map (shiftUpAG d) = dec1CleanG (Yb + d) (Tb + d) w (p + d) := by
  unfold dec1CleanG
  simp only [List.map_append, List.map_reverse, shiftUpAG_dec1FwdG, shiftUpAG_copyG,
    Nat.add_right_comm]

theorem shiftUpAG_cfDenomFwdG (d Cb Qb w t p : Nat) :
    (cfDenomFwdG Cb Qb w t p).map (shiftUpAG d) = cfDenomFwdG (Cb + d) (Qb + d) w t (p + d) := by
  unfold cfDenomFwdG
  simp only [List.map_append, shiftUpAG_invInitG, shiftUpAG_euLoopG, Nat.add_right_comm]

theorem cfRes_shift (w t p d : Nat) : cfRes w t (p + d) = cfRes w t p + d := by
  unfold cfRes
  rw [show p + d + invLoopOff w = (p + invLoopOff w) + d by omega,
      euBase_shift w d p t (p + invLoopOff w)]
  omega

theorem shiftUpAG_cfDenomCleanG (d Cb Qb Tb w t p : Nat) :
    (cfDenomCleanG Cb Qb Tb w t p).map (shiftUpAG d) =
      cfDenomCleanG (Cb + d) (Qb + d) (Tb + d) w t (p + d) := by
  unfold cfDenomCleanG
  simp only [List.map_append, List.map_reverse, shiftUpAG_cfDenomFwdG, shiftUpAG_copyG, cfRes_shift]

theorem shiftUpAG_or2G (d a b out : Nat) :
    (or2G a b out).map (shiftUpAG d) = or2G (a + d) (b + d) (out + d) := by
  unfold or2G; simp [shiftUpAG]

theorem shiftUpAG_cmStepG (d Ab bBit Rb ovB W p : Nat) :
    (cmStepG Ab bBit Rb ovB W p).map (shiftUpAG d) =
      cmStepG (Ab + d) (bBit + d) (Rb + d) (ovB + d) W (p + d) := by
  unfold cmStepG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_copyG, shiftUpAG_or2G, shiftUpAG_addG, shiftUpAG_selG, Nat.add_right_comm]

theorem shiftUpAG_cmLoopG (d Ab Bb W : Nat) : ∀ k Rb ovB p,
    (cmLoopG Ab Bb W k Rb ovB p).map (shiftUpAG d) =
      cmLoopG (Ab + d) (Bb + d) W k (Rb + d) (ovB + d) (p + d)
  | 0, _, _, _ => rfl
  | k + 1, Rb, ovB, p => by
    simp only [cmLoopG, List.map_append, shiftUpAG_cmStepG]
    rw [shiftUpAG_cmLoopG d Ab Bb W k (p + cmOffR W) (p + cmOffOv2 W) (p + cmStepSize W)]
    simp only [Nat.add_right_comm]

theorem cmFinalR_shift (W d : Nat) : ∀ k Rb p,
    cmFinalR W k (Rb + d) (p + d) = cmFinalR W k Rb p + d
  | 0, _, _ => rfl
  | k + 1, _, p => by
    simp only [cmFinalR]
    rw [show p + d + cmOffR W = (p + cmOffR W) + d by omega,
        show p + d + cmStepSize W = (p + cmStepSize W) + d by omega]
    exact cmFinalR_shift W d k _ _

theorem cmFinalOv_shift (W d : Nat) : ∀ k ovB p,
    cmFinalOv W k (ovB + d) (p + d) = cmFinalOv W k ovB p + d
  | 0, _, _ => rfl
  | k + 1, _, p => by
    simp only [cmFinalOv]
    rw [show p + d + cmOffOv2 W = (p + cmOffOv2 W) + d by omega,
        show p + d + cmStepSize W = (p + cmStepSize W) + d by omega]
    exact cmFinalOv_shift W d k _ _

theorem shiftUpAG_cappedMulCleanG (d Ab Bb outR outOv W p : Nat) :
    (cappedMulCleanG Ab Bb outR outOv W p).map (shiftUpAG d) =
      cappedMulCleanG (Ab + d) (Bb + d) (outR + d) (outOv + d) W (p + d) := by
  unfold cappedMulCleanG
  simp only [List.map_append, List.map_reverse, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_cmLoopG, shiftUpAG_copyG]
  rw [show p + d + W = (p + W) + d by omega,
      show p + d + (W + 1) = (p + (W + 1)) + d by omega,
      cmFinalR_shift W d W p (p + (W + 1)),
      cmFinalOv_shift W d W (p + W) (p + (W + 1))]

theorem shiftUpAG_cpLoopG (d Tb W p pMul : Nat) : ∀ j,
    (cpLoopG Tb W p pMul j).map (shiftUpAG d) = cpLoopG (Tb + d) W (p + d) (pMul + d) j
  | 0 => by simp [cpLoopG, shiftUpAG]
  | j + 1 => by
    simp only [cpLoopG, List.map_append, shiftUpAG_cpLoopG d Tb W p pMul j,
      shiftUpAG_cappedMulCleanG, shiftUpAG_or2G, Nat.add_right_comm]

theorem shiftUpAG_cappedPowLeG (d Tb Nb out W e p : Nat) :
    (cappedPowLeG Tb Nb out W e p).map (shiftUpAG d) =
      cappedPowLeG (Tb + d) (Nb + d) (out + d) W e (p + d) := by
  unfold cappedPowLeG
  simp only [List.map_append, List.map_reverse, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_cpLoopG, shiftUpAG_geqG, Nat.add_right_comm]

theorem shiftUpAG_nrFwdG (d Nb W e p : Nat) : ∀ k,
    (nrFwdG Nb W e p k).map (shiftUpAG d) = nrFwdG (Nb + d) W e (p + d) k
  | 0 => rfl
  | k + 1 => by
    simp only [nrFwdG, List.map_append, List.map_cons, List.map_nil, shiftUpAG,
      shiftUpAG_cappedPowLeG, shiftUpAG_nrFwdG d Nb W e p k, Nat.add_right_comm]

theorem shiftUpAG_nthRootCleanG (d Nb Rb W e p : Nat) :
    (nthRootCleanG Nb Rb W e p).map (shiftUpAG d) =
      nthRootCleanG (Nb + d) (Rb + d) W e (p + d) := by
  unfold nthRootCleanG
  simp only [List.map_append, List.map_reverse, shiftUpAG_nrFwdG, shiftUpAG_copyG]

theorem shiftUpAG_cincG (d : Nat) : ∀ ctrl acc cw p,
    (cincG ctrl acc cw p).map (shiftUpAG d) = cincG (ctrl + d) (acc + d) cw (p + d)
  | _, _, 0, _ => rfl
  | _, _, 1, _ => by simp [cincG, shiftUpAG]
  | ctrl, acc, k + 2, p => by
    simp only [cincG, List.map_append, List.map_cons, List.map_nil, shiftUpAG]
    rw [shiftUpAG_cincG d p (acc + 1) (k + 1) (p + 1)]
    simp only [Nat.add_right_comm]

theorem shiftUpAG_tallyFalseG (d : Nat) : ∀ src dst S cw p,
    (tallyFalseG src dst S cw p).map (shiftUpAG d) =
      tallyFalseG (src + d) (dst + d) S cw (p + d)
  | _, _, 0, _, _ => rfl
  | src, dst, S + 1, cw, p => by
    simp only [tallyFalseG, List.map_append, List.map_cons, List.map_nil, shiftUpAG,
      shiftUpAG_cincG]
    rw [shiftUpAG_tallyFalseG d (src + 1) dst S cw p]
    simp only [Nat.add_right_comm]

theorem shiftUpAG_loadConstG (d x dst : Nat) : ∀ cw,
    (loadConstG x dst cw).map (shiftUpAG d) = loadConstG x (dst + d) cw
  | 0 => rfl
  | k + 1 => by
    simp only [loadConstG, List.map_append, shiftUpAG_loadConstG d x dst k]
    cases natBit x k <;> simp [shiftUpAG, Nat.add_right_comm]

theorem shiftUpAG_geqFlagG (d A B out cw p : Nat) :
    (geqFlagG A B out cw p).map (shiftUpAG d) = geqFlagG (A + d) (B + d) (out + d) cw (p + d) := by
  unfold geqFlagG
  simp only [List.map_append, List.map_reverse, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_geqG, Nat.add_right_comm]

theorem shiftUpAG_mctrl2G (d c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (tgt : Nat) :
    (mctrl2G c0 b0 c1 b1 tgt).map (shiftUpAG d) = mctrl2G (c0 + d) b0 (c1 + d) b1 (tgt + d) := by
  unfold mctrl2G; cases b0 <;> cases b1 <;> simp [shiftUpAG]

theorem shiftUpAG_mctrl3G (d c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (c2 : Nat) (b2 : Bool)
    (tgt p : Nat) :
    (mctrl3G c0 b0 c1 b1 c2 b2 tgt p).map (shiftUpAG d) =
      mctrl3G (c0 + d) b0 (c1 + d) b1 (c2 + d) b2 (tgt + d) (p + d) := by
  unfold mctrl3G; cases b0 <;> cases b1 <;> cases b2 <;> simp [shiftUpAG]

theorem shiftUpAG_mctrl4G (d c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (c2 : Nat) (b2 : Bool)
    (c3 : Nat) (b3 : Bool) (tgt p : Nat) :
    (mctrl4G c0 b0 c1 b1 c2 b2 c3 b3 tgt p).map (shiftUpAG d) =
      mctrl4G (c0 + d) b0 (c1 + d) b1 (c2 + d) b2 (c3 + d) b3 (tgt + d) (p + d) := by
  unfold mctrl4G; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [shiftUpAG, Nat.add_right_comm]

theorem shiftUpAG_levelFlagsFwdG (d osCos osSin S cw p : Nat) :
    (levelFlagsFwdG osCos osSin S cw p).map (shiftUpAG d) =
      levelFlagsFwdG (osCos + d) (osSin + d) S cw (p + d) := by
  unfold levelFlagsFwdG
  simp only [List.map_append, List.map_reverse, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_tallyFalseG, shiftUpAG_loadConstG, shiftUpAG_copyG, shiftUpAG_geqFlagG,
    shiftUpAG_addCleanG, Nat.add_right_comm]

theorem shiftUpAG_baseSectorG (d f0 f1 f2 f3 b0 b1 b2 p : Nat) :
    (baseSectorG f0 f1 f2 f3 b0 b1 b2 p).map (shiftUpAG d) =
      baseSectorG (f0 + d) (f1 + d) (f2 + d) (f3 + d) (b0 + d) (b1 + d) (b2 + d) (p + d) := by
  unfold baseSectorG
  simp only [List.map_append, shiftUpAG_mctrl2G, shiftUpAG_mctrl3G, shiftUpAG_mctrl4G]

theorem shiftUpAG_stepBitG (d t0 t1 t2 f0 f1 f2 f3 f4 tgt p : Nat) :
    (stepBitG t0 t1 t2 f0 f1 f2 f3 f4 tgt p).map (shiftUpAG d) =
      stepBitG (t0 + d) (t1 + d) (t2 + d) (f0 + d) (f1 + d) (f2 + d) (f3 + d) (f4 + d)
        (tgt + d) (p + d) := by
  unfold stepBitG
  simp only [List.map_append, shiftUpAG_mctrl4G]

theorem shiftUpAG_kitaevBaseLevelG (d osBase cBase S L cw p : Nat) :
    (kitaevBaseLevelG osBase cBase S L cw p).map (shiftUpAG d) =
      kitaevBaseLevelG (osBase + d) (cBase + d) S L cw (p + d) := by
  unfold kitaevBaseLevelG
  simp only [List.map_append, List.map_reverse, shiftUpAG_levelFlagsFwdG, shiftUpAG_baseSectorG,
    Nat.add_right_comm]

theorem shiftUpAG_kitaevStepLevelG (d osBase cBase S L cw p m : Nat) :
    (kitaevStepLevelG osBase cBase S L cw p m).map (shiftUpAG d) =
      kitaevStepLevelG (osBase + d) (cBase + d) S L cw (p + d) m := by
  unfold kitaevStepLevelG
  simp only [List.map_append, List.map_reverse, shiftUpAG_levelFlagsFwdG, shiftUpAG_stepBitG,
    Nat.add_right_comm]

theorem shiftUpAG_kitaevDecodeLoopG (d osBase cBase S L cw p : Nat) : ∀ k,
    (kitaevDecodeLoopG osBase cBase S L cw p k).map (shiftUpAG d) =
      kitaevDecodeLoopG (osBase + d) (cBase + d) S L cw (p + d) k
  | 0 => rfl
  | k + 1 => by
    simp only [kitaevDecodeLoopG, List.map_append,
      shiftUpAG_kitaevDecodeLoopG d osBase cBase S L cw p k, shiftUpAG_kitaevStepLevelG]

theorem shiftUpAG_kitaevDecodeG (d osBase cBase S L cw p : Nat) :
    (kitaevDecodeG osBase cBase S L cw p).map (shiftUpAG d) =
      kitaevDecodeG (osBase + d) (cBase + d) S L cw (p + d) := by
  unfold kitaevDecodeG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_kitaevBaseLevelG, shiftUpAG_kitaevDecodeLoopG]

theorem shiftUpAG_clampPairFwdG (d Nb Ab w p : Nat) :
    (clampPairFwdG Nb Ab w p).map (shiftUpAG d) = clampPairFwdG (Nb + d) (Ab + d) w (p + d) := by
  unfold clampPairFwdG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_geqG, shiftUpAG_ccopyG, Nat.add_right_comm]

theorem shiftUpAG_clampPairG (d Nb Ab OutN OutA w p : Nat) :
    (clampPairG Nb Ab OutN OutA w p).map (shiftUpAG d) =
      clampPairG (Nb + d) (Ab + d) (OutN + d) (OutA + d) w (p + d) := by
  unfold clampPairG
  simp only [List.map_append, List.map_reverse, shiftUpAG_clampPairFwdG, shiftUpAG_copyG,
    Nat.add_right_comm]

theorem shiftUpAG_shorHalfGcdCleanG (d Mb Ab Rb Gb w p : Nat) :
    (shorHalfGcdCleanG Mb Ab Rb Gb w p).map (shiftUpAG d) =
      shorHalfGcdCleanG (Mb + d) (Ab + d) (Rb + d) (Gb + d) w (p + d) := by
  unfold shorHalfGcdCleanG
  simp only [List.map_append, shiftUpAG_modPowCleanG, shiftUpAG_dec1CleanG, shiftUpAG_gcdCleanG,
    Nat.add_right_comm]

theorem shiftUpAG_cfCandCleanG (d Mb Ab Cb Qb Gb w t p : Nat) :
    (cfCandCleanG Mb Ab Cb Qb Gb w t p).map (shiftUpAG d) =
      cfCandCleanG (Mb + d) (Ab + d) (Cb + d) (Qb + d) (Gb + d) w t (p + d) := by
  unfold cfCandCleanG
  simp only [List.map_append, shiftUpAG_cfDenomCleanG, shiftUpAG_shorHalfGcdCleanG,
    Nat.add_right_comm]

theorem shiftUpAG_tryCandStepG (d Mb Db Gb takeFlag w p : Nat) :
    (tryCandStepG Mb Db Gb takeFlag w p).map (shiftUpAG d) =
      tryCandStepG (Mb + d) (Db + d) (Gb + d) (takeFlag + d) w (p + d) := by
  unfold tryCandStepG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_divCheckG, shiftUpAG_isZeroG, shiftUpAG_ccopyG, Nat.add_right_comm]

theorem shiftUpAG_divQuotFwdG (d Mb Db w p : Nat) :
    (divQuotFwdG Mb Db w p).map (shiftUpAG d) = divQuotFwdG (Mb + d) (Db + d) w (p + d) := by
  unfold divQuotFwdG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_isZeroG, shiftUpAG_copyG, shiftUpAG_divG, Nat.add_right_comm]

theorem shiftUpAG_divQuotCleanG (d Mb Db OutQ w p : Nat) :
    (divQuotCleanG Mb Db OutQ w p).map (shiftUpAG d) =
      divQuotCleanG (Mb + d) (Db + d) (OutQ + d) w (p + d) := by
  unfold divQuotCleanG
  simp only [List.map_append, List.map_reverse, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_divQuotFwdG, shiftUpAG_ccopyG]
  rw [show p + d + dqOffSub w = (p + dqOffSub w) + d by omega, divQ_shift w (p + dqOffSub w) d]
  simp only [Nat.add_right_comm]

theorem shiftUpAG_scanNthRootsG (d Mb Db Gb flags sub w : Nat) : ∀ m,
    (scanNthRootsG Mb Db Gb flags sub w m).map (shiftUpAG d) =
      scanNthRootsG (Mb + d) (Db + d) (Gb + d) (flags + d) (sub + d) w m
  | 0 => rfl
  | 1 => rfl
  | e + 2 => by
    simp only [scanNthRootsG, List.map_append, List.map_reverse,
      shiftUpAG_scanNthRootsG d Mb Db Gb flags sub w (e + 1),
      shiftUpAG_nthRootCleanG, shiftUpAG_tryCandStepG, Nat.add_right_comm]

theorem shiftUpAG_scanCFCandsG (d Mb Sm Sa Sq Sc Db Gb flags sub w : Nat) : ∀ T,
    (scanCFCandsG Mb Sm Sa Sq Sc Db Gb flags sub w T).map (shiftUpAG d) =
      scanCFCandsG (Mb + d) (Sm + d) (Sa + d) (Sq + d) (Sc + d) (Db + d) (Gb + d)
        (flags + d) (sub + d) w T
  | 0 => rfl
  | t + 1 => by
    simp only [scanCFCandsG, List.map_append,
      shiftUpAG_scanCFCandsG d Mb Sm Sa Sq Sc Db Gb flags sub w t,
      shiftUpAG_cfCandCleanG, shiftUpAG_tryCandStepG, Nat.add_right_comm]

theorem shiftUpAG_findSplitDivisorFwdG (d Mb Ab Qb Cb w T p : Nat) :
    (findSplitDivisorFwdG Mb Ab Qb Cb w T p).map (shiftUpAG d) =
      findSplitDivisorFwdG (Mb + d) (Ab + d) (Qb + d) (Cb + d) w T (p + d) := by
  unfold findSplitDivisorFwdG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_clampPairG, shiftUpAG_tryCandStepG, shiftUpAG_gcdCleanG,
    shiftUpAG_scanNthRootsG, shiftUpAG_scanCFCandsG, Nat.add_right_comm]

theorem shiftUpAG_findSplitDivisorG (d Mb Ab Qb Cb OutD w T p : Nat) :
    (findSplitDivisorG Mb Ab Qb Cb OutD w T p).map (shiftUpAG d) =
      findSplitDivisorG (Mb + d) (Ab + d) (Qb + d) (Cb + d) (OutD + d) w T (p + d) := by
  unfold findSplitDivisorG
  simp only [List.map_append, List.map_reverse, shiftUpAG_findSplitDivisorFwdG,
    shiftUpAG_copyG, Nat.add_right_comm]

theorem shiftUpAG_extractCopyFwdG (d MsBase cOff w' n p : Nat) :
    (extractCopyFwdG MsBase cOff w' n p).map (shiftUpAG d) =
      extractCopyFwdG (MsBase + d) (cOff + d) w' n (p + d) := by
  unfold extractCopyFwdG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_copyG, shiftUpAG_kitaevDecodeG, shiftUpAG_findSplitDivisorG, Nat.add_right_comm]

theorem shiftUpAG_extractCopyMidG (d outD fl n p : Nat) :
    (extractCopyMidG outD fl n p).map (shiftUpAG d) =
      extractCopyMidG (outD + d) (fl + d) n (p + d) := by
  unfold extractCopyMidG
  simp only [List.map_append, List.map_reverse, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_isZeroG, shiftUpAG_ccopyG, Nat.add_right_comm]

theorem shiftUpAG_extractCopyG (d MsBase cOff outD fl w' n p : Nat) :
    (extractCopyG MsBase cOff outD fl w' n p).map (shiftUpAG d) =
      extractCopyG (MsBase + d) (cOff + d) (outD + d) (fl + d) w' n (p + d) := by
  unfold extractCopyG
  simp only [List.map_append, List.map_reverse, shiftUpAG_extractCopyFwdG, shiftUpAG_extractCopyMidG]

theorem shiftUpAG_extractBlockG (d MsBase outD w' n p : Nat) : ∀ bOff rfBase K,
    (extractBlockG MsBase bOff outD rfBase w' n p K).map (shiftUpAG d) =
      extractBlockG (MsBase + d) (bOff + d) (outD + d) (rfBase + d) w' n (p + d) K
  | _, _, 0 => rfl
  | bOff, rfBase, K + 1 => by
    simp only [extractBlockG, List.map_append, shiftUpAG_extractCopyG]
    rw [shiftUpAG_extractBlockG d MsBase outD w' n p (bOff + step1WiresNA w' (sweepL w') (sweepS n)) (rfBase + 1) K]
    simp only [Nat.add_right_comm]

theorem shiftUpAG_extractSweepG (d MsBase outD n p : Nat) : ∀ sOff rfBase ws,
    (extractSweepG MsBase sOff outD rfBase n p ws).map (shiftUpAG d) =
      extractSweepG (MsBase + d) (sOff + d) (outD + d) (rfBase + d) n (p + d) ws
  | _, _, [] => rfl
  | sOff, rfBase, w' :: ws => by
    simp only [extractSweepG, List.map_append, shiftUpAG_extractBlockG]
    rw [shiftUpAG_extractSweepG d MsBase outD n p (sOff + blockWiresR n w') (rfBase + sweepKR n w') ws]
    simp only [Nat.add_right_comm]

theorem shiftUpAG_extractDivisorG (d MsBase qOff outD rfBase n p : Nat) :
    (extractDivisorG MsBase qOff outD rfBase n p).map (shiftUpAG d) =
      extractDivisorG (MsBase + d) (qOff + d) (outD + d) (rfBase + d) n (p + d) :=
  shiftUpAG_extractSweepG d MsBase outD n p qOff rfBase (candWidthsHalf n)

theorem shiftUpAG_rsWriteChildrenG (d nodesBase dReg qReg doSplit ohRow fireBit w : Nat) : ∀ m,
    (rsWriteChildrenG nodesBase dReg qReg doSplit ohRow fireBit w m).map (shiftUpAG d) =
      rsWriteChildrenG (nodesBase + d) (dReg + d) (qReg + d) (doSplit + d) (ohRow + d) (fireBit + d) w m
  | 0 => rfl
  | s + 1 => by
    simp only [rsWriteChildrenG, List.map_append, List.map_cons, List.map_nil, shiftUpAG,
      shiftUpAG_rsWriteChildrenG d nodesBase dReg qReg doSplit ohRow fireBit w s,
      shiftUpAG_ccopyG, Nat.add_right_comm]

theorem shiftUpAG_rsOhStayG (d doSplit ohCur ohNext : Nat) : ∀ m,
    (rsOhStayG doSplit ohCur ohNext m).map (shiftUpAG d) =
      rsOhStayG (doSplit + d) (ohCur + d) (ohNext + d) m
  | 0 => rfl
  | s + 1 => by
    simp only [rsOhStayG, List.map_append, List.map_cons, List.map_nil, shiftUpAG,
      shiftUpAG_rsOhStayG d doSplit ohCur ohNext s, Nat.add_right_comm]

theorem shiftUpAG_rsOhIncG (d doSplit ohCur ohNext : Nat) : ∀ m,
    (rsOhIncG doSplit ohCur ohNext m).map (shiftUpAG d) =
      rsOhIncG (doSplit + d) (ohCur + d) (ohNext + d) m
  | 0 => rfl
  | s + 1 => by
    simp only [rsOhIncG, List.map_append, List.map_cons, List.map_nil, shiftUpAG,
      shiftUpAG_rsOhIncG d doSplit ohCur ohNext s, Nat.add_right_comm]

theorem shiftUpAG_rsOhUpdateG (d doSplit ohCur ohNext w : Nat) :
    (rsOhUpdateG doSplit ohCur ohNext w).map (shiftUpAG d) =
      rsOhUpdateG (doSplit + d) (ohCur + d) (ohNext + d) w := by
  unfold rsOhUpdateG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_rsOhStayG, shiftUpAG_rsOhIncG]

theorem shiftUpAG_bfsStepDivG (d nodesBase dReg qReg zBit fireBit doSplit ohCur ohNext sub w step : Nat) :
    (bfsStepDivG nodesBase dReg qReg zBit fireBit doSplit ohCur ohNext sub w step).map (shiftUpAG d) =
      bfsStepDivG (nodesBase + d) (dReg + d) (qReg + d) (zBit + d) (fireBit + d) (doSplit + d)
        (ohCur + d) (ohNext + d) (sub + d) w step := by
  unfold bfsStepDivG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_divQuotCleanG, shiftUpAG_isZeroG, shiftUpAG_rsWriteChildrenG, shiftUpAG_rsOhUpdateG,
    Nat.add_right_comm]

theorem shiftUpAG_finalCheckLoopG (d Nb Kb nodesBase accBase sub w : Nat) : ∀ m,
    (finalCheckLoopG Nb Kb nodesBase accBase sub w m).map (shiftUpAG d) =
      finalCheckLoopG (Nb + d) (Kb + d) (nodesBase + d) (accBase + d) (sub + d) w m
  | 0 => rfl
  | i + 1 => by
    simp only [finalCheckLoopG, List.map_append,
      shiftUpAG_finalCheckLoopG d Nb Kb nodesBase accBase sub w i,
      shiftUpAG_divCheckG, Nat.add_right_comm]

theorem shiftUpAG_finalCheckG (d Nb Kb validFlag nodesBase accBase finalZero outWire sub w : Nat) :
    (finalCheckG Nb Kb validFlag nodesBase accBase finalZero outWire sub w).map (shiftUpAG d) =
      finalCheckG (Nb + d) (Kb + d) (validFlag + d) (nodesBase + d) (accBase + d)
        (finalZero + d) (outWire + d) (sub + d) w := by
  unfold finalCheckG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftUpAG,
    shiftUpAG_finalCheckLoopG, shiftUpAG_isZeroG]


private theorem runs_seq {k : Nat} {w : List OutSym} {s1 s2 : Stmt k}
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 b1 b2 : Nat} {o1 o2 : List OutSym}
    (h1 : Runs w s1 ρ0 p0 ρ1 p1 b1 o1) (h2 : Runs w s2 ρ1 p1 ρ2 p2 b2 o2) :
    Runs w (.seq s1 s2) ρ0 p0 ρ2 p2 (b1 + b2) (o1 ++ o2) := by
  obtain ⟨c1, hc1, he1⟩ := h1; obtain ⟨c2, hc2, he2⟩ := h2
  exact ⟨c1 + c2, Nat.add_le_add hc1 hc2, Exec.seq he1 he2⟩

private theorem runs_mono {k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ0 ρ1 : Regs k} {p0 p1 b b' : Nat} {o : List OutSym}
    (hle : b ≤ b') (h : Runs w s ρ0 p0 ρ1 p1 b o) :
    Runs w s ρ0 p0 ρ1 p1 b' o := by
  obtain ⟨c, hc, he⟩ := h; exact ⟨c, Nat.le_trans hc hle, he⟩

private theorem runs_inc {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (pos : Nat) :
    Runs w (.inc r) ρ pos (setR ρ r (ρ r + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc r ρ pos⟩

private theorem runs_dec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (pos : Nat) :
    Runs w (.dec r) ρ pos (setR ρ r (ρ r - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec r ρ pos⟩

private theorem runs_ifZ_true {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (t e : Stmt k)
    {ρ ρ' : Regs k} {pos pos' b : Nat} {o : List OutSym}
    (h0 : ρ r = 0) (ht : Runs w t ρ pos ρ' pos' b o) :
    Runs w (.ifZ r t e) ρ pos ρ' pos' (b + 2) o := by
  obtain ⟨c, hc, he⟩ := ht; exact ⟨c + 2, by omega, Exec.ifZT h0 he⟩

private theorem runs_ifZ_false {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (t e : Stmt k)
    {ρ ρ' : Regs k} {pos pos' b : Nat} {o : List OutSym}
    (hne : ρ r ≠ 0) (he' : Runs w e ρ pos ρ' pos' b o) :
    Runs w (.ifZ r t e) ρ pos ρ' pos' (b + 4) o := by
  obtain ⟨c, hc, he⟩ := he'; exact ⟨c + 4, by omega, Exec.ifZF hne he⟩

private theorem runs_whileNZ_zero {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (body : Stmt k)
    (ρ : Regs k) (pos : Nat) (h0 : ρ r = 0) :
    Runs w (.whileNZ r body) ρ pos ρ pos 2 [] := ⟨2, Nat.le_refl _, Exec.whileZ h0⟩

private theorem runs_whileNZ_succ {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (body : Stmt k)
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 b1 b2 : Nat} {o1 o2 : List OutSym}
    (hne : ρ0 r ≠ 0)
    (hb : Runs w body ρ0 p0 ρ1 p1 b1 o1)
    (hrest : Runs w (.whileNZ r body) ρ1 p1 ρ2 p2 b2 o2) :
    Runs w (.whileNZ r body) ρ0 p0 ρ2 p2 (b1 + b2 + 4) (o1 ++ o2) := by
  obtain ⟨c1, hc1, he1⟩ := hb; obtain ⟨c2, hc2, he2⟩ := hrest
  exact ⟨c1 + c2 + 4, by omega, Exec.whileS hne he1 he2⟩

private theorem enc_app {m : Nat} (L1 L2 : List AG) :
    encodeQuantumGates (compile m (L1 ++ L2)) =
      encodeQuantumGates (compile m L1) ++ encodeQuantumGates (compile m L2) := by
  rw [compile_append, encodeQuantumGates_append]

private theorem emitQX_ag {k m : Nat} {w : List OutSym} (rT y q b t : Fin (k + 1))
    (hTy : rT ≠ y) (hTt : rT ≠ t) (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b)
    (ρ : Regs k) (pos : Nat) (hy : ρ y = 0) (hq : ρ q = 0) (hb : ρ b = 0) (ht : ρ t = 0)
    (hlt : ρ rT < m) :
    Runs w (emitQX rT y q b t) ρ pos ρ pos (96 * ρ rT + 10)
      (encodeQuantumGates (compile m [AG.x (ρ rT)])) := by
  have h := emitQX_spec (m := m) (w := w) rT y q b t hTy hTt hyq hyb hyt hqb ρ pos hy hq hb ht ⟨ρ rT, hlt⟩ rfl
  have hout : encodeQuantumGate (QGate.x ⟨ρ rT, hlt⟩) = encodeQuantumGates (compile m [AG.x (ρ rT)]) := by
    simp only [compile, List.flatMap_cons, List.flatMap_nil, AG.toQ, hlt, ↓reduceDIte, List.append_nil,
      encodeQuantumGates]
  rwa [hout] at h

private theorem emitQCNOT_ag {k m : Nat} {w : List OutSym} (rC rT y q b t : Fin (k + 1))
    (hCy : rC ≠ y) (hCt : rC ≠ t) (hTy : rT ≠ y) (hTt : rT ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b)
    (ρ : Regs k) (pos : Nat) (hy : ρ y = 0) (hq : ρ q = 0) (hb : ρ b = 0) (ht : ρ t = 0)
    (hC : ρ rC < m) (hT : ρ rT < m) (hne : ρ rC ≠ ρ rT) :
    Runs w (emitQCNOT rC rT y q b t) ρ pos ρ pos (96 * ρ rC + 96 * ρ rT + 19)
      (encodeQuantumGates (compile m [AG.cx (ρ rC) (ρ rT)])) := by
  have hne' : (⟨ρ rC, hC⟩ : Fin m) ≠ ⟨ρ rT, hT⟩ := fun heq => hne (congrArg Fin.val heq)
  have h := emitQCNOT_spec (m := m) (w := w) rC rT y q b t hCy hCt hTy hTt hyq hyb hyt hqb
    ρ pos hy hq hb ht ⟨ρ rC, hC⟩ ⟨ρ rT, hT⟩ hne' rfl rfl
  have hout : encodeQuantumGate (QGate.cnot ⟨ρ rC, hC⟩ ⟨ρ rT, hT⟩ hne') =
      encodeQuantumGates (compile m [AG.cx (ρ rC) (ρ rT)]) := by
    simp only [compile, List.flatMap_cons, List.flatMap_nil, AG.toQ, List.append_nil]
    rw [dite_eq_left ⟨hC, hT, hne⟩]
    simp [encodeQuantumGates]
  rwa [hout] at h

private theorem emitQToffoli_ag {k m : Nat} {w : List OutSym} (rC1 rC2 rT y q b t : Fin (k + 1))
    (h1y : rC1 ≠ y) (h1t : rC1 ≠ t) (h2y : rC2 ≠ y) (h2t : rC2 ≠ t)
    (hTy : rT ≠ y) (hTt : rT ≠ t) (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b)
    (ρ : Regs k) (pos : Nat) (hy : ρ y = 0) (hq : ρ q = 0) (hb : ρ b = 0) (ht : ρ t = 0)
    (h1 : ρ rC1 < m) (h2 : ρ rC2 < m) (hT : ρ rT < m) (hn1 : ρ rC1 ≠ ρ rT) (hn2 : ρ rC2 ≠ ρ rT) :
    Runs w (emitQToffoli rC1 rC2 rT y q b t) ρ pos ρ pos (96 * ρ rC1 + 96 * ρ rC2 + 96 * ρ rT + 28)
      (encodeQuantumGates (compile m [AG.ccx (ρ rC1) (ρ rC2) (ρ rT)])) := by
  have hn1' : (⟨ρ rC1, h1⟩ : Fin m) ≠ ⟨ρ rT, hT⟩ := fun heq => hn1 (congrArg Fin.val heq)
  have hn2' : (⟨ρ rC2, h2⟩ : Fin m) ≠ ⟨ρ rT, hT⟩ := fun heq => hn2 (congrArg Fin.val heq)
  have h := emitQToffoli_spec (m := m) (w := w) rC1 rC2 rT y q b t h1y h1t h2y h2t hTy hTt hyq hyb hyt hqb
    ρ pos hy hq hb ht ⟨ρ rC1, h1⟩ ⟨ρ rC2, h2⟩ ⟨ρ rT, hT⟩ hn1' hn2' rfl rfl rfl
  have hout : encodeQuantumGate (QGate.toffoli ⟨ρ rC1, h1⟩ ⟨ρ rC2, h2⟩ ⟨ρ rT, hT⟩ hn1' hn2') =
      encodeQuantumGates (compile m [AG.ccx (ρ rC1) (ρ rC2) (ρ rT)]) := by
    simp only [compile, List.flatMap_cons, List.flatMap_nil, AG.toQ, List.append_nil]
    rw [dite_eq_left ⟨h1, h2, hT, hn1, hn2⟩]
    simp [encodeQuantumGates]
  rwa [hout] at h

/-! ## 3. `emitParsePairMapped20` on `Stmt 20` -/

private theorem stride2CX_snoc_local : ∀ (cnt s0 d0 : Nat),
    stride2CX s0 d0 (cnt + 1) = stride2CX s0 d0 cnt ++ [.cx (s0 + 2 * cnt) (d0 + cnt)]
  | 0, s0, d0 => by simp [stride2CX]
  | cnt + 1, s0, d0 => by
    change [.cx s0 d0] ++ stride2CX (s0 + 2) (d0 + 1) (cnt + 1) = _
    rw [stride2CX_snoc_local cnt (s0 + 2) (d0 + 1)]
    simp [stride2CX, show s0 + 2 + 2 * cnt = s0 + 2 * (cnt + 1) by omega,
      show d0 + 1 + cnt = d0 + (cnt + 1) by omega]

private theorem stride2CCX_snoc_local (ctrl : Nat) : ∀ (cnt s0 d0 : Nat),
    stride2CCX ctrl s0 d0 (cnt + 1) = stride2CCX ctrl s0 d0 cnt ++ [.ccx ctrl (s0 + 2 * cnt) (d0 + cnt)]
  | 0, s0, d0 => by simp [stride2CCX]
  | cnt + 1, s0, d0 => by
    change [.ccx ctrl s0 d0] ++ stride2CCX ctrl (s0 + 2) (d0 + 1) (cnt + 1) = _
    rw [stride2CCX_snoc_local ctrl cnt (s0 + 2) (d0 + 1)]
    simp [stride2CCX, show s0 + 2 + 2 * cnt = s0 + 2 * (cnt + 1) by omega,
      show d0 + 1 + cnt = d0 + (cnt + 1) by omega]

theorem evenCopyMappedG_eq_stride2CX (inOff pFl : Nat) : ∀ s,
    evenCopyMappedG inOff s pFl = stride2CX inOff pFl s
  | 0 => rfl
  | s + 1 => by
    change evenCopyMappedG inOff s pFl ++ [.cx (inOff + 2 * s) (pFl + s)] = _
    rw [evenCopyMappedG_eq_stride2CX inOff pFl s, stride2CX_snoc_local s inOff pFl]

theorem evenCopyMappedG_reverse_eq (inOff pFl : Nat) : ∀ s,
    (evenCopyMappedG inOff s pFl).reverse = stride2CXRev inOff pFl s
  | 0 => rfl
  | s + 1 => by
    change (evenCopyMappedG inOff s pFl ++ [AG.cx (inOff + 2 * s) (pFl + s)]).reverse = _
    rw [List.reverse_append, List.reverse_singleton, evenCopyMappedG_reverse_eq inOff pFl s]
    rfl

theorem oddCCopyMappedG_eq_stride2CCX (inOff ctrl Nb : Nat) : ∀ s,
    oddCCopyMappedG inOff ctrl Nb s = stride2CCX ctrl (inOff + 1) Nb s
  | 0 => rfl
  | s + 1 => by
    change oddCCopyMappedG inOff ctrl Nb s ++ [.ccx ctrl (inOff + 2 * s + 1) (Nb + s)] = _
    rw [oddCCopyMappedG_eq_stride2CCX inOff ctrl Nb s, stride2CCX_snoc_local ctrl s (inOff + 1) Nb]
    simp [show inOff + 1 + 2 * s = inOff + 2 * s + 1 by omega]

/-- Subtract `rSub` from `rDst`, zeroing `rSub`: `rDst := rDst - rSub`, `rSub := 0`. -/
def subReg {k : Nat} (rDst rSub : Fin (k + 1)) : Stmt k :=
  .whileNZ rSub (.seq (.dec rDst) (.dec rSub))

theorem subReg_spec {k : Nat} {w : List OutSym} (rDst rSub : Fin (k + 1)) (hne : rDst ≠ rSub) :
    ∀ (b a : Nat) (ρ : Regs k) (pos : Nat),
      ρ rDst = a → ρ rSub = b →
      Runs w (subReg rDst rSub) ρ pos (setR (setR ρ rDst (a - b)) rSub 0) pos (8 * b + 2) []
  | 0, a, ρ, pos, ha, hb => by
    have hEq : setR (setR ρ rDst (a - 0)) rSub 0 = ρ := by
      funext i
      by_cases h1 : i = rSub
      · subst h1; simp [setR_same, hb]
      · rw [setR_other _ _ h1]
        by_cases h2 : i = rDst
        · subst h2; simp [setR_same, ha]
        · rw [setR_other _ _ h2]
    rw [hEq]; exact runs_mono (by omega) (runs_whileNZ_zero rSub _ ρ pos hb)
  | b + 1, a, ρ, pos, ha, hb => by
    have s1 := runs_dec (w := w) rDst ρ pos
    have s2 := runs_dec (w := w) rSub (setR ρ rDst (ρ rDst - 1)) pos
    have hb1 : setR (setR ρ rDst (ρ rDst - 1)) rSub (setR ρ rDst (ρ rDst - 1) rSub - 1) rSub = b := by
      rw [setR_same, setR_other _ _ hne.symm, hb]; omega
    have ha1 : setR (setR ρ rDst (ρ rDst - 1)) rSub (setR ρ rDst (ρ rDst - 1) rSub - 1) rDst = a - 1 := by
      rw [setR_other _ _ hne, setR_same, ha]
    have s3 := subReg_spec (w := w) rDst rSub hne b (a - 1) _ pos ha1 hb1
    have hstep := runs_whileNZ_succ rSub _ (by omega) (runs_seq s1 s2) s3
    simp only [List.nil_append] at hstep
    have hEq : setR (setR (setR (setR ρ rDst (ρ rDst - 1)) rSub (setR ρ rDst (ρ rDst - 1) rSub - 1))
        rDst (a - 1 - b)) rSub 0 = setR (setR ρ rDst (a - (b + 1))) rSub 0 := by
      funext i
      by_cases h1 : i = rSub
      · subst h1; simp [setR_same]
      · rw [setR_other _ _ h1, setR_other _ _ h1]
        by_cases h2 : i = rDst
        · subst h2; simp [setR_same]; omega
        · rw [setR_other _ _ h2, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h2]
    rw [hEq] at hstep
    exact runs_mono (by omega) hstep

/-- Scratch registers `0..11` are zero on `Stmt 20`. -/
def ZeroLt20 (ρ : Regs 20) : Prop := ∀ i : Fin 21, i.val < 12 → ρ i = 0

private theorem setR21_ne {i j : Fin 21} (h : i.val ≠ j.val) (ρ : Regs 20) (v : Nat) :
    setR ρ i v j = ρ j := setR_other ρ v (fun heq => h (congrArg Fin.val heq.symm))

private theorem andChain_enc_fwd {m : Nat} (A p k : Nat) :
    encodeQuantumGates (compile m (andChainAux A p (k + 1))) =
      encodeQuantumGates (compile m [.cx A p]) ++
      encodeQuantumGates (compile m (andChainTail A p 0 k)) := by
  rw [← enc_app, andChainAux_eq_cx_append_tail]

private theorem andChain_enc_rev {m : Nat} (A p k : Nat) :
    encodeQuantumGates (compile m (andChainAux A p (k + 1)).reverse) =
      encodeQuantumGates (compile m (andChainTailRev A p 0 k)) ++
      encodeQuantumGates (compile m [.cx A p]) := by
  rw [← enc_app, andChainAux_reverse_eq]

/-- Emit `evenCopyMappedG inOff s p` (forward) or its reverse, preserving all registers `0..20`.
    Args in `12=s, 14=inOff, 19=p`; scratch `0..11`. -/
def emitPpmEven20 (rev : Bool) : Stmt 20 :=
  if rev then
    .seq (addCopies 12 0 7 1)
    (.seq (addCopies 14 1 7 1)
    (.seq (addCopies 12 1 7 2)
    (.seq (addCopies 19 2 7 1)
    (.seq (addCopies 12 2 7 1)
    (.seq (emitStride2CXRev 0 1 2 8 9 10 11)
    (.seq (zeroReg 1) (zeroReg 2)))))))
  else
    .seq (addCopies 12 0 7 1)
    (.seq (addCopies 14 1 7 1)
    (.seq (addCopies 19 2 7 1)
    (.seq (emitStride2CX 0 1 2 8 9 10 11)
    (.seq (zeroReg 1) (zeroReg 2)))))

theorem emitPpmEven20_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (hSm : ρ 14 + 2 * ρ 12 ≤ m) (hDm : ρ 19 + ρ 12 ≤ m)
    (hDisj : ρ 19 + ρ 12 ≤ ρ 14 ∨ ρ 14 + 2 * ρ 12 ≤ ρ 19) :
    Runs w (emitPpmEven20 rev) ρ pos ρ pos (ρ 12 * (192 * m + 40) + 160 * m + 120)
      (encodeQuantumGates (compile m
        (if rev then (evenCopyMappedG (ρ 14) (ρ 12) (ρ 19)).reverse
         else evenCopyMappedG (ρ 14) (ρ 12) (ρ 19)))) := by
  have h12m : ρ 12 ≤ m := by omega
  have h14m : ρ 14 ≤ m := by omega
  have h19m : ρ 19 ≤ m := by omega
  have hDisjI : ∀ i < ρ 12, ρ 14 + 2 * i ≠ ρ 19 + i := fun i hi => by rcases hDisj with h | h <;> omega
  cases rev with
  | false =>
    dsimp only [emitPpmEven20, Bool.false_eq_true, ↓reduceIte]
    have s1 := addCopies_spec (w := w) (k := 20) 12 0 7 (by decide) (by decide) (by decide) 1 ρ pos (hz 7 (by decide))
    obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 0 (ρ 0 + 1 * ρ 12) := ⟨_, rfl⟩; rw [← hρ1] at s1
    have h1_7 : ρ1 7 = 0 := by rw [hρ1, setR21_ne (by decide), hz 7 (by decide)]
    have s2 := addCopies_spec (w := w) (k := 20) 14 1 7 (by decide) (by decide) (by decide) 1 ρ1 pos h1_7
    obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 1 (ρ1 1 + 1 * ρ1 14) := ⟨_, rfl⟩; rw [← hρ2] at s2
    have h2_7 : ρ2 7 = 0 := by rw [hρ2, setR21_ne (by decide), h1_7]
    have s3 := addCopies_spec (w := w) (k := 20) 19 2 7 (by decide) (by decide) (by decide) 1 ρ2 pos h2_7
    obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 2 (ρ2 2 + 1 * ρ2 19) := ⟨_, rfl⟩; rw [← hρ3] at s3
    have h3_0 : ρ3 0 = ρ 12 := by rw [hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR_same, hz 0 (by decide)]; omega
    have h3_1 : ρ3 1 = ρ 14 := by rw [hρ3, setR21_ne (by decide), hρ2, setR_same, hρ1, setR21_ne (by decide), setR21_ne (by decide), hz 1 (by decide)]; omega
    have h3_2 : ρ3 2 = ρ 19 := by rw [hρ3, setR_same, hρ2, setR21_ne (by decide), setR21_ne (by decide), hρ1, setR21_ne (by decide), setR21_ne (by decide), hz 2 (by decide)]; omega
    have h3_z : ∀ j : Fin 21, 8 ≤ j.val → j.val < 12 → ρ3 j = 0 := fun j hj1 hj2 => by
      rw [hρ3, setR21_ne (by omega), hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega)]; exact hz j hj2
    have s4 := emitStride2CX_spec (m := m) (w := w) (k := 20) 0 1 2 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (ρ 12) (ρ 14) (ρ 19) hSm hDm hDisjI ρ3 pos h3_0 h3_1 h3_2
      (h3_z 8 (by decide) (by decide)) (h3_z 9 (by decide) (by decide))
      (h3_z 10 (by decide) (by decide)) (h3_z 11 (by decide) (by decide))
    obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR (setR (setR ρ3 1 (ρ 14 + 2 * ρ 12)) 2 (ρ 19 + ρ 12)) 0 0 := ⟨_, rfl⟩; rw [← hρ4] at s4
    have s5 := zeroReg_spec (w := w) 1 (ρ 14 + 2 * ρ 12) ρ4 pos (by rw [hρ4, setR21_ne (by decide), setR21_ne (by decide), setR_same])
    obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 1 0 := ⟨_, rfl⟩; rw [← hρ5] at s5
    have s6 := zeroReg_spec (w := w) 2 (ρ 19 + ρ 12) ρ5 pos (by rw [hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide), setR_same])
    have hEq : setR ρ5 2 0 = ρ := by
      funext i
      by_cases hi2 : i.val = 2
      · have : i = 2 := Fin.ext hi2; subst this; rw [setR_same, hz 2 (by decide)]
      · by_cases hi1 : i.val = 1
        · have : i = 1 := Fin.ext hi1; subst this; rw [setR21_ne (by decide), hρ5, setR_same, hz 1 (by decide)]
        · by_cases hi0 : i.val = 0
          · have : i = 0 := Fin.ext hi0; subst this; rw [setR21_ne (by decide), hρ5, setR21_ne (by decide), hρ4, setR_same, hz 0 (by decide)]
          · rw [setR21_ne (by omega), hρ5, setR21_ne (by omega), hρ4, setR21_ne (by omega), setR21_ne (by omega),
                setR21_ne (by omega), hρ3, setR21_ne (by omega), hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega)]
    rw [hEq] at s6
    have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
    simp only [List.nil_append, List.append_nil, ← evenCopyMappedG_eq_stride2CX] at hseq
    refine runs_mono ?_ hseq
    have hmul : ρ 12 * (96 * (ρ 14 + 2 * ρ 12) + 96 * (ρ 19 + ρ 12) + 40) ≤ ρ 12 * (192 * m + 40) :=
      Nat.mul_le_mul_left _ (by omega)
    have h14' : ρ1 14 = ρ 14 := by rw [hρ1, setR21_ne (by decide)]
    have h19' : ρ2 19 = ρ 19 := by rw [hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]
    rw [h14', h19']; omega
  | true =>
    dsimp only [emitPpmEven20, ↓reduceIte]
    have s1 := addCopies_spec (w := w) (k := 20) 12 0 7 (by decide) (by decide) (by decide) 1 ρ pos (hz 7 (by decide))
    obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 0 (ρ 0 + 1 * ρ 12) := ⟨_, rfl⟩; rw [← hρ1] at s1
    have h1_7 : ρ1 7 = 0 := by rw [hρ1, setR21_ne (by decide), hz 7 (by decide)]
    have s2 := addCopies_spec (w := w) (k := 20) 14 1 7 (by decide) (by decide) (by decide) 1 ρ1 pos h1_7
    obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 1 (ρ1 1 + 1 * ρ1 14) := ⟨_, rfl⟩; rw [← hρ2] at s2
    have h2_7 : ρ2 7 = 0 := by rw [hρ2, setR21_ne (by decide), h1_7]
    have s3 := addCopies_spec (w := w) (k := 20) 12 1 7 (by decide) (by decide) (by decide) 2 ρ2 pos h2_7
    obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 1 (ρ2 1 + 2 * ρ2 12) := ⟨_, rfl⟩; rw [← hρ3] at s3
    have h3_7 : ρ3 7 = 0 := by rw [hρ3, setR21_ne (by decide), h2_7]
    have s4 := addCopies_spec (w := w) (k := 20) 19 2 7 (by decide) (by decide) (by decide) 1 ρ3 pos h3_7
    obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 2 (ρ3 2 + 1 * ρ3 19) := ⟨_, rfl⟩; rw [← hρ4] at s4
    have h4_7 : ρ4 7 = 0 := by rw [hρ4, setR21_ne (by decide), h3_7]
    have s5 := addCopies_spec (w := w) (k := 20) 12 2 7 (by decide) (by decide) (by decide) 1 ρ4 pos h4_7
    obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 2 (ρ4 2 + 1 * ρ4 12) := ⟨_, rfl⟩; rw [← hρ5] at s5
    have h5_0 : ρ5 0 = ρ 12 := by
      rw [hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide), hρ3, setR21_ne (by decide),
          hρ2, setR21_ne (by decide), hρ1, setR_same, hz 0 (by decide)]; omega
    have h5_1 : ρ5 1 = ρ 14 + 2 * ρ 12 := by
      rw [hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide), hρ3, setR_same,
          hρ2, setR_same, setR21_ne (by decide), hρ1, setR21_ne (by decide), setR21_ne (by decide),
          setR21_ne (by decide), hz 1 (by decide)]; omega
    have h5_2 : ρ5 2 = ρ 19 + ρ 12 := by
      rw [hρ5, setR_same, hρ4, setR_same, setR21_ne (by decide), hρ3, setR21_ne (by decide),
          setR21_ne (by decide), setR21_ne (by decide), hρ2, setR21_ne (by decide),
          setR21_ne (by decide), setR21_ne (by decide), hρ1, setR21_ne (by decide),
          setR21_ne (by decide), setR21_ne (by decide), hz 2 (by decide)]; omega
    have h5_z : ∀ j : Fin 21, 8 ≤ j.val → j.val < 12 → ρ5 j = 0 := fun j hj1 hj2 => by
      rw [hρ5, setR21_ne (by omega), hρ4, setR21_ne (by omega), hρ3, setR21_ne (by omega),
          hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega)]; exact hz j hj2
    have s6 := emitStride2CXRev_spec (m := m) (w := w) (k := 20) 0 1 2 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (ρ 12) (ρ 14) (ρ 19) hSm hDm hDisjI ρ5 pos h5_0 h5_1 h5_2
      (h5_z 8 (by decide) (by decide)) (h5_z 9 (by decide) (by decide))
      (h5_z 10 (by decide) (by decide)) (h5_z 11 (by decide) (by decide))
    obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR (setR (setR ρ5 1 (ρ 14)) 2 (ρ 19)) 0 0 := ⟨_, rfl⟩; rw [← hρ6] at s6
    have s7 := zeroReg_spec (w := w) 1 (ρ 14) ρ6 pos (by rw [hρ6, setR21_ne (by decide), setR21_ne (by decide), setR_same])
    obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 1 0 := ⟨_, rfl⟩; rw [← hρ7] at s7
    have s8 := zeroReg_spec (w := w) 2 (ρ 19) ρ7 pos (by rw [hρ7, setR21_ne (by decide), hρ6, setR21_ne (by decide), setR_same])
    have hEq : setR ρ7 2 0 = ρ := by
      funext i
      by_cases hi2 : i.val = 2
      · have : i = 2 := Fin.ext hi2; subst this; rw [setR_same, hz 2 (by decide)]
      · by_cases hi1 : i.val = 1
        · have : i = 1 := Fin.ext hi1; subst this; rw [setR21_ne (by decide), hρ7, setR_same, hz 1 (by decide)]
        · by_cases hi0 : i.val = 0
          · have : i = 0 := Fin.ext hi0; subst this; rw [setR21_ne (by decide), hρ7, setR21_ne (by decide), hρ6, setR_same, hz 0 (by decide)]
          · rw [setR21_ne (by omega), hρ7, setR21_ne (by omega), hρ6, setR21_ne (by omega), setR21_ne (by omega),
                setR21_ne (by omega), hρ5, setR21_ne (by omega), hρ4, setR21_ne (by omega),
                hρ3, setR21_ne (by omega), hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega)]
    rw [hEq] at s8
    have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
    simp only [List.nil_append, List.append_nil, ← evenCopyMappedG_reverse_eq] at hseq
    refine runs_mono ?_ hseq
    have hmul : ρ 12 * (96 * (ρ 14 + 2 * ρ 12) + 96 * (ρ 19 + ρ 12) + 40) ≤ ρ 12 * (192 * m + 40) :=
      Nat.mul_le_mul_left _ (by omega)
    have h14' : ρ1 14 = ρ 14 := by rw [hρ1, setR21_ne (by decide)]
    have h12_2 : ρ2 12 = ρ 12 := by rw [hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]
    have h19' : ρ3 19 = ρ 19 := by rw [hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]
    have h12_4 : ρ4 12 = ρ 12 := by rw [hρ4, setR21_ne (by decide), hρ3, setR21_ne (by decide), h12_2]
    rw [h14', h12_2, h19', h12_4]; omega

/-- Emit `[.cx (inOff + 2*s) (p + s), .x (p + s), .cx (inOff + (2*s+1)) (p + s + 1), .x (p + s + 1)]`
    (or its reverse). Args in `12=s, 14=inOff, 19=p`; scratch `0..11`. -/
def emitPpmPair20 (rev : Bool) : Stmt 20 :=
  .seq (addCopies 14 0 7 1)
  (.seq (addCopies 12 0 7 2)
  (.seq (addCopies 19 1 7 1)
  (.seq (addCopies 12 1 7 1)
  (.seq
    (if rev then
      .seq (.inc 0)
      (.seq (.inc 1)
      (.seq (emitQX 1 8 9 10 11)
      (.seq (emitQCNOT 0 1 8 9 10 11)
      (.seq (.dec 0)
      (.seq (.dec 1)
      (.seq (emitQX 1 8 9 10 11)
            (emitQCNOT 0 1 8 9 10 11)))))))
    else
      .seq (emitQCNOT 0 1 8 9 10 11)
      (.seq (emitQX 1 8 9 10 11)
      (.seq (.inc 0)
      (.seq (.inc 1)
      (.seq (emitQCNOT 0 1 8 9 10 11)
            (emitQX 1 8 9 10 11))))))
  (.seq (zeroReg 0) (zeroReg 1))))))

theorem emitPpmPair20_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (hSm : ρ 14 + 2 * ρ 12 + 1 < m) (hDm : ρ 19 + ρ 12 + 1 < m)
    (_hne0 : ρ 14 + 2 * ρ 12 ≠ ρ 19 + ρ 12)
    (hne1 : ρ 14 + (2 * ρ 12 + 1) ≠ ρ 19 + ρ 12 + 1) :
    Runs w (emitPpmPair20 rev) ρ pos ρ pos (800 * m + 300)
      (encodeQuantumGates (compile m
        (let L := [AG.cx (ρ 14 + 2 * ρ 12) (ρ 19 + ρ 12), AG.x (ρ 19 + ρ 12),
                   AG.cx (ρ 14 + (2 * ρ 12 + 1)) (ρ 19 + ρ 12 + 1), AG.x (ρ 19 + ρ 12 + 1)]
         if rev then L.reverse else L))) := by
  have h12m : ρ 12 ≤ m := by omega
  have h14m : ρ 14 ≤ m := by omega
  have h19m : ρ 19 ≤ m := by omega
  have s1 := addCopies_spec (w := w) (k := 20) 14 0 7 (by decide) (by decide) (by decide) 1 ρ pos (hz 7 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 0 (ρ 0 + 1 * ρ 14) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_7 : ρ1 7 = 0 := by rw [hρ1, setR21_ne (by decide), hz 7 (by decide)]
  have s2 := addCopies_spec (w := w) (k := 20) 12 0 7 (by decide) (by decide) (by decide) 2 ρ1 pos h1_7
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 0 (ρ1 0 + 2 * ρ1 12) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_7 : ρ2 7 = 0 := by rw [hρ2, setR21_ne (by decide), h1_7]
  have s3 := addCopies_spec (w := w) (k := 20) 19 1 7 (by decide) (by decide) (by decide) 1 ρ2 pos h2_7
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 1 (ρ2 1 + 1 * ρ2 19) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_7 : ρ3 7 = 0 := by rw [hρ3, setR21_ne (by decide), h2_7]
  have s4 := addCopies_spec (w := w) (k := 20) 12 1 7 (by decide) (by decide) (by decide) 1 ρ3 pos h3_7
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 1 (ρ3 1 + 1 * ρ3 12) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_0 : ρ4 0 = ρ 14 + 2 * ρ 12 := by
    rw [hρ4, setR21_ne (by decide), hρ3, setR21_ne (by decide), hρ2, setR_same,
        hρ1, setR_same, setR21_ne (by decide), hz 0 (by decide)]; omega
  have h4_1 : ρ4 1 = ρ 19 + ρ 12 := by
    rw [hρ4, setR_same, hρ3, setR_same, setR21_ne (by decide), hρ2, setR21_ne (by decide),
        setR21_ne (by decide), setR21_ne (by decide), hρ1, setR21_ne (by decide),
        setR21_ne (by decide), setR21_ne (by decide), hz 1 (by decide)]; omega
  have h4_z : ∀ j : Fin 21, 8 ≤ j.val → j.val < 12 → ρ4 j = 0 := fun j hj1 hj2 => by
    rw [hρ4, setR21_ne (by omega), hρ3, setR21_ne (by omega), hρ2, setR21_ne (by omega),
        hρ1, setR21_ne (by omega)]; exact hz j hj2
  have h12_1 : ρ1 12 = ρ 12 := by rw [hρ1, setR21_ne (by decide)]
  have h19_2 : ρ2 19 = ρ 19 := by rw [hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]
  have h12_3 : ρ3 12 = ρ 12 := by rw [hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), h12_1]
  cases rev with
  | false =>
    dsimp only [emitPpmPair20, Bool.false_eq_true, ↓reduceIte]
    have g1 := emitQCNOT_ag (m := m) (w := w) (k := 20) 0 1 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ4 pos (h4_z 8 (by decide) (by decide)) (h4_z 9 (by decide) (by decide))
      (h4_z 10 (by decide) (by decide)) (h4_z 11 (by decide) (by decide))
      (by omega) (by omega) (by omega)
    have g2 := emitQX_ag (m := m) (w := w) (k := 20) 1 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ4 pos (h4_z 8 (by decide) (by decide)) (h4_z 9 (by decide) (by decide))
      (h4_z 10 (by decide) (by decide)) (h4_z 11 (by decide) (by decide)) (by omega)
    have g3 := runs_inc (w := w) 0 ρ4 pos
    have g4 := runs_inc (w := w) 1 (setR ρ4 0 (ρ4 0 + 1)) pos
    set ρ5 := setR (setR ρ4 0 (ρ4 0 + 1)) 1 (setR ρ4 0 (ρ4 0 + 1) 1 + 1)
    have h5_0 : ρ5 0 = ρ 14 + (2 * ρ 12 + 1) := by dsimp [ρ5]; rw [setR21_ne (by decide), setR_same, h4_0]; omega
    have h5_1 : ρ5 1 = ρ 19 + ρ 12 + 1 := by dsimp [ρ5]; rw [setR_same, setR21_ne (by decide), h4_1]
    have h5_z : ∀ j : Fin 21, 8 ≤ j.val → j.val < 12 → ρ5 j = 0 := fun j hj1 hj2 => by
      dsimp [ρ5]; rw [setR21_ne (by omega), setR21_ne (by omega)]; exact h4_z j hj1 hj2
    have g5 := emitQCNOT_ag (m := m) (w := w) (k := 20) 0 1 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ5 pos (h5_z 8 (by decide) (by decide)) (h5_z 9 (by decide) (by decide))
      (h5_z 10 (by decide) (by decide)) (h5_z 11 (by decide) (by decide))
      (by omega) (by omega) (by omega)
    have g6 := emitQX_ag (m := m) (w := w) (k := 20) 1 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ5 pos (h5_z 8 (by decide) (by decide)) (h5_z 9 (by decide) (by decide))
      (h5_z 10 (by decide) (by decide)) (h5_z 11 (by decide) (by decide)) (by omega)
    have s5 := zeroReg_spec (w := w) 0 (ρ 14 + (2 * ρ 12 + 1)) ρ5 pos h5_0
    have s6 := zeroReg_spec (w := w) 1 (ρ 19 + ρ 12 + 1) (setR ρ5 0 0) pos (by rw [setR21_ne (by decide), h5_1])
    have hEq : setR (setR ρ5 0 0) 1 0 = ρ := by
      funext i
      by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, hz 1 (by decide)]
      · by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [setR21_ne (by decide), setR_same, hz 0 (by decide)]
        · dsimp [ρ5]
          rw [setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega),
              hρ4, setR21_ne (by omega), hρ3, setR21_ne (by omega), hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega)]
    rw [hEq] at s6
    have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4
      (runs_seq (runs_seq g1 (runs_seq g2 (runs_seq g3 (runs_seq g4 (runs_seq g5 g6)))))
        (runs_seq s5 s6)))))
    simp only [List.nil_append, List.append_nil, h4_0, h4_1, h5_0, h5_1, ← enc_app, List.singleton_append] at hseq
    rw [h12_1, h19_2, h12_3] at hseq
    exact runs_mono (by omega) hseq
  | true =>
    dsimp only [emitPpmPair20, ↓reduceIte]
    have g1 := runs_inc (w := w) 0 ρ4 pos
    have g2 := runs_inc (w := w) 1 (setR ρ4 0 (ρ4 0 + 1)) pos
    set ρ5 := setR (setR ρ4 0 (ρ4 0 + 1)) 1 (setR ρ4 0 (ρ4 0 + 1) 1 + 1)
    have h5_0 : ρ5 0 = ρ 14 + (2 * ρ 12 + 1) := by dsimp [ρ5]; rw [setR21_ne (by decide), setR_same, h4_0]; omega
    have h5_1 : ρ5 1 = ρ 19 + ρ 12 + 1 := by dsimp [ρ5]; rw [setR_same, setR21_ne (by decide), h4_1]
    have h5_z : ∀ j : Fin 21, 8 ≤ j.val → j.val < 12 → ρ5 j = 0 := fun j hj1 hj2 => by
      dsimp [ρ5]; rw [setR21_ne (by omega), setR21_ne (by omega)]; exact h4_z j hj1 hj2
    have g3 := emitQX_ag (m := m) (w := w) (k := 20) 1 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ5 pos (h5_z 8 (by decide) (by decide)) (h5_z 9 (by decide) (by decide))
      (h5_z 10 (by decide) (by decide)) (h5_z 11 (by decide) (by decide)) (by omega)
    have g4 := emitQCNOT_ag (m := m) (w := w) (k := 20) 0 1 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ5 pos (h5_z 8 (by decide) (by decide)) (h5_z 9 (by decide) (by decide))
      (h5_z 10 (by decide) (by decide)) (h5_z 11 (by decide) (by decide))
      (by omega) (by omega) (by omega)
    have g5 := runs_dec (w := w) 0 ρ5 pos
    have g6 := runs_dec (w := w) 1 (setR ρ5 0 (ρ5 0 - 1)) pos
    have h6_eq : setR (setR ρ5 0 (ρ5 0 - 1)) 1 (setR ρ5 0 (ρ5 0 - 1) 1 - 1) = ρ4 := by
      funext i
      by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, setR21_ne (by decide), h5_1, h4_1]; omega
      · by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [setR21_ne (by decide), setR_same, h5_0, h4_0]; omega
        · dsimp [ρ5]; rw [setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega)]
    rw [h6_eq] at g6
    have g7 := emitQX_ag (m := m) (w := w) (k := 20) 1 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ4 pos (h4_z 8 (by decide) (by decide)) (h4_z 9 (by decide) (by decide))
      (h4_z 10 (by decide) (by decide)) (h4_z 11 (by decide) (by decide)) (by omega)
    have g8 := emitQCNOT_ag (m := m) (w := w) (k := 20) 0 1 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ4 pos (h4_z 8 (by decide) (by decide)) (h4_z 9 (by decide) (by decide))
      (h4_z 10 (by decide) (by decide)) (h4_z 11 (by decide) (by decide))
      (by omega) (by omega) (by omega)
    have s5 := zeroReg_spec (w := w) 0 (ρ 14 + 2 * ρ 12) ρ4 pos h4_0
    have s6 := zeroReg_spec (w := w) 1 (ρ 19 + ρ 12) (setR ρ4 0 0) pos (by rw [setR21_ne (by decide), h4_1])
    have hEq : setR (setR ρ4 0 0) 1 0 = ρ := by
      funext i
      by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, hz 1 (by decide)]
      · by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [setR21_ne (by decide), setR_same, hz 0 (by decide)]
        · rw [setR21_ne (by omega), setR21_ne (by omega),
              hρ4, setR21_ne (by omega), hρ3, setR21_ne (by omega), hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega)]
    rw [hEq] at s6
    have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4
      (runs_seq (runs_seq g1 (runs_seq g2 (runs_seq g3 (runs_seq g4 (runs_seq g5 (runs_seq g6 (runs_seq g7 g8)))))))
        (runs_seq s5 s6)))))
    simp only [List.nil_append, List.append_nil, h4_0, h4_1, h5_0, h5_1, ← enc_app, List.singleton_append] at hseq
    rw [h12_1, h19_2, h12_3] at hseq
    exact runs_mono (by omega) hseq

/-- Emit `if s = 0 then [.x (p + s + 2)] else [.cx (inOff + (2*(s-1)+1)) (p + s + 2)]`. -/
def emitPpmCondS0_20 : Stmt 20 :=
  .seq (addCopies 19 1 7 1)
  (.seq (addLin 12 1 7 1 2)
  (.seq
    (.ifZ 12
      (emitQX 1 8 9 10 11)
      (.seq (addCopies 14 0 7 1)
      (.seq (addCopies 12 0 7 2)
      (.seq (.dec 0)
      (.seq (emitQCNOT 0 1 8 9 10 11)
            (zeroReg 0))))))
    (zeroReg 1)))

theorem emitPpmCondS0_20_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (hSm : ρ 14 + 2 * ρ 12 ≤ m) (hDm : ρ 19 + ρ 12 + 2 < m)
    (hne : ρ 12 ≠ 0 → ρ 14 + (2 * (ρ 12 - 1) + 1) ≠ ρ 19 + ρ 12 + 2) :
    Runs w emitPpmCondS0_20 ρ pos ρ pos (350 * m + 150)
      (encodeQuantumGates (compile m
        (if ρ 12 = 0 then [AG.x (ρ 19 + ρ 12 + 2)]
         else [AG.cx (ρ 14 + (2 * (ρ 12 - 1) + 1)) (ρ 19 + ρ 12 + 2)]))) := by
  have h12m : ρ 12 ≤ m := by omega
  have h14m : ρ 14 ≤ m := by omega
  have h19m : ρ 19 ≤ m := by omega
  have s1 := addCopies_spec (w := w) (k := 20) 19 1 7 (by decide) (by decide) (by decide) 1 ρ pos (hz 7 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 1 (ρ 1 + 1 * ρ 19) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_7 : ρ1 7 = 0 := by rw [hρ1, setR21_ne (by decide), hz 7 (by decide)]
  have s2 := addLin_spec (w := w) (k := 20) 12 1 7 (by decide) (by decide) (by decide) 1 2 ρ1 pos h1_7
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 1 (ρ1 1 + 1 * ρ1 12 + 2) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_1 : ρ2 1 = ρ 19 + ρ 12 + 2 := by
    rw [hρ2, setR_same, hρ1, setR_same, setR21_ne (by decide), hz 1 (by decide)]; omega
  have h2_12 : ρ2 12 = ρ 12 := by rw [hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]
  have h2_z : ∀ j : Fin 21, j.val ≠ 1 → j.val < 12 → ρ2 j = 0 := fun j hj1 hj2 => by
    rw [hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega)]; exact hz j hj2
  have h12_1 : ρ1 12 = ρ 12 := by rw [hρ1, setR21_ne (by decide)]
  have s3 : Runs w
      (.ifZ 12 (emitQX 1 8 9 10 11)
        (.seq (addCopies 14 0 7 1) (.seq (addCopies 12 0 7 2)
        (.seq (.dec 0) (.seq (emitQCNOT 0 1 8 9 10 11) (zeroReg 0))))))
      ρ2 pos ρ2 pos (260 * m + 100)
      (encodeQuantumGates (compile m
        (if ρ 12 = 0 then [AG.x (ρ 19 + ρ 12 + 2)]
         else [AG.cx (ρ 14 + (2 * (ρ 12 - 1) + 1)) (ρ 19 + ρ 12 + 2)]))) := by
    by_cases hs : ρ 12 = 0
    · simp only [hs, ↓reduceIte]
      have g := emitQX_ag (m := m) (w := w) (k := 20) 1 8 9 10 11
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ2 pos (h2_z 8 (by decide) (by decide)) (h2_z 9 (by decide) (by decide))
        (h2_z 10 (by decide) (by decide)) (h2_z 11 (by decide) (by decide)) (by omega)
      rw [h2_1, hs] at g
      exact runs_mono (by omega) (runs_ifZ_true 12 _ _ (by rw [h2_12, hs]) g)
    · simp only [hs, ↓reduceIte]
      have b1 := addCopies_spec (w := w) (k := 20) 14 0 7 (by decide) (by decide) (by decide) 1 ρ2 pos (h2_z 7 (by decide) (by decide))
      obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 0 (ρ2 0 + 1 * ρ2 14) := ⟨_, rfl⟩; rw [← hρ3] at b1
      have h3_7 : ρ3 7 = 0 := by rw [hρ3, setR21_ne (by decide), h2_z 7 (by decide) (by decide)]
      have b2 := addCopies_spec (w := w) (k := 20) 12 0 7 (by decide) (by decide) (by decide) 2 ρ3 pos h3_7
      obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 0 (ρ3 0 + 2 * ρ3 12) := ⟨_, rfl⟩; rw [← hρ4] at b2
      have b3 := runs_dec (w := w) 0 ρ4 pos
      set ρ5 := setR ρ4 0 (ρ4 0 - 1)
      have h5_0 : ρ5 0 = ρ 14 + (2 * (ρ 12 - 1) + 1) := by
        dsimp [ρ5]; rw [setR_same, hρ4, setR_same, hρ3, setR_same, setR21_ne (by decide),
          h2_z 0 (by decide) (by decide), h2_12, hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]; omega
      have h5_1 : ρ5 1 = ρ 19 + ρ 12 + 2 := by
        dsimp [ρ5]; rw [setR21_ne (by decide), hρ4, setR21_ne (by decide), hρ3, setR21_ne (by decide), h2_1]
      have h5_z : ∀ j : Fin 21, 8 ≤ j.val → j.val < 12 → ρ5 j = 0 := fun j hj1 hj2 => by
        dsimp [ρ5]; rw [setR21_ne (by omega), hρ4, setR21_ne (by omega), hρ3, setR21_ne (by omega)]
        exact h2_z j (by omega) hj2
      have b4 := emitQCNOT_ag (m := m) (w := w) (k := 20) 0 1 8 9 10 11
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ5 pos (h5_z 8 (by decide) (by decide)) (h5_z 9 (by decide) (by decide))
        (h5_z 10 (by decide) (by decide)) (h5_z 11 (by decide) (by decide))
        (by omega) (by omega) (by rw [h5_0, h5_1]; exact hne hs)
      have b5 := zeroReg_spec (w := w) 0 (ρ 14 + (2 * (ρ 12 - 1) + 1)) ρ5 pos h5_0
      have hEq : setR ρ5 0 0 = ρ2 := by
        funext i
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same, h2_z 0 (by decide) (by decide)]
        · dsimp [ρ5]; rw [setR21_ne (by omega), setR21_ne (by omega), hρ4, setR21_ne (by omega), hρ3, setR21_ne (by omega)]
      rw [hEq] at b5
      have hbody := runs_seq b1 (runs_seq b2 (runs_seq b3 (runs_seq b4 b5)))
      simp only [List.nil_append, List.append_nil, h5_0, h5_1] at hbody
      have h14_2 : ρ2 14 = ρ 14 := by rw [hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]
      have h12_3 : ρ3 12 = ρ 12 := by rw [hρ3, setR21_ne (by decide), h2_12]
      rw [h14_2, h12_3] at hbody
      exact runs_mono (by omega) (runs_ifZ_false 12 _ _ (by rw [h2_12]; omega) hbody)
  have s4 := zeroReg_spec (w := w) 1 (ρ 19 + ρ 12 + 2) ρ2 pos h2_1
  have hEq : setR ρ2 1 0 = ρ := by
    funext i
    by_cases hi1 : i.val = 1
    · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, hz 1 (by decide)]
    · rw [setR21_ne (by omega), hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega)]
  rw [hEq] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [h12_1] at hseq
  exact runs_mono (by omega) hseq

/-- Emit `if 2*s + 2 = n then [.x (p + s + 3)] else [.cx (inOff + (n - 1)) (p + s + 3)]`. -/
def emitPpmCondEnd20 : Stmt 20 :=
  .seq (addCopies 19 1 7 1)
  (.seq (addLin 12 1 7 1 3)
  (.seq (addCopies 15 2 7 1)
  (.seq (addLin 12 3 7 2 2)
  (.seq (subReg 2 3)
  (.seq
    (.ifZ 2
      (emitQX 1 8 9 10 11)
      (.seq (addCopies 14 0 7 1)
      (.seq (addCopies 15 0 7 1)
      (.seq (.dec 0)
      (.seq (emitQCNOT 0 1 8 9 10 11)
            (zeroReg 0))))))
  (.seq (zeroReg 2) (zeroReg 1)))))))

theorem emitPpmCondEnd20_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (h2s : 2 * ρ 12 + 2 ≤ ρ 15)
    (hSm : ρ 14 + ρ 15 ≤ m) (hDm : ρ 19 + ρ 12 + 3 < m)
    (hne : 2 * ρ 12 + 2 ≠ ρ 15 → ρ 14 + (ρ 15 - 1) ≠ ρ 19 + ρ 12 + 3) :
    Runs w emitPpmCondEnd20 ρ pos ρ pos (400 * m + 200)
      (encodeQuantumGates (compile m
        (if 2 * ρ 12 + 2 = ρ 15 then [AG.x (ρ 19 + ρ 12 + 3)]
         else [AG.cx (ρ 14 + (ρ 15 - 1)) (ρ 19 + ρ 12 + 3)]))) := by
  have h12m : ρ 12 ≤ m := by omega
  have h14m : ρ 14 ≤ m := by omega
  have h15m : ρ 15 ≤ m := by omega
  have h19m : ρ 19 ≤ m := by omega
  have s1 := addCopies_spec (w := w) (k := 20) 19 1 7 (by decide) (by decide) (by decide) 1 ρ pos (hz 7 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 1 (ρ 1 + 1 * ρ 19) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_7 : ρ1 7 = 0 := by rw [hρ1, setR21_ne (by decide), hz 7 (by decide)]
  have s2 := addLin_spec (w := w) (k := 20) 12 1 7 (by decide) (by decide) (by decide) 1 3 ρ1 pos h1_7
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 1 (ρ1 1 + 1 * ρ1 12 + 3) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_7 : ρ2 7 = 0 := by rw [hρ2, setR21_ne (by decide), h1_7]
  have s3 := addCopies_spec (w := w) (k := 20) 15 2 7 (by decide) (by decide) (by decide) 1 ρ2 pos h2_7
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 2 (ρ2 2 + 1 * ρ2 15) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_7 : ρ3 7 = 0 := by rw [hρ3, setR21_ne (by decide), h2_7]
  have s4 := addLin_spec (w := w) (k := 20) 12 3 7 (by decide) (by decide) (by decide) 2 2 ρ3 pos h3_7
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 3 (ρ3 3 + 2 * ρ3 12 + 2) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_2 : ρ4 2 = ρ 15 := by
    rw [hρ4, setR21_ne (by decide), hρ3, setR_same, hρ2, setR21_ne (by decide), setR21_ne (by decide),
        hρ1, setR21_ne (by decide), setR21_ne (by decide), hz 2 (by decide)]; omega
  have h4_3 : ρ4 3 = 2 * ρ 12 + 2 := by
    rw [hρ4, setR_same, hρ3, setR21_ne (by decide), setR21_ne (by decide), hρ2, setR21_ne (by decide),
        setR21_ne (by decide), hρ1, setR21_ne (by decide), setR21_ne (by decide), hz 3 (by decide)]; omega
  have s5 := subReg_spec (w := w) (k := 20) 2 3 (by decide) (2 * ρ 12 + 2) (ρ 15) ρ4 pos h4_2 h4_3
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR (setR ρ4 2 (ρ 15 - (2 * ρ 12 + 2))) 3 0 := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h5_1 : ρ5 1 = ρ 19 + ρ 12 + 3 := by
    rw [hρ5, setR21_ne (by decide), setR21_ne (by decide), hρ4, setR21_ne (by decide), hρ3, setR21_ne (by decide),
        hρ2, setR_same, hρ1, setR_same, setR21_ne (by decide), hz 1 (by decide)]; omega
  have h5_2 : ρ5 2 = ρ 15 - (2 * ρ 12 + 2) := by rw [hρ5, setR21_ne (by decide), setR_same]
  have h5_14 : ρ5 14 = ρ 14 := by
    rw [hρ5, setR21_ne (by decide), setR21_ne (by decide), hρ4, setR21_ne (by decide),
        hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]
  have h5_15 : ρ5 15 = ρ 15 := by
    rw [hρ5, setR21_ne (by decide), setR21_ne (by decide), hρ4, setR21_ne (by decide),
        hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]
  have h5_z : ∀ j : Fin 21, j.val ≠ 1 → j.val ≠ 2 → j.val < 12 → ρ5 j = 0 := fun j hj1 hj2 hj12 => by
    by_cases hj3 : j.val = 3
    · have : j = 3 := Fin.ext hj3; subst this; rw [hρ5, setR_same]
    · rw [hρ5, setR21_ne (by omega), setR21_ne (by omega), hρ4, setR21_ne (by omega),
          hρ3, setR21_ne (by omega), hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega)]; exact hz j hj12
  have s6 : Runs w
      (.ifZ 2 (emitQX 1 8 9 10 11)
        (.seq (addCopies 14 0 7 1) (.seq (addCopies 15 0 7 1)
        (.seq (.dec 0) (.seq (emitQCNOT 0 1 8 9 10 11) (zeroReg 0))))))
      ρ5 pos ρ5 pos (260 * m + 100)
      (encodeQuantumGates (compile m
        (if 2 * ρ 12 + 2 = ρ 15 then [AG.x (ρ 19 + ρ 12 + 3)]
         else [AG.cx (ρ 14 + (ρ 15 - 1)) (ρ 19 + ρ 12 + 3)]))) := by
    by_cases hend : 2 * ρ 12 + 2 = ρ 15
    · simp only [hend, ↓reduceIte]
      have g := emitQX_ag (m := m) (w := w) (k := 20) 1 8 9 10 11
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ5 pos (h5_z 8 (by decide) (by decide) (by decide)) (h5_z 9 (by decide) (by decide) (by decide))
        (h5_z 10 (by decide) (by decide) (by decide)) (h5_z 11 (by decide) (by decide) (by decide)) (by omega)
      rw [h5_1] at g
      exact runs_mono (by omega) (runs_ifZ_true 2 _ _ (by rw [h5_2]; omega) g)
    · simp only [hend, ↓reduceIte]
      have b1 := addCopies_spec (w := w) (k := 20) 14 0 7 (by decide) (by decide) (by decide) 1 ρ5 pos (h5_z 7 (by decide) (by decide) (by decide))
      obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 0 (ρ5 0 + 1 * ρ5 14) := ⟨_, rfl⟩; rw [← hρ6] at b1
      have h6_7 : ρ6 7 = 0 := by rw [hρ6, setR21_ne (by decide), h5_z 7 (by decide) (by decide) (by decide)]
      have b2 := addCopies_spec (w := w) (k := 20) 15 0 7 (by decide) (by decide) (by decide) 1 ρ6 pos h6_7
      obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 0 (ρ6 0 + 1 * ρ6 15) := ⟨_, rfl⟩; rw [← hρ7] at b2
      have b3 := runs_dec (w := w) 0 ρ7 pos
      set ρ8 := setR ρ7 0 (ρ7 0 - 1)
      have h8_0 : ρ8 0 = ρ 14 + (ρ 15 - 1) := by
        dsimp [ρ8]; rw [setR_same, hρ7, setR_same, hρ6, setR_same, setR21_ne (by decide),
          h5_z 0 (by decide) (by decide) (by decide), h5_14, h5_15]; omega
      have h8_1 : ρ8 1 = ρ 19 + ρ 12 + 3 := by
        dsimp [ρ8]; rw [setR21_ne (by decide), hρ7, setR21_ne (by decide), hρ6, setR21_ne (by decide), h5_1]
      have h8_z : ∀ j : Fin 21, 8 ≤ j.val → j.val < 12 → ρ8 j = 0 := fun j hj1 hj2 => by
        dsimp [ρ8]; rw [setR21_ne (by omega), hρ7, setR21_ne (by omega), hρ6, setR21_ne (by omega)]
        exact h5_z j (by omega) (by omega) hj2
      have b4 := emitQCNOT_ag (m := m) (w := w) (k := 20) 0 1 8 9 10 11
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ8 pos (h8_z 8 (by decide) (by decide)) (h8_z 9 (by decide) (by decide))
        (h8_z 10 (by decide) (by decide)) (h8_z 11 (by decide) (by decide))
        (by omega) (by omega) (by rw [h8_0, h8_1]; exact hne hend)
      have b5 := zeroReg_spec (w := w) 0 (ρ 14 + (ρ 15 - 1)) ρ8 pos h8_0
      have hEq : setR ρ8 0 0 = ρ5 := by
        funext i
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same, h5_z 0 (by decide) (by decide) (by decide)]
        · dsimp [ρ8]; rw [setR21_ne (by omega), setR21_ne (by omega), hρ7, setR21_ne (by omega), hρ6, setR21_ne (by omega)]
      rw [hEq] at b5
      have hbody := runs_seq b1 (runs_seq b2 (runs_seq b3 (runs_seq b4 b5)))
      simp only [List.nil_append, List.append_nil, h8_0, h8_1] at hbody
      have h15_6 : ρ6 15 = ρ 15 := by rw [hρ6, setR21_ne (by decide), h5_15]
      rw [h5_14, h15_6] at hbody
      exact runs_mono (by omega) (runs_ifZ_false 2 _ _ (by rw [h5_2]; omega) hbody)
  have s7 := zeroReg_spec (w := w) 2 (ρ 15 - (2 * ρ 12 + 2)) ρ5 pos h5_2
  have s8 := zeroReg_spec (w := w) 1 (ρ 19 + ρ 12 + 3) (setR ρ5 2 0) pos (by rw [setR21_ne (by decide), h5_1])
  have hEq : setR (setR ρ5 2 0) 1 0 = ρ := by
    funext i
    by_cases hi1 : i.val = 1
    · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, hz 1 (by decide)]
    · by_cases hi2 : i.val = 2
      · have : i = 2 := Fin.ext hi2; subst this; rw [setR21_ne (by decide), setR_same, hz 2 (by decide)]
      · by_cases hi3 : i.val = 3
        · have : i = 3 := Fin.ext hi3; subst this; rw [setR21_ne (by decide), setR21_ne (by decide), hρ5, setR_same, hz 3 (by decide)]
        · rw [setR21_ne (by omega), setR21_ne (by omega), hρ5, setR21_ne (by omega), setR21_ne (by omega),
              hρ4, setR21_ne (by omega), hρ3, setR21_ne (by omega), hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega)]
  rw [hEq] at s8
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have h12_1 : ρ1 12 = ρ 12 := by rw [hρ1, setR21_ne (by decide)]
  have h15_2 : ρ2 15 = ρ 15 := by rw [hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]
  have h12_3 : ρ3 12 = ρ 12 := by rw [hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), h12_1]
  rw [h12_1, h15_2, h12_3] at hseq
  exact runs_mono (by omega) hseq

/-- Emit `parseStepFlagsMapped inOff n s p` (forward or reverse). -/
def emitPpmFlags20 (rev : Bool) : Stmt 20 :=
  if rev then
    .seq emitPpmCondEnd20 (.seq emitPpmCondS0_20 (.seq (emitPpmPair20 true) (emitPpmEven20 true)))
  else
    .seq (emitPpmEven20 false) (.seq (emitPpmPair20 false) (.seq emitPpmCondS0_20 emitPpmCondEnd20))

theorem emitPpmFlags20_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (h2s : 2 * ρ 12 + 2 ≤ ρ 15)
    (hInm : ρ 14 + ρ 15 ≤ m) (hPm : ρ 19 + ρ 12 + 4 ≤ m)
    (hDisj : ρ 19 + ρ 12 + 4 ≤ ρ 14 ∨ ρ 14 + ρ 15 ≤ ρ 19) :
    Runs w (emitPpmFlags20 rev) ρ pos ρ pos (ρ 12 * (192 * m + 40) + 1750 * m + 850)
      (encodeQuantumGates (compile m
        (if rev then (parseStepFlagsMapped (ρ 14) (ρ 15) (ρ 12) (ρ 19)).reverse
         else parseStepFlagsMapped (ρ 14) (ρ 15) (ρ 12) (ρ 19)))) := by
  have hEv := emitPpmEven20_spec (m := m) (w := w) rev ρ pos hz (by omega) (by omega)
    (by rcases hDisj with h | h <;> omega)
  have hPr := emitPpmPair20_spec (m := m) (w := w) rev ρ pos hz (by omega) (by omega)
    (by rcases hDisj with h | h <;> omega) (by rcases hDisj with h | h <;> omega)
  have hS0 := emitPpmCondS0_20_spec (m := m) (w := w) ρ pos hz (by omega) (by omega)
    (fun _ => by rcases hDisj with h | h <;> omega)
  have hEn := emitPpmCondEnd20_spec (m := m) (w := w) ρ pos hz h2s hInm (by omega)
    (fun _ => by rcases hDisj with h | h <;> omega)
  cases rev with
  | false =>
    simp only [emitPpmFlags20, Bool.false_eq_true, ↓reduceIte] at hEv hPr ⊢
    have hseq := runs_seq hEv (runs_seq hPr (runs_seq hS0 hEn))
    unfold parseStepFlagsMapped
    simp only [enc_app, List.append_assoc]
    exact runs_mono (by omega) hseq
  | true =>
    simp only [emitPpmFlags20, ↓reduceIte] at hEv hPr ⊢
    have hseq := runs_seq hEn (runs_seq hS0 (runs_seq hPr hEv))
    unfold parseStepFlagsMapped
    have hS0rev : (if ρ 12 = 0 then [AG.x (ρ 19 + ρ 12 + 2)]
        else [AG.cx (ρ 14 + (2 * (ρ 12 - 1) + 1)) (ρ 19 + ρ 12 + 2)]).reverse =
        (if ρ 12 = 0 then [AG.x (ρ 19 + ρ 12 + 2)]
         else [AG.cx (ρ 14 + (2 * (ρ 12 - 1) + 1)) (ρ 19 + ρ 12 + 2)]) := by split <;> rfl
    have hEnrev : (if 2 * ρ 12 + 2 = ρ 15 then [AG.x (ρ 19 + ρ 12 + 3)]
        else [AG.cx (ρ 14 + (ρ 15 - 1)) (ρ 19 + ρ 12 + 3)]).reverse =
        (if 2 * ρ 12 + 2 = ρ 15 then [AG.x (ρ 19 + ρ 12 + 3)]
         else [AG.cx (ρ 14 + (ρ 15 - 1)) (ρ 19 + ρ 12 + 3)]) := by split <;> rfl
    simp only [List.reverse_append, hS0rev, hEnrev, enc_app, List.append_assoc]
    exact runs_mono (by omega) hseq

/-- Load registers `0..4` for reverse `andChainAux p (p + n + 4) (s + 4)`. -/
private def loadPpmAndRev20 : Stmt 20 :=
  .seq (addLin 12 0 7 1 3)
  (.seq (addCopies 19 1 7 1)
  (.seq (addLin 15 1 7 1 4)
  (.seq (addLin 12 1 7 1 3)
  (.seq (addCopies 19 2 7 1)
  (.seq (addLin 12 2 7 1 4)
  (.seq (addCopies 19 3 7 1)
  (.seq (addLin 15 3 7 1 5)
  (.seq (addLin 12 3 7 1 3)
        (addCopies 19 4 7 1)))))))))

private theorem loadPpmAndRev20_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (h12m : ρ 12 ≤ m) (h15m : ρ 15 ≤ m) (h19m : ρ 19 ≤ m) :
    Runs w loadPpmAndRev20 ρ pos
      (fun i => if i.val = 0 then ρ 12 + 3
                else if i.val = 1 then ρ 19 + ρ 15 + 4 + (ρ 12 + 3)
                else if i.val = 2 then ρ 19 + 1 + (ρ 12 + 3)
                else if i.val = 3 then ρ 19 + ρ 15 + 5 + (ρ 12 + 3)
                else if i.val = 4 then ρ 19
                else ρ i)
      pos (180 * m + 160) [] := by
  have s1 := addLin_spec (w := w) (k := 20) 12 0 7 (by decide) (by decide) (by decide) 1 3 ρ pos (hz 7 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 0 (ρ 0 + 1 * ρ 12 + 3) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) (k := 20) 19 1 7 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR21_ne (by decide), hz 7 (by decide)])
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 1 (ρ1 1 + 1 * ρ1 19) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addLin_spec (w := w) (k := 20) 15 1 7 (by decide) (by decide) (by decide) 1 4 ρ2 pos
    (by rw [hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide), hz 7 (by decide)])
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 1 (ρ2 1 + 1 * ρ2 15 + 4) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addLin_spec (w := w) (k := 20) 12 1 7 (by decide) (by decide) (by decide) 1 3 ρ3 pos
    (by rw [hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide), hz 7 (by decide)])
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 1 (ρ3 1 + 1 * ρ3 12 + 3) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) (k := 20) 19 2 7 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR21_ne (by decide), hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide), hz 7 (by decide)])
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 2 (ρ4 2 + 1 * ρ4 19) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addLin_spec (w := w) (k := 20) 12 2 7 (by decide) (by decide) (by decide) 1 4 ρ5 pos
    (by rw [hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide), hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide), hz 7 (by decide)])
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 2 (ρ5 2 + 1 * ρ5 12 + 4) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) (k := 20) 19 3 7 (by decide) (by decide) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR21_ne (by decide), hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide), hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide), hz 7 (by decide)])
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 3 (ρ6 3 + 1 * ρ6 19) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addLin_spec (w := w) (k := 20) 15 3 7 (by decide) (by decide) (by decide) 1 5 ρ7 pos
    (by rw [hρ7, setR21_ne (by decide), hρ6, setR21_ne (by decide), hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide), hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide), hz 7 (by decide)])
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 3 (ρ7 3 + 1 * ρ7 15 + 5) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := addLin_spec (w := w) (k := 20) 12 3 7 (by decide) (by decide) (by decide) 1 3 ρ8 pos
    (by rw [hρ8, setR21_ne (by decide), hρ7, setR21_ne (by decide), hρ6, setR21_ne (by decide), hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide), hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide), hz 7 (by decide)])
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 3 (ρ8 3 + 1 * ρ8 12 + 3) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := addCopies_spec (w := w) (k := 20) 19 4 7 (by decide) (by decide) (by decide) 1 ρ9 pos
    (by rw [hρ9, setR21_ne (by decide), hρ8, setR21_ne (by decide), hρ7, setR21_ne (by decide), hρ6, setR21_ne (by decide), hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide), hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide), hz 7 (by decide)])
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 4 (ρ9 4 + 1 * ρ9 19) := ⟨_, rfl⟩; rw [← hρ10] at s10
  have hhi : ∀ (r : Fin 21), r.val ≥ 12 →
      ρ1 r = ρ r ∧ ρ2 r = ρ r ∧ ρ3 r = ρ r ∧ ρ4 r = ρ r ∧ ρ5 r = ρ r ∧
      ρ6 r = ρ r ∧ ρ7 r = ρ r ∧ ρ8 r = ρ r ∧ ρ9 r = ρ r := fun r hr => by
    have e1 : ρ1 r = ρ r := by rw [hρ1, setR21_ne (by omega)]
    have e2 : ρ2 r = ρ r := by rw [hρ2, setR21_ne (by omega), e1]
    have e3 : ρ3 r = ρ r := by rw [hρ3, setR21_ne (by omega), e2]
    have e4 : ρ4 r = ρ r := by rw [hρ4, setR21_ne (by omega), e3]
    have e5 : ρ5 r = ρ r := by rw [hρ5, setR21_ne (by omega), e4]
    have e6 : ρ6 r = ρ r := by rw [hρ6, setR21_ne (by omega), e5]
    have e7 : ρ7 r = ρ r := by rw [hρ7, setR21_ne (by omega), e6]
    have e8 : ρ8 r = ρ r := by rw [hρ8, setR21_ne (by omega), e7]
    have e9 : ρ9 r = ρ r := by rw [hρ9, setR21_ne (by omega), e8]
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  have hEq : ρ10 = fun i =>
      if i.val = 0 then ρ 12 + 3
      else if i.val = 1 then ρ 19 + ρ 15 + 4 + (ρ 12 + 3)
      else if i.val = 2 then ρ 19 + 1 + (ρ 12 + 3)
      else if i.val = 3 then ρ 19 + ρ 15 + 5 + (ρ 12 + 3)
      else if i.val = 4 then ρ 19
      else ρ i := by
    funext i
    by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0; subst this; simp only [Fin.val_zero, ↓reduceIte]
      rw [hρ10, setR21_ne (by decide), hρ9, setR21_ne (by decide), hρ8, setR21_ne (by decide),
          hρ7, setR21_ne (by decide), hρ6, setR21_ne (by decide), hρ5, setR21_ne (by decide),
          hρ4, setR21_ne (by decide), hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide),
          hρ1, setR_same, hz 0 (by decide)]; omega
    · by_cases h1 : i.val = 1
      · have : i = 1 := Fin.ext h1; subst this; simp only [Fin.val_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        rw [hρ10, setR21_ne (by decide), hρ9, setR21_ne (by decide), hρ8, setR21_ne (by decide),
            hρ7, setR21_ne (by decide), hρ6, setR21_ne (by decide), hρ5, setR21_ne (by decide),
            hρ4, setR_same, (hhi 12 (by decide)).2.2.1, hρ3, setR_same, (hhi 15 (by decide)).2.1,
            hρ2, setR_same, (hhi 19 (by decide)).1, hρ1, setR21_ne (by decide), hz 1 (by decide)]; omega
      · by_cases h2 : i.val = 2
        · have : i = 2 := Fin.ext h2; subst this
          simp only [Fin.val_two, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          rw [hρ10, setR21_ne (by decide), hρ9, setR21_ne (by decide), hρ8, setR21_ne (by decide),
              hρ7, setR21_ne (by decide), hρ6, setR_same, (hhi 12 (by decide)).2.2.2.2.1,
              hρ5, setR_same, (hhi 19 (by decide)).2.2.2.1, hρ4, setR21_ne (by decide),
              hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide), hz 2 (by decide)]; omega
        · by_cases h3 : i.val = 3
          · have : i = 3 := Fin.ext h3; subst this
            simp only [show (3 : Fin 21).val = 3 from rfl, show (3 : Nat) ≠ 0 by decide,
              show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
            rw [hρ10, setR21_ne (by decide), hρ9, setR_same, (hhi 12 (by decide)).2.2.2.2.2.2.2.1,
                hρ8, setR_same, (hhi 15 (by decide)).2.2.2.2.2.2.1, hρ7, setR_same, (hhi 19 (by decide)).2.2.2.2.2.1,
                hρ6, setR21_ne (by decide), hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide),
                hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide), hz 3 (by decide)]; omega
          · by_cases h4 : i.val = 4
            · have : i = 4 := Fin.ext h4; subst this
              simp only [show (4 : Fin 21).val = 4 from rfl, show (4 : Nat) ≠ 0 by decide,
                show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]
              rw [hρ10, setR_same, (hhi 19 (by decide)).2.2.2.2.2.2.2.2,
                  hρ9, setR21_ne (by decide), hρ8, setR21_ne (by decide), hρ7, setR21_ne (by decide),
                  hρ6, setR21_ne (by decide), hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide),
                  hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide), hz 4 (by decide)]; omega
            · simp only [h0, h1, h2, h3, h4, ↓reduceIte]
              rw [hρ10, setR21_ne (by omega), hρ9, setR21_ne (by omega), hρ8, setR21_ne (by omega),
                  hρ7, setR21_ne (by omega), hρ6, setR21_ne (by omega), hρ5, setR21_ne (by omega),
                  hρ4, setR21_ne (by omega), hρ3, setR21_ne (by omega), hρ2, setR21_ne (by omega),
                  hρ1, setR21_ne (by omega)]
  rw [hEq] at s10
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  simp only [List.nil_append] at hseq
  rw [(hhi 19 (by decide)).1, (hhi 15 (by decide)).2.1, (hhi 12 (by decide)).2.2.1,
      (hhi 19 (by decide)).2.2.2.1, (hhi 12 (by decide)).2.2.2.2.1,
      (hhi 19 (by decide)).2.2.2.2.2.1, (hhi 15 (by decide)).2.2.2.2.2.2.1,
      (hhi 12 (by decide)).2.2.2.2.2.2.2.1, (hhi 19 (by decide)).2.2.2.2.2.2.2.2] at hseq
  exact runs_mono (by omega) hseq

/-- Emit `andChainAux p (p + n + 4) (s + 4)` (forward or reverse).
    Args in `12=s, 15=n, 19=p`; scratch `0..11`. -/
def emitPpmAnd20 (rev : Bool) : Stmt 20 :=
  if rev then
    .seq loadPpmAndRev20
    (.seq (emitAndChainTailRev 0 1 2 3 8 9 10 11)
    (.seq (emitQCNOT 4 1 8 9 10 11)
    (.seq (zeroReg 1) (.seq (zeroReg 2) (.seq (zeroReg 3) (zeroReg 4))))))
  else
    .seq (addLin 12 0 7 1 3)
    (.seq (addCopies 19 1 7 1)
    (.seq (addLin 15 1 7 1 4)
    (.seq (addCopies 19 2 7 1)
    (.seq (.inc 2)
    (.seq (addCopies 19 3 7 1)
    (.seq (addLin 15 3 7 1 5)
    (.seq (addCopies 19 4 7 1)
    (.seq (emitQCNOT 4 1 8 9 10 11)
    (.seq (emitAndChainTail 0 1 2 3 8 9 10 11)
    (.seq (zeroReg 1) (.seq (zeroReg 2) (.seq (zeroReg 3) (zeroReg 4)))))))))))))

theorem emitPpmAnd20_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (hs : ρ 12 + 4 ≤ ρ 15 + 4) (hpm : ρ 19 + ρ 15 + 4 + (ρ 12 + 4) ≤ m) :
    Runs w (emitPpmAnd20 rev) ρ pos ρ pos ((ρ 12 + 3) * (288 * m + 50) + 450 * m + 250)
      (encodeQuantumGates (compile m
        (if rev then (andChainAux (ρ 19) (ρ 19 + ρ 15 + 4) (ρ 12 + 4)).reverse
         else andChainAux (ρ 19) (ρ 19 + ρ 15 + 4) (ρ 12 + 4)))) := by
  have h12m : ρ 12 ≤ m := by omega
  have h15m : ρ 15 ≤ m := by omega
  have h19m : ρ 19 ≤ m := by omega
  cases rev with
  | false =>
    dsimp only [emitPpmAnd20, Bool.false_eq_true, ↓reduceIte]
    have s1 := addLin_spec (w := w) (k := 20) 12 0 7 (by decide) (by decide) (by decide) 1 3 ρ pos (hz 7 (by decide))
    obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 0 (ρ 0 + 1 * ρ 12 + 3) := ⟨_, rfl⟩; rw [← hρ1] at s1
    have h1_7 : ρ1 7 = 0 := by rw [hρ1, setR21_ne (by decide), hz 7 (by decide)]
    have s2 := addCopies_spec (w := w) (k := 20) 19 1 7 (by decide) (by decide) (by decide) 1 ρ1 pos h1_7
    obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 1 (ρ1 1 + 1 * ρ1 19) := ⟨_, rfl⟩; rw [← hρ2] at s2
    have h2_7 : ρ2 7 = 0 := by rw [hρ2, setR21_ne (by decide), h1_7]
    have s3 := addLin_spec (w := w) (k := 20) 15 1 7 (by decide) (by decide) (by decide) 1 4 ρ2 pos h2_7
    obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 1 (ρ2 1 + 1 * ρ2 15 + 4) := ⟨_, rfl⟩; rw [← hρ3] at s3
    have h3_7 : ρ3 7 = 0 := by rw [hρ3, setR21_ne (by decide), h2_7]
    have s4 := addCopies_spec (w := w) (k := 20) 19 2 7 (by decide) (by decide) (by decide) 1 ρ3 pos h3_7
    obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 2 (ρ3 2 + 1 * ρ3 19) := ⟨_, rfl⟩; rw [← hρ4] at s4
    have s5 := runs_inc (w := w) 2 ρ4 pos
    obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 2 (ρ4 2 + 1) := ⟨_, rfl⟩; rw [← hρ5] at s5
    have h5_7 : ρ5 7 = 0 := by rw [hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide), h3_7]
    have s6 := addCopies_spec (w := w) (k := 20) 19 3 7 (by decide) (by decide) (by decide) 1 ρ5 pos h5_7
    obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 3 (ρ5 3 + 1 * ρ5 19) := ⟨_, rfl⟩; rw [← hρ6] at s6
    have h6_7 : ρ6 7 = 0 := by rw [hρ6, setR21_ne (by decide), h5_7]
    have s7 := addLin_spec (w := w) (k := 20) 15 3 7 (by decide) (by decide) (by decide) 1 5 ρ6 pos h6_7
    obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 3 (ρ6 3 + 1 * ρ6 15 + 5) := ⟨_, rfl⟩; rw [← hρ7] at s7
    have h7_7 : ρ7 7 = 0 := by rw [hρ7, setR21_ne (by decide), h6_7]
    have s8 := addCopies_spec (w := w) (k := 20) 19 4 7 (by decide) (by decide) (by decide) 1 ρ7 pos h7_7
    obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 4 (ρ7 4 + 1 * ρ7 19) := ⟨_, rfl⟩; rw [← hρ8] at s8
    have h8_0 : ρ8 0 = ρ 12 + 3 := by
      rw [hρ8, setR21_ne (by decide), hρ7, setR21_ne (by decide), hρ6, setR21_ne (by decide),
          hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide), hρ3, setR21_ne (by decide),
          hρ2, setR21_ne (by decide), hρ1, setR_same, hz 0 (by decide)]; omega
    have h8_1 : ρ8 1 = ρ 19 + ρ 15 + 4 := by
      rw [hρ8, setR21_ne (by decide), hρ7, setR21_ne (by decide), hρ6, setR21_ne (by decide),
          hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide), hρ3, setR_same,
          hρ2, setR_same, setR21_ne (by decide), hρ1, setR21_ne (by decide), setR21_ne (by decide),
          setR21_ne (by decide), hz 1 (by decide)]; omega
    have h8_2 : ρ8 2 = ρ 19 + 1 := by
      rw [hρ8, setR21_ne (by decide), hρ7, setR21_ne (by decide), hρ6, setR21_ne (by decide),
          hρ5, setR_same, hρ4, setR_same, hρ3, setR21_ne (by decide), setR21_ne (by decide),
          hρ2, setR21_ne (by decide), setR21_ne (by decide), hρ1, setR21_ne (by decide),
          setR21_ne (by decide), hz 2 (by decide)]; omega
    have h8_3 : ρ8 3 = ρ 19 + ρ 15 + 5 := by
      rw [hρ8, setR21_ne (by decide), hρ7, setR_same, hρ6, setR_same, setR21_ne (by decide),
          hρ5, setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide),
          hρ4, setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide),
          hρ3, setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide),
          hρ2, setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide),
          hρ1, setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), hz 3 (by decide)]; omega
    have h8_4 : ρ8 4 = ρ 19 := by
      rw [hρ8, setR_same, hρ7, setR21_ne (by decide), setR21_ne (by decide), hρ6, setR21_ne (by decide),
          setR21_ne (by decide), hρ5, setR21_ne (by decide), setR21_ne (by decide), hρ4, setR21_ne (by decide),
          setR21_ne (by decide), hρ3, setR21_ne (by decide), setR21_ne (by decide), hρ2, setR21_ne (by decide),
          setR21_ne (by decide), hρ1, setR21_ne (by decide), setR21_ne (by decide), hz 4 (by decide)]; omega
    have h8_ot : ∀ i : Fin 21, 5 ≤ i.val → ρ8 i = ρ i := fun i hi => by
      rw [hρ8, setR21_ne (by omega), hρ7, setR21_ne (by omega), hρ6, setR21_ne (by omega),
          hρ5, setR21_ne (by omega), hρ4, setR21_ne (by omega), hρ3, setR21_ne (by omega),
          hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega)]
    have g1 := emitQCNOT_ag (m := m) (w := w) (k := 20) 4 1 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ8 pos (by rw [h8_ot 8 (by decide)]; exact hz 8 (by decide)) (by rw [h8_ot 9 (by decide)]; exact hz 9 (by decide))
      (by rw [h8_ot 10 (by decide)]; exact hz 10 (by decide)) (by rw [h8_ot 11 (by decide)]; exact hz 11 (by decide))
      (by rw [h8_4]; omega) (by rw [h8_1]; omega) (by rw [h8_4, h8_1]; omega)
    have g2 := emitAndChainTail_spec (m := m) (w := w) (k := 20) 0 1 2 3 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (ρ 12 + 3) (ρ 19) (ρ 19 + ρ 15 + 4) 0 (by omega) (by omega) (by omega) (by left; omega)
      ρ8 pos h8_0 h8_1 h8_2 h8_3
      (by rw [h8_ot 8 (by decide)]; exact hz 8 (by decide)) (by rw [h8_ot 9 (by decide)]; exact hz 9 (by decide))
      (by rw [h8_ot 10 (by decide)]; exact hz 10 (by decide)) (by rw [h8_ot 11 (by decide)]; exact hz 11 (by decide))
    set ρ9 := setR (setR (setR (setR ρ8 1 (ρ 19 + ρ 15 + 4 + 0 + (ρ 12 + 3)))
      2 (ρ 19 + (0 + 1) + (ρ 12 + 3))) 3 (ρ 19 + ρ 15 + 4 + (0 + 1) + (ρ 12 + 3))) 0 0
    have z1 := zeroReg_spec (w := w) 1 (ρ 19 + ρ 15 + 4 + 0 + (ρ 12 + 3)) ρ9 pos
      (by dsimp [ρ9]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR_same])
    have z2 := zeroReg_spec (w := w) 2 (ρ 19 + (0 + 1) + (ρ 12 + 3)) (setR ρ9 1 0) pos
      (by dsimp [ρ9]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR_same])
    have z3 := zeroReg_spec (w := w) 3 (ρ 19 + ρ 15 + 4 + (0 + 1) + (ρ 12 + 3)) (setR (setR ρ9 1 0) 2 0) pos
      (by dsimp [ρ9]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR_same])
    have z4 := zeroReg_spec (w := w) 4 (ρ 19) (setR (setR (setR ρ9 1 0) 2 0) 3 0) pos
      (by dsimp [ρ9]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide),
          setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), h8_4])
    have hEq : setR (setR (setR (setR ρ9 1 0) 2 0) 3 0) 4 0 = ρ := by
      funext i
      by_cases h4 : i.val = 4
      · have : i = 4 := Fin.ext h4; subst this; rw [setR_same, hz 4 (by decide)]
      · by_cases h3 : i.val = 3
        · have : i = 3 := Fin.ext h3; subst this; rw [setR21_ne (by decide), setR_same, hz 3 (by decide)]
        · by_cases h2 : i.val = 2
          · have : i = 2 := Fin.ext h2; subst this; rw [setR21_ne (by decide), setR21_ne (by decide), setR_same, hz 2 (by decide)]
          · by_cases h1 : i.val = 1
            · have : i = 1 := Fin.ext h1; subst this; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR_same, hz 1 (by decide)]
            · by_cases h0 : i.val = 0
              · have : i = 0 := Fin.ext h0; subst this
                dsimp [ρ9]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR_same, hz 0 (by decide)]
              · dsimp [ρ9]
                rw [setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega),
                    setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega), h8_ot i (by omega)]
    rw [hEq] at z4
    have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
      (runs_seq s7 (runs_seq s8 (runs_seq g1 (runs_seq g2 (runs_seq z1 (runs_seq z2 (runs_seq z3 z4))))))))))))
    simp only [List.nil_append, List.append_nil, h8_4, h8_1] at hseq
    rw [← andChain_enc_fwd (ρ 19) (ρ 19 + ρ 15 + 4) (ρ 12 + 3)] at hseq
    have h19_1 : ρ1 19 = ρ 19 := by rw [hρ1, setR21_ne (by decide)]
    have h15_2 : ρ2 15 = ρ 15 := by rw [hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]
    have h19_3 : ρ3 19 = ρ 19 := by rw [hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), h19_1]
    have h19_5 : ρ5 19 = ρ 19 := by rw [hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide), h19_3]
    have h15_6 : ρ6 15 = ρ 15 := by rw [hρ6, setR21_ne (by decide), hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide), hρ3, setR21_ne (by decide), h15_2]
    have h19_7 : ρ7 19 = ρ 19 := by rw [hρ7, setR21_ne (by decide), hρ6, setR21_ne (by decide), h19_5]
    rw [h19_1, h15_2, h19_3, h19_5, h15_6, h19_7] at hseq
    refine runs_mono ?_ hseq
    have hmul : (ρ 12 + 3) * (96 * (ρ 19 + ρ 15 + 4 + 0 + (ρ 12 + 3)) +
        96 * (ρ 19 + (0 + 1) + (ρ 12 + 3)) + 96 * (ρ 19 + ρ 15 + 4 + (0 + 1) + (ρ 12 + 3)) + 50) ≤
        (ρ 12 + 3) * (288 * m + 50) := Nat.mul_le_mul_left _ (by omega)
    omega
  | true =>
    dsimp only [emitPpmAnd20, ↓reduceIte]
    have sLoad := loadPpmAndRev20_spec (m := m) (w := w) ρ pos hz h12m h15m h19m
    set ρ10 : Regs 20 := fun i =>
      if i.val = 0 then ρ 12 + 3
      else if i.val = 1 then ρ 19 + ρ 15 + 4 + (ρ 12 + 3)
      else if i.val = 2 then ρ 19 + 1 + (ρ 12 + 3)
      else if i.val = 3 then ρ 19 + ρ 15 + 5 + (ρ 12 + 3)
      else if i.val = 4 then ρ 19
      else ρ i
    have g1 := emitAndChainTailRev_spec (m := m) (w := w) (k := 20) 0 1 2 3 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (ρ 12 + 3) (ρ 19) (ρ 19 + ρ 15 + 4) 0 (by omega) (by omega) (by omega) (by left; omega)
      ρ10 pos rfl (by change ρ 19 + ρ 15 + 4 + (ρ 12 + 3) = _; omega)
      (by change ρ 19 + 1 + (ρ 12 + 3) = _; omega)
      (by change ρ 19 + ρ 15 + 5 + (ρ 12 + 3) = _; omega)
      (by dsimp [ρ10]; exact hz 8 (by decide)) (by dsimp [ρ10]; exact hz 9 (by decide))
      (by dsimp [ρ10]; exact hz 10 (by decide)) (by dsimp [ρ10]; exact hz 11 (by decide))
    set ρ11 := setR (setR (setR (setR ρ10 1 (ρ 19 + ρ 15 + 4 + 0))
      2 (ρ 19 + (0 + 1))) 3 (ρ 19 + ρ 15 + 4 + (0 + 1))) 0 0
    have h11_1 : ρ11 1 = ρ 19 + ρ 15 + 4 := by
      dsimp [ρ11]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR_same]
    have h11_4 : ρ11 4 = ρ 19 := by
      dsimp [ρ11]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide)]; rfl
    have g2 := emitQCNOT_ag (m := m) (w := w) (k := 20) 4 1 8 9 10 11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ11 pos
      (by dsimp [ρ11]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide)]; exact hz 8 (by decide))
      (by dsimp [ρ11]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide)]; exact hz 9 (by decide))
      (by dsimp [ρ11]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide)]; exact hz 10 (by decide))
      (by dsimp [ρ11]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide)]; exact hz 11 (by decide))
      (by rw [h11_4]; omega) (by rw [h11_1]; omega) (by rw [h11_4, h11_1]; omega)
    have z1 := zeroReg_spec (w := w) 1 (ρ 19 + ρ 15 + 4) ρ11 pos h11_1
    have z2 := zeroReg_spec (w := w) 2 (ρ 19 + (0 + 1)) (setR ρ11 1 0) pos
      (by dsimp [ρ11]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR_same])
    have z3 := zeroReg_spec (w := w) 3 (ρ 19 + ρ 15 + 4 + (0 + 1)) (setR (setR ρ11 1 0) 2 0) pos
      (by dsimp [ρ11]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR_same])
    have z4 := zeroReg_spec (w := w) 4 (ρ 19) (setR (setR (setR ρ11 1 0) 2 0) 3 0) pos
      (by rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), h11_4])
    have hEq : setR (setR (setR (setR ρ11 1 0) 2 0) 3 0) 4 0 = ρ := by
      funext i
      by_cases h4 : i.val = 4
      · have : i = 4 := Fin.ext h4; subst this; rw [setR_same, hz 4 (by decide)]
      · by_cases h3 : i.val = 3
        · have : i = 3 := Fin.ext h3; subst this; rw [setR21_ne (by decide), setR_same, hz 3 (by decide)]
        · by_cases h2 : i.val = 2
          · have : i = 2 := Fin.ext h2; subst this; rw [setR21_ne (by decide), setR21_ne (by decide), setR_same, hz 2 (by decide)]
          · by_cases h1 : i.val = 1
            · have : i = 1 := Fin.ext h1; subst this; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR_same, hz 1 (by decide)]
            · by_cases h0 : i.val = 0
              · have : i = 0 := Fin.ext h0; subst this
                dsimp [ρ11]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), setR_same, hz 0 (by decide)]
              · dsimp [ρ11]
                rw [setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega),
                    setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega)]
                dsimp [ρ10]; simp [h0, h1, h2, h3, h4]
    rw [hEq] at z4
    have hseq := runs_seq sLoad (runs_seq g1 (runs_seq g2 (runs_seq z1 (runs_seq z2 (runs_seq z3 z4)))))
    simp only [List.nil_append, List.append_nil, h11_1, h11_4] at hseq
    rw [← andChain_enc_rev (ρ 19) (ρ 19 + ρ 15 + 4) (ρ 12 + 3)] at hseq
    refine runs_mono ?_ hseq
    have hmul : (ρ 12 + 3) * (96 * (ρ 19 + ρ 15 + 4 + 0 + (ρ 12 + 3)) +
        96 * (ρ 19 + (0 + 1) + (ρ 12 + 3)) + 96 * (ρ 19 + ρ 15 + 4 + (0 + 1) + (ρ 12 + 3)) + 50) ≤
        (ρ 12 + 3) * (288 * m + 50) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- Emit `oddCCopyMappedG inOff ctrl Nb s` with `ctrl` already in reg `4`. -/
private def emitPpmCopyOdd20 : Stmt 20 :=
  .seq (addCopies 12 0 7 1)
  (.seq (addLin 14 1 7 1 1)
  (.seq (addCopies 16 2 7 1)
  (.seq (emitStride2CCX 0 4 1 2 8 9 10 11)
  (.seq (zeroReg 1) (zeroReg 2)))))

private theorem emitPpmCopyOdd20_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 20) (pos : Nat)
    (hz : ∀ i : Fin 21, i.val ≠ 4 → i.val < 12 → ρ i = 0)
    (hCtrlM : ρ 4 < m) (hSm : ρ 14 + 1 + 2 * ρ 12 ≤ m) (hNbm : ρ 16 + ρ 12 ≤ m)
    (hCtrlIn : ∀ i < ρ 12, ρ 4 ≠ ρ 14 + 1 + 2 * i)
    (hCtrlNb : ∀ i < ρ 12, ρ 4 ≠ ρ 16 + i)
    (hInNb : ∀ i < ρ 12, ρ 14 + 1 + 2 * i ≠ ρ 16 + i) :
    Runs w emitPpmCopyOdd20 ρ pos ρ pos (ρ 12 * (288 * m + 50) + 120 * m + 80)
      (encodeQuantumGates (compile m (oddCCopyMappedG (ρ 14) (ρ 4) (ρ 16) (ρ 12)))) := by
  have h12m : ρ 12 ≤ m := by omega
  have h14m : ρ 14 ≤ m := by omega
  have h16m : ρ 16 ≤ m := by omega
  have b1 := addCopies_spec (w := w) (k := 20) 12 0 7 (by decide) (by decide) (by decide) 1 ρ pos (hz 7 (by decide) (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 0 (ρ 0 + 1 * ρ 12) := ⟨_, rfl⟩; rw [← hρ1] at b1
  have b2 := addLin_spec (w := w) (k := 20) 14 1 7 (by decide) (by decide) (by decide) 1 1 ρ1 pos
    (by rw [hρ1, setR21_ne (by decide)]; exact hz 7 (by decide) (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 1 (ρ1 1 + 1 * ρ1 14 + 1) := ⟨_, rfl⟩; rw [← hρ2] at b2
  have b3 := addCopies_spec (w := w) (k := 20) 16 2 7 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]; exact hz 7 (by decide) (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 2 (ρ2 2 + 1 * ρ2 16) := ⟨_, rfl⟩; rw [← hρ3] at b3
  have h3_0 : ρ3 0 = ρ 12 := by rw [hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR_same, hz 0 (by decide) (by decide)]; omega
  have h3_4 : ρ3 4 = ρ 4 := by rw [hρ3, setR21_ne (by decide), hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]
  have h3_1 : ρ3 1 = ρ 14 + 1 := by rw [hρ3, setR21_ne (by decide), hρ2, setR_same, hρ1, setR21_ne (by decide), setR21_ne (by decide), hz 1 (by decide) (by decide)]; omega
  have h3_2 : ρ3 2 = ρ 16 := by rw [hρ3, setR_same, hρ2, setR21_ne (by decide), setR21_ne (by decide), hρ1, setR21_ne (by decide), setR21_ne (by decide), hz 2 (by decide) (by decide)]; omega
  have h3_z : ∀ j : Fin 21, 8 ≤ j.val → j.val < 12 → ρ3 j = 0 := fun j hj1 hj2 => by
    rw [hρ3, setR21_ne (by omega), hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega)]; exact hz j (by omega) hj2
  have g2 := emitStride2CCX_spec (m := m) (w := w) (k := 20) 0 4 1 2 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (ρ 12) (ρ 4) (ρ 14 + 1) (ρ 16) hCtrlM hSm hNbm hCtrlIn hCtrlNb hInNb
    ρ3 pos h3_0 h3_4 h3_1 h3_2
    (h3_z 8 (by decide) (by decide)) (h3_z 9 (by decide) (by decide))
    (h3_z 10 (by decide) (by decide)) (h3_z 11 (by decide) (by decide))
  set ρ4 := setR (setR (setR ρ3 1 (ρ 14 + 1 + 2 * ρ 12)) 2 (ρ 16 + ρ 12)) 0 0
  have z1 := zeroReg_spec (w := w) 1 (ρ 14 + 1 + 2 * ρ 12) ρ4 pos
    (by dsimp [ρ4]; rw [setR21_ne (by decide), setR21_ne (by decide), setR_same])
  have z2 := zeroReg_spec (w := w) 2 (ρ 16 + ρ 12) (setR ρ4 1 0) pos
    (by dsimp [ρ4]; rw [setR21_ne (by decide), setR21_ne (by decide), setR_same])
  have hEq : setR (setR ρ4 1 0) 2 0 = ρ := by
    funext i
    by_cases h2 : i.val = 2
    · have : i = 2 := Fin.ext h2; subst this; rw [setR_same, hz 2 (by decide) (by decide)]
    · by_cases h1 : i.val = 1
      · have : i = 1 := Fin.ext h1; subst this; rw [setR21_ne (by decide), setR_same, hz 1 (by decide) (by decide)]
      · by_cases h0 : i.val = 0
        · have : i = 0 := Fin.ext h0; subst this
          dsimp [ρ4]; rw [setR21_ne (by decide), setR21_ne (by decide), setR_same, hz 0 (by decide) (by decide)]
        · dsimp [ρ4]
          rw [setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega),
              setR21_ne (by omega), hρ3, setR21_ne (by omega), hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega)]
  rw [hEq] at z2
  have hseq := runs_seq b1 (runs_seq b2 (runs_seq b3 (runs_seq g2 (runs_seq z1 z2))))
  simp only [List.nil_append, List.append_nil, ← oddCCopyMappedG_eq_stride2CCX] at hseq
  rw [show ρ1 14 = ρ 14 by rw [hρ1, setR21_ne (by decide)],
      show ρ2 16 = ρ 16 by rw [hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]] at hseq
  refine runs_mono ?_ hseq
  have hm1 : ρ 12 * (96 * ρ 4 + 96 * (ρ 14 + 1 + 2 * ρ 12) + 96 * (ρ 16 + ρ 12) + 50) ≤
      ρ 12 * (288 * m + 50) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Emit `ccopyG ctrl (inOff + (2*s+2)) Kb (n - (2*s+2))` with `ctrl` already in reg `4`. -/
private def emitPpmCopyTail20 : Stmt 20 :=
  .seq (addCopies 15 0 7 1)
  (.seq (addLin 12 3 7 2 2)
  (.seq (subReg 0 3)
  (.seq (addCopies 14 1 7 1)
  (.seq (addLin 12 1 7 2 2)
  (.seq (addCopies 17 2 7 1)
  (.seq (emitCCopyG 0 4 1 2 8 9 10 11)
  (.seq (zeroReg 1) (zeroReg 2))))))))

private theorem emitPpmCopyTail20_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 20) (pos : Nat)
    (hz : ∀ i : Fin 21, i.val ≠ 4 → i.val < 12 → ρ i = 0)
    (h2s : 2 * ρ 12 + 2 ≤ ρ 15)
    (hCtrlM : ρ 4 < m) (hInm : ρ 14 + ρ 15 ≤ m) (hKbm : ρ 17 + (ρ 15 - (2 * ρ 12 + 2)) ≤ m)
    (hCtrlKb : ρ 4 < ρ 17 ∨ ρ 17 + (ρ 15 - (2 * ρ 12 + 2)) ≤ ρ 4)
    (hInKb : ρ 14 + (2 * ρ 12 + 2) ≠ ρ 17) :
    Runs w emitPpmCopyTail20 ρ pos ρ pos ((ρ 15 - (2 * ρ 12 + 2)) * (288 * m + 50) + 180 * m + 120)
      (encodeQuantumGates (compile m
        (ccopyG (ρ 4) (ρ 14 + (2 * ρ 12 + 2)) (ρ 17) (ρ 15 - (2 * ρ 12 + 2))))) := by
  have h12m : ρ 12 ≤ m := by omega
  have h14m : ρ 14 ≤ m := by omega
  have h15m : ρ 15 ≤ m := by omega
  have h17m : ρ 17 ≤ m := by omega
  have c1 := addCopies_spec (w := w) (k := 20) 15 0 7 (by decide) (by decide) (by decide) 1 ρ pos (hz 7 (by decide) (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 0 (ρ 0 + 1 * ρ 15) := ⟨_, rfl⟩; rw [← hρ1] at c1
  have c2 := addLin_spec (w := w) (k := 20) 12 3 7 (by decide) (by decide) (by decide) 2 2 ρ1 pos
    (by rw [hρ1, setR21_ne (by decide)]; exact hz 7 (by decide) (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 3 (ρ1 3 + 2 * ρ1 12 + 2) := ⟨_, rfl⟩; rw [← hρ2] at c2
  have h2_0 : ρ2 0 = ρ 15 := by rw [hρ2, setR21_ne (by decide), hρ1, setR_same, hz 0 (by decide) (by decide)]; omega
  have h2_3 : ρ2 3 = 2 * ρ 12 + 2 := by rw [hρ2, setR_same, hρ1, setR21_ne (by decide), setR21_ne (by decide), hz 3 (by decide) (by decide)]; omega
  have c3 := subReg_spec (w := w) (k := 20) 0 3 (by decide) (2 * ρ 12 + 2) (ρ 15) ρ2 pos h2_0 h2_3
  have h3_eq : setR (setR ρ2 0 (ρ 15 - (2 * ρ 12 + 2))) 3 0 = setR ρ 0 (ρ 15 - (2 * ρ 12 + 2)) := by
    funext i
    by_cases h3 : i.val = 3
    · have : i = 3 := Fin.ext h3; subst this; rw [setR_same, setR21_ne (by decide), hz 3 (by decide) (by decide)]
    · by_cases h0 : i.val = 0
      · have : i = 0 := Fin.ext h0; subst this; rw [setR21_ne (by decide), setR_same, setR_same]
      · rw [setR21_ne (by omega), setR21_ne (by omega), hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega), setR21_ne (by omega)]
  rw [h3_eq] at c3
  set ρ3 := setR ρ 0 (ρ 15 - (2 * ρ 12 + 2))
  have c4 := addCopies_spec (w := w) (k := 20) 14 1 7 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by dsimp [ρ3]; rw [setR21_ne (by decide)]; exact hz 7 (by decide) (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 1 (ρ3 1 + 1 * ρ3 14) := ⟨_, rfl⟩; rw [← hρ4] at c4
  have c5 := addLin_spec (w := w) (k := 20) 12 1 7 (by decide) (by decide) (by decide) 2 2 ρ4 pos
    (by rw [hρ4, setR21_ne (by decide)]; dsimp [ρ3]; rw [setR21_ne (by decide)]; exact hz 7 (by decide) (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 1 (ρ4 1 + 2 * ρ4 12 + 2) := ⟨_, rfl⟩; rw [← hρ5] at c5
  have c6 := addCopies_spec (w := w) (k := 20) 17 2 7 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide)]; dsimp [ρ3]; rw [setR21_ne (by decide)]; exact hz 7 (by decide) (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 2 (ρ5 2 + 1 * ρ5 17) := ⟨_, rfl⟩; rw [← hρ6] at c6
  have h6_0 : ρ6 0 = ρ 15 - (2 * ρ 12 + 2) := by
    rw [hρ6, setR21_ne (by decide), hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide)]; dsimp [ρ3]; rw [setR_same]
  have h6_4 : ρ6 4 = ρ 4 := by
    rw [hρ6, setR21_ne (by decide), hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide)]; dsimp [ρ3]; rw [setR21_ne (by decide)]
  have h6_1 : ρ6 1 = ρ 14 + (2 * ρ 12 + 2) := by
    rw [hρ6, setR21_ne (by decide), hρ5, setR_same, hρ4, setR_same, setR21_ne (by decide)]
    dsimp [ρ3]; rw [setR21_ne (by decide), setR21_ne (by decide), setR21_ne (by decide), hz 1 (by decide) (by decide)]; omega
  have h6_2 : ρ6 2 = ρ 17 := by
    rw [hρ6, setR_same, hρ5, setR21_ne (by decide), setR21_ne (by decide), hρ4, setR21_ne (by decide), setR21_ne (by decide)]
    dsimp [ρ3]; rw [setR21_ne (by decide), setR21_ne (by decide), hz 2 (by decide) (by decide)]; omega
  have h6_z : ∀ j : Fin 21, 8 ≤ j.val → j.val < 12 → ρ6 j = 0 := fun j hj1 hj2 => by
    rw [hρ6, setR21_ne (by omega), hρ5, setR21_ne (by omega), hρ4, setR21_ne (by omega)]
    dsimp [ρ3]; rw [setR21_ne (by omega)]; exact hz j (by omega) hj2
  have g3 := emitCCopyG_spec (m := m) (w := w) (k := 20) 0 4 1 2 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (ρ 15 - (2 * ρ 12 + 2)) (ρ 4) (ρ 14 + (2 * ρ 12 + 2)) (ρ 17) hCtrlM (by omega) hKbm hCtrlKb hInKb
    ρ6 pos h6_0 h6_4 h6_1 h6_2
    (h6_z 8 (by decide) (by decide)) (h6_z 9 (by decide) (by decide))
    (h6_z 10 (by decide) (by decide)) (h6_z 11 (by decide) (by decide))
  set ρ7 := setR (setR (setR ρ6 1 (ρ 14 + (2 * ρ 12 + 2) + (ρ 15 - (2 * ρ 12 + 2)))) 2 (ρ 17 + (ρ 15 - (2 * ρ 12 + 2)))) 0 0
  have z1 := zeroReg_spec (w := w) 1 (ρ 14 + (2 * ρ 12 + 2) + (ρ 15 - (2 * ρ 12 + 2))) ρ7 pos
    (by dsimp [ρ7]; rw [setR21_ne (by decide), setR21_ne (by decide), setR_same])
  have z2 := zeroReg_spec (w := w) 2 (ρ 17 + (ρ 15 - (2 * ρ 12 + 2))) (setR ρ7 1 0) pos
    (by dsimp [ρ7]; rw [setR21_ne (by decide), setR21_ne (by decide), setR_same])
  have hEq : setR (setR ρ7 1 0) 2 0 = ρ := by
    funext i
    by_cases h2 : i.val = 2
    · have : i = 2 := Fin.ext h2; subst this; rw [setR_same, hz 2 (by decide) (by decide)]
    · by_cases h1 : i.val = 1
      · have : i = 1 := Fin.ext h1; subst this; rw [setR21_ne (by decide), setR_same, hz 1 (by decide) (by decide)]
      · by_cases h0 : i.val = 0
        · have : i = 0 := Fin.ext h0; subst this
          dsimp [ρ7]; rw [setR21_ne (by decide), setR21_ne (by decide), setR_same, hz 0 (by decide) (by decide)]
        · dsimp [ρ7]
          rw [setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega),
              setR21_ne (by omega), hρ6, setR21_ne (by omega), hρ5, setR21_ne (by omega), hρ4, setR21_ne (by omega)]
          dsimp [ρ3]; rw [setR21_ne (by omega)]
  rw [hEq] at z2
  have hseq := runs_seq c1 (runs_seq c2 (runs_seq c3 (runs_seq c4 (runs_seq c5 (runs_seq c6 (runs_seq g3 (runs_seq z1 z2)))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [show ρ1 12 = ρ 12 by rw [hρ1, setR21_ne (by decide)],
      show ρ3 14 = ρ 14 by dsimp [ρ3]; rw [setR21_ne (by decide)],
      show ρ4 12 = ρ 12 by rw [hρ4, setR21_ne (by decide)]; dsimp [ρ3]; rw [setR21_ne (by decide)],
      show ρ5 17 = ρ 17 by rw [hρ5, setR21_ne (by decide), hρ4, setR21_ne (by decide)]; dsimp [ρ3]; rw [setR21_ne (by decide)]] at hseq
  refine runs_mono ?_ hseq
  have hm2 : (ρ 15 - (2 * ρ 12 + 2)) * (96 * ρ 4 + 96 * (ρ 14 + (2 * ρ 12 + 2) + (ρ 15 - (2 * ρ 12 + 2))) +
      96 * (ρ 17 + (ρ 15 - (2 * ρ 12 + 2))) + 36) ≤ (ρ 15 - (2 * ρ 12 + 2)) * (288 * m + 50) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Emit `parseStepCopyMapped inOff n s Nb Kb vOut p`.
    Args in `12=s, 14=inOff, 15=n, 16=Nb, 17=Kb, 18=vOut, 19=p`; scratch `0..11`. -/
def emitPpmCopy20 : Stmt 20 :=
  .seq (addCopies 19 4 7 1)
  (.seq (addLin 15 4 7 1 4)
  (.seq (addLin 12 4 7 1 3)
  (.seq (emitQCNOT 4 18 8 9 10 11)
  (.seq emitPpmCopyOdd20
  (.seq emitPpmCopyTail20
        (zeroReg 4))))))

theorem emitPpmCopy20_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (h2s : 2 * ρ 12 + 2 ≤ ρ 15)
    (hCtrlM : ρ 19 + ρ 15 + 4 + (ρ 12 + 3) < m)
    (hVm : ρ 18 < m) (hCtrlV : ρ 19 + ρ 15 + 4 + (ρ 12 + 3) ≠ ρ 18)
    (hInm : ρ 14 + ρ 15 ≤ m) (hNbm : ρ 16 + ρ 12 ≤ m) (hKbm : ρ 17 + (ρ 15 - (2 * ρ 12 + 2)) ≤ m)
    (hCtrlIn : ρ 19 + ρ 15 + 4 + (ρ 12 + 3) < ρ 14 ∨ ρ 14 + ρ 15 ≤ ρ 19 + ρ 15 + 4 + (ρ 12 + 3))
    (hCtrlNb : ρ 16 + ρ 12 ≤ ρ 19 + ρ 15 + 4 + (ρ 12 + 3) ∨ ρ 19 + ρ 15 + 4 + (ρ 12 + 3) < ρ 16)
    (hInNb : ρ 16 + ρ 12 ≤ ρ 14 + 1 ∨ ρ 14 + ρ 15 ≤ ρ 16)
    (hCtrlKb : ρ 17 + (ρ 15 - (2 * ρ 12 + 2)) ≤ ρ 19 + ρ 15 + 4 + (ρ 12 + 3) ∨ ρ 19 + ρ 15 + 4 + (ρ 12 + 3) < ρ 17)
    (hInKb : ρ 14 + (2 * ρ 12 + 2) ≠ ρ 17) :
    Runs w emitPpmCopy20 ρ pos ρ pos (ρ 15 * (288 * m + 50) + 600 * m + 350)
      (encodeQuantumGates (compile m
        (parseStepCopyMapped (ρ 14) (ρ 15) (ρ 12) (ρ 16) (ρ 17) (ρ 18) (ρ 19)))) := by
  have h12m : ρ 12 ≤ m := by omega
  have h15m : ρ 15 ≤ m := by omega
  have h19m : ρ 19 ≤ m := by omega
  set ctrl := ρ 19 + ρ 15 + 4 + (ρ 12 + 3)
  have s1 := addCopies_spec (w := w) (k := 20) 19 4 7 (by decide) (by decide) (by decide) 1 ρ pos (hz 7 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 4 (ρ 4 + 1 * ρ 19) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addLin_spec (w := w) (k := 20) 15 4 7 (by decide) (by decide) (by decide) 1 4 ρ1 pos
    (by rw [hρ1, setR21_ne (by decide), hz 7 (by decide)])
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 4 (ρ1 4 + 1 * ρ1 15 + 4) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addLin_spec (w := w) (k := 20) 12 4 7 (by decide) (by decide) (by decide) 1 3 ρ2 pos
    (by rw [hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide), hz 7 (by decide)])
  have h3_eq : setR ρ2 4 (ρ2 4 + 1 * ρ2 12 + 3) = setR ρ 4 ctrl := by
    funext i
    by_cases h4 : i.val = 4
    · have : i = 4 := Fin.ext h4; subst this
      rw [setR_same, hρ2, setR_same, setR21_ne (by decide), hρ1, setR_same,
          setR21_ne (by decide), setR21_ne (by decide), hz 4 (by decide), setR_same]; dsimp [ctrl]; omega
    · rw [setR21_ne (by omega), hρ2, setR21_ne (by omega), hρ1, setR21_ne (by omega), setR21_ne (by omega)]
  rw [h3_eq] at s3
  set ρc := setR ρ 4 ctrl
  have hc_4 : ρc 4 = ctrl := setR_same _ _ _
  have hc_ne : ∀ j : Fin 21, j.val ≠ 4 → ρc j = ρ j := fun j hj => setR21_ne (by omega) _ _
  have hc_z : ∀ j : Fin 21, j.val ≠ 4 → j.val < 12 → ρc j = 0 := fun j hj1 hj2 => by
    rw [hc_ne j hj1]; exact hz j hj2
  have g1 := emitQCNOT_ag (m := m) (w := w) (k := 20) 4 18 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρc pos (hc_z 8 (by decide) (by decide)) (hc_z 9 (by decide) (by decide))
    (hc_z 10 (by decide) (by decide)) (hc_z 11 (by decide) (by decide))
    (by rw [hc_4]; exact hCtrlM) (by rw [hc_ne 18 (by decide)]; exact hVm)
    (by rw [hc_4, hc_ne 18 (by decide)]; exact hCtrlV)
  have g2 := emitPpmCopyOdd20_spec (m := m) (w := w) ρc pos hc_z
    (by rw [hc_4]; exact hCtrlM)
    (by rw [hc_ne 14 (by decide), hc_ne 12 (by decide)]; omega)
    (by rw [hc_ne 16 (by decide), hc_ne 12 (by decide)]; exact hNbm)
    (fun i hi => by rw [hc_4, hc_ne 14 (by decide)]; rw [hc_ne 12 (by decide)] at hi; rcases hCtrlIn with h | h <;> omega)
    (fun i hi => by rw [hc_4, hc_ne 16 (by decide)]; rw [hc_ne 12 (by decide)] at hi; rcases hCtrlNb with h | h <;> omega)
    (fun i hi => by rw [hc_ne 14 (by decide), hc_ne 16 (by decide)]; rw [hc_ne 12 (by decide)] at hi; rcases hInNb with h | h <;> omega)
  have g3 := emitPpmCopyTail20_spec (m := m) (w := w) ρc pos hc_z
    (by rw [hc_ne 12 (by decide), hc_ne 15 (by decide)]; exact h2s)
    (by rw [hc_4]; exact hCtrlM)
    (by rw [hc_ne 14 (by decide), hc_ne 15 (by decide)]; exact hInm)
    (by rw [hc_ne 17 (by decide), hc_ne 15 (by decide), hc_ne 12 (by decide)]; exact hKbm)
    (by rw [hc_4, hc_ne 17 (by decide), hc_ne 15 (by decide), hc_ne 12 (by decide)]; rcases hCtrlKb with h | h <;> omega)
    (by rw [hc_ne 14 (by decide), hc_ne 12 (by decide), hc_ne 17 (by decide)]; exact hInKb)
  have z4 := zeroReg_spec (w := w) 4 ctrl ρc pos hc_4
  have hEq : setR ρc 4 0 = ρ := by
    funext i
    by_cases h4 : i.val = 4
    · have : i = 4 := Fin.ext h4; subst this; rw [setR_same, hz 4 (by decide)]
    · rw [setR21_ne (by omega), hc_ne i h4]
  rw [hEq] at z4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq g1 (runs_seq g2 (runs_seq g3 z4)))))
  simp only [List.nil_append, List.append_nil, hc_4, hc_ne 12 (by decide), hc_ne 14 (by decide),
    hc_ne 15 (by decide), hc_ne 16 (by decide), hc_ne 17 (by decide), hc_ne 18 (by decide)] at hseq
  rw [show ρ1 15 = ρ 15 by rw [hρ1, setR21_ne (by decide)],
      show ρ2 12 = ρ 12 by rw [hρ2, setR21_ne (by decide), hρ1, setR21_ne (by decide)]] at hseq
  unfold parseStepCopyMapped
  simp only [enc_app, List.append_assoc]
  refine runs_mono ?_ hseq
  have hsum : ρ 12 * (288 * m + 50) + (ρ 15 - (2 * ρ 12 + 2)) * (288 * m + 50) ≤ ρ 15 * (288 * m + 50) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- One step `parsePairStepMappedG inOff n s Nb Kb vOut p`. -/
def emitPpmStep20 : Stmt 20 :=
  .seq (emitPpmFlags20 false)
  (.seq (emitPpmAnd20 false)
  (.seq emitPpmCopy20
  (.seq (emitPpmAnd20 true)
        (emitPpmFlags20 true))))

theorem emitPpmStep20_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 20) (pos : Nat) (hz : ZeroLt20 ρ)
    (h2s : 2 * ρ 12 + 2 ≤ ρ 15)
    (hInm : ρ 14 + ρ 15 ≤ m) (hPm : ρ 19 + (2 * ρ 15 + 8) ≤ m)
    (hVm : ρ 18 < m) (hNbm : ρ 16 + ρ 15 ≤ m) (hKbm : ρ 17 + ρ 15 ≤ m)
    (hDisjInP : ρ 19 + (2 * ρ 15 + 8) ≤ ρ 14 ∨ ρ 14 + ρ 15 ≤ ρ 19)
    (hDisjPV : ρ 18 < ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 18)
    (hDisjPNb : ρ 16 + ρ 15 ≤ ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 16)
    (hDisjPKb : ρ 17 + ρ 15 ≤ ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 17)
    (hDisjInNb : ρ 16 + ρ 15 ≤ ρ 14 ∨ ρ 14 + ρ 15 ≤ ρ 16)
    (hDisjInKb : ρ 17 + ρ 15 ≤ ρ 14 ∨ ρ 14 + ρ 15 < ρ 17) :
    Runs w emitPpmStep20 ρ pos ρ pos (ρ 15 * (1300 * m + 300) + 7000 * m + 4000)
      (encodeQuantumGates (compile m
        (parsePairStepMappedG (ρ 14) (ρ 15) (ρ 12) (ρ 16) (ρ 17) (ρ 18) (ρ 19)))) := by
  have h1 := emitPpmFlags20_spec (m := m) (w := w) false ρ pos hz h2s hInm (by omega)
    (by rcases hDisjInP with h | h <;> omega)
  have h2 := emitPpmAnd20_spec (m := m) (w := w) false ρ pos hz (by omega) (by omega)
  have h3 := emitPpmCopy20_spec (m := m) (w := w) ρ pos hz h2s (by omega) hVm
    (by rcases hDisjPV with h | h <;> omega) hInm (by omega) (by omega)
    (by rcases hDisjInP with h | h <;> omega)
    (by rcases hDisjPNb with h | h <;> omega) (by rcases hDisjInNb with h | h <;> omega)
    (by rcases hDisjPKb with h | h <;> omega) (by rcases hDisjInKb with h | h <;> omega)
  have h4 := emitPpmAnd20_spec (m := m) (w := w) true ρ pos hz (by omega) (by omega)
  have h5 := emitPpmFlags20_spec (m := m) (w := w) true ρ pos hz h2s hInm (by omega)
    (by rcases hDisjInP with h | h <;> omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 h4 h5
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 h5)))
  unfold parsePairStepMappedG parseStepFwdMapped
  simp only [List.reverse_append, enc_app, List.append_assoc]
  refine runs_mono ?_ hseq
  have hm1 : ρ 12 * (192 * m + 40) ≤ ρ 15 * (192 * m + 40) := Nat.mul_le_mul_right _ (by omega)
  have hm2 : (ρ 12 + 3) * (288 * m + 50) ≤ ρ 15 * (288 * m + 50) + 3 * (288 * m + 50) := by
    rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  have htot : 2 * (ρ 15 * (192 * m + 40)) + 3 * (ρ 15 * (288 * m + 50)) ≤ ρ 15 * (1300 * m + 300) := by
    have hA : 2 * (ρ 15 * (192 * m + 40)) = ρ 15 * (384 * m + 80) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (ρ 15), Nat.mul_assoc]; congr 1; omega
    have hB : 3 * (ρ 15 * (288 * m + 50)) = ρ 15 * (864 * m + 150) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 3 (ρ 15), Nat.mul_assoc]; congr 1; omega
    rw [hA, hB, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Range of mapped parse-pair steps `s, s + 1, ..., s + rem - 1`. -/
def parsePairRangeMappedG (inOff n Nb Kb vOut p s : Nat) : Nat → List AG
  | 0 => []
  | rem + 1 => parsePairStepMappedG inOff n s Nb Kb vOut p ++
      parsePairRangeMappedG inOff n Nb Kb vOut p (s + 1) rem

private theorem parsePairRangeMappedG_snoc (inOff n Nb Kb vOut p : Nat) :
    ∀ rem s, parsePairRangeMappedG inOff n Nb Kb vOut p s (rem + 1) =
      parsePairRangeMappedG inOff n Nb Kb vOut p s rem ++
      parsePairStepMappedG inOff n (s + rem) Nb Kb vOut p
  | 0, s => by simp [parsePairRangeMappedG]
  | rem + 1, s => by
    change parsePairStepMappedG inOff n s Nb Kb vOut p ++
      parsePairRangeMappedG inOff n Nb Kb vOut p (s + 1) (rem + 1) = _
    rw [parsePairRangeMappedG_snoc inOff n Nb Kb vOut p rem (s + 1), ← List.append_assoc,
        show s + 1 + rem = s + (rem + 1) by omega]
    rfl

private theorem parsePairRangeMappedG_zero_eq (inOff n Nb Kb vOut p : Nat) :
    ∀ m, parsePairRangeMappedG inOff n Nb Kb vOut p 0 m =
      parsePairLoopMappedG inOff n Nb Kb vOut p m
  | 0 => rfl
  | m + 1 => by
    rw [parsePairRangeMappedG_snoc, parsePairRangeMappedG_zero_eq inOff n Nb Kb vOut p m, Nat.zero_add]
    rfl

/-- Loop `rem` times starting at `s = ρ 12`, incrementing `12` and decrementing `13`. -/
def emitPpmLoop20 : Stmt 20 :=
  .whileNZ 13 (.seq emitPpmStep20 (.seq (.inc 12) (.dec 13)))

theorem emitPpmLoop20_spec {m : Nat} {w : List OutSym}
    (inOff n Nb Kb vOut p : Nat)
    (hInm : inOff + n ≤ m) (hPm : p + (2 * n + 8) ≤ m)
    (hVm : vOut < m) (hNbm : Nb + n ≤ m) (hKbm : Kb + n ≤ m)
    (hDisjInP : p + (2 * n + 8) ≤ inOff ∨ inOff + n ≤ p)
    (hDisjPV : vOut < p ∨ p + (2 * n + 8) ≤ vOut)
    (hDisjPNb : Nb + n ≤ p ∨ p + (2 * n + 8) ≤ Nb)
    (hDisjPKb : Kb + n ≤ p ∨ p + (2 * n + 8) ≤ Kb)
    (hDisjInNb : Nb + n ≤ inOff ∨ inOff + n ≤ Nb)
    (hDisjInKb : Kb + n ≤ inOff ∨ inOff + n < Kb) :
    ∀ (rem s : Nat) (ρ : Regs 20) (pos : Nat),
      ZeroLt20 ρ → ρ 12 = s → ρ 13 = rem →
      ρ 14 = inOff → ρ 15 = n → ρ 16 = Nb → ρ 17 = Kb → ρ 18 = vOut → ρ 19 = p →
      2 * (s + rem) ≤ n →
      Runs w emitPpmLoop20 ρ pos (setR (setR ρ 12 (s + rem)) 13 0) pos
        (rem * (n * (1300 * m + 300) + 7000 * m + 4010) + 2)
        (encodeQuantumGates (compile m (parsePairRangeMappedG inOff n Nb Kb vOut p s rem)))
  | 0, s, ρ, pos, _, hs, hrem, _, _, _, _, _, _, _ => by
    have hEq : setR (setR ρ 12 (s + 0)) 13 0 = ρ := by
      funext i
      by_cases h13 : i.val = 13
      · have : i = 13 := Fin.ext h13; subst this; rw [setR_same, hrem]
      · by_cases h12 : i.val = 12
        · have : i = 12 := Fin.ext h12; subst this; rw [setR21_ne (by decide), setR_same, hs]; omega
        · rw [setR21_ne (by omega), setR21_ne (by omega)]
    rw [hEq]; exact runs_mono (by omega) (runs_whileNZ_zero 13 _ ρ pos hrem)
  | rem + 1, s, ρ, pos, hz, hs, hrem, h14, h15, h16, h17, h18, h19, hbound => by
    have sStep := emitPpmStep20_spec (m := m) (w := w) ρ pos hz
      (by rw [hs, h15]; omega) (by rw [h14, h15]; exact hInm) (by rw [h19, h15]; exact hPm)
      (by rw [h18]; exact hVm) (by rw [h16, h15]; exact hNbm) (by rw [h17, h15]; exact hKbm)
      (by rw [h19, h15, h14]; exact hDisjInP) (by rw [h18, h19, h15]; exact hDisjPV)
      (by rw [h16, h15, h19]; exact hDisjPNb) (by rw [h17, h15, h19]; exact hDisjPKb)
      (by rw [h16, h15, h14]; exact hDisjInNb) (by rw [h17, h15, h14]; exact hDisjInKb)
    rw [h14, h15, hs, h16, h17, h18, h19] at sStep
    have sInc := runs_inc (w := w) 12 ρ pos
    have sDec := runs_dec (w := w) 13 (setR ρ 12 (ρ 12 + 1)) pos
    set ρ1 := setR (setR ρ 12 (ρ 12 + 1)) 13 (setR ρ 12 (ρ 12 + 1) 13 - 1)
    have h1_z : ZeroLt20 ρ1 := fun i hi => by
      dsimp [ρ1]; rw [setR21_ne (by omega), setR21_ne (by omega)]; exact hz i hi
    have h1_12 : ρ1 12 = s + 1 := by dsimp [ρ1]; rw [setR21_ne (by decide), setR_same, hs]
    have h1_13 : ρ1 13 = rem := by dsimp [ρ1]; rw [setR_same, setR21_ne (by decide), hrem]; omega
    have h1_hi : ∀ j : Fin 21, 14 ≤ j.val → ρ1 j = ρ j := fun j hj => by
      dsimp [ρ1]; rw [setR21_ne (by omega), setR21_ne (by omega)]
    have sRest := emitPpmLoop20_spec (m := m) (w := w) inOff n Nb Kb vOut p hInm hPm hVm hNbm hKbm
      hDisjInP hDisjPV hDisjPNb hDisjPKb hDisjInNb hDisjInKb
      rem (s + 1) ρ1 pos h1_z h1_12 h1_13
      (by rw [h1_hi 14 (by decide), h14]) (by rw [h1_hi 15 (by decide), h15])
      (by rw [h1_hi 16 (by decide), h16]) (by rw [h1_hi 17 (by decide), h17])
      (by rw [h1_hi 18 (by decide), h18]) (by rw [h1_hi 19 (by decide), h19]) (by omega)
    have hbody := runs_seq sStep (runs_seq sInc sDec)
    simp only [List.append_nil] at hbody
    have hloop := runs_whileNZ_succ 13 _ (by rw [hrem]; omega) hbody sRest
    have hEq : setR (setR ρ1 12 (s + 1 + rem)) 13 0 = setR (setR ρ 12 (s + (rem + 1))) 13 0 := by
      funext i
      by_cases h13 : i.val = 13
      · have : i = 13 := Fin.ext h13; subst this; simp [setR_same]
      · by_cases h12 : i.val = 12
        · have : i = 12 := Fin.ext h12; subst this; rw [setR21_ne (by decide), setR_same, setR21_ne (by decide), setR_same]; omega
        · dsimp [ρ1]; rw [setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega),
            setR21_ne (by omega), setR21_ne (by omega)]
    rw [hEq, ← enc_app] at hloop
    refine runs_mono ?_ hloop
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- State-preserving `parsePairMappedG` emitter on `Stmt 20`.
    Args in `14=inOff, 15=n, 16=Nb, 17=Kb, 18=vOut, 19=p`; `0..13` and `20` start at `0`. -/
def emitParsePairMapped20 : Stmt 20 :=
  .seq (addCopies 15 0 7 1)
  (.seq (div2Consume 0 13)
  (.seq emitPpmLoop20
        (zeroReg 12)))

theorem emitParsePairMapped20_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 20) (pos : Nat)
    (hz : ZeroLt20 ρ) (h12 : ρ 12 = 0) (h13 : ρ 13 = 0)
    (hInm : ρ 14 + ρ 15 ≤ m) (hPm : ρ 19 + (2 * ρ 15 + 8) ≤ m)
    (hVm : ρ 18 < m) (hNbm : ρ 16 + ρ 15 ≤ m) (hKbm : ρ 17 + ρ 15 ≤ m)
    (hDisjInP : ρ 19 + (2 * ρ 15 + 8) ≤ ρ 14 ∨ ρ 14 + ρ 15 ≤ ρ 19)
    (hDisjPV : ρ 18 < ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 18)
    (hDisjPNb : ρ 16 + ρ 15 ≤ ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 16)
    (hDisjPKb : ρ 17 + ρ 15 ≤ ρ 19 ∨ ρ 19 + (2 * ρ 15 + 8) ≤ ρ 17)
    (hDisjInNb : ρ 16 + ρ 15 ≤ ρ 14 ∨ ρ 14 + ρ 15 ≤ ρ 16)
    (hDisjInKb : ρ 17 + ρ 15 ≤ ρ 14 ∨ ρ 14 + ρ 15 < ρ 17) :
    Runs w emitParsePairMapped20 ρ pos ρ pos
      ((ρ 15 / 2) * (ρ 15 * (1300 * m + 300) + 7000 * m + 4010) + 30 * ρ 15 + 30)
      (encodeQuantumGates (compile m
        (parsePairMappedG (ρ 14) (ρ 15) (ρ 16) (ρ 17) (ρ 18) (ρ 19)))) := by
  have s1 := addCopies_spec (w := w) (k := 20) 15 0 7 (by decide) (by decide) (by decide) 1 ρ pos (hz 7 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 0 (ρ 0 + 1 * ρ 15) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_0 : ρ1 0 = ρ 15 := by rw [hρ1, setR_same, hz 0 (by decide)]; omega
  have s2 := div2Consume_spec (w := w) (k := 20) 0 13 (by decide) (ρ 15) ρ1 pos h1_0
  have h2_eq : setR (setR ρ1 0 0) 13 (ρ1 13 + ρ 15 / 2) = setR ρ 13 (ρ 15 / 2) := by
    funext i
    by_cases h13' : i.val = 13
    · have : i = 13 := Fin.ext h13'; subst this
      rw [setR_same, hρ1, setR21_ne (by decide), h13, setR_same]; omega
    · by_cases h0 : i.val = 0
      · have : i = 0 := Fin.ext h0; subst this; rw [setR21_ne (by decide), setR_same, setR21_ne (by decide), hz 0 (by decide)]
      · rw [setR21_ne (by omega), setR21_ne (by omega), hρ1, setR21_ne (by omega), setR21_ne (by omega)]
  rw [h2_eq] at s2
  set ρ2' := setR ρ 13 (ρ 15 / 2)
  have s3 := emitPpmLoop20_spec (m := m) (w := w) (ρ 14) (ρ 15) (ρ 16) (ρ 17) (ρ 18) (ρ 19)
    hInm hPm hVm hNbm hKbm hDisjInP hDisjPV hDisjPNb hDisjPKb hDisjInNb hDisjInKb
    (ρ 15 / 2) 0 ρ2' pos
    (fun i hi => by dsimp [ρ2']; rw [setR21_ne (by omega)]; exact hz i hi)
    (by dsimp [ρ2']; rw [setR21_ne (by decide), h12])
    (by dsimp [ρ2']; rw [setR_same])
    (by dsimp [ρ2']; rw [setR21_ne (by decide)])
    (by dsimp [ρ2']; rw [setR21_ne (by decide)])
    (by dsimp [ρ2']; rw [setR21_ne (by decide)])
    (by dsimp [ρ2']; rw [setR21_ne (by decide)])
    (by dsimp [ρ2']; rw [setR21_ne (by decide)])
    (by dsimp [ρ2']; rw [setR21_ne (by decide)]) (by omega)
  set ρ3 := setR (setR ρ2' 12 (0 + ρ 15 / 2)) 13 0
  have s4 := zeroReg_spec (w := w) 12 (ρ 15 / 2) ρ3 pos
    (by dsimp [ρ3]; rw [setR21_ne (by decide), setR_same]; omega)
  have hEq : setR ρ3 12 0 = ρ := by
    funext i
    by_cases h12' : i.val = 12
    · have : i = 12 := Fin.ext h12'; subst this; rw [setR_same, h12]
    · by_cases h13' : i.val = 13
      · have : i = 13 := Fin.ext h13'; subst this; dsimp [ρ3]; rw [setR21_ne (by decide), setR_same, h13]
      · dsimp [ρ3, ρ2']; rw [setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega), setR21_ne (by omega)]
  rw [hEq] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append, List.append_nil, parsePairRangeMappedG_zero_eq] at hseq
  exact runs_mono (by omega) hseq

private def patchLoFF {k1 k2 : Nat} (_h : k1 ≤ k2) (ρ : Regs k2) (σ : Regs k1) : Regs k2 :=
  fun j => if hj : j.val < k1 + 1 then σ ⟨j.val, hj⟩ else ρ j

private theorem patchLoFF_lo {k1 k2 : Nat} (h : k1 ≤ k2) (ρ : Regs k2) (σ : Regs k1) (i : Fin (k1 + 1)) :
    patchLoFF h ρ σ (liftRegRS h i) = σ i := by
  unfold patchLoFF liftRegRS; exact dite_eq_left i.isLt

private theorem patchLoFF_patch {k1 k2 : Nat} (h : k1 ≤ k2) (ρ : Regs k2) (σ1 σ2 : Regs k1) :
    patchLoFF h (patchLoFF h ρ σ1) σ2 = patchLoFF h ρ σ2 := by
  funext j; unfold patchLoFF; split <;> rfl

private theorem exec_liftStmtFF {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym} {s : Stmt k1}
    {σ0 σ1 : Regs k1} {p0 p1 c : Nat} {o : List OutSym}
    (ex : Exec w s σ0 p0 σ1 p1 c o) :
    ∀ (ρ : Regs k2), (∀ i : Fin (k1 + 1), ρ (liftRegRS h i) = σ0 i) →
      Exec w (liftStmtRS h s) ρ p0 (patchLoFF h ρ σ1) p1 c o := by
  induction ex with
  | skip σ p =>
    intro ρ hρ
    have hEq : patchLoFF h ρ σ = ρ := by
      funext j; dsimp [patchLoFF]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.skip ρ p
  | inc r σ p =>
    intro ρ hρ
    have hEq : patchLoFF h ρ (setR σ r (σ r + 1)) = setR ρ (liftRegRS h r) (ρ (liftRegRS h r) + 1) := by
      funext j; dsimp only [patchLoFF]; split
      · next hj =>
        by_cases h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) = r
        · have h2 : j = liftRegRS h r := Fin.ext (by simpa [liftRegRS] using congrArg Fin.val h1)
          rw [h1, h2, setR_same, setR_same, hρ r]
        · have h2 : j ≠ liftRegRS h r := fun heq => h1 (Fin.ext (by simpa [liftRegRS] using congrArg Fin.val heq))
          rw [setR_other _ _ h1, setR_other _ _ h2]; exact (hρ ⟨j.val, hj⟩).symm
      · next hj =>
        have h2 : j ≠ liftRegRS h r := Fin.ne_of_val_ne (by dsimp [liftRegRS]; omega)
        rw [setR_other _ _ h2]
    rw [hEq]; exact Exec.inc (liftRegRS h r) ρ p
  | dec r σ p =>
    intro ρ hρ
    have hEq : patchLoFF h ρ (setR σ r (σ r - 1)) = setR ρ (liftRegRS h r) (ρ (liftRegRS h r) - 1) := by
      funext j; dsimp only [patchLoFF]; split
      · next hj =>
        by_cases h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) = r
        · have h2 : j = liftRegRS h r := Fin.ext (by simpa [liftRegRS] using congrArg Fin.val h1)
          rw [h1, h2, setR_same, setR_same, hρ r]
        · have h2 : j ≠ liftRegRS h r := fun heq => h1 (Fin.ext (by simpa [liftRegRS] using congrArg Fin.val heq))
          rw [setR_other _ _ h1, setR_other _ _ h2]; exact (hρ ⟨j.val, hj⟩).symm
      · next hj =>
        have h2 : j ≠ liftRegRS h r := Fin.ne_of_val_ne (by dsimp [liftRegRS]; omega)
        rw [setR_other _ _ h2]
    rw [hEq]; exact Exec.dec (liftRegRS h r) ρ p
  | emit b σ p =>
    intro ρ hρ
    have hEq : patchLoFF h ρ σ = ρ := by
      funext j; dsimp [patchLoFF]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.emit b ρ p
  | adv σ p =>
    intro ρ hρ
    have hEq : patchLoFF h ρ σ = ρ := by
      funext j; dsimp [patchLoFF]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.adv ρ p
  | rewind σ p =>
    intro ρ hρ
    have hEq : patchLoFF h ρ σ = ρ := by
      funext j; dsimp [patchLoFF]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.rewind ρ p
  | ifSymT hb _ ih =>
    intro ρ hρ; exact Exec.ifSymT hb (ih ρ hρ)
  | ifSymF hb _ ih =>
    intro ρ hρ; exact Exec.ifSymF hb (ih ρ hρ)
  | seq _ _ ih1 ih2 =>
    intro ρ hρ
    have e1 := ih1 ρ hρ
    have e2 := ih2 (patchLoFF h ρ _) (patchLoFF_lo h ρ _)
    rw [patchLoFF_patch] at e2
    exact Exec.seq e1 e2
  | ifZT hz _ ih =>
    intro ρ hρ; exact Exec.ifZT (by rw [hρ]; exact hz) (ih ρ hρ)
  | ifZF hnz _ ih =>
    intro ρ hρ; exact Exec.ifZF (by rw [hρ]; exact hnz) (ih ρ hρ)
  | @whileZ _ _ σ _ hz =>
    intro ρ hρ
    have hEq : patchLoFF h ρ σ = ρ := by
      funext j; dsimp [patchLoFF]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.whileZ (by rw [hρ]; exact hz)
  | whileS hnz _ _ ih1 ih2 =>
    intro ρ hρ
    have e1 := ih1 ρ hρ
    have e2 := ih2 (patchLoFF h ρ _) (patchLoFF_lo h ρ _)
    rw [patchLoFF_patch] at e2
    exact Exec.whileS (by rw [hρ]; exact hnz) e1 e2

private theorem runs_liftStmtFF {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym}
    {s : Stmt k1} (ρ : Regs k2) (σ1 : Regs k1) {p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s (fun i => ρ (liftRegRS h i)) p0 σ1 p1 b o) :
    Runs w (liftStmtRS h s) ρ p0 (patchLoFF h ρ σ1) p1 b o := by
  obtain ⟨c, hc, he⟩ := hr
  exact ⟨c, hc, exec_liftStmtFF h he ρ (fun _ => rfl)⟩

private theorem runs_liftStmtFF_preserve {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym}
    {s : Stmt k1} {ρ : Regs k2} {p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s (fun i => ρ (liftRegRS h i)) p0 (fun i => ρ (liftRegRS h i)) p1 b o) :
    Runs w (liftStmtRS h s) ρ p0 ρ p1 b o := by
  obtain ⟨c, hc, he⟩ := hr
  have e' := exec_liftStmtFF h he ρ (fun _ => rfl)
  have hEq : patchLoFF h ρ (fun i => ρ (liftRegRS h i)) = ρ := by
    funext j; dsimp [patchLoFF, liftRegRS]; split <;> rfl
  rw [hEq] at e'
  exact ⟨c, hc, e'⟩

/-! ## Section 4a: `emitLoadRoundOracle85` on `Stmt 85` -/

private abbrev ZeroLt85 (k : Nat) (ρ : Regs 85) : Prop :=
  ∀ i : Fin 86, i.val < k → ρ i = 0

private theorem setR86_ne {ρ : Regs 85} {r i : Fin 86} {v : Nat} (h : i.val ≠ r.val) :
    setR ρ r v i = ρ i := by unfold setR; simp [Fin.ext_iff, h]

private theorem loadCopy_addrs_le {m cOff w' L S : Nat}
    (hcm : cOff + step1WiresNA w' L S ≤ m) :
    (cOff + 2 * L * S + 1) + (w' + kIC w' + 1) ≤ m := by
  unfold step1WiresNA at hcm
  rw [kitSched_length] at hcm
  omega

/-- Step 1 of `emitLoadCopy85`: load `reg 1 = w'` and `reg 3 = cOff + 2*L*S + 1`. -/
def loadLcArgs85 : Stmt 85 :=
  .seq (addCopies 80 1 66 1)
  (.seq (addCopies 79 3 66 1)
  (.seq (addCopies 81 67 66 1)
  (.seq (addMulLoop 67 82 3 66 2)
        (.inc 3))))

theorem loadLcArgs85_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 85) (pos : Nat) (hz : ZeroLt85 74 ρ)
    (hW : ρ 80 ≤ m) (hOff : ρ 79 ≤ m) :
    Runs w loadLcArgs85 ρ pos
      (setR (setR ρ 1 (ρ 80)) 3 (ρ 79 + 2 * ρ 81 * ρ 82 + 1)) pos
      (ρ 81 * (32 * ρ 82 + 50) + 32 * m + 40) [] := by
  have s1 := addCopies_spec (w := w) (k := 85) 80 1 66 (by decide) (by decide) (by decide) 1 ρ pos (hz 66 (by decide))
  set ρ1 := setR ρ 1 (ρ 1 + 1 * ρ 80)
  have s2 := addCopies_spec (w := w) (k := 85) 79 3 66 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by dsimp [ρ1]; rw [setR86_ne (by decide)]; exact hz 66 (by decide))
  set ρ2 := setR ρ1 3 (ρ1 3 + 1 * ρ1 79)
  have s3 := addCopies_spec (w := w) (k := 85) 81 67 66 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by dsimp [ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide)]; exact hz 66 (by decide))
  set ρ3 := setR ρ2 67 (ρ2 67 + 1 * ρ2 81)
  have h3_67 : ρ3 67 = ρ 81 := by
    dsimp [ρ3, ρ2, ρ1]; rw [setR_same, setR86_ne (by decide), setR86_ne (by decide), hz 67 (by decide),
      setR86_ne (by decide), setR86_ne (by decide)]; omega
  have h3_82 : ρ3 82 = ρ 82 := by
    dsimp [ρ3, ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide)]
  have h3_66 : ρ3 66 = 0 := by
    dsimp [ρ3, ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide)]; exact hz 66 (by decide)
  have s4 := addMulLoop_spec (w := w) (k := 85) 67 82 3 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    2 (ρ 81) ρ3 pos h3_67 h3_66
  set ρ4 := setR (setR ρ3 67 0) 3 (ρ3 3 + 2 * ρ 81 * ρ3 82)
  have s5 := runs_inc (w := w) 3 ρ4 pos
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append] at hseq
  have hEq : setR ρ4 3 (ρ4 3 + 1) = setR (setR ρ 1 (ρ 80)) 3 (ρ 79 + 2 * ρ 81 * ρ 82 + 1) := by
    funext i
    by_cases h3 : i.val = 3
    · have : i = 3 := Fin.ext h3; subst this
      dsimp [ρ4, ρ3, ρ2, ρ1]
      rw [setR_same, setR_same, setR86_ne (by decide), setR_same,
          setR86_ne (by decide), setR86_ne (by decide), hz 3 (by decide), setR_same]
      rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide)]; omega
    · by_cases h1 : i.val = 1
      · have : i = 1 := Fin.ext h1; subst this
        dsimp [ρ4, ρ3, ρ2, ρ1]
        rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide),
            setR86_ne (by decide), setR_same, hz 1 (by decide), setR86_ne (by decide), setR_same]; omega
      · by_cases h67 : i.val = 67
        · have : i = 67 := Fin.ext h67; subst this
          dsimp [ρ4]
          rw [setR86_ne (by decide), setR86_ne (by decide), setR_same, setR86_ne (by decide), setR86_ne (by decide), hz 67 (by decide)]
        · dsimp [ρ4, ρ3, ρ2, ρ1]
          rw [setR86_ne h3, setR86_ne h3, setR86_ne h67, setR86_ne h67, setR86_ne h3, setR86_ne h1,
              setR86_ne h3, setR86_ne h1]
  rw [hEq] at hseq
  have h1_79 : ρ1 79 = ρ 79 := by dsimp [ρ1]; rw [setR86_ne (by decide)]
  have h2_81 : ρ2 81 = ρ 81 := by dsimp [ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide)]
  rw [h1_79, h2_81, h3_82] at hseq
  refine runs_mono ?_ hseq
  have hL50 : 16 * ρ 81 + ρ 81 * (2 * (16 * ρ 82 + 10) + 10) ≤ ρ 81 * (32 * ρ 82 + 50) := by
    have : 16 * ρ 81 + ρ 81 * (2 * (16 * ρ 82 + 10) + 10) = ρ 81 * (32 * ρ 82 + 46) := by
      rw [Nat.mul_comm 16 (ρ 81), ← Nat.mul_add]; congr 1; omega
    rw [this]; exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Emit `loadCopyG MsBase cOff w' L S` and advance `cOff` by `stepW`.
    Args: `77=MsBase, 79=cOff, 80=w', 81=L, 82=S, 83=stepW`. -/
def emitLoadCopy85 : Stmt 85 :=
  .seq loadLcArgs85
  (.seq (liftStmtRS (by decide : 49 ≤ 85) loadICAddrs49)
  (.seq (emitQX 11 66 67 68 69)
  (.seq (addCopies 77 66 69 1)
  (.seq (addCopies 4 67 69 1)
  (.seq (addLin 80 68 69 1 1)
  (.seq (emitCopyG 68 66 67 69 70 71 72)
  (.seq (zeroReg 66)
  (.seq (zeroReg 67)
  (.seq (liftStmtRS (by decide : 49 ≤ 85) zeroICAddrs49)
  (.seq (zeroReg 1)
  (.seq (zeroReg 3)
        (addCopies 83 79 66 1))))))))))))

theorem emitLoadCopy85_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 85) (pos : Nat) (hz : ZeroLt85 74 ρ)
    (hWpos : 1 ≤ ρ 80)
    (hMs : ρ 77 + (ρ 80 + 1) ≤ m)
    (hStep : ρ 83 = step1WiresNA (ρ 80) (ρ 81) (ρ 82))
    (hcm : ρ 79 + step1WiresNA (ρ 80) (ρ 81) (ρ 82) ≤ m)
    (hDisj : ρ 77 + (ρ 80 + 1) ≤ ρ 79 ∨ ρ 79 + step1WiresNA (ρ 80) (ρ 81) (ρ 82) ≤ ρ 77) :
    Runs w emitLoadCopy85 ρ pos (setR ρ 79 (ρ 79 + step1WiresNA (ρ 80) (ρ 81) (ρ 82))) pos
      ((ρ 80 + 1) * (496 * (ρ 80 + 1) + 288 * m + 350) + ρ 81 * (32 * ρ 82 + 50) + 2100 * m + 1400)
      (encodeQuantumGates (compile m (loadCopyG (ρ 77) (ρ 79) (ρ 80) (ρ 81) (ρ 82)))) := by
  have hbase_m : (ρ 79 + 2 * ρ 81 * ρ 82 + 1) + (ρ 80 + kIC (ρ 80) + 1) ≤ m :=
    loadCopy_addrs_le hcm
  have s1 := loadLcArgs85_spec (m := m) (w := w) ρ pos hz (by omega) (by omega)
  set base := ρ 79 + 2 * ρ 81 * ρ 82 + 1
  set ρ1 := setR (setR ρ 1 (ρ 80)) 3 base
  have h1_49 : ∀ i : Fin 50, 4 ≤ i.val → ρ1 (liftRegRS (by decide : 49 ≤ 85) i) = 0 := by
    intro i hi; dsimp [ρ1, liftRegRS]
    rw [setR86_ne (by change i.val ≠ 3; omega), setR86_ne (by change i.val ≠ 1; omega)]; exact hz _ (by change i.val < 74; omega)
  obtain ⟨σ2, hF2, hz2, s2_raw⟩ := loadICAddrs49_spec (m := m) (w := w) 0 (ρ 80) base
    (fun i => ρ1 (liftRegRS (by decide : 49 ≤ 85) i)) pos
    (by change ρ1 0 = 0; dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide)]; exact hz 0 (by decide))
    (by change ρ1 1 = ρ 80; dsimp [ρ1]; rw [setR86_ne (by decide), setR_same])
    (by change ρ1 2 = 0; dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide)]; exact hz 2 (by decide))
    (by change ρ1 3 = base; dsimp [ρ1]; rw [setR_same])
    h1_49 hWpos hbase_m
  have s2 := runs_liftStmtFF (by decide : 49 ≤ 85) ρ1 σ2 s2_raw
  set ρ2 : Regs 85 := patchLoFF (by decide : 49 ≤ 85) ρ1 σ2
  have h2_hi : ∀ i : Fin 86, 50 ≤ i.val → ρ2 i = ρ i := by
    intro i hi; dsimp [ρ2, patchLoFF]; rw [dite_eq_right (by omega)]
    dsimp [ρ1]; rw [setR86_ne (by omega), setR86_ne (by omega)]
  have h2_11 : ρ2 11 = base + icData (ρ 80) := by
    dsimp [ρ2, patchLoFF]; rw [dite_eq_left (by decide)]; exact hF2.2.2.2.2.2.2.2.2.2.2.2
  have h2_4 : ρ2 4 = base + icNr (ρ 80) := by
    dsimp [ρ2, patchLoFF]; rw [dite_eq_left (by decide)]; exact hF2.2.2.2.2.1
  have h2_z66 : ∀ i : Fin 86, 50 ≤ i.val → i.val < 74 → ρ2 i = 0 := by
    intro i h1 h2; rw [h2_hi i h1]; exact hz i h2
  have h11_m : ρ2 11 < m := by rw [h2_11]; unfold icData kIC at *; omega
  have h4_m : ρ2 4 + (ρ 80 + 1) ≤ m := by rw [h2_4]; unfold icNr kIC at *; omega
  have s3 := emitQX_ag (m := m) (w := w) (k := 85) 11 66 67 68 69
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 pos (h2_z66 66 (by decide) (by decide)) (h2_z66 67 (by decide) (by decide))
    (h2_z66 68 (by decide) (by decide)) (h2_z66 69 (by decide) (by decide)) h11_m
  have s4 := addCopies_spec (w := w) (k := 85) 77 66 69 (by decide) (by decide) (by decide) 1 ρ2 pos (h2_z66 69 (by decide) (by decide))
  set ρ4 := setR ρ2 66 (ρ2 66 + 1 * ρ2 77)
  have s5 := addCopies_spec (w := w) (k := 85) 4 67 69 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by dsimp [ρ4]; rw [setR86_ne (by decide)]; exact h2_z66 69 (by decide) (by decide))
  set ρ5 := setR ρ4 67 (ρ4 67 + 1 * ρ4 4)
  have s6 := addLin_spec (w := w) (k := 85) 80 68 69 (by decide) (by decide) (by decide) 1 1 ρ5 pos
    (by dsimp [ρ5, ρ4]; rw [setR86_ne (by decide), setR86_ne (by decide)]; exact h2_z66 69 (by decide) (by decide))
  set ρ6 := setR ρ5 68 (ρ5 68 + 1 * ρ5 80 + 1)
  have h6_66 : ρ6 66 = ρ 77 := by
    dsimp [ρ6, ρ5, ρ4]; rw [setR86_ne (by decide), setR86_ne (by decide), setR_same,
      h2_z66 66 (by decide) (by decide), h2_hi 77 (by decide)]; omega
  have h6_67 : ρ6 67 = base + icNr (ρ 80) := by
    dsimp [ρ6, ρ5, ρ4]; rw [setR86_ne (by decide), setR_same, setR86_ne (by decide), setR86_ne (by decide),
      h2_z66 67 (by decide) (by decide), h2_4]; omega
  have h6_68 : ρ6 68 = ρ 80 + 1 := by
    dsimp [ρ6, ρ5, ρ4]; rw [setR_same, setR86_ne (by decide), setR86_ne (by decide),
      h2_z66 68 (by decide) (by decide), setR86_ne (by decide), setR86_ne (by decide), h2_hi 80 (by decide)]; omega
  have h6_z : ∀ r : Fin 86, 69 ≤ r.val → r.val < 74 → ρ6 r = 0 := by
    intro r h1 h2; dsimp [ρ6, ρ5, ρ4]
    rw [setR86_ne (by omega), setR86_ne (by omega), setR86_ne (by omega)]; exact h2_z66 r (by omega) h2
  have hMsNeNr : ρ 77 ≠ base + icNr (ρ 80) := by
    rcases hDisj with h | h
    · dsimp [base]; omega
    · have : base + icNr (ρ 80) < ρ 79 + step1WiresNA (ρ 80) (ρ 81) (ρ 82) := by
        dsimp [base]; unfold step1WiresNA icNr; rw [kitSched_length]; omega
      omega
  have s7 := emitCopyG_spec (m := m) (w := w) (k := 85) 68 66 67 69 70 71 72
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (ρ 80 + 1) (ρ 77) (base + icNr (ρ 80)) hMs (by rw [← h2_4]; exact h4_m) hMsNeNr ρ6 pos
    h6_68 h6_66 h6_67 (h6_z 69 (by decide) (by decide)) (h6_z 70 (by decide) (by decide))
    (h6_z 71 (by decide) (by decide)) (h6_z 72 (by decide) (by decide))
  set ρ7 := setR (setR (setR ρ6 66 (ρ 77 + (ρ 80 + 1))) 67 (base + icNr (ρ 80) + (ρ 80 + 1))) 68 0
  have s8 := zeroReg_spec (w := w) 66 (ρ 77 + (ρ 80 + 1)) ρ7 pos
    (by dsimp [ρ7]; rw [setR86_ne (by decide), setR86_ne (by decide), setR_same])
  set ρ8 := setR ρ7 66 0
  have s9 := zeroReg_spec (w := w) 67 (base + icNr (ρ 80) + (ρ 80 + 1)) ρ8 pos
    (by dsimp [ρ8, ρ7]; rw [setR86_ne (by decide), setR86_ne (by decide), setR_same])
  have h9Eq : setR ρ8 67 0 = ρ2 := by
    funext i
    by_cases h67 : i.val = 67
    · have : i = 67 := Fin.ext h67; subst this; rw [setR_same, h2_z66 67 (by decide) (by decide)]
    · by_cases h66 : i.val = 66
      · have : i = 66 := Fin.ext h66; subst this; dsimp [ρ8]; rw [setR86_ne (by decide), setR_same, h2_z66 66 (by decide) (by decide)]
      · by_cases h68 : i.val = 68
        · have : i = 68 := Fin.ext h68; subst this; dsimp [ρ8, ρ7]
          rw [setR86_ne (by decide), setR86_ne (by decide), setR_same, h2_z66 68 (by decide) (by decide)]
        · dsimp [ρ8, ρ7, ρ6, ρ5, ρ4]
          rw [setR86_ne h67, setR86_ne h66, setR86_ne h68, setR86_ne h67, setR86_ne h66,
              setR86_ne h68, setR86_ne h67, setR86_ne h66]
  rw [h9Eq] at s9
  have s10_raw := zeroICAddrs49_spec (m := m) (w := w) 0 (ρ 80) base σ2
    (fun i => ρ1 (liftRegRS (by decide : 49 ≤ 85) i)) pos hF2 hz2
    (by change ρ1 0 = 0; dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide)]; exact hz 0 (by decide))
    (by change ρ1 1 = ρ 80; dsimp [ρ1]; rw [setR86_ne (by decide), setR_same])
    (by change ρ1 2 = 0; dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide)]; exact hz 2 (by decide))
    (by change ρ1 3 = base; dsimp [ρ1]; rw [setR_same])
    h1_49 hWpos hbase_m
  have s10 := runs_liftStmtFF (by decide : 49 ≤ 85) ρ2 (fun i => ρ1 (liftRegRS (by decide : 49 ≤ 85) i))
    (by
      have h2eq : (fun i : Fin 50 => ρ2 (liftRegRS (by decide : 49 ≤ 85) i)) = σ2 := by
        funext i; exact patchLoFF_lo (by decide : 49 ≤ 85) ρ1 σ2 i
      rw [h2eq]; exact s10_raw)
  have h10Eq : patchLoFF (by decide : 49 ≤ 85) ρ2 (fun i => ρ1 (liftRegRS (by decide : 49 ≤ 85) i)) = ρ1 := by
    funext i; dsimp [patchLoFF, ρ2, liftRegRS]; split <;> rfl
  rw [h10Eq] at s10
  have s11 := zeroReg_spec (w := w) 1 (ρ 80) ρ1 pos (by dsimp [ρ1]; rw [setR86_ne (by decide), setR_same])
  set ρ11 := setR ρ1 1 0
  have s12 := zeroReg_spec (w := w) 3 base ρ11 pos (by dsimp [ρ11, ρ1]; rw [setR86_ne (by decide), setR_same])
  have h12Eq : setR ρ11 3 0 = ρ := by
    funext i
    by_cases h3 : i.val = 3
    · have : i = 3 := Fin.ext h3; subst this; rw [setR_same, hz 3 (by decide)]
    · by_cases h1 : i.val = 1
      · have : i = 1 := Fin.ext h1; subst this; dsimp [ρ11]; rw [setR86_ne (by decide), setR_same, hz 1 (by decide)]
      · dsimp [ρ11, ρ1]; rw [setR86_ne h3, setR86_ne h1, setR86_ne h3, setR86_ne h1]
  rw [h12Eq] at s12
  have s13 := addCopies_spec (w := w) (k := 85) 83 79 66 (by decide) (by decide) (by decide) 1 ρ pos (hz 66 (by decide))
  have h13Eq : setR ρ 79 (ρ 79 + 1 * ρ 83) = setR ρ 79 (ρ 79 + step1WiresNA (ρ 80) (ρ 81) (ρ 82)) := by
    rw [hStep, Nat.one_mul]
  rw [h13Eq] at s13
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 s13)))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout : encodeQuantumGates (compile m [AG.x (ρ2 11)]) ++
      encodeQuantumGates (compile m (copyG (ρ 77) (base + icNr (ρ 80)) (ρ 80 + 1))) =
      encodeQuantumGates (compile m (loadCopyG (ρ 77) (ρ 79) (ρ 80) (ρ 81) (ρ 82))) := by
    rw [h2_11, ← enc_app]; unfold loadCopyG; dsimp only [base]; rw [kitSched_length]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have h2_77 : ρ2 77 = ρ 77 := h2_hi 77 (by decide)
  have h4_4 : ρ4 4 = base + icNr (ρ 80) := by dsimp [ρ4]; rw [setR86_ne (by decide), h2_4]
  have h5_80 : ρ5 80 = ρ 80 := by dsimp [ρ5, ρ4]; rw [setR86_ne (by decide), setR86_ne (by decide), h2_hi 80 (by decide)]
  rw [h2_77, h4_4, h5_80, h2_11, hStep]
  have hcopy_le : (ρ 80 + 1) * (96 * (ρ 77 + (ρ 80 + 1)) + 96 * (base + icNr (ρ 80) + (ρ 80 + 1)) + 27) ≤
      (ρ 80 + 1) * (192 * m + 27) :=
    Nat.mul_le_mul_left _ (by have h4' : base + icNr (ρ 80) + (ρ 80 + 1) ≤ m := by rw [← h2_4]; exact h4_m
                              omega)
  have hWmul : (ρ 80 + 1) * (496 * (ρ 80 + 1) + 96 * m + 304) + (ρ 80 + 1) * (192 * m + 27) ≤
      (ρ 80 + 1) * (496 * (ρ 80 + 1) + 288 * m + 350) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hNr_le : base + icNr (ρ 80) ≤ m := by
    have h4' : base + icNr (ρ 80) + (ρ 80 + 1) ≤ m := by rw [← h2_4]; exact h4_m
    omega
  have hData_le : base + icData (ρ 80) ≤ m := by rw [← h2_11]; omega
  omega

/-- Emit `loadBlockG MsBase bOff w' L S K` and advance `79` from `bOff` to `bOff + K * step1WiresNA w' L S`.
    Args: `77=MsBase, 79=bOff, 80=w', 81=L, 82=S, 83=stepW, 84=K`. Zeroes `84`. -/
def emitLoadBlock85 : Stmt 85 :=
  .whileNZ 84 (.seq emitLoadCopy85 (.dec 84))

theorem emitLoadBlock85_spec {m : Nat} {w : List OutSym}
    (MsBase w' L S : Nat) (hWpos : 1 ≤ w') (hMs : MsBase + (w' + 1) ≤ m) :
    ∀ (K bOff : Nat) (ρ : Regs 85) (pos : Nat),
      ZeroLt85 74 ρ →
      ρ 77 = MsBase → ρ 79 = bOff → ρ 80 = w' → ρ 81 = L → ρ 82 = S →
      ρ 83 = step1WiresNA w' L S → ρ 84 = K →
      bOff + K * step1WiresNA w' L S ≤ m →
      (MsBase + (w' + 1) ≤ bOff ∨ bOff + K * step1WiresNA w' L S ≤ MsBase) →
      Runs w emitLoadBlock85 ρ pos
        (setR (setR ρ 79 (bOff + K * step1WiresNA w' L S)) 84 0) pos
        (K * ((w' + 1) * (496 * (w' + 1) + 288 * m + 350) + L * (32 * S + 50) + 2100 * m + 1410) + 2)
        (encodeQuantumGates (compile m (loadBlockG MsBase bOff w' L S K)))
  | 0, bOff, ρ, pos, _, _, h79, _, _, _, _, h84, _, _ => by
    have hEq : setR (setR ρ 79 (bOff + 0 * step1WiresNA w' L S)) 84 0 = ρ := by
      funext i
      by_cases h84' : i.val = 84
      · have : i = 84 := Fin.ext h84'; subst this; rw [setR_same, h84]
      · by_cases h79' : i.val = 79
        · have : i = 79 := Fin.ext h79'; subst this; rw [setR86_ne (by decide), setR_same, h79]; omega
        · rw [setR86_ne h84', setR86_ne h79']
    rw [hEq]
    simpa [emitLoadBlock85, loadBlockG, compile, encodeQuantumGates] using
      (runs_whileNZ_zero (w := w) 84 (.seq emitLoadCopy85 (.dec 84)) ρ pos h84)
  | K + 1, bOff, ρ, pos, hz, h77, h79, h80, h81, h82, h83, h84, hbm, hDisj => by
    have hstep_le : bOff + step1WiresNA w' L S ≤ bOff + (K + 1) * step1WiresNA w' L S := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hCopyDisj : MsBase + (w' + 1) ≤ bOff ∨ bOff + step1WiresNA w' L S ≤ MsBase := by
      rcases hDisj with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have s1 := emitLoadCopy85_spec (m := m) (w := w) ρ pos hz
      (by rw [h80]; exact hWpos) (by rw [h77, h80]; exact hMs)
      (by rw [h80, h81, h82]; exact h83) (by rw [h79, h80, h81, h82]; omega)
      (by rw [h77, h79, h80, h81, h82]; exact hCopyDisj)
    rw [h77, h79, h80, h81, h82] at s1
    set ρ1 := setR ρ 79 (bOff + step1WiresNA w' L S)
    have s2 := runs_dec (w := w) 84 ρ1 pos
    set ρ2 := setR ρ1 84 (ρ1 84 - 1)
    have h2_z : ZeroLt85 74 ρ2 := by
      intro i hi; dsimp [ρ2, ρ1]; rw [setR86_ne (by omega), setR86_ne (by omega)]; exact hz i hi
    have h2_84 : ρ2 84 = K := by
      dsimp [ρ2, ρ1]; rw [setR_same, setR86_ne (by decide), h84]; omega
    have h2_79 : ρ2 79 = bOff + step1WiresNA w' L S := by
      dsimp [ρ2, ρ1]; rw [setR86_ne (by decide), setR_same]
    have hRestBm : bOff + step1WiresNA w' L S + K * step1WiresNA w' L S ≤ m := by
      rw [Nat.add_mul, Nat.one_mul] at hbm; omega
    have hRestDisj : MsBase + (w' + 1) ≤ bOff + step1WiresNA w' L S ∨
        bOff + step1WiresNA w' L S + K * step1WiresNA w' L S ≤ MsBase := by
      rcases hDisj with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by rw [Nat.add_mul, Nat.one_mul] at h; omega)
    have sRest := emitLoadBlock85_spec (m := m) (w := w) MsBase w' L S hWpos hMs
      K (bOff + step1WiresNA w' L S) ρ2 pos h2_z
      (by dsimp [ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), h77])
      h2_79
      (by dsimp [ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), h80])
      (by dsimp [ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), h81])
      (by dsimp [ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), h82])
      (by dsimp [ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), h83])
      h2_84 hRestBm hRestDisj
    have hbody := runs_seq s1 s2
    simp only [List.append_nil] at hbody
    have hloop := runs_whileNZ_succ 84 _ (by rw [h84]; omega) hbody sRest
    have hEq : setR (setR ρ2 79 (bOff + step1WiresNA w' L S + K * step1WiresNA w' L S)) 84 0 =
        setR (setR ρ 79 (bOff + (K + 1) * step1WiresNA w' L S)) 84 0 := by
      funext i
      by_cases h84' : i.val = 84
      · have : i = 84 := Fin.ext h84'; subst this; simp [setR_same]
      · by_cases h79' : i.val = 79
        · have : i = 79 := Fin.ext h79'; subst this
          rw [setR86_ne (by decide), setR_same, setR86_ne (by decide), setR_same, Nat.add_mul, Nat.one_mul]; omega
        · dsimp [ρ2, ρ1]
          rw [setR86_ne h84', setR86_ne h79', setR86_ne h84', setR86_ne h79', setR86_ne h84', setR86_ne h79']
    rw [hEq, ← enc_app] at hloop
    refine runs_mono ?_ hloop
    rw [Nat.add_mul K 1, Nat.one_mul]; omega

/-- Load `81 = sweepL w'`, `83 = step1WiresNA w' (sweepL w') S`, and `84 = sweepKR n w'`
    from `80 = w'`, `82 = S`, `75 = 15 * ampR n`. -/
def loadSweepStepArgs85 : Stmt 85 :=
  .seq (addLin 80 81 66 2 1)
  (.seq (addCopies 80 50 66 1)
  (.seq (addCopies 81 51 66 1)
  (.seq (addCopies 82 52 66 1)
  (.seq (liftStmtRS (by decide : 65 ≤ 85) loadStep1Wires65)
  (.seq (addCopies 61 83 66 1)
  (.seq (zeroReg 50)
  (.seq (zeroReg 51)
  (.seq (zeroReg 52)
  (.seq (zeroReg 61)
  (.seq (addCopies 80 67 66 1)
        (addMulLoop 67 75 84 66 1)))))))))))

theorem loadSweepStepArgs85_spec {m : Nat} {w : List OutSym}
    (n w' : Nat) (ρ : Regs 85) (pos : Nat) (hz : ZeroLt85 74 ρ)
    (h75 : ρ 75 = 15 * ampR n) (h80 : ρ 80 = w') (h82 : ρ 82 = sweepS n)
    (h81 : ρ 81 = 0) (h83 : ρ 83 = 0) (h84 : ρ 84 = 0)
    (hWpos : 1 ≤ w') (hStepM : step1WiresNA w' (sweepL w') (sweepS n) ≤ m)
    (hSm : sweepS n ≤ m) (hLm : sweepL w' ≤ m) :
    Runs w loadSweepStepArgs85 ρ pos
      (setR (setR (setR ρ 81 (sweepL w')) 83 (step1WiresNA w' (sweepL w') (sweepS n))) 84 (sweepKR n w')) pos
      ((w' + 1) * (496 * (w' + 1) + 96 * m + 304) + sweepL w' * (32 * sweepS n + 30) +
        w' * (16 * (15 * ampR n) + 20) + 2000 * m + 1200) [] := by
  have hWm : w' ≤ m := by unfold sweepL at hLm; omega
  have hLle : sweepL w' ≤ jBudget w' + 1 := by unfold sweepL jBudget; omega
  have s1 := addLin_spec (w := w) (k := 85) 80 81 66 (by decide) (by decide) (by decide) 2 1 ρ pos (hz 66 (by decide))
  set ρ1 := setR ρ 81 (ρ 81 + 2 * ρ 80 + 1)
  have h1_81 : ρ1 81 = sweepL w' := by dsimp [ρ1]; rw [setR_same, h81, h80]; unfold sweepL; omega
  have s2 := addCopies_spec (w := w) (k := 85) 80 50 66 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by dsimp [ρ1]; rw [setR86_ne (by decide)]; exact hz 66 (by decide))
  set ρ2 := setR ρ1 50 (ρ1 50 + 1 * ρ1 80)
  have s3 := addCopies_spec (w := w) (k := 85) 81 51 66 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by dsimp [ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide)]; exact hz 66 (by decide))
  set ρ3 := setR ρ2 51 (ρ2 51 + 1 * ρ2 81)
  have s4 := addCopies_spec (w := w) (k := 85) 82 52 66 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide)]; exact hz 66 (by decide))
  set ρ4 := setR ρ3 52 (ρ3 52 + 1 * ρ3 82)
  have h4_50 : ρ4 50 = w' := by
    dsimp [ρ4, ρ3, ρ2, ρ1]
    rw [setR86_ne (by decide), setR86_ne (by decide), setR_same, setR86_ne (by decide), hz 50 (by decide),
        setR86_ne (by decide), h80]; omega
  have h4_51 : ρ4 51 = sweepL w' := by
    dsimp [ρ4, ρ3, ρ2]; rw [setR86_ne (by decide), setR_same, setR86_ne (by decide)]
    have h1_51 : ρ1 51 = 0 := by dsimp [ρ1]; rw [setR86_ne (by decide)]; exact hz 51 (by decide)
    rw [h1_51, setR86_ne (by decide), h1_81]; omega
  have h4_52 : ρ4 52 = sweepS n := by
    dsimp [ρ4, ρ3, ρ2, ρ1]
    rw [setR_same, setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), hz 52 (by decide),
        setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h82]; omega
  have h4_z50 : ∀ i : Fin 66, i.val < 50 → ρ4 (liftRegRS (by decide : 65 ≤ 85) i) = 0 := by
    intro i hi; dsimp [ρ4, ρ3, ρ2, ρ1, liftRegRS]
    rw [setR86_ne (by change i.val ≠ 52; omega), setR86_ne (by change i.val ≠ 51; omega),
        setR86_ne (by change i.val ≠ 50; omega), setR86_ne (by change i.val ≠ 81; omega)]
    exact hz _ (by change i.val < 74; omega)
  have h4_61 : ρ4 (liftRegRS (by decide : 65 ≤ 85) 61) = 0 := by
    change ρ4 61 = 0; dsimp [ρ4, ρ3, ρ2, ρ1]
    rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide)]
    exact hz 61 (by decide)
  have s5_raw := loadStep1Wires65_spec (m := m) (w := w) w' (sweepL w') (sweepS n)
    (fun i => ρ4 (liftRegRS (by decide : 65 ≤ 85) i)) pos h4_z50 h4_50 h4_51 h4_52 h4_61 hWpos hLle hStepM
  have s5 := runs_liftStmtFF (by decide : 65 ≤ 85) ρ4 _ s5_raw
  set ρ5 := patchLoFF (by decide : 65 ≤ 85) ρ4 (setR (fun i => ρ4 (liftRegRS (by decide : 65 ≤ 85) i)) 61 (step1WiresNA w' (sweepL w') (sweepS n)))
  have h5Eq : ρ5 = setR ρ4 61 (step1WiresNA w' (sweepL w') (sweepS n)) := by
    funext i
    dsimp [ρ5, patchLoFF]
    by_cases h61 : i.val = 61
    · have : i = 61 := Fin.ext h61; subst this; rw [dite_eq_left (by decide), setR_same]; exact setR_same _ 61 _
    · rw [setR86_ne h61]
      split
      · next hi =>
        rw [setR_other _ _ (Fin.ne_of_val_ne (by exact h61))]; rfl
      · rfl
  rw [h5Eq] at s5
  set ρ5' := setR ρ4 61 (step1WiresNA w' (sweepL w') (sweepS n))
  have s6 := addCopies_spec (w := w) (k := 85) 61 83 66 (by decide) (by decide) (by decide) 1 ρ5' pos
    (by dsimp [ρ5', ρ4, ρ3, ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide)]; exact hz 66 (by decide))
  set ρ6 := setR ρ5' 83 (ρ5' 83 + 1 * ρ5' 61)
  have s7 := zeroReg_spec (w := w) 50 w' ρ6 pos
    (by dsimp [ρ6, ρ5']; rw [setR86_ne (by decide), setR86_ne (by decide), h4_50])
  set ρ7 := setR ρ6 50 0
  have s8 := zeroReg_spec (w := w) 51 (sweepL w') ρ7 pos
    (by dsimp [ρ7, ρ6, ρ5']; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h4_51])
  set ρ8 := setR ρ7 51 0
  have s9 := zeroReg_spec (w := w) 52 (sweepS n) ρ8 pos
    (by dsimp [ρ8, ρ7, ρ6, ρ5']; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h4_52])
  set ρ9 := setR ρ8 52 0
  have s10 := zeroReg_spec (w := w) 61 (step1WiresNA w' (sweepL w') (sweepS n)) ρ9 pos
    (by dsimp [ρ9, ρ8, ρ7, ρ6, ρ5']; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same])
  set ρ10 := setR ρ9 61 0
  have h10Eq : ρ10 = setR (setR ρ 81 (sweepL w')) 83 (step1WiresNA w' (sweepL w') (sweepS n)) := by
    funext i
    by_cases h83' : i.val = 83
    · have : i = 83 := Fin.ext h83'; subst this
      dsimp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5', ρ4, ρ3, ρ2, ρ1]
      rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide),
          setR_same, setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide),
          setR86_ne (by decide), setR86_ne (by decide), h83, setR_same, setR_same]; omega
    · by_cases h81' : i.val = 81
      · have : i = 81 := Fin.ext h81'; subst this
        dsimp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5', ρ4, ρ3, ρ2]
        rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide),
            setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide),
            setR86_ne (by decide), h1_81, setR86_ne (by decide), setR_same]
      · by_cases h61' : i.val = 61
        · have : i = 61 := Fin.ext h61'; subst this; dsimp [ρ10]; rw [setR_same, setR86_ne (by decide), setR86_ne (by decide), hz 61 (by decide)]
        · by_cases h52' : i.val = 52
          · have : i = 52 := Fin.ext h52'; subst this; dsimp [ρ10, ρ9]; rw [setR86_ne (by decide), setR_same, setR86_ne (by decide), setR86_ne (by decide), hz 52 (by decide)]
          · by_cases h51' : i.val = 51
            · have : i = 51 := Fin.ext h51'; subst this; dsimp [ρ10, ρ9, ρ8]; rw [setR86_ne (by decide), setR86_ne (by decide), setR_same, setR86_ne (by decide), setR86_ne (by decide), hz 51 (by decide)]
            · by_cases h50' : i.val = 50
              · have : i = 50 := Fin.ext h50'; subst this; dsimp [ρ10, ρ9, ρ8, ρ7]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same, setR86_ne (by decide), setR86_ne (by decide), hz 50 (by decide)]
              · dsimp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5', ρ4, ρ3, ρ2, ρ1]
                rw [setR86_ne h61', setR86_ne h52', setR86_ne h51', setR86_ne h50', setR86_ne h83',
                    setR86_ne h61', setR86_ne h52', setR86_ne h51', setR86_ne h50', setR86_ne h81',
                    setR86_ne h83', setR86_ne h81']
  rw [h10Eq] at s10
  set ρ10' := setR (setR ρ 81 (sweepL w')) 83 (step1WiresNA w' (sweepL w') (sweepS n))
  have s11 := addCopies_spec (w := w) (k := 85) 80 67 66 (by decide) (by decide) (by decide) 1 ρ10' pos
    (by dsimp [ρ10']; rw [setR86_ne (by decide), setR86_ne (by decide)]; exact hz 66 (by decide))
  set ρ11 := setR ρ10' 67 (ρ10' 67 + 1 * ρ10' 80)
  have h11_67 : ρ11 67 = w' := by
    dsimp [ρ11, ρ10']; rw [setR_same, setR86_ne (by decide), setR86_ne (by decide), hz 67 (by decide),
      setR86_ne (by decide), setR86_ne (by decide), h80]; omega
  have h11_75 : ρ11 75 = 15 * ampR n := by
    dsimp [ρ11, ρ10']; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h75]
  have s12 := addMulLoop_spec (w := w) (k := 85) 67 75 84 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    1 w' ρ11 pos h11_67
    (by dsimp [ρ11, ρ10']; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide)]; exact hz 66 (by decide))
  have h12Eq : setR (setR ρ11 67 0) 84 (ρ11 84 + 1 * w' * ρ11 75) =
      setR ρ10' 84 (sweepKR n w') := by
    funext i
    by_cases h84' : i.val = 84
    · have : i = 84 := Fin.ext h84'; subst this
      rw [setR_same, setR_same, h11_75]
      have h11_84 : ρ11 84 = 0 := by dsimp [ρ11, ρ10']; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h84]
      rw [h11_84]; unfold sweepKR; rw [Nat.zero_add, Nat.one_mul, Nat.mul_comm]
    · by_cases h67' : i.val = 67
      · have : i = 67 := Fin.ext h67'; subst this
        rw [setR86_ne (by decide), setR_same, setR86_ne (by decide)]
        dsimp [ρ10']; rw [setR86_ne (by decide), setR86_ne (by decide), hz 67 (by decide)]
      · dsimp [ρ11]; rw [setR86_ne h84', setR86_ne h67', setR86_ne h67', setR86_ne h84']
  rw [h12Eq] at s12
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12))))))))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have h1_80 : ρ1 80 = w' := by dsimp [ρ1]; rw [setR86_ne (by decide), h80]
  have h2_81 : ρ2 81 = sweepL w' := by dsimp [ρ2]; rw [setR86_ne (by decide), h1_81]
  have h3_82 : ρ3 82 = sweepS n := by dsimp [ρ3, ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h82]
  have h5'_61 : ρ5' 61 = step1WiresNA w' (sweepL w') (sweepS n) := by dsimp [ρ5']; rw [setR_same]
  have h10'_80 : ρ10' 80 = w' := by dsimp [ρ10']; rw [setR86_ne (by decide), setR86_ne (by decide), h80]
  rw [h80, h1_80, h2_81, h3_82, h5'_61, h10'_80, h11_75]
  have hj : w' * (1 * (16 * (15 * ampR n) + 10) + 10) = w' * (16 * (15 * ampR n) + 20) := by
    have : 1 * (16 * (15 * ampR n) + 10) + 10 = 16 * (15 * ampR n) + 20 := by omega
    rw [this]
  omega

/-- One outer iteration of `emitLoadSweep85`: processes width `w'` in `80`, advances `79` by
    `blockWiresR n w'`, increments `80`, decrements `85`. -/
def emitLoadSweepStep85 : Stmt 85 :=
  .seq loadSweepStepArgs85
  (.seq emitLoadBlock85
  (.seq (zeroReg 81)
  (.seq (zeroReg 83)
  (.seq (.inc 80)
        (.dec 85)))))

/-- Loop `emitLoadSweepStep85` over `85` widths starting at `80`. -/
def emitLoadSweep85 : Stmt 85 :=
  .whileNZ 85 emitLoadSweepStep85

private theorem sweepWiresR_range_succ (n w' rem : Nat) :
    sweepWiresR n (List.range' w' (rem + 1)) =
      blockWiresR n w' + sweepWiresR n (List.range' (w' + 1) rem) := by
  simp [List.range'_succ, sweepWiresR, Nat.add_comm]

theorem emitLoadSweep85_spec {m : Nat} {w : List OutSym}
    (n MsBase : Nat) (hSm : sweepS n ≤ m) :
    ∀ (rem w' sOff : Nat) (ρ : Regs 85) (pos : Nat),
      ZeroLt85 74 ρ →
      ρ 75 = 15 * ampR n → ρ 77 = MsBase → ρ 79 = sOff → ρ 80 = w' →
      ρ 81 = 0 → ρ 82 = sweepS n → ρ 83 = 0 → ρ 84 = 0 → ρ 85 = rem →
      1 ≤ w' → w' + rem ≤ n + 1 →
      MsBase + (w' + rem + 1) ≤ m →
      sOff + sweepWiresR n (List.range' w' rem) ≤ m →
      (MsBase + (w' + rem + 1) ≤ sOff ∨ sOff + sweepWiresR n (List.range' w' rem) ≤ MsBase) →
      Runs w emitLoadSweep85 ρ pos
        (setR (setR (setR ρ 79 (sOff + sweepWiresR n (List.range' w' rem))) 80 (w' + rem)) 85 0) pos
        (rem * (sweepKR n (w' + rem) * ((w' + rem + 1) * (496 * (w' + rem + 1) + 288 * m + 350) +
          sweepL (w' + rem) * (32 * sweepS n + 50) + 2100 * m + 1410) +
          (w' + rem + 1) * (496 * (w' + rem + 1) + 96 * m + 304) +
          sweepL (w' + rem) * (32 * sweepS n + 30) +
          (w' + rem) * (16 * (15 * ampR n) + 20) + 2020 * m + 1230) + 2)
        (encodeQuantumGates (compile m (loadSweepG MsBase sOff n (List.range' w' rem))))
  | 0, w', sOff, ρ, pos, _, _, _, h79, h80, _, _, _, _, h85, _, _, _, _, _ => by
    have hEq : setR (setR (setR ρ 79 (sOff + sweepWiresR n (List.range' w' 0))) 80 (w' + 0)) 85 0 = ρ := by
      funext i
      by_cases h85' : i.val = 85
      · have : i = 85 := Fin.ext h85'; subst this; rw [setR_same, h85]
      · by_cases h80' : i.val = 80
        · have : i = 80 := Fin.ext h80'; subst this; rw [setR86_ne (by decide), setR_same, h80]; omega
        · by_cases h79' : i.val = 79
          · have : i = 79 := Fin.ext h79'; subst this
            rw [setR86_ne (by decide), setR86_ne (by decide), setR_same, h79]
            simp [List.range', sweepWiresR]
          · rw [setR86_ne h85', setR86_ne h80', setR86_ne h79']
    rw [hEq]
    simpa [emitLoadSweep85, List.range', loadSweepG, compile, encodeQuantumGates] using
      (runs_whileNZ_zero (w := w) 85 emitLoadSweepStep85 ρ pos h85)
  | rem + 1, w', sOff, ρ, pos, hz, h75, h77, h79, h80, h81, h82, h83, h84, h85,
      hWpos, hWbound, hMs, hsm, hDisj => by
    have hSW := sweepWiresR_range_succ n w' rem
    have hKpos : 1 ≤ sweepKR n w' := by
      unfold sweepKR ampR; exact Nat.mul_pos (by omega) (by omega)
    have hBlkM : sOff + blockWiresR n w' ≤ m := by rw [hSW] at hsm; omega
    have hStepLeBlk : step1WiresNA w' (sweepL w') (sweepS n) ≤ blockWiresR n w' := by
      unfold blockWiresR
      calc step1WiresNA w' (sweepL w') (sweepS n)
          = step1WiresNA w' (sweepL w') (sweepS n) * 1 := (Nat.mul_one _).symm
        _ ≤ step1WiresNA w' (sweepL w') (sweepS n) * sweepKR n w' := Nat.mul_le_mul_left _ hKpos
    have hStepM : step1WiresNA w' (sweepL w') (sweepS n) ≤ m := by omega
    have hLm : sweepL w' ≤ m := by
      have : 2 * sweepL w' * sweepS n ≤ step1WiresNA w' (sweepL w') (sweepS n) := by
        unfold step1WiresNA; rw [kitSched_length]; omega
      have hSpos : 1 ≤ sweepS n := by unfold sweepS; omega
      have : sweepL w' ≤ 2 * sweepL w' * sweepS n := by
        calc sweepL w' = sweepL w' * 1 := (Nat.mul_one _).symm
          _ ≤ sweepL w' * (2 * sweepS n) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * sweepL w' * sweepS n := by rw [Nat.mul_comm (sweepL w'), Nat.mul_assoc, Nat.mul_comm (sweepS n), ← Nat.mul_assoc]
      omega
    have sArgs := loadSweepStepArgs85_spec (m := m) (w := w) n w' ρ pos hz h75 h80 h82 h81 h83 h84 hWpos hStepM hSm hLm
    set ρ1 := setR (setR (setR ρ 81 (sweepL w')) 83 (step1WiresNA w' (sweepL w') (sweepS n))) 84 (sweepKR n w')
    have h1_z : ZeroLt85 74 ρ1 := by
      intro i hi; dsimp [ρ1]; rw [setR86_ne (by omega), setR86_ne (by omega), setR86_ne (by omega)]; exact hz i hi
    have hBlkEq : sweepKR n w' * step1WiresNA w' (sweepL w') (sweepS n) = blockWiresR n w' :=
      Nat.mul_comm _ _
    have hBlkDisj : MsBase + (w' + 1) ≤ sOff ∨ sOff + sweepKR n w' * step1WiresNA w' (sweepL w') (sweepS n) ≤ MsBase := by
      rw [hBlkEq]; rcases hDisj with h | h
      · exact Or.inl (by omega)
      · rw [hSW] at h; exact Or.inr (by omega)
    have sBlk := emitLoadBlock85_spec (m := m) (w := w) MsBase w' (sweepL w') (sweepS n) hWpos (by omega)
      (sweepKR n w') sOff ρ1 pos h1_z
      (by dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h77])
      (by dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h79])
      (by dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h80])
      (by dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR_same])
      (by dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h82])
      (by dsimp [ρ1]; rw [setR86_ne (by decide), setR_same])
      (by dsimp [ρ1]; rw [setR_same])
      (by rw [hBlkEq]; exact hBlkM) hBlkDisj
    rw [hBlkEq] at sBlk
    set ρ2 := setR (setR ρ1 79 (sOff + blockWiresR n w')) 84 0
    have sZ81 := zeroReg_spec (w := w) 81 (sweepL w') ρ2 pos
      (by dsimp [ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same])
    set ρ3 := setR ρ2 81 0
    have sZ83 := zeroReg_spec (w := w) 83 (step1WiresNA w' (sweepL w') (sweepS n)) ρ3 pos
      (by dsimp [ρ3, ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same])
    set ρ4 := setR ρ3 83 0
    have sInc := runs_inc (w := w) 80 ρ4 pos
    set ρ5 := setR ρ4 80 (ρ4 80 + 1)
    have sDec := runs_dec (w := w) 85 ρ5 pos
    set ρ6 := setR ρ5 85 (ρ5 85 - 1)
    have h6_eq : ρ6 = setR (setR (setR ρ 79 (sOff + blockWiresR n w')) 80 (w' + 1)) 85 rem := by
      funext i
      by_cases h85' : i.val = 85
      · have : i = 85 := Fin.ext h85'; subst this
        dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
        rw [setR_same, setR_same, setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide),
            setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide),
            setR86_ne (by decide), h85]; omega
      · by_cases h80' : i.val = 80
        · have : i = 80 := Fin.ext h80'; subst this
          dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
          rw [setR86_ne (by decide), setR_same,
              setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide),
              setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide),
              h80, setR86_ne (by decide), setR_same]
        · by_cases h79' : i.val = 79
          · have : i = 79 := Fin.ext h79'; subst this
            dsimp [ρ6, ρ5, ρ4, ρ3, ρ2]
            rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide),
                setR86_ne (by decide), setR_same, setR86_ne (by decide), setR86_ne (by decide), setR_same]
          · by_cases h84' : i.val = 84
            · have : i = 84 := Fin.ext h84'; subst this
              dsimp [ρ6, ρ5, ρ4, ρ3, ρ2]
              rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide),
                  setR_same, setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h84]
            · by_cases h83' : i.val = 83
              · have : i = 83 := Fin.ext h83'; subst this
                dsimp [ρ6, ρ5, ρ4]
                rw [setR86_ne (by decide), setR86_ne (by decide), setR_same,
                    setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h83]
              · by_cases h81' : i.val = 81
                · have : i = 81 := Fin.ext h81'; subst this
                  dsimp [ρ6, ρ5, ρ4, ρ3]
                  rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same,
                      setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h81]
                · dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
                  rw [setR86_ne h85', setR86_ne h80', setR86_ne h83', setR86_ne h81', setR86_ne h84',
                      setR86_ne h79', setR86_ne h84', setR86_ne h83', setR86_ne h81',
                      setR86_ne h85', setR86_ne h80', setR86_ne h79']
    rw [h6_eq] at sDec
    set ρ6' := setR (setR (setR ρ 79 (sOff + blockWiresR n w')) 80 (w' + 1)) 85 rem
    have hbody := runs_seq sArgs (runs_seq sBlk (runs_seq sZ81 (runs_seq sZ83 (runs_seq sInc sDec))))
    simp only [List.nil_append, List.append_nil] at hbody
    have hRestSm : sOff + blockWiresR n w' + sweepWiresR n (List.range' (w' + 1) rem) ≤ m := by
      rw [hSW] at hsm; omega
    have hRestDisj : MsBase + (w' + 1 + rem + 1) ≤ sOff + blockWiresR n w' ∨
        sOff + blockWiresR n w' + sweepWiresR n (List.range' (w' + 1) rem) ≤ MsBase := by
      rcases hDisj with h | h
      · exact Or.inl (by omega)
      · rw [hSW] at h; exact Or.inr (by omega)
    have sRest := emitLoadSweep85_spec (m := m) (w := w) n MsBase hSm rem (w' + 1) (sOff + blockWiresR n w') ρ6' pos
      (by intro i hi; dsimp [ρ6']; rw [setR86_ne (by omega), setR86_ne (by omega), setR86_ne (by omega)]; exact hz i hi)
      (by dsimp [ρ6']; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h75])
      (by dsimp [ρ6']; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h77])
      (by dsimp [ρ6']; rw [setR86_ne (by decide), setR86_ne (by decide), setR_same])
      (by dsimp [ρ6']; rw [setR86_ne (by decide), setR_same])
      (by dsimp [ρ6']; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h81])
      (by dsimp [ρ6']; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h82])
      (by dsimp [ρ6']; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h83])
      (by dsimp [ρ6']; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h84])
      (by dsimp [ρ6']; rw [setR_same])
      (by omega) (by omega) (by omega) hRestSm hRestDisj
    have hloop := runs_whileNZ_succ 85 emitLoadSweepStep85 (by rw [h85]; omega) hbody sRest
    have hEndEq : setR (setR (setR ρ6' 79 (sOff + blockWiresR n w' + sweepWiresR n (List.range' (w' + 1) rem))) 80 (w' + 1 + rem)) 85 0 =
        setR (setR (setR ρ 79 (sOff + sweepWiresR n (List.range' w' (rem + 1)))) 80 (w' + (rem + 1))) 85 0 := by
      funext i
      by_cases h85' : i.val = 85
      · have : i = 85 := Fin.ext h85'; subst this; simp [setR_same]
      · by_cases h80' : i.val = 80
        · have : i = 80 := Fin.ext h80'; subst this
          rw [setR86_ne (by decide), setR_same, setR86_ne (by decide), setR_same]; omega
        · by_cases h79' : i.val = 79
          · have : i = 79 := Fin.ext h79'; subst this
            rw [setR86_ne (by decide), setR86_ne (by decide), setR_same,
                setR86_ne (by decide), setR86_ne (by decide), setR_same, hSW]; omega
          · dsimp [ρ6']
            rw [setR86_ne h85', setR86_ne h80', setR86_ne h79',
                setR86_ne h85', setR86_ne h80', setR86_ne h79',
                setR86_ne h85', setR86_ne h80', setR86_ne h79']
    rw [hEndEq, ← enc_app] at hloop
    have hGate : loadBlockG MsBase sOff w' (sweepL w') (sweepS n) (sweepKR n w') ++
        loadSweepG MsBase (sOff + blockWiresR n w') n (List.range' (w' + 1) rem) =
        loadSweepG MsBase sOff n (List.range' w' (rem + 1)) := by
      simp only [List.range'_succ, loadSweepG]
    rw [hGate] at hloop
    refine runs_mono ?_ hloop
    -- Monotonicity in w' ≤ w' + (rem + 1) and w' + 1 + rem = w' + (rem + 1):
    have hw_eq : w' + 1 + rem = w' + (rem + 1) := by omega
    rw [hw_eq]
    set B := sweepKR n (w' + (rem + 1)) * ((w' + (rem + 1) + 1) * (496 * (w' + (rem + 1) + 1) + 288 * m + 350) +
        sweepL (w' + (rem + 1)) * (32 * sweepS n + 50) + 2100 * m + 1410) +
        (w' + (rem + 1) + 1) * (496 * (w' + (rem + 1) + 1) + 96 * m + 304) +
        sweepL (w' + (rem + 1)) * (32 * sweepS n + 30) +
        (w' + (rem + 1)) * (16 * (15 * ampR n) + 20) + 2020 * m + 1230
    have hKR_le : sweepKR n w' ≤ sweepKR n (w' + (rem + 1)) := by
      unfold sweepKR; exact Nat.mul_le_mul_left _ (by omega)
    have hL_le : sweepL w' ≤ sweepL (w' + (rem + 1)) := by unfold sweepL; omega
    have h1_le : (w' + 1) * (496 * (w' + 1) + 288 * m + 350) ≤
        (w' + (rem + 1) + 1) * (496 * (w' + (rem + 1) + 1) + 288 * m + 350) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2_le : sweepL w' * (32 * sweepS n + 50) ≤ sweepL (w' + (rem + 1)) * (32 * sweepS n + 50) :=
      Nat.mul_le_mul_right _ hL_le
    have h3_le : sweepKR n w' * ((w' + 1) * (496 * (w' + 1) + 288 * m + 350) + sweepL w' * (32 * sweepS n + 50) + 2100 * m + 1410) ≤
        sweepKR n (w' + (rem + 1)) * ((w' + (rem + 1) + 1) * (496 * (w' + (rem + 1) + 1) + 288 * m + 350) +
          sweepL (w' + (rem + 1)) * (32 * sweepS n + 50) + 2100 * m + 1410) :=
      Nat.mul_le_mul hKR_le (by omega)
    have h4_le : (w' + 1) * (496 * (w' + 1) + 96 * m + 304) ≤
        (w' + (rem + 1) + 1) * (496 * (w' + (rem + 1) + 1) + 96 * m + 304) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h5_le : sweepL w' * (32 * sweepS n + 30) ≤ sweepL (w' + (rem + 1)) * (32 * sweepS n + 30) :=
      Nat.mul_le_mul_right _ hL_le
    have h6_le : w' * (16 * (15 * ampR n) + 20) ≤ (w' + (rem + 1)) * (16 * (15 * ampR n) + 20) :=
      Nat.mul_le_mul_right _ (by omega)
    have hconst : 2000 * m + 1200 + (2 + (6 * sweepL w' + 2 + (6 * step1WiresNA w' (sweepL w') (sweepS n) + 2 + (1 + 2)))) + 4 ≤
        2020 * m + 1230 := by omega
    have hsum1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h3_le h4_le) h5_le) h6_le) hconst
    have hStepB :
        (w' + 1) * (496 * (w' + 1) + 96 * m + 304) + sweepL w' * (32 * sweepS n + 30) +
          w' * (16 * (15 * ampR n) + 20) + 2000 * m + 1200 +
        (sweepKR n w' * ((w' + 1) * (496 * (w' + 1) + 288 * m + 350) +
          sweepL w' * (32 * sweepS n + 50) + 2100 * m + 1410) + 2 +
        (6 * sweepL w' + 2 + (6 * step1WiresNA w' (sweepL w') (sweepS n) + 2 + (1 + 2)))) + 4 ≤ B := by
      have hrearr :
          (w' + 1) * (496 * (w' + 1) + 96 * m + 304) + sweepL w' * (32 * sweepS n + 30) +
            w' * (16 * (15 * ampR n) + 20) + 2000 * m + 1200 +
          (sweepKR n w' * ((w' + 1) * (496 * (w' + 1) + 288 * m + 350) +
            sweepL w' * (32 * sweepS n + 50) + 2100 * m + 1410) + 2 +
          (6 * sweepL w' + 2 + (6 * step1WiresNA w' (sweepL w') (sweepS n) + 2 + (1 + 2)))) + 4 =
          sweepKR n w' * ((w' + 1) * (496 * (w' + 1) + 288 * m + 350) +
            sweepL w' * (32 * sweepS n + 50) + 2100 * m + 1410) +
          (w' + 1) * (496 * (w' + 1) + 96 * m + 304) +
          sweepL w' * (32 * sweepS n + 30) +
          w' * (16 * (15 * ampR n) + 20) +
          (2000 * m + 1200 + (2 + (6 * sweepL w' + 2 + (6 * step1WiresNA w' (sweepL w') (sweepS n) + 2 + (1 + 2)))) + 4) := by
        ac_rfl
      rw [hrearr]
      simpa only [B, Nat.add_assoc] using hsum1
    rw [Nat.add_mul rem 1, Nat.one_mul]
    have hrearr2 :
        (w' + 1) * (496 * (w' + 1) + 96 * m + 304) + sweepL w' * (32 * sweepS n + 30) +
          w' * (16 * (15 * ampR n) + 20) + 2000 * m + 1200 +
        (sweepKR n w' * ((w' + 1) * (496 * (w' + 1) + 288 * m + 350) +
          sweepL w' * (32 * sweepS n + 50) + 2100 * m + 1410) + 2 +
        (6 * sweepL w' + 2 + (6 * step1WiresNA w' (sweepL w') (sweepS n) + 2 + (1 + 2)))) +
        (rem * B + 2) + 4 =
        rem * B +
        ((w' + 1) * (496 * (w' + 1) + 96 * m + 304) + sweepL w' * (32 * sweepS n + 30) +
          w' * (16 * (15 * ampR n) + 20) + 2000 * m + 1200 +
        (sweepKR n w' * ((w' + 1) * (496 * (w' + 1) + 288 * m + 350) +
          sweepL w' * (32 * sweepS n + 50) + 2100 * m + 1410) + 2 +
        (6 * sweepL w' + 2 + (6 * step1WiresNA w' (sweepL w') (sweepS n) + 2 + (1 + 2)))) + 4) + 2 := by
      ac_rfl
    rw [hrearr2]
    exact Nat.add_le_add_right (Nat.add_le_add_left hStepB (rem * B)) 2

/-- Setup for `emitLoadRoundOracle85`: loads `75 = 15 * ampR n`, `80 = 2`, `82 = sweepS n`, `85 = n / 2 - 1`. -/
def loadLroSetup85 : Stmt 85 :=
  .seq (addCopies 74 63 66 1)
  (.seq (liftStmtRS (by decide : 65 ≤ 85) loadAmp15_65)
  (.seq (addCopies 65 75 66 1)
  (.seq (zeroReg 65)
  (.seq (liftStmtRS (by decide : 65 ≤ 85) loadSweepS65)
  (.seq (addCopies 52 82 66 1)
  (.seq (zeroReg 52)
  (.seq (zeroReg 63)
  (.seq (.inc 80)
  (.seq (.inc 80)
  (.seq (addCopies 74 66 67 1)
  (.seq (div2Consume 66 85)
        (.dec 85))))))))))))

theorem loadLroSetup85_spec {w : List OutSym}
    (n : Nat) (ρ : Regs 85) (pos : Nat)
    (hz : ZeroLt85 74 ρ) (h74 : ρ 74 = n)
    (h75 : ρ 75 = 0) (h80 : ρ 80 = 0) (h82 : ρ 82 = 0) (h85 : ρ 85 = 0) :
    Runs w loadLroSetup85 ρ pos
      (setR (setR (setR (setR ρ 75 (15 * ampR n)) 80 2) 82 (sweepS n)) 85 (n / 2 - 1)) pos
      (600000 * n + 950000) [] := by
  have h1 := addCopies_spec (w := w) (k := 85) 74 63 66 (by decide) (by decide) (by decide) 1 ρ pos (hz 66 (by decide))
  set ρ1 := setR ρ 63 (ρ 63 + 1 * ρ 74)
  have h1_63 : ρ1 63 = n := by dsimp [ρ1]; rw [setR_same, hz 63 (by decide), h74]; omega
  have h1_z50 : ∀ i : Fin 66, i.val < 50 → ρ1 (liftRegRS (by decide : 65 ≤ 85) i) = 0 := by
    intro i hi; dsimp [ρ1, liftRegRS]; rw [setR86_ne (by change i.val ≠ 63; omega)]; exact hz _ (by change i.val < 74; omega)
  have h2_raw := loadAmp15_65_spec (w := w) n (fun i => ρ1 (liftRegRS (by decide : 65 ≤ 85) i)) pos h1_z50 h1_63
    (by change ρ1 65 = 0; dsimp [ρ1]; rw [setR86_ne (by decide)]; exact hz 65 (by decide))
  have h2 := runs_liftStmtFF (by decide : 65 ≤ 85) ρ1 _ h2_raw
  have h2Eq : patchLoFF (by decide : 65 ≤ 85) ρ1 (setR (fun i => ρ1 (liftRegRS (by decide : 65 ≤ 85) i)) 65 (15 * ampR n)) =
      setR ρ1 65 (15 * ampR n) := by
    funext i; dsimp [patchLoFF]
    by_cases h65 : i.val = 65
    · have : i = 65 := Fin.ext h65; subst this; rw [dite_eq_left (by decide), setR_same]; exact setR_same _ 65 _
    · rw [setR86_ne h65]; split
      · rw [setR_other _ _ (Fin.ne_of_val_ne h65)]; rfl
      · rfl
  rw [h2Eq] at h2
  set ρ2 := setR ρ1 65 (15 * ampR n)
  have h3 := addCopies_spec (w := w) (k := 85) 65 75 66 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by dsimp [ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide)]; exact hz 66 (by decide))
  set ρ3 := setR ρ2 75 (ρ2 75 + 1 * ρ2 65)
  have h4 := zeroReg_spec (w := w) 65 (15 * ampR n) ρ3 pos (by dsimp [ρ3, ρ2]; rw [setR86_ne (by decide), setR_same])
  have h4_eq : setR ρ3 65 0 = setR (setR ρ 63 n) 75 (15 * ampR n) := by
    funext i
    by_cases h75' : i.val = 75
    · have : i = 75 := Fin.ext h75'; subst this
      dsimp [ρ3, ρ2, ρ1]; rw [setR86_ne (by decide), setR_same, setR86_ne (by decide), setR86_ne (by decide), h75, setR_same, setR_same]; omega
    · by_cases h63' : i.val = 63
      · have : i = 63 := Fin.ext h63'; subst this
        dsimp [ρ3, ρ2]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h1_63, setR86_ne (by decide), setR_same]
      · by_cases h65' : i.val = 65
        · have : i = 65 := Fin.ext h65'; subst this
          rw [setR_same, setR86_ne (by decide), setR86_ne (by decide), hz 65 (by decide)]
        · dsimp [ρ3, ρ2, ρ1]; rw [setR86_ne h65', setR86_ne h75', setR86_ne h65', setR86_ne h63', setR86_ne h75', setR86_ne h63']
  rw [h4_eq] at h4
  set ρ4 := setR (setR ρ 63 n) 75 (15 * ampR n)
  have h5_raw := loadSweepS65_spec (w := w) n (fun i => ρ4 (liftRegRS (by decide : 65 ≤ 85) i)) pos
    (by intro i hi; dsimp [ρ4, liftRegRS]; rw [setR86_ne (by change i.val ≠ 75; omega), setR86_ne (by change i.val ≠ 63; omega)]; exact hz _ (by change i.val < 74; omega))
    (by change ρ4 52 = 0; dsimp [ρ4]; rw [setR86_ne (by decide), setR86_ne (by decide)]; exact hz 52 (by decide))
    (by change ρ4 63 = n; dsimp [ρ4]; rw [setR86_ne (by decide), setR_same])
  have h5 := runs_liftStmtFF (by decide : 65 ≤ 85) ρ4 _ h5_raw
  have h5Eq : patchLoFF (by decide : 65 ≤ 85) ρ4 (setR (fun i => ρ4 (liftRegRS (by decide : 65 ≤ 85) i)) 52 (sweepS n)) =
      setR ρ4 52 (sweepS n) := by
    funext i; dsimp [patchLoFF]
    by_cases h52 : i.val = 52
    · have : i = 52 := Fin.ext h52; subst this; rw [dite_eq_left (by decide), setR_same]; exact setR_same _ 52 _
    · rw [setR86_ne h52]; split
      · rw [setR_other _ _ (Fin.ne_of_val_ne h52)]; rfl
      · rfl
  rw [h5Eq] at h5
  set ρ5 := setR ρ4 52 (sweepS n)
  have h6 := addCopies_spec (w := w) (k := 85) 52 82 66 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by dsimp [ρ5, ρ4]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide)]; exact hz 66 (by decide))
  set ρ6 := setR ρ5 82 (ρ5 82 + 1 * ρ5 52)
  have h7 := zeroReg_spec (w := w) 52 (sweepS n) ρ6 pos (by dsimp [ρ6, ρ5]; rw [setR86_ne (by decide), setR_same])
  set ρ7 := setR ρ6 52 0
  have h8 := zeroReg_spec (w := w) 63 n ρ7 pos (by dsimp [ρ7, ρ6, ρ5, ρ4]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same])
  have h8_eq : setR ρ7 63 0 = setR (setR ρ 75 (15 * ampR n)) 82 (sweepS n) := by
    funext i
    by_cases h82' : i.val = 82
    · have : i = 82 := Fin.ext h82'; subst this
      dsimp [ρ7, ρ6, ρ5, ρ4]; rw [setR86_ne (by decide), setR86_ne (by decide), setR_same, setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h82, setR_same, setR_same]; omega
    · by_cases h75' : i.val = 75
      · have : i = 75 := Fin.ext h75'; subst this
        dsimp [ρ7, ρ6, ρ5, ρ4]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same, setR86_ne (by decide), setR_same]
      · by_cases h63' : i.val = 63
        · have : i = 63 := Fin.ext h63'; subst this; rw [setR_same, setR86_ne (by decide), setR86_ne (by decide), hz 63 (by decide)]
        · by_cases h52' : i.val = 52
          · have : i = 52 := Fin.ext h52'; subst this; dsimp [ρ7]; rw [setR86_ne (by decide), setR_same, setR86_ne (by decide), setR86_ne (by decide), hz 52 (by decide)]
          · dsimp [ρ7, ρ6, ρ5, ρ4]; rw [setR86_ne h63', setR86_ne h52', setR86_ne h82', setR86_ne h52', setR86_ne h75', setR86_ne h63', setR86_ne h82', setR86_ne h75']
  rw [h8_eq] at h8
  set ρ8 := setR (setR ρ 75 (15 * ampR n)) 82 (sweepS n)
  have h9 := runs_inc (w := w) 80 ρ8 pos
  set ρ9 := setR ρ8 80 (ρ8 80 + 1)
  have h10 := runs_inc (w := w) 80 ρ9 pos
  set ρ10 := setR ρ9 80 (ρ9 80 + 1)
  have h11 := addCopies_spec (w := w) (k := 85) 74 66 67 (by decide) (by decide) (by decide) 1 ρ10 pos
    (by dsimp [ρ10, ρ9, ρ8]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide)]; exact hz 67 (by decide))
  set ρ11 := setR ρ10 66 (ρ10 66 + 1 * ρ10 74)
  have h11_66 : ρ11 66 = n := by
    dsimp [ρ11, ρ10, ρ9, ρ8]
    rw [setR_same, setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), hz 66 (by decide),
        setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h74]; omega
  have h12 := div2Consume_spec (w := w) (k := 85) 66 85 (by decide) n ρ11 pos h11_66
  set ρ12 := setR (setR ρ11 66 0) 85 (ρ11 85 + n / 2)
  have h13 := runs_dec (w := w) 85 ρ12 pos
  have h13_eq : setR ρ12 85 (ρ12 85 - 1) =
      setR (setR (setR (setR ρ 75 (15 * ampR n)) 80 2) 82 (sweepS n)) 85 (n / 2 - 1) := by
    funext i
    by_cases h85' : i.val = 85
    · have : i = 85 := Fin.ext h85'; subst this
      dsimp [ρ12, ρ11, ρ10, ρ9, ρ8]; rw [setR_same, setR_same, setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h85, setR_same]; omega
    · by_cases h82' : i.val = 82
      · have : i = 82 := Fin.ext h82'; subst this
        dsimp [ρ12, ρ11, ρ10, ρ9, ρ8]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same, setR86_ne (by decide), setR_same]
      · by_cases h80' : i.val = 80
        · have : i = 80 := Fin.ext h80'; subst this
          dsimp [ρ12, ρ11, ρ10, ρ9, ρ8]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same, setR_same, setR86_ne (by decide), setR86_ne (by decide), h80, setR86_ne (by decide), setR86_ne (by decide), setR_same]
        · by_cases h75' : i.val = 75
          · have : i = 75 := Fin.ext h75'; subst this
            dsimp [ρ12, ρ11, ρ10, ρ9, ρ8]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same, setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same]
          · by_cases h66' : i.val = 66
            · have : i = 66 := Fin.ext h66'; subst this
              dsimp [ρ12]; rw [setR86_ne (by decide), setR86_ne (by decide), setR_same, setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), hz 66 (by decide)]
            · dsimp [ρ12, ρ11, ρ10, ρ9, ρ8]
              rw [setR86_ne h85', setR86_ne h85', setR86_ne h66', setR86_ne h66', setR86_ne h80', setR86_ne h80', setR86_ne h82', setR86_ne h75',
                  setR86_ne h85', setR86_ne h82', setR86_ne h80', setR86_ne h75']
  rw [h13_eq] at h13
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 (runs_seq h6
    (runs_seq h7 (runs_seq h8 (runs_seq h9 (runs_seq h10 (runs_seq h11 (runs_seq h12 h13)))))))))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have h2_65 : ρ2 65 = 15 * ampR n := by dsimp [ρ2]; rw [setR_same]
  have h5_52 : ρ5 52 = sweepS n := by dsimp [ρ5]; rw [setR_same]
  have h10_74 : ρ10 74 = n := by dsimp [ρ10, ρ9, ρ8]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h74]
  rw [h74, h2_65, h5_52, h10_74]
  have hamp : 15 * ampR n = 30 * n + 120 := by unfold ampR; omega
  have hS : sweepS n = 12288 * n + 18432 := by unfold sweepS; omega
  omega

/-- Top-level `loadRoundOracleG MsBase qOff n` emitter on `Stmt 85`.
    Args: `74=n (6 ≤ n)`, `77=MsBase`, `79=qOff`; all other registers `0`.
    Advances `79` to `qOff + roundOracleWires n`, preserves `74, 77`, restores all other regs to `0`. -/
def emitLoadRoundOracle85 : Stmt 85 :=
  .seq loadLroSetup85
  (.seq emitLoadSweep85
  (.seq (zeroReg 75)
  (.seq (zeroReg 80)
        (zeroReg 82))))

theorem emitLoadRoundOracle85_spec {m : Nat} {w : List OutSym}
    (n MsBase qOff : Nat) (ρ : Regs 85) (pos : Nat)
    (hz : ZeroLt85 74 ρ)
    (h74 : ρ 74 = n) (h75 : ρ 75 = 0) (h77 : ρ 77 = MsBase) (h79 : ρ 79 = qOff)
    (h80 : ρ 80 = 0) (h81 : ρ 81 = 0) (h82 : ρ 82 = 0) (h83 : ρ 83 = 0) (h84 : ρ 84 = 0) (h85 : ρ 85 = 0)
    (hn6 : 6 ≤ n) (hSm : sweepS n ≤ m)
    (hMs : MsBase + (n + 2) ≤ m)
    (hqm : qOff + roundOracleWires n ≤ m)
    (hDisj : MsBase + (n + 2) ≤ qOff ∨ qOff + roundOracleWires n ≤ MsBase) :
    Runs w emitLoadRoundOracle85 ρ pos (setR ρ 79 (qOff + roundOracleWires n)) pos
      ((n / 2 - 1) * (sweepKR n (n / 2 + 1) * ((n / 2 + 2) * (496 * (n / 2 + 2) + 288 * m + 350) +
          sweepL (n / 2 + 1) * (32 * sweepS n + 50) + 2100 * m + 1410) +
          (n / 2 + 2) * (496 * (n / 2 + 2) + 96 * m + 304) +
          sweepL (n / 2 + 1) * (32 * sweepS n + 30) +
          (n / 2 + 1) * (16 * (15 * ampR n) + 20) + 2020 * m + 1230) +
        700000 * n + 1200000)
      (encodeQuantumGates (compile m (loadRoundOracleG MsBase qOff n))) := by
  have h1 := loadLroSetup85_spec (w := w) n ρ pos hz h74 h75 h80 h82 h85
  set ρ1 := setR (setR (setR (setR ρ 75 (15 * ampR n)) 80 2) 82 (sweepS n)) 85 (n / 2 - 1)
  have hSweep := emitLoadSweep85_spec (m := m) (w := w) n MsBase hSm (n / 2 - 1) 2 qOff ρ1 pos
    (by intro i hi; dsimp [ρ1]; rw [setR86_ne (by omega), setR86_ne (by omega), setR86_ne (by omega), setR86_ne (by omega)]; exact hz i hi)
    (by dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same])
    (by dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h77])
    (by dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h79])
    (by dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR_same])
    (by dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h81])
    (by dsimp [ρ1]; rw [setR86_ne (by decide), setR_same])
    (by dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h83])
    (by dsimp [ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), h84])
    (by dsimp [ρ1]; rw [setR_same])
    (by decide) (by omega) (by omega)
    (by simpa [roundOracleWires, candWidthsHalf] using hqm)
    (by rcases hDisj with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by simpa [roundOracleWires, candWidthsHalf] using h))
  set ρ2 := setR (setR (setR ρ1 79 (qOff + sweepWiresR n (List.range' 2 (n / 2 - 1)))) 80 (2 + (n / 2 - 1))) 85 0
  have h3 := zeroReg_spec (w := w) 75 (15 * ampR n) ρ2 pos
    (by dsimp [ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same])
  set ρ3 := setR ρ2 75 0
  have h4 := zeroReg_spec (w := w) 80 (2 + (n / 2 - 1)) ρ3 pos
    (by dsimp [ρ3, ρ2]; rw [setR86_ne (by decide), setR86_ne (by decide), setR_same])
  set ρ4 := setR ρ3 80 0
  have h5 := zeroReg_spec (w := w) 82 (sweepS n) ρ4 pos
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same])
  have hEndEq : setR ρ4 82 0 = setR ρ 79 (qOff + roundOracleWires n) := by
    funext i
    by_cases h79' : i.val = 79
    · have : i = 79 := Fin.ext h79'; subst this
      dsimp [ρ4, ρ3, ρ2]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide),
        setR86_ne (by decide), setR86_ne (by decide), setR_same, setR_same]; rfl
    · rw [show setR ρ 79 (qOff + roundOracleWires n) i = ρ i from setR86_ne h79']
      by_cases h82' : i.val = 82
      · have : i = 82 := Fin.ext h82'; subst this; rw [setR_same, h82]
      · by_cases h80' : i.val = 80
        · have : i = 80 := Fin.ext h80'; subst this; dsimp [ρ4]; rw [setR86_ne (by decide), setR_same, h80]
        · by_cases h75' : i.val = 75
          · have : i = 75 := Fin.ext h75'; subst this; dsimp [ρ4, ρ3]; rw [setR86_ne (by decide), setR86_ne (by decide), setR_same, h75]
          · by_cases h85' : i.val = 85
            · have : i = 85 := Fin.ext h85'; subst this; dsimp [ρ4, ρ3, ρ2]; rw [setR86_ne (by decide), setR86_ne (by decide), setR86_ne (by decide), setR_same, h85]
            · dsimp [ρ4, ρ3, ρ2, ρ1]
              rw [setR86_ne h82', setR86_ne h80', setR86_ne h75', setR86_ne h85', setR86_ne h80', setR86_ne h79',
                  setR86_ne h85', setR86_ne h82', setR86_ne h80', setR86_ne h75']
  rw [hEndEq] at h5
  have hseq := runs_seq h1 (runs_seq hSweep (runs_seq h3 (runs_seq h4 h5)))
  simp only [List.nil_append, List.append_nil] at hseq
  change Runs w emitLoadRoundOracle85 ρ pos (setR ρ 79 (qOff + roundOracleWires n)) pos _
    (encodeQuantumGates (compile m (loadRoundOracleG MsBase qOff n))) at hseq
  refine runs_mono ?_ hseq
  have h2n : 2 + (n / 2 - 1) = n / 2 + 1 := by omega
  have h2n2 : n / 2 + 1 + 1 = n / 2 + 2 := by omega
  rw [h2n, h2n2]
  have hamp : 15 * ampR n = 30 * n + 120 := by unfold ampR; omega
  have hS : sweepS n = 12288 * n + 18432 := by unfold sweepS; omega
  omega


/-! ## Section 4b: `emitExtractDivisor95` on `Stmt 95` -/

private abbrev ZeroLt95 (k : Nat) (ρ : Regs 95) : Prop :=
  ∀ i : Fin 96, i.val < k → ρ i = 0

private theorem setR96_ne {ρ : Regs 95} {r i : Fin 96} {v : Nat} (h : i.val ≠ r.val) :
    setR ρ r v i = ρ i := by unfold setR; simp [Fin.ext_iff, h]

/-- Move `rSrc` into `rDst` (adding to `rDst`, leaving `rSrc = 0`). -/
private def moveRegFF {k : Nat} (rSrc rDst : Fin (k + 1)) : Stmt k :=
  .whileNZ rSrc (.seq (.dec rSrc) (.inc rDst))

private theorem moveRegFF_spec {k : Nat} {w : List OutSym} (rSrc rDst : Fin (k + 1))
    (hne : rSrc ≠ rDst) :
    ∀ (v : Nat) (ρ : Regs k) (pos : Nat), ρ rSrc = v →
      Runs w (moveRegFF rSrc rDst) ρ pos (setR (setR ρ rSrc 0) rDst (ρ rDst + v)) pos (8 * v + 2) []
  | 0, ρ, pos, hv => by
    have hEq : setR (setR ρ rSrc 0) rDst (ρ rDst + 0) = ρ := by
      funext i
      by_cases h1 : i = rDst
      · subst h1; rw [setR_same]; omega
      · rw [setR_other _ _ h1]
        by_cases h2 : i = rSrc
        · subst h2; rw [setR_same, hv]
        · rw [setR_other _ _ h2]
    rw [hEq]
    exact ⟨2, by omega, Exec.whileZ hv⟩
  | v + 1, ρ, pos, hv => by
    have s1 : Runs w (.dec rSrc) ρ pos (setR ρ rSrc v) pos 2 [] :=
      ⟨2, Nat.le_refl _, by simpa [hv] using Exec.dec (w := w) rSrc ρ pos⟩
    have s2 : Runs w (.inc rDst) (setR ρ rSrc v) pos
        (setR (setR ρ rSrc v) rDst (ρ rDst + 1)) pos 1 [] :=
      ⟨1, Nat.le_refl _, by
        have hr : setR ρ rSrc v rDst = ρ rDst := setR_other _ _ hne.symm
        simpa [hr] using Exec.inc (w := w) rDst (setR ρ rSrc v) pos⟩
    have hbody := runs_seq s1 s2
    simp only [List.nil_append] at hbody
    set ρ1 := setR (setR ρ rSrc v) rDst (ρ rDst + 1)
    have ih := moveRegFF_spec (w := w) rSrc rDst hne v ρ1 pos (by dsimp [ρ1]; rw [setR_other _ _ hne, setR_same])
    have hEndEq : setR (setR ρ1 rSrc 0) rDst (ρ1 rDst + v) = setR (setR ρ rSrc 0) rDst (ρ rDst + (v + 1)) := by
      funext i
      by_cases h1 : i = rDst
      · subst h1; rw [setR_same, setR_same]; dsimp [ρ1]; rw [setR_same]; omega
      · rw [setR_other _ _ h1, setR_other _ _ h1]
        by_cases h2 : i = rSrc
        · subst h2; rw [setR_same, setR_same]
        · rw [setR_other _ _ h2, setR_other _ _ h2]; dsimp [ρ1]
          rw [setR_other _ _ h1, setR_other _ _ h2]
    rw [hEndEq] at ih
    obtain ⟨n1, hn1, e1⟩ := hbody
    obtain ⟨n2, hn2, e2⟩ := ih
    exact ⟨n1 + n2 + 4, by omega, Exec.whileS (by omega) e1 e2⟩

/-- Consume `r`, adding `Nat.log2 (ρ r)` to `dst` (using `tmp = 0`, leaving `r = 0, tmp = 0`). -/
def log2ConsumeFF {k : Nat} (r tmp dst : Fin (k + 1)) : Stmt k :=
  .whileNZ r
    (.seq (.dec r)
    (.ifZ r .skip
      (.seq (.inc r)
      (.seq (div2Consume r tmp)
      (.seq (.inc dst)
            (moveRegFF tmp r))))))

theorem log2ConsumeFF_spec {k : Nat} {w : List OutSym} (r tmp dst : Fin (k + 1))
    (hrt : r ≠ tmp) (hrd : r ≠ dst) (htd : tmp ≠ dst) :
    ∀ (v : Nat) (ρ : Regs k) (pos : Nat),
      ρ r = v → ρ tmp = 0 →
      Runs w (log2ConsumeFF r tmp dst) ρ pos
        (setR (setR ρ r 0) dst (ρ dst + Nat.log2 v)) pos (80 * v + 40) [] := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro ρ pos hv htmp
    match v with
    | 0 =>
      have hlog0 : Nat.log2 0 = 0 := rfl
      have hEq : setR (setR ρ r 0) dst (ρ dst + Nat.log2 0) = ρ := by
        rw [hlog0]
        funext i
        by_cases h1 : i = dst
        · subst h1; rw [setR_same]; omega
        · rw [setR_other _ _ h1]
          by_cases h2 : i = r
          · subst h2; rw [setR_same, hv]
          · rw [setR_other _ _ h2]
      rw [hEq]
      exact ⟨2, by omega, Exec.whileZ hv⟩
    | 1 =>
      have hlog1 : Nat.log2 1 = 0 := rfl
      have hdec : Exec w (.dec r) ρ pos (setR ρ r 0) pos 2 [] := by
        simpa [hv] using Exec.dec (w := w) r ρ pos
      have hif : Exec w (.ifZ r .skip (.seq (.inc r) (.seq (div2Consume r tmp) (.seq (.inc dst) (moveRegFF tmp r)))))
          (setR ρ r 0) pos (setR ρ r 0) pos 2 [] :=
        Exec.ifZT (setR_same ρ r 0) (Exec.skip _ _)
      have hbody : Exec w (.seq (.dec r) (.ifZ r .skip (.seq (.inc r) (.seq (div2Consume r tmp) (.seq (.inc dst) (moveRegFF tmp r))))))
          ρ pos (setR ρ r 0) pos (2 + 2) [] := by
        simpa using Exec.seq hdec hif
      have hexit : Exec w (log2ConsumeFF r tmp dst) (setR ρ r 0) pos (setR ρ r 0) pos 2 [] :=
        Exec.whileZ (setR_same ρ r 0)
      have hEq : setR (setR ρ r 0) dst (ρ dst + Nat.log2 1) = setR ρ r 0 := by
        rw [hlog1]
        funext i
        by_cases h1 : i = dst
        · subst h1; rw [setR_same, setR_other _ _ hrd.symm]; omega
        · rw [setR_other _ _ h1]
      rw [hEq]
      exact ⟨(2 + 2) + 2 + 4, by omega, Exec.whileS (by omega) hbody hexit⟩
    | v' + 2 =>
      set v := v' + 2
      have hv_ge2 : 2 ≤ v := by omega
      have hlog : Nat.log2 v = Nat.log2 (v / 2) + 1 := by
        rw [Nat.log2_def]; simp [hv_ge2]
      have hdec : Exec w (.dec r) ρ pos (setR ρ r (v' + 1)) pos 2 [] := by
        simpa [hv, v] using Exec.dec (w := w) r ρ pos
      have hinc : Exec w (.inc r) (setR ρ r (v' + 1)) pos ρ pos 1 [] := by
        have hEq : setR (setR ρ r (v' + 1)) r (v' + 1 + 1) = ρ := by
          funext i; by_cases h : i = r
          · subst h; rw [setR_same, hv]
          · rw [setR_other _ _ h, setR_other _ _ h]
        simpa [setR_same, hEq] using Exec.inc (w := w) r (setR ρ r (v' + 1)) pos
      have hdiv := div2Consume_spec (w := w) r tmp hrt v ρ pos hv
      set ρ1 := setR (setR ρ r 0) tmp (ρ tmp + v / 2)
      have hincd : Runs w (.inc dst) ρ1 pos (setR ρ1 dst (ρ dst + 1)) pos 1 [] :=
        ⟨1, Nat.le_refl _, by
          have hd : ρ1 dst = ρ dst := by dsimp [ρ1]; rw [setR_other _ _ htd.symm, setR_other _ _ hrd.symm]
          simpa [hd] using Exec.inc (w := w) dst ρ1 pos⟩
      set ρ2 := setR ρ1 dst (ρ dst + 1)
      have hmov := moveRegFF_spec (w := w) tmp r hrt.symm (v / 2) ρ2 pos
        (by dsimp [ρ2, ρ1]; rw [setR_other _ _ htd, setR_same, htmp]; omega)
      set ρ3 := setR (setR ρ2 tmp 0) r (ρ2 r + v / 2)
      have h3_r : ρ3 r = v / 2 := by
        dsimp [ρ3, ρ2, ρ1]; rw [setR_same, setR_other _ _ hrd, setR_other _ _ hrt, setR_same]; omega
      have h3_tmp : ρ3 tmp = 0 := by
        dsimp [ρ3]; rw [setR_other _ _ hrt.symm, setR_same]
      have htail := runs_seq ⟨1, Nat.le_refl _, hinc⟩ (runs_seq hdiv (runs_seq hincd hmov))
      simp only [List.nil_append] at htail
      obtain ⟨nt, hnt, et⟩ := htail
      have hif : Exec w (.ifZ r .skip (.seq (.inc r) (.seq (div2Consume r tmp) (.seq (.inc dst) (moveRegFF tmp r)))))
          (setR ρ r (v' + 1)) pos ρ3 pos (nt + 4) [] :=
        Exec.ifZF (by rw [setR_same]; omega) et
      have hbody : Exec w (.seq (.dec r) (.ifZ r .skip (.seq (.inc r) (.seq (div2Consume r tmp) (.seq (.inc dst) (moveRegFF tmp r))))))
          ρ pos ρ3 pos (2 + (nt + 4)) [] := by
        simpa using Exec.seq hdec hif
      have hlt : v / 2 < v := by omega
      have hrec := ih (v / 2) hlt ρ3 pos h3_r h3_tmp
      have hEndEq : setR (setR ρ3 r 0) dst (ρ3 dst + Nat.log2 (v / 2)) =
          setR (setR ρ r 0) dst (ρ dst + Nat.log2 v) := by
        funext i
        by_cases h1 : i = dst
        · subst h1; rw [setR_same, setR_same, hlog]
          have hd3 : ρ3 i = ρ i + 1 := by
            dsimp [ρ3, ρ2]; rw [setR_other _ _ hrd.symm, setR_other _ _ htd.symm, setR_same]
          omega
        · rw [setR_other _ _ h1, setR_other _ _ h1]
          by_cases h2 : i = r
          · subst h2; rw [setR_same, setR_same]
          · rw [setR_other _ _ h2, setR_other _ _ h2]
            dsimp [ρ3, ρ2, ρ1]
            rw [setR_other _ _ h2]
            by_cases h3 : i = tmp
            · subst h3; rw [setR_same, htmp]
            · rw [setR_other _ _ h3, setR_other _ _ h1, setR_other _ _ h3, setR_other _ _ h2]
      rw [hEndEq] at hrec
      obtain ⟨nr, hnr, er⟩ := hrec
      exact ⟨(2 + (nt + 4)) + nr + 4, by omega, Exec.whileS (by omega) hbody er⟩

private theorem icAb_closed (w : Nat) : icAb w = 13 * (w * w) + 24 * w + 7 := by
  unfold icAb kW coreWork mulOutSize stepSize modaddSize
  have h1 : w * (w + 1 + 2 * (6 * (w + 1) + 2)) = 13 * (w * w) + 17 * w := by
    have h2 : w + 1 + 2 * (6 * (w + 1) + 2) = 13 * w + 17 := by omega
    rw [h2, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm w 17]
  omega

/-- Step 1 of `extractCopyFwdG`: emit `copyG cOff (p + extOsOff) (2 * L * S)` (or `.reverse`).
    Preserves all registers `0..95`. -/
def emitExtCopy1_95 (rev : Bool) : Stmt 95 :=
  .seq (addCopies 81 0 78 1)
  (.seq (addCopies 84 1 78 1)
  (.seq (addCopies 94 2 78 1)
  (.seq (liftStmtRS (by decide : 25 ≤ 95) (if rev then RMEmitGcd.emitCopyRevAt 0 1 2 else RMEmitGcd.emitCopyAt 0 1 2))
  (.seq (zeroReg 0) (.seq (zeroReg 1) (zeroReg 2))))))

theorem emitExtCopy1_95_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (cOff p twoLS : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h81 : ρ 81 = cOff) (h84 : ρ 84 = p) (h94 : ρ 94 = twoLS)
    (hcm : cOff + twoLS ≤ m) (hpm : p + twoLS ≤ m) (hne : cOff ≠ p) :
    Runs w (emitExtCopy1_95 rev) ρ pos ρ pos (twoLS * (192 * m + 40) + 190 * m + 200)
      (encodeQuantumGates (compile m (if rev then (copyG cOff (p + extOsOff) twoLS).reverse
        else copyG cOff (p + extOsOff) twoLS))) := by
  have s1 := addCopies_spec (w := w) (k := 95) 81 0 78 (by decide) (by decide) (by decide) 1 ρ pos (hz 78 (by decide))
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ 81)
  have s2 := addCopies_spec (w := w) (k := 95) 84 1 78 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by dsimp [ρ1]; rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ2 := setR ρ1 1 (ρ1 1 + 1 * ρ1 84)
  have s3 := addCopies_spec (w := w) (k := 95) 94 2 78 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by dsimp [ρ2, ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ3 := setR ρ2 2 (ρ2 2 + 1 * ρ2 94)
  have h3_0 : ρ3 0 = cOff := by dsimp [ρ3, ρ2, ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide), setR_same, hz 0 (by decide), h81]; omega
  have h3_1 : ρ3 1 = p := by dsimp [ρ3, ρ2, ρ1]; rw [setR96_ne (by decide), setR_same, setR96_ne (by decide), setR96_ne (by decide), hz 1 (by decide), h84]; omega
  have h3_2 : ρ3 2 = twoLS := by dsimp [ρ3, ρ2, ρ1]; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), hz 2 (by decide), h94]; omega
  set σ : Regs 25 := fun i => ρ3 (liftRegRS (by decide : 25 ≤ 95) i)
  have hσ0 : σ 0 = cOff := h3_0
  have hσ1 : σ 1 = p := h3_1
  have hσ2 : σ 2 = twoLS := h3_2
  have h3_zf : RMEmitGcd.ZeroFrom 14 σ := by
    intro i hi; dsimp [σ, ρ3, ρ2, ρ1, liftRegRS]
    rw [setR96_ne (by change i.val ≠ 2; omega), setR96_ne (by change i.val ≠ 1; omega), setR96_ne (by change i.val ≠ 0; omega)]
    exact hz _ (by change i.val < 79; omega)
  have s4 : Runs w (liftStmtRS (by decide : 25 ≤ 95) (if rev then RMEmitGcd.emitCopyRevAt 0 1 2 else RMEmitGcd.emitCopyAt 0 1 2))
      ρ3 pos ρ3 pos (twoLS * (192 * m + 40) + 128 * m + 80)
      (encodeQuantumGates (compile m (if rev then (copyG cOff (p + extOsOff) twoLS).reverse
        else copyG cOff (p + extOsOff) twoLS))) := by
    cases rev
    · dsimp only [Bool.false_eq_true, ↓reduceIte, extOsOff, Nat.add_zero]
      have hr := RMEmitGcd.emitCopyAt_spec (m := m) (w := w) 0 1 2 (by decide) (by decide) (by decide)
        σ pos h3_zf (by rw [hσ0, hσ2]; exact hcm) (by rw [hσ1, hσ2]; exact hpm) (by rw [hσ0, hσ1]; exact hne)
      rw [hσ0, hσ1, hσ2] at hr
      have hmul : twoLS * (192 * m + 27) ≤ twoLS * (192 * m + 40) := Nat.mul_le_mul_left twoLS (by omega)
      exact runs_mono (by omega) (runs_liftStmtFF_preserve (by decide : 25 ≤ 95) hr)
    · dsimp only [↓reduceIte, extOsOff, Nat.add_zero]
      have hr := RMEmitGcd.emitCopyRevAt_spec (m := m) (w := w) 0 1 2 (by decide) (by decide) (by decide)
        σ pos h3_zf (by rw [hσ0, hσ2]; exact hcm) (by rw [hσ1, hσ2]; exact hpm) (by rw [hσ0, hσ1]; exact hne)
      rw [hσ0, hσ1, hσ2] at hr
      exact runs_liftStmtFF_preserve (by decide : 25 ≤ 95) hr
  have z0 := zeroReg_spec (w := w) 0 cOff ρ3 pos h3_0
  set ρ4 := setR ρ3 0 0
  have z1 := zeroReg_spec (w := w) 1 p ρ4 pos (by dsimp [ρ4]; rw [setR96_ne (by decide), h3_1])
  set ρ5 := setR ρ4 1 0
  have z2 := zeroReg_spec (w := w) 2 twoLS ρ5 pos (by dsimp [ρ5, ρ4]; rw [setR96_ne (by decide), setR96_ne (by decide), h3_2])
  have hEndEq : setR ρ5 2 0 = ρ := by
    funext i
    by_cases h2 : i.val = 2
    · have : i = 2 := Fin.ext h2; subst this; rw [setR_same, hz 2 (by decide)]
    · rw [setR96_ne h2]; dsimp [ρ5]
      by_cases h1 : i.val = 1
      · have : i = 1 := Fin.ext h1; subst this; rw [setR_same, hz 1 (by decide)]
      · rw [setR96_ne h1]; dsimp [ρ4]
        by_cases h0 : i.val = 0
        · have : i = 0 := Fin.ext h0; subst this; rw [setR_same, hz 0 (by decide)]
        · rw [setR96_ne h0]; dsimp [ρ3, ρ2, ρ1]
          rw [setR96_ne h2, setR96_ne h1, setR96_ne h0]
  rw [hEndEq] at z2
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq z0 (runs_seq z1 z2)))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  have h1_84 : ρ1 84 = p := by dsimp [ρ1]; rw [setR96_ne (by decide), h84]
  have h2_94 : ρ2 94 = twoLS := by dsimp [ρ2, ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide), h94]
  rw [h81, h1_84, h2_94]; omega

/-- Helper: load regs `26..31` for `emitKitaevDecodeAt37` inside `Stmt 95`. -/
def loadExtKitaevArgs95 : Stmt 95 :=
  .seq (addCopies 84 26 78 1)
  (.seq (addCopies 84 27 78 1)
  (.seq (addCopies 88 27 78 1)
  (.seq (addLin 79 27 78 2 10)
  (.seq (addCopies 85 28 78 1)
  (.seq (addCopies 90 29 78 1)
  (.seq (addCopies 86 30 78 1)
  (.seq (addCopies 84 31 78 1)
  (.seq (addCopies 88 31 78 1)
        (addLin 79 31 78 4 22)))))))))

private theorem loadExtKitaevArgs95_spec {m : Nat} {w : List OutSym}
    (n p L : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h79 : ρ 79 = n) (h84 : ρ 84 = p)
    (h85 : ρ 85 = sweepS n) (h86 : ρ 86 = kitaevCounterWidth (sweepS n))
    (h88 : ρ 88 = extOsW n) (h90 : ρ 90 = L)
    (hLn : L ≤ n + 1) (hpm : p + extractWorkSize n ≤ m) :
    Runs w loadExtKitaevArgs95 ρ pos
      (setR (setR (setR (setR (setR (setR ρ 26 p) 27 (p + extCOff n))
        28 (sweepS n)) 29 L) 30 (kitaevCounterWidth (sweepS n))) 31 (p + extSubOff n))
      pos (220 * m + 250) [] := by
  set S := sweepS n
  set cw := kitaevCounterWidth S
  have hEx_unfold : extractWorkSize n = extOsW n + 4 * (n + 5) + 2 + extSubW n := rfl
  have hkd_le : kitaevDecodeSize cw ≤ extSubW n := Nat.le_max_left _ _
  have hcw_le : cw ≤ kitaevDecodeSize cw := by unfold kitaevDecodeSize; omega
  have hS_le_os : S ≤ extOsW n := by
    unfold extOsW
    have : 1 ≤ 2 * (n + 1) := by omega
    calc S = 1 * S := (Nat.one_mul S).symm
      _ ≤ (2 * (n + 1)) * S := Nat.mul_le_mul_right S this
  have s1 := addCopies_spec (w := w) (k := 95) 84 26 78 (by decide) (by decide) (by decide) 1 ρ pos (hz 78 (by decide))
  set ρ1 := setR ρ 26 (ρ 26 + 1 * ρ 84)
  have s2 := addCopies_spec (w := w) (k := 95) 84 27 78 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, setR, hz 78 (by decide)])
  set ρ2 := setR ρ1 27 (ρ1 27 + 1 * ρ1 84)
  have s3 := addCopies_spec (w := w) (k := 95) 88 27 78 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ3 := setR ρ2 27 (ρ2 27 + 1 * ρ2 88)
  have s4 := addLin_spec (w := w) (k := 95) 79 27 78 (by decide) (by decide) (by decide) 2 10 ρ3 pos (by simp [ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ4 := setR ρ3 27 (ρ3 27 + 2 * ρ3 79 + 10)
  have s5 := addCopies_spec (w := w) (k := 95) 85 28 78 (by decide) (by decide) (by decide) 1 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ5 := setR ρ4 28 (ρ4 28 + 1 * ρ4 85)
  have s6 := addCopies_spec (w := w) (k := 95) 90 29 78 (by decide) (by decide) (by decide) 1 ρ5 pos (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ6 := setR ρ5 29 (ρ5 29 + 1 * ρ5 90)
  have s7 := addCopies_spec (w := w) (k := 95) 86 30 78 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ7 := setR ρ6 30 (ρ6 30 + 1 * ρ6 86)
  have s8 := addCopies_spec (w := w) (k := 95) 84 31 78 (by decide) (by decide) (by decide) 1 ρ7 pos (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ8 := setR ρ7 31 (ρ7 31 + 1 * ρ7 84)
  have s9 := addCopies_spec (w := w) (k := 95) 88 31 78 (by decide) (by decide) (by decide) 1 ρ8 pos (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ9 := setR ρ8 31 (ρ8 31 + 1 * ρ8 88)
  have s10 := addLin_spec (w := w) (k := 95) 79 31 78 (by decide) (by decide) (by decide) 4 22 ρ9 pos (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  have hEndEq : setR ρ9 31 (ρ9 31 + 4 * ρ9 79 + 22) =
      setR (setR (setR (setR (setR (setR ρ 26 p) 27 (p + extCOff n)) 28 S) 29 L) 30 cw) 31 (p + extSubOff n) := by
    funext i
    by_cases h31 : i.val = 31
    · have : i = 31 := Fin.ext h31; subst this
      simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 31 (by decide), h84, h88, h79]; unfold extSubOff; omega
    · rw [setR96_ne h31, setR96_ne h31]; dsimp [ρ9, ρ8]; rw [setR96_ne h31, setR96_ne h31]
      by_cases h30 : i.val = 30
      · have : i = 30 := Fin.ext h30; subst this
        simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 30 (by decide), h86]
      · rw [setR96_ne h30]; dsimp [ρ7]; rw [setR96_ne h30]
        by_cases h29 : i.val = 29
        · have : i = 29 := Fin.ext h29; subst this
          simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 29 (by decide), h90]
        · rw [setR96_ne h29]; dsimp [ρ6]; rw [setR96_ne h29]
          by_cases h28 : i.val = 28
          · have : i = 28 := Fin.ext h28; subst this
            simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 28 (by decide), h85]
          · rw [setR96_ne h28]; dsimp [ρ5]; rw [setR96_ne h28]
            by_cases h27 : i.val = 27
            · have : i = 27 := Fin.ext h27; subst this
              simp [ρ4, ρ3, ρ2, ρ1, setR, hz 27 (by decide), h84, h88, h79]; unfold extCOff; omega
            · rw [setR96_ne h27]; dsimp [ρ4, ρ3, ρ2]; rw [setR96_ne h27, setR96_ne h27, setR96_ne h27]
              by_cases h26 : i.val = 26
              · have : i = 26 := Fin.ext h26; subst this
                simp [ρ1, setR, hz 26 (by decide), h84]
              · rw [setR96_ne h26]; dsimp [ρ1]; rw [setR96_ne h26]
  rw [hEndEq] at s10
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have h1_84 : ρ1 84 = p := by simp [ρ1, setR, h84]
  have h2_88 : ρ2 88 = extOsW n := by simp [ρ2, ρ1, setR, h88]
  have h3_79 : ρ3 79 = n := by simp [ρ3, ρ2, ρ1, setR, h79]
  have h4_85 : ρ4 85 = S := by simp [ρ4, ρ3, ρ2, ρ1, setR, h85]
  have h5_90 : ρ5 90 = L := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, h90]
  have h6_86 : ρ6 86 = cw := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h86]
  have h7_84 : ρ7 84 = p := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h84]
  have h8_88 : ρ8 88 = extOsW n := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h88]
  have h9_79 : ρ9 79 = n := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h79]
  rw [h84, h1_84, h2_88, h3_79, h4_85, h5_90, h6_86, h7_84, h8_88, h9_79]; omega

/-- Step 2 of `extractCopyFwdG`: emit `kitaevDecodeG (p + extOsOff) (p + extCOff n) S L cw (p + extSubOff n)`
    (or `.reverse`). Preserves all registers `0..95`. -/
def emitExtKitaev95 (rev : Bool) : Stmt 95 :=
  .seq loadExtKitaevArgs95
  (.seq (liftStmtRS (by decide : 37 ≤ 95) (if rev then emitKitaevDecodeRevAt37 else emitKitaevDecodeAt37))
  (.seq (zeroReg 26) (.seq (zeroReg 27) (.seq (zeroReg 28)
  (.seq (zeroReg 29) (.seq (zeroReg 30) (zeroReg 31)))))))

theorem emitExtKitaev95_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (n p L : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h79 : ρ 79 = n) (h84 : ρ 84 = p)
    (h85 : ρ 85 = sweepS n) (h86 : ρ 86 = kitaevCounterWidth (sweepS n))
    (h88 : ρ 88 = extOsW n) (h90 : ρ 90 = L)
    (hL1 : 1 ≤ L) (hLn : L ≤ n + 1)
    (hpm : p + extractWorkSize n ≤ m) :
    Runs w (emitExtKitaev95 rev) ρ pos ρ pos
      (kitaevDecodeCost (sweepS n) L (kitaevCounterWidth (sweepS n)) m + 400 * m + 400)
      (encodeQuantumGates (compile m (if rev
        then (kitaevDecodeG (p + extOsOff) (p + extCOff n) (sweepS n) L (kitaevCounterWidth (sweepS n)) (p + extSubOff n)).reverse
        else kitaevDecodeG (p + extOsOff) (p + extCOff n) (sweepS n) L (kitaevCounterWidth (sweepS n)) (p + extSubOff n)))) := by
  set S := sweepS n
  set cw := kitaevCounterWidth S
  have hcw2 : 2 ≤ cw := by
    dsimp [cw, kitaevCounterWidth, S, sweepS]
    have h1 : 1 ≤ Nat.log2 (2 * (6144 * (2 * n + 3)) + 1) :=
      (Nat.le_log2 (by omega)).mpr (by omega)
    omega
  have hkd_le : kitaevDecodeSize cw ≤ extSubW n := Nat.le_max_left _ _
  have hos_le : 2 * L * S ≤ extOsW n := by
    unfold extOsW; exact Nat.mul_le_mul_right S (Nat.mul_le_mul_left 2 hLn)
  have hEx_unfold : extractWorkSize n = extOsW n + 4 * (n + 5) + 2 + extSubW n := rfl
  have hcw_le : cw ≤ kitaevDecodeSize cw := by unfold kitaevDecodeSize; omega
  have hS_le_os : S ≤ extOsW n := by
    unfold extOsW
    have : 1 ≤ 2 * (n + 1) := by omega
    calc S = 1 * S := (Nat.one_mul S).symm
      _ ≤ (2 * (n + 1)) * S := Nat.mul_le_mul_right S this
  have s1 := loadExtKitaevArgs95_spec (m := m) (w := w) n p L ρ pos hz h79 h84 h85 h86 h88 h90 hLn hpm
  set ρ1 := setR (setR (setR (setR (setR (setR ρ 26 p) 27 (p + extCOff n)) 28 S) 29 L) 30 cw) 31 (p + extSubOff n)
  set σ : Regs 37 := fun i => ρ1 (liftRegRS (by decide : 37 ≤ 95) i)
  have h26 : σ 26 = p := by dsimp [σ, ρ1, liftRegRS, setR]; rfl
  have h27 : σ 27 = p + extCOff n := by dsimp [σ, ρ1, liftRegRS, setR]; rfl
  have h28 : σ 28 = S := by dsimp [σ, ρ1, liftRegRS, setR]; rfl
  have h29 : σ 29 = L := by dsimp [σ, ρ1, liftRegRS, setR]; rfl
  have h30 : σ 30 = cw := by dsimp [σ, ρ1, liftRegRS, setR]; rfl
  have h31 : σ 31 = p + extSubOff n := by dsimp [σ, ρ1, liftRegRS, setR]; rfl
  have hkd_top : KdTopZero σ := by
    intro i hi; dsimp [σ, ρ1, liftRegRS]
    rw [setR96_ne (by rcases hi with h | h <;> change i.val ≠ 31 <;> omega),
        setR96_ne (by rcases hi with h | h <;> change i.val ≠ 30 <;> omega),
        setR96_ne (by rcases hi with h | h <;> change i.val ≠ 29 <;> omega),
        setR96_ne (by rcases hi with h | h <;> change i.val ≠ 28 <;> omega),
        setR96_ne (by rcases hi with h | h <;> change i.val ≠ 27 <;> omega),
        setR96_ne (by rcases hi with h | h <;> change i.val ≠ 26 <;> omega)]
    exact hz _ (by change i.val < 79; omega)
  have s2 : Runs w (liftStmtRS (by decide : 37 ≤ 95) (if rev then emitKitaevDecodeRevAt37 else emitKitaevDecodeAt37))
      ρ1 pos ρ1 pos (kitaevDecodeCost S L cw m)
      (encodeQuantumGates (compile m (if rev
        then (kitaevDecodeG (p + extOsOff) (p + extCOff n) S L cw (p + extSubOff n)).reverse
        else kitaevDecodeG (p + extOsOff) (p + extCOff n) S L cw (p + extSubOff n)))) := by
    cases rev
    · dsimp only [Bool.false_eq_true, ↓reduceIte, extOsOff, Nat.add_zero]
      have hr := emitKitaevDecodeAt37_spec (m := m) (w := w) σ pos hkd_top
        (by rw [h29]; exact hL1) (by rw [h30]; exact hcw2)
        (by rw [h28]; omega)
        (by rw [h26, h29, h28]; omega)
        (by rw [h27, h29]; unfold extCOff; omega)
        (by rw [h31, h30]; unfold extSubOff; omega)
        (by rw [h26, h29, h28, h31]; unfold extSubOff; exact Or.inl (by omega))
        (by rw [h27, h29, h31]; unfold extCOff extSubOff; exact Or.inl (by omega))
      rw [h26, h27, h28, h29, h30, h31] at hr
      exact runs_liftStmtFF_preserve (by decide : 37 ≤ 95) hr
    · dsimp only [↓reduceIte, extOsOff, Nat.add_zero]
      have hr := emitKitaevDecodeRevAt37_spec (m := m) (w := w) σ pos hkd_top
        (by rw [h29]; exact hL1) (by rw [h30]; exact hcw2)
        (by rw [h28]; omega)
        (by rw [h26, h29, h28]; omega)
        (by rw [h27, h29]; unfold extCOff; omega)
        (by rw [h31, h30]; unfold extSubOff; omega)
        (by rw [h26, h29, h28, h31]; unfold extSubOff; exact Or.inl (by omega))
        (by rw [h27, h29, h31]; unfold extCOff extSubOff; exact Or.inl (by omega))
      rw [h26, h27, h28, h29, h30, h31] at hr
      exact runs_liftStmtFF_preserve (by decide : 37 ≤ 95) hr
  have z26 := zeroReg_spec (w := w) 26 p ρ1 pos h26
  set ρ2 := setR ρ1 26 0
  have z27 := zeroReg_spec (w := w) 27 (p + extCOff n) ρ2 pos (by dsimp [ρ2]; rw [setR96_ne (by decide)]; exact h27)
  set ρ3 := setR ρ2 27 0
  have z28 := zeroReg_spec (w := w) 28 S ρ3 pos (by dsimp [ρ3, ρ2]; repeat rw [setR96_ne (by decide)]; exact h28)
  set ρ4 := setR ρ3 28 0
  have z29 := zeroReg_spec (w := w) 29 L ρ4 pos (by dsimp [ρ4, ρ3, ρ2]; repeat rw [setR96_ne (by decide)]; exact h29)
  set ρ5 := setR ρ4 29 0
  have z30 := zeroReg_spec (w := w) 30 cw ρ5 pos (by dsimp [ρ5, ρ4, ρ3, ρ2]; repeat rw [setR96_ne (by decide)]; exact h30)
  set ρ6 := setR ρ5 30 0
  have z31 := zeroReg_spec (w := w) 31 (p + extSubOff n) ρ6 pos (by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2]; repeat rw [setR96_ne (by decide)]; exact h31)
  have hEndEq : setR ρ6 31 0 = ρ := by
    funext i
    by_cases h31 : i.val = 31
    · have : i = 31 := Fin.ext h31; subst this; rw [setR_same, hz 31 (by decide)]
    · rw [setR96_ne h31]; dsimp [ρ6]
      by_cases h30 : i.val = 30
      · have : i = 30 := Fin.ext h30; subst this; rw [setR_same, hz 30 (by decide)]
      · rw [setR96_ne h30]; dsimp [ρ5]
        by_cases h29 : i.val = 29
        · have : i = 29 := Fin.ext h29; subst this; rw [setR_same, hz 29 (by decide)]
        · rw [setR96_ne h29]; dsimp [ρ4]
          by_cases h28 : i.val = 28
          · have : i = 28 := Fin.ext h28; subst this; rw [setR_same, hz 28 (by decide)]
          · rw [setR96_ne h28]; dsimp [ρ3]
            by_cases h27 : i.val = 27
            · have : i = 27 := Fin.ext h27; subst this; rw [setR_same, hz 27 (by decide)]
            · rw [setR96_ne h27]; dsimp [ρ2]
              by_cases h26 : i.val = 26
              · have : i = 26 := Fin.ext h26; subst this; rw [setR_same, hz 26 (by decide)]
              · rw [setR96_ne h26]; dsimp [ρ1]
                rw [setR96_ne h31, setR96_ne h30, setR96_ne h29, setR96_ne h28, setR96_ne h27, setR96_ne h26]
  rw [hEndEq] at z31
  have s3 := runs_seq z26 (runs_seq z27 (runs_seq z28 (runs_seq z29 (runs_seq z30 z31))))
  simp only [List.nil_append] at s3
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  unfold extCOff extSubOff; omega

/-- Step 3 of `extractCopyFwdG`: emit `copyG (cOff + 2*L*S + 1 + icAb w') (p + extAOff n) w'` (or `.reverse`).
    Preserves all registers `0..95`. -/
def emitExtCopy2_95 (rev : Bool) : Stmt 95 :=
  .seq (addCopies 81 0 78 1)
  (.seq (addCopies 94 0 78 1)
  (.seq (.inc 0)
  (.seq (addCopies 95 0 78 1)
  (.seq (addCopies 84 1 78 1)
  (.seq (addCopies 88 1 78 1)
  (.seq (addCopies 89 2 78 1)
  (.seq (liftStmtRS (by decide : 25 ≤ 95) (if rev then RMEmitGcd.emitCopyRevAt 0 1 2 else RMEmitGcd.emitCopyAt 0 1 2))
  (.seq (zeroReg 0) (.seq (zeroReg 1) (zeroReg 2))))))))))

theorem emitExtCopy2_95_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (n cOff p w' L : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h81 : ρ 81 = cOff) (h84 : ρ 84 = p) (h88 : ρ 88 = extOsW n)
    (h89 : ρ 89 = w') (h94 : ρ 94 = 2 * L * sweepS n) (h95 : ρ 95 = icAb w')
    (hwn : w' ≤ n + 5)
    (hcm : cOff + step1WiresNA w' L (sweepS n) ≤ m)
    (hpm : p + extractWorkSize n ≤ m)
    (hdisj : cOff + step1WiresNA w' L (sweepS n) ≤ p ∨ p + extractWorkSize n ≤ cOff) :
    Runs w (emitExtCopy2_95 rev) ρ pos ρ pos (w' * (192 * m + 40) + 270 * m + 300)
      (encodeQuantumGates (compile m (if rev
        then (copyG (cOff + 2 * L * sweepS n + 1 + icAb w') (p + extAOff n) w').reverse
        else copyG (cOff + 2 * L * sweepS n + 1 + icAb w') (p + extAOff n) w'))) := by
  have hstep_eq : step1WiresNA w' L (sweepS n) = w' + kIC w' + 1 + 1 + 2 * L * sweepS n := by
    unfold step1WiresNA; rw [kitSched_length]
  have hic_le : icAb w' ≤ kIC w' := by unfold icAb kIC powSize; omega
  have hEx_eq : extractWorkSize n = extOsW n + 4 * (n + 5) + 2 + extSubW n := rfl
  have hsrc_m : (cOff + 2 * L * sweepS n + 1 + icAb w') + w' ≤ m := by omega
  have hdst_m : (p + extAOff n) + w' ≤ m := by unfold extAOff; omega
  have hne : cOff + 2 * L * sweepS n + 1 + icAb w' ≠ p + extAOff n := by
    unfold extAOff; rcases hdisj with h | h <;> omega
  have s1 := addCopies_spec (w := w) (k := 95) 81 0 78 (by decide) (by decide) (by decide) 1 ρ pos (hz 78 (by decide))
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ 81)
  have s2 := addCopies_spec (w := w) (k := 95) 94 0 78 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by dsimp [ρ1]; rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ2 := setR ρ1 0 (ρ1 0 + 1 * ρ1 94)
  have s3 : Runs w (.inc 0) ρ2 pos (setR ρ2 0 (ρ2 0 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 0 ρ2 pos⟩
  set ρ3 := setR ρ2 0 (ρ2 0 + 1)
  have s4 := addCopies_spec (w := w) (k := 95) 95 0 78 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by dsimp [ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]
        exact hz 78 (by decide))
  set ρ4 := setR ρ3 0 (ρ3 0 + 1 * ρ3 95)
  have s5 := addCopies_spec (w := w) (k := 95) 84 1 78 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]
        exact hz 78 (by decide))
  set ρ5 := setR ρ4 1 (ρ4 1 + 1 * ρ4 84)
  have s6 := addCopies_spec (w := w) (k := 95) 88 1 78 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]
        exact hz 78 (by decide))
  set ρ6 := setR ρ5 1 (ρ5 1 + 1 * ρ5 88)
  have s7 := addCopies_spec (w := w) (k := 95) 89 2 78 (by decide) (by decide) (by decide) 1 ρ6 pos
    (by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]
        exact hz 78 (by decide))
  set ρ7 := setR ρ6 2 (ρ6 2 + 1 * ρ6 89)
  have h7_0 : ρ7 0 = cOff + 2 * L * sweepS n + 1 + icAb w' := by
    dsimp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide),
        setR_same, setR_same, setR_same, setR_same]
    repeat rw [setR96_ne (by decide)]
    rw [hz 0 (by decide), h81, h94, h95]; omega
  have h7_1 : ρ7 1 = p + extAOff n := by
    dsimp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR96_ne (by decide), setR_same, setR_same]
    repeat rw [setR96_ne (by decide)]
    rw [hz 1 (by decide), h84, h88]; unfold extAOff; omega
  have h7_2 : ρ7 2 = w' := by
    dsimp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_same]
    repeat rw [setR96_ne (by decide)]
    rw [hz 2 (by decide), h89]; omega
  set σ : Regs 25 := fun i => ρ7 (liftRegRS (by decide : 25 ≤ 95) i)
  have hσ0 : σ 0 = cOff + 2 * L * sweepS n + 1 + icAb w' := h7_0
  have hσ1 : σ 1 = p + extAOff n := h7_1
  have hσ2 : σ 2 = w' := h7_2
  have h7_zf : RMEmitGcd.ZeroFrom 14 σ := by
    intro i hi; dsimp [σ, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, liftRegRS]
    rw [setR96_ne (by change i.val ≠ 2; omega), setR96_ne (by change i.val ≠ 1; omega),
        setR96_ne (by change i.val ≠ 1; omega), setR96_ne (by change i.val ≠ 0; omega),
        setR96_ne (by change i.val ≠ 0; omega), setR96_ne (by change i.val ≠ 0; omega),
        setR96_ne (by change i.val ≠ 0; omega)]
    exact hz _ (by change i.val < 79; omega)
  have s8 : Runs w (liftStmtRS (by decide : 25 ≤ 95) (if rev then RMEmitGcd.emitCopyRevAt 0 1 2 else RMEmitGcd.emitCopyAt 0 1 2))
      ρ7 pos ρ7 pos (w' * (192 * m + 40) + 128 * m + 80)
      (encodeQuantumGates (compile m (if rev
        then (copyG (cOff + 2 * L * sweepS n + 1 + icAb w') (p + extAOff n) w').reverse
        else copyG (cOff + 2 * L * sweepS n + 1 + icAb w') (p + extAOff n) w'))) := by
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hr := RMEmitGcd.emitCopyAt_spec (m := m) (w := w) 0 1 2 (by decide) (by decide) (by decide)
        σ pos h7_zf (by rw [hσ0, hσ2]; exact hsrc_m) (by rw [hσ1, hσ2]; exact hdst_m) (by rw [hσ0, hσ1]; exact hne)
      rw [hσ0, hσ1, hσ2] at hr
      have hmul : w' * (192 * m + 27) ≤ w' * (192 * m + 40) := Nat.mul_le_mul_left w' (by omega)
      exact runs_mono (by omega) (runs_liftStmtFF_preserve (by decide : 25 ≤ 95) hr)
    · simp only [↓reduceIte]
      have hr := RMEmitGcd.emitCopyRevAt_spec (m := m) (w := w) 0 1 2 (by decide) (by decide) (by decide)
        σ pos h7_zf (by rw [hσ0, hσ2]; exact hsrc_m) (by rw [hσ1, hσ2]; exact hdst_m) (by rw [hσ0, hσ1]; exact hne)
      rw [hσ0, hσ1, hσ2] at hr
      exact runs_liftStmtFF_preserve (by decide : 25 ≤ 95) hr
  have z0 := zeroReg_spec (w := w) 0 (cOff + 2 * L * sweepS n + 1 + icAb w') ρ7 pos h7_0
  set ρ8 := setR ρ7 0 0
  have z1 := zeroReg_spec (w := w) 1 (p + extAOff n) ρ8 pos (by dsimp [ρ8]; rw [setR96_ne (by decide), h7_1])
  set ρ9 := setR ρ8 1 0
  have z2 := zeroReg_spec (w := w) 2 w' ρ9 pos (by dsimp [ρ9, ρ8]; repeat rw [setR96_ne (by decide)]; exact h7_2)
  have hEndEq : setR ρ9 2 0 = ρ := by
    funext i
    by_cases h2 : i.val = 2
    · have : i = 2 := Fin.ext h2; subst this; rw [setR_same, hz 2 (by decide)]
    · rw [setR96_ne h2]; dsimp [ρ9]
      by_cases h1 : i.val = 1
      · have : i = 1 := Fin.ext h1; subst this; rw [setR_same, hz 1 (by decide)]
      · rw [setR96_ne h1]; dsimp [ρ8]
        by_cases h0 : i.val = 0
        · have : i = 0 := Fin.ext h0; subst this; rw [setR_same, hz 0 (by decide)]
        · rw [setR96_ne h0]; dsimp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
          rw [setR96_ne h2, setR96_ne h1, setR96_ne h1, setR96_ne h0, setR96_ne h0, setR96_ne h0, setR96_ne h0]
  rw [hEndEq] at z2
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq z0 (runs_seq z1 z2)))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  have h1_94 : ρ1 94 = 2 * L * sweepS n := by dsimp [ρ1]; rw [setR96_ne (by decide), h94]
  have h3_95 : ρ3 95 = icAb w' := by dsimp [ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact h95
  have h4_84 : ρ4 84 = p := by dsimp [ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact h84
  have h5_88 : ρ5 88 = extOsW n := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact h88
  have h6_89 : ρ6 89 = w' := by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact h89
  rw [h81, h1_94, h3_95, h4_84, h5_88, h6_89]; unfold extAOff; omega

/-- Step 4 of `extractCopyFwdG`: emit `[AG.x (p + extQOff n + (L + 3))]` (self-inverse).
    Preserves all registers `0..95`. -/
def emitExtFlipQ95 : Stmt 95 :=
  .seq (addCopies 84 0 78 1)
  (.seq (addCopies 88 0 78 1)
  (.seq (addLin 79 0 78 1 8)
  (.seq (addCopies 90 0 78 1)
  (.seq (emitQX 0 1 2 3 4)
        (zeroReg 0)))))

theorem emitExtFlipQ95_spec {m : Nat} {w : List OutSym}
    (n p L : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h79 : ρ 79 = n) (h84 : ρ 84 = p) (h88 : ρ 88 = extOsW n) (h90 : ρ 90 = L)
    (hLn : L ≤ n + 1) (hpm : p + extractWorkSize n ≤ m) :
    Runs w emitExtFlipQ95 ρ pos ρ pos (170 * m + 120)
      (encodeQuantumGates (compile m [AG.x (p + extQOff n + (L + 3))])) := by
  have hEx_eq : extractWorkSize n = extOsW n + 4 * (n + 5) + 2 + extSubW n := rfl
  have hlt : p + extQOff n + (L + 3) < m := by unfold extQOff; omega
  have s1 := addCopies_spec (w := w) (k := 95) 84 0 78 (by decide) (by decide) (by decide) 1 ρ pos (hz 78 (by decide))
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ 84)
  have s2 := addCopies_spec (w := w) (k := 95) 88 0 78 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by dsimp [ρ1]; rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ2 := setR ρ1 0 (ρ1 0 + 1 * ρ1 88)
  have s3 := addLin_spec (w := w) (k := 95) 79 0 78 (by decide) (by decide) (by decide) 1 8 ρ2 pos
    (by dsimp [ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ3 := setR ρ2 0 (ρ2 0 + 1 * ρ2 79 + 8)
  have s4 := addCopies_spec (w := w) (k := 95) 90 0 78 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by dsimp [ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ4 := setR ρ3 0 (ρ3 0 + 1 * ρ3 90)
  have h4_0 : ρ4 0 = p + extQOff n + (L + 3) := by
    dsimp [ρ4, ρ3, ρ2, ρ1]
    rw [setR_same, setR_same, setR_same, setR_same]
    repeat rw [setR96_ne (by decide)]
    rw [hz 0 (by decide), h84, h88, h79, h90]; unfold extQOff; omega
  have s5 := emitQX_spec (m := m) (w := w) 0 1 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ4 pos
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 1 (by decide))
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 2 (by decide))
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 3 (by decide))
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 4 (by decide))
    ⟨p + extQOff n + (L + 3), hlt⟩ h4_0
  have z0 := zeroReg_spec (w := w) 0 (p + extQOff n + (L + 3)) ρ4 pos h4_0
  have hEndEq : setR ρ4 0 0 = ρ := by
    funext i
    by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0; subst this; rw [setR_same, hz 0 (by decide)]
    · rw [setR96_ne h0]; dsimp [ρ4, ρ3, ρ2, ρ1]
      rw [setR96_ne h0, setR96_ne h0, setR96_ne h0, setR96_ne h0]
  rw [hEndEq] at z0
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 z0))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout : encodeQuantumGate (.x ⟨p + extQOff n + (L + 3), hlt⟩) =
      encodeQuantumGates (compile m [AG.x (p + extQOff n + (L + 3))]) := by
    simp [compile, AG.toQ, hlt, encodeQuantumGates]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have h1_88 : ρ1 88 = extOsW n := by dsimp [ρ1]; rw [setR96_ne (by decide), h88]
  have h2_79 : ρ2 79 = n := by dsimp [ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact h79
  have h3_90 : ρ3 90 = L := by dsimp [ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact h90
  rw [h84, h1_88, h2_79, h3_90]; unfold extQOff; omega

/-- Helper: load regs `62..69` for `emitFindSplitDivisor77` inside `Stmt 95`. -/
def loadExtFsdArgs95 : Stmt 95 :=
  .seq (addCopies 80 62 78 1)
  (.seq (addCopies 84 63 78 1)
  (.seq (addCopies 88 63 78 1)
  (.seq (addCopies 63 64 78 1)
  (.seq (addLin 79 64 78 1 5)
  (.seq (addCopies 63 65 78 1)
  (.seq (addLin 79 65 78 2 10)
  (.seq (addCopies 63 66 78 1)
  (.seq (addLin 79 66 78 3 15)
  (.seq (addLin 79 67 78 1 4)
  (.seq (addLin 79 68 78 2 11)
  (.seq (addCopies 63 69 78 1)
        (addLin 79 69 78 4 22))))))))))))

def zeroExtFsdArgs95 : Stmt 95 :=
  .seq (zeroReg 62) (.seq (zeroReg 63) (.seq (zeroReg 64) (.seq (zeroReg 65)
  (.seq (zeroReg 66) (.seq (zeroReg 67) (.seq (zeroReg 68) (zeroReg 69)))))))

private theorem loadExtFsdArgs95_spec {m : Nat} {w : List OutSym}
    (n MsBase p : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h79 : ρ 79 = n) (h80 : ρ 80 = MsBase)
    (h84 : ρ 84 = p) (h88 : ρ 88 = extOsW n)
    (hMsm : MsBase ≤ m) (hpm : p + extractWorkSize n ≤ m) :
    Runs w loadExtFsdArgs95 ρ pos
      (setR (setR (setR (setR (setR (setR (setR (setR ρ 62 MsBase) 63 (p + extAOff n))
        64 (p + extQOff n)) 65 (p + extCOff n)) 66 (p + extDOff n)) 67 (n + 4))
        68 (2 * n + 11)) 69 (p + extSubOff n))
      pos (260 * m + 400) [] := by
  have hEx_eq : extractWorkSize n = extOsW n + 4 * (n + 5) + 2 + extSubW n := rfl
  have s1 := addCopies_spec (w := w) (k := 95) 80 62 78 (by decide) (by decide) (by decide) 1 ρ pos (hz 78 (by decide))
  set ρ1 := setR ρ 62 (ρ 62 + 1 * ρ 80)
  have s2 := addCopies_spec (w := w) (k := 95) 84 63 78 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by dsimp [ρ1]; rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ2 := setR ρ1 63 (ρ1 63 + 1 * ρ1 84)
  have s3 := addCopies_spec (w := w) (k := 95) 88 63 78 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by dsimp [ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ3 := setR ρ2 63 (ρ2 63 + 1 * ρ2 88)
  have h3_63 : ρ3 63 = p + extAOff n := by
    dsimp [ρ3, ρ2, ρ1]; rw [setR_same, setR_same]; repeat rw [setR96_ne (by decide)]
    rw [hz 63 (by decide), h84, h88]; unfold extAOff; omega
  have s4 := addCopies_spec (w := w) (k := 95) 63 64 78 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by dsimp [ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ4 := setR ρ3 64 (ρ3 64 + 1 * ρ3 63)
  have s5 := addLin_spec (w := w) (k := 95) 79 64 78 (by decide) (by decide) (by decide) 1 5 ρ4 pos
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ5 := setR ρ4 64 (ρ4 64 + 1 * ρ4 79 + 5)
  have s6 := addCopies_spec (w := w) (k := 95) 63 65 78 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ6 := setR ρ5 65 (ρ5 65 + 1 * ρ5 63)
  have s7 := addLin_spec (w := w) (k := 95) 79 65 78 (by decide) (by decide) (by decide) 2 10 ρ6 pos
    (by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ7 := setR ρ6 65 (ρ6 65 + 2 * ρ6 79 + 10)
  have s8 := addCopies_spec (w := w) (k := 95) 63 66 78 (by decide) (by decide) (by decide) 1 ρ7 pos
    (by dsimp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ8 := setR ρ7 66 (ρ7 66 + 1 * ρ7 63)
  have s9 := addLin_spec (w := w) (k := 95) 79 66 78 (by decide) (by decide) (by decide) 3 15 ρ8 pos
    (by dsimp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ9 := setR ρ8 66 (ρ8 66 + 3 * ρ8 79 + 15)
  have s10 := addLin_spec (w := w) (k := 95) 79 67 78 (by decide) (by decide) (by decide) 1 4 ρ9 pos
    (by dsimp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ10 := setR ρ9 67 (ρ9 67 + 1 * ρ9 79 + 4)
  have s11 := addLin_spec (w := w) (k := 95) 79 68 78 (by decide) (by decide) (by decide) 2 11 ρ10 pos
    (by dsimp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ11 := setR ρ10 68 (ρ10 68 + 2 * ρ10 79 + 11)
  have s12 := addCopies_spec (w := w) (k := 95) 63 69 78 (by decide) (by decide) (by decide) 1 ρ11 pos
    (by dsimp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ12 := setR ρ11 69 (ρ11 69 + 1 * ρ11 63)
  have s13 := addLin_spec (w := w) (k := 95) 79 69 78 (by decide) (by decide) (by decide) 4 22 ρ12 pos
    (by dsimp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  have h5_63 : ρ5 63 = p + extAOff n := by dsimp [ρ5, ρ4]; repeat rw [setR96_ne (by decide)]; exact h3_63
  have h7_63 : ρ7 63 = p + extAOff n := by dsimp [ρ7, ρ6]; repeat rw [setR96_ne (by decide)]; exact h5_63
  have h11_63 : ρ11 63 = p + extAOff n := by dsimp [ρ11, ρ10, ρ9, ρ8]; repeat rw [setR96_ne (by decide)]; exact h7_63
  have h4_79 : ρ4 79 = n := by dsimp [ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact h79
  have h6_79 : ρ6 79 = n := by dsimp [ρ6, ρ5]; repeat rw [setR96_ne (by decide)]; exact h4_79
  have h8_79 : ρ8 79 = n := by dsimp [ρ8, ρ7]; repeat rw [setR96_ne (by decide)]; exact h6_79
  have h9_79 : ρ9 79 = n := by dsimp [ρ9]; rw [setR96_ne (by decide)]; exact h8_79
  have h10_79 : ρ10 79 = n := by dsimp [ρ10]; rw [setR96_ne (by decide)]; exact h9_79
  have h12_79 : ρ12 79 = n := by dsimp [ρ12, ρ11]; repeat rw [setR96_ne (by decide)]; exact h10_79
  have hEndEq : setR ρ12 69 (ρ12 69 + 4 * ρ12 79 + 22) =
      setR (setR (setR (setR (setR (setR (setR (setR ρ 62 MsBase) 63 (p + extAOff n))
        64 (p + extQOff n)) 65 (p + extCOff n)) 66 (p + extDOff n)) 67 (n + 4))
        68 (2 * n + 11)) 69 (p + extSubOff n) := by
    funext i
    by_cases h69 : i.val = 69
    · have : i = 69 := Fin.ext h69; subst this
      rw [setR_same, setR_same, h12_79]; dsimp [ρ12]; rw [setR_same, h11_63]
      dsimp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]
      rw [hz 69 (by decide)]; unfold extAOff extSubOff; omega
    · rw [setR96_ne h69, setR96_ne h69]; dsimp [ρ12]; rw [setR96_ne h69]
      by_cases h68 : i.val = 68
      · have : i = 68 := Fin.ext h68; subst this
        dsimp [ρ11]; rw [setR_same, setR_same, h10_79]
        dsimp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]
        rw [hz 68 (by decide)]; omega
      · rw [setR96_ne h68]; dsimp [ρ11]; rw [setR96_ne h68]
        by_cases h67 : i.val = 67
        · have : i = 67 := Fin.ext h67; subst this
          dsimp [ρ10]; rw [setR_same, setR_same, h9_79]
          dsimp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]
          rw [hz 67 (by decide)]; omega
        · rw [setR96_ne h67]; dsimp [ρ10]; rw [setR96_ne h67]
          by_cases h66 : i.val = 66
          · have : i = 66 := Fin.ext h66; subst this
            dsimp [ρ9]; rw [setR_same, setR_same, h8_79]; dsimp [ρ8]; rw [setR_same, h7_63]
            dsimp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]
            rw [hz 66 (by decide)]; unfold extAOff extDOff; omega
          · rw [setR96_ne h66]; dsimp [ρ9, ρ8]; rw [setR96_ne h66, setR96_ne h66]
            by_cases h65 : i.val = 65
            · have : i = 65 := Fin.ext h65; subst this
              dsimp [ρ7]; rw [setR_same, setR_same, h6_79]; dsimp [ρ6]; rw [setR_same, h5_63]
              dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]
              rw [hz 65 (by decide)]; unfold extAOff extCOff; omega
            · rw [setR96_ne h65]; dsimp [ρ7, ρ6]; rw [setR96_ne h65, setR96_ne h65]
              by_cases h64 : i.val = 64
              · have : i = 64 := Fin.ext h64; subst this
                dsimp [ρ5]; rw [setR_same, setR_same, h4_79]; dsimp [ρ4]; rw [setR_same, h3_63]
                dsimp [ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]
                rw [hz 64 (by decide)]; unfold extAOff extQOff; omega
              · rw [setR96_ne h64]; dsimp [ρ5, ρ4]; rw [setR96_ne h64, setR96_ne h64]
                by_cases h63 : i.val = 63
                · have : i = 63 := Fin.ext h63; subst this; rw [setR_same, h3_63]
                · rw [setR96_ne h63]; dsimp [ρ3, ρ2]; rw [setR96_ne h63, setR96_ne h63]
                  by_cases h62 : i.val = 62
                  · have : i = 62 := Fin.ext h62; subst this
                    dsimp [ρ1]; rw [setR_same, setR_same, hz 62 (by decide), h80]; omega
                  · rw [setR96_ne h62]; dsimp [ρ1]; rw [setR96_ne h62]
  rw [hEndEq] at s13
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 s13)))))))))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have h1_84 : ρ1 84 = p := by dsimp [ρ1]; rw [setR96_ne (by decide), h84]
  have h2_88 : ρ2 88 = extOsW n := by dsimp [ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact h88
  rw [h80, h1_84, h2_88, h3_63, h4_79, h5_63, h6_79, h7_63, h8_79, h9_79, h10_79, h11_63, h12_79]
  unfold extAOff; omega

/-- Step 5 of `extractCopyFwdG`: emit `findSplitDivisorG` (or `.reverse`). Preserves all regs `0..95`. -/
def emitExtFsd95 (rev : Bool) : Stmt 95 :=
  .seq loadExtFsdArgs95
  (.seq (liftStmtRS (by decide : 77 ≤ 95) (emitFindSplitDivisor77 rev))
        zeroExtFsdArgs95)

theorem emitExtFsd95_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (n MsBase p : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h79 : ρ 79 = n) (h80 : ρ 80 = MsBase)
    (h84 : ρ 84 = p) (h88 : ρ 88 = extOsW n)
    (hMsm : MsBase + (n + 5) ≤ m) (hpm : p + extractWorkSize n ≤ m)
    (hMsDisj : MsBase + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ MsBase) :
    Runs w (emitExtFsd95 rev) ρ pos ρ pos
      (findSplitDivisorCost (2 * n + 11) (n + 4) m + 360 * m + 500)
      (encodeQuantumGates (compile m (if rev
        then (findSplitDivisorG MsBase (p + extAOff n) (p + extQOff n) (p + extCOff n) (p + extDOff n)
          (n + 4) (2 * n + 11) (p + extSubOff n)).reverse
        else findSplitDivisorG MsBase (p + extAOff n) (p + extQOff n) (p + extCOff n) (p + extDOff n)
          (n + 4) (2 * n + 11) (p + extSubOff n)))) := by
  have hEx_eq : extractWorkSize n = extOsW n + 4 * (n + 5) + 2 + extSubW n := rfl
  have hfsd_le : findSplitDivisorSize (n + 4) (2 * n + 11) ≤ extSubW n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have s1 := loadExtFsdArgs95_spec (m := m) (w := w) n MsBase p ρ pos hz h79 h80 h84 h88 (by omega) hpm
  set ρ1 := setR (setR (setR (setR (setR (setR (setR (setR ρ 62 MsBase) 63 (p + extAOff n))
    64 (p + extQOff n)) 65 (p + extCOff n)) 66 (p + extDOff n)) 67 (n + 4))
    68 (2 * n + 11)) 69 (p + extSubOff n)
  set σ : Regs 77 := fun i => ρ1 (liftRegRS (by decide : 77 ≤ 95) i)
  have h62 : σ 62 = MsBase := by dsimp [σ, ρ1, liftRegRS, setR]; rfl
  have h63 : σ 63 = p + extAOff n := by dsimp [σ, ρ1, liftRegRS, setR]; rfl
  have h64 : σ 64 = p + extQOff n := by dsimp [σ, ρ1, liftRegRS, setR]; rfl
  have h65 : σ 65 = p + extCOff n := by dsimp [σ, ρ1, liftRegRS, setR]; rfl
  have h66 : σ 66 = p + extDOff n := by dsimp [σ, ρ1, liftRegRS, setR]; rfl
  have h67 : σ 67 = n + 4 := by dsimp [σ, ρ1, liftRegRS, setR]; rfl
  have h68 : σ 68 = 2 * n + 11 := by dsimp [σ, ρ1, liftRegRS, setR]; rfl
  have h69 : σ 69 = p + extSubOff n := by dsimp [σ, ρ1, liftRegRS, setR]; rfl
  have htop : TopZero77_8 σ := by
    intro i hi; dsimp [σ, ρ1, liftRegRS]
    rw [setR96_ne (by rcases hi with h | h <;> change i.val ≠ 69 <;> omega),
        setR96_ne (by rcases hi with h | h <;> change i.val ≠ 68 <;> omega),
        setR96_ne (by rcases hi with h | h <;> change i.val ≠ 67 <;> omega),
        setR96_ne (by rcases hi with h | h <;> change i.val ≠ 66 <;> omega),
        setR96_ne (by rcases hi with h | h <;> change i.val ≠ 65 <;> omega),
        setR96_ne (by rcases hi with h | h <;> change i.val ≠ 64 <;> omega),
        setR96_ne (by rcases hi with h | h <;> change i.val ≠ 63 <;> omega),
        setR96_ne (by rcases hi with h | h <;> change i.val ≠ 62 <;> omega)]
    exact hz _ (by change i.val < 79; omega)
  have hr := emitFindSplitDivisor77_spec (m := m) (w := w) rev σ pos htop
    (by rw [h67]; omega)
    (by rw [h62, h67]; omega)
    (by rw [h63, h67]; unfold extAOff; omega)
    (by rw [h64, h67]; unfold extQOff; omega)
    (by rw [h65, h67]; unfold extCOff; omega)
    (by rw [h66, h67]; unfold extDOff; omega)
    (by rw [h69, h67, h68]; unfold extSubOff; omega)
    (by rw [h62, h67, h69, h68]; unfold Out extSubOff; rcases hMsDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    (by rw [h63, h67, h69, h68]; unfold Out extAOff extSubOff; exact Or.inl (by omega))
    (by rw [h64, h67, h69, h68]; unfold Out extQOff extSubOff; exact Or.inl (by omega))
    (by rw [h65, h67, h69, h68]; unfold Out extCOff extSubOff; exact Or.inl (by omega))
    (by rw [h66, h67, h69, h68]; unfold Out extDOff extSubOff; exact Or.inl (by omega))
  rw [h62, h63, h64, h65, h66, h67, h68, h69] at hr
  have s2 := runs_liftStmtFF_preserve (by decide : 77 ≤ 95) hr
  have z62 := zeroReg_spec (w := w) 62 MsBase ρ1 pos h62
  set ρ2 := setR ρ1 62 0
  have z63 := zeroReg_spec (w := w) 63 (p + extAOff n) ρ2 pos (by dsimp [ρ2]; rw [setR96_ne (by decide)]; exact h63)
  set ρ3 := setR ρ2 63 0
  have z64 := zeroReg_spec (w := w) 64 (p + extQOff n) ρ3 pos (by dsimp [ρ3, ρ2]; repeat rw [setR96_ne (by decide)]; exact h64)
  set ρ4 := setR ρ3 64 0
  have z65 := zeroReg_spec (w := w) 65 (p + extCOff n) ρ4 pos (by dsimp [ρ4, ρ3, ρ2]; repeat rw [setR96_ne (by decide)]; exact h65)
  set ρ5 := setR ρ4 65 0
  have z66 := zeroReg_spec (w := w) 66 (p + extDOff n) ρ5 pos (by dsimp [ρ5, ρ4, ρ3, ρ2]; repeat rw [setR96_ne (by decide)]; exact h66)
  set ρ6 := setR ρ5 66 0
  have z67 := zeroReg_spec (w := w) 67 (n + 4) ρ6 pos (by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2]; repeat rw [setR96_ne (by decide)]; exact h67)
  set ρ7 := setR ρ6 67 0
  have z68 := zeroReg_spec (w := w) 68 (2 * n + 11) ρ7 pos (by dsimp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2]; repeat rw [setR96_ne (by decide)]; exact h68)
  set ρ8 := setR ρ7 68 0
  have z69 := zeroReg_spec (w := w) 69 (p + extSubOff n) ρ8 pos (by dsimp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2]; repeat rw [setR96_ne (by decide)]; exact h69)
  have hEndEq : setR ρ8 69 0 = ρ := by
    funext i
    by_cases h9 : i.val = 69
    · have : i = 69 := Fin.ext h9; subst this; rw [setR_same, hz 69 (by decide)]
    · rw [setR96_ne h9]; dsimp [ρ8]
      by_cases h8 : i.val = 68
      · have : i = 68 := Fin.ext h8; subst this; rw [setR_same, hz 68 (by decide)]
      · rw [setR96_ne h8]; dsimp [ρ7]
        by_cases h7 : i.val = 67
        · have : i = 67 := Fin.ext h7; subst this; rw [setR_same, hz 67 (by decide)]
        · rw [setR96_ne h7]; dsimp [ρ6]
          by_cases h6 : i.val = 66
          · have : i = 66 := Fin.ext h6; subst this; rw [setR_same, hz 66 (by decide)]
          · rw [setR96_ne h6]; dsimp [ρ5]
            by_cases h5 : i.val = 65
            · have : i = 65 := Fin.ext h5; subst this; rw [setR_same, hz 65 (by decide)]
            · rw [setR96_ne h5]; dsimp [ρ4]
              by_cases h4 : i.val = 64
              · have : i = 64 := Fin.ext h4; subst this; rw [setR_same, hz 64 (by decide)]
              · rw [setR96_ne h4]; dsimp [ρ3]
                by_cases h3 : i.val = 63
                · have : i = 63 := Fin.ext h3; subst this; rw [setR_same, hz 63 (by decide)]
                · rw [setR96_ne h3]; dsimp [ρ2]
                  by_cases h2 : i.val = 62
                  · have : i = 62 := Fin.ext h2; subst this; rw [setR_same, hz 62 (by decide)]
                  · rw [setR96_ne h2]; dsimp [ρ1]
                    rw [setR96_ne h9, setR96_ne h8, setR96_ne h7, setR96_ne h6,
                        setR96_ne h5, setR96_ne h4, setR96_ne h3, setR96_ne h2]
  rw [hEndEq] at z69
  have s3 := runs_seq z62 (runs_seq z63 (runs_seq z64 (runs_seq z65 (runs_seq z66 (runs_seq z67 (runs_seq z68 z69))))))
  simp only [List.nil_append] at s3
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  unfold extAOff extQOff extCOff extDOff extSubOff; omega

/-- Full forward (or reverse) half of `extractCopyG`. Preserves all registers `0..95`. -/
def emitExtractCopyFwd95 (rev : Bool) : Stmt 95 :=
  if rev then
    .seq (emitExtFsd95 true)
    (.seq emitExtFlipQ95
    (.seq (emitExtCopy2_95 true)
    (.seq (emitExtKitaev95 true)
          (emitExtCopy1_95 true))))
  else
    .seq (emitExtCopy1_95 false)
    (.seq (emitExtKitaev95 false)
    (.seq (emitExtCopy2_95 false)
    (.seq emitExtFlipQ95
          (emitExtFsd95 false))))

def extCopyFwdCost (n w' m : Nat) : Nat :=
  (2 * sweepL w' * sweepS n + w') * (192 * m + 40) +
  kitaevDecodeCost (sweepS n) (sweepL w') (kitaevCounterWidth (sweepS n)) m +
  findSplitDivisorCost (2 * n + 11) (n + 4) m + 1500 * m + 1700

theorem emitExtractCopyFwd95_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (n MsBase cOff p w' : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h79 : ρ 79 = n) (h80 : ρ 80 = MsBase) (h81 : ρ 81 = cOff)
    (h84 : ρ 84 = p) (h85 : ρ 85 = sweepS n) (h86 : ρ 86 = kitaevCounterWidth (sweepS n))
    (h88 : ρ 88 = extOsW n) (h89 : ρ 89 = w') (h90 : ρ 90 = sweepL w')
    (h94 : ρ 94 = 2 * sweepL w' * sweepS n) (h95 : ρ 95 = icAb w')
    (hw' : w' ≤ n / 2)
    (hMsm : MsBase + (n + 5) ≤ m)
    (hcm : cOff + step1WiresNA w' (sweepL w') (sweepS n) ≤ m)
    (hpm : p + extractWorkSize n ≤ m)
    (hMsDisj : MsBase + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ MsBase)
    (hcDisj : cOff + step1WiresNA w' (sweepL w') (sweepS n) ≤ p ∨ p + extractWorkSize n ≤ cOff) :
    Runs w (emitExtractCopyFwd95 rev) ρ pos ρ pos (extCopyFwdCost n w' m)
      (encodeQuantumGates (compile m (if rev
        then (extractCopyFwdG MsBase cOff w' n p).reverse
        else extractCopyFwdG MsBase cOff w' n p))) := by
  set L := sweepL w'
  have hL1 : 1 ≤ L := by dsimp [L, sweepL]; omega
  have hLn : L ≤ n + 1 := by dsimp [L, sweepL]; omega
  have hwn : w' ≤ n + 5 := by omega
  have hEx_eq : extractWorkSize n = extOsW n + 4 * (n + 5) + 2 + extSubW n := rfl
  have hstep_eq : step1WiresNA w' L (sweepS n) = w' + kIC w' + 1 + 1 + 2 * L * sweepS n := by
    unfold step1WiresNA; rw [kitSched_length]
  have hos_le : 2 * L * sweepS n ≤ extOsW n := by
    unfold extOsW; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hLn)
  have h1 := emitExtCopy1_95_spec (m := m) (w := w) rev cOff p (2 * L * sweepS n) ρ pos hz h81 h84 h94
    (by omega) (by omega) (by rcases hcDisj with h | h <;> omega)
  have h2 := emitExtKitaev95_spec (m := m) (w := w) rev n p L ρ pos hz h79 h84 h85 h86 h88 h90 hL1 hLn hpm
  have h3 := emitExtCopy2_95_spec (m := m) (w := w) rev n cOff p w' L ρ pos hz h81 h84 h88 h89 h94 h95
    hwn hcm hpm hcDisj
  have h4 := emitExtFlipQ95_spec (m := m) (w := w) n p L ρ pos hz h79 h84 h88 h90 hLn hpm
  have h5 := emitExtFsd95_spec (m := m) (w := w) rev n MsBase p ρ pos hz h79 h80 h84 h88 hMsm hpm hMsDisj
  have hmul : (2 * L * sweepS n + w') * (192 * m + 40) =
      2 * L * sweepS n * (192 * m + 40) + w' * (192 * m + 40) := Nat.add_mul _ _ _
  cases rev
  · simp only [emitExtractCopyFwd95, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h5 ⊢
    have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 h5)))
    have hout : encodeQuantumGates (compile m (extractCopyFwdG MsBase cOff w' n p)) =
        encodeQuantumGates (compile m (copyG cOff (p + extOsOff) (2 * L * sweepS n))) ++
        (encodeQuantumGates (compile m (kitaevDecodeG (p + extOsOff) (p + extCOff n) (sweepS n) L (kitaevCounterWidth (sweepS n)) (p + extSubOff n))) ++
        (encodeQuantumGates (compile m (copyG (cOff + 2 * L * sweepS n + 1 + icAb w') (p + extAOff n) w')) ++
        (encodeQuantumGates (compile m [AG.x (p + extQOff n + (L + 3))]) ++
         encodeQuantumGates (compile m (findSplitDivisorG MsBase (p + extAOff n) (p + extQOff n) (p + extCOff n) (p + extDOff n) (n + 4) (2 * n + 11) (p + extSubOff n)))))) := by
      dsimp only [extractCopyFwdG, L]
      simp only [compile_append, encodeQuantumGates_append, List.append_assoc]
    rw [hout]
    refine runs_mono ?_ hseq
    dsimp only [L] at hmul ⊢; unfold extCopyFwdCost; omega
  · simp only [emitExtractCopyFwd95, ↓reduceIte] at h1 h2 h3 h5 ⊢
    have hseq := runs_seq h5 (runs_seq h4 (runs_seq h3 (runs_seq h2 h1)))
    have hout : encodeQuantumGates (compile m (extractCopyFwdG MsBase cOff w' n p).reverse) =
        encodeQuantumGates (compile m (findSplitDivisorG MsBase (p + extAOff n) (p + extQOff n) (p + extCOff n) (p + extDOff n) (n + 4) (2 * n + 11) (p + extSubOff n)).reverse) ++
        (encodeQuantumGates (compile m [AG.x (p + extQOff n + (L + 3))]) ++
        (encodeQuantumGates (compile m (copyG (cOff + 2 * L * sweepS n + 1 + icAb w') (p + extAOff n) w').reverse) ++
        (encodeQuantumGates (compile m (kitaevDecodeG (p + extOsOff) (p + extCOff n) (sweepS n) L (kitaevCounterWidth (sweepS n)) (p + extSubOff n)).reverse) ++
         encodeQuantumGates (compile m (copyG cOff (p + extOsOff) (2 * L * sweepS n)).reverse)))) := by
      dsimp only [extractCopyFwdG, L]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        compile_append, encodeQuantumGates_append, List.append_assoc]
    rw [hout]
    refine runs_mono ?_ hseq
    dsimp only [L] at hmul ⊢; unfold extCopyFwdCost; omega

/-- Middle step 1/5: emit `isZeroG outD (p + extFZOff n) (n + 5) (p + extSubOff n)` (or `.reverse`).
    Preserves all registers `0..95`. -/
def emitExtIsZeroOutD95 (rev : Bool) : Stmt 95 :=
  .seq (addCopies 82 0 78 1)
  (.seq (addCopies 84 1 78 1)
  (.seq (addCopies 88 1 78 1)
  (.seq (addLin 79 1 78 4 20)
  (.seq (addLin 79 2 78 1 5)
  (.seq (addCopies 84 3 78 1)
  (.seq (addCopies 88 3 78 1)
  (.seq (addLin 79 3 78 4 22)
  (.seq (liftStmtRS (by decide : 25 ≤ 95) (if rev then RMEmitGcdWitness.emitIsZeroRevAt 0 1 2 3 else RMEmitGcdWitness.emitIsZeroAt 0 1 2 3))
  (.seq (zeroReg 0) (.seq (zeroReg 1) (.seq (zeroReg 2) (zeroReg 3))))))))))))

theorem emitExtIsZeroOutD95_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (n outD p : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h79 : ρ 79 = n) (h82 : ρ 82 = outD)
    (h84 : ρ 84 = p) (h88 : ρ 88 = extOsW n)
    (hOutm : outD + (n + 5) ≤ m) (hpm : p + extractWorkSize n ≤ m)
    (hOutDisj : outD + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ outD) :
    Runs w (emitExtIsZeroOutD95 rev) ρ pos ρ pos ((n + 5) * (768 * m + 150) + 1750 * m + 1000)
      (encodeQuantumGates (compile m (if rev
        then (isZeroG outD (p + extFZOff n) (n + 5) (p + extSubOff n)).reverse
        else isZeroG outD (p + extFZOff n) (n + 5) (p + extSubOff n)))) := by
  have hEx_eq : extractWorkSize n = extOsW n + 4 * (n + 5) + 2 + extSubW n := rfl
  have hsub_ge : n + 5 ≤ extSubW n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have s1 := addCopies_spec (w := w) (k := 95) 82 0 78 (by decide) (by decide) (by decide) 1 ρ pos (hz 78 (by decide))
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ 82)
  have s2 := addCopies_spec (w := w) (k := 95) 84 1 78 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by dsimp [ρ1]; rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ2 := setR ρ1 1 (ρ1 1 + 1 * ρ1 84)
  have s3 := addCopies_spec (w := w) (k := 95) 88 1 78 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by dsimp [ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ3 := setR ρ2 1 (ρ2 1 + 1 * ρ2 88)
  have s4 := addLin_spec (w := w) (k := 95) 79 1 78 (by decide) (by decide) (by decide) 4 20 ρ3 pos
    (by dsimp [ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ4 := setR ρ3 1 (ρ3 1 + 4 * ρ3 79 + 20)
  have s5 := addLin_spec (w := w) (k := 95) 79 2 78 (by decide) (by decide) (by decide) 1 5 ρ4 pos
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ5 := setR ρ4 2 (ρ4 2 + 1 * ρ4 79 + 5)
  have s6 := addCopies_spec (w := w) (k := 95) 84 3 78 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ6 := setR ρ5 3 (ρ5 3 + 1 * ρ5 84)
  have s7 := addCopies_spec (w := w) (k := 95) 88 3 78 (by decide) (by decide) (by decide) 1 ρ6 pos
    (by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ7 := setR ρ6 3 (ρ6 3 + 1 * ρ6 88)
  have s8 := addLin_spec (w := w) (k := 95) 79 3 78 (by decide) (by decide) (by decide) 4 22 ρ7 pos
    (by dsimp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ8 := setR ρ7 3 (ρ7 3 + 4 * ρ7 79 + 22)
  have h8_0 : ρ8 0 = outD := by
    simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 0 (by decide), h82]
  have h8_1 : ρ8 1 = p + extFZOff n := by
    simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 1 (by decide), h84, h88, h79]; unfold extFZOff; omega
  have h8_2 : ρ8 2 = n + 5 := by
    simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 2 (by decide), h79]
  have h8_3 : ρ8 3 = p + extSubOff n := by
    simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 3 (by decide), h84, h88, h79]; unfold extSubOff; omega
  set σ : Regs 25 := fun i => ρ8 (liftRegRS (by decide : 25 ≤ 95) i)
  have hσ0 : σ 0 = outD := h8_0
  have hσ1 : σ 1 = p + extFZOff n := h8_1
  have hσ2 : σ 2 = n + 5 := h8_2
  have hσ3 : σ 3 = p + extSubOff n := h8_3
  have hzf : RMEmitGcd.ZeroFrom 14 σ := by
    intro i hi; dsimp [σ, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, liftRegRS]
    rw [setR96_ne (by change i.val ≠ 3; omega), setR96_ne (by change i.val ≠ 3; omega),
        setR96_ne (by change i.val ≠ 3; omega), setR96_ne (by change i.val ≠ 2; omega),
        setR96_ne (by change i.val ≠ 1; omega), setR96_ne (by change i.val ≠ 1; omega),
        setR96_ne (by change i.val ≠ 1; omega), setR96_ne (by change i.val ≠ 0; omega)]
    exact hz _ (by change i.val < 79; omega)
  have s9 : Runs w (liftStmtRS (by decide : 25 ≤ 95) (if rev then RMEmitGcdWitness.emitIsZeroRevAt 0 1 2 3 else RMEmitGcdWitness.emitIsZeroAt 0 1 2 3))
      ρ8 pos ρ8 pos ((n + 5) * (768 * m + 150) + 1500 * m + 650)
      (encodeQuantumGates (compile m (if rev
        then (isZeroG outD (p + extFZOff n) (n + 5) (p + extSubOff n)).reverse
        else isZeroG outD (p + extFZOff n) (n + 5) (p + extSubOff n)))) := by
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hr := RMEmitGcdWitness.emitIsZeroAt_spec (m := m) (w := w) 0 1 2 3
        (by decide) (by decide) (by decide) (by decide) σ pos hzf
        (by rw [hσ2]; omega) (by rw [hσ0, hσ2]; exact hOutm)
        (by rw [hσ3, hσ2]; unfold extSubOff; omega)
        (by rw [hσ1]; unfold extFZOff; omega)
        (by rw [hσ0, hσ2, hσ3]; unfold extSubOff; rcases hOutDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
        (by rw [hσ3, hσ2, hσ1]; unfold extSubOff extFZOff; omega)
      rw [hσ0, hσ1, hσ2, hσ3] at hr
      have hmul : (n + 5) * (768 * m + 120) ≤ (n + 5) * (768 * m + 150) := Nat.mul_le_mul_left _ (by omega)
      exact runs_mono (by omega) (runs_liftStmtFF_preserve (by decide : 25 ≤ 95) hr)
    · simp only [↓reduceIte]
      have hr := RMEmitGcdWitness.emitIsZeroRevAt_spec (m := m) (w := w) 0 1 2 3
        (by decide) (by decide) (by decide) (by decide) σ pos hzf
        (by rw [hσ2]; omega) (by rw [hσ0, hσ2]; exact hOutm)
        (by rw [hσ3, hσ2]; unfold extSubOff; omega)
        (by rw [hσ1]; unfold extFZOff; omega)
        (by rw [hσ0, hσ2, hσ3]; unfold extSubOff; rcases hOutDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
        (by rw [hσ3, hσ2, hσ1]; unfold extSubOff extFZOff; omega)
      rw [hσ0, hσ1, hσ2, hσ3] at hr
      exact runs_liftStmtFF_preserve (by decide : 25 ≤ 95) hr
  have z0 := zeroReg_spec (w := w) 0 outD ρ8 pos h8_0
  set ρ9 := setR ρ8 0 0
  have z1 := zeroReg_spec (w := w) 1 (p + extFZOff n) ρ9 pos (by dsimp [ρ9]; rw [setR96_ne (by decide), h8_1])
  set ρ10 := setR ρ9 1 0
  have z2 := zeroReg_spec (w := w) 2 (n + 5) ρ10 pos (by dsimp [ρ10, ρ9]; repeat rw [setR96_ne (by decide)]; exact h8_2)
  set ρ11 := setR ρ10 2 0
  have z3 := zeroReg_spec (w := w) 3 (p + extSubOff n) ρ11 pos (by dsimp [ρ11, ρ10, ρ9]; repeat rw [setR96_ne (by decide)]; exact h8_3)
  have hEndEq : setR ρ11 3 0 = ρ := by
    funext i
    by_cases h3 : i.val = 3
    · have : i = 3 := Fin.ext h3; subst this; rw [setR_same, hz 3 (by decide)]
    · rw [setR96_ne h3]; dsimp [ρ11]
      by_cases h2 : i.val = 2
      · have : i = 2 := Fin.ext h2; subst this; rw [setR_same, hz 2 (by decide)]
      · rw [setR96_ne h2]; dsimp [ρ10]
        by_cases h1 : i.val = 1
        · have : i = 1 := Fin.ext h1; subst this; rw [setR_same, hz 1 (by decide)]
        · rw [setR96_ne h1]; dsimp [ρ9]
          by_cases h0 : i.val = 0
          · have : i = 0 := Fin.ext h0; subst this; rw [setR_same, hz 0 (by decide)]
          · rw [setR96_ne h0]; dsimp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
            rw [setR96_ne h3, setR96_ne h3, setR96_ne h3, setR96_ne h2,
                setR96_ne h1, setR96_ne h1, setR96_ne h1, setR96_ne h0]
  rw [hEndEq] at z3
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq z0 (runs_seq z1 (runs_seq z2 z3)))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  have h1_84 : ρ1 84 = p := by simp [ρ1, setR, h84]
  have h2_88 : ρ2 88 = extOsW n := by simp [ρ2, ρ1, setR, h88]
  have h3_79 : ρ3 79 = n := by simp [ρ3, ρ2, ρ1, setR, h79]
  have h4_79 : ρ4 79 = n := by simp [ρ4, ρ3, ρ2, ρ1, setR, h79]
  have h5_84 : ρ5 84 = p := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, h84]
  have h6_88 : ρ6 88 = extOsW n := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h88]
  have h7_79 : ρ7 79 = n := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h79]
  rw [h82, h1_84, h2_88, h3_79, h4_79, h5_84, h6_88, h7_79]
  unfold extFZOff extSubOff; omega

/-- Middle step 2/4: emit `isZeroG (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n)` (or `.reverse`).
    Preserves all registers `0..95`. -/
def emitExtIsZeroDTmp95 (rev : Bool) : Stmt 95 :=
  .seq (addCopies 84 0 78 1)
  (.seq (addCopies 88 0 78 1)
  (.seq (addLin 79 0 78 3 15)
  (.seq (addCopies 84 1 78 1)
  (.seq (addCopies 88 1 78 1)
  (.seq (addLin 79 1 78 4 21)
  (.seq (addLin 79 2 78 1 5)
  (.seq (addCopies 84 3 78 1)
  (.seq (addCopies 88 3 78 1)
  (.seq (addLin 79 3 78 4 22)
  (.seq (liftStmtRS (by decide : 25 ≤ 95) (if rev then RMEmitGcdWitness.emitIsZeroRevAt 0 1 2 3 else RMEmitGcdWitness.emitIsZeroAt 0 1 2 3))
  (.seq (zeroReg 0) (.seq (zeroReg 1) (.seq (zeroReg 2) (zeroReg 3))))))))))))))

theorem emitExtIsZeroDTmp95_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (n p : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h79 : ρ 79 = n) (h84 : ρ 84 = p) (h88 : ρ 88 = extOsW n)
    (hpm : p + extractWorkSize n ≤ m) :
    Runs w (emitExtIsZeroDTmp95 rev) ρ pos ρ pos ((n + 5) * (768 * m + 150) + 1850 * m + 1200)
      (encodeQuantumGates (compile m (if rev
        then (isZeroG (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n)).reverse
        else isZeroG (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n)))) := by
  have hEx_eq : extractWorkSize n = extOsW n + 4 * (n + 5) + 2 + extSubW n := rfl
  have hsub_ge : n + 5 ≤ extSubW n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have s1 := addCopies_spec (w := w) (k := 95) 84 0 78 (by decide) (by decide) (by decide) 1 ρ pos (hz 78 (by decide))
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ 84)
  have s2 := addCopies_spec (w := w) (k := 95) 88 0 78 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR, hz 78 (by decide)])
  set ρ2 := setR ρ1 0 (ρ1 0 + 1 * ρ1 88)
  have s3 := addLin_spec (w := w) (k := 95) 79 0 78 (by decide) (by decide) (by decide) 3 15 ρ2 pos
    (by simp [ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ3 := setR ρ2 0 (ρ2 0 + 3 * ρ2 79 + 15)
  have s4 := addCopies_spec (w := w) (k := 95) 84 1 78 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ4 := setR ρ3 1 (ρ3 1 + 1 * ρ3 84)
  have s5 := addCopies_spec (w := w) (k := 95) 88 1 78 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ5 := setR ρ4 1 (ρ4 1 + 1 * ρ4 88)
  have s6 := addLin_spec (w := w) (k := 95) 79 1 78 (by decide) (by decide) (by decide) 4 21 ρ5 pos
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ6 := setR ρ5 1 (ρ5 1 + 4 * ρ5 79 + 21)
  have s7 := addLin_spec (w := w) (k := 95) 79 2 78 (by decide) (by decide) (by decide) 1 5 ρ6 pos
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ7 := setR ρ6 2 (ρ6 2 + 1 * ρ6 79 + 5)
  have s8 := addCopies_spec (w := w) (k := 95) 84 3 78 (by decide) (by decide) (by decide) 1 ρ7 pos
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ8 := setR ρ7 3 (ρ7 3 + 1 * ρ7 84)
  have s9 := addCopies_spec (w := w) (k := 95) 88 3 78 (by decide) (by decide) (by decide) 1 ρ8 pos
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ9 := setR ρ8 3 (ρ8 3 + 1 * ρ8 88)
  have s10 := addLin_spec (w := w) (k := 95) 79 3 78 (by decide) (by decide) (by decide) 4 22 ρ9 pos
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ10 := setR ρ9 3 (ρ9 3 + 4 * ρ9 79 + 22)
  have h10_0 : ρ10 0 = p + extDOff n := by
    simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 0 (by decide), h84, h88, h79]; unfold extDOff; omega
  have h10_1 : ρ10 1 = p + extFNzOff n := by
    simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 1 (by decide), h84, h88, h79]; unfold extFNzOff; omega
  have h10_2 : ρ10 2 = n + 5 := by
    simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 2 (by decide), h79]
  have h10_3 : ρ10 3 = p + extSubOff n := by
    simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 3 (by decide), h84, h88, h79]; unfold extSubOff; omega
  set σ : Regs 25 := fun i => ρ10 (liftRegRS (by decide : 25 ≤ 95) i)
  have hσ0 : σ 0 = p + extDOff n := h10_0
  have hσ1 : σ 1 = p + extFNzOff n := h10_1
  have hσ2 : σ 2 = n + 5 := h10_2
  have hσ3 : σ 3 = p + extSubOff n := h10_3
  have hzf : RMEmitGcd.ZeroFrom 14 σ := by
    intro i hi; dsimp [σ, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, liftRegRS]
    rw [setR96_ne (by change i.val ≠ 3; omega), setR96_ne (by change i.val ≠ 3; omega),
        setR96_ne (by change i.val ≠ 3; omega), setR96_ne (by change i.val ≠ 2; omega),
        setR96_ne (by change i.val ≠ 1; omega), setR96_ne (by change i.val ≠ 1; omega),
        setR96_ne (by change i.val ≠ 1; omega), setR96_ne (by change i.val ≠ 0; omega),
        setR96_ne (by change i.val ≠ 0; omega), setR96_ne (by change i.val ≠ 0; omega)]
    exact hz _ (by change i.val < 79; omega)
  have s11 : Runs w (liftStmtRS (by decide : 25 ≤ 95) (if rev then RMEmitGcdWitness.emitIsZeroRevAt 0 1 2 3 else RMEmitGcdWitness.emitIsZeroAt 0 1 2 3))
      ρ10 pos ρ10 pos ((n + 5) * (768 * m + 150) + 1500 * m + 650)
      (encodeQuantumGates (compile m (if rev
        then (isZeroG (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n)).reverse
        else isZeroG (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n)))) := by
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hr := RMEmitGcdWitness.emitIsZeroAt_spec (m := m) (w := w) 0 1 2 3
        (by decide) (by decide) (by decide) (by decide) σ pos hzf
        (by rw [hσ2]; omega)
        (by rw [hσ0, hσ2]; unfold extDOff; omega)
        (by rw [hσ3, hσ2]; unfold extSubOff; omega)
        (by rw [hσ1]; unfold extFNzOff; omega)
        (by rw [hσ0, hσ2, hσ3]; unfold extDOff extSubOff; exact Or.inl (by omega))
        (by rw [hσ3, hσ2, hσ1]; unfold extSubOff extFNzOff; omega)
      rw [hσ0, hσ1, hσ2, hσ3] at hr
      have hmul : (n + 5) * (768 * m + 120) ≤ (n + 5) * (768 * m + 150) := Nat.mul_le_mul_left _ (by omega)
      exact runs_mono (by omega) (runs_liftStmtFF_preserve (by decide : 25 ≤ 95) hr)
    · simp only [↓reduceIte]
      have hr := RMEmitGcdWitness.emitIsZeroRevAt_spec (m := m) (w := w) 0 1 2 3
        (by decide) (by decide) (by decide) (by decide) σ pos hzf
        (by rw [hσ2]; omega)
        (by rw [hσ0, hσ2]; unfold extDOff; omega)
        (by rw [hσ3, hσ2]; unfold extSubOff; omega)
        (by rw [hσ1]; unfold extFNzOff; omega)
        (by rw [hσ0, hσ2, hσ3]; unfold extDOff extSubOff; exact Or.inl (by omega))
        (by rw [hσ3, hσ2, hσ1]; unfold extSubOff extFNzOff; omega)
      rw [hσ0, hσ1, hσ2, hσ3] at hr
      exact runs_liftStmtFF_preserve (by decide : 25 ≤ 95) hr
  have z0 := zeroReg_spec (w := w) 0 (p + extDOff n) ρ10 pos h10_0
  set ρ11 := setR ρ10 0 0
  have z1 := zeroReg_spec (w := w) 1 (p + extFNzOff n) ρ11 pos (by dsimp [ρ11]; rw [setR96_ne (by decide), h10_1])
  set ρ12 := setR ρ11 1 0
  have z2 := zeroReg_spec (w := w) 2 (n + 5) ρ12 pos (by dsimp [ρ12, ρ11]; repeat rw [setR96_ne (by decide)]; exact h10_2)
  set ρ13 := setR ρ12 2 0
  have z3 := zeroReg_spec (w := w) 3 (p + extSubOff n) ρ13 pos (by dsimp [ρ13, ρ12, ρ11]; repeat rw [setR96_ne (by decide)]; exact h10_3)
  have hEndEq : setR ρ13 3 0 = ρ := by
    funext i
    by_cases h3 : i.val = 3
    · have : i = 3 := Fin.ext h3; subst this; rw [setR_same, hz 3 (by decide)]
    · rw [setR96_ne h3]; dsimp [ρ13]
      by_cases h2 : i.val = 2
      · have : i = 2 := Fin.ext h2; subst this; rw [setR_same, hz 2 (by decide)]
      · rw [setR96_ne h2]; dsimp [ρ12]
        by_cases h1 : i.val = 1
        · have : i = 1 := Fin.ext h1; subst this; rw [setR_same, hz 1 (by decide)]
        · rw [setR96_ne h1]; dsimp [ρ11]
          by_cases h0 : i.val = 0
          · have : i = 0 := Fin.ext h0; subst this; rw [setR_same, hz 0 (by decide)]
          · rw [setR96_ne h0]; dsimp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
            rw [setR96_ne h3, setR96_ne h3, setR96_ne h3, setR96_ne h2,
                setR96_ne h1, setR96_ne h1, setR96_ne h1,
                setR96_ne h0, setR96_ne h0, setR96_ne h0]
  rw [hEndEq] at z3
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11
      (runs_seq z0 (runs_seq z1 (runs_seq z2 z3)))))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  have h1_88 : ρ1 88 = extOsW n := by simp [ρ1, setR, h88]
  have h2_79 : ρ2 79 = n := by simp [ρ2, ρ1, setR, h79]
  have h3_84 : ρ3 84 = p := by simp [ρ3, ρ2, ρ1, setR, h84]
  have h4_88 : ρ4 88 = extOsW n := by simp [ρ4, ρ3, ρ2, ρ1, setR, h88]
  have h5_79 : ρ5 79 = n := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, h79]
  have h6_79 : ρ6 79 = n := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h79]
  have h7_84 : ρ7 84 = p := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h84]
  have h8_88 : ρ8 88 = extOsW n := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h88]
  have h9_79 : ρ9 79 = n := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h79]
  rw [h84, h1_88, h2_79, h3_84, h4_88, h5_79, h6_79, h7_84, h8_88, h9_79]
  unfold extDOff extFNzOff extSubOff; omega

/-- Middle step 3: emit `[AG.x fNz, AG.ccx fZ fNz fl, AG.x fNz]`. Preserves all regs `0..95`. -/
def emitExtToggleFlag95 : Stmt 95 :=
  .seq (addCopies 84 0 78 1)
  (.seq (addCopies 88 0 78 1)
  (.seq (addLin 79 0 78 4 20)
  (.seq (addCopies 0 1 78 1)
  (.seq (.inc 1)
  (.seq (emitQX 1 2 3 4 5)
  (.seq (emitQToffoli 0 1 83 2 3 4 5)
  (.seq (emitQX 1 2 3 4 5)
  (.seq (zeroReg 0) (zeroReg 1)))))))))

theorem emitExtToggleFlag95_spec {m : Nat} {w : List OutSym}
    (n fl p : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h79 : ρ 79 = n) (h83 : ρ 83 = fl)
    (h84 : ρ 84 = p) (h88 : ρ 88 = extOsW n)
    (hflm : fl < m) (hpm : p + extractWorkSize n ≤ m)
    (hflDisj : fl < p ∨ p + extractWorkSize n ≤ fl) :
    Runs w emitExtToggleFlag95 ρ pos ρ pos (650 * m + 300)
      (encodeQuantumGates (compile m [AG.x (p + extFNzOff n), AG.ccx (p + extFZOff n) (p + extFNzOff n) fl, AG.x (p + extFNzOff n)])) := by
  have hEx_eq : extractWorkSize n = extOsW n + 4 * (n + 5) + 2 + extSubW n := rfl
  have hfZ_m : p + extFZOff n < m := by unfold extFZOff; omega
  have hfNz_m : p + extFNzOff n < m := by unfold extFNzOff; omega
  have hfZ_fl : p + extFZOff n ≠ fl := by unfold extFZOff; rcases hflDisj with h | h <;> omega
  have hfNz_fl : p + extFNzOff n ≠ fl := by unfold extFNzOff; rcases hflDisj with h | h <;> omega
  have hfZ_fNz : p + extFZOff n ≠ p + extFNzOff n := by unfold extFZOff extFNzOff; omega
  have s1 := addCopies_spec (w := w) (k := 95) 84 0 78 (by decide) (by decide) (by decide) 1 ρ pos (hz 78 (by decide))
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ 84)
  have s2 := addCopies_spec (w := w) (k := 95) 88 0 78 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR, hz 78 (by decide)])
  set ρ2 := setR ρ1 0 (ρ1 0 + 1 * ρ1 88)
  have s3 := addLin_spec (w := w) (k := 95) 79 0 78 (by decide) (by decide) (by decide) 4 20 ρ2 pos
    (by simp [ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ3 := setR ρ2 0 (ρ2 0 + 4 * ρ2 79 + 20)
  have s4 := addCopies_spec (w := w) (k := 95) 0 1 78 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ4 := setR ρ3 1 (ρ3 1 + 1 * ρ3 0)
  have s5 : Runs w (.inc 1) ρ4 pos (setR ρ4 1 (ρ4 1 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 1 ρ4 pos⟩
  set ρ5 := setR ρ4 1 (ρ4 1 + 1)
  have h5_0 : ρ5 0 = p + extFZOff n := by
    simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 0 (by decide), h84, h88, h79]; unfold extFZOff; omega
  have h5_1 : ρ5 1 = p + extFNzOff n := by
    simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 0 (by decide), hz 1 (by decide), h84, h88, h79]; unfold extFNzOff; omega
  have h5_83 : ρ5 83 = fl := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, h83]
  have h5_2 : ρ5 2 = 0 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 2 (by decide)]
  have h5_3 : ρ5 3 = 0 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 3 (by decide)]
  have h5_4 : ρ5 4 = 0 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 4 (by decide)]
  have h5_5 : ρ5 5 = 0 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 5 (by decide)]
  have s6 := emitQX_spec (m := m) (w := w) 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ5 pos h5_2 h5_3 h5_4 h5_5 ⟨p + extFNzOff n, hfNz_m⟩ h5_1
  have s7 := emitQToffoli_spec (m := m) (w := w) 0 1 83 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    ρ5 pos h5_2 h5_3 h5_4 h5_5
    ⟨p + extFZOff n, hfZ_m⟩ ⟨p + extFNzOff n, hfNz_m⟩ ⟨fl, hflm⟩
    (Fin.ne_of_val_ne hfZ_fl) (Fin.ne_of_val_ne hfNz_fl) h5_0 h5_1 h5_83
  have s8 := emitQX_spec (m := m) (w := w) 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ5 pos h5_2 h5_3 h5_4 h5_5 ⟨p + extFNzOff n, hfNz_m⟩ h5_1
  have z0 := zeroReg_spec (w := w) 0 (p + extFZOff n) ρ5 pos h5_0
  set ρ6 := setR ρ5 0 0
  have z1 := zeroReg_spec (w := w) 1 (p + extFNzOff n) ρ6 pos (by dsimp [ρ6]; rw [setR96_ne (by decide), h5_1])
  have hEndEq : setR ρ6 1 0 = ρ := by
    funext i
    by_cases h1 : i.val = 1
    · have : i = 1 := Fin.ext h1; subst this; rw [setR_same, hz 1 (by decide)]
    · rw [setR96_ne h1]; dsimp [ρ6]
      by_cases h0 : i.val = 0
      · have : i = 0 := Fin.ext h0; subst this; rw [setR_same, hz 0 (by decide)]
      · rw [setR96_ne h0]; dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]
        rw [setR96_ne h1, setR96_ne h1, setR96_ne h0, setR96_ne h0, setR96_ne h0]
  rw [hEndEq] at z1
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq z0 z1))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout : encodeQuantumGate (.x ⟨p + extFNzOff n, hfNz_m⟩) ++
      (encodeQuantumGate (.toffoli ⟨p + extFZOff n, hfZ_m⟩ ⟨p + extFNzOff n, hfNz_m⟩ ⟨fl, hflm⟩
          (Fin.ne_of_val_ne hfZ_fl) (Fin.ne_of_val_ne hfNz_fl)) ++
       encodeQuantumGate (.x ⟨p + extFNzOff n, hfNz_m⟩)) =
      encodeQuantumGates (compile m [AG.x (p + extFNzOff n), AG.ccx (p + extFZOff n) (p + extFNzOff n) fl, AG.x (p + extFNzOff n)]) := by
    simp [compile, AG.toQ, hfNz_m, hfZ_m, hflm, hfZ_fl, hfNz_fl, encodeQuantumGates]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have h1_88 : ρ1 88 = extOsW n := by simp [ρ1, setR, h88]
  have h2_79 : ρ2 79 = n := by simp [ρ2, ρ1, setR, h79]
  have h3_0 : ρ3 0 = p + extFZOff n := by simp [ρ3, ρ2, ρ1, setR, hz 0 (by decide), h84, h88, h79]; unfold extFZOff; omega
  rw [h84, h1_88, h2_79, h3_0]; unfold extFZOff extFNzOff; omega

/-- Middle step 6: emit `ccopyG fl (p + extDOff n) outD (n + 5)`. Preserves all regs `0..95`. -/
def emitExtCCopy95 : Stmt 95 :=
  .seq (addCopies 83 0 78 1)
  (.seq (addCopies 84 1 78 1)
  (.seq (addCopies 88 1 78 1)
  (.seq (addLin 79 1 78 3 15)
  (.seq (addCopies 82 2 78 1)
  (.seq (addLin 79 3 78 1 5)
  (.seq (liftStmtRS (by decide : 25 ≤ 95) (RMEmitGcd.emitCCopyAt 0 1 2 3))
  (.seq (zeroReg 0) (.seq (zeroReg 1) (.seq (zeroReg 2) (zeroReg 3))))))))))

theorem emitExtCCopy95_spec {m : Nat} {w : List OutSym}
    (n outD fl p : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h79 : ρ 79 = n) (h82 : ρ 82 = outD)
    (h83 : ρ 83 = fl) (h84 : ρ 84 = p) (h88 : ρ 88 = extOsW n)
    (hOutm : outD + (n + 5) ≤ m) (hflm : fl < m) (hpm : p + extractWorkSize n ≤ m)
    (hflOut : fl < outD ∨ outD + (n + 5) ≤ fl)
    (hOutDisj : outD + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ outD) :
    Runs w emitExtCCopy95 ρ pos ρ pos ((n + 5) * (288 * m + 36) + 320 * m + 400)
      (encodeQuantumGates (compile m (ccopyG fl (p + extDOff n) outD (n + 5)))) := by
  have hEx_eq : extractWorkSize n = extOsW n + 4 * (n + 5) + 2 + extSubW n := rfl
  have s1 := addCopies_spec (w := w) (k := 95) 83 0 78 (by decide) (by decide) (by decide) 1 ρ pos (hz 78 (by decide))
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ 83)
  have s2 := addCopies_spec (w := w) (k := 95) 84 1 78 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR, hz 78 (by decide)])
  set ρ2 := setR ρ1 1 (ρ1 1 + 1 * ρ1 84)
  have s3 := addCopies_spec (w := w) (k := 95) 88 1 78 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ3 := setR ρ2 1 (ρ2 1 + 1 * ρ2 88)
  have s4 := addLin_spec (w := w) (k := 95) 79 1 78 (by decide) (by decide) (by decide) 3 15 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ4 := setR ρ3 1 (ρ3 1 + 3 * ρ3 79 + 15)
  have s5 := addCopies_spec (w := w) (k := 95) 82 2 78 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ5 := setR ρ4 2 (ρ4 2 + 1 * ρ4 82)
  have s6 := addLin_spec (w := w) (k := 95) 79 3 78 (by decide) (by decide) (by decide) 1 5 ρ5 pos
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ6 := setR ρ5 3 (ρ5 3 + 1 * ρ5 79 + 5)
  have h6_0 : ρ6 0 = fl := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 0 (by decide), h83]
  have h6_1 : ρ6 1 = p + extDOff n := by
    simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 1 (by decide), h84, h88, h79]; unfold extDOff; omega
  have h6_2 : ρ6 2 = outD := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 2 (by decide), h82]
  have h6_3 : ρ6 3 = n + 5 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 3 (by decide), h79]
  set σ : Regs 25 := fun i => ρ6 (liftRegRS (by decide : 25 ≤ 95) i)
  have hσ0 : σ 0 = fl := h6_0
  have hσ1 : σ 1 = p + extDOff n := h6_1
  have hσ2 : σ 2 = outD := h6_2
  have hσ3 : σ 3 = n + 5 := h6_3
  have hzf : RMEmitGcd.ZeroFrom 14 σ := by
    intro i hi; dsimp [σ, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, liftRegRS]
    rw [setR96_ne (by change i.val ≠ 3; omega), setR96_ne (by change i.val ≠ 2; omega),
        setR96_ne (by change i.val ≠ 1; omega), setR96_ne (by change i.val ≠ 1; omega),
        setR96_ne (by change i.val ≠ 1; omega), setR96_ne (by change i.val ≠ 0; omega)]
    exact hz _ (by change i.val < 79; omega)
  have hr := RMEmitGcd.emitCCopyAt_spec (m := m) (w := w) 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) σ pos hzf
    (by rw [hσ0]; exact hflm)
    (by rw [hσ1, hσ3]; unfold extDOff; omega)
    (by rw [hσ2, hσ3]; exact hOutm)
    (by rw [hσ0, hσ2, hσ3]; exact hflOut)
    (by rw [hσ1, hσ2]; unfold extDOff; rcases hOutDisj with h | h <;> omega)
  rw [hσ0, hσ1, hσ2, hσ3] at hr
  have s7 := runs_liftStmtFF_preserve (by decide : 25 ≤ 95) hr
  have z0 := zeroReg_spec (w := w) 0 fl ρ6 pos h6_0
  set ρ7 := setR ρ6 0 0
  have z1 := zeroReg_spec (w := w) 1 (p + extDOff n) ρ7 pos (by dsimp [ρ7]; rw [setR96_ne (by decide), h6_1])
  set ρ8 := setR ρ7 1 0
  have z2 := zeroReg_spec (w := w) 2 outD ρ8 pos (by dsimp [ρ8, ρ7]; repeat rw [setR96_ne (by decide)]; exact h6_2)
  set ρ9 := setR ρ8 2 0
  have z3 := zeroReg_spec (w := w) 3 (n + 5) ρ9 pos (by dsimp [ρ9, ρ8, ρ7]; repeat rw [setR96_ne (by decide)]; exact h6_3)
  have hEndEq : setR ρ9 3 0 = ρ := by
    funext i
    by_cases h3 : i.val = 3
    · have : i = 3 := Fin.ext h3; subst this; rw [setR_same, hz 3 (by decide)]
    · rw [setR96_ne h3]; dsimp [ρ9]
      by_cases h2 : i.val = 2
      · have : i = 2 := Fin.ext h2; subst this; rw [setR_same, hz 2 (by decide)]
      · rw [setR96_ne h2]; dsimp [ρ8]
        by_cases h1 : i.val = 1
        · have : i = 1 := Fin.ext h1; subst this; rw [setR_same, hz 1 (by decide)]
        · rw [setR96_ne h1]; dsimp [ρ7]
          by_cases h0 : i.val = 0
          · have : i = 0 := Fin.ext h0; subst this; rw [setR_same, hz 0 (by decide)]
          · rw [setR96_ne h0]; dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
            rw [setR96_ne h3, setR96_ne h2, setR96_ne h1, setR96_ne h1, setR96_ne h1, setR96_ne h0]
  rw [hEndEq] at z3
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq z0 (runs_seq z1 (runs_seq z2 z3)))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  have h1_84 : ρ1 84 = p := by simp [ρ1, setR, h84]
  have h2_88 : ρ2 88 = extOsW n := by simp [ρ2, ρ1, setR, h88]
  have h3_79 : ρ3 79 = n := by simp [ρ3, ρ2, ρ1, setR, h79]
  have h4_82 : ρ4 82 = outD := by simp [ρ4, ρ3, ρ2, ρ1, setR, h82]
  have h5_79 : ρ5 79 = n := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, h79]
  rw [h83, h1_84, h2_88, h3_79, h4_82, h5_79]; unfold extDOff; omega

/-- Full middle part of `extractCopyG`. Preserves all regs `0..95`. -/
def emitExtractCopyMid95 : Stmt 95 :=
  .seq (emitExtIsZeroOutD95 false)
  (.seq (emitExtIsZeroDTmp95 false)
  (.seq emitExtToggleFlag95
  (.seq (emitExtIsZeroDTmp95 true)
  (.seq (emitExtIsZeroOutD95 true)
        emitExtCCopy95))))

def extCopyMidCost (n m : Nat) : Nat :=
  (n + 5) * (3360 * m + 636) + 8200 * m + 5200

theorem emitExtractCopyMid95_spec {m : Nat} {w : List OutSym}
    (n outD fl p : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h79 : ρ 79 = n) (h82 : ρ 82 = outD)
    (h83 : ρ 83 = fl) (h84 : ρ 84 = p) (h88 : ρ 88 = extOsW n)
    (hOutm : outD + (n + 5) ≤ m) (hflm : fl < m) (hpm : p + extractWorkSize n ≤ m)
    (hflOut : fl < outD ∨ outD + (n + 5) ≤ fl)
    (hflDisj : fl < p ∨ p + extractWorkSize n ≤ fl)
    (hOutDisj : outD + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ outD) :
    Runs w emitExtractCopyMid95 ρ pos ρ pos (extCopyMidCost n m)
      (encodeQuantumGates (compile m (extractCopyMidG outD fl n p))) := by
  have h1 := emitExtIsZeroOutD95_spec (m := m) (w := w) false n outD p ρ pos hz h79 h82 h84 h88 hOutm hpm hOutDisj
  have h2 := emitExtIsZeroDTmp95_spec (m := m) (w := w) false n p ρ pos hz h79 h84 h88 hpm
  have h3 := emitExtToggleFlag95_spec (m := m) (w := w) n fl p ρ pos hz h79 h83 h84 h88 hflm hpm hflDisj
  have h4 := emitExtIsZeroDTmp95_spec (m := m) (w := w) true n p ρ pos hz h79 h84 h88 hpm
  have h5 := emitExtIsZeroOutD95_spec (m := m) (w := w) true n outD p ρ pos hz h79 h82 h84 h88 hOutm hpm hOutDisj
  have h6 := emitExtCCopy95_spec (m := m) (w := w) n outD fl p ρ pos hz h79 h82 h83 h84 h88 hOutm hflm hpm hflOut hOutDisj
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 h4 h5
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 h6))))
  have hout : encodeQuantumGates (compile m (extractCopyMidG outD fl n p)) =
      encodeQuantumGates (compile m (isZeroG outD (p + extFZOff n) (n + 5) (p + extSubOff n))) ++
      (encodeQuantumGates (compile m (isZeroG (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n))) ++
      (encodeQuantumGates (compile m [AG.x (p + extFNzOff n), AG.ccx (p + extFZOff n) (p + extFNzOff n) fl, AG.x (p + extFNzOff n)]) ++
      (encodeQuantumGates (compile m (isZeroG (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n)).reverse) ++
      (encodeQuantumGates (compile m (isZeroG outD (p + extFZOff n) (n + 5) (p + extSubOff n)).reverse) ++
       encodeQuantumGates (compile m (ccopyG fl (p + extDOff n) outD (n + 5))))))) := by
    dsimp only [extractCopyMidG]
    simp only [compile_append, encodeQuantumGates_append, List.append_assoc]
  rw [hout]
  refine runs_mono ?_ hseq
  unfold extCopyMidCost
  have hmul : (n + 5) * (3360 * m + 636) =
      4 * ((n + 5) * (768 * m + 150)) + (n + 5) * (288 * m + 36) := by
    rw [Nat.mul_left_comm 4 (n + 5), ← Nat.mul_add]; congr 1; omega
  omega

/-- Full single-copy divisor extraction `extractCopyG`. Preserves all regs `0..95`. -/
def emitExtractCopy95 : Stmt 95 :=
  .seq (emitExtractCopyFwd95 false)
  (.seq emitExtractCopyMid95
        (emitExtractCopyFwd95 true))

def extCopyCost (n w' m : Nat) : Nat :=
  2 * extCopyFwdCost n w' m + extCopyMidCost n m

theorem emitExtractCopy95_spec {m : Nat} {w : List OutSym}
    (n MsBase cOff outD fl p w' : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h79 : ρ 79 = n) (h80 : ρ 80 = MsBase) (h81 : ρ 81 = cOff)
    (h82 : ρ 82 = outD) (h83 : ρ 83 = fl) (h84 : ρ 84 = p)
    (h85 : ρ 85 = sweepS n) (h86 : ρ 86 = kitaevCounterWidth (sweepS n))
    (h88 : ρ 88 = extOsW n) (h89 : ρ 89 = w') (h90 : ρ 90 = sweepL w')
    (h94 : ρ 94 = 2 * sweepL w' * sweepS n) (h95 : ρ 95 = icAb w')
    (hw' : w' ≤ n / 2)
    (hMsm : MsBase + (n + 5) ≤ m) (hOutm : outD + (n + 5) ≤ m) (hflm : fl < m)
    (hcm : cOff + step1WiresNA w' (sweepL w') (sweepS n) ≤ m)
    (hpm : p + extractWorkSize n ≤ m)
    (hflOut : fl < outD ∨ outD + (n + 5) ≤ fl)
    (hMsDisj : MsBase + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ MsBase)
    (hcDisj : cOff + step1WiresNA w' (sweepL w') (sweepS n) ≤ p ∨ p + extractWorkSize n ≤ cOff)
    (hflDisj : fl < p ∨ p + extractWorkSize n ≤ fl)
    (hOutDisj : outD + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ outD) :
    Runs w emitExtractCopy95 ρ pos ρ pos (extCopyCost n w' m)
      (encodeQuantumGates (compile m (extractCopyG MsBase cOff outD fl w' n p))) := by
  have h1 := emitExtractCopyFwd95_spec (m := m) (w := w) false n MsBase cOff p w' ρ pos
    hz h79 h80 h81 h84 h85 h86 h88 h89 h90 h94 h95 hw' hMsm hcm hpm hMsDisj hcDisj
  have h2 := emitExtractCopyMid95_spec (m := m) (w := w) n outD fl p ρ pos
    hz h79 h82 h83 h84 h88 hOutm hflm hpm hflOut hflDisj hOutDisj
  have h3 := emitExtractCopyFwd95_spec (m := m) (w := w) true n MsBase cOff p w' ρ pos
    hz h79 h80 h81 h84 h85 h86 h88 h89 h90 h94 h95 hw' hMsm hcm hpm hMsDisj hcDisj
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h3
  have hseq := runs_seq h1 (runs_seq h2 h3)
  have hout : encodeQuantumGates (compile m (extractCopyG MsBase cOff outD fl w' n p)) =
      encodeQuantumGates (compile m (extractCopyFwdG MsBase cOff w' n p)) ++
      (encodeQuantumGates (compile m (extractCopyMidG outD fl n p)) ++
       encodeQuantumGates (compile m (extractCopyFwdG MsBase cOff w' n p).reverse)) := by
    dsimp only [extractCopyG]
    simp only [compile_append, encodeQuantumGates_append, List.append_assoc]
  rw [hout]
  refine runs_mono ?_ hseq
  unfold extCopyCost; omega

/-- Inner block loop: scan `K` (`92`) consecutive copies of width `w'` (`89`) starting at `bOff` (`81`),
    flags starting at `rfBase` (`83`). Advances `81` by `K * step1WiresNA w' L S`, `83` by `K`, zeros `92`. -/
def emitExtractBlock95 : Stmt 95 :=
  .whileNZ 92
    (.seq emitExtractCopy95
    (.seq (addCopies 91 81 78 1)
    (.seq (.inc 83)
          (.dec 92))))

theorem emitExtractBlock95_spec {m : Nat} {w : List OutSym}
    (n MsBase outD p w' : Nat) :
    ∀ (K bOff rfBase : Nat) (ρ : Regs 95) (pos : Nat),
      ZeroLt95 79 ρ → ρ 79 = n → ρ 80 = MsBase → ρ 81 = bOff →
      ρ 82 = outD → ρ 83 = rfBase → ρ 84 = p →
      ρ 85 = sweepS n → ρ 86 = kitaevCounterWidth (sweepS n) →
      ρ 88 = extOsW n → ρ 89 = w' → ρ 90 = sweepL w' →
      ρ 91 = step1WiresNA w' (sweepL w') (sweepS n) → ρ 92 = K →
      ρ 94 = 2 * sweepL w' * sweepS n → ρ 95 = icAb w' →
      w' ≤ n / 2 →
      MsBase + (n + 5) ≤ m → outD + (n + 5) ≤ m →
      rfBase + K ≤ m →
      bOff + K * step1WiresNA w' (sweepL w') (sweepS n) ≤ m →
      p + extractWorkSize n ≤ m →
      (rfBase + K ≤ outD ∨ outD + (n + 5) ≤ rfBase) →
      (MsBase + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ MsBase) →
      (bOff + K * step1WiresNA w' (sweepL w') (sweepS n) ≤ p ∨ p + extractWorkSize n ≤ bOff) →
      (rfBase + K ≤ p ∨ p + extractWorkSize n ≤ rfBase) →
      (outD + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ outD) →
      Runs w emitExtractBlock95 ρ pos
        (setR (setR (setR ρ 81 (bOff + K * step1WiresNA w' (sweepL w') (sweepS n))) 83 (rfBase + K)) 92 0) pos
        (K * (extCopyCost n w' m + 16 * m + 20) + 2)
        (encodeQuantumGates (compile m (extractBlockG MsBase bOff outD rfBase w' n p K)))
  | 0, bOff, rfBase, ρ, pos, _, _, _, h81, _, h83, _, _, _, _, _, _, _, h92, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    have hEq : setR (setR (setR ρ 81 (bOff + 0 * step1WiresNA w' (sweepL w') (sweepS n))) 83 (rfBase + 0)) 92 0 = ρ := by
      funext i
      by_cases h2 : i.val = 92
      · have : i = 92 := Fin.ext h2; subst this; rw [setR_same, h92]
      · rw [setR96_ne h2]
        by_cases h3 : i.val = 83
        · have : i = 83 := Fin.ext h3; subst this; rw [setR_same, h83]; omega
        · rw [setR96_ne h3]
          by_cases h1 : i.val = 81
          · have : i = 81 := Fin.ext h1; subst this; rw [setR_same, h81]; omega
          · rw [setR96_ne h1]
    rw [hEq]
    exact ⟨2, by omega, by simpa [emitExtractBlock95, extractBlockG, compile, encodeQuantumGates] using Exec.whileZ (w := w) h92⟩
  | K + 1, bOff, rfBase, ρ, pos, hz, h79, h80, h81, h82, h83, h84, h85, h86, h88, h89, h90, h91, h92, h94, h95,
      hw', hMsm, hOutm, hrfm, hbm, hpm, hrfOut, hMsDisj, hbDisj, hrfDisj, hOutDisj => by
    set stp := step1WiresNA w' (sweepL w') (sweepS n)
    have hmulK : (K + 1) * stp = stp + K * stp := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hbm1 : bOff + stp ≤ m := by rw [hmulK] at hbm; omega
    have hbm2 : bOff + stp + K * stp ≤ m := by rw [hmulK] at hbm; omega
    have hbDisj1 : bOff + stp ≤ p ∨ p + extractWorkSize n ≤ bOff := by
      rw [hmulK] at hbDisj; rcases hbDisj with h | h; exact Or.inl (by omega); exact Or.inr h
    have hbDisj2 : bOff + stp + K * stp ≤ p ∨ p + extractWorkSize n ≤ bOff + stp := by
      rw [hmulK] at hbDisj; rcases hbDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
    have h1 := emitExtractCopy95_spec (m := m) (w := w) n MsBase bOff outD rfBase p w' ρ pos
      hz h79 h80 h81 h82 h83 h84 h85 h86 h88 h89 h90 h94 h95 hw'
      hMsm hOutm (by omega) hbm1 hpm
      (by rcases hrfOut with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      hMsDisj hbDisj1
      (by rcases hrfDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      hOutDisj
    have h2 := addCopies_spec (w := w) (k := 95) 91 81 78 (by decide) (by decide) (by decide) 1 ρ pos (hz 78 (by decide))
    set ρ1 := setR ρ 81 (ρ 81 + 1 * ρ 91)
    have h3 : Runs w (.inc 83) ρ1 pos (setR ρ1 83 (ρ1 83 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 83 ρ1 pos⟩
    set ρ2 := setR ρ1 83 (ρ1 83 + 1)
    have h4 : Runs w (.dec 92) ρ2 pos (setR ρ2 92 (ρ2 92 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 92 ρ2 pos⟩
    set ρ3 := setR ρ2 92 (ρ2 92 - 1)
    have hbody := runs_seq h1 (runs_seq h2 (runs_seq h3 h4))
    simp only [List.append_nil] at hbody
    have h3_eq : ρ3 = setR (setR (setR ρ 81 (bOff + stp)) 83 (rfBase + 1)) 92 K := by
      funext i
      by_cases hi92 : i.val = 92
      · have : i = 92 := Fin.ext hi92; subst this
        dsimp [ρ3, ρ2, ρ1]; rw [setR_same, setR_same, setR96_ne (by decide), setR96_ne (by decide), h92]; omega
      · rw [setR96_ne hi92]; dsimp [ρ3]; rw [setR96_ne hi92]
        by_cases hi83 : i.val = 83
        · have : i = 83 := Fin.ext hi83; subst this
          dsimp [ρ2, ρ1]; rw [setR_same, setR_same, setR96_ne (by decide), h83]
        · rw [setR96_ne hi83]; dsimp [ρ2]; rw [setR96_ne hi83]
          by_cases hi81 : i.val = 81
          · have : i = 81 := Fin.ext hi81; subst this
            dsimp [ρ1]; rw [setR_same, setR_same, h81, h91]; omega
          · rw [setR96_ne hi81]; dsimp [ρ1]; rw [setR96_ne hi81]
    rw [h3_eq] at hbody
    set ρ' := setR (setR (setR ρ 81 (bOff + stp)) 83 (rfBase + 1)) 92 K
    have ih := emitExtractBlock95_spec (m := m) (w := w) n MsBase outD p w' K (bOff + stp) (rfBase + 1) ρ' pos
      (by intro i hi; dsimp [ρ']; rw [setR96_ne (by omega), setR96_ne (by omega), setR96_ne (by omega)]; exact hz i hi)
      (by simp [ρ', setR, h79]) (by simp [ρ', setR, h80]) (by dsimp [ρ', setR])
      (by simp [ρ', setR, h82]) (by dsimp [ρ', setR]) (by simp [ρ', setR, h84])
      (by simp [ρ', setR, h85]) (by simp [ρ', setR, h86]) (by simp [ρ', setR, h88])
      (by simp [ρ', setR, h89]) (by simp [ρ', setR, h90]) (by simp [ρ', setR, h91, stp])
      (by dsimp [ρ', setR]) (by simp [ρ', setR, h94]) (by simp [ρ', setR, h95])
      hw' hMsm hOutm (by omega) hbm2 hpm
      (by rcases hrfOut with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      hMsDisj hbDisj2
      (by rcases hrfDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      hOutDisj
    have hEndEq : setR (setR (setR ρ' 81 (bOff + stp + K * stp)) 83 (rfBase + 1 + K)) 92 0 =
        setR (setR (setR ρ 81 (bOff + (K + 1) * stp)) 83 (rfBase + (K + 1))) 92 0 := by
      funext i
      by_cases hi92 : i.val = 92
      · have : i = 92 := Fin.ext hi92; subst this; rw [setR_same, setR_same]
      · rw [setR96_ne (r := 92) hi92, setR96_ne (r := 92) hi92]
        by_cases hi83 : i.val = 83
        · have : i = 83 := Fin.ext hi83; subst this; rw [setR_same, setR_same]; omega
        · rw [setR96_ne (r := 83) hi83, setR96_ne (r := 83) hi83]
          by_cases hi81 : i.val = 81
          · have : i = 81 := Fin.ext hi81; subst this; rw [setR_same, setR_same]; omega
          · rw [setR96_ne (r := 81) hi81, setR96_ne (r := 81) hi81]
            dsimp [ρ']; rw [setR96_ne (r := 92) hi92, setR96_ne (r := 83) hi83, setR96_ne (r := 81) hi81]
    rw [hEndEq] at ih
    obtain ⟨n1, hn1, e1⟩ := hbody
    obtain ⟨n2, hn2, e2⟩ := ih
    have hstep_le : stp ≤ m := by omega
    have hstep_cost : (K + 1) * (extCopyCost n w' m + 16 * m + 20) + 2 =
        K * (extCopyCost n w' m + 16 * m + 20) + 2 + (extCopyCost n w' m + 16 * m + 20) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [h91] at hn1
    have hout : encodeQuantumGates (compile m (extractBlockG MsBase bOff outD rfBase w' n p (K + 1))) =
        encodeQuantumGates (compile m (extractCopyG MsBase bOff outD rfBase w' n p)) ++
        encodeQuantumGates (compile m (extractBlockG MsBase (bOff + stp) outD (rfBase + 1) w' n p K)) := by
      simp only [extractBlockG, compile_append, encodeQuantumGates_append, stp]
    rw [hout]
    exact ⟨n1 + n2 + 4, by omega, by simpa [emitExtractBlock95, List.append_assoc] using Exec.whileS (by rw [h92]; omega) e1 e2⟩

/-- Part A of per-width setup: load `90 = sweepL w'` and `91 = step1WiresNA w' L S`. -/
def loadExtSweepStepA95 : Stmt 95 :=
  .seq (addLin 89 90 78 2 1)
  (.seq (addCopies 89 50 78 1)
  (.seq (addCopies 90 51 78 1)
  (.seq (addCopies 85 52 78 1)
  (.seq (liftStmtRS (by decide : 65 ≤ 95) loadStep1Wires65)
  (.seq (addCopies 61 91 78 1)
  (.seq (zeroReg 50) (.seq (zeroReg 51) (.seq (zeroReg 52) (zeroReg 61)))))))))

/-- Part B of per-width setup: load `92 = sweepKR n w'`, `94 = 2*L*S`, `95 = icAb w'`. -/
def loadExtSweepStepB95 : Stmt 95 :=
  .seq (addCopies 89 67 78 1)
  (.seq (addMulLoop 67 87 92 78 1)
  (.seq (addCopies 90 67 78 1)
  (.seq (addMulLoop 67 85 94 78 2)
  (.seq (addCopies 89 67 78 1)
  (.seq (addMulLoop 67 89 95 78 13)
        (addLin 89 95 78 24 7))))))

def loadExtSweepStepArgs95 : Stmt 95 :=
  .seq loadExtSweepStepA95 loadExtSweepStepB95

def zeroExtSweepStepArgs95 : Stmt 95 :=
  .seq (zeroReg 90) (.seq (zeroReg 91) (.seq (zeroReg 94) (zeroReg 95)))

def extSweepSetupCost (n Wmax m : Nat) : Nat :=
  (Wmax + 1) * (496 * (Wmax + 1) + 96 * m + 304) +
  sweepL Wmax * (64 * sweepS n + 60) +
  Wmax * (16 * (15 * ampR n) + 210 * Wmax + 500) +
  2600 * m + 1800

private theorem loadExtSweepStepA95_spec {m : Nat} {w : List OutSym}
    (n w' Wmax : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h85 : ρ 85 = sweepS n) (h89 : ρ 89 = w')
    (h90 : ρ 90 = 0) (h91 : ρ 91 = 0)
    (hw1 : 1 ≤ w') (hwW : w' ≤ Wmax) (hSm : sweepS n ≤ m)
    (hStepM : step1WiresNA w' (sweepL w') (sweepS n) ≤ m) :
    Runs w loadExtSweepStepA95 ρ pos
      (setR (setR ρ 90 (sweepL w')) 91 (step1WiresNA w' (sweepL w') (sweepS n))) pos
      ((Wmax + 1) * (496 * (Wmax + 1) + 96 * m + 304) + sweepL Wmax * (32 * sweepS n + 30) + 2100 * m + 1500) [] := by
  set L := sweepL w'
  set S := sweepS n
  set stp := step1WiresNA w' L S
  have hL_le_jb : L ≤ jBudget w' + 1 := by dsimp [L, sweepL, jBudget]; omega
  have hw_m : w' ≤ m := by unfold stp step1WiresNA at hStepM; omega
  have hL_m : L ≤ 4 * m := by dsimp [L, sweepL]; omega
  have s1 := addLin_spec (w := w) (k := 95) 89 90 78 (by decide) (by decide) (by decide) 2 1 ρ pos (hz 78 (by decide))
  set ρ1 := setR ρ 90 (ρ 90 + 2 * ρ 89 + 1)
  have h1_90 : ρ1 90 = L := by dsimp [ρ1]; rw [setR_same, h90, h89]; dsimp [L, sweepL]; omega
  have s2 := addCopies_spec (w := w) (k := 95) 89 50 78 (by decide) (by decide) (by decide) 1 ρ1 pos (by dsimp [ρ1]; rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ2 := setR ρ1 50 (ρ1 50 + 1 * ρ1 89)
  have s3 := addCopies_spec (w := w) (k := 95) 90 51 78 (by decide) (by decide) (by decide) 1 ρ2 pos (by dsimp [ρ2, ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ3 := setR ρ2 51 (ρ2 51 + 1 * ρ2 90)
  have s4 := addCopies_spec (w := w) (k := 95) 85 52 78 (by decide) (by decide) (by decide) 1 ρ3 pos (by dsimp [ρ3, ρ2, ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ4 := setR ρ3 52 (ρ3 52 + 1 * ρ3 85)
  set σ : Regs 65 := fun i => ρ4 (liftRegRS (by decide : 65 ≤ 95) i)
  have h4_z50 : RMEmitRoundOracle.ZeroLt 50 σ := by
    intro i hi; dsimp [σ, ρ4, ρ3, ρ2, ρ1, liftRegRS]
    rw [setR96_ne (by change i.val ≠ 52; omega), setR96_ne (by change i.val ≠ 51; omega),
        setR96_ne (by change i.val ≠ 50; omega), setR96_ne (by change i.val ≠ 90; omega)]
    exact hz _ (by change i.val < 79; omega)
  have h4_50 : σ 50 = w' := by
    change ρ4 50 = w'; dsimp [ρ4, ρ3, ρ2, ρ1]
    rw [setR96_ne (by decide), setR96_ne (by decide), setR_same, setR96_ne (by decide), setR96_ne (by decide), hz 50 (by decide), h89]; omega
  have h4_51 : σ 51 = L := by
    change ρ4 51 = L; dsimp [ρ4, ρ3, ρ2]
    rw [setR96_ne (by decide), setR_same, setR96_ne (by decide), setR96_ne (by decide), h1_90]
    dsimp [ρ1]; rw [setR96_ne (by decide), hz 51 (by decide)]; omega
  have h4_52 : σ 52 = S := by
    change ρ4 52 = S; dsimp [ρ4, ρ3, ρ2, ρ1]
    rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide),
        setR96_ne (by decide), setR96_ne (by decide), hz 52 (by decide), h85]; omega
  have h4_61 : σ 61 = 0 := by
    change ρ4 61 = 0; dsimp [ρ4, ρ3, ρ2, ρ1]
    rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide)]; exact hz 61 (by decide)
  have s5_raw := loadStep1Wires65_spec (m := m) (w := w) w' L S σ pos h4_z50 h4_50 h4_51 h4_52 h4_61 hw1 hL_le_jb hStepM
  have s5 := runs_liftStmtFF (by decide : 65 ≤ 95) ρ4 _ s5_raw
  have h5_eq : patchLoFF (by decide : 65 ≤ 95) ρ4 (setR σ 61 stp) = setR ρ4 61 stp := by
    funext i; dsimp [patchLoFF, σ]
    by_cases h61 : i.val = 61
    · have : i = 61 := Fin.ext h61; subst this; rw [dite_eq_left (by decide), setR_same]; exact setR_same _ 61 _
    · rw [setR96_ne h61]; split
      · rw [setR_other _ _ (Fin.ne_of_val_ne h61)]; rfl
      · rfl
  rw [h5_eq] at s5
  set ρ5 := setR ρ4 61 stp
  have s6 := addCopies_spec (w := w) (k := 95) 61 91 78 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ6 := setR ρ5 91 (ρ5 91 + 1 * ρ5 61)
  have z50 := zeroReg_spec (w := w) 50 w' ρ6 pos (by dsimp [ρ6, ρ5]; rw [setR96_ne (by decide), setR96_ne (by decide)]; exact h4_50)
  set ρ7 := setR ρ6 50 0
  have z51 := zeroReg_spec (w := w) 51 L ρ7 pos (by dsimp [ρ7, ρ6, ρ5]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide)]; exact h4_51)
  set ρ8 := setR ρ7 51 0
  have z52 := zeroReg_spec (w := w) 52 S ρ8 pos (by dsimp [ρ8, ρ7, ρ6, ρ5]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide)]; exact h4_52)
  set ρ9 := setR ρ8 52 0
  have z61 := zeroReg_spec (w := w) 61 stp ρ9 pos (by dsimp [ρ9, ρ8, ρ7, ρ6, ρ5]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR_same])
  have h10_eq : setR ρ9 61 0 = setR (setR ρ 90 L) 91 stp := by
    funext i
    by_cases h91' : i.val = 91
    · have : i = 91 := Fin.ext h91'; subst this
      dsimp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide),
          setR_same, setR_same, setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide),
          setR96_ne (by decide), setR96_ne (by decide), setR_same, h91]; omega
    · rw [setR96_ne (r := 91) h91']
      by_cases h90' : i.val = 90
      · have : i = 90 := Fin.ext h90'; subst this
        dsimp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2]
        rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide),
            setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide),
            setR96_ne (by decide), setR_same]; exact h1_90
      · rw [setR96_ne (r := 90) h90']
        by_cases h61 : i.val = 61
        · have : i = 61 := Fin.ext h61; subst this; rw [setR_same, hz 61 (by decide)]
        · rw [setR96_ne (r := 61) h61]; dsimp [ρ9]
          by_cases h52 : i.val = 52
          · have : i = 52 := Fin.ext h52; subst this; rw [setR_same, hz 52 (by decide)]
          · rw [setR96_ne (r := 52) h52]; dsimp [ρ8]
            by_cases h51 : i.val = 51
            · have : i = 51 := Fin.ext h51; subst this; rw [setR_same, hz 51 (by decide)]
            · rw [setR96_ne (r := 51) h51]; dsimp [ρ7]
              by_cases h50 : i.val = 50
              · have : i = 50 := Fin.ext h50; subst this; rw [setR_same, hz 50 (by decide)]
              · rw [setR96_ne (r := 50) h50]; dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
                rw [setR96_ne (r := 91) h91', setR96_ne (r := 61) h61, setR96_ne (r := 52) h52,
                    setR96_ne (r := 51) h51, setR96_ne (r := 50) h50, setR96_ne (r := 90) h90']
  rw [h10_eq] at z61
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq z50 (runs_seq z51 (runs_seq z52 z61))))))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have hm1 : (w' + 1) * (496 * (w' + 1) + 96 * m + 304) ≤ (Wmax + 1) * (496 * (Wmax + 1) + 96 * m + 304) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm2 : L * (32 * S + 30) ≤ sweepL Wmax * (32 * S + 30) :=
    Nat.mul_le_mul_right _ (by dsimp [L, sweepL]; omega)
  have h1_89 : ρ1 89 = w' := by dsimp [ρ1]; rw [setR96_ne (by decide), h89]
  have h2_90 : ρ2 90 = L := by dsimp [ρ2]; rw [setR96_ne (by decide), h1_90]
  have h3_85 : ρ3 85 = S := by dsimp [ρ3, ρ2, ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), h85]
  have h5_61 : ρ5 61 = stp := setR_same _ 61 _
  rw [h89, h1_89, h2_90, h3_85, h5_61]; omega

private theorem loadExtSweepStepB95_spec {m : Nat} {w : List OutSym}
    (n w' Wmax : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h85 : ρ 85 = sweepS n) (h87 : ρ 87 = 15 * ampR n)
    (h89 : ρ 89 = w') (h90 : ρ 90 = sweepL w') (h92 : ρ 92 = 0)
    (h94 : ρ 94 = 0) (h95 : ρ 95 = 0)
    (hwW : w' ≤ Wmax) (hwm : w' ≤ m) (hLm : sweepL w' ≤ 4 * m) :
    Runs w loadExtSweepStepB95 ρ pos
      (setR (setR (setR ρ 92 (sweepKR n w')) 94 (2 * sweepL w' * sweepS n)) 95 (icAb w')) pos
      (sweepL Wmax * (32 * sweepS n + 30) + Wmax * (16 * (15 * ampR n) + 210 * Wmax + 500) + 500 * m + 300) [] := by
  set L := sweepL w'
  set S := sweepS n
  have s11 := addCopies_spec (w := w) (k := 95) 89 67 78 (by decide) (by decide) (by decide) 1 ρ pos (hz 78 (by decide))
  set ρ11 := setR ρ 67 (ρ 67 + 1 * ρ 89)
  have s12 := addMulLoop_spec (w := w) (k := 95) 67 87 92 78 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1
    w' ρ11 pos (by dsimp [ρ11]; rw [setR_same, hz 67 (by decide), h89]; omega) (by dsimp [ρ11]; rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ12 := setR (setR ρ11 67 0) 92 (ρ11 92 + 1 * w' * ρ11 87)
  have h12_eq : ρ12 = setR ρ 92 (sweepKR n w') := by
    funext i
    by_cases h92' : i.val = 92
    · have : i = 92 := Fin.ext h92'; subst this
      dsimp [ρ12, ρ11]; rw [setR_same, setR_same, setR96_ne (by decide), setR96_ne (by decide), h92, h87]
      unfold sweepKR; ac_rfl
    · rw [setR96_ne (r := 92) h92']; dsimp [ρ12]; rw [setR96_ne (r := 92) h92']
      by_cases h67 : i.val = 67
      · have : i = 67 := Fin.ext h67; subst this; rw [setR_same, hz 67 (by decide)]
      · rw [setR96_ne (r := 67) h67]; dsimp [ρ11]; rw [setR96_ne (r := 67) h67]
  rw [h12_eq] at s12
  set ρB := setR ρ 92 (sweepKR n w')
  have s13 := addCopies_spec (w := w) (k := 95) 90 67 78 (by decide) (by decide) (by decide) 1 ρB pos (by dsimp [ρB]; rw [setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ13 := setR ρB 67 (ρB 67 + 1 * ρB 90)
  have s14 := addMulLoop_spec (w := w) (k := 95) 67 85 94 78 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 2
    L ρ13 pos (by dsimp [ρ13, ρB]; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), hz 67 (by decide), h90]; omega)
    (by dsimp [ρ13, ρB]; rw [setR96_ne (by decide), setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ14 := setR (setR ρ13 67 0) 94 (ρ13 94 + 2 * L * ρ13 85)
  have h14_eq : ρ14 = setR ρB 94 (2 * L * S) := by
    funext i
    by_cases h94' : i.val = 94
    · have : i = 94 := Fin.ext h94'; subst this
      dsimp [ρ14, ρ13, ρB]; rw [setR_same, setR_same, setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), h94, h85]; omega
    · rw [setR96_ne (r := 94) h94']; dsimp [ρ14]; rw [setR96_ne (r := 94) h94']
      by_cases h67 : i.val = 67
      · have : i = 67 := Fin.ext h67; subst this; rw [setR_same]; dsimp [ρB]; rw [setR96_ne (by decide), hz 67 (by decide)]
      · rw [setR96_ne (r := 67) h67]; dsimp [ρ13]; rw [setR96_ne (r := 67) h67]
  rw [h14_eq] at s14
  set ρC := setR ρB 94 (2 * L * S)
  have s15 := addCopies_spec (w := w) (k := 95) 89 67 78 (by decide) (by decide) (by decide) 1 ρC pos (by dsimp [ρC, ρB]; rw [setR96_ne (by decide), setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ15 := setR ρC 67 (ρC 67 + 1 * ρC 89)
  have s16 := addMulLoop_spec (w := w) (k := 95) 67 89 95 78 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 13
    w' ρ15 pos (by dsimp [ρ15, ρC, ρB]; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), hz 67 (by decide), h89]; omega)
    (by dsimp [ρ15, ρC, ρB]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide)]; exact hz 78 (by decide))
  set ρ16 := setR (setR ρ15 67 0) 95 (ρ15 95 + 13 * w' * ρ15 89)
  have s17 := addLin_spec (w := w) (k := 95) 89 95 78 (by decide) (by decide) (by decide) 24 7 ρ16 pos
    (by dsimp [ρ16, ρ15, ρC, ρB]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide)]; exact hz 78 (by decide))
  have h17_eq : setR ρ16 95 (ρ16 95 + 24 * ρ16 89 + 7) = setR ρC 95 (icAb w') := by
    funext i
    by_cases h95' : i.val = 95
    · have : i = 95 := Fin.ext h95'; subst this
      dsimp [ρ16, ρ15, ρC, ρB]
      rw [setR_same, setR_same, setR_same]
      repeat rw [setR96_ne (by decide)]
      rw [h95, h89, icAb_closed, Nat.mul_assoc]; omega
    · rw [setR96_ne (r := 95) h95', setR96_ne (r := 95) h95']; dsimp [ρ16]; rw [setR96_ne (r := 95) h95']
      by_cases h67 : i.val = 67
      · have : i = 67 := Fin.ext h67; subst this; rw [setR_same]; dsimp [ρC, ρB]; rw [setR96_ne (by decide), setR96_ne (by decide), hz 67 (by decide)]
      · rw [setR96_ne (r := 67) h67]; dsimp [ρ15]; rw [setR96_ne (r := 67) h67]
  rw [h17_eq] at s17
  have hseq := runs_seq s11 (runs_seq s12 (runs_seq s13 (runs_seq s14 (runs_seq s15 (runs_seq s16 s17)))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have hm2 : L * (2 * (16 * S + 10) + 10) ≤ sweepL Wmax * (32 * S + 30) :=
    Nat.mul_le_mul (by dsimp [L, sweepL]; omega) (by omega)
  have hm3 : w' * (1 * (16 * (15 * ampR n) + 10) + 10) + w' * (13 * (16 * w' + 10) + 10) ≤
      Wmax * (16 * (15 * ampR n) + 210 * Wmax + 500) := by
    calc w' * (1 * (16 * (15 * ampR n) + 10) + 10) + w' * (13 * (16 * w' + 10) + 10)
        = w' * (1 * (16 * (15 * ampR n) + 10) + 10 + (13 * (16 * w' + 10) + 10)) := (Nat.mul_add _ _ _).symm
      _ ≤ Wmax * (16 * (15 * ampR n) + 210 * Wmax + 500) := Nat.mul_le_mul hwW (by omega)
  have h11_87 : ρ11 87 = 15 * ampR n := by dsimp [ρ11]; rw [setR96_ne (by decide), h87]
  have hB_90 : ρB 90 = L := by dsimp [ρB]; rw [setR96_ne (by decide), h90]
  have h13_85 : ρ13 85 = S := by dsimp [ρ13, ρB]; rw [setR96_ne (by decide), setR96_ne (by decide), h85]
  have hC_89 : ρC 89 = w' := by dsimp [ρC, ρB]; rw [setR96_ne (by decide), setR96_ne (by decide), h89]
  have h15_89 : ρ15 89 = w' := by dsimp [ρ15]; rw [setR96_ne (by decide), hC_89]
  have h16_89 : ρ16 89 = w' := by dsimp [ρ16]; rw [setR96_ne (by decide), setR96_ne (by decide), h15_89]
  rw [h89, h11_87, hB_90, h13_85, hC_89, h15_89, h16_89]; omega

private theorem loadExtSweepStepArgs95_spec {m : Nat} {w : List OutSym}
    (n w' Wmax : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h85 : ρ 85 = sweepS n) (h87 : ρ 87 = 15 * ampR n)
    (h89 : ρ 89 = w') (h90 : ρ 90 = 0) (h91 : ρ 91 = 0) (h92 : ρ 92 = 0)
    (h94 : ρ 94 = 0) (h95 : ρ 95 = 0)
    (hw1 : 1 ≤ w') (hwW : w' ≤ Wmax) (hSm : sweepS n ≤ m)
    (hStepM : step1WiresNA w' (sweepL w') (sweepS n) ≤ m) :
    Runs w loadExtSweepStepArgs95 ρ pos
      (setR (setR (setR (setR (setR ρ 90 (sweepL w')) 91 (step1WiresNA w' (sweepL w') (sweepS n)))
        92 (sweepKR n w')) 94 (2 * sweepL w' * sweepS n)) 95 (icAb w'))
      pos (extSweepSetupCost n Wmax m) [] := by
  have hw_m : w' ≤ m := by unfold step1WiresNA at hStepM; omega
  have hL_m : sweepL w' ≤ 4 * m := by unfold sweepL; omega
  have hA := loadExtSweepStepA95_spec (m := m) (w := w) n w' Wmax ρ pos hz h85 h89 h90 h91 hw1 hwW hSm hStepM
  set ρA := setR (setR ρ 90 (sweepL w')) 91 (step1WiresNA w' (sweepL w') (sweepS n))
  have hB := loadExtSweepStepB95_spec (m := m) (w := w) n w' Wmax ρA pos
    (by intro i hi; dsimp [ρA]; rw [setR96_ne (by omega), setR96_ne (by omega)]; exact hz i hi)
    (by dsimp [ρA]; rw [setR96_ne (by decide), setR96_ne (by decide), h85])
    (by dsimp [ρA]; rw [setR96_ne (by decide), setR96_ne (by decide), h87])
    (by dsimp [ρA]; rw [setR96_ne (by decide), setR96_ne (by decide), h89])
    (by dsimp [ρA]; rw [setR96_ne (by decide), setR_same])
    (by dsimp [ρA]; rw [setR96_ne (by decide), setR96_ne (by decide), h92])
    (by dsimp [ρA]; rw [setR96_ne (by decide), setR96_ne (by decide), h94])
    (by dsimp [ρA]; rw [setR96_ne (by decide), setR96_ne (by decide), h95])
    hwW hw_m hL_m
  have hseq := runs_seq hA hB
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  unfold extSweepSetupCost
  have hmul : sweepL Wmax * (32 * sweepS n + 30) + sweepL Wmax * (32 * sweepS n + 30) =
      sweepL Wmax * (64 * sweepS n + 60) := by
    rw [← Nat.mul_add]; exact congrArg (sweepL Wmax * ·) (by omega)
  omega

/-- One iteration of the outer width-sweep loop for `extractDivisorG`. -/
def emitExtractSweepStep95 : Stmt 95 :=
  .seq loadExtSweepStepArgs95
  (.seq emitExtractBlock95
  (.seq zeroExtSweepStepArgs95
  (.seq (.inc 89)
        (.dec 93))))

/-- Outer width-sweep loop for `extractDivisorG`. -/
def emitExtractSweep95 : Stmt 95 :=
  .whileNZ 93 emitExtractSweepStep95

def extSweepStepCost (n Wmax m : Nat) : Nat :=
  extSweepSetupCost n Wmax m +
  sweepKR n Wmax * (extCopyCost n Wmax m + 16 * m + 20) +
  50 * m + 200

private theorem extCopyCost_mono {n w1 w2 m : Nat} (h : w1 ≤ w2) :
    extCopyCost n w1 m ≤ extCopyCost n w2 m := by
  unfold extCopyCost extCopyFwdCost
  have hL : sweepL w1 ≤ sweepL w2 := by unfold sweepL; omega
  have h1 : (2 * sweepL w1 * sweepS n + w1) * (192 * m + 40) ≤
      (2 * sweepL w2 * sweepS n + w2) * (192 * m + 40) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hL)) h)
  have h2 : kitaevDecodeCost (sweepS n) (sweepL w1) (kitaevCounterWidth (sweepS n)) m ≤
      kitaevDecodeCost (sweepS n) (sweepL w2) (kitaevCounterWidth (sweepS n)) m := by
    unfold kitaevDecodeCost
    have := Nat.mul_le_mul_right (kitaevLevelCost (sweepS n) (kitaevCounterWidth (sweepS n)) m + 10) hL
    omega
  omega

private theorem zeroExtSweepStepArgs95_spec {m : Nat} {w : List OutSym}
    (v90 v91 v94 v95 : Nat) (ρ : Regs 95) (pos : Nat)
    (h90 : ρ 90 = v90) (h91 : ρ 91 = v91) (h94 : ρ 94 = v94) (h95 : ρ 95 = v95)
    (hm90 : v90 ≤ m) (hm91 : v91 ≤ m) (hm94 : v94 ≤ m) (hm95 : v95 ≤ m) :
    Runs w zeroExtSweepStepArgs95 ρ pos
      (setR (setR (setR (setR ρ 90 0) 91 0) 94 0) 95 0) pos (30 * m + 20) [] := by
  have z90 := zeroReg_spec (w := w) 90 v90 ρ pos h90
  set ρ1 := setR ρ 90 0
  have z91 := zeroReg_spec (w := w) 91 v91 ρ1 pos (by dsimp [ρ1]; rw [setR96_ne (by decide), h91])
  set ρ2 := setR ρ1 91 0
  have z94 := zeroReg_spec (w := w) 94 v94 ρ2 pos (by dsimp [ρ2, ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide), h94])
  set ρ3 := setR ρ2 94 0
  have z95 := zeroReg_spec (w := w) 95 v95 ρ3 pos (by dsimp [ρ3, ρ2, ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), h95])
  have hseq := runs_seq z90 (runs_seq z91 (runs_seq z94 z95))
  simp only [List.nil_append] at hseq
  exact runs_mono (by omega) hseq

private theorem sweepStep_h3_eq (ρ : Regs 95) (v90 v91 v92 v94 v95 v81 v83 : Nat)
    (h90 : ρ 90 = 0) (h91 : ρ 91 = 0) (h92 : ρ 92 = 0) (h94 : ρ 94 = 0) (h95 : ρ 95 = 0) :
    setR (setR (setR (setR
      (setR (setR (setR (setR (setR (setR (setR (setR ρ 90 v90) 91 v91) 92 v92) 94 v94) 95 v95)
        81 v81) 83 v83) 92 0) 90 0) 91 0) 94 0) 95 0 =
    setR (setR ρ 81 v81) 83 v83 := by
  funext i
  by_cases hi95 : i.val = 95
  · have : i = 95 := Fin.ext hi95; subst this; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), h95]
  · rw [setR96_ne (r := 95) hi95]
    by_cases hi94 : i.val = 94
    · have : i = 94 := Fin.ext hi94; subst this; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), h94]
    · rw [setR96_ne (r := 94) hi94]
      by_cases hi91 : i.val = 91
      · have : i = 91 := Fin.ext hi91; subst this; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), h91]
      · rw [setR96_ne (r := 91) hi91]
        by_cases hi90 : i.val = 90
        · have : i = 90 := Fin.ext hi90; subst this; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), h90]
        · rw [setR96_ne (r := 90) hi90]
          by_cases hi92 : i.val = 92
          · have : i = 92 := Fin.ext hi92; subst this; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), h92]
          · rw [setR96_ne (r := 92) hi92]
            by_cases hi83 : i.val = 83
            · have : i = 83 := Fin.ext hi83; subst this; rw [setR_same, setR_same]
            · rw [setR96_ne (r := 83) hi83, setR96_ne (r := 83) hi83]
              by_cases hi81 : i.val = 81
              · have : i = 81 := Fin.ext hi81; subst this; rw [setR_same, setR_same]
              · rw [setR96_ne (r := 81) hi81, setR96_ne (r := 81) hi81]
                rw [setR96_ne (r := 95) hi95, setR96_ne (r := 94) hi94, setR96_ne (r := 92) hi92,
                    setR96_ne (r := 91) hi91, setR96_ne (r := 90) hi90]

private theorem emitExtractSweepStepTail95_spec {m : Nat} {w : List OutSym}
    (n w0 cnt sOff rfBase : Nat) (ρ : Regs 95) (pos : Nat)
    (h89 : ρ 89 = w0) (h90 : ρ 90 = 0) (h91 : ρ 91 = 0) (h92 : ρ 92 = 0)
    (h93 : ρ 93 = cnt + 1) (h94 : ρ 94 = 0) (h95 : ρ 95 = 0)
    (hL_m : sweepL w0 ≤ m) (hStepM : step1WiresNA w0 (sweepL w0) (sweepS n) ≤ m)
    (htwoLS_m : 2 * sweepL w0 * sweepS n ≤ m) (hic_m : icAb w0 ≤ m) :
    let stp := step1WiresNA w0 (sweepL w0) (sweepS n)
    let K := sweepKR n w0
    let ρ1 := setR (setR (setR (setR (setR ρ 90 (sweepL w0)) 91 stp) 92 K) 94 (2 * sweepL w0 * sweepS n)) 95 (icAb w0)
    let ρ2 := setR (setR (setR ρ1 81 (sOff + K * stp)) 83 (rfBase + K)) 92 0
    Runs w (.seq zeroExtSweepStepArgs95 (.seq (.inc 89) (.dec 93))) ρ2 pos
      (setR (setR (setR (setR ρ 81 (sOff + blockWiresR n w0)) 83 (rfBase + K)) 89 (w0 + 1)) 93 cnt) pos
      (30 * m + 23) [] := by
  intro stp K ρ1 ρ2
  have hblk_eq : blockWiresR n w0 = K * stp := by unfold blockWiresR; rw [Nat.mul_comm]
  have s3 := zeroExtSweepStepArgs95_spec (m := m) (w := w) (sweepL w0) stp (2 * sweepL w0 * sweepS n) (icAb w0) ρ2 pos
    (by dsimp [ρ2, ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR_same])
    (by dsimp [ρ2, ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR_same])
    (by dsimp [ρ2, ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR_same])
    (by dsimp [ρ2, ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR_same])
    hL_m hStepM htwoLS_m hic_m
  have h3_eq : setR (setR (setR (setR ρ2 90 0) 91 0) 94 0) 95 0 =
      setR (setR ρ 81 (sOff + blockWiresR n w0)) 83 (rfBase + K) := by
    rw [hblk_eq]; exact sweepStep_h3_eq ρ _ _ _ _ _ _ _ h90 h91 h92 h94 h95
  rw [h3_eq] at s3
  set ρ3 := setR (setR ρ 81 (sOff + blockWiresR n w0)) 83 (rfBase + K)
  have s4 : Runs w (.inc 89) ρ3 pos (setR ρ3 89 (w0 + 1)) pos 1 [] :=
    ⟨1, Nat.le_refl _, by
      have h3_89 : ρ3 89 = w0 := by dsimp [ρ3]; rw [setR96_ne (by decide), setR96_ne (by decide), h89]
      simpa [h3_89] using Exec.inc (w := w) 89 ρ3 pos⟩
  set ρ4 := setR ρ3 89 (w0 + 1)
  have s5 : Runs w (.dec 93) ρ4 pos (setR ρ4 93 cnt) pos 2 [] :=
    ⟨2, Nat.le_refl _, by
      have h4_93 : ρ4 93 = cnt + 1 := by dsimp [ρ4, ρ3]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), h93]
      simpa [h4_93] using Exec.dec (w := w) 93 ρ4 pos⟩
  have h := runs_seq s3 (runs_seq s4 s5)
  simp only [List.nil_append] at h
  exact runs_mono (by omega) h

private theorem emitExtractSweepStep95_spec {m : Nat} {w : List OutSym}
    (n MsBase outD p w0 Wmax cnt sOff rfBase : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h79 : ρ 79 = n) (h80 : ρ 80 = MsBase) (h81 : ρ 81 = sOff)
    (h82 : ρ 82 = outD) (h83 : ρ 83 = rfBase) (h84 : ρ 84 = p)
    (h85 : ρ 85 = sweepS n) (h86 : ρ 86 = kitaevCounterWidth (sweepS n))
    (h87 : ρ 87 = 15 * ampR n) (h88 : ρ 88 = extOsW n) (h89 : ρ 89 = w0)
    (h90 : ρ 90 = 0) (h91 : ρ 91 = 0) (h92 : ρ 92 = 0) (h93 : ρ 93 = cnt + 1) (h94 : ρ 94 = 0) (h95 : ρ 95 = 0)
    (hw0 : 1 ≤ w0) (hwHalf : w0 ≤ n / 2) (hwW : w0 ≤ Wmax)
    (hSm : sweepS n ≤ m) (hMsm : MsBase + (n + 5) ≤ m) (hOutm : outD + (n + 5) ≤ m)
    (hrfm : rfBase + sweepKR n w0 ≤ m) (hsm : sOff + blockWiresR n w0 ≤ m) (hpm : p + extractWorkSize n ≤ m)
    (hrfOut : rfBase + sweepKR n w0 ≤ outD ∨ outD + (n + 5) ≤ rfBase)
    (hMsDisj : MsBase + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ MsBase)
    (hsDisj : sOff + blockWiresR n w0 ≤ p ∨ p + extractWorkSize n ≤ sOff)
    (hrfDisj : rfBase + sweepKR n w0 ≤ p ∨ p + extractWorkSize n ≤ rfBase)
    (hOutDisj : outD + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ outD) :
    Runs w emitExtractSweepStep95 ρ pos
      (setR (setR (setR (setR ρ 81 (sOff + blockWiresR n w0)) 83 (rfBase + sweepKR n w0)) 89 (w0 + 1)) 93 cnt) pos
      (extSweepStepCost n Wmax m - 4)
      (encodeQuantumGates (compile m (extractBlockG MsBase sOff outD rfBase w0 n p (sweepKR n w0)))) := by
  have hblk_eq : blockWiresR n w0 = sweepKR n w0 * step1WiresNA w0 (sweepL w0) (sweepS n) := by
    unfold blockWiresR; rw [Nat.mul_comm]
  have hKpos : 1 ≤ sweepKR n w0 := by unfold sweepKR ampR; exact Nat.mul_pos (by omega) (by omega)
  have hStepM : step1WiresNA w0 (sweepL w0) (sweepS n) ≤ m := by
    have : 1 * step1WiresNA w0 (sweepL w0) (sweepS n) ≤ sweepKR n w0 * step1WiresNA w0 (sweepL w0) (sweepS n) :=
      Nat.mul_le_mul_right _ hKpos
    omega
  have htwoLS_m : 2 * sweepL w0 * sweepS n ≤ m := by
    have : step1WiresNA w0 (sweepL w0) (sweepS n) = w0 + kIC w0 + 1 + 1 + 2 * sweepL w0 * sweepS n := by
      unfold step1WiresNA; rw [kitSched_length]
    omega
  have hic_m : icAb w0 ≤ m := by
    have : icAb w0 ≤ kIC w0 := by unfold icAb kIC powSize; omega
    have : step1WiresNA w0 (sweepL w0) (sweepS n) = w0 + kIC w0 + 1 + 1 + 2 * sweepL w0 * sweepS n := by
      unfold step1WiresNA; rw [kitSched_length]
    omega
  have hL_m : sweepL w0 ≤ m := by
    have hS1 : 1 ≤ sweepS n := by unfold sweepS; omega
    have : sweepL w0 ≤ 2 * sweepL w0 * sweepS n := by
      calc sweepL w0 = sweepL w0 * 1 := (Nat.mul_one _).symm
        _ ≤ (2 * sweepL w0) * sweepS n := Nat.mul_le_mul (by omega) hS1
    omega
  have s1 := loadExtSweepStepArgs95_spec (m := m) (w := w) n w0 Wmax ρ pos
    hz h85 h87 h89 h90 h91 h92 h94 h95 hw0 hwW hSm hStepM
  set ρ1 := setR (setR (setR (setR (setR ρ 90 (sweepL w0)) 91 (step1WiresNA w0 (sweepL w0) (sweepS n))) 92 (sweepKR n w0)) 94 (2 * sweepL w0 * sweepS n)) 95 (icAb w0)
  have h1_lt : ∀ r : Fin 96, r.val < 90 → ρ1 r = ρ r := fun r hr => by
    dsimp [ρ1]; rw [setR96_ne (by omega), setR96_ne (by omega), setR96_ne (by omega), setR96_ne (by omega), setR96_ne (by omega)]
  have s2 := emitExtractBlock95_spec (m := m) (w := w) n MsBase outD p w0 (sweepKR n w0) sOff rfBase ρ1 pos
    (fun i hi => by rw [h1_lt i (by omega)]; exact hz i hi)
    (by rw [h1_lt 79 (by decide), h79]) (by rw [h1_lt 80 (by decide), h80]) (by rw [h1_lt 81 (by decide), h81])
    (by rw [h1_lt 82 (by decide), h82]) (by rw [h1_lt 83 (by decide), h83]) (by rw [h1_lt 84 (by decide), h84])
    (by rw [h1_lt 85 (by decide), h85]) (by rw [h1_lt 86 (by decide), h86]) (by rw [h1_lt 88 (by decide), h88])
    (by rw [h1_lt 89 (by decide), h89])
    (by dsimp [ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR_same])
    (by dsimp [ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR_same])
    (by dsimp [ρ1]; rw [setR96_ne (by decide), setR96_ne (by decide), setR_same])
    (by dsimp [ρ1]; rw [setR96_ne (by decide), setR_same])
    (by dsimp [ρ1]; rw [setR_same])
    hwHalf hMsm hOutm hrfm (by rw [← hblk_eq]; exact hsm) hpm
    hrfOut hMsDisj (by rw [← hblk_eq]; exact hsDisj) hrfDisj hOutDisj
  have s345 := emitExtractSweepStepTail95_spec (m := m) (w := w) n w0 cnt sOff rfBase ρ pos
    h89 h90 h91 h92 h93 h94 h95 hL_m hStepM htwoLS_m hic_m
  have hbody := runs_seq s1 (runs_seq s2 s345)
  simp only [List.nil_append, List.append_nil] at hbody
  have hKmono : sweepKR n w0 * (extCopyCost n w0 m + 16 * m + 20) ≤
      sweepKR n Wmax * (extCopyCost n Wmax m + 16 * m + 20) :=
    Nat.mul_le_mul (by unfold sweepKR; exact Nat.mul_le_mul_left _ hwW)
      (Nat.add_le_add_right (Nat.add_le_add_right (extCopyCost_mono hwW) (16 * m)) 20)
  rcases hbody with ⟨t0, ht0, hex⟩
  have ht0' : t0 ≤ extSweepStepCost n Wmax m - 4 := by unfold extSweepStepCost; omega
  exact ⟨t0, ht0', hex⟩

theorem emitExtractSweep95_spec {m : Nat} {w : List OutSym}
    (n MsBase outD p : Nat) (hSm : sweepS n ≤ m)
    (hMsm : MsBase + (n + 5) ≤ m) (hOutm : outD + (n + 5) ≤ m) (hpm : p + extractWorkSize n ≤ m)
    (hMsDisj : MsBase + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ MsBase)
    (hOutDisj : outD + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ outD) :
    ∀ (cnt w0 sOff rfBase : Nat) (ρ : Regs 95) (pos : Nat),
      ZeroLt95 79 ρ → ρ 79 = n → ρ 80 = MsBase → ρ 81 = sOff →
      ρ 82 = outD → ρ 83 = rfBase → ρ 84 = p →
      ρ 85 = sweepS n → ρ 86 = kitaevCounterWidth (sweepS n) →
      ρ 87 = 15 * ampR n → ρ 88 = extOsW n → ρ 89 = w0 →
      ρ 90 = 0 → ρ 91 = 0 → ρ 92 = 0 → ρ 93 = cnt → ρ 94 = 0 → ρ 95 = 0 →
      1 ≤ w0 → w0 + cnt ≤ n / 2 + 1 →
      rfBase + ((List.range' w0 cnt).map (sweepKR n)).sum ≤ m →
      sOff + sweepWiresR n (List.range' w0 cnt) ≤ m →
      (rfBase + ((List.range' w0 cnt).map (sweepKR n)).sum ≤ outD ∨ outD + (n + 5) ≤ rfBase) →
      (sOff + sweepWiresR n (List.range' w0 cnt) ≤ p ∨ p + extractWorkSize n ≤ sOff) →
      (rfBase + ((List.range' w0 cnt).map (sweepKR n)).sum ≤ p ∨ p + extractWorkSize n ≤ rfBase) →
      Runs w emitExtractSweep95 ρ pos
        (setR (setR (setR (setR ρ 81 (sOff + sweepWiresR n (List.range' w0 cnt)))
          83 (rfBase + ((List.range' w0 cnt).map (sweepKR n)).sum)) 89 (w0 + cnt)) 93 0) pos
        (cnt * extSweepStepCost n (w0 + cnt) m + 2)
        (encodeQuantumGates (compile m (extractSweepG MsBase sOff outD rfBase n p (List.range' w0 cnt))))
  | 0, w0, sOff, rfBase, ρ, pos, _, _, _, h81, _, h83, _, _, _, _, _, h89, _, _, _, h93, _, _, _, _, _, _, _, _, _ => by
    have hEq : setR (setR (setR (setR ρ 81 (sOff + sweepWiresR n (List.range' w0 0)))
        83 (rfBase + ((List.range' w0 0).map (sweepKR n)).sum)) 89 (w0 + 0)) 93 0 = ρ := by
      funext i
      by_cases h3 : i.val = 93
      · have : i = 93 := Fin.ext h3; subst this; rw [setR_same, h93]
      · rw [setR96_ne h3]
        by_cases h9 : i.val = 89
        · have : i = 89 := Fin.ext h9; subst this; rw [setR_same, h89]; omega
        · rw [setR96_ne h9]
          by_cases h3' : i.val = 83
          · have : i = 83 := Fin.ext h3'; subst this; rw [setR_same, h83]; simp [List.range']
          · rw [setR96_ne h3']
            by_cases h1 : i.val = 81
            · have : i = 81 := Fin.ext h1; subst this; rw [setR_same, h81]; simp [List.range', sweepWiresR]
            · rw [setR96_ne h1]
    rw [hEq]
    exact ⟨2, by omega, by simpa [emitExtractSweep95, List.range', extractSweepG, compile, encodeQuantumGates] using Exec.whileZ (w := w) h93⟩
  | cnt + 1, w0, sOff, rfBase, ρ, pos, hz, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89,
      h90, h91, h92, h93, h94, h95, hw0, hwEnd, hrfm, hsm, hrfOut, hsDisj, hrfDisj => by
    have hrange : List.range' w0 (cnt + 1) = w0 :: List.range' (w0 + 1) cnt := List.range'_succ
    have hsw : sweepWiresR n (List.range' w0 (cnt + 1)) =
        sweepWiresR n (List.range' (w0 + 1) cnt) + blockWiresR n w0 := by rw [hrange]; rfl
    have hsum : ((List.range' w0 (cnt + 1)).map (sweepKR n)).sum =
        sweepKR n w0 + ((List.range' (w0 + 1) cnt).map (sweepKR n)).sum := by
      rw [hrange, List.map_cons, List.sum_cons]
    have hstep := emitExtractSweepStep95_spec (m := m) (w := w) n MsBase outD p w0 (w0 + (cnt + 1)) cnt sOff rfBase ρ pos
      hz h79 h80 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90 h91 h92 h93 h94 h95
      hw0 (by omega) (by omega) hSm hMsm hOutm (by omega) (by omega) hpm
      (by rcases hrfOut with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      hMsDisj
      (by rcases hsDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      (by rcases hrfDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      hOutDisj
    set ρ' := setR (setR (setR (setR ρ 81 (sOff + blockWiresR n w0)) 83 (rfBase + sweepKR n w0)) 89 (w0 + 1)) 93 cnt
    have ih := emitExtractSweep95_spec (m := m) (w := w) n MsBase outD p hSm hMsm hOutm hpm hMsDisj hOutDisj
      cnt (w0 + 1) (sOff + blockWiresR n w0) (rfBase + sweepKR n w0) ρ' pos
      (by intro i hi; dsimp [ρ']; rw [setR96_ne (by omega), setR96_ne (by omega), setR96_ne (by omega), setR96_ne (by omega)]; exact hz i hi)
      (by simp [ρ', setR, h79]) (by simp [ρ', setR, h80]) (by dsimp [ρ', setR])
      (by simp [ρ', setR, h82]) (by dsimp [ρ', setR]) (by simp [ρ', setR, h84])
      (by simp [ρ', setR, h85]) (by simp [ρ', setR, h86]) (by simp [ρ', setR, h87])
      (by simp [ρ', setR, h88]) (by dsimp [ρ', setR]) (by simp [ρ', setR, h90])
      (by simp [ρ', setR, h91]) (by simp [ρ', setR, h92]) (by dsimp [ρ', setR])
      (by simp [ρ', setR, h94]) (by simp [ρ', setR, h95])
      (by omega) (by omega) (by omega) (by omega)
      (by rcases hrfOut with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      (by rcases hsDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      (by rcases hrfDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    have hEndEq : setR (setR (setR (setR ρ' 81 (sOff + blockWiresR n w0 + sweepWiresR n (List.range' (w0 + 1) cnt)))
        83 (rfBase + sweepKR n w0 + ((List.range' (w0 + 1) cnt).map (sweepKR n)).sum)) 89 (w0 + 1 + cnt)) 93 0 =
        setR (setR (setR (setR ρ 81 (sOff + sweepWiresR n (List.range' w0 (cnt + 1))))
          83 (rfBase + ((List.range' w0 (cnt + 1)).map (sweepKR n)).sum)) 89 (w0 + (cnt + 1))) 93 0 := by
      funext i
      by_cases hi93 : i.val = 93
      · have : i = 93 := Fin.ext hi93; subst this; rw [setR_same, setR_same]
      · rw [setR96_ne (r := 93) hi93, setR96_ne (r := 93) hi93]
        by_cases hi89 : i.val = 89
        · have : i = 89 := Fin.ext hi89; subst this; rw [setR_same, setR_same]; omega
        · rw [setR96_ne (r := 89) hi89, setR96_ne (r := 89) hi89]
          by_cases hi83 : i.val = 83
          · have : i = 83 := Fin.ext hi83; subst this; rw [setR_same, setR_same]; omega
          · rw [setR96_ne (r := 83) hi83, setR96_ne (r := 83) hi83]
            by_cases hi81 : i.val = 81
            · have : i = 81 := Fin.ext hi81; subst this; rw [setR_same, setR_same]; omega
            · rw [setR96_ne (r := 81) hi81, setR96_ne (r := 81) hi81]
              dsimp [ρ']; rw [setR96_ne (r := 93) hi93, setR96_ne (r := 89) hi89, setR96_ne (r := 83) hi83, setR96_ne (r := 81) hi81]
    rw [hEndEq] at ih
    obtain ⟨n1, hn1, e1⟩ := hstep
    obtain ⟨n2, hn2, e2⟩ := ih
    have hcnt_eq : w0 + 1 + cnt = w0 + (cnt + 1) := by omega
    rw [hcnt_eq] at hn2
    have hstep_cost : (cnt + 1) * extSweepStepCost n (w0 + (cnt + 1)) m + 2 =
        cnt * extSweepStepCost n (w0 + (cnt + 1)) m + 2 + extSweepStepCost n (w0 + (cnt + 1)) m := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hge4 : 4 ≤ extSweepStepCost n (w0 + (cnt + 1)) m := by unfold extSweepStepCost; omega
    have hout : encodeQuantumGates (compile m (extractSweepG MsBase sOff outD rfBase n p (List.range' w0 (cnt + 1)))) =
        encodeQuantumGates (compile m (extractBlockG MsBase sOff outD rfBase w0 n p (sweepKR n w0))) ++
        encodeQuantumGates (compile m (extractSweepG MsBase (sOff + blockWiresR n w0) outD (rfBase + sweepKR n w0) n p (List.range' (w0 + 1) cnt))) := by
      rw [hrange]; simp only [extractSweepG, compile_append, encodeQuantumGates_append]
    rw [hout]
    exact ⟨n1 + n2 + 4, by omega, by simpa [emitExtractSweep95] using Exec.whileS (by rw [h93]; omega) e1 e2⟩

/-- Setup for `emitExtractDivisor95`: from `79=n`, load `85=sweepS n`, `86=kitaevCounterWidth (sweepS n)`,
    `87=15*ampR n`, `88=extOsW n`, `89=2`, `93=n/2 - 1`. -/
def loadExtSetup95 : Stmt 95 :=
  .seq (.seq (addCopies 79 63 78 1) (.seq (liftStmtRS (by decide : 65 ≤ 95) loadSweepS65) (.seq (addCopies 52 85 78 1) (zeroReg 52))))
  (.seq (.seq (liftStmtRS (by decide : 65 ≤ 95) loadAmp15_65) (.seq (addCopies 65 87 78 1) (.seq (zeroReg 65) (zeroReg 63))))
  (.seq (.seq (addLin 85 67 78 2 1) (.seq (log2ConsumeFF 67 68 86) (.inc 86)))
  (.seq (.seq (addLin 79 67 78 1 1) (addMulLoop 67 85 88 78 2))
        (.seq (.inc 89) (.seq (.inc 89) (.seq (addCopies 79 67 78 1) (.seq (div2Consume 67 93) (.dec 93))))))))

def zeroExtSetup95 : Stmt 95 :=
  .seq (zeroReg 85) (.seq (zeroReg 86) (.seq (zeroReg 87) (.seq (zeroReg 88) (zeroReg 89))))

private theorem loadExtSetup95_spec {w : List OutSym}
    (n : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ) (h79 : ρ 79 = n)
    (h85 : ρ 85 = 0) (h86 : ρ 86 = 0) (h87 : ρ 87 = 0)
    (h88 : ρ 88 = 0) (h89 : ρ 89 = 0) (h93 : ρ 93 = 0) :
    Runs w loadExtSetup95 ρ pos
      (setR (setR (setR (setR (setR (setR ρ 85 (sweepS n)) 86 (kitaevCounterWidth (sweepS n)))
        87 (15 * ampR n)) 88 (extOsW n)) 89 2) 93 (n / 2 - 1))
      pos (4000000 * (n + 1) ^ 2 + 6000000) [] := by
  set S := sweepS n
  set cw := kitaevCounterWidth S
  have hS_val : S = 12288 * n + 18432 := by dsimp [S, sweepS]; omega
  have hA_val : 15 * ampR n = 30 * n + 120 := by unfold ampR; omega
  have h1 := addCopies_spec (w := w) (k := 95) 79 63 78 (by decide) (by decide) (by decide) 1 ρ pos (hz 78 (by decide))
  set ρ1 := setR ρ 63 (ρ 63 + 1 * ρ 79)
  have h1_63 : ρ1 63 = n := by dsimp [ρ1]; rw [setR_same, hz 63 (by decide), h79]; omega
  set σ1 : Regs 65 := fun i => ρ1 (liftRegRS (by decide : 65 ≤ 95) i)
  have h2_raw := loadSweepS65_spec (w := w) n σ1 pos
    (by intro i hi; dsimp [σ1, ρ1, liftRegRS]; rw [setR96_ne (by change i.val ≠ 63; omega)]; exact hz _ (by change i.val < 79; omega))
    (by change ρ1 52 = 0; simp [ρ1, setR, hz 52 (by decide)]) h1_63
  have h2 := runs_liftStmtFF (by decide : 65 ≤ 95) ρ1 _ h2_raw
  have h2_eq : patchLoFF (by decide : 65 ≤ 95) ρ1 (setR σ1 52 S) = setR ρ1 52 S := by
    funext i; dsimp [patchLoFF, σ1]
    by_cases h52 : i.val = 52
    · have : i = 52 := Fin.ext h52; subst this; rw [dite_eq_left (by decide), setR_same]; exact setR_same _ 52 _
    · rw [setR96_ne h52]; split
      · rw [setR_other _ _ (Fin.ne_of_val_ne h52)]; rfl
      · rfl
  rw [h2_eq] at h2
  set ρ2 := setR ρ1 52 S
  have h3 := addCopies_spec (w := w) (k := 95) 52 85 78 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, setR, hz 78 (by decide)])
  set ρ3 := setR ρ2 85 (ρ2 85 + 1 * ρ2 52)
  have h4 := zeroReg_spec (w := w) 52 S ρ3 pos (by simp [ρ3, ρ2, setR])
  set ρ4 := setR ρ3 52 0
  have h4_eq : ρ4 = setR (setR ρ 63 n) 85 S := by
    funext i
    by_cases h85' : i.val = 85
    · have : i = 85 := Fin.ext h85'; subst this; simp [ρ4, ρ3, ρ2, ρ1, setR, h85]
    · rw [setR96_ne h85']
      by_cases h63' : i.val = 63
      · have : i = 63 := Fin.ext h63'; subst this; simp [ρ4, ρ3, ρ2, ρ1, setR, hz 63 (by decide), h79]
      · rw [setR96_ne h63']
        by_cases h52 : i.val = 52
        · have : i = 52 := Fin.ext h52; subst this; dsimp [ρ4]; rw [setR_same, hz 52 (by decide)]
        · dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR96_ne h52, setR96_ne h85', setR96_ne h52, setR96_ne h63']
  have hp1 := runs_seq h1 (runs_seq h2 (runs_seq h3 h4))
  simp only [List.nil_append] at hp1
  rw [h4_eq] at hp1
  set ρA := setR (setR ρ 63 n) 85 S
  set σA : Regs 65 := fun i => ρA (liftRegRS (by decide : 65 ≤ 95) i)
  have h5_raw := loadAmp15_65_spec (w := w) n σA pos
    (by intro i hi; dsimp [σA, ρA, liftRegRS]; rw [setR96_ne (by change i.val ≠ 85; omega), setR96_ne (by change i.val ≠ 63; omega)]; exact hz _ (by change i.val < 79; omega))
    (by change ρA 63 = n; dsimp [ρA]; rw [setR96_ne (by decide), setR_same])
    (by change ρA 65 = 0; simp [ρA, setR, hz 65 (by decide)])
  have h5 := runs_liftStmtFF (by decide : 65 ≤ 95) ρA _ h5_raw
  have h5_eq : patchLoFF (by decide : 65 ≤ 95) ρA (setR σA 65 (15 * ampR n)) = setR ρA 65 (15 * ampR n) := by
    funext i; dsimp [patchLoFF, σA]
    by_cases h65 : i.val = 65
    · have : i = 65 := Fin.ext h65; subst this; rw [dite_eq_left (by decide), setR_same]; exact setR_same _ 65 _
    · rw [setR96_ne h65]; split
      · rw [setR_other _ _ (Fin.ne_of_val_ne h65)]; rfl
      · rfl
  rw [h5_eq] at h5
  set ρ5 := setR ρA 65 (15 * ampR n)
  have h6 := addCopies_spec (w := w) (k := 95) 65 87 78 (by decide) (by decide) (by decide) 1 ρ5 pos (by simp [ρ5, ρA, setR, hz 78 (by decide)])
  set ρ6 := setR ρ5 87 (ρ5 87 + 1 * ρ5 65)
  have h7 := zeroReg_spec (w := w) 65 (15 * ampR n) ρ6 pos (by simp [ρ6, ρ5, setR])
  set ρ7 := setR ρ6 65 0
  have h8 := zeroReg_spec (w := w) 63 n ρ7 pos (by dsimp [ρ7, ρ6, ρ5, ρA, setR])
  have h8_eq : setR ρ7 63 0 = setR (setR ρ 85 S) 87 (15 * ampR n) := by
    funext i
    by_cases h63 : i.val = 63
    · have : i = 63 := Fin.ext h63; subst this; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), hz 63 (by decide)]
    · rw [setR96_ne (r := 63) h63]; dsimp [ρ7]
      by_cases h65 : i.val = 65
      · have : i = 65 := Fin.ext h65; subst this; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), hz 65 (by decide)]
      · rw [setR96_ne (r := 65) h65]; dsimp [ρ6]
        by_cases h87' : i.val = 87
        · have : i = 87 := Fin.ext h87'; subst this
          dsimp [ρ5, ρA]; rw [setR_same, setR_same, setR96_ne (by decide), setR96_ne (by decide), setR96_ne (by decide), setR_same, h87]; omega
        · rw [setR96_ne (r := 87) h87', setR96_ne (r := 87) h87']; dsimp [ρ5, ρA]
          rw [setR96_ne (r := 65) h65]
          by_cases h85' : i.val = 85
          · have : i = 85 := Fin.ext h85'; subst this; rw [setR_same, setR_same]
          · rw [setR96_ne (r := 85) h85', setR96_ne (r := 85) h85', setR96_ne (r := 63) h63]
  have hp2 := runs_seq h5 (runs_seq h6 (runs_seq h7 h8))
  simp only [List.nil_append] at hp2
  rw [h8_eq] at hp2
  set ρB := setR (setR ρ 85 S) 87 (15 * ampR n)
  have h9 := addLin_spec (w := w) (k := 95) 85 67 78 (by decide) (by decide) (by decide) 2 1 ρB pos (by simp [ρB, setR, hz 78 (by decide)])
  set ρ9 := setR ρB 67 (ρB 67 + 2 * ρB 85 + 1)
  have h10 := log2ConsumeFF_spec (w := w) 67 68 86 (by decide) (by decide) (by decide) (2 * S + 1) ρ9 pos
    (by simp [ρ9, ρB, setR, hz 67 (by decide)]) (by simp [ρ9, ρB, setR, hz 68 (by decide)])
  set ρ10 := setR (setR ρ9 67 0) 86 (ρ9 86 + Nat.log2 (2 * S + 1))
  have h11 : Runs w (.inc 86) ρ10 pos (setR ρ10 86 (ρ10 86 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 86 ρ10 pos⟩
  have h11_eq : setR ρ10 86 (ρ10 86 + 1) = setR ρB 86 cw := by
    funext i
    by_cases h86' : i.val = 86
    · have : i = 86 := Fin.ext h86'; subst this
      simp [ρ10, ρ9, ρB, setR, h86, cw, kitaevCounterWidth]
    · rw [setR96_ne h86', setR96_ne h86']; dsimp [ρ10]; rw [setR96_ne h86']
      by_cases h67 : i.val = 67
      · have : i = 67 := Fin.ext h67; subst this; simp [ρB, setR, hz 67 (by decide)]
      · rw [setR96_ne h67]; dsimp [ρ9]; rw [setR96_ne h67]
  have hp3 := runs_seq h9 (runs_seq h10 h11)
  simp only [List.nil_append] at hp3
  rw [h11_eq] at hp3
  set ρC := setR ρB 86 cw
  have h12 := addLin_spec (w := w) (k := 95) 79 67 78 (by decide) (by decide) (by decide) 1 1 ρC pos (by simp [ρC, ρB, setR, hz 78 (by decide)])
  set ρ12 := setR ρC 67 (ρC 67 + 1 * ρC 79 + 1)
  have h13 := addMulLoop_spec (w := w) (k := 95) 67 85 88 78 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 2
    (n + 1) ρ12 pos (by simp [ρ12, ρC, ρB, setR, hz 67 (by decide), h79]) (by simp [ρ12, ρC, ρB, setR, hz 78 (by decide)])
  set ρ13 := setR (setR ρ12 67 0) 88 (ρ12 88 + 2 * (n + 1) * ρ12 85)
  have h13_eq : ρ13 = setR ρC 88 (extOsW n) := by
    funext i
    by_cases h88' : i.val = 88
    · have : i = 88 := Fin.ext h88'; subst this
      simp [ρ13, ρ12, ρC, ρB, setR, h88]; rfl
    · rw [setR96_ne h88']; dsimp [ρ13]; rw [setR96_ne h88']
      by_cases h67 : i.val = 67
      · have : i = 67 := Fin.ext h67; subst this; simp [ρC, ρB, setR, hz 67 (by decide)]
      · rw [setR96_ne h67]; dsimp [ρ12]; rw [setR96_ne h67]
  have hp4 := runs_seq h12 h13
  simp only [List.nil_append] at hp4
  rw [h13_eq] at hp4
  set ρD := setR ρC 88 (extOsW n)
  have h14 : Runs w (.inc 89) ρD pos (setR ρD 89 (ρD 89 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 89 ρD pos⟩
  set ρ14 := setR ρD 89 (ρD 89 + 1)
  have h15 : Runs w (.inc 89) ρ14 pos (setR ρ14 89 (ρ14 89 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 89 ρ14 pos⟩
  set ρ15 := setR ρ14 89 (ρ14 89 + 1)
  have h16 := addCopies_spec (w := w) (k := 95) 79 67 78 (by decide) (by decide) (by decide) 1 ρ15 pos (by simp [ρ15, ρ14, ρD, ρC, ρB, setR, hz 78 (by decide)])
  set ρ16 := setR ρ15 67 (ρ15 67 + 1 * ρ15 79)
  have h17 := div2Consume_spec (w := w) 67 93 (by decide) n ρ16 pos (by simp [ρ16, ρ15, ρ14, ρD, ρC, ρB, setR, hz 67 (by decide), h79])
  set ρ17 := setR (setR ρ16 67 0) 93 (ρ16 93 + n / 2)
  have h18 : Runs w (.dec 93) ρ17 pos (setR ρ17 93 (ρ17 93 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 93 ρ17 pos⟩
  have h18_eq : setR ρ17 93 (ρ17 93 - 1) =
      setR (setR (setR (setR (setR (setR ρ 85 S) 86 cw) 87 (15 * ampR n)) 88 (extOsW n)) 89 2) 93 (n / 2 - 1) := by
    funext i
    by_cases hi93 : i.val = 93
    · have : i = 93 := Fin.ext hi93; subst this
      rw [setR_same, setR_same]; dsimp [ρ17, ρ16, ρ15, ρ14, ρD, ρC, ρB]; rw [setR_same]
      repeat rw [setR96_ne (by decide)]
      rw [h93]; omega
    · rw [setR96_ne (r := 93) hi93, setR96_ne (r := 93) hi93]; dsimp [ρ17]; rw [setR96_ne (r := 93) hi93]
      by_cases hi67 : i.val = 67
      · have : i = 67 := Fin.ext hi67; subst this
        rw [setR_same]; repeat rw [setR96_ne (by decide)]
        exact (hz 67 (by decide)).symm
      · rw [setR96_ne (r := 67) hi67]; dsimp [ρ16]; rw [setR96_ne (r := 67) hi67]
        by_cases hi89 : i.val = 89
        · have : i = 89 := Fin.ext hi89; subst this
          rw [setR_same]; dsimp [ρ15, ρ14, ρD, ρC, ρB]; rw [setR_same, setR_same]
          repeat rw [setR96_ne (by decide)]
          rw [h89]
        · rw [setR96_ne (r := 89) hi89]; dsimp [ρ15, ρ14]
          rw [setR96_ne (r := 89) hi89, setR96_ne (r := 89) hi89]
          by_cases hi88 : i.val = 88
          · have : i = 88 := Fin.ext hi88; subst this; dsimp [ρD]; rw [setR_same, setR_same]
          · rw [setR96_ne (r := 88) hi88]; dsimp [ρD]; rw [setR96_ne (r := 88) hi88]
            by_cases hi87 : i.val = 87
            · have : i = 87 := Fin.ext hi87; subst this; dsimp [ρC, ρB]; rw [setR96_ne (by decide), setR_same, setR_same]
            · rw [setR96_ne (r := 87) hi87]
              by_cases hi86 : i.val = 86
              · have : i = 86 := Fin.ext hi86; subst this; dsimp [ρC]; rw [setR_same, setR_same]
              · rw [setR96_ne (r := 86) hi86]; dsimp [ρC, ρB]
                rw [setR96_ne (r := 86) hi86, setR96_ne (r := 87) hi87]
  have hp5 := runs_seq h14 (runs_seq h15 (runs_seq h16 (runs_seq h17 h18)))
  simp only [List.nil_append] at hp5
  rw [h18_eq] at hp5
  have hseq := runs_seq hp1 (runs_seq hp2 (runs_seq hp3 (runs_seq hp4 hp5)))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have h2_52 : ρ2 52 = S := by dsimp [ρ2, setR]
  have h5_65 : ρ5 65 = 15 * ampR n := by dsimp [ρ5, setR]
  have hB_85 : ρB 85 = S := by dsimp [ρB, setR]
  have hC_79 : ρC 79 = n := by simp [ρC, ρB, setR, h79]
  have h12_85 : ρ12 85 = S := by dsimp [ρ12, ρC, ρB, setR]
  have h15_79 : ρ15 79 = n := by simp [ρ15, ρ14, ρD, ρC, ρB, setR, h79]
  rw [h79, h2_52, h5_65, hB_85, hC_79, h12_85, h15_79]
  have hmul : (n + 1) * (2 * (16 * S + 10) + 10) ≤ 700000 * (n + 1) ^ 2 := by
    have h1 : 2 * (16 * S + 10) + 10 ≤ 700000 * (n + 1) := by omega
    calc (n + 1) * (2 * (16 * S + 10) + 10) ≤ (n + 1) * (700000 * (n + 1)) := Nat.mul_le_mul_left _ h1
      _ = 700000 * (n + 1) ^ 2 := by rw [Nat.mul_left_comm, Nat.pow_two]
  have h1_le : n + 1 ≤ (n + 1) ^ 2 := by
    calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos n)
      _ = (n + 1) ^ 2 := by rw [Nat.pow_two]
  omega

/-- Full `Stmt 95` emitter for `extractDivisorG MsBase qOff outD rfBase n p`.
    Args: `79=n (6 ≤ n)`, `80=MsBase`, `81=qOff`, `82=outD`, `83=rfBase`, `84=p`; all other regs `0`.
    Advances `81` to `qOff + roundOracleWires n`, `83` to `rfBase + totalCopies n`, preserves `79, 80, 82, 84`,
    restores all other regs to `0`. -/
def emitExtractDivisor95 : Stmt 95 :=
  .seq loadExtSetup95
  (.seq emitExtractSweep95
        zeroExtSetup95)

def extractDivisorCost (n m : Nat) : Nat :=
  (n / 2 - 1) * extSweepStepCost n (n / 2 + 1) m +
  4000000 * (n + 1) ^ 2 + 20 * m + 6500000

theorem emitExtractDivisor95_spec {m : Nat} {w : List OutSym}
    (n MsBase qOff outD rfBase p : Nat) (ρ : Regs 95) (pos : Nat)
    (hz : ZeroLt95 79 ρ)
    (h79 : ρ 79 = n) (h80 : ρ 80 = MsBase) (h81 : ρ 81 = qOff)
    (h82 : ρ 82 = outD) (h83 : ρ 83 = rfBase) (h84 : ρ 84 = p)
    (h85 : ρ 85 = 0) (h86 : ρ 86 = 0) (h87 : ρ 87 = 0) (h88 : ρ 88 = 0)
    (h89 : ρ 89 = 0) (h90 : ρ 90 = 0) (h91 : ρ 91 = 0) (h92 : ρ 92 = 0)
    (h93 : ρ 93 = 0) (h94 : ρ 94 = 0) (h95 : ρ 95 = 0)
    (hn6 : 6 ≤ n) (hSm : sweepS n ≤ m)
    (hMsm : MsBase + (n + 5) ≤ m) (hOutm : outD + (n + 5) ≤ m)
    (hrfm : rfBase + totalCopies n ≤ m)
    (hqm : qOff + roundOracleWires n ≤ m)
    (hpm : p + extractWorkSize n ≤ m)
    (hrfOut : rfBase + totalCopies n ≤ outD ∨ outD + (n + 5) ≤ rfBase)
    (hMsDisj : MsBase + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ MsBase)
    (hqDisj : qOff + roundOracleWires n ≤ p ∨ p + extractWorkSize n ≤ qOff)
    (hrfDisj : rfBase + totalCopies n ≤ p ∨ p + extractWorkSize n ≤ rfBase)
    (hOutDisj : outD + (n + 5) ≤ p ∨ p + extractWorkSize n ≤ outD) :
    Runs w emitExtractDivisor95 ρ pos
      (setR (setR ρ 81 (qOff + roundOracleWires n)) 83 (rfBase + totalCopies n)) pos
      (extractDivisorCost n m)
      (encodeQuantumGates (compile m (extractDivisorG MsBase qOff outD rfBase n p))) := by
  have h1 := loadExtSetup95_spec (w := w) n ρ pos hz h79 h85 h86 h87 h88 h89 h93
  set ρ1 := setR (setR (setR (setR (setR (setR ρ 85 (sweepS n)) 86 (kitaevCounterWidth (sweepS n)))
    87 (15 * ampR n)) 88 (extOsW n)) 89 2) 93 (n / 2 - 1)
  have h2 := emitExtractSweep95_spec (m := m) (w := w) n MsBase outD p hSm hMsm hOutm hpm hMsDisj hOutDisj
    (n / 2 - 1) 2 qOff rfBase ρ1 pos
    (by intro i hi; dsimp [ρ1]; rw [setR96_ne (by omega), setR96_ne (by omega), setR96_ne (by omega), setR96_ne (by omega), setR96_ne (by omega), setR96_ne (by omega)]; exact hz i hi)
    (by simp [ρ1, setR, h79]) (by simp [ρ1, setR, h80]) (by simp [ρ1, setR, h81])
    (by simp [ρ1, setR, h82]) (by simp [ρ1, setR, h83]) (by simp [ρ1, setR, h84])
    (by dsimp [ρ1, setR]) (by dsimp [ρ1, setR]) (by dsimp [ρ1, setR])
    (by dsimp [ρ1, setR]) (by dsimp [ρ1, setR]) (by simp [ρ1, setR, h90])
    (by simp [ρ1, setR, h91]) (by simp [ρ1, setR, h92]) (by dsimp [ρ1, setR])
    (by simp [ρ1, setR, h94]) (by simp [ρ1, setR, h95])
    (by decide) (by omega)
    (by simpa [totalCopies, candWidthsHalf] using hrfm)
    (by simpa [roundOracleWires, candWidthsHalf] using hqm)
    (by simpa [totalCopies, candWidthsHalf] using hrfOut)
    (by simpa [roundOracleWires, candWidthsHalf] using hqDisj)
    (by simpa [totalCopies, candWidthsHalf] using hrfDisj)
  set ρ2 := setR (setR (setR (setR ρ1 81 (qOff + sweepWiresR n (List.range' 2 (n / 2 - 1))))
    83 (rfBase + ((List.range' 2 (n / 2 - 1)).map (sweepKR n)).sum)) 89 (2 + (n / 2 - 1))) 93 0
  have z85 := zeroReg_spec (w := w) 85 (sweepS n) ρ2 pos (by dsimp [ρ2, ρ1, setR])
  set ρ3 := setR ρ2 85 0
  have z86 := zeroReg_spec (w := w) 86 (kitaevCounterWidth (sweepS n)) ρ3 pos (by dsimp [ρ3, ρ2, ρ1, setR])
  set ρ4 := setR ρ3 86 0
  have z87 := zeroReg_spec (w := w) 87 (15 * ampR n) ρ4 pos (by dsimp [ρ4, ρ3, ρ2, ρ1, setR])
  set ρ5 := setR ρ4 87 0
  have z88 := zeroReg_spec (w := w) 88 (extOsW n) ρ5 pos (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1, setR])
  set ρ6 := setR ρ5 88 0
  have z89 := zeroReg_spec (w := w) 89 (2 + (n / 2 - 1)) ρ6 pos (by dsimp [ρ6, ρ5, ρ4, ρ3, ρ2, setR])
  have hEndEq : setR ρ6 89 0 = setR (setR ρ 81 (qOff + roundOracleWires n)) 83 (rfBase + totalCopies n) := by
    funext i
    by_cases hi89 : i.val = 89
    · have : i = 89 := Fin.ext hi89; subst this; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), h89]
    · rw [setR96_ne (r := 89) hi89]; dsimp [ρ6]
      by_cases hi88 : i.val = 88
      · have : i = 88 := Fin.ext hi88; subst this; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), h88]
      · rw [setR96_ne (r := 88) hi88]; dsimp [ρ5]
        by_cases hi87 : i.val = 87
        · have : i = 87 := Fin.ext hi87; subst this; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), h87]
        · rw [setR96_ne (r := 87) hi87]; dsimp [ρ4]
          by_cases hi86 : i.val = 86
          · have : i = 86 := Fin.ext hi86; subst this; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), h86]
          · rw [setR96_ne (r := 86) hi86]; dsimp [ρ3]
            by_cases hi85 : i.val = 85
            · have : i = 85 := Fin.ext hi85; subst this; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), h85]
            · rw [setR96_ne (r := 85) hi85]; dsimp [ρ2]
              by_cases hi93 : i.val = 93
              · have : i = 93 := Fin.ext hi93; subst this; rw [setR_same, setR96_ne (by decide), setR96_ne (by decide), h93]
              · rw [setR96_ne (r := 93) hi93, setR96_ne (r := 89) hi89]
                by_cases hi83 : i.val = 83
                · have : i = 83 := Fin.ext hi83; subst this; rw [setR_same, setR_same]; rfl
                · rw [setR96_ne (r := 83) hi83, setR96_ne (r := 83) hi83]
                  by_cases hi81 : i.val = 81
                  · have : i = 81 := Fin.ext hi81; subst this; rw [setR_same, setR_same]; rfl
                  · rw [setR96_ne (r := 81) hi81, setR96_ne (r := 81) hi81]
                    dsimp [ρ1]; rw [setR96_ne (r := 93) hi93, setR96_ne (r := 89) hi89, setR96_ne (r := 88) hi88,
                      setR96_ne (r := 87) hi87, setR96_ne (r := 86) hi86, setR96_ne (r := 85) hi85]
  rw [hEndEq] at z89
  have h3 := runs_seq z85 (runs_seq z86 (runs_seq z87 (runs_seq z88 z89)))
  simp only [List.nil_append] at h3
  have hseq := runs_seq h1 (runs_seq h2 h3)
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  have h2n : 2 + (n / 2 - 1) = n / 2 + 1 := by omega
  rw [h2n]
  have hEx_eq : extractWorkSize n = extOsW n + 4 * (n + 5) + 2 + extSubW n := rfl
  have hcw_le : kitaevCounterWidth (sweepS n) ≤ kitaevDecodeSize (kitaevCounterWidth (sweepS n)) := by
    unfold kitaevDecodeSize; omega
  have hkd_le : kitaevDecodeSize (kitaevCounterWidth (sweepS n)) ≤ extSubW n := Nat.le_max_left _ _
  have hA_val : 15 * ampR n = 30 * n + 120 := by unfold ampR; omega
  have hS_val : sweepS n = 12288 * n + 18432 := by unfold sweepS; omega
  have h1_le : n + 1 ≤ (n + 1) ^ 2 := by
    calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos n)
      _ = (n + 1) ^ 2 := by rw [Nat.pow_two]
  unfold extractDivisorCost; omega


/-! ## Section 5: Outer Round Assembly on `Stmt 103` -/

/-! ### 5a. Closed-form polynomial layout formulas and `ffWireMap` bridge lemmas -/

private theorem ffR_eq (n : Nat) : ffR n = 2 * n + 6 := by unfold ffR; omega
private theorem ffNodes_eq (n : Nat) : ffNodes n = 2 * n + 7 := by unfold ffNodes; omega

private theorem ffNb_sub (n : Nat) : ffNb n - n = 0 := by unfold ffNb; omega
private theorem ffKb_sub (n : Nat) : ffKb n - n = n + 5 := by unfold ffKb ffNb ffW; omega
private theorem ffValid_sub (n : Nat) : ffValid n - n = 2 * n + 10 := by unfold ffValid ffKb ffNb ffW; omega
private theorem ffNodesBase_sub (n : Nat) : ffNodesBase n - n = 2 * n + 11 := by
  unfold ffNodesBase ffValid ffKb ffNb ffW; omega

private theorem ffOhBase_sub (n : Nat) : ffOhBase n - n = (2 * n + 19) * n + 46 := by
  unfold ffOhBase ffNodesBase ffValid ffKb ffNb ffNodes ffW; grind

private theorem ffDoSplitBase_sub (n : Nat) : ffDoSplitBase n - n = (4 * n + 34) * n + 74 := by
  have h1 := ffOhBase_sub n
  have hge : n ≤ ffOhBase n := by unfold ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  unfold ffDoSplitBase ffR ffW; grind

private theorem ffDRegBase_sub (n : Nat) : ffDRegBase n - n = (4 * n + 36) * n + 80 := by
  have h1 := ffDoSplitBase_sub n
  have hge : n ≤ ffDoSplitBase n := by
    unfold ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  unfold ffDRegBase ffR; grind

private theorem ffQTmp_sub (n : Nat) : ffQTmp n - n = (6 * n + 52) * n + 110 := by
  have h1 := ffDRegBase_sub n
  have hge : n ≤ ffDRegBase n := by
    unfold ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  unfold ffQTmp ffR ffW; grind

private theorem ffZBit_sub (n : Nat) : ffZBit n - n = (6 * n + 53) * n + 115 := by
  have h1 := ffQTmp_sub n
  have hge : n ≤ ffQTmp n := by
    unfold ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  unfold ffZBit ffW; grind

private theorem ffFireBit_sub (n : Nat) : ffFireBit n - n = (6 * n + 53) * n + 116 := by
  have h1 := ffZBit_sub n
  have hge : n ≤ ffZBit n := by
    unfold ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  unfold ffFireBit; omega

private theorem ffAccBase_sub (n : Nat) : ffAccBase n - n = (6 * n + 53) * n + 117 := by
  have h1 := ffFireBit_sub n
  have hge : n ≤ ffFireBit n := by
    unfold ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  unfold ffAccBase; omega

private theorem ffFinalZero_sub (n : Nat) : ffFinalZero n - n = (6 * n + 55) * n + 124 := by
  have h1 := ffAccBase_sub n
  have hge : n ≤ ffAccBase n := by
    unfold ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  unfold ffFinalZero ffNodes; grind

private theorem ffOutWire_sub (n : Nat) : ffOutWire n - n = (6 * n + 55) * n + 125 := by
  have h1 := ffFinalZero_sub n
  have hge : n ≤ ffFinalZero n := by
    unfold ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  unfold ffOutWire; omega

private theorem ffRfBase_sub (n : Nat) : ffRfBase n - n = (6 * n + 55) * n + 126 := by
  have h1 := ffOutWire_sub n
  have hge : n ≤ ffOutWire n := by
    unfold ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  unfold ffRfBase; omega

private theorem ffQBlockBase_sub (n : Nat) :
    ffQBlockBase n - n = (ffRfBase n - n) + ffR n * totalCopies n := by
  have hge : n ≤ ffRfBase n := by
    unfold ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  unfold ffQBlockBase; omega

private theorem ffExtWork_sub (n : Nat) :
    ffExtWork n - n = (ffQBlockBase n - n) + ffR n * roundOracleWires n := by
  have hge : n ≤ ffQBlockBase n := by
    unfold ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  unfold ffExtWork; omega

private theorem ffSubWork_sub (n : Nat) :
    ffSubWork n - n = (ffExtWork n - n) + extractWorkSize n := by
  have hge : n ≤ ffExtWork n := by
    unfold ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  unfold ffSubWork; omega

private theorem ffTotalWires_sub (n : Nat) :
    ffTotalWires n - n = (ffSubWork n - n) + ffSubSize n := by
  have hge : n ≤ ffSubWork n := by
    unfold ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  unfold ffTotalWires; omega

private theorem ffNode_sub (n s : Nat) : ffNode n s - n = (2 * n + 11) + s * (n + 5) := by
  have hge : n ≤ ffNodesBase n := by unfold ffNodesBase ffValid ffKb ffNb; omega
  have hnb := ffNodesBase_sub n
  unfold ffNode ffW; grind

private theorem ffOh_sub (n s : Nat) : ffOh n s - n = ((2 * n + 19) * n + 46) + s * (n + 4) := by
  have hge : n ≤ ffOhBase n := by unfold ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  have hoh := ffOhBase_sub n
  unfold ffOh ffW; omega

private theorem ffDoSplit_sub (n s : Nat) : ffDoSplit n s - n = ((4 * n + 34) * n + 74) + s := by
  have hge : n ≤ ffDoSplitBase n := by
    unfold ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  have hds := ffDoSplitBase_sub n
  unfold ffDoSplit; omega

private theorem ffDReg_sub (n s : Nat) : ffDReg n s - n = ((4 * n + 36) * n + 80) + s * (n + 5) := by
  have hge : n ≤ ffDRegBase n := by
    unfold ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  have hdr := ffDRegBase_sub n
  unfold ffDReg ffW; grind

private theorem ffRf_sub (n s : Nat) :
    ffRf n s - n = ((6 * n + 55) * n + 126) + s * totalCopies n := by
  have hge : n ≤ ffRfBase n := by
    unfold ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  have hrf := ffRfBase_sub n
  unfold ffRf; omega

private theorem ffQBlock_sub (n s : Nat) :
    ffQBlock n s - n = (ffQBlockBase n - n) + s * roundOracleWires n := by
  have hge : n ≤ ffQBlockBase n := by
    unfold ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
  unfold ffQBlock; omega

private theorem ffSubSize_closed (n : Nat) :
    ffSubSize n = (5 * n + 64) * n + 206 := by
  have hdc : divCheckSize (n + 4) = (5 * n + 64) * n + 206 := by
    unfold divCheckSize dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize divSize divStepSize
    grind
  have hdq : divQuotSize (n + 4) ≤ divCheckSize (n + 4) := by
    unfold divQuotSize divCheckSize dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize
    omega
  have hpp : parsePairSize n ≤ divCheckSize (n + 4) := by unfold parsePairSize; rw [hdc]; grind
  have hnd : ffNodes n ≤ divCheckSize (n + 4) := by unfold ffNodes; rw [hdc]; grind
  unfold ffSubSize ffW
  rw [Nat.max_eq_left hnd, Nat.max_eq_right hdq, Nat.max_eq_right hpp, hdc]

private theorem two_sweepS_lt_pow (n : Nat) : 2 * sweepS n + 1 < 2 ^ (n + 17) := by
  induction n with
  | zero => unfold sweepS; decide
  | succ k ih =>
    have h1 : 2 * sweepS (k + 1) + 1 ≤ 2 * (2 * sweepS k + 1) := by unfold sweepS; omega
    have h2 : 2 ^ (k + 1 + 17) = 2 * 2 ^ (k + 17) := by
      rw [show k + 1 + 17 = (k + 17) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega

private theorem findSplitDivisorSize_closed (n : Nat) :
    findSplitDivisorSize (n + 4) (2 * n + 11) =
      ((134 * n + 2113) * n + 11167) * n + 19788 := by
  have heu : euSize (n + 4) = 10 * (n + 4 + 1) + 2 + (n + 4 + 1) * (18 * (n + 4 + 1) + 5) :=
    RMEmitGcdClean.euSize_closed (n + 4)
  have hcl : clampPairSize (n + 4) = 9 * (n + 5) + 2 := by
    unfold clampPairSize geqSize; omega
  have hdc : divCheckSize (n + 4) = (5 * n + 64) * n + 206 := by
    unfold divCheckSize dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize divSize divStepSize
    grind
  have hmul : mulOutSize (n + 5) (n + 5) = (n + 5) + (n + 5) * (13 * (n + 5) + 4) := by
    unfold mulOutSize stepSize modaddSize; grind
  unfold findSplitDivisorSize fsdOffSub fsdFlagsSize fsdSubSize
    gcdSize invOutOff invLoopOff invStateSize invSteps
    nrSize cpLeSize cpChainSize cappedMulSize cmStepSize geqSize
    cfCandSize cfSize shorHalfGcdSize shgSubSize mpSize mpStepSize
    dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes
    tryCandSize gcdSize invOutOff invLoopOff invStateSize invSteps
  rw [heu, hcl, hdc]
  have hmul' : mulOutSize (n + 4 + 1) (n + 4 + 1) = (n + 5) + (n + 5) * (13 * (n + 5) + 4) := hmul
  rw [hmul']
  grind

private theorem extractWorkSize_closed (n : Nat) :
    extractWorkSize n = ((134 * n + 26689) * n + 72611) * n + 56674 := by
  have hfsd := findSplitDivisorSize_closed n
  have hlog : Nat.log2 (2 * sweepS n + 1) < n + 17 :=
    (Nat.log2_lt (by omega)).mpr (two_sweepS_lt_pow n)
  have hkd : kitaevDecodeSize (kitaevCounterWidth (sweepS n)) ≤ findSplitDivisorSize (n + 4) (2 * n + 11) := by
    unfold kitaevDecodeSize kitaevCounterWidth
    rw [hfsd]; grind
  have hn5 : n + 5 ≤ findSplitDivisorSize (n + 4) (2 * n + 11) := by rw [hfsd]; grind
  unfold extractWorkSize extSubOff extSubW
  rw [Nat.max_eq_left hn5, Nat.max_eq_right hkd, hfsd]
  unfold extOsW sweepS; grind

private theorem sum_range'_2_mul (c : Nat) : ∀ k,
    ((List.range' 2 k).map (fun w' => c * w')).sum = c * ((k + 1) * (k + 2) / 2 - 1)
  | 0 => by simp [List.range']
  | k + 1 => by
    rw [List.range'_concat, List.map_append, List.sum_append, sum_range'_2_mul c k]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hdiv : ((k + 1) * (k + 2) / 2 - 1) + (k + 2) = (k + 2) * (k + 3) / 2 - 1 := by
      have hge1 : 1 ≤ (k + 1) * (k + 2) / 2 := by
        have : 2 ≤ (k + 1) * (k + 2) := by
          calc 2 = 1 * 2 := rfl
            _ ≤ (k + 1) * (k + 2) := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hmul : (k + 2) * (k + 3) = (k + 1) * (k + 2) + 2 * (k + 2) := by grind
      rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      omega
    have hk2 : 2 + 1 * k = k + 2 := by omega
    rw [hk2, ← Nat.mul_add, hdiv]

private theorem totalCopies_closed (n : Nat) (hn : 6 ≤ n) :
    totalCopies n = (30 * n + 120) * ((n / 2) * (n / 2 + 1) / 2 - 1) := by
  unfold totalCopies candWidthsHalf
  have hfn : (sweepKR n) = (fun w' => (30 * n + 120) * w') := by
    funext w'; unfold sweepKR ampR; grind
  rw [hfn, sum_range'_2_mul]
  have h1 : n / 2 - 1 + 1 = n / 2 := by omega
  have h2 : n / 2 - 1 + 2 = n / 2 + 1 := by omega
  rw [h1, h2]

/-! ### 5b. `ffWireMap` decomposition lemmas for `ffFullGates` -/

private theorem touch_of_shiftUp {n : Nat} {L0 : List AG}
    (h : Touch (· < ffTotalWires n) (L0.map (shiftUpAG n))) :
    Touch (fun i => i + n < ffTotalWires n) L0 := by
  intro g hg
  have h1 := h (shiftUpAG n g) (List.mem_map_of_mem hg)
  cases g <;> simpa [shiftUpAG, AG.all] using h1

private theorem ffPrefixAG_mapped (n : Nat) :
    (compile (ffTotalWires n) (ffPrefixAG n)).map (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      compile (n + (ffTotalWires n - n))
        (parsePairMappedG (ffTotalWires n - n) n 0 (n + 5) (2 * n + 10) (ffSubWork n - n)) ++
      compile (n + (ffTotalWires n - n)) (copyG 0 (2 * n + 11) (n + 5)) ++
      compile (n + (ffTotalWires n - n)) [AG.x (ffOhBase n - n)] := by
  have ht := ffPrefixAG_touch n
  unfold ffPrefixAG at ht ⊢
  have ht1 : Touch (· < ffTotalWires n) (parsePairG n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n)) :=
    fun g hg => ht g (List.mem_append_left _ (List.mem_append_left _ hg))
  have ht2 : Touch (· < ffTotalWires n) (copyG (ffNb n) (ffNodesBase n) (ffW n + 1)) :=
    fun g hg => ht g (List.mem_append_left _ (List.mem_append_right _ hg))
  have ht3 : Touch (· < ffTotalWires n) [AG.x (ffOhBase n)] :=
    fun g hg => ht g (List.mem_append_right _ hg)
  simp only [compile_append, List.map_append]
  have h1 : (compile (ffTotalWires n) (parsePairG n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n))).map
      (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      compile (n + (ffTotalWires n - n))
        (parsePairMappedG (ffTotalWires n - n) n 0 (n + 5) (2 * n + 10) (ffSubWork n - n)) := by
    rw [compile_mapAG_ffWireMap n _ ht1,
        mapAG_parsePairG n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n)
          (by unfold ffNb; omega)
          (by unfold ffKb ffNb; omega)
          (by unfold ffValid ffKb ffNb; omega)
          (by unfold ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega),
        ffNb_sub, ffKb_sub, ffValid_sub]
  have h2eq : (copyG 0 (2 * n + 11) (n + 5)).map (shiftUpAG n) =
      copyG (ffNb n) (ffNodesBase n) (ffW n + 1) := by
    rw [shiftUpAG_copyG]
    have hnb : 0 + n = ffNb n := by unfold ffNb; omega
    have hnd : 2 * n + 11 + n = ffNodesBase n := by unfold ffNodesBase ffValid ffKb ffNb ffW; omega
    rw [hnb, hnd]
  have h2 : (compile (ffTotalWires n) (copyG (ffNb n) (ffNodesBase n) (ffW n + 1))).map
      (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      compile (n + (ffTotalWires n - n)) (copyG 0 (2 * n + 11) (n + 5)) := by
    rw [← h2eq] at ht2 ⊢
    exact compile_shiftUp_mapQGate_ffWireMap n _ (touch_of_shiftUp ht2)
  have h3eq : ([AG.x (ffOhBase n - n)]).map (shiftUpAG n) = [AG.x (ffOhBase n)] := by
    have hge : n ≤ ffOhBase n := by unfold ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    simp [shiftUpAG, Nat.sub_add_cancel hge]
  have h3 : (compile (ffTotalWires n) [AG.x (ffOhBase n)]).map
      (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      compile (n + (ffTotalWires n - n)) [AG.x (ffOhBase n - n)] := by
    rw [← h3eq] at ht3 ⊢
    exact compile_shiftUp_mapQGate_ffWireMap n _ (touch_of_shiftUp ht3)
  rw [h1, h2, h3]

private theorem ffRoundPreAG_mapped (n s : Nat) (hs : s < ffR n) :
    (compile (ffTotalWires n) (ffRoundPreAG n s)).map (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      compile (n + (ffTotalWires n - n))
        (loadRoundOracleG (ffNode n s - n) (ffQBlock n s - n) n) := by
  have ht := ffRoundPreAG_touch_lt n s hs
  have heq : (loadRoundOracleG (ffNode n s - n) (ffQBlock n s - n) n).map (shiftUpAG n) =
      ffRoundPreAG n s := by
    unfold ffRoundPreAG
    rw [shiftUpAG_loadRoundOracleG]
    have h1 : n ≤ ffNode n s := by unfold ffNode ffNodesBase ffValid ffKb ffNb; omega
    have h2 : n ≤ ffQBlock n s := by
      unfold ffQBlock ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
  rw [← heq] at ht ⊢
  exact compile_shiftUp_mapQGate_ffWireMap n _ (touch_of_shiftUp ht)

private theorem ffRoundPostAG_mapped (n s : Nat) (hs : s < ffR n) :
    (compile (ffTotalWires n) (ffRoundPostAG n s)).map (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      compile (n + (ffTotalWires n - n))
        (extractDivisorG (ffNode n s - n) (ffQBlock n s - n) (ffDReg n s - n) (ffRf n s - n) n (ffExtWork n - n)) ++
      compile (n + (ffTotalWires n - n))
        (bfsStepDivG (ffNodesBase n - n) (ffDReg n s - n) (ffQTmp n - n) (ffZBit n - n) (ffFireBit n - n)
          (ffDoSplit n s - n) (ffOh n s - n) (ffOh n (s + 1) - n) (ffSubWork n - n) (ffW n) s) := by
  have ht := ffRoundPostAG_touch_lt n s hs
  unfold ffRoundPostAG at ht ⊢
  have ht1 : Touch (· < ffTotalWires n)
      (extractDivisorG (ffNode n s) (ffQBlock n s) (ffDReg n s) (ffRf n s) n (ffExtWork n)) :=
    fun g hg => ht g (List.mem_append_left _ hg)
  have ht2 : Touch (· < ffTotalWires n)
      (bfsStepDivG (ffNodesBase n) (ffDReg n s) (ffQTmp n) (ffZBit n) (ffFireBit n)
        (ffDoSplit n s) (ffOh n s) (ffOh n (s + 1)) (ffSubWork n) (ffW n) s) :=
    fun g hg => ht g (List.mem_append_right _ hg)
  simp only [compile_append, List.map_append]
  have h1eq : (extractDivisorG (ffNode n s - n) (ffQBlock n s - n) (ffDReg n s - n) (ffRf n s - n) n (ffExtWork n - n)).map (shiftUpAG n) =
      extractDivisorG (ffNode n s) (ffQBlock n s) (ffDReg n s) (ffRf n s) n (ffExtWork n) := by
    rw [shiftUpAG_extractDivisorG]
    have h1 : n ≤ ffNode n s := by unfold ffNode ffNodesBase ffValid ffKb ffNb; omega
    have h2 : n ≤ ffQBlock n s := by unfold ffQBlock ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    have h3 : n ≤ ffDReg n s := by unfold ffDReg ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    have h4 : n ≤ ffRf n s := by unfold ffRf ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    have h5 : n ≤ ffExtWork n := by unfold ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2, Nat.sub_add_cancel h3, Nat.sub_add_cancel h4, Nat.sub_add_cancel h5]
  have h2eq : (bfsStepDivG (ffNodesBase n - n) (ffDReg n s - n) (ffQTmp n - n) (ffZBit n - n) (ffFireBit n - n)
      (ffDoSplit n s - n) (ffOh n s - n) (ffOh n (s + 1) - n) (ffSubWork n - n) (ffW n) s).map (shiftUpAG n) =
      bfsStepDivG (ffNodesBase n) (ffDReg n s) (ffQTmp n) (ffZBit n) (ffFireBit n)
        (ffDoSplit n s) (ffOh n s) (ffOh n (s + 1)) (ffSubWork n) (ffW n) s := by
    rw [shiftUpAG_bfsStepDivG]
    have h1 : n ≤ ffNodesBase n := by unfold ffNodesBase ffValid ffKb ffNb; omega
    have h2 : n ≤ ffDReg n s := by unfold ffDReg ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    have h3 : n ≤ ffQTmp n := by unfold ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    have h4 : n ≤ ffZBit n := by unfold ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    have h5 : n ≤ ffFireBit n := by unfold ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    have h6 : n ≤ ffDoSplit n s := by unfold ffDoSplit ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    have h7 : n ≤ ffOh n s := by unfold ffOh ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    have h8 : n ≤ ffOh n (s + 1) := by unfold ffOh ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    have h9 : n ≤ ffSubWork n := by unfold ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2, Nat.sub_add_cancel h3, Nat.sub_add_cancel h4,
        Nat.sub_add_cancel h5, Nat.sub_add_cancel h6, Nat.sub_add_cancel h7, Nat.sub_add_cancel h8,
        Nat.sub_add_cancel h9]
  rw [← h1eq] at ht1 ⊢
  rw [← h2eq] at ht2 ⊢
  rw [compile_shiftUp_mapQGate_ffWireMap n _ (touch_of_shiftUp ht1),
      compile_shiftUp_mapQGate_ffWireMap n _ (touch_of_shiftUp ht2)]

private theorem ffFinalAG_mapped (n : Nat) :
    (compile (ffTotalWires n) (ffFinalAG n)).map (mapQGate (ffWireMap n) (ffWireMap_inj n)) =
      compile (n + (ffTotalWires n - n))
        (finalCheckG 0 (ffKb n - n) (ffValid n - n) (ffNodesBase n - n) (ffAccBase n - n)
          (ffFinalZero n - n) (ffOutWire n - n) (ffSubWork n - n) (ffW n)) := by
  have ht := ffFinalAG_touch_lt n
  have heq : (finalCheckG 0 (ffKb n - n) (ffValid n - n) (ffNodesBase n - n) (ffAccBase n - n)
      (ffFinalZero n - n) (ffOutWire n - n) (ffSubWork n - n) (ffW n)).map (shiftUpAG n) =
      ffFinalAG n := by
    unfold ffFinalAG
    rw [shiftUpAG_finalCheckG]
    have h0 : 0 + n = ffNb n := by unfold ffNb; omega
    have h1 : n ≤ ffKb n := by unfold ffKb ffNb; omega
    have h2 : n ≤ ffValid n := by unfold ffValid ffKb ffNb; omega
    have h3 : n ≤ ffNodesBase n := by unfold ffNodesBase ffValid ffKb ffNb; omega
    have h4 : n ≤ ffAccBase n := by unfold ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    have h5 : n ≤ ffFinalZero n := by unfold ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    have h6 : n ≤ ffOutWire n := by unfold ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    have h7 : n ≤ ffSubWork n := by unfold ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb; omega
    rw [h0, Nat.sub_add_cancel h1, Nat.sub_add_cancel h2, Nat.sub_add_cancel h3, Nat.sub_add_cancel h4,
        Nat.sub_add_cancel h5, Nat.sub_add_cancel h6, Nat.sub_add_cancel h7]
  rw [← heq] at ht ⊢
  exact compile_shiftUp_mapQGate_ffWireMap n _ (touch_of_shiftUp ht)

/-! ### 5c. `Stmt 103` helpers, outer parameter computation, header, and prefix -/

private abbrev ZeroLt103 (k : Nat) (ρ : Regs 103) : Prop :=
  ∀ i : Fin 104, i.val < k → ρ i = 0

private theorem setR104_ne {ρ : Regs 103} {r i : Fin 104} {v : Nat} (h : i.val ≠ r.val) :
    setR ρ r v i = ρ i := by unfold setR; simp [Fin.ext_iff, h]

/-- Add `a * b + c` to `r` using zero scratch `t0, t1`, preserving all other registers. -/
private def addConstFast103 (r t0 t1 : Fin 104) (a b c : Nat) : Stmt 103 :=
  .seq (addIncs t0 a)
  (.seq (addCopies t0 r t1 b)
  (.seq (zeroReg t0)
        (addIncs r c)))

private theorem addConstFast103_spec {w : List OutSym} (r t0 t1 : Fin 104)
    (hrt0 : r ≠ t0) (hrt1 : r ≠ t1) (ht01 : t0 ≠ t1) (a b c : Nat)
    (ρ : Regs 103) (pos : Nat) (ht0 : ρ t0 = 0) (ht1 : ρ t1 = 0) :
    Runs w (addConstFast103 r t0 t1 a b c) ρ pos (setR ρ r (ρ r + (a * b + c))) pos
      (b * (16 * a + 10) + 10 * a + 2 * c + 10) [] := by
  have s1 := addIncs_spec (w := w) t0 a ρ pos
  set ρ1 := setR ρ t0 (ρ t0 + a)
  have h1_t0 : ρ1 t0 = a := by dsimp [ρ1]; rw [setR_same, ht0]; omega
  have h1_t1 : ρ1 t1 = 0 := by dsimp [ρ1]; rw [setR_other _ _ ht01.symm, ht1]
  have s2 := addCopies_spec (w := w) t0 r t1 hrt0.symm ht01 hrt1 b ρ1 pos h1_t1
  rw [h1_t0] at s2
  set ρ2 := setR ρ1 r (ρ1 r + b * a)
  have h2_t0 : ρ2 t0 = a := by dsimp [ρ2]; rw [setR_other _ _ hrt0.symm, h1_t0]
  have s3 := zeroReg_spec (w := w) t0 a ρ2 pos h2_t0
  set ρ3 := setR ρ2 t0 0
  have s4 := addIncs_spec (w := w) r c ρ3 pos
  have hEq : setR ρ3 r (ρ3 r + c) = setR ρ r (ρ r + (a * b + c)) := by
    funext i
    by_cases hr : i = r
    · subst hr; rw [setR_same, setR_same]; dsimp [ρ3, ρ2, ρ1]
      rw [setR_other _ _ hrt0, setR_same, setR_other _ _ hrt0]; grind
    · rw [setR_other _ _ hr, setR_other _ _ hr]
      by_cases h0 : i = t0
      · subst h0; dsimp [ρ3]; rw [setR_same, ht0]
      · dsimp [ρ3, ρ2, ρ1]; rw [setR_other _ _ h0, setR_other _ _ hr, setR_other _ _ h0]
  rw [hEq] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append] at hseq
  exact runs_mono (by omega) hseq

/-- Add `(a * ρ rN + b) * ρ rN + c` to `rDst` using zero scratch `t0, t1, t2`. -/
private def addQuad103 (rN rDst t0 t1 t2 : Fin 104) (a b c : Nat) : Stmt 103 :=
  .seq (addLin rN t0 t2 a b)
  (.seq (addCopies rN t1 t2 1)
  (.seq (addMulLoop t1 t0 rDst t2 1)
  (.seq (zeroReg t0)
        (addIncs rDst c))))

private theorem addQuad103_spec {w : List OutSym} (rN rDst t0 t1 t2 : Fin 104)
    (hND : rN ≠ rDst) (hN0 : rN ≠ t0) (hN1 : rN ≠ t1) (hN2 : rN ≠ t2)
    (hD0 : rDst ≠ t0) (hD1 : rDst ≠ t1) (hD2 : rDst ≠ t2)
    (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h12 : t1 ≠ t2)
    (a b c n : Nat) (ρ : Regs 103) (pos : Nat)
    (hN : ρ rN = n) (ht0 : ρ t0 = 0) (ht1 : ρ t1 = 0) (ht2 : ρ t2 = 0) :
    Runs w (addQuad103 rN rDst t0 t1 t2 a b c) ρ pos
      (setR ρ rDst (ρ rDst + ((a * n + b) * n + c))) pos
      (a * (16 * n + 10) + 2 * b + 16 * n + n * (16 * (a * n + b) + 20) + 6 * (a * n + b) + 2 * c + 30) [] := by
  have s1 := addLin_spec (w := w) rN t0 t2 hN0 hN2 h02 a b ρ pos ht2
  rw [hN] at s1
  set ρ1 := setR ρ t0 (ρ t0 + a * n + b)
  have h1_N : ρ1 rN = n := by dsimp [ρ1]; rw [setR_other _ _ hN0, hN]
  have h1_0 : ρ1 t0 = a * n + b := by dsimp [ρ1]; rw [setR_same, ht0]; omega
  have h1_1 : ρ1 t1 = 0 := by dsimp [ρ1]; rw [setR_other _ _ h01.symm, ht1]
  have h1_2 : ρ1 t2 = 0 := by dsimp [ρ1]; rw [setR_other _ _ h02.symm, ht2]
  have s2 := addCopies_spec (w := w) rN t1 t2 hN1 hN2 h12 1 ρ1 pos h1_2
  rw [h1_N] at s2
  set ρ2 := setR ρ1 t1 (ρ1 t1 + 1 * n)
  have h2_0 : ρ2 t0 = a * n + b := by dsimp [ρ2]; rw [setR_other _ _ h01, h1_0]
  have h2_1 : ρ2 t1 = n := by dsimp [ρ2]; rw [setR_same, h1_1]; omega
  have h2_2 : ρ2 t2 = 0 := by dsimp [ρ2]; rw [setR_other _ _ h12.symm, h1_2]
  have s3 := addMulLoop_spec (w := w) t1 t0 rDst t2 h01.symm hD1.symm h12 hD0.symm h02 hD2 1 n ρ2 pos h2_1 h2_2
  rw [h2_0] at s3
  set ρ3 := setR (setR ρ2 t1 0) rDst (ρ2 rDst + 1 * n * (a * n + b))
  have h3_0 : ρ3 t0 = a * n + b := by dsimp [ρ3]; rw [setR_other _ _ hD0.symm, setR_other _ _ h01, h2_0]
  have s4 := zeroReg_spec (w := w) t0 (a * n + b) ρ3 pos h3_0
  set ρ4 := setR ρ3 t0 0
  have s5 := addIncs_spec (w := w) rDst c ρ4 pos
  have hEq : setR ρ4 rDst (ρ4 rDst + c) = setR ρ rDst (ρ rDst + ((a * n + b) * n + c)) := by
    funext i
    by_cases hD : i = rDst
    · subst hD; rw [setR_same, setR_same]; dsimp [ρ4, ρ3, ρ2, ρ1]
      rw [setR_other _ _ hD0, setR_same, setR_other _ _ hD1, setR_other _ _ hD0]; grind
    · rw [setR_other _ _ hD, setR_other _ _ hD]
      by_cases h0 : i = t0
      · subst h0; dsimp [ρ4]; rw [setR_same, ht0]
      · dsimp [ρ4, ρ3]; rw [setR_other _ _ h0, setR_other _ _ hD]
        by_cases h1 : i = t1
        · subst h1; rw [setR_same, ht1]
        · dsimp [ρ2, ρ1]; rw [setR_other _ _ h1, setR_other _ _ h1, setR_other _ _ h0]
  rw [hEq] at s5
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append] at hseq
  exact runs_mono (by simp only [Nat.one_mul, Nat.add_assoc]; rw [show 10 + 10 = 20 from rfl]; omega) hseq

/-- Add `extractWorkSize n = ((134 * n + 26689) * n + 72611) * n + 56674` to `rDst`
    using `ρ 96 = n` and zero scratch `0, 1, 2, 3`. -/
private def addExtractWork103 (rDst : Fin 104) : Stmt 103 :=
  .seq (addCopies 96 0 3 134)
  (.seq (addConstFast103 0 1 3 133 200 89)
  (.seq (addCopies 96 2 3 1)
  (.seq (addMulLoop 2 0 1 3 1)
  (.seq (zeroReg 0)
  (.seq (addConstFast103 1 0 3 363 200 11)
  (.seq (addCopies 96 2 3 1)
  (.seq (addMulLoop 2 1 rDst 3 1)
  (.seq (zeroReg 1)
        (addConstFast103 rDst 0 3 283 200 74)))))))))

private theorem addExtractWork103_spec {w : List OutSym} (rDst : Fin 104)
    (hD : 4 ≤ rDst.val) (hDN : rDst.val ≠ 96) (n : Nat) (ρ : Regs 103) (pos : Nat)
    (hz : ZeroLt103 4 ρ) (hN : ρ 96 = n) :
    Runs w (addExtractWork103 rDst) ρ pos (setR ρ rDst (ρ rDst + extractWorkSize n)) pos
      (15000000 * (n + 1) ^ 3 + 5000000) [] := by
  have hD0 : rDst ≠ 0 := fun h => by subst h; omega
  have hD1 : rDst ≠ 1 := fun h => by subst h; omega
  have hD2 : rDst ≠ 2 := fun h => by subst h; omega
  have hD3 : rDst ≠ 3 := fun h => by subst h; omega
  have s1 := addCopies_spec (w := w) 96 0 3 (by decide) (by decide) (by decide) 134 ρ pos (hz 3 (by decide))
  rw [hN] at s1
  set ρ1 := setR ρ 0 (ρ 0 + 134 * n)
  have h1_0 : ρ1 0 = 134 * n := by dsimp [ρ1]; rw [setR_same, hz 0 (by decide), Nat.zero_add]
  have h1_1 : ρ1 1 = 0 := by dsimp [ρ1]; rw [setR104_ne (by decide), hz 1 (by decide)]
  have h1_2 : ρ1 2 = 0 := by dsimp [ρ1]; rw [setR104_ne (by decide), hz 2 (by decide)]
  have h1_3 : ρ1 3 = 0 := by dsimp [ρ1]; rw [setR104_ne (by decide), hz 3 (by decide)]
  have h1_96 : ρ1 96 = n := by dsimp [ρ1]; rw [setR104_ne (by decide), hN]
  have s2 := addConstFast103_spec (w := w) 0 1 3 (by decide) (by decide) (by decide) 133 200 89 ρ1 pos h1_1 h1_3
  set ρ2 := setR ρ1 0 (ρ1 0 + (133 * 200 + 89))
  have h2_0 : ρ2 0 = 134 * n + 26689 := by dsimp [ρ2]; rw [setR_same, h1_0]
  have h2_2 : ρ2 2 = 0 := by dsimp [ρ2]; rw [setR104_ne (by decide), h1_2]
  have h2_3 : ρ2 3 = 0 := by dsimp [ρ2]; rw [setR104_ne (by decide), h1_3]
  have h2_96 : ρ2 96 = n := by dsimp [ρ2]; rw [setR104_ne (by decide), h1_96]
  have s3 := addCopies_spec (w := w) 96 2 3 (by decide) (by decide) (by decide) 1 ρ2 pos h2_3
  rw [h2_96] at s3
  set ρ3 := setR ρ2 2 (ρ2 2 + 1 * n)
  have h3_0 : ρ3 0 = 134 * n + 26689 := by dsimp [ρ3]; rw [setR104_ne (by decide), h2_0]
  have h3_2 : ρ3 2 = n := by dsimp [ρ3]; rw [setR_same, h2_2]; omega
  have h3_3 : ρ3 3 = 0 := by dsimp [ρ3]; rw [setR104_ne (by decide), h2_3]
  have s4 := addMulLoop_spec (w := w) 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 n ρ3 pos h3_2 h3_3
  rw [h3_0] at s4
  set ρ4 := setR (setR ρ3 2 0) 1 (ρ3 1 + 1 * n * (134 * n + 26689))
  have h4_0 : ρ4 0 = 134 * n + 26689 := by dsimp [ρ4]; rw [setR104_ne (by decide), setR104_ne (by decide), h3_0]
  have h4_1 : ρ4 1 = (134 * n + 26689) * n := by
    dsimp [ρ4]; rw [setR_same]; dsimp [ρ3, ρ2]; rw [setR104_ne (by decide), setR104_ne (by decide), h1_1]; grind
  have h4_3 : ρ4 3 = 0 := by dsimp [ρ4]; rw [setR104_ne (by decide), setR104_ne (by decide), h3_3]
  have s5 := zeroReg_spec (w := w) 0 (134 * n + 26689) ρ4 pos h4_0
  set ρ5 := setR ρ4 0 0
  have h5_0 : ρ5 0 = 0 := by dsimp [ρ5]; rw [setR_same]
  have h5_3 : ρ5 3 = 0 := by dsimp [ρ5]; rw [setR104_ne (by decide), h4_3]
  have s6 := addConstFast103_spec (w := w) 1 0 3 (by decide) (by decide) (by decide) 363 200 11 ρ5 pos h5_0 h5_3
  set ρ6 := setR ρ5 1 (ρ5 1 + (363 * 200 + 11))
  have h6_1 : ρ6 1 = (134 * n + 26689) * n + 72611 := by
    dsimp [ρ6]; rw [setR_same]; dsimp [ρ5]; rw [setR104_ne (by decide), h4_1]
  have h6_2 : ρ6 2 = 0 := by dsimp [ρ6, ρ5, ρ4]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h6_3 : ρ6 3 = 0 := by dsimp [ρ6]; rw [setR104_ne (by decide), h5_3]
  have h6_96 : ρ6 96 = n := by
    dsimp [ρ6, ρ5, ρ4, ρ3]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h2_96]
  have s7 := addCopies_spec (w := w) 96 2 3 (by decide) (by decide) (by decide) 1 ρ6 pos h6_3
  rw [h6_96] at s7
  set ρ7 := setR ρ6 2 (ρ6 2 + 1 * n)
  have h7_1 : ρ7 1 = (134 * n + 26689) * n + 72611 := by dsimp [ρ7]; rw [setR104_ne (by decide), h6_1]
  have h7_2 : ρ7 2 = n := by dsimp [ρ7]; rw [setR_same, h6_2]; omega
  have h7_3 : ρ7 3 = 0 := by dsimp [ρ7]; rw [setR104_ne (by decide), h6_3]
  have s8 := addMulLoop_spec (w := w) 2 1 rDst 3 (by decide) hD2.symm (by decide) hD1.symm (by decide) hD3 1 n ρ7 pos h7_2 h7_3
  rw [h7_1] at s8
  set ρ8 := setR (setR ρ7 2 0) rDst (ρ7 rDst + 1 * n * ((134 * n + 26689) * n + 72611))
  have h8_1 : ρ8 1 = (134 * n + 26689) * n + 72611 := by dsimp [ρ8]; rw [setR_other _ _ hD1.symm, setR104_ne (by decide), h7_1]
  have s9 := zeroReg_spec (w := w) 1 ((134 * n + 26689) * n + 72611) ρ8 pos h8_1
  set ρ9 := setR ρ8 1 0
  have h9_0 : ρ9 0 = 0 := by
    dsimp [ρ9, ρ8, ρ7, ρ6]; rw [setR104_ne (by decide), setR_other _ _ hD0.symm, setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h5_0]
  have h9_3 : ρ9 3 = 0 := by dsimp [ρ9, ρ8]; rw [setR104_ne (by decide), setR_other _ _ hD3.symm, setR104_ne (by decide), h7_3]
  have s10 := addConstFast103_spec (w := w) rDst 0 3 hD0 hD3 (by decide) 283 200 74 ρ9 pos h9_0 h9_3
  have hEq : setR ρ9 rDst (ρ9 rDst + (283 * 200 + 74)) = setR ρ rDst (ρ rDst + extractWorkSize n) := by
    rw [extractWorkSize_closed]
    funext i
    by_cases hiD : i = rDst
    · rw [hiD, setR_same, setR_same]
      have h7D : ρ7 rDst = ρ rDst := by
        dsimp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
        rw [setR_other _ _ hD2, setR_other _ _ hD1, setR_other _ _ hD0, setR_other _ _ hD1,
            setR_other _ _ hD2, setR_other _ _ hD2, setR_other _ _ hD0, setR_other _ _ hD0]
      dsimp [ρ9, ρ8]; rw [setR_other _ _ hD1, setR_same, h7D]; grind
    · rw [setR_other _ _ hiD, setR_other _ _ hiD]
      by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this; dsimp [ρ9]; rw [setR_same, hz 1 (by decide)]
      · dsimp [ρ9, ρ8]; rw [setR104_ne hi1, setR_other _ _ hiD]
        by_cases hi2 : i.val = 2
        · have : i = 2 := Fin.ext hi2; subst this; rw [setR_same, hz 2 (by decide)]
        · dsimp [ρ7, ρ6, ρ5]; rw [setR104_ne hi2, setR104_ne hi2, setR104_ne hi1]
          by_cases hi0 : i.val = 0
          · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same, hz 0 (by decide)]
          · dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne hi0, setR104_ne hi1, setR104_ne hi2, setR104_ne hi2, setR104_ne hi0, setR104_ne hi0]
  rw [hEq] at s10
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have hP3 : (n + 1) ^ 3 = (n + 1) * (n + 1) * (n + 1) := by rw [Nat.pow_succ, Nat.pow_two]
  rw [hP3]; grind

/-- Compute `totalCopies n` into `r97` from `ρ 96 = n` (for `6 ≤ n`), using zero scratch `0..6`. -/
private def computeTotalCopies103 : Stmt 103 :=
  .seq (addCopies 96 0 4 1)
  (.seq (div2Consume 0 1)
  (.seq (addLin 1 2 4 1 1)
  (.seq (addMulLoop 1 2 3 4 1)
  (.seq (zeroReg 2)
  (.seq (div2Consume 3 5)
  (.seq (.dec 5)
  (.seq (addLin 96 6 4 30 120)
  (.seq (addMulLoop 5 6 97 4 1)
        (zeroReg 6)))))))))

private theorem computeTotalCopies103_spec {w : List OutSym} (n : Nat) (hn : 6 ≤ n)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 7 ρ) (h96 : ρ 96 = n) (h97 : ρ 97 = 0) :
    Runs w computeTotalCopies103 ρ pos (setR ρ 97 (totalCopies n)) pos
      (3000 * (n + 1) ^ 3 + 10000) [] := by
  have s1 := addCopies_spec (w := w) 96 0 4 (by decide) (by decide) (by decide) 1 ρ pos (hz 4 (by decide))
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ 96)
  have h1_0 : ρ1 0 = n := by dsimp [ρ1]; rw [setR_same, hz 0 (by decide), h96]; omega
  have s2 := div2Consume_spec (w := w) 0 1 (by decide) n ρ1 pos h1_0
  set ρ2 := setR (setR ρ1 0 0) 1 (ρ1 1 + n / 2)
  have h2_1 : ρ2 1 = n / 2 := by dsimp [ρ2]; rw [setR_same]; dsimp [ρ1]; rw [setR104_ne (by decide), hz 1 (by decide)]; omega
  have h2_2 : ρ2 2 = 0 := by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 2 (by decide)]
  have h2_3 : ρ2 3 = 0 := by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 3 (by decide)]
  have h2_4 : ρ2 4 = 0 := by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 4 (by decide)]
  have s3 := addLin_spec (w := w) 1 2 4 (by decide) (by decide) (by decide) 1 1 ρ2 pos h2_4
  set ρ3 := setR ρ2 2 (ρ2 2 + 1 * ρ2 1 + 1)
  have h3_1 : ρ3 1 = n / 2 := by dsimp [ρ3]; rw [setR104_ne (by decide), h2_1]
  have h3_2 : ρ3 2 = n / 2 + 1 := by dsimp [ρ3]; rw [setR_same, h2_2, h2_1]; omega
  have h3_3 : ρ3 3 = 0 := by dsimp [ρ3]; rw [setR104_ne (by decide), h2_3]
  have h3_4 : ρ3 4 = 0 := by dsimp [ρ3]; rw [setR104_ne (by decide), h2_4]
  have s4 := addMulLoop_spec (w := w) 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 (n / 2) ρ3 pos h3_1 h3_4
  set ρ4 := setR (setR ρ3 1 0) 3 (ρ3 3 + 1 * (n / 2) * ρ3 2)
  have h4_2 : ρ4 2 = n / 2 + 1 := by dsimp [ρ4]; rw [setR104_ne (by decide), setR104_ne (by decide), h3_2]
  have h4_3 : ρ4 3 = (n / 2) * (n / 2 + 1) := by dsimp [ρ4]; rw [setR_same, h3_3, h3_2]; grind
  have s5 := zeroReg_spec (w := w) 2 (n / 2 + 1) ρ4 pos h4_2
  set ρ5 := setR ρ4 2 0
  have h5_3 : ρ5 3 = (n / 2) * (n / 2 + 1) := by dsimp [ρ5]; rw [setR104_ne (by decide), h4_3]
  have s6 := div2Consume_spec (w := w) 3 5 (by decide) ((n / 2) * (n / 2 + 1)) ρ5 pos h5_3
  set ρ6 := setR (setR ρ5 3 0) 5 (ρ5 5 + (n / 2) * (n / 2 + 1) / 2)
  have h5_5 : ρ5 5 = 0 := by
    dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 5 (by decide)]
  have h6_5 : ρ6 5 = (n / 2) * (n / 2 + 1) / 2 := by dsimp [ρ6]; rw [setR_same, h5_5]; omega
  have s7 := runs_dec (w := w) 5 ρ6 pos
  set ρ7 := setR ρ6 5 (ρ6 5 - 1)
  have h7_4 : ρ7 4 = 0 := by
    dsimp [ρ7, ρ6, ρ5, ρ4]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h3_4]
  have h7_5 : ρ7 5 = (n / 2) * (n / 2 + 1) / 2 - 1 := by dsimp [ρ7]; rw [setR_same, h6_5]
  have h7_6 : ρ7 6 = 0 := by
    dsimp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 6 (by decide)]
  have h7_96 : ρ7 96 = n := by
    dsimp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h96]
  have s8 := addLin_spec (w := w) 96 6 4 (by decide) (by decide) (by decide) 30 120 ρ7 pos h7_4
  set ρ8 := setR ρ7 6 (ρ7 6 + 30 * ρ7 96 + 120)
  have h8_4 : ρ8 4 = 0 := by dsimp [ρ8]; rw [setR104_ne (by decide), h7_4]
  have h8_5 : ρ8 5 = (n / 2) * (n / 2 + 1) / 2 - 1 := by dsimp [ρ8]; rw [setR104_ne (by decide), h7_5]
  have h8_6 : ρ8 6 = 30 * n + 120 := by dsimp [ρ8]; rw [setR_same, h7_6, h7_96]; omega
  have s9 := addMulLoop_spec (w := w) 5 6 97 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 ((n / 2) * (n / 2 + 1) / 2 - 1) ρ8 pos h8_5 h8_4
  set ρ9 := setR (setR ρ8 5 0) 97 (ρ8 97 + 1 * ((n / 2) * (n / 2 + 1) / 2 - 1) * ρ8 6)
  have h9_6 : ρ9 6 = 30 * n + 120 := by dsimp [ρ9]; rw [setR104_ne (by decide), setR104_ne (by decide), h8_6]
  have s10 := zeroReg_spec (w := w) 6 (30 * n + 120) ρ9 pos h9_6
  have hEq : setR ρ9 6 0 = setR ρ 97 (totalCopies n) := by
    rw [totalCopies_closed n hn]
    funext i
    by_cases hi97 : i.val = 97
    · have : i = 97 := Fin.ext hi97; subst this
      rw [setR104_ne (by decide), setR_same]; dsimp [ρ9]; rw [setR_same, h8_6]
      have h8_97 : ρ8 97 = 0 := by
        dsimp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
        rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide),
            setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide),
            setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h97]
      rw [h8_97]; grind
    · rw [setR104_ne (r := 97) hi97]
      by_cases hi6 : i.val = 6
      · have : i = 6 := Fin.ext hi6; subst this; rw [setR_same, hz 6 (by decide)]
      · rw [setR104_ne (r := 6) hi6]; dsimp [ρ9]; rw [setR104_ne (r := 97) hi97]
        by_cases hi5 : i.val = 5
        · have : i = 5 := Fin.ext hi5; subst this; rw [setR_same, hz 5 (by decide)]
        · rw [setR104_ne hi5]; dsimp [ρ8, ρ7, ρ6]; rw [setR104_ne hi6, setR104_ne hi5, setR104_ne hi5]
          by_cases hi3 : i.val = 3
          · have : i = 3 := Fin.ext hi3; subst this; rw [setR_same, hz 3 (by decide)]
          · rw [setR104_ne hi3]; dsimp [ρ5]
            by_cases hi2 : i.val = 2
            · have : i = 2 := Fin.ext hi2; subst this; rw [setR_same, hz 2 (by decide)]
            · rw [setR104_ne hi2]; dsimp [ρ4]; rw [setR104_ne hi3]
              by_cases hi1 : i.val = 1
              · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, hz 1 (by decide)]
              · rw [setR104_ne hi1]; dsimp [ρ3, ρ2]; rw [setR104_ne hi2, setR104_ne hi1]
                by_cases hi0 : i.val = 0
                · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same, hz 0 (by decide)]
                · dsimp [ρ1]; rw [setR104_ne hi0, setR104_ne hi0]
  rw [hEq] at s10
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  simp only [List.nil_append] at hseq
  rw [h96, h2_1, h3_2, h7_96, h8_6] at hseq
  refine runs_mono ?_ hseq
  have hle1 : (n / 2) * (n / 2 + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hle2 : ((n / 2) * (n / 2 + 1) / 2 - 1) ≤ (n + 1) * (n + 1) := by omega
  have hP3 : (n + 1) ^ 3 = (n + 1) * (n + 1) * (n + 1) := by rw [Nat.pow_succ, Nat.pow_two]
  have hmul1 : (n / 2) * (1 * (16 * (n / 2 + 1) + 10) + 10) ≤ (n + 1) * (16 * (n + 1) + 20) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul2 : ((n / 2) * (n / 2 + 1) / 2 - 1) * (1 * (16 * (30 * n + 120) + 10) + 10) ≤
      (n + 1) * (n + 1) * (480 * (n + 1) + 1940) :=
    Nat.mul_le_mul hle2 (by omega)
  rw [hP3]; grind


/-- Compute `roundOracleWires n` into `r98` and `totalCopies n` into `r97`. -/
private def computeOuterParamsA103 : Stmt 103 :=
  .seq (addCopies 96 63 1 1)
  (.seq (liftStmtRS (by decide : 65 ≤ 103) computeRoundOracleWires65)
  (.seq (moveRegFF 53 98)
  (.seq (zeroReg 63)
        computeTotalCopies103)))

private theorem computeOuterParamsA103_spec {w : List OutSym} (n : Nat) (hn : 6 ≤ n)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 96 ρ) (h96 : ρ 96 = n)
    (h97 : ρ 97 = 0) (h98 : ρ 98 = 0) :
    Runs w computeOuterParamsA103 ρ pos
      (setR (setR ρ 98 (roundOracleWires n)) 97 (totalCopies n)) pos
      ((n / 2) * computeSweepWiresStepCost n (n / 2 + 2) (ffTotalWires n) +
        8 * roundOracleWires n + 3000 * (n + 1) ^ 3 + 1200030 * n + 1810020) [] := by
  have hrom : roundOracleWires n ≤ ffTotalWires n := by
    have h1 := ffQBlock_le n 0 (by unfold ffR; omega)
    omega
  have s1 := addCopies_spec (w := w) 96 63 1 (by decide) (by decide) (by decide) 1 ρ pos (hz 1 (by decide))
  rw [h96] at s1
  set ρ1 := setR ρ 63 (ρ 63 + 1 * n)
  have h1_63 : ρ1 63 = n := by dsimp [ρ1]; rw [setR_same, hz 63 (by decide)]; omega
  have s2_lo := computeRoundOracleWires65_spec (m := ffTotalWires n) (w := w) n
    (fun i => ρ1 (liftRegRS (by decide : 65 ≤ 103) i)) pos
    (fun i hi => by dsimp [ρ1, liftRegRS]; rw [setR104_ne (by dsimp; omega)]; exact hz ⟨i.val, by omega⟩ (by dsimp; omega))
    (by dsimp [ρ1, liftRegRS]; rw [setR104_ne (by decide)]; exact hz 50 (by decide))
    (by dsimp [ρ1, liftRegRS]; rw [setR104_ne (by decide)]; exact hz 51 (by decide))
    (by dsimp [ρ1, liftRegRS]; rw [setR104_ne (by decide)]; exact hz 52 (by decide))
    (by dsimp [ρ1, liftRegRS]; rw [setR104_ne (by decide)]; exact hz 53 (by decide))
    (by dsimp [ρ1, liftRegRS]; rw [setR104_ne (by decide)]; exact hz 60 (by decide))
    (by dsimp [ρ1, liftRegRS]; rw [setR104_ne (by decide)]; exact hz 61 (by decide))
    (by exact h1_63)
    (by dsimp [ρ1, liftRegRS]; rw [setR104_ne (by decide)]; exact hz 64 (by decide))
    (by dsimp [ρ1, liftRegRS]; rw [setR104_ne (by decide)]; exact hz 65 (by decide))
    hrom
  have s2 := runs_liftStmtFF (by decide : 65 ≤ 103) ρ1 _ s2_lo
  have h2_eq : patchLoFF (by decide : 65 ≤ 103) ρ1
      (setR (fun i => ρ1 (liftRegRS (by decide : 65 ≤ 103) i)) 53 (roundOracleWires n)) =
      setR ρ1 53 (roundOracleWires n) := by
    funext i; dsimp [patchLoFF, liftRegRS]
    by_cases hi53 : i.val = 53
    · have : i = 53 := Fin.ext hi53; subst this; rw [dite_eq_left (by decide), setR_same]; exact setR_same _ 53 _
    · split
      · next hlt =>
        have hne : (53 : Fin 66) ≠ ⟨i.val, hlt⟩ := fun h => hi53 (congrArg Fin.val h).symm
        rw [setR_other _ _ hne.symm, setR104_ne (r := 53) hi53]
      · rw [setR104_ne (r := 53) hi53]
  rw [h2_eq] at s2
  set ρ2 := setR ρ1 53 (roundOracleWires n)
  have s3 := moveRegFF_spec (w := w) 53 98 (by decide) (roundOracleWires n) ρ2 pos (by dsimp [ρ2]; rw [setR_same])
  set ρ3 := setR (setR ρ2 53 0) 98 (ρ2 98 + roundOracleWires n)
  have h3_63 : ρ3 63 = n := by
    dsimp [ρ3, ρ2]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h1_63]
  have s4 := zeroReg_spec (w := w) 63 n ρ3 pos h3_63
  have h4_eq : setR ρ3 63 0 = setR ρ 98 (roundOracleWires n) := by
    funext i
    by_cases hi98 : i.val = 98
    · have : i = 98 := Fin.ext hi98; subst this
      rw [setR104_ne (by decide), setR_same]; dsimp [ρ3, ρ2, ρ1]
      rw [setR_same, setR104_ne (by decide), setR104_ne (by decide), h98]; omega
    · rw [setR104_ne (r := 98) hi98]
      by_cases hi63 : i.val = 63
      · have : i = 63 := Fin.ext hi63; subst this; rw [setR_same, hz 63 (by decide)]
      · rw [setR104_ne (r := 63) hi63]; dsimp [ρ3]; rw [setR104_ne (r := 98) hi98]
        by_cases hi53 : i.val = 53
        · have : i = 53 := Fin.ext hi53; subst this; rw [setR_same, hz 53 (by decide)]
        · dsimp [ρ2, ρ1]; rw [setR104_ne (r := 53) hi53, setR104_ne (r := 53) hi53, setR104_ne (r := 63) hi63]
  rw [h4_eq] at s4
  set ρ4 := setR ρ 98 (roundOracleWires n)
  have s5 := computeTotalCopies103_spec (w := w) n hn ρ4 pos
    (fun i hi => by dsimp [ρ4]; rw [setR104_ne (by omega)]; exact hz i (by omega))
    (by dsimp [ρ4]; rw [setR104_ne (by decide), h96])
    (by dsimp [ρ4]; rw [setR104_ne (by decide), h97])
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append] at hseq
  exact runs_mono (by omega) hseq

/-- Compute `ffExtWork n - n`, `ffSubWork n - n`, `ffTotalWires n - n` into `r99, r100, r101`. -/
private def computeOuterParamsB103 : Stmt 103 :=
  .seq (addQuad103 96 99 0 1 2 6 55 126)
  (.seq (addLin 96 3 2 2 6)
  (.seq (addMulLoop 3 97 99 2 1)
  (.seq (addLin 96 3 2 2 6)
  (.seq (addMulLoop 3 98 99 2 1)
  (.seq (addCopies 99 100 2 1)
  (.seq (addExtractWork103 100)
  (.seq (addCopies 100 101 2 1)
        (addQuad103 96 101 0 1 2 5 64 206))))))))

private theorem computeOuterParamsB103_spec {w : List OutSym} (n : Nat)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 4 ρ)
    (h96 : ρ 96 = n) (h97 : ρ 97 = totalCopies n) (h98 : ρ 98 = roundOracleWires n)
    (h99 : ρ 99 = 0) (h100 : ρ 100 = 0) (h101 : ρ 101 = 0) :
    Runs w computeOuterParamsB103 ρ pos
      (setR (setR (setR ρ 99 (ffExtWork n - n)) 100 (ffSubWork n - n)) 101 (ffTotalWires n - n)) pos
      (ffR n * (16 * totalCopies n + 16 * roundOracleWires n + 40) +
        16 * (ffExtWork n - n) + 16 * (ffSubWork n - n) +
        15001000 * (n + 1) ^ 3 + 5010000) [] := by
  have s1 := addQuad103_spec (w := w) 96 99 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 6 55 126 n ρ pos h96 (hz 0 (by decide)) (hz 1 (by decide)) (hz 2 (by decide))
  rw [h99, Nat.zero_add, ← ffRfBase_sub n] at s1
  set ρ1 := setR ρ 99 (ffRfBase n - n)
  have h1_96 : ρ1 96 = n := by dsimp [ρ1]; rw [setR104_ne (by decide), h96]
  have h1_97 : ρ1 97 = totalCopies n := by dsimp [ρ1]; rw [setR104_ne (by decide), h97]
  have h1_98 : ρ1 98 = roundOracleWires n := by dsimp [ρ1]; rw [setR104_ne (by decide), h98]
  have h1_2 : ρ1 2 = 0 := by dsimp [ρ1]; rw [setR104_ne (by decide), hz 2 (by decide)]
  have h1_3 : ρ1 3 = 0 := by dsimp [ρ1]; rw [setR104_ne (by decide), hz 3 (by decide)]
  have s2 := addLin_spec (w := w) 96 3 2 (by decide) (by decide) (by decide) 2 6 ρ1 pos h1_2
  rw [h1_3, h1_96] at s2
  set ρ2 := setR ρ1 3 (0 + 2 * n + 6)
  have h2_3 : ρ2 3 = ffR n := by dsimp [ρ2]; rw [setR_same, ffR_eq]; omega
  have h2_2 : ρ2 2 = 0 := by dsimp [ρ2]; rw [setR104_ne (by decide), h1_2]
  have h2_97 : ρ2 97 = totalCopies n := by dsimp [ρ2]; rw [setR104_ne (by decide), h1_97]
  have s3 := addMulLoop_spec (w := w) 3 97 99 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 (ffR n) ρ2 pos h2_3 h2_2
  rw [h2_97] at s3
  have h3_eq : setR (setR ρ2 3 0) 99 (ρ2 99 + 1 * ffR n * totalCopies n) = setR ρ 99 (ffQBlockBase n - n) := by
    funext i
    by_cases hi99 : i.val = 99
    · have : i = 99 := Fin.ext hi99; subst this
      rw [setR_same, setR_same]; dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR_same, ffQBlockBase_sub, Nat.one_mul]
    · rw [setR104_ne (r := 99) hi99, setR104_ne (r := 99) hi99]
      by_cases hi3 : i.val = 3
      · have : i = 3 := Fin.ext hi3; subst this; rw [setR_same, hz 3 (by decide)]
      · dsimp [ρ2, ρ1]; rw [setR104_ne (r := 3) hi3, setR104_ne (r := 3) hi3, setR104_ne (r := 99) hi99]
  rw [h3_eq] at s3
  set ρ3 := setR ρ 99 (ffQBlockBase n - n)
  have h3_96 : ρ3 96 = n := by dsimp [ρ3]; rw [setR104_ne (by decide), h96]
  have h3_98 : ρ3 98 = roundOracleWires n := by dsimp [ρ3]; rw [setR104_ne (by decide), h98]
  have h3_2 : ρ3 2 = 0 := by dsimp [ρ3]; rw [setR104_ne (by decide), hz 2 (by decide)]
  have h3_3 : ρ3 3 = 0 := by dsimp [ρ3]; rw [setR104_ne (by decide), hz 3 (by decide)]
  have s4 := addLin_spec (w := w) 96 3 2 (by decide) (by decide) (by decide) 2 6 ρ3 pos h3_2
  rw [h3_3, h3_96] at s4
  set ρ4 := setR ρ3 3 (0 + 2 * n + 6)
  have h4_3 : ρ4 3 = ffR n := by dsimp [ρ4]; rw [setR_same, ffR_eq]; omega
  have h4_2 : ρ4 2 = 0 := by dsimp [ρ4]; rw [setR104_ne (by decide), h3_2]
  have h4_98 : ρ4 98 = roundOracleWires n := by dsimp [ρ4]; rw [setR104_ne (by decide), h3_98]
  have s5 := addMulLoop_spec (w := w) 3 98 99 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 (ffR n) ρ4 pos h4_3 h4_2
  rw [h4_98] at s5
  have h5_eq : setR (setR ρ4 3 0) 99 (ρ4 99 + 1 * ffR n * roundOracleWires n) = setR ρ 99 (ffExtWork n - n) := by
    funext i
    by_cases hi99 : i.val = 99
    · have : i = 99 := Fin.ext hi99; subst this
      rw [setR_same, setR_same]; dsimp [ρ4, ρ3]; rw [setR104_ne (by decide), setR_same, ffExtWork_sub, Nat.one_mul]
    · rw [setR104_ne (r := 99) hi99, setR104_ne (r := 99) hi99]
      by_cases hi3 : i.val = 3
      · have : i = 3 := Fin.ext hi3; subst this; rw [setR_same, hz 3 (by decide)]
      · dsimp [ρ4, ρ3]; rw [setR104_ne (r := 3) hi3, setR104_ne (r := 3) hi3, setR104_ne (r := 99) hi99]
  rw [h5_eq] at s5
  set ρ5 := setR ρ 99 (ffExtWork n - n)
  have h5_99 : ρ5 99 = ffExtWork n - n := by dsimp [ρ5]; rw [setR_same]
  have h5_100 : ρ5 100 = 0 := by dsimp [ρ5]; rw [setR104_ne (by decide), h100]
  have s6 := addCopies_spec (w := w) 99 100 2 (by decide) (by decide) (by decide) 1 ρ5 pos (by dsimp [ρ5]; rw [setR104_ne (by decide), hz 2 (by decide)])
  rw [h5_99, h5_100, Nat.zero_add, Nat.one_mul] at s6
  set ρ6 := setR ρ5 100 (ffExtWork n - n)
  have s7 := addExtractWork103_spec (w := w) 100 (by decide) (by decide) n ρ6 pos
    (fun i hi => by dsimp [ρ6, ρ5]; rw [setR104_ne (by omega), setR104_ne (by omega)]; exact hz i hi)
    (by dsimp [ρ6, ρ5]; rw [setR104_ne (by decide), setR104_ne (by decide), h96])
  have h7_eq : setR ρ6 100 (ρ6 100 + extractWorkSize n) = setR ρ5 100 (ffSubWork n - n) := by
    funext i
    by_cases hi100 : i.val = 100
    · have : i = 100 := Fin.ext hi100; subst this; rw [setR_same, setR_same]; dsimp [ρ6]; rw [setR_same, ffSubWork_sub]
    · rw [setR104_ne (r := 100) hi100, setR104_ne (r := 100) hi100]; dsimp [ρ6]; rw [setR104_ne (r := 100) hi100]
  rw [h7_eq] at s7
  set ρ7 := setR ρ5 100 (ffSubWork n - n)
  have h7_100 : ρ7 100 = ffSubWork n - n := by dsimp [ρ7]; rw [setR_same]
  have h7_101 : ρ7 101 = 0 := by dsimp [ρ7, ρ5]; rw [setR104_ne (by decide), setR104_ne (by decide), h101]
  have s8 := addCopies_spec (w := w) 100 101 2 (by decide) (by decide) (by decide) 1 ρ7 pos
    (by dsimp [ρ7, ρ5]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 2 (by decide)])
  rw [h7_100, h7_101, Nat.zero_add, Nat.one_mul] at s8
  set ρ8 := setR ρ7 101 (ffSubWork n - n)
  have s9 := addQuad103_spec (w := w) 96 101 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 5 64 206 n ρ8 pos
    (by dsimp [ρ8, ρ7, ρ5]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h96])
    (by dsimp [ρ8, ρ7, ρ5]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
    (by dsimp [ρ8, ρ7, ρ5]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ8, ρ7, ρ5]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 2 (by decide)])
  have h9_eq : setR ρ8 101 (ρ8 101 + ((5 * n + 64) * n + 206)) =
      setR (setR (setR ρ 99 (ffExtWork n - n)) 100 (ffSubWork n - n)) 101 (ffTotalWires n - n) := by
    funext i
    by_cases hi101 : i.val = 101
    · have : i = 101 := Fin.ext hi101; subst this
      rw [setR_same, setR_same]; dsimp [ρ8]; rw [setR_same, ← ffSubSize_closed, ← ffTotalWires_sub]
    · rw [setR104_ne (r := 101) hi101, setR104_ne (r := 101) hi101]; dsimp [ρ8, ρ7, ρ5]; rw [setR104_ne (r := 101) hi101]
  rw [h9_eq] at s9
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9)))))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have hP3 : (n + 1) ^ 3 = (n + 1) * (n + 1) * (n + 1) := by rw [Nat.pow_succ, Nat.pow_two]
  have hmul : ffR n * (1 * (16 * totalCopies n + 10) + 10) + ffR n * (1 * (16 * roundOracleWires n + 10) + 10) =
      ffR n * (16 * totalCopies n + 16 * roundOracleWires n + 40) := by
    rw [← Nat.mul_add]; congr 1; omega
  rw [hP3]
  grind

/-- Emit `encodeHeader (ffTotalWires n - n) (ffOutWire n - n)`, preserving all registers. -/
private def emitFFHeader103 : Stmt 103 :=
  .seq (addQuad103 96 0 1 2 3 6 55 125)
  (.seq (addCopies 101 1 2 1)
  (.seq (emitQHeader 1 0 2 3 4 5)
  (.seq (zeroReg 0)
        (zeroReg 1))))

private theorem emitFFHeader103_spec {w : List OutSym} (n : Nat)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 6 ρ)
    (h96 : ρ 96 = n) (h101 : ρ 101 = ffTotalWires n - n) :
    Runs w emitFFHeader103 ρ pos ρ pos
      (120 * (ffTotalWires n - n) + 120 * (ffOutWire n - n) + 1200 * (n + 1) ^ 2 + 2000)
      (encodeHeader (ffTotalWires n - n) (ffOutWire n - n)) := by
  have s1 := addQuad103_spec (w := w) 96 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 6 55 125 n ρ pos h96 (hz 1 (by decide)) (hz 2 (by decide)) (hz 3 (by decide))
  rw [hz 0 (by decide), Nat.zero_add, ← ffOutWire_sub n] at s1
  set ρ1 := setR ρ 0 (ffOutWire n - n)
  have h1_101 : ρ1 101 = ffTotalWires n - n := by dsimp [ρ1]; rw [setR104_ne (by decide), h101]
  have h1_1 : ρ1 1 = 0 := by dsimp [ρ1]; rw [setR104_ne (by decide), hz 1 (by decide)]
  have s2 := addCopies_spec (w := w) 101 1 2 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 2 (by decide)])
  rw [h1_101, h1_1, Nat.zero_add, Nat.one_mul] at s2
  set ρ2 := setR ρ1 1 (ffTotalWires n - n)
  have h2_0 : ρ2 0 = ffOutWire n - n := by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR_same]
  have h2_1 : ρ2 1 = ffTotalWires n - n := by dsimp [ρ2]; rw [setR_same]
  have s3 := emitQHeader_spec (w := w) 1 0 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 pos
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 2 (by decide)])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 3 (by decide)])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 4 (by decide)])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 5 (by decide)])
  rw [h2_0, h2_1] at s3
  have s4 := zeroReg_spec (w := w) 0 (ffOutWire n - n) ρ2 pos h2_0
  set ρ3 := setR ρ2 0 0
  have s5 := zeroReg_spec (w := w) 1 (ffTotalWires n - n) ρ3 pos (by dsimp [ρ3]; rw [setR104_ne (by decide), h2_1])
  have hEq : setR ρ3 1 0 = ρ := by
    funext i
    by_cases hi1 : i.val = 1
    · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, hz 1 (by decide)]
    · rw [setR104_ne (r := 1) hi1]; dsimp [ρ3]
      by_cases hi0 : i.val = 0
      · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same, hz 0 (by decide)]
      · dsimp [ρ2, ρ1]; rw [setR104_ne (r := 0) hi0, setR104_ne (r := 1) hi1, setR104_ne (r := 0) hi0]
  rw [hEq] at s5
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  have hP2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
  rw [hP2]; grind


/-- Emit `ffPrefixAG n` mapped by `ffWireMap n`, preserving all registers. -/
private def emitFFPrefix103 : Stmt 103 :=
  .seq (addCopies 101 14 0 1)
  (.seq (addCopies 96 15 0 1)
  (.seq (addLin 96 17 0 1 5)
  (.seq (addLin 96 18 0 2 10)
  (.seq (addCopies 100 19 0 1)
  (.seq (liftStmtRS (by decide : 20 ≤ 103) emitParsePairMapped20)
  (.seq (zeroReg 14)
  (.seq (zeroReg 15)
  (.seq (zeroReg 17)
  (.seq (zeroReg 18)
  (.seq (zeroReg 19)
  (.seq (addLin 96 0 6 1 5)
  (.seq (addLin 96 2 6 2 11)
  (.seq (emitCopyG 0 1 2 3 4 5 6)
  (.seq (zeroReg 1)
  (.seq (zeroReg 2)
  (.seq (addQuad103 96 0 1 2 3 2 19 46)
  (.seq (emitQX 0 1 2 3 4)
        (zeroReg 0))))))))))))))))))

private theorem emitFFPrefix103_spec {w : List OutSym} (n : Nat) (hn : 6 ≤ n)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 96 ρ)
    (h96 : ρ 96 = n) (h100 : ρ 100 = ffSubWork n - n) (h101 : ρ 101 = ffTotalWires n - n) :
    Runs w emitFFPrefix103 ρ pos ρ pos
      (let m := n + (ffTotalWires n - n)
       (n / 2) * (n * (1300 * m + 300) + 7000 * m + 4010) +
       (n + 5) * (96 * (n + 5) + 96 * (3 * n + 16) + 27) +
       150 * m + 1000 * (n + 1) ^ 2 + 10000)
      (encodeQuantumGates ((compile (ffTotalWires n) (ffPrefixAG n)).map (mapQGate (ffWireMap n) (ffWireMap_inj n)))) := by
  set m := n + (ffTotalWires n - n)
  have hm_eq : m = ffTotalWires n := by dsimp [m]; have := ffTotalWires_ge_n n; omega
  have hsub_ge : 2 * n + 8 ≤ ffSubSize n := by rw [ffSubSize_closed]; grind
  have hsub_le_m : (ffSubWork n - n) + (2 * n + 8) ≤ m := by
    have := ffTotalWires_sub n; omega
  have hsw_ge : 2 * n + 11 ≤ ffSubWork n - n := by
    have h1 := ffSubWork_sub n; have h2 := ffExtWork_sub n; have h3 := ffQBlockBase_sub n; have h4 := ffRfBase_sub n
    grind
  -- Part 1: load args 14, 15, 17, 18, 19 and call emitParsePairMapped20
  have s1 := addCopies_spec (w := w) 101 14 0 (by decide) (by decide) (by decide) 1 ρ pos (hz 0 (by decide))
  rw [h101, hz 14 (by decide), Nat.zero_add, Nat.one_mul] at s1
  set ρ1 := setR ρ 14 (ffTotalWires n - n)
  have s2 := addCopies_spec (w := w) 96 15 0 (by decide) (by decide) (by decide) 1 ρ1 pos (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 0 (by decide)])
  rw [show ρ1 96 = n by dsimp [ρ1]; rw [setR104_ne (by decide), h96],
      show ρ1 15 = 0 by dsimp [ρ1]; rw [setR104_ne (by decide), hz 15 (by decide)],
      Nat.zero_add, Nat.one_mul] at s2
  set ρ2 := setR ρ1 15 n
  have s3 := addLin_spec (w := w) 96 17 0 (by decide) (by decide) (by decide) 1 5 ρ2 pos
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
  rw [show ρ2 96 = n by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h96],
      show ρ2 17 = 0 by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 17 (by decide)],
      Nat.zero_add, Nat.one_mul] at s3
  set ρ3 := setR ρ2 17 (n + 5)
  have s4 := addLin_spec (w := w) 96 18 0 (by decide) (by decide) (by decide) 2 10 ρ3 pos
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
  rw [show ρ3 96 = n by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h96],
      show ρ3 18 = 0 by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 18 (by decide)],
      Nat.zero_add] at s4
  set ρ4 := setR ρ3 18 (2 * n + 10)
  have s5 := addCopies_spec (w := w) 100 19 0 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
  rw [show ρ4 100 = ffSubWork n - n by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h100],
      show ρ4 19 = 0 by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 19 (by decide)],
      Nat.zero_add, Nat.one_mul] at s5
  set ρ5 := setR ρ4 19 (ffSubWork n - n)
  have h5_14 : ρ5 14 = ffTotalWires n - n := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h5_15 : ρ5 15 = n := by dsimp [ρ5, ρ4, ρ3, ρ2]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h5_16 : ρ5 16 = 0 := by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 16 (by decide)]
  have h5_17 : ρ5 17 = n + 5 := by dsimp [ρ5, ρ4, ρ3]; rw [setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h5_18 : ρ5 18 = 2 * n + 10 := by dsimp [ρ5, ρ4]; rw [setR104_ne (by decide), setR_same]
  have h5_19 : ρ5 19 = ffSubWork n - n := by dsimp [ρ5]; rw [setR_same]
  have s6_lo := emitParsePairMapped20_spec (m := m) (w := w)
    (fun i => ρ5 (liftRegRS (by decide : 20 ≤ 103) i)) pos
    (fun i hi => by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega)]; exact hz ⟨i.val, by omega⟩ (by dsimp; omega))
    (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide)]; exact hz 12 (by decide))
    (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide)]; exact hz 13 (by decide))
    (by change ρ5 14 + ρ5 15 ≤ m; rw [h5_14, h5_15]; omega)
    (by change ρ5 19 + (2 * ρ5 15 + 8) ≤ m; rw [h5_19, h5_15]; exact hsub_le_m)
    (by change ρ5 18 < m; rw [h5_18]; omega)
    (by change ρ5 16 + ρ5 15 ≤ m; rw [h5_16, h5_15]; omega)
    (by change ρ5 17 + ρ5 15 ≤ m; rw [h5_17, h5_15]; omega)
    (Or.inl (by change ρ5 19 + (2 * ρ5 15 + 8) ≤ ρ5 14; rw [h5_19, h5_15, h5_14]; have := ffTotalWires_sub n; omega))
    (Or.inl (by change ρ5 18 < ρ5 19; rw [h5_18, h5_19]; omega))
    (Or.inl (by change ρ5 16 + ρ5 15 ≤ ρ5 19; rw [h5_16, h5_15, h5_19]; omega))
    (Or.inl (by change ρ5 17 + ρ5 15 ≤ ρ5 19; rw [h5_17, h5_15, h5_19]; omega))
    (Or.inl (by change ρ5 16 + ρ5 15 ≤ ρ5 14; rw [h5_16, h5_15, h5_14]; have := ffTotalWires_sub n; omega))
    (Or.inl (by change ρ5 17 + ρ5 15 ≤ ρ5 14; rw [h5_17, h5_15, h5_14]; have := ffTotalWires_sub n; omega))
  have s6 := runs_liftStmtFF_preserve (by decide : 20 ≤ 103) s6_lo
  change Runs w _ ρ5 pos ρ5 pos _ _ at s6
  rw [show ρ5 (liftRegRS (by decide : 20 ≤ 103) 14) = ffTotalWires n - n from h5_14,
      show ρ5 (liftRegRS (by decide : 20 ≤ 103) 15) = n from h5_15,
      show ρ5 (liftRegRS (by decide : 20 ≤ 103) 16) = 0 from h5_16,
      show ρ5 (liftRegRS (by decide : 20 ≤ 103) 17) = n + 5 from h5_17,
      show ρ5 (liftRegRS (by decide : 20 ≤ 103) 18) = 2 * n + 10 from h5_18,
      show ρ5 (liftRegRS (by decide : 20 ≤ 103) 19) = ffSubWork n - n from h5_19] at s6
  have z14 := zeroReg_spec (w := w) 14 (ffTotalWires n - n) ρ5 pos h5_14
  set ρ6 := setR ρ5 14 0
  have z15 := zeroReg_spec (w := w) 15 n ρ6 pos (by dsimp [ρ6]; rw [setR104_ne (by decide), h5_15])
  set ρ7 := setR ρ6 15 0
  have z17 := zeroReg_spec (w := w) 17 (n + 5) ρ7 pos (by dsimp [ρ7, ρ6]; rw [setR104_ne (by decide), setR104_ne (by decide), h5_17])
  set ρ8 := setR ρ7 17 0
  have z18 := zeroReg_spec (w := w) 18 (2 * n + 10) ρ8 pos (by dsimp [ρ8, ρ7, ρ6]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h5_18])
  set ρ9 := setR ρ8 18 0
  have z19 := zeroReg_spec (w := w) 19 (ffSubWork n - n) ρ9 pos (by dsimp [ρ9, ρ8, ρ7, ρ6]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h5_19])
  have hP1Eq : setR ρ9 19 0 = ρ := by
    funext i
    by_cases hi19 : i.val = 19
    · have : i = 19 := Fin.ext hi19; subst this; rw [setR_same, hz 19 (by decide)]
    · rw [setR104_ne (r := 19) hi19]; dsimp [ρ9]
      by_cases hi18 : i.val = 18
      · have : i = 18 := Fin.ext hi18; subst this; rw [setR_same, hz 18 (by decide)]
      · rw [setR104_ne (r := 18) hi18]; dsimp [ρ8]
        by_cases hi17 : i.val = 17
        · have : i = 17 := Fin.ext hi17; subst this; rw [setR_same, hz 17 (by decide)]
        · rw [setR104_ne (r := 17) hi17]; dsimp [ρ7]
          by_cases hi15 : i.val = 15
          · have : i = 15 := Fin.ext hi15; subst this; rw [setR_same, hz 15 (by decide)]
          · rw [setR104_ne (r := 15) hi15]; dsimp [ρ6]
            by_cases hi14 : i.val = 14
            · have : i = 14 := Fin.ext hi14; subst this; rw [setR_same, hz 14 (by decide)]
            · dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]
              rw [setR104_ne (r := 14) hi14, setR104_ne (r := 19) hi19, setR104_ne (r := 18) hi18,
                  setR104_ne (r := 17) hi17, setR104_ne (r := 15) hi15, setR104_ne (r := 14) hi14]
  rw [hP1Eq] at z19

  -- Part 2: copyG 0 (2 * n + 11) (n + 5) and [AG.x (ffOhBase n - n)]
  have c1 := addLin_spec (w := w) 96 0 6 (by decide) (by decide) (by decide) 1 5 ρ pos (hz 6 (by decide))
  rw [h96, hz 0 (by decide), Nat.zero_add, Nat.one_mul] at c1
  set σ1 := setR ρ 0 (n + 5)
  have c2 := addLin_spec (w := w) 96 2 6 (by decide) (by decide) (by decide) 2 11 σ1 pos
    (by dsimp [σ1]; rw [setR104_ne (by decide), hz 6 (by decide)])
  rw [show σ1 96 = n by dsimp [σ1]; rw [setR104_ne (by decide), h96],
      show σ1 2 = 0 by dsimp [σ1]; rw [setR104_ne (by decide), hz 2 (by decide)],
      Nat.zero_add] at c2
  set σ2 := setR σ1 2 (2 * n + 11)
  have c3 := emitCopyG_spec (m := m) (w := w) 0 1 2 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 5) 0 (2 * n + 11) (by omega) (by have := ffTotalWires_sub n; omega) (by omega) σ2 pos
    (by dsimp [σ2, σ1]; rw [setR104_ne (by decide), setR_same])
    (by dsimp [σ2, σ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [σ2]; rw [setR_same])
    (by dsimp [σ2, σ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 3 (by decide)])
    (by dsimp [σ2, σ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 4 (by decide)])
    (by dsimp [σ2, σ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 5 (by decide)])
    (by dsimp [σ2, σ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 6 (by decide)])
  set σ3 := setR (setR (setR σ2 1 (0 + (n + 5))) 2 (2 * n + 11 + (n + 5))) 0 0
  have c4 := zeroReg_spec (w := w) 1 (n + 5) σ3 pos (by dsimp [σ3]; rw [setR104_ne (by decide), setR104_ne (by decide), setR_same]; omega)
  set σ4 := setR σ3 1 0
  have c5 := zeroReg_spec (w := w) 2 (3 * n + 16) σ4 pos (by dsimp [σ4, σ3]; rw [setR104_ne (by decide), setR104_ne (by decide), setR_same]; omega)
  have hP2Eq : setR σ4 2 0 = ρ := by
    funext i
    by_cases hi2 : i.val = 2
    · have : i = 2 := Fin.ext hi2; subst this; rw [setR_same, hz 2 (by decide)]
    · rw [setR104_ne (r := 2) hi2]; dsimp [σ4]
      by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this; rw [setR_same, hz 1 (by decide)]
      · rw [setR104_ne (r := 1) hi1]; dsimp [σ3]
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same, hz 0 (by decide)]
        · dsimp [σ2, σ1]; rw [setR104_ne (r := 0) hi0, setR104_ne (r := 2) hi2, setR104_ne (r := 1) hi1,
            setR104_ne (r := 2) hi2, setR104_ne (r := 0) hi0]
  rw [hP2Eq] at c5
  have x1 := addQuad103_spec (w := w) 96 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 2 19 46 n ρ pos h96 (hz 1 (by decide)) (hz 2 (by decide)) (hz 3 (by decide))
  rw [hz 0 (by decide), Nat.zero_add, ← ffOhBase_sub n] at x1
  set τ1 := setR ρ 0 (ffOhBase n - n)
  have hOh_lt : ffOhBase n - n < m := by
    have h1 := ffOhBase_sub n; have h2 := ffTotalWires_sub n; have h3 := ffSubWork_sub n
    have h4 := ffExtWork_sub n; have h5 := ffQBlockBase_sub n; have h6 := ffRfBase_sub n
    grind
  have x2 := emitQX_spec (m := m) (w := w) 0 1 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    τ1 pos
    (by dsimp [τ1]; rw [setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [τ1]; rw [setR104_ne (by decide), hz 2 (by decide)])
    (by dsimp [τ1]; rw [setR104_ne (by decide), hz 3 (by decide)])
    (by dsimp [τ1]; rw [setR104_ne (by decide), hz 4 (by decide)])
    ⟨ffOhBase n - n, hOh_lt⟩ (by dsimp [τ1]; rw [setR_same])
  have x3 := zeroReg_spec (w := w) 0 (ffOhBase n - n) τ1 pos (by dsimp [τ1]; rw [setR_same])
  have hXEq : setR τ1 0 0 = ρ := by
    funext i; by_cases hi0 : i.val = 0
    · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same, hz 0 (by decide)]
    · dsimp [τ1]; rw [setR104_ne (r := 0) hi0, setR104_ne (r := 0) hi0]
  rw [hXEq] at x3
  have hPart2 := runs_seq c1 (runs_seq c2 (runs_seq c3 (runs_seq c4 (runs_seq c5 (runs_seq x1 (runs_seq x2 x3))))))
  simp only [List.nil_append, List.append_nil] at hPart2
  have hAll := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq z14 (runs_seq z15 (runs_seq z17 (runs_seq z18 (runs_seq z19 hPart2))))))))))
  simp only [List.nil_append] at hAll
  have hOutEq : encodeQuantumGates (compile m (parsePairMappedG (ffTotalWires n - n) n 0 (n + 5) (2 * n + 10) (ffSubWork n - n))) ++
      (encodeQuantumGates (compile m (copyG 0 (2 * n + 11) (n + 5))) ++
       encodeQuantumGate (.x ⟨ffOhBase n - n, hOh_lt⟩)) =
      encodeQuantumGates ((compile (ffTotalWires n) (ffPrefixAG n)).map (mapQGate (ffWireMap n) (ffWireMap_inj n))) := by
    rw [ffPrefixAG_mapped]
    have hXgate : encodeQuantumGate (.x ⟨ffOhBase n - n, hOh_lt⟩) =
        encodeQuantumGates (compile m [AG.x (ffOhBase n - n)]) := by
      simp [compile, AG.toQ, hOh_lt, encodeQuantumGates]
    rw [hXgate]; simp only [encodeQuantumGates_append, List.append_assoc]; rfl
  rw [hOutEq] at hAll
  refine runs_mono ?_ hAll
  have hP2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
  have hOh_le : ffOhBase n - n ≤ m := by omega
  have hsw_le : ffSubWork n - n ≤ m := by have := ffTotalWires_sub n; omega
  have htw_le : ffTotalWires n - n ≤ m := by omega
  have h3n : 2 * n + 11 + (n + 5) = 3 * n + 16 := by omega
  have h0n : 0 + (n + 5) = n + 5 := by omega
  rw [h3n, h0n, hP2]; grind

/-! ### 5d. Round loop and final check on `Stmt 103` -/

private theorem patchLoFF_setR {k1 k2 : Nat} (h : k1 ≤ k2) (ρ : Regs k2) (r : Fin (k1 + 1)) (v : Nat) :
    patchLoFF h ρ (setR (fun i => ρ (liftRegRS h i)) r v) = setR ρ (liftRegRS h r) v := by
  funext i; dsimp [patchLoFF, liftRegRS]
  by_cases hi : i.val = r.val
  · have hlt : i.val < k1 + 1 := by omega
    rw [dite_eq_left hlt]
    have h1 : (⟨i.val, hlt⟩ : Fin (k1 + 1)) = r := Fin.ext hi
    have h2 : i = ⟨r.val, by omega⟩ := Fin.ext hi
    rw [h1, h2, setR_same, setR_same]
  · split
    · next hlt =>
      have hne : (⟨i.val, hlt⟩ : Fin (k1 + 1)) ≠ r := fun h' => hi (congrArg Fin.val h')
      have hne2 : i ≠ ⟨r.val, by omega⟩ := fun h' => hi (congrArg Fin.val h')
      rw [setR_other _ _ hne, setR_other _ _ hne2]
    · have hne2 : i ≠ ⟨r.val, by omega⟩ := fun h' => hi (congrArg Fin.val h')
      rw [setR_other _ _ hne2]

private theorem patchLoFF_setR2 {k1 k2 : Nat} (h : k1 ≤ k2) (ρ : Regs k2)
    (r1 r2 : Fin (k1 + 1)) (v1 v2 : Nat) :
    patchLoFF h ρ (setR (setR (fun i => ρ (liftRegRS h i)) r1 v1) r2 v2) =
      setR (setR ρ (liftRegRS h r1) v1) (liftRegRS h r2) v2 := by
  funext i; dsimp [patchLoFF, liftRegRS]
  by_cases hi2 : i.val = r2.val
  · have hlt : i.val < k1 + 1 := by omega
    rw [dite_eq_left hlt]
    have h1 : (⟨i.val, hlt⟩ : Fin (k1 + 1)) = r2 := Fin.ext hi2
    have h2 : i = ⟨r2.val, by omega⟩ := Fin.ext hi2
    rw [h1, h2, setR_same, setR_same]
  · by_cases hi1 : i.val = r1.val
    · have hlt : i.val < k1 + 1 := by omega
      rw [dite_eq_left hlt]
      have hne2 : (⟨i.val, hlt⟩ : Fin (k1 + 1)) ≠ r2 := fun h' => hi2 (congrArg Fin.val h')
      have hne2' : i ≠ ⟨r2.val, by omega⟩ := fun h' => hi2 (congrArg Fin.val h')
      have h1 : (⟨i.val, hlt⟩ : Fin (k1 + 1)) = r1 := Fin.ext hi1
      have h2 : i = ⟨r1.val, by omega⟩ := Fin.ext hi1
      rw [setR_other _ _ hne2, setR_other _ _ hne2', h1, h2, setR_same, setR_same]
    · have hne2' : i ≠ ⟨r2.val, by omega⟩ := fun h' => hi2 (congrArg Fin.val h')
      have hne1' : i ≠ ⟨r1.val, by omega⟩ := fun h' => hi1 (congrArg Fin.val h')
      rw [setR_other _ _ hne2', setR_other _ _ hne1']
      split
      · next hlt =>
        have hne2 : (⟨i.val, hlt⟩ : Fin (k1 + 1)) ≠ r2 := fun h' => hi2 (congrArg Fin.val h')
        have hne1 : (⟨i.val, hlt⟩ : Fin (k1 + 1)) ≠ r1 := fun h' => hi1 (congrArg Fin.val h')
        rw [setR_other _ _ hne2, setR_other _ _ hne1]
      · rfl

/-- Add `ρ a * ρ b` into `dst` using zero scratch `t, tmp`, preserving `a` and `b`. -/
private def addProd103 (a b dst t tmp : Fin 104) : Stmt 103 :=
  .seq (addCopies a t tmp 1)
       (addMulLoop t b dst tmp 1)

private theorem addProd103_spec {w : List OutSym} (a b dst t tmp : Fin 104)
    (hat : a ≠ t) (hamp : a ≠ tmp) (htmp : t ≠ tmp)
    (htb : t ≠ b) (htd : t ≠ dst) (hbd : b ≠ dst) (hbmp : b ≠ tmp) (hdmp : dst ≠ tmp)
    (ρ : Regs 103) (pos : Nat) (ht : ρ t = 0) (htmp0 : ρ tmp = 0) :
    Runs w (addProd103 a b dst t tmp) ρ pos (setR ρ dst (ρ dst + ρ a * ρ b)) pos
      (ρ a * (16 * ρ b + 36) + 20) [] := by
  have s1 := addCopies_spec (w := w) a t tmp hat hamp htmp 1 ρ pos htmp0
  set ρ1 := setR ρ t (ρ t + 1 * ρ a)
  have h1_t : ρ1 t = ρ a := by dsimp [ρ1]; rw [setR_same, ht]; omega
  have h1_tmp : ρ1 tmp = 0 := by dsimp [ρ1]; rw [setR_other _ _ htmp.symm, htmp0]
  have h1_b : ρ1 b = ρ b := by dsimp [ρ1]; rw [setR_other _ _ htb.symm]
  have h1_dst : ρ1 dst = ρ dst := by dsimp [ρ1]; rw [setR_other _ _ htd.symm]
  have s2 := addMulLoop_spec (w := w) t b dst tmp htb htd htmp hbd hbmp hdmp 1 (ρ a) ρ1 pos h1_t h1_tmp
  rw [h1_b, h1_dst] at s2
  have hEq : setR (setR ρ1 t 0) dst (ρ dst + 1 * ρ a * ρ b) = setR ρ dst (ρ dst + ρ a * ρ b) := by
    funext i
    by_cases hid : i = dst
    · subst hid; rw [setR_same, setR_same, Nat.one_mul]
    · rw [setR_other _ _ hid, setR_other _ _ hid]
      by_cases hit : i = t
      · subst hit; rw [setR_same, ht]
      · dsimp [ρ1]; rw [setR_other _ _ hit, setR_other _ _ hit]
  rw [hEq] at s2
  have hseq := runs_seq s1 s2
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  grind

/-- Load `ffNode n s - n` into zero register `dst` (using zero scratch `0, 1, 2`). -/
private def loadNode103 (dst : Fin 104) : Stmt 103 :=
  .seq (addLin 96 dst 0 2 11)
  (.seq (addLin 96 1 0 1 5)
  (.seq (addProd103 102 1 dst 2 0)
        (zeroReg 1)))

private theorem loadNode103_spec {w : List OutSym} (dst : Fin 104)
    (hd0 : dst ≠ 0) (hd1 : dst ≠ 1) (hd2 : dst ≠ 2) (hd96 : dst ≠ 96) (hd102 : dst ≠ 102)
    (n s : Nat) (ρ : Regs 103) (pos : Nat)
    (h0 : ρ 0 = 0) (h1 : ρ 1 = 0) (h2 : ρ 2 = 0) (hd : ρ dst = 0)
    (h96 : ρ 96 = n) (h102 : ρ 102 = s) :
    Runs w (loadNode103 dst) ρ pos (setR ρ dst (ffNode n s - n)) pos
      (s * (16 * n + 116) + 100 * n + 200) [] := by
  have s1 := addLin_spec (w := w) 96 dst 0 hd96.symm (by decide) hd0 2 11 ρ pos h0
  rw [h96, hd, Nat.zero_add] at s1
  set ρ1 := setR ρ dst (2 * n + 11)
  have h1_0 : ρ1 0 = 0 := by dsimp [ρ1]; rw [setR_other _ _ hd0.symm, h0]
  have h1_1 : ρ1 1 = 0 := by dsimp [ρ1]; rw [setR_other _ _ hd1.symm, h1]
  have h1_96 : ρ1 96 = n := by dsimp [ρ1]; rw [setR_other _ _ hd96.symm, h96]
  have s2 := addLin_spec (w := w) 96 1 0 (by decide) (by decide) (by decide) 1 5 ρ1 pos h1_0
  rw [h1_96, h1_1, Nat.zero_add, Nat.one_mul] at s2
  set ρ2 := setR ρ1 1 (n + 5)
  have h2_0 : ρ2 0 = 0 := by dsimp [ρ2]; rw [setR_other _ _ (by decide), h1_0]
  have h2_2 : ρ2 2 = 0 := by dsimp [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hd2.symm, h2]
  have h2_1 : ρ2 1 = n + 5 := by dsimp [ρ2]; rw [setR_same]
  have h2_102 : ρ2 102 = s := by
    dsimp [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hd102.symm, h102]
  have h2_dst : ρ2 dst = 2 * n + 11 := by
    dsimp [ρ2, ρ1]; rw [setR_other _ _ hd1, setR_same]
  have s3 := addProd103_spec (w := w) 102 1 dst 2 0
    (by decide) (by decide) (by decide) (by decide) hd2.symm hd1.symm (by decide) hd0
    ρ2 pos h2_2 h2_0
  rw [h2_102, h2_1, h2_dst] at s3
  set ρ3 := setR ρ2 dst (2 * n + 11 + s * (n + 5))
  have h3_1 : ρ3 1 = n + 5 := by dsimp [ρ3]; rw [setR_other _ _ hd1.symm, h2_1]
  have s4 := zeroReg_spec (w := w) 1 (n + 5) ρ3 pos h3_1
  have hEq : setR ρ3 1 0 = setR ρ dst (ffNode n s - n) := by
    funext i
    by_cases hi1 : i = 1
    · subst hi1; rw [setR_same, setR_other _ _ hd1.symm, h1]
    · rw [setR_other _ _ hi1]; dsimp [ρ3]
      by_cases hid : i = dst
      · subst hid; rw [setR_same, setR_same, ffNode_sub]
      · dsimp [ρ2, ρ1]; rw [setR_other _ _ hid, setR_other _ _ hi1, setR_other _ _ hid, setR_other _ _ hid]
  rw [hEq] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  grind

/-- Load `ffQBlock n s - n` into zero register `dst` (using zero scratch `0, 1, 2`). -/
private def loadQBlock103 (dst : Fin 104) : Stmt 103 :=
  .seq (addQuad103 96 dst 0 1 2 6 55 126)
  (.seq (addLin 96 1 0 2 6)
  (.seq (addMulLoop 1 97 dst 0 1)
        (addProd103 102 98 dst 1 0)))

private theorem loadQBlock103_spec {w : List OutSym} (dst : Fin 104)
    (hd0 : dst ≠ 0) (hd1 : dst ≠ 1) (hd2 : dst ≠ 2)
    (hd96 : dst ≠ 96) (hd97 : dst ≠ 97) (hd98 : dst ≠ 98) (hd102 : dst ≠ 102)
    (n s : Nat) (hs : s < ffR n) (ρ : Regs 103) (pos : Nat)
    (h0 : ρ 0 = 0) (h1 : ρ 1 = 0) (h2 : ρ 2 = 0) (hd : ρ dst = 0)
    (h96 : ρ 96 = n) (h97 : ρ 97 = totalCopies n) (h98 : ρ 98 = roundOracleWires n) (h102 : ρ 102 = s) :
    Runs w (loadQBlock103 dst) ρ pos (setR ρ dst (ffQBlock n s - n)) pos
      (ffR n * (16 * totalCopies n + 16 * roundOracleWires n + 60) + 1500 * (n + 1) ^ 2 + 2000) [] := by
  have s1 := addQuad103_spec (w := w) 96 dst 0 1 2
    hd96.symm (by decide) (by decide) (by decide) hd0 hd1 hd2 (by decide) (by decide) (by decide)
    6 55 126 n ρ pos h96 h0 h1 h2
  rw [hd, Nat.zero_add, ← ffRfBase_sub n] at s1
  set ρ1 := setR ρ dst (ffRfBase n - n)
  have h1_0 : ρ1 0 = 0 := by dsimp [ρ1]; rw [setR_other _ _ hd0.symm, h0]
  have h1_1 : ρ1 1 = 0 := by dsimp [ρ1]; rw [setR_other _ _ hd1.symm, h1]
  have h1_96 : ρ1 96 = n := by dsimp [ρ1]; rw [setR_other _ _ hd96.symm, h96]
  have s2 := addLin_spec (w := w) 96 1 0 (by decide) (by decide) (by decide) 2 6 ρ1 pos h1_0
  rw [h1_96, h1_1, Nat.zero_add] at s2
  set ρ2 := setR ρ1 1 (2 * n + 6)
  have h2_1 : ρ2 1 = ffR n := by dsimp [ρ2]; rw [setR_same, ffR_eq]
  have h2_0 : ρ2 0 = 0 := by dsimp [ρ2]; rw [setR_other _ _ (by decide), h1_0]
  have h2_97 : ρ2 97 = totalCopies n := by
    dsimp [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hd97.symm, h97]
  have h2_dst : ρ2 dst = ffRfBase n - n := by
    dsimp [ρ2, ρ1]; rw [setR_other _ _ hd1, setR_same]
  have s3 := addMulLoop_spec (w := w) 1 97 dst 0
    (by decide) hd1.symm (by decide) hd97.symm (by decide) hd0 1 (ffR n) ρ2 pos h2_1 h2_0
  rw [h2_97, h2_dst] at s3
  have h3_eq : setR (setR ρ2 1 0) dst (ffRfBase n - n + 1 * ffR n * totalCopies n) =
      setR ρ dst (ffQBlockBase n - n) := by
    funext i
    by_cases hid : i = dst
    · subst hid; rw [setR_same, setR_same, ffQBlockBase_sub, Nat.one_mul]
    · rw [setR_other _ _ hid, setR_other _ _ hid]
      by_cases hi1 : i = 1
      · subst hi1; rw [setR_same, h1]
      · dsimp [ρ2, ρ1]; rw [setR_other _ _ hi1, setR_other _ _ hi1, setR_other _ _ hid]
  rw [h3_eq] at s3
  set ρ3 := setR ρ dst (ffQBlockBase n - n)
  have h3_0 : ρ3 0 = 0 := by dsimp [ρ3]; rw [setR_other _ _ hd0.symm, h0]
  have h3_1 : ρ3 1 = 0 := by dsimp [ρ3]; rw [setR_other _ _ hd1.symm, h1]
  have h3_98 : ρ3 98 = roundOracleWires n := by dsimp [ρ3]; rw [setR_other _ _ hd98.symm, h98]
  have h3_102 : ρ3 102 = s := by dsimp [ρ3]; rw [setR_other _ _ hd102.symm, h102]
  have h3_dst : ρ3 dst = ffQBlockBase n - n := by dsimp [ρ3]; rw [setR_same]
  have s4 := addProd103_spec (w := w) 102 98 dst 1 0
    (by decide) (by decide) (by decide) (by decide) hd1.symm hd98.symm (by decide) hd0
    ρ3 pos h3_1 h3_0
  rw [h3_102, h3_98, h3_dst] at s4
  have h4_eq : setR ρ3 dst (ffQBlockBase n - n + s * roundOracleWires n) =
      setR ρ dst (ffQBlock n s - n) := by
    funext i
    by_cases hid : i = dst
    · subst hid; rw [setR_same, setR_same, ffQBlock_sub]
    · dsimp [ρ3]; rw [setR_other _ _ hid, setR_other _ _ hid, setR_other _ _ hid]
  rw [h4_eq] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have hs_le : s ≤ ffR n := by omega
  have hmul : s * (16 * roundOracleWires n + 36) ≤ ffR n * (16 * roundOracleWires n + 36) :=
    Nat.mul_le_mul_right _ hs_le
  have hP2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
  rw [hP2]
  have hffR : ffR n = 2 * n + 6 := ffR_eq n
  have h1m : 1 * (16 * totalCopies n + 10) + 10 = 16 * totalCopies n + 20 := by omega
  have hq : n * (16 * (6 * n + 55) + 20) + 200 * n ≤ 1500 * ((n + 1) * (n + 1)) := by grind
  have hdist : ffR n * (16 * totalCopies n + 16 * roundOracleWires n + 60) =
      ffR n * (16 * totalCopies n + 20) + ffR n * (16 * roundOracleWires n + 36) + 4 * ffR n := by
    grind
  rw [h1m]
  omega

private def lroCost (n m : Nat) : Nat :=
  (n / 2 - 1) * (sweepKR n (n / 2 + 1) * ((n / 2 + 2) * (496 * (n / 2 + 2) + 288 * m + 350) +
      sweepL (n / 2 + 1) * (32 * sweepS n + 50) + 2100 * m + 1410) +
      (n / 2 + 2) * (496 * (n / 2 + 2) + 96 * m + 304) +
      sweepL (n / 2 + 1) * (32 * sweepS n + 30) +
      (n / 2 + 1) * (16 * (15 * ampR n) + 20) + 2020 * m + 1230) +
    700000 * n + 1200000

private theorem sweepS_le_ffTotalWires (n : Nat) : sweepS n ≤ ffTotalWires n := by
  have h1 := ffTotalWires_sub n
  have h2 := ffSubWork_sub n
  have h3 := extractWorkSize_closed n
  have hge := ffTotalWires_ge_n n
  unfold sweepS; grind

private theorem ffNode_lt_ffQBlock (n s : Nat) (hs : s < ffR n) :
    (ffNode n s - n) + (n + 5) ≤ ffQBlock n s - n := by
  have h1 := ffNode_sub n s
  have h2 := ffQBlock_sub n s
  have h3 := ffQBlockBase_sub n
  have h4 := ffRfBase_sub n
  have hr := ffR_eq n
  have hsm : s * (n + 5) ≤ (2 * n + 6) * (n + 5) := Nat.mul_le_mul_right _ (by omega)
  have hq : (2 * n + 6) * (n + 5) + (3 * n + 16) ≤ (6 * n + 55) * n + 126 := by grind
  omega

private theorem ffQBlock_end_le_ffExtWork (n s : Nat) (hs : s < ffR n) :
    (ffQBlock n s - n) + roundOracleWires n ≤ ffExtWork n - n := by
  have h1 := ffQBlock_sub n s
  have h2 := ffExtWork_sub n
  have hmul : (s + 1) * roundOracleWires n ≤ ffR n * roundOracleWires n :=
    Nat.mul_le_mul_right _ (by omega)
  have hadd : s * roundOracleWires n + roundOracleWires n = (s + 1) * roundOracleWires n := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem ffExtWork_end_le_total (n : Nat) :
    (ffExtWork n - n) + extractWorkSize n ≤ ffTotalWires n - n := by
  have h1 := ffSubWork_sub n
  have h2 := ffTotalWires_sub n
  omega

/-- Emit `ffRoundPreAG n s` mapped by `ffWireMap n`, preserving all registers. -/
private def emitFFRoundPre103 : Stmt 103 :=
  .seq (addCopies 96 74 0 1)
  (.seq (loadNode103 77)
  (.seq (loadQBlock103 79)
  (.seq (liftStmtRS (by decide : 85 ≤ 103) emitLoadRoundOracle85)
  (.seq (zeroReg 74)
  (.seq (zeroReg 77)
        (zeroReg 79))))))

private theorem emitFFRoundPre103_spec {w : List OutSym} (n s : Nat) (hn : 6 ≤ n) (hs : s < ffR n)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 96 ρ)
    (h96 : ρ 96 = n) (h97 : ρ 97 = totalCopies n) (h98 : ρ 98 = roundOracleWires n) (h102 : ρ 102 = s) :
    Runs w emitFFRoundPre103 ρ pos ρ pos
      (lroCost n (ffTotalWires n) + ffR n * (16 * totalCopies n + 16 * roundOracleWires n + 60) +
        20 * ffTotalWires n + 2000 * (n + 1) ^ 2 + 4000)
      (encodeQuantumGates ((compile (ffTotalWires n) (ffRoundPreAG n s)).map (mapQGate (ffWireMap n) (ffWireMap_inj n)))) := by
  set m := n + (ffTotalWires n - n)
  have hm_eq : m = ffTotalWires n := by dsimp [m]; have := ffTotalWires_ge_n n; omega
  have s1 := addCopies_spec (w := w) 96 74 0 (by decide) (by decide) (by decide) 1 ρ pos (hz 0 (by decide))
  rw [h96, hz 74 (by decide), Nat.zero_add, Nat.one_mul] at s1
  set ρ1 := setR ρ 74 n
  have s2 := loadNode103_spec (w := w) 77 (by decide) (by decide) (by decide) (by decide) (by decide)
    n s ρ1 pos
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 0 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 2 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 77 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), h96])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), h102])
  set ρ2 := setR ρ1 77 (ffNode n s - n)
  have s3 := loadQBlock103_spec (w := w) 79 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) n s hs ρ2 pos
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 2 (by decide)])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 79 (by decide)])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h96])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h97])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h98])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h102])
  set ρ3 := setR ρ2 79 (ffQBlock n s - n)
  have hdisj : (ffNode n s - n) + (n + 2) ≤ ffQBlock n s - n := by
    have := ffNode_lt_ffQBlock n s hs; omega
  have hqm : (ffQBlock n s - n) + roundOracleWires n ≤ m := by
    have h1 := ffQBlock_end_le_ffExtWork n s hs
    have h2 := ffExtWork_end_le_total n
    omega
  have hMsm : (ffNode n s - n) + (n + 2) ≤ m := by omega
  have hSm : sweepS n ≤ m := by rw [hm_eq]; exact sweepS_le_ffTotalWires n
  have s4_lo := emitLoadRoundOracle85_spec (m := m) (w := w) n (ffNode n s - n) (ffQBlock n s - n)
    (fun i => ρ3 (liftRegRS (by decide : 85 ≤ 103) i)) pos
    (fun i hi => by
      dsimp [ρ3, ρ2, ρ1, liftRegRS]
      rw [setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega)]
      exact hz ⟨i.val, by omega⟩ (by dsimp; omega))
    (by dsimp [ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact setR_same _ 74 _)
    (by dsimp [ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide)]; exact hz 75 (by decide))
    (by dsimp [ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide)]; exact setR_same _ 77 _)
    (by dsimp [ρ3, ρ2, ρ1, liftRegRS]; exact setR_same _ 79 _)
    (by dsimp [ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide)]; exact hz 80 (by decide))
    (by dsimp [ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide)]; exact hz 81 (by decide))
    (by dsimp [ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide)]; exact hz 82 (by decide))
    (by dsimp [ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide)]; exact hz 83 (by decide))
    (by dsimp [ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide)]; exact hz 84 (by decide))
    (by dsimp [ρ3, ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide)]; exact hz 85 (by decide))
    hn hSm hMsm hqm (Or.inl hdisj)
  have s4 := runs_liftStmtFF (by decide : 85 ≤ 103) ρ3 _ s4_lo
  rw [patchLoFF_setR (by decide : 85 ≤ 103) ρ3 79 _] at s4
  set ρ4 := setR ρ3 79 ((ffQBlock n s - n) + roundOracleWires n)
  have z74 := zeroReg_spec (w := w) 74 n ρ4 pos
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same])
  set ρ5 := setR ρ4 74 0
  have z77 := zeroReg_spec (w := w) 77 (ffNode n s - n) ρ5 pos
    (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same])
  set ρ6 := setR ρ5 77 0
  have z79 := zeroReg_spec (w := w) 79 ((ffQBlock n s - n) + roundOracleWires n) ρ6 pos
    (by dsimp [ρ6, ρ5, ρ4]; rw [setR104_ne (by decide), setR104_ne (by decide), setR_same])
  have hEq : setR ρ6 79 0 = ρ := by
    funext i
    by_cases h79 : i.val = 79
    · have : i = 79 := Fin.ext h79; subst this; rw [setR_same, hz 79 (by decide)]
    · rw [setR104_ne (r := 79) h79]; dsimp [ρ6]
      by_cases h77 : i.val = 77
      · have : i = 77 := Fin.ext h77; subst this; rw [setR_same, hz 77 (by decide)]
      · rw [setR104_ne (r := 77) h77]; dsimp [ρ5]
        by_cases h74 : i.val = 74
        · have : i = 74 := Fin.ext h74; subst this; rw [setR_same, hz 74 (by decide)]
        · dsimp [ρ4, ρ3, ρ2, ρ1]
          rw [setR104_ne (r := 74) h74, setR104_ne (r := 79) h79, setR104_ne (r := 79) h79,
              setR104_ne (r := 77) h77, setR104_ne (r := 74) h74]
  rw [hEq] at z79
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq z74 (runs_seq z77 z79)))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [← ffRoundPreAG_mapped n s hs] at hseq
  refine runs_mono ?_ hseq
  have hP2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
  have hlr : lroCost n m = lroCost n (ffTotalWires n) := by rw [hm_eq]
  have hs_le : s ≤ 2 * n + 6 := by have := ffR_eq n; omega
  have hs_mul : s * (16 * n + 116) ≤ (2 * n + 6) * (16 * n + 116) := Nat.mul_le_mul_right _ hs_le
  change _ ≤ _
  unfold lroCost at hlr ⊢
  rw [← hlr, hP2]
  grind

/-- Emit `ffRoundQ n s hs` mapped by `ffWireMap n`, preserving all registers. -/
private def emitFFRoundQ103 : Stmt 103 :=
  .seq (addCopies 96 63 0 1)
  (.seq (loadQBlock103 53)
  (.seq (liftStmtRS (by decide : 65 ≤ 103) emitRoundOracleAdvance65)
  (.seq (zeroReg 53)
        (zeroReg 63))))

private theorem emitFFRoundQ103_spec {w : List OutSym} (n s : Nat) (hs : s < ffR n)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 96 ρ)
    (h96 : ρ 96 = n) (h97 : ρ 97 = totalCopies n) (h98 : ρ 98 = roundOracleWires n) (h102 : ρ 102 = s) :
    Runs w emitFFRoundQ103 ρ pos ρ pos
      (roundOracleCost n (ffTotalWires n) + ffR n * (16 * totalCopies n + 16 * roundOracleWires n + 60) +
        10 * ffTotalWires n + 1600 * (n + 1) ^ 2 + 3000)
      (encodeQuantumGates ((ffRoundQ n s hs).map (mapQGate (ffWireMap n) (ffWireMap_inj n)))) := by
  set m := n + (ffTotalWires n - n)
  have hm_eq : m = ffTotalWires n := by dsimp [m]; have := ffTotalWires_ge_n n; omega
  have s1 := addCopies_spec (w := w) 96 63 0 (by decide) (by decide) (by decide) 1 ρ pos (hz 0 (by decide))
  rw [h96, hz 63 (by decide), Nat.zero_add, Nat.one_mul] at s1
  set ρ1 := setR ρ 63 n
  have s2 := loadQBlock103_spec (w := w) 53 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) n s hs ρ1 pos
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 0 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 2 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 53 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), h96])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), h97])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), h98])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), h102])
  set ρ2 := setR ρ1 53 (ffQBlock n s - n)
  have hqm : (ffQBlock n s - n) + roundOracleWires n ≤ m := by
    have h1 := ffQBlock_end_le_ffExtWork n s hs
    have h2 := ffExtWork_end_le_total n
    omega
  have s3_lo := emitRoundOracleAdvance65_spec (m := m) (w := w) n (ffQBlock n s - n)
    (fun i => ρ2 (liftRegRS (by decide : 65 ≤ 103) i)) pos
    (fun i hi => by
      dsimp [ρ2, ρ1, liftRegRS]
      rw [setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega)]
      exact hz ⟨i.val, by omega⟩ (by dsimp; omega))
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact hz 50 (by decide))
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact hz 51 (by decide))
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact hz 52 (by decide))
    (by dsimp [ρ2, ρ1, liftRegRS]; exact setR_same _ 53 _)
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact hz 54 (by decide))
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact hz 55 (by decide))
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact hz 56 (by decide))
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact hz 57 (by decide))
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact hz 58 (by decide))
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact hz 59 (by decide))
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact hz 60 (by decide))
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact hz 61 (by decide))
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact hz 62 (by decide))
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide)]; exact setR_same _ 63 _)
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact hz 64 (by decide))
    (by dsimp [ρ2, ρ1, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact hz 65 (by decide))
    hqm
  have s3 := runs_liftStmtFF (by decide : 65 ≤ 103) ρ2 _ s3_lo
  rw [patchLoFF_setR (by decide : 65 ≤ 103) ρ2 53 _] at s3
  set ρ3 := setR ρ2 53 ((ffQBlock n s - n) + roundOracleWires n)
  have z53 := zeroReg_spec (w := w) 53 ((ffQBlock n s - n) + roundOracleWires n) ρ3 pos
    (by dsimp [ρ3]; rw [setR_same])
  set ρ4 := setR ρ3 53 0
  have z63 := zeroReg_spec (w := w) 63 n ρ4 pos
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same])
  have hEq : setR ρ4 63 0 = ρ := by
    funext i
    by_cases h63 : i.val = 63
    · have : i = 63 := Fin.ext h63; subst this; rw [setR_same, hz 63 (by decide)]
    · rw [setR104_ne (r := 63) h63]; dsimp [ρ4]
      by_cases h53 : i.val = 53
      · have : i = 53 := Fin.ext h53; subst this; rw [setR_same, hz 53 (by decide)]
      · dsimp [ρ3, ρ2, ρ1]
        rw [setR104_ne (r := 53) h53, setR104_ne (r := 53) h53, setR104_ne (r := 53) h53,
            setR104_ne (r := 63) h63]
  rw [hEq] at z63
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq z53 z63)))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [← ffRoundQ_mapQGate_ffWireMap n s hs] at hseq
  refine runs_mono ?_ hseq
  have hro : roundOracleCost n m = roundOracleCost n (ffTotalWires n) := by rw [hm_eq]
  have hP2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
  rw [hro, hP2]; grind

/-- Load `ffDReg n s - n` into zero register `dst` (using zero scratch `0, 1, 2`). -/
private def loadDReg103 (dst : Fin 104) : Stmt 103 :=
  .seq (addQuad103 96 dst 0 1 2 4 36 80)
  (.seq (addLin 96 1 0 1 5)
  (.seq (addProd103 102 1 dst 2 0)
        (zeroReg 1)))

private theorem loadDReg103_spec {w : List OutSym} (dst : Fin 104)
    (hd0 : dst ≠ 0) (hd1 : dst ≠ 1) (hd2 : dst ≠ 2) (hd96 : dst ≠ 96) (hd102 : dst ≠ 102)
    (n s : Nat) (ρ : Regs 103) (pos : Nat)
    (h0 : ρ 0 = 0) (h1 : ρ 1 = 0) (h2 : ρ 2 = 0) (hd : ρ dst = 0)
    (h96 : ρ 96 = n) (h102 : ρ 102 = s) :
    Runs w (loadDReg103 dst) ρ pos (setR ρ dst (ffDReg n s - n)) pos
      (s * (16 * n + 116) + 1500 * (n + 1) ^ 2 + 2000) [] := by
  have s1 := addQuad103_spec (w := w) 96 dst 0 1 2
    hd96.symm (by decide) (by decide) (by decide) hd0 hd1 hd2 (by decide) (by decide) (by decide)
    4 36 80 n ρ pos h96 h0 h1 h2
  rw [hd, Nat.zero_add] at s1
  set ρ1 := setR ρ dst ((4 * n + 36) * n + 80)
  have h1_0 : ρ1 0 = 0 := by dsimp [ρ1]; rw [setR_other _ _ hd0.symm, h0]
  have h1_1 : ρ1 1 = 0 := by dsimp [ρ1]; rw [setR_other _ _ hd1.symm, h1]
  have h1_96 : ρ1 96 = n := by dsimp [ρ1]; rw [setR_other _ _ hd96.symm, h96]
  have s2 := addLin_spec (w := w) 96 1 0 (by decide) (by decide) (by decide) 1 5 ρ1 pos h1_0
  rw [h1_96, h1_1, Nat.zero_add, Nat.one_mul] at s2
  set ρ2 := setR ρ1 1 (n + 5)
  have h2_0 : ρ2 0 = 0 := by dsimp [ρ2]; rw [setR_other _ _ (by decide), h1_0]
  have h2_2 : ρ2 2 = 0 := by dsimp [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hd2.symm, h2]
  have h2_1 : ρ2 1 = n + 5 := by dsimp [ρ2]; rw [setR_same]
  have h2_102 : ρ2 102 = s := by
    dsimp [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hd102.symm, h102]
  have h2_dst : ρ2 dst = (4 * n + 36) * n + 80 := by
    dsimp [ρ2, ρ1]; rw [setR_other _ _ hd1, setR_same]
  have s3 := addProd103_spec (w := w) 102 1 dst 2 0
    (by decide) (by decide) (by decide) (by decide) hd2.symm hd1.symm (by decide) hd0
    ρ2 pos h2_2 h2_0
  rw [h2_102, h2_1, h2_dst] at s3
  set ρ3 := setR ρ2 dst ((4 * n + 36) * n + 80 + s * (n + 5))
  have h3_1 : ρ3 1 = n + 5 := by dsimp [ρ3]; rw [setR_other _ _ hd1.symm, h2_1]
  have s4 := zeroReg_spec (w := w) 1 (n + 5) ρ3 pos h3_1
  have hEq : setR ρ3 1 0 = setR ρ dst (ffDReg n s - n) := by
    funext i
    by_cases hi1 : i = 1
    · subst hi1; rw [setR_same, setR_other _ _ hd1.symm, h1]
    · rw [setR_other _ _ hi1]; dsimp [ρ3]
      by_cases hid : i = dst
      · subst hid; rw [setR_same, setR_same, ffDReg_sub]
      · dsimp [ρ2, ρ1]; rw [setR_other _ _ hid, setR_other _ _ hi1, setR_other _ _ hid, setR_other _ _ hid]
  rw [hEq] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have hP2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
  rw [hP2]; grind

private theorem ffRf_end_le_ffQBlockBase (n s : Nat) (hs : s < ffR n) :
    (ffRf n s - n) + totalCopies n ≤ ffQBlockBase n - n := by
  have h1 := ffRf_sub n s
  have h2 := ffQBlockBase_sub n
  have h3 := ffRfBase_sub n
  have hmul : (s + 1) * totalCopies n ≤ ffR n * totalCopies n :=
    Nat.mul_le_mul_right _ (by omega)
  have hadd : s * totalCopies n + totalCopies n = (s + 1) * totalCopies n := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem ffDReg_end_le_ffRf (n s : Nat) (hs : s < ffR n) :
    (ffDReg n s - n) + (n + 5) ≤ ffRf n s - n := by
  have h1 := ffDReg_sub n s
  have h2 := ffRf_sub n s
  have hr := ffR_eq n
  have hsm : s * (n + 5) ≤ (2 * n + 6) * (n + 5) := Nat.mul_le_mul_right _ (by omega)
  have hq : ((4 * n + 36) * n + 80) + (2 * n + 6) * (n + 5) + (n + 5) ≤ (6 * n + 55) * n + 126 := by grind
  omega


/-- Load the 6 arguments of `emitExtractDivisor95` into registers 79..84. -/
private def loadExtArgs103 : Stmt 103 :=
  .seq (addCopies 96 79 0 1)
  (.seq (loadNode103 80)
  (.seq (loadQBlock103 81)
  (.seq (loadDReg103 82)
  (.seq (addQuad103 96 83 0 1 2 6 55 126)
  (.seq (addProd103 102 97 83 1 0)
        (addCopies 99 84 0 1))))))

private theorem loadExtArgs103_spec {w : List OutSym} (n s : Nat) (hs : s < ffR n)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 96 ρ)
    (h96 : ρ 96 = n) (h97 : ρ 97 = totalCopies n) (h98 : ρ 98 = roundOracleWires n)
    (h99 : ρ 99 = ffExtWork n - n) (h102 : ρ 102 = s) :
    Runs w loadExtArgs103 ρ pos
      (setR (setR (setR (setR (setR (setR ρ 79 n) 80 (ffNode n s - n))
        81 (ffQBlock n s - n)) 82 (ffDReg n s - n)) 83 (ffRf n s - n)) 84 (ffExtWork n - n))
      pos
      (ffR n * (32 * totalCopies n + 16 * roundOracleWires n + 100) + 16 * ffTotalWires n + 5000 * (n + 1) ^ 2 + 6000)
      [] := by
  have s1 := addCopies_spec (w := w) 96 79 0 (by decide) (by decide) (by decide) 1 ρ pos (hz 0 (by decide))
  rw [h96, hz 79 (by decide), Nat.zero_add, Nat.one_mul] at s1
  set ρ1 := setR ρ 79 n
  have s2 := loadNode103_spec (w := w) 80 (by decide) (by decide) (by decide) (by decide) (by decide) n s ρ1 pos
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 0 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 2 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 80 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), h96])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), h102])
  set ρ2 := setR ρ1 80 (ffNode n s - n)
  have s3 := loadQBlock103_spec (w := w) 81 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) n s hs ρ2 pos
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 2 (by decide)])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 81 (by decide)])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h96])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h97])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h98])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h102])
  set ρ3 := setR ρ2 81 (ffQBlock n s - n)
  have s4 := loadDReg103_spec (w := w) 82 (by decide) (by decide) (by decide) (by decide) (by decide) n s ρ3 pos
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 2 (by decide)])
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 82 (by decide)])
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h96])
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h102])
  set ρ4 := setR ρ3 82 (ffDReg n s - n)
  have s5 := addQuad103_spec (w := w) 96 83 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 6 55 126 n ρ4 pos
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h96])
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 2 (by decide)])
  rw [show ρ4 83 = 0 by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 83 (by decide)],
      Nat.zero_add] at s5
  set ρ5a := setR ρ4 83 ((6 * n + 55) * n + 126)
  have s6 := addProd103_spec (w := w) 102 97 83 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ5a pos
    (by dsimp [ρ5a, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ5a, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
  rw [show ρ5a 102 = s by dsimp [ρ5a, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h102],
      show ρ5a 97 = totalCopies n by dsimp [ρ5a, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h97],
      show ρ5a 83 = (6 * n + 55) * n + 126 by dsimp [ρ5a]; rw [setR_same],
      ← ffRf_sub n s] at s6
  have h5_eq : setR ρ5a 83 (ffRf n s - n) = setR ρ4 83 (ffRf n s - n) := by
    funext i; by_cases hi : i = 83
    · subst hi; rw [setR_same, setR_same]
    · dsimp [ρ5a]; rw [setR_other _ _ hi, setR_other _ _ hi, setR_other _ _ hi]
  rw [h5_eq] at s6
  set ρ5 := setR ρ4 83 (ffRf n s - n)
  have s7 := addCopies_spec (w := w) 99 84 0 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
  rw [show ρ5 99 = ffExtWork n - n by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h99],
      show ρ5 84 = 0 by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 84 (by decide)],
      Nat.zero_add, Nat.one_mul] at s7
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have hs_le : s ≤ ffR n := by omega
  have hs_mul1 : s * (16 * n + 116) ≤ (2 * n + 6) * (16 * n + 116) := by
    have := ffR_eq n; exact Nat.mul_le_mul_right _ (by omega)
  have hs_mul2 : s * (16 * totalCopies n + 36) ≤ ffR n * (16 * totalCopies n + 36) :=
    Nat.mul_le_mul_right _ hs_le
  have hdist : ffR n * (32 * totalCopies n + 16 * roundOracleWires n + 100) =
      ffR n * (16 * totalCopies n + 16 * roundOracleWires n + 60) + ffR n * (16 * totalCopies n + 36) + 4 * ffR n := by
    grind
  have hP2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
  have hew_le : ffExtWork n - n ≤ ffTotalWires n := by have := ffExtWork_end_le_total n; omega
  have hq : n * (16 * (6 * n + 55) + 20) + 2 * ((2 * n + 6) * (16 * n + 116)) + 300 * n ≤ 2000 * ((n + 1) * (n + 1)) := by grind
  rw [hP2, hdist]; omega

/-- Zero registers 79..84. -/
private def zeroExtArgs103 : Stmt 103 :=
  .seq (zeroReg 79) (.seq (zeroReg 80) (.seq (zeroReg 81)
    (.seq (zeroReg 82) (.seq (zeroReg 83) (zeroReg 84)))))

private theorem zeroExtArgs103_spec {w : List OutSym} (v79 v80 v81 v82 v83 v84 : Nat)
    (ρ : Regs 103) (pos : Nat)
    (h79 : ρ 79 = v79) (h80 : ρ 80 = v80) (h81 : ρ 81 = v81)
    (h82 : ρ 82 = v82) (h83 : ρ 83 = v83) (h84 : ρ 84 = v84) :
    Runs w zeroExtArgs103 ρ pos
      (setR (setR (setR (setR (setR (setR ρ 79 0) 80 0) 81 0) 82 0) 83 0) 84 0)
      pos (6 * (v79 + v80 + v81 + v82 + v83 + v84) + 12) [] := by
  have z79 := zeroReg_spec (w := w) 79 v79 ρ pos h79
  have z80 := zeroReg_spec (w := w) 80 v80 (setR ρ 79 0) pos (by rw [setR104_ne (by decide), h80])
  have z81 := zeroReg_spec (w := w) 81 v81 (setR (setR ρ 79 0) 80 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), h81])
  have z82 := zeroReg_spec (w := w) 82 v82 (setR (setR (setR ρ 79 0) 80 0) 81 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h82])
  have z83 := zeroReg_spec (w := w) 83 v83 (setR (setR (setR (setR ρ 79 0) 80 0) 81 0) 82 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h83])
  have z84 := zeroReg_spec (w := w) 84 v84 (setR (setR (setR (setR (setR ρ 79 0) 80 0) 81 0) 82 0) 83 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h84])
  have hZ := runs_seq z79 (runs_seq z80 (runs_seq z81 (runs_seq z82 (runs_seq z83 z84))))
  simp only [List.nil_append] at hZ
  exact runs_mono (by omega) hZ

/-- Emit `extractDivisorG` for round `s` shifted by `- n`, preserving all registers. -/
private def emitFFRoundExt103 : Stmt 103 :=
  .seq loadExtArgs103
  (.seq (liftStmtRS (by decide : 95 ≤ 103) emitExtractDivisor95)
        zeroExtArgs103)

private theorem emitFFRoundExt103_spec {w : List OutSym} (n s : Nat) (hn : 6 ≤ n) (hs : s < ffR n)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 96 ρ)
    (h96 : ρ 96 = n) (h97 : ρ 97 = totalCopies n) (h98 : ρ 98 = roundOracleWires n)
    (h99 : ρ 99 = ffExtWork n - n) (h102 : ρ 102 = s) :
    Runs w emitFFRoundExt103 ρ pos ρ pos
      (extractDivisorCost n (ffTotalWires n) + ffR n * (32 * totalCopies n + 16 * roundOracleWires n + 100) +
        60 * ffTotalWires n + 5000 * (n + 1) ^ 2 + 10000)
      (encodeQuantumGates (compile (n + (ffTotalWires n - n))
        (extractDivisorG (ffNode n s - n) (ffQBlock n s - n) (ffDReg n s - n) (ffRf n s - n) n (ffExtWork n - n)))) := by
  set m := n + (ffTotalWires n - n)
  have hm_eq : m = ffTotalWires n := by dsimp [m]; have := ffTotalWires_ge_n n; omega
  have sLoad := loadExtArgs103_spec (w := w) n s hs ρ pos hz h96 h97 h98 h99 h102
  set ρ6 := setR (setR (setR (setR (setR (setR ρ 79 n) 80 (ffNode n s - n))
    81 (ffQBlock n s - n)) 82 (ffDReg n s - n)) 83 (ffRf n s - n)) 84 (ffExtWork n - n)
  have hSm : sweepS n ≤ m := by rw [hm_eq]; exact sweepS_le_ffTotalWires n
  have hnd_qb := ffNode_lt_ffQBlock n s hs
  have hqb_ew := ffQBlock_end_le_ffExtWork n s hs
  have hew_tot := ffExtWork_end_le_total n
  have hrf_qb := ffRf_end_le_ffQBlockBase n s hs
  have hdr_rf := ffDReg_end_le_ffRf n s hs
  have hqb_le : ffQBlockBase n - n ≤ ffQBlock n s - n := by rw [ffQBlock_sub]; omega
  have hMsm : (ffNode n s - n) + (n + 5) ≤ m := by omega
  have hOutm : (ffDReg n s - n) + (n + 5) ≤ m := by omega
  have hrfm : (ffRf n s - n) + totalCopies n ≤ m := by omega
  have hqm : (ffQBlock n s - n) + roundOracleWires n ≤ m := by omega
  have hpm : (ffExtWork n - n) + extractWorkSize n ≤ m := by omega
  have h6_z : ∀ i : Fin 96, (i.val < 79 ∨ 85 ≤ i.val) → ρ6 (liftRegRS (by decide : 95 ≤ 103) i) = 0 := fun i hi => by
    dsimp [ρ6, liftRegRS]
    rw [setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega),
        setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega)]
    exact hz ⟨i.val, by omega⟩ (by dsimp; omega)
  have s8_lo := emitExtractDivisor95_spec (m := m) (w := w)
    n (ffNode n s - n) (ffQBlock n s - n) (ffDReg n s - n) (ffRf n s - n) (ffExtWork n - n)
    (fun i => ρ6 (liftRegRS (by decide : 95 ≤ 103) i)) pos
    (fun i hi => h6_z i (Or.inl hi))
    (by dsimp [ρ6, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide)]; exact setR_same _ 79 _)
    (by dsimp [ρ6, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide)]; exact setR_same _ 80 _)
    (by dsimp [ρ6, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide)]; exact setR_same _ 81 _)
    (by dsimp [ρ6, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide)]; exact setR_same _ 82 _)
    (by dsimp [ρ6, liftRegRS]; rw [setR104_ne (by decide)]; exact setR_same _ 83 _)
    (by dsimp [ρ6, liftRegRS]; exact setR_same _ 84 _)
    (h6_z 85 (Or.inr (by decide))) (h6_z 86 (Or.inr (by decide))) (h6_z 87 (Or.inr (by decide)))
    (h6_z 88 (Or.inr (by decide))) (h6_z 89 (Or.inr (by decide))) (h6_z 90 (Or.inr (by decide)))
    (h6_z 91 (Or.inr (by decide))) (h6_z 92 (Or.inr (by decide))) (h6_z 93 (Or.inr (by decide)))
    (h6_z 94 (Or.inr (by decide))) (h6_z 95 (Or.inr (by decide)))
    hn hSm hMsm hOutm hrfm hqm hpm
    (Or.inr hdr_rf) (Or.inl (by omega)) (Or.inl hqb_ew) (Or.inl (by omega)) (Or.inl (by omega))
  have s8 := runs_liftStmtFF (by decide : 95 ≤ 103) ρ6 _ s8_lo
  rw [patchLoFF_setR2 (by decide : 95 ≤ 103) ρ6 81 83 _ _] at s8
  set ρ7 := setR (setR ρ6 (liftRegRS (by decide : 95 ≤ 103) 81) ((ffQBlock n s - n) + roundOracleWires n))
    (liftRegRS (by decide : 95 ≤ 103) 83) ((ffRf n s - n) + totalCopies n)
  have sZero := zeroExtArgs103_spec (w := w) n (ffNode n s - n)
    ((ffQBlock n s - n) + roundOracleWires n) (ffDReg n s - n)
    ((ffRf n s - n) + totalCopies n) (ffExtWork n - n) ρ7 pos
    (by dsimp [ρ7, ρ6, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same])
    (by dsimp [ρ7, ρ6, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same])
    (by dsimp [ρ7, liftRegRS]; rw [setR104_ne (by decide)]; exact setR_same _ 81 _)
    (by dsimp [ρ7, ρ6, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same])
    (by dsimp [ρ7, liftRegRS]; exact setR_same _ 83 _)
    (by dsimp [ρ7, ρ6, liftRegRS]; rw [setR104_ne (by decide), setR104_ne (by decide), setR_same])
  have hEq : setR (setR (setR (setR (setR (setR ρ7 79 0) 80 0) 81 0) 82 0) 83 0) 84 0 = ρ := by
    funext i
    by_cases hlt : i.val < 79
    · dsimp [ρ7, ρ6, liftRegRS]
      rw [setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
          setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega),
          setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
          setR104_ne (by omega), setR104_ne (by omega)]
    · by_cases hgt : 84 < i.val
      · dsimp [ρ7, ρ6, liftRegRS]
        rw [setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
            setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega),
            setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
            setR104_ne (by omega), setR104_ne (by omega)]
      · rw [hz i (by omega)]
        have hval : i.val = 79 ∨ i.val = 80 ∨ i.val = 81 ∨ i.val = 82 ∨ i.val = 83 ∨ i.val = 84 := by omega
        rcases hval with h | h | h | h | h | h <;> (simp [setR, Fin.ext_iff, h]; try omega)
  rw [hEq] at sZero
  have hseq := runs_seq sLoad (runs_seq s8 sZero)
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  have hex : extractDivisorCost n m = extractDivisorCost n (ffTotalWires n) := by rw [hm_eq]
  rw [hex]; omega

/-- Load the first 6 arguments (registers 50..55) of `emitBfsStepDiv61`. -/
private def loadBfsArgsA103 : Stmt 103 :=
  .seq (addLin 96 50 0 2 11)
  (.seq (loadDReg103 51)
  (.seq (addQuad103 96 52 0 1 2 6 52 110)
  (.seq (addQuad103 96 53 0 1 2 6 53 115)
  (.seq (addQuad103 96 54 0 1 2 6 53 116)
  (.seq (addQuad103 96 55 0 1 2 4 34 74)
        (addCopies 102 55 0 1))))))

private theorem loadBfsArgsA103_spec {w : List OutSym} (n s : Nat) (hs : s < ffR n)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 96 ρ)
    (h96 : ρ 96 = n) (h102 : ρ 102 = s) :
    Runs w loadBfsArgsA103 ρ pos
      (setR (setR (setR (setR (setR (setR ρ 50 (ffNodesBase n - n))
        51 (ffDReg n s - n)) 52 (ffQTmp n - n)) 53 (ffZBit n - n))
        54 (ffFireBit n - n)) 55 (ffDoSplit n s - n))
      pos (6000 * (n + 1) ^ 2 + 6000) [] := by
  have s50 := addLin_spec (w := w) 96 50 0 (by decide) (by decide) (by decide) 2 11 ρ pos (hz 0 (by decide))
  rw [h96, hz 50 (by decide), Nat.zero_add, ← ffNodesBase_sub n] at s50
  set ρ1 := setR ρ 50 (ffNodesBase n - n)
  have s51 := loadDReg103_spec (w := w) 51 (by decide) (by decide) (by decide) (by decide) (by decide) n s ρ1 pos
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 0 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 2 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 51 (by decide)])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), h96])
    (by dsimp [ρ1]; rw [setR104_ne (by decide), h102])
  set ρ2 := setR ρ1 51 (ffDReg n s - n)
  have s52 := addQuad103_spec (w := w) 96 52 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 6 52 110 n ρ2 pos
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h96])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 2 (by decide)])
  rw [show ρ2 52 = 0 by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 52 (by decide)],
      Nat.zero_add, ← ffQTmp_sub n] at s52
  set ρ3 := setR ρ2 52 (ffQTmp n - n)
  have s53 := addQuad103_spec (w := w) 96 53 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 6 53 115 n ρ3 pos
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h96])
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 2 (by decide)])
  rw [show ρ3 53 = 0 by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 53 (by decide)],
      Nat.zero_add, ← ffZBit_sub n] at s53
  set ρ4 := setR ρ3 53 (ffZBit n - n)
  have s54 := addQuad103_spec (w := w) 96 54 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 6 53 116 n ρ4 pos
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h96])
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 2 (by decide)])
  rw [show ρ4 54 = 0 by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 54 (by decide)],
      Nat.zero_add, ← ffFireBit_sub n] at s54
  set ρ5 := setR ρ4 54 (ffFireBit n - n)
  have s55a := addQuad103_spec (w := w) 96 55 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 4 34 74 n ρ5 pos
    (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h96])
    (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
    (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 2 (by decide)])
  rw [show ρ5 55 = 0 by dsimp [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 55 (by decide)],
      Nat.zero_add] at s55a
  set ρ6a := setR ρ5 55 ((4 * n + 34) * n + 74)
  have s55b := addCopies_spec (w := w) 102 55 0 (by decide) (by decide) (by decide) 1 ρ6a pos
    (by dsimp [ρ6a, ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
  rw [show ρ6a 102 = s by dsimp [ρ6a, ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h102],
      show ρ6a 55 = (4 * n + 34) * n + 74 by dsimp [ρ6a]; rw [setR_same],
      Nat.one_mul, ← ffDoSplit_sub n s] at s55b
  have h6_eq : setR ρ6a 55 (ffDoSplit n s - n) = setR ρ5 55 (ffDoSplit n s - n) := by
    funext i; by_cases hi : i = 55
    · subst hi; rw [setR_same, setR_same]
    · dsimp [ρ6a]; rw [setR_other _ _ hi, setR_other _ _ hi, setR_other _ _ hi]
  rw [h6_eq] at s55b
  have hseq := runs_seq s50 (runs_seq s51 (runs_seq s52 (runs_seq s53 (runs_seq s54 (runs_seq s55a s55b)))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have hs_le : s ≤ 2 * n + 6 := by have := ffR_eq n; omega
  have hs_m1 : s * (16 * n + 116) ≤ (2 * n + 6) * (16 * n + 116) := Nat.mul_le_mul_right _ hs_le
  have hP2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
  rw [hP2]
  have hq : n * (16 * (6 * n + 52) + 20) + n * (16 * (6 * n + 53) + 20) + n * (16 * (6 * n + 53) + 20) +
      n * (16 * (4 * n + 34) + 20) + (2 * n + 6) * (16 * n + 116) + 700 * n ≤
      4500 * ((n + 1) * (n + 1)) := by grind
  omega

/-- Load the remaining 5 arguments (registers 56..60) of `emitBfsStepDiv61`. -/
private def loadBfsArgsB103 : Stmt 103 :=
  .seq (addQuad103 96 56 0 1 2 2 19 46)
  (.seq (addLin 96 1 0 1 4)
  (.seq (addProd103 102 1 56 2 0)
  (.seq (zeroReg 1)
  (.seq (addCopies 56 57 0 1)
  (.seq (addLin 96 57 0 1 4)
  (.seq (addCopies 100 58 0 1)
  (.seq (addLin 96 59 0 1 4)
        (addCopies 102 60 0 1))))))))

private theorem loadBfsArgsB103_spec {w : List OutSym} (n s : Nat) (hs : s < ffR n)
    (ρ6 : Regs 103) (pos : Nat)
    (hlo : ∀ i : Fin 104, i.val < 50 → ρ6 i = 0)
    (h56 : ρ6 56 = 0) (h57 : ρ6 57 = 0) (h58 : ρ6 58 = 0) (h59 : ρ6 59 = 0) (h60 : ρ6 60 = 0)
    (h96 : ρ6 96 = n) (h100 : ρ6 100 = ffSubWork n - n) (h102 : ρ6 102 = s) :
    Runs w loadBfsArgsB103 ρ6 pos
      (setR (setR (setR (setR (setR ρ6 56 (ffOh n s - n))
        57 (ffOh n (s + 1) - n)) 58 (ffSubWork n - n)) 59 (n + 4)) 60 s)
      pos (32 * ffTotalWires n + 3500 * (n + 1) ^ 2 + 4000) [] := by
  have s56a := addQuad103_spec (w := w) 96 56 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 2 19 46 n ρ6 pos
    h96 (hlo 0 (by decide)) (hlo 1 (by decide)) (hlo 2 (by decide))
  rw [h56, Nat.zero_add] at s56a
  set ρ7a := setR ρ6 56 ((2 * n + 19) * n + 46)
  have s56b := addLin_spec (w := w) 96 1 0 (by decide) (by decide) (by decide) 1 4 ρ7a pos
    (by dsimp [ρ7a]; rw [setR104_ne (by decide), hlo 0 (by decide)])
  rw [show ρ7a 96 = n by dsimp [ρ7a]; rw [setR104_ne (by decide), h96],
      show ρ7a 1 = 0 by dsimp [ρ7a]; rw [setR104_ne (by decide), hlo 1 (by decide)],
      Nat.zero_add, Nat.one_mul] at s56b
  set ρ7b := setR ρ7a 1 (n + 4)
  have s56c := addProd103_spec (w := w) 102 1 56 2 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ7b pos
    (by dsimp [ρ7b, ρ7a]; rw [setR104_ne (by decide), setR104_ne (by decide), hlo 2 (by decide)])
    (by dsimp [ρ7b, ρ7a]; rw [setR104_ne (by decide), setR104_ne (by decide), hlo 0 (by decide)])
  rw [show ρ7b 102 = s by dsimp [ρ7b, ρ7a]; rw [setR104_ne (by decide), setR104_ne (by decide), h102],
      show ρ7b 1 = n + 4 by dsimp [ρ7b]; rw [setR_same],
      show ρ7b 56 = (2 * n + 19) * n + 46 by dsimp [ρ7b, ρ7a]; rw [setR104_ne (by decide), setR_same],
      ← ffOh_sub n s] at s56c
  set ρ7c := setR ρ7b 56 (ffOh n s - n)
  have s56d := zeroReg_spec (w := w) 1 (n + 4) ρ7c pos
    (by dsimp [ρ7c, ρ7b]; rw [setR104_ne (by decide), setR_same])
  have h7_eq : setR ρ7c 1 0 = setR ρ6 56 (ffOh n s - n) := by
    funext i
    by_cases hi1 : i = 1
    · subst hi1; rw [setR_same, setR_other _ _ (by decide), hlo 1 (by decide)]
    · rw [setR_other _ _ hi1]; dsimp [ρ7c]
      by_cases hi56 : i = 56
      · subst hi56; rw [setR_same, setR_same]
      · dsimp [ρ7b, ρ7a]; rw [setR_other _ _ hi56, setR_other _ _ hi1, setR_other _ _ hi56, setR_other _ _ hi56]
  rw [h7_eq] at s56d
  set ρ7 := setR ρ6 56 (ffOh n s - n)
  have s57a := addCopies_spec (w := w) 56 57 0 (by decide) (by decide) (by decide) 1 ρ7 pos
    (by dsimp [ρ7]; rw [setR104_ne (by decide), hlo 0 (by decide)])
  rw [show ρ7 56 = ffOh n s - n by dsimp [ρ7]; rw [setR_same],
      show ρ7 57 = 0 by dsimp [ρ7]; rw [setR104_ne (by decide), h57],
      Nat.zero_add, Nat.one_mul] at s57a
  set ρ8a := setR ρ7 57 (ffOh n s - n)
  have s57b := addLin_spec (w := w) 96 57 0 (by decide) (by decide) (by decide) 1 4 ρ8a pos
    (by dsimp [ρ8a, ρ7]; rw [setR104_ne (by decide), setR104_ne (by decide), hlo 0 (by decide)])
  rw [show ρ8a 96 = n by dsimp [ρ8a, ρ7]; rw [setR104_ne (by decide), setR104_ne (by decide), h96],
      show ρ8a 57 = ffOh n s - n by dsimp [ρ8a]; rw [setR_same],
      Nat.one_mul] at s57b
  have hoh_succ : (ffOh n s - n) + (n + 4) = ffOh n (s + 1) - n := by rw [ffOh_sub, ffOh_sub]; grind
  have h8_eq : setR ρ8a 57 ((ffOh n s - n) + n + 4) = setR ρ7 57 (ffOh n (s + 1) - n) := by
    funext i; by_cases hi : i = 57
    · subst hi; rw [setR_same, setR_same]; omega
    · dsimp [ρ8a]; rw [setR_other _ _ hi, setR_other _ _ hi, setR_other _ _ hi]
  rw [h8_eq] at s57b
  set ρ8 := setR ρ7 57 (ffOh n (s + 1) - n)
  have s58 := addCopies_spec (w := w) 100 58 0 (by decide) (by decide) (by decide) 1 ρ8 pos
    (by dsimp [ρ8, ρ7]; rw [setR104_ne (by decide), setR104_ne (by decide), hlo 0 (by decide)])
  rw [show ρ8 100 = ffSubWork n - n by dsimp [ρ8, ρ7]; rw [setR104_ne (by decide), setR104_ne (by decide), h100],
      show ρ8 58 = 0 by dsimp [ρ8, ρ7]; rw [setR104_ne (by decide), setR104_ne (by decide), h58],
      Nat.zero_add, Nat.one_mul] at s58
  set ρ9 := setR ρ8 58 (ffSubWork n - n)
  have s59 := addLin_spec (w := w) 96 59 0 (by decide) (by decide) (by decide) 1 4 ρ9 pos
    (by dsimp [ρ9, ρ8, ρ7]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hlo 0 (by decide)])
  rw [show ρ9 96 = n by dsimp [ρ9, ρ8, ρ7]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h96],
      show ρ9 59 = 0 by dsimp [ρ9, ρ8, ρ7]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h59],
      Nat.zero_add, Nat.one_mul] at s59
  set ρ10 := setR ρ9 59 (n + 4)
  have s60 := addCopies_spec (w := w) 102 60 0 (by decide) (by decide) (by decide) 1 ρ10 pos
    (by dsimp [ρ10, ρ9, ρ8, ρ7]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hlo 0 (by decide)])
  rw [show ρ10 102 = s by dsimp [ρ10, ρ9, ρ8, ρ7]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h102],
      show ρ10 60 = 0 by dsimp [ρ10, ρ9, ρ8, ρ7]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h60],
      Nat.zero_add, Nat.one_mul] at s60
  have hseq := runs_seq s56a (runs_seq s56b (runs_seq s56c (runs_seq s56d (runs_seq s57a
    (runs_seq s57b (runs_seq s58 (runs_seq s59 s60)))))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have hsw_le : ffSubWork n - n ≤ ffTotalWires n := by have := ffTotalWires_sub n; omega
  have hoh_le : ffOh n s - n ≤ ffTotalWires n := by
    have h1 := ffOh_sub n s; have h2 := ffDoSplit_sub n s; have h3 := ffDReg_sub n s
    have h4 := ffRfBase_sub n; have h5 := ffQBlockBase_sub n; have h6 := ffExtWork_sub n
    have h7 := ffSubWork_sub n; have h8 := ffTotalWires_sub n; have := ffR_eq n
    have : s * (n + 4) ≤ (2 * n + 6) * (n + 4) := Nat.mul_le_mul_right _ (by omega)
    grind
  have hs_le : s ≤ 2 * n + 6 := by have := ffR_eq n; omega
  have hs_m2 : s * (16 * (n + 4) + 36) ≤ (2 * n + 6) * (16 * (n + 4) + 36) := Nat.mul_le_mul_right _ hs_le
  have hP2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
  rw [hP2]
  have hq : n * (16 * (2 * n + 19) + 20) + (2 * n + 6) * (16 * (n + 4) + 36) + 500 * n ≤
      3000 * ((n + 1) * (n + 1)) := by grind
  omega

/-- Zero registers 50..54. -/
private def zeroBfsArgsA103 : Stmt 103 :=
  .seq (zeroReg 50) (.seq (zeroReg 51) (.seq (zeroReg 52) (.seq (zeroReg 53) (zeroReg 54))))

private theorem zeroBfsArgsA103_spec {w : List OutSym} (v50 v51 v52 v53 v54 : Nat)
    (ρ : Regs 103) (pos : Nat)
    (h50 : ρ 50 = v50) (h51 : ρ 51 = v51) (h52 : ρ 52 = v52) (h53 : ρ 53 = v53) (h54 : ρ 54 = v54) :
    Runs w zeroBfsArgsA103 ρ pos
      (setR (setR (setR (setR (setR ρ 50 0) 51 0) 52 0) 53 0) 54 0)
      pos (6 * (v50 + v51 + v52 + v53 + v54) + 10) [] := by
  have z50 := zeroReg_spec (w := w) 50 v50 ρ pos h50
  have z51 := zeroReg_spec (w := w) 51 v51 (setR ρ 50 0) pos (by rw [setR104_ne (by decide), h51])
  have z52 := zeroReg_spec (w := w) 52 v52 (setR (setR ρ 50 0) 51 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), h52])
  have z53 := zeroReg_spec (w := w) 53 v53 (setR (setR (setR ρ 50 0) 51 0) 52 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h53])
  have z54 := zeroReg_spec (w := w) 54 v54 (setR (setR (setR (setR ρ 50 0) 51 0) 52 0) 53 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h54])
  have hZ := runs_seq z50 (runs_seq z51 (runs_seq z52 (runs_seq z53 z54)))
  simp only [List.nil_append] at hZ
  exact runs_mono (by omega) hZ

/-- Zero registers 55..60. -/
private def zeroBfsArgsB103 : Stmt 103 :=
  .seq (zeroReg 55) (.seq (zeroReg 56) (.seq (zeroReg 57) (.seq (zeroReg 58) (.seq (zeroReg 59) (zeroReg 60)))))

private theorem zeroBfsArgsB103_spec {w : List OutSym} (v55 v56 v57 v58 v59 v60 : Nat)
    (ρ : Regs 103) (pos : Nat)
    (h55 : ρ 55 = v55) (h56 : ρ 56 = v56) (h57 : ρ 57 = v57)
    (h58 : ρ 58 = v58) (h59 : ρ 59 = v59) (h60 : ρ 60 = v60) :
    Runs w zeroBfsArgsB103 ρ pos
      (setR (setR (setR (setR (setR (setR ρ 55 0) 56 0) 57 0) 58 0) 59 0) 60 0)
      pos (6 * (v55 + v56 + v57 + v58 + v59 + v60) + 12) [] := by
  have z55 := zeroReg_spec (w := w) 55 v55 ρ pos h55
  have z56 := zeroReg_spec (w := w) 56 v56 (setR ρ 55 0) pos (by rw [setR104_ne (by decide), h56])
  have z57 := zeroReg_spec (w := w) 57 v57 (setR (setR ρ 55 0) 56 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), h57])
  have z58 := zeroReg_spec (w := w) 58 v58 (setR (setR (setR ρ 55 0) 56 0) 57 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h58])
  have z59 := zeroReg_spec (w := w) 59 v59 (setR (setR (setR (setR ρ 55 0) 56 0) 57 0) 58 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h59])
  have z60 := zeroReg_spec (w := w) 60 v60 (setR (setR (setR (setR (setR ρ 55 0) 56 0) 57 0) 58 0) 59 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h60])
  have hZ := runs_seq z55 (runs_seq z56 (runs_seq z57 (runs_seq z58 (runs_seq z59 z60))))
  simp only [List.nil_append] at hZ
  exact runs_mono (by omega) hZ

/-- Emit `bfsStepDivG` for round `s` shifted by `- n`, preserving all registers. -/
private def emitFFRoundBfs103 : Stmt 103 :=
  .seq loadBfsArgsA103
  (.seq loadBfsArgsB103
  (.seq (liftStmtRS (by decide : 61 ≤ 103) emitBfsStepDiv61)
  (.seq zeroBfsArgsA103
        zeroBfsArgsB103)))

private theorem emitFFRoundBfs103_spec {w : List OutSym} (n s : Nat) (hs : s < ffR n)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 96 ρ)
    (h96 : ρ 96 = n) (h100 : ρ 100 = ffSubWork n - n) (h102 : ρ 102 = s) :
    Runs w emitFFRoundBfs103 ρ pos ρ pos
      (bfsStepDivCost (ffW n) (ffR n) (ffTotalWires n) + 120 * ffTotalWires n + 10000 * (n + 1) ^ 2 + 20000)
      (encodeQuantumGates (compile (n + (ffTotalWires n - n))
        (bfsStepDivG (ffNodesBase n - n) (ffDReg n s - n) (ffQTmp n - n) (ffZBit n - n) (ffFireBit n - n)
          (ffDoSplit n s - n) (ffOh n s - n) (ffOh n (s + 1) - n) (ffSubWork n - n) (ffW n) s))) := by
  set m := n + (ffTotalWires n - n)
  have hm_eq : m = ffTotalWires n := by dsimp [m]; have := ffTotalWires_ge_n n; omega
  have sLoadA := loadBfsArgsA103_spec (w := w) n s hs ρ pos hz h96 h102
  set ρ6 := setR (setR (setR (setR (setR (setR ρ 50 (ffNodesBase n - n))
    51 (ffDReg n s - n)) 52 (ffQTmp n - n)) 53 (ffZBit n - n))
    54 (ffFireBit n - n)) 55 (ffDoSplit n s - n)
  have hρ6_lo : ∀ i : Fin 104, i.val < 50 → ρ6 i = 0 := fun i hi => by
    dsimp [ρ6]
    rw [setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
        setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega)]
    exact hz i (by omega)
  have hρ6_hi : ∀ i : Fin 104, 56 ≤ i.val → ρ6 i = ρ i := fun i hi => by
    dsimp [ρ6]
    rw [setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
        setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega)]
  have sLoadB := loadBfsArgsB103_spec (w := w) n s hs ρ6 pos hρ6_lo
    (by rw [hρ6_hi 56 (by decide), hz 56 (by decide)])
    (by rw [hρ6_hi 57 (by decide), hz 57 (by decide)])
    (by rw [hρ6_hi 58 (by decide), hz 58 (by decide)])
    (by rw [hρ6_hi 59 (by decide), hz 59 (by decide)])
    (by rw [hρ6_hi 60 (by decide), hz 60 (by decide)])
    (by rw [hρ6_hi 96 (by decide), h96])
    (by rw [hρ6_hi 100 (by decide), h100])
    (by rw [hρ6_hi 102 (by decide), h102])
  set ρ11 := setR (setR (setR (setR (setR ρ6 56 (ffOh n s - n))
    57 (ffOh n (s + 1) - n)) 58 (ffSubWork n - n)) 59 (n + 4)) 60 s
  have h11_50 : ρ11 50 = ffNodesBase n - n := by dsimp [ρ11, ρ6]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h11_51 : ρ11 51 = ffDReg n s - n := by dsimp [ρ11, ρ6]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h11_52 : ρ11 52 = ffQTmp n - n := by dsimp [ρ11, ρ6]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h11_53 : ρ11 53 = ffZBit n - n := by dsimp [ρ11, ρ6]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h11_54 : ρ11 54 = ffFireBit n - n := by dsimp [ρ11, ρ6]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h11_55 : ρ11 55 = ffDoSplit n s - n := by dsimp [ρ11, ρ6]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h11_56 : ρ11 56 = ffOh n s - n := by dsimp [ρ11]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h11_57 : ρ11 57 = ffOh n (s + 1) - n := by dsimp [ρ11]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h11_58 : ρ11 58 = ffSubWork n - n := by dsimp [ρ11]; rw [setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h11_59 : ρ11 59 = ffW n := by dsimp [ρ11]; rw [setR104_ne (by decide), setR_same]
  have h11_60 : ρ11 60 = s := by dsimp [ρ11]; rw [setR_same]
  have hoh_succ : (ffOh n s - n) + (n + 4) = ffOh n (s + 1) - n := by rw [ffOh_sub, ffOh_sub]; grind
  have sBfs_lo := emitBfsStepDiv61_spec (m := m) (w := w)
    (fun i => ρ11 (liftRegRS (by decide : 61 ≤ 103) i)) pos
    (fun i hi => by
      rcases hi with hlt | hge
      · dsimp [ρ11, liftRegRS]
        rw [setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega),
            setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega)]
        exact hρ6_lo ⟨i.val, by omega⟩ (by dsimp; omega)
      · dsimp [ρ11, liftRegRS]
        rw [setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega),
            setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega), hρ6_hi ⟨i.val, by omega⟩ (by dsimp; omega)]
        exact hz ⟨i.val, by omega⟩ (by dsimp; omega))
    (by change 1 ≤ ρ11 59; rw [h11_59]; unfold ffW; omega)
    (by change ρ11 60 < 2 * ρ11 59 - 1; rw [h11_60, h11_59]; have := ffR_eq n; unfold ffW; omega)
    (by change ρ11 50 + (2 * ρ11 59 - 1) * (ρ11 59 + 1) ≤ ρ11 56
        rw [h11_50, h11_59, h11_56, ffNodesBase_sub, ffOh_sub]; unfold ffW; grind)
    (by change ρ11 56 + ρ11 59 ≤ ρ11 57
        rw [h11_56, h11_59, h11_57]; unfold ffW; omega)
    (by change ρ11 57 + ρ11 59 ≤ ρ11 55
        rw [h11_57, h11_59, h11_55, ffOh_sub, ffDoSplit_sub]; unfold ffW
        have hr := ffR_eq n
        have hsm : (s + 1) * (n + 4) ≤ (2 * n + 6) * (n + 4) := Nat.mul_le_mul_right _ (by omega)
        grind)
    (by change ρ11 55 + 1 ≤ ρ11 51
        rw [h11_55, h11_51, ffDoSplit_sub, ffDReg_sub]; have := ffR_eq n; grind)
    (by change ρ11 51 + (ρ11 59 + 1) ≤ ρ11 52
        rw [h11_51, h11_59, h11_52, ffDReg_sub, ffQTmp_sub]; unfold ffW
        have hr := ffR_eq n
        have hsm : s * (n + 5) ≤ (2 * n + 5) * (n + 5) := Nat.mul_le_mul_right _ (by omega)
        grind)
    (by change ρ11 52 + (ρ11 59 + 1) ≤ ρ11 53
        rw [h11_52, h11_59, h11_53, ffQTmp_sub, ffZBit_sub]; unfold ffW; grind)
    (by change ρ11 53 + 1 ≤ ρ11 54
        rw [h11_53, h11_54, ffZBit_sub, ffFireBit_sub]; omega)
    (by change ρ11 54 + 1 ≤ ρ11 58
        rw [h11_54, h11_58, ffFireBit_sub]
        have h1 := ffSubWork_sub n; have h2 := ffExtWork_sub n
        have h3 := ffQBlockBase_sub n; have h4 := ffRfBase_sub n; grind)
    (by change ρ11 58 + divQuotSize (ρ11 59) ≤ m
        rw [h11_58, h11_59]
        have ht := ffTotalWires_sub n
        have hdq : divQuotSize (ffW n) ≤ ffSubSize n := by unfold ffSubSize; omega
        omega)
  have sBfs := runs_liftStmtFF_preserve (by decide : 61 ≤ 103) sBfs_lo
  have hBfs_args : ρ11 (liftRegRS (by decide : 61 ≤ 103) 50) = ffNodesBase n - n ∧
      ρ11 (liftRegRS (by decide : 61 ≤ 103) 51) = ffDReg n s - n ∧
      ρ11 (liftRegRS (by decide : 61 ≤ 103) 52) = ffQTmp n - n ∧
      ρ11 (liftRegRS (by decide : 61 ≤ 103) 53) = ffZBit n - n ∧
      ρ11 (liftRegRS (by decide : 61 ≤ 103) 54) = ffFireBit n - n ∧
      ρ11 (liftRegRS (by decide : 61 ≤ 103) 55) = ffDoSplit n s - n ∧
      ρ11 (liftRegRS (by decide : 61 ≤ 103) 56) = ffOh n s - n ∧
      ρ11 (liftRegRS (by decide : 61 ≤ 103) 57) = ffOh n (s + 1) - n ∧
      ρ11 (liftRegRS (by decide : 61 ≤ 103) 58) = ffSubWork n - n ∧
      ρ11 (liftRegRS (by decide : 61 ≤ 103) 59) = ffW n ∧
      ρ11 (liftRegRS (by decide : 61 ≤ 103) 60) = s :=
    ⟨h11_50, h11_51, h11_52, h11_53, h11_54, h11_55, h11_56, h11_57, h11_58, h11_59, h11_60⟩
  rw [hBfs_args.1, hBfs_args.2.1, hBfs_args.2.2.1, hBfs_args.2.2.2.1, hBfs_args.2.2.2.2.1,
      hBfs_args.2.2.2.2.2.1, hBfs_args.2.2.2.2.2.2.1, hBfs_args.2.2.2.2.2.2.2.1,
      hBfs_args.2.2.2.2.2.2.2.2.1, hBfs_args.2.2.2.2.2.2.2.2.2.1, hBfs_args.2.2.2.2.2.2.2.2.2.2] at sBfs
  have sZeroA := zeroBfsArgsA103_spec (w := w) (ffNodesBase n - n) (ffDReg n s - n)
    (ffQTmp n - n) (ffZBit n - n) (ffFireBit n - n) ρ11 pos h11_50 h11_51 h11_52 h11_53 h11_54
  set τ5 := setR (setR (setR (setR (setR ρ11 50 0) 51 0) 52 0) 53 0) 54 0
  have sZeroB := zeroBfsArgsB103_spec (w := w) (ffDoSplit n s - n) (ffOh n s - n)
    (ffOh n (s + 1) - n) (ffSubWork n - n) (ffW n) s τ5 pos
    (by dsimp [τ5]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h11_55])
    (by dsimp [τ5]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h11_56])
    (by dsimp [τ5]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h11_57])
    (by dsimp [τ5]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h11_58])
    (by dsimp [τ5]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h11_59])
    (by dsimp [τ5]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h11_60])
  have hEq : setR (setR (setR (setR (setR (setR τ5 55 0) 56 0) 57 0) 58 0) 59 0) 60 0 = ρ := by
    funext i
    by_cases hlt : i.val < 50
    · dsimp [τ5, ρ11]
      rw [setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
          setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
          setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
          setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
          setR104_ne (by omega), hρ6_lo i hlt, hz i (by omega)]
    · by_cases hgt : 60 < i.val
      · dsimp [τ5, ρ11]
        rw [setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
            setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
            setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
            setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
            setR104_ne (by omega), hρ6_hi i (by omega)]
      · rw [hz i (by omega)]
        have hval : i.val = 50 ∨ i.val = 51 ∨ i.val = 52 ∨ i.val = 53 ∨ i.val = 54 ∨ i.val = 55 ∨
            i.val = 56 ∨ i.val = 57 ∨ i.val = 58 ∨ i.val = 59 ∨ i.val = 60 := by omega
        rcases hval with h | h | h | h | h | h | h | h | h | h | h <;> (dsimp [τ5]; simp [setR, Fin.ext_iff, h]; try omega)
  rw [hEq] at sZeroB
  have hseq := runs_seq sLoadA (runs_seq sLoadB (runs_seq sBfs (runs_seq sZeroA sZeroB)))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  have hbfs_mono : bfsStepDivCost (ffW n) s m ≤ bfsStepDivCost (ffW n) (ffR n) (ffTotalWires n) := by
    rw [hm_eq]; unfold bfsStepDivCost
    have : s * (16 * (ffW n + 1) + 20) ≤ ffR n * (16 * (ffW n + 1) + 20) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hsw_le : ffSubWork n - n ≤ ffTotalWires n := by have := ffTotalWires_sub n; omega
  have hnb_le : ffNodesBase n - n ≤ ffTotalWires n := by have := ffNode_lt_ffQBlock n 0 (by unfold ffR; omega); have := ffQBlock_end_le_ffExtWork n 0 (by unfold ffR; omega); have := ffExtWork_end_le_total n; rw [ffNodesBase_sub]; have := ffNode_sub n 0; grind
  have hdr_le : ffDReg n s - n ≤ ffTotalWires n := by have := ffDReg_end_le_ffRf n s hs; have := ffRf_end_le_ffQBlockBase n s hs; have := ffQBlock_end_le_ffExtWork n s hs; have := ffExtWork_end_le_total n; have : ffQBlockBase n - n ≤ ffQBlock n s - n := (by rw [ffQBlock_sub]; omega); grind
  have hqt_le : ffQTmp n - n ≤ ffTotalWires n := by rw [ffQTmp_sub]; have := ffRfBase_sub n; have := ffQBlockBase_sub n; have := ffExtWork_sub n; have := ffSubWork_sub n; have := ffTotalWires_sub n; grind
  have hzb_le : ffZBit n - n ≤ ffTotalWires n := by rw [ffZBit_sub]; have := ffRfBase_sub n; have := ffQBlockBase_sub n; have := ffExtWork_sub n; have := ffSubWork_sub n; have := ffTotalWires_sub n; grind
  have hfb_le : ffFireBit n - n ≤ ffTotalWires n := by rw [ffFireBit_sub]; have := ffRfBase_sub n; have := ffQBlockBase_sub n; have := ffExtWork_sub n; have := ffSubWork_sub n; have := ffTotalWires_sub n; grind
  have hds_le : ffDoSplit n s - n ≤ ffTotalWires n := by rw [ffDoSplit_sub]; have := ffDReg_sub n s; have := ffR_eq n; grind
  have hoh_le : ffOh n s - n ≤ ffTotalWires n := by have h1 := ffOh_sub n s; have h2 := ffDoSplit_sub n s; have := ffR_eq n; have : s * (n + 4) ≤ (2 * n + 6) * (n + 4) := Nat.mul_le_mul_right _ (by omega); grind
  have hoh1_le : ffOh n (s + 1) - n ≤ ffTotalWires n := by have h1 := ffOh_sub n (s + 1); have h2 := ffDoSplit_sub n s; have := ffR_eq n; have : (s + 1) * (n + 4) ≤ (2 * n + 6) * (n + 4) := Nat.mul_le_mul_right _ (by omega); grind
  have hs_le : s ≤ 2 * n + 6 := by have := ffR_eq n; omega
  have hP2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
  rw [hP2]
  have hq : 6 * ffW n + 6 * (2 * n + 6) ≤ 500 * ((n + 1) * (n + 1)) := by unfold ffW; grind
  omega

private def ffRoundStepCost (n : Nat) : Nat :=
  let m := ffTotalWires n
  lroCost n m + roundOracleCost n m + extractDivisorCost n m + bfsStepDivCost (ffW n) (ffR n) m +
    ffR n * (64 * totalCopies n + 48 * roundOracleWires n + 220) +
    210 * m + 18600 * (n + 1) ^ 2 + 38010

/-- One round of the factoring circuit: Pre, Q, Ext, Bfs, then `s ← s + 1`, `rem ← rem - 1`. -/
private def emitFFRoundStep103 : Stmt 103 :=
  .seq emitFFRoundPre103
  (.seq emitFFRoundQ103
  (.seq emitFFRoundExt103
  (.seq emitFFRoundBfs103
  (.seq (.inc 102)
        (.dec 103)))))

private def emitFFRounds103 : Stmt 103 :=
  .whileNZ 103 emitFFRoundStep103

private def ffRoundsBody (n : Nat) : (rem s : Nat) → (s + rem ≤ ffR n) → List (QGate (ffTotalWires n))
  | 0, _, _ => []
  | rem + 1, s, h =>
      compile (ffTotalWires n) (ffRoundPreAG n s) ++
      ffRoundQ n s (by omega) ++
      compile (ffTotalWires n) (ffRoundPostAG n s) ++
      ffRoundsBody n rem (s + 1) (by omega)

private theorem ffRoundsBody_append_final (n : Nat) : ∀ (rem s : Nat) (h : s + rem ≤ ffR n),
    ffRoundsBody n rem s h ++ compile (ffTotalWires n) (ffFinalAG n) = ffRoundsFrom n rem s h
  | 0, _, _ => rfl
  | rem + 1, s, h => by
    simp only [ffRoundsBody, ffRoundsFrom, List.append_assoc]
    rw [ffRoundsBody_append_final n rem (s + 1) (by omega)]

private theorem emitFFRounds103_spec {w : List OutSym} (n : Nat) (hn : 6 ≤ n) :
    ∀ (rem s : Nat) (h : s + rem ≤ ffR n) (ρ : Regs 103) (pos : Nat),
      ZeroLt103 96 ρ →
      ρ 96 = n → ρ 97 = totalCopies n → ρ 98 = roundOracleWires n →
      ρ 99 = ffExtWork n - n → ρ 100 = ffSubWork n - n →
      ρ 102 = s → ρ 103 = rem →
      Runs w emitFFRounds103 ρ pos (setR (setR ρ 102 (s + rem)) 103 0) pos
        (rem * (ffRoundStepCost n + 4) + 2)
        (encodeQuantumGates ((ffRoundsBody n rem s h).map (mapQGate (ffWireMap n) (ffWireMap_inj n))))
  | 0, s, h, ρ, pos, _, _, _, _, _, _, h102, h103 => by
    have hz := runs_whileNZ_zero (w := w) (r := (103 : Fin 104)) (body := emitFFRoundStep103) ρ pos h103
    have hEq : setR (setR ρ 102 (s + 0)) 103 0 = ρ := by
      funext i
      by_cases h1 : i = 103
      · subst h1; rw [setR_same, h103]
      · rw [setR_other _ _ h1]
        by_cases h2 : i = 102
        · subst h2; rw [setR_same, Nat.add_zero, h102]
        · rw [setR_other _ _ h2]
    rw [hEq]; exact runs_mono (by omega) hz
  | rem + 1, s, h, ρ, pos, hz, h96, h97, h98, h99, h100, h102, h103 => by
    have hs : s < ffR n := by omega
    have sPre := emitFFRoundPre103_spec (w := w) n s hn hs ρ pos hz h96 h97 h98 h102
    have sQ := emitFFRoundQ103_spec (w := w) n s hs ρ pos hz h96 h97 h98 h102
    have sExt := emitFFRoundExt103_spec (w := w) n s hn hs ρ pos hz h96 h97 h98 h99 h102
    have sBfs := emitFFRoundBfs103_spec (w := w) n s hs ρ pos hz h96 h100 h102
    have sInc := runs_inc (w := w) (102 : Fin 104) ρ pos
    rw [h102] at sInc
    set ρ1 := setR ρ 102 (s + 1)
    have h1_103 : ρ1 103 = rem + 1 := by dsimp [ρ1]; rw [setR104_ne (by decide), h103]
    have sDec := runs_dec (w := w) (103 : Fin 104) ρ1 pos
    rw [show ρ1 103 - 1 = rem by rw [h1_103]; omega] at sDec
    set ρ2 := setR ρ1 103 rem
    have sStep := runs_seq sPre (runs_seq sQ (runs_seq sExt (runs_seq sBfs (runs_seq sInc sDec))))
    simp only [List.append_nil] at sStep
    have hPostOut : encodeQuantumGates (compile (n + (ffTotalWires n - n))
          (extractDivisorG (ffNode n s - n) (ffQBlock n s - n) (ffDReg n s - n) (ffRf n s - n) n (ffExtWork n - n))) ++
        encodeQuantumGates (compile (n + (ffTotalWires n - n))
          (bfsStepDivG (ffNodesBase n - n) (ffDReg n s - n) (ffQTmp n - n) (ffZBit n - n) (ffFireBit n - n)
            (ffDoSplit n s - n) (ffOh n s - n) (ffOh n (s + 1) - n) (ffSubWork n - n) (ffW n) s)) =
        encodeQuantumGates ((compile (ffTotalWires n) (ffRoundPostAG n s)).map (mapQGate (ffWireMap n) (ffWireMap_inj n))) := by
      rw [ffRoundPostAG_mapped n s hs, encodeQuantumGates_append]
    rw [hPostOut] at sStep
    have sStep' : Runs w emitFFRoundStep103 ρ pos ρ2 pos (ffRoundStepCost n)
        (encodeQuantumGates ((compile (ffTotalWires n) (ffRoundPreAG n s)).map (mapQGate (ffWireMap n) (ffWireMap_inj n))) ++
         (encodeQuantumGates ((ffRoundQ n s hs).map (mapQGate (ffWireMap n) (ffWireMap_inj n))) ++
          encodeQuantumGates ((compile (ffTotalWires n) (ffRoundPostAG n s)).map (mapQGate (ffWireMap n) (ffWireMap_inj n))))) := by
      refine runs_mono ?_ sStep
      unfold ffRoundStepCost; dsimp only
      have hdist : ffR n * (64 * totalCopies n + 48 * roundOracleWires n + 220) =
          ffR n * (16 * totalCopies n + 16 * roundOracleWires n + 60) +
          ffR n * (16 * totalCopies n + 16 * roundOracleWires n + 60) +
          ffR n * (32 * totalCopies n + 16 * roundOracleWires n + 100) := by grind
      omega
    have ih := emitFFRounds103_spec (w := w) n hn rem (s + 1) (by omega) ρ2 pos
      (fun i hi => by dsimp [ρ2, ρ1]; rw [setR104_ne (by omega), setR104_ne (by omega)]; exact hz i hi)
      (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h96])
      (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h97])
      (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h98])
      (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h99])
      (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h100])
      (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR_same])
      (by dsimp [ρ2]; rw [setR_same])
    have hfin : setR (setR ρ2 102 (s + 1 + rem)) 103 0 = setR (setR ρ 102 (s + (rem + 1))) 103 0 := by
      funext i
      by_cases h1 : i = 103
      · subst h1; rw [setR_same, setR_same]
      · rw [setR_other _ _ h1, setR_other _ _ h1]
        by_cases h2 : i = 102
        · subst h2; rw [setR_same, setR_same]; omega
        · dsimp [ρ2, ρ1]; rw [setR_other _ _ h2, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h2]
    rw [hfin] at ih
    have hloop := runs_whileNZ_succ (w := w) (103 : Fin 104) emitFFRoundStep103 (by rw [h103]; omega) sStep' ih
    have hOut : (encodeQuantumGates ((compile (ffTotalWires n) (ffRoundPreAG n s)).map (mapQGate (ffWireMap n) (ffWireMap_inj n))) ++
        (encodeQuantumGates ((ffRoundQ n s hs).map (mapQGate (ffWireMap n) (ffWireMap_inj n))) ++
         encodeQuantumGates ((compile (ffTotalWires n) (ffRoundPostAG n s)).map (mapQGate (ffWireMap n) (ffWireMap_inj n))))) ++
        encodeQuantumGates ((ffRoundsBody n rem (s + 1) (by omega)).map (mapQGate (ffWireMap n) (ffWireMap_inj n))) =
        encodeQuantumGates ((ffRoundsBody n (rem + 1) s h).map (mapQGate (ffWireMap n) (ffWireMap_inj n))) := by
      simp only [ffRoundsBody, List.map_append, encodeQuantumGates_append, List.append_assoc]
    rw [hOut] at hloop
    refine runs_mono ?_ hloop
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Load the first 4 arguments (registers 51..54) of `emitFinalCheck61`. -/
private def loadFinalArgsA103 : Stmt 103 :=
  .seq (addLin 96 51 0 1 5)
  (.seq (addLin 96 52 0 2 10)
  (.seq (addLin 96 53 0 2 11)
        (addQuad103 96 54 0 1 2 6 53 117)))

private theorem loadFinalArgsA103_spec {w : List OutSym} (n : Nat)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 96 ρ) (h96 : ρ 96 = n) :
    Runs w loadFinalArgsA103 ρ pos
      (setR (setR (setR (setR ρ 51 (ffKb n - n)) 52 (ffValid n - n))
        53 (ffNodesBase n - n)) 54 (ffAccBase n - n))
      pos (2000 * (n + 1) ^ 2 + 3000) [] := by
  have s51 := addLin_spec (w := w) 96 51 0 (by decide) (by decide) (by decide) 1 5 ρ pos (hz 0 (by decide))
  rw [h96, hz 51 (by decide), Nat.zero_add, Nat.one_mul, ← ffKb_sub n] at s51
  set ρ1 := setR ρ 51 (ffKb n - n)
  have s52 := addLin_spec (w := w) 96 52 0 (by decide) (by decide) (by decide) 2 10 ρ1 pos
    (by dsimp [ρ1]; rw [setR104_ne (by decide), hz 0 (by decide)])
  rw [show ρ1 96 = n by dsimp [ρ1]; rw [setR104_ne (by decide), h96],
      show ρ1 52 = 0 by dsimp [ρ1]; rw [setR104_ne (by decide), hz 52 (by decide)],
      Nat.zero_add, ← ffValid_sub n] at s52
  set ρ2 := setR ρ1 52 (ffValid n - n)
  have s53 := addLin_spec (w := w) 96 53 0 (by decide) (by decide) (by decide) 2 11 ρ2 pos
    (by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
  rw [show ρ2 96 = n by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), h96],
      show ρ2 53 = 0 by dsimp [ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), hz 53 (by decide)],
      Nat.zero_add, ← ffNodesBase_sub n] at s53
  set ρ3 := setR ρ2 53 (ffNodesBase n - n)
  have s54 := addQuad103_spec (w := w) 96 54 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 6 53 117 n ρ3 pos
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h96])
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 0 (by decide)])
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 1 (by decide)])
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 2 (by decide)])
  rw [show ρ3 54 = 0 by dsimp [ρ3, ρ2, ρ1]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hz 54 (by decide)],
      Nat.zero_add, ← ffAccBase_sub n] at s54
  have hseq := runs_seq s51 (runs_seq s52 (runs_seq s53 s54))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have hP2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
  rw [hP2]
  have hq : n * (16 * (6 * n + 53) + 20) + 300 * n ≤ 2000 * ((n + 1) * (n + 1)) := by grind
  omega

/-- Load the remaining 4 arguments (registers 55..58) of `emitFinalCheck61`. -/
private def loadFinalArgsB103 : Stmt 103 :=
  .seq (addQuad103 96 55 0 1 2 6 55 124)
  (.seq (addQuad103 96 56 0 1 2 6 55 125)
  (.seq (addCopies 100 57 0 1)
        (addLin 96 58 0 1 4)))

private theorem loadFinalArgsB103_spec {w : List OutSym} (n : Nat)
    (ρ4 : Regs 103) (pos : Nat)
    (h0 : ρ4 0 = 0) (h1 : ρ4 1 = 0) (h2 : ρ4 2 = 0)
    (h55 : ρ4 55 = 0) (h56 : ρ4 56 = 0) (h57 : ρ4 57 = 0) (h58 : ρ4 58 = 0)
    (h96 : ρ4 96 = n) (h100 : ρ4 100 = ffSubWork n - n) :
    Runs w loadFinalArgsB103 ρ4 pos
      (setR (setR (setR (setR ρ4 55 (ffFinalZero n - n)) 56 (ffOutWire n - n))
        57 (ffSubWork n - n)) 58 (n + 4))
      pos (16 * ffTotalWires n + 2500 * (n + 1) ^ 2 + 3000) [] := by
  have s55 := addQuad103_spec (w := w) 96 55 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 6 55 124 n ρ4 pos h96 h0 h1 h2
  rw [h55, Nat.zero_add, ← ffFinalZero_sub n] at s55
  set ρ5 := setR ρ4 55 (ffFinalZero n - n)
  have s56 := addQuad103_spec (w := w) 96 56 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 6 55 125 n ρ5 pos
    (by dsimp [ρ5]; rw [setR104_ne (by decide), h96])
    (by dsimp [ρ5]; rw [setR104_ne (by decide), h0])
    (by dsimp [ρ5]; rw [setR104_ne (by decide), h1])
    (by dsimp [ρ5]; rw [setR104_ne (by decide), h2])
  rw [show ρ5 56 = 0 by dsimp [ρ5]; rw [setR104_ne (by decide), h56],
      Nat.zero_add, ← ffOutWire_sub n] at s56
  set ρ6 := setR ρ5 56 (ffOutWire n - n)
  have s57 := addCopies_spec (w := w) 100 57 0 (by decide) (by decide) (by decide) 1 ρ6 pos
    (by dsimp [ρ6, ρ5]; rw [setR104_ne (by decide), setR104_ne (by decide), h0])
  rw [show ρ6 100 = ffSubWork n - n by dsimp [ρ6, ρ5]; rw [setR104_ne (by decide), setR104_ne (by decide), h100],
      show ρ6 57 = 0 by dsimp [ρ6, ρ5]; rw [setR104_ne (by decide), setR104_ne (by decide), h57],
      Nat.zero_add, Nat.one_mul] at s57
  set ρ7 := setR ρ6 57 (ffSubWork n - n)
  have s58 := addLin_spec (w := w) 96 58 0 (by decide) (by decide) (by decide) 1 4 ρ7 pos
    (by dsimp [ρ7, ρ6, ρ5]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h0])
  rw [show ρ7 96 = n by dsimp [ρ7, ρ6, ρ5]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h96],
      show ρ7 58 = 0 by dsimp [ρ7, ρ6, ρ5]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h58],
      Nat.zero_add, Nat.one_mul] at s58
  have hseq := runs_seq s55 (runs_seq s56 (runs_seq s57 s58))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have hsw_le : ffSubWork n - n ≤ ffTotalWires n := by have := ffTotalWires_sub n; omega
  have hP2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
  rw [hP2]
  have hq : n * (16 * (6 * n + 55) + 20) + n * (16 * (6 * n + 55) + 20) + 400 * n ≤
      2500 * ((n + 1) * (n + 1)) := by grind
  omega

/-- Zero registers 51..54. -/
private def zeroFinalArgsA103 : Stmt 103 :=
  .seq (zeroReg 51) (.seq (zeroReg 52) (.seq (zeroReg 53) (zeroReg 54)))

private theorem zeroFinalArgsA103_spec {w : List OutSym} (v51 v52 v53 v54 : Nat)
    (ρ : Regs 103) (pos : Nat)
    (h51 : ρ 51 = v51) (h52 : ρ 52 = v52) (h53 : ρ 53 = v53) (h54 : ρ 54 = v54) :
    Runs w zeroFinalArgsA103 ρ pos
      (setR (setR (setR (setR ρ 51 0) 52 0) 53 0) 54 0)
      pos (6 * (v51 + v52 + v53 + v54) + 8) [] := by
  have z51 := zeroReg_spec (w := w) 51 v51 ρ pos h51
  have z52 := zeroReg_spec (w := w) 52 v52 (setR ρ 51 0) pos (by rw [setR104_ne (by decide), h52])
  have z53 := zeroReg_spec (w := w) 53 v53 (setR (setR ρ 51 0) 52 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), h53])
  have z54 := zeroReg_spec (w := w) 54 v54 (setR (setR (setR ρ 51 0) 52 0) 53 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h54])
  have hZ := runs_seq z51 (runs_seq z52 (runs_seq z53 z54))
  simp only [List.nil_append] at hZ
  exact runs_mono (by omega) hZ

/-- Zero registers 55..58. -/
private def zeroFinalArgsB103 : Stmt 103 :=
  .seq (zeroReg 55) (.seq (zeroReg 56) (.seq (zeroReg 57) (zeroReg 58)))

private theorem zeroFinalArgsB103_spec {w : List OutSym} (v55 v56 v57 v58 : Nat)
    (ρ : Regs 103) (pos : Nat)
    (h55 : ρ 55 = v55) (h56 : ρ 56 = v56) (h57 : ρ 57 = v57) (h58 : ρ 58 = v58) :
    Runs w zeroFinalArgsB103 ρ pos
      (setR (setR (setR (setR ρ 55 0) 56 0) 57 0) 58 0)
      pos (6 * (v55 + v56 + v57 + v58) + 8) [] := by
  have z55 := zeroReg_spec (w := w) 55 v55 ρ pos h55
  have z56 := zeroReg_spec (w := w) 56 v56 (setR ρ 55 0) pos (by rw [setR104_ne (by decide), h56])
  have z57 := zeroReg_spec (w := w) 57 v57 (setR (setR ρ 55 0) 56 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), h57])
  have z58 := zeroReg_spec (w := w) 58 v58 (setR (setR (setR ρ 55 0) 56 0) 57 0) pos (by rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h58])
  have hZ := runs_seq z55 (runs_seq z56 (runs_seq z57 z58))
  simp only [List.nil_append] at hZ
  exact runs_mono (by omega) hZ

/-- Emit `ffFinalAG n` mapped by `ffWireMap n`, preserving all registers. -/
private def emitFFFinal103 : Stmt 103 :=
  .seq loadFinalArgsA103
  (.seq loadFinalArgsB103
  (.seq (liftStmtRS (by decide : 61 ≤ 103) emitFinalCheck61)
  (.seq zeroFinalArgsA103
        zeroFinalArgsB103)))

private theorem emitFFFinal103_spec {w : List OutSym} (n : Nat)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 96 ρ)
    (h96 : ρ 96 = n) (h100 : ρ 100 = ffSubWork n - n) :
    Runs w emitFFFinal103 ρ pos ρ pos
      (finalCheckCost (ffW n) (ffTotalWires n) + 80 * ffTotalWires n + 5000 * (n + 1) ^ 2 + 10000)
      (encodeQuantumGates ((compile (ffTotalWires n) (ffFinalAG n)).map (mapQGate (ffWireMap n) (ffWireMap_inj n)))) := by
  set m := n + (ffTotalWires n - n)
  have hm_eq : m = ffTotalWires n := by dsimp [m]; have := ffTotalWires_ge_n n; omega
  have sLoadA := loadFinalArgsA103_spec (w := w) n ρ pos hz h96
  set ρ4 := setR (setR (setR (setR ρ 51 (ffKb n - n)) 52 (ffValid n - n))
    53 (ffNodesBase n - n)) 54 (ffAccBase n - n)
  have hρ4_out : ∀ i : Fin 104, (i.val < 51 ∨ 54 < i.val) → ρ4 i = ρ i := fun i hi => by
    dsimp [ρ4]
    rw [setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega)]
  have sLoadB := loadFinalArgsB103_spec (w := w) n ρ4 pos
    (by rw [hρ4_out 0 (Or.inl (by decide)), hz 0 (by decide)])
    (by rw [hρ4_out 1 (Or.inl (by decide)), hz 1 (by decide)])
    (by rw [hρ4_out 2 (Or.inl (by decide)), hz 2 (by decide)])
    (by rw [hρ4_out 55 (Or.inr (by decide)), hz 55 (by decide)])
    (by rw [hρ4_out 56 (Or.inr (by decide)), hz 56 (by decide)])
    (by rw [hρ4_out 57 (Or.inr (by decide)), hz 57 (by decide)])
    (by rw [hρ4_out 58 (Or.inr (by decide)), hz 58 (by decide)])
    (by rw [hρ4_out 96 (Or.inr (by decide)), h96])
    (by rw [hρ4_out 100 (Or.inr (by decide)), h100])
  set ρ8 := setR (setR (setR (setR ρ4 55 (ffFinalZero n - n)) 56 (ffOutWire n - n))
    57 (ffSubWork n - n)) 58 (n + 4)
  have h8_50 : ρ8 50 = 0 := by dsimp [ρ8]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hρ4_out 50 (Or.inl (by decide)), hz 50 (by decide)]
  have h8_51 : ρ8 51 = ffKb n - n := by dsimp [ρ8, ρ4]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h8_52 : ρ8 52 = ffValid n - n := by dsimp [ρ8, ρ4]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h8_53 : ρ8 53 = ffNodesBase n - n := by dsimp [ρ8, ρ4]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h8_54 : ρ8 54 = ffAccBase n - n := by dsimp [ρ8, ρ4]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h8_55 : ρ8 55 = ffFinalZero n - n := by dsimp [ρ8]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h8_56 : ρ8 56 = ffOutWire n - n := by dsimp [ρ8]; rw [setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have h8_57 : ρ8 57 = ffSubWork n - n := by dsimp [ρ8]; rw [setR104_ne (by decide), setR_same]
  have h8_58 : ρ8 58 = ffW n := by dsimp [ρ8]; rw [setR_same]
  have hsw_ge : ffOutWire n - n + 1 ≤ ffSubWork n - n := by
    have h1 := ffSubWork_sub n; have h2 := ffExtWork_sub n; have h3 := ffQBlockBase_sub n
    have h4 := ffRfBase_sub n; have h5 := ffOutWire_sub n; omega
  have hsub_m : (ffSubWork n - n) + max (divCheckSize (ffW n)) (2 * ffW n - 1) ≤ m := by
    have ht := ffTotalWires_sub n
    have hmax : max (divCheckSize (ffW n)) (2 * ffW n - 1) ≤ ffSubSize n := by
      unfold ffSubSize ffNodes ffW; omega
    omega
  have sFin_lo := emitFinalCheck61_spec (m := m) (w := w)
    (fun i => ρ8 (liftRegRS (by decide : 61 ≤ 103) i)) pos
    (fun i hi => by
      dsimp [ρ8, liftRegRS]
      rcases hi with hlt | hge
      · rw [setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega),
            setR104_ne (by dsimp; omega), hρ4_out ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))]
        exact hz ⟨i.val, by omega⟩ (by dsimp; omega)
      · rw [setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega), setR104_ne (by dsimp; omega),
            setR104_ne (by dsimp; omega), hρ4_out ⟨i.val, by omega⟩ (Or.inr (by dsimp; omega))]
        exact hz ⟨i.val, by omega⟩ (by dsimp; omega))
    (by change 1 ≤ ρ8 58; rw [h8_58]; unfold ffW; omega)
    (by change ρ8 50 + (ρ8 58 + 1) ≤ m; rw [h8_50, h8_58]; unfold ffW; have := ffOutWire_sub n; grind)
    (by change ρ8 51 + (ρ8 58 + 1) ≤ m; rw [h8_51, h8_58, ffKb_sub]; unfold ffW; have := ffOutWire_sub n; grind)
    (by change ρ8 52 < m; rw [h8_52, ffValid_sub]; have := ffOutWire_sub n; grind)
    (by change ρ8 53 + (2 * ρ8 58 - 1) * (ρ8 58 + 1) ≤ m; rw [h8_53, h8_58, ffNodesBase_sub]; unfold ffW; have := ffOutWire_sub n; grind)
    (by change ρ8 54 + (2 * ρ8 58 - 1) ≤ m; rw [h8_54, h8_58, ffAccBase_sub]; unfold ffW; have := ffOutWire_sub n; grind)
    (by change ρ8 55 < m; rw [h8_55, ffFinalZero_sub]; have := ffOutWire_sub n; omega)
    (by change ρ8 56 < m; rw [h8_56]; omega)
    (by change ρ8 57 + max (divCheckSize (ρ8 58)) (2 * ρ8 58 - 1) ≤ m; rw [h8_57, h8_58]; exact hsub_m)
    (Or.inl (by change ρ8 50 + (ρ8 58 + 1) ≤ ρ8 57; rw [h8_50, h8_58, h8_57]; unfold ffW; have := ffOutWire_sub n; grind))
    (Or.inl (by change ρ8 51 + (ρ8 58 + 1) ≤ ρ8 57; rw [h8_51, h8_58, h8_57, ffKb_sub]; unfold ffW; have := ffOutWire_sub n; grind))
    (Or.inl (by change ρ8 53 + (2 * ρ8 58 - 1) * (ρ8 58 + 1) ≤ ρ8 57; rw [h8_53, h8_58, h8_57, ffNodesBase_sub]; unfold ffW; have := ffOutWire_sub n; grind))
    (Or.inl (by change ρ8 54 + (2 * ρ8 58 - 1) ≤ ρ8 57; rw [h8_54, h8_58, h8_57, ffAccBase_sub]; unfold ffW; have := ffOutWire_sub n; grind))
    (Or.inl (by change ρ8 55 < ρ8 57; rw [h8_55, h8_57, ffFinalZero_sub]; have := ffOutWire_sub n; omega))
    (by change ρ8 52 ≠ ρ8 56; rw [h8_52, h8_56, ffValid_sub, ffOutWire_sub]; grind)
    (by change ρ8 55 ≠ ρ8 56; rw [h8_55, h8_56, ffFinalZero_sub, ffOutWire_sub]; omega)
  have sFin := runs_liftStmtFF_preserve (by decide : 61 ≤ 103) sFin_lo
  have hFin_args : ρ8 (liftRegRS (by decide : 61 ≤ 103) 50) = 0 ∧
      ρ8 (liftRegRS (by decide : 61 ≤ 103) 51) = ffKb n - n ∧
      ρ8 (liftRegRS (by decide : 61 ≤ 103) 52) = ffValid n - n ∧
      ρ8 (liftRegRS (by decide : 61 ≤ 103) 53) = ffNodesBase n - n ∧
      ρ8 (liftRegRS (by decide : 61 ≤ 103) 54) = ffAccBase n - n ∧
      ρ8 (liftRegRS (by decide : 61 ≤ 103) 55) = ffFinalZero n - n ∧
      ρ8 (liftRegRS (by decide : 61 ≤ 103) 56) = ffOutWire n - n ∧
      ρ8 (liftRegRS (by decide : 61 ≤ 103) 57) = ffSubWork n - n ∧
      ρ8 (liftRegRS (by decide : 61 ≤ 103) 58) = ffW n :=
    ⟨h8_50, h8_51, h8_52, h8_53, h8_54, h8_55, h8_56, h8_57, h8_58⟩
  rw [hFin_args.1, hFin_args.2.1, hFin_args.2.2.1, hFin_args.2.2.2.1, hFin_args.2.2.2.2.1,
      hFin_args.2.2.2.2.2.1, hFin_args.2.2.2.2.2.2.1, hFin_args.2.2.2.2.2.2.2.1,
      hFin_args.2.2.2.2.2.2.2.2] at sFin
  have sZeroA := zeroFinalArgsA103_spec (w := w) (ffKb n - n) (ffValid n - n) (ffNodesBase n - n) (ffAccBase n - n)
    ρ8 pos h8_51 h8_52 h8_53 h8_54
  set τ4 := setR (setR (setR (setR ρ8 51 0) 52 0) 53 0) 54 0
  have sZeroB := zeroFinalArgsB103_spec (w := w) (ffFinalZero n - n) (ffOutWire n - n) (ffSubWork n - n) (ffW n)
    τ4 pos
    (by dsimp [τ4]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h8_55])
    (by dsimp [τ4]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h8_56])
    (by dsimp [τ4]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h8_57])
    (by dsimp [τ4]; rw [setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), h8_58])
  have hEq : setR (setR (setR (setR τ4 55 0) 56 0) 57 0) 58 0 = ρ := by
    funext i
    by_cases hlt : i.val < 51
    · dsimp [τ4, ρ8]
      rw [setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
          setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
          setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
          hρ4_out i (Or.inl hlt)]
    · by_cases hgt : 58 < i.val
      · dsimp [τ4, ρ8]
        rw [setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
            setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
            setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega),
            hρ4_out i (Or.inr (by omega))]
      · rw [hz i (by omega)]
        have hval : i.val = 51 ∨ i.val = 52 ∨ i.val = 53 ∨ i.val = 54 ∨ i.val = 55 ∨ i.val = 56 ∨ i.val = 57 ∨ i.val = 58 := by omega
        rcases hval with h | h | h | h | h | h | h | h <;> (dsimp [τ4]; simp [setR, Fin.ext_iff, h]; try omega)
  rw [hEq] at sZeroB
  have hseq := runs_seq sLoadA (runs_seq sLoadB (runs_seq sFin (runs_seq sZeroA sZeroB)))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [← ffFinalAG_mapped n] at hseq
  refine runs_mono ?_ hseq
  have hfc : finalCheckCost (ffW n) m = finalCheckCost (ffW n) (ffTotalWires n) := by rw [hm_eq]
  have hsw_le : ffSubWork n - n ≤ ffTotalWires n := by have := ffTotalWires_sub n; omega
  have how_le : ffOutWire n - n ≤ ffTotalWires n := by omega
  have hfz_le : ffFinalZero n - n ≤ ffTotalWires n := by rw [ffFinalZero_sub]; have := ffOutWire_sub n; grind
  have hac_le : ffAccBase n - n ≤ ffTotalWires n := by rw [ffAccBase_sub]; have := ffOutWire_sub n; grind
  have hnb_le : ffNodesBase n - n ≤ ffTotalWires n := by rw [ffNodesBase_sub]; have := ffOutWire_sub n; grind
  have hvl_le : ffValid n - n ≤ ffTotalWires n := by rw [ffValid_sub]; have := ffOutWire_sub n; grind
  have hkb_le : ffKb n - n ≤ ffTotalWires n := by rw [ffKb_sub]; have := ffOutWire_sub n; grind
  have hP2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
  have hffW : ffW n = n + 4 := rfl
  rw [hfc, hP2, hffW]
  have hq : 6 * (n + 4) ≤ 500 * ((n + 1) * (n + 1)) := by grind
  omega


/-! ## Section 6: Final Uniform Assembly (`factoringFamily_pUniform` & `factoringInUniformBQP`) -/

private theorem pb_const (c : Nat) : PolyBounded (fun _ => c) :=
  ⟨c, 0, fun _ => by simp⟩

private theorem pb_id : PolyBounded (fun n => n) :=
  ⟨1, 1, fun n => by simp⟩

private theorem pb_mono {f g : Nat → Nat} (h : ∀ n, f n ≤ g n) (hg : PolyBounded g) :
    PolyBounded f := by
  rcases hg with ⟨c, k, hk⟩
  exact ⟨c, k, fun n => Nat.le_trans (h n) (hk n)⟩

private theorem pb_add {f g : Nat → Nat} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n + g n) := by
  rcases hf with ⟨c1, k1, h1⟩
  rcases hg with ⟨c2, k2, h2⟩
  refine ⟨c1 + c2, max k1 k2, fun n => ?_⟩
  have hp1 : (n + 1) ^ k1 ≤ (n + 1) ^ max k1 k2 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left k1 k2)
  have hp2 : (n + 1) ^ k2 ≤ (n + 1) ^ max k1 k2 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right k1 k2)
  have hm1 : f n ≤ c1 * (n + 1) ^ max k1 k2 := Nat.le_trans (h1 n) (Nat.mul_le_mul_left c1 hp1)
  have hm2 : g n ≤ c2 * (n + 1) ^ max k1 k2 := Nat.le_trans (h2 n) (Nat.mul_le_mul_left c2 hp2)
  rw [Nat.add_mul]
  exact Nat.add_le_add hm1 hm2

private theorem pb_mul {f g : Nat → Nat} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n * g n) := by
  rcases hf with ⟨c1, k1, h1⟩
  rcases hg with ⟨c2, k2, h2⟩
  refine ⟨c1 * c2, k1 + k2, fun n => ?_⟩
  have h := Nat.mul_le_mul (h1 n) (h2 n)
  calc f n * g n ≤ (c1 * (n + 1) ^ k1) * (c2 * (n + 1) ^ k2) := h
    _ = (c1 * c2) * ((n + 1) ^ k1 * (n + 1) ^ k2) := by grind
    _ = (c1 * c2) * (n + 1) ^ (k1 + k2) := by rw [← Nat.pow_add]

private theorem pb_pow {f : Nat → Nat} (hf : PolyBounded f) : ∀ k : Nat, PolyBounded (fun n => f n ^ k)
  | 0 => pb_const 1
  | k + 1 => by
    have ih := pb_pow hf k
    refine pb_mono (fun n => by rw [Nat.pow_succ]; exact Nat.le_refl _) (pb_mul ih hf)

private theorem pb_sub_le {f g : Nat → Nat} (hf : PolyBounded f) : PolyBounded (fun n => f n - g n) :=
  pb_mono (fun n => Nat.sub_le (f n) (g n)) hf

private theorem pb_lin (a b : Nat) : PolyBounded (fun n => a * n + b) :=
  pb_add (pb_mul (pb_const a) pb_id) (pb_const b)

private theorem pb_addc (b : Nat) : PolyBounded (fun n => n + b) :=
  pb_add pb_id (pb_const b)

private theorem pb_div2 : PolyBounded (fun n => n / 2) :=
  pb_mono (fun n => Nat.div_le_self n 2) pb_id

private theorem pb_totalCopies : PolyBounded totalCopies := ⟨120, 3, totalCopies_poly⟩

private theorem pb_roundOracleWires : PolyBounded roundOracleWires :=
  ⟨50000000, 6, roundOracleWires_poly_bound⟩

private theorem pb_extractWorkSize : PolyBounded extractWorkSize :=
  ⟨1200000, 4, extractWorkSize_poly⟩

private theorem pb_ffR : PolyBounded ffR :=
  pb_mono (fun n => by rw [ffR_eq]; exact Nat.le_refl _) (pb_lin 2 6)

private theorem pb_ffW : PolyBounded ffW :=
  pb_mono (fun n => by unfold ffW; omega) (pb_lin 1 4)

private theorem pb_ffTotalWires : PolyBounded ffTotalWires := by
  have h1 : PolyBounded (fun n => (6 * n + 55) * n + 126) :=
    pb_add (pb_mul (pb_lin 6 55) pb_id) (pb_const 126)
  have h2 : PolyBounded (fun n => (5 * n + 64) * n + 206) :=
    pb_add (pb_mul (pb_lin 5 64) pb_id) (pb_const 206)
  have hsum : PolyBounded (fun n => n + (((6 * n + 55) * n + 126) +
      ffR n * totalCopies n + ffR n * roundOracleWires n + extractWorkSize n +
      ((5 * n + 64) * n + 206))) :=
    pb_add pb_id (pb_add (pb_add (pb_add (pb_add h1 (pb_mul pb_ffR pb_totalCopies))
      (pb_mul pb_ffR pb_roundOracleWires)) pb_extractWorkSize) h2)
  refine pb_mono (fun n => ?_) hsum
  have hge := ffTotalWires_ge_n n
  have ht := ffTotalWires_sub n
  have hsw := ffSubWork_sub n
  have hew := ffExtWork_sub n
  have hqb := ffQBlockBase_sub n
  have hrf := ffRfBase_sub n
  have hss := ffSubSize_closed n
  omega

private theorem pb_sweepS : PolyBounded sweepS :=
  pb_mono (fun n => by unfold sweepS; omega) (pb_lin 12288 18432)

private theorem pb_kcw : PolyBounded (fun n => kitaevCounterWidth (sweepS n)) := by
  refine pb_mono (fun n => ?_) (pb_add (pb_mul (pb_const 2) pb_sweepS) (pb_const 2))
  unfold kitaevCounterWidth
  have : Nat.log2 (2 * sweepS n + 1) ≤ 2 * sweepS n + 1 := Nat.log2_le_self _
  omega

private theorem pb_sweepL_h1 : PolyBounded (fun n => sweepL (n / 2 + 1)) :=
  pb_mono (fun n => by unfold sweepL; omega) (pb_lin 1 3)

private theorem pb_sweepL_h2 : PolyBounded (fun n => sweepL (n / 2 + 2)) :=
  pb_mono (fun n => by unfold sweepL; omega) (pb_lin 1 5)

private theorem pb_sweepKR_h1 : PolyBounded (fun n => sweepKR n (n / 2 + 1)) := by
  have : PolyBounded (fun n => 15 * (2 * n + 8) * (n / 2 + 1)) :=
    pb_mul (pb_mul (pb_const 15) (pb_lin 2 8)) (pb_add pb_div2 (pb_const 1))
  refine pb_mono (fun n => ?_) this
  unfold sweepKR ampR
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 (by omega))

private theorem pb_sweepKR_h2 : PolyBounded (fun n => sweepKR n (n / 2 + 2)) := by
  have : PolyBounded (fun n => 15 * (2 * n + 8) * (n / 2 + 2)) :=
    pb_mul (pb_mul (pb_const 15) (pb_lin 2 8)) (pb_add pb_div2 (pb_const 2))
  refine pb_mono (fun n => ?_) this
  unfold sweepKR ampR
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 (by omega))

private theorem pb_computeSweepWiresStepCost :
    PolyBounded (fun n => computeSweepWiresStepCost n (n / 2 + 2) (ffTotalWires n)) := by
  have hm := pb_ffTotalWires
  have hW : PolyBounded (fun n => n / 2 + 2) := pb_add pb_div2 (pb_const 2)
  have hW1 : PolyBounded (fun n => (n / 2 + 2) + 1) := pb_add hW (pb_const 1)
  unfold computeSweepWiresStepCost
  exact pb_add (pb_add (pb_add (pb_add (pb_add
    (pb_mul hW1 (pb_add (pb_add (pb_mul (pb_const 496) hW1) (pb_mul (pb_const 96) hm)) (pb_const 304)))
    (pb_mul pb_sweepL_h2 (pb_add (pb_mul (pb_const 32) pb_sweepS) (pb_const 30))))
    (pb_mul pb_sweepKR_h2 (pb_add (pb_mul (pb_const 16) hm) (pb_const 20))))
    (pb_mul hW (pb_lin 480 2000)))
    (pb_mul (pb_const 1900) hm)) (pb_const 1300)

private theorem pb_lroCost : PolyBounded (fun n => lroCost n (ffTotalWires n)) := by
  have hm := pb_ffTotalWires
  have hW : PolyBounded (fun n => n / 2 + 1) := pb_add pb_div2 (pb_const 1)
  have hW1 : PolyBounded (fun n => n / 2 + 2) := pb_add pb_div2 (pb_const 2)
  have hamp : PolyBounded ampR := pb_mono (fun n => by unfold ampR; omega) (pb_lin 2 8)
  have hA : PolyBounded (fun n => (n / 2 + 2) * (496 * (n / 2 + 2) + 288 * ffTotalWires n + 350) +
      sweepL (n / 2 + 1) * (32 * sweepS n + 50) + 2100 * ffTotalWires n + 1410) :=
    pb_add (pb_add (pb_add
      (pb_mul hW1 (pb_add (pb_add (pb_mul (pb_const 496) hW1) (pb_mul (pb_const 288) hm)) (pb_const 350)))
      (pb_mul pb_sweepL_h1 (pb_add (pb_mul (pb_const 32) pb_sweepS) (pb_const 50))))
      (pb_mul (pb_const 2100) hm)) (pb_const 1410)
  have hB : PolyBounded (fun n => sweepKR n (n / 2 + 1) *
      ((n / 2 + 2) * (496 * (n / 2 + 2) + 288 * ffTotalWires n + 350) +
       sweepL (n / 2 + 1) * (32 * sweepS n + 50) + 2100 * ffTotalWires n + 1410) +
      (n / 2 + 2) * (496 * (n / 2 + 2) + 96 * ffTotalWires n + 304) +
      sweepL (n / 2 + 1) * (32 * sweepS n + 30) +
      (n / 2 + 1) * (16 * (15 * ampR n) + 20) + 2020 * ffTotalWires n + 1230) :=
    pb_add (pb_add (pb_add (pb_add (pb_add (pb_mul pb_sweepKR_h1 hA)
      (pb_mul hW1 (pb_add (pb_add (pb_mul (pb_const 496) hW1) (pb_mul (pb_const 96) hm)) (pb_const 304))))
      (pb_mul pb_sweepL_h1 (pb_add (pb_mul (pb_const 32) pb_sweepS) (pb_const 30))))
      (pb_mul hW (pb_add (pb_mul (pb_const 16) (pb_mul (pb_const 15) hamp)) (pb_const 20))))
      (pb_mul (pb_const 2020) hm)) (pb_const 1230)
  unfold lroCost
  exact pb_add (pb_add (pb_mul (pb_sub_le pb_div2) hB) (pb_mul (pb_const 700000) pb_id)) (pb_const 1200000)

private theorem pb_roundOracleCost : PolyBounded (fun n => roundOracleCost n (ffTotalWires n)) := by
  have hm := pb_ffTotalWires
  have hW : PolyBounded (fun n => n / 2 + 2) := pb_add pb_div2 (pb_const 2)
  have hW1 : PolyBounded (fun n => (n / 2 + 2) + 1) := pb_add hW (pb_const 1)
  have hcu : PolyBounded (fun n => ctrlUICRegNACost (n / 2 + 2) (ffTotalWires n)) := by
    unfold ctrlUICRegNACost
    exact pb_add (pb_add
      (pb_mul hW1 (pb_mul hW1 (pb_mul hW1 (pb_add (pb_mul (pb_const 731000) hm) (pb_const 297000)))))
      (pb_mul (pb_const 30000) hm)) (pb_const 21000)
  have hts : PolyBounded (fun n => testStepCost (n / 2 + 2) (ffTotalWires n)) := by
    unfold testStepCost
    exact pb_add (pb_add hcu (pb_mul (pb_const 1400) hm)) (pb_const 300)
  have hbs : PolyBounded (fun n => baseSelectCost (n / 2 + 2) (sweepL (n / 2 + 2)) (sweepS n) (ffTotalWires n)) := by
    unfold baseSelectCost
    exact pb_add (pb_add (pb_add (pb_add (pb_add
      (pb_mul pb_sweepL_h2 (pb_add (pb_mul (pb_const 2)
        (pb_add (pb_add (pb_mul pb_sweepS (pb_add hts (pb_const 10))) (pb_mul (pb_const 16) pb_sweepS)) (pb_const 15)))
        (pb_const 10)))
      (pb_mul hW1 (pb_add (pb_add (pb_mul (pb_const 496) hW1) (pb_mul (pb_const 96) hm)) (pb_const 304))))
      (pb_mul hW (pb_add (pb_mul (pb_const 96) hm) (pb_const 17))))
      (pb_mul pb_sweepL_h2 (pb_add (pb_mul (pb_const 32) pb_sweepS) (pb_const 30))))
      (pb_mul (pb_const 2400) hm)) (pb_const 1400)
  have hkr : PolyBounded (fun n => kRunCost (n / 2 + 2) (sweepL (n / 2 + 2)) (sweepS n) (sweepKR n (n / 2 + 2)) (ffTotalWires n)) := by
    unfold kRunCost
    exact pb_add (pb_add (pb_add (pb_add
      (pb_mul pb_sweepKR_h2 (pb_add (pb_add hbs (pb_mul (pb_const 16) hm)) (pb_const 20)))
      (pb_mul hW1 (pb_add (pb_add (pb_mul (pb_const 496) hW1) (pb_mul (pb_const 96) hm)) (pb_const 304))))
      (pb_mul pb_sweepL_h2 (pb_add (pb_mul (pb_const 32) pb_sweepS) (pb_const 30))))
      (pb_mul (pb_const 1900) hm)) (pb_const 1200)
  have hsw : PolyBounded (fun n => sweepStepCost n (n / 2 + 2) (ffTotalWires n)) := by
    unfold sweepStepCost
    exact pb_add (pb_add (pb_add hkr (pb_mul hW (pb_lin 480 2000))) (pb_mul (pb_const 100) hm)) (pb_const 100)
  unfold roundOracleCost
  exact pb_add (pb_add (pb_mul pb_div2 hsw) (pb_mul (pb_const 1200000) pb_id)) (pb_const 1800000)

private theorem pb_findSplitDivisorCost :
    PolyBounded (fun n => findSplitDivisorCost (2 * n + 11) (n + 4) (ffTotalWires n)) := by
  have hm := pb_ffTotalWires
  have hT := pb_lin 2 11
  have hww := pb_addc 4
  have hww1 : PolyBounded (fun n => (n + 4) + 1) := pb_add hww (pb_const 1)
  have hcp : PolyBounded (fun n => clampPairCost (n + 4) (ffTotalWires n)) := by
    unfold clampPairCost
    exact pb_add (pb_add (pb_mul hww1 (pb_add (pb_mul (pb_const 10200) hm) (pb_const 1900)))
      (pb_mul (pb_const 10000) hm)) (pb_const 5600)
  have htc : PolyBounded (fun n => tryCandCost (n + 4) (ffTotalWires n)) := by
    unfold tryCandCost
    exact pb_add (pb_add
      (pb_mul hww1 (pb_add (pb_add (pb_mul hww1 (pb_add (pb_mul (pb_const 11600) hm) (pb_const 2000)))
        (pb_mul (pb_const 46000) hm)) (pb_const 16000)))
      (pb_mul (pb_const 52000) hm)) (pb_const 26000)
  have hshg : PolyBounded (fun n => shorHalfGcdCost (n + 4) (ffTotalWires n)) := by
    unfold shorHalfGcdCost
    exact pb_add (pb_add
      (pb_mul hww1 (pb_add (pb_add
        (pb_mul hww1 (pb_add (pb_add (pb_mul hww1 (pb_add (pb_mul (pb_const 124000) hm) (pb_const 22000)))
          (pb_mul (pb_const 132000) hm)) (pb_const 71000)))
        (pb_mul (pb_const 82000) hm)) (pb_const 46000)))
      (pb_mul (pb_const 22000) hm)) (pb_const 12000)
  have hcpa : PolyBounded (fun n => PvsBQP.Stage4.RMEmitPrimePower.cpAtCost ((n + 4) + 1) (n + 4) (ffTotalWires n)) := by
    unfold PvsBQP.Stage4.RMEmitPrimePower.cpAtCost
    exact pb_add (pb_add
      (pb_mul hww1 (pb_add (pb_add
        (pb_mul hww1 (pb_add (pb_add (pb_mul hww1 (pb_add (pb_mul (pb_const 10368) hm) (pb_const 3100)))
          (pb_mul (pb_const 24700) hm)) (pb_const 13800)))
        (pb_mul (pb_const 4800) hm)) (pb_const 2000)))
      (pb_mul (pb_const 3600) hm)) (pb_const 2200)
  have hnr : PolyBounded (fun n => scanNthRootsCost (n + 4) (ffTotalWires n)) := by
    unfold scanNthRootsCost nrStepCost
    exact pb_add (pb_add
      (pb_mul hww (pb_add (pb_add (pb_add (pb_add
        (pb_mul (pb_const 2) (pb_add (pb_add
          (pb_mul (pb_mul (pb_const 2) hww1) (pb_add (pb_add hcpa (pb_mul (pb_const 1000) hm)) (pb_const 350)))
          (pb_mul (pb_const 400) hm)) (pb_const 250)))
        htc) (pb_mul (pb_const 1500) hm)) (pb_const 1100)) (pb_const 8)))
      (pb_mul (pb_const 40) hm)) (pb_const 40)
  have hcfc : PolyBounded (fun n => cfCandCost (2 * n + 11) (n + 4) (ffTotalWires n)) := by
    unfold cfCandCost
    exact pb_add (pb_add (pb_add
      (pb_mul (pb_const 2) (pb_add (pb_add (pb_add
        (pb_mul hT (pb_add (pb_add
          (pb_mul hww1 (pb_add (pb_add (pb_mul hww1 (pb_add (pb_mul (pb_const 24384) hm) (pb_const 4206)))
            (pb_mul (pb_const 32200) hm)) (pb_const 16300)))
          (pb_mul (pb_const 28000) hm)) (pb_const 18160)))
        (pb_mul hww1 (pb_add (pb_mul (pb_const 1604) hm) (pb_const 504))))
        (pb_mul (pb_const 3500) hm)) (pb_const 2200)))
      hshg) (pb_mul (pb_const 600) hm)) (pb_const 500)
  have hscf : PolyBounded (fun n => scanCFCandsCost (2 * n + 11) (n + 4) (ffTotalWires n)) := by
    unfold scanCFCandsCost cfStepCost
    exact pb_add (pb_add
      (pb_mul hT (pb_add (pb_add (pb_add (pb_add (pb_mul (pb_const 2) hcfc) htc)
        (pb_mul (pb_const 2000) hm)) (pb_const 1500)) (pb_const 8)))
      (pb_mul (pb_const 40) hm)) (pb_const 40)
  have hfwd : PolyBounded (fun n => findSplitDivisorFwdCost (2 * n + 11) (n + 4) (ffTotalWires n)) := by
    unfold findSplitDivisorFwdCost
    exact pb_add (pb_add (pb_add (pb_add (pb_add (pb_add
      (pb_mul (pb_const 2) hcp)
      (pb_mul (pb_const 2) htc))
      (pb_mul (pb_const 2) (pb_add (pb_add
        (pb_mul hww1 (pb_add (pb_add
          (pb_mul hww1 (pb_add (pb_add (pb_mul hww1 (pb_add (pb_mul (pb_const 48768) hm) (pb_const 8412)))
            (pb_mul (pb_const 64400) hm)) (pb_const 32600)))
          (pb_mul (pb_const 57800) hm)) (pb_const 37000)))
        (pb_mul (pb_const 3400) hm)) (pb_const 2100))))
      hnr) hscf) (pb_mul (pb_const 4000) hm)) (pb_const 3000)
  unfold findSplitDivisorCost
  exact pb_add (pb_add (pb_add (pb_mul (pb_const 2) hfwd)
    (pb_mul hww1 (pb_add (pb_mul (pb_const 192) hm) (pb_const 40))))
    (pb_mul (pb_const 320) hm)) (pb_const 250)

private theorem pb_extractDivisorCost : PolyBounded (fun n => extractDivisorCost n (ffTotalWires n)) := by
  have hm := pb_ffTotalWires
  have hW : PolyBounded (fun n => n / 2 + 1) := pb_add pb_div2 (pb_const 1)
  have hW1 : PolyBounded (fun n => (n / 2 + 1) + 1) := pb_add hW (pb_const 1)
  have hlf : PolyBounded (fun n => levelFlagsCost (sweepS n) (kitaevCounterWidth (sweepS n)) (ffTotalWires n)) := by
    unfold levelFlagsCost
    have hS1 := pb_add pb_sweepS (pb_const 1)
    exact pb_add (pb_add (pb_add (pb_add
      (pb_mul (pb_mul (pb_const 2) pb_sweepS)
        (pb_add (pb_add (pb_mul pb_kcw (pb_add (pb_mul (pb_const 970) hm) (pb_const 320)))
          (pb_mul (pb_const 980) hm)) (pb_const 560)))
      (pb_mul (pb_const 4) (pb_mul pb_kcw (pb_add (pb_add (pb_add
        (pb_mul pb_kcw (pb_add (pb_mul (pb_const 20) hS1) (pb_const 25)))
        (pb_mul (pb_const 40) hS1)) (pb_mul (pb_const 200) hm)) (pb_const 180)))))
      (pb_mul pb_kcw (pb_add (pb_mul (pb_const 32000) hm) (pb_const 6000))))
      (pb_mul (pb_const 14000) hm)) (pb_const 12000)
  have hkd : PolyBounded (fun n => kitaevDecodeCost (sweepS n) (sweepL (n / 2 + 1)) (kitaevCounterWidth (sweepS n)) (ffTotalWires n)) := by
    unfold kitaevDecodeCost kitaevLevelCost
    exact pb_add (pb_add
      (pb_mul pb_sweepL_h1 (pb_add (pb_add (pb_add (pb_mul (pb_const 2) hlf) (pb_mul (pb_const 31000) hm)) (pb_const 9000)) (pb_const 10)))
      (pb_mul (pb_const 230) hm)) (pb_const 120)
  have hcfwd : PolyBounded (fun n => extCopyFwdCost n (n / 2 + 1) (ffTotalWires n)) := by
    unfold extCopyFwdCost
    exact pb_add (pb_add (pb_add (pb_add
      (pb_mul (pb_add (pb_mul (pb_mul (pb_const 2) pb_sweepL_h1) pb_sweepS) hW)
        (pb_add (pb_mul (pb_const 192) hm) (pb_const 40)))
      hkd) pb_findSplitDivisorCost) (pb_mul (pb_const 1500) hm)) (pb_const 1700)
  have hcmid : PolyBounded (fun n => extCopyMidCost n (ffTotalWires n)) := by
    unfold extCopyMidCost
    exact pb_add (pb_add (pb_mul (pb_addc 5) (pb_add (pb_mul (pb_const 3360) hm) (pb_const 636)))
      (pb_mul (pb_const 8200) hm)) (pb_const 5200)
  have hcopy : PolyBounded (fun n => extCopyCost n (n / 2 + 1) (ffTotalWires n)) := by
    unfold extCopyCost
    exact pb_add (pb_mul (pb_const 2) hcfwd) hcmid
  have hamp : PolyBounded ampR := pb_mono (fun n => by unfold ampR; omega) (pb_lin 2 8)
  have hsetup : PolyBounded (fun n => extSweepSetupCost n (n / 2 + 1) (ffTotalWires n)) := by
    unfold extSweepSetupCost
    exact pb_add (pb_add (pb_add (pb_add
      (pb_mul hW1 (pb_add (pb_add (pb_mul (pb_const 496) hW1) (pb_mul (pb_const 96) hm)) (pb_const 304)))
      (pb_mul pb_sweepL_h1 (pb_add (pb_mul (pb_const 64) pb_sweepS) (pb_const 60))))
      (pb_mul hW (pb_add (pb_add (pb_mul (pb_const 16) (pb_mul (pb_const 15) hamp)) (pb_mul (pb_const 210) hW)) (pb_const 500))))
      (pb_mul (pb_const 2600) hm)) (pb_const 1800)
  have hstep : PolyBounded (fun n => extSweepStepCost n (n / 2 + 1) (ffTotalWires n)) := by
    unfold extSweepStepCost
    exact pb_add (pb_add (pb_add hsetup
      (pb_mul pb_sweepKR_h1 (pb_add (pb_add hcopy (pb_mul (pb_const 16) hm)) (pb_const 20))))
      (pb_mul (pb_const 50) hm)) (pb_const 200)
  unfold extractDivisorCost
  exact pb_add (pb_add (pb_add
    (pb_mul (pb_sub_le pb_div2) hstep)
    (pb_mul (pb_const 4000000) (pb_pow (pb_addc 1) 2)))
    (pb_mul (pb_const 20) hm)) (pb_const 6500000)

private theorem pb_bfsStepDivCost :
    PolyBounded (fun n => bfsStepDivCost (ffW n) (ffR n) (ffTotalWires n)) := by
  have hm := pb_ffTotalWires
  have hww := pb_ffW
  have hww1 : PolyBounded (fun n => ffW n + 1) := pb_add hww (pb_const 1)
  have hdq : PolyBounded (fun n => divQuotCost (ffW n) (ffTotalWires n)) := by
    unfold divQuotCost
    exact pb_add (pb_add
      (pb_mul hww1 (pb_add (pb_add (pb_mul hww1 (pb_add (pb_mul (pb_const 5760) hm) (pb_const 1000)))
        (pb_mul (pb_const 8800) hm)) (pb_const 4600)))
      (pb_mul (pb_const 8200) hm)) (pb_const 5200)
  have hwc : PolyBounded (fun n => rsWriteChildrenCost (ffW n - 1) (ffW n) (ffTotalWires n)) := by
    unfold rsWriteChildrenCost
    exact pb_add (pb_add
      (pb_mul (pb_sub_le hww) (pb_add (pb_add (pb_mul hww1 (pb_add (pb_mul (pb_const 576) hm) (pb_const 72)))
        (pb_mul (pb_const 1150) hm)) (pb_const 420)))
      (pb_mul (pb_const 320) hm)) (pb_const 250)
  have hoh : PolyBounded (fun n => rsOhUpdateCost (ffW n) (ffTotalWires n)) := by
    unfold rsOhUpdateCost
    exact pb_add (pb_add (pb_mul (pb_const 2) (pb_mul hww (pb_add (pb_mul (pb_const 390) hm) (pb_const 100))))
      (pb_mul (pb_const 500) hm)) (pb_const 300)
  unfold bfsStepDivCost
  exact pb_add (pb_add (pb_add (pb_add (pb_add (pb_add
    (pb_mul (pb_const 2) hdq)
    (pb_mul (pb_const 2) (pb_mul pb_ffR (pb_add (pb_mul (pb_const 16) hww1) (pb_const 20)))))
    (pb_mul (pb_const 2) (pb_mul hww1 (pb_add (pb_mul (pb_const 768) hm) (pb_const 120)))))
    hwc) hoh) (pb_mul (pb_const 5200) hm)) (pb_const 2600)

private theorem pb_finalCheckCost :
    PolyBounded (fun n => finalCheckCost (ffW n) (ffTotalWires n)) := by
  have hm := pb_ffTotalWires
  have hww := pb_ffW
  have hww1 : PolyBounded (fun n => ffW n + 1) := pb_add hww (pb_const 1)
  have hfc : PolyBounded (fun n => (ffW n + 1) * ((ffW n + 1) * (5760 * ffTotalWires n + 990) +
      21900 * ffTotalWires n + 7760) + 23500 * ffTotalWires n + 12000) :=
    pb_add (pb_add
      (pb_mul hww1 (pb_add (pb_add (pb_mul hww1 (pb_add (pb_mul (pb_const 5760) hm) (pb_const 990)))
        (pb_mul (pb_const 21900) hm)) (pb_const 7760)))
      (pb_mul (pb_const 23500) hm)) (pb_const 12000)
  unfold finalCheckCost
  exact pb_add (pb_add
    (pb_mul (pb_sub_le (pb_mul (pb_const 2) hww)) (pb_add (pb_add hfc (pb_mul (pb_const 790) hm)) (pb_const 160)))
    (pb_mul (pb_const 2900) hm)) (pb_const 1500)

private theorem pb_ffRoundStepCost : PolyBounded ffRoundStepCost := by
  have hm := pb_ffTotalWires
  unfold ffRoundStepCost; dsimp only
  exact pb_add (pb_add (pb_add (pb_add (pb_add (pb_add (pb_add
    pb_lroCost pb_roundOracleCost) pb_extractDivisorCost) pb_bfsStepDivCost)
    (pb_mul pb_ffR (pb_add (pb_add (pb_mul (pb_const 64) pb_totalCopies)
      (pb_mul (pb_const 48) pb_roundOracleWires)) (pb_const 220))))
    (pb_mul (pb_const 210) hm))
    (pb_mul (pb_const 18600) (pb_pow (pb_addc 1) 2))) (pb_const 38010)

/-- Full `n ≥ 6` emitter for `encodeQuantumCircuit (factoringFamily n)`. -/
private def emitFactoringGe6_103 : Stmt 103 :=
  .seq computeOuterParamsA103
  (.seq computeOuterParamsB103
  (.seq emitFFHeader103
  (.seq emitFFPrefix103
  (.seq (addLin 96 103 0 2 6)
  (.seq emitFFRounds103
        emitFFFinal103)))))

private def ffGe6Cost (n : Nat) : Nat :=
  let m := ffTotalWires n
  (n / 2) * computeSweepWiresStepCost n (n / 2 + 2) m +
  ffR n * (ffRoundStepCost n + 4) +
  finalCheckCost (ffW n) m +
  ffR n * (16 * totalCopies n + 16 * roundOracleWires n + 40) +
  (n / 2) * (n * (1300 * m + 300) + 7000 * m + 4010) +
  (n + 5) * (96 * (n + 5) + 96 * (3 * n + 16) + 27) +
  600 * m + 18000000 * (n + 1) ^ 3 + 10000000

private theorem pb_ffGe6Cost : PolyBounded ffGe6Cost := by
  have hm := pb_ffTotalWires
  unfold ffGe6Cost; dsimp only
  exact pb_add (pb_add (pb_add (pb_add (pb_add (pb_add (pb_add (pb_add
    (pb_mul pb_div2 pb_computeSweepWiresStepCost)
    (pb_mul pb_ffR (pb_add pb_ffRoundStepCost (pb_const 4))))
    pb_finalCheckCost)
    (pb_mul pb_ffR (pb_add (pb_add (pb_mul (pb_const 16) pb_totalCopies)
      (pb_mul (pb_const 16) pb_roundOracleWires)) (pb_const 40))))
    (pb_mul pb_div2 (pb_add (pb_add (pb_mul pb_id (pb_add (pb_mul (pb_const 1300) hm) (pb_const 300)))
      (pb_mul (pb_const 7000) hm)) (pb_const 4010))))
    (pb_mul (pb_addc 5) (pb_add (pb_add (pb_mul (pb_const 96) (pb_addc 5))
      (pb_mul (pb_const 96) (pb_lin 3 16))) (pb_const 27))))
    (pb_mul (pb_const 600) hm))
    (pb_mul (pb_const 18000000) (pb_pow (pb_addc 1) 3))) (pb_const 10000000)

private theorem ffWireMap_outWire (n : Nat) :
    (ffWireMap n ⟨ffOutWire n, ffOutWire_lt n⟩).val = ffOutWire n - n := by
  unfold ffWireMap
  have hge : ¬ ffOutWire n < n := by have := ffOutWire_sub n; omega
  rw [dite_eq_right hge]

private theorem emitFactoringGe6_103_spec {w : List OutSym} (n : Nat) (hn : 6 ≤ n)
    (ρ : Regs 103) (pos : Nat) (hz : ZeroLt103 96 ρ) (h96 : ρ 96 = n)
    (h97 : ρ 97 = 0) (h98 : ρ 98 = 0) (h99 : ρ 99 = 0)
    (h100 : ρ 100 = 0) (h101 : ρ 101 = 0) (h102 : ρ 102 = 0) (h103 : ρ 103 = 0) :
    ∃ ρ', ZeroLt103 96 ρ' ∧
      Runs w emitFactoringGe6_103 ρ pos ρ' pos (ffGe6Cost n)
        (encodeQuantumCircuit (factoringFamily n)) := by
  have sA := computeOuterParamsA103_spec (w := w) n hn ρ pos hz h96 h97 h98
  obtain ⟨ρA, hρA⟩ : ∃ x : Regs 103, x = setR (setR ρ 98 (roundOracleWires n)) 97 (totalCopies n) := ⟨_, rfl⟩
  rw [← hρA] at sA
  have hA_z : ZeroLt103 96 ρA := fun i hi => by
    rw [hρA, setR104_ne (by omega), setR104_ne (by omega)]; exact hz i hi
  have hA_96 : ρA 96 = n := by rw [hρA, setR104_ne (by decide), setR104_ne (by decide), h96]
  have hA_97 : ρA 97 = totalCopies n := by rw [hρA, setR_same]
  have hA_98 : ρA 98 = roundOracleWires n := by rw [hρA, setR104_ne (by decide), setR_same]
  have hA_99 : ρA 99 = 0 := by rw [hρA, setR104_ne (by decide), setR104_ne (by decide), h99]
  have hA_100 : ρA 100 = 0 := by rw [hρA, setR104_ne (by decide), setR104_ne (by decide), h100]
  have hA_101 : ρA 101 = 0 := by rw [hρA, setR104_ne (by decide), setR104_ne (by decide), h101]
  have hA_102 : ρA 102 = 0 := by rw [hρA, setR104_ne (by decide), setR104_ne (by decide), h102]
  have hA_103 : ρA 103 = 0 := by rw [hρA, setR104_ne (by decide), setR104_ne (by decide), h103]
  have sB := computeOuterParamsB103_spec (w := w) n ρA pos (fun i hi => hA_z i (by omega))
    hA_96 hA_97 hA_98 hA_99 hA_100 hA_101
  obtain ⟨ρB, hρB⟩ : ∃ x : Regs 103,
      x = setR (setR (setR ρA 99 (ffExtWork n - n)) 100 (ffSubWork n - n)) 101 (ffTotalWires n - n) := ⟨_, rfl⟩
  rw [← hρB] at sB
  have hB_z : ZeroLt103 96 ρB := fun i hi => by
    rw [hρB, setR104_ne (by omega), setR104_ne (by omega), setR104_ne (by omega)]; exact hA_z i hi
  have hB_96 : ρB 96 = n := by rw [hρB, setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hA_96]
  have hB_97 : ρB 97 = totalCopies n := by rw [hρB, setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hA_97]
  have hB_98 : ρB 98 = roundOracleWires n := by rw [hρB, setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hA_98]
  have hB_99 : ρB 99 = ffExtWork n - n := by rw [hρB, setR104_ne (by decide), setR104_ne (by decide), setR_same]
  have hB_100 : ρB 100 = ffSubWork n - n := by rw [hρB, setR104_ne (by decide), setR_same]
  have hB_101 : ρB 101 = ffTotalWires n - n := by rw [hρB, setR_same]
  have hB_102 : ρB 102 = 0 := by rw [hρB, setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hA_102]
  have hB_103 : ρB 103 = 0 := by rw [hρB, setR104_ne (by decide), setR104_ne (by decide), setR104_ne (by decide), hA_103]
  have sH := emitFFHeader103_spec (w := w) n ρB pos (fun i hi => hB_z i (by omega)) hB_96 hB_101
  have sP := emitFFPrefix103_spec (w := w) n hn ρB pos hB_z hB_96 hB_100 hB_101
  have sR0 := addLin_spec (w := w) 96 103 0 (by decide) (by decide) (by decide) 2 6 ρB pos (hB_z 0 (by decide))
  rw [hB_96, hB_103, Nat.zero_add, ← ffR_eq n] at sR0
  obtain ⟨ρC, hρC⟩ : ∃ x : Regs 103, x = setR ρB 103 (ffR n) := ⟨_, rfl⟩
  rw [← hρC] at sR0
  have sR := emitFFRounds103_spec (w := w) n hn (ffR n) 0 (by omega) ρC pos
    (fun i hi => by rw [hρC, setR104_ne (by omega)]; exact hB_z i hi)
    (by rw [hρC, setR104_ne (by decide), hB_96])
    (by rw [hρC, setR104_ne (by decide), hB_97])
    (by rw [hρC, setR104_ne (by decide), hB_98])
    (by rw [hρC, setR104_ne (by decide), hB_99])
    (by rw [hρC, setR104_ne (by decide), hB_100])
    (by rw [hρC, setR104_ne (by decide), hB_102])
    (by rw [hρC, setR_same])
  obtain ⟨ρD, hρD⟩ : ∃ x : Regs 103, x = setR (setR ρC 102 (0 + ffR n)) 103 0 := ⟨_, rfl⟩
  rw [← hρD] at sR
  have hD_z : ZeroLt103 96 ρD := fun i hi => by
    rw [hρD, setR104_ne (by omega), setR104_ne (by omega), hρC, setR104_ne (by omega)]; exact hB_z i hi
  have sF := emitFFFinal103_spec (w := w) n ρD pos hD_z
    (by rw [hρD, setR104_ne (by decide), setR104_ne (by decide), hρC, setR104_ne (by decide), hB_96])
    (by rw [hρD, setR104_ne (by decide), setR104_ne (by decide), hρC, setR104_ne (by decide), hB_100])
  have hseq := runs_seq sA (runs_seq sB (runs_seq sH (runs_seq sP (runs_seq sR0 (runs_seq sR sF)))))
  simp only [List.nil_append] at hseq
  have hOut : encodeHeader (ffTotalWires n - n) (ffOutWire n - n) ++
      (encodeQuantumGates ((compile (ffTotalWires n) (ffPrefixAG n)).map (mapQGate (ffWireMap n) (ffWireMap_inj n))) ++
      (encodeQuantumGates ((ffRoundsBody n (ffR n) 0 (by omega)).map (mapQGate (ffWireMap n) (ffWireMap_inj n))) ++
       encodeQuantumGates ((compile (ffTotalWires n) (ffFinalAG n)).map (mapQGate (ffWireMap n) (ffWireMap_inj n))))) =
      encodeQuantumCircuit (factoringFamily n) := by
    unfold encodeQuantumCircuit factoringFamily
    rw [dite_eq_right (by omega : ¬ n < 6)]
    dsimp only
    rw [ffWireMap_outWire n]
    congr 1
    rw [← encodeQuantumGates_append, ← encodeQuantumGates_append, ← List.map_append, ← List.map_append,
        ffRoundsBody_append_final n (ffR n) 0 (by omega)]
    rfl
  rw [hOut] at hseq
  refine ⟨ρD, hD_z, runs_mono ?_ hseq⟩
  unfold ffGe6Cost; dsimp only
  have hm_eq : n + (ffTotalWires n - n) = ffTotalWires n := by have := ffTotalWires_ge_n n; omega
  rw [hm_eq]
  have hro_le : roundOracleWires n ≤ ffTotalWires n := by
    have := ffQBlock_le n 0 (by unfold ffR; omega); omega
  have hew_le : ffExtWork n - n ≤ ffTotalWires n := by have := ffExtWork_end_le_total n; omega
  have hsw_le : ffSubWork n - n ≤ ffTotalWires n := by have := ffTotalWires_sub n; omega
  have how_le : ffOutWire n - n ≤ ffTotalWires n := by
    have h1 := ffSubWork_sub n; have h2 := ffExtWork_sub n; have h3 := ffQBlockBase_sub n
    have h4 := ffRfBase_sub n; have h5 := ffOutWire_sub n; omega
  have hP23 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hP13 : n + 1 ≤ (n + 1) ^ 3 := by
    simpa [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 3)
  omega

/-- Top-level register-machine emitter for `factoringFamily : QuantumFamily` (all `n : Nat`). -/
private def emitFactoringFamily103 : Stmt 103 :=
  .seq (moveRegFF 0 96)
  (.seq (addCopies 96 0 1 1)
  (.seq (.dec 0)
  (.seq (.dec 0)
  (.seq (.dec 0)
  (.seq (.dec 0)
  (.seq (.dec 0)
  (.seq (.inc 2)
  (.seq (.whileNZ 0 (.seq (zeroReg 0) (.seq (.dec 2) emitFactoringGe6_103)))
        (.whileNZ 2 (.seq (.dec 2) (.seq (.inc 0) (emitQHeader 0 1 2 3 4 5))))))))))))

private def ffEmitTotalCost (n : Nat) : Nat :=
  ffGe6Cost n + 50 * n + 1000

private theorem pb_ffEmitTotalCost : PolyBounded ffEmitTotalCost :=
  pb_add (pb_add pb_ffGe6Cost (pb_mul (pb_const 50) pb_id)) (pb_const 1000)

/-- **PROVED (zero `sorry`).** The full coherent Shor factoring quantum circuit family
    `factoringFamily` is polynomial-time uniform (`PUniformQuantum factoringFamily`). -/
theorem factoringFamily_pUniform : PUniformQuantum factoringFamily := by
  unfold PUniformQuantum
  refine PvsBQP.Stage4.PolySize.polyTime_of_rm emitFactoringFamily103
    (fun n => encodeQuantumCircuit (factoringFamily n))
    ffEmitTotalCost pb_ffEmitTotalCost
    (fun n => by
      have h0 : regs0 103 n 0 = n := by unfold regs0; simp
      have hz1 : ∀ i : Fin 104, 1 ≤ i.val → regs0 103 n i = 0 := fun i hi => by
        unfold regs0; split
        · next he => omega
        · rfl
      have s1 := moveRegFF_spec (w := []) 0 96 (by decide) n (regs0 103 n) 0 h0
      obtain ⟨ρ1, hρ1⟩ : ∃ x : Regs 103, x = setR (setR (regs0 103 n) 0 0) 96 (regs0 103 n 96 + n) := ⟨_, rfl⟩
      rw [← hρ1] at s1
      have h1_96 : ρ1 96 = n := by rw [hρ1, setR_same, hz1 96 (by decide), Nat.zero_add]
      have h1_ne96 : ∀ i : Fin 104, i.val ≠ 96 → ρ1 i = 0 := fun i hi => by
        rw [hρ1, setR104_ne hi]
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same]
        · rw [setR104_ne hi0]; exact hz1 i (by omega)
      have s2 := addCopies_spec (w := []) 96 0 1 (by decide) (by decide) (by decide) 1 ρ1 0 (h1_ne96 1 (by decide))
      rw [h1_96, h1_ne96 0 (by decide), Nat.zero_add, Nat.one_mul] at s2
      obtain ⟨ρ2, hρ2⟩ : ∃ x : Regs 103, x = setR ρ1 0 n := ⟨_, rfl⟩
      rw [← hρ2] at s2
      have sd1 := runs_dec (w := []) (0 : Fin 104) ρ2 0
      rw [show ρ2 0 = n by rw [hρ2, setR_same]] at sd1
      have sd2 := runs_dec (w := []) (0 : Fin 104) (setR ρ2 0 (n - 1)) 0
      rw [setR_same] at sd2
      have sd3 := runs_dec (w := []) (0 : Fin 104) (setR (setR ρ2 0 (n - 1)) 0 (n - 1 - 1)) 0
      rw [setR_same] at sd3
      have sd4 := runs_dec (w := []) (0 : Fin 104) (setR (setR (setR ρ2 0 (n - 1)) 0 (n - 1 - 1)) 0 (n - 1 - 1 - 1)) 0
      rw [setR_same] at sd4
      have sd5 := runs_dec (w := []) (0 : Fin 104) (setR (setR (setR (setR ρ2 0 (n - 1)) 0 (n - 1 - 1)) 0 (n - 1 - 1 - 1)) 0 (n - 1 - 1 - 1 - 1)) 0
      rw [setR_same] at sd5
      have hd_eq : setR (setR (setR (setR (setR ρ2 0 (n - 1)) 0 (n - 1 - 1)) 0 (n - 1 - 1 - 1)) 0 (n - 1 - 1 - 1 - 1)) 0 (n - 1 - 1 - 1 - 1 - 1) =
          setR ρ1 0 (n - 5) := by
        funext i; by_cases hi : i = 0
        · subst hi; simp [setR]; omega
        · rw [hρ2]; simp [setR, hi]
      rw [hd_eq] at sd5
      obtain ⟨ρ3, hρ3⟩ : ∃ x : Regs 103, x = setR ρ1 0 (n - 5) := ⟨_, rfl⟩
      rw [← hρ3] at sd5
      have si2 := runs_inc (w := []) (2 : Fin 104) ρ3 0
      rw [show ρ3 2 = 0 by rw [hρ3, setR104_ne (by decide), h1_ne96 2 (by decide)], Nat.zero_add] at si2
      obtain ⟨ρ4, hρ4⟩ : ∃ x : Regs 103, x = setR ρ3 2 1 := ⟨_, rfl⟩
      rw [← hρ4] at si2
      have h4_0 : ρ4 0 = n - 5 := by rw [hρ4, setR104_ne (by decide), hρ3, setR_same]
      have h4_2 : ρ4 2 = 1 := by rw [hρ4, setR_same]
      by_cases hlt : n < 6
      · -- Branch n < 6: skip whileNZ 0, run whileNZ 2 once to emit encodeHeader 1 0
        have hw0 := runs_whileNZ_zero (w := []) (0 : Fin 104)
          (.seq (zeroReg 0) (.seq (.dec 2) emitFactoringGe6_103)) ρ4 0 (by rw [h4_0]; omega)
        have sDec2 := runs_dec (w := []) (2 : Fin 104) ρ4 0
        rw [h4_2] at sDec2
        obtain ⟨ρ5, hρ5⟩ : ∃ x : Regs 103, x = setR ρ4 2 0 := ⟨_, rfl⟩
        rw [← hρ5] at sDec2
        have sInc0 := runs_inc (w := []) (0 : Fin 104) ρ5 0
        rw [show ρ5 0 = 0 by rw [hρ5, setR104_ne (by decide), h4_0]; omega, Nat.zero_add] at sInc0
        obtain ⟨ρ6, hρ6⟩ : ∃ x : Regs 103, x = setR ρ5 0 1 := ⟨_, rfl⟩
        rw [← hρ6] at sInc0
        have h6_z : ∀ j : Fin 104, j.val ≠ 0 → j.val ≠ 96 → ρ6 j = 0 := fun j hj0 hj96 => by
          rw [hρ6, setR104_ne hj0, hρ5]
          by_cases hj2 : j.val = 2
          · have : j = 2 := Fin.ext hj2; subst this; rw [setR_same]
          · rw [setR104_ne hj2, hρ4, setR104_ne hj2, hρ3, setR104_ne hj0, h1_ne96 j hj96]
        have sHdr := emitQHeader_spec (w := []) (k := 103) 0 1 2 3 4 5
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ρ6 0 (h6_z 2 (by decide) (by decide)) (h6_z 3 (by decide) (by decide))
          (h6_z 4 (by decide) (by decide)) (h6_z 5 (by decide) (by decide))
        rw [show ρ6 0 = 1 by rw [hρ6, setR_same], h6_z 1 (by decide) (by decide)] at sHdr
        have hBody := runs_seq sDec2 (runs_seq sInc0 sHdr)
        simp only [List.nil_append] at hBody
        have hw2_done := runs_whileNZ_zero (w := []) (2 : Fin 104)
          (.seq (.dec 2) (.seq (.inc 0) (emitQHeader 0 1 2 3 4 5))) ρ6 0 (h6_z 2 (by decide) (by decide))
        have hw2 := runs_whileNZ_succ (w := []) (2 : Fin 104) _ (by rw [h4_2]; omega) hBody hw2_done
        simp only [List.append_nil] at hw2
        have hAll := runs_seq s1 (runs_seq s2 (runs_seq sd1 (runs_seq sd2 (runs_seq sd3
          (runs_seq sd4 (runs_seq sd5 (runs_seq si2 (runs_seq hw0 hw2))))))))
        simp only [List.nil_append] at hAll
        have hOut : encodeHeader 1 0 = encodeQuantumCircuit (factoringFamily n) := by
          unfold encodeQuantumCircuit factoringFamily
          rw [dite_eq_left hlt]
          simp [encodeQuantumGates]
        rw [hOut] at hAll
        refine ⟨ρ6, 0, runs_mono ?_ hAll⟩
        unfold ffEmitTotalCost; omega
      · -- Branch 6 ≤ n: run whileNZ 0 once (emitFactoringGe6_103), skip whileNZ 2
        have hn : 6 ≤ n := by omega
        have sZ0 := zeroReg_spec (w := []) 0 (n - 5) ρ4 0 h4_0
        obtain ⟨ρ5, hρ5⟩ : ∃ x : Regs 103, x = setR ρ4 0 0 := ⟨_, rfl⟩
        rw [← hρ5] at sZ0
        have sD2 := runs_dec (w := []) (2 : Fin 104) ρ5 0
        rw [show ρ5 2 = 1 by rw [hρ5, setR104_ne (by decide), h4_2]] at sD2
        obtain ⟨ρ6, hρ6⟩ : ∃ x : Regs 103, x = setR ρ5 2 0 := ⟨_, rfl⟩
        rw [← hρ6] at sD2
        have h6_ne96 : ∀ i : Fin 104, i.val ≠ 96 → ρ6 i = 0 := fun i hi => by
          rw [hρ6]
          by_cases hi2 : i.val = 2
          · have : i = 2 := Fin.ext hi2; subst this; rw [setR_same]
          · rw [setR104_ne hi2, hρ5]
            by_cases hi0 : i.val = 0
            · have : i = 0 := Fin.ext hi0; subst this; rw [setR_same]
            · rw [setR104_ne hi0, hρ4, setR104_ne hi2, hρ3, setR104_ne hi0, h1_ne96 i hi]
        have h6_96 : ρ6 96 = n := by
          rw [hρ6, setR104_ne (by decide), hρ5, setR104_ne (by decide), hρ4, setR104_ne (by decide),
              hρ3, setR104_ne (by decide), h1_96]
        obtain ⟨ρ7, h7_z, sGe6⟩ := emitFactoringGe6_103_spec (w := []) n hn ρ6 0
          (fun i hi => h6_ne96 i (by omega)) h6_96
          (h6_ne96 97 (by decide)) (h6_ne96 98 (by decide)) (h6_ne96 99 (by decide))
          (h6_ne96 100 (by decide)) (h6_ne96 101 (by decide)) (h6_ne96 102 (by decide))
          (h6_ne96 103 (by decide))
        have hBody := runs_seq sZ0 (runs_seq sD2 sGe6)
        simp only [List.nil_append] at hBody
        have hw0_done := runs_whileNZ_zero (w := []) (0 : Fin 104)
          (.seq (zeroReg 0) (.seq (.dec 2) emitFactoringGe6_103)) ρ7 0 (h7_z 0 (by decide))
        have hw0 := runs_whileNZ_succ (w := []) (0 : Fin 104) _ (by rw [h4_0]; omega) hBody hw0_done
        have hw2 := runs_whileNZ_zero (w := []) (2 : Fin 104)
          (.seq (.dec 2) (.seq (.inc 0) (emitQHeader 0 1 2 3 4 5))) ρ7 0 (h7_z 2 (by decide))
        have hAll := runs_seq s1 (runs_seq s2 (runs_seq sd1 (runs_seq sd2 (runs_seq sd3
          (runs_seq sd4 (runs_seq sd5 (runs_seq si2 (runs_seq hw0 hw2))))))))
        simp only [List.nil_append, List.append_nil] at hAll
        refine ⟨ρ7, 0, runs_mono ?_ hAll⟩
        unfold ffEmitTotalCost; omega)

/-- **HEADLINE THEOREM (Gap B3 closed, zero `sorry`, standard axioms only):**
    Factoring is in uniform BQP (`FactoringInUniformBQPOpen`). -/
theorem factoringInUniformBQP : FactoringInUniformBQPOpen :=
  factoringFamily_uniform_implies_open factoringFamily_pUniform

end PvsBQP.Stage4.RMEmitFactoring
