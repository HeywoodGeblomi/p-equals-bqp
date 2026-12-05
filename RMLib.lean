import RMCore

/-!
# A verified library of counter-machine programs

`Runs w s ρ p ρ' p' C out`: program `s` runs from `(ρ, p)` to `(ρ', p')` with cost at most `C`
and output `out`. Generic counted loops (`Runs.loop`) and macros with frame lemmas:
`clear`, `move`, `copy`, `double`, `halve`, `emitNat` (binary output of `encodeNat`),
`readNat` (binary input), `sub` (saturating subtraction).
-/

namespace PvsBQP
namespace RM

section Basics
variable {k : Nat} (w : List OutSym)

def Runs (s : Stmt k) (ρ : Regs k) (p : Nat) (ρ' : Regs k) (p' : Nat) (C : Nat)
    (out : List OutSym) : Prop :=
  ∃ c, c ≤ C ∧ Exec w s ρ p ρ' p' c out

variable {w}

theorem Runs.mono {s : Stmt k} {ρ p ρ' p' C C' out} (h : Runs w s ρ p ρ' p' C out) (hC : C ≤ C') :
    Runs w s ρ p ρ' p' C' out := by
  obtain ⟨c, hc, he⟩ := h; exact ⟨c, by omega, he⟩

theorem Runs.seq {a b : Stmt k} {ρ p ρ1 p1 ρ2 p2 C1 C2 o1 o2}
    (h1 : Runs w a ρ p ρ1 p1 C1 o1) (h2 : Runs w b ρ1 p1 ρ2 p2 C2 o2) :
    Runs w (.seq a b) ρ p ρ2 p2 (C1 + C2) (o1 ++ o2) := by
  obtain ⟨c1, h1c, e1⟩ := h1; obtain ⟨c2, h2c, e2⟩ := h2
  exact ⟨c1 + c2, by omega, Exec.seq e1 e2⟩

theorem Runs.out {s : Stmt k} {ρ p ρ' p' C out out'} (h : Runs w s ρ p ρ' p' C out) (e : out = out') :
    Runs w s ρ p ρ' p' C out' := e ▸ h

theorem Runs.skip (ρ : Regs k) (p : Nat) : Runs w .skip ρ p ρ p 0 [] := ⟨0, Nat.le_refl _, Exec.skip ρ p⟩
theorem Runs.inc (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.inc r) ρ p (setR ρ r (ρ r + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc r ρ p⟩
theorem Runs.dec (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.dec r) ρ p (setR ρ r (ρ r - 1)) p 2 [] := ⟨2, Nat.le_refl _, Exec.dec r ρ p⟩
theorem Runs.emit (s : OutSym) (ρ : Regs k) (p : Nat) : Runs w (.emit s) ρ p ρ p 1 [s] :=
  ⟨1, Nat.le_refl _, Exec.emit s ρ p⟩
theorem Runs.adv (ρ : Regs k) (p : Nat) : Runs w .adv ρ p ρ (min (p + 1) w.length) 1 [] :=
  ⟨1, Nat.le_refl _, Exec.adv ρ p⟩
theorem Runs.rewind (ρ : Regs k) (p : Nat) : Runs w .rewind ρ p ρ 0 (p + 2) [] :=
  ⟨p + 2, Nat.le_refl _, Exec.rewind ρ p⟩

theorem Runs.ifZT {r : Fin (k + 1)} {a b : Stmt k} {ρ p ρ' p' C o} (hz : ρ r = 0)
    (h : Runs w a ρ p ρ' p' C o) : Runs w (.ifZ r a b) ρ p ρ' p' (C + 4) o := by
  obtain ⟨c, hc, e⟩ := h; exact ⟨c + 2, by omega, Exec.ifZT hz e⟩

theorem Runs.ifZF {r : Fin (k + 1)} {a b : Stmt k} {ρ p ρ' p' C o} (hz : ρ r ≠ 0)
    (h : Runs w b ρ p ρ' p' C o) : Runs w (.ifZ r a b) ρ p ρ' p' (C + 4) o := by
  obtain ⟨c, hc, e⟩ := h; exact ⟨c + 4, by omega, Exec.ifZF hz e⟩

theorem Runs.ifSymT {s : Option OutSym} {a b : Stmt k} {ρ p ρ' p' C o} (hs : w[p]? = s)
    (h : Runs w a ρ p ρ' p' C o) : Runs w (.ifSym s a b) ρ p ρ' p' (C + 2) o := by
  obtain ⟨c, hc, e⟩ := h; exact ⟨c + 1, by omega, Exec.ifSymT hs e⟩

theorem Runs.ifSymF {s : Option OutSym} {a b : Stmt k} {ρ p ρ' p' C o} (hs : w[p]? ≠ s)
    (h : Runs w b ρ p ρ' p' C o) : Runs w (.ifSym s a b) ρ p ρ' p' (C + 2) o := by
  obtain ⟨c, hc, e⟩ := h; exact ⟨c + 2, by omega, Exec.ifSymF hs e⟩

theorem range_succ_flatMap {α : Type} (m : Nat) (O : Nat → List α) :
    (List.range (m + 1)).flatMap O = O 0 ++ (List.range m).flatMap (fun i => O (i + 1)) := by
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

/-- **Counted loops.** An invariant indexed by the iteration number, `m` iterations of cost
    `≤ C` each; the output is the concatenation of the per-iteration outputs. -/
theorem Runs.loop (r : Fin (k + 1)) (body : Stmt k) (C : Nat) :
    ∀ (m : Nat) (Inv : Nat → Regs k → Nat → Prop) (O : Nat → List OutSym),
      (∀ i < m, ∀ ρ p, Inv i ρ p → ρ r ≠ 0) → (∀ ρ p, Inv m ρ p → ρ r = 0) →
      (∀ i < m, ∀ ρ p, Inv i ρ p → ∃ ρ' p', Inv (i + 1) ρ' p' ∧ Runs w body ρ p ρ' p' C (O i)) →
      ∀ ρ p, Inv 0 ρ p → ∃ ρ' p', Inv m ρ' p' ∧
        Runs w (.whileNZ r body) ρ p ρ' p' (m * (C + 4) + 2) ((List.range m).flatMap O) := by
  intro m
  induction m with
  | zero =>
    intro Inv O _ hz _ ρ p h0
    exact ⟨ρ, p, h0, 2, by omega, Exec.whileZ (hz ρ p h0)⟩
  | succ m ih =>
    intro Inv O hnz hz hb ρ p h0
    obtain ⟨ρ1, p1, h1, c1, hc1, e1⟩ := hb 0 (by omega) ρ p h0
    obtain ⟨ρ', p', hm, c2, hc2, e2⟩ := ih (fun i => Inv (i + 1)) (fun i => O (i + 1))
      (fun i hi => hnz (i + 1) (by omega)) (fun ρ p h => hz ρ p h)
      (fun i hi => hb (i + 1) (by omega)) ρ1 p1 h1
    refine ⟨ρ', p', hm, c1 + c2 + 4, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [range_succ_flatMap]
      exact Exec.whileS (hnz 0 (by omega) ρ p h0) e1 e2

@[simp] theorem flatMap_nil_fun {α β : Type} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] := by
  induction l <;> simp_all

end Basics

/-! ## Frames -/

section Frames
variable {k : Nat}

/-- `ρ'` agrees with `ρ` outside the registers in `L`. -/
def Frame (L : List (Fin (k + 1))) (ρ ρ' : Regs k) : Prop := ∀ j, j ∉ L → ρ' j = ρ j

theorem Frame.refl (L : List (Fin (k + 1))) (ρ : Regs k) : Frame L ρ ρ := fun _ _ => rfl

theorem Frame.trans {L : List (Fin (k + 1))} {ρ ρ1 ρ2 : Regs k} (h1 : Frame L ρ ρ1) (h2 : Frame L ρ1 ρ2) :
    Frame L ρ ρ2 := fun j hj => (h2 j hj).trans (h1 j hj)

theorem Frame.mono {L L' : List (Fin (k + 1))} {ρ ρ' : Regs k} (h : Frame L ρ ρ') (hL : ∀ j ∈ L, j ∈ L') :
    Frame L' ρ ρ' := fun j hj => h j (fun hm => hj (hL j hm))

theorem Frame.setR (L : List (Fin (k + 1))) (ρ : Regs k) (r : Fin (k + 1)) (v : Nat) (hr : r ∈ L) :
    Frame L ρ (setR ρ r v) := by
  intro j hj
  have : j ≠ r := fun e => hj (e ▸ hr)
  simp [PvsBQP.RM.setR, this]

end Frames

/-! ## Macros -/

section Macros
variable {k : Nat} {w : List OutSym}

def clear (r : Fin (k + 1)) : Stmt k := .whileNZ r (.dec r)

theorem clear_spec (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (clear r) ρ p (setR ρ r 0) p (6 * ρ r + 2) [] := by
  have hb : ∀ i < ρ r, ∀ ρ' p', (ρ' = setR ρ r (ρ r - i) ∧ p' = p) →
      ∃ ρ'' p'', (ρ'' = setR ρ r (ρ r - (i + 1)) ∧ p'' = p) ∧ Runs w (.dec r) ρ' p' ρ'' p'' 2 [] := by
    intro i hi ρ' p' ⟨h1, h2⟩
    rw [h1, h2]
    refine ⟨_, _, ⟨?_, rfl⟩, Runs.dec r _ p⟩
    rw [setR_setR]; simp only [setR_same]; congr 1
  obtain ⟨ρ', p', ⟨h1, h2⟩, hr⟩ := Runs.loop (w := w) r (.dec r) 2 (ρ r)
    (fun i ρ' p' => ρ' = setR ρ r (ρ r - i) ∧ p' = p) (fun _ => [])
    (fun i hi ρ' p' h => by rw [h.1]; simp; omega)
    (fun ρ' p' h => by rw [h.1]; simp) hb ρ p ⟨by simp [setR_self], rfl⟩
  subst h1 h2
  simp only [flatMap_nil_fun, Nat.sub_self] at hr
  exact hr.mono (by omega)

def move (r s : Fin (k + 1)) : Stmt k := .whileNZ r (.seq (.dec r) (.inc s))

theorem move_spec (r s : Fin (k + 1)) (hrs : r ≠ s) (ρ : Regs k) (p : Nat) :
    Runs w (move r s) ρ p (setR (setR ρ r 0) s (ρ s + ρ r)) p (7 * ρ r + 2) [] := by
  have hsr : s ≠ r := fun e => hrs e.symm
  have hb : ∀ i < ρ r, ∀ ρ' p', (ρ' = setR (setR ρ r (ρ r - i)) s (ρ s + i) ∧ p' = p) →
      ∃ ρ'' p'', (ρ'' = setR (setR ρ r (ρ r - (i + 1))) s (ρ s + (i + 1)) ∧ p'' = p) ∧
        Runs w (.seq (.dec r) (.inc s)) ρ' p' ρ'' p'' 3 [] := by
    intro i hi ρ' p' ⟨h1, h2⟩
    rw [h1, h2]
    refine ⟨_, _, ⟨?_, rfl⟩, (Runs.dec r _ p).seq (Runs.inc s _ p)⟩
    funext j
    simp only [setR]
    by_cases h1 : j = s
    · subst h1; simp [hsr]; omega
    · by_cases h2 : j = r
      · subst h2; simp [hrs]; omega
      · simp [h1, h2]
  obtain ⟨ρ', p', ⟨h1, h2⟩, hr⟩ := Runs.loop (w := w) r (.seq (.dec r) (.inc s)) 3 (ρ r)
    (fun i ρ' p' => ρ' = setR (setR ρ r (ρ r - i)) s (ρ s + i) ∧ p' = p) (fun _ => [])
    (fun i hi ρ' p' h => by rw [h.1]; simp [setR_other _ _ hrs]; omega)
    (fun ρ' p' h => by rw [h.1]; simp [setR_other _ _ hrs]) hb ρ p
    ⟨by simp [setR_self], rfl⟩
  subst h1 h2
  simp only [flatMap_nil_fun, Nat.sub_self] at hr
  exact hr.mono (by omega)

/-- `s += r` (keeping `r`) using a temporary `t` that must be `0`. -/
def copy (r s t : Fin (k + 1)) : Stmt k :=
  .seq (.whileNZ r (.seq (.dec r) (.seq (.inc s) (.inc t)))) (move t r)

theorem copy_spec (r s t : Fin (k + 1)) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (ρ : Regs k)
    (p : Nat) (ht : ρ t = 0) :
    Runs w (copy r s t) ρ p (setR ρ s (ρ s + ρ r)) p (15 * ρ r + 4) [] := by
  have hsr : s ≠ r := fun e => hrs e.symm
  have htr : t ≠ r := fun e => hrt e.symm
  have hts : t ≠ s := fun e => hst e.symm
  have hb : ∀ i < ρ r, ∀ ρ' p', (ρ' = setR (setR (setR ρ r (ρ r - i)) s (ρ s + i)) t i ∧ p' = p) →
      ∃ ρ'' p'', (ρ'' = setR (setR (setR ρ r (ρ r - (i + 1))) s (ρ s + (i + 1))) t (i + 1) ∧ p'' = p) ∧
        Runs w (.seq (.dec r) (.seq (.inc s) (.inc t))) ρ' p' ρ'' p'' 4 [] := by
    intro i hi ρ' p' ⟨h1, h2⟩
    rw [h1, h2]
    refine ⟨_, _, ⟨?_, rfl⟩, (Runs.dec r _ p).seq ((Runs.inc s _ p).seq (Runs.inc t _ p))⟩
    funext j
    simp only [setR]
    by_cases h1 : j = t
    · subst h1; simp [hts, htr]
    · by_cases h2 : j = s
      · subst h2; simp [hsr, hst]; omega
      · by_cases h3 : j = r
        · subst h3; simp [hrs, hrt]; omega
        · simp [h1, h2, h3]
  have h0 : setR (setR (setR ρ r (ρ r - 0)) s (ρ s + 0)) t 0 = ρ := by
    rw [Nat.sub_zero, Nat.add_zero, setR_self, setR_self]
    have : setR ρ t (ρ t) = ρ := setR_self ρ t
    rw [ht] at this; exact this
  obtain ⟨ρ1, p1, ⟨h1, h2⟩, hr⟩ := Runs.loop (w := w) r (.seq (.dec r) (.seq (.inc s) (.inc t))) 4 (ρ r)
    (fun i ρ' p' => ρ' = setR (setR (setR ρ r (ρ r - i)) s (ρ s + i)) t i ∧ p' = p) (fun _ => [])
    (fun i hi ρ' p' h => by rw [h.1]; simp [setR_other _ _ hrs, setR_other _ _ hrt]; omega)
    (fun ρ' p' h => by rw [h.1]; simp [setR_other _ _ hrs, setR_other _ _ hrt]) hb ρ p ⟨h0.symm, rfl⟩
  subst h2
  simp only [flatMap_nil_fun, Nat.sub_self] at hr
  have hm := move_spec (w := w) t r htr ρ1 p1
  have e1 : ρ1 t = ρ r := by rw [h1]; simp
  have e2 : ρ1 r = 0 := by rw [h1]; simp [setR_other _ _ hrs, setR_other _ _ hrt]
  have e : setR (setR ρ1 t 0) r (ρ1 r + ρ1 t) = setR ρ s (ρ s + ρ r) := by
    rw [e1, e2, h1, Nat.sub_self]
    funext j; simp only [setR]
    by_cases h1 : j = r
    · subst h1; simp [hrs]
    · by_cases h2 : j = t
      · subst h2; simp [htr, hts, ht]
      · by_cases h3 : j = s
        · subst h3; simp [hsr, hst]
        · simp [h1, h2, h3]
  rw [e, e1] at hm
  exact ((hr.seq hm).mono (by omega)).out (by simp)

end Macros

/-! ## Binary numerals -/

theorem encodeNatBitsAux_fuel : ∀ f g n, n < f → n < g → encodeNatBitsAux f n = encodeNatBitsAux g n := by
  intro f
  induction f with
  | zero => intro g n h; omega
  | succ f ih =>
    intro g n hf hg
    cases g with
    | zero => omega
    | succ g =>
      simp only [encodeNatBitsAux]
      by_cases hn : n = 0
      · simp [hn]
      · have : n / 2 < f := by omega
        have : n / 2 < g := by omega
        simp only [hn, beq_iff_eq, ite_false]  
        rw [ih g (n / 2) (by omega) (by omega)]

theorem encodeNatBits_zero : encodeNatBits 0 = [] := rfl

theorem encodeNatBits_pos {v : Nat} (h : 0 < v) :
    encodeNatBits v = (v % 2 == 1) :: encodeNatBits (v / 2) := by
  unfold encodeNatBits
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
  show encodeNatBitsAux (u + 1 + 1) (u + 1) = ((u + 1) % 2 == 1) :: encodeNatBitsAux ((u + 1) / 2 + 1) ((u + 1) / 2)
  rw [encodeNatBitsAux]
  simp only [show (u + 1 == 0) = false by simp, Bool.false_eq_true, ite_false]
  congr 1
  exact encodeNatBitsAux_fuel _ _ _ (by omega) (by omega)

def bval : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bval bs

theorem bval_encode : ∀ v, bval (encodeNatBits v) = v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h; rfl
    · rw [encodeNatBits_pos h, bval, ih (v / 2) (by omega)]
      by_cases h2 : v % 2 = 1
      · simp [h2]; omega
      · simp [h2]; omega

theorem bval_append : ∀ (a b : List Bool), bval (a ++ b) = bval a + 2 ^ a.length * bval b := by
  intro a
  induction a with
  | nil => intro b; simp [bval]
  | cons x a ih =>
    intro b
    simp only [List.cons_append, bval, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ a.length)]
    omega

theorem bval_take_succ (bs : List Bool) (i : Nat) (h : i < bs.length) :
    bval (bs.take (i + 1)) = bval (bs.take i) + (if bs[i] then 2 ^ i else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList]
  rw [bval_append, List.length_take, Nat.min_eq_left (by omega)]
  cases bs[i] <;> simp [bval]

theorem encodeNatBits_len_pow_pos : ∀ v, 0 < v → 2 ^ (encodeNatBits v).length ≤ 2 * v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro h
    rw [encodeNatBits_pos h, List.length_cons, Nat.pow_succ]
    rcases Nat.eq_zero_or_pos (v / 2) with h2 | h2
    · rw [h2, encodeNatBits_zero]; simp; omega
    · have := ih (v / 2) (by omega) h2
      omega

theorem encodeNatBits_len_pow (v : Nat) : 2 ^ (encodeNatBits v).length ≤ 2 * v + 1 := by
  rcases Nat.eq_zero_or_pos v with h | h
  · subst h; decide
  · have := encodeNatBits_len_pow_pos v h; omega

theorem encodeNatBits_len_le : ∀ v, (encodeNatBits v).length ≤ v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h; decide
    · rw [encodeNatBits_pos h, List.length_cons]
      have := ih (v / 2) (by omega)
      omega

section Macros2
variable {k : Nat} {w : List OutSym}

theorem regs_ext3 (y q b : Fin (k + 1)) {ρa ρb : Regs k} (h1 : ρa y = ρb y) (h2 : ρa q = ρb q)
    (h3 : ρa b = ρb b) (h4 : ∀ j, j ≠ y → j ≠ q → j ≠ b → ρa j = ρb j) : ρa = ρb := by
  funext j
  by_cases jy : j = y
  · subst jy; exact h1
  · by_cases jq : j = q
    · subst jq; exact h2
    · by_cases jb : j = b
      · subst jb; exact h3
      · exact h4 j jy jq jb

/-- `(y, q, b) := (0, y / 2, y % 2)` for `q = b = 0`. -/
def halve (y q b : Fin (k + 1)) : Stmt k :=
  .whileNZ y (.seq (.dec y) (.ifZ b (.inc b) (.seq (.dec b) (.inc q))))

theorem halve_spec (y q b : Fin (k + 1)) (hyq : y ≠ q) (hyb : y ≠ b) (hqb : q ≠ b) (ρ : Regs k)
    (p : Nat) (hq : ρ q = 0) (hb : ρ b = 0) :
    Runs w (halve y q b) ρ p (setR (setR (setR ρ y 0) q (ρ y / 2)) b (ρ y % 2)) p (13 * ρ y + 2) [] := by
  have hqy : q ≠ y := fun e => hyq e.symm
  have hby : b ≠ y := fun e => hyb e.symm
  have hbq : b ≠ q := fun e => hqb e.symm
  let I : Nat → Regs k := fun i => setR (setR (setR ρ y (ρ y - i)) q (i / 2)) b (i % 2)
  have hI : ∀ i, I i y = ρ y - i ∧ I i q = i / 2 ∧ I i b = i % 2 ∧ ∀ j, j ≠ y → j ≠ q → j ≠ b → I i j = ρ j := by
    intro i
    refine ⟨by simp [I, setR_other _ _ hyq, setR_other _ _ hyb], by simp [I, setR_other _ _ hqb],
      by simp [I], fun j h1 h2 h3 => by simp [I, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]⟩
  have hb' : ∀ i < ρ y, ∀ ρ' p', (ρ' = I i ∧ p' = p) →
      ∃ ρ'' p'', (ρ'' = I (i + 1) ∧ p'' = p) ∧
        Runs w (.seq (.dec y) (.ifZ b (.inc b) (.seq (.dec b) (.inc q)))) ρ' p' ρ'' p'' 9 [] := by
    intro i hi ρ' p' ⟨h1, h2⟩
    rw [h1, h2]
    obtain ⟨e1, e2, e3, e4⟩ := hI i
    have d := Runs.dec (w := w) y (I i) p
    rcases Nat.mod_two_eq_zero_or_one i with hm | hm
    · have hz : setR (I i) y (I i y - 1) b = 0 := by rw [setR_other _ _ hby, e3, hm]
      have := d.seq (Runs.ifZT (a := .inc b) (b := .seq (.dec b) (.inc q)) hz (Runs.inc (w := w) b _ p))
      refine ⟨_, _, ⟨?_, rfl⟩, this.mono (by omega)⟩
      apply regs_ext3 y q b
      · simp [I, setR, hyq, hyb, hqb, hqy, hby, hbq]; omega
      · simp [I, setR, hyq, hyb, hqb, hqy, hby, hbq]; omega
      · simp [I, setR, hyq, hyb, hqb, hqy, hby, hbq]; omega
      · intro j h1 h2 h3; simp [I, setR, h1, h2, h3]
    · have hz : setR (I i) y (I i y - 1) b ≠ 0 := by rw [setR_other _ _ hby, e3, hm]; omega
      have := d.seq (Runs.ifZF (a := .inc b) (b := .seq (.dec b) (.inc q)) hz
        ((Runs.dec (w := w) b _ p).seq (Runs.inc (w := w) q _ p)))
      refine ⟨_, _, ⟨?_, rfl⟩, this.mono (by omega)⟩
      apply regs_ext3 y q b
      · simp [I, setR, hyq, hyb, hqb, hqy, hby, hbq]; omega
      · simp [I, setR, hyq, hyb, hqb, hqy, hby, hbq]; omega
      · simp [I, setR, hyq, hyb, hqb, hqy, hby, hbq]; omega
      · intro j h1 h2 h3; simp [I, setR, h1, h2, h3]
  have h0 : I 0 = ρ := by
    funext j
    by_cases jb : j = b
    · subst jb; simp [I, hb]
    · by_cases jq : j = q
      · subst jq; simp [I, setR_other _ _ jb, hq]
      · simp [I, setR_other _ _ jb, setR_other _ _ jq, setR_self]
  obtain ⟨ρ', p', ⟨h1, h2⟩, hr⟩ := Runs.loop (w := w) y _ 9 (ρ y)
    (fun i ρ' p' => ρ' = I i ∧ p' = p) (fun _ => [])
    (fun i hi ρ' p' h => by rw [h.1, (hI i).1]; omega)
    (fun ρ' p' h => by rw [h.1, (hI _).1]; omega) hb' ρ p ⟨h0.symm, rfl⟩
  rw [h1, h2] at hr
  simp only [flatMap_nil_fun, I, Nat.sub_self] at hr
  exact hr.mono (by omega)

/-- `r := 2 r` using a temporary `t = 0`. -/
def double (r t : Fin (k + 1)) : Stmt k :=
  .seq (move r t) (.whileNZ t (.seq (.dec t) (.seq (.inc r) (.inc r))))

theorem double_spec (r t : Fin (k + 1)) (hrt : r ≠ t) (ρ : Regs k) (p : Nat) (ht : ρ t = 0) :
    Runs w (double r t) ρ p (setR ρ r (2 * ρ r)) p (16 * ρ r + 4) [] := by
  have htr : t ≠ r := fun e => hrt e.symm
  have hm := move_spec (w := w) r t hrt ρ p
  let I : Nat → Regs k := fun i => setR (setR ρ r (2 * i)) t (ρ r - i)
  have hb' : ∀ i < ρ r, ∀ ρ' p', (ρ' = I i ∧ p' = p) →
      ∃ ρ'' p'', (ρ'' = I (i + 1) ∧ p'' = p) ∧
        Runs w (.seq (.dec t) (.seq (.inc r) (.inc r))) ρ' p' ρ'' p'' 4 [] := by
    intro i hi ρ' p' ⟨h1, h2⟩
    rw [h1, h2]
    refine ⟨_, _, ⟨?_, rfl⟩, (Runs.dec (w := w) t _ p).seq ((Runs.inc (w := w) r _ p).seq (Runs.inc r _ p))⟩
    funext j
    by_cases jt : j = t
    · subst jt; simp [I, setR_other _ _ htr]; omega
    · by_cases jr : j = r
      · subst jr; simp [I, setR_other _ _ hrt]; omega
      · simp [I, setR_other _ _ jt, setR_other _ _ jr]
  have h0 : setR (setR ρ r 0) t (ρ t + ρ r) = I 0 := by
    simp only [I, ht, Nat.zero_add, Nat.mul_zero, Nat.sub_zero]
  obtain ⟨ρ', p', ⟨h1, h2⟩, hr⟩ := Runs.loop (w := w) t _ 4 (ρ r)
    (fun i ρ' p' => ρ' = I i ∧ p' = p) (fun _ => [])
    (fun i hi ρ' p' h => by rw [h.1]; simp [I]; omega)
    (fun ρ' p' h => by rw [h.1]; simp [I]) hb' _ p ⟨h0, rfl⟩
  rw [h1, h2] at hr
  simp only [flatMap_nil_fun] at hr
  have e : I (ρ r) = setR ρ r (2 * ρ r) := by
    funext j
    by_cases jt : j = t
    · subst jt; simp [I, setR_other _ _ htr, ht]
    · simp [I, setR_other _ _ jt]
  rw [e] at hr
  exact ((hm.seq hr).mono (by simp; omega)).out (by simp)

def emitBody (y q b : Fin (k + 1)) : Stmt k :=
  .seq (halve y q b) (.seq (.ifZ b (.emit (.bit false)) (.emit (.bit true))) (.seq (move q y) (clear b)))

theorem emit_loop (y q b : Fin (k + 1)) (hyq : y ≠ q) (hyb : y ≠ b) (hqb : q ≠ b) (p : Nat) :
    ∀ v (ρ : Regs k), ρ y = v → ρ q = 0 → ρ b = 0 →
      Runs w (.whileNZ y (emitBody y q b)) ρ p (setR ρ y 0) p (80 * v + 2) (encodeNat v) := by
  have hqy : q ≠ y := fun e => hyq e.symm
  have hby : b ≠ y := fun e => hyb e.symm
  have hbq : b ≠ q := fun e => hqb e.symm
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro ρ hy hq hb
    rcases Nat.eq_zero_or_pos v with hv | hv
    · subst hv
      refine ⟨2, by omega, ?_⟩
      have : setR ρ y 0 = ρ := by rw [← hy]; exact setR_self ρ y
      rw [this]; exact Exec.whileZ hy
    · -- one iteration
      have h1 := halve_spec (w := w) y q b hyq hyb hqb ρ p hq hb
      rw [hy] at h1
      let ρ1 := setR (setR (setR ρ y 0) q (v / 2)) b (v % 2)
      have hρ1b : ρ1 b = v % 2 := by simp [ρ1]
      have hρ1q : ρ1 q = v / 2 := by simp [ρ1, setR_other _ _ hqb]
      have hρ1y : ρ1 y = 0 := by simp [ρ1, setR_other _ _ hyq, setR_other _ _ hyb]
      have h2 : Runs w (.ifZ b (.emit (.bit false)) (.emit (.bit true))) ρ1 p ρ1 p 5
          [.bit (v % 2 == 1)] := by
        rcases Nat.mod_two_eq_zero_or_one v with hm | hm
        · have := Runs.ifZT (a := .emit (.bit false)) (b := .emit (.bit true))
            (show ρ1 b = 0 by rw [hρ1b, hm]) (Runs.emit (w := w) (.bit false) ρ1 p)
          simpa [hm] using this
        · have := Runs.ifZF (a := .emit (.bit false)) (b := .emit (.bit true))
            (show ρ1 b ≠ 0 by rw [hρ1b, hm]; omega) (Runs.emit (w := w) (.bit true) ρ1 p)
          simpa [hm] using this
      have h3 := move_spec (w := w) q y hqy ρ1 p
      rw [hρ1q, hρ1y, Nat.zero_add] at h3
      have h4 := clear_spec (w := w) b (setR (setR ρ1 q 0) y (v / 2)) p
      have e4 : setR (setR ρ1 q 0) y (v / 2) b = v % 2 := by
        rw [setR_other _ _ hby, setR_other _ _ hbq, hρ1b]
      rw [e4] at h4
      have e5 : setR (setR (setR ρ1 q 0) y (v / 2)) b 0 = setR ρ y (v / 2) := by
        funext j
        by_cases jb : j = b
        · subst jb; simp [setR_other _ _ hby, hb]
        · by_cases jy : j = y
          · subst jy; simp [setR_other _ _ jb]
          · by_cases jq : j = q
            · subst jq; simp [setR_other _ _ jb, setR_other _ _ jy, hq]
            · simp [ρ1, setR_other _ _ jb, setR_other _ _ jy, setR_other _ _ jq]
      rw [e5] at h4
      have hbody : Runs w (emitBody y q b) ρ p (setR ρ y (v / 2)) p (13 * v + 2 + (5 + (7 * (v / 2) + 2 + (6 * (v % 2) + 2))))
          [.bit (v % 2 == 1)] :=
        (h1.seq (h2.seq (h3.seq h4))).out (by simp)
      have hrest := ih (v / 2) (by omega) (setR ρ y (v / 2)) (by simp)
        (by simp [setR_other _ _ hqy, hq]) (by simp [setR_other _ _ hby, hb])
      rw [setR_setR] at hrest
      obtain ⟨c1, hc1, e1⟩ := hbody
      obtain ⟨c2, hc2, e2⟩ := hrest
      refine ⟨c1 + c2 + 4, by omega, ?_⟩
      have := Exec.whileS (show ρ y ≠ 0 by omega) e1 e2
      rw [encodeNat, encodeNatBits_pos hv]
      simpa [encodeNat] using this

/-- Emit `encodeNat (ρ x)`. Temporaries `y q b t` (`q = b = t = 0` before and after). -/
def emitNat (x y q b t : Fin (k + 1)) : Stmt k :=
  .seq (clear y) (.seq (copy x y t) (.whileNZ y (emitBody y q b)))

theorem emitNat_spec (x y q b t : Fin (k + 1)) (hxy : x ≠ y) (hxt : x ≠ t) (hyq : y ≠ q)
    (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) (ρ : Regs k) (p : Nat) (hq : ρ q = 0) (hb : ρ b = 0)
    (ht : ρ t = 0) :
    Runs w (emitNat x y q b t) ρ p (setR ρ y 0) p (6 * ρ y + 96 * ρ x + 8) (encodeNat (ρ x)) := by
  have hqy : q ≠ y := fun e => hyq e.symm
  have hby : b ≠ y := fun e => hyb e.symm
  have hty : t ≠ y := fun e => hyt e.symm
  have h1 := clear_spec (w := w) y ρ p
  have h2 := copy_spec (w := w) x y t hxy hxt hyt (setR ρ y 0) p (by simp [setR_other _ _ hty, ht])
  simp only [setR_same, setR_other _ _ hxy, Nat.zero_add, setR_setR] at h2
  have h3 := emit_loop (w := w) y q b hyq hyb (hqb) p (ρ x) (setR ρ y (ρ x)) (by simp)
    (by simp [setR_other _ _ hqy, hq]) (by simp [setR_other _ _ hby, hb])
  rw [setR_setR] at h3
  exact ((h1.seq (h2.seq h3)).mono (by omega)).out (by simp)

end Macros2

section ReadNat
variable {k : Nat} {w : List OutSym}

def readBody (x pw t f : Fin (k + 1)) : Stmt k :=
  .ifSym (some (.bit true)) (.seq .adv (.seq (copy pw x t) (double pw t)))
    (.ifSym (some (.bit false)) (.seq .adv (double pw t)) (.seq .adv (.dec f)))

/-- Read a numeral `encodeNat v ++ [sep]` from the buffer into `x`. Temporaries `pw t f`. -/
def readNat (x pw t f : Fin (k + 1)) : Stmt k :=
  .seq (.seq (clear x) (.seq (clear pw) (.seq (.inc pw) (.seq (clear f) (.inc f)))))
    (.seq (.whileNZ f (readBody x pw t f)) (clear pw))

theorem encodeNat_eq (v : Nat) : encodeNat v = (encodeNatBits v).map OutSym.bit := rfl

theorem buf_get_bit {pre rest : List OutSym} {v i : Nat} (h : i < (encodeNatBits v).length) :
    (pre ++ (encodeNat v ++ OutSym.sep :: rest))[pre.length + i]? = some (.bit (encodeNatBits v)[i]) := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp [encodeNat]; omega)]
  simp [encodeNat, h]

theorem buf_get_sep {pre rest : List OutSym} {v : Nat} :
    (pre ++ (encodeNat v ++ OutSym.sep :: rest))[pre.length + (encodeNatBits v).length]? = some .sep := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_right (by simp [encodeNat])]
  simp [encodeNat]

theorem readNat_spec (x pw t f : Fin (k + 1)) (hxp : x ≠ pw) (hxt : x ≠ t) (hxf : x ≠ f)
    (hpt : pw ≠ t) (hpf : pw ≠ f) (htf : t ≠ f) (pre rest : List OutSym) (v : Nat)
    (hw : w = pre ++ (encodeNat v ++ OutSym.sep :: rest)) (ρ : Regs k) (ht : ρ t = 0) :
    Runs w (readNat x pw t f) ρ pre.length (setR (setR (setR ρ x v) pw 0) f 0)
      (pre.length + (encodeNatBits v).length + 1)
      (6 * (ρ x + ρ pw + ρ f) + 12 + ((encodeNatBits v).length + 1) *
        (31 * 2 ^ (encodeNatBits v).length + 15) + 6 * 2 ^ (encodeNatBits v).length) [] := by
  have hpx : pw ≠ x := fun e => hxp e.symm
  have htx : t ≠ x := fun e => hxt e.symm
  have hfx : f ≠ x := fun e => hxf e.symm
  have htp : t ≠ pw := fun e => hpt e.symm
  have hfp : f ≠ pw := fun e => hpf e.symm
  have hft : f ≠ t := fun e => htf e.symm
  let bs := encodeNatBits v
  let L := bs.length
  let p := pre.length
  have hlen : p + L + 1 ≤ w.length := by
    rw [hw]; simp [p, L, bs, encodeNat]; omega
  -- initialisation
  let ρ0 : Regs k := setR (setR (setR ρ x 0) pw 1) f 1
  have hinit : Runs w (.seq (clear x) (.seq (clear pw) (.seq (.inc pw) (.seq (clear f) (.inc f)))))
      ρ p ρ0 p (6 * ρ x + 2 + (6 * ρ pw + 2 + (1 + (6 * ρ f + 2 + 1)))) [] := by
    have h1 := clear_spec (w := w) x ρ p
    have h2 := clear_spec (w := w) pw (setR ρ x 0) p
    have h3 := Runs.inc (w := w) pw (setR (setR ρ x 0) pw 0) p
    have h4 := clear_spec (w := w) f (setR (setR (setR ρ x 0) pw 0) pw (setR (setR ρ x 0) pw 0 pw + 1)) p
    have h5 := Runs.inc (w := w) f (setR (setR (setR (setR ρ x 0) pw 0) pw
      (setR (setR ρ x 0) pw 0 pw + 1)) f 0) p
    have := h1.seq (h2.seq (h3.seq (h4.seq h5)))
    simp only [List.nil_append] at this
    have e1 : setR ρ x 0 pw = ρ pw := setR_other _ _ hpx
    have e2 : setR (setR (setR ρ x 0) pw 0) pw (setR (setR ρ x 0) pw 0 pw + 1) f = ρ f := by
      simp [setR_other _ _ hfp, setR_other _ _ hfx]
    rw [e1, e2] at this
    simp only [setR_setR, setR_same, Nat.zero_add] at this
    exact this
  -- the loop
  let I : Nat → Regs k → Nat → Prop := fun i ρ' p' =>
    (i ≤ L → ρ' = setR (setR ρ0 x (bval (bs.take i))) pw (2 ^ i) ∧ p' = p + i) ∧
    (i = L + 1 → ρ' = setR (setR (setR ρ0 x v) pw (2 ^ L)) f 0 ∧ p' = p + L + 1)
  have hρ0t : ρ0 t = 0 := by simp [ρ0, setR_other _ _ htf, setR_other _ _ htp, setR_other _ _ htx, ht]
  have hρ0f : ρ0 f = 1 := by simp [ρ0]
  have hbody : ∀ i < L + 1, ∀ ρ' p', I i ρ' p' → ∃ ρ'' p'', I (i + 1) ρ'' p'' ∧
      Runs w (readBody x pw t f) ρ' p' ρ'' p'' (31 * 2 ^ L + 11) [] := by
    intro i hi ρ' p' hI
    obtain ⟨hρ', hp'⟩ := hI.1 (by omega)
    subst hρ' hp'
    let ρi := setR (setR ρ0 x (bval (bs.take i))) pw (2 ^ i)
    have hix : ρi x = bval (bs.take i) := by simp [ρi, setR_other _ _ hxp]
    have hip : ρi pw = 2 ^ i := by simp [ρi]
    have hit : ρi t = 0 := by simp [ρi, setR_other _ _ htp, setR_other _ _ htx, hρ0t]
    have hif : ρi f = 1 := by simp [ρi, setR_other _ _ hfp, setR_other _ _ hfx, hρ0f]
    have hpowi : 2 ^ i ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    rcases Nat.lt_or_ge i L with hiL | hiL
    · have hsym : w[p + i]? = some (.bit bs[i]) := by rw [hw]; exact buf_get_bit hiL
      have hadv : min (p + i + 1) w.length = p + (i + 1) := by omega
      have hval := bval_take_succ bs i hiL
      cases hb : bs[i] with
      | true =>
        rw [hb] at hsym
        rw [hb] at hval
        have h1 := Runs.adv (w := w) ρi (p + i)
        rw [hadv] at h1
        have h2 := copy_spec (w := w) pw x t hpx hpt hxt ρi (p + (i + 1)) hit
        have h3 := double_spec (w := w) pw t hpt (setR ρi x (ρi x + ρi pw)) (p + (i + 1))
          (by simp [setR_other _ _ htx, hit])
        have := Runs.ifSymT (a := .seq .adv (.seq (copy pw x t) (double pw t)))
          (b := .ifSym (some (.bit false)) (.seq .adv (double pw t)) (.seq .adv (.dec f))) hsym
          (h1.seq (h2.seq h3))
        refine ⟨_, _, ⟨fun _ => ⟨?_, rfl⟩, fun h => by omega⟩, (this.mono ?_).out (by simp)⟩
        · apply regs_ext3 x pw f
          · simp [setR_other _ _ hxp, hix, hip, hval, ρi]
          · simp [setR_other _ _ hpx, hip, Nat.pow_succ]; omega
          · simp [setR_other _ _ hfp, setR_other _ _ hfx, ρi]
          · intro j h1 h2 h3; simp [setR_other _ _ h1, setR_other _ _ h2, ρi]
        · simp only [setR_other _ _ hpx, hip]; omega
      | false =>
        rw [hb] at hsym
        rw [hb] at hval
        have h1 := Runs.adv (w := w) ρi (p + i)
        rw [hadv] at h1
        have h3 := double_spec (w := w) pw t hpt ρi (p + (i + 1)) hit
        have hne : w[p + i]? ≠ some (.bit true) := by rw [hsym]; simp
        have := Runs.ifSymF (a := .seq .adv (.seq (copy pw x t) (double pw t)))
          (b := .ifSym (some (.bit false)) (.seq .adv (double pw t)) (.seq .adv (.dec f))) hne
          (Runs.ifSymT (a := .seq .adv (double pw t)) (b := .seq .adv (.dec f)) hsym (h1.seq h3))
        refine ⟨_, _, ⟨fun _ => ⟨?_, rfl⟩, fun h => by omega⟩, (this.mono ?_).out (by simp)⟩
        · apply regs_ext3 x pw f
          · simp [setR_other _ _ hxp, hix, hval, ρi]
          · simp [hip, Nat.pow_succ]; omega
          · simp [setR_other _ _ hfp, setR_other _ _ hfx, ρi]
          · intro j h1 h2 h3; simp [setR_other _ _ h1, setR_other _ _ h2, ρi]
        · rw [hip]; omega
    · have hiL' : i = L := by omega
      subst hiL'
      have hsym : w[p + L]? = some .sep := by rw [hw]; exact buf_get_sep
      have hadv : min (p + L + 1) w.length = p + L + 1 := by omega
      have h1 := Runs.adv (w := w) ρi (p + L)
      rw [hadv] at h1
      have h2 := Runs.dec (w := w) f ρi (p + L + 1)
      have hn1 : w[p + L]? ≠ some (.bit true) := by rw [hsym]; simp
      have hn2 : w[p + L]? ≠ some (.bit false) := by rw [hsym]; simp
      have := Runs.ifSymF (a := .seq .adv (.seq (copy pw x t) (double pw t)))
        (b := .ifSym (some (.bit false)) (.seq .adv (double pw t)) (.seq .adv (.dec f))) hn1
        (Runs.ifSymF (a := .seq .adv (double pw t)) (b := .seq .adv (.dec f)) hn2 (h1.seq h2))
      refine ⟨_, _, ⟨fun h => by omega, fun _ => ⟨?_, rfl⟩⟩, (this.mono (by omega)).out (by simp)⟩
      have hbv : bval (bs.take L) = v := by
        simp only [L, List.take_length, bs]; exact bval_encode v
      apply regs_ext3 x pw f
      · simp [setR_other _ _ hxf, setR_other _ _ hxp, hix, hbv]
      · simp [setR_other _ _ hpf, hip]
      · simp [hif]
      · intro j h1 h2 h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, ρi]
  have hI0 : I 0 ρ0 p := by
    refine ⟨fun _ => ⟨?_, rfl⟩, fun h => by omega⟩
    simp only [List.take_zero, bval, Nat.pow_zero, ρ0]
    apply regs_ext3 x pw f
    · simp [setR, hxp, hxf]
    · simp [setR, hpx, hpf]
    · simp [setR, hfx, hfp]
    · intro j h1 h2 h3; simp [setR, h1, h2, h3]
  obtain ⟨ρ', p', hI', hloop⟩ := Runs.loop (w := w) f (readBody x pw t f) (31 * 2 ^ L + 11) (L + 1) I
    (fun _ => [])
    (fun i hi ρ' p' h => by
      obtain ⟨e, _⟩ := h.1 (by omega); rw [e]; simp [setR_other _ _ hfp, setR_other _ _ hfx, hρ0f])
    (fun ρ' p' h => by obtain ⟨e, _⟩ := h.2 rfl; rw [e]; simp)
    hbody ρ0 p hI0
  obtain ⟨e1, e2⟩ := hI'.2 rfl
  rw [e1, e2] at hloop
  simp only [flatMap_nil_fun] at hloop
  have hfin := clear_spec (w := w) pw (setR (setR (setR ρ0 x v) pw (2 ^ L)) f 0) (p + L + 1)
  have e3 : setR (setR (setR ρ0 x v) pw (2 ^ L)) f 0 pw = 2 ^ L := by simp [setR_other _ _ hpf]
  rw [e3] at hfin
  have e4 : setR (setR (setR (setR ρ0 x v) pw (2 ^ L)) f 0) pw 0 = setR (setR (setR ρ x v) pw 0) f 0 := by
    apply regs_ext3 x pw f
    · simp [setR, ρ0, hxp, hxf]
    · simp [setR, ρ0, hpx, hpf]
    · simp [setR, ρ0, hfx, hfp]
    · intro j h1 h2 h3; simp [setR, ρ0, h1, h2, h3]
  rw [e4] at hfin
  have := hinit.seq (hloop.seq hfin)
  simp only [List.nil_append] at this
  rw [show 31 * 2 ^ L + 11 + 4 = 31 * 2 ^ L + 15 by omega] at this
  refine this.mono ?_
  simp only [L, p, bs]
  generalize ((encodeNatBits v).length + 1) * (31 * 2 ^ (encodeNatBits v).length + 15) = Y
  omega

end ReadNat

end RM
end PvsBQP
