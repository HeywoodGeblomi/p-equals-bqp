import UniformPvsBQP

/-!
# Counter machines with a read-only input buffer (abstract semantics)

Unary registers `Fin (k + 1) → Nat` plus a fixed read-only buffer `w : List OutSym` with a
cursor `p`. Flat code (`Instr`, `Step`, `Reach`) and structured programs (`Stmt`, `Exec`)
with a verified compiler `Stmt.compile`. Costs are exactly the step counts of the
`MultiTapeDTM` realisation in `RegisterMachine.lean`.
-/

namespace PvsBQP
namespace RM

/-! ## A. Flat code -/

inductive Instr (k : Nat) where
  | inc (r : Fin (k + 1))
  /-- If register `r` is `0`, jump to `tgt`; otherwise decrement it and continue. -/
  | decJZ (r : Fin (k + 1)) (tgt : Nat)
  | emit (s : OutSym)
  | jmp (tgt : Nat)
  /-- Jump to `tgt` if the next buffer symbol is `s` (`none` = end of buffer). -/
  | peekJ (s : Option OutSym) (tgt : Nat)
  /-- Consume one buffer symbol (no-op at the end). -/
  | adv
  /-- Move the buffer cursor back to `0`. -/
  | rewind

abbrev Regs (k : Nat) := Fin (k + 1) → Nat

def setR {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (v : Nat) : Regs k :=
  fun i => if i = r then v else ρ i

def optCons {α : Type} : Option α → List α → List α
  | none, l => l
  | some a, l => a :: l

@[simp] theorem optCons_none {α : Type} (l : List α) : optCons none l = l := rfl
@[simp] theorem optCons_some {α : Type} (a : α) (l : List α) : optCons (some a) l = a :: l := rfl

theorem optCons_append {α : Type} (o : Option α) (l l' : List α) :
    optCons o l ++ l' = optCons o (l ++ l') := by cases o <;> rfl

/-- One step: `pc ρ p ↦ pc' ρ' p'` with cost and optional output. -/
inductive Step {k : Nat} (w : List OutSym) (code : List (Instr k)) :
    Nat → Regs k → Nat → Nat → Regs k → Nat → Nat → Option OutSym → Prop where
  | inc {pc ρ p r} : code[pc]? = some (.inc r) →
      Step w code pc ρ p (pc + 1) (setR ρ r (ρ r + 1)) p 1 none
  | decZ {pc ρ p r tgt} : code[pc]? = some (.decJZ r tgt) → ρ r = 0 →
      Step w code pc ρ p tgt ρ p 2 none
  | decS {pc ρ p r tgt v} : code[pc]? = some (.decJZ r tgt) → ρ r = v + 1 →
      Step w code pc ρ p (pc + 1) (setR ρ r v) p 2 none
  | emit {pc ρ p s} : code[pc]? = some (.emit s) → Step w code pc ρ p (pc + 1) ρ p 1 (some s)
  | jmp {pc ρ p tgt} : code[pc]? = some (.jmp tgt) → Step w code pc ρ p tgt ρ p 1 none
  | peekY {pc ρ p s tgt} : code[pc]? = some (.peekJ s tgt) → w[p]? = s →
      Step w code pc ρ p tgt ρ p 1 none
  | peekN {pc ρ p s tgt} : code[pc]? = some (.peekJ s tgt) → w[p]? ≠ s →
      Step w code pc ρ p (pc + 1) ρ p 1 none
  | adv {pc ρ p} : code[pc]? = some .adv →
      Step w code pc ρ p (pc + 1) ρ (min (p + 1) w.length) 1 none
  | rewind {pc ρ p} : code[pc]? = some .rewind → Step w code pc ρ p (pc + 1) ρ 0 (p + 2) none

inductive Reach {k : Nat} (w : List OutSym) (code : List (Instr k)) :
    Nat → Regs k → Nat → Nat → Regs k → Nat → Nat → List OutSym → Prop where
  | refl (pc ρ p) : Reach w code pc ρ p pc ρ p 0 []
  | step {pc ρ p pc' ρ' p' pc'' ρ'' p'' c c' o out} : Step w code pc ρ p pc' ρ' p' c o →
      Reach w code pc' ρ' p' pc'' ρ'' p'' c' out → Reach w code pc ρ p pc'' ρ'' p'' (c + c') (optCons o out)

theorem Reach.trans {k : Nat} {w : List OutSym} {code : List (Instr k)}
    {pc ρ p pc' ρ' p' pc'' ρ'' p'' c c' out out'}
    (h1 : Reach w code pc ρ p pc' ρ' p' c out) (h2 : Reach w code pc' ρ' p' pc'' ρ'' p'' c' out') :
    Reach w code pc ρ p pc'' ρ'' p'' (c + c') (out ++ out') := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [Nat.add_assoc, optCons_append]
    exact Reach.step hs (ih h2)

theorem Reach.single {k : Nat} {w : List OutSym} {code : List (Instr k)} {pc ρ p pc' ρ' p' c o}
    (h : Step w code pc ρ p pc' ρ' p' c o) : Reach w code pc ρ p pc' ρ' p' c (optCons o []) := by
  have := Reach.step h (Reach.refl pc' ρ' p')
  simpa using this

/-! ## B. Structured programs -/

inductive Stmt (k : Nat) where
  | skip
  | inc (r : Fin (k + 1))
  /-- Saturating decrement. -/
  | dec (r : Fin (k + 1))
  | emit (s : OutSym)
  | seq (a b : Stmt k)
  /-- `while r ≠ 0 do body` -/
  | whileNZ (r : Fin (k + 1)) (body : Stmt k)
  /-- `if r = 0 then a else b` -/
  | ifZ (r : Fin (k + 1)) (a b : Stmt k)
  /-- `if nextSymbol = s then a else b` (`none` = end of buffer); does not consume. -/
  | ifSym (s : Option OutSym) (a b : Stmt k)
  | adv
  | rewind

/-- Big-step semantics: `Exec w s ρ p ρ' p' cost out`. -/
inductive Exec {k : Nat} (w : List OutSym) :
    Stmt k → Regs k → Nat → Regs k → Nat → Nat → List OutSym → Prop where
  | skip (ρ p) : Exec w .skip ρ p ρ p 0 []
  | inc (r ρ p) : Exec w (.inc r) ρ p (setR ρ r (ρ r + 1)) p 1 []
  | dec (r ρ p) : Exec w (.dec r) ρ p (setR ρ r (ρ r - 1)) p 2 []
  | emit (s ρ p) : Exec w (.emit s) ρ p ρ p 1 [s]
  | seq {a b ρ p ρ1 p1 ρ2 p2 c1 c2 o1 o2} : Exec w a ρ p ρ1 p1 c1 o1 → Exec w b ρ1 p1 ρ2 p2 c2 o2 →
      Exec w (.seq a b) ρ p ρ2 p2 (c1 + c2) (o1 ++ o2)
  | whileZ {r body ρ p} : ρ r = 0 → Exec w (.whileNZ r body) ρ p ρ p 2 []
  | whileS {r body ρ p ρ1 p1 ρ2 p2 c1 c2 o1 o2} : ρ r ≠ 0 → Exec w body ρ p ρ1 p1 c1 o1 →
      Exec w (.whileNZ r body) ρ1 p1 ρ2 p2 c2 o2 →
      Exec w (.whileNZ r body) ρ p ρ2 p2 (c1 + c2 + 4) (o1 ++ o2)
  | ifZT {r a b ρ p ρ' p' c o} : ρ r = 0 → Exec w a ρ p ρ' p' c o →
      Exec w (.ifZ r a b) ρ p ρ' p' (c + 2) o
  | ifZF {r a b ρ p ρ' p' c o} : ρ r ≠ 0 → Exec w b ρ p ρ' p' c o →
      Exec w (.ifZ r a b) ρ p ρ' p' (c + 4) o
  | ifSymT {s a b ρ p ρ' p' c o} : w[p]? = s → Exec w a ρ p ρ' p' c o →
      Exec w (.ifSym s a b) ρ p ρ' p' (c + 1) o
  | ifSymF {s a b ρ p ρ' p' c o} : w[p]? ≠ s → Exec w b ρ p ρ' p' c o →
      Exec w (.ifSym s a b) ρ p ρ' p' (c + 2) o
  | adv (ρ p) : Exec w .adv ρ p ρ (min (p + 1) w.length) 1 []
  | rewind (ρ p) : Exec w .rewind ρ p ρ 0 (p + 2) []

def Stmt.len {k : Nat} : Stmt k → Nat
  | .skip => 0
  | .inc _ => 1
  | .dec _ => 1
  | .emit _ => 1
  | .seq a b => a.len + b.len
  | .whileNZ _ body => body.len + 3
  | .ifZ _ a b => a.len + b.len + 3
  | .ifSym _ a b => a.len + b.len + 2
  | .adv => 1
  | .rewind => 1

def Stmt.compile {k : Nat} : Stmt k → Nat → List (Instr k)
  | .skip, _ => []
  | .inc r, _ => [.inc r]
  | .dec r, base => [.decJZ r (base + 1)]
  | .emit s, _ => [.emit s]
  | .seq a b, base => a.compile base ++ b.compile (base + a.len)
  | .whileNZ r body, base =>
    .decJZ r (base + body.len + 3) :: .inc r :: (body.compile (base + 2) ++ [.jmp base])
  | .ifZ r a b, base =>
    .decJZ r (base + b.len + 3) :: .inc r ::
      (b.compile (base + 2) ++ .jmp (base + b.len + 3 + a.len) :: a.compile (base + b.len + 3))
  | .ifSym s a b, base =>
    .peekJ s (base + b.len + 2) ::
      (b.compile (base + 1) ++ .jmp (base + b.len + 2 + a.len) :: a.compile (base + b.len + 2))
  | .adv, _ => [.adv]
  | .rewind, _ => [.rewind]

theorem Stmt.compile_length {k : Nat} (s : Stmt k) : ∀ base, (s.compile base).length = s.len := by
  induction s with
  | seq a b iha ihb => intro base; simp [Stmt.compile, Stmt.len, iha, ihb]
  | whileNZ r body ih => intro base; simp [Stmt.compile, Stmt.len, ih]
  | ifZ r a b iha ihb => intro base; simp [Stmt.compile, Stmt.len, iha, ihb]; omega
  | ifSym s a b iha ihb => intro base; simp [Stmt.compile, Stmt.len, iha, ihb]; omega
  | _ => intro; rfl

/-- `l` sits in `code` at offset `base`. -/
def At {k : Nat} (code : List (Instr k)) (base : Nat) (l : List (Instr k)) : Prop :=
  ∀ i (h : i < l.length), code[base + i]? = some l[i]

theorem At.append_left {k : Nat} {code : List (Instr k)} {base : Nat} {l l' : List (Instr k)}
    (h : At code base (l ++ l')) : At code base l := by
  intro i hi
  have := h i (by simp; omega)
  rw [this, List.getElem_append_left hi]

theorem At.append_right {k : Nat} {code : List (Instr k)} {base : Nat} {l l' : List (Instr k)}
    (h : At code base (l ++ l')) : At code (base + l.length) l' := by
  intro i hi
  have := h (l.length + i) (by simp; omega)
  rw [show base + l.length + i = base + (l.length + i) by omega, this]
  simp

theorem At.cons {k : Nat} {code : List (Instr k)} {base : Nat} {a : Instr k} {l : List (Instr k)}
    (h : At code base (a :: l)) : code[base]? = some a ∧ At code (base + 1) l := by
  refine ⟨h 0 (by simp), fun i hi => ?_⟩
  have := h (i + 1) (by simp; omega)
  rw [show base + 1 + i = base + (i + 1) by omega, this]
  simp

theorem setR_self {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) : setR ρ r (ρ r) = ρ := by
  funext i; simp only [setR]; by_cases h : i = r
  · subst h; simp
  · simp [h]

theorem setR_setR {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (v w : Nat) :
    setR (setR ρ r v) r w = setR ρ r w := by
  funext i; simp only [setR]; by_cases h : i = r <;> simp [h]

@[simp] theorem setR_same {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (v : Nat) : setR ρ r v r = v := by
  simp [setR]

theorem setR_other {k : Nat} (ρ : Regs k) {r i : Fin (k + 1)} (v : Nat) (h : i ≠ r) :
    setR ρ r v i = ρ i := by
  simp [setR, h]

/-- Decrement-then-restore through `decJZ`/`inc` leaves registers unchanged. -/
theorem restore {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (v : Nat) (hv : ρ r = v + 1) :
    setR (setR ρ r v) r (setR ρ r v r + 1) = ρ := by
  rw [setR_same, setR_setR, ← hv, setR_self]

/-- **Compilation correctness** for structured programs. -/
theorem Stmt.compile_correct {k : Nat} {w : List OutSym} {s : Stmt k} {ρ p ρ' p' c out}
    (h : Exec w s ρ p ρ' p' c out) :
    ∀ (code : List (Instr k)) (base : Nat), At code base (s.compile base) →
      Reach w code base ρ p (base + s.len) ρ' p' c out := by
  induction h with
  | skip ρ p => intro code base _; simpa [Stmt.len] using Reach.refl (w := w) (code := code) base ρ p
  | inc r ρ p => intro code base hA; exact Reach.single (Step.inc (hA.cons).1)
  | dec r ρ p =>
    intro code base hA
    have hi := (hA.cons).1
    rcases Nat.eq_zero_or_pos (ρ r) with hz | hz
    · have := Reach.single (Step.decZ (w := w) (code := code) (ρ := ρ) (p := p) hi hz)
      have e : setR ρ r (ρ r - 1) = ρ := by
        rw [hz]; have := setR_self ρ r; rw [hz] at this; exact this
      rw [e]; exact this
    · obtain ⟨v, hv⟩ : ∃ v, ρ r = v + 1 := ⟨ρ r - 1, by omega⟩
      have := Reach.single (Step.decS (w := w) (p := p) hi hv)
      rw [show ρ r - 1 = v by omega]
      exact this
  | emit s ρ p => intro code base hA; exact Reach.single (Step.emit (hA.cons).1)
  | @seq a b ρ p ρ1 p1 ρ2 p2 c1 c2 o1 o2 _ _ iha ihb =>
    intro code base hA
    have hA2 := hA.append_right
    rw [Stmt.compile_length] at hA2
    have := (iha code base hA.append_left).trans (ihb code (base + a.len) hA2)
    simpa [Stmt.len, Nat.add_assoc] using this
  | @whileZ r body ρ p hz =>
    intro code base hA
    have := Reach.single (Step.decZ (w := w) (code := code) (ρ := ρ) (p := p) (hA.cons).1 hz)
    simpa [Stmt.len, Nat.add_assoc] using this
  | @whileS r body ρ p ρ1 p1 ρ2 p2 c1 c2 o1 o2 hnz _ _ ihb ihw =>
    intro code base hA
    obtain ⟨hi1, hA'⟩ := hA.cons
    obtain ⟨hi2, hA''⟩ := hA'.cons
    have hAj := hA''.append_right
    rw [Stmt.compile_length] at hAj
    obtain ⟨v, hv⟩ : ∃ v, ρ r = v + 1 := ⟨ρ r - 1, by omega⟩
    have s1 := Reach.single (Step.decS (w := w) (p := p) hi1 hv)
    have s2 := Reach.single (Step.inc (w := w) (code := code) (ρ := setR ρ r v) (p := p) hi2)
    rw [restore ρ r v hv] at s2
    have s3 := ihb code (base + 1 + 1) hA''.append_left
    have s4 := Reach.single (Step.jmp (w := w) (code := code) (ρ := ρ1) (p := p1) ((hAj.cons).1))
    have := (((s1.trans s2).trans s3).trans s4).trans (ihw code base hA)
    simp only [optCons, List.nil_append, List.append_nil] at this
    rw [show 2 + 1 + c1 + 1 + c2 = c1 + c2 + 4 by omega] at this
    exact this
  | @ifZT r a b ρ p ρ' p' c o hz _ iha =>
    intro code base hA
    obtain ⟨hi1, hA'⟩ := hA.cons
    obtain ⟨_, hA''⟩ := hA'.cons
    have hAa := (hA''.append_right).cons.2
    rw [Stmt.compile_length] at hAa
    have s1 := Reach.single (Step.decZ (w := w) (code := code) (ρ := ρ) (p := p) hi1 hz)
    rw [show base + 1 + 1 + b.len + 1 = base + b.len + 3 by omega] at hAa
    have s2 := iha code (base + b.len + 3) hAa
    have := s1.trans s2
    simp only [optCons, List.nil_append] at this
    rw [show base + b.len + 3 + a.len = base + (a.len + b.len + 3) by omega,
      show 2 + c = c + 2 by omega] at this
    exact this
  | @ifZF r a b ρ p ρ' p' c o hnz _ ihb =>
    intro code base hA
    obtain ⟨hi1, hA'⟩ := hA.cons
    obtain ⟨hi2, hA''⟩ := hA'.cons
    have hAj := hA''.append_right
    rw [Stmt.compile_length] at hAj
    obtain ⟨v, hv⟩ : ∃ v, ρ r = v + 1 := ⟨ρ r - 1, by omega⟩
    have s1 := Reach.single (Step.decS (w := w) (p := p) hi1 hv)
    have s2 := Reach.single (Step.inc (w := w) (code := code) (ρ := setR ρ r v) (p := p) hi2)
    rw [restore ρ r v hv] at s2
    have s3 := ihb code (base + 1 + 1) hA''.append_left
    have s4 := Reach.single (Step.jmp (w := w) (code := code) (ρ := ρ') (p := p') ((hAj.cons).1))
    have := ((s1.trans s2).trans s3).trans s4
    simp only [optCons, List.nil_append, List.append_nil] at this
    rw [show base + b.len + 3 + a.len = base + (a.len + b.len + 3) by omega,
      show 2 + 1 + c + 1 = c + 4 by omega] at this
    exact this
  | @ifSymT s a b ρ p ρ' p' c o hs _ iha =>
    intro code base hA
    obtain ⟨hi1, hA'⟩ := hA.cons
    have hAa := (hA'.append_right).cons.2
    rw [Stmt.compile_length] at hAa
    have s1 := Reach.single (Step.peekY (w := w) (code := code) (ρ := ρ) hi1 hs)
    rw [show base + 1 + b.len + 1 = base + b.len + 2 by omega] at hAa
    have s2 := iha code (base + b.len + 2) hAa
    have := s1.trans s2
    simp only [optCons, List.nil_append] at this
    rw [show base + b.len + 2 + a.len = base + (a.len + b.len + 2) by omega,
      show 1 + c = c + 1 by omega] at this
    exact this
  | @ifSymF s a b ρ p ρ' p' c o hs _ ihb =>
    intro code base hA
    obtain ⟨hi1, hA'⟩ := hA.cons
    have hAj := hA'.append_right
    rw [Stmt.compile_length] at hAj
    have s1 := Reach.single (Step.peekN (w := w) (code := code) (ρ := ρ) hi1 hs)
    have s3 := ihb code (base + 1) hA'.append_left
    have s4 := Reach.single (Step.jmp (w := w) (code := code) (ρ := ρ') (p := p') ((hAj.cons).1))
    have := (s1.trans s3).trans s4
    simp only [optCons, List.nil_append, List.append_nil] at this
    rw [show base + b.len + 2 + a.len = base + (a.len + b.len + 2) by omega,
      show 1 + c + 1 = c + 2 by omega] at this
    exact this
  | adv ρ p => intro code base hA; exact Reach.single (Step.adv (hA.cons).1)
  | rewind ρ p => intro code base hA; exact Reach.single (Step.rewind (hA.cons).1)

/-- Running a whole program from `pc = 0` ends at `pc = code.length`. -/
theorem Stmt.reach_of_exec {k : Nat} {w : List OutSym} {s : Stmt k} {ρ p ρ' p' c out}
    (h : Exec w s ρ p ρ' p' c out) :
    Reach w (s.compile 0) 0 ρ p (s.compile 0).length ρ' p' c out := by
  have := Stmt.compile_correct h (s.compile 0) 0 (fun i _ => by simp)
  rw [Stmt.compile_length]; simpa using this

end RM
end PvsBQP
