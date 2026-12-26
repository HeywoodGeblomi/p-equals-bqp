import RegisterMachine
import RMLib

/-!
# Bit-Array Extension of the Polynomial-Time Register Machine (`BitArrayRM`)

Extends `RM.Instr k` with two polynomial-time bit-array tapes (`Fin 2`), adding just two
instructions:
- `setBit (arr : Fin 2) (r : Fin (k + 1))`: sets bit `ρ r` of array `arr` to `true`
  in `2 * ρ r + 3` TM steps, leaving `ρ` and the input tape untouched;
- `testBitJ (arr : Fin 2) (r : Fin (k + 1)) (tgt : Nat)`: branches to `tgt` if bit `ρ r`
  of array `arr` is `true`, else advances to `pc + 1`, in `2 * ρ r + 3` TM steps.

Every existing `RM.Stmt k` macro lifts directly via `ArrStmt.base` with zero re-proof,
and `arr_polyTime_compose` packages any `ArrStmt k` emitter into `PolyTimeComputable`.
-/

namespace PvsBQP
namespace BitArrayRM

open RM

/-! ## 1. Extended Instructions, Semantics & Structured Statements -/

/-- Register-machine instructions extended with 2 bit-array tapes. -/
inductive ArrInstr (k : Nat) where
  | base (i : Instr k)
  | setBit (arr : Fin 2) (r : Fin (k + 1))
  | testBitJ (arr : Fin 2) (r : Fin (k + 1)) (tgt : Nat)

/-- Logical contents of the 2 bit arrays. -/
abbrev Arrs := Fin 2 → Nat → Bool

def arrs0 : Arrs := fun _ _ => false

def setArr (A : Arrs) (arr : Fin 2) (idx : Nat) : Arrs :=
  fun a i => if a = arr ∧ i = idx then true else A a i

/-- Single-step semantics for `ArrInstr`. -/
inductive ArrStep {k : Nat} (w : List OutSym) (code : List (ArrInstr k)) :
    Nat → Regs k → Nat → Arrs → Nat → Regs k → Nat → Arrs → Nat → Option OutSym → Prop where
  | base {pc ρ p A pc' ρ' p' c o} {i : Instr k}
      (hi : code[pc]? = some (.base i))
      (hs : Step w (code.map (fun x => match x with | .base j => j | _ => .jmp 0))
              pc ρ p pc' ρ' p' c o) :
      ArrStep w code pc ρ p A pc' ρ' p' A c o
  | setBit {pc ρ p A arr r}
      (hi : code[pc]? = some (.setBit arr r)) :
      ArrStep w code pc ρ p A (pc + 1) ρ p (setArr A arr (ρ r)) (2 * ρ r + 3) none
  | testBitT {pc ρ p A arr r tgt}
      (hi : code[pc]? = some (.testBitJ arr r tgt))
      (ht : A arr (ρ r) = true) :
      ArrStep w code pc ρ p A tgt ρ p A (2 * ρ r + 3) none
  | testBitF {pc ρ p A arr r tgt}
      (hi : code[pc]? = some (.testBitJ arr r tgt))
      (hf : A arr (ρ r) = false) :
      ArrStep w code pc ρ p A (pc + 1) ρ p A (2 * ρ r + 3) none

/-- Multi-step reachability for `ArrInstr`. -/
inductive ArrReach {k : Nat} (w : List OutSym) (code : List (ArrInstr k)) :
    Nat → Regs k → Nat → Arrs → Nat → Regs k → Nat → Arrs → Nat → List OutSym → Prop where
  | refl (pc ρ p A) : ArrReach w code pc ρ p A pc ρ p A 0 []
  | step {pc ρ p A pc1 ρ1 p1 A1 pc2 ρ2 p2 A2 c1 c2 o1 o2}
      (h1 : ArrStep w code pc ρ p A pc1 ρ1 p1 A1 c1 o1)
      (h2 : ArrReach w code pc1 ρ1 p1 A1 pc2 ρ2 p2 A2 c2 o2) :
      ArrReach w code pc ρ p A pc2 ρ2 p2 A2 (c1 + c2) (optCons o1 o2)

theorem ArrReach.trans {k : Nat} {w : List OutSym} {code : List (ArrInstr k)}
    {pc0 ρ0 p0 A0 pc1 ρ1 p1 A1 pc2 ρ2 p2 A2 c1 c2 o1 o2}
    (h1 : ArrReach w code pc0 ρ0 p0 A0 pc1 ρ1 p1 A1 c1 o1)
    (h2 : ArrReach w code pc1 ρ1 p1 A1 pc2 ρ2 p2 A2 c2 o2) :
    ArrReach w code pc0 ρ0 p0 A0 pc2 ρ2 p2 A2 (c1 + c2) (o1 ++ o2) := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [Nat.add_assoc, optCons_append]
    exact .step hs (ih h2)

theorem ArrReach.single {k : Nat} {w : List OutSym} {code : List (ArrInstr k)}
    {pc ρ p A pc' ρ' p' A' c o}
    (hs : ArrStep w code pc ρ p A pc' ρ' p' A' c o) :
    ArrReach w code pc ρ p A pc' ρ' p' A' c (optCons o []) := by
  simpa using ArrReach.step hs (.refl _ _ _ _)

/-- Structured statements mixing `RM.Stmt k` blocks with bit-array operations. -/
inductive ArrStmt (k : Nat) where
  | base (s : Stmt k)
  | setBit (arr : Fin 2) (r : Fin (k + 1))
  | ifBit (arr : Fin 2) (r : Fin (k + 1)) (sThen sElse : ArrStmt k)
  | seq (s1 s2 : ArrStmt k)
  | whileDec (r : Fin (k + 1)) (body : ArrStmt k)

/-- Big-step semantics for `ArrStmt`. -/
inductive ArrExec {k : Nat} (w : List OutSym) :
    ArrStmt k → Regs k → Nat → Arrs → Regs k → Nat → Arrs → Nat → List OutSym → Prop where
  | base {s ρ p A ρ' p' c out}
      (he : Exec w s ρ p ρ' p' c out) :
      ArrExec w (.base s) ρ p A ρ' p' A c out
  | setBit {arr r ρ p A} :
      ArrExec w (.setBit arr r) ρ p A ρ p (setArr A arr (ρ r)) (2 * ρ r + 3) []
  | ifBitT {arr r sThen sElse ρ p A ρ' p' A' c out}
      (ht : A arr (ρ r) = true)
      (he : ArrExec w sThen ρ p A ρ' p' A' c out) :
      ArrExec w (.ifBit arr r sThen sElse) ρ p A ρ' p' A' (2 * ρ r + 3 + c) out
  | ifBitF {arr r sThen sElse ρ p A ρ' p' A' c out}
      (hf : A arr (ρ r) = false)
      (he : ArrExec w sElse ρ p A ρ' p' A' c out) :
      ArrExec w (.ifBit arr r sThen sElse) ρ p A ρ' p' A' (2 * ρ r + 3 + (c + 1)) out
  | seq {s1 s2 ρ0 p0 A0 ρ1 p1 A1 ρ2 p2 A2 c1 c2 o1 o2}
      (h1 : ArrExec w s1 ρ0 p0 A0 ρ1 p1 A1 c1 o1)
      (h2 : ArrExec w s2 ρ1 p1 A1 ρ2 p2 A2 c2 o2) :
      ArrExec w (.seq s1 s2) ρ0 p0 A0 ρ2 p2 A2 (c1 + c2) (o1 ++ o2)
  | whileDecZ {r body ρ p A} (hz : ρ r = 0) :
      ArrExec w (.whileDec r body) ρ p A ρ p A 2 []
  | whileDecS {r body ρ p A ρ1 p1 A1 ρ2 p2 A2 v c1 c2 o1 o2}
      (hv : ρ r = v + 1)
      (hb : ArrExec w body (setR ρ r v) p A ρ1 p1 A1 c1 o1)
      (hr : ArrExec w (.whileDec r body) ρ1 p1 A1 ρ2 p2 A2 c2 o2) :
      ArrExec w (.whileDec r body) ρ p A ρ2 p2 A2 (2 + c1 + 1 + c2) (o1 ++ o2)

def ArrStmt.len {k : Nat} : ArrStmt k → Nat
  | .base s => s.len
  | .setBit _ _ => 1
  | .ifBit _ _ sThen sElse => 1 + sElse.len + 1 + sThen.len
  | .seq s1 s2 => s1.len + s2.len
  | .whileDec _ body => 1 + body.len + 1

def ArrStmt.compile {k : Nat} : ArrStmt k → Nat → List (ArrInstr k)
  | .base s, off => (s.compile off).map .base
  | .setBit arr r, _ => [.setBit arr r]
  | .ifBit arr r sThen sElse, off =>
    [.testBitJ arr r (off + 1 + sElse.len + 1)] ++
    sElse.compile (off + 1) ++
    [.base (.jmp (off + 1 + sElse.len + 1 + sThen.len))] ++
    sThen.compile (off + 1 + sElse.len + 1)
  | .seq s1 s2, off => s1.compile off ++ s2.compile (off + s1.len)
  | .whileDec r body, off =>
    [.base (.decJZ r (off + 1 + body.len + 1))] ++
    body.compile (off + 1) ++
    [.base (.jmp off)]

theorem ArrStmt.compile_length {k : Nat} (s : ArrStmt k) :
    ∀ off, (s.compile off).length = s.len := by
  induction s with
  | base s => intro off; simp [ArrStmt.compile, ArrStmt.len, Stmt.compile_length]
  | setBit _ _ => intro _; rfl
  | ifBit _ _ sThen sElse ihT ihE =>
    intro off
    simp only [ArrStmt.compile, ArrStmt.len, List.length_append, List.length_singleton, ihT, ihE]
  | seq s1 s2 ih1 ih2 =>
    intro off
    simp only [ArrStmt.compile, ArrStmt.len, List.length_append, ih1, ih2]
  | whileDec _ body ih =>
    intro off
    simp only [ArrStmt.compile, ArrStmt.len, List.length_append, List.length_singleton, ih]

def ArrAt {k : Nat} (code : List (ArrInstr k)) (off : Nat) (l : List (ArrInstr k)) : Prop :=
  ∀ i (h : i < l.length), code[off + i]? = some (l[i]'h)

theorem ArrAt.append_left {k : Nat} {code : List (ArrInstr k)} {off : Nat} {l l' : List (ArrInstr k)}
    (h : ArrAt code off (l ++ l')) : ArrAt code off l := by
  intro i hi
  have h1 := h i (by simp; omega)
  simp [List.getElem_append_left hi] at h1
  exact h1

theorem ArrAt.append_right {k : Nat} {code : List (ArrInstr k)} {off : Nat} {l l' : List (ArrInstr k)}
    (h : ArrAt code off (l ++ l')) : ArrAt code (off + l.length) l' := by
  intro i hi
  have h1 := h (l.length + i) (by simp; omega)
  rw [← Nat.add_assoc] at h1
  simp [List.getElem_append_right (Nat.le_add_right l.length i)] at h1
  exact h1

theorem ArrAt.cons {k : Nat} {code : List (ArrInstr k)} {off : Nat} {a : ArrInstr k}
    {l : List (ArrInstr k)} (h : ArrAt code off (a :: l)) :
    code[off]? = some a ∧ ArrAt code (off + 1) l := by
  refine ⟨by have h0 := h 0 (by simp); simpa using h0, ?_⟩
  intro i hi
  have h1 := h (i + 1) (by simp; omega)
  rw [show off + (i + 1) = off + 1 + i by omega] at h1
  simpa using h1

/-- Direct lift of `RM.Exec` on a `code` whose slice at `off` is `(s.compile off).map .base`. -/
theorem arrReach_of_exec {k : Nat} {w : List OutSym} {code : List (ArrInstr k)}
    {s : Stmt k} {off : Nat} {ρ p ρ' p' c out} (A : Arrs)
    (hat : ArrAt code off ((s.compile off).map .base))
    (he : Exec w s ρ p ρ' p' c out) :
    ArrReach w code off ρ p A (off + s.len) ρ' p' A c out := by
  let bcode := code.map (fun x => match x with | .base j => j | _ => .jmp 0)
  induction he generalizing off with
  | skip => simpa [Stmt.len] using ArrReach.refl off _ _ A
  | inc r ρ p =>
    have h0 := (hat.cons).1
    have hst : Step w bcode off ρ p (off + 1) (setR ρ r (ρ r + 1)) p 1 none :=
      .inc (by simp [bcode, List.getElem?_map, h0])
    exact ArrReach.single (.base h0 hst)
  | dec r ρ p =>
    have h0 := (hat.cons).1
    cases hv : ρ r with
    | zero =>
      have hset : setR ρ r (0 - 1) = ρ := by
        funext x; by_cases hx : x = r
        · subst hx; simp [setR, hv]
        · simp [setR, hx]
      have hst : Step w bcode off ρ p (off + 1) ρ p 2 none :=
        .decZ (by simp [bcode, List.getElem?_map, h0]) hv
      simpa [hv, hset, Stmt.len] using ArrReach.single (.base h0 hst (A := A))
    | succ v =>
      have hst : Step w bcode off ρ p (off + 1) (setR ρ r v) p 2 none :=
        .decS (tgt := off + 1) (by simp [bcode, List.getElem?_map, h0]) hv
      simpa [hv, Stmt.len] using ArrReach.single (.base h0 hst (A := A))
  | emit sym ρ p =>
    have h0 := (hat.cons).1
    have hst : Step w bcode off ρ p (off + 1) ρ p 1 (some sym) :=
      .emit (by simp [bcode, List.getElem?_map, h0])
    exact ArrReach.single (.base h0 hst)
  | adv ρ p =>
    have h0 := (hat.cons).1
    have hst : Step w bcode off ρ p (off + 1) ρ (min (p + 1) w.length) 1 none :=
      .adv (by simp [bcode, List.getElem?_map, h0])
    exact ArrReach.single (.base h0 hst)
  | rewind ρ p =>
    have h0 := (hat.cons).1
    have hst : Step w bcode off ρ p (off + 1) ρ 0 (p + 2) none :=
      .rewind (by simp [bcode, List.getElem?_map, h0])
    exact ArrReach.single (.base h0 hst)
  | seq _ _ ih1 ih2 =>
    simp only [Stmt.compile, List.map_append, Stmt.len] at hat ⊢
    have h1 := ih1 hat.append_left
    have h2 := ih2 (by
      have hr := hat.append_right
      simpa [List.length_map, Stmt.compile_length] using hr)
    simpa [Nat.add_assoc] using h1.trans h2
  | whileZ hz =>
    rename_i r body ρ p
    simp only [Stmt.compile, List.map_cons, List.map_append, List.map_nil, Stmt.len] at hat ⊢
    have h0 := (hat.cons).1
    have hst : Step w bcode off ρ p (off + body.len + 3) ρ p 2 none :=
      .decZ (by simp [bcode, List.getElem?_map, h0]) hz
    simpa [Nat.add_assoc] using ArrReach.single (.base h0 hst (A := A))
  | @whileS r body ρ p ρ1 p1 ρ2 p2 c1 c2 o1 o2 hne _ _ ihb ihr =>
    obtain ⟨v, hv⟩ : ∃ v, ρ r = v + 1 := ⟨ρ r - 1, by omega⟩
    simp only [Stmt.compile, List.map_cons, List.map_append, List.map_nil, Stmt.len] at hat ⊢
    have ⟨h0, hat1⟩ := hat.cons
    have ⟨h1, hat2⟩ := hat1.cons
    have hbody := hat2.append_left
    have hjmp := (hat2.append_right.cons).1
    simp only [List.length_map, Stmt.compile_length] at hjmp
    have hst0 : Step w bcode off ρ p (off + 1) (setR ρ r v) p 2 none :=
      .decS (tgt := off + body.len + 3) (by simp [bcode, List.getElem?_map, h0]) hv
    have hst1 : Step w bcode (off + 1) (setR ρ r v) p (off + 1 + 1) ρ p 1 none := by
      have hinc : Step w bcode (off + 1) (setR ρ r v) p (off + 1 + 1)
          (setR (setR ρ r v) r ((setR ρ r v) r + 1)) p 1 none :=
        .inc (by simp [bcode, List.getElem?_map, h1])
      have hrest : setR (setR ρ r v) r ((setR ρ r v) r + 1) = ρ := by
        funext x; by_cases hx : x = r
        · subst hx; simp [setR, hv]
        · simp [setR, hx]
      rwa [hrest] at hinc
    have hr0 := ArrReach.single (.base h0 hst0 (A := A))
    have hr1 := ArrReach.single (.base h1 hst1 (A := A))
    have hrb := ihb (by simpa [Nat.add_assoc] using hbody)
    have hstJ : Step w bcode (off + 2 + body.len) ρ1 p1 off ρ1 p1 1 none :=
      .jmp (by simp [bcode, List.getElem?_map, show off + 2 + body.len = off + 1 + 1 + body.len by omega, hjmp])
    have hrJ := ArrReach.single (.base (by simpa [Nat.add_assoc] using hjmp) hstJ (A := A))
    have hrr := ihr (by simpa [Stmt.compile, List.map_cons, List.map_append, List.map_nil] using hat)
    have hall := (((hr0.trans hr1).trans hrb).trans hrJ).trans hrr
    have hcost : 2 + 1 + c1 + 1 + c2 = c1 + c2 + 4 := by omega
    rw [hcost] at hall
    simpa [Stmt.len, Nat.add_assoc, List.nil_append, List.append_nil] using hall
  | @ifZT r a b ρ p ρ' p' c o hz _ ih =>
    simp only [Stmt.compile, List.map_cons, List.map_append, Stmt.len] at hat ⊢
    have ⟨h0, hat1⟩ := hat.cons
    have ⟨_, hat2⟩ := hat1.cons
    have ha := (hat2.append_right.cons).2
    simp only [List.length_map, Stmt.compile_length] at ha
    have hst0 : Step w bcode off ρ p (off + b.len + 3) ρ p 2 none :=
      .decZ (by simp [bcode, List.getElem?_map, h0]) hz
    have hr0 := ArrReach.single (.base h0 hst0 (A := A))
    have hra := ih (by
      have heq : off + 1 + 1 + b.len + 1 = off + b.len + 3 := by omega
      rwa [heq] at ha)
    have hall := hr0.trans hra
    have hpc : off + b.len + 3 + a.len = off + (a.len + b.len + 3) := by omega
    have hcost : 2 + c = c + 2 := by omega
    rw [hpc, hcost] at hall
    simpa [List.nil_append] using hall
  | @ifZF r a b ρ p ρ' p' c o hne _ ih =>
    obtain ⟨v, hv⟩ : ∃ v, ρ r = v + 1 := ⟨ρ r - 1, by omega⟩
    simp only [Stmt.compile, List.map_cons, List.map_append, Stmt.len] at hat ⊢
    have ⟨h0, hat1⟩ := hat.cons
    have ⟨h1, hat2⟩ := hat1.cons
    have hb := hat2.append_left
    have hjmp := (hat2.append_right.cons).1
    simp only [List.length_map, Stmt.compile_length] at hjmp
    have hst0 : Step w bcode off ρ p (off + 1) (setR ρ r v) p 2 none :=
      .decS (tgt := off + b.len + 3) (by simp [bcode, List.getElem?_map, h0]) hv
    have hst1 : Step w bcode (off + 1) (setR ρ r v) p (off + 1 + 1) ρ p 1 none := by
      have hinc : Step w bcode (off + 1) (setR ρ r v) p (off + 1 + 1)
          (setR (setR ρ r v) r ((setR ρ r v) r + 1)) p 1 none :=
        .inc (by simp [bcode, List.getElem?_map, h1])
      have hrest : setR (setR ρ r v) r ((setR ρ r v) r + 1) = ρ := by
        funext x; by_cases hx : x = r
        · subst hx; simp [setR, hv]
        · simp [setR, hx]
      rwa [hrest] at hinc
    have hr0 := ArrReach.single (.base h0 hst0 (A := A))
    have hr1 := ArrReach.single (.base h1 hst1 (A := A))
    have hrb := ih (by simpa [Nat.add_assoc] using hb)
    have hstJ : Step w bcode (off + 2 + b.len) ρ' p' (off + b.len + 3 + a.len) ρ' p' 1 none :=
      .jmp (by simp [bcode, List.getElem?_map, show off + 2 + b.len = off + 1 + 1 + b.len by omega, hjmp])
    have hrJ := ArrReach.single (.base (by simpa [Nat.add_assoc] using hjmp) hstJ (A := A))
    have hall := ((hr0.trans hr1).trans hrb).trans hrJ
    have hpc : off + b.len + 3 + a.len = off + (a.len + b.len + 3) := by omega
    have hcost : 2 + 1 + c + 1 = c + 4 := by omega
    rw [hpc, hcost] at hall
    simpa [List.nil_append, List.append_nil] using hall
  | @ifSymT sym a b ρ p ρ' p' c o ht _ ih =>
    simp only [Stmt.compile, List.map_cons, List.map_append, Stmt.len] at hat ⊢
    have ⟨h0, hat1⟩ := hat.cons
    have ha := (hat1.append_right.cons).2
    simp only [List.length_map, Stmt.compile_length] at ha
    have hst0 : Step w bcode off ρ p (off + b.len + 2) ρ p 1 none :=
      .peekY (by simp [bcode, List.getElem?_map, h0]) ht
    have hr0 := ArrReach.single (.base h0 hst0 (A := A))
    have hra := ih (by
      have heq : off + 1 + b.len + 1 = off + b.len + 2 := by omega
      rwa [heq] at ha)
    have hall := hr0.trans hra
    have hpc : off + b.len + 2 + a.len = off + (a.len + b.len + 2) := by omega
    have hcost : 1 + c = c + 1 := by omega
    rw [hpc, hcost] at hall
    simpa [List.nil_append] using hall
  | @ifSymF sym a b ρ p ρ' p' c o hf _ ih =>
    simp only [Stmt.compile, List.map_cons, List.map_append, Stmt.len] at hat ⊢
    have ⟨h0, hat1⟩ := hat.cons
    have hb := hat1.append_left
    have hjmp := (hat1.append_right.cons).1
    simp only [List.length_map, Stmt.compile_length] at hjmp
    have hst0 : Step w bcode off ρ p (off + 1) ρ p 1 none :=
      .peekN (tgt := off + b.len + 2) (by simp [bcode, List.getElem?_map, h0]) hf
    have hr0 := ArrReach.single (.base h0 hst0 (A := A))
    have hrb := ih hb
    have hstJ : Step w bcode (off + 1 + b.len) ρ' p' (off + b.len + 2 + a.len) ρ' p' 1 none :=
      .jmp (by simp [bcode, List.getElem?_map, hjmp])
    have hrJ := ArrReach.single (.base hjmp hstJ (A := A))
    have hall := (hr0.trans hrb).trans hrJ
    have hpc : off + b.len + 2 + a.len = off + (a.len + b.len + 2) := by omega
    have hcost : 1 + c + 1 = c + 2 := by omega
    rw [hpc, hcost] at hall
    simpa [List.nil_append, List.append_nil] using hall

/-- Compilation correctness for `ArrStmt`. -/
theorem ArrStmt.compile_correct {k : Nat} {w : List OutSym} {s : ArrStmt k}
    {ρ p ρ' p' c out} {A A' : Arrs}
    (he : ArrExec w s ρ p A ρ' p' A' c out) :
    ∀ {code : List (ArrInstr k)} {base : Nat},
      ArrAt code base (s.compile base) →
      ArrReach w code base ρ p A (base + s.len) ρ' p' A' c out := by
  induction he with
  | base hbe =>
    intro code base hat
    exact arrReach_of_exec _ hat hbe
  | setBit =>
    intro code base hat
    have h0 := (hat.cons).1
    exact ArrReach.single (.setBit h0)
  | @ifBitT arr r sThen sElse ρ p A ρ' p' A' c out ht _ ih =>
    intro code base hat
    simp only [ArrStmt.compile, ArrStmt.len] at hat ⊢
    have h0 := (hat.append_left.append_left.append_left.cons).1
    have hsT := hat.append_right
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      ArrStmt.compile_length, ← Nat.add_assoc] at hsT
    have hr0 := ArrReach.single (.testBitT (w := w) (p := p) h0 ht)
    have hrt := ih hsT
    simpa [Nat.add_assoc, List.nil_append] using hr0.trans hrt
  | @ifBitF arr r sThen sElse ρ p A ρ' p' A' c out hf _ ih =>
    intro code base hat
    simp only [ArrStmt.compile, ArrStmt.len] at hat ⊢
    have h0 := (hat.append_left.append_left.append_left.cons).1
    have hsE := hat.append_left.append_left.append_right
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at hsE
    have hjmp := (hat.append_left.append_right.cons).1
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      ArrStmt.compile_length, ← Nat.add_assoc] at hjmp
    let bcode := code.map (fun x => match x with | .base j => j | _ => .jmp 0)
    have hr0 := ArrReach.single (.testBitF (w := w) (p := p) h0 hf)
    have hre := ih hsE
    have hstJ : Step w bcode (base + 1 + sElse.len) ρ' p'
        (base + 1 + sElse.len + 1 + sThen.len) ρ' p' 1 none :=
      .jmp (by simp [bcode, List.getElem?_map, hjmp])
    have hrJ := ArrReach.single (.base hjmp hstJ (A := A'))
    simpa [Nat.add_assoc, List.nil_append, List.append_nil] using (hr0.trans hre).trans hrJ
  | seq _ _ ih1 ih2 =>
    intro code base hat
    simp only [ArrStmt.compile, ArrStmt.len] at hat ⊢
    have h1 := ih1 hat.append_left
    have h2 := ih2 (by simpa [ArrStmt.compile_length] using hat.append_right)
    simpa [Nat.add_assoc] using h1.trans h2
  | @whileDecZ r body ρ p A hz =>
    intro code base hat
    simp only [ArrStmt.compile, ArrStmt.len] at hat ⊢
    have h0 := (hat.append_left.append_left.cons).1
    let bcode := code.map (fun x => match x with | .base j => j | _ => .jmp 0)
    have hst : Step w bcode base ρ p (base + 1 + body.len + 1) ρ p 2 none :=
      .decZ (by simp [bcode, List.getElem?_map, h0]) hz
    simpa [Nat.add_assoc] using ArrReach.single (.base h0 hst (A := A))
  | @whileDecS r body ρ p A ρ1 p1 A1 ρ2 p2 A2 v c1 c2 o1 o2 hv _ _ ihb ihr =>
    intro code base hat
    simp only [ArrStmt.compile, ArrStmt.len] at hat ⊢
    have h0 := (hat.append_left.append_left.cons).1
    have hbody := hat.append_left.append_right
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at hbody
    have hjmp := (hat.append_right.cons).1
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      ArrStmt.compile_length, ← Nat.add_assoc] at hjmp
    let bcode := code.map (fun x => match x with | .base j => j | _ => .jmp 0)
    have hst0 : Step w bcode base ρ p (base + 1) (setR ρ r v) p 2 none :=
      .decS (tgt := base + 1 + body.len + 1) (by simp [bcode, List.getElem?_map, h0]) hv
    have hr0 := ArrReach.single (.base h0 hst0 (A := A))
    have hrb := ihb hbody
    have hstJ : Step w bcode (base + 1 + body.len) ρ1 p1 base ρ1 p1 1 none :=
      .jmp (by simp [bcode, List.getElem?_map, hjmp])
    have hrJ := ArrReach.single (.base hjmp hstJ (A := A1))
    have hrr := ihr (by simpa [ArrStmt.compile] using hat)
    simpa [ArrStmt.len, Nat.add_assoc, List.nil_append, List.append_nil] using
      ((hr0.trans hrb).trans hrJ).trans hrr

theorem ArrStmt.reach_of_exec {k : Nat} {w : List OutSym} {s : ArrStmt k}
    {ρ p ρ' p' c out} {A A' : Arrs}
    (he : ArrExec w s ρ p A ρ' p' A' c out) :
    ArrReach w (s.compile 0) 0 ρ p A (s.compile 0).length ρ' p' A' c out := by
  have hat : ArrAt (s.compile 0) 0 (s.compile 0) := fun i hi => by simp [hi]
  simpa [ArrStmt.compile_length] using ArrStmt.compile_correct he hat

/-- Cost-bounded `ArrStmt` execution. -/
def ArrRuns {k : Nat} (w : List OutSym) (s : ArrStmt k)
    (ρ : Regs k) (p : Nat) (A : Arrs)
    (ρ' : Regs k) (p' : Nat) (A' : Arrs) (bound : Nat) (out : List OutSym) : Prop :=
  ∃ c ≤ bound, ArrExec w s ρ p A ρ' p' A' c out

theorem ArrRuns.mono {k : Nat} {w : List OutSym} {s : ArrStmt k}
    {ρ p A ρ' p' A' b1 b2 out} (h : ArrRuns w s ρ p A ρ' p' A' b1 out) (hle : b1 ≤ b2) :
    ArrRuns w s ρ p A ρ' p' A' b2 out :=
  let ⟨c, hc, he⟩ := h; ⟨c, Nat.le_trans hc hle, he⟩

theorem ArrRuns.of_base {k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ p ρ' p' b out} (A : Arrs) (h : Runs w s ρ p ρ' p' b out) :
    ArrRuns w (.base s) ρ p A ρ' p' A b out :=
  let ⟨c, hc, he⟩ := h; ⟨c, hc, .base he⟩

theorem ArrRuns.seq {k : Nat} {w : List OutSym} {s1 s2 : ArrStmt k}
    {ρ0 p0 A0 ρ1 p1 A1 ρ2 p2 A2 b1 b2 o1 o2}
    (h1 : ArrRuns w s1 ρ0 p0 A0 ρ1 p1 A1 b1 o1)
    (h2 : ArrRuns w s2 ρ1 p1 A1 ρ2 p2 A2 b2 o2) :
    ArrRuns w (.seq s1 s2) ρ0 p0 A0 ρ2 p2 A2 (b1 + b2) (o1 ++ o2) :=
  let ⟨c1, hc1, he1⟩ := h1
  let ⟨c2, hc2, he2⟩ := h2
  ⟨c1 + c2, Nat.add_le_add hc1 hc2, .seq he1 he2⟩

/-! ## 2. Bit-Array Tape & Seek-Counter Tape Lemmas -/

/-- A bit-array tape with left stack `l` (reversed prefix before head) and right list `r` (at & after head). -/
def arrTapeAt (l r : List Bool) : Tape :=
  { left := l.map some, head := r.head?.map id, right := r.tail.map some }

/-- Logical bit-array function represented by `(l, r)`. -/
def arrVal (l r : List Bool) (i : Nat) : Bool :=
  (l.reverse ++ r)[i]?.getD false

theorem arrTapeAt_blank : arrTapeAt [] [] = Tape.blank := rfl

theorem arrTapeAt_head (l r : List Bool) :
    (arrTapeAt l r).head = r.head? := by
  cases r <;> rfl

theorem arrVal_at_pos (l r : List Bool) :
    arrVal l r l.length = (r.head?.getD false) := by
  unfold arrVal
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_reverse, Nat.sub_self]
  cases r <;> rfl

/-- Step right on `arrTapeAt`, padding `false` if at the right end. -/
def arrStepR (l r : List Bool) : List Bool × List Bool :=
  match r with
  | [] => (false :: l, [])
  | b :: rs => (b :: l, rs)

theorem applyAction_arrStepR (l r : List Bool) :
    applyAction (some ((arrTapeAt l r).head.getD false), .R) (arrTapeAt l r) =
      arrTapeAt (arrStepR l r).1 (arrStepR l r).2 := by
  cases r with
  | nil =>
    simp [arrTapeAt, arrStepR, applyAction, Tape.move, Tape.pushBlankTrim]
  | cons b rs =>
    cases rs <;> simp [arrTapeAt, arrStepR, applyAction, Tape.move, Tape.pushBlankTrim]

theorem arrVal_stepR (l r : List Bool) (i : Nat) :
    arrVal (arrStepR l r).1 (arrStepR l r).2 i = arrVal l r i := by
  cases r with
  | nil =>
    unfold arrVal arrStepR
    simp only [List.reverse_cons, List.append_nil]
    by_cases hi : i < l.length
    · rw [List.getElem?_append_left (by simpa using hi)]
    · by_cases heq : i = l.length
      · subst heq
        have h1 : (l.reverse ++ [false])[l.length]? = some false := by
          rw [List.getElem?_append_right (by simp)]; simp
        have h2 : l.reverse[l.length]? = none := List.getElem?_eq_none (by simp)
        rw [h1, h2]; rfl
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  | cons b rs =>
    unfold arrVal arrStepR
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem applyAction_arrStepL (b : Bool) (l r : List Bool) :
    applyAction ((arrTapeAt (b :: l) r).head, .L) (arrTapeAt (b :: l) r) =
      arrTapeAt l (b :: r) := by
  cases r <;> simp [arrTapeAt, applyAction, Tape.move, Tape.pushBlankTrim]

def arrWriteTrue (r : List Bool) : List Bool :=
  match r with
  | [] => [true]
  | _ :: rs => true :: rs

theorem applyAction_arrWriteTrue (l r : List Bool) :
    applyAction (some true, .S) (arrTapeAt l r) = arrTapeAt l (arrWriteTrue r) := by
  cases r <;> simp [arrTapeAt, arrWriteTrue, applyAction, Tape.move]

theorem arrVal_writeTrue (l r : List Bool) (i : Nat) :
    arrVal l (arrWriteTrue r) i = if i = l.length then true else arrVal l r i := by
  unfold arrVal arrWriteTrue
  by_cases hi : i = l.length
  · subst hi
    cases r <;> simp
  · by_cases hlt : i < l.length
    · simp only [hi, ↓reduceIte]
      rw [List.getElem?_append_left (by simpa using hlt),
          List.getElem?_append_left (by simpa using hlt)]
    · have hgt : l.length < i := by omega
      simp only [hi, ↓reduceIte]
      rw [List.getElem?_append_right (by simp; omega),
          List.getElem?_append_right (by simp; omega)]
      have hpos : 0 < i - l.reverse.length := by simp; omega
      cases r with
      | nil =>
        rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp)]
      | cons b rs =>
        obtain ⟨k, hk⟩ : ∃ k, i - l.reverse.length = k + 1 := ⟨i - l.reverse.length - 1, by omega⟩
        rw [hk]
        rfl

/-- Seek-state of a unary counter tape during array seek: `a` ones on left, `b` ones at/right of head. -/
def seekReg (a b : Nat) : Tape :=
  { left := List.replicate a (some true)
    head := if b = 0 then none else some true
    right := List.replicate (b - 1) (some true) }

/-- Counter tape parked at left blank with `b` ones to its right. -/
def seekBlank (b : Nat) : Tape :=
  { left := [], head := none, right := List.replicate b (some true) }

theorem seekReg_zero_right (v : Nat) : seekReg v 0 = regTape v := rfl

theorem seekReg_moveL_succ (a b : Nat) :
    applyAction ((seekReg (a + 1) b).head, .L) (seekReg (a + 1) b) = seekReg a (b + 1) := by
  cases b with
  | zero => simp [seekReg, applyAction, Tape.move, Tape.pushBlankTrim, List.replicate_succ]
  | succ b' => simp [seekReg, applyAction, Tape.move, Tape.pushBlankTrim, List.replicate_succ]

theorem seekReg_moveL_zero (b : Nat) :
    applyAction ((seekReg 0 b).head, .L) (seekReg 0 b) = seekBlank b := by
  cases b with
  | zero => simp [seekReg, seekBlank, applyAction, Tape.move, Tape.pushBlankTrim]
  | succ b' => simp [seekReg, seekBlank, applyAction, Tape.move, Tape.pushBlankTrim, List.replicate_succ]

theorem seekBlank_moveR (b : Nat) :
    applyAction ((seekBlank b).head, .R) (seekBlank b) = seekReg 0 b := by
  cases b with
  | zero => simp [seekReg, seekBlank, applyAction, Tape.move, Tape.pushBlankTrim]
  | succ b' => simp [seekReg, seekBlank, applyAction, Tape.move, Tape.pushBlankTrim, List.replicate_succ]

theorem seekReg_moveR_succ (a b : Nat) :
    applyAction ((seekReg a (b + 1)).head, .R) (seekReg a (b + 1)) = seekReg (a + 1) b := by
  cases b with
  | zero => simp [seekReg, applyAction, Tape.move, Tape.pushBlankTrim, List.replicate_succ]
  | succ b' => simp [seekReg, applyAction, Tape.move, Tape.pushBlankTrim, List.replicate_succ]

/-! ## 3. Multi-Tape DTM Compilation (`ArrFull`) & `arr_polyTime_compose` -/

section Layout
variable (kf R : Nat)

def amT (i : Fin (kf + 1)) : Fin (kf + R + 6 + 1) := ⟨i.val, by omega⟩
def abT (j : Fin 3) : Fin (kf + R + 6 + 1) := ⟨kf + 1 + j.val, by omega⟩
def arT (r : Fin (R + 1)) : Fin (kf + R + 6 + 1) := ⟨kf + 4 + r.val, by omega⟩
def aaT (a : Fin 2) : Fin (kf + R + 6 + 1) := ⟨kf + R + 5 + a.val, by omega⟩

def acmb {α : Type} (a : Fin (kf + 1) → α) (b : Fin 3 → α) (g : Fin (R + 1) → α)
    (ar : Fin 2 → α) : Fin (kf + R + 6 + 1) → α := fun i =>
  if h1 : i.val < kf + 1 then a ⟨i.val, h1⟩
  else if h2 : i.val < kf + 4 then b ⟨i.val - (kf + 1), by omega⟩
  else if h3 : i.val < kf + R + 5 then g ⟨i.val - (kf + 4), by omega⟩
  else ar ⟨i.val - (kf + R + 5), by omega⟩

@[simp] theorem acmb_m {α} (a : Fin (kf + 1) → α) (b : Fin 3 → α) (g : Fin (R + 1) → α)
    (ar : Fin 2 → α) (i : Fin (kf + 1)) : acmb kf R a b g ar (amT kf R i) = a i := by
  simp [acmb, amT, i.isLt]

@[simp] theorem acmb_b {α} (a : Fin (kf + 1) → α) (b : Fin 3 → α) (g : Fin (R + 1) → α)
    (ar : Fin 2 → α) (j : Fin 3) : acmb kf R a b g ar (abT kf R j) = b j := by
  have h1 : ¬ (kf + 1 + j.val < kf + 1) := by omega
  have h2 : kf + 1 + j.val < kf + 4 := by have := j.isLt; omega
  simp [acmb, abT, h1, h2]

@[simp] theorem acmb_r {α} (a : Fin (kf + 1) → α) (b : Fin 3 → α) (g : Fin (R + 1) → α)
    (ar : Fin 2 → α) (r : Fin (R + 1)) : acmb kf R a b g ar (arT kf R r) = g r := by
  have h1 : ¬ (kf + 4 + r.val < kf + 1) := by omega
  have h2 : ¬ (kf + 4 + r.val < kf + 4) := by omega
  have h3 : kf + 4 + r.val < kf + R + 5 := by have := r.isLt; omega
  simp [acmb, arT, h1, h2, h3]

@[simp] theorem acmb_a {α} (a : Fin (kf + 1) → α) (b : Fin 3 → α) (g : Fin (R + 1) → α)
    (ar : Fin 2 → α) (x : Fin 2) : acmb kf R a b g ar (aaT kf R x) = ar x := by
  have h1 : ¬ (kf + R + 5 + x.val < kf + 1) := by omega
  have h2 : ¬ (kf + R + 5 + x.val < kf + 4) := by omega
  have h3 : ¬ (kf + R + 5 + x.val < kf + R + 5) := by omega
  simp [acmb, aaT, h1, h2, h3]

theorem acmb_zip {α β γ : Type} (F : α → β → γ)
    (a : Fin (kf + 1) → α) (b : Fin 3 → α) (g : Fin (R + 1) → α) (ar : Fin 2 → α)
    (a' : Fin (kf + 1) → β) (b' : Fin 3 → β) (g' : Fin (R + 1) → β) (ar' : Fin 2 → β) :
    (fun i => F (acmb kf R a b g ar i) (acmb kf R a' b' g' ar' i)) =
    acmb kf R (fun i => F (a i) (a' i)) (fun j => F (b j) (b' j))
      (fun r => F (g r) (g' r)) (fun x => F (ar x) (ar' x)) := by
  funext i; unfold acmb
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem acmb_map {α β : Type} (F : α → β)
    (a : Fin (kf + 1) → α) (b : Fin 3 → α) (g : Fin (R + 1) → α) (ar : Fin 2 → α) :
    (fun i => F (acmb kf R a b g ar i)) =
    acmb kf R (fun i => F (a i)) (fun j => F (b j)) (fun r => F (g r)) (fun x => F (ar x)) := by
  funext i; unfold acmb
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

end Layout

/-- States of `ArrFull`: same as `FSt` except `rm` carries a 4-way phase `Fin 4`. -/
inductive AFSt (Q : Type) (L : Nat) where
  | scan
  | rwA
  | rwB
  | gen (q : Q)
  | rm (pc : Fin (L + 1)) (ph : Fin 4)

def finiteAFSt {Q : Type} (fq : Finite Q) (L : Nat) : Finite (AFSt Q L) where
  card := 3 + fq.card + 4 * (L + 1)
  toFin := fun s => match s with
    | .scan => ⟨0, by omega⟩
    | .rwA => ⟨1, by omega⟩
    | .rwB => ⟨2, by omega⟩
    | .gen q => ⟨3 + (fq.toFin q).val, by have := (fq.toFin q).isLt; omega⟩
    | .rm pc ph => ⟨3 + fq.card + 4 * pc.val + ph.val, by
        have := pc.isLt; have := ph.isLt; omega⟩
  toFin_inj := by
    intro a b h
    have hv := congrArg Fin.val h
    cases a <;> cases b <;> dsimp only at hv
    all_goals first
      | rfl
      | omega
      | (have := (fq.toFin ‹Q›).isLt; have := (‹Fin 4›).isLt; omega)
      | (congr 1; exact fq.toFin_inj _ _ (Fin.ext (by omega)))
      | (rename_i pc1 ph1 pc2 ph2
         have h1 := ph1.isLt; have h2 := ph2.isLt
         have e1 : pc1 = pc2 := Fin.ext (by omega)
         have e2 : ph1 = ph2 := Fin.ext (by omega)
         subst e1 e2; rfl)

abbrev AActs (kf R : Nat) := Fin (kf + R + 6 + 1) → Option Bool × Dir

/-- Single instruction step of `ArrFull`. -/
def arrStep {kf R : Nat} {Q : Type} (L : Nat) (q : Fin (L + 1)) (ph : Fin 4)
    (hM : Fin (kf + 1) → Option Bool) (hB : Fin 3 → Option Bool)
    (hG : Fin (R + 1) → Option Bool) (hA : Fin 2 → Option Bool) :
    ArrInstr R → Option (AFSt Q L × AActs kf R × Option OutSym)
  | .base (.inc r) =>
    some (.rm (clip L (q.val + 1)) 0,
      acmb kf R (stay hM) (stay hB) (setA hG r (some true, .R)) (stay hA), none)
  | .base (.decJZ r tgt) =>
    if ph.val = 1 then
      match hG r with
      | none => some (.rm (clip L tgt) 0, acmb kf R (stay hM) (stay hB) (stay hG) (stay hA), none)
      | some _ => some (.rm (clip L (q.val + 1)) 0,
          acmb kf R (stay hM) (stay hB) (setA hG r (none, .S)) (stay hA), none)
    else some (.rm q 1, acmb kf R (stay hM) (stay hB) (setA hG r (none, .L)) (stay hA), none)
  | .base (.emit s) =>
    some (.rm (clip L (q.val + 1)) 0, acmb kf R (stay hM) (stay hB) (stay hG) (stay hA), some s)
  | .base (.jmp tgt) =>
    some (.rm (clip L tgt) 0, acmb kf R (stay hM) (stay hB) (stay hG) (stay hA), none)
  | .base (.peekJ s tgt) =>
    if decodeHeads hB = s then
      some (.rm (clip L tgt) 0, acmb kf R (stay hM) (stay hB) (stay hG) (stay hA), none)
    else
      some (.rm (clip L (q.val + 1)) 0, acmb kf R (stay hM) (stay hB) (stay hG) (stay hA), none)
  | .base .adv =>
    match hB 0 with
    | none => some (.rm (clip L (q.val + 1)) 0, acmb kf R (stay hM) (stay hB) (stay hG) (stay hA), none)
    | some _ => some (.rm (clip L (q.val + 1)) 0, acmb kf R (stay hM) (moveAll hB .R) (stay hG) (stay hA), none)
  | .base .rewind =>
    if ph.val = 1 then
      match hB 0 with
      | none => some (.rm (clip L (q.val + 1)) 0, acmb kf R (stay hM) (moveAll hB .R) (stay hG) (stay hA), none)
      | some _ => some (.rm q 1, acmb kf R (stay hM) (moveAll hB .L) (stay hG) (stay hA), none)
    else some (.rm q 1, acmb kf R (stay hM) (moveAll hB .L) (stay hG) (stay hA), none)
  | .setBit arr r =>
    if ph.val = 0 then
      some (.rm q 1, acmb kf R (stay hM) (stay hB) (setA hG r (hG r, .L)) (stay hA), none)
    else if ph.val = 1 then
      match hG r with
      | some _ =>
        some (.rm q 1, acmb kf R (stay hM) (stay hB)
          (setA hG r (hG r, .L)) (setA hA arr (some ((hA arr).getD false), .R)), none)
      | none =>
        some (.rm q 2, acmb kf R (stay hM) (stay hB)
          (setA hG r (hG r, .R)) (setA hA arr (some true, .S)), none)
    else
      match hG r with
      | some _ =>
        some (.rm q 2, acmb kf R (stay hM) (stay hB)
          (setA hG r (hG r, .R)) (setA hA arr (hA arr, .L)), none)
      | none =>
        some (.rm (clip L (q.val + 1)) 0, acmb kf R (stay hM) (stay hB) (stay hG) (stay hA), none)
  | .testBitJ arr r tgt =>
    if ph.val = 0 then
      some (.rm q 1, acmb kf R (stay hM) (stay hB) (setA hG r (hG r, .L)) (stay hA), none)
    else if ph.val = 1 then
      match hG r with
      | some _ =>
        some (.rm q 1, acmb kf R (stay hM) (stay hB)
          (setA hG r (hG r, .L)) (setA hA arr (some ((hA arr).getD false), .R)), none)
      | none =>
        let nextPh : Fin 4 := if hA arr == some true then 3 else 2
        some (.rm q nextPh, acmb kf R (stay hM) (stay hB)
          (setA hG r (hG r, .R)) (stay hA), none)
    else
      match hG r with
      | some _ =>
        some (.rm q ph, acmb kf R (stay hM) (stay hB)
          (setA hG r (hG r, .R)) (setA hA arr (hA arr, .L)), none)
      | none =>
        let nextPc := if ph.val = 3 then tgt else q.val + 1
        some (.rm (clip L nextPc) 0, acmb kf R (stay hM) (stay hB) (stay hG) (stay hA), none)

/-- The composed multi-tape DTM with 2 bit-array tapes. -/
def ArrFull {kf R : Nat} (M : MultiTapeDTM kf) (code : List (ArrInstr R)) :
    MultiTapeDTM (kf + R + 6) where
  State := AFSt M.State code.length
  finiteState := finiteAFSt M.finiteState code.length
  start := .scan
  step := fun st hd =>
    let hM : Fin (kf + 1) → Option Bool := fun i => hd (amT kf R i)
    let hB : Fin 3 → Option Bool := fun j => hd (abT kf R j)
    let hG : Fin (R + 1) → Option Bool := fun r => hd (arT kf R r)
    let hA : Fin 2 → Option Bool := fun a => hd (aaT kf R a)
    match st with
    | .scan =>
      match hM 0 with
      | some true =>
        some (.scan, acmb kf R (act0 hM (some true, .R)) (stay hB) (act0 hG (some true, .R)) (stay hA), none)
      | _ => some (.rwA, acmb kf R (stay hM) (stay hB) (stay hG) (stay hA), none)
    | .rwA => some (.rwB, acmb kf R (act0 hM (hM 0, .L)) (stay hB) (stay hG) (stay hA), none)
    | .rwB =>
      match hM 0 with
      | none => some (.gen M.start, acmb kf R (act0 hM (hM 0, .R)) (stay hB) (stay hG) (stay hA), none)
      | some _ => some (.rwB, acmb kf R (act0 hM (hM 0, .L)) (stay hB) (stay hG) (stay hA), none)
    | .gen q =>
      match M.step q hM with
      | none => some (.rm (clip code.length 0) 0, acmb kf R (stay hM) (stay hB) (stay hG) (stay hA), none)
      | some (q', aM, o) => some (.gen q', acmb kf R aM (bufAct hB o) (stay hG) (stay hA), none)
    | .rm pc ph =>
      if h : pc.val < code.length then arrStep code.length pc ph hM hB hG hA (code[pc.val]'h) else none

section Sim
variable {kf R : Nat} {M : MultiTapeDTM kf} {code : List (ArrInstr R)}
variable {MT : Fin (kf + 1) → Tape} {w : List OutSym}

/-- Representation of 2 bit-array tapes at head position `0`. -/
def arrRep (bs : Fin 2 → List Bool) (A : Arrs) : Prop :=
  ∀ a i, arrVal [] (bs a) i = A a i

def arrTapes (bs : Fin 2 → List Bool) : Fin 2 → Tape :=
  fun a => arrTapeAt [] (bs a)

def upd2 {α : Type} (f : Fin 2 → α) (a : Fin 2) (v : α) : Fin 2 → α :=
  fun x => if x = a then v else f x

def cfgA (ρ : Regs R) (p pc : Nat) (AT : Fin 2 → Tape) (ph : Fin 4 := 0) :
    Config (ArrFull M code) :=
  ⟨.rm (clip code.length pc) ph, acmb kf R MT (bufTapes w p) (regTapes ρ) AT⟩

theorem arrFull_step
    {st st' : AFSt M.State code.length}
    {T : Fin (kf + 1) → Tape} {B : Fin 3 → Tape} {G : Fin (R + 1) → Tape} {AT : Fin 2 → Tape}
    {aM : Fin (kf + 1) → Option Bool × Dir} {aB : Fin 3 → Option Bool × Dir}
    {aG : Fin (R + 1) → Option Bool × Dir} {aA : Fin 2 → Option Bool × Dir} {o : Option OutSym}
    (hs : (ArrFull M code).step st (fun i => (acmb kf R T B G AT i).head) =
            some (st', acmb kf R aM aB aG aA, o)) :
    TMReach (ArrFull M code)
      ⟨st, acmb kf R T B G AT⟩
      ⟨st', acmb kf R (fun i => applyAction (aM i) (T i))
                      (fun j => applyAction (aB j) (B j))
                      (fun r => applyAction (aG r) (G r))
                      (fun x => applyAction (aA x) (AT x))⟩
      1 (optCons o []) := by
  have hz := acmb_zip kf R applyAction aM aB aG aA T B G AT
  have h1 : TMReach (ArrFull M code) ⟨st, acmb kf R T B G AT⟩
      ⟨st', fun i => applyAction (acmb kf R aM aB aG aA i) (acmb kf R T B G AT i)⟩ 1 (optCons o []) :=
    .step hs (.refl _)
  simpa only [hz] using h1

theorem arr_pc_lt_of_get {pc : Nat} {i : ArrInstr R} (hi : code[pc]? = some i) : pc < code.length := by
  cases Nat.lt_or_ge pc code.length with
  | inl h => exact h
  | inr h => rw [List.getElem?_eq_none h] at hi; cases hi

theorem arrFull_step_rm {pc : Nat} {i : ArrInstr R} (hi : code[pc]? = some i) (ph : Fin 4)
    {B : Fin 3 → Tape} {G : Fin (R + 1) → Tape} {AT : Fin 2 → Tape}
    {st' : AFSt M.State code.length} {aM aB aG aA o}
    (hs : arrStep code.length (clip code.length pc) ph
            (fun j => (MT j).head) (fun j => (B j).head) (fun r => (G r).head) (fun a => (AT a).head) i =
          some (st', acmb kf R aM aB aG aA, o)) :
    TMReach (ArrFull M code)
      ⟨.rm (clip code.length pc) ph, acmb kf R MT B G AT⟩
      ⟨st', acmb kf R (fun j => applyAction (aM j) (MT j))
                      (fun j => applyAction (aB j) (B j))
                      (fun r => applyAction (aG r) (G r))
                      (fun a => applyAction (aA a) (AT a))⟩
      1 (optCons o []) := by
  have hlt : pc < code.length := arr_pc_lt_of_get hi
  have hc : (clip code.length pc).val = pc := clip_lt hlt
  have hget : code[(clip code.length pc).val]'(by omega) = i := by
    have : code[pc]'hlt = i := by simpa [List.getElem?_eq_getElem hlt] using hi
    simpa [hc] using this
  apply arrFull_step
  simp only [ArrFull, acmb_m, acmb_b, acmb_r, acmb_a, show (clip code.length pc).val < code.length by omega,
    ↓reduceDIte, hget]
  exact hs

/-- Seek loop (phase 1): walks `rT r` left and `aT arr` right `a + 1` times, reaching `seekBlank (a + b + 1)`. -/
theorem arr_seek_loop {pc : Nat} {arr : Fin 2} {r : Fin (R + 1)} {inst : ArrInstr R}
    (hinst : inst = .setBit arr r ∨ ∃ tgt, inst = .testBitJ arr r tgt)
    (hi : code[pc]? = some inst)
    {ρ : Regs R} {p : Nat} {AT : Fin 2 → Tape} :
    ∀ (a b : Nat) (l rlist : List Bool),
      ∃ (l' rlist' : List Bool),
        l'.length = l.length + a + 1 ∧
        (∀ i, arrVal l' rlist' i = arrVal l rlist i) ∧
        TMReach (ArrFull M code)
          ⟨.rm (clip code.length pc) 1,
            acmb kf R MT (bufTapes w p) (fun x => if x = r then seekReg a (b + 1) else regTape (ρ x))
              (upd2 AT arr (arrTapeAt l rlist))⟩
          ⟨.rm (clip code.length pc) 1,
            acmb kf R MT (bufTapes w p) (fun x => if x = r then seekBlank (a + b + 1) else regTape (ρ x))
              (upd2 AT arr (arrTapeAt l' rlist'))⟩
          (a + 1) [] := by
  intro a
  induction a with
  | zero =>
    intro b l rlist
    refine ⟨(arrStepR l rlist).1, (arrStepR l rlist).2,
      by cases rlist <;> simp [arrStepR],
      arrVal_stepR l rlist, ?_⟩
    have hstep : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 1
        (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
        (fun x => (if x = r then seekReg 0 (b + 1) else regTape (ρ x)).head)
        (fun x => (upd2 AT arr (arrTapeAt l rlist) x).head) inst =
      some (.rm (clip code.length pc) 1,
        acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head))
          (setA (fun x => (if x = r then seekReg 0 (b + 1) else regTape (ρ x)).head) r ((seekReg 0 (b + 1)).head, .L))
          (setA (fun x => (upd2 AT arr (arrTapeAt l rlist) x).head) arr (some ((arrTapeAt l rlist).head.getD false), .R)), none) := by
      rcases hinst with rfl | ⟨tgt, rfl⟩ <;> simp [arrStep, seekReg, upd2]
    have h1 := arrFull_step_rm hi 1 hstep
    have hG : (fun x => applyAction (setA (fun x => (if x = r then seekReg 0 (b + 1) else regTape (ρ x)).head)
        r ((seekReg 0 (b + 1)).head, .L) x) (if x = r then seekReg 0 (b + 1) else regTape (ρ x))) =
        (fun x => if x = r then seekBlank (0 + b + 1) else regTape (ρ x)) := by
      funext x
      by_cases hx : x = r
      · subst hx; simp [setA, seekReg_moveL_zero]
      · simp [setA, hx, applyAction_stay]
    have hA : (fun x => applyAction (setA (fun x => (upd2 AT arr (arrTapeAt l rlist) x).head)
        arr (some ((arrTapeAt l rlist).head.getD false), .R) x) (upd2 AT arr (arrTapeAt l rlist) x)) =
        upd2 AT arr (arrTapeAt (arrStepR l rlist).1 (arrStepR l rlist).2) := by
      funext x
      by_cases hx : x = arr
      · subst hx; simp [setA, upd2, applyAction_arrStepR]
      · simp [setA, upd2, hx, applyAction_stay]
    simpa only [stay_apply, hG, hA, optCons] using h1
  | succ a ih =>
    intro b l rlist
    have hstep : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 1
        (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
        (fun x => (if x = r then seekReg (a + 1) (b + 1) else regTape (ρ x)).head)
        (fun x => (upd2 AT arr (arrTapeAt l rlist) x).head) inst =
      some (.rm (clip code.length pc) 1,
        acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head))
          (setA (fun x => (if x = r then seekReg (a + 1) (b + 1) else regTape (ρ x)).head) r ((seekReg (a + 1) (b + 1)).head, .L))
          (setA (fun x => (upd2 AT arr (arrTapeAt l rlist) x).head) arr (some ((arrTapeAt l rlist).head.getD false), .R)), none) := by
      rcases hinst with rfl | ⟨tgt, rfl⟩ <;> simp [arrStep, seekReg, upd2]
    have h1 := arrFull_step_rm hi 1 hstep
    have hG : (fun x => applyAction (setA (fun x => (if x = r then seekReg (a + 1) (b + 1) else regTape (ρ x)).head)
        r ((seekReg (a + 1) (b + 1)).head, .L) x) (if x = r then seekReg (a + 1) (b + 1) else regTape (ρ x))) =
        (fun x => if x = r then seekReg a (b + 1 + 1) else regTape (ρ x)) := by
      funext x
      by_cases hx : x = r
      · subst hx; simp [setA, seekReg_moveL_succ]
      · simp [setA, hx, applyAction_stay]
    have hA : (fun x => applyAction (setA (fun x => (upd2 AT arr (arrTapeAt l rlist) x).head)
        arr (some ((arrTapeAt l rlist).head.getD false), .R) x) (upd2 AT arr (arrTapeAt l rlist) x)) =
        upd2 AT arr (arrTapeAt (arrStepR l rlist).1 (arrStepR l rlist).2) := by
      funext x
      by_cases hx : x = arr
      · subst hx; simp [setA, upd2, applyAction_arrStepR]
      · simp [setA, upd2, hx, applyAction_stay]
    simp only [stay_apply, hG, hA, optCons] at h1
    obtain ⟨l', rlist', hlen', hval', hrest⟩ := ih (b + 1) (arrStepR l rlist).1 (arrStepR l rlist).2
    refine ⟨l', rlist', ?_, fun i => by rw [hval' i, arrVal_stepR], ?_⟩
    · have hlen1 : (arrStepR l rlist).1.length = l.length + 1 := by cases rlist <;> simp [arrStepR]
      omega
    · have heq1 : a + (b + 1) + 1 = a + 1 + b + 1 := by omega
      rw [heq1] at hrest
      exact (h1.trans hrest).cast (by omega) (by simp)

/-- Rewind loop (phase 2 or 3): walks `rT r` right and `aT arr` left `b` times back to position `0`. -/
theorem arr_rewind_loop {pc : Nat} {arr : Fin 2} {r : Fin (R + 1)} {inst : ArrInstr R}
    {ph : Fin 4} (hph : ph.val = 2 ∨ ph.val = 3)
    (hinst : (inst = .setBit arr r ∧ ph.val = 2) ∨ ∃ tgt, inst = .testBitJ arr r tgt)
    (hi : code[pc]? = some inst)
    {ρ : Regs R} {p : Nat} {AT : Fin 2 → Tape} :
    ∀ (b a : Nat) (l rlist : List Bool),
      l.length = b →
      ∃ rlist' : List Bool,
        (∀ i, arrVal [] rlist' i = arrVal l rlist i) ∧
        TMReach (ArrFull M code)
          ⟨.rm (clip code.length pc) ph,
            acmb kf R MT (bufTapes w p) (fun x => if x = r then seekReg a b else regTape (ρ x))
              (upd2 AT arr (arrTapeAt l rlist))⟩
          ⟨.rm (clip code.length pc) ph,
            acmb kf R MT (bufTapes w p) (fun x => if x = r then seekReg (a + b) 0 else regTape (ρ x))
              (upd2 AT arr (arrTapeAt [] rlist'))⟩
          b [] := by
  intro b
  induction b with
  | zero =>
    intro a l rlist hl
    cases l with
    | nil => exact ⟨rlist, fun _ => rfl, .refl _⟩
    | cons _ _ => simp at hl
  | succ b ih =>
    intro a l rlist hl
    cases l with
    | nil => simp at hl
    | cons hd tl =>
      have htl : tl.length = b := by simpa using hl
      have hstep : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) ph
          (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
          (fun x => (if x = r then seekReg a (b + 1) else regTape (ρ x)).head)
          (fun x => (upd2 AT arr (arrTapeAt (hd :: tl) rlist) x).head) inst =
        some (.rm (clip code.length pc) ph,
          acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head))
            (setA (fun x => (if x = r then seekReg a (b + 1) else regTape (ρ x)).head) r ((seekReg a (b + 1)).head, .R))
            (setA (fun x => (upd2 AT arr (arrTapeAt (hd :: tl) rlist) x).head) arr ((arrTapeAt (hd :: tl) rlist).head, .L)), none) := by
        have hne0 : ph.val ≠ 0 := by omega
        have hne1 : ph.val ≠ 1 := by omega
        rcases hinst with ⟨rfl, hph2⟩ | ⟨tgt, rfl⟩
        · have hphEq : ph = 2 := Fin.ext hph2
          subst hphEq
          simp [arrStep, seekReg, upd2]
        · simp [arrStep, hne0, hne1, seekReg, upd2]
      have h1 := arrFull_step_rm hi ph hstep
      have hG : (fun x => applyAction (setA (fun x => (if x = r then seekReg a (b + 1) else regTape (ρ x)).head)
          r ((seekReg a (b + 1)).head, .R) x) (if x = r then seekReg a (b + 1) else regTape (ρ x))) =
          (fun x => if x = r then seekReg (a + 1) b else regTape (ρ x)) := by
        funext x
        by_cases hx : x = r
        · subst hx; simp [setA, seekReg_moveR_succ]
        · simp [setA, hx, applyAction_stay]
      have hA : (fun x => applyAction (setA (fun x => (upd2 AT arr (arrTapeAt (hd :: tl) rlist) x).head)
          arr ((arrTapeAt (hd :: tl) rlist).head, .L) x) (upd2 AT arr (arrTapeAt (hd :: tl) rlist) x)) =
          upd2 AT arr (arrTapeAt tl (hd :: rlist)) := by
        funext x
        by_cases hx : x = arr
        · subst hx; simp [setA, upd2, applyAction_arrStepL]
        · simp [setA, upd2, hx, applyAction_stay]
      simp only [stay_apply, hG, hA, optCons] at h1
      obtain ⟨rlist', hval', hrest⟩ := ih (a + 1) tl (hd :: rlist) htl
      refine ⟨rlist', fun i => by
        rw [hval' i]
        unfold arrVal
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append], ?_⟩
      have heq : a + 1 + b = a + (b + 1) := by omega
      rw [heq] at hrest
      exact (h1.trans hrest).cast (by omega) (by simp)

/-- Simulation of `setBit arr r` in `2 * ρ r + 3` TM steps. -/
theorem sim_setBit {pc : Nat} {ρ : Regs R} {p : Nat} {A : Arrs} {bs : Fin 2 → List Bool}
    {arr : Fin 2} {r : Fin (R + 1)}
    (hrep : arrRep bs A) (hi : code[pc]? = some (.setBit arr r)) :
    ∃ bs' : Fin 2 → List Bool,
      arrRep bs' (setArr A arr (ρ r)) ∧
      TMReach (ArrFull M code)
        (cfgA (MT := MT) (w := w) ρ p pc (arrTapes bs))
        (cfgA (MT := MT) (w := w) ρ p (pc + 1) (arrTapes bs'))
        (2 * ρ r + 3) [] := by
  have hAtEq : arrTapes bs = upd2 (arrTapes bs) arr (arrTapeAt [] (bs arr)) := by
    funext x; by_cases hx : x = arr <;> simp [upd2, arrTapes, hx]
  have hG0 : regTapes ρ = (fun x => if x = r then seekReg (ρ r) 0 else regTape (ρ x)) := by
    funext x; by_cases hx : x = r <;> simp [regTapes, seekReg_zero_right, hx]
  -- Phase 0 step: move rT r left
  have hstep0 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 0
      (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
      (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.setBit arr r) =
    some (.rm (clip code.length pc) 1,
      acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head)) (setA (fun x => (regTapes ρ x).head) r ((regTape (ρ r)).head, .L)) (stay (fun x => (arrTapes bs x).head)), none) := by
    simp [arrStep, regTapes]
  have hr0 := arrFull_step_rm hi 0 hstep0
  cases hv : ρ r with
  | zero =>
    have hG1 : (fun x => applyAction (setA (fun x => (regTapes ρ x).head) r ((regTape 0).head, .L) x)
        (regTapes ρ x)) = (fun x => if x = r then seekBlank 0 else regTape (ρ x)) := by
      funext x
      by_cases hx : x = r
      · subst hx; simp [setA, regTapes, hv, regTape, seekBlank, applyAction, Tape.move, Tape.pushBlankTrim]
      · simp [setA, hx, applyAction_stay, regTapes]
    rw [hv] at hr0
    simp only [stay_apply, hG1, optCons] at hr0
    -- Phase 1 exit (hG r = none): write true on aT arr, move rT r right
    have hstep1 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 1
        (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
        (fun x => (if x = r then seekBlank 0 else regTape (ρ x)).head)
        (fun x => (arrTapes bs x).head) (.setBit arr r) =
      some (.rm (clip code.length pc) 2,
        acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head)) (setA (fun x => (if x = r then seekBlank 0 else regTape (ρ x)).head) r ((seekBlank 0).head, .R))
          (setA (fun x => (arrTapes bs x).head) arr (some true, .S)), none) := by
      simp [arrStep, seekBlank]
    have hr1 := arrFull_step_rm hi 1 hstep1
    have hG2 : (fun x => applyAction (setA (fun x => (if x = r then seekBlank 0 else regTape (ρ x)).head)
        r ((seekBlank 0).head, .R) x) (if x = r then seekBlank 0 else regTape (ρ x))) = regTapes ρ := by
      funext x
      by_cases hx : x = r
      · subst hx; simp [setA, seekBlank_moveR, seekReg_zero_right, regTapes, hv]
      · simp [setA, hx, applyAction_stay, regTapes]
    let bs' : Fin 2 → List Bool := upd2 bs arr (arrWriteTrue (bs arr))
    have hA2 : (fun x => applyAction (setA (fun x => (arrTapes bs x).head) arr (some true, .S) x)
        (arrTapes bs x)) = arrTapes bs' := by
      funext x
      by_cases hx : x = arr
      · subst hx; simp [setA, arrTapes, bs', upd2, applyAction_arrWriteTrue]
      · simp [setA, arrTapes, bs', upd2, hx, applyAction_stay]
    simp only [stay_apply, hG2, hA2, optCons] at hr1
    -- Phase 2 exit (hG r = none): advance pc
    have hstep2 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 2
        (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
        (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs' x).head) (.setBit arr r) =
      some (.rm (clip code.length (pc + 1)) 0,
        acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head)) (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (arrTapes bs' x).head)), none) := by
      have hlt : pc < code.length := arr_pc_lt_of_get hi
      simp [arrStep, regTapes, regTape, clip_lt hlt]
    have hr2 := arrFull_step_rm hi 2 hstep2
    simp only [stay_apply, optCons] at hr2
    refine ⟨bs', ?_, ?_⟩
    · intro a i
      by_cases ha : a = arr
      · subst ha
        simp only [bs', upd2, ↓reduceIte, arrVal_writeTrue, List.length_nil, setArr, true_and]
        rw [hrep a i]
      · simp only [bs', upd2, ha, ↓reduceIte, setArr, false_and]
        exact hrep a i
    · exact ((hr0.trans hr1).trans hr2).cast (by omega) (by simp)
  | succ v =>
    have hG1 : (fun x => applyAction (setA (fun x => (regTapes ρ x).head) r ((regTape (v + 1)).head, .L) x)
        (regTapes ρ x)) = (fun x => if x = r then seekReg v 1 else regTape (ρ x)) := by
      funext x
      by_cases hx : x = r
      · subst hx
        have := seekReg_moveL_succ v 0
        simpa [setA, regTapes, hv, seekReg_zero_right] using this
      · simp [setA, hx, applyAction_stay, regTapes]
    rw [hv] at hr0
    simp only [stay_apply, hG1, optCons] at hr0
    -- keep hr0 with arrTapes bs; rewrite hAtEq on hseek's LHS below
    obtain ⟨l', rlist', hlen', hval', hseek⟩ :=
      arr_seek_loop (M := M) (MT := MT) (w := w) (ρ := ρ) (p := p) (AT := arrTapes bs) (Or.inl rfl) hi v 0 [] (bs arr)
    simp only [List.length_nil, Nat.zero_add, Nat.add_zero] at hlen' hseek
    -- Phase 1 exit (hG r = none): write true on aT arr, move rT r right
    have hstep1 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 1
        (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
        (fun x => (if x = r then seekBlank (v + 1) else regTape (ρ x)).head)
        (fun x => (upd2 (arrTapes bs) arr (arrTapeAt l' rlist') x).head) (.setBit arr r) =
      some (.rm (clip code.length pc) 2,
        acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head)) (setA (fun x => (if x = r then seekBlank (v + 1) else regTape (ρ x)).head) r ((seekBlank (v + 1)).head, .R))
          (setA (fun x => (upd2 (arrTapes bs) arr (arrTapeAt l' rlist') x).head) arr (some true, .S)), none) := by
      simp [arrStep, seekBlank]
    have hr1 := arrFull_step_rm hi 1 hstep1
    have hG2 : (fun x => applyAction (setA (fun x => (if x = r then seekBlank (v + 1) else regTape (ρ x)).head)
        r ((seekBlank (v + 1)).head, .R) x) (if x = r then seekBlank (v + 1) else regTape (ρ x))) =
        (fun x => if x = r then seekReg 0 (v + 1) else regTape (ρ x)) := by
      funext x
      by_cases hx : x = r
      · subst hx; simp [setA, seekBlank_moveR]
      · simp [setA, hx, applyAction_stay]
    have hA2 : (fun x => applyAction (setA (fun x => (upd2 (arrTapes bs) arr (arrTapeAt l' rlist') x).head)
        arr (some true, .S) x) (upd2 (arrTapes bs) arr (arrTapeAt l' rlist') x)) =
        upd2 (arrTapes bs) arr (arrTapeAt l' (arrWriteTrue rlist')) := by
      funext x
      by_cases hx : x = arr
      · subst hx; simp [setA, upd2, applyAction_arrWriteTrue]
      · simp [setA, upd2, hx, applyAction_stay]
    simp only [stay_apply, hG2, hA2, optCons] at hr1
    -- Phase 2 rewind loop
    obtain ⟨rlist'', hval'', hrew⟩ :=
      arr_rewind_loop (M := M) (MT := MT) (w := w) (ρ := ρ) (p := p) (AT := arrTapes bs) (ph := 2) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩)
        hi (v + 1) 0 l' (arrWriteTrue rlist') hlen'
    let bs' : Fin 2 → List Bool := upd2 bs arr rlist''
    have hG3 : (fun x => if x = r then seekReg (0 + (v + 1)) 0 else regTape (ρ x)) = regTapes ρ := by
      funext x
      by_cases hx : x = r
      · subst hx; simp [seekReg_zero_right, regTapes, hv]
      · simp [hx, regTapes]
    have hA3 : upd2 (arrTapes bs) arr (arrTapeAt [] rlist'') = arrTapes bs' := by
      funext x
      by_cases hx : x = arr <;> simp [upd2, arrTapes, bs', hx]
    rw [hG3, hA3] at hrew
    -- Phase 2 exit (hG r = none): advance pc
    have hstep2 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 2
        (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
        (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs' x).head) (.setBit arr r) =
      some (.rm (clip code.length (pc + 1)) 0,
        acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head)) (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (arrTapes bs' x).head)), none) := by
      have hlt : pc < code.length := arr_pc_lt_of_get hi
      simp [arrStep, regTapes, regTape, clip_lt hlt]
    have hr2 := arrFull_step_rm hi 2 hstep2
    simp only [stay_apply, optCons] at hr2
    refine ⟨bs', ?_, ?_⟩
    · intro a i
      by_cases ha : a = arr
      · subst ha
        simp only [bs', upd2, ↓reduceIte, setArr, true_and]
        rw [hval'' i, arrVal_writeTrue, hlen', hval' i, hrep a i]
      · simp only [bs', upd2, ha, ↓reduceIte, setArr, false_and]
        exact hrep a i
    · rw [← hAtEq] at hseek
      exact ((((hr0.trans hseek).trans hr1).trans hrew).trans hr2).cast (by omega) (by simp)

/-- Simulation of `testBitJ arr r tgt` in `2 * ρ r + 3` TM steps. -/
theorem sim_testBitJ {pc : Nat} {ρ : Regs R} {p : Nat} {A : Arrs} {bs : Fin 2 → List Bool}
    {arr : Fin 2} {r : Fin (R + 1)} {tgt : Nat}
    (hrep : arrRep bs A) (hi : code[pc]? = some (.testBitJ arr r tgt)) :
    ∃ bs' : Fin 2 → List Bool,
      arrRep bs' A ∧
      TMReach (ArrFull M code)
        (cfgA (MT := MT) (w := w) ρ p pc (arrTapes bs))
        (cfgA (MT := MT) (w := w) ρ p (if A arr (ρ r) then tgt else pc + 1) (arrTapes bs'))
        (2 * ρ r + 3) [] := by
  have hAtEq : arrTapes bs = upd2 (arrTapes bs) arr (arrTapeAt [] (bs arr)) := by
    funext x; by_cases hx : x = arr <;> simp [upd2, arrTapes, hx]
  have hstep0 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 0
      (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
      (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.testBitJ arr r tgt) =
    some (.rm (clip code.length pc) 1,
      acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head)) (setA (fun x => (regTapes ρ x).head) r ((regTape (ρ r)).head, .L)) (stay (fun x => (arrTapes bs x).head)), none) := by
    simp [arrStep, regTapes]
  have hr0 := arrFull_step_rm hi 0 hstep0
  cases hv : ρ r with
  | zero =>
    have hG1 : (fun x => applyAction (setA (fun x => (regTapes ρ x).head) r ((regTape 0).head, .L) x)
        (regTapes ρ x)) = (fun x => if x = r then seekBlank 0 else regTape (ρ x)) := by
      funext x
      by_cases hx : x = r
      · subst hx; simp [setA, regTapes, hv, regTape, seekBlank, applyAction, Tape.move, Tape.pushBlankTrim]
      · simp [setA, hx, applyAction_stay, regTapes]
    rw [hv] at hr0
    simp only [stay_apply, hG1, optCons] at hr0
    have hbit : ((arrTapeAt [] (bs arr)).head == some true) = A arr 0 := by
      have h1 := arrVal_at_pos [] (bs arr)
      simp only [List.length_nil] at h1
      rw [hrep arr 0] at h1
      rw [arrTapeAt_head]
      cases hhd : (bs arr).head? with
      | none =>
        rw [hhd] at h1
        exact h1.symm
      | some b =>
        rw [hhd] at h1
        cases b <;> exact h1.symm
    let nextPh : Fin 4 := if A arr 0 then 3 else 2
    have hstep1 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 1
        (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
        (fun x => (if x = r then seekBlank 0 else regTape (ρ x)).head)
        (fun x => (arrTapes bs x).head) (.testBitJ arr r tgt) =
      some (.rm (clip code.length pc) nextPh,
        acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head)) (setA (fun x => (if x = r then seekBlank 0 else regTape (ρ x)).head) r ((seekBlank 0).head, .R)) (stay (fun x => (arrTapes bs x).head)), none) := by
      simp [arrStep, seekBlank, arrTapes, hbit, nextPh]
    have hr1 := arrFull_step_rm hi 1 hstep1
    have hG2 : (fun x => applyAction (setA (fun x => (if x = r then seekBlank 0 else regTape (ρ x)).head)
        r ((seekBlank 0).head, .R) x) (if x = r then seekBlank 0 else regTape (ρ x))) = regTapes ρ := by
      funext x
      by_cases hx : x = r
      · subst hx; simp [setA, seekBlank_moveR, seekReg_zero_right, regTapes, hv]
      · simp [setA, hx, applyAction_stay, regTapes]
    simp only [stay_apply, hG2, optCons] at hr1
    have hstep2 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) nextPh
        (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
        (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.testBitJ arr r tgt) =
      some (.rm (clip code.length (if A arr 0 then tgt else pc + 1)) 0,
        acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head)) (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (arrTapes bs x).head)), none) := by
      have hlt : pc < code.length := arr_pc_lt_of_get hi
      cases ha : A arr 0 with
      | false =>
        have hp : nextPh = 2 := by simp [nextPh, ha]
        rw [hp]; simp [arrStep, regTapes, regTape, clip_lt hlt]
      | true =>
        have hp : nextPh = 3 := by simp [nextPh, ha]
        rw [hp]; simp [arrStep, regTapes, regTape]; rfl
    have hr2 := arrFull_step_rm hi nextPh hstep2
    simp only [stay_apply, optCons] at hr2
    exact ⟨bs, hrep, ((hr0.trans hr1).trans hr2).cast (by omega) (by simp)⟩
  | succ v =>
    have hG1 : (fun x => applyAction (setA (fun x => (regTapes ρ x).head) r ((regTape (v + 1)).head, .L) x)
        (regTapes ρ x)) = (fun x => if x = r then seekReg v 1 else regTape (ρ x)) := by
      funext x
      by_cases hx : x = r
      · subst hx
        have := seekReg_moveL_succ v 0
        simpa [setA, regTapes, hv, seekReg_zero_right] using this
      · simp [setA, hx, applyAction_stay, regTapes]
    rw [hv] at hr0
    simp only [stay_apply, hG1, optCons] at hr0
    -- keep hr0 with arrTapes bs; rewrite hAtEq on hseek's LHS below
    obtain ⟨l', rlist', hlen', hval', hseek⟩ :=
      arr_seek_loop (M := M) (MT := MT) (w := w) (ρ := ρ) (p := p) (AT := arrTapes bs) (Or.inr ⟨tgt, rfl⟩) hi v 0 [] (bs arr)
    simp only [List.length_nil, Nat.zero_add, Nat.add_zero] at hlen' hseek
    have hbit : ((arrTapeAt l' rlist').head == some true) = A arr (v + 1) := by
      have h1 := arrVal_at_pos l' rlist'
      rw [hlen'] at h1
      have h2 := hval' (v + 1)
      have h3 := hrep arr (v + 1)
      rw [h2, h3] at h1
      rw [arrTapeAt_head]
      cases hhd : rlist'.head? with
      | none =>
        rw [hhd] at h1
        exact h1.symm
      | some b =>
        rw [hhd] at h1
        cases b <;> exact h1.symm
    let nextPh : Fin 4 := if A arr (v + 1) then 3 else 2
    have hph : nextPh.val = 2 ∨ nextPh.val = 3 := by cases h : A arr (v + 1) <;> simp [nextPh, h] <;> decide
    have hstep1 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 1
        (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
        (fun x => (if x = r then seekBlank (v + 1) else regTape (ρ x)).head)
        (fun x => (upd2 (arrTapes bs) arr (arrTapeAt l' rlist') x).head) (.testBitJ arr r tgt) =
      some (.rm (clip code.length pc) nextPh,
        acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head)) (setA (fun x => (if x = r then seekBlank (v + 1) else regTape (ρ x)).head) r ((seekBlank (v + 1)).head, .R)) (stay (fun x => (upd2 (arrTapes bs) arr (arrTapeAt l' rlist') x).head)), none) := by
      simp [arrStep, seekBlank, upd2, hbit, nextPh]
    have hr1 := arrFull_step_rm hi 1 hstep1
    have hG2 : (fun x => applyAction (setA (fun x => (if x = r then seekBlank (v + 1) else regTape (ρ x)).head)
        r ((seekBlank (v + 1)).head, .R) x) (if x = r then seekBlank (v + 1) else regTape (ρ x))) =
        (fun x => if x = r then seekReg 0 (v + 1) else regTape (ρ x)) := by
      funext x
      by_cases hx : x = r
      · subst hx; simp [setA, seekBlank_moveR]
      · simp [setA, hx, applyAction_stay]
    simp only [stay_apply, hG2, optCons] at hr1
    obtain ⟨rlist'', hval'', hrew⟩ :=
      arr_rewind_loop (M := M) (MT := MT) (w := w) (ρ := ρ) (p := p) (AT := arrTapes bs) (ph := nextPh) hph (Or.inr ⟨tgt, rfl⟩)
        hi (v + 1) 0 l' rlist' hlen'
    let bs' : Fin 2 → List Bool := upd2 bs arr rlist''
    have hG3 : (fun x => if x = r then seekReg (0 + (v + 1)) 0 else regTape (ρ x)) = regTapes ρ := by
      funext x
      by_cases hx : x = r
      · subst hx; simp [seekReg_zero_right, regTapes, hv]
      · simp [hx, regTapes]
    have hA3 : upd2 (arrTapes bs) arr (arrTapeAt [] rlist'') = arrTapes bs' := by
      funext x
      by_cases hx : x = arr <;> simp [upd2, arrTapes, bs', hx]
    rw [hG3, hA3] at hrew
    have hstep2 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) nextPh
        (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
        (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs' x).head) (.testBitJ arr r tgt) =
      some (.rm (clip code.length (if A arr (v + 1) then tgt else pc + 1)) 0,
        acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head)) (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (arrTapes bs' x).head)), none) := by
      have hlt : pc < code.length := arr_pc_lt_of_get hi
      cases ha : A arr (v + 1) with
      | false =>
        have hp : nextPh = 2 := by simp [nextPh, ha]
        rw [hp]; simp [arrStep, regTapes, regTape, clip_lt hlt]
      | true =>
        have hp : nextPh = 3 := by simp [nextPh, ha]
        rw [hp]; simp [arrStep, regTapes, regTape]; rfl
    have hr2 := arrFull_step_rm hi nextPh hstep2
    simp only [stay_apply, optCons] at hr2
    refine ⟨bs', ?_, ?_⟩
    · intro a i
      by_cases ha : a = arr
      · subst ha; simp only [bs', upd2, ↓reduceIte]; rw [hval'' i, hval' i, hrep a i]
      · simp only [bs', upd2, ha, ↓reduceIte]; exact hrep a i
    · rw [← hAtEq] at hseek
      exact ((((hr0.trans hseek).trans hr1).trans hrew).trans hr2).cast (by omega) (by simp)


/-- Rewind loop for `.base .rewind`. -/
theorem arr_rw_loop {ρ pc AT} (hi : code[pc]? = some (.base .rewind)) :
    ∀ q, q < w.length →
      TMReach (ArrFull M code)
        (cfgA (MT := MT) (w := w) ρ q pc AT 1)
        ⟨.rm (clip code.length pc) 1, acmb kf R MT (blankBuf w) (regTapes ρ) AT⟩ (q + 1) [] := by
  intro q
  induction q with
  | zero =>
    intro h
    have hstep : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 1
        (fun j => (MT j).head) (fun j => (bufTapes w 0 j).head)
        (fun x => (regTapes ρ x).head) (fun x => (AT x).head) (.base .rewind) =
      some (.rm (clip code.length pc) 1,
        acmb kf R (stay (fun j => (MT j).head)) (moveAll (fun j => (bufTapes w 0 j).head) .L)
          (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (AT x).head)), none) := by
      simp [arrStep, bufTapes_head0_lt w h]
    have h1 := arrFull_step_rm hi 1 hstep
    have hB : (fun j => applyAction (moveAll (fun j => (bufTapes w 0 j).head) .L j) (bufTapes w 0 j)) =
        blankBuf w := funext (bufTapes_L0 w)
    simpa only [cfgA, stay_apply, hB, optCons] using h1
  | succ q ih =>
    intro h
    have hstep : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 1
        (fun j => (MT j).head) (fun j => (bufTapes w (q + 1) j).head)
        (fun x => (regTapes ρ x).head) (fun x => (AT x).head) (.base .rewind) =
      some (.rm (clip code.length pc) 1,
        acmb kf R (stay (fun j => (MT j).head)) (moveAll (fun j => (bufTapes w (q + 1) j).head) .L)
          (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (AT x).head)), none) := by
      simp [arrStep, bufTapes_head0_lt w h]
    have h1 := arrFull_step_rm hi 1 hstep
    have hB : (fun j => applyAction (moveAll (fun j => (bufTapes w (q + 1) j).head) .L j) (bufTapes w (q + 1) j)) =
        bufTapes w q := funext (bufTapes_L w (by omega))
    simp only [stay_apply, hB, optCons] at h1
    exact (h1.trans (ih (by omega))).cast (by omega) rfl

theorem sim_base_step {pc ρ p pc' ρ' p' c o} {i : Instr R} {bs : Fin 2 → List Bool}
    (hp : p ≤ w.length) (hi : code[pc]? = some (.base i))
    (hs : Step w (code.map (fun x => match x with | .base j => j | _ => .jmp 0))
            pc ρ p pc' ρ' p' c o) :
    TMReach (ArrFull M code)
      (cfgA (MT := MT) (w := w) ρ p pc (arrTapes bs))
      (cfgA (MT := MT) (w := w) ρ' p' pc' (arrTapes bs)) c (optCons o []) := by
  have hlt : pc < code.length := arr_pc_lt_of_get hi
  have hget : (code.map (fun x => match x with | .base j => j | _ => .jmp 0))[pc]? = some i := by
    simp [List.getElem?_map, hi]
  cases i with
  | inc r =>
    cases hs with
    | inc hgi =>
      have hr := Instr.inc.inj (Option.some.inj (hget.symm.trans hgi))
      subst hr
      have hstep : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 0
          (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
          (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.base (.inc r)) =
        some (.rm (clip code.length (pc + 1)) 0,
          acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head))
            (setA (fun x => (regTapes ρ x).head) r (some true, .R)) (stay (fun x => (arrTapes bs x).head)), none) := by
        simp [arrStep, clip_lt hlt]
      have h1 := arrFull_step_rm hi 0 hstep
      have hG : (fun x => applyAction (setA (fun x => (regTapes ρ x).head) r (some true, .R) x) (regTapes ρ x)) =
          regTapes (setR ρ r (ρ r + 1)) := by
        funext x; by_cases hx : x = r
        · subst hx; simp [setA, regTapes, setR, regTape_inc]
        · simp [setA, hx, regTapes, setR, applyAction_stay]
      simpa only [cfgA, stay_apply, hG] using h1
    | decZ hgi => rw [hget] at hgi; cases hgi
    | decS hgi => rw [hget] at hgi; cases hgi
    | emit hgi => rw [hget] at hgi; cases hgi
    | jmp hgi => rw [hget] at hgi; cases hgi
    | peekY hgi => rw [hget] at hgi; cases hgi
    | peekN hgi => rw [hget] at hgi; cases hgi
    | adv hgi => rw [hget] at hgi; cases hgi
    | rewind hgi => rw [hget] at hgi; cases hgi
  | decJZ r tgt =>
    cases hs with
    | decZ hgi hz =>
      have hpair := Instr.decJZ.inj (Option.some.inj (hget.symm.trans hgi))
      rcases hpair with ⟨rfl, rfl⟩
      have hstep0 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 0
          (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
          (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.base (.decJZ r tgt)) =
        some (.rm (clip code.length pc) 1,
          acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head))
            (setA (fun x => (regTapes ρ x).head) r (none, .L)) (stay (fun x => (arrTapes bs x).head)), none) := by
        simp [arrStep]
      have h1 := arrFull_step_rm hi 0 hstep0
      have hG1 : (fun x => applyAction (setA (fun x => (regTapes ρ x).head) r (none, .L) x) (regTapes ρ x)) =
          regTapes ρ := by
        funext x; by_cases hx : x = r
        · subst hx; simp [setA, regTapes, hz, regTape_dec_zero]
        · simp [setA, hx, regTapes, applyAction_stay]
      simp only [stay_apply, hG1, optCons] at h1
      have hstep1 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 1
          (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
          (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.base (.decJZ r tgt)) =
        some (.rm (clip code.length tgt) 0,
          acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head))
            (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (arrTapes bs x).head)), none) := by
        simp [arrStep, regTapes, regTape]
      have h2 := arrFull_step_rm hi 1 hstep1
      simp only [stay_apply, optCons] at h2
      exact (h1.trans h2).cast (by omega) rfl
    | decS hgi hv =>
      have hpair := Instr.decJZ.inj (Option.some.inj (hget.symm.trans hgi))
      rcases hpair with ⟨rfl, rfl⟩
      rename_i v
      have hstep0 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 0
          (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
          (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.base (.decJZ r tgt)) =
        some (.rm (clip code.length pc) 1,
          acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head))
            (setA (fun x => (regTapes ρ x).head) r (none, .L)) (stay (fun x => (arrTapes bs x).head)), none) := by
        simp [arrStep]
      have h1 := arrFull_step_rm hi 0 hstep0
      let Gmid : Fin (R + 1) → Tape := fun x => if x = r then midTape v else regTape (ρ x)
      have hG1 : (fun x => applyAction (setA (fun x => (regTapes ρ x).head) r (none, .L) x) (regTapes ρ x)) =
          Gmid := by
        funext x; by_cases hx : x = r
        · subst hx; simp [Gmid, setA, regTapes, hv, regTape_dec_succ]
        · simp [Gmid, setA, hx, regTapes, applyAction_stay]
      simp only [stay_apply, hG1, optCons] at h1
      have hstep1 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 1
          (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
          (fun x => (Gmid x).head) (fun x => (arrTapes bs x).head) (.base (.decJZ r tgt)) =
        some (.rm (clip code.length (pc + 1)) 0,
          acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head))
            (setA (fun x => (Gmid x).head) r (none, .S)) (stay (fun x => (arrTapes bs x).head)), none) := by
        simp [arrStep, Gmid, midTape, clip_lt hlt]
      have h2 := arrFull_step_rm hi 1 hstep1
      have hG2 : (fun x => applyAction (setA (fun x => (Gmid x).head) r (none, .S) x) (Gmid x)) =
          regTapes (setR ρ r v) := by
        funext x; by_cases hx : x = r
        · subst hx; simp [Gmid, setA, regTapes, setR, midTape_clear]
        · simp [Gmid, setA, hx, regTapes, setR, applyAction_stay]
      simp only [stay_apply, hG2, optCons] at h2
      exact (h1.trans h2).cast (by omega) rfl
    | inc hgi => rw [hget] at hgi; cases hgi
    | emit hgi => rw [hget] at hgi; cases hgi
    | jmp hgi => rw [hget] at hgi; cases hgi
    | peekY hgi => rw [hget] at hgi; cases hgi
    | peekN hgi => rw [hget] at hgi; cases hgi
    | adv hgi => rw [hget] at hgi; cases hgi
    | rewind hgi => rw [hget] at hgi; cases hgi
  | emit s =>
    cases hs with
    | emit hgi =>
      have hs' := Instr.emit.inj (Option.some.inj (hget.symm.trans hgi))
      subst hs'
      have hstep : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 0
          (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
          (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.base (.emit s)) =
        some (.rm (clip code.length (pc + 1)) 0,
          acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head))
            (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (arrTapes bs x).head)), some s) := by
        simp [arrStep, clip_lt hlt]
      simpa only [cfgA, stay_apply] using arrFull_step_rm hi 0 hstep
    | inc hgi => rw [hget] at hgi; cases hgi
    | decZ hgi => rw [hget] at hgi; cases hgi
    | decS hgi => rw [hget] at hgi; cases hgi
    | jmp hgi => rw [hget] at hgi; cases hgi
    | peekY hgi => rw [hget] at hgi; cases hgi
    | peekN hgi => rw [hget] at hgi; cases hgi
    | adv hgi => rw [hget] at hgi; cases hgi
    | rewind hgi => rw [hget] at hgi; cases hgi
  | jmp tgt =>
    cases hs with
    | jmp hgi =>
      have ht' := Instr.jmp.inj (Option.some.inj (hget.symm.trans hgi))
      subst ht'
      have hstep : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 0
          (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
          (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.base (.jmp tgt)) =
        some (.rm (clip code.length tgt) 0,
          acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head))
            (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (arrTapes bs x).head)), none) := by
        simp [arrStep]
      simpa only [cfgA, stay_apply] using arrFull_step_rm hi 0 hstep
    | inc hgi => rw [hget] at hgi; cases hgi
    | decZ hgi => rw [hget] at hgi; cases hgi
    | decS hgi => rw [hget] at hgi; cases hgi
    | emit hgi => rw [hget] at hgi; cases hgi
    | peekY hgi => rw [hget] at hgi; cases hgi
    | peekN hgi => rw [hget] at hgi; cases hgi
    | adv hgi => rw [hget] at hgi; cases hgi
    | rewind hgi => rw [hget] at hgi; cases hgi
  | peekJ s tgt =>
    cases hs with
    | peekY hgi ht =>
      have hpair := Instr.peekJ.inj (Option.some.inj (hget.symm.trans hgi))
      rcases hpair with ⟨rfl, rfl⟩
      have hstep : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 0
          (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
          (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.base (.peekJ s tgt)) =
        some (.rm (clip code.length tgt) 0,
          acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head))
            (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (arrTapes bs x).head)), none) := by
        simp [arrStep, decode_bufTapes, ht]
      simpa only [cfgA, stay_apply] using arrFull_step_rm hi 0 hstep
    | peekN hgi hf =>
      have hpair := Instr.peekJ.inj (Option.some.inj (hget.symm.trans hgi))
      rcases hpair with ⟨rfl, rfl⟩
      have hstep : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 0
          (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
          (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.base (.peekJ s tgt)) =
        some (.rm (clip code.length (pc + 1)) 0,
          acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w p j).head))
            (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (arrTapes bs x).head)), none) := by
        simp [arrStep, decode_bufTapes, hf, clip_lt hlt]
      simpa only [cfgA, stay_apply] using arrFull_step_rm hi 0 hstep
    | inc hgi => rw [hget] at hgi; cases hgi
    | decZ hgi => rw [hget] at hgi; cases hgi
    | decS hgi => rw [hget] at hgi; cases hgi
    | emit hgi => rw [hget] at hgi; cases hgi
    | jmp hgi => rw [hget] at hgi; cases hgi
    | adv hgi => rw [hget] at hgi; cases hgi
    | rewind hgi => rw [hget] at hgi; cases hgi
  | adv =>
    cases hs with
    | adv hgi =>
      by_cases hltp : p < w.length
      · have hmin : min (p + 1) w.length = p + 1 := by omega
        have hstep : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 0
            (fun j => (MT j).head) (fun j => (bufTapes w p j).head)
            (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.base .adv) =
          some (.rm (clip code.length (pc + 1)) 0,
            acmb kf R (stay (fun j => (MT j).head)) (moveAll (fun j => (bufTapes w p j).head) .R)
              (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (arrTapes bs x).head)), none) := by
          simp [arrStep, bufTapes_head0_lt w hltp, clip_lt hlt]
        have h1 := arrFull_step_rm hi 0 hstep
        have hB : (fun j => applyAction (moveAll (fun j => (bufTapes w p j).head) .R j) (bufTapes w p j)) =
            bufTapes w (p + 1) := funext (bufTapes_R w hltp)
        simpa only [cfgA, stay_apply, hB, hmin] using h1
      · have hpeq : p = w.length := by omega
        subst hpeq
        have hmin : min (w.length + 1) w.length = w.length := by omega
        have hstep : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 0
            (fun j => (MT j).head) (fun j => (bufTapes w w.length j).head)
            (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.base .adv) =
          some (.rm (clip code.length (pc + 1)) 0,
            acmb kf R (stay (fun j => (MT j).head)) (stay (fun j => (bufTapes w w.length j).head))
              (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (arrTapes bs x).head)), none) := by
          simp [arrStep, bufTapes_head0_end, clip_lt hlt]
        simpa only [cfgA, stay_apply, hmin] using arrFull_step_rm hi 0 hstep
    | inc hgi => rw [hget] at hgi; cases hgi
    | decZ hgi => rw [hget] at hgi; cases hgi
    | decS hgi => rw [hget] at hgi; cases hgi
    | emit hgi => rw [hget] at hgi; cases hgi
    | jmp hgi => rw [hget] at hgi; cases hgi
    | peekY hgi => rw [hget] at hgi; cases hgi
    | peekN hgi => rw [hget] at hgi; cases hgi
    | rewind hgi => rw [hget] at hgi; cases hgi
  | rewind =>
    cases hs with
    | rewind hgi =>
      have hfin : TMReach (ArrFull M code)
          ⟨.rm (clip code.length pc) 1, acmb kf R MT (blankBuf w) (regTapes ρ) (arrTapes bs)⟩
          (cfgA (MT := MT) (w := w) ρ 0 (pc + 1) (arrTapes bs)) 1 [] := by
        have hstep : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 1
            (fun j => (MT j).head) (fun j => (blankBuf w j).head)
            (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.base .rewind) =
          some (.rm (clip code.length (pc + 1)) 0,
            acmb kf R (stay (fun j => (MT j).head)) (moveAll (fun j => (blankBuf w j).head) .R)
              (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (arrTapes bs x).head)), none) := by
          simp [arrStep, blankBuf, leftBlank, clip_lt hlt]
        have h1 := arrFull_step_rm hi 1 hstep
        have hB : (fun j => applyAction (moveAll (fun j => (blankBuf w j).head) .R j) (blankBuf w j)) =
            bufTapes w 0 := funext (blankBuf_R w)
        simpa only [cfgA, stay_apply, hB, optCons] using h1
      cases p with
      | zero =>
        have hstep0 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 0
            (fun j => (MT j).head) (fun j => (bufTapes w 0 j).head)
            (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.base .rewind) =
          some (.rm (clip code.length pc) 1,
            acmb kf R (stay (fun j => (MT j).head)) (moveAll (fun j => (bufTapes w 0 j).head) .L)
              (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (arrTapes bs x).head)), none) := by
          simp [arrStep]
        have s1 := arrFull_step_rm hi 0 hstep0
        have hB : (fun j => applyAction (moveAll (fun j => (bufTapes w 0 j).head) .L j) (bufTapes w 0 j)) =
            blankBuf w := funext (bufTapes_L0 w)
        simp only [stay_apply, hB, optCons] at s1
        exact (s1.trans hfin).cast (by omega) rfl
      | succ q =>
        have hstep0 : arrStep (kf := kf) (Q := M.State) code.length (clip code.length pc) 0
            (fun j => (MT j).head) (fun j => (bufTapes w (q + 1) j).head)
            (fun x => (regTapes ρ x).head) (fun x => (arrTapes bs x).head) (.base .rewind) =
          some (.rm (clip code.length pc) 1,
            acmb kf R (stay (fun j => (MT j).head)) (moveAll (fun j => (bufTapes w (q + 1) j).head) .L)
              (stay (fun x => (regTapes ρ x).head)) (stay (fun x => (arrTapes bs x).head)), none) := by
          simp [arrStep]
        have s1 := arrFull_step_rm hi 0 hstep0
        have hB : (fun j => applyAction (moveAll (fun j => (bufTapes w (q + 1) j).head) .L j) (bufTapes w (q + 1) j)) =
            bufTapes w q := funext (bufTapes_L w (by omega))
        simp only [stay_apply, hB, optCons] at s1
        exact ((s1.trans (arr_rw_loop hi q (by omega))).trans hfin).cast (by omega) rfl
    | inc hgi => rw [hget] at hgi; cases hgi
    | decZ hgi => rw [hget] at hgi; cases hgi
    | decS hgi => rw [hget] at hgi; cases hgi
    | emit hgi => rw [hget] at hgi; cases hgi
    | jmp hgi => rw [hget] at hgi; cases hgi
    | peekY hgi => rw [hget] at hgi; cases hgi
    | peekN hgi => rw [hget] at hgi; cases hgi
    | adv hgi => rw [hget] at hgi; cases hgi

theorem arrStep_inv {pc ρ p A pc' ρ' p' A' c o} (hp : p ≤ w.length)
    (hs : ArrStep w code pc ρ p A pc' ρ' p' A' c o) : p' ≤ w.length := by
  cases hs with
  | base _ h => exact step_inv _ _ hp h
  | setBit => exact hp
  | testBitT => exact hp
  | testBitF => exact hp

theorem arrReach_sim {pc ρ p A pc' ρ' p' A' c out} (hp : p ≤ w.length)
    (hR : ArrReach w code pc ρ p A pc' ρ' p' A' c out)
    {bs : Fin 2 → List Bool} (hrep : arrRep bs A) :
    ∃ bs' : Fin 2 → List Bool,
      arrRep bs' A' ∧
      TMReach (ArrFull M code)
        (cfgA (MT := MT) (w := w) ρ p pc (arrTapes bs))
        (cfgA (MT := MT) (w := w) ρ' p' pc' (arrTapes bs')) c out := by
  induction hR generalizing bs with
  | refl => exact ⟨bs, hrep, .refl _⟩
  | step hs _ ih =>
    have hp1 := arrStep_inv hp hs
    cases hs with
    | base hi hst =>
      have h1 := sim_base_step (M := M) (MT := MT) (bs := bs) hp hi hst
      obtain ⟨bs', hrep', h2⟩ := ih hp1 hrep
      exact ⟨bs', hrep', h1.trans h2 |>.cast rfl (by simp [optCons_append])⟩
    | setBit hi =>
      obtain ⟨bs1, hrep1, h1⟩ := sim_setBit (M := M) (MT := MT) (w := w) hrep hi
      obtain ⟨bs', hrep', h2⟩ := ih hp1 hrep1
      exact ⟨bs', hrep', (h1.trans h2).cast rfl (by simp [optCons])⟩
    | testBitT hi ht =>
      obtain ⟨bs1, hrep1, h1⟩ := sim_testBitJ (M := M) (MT := MT) (w := w) hrep hi
      rw [ht] at h1; simp only [↓reduceIte] at h1
      obtain ⟨bs', hrep', h2⟩ := ih hp1 hrep1
      exact ⟨bs', hrep', (h1.trans h2).cast rfl (by simp [optCons])⟩
    | testBitF hi hf =>
      obtain ⟨bs1, hrep1, h1⟩ := sim_testBitJ (M := M) (MT := MT) (w := w) hrep hi
      rw [hf] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨bs', hrep', h2⟩ := ih hp1 hrep1
      exact ⟨bs', hrep', (h1.trans h2).cast rfl (by simp [optCons])⟩

theorem arr_halt_sim {ρ p pc AT} (h : code.length ≤ pc) :
    HaltsIn (ArrFull M code) (cfgA (MT := MT) (w := w) ρ p pc AT) 0 [] := by
  apply HaltsIn.halt
  have hcl : (clip code.length pc).val = code.length := by simp [clip]; omega
  simp [ArrFull, cfgA, hcl]

theorem arr_gen_sim (G : Fin (R + 1) → Tape) (AT : Fin 2 → Tape)
    {cfg : Config M} {t : Nat} {out : List OutSym}
    (h : HaltsIn M cfg t out) :
    ∀ pre : List OutSym, ∃ T',
      TMReach (ArrFull M code)
        ⟨.gen cfg.state, acmb kf R cfg.tapes (bufTapes pre pre.length) G AT⟩
        ⟨.rm (clip code.length 0) 0, acmb kf R T' (bufTapes (pre ++ out) (pre ++ out).length) G AT⟩
        (t + 1) [] := by
  induction h with
  | @halt cfg hnone =>
    intro pre
    refine ⟨cfg.tapes, ?_⟩
    have hstep : (ArrFull M code).step (.gen cfg.state)
        (fun i => (acmb kf R cfg.tapes (bufTapes pre pre.length) G AT i).head) =
      some (.rm (clip code.length 0) 0,
        acmb kf R (stay (fun j => (cfg.tapes j).head)) (stay (fun j => (bufTapes pre pre.length j).head)) (stay (fun j => (G j).head)) (stay (fun j => (AT j).head)), none) := by
      simp [ArrFull, hnone]
    simpa only [stay_apply, optCons, List.append_nil] using arrFull_step hstep
  | @step cfg q' acts o t' out' hst _ ih =>
    intro pre
    have hstep : (ArrFull M code).step (.gen cfg.state)
        (fun i => (acmb kf R cfg.tapes (bufTapes pre pre.length) G AT i).head) =
      some (.gen q', acmb kf R acts (bufAct (fun j => (bufTapes pre pre.length j).head) o) (stay (fun j => (G j).head)) (stay (fun j => (AT j).head)), none) := by
      simp [ArrFull, hst]
    have h1 := arrFull_step hstep
    simp only [stay_apply, optCons] at h1
    cases o with
    | none =>
      obtain ⟨T', h2⟩ := ih pre
      have hB : (fun j => applyAction (bufAct (fun j => (bufTapes pre pre.length j).head) none j)
          (bufTapes pre pre.length j)) = bufTapes pre pre.length := funext (fun j => stay_apply _ j)
      rw [hB] at h1
      exact ⟨T', (h1.trans h2).cast (by omega) rfl⟩
    | some s =>
      obtain ⟨T', h2⟩ := ih (pre ++ [s])
      have hB : (fun j => applyAction (bufAct (fun j => (bufTapes pre pre.length j).head) (some s) j)
          (bufTapes pre pre.length j)) = bufTapes (pre ++ [s]) (pre ++ [s]).length :=
        funext (buf_write pre s)
      rw [hB] at h1
      have h2' : TMReach (ArrFull M code)
          ⟨.gen q', acmb kf R (fun i => applyAction (acts i) (cfg.tapes i))
            (bufTapes (pre ++ [s]) (pre ++ [s]).length) G AT⟩
          ⟨.rm (clip code.length 0) 0, acmb kf R T'
            (bufTapes (pre ++ s :: out') (pre ++ s :: out').length) G AT⟩ (t' + 1) [] := by
        simpa [List.append_assoc] using h2
      exact ⟨T', (h1.trans h2').cast (by omega) rfl⟩

def arrScanCfg (n a : Nat) : Config (ArrFull M code) :=
  ⟨.scan, acmb kf R (updM (posTape (List.replicate n true) a)) (bufTapes [] 0)
    (regTapes (regs0 R a)) (arrTapes (fun _ => []))⟩

theorem arr_scan_run (n : Nat) : ∀ a, a ≤ n →
    TMReach (ArrFull M code) (arrScanCfg (M := M) (code := code) n (n - a))
      (arrScanCfg (M := M) (code := code) n n) a [] := by
  intro a
  induction a with
  | zero => intro _; simpa using TMReach.refl _
  | succ a ih =>
    intro hle
    have hlt : n - (a + 1) < n := by omega
    have hstep : (ArrFull M code).step .scan
        (fun i => (acmb kf R (updM (posTape (List.replicate n true) (n - (a + 1))))
          (bufTapes [] 0) (regTapes (regs0 R (n - (a + 1)))) (arrTapes (fun _ => [])) i).head) =
      some (.scan, acmb kf R (act0 (fun j => (updM (posTape (List.replicate n true) (n - (a + 1))) j).head) (some true, .R)) (stay (fun j => (bufTapes [] 0 j).head)) (act0 (fun j => (regTapes (regs0 R (n - (a + 1))) j).head) (some true, .R)) (stay (fun j => (arrTapes (fun _ => []) j).head)), none) := by
      simp [ArrFull, updM, posTape, rep_get hlt]
    have h1 := arrFull_step hstep
    have hM : (fun i : Fin (kf + 1) => applyAction (act0 (fun j : Fin (kf + 1) => (updM (kf := kf) (posTape (List.replicate n true) (n - (a + 1))) j).head)
        (some true, .R) i) (updM (posTape (List.replicate n true) (n - (a + 1))) i)) =
        updM (posTape (List.replicate n true) (n - a)) := by
      funext i
      by_cases hi : i.val = 0
      · have hpos := posTape_R (l := List.replicate n true) (p := n - (a + 1)) (by simp; omega)
        have hhd : (posTape (List.replicate n true) (n - (a + 1))).head = some true := by
          simp [posTape, rep_get hlt]
        have heq : n - (a + 1) + 1 = n - a := by omega
        simp [act0, updM, hi, ← hhd, applyAction_self, hpos, heq]
      · simp [act0, hi, applyAction_stay, updM]
    have hG : (fun r => applyAction (act0 (fun j => (regTapes (regs0 R (n - (a + 1))) j).head)
        (some true, .R) r) (regTapes (regs0 R (n - (a + 1))) r)) =
        regTapes (regs0 R (n - a)) := by
      funext r
      by_cases hr : r.val = 0
      · have heq : n - (a + 1) + 1 = n - a := by omega
        simp [act0, regTapes, regs0, hr, regTape_inc, heq]
      · simp [act0, hr, regTapes, regs0, applyAction_stay]
    simp only [stay_apply, hM, hG, optCons] at h1
    exact (h1.trans (ih (by omega))).cast (by omega) rfl

def arrRwCfg (n : Nat) (st : AFSt M.State code.length) (X : Tape) : Config (ArrFull M code) :=
  ⟨st, acmb kf R (updM X) (bufTapes [] 0) (regTapes (regs0 R n)) (arrTapes (fun _ => []))⟩

theorem arr_scan_end (n : Nat) :
    TMReach (ArrFull M code) (arrScanCfg (M := M) (code := code) n n)
      (arrRwCfg (M := M) (code := code) n .rwA (posTape (List.replicate n true) n)) 1 [] := by
  have hstep : (ArrFull M code).step .scan
      (fun i => (acmb kf R (updM (posTape (List.replicate n true) n))
        (bufTapes [] 0) (regTapes (regs0 R n)) (arrTapes (fun _ => [])) i).head) =
    some (.rwA, acmb kf R (stay (fun j => (updM (posTape (List.replicate n true) n) j).head)) (stay (fun j => (bufTapes [] 0 j).head)) (stay (fun j => (regTapes (regs0 R n) j).head)) (stay (fun j => (arrTapes (fun _ => []) j).head)), none) := by
    simp [ArrFull, updM, posTape]
  simpa only [arrScanCfg, arrRwCfg, stay_apply, optCons] using arrFull_step hstep

theorem arr_rw_loop0 (n : Nat) : ∀ q, q < n →
    TMReach (ArrFull M code)
      (arrRwCfg (M := M) (code := code) n .rwB (posTape (List.replicate n true) q))
      (arrRwCfg (M := M) (code := code) n .rwB (leftBlank (List.replicate n true))) (q + 1) [] := by
  intro q
  induction q with
  | zero =>
    intro h
    have hstep : (ArrFull M code).step .rwB
        (fun i => (acmb kf R (updM (posTape (List.replicate n true) 0))
          (bufTapes [] 0) (regTapes (regs0 R n)) (arrTapes (fun _ => [])) i).head) =
      some (.rwB, acmb kf R (act0 (fun j => (updM (posTape (List.replicate n true) 0) j).head) ((posTape (List.replicate n true) 0).head, .L)) (stay (fun j => (bufTapes [] 0 j).head)) (stay (fun j => (regTapes (regs0 R n) j).head)) (stay (fun j => (arrTapes (fun _ => []) j).head)), none) := by
      simp [ArrFull, updM, posTape, rep_get h]
    have h1 := arrFull_step hstep
    have hM : (fun i : Fin (kf + 1) => applyAction (act0 (fun j : Fin (kf + 1) => (updM (kf := kf) (posTape (List.replicate n true) 0) j).head)
        ((posTape (List.replicate n true) 0).head, .L) i) (updM (posTape (List.replicate n true) 0) i)) =
        updM (leftBlank (List.replicate n true)) := by
      funext i
      by_cases hi : i.val = 0
      · simp [act0, updM, hi, applyAction_self, posTape_L0]
      · simp [act0, hi, applyAction_stay, updM]
    simpa only [arrRwCfg, stay_apply, hM, optCons] using h1
  | succ q ih =>
    intro h
    have hstep : (ArrFull M code).step .rwB
        (fun i => (acmb kf R (updM (posTape (List.replicate n true) (q + 1)))
          (bufTapes [] 0) (regTapes (regs0 R n)) (arrTapes (fun _ => [])) i).head) =
      some (.rwB, acmb kf R (act0 (fun j => (updM (posTape (List.replicate n true) (q + 1)) j).head) ((posTape (List.replicate n true) (q + 1)).head, .L)) (stay (fun j => (bufTapes [] 0 j).head)) (stay (fun j => (regTapes (regs0 R n) j).head)) (stay (fun j => (arrTapes (fun _ => []) j).head)), none) := by
      simp [ArrFull, updM, posTape, rep_get h]
    have h1 := arrFull_step hstep
    have hM : (fun i : Fin (kf + 1) => applyAction (act0 (fun j : Fin (kf + 1) => (updM (kf := kf) (posTape (List.replicate n true) (q + 1)) j).head)
        ((posTape (List.replicate n true) (q + 1)).head, .L) i) (updM (posTape (List.replicate n true) (q + 1)) i)) =
        updM (posTape (List.replicate n true) q) := by
      funext i
      by_cases hi : i.val = 0
      · simp [act0, updM, hi, applyAction_self, posTape_L (l := List.replicate n true) (p := q) (by simp; omega)]
      · simp [act0, hi, applyAction_stay, updM]
    simp only [stay_apply, hM, optCons] at h1
    exact (h1.trans (ih (by omega))).cast (by omega) rfl

theorem arr_rewind0 (n : Nat) :
    TMReach (ArrFull M code)
      (arrRwCfg (M := M) (code := code) n .rwA (posTape (List.replicate n true) n))
      (arrRwCfg (M := M) (code := code) n (.gen M.start) (Tape.unary n)) (n + 2) [] := by
  have hfin : TMReach (ArrFull M code)
      (arrRwCfg (M := M) (code := code) n .rwB (leftBlank (List.replicate n true)))
      (arrRwCfg (M := M) (code := code) n (.gen M.start) (Tape.unary n)) 1 [] := by
    have hstep : (ArrFull M code).step .rwB
        (fun i => (acmb kf R (updM (leftBlank (List.replicate n true)))
          (bufTapes [] 0) (regTapes (regs0 R n)) (arrTapes (fun _ => [])) i).head) =
      some (.gen M.start, acmb kf R (act0 (fun j => (updM (leftBlank (List.replicate n true)) j).head) ((leftBlank (List.replicate n true)).head, .R)) (stay (fun j => (bufTapes [] 0 j).head)) (stay (fun j => (regTapes (regs0 R n) j).head)) (stay (fun j => (arrTapes (fun _ => []) j).head)), none) := by
      simp [ArrFull, updM, leftBlank]
    have h1 := arrFull_step hstep
    have hM : (fun i : Fin (kf + 1) => applyAction (act0 (fun j : Fin (kf + 1) => (updM (kf := kf) (leftBlank (List.replicate n true)) j).head)
        ((leftBlank (List.replicate n true)).head, .R) i) (updM (leftBlank (List.replicate n true)) i)) =
        updM (Tape.unary n) := by
      funext i
      by_cases hi : i.val = 0
      · simp [act0, updM, hi, applyAction_self, leftBlank_R, posTape_unary]
      · simp [act0, hi, applyAction_stay, updM]
    simpa only [arrRwCfg, stay_apply, hM, optCons] using h1
  cases n with
  | zero =>
    have hstep0 : (ArrFull M code).step .rwA
        (fun i => (acmb kf R (updM (posTape [] 0))
          (bufTapes [] 0) (regTapes (regs0 R 0)) (arrTapes (fun _ => [])) i).head) =
      some (.rwB, acmb kf R (act0 (fun j => (updM (posTape [] 0) j).head) ((posTape [] 0).head, .L)) (stay (fun j => (bufTapes [] 0 j).head)) (stay (fun j => (regTapes (regs0 R 0) j).head)) (stay (fun j => (arrTapes (fun _ => []) j).head)), none) := by
      simp [ArrFull, updM]
    have s1 := arrFull_step hstep0
    have hM : (fun i : Fin (kf + 1) => applyAction (act0 (fun j : Fin (kf + 1) => (updM (kf := kf) (posTape [] 0) j).head)
        ((posTape [] 0).head, .L) i) (updM (posTape [] 0) i)) = updM (leftBlank []) := by
      funext i
      by_cases hi : i.val = 0
      · simp [act0, updM, hi, applyAction_self, posTape_L0]
      · simp [act0, hi, applyAction_stay, updM]
    simp only [stay_apply, hM, optCons] at s1
    exact s1.trans hfin
  | succ m =>
    have hstep0 : (ArrFull M code).step .rwA
        (fun i => (acmb kf R (updM (posTape (List.replicate (m + 1) true) (m + 1)))
          (bufTapes [] 0) (regTapes (regs0 R (m + 1))) (arrTapes (fun _ => [])) i).head) =
      some (.rwB, acmb kf R (act0 (fun j => (updM (posTape (List.replicate (m + 1) true) (m + 1)) j).head) ((posTape (List.replicate (m + 1) true) (m + 1)).head, .L))
        (stay (fun j => (bufTapes [] 0 j).head)) (stay (fun j => (regTapes (regs0 R (m + 1)) j).head)) (stay (fun j => (arrTapes (fun _ => []) j).head)), none) := by
      simp [ArrFull, updM]
    have s1 := arrFull_step hstep0
    have hM : (fun i : Fin (kf + 1) => applyAction (act0 (fun j : Fin (kf + 1) => (updM (kf := kf) (posTape (List.replicate (m + 1) true) (m + 1)) j).head)
        ((posTape (List.replicate (m + 1) true) (m + 1)).head, .L) i)
        (updM (posTape (List.replicate (m + 1) true) (m + 1)) i)) =
        updM (posTape (List.replicate (m + 1) true) m) := by
      funext i
      by_cases hi : i.val = 0
      · simp [act0, updM, hi, applyAction_self, posTape_L (l := List.replicate (m + 1) true) (p := m) (by simp)]
      · simp [act0, hi, applyAction_stay, updM]
    simp only [stay_apply, hM, optCons] at s1
    exact ((s1.trans (arr_rw_loop0 (m + 1) m (by omega))).trans hfin).cast (by omega) rfl

theorem arr_init_eq (n : Nat) :
    (⟨(ArrFull M code).start, initialTapes (kf + R + 6) n⟩ : Config (ArrFull M code)) =
      arrScanCfg (M := M) (code := code) n 0 := by
  unfold ArrFull arrScanCfg
  dsimp only
  congr 1
  funext i
  unfold initialTapes acmb
  by_cases h1 : i.val < kf + 1
  · simp only [h1, ↓reduceDIte, updM]
    by_cases h0 : i.val = 0
    · simp [h0, posTape_unary]
    · simp [h0]
  · simp only [h1, ↓reduceDIte]
    have hne : i.val ≠ 0 := by omega
    by_cases h2 : i.val < kf + 4
    · simp only [h2, ↓reduceDIte, hne, ↓reduceIte]; rfl
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : i.val < kf + R + 5
      · simp only [h3, ↓reduceDIte, hne, ↓reduceIte, regTapes, regs0]
        split <;> rfl
      · simp only [h3, ↓reduceDIte, hne, ↓reduceIte, arrTapes, arrTapeAt_blank]

/-- **Main simulation theorem for `ArrFull`.** -/
theorem arrFull_haltsIn (n t : Nat) (w : List OutSym)
    (hM : HaltsIn M ⟨M.start, initialTapes kf n⟩ t w)
    {pc ρ p A' c out}
    (hR : ArrReach w code 0 (regs0 R n) w.length arrs0 pc ρ p A' c out)
    (hpc : code.length ≤ pc) :
    HaltsIn (ArrFull M code) ⟨(ArrFull M code).start, initialTapes (kf + R + 6) n⟩
      ((n + 1) + (n + 2) + (t + 1) + c) out := by
  have h1 : TMReach (ArrFull M code) ⟨(ArrFull M code).start, initialTapes (kf + R + 6) n⟩
      (arrScanCfg (M := M) (code := code) n n) n [] := by
    have := arr_scan_run (M := M) (code := code) n n (Nat.le_refl _)
    rw [Nat.sub_self] at this
    rw [arr_init_eq]; exact this
  have h2 := (h1.trans (arr_scan_end n)).trans (arr_rewind0 n)
  have hInit : updM (kf := kf) (Tape.unary n) = initialTapes kf n := by rw [← posTape_unary]; exact updM_unary n
  rw [arrRwCfg, hInit] at h2
  obtain ⟨T', h3⟩ := arr_gen_sim (M := M) (code := code) (regTapes (regs0 R n)) (arrTapes (fun _ => [])) hM []
  simp only [List.nil_append, List.length_nil] at h3
  have hrep0 : arrRep (fun _ => []) arrs0 := fun _ _ => rfl
  obtain ⟨bs', _, h4⟩ := arrReach_sim (M := M) (MT := T') (Nat.le_refl _) hR hrep0
  have h5 := arr_halt_sim (M := M) (MT := T') (w := w) (ρ := ρ) (p := p) (AT := arrTapes bs') hpc
  have := ((h2.trans h3).trans h4).haltsIn h5
  simp only [List.nil_append, List.append_nil] at this
  exact this

end Sim

/-- **HEADLINE COMPOSITION THEOREM (PROVED).**
    Any `ArrStmt R` program reading `gen n` (cursor at end) with register `0 = n`,
    2 blank bit-array tapes, and polynomial cost makes its output `PolyTimeComputable`. -/
theorem arr_polyTime_compose {R : Nat} {gen : Nat → List OutSym} (hg : PolyTimeComputable gen)
    (s : ArrStmt R) (enc : Nat → List OutSym) (cost : Nat → Nat) (hcost : PolyBounded cost)
    (hrun : ∀ n, ∃ ρ p A' c, c ≤ cost n ∧
      ArrExec (gen n) s (regs0 R n) (gen n).length arrs0 ρ p A' c (enc n)) :
    PolyTimeComputable enc := by
  obtain ⟨kf, M, bound, hb, hM⟩ := hg
  refine ⟨kf + R + 6, ArrFull M (s.compile 0),
    fun n => (n + 1) + (n + 2) + (bound n + 1) + cost n, ?_, fun n => ?_⟩
  · have hn : PolyBounded (fun n => n) :=
      PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
    exact PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.add hn (PolyBounded.const 1))
      (PolyBounded.add hn (PolyBounded.const 2))) (PolyBounded.add hb (PolyBounded.const 1))) hcost
  · obtain ⟨t, ht, hh⟩ := hM n
    obtain ⟨ρ, p, A', c, hc, hE⟩ := hrun n
    refine ⟨(n + 1) + (n + 2) + (t + 1) + c,
      by show _ ≤ (n + 1) + (n + 2) + (bound n + 1) + cost n; omega, ?_⟩
    exact arrFull_haltsIn n t (gen n) hh (ArrStmt.reach_of_exec hE) (Nat.le_refl _)

end BitArrayRM
end PvsBQP
