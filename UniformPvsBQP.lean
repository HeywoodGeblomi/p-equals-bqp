import PvsBQP

namespace PvsBQP

/-! ### Explicit Finiteness Witness -/

structure Finite (α : Type) where
  card : Nat
  toFin : α → Fin card
  toFin_inj : ∀ a b, toFin a = toFin b → a = b

def Finite.prod {α β : Type} (fa : Finite α) (fb : Finite β) : Finite (α × β) where
  card := fa.card * fb.card
  toFin := fun p =>
    ⟨(fa.toFin p.1).val * fb.card + (fb.toFin p.2).val, by
      have ha := (fa.toFin p.1).isLt
      have hb := (fb.toFin p.2).isLt
      have h1 : (fa.toFin p.1).val * fb.card + (fb.toFin p.2).val <
          (fa.toFin p.1).val * fb.card + fb.card := Nat.add_lt_add_left hb _
      have h2 : (fa.toFin p.1).val * fb.card + fb.card =
          ((fa.toFin p.1).val + 1) * fb.card := (Nat.succ_mul _ _).symm
      have h3 : ((fa.toFin p.1).val + 1) * fb.card ≤ fa.card * fb.card :=
        Nat.mul_le_mul_right fb.card ha
      omega⟩
  toFin_inj := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    have hv : (fa.toFin a1).val * fb.card + (fb.toFin b1).val =
        (fa.toFin a2).val * fb.card + (fb.toFin b2).val := congrArg Fin.val h
    have hb1 := (fb.toFin b1).isLt
    have hb2 := (fb.toFin b2).isLt
    have haVal : (fa.toFin a1).val = (fa.toFin a2).val := by
      by_cases h1 : (fa.toFin a1).val < (fa.toFin a2).val
      · have hle : ((fa.toFin a1).val + 1) * fb.card ≤ (fa.toFin a2).val * fb.card :=
          Nat.mul_le_mul_right fb.card h1
        rw [Nat.succ_mul] at hle
        omega
      · by_cases h2 : (fa.toFin a2).val < (fa.toFin a1).val
        · have hle : ((fa.toFin a2).val + 1) * fb.card ≤ (fa.toFin a1).val * fb.card :=
            Nat.mul_le_mul_right fb.card h2
          rw [Nat.succ_mul] at hle
          omega
        · omega
    have hbVal : (fb.toFin b1).val = (fb.toFin b2).val := by
      rw [haVal] at hv
      omega
    rw [fa.toFin_inj a1 a2 (Fin.ext haVal), fb.toFin_inj b1 b2 (Fin.ext hbVal)]

/-! ### Canonical Finite-Alphabet Circuit Encoding -/

inductive OutSym where
  | bit (b : Bool)
  | sep
  | gNand
  | gX
  | gCNOT
  | gToffoli
  | gH
  deriving DecidableEq

def encodeNatBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | fuel + 1, n =>
    if n == 0 then []
    else (n % 2 == 1) :: encodeNatBitsAux fuel (n / 2)

def encodeNatBits (n : Nat) : List Bool :=
  encodeNatBitsAux (n + 1) n

def encodeNat (n : Nat) : List OutSym :=
  (encodeNatBits n).map OutSym.bit

def encodeHeader (ancillas output : Nat) : List OutSym :=
  encodeNat ancillas ++ .sep :: (encodeNat output ++ [.sep])

def encodeClassicalGate {m : Nat} (g : ClassicalGate m) : List OutSym :=
  .gNand :: (encodeNat g.in1.val ++ .sep :: (encodeNat g.in2.val ++ .sep :: (encodeNat g.out.val ++ [.sep])))

def encodeClassicalGates {m : Nat} : List (ClassicalGate m) → List OutSym
  | [] => []
  | g :: gs => encodeClassicalGate g ++ encodeClassicalGates gs

def encodeClassicalCircuit {n : Nat} (c : ClassicalCircuit n) : List OutSym :=
  encodeHeader c.ancillas c.output.val ++ encodeClassicalGates c.gates

def encodeQuantumGate {m : Nat} : QGate m → List OutSym
  | .x t => .gX :: (encodeNat t.val ++ [.sep])
  | .cnot c t _ => .gCNOT :: (encodeNat c.val ++ .sep :: (encodeNat t.val ++ [.sep]))
  | .toffoli c1 c2 t _ _ =>
    .gToffoli :: (encodeNat c1.val ++ .sep :: (encodeNat c2.val ++ .sep :: (encodeNat t.val ++ [.sep])))
  | .h t => .gH :: (encodeNat t.val ++ [.sep])

def encodeQuantumGates {m : Nat} : List (QGate m) → List OutSym
  | [] => []
  | g :: gs => encodeQuantumGate g ++ encodeQuantumGates gs

def encodeQuantumCircuit {n : Nat} (c : QuantumCircuit n) : List OutSym :=
  encodeHeader c.ancillas c.output.val ++ encodeQuantumGates c.gates

/-! ### Multi-Tape Deterministic Turing Machine (Standard Transducer Model) -/

inductive Dir where
  | L | S | R
  deriving DecidableEq

/-- Doubly-infinite read/write tape over `{blank, 0, 1}` with canonical blank trimming. -/
structure Tape where
  left : List (Option Bool)
  head : Option Bool
  right : List (Option Bool)

def Tape.blank : Tape := { left := [], head := none, right := [] }

def Tape.unary : Nat → Tape
  | 0 => Tape.blank
  | n + 1 => { left := [], head := some true, right := List.replicate n (some true) }

def Tape.pushBlankTrim (a : Option Bool) (xs : List (Option Bool)) : List (Option Bool) :=
  match a, xs with
  | none, [] => []
  | _, _ => a :: xs

def Tape.move (d : Dir) (t : Tape) : Tape :=
  match d with
  | .S => t
  | .L =>
    match t.left with
    | [] => { left := [], head := none, right := Tape.pushBlankTrim t.head t.right }
    | l :: ls => { left := ls, head := l, right := Tape.pushBlankTrim t.head t.right }
  | .R =>
    match t.right with
    | [] => { left := Tape.pushBlankTrim t.head t.left, head := none, right := [] }
    | r :: rs => { left := Tape.pushBlankTrim t.head t.left, head := r, right := rs }

def applyAction (a : Option Bool × Dir) (t : Tape) : Tape :=
  Tape.move a.2 { t with head := a.1 }

theorem applyAction_stay (t : Tape) : applyAction (t.head, .S) t = t := by
  cases t
  rfl

/-- `(k + 1)`-work-tape deterministic Turing machine with a write-only output tape. -/
structure MultiTapeDTM (k : Nat) where
  State : Type
  finiteState : Finite State
  start : State
  step : State → (Fin (k + 1) → Option Bool) →
    Option (State × (Fin (k + 1) → Option Bool × Dir) × Option OutSym)

structure Config {k : Nat} (M : MultiTapeDTM k) where
  state : M.State
  tapes : Fin (k + 1) → Tape

def initialTapes (k n : Nat) : Fin (k + 1) → Tape :=
  fun i => if i.val = 0 then Tape.unary n else Tape.blank

/-- Exact halting semantics with step count `t` and emitted output `out`. -/
inductive HaltsIn {k : Nat} (M : MultiTapeDTM k) :
    Config M → Nat → List OutSym → Prop where
  | halt (cfg : Config M) :
      M.step cfg.state (fun i => (cfg.tapes i).head) = none →
      HaltsIn M cfg 0 []
  | step (cfg : Config M) (q' : M.State)
      (acts : Fin (k + 1) → Option Bool × Dir)
      (outSym : Option OutSym) (t : Nat) (rest : List OutSym) :
      M.step cfg.state (fun i => (cfg.tapes i).head) = some (q', acts, outSym) →
      HaltsIn M ⟨q', fun i => applyAction (acts i) (cfg.tapes i)⟩ t rest →
      HaltsIn M cfg (t + 1) (match outSym with | none => rest | some s => s :: rest)

def PolyTimeComputable (enc : Nat → List OutSym) : Prop :=
  ∃ (k : Nat) (M : MultiTapeDTM k) (bound : Nat → Nat),
    PolyBounded bound ∧
    ∀ n, ∃ t, t ≤ bound n ∧ HaltsIn M ⟨M.start, initialTapes k n⟩ t (enc n)

/-! ### Stream Specification of the Classical-to-Quantum Compiler -/

inductive StreamMode where
  | idle | in1 | in2 | out
  deriving DecidableEq

def nextActiveMode (m : StreamMode) (s : OutSym) : StreamMode :=
  match m, s with
  | .idle, .gNand => .in1
  | .in1, .sep => .in2
  | .in2, .sep => .out
  | _, _ => m

def mapActiveSym (m : StreamMode) (s : OutSym) : OutSym :=
  match m, s with
  | .idle, .gNand => .gToffoli
  | _, _ => s

def compileStream : StreamMode → List Bool → List OutSym → List OutSym
  | _, _, [] => []
  | .out, buf, .bit b :: rest =>
      .bit b :: compileStream .out (buf ++ [b]) rest
  | .out, buf, .sep :: rest =>
      .sep :: .gX :: (buf.map .bit ++ .sep :: compileStream .idle [] rest)
  | m, buf, s :: rest =>
      mapActiveSym m s :: compileStream (nextActiveMode m s) buf rest

theorem compileStream_bits_idle (bs : List Bool) (rest : List OutSym) :
    compileStream .idle [] (bs.map .bit ++ rest) =
    bs.map .bit ++ compileStream .idle [] rest := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [compileStream, nextActiveMode, mapActiveSym, ih]

theorem compileStream_bits_in1 (bs : List Bool) (rest : List OutSym) :
    compileStream .in1 [] (bs.map .bit ++ .sep :: rest) =
    bs.map .bit ++ .sep :: compileStream .in2 [] rest := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [compileStream, nextActiveMode, mapActiveSym, ih]

theorem compileStream_bits_in2 (bs : List Bool) (rest : List OutSym) :
    compileStream .in2 [] (bs.map .bit ++ .sep :: rest) =
    bs.map .bit ++ .sep :: compileStream .out [] rest := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [compileStream, nextActiveMode, mapActiveSym, ih]

theorem compileStream_bits_out (bs : List Bool) :
    ∀ (buf : List Bool) (rest : List OutSym),
      compileStream .out buf (bs.map .bit ++ .sep :: rest) =
      bs.map .bit ++ .sep :: .gX :: ((buf ++ bs).map .bit ++ .sep :: compileStream .idle [] rest) := by
  induction bs with
  | nil =>
    intro buf rest
    simp [compileStream]
  | cons b bs ih =>
    intro buf rest
    simp only [List.map_cons, List.cons_append, compileStream]
    rw [ih (buf ++ [b]) rest]
    simp [List.append_assoc]

theorem compileStream_encodeHeader (a o : Nat) (rest : List OutSym) :
    compileStream .idle [] (encodeHeader a o ++ rest) =
    encodeHeader a o ++ compileStream .idle [] rest := by
  unfold encodeHeader encodeNat
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [compileStream_bits_idle]
  simp only [compileStream, nextActiveMode, mapActiveSym]
  rw [compileStream_bits_idle]
  simp [compileStream, nextActiveMode, mapActiveSym]

theorem compileStream_encodeClassicalGate {m : Nat} (g : ClassicalGate m) (rest : List OutSym) :
    compileStream .idle [] (encodeClassicalGate g ++ rest) =
    encodeQuantumGates (compileGate g) ++ compileStream .idle [] rest := by
  unfold encodeClassicalGate encodeQuantumGates compileGate encodeQuantumGate encodeNat
  simp only [List.cons_append, List.nil_append, List.append_assoc,
    compileStream, nextActiveMode, mapActiveSym]
  rw [compileStream_bits_in1, compileStream_bits_in2, compileStream_bits_out]
  simp [encodeQuantumGates, encodeQuantumGate, encodeNat]

theorem compileStream_encodeClassicalGates {m : Nat} (gs : List (ClassicalGate m)) :
    compileStream .idle [] (encodeClassicalGates gs) =
    encodeQuantumGates (compileGates gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hApp : ∀ (xs ys : List (QGate m)),
        encodeQuantumGates (xs ++ ys) = encodeQuantumGates xs ++ encodeQuantumGates ys := by
      intro xs ys
      induction xs with
      | nil => rfl
      | cons x xs ihx => simp [encodeQuantumGates, ihx, List.append_assoc]
    simp only [encodeClassicalGates, compileGates, hApp]
    rw [compileStream_encodeClassicalGate, ih]

theorem compileStream_encodeClassicalCircuit {n : Nat} (c : ClassicalCircuit n) :
    compileStream .idle [] (encodeClassicalCircuit c) =
    encodeQuantumCircuit (compileCircuit c) := by
  unfold encodeClassicalCircuit encodeQuantumCircuit compileCircuit
  rw [compileStream_encodeHeader, compileStream_encodeClassicalGates]

/-! ### Explicit Multi-Tape DTM Compiler -/

inductive WrapperMode where
  | active (m : StreamMode)
  | rewind
  | replay
  deriving DecidableEq

def finiteWrapperMode : Finite WrapperMode where
  card := 6
  toFin
    | .active .idle => ⟨0, by decide⟩
    | .active .in1 => ⟨1, by decide⟩
    | .active .in2 => ⟨2, by decide⟩
    | .active .out => ⟨3, by decide⟩
    | .rewind => ⟨4, by decide⟩
    | .replay => ⟨5, by decide⟩
  toFin_inj := by
    intro a b h
    cases a with
    | active ma =>
      cases b with
      | active mb =>
        cases ma <;> cases mb <;> first | rfl | exact absurd (congrArg Fin.val h) (by decide)
      | rewind => cases ma <;> exact absurd (congrArg Fin.val h) (by decide)
      | replay => cases ma <;> exact absurd (congrArg Fin.val h) (by decide)
    | rewind =>
      cases b with
      | active mb => cases mb <;> exact absurd (congrArg Fin.val h) (by decide)
      | rewind => rfl
      | replay => exact absurd (congrArg Fin.val h) (by decide)
    | replay =>
      cases b with
      | active mb => cases mb <;> exact absurd (congrArg Fin.val h) (by decide)
      | rewind => exact absurd (congrArg Fin.val h) (by decide)
      | replay => rfl

def snocTape {k : Nat} (ts : Fin (k + 1) → Tape) (t : Tape) : Fin (k + 2) → Tape :=
  fun i => if h : i.val < k + 1 then ts ⟨i.val, h⟩ else t

def snocAction {k : Nat} (acts : Fin (k + 1) → Option Bool × Dir)
    (act : Option Bool × Dir) : Fin (k + 2) → Option Bool × Dir :=
  fun i => if h : i.val < k + 1 then acts ⟨i.val, h⟩ else act

def stayActions {m : Nat} (heads : Fin m → Option Bool) : Fin m → Option Bool × Dir :=
  fun i => (heads i, .S)

theorem initialTapes_succ (k n : Nat) :
    initialTapes (k + 1) n = snocTape (initialTapes k n) Tape.blank := by
  funext i
  by_cases h : i.val < k + 1
  · simp [initialTapes, snocTape, h]
  · have hne : i.val ≠ 0 := by omega
    simp [initialTapes, snocTape, h, hne]

theorem head_init_snoc {k : Nat} (ts : Fin (k + 1) → Tape) (t : Tape) :
    (fun i : Fin (k + 1) => (snocTape ts t ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).head) =
    (fun i : Fin (k + 1) => (ts i).head) := by
  funext i
  simp [snocTape, i.isLt]

theorem head_last_snoc {k : Nat} (ts : Fin (k + 1) → Tape) (t : Tape) :
    (snocTape ts t ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).head = t.head := by
  simp [snocTape]

theorem applyAction_snoc {k : Nat} (acts : Fin (k + 1) → Option Bool × Dir)
    (act : Option Bool × Dir) (ts : Fin (k + 1) → Tape) (t : Tape) :
    (fun i : Fin (k + 2) => applyAction (snocAction acts act i) (snocTape ts t i)) =
    snocTape (fun i => applyAction (acts i) (ts i)) (applyAction act t) := by
  funext i
  by_cases h : i.val < k + 1 <;> simp [snocAction, snocTape, h]

theorem applyAction_stay_all {k : Nat} (ts : Fin (k + 1) → Tape) :
    (fun i => applyAction (stayActions (fun j => (ts j).head) i) (ts i)) = ts := by
  funext i
  exact applyAction_stay (ts i)

def activeStep {k : Nat} (M : MultiTapeDTM k) (m : StreamMode)
    (q' : M.State) (acts : Fin (k + 1) → Option Bool × Dir)
    (bufHead : Option Bool) (sym : OutSym) :
    (M.State × WrapperMode) × (Fin (k + 2) → Option Bool × Dir) × Option OutSym :=
  match m, sym with
  | .out, .bit b =>
    ((q', .active .out), snocAction acts (some b, .R), some (.bit b))
  | .out, .sep =>
    ((q', .rewind), snocAction acts (none, .L), some .sep)
  | m, s =>
    ((q', .active (nextActiveMode m s)), snocAction acts (bufHead, .S), some (mapActiveSym m s))

def compileMachine {k : Nat} (M : MultiTapeDTM k) : MultiTapeDTM (k + 1) where
  State := M.State × WrapperMode
  finiteState := Finite.prod M.finiteState finiteWrapperMode
  start := (M.start, .active .idle)
  step := fun (q, mode) heads =>
    let mHeads : Fin (k + 1) → Option Bool := fun i => heads ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let bufHead : Option Bool := heads ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    match mode with
    | .rewind =>
      match bufHead with
      | some b => some ((q, .rewind), snocAction (stayActions mHeads) (some b, .L), none)
      | none => some ((q, .replay), snocAction (stayActions mHeads) (none, .R), some .gX)
    | .replay =>
      match bufHead with
      | some b => some ((q, .replay), snocAction (stayActions mHeads) (none, .R), some (.bit b))
      | none => some ((q, .active .idle), snocAction (stayActions mHeads) (none, .S), some .sep)
    | .active m =>
      match M.step q mHeads with
      | none => none
      | some (q', acts, none) =>
        some ((q', .active m), snocAction acts (bufHead, .S), none)
      | some (q', acts, some sym) =>
        some (activeStep M m q' acts bufHead sym)

/-! ### Buffer Tape Invariants and Exact Simulation Proof -/

def bufWriting (buf : List Bool) : Tape :=
  { left := buf.reverse.map some, head := none, right := [] }

def bufRewind : List Bool → List Bool → Tape
  | [], r => { left := [], head := none, right := r.map some }
  | b :: l, r => { left := l.map some, head := some b, right := r.map some }

def bufReplay : List Bool → Tape
  | [] => Tape.blank
  | b :: r => { left := [], head := some b, right := r.map some }

theorem applyAction_bufWriting (buf : List Bool) (b : Bool) :
    applyAction (some b, .R) (bufWriting buf) = bufWriting (buf ++ [b]) := by
  simp [applyAction, Tape.move, Tape.pushBlankTrim, bufWriting, List.reverse_append]

theorem applyAction_bufWriting_left (buf : List Bool) :
    applyAction (none, .L) (bufWriting buf) = bufRewind buf.reverse [] := by
  unfold bufWriting
  cases buf.reverse <;> rfl

theorem applyAction_bufRewind_cons (b : Bool) (l r : List Bool) :
    applyAction (some b, .L) (bufRewind (b :: l) r) = bufRewind l (b :: r) := by
  cases l <;> rfl

theorem applyAction_bufRewind_nil (r : List Bool) :
    applyAction (none, .R) (bufRewind [] r) = bufReplay r := by
  cases r <;> rfl

theorem applyAction_bufReplay_cons (b : Bool) (r : List Bool) :
    applyAction (none, .R) (bufReplay (b :: r)) = bufReplay r := by
  cases r <;> rfl

theorem haltsIn_replay {k : Nat} (M : MultiTapeDTM k)
    (q : M.State) (ts : Fin (k + 1) → Tape) (t' : Nat) (tail : List OutSym)
    (hDone : HaltsIn (compileMachine M)
      ⟨(q, .active .idle), snocTape ts Tape.blank⟩ t' tail) :
    ∀ (r : List Bool),
      HaltsIn (compileMachine M)
        ⟨(q, .replay), snocTape ts (bufReplay r)⟩
        (t' + 1 + r.length)
        (r.map .bit ++ .sep :: tail) := by
  intro r
  induction r with
  | nil =>
    apply HaltsIn.step _ (q, .active .idle)
      (snocAction (stayActions (fun i => (ts i).head)) (none, .S)) (some .sep)
    · simp [compileMachine, head_init_snoc, head_last_snoc, bufReplay, Tape.blank]
    · rw [applyAction_snoc, applyAction_stay_all]
      exact hDone
  | cons b r ih =>
    apply HaltsIn.step _ (q, .replay)
      (snocAction (stayActions (fun i => (ts i).head)) (none, .R)) (some (.bit b))
    · simp [compileMachine, head_init_snoc, head_last_snoc, bufReplay]
    · rw [applyAction_snoc, applyAction_stay_all, applyAction_bufReplay_cons]
      exact ih

theorem haltsIn_rewind {k : Nat} (M : MultiTapeDTM k)
    (q : M.State) (ts : Fin (k + 1) → Tape) (t' : Nat) (tail : List OutSym)
    (hDone : HaltsIn (compileMachine M)
      ⟨(q, .active .idle), snocTape ts Tape.blank⟩ t' tail) :
    ∀ (l r : List Bool),
      HaltsIn (compileMachine M)
        ⟨(q, .rewind), snocTape ts (bufRewind l r)⟩
        (t' + 1 + (l.reverse ++ r).length + 1 + l.length)
        (.gX :: ((l.reverse ++ r).map .bit ++ .sep :: tail)) := by
  intro l
  induction l with
  | nil =>
    intro r
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
    apply HaltsIn.step _ (q, .replay)
      (snocAction (stayActions (fun i => (ts i).head)) (none, .R)) (some .gX)
    · simp [compileMachine, head_init_snoc, head_last_snoc, bufRewind]
    · rw [applyAction_snoc, applyAction_stay_all, applyAction_bufRewind_nil]
      exact haltsIn_replay M q ts t' tail hDone r
  | cons b l ih =>
    intro r
    have hrev : (b :: l).reverse ++ r = l.reverse ++ b :: r := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev]
    apply HaltsIn.step _ (q, .rewind)
      (snocAction (stayActions (fun i => (ts i).head)) (some b, .L)) none
    · simp [compileMachine, head_init_snoc, head_last_snoc, bufRewind]
    · rw [applyAction_snoc, applyAction_stay_all, applyAction_bufRewind_cons]
      exact ih (b :: r)

theorem compileMachine_sim {k : Nat} (M : MultiTapeDTM k)
    (cfg : Config M) (t : Nat) (ys : List OutSym)
    (h : HaltsIn M cfg t ys) :
    ∀ (m : StreamMode) (buf : List Bool),
      ∃ t', t' ≤ 3 * t + 2 * buf.length ∧
        HaltsIn (compileMachine M)
          ⟨(cfg.state, .active m), snocTape cfg.tapes (bufWriting buf)⟩
          t'
          (compileStream m buf ys) := by
  induction h with
  | halt cfg hStep =>
    intro m buf
    refine ⟨0, Nat.zero_le _, HaltsIn.halt _ ?_⟩
    simp [compileMachine, head_init_snoc, hStep]
  | step cfg q' acts outSym t rest hStep hRest ih =>
    intro m buf
    cases outSym with
    | none =>
      let ⟨t', ht', hSim⟩ := ih m buf
      refine ⟨t' + 1, by omega, ?_⟩
      apply HaltsIn.step _ (q', .active m)
        (snocAction acts ((bufWriting buf).head, .S)) none
      · simp [compileMachine, head_init_snoc, head_last_snoc, hStep]
      · rw [applyAction_snoc, applyAction_stay]
        exact hSim
    | some sym =>
      have passthrough :
          ∀ (m' : StreamMode) (s' : OutSym),
            activeStep M m q' acts (bufWriting buf).head sym =
              ((q', .active m'), snocAction acts ((bufWriting buf).head, .S), some s') →
            compileStream m buf (sym :: rest) = s' :: compileStream m' buf rest →
            ∃ t', t' ≤ 3 * (t + 1) + 2 * buf.length ∧
              HaltsIn (compileMachine M)
                ⟨(cfg.state, .active m), snocTape cfg.tapes (bufWriting buf)⟩
                t'
                (compileStream m buf (sym :: rest)) := by
        intro m' s' hAct hCS
        let ⟨t', ht', hSim⟩ := ih m' buf
        refine ⟨t' + 1, by omega, ?_⟩
        rw [hCS]
        apply HaltsIn.step _ (q', .active m')
          (snocAction acts ((bufWriting buf).head, .S)) (some s')
        · simp [compileMachine, head_init_snoc, head_last_snoc, hStep, hAct]
        · rw [applyAction_snoc, applyAction_stay]
          exact hSim
      cases m with
      | idle =>
        cases sym <;> exact passthrough (nextActiveMode .idle _) (mapActiveSym .idle _) rfl rfl
      | in1 =>
        cases sym <;> exact passthrough (nextActiveMode .in1 _) (mapActiveSym .in1 _) rfl rfl
      | in2 =>
        cases sym <;> exact passthrough (nextActiveMode .in2 _) (mapActiveSym .in2 _) rfl rfl
      | out =>
        cases sym with
        | bit b =>
          let ⟨t', ht', hSim⟩ := ih .out (buf ++ [b])
          have hLen : (buf ++ [b]).length = buf.length + 1 := by simp
          refine ⟨t' + 1, by omega, ?_⟩
          apply HaltsIn.step _ (q', .active .out)
            (snocAction acts (some b, .R)) (some (.bit b))
          · simp [compileMachine, activeStep, head_init_snoc, head_last_snoc, hStep]
          · rw [applyAction_snoc, applyAction_bufWriting]
            exact hSim
        | sep =>
          let ⟨t', ht', hSim⟩ := ih .idle []
          have hRew := haltsIn_rewind M q' (fun i => applyAction (acts i) (cfg.tapes i))
            t' (compileStream .idle [] rest) hSim buf.reverse []
          simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hRew
          refine ⟨(t' + 1 + buf.length + 1 + buf.length) + 1, by simp at ht'; omega, ?_⟩
          apply HaltsIn.step _ (q', .rewind)
            (snocAction acts (none, .L)) (some .sep)
          · simp [compileMachine, activeStep, head_init_snoc, head_last_snoc, hStep]
          · rw [applyAction_snoc, applyAction_bufWriting_left]
            exact hRew
        | gNand => exact passthrough .out .gNand rfl rfl
        | gX => exact passthrough .out .gX rfl rfl
        | gCNOT => exact passthrough .out .gCNOT rfl rfl
        | gToffoli => exact passthrough .out .gToffoli rfl rfl
        | gH => exact passthrough .out .gH rfl rfl

/-! ### Concrete P-Uniformity and Proof of Uniform `P ⊆ BQP` -/

def PUniformClassical (f : ClassicalFamily) : Prop :=
  PolyTimeComputable (fun n => encodeClassicalCircuit (f n))

def PUniformQuantum (f : QuantumFamily) : Prop :=
  PolyTimeComputable (fun n => encodeQuantumCircuit (f n))

theorem pUniform_compile (f : ClassicalFamily) (h : PUniformClassical f) :
    PUniformQuantum (compileFamily f) := by
  let ⟨k, M, bound, hPoly, hRun⟩ := h
  refine ⟨k + 1, compileMachine M, fun n => 3 * bound n, PolyBounded.scale 3 hPoly, ?_⟩
  intro n
  let ⟨t, ht, hHalts⟩ := hRun n
  have ⟨t', ht', hSim⟩ := compileMachine_sim M ⟨M.start, initialTapes k n⟩ t
    (encodeClassicalCircuit (f n)) hHalts .idle []
  refine ⟨t', by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at ht'; show t' ≤ 3 * bound n; omega, ?_⟩
  rw [initialTapes_succ]
  change HaltsIn (compileMachine M)
    ⟨(M.start, .active .idle), snocTape (initialTapes k n) (bufWriting [])⟩
    t' (encodeQuantumCircuit (compileCircuit (f n)))
  rw [← compileStream_encodeClassicalCircuit (f n)]
  exact hSim

def Uniformity.pUniform : Uniformity where
  classical := PUniformClassical
  quantum := PUniformQuantum
  compile_preserves := pUniform_compile

abbrev UniformP : ComplexityClass := P Uniformity.pUniform

abbrev UniformBQP : ComplexityClass := BQP Uniformity.pUniform

/-- Uniform `P ⊆ BQP`, with P-uniformity preservation proved constructively. -/
theorem uniform_p_subset_bqp : UniformP ⊆ UniformBQP :=
  p_subset_bqp Uniformity.pUniform

end PvsBQP