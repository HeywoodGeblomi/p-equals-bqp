import RMCore
import ClassicalSimulation

/-!
# Generator + counter machine compiled to one `MultiTapeDTM`

`Full M code` runs in four phases on `kf + R + 5` tapes (`kf + 1` tapes of the generator `M`,
three buffer tapes, `R + 1` unary register tapes):

1. scan the unary input on tape 0, copying `n` into register `0`;
2. rewind tape 0 (so `M` sees `initialTapes kf n`);
3. run `M`, writing each emitted symbol onto the buffer (3 bits per symbol);
4. run the counter-machine `code` with the buffer as its read-only input.

`full_haltsIn` gives the exact step count, and `polyTime_compose` packages it:
if `gen` is polynomial-time computable and a structured program maps `(n, gen n)` to `enc n` in
polynomial cost, then `enc` is polynomial-time computable.
-/

namespace PvsBQP
namespace RM

/-! ## A. Positioned tapes -/

def posTape (l : List Bool) (p : Nat) : Tape :=
  { left := (l.take p).reverse.map some, head := l[p]?, right := (l.drop (p + 1)).map some }
def leftBlank (l : List Bool) : Tape := { left := [], head := none, right := l.map some }

theorem applyAction_self (t : Tape) (d : Dir) : applyAction (t.head, d) t = Tape.move d t := by
  cases t; rfl

theorem take_rev_succ {l : List Bool} {p : Nat} (h : p < l.length) :
    (l.take (p + 1)).reverse.map some = some l[p] :: (l.take p).reverse.map some := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons]

theorem posTape_R {l : List Bool} {p : Nat} (h : p < l.length) :
    Tape.move .R (posTape l p) = posTape l (p + 1) := by
  unfold posTape
  rw [take_rev_succ h, List.getElem?_eq_getElem h]
  rcases Nat.lt_or_ge (p + 1) l.length with h1 | h1
  · rw [List.drop_eq_getElem_cons h1, List.getElem?_eq_getElem h1]; rfl
  · rw [List.drop_eq_nil_of_le h1, List.getElem?_eq_none h1,
      List.drop_eq_nil_of_le (show l.length ≤ p + 1 + 1 by omega)]; rfl

theorem posTape_L {l : List Bool} {p : Nat} (h : p < l.length) :
    Tape.move .L (posTape l (p + 1)) = posTape l p := by
  unfold posTape
  rw [take_rev_succ h, List.getElem?_eq_getElem h]
  rcases Nat.lt_or_ge (p + 1) l.length with h1 | h1
  · rw [List.drop_eq_getElem_cons h1, List.getElem?_eq_getElem h1]; rfl
  · rw [List.drop_eq_nil_of_le h1, List.getElem?_eq_none h1,
      List.drop_eq_nil_of_le (show l.length ≤ p + 1 + 1 by omega)]; rfl

theorem posTape_L0 (l : List Bool) : Tape.move .L (posTape l 0) = leftBlank l := by
  cases l <;> rfl

theorem leftBlank_R (l : List Bool) : Tape.move .R (leftBlank l) = posTape l 0 := by
  cases l <;> rfl

theorem posTape_write (l : List Bool) (b : Bool) :
    applyAction (some b, .R) (posTape l l.length) = posTape (l ++ [b]) (l.length + 1) := by
  unfold posTape
  have e1 : ((l ++ [b]).take (l.length + 1)).reverse.map some = some b :: (l.take l.length).reverse.map some := by
    rw [List.take_add_one, List.getElem?_append_right (Nat.le_refl _), List.take_append_of_le_length (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.toList, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.map_cons]
  rw [e1, List.drop_eq_nil_of_le (show l.length ≤ l.length + 1 by omega),
    List.drop_eq_nil_of_le (show (l ++ [b]).length ≤ l.length + 1 + 1 by simp),
    List.getElem?_eq_none (show (l ++ [b]).length ≤ l.length + 1 by simp)]
  rfl

theorem posTape_unary (n : Nat) : posTape (List.replicate n true) 0 = Tape.unary n := by
  cases n with
  | zero => rfl
  | succ n => simp [posTape, Tape.unary, List.map_replicate]

def regTape (v : Nat) : Tape := { left := List.replicate v (some true), head := none, right := [] }

def midTape (v : Nat) : Tape :=
  { left := List.replicate v (some true), head := some true, right := [] }

theorem regTape_inc (v : Nat) : applyAction (some true, .R) (regTape v) = regTape (v + 1) := rfl
theorem regTape_dec_zero : applyAction (none, .L) (regTape 0) = regTape 0 := rfl
theorem regTape_dec_succ (v : Nat) : applyAction (none, .L) (regTape (v + 1)) = midTape v := rfl
theorem midTape_clear (v : Nat) : applyAction (none, .S) (midTape v) = regTape v := rfl

theorem posTape_rep (v : Nat) : posTape (List.replicate v true) v = regTape v := by
  simp [posTape, regTape, List.map_replicate]

/-! ## B. Buffer encoding: 3 bits per symbol -/

def code3 : OutSym → Bool × Bool × Bool
  | .bit false => (false, false, false)
  | .bit true => (true, false, false)
  | .sep => (false, true, false)
  | .gNand => (true, true, false)
  | .gX => (false, false, true)
  | .gCNOT => (true, false, true)
  | .gToffoli => (false, true, true)
  | .gH => (true, true, true)

def dec3 : Bool → Bool → Bool → OutSym
  | false, false, false => .bit false
  | true, false, false => .bit true
  | false, true, false => .sep
  | true, true, false => .gNand
  | false, false, true => .gX
  | true, false, true => .gCNOT
  | false, true, true => .gToffoli
  | true, true, true => .gH

def codeJ (s : OutSym) (j : Fin 3) : Bool :=
  if j.val = 0 then (code3 s).1 else if j.val = 1 then (code3 s).2.1 else (code3 s).2.2

theorem dec3_code (s : OutSym) : dec3 (codeJ s 0) (codeJ s 1) (codeJ s 2) = s := by
  cases s with
  | bit b => cases b <;> rfl
  | _ => rfl

def decodeHeads (h : Fin 3 → Option Bool) : Option OutSym :=
  match h 0, h 1, h 2 with
  | some a, some b, some c => some (dec3 a b c)
  | _, _, _ => none

def bufTapes (w : List OutSym) (p : Nat) : Fin 3 → Tape :=
  fun j => posTape (w.map (fun s => codeJ s j)) p

theorem bufTapes_head (w : List OutSym) (p : Nat) (j : Fin 3) :
    (bufTapes w p j).head = (w[p]?).map (fun s => codeJ s j) := by
  simp [bufTapes, posTape]

theorem decode_bufTapes (w : List OutSym) (p : Nat) :
    decodeHeads (fun j => (bufTapes w p j).head) = w[p]? := by
  simp only [decodeHeads, bufTapes_head]
  cases w[p]? with
  | none => rfl
  | some s => simp only [Option.map_some]; rw [dec3_code]

/-! ## C. Tape layout -/

section Layout
variable {kf R : Nat}

def mT (R : Nat) (i : Fin (kf + 1)) : Fin (kf + R + 4 + 1) := ⟨i.val, by omega⟩
def bT (kf R : Nat) (j : Fin 3) : Fin (kf + R + 4 + 1) := ⟨kf + 1 + j.val, by omega⟩
def rT (kf : Nat) (r : Fin (R + 1)) : Fin (kf + R + 4 + 1) := ⟨kf + 4 + r.val, by omega⟩

def cmb {α : Type} (a : Fin (kf + 1) → α) (b : Fin 3 → α) (g : Fin (R + 1) → α) :
    Fin (kf + R + 4 + 1) → α :=
  fun i => if h : i.val < kf + 1 then a ⟨i.val, h⟩
    else if h2 : i.val < kf + 4 then b ⟨i.val - (kf + 1), by omega⟩
    else g ⟨i.val - (kf + 4), by omega⟩

@[simp] theorem cmb_mT {α : Type} (a : Fin (kf + 1) → α) (b : Fin 3 → α) (g : Fin (R + 1) → α)
    (i : Fin (kf + 1)) : cmb a b g (mT R i) = a i := by
  simp [cmb, mT, i.isLt]

@[simp] theorem cmb_bT {α : Type} (a : Fin (kf + 1) → α) (b : Fin 3 → α) (g : Fin (R + 1) → α)
    (j : Fin 3) : cmb a b g (bT kf R j) = b j := by
  have := j.isLt
  have h1 : ¬ (kf + 1 + j.val < kf + 1) := by omega
  have h2 : kf + 1 + j.val < kf + 4 := by omega
  simp only [cmb, bT, h1, h2, ↓reduceDIte]
  congr 1; ext; simp

@[simp] theorem cmb_rT {α : Type} (a : Fin (kf + 1) → α) (b : Fin 3 → α) (g : Fin (R + 1) → α)
    (r : Fin (R + 1)) : cmb a b g (rT kf r) = g r := by
  have h1 : ¬ (kf + 4 + r.val < kf + 1) := by omega
  have h2 : ¬ (kf + 4 + r.val < kf + 4) := by omega
  simp only [cmb, rT, h1, h2, ↓reduceDIte]
  congr 1; ext; simp

theorem cmb_zip {α β γ : Type} (F : α → β → γ) (a : Fin (kf + 1) → α) (b : Fin 3 → α)
    (g : Fin (R + 1) → α) (a' : Fin (kf + 1) → β) (b' : Fin 3 → β) (g' : Fin (R + 1) → β) :
    (fun i => F (cmb a b g i) (cmb a' b' g' i)) =
      cmb (fun i => F (a i) (a' i)) (fun j => F (b j) (b' j)) (fun r => F (g r) (g' r)) := by
  funext i
  simp only [cmb]
  by_cases h1 : i.val < kf + 1
  · simp [h1]
  · by_cases h2 : i.val < kf + 4 <;> simp [h1, h2]

theorem cmb_map {α β : Type} (F : α → β) (a : Fin (kf + 1) → α) (b : Fin 3 → α)
    (g : Fin (R + 1) → α) :
    (fun i => F (cmb a b g i)) = cmb (fun i => F (a i)) (fun j => F (b j)) (fun r => F (g r)) := by
  funext i
  simp only [cmb]
  by_cases h1 : i.val < kf + 1
  · simp [h1]
  · by_cases h2 : i.val < kf + 4 <;> simp [h1, h2]

theorem cmb_congr {α : Type} {a a' : Fin (kf + 1) → α} {b b' : Fin 3 → α} {g g' : Fin (R + 1) → α}
    (ha : a = a') (hb : b = b') (hg : g = g') : cmb a b g = cmb a' b' g' := by subst ha hb hg; rfl

end Layout

/-! ## D. The machine -/

inductive FSt (Q : Type) (L : Nat) where
  | scan
  | rwA
  | rwB
  | gen (q : Q)
  | rm (pc : Fin (L + 1)) (ph : Bool)

def finiteFSt {Q : Type} (fq : Finite Q) (L : Nat) : Finite (FSt Q L) where
  card := 3 + fq.card + 2 * (L + 1)
  toFin := fun s => match s with
    | .scan => ⟨0, by omega⟩
    | .rwA => ⟨1, by omega⟩
    | .rwB => ⟨2, by omega⟩
    | .gen q => ⟨3 + (fq.toFin q).val, by have := (fq.toFin q).isLt; omega⟩
    | .rm pc ph => ⟨3 + fq.card + 2 * pc.val + ph.toNat, by
        have := pc.isLt; have := Bool.toNat_le ph; omega⟩
  toFin_inj := by
    intro a b h
    have hv := congrArg Fin.val h
    cases a <;> cases b <;> dsimp only at hv
    all_goals first
      | rfl
      | omega
      | (have := (fq.toFin ‹Q›).isLt; have := Bool.toNat_le ‹Bool›; omega)
      | (congr 1; exact fq.toFin_inj _ _ (Fin.ext (by omega)))
      | (rename_i pc1 ph1 pc2 ph2
         have h1 := Bool.toNat_le ph1
         have h2 := Bool.toNat_le ph2
         have e : pc1 = pc2 := Fin.ext (by omega)
         subst e
         cases ph1 <;> cases ph2 <;> first | rfl | (simp [Bool.toNat] at hv))

def clip (L pc : Nat) : Fin (L + 1) := ⟨min pc L, by omega⟩

theorem clip_lt {L pc : Nat} (h : pc < L) : (clip L pc).val = pc := by
  simp [clip]; omega

def stay {ι : Type} (h : ι → Option Bool) : ι → Option Bool × Dir := fun i => (h i, .S)

def setA {m : Nat} (h : Fin m → Option Bool) (r : Fin m) (a : Option Bool × Dir) :
    Fin m → Option Bool × Dir :=
  fun i => if i = r then a else (h i, .S)

def moveAll {ι : Type} (h : ι → Option Bool) (d : Dir) : ι → Option Bool × Dir := fun i => (h i, d)

def bufAct (hB : Fin 3 → Option Bool) : Option OutSym → Fin 3 → Option Bool × Dir
  | none => stay hB
  | some s => fun j => (some (codeJ s j), .R)

section Machine
variable {kf R : Nat} {Q : Type} {L : Nat}

abbrev Acts (kf R : Nat) := Fin (kf + R + 4 + 1) → Option Bool × Dir

/-- One instruction step of phase 4. -/
def rmStep (L : Nat) (q : Fin (L + 1)) (ph : Bool) (hM : Fin (kf + 1) → Option Bool)
    (hB : Fin 3 → Option Bool) (hG : Fin (R + 1) → Option Bool) :
    Instr R → Option (FSt Q L × Acts kf R × Option OutSym)
  | .inc r => some (.rm (clip L (q.val + 1)) false, cmb (stay hM) (stay hB) (setA hG r (some true, .R)), none)
  | .decJZ r tgt =>
    if ph then
      match hG r with
      | none => some (.rm (clip L tgt) false, cmb (stay hM) (stay hB) (stay hG), none)
      | some _ => some (.rm (clip L (q.val + 1)) false, cmb (stay hM) (stay hB) (setA hG r (none, .S)), none)
    else some (.rm q true, cmb (stay hM) (stay hB) (setA hG r (none, .L)), none)
  | .emit s => some (.rm (clip L (q.val + 1)) false, cmb (stay hM) (stay hB) (stay hG), some s)
  | .jmp tgt => some (.rm (clip L tgt) false, cmb (stay hM) (stay hB) (stay hG), none)
  | .peekJ s tgt =>
    if decodeHeads hB = s then some (.rm (clip L tgt) false, cmb (stay hM) (stay hB) (stay hG), none)
    else some (.rm (clip L (q.val + 1)) false, cmb (stay hM) (stay hB) (stay hG), none)
  | .adv =>
    match hB 0 with
    | none => some (.rm (clip L (q.val + 1)) false, cmb (stay hM) (stay hB) (stay hG), none)
    | some _ => some (.rm (clip L (q.val + 1)) false, cmb (stay hM) (moveAll hB .R) (stay hG), none)
  | .rewind =>
    if ph then
      match hB 0 with
      | none => some (.rm (clip L (q.val + 1)) false, cmb (stay hM) (moveAll hB .R) (stay hG), none)
      | some _ => some (.rm q true, cmb (stay hM) (moveAll hB .L) (stay hG), none)
    else some (.rm q true, cmb (stay hM) (moveAll hB .L) (stay hG), none)

def act0 {m : Nat} (h : Fin (m + 1) → Option Bool) (a : Option Bool × Dir) : Fin (m + 1) → Option Bool × Dir :=
  fun i => if i.val = 0 then a else (h i, .S)

end Machine

/-- **The composed machine.** -/
def Full {kf R : Nat} (M : MultiTapeDTM kf) (code : List (Instr R)) : MultiTapeDTM (kf + R + 4) where
  State := FSt M.State code.length
  finiteState := finiteFSt M.finiteState code.length
  start := .scan
  step := fun st hd =>
    let hM : Fin (kf + 1) → Option Bool := fun i => hd (mT R i)
    let hB : Fin 3 → Option Bool := fun j => hd (bT kf R j)
    let hG : Fin (R + 1) → Option Bool := fun r => hd (rT kf r)
    match st with
    | .scan =>
      match hM 0 with
      | some true => some (.scan, cmb (act0 hM (some true, .R)) (stay hB) (act0 hG (some true, .R)), none)
      | _ => some (.rwA, cmb (stay hM) (stay hB) (stay hG), none)
    | .rwA => some (.rwB, cmb (act0 hM (hM 0, .L)) (stay hB) (stay hG), none)
    | .rwB =>
      match hM 0 with
      | none => some (.gen M.start, cmb (act0 hM (hM 0, .R)) (stay hB) (stay hG), none)
      | some _ => some (.rwB, cmb (act0 hM (hM 0, .L)) (stay hB) (stay hG), none)
    | .gen q =>
      match M.step q hM with
      | none => some (.rm (clip code.length 0) false, cmb (stay hM) (stay hB) (stay hG), none)
      | some (q', aM, o) => some (.gen q', cmb aM (bufAct hB o) (stay hG), none)
    | .rm pc ph =>
      if h : pc.val < code.length then rmStep code.length pc ph hM hB hG (code[pc.val]'h) else none

/-! ## E. TM reachability -/

inductive TMReach {k : Nat} (M : MultiTapeDTM k) : Config M → Config M → Nat → List OutSym → Prop where
  | refl (cfg : Config M) : TMReach M cfg cfg 0 []
  | step {cfg cfg' : Config M} {q' acts o t out} :
      M.step cfg.state (fun i => (cfg.tapes i).head) = some (q', acts, o) →
      TMReach M ⟨q', fun i => applyAction (acts i) (cfg.tapes i)⟩ cfg' t out →
      TMReach M cfg cfg' (t + 1) (optCons o out)

theorem TMReach.trans {k : Nat} {M : MultiTapeDTM k} {a b c : Config M} {t t' o o'}
    (h1 : TMReach M a b t o) (h2 : TMReach M b c t' o') : TMReach M a c (t + t') (o ++ o') := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [Nat.add_right_comm, optCons_append]
    exact TMReach.step hs (ih h2)

theorem TMReach.haltsIn {k : Nat} {M : MultiTapeDTM k} {a b : Config M} {t t' o o'}
    (h1 : TMReach M a b t o) (h2 : HaltsIn M b t' o') : HaltsIn M a (t + t') (o ++ o') := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [Nat.add_right_comm, optCons_append]
    have := HaltsIn.step _ _ _ _ _ _ hs (ih h2)
    cases ‹Option OutSym› <;> exact this

theorem TMReach.cast {k : Nat} {M : MultiTapeDTM k} {a b : Config M} {t t' o o'}
    (h : TMReach M a b t o) (ht : t = t') (ho : o = o') : TMReach M a b t' o' := by
  subst ht ho; exact h

/-- One step of `Full`, componentwise. -/
theorem full_step {kf R : Nat} {M : MultiTapeDTM kf} {code : List (Instr R)}
    {q q' : FSt M.State code.length} {T T' : Fin (kf + 1) → Tape} {B B' : Fin 3 → Tape}
    {G G' : Fin (R + 1) → Tape} {aM : Fin (kf + 1) → Option Bool × Dir} {aB : Fin 3 → Option Bool × Dir}
    {aG : Fin (R + 1) → Option Bool × Dir} {o : Option OutSym}
    (hs : (Full M code).step q (fun i => (cmb T B G i).head) = some (q', cmb aM aB aG, o))
    (hT : ∀ i, applyAction (aM i) (T i) = T' i) (hB : ∀ j, applyAction (aB j) (B j) = B' j)
    (hG : ∀ r, applyAction (aG r) (G r) = G' r) :
    TMReach (Full M code) ⟨q, cmb T B G⟩ ⟨q', cmb T' B' G'⟩ 1 (optCons o []) := by
  have e : (fun i => applyAction (cmb aM aB aG i) (cmb T B G i)) = cmb T' B' G' := by
    rw [cmb_zip applyAction]; exact cmb_congr (funext hT) (funext hB) (funext hG)
  have h2 : TMReach (Full M code)
      ⟨q', fun i => applyAction (cmb aM aB aG i) ((⟨q, cmb T B G⟩ : Config (Full M code)).tapes i)⟩
      ⟨q', cmb T' B' G'⟩ 0 [] := by
    show TMReach (Full M code) ⟨q', fun i => applyAction (cmb aM aB aG i) (cmb T B G i)⟩ _ 0 []
    rw [e]; exact TMReach.refl _
  exact TMReach.step hs h2

theorem stay_apply {ι : Type} (T : ι → Tape) (i : ι) :
    applyAction (stay (fun j => (T j).head) i) (T i) = T i := applyAction_stay _

/-! ## F. Phase 4: the counter machine -/

section Phase4
variable {kf R : Nat} (M : MultiTapeDTM kf) (code : List (Instr R)) (T : Fin (kf + 1) → Tape)
  (w : List OutSym)

def regTapes (ρ : Regs R) : Fin (R + 1) → Tape := fun r => regTape (ρ r)

def cfgR (ρ : Regs R) (p pc : Nat) (ph : Bool := false) : Config (Full M code) :=
  ⟨.rm (clip code.length pc) ph, cmb T (bufTapes w p) (regTapes ρ)⟩

theorem pc_lt_of_get {pc : Nat} {i : Instr R} (hi : code[pc]? = some i) : pc < code.length := by
  rcases Nat.lt_or_ge pc code.length with h' | h'
  · exact h'
  · rw [List.getElem?_eq_none h'] at hi; cases hi

theorem clip_succ {L pc : Nat} (h : pc < L) : clip L ((clip L pc).val + 1) = clip L (pc + 1) := by
  rw [clip_lt h]

theorem full_step_rm {pc : Nat} {i : Instr R} (hi : code[pc]? = some i) (ph : Bool)
    (hd : Fin (kf + R + 4 + 1) → Option Bool) :
    (Full M code).step (.rm (clip code.length pc) ph) hd =
      rmStep code.length (clip code.length pc) ph (fun i => hd (mT R i)) (fun j => hd (bT kf R j))
        (fun r => hd (rT kf r)) i := by
  have hpc := pc_lt_of_get code hi
  have hc : (clip code.length pc).val < code.length := by rw [clip_lt hpc]; exact hpc
  simp only [Full]
  simp only [hc, ↓reduceDIte]
  have : code[(clip code.length pc).val]'hc = i := by
    rw [List.getElem?_eq_getElem hpc] at hi
    simp only [clip_lt hpc] at hi ⊢
    injection hi
  rw [this]

theorem setA_apply {m : Nat} (G : Fin m → Tape) (r : Fin m) (a : Option Bool × Dir) (X : Tape)
    (hX : applyAction a (G r) = X) (i : Fin m) :
    applyAction (setA (fun j => (G j).head) r a i) (G i) = (fun j => if j = r then X else G j) i := by
  simp only [setA]
  by_cases h : i = r
  · subst h; simp [hX]
  · simp only [h, ↓reduceIte]; exact applyAction_stay _

theorem regTapes_set (ρ : Regs R) (r : Fin (R + 1)) (v : Nat) :
    (fun j => if j = r then regTape v else regTapes ρ j) = regTapes (setR ρ r v) := by
  funext j; simp only [regTapes, setR]; by_cases h : j = r <;> simp [h]

theorem sim_inc {ρ p pc r} (hi : code[pc]? = some (.inc r)) :
    TMReach (Full M code) (cfgR M code T w ρ p pc) (cfgR M code T w (setR ρ r (ρ r + 1)) p (pc + 1)) 1 [] := by
  have hpc := pc_lt_of_get code hi
  have := full_step (M := M) (code := code) (q := .rm (clip code.length pc) false)
    (T := T) (T' := T) (B := bufTapes w p) (B' := bufTapes w p) (G := regTapes ρ)
    (G' := fun j => if j = r then regTape (ρ r + 1) else regTapes ρ j)
    (aM := stay fun i => (T i).head) (aB := stay fun j => (bufTapes w p j).head)
    (aG := setA (fun j => (regTapes ρ j).head) r (some true, .R)) (o := none)
    (q' := .rm (clip code.length (pc + 1)) false)
    (by rw [full_step_rm M code hi]; simp only [rmStep, cmb_mT, cmb_bT, cmb_rT, clip_succ hpc] <;> rfl)
    (fun i => stay_apply T i) (fun j => stay_apply _ j) (setA_apply _ r _ _ (regTape_inc _))
  rw [regTapes_set] at this
  exact this

theorem sim_emit {ρ p pc s} (hi : code[pc]? = some (.emit s)) :
    TMReach (Full M code) (cfgR M code T w ρ p pc) (cfgR M code T w ρ p (pc + 1)) 1 [s] := by
  have hpc := pc_lt_of_get code hi
  exact full_step (M := M) (code := code) (T' := T) (B' := bufTapes w p) (G' := regTapes ρ)
    (aM := stay fun i => (T i).head) (aB := stay fun j => (bufTapes w p j).head)
    (aG := stay fun j => (regTapes ρ j).head) (o := some s)
    (by rw [full_step_rm M code hi]; simp only [rmStep, cmb_mT, cmb_bT, cmb_rT, clip_succ hpc] <;> rfl)
    (fun i => stay_apply T i) (fun j => stay_apply _ j) (fun j => stay_apply _ j)

theorem sim_jmp {ρ p pc tgt} (hi : code[pc]? = some (.jmp tgt)) :
    TMReach (Full M code) (cfgR M code T w ρ p pc) (cfgR M code T w ρ p tgt) 1 [] :=
  full_step (M := M) (code := code) (T' := T) (B' := bufTapes w p) (G' := regTapes ρ)
    (aM := stay fun i => (T i).head) (aB := stay fun j => (bufTapes w p j).head)
    (aG := stay fun j => (regTapes ρ j).head) (o := none)
    (by rw [full_step_rm M code hi]; simp only [rmStep, cmb_mT, cmb_bT, cmb_rT] <;> rfl)
    (fun i => stay_apply T i) (fun j => stay_apply _ j) (fun j => stay_apply _ j)

theorem sim_peek {ρ p pc s tgt pc'} (hi : code[pc]? = some (.peekJ s tgt))
    (hpc' : pc' = if w[p]? = s then tgt else pc + 1) :
    TMReach (Full M code) (cfgR M code T w ρ p pc) (cfgR M code T w ρ p pc') 1 [] := by
  have hpc := pc_lt_of_get code hi
  refine full_step (M := M) (code := code) (T' := T) (B' := bufTapes w p) (G' := regTapes ρ)
    (aM := stay fun i => (T i).head) (aB := stay fun j => (bufTapes w p j).head)
    (aG := stay fun j => (regTapes ρ j).head) (o := none) ?_
    (fun i => stay_apply T i) (fun j => stay_apply _ j) (fun j => stay_apply _ j)
  rw [full_step_rm M code hi]
  simp only [rmStep, cmb_mT, cmb_bT, cmb_rT]
  rw [decode_bufTapes]
  subst hpc'
  by_cases h : w[p]? = s
  · simp [h]; rfl
  · simp [h, clip_succ hpc]; rfl

theorem bufTapes_R {p : Nat} (h : p < w.length) (j : Fin 3) :
    applyAction (moveAll (fun j => (bufTapes w p j).head) .R j) (bufTapes w p j) = bufTapes w (p + 1) j := by
  simp only [moveAll]; rw [applyAction_self]; exact posTape_R (by simpa using h)

theorem bufTapes_L {p : Nat} (h : p < w.length) (j : Fin 3) :
    applyAction (moveAll (fun j => (bufTapes w (p + 1) j).head) .L j) (bufTapes w (p + 1) j) =
      bufTapes w p j := by
  simp only [moveAll]; rw [applyAction_self]; exact posTape_L (by simpa using h)

def blankBuf (w : List OutSym) : Fin 3 → Tape := fun j => leftBlank (w.map (fun s => codeJ s j))

theorem bufTapes_L0 (j : Fin 3) :
    applyAction (moveAll (fun j => (bufTapes w 0 j).head) .L j) (bufTapes w 0 j) = blankBuf w j := by
  simp only [moveAll]; rw [applyAction_self]; exact posTape_L0 _

theorem blankBuf_R (j : Fin 3) :
    applyAction (moveAll (fun j => (blankBuf w j).head) .R j) (blankBuf w j) = bufTapes w 0 j := by
  simp only [moveAll]; rw [applyAction_self]; exact leftBlank_R _

theorem bufTapes_head0_lt {p : Nat} (h : p < w.length) :
    (bufTapes w p 0).head = some (codeJ (w[p]'h) 0) := by
  rw [bufTapes_head, List.getElem?_eq_getElem h]; rfl

theorem bufTapes_head0_end : (bufTapes w w.length 0).head = none := by
  rw [bufTapes_head, List.getElem?_eq_none (Nat.le_refl _)]; rfl

theorem sim_adv {ρ p pc} (hp : p ≤ w.length) (hi : code[pc]? = some .adv) :
    TMReach (Full M code) (cfgR M code T w ρ p pc) (cfgR M code T w ρ (min (p + 1) w.length) (pc + 1)) 1 [] := by
  have hpc := pc_lt_of_get code hi
  rcases Nat.lt_or_ge p w.length with h | h
  · rw [show min (p + 1) w.length = p + 1 by omega]
    refine full_step (M := M) (code := code) (T' := T) (B' := bufTapes w (p + 1)) (G' := regTapes ρ)
      (aM := stay fun i => (T i).head) (aB := moveAll (fun j => (bufTapes w p j).head) .R)
      (aG := stay fun j => (regTapes ρ j).head) (o := none) ?_
      (fun i => stay_apply T i) (bufTapes_R w h) (fun j => stay_apply _ j)
    rw [full_step_rm M code hi]
    simp only [rmStep, cmb_mT, cmb_bT, cmb_rT, bufTapes_head0_lt w h, clip_succ hpc] <;> rfl
  · have hp' : p = w.length := by omega
    subst hp'
    rw [show min (w.length + 1) w.length = w.length by omega]
    refine full_step (M := M) (code := code) (T' := T) (B' := bufTapes w w.length) (G' := regTapes ρ)
      (aM := stay fun i => (T i).head) (aB := stay fun j => (bufTapes w w.length j).head)
      (aG := stay fun j => (regTapes ρ j).head) (o := none) ?_
      (fun i => stay_apply T i) (fun j => stay_apply _ j) (fun j => stay_apply _ j)
    rw [full_step_rm M code hi]
    simp only [rmStep, cmb_mT, cmb_bT, cmb_rT, bufTapes_head0_end, clip_succ hpc] <;> rfl

theorem rw_loop {ρ pc} (hi : code[pc]? = some .rewind) :
    ∀ q, q < w.length →
      TMReach (Full M code) (cfgR M code T w ρ q pc true)
        ⟨.rm (clip code.length pc) true, cmb T (blankBuf w) (regTapes ρ)⟩ (q + 1) [] := by
  intro q
  induction q with
  | zero =>
    intro h
    refine full_step (M := M) (code := code) (T' := T) (B' := blankBuf w) (G' := regTapes ρ)
      (aM := stay fun i => (T i).head) (aB := moveAll (fun j => (bufTapes w 0 j).head) .L)
      (aG := stay fun j => (regTapes ρ j).head) (o := none) ?_
      (fun i => stay_apply T i) (bufTapes_L0 w) (fun j => stay_apply _ j)
    rw [full_step_rm M code hi]
    simp only [rmStep, cmb_mT, cmb_bT, cmb_rT, bufTapes_head0_lt w h, ite_true] <;> rfl
  | succ q ih =>
    intro h
    have s1 : TMReach (Full M code) (cfgR M code T w ρ (q + 1) pc true) (cfgR M code T w ρ q pc true) 1 [] := by
      refine full_step (M := M) (code := code) (T' := T) (B' := bufTapes w q) (G' := regTapes ρ)
        (aM := stay fun i => (T i).head) (aB := moveAll (fun j => (bufTapes w (q + 1) j).head) .L)
        (aG := stay fun j => (regTapes ρ j).head) (o := none) ?_
        (fun i => stay_apply T i) (bufTapes_L w (by omega)) (fun j => stay_apply _ j)
      rw [full_step_rm M code hi]
      simp only [rmStep, cmb_mT, cmb_bT, cmb_rT, bufTapes_head0_lt w h, ite_true] <;> rfl
    exact (s1.trans (ih (by omega))).cast (by omega) rfl

theorem sim_rewind {ρ p pc} (hp : p ≤ w.length) (hi : code[pc]? = some .rewind) :
    TMReach (Full M code) (cfgR M code T w ρ p pc) (cfgR M code T w ρ 0 (pc + 1)) (p + 2) [] := by
  have hpc := pc_lt_of_get code hi
  have hfin : TMReach (Full M code) ⟨.rm (clip code.length pc) true, cmb T (blankBuf w) (regTapes ρ)⟩
      (cfgR M code T w ρ 0 (pc + 1)) 1 [] := by
    refine full_step (M := M) (code := code) (T' := T) (B' := bufTapes w 0) (G' := regTapes ρ)
      (aM := stay fun i => (T i).head) (aB := moveAll (fun j => (blankBuf w j).head) .R)
      (aG := stay fun j => (regTapes ρ j).head) (o := none) ?_
      (fun i => stay_apply T i) (blankBuf_R w) (fun j => stay_apply _ j)
    rw [full_step_rm M code hi]
    simp only [rmStep, cmb_mT, cmb_bT, cmb_rT, ite_true, clip_succ hpc] <;> rfl
  cases p with
  | zero =>
    have s1 : TMReach (Full M code) (cfgR M code T w ρ 0 pc)
        ⟨.rm (clip code.length pc) true, cmb T (blankBuf w) (regTapes ρ)⟩ 1 [] := by
      refine full_step (M := M) (code := code) (T' := T) (B' := blankBuf w) (G' := regTapes ρ)
        (aM := stay fun i => (T i).head) (aB := moveAll (fun j => (bufTapes w 0 j).head) .L)
        (aG := stay fun j => (regTapes ρ j).head) (o := none) ?_
        (fun i => stay_apply T i) (bufTapes_L0 w) (fun j => stay_apply _ j)
      rw [full_step_rm M code hi]
      simp only [rmStep, cmb_mT, cmb_bT, cmb_rT, Bool.false_eq_true, ite_false] <;> rfl
    exact s1.trans hfin
  | succ q =>
    have s1 : TMReach (Full M code) (cfgR M code T w ρ (q + 1) pc) (cfgR M code T w ρ q pc true) 1 [] := by
      refine full_step (M := M) (code := code) (T' := T) (B' := bufTapes w q) (G' := regTapes ρ)
        (aM := stay fun i => (T i).head) (aB := moveAll (fun j => (bufTapes w (q + 1) j).head) .L)
        (aG := stay fun j => (regTapes ρ j).head) (o := none) ?_
        (fun i => stay_apply T i) (bufTapes_L w (by omega)) (fun j => stay_apply _ j)
      rw [full_step_rm M code hi]
      simp only [rmStep, cmb_mT, cmb_bT, cmb_rT, Bool.false_eq_true, ite_false] <;> rfl
    exact ((s1.trans (rw_loop M code T w hi q (by omega))).trans hfin).cast (by omega) rfl

end Phase4

section Phase4b
variable {kf R : Nat} (M : MultiTapeDTM kf) (code : List (Instr R)) (T : Fin (kf + 1) → Tape)
  (w : List OutSym)

theorem sim_dec1 {ρ p pc r tgt} (hi : code[pc]? = some (.decJZ r tgt)) (X : Tape)
    (hX : applyAction (none, .L) (regTape (ρ r)) = X) :
    TMReach (Full M code) (cfgR M code T w ρ p pc)
      ⟨.rm (clip code.length pc) true, cmb T (bufTapes w p) (fun j => if j = r then X else regTapes ρ j)⟩ 1 [] :=
  full_step (M := M) (code := code) (T' := T) (B' := bufTapes w p)
    (aM := stay fun i => (T i).head) (aB := stay fun j => (bufTapes w p j).head)
    (aG := setA (fun j => (regTapes ρ j).head) r (none, .L)) (o := none)
    (by rw [full_step_rm M code hi]; simp only [rmStep, cmb_mT, cmb_bT, cmb_rT, Bool.false_eq_true, ite_false] <;> rfl)
    (fun i => stay_apply T i) (fun j => stay_apply _ j) (setA_apply _ r _ _ hX)

theorem sim_decZ {ρ p pc r tgt} (hi : code[pc]? = some (.decJZ r tgt)) (hz : ρ r = 0) :
    TMReach (Full M code) (cfgR M code T w ρ p pc) (cfgR M code T w ρ p tgt) 2 [] := by
  have s1 := sim_dec1 M code T w (ρ := ρ) (p := p) hi (regTape 0) (by rw [hz]; rfl)
  have e : (fun j => if j = r then regTape 0 else regTapes ρ j) = regTapes ρ := by
    funext j; by_cases h : j = r
    · subst h; simp [regTapes, hz]
    · simp [h]
  rw [e] at s1
  have s2 : TMReach (Full M code) ⟨.rm (clip code.length pc) true, cmb T (bufTapes w p) (regTapes ρ)⟩
      (cfgR M code T w ρ p tgt) 1 [] :=
    full_step (M := M) (code := code) (T' := T) (B' := bufTapes w p) (G' := regTapes ρ)
      (aM := stay fun i => (T i).head) (aB := stay fun j => (bufTapes w p j).head)
      (aG := stay fun j => (regTapes ρ j).head) (o := none)
      (by
        rw [full_step_rm M code hi]
        have hh : (regTapes ρ r).head = none := by simp [regTapes, hz]; rfl
        simp only [rmStep, cmb_mT, cmb_bT, cmb_rT, ite_true, hh] <;> rfl)
      (fun i => stay_apply T i) (fun j => stay_apply _ j) (fun j => stay_apply _ j)
  exact s1.trans s2

theorem sim_decS {ρ p pc r tgt v} (hi : code[pc]? = some (.decJZ r tgt)) (hv : ρ r = v + 1) :
    TMReach (Full M code) (cfgR M code T w ρ p pc) (cfgR M code T w (setR ρ r v) p (pc + 1)) 2 [] := by
  have hpc := pc_lt_of_get code hi
  have s1 := sim_dec1 M code T w (ρ := ρ) (p := p) hi (midTape v) (by rw [hv]; rfl)
  have s2 : TMReach (Full M code)
      ⟨.rm (clip code.length pc) true, cmb T (bufTapes w p) (fun j => if j = r then midTape v else regTapes ρ j)⟩
      (cfgR M code T w (setR ρ r v) p (pc + 1)) 1 [] := by
    have := full_step (M := M) (code := code) (q := .rm (clip code.length pc) true)
      (T := T) (T' := T) (B := bufTapes w p) (B' := bufTapes w p)
      (G := fun j => if j = r then midTape v else regTapes ρ j)
      (G' := fun j => if j = r then regTape v else (fun j => if j = r then midTape v else regTapes ρ j) j)
      (aM := stay fun i => (T i).head) (aB := stay fun j => (bufTapes w p j).head)
      (aG := setA (fun j => ((fun j => if j = r then midTape v else regTapes ρ j) j).head) r (none, .S))
      (o := none) (q' := .rm (clip code.length (pc + 1)) false)
      (by
        rw [full_step_rm M code hi]
        simp only [rmStep, cmb_mT, cmb_bT, cmb_rT, ite_true, clip_succ hpc]
        rfl)
      (fun i => stay_apply T i) (fun j => stay_apply _ j)
      (setA_apply _ r _ _ (by simp only [ite_true]; exact midTape_clear v))
    have e : (fun j => if j = r then regTape v else (fun j => if j = r then midTape v else regTapes ρ j) j) =
        regTapes (setR ρ r v) := by
      funext j; by_cases h : j = r
      · subst h; simp [regTapes]
      · simp [h, regTapes, setR]
    rw [e] at this
    exact this
  exact s1.trans s2

theorem step_sim {ρ p pc ρ' p' pc' c o} (hp : p ≤ w.length)
    (h : Step w code pc ρ p pc' ρ' p' c o) :
    TMReach (Full M code) (cfgR M code T w ρ p pc) (cfgR M code T w ρ' p' pc') c (optCons o []) := by
  cases h with
  | inc hi => exact sim_inc M code T w hi
  | decZ hi hz => exact sim_decZ M code T w hi hz
  | decS hi hv => exact sim_decS M code T w hi hv
  | emit hi => exact sim_emit M code T w hi
  | jmp hi => exact sim_jmp M code T w hi
  | peekY hi hs => exact sim_peek M code T w hi (by simp [hs])
  | peekN hi hs => exact sim_peek M code T w hi (by simp [hs])
  | adv hi => exact sim_adv M code T w hp hi
  | rewind hi => exact sim_rewind M code T w hp hi

theorem step_inv {ρ p pc ρ' p' pc' c o} (hp : p ≤ w.length)
    (h : Step w code pc ρ p pc' ρ' p' c o) : p' ≤ w.length := by
  cases h <;> omega

theorem reach_sim {ρ p pc ρ' p' pc' c out} (hp : p ≤ w.length)
    (h : Reach w code pc ρ p pc' ρ' p' c out) :
    TMReach (Full M code) (cfgR M code T w ρ p pc) (cfgR M code T w ρ' p' pc') c out := by
  induction h with
  | refl => exact TMReach.refl _
  | step hs _ ih =>
    have := (step_sim M code T w hp hs).trans (ih (step_inv code w hp hs))
    simpa [optCons_append] using this

theorem halt_sim {ρ p pc} (h : code.length ≤ pc) :
    HaltsIn (Full M code) (cfgR M code T w ρ p pc) 0 [] := by
  apply HaltsIn.halt
  have hc : (clip code.length pc).val = code.length := by simp [clip]; omega
  simp only [Full, cfgR]
  simp only [show ¬ ((clip code.length pc).val < code.length) by omega, ↓reduceDIte]

end Phase4b

/-! ## G. Phase 3: the generator writes the buffer -/

section Phase3
variable {kf R : Nat} (M : MultiTapeDTM kf) (code : List (Instr R))

theorem buf_write (pre : List OutSym) (s : OutSym) (j : Fin 3) :
    applyAction (some (codeJ s j), .R) (bufTapes pre pre.length j) =
      bufTapes (pre ++ [s]) (pre ++ [s]).length j := by
  simp only [bufTapes]
  have := posTape_write (pre.map (fun s => codeJ s j)) (codeJ s j)
  simp only [List.length_map] at this
  rw [this]; simp

theorem bufAct_apply (pre : List OutSym) (o : Option OutSym) (j : Fin 3) :
    applyAction (bufAct (fun j => (bufTapes pre pre.length j).head) o j) (bufTapes pre pre.length j) =
      bufTapes (pre ++ optCons o []) (pre ++ optCons o []).length j := by
  cases o with
  | none => simp only [bufAct, optCons, List.append_nil]; exact applyAction_stay _
  | some s => exact buf_write pre s j

theorem gen_sim (G : Fin (R + 1) → Tape) {cfg : Config M} {t : Nat} {out : List OutSym}
    (h : HaltsIn M cfg t out) : ∀ pre : List OutSym, ∃ T',
      TMReach (Full M code) ⟨.gen cfg.state, cmb cfg.tapes (bufTapes pre pre.length) G⟩
        ⟨.rm (clip code.length 0) false, cmb T' (bufTapes (pre ++ out) (pre ++ out).length) G⟩ (t + 1) [] := by
  induction h with
  | halt cfg hs =>
    intro pre
    refine ⟨cfg.tapes, ?_⟩
    simp only [List.append_nil]
    exact full_step (M := M) (code := code) (T' := cfg.tapes) (B' := bufTapes pre pre.length) (G' := G)
      (aM := stay fun i => (cfg.tapes i).head) (aB := stay fun j => (bufTapes pre pre.length j).head)
      (aG := stay fun j => (G j).head) (o := none)
      (by simp only [Full, cmb_mT, cmb_bT, cmb_rT, hs] <;> rfl)
      (fun i => stay_apply _ i) (fun j => stay_apply _ j) (fun j => stay_apply _ j)
  | step cfg q' acts o t rest hs _ ih =>
    intro pre
    obtain ⟨T', hT'⟩ := ih (pre ++ optCons o [])
    refine ⟨T', ?_⟩
    have s1 : TMReach (Full M code) ⟨.gen cfg.state, cmb cfg.tapes (bufTapes pre pre.length) G⟩
        ⟨.gen q', cmb (fun i => applyAction (acts i) (cfg.tapes i))
          (bufTapes (pre ++ optCons o []) (pre ++ optCons o []).length) G⟩ 1 [] :=
      full_step (M := M) (code := code) (aM := acts)
        (aB := bufAct (fun j => (bufTapes pre pre.length j).head) o)
        (aG := stay fun j => (G j).head) (o := none)
        (by simp only [Full, cmb_mT, cmb_bT, cmb_rT, hs] <;> rfl)
        (fun i => rfl) (bufAct_apply pre o) (fun j => stay_apply _ j)
    have := (s1.trans hT').cast (show 1 + (t + 1) = t + 1 + 1 by omega) rfl
    cases o with
    | none => simpa using this
    | some s => simpa using this

end Phase3

/-! ## H. Phases 1–2: copy `n` into register 0 and rewind tape 0 -/

section Phase12
variable {kf R : Nat} (M : MultiTapeDTM kf) (code : List (Instr R))

def regs0 (R n : Nat) : Regs R := fun r => if r.val = 0 then n else 0

def updM (X : Tape) : Fin (kf + 1) → Tape := fun i => if i.val = 0 then X else Tape.blank

theorem act0_apply {m : Nat} (T : Fin (m + 1) → Tape) (a : Option Bool × Dir) (X : Tape)
    (hX : applyAction a (T 0) = X) (i : Fin (m + 1)) :
    applyAction (act0 (fun j => (T j).head) a i) (T i) = (fun i => if i.val = 0 then X else T i) i := by
  by_cases h : i.val = 0
  · have : i = 0 := Fin.ext h
    subst this; simp [act0, hX]
  · simp only [act0, h, ↓reduceIte]; exact applyAction_stay _

theorem updM_upd (X Y : Tape) :
    (fun i => if i.val = 0 then X else (updM Y : Fin (kf + 1) → Tape) i) = updM X := by
  funext i; by_cases h : i.val = 0 <;> simp [updM, h]

theorem regs0_upd (a : Nat) :
    (fun r : Fin (R + 1) => if r.val = 0 then regTape (a + 1) else regTapes (regs0 R a) r) =
      regTapes (regs0 R (a + 1)) := by
  funext r; by_cases h : r.val = 0 <;> simp [regTapes, regs0, h]

def scanCfg (n a : Nat) : Config (Full M code) :=
  ⟨.scan, cmb (updM (posTape (List.replicate n true) a)) (bufTapes [] 0) (regTapes (regs0 R a))⟩

theorem rep_get {n a : Nat} (h : a < n) : (List.replicate n true)[a]? = some true := by
  simp [List.getElem?_replicate, h]

theorem scan_step {n a : Nat} (h : a < n) :
    TMReach (Full M code) (scanCfg M code n a) (scanCfg M code n (a + 1)) 1 [] := by
  have hh : ((updM (posTape (List.replicate n true) a) : Fin (kf + 1) → Tape) 0).head = some true := by
    simp only [updM, Fin.val_zero, ↓reduceIte]; exact rep_get h
  have hX : applyAction (some true, .R) ((updM (posTape (List.replicate n true) a) : Fin (kf + 1) → Tape) 0) =
      posTape (List.replicate n true) (a + 1) := by
    rw [← hh, applyAction_self]
    simp only [updM, Fin.val_zero, ↓reduceIte]
    exact posTape_R (by simpa using h)
  have := full_step (M := M) (code := code) (q := .scan) (q' := .scan)
    (aM := act0 (fun i => ((updM (posTape (List.replicate n true) a) : Fin (kf + 1) → Tape) i).head) (some true, .R))
    (aB := stay fun j => (bufTapes [] 0 j).head)
    (aG := act0 (fun r => (regTapes (regs0 R a) r).head) (some true, .R)) (o := none)
    (by simp only [Full, cmb_mT, cmb_bT, cmb_rT, hh] <;> rfl)
    (act0_apply _ _ _ hX) (fun j => stay_apply _ j)
    (act0_apply _ _ (regTape (a + 1)) (by simp [regTapes, regs0]; rfl))
  rw [updM_upd, regs0_upd] at this
  exact this

theorem scan_run (n : Nat) : ∀ a, a ≤ n →
    TMReach (Full M code) (scanCfg M code n (n - a)) (scanCfg M code n n) a [] := by
  intro a
  induction a with
  | zero => intro _; simpa using TMReach.refl (M := Full M code) (scanCfg M code n n)
  | succ a ih =>
    intro h
    have s1 := scan_step M code (n := n) (a := n - (a + 1)) (by omega)
    rw [show n - (a + 1) + 1 = n - a by omega] at s1
    exact (s1.trans (ih (by omega))).cast (by omega) rfl

/-- Configurations of the input rewind (phase 2). -/
def rwCfg (n : Nat) (st : FSt M.State code.length) (X : Tape) : Config (Full M code) :=
  ⟨st, cmb (updM X) (bufTapes [] 0) (regTapes (regs0 R n))⟩

theorem scan_end (n : Nat) :
    TMReach (Full M code) (scanCfg M code n n) (rwCfg M code n .rwA (posTape (List.replicate n true) n)) 1 [] := by
  have hh : ((updM (posTape (List.replicate n true) n) : Fin (kf + 1) → Tape) 0).head = none := by
    simp [updM, posTape]
  exact full_step (M := M) (code := code) (q := .scan) (q' := .rwA)
    (aM := stay fun i => ((updM (posTape (List.replicate n true) n) : Fin (kf + 1) → Tape) i).head)
    (aB := stay fun j => (bufTapes [] 0 j).head)
    (aG := stay fun r => (regTapes (regs0 R n) r).head) (o := none)
    (by simp only [Full, cmb_mT, cmb_bT, cmb_rT, hh] <;> rfl)
    (fun i => stay_apply _ i) (fun j => stay_apply _ j) (fun j => stay_apply _ j)

theorem rw_move (n : Nat) (st st' : FSt M.State code.length) (X Y : Tape) (d : Dir)
    (hY : Tape.move d X = Y)
    (hs : (Full M code).step st (fun i => (cmb (updM X) (bufTapes [] 0) (regTapes (regs0 R n)) i).head) =
      some (st', cmb (act0 (fun i => ((updM X : Fin (kf + 1) → Tape) i).head) (X.head, d))
        (stay fun j => (bufTapes [] 0 j).head) (stay fun r => (regTapes (regs0 R n) r).head), none)) :
    TMReach (Full M code) (rwCfg M code n st X) (rwCfg M code n st' Y) 1 [] := by
  have := full_step (M := M) (code := code) hs
    (act0_apply _ _ Y (by simp only [updM, Fin.val_zero, ↓reduceIte]; rw [applyAction_self]; exact hY))
    (fun j => stay_apply _ j) (fun j => stay_apply _ j)
  rw [updM_upd] at this
  exact this

theorem rw_loop0 (n : Nat) : ∀ q, q < n →
    TMReach (Full M code) (rwCfg M code n .rwB (posTape (List.replicate n true) q))
      (rwCfg M code n .rwB (leftBlank (List.replicate n true))) (q + 1) [] := by
  intro q
  induction q with
  | zero =>
    intro h
    apply rw_move M code n _ _ _ _ .L (posTape_L0 _)
    have hh : ((updM (posTape (List.replicate n true) 0) : Fin (kf + 1) → Tape) 0).head = some true := by
      simp only [updM, Fin.val_zero, ↓reduceIte]; exact rep_get h
    simp only [Full, cmb_mT, cmb_bT, cmb_rT, hh]
    simp only [updM, Fin.val_zero, ↓reduceIte] at hh ⊢
    rw [hh]
  | succ q ih =>
    intro h
    have s1 : TMReach (Full M code) (rwCfg M code n .rwB (posTape (List.replicate n true) (q + 1)))
        (rwCfg M code n .rwB (posTape (List.replicate n true) q)) 1 [] := by
      apply rw_move M code n _ _ _ _ .L (posTape_L (by simp; omega))
      have hh : ((updM (posTape (List.replicate n true) (q + 1)) : Fin (kf + 1) → Tape) 0).head = some true := by
        simp only [updM, Fin.val_zero, ↓reduceIte]; exact rep_get h
      simp only [Full, cmb_mT, cmb_bT, cmb_rT, hh]
      simp only [updM, Fin.val_zero, ↓reduceIte] at hh ⊢
      rw [hh]
    exact (s1.trans (ih (by omega))).cast (by omega) rfl

theorem updM_unary (n : Nat) :
    (updM (posTape (List.replicate n true) 0) : Fin (kf + 1) → Tape) = initialTapes kf n := by
  funext i; simp only [updM, initialTapes, posTape_unary]

theorem rewind0 (n : Nat) :
    TMReach (Full M code) (rwCfg M code n .rwA (posTape (List.replicate n true) n))
      ⟨.gen M.start, cmb (initialTapes kf n) (bufTapes [] 0) (regTapes (regs0 R n))⟩ (n + 2) [] := by
  have hfin : TMReach (Full M code) (rwCfg M code n .rwB (leftBlank (List.replicate n true)))
      (rwCfg M code n (.gen M.start) (posTape (List.replicate n true) 0)) 1 [] := by
    apply rw_move M code n _ _ _ _ .R (leftBlank_R _)
    simp only [Full, cmb_mT, cmb_bT, cmb_rT, updM, Fin.val_zero, ↓reduceIte]
    rfl
  have hA : ∀ Y, Tape.move .L (posTape (List.replicate n true) n) = Y →
      TMReach (Full M code) (rwCfg M code n .rwA (posTape (List.replicate n true) n))
        (rwCfg M code n .rwB Y) 1 [] := by
    intro Y hY
    apply rw_move M code n _ _ _ _ .L hY
    simp only [Full, cmb_mT, cmb_bT, cmb_rT, updM, Fin.val_zero, ↓reduceIte]
  have e : rwCfg M code n (.gen M.start) (posTape (List.replicate n true) 0) =
      ⟨.gen M.start, cmb (initialTapes kf n) (bufTapes [] 0) (regTapes (regs0 R n))⟩ := by
    simp only [rwCfg, updM_unary]
  rw [← e]
  cases n with
  | zero => exact (hA _ (posTape_L0 _)).trans hfin
  | succ m =>
    have := ((hA _ (posTape_L (by simp))).trans (rw_loop0 M code (m + 1) m (by omega))).trans hfin
    exact this.cast (by omega) rfl

theorem init_eq (n : Nat) :
    initialTapes (kf + R + 4) n = cmb (updM (posTape (List.replicate n true) 0)) (bufTapes [] 0) (regTapes (regs0 R 0)) := by
  funext i
  simp only [cmb, initialTapes, updM, posTape_unary]
  by_cases h1 : i.val < kf + 1
  · simp only [h1, ↓reduceDIte]
  · have h0 : i.val ≠ 0 := by omega
    simp only [h1, h0, ↓reduceDIte, ↓reduceIte]
    by_cases h2 : i.val < kf + 4
    · simp only [h2, ↓reduceDIte]; rfl
    · simp only [h2, ↓reduceDIte, regTapes, regs0]; split <;> rfl

end Phase12

/-! ## I. Main simulation theorem -/

/-- **Composition / simulation theorem.** If the generator `M` halts on `1^n` in `t` steps with
    output `w`, and the counter machine `code`, started with register `0 = n` and the buffer
    `w` (cursor at the end), reaches a halting `pc` with cost `c` and output `out`, then `Full M code`
    halts on `1^n` in exactly `(n + 1) + (n + 2) + (t + 1) + c` steps with output `out`. -/
theorem full_haltsIn {kf R : Nat} (M : MultiTapeDTM kf) (code : List (Instr R)) (n t : Nat)
    (w : List OutSym) (hM : HaltsIn M ⟨M.start, initialTapes kf n⟩ t w) {pc ρ p c out}
    (hR : Reach w code 0 (regs0 R n) w.length pc ρ p c out) (hpc : code.length ≤ pc) :
    HaltsIn (Full M code) ⟨(Full M code).start, initialTapes (kf + R + 4) n⟩
      ((n + 1) + (n + 2) + (t + 1) + c) out := by
  have h1 : TMReach (Full M code) ⟨(Full M code).start, initialTapes (kf + R + 4) n⟩
      (scanCfg M code n n) n [] := by
    have := scan_run M code n n (Nat.le_refl _)
    rw [Nat.sub_self] at this
    rw [init_eq]; exact this
  have h2 := (h1.trans (scan_end M code n)).trans (rewind0 M code n)
  obtain ⟨T', h3⟩ := gen_sim M code (regTapes (regs0 R n)) hM []
  simp only [List.nil_append, List.length_nil] at h3
  have h4 := reach_sim M code T' w (Nat.le_refl _) hR
  have h5 := halt_sim M code T' w (ρ := ρ) (p := p) hpc
  have := ((h2.trans h3).trans h4).haltsIn h5
  simp only [List.nil_append, List.append_nil] at this
  exact this

/-! ## J. Polynomial-time composition -/

theorem haltsIn_length {k : Nat} {M : MultiTapeDTM k} {cfg : Config M} {t : Nat} {out : List OutSym}
    (h : HaltsIn M cfg t out) : out.length ≤ t := by
  induction h with
  | halt => simp
  | step _ _ _ o _ _ _ _ ih => cases o <;> simp <;> omega

theorem PolyTimeComputable.length_bound {gen : Nat → List OutSym} (h : PolyTimeComputable gen) :
    ∃ B : Nat → Nat, PolyBounded B ∧ ∀ n, (gen n).length ≤ B n := by
  obtain ⟨k, M, bound, hb, hrun⟩ := h
  refine ⟨bound, hb, fun n => ?_⟩
  obtain ⟨t, ht, hh⟩ := hrun n
  exact Nat.le_trans (haltsIn_length hh) ht

/-- **Generator composition.** A structured program reading `gen n` (cursor at the end) with
    register `0 = n` and polynomial cost makes its output polynomial-time computable. -/
theorem polyTime_compose {R : Nat} {gen : Nat → List OutSym} (hg : PolyTimeComputable gen)
    (s : Stmt R) (enc : Nat → List OutSym) (cost : Nat → Nat) (hcost : PolyBounded cost)
    (hrun : ∀ n, ∃ ρ p c, c ≤ cost n ∧ Exec (gen n) s (regs0 R n) (gen n).length ρ p c (enc n)) :
    PolyTimeComputable enc := by
  obtain ⟨kf, M, bound, hb, hM⟩ := hg
  refine ⟨kf + R + 4, Full M (s.compile 0), fun n => (n + 1) + (n + 2) + (bound n + 1) + cost n, ?_, fun n => ?_⟩
  · have hn : PolyBounded (fun n => n) :=
      PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
    exact PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.add hn (PolyBounded.const 1))
      (PolyBounded.add hn (PolyBounded.const 2))) (PolyBounded.add hb (PolyBounded.const 1))) hcost
  · obtain ⟨t, ht, hh⟩ := hM n
    obtain ⟨ρ, p, c, hc, hE⟩ := hrun n
    refine ⟨(n + 1) + (n + 2) + (t + 1) + c, by show _ ≤ (n + 1) + (n + 2) + (bound n + 1) + cost n; omega, ?_⟩
    exact full_haltsIn M (s.compile 0) n t (gen n) hh (Stmt.reach_of_exec hE) (Nat.le_refl _)

end RM
end PvsBQP
