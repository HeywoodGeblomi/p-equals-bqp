import UniformPvsBQP

/-!
# Unary register machines compiled to `MultiTapeDTM`

A flat counter machine with `k + 1` unary registers (register `r` lives on tape `r`:
`v` ones to the left of a blank head) compiled to the repo's `MultiTapeDTM k`.
Register `0` starts with the input `n` (the machine first scans the unary input tape).
-/

namespace PvsBQP
namespace RM

/-! ## A. Flat counter machines -/

inductive Instr (k : Nat) where
  | inc (r : Fin (k + 1))
  /-- If register `r` is `0`, jump to `tgt`; otherwise decrement it and continue. -/
  | decJZ (r : Fin (k + 1)) (tgt : Nat)
  | emit (s : OutSym)
  | jmp (tgt : Nat)

abbrev Regs (k : Nat) := Fin (k + 1) → Nat

def setR {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (v : Nat) : Regs k :=
  fun i => if i = r then v else ρ i

def optCons {α : Type} : Option α → List α → List α
  | none, l => l
  | some a, l => a :: l

theorem optCons_append {α : Type} (o : Option α) (l l' : List α) :
    optCons o (l ++ l') = optCons o l ++ l' := by cases o <;> rfl

/-- One instruction; the cost is the number of TM steps it takes (`decJZ` takes two). -/
inductive Step {k : Nat} (code : List (Instr k)) :
    Nat → Regs k → Nat → Regs k → Nat → Option OutSym → Prop where
  | inc {pc ρ r} : code[pc]? = some (.inc r) → Step code pc ρ (pc + 1) (setR ρ r (ρ r + 1)) 1 none
  | decZ {pc ρ r tgt} : code[pc]? = some (.decJZ r tgt) → ρ r = 0 → Step code pc ρ tgt ρ 2 none
  | decS {pc ρ r tgt v} : code[pc]? = some (.decJZ r tgt) → ρ r = v + 1 →
      Step code pc ρ (pc + 1) (setR ρ r v) 2 none
  | emit {pc ρ s} : code[pc]? = some (.emit s) → Step code pc ρ (pc + 1) ρ 1 (some s)
  | jmp {pc ρ tgt} : code[pc]? = some (.jmp tgt) → Step code pc ρ tgt ρ 1 none

/-- Multi-step runs with accumulated cost and output. -/
inductive Reach {k : Nat} (code : List (Instr k)) :
    Nat → Regs k → Nat → Regs k → Nat → List OutSym → Prop where
  | refl (pc ρ) : Reach code pc ρ pc ρ 0 []
  | step {pc ρ pc' ρ' pc'' ρ'' c c' o out} : Step code pc ρ pc' ρ' c o →
      Reach code pc' ρ' pc'' ρ'' c' out → Reach code pc ρ pc'' ρ'' (c + c') (optCons o out)

theorem Reach.trans {k : Nat} {code : List (Instr k)} {pc ρ pc' ρ' pc'' ρ'' c c' out out'}
    (h1 : Reach code pc ρ pc' ρ' c out) (h2 : Reach code pc' ρ' pc'' ρ'' c' out') :
    Reach code pc ρ pc'' ρ'' (c + c') (out ++ out') := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [Nat.add_assoc, ← optCons_append]
    exact Reach.step hs (ih h2)

/-! ## B. Tapes for unary registers -/

def regTape (v : Nat) : Tape := { left := List.replicate v (some true), head := none, right := [] }

def midTape (v : Nat) : Tape :=
  { left := List.replicate v (some true), head := some true, right := [] }

theorem regTape_inc (v : Nat) : applyAction (some true, .R) (regTape v) = regTape (v + 1) := rfl

theorem regTape_dec_zero : applyAction (none, .L) (regTape 0) = regTape 0 := rfl

theorem regTape_dec_succ (v : Nat) : applyAction (none, .L) (regTape (v + 1)) = midTape v := rfl

theorem midTape_clear (v : Nat) : applyAction (none, .S) (midTape v) = regTape v := rfl

def scanTape (a b : Nat) : Tape :=
  { left := List.replicate a (some true), head := some true, right := List.replicate b (some true) }

theorem scanTape_succ (a b : Nat) :
    applyAction (some true, .R) (scanTape a (b + 1)) = scanTape (a + 1) b := rfl

theorem scanTape_zero (a : Nat) : applyAction (some true, .R) (scanTape a 0) = regTape (a + 1) := rfl

theorem unary_succ (n : Nat) : Tape.unary (n + 1) = scanTape 0 n := rfl

theorem regTape_zero : regTape 0 = Tape.blank := rfl

/-! ## C. The machine -/

def finFin (m : Nat) : Finite (Fin m) := ⟨m, id, fun _ _ h => h⟩

def finBool : Finite Bool :=
  ⟨2, fun b => if b then 1 else 0, by intro a b h; cases a <;> cases b <;> simp_all⟩

def clip (L pc : Nat) : Fin (L + 2) := ⟨min pc L, by omega⟩

def stayAll {k : Nat} (heads : Fin (k + 1) → Option Bool) : Fin (k + 1) → Option Bool × Dir :=
  fun i => (heads i, .S)

def actOn {k : Nat} (heads : Fin (k + 1) → Option Bool) (r : Fin (k + 1)) (a : Option Bool × Dir) :
    Fin (k + 1) → Option Bool × Dir :=
  fun i => if i = r then a else (heads i, .S)

def instrStep {k : Nat} (L : Nat) (q : Fin (L + 2)) (ph : Bool) (heads : Fin (k + 1) → Option Bool) :
    Instr k → Option ((Fin (L + 2) × Bool) × (Fin (k + 1) → Option Bool × Dir) × Option OutSym)
  | .inc r => some ((clip L (q.val + 1), false), actOn heads r (some true, .R), none)
  | .decJZ r tgt =>
    if ph then
      match heads r with
      | none => some ((clip L tgt, false), stayAll heads, none)
      | some _ => some ((clip L (q.val + 1), false), actOn heads r (none, .S), none)
    else some ((q, true), actOn heads r (none, .L), none)
  | .emit s => some ((clip L (q.val + 1), false), stayAll heads, some s)
  | .jmp tgt => some ((clip L tgt, false), stayAll heads, none)

/-- The compiled machine. State `(pc, phase)`; `pc = L + 1` is the input-scan state. -/
def toTM {k : Nat} (code : List (Instr k)) : MultiTapeDTM k where
  State := Fin (code.length + 2) × Bool
  finiteState := Finite.prod (finFin _) finBool
  start := (⟨code.length + 1, by omega⟩, false)
  step := fun ⟨q, ph⟩ heads =>
    if hq : q.val < code.length then instrStep code.length q ph heads (code[q.val]'hq)
    else if q.val = code.length + 1 then
      match heads 0 with
      | some true => some ((q, false), actOn heads 0 (some true, .R), none)
      | _ => some ((clip code.length 0, false), stayAll heads, none)
    else none

/-! ## D. TM reachability -/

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
    rw [Nat.add_right_comm, ← optCons_append]
    exact TMReach.step hs (ih h2)

theorem TMReach.haltsIn {k : Nat} {M : MultiTapeDTM k} {a b : Config M} {t t' o o'}
    (h1 : TMReach M a b t o) (h2 : HaltsIn M b t' o') : HaltsIn M a (t + t') (o ++ o') := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [Nat.add_right_comm, ← optCons_append]
    have := HaltsIn.step _ _ _ _ _ _ hs (ih h2)
    cases ‹Option OutSym› <;> exact this

theorem TMReach.single0 {k : Nat} {M : MultiTapeDTM k} {cfg cfg' : Config M} {q' acts}
    (hs : M.step cfg.state (fun i => (cfg.tapes i).head) = some (q', acts, none))
    (he : cfg' = ⟨q', fun i => applyAction (acts i) (cfg.tapes i)⟩) :
    TMReach M cfg cfg' 1 [] := by
  subst he; exact TMReach.step hs (TMReach.refl _)

theorem TMReach.single {k : Nat} {M : MultiTapeDTM k} {cfg cfg' : Config M} {q' acts o}
    (hs : M.step cfg.state (fun i => (cfg.tapes i).head) = some (q', acts, o))
    (he : cfg' = ⟨q', fun i => applyAction (acts i) (cfg.tapes i)⟩) :
    TMReach M cfg cfg' 1 (optCons o []) := by
  subst he; exact TMReach.step hs (TMReach.refl _)

/-! ## E. Simulation -/

def cfgOf {k : Nat} (code : List (Instr k)) (pc : Nat) (ρ : Regs k) : Config (toTM code) :=
  ⟨(clip code.length pc, false), fun i => regTape (ρ i)⟩

theorem regTape_head (v : Nat) : (regTape v).head = none := rfl

theorem stay_regs {k : Nat} (ρ : Regs k) :
    (fun i => applyAction (stayAll (fun j => (regTape (ρ j)).head) i) (regTape (ρ i))) =
      fun i => regTape (ρ i) := by
  funext i; exact applyAction_stay _

theorem clip_lt {L pc : Nat} (h : pc < L) : (clip L pc).val = pc := by
  simp [clip]; omega

theorem toTM_step_lt {k : Nat} (code : List (Instr k)) (q : Fin (code.length + 2)) (hq : q.val < code.length)
    {i : Instr k} (hget : code[q.val]? = some i) (ph : Bool) (heads : Fin (k + 1) → Option Bool) :
    (toTM code).step (q, ph) heads = instrStep code.length q ph heads i := by
  simp only [toTM]
  split
  · rename_i h'
    have hg : code[q.val]'h' = i := by rw [List.getElem?_eq_getElem h'] at hget; injection hget
    rw [hg]
  · omega

theorem toTM_step_pc {k : Nat} (code : List (Instr k)) {pc : Nat} (hpc : pc < code.length)
    {i : Instr k} (hget : code[pc]? = some i) (ph : Bool) (heads : Fin (k + 1) → Option Bool) :
    (toTM code).step (clip code.length pc, ph) heads = instrStep code.length (clip code.length pc) ph heads i :=
  toTM_step_lt code _ (by rw [clip_lt hpc]; exact hpc) (by rw [clip_lt hpc]; exact hget) ph heads

theorem toTM_step_scan {k : Nat} (code : List (Instr k)) (heads : Fin (k + 1) → Option Bool) :
    (toTM code).step (⟨code.length + 1, by omega⟩, false) heads =
      match heads 0 with
      | some true => some ((⟨code.length + 1, by omega⟩, false), actOn heads 0 (some true, .R), none)
      | _ => some ((clip code.length 0, false), stayAll heads, none) := by
  simp only [toTM]
  split
  · rename_i h; exact absurd h (by simp)
  · split
    · rfl
    · rename_i h; exact absurd trivial h

theorem pc_lt_of_get {k : Nat} {code : List (Instr k)} {pc : Nat} {i : Instr k}
    (hi : code[pc]? = some i) : pc < code.length := by
  rcases Nat.lt_or_ge pc code.length with h' | h'
  · exact h'
  · rw [List.getElem?_eq_none h'] at hi; cases hi

theorem clip_succ {L pc : Nat} (h : pc < L) : clip L ((clip L pc).val + 1) = clip L (pc + 1) := by
  rw [clip_lt h]

def updT {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (T : Tape) : Fin (k + 1) → Tape :=
  fun i => if i = r then T else regTape (ρ i)

theorem tapes_actOn {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (a : Option Bool × Dir) (T : Tape)
    (hT : applyAction a (regTape (ρ r)) = T) :
    (fun i => applyAction (actOn (fun j => (regTape (ρ j)).head) r a i) (regTape (ρ i))) = updT ρ r T := by
  funext i
  simp only [actOn, updT]
  by_cases hir : i = r
  · subst hir; simp [hT]
  · simp only [hir, ↓reduceIte]; exact applyAction_stay _

theorem updT_set {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (v : Nat) :
    updT ρ r (regTape v) = fun i => regTape (setR ρ r v i) := by
  funext i; simp only [updT, setR]; by_cases h : i = r <;> simp [h]

theorem updT_self {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) :
    updT ρ r (regTape (ρ r)) = fun i => regTape (ρ i) := by
  funext i; simp only [updT]; by_cases h : i = r
  · subst h; simp
  · simp [h]

theorem sim_inc {k : Nat} (code : List (Instr k)) {pc ρ r} (hi : code[pc]? = some (.inc r)) :
    TMReach (toTM code) (cfgOf code pc ρ) (cfgOf code (pc + 1) (setR ρ r (ρ r + 1))) 1 [] := by
  have hpc := pc_lt_of_get hi
  apply TMReach.single0 (toTM_step_pc code hpc hi _ _)
  simp only [cfgOf, instrStep, clip_succ hpc]
  rw [tapes_actOn ρ r _ (regTape (ρ r + 1)) rfl, updT_set]

theorem sim_emit {k : Nat} (code : List (Instr k)) {pc ρ s} (hi : code[pc]? = some (.emit s)) :
    TMReach (toTM code) (cfgOf code pc ρ) (cfgOf code (pc + 1) ρ) 1 [s] := by
  have hpc := pc_lt_of_get hi
  apply TMReach.single (o := some s) (toTM_step_pc code hpc hi _ _)
  simp only [cfgOf, instrStep, clip_succ hpc]
  rw [stay_regs]

theorem sim_jmp {k : Nat} (code : List (Instr k)) {pc ρ tgt} (hi : code[pc]? = some (.jmp tgt)) :
    TMReach (toTM code) (cfgOf code pc ρ) (cfgOf code tgt ρ) 1 [] := by
  have hpc := pc_lt_of_get hi
  apply TMReach.single0 (toTM_step_pc code hpc hi _ _)
  simp only [cfgOf, instrStep]
  rw [stay_regs]

theorem sim_dec {k : Nat} (code : List (Instr k)) {pc ρ r tgt} (hi : code[pc]? = some (.decJZ r tgt))
    (T : Tape) (hT : applyAction (none, .L) (regTape (ρ r)) = T) (pc' : Nat) (ρ' : Regs k)
    (h2 : (toTM code).step (clip code.length pc, true) (fun i => (updT ρ r T i).head) =
      some ((clip code.length pc', false), fun i => if i = r then (none, .S) else ((updT ρ r T i).head, .S), none))
    (h3 : (fun i => applyAction (if i = r then (none, .S) else ((updT ρ r T i).head, .S)) (updT ρ r T i)) =
      fun i => regTape (ρ' i)) :
    TMReach (toTM code) (cfgOf code pc ρ) (cfgOf code pc' ρ') 2 [] := by
  have hpc := pc_lt_of_get hi
  have s1 : TMReach (toTM code) (cfgOf code pc ρ) ⟨(clip code.length pc, true), updT ρ r T⟩ 1 [] := by
    apply TMReach.single0 (toTM_step_pc code hpc hi _ _)
    simp only [cfgOf, instrStep, Bool.false_eq_true, ite_false]
    rw [tapes_actOn ρ r _ T hT]
  have s2 : TMReach (toTM code) ⟨(clip code.length pc, true), updT ρ r T⟩ (cfgOf code pc' ρ') 1 [] := by
    apply TMReach.single0 h2
    simp only [cfgOf]
    rw [h3]
  exact s1.trans s2

theorem sim_decZ {k : Nat} (code : List (Instr k)) {pc ρ r tgt} (hi : code[pc]? = some (.decJZ r tgt))
    (hz : ρ r = 0) : TMReach (toTM code) (cfgOf code pc ρ) (cfgOf code tgt ρ) 2 [] := by
  have hpc := pc_lt_of_get hi
  refine sim_dec code hi (regTape 0) (by rw [hz]; rfl) tgt ρ ?_ ?_
  · rw [toTM_step_pc code hpc hi]
    have hh : (updT ρ r (regTape 0) r).head = none := by simp [updT]; rfl
    simp only [instrStep, ite_true, hh]
    congr 3
    funext i
    by_cases h : i = r
    · subst h; simp [hh, stayAll]
    · simp [h, stayAll]
  · funext i
    simp only [updT]
    by_cases h : i = r
    · subst h; simp only [ite_true, hz]; rfl
    · simp only [h, ↓reduceIte]; exact applyAction_stay _

theorem sim_decS {k : Nat} (code : List (Instr k)) {pc ρ r tgt v}
    (hi : code[pc]? = some (.decJZ r tgt)) (hv : ρ r = v + 1) :
    TMReach (toTM code) (cfgOf code pc ρ) (cfgOf code (pc + 1) (setR ρ r v)) 2 [] := by
  have hpc := pc_lt_of_get hi
  refine sim_dec code hi (midTape v) (by rw [hv]; rfl) (pc + 1) (setR ρ r v) ?_ ?_
  · rw [toTM_step_pc code hpc hi]
    have hh : (updT ρ r (midTape v) r).head = some true := by simp [updT]; rfl
    simp only [instrStep, ite_true, hh, clip_succ hpc]
    rfl
  · funext i
    simp only [updT, setR]
    by_cases h : i = r
    · subst h; simp only [ite_true]; rfl
    · simp only [h, ↓reduceIte]; exact applyAction_stay _

theorem step_sim {k : Nat} (code : List (Instr k)) {pc ρ pc' ρ' c o}
    (h : Step code pc ρ pc' ρ' c o) :
    TMReach (toTM code) (cfgOf code pc ρ) (cfgOf code pc' ρ') c (optCons o []) := by
  cases h with
  | inc hi => exact sim_inc code hi
  | decZ hi hz => exact sim_decZ code hi hz
  | decS hi hv => exact sim_decS code hi hv
  | emit hi => exact sim_emit code hi
  | jmp hi => exact sim_jmp code hi

theorem reach_sim {k : Nat} (code : List (Instr k)) {pc ρ pc' ρ' c out}
    (h : Reach code pc ρ pc' ρ' c out) :
    TMReach (toTM code) (cfgOf code pc ρ) (cfgOf code pc' ρ') c out := by
  induction h with
  | refl => exact TMReach.refl _
  | step hs _ ih =>
    have := (step_sim code hs).trans ih
    cases ‹Option OutSym› <;> simpa [optCons] using this

theorem halt_sim {k : Nat} (code : List (Instr k)) {pc : Nat} (ρ : Regs k) (h : code.length ≤ pc) :
    HaltsIn (toTM code) (cfgOf code pc ρ) 0 [] := by
  apply HaltsIn.halt
  have hc : (clip code.length pc).val = code.length := by simp [clip]; omega
  simp only [toTM, cfgOf]
  split
  · omega
  · split
    · omega
    · rfl

/-! ## F. Input scan -/

def regs0 (k n : Nat) : Regs k := fun i => if i.val = 0 then n else 0

def scanCfg {k : Nat} (code : List (Instr k)) (T : Tape) : Config (toTM code) :=
  ⟨(⟨code.length + 1, by omega⟩, false), fun i => if i.val = 0 then T else regTape 0⟩

theorem scan_step {k : Nat} (code : List (Instr k)) (T T' : Tape) (hT : T.head = some true)
    (hT' : applyAction (some true, .R) T = T') :
    TMReach (toTM code) (scanCfg code T) (scanCfg code T') 1 [] := by
  apply TMReach.single0 (cfg := scanCfg code T)
  · show (toTM code).step (⟨code.length + 1, by omega⟩, false) _ = _
    rw [toTM_step_scan]
    simp only [scanCfg, Fin.val_zero, ite_true, hT]
    rfl
  · simp only [scanCfg]
    congr 1
    funext i
    simp only [actOn]
    by_cases hi : i = 0
    · subst hi; simp [hT']
    · have hv : i.val ≠ 0 := fun e => hi (Fin.ext e)
      simp only [hi, hv, ↓reduceIte]; exact (applyAction_stay _).symm

theorem scan_steps {k : Nat} (code : List (Instr k)) :
    ∀ b a, TMReach (toTM code) (scanCfg code (scanTape a b)) (scanCfg code (regTape (a + b + 1)))
      (b + 1) [] := by
  intro b
  induction b with
  | zero => intro a; exact scan_step code _ _ rfl (scanTape_zero a)
  | succ b ih =>
    intro a
    have := (scan_step code _ _ rfl (scanTape_succ a b)).trans (ih (a + 1))
    rw [show a + 1 + b + 1 = a + (b + 1) + 1 by omega, show 1 + (b + 1) = b + 1 + 1 by omega] at this
    exact this

theorem scan_done {k : Nat} (code : List (Instr k)) (n : Nat) :
    TMReach (toTM code) (scanCfg code (regTape n)) (cfgOf code 0 (regs0 k n)) 1 [] := by
  apply TMReach.single0 (cfg := scanCfg code (regTape n))
  · show (toTM code).step (⟨code.length + 1, by omega⟩, false) _ = _
    rw [toTM_step_scan]
    simp only [scanCfg, Fin.val_zero, ite_true, regTape_head]
    rfl
  · simp only [cfgOf, scanCfg]
    congr 1
    funext i
    simp only [stayAll, regs0]
    by_cases hi : i.val = 0
    · simp only [hi, ite_true]; exact (applyAction_stay _).symm
    · simp only [hi, ite_false]; exact (applyAction_stay _).symm

theorem init_sim {k : Nat} (code : List (Instr k)) (n : Nat) :
    TMReach (toTM code) ⟨(toTM code).start, initialTapes k n⟩ (cfgOf code 0 (regs0 k n)) (n + 1) [] := by
  have hstart : (⟨(toTM code).start, initialTapes k n⟩ : Config (toTM code)) =
      scanCfg code (Tape.unary n) := by
    simp only [scanCfg, initialTapes]
    rfl
  rw [hstart]
  cases n with
  | zero => exact scan_done code 0
  | succ n =>
    rw [unary_succ]
    have := (scan_steps code n 0).trans (scan_done code (0 + n + 1))
    rw [show 0 + n + 1 = n + 1 by omega] at this
    simpa using this

/-! ## G. Main simulation theorem -/

/-- **Simulation theorem.** A counter-machine run from `pc = 0` with register `0 = n` that
    reaches a halting `pc` with cost `c` and output `out` is a `MultiTapeDTM` run of exactly
    `n + 1 + c` steps with the same output. -/
theorem toTM_haltsIn {k : Nat} (code : List (Instr k)) (n : Nat) {pc ρ c out}
    (h : Reach code 0 (regs0 k n) pc ρ c out) (hpc : code.length ≤ pc) :
    HaltsIn (toTM code) ⟨(toTM code).start, initialTapes k n⟩ (n + 1 + c) out := by
  have := ((init_sim code n).trans (reach_sim code h)).haltsIn (halt_sim code ρ hpc)
  simpa using this

theorem polyTime_of_code {k : Nat} (code : List (Instr k)) (enc : Nat → List OutSym)
    (cost : Nat → Nat) (hcost : PolyBounded cost)
    (hrun : ∀ n, ∃ pc ρ c, code.length ≤ pc ∧ c ≤ cost n ∧ Reach code 0 (regs0 k n) pc ρ c (enc n)) :
    PolyTimeComputable enc := by
  refine ⟨k, toTM code, fun n => n + 1 + cost n, ?_, fun n => ?_⟩
  · obtain ⟨a, b, hab⟩ := hcost
    refine ⟨a + 2, b + 1, fun n => ?_⟩
    have h1 := hab n
    have h2 : (n + 1) ^ b ≤ (n + 1) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n + 1 ≤ (n + 1) ^ (b + 1) := by
      have : 1 ≤ (n + 1) ^ b := Nat.one_le_pow _ _ (by omega)
      rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left _ this
    have h4 := Nat.mul_le_mul_left a h2
    show n + 1 + cost n ≤ (a + 2) * (n + 1) ^ (b + 1)
    rw [Nat.add_mul]
    generalize (n + 1) ^ (b + 1) = X at h2 h3 h4 ⊢
    generalize (n + 1) ^ b = Y at h1 h2 h4
    generalize a * Y = aY at h1 h4
    generalize a * X = aX at h4 ⊢
    omega
  · obtain ⟨pc, ρ, c, hpc, hc, hr⟩ := hrun n
    exact ⟨n + 1 + c, by show n + 1 + c ≤ n + 1 + cost n; omega, toTM_haltsIn code n hr hpc⟩


/-! ## H. Structured programs -/

inductive Stmt (k : Nat) where
  | skip
  | inc (r : Fin (k + 1))
  /-- Decrement (saturating at `0`). -/
  | dec (r : Fin (k + 1))
  | emit (s : OutSym)
  | seq (a b : Stmt k)
  /-- `while r ≠ 0 do body` -/
  | whileNZ (r : Fin (k + 1)) (body : Stmt k)

/-- Big-step semantics with cost (= flat-machine cost of the compiled code) and output. -/
inductive Exec {k : Nat} : Stmt k → Regs k → Regs k → Nat → List OutSym → Prop where
  | skip (ρ) : Exec .skip ρ ρ 0 []
  | inc (r ρ) : Exec (.inc r) ρ (setR ρ r (ρ r + 1)) 1 []
  | dec (r ρ) : Exec (.dec r) ρ (setR ρ r (ρ r - 1)) 2 []
  | emit (s ρ) : Exec (.emit s) ρ ρ 1 [s]
  | seq {a b ρ ρ1 ρ2 c1 c2 o1 o2} : Exec a ρ ρ1 c1 o1 → Exec b ρ1 ρ2 c2 o2 →
      Exec (.seq a b) ρ ρ2 (c1 + c2) (o1 ++ o2)
  | whileZ {r body ρ} : ρ r = 0 → Exec (.whileNZ r body) ρ ρ 2 []
  | whileS {r body ρ ρ1 ρ2 c1 c2 o1 o2} : ρ r ≠ 0 → Exec body ρ ρ1 c1 o1 →
      Exec (.whileNZ r body) ρ1 ρ2 c2 o2 → Exec (.whileNZ r body) ρ ρ2 (c1 + c2 + 4) (o1 ++ o2)

def Stmt.len {k : Nat} : Stmt k → Nat
  | .skip => 0
  | .inc _ => 1
  | .dec _ => 1
  | .emit _ => 1
  | .seq a b => a.len + b.len
  | .whileNZ _ body => body.len + 3

def Stmt.compile {k : Nat} : Stmt k → Nat → List (Instr k)
  | .skip, _ => []
  | .inc r, _ => [.inc r]
  | .dec r, base => [.decJZ r (base + 1)]
  | .emit s, _ => [.emit s]
  | .seq a b, base => a.compile base ++ b.compile (base + a.len)
  | .whileNZ r body, base =>
    .decJZ r (base + body.len + 3) :: .inc r :: (body.compile (base + 2) ++ [.jmp base])

theorem Stmt.compile_length {k : Nat} (s : Stmt k) : ∀ base, (s.compile base).length = s.len := by
  induction s with
  | skip => intro; rfl
  | inc => intro; rfl
  | dec => intro; rfl
  | emit => intro; rfl
  | seq a b iha ihb => intro base; simp [Stmt.compile, Stmt.len, iha, ihb]
  | whileNZ r body ih => intro base; simp [Stmt.compile, Stmt.len, ih]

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

theorem setR_same {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (v : Nat) : setR ρ r v r = v := by
  simp [setR]

theorem Reach.single {k : Nat} {code : List (Instr k)} {pc ρ pc' ρ' c o}
    (h : Step code pc ρ pc' ρ' c o) : Reach code pc ρ pc' ρ' c (optCons o []) := by
  have := Reach.step h (Reach.refl pc' ρ')
  simpa using this

/-- **Compilation correctness** for structured programs. -/
theorem Stmt.compile_correct {k : Nat} {s : Stmt k} {ρ ρ' c out} (h : Exec s ρ ρ' c out) :
    ∀ (code : List (Instr k)) (base : Nat), At code base (s.compile base) →
      Reach code base ρ (base + s.len) ρ' c out := by
  induction h with
  | skip ρ => intro code base _; simpa [Stmt.len] using Reach.refl (code := code) base ρ
  | inc r ρ =>
    intro code base hA
    exact Reach.single (Step.inc (hA.cons).1)
  | dec r ρ =>
    intro code base hA
    have hi := (hA.cons).1
    rcases Nat.eq_zero_or_pos (ρ r) with hz | hz
    · have := Reach.single (Step.decZ (code := code) (ρ := ρ) hi hz)
      have e : setR ρ r (ρ r - 1) = ρ := by
        rw [hz]; have := setR_self ρ r; rw [hz] at this; exact this
      rw [e]; exact this
    · obtain ⟨v, hv⟩ : ∃ v, ρ r = v + 1 := ⟨ρ r - 1, by omega⟩
      have := Reach.single (Step.decS (code := code) hi hv)
      rw [show ρ r - 1 = v by omega]
      exact this
  | emit s ρ =>
    intro code base hA
    exact Reach.single (Step.emit (hA.cons).1)
  | @seq a b ρ ρ1 ρ2 c1 c2 o1 o2 _ _ iha ihb =>
    intro code base hA
    have hA1 := hA.append_left
    have hA2 := hA.append_right
    rw [Stmt.compile_length] at hA2
    have := (iha code base hA1).trans (ihb code (base + a.len) hA2)
    simpa [Stmt.len, Nat.add_assoc] using this
  | @whileZ r body ρ hz =>
    intro code base hA
    have hi := (hA.cons).1
    have := Reach.single (Step.decZ (code := code) (ρ := ρ) hi hz)
    simpa [Stmt.len, Nat.add_assoc, optCons] using this
  | @whileS r body ρ ρ1 ρ2 c1 c2 o1 o2 hnz _ _ ihb ihw =>
    intro code base hA
    obtain ⟨hi1, hA'⟩ := hA.cons
    obtain ⟨hi2, hA''⟩ := hA'.cons
    have hAb := hA''.append_left
    have hAj := hA''.append_right
    rw [Stmt.compile_length] at hAj
    obtain ⟨v, hv⟩ : ∃ v, ρ r = v + 1 := ⟨ρ r - 1, by omega⟩
    have s1 := Reach.single (Step.decS (code := code) hi1 hv)
    have s2 := Reach.single (Step.inc (code := code) (ρ := setR ρ r v) hi2)
    rw [setR_same, setR_setR, ← hv, setR_self] at s2
    have s3 := ihb code (base + 1 + 1) hAb
    have s4 := Reach.single (Step.jmp (code := code) (ρ := ρ1) ((hAj.cons).1))
    have s5 := ihw code base hA
    have := (((s1.trans s2).trans s3).trans s4).trans s5
    simp only [optCons, List.nil_append, List.append_nil] at this
    rw [show 2 + 1 + c1 + 1 + c2 = c1 + c2 + 4 by omega] at this
    exact this

/-- **Structured programs with polynomial cost are polynomial-time computable.** -/
theorem polyTime_of_stmt {k : Nat} (s : Stmt k) (enc : Nat → List OutSym)
    (cost : Nat → Nat) (hcost : PolyBounded cost)
    (hrun : ∀ n, ∃ ρ c, c ≤ cost n ∧ Exec s (regs0 k n) ρ c (enc n)) :
    PolyTimeComputable enc := by
  refine polyTime_of_code (s.compile 0) enc cost hcost (fun n => ?_)
  obtain ⟨ρ, c, hc, hE⟩ := hrun n
  refine ⟨0 + s.len, ρ, c, by rw [Stmt.compile_length]; omega, hc, ?_⟩
  exact Stmt.compile_correct hE (s.compile 0) 0 (fun i h => by simp)

end RM
end PvsBQP
