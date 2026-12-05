import Properties

/-!
# Deferred measurement for `QState`

Gates that never *target* a set of wires `W` (they may use wires of `W` as controls)
commute with projecting the state onto any fixed computational-basis value of `W`.
Consequently the final acceptance weight is the sum over all values `v` of `W` of the
acceptance weight obtained by running the same gates on the branch `proj_v s`, and the
unnormalized squared norm splits the same way.
-/

namespace PvsBQP

/-! ### Basic structure on `QState` -/

theorem QState.ext' {m : Nat} {s t : QState m}
    (hamp : ∀ bs, s.amp bs = t.amp bs) (hh : s.hadamards = t.hadamards) : s = t := by
  cases s; cases t
  simp only at hamp hh
  subst hh
  simp only [QState.mk.injEq, and_true]
  exact funext hamp

/-- Pointwise sum (the `hadamards` scale is taken from the first state). -/
def QState.add {m : Nat} (s t : QState m) : QState m where
  amp := fun bs => s.amp bs + t.amp bs
  hadamards := s.hadamards

/-- Pointwise integer scalar multiple. -/
def QState.smul {m : Nat} (k : Int) (s : QState m) : QState m where
  amp := fun bs => k * s.amp bs
  hadamards := s.hadamards

/-- The wire a gate writes to. -/
def QGate.target {m : Nat} : QGate m → Fin m
  | .x t => t
  | .cnot _ t _ => t
  | .toffoli _ _ t _ _ => t
  | .h t => t

/-- Number of Hadamard gates in a list. -/
def hCount {m : Nat} : List (QGate m) → Nat
  | [] => 0
  | .h _ :: gs => hCount gs + 1
  | _ :: gs => hCount gs

/-! ### Linearity -/

theorem applyQGate_add {m : Nat} (g : QGate m) (s t : QState m) :
    applyQGate g (s.add t) = (applyQGate g s).add (applyQGate g t) := by
  apply QState.ext'
  · intro bs
    cases g <;> simp only [applyQGate, QState.add]
    · split <;> rfl
    · split <;> rfl
    · split <;> omega
  · cases g <;> rfl

theorem applyQGate_smul {m : Nat} (g : QGate m) (k : Int) (s : QState m) :
    applyQGate g (s.smul k) = (applyQGate g s).smul k := by
  apply QState.ext'
  · intro bs
    cases g <;> simp only [applyQGate, QState.smul]
    · split <;> rfl
    · split <;> rfl
    · split
      · rw [Int.mul_sub]
      · rw [Int.mul_add]
  · cases g <;> rfl

theorem evalQGates_add {m : Nat} (gs : List (QGate m)) :
    ∀ (s t : QState m), evalQGates gs (s.add t) = (evalQGates gs s).add (evalQGates gs t) := by
  induction gs with
  | nil => intro s t; rfl
  | cons g gs ih =>
    intro s t
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    rw [applyQGate_add]
    exact ih _ _

theorem evalQGates_smul {m : Nat} (gs : List (QGate m)) (k : Int) :
    ∀ (s : QState m), evalQGates gs (s.smul k) = (evalQGates gs s).smul k := by
  induction gs with
  | nil => intro s; rfl
  | cons g gs ih =>
    intro s
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    rw [applyQGate_smul]
    exact ih _

/-! ### Branch projection -/

/-- Restrict a state to the basis states satisfying `P` (amplitudes elsewhere set to 0). -/
def proj {m : Nat} (P : Bits m → Bool) (s : QState m) : QState m where
  amp := fun bs => if P bs then s.amp bs else 0
  hadamards := s.hadamards

/-- `P` does not depend on wire `t`. -/
def WireIndep {m : Nat} (P : Bits m → Bool) (t : Fin m) : Prop :=
  ∀ bs b, P (bs.set t b) = P bs

/-- Every gate in `gs` targets a wire that `P` does not depend on. -/
def Respects {m : Nat} (gs : List (QGate m)) (P : Bits m → Bool) : Prop :=
  ∀ g ∈ gs, WireIndep P g.target

/-- Predicate "wire `w` holds `b`". -/
def wireIs {m : Nat} (w : Fin m) (b : Bool) : Bits m → Bool :=
  fun bs => bs.get w == b

theorem wireIs_indep {m : Nat} {w t : Fin m} (h : t ≠ w) (b : Bool) :
    WireIndep (wireIs w b) t := by
  intro bs v
  simp only [wireIs, Bits.get_set_ne bs h v]

theorem WireIndep.and {m : Nat} {P Q : Bits m → Bool} {t : Fin m}
    (hP : WireIndep P t) (hQ : WireIndep Q t) : WireIndep (fun bs => P bs && Q bs) t := by
  intro bs v
  simp only [hP bs v, hQ bs v]

theorem WireIndep.flip {m : Nat} {P : Bits m → Bool} {t : Fin m} (hP : WireIndep P t)
    (bs : Bits m) : P (bs.flip t) = P bs :=
  hP bs _

/-- (a) A gate whose target `P` ignores commutes with projection onto `P`. -/
theorem applyQGate_proj {m : Nat} (g : QGate m) (P : Bits m → Bool) (s : QState m)
    (hP : WireIndep P g.target) :
    applyQGate g (proj P s) = proj P (applyQGate g s) := by
  apply QState.ext'
  · intro bs
    cases g with
    | x t =>
      simp only [applyQGate, proj, QGate.target] at hP ⊢
      rw [hP.flip bs]
    | cnot c t _ =>
      simp only [applyQGate, proj, QGate.target] at hP ⊢
      rw [hP.flip bs]
      split <;> rfl
    | toffoli c1 c2 t _ _ =>
      simp only [applyQGate, proj, QGate.target] at hP ⊢
      rw [hP.flip bs]
      split <;> rfl
    | h t =>
      simp only [applyQGate, proj, QGate.target] at hP ⊢
      rw [hP bs false, hP bs true]
      split <;> split <;> omega
  · cases g <;> rfl

/-- (b) A gate list that respects `P` commutes with projection onto `P`. -/
theorem evalQGates_proj {m : Nat} (gs : List (QGate m)) (P : Bits m → Bool)
    (hgs : Respects gs P) :
    ∀ (s : QState m), evalQGates gs (proj P s) = proj P (evalQGates gs s) := by
  induction gs with
  | nil => intro s; rfl
  | cons g gs ih =>
    intro s
    have hg : WireIndep P g.target := hgs g (List.mem_cons_self ..)
    have hrest : Respects gs P := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    rw [applyQGate_proj g P s hg]
    exact ih hrest _

/-! ### Weight additivity over disjoint supports -/

/-- Generic weighted sum of a state; `f bs 0 = 0` makes it additive over disjoint supports. -/
def weightBy {m : Nat} (f : Bits m → Int → Nat) (s : QState m) : Nat :=
  sumOver m (fun bs => f bs (s.amp bs))

theorem acceptWeight_eq_weightBy {m : Nat} (s : QState m) (out : Fin m) :
    acceptWeight s out = weightBy (fun bs a => if bs.get out then a.natAbs ^ 2 else 0) s := rfl

theorem stateNormSq_eq_weightBy {m : Nat} (s : QState m) :
    stateNormSq s = weightBy (fun _ a => a.natAbs ^ 2) s := rfl

/-- Splitting a projection by a further predicate `R` and its negation. -/
theorem weightBy_proj_split {m : Nat} (f : Bits m → Int → Nat) (hf : ∀ bs, f bs 0 = 0)
    (Q R : Bits m → Bool) (s : QState m) :
    weightBy f (proj Q s) =
      weightBy f (proj (fun bs => Q bs && R bs) s) +
        weightBy f (proj (fun bs => Q bs && !R bs) s) := by
  unfold weightBy
  rw [← sumOver_add]
  apply sumOver_congr
  intro bs
  simp only [proj]
  by_cases hq : Q bs = true <;> by_cases hr : R bs = true <;> simp [hq, hr, hf]

theorem proj_true {m : Nat} (s : QState m) : proj (fun _ => true) s = s :=
  QState.ext' (fun _ => rfl) rfl

/-- Sum of `F` over all `2^|W|` assignments of the wires in `W`, refining a base predicate `P`. -/
def sumBranches {m : Nat} : List (Fin m) → (Bits m → Bool) → ((Bits m → Bool) → Nat) → Nat
  | [], P, F => F P
  | w :: W, P, F =>
    sumBranches W (fun bs => P bs && wireIs w false bs) F +
      sumBranches W (fun bs => P bs && wireIs w true bs) F

theorem not_wireIs_false {m : Nat} (w : Fin m) (bs : Bits m) :
    (!wireIs w false bs) = wireIs w true bs := by
  simp only [wireIs]
  cases bs.get w <;> rfl

/-- Any `F` that splits along each wire of `W` equals its sum over all branches. -/
theorem sumBranches_eq {m : Nat} {W₀ : List (Fin m)} (F : (Bits m → Bool) → Nat)
    (Good : (Bits m → Bool) → Prop)
    (hsplit : ∀ P w, Good P → w ∈ W₀ →
      F P = F (fun bs => P bs && wireIs w false bs) + F (fun bs => P bs && wireIs w true bs))
    (hgood : ∀ P w b, Good P → w ∈ W₀ → Good (fun bs => P bs && wireIs w b bs)) :
    ∀ (W : List (Fin m)), (∀ w ∈ W, w ∈ W₀) → ∀ P, Good P → sumBranches W P F = F P := by
  intro W
  induction W with
  | nil => intro _ P _; rfl
  | cons w W ih =>
    intro hW P hP
    have hw : w ∈ W₀ := hW w (List.mem_cons_self ..)
    have hW' : ∀ w' ∈ W, w' ∈ W₀ := fun w' h => hW w' (List.mem_cons_of_mem _ h)
    simp only [sumBranches]
    rw [ih hW' _ (hgood P w false hP hw), ih hW' _ (hgood P w true hP hw)]
    exact (hsplit P w hP hw).symm

/-! ### Deferred measurement: (c) acceptance and (d) norms -/

/-- Gates never target any wire in `W`. -/
def ControlOnly {m : Nat} (gs : List (QGate m)) (W : List (Fin m)) : Prop :=
  ∀ g ∈ gs, ∀ w ∈ W, g.target ≠ w

theorem controlOnly_respects {m : Nat} {gs : List (QGate m)} {W : List (Fin m)}
    (h : ControlOnly gs W) {P : Bits m → Bool} (hP : Respects gs P) {w : Fin m} (hw : w ∈ W)
    (b : Bool) : Respects gs (fun bs => P bs && wireIs w b bs) :=
  fun g hg => (hP g hg).and (wireIs_indep (h g hg w hw) b)

/-- One-step split of the post-circuit weight of a branch along wire `w`. -/
theorem weightBy_eval_split {m : Nat} (f : Bits m → Int → Nat) (hf : ∀ bs, f bs 0 = 0)
    (gs : List (QGate m)) (s : QState m) (P : Bits m → Bool) (w : Fin m)
    (hP : Respects gs P) (hw : ∀ g ∈ gs, g.target ≠ w) :
    weightBy f (evalQGates gs (proj P s)) =
      weightBy f (evalQGates gs (proj (fun bs => P bs && wireIs w false bs) s)) +
        weightBy f (evalQGates gs (proj (fun bs => P bs && wireIs w true bs) s)) := by
  have hF := fun b => fun g hg => (hP g hg).and (wireIs_indep (hw g hg) b)
  rw [evalQGates_proj gs P hP, evalQGates_proj gs _ (hF false), evalQGates_proj gs _ (hF true)]
  rw [weightBy_proj_split f hf P (wireIs w false)]
  have : (fun bs => P bs && !wireIs w false bs) = (fun bs => P bs && wireIs w true bs) := by
    funext bs; rw [not_wireIs_false]
  rw [this]

/-- General deferred-measurement decomposition for any weight with `f bs 0 = 0`. -/
theorem weightBy_eval_eq_sumBranches {m : Nat} (f : Bits m → Int → Nat) (hf : ∀ bs, f bs 0 = 0)
    (gs : List (QGate m)) (W : List (Fin m)) (hW : ControlOnly gs W) (s : QState m) :
    weightBy f (evalQGates gs s) =
      sumBranches W (fun _ => true) (fun P => weightBy f (evalQGates gs (proj P s))) := by
  have key := sumBranches_eq (W₀ := W) (fun P => weightBy f (evalQGates gs (proj P s)))
    (Respects gs)
    (fun P w hP hw => weightBy_eval_split f hf gs s P w hP (fun g hg => hW g hg w hw))
    (fun P w b hP hw => controlOnly_respects hW hP hw b)
    W (fun _ h => h) (fun _ => true) (fun _ _ _ _ => rfl)
  rw [key, proj_true]

/-- (c) Deferred measurement of `W`: if `gs` only uses wires of `W` as controls, the final
    acceptance weight is the sum, over all `2^|W|` computational-basis values of `W`, of the
    acceptance weight of the same circuit run on that branch. -/
theorem acceptWeight_eval_eq_sumBranches {m : Nat} (gs : List (QGate m)) (W : List (Fin m))
    (hW : ControlOnly gs W) (s : QState m) (out : Fin m) :
    acceptWeight (evalQGates gs s) out =
      sumBranches W (fun _ => true) (fun P => acceptWeight (evalQGates gs (proj P s)) out) :=
  weightBy_eval_eq_sumBranches (fun bs a => if bs.get out then a.natAbs ^ 2 else 0)
    (fun bs => by cases bs.get out <;> rfl) gs W hW s

/-- (d) Branch norms: the unnormalized squared norm is the sum of the branch norms. -/
theorem stateNormSq_eq_sumBranches {m : Nat} (W : List (Fin m)) (s : QState m) :
    stateNormSq s = sumBranches W (fun _ => true) (fun P => stateNormSq (proj P s)) :=
  weightBy_eval_eq_sumBranches (fun _ a => a.natAbs ^ 2) (fun _ => rfl) [] W
    (fun _ hg => absurd hg (List.not_mem_nil)) s

/-- (c), single wire: measuring wire `w` (never targeted) at the start. -/
theorem acceptWeight_eval_single {m : Nat} (gs : List (QGate m)) (w : Fin m)
    (hw : ∀ g ∈ gs, g.target ≠ w) (s : QState m) (out : Fin m) :
    acceptWeight (evalQGates gs s) out =
      acceptWeight (evalQGates gs (proj (wireIs w false) s)) out +
        acceptWeight (evalQGates gs (proj (wireIs w true) s)) out := by
  have h := acceptWeight_eval_eq_sumBranches gs [w]
    (fun g hg w' hw' => by rw [List.mem_singleton.mp hw']; exact hw g hg) s out
  simpa only [sumBranches, Bool.true_and] using h

/-- (d), single wire. -/
theorem stateNormSq_single {m : Nat} (w : Fin m) (s : QState m) :
    stateNormSq s = stateNormSq (proj (wireIs w false) s) + stateNormSq (proj (wireIs w true) s) := by
  have h := stateNormSq_eq_sumBranches [w] s
  simpa only [sumBranches, Bool.true_and] using h

/-! ### Norm bookkeeping for branches (conditional probabilities) -/

theorem applyQGate_hadamards {m : Nat} (g : QGate m) (s : QState m) :
    (applyQGate g s).hadamards = s.hadamards + (match g with | .h _ => 1 | _ => 0) := by
  cases g <;> rfl

theorem evalQGates_hadamards {m : Nat} (gs : List (QGate m)) :
    ∀ (s : QState m), (evalQGates gs s).hadamards = s.hadamards + hCount gs := by
  induction gs with
  | nil => intro s; rfl
  | cons g gs ih =>
    intro s
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    rw [ih, applyQGate_hadamards]
    cases g <;> simp only [hCount] <;> omega

/-- Running gates on any (unnormalized) state multiplies its squared norm by `2^hCount`. -/
theorem evalQGates_stateNormSq {m : Nat} (gs : List (QGate m)) :
    ∀ (s : QState m), stateNormSq (evalQGates gs s) = 2 ^ hCount gs * stateNormSq s := by
  induction gs with
  | nil => intro s; simp [evalQGates, hCount]
  | cons g gs ih =>
    intro s
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    rw [ih, applyQGate_norm_step]
    cases g <;> simp only [hCount, Nat.pow_succ, Nat.mul_assoc]

/-- Per-branch bound: the acceptance weight of a branch is at most its scaled norm, so
    `acceptWeight / (2^hCount gs * stateNormSq (proj P s))` is a conditional probability. -/
theorem acceptWeight_branch_le {m : Nat} (gs : List (QGate m)) (P : Bits m → Bool)
    (s : QState m) (out : Fin m) :
    acceptWeight (evalQGates gs (proj P s)) out ≤ 2 ^ hCount gs * stateNormSq (proj P s) := by
  rw [← evalQGates_stateNormSq]
  exact acceptWeight_le_stateNormSq _ _

end PvsBQP
