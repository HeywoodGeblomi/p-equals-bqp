import RMLib

/-!
# Cost shapes, general loops, and an expression compiler for counter machines

* `cb B c d = c * (B + 1) ^ d`: all costs are bounded in this shape, where `B` bounds every
  register value and the buffer length.
* `Runs.whileG`: a `whileNZ` loop with a ghost-indexed invariant and output.
* `forN`: counted loops whose body restores the state.
* `Ex`: arithmetic expressions (`reg`, `const`, `add`, saturating `sub`, `mul`) and the verified
  compiler `Ex.into` (result in a register that must start at `0`, temporaries restored to `0`).
-/

namespace PvsBQP
namespace RM

/-! ## Cost shapes -/

def cb (B c d : Nat) : Nat := c * (B + 1) ^ d

theorem one_le_pw (B d : Nat) : 1 ≤ (B + 1) ^ d := Nat.pos_of_ne_zero (by simp)

theorem cb_d {B c d d' : Nat} (h : d ≤ d') : cb B c d ≤ cb B c d' :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos B) h)

theorem cb_c {B c c' d : Nat} (h : c ≤ c') : cb B c d ≤ cb B c' d := Nat.mul_le_mul_right _ h

theorem cb_add (B c1 c2 d : Nat) : cb B c1 d + cb B c2 d = cb B (c1 + c2) d :=
  (Nat.add_mul c1 c2 _).symm

theorem le_cb (B a d : Nat) : a ≤ cb B a d := Nat.le_mul_of_pos_right a (one_le_pw B d)

theorem cb_le2 {B c1 d1 c2 d2 d : Nat} (h1 : d1 ≤ d) (h2 : d2 ≤ d) :
    cb B c1 d1 + cb B c2 d2 ≤ cb B (c1 + c2) d := by
  rw [← cb_add]; exact Nat.add_le_add (cb_d h1) (cb_d h2)

theorem cb_lin {B v : Nat} (a b : Nat) (hv : v ≤ B) : a * v + b ≤ cb B (a + b) 1 := by
  unfold cb
  rw [Nat.pow_one]
  have h1 : a * v ≤ a * (B + 1) := Nat.mul_le_mul_left a (by omega)
  have h2 : b ≤ b * (B + 1) := Nat.le_mul_of_pos_right b (by omega)
  rw [Nat.add_mul]; omega

theorem cb_succ (B c d : Nat) : cb B c (d + 1) = cb B c d * (B + 1) := by
  unfold cb; rw [Nat.pow_succ, Nat.mul_assoc]

theorem cb_loop {B m : Nat} (c d : Nat) (hm : m ≤ B) : m * (cb B c d + 4) + 2 ≤ cb B (c + 6) (d + 1) := by
  rw [cb_succ, ← cb_add]
  have hX := le_cb B 1 d
  generalize cb B c d = X at *
  generalize hY : cb B 6 d = Y
  have hY6 : 6 ≤ Y := by rw [← hY]; exact le_cb B 6 d
  have h1 : m * (X + 4) ≤ B * (X + 4) := Nat.mul_le_mul_right _ hm
  rw [Nat.add_mul, Nat.mul_add]
  simp only [Nat.mul_add] at h1
  have h5 : X * (B + 1) = X * B + X := by rw [Nat.mul_add, Nat.mul_one]
  have h4 : Y * (B + 1) = Y * B + Y := by rw [Nat.mul_add, Nat.mul_one]
  have h2 : B * 4 + 2 ≤ Y * B + Y := by
    have := Nat.mul_le_mul_right B hY6
    omega
  have h3 : B * X = X * B := Nat.mul_comm _ _
  omega

theorem cb_mono_B {B B' c d : Nat} (h : B ≤ B') : cb B c d ≤ cb B' c d :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)

/-! ## Register algebra -/

theorem setR_comm {k : Nat} (ρ : Regs k) {r s : Fin (k + 1)} (h : r ≠ s) (a b : Nat) :
    setR (setR ρ r a) s b = setR (setR ρ s b) r a := by
  funext j; simp only [setR]
  by_cases h1 : j = s
  · have h2 : j ≠ r := fun e => h (e.symm.trans h1)
    simp [h1, Ne.symm h]
  · simp [h1]

theorem setR_of_eq {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (v : Nat) (h : ρ r = v) : setR ρ r v = ρ := by
  rw [← h]; exact setR_self ρ r

/-! ## General loops -/

section Loops
variable {k : Nat} {w : List OutSym}

/-- **Ghost-indexed while loops.** -/
theorem Runs.whileG {α : Type} (r : Fin (k + 1)) (body : Stmt k) (C : Nat)
    (Inv : Nat → α → Regs k → Nat → Prop) (Out : α → List OutSym)
    (hz : ∀ a ρ p, Inv 0 a ρ p → ρ r = 0 ∧ Out a = [])
    (hs : ∀ m a ρ p, Inv (m + 1) a ρ p → ρ r ≠ 0 ∧
      ∃ a' ρ' p' o, Inv m a' ρ' p' ∧ Runs w body ρ p ρ' p' C o ∧ Out a = o ++ Out a') :
    ∀ m a ρ p, Inv m a ρ p → ∃ a' ρ' p', Inv 0 a' ρ' p' ∧
      Runs w (.whileNZ r body) ρ p ρ' p' (m * (C + 4) + 2) (Out a) := by
  intro m
  induction m with
  | zero =>
    intro a ρ p h
    obtain ⟨h1, h2⟩ := hz a ρ p h
    exact ⟨a, ρ, p, h, 2, by omega, h2 ▸ Exec.whileZ h1⟩
  | succ m ih =>
    intro a ρ p h
    obtain ⟨hnz, a', ρ1, p1, o, h1, ⟨c1, hc1, e1⟩, ho⟩ := hs m a ρ p h
    obtain ⟨a'', ρ2, p2, h2, c2, hc2, e2⟩ := ih a' ρ1 p1 h1
    refine ⟨a'', ρ2, p2, h2, c1 + c2 + 4, ?_, ho ▸ Exec.whileS hnz e1 e2⟩
    rw [Nat.succ_mul]; omega

/-- `for I < Cn do body` (counts `Cn` down, `I` up). -/
def forN (I Cn : Fin (k + 1)) (body : Stmt k) : Stmt k :=
  .whileNZ Cn (.seq body (.seq (.inc I) (.dec Cn)))

theorem forN_spec (I Cn : Fin (k + 1)) (hIC : I ≠ Cn) (body : Stmt k) (C m : Nat) (σ : Regs k)
    (p : Nat) (O : Nat → List OutSym)
    (hb : ∀ i < m, Runs w body (setR (setR σ I i) Cn (m - i)) p (setR (setR σ I i) Cn (m - i)) p C (O i)) :
    Runs w (forN I Cn body) (setR (setR σ I 0) Cn m) p (setR (setR σ I m) Cn 0) p
      (m * (C + 7) + 2) ((List.range m).flatMap O) := by
  have hCI : Cn ≠ I := fun e => hIC e.symm
  have step : ∀ i < m, ∀ ρ p', (ρ = setR (setR σ I i) Cn (m - i) ∧ p' = p) →
      ∃ ρ'' p'', (ρ'' = setR (setR σ I (i + 1)) Cn (m - (i + 1)) ∧ p'' = p) ∧
        Runs w (.seq body (.seq (.inc I) (.dec Cn))) ρ p' ρ'' p'' (C + 3) (O i) := by
    intro i hi ρ p' ⟨h1, h2⟩
    rw [h1, h2]
    have h := (hb i hi).seq ((Runs.inc (w := w) I _ p).seq (Runs.dec (w := w) Cn _ p))
    refine ⟨_, _, ⟨?_, rfl⟩, (h.mono (by omega)).out (by simp)⟩
    rw [setR_other _ _ hIC, setR_same, setR_comm _ hCI, setR_setR, setR_same, setR_setR]
    rw [Nat.sub_sub]
  obtain ⟨ρ', p', ⟨h1, h2⟩, hr⟩ := Runs.loop (w := w) Cn _ (C + 3) m
    (fun i ρ p' => ρ = setR (setR σ I i) Cn (m - i) ∧ p' = p) O
    (fun i hi ρ p' h => by rw [h.1, setR_same]; omega)
    (fun ρ p' h => by rw [h.1, setR_same, Nat.sub_self]) step (setR (setR σ I 0) Cn m) p
    ⟨by rw [Nat.sub_zero], rfl⟩
  rw [h1, h2, Nat.sub_self] at hr
  exact hr

end Loops

/-! ## `incs` -/

section Incs
variable {k : Nat} {w : List OutSym}

def incs (r : Fin (k + 1)) : Nat → Stmt k
  | 0 => .skip
  | c + 1 => .seq (.inc r) (incs r c)

theorem incs_spec (r : Fin (k + 1)) : ∀ (c : Nat) (ρ : Regs k) (p : Nat),
    Runs w (incs r c) ρ p (setR ρ r (ρ r + c)) p c [] := by
  intro c
  induction c with
  | zero => intro ρ p; simp only [incs, Nat.add_zero, setR_self]; exact Runs.skip ρ p
  | succ c ih =>
    intro ρ p
    have h := (Runs.inc (w := w) r ρ p).seq (ih _ p)
    simp only [setR_same, setR_setR, List.nil_append] at h
    rw [show ρ r + 1 + c = ρ r + (c + 1) by omega, show 1 + c = c + 1 by omega] at h
    exact h

end Incs


/-! ## Expressions -/

inductive Ex (k : Nat) where
  | reg (r : Fin (k + 1))
  | const (c : Nat)
  | add (a b : Ex k)
  | sub (a b : Ex k)
  | mul (a b : Ex k)

namespace Ex
variable {k : Nat}

def eval (ρ : Regs k) : Ex k → Nat
  | reg r => ρ r
  | const c => c
  | add a b => a.eval ρ + b.eval ρ
  | sub a b => a.eval ρ - b.eval ρ
  | mul a b => a.eval ρ * b.eval ρ

def regs : Ex k → List (Fin (k + 1))
  | reg r => [r]
  | const _ => []
  | add a b => a.regs ++ b.regs
  | sub a b => a.regs ++ b.regs
  | mul a b => a.regs ++ b.regs

def need : Ex k → Nat
  | reg _ => 1
  | const _ => 0
  | add a b => max a.need (b.need + 1)
  | sub a b => max a.need (b.need + 1)
  | mul a b => max (a.need + 1) (max (b.need + 2) 3)

def cc : Ex k → Nat
  | reg _ => 19
  | const c => c
  | add a b => a.cc + b.cc + 9
  | sub a b => a.cc + b.cc + 10
  | mul a b => a.cc + b.cc + 40

def dd : Ex k → Nat
  | reg _ => 1
  | const _ => 0
  | add a b => max (max a.dd b.dd) 1
  | sub a b => max (max a.dd b.dd) 1
  | mul a b => max (max a.dd b.dd) 2

/-- Every subexpression evaluates to at most `B`. -/
def AllLe (ρ : Regs k) (B : Nat) : Ex k → Prop
  | reg r => ρ r ≤ B
  | const c => c ≤ B
  | add a b => a.eval ρ + b.eval ρ ≤ B ∧ a.AllLe ρ B ∧ b.AllLe ρ B
  | sub a b => a.AllLe ρ B ∧ b.AllLe ρ B
  | mul a b => a.eval ρ * b.eval ρ ≤ B ∧ a.AllLe ρ B ∧ b.AllLe ρ B

theorem eval_le {ρ : Regs k} {B : Nat} : ∀ e : Ex k, e.AllLe ρ B → e.eval ρ ≤ B
  | reg _, h => h
  | const _, h => h
  | add _ _, h => h.1
  | sub a _, h => Nat.le_trans (Nat.sub_le _ _) (eval_le a h.1)
  | mul _ _, h => h.1

theorem eval_setR (ρ : Regs k) (r : Fin (k + 1)) (v : Nat) :
    ∀ e : Ex k, r ∉ e.regs → e.eval (setR ρ r v) = e.eval ρ
  | reg s, h => setR_other _ _ (fun e => h (by simp [regs, e]))
  | const _, _ => rfl
  | add a b, h => by
    simp only [regs, List.mem_append, not_or] at h
    simp only [eval, eval_setR ρ r v a h.1, eval_setR ρ r v b h.2]
  | sub a b, h => by
    simp only [regs, List.mem_append, not_or] at h
    simp only [eval, eval_setR ρ r v a h.1, eval_setR ρ r v b h.2]
  | mul a b, h => by
    simp only [regs, List.mem_append, not_or] at h
    simp only [eval, eval_setR ρ r v a h.1, eval_setR ρ r v b h.2]

theorem allLe_setR (ρ : Regs k) (r : Fin (k + 1)) (v B : Nat) :
    ∀ e : Ex k, r ∉ e.regs → e.AllLe ρ B → e.AllLe (setR ρ r v) B
  | reg s, h, hl => by
    show setR ρ r v s ≤ B
    rw [setR_other _ _ (fun e => h (by simp [regs, e]))]; exact hl
  | const _, _, hl => hl
  | add a b, h, hl => by
    simp only [regs, List.mem_append, not_or] at h
    exact ⟨by simp only [eval_setR ρ r v a h.1, eval_setR ρ r v b h.2]; exact hl.1,
      allLe_setR ρ r v B a h.1 hl.2.1, allLe_setR ρ r v B b h.2 hl.2.2⟩
  | sub a b, h, hl => by
    simp only [regs, List.mem_append, not_or] at h
    exact ⟨allLe_setR ρ r v B a h.1 hl.1, allLe_setR ρ r v B b h.2 hl.2⟩
  | mul a b, h, hl => by
    simp only [regs, List.mem_append, not_or] at h
    exact ⟨by simp only [eval_setR ρ r v a h.1, eval_setR ρ r v b h.2]; exact hl.1,
      allLe_setR ρ r v B a h.1 hl.2.1, allLe_setR ρ r v B b h.2 hl.2.2⟩

/-- Compile `e` into `dst` using temporaries `ts`. -/
def into : Ex k → Fin (k + 1) → List (Fin (k + 1)) → Stmt k
  | reg r, dst, t0 :: _ => copy r dst t0
  | const c, dst, _ => incs dst c
  | add a b, dst, t1 :: rest => .seq (a.into dst (t1 :: rest)) (.seq (b.into t1 rest) (move t1 dst))
  | sub a b, dst, t1 :: rest => .seq (a.into dst (t1 :: rest))
      (.seq (b.into t1 rest) (.whileNZ t1 (.seq (.dec t1) (.dec dst))))
  | mul a b, dst, t1 :: t2 :: t3 :: rest => .seq (a.into t1 (t2 :: t3 :: rest))
      (.seq (b.into t2 (t3 :: rest)) (.seq (.whileNZ t1 (.seq (.dec t1) (copy t2 dst t3))) (clear t2)))
  | _, _, _ => .skip

end Ex

theorem cost3 {B c1 c2 c3 D x y z : Nat} (h1 : x ≤ cb B c1 D) (h2 : y ≤ cb B c2 D) (h3 : z ≤ cb B c3 D) :
    x + (y + z) ≤ cb B (c1 + c2 + c3) D := by
  rw [← cb_add, ← cb_add]; omega

theorem sq_succ (B : Nat) : (B + 1) ^ 2 = B * B + 2 * B + 1 := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

theorem mulcost {B a b : Nat} (ha : a ≤ B) (hb : b ≤ B) :
    a * (2 + (15 * b + 4) + 4) + 2 + (6 * b + 2) ≤ cb B 40 2 := by
  unfold cb
  have h1 : a * (2 + (15 * b + 4) + 4) ≤ B * (15 * B + 10) := Nat.mul_le_mul ha (by omega)
  have h3 : B * (15 * B + 10) = 15 * (B * B) + 10 * B := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm B 10]
  rw [sq_succ]
  generalize B * B = Z at *
  omega

namespace Ex
variable {k : Nat} {w : List OutSym}

theorem regs_sub {e : Ex k} {L : List (Fin (k + 1))} {S : List (Fin (k + 1))}
    (h : ∀ r ∈ L, r ∉ S) (hs : ∀ r ∈ e.regs, r ∈ L) : ∀ r ∈ e.regs, r ∉ S :=
  fun r hr => h r (hs r hr)

theorem into_spec (B : Nat) : ∀ (e : Ex k) (dst : Fin (k + 1)) (ts : List (Fin (k + 1))) (ρ : Regs k)
    (p : Nat), (dst :: ts).Nodup → e.need ≤ ts.length → (∀ r ∈ e.regs, r ∉ dst :: ts) →
    ρ dst = 0 → (∀ t ∈ ts, ρ t = 0) → e.AllLe ρ B →
    Runs w (e.into dst ts) ρ p (setR ρ dst (e.eval ρ)) p (cb B e.cc e.dd) [] := by
  intro e
  induction e with
  | reg r =>
    intro dst ts ρ p hnd hn hr hd hts hl
    cases ts with
    | nil => simp [need] at hn
    | cons t0 rest =>
      have hr' := hr r (by simp [regs])
      simp only [List.mem_cons, not_or] at hr'
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      have h := copy_spec (w := w) r dst t0 hr'.1 hr'.2.1 hnd.1.1 ρ p (hts t0 (by simp))
      rw [hd, Nat.zero_add] at h
      exact h.mono (cb_lin 15 4 hl)
  | const c =>
    intro dst ts ρ p hnd hn hr hd hts hl
    have h := incs_spec (w := w) dst c ρ p
    rw [hd, Nat.zero_add] at h
    exact h.mono (le_cb B c 0)
  | add a b iha ihb =>
    intro dst ts ρ p hnd hn hr hd hts hl
    cases ts with
    | nil => simp [need] at hn
    | cons t1 rest =>
      have hra : ∀ r ∈ a.regs, r ∉ dst :: t1 :: rest := fun r h => hr r (by simp [regs, h])
      have hrb : ∀ r ∈ b.regs, r ∉ dst :: t1 :: rest := fun r h => hr r (by simp [regs, h])
      have hnd' := hnd
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
      obtain ⟨⟨hd1, hdr⟩, ht1r, hrn⟩ := hnd'
      have hdb : dst ∉ b.regs := fun h => hrb dst h (by simp)
      have h1 := iha dst (t1 :: rest) ρ p hnd (by simp only [need, List.length_cons] at hn ⊢; omega) hra hd hts hl.2.1
      have hb' : ∀ r ∈ b.regs, r ∉ t1 :: rest := fun r h hm => hrb r h (List.mem_cons_of_mem _ hm)
      have h2 := ihb t1 rest (setR ρ dst (a.eval ρ)) p (List.nodup_cons.mpr ⟨ht1r, hrn⟩)
        (by simp only [need, List.length_cons] at hn; omega) hb'
        (by rw [setR_other _ _ (Ne.symm hd1)]; exact hts t1 (by simp))
        (fun t ht => by
          rw [setR_other _ _ (fun e => hdr (by rw [← e]; exact ht))]; exact hts t (List.mem_cons_of_mem _ ht))
        (allLe_setR _ _ _ _ b hdb hl.2.2)
      rw [eval_setR _ _ _ b hdb] at h2
      have h3 := move_spec (w := w) t1 dst (Ne.symm hd1)
        (setR (setR ρ dst (a.eval ρ)) t1 (b.eval ρ)) p
      have e1 : setR (setR (setR (setR ρ dst (a.eval ρ)) t1 (b.eval ρ)) t1 0) dst
          (setR (setR ρ dst (a.eval ρ)) t1 (b.eval ρ) dst +
            setR (setR ρ dst (a.eval ρ)) t1 (b.eval ρ) t1) = setR ρ dst ((add a b).eval ρ) := by
        rw [setR_setR, setR_same, setR_other _ _ hd1, setR_same,
          setR_of_eq _ t1 0 (by rw [setR_other _ _ (Ne.symm hd1)]; exact hts t1 (by simp)),
          setR_setR]
        rfl
      rw [e1, setR_same] at h3
      refine ((h1.seq (h2.seq h3)).mono ?_).out (by simp)
      simp only [cc, dd]
      have hb := eval_le b hl.2.2
      exact cost3 (cb_d (by omega)) (cb_d (by omega))
        (Nat.le_trans (cb_lin 7 2 hb) (cb_d (by omega)))
  | sub a b iha ihb =>
    intro dst ts ρ p hnd hn hr hd hts hl
    cases ts with
    | nil => simp [need] at hn
    | cons t1 rest =>
      have hra : ∀ r ∈ a.regs, r ∉ dst :: t1 :: rest := fun r h => hr r (by simp [regs, h])
      have hrb : ∀ r ∈ b.regs, r ∉ dst :: t1 :: rest := fun r h => hr r (by simp [regs, h])
      have hnd' := hnd
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
      obtain ⟨⟨hd1, hdr⟩, ht1r, hrn⟩ := hnd'
      have hdb : dst ∉ b.regs := fun h => hrb dst h (by simp)
      have h1 := iha dst (t1 :: rest) ρ p hnd (by simp only [need, List.length_cons] at hn ⊢; omega) hra hd hts hl.1
      have hb' : ∀ r ∈ b.regs, r ∉ t1 :: rest := fun r h hm => hrb r h (List.mem_cons_of_mem _ hm)
      have h2 := ihb t1 rest (setR ρ dst (a.eval ρ)) p (List.nodup_cons.mpr ⟨ht1r, hrn⟩)
        (by simp only [need, List.length_cons] at hn; omega) hb'
        (by rw [setR_other _ _ (Ne.symm hd1)]; exact hts t1 (by simp))
        (fun t ht => by
          rw [setR_other _ _ (fun e => hdr (by rw [← e]; exact ht))]; exact hts t (List.mem_cons_of_mem _ ht))
        (allLe_setR _ _ _ _ b hdb hl.2)
      rw [eval_setR _ _ _ b hdb] at h2
      have ht0 : ρ t1 = 0 := hts t1 (by simp)
      let va := a.eval ρ
      let vb := b.eval ρ
      have step : ∀ i < vb, ∀ ρ' p', (ρ' = setR (setR ρ dst (va - i)) t1 (vb - i) ∧ p' = p) →
          ∃ ρ'' p'', (ρ'' = setR (setR ρ dst (va - (i + 1))) t1 (vb - (i + 1)) ∧ p'' = p) ∧
            Runs w (.seq (.dec t1) (.dec dst)) ρ' p' ρ'' p'' 4 [] := by
        intro i hi ρ' p' ⟨e1, e2⟩
        rw [e1, e2]
        refine ⟨_, _, ⟨?_, rfl⟩, ((Runs.dec (w := w) t1 _ p).seq (Runs.dec dst _ p)).out (by simp)⟩
        rw [setR_same, setR_setR, setR_other _ _ hd1, setR_same, setR_comm _ (Ne.symm hd1),
          setR_setR, Nat.sub_sub, Nat.sub_sub]
      obtain ⟨ρ', p', ⟨e1, e2⟩, h3⟩ := Runs.loop (w := w) t1 _ 4 vb
        (fun i ρ' p' => ρ' = setR (setR ρ dst (va - i)) t1 (vb - i) ∧ p' = p) (fun _ => [])
        (fun i hi ρ' p' h => by rw [h.1, setR_same]; omega)
        (fun ρ' p' h => by rw [h.1, setR_same, Nat.sub_self]) step
        (setR (setR ρ dst va) t1 vb) p ⟨by rw [Nat.sub_zero, Nat.sub_zero], rfl⟩
      rw [e1, e2, Nat.sub_self, setR_of_eq _ t1 0 (by rw [setR_other _ _ (Ne.symm hd1)]; exact ht0),
        flatMap_nil_fun] at h3
      refine ((h1.seq (h2.seq h3)).mono ?_).out (by simp)
      simp only [cc, dd]
      have hb := eval_le b hl.2
      exact cost3 (cb_d (by omega)) (cb_d (by omega))
        (Nat.le_trans (show eval ρ b * (4 + 4) + 2 ≤ cb B (8 + 2) 1 by
          have := cb_lin (B := B) 8 2 hb; rw [Nat.mul_comm]; exact this) (cb_d (by omega)))
  | mul a b iha ihb =>
    intro dst ts ρ p hnd hn hr hd hts hl
    match ts, hnd, hn, hr, hts with
    | t1 :: t2 :: t3 :: rest, hnd, hn, hr, hts =>
      have hra : ∀ r ∈ a.regs, r ∉ dst :: t1 :: t2 :: t3 :: rest := fun r h => hr r (by simp [regs, h])
      have hrb : ∀ r ∈ b.regs, r ∉ dst :: t1 :: t2 :: t3 :: rest := fun r h => hr r (by simp [regs, h])
      have hnd' := hnd
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
      obtain ⟨⟨hd1, hd2, hd3, hdr⟩, ⟨h12, h13, h1r⟩, ⟨h23, h2r⟩, h3r, hrn⟩ := hnd'
      have hz1 : ρ t1 = 0 := hts t1 (by simp)
      have hz2 : ρ t2 = 0 := hts t2 (by simp)
      have hz3 : ρ t3 = 0 := hts t3 (by simp)
      have hdb : t1 ∉ b.regs := fun h => hrb t1 h (by simp)
      have h1 := iha t1 (t2 :: t3 :: rest) ρ p (List.nodup_cons.mpr ⟨by simp [h12, h13, h1r],
          List.nodup_cons.mpr ⟨by simp [h23, h2r], List.nodup_cons.mpr ⟨h3r, hrn⟩⟩⟩)
        (by simp only [need, List.length_cons] at hn ⊢; omega)
        (fun r h hm => hra r h (List.mem_cons_of_mem _ hm)) hz1
        (fun t ht => hts t (List.mem_cons_of_mem _ ht)) hl.2.1
      have h2 := ihb t2 (t3 :: rest) (setR ρ t1 (a.eval ρ)) p
        (List.nodup_cons.mpr ⟨by simp [h23, h2r], List.nodup_cons.mpr ⟨h3r, hrn⟩⟩)
        (by simp only [need, List.length_cons] at hn ⊢; omega)
        (fun r h hm => hrb r h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
        (by rw [setR_other _ _ (Ne.symm h12)]; exact hz2)
        (fun t ht => by
          have : t ≠ t1 := fun e => by
            rw [e] at ht; simp only [List.mem_cons] at ht
            rcases ht with h | h
            · exact h13 h
            · exact h1r h
          rw [setR_other _ _ this]
          exact hts t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
        (allLe_setR _ _ _ _ b hdb hl.2.2)
      rw [eval_setR _ _ _ b hdb] at h2
      let va := a.eval ρ
      let vb := b.eval ρ
      let ρ2 := setR (setR ρ t1 va) t2 vb
      have step : ∀ i < va, ∀ ρ' p', (ρ' = setR (setR ρ2 t1 (va - i)) dst (i * vb) ∧ p' = p) →
          ∃ ρ'' p'', (ρ'' = setR (setR ρ2 t1 (va - (i + 1))) dst ((i + 1) * vb) ∧ p'' = p) ∧
            Runs w (.seq (.dec t1) (copy t2 dst t3)) ρ' p' ρ'' p'' (2 + (15 * vb + 4)) [] := by
        intro i hi ρ' p' ⟨e1, e2⟩
        rw [e1, e2]
        have hc := copy_spec (w := w) t2 dst t3 (Ne.symm hd2) h23 hd3
          (setR (setR (setR ρ2 t1 (va - i)) dst (i * vb)) t1
            (setR (setR ρ2 t1 (va - i)) dst (i * vb) t1 - 1)) p
          (by simp only [ρ2]; rw [setR_other _ _ (Ne.symm h13), setR_other _ _ (Ne.symm hd3),
                setR_other _ _ (Ne.symm h13), setR_other _ _ (Ne.symm h23),
                setR_other _ _ (Ne.symm h13)]; exact hz3)
        have ev2 : setR (setR (setR ρ2 t1 (va - i)) dst (i * vb)) t1
            (setR (setR ρ2 t1 (va - i)) dst (i * vb) t1 - 1) t2 = vb := by
          simp only [ρ2]; rw [setR_other _ _ (Ne.symm h12), setR_other _ _ (Ne.symm hd2),
            setR_other _ _ (Ne.symm h12), setR_same]
        rw [ev2] at hc
        refine ⟨_, _, ⟨?_, rfl⟩, ((Runs.dec (w := w) t1 _ p).seq hc).out (by simp)⟩
        rw [setR_other _ _ (Ne.symm hd1), setR_same, setR_comm (setR ρ2 t1 (va - i)) hd1, setR_setR,
          setR_setR, Nat.sub_sub, Nat.succ_mul]
        simp only [setR_same]
      obtain ⟨ρ', p', ⟨e1, e2⟩, h3⟩ := Runs.loop (w := w) t1 _ (2 + (15 * vb + 4)) va
        (fun i ρ' p' => ρ' = setR (setR ρ2 t1 (va - i)) dst (i * vb) ∧ p' = p) (fun _ => [])
        (fun i hi ρ' p' h => by rw [h.1, setR_other _ _ (Ne.symm hd1), setR_same]; omega)
        (fun ρ' p' h => by rw [h.1, setR_other _ _ (Ne.symm hd1), setR_same, Nat.sub_self]) step
        ρ2 p ⟨by
          rw [Nat.sub_zero, Nat.zero_mul]
          funext j
          simp only [ρ2, setR]
          by_cases jd : j = dst <;> by_cases j1 : j = t1 <;> by_cases j2 : j = t2 <;> simp_all, rfl⟩
      rw [e1, e2, flatMap_nil_fun] at h3
      have h4 := clear_spec (w := w) t2 (setR (setR ρ2 t1 (va - va)) dst (va * vb)) p
      have ev : setR (setR ρ2 t1 (va - va)) dst (va * vb) t2 = vb := by
        simp only [ρ2]; rw [setR_other _ _ (Ne.symm hd2), setR_other _ _ (Ne.symm h12), setR_same]
      have fin : setR (setR (setR ρ2 t1 (va - va)) dst (va * vb)) t2 0 = setR ρ dst ((mul a b).eval ρ) := by
        funext j
        simp only [ρ2, va, vb, setR, eval]
        by_cases jd : j = dst <;> by_cases j1 : j = t1 <;> by_cases j2 : j = t2 <;> simp_all
      rw [ev, fin] at h4
      refine ((h1.seq (h2.seq (h3.seq h4))).mono ?_).out (by simp)
      simp only [cc, dd]
      exact cost3 (cb_d (by omega)) (cb_d (by omega))
        (Nat.le_trans (mulcost (eval_le a hl.2.1) (eval_le b hl.2.2)) (cb_d (by omega)))
    | [], _, hn, _, _ => simp only [need, List.length_nil] at hn; omega
    | [_], _, hn, _, _ => simp only [need, List.length_cons, List.length_nil] at hn; omega
    | [_, _], _, hn, _, _ => simp only [need, List.length_cons, List.length_nil] at hn; omega

end Ex

end RM
end PvsBQP
