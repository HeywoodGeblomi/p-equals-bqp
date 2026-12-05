import Stage3Clean

/-!
# Stage 4 arithmetic, part 1: a verified reversible-circuit toolkit and a clean adder

Circuits are first written over `AG` (`X` / `CNOT` / `Toffoli` on `Nat`-indexed wires) and
evaluated on assignments `Asg := Nat → Bool`; `compile m` turns them into `QGate m` lists and
`envOf_forward_compile` proves the compiled list's `forward` bit action is the `AG` run.
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev

abbrev Asg := Nat → Bool

/-- Abstract reversible gates on `Nat` wires. -/
inductive AG where
  | x (t : Nat)
  | cx (c t : Nat)
  | ccx (a b t : Nat)

def AG.step : AG → Asg → Asg
  | .x t, σ => fun i => if i = t then !σ i else σ i
  | .cx c t, σ => fun i => if i = t then (σ i ^^ σ c) else σ i
  | .ccx a b t, σ => fun i => if i = t then (σ i ^^ (σ a && σ b)) else σ i

def run (L : List AG) (σ : Asg) : Asg := L.foldl (fun σ g => g.step σ) σ

@[simp] theorem run_nil (σ : Asg) : run [] σ = σ := rfl
theorem run_cons (g : AG) (L : List AG) (σ : Asg) : run (g :: L) σ = run L (g.step σ) := rfl
theorem run_append (A B : List AG) (σ : Asg) : run (A ++ B) σ = run B (run A σ) := by
  simp [run, List.foldl_append]

def AG.tgt : AG → Nat
  | .x t => t
  | .cx _ t => t
  | .ccx _ _ t => t

def AG.ok : AG → Prop
  | .x _ => True
  | .cx c t => c ≠ t
  | .ccx a b t => a ≠ t ∧ b ≠ t

def AG.all (P : Nat → Prop) : AG → Prop
  | .x t => P t
  | .cx c t => P c ∧ P t
  | .ccx a b t => P a ∧ P b ∧ P t

/-- Every wire (control or target) of every gate satisfies `P`. -/
def Touch (P : Nat → Prop) (L : List AG) : Prop := ∀ g ∈ L, g.all P
/-- Every target satisfies `Q`. -/
def WritesIn (Q : Nat → Prop) (L : List AG) : Prop := ∀ g ∈ L, Q g.tgt
def Valid (L : List AG) : Prop := ∀ g ∈ L, g.ok

theorem touch_append {P : Nat → Prop} {A B : List AG} (ha : Touch P A) (hb : Touch P B) :
    Touch P (A ++ B) := by
  intro g hg; rcases List.mem_append.mp hg with h | h; exact ha g h; exact hb g h
theorem writes_append {Q : Nat → Prop} {A B : List AG} (ha : WritesIn Q A) (hb : WritesIn Q B) :
    WritesIn Q (A ++ B) := by
  intro g hg; rcases List.mem_append.mp hg with h | h; exact ha g h; exact hb g h
theorem valid_append {A B : List AG} (ha : Valid A) (hb : Valid B) : Valid (A ++ B) := by
  intro g hg; rcases List.mem_append.mp hg with h | h; exact ha g h; exact hb g h
theorem touch_mono {P P' : Nat → Prop} (h : ∀ i, P i → P' i) {A : List AG} (ha : Touch P A) :
    Touch P' A := by
  intro g hg; have := ha g hg
  cases g with
  | x t => exact h _ this
  | cx c t => exact ⟨h _ this.1, h _ this.2⟩
  | ccx a b t => exact ⟨h _ this.1, h _ this.2.1, h _ this.2.2⟩
theorem writes_mono {Q Q' : Nat → Prop} (h : ∀ i, Q i → Q' i) {A : List AG} (ha : WritesIn Q A) :
    WritesIn Q' A := fun g hg => h _ (ha g hg)
theorem all_mono {P P' : Nat → Prop} {g : AG} (hg : g.all P) (h : ∀ i, P i → P' i) : g.all P' := by
  cases g with
  | x t => exact h _ hg
  | cx c t => exact ⟨h _ hg.1, h _ hg.2⟩
  | ccx a b t => exact ⟨h _ hg.1, h _ hg.2.1, h _ hg.2.2⟩
theorem touch_reverse {P : Nat → Prop} {A : List AG} (ha : Touch P A) : Touch P A.reverse :=
  fun g hg => ha g (List.mem_reverse.mp hg)
theorem valid_reverse {A : List AG} (ha : Valid A) : Valid A.reverse :=
  fun g hg => ha g (List.mem_reverse.mp hg)
theorem writes_of_touch {P : Nat → Prop} {A : List AG} (ha : Touch P A) : WritesIn P A := by
  intro g hg; have := ha g hg
  cases g with
  | x t => exact this
  | cx c t => exact this.2
  | ccx a b t => exact this.2.2

theorem step_other (g : AG) (σ : Asg) {i : Nat} (h : i ≠ g.tgt) : g.step σ i = σ i := by
  cases g <;> simp only [AG.step, AG.tgt] at h ⊢ <;> simp [h]

theorem run_frame {Q : Nat → Prop} : ∀ {L : List AG}, WritesIn Q L → ∀ (σ : Asg) {i : Nat},
    ¬ Q i → run L σ i = σ i
  | [], _, _, _, _ => rfl
  | g :: L, hw, σ, i, hi => by
    rw [run_cons, run_frame (fun g' h' => hw g' (List.mem_cons_of_mem _ h')) _ hi]
    exact step_other g σ (fun e => hi (e ▸ hw g List.mem_cons_self))

theorem step_local {P : Nat → Prop} (g : AG) (hg : g.all P) {σ τ : Asg}
    (h : ∀ i, P i → σ i = τ i) : ∀ i, P i → g.step σ i = g.step τ i := by
  intro i hi
  cases g with
  | x t => simp only [AG.step]; rw [h i hi]
  | cx c t => simp only [AG.step]; rw [h i hi, h c hg.1]
  | ccx a b t => simp only [AG.step]; rw [h i hi, h a hg.1, h b hg.2.1]

theorem run_local {P : Nat → Prop} : ∀ {L : List AG}, Touch P L → ∀ {σ τ : Asg},
    (∀ i, P i → σ i = τ i) → ∀ i, P i → run L σ i = run L τ i
  | [], _, _, _, h => h
  | g :: L, hw, _, _, h => by
    simp only [run_cons]
    exact run_local (fun g' h' => hw g' (List.mem_cons_of_mem _ h'))
      (step_local g (hw g List.mem_cons_self) h)

theorem step_invol (g : AG) (hg : g.ok) (σ : Asg) : g.step (g.step σ) = σ := by
  funext i
  cases g with
  | x t => simp only [AG.step]; by_cases h : i = t <;> simp [h]
  | cx c t =>
    simp only [AG.step]
    have hc : (c = t) = False := propext ⟨fun e => hg e, False.elim⟩
    by_cases h : i = t <;> simp [h, hc]
  | ccx a b t =>
    simp only [AG.step]
    have ha : (a = t) = False := propext ⟨fun e => hg.1 e, False.elim⟩
    have hb : (b = t) = False := propext ⟨fun e => hg.2 e, False.elim⟩
    by_cases h : i = t <;> simp [h, ha, hb]

theorem run_reverse : ∀ {L : List AG}, Valid L → ∀ σ, run L.reverse (run L σ) = σ
  | [], _, _ => rfl
  | g :: L, hv, σ => by
    rw [List.reverse_cons, run_append]
    show g.step (run L.reverse (run L (g.step σ))) = σ
    rw [run_reverse (fun g' h' => hv g' (List.mem_cons_of_mem _ h'))]
    exact step_invol g (hv g List.mem_cons_self) σ

/-- **Bennett uncomputation (proved).**  If `A` only touches wires in `P` and `Cp` never writes
    a wire of `P`, then `A ++ Cp ++ A⁻¹` restores every `P`-wire and leaves every other wire as
    `Cp` (run after `A`) left it. -/
theorem bennett {P Q : Nat → Prop} {A Cp : List AG} (hA : Touch P A) (hv : Valid A)
    (hC : WritesIn Q Cp) (hPQ : ∀ i, P i → ¬ Q i) (σ : Asg) :
    (∀ i, P i → run (A ++ Cp ++ A.reverse) σ i = σ i) ∧
    (∀ i, ¬ P i → run (A ++ Cp ++ A.reverse) σ i = run Cp (run A σ) i) := by
  rw [run_append, run_append]
  have hagree : ∀ i, P i → run Cp (run A σ) i = run A σ i :=
    fun i hi => run_frame hC _ (hPQ i hi)
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [run_local (touch_reverse hA) hagree i hi, run_reverse hv]
  · exact run_frame (writes_of_touch (touch_reverse hA)) _ hi

/-! ### Compilation to `QGate m` -/

theorem dif_t {P : Prop} [Decidable P] {α : Type} (h : P) (a : P → α) (b : ¬P → α) :
    dite P a b = a h := by simp [h]
theorem dif_f {P : Prop} [Decidable P] {α : Type} (h : ¬P) (a : P → α) (b : ¬P → α) :
    dite P a b = b h := by simp [h]

def AG.toQ (m : Nat) : AG → List (QGate m)
  | .x t => if h : t < m then [.x ⟨t, h⟩] else []
  | .cx c t => if h : c < m ∧ t < m ∧ c ≠ t then
      [.cnot ⟨c, h.1⟩ ⟨t, h.2.1⟩ (fun e => h.2.2 (congrArg Fin.val e))] else []
  | .ccx a b t => if h : a < m ∧ b < m ∧ t < m ∧ a ≠ t ∧ b ≠ t then
      [.toffoli ⟨a, h.1⟩ ⟨b, h.2.1⟩ ⟨t, h.2.2.1⟩ (fun e => h.2.2.2.1 (congrArg Fin.val e))
        (fun e => h.2.2.2.2 (congrArg Fin.val e))] else []

def compile (m : Nat) (L : List AG) : List (QGate m) := L.flatMap (AG.toQ m)

def envOf {m : Nat} (s : Bits m) : Asg := fun i => if h : i < m then s.get ⟨i, h⟩ else false

theorem get_flip' {m : Nat} (s : Bits m) (t i : Fin m) :
    (s.flip t).get i = if i = t then !s.get i else s.get i := by
  unfold Bits.flip
  by_cases h : i = t
  · subst h; simp [Bits.get_set_same]
  · rw [ite_f h, Bits.get_set_ne s (fun e => h e.symm)]

theorem envOf_flip {m : Nat} (s : Bits m) (t : Fin m) :
    envOf (s.flip t) = (AG.x t.val).step (envOf s) := by
  funext i
  simp only [envOf, AG.step]
  by_cases hi : i < m
  · rw [dif_t hi, get_flip']
    by_cases e : i = t.val
    · subst e; simp [hi]
    · have : (⟨i, hi⟩ : Fin m) ≠ t := fun h => e (congrArg Fin.val h)
      simp [this, e, hi]
  · have : i ≠ t.val := fun e => hi (e ▸ t.isLt)
    simp [hi, this]

theorem forward_append {m : Nat} (A B : List (QGate m)) (s : Bits m) :
    forward (A ++ B) s = forward B (forward A s) := by
  simp [forward, List.foldl_append]

theorem envOf_toQ {m : Nat} (g : AG) (hg : g.all (· < m)) (hv : g.ok) (s : Bits m) :
    envOf (forward (g.toQ m) s) = g.step (envOf s) := by
  cases g with
  | x t =>
    simp only [AG.toQ, AG.all] at hg ⊢
    rw [dif_t hg]
    exact envOf_flip s ⟨t, hg⟩
  | cx c t =>
    simp only [AG.toQ, AG.all, AG.ok] at hg hv ⊢
    rw [dif_t ⟨hg.1, hg.2, hv⟩]
    show envOf (if s.get ⟨c, hg.1⟩ then s.flip ⟨t, hg.2⟩ else s) = _
    have hc : envOf s c = s.get ⟨c, hg.1⟩ := by simp [envOf, hg.1]
    by_cases hb : s.get ⟨c, hg.1⟩ = true
    · rw [ite_t hb, envOf_flip]
      funext i; simp only [AG.step]; rw [hc, hb]; simp
    · rw [ite_f hb]
      funext i; simp only [AG.step]; rw [hc]; simp at hb; simp [hb]
  | ccx a b t =>
    simp only [AG.toQ, AG.all, AG.ok] at hg hv ⊢
    rw [dif_t ⟨hg.1, hg.2.1, hg.2.2, hv.1, hv.2⟩]
    show envOf (toffoliBit ⟨a, hg.1⟩ ⟨b, hg.2.1⟩ ⟨t, hg.2.2⟩ s) = _
    unfold toffoliBit
    have ha : envOf s a = s.get ⟨a, hg.1⟩ := by simp [envOf, hg.1]
    have hb : envOf s b = s.get ⟨b, hg.2.1⟩ := by simp [envOf, hg.2.1]
    by_cases hc : (s.get ⟨a, hg.1⟩ && s.get ⟨b, hg.2.1⟩) = true
    · rw [ite_t hc, envOf_flip]
      funext i; simp only [AG.step]; rw [ha, hb, hc]; simp
    · rw [ite_f hc]
      funext i; simp only [AG.step]; rw [ha, hb]; simp at hc ⊢
      intro _; cases h1 : s.get ⟨a, hg.1⟩ <;> simp_all

theorem envOf_forward_compile {m : Nat} : ∀ (L : List AG), Touch (· < m) L → Valid L →
    ∀ (s : Bits m), envOf (forward (compile m L) s) = run L (envOf s)
  | [], _, _, _ => rfl
  | g :: L, ht, hv, s => by
    show envOf (forward (g.toQ m ++ compile m L) s) = _
    rw [forward_append, envOf_forward_compile L (fun g' h' => ht g' (List.mem_cons_of_mem _ h'))
      (fun g' h' => hv g' (List.mem_cons_of_mem _ h')), envOf_toQ g (ht g List.mem_cons_self)
      (hv g List.mem_cons_self)]
    rfl

theorem hfree_compile (m : Nat) (L : List AG) : HFree (compile m L) := by
  intro q hq
  simp only [compile, List.mem_flatMap] at hq
  obtain ⟨g, _, hq⟩ := hq
  cases g with
  | x t => simp only [AG.toQ] at hq; split at hq <;> simp at hq; subst hq; rfl
  | cx c t => simp only [AG.toQ] at hq; split at hq <;> simp at hq; subst hq; rfl
  | ccx a b t => simp only [AG.toQ] at hq; split at hq <;> simp at hq; subst hq; rfl

theorem length_compile (m : Nat) : ∀ L : List AG, (compile m L).length ≤ L.length
  | [] => Nat.le_refl _
  | g :: L => by
    show (g.toQ m ++ compile m L).length ≤ L.length + 1
    rw [List.length_append]
    have := length_compile m L
    have : (g.toQ m).length ≤ 1 := by
      cases g <;> simp only [AG.toQ] <;> split <;> simp
    omega

theorem bits_ext_envOf : ∀ {m : Nat} (u w : Bits m), envOf u = envOf w → u = w
  | 0, .nil, .nil, _ => rfl
  | n + 1, .cons b u, .cons c w, h => by
    have h0 : b = c := congrFun h 0
    have : envOf u = envOf w := by
      funext i
      have := congrFun h (i + 1)
      simp only [envOf] at this ⊢
      by_cases hi : i < n
      · rw [dif_t (by omega : i + 1 < n + 1), dif_t (by omega : i + 1 < n + 1)] at this
        rw [dif_t hi, dif_t hi]
        simpa [Bits.get] using this
      · rw [dif_f hi, dif_f hi]
    rw [h0, bits_ext_envOf u w this]

/-! ### Register values (little-endian, contiguous wires `b, b+1, …, b+n-1`) -/

def val (σ : Asg) : Nat → Nat → Nat
  | _, 0 => 0
  | b, n + 1 => (σ b).toNat + 2 * val σ (b + 1) n

theorem val_congr {σ τ : Asg} : ∀ {b n : Nat}, (∀ i, b ≤ i → i < b + n → σ i = τ i) →
    val σ b n = val τ b n
  | _, 0, _ => rfl
  | b, n + 1, h => by
    simp only [val]
    rw [h b (Nat.le_refl _) (by omega), val_congr (fun i h1 h2 => h i (by omega) (by omega))]

theorem val_lt (σ : Asg) : ∀ (b n : Nat), val σ b n < 2 ^ n
  | _, 0 => by simp [val]
  | b, n + 1 => by
    simp only [val]
    have := val_lt σ (b + 1) n
    have : (σ b).toNat ≤ 1 := by cases σ b <;> simp
    rw [Nat.pow_succ]; omega

theorem val_zero {σ : Asg} : ∀ {b n : Nat}, (∀ i, b ≤ i → i < b + n → σ i = false) → val σ b n = 0
  | _, 0, _ => rfl
  | b, n + 1, h => by
    simp only [val]
    rw [h b (Nat.le_refl _) (by omega), val_zero (fun i h1 h2 => h i (by omega) (by omega))]
    rfl

theorem val_top (σ : Asg) : ∀ (b n : Nat), val σ b (n + 1) = val σ b n + 2 ^ n * (σ (b + n)).toNat
  | b, 0 => by simp [val]
  | b, n + 1 => by
    show (σ b).toNat + 2 * val σ (b + 1) (n + 1) = (σ b).toNat + 2 * val σ (b + 1) n + _
    rw [val_top σ (b + 1) n, Nat.pow_succ, show b + 1 + n = b + (n + 1) by omega]
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]

theorem toNat_inj {x y : Bool} (h : x.toNat = y.toNat) : x = y := by
  cases x <;> cases y <;> simp_all

theorem bits_of_val {σ τ : Asg} : ∀ {b c n : Nat}, val σ b n = val τ c n →
    ∀ i, i < n → σ (b + i) = τ (c + i)
  | _, _, 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | b, c, n + 1, h, i, hi => by
    simp only [val] at h
    have h1 : (σ b).toNat ≤ 1 := by cases σ b <;> simp
    have h2 : (τ c).toNat ≤ 1 := by cases τ c <;> simp
    have e0 : (σ b).toNat = (τ c).toNat := by omega
    have e1 : val σ (b + 1) n = val τ (c + 1) n := by omega
    rcases i with _ | i
    · exact toNat_inj e0
    · have := bits_of_val e1 i (by omega)
      rw [show b + (i + 1) = b + 1 + i by omega, show c + (i + 1) = c + 1 + i by omega]
      exact this

theorem val_of_bits {σ τ : Asg} : ∀ {b c n : Nat}, (∀ i, i < n → τ (c + i) = σ (b + i)) →
    val τ c n = val σ b n
  | _, _, 0, _ => rfl
  | b, c, n + 1, h => by
    simp only [val]
    have h0 := h 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, val_of_bits (b := b + 1) (c := c + 1) (fun i hi => by
      have := h (i + 1) (by omega)
      rw [show c + (i + 1) = c + 1 + i by omega, show b + (i + 1) = b + 1 + i by omega] at this
      exact this)]

theorem val_not {σ τ : Asg} : ∀ {b c n : Nat}, (∀ i, i < n → τ (c + i) = !σ (b + i)) →
    val τ c n = 2 ^ n - 1 - val σ b n
  | _, _, 0, _ => rfl
  | b, c, n + 1, h => by
    simp only [val]
    have h0 := h 0 (by omega); simp only [Nat.add_zero] at h0
    have ih := val_not (b := b + 1) (c := c + 1) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rw [show c + (i + 1) = c + 1 + i by omega, show b + (i + 1) = b + 1 + i by omega] at this
      exact this)
    have hl := val_lt σ (b + 1) n
    rw [h0, ih, Nat.pow_succ]
    cases σ b <;> simp <;> omega

/-! ### Copy, complement, controlled copy -/

def copyG : Nat → Nat → Nat → List AG
  | _, _, 0 => []
  | s, d, n + 1 => .cx s d :: copyG (s + 1) (d + 1) n

theorem copyG_spec : ∀ (s d n : Nat), (s + n ≤ d ∨ d + n ≤ s) → ∀ (σ : Asg) (i : Nat),
    run (copyG s d n) σ i = if d ≤ i ∧ i < d + n then (σ i ^^ σ (s + (i - d))) else σ i
  | s, d, 0, _, σ, i => by simp [copyG]; intro _ _; omega
  | s, d, n + 1, hd, σ, i => by
    show run (copyG (s + 1) (d + 1) n) ((AG.cx s d).step σ) i = _
    rw [copyG_spec (s + 1) (d + 1) n (by omega)]
    simp only [AG.step]
    by_cases h1 : i = d
    · subst h1
      simp [Nat.not_succ_le_self]
    · by_cases h2 : d + 1 ≤ i ∧ i < d + 1 + n
      · simp [h1, h2, show s + (i - d) ≠ d by omega, show d ≤ i ∧ i < d + (n + 1) by omega,
          show s + 1 + (i - (d + 1)) = s + (i - d) by omega]
      · simp [h1, h2, show ¬(d ≤ i ∧ i < d + (n + 1)) by omega]

def notG : Nat → Nat → List AG
  | _, 0 => []
  | d, n + 1 => .x d :: notG (d + 1) n

theorem notG_spec : ∀ (d n : Nat) (σ : Asg) (i : Nat),
    run (notG d n) σ i = if d ≤ i ∧ i < d + n then !σ i else σ i
  | d, 0, σ, i => by simp [notG]
  | d, n + 1, σ, i => by
    show run (notG (d + 1) n) ((AG.x d).step σ) i = _
    rw [notG_spec (d + 1) n]
    simp only [AG.step]
    by_cases h1 : i = d
    · subst h1; simp [Nat.not_succ_le_self]
    · by_cases h2 : d + 1 ≤ i ∧ i < d + 1 + n
      · simp [h1, h2, show d ≤ i ∧ i < d + (n + 1) by omega]
      · simp [h1, h2, show ¬(d ≤ i ∧ i < d + (n + 1)) by omega]

def ccopyG : Nat → Nat → Nat → Nat → List AG
  | _, _, _, 0 => []
  | q, s, d, n + 1 => .ccx q s d :: ccopyG q (s + 1) (d + 1) n

theorem ccopyG_spec : ∀ (q s d n : Nat), (s + n ≤ d ∨ d + n ≤ s) → (q < d ∨ d + n ≤ q) →
    ∀ (σ : Asg) (i : Nat), run (ccopyG q s d n) σ i =
      if d ≤ i ∧ i < d + n then (σ i ^^ (σ q && σ (s + (i - d)))) else σ i
  | q, s, d, 0, _, _, σ, i => by simp [ccopyG]; intro _ _; omega
  | q, s, d, n + 1, hd, hq, σ, i => by
    show run (ccopyG q (s + 1) (d + 1) n) ((AG.ccx q s d).step σ) i = _
    rw [ccopyG_spec q (s + 1) (d + 1) n (by omega) (by omega)]
    simp only [AG.step]
    by_cases h1 : i = d
    · subst h1
      simp [Nat.not_succ_le_self]
    · by_cases h2 : d + 1 ≤ i ∧ i < d + 1 + n
      · simp [h1, h2, show s + (i - d) ≠ d by omega, show q ≠ d by omega,
          show d ≤ i ∧ i < d + (n + 1) by omega, show s + 1 + (i - (d + 1)) = s + (i - d) by omega]
      · simp [h1, h2, show ¬(d ≤ i ∧ i < d + (n + 1)) by omega]

theorem copyG_touch : ∀ (s d n : Nat),
    Touch (fun i => (s ≤ i ∧ i < s + n) ∨ (d ≤ i ∧ i < d + n)) (copyG s d n)
  | _, _, 0 => fun g hg => by simp [copyG] at hg
  | s, d, n + 1 => by
    intro g hg
    simp only [copyG, List.mem_cons] at hg
    rcases hg with h | h
    · subst h; simp only [AG.all]; omega
    · exact touch_mono (fun i h => by omega) (copyG_touch (s + 1) (d + 1) n) g h

theorem copyG_writes (s d n : Nat) : WritesIn (fun i => d ≤ i ∧ i < d + n) (copyG s d n) := by
  intro g hg
  induction n generalizing s d with
  | zero => simp [copyG] at hg
  | succ k ih =>
    simp only [copyG, List.mem_cons] at hg
    rcases hg with h | h
    · subst h; simp only [AG.tgt]; omega
    · have := ih (s + 1) (d + 1) h; omega

theorem copyG_valid (s d n : Nat) (h : s + n ≤ d ∨ d + n ≤ s) : Valid (copyG s d n) := by
  intro g hg
  induction n generalizing s d with
  | zero => simp [copyG] at hg
  | succ k ih =>
    simp only [copyG, List.mem_cons] at hg
    rcases hg with e | e
    · subst e; simp only [AG.ok]; omega
    · exact ih (s + 1) (d + 1) (by omega) e

theorem notG_touch (d n : Nat) : Touch (fun i => d ≤ i ∧ i < d + n) (notG d n) := by
  intro g hg
  induction n generalizing d with
  | zero => simp [notG] at hg
  | succ k ih =>
    simp only [notG, List.mem_cons] at hg
    rcases hg with h | h
    · subst h; simp only [AG.all]; omega
    · have := ih (d + 1) h
      exact all_mono this (fun i h => by omega)

theorem notG_valid (d n : Nat) : Valid (notG d n) := by
  intro g hg
  induction n generalizing d with
  | zero => simp [notG] at hg
  | succ k ih =>
    simp only [notG, List.mem_cons] at hg
    rcases hg with h | h
    · subst h; trivial
    · exact ih (d + 1) h

theorem ccopyG_touch (q s d n : Nat) :
    Touch (fun i => i = q ∨ (s ≤ i ∧ i < s + n) ∨ (d ≤ i ∧ i < d + n)) (ccopyG q s d n) := by
  intro g hg
  induction n generalizing s d with
  | zero => simp [ccopyG] at hg
  | succ k ih =>
    simp only [ccopyG, List.mem_cons] at hg
    rcases hg with h | h
    · subst h; exact ⟨Or.inl rfl, by omega, by omega⟩
    · have := ih (s + 1) (d + 1) h
      exact all_mono this (fun i h => by omega)

theorem ccopyG_writes (q s d n : Nat) : WritesIn (fun i => d ≤ i ∧ i < d + n) (ccopyG q s d n) := by
  intro g hg
  induction n generalizing s d with
  | zero => simp [ccopyG] at hg
  | succ k ih =>
    simp only [ccopyG, List.mem_cons] at hg
    rcases hg with h | h
    · subst h; simp only [AG.tgt]; omega
    · have := ih (s + 1) (d + 1) h; omega

theorem ccopyG_valid (q s d n : Nat) (h : s + n ≤ d ∨ d + n ≤ s) (hq : q < d ∨ d + n ≤ q) :
    Valid (ccopyG q s d n) := by
  intro g hg
  induction n generalizing s d with
  | zero => simp [ccopyG] at hg
  | succ k ih =>
    simp only [ccopyG, List.mem_cons] at hg
    rcases hg with e | e
    · subst e; simp only [AG.ok]; omega
    · exact ih (s + 1) (d + 1) (by omega) (by omega) e

/-! ### Ripple-carry adder (carries and sums in fresh wires) -/

/-- Bit `i`: `s_i ⊕= a_i ⊕ b_i ⊕ c_i`, `c_{i+1} ⊕= maj(a_i, b_i, c_i)` (three Toffolis). -/
def addG : Nat → Nat → Nat → Nat → Nat → List AG
  | _, _, _, _, 0 => []
  | a, b, c, s, n + 1 =>
    [.cx a s, .cx b s, .cx c s, .ccx a b (c + 1), .ccx a c (c + 1), .ccx b c (c + 1)] ++
      addG (a + 1) (b + 1) (c + 1) (s + 1) n

/-- Disjointness for `addG a b c s n`: `A = [a, a+n)`, `B = [b, b+n)` (may overlap each other),
    carries `[c, c+n]`, sums `[s, s+n)`. -/
def DisjAdd (a b c s n : Nat) : Prop :=
  (a + n ≤ c ∨ c + n + 1 ≤ a) ∧ (b + n ≤ c ∨ c + n + 1 ≤ b) ∧ (a + n ≤ s ∨ s + n ≤ a) ∧
    (b + n ≤ s ∨ s + n ≤ b) ∧ (c + n + 1 ≤ s ∨ s + n ≤ c)

theorem six_gates (a b c s : Nat) (σ : Asg) (has : a ≠ s) (hbs : b ≠ s) (hcs : c ≠ s)
    (hac : a ≠ c + 1) (hbc : b ≠ c + 1) (hsc : s ≠ c + 1) (i : Nat) :
    run [.cx a s, .cx b s, .cx c s, .ccx a b (c + 1), .ccx a c (c + 1), .ccx b c (c + 1)] σ i =
      if i = s then (σ s ^^ σ a ^^ σ b ^^ σ c)
      else if i = c + 1 then (σ (c + 1) ^^ (σ a && σ b) ^^ (σ a && σ c) ^^ (σ b && σ c))
      else σ i := by
  simp only [run_cons, run_nil, AG.step]
  by_cases h1 : i = s
  · subst h1; simp [hbs, hcs, hsc]
  · by_cases h2 : i = c + 1
    · subst h2; simp [has, hbs, hcs, hac, hbc, hsc.symm]
    · simp [h1, h2]

theorem addG_writes : ∀ (a b c s n : Nat),
    WritesIn (fun i => (c < i ∧ i ≤ c + n) ∨ (s ≤ i ∧ i < s + n)) (addG a b c s n)
  | _, _, _, _, 0 => fun g hg => by simp [addG] at hg
  | a, b, c, s, n + 1 => by
    apply writes_append
    · intro g hg
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with h | h | h | h | h | h <;> subst h <;> simp only [AG.tgt] <;> omega
    · exact writes_mono (fun i h => by omega) (addG_writes (a + 1) (b + 1) (c + 1) (s + 1) n)

theorem addG_touch : ∀ (a b c s n : Nat),
    Touch (fun i => (a ≤ i ∧ i < a + n) ∨ (b ≤ i ∧ i < b + n) ∨ (c ≤ i ∧ i ≤ c + n) ∨
      (s ≤ i ∧ i < s + n)) (addG a b c s n)
  | _, _, _, _, 0 => fun g hg => by simp [addG] at hg
  | a, b, c, s, n + 1 => by
    apply touch_append
    · intro g hg
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with h | h | h | h | h | h <;> subst h <;> simp only [AG.all] <;> omega
    · exact touch_mono (fun i h => by omega) (addG_touch (a + 1) (b + 1) (c + 1) (s + 1) n)

theorem addG_valid : ∀ (a b c s n : Nat), DisjAdd a b c s n → Valid (addG a b c s n)
  | _, _, _, _, 0, _ => fun g hg => by simp [addG] at hg
  | a, b, c, s, n + 1, hd => by
    unfold DisjAdd at hd
    apply valid_append
    · intro g hg
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with h | h | h | h | h | h <;> subst h <;> simp only [AG.ok] <;> omega
    · exact addG_valid (a + 1) (b + 1) (c + 1) (s + 1) n (by unfold DisjAdd; omega)

theorem maj_add (x y z : Bool) :
    (x ^^ y ^^ z).toNat + 2 * ((x && y) ^^ (x && z) ^^ (y && z)).toNat =
      x.toNat + y.toNat + z.toNat := by
  cases x <;> cases y <;> cases z <;> rfl

/-- **Adder value (proved).**  With carries `c+1..c+n` and sums zero, `addG` leaves
    `val S + 2^n · c_n = A + B + c_0`. -/
theorem addG_val : ∀ (a b c s n : Nat), DisjAdd a b c s n → ∀ (σ : Asg),
    (∀ i, c < i → i ≤ c + n → σ i = false) → (∀ i, s ≤ i → i < s + n → σ i = false) →
    val (run (addG a b c s n) σ) s n + 2 ^ n * (run (addG a b c s n) σ (c + n)).toNat =
      val σ a n + val σ b n + (σ c).toNat
  | a, b, c, s, 0, _, σ, _, _ => by simp [addG, val]
  | a, b, c, s, n + 1, hd, σ, hc, hs => by
    unfold DisjAdd at hd
    let σ1 := run [.cx a s, .cx b s, .cx c s, .ccx a b (c + 1), .ccx a c (c + 1),
      .ccx b c (c + 1)] σ
    have e1 : ∀ i, σ1 i = _ := six_gates a b c s σ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have hrun : run (addG a b c s (n + 1)) σ = run (addG (a + 1) (b + 1) (c + 1) (s + 1) n) σ1 := by
      show run (_ ++ _) σ = _; rw [run_append]
    rw [hrun]
    have ih := addG_val (a + 1) (b + 1) (c + 1) (s + 1) n (by unfold DisjAdd; omega) σ1
      (fun i h1 h2 => by rw [e1 i, ite_f (by omega), ite_f (by omega)]; exact hc i (by omega) (by omega))
      (fun i h1 h2 => by rw [e1 i, ite_f (by omega), ite_f (by omega)]; exact hs i (by omega) (by omega))
    generalize hτ : run (addG (a + 1) (b + 1) (c + 1) (s + 1) n) σ1 = τ at ih ⊢
    have hτs : τ s = σ1 s := by
      rw [← hτ]; exact run_frame (addG_writes _ _ _ _ _) _ (by omega)
    have hA : val σ1 (a + 1) n = val σ (a + 1) n :=
      val_congr (fun i h1 h2 => by rw [e1 i, ite_f (by omega), ite_f (by omega)])
    have hB : val σ1 (b + 1) n = val σ (b + 1) n :=
      val_congr (fun i h1 h2 => by rw [e1 i, ite_f (by omega), ite_f (by omega)])
    have hs0 : σ1 s = (σ a ^^ σ b ^^ σ c) := by
      rw [e1 s, ite_t rfl, hs s (Nat.le_refl _) (by omega)]; simp
    have hc1 : σ1 (c + 1) = ((σ a && σ b) ^^ (σ a && σ c) ^^ (σ b && σ c)) := by
      rw [e1 (c + 1), ite_f (by omega), ite_t rfl, hc (c + 1) (by omega) (by omega)]; simp
    rw [hA, hB, hc1, show c + 1 + n = c + (n + 1) by omega] at ih
    simp only [val]
    rw [hτs, hs0]
    have hm := maj_add (σ a) (σ b) (σ c)
    rw [Nat.pow_succ]
    have : 2 ^ n * 2 * (τ (c + (n + 1))).toNat = 2 * (2 ^ n * (τ (c + (n + 1))).toNat) := by
      rw [Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
    rw [this]
    omega

/-- **Clean out-of-place adder** `O := A + B` (`n+1`-bit output), carries and sums uncomputed. -/
def addCleanG (a b c s o n : Nat) : List AG :=
  addG a b c s n ++ (copyG s o n ++ [.cx (c + n) (o + n)]) ++ (addG a b c s n).reverse

/-- **Clean adder (proved).**  All carry wires `c..c+n`, sum wires and output wires start at
    `0`.  Afterwards `O = A + B` and EVERY other wire (inputs, carries, sums — the ancillas) is
    exactly as before. -/
theorem addClean_spec (a b c s o n : Nat) (hd : DisjAdd a b c s n)
    (ho : (o + n + 1 ≤ a ∨ a + n ≤ o) ∧ (o + n + 1 ≤ b ∨ b + n ≤ o) ∧
      (o + n + 1 ≤ c ∨ c + n + 1 ≤ o) ∧ (o + n + 1 ≤ s ∨ s + n ≤ o))
    (σ : Asg) (hc : ∀ i, c ≤ i → i ≤ c + n → σ i = false)
    (hs : ∀ i, s ≤ i → i < s + n → σ i = false) (hO : ∀ i, o ≤ i → i ≤ o + n → σ i = false) :
    val (run (addCleanG a b c s o n) σ) o (n + 1) = val σ a n + val σ b n ∧
    ∀ i, ¬ (o ≤ i ∧ i ≤ o + n) → run (addCleanG a b c s o n) σ i = σ i := by
  have hd' := hd; unfold DisjAdd at hd'
  have hw2 : WritesIn (fun i => o ≤ i ∧ i ≤ o + n) [AG.cx (c + n) (o + n)] := by
    intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    subst hg; simp only [AG.tgt]; omega
  have hB := bennett (addG_touch a b c s n) (addG_valid a b c s n hd)
    (Q := fun i => o ≤ i ∧ i ≤ o + n)
    (writes_append (writes_mono (fun i h => by omega) (copyG_writes s o n)) hw2)
    (fun i h1 h2 => by omega) σ
  unfold addCleanG
  refine ⟨?_, fun i hi => ?_⟩
  · generalize hρ : run (addG a b c s n) σ = ρ at hB
    have hv := addG_val a b c s n hd σ (fun i h1 h2 => hc i (by omega) h2) hs
    rw [hρ, hc c (Nat.le_refl _) (by omega)] at hv
    have hout : ∀ i, o ≤ i → i ≤ o + n → run (addG a b c s n ++ (copyG s o n ++ [.cx (c + n) (o + n)]) ++
        (addG a b c s n).reverse) σ i = run (copyG s o n ++ [.cx (c + n) (o + n)]) ρ i :=
      fun i h1 h2 => hB.2 i (by omega)
    have hρo : ∀ i, o ≤ i → i ≤ o + n → ρ i = false := fun i h1 h2 => by
      rw [← hρ, run_frame (addG_writes a b c s n) _ (by omega)]; exact hO i h1 h2
    have hcopy : ∀ i, o ≤ i → i ≤ o + n → run (copyG s o n ++ [.cx (c + n) (o + n)]) ρ i =
        if i = o + n then ρ (c + n) else ρ (s + (i - o)) := by
      intro i h1 h2
      rw [run_append]
      simp only [run_cons, run_nil, AG.step]
      rw [copyG_spec s o n (by omega), copyG_spec s o n (by omega)]
      by_cases e : i = o + n
      · subst e; simp [hρo (o + n) (by omega) (Nat.le_refl _), show ¬ (o + n < o + n) by omega]
        omega
      · simp [e, show o ≤ i ∧ i < o + n by omega, hρo i h1 h2]
    rw [val_top]
    have e1 : val (run _ σ) o n = val ρ s n := val_of_bits (fun i hi => by
      rw [hout (o + i) (by omega) (by omega), hcopy (o + i) (by omega) (by omega),
        ite_f (by omega)]; congr 1; omega)
    rw [e1, hout (o + n) (by omega) (Nat.le_refl _), hcopy (o + n) (by omega) (Nat.le_refl _),
      ite_t rfl]
    simpa using hv
  · by_cases hp : (a ≤ i ∧ i < a + n) ∨ (b ≤ i ∧ i < b + n) ∨ (c ≤ i ∧ i ≤ c + n) ∨
        (s ≤ i ∧ i < s + n)
    · exact hB.1 i hp
    · rw [hB.2 i hp, run_append]
      have h1 : run [AG.cx (c + n) (o + n)] (run (copyG s o n) (run (addG a b c s n) σ)) i =
          run (copyG s o n) (run (addG a b c s n) σ) i := by
        simp only [run_cons, run_nil, AG.step]; rw [ite_f (by omega)]
      rw [h1, copyG_spec s o n (by omega), ite_f (by omega)]
      exact run_frame (addG_writes a b c s n) _ (by omega)

end Arith
end Stage4
end PvsBQP
