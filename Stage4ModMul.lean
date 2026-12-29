import Stage4ModAdd

/-!
# Stage 4 arithmetic, part 3: a verified general-`N` modular multiplier

Everything reads `N` (and the multiplier constants) from REGISTERS; the gate lists depend
only on the register widths and positions.
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev

theorem add_mul_mod_mod (a b c N : Nat) : (a + (b % N) * c) % N = (a + b * c) % N := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-! ### Shift-and-add multiplication loop -/

/-- One step size: `E` (`n`), modadd `A + E` (`6n+2`), modadd `D + D` (`6n+2`). -/
def stepSize (n : Nat) : Nat := n + 2 * modaddSize n

/-- `A ← A + x_i·D (mod N)`, `D ← 2D (mod N)` for the `m` bits of `x` (all out of place). -/
def mulLoopG (Nr n : Nat) : Nat → Nat → Nat → Nat → Nat → List AG
  | _, _, _, 0, _ => []
  | Db, Ab, xb, m + 1, p =>
    ccopyG xb Db p n ++ modaddG Ab p Nr n (p + n) ++ modaddG Db Db Nr n (p + n + modaddSize n) ++
      mulLoopG Nr n (p + n + modaddSize n + 5 * n + 2) (p + n + 5 * n + 2) (xb + 1) m
        (p + stepSize n)

/-- Base wire of the loop's final accumulator. -/
def mulRes (n : Nat) : Nat → Nat → Nat → Nat
  | Ab, 0, _ => Ab
  | _, m + 1, p => mulRes n (p + n + 5 * n + 2) m (p + stepSize n)

theorem mulLoopG_writes (Nr n : Nat) : ∀ (Db Ab xb m p : Nat),
    WritesIn (fun i => p ≤ i ∧ i < p + m * stepSize n) (mulLoopG Nr n Db Ab xb m p)
  | _, _, _, 0, _ => fun g hg => by simp [mulLoopG] at hg
  | Db, Ab, xb, m + 1, p => by
    unfold mulLoopG
    have hs : stepSize n = n + 2 * modaddSize n := rfl
    refine writes_append (writes_append (writes_append ?_ ?_) ?_) ?_
    · exact writes_mono (fun i h => by rw [Nat.succ_mul]; omega) (ccopyG_writes _ _ _ _)
    · exact writes_mono (fun i h => by rw [Nat.succ_mul]; omega) (modaddG_writes _ _ _ _ _)
    · exact writes_mono (fun i h => by rw [Nat.succ_mul]; omega) (modaddG_writes _ _ _ _ _)
    · exact writes_mono (fun i h => by rw [Nat.succ_mul]; omega) (mulLoopG_writes Nr n _ _ _ m _)

theorem mulLoopG_touch (Nr n : Nat) : ∀ (Db Ab xb m p : Nat),
    Touch (fun i => (p ≤ i ∧ i < p + m * stepSize n) ∨ (Db ≤ i ∧ i < Db + n) ∨
      (Ab ≤ i ∧ i < Ab + n) ∨ (xb ≤ i ∧ i < xb + m) ∨ (Nr ≤ i ∧ i < Nr + n))
      (mulLoopG Nr n Db Ab xb m p)
  | _, _, _, 0, _ => fun g hg => by simp [mulLoopG] at hg
  | Db, Ab, xb, m + 1, p => by
    unfold mulLoopG
    have hs : stepSize n = n + 2 * modaddSize n := rfl
    have hm : modaddSize n = 6 * n + 2 := rfl
    refine touch_append (touch_append (touch_append ?_ ?_) ?_) ?_
    · exact touch_mono (fun i h => by rw [Nat.succ_mul]; omega) (ccopyG_touch _ _ _ _)
    · exact touch_mono (fun i h => by rw [Nat.succ_mul]; omega) (modaddG_touch _ _ _ _ _)
    · exact touch_mono (fun i h => by rw [Nat.succ_mul]; omega) (modaddG_touch _ _ _ _ _)
    · exact touch_mono (fun i h => by rw [Nat.succ_mul]; omega) (mulLoopG_touch Nr n _ _ _ m _)

theorem mulLoopG_valid (Nr n : Nat) : ∀ (Db Ab xb m p : Nat), Out Db n p (m * stepSize n) →
    Out Ab n p (m * stepSize n) → Out xb m p (m * stepSize n) → Out Nr n p (m * stepSize n) →
    Valid (mulLoopG Nr n Db Ab xb m p)
  | _, _, _, 0, _, _, _, _, _ => fun g hg => by simp [mulLoopG] at hg
  | Db, Ab, xb, m + 1, p, hD, hA, hx, hN => by
    unfold mulLoopG
    unfold Out at *
    have hs : stepSize n = n + 2 * modaddSize n := rfl
    have hm : modaddSize n = 6 * n + 2 := rfl
    rw [Nat.succ_mul] at hD hA hx hN
    refine valid_append (valid_append (valid_append ?_ ?_) ?_) ?_
    · exact ccopyG_valid _ _ _ _ (by omega) (by omega)
    · exact modaddG_valid _ _ _ _ _ (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    · exact modaddG_valid _ _ _ _ _ (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    · exact mulLoopG_valid Nr n _ _ _ m _ (by unfold Out; omega) (by unfold Out; omega)
        (by unfold Out; omega) (by unfold Out; omega)

/-- **Shift-and-add loop (proved).**  `D, A < N`, `2N ≤ 2^n`, all inputs outside the zeroed
    region: the final accumulator holds `(A + D · x) mod N`, and nothing outside the region
    changes. -/
theorem mulLoop_spec (Nr n : Nat) : ∀ (Db Ab xb m p : Nat) (σ : Asg),
    Out Db n p (m * stepSize n) → Out Ab n p (m * stepSize n) → Out xb m p (m * stepSize n) →
    Out Nr n p (m * stepSize n) → (∀ i, p ≤ i → i < p + m * stepSize n → σ i = false) →
    val σ Db n < val σ Nr n → val σ Ab n < val σ Nr n → 2 * val σ Nr n ≤ 2 ^ n →
    val (run (mulLoopG Nr n Db Ab xb m p) σ) (mulRes n Ab m p) n =
      (val σ Ab n + val σ Db n * val σ xb m) % val σ Nr n
  | Db, Ab, xb, 0, p, σ, _, _, _, _, _, _, hA, _ => by
    simp [mulLoopG, mulRes, val, Nat.mod_eq_of_lt hA]
  | Db, Ab, xb, m + 1, p, σ, hD, hA, hx, hN, hz, hDN, hAN, h2N => by
    unfold Out at hD hA hx hN
    have hs : stepSize n = n + 2 * modaddSize n := rfl
    have hm : modaddSize n = 6 * n + 2 := rfl
    rw [Nat.succ_mul] at hD hA hx hN hz
    unfold mulLoopG
    rw [run_append, run_append, run_append]
    generalize hvN : val σ Nr n = vN at *
    -- E = x₀ ? D : 0
    generalize h1 : run (ccopyG xb Db p n) σ = σ1
    have e1 : ∀ i, σ1 i = if p ≤ i ∧ i < p + n then (σ i ^^ (σ xb && σ (Db + (i - p)))) else σ i :=
      fun i => by rw [← h1]; exact ccopyG_spec xb Db p n (by omega) (by omega) σ i
    have hE : val σ1 p n = if σ xb then val σ Db n else 0 := by
      cases hx0 : σ xb
      · apply val_zero; intro i a b; rw [e1, ite_t ⟨a, b⟩, hx0, hz i a (by omega)]; rfl
      · apply val_of_bits; intro i hi
        rw [e1, ite_t ⟨by omega, by omega⟩, hx0, hz (p + i) (by omega) (by omega)]
        simp [show p + i - p = i by omega]
    have f1 : ∀ i, ¬ (p ≤ i ∧ i < p + n) → σ1 i = σ i := fun i hi => by rw [e1, ite_f hi]
    -- A' = A + E
    have hN1 : val σ1 Nr n = vN := by rw [← hvN]; exact val_congr (fun i a b => f1 i (by omega))
    have hA1 : val σ1 Ab n = val σ Ab n := val_congr (fun i a b => f1 i (by omega))
    have hD1 : val σ1 Db n = val σ Db n := val_congr (fun i a b => f1 i (by omega))
    have hEN : val σ1 p n < vN := by rw [hE]; split <;> omega
    generalize h2 : run (modaddG Ab p Nr n (p + n)) σ1 = σ2
    have m2 := modadd_spec Ab p Nr n (p + n) (by unfold Out; omega) (by unfold Out; omega)
      (by unfold Out; omega) σ1 (fun i a b => by rw [f1 i (by omega)]; exact hz i (by omega) (by omega))
      (by omega) (by omega) (by omega)
    rw [h2, hA1, hN1] at m2
    -- D' = 2D
    have hN2 : val σ2 Nr n = vN := by rw [← hN1]; exact val_congr (fun i a b => m2.1 i (by omega))
    have hD2 : val σ2 Db n = val σ Db n := by
      rw [← hD1]; exact val_congr (fun i a b => m2.1 i (by omega))
    generalize h3 : run (modaddG Db Db Nr n (p + n + modaddSize n)) σ2 = σ3
    have m3 := modadd_spec Db Db Nr n (p + n + modaddSize n) (by unfold Out; omega)
      (by unfold Out; omega) (by unfold Out; omega) σ2
      (fun i a b => by rw [m2.1 i (by omega), f1 i (by omega)]; exact hz i (by omega) (by omega))
      (by omega) (by omega) (by omega)
    rw [h3, hD2, hN2] at m3
    -- recursion
    have hA3 : val σ3 (p + n + 5 * n + 2) n = (val σ Ab n + val σ1 p n) % vN := by
      rw [← m2.2]; exact val_congr (fun i a b => m3.1 i (by omega))
    have hD3 : val σ3 (p + n + modaddSize n + 5 * n + 2) n = (val σ Db n + val σ Db n) % vN := m3.2
    have hN3 : val σ3 Nr n = vN := by rw [← hN2]; exact val_congr (fun i a b => m3.1 i (by omega))
    have hx3 : val σ3 (xb + 1) m = val σ (xb + 1) m := val_congr (fun i a b => by
      rw [m3.1 i (by omega), m2.1 i (by omega), f1 i (by omega)])
    have ih := mulLoop_spec Nr n (p + n + modaddSize n + 5 * n + 2) (p + n + 5 * n + 2) (xb + 1) m
      (p + stepSize n) σ3 (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
      (by unfold Out; omega)
      (fun i a b => by rw [m3.1 i (by omega), m2.1 i (by omega), f1 i (by omega)];
                       exact hz i (by omega) (by omega))
      (by rw [hD3, hN3]; exact Nat.mod_lt _ (by omega)) (by rw [hA3, hN3]; exact Nat.mod_lt _ (by omega))
      (by rw [hN3]; omega)
    show val (run (mulLoopG Nr n _ _ (xb + 1) m (p + stepSize n)) σ3) (mulRes n _ m _) n = _
    rw [ih, hA3, hD3, hN3, hx3, hE]
    simp only [val]
    rw [Nat.mod_add_mod, add_mul_mod_mod]
    congr 1
    have e : (val σ Db n + val σ Db n) * val σ (xb + 1) m = 2 * (val σ Db n * val σ (xb + 1) m) := by
      rw [← Nat.two_mul, Nat.mul_assoc]
    rw [e, Nat.mul_add, Nat.mul_left_comm (val σ Db n) 2]
    cases σ xb <;> simp <;> omega

theorem mulRes_loc (n : Nat) : ∀ (Ab m p : Nat), mulRes n Ab m p = Ab ∨
    (p ≤ mulRes n Ab m p ∧ mulRes n Ab m p + n ≤ p + m * stepSize n)
  | _, 0, _ => Or.inl rfl
  | Ab, m + 1, p => by
    have hs : stepSize n = n + 2 * modaddSize n := rfl
    have hm : modaddSize n = 6 * n + 2 := rfl
    right
    show p ≤ mulRes n (p + n + 5 * n + 2) m (p + stepSize n) ∧
      mulRes n (p + n + 5 * n + 2) m (p + stepSize n) + n ≤ p + (m + 1) * stepSize n
    have e : (m + 1) * stepSize n = m * stepSize n + stepSize n := Nat.succ_mul _ _
    rw [e]
    rcases mulRes_loc n (p + n + 5 * n + 2) m (p + stepSize n) with h | h
    · rw [h]; omega
    · omega

/-! ### Out-of-place modular multiplication `res = M · x mod N` -/

def mulOutSize (n m : Nat) : Nat := n + m * stepSize n
def mulOutG (Mb xb m Nr n p : Nat) : List AG := mulLoopG Nr n Mb p xb m (p + n)
def mulOutRes (n m p : Nat) : Nat := mulRes n p m (p + n)

theorem mulOutRes_loc (n m p : Nat) : p ≤ mulOutRes n m p ∧ mulOutRes n m p + n ≤ p + mulOutSize n m := by
  unfold mulOutRes mulOutSize
  rcases mulRes_loc n p m (p + n) with h | h <;> omega

theorem mulOutG_writes (Mb xb m Nr n p : Nat) :
    WritesIn (fun i => p ≤ i ∧ i < p + mulOutSize n m) (mulOutG Mb xb m Nr n p) :=
  writes_mono (fun i h => by unfold mulOutSize; omega) (mulLoopG_writes _ _ _ _ _ _ _)

theorem mulOutG_touch (Mb xb m Nr n p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + mulOutSize n m) ∨ (Mb ≤ i ∧ i < Mb + n) ∨
      (xb ≤ i ∧ i < xb + m) ∨ (Nr ≤ i ∧ i < Nr + n)) (mulOutG Mb xb m Nr n p) :=
  touch_mono (fun i h => by unfold mulOutSize; omega) (mulLoopG_touch _ _ _ _ _ _ _)

theorem mulOutG_valid (Mb xb m Nr n p : Nat) (hM : Out Mb n p (mulOutSize n m))
    (hx : Out xb m p (mulOutSize n m)) (hN : Out Nr n p (mulOutSize n m)) :
    Valid (mulOutG Mb xb m Nr n p) := by
  unfold Out mulOutSize at *
  exact mulLoopG_valid _ _ _ _ _ _ _ (by unfold Out; omega) (by unfold Out; omega)
    (by unfold Out; omega) (by unfold Out; omega)

/-- **Out-of-place modular multiplication (proved).**  `M < N`, `2N ≤ 2^n`, `M`, `x`, `N`
    registers outside the zeroed region: `res = M · x mod N`, nothing outside the region
    changes. -/
theorem mulOut_spec (Mb xb m Nr n p : Nat) (hM : Out Mb n p (mulOutSize n m))
    (hx : Out xb m p (mulOutSize n m)) (hN : Out Nr n p (mulOutSize n m)) (σ : Asg)
    (hz : ∀ i, p ≤ i → i < p + mulOutSize n m → σ i = false)
    (hMN : val σ Mb n < val σ Nr n) (h2N : 2 * val σ Nr n ≤ 2 ^ n) :
    (∀ i, ¬ (p ≤ i ∧ i < p + mulOutSize n m) → run (mulOutG Mb xb m Nr n p) σ i = σ i) ∧
    val (run (mulOutG Mb xb m Nr n p) σ) (mulOutRes n m p) n = val σ Mb n * val σ xb m % val σ Nr n := by
  refine ⟨fun i hi => run_frame (mulOutG_writes _ _ _ _ _ _) σ hi, ?_⟩
  unfold Out mulOutSize at *
  have h0 : val σ p n = 0 := val_zero (fun i a b => hz i a (by omega))
  have := mulLoop_spec Nr n Mb p xb m (p + n) σ (by unfold Out; omega) (by unfold Out; omega)
    (by unfold Out; omega) (by unfold Out; omega) (fun i a b => hz i (by omega) (by omega))
    hMN (by omega) h2N
  rw [h0, Nat.zero_add] at this
  exact this

/-! ### `M := q ? C : 1` -/

def setMG (q Cr Mb n : Nat) : List AG := ccopyG q Cr Mb n ++ [.x q, .cx q Mb, .x q]

theorem setMG_spec (q Cr Mb n : Nat) (hn : 1 ≤ n) (hC : Cr + n ≤ Mb ∨ Mb + n ≤ Cr)
    (hq : q < Mb ∨ Mb + n ≤ q) (σ : Asg) (i : Nat) :
    run (setMG q Cr Mb n) σ i = if Mb ≤ i ∧ i < Mb + n then
      (σ i ^^ (σ q && σ (Cr + (i - Mb))) ^^ (decide (i = Mb) && !σ q)) else σ i := by
  unfold setMG
  rw [run_append]
  simp only [run_cons, run_nil, AG.step]
  have hqM : q ≠ Mb := by omega
  by_cases hi : Mb ≤ i ∧ i < Mb + n
  · have hiq : i ≠ q := by omega
    rw [ite_f hiq, ite_t hi, ccopyG_spec q Cr Mb n hC hq, ccopyG_spec q Cr Mb n hC hq, ite_t hi,
      ite_f (by omega : ¬ (Mb ≤ q ∧ q < Mb + n))]
    by_cases e : i = Mb
    · subst e; simp [hiq]
    · simp [e, hiq]
  · rw [ite_f hi, ccopyG_spec q Cr Mb n hC hq, ite_f hi]
    by_cases e : i = q
    · subst e; rw [ccopyG_spec i Cr Mb n hC hq, ite_f hi]; simp [hqM]
    · simp [e, show i ≠ Mb by omega]

theorem setMG_val (q Cr Mb n : Nat) (hn : 1 ≤ n) (hC : Cr + n ≤ Mb ∨ Mb + n ≤ Cr)
    (hq : q < Mb ∨ Mb + n ≤ q) (σ : Asg) (hz : ∀ i, Mb ≤ i → i < Mb + n → σ i = false) :
    val (run (setMG q Cr Mb n) σ) Mb n = if σ q then val σ Cr n else 1 := by
  cases hqv : σ q
  · rw [ite_f (by simp)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [val]
    rw [setMG_spec q Cr Mb _ hn hC hq, ite_t (by omega), hqv, hz Mb (Nat.le_refl _) (by omega)]
    rw [val_zero (fun i a b => by
      rw [setMG_spec q Cr Mb _ hn hC hq, ite_t (by omega), hqv, hz i (by omega) (by omega)]
      simp [show i ≠ Mb by omega])]
    simp
  · rw [ite_t rfl]
    apply val_of_bits; intro i hi
    rw [setMG_spec q Cr Mb n hn hC hq, ite_t (by omega), hqv, hz (Mb + i) (by omega) (by omega)]
    simp [show Mb + i - Mb = i by omega]

theorem setMG_touch (q Cr Mb n : Nat) (hn : 1 ≤ n) : Touch (fun i => i = q ∨ (Cr ≤ i ∧ i < Cr + n) ∨
    (Mb ≤ i ∧ i < Mb + n)) (setMG q Cr Mb n) := by
  unfold setMG
  refine touch_append (ccopyG_touch q Cr Mb n) ?_
  intro g hg
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with h | h | h <;> subst h
  · exact Or.inl rfl
  · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨Nat.le_refl _, by omega⟩)⟩
  · exact Or.inl rfl

theorem setMG_valid (q Cr Mb n : Nat) (hn : 1 ≤ n) (hC : Cr + n ≤ Mb ∨ Mb + n ≤ Cr)
    (hq : q < Mb ∨ Mb + n ≤ q) : Valid (setMG q Cr Mb n) := by
  unfold setMG
  refine valid_append (ccopyG_valid q Cr Mb n hC hq) ?_
  intro g hg
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with h | h | h <;> subst h <;> simp only [AG.ok] <;> omega

theorem val_low (σ : Asg) (b w : Nat) (h : val σ b (w + 1) < 2 ^ w) : val σ b w = val σ b (w + 1) := by
  rw [val_top] at h ⊢
  cases hc : σ (b + w) <;> rw [hc] at h <;> simp at h ⊢ <;> omega

/-! ### Bennett copy block -/

theorem blk_spec {P : Nat → Prop} {A : List AG} (s d w : Nat) (hA : Touch P A) (hv : Valid A)
    (hd : ∀ i, d ≤ i → i < d + w → ¬ P i) (hs : ∀ i, s ≤ i → i < s + w → P i) (σ : Asg) (i : Nat) :
    run (A ++ copyG s d w ++ A.reverse) σ i =
      if d ≤ i ∧ i < d + w then (σ i ^^ run A σ (s + (i - d))) else σ i := by
  have hsd : s + w ≤ d ∨ d + w ≤ s := by
    by_cases hc : s + w ≤ d ∨ d + w ≤ s
    · exact hc
    · exact absurd (hs (max s d) (Nat.le_max_left _ _) (by omega))
        (hd (max s d) (Nat.le_max_right _ _) (by omega))
  obtain ⟨h1, h2⟩ := bennett hA hv (copyG_writes s d w) (fun i hi hq => hd i hq.1 hq.2 hi) σ
  by_cases hP : P i
  · rw [h1 i hP, ite_f (fun h => hd i h.1 h.2 hP)]
  · rw [h2 i hP, copyG_spec s d w hsd, run_frame (writes_of_touch hA) σ hP]

/-! ### In-place controlled modular multiplication `x ↦ q ? C·x mod N : x`

Registers (all read from the state): control `q`, modulus `Nr`, multiplier `Cr`, its inverse
`Ir` (`C·I ≡ 1 mod N`), data `xb` (`w` bits); work area `[o, o + coreWork)` starts and ends
zero.  `n = w + 1`. -/

def coreWork (w n : Nat) : Nat := 2 * n + w + mulOutSize n w

def setMsG (q Cr Ir o n : Nat) : List AG := setMG q Cr o n ++ setMG q Ir (o + n) n

def midG (xb Nr o w n : Nat) : List AG :=
  (mulOutG o xb w Nr n (o + 2 * n + w) ++ copyG (mulOutRes n w (o + 2 * n + w)) (o + 2 * n) w ++
      (mulOutG o xb w Nr n (o + 2 * n + w)).reverse) ++
  (mulOutG (o + n) (o + 2 * n) w Nr n (o + 2 * n + w) ++
      copyG (mulOutRes n w (o + 2 * n + w)) xb w ++
      (mulOutG (o + n) (o + 2 * n) w Nr n (o + 2 * n + w)).reverse) ++
  (copyG (o + 2 * n) xb w ++ copyG xb (o + 2 * n) w)

def coreG (q Nr Cr Ir xb o w n : Nat) : List AG :=
  setMsG q Cr Ir o n ++ midG xb Nr o w n ++ (setMsG q Cr Ir o n).reverse

/-- Disjointness of the registers from the work area and from the data register. -/
def CoreLayout (q Nr Cr Ir xb o w n : Nat) : Prop :=
  Out xb w o (coreWork w n) ∧ Out Nr n o (coreWork w n) ∧ Out Cr n o (coreWork w n) ∧
  Out Ir n o (coreWork w n) ∧ (q < o ∨ o + coreWork w n ≤ q) ∧
  (Nr + n ≤ xb ∨ xb + w ≤ Nr) ∧ (Cr + n ≤ xb ∨ xb + w ≤ Cr) ∧ (Ir + n ≤ xb ∨ xb + w ≤ Ir) ∧
  (q < xb ∨ xb + w ≤ q)

theorem writes_reverse {Q : Nat → Prop} {A : List AG} (h : WritesIn Q A) : WritesIn Q A.reverse :=
  fun g hg => h g (List.mem_reverse.mp hg)

theorem mod_inv_cancel (N C I X : Nat) (hCI : C * I % N = 1) (hx : X < N) :
    I * (C * X % N) % N = X := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm I C, Nat.mul_mod,
    hCI, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]

/-- `C · C⁻¹ ≡ 1 (mod N)` forces `N ≥ 2`, and `N ≤ 2^w` then gives `2N ≤ 2^{w+1}`. -/
private theorem core_N_bounds (Nr Cr Ir w : Nat) (σ : Asg)
    (hNw : val σ Nr (w + 1) ≤ 2 ^ w)
    (hC : val σ Cr (w + 1) < val σ Nr (w + 1))
    (hCI : val σ Cr (w + 1) * val σ Ir (w + 1) % val σ Nr (w + 1) = 1) :
    2 ≤ val σ Nr (w + 1) ∧ 2 * val σ Nr (w + 1) ≤ 2 ^ (w + 1) := by
  have hN2 : 2 ≤ val σ Nr (w + 1) := by
    rcases Nat.lt_or_ge (val σ Nr (w + 1)) 2 with h | h
    · have e : val σ Nr (w + 1) = 1 := by omega
      rw [e, Nat.mod_one] at hCI; exact absurd hCI (by decide)
    · exact h
  exact ⟨hN2, by rw [Nat.pow_succ]; omega⟩

/-- Touch set of the outer `setMsG` frame. -/
private theorem core_setMs_touch (q Cr Ir o w : Nat) :
    Touch (fun i => i = q ∨ (Cr ≤ i ∧ i < Cr + (w + 1)) ∨ (Ir ≤ i ∧ i < Ir + (w + 1)) ∨
      (o ≤ i ∧ i < o + 2 * (w + 1))) (setMsG q Cr Ir o (w + 1)) :=
  touch_append (touch_mono (fun i h => by omega) (setMG_touch q Cr o (w + 1) (by omega)))
    (touch_mono (fun i h => by omega) (setMG_touch q Ir (o + (w + 1)) (w + 1) (by omega)))

/-- Validity of the outer `setMsG` frame. -/
private theorem core_setMs_valid (q Nr Cr Ir xb o w : Nat)
    (hL : CoreLayout q Nr Cr Ir xb o w (w + 1)) :
    Valid (setMsG q Cr Ir o (w + 1)) := by
  obtain ⟨lX, lN, lC, lI, lq, lNX, lCX, lIX, lqX⟩ := hL
  unfold Out coreWork at *
  exact valid_append (setMG_valid q Cr o (w + 1) (by omega) (by omega) (by omega))
    (setMG_valid q Ir (o + (w + 1)) (w + 1) (by omega) (by omega) (by omega))

/-- The middle circuit writes only the `Y` scratch register and the data register. -/
private theorem core_midG_writes (q Nr Cr Ir xb o w : Nat)
    (hL : CoreLayout q Nr Cr Ir xb o w (w + 1)) :
    WritesIn (fun i => (o + 2 * (w + 1) ≤ i ∧ i < o + (2 * (w + 1) + w + mulOutSize (w + 1) w))
      ∨ (xb ≤ i ∧ i < xb + w)) (midG xb Nr o w (w + 1)) := by
  obtain ⟨lX, lN, lC, lI, lq, lNX, lCX, lIX, lqX⟩ := hL
  unfold Out coreWork at *
  have sc_loc := mulOutRes_loc (w + 1) w (o + 2 * (w + 1) + w)
  unfold midG
  have wa := mulOutG_writes o xb w Nr (w + 1) (o + 2 * (w + 1) + w)
  have wb := mulOutG_writes (o + (w + 1)) (o + 2 * (w + 1)) w Nr (w + 1) (o + 2 * (w + 1) + w)
  refine writes_append (writes_append (writes_append (writes_append ?_ ?_) ?_)
    (writes_append (writes_append ?_ ?_) ?_)) (writes_append ?_ ?_)
  · exact writes_mono (fun i h => by omega) wa
  · exact writes_mono (fun i h => by omega) (copyG_writes _ _ _)
  · exact writes_mono (fun i h => by omega) (writes_reverse wa)
  · exact writes_mono (fun i h => by omega) wb
  · exact writes_mono (fun i h => by omega) (copyG_writes _ _ _)
  · exact writes_mono (fun i h => by omega) (writes_reverse wb)
  · exact writes_mono (fun i h => by omega) (copyG_writes _ _ _)
  · exact writes_mono (fun i h => by omega) (copyG_writes _ _ _)

/-- After `setMsG`, the multiplier registers hold `C`/`C⁻¹` or `1`, and wires outside
    `[o, o + 2(w+1))` are unchanged. -/
private theorem core_stage1 (q Nr Cr Ir xb o w : Nat)
    (hL : CoreLayout q Nr Cr Ir xb o w (w + 1)) (σ : Asg)
    (hz : ∀ i, o ≤ i → i < o + coreWork w (w + 1) → σ i = false) :
    val (run (setMsG q Cr Ir o (w + 1)) σ) o (w + 1) =
      (if σ q then val σ Cr (w + 1) else 1) ∧
    val (run (setMsG q Cr Ir o (w + 1)) σ) (o + (w + 1)) (w + 1) =
      (if σ q then val σ Ir (w + 1) else 1) ∧
    (∀ i, ¬ (o ≤ i ∧ i < o + 2 * (w + 1)) →
      run (setMsG q Cr Ir o (w + 1)) σ i = σ i) := by
  obtain ⟨lX, lN, lC, lI, lq, lNX, lCX, lIX, lqX⟩ := hL
  unfold Out coreWork at *
  have hMs1 := setMG_spec q Cr o (w + 1) (by omega) (by omega) (by omega)
  have hMs2 := setMG_spec q Ir (o + (w + 1)) (w + 1) (by omega) (by omega) (by omega)
  have s1fr : ∀ i, ¬ (o ≤ i ∧ i < o + (w + 1)) → run (setMG q Cr o (w + 1)) σ i = σ i :=
    fun i h => by rw [hMs1, ite_f h]
  have ρM : val (run (setMsG q Cr Ir o (w + 1)) σ) o (w + 1) = if σ q then val σ Cr (w + 1) else 1 := by
    rw [← setMG_val q Cr o (w + 1) (by omega) (by omega) (by omega) σ (fun i a b => hz i a (by omega))]
    apply val_congr; intro i a b
    unfold setMsG; rw [run_append, hMs2, ite_f (by omega)]
  have ρMi : val (run (setMsG q Cr Ir o (w + 1)) σ) (o + (w + 1)) (w + 1) =
      if σ q then val σ Ir (w + 1) else 1 := by
    unfold setMsG
    rw [run_append, setMG_val q Ir (o + (w + 1)) (w + 1) (by omega) (by omega) (by omega) _
      (fun i a b => by rw [s1fr i (by omega)]; exact hz i (by omega) (by omega)), s1fr q (by omega)]
    have e : val (run (setMG q Cr o (w + 1)) σ) Ir (w + 1) = val σ Ir (w + 1) :=
      val_congr (fun i a b => s1fr i (by omega))
    rw [e]
  have ρfr : ∀ i, ¬ (o ≤ i ∧ i < o + 2 * (w + 1)) → run (setMsG q Cr Ir o (w + 1)) σ i = σ i := by
    intro i h; unfold setMsG; rw [run_append, hMs2, ite_f (by omega), s1fr i (by omega)]
  exact ⟨ρM, ρMi, ρfr⟩

/-- Bennett block 1: copy `Y = M · x mod N` into the scratch register at `o + 2(w+1)`. -/
private theorem core_block1 (q Nr Cr Ir xb o w : Nat)
    (hL : CoreLayout q Nr Cr Ir xb o w (w + 1)) (σ ρ : Asg)
    (hNw : val σ Nr (w + 1) ≤ 2 ^ w)
    (hC : val σ Cr (w + 1) < val σ Nr (w + 1))
    (hN2 : 2 ≤ val σ Nr (w + 1))
    (h2N : 2 * val σ Nr (w + 1) ≤ 2 ^ (w + 1))
    (ρM : val ρ o (w + 1) = if σ q then val σ Cr (w + 1) else 1)
    (ρN : val ρ Nr (w + 1) = val σ Nr (w + 1))
    (ρX : val ρ xb w = val σ xb w)
    (ρz : ∀ i, o + 2 * (w + 1) ≤ i →
      i < o + (2 * (w + 1) + w + mulOutSize (w + 1) w) → ρ i = false) :
    (∀ i, ¬ (o + 2 * (w + 1) ≤ i ∧ i < o + 2 * (w + 1) + w) →
      run (mulOutG o xb w Nr (w + 1) (o + 2 * (w + 1) + w) ++
        copyG (mulOutRes (w + 1) w (o + 2 * (w + 1) + w)) (o + 2 * (w + 1)) w ++
        (mulOutG o xb w Nr (w + 1) (o + 2 * (w + 1) + w)).reverse) ρ i = ρ i) ∧
    val (run (mulOutG o xb w Nr (w + 1) (o + 2 * (w + 1) + w) ++
        copyG (mulOutRes (w + 1) w (o + 2 * (w + 1) + w)) (o + 2 * (w + 1)) w ++
        (mulOutG o xb w Nr (w + 1) (o + 2 * (w + 1) + w)).reverse) ρ)
      (o + 2 * (w + 1)) w =
      (if σ q then val σ Cr (w + 1) else 1) * val σ xb w % val σ Nr (w + 1) := by
  obtain ⟨lX, lN, lC, lI, lq, lNX, lCX, lIX, lqX⟩ := hL
  unfold Out coreWork at *
  have sc_loc := mulOutRes_loc (w + 1) w (o + 2 * (w + 1) + w)
  have t1 := mulOutG_touch o xb w Nr (w + 1) (o + 2 * (w + 1) + w)
  have v1 := mulOutG_valid o xb w Nr (w + 1) (o + 2 * (w + 1) + w)
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
  have b1 := blk_spec (mulOutRes (w + 1) w (o + 2 * (w + 1) + w)) (o + 2 * (w + 1)) w t1 v1
    (fun i a b => by omega) (fun i a b => by omega) ρ
  have m1 := (mulOut_spec o xb w Nr (w + 1) (o + 2 * (w + 1) + w)
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) ρ
    (fun i a b => ρz i (by omega) (by omega))
    (by rw [ρM, ρN]; cases σ q <;> simp <;> omega) (by rw [ρN]; exact h2N)).2
  rw [ρN, ρX, ρM] at m1
  have r1lt : val (run (mulOutG o xb w Nr (w + 1) (o + 2 * (w + 1) + w)) ρ)
      (mulOutRes (w + 1) w (o + 2 * (w + 1) + w)) (w + 1) < 2 ^ w := by
    rw [m1]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hNw
  generalize hρ3 : run (mulOutG o xb w Nr (w + 1) (o + 2 * (w + 1) + w) ++
      copyG (mulOutRes (w + 1) w (o + 2 * (w + 1) + w)) (o + 2 * (w + 1)) w ++
      (mulOutG o xb w Nr (w + 1) (o + 2 * (w + 1) + w)).reverse) ρ = ρ3 at b1
  have ρ3fr : ∀ i, ¬ (o + 2 * (w + 1) ≤ i ∧ i < o + 2 * (w + 1) + w) → ρ3 i = ρ i :=
    fun i h => by rw [b1, ite_f h]
  have ρ3Y : val ρ3 (o + 2 * (w + 1)) w =
      (if σ q then val σ Cr (w + 1) else 1) * val σ xb w % val σ Nr (w + 1) := by
    rw [← m1, ← val_low _ _ _ r1lt]
    apply val_of_bits; intro i hi
    rw [b1, ite_t (by omega), ρz _ (by omega) (by omega), Nat.add_sub_cancel_left]
    simp
  exact ⟨ρ3fr, ρ3Y⟩

/-- Bennett block 2: `X ← X ⊕ (M⁻¹ · Y mod N)`, which zeros the data register. -/
private theorem core_block2 (q Nr Cr Ir xb o w : Nat)
    (hL : CoreLayout q Nr Cr Ir xb o w (w + 1)) (σ ρ ρ3 : Asg)
    (hNw : val σ Nr (w + 1) ≤ 2 ^ w)
    (hI : val σ Ir (w + 1) < val σ Nr (w + 1))
    (hCI : val σ Cr (w + 1) * val σ Ir (w + 1) % val σ Nr (w + 1) = 1)
    (hx : val σ xb w < val σ Nr (w + 1))
    (hN2 : 2 ≤ val σ Nr (w + 1))
    (h2N : 2 * val σ Nr (w + 1) ≤ 2 ^ (w + 1))
    (ρMi : val ρ (o + (w + 1)) (w + 1) = if σ q then val σ Ir (w + 1) else 1)
    (ρN : val ρ Nr (w + 1) = val σ Nr (w + 1))
    (ρX : val ρ xb w = val σ xb w)
    (ρz : ∀ i, o + 2 * (w + 1) ≤ i →
      i < o + (2 * (w + 1) + w + mulOutSize (w + 1) w) → ρ i = false)
    (ρ3fr : ∀ i, ¬ (o + 2 * (w + 1) ≤ i ∧ i < o + 2 * (w + 1) + w) → ρ3 i = ρ i)
    (ρ3Y : val ρ3 (o + 2 * (w + 1)) w =
      (if σ q then val σ Cr (w + 1) else 1) * val σ xb w % val σ Nr (w + 1)) :
    (∀ i, ¬ (xb ≤ i ∧ i < xb + w) →
      run (mulOutG (o + (w + 1)) (o + 2 * (w + 1)) w Nr (w + 1) (o + 2 * (w + 1) + w) ++
        copyG (mulOutRes (w + 1) w (o + 2 * (w + 1) + w)) xb w ++
        (mulOutG (o + (w + 1)) (o + 2 * (w + 1)) w Nr (w + 1) (o + 2 * (w + 1) + w)).reverse) ρ3 i =
        ρ3 i) ∧
    (∀ i, i < w →
      run (mulOutG (o + (w + 1)) (o + 2 * (w + 1)) w Nr (w + 1) (o + 2 * (w + 1) + w) ++
        copyG (mulOutRes (w + 1) w (o + 2 * (w + 1) + w)) xb w ++
        (mulOutG (o + (w + 1)) (o + 2 * (w + 1)) w Nr (w + 1) (o + 2 * (w + 1) + w)).reverse) ρ3
        (xb + i) = false) := by
  obtain ⟨lX, lN, lC, lI, lq, lNX, lCX, lIX, lqX⟩ := hL
  unfold Out coreWork at *
  have sc_loc := mulOutRes_loc (w + 1) w (o + 2 * (w + 1) + w)
  have t2 := mulOutG_touch (o + (w + 1)) (o + 2 * (w + 1)) w Nr (w + 1) (o + 2 * (w + 1) + w)
  have v2 := mulOutG_valid (o + (w + 1)) (o + 2 * (w + 1)) w Nr (w + 1) (o + 2 * (w + 1) + w)
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
  have hd2 : ∀ i, xb ≤ i → i < xb + w → ¬ ((o + 2 * (w + 1) + w ≤ i ∧
      i < o + 2 * (w + 1) + w + mulOutSize (w + 1) w) ∨ (o + (w + 1) ≤ i ∧ i < o + (w + 1) + (w + 1)) ∨
      (o + 2 * (w + 1) ≤ i ∧ i < o + 2 * (w + 1) + w) ∨ (Nr ≤ i ∧ i < Nr + (w + 1))) := by
    intro i a b; omega
  have hs2 : ∀ i, mulOutRes (w + 1) w (o + 2 * (w + 1) + w) ≤ i →
      i < mulOutRes (w + 1) w (o + 2 * (w + 1) + w) + w → ((o + 2 * (w + 1) + w ≤ i ∧
      i < o + 2 * (w + 1) + w + mulOutSize (w + 1) w) ∨ (o + (w + 1) ≤ i ∧ i < o + (w + 1) + (w + 1)) ∨
      (o + 2 * (w + 1) ≤ i ∧ i < o + 2 * (w + 1) + w) ∨ (Nr ≤ i ∧ i < Nr + (w + 1))) := by
    intro i a b; omega
  have b2 := blk_spec (mulOutRes (w + 1) w (o + 2 * (w + 1) + w)) xb w t2 v2 hd2 hs2 ρ3
  have ρ3N : val ρ3 Nr (w + 1) = val σ Nr (w + 1) := by
    rw [← ρN]; exact val_congr (fun i a b => ρ3fr i (by omega))
  have ρ3Mi : val ρ3 (o + (w + 1)) (w + 1) = if σ q then val σ Ir (w + 1) else 1 := by
    rw [← ρMi]; exact val_congr (fun i a b => ρ3fr i (by omega))
  have ρ3X : val ρ3 xb w = val σ xb w := by
    rw [← ρX]; exact val_congr (fun i a b => ρ3fr i (by omega))
  have m2 := (mulOut_spec (o + (w + 1)) (o + 2 * (w + 1)) w Nr (w + 1) (o + 2 * (w + 1) + w)
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) ρ3
    (fun i a b => by rw [ρ3fr i (by omega)]; exact ρz i (by omega) (by omega))
    (by rw [ρ3Mi, ρ3N]; cases σ q <;> simp <;> omega) (by rw [ρ3N]; exact h2N)).2
  rw [ρ3N, ρ3Mi, ρ3Y] at m2
  have m2' : val (run (mulOutG (o + (w + 1)) (o + 2 * (w + 1)) w Nr (w + 1) (o + 2 * (w + 1) + w)) ρ3)
      (mulOutRes (w + 1) w (o + 2 * (w + 1) + w)) (w + 1) = val σ xb w := by
    rw [m2]; cases σ q
    · simp; exact Nat.mod_eq_of_lt hx
    · simp only [ite_true]; exact mod_inv_cancel _ _ _ _ hCI hx
  have m2w := val_low _ _ _ (by rw [m2']; omega : val (run (mulOutG (o + (w + 1)) (o + 2 * (w + 1)) w
    Nr (w + 1) (o + 2 * (w + 1) + w)) ρ3) (mulOutRes (w + 1) w (o + 2 * (w + 1) + w)) (w + 1) < 2 ^ w)
  rw [m2', ← ρ3X] at m2w
  have bits := bits_of_val m2w
  generalize hρ4 : run (mulOutG (o + (w + 1)) (o + 2 * (w + 1)) w Nr (w + 1) (o + 2 * (w + 1) + w) ++
      copyG (mulOutRes (w + 1) w (o + 2 * (w + 1) + w)) xb w ++
      (mulOutG (o + (w + 1)) (o + 2 * (w + 1)) w Nr (w + 1) (o + 2 * (w + 1) + w)).reverse) ρ3 = ρ4
    at b2 bits
  have ρ4fr : ∀ i, ¬ (xb ≤ i ∧ i < xb + w) → ρ4 i = ρ3 i := fun i h => by rw [b2, ite_f h]
  have ρ4X : ∀ i, i < w → ρ4 (xb + i) = false := by
    intro i hi
    rw [b2, ite_t (by omega), Nat.add_sub_cancel_left, bits i hi]
    simp
  exact ⟨ρ4fr, ρ4X⟩

/-- **In-place controlled modular multiplication (proved).**  With all of `N`, `C`, `C⁻¹`
    read from registers: if `N ≤ 2^w`, `C, C⁻¹ < N`, `C·C⁻¹ ≡ 1 (mod N)` and `x < N`, then the
    circuit `coreG` changes only the data register, and leaves `C·x mod N` there when the
    control is set, `x` otherwise.  The work area returns to zero. -/
theorem core_spec (q Nr Cr Ir xb o w : Nat) (hL : CoreLayout q Nr Cr Ir xb o w (w + 1)) (σ : Asg)
    (hz : ∀ i, o ≤ i → i < o + coreWork w (w + 1) → σ i = false)
    (hNw : val σ Nr (w + 1) ≤ 2 ^ w)
    (hC : val σ Cr (w + 1) < val σ Nr (w + 1)) (hI : val σ Ir (w + 1) < val σ Nr (w + 1))
    (hCI : val σ Cr (w + 1) * val σ Ir (w + 1) % val σ Nr (w + 1) = 1)
    (hx : val σ xb w < val σ Nr (w + 1)) :
    (∀ i, ¬ (xb ≤ i ∧ i < xb + w) → run (coreG q Nr Cr Ir xb o w (w + 1)) σ i = σ i) ∧
    val (run (coreG q Nr Cr Ir xb o w (w + 1)) σ) xb w =
      if σ q then val σ Cr (w + 1) * val σ xb w % val σ Nr (w + 1) else val σ xb w := by
  have hL0 := hL
  obtain ⟨lX, lN, lC, lI, lq, lNX, lCX, lIX, lqX⟩ := hL
  unfold Out coreWork at *
  obtain ⟨hN2, h2N⟩ := core_N_bounds Nr Cr Ir w σ hNw hC hCI
  -- the outer Bennett frame
  have tS := core_setMs_touch q Cr Ir o w
  have vS := core_setMs_valid q Nr Cr Ir xb o w hL0
  have wM := core_midG_writes q Nr Cr Ir xb o w hL0
  obtain ⟨hb1, hb2⟩ := bennett tS vS wM (fun i h1 h2 => by omega) σ
  unfold coreG
  -- stage 1: the multiplier registers
  obtain ⟨ρM, ρMi, ρfr⟩ := core_stage1 q Nr Cr Ir xb o w hL0 σ hz
  generalize hρ : run (setMsG q Cr Ir o (w + 1)) σ = ρ at hb2 ρM ρMi ρfr
  have ρN : val ρ Nr (w + 1) = val σ Nr (w + 1) := val_congr (fun i a b => ρfr i (by omega))
  have ρX : val ρ xb w = val σ xb w := val_congr (fun i a b => ρfr i (by omega))
  have ρz : ∀ i, o + 2 * (w + 1) ≤ i → i < o + (2 * (w + 1) + w + mulOutSize (w + 1) w) → ρ i = false :=
    fun i a b => by rw [ρfr i (by omega)]; exact hz i (by omega) b
  -- block 1 : Y = M · x mod N
  obtain ⟨ρ3fr, ρ3Y⟩ := core_block1 q Nr Cr Ir xb o w
    hL0 σ ρ hNw hC hN2 h2N ρM ρN ρX ρz
  generalize hρ3 : run (mulOutG o xb w Nr (w + 1) (o + 2 * (w + 1) + w) ++
      copyG (mulOutRes (w + 1) w (o + 2 * (w + 1) + w)) (o + 2 * (w + 1)) w ++
      (mulOutG o xb w Nr (w + 1) (o + 2 * (w + 1) + w)).reverse) ρ = ρ3 at ρ3fr ρ3Y
  -- block 2 : X ← X ⊕ (M⁻¹ · Y mod N) = 0
  obtain ⟨ρ4fr, ρ4X⟩ := core_block2 q Nr Cr Ir xb o w
    hL0 σ ρ ρ3 hNw hI hCI hx hN2 h2N
    ρMi ρN ρX ρz ρ3fr ρ3Y
  generalize hρ4 : run (mulOutG (o + (w + 1)) (o + 2 * (w + 1)) w Nr (w + 1) (o + 2 * (w + 1) + w) ++
      copyG (mulOutRes (w + 1) w (o + 2 * (w + 1) + w)) xb w ++
      (mulOutG (o + (w + 1)) (o + 2 * (w + 1)) w Nr (w + 1) (o + 2 * (w + 1) + w)).reverse) ρ3 = ρ4
    at ρ4fr ρ4X
  -- the swap
  have hd1 : o + 2 * (w + 1) + w ≤ xb ∨ xb + w ≤ o + 2 * (w + 1) := by omega
  have hd2' : xb + w ≤ o + 2 * (w + 1) ∨ o + 2 * (w + 1) + w ≤ xb := by omega
  have hmid : run (midG xb Nr o w (w + 1)) ρ =
      run (copyG xb (o + 2 * (w + 1)) w) (run (copyG (o + 2 * (w + 1)) xb w) ρ4) := by
    unfold midG
    simp only [run_append] at hρ3 hρ4 ⊢
    rw [hρ3, hρ4]
  have hPq : ∀ i, (xb ≤ i ∧ i < xb + w) ∨ (o + 2 * (w + 1) ≤ i ∧ i < o + 2 * (w + 1) + w) →
      ¬ (i = q ∨ (Cr ≤ i ∧ i < Cr + (w + 1)) ∨ (Ir ≤ i ∧ i < Ir + (w + 1)) ∨
        (o ≤ i ∧ i < o + 2 * (w + 1))) := by
    intro i h; omega
  refine ⟨fun i hi => ?_, ?_⟩
  · by_cases hP : (i = q ∨ (Cr ≤ i ∧ i < Cr + (w + 1)) ∨ (Ir ≤ i ∧ i < Ir + (w + 1)) ∨
        (o ≤ i ∧ i < o + 2 * (w + 1)))
    · exact hb1 i hP
    · rw [hb2 i hP, hmid, copyG_spec xb (o + 2 * (w + 1)) w hd2']
      by_cases hY : o + 2 * (w + 1) ≤ i ∧ i < o + 2 * (w + 1) + w
      · have e1 : run (copyG (o + 2 * (w + 1)) xb w) ρ4 i = ρ3 i := by
          rw [copyG_spec _ _ _ hd1, ite_f hi, ρ4fr i hi]
        have e2 : run (copyG (o + 2 * (w + 1)) xb w) ρ4 (xb + (i - (o + 2 * (w + 1)))) = ρ3 i := by
          rw [copyG_spec _ _ _ hd1, ite_t (by omega), ρ4X _ (by omega),
            show xb + (i - (o + 2 * (w + 1))) - xb = i - (o + 2 * (w + 1)) by omega,
            show o + 2 * (w + 1) + (i - (o + 2 * (w + 1))) = i by omega, ρ4fr i hi]
          simp
        rw [ite_t hY, e1, e2, hz i (by omega) (by omega)]
        simp
      · rw [ite_f hY, copyG_spec _ _ _ hd1, ite_f hi, ρ4fr i hi, ρ3fr i hY, ρfr i (by omega)]
  · have hb : ∀ i, i < w → ρ3 (o + 2 * (w + 1) + i) =
        run (setMsG q Cr Ir o (w + 1) ++ midG xb Nr o w (w + 1) ++ (setMsG q Cr Ir o (w + 1)).reverse) σ
          (xb + i) := by
      intro i hi
      rw [hb2 _ (hPq _ (Or.inl ⟨by omega, by omega⟩)), hmid, copyG_spec _ _ _ hd2', ite_f (by omega),
        copyG_spec _ _ _ hd1, ite_t (by omega), ρ4X i hi, show xb + i - xb = i by omega,
        ρ4fr _ (by omega)]
      simp
    rw [← val_of_bits hb, ρ3Y]
    cases σ q
    · simp; exact Nat.mod_eq_of_lt hx
    · simp

/-! ### Gate counts -/

theorem length_copyG : ∀ s d n : Nat, (copyG s d n).length = n
  | _, _, 0 => rfl
  | s, d, n + 1 => by simp [copyG, length_copyG (s + 1) (d + 1) n]

theorem length_notG : ∀ d n : Nat, (notG d n).length = n
  | _, 0 => rfl
  | d, n + 1 => by simp [notG, length_notG (d + 1) n]

theorem length_ccopyG : ∀ q s d n : Nat, (ccopyG q s d n).length = n
  | _, _, _, 0 => rfl
  | q, s, d, n + 1 => by simp [ccopyG, length_ccopyG q (s + 1) (d + 1) n]

theorem length_addG : ∀ a b c s n : Nat, (addG a b c s n).length = 6 * n
  | _, _, _, _, 0 => rfl
  | a, b, c, s, n + 1 => by
    simp only [addG, List.length_append, length_addG (a + 1) (b + 1) (c + 1) (s + 1) n]
    simp; omega

theorem length_modaddG (P Q Nr n p : Nat) : (modaddG P Q Nr n p).length = 16 * n + 3 := by
  simp only [modaddG, selG, List.length_append, length_addG, length_copyG, length_notG,
    length_ccopyG, List.length_cons, List.length_nil]
  omega

theorem length_mulLoopG (Nr n : Nat) : ∀ Db Ab xb m p : Nat,
    (mulLoopG Nr n Db Ab xb m p).length = m * (33 * n + 6)
  | _, _, _, 0, _ => by simp [mulLoopG]
  | Db, Ab, xb, m + 1, p => by
    simp only [mulLoopG, List.length_append, length_ccopyG, length_modaddG, length_mulLoopG]
    have e : (m + 1) * (33 * n + 6) = m * (33 * n + 6) + (33 * n + 6) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem length_setMG (q Cr Mb n : Nat) : (setMG q Cr Mb n).length = n + 3 := by
  simp [setMG, length_ccopyG]

/-- Exact gate count of the in-place controlled multiplier. -/
theorem length_coreG (q Nr Cr Ir xb o w n : Nat) :
    (coreG q Nr Cr Ir xb o w n).length = 4 * (n + 3) + 4 * (w * (33 * n + 6)) + 4 * w := by
  simp only [coreG, setMsG, midG, mulOutG, List.length_append, List.length_reverse, length_setMG,
    length_mulLoopG, length_copyG]
  omega

/-! ### Locality and validity of the core -/

theorem coreG_touch (q Nr Cr Ir xb o w n : Nat) (hw : w < n) :
    Touch (fun i => i = q ∨ (Nr ≤ i ∧ i < Nr + n) ∨ (Cr ≤ i ∧ i < Cr + n) ∨ (Ir ≤ i ∧ i < Ir + n) ∨
      (xb ≤ i ∧ i < xb + w) ∨ (o ≤ i ∧ i < o + coreWork w n)) (coreG q Nr Cr Ir xb o w n) := by
  have sc_loc := mulOutRes_loc n w (o + 2 * n + w)
  unfold coreWork
  have tS : Touch (fun i => i = q ∨ (Nr ≤ i ∧ i < Nr + n) ∨ (Cr ≤ i ∧ i < Cr + n) ∨
      (Ir ≤ i ∧ i < Ir + n) ∨ (xb ≤ i ∧ i < xb + w) ∨ (o ≤ i ∧ i < o + (2 * n + w + mulOutSize n w)))
      (setMsG q Cr Ir o n) :=
    touch_append (touch_mono (fun i h => by omega) (setMG_touch q Cr o n (by omega)))
      (touch_mono (fun i h => by omega) (setMG_touch q Ir (o + n) n (by omega)))
  have ta := mulOutG_touch o xb w Nr n (o + 2 * n + w)
  have tb := mulOutG_touch (o + n) (o + 2 * n) w Nr n (o + 2 * n + w)
  unfold coreG midG
  refine touch_append (touch_append tS ?_) (touch_reverse tS)
  refine touch_append (touch_append (touch_append (touch_append ?_ ?_) ?_)
    (touch_append (touch_append ?_ ?_) ?_)) (touch_append ?_ ?_)
  · exact touch_mono (fun i h => by omega) ta
  · exact touch_mono (fun i h => by omega) (copyG_touch _ _ _)
  · exact touch_mono (fun i h => by omega) (touch_reverse ta)
  · exact touch_mono (fun i h => by omega) tb
  · exact touch_mono (fun i h => by omega) (copyG_touch _ _ _)
  · exact touch_mono (fun i h => by omega) (touch_reverse tb)
  · exact touch_mono (fun i h => by omega) (copyG_touch _ _ _)
  · exact touch_mono (fun i h => by omega) (copyG_touch _ _ _)

theorem coreG_valid (q Nr Cr Ir xb o w : Nat) (hL : CoreLayout q Nr Cr Ir xb o w (w + 1)) :
    Valid (coreG q Nr Cr Ir xb o w (w + 1)) := by
  obtain ⟨lX, lN, lC, lI, lq, lNX, lCX, lIX, lqX⟩ := hL
  unfold Out coreWork at *
  have sc_loc := mulOutRes_loc (w + 1) w (o + 2 * (w + 1) + w)
  have vS : Valid (setMsG q Cr Ir o (w + 1)) :=
    valid_append (setMG_valid q Cr o (w + 1) (by omega) (by omega) (by omega))
      (setMG_valid q Ir (o + (w + 1)) (w + 1) (by omega) (by omega) (by omega))
  have va := mulOutG_valid o xb w Nr (w + 1) (o + 2 * (w + 1) + w)
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
  have vb := mulOutG_valid (o + (w + 1)) (o + 2 * (w + 1)) w Nr (w + 1) (o + 2 * (w + 1) + w)
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
  unfold coreG midG
  refine valid_append (valid_append vS ?_) (valid_reverse vS)
  refine valid_append (valid_append (valid_append (valid_append va ?_) (valid_reverse va))
    (valid_append (valid_append vb ?_) (valid_reverse vb))) (valid_append ?_ ?_)
  all_goals exact copyG_valid _ _ _ (by omega)

end Arith
end Stage4
end PvsBQP
