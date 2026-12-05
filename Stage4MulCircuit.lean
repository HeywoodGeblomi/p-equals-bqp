import Stage4ModMul

/-!
# Stage 4 arithmetic, part 4: discharging `ModMulCircuitOpen` for general `N`

The verified register-level core `coreG` (Stage4ModMul.lean) reads the modulus `N`, the
multiplier `C` and its inverse `C⁻¹` from registers; its gate list depends only on the data
width `w`.  Here the constants are loaded into zeroed ancilla registers by `X` gates
(`loadG`), the core runs, and the loads are undone.  This gives `ModMulCleanSpec` for every
`N ≥ 2`, `N ≤ 2^w`, `a` coprime to `N`, every `j`, with ancilla count `kW w` depending only on
`w` and gate count `≤ 200 (w + j + 1)^2`, proving `ModMulCircuitOpen`.

Scope (honest): the constants `C = a^(2^j) mod N` and `C⁻¹ = a^((ord a N - 1)·2^j) mod N`
are computed OUTSIDE the circuit (by the function choosing the gates), exactly as
`ModMulCircuitOpen`'s own docstring describes ("hard-coded version").  The quantum core
itself is register-parameterized (`core_spec` quantifies over arbitrary register contents),
but no in-circuit modular exponentiation of `a` or in-circuit modular inverse is built here.
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev

/-! ### Bits of a number -/

def natBit (V t : Nat) : Bool := V / 2 ^ t % 2 == 1

theorem natBit_succ (V t : Nat) : natBit V (t + 1) = natBit (V / 2) t := by
  unfold natBit
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']

theorem toNat_mod_two (V : Nat) : (V % 2 == 1).toNat = V % 2 := by
  rcases Nat.mod_two_eq_zero_or_one V with h | h <;> simp [h]

theorem val_natBit : ∀ (n b V : Nat) (τ : Asg), (∀ t, t < n → τ (b + t) = natBit V t) →
    val τ b n = V % 2 ^ n
  | 0, _, V, _, _ => by simp [val, Nat.mod_one]
  | n + 1, b, V, τ, h => by
    show (τ b).toNat + 2 * val τ (b + 1) n = _
    have h0 : τ b = natBit V 0 := by have := h 0 (by omega); rwa [Nat.add_zero] at this
    rw [val_natBit n (b + 1) (V / 2) τ (fun t ht => by
      rw [← natBit_succ, show b + 1 + t = b + (t + 1) by omega]; exact h (t + 1) (by omega)), h0]
    unfold natBit
    rw [Nat.pow_zero, Nat.div_one, toNat_mod_two, Nat.pow_succ', Nat.mod_mul]

/-- A register holding `V < 2^n` has the bits of `V`. -/
theorem bits_of_val_eq (τ : Asg) (b n V : Nat) (hV : V < 2 ^ n) (h : val τ b n = V) :
    ∀ t, t < n → τ (b + t) = natBit V t := by
  have href : val (fun t => natBit V t) 0 n = V := by
    rw [val_natBit n 0 V _ (fun t _ => by rw [Nat.zero_add]), Nat.mod_eq_of_lt hV]
  intro t ht
  have := bits_of_val (h.trans href.symm) t ht
  rw [this, Nat.zero_add]

/-! ### Basis states -/

theorem envOf_cons0 {m : Nat} (c : Bool) (s : Bits m) : envOf (Bits.cons c s) 0 = c := by
  unfold envOf; rw [dif_t (by omega)]; rfl

theorem envOf_consS {m : Nat} (c : Bool) (s : Bits m) (i : Nat) :
    envOf (Bits.cons c s) (i + 1) = envOf s i := by
  unfold envOf
  by_cases h : i < m
  · rw [dif_t (by omega), dif_t h]; rfl
  · rw [dif_f (by omega), dif_f h]

theorem envOf_padZeros {m : Nat} (s : Bits m) : ∀ (k i : Nat),
    envOf (s.padZeros k) i = if i < k then false else envOf s (i - k)
  | 0, i => by simp [Bits.padZeros]
  | k + 1, 0 => by
    show envOf (Bits.cons false (s.padZeros k)) 0 = _
    rw [envOf_cons0, ite_t (by omega)]
  | k + 1, i + 1 => by
    show envOf (Bits.cons false (s.padZeros k)) (i + 1) = _
    rw [envOf_consS, envOf_padZeros s k i, show i + 1 - (k + 1) = i - k by omega]
    by_cases h : i < k
    · rw [ite_t h, ite_t (by omega)]
    · rw [ite_f h, ite_f (by omega)]

theorem envOf_natBits : ∀ (w v t : Nat), envOf (natBits w v) t = if t < w then natBit v t else false
  | 0, v, t => by simp [envOf]
  | w + 1, v, 0 => by
    show envOf (Bits.cons (v % 2 == 1) (natBits w (v / 2))) 0 = _
    rw [envOf_cons0, ite_t (by omega)]; simp [natBit]
  | w + 1, v, t + 1 => by
    show envOf (Bits.cons (v % 2 == 1) (natBits w (v / 2))) (t + 1) = _
    rw [envOf_consS, envOf_natBits w (v / 2) t, natBit_succ]
    by_cases h : t < w
    · rw [ite_t h, ite_t (by omega)]
    · rw [ite_f h, ite_f (by omega)]

/-- The input layout of `ModMulCleanSpec`: control, `k` zero ancillas, `w` data bits. -/
def inp (w k : Nat) (c : Bool) (v : Nat) : Bits (w + k + 1) := .cons c ((natBits w v).padZeros k)

theorem envOf_inp (w k : Nat) (c : Bool) (v i : Nat) :
    envOf (inp w k c v) i = if i = 0 then c else if i ≤ k then false
      else if i ≤ k + w then natBit v (i - k - 1) else false := by
  unfold inp
  cases i with
  | zero => rw [envOf_cons0]; simp
  | succ i =>
    rw [envOf_consS, envOf_padZeros, envOf_natBits]
    repeat' split
    all_goals first | rfl | (exfalso; omega) | (congr 1; omega)

/-! ### Loading a constant into a register by `X` gates -/

def loadG (b V : Nat) : Nat → List AG
  | 0 => []
  | n + 1 => (if natBit V 0 then [.x b] else []) ++ loadG (b + 1) (V / 2) n

def lpat (b V n i : Nat) : Bool := decide (b ≤ i ∧ i < b + n) && natBit V (i - b)

theorem loadG_spec : ∀ (b V n : Nat) (σ : Asg) (i : Nat),
    run (loadG b V n) σ i = (σ i ^^ lpat b V n i)
  | b, V, 0, σ, i => by
    show σ i = _
    unfold lpat; rw [decide_eq_false (by omega)]; simp
  | b, V, n + 1, σ, i => by
    show run ((if natBit V 0 then [AG.x b] else []) ++ loadG (b + 1) (V / 2) n) σ i = _
    rw [run_append, loadG_spec (b + 1) (V / 2) n]
    have h0 : run (if natBit V 0 then [AG.x b] else []) σ i = (σ i ^^ (decide (i = b) && natBit V 0)) := by
      cases natBit V 0
      · simp [run]
      · show (AG.x b).step σ i = _
        simp only [AG.step]
        by_cases e : i = b <;> simp [e]
    rw [h0]
    unfold lpat
    by_cases e : i = b
    · subst e
      rw [decide_eq_false (show ¬ (i + 1 ≤ i ∧ i < i + 1 + n) by omega),
        decide_eq_true (show i ≤ i ∧ i < i + (n + 1) by omega)]
      simp
    · have : decide (i = b) = false := by simp [e]
      rw [this]
      by_cases h : b ≤ i ∧ i < b + (n + 1)
      · have h' : b + 1 ≤ i ∧ i < b + 1 + n := by omega
        rw [show natBit (V / 2) (i - (b + 1)) = natBit V (i - b) by
          rw [← natBit_succ, show i - (b + 1) + 1 = i - b by omega], decide_eq_true h,
          decide_eq_true h']
        simp
      · have h' : ¬ (b + 1 ≤ i ∧ i < b + 1 + n) := by omega
        rw [decide_eq_false h, decide_eq_false h']
        simp

theorem length_loadG : ∀ (b V n : Nat), (loadG b V n).length ≤ n
  | _, _, 0 => Nat.le_refl _
  | b, V, n + 1 => by
    simp only [loadG, List.length_append]
    have := length_loadG (b + 1) (V / 2) n
    cases natBit V 0 <;> simp <;> omega

theorem loadG_touch : ∀ (b V n : Nat), Touch (fun i => b ≤ i ∧ i < b + n) (loadG b V n)
  | _, _, 0 => fun g hg => by simp [loadG] at hg
  | b, V, n + 1 => by
    refine touch_append ?_ (touch_mono (fun i h => by omega) (loadG_touch (b + 1) (V / 2) n))
    intro g hg
    cases hb : natBit V 0 <;> rw [hb] at hg <;> simp at hg
    subst hg; simp only [AG.all]; omega

theorem loadG_valid : ∀ (b V n : Nat), Valid (loadG b V n)
  | _, _, 0 => fun g hg => by simp [loadG] at hg
  | b, V, n + 1 => by
    refine valid_append ?_ (loadG_valid (b + 1) (V / 2) n)
    intro g hg
    cases hb : natBit V 0 <;> rw [hb] at hg <;> simp at hg
    subst hg; trivial

/-! ### The full controlled multiplier -/

/-- Ancilla count: three `(w+1)`-bit constant registers plus the core's work area. -/
def kW (w : Nat) : Nat := 3 * (w + 1) + coreWork w (w + 1)

def loadAll (N C I w : Nat) : List AG :=
  loadG 1 N (w + 1) ++ loadG (1 + (w + 1)) C (w + 1) ++ loadG (1 + 2 * (w + 1)) I (w + 1)

/-- Load `N`, `C`, `C⁻¹`; run the register-parameterized core; unload. -/
def mulL (N C I w : Nat) : List AG :=
  loadAll N C I w ++
    coreG 0 1 (1 + (w + 1)) (1 + 2 * (w + 1)) (kW w + 1) (1 + 3 * (w + 1)) w (w + 1) ++
    loadAll N C I w

def pat (N C I w i : Nat) : Bool :=
  lpat 1 N (w + 1) i ^^ lpat (1 + (w + 1)) C (w + 1) i ^^ lpat (1 + 2 * (w + 1)) I (w + 1) i

theorem loadAll_spec (N C I w : Nat) (σ : Asg) (i : Nat) :
    run (loadAll N C I w) σ i = (σ i ^^ pat N C I w i) := by
  unfold loadAll pat
  rw [run_append, run_append, loadG_spec, loadG_spec, loadG_spec]
  simp

theorem pat_out (N C I w i : Nat) (h : i = 0 ∨ 1 + 3 * (w + 1) ≤ i) : pat N C I w i = false := by
  unfold pat lpat
  rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]
  simp

theorem pat_reg (N C I w b V t : Nat) (ht : t < w + 1)
    (hb : (b = 1 ∧ V = N) ∨ (b = 1 + (w + 1) ∧ V = C) ∨ (b = 1 + 2 * (w + 1) ∧ V = I)) :
    pat N C I w (b + t) = natBit V t := by
  unfold pat lpat
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [decide_eq_true (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
      show 1 + t - 1 = t by omega]; simp
  · rw [decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_false (by omega),
      show 1 + (w + 1) + t - (1 + (w + 1)) = t by omega]; simp
  · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true (by omega),
      show 1 + 2 * (w + 1) + t - (1 + 2 * (w + 1)) = t by omega]; simp

theorem mulL_layout (w : Nat) :
    CoreLayout 0 1 (1 + (w + 1)) (1 + 2 * (w + 1)) (kW w + 1) (1 + 3 * (w + 1)) w (w + 1) := by
  unfold CoreLayout Out kW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem mulL_touch (N C I w : Nat) : Touch (· < w + kW w + 1) (mulL N C I w) := by
  have tl : Touch (· < w + kW w + 1) (loadAll N C I w) := by
    unfold loadAll kW
    refine touch_append (touch_append ?_ ?_) ?_ <;>
      exact touch_mono (fun i h => by omega) (loadG_touch _ _ _)
  unfold mulL
  refine touch_append (touch_append tl ?_) tl
  exact touch_mono (fun i h => by unfold kW at *; omega) (coreG_touch _ _ _ _ _ _ w (w + 1) (by omega))

theorem mulL_valid (N C I w : Nat) : Valid (mulL N C I w) := by
  have vl : Valid (loadAll N C I w) :=
    valid_append (valid_append (loadG_valid _ _ _) (loadG_valid _ _ _)) (loadG_valid _ _ _)
  exact valid_append (valid_append vl (coreG_valid _ _ _ _ _ _ w (mulL_layout w))) vl

theorem mulL_length (N C I w : Nat) : (mulL N C I w).length ≤ 132 * (w * w) + 170 * w + 22 := by
  have l1 := length_loadG 1 N (w + 1)
  have l2 := length_loadG (1 + (w + 1)) C (w + 1)
  have l3 := length_loadG (1 + 2 * (w + 1)) I (w + 1)
  have lc := length_coreG 0 1 (1 + (w + 1)) (1 + 2 * (w + 1)) (kW w + 1) (1 + 3 * (w + 1)) w (w + 1)
  have e : w * (33 * (w + 1) + 6) = 33 * (w * w) + 39 * w := by
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm w 33 w]; omega
  unfold mulL loadAll
  simp only [List.length_append]
  omega

/-- **Register-level correctness of the full circuit (proved).**  For any `N ≥ 2` with
    `N ≤ 2^w`, any `C, C⁻¹ < N` with `C·C⁻¹ ≡ 1 (mod N)`, and any data value `v < N`: on
    control `c`, zero ancillas and data `v`, the compiled circuit outputs control `c`, zero
    ancillas, and data `C·v mod N` if `c`, else `v`. -/
theorem mulL_spec (N C I w : Nat) (c : Bool) (v : Nat) (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w)
    (hC : C < N) (hI : I < N) (hCI : C * I % N = 1) (hv : v < N) :
    forward (compile (w + kW w + 1) (mulL N C I w)) (inp w (kW w) c v) =
      inp w (kW w) c (if c then C * v % N else v) := by
  apply bits_ext_envOf
  rw [envOf_forward_compile _ (mulL_touch N C I w) (mulL_valid N C I w)]
  funext i
  unfold mulL
  rw [run_append, run_append, loadAll_spec]
  have hk : kW w = 3 * (w + 1) + coreWork w (w + 1) := rfl
  have h2w : 2 ^ w < 2 ^ (w + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos w; omega
  -- after loading
  have reg : ∀ b V t, ((b = 1 ∧ V = N) ∨ (b = 1 + (w + 1) ∧ V = C) ∨ (b = 1 + 2 * (w + 1) ∧ V = I)) →
      t < w + 1 → run (loadAll N C I w) (envOf (inp w (kW w) c v)) (b + t) = natBit V t := by
    intro b V t hb ht
    rw [loadAll_spec, envOf_inp, pat_reg N C I w b V t ht hb, ite_f (by omega), ite_t (by omega)]
    simp
  have regval : ∀ b V, ((b = 1 ∧ V = N) ∨ (b = 1 + (w + 1) ∧ V = C) ∨ (b = 1 + 2 * (w + 1) ∧ V = I)) →
      V < N + 1 → val (run (loadAll N C I w) (envOf (inp w (kW w) c v))) b (w + 1) = V := by
    intro b V hb hV
    rw [val_natBit (w + 1) b V _ (fun t ht => reg b V t hb ht), Nat.mod_eq_of_lt (by omega)]
  have vN := regval 1 N (Or.inl ⟨rfl, rfl⟩) (by omega)
  have vC := regval (1 + (w + 1)) C (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by omega)
  have vI := regval (1 + 2 * (w + 1)) I (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by omega)
  have vX : val (run (loadAll N C I w) (envOf (inp w (kW w) c v))) (kW w + 1) w = v := by
    rw [val_natBit w (kW w + 1) v _ (fun t ht => by
      rw [loadAll_spec, envOf_inp, pat_out N C I w _ (by omega), ite_f (by omega), ite_f (by omega),
        ite_t (by omega), show kW w + 1 + t - kW w - 1 = t by omega]; simp),
      Nat.mod_eq_of_lt (by omega)]
  have hq : run (loadAll N C I w) (envOf (inp w (kW w) c v)) 0 = c := by
    rw [loadAll_spec, envOf_inp, pat_out N C I w 0 (Or.inl rfl), ite_t rfl]; simp
  have hz : ∀ i, 1 + 3 * (w + 1) ≤ i → i < 1 + 3 * (w + 1) + coreWork w (w + 1) →
      run (loadAll N C I w) (envOf (inp w (kW w) c v)) i = false := by
    intro i a b
    rw [loadAll_spec, envOf_inp, pat_out N C I w i (Or.inr a), ite_f (by omega), ite_t (by omega)]
    rfl
  obtain ⟨fr, hval⟩ := core_spec 0 1 (1 + (w + 1)) (1 + 2 * (w + 1)) (kW w + 1) (1 + 3 * (w + 1)) w
    (mulL_layout w) _ hz (by rw [vN]; exact hNw) (by rw [vC, vN]; exact hC) (by rw [vI, vN]; exact hI)
    (by rw [vC, vI, vN]; exact hCI) (by rw [vX, vN]; exact hv)
  rw [vC, vN, vX, hq] at hval
  have hv' : (if c then C * v % N else v) < 2 ^ w := by
    cases c
    · simp; omega
    · simp; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hNw
  by_cases hX : kW w + 1 ≤ i ∧ i < kW w + 1 + w
  · have := bits_of_val_eq _ _ _ _ hv' hval (i - (kW w + 1)) (by omega)
    rw [show kW w + 1 + (i - (kW w + 1)) = i by omega] at this
    rw [this, pat_out N C I w i (Or.inr (by omega)), envOf_inp, ite_f (show ¬ i = 0 by omega),
      ite_f (show ¬ i ≤ kW w by omega), ite_t (show i ≤ kW w + w by omega),
      show i - kW w - 1 = i - (kW w + 1) by omega]
    simp
  · rw [fr i hX, loadAll_spec, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, envOf_inp, envOf_inp]
    repeat' split
    all_goals first | rfl | (exfalso; omega)

/-! ### Discharging `ModMulCircuitOpen` -/

/-- The controlled multiplier by `a^(2^j)` mod `N`: constants loaded by `X` gates. -/
def ctrlU (N a j w : Nat) : List (QGate (w + kW w + 1)) :=
  compile (w + kW w + 1) (mulL N (a ^ (2 ^ j) % N) (a ^ ((ord a N - 1) * 2 ^ j) % N) w)

theorem inv_const {N a j : Nat} (hN : 2 ≤ N) (hcop : Nat.Coprime a N) :
    a ^ (2 ^ j) % N * (a ^ ((ord a N - 1) * 2 ^ j) % N) % N = 1 := by
  obtain ⟨o1, _, o3, _⟩ := ord_spec hN hcop
  rw [← Nat.mul_mod, ← Nat.pow_add]
  obtain ⟨r, hr⟩ : ∃ r, ord a N = r + 1 := ⟨ord a N - 1, by omega⟩
  rw [hr] at o3 ⊢
  have e : 2 ^ j + (r + 1 - 1) * 2 ^ j = (r + 1) * 2 ^ j + 0 := by
    rw [Nat.add_mul, Nat.one_mul, show r + 1 - 1 = r by omega]; omega
  rw [e, pow_mul_add_mod hN o3, Nat.pow_zero, Nat.mod_eq_of_lt (by omega)]

/-- **`ModMulCleanSpec` for general `N` (proved).** -/
theorem ctrlU_spec (N a j w : Nat) (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w) (hcop : Nat.Coprime a N) :
    ModMulCleanSpec N a w (kW w) j (ctrlU N a j w) := by
  refine ⟨hfree_compile _ _, fun i _ => ⟨?_, ?_⟩⟩
  · have := mulL_spec N (a ^ (2 ^ j) % N) (a ^ ((ord a N - 1) * 2 ^ j) % N) w false (a ^ i % N) hN hNw
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (inv_const hN hcop) (Nat.mod_lt _ (by omega))
    exact this
  · have := mulL_spec N (a ^ (2 ^ j) % N) (a ^ ((ord a N - 1) * 2 ^ j) % N) w true (a ^ i % N) hN hNw
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (inv_const hN hcop) (Nat.mod_lt _ (by omega))
    rw [ite_t rfl, ← Nat.mul_mod, ← Nat.pow_add, Nat.add_comm (2 ^ j) i] at this
    exact this

/-- **Polynomial gate count (proved):** `≤ 200 (w + j + 1)^2`. -/
theorem ctrlU_length (N a j w : Nat) : (ctrlU N a j w).length ≤ 200 * (w + j + 1) ^ 2 := by
  have h1 := length_compile (w + kW w + 1) (mulL N (a ^ (2 ^ j) % N) (a ^ ((ord a N - 1) * 2 ^ j) % N) w)
  have h2 := mulL_length N (a ^ (2 ^ j) % N) (a ^ ((ord a N - 1) * 2 ^ j) % N) w
  have h3 : (w + 1) ^ 2 ≤ (w + j + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 : (w + 1) ^ 2 = w * w + 2 * w + 1 := by
    rw [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  unfold ctrlU
  omega

/-- **`ModMulCircuitOpen` holds (proved, no new axioms).**  Ancillas `kW w` depend only on `w`;
    gate count `≤ 200 (w + j + 1)^2`. -/
theorem modMulCircuit : ModMulCircuitOpen :=
  ⟨kW, ctrlU, 200, 2, fun N a j w hN hNw hcop => ⟨ctrlU_length N a j w, ctrlU_spec N a j w hN hNw hcop⟩⟩

/-- `ModMulCleanSpec`'s orbit form for the general-`N` circuit (via `modMul_to_clean`). -/
theorem ctrlU_clean (N a j w : Nat) (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w) (hcop : Nat.Coprime a N) :
    CleanCtrlSpec (padMap (kW w) (mulInvPerm N a 0 w)) ((natBits w 1).padZeros (kW w)) (ord a N)
      (2 ^ j) (ctrlU N a j w) :=
  modMul_to_clean hN hNw hcop _ (ctrlU_spec N a j w hN hNw hcop)

end Arith

section GeneralN
open RealEnc Kitaev Lean.Grind Analytic
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **Stage 3 amplified, instantiated with the verified general-`N` multiplier (proved).**
    For every `N ≥ 2`, `N ≤ 2^w`, and good base `a`, the clean-ancilla Stage 3 statement holds
    with the explicit circuits `Arith.ctrlU N a j w` (ancillas `Arith.kW w`, gate count
    `≤ 200 (w + j + 1)^2` each, `Arith.ctrlU_length`).  This is a statement about the repo's
    abstract model (`TrigModel`, `KitSuccess`); it does NOT assert that factoring is in BQP. -/
theorem stage3_amplified_general (T : TrigModel F) {N a w : Nat} (hN : 2 ≤ N)
    (hNw : N ≤ 2 ^ w) (hg : IsGoodBase N a) :
    ∃ S K : Nat, K ≤ 3 * (Nat.log2 N + 1) ∧ S ≤ 256 * (Nat.log2 (24 * numLevels N) + 1) ∧
      (2 / 3 : F) ≤ kssum (kitSched S (numLevels N)).length K (fun oss =>
        (oss.map (runLawClean (F := F) N w (Arith.kW w) S (fun j => Arith.ctrlU N a j w))).foldl
          (· * ·) 1 *
          ind (∃ os ∈ oss, KitSuccess T (ord a N) S (numLevels N) os)) :=
  stage3_amplified_clean T hN hNw hg (fun j => Arith.ctrlU N a j w)
    (fun j _ => Arith.ctrlU_spec N a j w hN hNw hg.1)

end GeneralN

end Stage4
end PvsBQP
