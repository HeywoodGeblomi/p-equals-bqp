import Properties

namespace PvsBQP

/-! Core-only replacements for the Mathlib tactics `set` and `by_contra` used below. -/
syntax "set " ident (" : " term)? " := " term : tactic
macro_rules
  | `(tactic| set $x:ident : $t := $e) =>
    `(tactic| (let $x : $t := $e; have hset : ($e : $t) = $x := rfl; (try simp only [hset] at *); clear hset))
  | `(tactic| set $x:ident := $e) =>
    `(tactic| (let $x := $e; have hset : $e = $x := rfl; (try simp only [hset] at *); clear hset))
macro "by_contra " h:ident : tactic =>
  `(tactic| (apply Classical.byContradiction; intro $h:ident))

/-! ### 1. Extended Euclidean Algorithm, Bézout's Identity, and Euclid's Lemma -/

def egcdAux : Nat → Nat → Nat × Int × Int
  | 0, b => (b, 0, 1)
  | a + 1, b =>
    let res := egcdAux (b % (a + 1)) (a + 1)
    (res.1, res.2.2 - (((b / (a + 1)) : Nat) : Int) * res.2.1, res.2.1)
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

theorem egcdAux_spec : ∀ (a b : Nat),
    let res := egcdAux a b
    res.1 ∣ a ∧ res.1 ∣ b ∧
      ((res.1 : Nat) : Int) = res.2.1 * ((a : Nat) : Int) + res.2.2 * ((b : Nat) : Int)
  | 0, b => by
    simp [egcdAux]
  | a + 1, b => by
    have ih := egcdAux_spec (b % (a + 1)) (a + 1)
    simp only [egcdAux]
    refine ⟨ih.2.1, ?_, ?_⟩
    · have hmod := Nat.div_add_mod b (a + 1)
      let ⟨k1, hk1⟩ := ih.2.1
      let ⟨k2, hk2⟩ := ih.1
      refine ⟨k1 * (b / (a + 1)) + k2, ?_⟩
      rw [Nat.mul_add, ← Nat.mul_assoc, ← hk1, ← hk2, hmod]
    · have hdiv : (((a + 1) : Nat) : Int) * (((b / (a + 1)) : Nat) : Int) +
          (((b % (a + 1)) : Nat) : Int) = ((b : Nat) : Int) := by
        have := congrArg (fun n : Nat => (n : Int)) (Nat.div_add_mod b (a + 1))
        simpa [Int.natCast_add, Int.natCast_mul] using this
      set res := egcdAux (b % (a + 1)) (a + 1)
      set A : Int := (((a + 1) : Nat) : Int)
      set Q : Int := (((b / (a + 1)) : Nat) : Int)
      set R : Int := (((b % (a + 1)) : Nat) : Int)
      set B : Int := ((b : Nat) : Int)
      have hB : B = A * Q + R := hdiv.symm
      have hmul : (Q * res.2.1) * A = res.2.1 * (A * Q) := by
        rw [Int.mul_comm Q res.2.1, Int.mul_assoc, Int.mul_comm Q A]
      have hlin : (res.2.2 - Q * res.2.1) * A + res.2.1 * B =
          res.2.1 * R + res.2.2 * A := by
        rw [hB, Int.sub_mul, Int.mul_add, hmul]
        omega
      rw [hlin]
      exact ih.2.2
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

theorem dvd_one_eq_one {n : Nat} (h : n ∣ 1) : n = 1 :=
  Nat.dvd_one.mp h

theorem euclid_lemma {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  by_cases ha : a = 0
  · subst ha
    simp only [Nat.gcd_zero_left] at hcop
    subst hcop
    simpa using hdvd
  · have hspec := egcdAux_spec a b
    set res := egcdAux a b
    have hg1 : res.1 ∣ 1 := by
      rw [← hcop]
      exact Nat.dvd_gcd hspec.1 hspec.2.1
    have hgEq : res.1 = 1 := dvd_one_eq_one hg1
    have hbez : (1 : Int) = res.2.1 * ((a : Nat) : Int) + res.2.2 * ((b : Nat) : Int) := by
      have h := hspec.2.2
      rw [hgEq] at h
      exact h
    let ⟨k, hk⟩ := hdvd
    have hbc : ((b : Nat) : Int) * ((c : Nat) : Int) = ((a : Nat) : Int) * ((k : Nat) : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hk
      simpa [Int.natCast_mul] using this
    let q : Int := res.2.1 * ((c : Nat) : Int) + res.2.2 * ((k : Nat) : Int)
    have hcq : ((c : Nat) : Int) = ((a : Nat) : Int) * q := by
      have h1 : ((c : Nat) : Int) =
          (res.2.1 * ((a : Nat) : Int) + res.2.2 * ((b : Nat) : Int)) * ((c : Nat) : Int) := by
        rw [← hbez, Int.one_mul]
      rw [h1, Int.add_mul, Int.mul_assoc res.2.2, hbc]
      dsimp only [q]
      rw [Int.mul_add]
      have t1 : res.2.1 * ((a : Nat) : Int) * ((c : Nat) : Int) =
          ((a : Nat) : Int) * (res.2.1 * ((c : Nat) : Int)) := by
        rw [Int.mul_comm res.2.1 (((a : Nat) : Int)), Int.mul_assoc]
      have t2 : res.2.2 * (((a : Nat) : Int) * ((k : Nat) : Int)) =
          ((a : Nat) : Int) * (res.2.2 * ((k : Nat) : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm res.2.2 (((a : Nat) : Int)), Int.mul_assoc]
      rw [t1, t2]
    cases hq : q with
    | ofNat m =>
      rw [hq, Int.ofNat_eq_natCast, ← Int.natCast_mul] at hcq
      exact ⟨m, Int.ofNat.inj hcq⟩
    | negSucc m =>
      rw [hq, Int.negSucc_eq, Int.mul_neg] at hcq
      have hsucc : ((m : Int) + 1) = (((m + 1) : Nat) : Int) := by simp [Int.natCast_add]
      rw [hsucc, ← Int.natCast_mul] at hcq
      have hpos : 0 < a * (m + 1) := Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.succ_pos m)
      omega

/-! ### 2. Shor's Order-to-Factor Reduction -/

/-- If `a^(2m) ≡ 1 (mod N)` and `a^m ≢ ±1 (mod N)`, then `gcd(a^m - 1, N)` is a
    nontrivial divisor of `N`. -/
theorem shor_split_of_even_order {N a m : Nat}
    (hN : 2 ≤ N)
    (hOrder : a ^ (2 * m) % N = 1)
    (hNeOne : a ^ m % N ≠ 1)
    (hNeNegOne : a ^ m % N ≠ N - 1) :
    let g := Nat.gcd (a ^ m - 1) N
    2 ≤ g ∧ g < N ∧ g ∣ N := by
  set x := a ^ m
  have hx2mod : (x * x) % N = 1 := by
    have hpow : a ^ (2 * m) = x * x := by
      rw [Nat.two_mul, Nat.pow_add]
    rwa [hpow] at hOrder
  have hxPos : 1 ≤ x := by
    by_contra h0
    have hx0 : x = 0 := by omega
    rw [hx0] at hx2mod
    simp at hx2mod
  have hdvdProd : N ∣ (x - 1) * (x + 1) := by
    have hsq : (x - 1) * (x + 1) = x * x - 1 := by
      cases x with
      | zero => omega
      | succ y =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        omega
    rw [hsq]
    have hdm := Nat.div_add_mod (x * x) N
    rw [hx2mod] at hdm
    refine ⟨x * x / N, ?_⟩
    omega
  set g := Nat.gcd (x - 1) N
  have hgDvdN : g ∣ N := Nat.gcd_dvd_right (x - 1) N
  have hgDvdXm1 : g ∣ x - 1 := Nat.gcd_dvd_left (x - 1) N
  have hgPos : 0 < g := by
    let ⟨k, hk⟩ := hgDvdN
    by_contra h0
    have hg0 : g = 0 := by omega
    rw [hg0] at hk
    simp at hk
    omega
  have hgLeN : g ≤ N := Nat.le_of_dvd (by omega) hgDvdN
  have hgNeN : g ≠ N := by
    intro hEq
    rw [hEq] at hgDvdXm1
    let ⟨k, hk⟩ := hgDvdXm1
    have hxEq : x = N * k + 1 := by omega
    have hmod : x % N = 1 := by
      rw [hxEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact hNeOne hmod
  have hgNeOne : g ≠ 1 := by
    intro hEq
    have hcop : Nat.gcd N (x - 1) = 1 := by rw [Nat.gcd_comm]; exact hEq
    have hDvdXp1 : N ∣ x + 1 := euclid_lemma hcop hdvdProd
    let ⟨k, hk⟩ := hDvdXp1
    have hxEq : x = N * (k - 1) + (N - 1) := by
      have hmul : N * k = N * (k - 1) + N := by
        cases k with
        | zero => simp at hk
        | succ k' => simp [Nat.mul_succ]
      omega
    have hmod : x % N = N - 1 := by
      rw [hxEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact hNeNegOne hmod
  exact ⟨by omega, by omega, hgDvdN⟩

/-! ### 3. Continued Fractions and Legendre's Theorem -/

theorem div_mod_unique {n m q r : Nat} (hr : r < m) (h : n = m * q + r) :
    n / m = q ∧ n % m = r := by
  have hdm := Nat.div_add_mod n m
  have hmlt : n % m < m := Nat.mod_lt n (by omega)
  have hq : n / m = q := by
    by_cases h1 : n / m < q
    · have hle : m * (n / m + 1) ≤ m * q := Nat.mul_le_mul_left m h1
      rw [Nat.mul_succ] at hle
      omega
    · by_cases h2 : q < n / m
      · have hle : m * (q + 1) ≤ m * (n / m) := Nat.mul_le_mul_left m h2
        rw [Nat.mul_succ] at hle
        omega
      · omega
  rw [hq] at hdm
  exact ⟨hq, by omega⟩

def cfTerms : Nat → Nat → List Nat
  | _, 0 => []
  | p, q + 1 => (p / (q + 1)) :: cfTerms (q + 1) (p % (q + 1))
termination_by _ q => q
decreasing_by
  exact Nat.mod_lt p (Nat.succ_pos q)

theorem cfTerms_pos {p q : Nat} (hq : 0 < q) :
    cfTerms p q = (p / q) :: cfTerms q (p % q) := by
  cases q with
  | zero => omega
  | succ _ => simp only [cfTerms]

theorem cfTerms_scale {d : Nat} (hd : 0 < d) :
    ∀ (a b : Nat), cfTerms (d * a) (d * b) = cfTerms a b
  | a, 0 => by simp [cfTerms]
  | a, b + 1 => by
    have hpos : 0 < d * (b + 1) := Nat.mul_pos hd (Nat.succ_pos b)
    have hdm : d * a = d * (b + 1) * (a / (b + 1)) + d * (a % (b + 1)) := by
      have h := congrArg (d * ·) (Nat.div_add_mod a (b + 1))
      rw [Nat.mul_add, ← Nat.mul_assoc] at h
      exact h.symm
    have hlt : d * (a % (b + 1)) < d * (b + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mod_lt a (Nat.succ_pos b)) hd
    have ⟨hdiv, hmod⟩ := div_mod_unique hlt hdm
    rw [cfTerms_pos hpos, hdiv, hmod, cfTerms_pos (Nat.succ_pos b)]
    rw [cfTerms_scale hd (b + 1) (a % (b + 1))]
termination_by _ b => b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b)

/-- Continuant matrix `[[h, h'], [k, k']]` representing convergent `h/k` and predecessor `h'/k'`. -/
structure CFMat where
  h : Nat
  h' : Nat
  k : Nat
  k' : Nat

def evalMat : List Nat → CFMat
  | [] => ⟨1, 0, 0, 1⟩
  | c :: cs =>
    let m := evalMat cs
    ⟨c * m.h + m.k, c * m.h' + m.k', m.h, m.h'⟩

def AllPos : List Nat → Prop
  | [] => True
  | c :: cs => 1 ≤ c ∧ AllPos cs

def LastPos : List Nat → Prop
  | [] => False
  | [c] => 1 ≤ c
  | _ :: d :: rest => LastPos (d :: rest)

def LastGeTwo : List Nat → Prop
  | [] => False
  | [c] => 2 ≤ c
  | _ :: d :: rest => LastGeTwo (d :: rest)

theorem lastPos_of_lastGeTwo : ∀ (cs : List Nat), LastGeTwo cs → LastPos cs
  | [], h => False.elim h
  | [_], hc => by simp only [LastGeTwo] at hc; simp only [LastPos]; omega
  | _ :: d :: rest, h => lastPos_of_lastGeTwo (d :: rest) h

theorem gcd_mod_eq_one {a b : Nat} (h : Nat.gcd a b = 1) : Nat.gcd b (a % b) = 1 := by
  have hdvd : Nat.gcd b (a % b) ∣ 1 := by
    rw [← h]
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left b (a % b))
    let ⟨k1, hk1⟩ := Nat.gcd_dvd_left b (a % b)
    let ⟨k2, hk2⟩ := Nat.gcd_dvd_right b (a % b)
    refine ⟨k1 * (a / b) + k2, ?_⟩
    rw [Nat.mul_add, ← Nat.mul_assoc, ← hk1, ← hk2, Nat.div_add_mod]
  exact dvd_one_eq_one hdvd

theorem evalMat_cfTerms : ∀ (a b : Nat), 0 < b → Nat.gcd a b = 1 →
    (evalMat (cfTerms a b)).h = a ∧ (evalMat (cfTerms a b)).k = b
  | a, b, hb, hcop => by
    rw [cfTerms_pos hb]
    by_cases hrem : a % b = 0
    · have hbDvdA : b ∣ a := by
        refine ⟨a / b, ?_⟩
        have hdm := Nat.div_add_mod a b
        rw [hrem] at hdm
        omega
      have hb1 : b = 1 := dvd_one_eq_one (by rw [← hcop]; exact Nat.dvd_gcd hbDvdA (Nat.dvd_refl b))
      subst hb1
      rw [Nat.mod_one]
      simp [cfTerms, evalMat]
    · have ih := evalMat_cfTerms b (a % b) (Nat.pos_of_ne_zero hrem) (gcd_mod_eq_one hcop)
      simp only [evalMat, ih.1, ih.2]
      refine ⟨?_, trivial⟩
      rw [Nat.mul_comm (a / b) b, Nat.div_add_mod]
termination_by _ b => b
decreasing_by
  exact Nat.mod_lt a hb

theorem cfTerms_gt_props : ∀ (x y : Nat), 0 < y → y < x →
    cfTerms x y ≠ [] ∧ AllPos (cfTerms x y) ∧ LastGeTwo (cfTerms x y)
  | x, y, hy, hxy => by
    rw [cfTerms_pos hy]
    have hqPos : 1 ≤ x / y := by
      have hdm := Nat.div_add_mod x y
      have hmodlt := Nat.mod_lt x hy
      by_contra h0
      have hq0 : x / y = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
      rw [hq0] at hdm
      omega
    by_cases hrem : x % y = 0
    · rw [hrem]
      simp only [cfTerms]
      have hq2 : 2 ≤ x / y := by
        have hdm := Nat.div_add_mod x y
        rw [hrem] at hdm
        by_contra hlt2
        have hq1 : x / y = 1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp hlt2)) hqPos
        rw [hq1] at hdm
        omega
      exact ⟨by simp, ⟨hqPos, trivial⟩, hq2⟩
    · have hih := cfTerms_gt_props y (x % y) (Nat.pos_of_ne_zero hrem) (Nat.mod_lt x hy)
      refine ⟨by simp, ⟨hqPos, hih.2.1⟩, ?_⟩
      cases hcf : cfTerms y (x % y) with
      | nil => exact absurd hcf hih.1
      | cons _ _ =>
        rw [hcf] at hih
        exact hih.2.2
termination_by _ y => y
decreasing_by
  exact Nat.mod_lt x hy

theorem evalMat_det (cs : List Nat) :
    let m := evalMat cs
    (((m.h * m.k') : Nat) : Int) - (((m.h' * m.k) : Nat) : Int) =
      if cs.length % 2 = 0 then 1 else -1 := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    simp only [evalMat, List.length_cons]
    set m := evalMat cs
    have h1 : ((((c * m.h + m.k) * m.h') : Nat) : Int) - ((((c * m.h' + m.k') * m.h) : Nat) : Int) =
        -((((m.h * m.k') : Nat) : Int) - (((m.h' * m.k) : Nat) : Int)) := by
      simp only [Int.natCast_add, Int.natCast_mul]
      rw [Int.add_mul, Int.add_mul]
      have hc : ((c : Nat) : Int) * ((m.h : Nat) : Int) * ((m.h' : Nat) : Int) =
          ((c : Nat) : Int) * ((m.h' : Nat) : Int) * ((m.h : Nat) : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (((m.h : Nat) : Int)) (((m.h' : Nat) : Int)), ← Int.mul_assoc]
      rw [hc, Int.mul_comm (((m.k : Nat) : Int)) (((m.h' : Nat) : Int)),
          Int.mul_comm (((m.k' : Nat) : Int)) (((m.h : Nat) : Int))]
      omega
    rw [h1, ih]
    by_cases hpar : cs.length % 2 = 0
    · have hpar' : (cs.length + 1) % 2 ≠ 0 := by omega
      simp [hpar, hpar']
    · have hpar' : (cs.length + 1) % 2 = 0 := by omega
      simp [hpar, hpar']

theorem evalMat_h'_le_h_of_allPos : ∀ (cs : List Nat),
    cs ≠ [] → AllPos cs →
    (evalMat cs).h' ≤ (evalMat cs).h ∧ (evalMat cs).k' ≤ (evalMat cs).k
  | [], hne, _ => absurd rfl hne
  | [_], _, ⟨hc, _⟩ => by simp [evalMat, hc]
  | c :: d :: rest, _, ⟨hc, hrest⟩ => by
    have ih := evalMat_h'_le_h_of_allPos (d :: rest) (by simp) hrest
    simp only [evalMat]
    exact ⟨Nat.add_le_add (Nat.mul_le_mul_left c ih.1) ih.2, ih.1⟩

theorem evalMat_k'_le_k : ∀ (cs : List Nat),
    cs ≠ [] → AllPos cs.tail → (evalMat cs).k' ≤ (evalMat cs).k
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp [evalMat]
  | _ :: d :: rest, _, hpos => (evalMat_h'_le_h_of_allPos (d :: rest) (by simp) hpos).1

theorem evalMat_apply_order (cs : List Nat) (u v : Nat)
    (hv : 0 < v) (hvu : v < u) (hpos : AllPos cs) :
    let m := evalMat cs
    0 < m.k * u + m.k' * v ∧ m.k * u + m.k' * v < m.h * u + m.h' * v := by
  induction cs with
  | nil => simp [evalMat, hv, hvu]
  | cons c cs ih =>
    have ⟨hc, hcs⟩ := hpos
    have ⟨hQpos, hQP⟩ := ih hcs
    simp only [evalMat]
    set m := evalMat cs
    have hP : (c * m.h + m.k) * u + (c * m.h' + m.k') * v =
        c * (m.h * u + m.h' * v) + (m.k * u + m.k' * v) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_add]
      omega
    rw [hP]
    have hge : m.h * u + m.h' * v ≤ c * (m.h * u + m.h' * v) := by
      have := Nat.mul_le_mul_right (m.h * u + m.h' * v) hc
      simpa using this
    omega

theorem cfTerms_evalMat_append :
    ∀ (cs : List Nat) (u v : Nat),
      0 < v → v < u → AllPos cs.tail →
      let m := evalMat cs
      cfTerms (m.h * u + m.h' * v) (m.k * u + m.k' * v) = cs ++ cfTerms u v
  | [], u, v, _, _, _ => by simp [evalMat]
  | c :: cs, u, v, hv, hvu, hpos => by
    have ⟨hQpos, hQP⟩ := evalMat_apply_order cs u v hv hvu hpos
    simp only [evalMat, List.cons_append]
    set m := evalMat cs
    set P := m.h * u + m.h' * v
    set Q := m.k * u + m.k' * v
    have hTop : (c * m.h + m.k) * u + (c * m.h' + m.k') * v = P * c + Q := by
      dsimp only [P, Q]
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc,
          Nat.mul_comm (m.h * u + m.h' * v) c, Nat.mul_add]
      omega
    rw [hTop, cfTerms_pos (by omega)]
    have ⟨hdiv, hmod⟩ := div_mod_unique hQP (rfl : P * c + Q = P * c + Q)
    rw [hdiv, hmod]
    have htail : AllPos cs.tail := by
      cases cs with
      | nil => trivial
      | cons _ _ => exact hpos.2
    dsimp only [P, Q]
    rw [cfTerms_evalMat_append cs u v hv hvu htail]

def flipParity : List Nat → List Nat
  | [] => []
  | [c] => [c - 1, 1]
  | c :: d :: rest => c :: flipParity (d :: rest)

theorem flipParity_ne_nil : ∀ (cs : List Nat), cs ≠ [] → flipParity cs ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [flipParity]
  | _ :: _ :: _, _ => by simp [flipParity]

theorem flipParity_length : ∀ (cs : List Nat), cs ≠ [] →
    (flipParity cs).length = cs.length + 1
  | [], h => absurd rfl h
  | [_], _ => by simp [flipParity]
  | _ :: d :: rest, _ => by
    simp only [flipParity, List.length_cons]
    rw [flipParity_length (d :: rest) (by simp)]
    simp

theorem flipParity_evalMat : ∀ (cs : List Nat), LastPos cs →
    (evalMat (flipParity cs)).h = (evalMat cs).h ∧
    (evalMat (flipParity cs)).k = (evalMat cs).k
  | [], h => False.elim h
  | [_], hc => by
    simp only [LastPos] at hc
    simp only [flipParity, evalMat]
    refine ⟨?_, ?_⟩ <;> first | rfl | trivial | omega
  | _ :: d :: rest, hlast => by
    have ih := flipParity_evalMat (d :: rest) hlast
    simp only [flipParity, evalMat, ih.1, ih.2]
    refine ⟨?_, ?_⟩ <;> first | rfl | trivial

theorem flipParity_allPos : ∀ (cs : List Nat), AllPos cs → LastGeTwo cs →
    AllPos (flipParity cs)
  | [], _, h => False.elim h
  | [_], _, hc => by
    simp only [LastGeTwo] at hc
    simp only [flipParity, AllPos]
    exact ⟨by omega, by omega, trivial⟩
  | _ :: d :: rest, ⟨hc, hrest⟩, hlast => by
    simp only [flipParity, AllPos]
    exact ⟨hc, flipParity_allPos (d :: rest) hrest hlast⟩

theorem flipParity_allPos_tail : ∀ (cs : List Nat),
    cs ≠ [] → AllPos cs.tail → (cs.tail ≠ [] → LastGeTwo cs.tail) →
    AllPos (flipParity cs).tail
  | [], hne, _, _ => absurd rfl hne
  | [_], _, _, _ => by simp [flipParity, AllPos]
  | _ :: d :: rest, _, hpos, hlast =>
    flipParity_allPos (d :: rest) hpos (hlast (by simp))

theorem int_sub_natAbs_of_le {x y : Nat} (h : y ≤ x) :
    Int.natAbs (((x : Nat) : Int) - ((y : Nat) : Int)) = x - y := by
  have hEq : ((x : Nat) : Int) - ((y : Nat) : Int) = (((x - y) : Nat) : Int) := by omega
  rw [hEq]
  rfl

theorem int_sub_natAbs_of_ge {x y : Nat} (h : x ≤ y) :
    Int.natAbs (((x : Nat) : Int) - ((y : Nat) : Int)) = y - x := by
  have hEq : ((x : Nat) : Int) - ((y : Nat) : Int) = -(((y - x) : Nat) : Int) := by omega
  rw [hEq, Int.natAbs_neg]
  rfl

/-- `(a, b)` is a convergent of `p / q` if it equals `evalMat pre` for a nonempty prefix
    `pre` of `cfTerms p q`. -/
def IsConvergent (p q a b : Nat) : Prop :=
  ∃ pre suf : List Nat,
    pre ≠ [] ∧ cfTerms p q = pre ++ suf ∧
    (evalMat pre).h = a ∧ (evalMat pre).k = b

/-- Legendre's theorem: if `|p / q - a / b| < 1 / (2 * b^2)` (equivalently
    `2 * b * |p * b - a * q| < q`) with `gcd(a, b) = 1`, then `a / b` is a convergent
    of the continued fraction of `p / q`. -/
theorem legendre_convergent {p q a b : Nat}
    (hq : 0 < q) (hb : 0 < b) (hcop : Nat.gcd a b = 1)
    (happrox : 2 * b * Int.natAbs ((((p * b) : Nat) : Int) - (((a * q) : Nat) : Int)) < q) :
    IsConvergent p q a b := by
  have ⟨hEvalH, hEvalK⟩ := evalMat_cfTerms a b hb hcop
  set cs0 := cfTerms a b
  have hcs0Ne : cs0 ≠ [] := by
    dsimp only [cs0]
    rw [cfTerms_pos hb]
    simp
  have hcs0Tail : AllPos cs0.tail ∧ (cs0.tail ≠ [] → LastGeTwo cs0.tail) := by
    dsimp only [cs0]
    rw [cfTerms_pos hb]
    simp only [List.tail_cons]
    by_cases hrem : a % b = 0
    · rw [hrem]; simp [cfTerms, AllPos]
    · have hp := cfTerms_gt_props b (a % b) (Nat.pos_of_ne_zero hrem) (Nat.mod_lt a hb)
      exact ⟨hp.2.1, fun _ => hp.2.2⟩
  by_cases hEq : p * b = a * q
  · have hbDvdQ : b ∣ q := euclid_lemma (by rw [Nat.gcd_comm]; exact hcop) ⟨p, by rw [← hEq, Nat.mul_comm]⟩
    let ⟨d, hd⟩ := hbDvdQ
    have hdPos : 0 < d := by
      cases d with
      | zero => simp at hd; omega
      | succ _ => exact Nat.succ_pos _
    have hpEq : p = d * a := by
      have : p * b = (d * a) * b := by
        rw [hEq, hd]; simp only [Nat.mul_comm, Nat.mul_left_comm]
      exact Nat.eq_of_mul_eq_mul_right hb this
    have hqEq : q = d * b := by rw [hd, Nat.mul_comm]
    refine ⟨cs0, [], hcs0Ne, ?_, hEvalH, hEvalK⟩
    rw [hpEq, hqEq, cfTerms_scale hdPos, List.append_nil]
  · by_cases hgt : a * q < p * b
    · -- Need odd-length representation `cs` of `a / b`.
      have hExistsCs : ∃ cs : List Nat,
          cs ≠ [] ∧ AllPos cs.tail ∧ cs.length % 2 = 1 ∧
          (evalMat cs).h = a ∧ (evalMat cs).k = b := by
        by_cases hpar : cs0.length % 2 = 1
        · exact ⟨cs0, hcs0Ne, hcs0Tail.1, hpar, hEvalH, hEvalK⟩
        · have hb2 : 2 ≤ b := by
            by_contra hlt2
            have hb1 : b = 1 := by omega
            subst hb1
            have : cs0 = [a] := by dsimp only [cs0]; simp [cfTerms, Nat.mod_one]
            rw [this] at hpar
            simp at hpar
          have hrem : a % b ≠ 0 := by
            intro hr
            have hbDvdA : b ∣ a := ⟨a / b, by have hdm := Nat.div_add_mod a b; rw [hr] at hdm; omega⟩
            have := dvd_one_eq_one (by rw [← hcop]; exact Nat.dvd_gcd hbDvdA (Nat.dvd_refl b))
            omega
          have hgtp := cfTerms_gt_props b (a % b) (Nat.pos_of_ne_zero hrem) (Nat.mod_lt a hb)
          have hLastPos : LastPos cs0 := by
            dsimp only [cs0]
            rw [cfTerms_pos hb]
            cases hcf : cfTerms b (a % b) with
            | nil => exact absurd hcf hgtp.1
            | cons c rest =>
              rw [hcf] at hgtp
              exact lastPos_of_lastGeTwo (c :: rest) hgtp.2.2
          have ⟨hfh, hfk⟩ := flipParity_evalMat cs0 hLastPos
          exact ⟨flipParity cs0, flipParity_ne_nil cs0 hcs0Ne,
            flipParity_allPos_tail cs0 hcs0Ne hcs0Tail.1 hcs0Tail.2,
            by rw [flipParity_length cs0 hcs0Ne]; omega,
            hfh.trans hEvalH, hfk.trans hEvalK⟩
      let ⟨cs, hcsNe, hcsTail, hcsPar, hmh, hmk⟩ := hExistsCs
      have hk'le0 := evalMat_k'_le_k cs hcsNe hcsTail
      have hdetInt := evalMat_det cs
      simp only [] at hdetInt
      generalize hm : evalMat cs = m at hmh hmk hk'le0 hdetInt
      have hk'le : m.k' ≤ m.k := hk'le0
      simp only [show cs.length % 2 ≠ 0 by omega, ite_false] at hdetInt
      have hdet : m.h' * m.k = m.h * m.k' + 1 := by omega
      have hvLe : m.h * q ≤ p * m.k := by rw [hmh, hmk]; omega
      set v := p * m.k - m.h * q
      have hvPos : 0 < v := by dsimp only [v]; rw [hmh, hmk]; omega
      have happroxV : 2 * (m.k * v) < q := by
        rw [int_sub_natAbs_of_le (by omega)] at happrox
        dsimp only [v]
        rw [hmh, hmk, ← Nat.mul_assoc]
        exact happrox
      have hkv : m.k' * v ≤ m.k * v := Nat.mul_le_mul_right v hk'le
      have hBotPre : m.k * (m.h' * q) + m.k' * v = m.k * (p * m.k') + q := by
        have h1 : m.k * (m.h' * q) = (m.h' * m.k) * q := by
          rw [← Nat.mul_assoc, Nat.mul_comm m.k m.h']
        have h2 : (m.h' * m.k) * q = m.k' * (m.h * q) + q := by
          rw [hdet, Nat.add_mul, Nat.one_mul, Nat.mul_comm m.h m.k', Nat.mul_assoc]
        have h3 : m.k' * (m.h * q) + m.k' * v = m.k' * (p * m.k) := by
          rw [← Nat.mul_add]; congr 1; (try dsimp only [v]); (try dsimp only [u]); omega
        have h4 : m.k' * (p * m.k) = m.k * (p * m.k') := by
          rw [Nat.mul_comm p m.k, ← Nat.mul_assoc, Nat.mul_comm m.k' m.k,
              Nat.mul_assoc, Nat.mul_comm m.k' p]
        omega
      have huLt : p * m.k' < m.h' * q := by
        by_contra hge
        have := Nat.mul_le_mul_left m.k (show m.h' * q ≤ p * m.k' by omega)
        omega
      set u := m.h' * q - p * m.k'
      have hmu : m.k * u + m.k * (p * m.k') = m.k * (m.h' * q) := by
        rw [← Nat.mul_add]; congr 1; (try dsimp only [v]); (try dsimp only [u]); omega
      have hBotEq : m.k * u + m.k' * v = q := by omega
      have hvu : v < u := by
        by_contra hle
        have := Nat.mul_le_mul_left m.k (show u ≤ v by omega)
        omega
      have hTopEq : m.h * u + m.h' * v = p := by
        have h1 : m.h * u + m.h * (p * m.k') = m.h * (m.h' * q) := by
          rw [← Nat.mul_add]; congr 1; (try dsimp only [v]); (try dsimp only [u]); omega
        have h2 : m.h' * v + m.h' * (m.h * q) = m.h' * (p * m.k) := by
          rw [← Nat.mul_add]; congr 1; (try dsimp only [v]); (try dsimp only [u]); omega
        have h3 : m.h * (m.h' * q) = m.h' * (m.h * q) := by
          rw [← Nat.mul_assoc, Nat.mul_comm m.h m.h', Nat.mul_assoc]
        have h4 : m.h' * (p * m.k) = (m.h' * m.k) * p := by
          rw [Nat.mul_comm p m.k, ← Nat.mul_assoc]
        have h5 : m.h * (p * m.k') = (m.h * m.k') * p := by
          rw [Nat.mul_comm p m.k', ← Nat.mul_assoc]
        have h6 : (m.h' * m.k) * p = (m.h * m.k') * p + p := by
          rw [hdet, Nat.add_mul, Nat.one_mul]
        omega
      refine ⟨cs, cfTerms u v, hcsNe, ?_, by rw [hm]; exact hmh, by rw [hm]; exact hmk⟩
      have hcf := cfTerms_evalMat_append cs u v hvPos hvu hcsTail
      simp only [hm] at hcf
      rwa [hTopEq, hBotEq] at hcf
    · -- `p * b < a * q`: need even-length representation `cs` of `a / b`.
      have hlt : p * b < a * q := by omega
      have hExistsCs : ∃ cs : List Nat,
          cs ≠ [] ∧ AllPos cs.tail ∧ cs.length % 2 = 0 ∧
          (evalMat cs).h = a ∧ (evalMat cs).k = b := by
        by_cases hpar : cs0.length % 2 = 0
        · exact ⟨cs0, hcs0Ne, hcs0Tail.1, hpar, hEvalH, hEvalK⟩
        · have hLastPos : LastPos cs0 := by
            by_cases hb1 : b = 1
            · subst hb1
              have haPos : 1 ≤ a := by
                cases a with
                | zero => simp at hlt
                | succ _ => omega
              dsimp only [cs0]
              simp [cfTerms, LastPos, haPos, Nat.mod_one]
            · have hrem : a % b ≠ 0 := by
                intro hr
                have hbDvdA : b ∣ a := ⟨a / b, by have hdm := Nat.div_add_mod a b; rw [hr] at hdm; omega⟩
                have := dvd_one_eq_one (by rw [← hcop]; exact Nat.dvd_gcd hbDvdA (Nat.dvd_refl b))
                omega
              have hgtp := cfTerms_gt_props b (a % b) (Nat.pos_of_ne_zero hrem) (Nat.mod_lt a hb)
              dsimp only [cs0]
              rw [cfTerms_pos hb]
              cases hcf : cfTerms b (a % b) with
              | nil => exact absurd hcf hgtp.1
              | cons c rest =>
                rw [hcf] at hgtp
                exact lastPos_of_lastGeTwo (c :: rest) hgtp.2.2
          have ⟨hfh, hfk⟩ := flipParity_evalMat cs0 hLastPos
          exact ⟨flipParity cs0, flipParity_ne_nil cs0 hcs0Ne,
            flipParity_allPos_tail cs0 hcs0Ne hcs0Tail.1 hcs0Tail.2,
            by rw [flipParity_length cs0 hcs0Ne]; omega,
            hfh.trans hEvalH, hfk.trans hEvalK⟩
      let ⟨cs, hcsNe, hcsTail, hcsPar, hmh, hmk⟩ := hExistsCs
      have hk'le0 := evalMat_k'_le_k cs hcsNe hcsTail
      have hdetInt := evalMat_det cs
      simp only [] at hdetInt
      generalize hm : evalMat cs = m at hmh hmk hk'le0 hdetInt
      have hk'le : m.k' ≤ m.k := hk'le0
      simp only [hcsPar, ite_true] at hdetInt
      have hdet : m.h * m.k' = m.h' * m.k + 1 := by omega
      have hvLe : p * m.k ≤ m.h * q := by rw [hmh, hmk]; omega
      set v := m.h * q - p * m.k
      have hvPos : 0 < v := by dsimp only [v]; rw [hmh, hmk]; omega
      have happroxV : 2 * (m.k * v) < q := by
        rw [int_sub_natAbs_of_ge (by omega)] at happrox
        dsimp only [v]
        rw [hmh, hmk, ← Nat.mul_assoc]
        exact happrox
      have hkv : m.k' * v ≤ m.k * v := Nat.mul_le_mul_right v hk'le
      have hBotPre : m.k * (p * m.k') + m.k' * v = m.k * (m.h' * q) + q := by
        have h1 : m.k * (p * m.k') = m.k' * (p * m.k) := by
          simp only [Nat.mul_comm, Nat.mul_left_comm]
        have h2 : m.k' * (p * m.k) + m.k' * v = m.k' * (m.h * q) := by
          rw [← Nat.mul_add]; congr 1; (try dsimp only [v]); (try dsimp only [u]); omega
        have h3 : m.k' * (m.h * q) = (m.h * m.k') * q := by
          rw [← Nat.mul_assoc, Nat.mul_comm m.k' m.h]
        have h4 : (m.h * m.k') * q = (m.h' * m.k) * q + q := by
          rw [hdet, Nat.add_mul, Nat.one_mul]
        have h5 : (m.h' * m.k) * q = m.k * (m.h' * q) := by
          rw [Nat.mul_comm m.h' m.k, Nat.mul_assoc]
        omega
      have huLt : m.h' * q < p * m.k' := by
        by_contra hge
        have := Nat.mul_le_mul_left m.k (show p * m.k' ≤ m.h' * q by omega)
        omega
      set u := p * m.k' - m.h' * q
      have hmu : m.k * u + m.k * (m.h' * q) = m.k * (p * m.k') := by
        rw [← Nat.mul_add]; congr 1; (try dsimp only [v]); (try dsimp only [u]); omega
      have hBotEq : m.k * u + m.k' * v = q := by omega
      have hvu : v < u := by
        by_contra hle
        have := Nat.mul_le_mul_left m.k (show u ≤ v by omega)
        omega
      have hTopEq : m.h * u + m.h' * v = p := by
        have h1 : m.h * u + m.h * (m.h' * q) = m.h * (p * m.k') := by
          rw [← Nat.mul_add]; congr 1; (try dsimp only [v]); (try dsimp only [u]); omega
        have h2 : m.h' * v + m.h' * (p * m.k) = m.h' * (m.h * q) := by
          rw [← Nat.mul_add]; congr 1; (try dsimp only [v]); (try dsimp only [u]); omega
        have h3 : m.h * (m.h' * q) = m.h' * (m.h * q) := by
          rw [← Nat.mul_assoc, Nat.mul_comm m.h m.h', Nat.mul_assoc]
        have h4 : m.h * (p * m.k') = (m.h * m.k') * p := by
          rw [Nat.mul_comm p m.k', ← Nat.mul_assoc]
        have h5 : m.h' * (p * m.k) = (m.h' * m.k) * p := by
          rw [Nat.mul_comm p m.k, ← Nat.mul_assoc]
        have h6 : (m.h * m.k') * p = (m.h' * m.k) * p + p := by
          rw [hdet, Nat.add_mul, Nat.one_mul]
        omega
      refine ⟨cs, cfTerms u v, hcsNe, ?_, by rw [hm]; exact hmh, by rw [hm]; exact hmk⟩
      have hcf := cfTerms_evalMat_append cs u v hvPos hvu hcsTail
      simp only [hm] at hcf
      rwa [hTopEq, hBotEq] at hcf

end PvsBQP