/-
  Forrelation.lean  --  STATEMENT DRAFT (nothing in this file is proved).

  Formalizes the *statement* of Aaronson's Forrelation problem in core Lean 4
  (no Mathlib, no external deps).  The file contains only definitions.  Every
  claim that would need proof is a Prop-valued `def` (a named proposition with no
  proof obligation attached); there are no theorems here and no postulates.

  ======================================================================
  READ THIS FIRST: STATUS OF THE "CONJECTURE" (honest flag)
  ======================================================================
  The proposition `ForrelationClassicalQueryLowerBound` below says that no
  CLASSICAL randomized query algorithm making o(sqrt n) queries distinguishes
  the forrelated case from the flat case, where n is the number of input BITS
  (the functions have domain of size N = 2^n).

  * It is NOT a recognized open problem.  Aaronson and Ambainis (2015,
    "Forrelation: a problem that optimally separates quantum from classical
    computing") prove that the classical randomized query complexity is
    Omega~(2^(n/2)) = Omega~(sqrt N), exponentially stronger than sqrt n, while
    ONE quantum query to the pair (f, g) suffices.  So, as a statement about
    classical algorithms, the proposition below is (as far as I know) a very weak
    consequence of a published theorem, not an open conjecture.  It is stated
    here as a Prop and NOT proved in this repo.
  * The version "the QUANTUM query model needs Omega(sqrt n) queries" would be
    FALSE: forrelation is solvable with O(1) quantum queries.  Accordingly this
    file does NOT state any lower bound for quantum algorithms.  Only a
    classical query model is defined; no quantum query model is defined here (see
    "Abstractions" below).
  * The BQP-vs-P consequence is therefore ONLY the following, and it is already
    known: in the query (black-box / oracle) model, quantum algorithms with O(1)
    queries beat all classical algorithms.  That is an oracle separation.  It
    says nothing about uniform P versus uniform BQP (the Turing-machine /
    uniform-circuit model of this repo, `P_eq_BQP_uniform`): in that model the
    input is given explicitly, the algorithm can read all of it, and a query
    lower bound does not transfer.  A proof of the proposition below would not
    resolve `P_eq_BQP_uniform`.

  ======================================================================
  Choices and ambiguities (all flagged, none hidden)
  ======================================================================
  (A1) Encoding of {+1,-1}.  A "Boolean function" is `Nat -> Bool`, queried
       only on 0 <= x < 2^n; bit `true` stands for the value -1 and `false` for
       +1 (the usual (-1)^bit convention).  The sign is turned into an integer by
       `sgn`.  Alternative encodings (Int-valued with a promise of +-1, or
       `BitVec n -> Bool`) were not chosen; the choice only affects convenience.
       The values of f outside [0, 2^n) are meaningless; `QTree.run` below
       answers `false` there, and `forrSum` never looks at them.
  (A2) Inputs x in {0,1}^n are the numbers 0 .. 2^n - 1, bit i being
       `Nat.testBit x i`.  The inner product x.y is the parity of the number of
       positions i < n where both bits are set (`dotParity`).
  (A3) Normalization.  The forrelation is
           Phi(f,g) = 2^(-3n/2) * sum_{x,y} f(x) (-1)^(x.y) g(y).
       2^(3n/2) is irrational for odd n and core Lean has no reals, so Phi is
       NOT defined as a number.  Instead `forrSum` is the exact integer
       2^(3n/2) * Phi(f,g), and both promise predicates are stated as exact
       integer inequalities that are equivalent to the stated real inequalities
       (derivations in the comments on each predicate).  No rounding.
  (A4) Constants.  The flat case is "|Phi| <= c * 2^(-n/2)" for a natural-number
       constant c, and the forrelated case is "Phi >= a/b" for naturals a, b.
       Asymptotic O(.) / Omega(.) are encoded by quantifying over the constants
       explicitly.  Two things are ambiguous here and I did not pick silently:
         - Aaronson's own promise is  Phi <= 1/100  versus  Phi >= 3/5  (the
           flat side is bounded by a CONSTANT, not by 2^(-n/2)).  The task text
           instead asks for the flat side to be O(2^(-n/2)), which is what
           this file states.  That flat set is a subset of Aaronson's (for
           large n), so this is a NARROWER promise: an algorithm for Aaronson's
           promise also solves this one, hence a lower bound here is a
           STRONGER statement than the lower bound for Aaronson's promise would
           be.  (Random f, g land in this flat set with high probability.)
           The threshold 3/5 is kept as a parameter `a/b`.
         - For the promise to be non-vacuous the two cases must be disjoint;
           they are for all large n when a > 0 and b > 0 (since 2^(3n/2)
           outgrows c * 2^n), but not for small n.  Disjointness is not stated.
  (A5) Query model.  Only a MINIMAL classical model is given: deterministic
       decision trees over queries to f or g (`QTree`), and a randomized
       algorithm is a nonempty finite list of such trees, one chosen uniformly
       (`RandAlg`).  Abstracted away / not modeled:
         - randomness as a probability space (replaced by a uniform choice from
           a finite list, which loses no generality for fixed n but makes the
           number of random bits implicit);
         - adaptive queries are allowed (a tree), non-adaptive is a special case;
         - bounded error is fixed at 1/3 (accept prob >= 2/3 on forrelated
           inputs, <= 1/3 on flat inputs); any other constant < 1/2 is
           equivalent up to constant factors, but that equivalence is not
           formalized;
         - a quantum query model (oracle unitaries, amplitudes) is NOT defined,
           because the repo has a circuit model but no oracle-query model;
         - the cost of computing between queries is ignored (query count only).
  (A6) Algorithm families.  An algorithm for every input length n is a function
       `Nat -> RandAlg`.  "Solves for all large n" is encoded as
       `exists N, forall n >= N, ...`.  "Query count is o(sqrt n)" is encoded
       without square roots as: for every natural k, eventually
       k^2 * depth(n)^2 <= n.
-/

namespace Forrelation

/-! ## 1.  The forrelation sum -/

/-- (A1) bit `true` <-> -1, bit `false` <-> +1. -/
def sgn (b : Bool) : Int := if b then -1 else 1

/-- (A2) inner product `x . y` over GF(2) on the low `n` bits (parity of the
number of common set bits among positions `i < n`). -/
def dotParity (n x y : Nat) : Bool :=
  (List.range n).foldl (fun acc i => xor acc (x.testBit i && y.testBit i)) false

/-- Sum of `h i` over `i = 0, ..., m-1`. -/
def sumRange (m : Nat) (h : Nat → Int) : Int :=
  (List.range m).foldl (fun acc i => acc + h i) 0

/-- (A3) The exact integer `2^(3n/2) * Phi(f,g)`, namely
`sum_{x,y < 2^n} f(x) * (-1)^(x.y) * g(y)` with `f`, `g` read through `sgn`.
The forrelation is `Phi(f,g) = forrSum n f g / 2^(3n/2)`; that division is not
performed (see A3). -/
def forrSum (n : Nat) (f g : Nat → Bool) : Int :=
  sumRange (2 ^ n) fun x =>
    sumRange (2 ^ n) fun y =>
      sgn (f x) * sgn (dotParity n x y) * sgn (g y)

/-! ## 2.  The promise gap -/

/-- Flat ("classical") case: `|Phi(f,g)| <= c * 2^(-n/2)`.

Exact reformulation: with `S = forrSum n f g`, `|S| / 2^(3n/2) <= c / 2^(n/2)`
iff `|S| <= c * 2^n` (multiply both sides by 2^(3n/2)).  See (A4) for the
constant `c` and the difference from Aaronson's own flat promise. -/
def FlatCase (c n : Nat) (f g : Nat → Bool) : Prop :=
  (forrSum n f g).natAbs ≤ c * 2 ^ n

/-- Forrelated ("quantum") case: `Phi(f,g) >= a / b` (for example `a = 3`,
`b = 5`).

Exact reformulation, for naturals `a, b` with `b > 0`: with
`S = forrSum n f g`, `S / 2^(3n/2) >= a/b` iff `S >= 0` and
`(b * S)^2 >= a^2 * 2^(3n)` (both sides are nonnegative once `S >= 0`, so
squaring is an equivalence, and `2^(3n)` is an integer). -/
def ForrelatedCase (a b n : Nat) (f g : Nat → Bool) : Prop :=
  0 ≤ forrSum n f g ∧
    ((a * a * 2 ^ (3 * n) : Nat) : Int) ≤
      ((b : Int) * forrSum n f g) * ((b : Int) * forrSum n f g)

/-! ## 3.  A minimal classical query model (A5) -/

/-- A deterministic adaptive classical query algorithm.  `query onF pos t0 t1`
reads `f pos` if `onF` is `true`, else `g pos`, and continues with `t1` if the
answer bit is `true`, else `t0`.  `leaf out` halts with output `out`
(`true` = "forrelated", `false` = "flat"). -/
inductive QTree where
  | leaf (out : Bool)
  | query (onF : Bool) (pos : Nat) (ifFalse ifTrue : QTree)

/-- Run a tree on `(f, g)` for input length `n`.  Positions `>= 2^n` are outside
the domain; they are answered `false` (A1). -/
def QTree.run (n : Nat) (f g : Nat → Bool) : QTree → Bool
  | .leaf out => out
  | .query onF pos t0 t1 =>
      let ans := if pos < 2 ^ n then (if onF then f pos else g pos) else false
      if ans then t1.run n f g else t0.run n f g

/-- Worst-case number of queries on any root-to-leaf path. -/
def QTree.depth : QTree → Nat
  | .leaf _ => 0
  | .query _ _ t0 t1 => 1 + max t0.depth t1.depth

/-- A randomized algorithm: a uniform choice from a finite list of
deterministic trees (A5). -/
abbrev RandAlg := List QTree

/-- Query count: the maximum depth among the trees. -/
def RandAlg.queries (A : RandAlg) : Nat :=
  A.foldl (fun m t => max m t.depth) 0

/-- Number of trees in the list that output `true` on `(f, g)`. -/
def RandAlg.acceptCount (A : RandAlg) (n : Nat) (f g : Nat → Bool) : Nat :=
  (A.filter fun t => t.run n f g).length

/-- Accepts with probability at least 2/3 (and the list is nonempty). -/
def RandAlg.acceptsW (A : RandAlg) (n : Nat) (f g : Nat → Bool) : Prop :=
  0 < A.length ∧ 2 * A.length ≤ 3 * A.acceptCount n f g

/-- Rejects with probability at least 2/3 (and the list is nonempty). -/
def RandAlg.rejectsW (A : RandAlg) (n : Nat) (f g : Nat → Bool) : Prop :=
  0 < A.length ∧ 2 * A.length ≤ 3 * (A.length - A.acceptCount n f g)

/-- `A` distinguishes the two promise cases at input length `n`, with
constants `(c, a, b)`: on every pair `(f, g)` in the forrelated case it accepts
with probability >= 2/3, and on every pair in the flat case it rejects with
probability >= 2/3.  (Inputs outside both cases are unconstrained.) -/
def Distinguishes (c a b n : Nat) (A : RandAlg) : Prop :=
  ∀ f g : Nat → Bool,
    (ForrelatedCase a b n f g → A.acceptsW n f g) ∧
    (FlatCase c n f g → A.rejectsW n f g)

/-- (A6) "The query count of the family `A` is o(sqrt n)", written without
square roots: for every natural `k`, for all large `n`,
`k^2 * (queries (A n))^2 <= n`. -/
def SubSqrtQueries (A : Nat → RandAlg) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
    k * k * ((A n).queries * (A n).queries) ≤ n

/-! ## 4.  The statement (a Prop, NOT proved here) -/

/-- STATEMENT, NOT PROVED IN THIS REPO.  Classical lower bound: for the
constants `(c, a, b)`, no family of classical randomized query algorithms that
distinguishes the forrelated case from the flat case for all large `n` makes
o(sqrt n) queries.  Equivalently, Omega(sqrt n) classical queries are needed,
where `n` is the number of input bits.

Status flag (see the header): this is NOT an open problem.  The published
result of Aaronson and Ambainis gives the much stronger Omega~(2^(n/2)).
It is stated only as a Prop so that a later file may prove it.  It is a classical
statement; the analogous quantum statement would be false (O(1) quantum queries
suffice). -/
def ForrelationClassicalQueryLowerBound (c a b : Nat) : Prop :=
  ¬ ∃ A : Nat → RandAlg,
      (∃ N : Nat, ∀ n : Nat, N ≤ n → Distinguishes c a b n (A n)) ∧
      SubSqrtQueries A

/-- The instance with the threshold 3/5 and flat constant `c`. -/
def ForrelationClassicalQueryLowerBound35 (c : Nat) : Prop :=
  ForrelationClassicalQueryLowerBound c 3 5

end Forrelation
