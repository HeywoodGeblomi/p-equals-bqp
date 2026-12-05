import PvsBQP

/-
  Forrelation.lean  --  STATEMENT DRAFT, v2 (nothing in this file is proved).

  The file contains only definitions.  Every claim that would need proof is a
  Prop-valued `def` (a named proposition with no proof obligation attached);
  there are no theorems, no unproved goals and no new postulates.

  ======================================================================
  WHAT IS SETTLED AND WHAT IS OPEN  (read this first)
  ======================================================================
  Forrelation (Aaronson 2010; Aaronson-Ambainis 2015, "Forrelation: a problem
  that optimally separates quantum from classical computing") asks, for
  f, g : {0,1}^n -> {+1,-1}, whether
       Phi(f,g) = 2^(-3n/2) * sum_{x,y} f(x) (-1)^(x.y) g(y)
  is small or large.

  (a) SETTLED, quantum side.  One quantum query to the pair (f, g) (so O(1)
      queries) distinguishes the two cases with bounded error.  Given f, g by
      classical circuits of size s, the same algorithm runs in time poly(n, s):
      the explicit version is in PromiseBQP (Aaronson-Ambainis, Proposition 6).
  (b) SETTLED, classical query side.  Any randomized classical algorithm that
      only QUERIES f and g needs Omega(2^(n/2) / n) queries, written
      Omega(sqrt N / log N) with N = 2^n (Aaronson-Ambainis 2015).  This is a
      black-box (oracle) separation, quantum O(1) versus classical ~2^(n/2).
      It is recorded below as `ForrelationClassicalQueryLowerBound` ONLY as a
      labelled reference; it is NOT the target of this file and it is NOT proved
      in this repo.
  (c) OPEN, the seam this file formalizes.  Given f and g EXPLICITLY, as
      classical circuits, can a classical CIRCUIT of size o(2^(n/2)) reproduce
      the quantum algorithm's accept/reject answer on the promise?  Black-box
      lower bounds do not decide this: a circuit that is handed descriptions of
      f and g can read and manipulate them, and is not charged per query.  This
      is the white-box (circuit-model) direction, the one that can bear on
      P versus BQP, as opposed to the already known query/oracle separation.
      (The best generic classical method I know of is brute force,
      2^n * poly(s) time: tabulate f and g and run a fast Walsh-Hadamard
      transform.  I am not aware of a classical algorithm that does better in
      general, nor of a proof that none exists; I did not do an exhaustive
      literature search, so treat "open" as "open as far as I know".)
      Related fact (Aaronson-Ambainis, Theorem 5): the explicit k-fold
      generalization with k = poly(n) is PromiseBQP-complete.  A classical
      polynomial-time algorithm for it would therefore give PromiseBQP =
      PromiseP.  This file states only the 2-fold problem (f and g).

  Honest limits of the open statement (no overclaiming):
   * `ForrelationClassicalSimulationHard` is a HARDNESS conjecture (a classical
     circuit lower bound for an explicit problem), not a simulation.  Its truth
     is not known, and a proof is far out of reach: the explicit problem is
     solvable in exponential time and polynomial space, so any
     superpolynomial lower bound would already be a major new circuit
     lower bound.  The "o(2^(n/2))" form is much stronger than "no polynomial
     size"; it also rules out, for example, size 2^(n/3).  The weaker,
     directly P-versus-BQP-flavoured form (no polynomial size) is stated
     separately as `ForrelationNoPolySizeSimulation`.
   * Even the weaker form is about a PROMISE problem and about NON-UNIFORM
     circuits.  It is not the repo's `P_eq_BQP_uniform` (total languages,
     uniform machines).  If true it would show PromiseBQP is not contained in
     promise-P/poly, which is a statement about promise problems;
     it does not by itself contradict or settle `P_eq_BQP_uniform`, and it does
     not touch `SparseHadamardConjecture`.
   * The classical hardness is NOT known to follow from, or to be a corollary
     of, the black-box bound (b).

  ======================================================================
  Choices and ambiguities (all flagged; A1-A6 carried over from the first
  draft, A7-A12 are new)
  ======================================================================
  (A1) Encoding of {+1,-1}.  UNCHANGED.  A Boolean function is `Nat -> Bool`,
       queried only on 0 <= x < 2^n; `true` stands for -1 and `false` for +1.
       The values outside [0, 2^n) are meaningless; `forrSum` never reads them
       and `QTree.run` answers `false` there.  For circuit-described functions
       (section 4), the sign bit is the circuit's output, `true` = -1.
  (A2) Inputs.  UNCHANGED.  x in {0,1}^n is a number 0 .. 2^n - 1, bit i being
       `Nat.testBit x i`.  The inner product x.y is the parity of common set
       bits among positions i < n (`dotParity`).
  (A3) Normalization.  UNCHANGED.  2^(3n/2) is irrational for odd n and core
       Lean has no reals, so Phi is not a number here.  `forrSum` is the exact
       integer 2^(3n/2) * Phi(f,g), and both promise predicates are exact
       integer inequalities equivalent to the stated real ones (derivations in
       the comments on each predicate).
  (A4) Constants of the promise.  UNCHANGED.  Flat case: |Phi| <= c * 2^(-n/2)
       for a natural c.  Forrelated case: Phi >= a/b for naturals a, b (for
       example 3/5).  Aaronson's own promise is |Phi| <= 1/100 versus
       Phi >= 3/5, whose flat side is a CONSTANT bound.  This file follows the
       task text (flat side O(2^(-n/2))), a narrower promise, so for the
       same procedure, solving Aaronson's promise implies solving this one, and a
       hardness statement here is therefore STRONGER than for Aaronson's
       promise.  Degenerate parameters change the meaning: if the two cases
       overlap, nothing can distinguish them and a lower bound is vacuously
       true; if the flat case is empty (for example c = 0), a constant
       procedure distinguishes and the lower bound is false.  The intended
       parameters are c >= 1, a > 0, b > 0, a/b <= 3/5-ish, large n.
  (A5) Black-box query model.  UNCHANGED, and used only for the reference
       Prop in section 3.  Deterministic adaptive decision trees over queries
       to f or g (`QTree`); a randomized algorithm is a uniform choice from a
       finite list of trees (`RandAlg`).  Error fixed at 1/3.  Not modeled:
       randomness as a probability space, a quantum query model (oracle
       unitaries; the repo has circuits but no oracle model), the cost of
       computation between queries.
  (A6) Families and o(.).  UPDATED.  An algorithm for every n is a function of n.
       "Solves for all large n" is `exists N, forall n >= N, ...`; this is the
       weaker "almost all n" correctness, so the corresponding conjecture is
       only about families that are correct for all but finitely many n (it does
       not say anything about infinitely-often correct families).  No square
       roots or reals are used: "q(n) = o(2^(n/2))" is written
       `forall k, eventually k^2 * q(n)^2 <= 2^n`, and "q(n) = o(2^(n/2)/n)"
       as `forall k, eventually k^2 * n^2 * q(n)^2 <= 2^n`.  (The old
       o(sqrt n) encoding is gone.)
  (A7) NEW.  Which classical circuit model.  The repo's own `ClassicalCircuit`
       from `PvsBQP` is reused (NAND gates on a wire register with ancillas).
       The "resource" is `circSize c = c.gates.length` (number of NAND gates).
       Ancilla wires are not counted; only wires touched by gates matter, so
       this does not change the size by more than a factor 3 up to unused wires.
       Fan-in is 2 and gates are NAND, so size is only comparable to other
       models up to constant factors, and nothing is claimed about depth.
  (A8) NEW.  How the explicit input is presented.  The functions f and g are
       each given by a `ClassicalCircuit n` (their truth tables are
       `circFn`), subject to a size budget `s n`: at most `s n` gates and at
       most `s n` ancillas.  The simulator is a `ClassicalCircuit` whose input
       wires are a FIXED-LENGTH bit encoding of the pair (section 4).
       The encoding is my own and is arbitrary: each circuit is written as
       three header fields (ancillas, gate count, output wire) followed by
       the gates (in1, in2, out wire indices), each index in w bits
       (w = Nat.log2 (n + s) + 1, little-endian), zero-padded to `s` gates.  Any
       other fixed-length encoding of the same data should give an equivalent
       conjecture up to polynomial (in n, s) factors; that equivalence is not
       formalized.  The length of an encoding is not proved to equal
       `instLen`; `bitsOfListN` pads with `false` or truncates, so a
       mismatch could only change which strings a circuit sees, and I did not
       prove it cannot happen.
  (A9) NEW.  Dependence on the budget `s`.  The conjectures are parameterized by
       the description budget `s : Nat -> Nat`.  Meaningful regimes: `s` a
       polynomial in n (the white-box regime that matters for BQP; the
       hardness claim is strongest here), and `s` huge.  For `s` tiny
       (for example constant) the set of describable functions is small and the
       conjecture is probably false or at least uninteresting.  Whether the
       conjecture for large `s` reduces to the black-box bound (b) is NOT
       claimed: reading gates of a description is not querying f.
  (A10) NEW.  "Matches the quantum gap" is encoded as: on every pair (f, g)
       described within the budget, the simulator outputs `true` when the
       pair is in the forrelated case and `false` when it is in the flat case
       (`SimDistinguishes`).  Inputs outside both cases are unconstrained.
       A weaker notion (match only the acceptance probability numerically) was
       not used.  The quantum algorithm itself is NOT formalized here, so
       "reproduces the quantum accept/reject" is realized as "gives the
       correct promise answer, which the quantum algorithm also does"; that
       the quantum algorithm is correct is the settled fact (a), taken from the
       literature and not formalized.
  (A11) NEW.  Determinism.  The simulating circuit is deterministic (no random
       input).  For non-uniform circuits randomness can be removed with a
       polynomial blow-up in the input length (Adleman-type argument), so at
       the exponential scale of the conjecture this should be equivalent, but
       the equivalence is not formalized and the fine-grained constants are not
       claimed.
  (A12) NEW.  Non-uniformity.  The simulator family is non-uniform (any
       `fun n => circuit`), not required to be computable.  A lower bound
       against such families implies the same against uniform ones, so the
       conjecture is the stronger one; the repo's uniform classes are not used.
-/

namespace Forrelation

open PvsBQP

/-! ## 1.  The forrelation sum  (unchanged) -/

/-- (A1) bit `true` <-> -1, bit `false` <-> +1. -/
def sgn (b : Bool) : Int := if b then -1 else 1

/-- (A2) inner product `x . y` over GF(2) on the low `n` bits. -/
def dotParity (n x y : Nat) : Bool :=
  (List.range n).foldl (fun acc i => xor acc (x.testBit i && y.testBit i)) false

/-- Sum of `h i` over `i = 0, ..., m-1`. -/
def sumRange (m : Nat) (h : Nat → Int) : Int :=
  (List.range m).foldl (fun acc i => acc + h i) 0

/-- (A3) The exact integer `2^(3n/2) * Phi(f,g)`, namely
`sum_{x,y < 2^n} f(x) * (-1)^(x.y) * g(y)` with `f`, `g` read through `sgn`.
`Phi(f,g) = forrSum n f g / 2^(3n/2)`; that division is not performed. -/
def forrSum (n : Nat) (f g : Nat → Bool) : Int :=
  sumRange (2 ^ n) fun x =>
    sumRange (2 ^ n) fun y =>
      sgn (f x) * sgn (dotParity n x y) * sgn (g y)

/-! ## 2.  The promise gap  (unchanged) -/

/-- Flat case: `|Phi(f,g)| <= c * 2^(-n/2)`.  Exact reformulation: with
`S = forrSum n f g`, `|S| / 2^(3n/2) <= c / 2^(n/2)` iff `|S| <= c * 2^n`. See
(A4). -/
def FlatCase (c n : Nat) (f g : Nat → Bool) : Prop :=
  (forrSum n f g).natAbs ≤ c * 2 ^ n

/-- Forrelated case: `Phi(f,g) >= a / b` (for example `a = 3`, `b = 5`).  Exact
reformulation, for naturals `a, b` with `b > 0`: `S / 2^(3n/2) >= a/b` iff
`S >= 0` and `(b * S)^2 >= a^2 * 2^(3n)` (squaring is an equivalence once
`S >= 0`). -/
def ForrelatedCase (a b n : Nat) (f g : Nat → Bool) : Prop :=
  0 ≤ forrSum n f g ∧
    ((a * a * 2 ^ (3 * n) : Nat) : Int) ≤
      ((b : Int) * forrSum n f g) * ((b : Int) * forrSum n f g)

/-! ## 3.  Black-box queries: the SETTLED side, kept as a labelled reference -/

/-- A deterministic adaptive classical query algorithm (A5).  `query onF pos t0
t1` reads `f pos` if `onF`, else `g pos`, and continues with `t1` if the bit is
`true`, else `t0`.  `leaf out` outputs `out` (`true` = "forrelated"). -/
inductive QTree where
  | leaf (out : Bool)
  | query (onF : Bool) (pos : Nat) (ifFalse ifTrue : QTree)

/-- Run a tree on `(f, g)` for input length `n`; positions `>= 2^n` answer
`false` (A1). -/
def QTree.run (n : Nat) (f g : Nat → Bool) : QTree → Bool
  | .leaf out => out
  | .query onF pos t0 t1 =>
      let ans := if pos < 2 ^ n then (if onF then f pos else g pos) else false
      if ans then t1.run n f g else t0.run n f g

/-- Worst-case number of queries on a root-to-leaf path. -/
def QTree.depth : QTree → Nat
  | .leaf _ => 0
  | .query _ _ t0 t1 => 1 + max t0.depth t1.depth

/-- A randomized algorithm: a uniform choice from a finite list of trees. -/
abbrev RandAlg := List QTree

/-- Query count: the maximum depth among the trees. -/
def RandAlg.queries (A : RandAlg) : Nat :=
  A.foldl (fun m t => max m t.depth) 0

/-- Number of trees that output `true` on `(f, g)`. -/
def RandAlg.acceptCount (A : RandAlg) (n : Nat) (f g : Nat → Bool) : Nat :=
  (A.filter fun t => t.run n f g).length

/-- Accepts with probability at least 2/3 (and the list is nonempty). -/
def RandAlg.acceptsW (A : RandAlg) (n : Nat) (f g : Nat → Bool) : Prop :=
  0 < A.length ∧ 2 * A.length ≤ 3 * A.acceptCount n f g

/-- Rejects with probability at least 2/3 (and the list is nonempty). -/
def RandAlg.rejectsW (A : RandAlg) (n : Nat) (f g : Nat → Bool) : Prop :=
  0 < A.length ∧ 2 * A.length ≤ 3 * (A.length - A.acceptCount n f g)

/-- `A` distinguishes the two promise cases at length `n` with constants
`(c, a, b)`. -/
def QueryDistinguishes (c a b n : Nat) (A : RandAlg) : Prop :=
  ∀ f g : Nat → Bool,
    (ForrelatedCase a b n f g → A.acceptsW n f g) ∧
    (FlatCase c n f g → A.rejectsW n f g)

/-- "`q(n) = o(2^(n/2) / n)`" without reals (A6): for every `k`, for all large
`n`, `k^2 * n^2 * q(n)^2 <= 2^n`. -/
def SubSqrtDomainOverLog (q : Nat → Nat) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
    k * k * (n * n) * (q n * q n) ≤ 2 ^ n

/-- REFERENCE ONLY, SETTLED IN THE LITERATURE, NOT PROVED HERE, NOT THE TARGET
OF THIS FILE.  Black-box classical lower bound: no family of classical
randomized query algorithms with `o(2^(n/2) / n)` queries distinguishes the two
cases for all large `n`.  This is the Omega(sqrt N / log N) bound of
Aaronson-Ambainis 2015, `N = 2^n`.  I did NOT verify that their theorem
transfers verbatim to the narrower flat promise `|Phi| <= c 2^(-n/2)` used here
(their hard distribution samples uniformly random functions for the flat case);
treat the exact constants and promise match as unchecked.  See (A4) for
parameters where this Prop is trivially true or false. -/
def ForrelationClassicalQueryLowerBound (c a b : Nat) : Prop :=
  ¬ ∃ A : Nat → RandAlg,
      (∃ N : Nat, ∀ n : Nat, N ≤ n → QueryDistinguishes c a b n (A n)) ∧
      SubSqrtDomainOverLog (fun n => (A n).queries)

/-! ## 4.  Explicit (circuit-described) forrelation: the open seam -/

/-- `bitsOfListN m xs`: the first `m` entries of `xs` as `Bits m`, padded with
`false` if `xs` is shorter (A8). -/
def bitsOfListN : (m : Nat) → List Bool → Bits m
  | 0, _ => .nil
  | m + 1, [] => .cons false (bitsOfListN m [])
  | m + 1, b :: bs => .cons b (bitsOfListN m bs)

/-- The `n`-bit input with bit `i` equal to `x.testBit (i + start)`. -/
def bitsOfNatFrom : (n : Nat) → Nat → Nat → Bits n
  | 0, _, _ => .nil
  | n + 1, x, i => .cons (x.testBit i) (bitsOfNatFrom n x (i + 1))

/-- The `n`-bit input for the number `x` (A2): position `i` is bit `i`. -/
def bitsOfNat (n x : Nat) : Bits n := bitsOfNatFrom n x 0

/-- Truth table of a circuit-described function (A1): output bit `true` is -1. -/
def circFn {n : Nat} (c : ClassicalCircuit n) : Nat → Bool :=
  fun x => evalClassical c (bitsOfNat n x)

/-- Resource measure (A7): number of NAND gates. -/
def circSize {m : Nat} (c : ClassicalCircuit m) : Nat := c.gates.length

/-- A description within the budget `s` (A8, A9): at most `s` gates and `s`
ancillas. -/
def DescBounded {n : Nat} (s : Nat) (c : ClassicalCircuit n) : Prop :=
  c.ancillas ≤ s ∧ c.gates.length ≤ s

/-- Width in bits of each index field (A8). -/
def idxWidth (n s : Nat) : Nat := Nat.log2 (n + s) + 1

/-- `v` in `w` little-endian bits. -/
def natBitsLE (w v : Nat) : List Bool := (List.range w).map fun i => v.testBit i

/-- Fixed-length encoding of one circuit of budget `s` (A8). -/
def encodeCirc (n s : Nat) (c : ClassicalCircuit n) : List Bool :=
  natBitsLE (idxWidth n s) c.ancillas ++
  natBitsLE (idxWidth n s) c.gates.length ++
  natBitsLE (idxWidth n s) c.output.val ++
  (c.gates.flatMap fun g =>
    natBitsLE (idxWidth n s) g.in1.val ++
    natBitsLE (idxWidth n s) g.in2.val ++
    natBitsLE (idxWidth n s) g.out.val) ++
  List.replicate (3 * idxWidth n s * (s - c.gates.length)) false

/-- Encoding of the pair `(C_f, C_g)`. -/
def encodeInstance (n s : Nat) (cf cg : ClassicalCircuit n) : List Bool :=
  encodeCirc n s cf ++ encodeCirc n s cg

/-- Number of input bits of the simulator (A8): two encoded circuits, each with
3 header fields and `s` gates of 3 fields, every field `idxWidth n s` bits. -/
def instLen (n s : Nat) : Nat :=
  2 * (3 * idxWidth n s + 3 * idxWidth n s * s)

/-- The classical circuit `D` reproduces the promise answer on all explicit
instances within budget `s` at length `n` with constants `(c, a, b)` (A10):
outputs `true` on forrelated pairs and `false` on flat pairs. -/
def SimDistinguishes (c a b n s : Nat) (D : ClassicalCircuit (instLen n s)) : Prop :=
  ∀ cf cg : ClassicalCircuit n, DescBounded s cf → DescBounded s cg →
    (ForrelatedCase a b n (circFn cf) (circFn cg) →
      evalClassical D (bitsOfListN (instLen n s) (encodeInstance n s cf cg)) = true) ∧
    (FlatCase c n (circFn cf) (circFn cg) →
      evalClassical D (bitsOfListN (instLen n s) (encodeInstance n s cf cg)) = false)

/-- "`r(n) = o(2^(n/2))`" without reals (A6): for every `k`, for all large `n`,
`k^2 * r(n)^2 <= 2^n`. -/
def SubSqrtDomain (r : Nat → Nat) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → k * k * (r n * r n) ≤ 2 ^ n

/-! ## 5.  The open statements (Props, NOT proved here) -/

/-- OPEN CONJECTURE (hardness, not proved, not known).  Classical simulation of
the quantum Forrelation algorithm is impossible with `o(2^(n/2))` resources in
the circuit model: for the constants `(c, a, b)` and description budget
`s : Nat -> Nat`, no family of classical circuits `D n` of size `o(2^(n/2))`
that is correct on all explicit instances of budget `s n`, for all large `n`.

Status: open as far as I know.  It is NOT the settled black-box bound (see
section 3); circuits handed explicit descriptions are not charged per query.
A proof is not in reach (see the header), and it does not by itself resolve
`P_eq_BQP_uniform` (promise problem, non-uniform circuits).  Ambiguities:
A4, A6-A12. -/
def ForrelationClassicalSimulationHard (c a b : Nat) (s : Nat → Nat) : Prop :=
  ¬ ∃ D : (n : Nat) → ClassicalCircuit (instLen n (s n)),
      (∃ N : Nat, ∀ n : Nat, N ≤ n → SimDistinguishes c a b n (s n) (D n)) ∧
      SubSqrtDomain (fun n => circSize (D n))

/-- OPEN CONJECTURE, the weaker polynomial-size form (not proved, not known).
No family of classical circuits of POLYNOMIAL size is correct on all explicit
instances of budget `s n` for all large `n`.  This is the form closest to P
versus BQP: with `s` polynomial, a proof would put the explicit (2-fold)
Forrelation promise problem, which is in PromiseBQP, outside promise-P/poly.
Same caveats: promise problem, non-uniform circuits, so not
`P_eq_BQP_uniform`, and a proof would be a major circuit lower bound. -/
def ForrelationNoPolySizeSimulation (c a b : Nat) (s : Nat → Nat) : Prop :=
  ¬ ∃ D : (n : Nat) → ClassicalCircuit (instLen n (s n)),
      (∃ N : Nat, ∀ n : Nat, N ≤ n → SimDistinguishes c a b n (s n) (D n)) ∧
      PolyBounded (fun n => circSize (D n))

end Forrelation
