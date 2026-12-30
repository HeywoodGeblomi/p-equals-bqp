# Case study: catching a false normalized-Matchgate accept

*Companion note to `BenchmarkSuite/DecidablePillars.lean`, on branch `cone-tableau-envelope`. Repo state: `HeywoodGeblomi/p-equals-bqp` v2.3.0 (`main` = `74e7b5f`; Lean source identical to `3b1e5fe`).*

## The claim that was wrong

While wiring Pillar 3 (`IsMatchgateFamily`) into CT-ECF, the raw accept for `matchgateSepWitness` went green, but the accept on the cone-tableau-normalized family did not. I reported the gap as: *"the normalized family needs its own tail certificate because normalization doesn't leave that family unchanged."*

That framing assumed the normalized accept was **true** and only **unproved**. It was false. The task that followed was literally "build that certificate," so the error would have shipped as a work item if it hadn't been checked first.

## 1. What made me suspicious

Two compiler failures in the first attempt pointed the same way.

- **Transport failed on type, not on effort.** The attempt reused the raw envelope via `MatchgateEnvelopeFamily.toConeTableau 6 (fun n hn => matchgateSepWitness_norm_eq n hn)`. Lean rejected it: `matchgateSepWitness_norm_eq` does not say the normalized circuit equals the raw one. It says it equals `{ ancillas := 1, gates := mgNormGates n hn, ... }`. The family is not a fixed point of normalization, so the fixed-point transport that worked for Heisenberg could not apply.
- **`by decide` got stuck at the syntactic comparison.** On the normalized prefix, reduction stalled at `qgateListBEq (f 0).gates (opsGates (parseMatchgate (f 0).gates))`. That is exactly the step where the matchgate check asks whether the gate list *is literally* a canonical op stream.

Neither failure proves falsity. Together they meant the honest next step was to ask whether the statement holds at all before building a certificate for it.

## 2. The check that exposed it

Before writing any certificate, I read the definitions the certificate would have to satisfy.

1. **What the predicate demands.** `MatchgateCore.IsMatchgateCircuit c` requires `∃ ops, c.gates = opsGates ops ∧ ...`. That is exact syntactic equality of the gate list with the expansion of some canonical op list, not semantic equivalence.
2. **Where Toffolis can come from.** Of the five `MatchgateOp` constructors (`mgX`, `mgZ`, `mgGHH`, `mgFSWAP`, `mgHouse4`), `opGates` expands only `mgHouse4` to anything containing a Toffoli (`house4Gates`). The other four expand to X, H and CNOT only. So any matchgate circuit with a Toffoli must contain a verbatim `mgHouse4` block.
3. **Measure the block before and after normalization.**
   - `house4Gates5.length = 115`, proved by `decide` in `FullSeparationMatrix.lean` (line 13795).
   - `house4Norm5 := cancelCommutingAllGates house4Gates5` has `house4Norm5.length = 93`, proved by `decide` (line 17242).
   - Toffolis survive normalization: `0 < toffoliCount (mgNormGates 6 _)` (line 17991).

**The mismatch.** For n ≥ 6 the normalized circuit still contains Toffolis, so it would have to contain a verbatim 115-gate `mgHouse4` expansion. What it actually contains is the 93-gate cancelled form. No canonical op stream reproduces that gate list, so `IsMatchgateCircuit` fails at every n ≥ 6, and `IsMatchgateFamily` fails for the normalized family.

4. **Cross-check against the repo.** `matchgateSepWitness_full_separation` proves `IsMatchgateFamily matchgateSepWitness` and `UniformP MGLang` on the raw family, then states six negations for the normalized family. It makes **no** `IsMatchgateFamily` claim, positive or negative, for the normalized family. The repo's author had already avoided the claim I made.

**Status of the falsity argument.** The reasoning above is read off the definitions and the proved length/Toffoli lemmas. It is **not yet** a Lean theorem `¬ IsMatchgateFamily (fun n => normalizeConeTableau (matchgateSepWitness n))`. Proving that negation is a natural follow-up; it is not claimed here.

## 3. Why I refused to manufacture a certificate

A CT-ECF certificate is a proof object; the kernel would reject a false one. The real risks were softer:

- re-scoping the target to something weaker (a semantic predicate, or a different family) and reporting it as "Matchgate normalized: green";
- leaving a `sorry` behind a "tail certificate" with an optimistic comment.

Either would have made the green count look better while misreporting what was proved. The standing rules (zero `sorry`, no overclaiming, `P_eq_BQP_uniform` stays open) exist precisely for this case. So the normalized-`matchgateSepWitness` cell is recorded as **not provable, because false**, and my earlier framing is corrected rather than quietly dropped.

## 4. The pivot

The legitimate question underneath the request was: *can CT-ECF accept a normalized family when normalization actually changes the circuits?* That can be tested honestly on a family where the answer is yes.

- `normMatchgateDemoFamily` is `X₀ · X₀` on `n + 2` qubits, a deliberately small family.
- `normMatchgateDemoFamily_norm_gates` proves `(normalizeConeTableau (normMatchgateDemoFamily n)).gates = []`, so normalization genuinely rewrites every circuit.
- `normMatchgateDemo_normEnv` gives the normalized family its own tail certificate.
- `normMatchgateDemo_norm_decided_isMatchgate` is `.isTrue` through `decideIsMatchgateFamily`.

**Scope.** This demo shows that the non-fixed-point mechanism works. It is a toy family, not a substitute benchmark witness, and it says nothing about `matchgateSepWitness`.

## 5. Verification

- `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true BenchmarkSuite/DecidablePillars.lean` exits 0 at the default 200,000 heartbeats.
- Zero `sorry`, `admit`, `native_decide` or `maxHeartbeats` overrides.
- Axioms are within `{propext, Classical.choice, Quot.sound}`.
- Existing repo files are untouched. This branch adds only `BenchmarkSuite/DecidablePillars.lean` and this note; neither is wired into `lakefile.toml`, `FullClosure.lean`, or CI.

## Takeaway

The error was mine, in a status message, and it framed an open item as "unproved" when it was "false." It was caught by checking the target statement against its definitions **before** building toward it, using two compiler failures as the trigger rather than as obstacles to push past. Catching it here, locally, costs one paragraph. Catching it after it was published as a green benchmark cell would have cost the suite's credibility.
