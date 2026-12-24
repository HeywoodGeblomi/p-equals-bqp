# Independent Second-Kernel Verification of `factoringInUniformBQP` and `factoringFamily_pUniform`

This note records an independent re-check of the two Stage 4 headline theorems on `main` at commit `9fdb7e2`, using Lean's own kernel replay (`leanchecker`) and a separate Rust kernel implementation (`nanoda_lib`). All outputs below are quoted verbatim from the recorded run logs.

## Verified commit

- Commit: `9fdb7e29f56072f4be6b3b71b36a856998ada3a1` (`main`).
- No `.lean` file, `lakefile.toml`, `lean-toolchain` or workflow file differs between `9fdb7e2` and the CI-verified commit `22b7fc52b6cec9f6a11c50b82d1986a17a94b989` (the only change is `README.md`).
- Blob hashes at `9fdb7e2`: `Stage4RMEmitFactoring.lean` `ce0f7688107c3fbe792fd2ae994d40a2d96f29a0`, `lakefile.toml` `87c64bdc3c2b76c82ccac5276f4a3f7fac0b9b01`, `lean-toolchain` `a6aff065db2882c535684f8c5bcd4f16e9a23915`. The checked-out sources used for the export matched these blobs, and every `.lean` file in the checkout matched `9fdb7e2`.
- Theorems checked:
  - `PvsBQP.Stage4.RMEmitFactoring.factoringFamily_pUniform`
  - `PvsBQP.Stage4.RMEmitFactoring.factoringInUniformBQP`

## Toolchain

| Tool | Version |
|---|---|
| Lean | `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (`lean-toolchain`: `leanprover/lean4:v4.35.0`) |
| `leanexport` | `lean4export` `3.1.0`, export format `3.1.0` (from the export header) |
| `leanchecker` | the `leanchecker` bundled with Lean `4.35.0` |
| `nanoda_bin` | `nanoda_lib` `0.4.19`, commit `f55114afa24efe39e007f62d31b7e8ac4243f2a6`, rebuilt locally with a one-line change (see below) |

## Export

The module `Stage4RMEmitFactoring` was exported with `leanexport` to `Stage4RMEmitFactoring.ndjson`. The accompanying stderr file (`export.err`) is empty; the export command line itself was not saved in a log, so the command in the Reproduction section is the standard `leanexport` invocation.

- Size: `1,112,284,387` bytes (20,936,642 lines)
- SHA-256: `06e301ebbb432b1e5e6dfb834a3ddca30ab4cad24cccf6daaa39b2075f82c466`
- Header line:

```json
{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"eb6cafb7290e8bd5f2937522d8d804f58f02bafc","version":"4.35.0"}}}
```

## 1. Lean kernel replay: `leanchecker --fresh`

Command (run with `LEAN_PATH` set to the project's `.lake/build/lib/lean` and `ulimit -v 8000000`):

```bash
leanchecker --fresh --verbose Stage4RMEmitFactoring
```

Output (`lc_fresh.out`):

```
replaying Stage4RMEmitFactoring with --fresh
exit=0 secs=663
```

## 2. Lean kernel replay from the export: `leanchecker --from-export`

```bash
leanchecker --from-export Stage4RMEmitFactoring.ndjson --verbose
```

Output (`lc_export.out`):

```
Lean default kernel accepts the solution
exit=0 secs=885
```

## 3. Independent Rust kernel: `nanoda_bin` 0.4.19

All nanoda runs were invoked as `nanoda_bin <config.json>`.

### 3a. Unmodified binary, strict axiom setting

Config (`nanoda_strict.json`; the export path is shown as `<export-dir>`):

```json
{"use_stdin": false, "export_file_path": "<export-dir>/Stage4RMEmitFactoring.ndjson", "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "unpermitted_axiom_hard_error": true, "num_threads": 4, "nat_extension": true, "string_extension": true}
```

Output (`nanoda_strict.out`):

```
Error: export file declares unpermitted axiom "sorryAx"

run with `-h` or `--help` for help
```

The export declares `sorryAx` as a name from Lean's prelude. The strict setting rejects the file because the axiom is declared, before any declaration is checked. (The exit code of this run was not recorded in the log.)

### 3b. Unmodified binary, skip setting

Config (`nanoda_skip.json`):

```json
{"use_stdin": false, "export_file_path": "<export-dir>/Stage4RMEmitFactoring.ndjson", "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "unpermitted_axiom_hard_error": false, "num_threads": 4, "nat_extension": true, "string_extension": true}
```

Output (`nanoda_skip.out`):

```

thread 'thread_1' (2234428) has overflowed its stack
fatal runtime error: stack overflow, aborting
exit=134 secs=161
```

Two further unmodified runs also overflowed the stack: `nanoda_pa.out` (`thread 'thread_0' ... has overflowed its stack`, `exit=134 secs=161`) and `nanoda_pa2.out` (same overflow, `exit=134 secs=163`), both with 2 threads.

### 3c. Passing run: rebuilt binary, single thread

Local change to `nanoda_lib` at `f55114a` (`git diff`):

```diff
diff --git a/src/lib.rs b/src/lib.rs
index f7ca1d9..fa00fba 100644
--- a/src/lib.rs
+++ b/src/lib.rs
@@ -20,4 +20,4 @@ mod tests;
 pub mod unique_hasher;
 pub mod util;
 
-pub(crate) const STACK_SIZE: usize = 16_777_216;
+pub(crate) const STACK_SIZE: usize = 4_294_967_296;
```

`STACK_SIZE` is the stack size of the worker threads spawned when `num_threads > 1` (`src/tc.rs`). With `num_threads: 1`, nanoda checks serially on the main thread.

Config (`nanoda_1t.json`):

```json
{"use_stdin": false, "export_file_path": "<export-dir>/Stage4RMEmitFactoring.ndjson", "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "unpermitted_axiom_hard_error": false, "num_threads": 1, "nat_extension": true, "string_extension": true, "print_axioms": true}
```

Wrapper (`run_nanoda2.sh`):

```bash
#!/bin/bash
ulimit -s unlimited; ulimit -v 14000000
export RUST_MIN_STACK=17179869184
echo "stack=$(ulimit -s) RUST_MIN_STACK=$RUST_MIN_STACK"
s=$(date +%s)
<nanoda-build-dir>/nanoda_src/target/release/nanoda_bin "$1"
echo "exit=$? secs=$(( $(date +%s)-s ))"
```

Output (`nanoda_big1t.out`):

```
stack=unlimited RUST_MIN_STACK=17179869184
Skipped exported but unpermitted axioms ["sorryAx"]
exit=0 secs=542
```

An earlier attempt with the rebuilt binary and more than one thread (`nanoda_big.out`) failed while spawning worker threads:

```
stack=unlimited RUST_MIN_STACK=17179869184

thread 'main' panicked at src/tc.rs:169:26:
called `Result::unwrap()` on an `Err` value: Os { code: 11, kind: WouldBlock, message: "Resource temporarily unavailable" }
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
Terminated
exit=143 secs=379
```

## 4. Transitive axiom closure

The export was parsed and the transitive constant dependencies of each theorem were walked (`closure3.py`, `exit=0 secs=79`). Output (`closure3.out`):

```
parsed exprs 20429867 decls 88813 axioms ['Classical.choice', 'Quot', 'Quot.ind', 'Quot.lift', 'Quot.mk', 'Quot.sound', 'propext', 'sorryAx']
PvsBQP.Stage4.RMEmitFactoring.factoringInUniformBQP | closure 27988 | axioms: ['Classical.choice', 'Quot', 'Quot.ind', 'Quot.lift', 'Quot.mk', 'Quot.sound', 'propext'] | unresolved: [] | kinds: {'thm': 22384, 'def': 4965, 'ctors': 339, 'types': 223, 'recs': 68, 'quot': 4, 'opaque': 2, 'axiom': 3}
PvsBQP.Stage4.RMEmitFactoring.factoringFamily_pUniform | closure 16178 | axioms: ['Classical.choice', 'Quot', 'Quot.ind', 'Quot.lift', 'Quot.mk', 'Quot.sound', 'propext'] | unresolved: [] | kinds: {'def': 3081, 'thm': 12584, 'ctors': 273, 'types': 176, 'recs': 55, 'quot': 4, 'opaque': 2, 'axiom': 3}
```

- `factoringInUniformBQP`: 27,988 declarations in its closure.
- `factoringFamily_pUniform`: 16,178 declarations in its closure.
- Axioms reached by either theorem: `propext`, `Classical.choice`, `Quot.sound`, plus the quotient primitives `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`.
- `sorryAx` is declared in the export but is not reached by either theorem. `Lean.ofReduceBool`, `Lean.trustCompiler` and `native_decide` do not appear. No dependency was unresolved.

## Caveats

- The passing nanoda run used a local rebuild of `nanoda_lib` `f55114a` with the one-line `STACK_SIZE` change above, run single-threaded with an unlimited main-thread stack. The unmodified binary overflowed its worker-thread stack on every recorded multi-threaded attempt.
- With `unpermitted_axiom_hard_error: false`, nanoda leaves the declared-but-unpermitted axiom `sorryAx` out of the environment instead of rejecting the file. A declaration that referred to `sorryAx` would therefore fail to check, but the run itself does not certify the absence of `sorryAx` uses; that is covered by the closure walk in section 4 and by `leanchecker`.
- The closure walk follows constant dependencies in types and values. It does not separately trace universe-level parameters.
- Peak memory use was not recorded in the run logs, so no peak-RSS figures are given here.
- This check covers kernel acceptance and axiom dependencies. It does not change the scope of the theorems: they concern `FactoringLang` (the `pairBits` encoding). No theorem in this repository relates `FactoringLang` to `Factoring` in `Properties.lean` (the `encodePairBits` encoding); that bridge is not claimed here.

## Reproduction

The export file is not committed because of its size (1.11 GB). To reproduce:

1. Check out `9fdb7e2` and build: `lake build Stage4RMEmitFactoring`.
2. Export the module `Stage4RMEmitFactoring` with `leanexport` (for example `leanexport Stage4RMEmitFactoring > Stage4RMEmitFactoring.ndjson`, with `LEAN_PATH` set so the built `.olean` files are found), then compare the SHA-256 with the value above.
3. Replay with `leanchecker --fresh --verbose Stage4RMEmitFactoring` and `leanchecker --from-export Stage4RMEmitFactoring.ndjson --verbose`.
4. Build `nanoda_lib` at `f55114a` and run it with the config in section 3c (`num_threads: 1`, `unpermitted_axiom_hard_error: false`) and `ulimit -s unlimited`.
