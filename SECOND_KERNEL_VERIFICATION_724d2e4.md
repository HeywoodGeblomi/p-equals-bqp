# Independent Second-Kernel Verification of `Stage4FactoringBridge`

This note records an independent re-check of the five Stage 4 `Stage4FactoringBridge` headline theorems on `main` at commit `724d2e4`, using Lean's own kernel replay (`leanchecker`) and a separate Rust kernel implementation (`nanoda_lib`). All outputs below are quoted verbatim from the recorded run logs. It follows [SECOND_KERNEL_VERIFICATION_9fdb7e2.md](SECOND_KERNEL_VERIFICATION_9fdb7e2.md), which covered `Stage4RMEmitFactoring` at `9fdb7e2`.

## Verified commit

- Commit: `724d2e48d744a6a34ce9d1bfc24b0d4da733fb6a` (`main`, the merge of PR #25).
- All 103 tracked `.lean`, `lakefile.toml`, `lean-toolchain` and `scripts/check_axioms.py` files in the working tree used for the check matched `724d2e4` (`compared=103 mismatches=0`, checked before the runs and again after them). The working tree holds 100 `.lean` files, none of them untracked at `724d2e4`.
- Blob hashes at `724d2e4`, each equal in the working tree:

| File | Blob |
|---|---|
| `Stage4FactoringBridge.lean` | `4747362ff33203d85acc878ebfab69f7450148c3` |
| `Stage4RMEmitFactoring.lean` | `640cdd94d8497b24562328b6b53b4a58841328f6` |
| `PvsBQP.lean` | `b87245b5d33710b1ace7edd3361cb67b3b21f861` |
| `UniformPvsBQP.lean` | `d5773f144ea6ff14920d922b975d4776ed9e3a4b` |
| `Properties.lean` | `6bbf96ec6b667383d47263c82221da817b91c625` |
| `DeferredMeasurement.lean` | `ec75ee830c2a02d260d13aa07b181a887422b49e` |
| `lakefile.toml` | `fcc529315fa85c63b17f599de49acb746f1b3094` |
| `lean-toolchain` | `a6aff065db2882c535684f8c5bcd4f16e9a23915` |
| `scripts/check_axioms.py` | `aaccda4bb2e8cb676e028be3aabd52b8d46111f7` |

- Post-merge CI on `main`: run [51646022957](https://github.com/HeywoodGeblomi/p-equals-bqp/actions/runs/51646022957) on `724d2e48d744a6a34ce9d1bfc24b0d4da733fb6a` finished with `status: completed`, `conclusion: success`.
- Theorems checked:
  - `PvsBQP.Stage4.FactoringBridge.factoring_in_uniform_bqp`
  - `PvsBQP.Stage4.FactoringBridge.propFactoringFamily_decides`
  - `PvsBQP.Stage4.FactoringBridge.propFactoringFamily_ancillas_poly`
  - `PvsBQP.Stage4.FactoringBridge.propFactoringFamily_gates_poly`
  - `PvsBQP.Stage4.FactoringBridge.propFactoringFamily_pUniform`

## Toolchain

| Tool | Version |
|---|---|
| Lean | `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (`lean-toolchain`: `leanprover/lean4:v4.35.0`) |
| `leanexport` | `lean4export` `3.1.0`, export format `3.1.0` (from the export header) |
| `leanchecker` | the `leanchecker` bundled with Lean `4.35.0` |
| `nanoda_bin` | `nanoda_lib` `0.4.19`, the binary bundled with Lean `4.35.0`, **unmodified**; SHA-256 `cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5` |

Peak memory below is `peak_rss_kib_sampled`: the peak resident set of the process and its direct children, sampled every 0.5 s via `/proc` `VmHWM` (`/usr/bin/time` is not installed).

## Export

The module `Stage4FactoringBridge` was exported with `leanexport` to `Stage4FactoringBridge.ndjson`. Logged command (run from the project root with `ulimit -v 10000000`):

```bash
env LEAN_PATH=<project>/.lake/build/lib/lean <lean-4.35.0-toolchain>/bin/leanexport Stage4FactoringBridge
```

- `exit=0`, `elapsed_secs=68.4` (13:47:11 to 13:48:20 EST, 2026-12-24)
- `peak_rss_kib_sampled=2150476` (sampled every 0.5s via /proc VmHWM; /usr/bin/time not installed)
- stderr: empty
- Size: `1,123,992,085` bytes (21,152,828 lines)
- SHA-256: `efeb611ff94471f6e9e203dd7922188ad5552ba907b540e4e10807df324324ad`
- Header line:

```json
{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"eb6cafb7290e8bd5f2937522d8d804f58f02bafc","version":"4.35.0"}}}
```

## 1. Lean kernel replay: `leanchecker --fresh`

Logged command (run from the project root with `LEAN_PATH` set to the project's `.lake/build/lib/lean`, `ulimit -s: 8192`, `ulimit -v 10000000`):

```bash
<lean-4.35.0-toolchain>/bin/leanchecker --fresh --verbose Stage4FactoringBridge
```

- `exit=0`, `elapsed_secs=704.4` (13:48:43 to 14:00:28 EST)
- `peak_rss_kib_sampled=3008280` (sampled every 0.5s via /proc VmHWM; /usr/bin/time not installed)

stdout:

```
replaying Stage4FactoringBridge with --fresh
```

stderr: empty.

## 2. Lean kernel replay from the export: `leanchecker --from-export`

Logged command (same environment as section 1):

```bash
<lean-4.35.0-toolchain>/bin/leanchecker --from-export <export-dir>/Stage4FactoringBridge.ndjson --verbose
```

- `exit=0`, `elapsed_secs=852.8` (14:00:32 to 14:14:45 EST)
- `peak_rss_kib_sampled=2775156` (sampled every 0.5s via /proc VmHWM; /usr/bin/time not installed)

stdout:

```
Lean default kernel accepts the solution
```

stderr: empty.

## 3. Independent Rust kernel: unmodified `nanoda_bin` 0.4.19

Both nanoda runs used the unmodified binary and were invoked as `nanoda_bin <config.json>`.

### 3a. Strict axiom setting

Logged command (run with `ulimit -s: 8192`, `ulimit -v 10000000`):

```bash
<lean-4.35.0-toolchain>/bin/nanoda_bin <export-dir>/nanoda_strict.json
```

Config (`nanoda_strict.json`; the export path is shown as `<export-dir>`):

```json
{"use_stdin":false,"export_file_path":"<export-dir>/Stage4FactoringBridge.ndjson","permitted_axioms":["propext","Quot.sound","Classical.choice"],"unpermitted_axiom_hard_error":true,"num_threads":1,"nat_extension":true,"string_extension":true}
```

- `exit=1`, `elapsed_secs=10.2` (14:14:51 to 14:15:01 EST)
- `peak_rss_kib_sampled=672956` (sampled every 0.5s via /proc VmHWM; /usr/bin/time not installed)

stdout: empty. stderr:

```
Error: export file declares unpermitted axiom "sorryAx"

run with `-h` or `--help` for help
```

The export declares `sorryAx` as a name from Lean's prelude. The strict setting rejects the file because the axiom is declared, before any declaration is checked.

### 3b. Passing run: single thread, skip setting, unmodified binary

Logged command (run with `ulimit -s: unlimited`, `ulimit -v 10000000`):

```bash
<lean-4.35.0-toolchain>/bin/nanoda_bin <export-dir>/nanoda_skip1t.json
```

Config (`nanoda_skip1t.json`):

```json
{"use_stdin":false,"export_file_path":"<export-dir>/Stage4FactoringBridge.ndjson","permitted_axioms":["propext","Quot.sound","Classical.choice"],"unpermitted_axiom_hard_error":false,"num_threads":1,"nat_extension":true,"string_extension":true,"print_axioms":true}
```

- `exit=0`, `elapsed_secs=508.9` (14:15:03 to 14:23:32 EST)
- `peak_rss_kib_sampled=3257840` (sampled every 0.5s via /proc VmHWM; /usr/bin/time not installed)

stdout:

```
Skipped exported but unpermitted axioms ["sorryAx"]
```

stderr: empty.

The **unmodified** `nanoda_bin` 0.4.19 accepted the export single-threaded; no patch or rebuild was used. (For the earlier `9fdb7e2` check, the passing run used a local rebuild; here the unmodified binary was used directly.)

## 4. Transitive axiom closure

The export was parsed and the transitive constant dependencies of each theorem were walked (`07_closure.py`). Logged command (run with `ulimit -v 7000000`):

```bash
python3 <export-dir>/07_closure.py <export-dir>/Stage4FactoringBridge.ndjson PvsBQP.Stage4.FactoringBridge.factoring_in_uniform_bqp PvsBQP.Stage4.FactoringBridge.propFactoringFamily_decides PvsBQP.Stage4.FactoringBridge.propFactoringFamily_ancillas_poly PvsBQP.Stage4.FactoringBridge.propFactoringFamily_gates_poly PvsBQP.Stage4.FactoringBridge.propFactoringFamily_pUniform
```

- `exit=0`, `elapsed_secs=80.5` (14:23:42 to 14:25:02 EST)
- `peak_rss_kib_sampled=2500124` (sampled every 0.5s via /proc VmHWM; /usr/bin/time not installed); `python maxrss_kib: 2500124`

Output (verbatim):

```
parsed exprs 20641849 decls 89666 axioms ['Classical.choice', 'Quot', 'Quot.ind', 'Quot.lift', 'Quot.mk', 'Quot.sound', 'propext', 'sorryAx']
target PvsBQP.Stage4.FactoringBridge.factoring_in_uniform_bqp present_in_export: True kind: thm
PvsBQP.Stage4.FactoringBridge.factoring_in_uniform_bqp | closure 28042 | axioms: ['Classical.choice', 'Quot', 'Quot.ind', 'Quot.lift', 'Quot.mk', 'Quot.sound', 'propext'] | unresolved: [] | kinds: {'thm': 22371, 'def': 5032, 'recs': 68, 'ctors': 339, 'types': 223, 'quot': 4, 'axiom': 3, 'opaque': 2} | forbidden_present: {'sorryAx': False, 'Lean.ofReduceBool': False, 'Lean.trustCompiler': False, 'Lean.ofReduceNat': False} | native_decide-named decls in closure: []
target PvsBQP.Stage4.FactoringBridge.propFactoringFamily_decides present_in_export: True kind: thm
PvsBQP.Stage4.FactoringBridge.propFactoringFamily_decides | closure 16276 | axioms: ['Classical.choice', 'Quot', 'Quot.ind', 'Quot.lift', 'Quot.mk', 'Quot.sound', 'propext'] | unresolved: [] | kinds: {'types': 204, 'thm': 12161, 'def': 3582, 'ctors': 265, 'quot': 4, 'recs': 55, 'axiom': 3, 'opaque': 2} | forbidden_present: {'sorryAx': False, 'Lean.ofReduceBool': False, 'Lean.trustCompiler': False, 'Lean.ofReduceNat': False} | native_decide-named decls in closure: []
target PvsBQP.Stage4.FactoringBridge.propFactoringFamily_ancillas_poly present_in_export: True kind: thm
PvsBQP.Stage4.FactoringBridge.propFactoringFamily_ancillas_poly | closure 3407 | axioms: ['Classical.choice', 'Quot', 'Quot.ind', 'Quot.lift', 'Quot.mk', 'Quot.sound', 'propext'] | unresolved: [] | kinds: {'def': 1533, 'types': 127, 'thm': 1529, 'ctors': 167, 'quot': 4, 'recs': 42, 'axiom': 3, 'opaque': 2} | forbidden_present: {'sorryAx': False, 'Lean.ofReduceBool': False, 'Lean.trustCompiler': False, 'Lean.ofReduceNat': False} | native_decide-named decls in closure: []
target PvsBQP.Stage4.FactoringBridge.propFactoringFamily_gates_poly present_in_export: True kind: thm
PvsBQP.Stage4.FactoringBridge.propFactoringFamily_gates_poly | closure 3843 | axioms: ['Classical.choice', 'Quot', 'Quot.ind', 'Quot.lift', 'Quot.mk', 'Quot.sound', 'propext'] | unresolved: [] | kinds: {'def': 1640, 'types': 132, 'thm': 1848, 'ctors': 172, 'quot': 4, 'recs': 42, 'axiom': 3, 'opaque': 2} | forbidden_present: {'sorryAx': False, 'Lean.ofReduceBool': False, 'Lean.trustCompiler': False, 'Lean.ofReduceNat': False} | native_decide-named decls in closure: []
target PvsBQP.Stage4.FactoringBridge.propFactoringFamily_pUniform present_in_export: True kind: thm
PvsBQP.Stage4.FactoringBridge.propFactoringFamily_pUniform | closure 16244 | axioms: ['Classical.choice', 'Quot', 'Quot.ind', 'Quot.lift', 'Quot.mk', 'Quot.sound', 'propext'] | unresolved: [] | kinds: {'types': 176, 'def': 3115, 'thm': 12616, 'ctors': 273, 'quot': 4, 'recs': 55, 'axiom': 3, 'opaque': 2} | forbidden_present: {'sorryAx': False, 'Lean.ofReduceBool': False, 'Lean.trustCompiler': False, 'Lean.ofReduceNat': False} | native_decide-named decls in closure: []
python maxrss_kib: 2500124
```

| Theorem | Closure size | thm | def | types | ctors | recs | quot | axiom | opaque |
|---|---|---|---|---|---|---|---|---|---|
| `factoring_in_uniform_bqp` | 28,042 | 22,371 | 5,032 | 223 | 339 | 68 | 4 | 3 | 2 |
| `propFactoringFamily_decides` | 16,276 | 12,161 | 3,582 | 204 | 265 | 55 | 4 | 3 | 2 |
| `propFactoringFamily_ancillas_poly` | 3,407 | 1,529 | 1,533 | 127 | 167 | 42 | 4 | 3 | 2 |
| `propFactoringFamily_gates_poly` | 3,843 | 1,848 | 1,640 | 132 | 172 | 42 | 4 | 3 | 2 |
| `propFactoringFamily_pUniform` | 16,244 | 12,616 | 3,115 | 176 | 273 | 55 | 4 | 3 | 2 |

- All five targets are present in the export with kind `thm`.
- Axioms reached by each of the five theorems: `propext`, `Classical.choice`, `Quot.sound`, plus the quotient primitives `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`.
- `sorryAx` is declared in the export but is not reached by any of the five theorems. `Lean.ofReduceBool`, `Lean.trustCompiler` and `Lean.ofReduceNat` are not reached, and no declaration named for `native_decide` appears in any closure. No dependency was unresolved.

## Caveats

- With `unpermitted_axiom_hard_error: false`, nanoda leaves the declared-but-unpermitted axiom `sorryAx` out of the environment (and reports it as skipped) instead of rejecting the file. A declaration that referred to `sorryAx` would therefore fail to check, but the run itself does not certify the absence of `sorryAx` uses; that is covered by the closure walk in section 4 and by `leanchecker`.
- The closure walk follows constant dependencies in types and values. It does not separately trace universe-level parameters.
- Peak memory was sampled every 0.5 s from `/proc` `VmHWM` rather than measured by `/usr/bin/time`, so a short spike between samples could be missed.
- The export file is not committed because of its size (1.12 GB); its SHA-256 is recorded above.
- This check covers kernel acceptance and axiom dependencies. It does not change the scope of the theorems, and `P_eq_BQP_uniform` remains open.

## Reproduction

1. Check out `724d2e4` and build: `lake build Stage4FactoringBridge`.
2. Export the module: `leanexport Stage4FactoringBridge > Stage4FactoringBridge.ndjson` (with `LEAN_PATH` set so the built `.olean` files are found), then compare the SHA-256 with `efeb611ff94471f6e9e203dd7922188ad5552ba907b540e4e10807df324324ad`.
3. Replay with `leanchecker --fresh --verbose Stage4FactoringBridge` and `leanchecker --from-export Stage4FactoringBridge.ndjson --verbose`.
4. Run the unmodified `nanoda_bin` 0.4.19 with the config in section 3b (`num_threads: 1`, `unpermitted_axiom_hard_error: false`) and `ulimit -s unlimited`.
