#!/usr/bin/env bash
# Full-closure dual-kernel replay for HeywoodGeblomi/p-equals-bqp.
#
# Uses only tools bundled with the pinned Lean toolchain (lean-toolchain):
#   leanchecker, leanexport (lean4export 3.1.0), nanoda_bin (nanoda 0.4.19).
# No Cargo rebuild of nanoda and no separate lean4export install.
#
# Steps:
#   1. lake build FullClosure
#   2. leanchecker --fresh FullClosure
#   3. leanexport FullClosure  -> NDJSON
#   4. unmodified nanoda_bin with permitted_axioms =
#        [propext, Classical.choice, Quot.sound]
#   5. export axiom-closure walk (scripts/check_export_axioms.py)
#
# nanoda is invoked with unpermitted_axiom_hard_error=false because Lean's
# prelude declares unused sorryAx. Any declaration that actually uses sorryAx
# still fails nanoda (the axiom is omitted from the environment) and fails
# the closure walk. num_threads=1 avoids the unmodified binary's worker-thread
# stack overflow on large exports.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

MODULE="${MODULE:-FullClosure}"
EXPORT_DIR="${EXPORT_DIR:-${RUNNER_TEMP:-/tmp}/p-equals-bqp-export}"
mkdir -p "$EXPORT_DIR"
EXPORT_FILE="$EXPORT_DIR/${MODULE}.ndjson"
NANODA_CFG="$EXPORT_DIR/nanoda_strict.json"
NANODA_OUT="$EXPORT_DIR/nanoda.out"

if ! command -v lake >/dev/null 2>&1; then
  echo "FAIL: lake not found on PATH" >&2
  exit 1
fi

PREFIX="$(lean --print-prefix)"
LEANCHECKER="$PREFIX/bin/leanchecker"
LEANEXPORT="$PREFIX/bin/leanexport"
NANODA="$PREFIX/bin/nanoda_bin"

for tool in "$LEANCHECKER" "$LEANEXPORT" "$NANODA"; do
  if [[ ! -x "$tool" ]]; then
    echo "FAIL: expected toolchain binary missing: $tool" >&2
    exit 1
  fi
done

echo "toolchain prefix: $PREFIX"
lean --version
echo "nanoda: $("$NANODA" --help 2>/dev/null | head -1)"
echo "leanexport: bundled lean4export (no separate lean4export binary in this toolchain)"

echo "== lake build $MODULE =="
lake build "$MODULE"

echo "== leanchecker --fresh $MODULE =="
# --fresh replays the module from a fresh kernel environment.
ulimit -s unlimited || true
lake env "$LEANCHECKER" --fresh --verbose "$MODULE"

echo "== leanexport $MODULE =="
lake env "$LEANEXPORT" "$MODULE" > "$EXPORT_FILE"
bytes=$(wc -c < "$EXPORT_FILE")
echo "export bytes: $bytes"
if [[ "$bytes" -lt 100 ]]; then
  echo "FAIL: export file is too small" >&2
  exit 1
fi
head -1 "$EXPORT_FILE"

echo "== nanoda_bin (unmodified, standard axioms) =="
python3 - "$NANODA_CFG" "$EXPORT_FILE" <<'PY'
import json, sys
cfg_path, export_path = sys.argv[1], sys.argv[2]
cfg = {
    "use_stdin": False,
    "export_file_path": export_path,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "unpermitted_axiom_hard_error": False,
    "num_threads": 1,
    "nat_extension": True,
    "string_extension": True,
    "print_axioms": True,
}
with open(cfg_path, "w", encoding="utf-8") as f:
    json.dump(cfg, f)
    f.write("\n")
PY

set +e
"$NANODA" "$NANODA_CFG" > "$NANODA_OUT" 2> "$EXPORT_DIR/nanoda.err"
nanoda_rc=$?
set -e
echo "nanoda exit: $nanoda_rc"
echo "--- nanoda stdout ---"
cat "$NANODA_OUT"
echo "--- nanoda stderr ---"
cat "$EXPORT_DIR/nanoda.err"
if [[ "$nanoda_rc" -ne 0 ]]; then
  echo "FAIL: unmodified nanoda_bin rejected the export" >&2
  exit 1
fi
# Only unused prelude sorryAx may be skipped.
if grep -E 'Skipped exported but unpermitted axioms' "$NANODA_OUT" >/dev/null; then
  skipped=$(grep -E 'Skipped exported but unpermitted axioms' "$NANODA_OUT" | tail -1)
  echo "$skipped"
  if ! grep -Eq 'Skipped exported but unpermitted axioms \["sorryAx"\]' "$NANODA_OUT"; then
    echo "FAIL: nanoda skipped unpermitted axioms other than unused sorryAx" >&2
    exit 1
  fi
fi

echo "== export axiom closure =="
python3 "$ROOT/scripts/check_export_axioms.py" "$EXPORT_FILE"

echo "PASS: dual-kernel full-closure replay of $MODULE"
