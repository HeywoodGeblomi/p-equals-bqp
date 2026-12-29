#!/usr/bin/env python3
"""Verify that FullClosure imports every declared library in lakefile.toml.

The repository's original 148 [[lean_lib]] roots must all lie in the
transitive import closure of FullClosure.lean. FullClosure itself is the
umbrella and is excluded from that required set.

Also checks:
  * every declared library has a matching root .lean file;
  * every root .lean file other than FullClosure.lean is a declared library;
  * UnifiedFrontier / NonTrivialWitnesses coverage is reported for diagnostics.

Standard library only. Exit 0 on success.
"""
from __future__ import annotations

import argparse
import os
import re
import sys

UMBRELLA = "FullClosure"
LIB_NAME_RE = re.compile(r'^name = "([^"]+)"\s*$')
IMPORT_RE = re.compile(r"^import\s+(\S+)")


def parse_lakefile_libs(path: str) -> list[str]:
    libs: list[str] = []
    in_lib = False
    with open(path, encoding="utf-8") as f:
        for raw in f:
            line = raw.strip()
            if line == "[[lean_lib]]":
                in_lib = True
                continue
            if in_lib:
                m = LIB_NAME_RE.match(line)
                if m:
                    libs.append(m.group(1))
                    in_lib = False
    return libs


def parse_imports(path: str) -> list[str]:
    imps: list[str] = []
    with open(path, encoding="utf-8") as f:
        for raw in f:
            line = raw.strip()
            if not line or line.startswith("--"):
                continue
            m = IMPORT_RE.match(line)
            if m:
                imps.append(m.group(1))
    return imps


def closure(starts: list[str], imports: dict[str, list[str]]) -> set[str]:
    seen: set[str] = set()
    stack = list(starts)
    while stack:
        name = stack.pop()
        if name in seen:
            continue
        seen.add(name)
        stack.extend(imports.get(name, []))
    return seen


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", default=None, help="repository root")
    args = ap.parse_args()
    repo = args.repo or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

    lakefile = os.path.join(repo, "lakefile.toml")
    libs = parse_lakefile_libs(lakefile)
    if UMBRELLA not in libs:
        print(f"FAIL: {UMBRELLA} is not declared in lakefile.toml")
        return 1
    required = [n for n in libs if n != UMBRELLA]
    if len(required) != 148:
        print(f"FAIL: expected 148 original libraries, found {len(required)}")
        return 1

    lean_files = sorted(
        fn[:-5] for fn in os.listdir(repo) if fn.endswith(".lean") and os.path.isfile(os.path.join(repo, fn))
    )
    missing_files = sorted(set(libs) - set(lean_files))
    extra_files = sorted(set(lean_files) - set(libs))
    ok = True
    if missing_files:
        print("FAIL: declared libraries with no root .lean file:", ", ".join(missing_files))
        ok = False
    if extra_files:
        print("FAIL: root .lean files not declared in lakefile.toml:", ", ".join(extra_files))
        ok = False

    imports = {name: parse_imports(os.path.join(repo, name + ".lean")) for name in lean_files}
    covered = closure([UMBRELLA], imports)
    missing = sorted(set(required) - covered)
    extra_mods = sorted(n for n in covered if n not in set(required) | {UMBRELLA} and n in set(lean_files))
    print(f"declared original libraries: {len(required)}")
    print(f"{UMBRELLA} import closure size (project modules): {len([n for n in covered if n in set(lean_files)])}")
    if missing:
        print("FAIL: libraries not in FullClosure import closure:")
        for n in missing:
            print(f"  {n}")
        ok = False
    if extra_mods:
        print("FAIL: FullClosure imports undeclared project modules:", ", ".join(extra_mods))
        ok = False

    uf = closure(["UnifiedFrontier"], imports)
    nt = closure(["NonTrivialWitnesses"], imports)
    print(f"UnifiedFrontier closure: {len(uf & set(required))}/{len(required)}")
    print(f"NonTrivialWitnesses closure: {len(nt & set(required))}/{len(required)}")
    uncovered_before = sorted(set(required) - nt)
    print("previously uncovered by NonTrivialWitnesses:", ", ".join(uncovered_before) or "(none)")

    if ok:
        print(f"PASS: {UMBRELLA} covers all {len(required)} declared libraries")
        return 0
    print("FAIL: full-closure coverage check failed")
    return 1


if __name__ == "__main__":
    sys.exit(main())
