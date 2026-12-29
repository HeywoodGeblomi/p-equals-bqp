#!/usr/bin/env python3
"""Walk a lean4export / leanexport NDJSON file and certify standard axioms.

Lean's prelude declares unused `sorryAx`. Unmodified nanoda therefore cannot
use `unpermitted_axiom_hard_error: true` on a complete export: the declaration
is present even when no theorem uses it. This script is the complementary
gate:

  * every declared axiom is one of
      {propext, Classical.choice, Quot.sound}
    or the unused prelude axiom `sorryAx`;
  * quotient primitives (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) may appear
    as `quot` declarations;
  * no declaration other than `sorryAx` itself depends on `sorryAx`;
  * no declaration depends on `Lean.ofReduceBool`, `Lean.trustCompiler`,
    `Lean.ofReduceNat`, or any other non-standard axiom.

The walker follows constant references in types, values, constructor types,
and recursor rules. It stores the expression DAG compactly so a multi-gigabyte
FullClosure export can be checked without materializing a Python set per
expression. Standard library only.

Usage:
  python3 scripts/check_export_axioms.py FullClosure.ndjson
"""
from __future__ import annotations

import argparse
import json
import sys
from array import array

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
QUOT_PRIMITIVES = {"Quot", "Quot.mk", "Quot.lift", "Quot.ind"}
UNUSED_PRELUDE_AXIOMS = {"sorryAx"}
ALLOWED_AXIOMS = STANDARD_AXIOMS | QUOT_PRIMITIVES


def name_to_str(names: list[tuple[int, str]], idx: int) -> str:
    parts: list[str] = []
    seen = 0
    while idx:
        if idx < 0 or idx >= len(names):
            return f"<missing-name-{idx}>"
        pre, payload = names[idx]
        parts.append(payload)
        idx = pre
        seen += 1
        if seen > 10000:
            return "<name-cycle>"
    return ".".join(reversed(parts))


def expr_children(rec: dict) -> list[int]:
    if "app" in rec:
        return [int(rec["app"]["fn"]), int(rec["app"]["arg"])]
    if "lam" in rec:
        return [int(rec["lam"]["type"]), int(rec["lam"]["body"])]
    if "forallE" in rec:
        return [int(rec["forallE"]["type"]), int(rec["forallE"]["body"])]
    if "letE" in rec:
        let = rec["letE"]
        return [int(let["type"]), int(let["value"]), int(let["body"])]
    if "proj" in rec:
        return [int(rec["proj"]["struct"])]
    if "mdata" in rec:
        return [int(rec["mdata"]["expr"])]
    return []


def as_items(body):
    if isinstance(body, list):
        return body
    return [body]


class ExprDag:
    """Compact expression DAG: optional constant id plus up to three children."""

    def __init__(self) -> None:
        self.const_id = array("i")
        self.c0 = array("i")
        self.c1 = array("i")
        self.c2 = array("i")

    def ensure(self, ie: int) -> None:
        while len(self.const_id) <= ie:
            self.const_id.append(-1)
            self.c0.append(-1)
            self.c1.append(-1)
            self.c2.append(-1)

    def set_expr(self, ie: int, const_id: int, children: list[int]) -> None:
        self.ensure(ie)
        self.const_id[ie] = const_id
        kids = children + [-1, -1, -1]
        self.c0[ie] = kids[0]
        self.c1[ie] = kids[1]
        self.c2[ie] = kids[2]

    def constants_in(self, roots: list[int], id_to_name: list[str]) -> set[str]:
        """Collect constant names reachable from expression roots."""
        n = len(self.const_id)
        seen = bytearray(n)
        stack = [r for r in roots if 0 <= r < n]
        found: set[str] = set()
        const_id = self.const_id
        c0 = self.c0
        c1 = self.c1
        c2 = self.c2
        while stack:
            ie = stack.pop()
            if seen[ie]:
                continue
            seen[ie] = 1
            cid = const_id[ie]
            if cid >= 0:
                found.add(id_to_name[cid])
            for child in (c0[ie], c1[ie], c2[ie]):
                if child >= 0 and child < n and not seen[child]:
                    stack.append(child)
        return found


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("export_file")
    args = ap.parse_args()

    names: list[tuple[int, str]] = [(0, "")]
    name_ids: dict[str, int] = {}
    id_to_name: list[str] = []
    dag = ExprDag()
    decls: dict[str, set[str]] = {}
    axioms: set[str] = set()
    quot_names: set[str] = set()
    decl_order: list[str] = []

    def intern_name(name_idx: int) -> int:
        s = name_to_str(names, int(name_idx))
        got = name_ids.get(s)
        if got is None:
            got = len(id_to_name)
            name_ids[s] = got
            id_to_name.append(s)
        return got

    def add_decl(name_idx: int, roots: list[int], kind: str) -> None:
        n = name_to_str(names, int(name_idx))
        used = dag.constants_in(roots, id_to_name)
        used.discard(n)
        decls[n] = used
        decl_order.append(n)
        if kind == "axiom":
            axioms.add(n)
        elif kind == "quot":
            quot_names.add(n)

    with open(args.export_file, encoding="utf-8") as f:
        for lineno, raw in enumerate(f, 1):
            raw = raw.strip()
            if not raw:
                continue
            try:
                rec = json.loads(raw)
            except json.JSONDecodeError as e:
                print(f"FAIL: {args.export_file}:{lineno}: invalid JSON ({e})")
                return 1
            if "meta" in rec:
                continue
            if "in" in rec and "str" in rec:
                idx = int(rec["in"])
                while len(names) <= idx:
                    names.append((0, ""))
                names[idx] = (int(rec["str"]["pre"]), rec["str"]["str"])
                continue
            if "in" in rec and "num" in rec:
                idx = int(rec["in"])
                while len(names) <= idx:
                    names.append((0, ""))
                names[idx] = (int(rec["num"]["pre"]), str(int(rec["num"]["i"])))
                continue
            if "ie" in rec:
                ie = int(rec["ie"])
                cid = -1
                if "const" in rec:
                    cid = intern_name(int(rec["const"]["name"]))
                dag.set_expr(ie, cid, expr_children(rec))
                continue
            if "axiom" in rec:
                for item in as_items(rec["axiom"]):
                    add_decl(item["name"], [int(item["type"])], "axiom")
                continue
            if "thm" in rec:
                for item in as_items(rec["thm"]):
                    add_decl(item["name"], [int(item["type"]), int(item["value"])], "thm")
                continue
            if "def" in rec:
                for item in as_items(rec["def"]):
                    add_decl(item["name"], [int(item["type"]), int(item["value"])], "def")
                continue
            if "opaque" in rec:
                for item in as_items(rec["opaque"]):
                    add_decl(item["name"], [int(item["type"]), int(item["value"])], "opaque")
                continue
            if "quot" in rec:
                for item in as_items(rec["quot"]):
                    add_decl(item["name"], [int(item["type"])], "quot")
                continue
            if "inductive" in rec:
                block = rec["inductive"]
                for item in block.get("types", []):
                    add_decl(item["name"], [int(item["type"])], "inductive")
                for item in block.get("ctors", []):
                    add_decl(item["name"], [int(item["type"])], "constructor")
                for item in block.get("recs", []):
                    roots = [int(item["type"])]
                    for rule in item.get("rules", []):
                        roots.append(int(rule["rhs"]))
                    add_decl(item["name"], roots, "recursor")
                continue

    extra_axioms = sorted(axioms - STANDARD_AXIOMS - UNUSED_PRELUDE_AXIOMS)
    print(f"declared axioms: {sorted(axioms)}")
    print(f"quot primitives: {sorted(quot_names)}")
    if extra_axioms:
        print("FAIL: non-standard axiom declaration(s):", ", ".join(extra_axioms))
        return 1
    if "sorryAx" in axioms:
        print("note: prelude axiom sorryAx is declared; checking that no other declaration uses it")

    def closure_axioms(start: str) -> set[str]:
        seen: set[str] = set()
        stack = [start]
        reached: set[str] = set()
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            if cur in axioms or cur in QUOT_PRIMITIVES:
                reached.add(cur)
            for d in decls.get(cur, ()):
                if d not in seen:
                    stack.append(d)
        return reached

    bad = []
    sorry_users = []
    checked = 0
    for n in decl_order:
        if n in UNUSED_PRELUDE_AXIOMS:
            continue
        reached = closure_axioms(n)
        checked += 1
        extra = sorted(a for a in reached if a not in ALLOWED_AXIOMS)
        if extra:
            bad.append((n, extra))
            if "sorryAx" in extra:
                sorry_users.append(n)

    print(f"checked {checked} declarations")
    if bad:
        print(f"FAIL: {len(bad)} declaration(s) depend on non-standard axioms")
        for n, extra in bad[:50]:
            print(f"  {n}: {extra}")
        if len(bad) > 50:
            print(f"  ... {len(bad) - 50} more")
        if sorry_users:
            print(f"FAIL: {len(sorry_users)} declaration(s) depend on sorryAx")
        return 1
    print(
        "PASS: every declaration depends only on standard axioms "
        "{propext, Classical.choice, Quot.sound} plus quotient primitives; "
        "sorryAx is unused"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
