#!/usr/bin/env python3
"""Zero `sorry` / `admit` / `native_decide` check for HeywoodGeblomi/p-equals-bqp.

Why a pinned, standard-library-only script instead of an external tool such as
`sorry-detect`: it is deterministic, needs no download or install step in CI
(no supply-chain dependency), and is versioned in the repository alongside the
code it checks.

The scanner is comment- and string-aware for Lean 4:
  * `--` line comments,
  * nested `/- ... -/` block comments, including docstrings `/-- ... -/` and
    module docs `/-! ... -/`,
  * string literals `"..."` (with backslash escapes), raw strings `r"..."` /
    `r#"..."#`, and character literals `'x'` (a prime `'` inside an identifier
    such as `h'` is not treated as a character literal).
So docstring mentions such as "zero `sorry`" do NOT count, while a real token
in code DOES fail.

Default scope: every `*.lean` file in the repository root (tracked or not),
excluding `.lake/` and dot-directories.  Extra files/directories may be passed
as arguments.

Exits nonzero on any occurrence of \b(sorry|admit|native_decide)\b outside
comments and string/character literals, printing `file:line:token`.
"""
import argparse
import os
import re
import sys

TOKEN_RE = re.compile(r"(?<![\w'])(sorry|admit|native_decide)(?![\w'])")
IDENT_CHARS = set("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_'!?")


def strip_comments_and_strings(src):
    """Replace comments and string/char literal contents by spaces, keeping newlines."""
    out = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        two = src[i:i + 2]
        if two == "--":
            j = src.find("\n", i)
            j = n if j == -1 else j
            out.append(" " * (j - i))
            i = j
            continue
        if two == "/-":
            depth, j = 0, i
            while j < n:
                if src[j:j + 2] == "/-":
                    depth += 1
                    j += 2
                elif src[j:j + 2] == "-/":
                    depth -= 1
                    j += 2
                    if depth == 0:
                        break
                else:
                    j += 1
            out.append("".join(ch if ch == "\n" else " " for ch in src[i:j]))
            i = j
            continue
        # raw string: r"..." or r#"..."#, only when r starts a token
        if c == "r" and (i == 0 or src[i - 1] not in IDENT_CHARS):
            m = re.match(r'r(#*)"', src[i:])
            if m:
                close = '"' + m.group(1)
                start = i + m.end()
                j = src.find(close, start)
                j = n if j == -1 else j + len(close)
                out.append("".join(ch if ch == "\n" else " " for ch in src[i:j]))
                i = j
                continue
        if c == '"':
            j = i + 1
            while j < n:
                if src[j] == "\\":
                    j += 2
                    continue
                if src[j] == '"':
                    j += 1
                    break
                j += 1
            j = min(j, n)
            out.append("".join(ch if ch == "\n" else " " for ch in src[i:j]))
            i = j
            continue
        if c == "'" and (i == 0 or src[i - 1] not in IDENT_CHARS):
            # character literal 'x' or '\n'; otherwise a prime / quotation mark
            m = re.match(r"'(?:\\.|[^'\\\n])'", src[i:])
            if m:
                out.append(" " * m.end())
                i += m.end()
                continue
        out.append(c)
        i += 1
    return "".join(out)


def lean_files(paths):
    files = []
    for p in paths:
        if os.path.isdir(p):
            for root, dirs, names in os.walk(p):
                dirs[:] = sorted(d for d in dirs if not d.startswith("."))
                for nm in sorted(names):
                    if nm.endswith(".lean"):
                        files.append(os.path.join(root, nm))
        else:
            files.append(p)
    return files


def scan(path):
    with open(path, encoding="utf-8") as f:
        src = f.read()
    code = strip_comments_and_strings(src)
    hits = []
    for m in TOKEN_RE.finditer(code):
        line = code.count("\n", 0, m.start()) + 1
        hits.append((line, m.group(1)))
    raw = len(re.findall(r"\b(sorry|admit|native_decide)\b", src))
    return hits, raw


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("paths", nargs="*", help="files or directories (default: repo root)")
    args = ap.parse_args()
    repo = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    paths = args.paths or [repo]

    files = lean_files(paths)
    if not files:
        print("FAIL: no .lean files found")
        return 1
    total_hits, total_raw = 0, 0
    for f in files:
        hits, raw = scan(f)
        total_raw += raw
        rel = os.path.relpath(f, repo) if os.path.isabs(f) or not args.paths else f
        for line, tok in hits:
            print(f"{rel}:{line}:{tok}")
        total_hits += len(hits)
    stage4 = sum(1 for f in files if os.path.basename(f).startswith("Stage4"))
    print(f"scanned {len(files)} .lean file(s) ({stage4} Stage4*.lean); "
          f"{total_raw} raw textual occurrence(s) of sorry/admit/native_decide "
          f"(comments/strings included), {total_hits} in code")
    if total_hits:
        print(f"FAIL: {total_hits} sorry/admit/native_decide occurrence(s) in code")
        return 1
    print("PASS: zero sorry/admit/native_decide in code")
    return 0


if __name__ == "__main__":
    sys.exit(main())
