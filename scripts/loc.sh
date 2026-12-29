#!/usr/bin/env bash
# Print the lines of Lean code (not blanks or comments, as tokei counts them) in each directory of
# the compiler, the compiler's total, the stdlib (`Millipede/Lib`), the examples, and the tests.
# The compiler's budget of 150,000 lines of code counts proofs and leaves out `stdlib`,
# `examples`, and `tests`.
set -u
cd "$(dirname "$0")/.."

if [ "${1:-}" = "--breakdown" ]; then
  python3 - <<'PY'
import os
import re
from pathlib import Path

DIRS = ["Backend", "Compile", "Core", "Link", "Meta", "Object", "Target", "Translate"]

THM_RE = re.compile(
    r"^(?:(?:public|private|protected|noncomputable|unsafe|partial|meta|@\[[^\]]*\])\s+)*(?:theorem|lemma)\b"
)
STRUCT_IFC_RE = re.compile(
    r"^(?:(?:public|private|protected|noncomputable|unsafe|partial|meta|@\[[^\]]*\])\s+)*(?:structure|class|inductive)\b"
)
PRIV_RE = re.compile(r"\bprivate\b")
PUB_RE = re.compile(r"\bpublic\b")
PUB_SEC_RE = re.compile(r"^(?:@\[[^\]]*\]\s+)*public\s+(?:meta\s+)?section\b")
PLAIN_SCOPE_RE = re.compile(r"^(?:(?:meta\s+)?section|namespace)\b")
END_SCOPE_RE = re.compile(r"^end\b")
DECL_START_RE = re.compile(
    r"^(?:(?:public|private|protected|noncomputable|unsafe|partial|meta|@\[[^\]]*\])\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque|example|"
    r"namespace|section|end|open|variable|universe|import|attribute|set_option|deriving|"
    r"mutual|export|initialize|builtin_initialize|mp\b|#)"
)


def strip_comments(text: str) -> list[str]:
    """Replace Lean comments (-- and nested /- -/) with spaces, preserving line structure."""
    out = []
    i = 0
    n = len(text)
    block_depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                out.extend((" ", " "))
                i += 2
            elif ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out).splitlines()


def scan_depth_and_split(line: str, depth: int) -> tuple[int, bool]:
    """Update paren/brace/bracket depth and report if := or 'where' appears at depth 0."""
    i = 0
    n = len(line)
    in_str = False
    found_split = False
    while i < n:
        ch = line[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
            elif ch in "({[":
                depth += 1
            elif ch in ")}]":
                depth = max(0, depth - 1)
            elif depth == 0:
                if ch == ":" and i + 1 < n and line[i + 1] == "=":
                    found_split = True
                elif line.startswith("where", i):
                    prev_ok = i == 0 or not (line[i - 1].isalnum() or line[i - 1] == "_")
                    next_ok = i + 5 == n or not (line[i + 5].isalnum() or line[i + 5] == "_")
                    if prev_ok and next_ok:
                        found_split = True
        i += 1
    return depth, found_split


def count_file(path: Path) -> tuple[int, int, int, int, int, int]:
    """Return (struct_ifc, defs_code, thm_stmts, proofs, non_priv_thms, priv_thms) for one Lean file."""
    lines = strip_comments(path.read_text(encoding="utf-8"))
    struct_ifc = 0
    defs_code = 0
    thm_stmts = 0
    proofs = 0
    non_priv = 0
    priv = 0
    state = "code"
    decl_indent = 0
    depth = 0
    pending_attr = False
    is_module = False
    scope_stack: list[bool] = []

    for raw in lines:
        stripped = raw.strip()
        if not stripped:
            continue
        indent = len(raw) - len(raw.lstrip(" \t"))

        if state == "proof":
            if indent <= decl_indent and not stripped.startswith(("|", ":=", "where")) and DECL_START_RE.match(stripped):
                state = "code"
            else:
                proofs += 1
                continue

        if state == "thm_stmt":
            if indent <= decl_indent and not stripped.startswith(("|", ":=", "where", "→", "∧", "∨", ")", "]", "}")) and DECL_START_RE.match(stripped):
                state = "code"
            else:
                thm_stmts += 1
                depth, split = scan_depth_and_split(stripped, depth)
                if split:
                    state = "proof"
                continue

        if state == "struct_ifc":
            if stripped.startswith("deriving"):
                struct_ifc += 1
                state = "code"
                continue
            if indent <= decl_indent and not stripped.startswith(("|", ":=", "where", "extends", "→", "∧", "∨", ")", "]", "}")) and DECL_START_RE.match(stripped):
                state = "code"
            else:
                struct_ifc += 1
                continue

        is_attr_only = stripped.startswith("@[") and stripped.endswith("]")
        is_thm = bool(THM_RE.match(stripped))
        if is_thm:
            prefix = stripped.split("theorem")[0].split("lemma")[0]
            if PRIV_RE.search(prefix):
                priv += 1
            elif is_module and not any(scope_stack) and not PUB_RE.search(prefix):
                priv += 1
            else:
                non_priv += 1
            thm_stmts += 1
            decl_indent = indent
            depth, split = scan_depth_and_split(stripped, 0)
            state = "proof" if split else "thm_stmt"
            pending_attr = False
        elif STRUCT_IFC_RE.match(stripped):
            struct_ifc += 1
            decl_indent = indent
            state = "struct_ifc"
            pending_attr = False
        else:
            if stripped == "module":
                is_module = True
            elif PUB_SEC_RE.match(stripped):
                scope_stack.append(True)
            elif PLAIN_SCOPE_RE.match(stripped):
                scope_stack.append(False)
            elif END_SCOPE_RE.match(stripped) and scope_stack:
                scope_stack.pop()
            defs_code += 1
            pending_attr = is_attr_only

    return struct_ifc, defs_code, thm_stmts, proofs, non_priv, priv


print(f"{'Dir':<10} {'Struct/Ifc':>10} {'Defs/Code':>9} {'ThmStmts':>9} {'Proofs':>9} {'Total':>9} {'Proof%':>7}  {'NonPriv':>7} {'Priv':>6}")
print("-" * 85)
tot_si = tot_d = tot_s = tot_p = tot_np = tot_pr = 0
for d in DIRS:
    si_sum = d_sum = s_sum = p_sum = np_sum = pr_sum = 0
    for f in sorted(Path("Millipede", d).rglob("*.lean")):
        si, dc, ts, prf, np_c, pr_c = count_file(f)
        si_sum += si
        d_sum += dc
        s_sum += ts
        p_sum += prf
        np_sum += np_c
        pr_sum += pr_c
    total = si_sum + d_sum + s_sum + p_sum
    pct = (100.0 * p_sum / total) if total else 0.0
    print(f"{d:<10} {si_sum:>10} {d_sum:>9} {s_sum:>9} {p_sum:>9} {total:>9} {pct:>6.1f}%  {np_sum:>7} {pr_sum:>6}")
    tot_si += si_sum
    tot_d += d_sum
    tot_s += s_sum
    tot_p += p_sum
    tot_np += np_sum
    tot_pr += pr_sum

grand = tot_si + tot_d + tot_s + tot_p
gpct = (100.0 * tot_p / grand) if grand else 0.0
print("-" * 85)
print(f"{'compiler':<10} {tot_si:>10} {tot_d:>9} {tot_s:>9} {tot_p:>9} {grand:>9} {gpct:>6.1f}%  {tot_np:>7} {tot_pr:>6}")
PY
  exit 0
fi

code() { tokei "$@" -t Lean -o json 2>/dev/null | jq '.Lean.code // 0'; }
for dir in Millipede/*/; do
  name=$(basename "$dir")
  [ "$name" = Lib ] || [ "$name" = Tests ] || [ "$name" = Examples ] && continue
  printf '%-10s %7d\n' "$name" "$(code "$dir")"
done
printf '%-10s %7d\n' "compiler" "$(code Millipede Millipede.lean --exclude Lib --exclude Lib.lean \
  --exclude Tests --exclude Tests.lean --exclude Examples --exclude Examples.lean)"
printf '%-10s %7d\n' "stdlib" "$(code Millipede/Lib Millipede/Lib.lean)"
printf '%-10s %7d\n' "examples" "$(code Millipede/Examples Millipede/Examples.lean)"
printf '%-10s %7d\n' "tests" "$(code Millipede/Tests Millipede/Tests.lean)"
