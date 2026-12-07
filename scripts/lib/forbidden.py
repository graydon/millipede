"""Report forbidden tactics and declarations in Lean sources.

Usage: python3 -I forbidden.py ROOT

Every `.lean` file under ROOT is read with its comments and string literals removed, and each
use of `sorry`, `admit`, `native_decide`, `ofReduceBool`, an `axiom` declaration, or `bv_decide`
outside the encoding files of a target is printed as `path:line: what`. The exit status is 1 when
anything is printed. Files under `.lake`, `build`, `.claude` (which holds the agents' work trees,
checkouts of other branches audited on those branches) and any directory named `scratch` or
`Scratch` are skipped.
"""

import os
import re
import sys

SKIP_DIRS = {".lake", "build", ".git", ".claude", "scratch", "Scratch"}

WORD_RULES = [
    ("sorry", re.compile(r"(?<![\w.'])sorry(?![\w'])")),
    ("admit", re.compile(r"(?<![\w.'])admit(?![\w'])")),
    ("native_decide", re.compile(r"(?<![\w.'])native_decide(?![\w'])")),
    ("ofReduceBool", re.compile(r"ofReduceBool")),
]
AXIOM_RULE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable|unsafe|partial|public)[ \t]+)*axiom(?![\w'])",
    re.MULTILINE,
)
BV_DECIDE = re.compile(r"(?<![\w.'])bv_decide(?![\w'])")
BV_ALLOWED = re.compile(r"(^|/)Millipede/Target/[^/]+/(Encode|Decode|RoundTrip)[^/]*\.lean$")


def strip(text):
    """Blank out comments and string literals, keeping newlines so line numbers survive."""
    out = []
    i, n = 0, len(text)
    depth = 0
    while i < n:
        c = text[i]
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif text.startswith("'\"'", i):
            out.append("   ")
            i += 3
        elif c == '"':
            out.append(" ")
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    out.append("  " if text[i + 1] != "\n" else " \n")
                    i += 2
                    continue
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            out.append(" ")
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def line_of(text, pos):
    return text.count("\n", 0, pos) + 1


def main():
    root = sys.argv[1]
    found = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
        for name in sorted(filenames):
            if not name.endswith(".lean"):
                continue
            path = os.path.join(dirpath, name)
            rel = os.path.relpath(path, root)
            with open(path, encoding="utf-8") as f:
                text = strip(f.read())
            for what, rule in WORD_RULES:
                for m in rule.finditer(text):
                    found.append(f"{rel}:{line_of(text, m.start())}: {what}")
            for m in AXIOM_RULE.finditer(text):
                found.append(f"{rel}:{line_of(text, m.end())}: axiom declaration")
            if not BV_ALLOWED.search(rel):
                for m in BV_DECIDE.finditer(text):
                    found.append(f"{rel}:{line_of(text, m.start())}: bv_decide outside encoding lemmas")
    for line in found:
        print(line)
    sys.exit(1 if found else 0)


if __name__ == "__main__":
    main()
