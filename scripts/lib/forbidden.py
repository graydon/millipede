"""Report forbidden tactics and declarations in Lean sources.

Usage: python3 -I forbidden.py ROOT

Every `.lean` file under ROOT is read with its comments and string literals removed, and each
use of `sorry`, `admit`, `native_decide`, `ofReduceBool`, an `axiom` declaration, or `bv_decide`
outside the encoding files of a target is printed as `path:line: what`. The exit status is 1 when
anything is printed. Files under `.lake`, `build` and any directory named `scratch` or `Scratch`
are skipped. So is an agent's work tree, a checkout of another branch audited on that branch,
but only one that lies directly in ROOT's `.claude/worktrees` (outside every source directory),
that `git worktree list` names and does not mark prunable, whose own `.git` file and
registration point at each other, and under which ROOT's checkout tracks no file. A work tree
anywhere else is scanned, and when git cannot be asked, nothing more is skipped.
"""

import os
import re
import subprocess
import sys

SKIP_DIRS = {".lake", "build", ".git", "scratch", "Scratch"}
# the one place where an agent's work tree may lie and be skipped
WORKTREES = os.path.join(".claude", "worktrees")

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


def git(root, *args):
    return subprocess.run(["git", "-C", root, *args],
                          capture_output=True, text=True, check=True).stdout


def live_worktree(root, path, gitdir):
    """Whether PATH is a live linked work tree in ROOT's `.claude/worktrees`: it lies directly
    there, its `.git` file names GITDIR, GITDIR's registration names it back, and ROOT's checkout
    tracks no file under it."""
    rel = os.path.relpath(path, os.path.realpath(root))
    if os.path.dirname(rel) != WORKTREES:
        return False
    marker = os.path.join(path, ".git")
    back = os.path.join(gitdir, "gitdir")
    if not os.path.isfile(marker) or not os.path.isfile(back):
        return False
    with open(marker, encoding="utf-8") as f:
        text = f.read().strip()
    if not text.startswith("gitdir: "):
        return False
    pointed = text[len("gitdir: "):]
    if not os.path.isabs(pointed):
        pointed = os.path.join(path, pointed)
    if os.path.realpath(pointed) != os.path.realpath(gitdir):
        return False
    with open(back, encoding="utf-8") as f:
        if os.path.realpath(f.read().strip()) != os.path.realpath(marker):
            return False
    return git(root, "ls-files", "--", rel).strip() == ""


def linked_worktrees(root):
    """The live agent work trees of the repository at ROOT, as real paths: those `git worktree
    list` registers without marking them prunable and that `live_worktree` accepts. When git
    cannot be asked, the set is empty and every directory is scanned."""
    try:
        listing = git(root, "worktree", "list", "--porcelain")
        own = os.path.realpath(git(root, "rev-parse", "--show-toplevel").strip())
        if own != os.path.realpath(root):
            return set()
        common = git(root, "rev-parse", "--path-format=absolute", "--git-common-dir").strip()
        result = set()
        for entry in listing.strip().split("\n\n"):
            lines = entry.splitlines()
            paths = [l[len("worktree "):] for l in lines if l.startswith("worktree ")]
            if len(paths) != 1 or any(l.startswith("prunable") for l in lines):
                continue
            path = os.path.realpath(paths[0])
            gitdir = os.path.join(common, "worktrees", os.path.basename(paths[0]))
            if path != own and live_worktree(root, path, gitdir):
                result.add(path)
        return result
    except (OSError, subprocess.CalledProcessError):
        return set()


def main():
    root = sys.argv[1]
    linked = linked_worktrees(root)
    found = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(
            d for d in dirnames
            if d not in SKIP_DIRS and os.path.realpath(os.path.join(dirpath, d)) not in linked)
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
