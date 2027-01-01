"""Mechanical Lean readability linter for Millipede.

Enforces objective readability checks from Section 2 of
`doc/plans/proof_readability_and_doc_hygiene.md` and `doc/agents/STYLE.md` (Rules 8, 11, 13).

Always-on checks (run in `--enforced`, `--files`, `--staged`, and `--diff`):
  1. binders            - theorem/lemma binder groups: <= 6 total and <= 4 explicit `(...)`
                          (escape hatch: `-- readability-allow: binders (<reason>)`)
  2. length             - tactic proof body <= 60 non-blank code lines across `theorem`/`lemma`
                          (`:= by`, `| ... => by`, `:= fun ... => by`, local `where` helpers,
                          and individual `by` fields in `theorem ... where`), tactic `def`
                          (`:= by`, `:= fun ... => by`, and individual `by` fields in `def ... where`),
                          and `mp prove` blocks
                          (escape hatch: `-- readability-allow: length (<reason>)`)
  3. semicolon          - 0 semicolon-packed tactic lines (`; ` followed by a tactic) in proof bodies
                          (no escape hatch; `<;>`, strings, char literals, comments, and non-proof
                          `do`/term definitions are excluded)
  4. multi-exists       - no anonymous `∃ ..., A ∧ B ∧ C` (3+ conjuncts) in theorem/lemma statements
                          (no escape hatch; use a named outcome structure)
  5. destructure        - no `obtain ⟨...⟩` (or `rcases ... with ⟨...⟩` in `mp prove`) with >= 4
                          positional fields in proof bodies
  6. wildcards          - no runs of 4 or more consecutive `_` arguments in proof bodies
  7. transport          - no raw `▸` transport casts in proof bodies
  8. undoc-structure    - every `structure` and every declared field carries a `/-- ... -/` doc
                          comment (no escape hatch)
  9. invalid-escape     - rejects disallowed escape rules, empty reasons, or in-body escapes
 10. stale-escape       - flags `-- readability-allow: <rule>` when `<rule>` would not have fired
                          (or is duplicated) on its declaration
 11. orphan-escape      - flags `-- readability-allow: ...` comments not attached to a checked
                          declaration
 12. contract-conjuncts - Rule 13: `requires` and `ensures` clauses on `mp def` declarations must
                          each have <= 4 top-level `∧` conjuncts

Diff-only ratchet checks (run ONLY on added/modified lines/declarations in `--staged` and `--diff`,
never blaming untouched legacy code in `--enforced` or `--files`):
  - destructure (extended)  - 4+-field `rcases ... with ⟨...⟩`, `rintro ⟨...⟩`, and
                              `have`/`let`/`fun` `⟨...⟩` in `theorem`/`lemma` and `mp prove`
  - wildcards (extended)    - `⟨..., _, _, _, _, ...⟩` runs of 4+ consecutive `_` fields
  - proj-chain              - depth >= 3 `.1`/`.2` projection chains (e.g. `.2.2.1`, `.2.2.2`)
  - multi-exists (post-let) - `∃ ..., A ∧ B ∧ C` following a `let`/`match` in theorem statements
  - length (struct-where)   - total `theorem ... where` / `def ... where` (with `by`) > 60 lines
  - anon-hyp-pack           - explicit `(h : A ∧ B ∧ C ∧ D)` hypothesis with >= 4 conjuncts
  - pure-conj-conclusion    - bare `A ∧ B ∧ C` (>= 3 top-level conjuncts) theorem conclusion
  - binders (post-colon)    - post-colon `∀`/`→` binder-count overflow (> 6 total or > 4 explicit)

Modes:
  --staged             check declarations touched in the staged git index (for pre-commit)
  --diff RANGE         check declarations touched in a git commit range (e.g. BASE..HEAD)
  --enforced           check all declarations under ENFORCED_DIRS (for audit.sh / Wave 5)
  --files FILE ...     check all declarations in the listed Lean files
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

# Wave 5 directory ratchet: directories listed here are checked in full by `--enforced` and on
# every staged change touching them.
ENFORCED_DIRS: list[str] = [
    "Millipede/Backend",
    "Millipede/Compile",
    "Millipede/Core",
    "Millipede/Examples/Lz4",
    "Millipede/Examples/Wg",
    "Millipede/Lib",
    "Millipede/Link",
    "Millipede/Meta",
    "Millipede/Object",
    "Millipede/Target",
    "Millipede/Translate",
]

SKIP_DIRS = {".lake", "build", ".git", ".claude", "scratch", "Scratch"}

MAX_TOTAL_BINDERS = 6
MAX_EXPLICIT_BINDERS = 4
MAX_PROOF_LINES = 60
MIN_EXISTS_CONJUNCTS = 3
MIN_OBTAIN_FIELDS = 4
MIN_WILDCARD_RUN = 4
MAX_CONTRACT_CONJUNCTS = 4
MIN_ANON_HYP_CONJUNCTS = 4
MIN_PURE_CONJ_CONJUNCTS = 3
MIN_PROJ_CHAIN_DEPTH = 3

ALLOWED_ESCAPES = {"binders", "length"}

ESCAPE_RE = re.compile(
    r"--\s*readability-allow:\s*([A-Za-z0-9_-]+(?:\s*,\s*[A-Za-z0-9_-]+)*)(?:\s*\(([^)]*)\))?"
)

MODIFIER_PREFIX = (
    r"(?:(?:public|private|protected|noncomputable|unsafe|partial|meta|local|scoped|"
    r"@\[[^\]]*\])\s+)*"
)

DECL_START_RE = re.compile(
    r"^"
    + MODIFIER_PREFIX
    + r"(?:theorem|lemma|structure|def|abbrev|inductive|class|instance|axiom|opaque|example|"
    r"namespace|section|end|open|variable|universe|import|attribute|set_option|deriving|"
    r"mutual|export|initialize|builtin_initialize|macro|syntax|elab|declare_syntax_cat|"
    r"infixl?|infixr|prefix|postfix|notation|run_cmd|add_decl_doc|mp\b|#)"
)

THM_START_RE = re.compile(r"^" + MODIFIER_PREFIX + r"(?:theorem|lemma)\s+([A-Za-z_][\w.']*)")
STRUCT_START_RE = re.compile(r"^" + MODIFIER_PREFIX + r"structure\s+([A-Za-z_][\w.']*)")
DEF_START_RE = re.compile(r"^" + MODIFIER_PREFIX + r"def\s+([A-Za-z_][\w.']*)")
MP_DEF_START_RE = re.compile(
    r"^" + MODIFIER_PREFIX + r"mp\s+def\s+(?:(?:inline|atomic)\s+)*([A-Za-z_][\w.']*)"
)
MP_PROVE_START_RE = re.compile(r"^" + MODIFIER_PREFIX + r"mp\s+prove(?:\s+([A-Za-z_][\w.']*))?\b")

SEMICOLON_PACKED_RE = re.compile(r"(?<!<);[ \t]+\S")
WILDCARD_RUN_RE = re.compile(r"(?<![\w'.])_(?:\s+_(?![\w'.])){3,}")
OBTAIN_ANGLE_RE = re.compile(r"\bobtain\s*⟨")
RCASES_ANGLE_RE = re.compile(r"\brcases\b[^:\n]*?\bwith\s*⟨")
RINTRO_ANGLE_RE = re.compile(r"\brintro\s*⟨")
BIND_ANGLE_RE = re.compile(r"\b(?:have|let|fun|λ)\s*⟨")
PROJ_CHAIN_RE = re.compile(r"(?:\.[12]){3,}(?![0-9])")
BY_START_RE = re.compile(r"^\s*by(?![\w'])")
ARROW_BY_RE = re.compile(r"=>\s*by(?![\w'])")
CTOR_LINE_RE = re.compile(r"^(?:(?:private|protected)\s+)?[A-Za-z_][\w.']*\s*::\s*$")
FIELD_HEAD_RE = re.compile(r"^(?:(?:private|protected)\s+)?([A-Za-z_][\w']*)(?:\b|\s)")
PAREN_FIELD_RE = re.compile(r"^\(\s*([A-Za-z_][\w']*)\s*:(?![:=])")

OPEN_DELIMS = {"(", "[", "{", "⦃", "⟨"}
CLOSE_DELIMS = {")", "]", "}", "⦄", "⟩"}
MATCHING_DELIM = {"(": ")", "[": "]", "{": "}", "⦃": "⦄", "⟨": "⟩"}


@dataclass
class LexedFile:
    """Result of lexing a Lean source file while preserving 1-based line numbers."""

    raw_lines: list[str]
    code_text: str
    code_lines: list[str]
    line_offsets: list[int]
    doc_comments: list[tuple[int, int, int, int]]  # (start_line, end_line, start_col, end_col)
    mod_doc_lines: set[int]
    escapes: list[tuple[int, str, str]]  # (line, rule, reason)


@dataclass
class Decl:
    """A parsed declaration (`theorem`, `lemma`, `structure`, `mp_def`, `mp_prove`, or `def`)."""

    kind: str  # "theorem" | "lemma" | "structure" | "mp_def" | "mp_prove" | "def"
    name: str
    start_line: int  # 1-based line of the keyword
    end_line: int  # 1-based last line belonging to the declaration
    preamble_start_line: int  # 1-based start of attached docs/attributes/escape comments
    indent: int


@dataclass
class Finding:
    """A single readability lint violation."""

    path: str
    line: int
    rule: str
    message: str

    def format(self) -> str:
        return f"{self.path}:{self.line}: [{self.rule}] {self.message}"


def _match_char_literal(text: str, i: int) -> int:
    """If text[i:] starts a Lean character literal, return its length; otherwise 0."""
    n = len(text)
    if i >= n or text[i] != "'":
        return 0
    if i > 0 and (text[i - 1].isalnum() or text[i - 1] in "_']"):
        return 0
    if i + 2 >= n:
        return 0
    if text[i + 1] == "\\":
        # Escaped char literal: '\n', '\'', '\\', '\xHH', '\uHHHH'
        if i + 3 < n and text[i + 2] == "x":
            if i + 5 < n and text[i + 5] == "'":
                return 6
            return 0
        if i + 3 < n and text[i + 2] == "u":
            if i + 7 < n and text[i + 7] == "'":
                return 8
            return 0
        if i + 3 < n and text[i + 3] == "'":
            return 4
        return 0
    if text[i + 1] not in ("'", "\n") and text[i + 2] == "'":
        return 3
    return 0


def lex_lean(text: str) -> LexedFile:
    """Blank comments, strings, and char literals while recording doc comments and escape hatches."""
    out: list[str] = []
    doc_comments: list[tuple[int, int, int, int]] = []
    mod_doc_lines: set[int] = set()
    escapes: list[tuple[int, str, str]] = []

    i = 0
    n = len(text)
    line = 1
    col = 0
    block_depth = 0
    block_kind = ""  # "doc" | "moddoc" | "plain"
    block_start_line = 0
    block_start_col = 0

    while i < n:
        ch = text[i]
        if block_depth > 0:
            if text.startswith("/-", i):
                block_depth += 1
                out.append("  ")
                i += 2
                col += 2
            elif text.startswith("-/", i):
                block_depth -= 1
                out.append("  ")
                i += 2
                col += 2
                if block_depth == 0:
                    if block_kind == "doc":
                        doc_comments.append((block_start_line, line, block_start_col, col))
                    elif block_kind == "moddoc":
                        for ln in range(block_start_line, line + 1):
                            mod_doc_lines.add(ln)
            elif ch == "\n":
                out.append("\n")
                i += 1
                line += 1
                col = 0
            else:
                out.append(" ")
                i += 1
                col += 1
        elif text.startswith("/-", i):
            block_depth = 1
            block_start_line = line
            block_start_col = col
            if text.startswith("/--", i):
                block_kind = "doc"
            elif text.startswith("/-!", i):
                block_kind = "moddoc"
            else:
                block_kind = "plain"
            out.append("  ")
            i += 2
            col += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            if j == -1:
                j = n
            comment_str = text[i:j]
            m = ESCAPE_RE.search(comment_str)
            if m:
                reason = (m.group(2) or "").strip()
                for raw_rule in m.group(1).split(","):
                    r = raw_rule.strip()
                    if r:
                        escapes.append((line, r, reason))
            out.append(" " * (j - i))
            col += j - i
            i = j
        elif ch == '"':
            out.append(" ")
            i += 1
            col += 1
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    if text[i + 1] == "\n":
                        out.append(" \n")
                        line += 1
                        col = 0
                    else:
                        out.append("  ")
                        col += 2
                    i += 2
                    continue
                if text[i] == "\n":
                    out.append("\n")
                    line += 1
                    col = 0
                else:
                    out.append(" ")
                    col += 1
                i += 1
            if i < n and text[i] == '"':
                out.append(" ")
                i += 1
                col += 1
        else:
            char_len = _match_char_literal(text, i)
            if char_len > 0:
                out.append(" " * char_len)
                i += char_len
                col += char_len
            else:
                out.append(ch)
                i += 1
                if ch == "\n":
                    line += 1
                    col = 0
                else:
                    col += 1

    code_text = "".join(out)
    raw_lines = text.splitlines()
    code_lines = code_text.splitlines()
    # Ensure equal lengths even if file ends with newline.
    while len(code_lines) < len(raw_lines):
        code_lines.append("")

    line_offsets = [0]
    offset = 0
    for ln in code_text.splitlines(keepends=True):
        offset += len(ln)
        line_offsets.append(offset)

    return LexedFile(
        raw_lines=raw_lines,
        code_text=code_text,
        code_lines=code_lines,
        line_offsets=line_offsets,
        doc_comments=doc_comments,
        mod_doc_lines=mod_doc_lines,
        escapes=escapes,
    )


def _indent_of(line: str) -> int:
    return len(line) - len(line.lstrip(" \t"))


def _name_end_offset(line: str, match: re.Match[str]) -> int:
    """Return the index in `line` immediately after capture group 1 of a match on `line.strip()`."""
    return _indent_of(line) + match.end(1)


def _is_kw_at(text: str, pos: int, kw: str) -> bool:
    """Return True if `text[pos:]` starts with standalone keyword `kw` (not a `.kw` field access)."""
    n = len(text)
    kl = len(kw)
    if not text.startswith(kw, pos):
        return False
    prev_ok = pos == 0 or not (text[pos - 1].isalnum() or text[pos - 1] in "_'.")
    next_ok = pos + kl == n or not (text[pos + kl].isalnum() or text[pos + kl] in "_'")
    return prev_ok and next_ok


def _preamble_start(lexed: LexedFile, start_line: int, prev_end_line: int) -> int:
    """Find the earliest attached doc/attribute/comment line directly preceding `start_line`.

    Stops at blank lines so stray comments separated by whitespace are not silently attached
    (enabling `orphan-escape` detection).
    """
    cur = start_line
    k = start_line - 1
    doc_by_end = {end: start for (start, end, _, _) in lexed.doc_comments}
    while k > prev_end_line:
        code = lexed.code_lines[k - 1].strip()
        raw = lexed.raw_lines[k - 1].strip()
        if k in lexed.mod_doc_lines:
            break
        if k in doc_by_end and code == "":
            cur = doc_by_end[k]
            k = cur - 1
            continue
        if code.startswith("@["):
            cur = k
            k -= 1
            continue
        if code == "":
            if raw == "":
                break
            cur = k
            k -= 1
            continue
        break
    return cur


def _update_delim_depth(depth: int, text: str) -> int:
    for ch in text:
        if ch in OPEN_DELIMS:
            depth += 1
        elif ch in CLOSE_DELIMS:
            depth = max(0, depth - 1)
    return depth


def parse_declarations(lexed: LexedFile) -> list[Decl]:
    """Identify all checked declarations (`theorem`, `lemma`, `structure`, `mp_def`, `mp_prove`, `def`)."""
    decls: list[Decl] = []
    n = len(lexed.code_lines)
    doc_start_indent: dict[int, int] = {}
    for s_line, _, s_col, _ in lexed.doc_comments:
        doc_start_indent[s_line] = s_col

    active: Decl | None = None
    last_code_line = 0
    prev_decl_end = 0
    paren_depth = 0

    for idx in range(n):
        lineno = idx + 1
        code_raw = lexed.code_lines[idx]
        stripped = code_raw.strip()

        if active is not None and paren_depth == 0:
            # Close active declaration if a new declaration, attribute, or doc comment starts
            # at or left of active.indent.
            close_now = False
            if stripped:
                indent = _indent_of(code_raw)
                if indent <= active.indent:
                    if active.kind == "structure":
                        if stripped.startswith("deriving") or DECL_START_RE.match(stripped) or stripped.startswith("@["):
                            close_now = True
                    else:
                        cont_prefixes = ("|", ":=", "where", "→", "∧", "∨", ")", "]", "}", "⟩")
                        if active.kind == "mp_def":
                            cont_prefixes = cont_prefixes + ("requires", "ensures", "cost", "effects", "events")
                        if (
                            not stripped.startswith(cont_prefixes)
                            and (DECL_START_RE.match(stripped) or stripped.startswith("@["))
                        ):
                            close_now = True
            elif lineno in doc_start_indent and doc_start_indent[lineno] <= active.indent:
                close_now = True
            elif lineno in lexed.mod_doc_lines and _indent_of(lexed.raw_lines[idx]) <= active.indent:
                close_now = True

            if close_now:
                active.end_line = max(active.start_line, last_code_line)
                decls.append(active)
                prev_decl_end = active.end_line
                active = None

        if not stripped:
            continue

        last_code_line = lineno

        if active is None and paren_depth == 0:
            m_thm = THM_START_RE.match(stripped)
            if m_thm:
                kw = "lemma" if re.search(r"\blemma\b", stripped.split(m_thm.group(1), 1)[0]) else "theorem"
                active = Decl(
                    kind=kw,
                    name=m_thm.group(1),
                    start_line=lineno,
                    end_line=lineno,
                    preamble_start_line=_preamble_start(lexed, lineno, prev_decl_end),
                    indent=_indent_of(code_raw),
                )
                paren_depth = _update_delim_depth(paren_depth, stripped)
                continue

            m_struct = STRUCT_START_RE.match(stripped)
            if m_struct:
                active = Decl(
                    kind="structure",
                    name=m_struct.group(1),
                    start_line=lineno,
                    end_line=lineno,
                    preamble_start_line=_preamble_start(lexed, lineno, prev_decl_end),
                    indent=_indent_of(code_raw),
                )
                paren_depth = _update_delim_depth(paren_depth, stripped)
                continue

            m_mp_def = MP_DEF_START_RE.match(stripped)
            if m_mp_def:
                active = Decl(
                    kind="mp_def",
                    name=m_mp_def.group(1),
                    start_line=lineno,
                    end_line=lineno,
                    preamble_start_line=_preamble_start(lexed, lineno, prev_decl_end),
                    indent=_indent_of(code_raw),
                )
                paren_depth = _update_delim_depth(paren_depth, stripped)
                continue

            m_mp_prove = MP_PROVE_START_RE.match(stripped)
            if m_mp_prove:
                name = m_mp_prove.group(1) or ""
                if not name and lineno < n:
                    nxt = lexed.code_lines[lineno].strip()
                    m_id = re.match(r"^([A-Za-z_][\w.']*)", nxt)
                    if m_id:
                        name = m_id.group(1)
                active = Decl(
                    kind="mp_prove",
                    name=name or "<mp prove>",
                    start_line=lineno,
                    end_line=lineno,
                    preamble_start_line=_preamble_start(lexed, lineno, prev_decl_end),
                    indent=_indent_of(code_raw),
                )
                paren_depth = _update_delim_depth(paren_depth, stripped)
                continue

            m_def = DEF_START_RE.match(stripped)
            if m_def:
                active = Decl(
                    kind="def",
                    name=m_def.group(1),
                    start_line=lineno,
                    end_line=lineno,
                    preamble_start_line=_preamble_start(lexed, lineno, prev_decl_end),
                    indent=_indent_of(code_raw),
                )
                paren_depth = _update_delim_depth(paren_depth, stripped)
                continue

            if DECL_START_RE.match(stripped):
                prev_decl_end = lineno

        paren_depth = _update_delim_depth(paren_depth, stripped)

    if active is not None:
        active.end_line = max(active.start_line, last_code_line)
        decls.append(active)

    return decls


def _has_doc_comment_before(lexed: LexedFile, target_line: int, min_line: int = 1) -> bool:
    """Return True if a `/-- ... -/` doc comment attaches to `target_line` (not below `min_line`)."""
    for s_line, e_line, _, _ in lexed.doc_comments:
        if e_line == target_line and s_line >= min_line:
            return True

    doc_by_end = {end: start for (start, end, _, _) in lexed.doc_comments}
    k = target_line - 1
    while k >= min_line:
        if k in lexed.mod_doc_lines:
            return False
        code = lexed.code_lines[k - 1].strip()
        if k in doc_by_end and doc_by_end[k] >= min_line and code == "":
            return True
        if code == "":
            k -= 1
            continue
        if code.startswith("@["):
            k -= 1
            continue
        return False
    return False


def _find_keyword_top_level(text: str, keyword: str, start: int = 0) -> int:
    """Find `keyword` as a standalone word at delimiter depth 0, or -1."""
    depth = 0
    i = start
    n = len(text)
    while i < n:
        ch = text[i]
        if ch in OPEN_DELIMS:
            depth += 1
            i += 1
            continue
        if ch in CLOSE_DELIMS:
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0 and _is_kw_at(text, i, keyword):
            return i
        i += 1
    return -1


def _find_assign_top_level(text: str, start: int = 0) -> int:
    """Find `:=` at delimiter depth 0, or -1."""
    depth = 0
    i = start
    n = len(text)
    while i < n:
        ch = text[i]
        if ch in OPEN_DELIMS:
            depth += 1
        elif ch in CLOSE_DELIMS:
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and i + 1 < n and text[i + 1] == "=":
            return i
        i += 1
    return -1


def _line_of_offset(text: str, base_line: int, offset: int) -> int:
    return base_line + text.count("\n", 0, offset)


def _unwrap_outer_parens(text: str) -> str:
    """Strip matching outer `(...)` pairs that enclose the entire expression."""
    s = text.strip()
    while s.startswith("(") and s.endswith(")"):
        d = 0
        wraps = True
        for idx, ch in enumerate(s):
            if ch in OPEN_DELIMS:
                d += 1
            elif ch in CLOSE_DELIMS:
                d -= 1
            if d == 0 and idx < len(s) - 1:
                wraps = False
                break
        if wraps:
            s = s[1:-1].strip()
        else:
            break
    return s


def _count_top_level_conjuncts(expr: str) -> int:
    """Count top-level `∧` conjuncts in `expr`, respecting balanced delimiters and lower-precedence
    connectives (`∀`, `∃`, `→`, `↔`, `∨`, `fun`/`λ`, `if`, `match`, `let`).
    """
    s = _unwrap_outer_parens(expr)
    if not s:
        return 0
    d = 0
    ands = 0
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch in OPEN_DELIMS:
            d += 1
            i += 1
            continue
        if ch in CLOSE_DELIMS:
            if d == 0:
                break
            d -= 1
            i += 1
            continue
        if d == 0:
            if ch == "∧":
                ands += 1
                i += 1
                continue
            if ch in ("∀", "∃", "→", "↔", "∨", "λ"):
                break
            if any(_is_kw_at(s, i, kw) for kw in ("fun", "if", "match", "let")):
                break
        i += 1
    return ands + 1


def _check_structure(path: str, lexed: LexedFile, decl: Decl) -> list[Finding]:
    """Verify the structure and every declared field carry a `/-- ... -/` doc comment."""
    findings: list[Finding] = []

    if not _has_doc_comment_before(lexed, decl.start_line, min_line=1):
        findings.append(
            Finding(
                path=path,
                line=decl.start_line,
                rule="undoc-structure",
                message=f"structure '{decl.name}' is missing a `/-- ... -/` doc comment",
            )
        )

    slice_lines = lexed.code_lines[decl.start_line - 1 : decl.end_line]
    slice_text = "\n".join(slice_lines)
    m_hdr = STRUCT_START_RE.match(slice_lines[0].strip())
    hdr_offset = _name_end_offset(slice_lines[0], m_hdr) if m_hdr else 0

    where_pos = _find_keyword_top_level(slice_text, "where", hdr_offset)
    assign_pos = _find_assign_top_level(slice_text, hdr_offset)
    if where_pos != -1 and (assign_pos == -1 or where_pos < assign_pos):
        body_pos = where_pos + len("where")
    elif assign_pos != -1:
        body_pos = assign_pos + 2
    else:
        return findings

    where_line = _line_of_offset(slice_text, decl.start_line, body_pos)

    line_end = slice_text.find("\n", body_pos)
    rest_same_line = (slice_text[body_pos:] if line_end == -1 else slice_text[body_pos:line_end]).strip()
    if rest_same_line and not rest_same_line.startswith("deriving") and not CTOR_LINE_RE.match(rest_same_line):
        m_f = FIELD_HEAD_RE.match(rest_same_line) or PAREN_FIELD_RE.match(rest_same_line)
        if m_f and _has_field_colon(rest_same_line):
            findings.append(
                Finding(
                    path=path,
                    line=where_line,
                    rule="undoc-structure",
                    message=f"field '{m_f.group(1)}' of structure '{decl.name}' is missing a `/-- ... -/` doc comment",
                )
            )

    field_indent: int | None = None
    paren_depth = 0
    for lineno in range(where_line + 1, decl.end_line + 1):
        code_raw = lexed.code_lines[lineno - 1]
        stripped = code_raw.strip()
        if not stripped:
            continue
        indent = _indent_of(code_raw)
        if indent <= decl.indent:
            break
        if stripped.startswith("deriving"):
            break

        if paren_depth == 0:
            if field_indent is None:
                if CTOR_LINE_RE.match(stripped):
                    continue
                field_indent = indent

            if indent == field_indent:
                if CTOR_LINE_RE.match(stripped):
                    continue
                field_name = _extract_field_name(lexed, lineno, decl.end_line, field_indent)
                if field_name is not None:
                    if not _has_doc_comment_before(lexed, lineno, min_line=where_line + 1):
                        findings.append(
                            Finding(
                                path=path,
                                line=lineno,
                                rule="undoc-structure",
                                message=(
                                    f"field '{field_name}' of structure '{decl.name}' is missing "
                                    f"a `/-- ... -/` doc comment"
                                ),
                            )
                        )

        paren_depth = _update_delim_depth(paren_depth, stripped)

    return findings


def _has_field_colon(text: str) -> bool:
    """Return True if `text` has a type-ascription `:` (not `:=` or `::`) at depth 0 before `:=`."""
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch in OPEN_DELIMS:
            depth += 1
        elif ch in CLOSE_DELIMS:
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            nxt = text[i + 1] if i + 1 < n else ""
            if nxt == "=":
                return False
            if nxt == ":":
                i += 2
                continue
            return True
        i += 1
    return False


def _extract_field_name(lexed: LexedFile, lineno: int, end_line: int, field_indent: int) -> str | None:
    """If `lineno` begins a structure field declaration, return its name; else None."""
    stripped = lexed.code_lines[lineno - 1].strip()
    if stripped.startswith("@["):
        return None
    m_paren = PAREN_FIELD_RE.match(stripped)
    if m_paren:
        return m_paren.group(1)
    m_head = FIELD_HEAD_RE.match(stripped)
    if not m_head:
        return None
    name = m_head.group(1)
    if name in ("deriving", "where", "private", "protected", "end"):
        return None
    parts = [stripped]
    for nxt in range(lineno + 1, min(end_line + 1, lineno + 6)):
        nxt_raw = lexed.code_lines[nxt - 1]
        nxt_s = nxt_raw.strip()
        if not nxt_s:
            break
        if _indent_of(nxt_raw) <= field_indent:
            break
        parts.append(nxt_s)
    combined = " ".join(parts)
    if _has_field_colon(combined):
        return name
    return None


@dataclass
class SplitTheorem:
    """Parsed parts of a theorem or lemma declaration."""

    binder_kinds: list[str]
    explicit_binders: list[tuple[int, str]]  # (1-based line, inner text of `(...)`)
    stmt_text: str
    stmt_start_line: int
    first_let_or_match_offset: int  # offset in stmt_text of first depth-0 let/match, or -1
    proof_text: str
    proof_start_line: int
    is_by: bool
    body_kind: str  # "by" | "fun-by" | "fun-match-by" | "eq-arms" | "struct-where" | "helper-where" | "term" | "none"
    by_body_offset: int  # offset inside proof_text right after `by` (for "by" and "fun-by")


def _classify_assign_proof(proof_text: str) -> tuple[bool, str, int]:
    """Classify the body following `:=` as a tactic proof or term proof.

    Returns `(is_by, body_kind, by_body_offset)`.
    """
    m_by = BY_START_RE.match(proof_text)
    if m_by:
        return True, "by", m_by.end()

    # Check leading `fun ... => ... => by` or `λ ... => by` or `fun | ... => by`.
    pos = 0
    pn = len(proof_text)
    matched_fun = False
    while True:
        while pos < pn and proof_text[pos].isspace():
            pos += 1
        if pos < pn and (proof_text[pos] == "λ" or _is_kw_at(proof_text, pos, "fun")):
            pos += 1 if proof_text[pos] == "λ" else 3
            k = pos
            while k < pn and proof_text[k].isspace():
                k += 1
            if k < pn and proof_text[k] == "|" and (k + 1 >= pn or proof_text[k + 1] != "|"):
                if ARROW_BY_RE.search(proof_text[k:]):
                    return True, "fun-match-by", k
                return False, "term", 0
            d = 0
            found_arrow = -1
            while pos < pn:
                c = proof_text[pos]
                if c in OPEN_DELIMS:
                    d += 1
                elif c in CLOSE_DELIMS:
                    d = max(0, d - 1)
                elif d == 0 and c == "=" and pos + 1 < pn and proof_text[pos + 1] == ">":
                    found_arrow = pos
                    break
                pos += 1
            if found_arrow == -1:
                break
            matched_fun = True
            pos = found_arrow + 2
            continue
        break

    if matched_fun:
        m_fby = BY_START_RE.match(proof_text[pos:])
        if m_fby:
            return True, "fun-by", pos + m_fby.end()

    # Check local-helper `where` clause containing a tactic `by` proof.
    wp = _find_keyword_top_level(proof_text, "where", 0)
    if wp != -1 and _extract_where_by_blocks(proof_text[wp + 5 :], 0):
        return True, "helper-where", 0

    return False, "term", 0


def _split_theorem(lexed: LexedFile, decl: Decl) -> SplitTheorem:
    """Split a theorem/lemma into binders, statement, proof, and body classification."""
    slice_lines = lexed.code_lines[decl.start_line - 1 : decl.end_line]
    slice_text = "\n".join(slice_lines)

    m = THM_START_RE.match(slice_lines[0].strip())
    if not m:
        return SplitTheorem([], [], "", decl.start_line, -1, "", decl.start_line, False, "none", 0)
    i = _name_end_offset(slice_lines[0], m)
    n = len(slice_text)

    # Skip optional universe parameters `.{u, v}`.
    if i < n - 1 and slice_text[i] == "." and slice_text[i + 1] == "{":
        i += 2
        udepth = 1
        while i < n and udepth > 0:
            if slice_text[i] == "{":
                udepth += 1
            elif slice_text[i] == "}":
                udepth -= 1
            i += 1

    # Collect binder groups up to top-level `:` (or `:=`).
    binder_kinds: list[str] = []
    explicit_binders: list[tuple[int, str]] = []
    stmt_start = -1
    assign_before_colon = -1
    while i < n:
        ch = slice_text[i]
        if ch.isspace():
            i += 1
            continue
        if ch in ("(", "{", "[", "⦃"):
            start_b = i
            binder_kinds.append(ch)
            depth = 1
            i += 1
            while i < n and depth > 0:
                if slice_text[i] in OPEN_DELIMS:
                    depth += 1
                elif slice_text[i] in CLOSE_DELIMS:
                    depth -= 1
                i += 1
            if ch == "(":
                explicit_binders.append(
                    (_line_of_offset(slice_text, decl.start_line, start_b), slice_text[start_b + 1 : i - 1])
                )
            continue
        if ch == ":":
            if i + 1 < n and slice_text[i + 1] == "=":
                assign_before_colon = i
                break
            if i + 1 < n and slice_text[i + 1] == ":":
                i += 2
                continue
            stmt_start = i + 1
            break
        j = i
        while j < n and not slice_text[j].isspace() and slice_text[j] not in "({[⦃:":
            j += 1
        i = j

    if assign_before_colon != -1:
        proof_pos = assign_before_colon + 2
        proof_text = slice_text[proof_pos:]
        proof_line = _line_of_offset(slice_text, decl.start_line, proof_pos)
        is_by, bkind, by_off = _classify_assign_proof(proof_text)
        return SplitTheorem(
            binder_kinds, explicit_binders, "", decl.start_line, -1, proof_text, proof_line, is_by, bkind, by_off
        )

    if stmt_start == -1:
        return SplitTheorem(
            binder_kinds, explicit_binders, "", decl.start_line, -1, "", decl.start_line, False, "none", 0
        )

    stmt_start_line = _line_of_offset(slice_text, decl.start_line, stmt_start)

    # Scan statement from `stmt_start` until top-level `:=`, `where`, or equation-compiler `|`.
    # Track depth-0 `let`/`have` and `match` so they do not prematurely terminate the statement.
    depth = 0
    i = stmt_start
    body_split = -1
    split_kind = "none"
    at_line_start = False
    let_pending = 0
    saw_match = False
    first_let_or_match = -1

    while i < n:
        ch = slice_text[i]
        if ch == "\n":
            at_line_start = True
            i += 1
            continue
        if ch in (" ", "\t"):
            i += 1
            continue
        if depth == 0 and at_line_start and ch == "|" and (i + 1 >= n or slice_text[i + 1] != "|"):
            if not saw_match and let_pending == 0:
                body_split = i
                split_kind = "eq-arms"
                break
        at_line_start = False
        if ch in OPEN_DELIMS:
            depth += 1
            i += 1
            continue
        if ch in CLOSE_DELIMS:
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if any(_is_kw_at(slice_text, i, kw) for kw in ("let", "letI", "have", "haveI")):
                if first_let_or_match == -1:
                    first_let_or_match = i - stmt_start
                let_pending += 1
                i += 3
                continue
            if _is_kw_at(slice_text, i, "match"):
                if first_let_or_match == -1:
                    first_let_or_match = i - stmt_start
                saw_match = True
                i += 5
                continue
            if _is_kw_at(slice_text, i, "where") and let_pending == 0:
                body_split = i
                split_kind = "struct-where"
                break
            if ch == ":" and i + 1 < n and slice_text[i + 1] == "=":
                if let_pending > 0:
                    let_pending -= 1
                    i += 2
                    continue
                body_split = i
                split_kind = "assign"
                break
        i += 1

    if body_split == -1:
        return SplitTheorem(
            binder_kinds,
            explicit_binders,
            slice_text[stmt_start:],
            stmt_start_line,
            first_let_or_match,
            "",
            decl.end_line,
            False,
            "none",
            0,
        )

    stmt_text = slice_text[stmt_start:body_split]
    if split_kind == "eq-arms":
        proof_text = slice_text[body_split:]
        proof_line = _line_of_offset(slice_text, decl.start_line, body_split)
        is_by = bool(ARROW_BY_RE.search(proof_text))
        return SplitTheorem(
            binder_kinds,
            explicit_binders,
            stmt_text,
            stmt_start_line,
            first_let_or_match,
            proof_text,
            proof_line,
            is_by,
            "eq-arms",
            0,
        )

    if split_kind == "struct-where":
        proof_pos = body_split + len("where")
        proof_text = slice_text[proof_pos:]
        proof_line = _line_of_offset(slice_text, decl.start_line, proof_pos)
        is_by = bool(_extract_where_by_blocks(proof_text, proof_line)) or bool(ARROW_BY_RE.search(proof_text))
        return SplitTheorem(
            binder_kinds,
            explicit_binders,
            stmt_text,
            stmt_start_line,
            first_let_or_match,
            proof_text,
            proof_line,
            is_by,
            "struct-where",
            0,
        )

    proof_pos = body_split + 2
    proof_text = slice_text[proof_pos:]
    proof_line = _line_of_offset(slice_text, decl.start_line, proof_pos)
    is_by, bkind, by_off = _classify_assign_proof(proof_text)
    return SplitTheorem(
        binder_kinds,
        explicit_binders,
        stmt_text,
        stmt_start_line,
        first_let_or_match,
        proof_text,
        proof_line,
        is_by,
        bkind,
        by_off,
    )


def _extract_where_by_blocks(where_body: str, base_line: int) -> list[tuple[int, str, int]]:
    """Extract individual tactic `by` field/helper blocks inside a `where` body.

    Classifies each field/helper chunk's own top-level `:=` body via `_classify_assign_proof`
    (or equation-compiler `| ... => by` arms) so `do`-block fields containing inline `:= by`
    sub-proofs are never misclassified as tactic blocks.
    Returns `(start_line, block_text, code_line_count)` per tactic block.
    """
    lines = where_body.splitlines()
    blocks: list[tuple[int, str, int]] = []

    field_indent: int | None = None
    for ln in lines:
        if ln.strip():
            field_indent = _indent_of(ln)
            break
    if field_indent is None:
        return blocks

    chunks: list[tuple[int, list[str]]] = []
    cur_start = 0
    cur_lines: list[str] = []
    for idx, ln in enumerate(lines):
        if ln.strip() and _indent_of(ln) <= field_indent and cur_lines:
            chunks.append((cur_start, cur_lines))
            cur_start = idx
            cur_lines = [ln]
        else:
            if not cur_lines:
                cur_start = idx
            cur_lines.append(ln)
    if cur_lines:
        chunks.append((cur_start, cur_lines))

    for start_idx, chunk_lines in chunks:
        chunk_text = "\n".join(chunk_lines)
        assign_pos = _find_assign_top_level(chunk_text, 0)
        if assign_pos != -1:
            rhs = chunk_text[assign_pos + 2 :]
            is_by, bkind, by_off = _classify_assign_proof(rhs)
            if not is_by or bkind == "helper-where":
                continue
            body_start = assign_pos + 2 + by_off
            after_by = chunk_text[body_start:]
            by_line = base_line + start_idx + chunk_text.count("\n", 0, body_start)
            code_lines = sum(1 for l in after_by.splitlines() if l.strip())
            blocks.append((by_line, after_by, code_lines))
        else:
            # Equation-compiler `where` helper without top-level `:=`, e.g. `| 0 => by ...`.
            m_arm = re.search(r"(?m)^\s*\|(?!\|)", chunk_text)
            if m_arm and ARROW_BY_RE.search(chunk_text[m_arm.start() :]):
                after_arm = chunk_text[m_arm.start() :]
                arm_line = base_line + start_idx + chunk_text.count("\n", 0, m_arm.start())
                code_lines = sum(1 for l in after_arm.splitlines() if l.strip())
                blocks.append((arm_line, after_arm, code_lines))

    return blocks


def _count_exists_conjuncts(stmt_text: str, stmt_start_line: int) -> list[tuple[int, int, int]]:
    """Return `(line, conjunct_count, offset)` for every anonymous existential with >= 3 conjuncts."""
    hits: list[tuple[int, int, int]] = []
    n = len(stmt_text)
    i = 0
    while i < n:
        if stmt_text[i] != "∃":
            i += 1
            continue
        ex_line = _line_of_offset(stmt_text, stmt_start_line, i)
        j = i + 1
        bdepth = 0
        comma = -1
        while j < n:
            c = stmt_text[j]
            if c in OPEN_DELIMS:
                bdepth += 1
            elif c in CLOSE_DELIMS:
                if bdepth == 0:
                    break
                bdepth -= 1
            elif bdepth == 0 and c == ",":
                comma = j
                break
            j += 1

        if comma == -1:
            i += 1
            continue

        body_start = comma + 1
        while body_start < n and stmt_text[body_start].isspace():
            body_start += 1

        k = body_start
        sdepth = 0
        while k < n:
            c = stmt_text[k]
            if c in OPEN_DELIMS:
                sdepth += 1
            elif c in CLOSE_DELIMS:
                if sdepth == 0:
                    break
                sdepth -= 1
            k += 1
        body = stmt_text[body_start:k].strip()
        conjuncts = _count_top_level_conjuncts(body)
        if conjuncts >= MIN_EXISTS_CONJUNCTS:
            hits.append((ex_line, conjuncts, i))
        i = comma + 1

    return hits


def _count_angle_fields(inner: str) -> int:
    """Count positional fields in `⟨...⟩`, recursing into nested `⟨...⟩` patterns."""
    parts: list[str] = []
    depth = 0
    cur: list[str] = []
    for ch in inner:
        if ch in OPEN_DELIMS:
            depth += 1
            cur.append(ch)
        elif ch in CLOSE_DELIMS:
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == "," and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    if cur or parts:
        parts.append("".join(cur))

    total = 0
    for part in parts:
        s = part.strip()
        if not s:
            continue
        if s.startswith("⟨") and s.endswith("⟩"):
            d = 0
            wraps = True
            for idx_s, cs in enumerate(s):
                if cs == "⟨":
                    d += 1
                elif cs == "⟩":
                    d -= 1
                if d == 0 and idx_s < len(s) - 1:
                    wraps = False
                    break
            if wraps:
                total += _count_angle_fields(s[1:-1])
                continue
        total += 1
    return total


def _find_wide_angle_matches(
    proof_text: str, proof_start_line: int, pattern: re.Pattern[str]
) -> list[tuple[int, int]]:
    """Return `(line, field_count)` for every match of `pattern` ending in `⟨` with >= 4 fields."""
    hits: list[tuple[int, int]] = []
    n = len(proof_text)
    for m in pattern.finditer(proof_text):
        open_pos = m.end() - 1
        depth = 1
        i = open_pos + 1
        while i < n and depth > 0:
            ch = proof_text[i]
            if ch == "⟨":
                depth += 1
            elif ch == "⟩":
                depth -= 1
            i += 1
        if depth == 0:
            inner = proof_text[open_pos + 1 : i - 1]
            count = _count_angle_fields(inner)
            if count >= MIN_OBTAIN_FIELDS:
                line = _line_of_offset(proof_text, proof_start_line, m.start())
                hits.append((line, count))
    return hits


def _find_angle_wildcard_runs(proof_text: str, proof_start_line: int) -> list[tuple[int, int]]:
    """Return `(line, run_len)` for every `⟨..., _, _, _, _, ...⟩` with >= 4 consecutive `_` fields."""
    hits: list[tuple[int, int]] = []
    n = len(proof_text)
    i = 0
    while i < n:
        if proof_text[i] != "⟨":
            i += 1
            continue
        start = i
        depth = 1
        j = i + 1
        while j < n and depth > 0:
            if proof_text[j] == "⟨":
                depth += 1
            elif proof_text[j] == "⟩":
                depth -= 1
            j += 1
        if depth != 0:
            i += 1
            continue
        inner = proof_text[start + 1 : j - 1]
        # Split top-level comma-separated fields of this `⟨...⟩`.
        parts: list[str] = []
        d = 0
        cur: list[str] = []
        for ch in inner:
            if ch in OPEN_DELIMS:
                d += 1
                cur.append(ch)
            elif ch in CLOSE_DELIMS:
                d = max(0, d - 1)
                cur.append(ch)
            elif ch == "," and d == 0:
                parts.append("".join(cur).strip())
                cur = []
            else:
                cur.append(ch)
        if cur or parts:
            parts.append("".join(cur).strip())
        run = 0
        max_run = 0
        for p in parts:
            if p == "_":
                run += 1
                if run > max_run:
                    max_run = run
            else:
                run = 0
        if max_run >= MIN_WILDCARD_RUN:
            hits.append((_line_of_offset(proof_text, proof_start_line, start), max_run))
        i += 1
    return hits


_ARROW_STOP_KWS = ("fun", "let", "letI", "have", "haveI", "match", "if")


def _find_top_level_arrow(s: str) -> int:
    """Find the first top-level `→` in `s`, stopping before `↔`, `∃`, `∀`, `λ`, or `fun`/`let`/`match`/`if`."""
    if not s or s[0] in ("∃", "λ") or any(_is_kw_at(s, 0, kw) for kw in _ARROW_STOP_KWS):
        return -1
    d = 0
    for idx, c in enumerate(s):
        if c in OPEN_DELIMS:
            d += 1
        elif c in CLOSE_DELIMS:
            d = max(0, d - 1)
        elif d == 0:
            if c == "→":
                return idx
            if c in ("↔", "∃", "∀", "λ") or any(_is_kw_at(s, idx, kw) for kw in _ARROW_STOP_KWS):
                return -1
    return -1


def _find_pure_conj_conclusion(stmt_text: str, stmt_start_line: int) -> tuple[int, int] | None:
    """If the final conclusion of `stmt_text` (after stripping leading `∀`/`→`) is a bare
    conjunction of >= 3 top-level conjuncts (not `∃`, not `↔`), return `(line, count)`.
    """
    s = stmt_text
    base_off = 0
    while True:
        stripped = s.lstrip()
        base_off += len(s) - len(stripped)
        s = stripped.rstrip()
        # Strip outer matching parens
        while s.startswith("(") and s.endswith(")"):
            d = 0
            wraps = True
            for idx, c in enumerate(s):
                if c in OPEN_DELIMS:
                    d += 1
                elif c in CLOSE_DELIMS:
                    d -= 1
                if d == 0 and idx < len(s) - 1:
                    wraps = False
                    break
            if wraps:
                inner_raw = s[1:-1]
                lead = len(inner_raw) - len(inner_raw.lstrip())
                base_off += 1 + lead
                s = inner_raw.strip()
            else:
                break
        if s.startswith("∀"):
            d = 0
            comma = -1
            for idx in range(1, len(s)):
                c = s[idx]
                if c in OPEN_DELIMS:
                    d += 1
                elif c in CLOSE_DELIMS:
                    d = max(0, d - 1)
                elif d == 0 and c == ",":
                    comma = idx
                    break
            if comma != -1:
                base_off += comma + 1
                s = s[comma + 1 :]
                continue
        arrow = _find_top_level_arrow(s)
        if arrow != -1:
            base_off += arrow + 1
            s = s[arrow + 1 :]
            continue
        break

    if not s or s.startswith("∃"):
        return None
    # Skip top-level `↔`
    d = 0
    for c in s:
        if c in OPEN_DELIMS:
            d += 1
        elif c in CLOSE_DELIMS:
            d = max(0, d - 1)
        elif d == 0 and c == "↔":
            return None
    cnt = _count_top_level_conjuncts(s)
    if cnt >= MIN_PURE_CONJ_CONJUNCTS:
        return (_line_of_offset(stmt_text, stmt_start_line, base_off), cnt)
    return None


def _count_post_colon_binders(stmt_text: str) -> tuple[int, int]:
    """Count leading post-colon `∀` binder groups and top-level `→` premises.

    Returns `(post_total, post_explicit)`. Properly ignores parenthesized expressions after `∈`
    or `:` inside bare binders such as `∀ x ∈ (xs.map f), ...`, and stops before `↔`, `∃`,
    `let`, `match`, `if`, or `fun`/`λ`.
    """
    s = stmt_text.strip()
    tot = 0
    exp = 0
    while True:
        if s.startswith("∀"):
            d = 0
            comma = -1
            for idx in range(1, len(s)):
                c = s[idx]
                if c in OPEN_DELIMS:
                    d += 1
                elif c in CLOSE_DELIMS:
                    d = max(0, d - 1)
                elif d == 0 and c == ",":
                    comma = idx
                    break
            if comma != -1:
                bp = s[1:comma]
                j = 0
                bn = len(bp)
                found_bracketed = False
                while j < bn:
                    c = bp[j]
                    if c.isspace():
                        j += 1
                        continue
                    if c in ("(", "{", "[", "⦃"):
                        found_bracketed = True
                        tot += 1
                        if c == "(":
                            exp += 1
                        dd = 1
                        j += 1
                        while j < bn and dd > 0:
                            if bp[j] in OPEN_DELIMS:
                                dd += 1
                            elif bp[j] in CLOSE_DELIMS:
                                dd -= 1
                            j += 1
                        continue
                    if c in (":", "∈", "<", "≤", ">", "≥", "="):
                        if not found_bracketed:
                            tot += 1
                            exp += 1
                        found_bracketed = True
                        break
                    j += 1
                if not found_bracketed:
                    tot += 1
                    exp += 1
                s = s[comma + 1 :].strip()
                continue
        arrow = _find_top_level_arrow(s)
        if arrow != -1:
            tot += 1
            exp += 1
            s = s[arrow + 1 :].strip()
            continue
        break
    return tot, exp


def _collect_escapes_for_decl(
    lexed: LexedFile,
    decl: Decl,
    header_end_line: int,
    allowed_rules: set[str] | None = None,
) -> tuple[list[tuple[int, str, str]], list[tuple[int, str, str]]]:
    """Return `(valid_escapes, invalid_escapes)` attached to `decl`.

    Each item is `(line, rule, reason)`.
    """
    permitted = ALLOWED_ESCAPES if allowed_rules is None else allowed_rules
    valid: list[tuple[int, str, str]] = []
    invalid: list[tuple[int, str, str]] = []
    for ln, rule, reason in lexed.escapes:
        if decl.preamble_start_line <= ln <= decl.end_line:
            if ln <= header_end_line and rule in permitted and reason:
                valid.append((ln, rule, reason))
            else:
                invalid.append((ln, rule, reason))
    return valid, invalid


def _emit_invalid_escape_findings(
    path: str,
    invalid_escapes: list[tuple[int, str, str]],
    allowed_rules: set[str],
    decl_desc: str = "",
) -> list[Finding]:
    findings: list[Finding] = []
    allowed_str = " and ".join(f"'{r}'" for r in sorted(allowed_rules))
    for esc_line, esc_rule, esc_reason in invalid_escapes:
        if esc_rule not in allowed_rules:
            suffix = f" on {decl_desc}" if decl_desc else ""
            findings.append(
                Finding(
                    path=path,
                    line=esc_line,
                    rule="invalid-escape",
                    message=(
                        f"escape hatch for '{esc_rule}' is not permitted{suffix} "
                        f"(only {allowed_str} may be waived)"
                    ),
                )
            )
        elif not esc_reason:
            findings.append(
                Finding(
                    path=path,
                    line=esc_line,
                    rule="invalid-escape",
                    message=f"escape hatch for '{esc_rule}' requires a non-empty reason in parentheses",
                )
            )
        else:
            findings.append(
                Finding(
                    path=path,
                    line=esc_line,
                    rule="invalid-escape",
                    message=f"escape hatch for '{esc_rule}' must appear on or above the declaration header",
                )
            )
    return findings


def _emit_stale_escape_findings(
    path: str,
    decl: Decl,
    valid_escapes: list[tuple[int, str, str]],
    fired_waivable: set[str],
) -> list[Finding]:
    """Emit `[stale-escape]` for valid escapes that did not suppress any violation or duplicate another."""
    findings: list[Finding] = []
    seen: set[str] = set()
    for esc_line, esc_rule, _ in valid_escapes:
        if esc_rule in seen:
            findings.append(
                Finding(
                    path=path,
                    line=esc_line,
                    rule="stale-escape",
                    message=(
                        f"duplicate escape hatch for '{esc_rule}' on {decl.kind} '{decl.name}' "
                        f"(remove redundant `-- readability-allow`)"
                    ),
                )
            )
        elif esc_rule not in fired_waivable:
            findings.append(
                Finding(
                    path=path,
                    line=esc_line,
                    rule="stale-escape",
                    message=(
                        f"stale escape hatch for '{esc_rule}' on {decl.kind} '{decl.name}' "
                        f"(rule '{esc_rule}' would not fire here; remove `-- readability-allow`)"
                    ),
                )
            )
        seen.add(esc_rule)
    return findings


def _check_proof_body_common(
    path: str,
    decl_kind: str,
    decl_name: str,
    proof_text: str,
    proof_start_line: int,
    diff_lines: set[int] | None,
    always_check_rcases: bool = False,
) -> list[Finding]:
    """Run semicolon, destructure, wildcards, transport, and diff-only proof-body checks."""
    findings: list[Finding] = []
    if not proof_text:
        return findings

    # Semicolon-packed tactic lines (`; ` followed by another tactic).
    for offset_idx, line_str in enumerate(proof_text.splitlines()):
        if SEMICOLON_PACKED_RE.search(line_str):
            findings.append(
                Finding(
                    path=path,
                    line=proof_start_line + offset_idx,
                    rule="semicolon",
                    message=f"semicolon-packed tactic line in {decl_kind} '{decl_name}' (put one tactic per line)",
                )
            )

    # Positional destructuring: `obtain ⟨...⟩` with >= 4 fields (always-on).
    for ob_line, count in _find_wide_angle_matches(proof_text, proof_start_line, OBTAIN_ANGLE_RE):
        findings.append(
            Finding(
                path=path,
                line=ob_line,
                rule="destructure",
                message=(
                    f"`obtain ⟨...⟩` destructures {count} fields in {decl_kind} '{decl_name}' "
                    f"(limit <= 3; keep bundle whole and read fields by name)"
                ),
            )
        )

    # `rcases ... with ⟨...⟩` with >= 4 fields (always-on for `mp prove`, diff-only for theorems).
    if always_check_rcases or diff_lines is not None:
        for rc_line, count in _find_wide_angle_matches(proof_text, proof_start_line, RCASES_ANGLE_RE):
            if always_check_rcases or (diff_lines is not None and rc_line in diff_lines):
                findings.append(
                    Finding(
                        path=path,
                        line=rc_line,
                        rule="destructure",
                        message=(
                            f"`rcases ... with ⟨...⟩` destructures {count} fields in {decl_kind} '{decl_name}' "
                            f"(limit <= 3; keep bundle whole and read fields by name)"
                        ),
                    )
                )

    # Diff-only destructure extensions: `rintro ⟨...⟩` and `have`/`let`/`fun` `⟨...⟩`.
    if diff_lines is not None:
        for ri_line, count in _find_wide_angle_matches(proof_text, proof_start_line, RINTRO_ANGLE_RE):
            if ri_line in diff_lines:
                findings.append(
                    Finding(
                        path=path,
                        line=ri_line,
                        rule="destructure",
                        message=(
                            f"`rintro ⟨...⟩` destructures {count} fields in {decl_kind} '{decl_name}' "
                            f"(limit <= 3; keep bundle whole and read fields by name)"
                        ),
                    )
                )
        for bd_line, count in _find_wide_angle_matches(proof_text, proof_start_line, BIND_ANGLE_RE):
            if bd_line in diff_lines:
                findings.append(
                    Finding(
                        path=path,
                        line=bd_line,
                        rule="destructure",
                        message=(
                            f"positional `⟨...⟩` binding destructures {count} fields in {decl_kind} '{decl_name}' "
                            f"(limit <= 3; keep bundle whole and read fields by name)"
                        ),
                    )
                )

    # Wildcard argument runs: 4 or more consecutive `_` arguments (always-on).
    for wm in WILDCARD_RUN_RE.finditer(proof_text):
        wc_count = len(wm.group(0).split())
        wc_line = _line_of_offset(proof_text, proof_start_line, wm.start())
        findings.append(
            Finding(
                path=path,
                line=wc_line,
                rule="wildcards",
                message=(
                    f"run of {wc_count} consecutive `_` arguments in {decl_kind} '{decl_name}' "
                    f"(limit <= 3; make index arguments implicit or use a combinator)"
                ),
            )
        )

    # Diff-only wildcard extension: `⟨..., _, _, _, _, ...⟩`.
    if diff_lines is not None:
        for aw_line, aw_count in _find_angle_wildcard_runs(proof_text, proof_start_line):
            if aw_line in diff_lines:
                findings.append(
                    Finding(
                        path=path,
                        line=aw_line,
                        rule="wildcards",
                        message=(
                            f"angle pattern/constructor has {aw_count} consecutive `_` wildcards in "
                            f"{decl_kind} '{decl_name}' (limit <= 3; use named fields or a helper)"
                        ),
                    )
                )

    # Raw transport casts (`▸`) in proof bodies (always-on).
    for offset_idx, line_str in enumerate(proof_text.splitlines()):
        if "▸" in line_str:
            findings.append(
                Finding(
                    path=path,
                    line=proof_start_line + offset_idx,
                    rule="transport",
                    message=(
                        f"raw `▸` transport cast in {decl_kind} '{decl_name}' "
                        f"(use explicit `rw` or a typed helper lemma)"
                    ),
                )
            )

    # Diff-only depth >= 3 `.1`/`.2` projection chains (e.g. `.2.2.1`, `.2.2.2`).
    if diff_lines is not None:
        for pm in PROJ_CHAIN_RE.finditer(proof_text):
            p_line = _line_of_offset(proof_text, proof_start_line, pm.start())
            if p_line in diff_lines:
                findings.append(
                    Finding(
                        path=path,
                        line=p_line,
                        rule="proj-chain",
                        message=(
                            f"deep tuple projection chain `{pm.group(0)}` in {decl_kind} '{decl_name}' "
                            f"(use a named structure and read fields by name)"
                        ),
                    )
                )

    return findings


def _check_theorem(
    path: str,
    lexed: LexedFile,
    decl: Decl,
    diff_lines: set[int] | None = None,
) -> list[Finding]:
    """Run all theorem/lemma readability checks on `decl`."""
    findings: list[Finding] = []
    sp = _split_theorem(lexed, decl)

    header_end_line = max(decl.start_line, sp.proof_start_line)
    valid_escapes, invalid_escapes = _collect_escapes_for_decl(lexed, decl, header_end_line, ALLOWED_ESCAPES)
    allowed_escapes = {r for _, r, _ in valid_escapes}
    findings.extend(_emit_invalid_escape_findings(path, invalid_escapes, ALLOWED_ESCAPES))

    fired_waivable: set[str] = set()

    # 1. Binder groups: <= 6 total and <= 4 explicit `(...)`.
    total_binders = len(sp.binder_kinds)
    explicit_binders = sum(1 for k in sp.binder_kinds if k == "(")
    if total_binders > MAX_TOTAL_BINDERS or explicit_binders > MAX_EXPLICIT_BINDERS:
        fired_waivable.add("binders")
        if "binders" not in allowed_escapes:
            findings.append(
                Finding(
                    path=path,
                    line=decl.start_line,
                    rule="binders",
                    message=(
                        f"{decl.kind} '{decl.name}' has {total_binders} binder groups "
                        f"({explicit_binders} explicit); limit is <= {MAX_TOTAL_BINDERS} total and "
                        f"<= {MAX_EXPLICIT_BINDERS} explicit (bundle parameters or add "
                        f"'-- readability-allow: binders (<reason>)')"
                    ),
                )
            )
    elif sp.stmt_text:
        # Diff-only post-colon `∀`/`→` binder-count overflow when >= 3 post-colon binders/premises
        # push total > 6 or explicit > 4 (avoids flagging idiomatic `∀ steps, P steps` on 4-arg theorems).
        # Also evaluate when `"binders"` is waived so `--enforced` / untouched runs never emit `[stale-escape]`.
        header_touched = diff_lines is not None and any(decl.start_line <= ln <= header_end_line for ln in diff_lines)
        if header_touched or "binders" in allowed_escapes:
            post_tot, post_exp = _count_post_colon_binders(sp.stmt_text)
            comb_tot = total_binders + post_tot
            comb_exp = explicit_binders + post_exp
            if post_tot >= 3 and (comb_tot > MAX_TOTAL_BINDERS or comb_exp > MAX_EXPLICIT_BINDERS):
                fired_waivable.add("binders")
                if header_touched and "binders" not in allowed_escapes:
                    findings.append(
                        Finding(
                            path=path,
                            line=decl.start_line,
                            rule="binders",
                            message=(
                                f"{decl.kind} '{decl.name}' has {comb_tot} total binder/premise groups "
                                f"including {post_tot} post-colon `∀`/`→` binders ({comb_exp} explicit); "
                                f"limit is <= {MAX_TOTAL_BINDERS} total and <= {MAX_EXPLICIT_BINDERS} explicit "
                                f"(bundle parameters or add '-- readability-allow: binders (<reason>)')"
                            ),
                        )
                    )

    # 1b. Diff-only anonymous hypothesis pack `(h : A ∧ B ∧ C ∧ D)` (>= 4 top-level conjuncts).
    if diff_lines is not None:
        for b_line, b_inner in sp.explicit_binders:
            if b_line not in diff_lines:
                continue
            gd = 0
            cpos = -1
            for gi, gc in enumerate(b_inner):
                if gc in OPEN_DELIMS:
                    gd += 1
                elif gc in CLOSE_DELIMS:
                    gd = max(0, gd - 1)
                elif gd == 0 and gc == ":" and (gi + 1 >= len(b_inner) or b_inner[gi + 1] not in ("=", ":")):
                    cpos = gi
                    break
            if cpos != -1:
                h_conj = _count_top_level_conjuncts(b_inner[cpos + 1 :])
                if h_conj >= MIN_ANON_HYP_CONJUNCTS:
                    findings.append(
                        Finding(
                            path=path,
                            line=b_line,
                            rule="anon-hyp-pack",
                            message=(
                                f"anonymous conjunction hypothesis with {h_conj} conjuncts in "
                                f"{decl.kind} '{decl.name}' (limit <= 3; introduce a named Prop structure)"
                            ),
                        )
                    )

    # 2. Proof body length: <= 60 non-blank code lines.
    if sp.is_by and sp.proof_text:
        if sp.body_kind == "struct-where":
            # Always-on: check every individual `by` field block inside `where`.
            per_field_exceeded = False
            for fb_line, _, fb_lines in _extract_where_by_blocks(sp.proof_text, sp.proof_start_line):
                if fb_lines > MAX_PROOF_LINES:
                    per_field_exceeded = True
                    fired_waivable.add("length")
                    if "length" not in allowed_escapes:
                        findings.append(
                            Finding(
                                path=path,
                                line=fb_line,
                                rule="length",
                                message=(
                                    f"tactic field in {decl.kind} '{decl.name}' `where` body is "
                                    f"{fb_lines} code lines; limit is <= {MAX_PROOF_LINES} "
                                    f"(factor helper lemmas or add '-- readability-allow: length (<reason>)')"
                                ),
                            )
                        )
            # Diff-only: check total `where` body length when declaration is touched in diff
            # (or waived, so `--enforced` / untouched runs never emit `[stale-escape]`).
            decl_touched = diff_lines is not None and any(decl.start_line <= ln <= decl.end_line for ln in diff_lines)
            if not per_field_exceeded and (decl_touched or "length" in allowed_escapes):
                total_where_lines = sum(1 for ln in sp.proof_text.splitlines() if ln.strip())
                if total_where_lines > MAX_PROOF_LINES:
                    fired_waivable.add("length")
                    if decl_touched and "length" not in allowed_escapes:
                        findings.append(
                            Finding(
                                path=path,
                                line=decl.start_line,
                                rule="length",
                                message=(
                                    f"{decl.kind} '{decl.name}' `where` proof body is {total_where_lines} "
                                    f"code lines; limit is <= {MAX_PROOF_LINES} "
                                    f"(factor helper lemmas or add '-- readability-allow: length (<reason>)')"
                                ),
                            )
                        )
        else:
            body_for_len = sp.proof_text[sp.by_body_offset :] if sp.by_body_offset else sp.proof_text
            code_body_lines = sum(1 for ln in body_for_len.splitlines() if ln.strip())
            if code_body_lines > MAX_PROOF_LINES:
                fired_waivable.add("length")
                if "length" not in allowed_escapes:
                    findings.append(
                        Finding(
                            path=path,
                            line=decl.start_line,
                            rule="length",
                            message=(
                                f"{decl.kind} '{decl.name}' proof body is {code_body_lines} code lines; "
                                f"limit is <= {MAX_PROOF_LINES} (factor helper lemmas or add "
                                f"'-- readability-allow: length (<reason>)')"
                            ),
                        )
                    )

    # Check stale / duplicate escapes now that we know which waivable rules actually fired.
    findings.extend(_emit_stale_escape_findings(path, decl, valid_escapes, fired_waivable))

    # 3. Anonymous multi-conjunct existentials (3+ conjuncts) in theorem/lemma statements.
    if sp.stmt_text:
        for ex_line, conjuncts, ex_off in _count_exists_conjuncts(sp.stmt_text, sp.stmt_start_line):
            after_let_match = sp.first_let_or_match_offset != -1 and ex_off > sp.first_let_or_match_offset
            if not after_let_match or (diff_lines is not None and ex_line in diff_lines):
                findings.append(
                    Finding(
                        path=path,
                        line=ex_line,
                        rule="multi-exists",
                        message=(
                            f"{decl.kind} '{decl.name}' has an anonymous existential with {conjuncts} "
                            f"conjuncts (limit <= 2; introduce a named outcome structure)"
                        ),
                    )
                )

        # 3b. Diff-only pure-conjunction 3+-conjunct conclusions.
        if diff_lines is not None:
            pure_hit = _find_pure_conj_conclusion(sp.stmt_text, sp.stmt_start_line)
            if pure_hit is not None:
                c_line, c_cnt = pure_hit
                if c_line in diff_lines:
                    findings.append(
                        Finding(
                            path=path,
                            line=c_line,
                            rule="pure-conj-conclusion",
                            message=(
                                f"{decl.kind} '{decl.name}' concludes a bare {c_cnt}-conjunct "
                                f"conjunction (limit <= 2; introduce a named outcome structure)"
                            ),
                        )
                    )

    if not sp.proof_text:
        return findings

    findings.extend(
        _check_proof_body_common(
            path=path,
            decl_kind=decl.kind,
            decl_name=decl.name,
            proof_text=sp.proof_text,
            proof_start_line=sp.proof_start_line,
            diff_lines=diff_lines,
            always_check_rcases=False,
        )
    )
    return findings


def _check_def(
    path: str,
    lexed: LexedFile,
    decl: Decl,
    diff_lines: set[int] | None = None,
) -> tuple[list[Finding], bool]:
    """Check tactic proof bodies inside `def` (`:= by`, `:= fun ... => by`, and `def ... where` with `by`).

    Returns `(findings, is_tactic_def)`. Plain non-proof `def`s return `([], False)` so any
    `-- readability-allow:` comment above them is reported as `[orphan-escape]`.
    """
    slice_lines = lexed.code_lines[decl.start_line - 1 : decl.end_line]
    slice_text = "\n".join(slice_lines)
    m = DEF_START_RE.match(slice_lines[0].strip())
    if not m:
        return [], False
    after_name = _name_end_offset(slice_lines[0], m)

    where_pos = _find_keyword_top_level(slice_text, "where", after_name)
    assign_pos = _find_assign_top_level(slice_text, after_name)

    findings: list[Finding] = []
    fired_waivable: set[str] = set()

    # Case 1: `def ... where` structure-instance with tactic `by` fields.
    if where_pos != -1 and (assign_pos == -1 or where_pos < assign_pos):
        body_pos = where_pos + len("where")
        body_text = slice_text[body_pos:]
        body_line = _line_of_offset(slice_text, decl.start_line, body_pos)
        by_blocks = _extract_where_by_blocks(body_text, body_line)
        if not by_blocks:
            return [], False

        valid_escapes, invalid_escapes = _collect_escapes_for_decl(
            lexed, decl, max(decl.start_line, body_line), {"length"}
        )
        allowed_escapes = {r for _, r, _ in valid_escapes}
        findings.extend(_emit_invalid_escape_findings(path, invalid_escapes, {"length"}, f"def '{decl.name}'"))

        per_field_exceeded = False
        for fb_line, fb_text, fb_lines in by_blocks:
            if fb_lines > MAX_PROOF_LINES:
                per_field_exceeded = True
                fired_waivable.add("length")
                if "length" not in allowed_escapes:
                    findings.append(
                        Finding(
                            path=path,
                            line=fb_line,
                            rule="length",
                            message=(
                                f"tactic field in def '{decl.name}' `where` body is {fb_lines} code lines; "
                                f"limit is <= {MAX_PROOF_LINES} "
                                f"(factor helper lemmas or add '-- readability-allow: length (<reason>)')"
                            ),
                        )
                    )
            for offset_idx, line_str in enumerate(fb_text.splitlines()):
                if SEMICOLON_PACKED_RE.search(line_str):
                    findings.append(
                        Finding(
                            path=path,
                            line=fb_line + offset_idx,
                            rule="semicolon",
                            message=f"semicolon-packed tactic line in def '{decl.name}' (put one tactic per line)",
                        )
                    )

        decl_touched = diff_lines is not None and any(decl.start_line <= ln <= decl.end_line for ln in diff_lines)
        if not per_field_exceeded and (decl_touched or "length" in allowed_escapes):
            total_where_lines = sum(1 for ln in body_text.splitlines() if ln.strip())
            if total_where_lines > MAX_PROOF_LINES:
                fired_waivable.add("length")
                if decl_touched and "length" not in allowed_escapes:
                    findings.append(
                        Finding(
                            path=path,
                            line=decl.start_line,
                            rule="length",
                            message=(
                                f"def '{decl.name}' `where` proof body is {total_where_lines} code lines; "
                                f"limit is <= {MAX_PROOF_LINES} "
                                f"(factor helper lemmas or add '-- readability-allow: length (<reason>)')"
                            ),
                        )
                    )

        findings.extend(_emit_stale_escape_findings(path, decl, valid_escapes, fired_waivable))
        return findings, True

    # Case 2: `def ... := by ...` or `def ... := fun ... => by ...` (or helper-where with `by`).
    if assign_pos != -1:
        proof_pos = assign_pos + 2
        proof_text = slice_text[proof_pos:]
        proof_line = _line_of_offset(slice_text, decl.start_line, proof_pos)
        is_by, bkind, by_off = _classify_assign_proof(proof_text)
        if not is_by:
            return [], False

        valid_escapes, invalid_escapes = _collect_escapes_for_decl(
            lexed, decl, max(decl.start_line, proof_line), {"length"}
        )
        allowed_escapes = {r for _, r, _ in valid_escapes}
        findings.extend(_emit_invalid_escape_findings(path, invalid_escapes, {"length"}, f"def '{decl.name}'"))

        if bkind == "helper-where":
            wp = _find_keyword_top_level(proof_text, "where", 0)
            wh_text = proof_text[wp + 5 :]
            wh_line = _line_of_offset(proof_text, proof_line, wp + 5)
            for fb_line, fb_text, fb_lines in _extract_where_by_blocks(wh_text, wh_line):
                if fb_lines > MAX_PROOF_LINES:
                    fired_waivable.add("length")
                    if "length" not in allowed_escapes:
                        findings.append(
                            Finding(
                                path=path,
                                line=fb_line,
                                rule="length",
                                message=(
                                    f"tactic `where` helper in def '{decl.name}' is {fb_lines} code lines; "
                                    f"limit is <= {MAX_PROOF_LINES} "
                                    f"(factor helper lemmas or add '-- readability-allow: length (<reason>)')"
                                ),
                            )
                        )
                for offset_idx, line_str in enumerate(fb_text.splitlines()):
                    if SEMICOLON_PACKED_RE.search(line_str):
                        findings.append(
                            Finding(
                                path=path,
                                line=fb_line + offset_idx,
                                rule="semicolon",
                                message=f"semicolon-packed tactic line in def '{decl.name}' (put one tactic per line)",
                            )
                        )
        else:
            body_for_len = proof_text[by_off:] if by_off else proof_text
            code_body_lines = sum(1 for ln in body_for_len.splitlines() if ln.strip())
            if code_body_lines > MAX_PROOF_LINES:
                fired_waivable.add("length")
                if "length" not in allowed_escapes:
                    findings.append(
                        Finding(
                            path=path,
                            line=decl.start_line,
                            rule="length",
                            message=(
                                f"def '{decl.name}' proof body is {code_body_lines} code lines; "
                                f"limit is <= {MAX_PROOF_LINES} "
                                f"(factor helper lemmas or add '-- readability-allow: length (<reason>)')"
                            ),
                        )
                    )
            for offset_idx, line_str in enumerate(proof_text.splitlines()):
                if SEMICOLON_PACKED_RE.search(line_str):
                    findings.append(
                        Finding(
                            path=path,
                            line=proof_line + offset_idx,
                            rule="semicolon",
                            message=f"semicolon-packed tactic line in def '{decl.name}' (put one tactic per line)",
                        )
                    )

        findings.extend(_emit_stale_escape_findings(path, decl, valid_escapes, fired_waivable))
        return findings, True

    return [], False


def _find_mp_return_colon(header: str, start: int) -> int:
    """Find the top-level return-type `:` in an `mp def` header starting at `start`, ignoring
    colons inside delimiters, quantifier/lambda binder lists (`∀`/`∃`/`fun`/`λ` ... `,`/`=>`),
    and `if h : ... then`.
    """
    d = 0
    in_binder = False
    in_if = False
    k = start
    n = len(header)
    while k < n:
        c = header[k]
        if c in OPEN_DELIMS:
            d += 1
            k += 1
            continue
        if c in CLOSE_DELIMS:
            d = max(0, d - 1)
            k += 1
            continue
        if d == 0:
            if c in ("∀", "∃", "λ"):
                in_binder = True
                k += 1
                continue
            if _is_kw_at(header, k, "fun"):
                in_binder = True
                k += 3
                continue
            if _is_kw_at(header, k, "if"):
                in_if = True
                k += 2
                continue
            if in_if and _is_kw_at(header, k, "then"):
                in_if = False
                k += 4
                continue
            if in_binder and c == ",":
                in_binder = False
                k += 1
                continue
            if in_binder and c == "=" and k + 1 < n and header[k + 1] == ">":
                in_binder = False
                k += 2
                continue
            if c == ":" and not in_binder and not in_if:
                nxt = header[k + 1] if k + 1 < n else ""
                if nxt not in ("=", ":"):
                    return k
                k += 2
                continue
        k += 1
    return n


def _check_mp_def(path: str, lexed: LexedFile, decl: Decl) -> list[Finding]:
    """Check Rule 13 `[contract-conjuncts]` on `mp def` `requires` and `ensures` clauses."""
    findings: list[Finding] = []
    # Reject escape hatches on `mp def`.
    for esc_line, esc_rule, _ in lexed.escapes:
        if decl.preamble_start_line <= esc_line <= decl.end_line:
            findings.append(
                Finding(
                    path=path,
                    line=esc_line,
                    rule="invalid-escape",
                    message=(
                        f"escape hatch for '{esc_rule}' is not permitted on `mp def` "
                        f"'{decl.name}' (only 'binders' and 'length' on proofs)"
                    ),
                )
            )

    slice_lines = lexed.code_lines[decl.start_line - 1 : decl.end_line]
    slice_text = "\n".join(slice_lines)
    assign_pos = _find_assign_top_level(slice_text, 0)
    header = slice_text[:assign_pos] if assign_pos != -1 else slice_text

    # Start scanning after `mp def [inline] [atomic] <name>`.
    m = MP_DEF_START_RE.match(slice_lines[0].strip())
    scan_start = _name_end_offset(slice_lines[0], m) if m else 0

    req_pos = _find_keyword_top_level(header, "requires", scan_start)
    ens_pos = _find_keyword_top_level(header, "ensures", scan_start)
    cost_pos = _find_keyword_top_level(header, "cost", scan_start)

    for clause_kind, pos in (("requires", req_pos), ("ensures", ens_pos)):
        if pos == -1:
            continue
        clause_start = pos + len(clause_kind)
        candidate_ends = [p for p in (ens_pos, cost_pos) if p > pos]
        candidate_ends.append(_find_mp_return_colon(header, clause_start))
        clause_text = header[clause_start : min(candidate_ends)]
        conjuncts = _count_top_level_conjuncts(clause_text)
        if conjuncts > MAX_CONTRACT_CONJUNCTS:
            clause_line = _line_of_offset(header, decl.start_line, pos)
            findings.append(
                Finding(
                    path=path,
                    line=clause_line,
                    rule="contract-conjuncts",
                    message=(
                        f"`mp def` '{decl.name}' `{clause_kind}` clause has {conjuncts} top-level "
                        f"`∧` conjuncts (limit <= {MAX_CONTRACT_CONJUNCTS}; name a domain `abbrev` "
                        f"or `Prop` predicate per STYLE.md Rule 13)"
                    ),
                )
            )

    return findings


def _check_mp_prove(
    path: str,
    lexed: LexedFile,
    decl: Decl,
    diff_lines: set[int] | None = None,
) -> list[Finding]:
    """Check an `mp prove` block as a tactic proof (`length`, `semicolon`, `destructure`,
    `wildcards`, `transport`, plus escape-hatch validation).
    """
    findings: list[Finding] = []
    slice_lines = lexed.code_lines[decl.start_line - 1 : decl.end_line]
    slice_text = "\n".join(slice_lines)

    by_pos = _find_keyword_top_level(slice_text, "by", 0)
    if by_pos == -1:
        return findings

    proof_pos = by_pos + len("by")
    proof_text = slice_text[proof_pos:]
    proof_line = _line_of_offset(slice_text, decl.start_line, proof_pos)

    valid_escapes, invalid_escapes = _collect_escapes_for_decl(
        lexed, decl, max(decl.start_line, proof_line), {"length"}
    )
    allowed_escapes = {r for _, r, _ in valid_escapes}
    findings.extend(_emit_invalid_escape_findings(path, invalid_escapes, {"length"}, f"`mp prove` '{decl.name}'"))

    fired_waivable: set[str] = set()
    code_body_lines = sum(1 for ln in proof_text.splitlines() if ln.strip())
    if code_body_lines > MAX_PROOF_LINES:
        fired_waivable.add("length")
        if "length" not in allowed_escapes:
            findings.append(
                Finding(
                    path=path,
                    line=decl.start_line,
                    rule="length",
                    message=(
                        f"`mp prove` '{decl.name}' proof body is {code_body_lines} code lines; "
                        f"limit is <= {MAX_PROOF_LINES} (factor helper lemmas or add "
                        f"'-- readability-allow: length (<reason>)')"
                    ),
                )
            )

    findings.extend(_emit_stale_escape_findings(path, decl, valid_escapes, fired_waivable))

    findings.extend(
        _check_proof_body_common(
            path=path,
            decl_kind="mp prove",
            decl_name=decl.name,
            proof_text=proof_text,
            proof_start_line=proof_line,
            diff_lines=diff_lines,
            always_check_rcases=True,
        )
    )
    return findings


def check_text(
    path: str,
    text: str,
    touched_lines: set[int] | None = None,
    diff_lines: set[int] | None = None,
) -> list[Finding]:
    """Lint Lean source `text`.

    - When `touched_lines` is given, always-on checks run only on declarations overlapping
      `touched_lines` (and orphan escapes on `touched_lines`).
    - When `diff_lines` is given, diff-only ratchet checks additionally run on added/modified
      lines/declarations matching `diff_lines`.
    """
    lexed = lex_lean(text)
    decls = parse_declarations(lexed)
    findings: list[Finding] = []

    # Track spans of declarations that can legitimately host (or reject via invalid-escape)
    # `-- readability-allow:` comments so any remaining escape comment is flagged as orphan.
    attached_spans: list[tuple[int, int]] = []

    for d in decls:
        is_touched = touched_lines is None or any(d.preamble_start_line <= ln <= d.end_line for ln in touched_lines)

        if d.kind == "structure":
            attached_spans.append((d.preamble_start_line, d.end_line))
            if not is_touched:
                continue
            for esc_line, esc_rule, _ in lexed.escapes:
                if d.preamble_start_line <= esc_line <= d.end_line:
                    findings.append(
                        Finding(
                            path=path,
                            line=esc_line,
                            rule="invalid-escape",
                            message=(
                                f"escape hatch for '{esc_rule}' is not permitted on structure "
                                f"'{d.name}' (only 'binders' and 'length' on theorems/lemmas)"
                            ),
                        )
                    )
            findings.extend(_check_structure(path, lexed, d))
        elif d.kind == "mp_def":
            attached_spans.append((d.preamble_start_line, d.end_line))
            if not is_touched:
                continue
            findings.extend(_check_mp_def(path, lexed, d))
        elif d.kind == "mp_prove":
            attached_spans.append((d.preamble_start_line, d.end_line))
            if not is_touched:
                continue
            findings.extend(_check_mp_prove(path, lexed, d, diff_lines=diff_lines))
        elif d.kind == "def":
            def_findings, is_tactic_def = _check_def(path, lexed, d, diff_lines=diff_lines)
            if is_tactic_def:
                attached_spans.append((d.preamble_start_line, d.end_line))
                if is_touched:
                    findings.extend(def_findings)
        else:
            attached_spans.append((d.preamble_start_line, d.end_line))
            if not is_touched:
                continue
            findings.extend(_check_theorem(path, lexed, d, diff_lines=diff_lines))

    # Flag any `-- readability-allow:` comment not attached to a checked declaration as `orphan-escape`.
    reported_orphan_lines: set[tuple[int, str]] = set()
    for esc_line, esc_rule, _ in lexed.escapes:
        if any(lo <= esc_line <= hi for lo, hi in attached_spans):
            continue
        if touched_lines is not None and esc_line not in touched_lines:
            continue
        key = (esc_line, esc_rule)
        if key in reported_orphan_lines:
            continue
        reported_orphan_lines.add(key)
        findings.append(
            Finding(
                path=path,
                line=esc_line,
                rule="orphan-escape",
                message=(
                    f"orphan escape hatch for '{esc_rule}' is not attached to any theorem, lemma, "
                    f"tactic def, or `mp prove` declaration"
                ),
            )
        )

    findings.sort(key=lambda f: (f.line, f.rule))
    return findings


def _is_skipped_path(rel_path: str) -> bool:
    parts = Path(rel_path).parts
    return any(p in SKIP_DIRS for p in parts)


def _is_enforced_path(rel_path: str, enforced_dirs: list[str]) -> bool:
    norm = rel_path.replace("\\", "/").lstrip("./")
    for d in enforced_dirs:
        prefix = d.replace("\\", "/").strip("/") + "/"
        if norm.startswith(prefix) or norm == prefix[:-1]:
            return True
    return False


def _git(args: list[str], cwd: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", *args],
        cwd=str(cwd),
        capture_output=True,
        text=True,
        check=False,
    )


HUNK_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")


def _parse_touched_lines(diff_text: str) -> set[int]:
    """Parse `git diff -U0` output for one file and return 1-based new-file line numbers touched."""
    touched: set[int] = set()
    lines = diff_text.splitlines()
    i = 0
    while i < len(lines):
        m = HUNK_RE.match(lines[i])
        if not m:
            i += 1
            continue
        new_start = int(m.group(1))
        new_count = int(m.group(2)) if m.group(2) is not None else 1
        i += 1
        deleted_doc = False
        while i < len(lines) and not lines[i].startswith("@@") and not lines[i].startswith("diff --git "):
            if lines[i].startswith("-") and "/--" in lines[i]:
                deleted_doc = True
            i += 1
        if new_count > 0:
            for ln in range(new_start, new_start + new_count):
                touched.add(ln)
        elif deleted_doc:
            touched.add(new_start + 1)
    return touched


def _run_staged(root: Path, enforced_dirs: list[str]) -> list[Finding]:
    plain = ["--text", "--no-textconv", "--no-ext-diff"]
    res = _git(
        ["diff", "--cached", "--name-only", "--diff-filter=ACMRT", *plain, "--", "Millipede/*.lean", "Millipede/**/*.lean"],
        root,
    )
    if res.returncode != 0:
        sys.stderr.write(f"lean-readability: git diff --cached failed: {res.stderr}\n")
        sys.exit(2)

    findings: list[Finding] = []
    for rel in sorted(set(ln.strip() for ln in res.stdout.splitlines() if ln.strip())):
        if _is_skipped_path(rel):
            continue
        blob = _git(["show", f":{rel}"], root)
        if blob.returncode != 0:
            continue
        diff_res = _git(["diff", "--cached", "-U0", *plain, "--", rel], root)
        diff_touched = _parse_touched_lines(diff_res.stdout) if diff_res.returncode == 0 else set()
        if _is_enforced_path(rel, enforced_dirs):
            touched = None
        else:
            if not diff_touched:
                continue
            touched = diff_touched
        findings.extend(check_text(rel, blob.stdout, touched_lines=touched, diff_lines=diff_touched))
    return findings


def _run_diff(root: Path, diff_range: str, enforced_dirs: list[str]) -> list[Finding]:
    plain = ["--text", "--no-textconv", "--no-ext-diff"]
    if "..." in diff_range:
        end_rev = diff_range.split("...", 1)[1] or "HEAD"
    elif ".." in diff_range:
        end_rev = diff_range.split("..", 1)[1] or "HEAD"
    else:
        end_rev = "HEAD"

    res = _git(
        ["diff", "--name-only", "--diff-filter=ACMRT", *plain, diff_range, "--", "Millipede/*.lean", "Millipede/**/*.lean"],
        root,
    )
    if res.returncode != 0:
        sys.stderr.write(f"lean-readability: git diff {diff_range} failed: {res.stderr}\n")
        sys.exit(2)

    findings: list[Finding] = []
    for rel in sorted(set(ln.strip() for ln in res.stdout.splitlines() if ln.strip())):
        if _is_skipped_path(rel):
            continue
        blob = _git(["show", f"{end_rev}:{rel}"], root)
        if blob.returncode != 0:
            continue
        diff_res = _git(["diff", "-U0", *plain, diff_range, "--", rel], root)
        diff_touched = _parse_touched_lines(diff_res.stdout) if diff_res.returncode == 0 else set()
        if _is_enforced_path(rel, enforced_dirs):
            touched = None
        else:
            if not diff_touched:
                continue
            touched = diff_touched
        findings.extend(check_text(rel, blob.stdout, touched_lines=touched, diff_lines=diff_touched))
    return findings


def _run_enforced(root: Path, enforced_dirs: list[str]) -> list[Finding]:
    findings: list[Finding] = []
    for d in enforced_dirs:
        base = root / d
        if not base.exists():
            continue
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames[:] = sorted(dn for dn in dirnames if dn not in SKIP_DIRS)
            for name in sorted(filenames):
                if not name.endswith(".lean"):
                    continue
                full = Path(dirpath) / name
                rel = os.path.relpath(full, root)
                text = full.read_text(encoding="utf-8")
                findings.extend(check_text(rel, text, touched_lines=None, diff_lines=None))
    return findings


def _run_files(root: Path, files: list[str]) -> list[Finding]:
    findings: list[Finding] = []
    for f in files:
        p = Path(f)
        if not p.is_absolute():
            p = root / p
        if not p.is_file():
            sys.stderr.write(f"lean-readability: file not found: {f}\n")
            sys.exit(2)
        try:
            rel = str(p.relative_to(root))
        except ValueError:
            rel = str(p)
        text = p.read_text(encoding="utf-8")
        findings.extend(check_text(rel, text, touched_lines=None, diff_lines=None))
    return findings


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Mechanical Lean proof readability linter.")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--staged", action="store_true", help="Check declarations touched in the staged git index.")
    mode.add_argument("--diff", metavar="RANGE", help="Check declarations touched in a git range (e.g. BASE..HEAD).")
    mode.add_argument("--enforced", action="store_true", help="Check all files under enforced directories.")
    mode.add_argument("--files", nargs="+", metavar="FILE", help="Check all declarations in the given Lean files.")
    parser.add_argument("--root", default=".", help="Repository root directory (default: current directory).")
    parser.add_argument(
        "--enforced-dir",
        action="append",
        default=[],
        help="Additional directory to treat as enforced (repeatable, mainly for tests).",
    )
    args = parser.parse_args(argv)
    root = Path(args.root).resolve()
    enforced_dirs = list(ENFORCED_DIRS) + list(args.enforced_dir)

    if args.staged:
        findings = _run_staged(root, enforced_dirs)
    elif args.diff:
        findings = _run_diff(root, args.diff, enforced_dirs)
    elif args.enforced:
        findings = _run_enforced(root, enforced_dirs)
    else:
        findings = _run_files(root, args.files)

    for finding in findings:
        print(finding.format())
    if findings:
        sys.stderr.write(
            f"lean-readability: {len(findings)} finding(s). "
            f"See doc/plans/proof_readability_and_doc_hygiene.md and doc/agents/STYLE.md.\n"
        )
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
