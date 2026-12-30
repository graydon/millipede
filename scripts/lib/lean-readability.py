"""Mechanical Lean readability linter for Millipede.

Enforces the seven objective readability checks from Section 2 of
`doc/plans/proof_readability_and_doc_hygiene.md`:

  1. binders         - theorem/lemma binder groups: <= 6 total and <= 4 explicit `(...)`
                       (escape hatch: `-- readability-allow: binders (<reason>)`)
  2. length          - theorem/lemma proof body after `:= by` (or `| ... => by`): <= 60 code lines
                       (escape hatch: `-- readability-allow: length (<reason>)`)
  3. semicolon       - 0 semicolon-packed tactic lines (`; ` followed by a tactic) in proof bodies
                       (no escape hatch; `<;>`, strings, char literals, comments, and non-proof
                       `do`-blocks are excluded)
  4. multi-exists    - no anonymous `∃ ..., A ∧ B ∧ C` (3+ conjuncts) in theorem/lemma statements
                       (no escape hatch; use a named outcome structure)
  5. destructure     - no `obtain ⟨...⟩` with 4 or more positional fields in proof bodies
  6. wildcards       - no runs of 4 or more consecutive `_` arguments in proof bodies
  7. transport       - no raw `▸` transport casts in proof bodies
  8. undoc-structure - every `structure` and every declared field carries a `/-- ... -/` doc comment
                       (no escape hatch)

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

ALLOWED_ESCAPES = {"binders", "length"}

ESCAPE_RE = re.compile(r"--\s*readability-allow:\s*([A-Za-z0-9_-]+)(?:\s*\(([^)]*)\))?")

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

SEMICOLON_PACKED_RE = re.compile(r"(?<!<);[ \t]+\S")
WILDCARD_RUN_RE = re.compile(r"(?<![\w'.])_(?:\s+_(?![\w'.])){3,}")
OBTAIN_ANGLE_RE = re.compile(r"\bobtain\s*⟨")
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
    """A parsed top-level or nested `theorem`, `lemma`, or `structure` declaration."""

    kind: str  # "theorem" | "lemma" | "structure"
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
                escapes.append((line, m.group(1), (m.group(2) or "").strip()))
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


def _preamble_start(lexed: LexedFile, start_line: int, prev_end_line: int) -> int:
    """Find the earliest attached doc/attribute/comment line directly preceding `start_line`."""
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
            if raw.startswith("--"):
                cur = k
            k -= 1
            continue
        break
    return cur


def parse_declarations(lexed: LexedFile) -> list[Decl]:
    """Identify all `theorem`, `lemma`, and `structure` declarations with exact line spans."""
    decls: list[Decl] = []
    n = len(lexed.code_lines)
    doc_start_indent: dict[int, int] = {}
    for s_line, _, s_col, _ in lexed.doc_comments:
        doc_start_indent[s_line] = s_col

    active: Decl | None = None
    last_code_line = 0
    prev_decl_end = 0

    for idx in range(n):
        lineno = idx + 1
        code_raw = lexed.code_lines[idx]
        stripped = code_raw.strip()
        raw_stripped = lexed.raw_lines[idx].strip()

        if active is not None:
            # Close active declaration if a new declaration, attribute, or doc comment starts
            # at or left of active.indent.
            close_now = False
            if stripped:
                indent = _indent_of(code_raw)
                if indent <= active.indent:
                    if active.kind == "structure":
                        # `deriving` at same indent closes structure; anything at <= indent does.
                        if stripped.startswith("deriving") or DECL_START_RE.match(stripped) or stripped.startswith("@["):
                            close_now = True
                    else:
                        if (
                            not stripped.startswith(("|", ":=", "where", "→", "∧", "∨", ")", "]", "}", "⟩"))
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

        if active is None:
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
                continue

            if DECL_START_RE.match(stripped):
                prev_decl_end = lineno

    if active is not None:
        active.end_line = max(active.start_line, last_code_line)
        decls.append(active)

    return decls


def _has_doc_comment_before(lexed: LexedFile, target_line: int, min_line: int = 1) -> bool:
    """Return True if a `/-- ... -/` doc comment attaches to `target_line` (not below `min_line`)."""
    # Check inline doc comment on the same line before code (e.g. `/-- doc -/ x : Nat`)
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
    klen = len(keyword)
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
        if depth == 0 and text.startswith(keyword, i):
            prev_ok = i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")
            next_ok = i + klen == n or not (text[i + klen].isalnum() or text[i + klen] in "_'")
            if prev_ok and next_ok:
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

    # Locate `where` or top-level `:=` ending the structure header.
    slice_lines = lexed.code_lines[decl.start_line - 1 : decl.end_line]
    slice_text = "\n".join(slice_lines)
    # Start search right after `structure <name>`
    m_hdr = STRUCT_START_RE.match(slice_lines[0].strip())
    hdr_offset = slice_lines[0].find(m_hdr.group(1)) + len(m_hdr.group(1)) if m_hdr else 0

    where_pos = _find_keyword_top_level(slice_text, "where", hdr_offset)
    assign_pos = _find_assign_top_level(slice_text, hdr_offset)
    if where_pos != -1 and (assign_pos == -1 or where_pos < assign_pos):
        body_pos = where_pos + len("where")
    elif assign_pos != -1:
        body_pos = assign_pos + 2
    else:
        return findings

    where_line = _line_of_offset(slice_text, decl.start_line, body_pos)

    # Check if a field is declared on the same line right after `where` / `:=`.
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

    # Walk subsequent lines of the structure body to identify fields at field_indent.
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

        # Update delimiter depth across the line so multi-line types never look like fields.
        for ch in stripped:
            if ch in OPEN_DELIMS:
                paren_depth += 1
            elif ch in CLOSE_DELIMS:
                paren_depth = max(0, paren_depth - 1)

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
    # Gather this line plus deeper-indented continuation lines to handle multi-line field binders.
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


def _split_theorem(lexed: LexedFile, decl: Decl) -> tuple[list[str], str, int, str, int, bool]:
    """Split a theorem/lemma into binders, statement text, statement start line, proof text,
    proof start line, and whether the proof is tactic-mode (`:= by` or `| ... => by`).
    """
    slice_lines = lexed.code_lines[decl.start_line - 1 : decl.end_line]
    slice_text = "\n".join(slice_lines)

    # Advance past `<modifiers> (theorem|lemma) <name>`.
    m = THM_START_RE.match(slice_lines[0].strip())
    if not m:
        return [], "", decl.start_line, "", decl.start_line, False
    name_pos = slice_lines[0].find(m.group(1))
    i = name_pos + len(m.group(1))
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
    stmt_start = -1
    assign_before_colon = -1
    while i < n:
        ch = slice_text[i]
        if ch.isspace():
            i += 1
            continue
        if ch in ("(", "{", "[", "⦃"):
            binder_kinds.append(ch)
            depth = 1
            i += 1
            while i < n and depth > 0:
                if slice_text[i] in OPEN_DELIMS:
                    depth += 1
                elif slice_text[i] in CLOSE_DELIMS:
                    depth -= 1
                i += 1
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
        # Bare identifier binder or unexpected token before `:`
        j = i
        while j < n and not slice_text[j].isspace() and slice_text[j] not in "({[⦃:":
            j += 1
        i = j

    if assign_before_colon != -1:
        proof_pos = assign_before_colon + 2
        proof_text = slice_text[proof_pos:]
        proof_line = _line_of_offset(slice_text, decl.start_line, proof_pos)
        is_by = bool(re.match(r"^\s*by\b", proof_text))
        return binder_kinds, "", decl.start_line, proof_text, proof_line, is_by

    if stmt_start == -1:
        return binder_kinds, "", decl.start_line, "", decl.start_line, False

    stmt_start_line = _line_of_offset(slice_text, decl.start_line, stmt_start)

    # Scan statement from `stmt_start` until top-level `:=` or an equation-compiler `|` arm.
    depth = 0
    i = stmt_start
    body_split = -1
    is_eq_arms = False
    at_line_start = False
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
            body_split = i
            is_eq_arms = True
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
        if depth == 0 and ch == ":" and i + 1 < n and slice_text[i + 1] == "=":
            body_split = i
            break
        i += 1

    if body_split == -1:
        return binder_kinds, slice_text[stmt_start:], stmt_start_line, "", decl.end_line, False

    stmt_text = slice_text[stmt_start:body_split]
    if is_eq_arms:
        proof_text = slice_text[body_split:]
        proof_line = _line_of_offset(slice_text, decl.start_line, body_split)
        is_by = bool(re.search(r"=>\s*by\b", proof_text))
        return binder_kinds, stmt_text, stmt_start_line, proof_text, proof_line, is_by

    proof_pos = body_split + 2
    proof_text = slice_text[proof_pos:]
    proof_line = _line_of_offset(slice_text, decl.start_line, proof_pos)
    is_by = bool(re.match(r"^\s*by\b", proof_text))
    return binder_kinds, stmt_text, stmt_start_line, proof_text, proof_line, is_by


def _count_exists_conjuncts(stmt_text: str, stmt_start_line: int) -> list[tuple[int, int]]:
    """Return `(line, conjunct_count)` for every anonymous existential with >= 3 conjuncts."""
    hits: list[tuple[int, int]] = []
    n = len(stmt_text)
    i = 0
    while i < n:
        if stmt_text[i] != "∃":
            i += 1
            continue
        ex_line = _line_of_offset(stmt_text, stmt_start_line, i)
        # Find the `,` ending this existential's binder list at depth 0.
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

        # Extract the slice up to the closing delimiter of the enclosing group.
        body_start = comma + 1
        while body_start < n and stmt_text[body_start].isspace():
            body_start += 1

        # Determine the end of this existential's enclosing paren scope.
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

        # Unwrap a single outer paren pair if it wraps the entire existential body.
        while body.startswith("(") and body.endswith(")"):
            d = 0
            wraps = True
            for idx_b, cb in enumerate(body):
                if cb in OPEN_DELIMS:
                    d += 1
                elif cb in CLOSE_DELIMS:
                    d -= 1
                if d == 0 and idx_b < len(body) - 1:
                    wraps = False
                    break
            if wraps:
                body = body[1:-1].strip()
            else:
                break

        # Count top-level `∧` before any lower-precedence connective or nested quantifier.
        and_count = 0
        d = 0
        p = 0
        blen = len(body)
        while p < blen:
            c = body[p]
            if c in OPEN_DELIMS:
                d += 1
                p += 1
                continue
            if c in CLOSE_DELIMS:
                if d == 0:
                    break
                d -= 1
                p += 1
                continue
            if d == 0:
                if c == "∧":
                    and_count += 1
                    p += 1
                    continue
                if c in ("∀", "∃", "→", "↔", "∨"):
                    break
                if body.startswith("fun", p):
                    prev_ok = p == 0 or not (body[p - 1].isalnum() or body[p - 1] == "_")
                    next_ok = p + 3 == blen or not (body[p + 3].isalnum() or body[p + 3] == "_")
                    if prev_ok and next_ok:
                        break
            p += 1

        conjuncts = and_count + 1
        if conjuncts >= MIN_EXISTS_CONJUNCTS:
            hits.append((ex_line, conjuncts))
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
            # Verify the opening ⟨ matches the closing ⟩.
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


def _find_wide_obtains(proof_text: str, proof_start_line: int) -> list[tuple[int, int]]:
    """Return `(line, field_count)` for every `obtain ⟨...⟩` with >= 4 fields."""
    hits: list[tuple[int, int]] = []
    n = len(proof_text)
    for m in OBTAIN_ANGLE_RE.finditer(proof_text):
        open_pos = m.end() - 1  # position of `⟨`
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


def _collect_escapes_for_decl(lexed: LexedFile, decl: Decl, header_end_line: int) -> tuple[set[str], list[tuple[int, str, str]]]:
    """Return `(valid_allowed_rules, invalid_escapes)` for comments attached to `decl`."""
    valid: set[str] = set()
    invalid: list[tuple[int, str, str]] = []
    for ln, rule, reason in lexed.escapes:
        if decl.preamble_start_line <= ln <= decl.end_line:
            if ln <= header_end_line and rule in ALLOWED_ESCAPES and reason:
                valid.add(rule)
            else:
                invalid.append((ln, rule, reason))
    return valid, invalid


def _check_theorem(path: str, lexed: LexedFile, decl: Decl) -> list[Finding]:
    """Run all theorem/lemma readability checks on `decl`."""
    findings: list[Finding] = []
    binder_kinds, stmt_text, stmt_start_line, proof_text, proof_start_line, is_by = _split_theorem(lexed, decl)

    header_end_line = max(decl.start_line, proof_start_line)
    allowed_escapes, invalid_escapes = _collect_escapes_for_decl(lexed, decl, header_end_line)
    for esc_line, esc_rule, esc_reason in invalid_escapes:
        if esc_rule not in ALLOWED_ESCAPES:
            findings.append(
                Finding(
                    path=path,
                    line=esc_line,
                    rule="invalid-escape",
                    message=(
                        f"escape hatch for '{esc_rule}' is not permitted "
                        f"(only 'binders' and 'length' may be waived)"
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

    # 1. Binder groups: <= 6 total and <= 4 explicit `(...)`.
    total_binders = len(binder_kinds)
    explicit_binders = sum(1 for k in binder_kinds if k == "(")
    if (total_binders > MAX_TOTAL_BINDERS or explicit_binders > MAX_EXPLICIT_BINDERS) and "binders" not in allowed_escapes:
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

    # 2. Proof body length: <= 60 non-blank code lines after `:= by` (or `| ... => by`).
    if is_by and proof_text:
        m_by = re.match(r"^\s*by\b", proof_text)
        body_after_by = proof_text[m_by.end() :] if m_by else proof_text
        code_body_lines = sum(1 for ln in body_after_by.splitlines() if ln.strip())
        if code_body_lines > MAX_PROOF_LINES and "length" not in allowed_escapes:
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

    # 3. Anonymous multi-conjunct existentials (3+ conjuncts) in theorem/lemma statements.
    if stmt_text:
        for ex_line, conjuncts in _count_exists_conjuncts(stmt_text, stmt_start_line):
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

    if not proof_text:
        return findings

    # 4. Semicolon-packed tactic lines (`; ` followed by another tactic) in proof bodies.
    for offset_idx, line_str in enumerate(proof_text.splitlines()):
        if SEMICOLON_PACKED_RE.search(line_str):
            findings.append(
                Finding(
                    path=path,
                    line=proof_start_line + offset_idx,
                    rule="semicolon",
                    message=f"semicolon-packed tactic line in {decl.kind} '{decl.name}' (put one tactic per line)",
                )
            )

    # 5a. Positional destructuring: `obtain ⟨...⟩` with >= 4 fields.
    for ob_line, count in _find_wide_obtains(proof_text, proof_start_line):
        findings.append(
            Finding(
                path=path,
                line=ob_line,
                rule="destructure",
                message=(
                    f"`obtain ⟨...⟩` destructures {count} fields in {decl.kind} '{decl.name}' "
                    f"(limit <= 3; keep bundle whole and read fields by name)"
                ),
            )
        )

    # 5b. Wildcard argument runs: 4 or more consecutive `_` arguments.
    for wm in WILDCARD_RUN_RE.finditer(proof_text):
        wc_count = len(wm.group(0).split())
        wc_line = _line_of_offset(proof_text, proof_start_line, wm.start())
        findings.append(
            Finding(
                path=path,
                line=wc_line,
                rule="wildcards",
                message=(
                    f"run of {wc_count} consecutive `_` arguments in {decl.kind} '{decl.name}' "
                    f"(limit <= 3; make index arguments implicit or use a combinator)"
                ),
            )
        )

    # 6. Raw transport casts (`▸`) in proof bodies.
    for offset_idx, line_str in enumerate(proof_text.splitlines()):
        if "▸" in line_str:
            findings.append(
                Finding(
                    path=path,
                    line=proof_start_line + offset_idx,
                    rule="transport",
                    message=(
                        f"raw `▸` transport cast in {decl.kind} '{decl.name}' "
                        f"(use explicit `rw` or a typed helper lemma)"
                    ),
                )
            )

    return findings


def check_text(path: str, text: str, touched_lines: set[int] | None = None) -> list[Finding]:
    """Lint Lean source `text`. When `touched_lines` is given, only check touched declarations."""
    lexed = lex_lean(text)
    decls = parse_declarations(lexed)
    findings: list[Finding] = []

    # Check for disallowed escape hatches attached to structures too.
    decl_spans: list[tuple[int, int, Decl]] = []
    for d in decls:
        decl_spans.append((d.preamble_start_line, d.end_line, d))

    for d in decls:
        if touched_lines is not None:
            if not any(d.preamble_start_line <= ln <= d.end_line for ln in touched_lines):
                continue
        if d.kind == "structure":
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
        else:
            findings.extend(_check_theorem(path, lexed, d))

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
            # Removing a doc comment directly above a structure touches the next line.
            touched.add(new_start + 1)
    return touched


def _run_staged(root: Path, enforced_dirs: list[str]) -> list[Finding]:
    plain = ["--text", "--no-textconv", "--no-ext-diff"]
    res = _git(["diff", "--cached", "--name-only", "--diff-filter=ACMRT", *plain, "--", "Millipede/*.lean", "Millipede/**/*.lean"], root)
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
        if _is_enforced_path(rel, enforced_dirs):
            touched = None
        else:
            diff_res = _git(["diff", "--cached", "-U0", *plain, "--", rel], root)
            if diff_res.returncode != 0:
                continue
            touched = _parse_touched_lines(diff_res.stdout)
            if not touched:
                continue
        findings.extend(check_text(rel, blob.stdout, touched_lines=touched))
    return findings


def _run_diff(root: Path, diff_range: str, enforced_dirs: list[str]) -> list[Finding]:
    plain = ["--text", "--no-textconv", "--no-ext-diff"]
    if "..." in diff_range:
        end_rev = diff_range.split("...", 1)[1] or "HEAD"
    elif ".." in diff_range:
        end_rev = diff_range.split("..", 1)[1] or "HEAD"
    else:
        end_rev = "HEAD"

    res = _git(["diff", "--name-only", "--diff-filter=ACMRT", *plain, diff_range, "--", "Millipede/*.lean", "Millipede/**/*.lean"], root)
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
        if _is_enforced_path(rel, enforced_dirs):
            touched = None
        else:
            diff_res = _git(["diff", "-U0", *plain, diff_range, "--", rel], root)
            if diff_res.returncode != 0:
                continue
            touched = _parse_touched_lines(diff_res.stdout)
            if not touched:
                continue
        findings.extend(check_text(rel, blob.stdout, touched_lines=touched))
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
                findings.extend(check_text(rel, text, touched_lines=None))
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
        findings.extend(check_text(rel, text, touched_lines=None))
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
