# Working rules

This file holds the rules for how Millipede is built, which come from the owner's instructions.
It covers the rules every change obeys, the gate that keeps the main branch green, and the way
work is planned and handed to agents.

## Hard rules

Every change obeys the following rules.

- No `sorry`, no `axiom` and no `native_decide` outside a scratch directory. `bv_decide` is allowed
  only for lemmas about instruction encodings.
- A theorem is never weakened or made vacuous to get it through, whether by a `True` conclusion, a
  false hypothesis or a definition restated as its own proof. A hypothesis that restates the
  goal, such as safety assumed in order to prove safety, is the same fault.
- A claim that cannot be proved yet is stated as `def Foo.Statement : Prop`, without a proof, and
  listed with what blocks it in an open-claims file that an audit script checks.
- When work makes code, proofs, tests or docs redundant, the same change deletes them or merges
  them. Delete a dead end at once, with its tests and scripts, rather than keeping it alive beside
  its replacement, because writing new code that fits costs less than repairing code that does
  not.
- Search for an existing lemma before writing one, and do not add a parallel copy.
- Extract variation into parameters, enums, or shared helpers *before* writing a second copy of
  any algorithm, codec, per-instruction/per-expression case, or proof — across backends, target
  OSes, object formats, ISAs, passes, stdlib containers, and crypto. Refactor and deduplicate as
  you work rather than leaving parallel copies behind.
- Docs keep no history, and a status line names the theorem, test file or script that is its
  evidence.
- Keep the compiler under 150kloc and the build cycle time under 5 minutes.

## The gate

One script runs the build, the tests and the audit, and it stays green on the main branch. A
cheaper script builds the library and a subset of the tests for iteration, and agents build only
their own modules while they work.

The gate runs the following checks.

- the audit of axioms, open claims and forbidden tactics;
- differential tests of the instruction-set model against qemu and the host processor;
- a conformance test of every calling-convention case against gcc-compiled C, in both
  directions, checking argument and result values, callee-saved registers, stack alignment and
  the hidden result pointer, with seeded bugs;
- the example programs, run on their input corpora and compared with references;
- encoder round trips against `objdump`, and object files read back by the system tools.

Build time and code size are standing work. The line count of the library is recorded each time a
change is merged into the main branch, so a merge that grows it needs a reason, and the slowest
modules are profiled regularly.

## Inspecting proofs

`scripts/agent/leanq` queries Lean's language server from the shell, so an agent sees proof states
without inserting `trace_state` and rebuilding. Its first query starts a background host for the
worktree, which keeps the server loaded so later queries on a large file are fast, and which exits
after 20 idle minutes. Lines are 1-based and nothing is written to disk. A queried file's imports
must already be built, and `leanq restart` reloads them after a `lake build`.

The commands most used are the following.

- `leanq goal FILE LINE…` shows the goal before and after the tactic on each line.
- `leanq try FILE LINE 'tac1' 'tac2' …` replaces that line by each tactic in turn, in memory, and
  shows the goal left and any error. It is how candidates such as `grind`, `simp`, `omega` and the
  search tactics `exact?`, `apply?`, `rw?`, `simp?` and `try?` are compared before a manual chain
  is written.
- `leanq diag FILE [START END]` lists the messages of a file without a `lake build`.
- `leanq hover`, `run`, `search`, `verify`, `outline`, `refs` and `profile` show a term's type,
  run a snippet, find a declaration, list a theorem's axioms, outline a file, find references and
  time a theorem.

`leanq --help` lists every command. The script needs `uv` on the path or at `~/tools/bin/uv`, and
`leanq selftest` checks that a seeded error is reported. A change still finishes with
`lake build` of its modules.

## Planning

The skeleton comes first. Before any proof round starts, the end-to-end structure exists: every
stage of the compiler, the headline theorem stated, and its pieces stated as `Statement`s that
compose into it by a proved theorem. Code that a coming change will replace is frozen or deleted
before work builds on it. A plan is judged by whether the thing should be built that way as well
as by whether it can be.

A statement is checked on one real compiled example before anyone tries to prove it. Each premise
and the conclusion are evaluated on that example. A piece is stated against what the build
actually decided, such as the compiled body and the convention the type gives, and never
quantifies again over alternatives the build has already fixed.

Progress is measured by the open assumptions of the headline theorem, so a report lists them,
says which moved and says when one turned out false, and merges and line counts come second.

Elaboration time is measured while code is written, not after. Each new declaration is timed
with `leanq profile` as soon as it proves. A declaration over about 30 seconds, or a `grind` call
over a few seconds, is a sign that the code has the wrong shape, and the code is split as STYLE's
item 12 says before more proof is written. The first LZ4 decoder and the first WireGuard step
were proved whole and then took about 230 seconds and over 20 minutes; each was rewritten.

A brief for a program proof asks for a contract that says when each fallible function succeeds,
and for a specification of an external format to be checked against the format's document, with
the constraints the producer must meet stated and proved.

When a feature seems too big, ask what a C compiler does. A feature C handles routinely is
usually a local rewrite with a small proof, such as spilling a parameter whose address is taken
into a local at entry.

## Agents

Work is handed to agents under the following rules.

- One deliverable per agent, with a brief that names the files the agent owns. Two agents never
  reshape one type at once, and a shared record is introduced upstream first.
- Every brief states a net line budget, which can be negative, tells the agent to delete what its
  work supersedes, and requires upfront parameterization/factoring and in-flight deduplication
  rather than copying code or proofs.
- An agent commits a green state and reports before its context is spent. A report names what is
  proved, what is open by exact name, what turned out false, and the files touched.
- An agent denied a permission does not ask another agent to do the edit. The work goes to the
  agent whose brief names the file, or to the owner.
- Briefs for prose tell the agent to read the style references, and a second agent reads the
  result cold.
- Decide questions of how and when without asking. Ask the owner only about changes to the end
  product that cannot be undone. Check the decision notes before asking, because many questions
  are already settled.
- Small measurements on toy programs do not decide a design the owner approved.
- A validation check never redoes the work that a fast or modular feature exists to avoid.
