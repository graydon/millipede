# Working rules

This file holds the standing rules for building Millipede, drawn from the owner's instructions.
It covers the hard rules, standing priorities, the gate, commits and merges, proof inspection,
planning, the two-pass proof workflow, and agent discipline. Design decisions live in
`DECISIONS.md`, and writing rules live in `STYLE.md`.

## Hard rules

Every change obeys the following rules.

- No `sorry`, `admit`, `axiom`, `native_decide`, or `bv_decide` outside a scratch directory. All
  six verified targets have three-axiom headlines and C headlines resting on `propext`,
  `Classical.choice`, and `Quot.sound`, with zero `bv_decide` uses in the repository.
- A theorem is never weakened or made vacuous to make it land, whether by a `True` conclusion, a
  false hypothesis, or a definition restated as its own proof. A hypothesis that restates the
  goal, such as assuming safety to prove safety, is the same fault. Any narrowing goes to the
  owner.
- A claim that cannot be proved yet is stated as `def Foo.Statement : Prop` without a proof and
  listed with its blocker in `doc/claims/`, which `scripts/audit.sh` checks.
- When work makes code, proofs, tests, or docs redundant, the same change deletes or merges them.
  Delete a dead end at once, with its tests and scripts, rather than keeping it beside its
  replacement.
- Search for an existing lemma before writing one, and do not add a parallel copy.
- Extract variation into parameters, enums, or shared helpers before writing a second copy of any
  algorithm, codec, per-instruction or per-expression case, or proof across backends, target OSes,
  object formats, ISAs, passes, containers, and cryptography.
- Raise abstraction barriers to higher semantic levels whenever plausible across libraries,
  examples, and compiler proofs. State invariants and theorems over domain or algebraic models
  instead of raw byte lists, buffer offsets, monolithic records, or index arithmetic, and isolate
  representation details behind small local refinement lemmas.
- Docs keep no history, and a status line names the theorem, test file, or script that is its
  evidence.
- Keep the compiler under 220,000 lines of code, excluding `Millipede/Lib/`, as `scripts/loc.sh`
  counts them after formatting with `lean-fmt` (temporary ceiling raised from 150,000 during the
  readability and `lean-fmt` rollout, to be revisited afterward), and keep a clean build under about
  five minutes. Whenever compiler LOC approaches 220,000, focus effort on line-count reduction
  through higher-level abstractions and shorter proofs.

## Standing priorities

The following priorities guide every design and implementation choice.

- Multi-module compilation comes first. Every compiler phase runs one module at a time, including
  elaboration, checks, Core passes, lowering, the backend, emission, proofs, and bounds. A caller
  sees a callee only through its declaration, signature, contract, and bounds. Nothing reads
  another module's body, compiles several modules together, or computes across the whole program,
  except the linker, which reads interfaces and objects, and the link-time scan for generic
  instances. Every pipeline, test, and proof keeps a case of at least two separately compiled and
  linked modules.
- A module hides what it does not export. Declarations are private by default and `public` is
  opt-in, following Lean's module system. No file or tool makes a Millipede module's declarations
  public wholesale.
- Cost bounds defend against denial of service. Bounds are loose linear upper bounds in symbolic
  input sizes, part of a function's declaration, and rounded so body edits rarely change them.
- When a second target needs code, move the target-independent part into `Backend/` behind a
  generic interface, port existing proofs to it, and only then add the new target.
- Lean modules run compiled through `precompileModules` instead of the interpreter. Proofs use
  kernel reduction and tests use compiled evaluation.
- Runtime within two times `gcc -O1` is the code-quality goal.

## Gate, commits, and merges

The following rules govern commits, hooks, merges, and periodic audits.

- Commit green states continuously, unsigned, with `git commit --no-gpg-sign`. Never skip hooks.
- A fresh clone must run `git config core.hooksPath scripts/githooks` so
  `scripts/githooks/pre-commit` runs on every commit. The hook runs
  `scripts/precommit-modularity.sh` and `scripts/lib/lean-code.pl` on changed files, and runs
  readability checks when `scripts/lib/lean-readability.py` is installed.
- `scripts/lib/commit-guard.sh` refuses commands that skip hooks, change the hooks path, or edit
  guard files by `sed` or here-documents. Agents running outside Claude Code keep those rules by
  hand.
- Merge a branch only after the full gate is green on the merged tree, running `scripts/gate.sh`
  together with `lake build MillipedeLib MillipedeMulti`. When a merge changes generated
  statements, run `scripts/test-generated.sh --update` with nothing else building, inspect
  removed lines, and commit `scripts/meta/generated.txt` with the merge.
- While iterating, build only your own modules or run `scripts/quick.sh`.
- Audit recent merges for code hygiene every six hours of active work. Audit recent merges for
  whole-program operations every six hours of active work, tracked on a 12-hour wall-clock cron
  in `WORKLIST.md`, using `scripts/test-modularity.sh` and an independent diff review. Fix real
  whole-program code and record sabotage-only residual risks in `doc/decisions.md`.

The gate checks the following items:

- the audit of axioms, open claims, and forbidden tactics in `scripts/audit.sh`;
- modularity and meta-code scans in `scripts/test-modularity.sh`, `scripts/test-meta-audit.sh`,
  `scripts/test-scan-seeds.sh`, `scripts/test-ref-guard.sh`, and `scripts/test-commit-guard.sh`;
- differential tests of ISA models against qemu and the host processor across all four Linux ISAs;
- C calling-convention conformance tests against gcc and clang in both directions, with seeded
  bugs;
- example programs compiled and run against reference implementations;
- encoder round trips against `objdump` and object files verified by system tools;
- line counts recorded by `scripts/loc.sh` on every merge so growth requires a reason.

## Proof inspection

`scripts/agent/leanq` queries Lean's language server from the shell so an agent sees proof states
without inserting `trace_state` and rebuilding. Its first query starts a background host for the
worktree, which stays warm for later queries and exits after 20 idle minutes. Lines are 1-based
and nothing is written to disk. A queried file's imports must already be built, and
`leanq restart` reloads them after a `lake build`.

The commands most used are the following:

- `leanq goal FILE LINE…` shows the goal before and after the tactic on each line.
- `leanq try FILE LINE 'tac1' 'tac2' …` tests candidate tactics such as `grind`, `simp`, `omega`,
  `exact?`, `apply?`, `rw?`, `simp?`, and `try?` in memory before writing a manual chain.
- `leanq diag FILE [START END]` lists diagnostics without a `lake build`.
- `leanq hover`, `run`, `search`, `verify`, `outline`, `refs`, and `profile` inspect types, run
  snippets, find declarations, check axioms, outline files, find references, and time theorems.

`leanq --help` lists every command. The script needs `uv` on the path or at `~/tools/bin/uv`, and
`leanq selftest` checks that a seeded error is reported. Always finish a change with `lake build`
of its modules.

## Planning and proof workflow

The skeleton comes first. Before a proof round starts, every stage, the headline theorem, and its
composing `Statement`s exist. Freeze or delete code that a coming change will replace before work
builds on it, and test each new statement on one real compiled example before proving it. State
pieces against what the build actually decided instead of quantifying again over choices the
build fixed.

Measure progress by open assumptions of the headline theorem, while commits and line counts come
second. Time each new declaration with `leanq profile` as soon as it proves. A declaration over
about 30 seconds or a `grind` call over a few seconds indicates the code needs reshaping under
`STYLE.md` rule 12 before writing more proof.

### Two-pass proof workflow and cold-reader check

Every non-trivial proof brief separates proof discovery from proof presentation in three steps:

1. Prove green in pass 1, closing the mathematical goals and checking elaboration time with
   `leanq profile`.
2. Refactor for a cold reader in pass 2, applying the readability checklist in `STYLE.md` rule 11
   to replace wide signatures with named input bundles, replace multi-conjunct existentials with
   named outcome structures, move repeated index or state plumbing into shared combinators,
   attach frame-preservation methods to bundles, join branches before shared tails, and remove
   semicolon-chained tactics, raw `▸` casts, and orphaned local names.
3. Run a cold-reader check for substantive proof merges, where a read-only second agent reads the
   diff and checks whether each theorem's claim and soundness argument are legible from its doc
   comment and input and output bundles alone.

### Staged upstream-first landings

Whenever a cleanup or feature needs a shared bundle or target-generic control-flow or state
combinator, land that upstream interface in its own small prerequisite track before launching
leaf-file tracks. Leaf agents imitate the types they call, so landing upstream bundles first
avoids duplicate rewrites.

### Line-budget accounting

Exclude documented `structure` declarations and `/-- ... -/` doc comments from negative
line-budget penalties in readability briefs, or track proof tactic lines separately from
interface and structure lines. Well-factored shared abstractions shrink total subsystem LOC even
when an isolated file temporarily adds structure records.

Program-proof briefs require a contract stating when each fallible function succeeds and a
`WellFormed` specification checked against the external format's document that the producer is
proved to meet. When a feature seems large, ask what a C compiler does, because a feature C
handles routinely is usually a local rewrite with a small proof.

## Agents, documents, and reporting

The following rules govern agent worktrees, autonomous decisions, documentation, and owner
reports.

- Agents work in git worktrees, one branch per deliverable, and merge `main` often. Each brief
  names owned files and a net line budget, which can be negative. Two agents never reshape one
  type at once.
- Commit a green state and report before context runs out. A report names what is proved, what is
  open by exact name, what turned out false, and the files touched.
- An agent denied a permission does not ask another agent to do the edit. The work goes to the
  agent whose brief names the file or to the owner.
- Decide operational questions without asking when the owner is away, and record each decision
  with its reason in `doc/decisions.md` or `doc/decisions/`. The owner's own decisions stay in
  `DECISIONS.md`. Ask the owner only about irreversible changes to the end product, and check
  decision notes first.
- Small measurements on toy programs do not overturn a design the owner approved, and a validation
  check never redoes the work a modular or fast feature exists to avoid.
- A doc is a markdown file in this repository, usually under `doc/`, written in `STYLE.md` prose
  and read cold by a second agent before landing. No external document services. Never edit
  top-level `README.md` or `NEWS`, and never commit or quote `style/rust-reference-sample.texi`.
- The owner has a career in production compilers and Lisp and OCaml metaprogramming, knows some
  logic, and finds Lean's phase distinctions confusing. Before explaining how something works to
  the owner, read the code and cite file and line, mark anything unchecked as unverified, name
  the three objects of an `mp def` precisely as the Lean function `foo`, the Core function
  `foo.core`, and the typed term, and prefer compiler analogies over formal-methods jargon.
