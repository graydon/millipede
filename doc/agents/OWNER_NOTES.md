# The owner's standing instructions

This file holds what the owner has told the coding agents in conversation and wants kept, so
that any agent, of any vendor or tool, works the same way. `DECISIONS.md` holds the owner's
decisions about the design. This file holds how the work is done.

## Priorities

- Multi-module programs come first. Every phase of the compiler runs one module at a time:
  elaboration, checks, the Core passes, lowering, the backend, emission, proofs and bounds. A
  caller sees a callee only through its declaration, its signature, contract and bounds. Nothing
  reads another module's body, compiles several modules together or computes across the whole
  program, except the linker and the scan for generic instances. The previous implementation
  failed here, and the owner calls it the most dangerous thing to get wrong. Every pipeline,
  test and proof keeps a case of at least two modules, compiled separately and linked.
- A module hides what it does not export. Declarations are private by default and `public` is
  opt-in, as in Lean's module system. No file or tool makes a module's declarations public
  wholesale.
- Cost bounds are bounds against denial of service, not instruction counts: loose linear upper
  bounds in symbolic input sizes, part of a function's declaration, rounded so that body edits
  rarely change them.
- When a second target needs code, the target-independent part is first moved into `Backend/`
  behind a generic interface, the existing proofs are ported to it, and only then is the new
  target added. No per-target copy of an algorithm or its proof.
- The same rule holds everywhere in the codebase — backends, target OSes, object formats, ISAs,
  passes, per-instruction or per-expression proof cases, stdlib containers, cryptography, and
  sequence/codec algorithms: extract the varying constants, field offsets, types, or lemmas into
  parameters, enums, or shared helpers *before* writing a second copy, and deduplicate and factor
  while working rather than sprawling parallel copies for a later cleanup pass.
- Raise abstraction barriers to higher semantic levels whenever plausible across libraries,
  examples, and compiler proofs: state invariants and theorems over clean domain or algebraic
  models (typed protocol messages, validated paths, IP/CIDR routes, token streams, abstract
  store/frame/register-map/relocation views) rather than concrete byte lists, raw buffer offsets,
  monolithic structs, or low-level list/index encodings, and isolate representation details behind
  small local refinement lemmas.
- The compiler (excluding `Millipede/Lib/` stdlib), proofs included, stays under 150,000 lines of
  code as `scripts/loc.sh` counts them (formatted honestly with `lean-fmt` rather than cramming
  lines), and a clean build under about five minutes. Proofs are factored, lean on automation, and
  state only the facts a theorem needs. Whenever compiler LOC is approaching the 150,000-line
  ceiling, focus effort on line-count reduction anywhere in the compiler — in current work or
  elsewhere — that has room for higher-level abstractions and shorter theorems and proofs.
- Code quality within two times `gcc -O1` is the goal.

## How work is done

- Commit green states continuously, unsigned: `git commit --no-gpg-sign`. Never skip hooks.
- No `sorry`, `axiom`, `native_decide` or `bv_decide`. Never weaken a theorem to make work
  land; a narrowing goes to the owner.
- Lean modules run compiled, through `precompileModules`, not in the interpreter. Proofs use
  kernel reduction, and tests use compiled evaluation.
- When the owner is away, do not stop to ask. Decide, and record each decision with its reason
  in `doc/decisions.md` or the matching file of `doc/decisions/`. The owner's own decisions stay
  in `DECISIONS.md`.
- Merge a branch only after the full gate is green on the merged tree: `scripts/gate.sh`, which
  builds the library and tests and runs every `scripts/test-*.sh` and the audit, together with
  `lake build MillipedeLib MillipedeMulti`. When a merge changes generated statements, run
  `scripts/test-generated.sh --update` with nothing else building, read the lines it removes, and
  commit `scripts/meta/generated.txt` with the merge.
- Every six hours of active work, audit recent merges for whole-program operations, with
  `scripts/test-modularity.sh` and a reviewer reading the substantive merges. Fix real
  whole-program code; record routes that need deliberate sabotage as residual risks in
  `doc/decisions.md`.

## Documents

- A "doc" means a markdown file in this repository, usually under `doc/`, written in the style
  of `STYLE.md`. No external document services.
- The top-level `README.md` and `NEWS` are written by the owner and are never edited by an
  agent.
- `style/rust-reference-sample.texi` is the owner's manual, all rights reserved, never committed
  or quoted at length.

## Explaining to the owner

The owner has a career in production compilers and Lisp and OCaml metaprogramming, knows some
logic, and finds Lean's phase distinctions confusing. Before explaining how something works,
read the code and cite file and line, mark anything not checked as unverified, name the three
objects of an `mp def` precisely (the Lean function `foo`, the Core function `foo.core`, and the
typed term), and prefer compiler analogies. Reports are short and plain, as `STYLE.md`'s
"Reports to the owner" says.

## Guards in this repository

- `scripts/githooks/pre-commit` runs on every commit once `git config core.hooksPath
  scripts/githooks` is set, which a fresh clone must do again. It runs the modularity checks of
  `scripts/precommit-modularity.sh` and the scanner `scripts/lib/lean-code.pl` on changed files.
- `scripts/lib/commit-guard.sh` is a further check that Claude Code runs before its commands,
  through `.claude/settings.json`. It refuses commands that skip hooks or change the hooks path,
  and edits of guard files by `sed` or here-documents. Another tool does not run it, so an agent
  in another tool keeps those rules by hand.
- Agents work in git worktrees, one branch each, and merge main often.
