# Millipede

Millipede is a verified compiler for a small, restricted systems language embedded in Lean 4. This
repository starts its rewrite from an empty tree, and nothing from the previous implementation is
carried over except through the documents in `doc/agents/`.

The previous implementation was abandoned because its proof of the compiler's correctness theorem
did not converge. The documents in `doc/agents/` state the design and the rules the rewrite keeps,
written without that implementation's history, and the rewrite follows them.

Read the following documents before writing anything.

| file | contents |
|---|---|
| `doc/agents/DESIGN.md` | the design: the language, the embedding, modules and declarations, the compiler, the correctness theorem, targets, trust, the repository's layout |
| `doc/agents/DECISIONS.md` | the owner's decisions that the rewrite keeps, each with its reason |
| `doc/agents/STYLE.md` | how prose and Lean are written, with rewritten examples |
| `doc/agents/WORKING.md` | the hard rules, the gate, how work is planned and handed to agents |
| `doc/agents/style/` | the style references for prose and for Lean |
| `doc/agents/OWNER_NOTES.md` | the owner's standing instructions on priorities, commits, merges, documents and explanations |
| `doc/agents/WORKLIST.md` | the current plan: the state of main, the stopped and running work by branch, and the queue |

Work in progress is resumed from `WORKLIST.md`. Each unfinished piece is a branch named
`worktree-agent-<id>` with the brief it was given in `doc/agents/briefs/`, and the plans it
belongs to are `doc/agents/OPT_PLAN.md` for the optimiser and `doc/agents/EXTENSIONS_PLAN.md`,
whose "Results for the owner" holds the verdict of each finished piece. A fresh clone must run
`git config core.hooksPath scripts/githooks` so that the pre-commit checks run.

`DESIGN.md` and `DECISIONS.md` are normative, and `STYLE.md` and `WORKING.md` bind every change
from the first commit. The skeleton of the compiler and the statement of its headline theorem come
before any proof work, as `WORKING.md` describes.

`doc/agents/style/rust-reference-sample.texi` is the owner's own manual, marked all rights
reserved. It is excluded from git, so a fresh clone does not have it, and it is never committed or
quoted at length.
