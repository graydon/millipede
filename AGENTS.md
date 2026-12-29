# Millipede

Millipede is a verified compiler for a small, restricted systems language embedded in Lean 4. It
compiles one module at a time to relocatable objects and links them into executables across six
verified targets (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `riscv32-linux`,
`arm64-macos`, and `x86_64-windows`).

Read the following documents before writing code or documentation.

| file | contents |
|---|---|
| `doc/agents/DECISIONS.md` | the owner's normative design decisions, architecture, trust base, and repository layout |
| `doc/agents/STYLE.md` | prose style, Lean readability rules, and checklist |
| `doc/agents/WORKING.md` | hard rules, standing priorities, the gate, proof workflow, and agent rules |
| `doc/agents/style/readable-lean-example.md` | worked before-and-after reference for readable Lean proofs and bundles |
| `doc/agents/WORKLIST.md` | live runbook: state of `main`, active tracks, standing audits, cgroup rules, and queue |
| `doc/agents/NEXT.md` | open compiler, cost, proof-automation, language, and deferred algebraic crypto backlog |

Active and deferred project plans live in `doc/plans/`, and operational rules and feature notes
live in `doc/decisions.md` and `doc/decisions/`. `doc/REFERENCE.md`, `doc/PROOFS.md`, and
`doc/PHASES.md` are human-facing manuals that agents need not load unless editing them. A fresh
clone must run `git config core.hooksPath scripts/githooks` so that the pre-commit checks run.

`DECISIONS.md` is normative, and `STYLE.md` and `WORKING.md` bind every change. Never edit the
top-level `README.md` or `NEWS`, which are written by the owner.

`doc/agents/style/rust-reference-sample.texi` is the owner's own manual, marked all rights
reserved. It is excluded from git, so a fresh clone does not have it, and it is never committed or
quoted at length.
