# Documents

This directory holds the documents of Millipede.

## Agent and operational documents

- `agents/` holds the normative design decisions (`DECISIONS.md`), prose and Lean style rules
  (`STYLE.md` and `style/readable-lean-example.md`), hard rules and workflow (`WORKING.md`), the
  live runbook (`WORKLIST.md`), and the open backlog (`NEXT.md`).
- `status.md` summarizes what the headline theorems cover, what works end to end, what the
  examples are tested against, the current library size, and open gaps.
- `claims/` lists the open claims of the library by area, and `scripts/audit.sh` checks that the
  list and the library agree.
- `decisions.md` holds the standing operational rules and residual risks, and `decisions/` holds
  feature notes by area.
- `plans/` holds active and deferred feature and verification plans.

## Human-facing manuals

The following three manuals are written for human readers; agents need not load them into context
unless editing them.

- `REFERENCE.md` is the reference manual of the language.
- `PROOFS.md` is a guide to the compiler's proofs: what each proves, how they fit together, what
  is trusted, and what is open.
- `PHASES.md` follows a program through the phases of Lean and Millipede and explains what
  crosses each boundary.
