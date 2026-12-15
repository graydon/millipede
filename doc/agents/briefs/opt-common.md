# Rules for the optimiser's agents

Read `doc/agents/OPT_PLAN.md` first. It holds the design and the budgets. Then read:
- `Millipede/Backend/Pipeline.lean`
- `Millipede/Backend/Pipeline/DeadStore.lean`, a proved pass
- `Millipede/Backend/Branch.lean` and `BranchCheck.lean`, a validated pass
- `Millipede/Backend/AllocCheck.lean`
- `Millipede/Compile/LinSyntax.lean`, `LinSem.lean` and `LinTicks.lean`
- `doc/PROOFS.md`'s parts on the backend
- `doc/agents/STYLE.md`, items 8, 11 and 12

Rules:
- **Module-at-a-time.** A pass sees one function and nothing of other functions or modules. Same-module inlining goes through Core's inliner.
- **Ticks.** A pass keeps every tick, or proves that the charged cost is unchanged. The `Ranked` check must still pass.
- **Unproved passes.** An unproved pass is checked by a validator with a soundness theorem. A refusal skips the pass for that function, falling back to its input, and never fails the compile.
- **Measure before and after.** Use `scripts/bench.sh`, the instruction count of ChaCha20's double round, `scripts/build-profile.sh` or `leanq profile` for elaboration time, and the time of `mp emit` on the largest example. Put the numbers in your report and in `doc/decisions/backend.md` (create it if it is missing).
- **Tests.** Add tests that show the pass fires, that it keeps behaviour (`scripts/test-examples.sh` and `quick.sh` run every program), and a seeded bug the validator or proof refuses.
- **Docs.** Document the pass in `doc/PROOFS.md` (theorem names) and briefly in REFERENCE where a user sees it, for example in "Costs" or "Building".
- **The gate.** Build all six targets (Millipede, Millipede.Tests, MillipedeLib, Millipede.Examples, Millipede.Tests.Programs, MillipedeMulti), then run:
  - `scripts/audit.sh`
  - `scripts/test-meta-audit.sh`
  - `scripts/test-generated.sh --update`, alone with nothing else building, and read the diff; Core statements should not change
  - `test-multimodule.sh`
  - `test-examples.sh`
  - `quick.sh`
  - `test-elab-lib.sh`
  - `test-modularity.sh`
- **Commits.** Use `--no-gpg-sign` and never skip hooks. No sorry, axiom, native_decide or bv_decide. Commit green states early, and merge main often, since other optimiser agents edit `Pipeline.lean` beside you. Keep your edits to shared files small.
- **The report.** A few plain lines: what the pass does, how it is trusted, the gains, the costs in build and compile time, and what turned out false.
