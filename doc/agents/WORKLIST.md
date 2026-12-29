# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `22957797` on `main`, `scripts/gate.sh` passes 29/29 checks and `test-rv32` and
`test-rv32-exec` are green. `scripts/loc.sh` reports 136,476 compiler LOC against the 150,000
budget, 40,834 stdlib LOC, 60,838 examples LOC, and 17,852 test LOC. All six verified targets,
`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `riscv32-linux`, `arm64-macos`, and
`x86_64-windows`, have three-axiom headline and `CHeadline` theorems with zero open claims.

## Active tracks

The following tracks are in flight or in the merge queue.

- `Track 1.0-TranslateSoundAbstractions` is in the merge gate, compacting `Translate/Sound.lean`
  and `SoundScalar.lean` with a budget of `-500` compiler LOC.
- `Track 1.0-SshMlKemRefinement` is queued for merge, lifting FIPS 203 `MlKemSpec` into SSH
  hybrid KEX in `Examples/Ssh/Crypto.lean` and `Theorems.lean`.
- `Track NEXT-CT-Lower-V2` runs on `--mem 32G --cpus 48-59`, compacting Core-to-Flat
  leakage-trace noninterference in `Backend/FlatLeakage.lean`, `Compile/LowerCt*.lean`, and
  `Tests/LowerCt.lean` from checkpoint `717599fb` to at most 3,000 LOC.
- `Track Hygiene-Iter13` runs on `--mem 32G --cpus 24-35`, cleaning `Lib/Crypto/MlKem{,Spec}.lean`,
  `MlDsa.decompose_u64`, `scripts/{a64,rv64,x64}` fuzz generators, and three dead private
  theorems.
- `Track 1.0-CodegenAllocAndLoopOpt` runs on `--mem 32G --cpus 12-23`, closing the `sha256` and
  `blake2s` runtime gap against `gcc -O1` in `Backend/Alloc.lean` and `Backend/Pipeline/`.
- `Track 1.0-StdlibFmt` runs stdlib formatting and hex library work in `Millipede/Lib/`.
- `Track Readability-W0-Linter` adds `scripts/lib/lean-readability.py` in diff-only pre-commit
  and audit mode.
- `Track Readability-W0-Pilot` lands selection control-flow combinators in `Backend/SelRuns.lean`
  and migrates `Target/X64/SelOk{Bin,Div}.lean`.

## Live queue

The following work items are queued in priority order.

1. Proof readability Wave 1 lands shared selection bundles in `Backend/` and ports target
   selection proofs across `Target/{X64,A64,RV,RV32,RV64}/`.
2. Proof readability Wave 2 bundles ambient evaluation contexts and soundness outcomes in `Core/`
   and `Translate/`.
3. Proof readability Wave 3 introduces shared state, environment, relational, and call-frame
   bundles across `Compile/`.
4. Proof readability Wave 4 bundles linking and placement premises in `Link/` and cleans up wide
   signatures in `Meta/` and `Object/`.
5. Proof readability Wave 5 adds each completed directory to the directory-wide enforced list in
   `scripts/lib/lean-readability.py`.
6. Human-manual refresh updates `doc/REFERENCE.md`, `doc/PROOFS.md`, and `doc/PHASES.md` to the
   six-target, three-axiom baseline and removes references to removed examples.
7. Remaining `Examples/Ssh/` iter 13 hygiene runs after `SshMlKemRefinement` lands, naming
   remaining protocol constants and splitting long `mp prove` blocks in `Examples/Ssh/Transport.lean`.
8. Deferred work includes Nebula in `doc/plans/nebula_evaluation.md`, SIMD in
   `doc/plans/simd.md`, and algebraic crypto proofs in `doc/agents/NEXT.md`.

## Standing crons

Three recurring checks monitor the workspace.

- Hourly watchdog on `0 * * * *` checks for spinning `lean` processes over 45 minutes, duplicate
  `lake` trees, and RAM headroom below 110 GiB, keeping 3 to 4 disjoint tracks active below
  90 GiB.
- Six-hour code-hygiene audit on `0 */6 * * *` last ran at `a6d1c013` with zero `lean-code.pl`
  findings; remaining items live in `Track Hygiene-Iter13` and queue item 7.
- Twelve-hour wall-clock modularity audit on `0 */12 * * *`, matching the six-hour active-work
  cadence, last ran clean at `f68ec89e` across `test-modularity.sh`, `test-ref-guard.sh`,
  `test-scan-seeds.sh`, `test-meta-audit.sh`, `precommit-modularity.sh`, and independent diff
  review.

## Resource cap and merges

The devcontainer runs inside `agents.slice` with a 120 GiB hard cap and zero swap on a 72-core,
188 GiB host. Heavy builds, tests, and language servers run under `/run/agent-cgroup/agents`, a
108 GiB pool with `memory.swap.max = 0` and `pids.max = 4096`, via `scripts/agent/cg-run`. Run
worker tracks with `scripts/agent/cg-run --name <track> --mem 32G --cpus <slice> -- ...` on
disjoint 10 to 12 core slices. `scripts/gate.sh` at 72G, `scripts/quick.sh` at 32G, and
`scripts/agent/leanq` at 12G wrap themselves automatically, and `scripts/agent/cg-run --status`
shows live usage.

To merge from a clean merge worktree, run `git merge --no-ff --no-edit --no-gpg-sign <branches>`,
verify `! git grep -nE '^(<<<<<<<|=======|>>>>>>>)' -- . ':!scripts/test-*'`, run
`scripts/gate.sh` and `lake build MillipedeLib MillipedeMulti`, fast-forward `main`, and sync
warm `.lake`.
