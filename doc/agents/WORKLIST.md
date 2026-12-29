# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `c0132fe0` on `main`, `scripts/gate.sh` passes 30/30 checks (including `test-readability`),
`MillipedeLib` + `MillipedeMulti` build cleanly (617 jobs), and `test-rv32` and `test-rv32-exec`
are green. `scripts/loc.sh --breakdown` reports 191,764 compiler LOC (24,832 `Struct/Ifc`, 42,515
`Defs/Code`, 30,209 `ThmStmts`, 94,074 `Proofs`, 49.1% proof lines) against the temporary 220,000
rollout ceiling, 43,440 stdlib LOC, 61,344 examples LOC, and 18,573 test LOC. All six verified
targets (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `riscv32-linux`, `arm64-macos`,
`x86_64-windows`) have all 12/12 three-axiom headline and `CHeadline` theorems pinned in
`Millipede/Tests/Axioms.lean` with zero open claims. All 6 benchmark kernels run within
`1.04x–2.61x` of `gcc -O1`. Seven of eight compiler directories (`Millipede/Backend`,
`Millipede/Core`, `Millipede/Link`, `Millipede/Meta`, `Millipede/Object`, `Millipede/Target`,
`Millipede/Translate`) are ratcheted into `ENFORCED_DIRS` at 0 readability findings and 100%
`lean-fmt` compliance (including all 125 `Target/` files with 0 `-- readability-allow` escapes),
plus 62 of 92 files in `Millipede/Compile/` (`Borrow*`, `LowerCt*`, `CCall*`, `Check`, `CtSound`,
`Events`, `Label*`, `TypeSound*`, `Inline*`, `Linearize*`, `Lower`, `LowerScalar`, etc.).

## Active tracks

The following tracks are in flight.

- `Track Readability-W3d-LowerSimBase` runs on `--mem 24G --cpus 0-11`, refactoring the 15
  lower-level `Millipede/Compile/LowerSim*.lean` files (`0` findings + `lean-fmt`).
- `Track Readability-W3e-LowerSimExpr` runs on `--mem 24G --cpus 48-59`, refactoring the 15
  upper-level `Millipede/Compile/LowerSim*.lean` files (`0` findings + `lean-fmt`).
- `Track Cleanup-Pass1-DeadAndInternal` runs on `--mem 24G --cpus 12-23`, removing the 36 strictly
  dead compiler-internal declarations across `Backend`/`Core`/`Link`/`Meta`/`Object` (including
  `UnOp.conv_word_bits`) and bundling all 17 same-directory `-- readability-allow: binders` APIs.

## Live queue

The following work items are queued in priority order.

1. Merge `W3d-LowerSimBase` and `W3e-LowerSimExpr` and ratchet `Millipede/Compile` into
   `ENFORCED_DIRS` (8/8 compiler directories enforced).
2. Post-8/8 boundary bundling & dead-code passes: `Link -> Target` (30 allows),
   `Backend -> Target` (29 allows), `Core/Meta/Translate` remaining boundary clusters, dead-code
   sweep across `Target/` and `Compile/`, and revisiting the compiler LOC ceiling and `<= 3`
   explicit-premise tightening.
3. Deferred work includes Nebula in `doc/plans/nebula_evaluation.md`, SIMD in
   `doc/plans/simd.md`, and algebraic crypto proofs in `doc/agents/NEXT.md`.

## Standing crons

Three recurring checks monitor the workspace.

- Hourly watchdog on `0 * * * *` checks for spinning `lean` processes over 45 minutes, duplicate
  `lake` trees, and RAM headroom below 110 GiB, keeping 3 to 4 disjoint tracks active below
  90 GiB.
- Six-hour code-hygiene and proof-readability audit on `0 */6 * * *` last ran at `4b3ae369`
  (`6cd5bcfe..4b3ae369`, iter 2): `lean-readability.py --diff` 0 findings, `lean-code.pl` 0
  findings, `test-readability.sh` green; all readability, Meta speedup, and LowerCt merges in the
  range passed independent cold-reader / soundness reviews before landing.
- Twelve-hour wall-clock modularity audit on `0 */12 * * *` last ran at `6d3805a6`
  (`6cd5bcfe..6d3805a6`, iter 3): all scripts passed (`modularity: ok`, `ref-guard: ok`,
  `scan-seeds: ok` 10/10, `test-meta-audit: ok`, 587 modules audited, 0 findings); independent
  review of `78` commits (`379` files, including `1.0-InlineTransitiveAndCrypto`,
  `Perf-ElabProfileAndSpeedup`, `NEXT-CT-Lower-V2`, and all 7 readability waves) confirmed 0
  whole-program violations, 0 Meta sealing gaps, 0 guard weakenings (`ENFORCED_DIRS` ratcheted
  `0/8 -> 7/8`), and 1 minor internal-`public` hygiene item (`Backend/Pipeline/LicmCheck.lean:279`
  `dstOf_isSome_labelOf`, queued to narrow to `private`).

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
