# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `7e46249b` on `main`, `scripts/gate.sh` passes 30/30 checks (including `test-readability`),
`MillipedeLib` + `MillipedeMulti` build cleanly (617 jobs), and `test-rv32` and `test-rv32-exec`
are green. `scripts/loc.sh --breakdown` reports 171,393 compiler LOC (17,518 `Struct/Ifc`, 41,686
`Defs/Code`, 30,226 `ThmStmts`, 81,829 `Proofs`, 47.8% proof lines) against the temporary 220,000
rollout ceiling, 43,440 stdlib LOC, 61,344 examples LOC, and 18,573 test LOC. All six verified
targets (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `riscv32-linux`, `arm64-macos`,
`x86_64-windows`) have all 12/12 three-axiom headline and `CHeadline` theorems pinned in
`Millipede/Tests/Axioms.lean` with zero open claims. All 6 benchmark kernels run within
`1.04x–2.61x` of `gcc -O1`. Six of eight compiler directories (`Millipede/Backend`,
`Millipede/Core`, `Millipede/Link`, `Millipede/Meta`, `Millipede/Object`, `Millipede/Translate`)
are ratcheted into `ENFORCED_DIRS` at 0 readability findings and 100% `lean-fmt` compliance, along
with all 59 `Millipede/Target/{RV,RV32,RV64}/*.lean` files, `Compile/Borrow*`, and
`Compile/LowerCt*`.

## Active tracks

The following tracks are in flight or queued `CLEAN` for merge.

- `Track Readability-W3a-CompileChecks` is `CLEAN` and queued for merge (`d990ecce`, all 17
  `Compile/` checker/type/label/CT/CCall/events files `0` findings + `lean-fmt` + synced with
  `LowerCt*` and `Link/Fits`).
- `Track Readability-W1b-TargetX64` (`fe95064f`, all 44 `Target/X64/*.lean` files `1578 -> 0`,
  0 escapes, `lean-fmt`) is in cold-reader spot-check (`7a7be6b8`).
- `Track Readability-W1b-TargetA64` runs on `--mem 24G --cpus 36-47`, finishing cold-reader
  fixes on all 22 `Millipede/Target/A64/*.lean` files (`0` findings + `lean-fmt`).
- `Track Readability-W3c-CompileInlineLin` runs on `--mem 24G --cpus 60-71`, finishing
  cold-reader fixes on 23 `Millipede/Compile/{Inline*,Linearize*,Lower,LowerScalar,...}` files.
- `Track Readability-W3d-LowerSimBase` runs on `--mem 24G --cpus 0-11`, refactoring the 15
  lower-level `Millipede/Compile/LowerSim*.lean` files (`0` findings + `lean-fmt`).
- `Track Readability-W3e-LowerSimExpr` runs on `--mem 24G --cpus 48-59`, refactoring the 15
  upper-level `Millipede/Compile/LowerSim*.lean` files (`0` findings + `lean-fmt`).

## Live queue

The following work items are queued in priority order.

1. Merge `W1b-TargetX64`, `W1b-TargetA64`, and `W3a-CompileChecks`, and ratchet `Millipede/Target`
   into `ENFORCED_DIRS` (7/8).
2. Merge `W3c-CompileInlineLin`, `W3d-LowerSimBase`, and `W3e-LowerSimExpr`, and ratchet
   `Millipede/Compile` into `ENFORCED_DIRS` (8/8 compiler directories enforced).
3. Post-8/8 consolidation pass: dead-declaration sweep (removing orphaned helpers like
   `UnOp.conv_word_bits`), cross-directory public-interface bundling (driving
   `-- readability-allow: binders` down near zero), and revisiting the compiler LOC ceiling and
   `<= 3` explicit-premise tightening.
4. Deferred work includes Nebula in `doc/plans/nebula_evaluation.md`, SIMD in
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
- Twelve-hour wall-clock modularity audit on `0 */12 * * *` last ran at `6cd5bcfe`
  (`f68ec89e..6cd5bcfe`): all scripts passed (`modularity`, `ref-guard`, `scan-seeds`, `meta-audit`,
  580 modules audited, 0 findings), 0 whole-program violations, 0 guard weakenings, 0 `Meta/`
  sealing gaps; all 4 low-severity internal-`public` hygiene findings resolved in `72a47888`.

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
