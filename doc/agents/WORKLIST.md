# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `be072611` on `main`, `scripts/gate.sh` passes 30/30 checks (including `test-readability`),
`MillipedeLib` + `MillipedeMulti` build cleanly (617 jobs), and `test-rv32` and `test-rv32-exec`
are green. `scripts/loc.sh` reports 150,959 compiler LOC (12,492 `Struct/Ifc`, 39,674 `Defs/Code`,
28,897 `ThmStmts`, 69,763 `Proofs`, 46.3% proof lines), 43,440 stdlib LOC, 61,344 examples LOC,
and 18,277 test LOC. All six verified targets (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`,
`riscv32-linux`, `arm64-macos`, `x86_64-windows`) have all 12/12 three-axiom headline and
`CHeadline` theorems pinned in `Millipede/Tests/Axioms.lean` with zero open claims. All 6
benchmark kernels run within `1.04x–2.61x` of `gcc -O1` (`crc32` `1.04x`, `doubleRound` `1.06x`,
`chachaBlock` `1.14x`, `ctEqBytes` `1.38x`, `sha256` `2.13x`, `blake2s` `2.61x`). Four of eight
compiler directories (`Millipede/Core`, `Millipede/Link`, `Millipede/Object`, `Millipede/Translate`)
are ratcheted into `ENFORCED_DIRS` at 0 readability findings and 100% `lean-fmt` compliance, along
with all 16 `Millipede/Backend/Sel*.lean` + `SelectKit.lean` files.

## Active tracks

The following tracks are in flight or queued `CLEAN` for merge.

- `Track Readability-W3b-CompileBorrow` is `CLEAN` and queued for merge (`b99ce198`, all 17
  `Compile/Borrow*.lean` files `694 -> 0` findings + `lean-fmt`).
- `Track NEXT-CT-Lower-V2` is `CLEAN` and queued for merge (`07ea01fa`, Core-to-Flat leakage-trace
  noninterference, 0 readability findings, 0 escape hatches, `7/7` `lean-fmt`).
- `Track Readability-W1c-BackendRest` runs on `--mem 24G --cpus 0-11`, refactoring all 40 remaining
  `Millipede/Backend/` files (`985 -> 0` findings + `lean-fmt`).
- `Track Readability-W3a-CompileChecks` runs on `--mem 32G --cpus 12-23`, refactoring 17
  `Millipede/Compile/` checker/type/label/CT/CCall/events files (`0` findings + `lean-fmt`).
- `Track Perf-ElabProfileAndSpeedup` runs on `--mem 32G --cpus 24-35`, finishing final verification
  of the 3 Meta soundness fixes on top of the `4.11x` elaboration speedup (`SshClient` `4.96x`,
  `Session` `3.48x`, `Codec` `3.66x`, `Wg` `2.19x`).
- `Track Readability-W1b-TargetA64` runs on `--mem 24G --cpus 36-47`, refactoring
  `Millipede/Target/A64/*.lean` (`0` findings + `lean-fmt` + `SelTarget` bundles).
- `Track Readability-W1b-TargetRV` runs on `--mem 24G --cpus 48-59`, refactoring
  `Millipede/Target/{RV,RV32,RV64}/*.lean` (`0` findings + `lean-fmt` + `SelTarget` bundles).

## Live queue

The following work items are queued in priority order.

1. Proof readability Wave 1b (`Target/X64/*.lean`) and ratcheting `Backend` + `Target` into
   `ENFORCED_DIRS`.
2. Proof readability Wave 3c (remaining `Compile/{Inline*,Lower*,Front}.lean`) and ratcheting
   `Compile` into `ENFORCED_DIRS`.
3. Proof readability Wave 4 (`Millipede/Meta/*.lean`) after `Perf-ElabProfileAndSpeedup` lands,
   and ratcheting `Meta` into `ENFORCED_DIRS` (completing 8/8 compiler directories).
4. Deferred work includes Nebula in `doc/plans/nebula_evaluation.md`, SIMD in
   `doc/plans/simd.md`, and algebraic crypto proofs in `doc/agents/NEXT.md`.

## Standing crons

Three recurring checks monitor the workspace.

- Hourly watchdog on `0 * * * *` checks for spinning `lean` processes over 45 minutes, duplicate
  `lake` trees, and RAM headroom below 110 GiB, keeping 3 to 4 disjoint tracks active below
  90 GiB.
- Six-hour code-hygiene and proof-readability audit on `0 */6 * * *` last ran at `6cd5bcfe`
  (`a6d1c013..6cd5bcfe`) with 0 `lean-code.pl` findings and 0 `lean-readability.py` findings across
  all merges since `a0c3b4b5` (161 pre-linter findings from `MlKemSpec`/`Ssh/Crypto` in `a0c3b4b5`
  queued in item 5).
- Twelve-hour wall-clock modularity audit on `0 */12 * * *` last ran at `6cd5bcfe`
  (`f68ec89e..6cd5bcfe`): all scripts passed (`modularity`, `ref-guard`, `scan-seeds`, `meta-audit`,
  580 modules audited, 0 findings), 0 whole-program violations, 0 guard weakenings, 0 `Meta/`
  sealing gaps; 4 low-severity internal-`public` hygiene findings queued in item 5.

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
