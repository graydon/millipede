# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `4b3ae369` on `main`, `scripts/gate.sh` passes 30/30 checks (including `test-readability`),
`MillipedeLib` + `MillipedeMulti` build cleanly (617 jobs), and `test-rv32` and `test-rv32-exec`
are green. `scripts/loc.sh --breakdown` reports 164,445 compiler LOC (15,406 `Struct/Ifc`, 40,492
`Defs/Code`, 30,261 `ThmStmts`, 78,152 `Proofs`, 47.6% proof lines), 43,440 stdlib LOC, 61,344
examples LOC, and 18,573 test LOC. All six verified targets (`x86_64-linux`, `aarch64-linux`,
`riscv64-linux`, `riscv32-linux`, `arm64-macos`, `x86_64-windows`) have all 12/12 three-axiom
headline and `CHeadline` theorems pinned in `Millipede/Tests/Axioms.lean` with zero open claims.
All 6 benchmark kernels run within `1.04x–2.61x` of `gcc -O1` (`crc32` `1.04x`, `doubleRound`
`1.06x`, `chachaBlock` `1.14x`, `ctEqBytes` `1.38x`, `sha256` `2.13x`, `blake2s` `2.61x`).
`Perf-ElabProfileAndSpeedup` landed with a `4.29x` combined elaboration speedup on the critical
path (`SshClient` `19m30s -> 3m36s = 5.40x`, `Session` `8m38s -> 2m20s = 3.70x`, `Codec`
`4m53s -> 1m22s = 3.59x`, `Wg` `1m19s -> 42s = 1.88x`, `test-elab-time` `Line` `28.6s -> 16.5s`).
`NEXT-CT-Lower-V2` (Core-to-Flat leakage-trace noninterference, `lowerFn_ct_sound`, 0 findings,
`lean-fmt`) and `Readability-W3b-CompileBorrow` (all 17 `Compile/Borrow*.lean` files, `694 -> 0`,
`lean-fmt`) also landed. Four of eight compiler directories (`Millipede/Core`, `Millipede/Link`,
`Millipede/Object`, `Millipede/Translate`) are ratcheted into `ENFORCED_DIRS` at 0 readability
findings and 100% `lean-fmt` compliance, along with `Backend/Sel*`, `Compile/Borrow*`, and
`Compile/LowerCt*`.

## Active tracks

The following tracks are in flight.

- `Track Readability-W1c-BackendRest` runs on `--mem 32G --cpus 0-11`, finishing post-merge
  verification of all 40 remaining `Millipede/Backend/` files (`985 -> 0` findings + `lean-fmt`)
  on top of `6970a8ad`.
- `Track Readability-W3a-CompileChecks` runs on `--mem 24G --cpus 12-23`, applying cold-reader
  fixes across 17 `Millipede/Compile/` checker/type/label/CT/CCall/events files (`0` findings +
  `lean-fmt`).
- `Track Readability-W1b-TargetX64` runs on `--mem 24G --cpus 12-23`, refactoring all 44
  `Millipede/Target/X64/*.lean` files (`0` findings + `lean-fmt` + `SelTarget` bundles).
- `Track Readability-W4-Meta` runs on `--mem 28G --cpus 24-35`, refactoring all `Millipede/Meta/`
  files (`172 -> 0` findings + `lean-fmt` + `test-meta-audit` + `test-generated`).
- `Track Readability-W1b-TargetA64` runs on `--mem 24G --cpus 36-47`, refactoring all 22
  `Millipede/Target/A64/*.lean` files (`0` findings + `lean-fmt` + `SelTarget` bundles).
- `Track Readability-W1b-TargetRV` runs on `--mem 24G --cpus 48-59`, finishing final verification
  of all 59 `Millipede/Target/{RV,RV32,RV64}/*.lean` files (`352 -> 0` + `lean-fmt` + `SelTarget`
  bundles).

## Live queue

The following work items are queued in priority order.

1. Merge `Readability-W1c-BackendRest` and ratchet `Millipede/Backend` into `ENFORCED_DIRS` (5/8).
2. Merge `Readability-W1b-Target{X64,A64,RV}` and ratchet `Millipede/Target` into `ENFORCED_DIRS`
   (6/8).
3. Proof readability Wave 3c/3d (remaining 53 `Compile/{Inline*,Linearize*,Lower*,LowerSim*,...}`
   files, split into Inline/Linearize/Front and `LowerSim*`), merge with `W3a-CompileChecks`, and
   ratchet `Millipede/Compile` into `ENFORCED_DIRS` (7/8).
4. Merge `Readability-W4-Meta` and ratchet `Millipede/Meta` into `ENFORCED_DIRS` (8/8 compiler
   directories enforced).
5. Deferred work includes Nebula in `doc/plans/nebula_evaluation.md`, SIMD in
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
