# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `f5732fd4` on `main`, `scripts/gate.sh` passes 30/30 checks (including `test-readability`),
`MillipedeLib` + `MillipedeMulti` build cleanly (617 jobs), and `test-rv32` and `test-rv32-exec`
are green. `scripts/loc.sh` reports 136,833 compiler LOC against the 150,000 budget, 43,028
stdlib LOC, 61,759 examples LOC, and 18,270 test LOC. All six verified targets, `x86_64-linux`,
`aarch64-linux`, `riscv64-linux`, `riscv32-linux`, `arm64-macos`, and `x86_64-windows`, have
three-axiom headline and `CHeadline` theorems with zero open claims. `lean-fmt` 4.35.0
(`jcreinhold/lean-fmt`, `line-width = 100` in `lean-fmt.toml`) is installed in `~/.local/bin` and
wired into `.devcontainer/Dockerfile`, rolling out directory by directory alongside the readability
waves whenever LOC headroom allows (never blocking merges).

## Active tracks

The following tracks are in flight or queued for merge.

- `Track Hygiene-Iter13-Ssh` is queued for merge (`fc8fb192`, `-326` LOC, 0 warnings, 0 readability
  findings, SSH E2E pass).
- `Track Readability-W1a-BackendSel` runs on `--mem 32G --cpus 0-11`, refactoring all 16
  `Backend/Sel*.lean` + `SelectKit.lean` files (`934 -> 0` findings + `lean-fmt` + target-generic
  `PatSite`/`BinDoneSite`).
- `Track 1.0-InlineTransitiveAndCrypto` runs on `--mem 32G --cpus 12-23`, adding bounded multi-pass
  intra-module inlining in `Compile/Inline*.lean` and hot helper inlining in
  `Lib/Crypto/{CtA,Blake2s,Sha256}.lean` to close the remaining `sha256` and `blake2s` runtime gap.
- `Track Perf-ElabProfileAndSpeedup` runs on `--mem 32G --cpus 24-35`, implementing
  `Millipede/Meta/` elaboration speedups (specialized `O(k)` VC splitter, pre-`grind` cheap closer,
  eliminating cross-`mp def` async snapshot blocking).
- `Track Readability-W4-Object` runs cold-reader polish + `lean-fmt` on `Millipede/Object/*.lean`.
- `Track Readability-W4-Link` runs on `--mem 32G --cpus 36-47`, refactoring `Millipede/Link/*.lean`
  (`687 -> 0` findings + `lean-fmt`).
- `Track NEXT-CT-Lower-V2` runs on `--mem 32G --cpus 48-59`, exposing shared `LowerSim*` helpers
  and running Pass 2 readability cleanup across `Backend/FlatLeakage.lean`, `Compile/LowerCt*.lean`,
  and `Tests/LowerCt.lean`.

## Live queue

The following work items are queued in priority order.

1. Proof readability Wave 1 lands shared selection bundles in `Backend/` (hoisting `PatSite` /
   `BinDoneSite`) and ports target selection proofs across `Target/{X64,A64,RV,RV32,RV64}/`, plus
   pins `a64_macos_{headline,cheadline}` in `Tests/Axioms.lean`.
2. Transitive inlining in `Compile/Inline.lean` and crypto helper inlining in
   `Lib/Crypto/{CtA,Blake2s}.lean` to close the remaining `sha256` and `blake2s` runtime gap.
3. Proof readability Wave 2 bundles ambient evaluation contexts and soundness outcomes in `Core/`
   and `Translate/`.
4. Proof readability Wave 3 introduces shared state, environment, relational, and call-frame
   bundles across `Compile/`.
5. Proof readability Wave 4 finishes `Link/` and `Meta/` after `Object/` lands.
6. Proof readability Wave 5 adds each completed directory to `ENFORCED_DIRS` in
   `scripts/lib/lean-readability.py`.
7. Deferred work includes Nebula in `doc/plans/nebula_evaluation.md`, SIMD in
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
