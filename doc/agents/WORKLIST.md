# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `c61e212b` on `main`, `scripts/gate.sh` passes 30/30 checks (including `test-readability`),
`MillipedeLib` + `MillipedeMulti` build cleanly (617 jobs), and `test-rv32` and `test-rv32-exec`
are green. `scripts/loc.sh` reports 138,848 compiler LOC against the 150,000 budget, 43,028
stdlib LOC, 61,316 examples LOC, and 18,270 test LOC. All six verified targets, `x86_64-linux`,
`aarch64-linux`, `riscv64-linux`, `riscv32-linux`, `arm64-macos`, and `x86_64-windows`, have
three-axiom headline and `CHeadline` theorems with zero open claims. `lean-fmt` 4.35.0
(`jcreinhold/lean-fmt`, `line-width = 100` in `lean-fmt.toml`) is installed in `~/.local/bin` and
wired into `.devcontainer/Dockerfile`. `Millipede/Object/` is the first directory ratcheted into
`ENFORCED_DIRS` in `scripts/lib/lean-readability.py` (all 28 files at 0 readability findings, 0
escape hatches, and 0 `lean-fmt` drift).

## Active tracks

The following tracks are in flight across cores `0-59`.

- `Track Readability-W1a-BackendSel` runs on `--mem 32G --cpus 0-11`, refactoring all 16
  `Backend/Sel*.lean` + `SelectKit.lean` files (`934 -> 0` findings + `lean-fmt` + target-generic
  `PatSite`/`BinDoneSite`).
- `Track 1.0-InlineTransitiveAndCrypto` runs on `--mem 32G --cpus 12-23`, adding bounded multi-pass
  intra-module inlining in `Compile/Inline*.lean` and hot helper inlining in
  `Lib/Crypto/{CtA,Blake2s,Sha256}.lean` to close the remaining `sha256` and `blake2s` runtime gap.
- `Track Perf-ElabProfileAndSpeedup` runs on `--mem 32G --cpus 24-35`, implementing
  `Millipede/Meta/` elaboration speedups (`Codec` 3.66x, `Session` 3.08x, `Wg` 2.14x faster so far;
  finishing capped `mp_fast_close` + `SshClient` verification).
- `Track Readability-W2-Translate` runs on `--mem 32G --cpus 36-47`, refactoring
  `Millipede/Translate/*.lean` (`459 -> 0` findings + `lean-fmt`).
- `Track Readability-W4-Link` runs cold-reader fixes on `Millipede/Link/*.lean` (`687 -> 0`
  findings + `lean-fmt`).
- `Track Readability-W2-Core` runs on `--mem 32G --cpus 48-59`, refactoring `Millipede/Core/*.lean`
  (`614 -> 0` findings + `lean-fmt`).
- `Track NEXT-CT-Lower-V2` runs Pass 2b readability cleanup + `lean-fmt` on `Backend/FlatLeakage.lean`,
  `Compile/LowerCt*.lean`, and `Tests/LowerCt.lean`.

## Live queue

The following work items are queued in priority order.

1. Proof readability Wave 1b ports `Target/{X64,A64,RV,RV32,RV64}/` onto `Backend/Sel*` bundles
   and `lean-fmt`, plus pins `a64_macos_{headline,cheadline}` in `Tests/Axioms.lean`.
2. Proof readability Wave 3 introduces shared state, environment, relational, and call-frame
   bundles across `Compile/` (plus remaining `Backend/Pipeline/` files).
3. Proof readability Wave 4 finishes `Meta/` after `Perf-ElabProfileAndSpeedup` lands.
4. Proof readability Wave 5 ratchets each completed directory (`Link`, `Translate`, `Core`,
   `Backend`, `Target`, `Compile`, `Meta`) into `ENFORCED_DIRS` in `scripts/lib/lean-readability.py`.
5. Visibility & stdlib hygiene cleanup from the 12h modularity and 6h readability audits:
   demote internal `public` helpers in `MlKemSpec.lean`, `Backend/Pipeline/Peephole.lean`,
   `Lib/Path.lean`, and `Examples/Ssh/{Session,SshServer}.lean`, and clear the 161 pre-linter
   readability findings in `MlKemSpec.lean` / `Examples/Ssh/Crypto.lean`.
6. Deferred work includes Nebula in `doc/plans/nebula_evaluation.md`, SIMD in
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
