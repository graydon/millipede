# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `550b0ab1` on `main`, `scripts/gate.sh` passes 30/30 checks (including `test-readability`),
`MillipedeLib` + `MillipedeMulti` build cleanly (617 jobs), and `test-rv32` and `test-rv32-exec`
are green. `scripts/loc.sh --breakdown` reports 210,143 compiler LOC (32,750 `Struct/Ifc`, 42,435
`Defs/Code`, 32,336 `ThmStmts`, 102,488 `Proofs`, 48.8% proof lines) against the temporary 220,000
rollout ceiling, 43,440 stdlib LOC, 61,344 examples LOC, and 18,775 test LOC. All six verified
targets (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `riscv32-linux`, `arm64-macos`,
`x86_64-windows`) have all 12/12 three-axiom headline and `CHeadline` theorems pinned in
`Millipede/Tests/Axioms.lean` with zero open claims. All 6 benchmark kernels run within
`1.04x–2.61x` of `gcc -O1`. **All eight of eight compiler directories** (`Millipede/Backend`,
`Millipede/Compile`, `Millipede/Core`, `Millipede/Link`, `Millipede/Meta`, `Millipede/Object`,
`Millipede/Target`, `Millipede/Translate` — 414 files) are ratcheted into `ENFORCED_DIRS` at 0
readability findings, 0 `-- readability-allow: length` escapes, and 100% `lean-fmt` compliance.
Boundary-bundling Passes 1–5 eliminated **136** `-- readability-allow: binders` escapes and `-296`
dead declarations (8-dir total now `104`: `Backend 6`, `Compile 23`, `Core 2`, `Link 20`,
`Meta 50`, `Object 0`, `Target 0`, `Translate 3`). Wave 1 abstraction `Abs-1a-SelOverlay` landed
`Millipede/Backend/SelOverlay.lean` (`-554` net LOC, `-1,000` in `Target/`).

## Active tracks

The following tracks are in flight.

- `Track Abs-1b-ObjectWire` (`899f7ef9`, polishing cold-reader review items on `Object/WireProofs.lean`).
- `Track Abs-1c-TranslateCpsWP` (`6833434d`, `-595` net LOC in `Translate/Sound.lean`, polishing 7
  docstring sentences before merge).
- `Track Abs-2a-LowerSimLimb64` runs on `--mem 24G --cpus 12-23`, adding `LowerSimLimb64.lean`
  (`BitVec 32 × BitVec 32 ≃ BitVec 64` homomorphism + `LowerScalar.binWord_correct` reuse) and
  migrating `LowerSimWide*` + `LowerSimChecked`.
- `Track Abs-3a-OptCfgSim` runs on `--mem 24G --cpus 24-35`, adding `Opt.CfgSim`/`DataflowSim`/
  `LiveRelSim`/`CodeSlice` across `Backend/Pipeline/*` + `Backend/AllocCheck.lean`.
- `Track Abs-3b-SelEffectEnvelope` runs on `--mem 24G --cpus 36-47`, unifying direct calls,
  hidden-return calls, and syscalls across `Backend/SelCall.lean` + `Backend/SelSyscall.lean`.
- `Track Ssh-Stage2-OpenSshInterop` runs on `--mem 24G --cpus 0-11` (stacked on `CLEAN`
  `Ssh-Stage1` `91eebd87`), closing the wire-protocol gaps for live `OpenSSH_10.0p2` `/usr/bin/ssh`
  `exec` and `-tt` PTY interop.

## Live queue

The following work items are queued in priority order.

1. Merge `Abs-1b-ObjectWire` + `Abs-1c-TranslateCpsWP` + `Abs-3a` + `Abs-3b` (`merge-b15`),
   alongside `Ssh-Stage1` + `Ssh-Stage2`.
2. Execute remaining tracks in `doc/plans/proof_abstraction_roadmap.md` (`Abs-2b-LowerSimHoare`,
   `Abs-2c-LabelCheckUnify`, `Abs-2d-CoreFoundations`, `Abs-3c-ParametricLink`,
   `Abs-3d-MachRunAndFixedIsa`, Wave 4 `MemSpanAndRep`/`FreshPhase`/`CtStepCalculus`) in parallel
   with `doc/plans/ssh_abstraction_and_openssh.md` Stages 3–4 (OpenSSH `sftp` interop, codec proof
   compression, and whole-trace `Headline.Holds` SSH/SFTP theorems).
3. Revisit compiler LOC ceiling and next `doc/agents/NEXT.md` items (`CT-Backend`, tighter cost
   bounds) once the abstraction passes bring proof LOC down cleanly.
4. Deferred work includes Nebula in `doc/plans/nebula_evaluation.md`, SIMD in
   `doc/plans/simd.md`, and algebraic crypto proofs in `doc/agents/NEXT.md`.

## Standing crons

Three recurring checks monitor the workspace.

- Hourly watchdog on `0 * * * *` checks for spinning `lean` processes over 45 minutes, duplicate
  `lake` trees, and RAM headroom below 110 GiB, keeping 3 to 4 disjoint tracks active below
  90 GiB.
- Six-hour code-hygiene and proof-readability audit on `0 */6 * * *` last ran at `243fc173`
  (`34d0378f..243fc173`, iter 4, 28 commits): `lean-readability.py --diff` 0 findings,
  `--enforced` (8/8 dirs, 413 files) 0 findings, `lean-code.pl` 0 findings, `test-readability.sh`
  green; all readability and cleanup merges passed independent cold-reader review before landing.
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
