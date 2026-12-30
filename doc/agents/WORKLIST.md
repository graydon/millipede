# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `13a76a2a` on `main`, `scripts/gate.sh` passes 30/30 checks (including `test-readability`,
`test-meta-audit`, and live `OpenSSH_10.0p2` `ssh` exec & `-tt` PTY interop in `test-examples`),
`MillipedeLib` + `MillipedeMulti` build cleanly (619 jobs), and `test-rv32` and `test-rv32-exec`
are green. `scripts/loc.sh --breakdown` reports **199,895** compiler breakdown LOC (**200,030**
total: 29,971 `Struct/Ifc`, 43,119 `Defs/Code`, 30,940 `ThmStmts`, **95,865** `Proofs`, 48.0%
proof lines — down **`-10,109` net LOC** from the 8/8 enforcement peak `210,139`) against the
temporary 220,000 rollout ceiling, 43,440 stdlib LOC, 63,563 examples LOC, and 18,777 test LOC.
All six verified targets (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `riscv32-linux`,
`arm64-macos`, `x86_64-windows`) have all 12/12 three-axiom headline and `CHeadline` theorems
pinned in `Millipede/Tests/Axioms.lean` with zero open claims. All 6 benchmark kernels run within
`1.04x–2.61x` of `gcc -O1`. **All eight of eight compiler directories** (`Millipede/Backend`,
`Millipede/Compile`, `Millipede/Core`, `Millipede/Link`, `Millipede/Meta`, `Millipede/Object`,
`Millipede/Target`, `Millipede/Translate` — 421 files) are ratcheted into `ENFORCED_DIRS` at 0
readability findings, 0 `-- readability-allow: length` escapes, and 100% `lean-fmt` compliance.
Fourteen abstraction/SSH tracks have landed (`SelOverlay`, `Object/WireProofs`, `Translate/Sound`
`CpsWP`, `Opt.CfgSim`/`CodeSlice`, `SelCall`/`SelSyscall` `EffectEnvelope`, `LabelCheck`
unification, `Core/SemProofs`+`CostSizedProofs`, `LowerSimLimb64`, `ParametricLink`+`MacosProofs`,
`MachRun`+`WindowsProofs`, `FixedIsa`+`ReactorMem`, `CompileCoreConsumers`+`CCallProof`
`ParamStepSpec`, `MemSpan`+`CounterRep`, `LowerSimHoare` `FlatSpec`, and `Ssh-Stage1+2` submodule
split + verified OpenSSH `chacha20-poly1305@openssh.com` AEAD + live `OpenSSH_10.0p2` `ssh` exec
and `-tt` PTY interop).

## Active tracks

The following six strictly file-disjoint tracks are in flight across all 72 cores.

- `Track Ssh-Stage3-OpenSshSftp` runs on `--mem 24G --cpus 0-11`, implementing live `OpenSSH_10.0p2`
  `/usr/bin/sftp` batch interop (`FXP_REALPATH`, jail-relative path canonicalization, multi-entry
  `getdents64` `READDIR`, SFTP byte-stream reassembly, `REMOVE`/`MKDIR`/`RMDIR`/`RENAME`).
- `Track R2-1-IFlowRelProduct` runs on `--mem 24G --cpus 12-23`, unifying `LabelSound{State,Run,
  Lock,Fn}` + `CtSound` (`11,077` LOC) via a relational information-flow & CT product calculus.
- `Track Abs-3c2-WindowsOntoParametricLink` runs on `--mem 28G --cpus 24-35`, migrating Windows PE
  (`Target/X64/Windows{PeLink,Flat,Program,Headline}.lean`) onto `LinkFormat` + `ServiceCallsSpec`.
- `Track Abs-4b-FreshPhase` runs on `--mem 24G --cpus 36-47`, introducing composable `FreshPhase`
  monadic simulation combinators across `LowerSim{Fresh,Place,CallArgs,Call,FnEntry,Fn,Build,Let,
  Assign,Switch,Match,ControlProofs,Copy,Alloc}.lean`.
- `Track Abs-3d3-X64SelOkMachRun` runs on `--mem 24G --cpus 48-59`, lifting `Target/X64/SelOk*`
  (`6,961` raw lines) onto `Backend/MachRun.lean`.
- `Track Abs-4c-CtStepCalculus` runs on `--mem 24G --cpus 60-71`, building a relational `CtStep`
  Hoare calculus for `Compile/LowerCtExpr.lean` (`8,292` lines).

## Live queue

The following work items are queued in priority order.

1. Land Waves 3–4 (`Abs-3c2`, `Abs-3d3`, `Abs-4b`, `Abs-4c`), `R2-1`, and `Ssh-Stage3` (`sftp`).
2. Execute `Ssh-Stage4` (codec proof compression ~4–6.5k LOC + whole-trace `Headline.Holds` SSH/SFTP
   theorems in `Millipede/Examples/Ssh/Theorems.lean`).
3. Execute Round 2 tracks `R2-2` through `R2-10` in `doc/plans/proof_abstraction_roadmap.md`
   (estimated additional `-10k to -16k` code LOC on top of `R2-1` and Waves 1–4).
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
