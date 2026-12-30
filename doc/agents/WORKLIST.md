# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `5c87d852` on `main`, `scripts/gate.sh` passes 30/30 checks (including `test-readability`,
`test-meta-audit` across 612 modules, and bidirectional live `OpenSSH_10.0p2` interop in
`test-examples` / `scripts/examples/ssh/run.sh`: all 16/16 checks passing, covering `/usr/bin/ssh`
exec & `-tt` PTY, `/usr/bin/sftp` jail-confined batch/traversal/symlink-escape, AND
`sshClient.run -> /usr/sbin/sshd` `--exec`, `--shell` PTY, `internal-sftp` v3 roundtrip, and
pre-auth host-key mismatch rejection `rc=1, accepted=3`), `MillipedeLib` + `MillipedeMulti`
build cleanly (619 jobs), and `test-rv32` and `test-rv32-exec` are green.
`scripts/loc.sh --breakdown` reports **174,838** compiler breakdown LOC (**174,973** total:
22,118 `Struct/Ifc`, 43,944 `Defs/Code`, 29,020 `ThmStmts`, **79,756** `Proofs`, 45.6% proof
lines — down **`-35,166` net LOC** from the 8/8 enforcement peak `210,139`, with `Compile` down
below 70k to `69,720` `-20.2%`, `Target` down `-36.9%` to `23,934`, `Struct/Ifc` down `-32.1%`,
and `Proofs` broken below 80k, down `-22,857` lines) against the temporary 220,000 rollout
ceiling, 46,533 stdlib LOC, 67,130 examples LOC, and 18,777 test LOC. All six verified targets
(`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `riscv32-linux`, `arm64-macos`,
`x86_64-windows`) share the unified `LinkFormat` / `ImportLoadedLink` / `ServiceCallsSpec`
parametric link stack and have all 12/12 three-axiom headline and `CHeadline` theorems pinned in
`Millipede/Tests/Axioms.lean` with zero open claims. All 6 benchmark kernels run within
`1.04x–2.61x` of `gcc -O1`. **All eight of eight compiler directories** (`Millipede/Backend`,
`Millipede/Compile`, `Millipede/Core`, `Millipede/Link`, `Millipede/Meta`, `Millipede/Object`,
`Millipede/Target`, `Millipede/Translate`) are ratcheted into `ENFORCED_DIRS` at 0 readability
findings, `102` total `-- readability-allow` escapes (`0` `length`), and 100% `lean-fmt`
compliance. All 4 original abstraction waves, all 10/10 Round 2 tracks, **9 of 10 Round 3
tracks** (`R3-1`..`R3-4`, `R3-6`..`R3-10`), Wave L tracks `L1` (`Sha3.ShakeState` + `MlDsa`
dedup), `L2` (verified constant-time streaming `Sha512.hash3` + `Ed25519` dedup), `L4`
(`Io.StdioLoop` + `ReactorHeadline` + `Lz4.emitSlice`, `live-lz4` 60/60 mutations), and `L5`
(`Examples/Gzip` bit-stream kit + `gunzipStep` `760L -> 39L`, `605 -> 0` findings, `gzipcorpus.py`
40/40 mutations), and **SSH Stages 1–5** (submodule split, bidirectional live `OpenSSH_10.0p2`
`ssh` / `sftp` / `sshd` interop, `WireCodec.lean` codec compression, and non-vacuous whole-trace
`Headline.Holds` server confinement theorems) have landed.

## Active tracks

The following tracks are in flight across disjoint CPU slices:

- `Track Linter-Hardening` launching on `--mem 16G --cpus 0-11`, hardening
  `scripts/lib/lean-readability.py` and `scripts/test-readability.sh` against cold-reader-caught
  bypass patterns (including Rule 13 `requires`/`ensures` <= 4 conjuncts and `mp prove` checks).
- `Track L6-WgNoiseStepAndPeerMon` (cold-reader polish) + `Track L9-LibContainersAndSys` run on
  `--mem 24G --cpus 12-23`.
- `Track R3-5-LowerCtPairedFunctor` (Wave 3C capstone — final Round 3 track!) runs on
  `--mem 24G --cpus 24-35`, unifying `LowerCt{Expr,Base,Step,Atoms}.lean` + `LowerCt.lean`.
- `Track L3-CodecStickyAndTextCodecs` (cold-reader polish) + `Track L8-CryptoBlockLoopAndHygiene`
  run on `--mem 24G --cpus 36-47`.
- `Track L7-MlKemLoopSplitAndNttCrt` runs on `--mem 24G --cpus 48-59`, eliminating 1.2M-heartbeat
  spikes and refactoring `Lib/Crypto/{MlKemNtt,MlKemSpec,MlKem}.lean` (`162` findings -> 0).
- `Track Ssh-Stage6` runs on `--mem 24G --cpus 60-71`: SSH contract & proof readability pass
  (`requires`/`ensures` <= 4 conjuncts via named domain invariants across
  `Millipede/Examples/Ssh/*.lean`, 0 readability findings) + non-vacuous client-side whole-trace
  `Headline.Holds` security theorems in `Millipede/Examples/Ssh/Theorems.lean`.

## Live queue

The following work items are queued in priority order.

1. Finish `R3-5` (`LowerCt` capstone -> 10/10 Round 3 complete!) and Wave L (`L3`–`L7`, then `L8`
   remaining `Lib/Crypto/*` and `L9` remaining `Lib/*` containers/sys).
2. Execute `Ssh-Stage6` (SSH contract/proof readability pass capping `requires`/`ensures` at <= 4
   conjuncts via named domain invariants + client-side whole-trace `Headline.Holds` security
   theorems).
3. Harden `scripts/lib/lean-readability.py` against cold-reader-caught bypass patterns
   (`stale-escape`/`orphan-escape`, `:= fun ... => by`, `_split_theorem` `let`/`match`,
   `theorem ... where`, pure-conjunction `multi-exists`, `have`/`let`/`fun` destructure,
   `⟨_, _, _, _⟩` wildcards, `requires`/`ensures` > 4 conjuncts, `mp prove` length/semicolons,
   and phased `--diff` checks) at zero regressions on `main`.
4. Run Round 4 deep compiler abstraction survey on the post-`R3-5` (~171k LOC) compiler tree
   (including `Meta/` AST-walker/proof-builder factoring and remaining `Compile`/`Backend`/
   `Target`/`Link` opportunities).
5. Deferred work includes Nebula in `doc/plans/nebula_evaluation.md`, SIMD in
   `doc/plans/simd.md`, and algebraic crypto proofs in `doc/agents/NEXT.md`.

## Standing crons

Three recurring checks monitor the workspace.

- Hourly watchdog on `0 * * * *` checks for spinning `lean` processes over 45 minutes, duplicate
  `lake` trees, and RAM headroom below 110 GiB, keeping 3 to 4 disjoint tracks active below
  90 GiB.
- Six-hour code-hygiene and proof-readability audit on `0 */6 * * *` last ran at `0f3222bd`
  (`70d640ad..0f3222bd`, iter 7, 47 commits across 10 merges `merge-b29`..`merge-b38` covering
  `R3-1`..`R3-4`, `R3-6`..`R3-10`, `L1`, `L2`, `Ssh-Stage4`, and `Ssh-Stage5`):
  `lean-readability.py --diff` 0 findings, `--enforced` (8/8 dirs) 0 findings, `lean-code.pl` 0
  findings, `test-readability.sh` green, zero ad-hoc proof `▸` casts added (the 11 `▸` lines in
  `Link/{CoreChain,Realise}.lean` are dependent `hbits` width-transport definitions consolidated by
  `R3-10`); total `-- readability-allow` across 8 compiler dirs dropped `104 -> 102` (`Backend 6`,
  `Compile 23`, `Core 2`, `Link 18`, `Meta 50`, `Object 0`, `Target 0`, `Translate 3`; `0` `length`
  allows, `0` stale/orphan allows); all 10 merges passed independent cold-reader/security review
  before landing, and linter hardening (including Rule 13 `requires`/`ensures` <= 4 conjuncts) is
  queued right after `R3-5`.
- Twelve-hour wall-clock modularity audit on `0 */12 * * *` last ran at `4d8f81ff`
  (`6d3805a6..4d8f81ff`, iter 4): all scripts passed (`modularity: ok`, `ref-guard: ok`,
  `scan-seeds: ok` 10/10, `test-meta-audit: ok` 605 modules / 0 findings, `elab-lib: ok`,
  `forbidden.py` 0 findings, `lean-readability.py --enforced` 8/8 dirs / `420` files 0 findings);
  independent review of `92` commits (`236` files, covering Waves 1–4a abstractions,
  `ParametricLink` + `MacosProofs`, `Windows*` migration, `MachRun`, `FixedIsa` + `ReactorMem`,
  `LowerSimLimb64` + `LowerSimHoare`, `Ssh-Stage1+2`, and `ENFORCED_DIRS` 8/8) confirmed 0
  whole-program violations (`Driver.lean` unchanged; `LinkScope.lean` pins intact with OS-service
  generalizations), 0 Meta sealing gaps, 0 guard/axiom weakenings (`lakefile.toml` and 12/12
  three-axiom headline/`CHeadline` pins in `Axioms.lean` unchanged; `ENFORCED_DIRS` ratcheted
  `7/8 -> 8/8`), 0 `sorry`/`axiom`/`native_decide`/`bv_decide`/`partial`/`class`/`autoParam`
  outside `Millipede/Meta`, 0 `MillipedeElab` leaks from newly added files, prior iter-3 item
  (`LicmCheck.dstOf_isSome_labelOf`) resolved in `4d4cb652`, and minor non-blocking `public`-export
  hygiene items queued for cleanup (`LowerSimBytes.Bytes.overlay_nil`, `SelSyscall.perform_shape`,
  `ElfReadProofs.sectionHeaderBytes_length`, `FixedAsmRuns.reloc_symbol`, and 7 internal/dead
  helpers in `Backend/Pipeline/Opt.lean`).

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
