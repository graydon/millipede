# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `d5b8cfbb` on `main`, `scripts/gate.sh` passes 30/30 checks (including `test-readability`,
`test-meta-audit` across 609 modules, and live `OpenSSH_10.0p2` `ssh` exec, `-tt` PTY, and
`/usr/bin/sftp` jail-confined interop in `test-examples`), `MillipedeLib` + `MillipedeMulti`
build cleanly (619 jobs), and `test-rv32` and `test-rv32-exec` are green.
`scripts/loc.sh --breakdown` reports **183,541** compiler breakdown LOC (**183,676** total:
25,435 `Struct/Ifc`, 43,736 `Defs/Code`, 29,321 `ThmStmts`, **85,049** `Proofs`, 46.3% proof
lines — down **`-26,463` net LOC** from the 8/8 enforcement peak `210,139`, with `Target` down
`-34.9%` to `24,680`, `Struct/Ifc` down `-21.9%`, and `Proofs` down `-17,564` lines) against the
temporary 220,000 rollout ceiling, 43,496 stdlib LOC, 66,524 examples LOC, and 18,777 test LOC.
All six verified targets (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `riscv32-linux`,
`arm64-macos`, `x86_64-windows`) share the unified `LinkFormat` / `ImportLoadedLink` /
`ServiceCallsSpec` parametric link stack and have all 12/12 three-axiom headline and `CHeadline`
theorems pinned in `Millipede/Tests/Axioms.lean` with zero open claims. All 6 benchmark kernels
run within `1.04x–2.61x` of `gcc -O1`. **All eight of eight compiler directories**
(`Millipede/Backend`, `Millipede/Compile`, `Millipede/Core`, `Millipede/Link`, `Millipede/Meta`,
`Millipede/Object`, `Millipede/Target`, `Millipede/Translate`) are ratcheted into `ENFORCED_DIRS`
at 0 readability findings, 0 `-- readability-allow: length` escapes, and 100% `lean-fmt`
compliance. All 4 original abstraction waves, **all 10 of 10 Round 2 tracks** (`R2-1` through
`R2-10`), and SSH Stages 1–3 (submodule split, verified OpenSSH `chacha20-poly1305@openssh.com`
AEAD, live `OpenSSH_10.0p2` `ssh` exec & `-tt` PTY, and live `/usr/bin/sftp` with kernel-enforced
`openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` jail confinement) have landed.

## Active tracks

The following six strictly file-disjoint tracks are in flight across all 72 cores (5 Wave 3A
proof-only compiler abstraction tracks + `Ssh-Stage4`).

- `Track Ssh-Stage4` runs on `--mem 24G --cpus 0-11`, compressing SSH codec proofs across
  `Keys`/`Channel`/`Sftp`/`Transport`/`KexAuth` and proving whole-trace `Headline.Holds`
  SSH/SFTP confinement and protocol theorems in `Millipede/Examples/Ssh/Theorems.lean`.
- `Track R3-7-X64SelOkStraightExec` runs on `--mem 24G --cpus 12-23`, introducing
  `X64.StraightExec` + `CiscAluSpec` + `RegStackLoop` + `CallArgSetup` across
  `Target/X64/{SelOk*,CallEntry}.lean` (proof-only).
- `Track R3-3-LowerSimValueCalculus` runs on `--mem 24G --cpus 24-35`, introducing
  `ValueSpec`/`DestCommit` + unified narrow/wide `CheckedArithSpec` across
  `Compile/LowerSim{ValueProofs,Copy,Checked,WideBin,Build,Wide}.lean` (proof-only).
- `Track R3-2-LowerSimAbiAlgebra` runs on `--mem 24G --cpus 36-47`, introducing
  `ParamZip`/`AbiListStep` + `ResultCodec` across
  `Compile/LowerSim{CallArgs,FnEntry,Fn,Call,Syscall,CallResult}.lean` (proof-only).
- `Track R3-6-X64StubExecAndOverlay` runs on `--mem 24G --cpus 48-59`, introducing
  `X64.StubExec` symbolic straight-line stub runner + `Overlay.reactorLift` across
  `Target/X64/Windows{Proofs,Target,PeLink,Headline,Program}.lean` and `Target/A64/MacosProofs.lean`
  (proof-only).
- `Track R3-9-ObjectLoaderKitAndDwarf` runs on `--mem 24G --cpus 60-71`, introducing
  `Elf.nonAllocAppend_load_eq` / `readRelocatable_eq` + `Dwarf.DieWire` + `Wire.LoaderProofKit`
  across `Object/{Dwarf,ElfReadProofs,MachOLoadProofs,PeLoadProofs,WireProofs,ElfLoadProofs}.lean`
  (proof-only).

## Live queue

The following work items are queued in priority order.

1. Land `Ssh-Stage4` and Wave 3A (`R3-2`, `R3-3`, `R3-6`, `R3-7`, `R3-9` — all proof-only).
2. Execute `Ssh-Stage5` (`sshClient.run` live interop against stock `OpenSSH_10.0p2` `sshd` for
   `--exec`, `--shell` PTY, SFTP `internal-sftp`, and host-key mismatch rejection in
   `scripts/examples/ssh/run.sh`).
3. Execute Wave 3B (`R3-1`, `R3-4`, `R3-10` proof-only + `R3-8` `MillipedeElab`) and Wave 3C
   (`R3-5` `LowerCt` `PairedBefore` + `Compile` `readability-allow` sweep).
4. Harden `scripts/lib/lean-readability.py` against cold-reader-caught bypass patterns
   (`stale-escape`/`orphan-escape`, `:= fun ... => by`, `_split_theorem` `let`/`match`,
   `theorem ... where`, pure-conjunction `multi-exists`, `have`/`let`/`fun` destructure,
   `⟨_, _, _, _⟩` wildcards, and phased `--diff` checks) at zero regressions on `main`.
5. Deferred work includes Nebula in `doc/plans/nebula_evaluation.md`, SIMD in
   `doc/plans/simd.md`, and algebraic crypto proofs in `doc/agents/NEXT.md`.

## Standing crons

Three recurring checks monitor the workspace.

- Hourly watchdog on `0 * * * *` checks for spinning `lean` processes over 45 minutes, duplicate
  `lake` trees, and RAM headroom below 110 GiB, keeping 3 to 4 disjoint tracks active below
  90 GiB.
- Six-hour code-hygiene and proof-readability audit on `0 */6 * * *` last ran at `70d640ad`
  (`acb1003e..70d640ad`, iter 6, 44 commits covering `Abs-4b`, `Abs-4c`, all 10/10 Round 2 tracks,
  and `Ssh-Stage3`): `lean-readability.py --diff` 0 findings, `--enforced` (8/8 dirs) 0 findings,
  `lean-code.pl` 0 findings, `test-readability.sh` green, 0 raw `▸` casts added; total
  `-- readability-allow` across 8 compiler dirs stayed at `104` (`Backend 6`, `Compile 23`,
  `Core 2`, `Link 20`, `Meta 50`, `Object 0`, `Target 0`, `Translate 3`; `0` `length` allows,
  `0` stale/orphan allows); all 8 merges (`merge-b21`..`merge-b28`) passed independent cold-reader
  review before landing, and linter hardening gaps (`stale-escape`/`orphan-escape`,
  `:= fun ... => by`, `_split_theorem` `let`/`match`, `theorem ... where`, `rcases`/`have`,
  `.2.2.2`, post-colon `→`) are audited and queued for post-Wave-3A enforcement.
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
