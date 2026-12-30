# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `0e9f371b` on `main`, `scripts/gate.sh` passes 30/30 checks (including `test-readability`,
`test-meta-audit` across 609 modules, and live `OpenSSH_10.0p2` `ssh` exec, `-tt` PTY, and
`/usr/bin/sftp` jail-confined interop in `test-examples`), `MillipedeLib` + `MillipedeMulti`
build cleanly (619 jobs), and `test-rv32` and `test-rv32-exec` are green.
`scripts/loc.sh --breakdown` reports **186,431** compiler breakdown LOC (**186,566** total:
26,108 `Struct/Ifc`, 43,649 `Defs/Code`, 29,808 `ThmStmts`, **86,866** `Proofs`, 46.6% proof
lines — down **`-23,573` net LOC** from the 8/8 enforcement peak `210,139`, with `Target` down
`-34.9%` to `24,680` and `Proofs` down `-15,747` lines) against the temporary 220,000 rollout
ceiling, 43,496 stdlib LOC, 66,524 examples LOC, and 18,777 test LOC. All six verified targets
(`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `riscv32-linux`, `arm64-macos`,
`x86_64-windows`) share the unified `LinkFormat` / `ImportLoadedLink` / `ServiceCallsSpec`
parametric link stack and have all 12/12 three-axiom headline and `CHeadline` theorems pinned in
`Millipede/Tests/Axioms.lean` with zero open claims. All 6 benchmark kernels run within
`1.04x–2.61x` of `gcc -O1`. **All eight of eight compiler directories** (`Millipede/Backend`,
`Millipede/Compile`, `Millipede/Core`, `Millipede/Link`, `Millipede/Meta`, `Millipede/Object`,
`Millipede/Target`, `Millipede/Translate`) are ratcheted into `ENFORCED_DIRS` at 0 readability
findings, 0 `-- readability-allow: length` escapes, and 100% `lean-fmt` compliance. All 4
original abstraction waves, 8 of 10 Round 2 tracks (`R2-1`, `R2-2`, `R2-3`, `R2-4`, `R2-5a`,
`R2-5b`, `R2-7`, `R2-10`), and SSH Stages 1–3 (submodule split, verified OpenSSH
`chacha20-poly1305@openssh.com` AEAD, live `OpenSSH_10.0p2` `ssh` exec & `-tt` PTY, and live
`/usr/bin/sftp` with kernel-enforced `openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` jail
confinement) have landed.

## Active tracks

The following tracks are currently in flight or queued for merge.

- `Track Ssh-Stage4` runs on `--mem 24G --cpus 0-11`, compressing SSH codec proofs across
  `Keys`/`Channel`/`Sftp`/`Transport`/`KexAuth` and proving whole-trace `Headline.Holds`
  SSH/SFTP confinement and protocol theorems in `Millipede/Examples/Ssh/Theorems.lean`.
- `Track R2-6-BorrowGhostMorph` runs on `--mem 24G --cpus 12-23`, abstracting
  `Compile/BorrowSound*.lean` via ghost-heap morphism and ownership framing laws.
- `Track R2-8-SelStepAndSpotTransfer` runs polish on `--mem 24G --cpus 24-35`, unifying
  `Backend/Sel{Step,Moves,Entry,Return,Call,Syscall,Fixed}.lean` via `SpotTransfer` and `StepAt`
  (`-1,140` net LOC).
- `Track R2-9-CoreJointCostHoare` is `CLEAN` at commit `64765cce` (`-692` net LOC across
  `Core/{CostSizedProofs,Interval,CostCalls}.lean`), queued for `merge-b28` with `R2-8` and `R2-6`.
- Read-only `research` tracks are auditing `scripts/lib/lean-readability.py` for anti-gaming
  hardening and designing the Round 3 (`R3-1`..`R3-10`) deep architectural abstraction wave on
  the `186.4k` LOC tree.

## Live queue

The following work items are queued in priority order.

1. Finish and merge `merge-b28` (`R2-9` + `R2-8` + `R2-6`, completing all 10/10 Round 2 tracks
   toward `~183k` compiler LOC) and `Ssh-Stage4` (codec compression + whole-trace `Headline.Holds`
   SSH/SFTP theorems).
2. Harden `scripts/lib/lean-readability.py` against cold-reader-caught bypass patterns at zero
   regressions on `main`.
3. Execute Round 3 deep architectural abstractions (`R3-1`..`R3-10`) across the remaining high-LOC
   compiler subsystems (`Compile/Lower*`, `Compile/LabelSoundLock`, `Backend/RegAlloc*` &
   `Linear*`, `Target/X64/SelOk*`, `Link/`, `Object/`, `Meta/`).
4. Deferred work includes Nebula in `doc/plans/nebula_evaluation.md`, SIMD in
   `doc/plans/simd.md`, and algebraic crypto proofs in `doc/agents/NEXT.md`.

## Standing crons

Three recurring checks monitor the workspace.

- Hourly watchdog on `0 * * * *` checks for spinning `lean` processes over 45 minutes, duplicate
  `lake` trees, and RAM headroom below 110 GiB, keeping 3 to 4 disjoint tracks active below
  90 GiB.
- Six-hour code-hygiene and proof-readability audit on `0 */6 * * *` last ran at `acb1003e`
  (`243fc173..acb1003e`, iter 5, 64 commits): `lean-readability.py --diff` 0 findings,
  `--enforced` (8/8 dirs, 420 files) 0 findings, `lean-code.pl` 0 findings, `test-readability.sh`
  green; total `-- readability-allow` across 8 compiler dirs stayed at `104` (`Backend 6`,
  `Compile 23`, `Core 2`, `Link 20`, `Meta 50`, `Object 0`, `Target 0`, `Translate 3`; `0`
  `length` allows); all 16 abstraction and SSH merges passed independent cold-reader review before
  landing.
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
