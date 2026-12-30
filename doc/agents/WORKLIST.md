# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `4d8f81ff` on `main`, `scripts/gate.sh` passes 30/30 checks (including `test-readability`,
`test-meta-audit` across 605 modules, and live `OpenSSH_10.0p2` `ssh` exec & `-tt` PTY interop in
`test-examples`), `MillipedeLib` + `MillipedeMulti` build cleanly (619 jobs), and `test-rv32` and
`test-rv32-exec` are green. `scripts/loc.sh --breakdown` reports **197,496** compiler breakdown LOC
(**197,631** total: 28,973 `Struct/Ifc`, 43,094 `Defs/Code`, 30,739 `ThmStmts`, **94,690**
`Proofs`, 47.9% proof lines — down **`-12,508` net LOC** from the 8/8 enforcement peak `210,139`,
with `Target` down `-21.4%` to `29,824`) against the temporary 220,000 rollout ceiling, 43,440
stdlib LOC, 63,563 examples LOC, and 18,777 test LOC. All six verified targets (`x86_64-linux`,
`aarch64-linux`, `riscv64-linux`, `riscv32-linux`, `arm64-macos`, `x86_64-windows`) have all 12/12
three-axiom headline and `CHeadline` theorems pinned in `Millipede/Tests/Axioms.lean` with zero
open claims. All 6 benchmark kernels run within `1.04x–2.61x` of `gcc -O1`. **All eight of eight
compiler directories** (`Millipede/Backend`, `Millipede/Compile`, `Millipede/Core`,
`Millipede/Link`, `Millipede/Meta`, `Millipede/Object`, `Millipede/Target`, `Millipede/Translate` —
420 files) are ratcheted into `ENFORCED_DIRS` at 0 readability findings, 0 `-- readability-allow:
length` escapes, and 100% `lean-fmt` compliance. Sixteen abstraction/SSH tracks have landed
(`SelOverlay`, `Object/WireProofs`, `Translate/Sound` `CpsWP`, `Opt.CfgSim`/`CodeSlice`,
`SelCall`/`SelSyscall` `EffectEnvelope`, `LabelCheck` unification, `Core/SemProofs`+`CostSizedProofs`,
`LowerSimLimb64`, `ParametricLink`+`MacosProofs`, `MachRun`+`WindowsProofs`, `FixedIsa`+`ReactorMem`,
`CompileCoreConsumers`+`CCallProof` `ParamStepSpec`, `MemSpan`+`CounterRep`, `LowerSimHoare`
`FlatSpec`, `Abs-3c2` Windows PE onto `ParametricLink`, `Abs-3d3` `X64/SelOk*` onto `MachRun`, and
`Ssh-Stage1+2` submodule split + verified OpenSSH `chacha20-poly1305@openssh.com` AEAD + live
`OpenSSH_10.0p2` `ssh` exec and `-tt` PTY interop).

## Active tracks

The following six strictly file-disjoint tracks are in flight across all 72 cores.

- `Track Ssh-Stage3-OpenSshSftp` runs on `--mem 24G --cpus 0-11`, implementing live `OpenSSH_10.0p2`
  `/usr/bin/sftp` batch interop (`FXP_REALPATH`, jail-relative path canonicalization, multi-entry
  `getdents64` `READDIR`, SFTP byte-stream reassembly, `REMOVE`/`MKDIR`/`RMDIR`/`RENAME`).
- `Track R2-1-IFlowRelProduct` runs on `--mem 24G --cpus 12-23`, unifying `LabelSound{State,Run,
  Lock,Fn}` + `CtSound` (`11,077` LOC) via a relational information-flow & CT product calculus.
- `Track R2-4-PathLensAndInlineMorph` runs on `--mem 24G --cpus 24-35`, introducing `Core/PathLens`
  and `FrameMorph` across `Compile/Inline{Frame,Call,Proofs}.lean` (`4,855` LOC, proof-only).
- `Track Abs-4b-FreshPhase` runs on `--mem 24G --cpus 36-47`, introducing composable `FreshPhase`
  monadic simulation combinators across `LowerSim{Fresh,Place,CallArgs,Call,FnEntry,Fn,Build,Let,
  Assign,Switch,Match,ControlProofs,Copy,Alloc}.lean`.
- `Track R2-7-TranslateDenAlg` runs on `--mem 24G --cpus 48-59`, unifying `Exp.sound` and
  `Exp.den_fits` in `Translate/Sound*.lean` (`4,331` LOC) via parametric `DenAlg`.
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
