# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `36033585` on `main`, `scripts/gate.sh` passes 30/30 checks (including `test-readability`),
`MillipedeLib` + `MillipedeMulti` build cleanly (617 jobs), and `test-rv32` and `test-rv32-exec`
are green. `scripts/loc.sh --breakdown` reports 210,139 compiler LOC (32,566 `Struct/Ifc`, 42,345
`Defs/Code`, 32,481 `ThmStmts`, 102,613 `Proofs`, 48.9% proof lines) against the temporary 220,000
rollout ceiling, 43,440 stdlib LOC, 61,344 examples LOC, and 18,775 test LOC. All six verified
targets (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `riscv32-linux`, `arm64-macos`,
`x86_64-windows`) have all 12/12 three-axiom headline and `CHeadline` theorems pinned in
`Millipede/Tests/Axioms.lean` with zero open claims. All 6 benchmark kernels run within
`1.04x–2.61x` of `gcc -O1`. **All eight of eight compiler directories** (`Millipede/Backend`,
`Millipede/Compile`, `Millipede/Core`, `Millipede/Link`, `Millipede/Meta`, `Millipede/Object`,
`Millipede/Target`, `Millipede/Translate` — 413 files) are ratcheted into `ENFORCED_DIRS` at 0
readability findings, 0 `-- readability-allow: length` escapes, and 100% `lean-fmt` compliance.
Boundary-bundling Passes 1–4 landed `-293` dead declarations and eliminated `87`
`-- readability-allow: binders` annotations (`Backend/` `36 -> 6`, `Core/` `8 -> 3`, `Link/`
`65 -> 20`, `Object/` `0`, `Target/` `0`, `Translate/` `5 -> 3`; 153 total across all 8 dirs).

## Active tracks

The following tracks are in flight.

- `Track Cleanup-Pass5a-BoundaryAndBorrow` (committed `dcff6f15`, cold-reader `CLEAN`, ready for
  `merge-b14`): removed dead `Syscall.linuxSyscallArity_slots` and 6 `-- readability-allow: binders`
  escapes (`CCall` ×3, `Events`, `LinTicks`, `BorrowSoundCompound`).
- `Track Cleanup-Pass5b-LowerSimAndCore` runs on `--mem 32G --cpus 12-23`, removing dead
  `LowerScalar.binResult_ne` and `LowerSimStore.Stored.pair_fresh` and eliminating the remaining
  43 bundlable `Compile/` + `Core/CostSizedProofs` `-- readability-allow: binders` annotations
  (bringing all 8 compiler directories from `153 -> 104`).
- `Track Abs-1a-SelOverlay` runs on `--mem 24G --cpus 24-35`, adding `SelTarget.Overlay` in
  `Backend/SelOverlay.lean` and migrating `Target/A64/MacosProofs.lean` and
  `Target/X64/WindowsTarget.lean` (Wave 1 of `doc/plans/proof_abstraction_roadmap.md`).
- `Track Abs-1b-ObjectWire` runs on `--mem 24G --cpus 36-47`, adding `Wire.Record` and
  `placeAligned`/`PartList` layout algebra in `Millipede/Object/` and migrating `Object/*Proofs` +
  `Dwarf.lean` (Wave 1).
- `Track Abs-1c-TranslateCpsWP` runs on `--mem 24G --cpus 48-59`, adding `CpsWP`/`CpsLens`/`SimStep`
  in `Millipede/Translate/Sound.lean` (Wave 1).
- `Track Ssh-Stage1-SplitAndBundles` runs on `--mem 24G --cpus 0-11`, extracting `SshWire.lean` +
  `PacketPipe`/`PacketSec`/`KeyFileScratch` and splitting `SshServer.lean` and `SshClient.lean`
  into 11 fast-rechecking submodules (Stage 1 of `doc/plans/ssh_abstraction_and_openssh.md`).

## Live queue

The following work items are queued in priority order.

1. Merge `Cleanup-Pass5a` + `Cleanup-Pass5b` (`merge-b14`), driving `-- readability-allow` across
   all 8 compiler directories down to `104`.
2. Execute `doc/plans/proof_abstraction_roadmap.md` Waves 1–4 (~39,000–54,000 est. LOC reduction
   across 18 deep proof abstractions) in parallel with `doc/plans/ssh_abstraction_and_openssh.md`
   Stages 1–4 (submodule split, abstractions, stock OpenSSH 10.0 `ssh`/`sftp` interop, and
   high-level `Headline.Holds` SSH/SFTP theorems).
3. Revisit compiler LOC ceiling and next `doc/agents/NEXT.md` items (`CT-Backend`, tighter cost
   bounds) once the abstraction passes bring proof LOC down cleanly.
4. Deferred work includes Nebula in `doc/plans/nebula_evaluation.md`, SIMD in
   `doc/plans/simd.md`, and algebraic crypto proofs in `doc/agents/NEXT.md`.

## Standing crons

Three recurring checks monitor the workspace.

- Hourly watchdog on `0 * * * *` checks for spinning `lean` processes over 45 minutes, duplicate
  `lake` trees, and RAM headroom below 110 GiB, keeping 3 to 4 disjoint tracks active below
  90 GiB.
- Six-hour code-hygiene and proof-readability audit on `0 */6 * * *` last ran at `34d0378f`
  (`4b3ae369..34d0378f`, iter 3, 39 commits): `lean-readability.py --diff` 0 findings,
  `--enforced` (7/8 dirs) 0 findings, `lean-code.pl` 0 findings, `test-readability.sh` green; all
  readability merges passed independent cold-reader review before landing.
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
