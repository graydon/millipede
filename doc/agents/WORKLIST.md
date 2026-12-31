# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `67b5a8df` on `main`, `scripts/gate.sh` passes 30/30 checks (including the newly hardened
`test-readability` with Rule 13 `requires`/`ensures` <= 4 conjuncts, `mp prove` length/semicolons/
destructure/wildcards/transport, `stale-escape`/`orphan-escape`, `:= fun ... => by`, `where`
blocks, and 10 diff-only anti-gaming ratchets; `test-meta-audit` across 612 modules; and
bidirectional live `OpenSSH_10.0p2` interop in `test-examples` / `scripts/examples/ssh/run.sh`:
all 16/16 checks passing, covering `/usr/bin/ssh` exec & `-tt` PTY, `/usr/bin/sftp` jail-confined
batch/traversal/symlink-escape, AND `sshClient.run -> /usr/sbin/sshd` `--exec`, `--shell` PTY,
`internal-sftp` v3 roundtrip, and pre-auth host-key mismatch rejection `rc=1, accepted=3`),
`MillipedeLib` + `MillipedeMulti` build cleanly (620 jobs), and `test-rv32` and `test-rv32-exec`
are green. `scripts/loc.sh` reports **173,482** compiler LOC (`Compile` `68,631`, `Target` `23,532`,
down **`-36,657` net LOC** from the 8/8 enforcement peak) against the temporary 220,000 rollout
ceiling, 50,377 stdlib LOC, 69,668 examples LOC, and 18,777 test LOC. All six verified targets
(`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `riscv32-linux`, `arm64-macos`,
`x86_64-windows`) share the unified `LinkFormat` / `ImportLoadedLink` / `ServiceCallsSpec`
parametric link stack and have all 12/12 three-axiom headline and `CHeadline` theorems pinned in
`Millipede/Tests/Axioms.lean` with zero open claims. All 6 benchmark kernels run within
`1.04x–2.61x` of `gcc -O1`. **All eight of eight compiler directories** (`Millipede/Backend`,
`Millipede/Compile`, `Millipede/Core`, `Millipede/Link`, `Millipede/Meta`, `Millipede/Object`,
`Millipede/Target`, `Millipede/Translate`) are ratcheted into `ENFORCED_DIRS` at 0 readability
findings under the hardened linter, **`84` total `-- readability-allow` escapes** (`Backend 6`,
`Compile 5` down from `23`, `Core 2`, `Link 18`, `Meta 50`, `Object 0`, `Target 0`, `Translate 3`;
`0` `length`, `0` stale/orphan), and 100% `lean-fmt` compliance. All 4 original abstraction waves,
all 10/10 Round 2 tracks, **all 10/10 Round 3 tracks**, **all 4/4 Round 4 Wave 4A tracks**
(`R4-1`, `R4-2`, `R4-5`, `R4-6`), Round 4 Wave 4B `R4-3` (`-18` `Compile` escapes), **all 9/9 Wave
L tracks** (`L1`–`L9`, including 0 findings across all 18 `Wg` files, `MlKem` `6 -> 0` heartbeat
overrides, and `Lib/Crypto/*` hygiene), **all 6/6 SSH Stages (1–6)**, `Linter-Hardening`, and the
targeted refresh of `doc/{PHASES,PROOFS,REFERENCE}.md` have landed.

## Active tracks

Quota-aware consolidation tracks (checkpointing incrementally):

- `Track P1-ExamplesToLibPromotions` (Wave `P1` proof-only promotions, polishing 6 `WireCodec` vs
  `Codec` deduplications + `lean-fmt` after cold-reader audit) on `--mem 24G --cpus 36-47`.
- `Track Lib-Crypto-HardenedHygiene` (clearing 118 pre-hardening `mp prove` findings in
  `Field25519`/`Sha3`/`MlDsa` toward `Millipede/Lib/` `ENFORCED_DIRS` 9/9) on `--mem 24G --cpus 0-11`.
- `Track R4-4-LowerSimAbiCursorAndCallBoundary` (Wave 4B proof-only: `AbiFrameCursor`/
  `CallBoundaryStep` + clearing `Compile` escapes `5 -> 2`) on `--mem 24G --cpus 24-35`.

## Live queue

The following work items are queued in priority order.

1. Finish `R4-3-LowerSimScopeValueAndEscapes` (Wave 4B) and `P1-ExamplesToLibPromotions` (Wave
   `P1`), audit cold-reader `CLEAN`, and land on `main`.
2. Clean the remaining 165 pre-hardening `mp prove` findings in `Millipede/Lib/` (mainly
   `Sha3`/`Ed25519`/`Sha512`/`MlDsa` from `L1`/`L2`) and ratchet `Millipede/Lib/` into
   `ENFORCED_DIRS` (9/9).
3. Continue **Round 4 Compiler Abstractions** (`doc/plans/proof_abstraction_roadmap.md`):
   `R4-4` (Wave 4B proof-only) → Wave 4C `MillipedeElab` (`R4-7`..`R4-10`, clearing `Backend`
   `6 -> 0`, `Meta/Link` bridge `14 -> 0`, and `26–34` logic/surface escapes).
4. Execute **Examples-to-Lib Promotion Waves (`P2`–`P3`)** from `doc/plans/proof_abstraction_roadmap.md`
   (`CtA.zeroize*`/`Aead` helpers, `Crypto/ReplayWindow.lean`, `Lib/Base64.lean`,
   CLI/TCP/jailed-path/`Dirent`/`Net`).
5. Deferred work includes Nebula in `doc/plans/nebula_evaluation.md`, SIMD in
   `doc/plans/simd.md`, and algebraic crypto proofs in `doc/agents/NEXT.md`.

## Standing crons

Three recurring checks monitor the workspace.

- Hourly watchdog on `0 * * * *` checks for spinning `lean` processes over 45 minutes, duplicate
  `lake` trees, and RAM headroom below 110 GiB, keeping 3 to 4 disjoint tracks active below
  90 GiB.
- Six-hour code-hygiene and proof-readability audit on `0 */6 * * *` last ran at `67b5a8df`
  (`0f3222bd..67b5a8df`, iter 8, 64 commits across 14 merges `merge-b39`..`merge-b52` covering
  `L4`, `L5`, `R3-5`, `Linter-Hardening`, `L3`, `L9`, `R4-2`, `R4-5`, `Ssh-Stage6`, `R4-6`,
  `Docs-Refresh`, `L6`, `R4-1`, `L7`, `L8`, and `R4-3`):
  `lean-readability.py --enforced` (8/8 compiler dirs) 0 findings, `test-readability.sh` green,
  `lean-readability.py --diff 3e214407..67b5a8df` (all 9 post-`Linter-Hardening` merges `L9`..`R4-3`)
  **0 findings**, `0` added `▸` casts across all 64 commits; total `-- readability-allow` across
  8 compiler dirs dropped **`102 -> 84`** (`Backend 6`, `Compile 5` `-18`, `Core 2`, `Link 18`,
  `Meta 50`, `Object 0`, `Target 0`, `Translate 3`; `0` `length`, `0` stale/orphan). Pre-hardening
  `L4`/`L5`/`L3` diffs in `Millipede/Lib/` and `Examples/Gzip/` account for the remaining `261`
  `--diff` findings under the new post-`db743d55` `mp prove` / `pure-conj-conclusion` rules;
  118 of `Millipede/Lib/`'s 165 findings (`Field25519`/`Sha3`/`MlDsa`) are actively being cleared
  by `Lib-Crypto-HardenedHygiene`, and `MlKemSpec`'s sole escape is being cleared by `P1`. All 14
  merges passed independent cold-reader/security review before landing.
- Twelve-hour wall-clock modularity audit on `0 */12 * * *` last ran at `38be480b`
  (`4d8f81ff..38be480b`, iter 5): all scripts passed (`modularity: ok`, `ref-guard: ok`,
  `scan-seeds: ok` 10/10, `test-meta-audit: ok` 612 modules / 0 findings + 13/13 seeded refusals,
  `elab-lib: ok` + seeded red, `forbidden.py` 0 findings, `claims: ok` 0 open claims,
  `lean-readability.py --enforced` 8/8 dirs / `425` files 0 findings); independent review of `157`
  commits (`32` merges `merge-b21`..`merge-b52`, `264` files covering Round 2 10/10, Round 3
  10/10, Wave 4A 4/4, `R4-3`, Wave L 9/9, `Ssh` Stages 3–6, `Linter-Hardening`, and `Docs-Refresh`)
  confirmed 0 whole-program violations (`Driver.lean`, `Headline.lean`, `Meta/`, `lakefile.toml`
  unchanged; `LinkScope.lean` pins intact and strengthened with `servicesEnabled`/
  `noDisabledService`/`stackPad`), 0 Meta sealing or `MillipedeElab` leaks from 7 newly added
  files, 0 guard/axiom weakenings (`Axioms.lean` 12/12 three-axiom pins and `gate.sh` unchanged;
  `ENFORCED_DIRS` 8/8), 0 `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`/`partial`/`class`/
  `autoParam`/`@[ext]` outside `Millipede/Meta`, 3 prior iter-4 items resolved
  (`SelSyscall.perform_shape`, `ElfReadProofs.sectionHeaderBytes_length`, `FixedAsmRuns.reloc_symbol`;
  `LowerSimBytes.Bytes.overlay_nil` confirmed `@[simp]`), and minor non-blocking `public`-export
  hygiene items queued (5 remaining in `Backend/Pipeline/Opt.lean`: `forwardStateAt`,
  `forwardActiveState`, `forwardRewrite_labels`, dead `runSteps_strong`, `eval_rename`; 3 new in
  `Compile/LabelSound{Run,State,Lock}.lean`: `argLabels_getElem`, `viewPlace_of_placeLabel`,
  `RefBoundEval`/`Rel.refBound_sliceLen`).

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
