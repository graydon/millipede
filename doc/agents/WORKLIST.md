# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`. The
proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`,
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`, and standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `539d04fa` on `main`, the repository is parked cleanly with **zero active subagents, zero
running background tasks, zero stray worktrees, and a warm synced `.lake/`**. `scripts/gate.sh`
passes 30/30 checks (including the hardened `test-readability` with Rule 13 `requires`/`ensures`
<= 4 conjuncts, `mp prove` length/semicolons/destructure/wildcards/transport,
`stale-escape`/`orphan-escape`, `:= fun ... => by`, `where` blocks, and 10 diff-only anti-gaming
ratchets; `test-meta-audit` across 612 modules; and bidirectional live `OpenSSH_10.0p2` interop in
`test-examples` / `scripts/examples/ssh/run.sh`: all 16/16 checks passing, covering `/usr/bin/ssh`
exec & `-tt` PTY, `/usr/bin/sftp` jail-confined batch/traversal/symlink-escape, AND
`sshClient.run -> /usr/sbin/sshd` `--exec`, `--shell` PTY, `internal-sftp` v3 roundtrip, and
pre-auth host-key mismatch rejection `rc=1, accepted=3`), `MillipedeLib` + `MillipedeMulti` build
cleanly (622 jobs), and `test-rv32` and `test-rv32-exec` are green.

`scripts/loc.sh` reports **173,384** compiler LOC (`Backend 25,458 | Compile 68,533 | Core 9,036 |
Link 12,993 | Meta 17,800 | Object 10,490 | Target 23,532 | Translate 5,407`, down **`-36,755` net
LOC** from the 8/8 enforcement peak `210,139`) against the temporary 220,000 rollout ceiling,
52,003 stdlib LOC, 69,026 examples LOC, and 18,827 test LOC. All six verified targets
(`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `riscv32-linux`, `arm64-macos`,
`x86_64-windows`) share the unified `LinkFormat` / `ImportLoadedLink` / `ServiceCallsSpec`
parametric link stack and have all 12/12 three-axiom headline and `CHeadline` theorems pinned in
`Millipede/Tests/Axioms.lean` with zero open claims. All 6 benchmark kernels run within
`1.04x–2.61x` of `gcc -O1`.

**Eleven directories are now ratcheted into `ENFORCED_DIRS` at 0 readability findings** under the
hardened linter: all 8/8 compiler directories (`Millipede/{Backend,Compile,Core,Link,Meta,Object,
Target,Translate}` — **`81` total `-- readability-allow` escapes**: `Backend 6`, `Compile 2` down
from `23`, `Core 2`, `Link 18`, `Meta 50`, `Object 0`, `Target 0`, `Translate 3`; `0` `length`,
`0` stale/orphan; 100% `lean-fmt`), **all of `Millipede/Lib`** (`3` pre-existing `binders` escapes
only: `MlDsa:792,3904` and `Parser:1182`), **`Millipede/Examples/Wg`** (`0` escapes), and
**`Millipede/Examples/Lz4`** (`0` escapes).

Completed major roadmaps landed through `merge-b57`:
- Original Waves 1–4, Round 2 (`10/10`), Round 3 (`10/10`).
- Round 4 Wave 4A (`4/4`: `R4-1`, `R4-2`, `R4-5`, `R4-6`) and Wave 4B (`2/2`: `R4-3`, `R4-4`).
- Wave L (`9/9`: `L1`–`L9`) + full `Millipede/Lib/` hardened-readability completion (`MlDsa`
  `61 -> 0` + remaining 10 files `47 -> 0` → `Millipede/Lib` ratcheted into `ENFORCED_DIRS` `9/9`).
- `Examples/Lz4` (`29 -> 0`) + `Examples/Wg` (`0`) ratcheted into `ENFORCED_DIRS` (`11/11`), plus
  the 3 internal `Compile/LabelSound*.lean` `public` exports narrowed to `private`.
- SSH Interop & Security Proofs (`6/6`: Stages 1–6, live bidirectional OpenSSH `16/16`, Rule 13
  0 `>4`-conjunct contracts across all 26 SSH files, client & server `Headline.Holds` theorems).
- Wave `P1` `Examples -> Lib` proof-only promotions (`Lib/WireCodec.lean` deduplicated against
  `Lib/Codec.lean`, `Lib/Proof.lean` `Effect.Exact` + `slice_copy_step`, `Lib/Reactor.lean`
  `HeadlineCtx`/`PhaseSplit2`/`GatedPhaseSplit3`, `Lib/BitReader.lean` `BitOut.BitAppends`).
- `Linter-Hardening` (`db743d55`) and human-facing manual refresh (`doc/{PHASES,PROOFS,REFERENCE}.md`).

## Active tracks

None — parked cleanly at `539d04fa` for quota conservation (5% remaining). All standing daemon
crons remain paused and should be re-enabled when resuming autonomous work.

## Cold-restart handoff

A fresh agent resuming after a pause, reset, or power failure should:

1. Check `git status`, `git worktree list`, and `scripts/agent/cg-run --status` (expect clean
   `main` at `539d04fa`+this commit, single worktree `/workspaces/millipede`, warm `.lake/`).
   Verify `git config core.hooksPath` is `scripts/githooks`.
2. Re-enable the three standing daemon crons (`0 * * * *` hourly watchdog, `0 */6 * * *` 6h
   readability audit, `0 */12 * * *` 12h modularity audit) before dispatching parallel tracks.
3. Keep all standing rules in `doc/agents/{DECISIONS,STYLE,WORKING}.md`: independent `research`
   cold-reader audit before every merge; zero anti-gaming (no `first |`, no anonymous 3+-conjunct
   hyp packs, no chained-`obtain` / `hrest.2.1` / `.right.right.left` shims, no `def ...Rule := ∀`
   wrappers, no `×` tuple params, no `@[ext]` outside `Millipede/Meta/`); wrap heavy builds in
   `scripts/agent/cg-run` keeping `agents.slice < 110 GiB`.
4. **Saved ready-to-resume WIP work (zero lost progress!):**
   - **Wave `P2` (`P2.1` + `P2.2` committed on local branch `wip/p2-1-2` at `b24e5216`, + `P2.3` WIP patch):**
     - Branch `wip/p2-1-2` (based on `50d9fb52`, disjoint from `merge-b57`) already has two
       verified commits: `fce20b06` (`Millipede/Lib/Crypto/ReplayWindow.lean` promoted from
       `WgReplay`) and `b24e5216` (`Millipede/Lib/Base64.lean` promoted from `Ssh/Base64` +
       `WgText.lean` deduplicated `-108` lines; `832/832` jobs green, 0 `--enforced` / `Examples/Wg`
       findings).
     - Saved `P2.3` patch (`CtA.zeroize32`/`zeroizeSlice` + `Aead` `keyOfBytes`/`nonceOf{LE,BE}64`
       + full `Wg`/`Ssh` caller migrations, already built through `[609/628]` with 0 errors):
       `/home/vscode/.gemini/antigravity/brain/279d8731-b48f-45d0-83af-701e1ac4b766/scratch/p2-3-wip.patch`
     - To finish Wave `P2`: branch from `wip/p2-1-2` (or rebase onto `main`), apply `p2-3-wip.patch`,
       finish `lake build` + `test-generated.sh` + `test-examples.sh` (`16/16` live OpenSSH + live
       WireGuard), cold-reader audit, and land in `merge-b58` (then delete `wip/p2-1-2`).
   - **`Millipede/Examples/Gzip/` hardened-readability (`135 -> 0`, 4/6 files already green):**
     - Saved patch (`147K`, based on `539d04fa`):
       `/home/vscode/.gemini/antigravity/brain/279d8731-b48f-45d0-83af-701e1ac4b766/scratch/gzip-wip.patch`
     - `GzipEncodeProof.lean` (`1 -> 0`), `Huffman.lean` (`5 -> 0`), `Inflate.lean` (`17 -> 0`),
       and `Gzip.lean` (`12 -> 0`) are already built clean with 0 findings; `GzipTool.lean` (`35`
       left) and `Deflate.lean` (`63` left) remain. Once cleared, ratchet `Millipede/Examples/Gzip`
       into `ENFORCED_DIRS` (12/12).

## Live queue

The following work items are queued in priority order for the next session.

1. **Finish and land Wave `P2`** from branch `wip/p2-1-2` (`b24e5216`) + `p2-3-wip.patch`.
2. **Finish `Millipede/Examples/Gzip/`** from `gzip-wip.patch` and ratchet `Millipede/Examples/Gzip`
   into `ENFORCED_DIRS` (12/12); optionally follow with `Millipede/Examples/Ssh` (192 findings)
   for 13/13.
3. **Round 4 Wave 4C (`MillipedeElab`, `doc/plans/proof_abstraction_roadmap.md`):**
   - `R4-7-TranslateWriteBackAndLoopDenAlg` (`Translate/{Sound,SoundScalar}.lean`, 2 files,
     `-1.1k..-1.7k` LOC, `Translate` escapes `3 -> 0`).
   - `R4-8-BackendFootprintSpRangeAndFixedAsm` (`Backend/{Sel*,FixedAsmRuns,Pipeline/Opt}.lean`,
     12 files, `-1.6k..-2.5k` LOC, `Backend` escapes `6 -> 0`; also narrow the 5 remaining
     internal/dead `public` helpers in `Backend/Pipeline/Opt.lean` flagged by 12h audit iter 5).
   - `R4-9-MetaIrFoldAndBridgeBuilder` (`Meta/*`, `Link/ProgramBridge.lean`, `Core/Contract.lean`,
     14 files, `-1.5k..-2.3k` LOC, `Meta/Link` bridge escapes `14 -> 0`).
   - `R4-10-MetaLogicAndLinkSurfaceEscapes` (`Meta/*`, `Link/*`, 16 files, clearing `26–34`
     remaining logic/surface escapes while preserving all 12 `vcgen` rules).
4. **`Examples -> Lib` Promotion Wave `P3`** (`doc/plans/proof_abstraction_roadmap.md`): CLI flags +
   TCP + `Io.readExact` + `JailedPathOk`, `Lib/Dirent.lean` (`getdents64`), `Lib/Net/{Ip,Route}.lean`
   (from `Wg`), label-polymorphic CT `copySliceRange`.
5. **Deferred work:** Nebula (`doc/plans/nebula_evaluation.md`), SIMD (`doc/plans/simd.md`), and
   algebraic crypto proofs (`doc/agents/NEXT.md`).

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
