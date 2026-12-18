# Work list

This file is the coordinator's plan and to-do list, kept so that the work can resume after an
interruption. The design of the optimiser is in `OPT_PLAN.md` and the verdicts of finished work
are in `EXTENSIONS_PLAN.md` under "Results for the owner".

## State of main

At `fc1376de` (`main`, `gate: green` 27/27), `compiler` is `95,507` LOC (`<= 100,000`),
`stdlib` is `23,005` LOC, `examples` is `38,386` LOC, and `tests` is `14,394` LOC.
`scripts/test-generated.sh` is scoped to `Millipede/Tests/*.lean` (`552` functions).

- **Phase 1 (complete):** 5-target backend parity (`x86_64-linux`, `aarch64-linux`,
  `riscv64-linux`, `arm64-macos`, `x86_64-windows`) has landed `W2.1` (`a64_macos_headline` +
  `a64_macos_cheadline`), `W2.3` (`A64.zeroRoot_runs`), `W2.5a`–`W2.5g`, `W1.3`
  (`X64.runtimeCall_holds`, zero open claims in `doc/claims/object.md`), and `W2.2`
  (`x64_windows_headline` under Option C shadow-space scrub, 3 standard axioms in
  `Tests/Axioms.lean`). All 5 targets have 3-axiom / `bv_decide`-axiom headline theorems.
- **Phase 2 (landed):** `P2.1` (`SourceObligations` bridge), `P2.3` (`Wg` -50.4% elaboration
  speedup), `P2.4` (`Examples/Crypto/*` zero warnings), `P2.5` (`KvServer` 2.6x speedup + EOF
  coupling + `Lz4` frame/CRC-32 round-trip), `P2.6`–`P2.10` (`doc/agents/` & `Tests/` pruning,
  `BufIo`/`Sys`/`Io`, `Writer`/`Sticky`/`atomic`), `P2.11` (`Net`/`Lru` proof depth & E2E),
  `Ring`/`SortedVec` invariants, `doc/claims/*` and `doc/*.md` conciseness cleanups, and
  compiler LOC/speedup refactors.
- **Phase 3 (landed):** `Lib/Crypto/` (`Sha3`, `Sha256`, `Sha512`, `MlKem`, `Field25519`,
  `Ed25519`, `Aes`, `MlDsa`), `Lib/Wire.lean`, `Lib/Scan.lean`, and `Examples/Ssh/` (`Sftp.lean`,
  idiomatic `Transport.lean` rewrite, `KexAuth.lean`, formatted with `lean-fmt` v4.35.0).
- **Phase 4 (landed):** `FrameMem` + `Rotate.pass`, verified `Peephole.pass` (`doubleRound` 1.14x
  `gcc -O1`), DWARF v4 + `.debug_line` decoder/multi-function tests, `doc/plans/32bit.md`, and
  `doc/plans/simd.md`.
- **Meta ergonomics (landed):** `mp_norm` VC normalization tactic in `Meta/VcNames.lean` (`batch 2o`).

## In flight & next

- **Active plan (`doc/plans/codec.md`):**
  - **Stage 1 (landed at `fc1376de`):** `Cursor` → `Reader`, `Sticky` → `StickyWriter`,
    `restSlice`/`takeSlice`/`takeReader`, `r.bytes`/`w.bytes` views, and `mp_norm` list lemmas.
    Modularity audit iteration 6 passed on `main` (`532` modules, `0` findings).
  - **Paused cleanly for quota reset (zero stray subagents/cron; warm `.lake` on `main`):**
    - `wip/stage2-parser-codec` (`52f3e48a`): WIP `Millipede/Lib/Parser.lean` + `Millipede/Lib/Codec.lean`.
      Resume Stage 2 by finishing `Lib/Codec.lean`, exporting both in `Lib.lean`, adding
      `Tests/LibCodec.lean`, updating `generated.txt`, and running `gate.sh`.
    - `wip/p2-2-gzip` (`9508fc05`): WIP `Gzip` elaboration speedup + `GzipDecodeProof.lean`
      (branched pre-Stage 1). Resume by rebasing onto `main` (adapting `Cursor` → `Reader`,
      `Sticky` → `StickyWriter`, `BitCursor` → `BitReader`), finishing proofs, and running `gate.sh`.
    - `archive/p3-10-keys-v1` (`3563907e`): reference specs/tests for rebuilding clean
      `Examples/Ssh/{Base64,Channel,Keys}.lean` in Stage 3 of `doc/plans/codec.md`.
  - **Stages 3–4 (queued):** `Examples/Ssh/` migration + clean `Base64`/`Channel`/`Keys` (retiring
    `archive/p3-10-keys-v1`), and repo-wide retirement of `Lib/Wire.lean` and `Lib/Scan.lean`.
  - **Resume reminder:** Re-enable the 6-hourly modularity audit cron (`0 */6 * * *`) when resuming.
- **Deferred owner decision:**
  - Decide whether `lean-fmt` layout (at `~/.local/bin/lean-fmt`, `line-width = 100`) supersedes the
    100k compiler line count before merging the 6 compiler formatting branches.

## Resource and memory cap

Keep total container RAM strictly below `150 GiB` (leaving headroom for VS Code and the OS):

- Pin every subagent's `lake build` to a disjoint 4–6 core `taskset -c` slice, pass `-M 4096` to
  standalone `lake env lean` calls, and stop `leanq_host.py` / `lean --worker` daemons after checks.
- Cap concurrent Lean-building subagents at 8–10, run merge gates under
  `taskset -c 48-63 env MILLIPEDE_GENERATED_JOBS=8`, and check `free -h` (`< 110 GiB` used) before
  launching another heavy build.

## How a merge is done

From a clean merge worktree, `git merge --no-ff --no-edit --no-gpg-sign <branches>`, verify
`! git grep -nE '^(<<<<<<<|=======|>>>>>>>)' -- . ':!scripts/test-*'`, run `scripts/gate.sh`
and `lake build MillipedeLib MillipedeMulti`, fast-forward `main`, sync warm `.lake`, and refresh
`Millipede/Examples/Small/Basic.setup.json`.
