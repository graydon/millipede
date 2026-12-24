# Work list

This file is the coordinator's plan and to-do list, kept so that the work can resume after an
interruption. The design of the optimiser is in `OPT_PLAN.md` and the verdicts of finished work
are in `EXTENSIONS_PLAN.md` under "Results for the owner".

## State of main

At `0179c326` (`main`, `gate: green` 27/27), `compiler` is `96,107` LOC (`<= 150,000`),
`stdlib` is `25,254` LOC, `examples` is `59,388` LOC, and `tests` is `15,687` LOC.
`scripts/test-generated.sh` is scoped to `Millipede/Tests/*.lean` (`567` functions).
`P2.2` (`Gzip` speedup + RFC 1952 `gunzip` proof, `dc1b803e`) and all stages of
`doc/plans/codec.md` (`Stage 1`–`Stage 4`, ending at `fa948592`) are landed on `main`.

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

- **Completed (`doc/plans/codec.md`):**
  - **Stage 1 (`fc1376de`):** `Cursor` → `Reader`, `Sticky` → `StickyWriter`,
    `restSlice`/`takeSlice`/`takeReader`, `r.bytes`/`w.bytes` views, and `mp_norm` list lemmas.
  - **Stage 2 (`b9294aa2`):** `Millipede/Lib/Parser.lean`, unified `{ℓ : Secrecy}`
    `Millipede/Lib/Codec.lean`, and `Millipede/Tests/LibCodec.lean`.
  - **Stage 3 (`6916cf68`, `fa948592`):** `Ssh/{Transport,Sftp,KexAuth}.lean` migrated and
    `Lib/Wire.lean` + `Lib/Scan.lean` retired (`3A`–`3C`); clean `Ssh/{Base64,Channel,Keys}.lean`
    and `Tests/SshKeys.lean` built on `Lib.Parser` + `Lib.Codec` (`3D`, `fa948592`).
  - **Stage 4 (`fa583ffa`, `df67f2fe`, `ff1019dd`, `38105d21`):** `Lib/Codec.lean` zero warnings
    & public bridge lemmas (`4A`); `Kv` (`4B`) and `Lz4` (`4C`) migrated; `Ssh` &
    `Tests/LibCodec` deduplicated (`4D`); `WgProto` migrated & `doc/REFERENCE.md`/`doc/status.md`
    updated (`4E`).
- **Completed (current batch):**
  - **Workstream A (`dfb7c20d`):** `mp.constantTime` support for `Reader` and `StickyWriter`
    (`Meta/{Label,Ir,Translate}.lean`, `Lib/{Writer,Codec}.lean`, `Tests/{MetaLabels,LibCodec}.lean`).
  - **Workstream C (`a36f54ca`):** Stage 1 of `doc/plans/32bit.md` (width parameterization of
    `Backend/`, `Compile/CCall.lean`, `Link/`, and 64-bit `Target/` proofs).
  - **Workstream D (`0179c326`):** End-to-end SSH server/client wiring (`Examples/Ssh/Session.lean`,
    `SshServer.lean`, `SshClient.lean`, `Sftp.lean` `mp unit`, `Tests/Programs/SshSession.lean`,
    `scripts/examples/ssh/run.sh`, `scripts/test-examples.sh`).
- **Active workstreams (launched from `ad331303` / `0179c326`):**
  - **Workstream B (`subagent-Declarative-mp-codec-Engineer-self-5eca761d`, `taskset -c 6-11`):**
    Declarative `mp codec` command (`Meta/Codec.lean`, `Meta.lean`, `Tests/Programs/MetaCodec.lean`).
  - **Wave 2A — Auditability (`taskset -c 0-5`):**
    `scripts/lib/Statements.lean --surface`, `scripts/audit-surface.sh`, `scripts/loc.sh --breakdown`,
    and `doc/decisions.md` note.
- **Modularity audit:**
  - 12-hour cron scheduled (`0 */12 * * *`). Last scheduled audit at `6ee3eee9` (2026-12-24T06:34Z,
    covering `dc1b803e..6ee3eee9`): **CLEAN**. `test-modularity.sh`, `test-ref-guard.sh`,
    `test-scan-seeds.sh` (10 seeds), `test-meta-audit.sh` (538 modules audited, 0 findings; 13+4
    seeded refusals ok), and independent `research` diff review all pass. `check-hooks.sh` reports
    only the pre-existing Dec 8 `/home/dev/.millipede-guard.pin` mismatch for 6 guard files modified
    Dec 8–18 (`Statements.lean`, `lean-code.pl`, `meta-audit.sh`, `meta-files.txt`,
    `scan-seeds.sh`, `test-multimodule.sh`); `core.hooksPath` is `scripts/githooks` and no guard
    files differ from `HEAD`.
- **Queued after active workstreams:**
  1. **Auditability / reviewable-surface report (`scripts/audit-surface.sh` + `scripts/lib/Statements.lean --surface` + `scripts/loc.sh` breakdown):**
     report `Defs / ThmStmts / ProofBodies` code lines per compiler directory, and walk the
     transitive statement-type closure of the headline theorems (`x64_headline`, `a64_headline`,
     `rv64_headline`, `a64_macos_headline`, `x64_windows_headline`, and `*_cheadline` pinned in
     `Tests/Axioms.lean`) via `Statements.lean --surface` (documenting the read-only flag in
     `doc/decisions.md`), showing the exact definitions a reviewer must read to understand what the
     headline theorems claim, separate from subordinate lemmas and proof bodies.
  2. **Apply `lean-fmt` (`~/.local/bin/lean-fmt`, `line-width = 100`) across the compiler** once
     Workstreams A–D land, superseding the 6 pre-batch formatting branches (owner approved
     150,000 LOC ceiling on 2026-12-24).
  3. **Tighten compiler modules off blanket `@[expose] public section`:**
     migrate the ~320 compiler files (`Core/`, `Compile/`, `Backend/`, `Target/`, `Object/`,
     `Link/`, `Translate/`, and `Meta/` where applicable) off blanket `public section`, marking
     internal helper theorems, proof-only invariants, and non-exported definitions `private` so
     `public` marks real cross-module interfaces and pass/headline theorems (and rebuilds shrink),
     and measure the reduction in exported theorems/declarations with `scripts/audit-surface.sh`.
  4. **Ergonomics (`Result` propagation sugar in `mp def` + `Monad Parser` for pure specs):**
     add Swift-like leading `try` propagation sugar (`let x := try e` and statement-form `try e`
     without `catch`/`finally`, keeping `try ... catch` refused) in `Millipede/Meta/Check.lean`,
     desugaring cleanly to `match e with | err e => return err e | ok x => ...` and preserving
     linearity, borrow checking, `atomic`, and `vcgen` behavior with zero Core changes; convert
     `Millipede/Lib/Parser.lean`'s `abbrev Parser` to `@[expose] public def Parser` with `Monad`
     and `Alternative` instances and migrate pure spec parsers in `Examples/` off raw
     `bindP`/`pureP`/`failP`.
- **Deferred owner decision:**
  - SIMD (`doc/plans/simd.md`) remains deferred per `DECISIONS.md` #39 and `SIMD_PLAN.md`.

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
