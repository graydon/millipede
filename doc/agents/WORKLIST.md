# Work list

This file is the coordinator's plan and to-do list, kept so that the work can resume after an
interruption. The design of the optimiser is in `OPT_PLAN.md` and the verdicts of finished work
are in `EXTENSIONS_PLAN.md` under "Results for the owner".

## State of main

At `c69f0996` (`main`, `gate: green` 27/27), `compiler` is `135,306` LOC (`<= 150,000`, `lean-fmt`
formatted), `stdlib` is `25,534` LOC, `examples` is `63,229` LOC, and `tests` is `16,239` LOC.
`audit-surface.sh`: `2,398` non-private / `2,296` private compiler theorems (`11,912`
non-private / `16,294` private in Lean env; `5,831` Millipede constants in 9-headline closure).
`scripts/test-generated.sh` is scoped to `Millipede/Tests/*.lean` (`572` functions).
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
  - **Workstream B (`e50664ba`):** Declarative `mp codec` command (`Meta/Codec.lean`, `Meta.lean`,
    `Tests/Programs/MetaCodec.lean`, `Tests/Programs.lean`).
  - **Wave 2A — Auditability (`09d2fc56`):** `scripts/lib/Statements.lean --surface`,
    `scripts/audit-surface.sh`, `scripts/loc.sh --breakdown`, and `doc/decisions.md` note.
  - **Wave 2A — Ergonomics (`b1bbdb81`):** Swift-like leading `try` in `Meta/Check.lean` and
    `Monad Parser` / `Alternative Parser` in `Lib/Parser.lean` (`Tests/MetaErgonomics.lean`,
    `Tests/LibCodec.lean`, `Examples/Ssh/Channel.lean`).
  - **Wave 2B (`50b7eca1`):** Applied `~/.local/bin/lean-fmt` (`line-width = 100`) across 351
    compiler files (`compiler 122,738` LOC) and removed the 6 stale pre-batch formatting branches.
  - **Wave 2C (`dfa29fde`, `e47b79be`, `c2421bc7`, `91c42624`):** Tightened `Link` (27 files),
    `Object` (27 files), `Backend` (56 files), `Core` (22 files), `Translate` (3 files),
    `Target` (84 files), and `Compile` (81 files) off blanket `@[expose] public section`
    (`2,337` non-private / `2,294` private theorems, down from `3,977` / `590`).
  - **Wave 2D — Sugar Migration 1 (`fb854b28`):** Migrated `Examples/Ssh/*` (`Channel`, `Keys`,
    `Sftp`, `Transport`, `KexAuth`, `Session`, `SshServer`, `SshClient`) to `Monad Parser` `do`
    notation and Swift-like `try`.
  - **Wave 2D — Sugar Migration 2 (`093a3646`):** Migrated `Kv/{KvProto,KvStore}`, `Lz4Frame`,
    `Wg/{WgConfig,WgText}`, `LruCache`, `Crypto/Record`, `Lib/BufIo`, and `Tests/LibCodec` to
    `Monad Parser` `do` notation and Swift-like `try`.
  - **Prefix `try?` syntax (`3b3d5382`):** Switched `Result` early-return sugar in `mp def` from
    3-line `try` to 1-line prefix `try?` (`Meta/{Ops,Check}.lean`, `Tests/`, `Lib/`, `Examples/`).
  - **32-bit Stage 2 (`3e7e4d50`):** `Obj.Machine.riscv32`, `RelocKind.abs32`, and ELF32
    codecs/decoder/loader proofs in `Millipede/Object/`.
  - **SSH Stage 1 (`04f9ca75`):** named constants, deduplicated CT byte comparisons & shared
    `Session` helpers, `Channel.encodeChannelRequestExec` wiring, `mp guard SessionPhase`, and
    coupled `ServerRoot.Inv`/`ClientRoot.Inv` invariants in `Examples/Ssh/`.
  - **SSH Stage 2 (`932b946d`):** `mp_getrandom`, `mlkem768x25519-sha256` KEX + exchange hash `H`,
    `chacha20-poly1305@openssh.com` AEAD framing (`CipherState` + `mp guard`), and Ed25519
    host/user-auth signature verification under `Secret UInt8` + `mp.constantTime`.
  - **Struct-field slicing (`7912febf`):** `&b.data[lo...<hi]` / `&mut b.data[lo...<hi]`
    verified in `Millipede/Meta/` + `k.refuse` alias fix in `Slice.lean` + `Tests/MetaSlice.lean`.
  - **32-bit Stage 4 (`2c6a2657`):** `Millipede/Target/RV32/` (RV32IM `Instr`, `Encode`/`Decode`,
    `RoundTrip`, `Sem`, `Frame`, `Select`, `SelProof`, `Toolchain`, `LinkFacts`) + `Tests/RV32*`.
  - **Warning cleanup & Target proof refactor (`2c6a2657`):** zero `unusedSimpArgs`/`unusedVariables`
    warnings in `Lib/Codec` + `Target/{RV64,X64}`, and factored `kRun_binWithRcx` in `SelOkBin`.
  - **32-bit Stage 5 prep (`bbf083f5`):** generalized `Loader.StackPlaced`, `ObjectFormat`, and
    `Link.Reactor`/`Placed`/`Built` over `wordBits`, added `RV32/ReactorRun.lean`, and updated
    `Tests/LinkScope.lean`.
  - **Backend proof deduplication (`bbf083f5`):** factored `simplifyBin_eval` in
    `Backend/Pipeline/Peephole.lean` (`-279` LOC).
  - **LZ4 Frame spec & round-trip (`e79b58cb`):** added `UnpackChain`, `FrameChain.unpack`, and
    `pack_unpack_frame_runtime` in `Examples/Lz4/Lz4RoundTrip.lean` + `Tests/Programs/Lz4.lean`.
  - **Shared `Target/RV/` core refactor (`fe0180f8`):** extracted 19 shared modules under
    `Millipede/Target/RV/` across `RV32/` and `RV64/`, shared `Tests/RVSamplesCommon.lean`,
    factored `rol32_runs`/`divRem_runs` & `divRemOpOf`, and fixed `ExecGen` (`-1,479` LOC in
    `Target/`, `-36` LOC in `tests/`).
  - **Meta visibility tightening (`dfc503fe`):** tightened 18 `Millipede/Meta/*.lean` files off
    blanket `public section` (`Meta NonPriv: 270 -> 256`, `Priv: 1 -> 15`).
  - **X64/A64 proof deduplication (`3921b170`):** factored `MacosProofs`, `SelPatternsOps`,
    `WindowsHeadline`, `WindowsProgram`, `WindowsProofs`, and `WindowsTarget` (`-26` LOC).
  - **SSH Stage 3 (`5820a9de`):** TCP (`mp_listen`/`mp_accept`/`setsockopt`), OpenSSH key-file
    loading, jailed filesystem SFTP v3 (`jailedPath_confined` + pre-auth `Trace` confinement),
    and TCP SFTP roundtrip + traversal rejection tests.
  - **32-bit Stage 3 (`c69f0996`):** generalized `Core/{Value,Sem}`, `Compile/{Driver,Lower,LowerScalar,LowerCorrect,CCallProof,LowerSim*}`
    (with `LowerSimWide*`) and `Link/{Canonical,CoreChain,Determined}` to `Core.Width.w32` +
    `Tests/Lower32.lean`.
  - **Loop relation & `keeps` (`d68d670c`):** `Loop.runAuto`, `Guard.runAuto_tracks`, and
    `mp_auto_loops` across `Meta/{LoopInvariant,Carry,Proofs,Keeps,Command}.lean` +
    `Tests/MetaPlace.lean`.
  - **32-bit Stage 5 (`a4f83eb1`, completing `doc/plans/32bit.md`):** generalized
    `TypeSound*`/`CCallProof`/`LabelSound*`/`Link*` over `width`, added `RV32/CHeadline.lean`
    (`rv32_headline`, `rv32_ccall`, `rv32_cheadline`), wired `RV32.linuxToolchain` into
    `Target.lean` + `lakefile.toml`, and verified ELF32 binaries under `qemu-riscv32`
    (`scripts/test-rv32.sh`).
  - **Track 1A — `F4.1`/`F4.2` (`a0a0e057`):** generic `Canonical` non-malleability combinators
    in `Lib/{Parser,Codec}.lean` + `Map.toAssoc` functional refinement in `Lib/Map.lean` +
    `Tests/{LibCodec,LibMap}.lean`.
- **Active workstreams:**
  - **SSH Stage 4 (`doc/plans/ssh.md`):** interactive PTY & shell forwarding (`/dev/ptmx`,
    `TIOCGPTN`/`TIOCSPTLCK`/`TIOCSWINSZ`, `TCGETS`/`TCSETS`, `fork`/`setsid`/`execve`/`waitpid`,
    `poll` multiplexing loop) (`taskset -c 0-5`) — running
  - **Track 1D — Per-field `Secret` & `D3` CT/declassify audit (`taskset -c 6-11`):**
    `Meta/Label.lean` per-field secrecy / secret-root support + static Core `mp.constantTime` &
    declassification-minimization audit — running
- **Standing crons:**
  - **Hourly watchdog & parallelism (`0 * * * *`):** checks for stuck/spinning `lean` processes
    (`> 45m`), duplicate `lake` trees, RAM headroom (`< 110 GiB`), and keeps 3–4 disjoint
    workstreams active when `< 90 GiB` is used.
  - **6-hour code-hygiene audit (`0 */6 * * *`):** Last audit at `665cd1e6` (2026-12-26T00:30Z,
    covering `b07c9d35..665cd1e6` via `c225c73d`): `Lz4RoundTrip.lean`, `Target/RV/`, and
    `X64/A64` dedup are clean; flagged SSH Stage 3 duplication/boilerplate/magic literals across
    `Examples/Ssh/{SshServer,SshClient,Session,Sftp}.lean` and `scripts/examples/sys.c` (overlaps
    active SSH Stage 4). Folded into Track 1C & Track 2S Pass S1 after SSH Stage 4 lands.
  - **12-hour modularity audit (`0 */12 * * *`):** Last scheduled audit at `824f573c` (2026-12-26T01:40Z,
    covering `7d986cbb..824f573c`): **CLEAN**. `test-modularity.sh`, `test-ref-guard.sh`,
    `test-scan-seeds.sh` (10 seeds), `test-meta-audit.sh` (591 modules audited, 0 findings; 13+4
    seeded refusals ok), and independent `research` diff review (`ba3500cf`) all pass.
    `check-hooks.sh` reports only the pre-existing Dec 8 `/home/dev/.millipede-guard.pin` mismatch
    for the 6 guard files modified Dec 8–18 (`Statements.lean`, `lean-code.pl`, `meta-audit.sh`,
    `meta-files.txt`, `scan-seeds.sh`, `test-multimodule.sh`); `core.hooksPath` is
    `scripts/githooks` and no guard files changed since `7d986cbb` or differ from `HEAD`.
- **Queued consolidated roadmap (owner-approved, bottom-up, batched to avoid throwaway work):**
  1. **Track 1B (after SSH Stage 4 lands):** Move CRC-32 (`Net.Udp`) → `Lib/Crc32.lean`; move
     `Examples/Crypto/*` (`Aead`/`Poly1305` + `aeadOpen_some_iff`, `Blake2s`/`Hkdf`, `X25519`) →
     `Lib/Crypto/` with `Field25519` dedup and remove redundant `CtB`/`Record`; delete
     `Examples/{Lru,Kv,Net,Servers,Sums,Small,Crypto}/` and update `Tests/` & `scripts/` fixtures
     cleanly with zero weakened guards.
  3. **Track 1C (after SSH Stage 4 lands):** `F5` — harden `scripts/examples/sys.c`
     (`openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)`, embedded-NUL guards, `copy_cstr`/named
     constants), promote clean pure-slice Linux syscalls to verified `mp extern syscall`s, expose
     `e.call.args` on file I/O shims, and add `SysShimSpec`.
  4. **Track 2W (after Layer 1):** WireGuard combined passes — Pass W1 (Sec 4 #8 fixes +
     `WgCookie` proofs + responder cookie load-shedding + `WgRoute` bit proofs + unified `WgProto`
     trace theorems `C2`, `C3`, `C4`, `C5` expiry/`D2`, `D1`/`D3`, `F1`); Pass W2 (`C1`
     `Noise_IKpsk2` functional refinement + `C5` two-peer UDP coupling).
  5. **Track 2S (after Layer 1):** SSH & SFTP combined passes — Pass S1 (Sec 4 #1–#6 fixes +
     stale comments `6b4aa975` + 6h hygiene `c225c73d` + `strict-kex`/OpenSSH AEAD framing +
     `rootFd`/`openat2` + handle ownership/mode/close-on-error + `Secret` keys/zeroization +
     unified `sshServer`/`sshClient` trace theorems `A1`, `A3`, `A4`, `B1`, `B2`, `B3`, `D1`,
     `D2`, `D3`, `F1`); Pass S2 (`A2` session-bound crypto auth refinement + `A5` two-party
     `sshServer ↔ sshClient` coupling).
- **Deferred / Postponed:**
  - **Nebula (`slackhq/nebula`):** postponed for a subsequent week.
  - **Theme E (`E1`–`E4` algebraic crypto proofs):** deferred unless requested later (`A2`/`C1`
    refine against pure specs and parameterize on DH commutativity).
  - **SIMD (`doc/plans/simd.md`):** remains deferred per `DECISIONS.md` #39 and `SIMD_PLAN.md`.
  - **Skipped:** `F2`, `F3`, `F4` part 3, and `Lz4` trace obligations.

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
