# Work list

This file is the coordinator's plan and to-do list, kept so that the work can resume after an
interruption. The design of the optimiser is in `OPT_PLAN.md`, the verdicts of finished work
are in `EXTENSIONS_PLAN.md` under "Results for the owner", and the detailed verification theorem
specs, TCB boundaries, dependency graph, and Section 4 bug list for the active roadmap live in
`doc/plans/theorem_shopping_list.md` (with the deferred Nebula evaluation in
`doc/plans/nebula_evaluation.md`).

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
  - **Track 1D — Per-field `Secret` & `D3` CT/declassify audit (`d082bb37`):** per-field secrecy
    in `Meta/Label.lean` / `Compile/LabelCheck.lean` + `ctCheck`/`coreReleasesAllowed`/
    `auditProgram` + `Tests/MetaLabels.lean`.
  - **Object/ELF 32/64-bit Symmetry Cleanup (`889b5bab`):** replaced `Machine.is32Bit` with
    `Obj.WordWidth` (`w32`/`w64`), unified `Machine.ofNumber`, renamed `Millipede/Object/`
    pairs symmetrically (`*64`/`*32`), and updated docstrings across 18 files.
  - **Compile Hygiene Refactor (`db1dce6c`):** 6h audit (`7769a041`) cleanup across 11 files in
    `Millipede/Compile/{Lower*,CCallProof}` + `Core/Sem.lean` (deduplicated
    `binWide_bits_reaches`/`Reaches.ite_false`/`two_pow_{32,64}`/`divMod_i64`, named `u32Mask`
    & `2^32`/`2^64`, and split overlong proofs).
  - **ELF 32/64-bit Width-Parameterization Refactor (`cb1d2c09`):** factored ELF32/ELF64
    layout constants and 4 entry-level leaf codecs on `Obj.WordWidth`, collapsing duplicated
    writer/reader/loader definitions and proofs across `Millipede/Object/Elf*.lean` (`-940`
    `Object` LOC).
  - **Track 1C-Part1 (`f160cd6e`):** promoted `lseek`, `pread64`, `pwrite64`, `listen`, `setsid`,
    `getdents64`, `getrandom`, `dup3` to verified `mp extern syscall`s across all 4 Linux targets
    (`Compile/Syscall.lean`, `Backend/LinuxSyscall.lean`, `Tests/LinkChecks.lean`).
- **Active workstreams:**
  - **SSH Stage 4 (`doc/plans/ssh.md`):** interactive PTY & shell forwarding (`/dev/ptmx`,
    `TIOCGPTN`/`TIOCSPTLCK`/`TIOCSWINSZ`, `TCGETS`/`TCSETS`, `fork`/`setsid`/`execve`/`waitpid`,
    `poll` multiplexing loop) (`taskset -c 0-5`) — running
  - **Track 2W Pass W1 (`taskset -c 12-17`):** `WgCookie` proofs + responder cookie
    load-shedding + `WgRoute` bit proofs + `Secret` peer keys + `WgProto`/`Headline.Holds`
    trace theorems (`C2`, `C3`, `C4`, `C5` expiry/`D2`, `D1`/`D3`, `F1`) — running
  - **Track 2S-Prep (`taskset -c 18-23`):** `E5.1` (`aeadOpen_some_iff`), `A3.4` canonical parser
    non-malleability, `A3.1` `strict-kex` pure helpers, `B3` `parseDirents64`, `B2` handle/FD
    model, `D2` key zeroizer posts, and `A2`/`A4` crypto specs (disjoint from `Session`/`SshServer`/`SshClient`) — running
  - **Track 1B-Crc32 (`taskset -c 6-11`):** extract `Lib/Crc32.lean` from `Examples/Net/Udp.lean`
    and migrate `Gzip/`, `Lz4/`, and `Tests/Programs/{CostSized,Network}.lean` — running
  - **Track NEXT-CostBounds (`taskset -c 24-29`):** per-instruction Lin `maxInstrLen` bound in
    `Backend/Sel{Step,Runs,Compose,Sim}.lean`, `Compile/Driver.lean`, `Link/`, and
    `Tests/Programs/CostCalls.lean` (`doc/agents/NEXT.md`) — running
  - **Track NEXT-CT-Core (`taskset -c 30-35`):** `Core/Leakage.lean` + `Compile/CtSound.lean`
    proving `LabelCheck.ctCheck` preserves Core leakage traces (`D3` / `doc/agents/NEXT.md`) —
    running
  - **Track Lib-MlKemSpec (`taskset -c 36-41`):** FIPS 203 pure spec & refinement for
    `Lib/Crypto/MlKem.lean` (`mlKem{KeyGen,Encaps,Decaps}Internal`, `ek` modulus check, FO
    implicit rejection; Section 4 #9) — running
  - **Post-Land Hygiene Cleanup (`00822598`):** in `merge-worktree` gate (`task-1652`)
- **Standing crons:**
  - **Hourly watchdog & parallelism (`0 * * * *`):** checks for stuck/spinning `lean` processes
    (`> 45m`), duplicate `lake` trees, RAM headroom (`< 110 GiB`), and keeps 3–4 disjoint
    workstreams active when `< 90 GiB` is used.
  - **6-hour code-hygiene audit (`0 */6 * * *`):** Last audit at `89b0cb25` (2026-12-26T12:30Z,
    covering `00c7f612..89b0cb25` via `3605073d`): `Object/{Obj,Elf,ElfReadProofs,ElfLoadProofs}`,
    `Meta/{Registry,Command}`, and `LowerScalar`/`LowerSimBytes` are clean; flagged raw reloc/ELF
    offset/4294967296 literals in `ElfRead`/`Dwarf`/`LowerSim*`, duplicated `checkElfIdent`/
    `ctPlaceOk_iff_index_false`/`exprLabelTree`/`linuxSyscallArity`/`genericNumber`, and
    `Dwarf.load_executableBytes_eq` (172 lines). Disjoint cleanup subagent launched
    (`taskset -c 6-11`); earlier SSH Stage 3 findings (`c225c73d`) remain folded into Track 1C
    & Track 2S Pass S1 after SSH Stage 4 lands.
  - **12-hour modularity audit (`0 */12 * * *`):** Last scheduled audit at `373e1af0` (2026-12-26T13:40Z,
    covering `824f573c..373e1af0`): **CLEAN**. `test-modularity.sh`, `test-ref-guard.sh`,
    `test-scan-seeds.sh` (10 seeds), `test-meta-audit.sh` (593 modules audited, 0 findings; 13+4
    seeded refusals ok), and independent `research` diff review (`6d17dd1c`) all pass.
    `check-hooks.sh` reports only the pre-existing Dec 8 `/home/dev/.millipede-guard.pin` mismatch
    for the 6 guard files modified Dec 8–18 (`Statements.lean`, `lean-code.pl`, `meta-audit.sh`,
    `meta-files.txt`, `scan-seeds.sh`, `test-multimodule.sh`); `core.hooksPath` is
    `scripts/githooks` and no guard files changed since `824f573c` or differ from `HEAD`.
- **Queued consolidated roadmap (self-contained, bottom-up, batched to avoid throwaway work):**
  - *Reference:* Subagents executing Tracks 1A–1D, 2W, and 2S MUST consult
    `doc/plans/theorem_shopping_list.md` for full theorem sketches, TCB boundaries, required
    infrastructure, dependency layers, and Section 4 bug details (notably items `A1`–`A5`,
    `B1`–`B3`, `C1`–`C5`, `D1`–`D3`, `E5` part 1, `F1`, `F4.1`/`F4.2`, `F5`, and Section 4
    #1–#9).
  0. **Track 1D-Followup (after `01b26648` hygiene cleanup lands) — Core per-field `LabelCheck` + `LabelSound`:**
     - Generalize `Compile/LabelCheck.lean` (`Cell` / `fnOk`) and `Compile/LabelSound*.lean` to
       check per-field `Secret` struct labels in Core (removing the `info.perField` bypass at
       `Compile/LabelCheck.lean:535`) so `LabelSound.statement` covers reactor functions with
       `Secret` struct fields (`D1`).
  1. **Track 1B (after SSH Stage 4 lands) — Examples pruning & `Lib/Crypto` consolidation:**
     - Move CRC-32 (`Examples/Net/Udp.lean`) → `Millipede/Lib/Crc32.lean` (updating `Gzip/` &
       `Lz4/`).
     - Move `Examples/Crypto/*` (`Aead`/`AeadFacts`/`AeadProof`/`Poly1305`/`CtA`/`Rfc8439`,
       `Blake2s`/`Hkdf`/`Rfc7693`, `X25519`/`Rfc7748`) → `Millipede/Lib/Crypto/`, deduplicate
       `Examples/Crypto/Field25519.lean` vs `Lib/Crypto/Field25519.lean`, add `aeadOpen_some_iff`
       + `out' = out` on tag mismatch (`E5` part 1), and delete redundant `CtB.lean` &
       `Record.lean`.
     - Delete `Millipede/Examples/{Lru,Kv,Net,Servers,Sums,Small,Crypto}/` and update
       `Millipede/Examples.lean`, `Millipede/Tests/` (preserving compiler/cost/program tests via
       clean fixtures), and `scripts/` with zero weakened guards.
  2. **Track 1C (after SSH Stage 4 lands) — `F5` Syscall-shim hardening & TCB reduction:**
     - Fix `scripts/examples/sys.c` (`AT_FDCWD` symlink-escape hole in `mp_open` → `openat2`
       with `RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS` or `O_NOFOLLOW` from `rootFd`; add
       embedded-NUL guards in `mp_open`/`mp_lstat_path`/`mp_mkdirat`/`mp_unlinkat`/`mp_renameat`;
       factor `copy_cstr` & named errno/stat constants from 6h hygiene audit `c225c73d`).
     - Promote clean pure-slice Linux syscalls (`getrandom`, `listen`, `accept`, `lseek`,
       `pread64`, `pwrite64`, `mkdirat`, `unlinkat`, `renameat`, `getdents64`) to verified
       `mp extern syscall`s across `Target/{X64,A64,RV64}/Syscall.lean` + `Lib/Sys.lean` where
       clean; expose `e.call.args` on `tryPread`/`tryPwrite`/`tryFstatSize`/`tryGetdents64` for
       FD tracking; add `SysShimSpec` + differential checks for remaining `sys.c` shims.
  3. **Track 2W (after Layer 1) — WireGuard combined verification passes (`Millipede/Examples/Wg/`):**
     - *Pass W1 (bugs + trace security + hygiene):* Fix Section 4 #8 gaps (`WgCookie.lean` proofs
       for `hchacha20`, `xaeadSeal`/`xaeadOpen`, `cookieKey`/`makeCookie`/`sealCookie`/`openCookie`,
       `mac1Ok`/`mac2Ok`; replace non-CT `sameAt` with `Codec.ctEqMask`; wire responder cookie
       load-shedding; remove `storeKey` public release using `Secret` fields from Track 1D;
       prove `WgRoute` `addRoute`/`dstKey`/`srcKey` RFC CIDR/header bit-level specs). Lift into
       `WgProto` + `Headline.Holds` trace theorems:
       - `C2`: Inbound/outbound CryptoKey `AllowedIPs` routing down to TUN `fdWrite`/`mp_send`.
       - `C3`: Transport anti-replay (counter marked strictly after `openMsg`, no counter causes
         two TUN writes) + `stampAfter` TAI64N strict monotonicity on accepted type-1 init.
       - `C4`: Cookie anti-amplification UDP bound (`≤ 64/148` cookie reply, `0` sends/`0` DH on
         bad `mac1`).
       - `C5` (expiry) & `D2`: `clock_gettime` 180s `rejectAfterTime` enforcement + key
         zeroization on expiry/rekey/exit.
       - `D1` & `D3`: `LabelSound` zero-key-leakage + no plaintext TUN packet on UDP +
         `mp.constantTime` / minimal-declassification audit.
       - `F1`: Invalid datagrams leave all peer `cur`/`prev`/`window`/`mon` state untouched and
         exhausted peer/route tables fail closed.
     - *Pass W2 (handshake & coupling):* `C1` (`Noise_IKpsk2` pure-spec refinement for
       `WgHandshake`/`WgResponder`, parameterized on X25519 DH commutativity) + `C5` (two-peer
       compiled `wg` coupling over reordering UDP).
  4. **Track 2S (after Layer 1) — SSH & SFTP combined verification passes (`Millipede/Examples/Ssh/`):**
     - *Pass S1 (bugs + hygiene + trace security):* Fix all Section 4 #1–#6 gaps (`SshServer`
       `mp program` `trace` clause covering all 7 FS externs; remove/gate silent
       `serverInitDefaultKeys` `0x31`/`0x42` fallback behind `keysLoaded`; call
       `serverSftpCloseAllHandles` on all error paths + track `canRead`/`canWrite` in
       `HandleTable`; `strict-kex` + `first_kex_packet_follows` + check `"ssh-userauth"` service
       name + expose `NegotiatedKex` from `sessionNegotiateKex`; OpenSSH-standard
       `chacha20-poly1305@openssh.com` dual-key length encryption + BE `seq` + non-zero padding;
       move `hostSk`/`userSk`/`encKeyBytes`/`decKeyBytes` to `Secret` fields + add zeroization
       postconditions & scrub `trBuf`/`dk`/`xSkS`/`rawK`; enable `set_option mp.constantTime
       true`; apply `6b4aa975` stale-comment/dead-code cleanup and `c225c73d` 6h hygiene
       refactor). Prove over `Headline.Holds`:
       - `A1`: Pre-auth confinement of all 7 FS externs across `serverStep`/`sshServer`.
       - `A3`: `strict-kex` Terrapin prefix-truncation impossibility + no algorithm downgrade +
         canonical parser non-malleability (`Transport`, `Keys`, `KexAuth`, `Sftp` via `F4.1`).
       - `A4`: Trace-level AEAD nonce uniqueness & monotonic `seq < sshSeqMax`, no plaintext
         fallback after `NEWKEYS`, and bounded rekeying.
       - `B1`: Syscall-trace path-jail confinement (`rootFd` + `openat2` / `O_NOFOLLOW` relative
         paths only).
       - `B2`: `FdTracker` handle/FD ownership, injectivity, mode discipline, no use-after-close,
         and zero leaked FDs on exit.
       - `B3`: `getdents64` pure spec + `FXP_NAME` refinement (no stale stack byte leak).
       - `D1`, `D2`, `D3`, `F1`: `LabelSound` zero-key-leakage + no-plaintext-after-`NEWKEYS`,
         zeroization, `mp.constantTime`/declassify audit, bounded pre-auth crypto & handle
         exhaustion non-interference.
     - *Pass S2 (auth & two-party coupling):* `A2` (session-bound Ed25519 host/user-auth
       refinement against pure `Ed25519`/`Sha256`/`MlKem` specs, parameterized on X25519 DH
       commutativity) + `A5` (full `sshGlobalFull` two-party coupling `sshServer ↔ sshClient` +
       `SshServer`/`SshClient` SFTP encoder refinement).
- **Deferred / Postponed / Skipped:**
  - **Nebula (`slackhq/nebula`):** postponed for a subsequent week (see `doc/plans/nebula_evaluation.md`).
  - **Theme E (`E1`–`E4` algebraic crypto proofs: Ed25519 group law, ML-KEM-768/ML-DSA full math,
    X25519 DH commutativity):** deferred unless requested later (`A2`/`C1` refine against pure
    specs and parameterize on DH commutativity).
  - **SIMD (`doc/plans/simd.md`):** remains deferred per `DECISIONS.md` #39 and `SIMD_PLAN.md`.
  - **Skipped:** `F2` (`Lz4` CLI trace theorems), `F3` (`Kv` linearizability), `F4.3` (`LruServer`
    trace lift), and `Lz4` trace obligations (Section 4 #10).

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
