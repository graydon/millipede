# Work list

This file is the coordinator's live runbook and execution queue, kept so work can resume after an
interruption. Compiler, cost, proof-automation, and language backlog items live in
`doc/agents/NEXT.md`; detailed verification theorem specs, TCB boundaries, dependency layers, and
Section 4 bug details for the active roadmap live in `doc/plans/theorem_shopping_list.md`; active
SSH Stage 4 work lives in `doc/plans/ssh.md`; deferred designs live in `doc/plans/simd.md` and
`doc/plans/nebula_evaluation.md`; standing rules, optimiser constraints, and feature notes live
in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `0d13db3a` (`main`, `gate: green` 28/28, `test-rv32: green`), `compiler` is `135,645` LOC
(`<= 150,000`, `lean-fmt` formatted), `stdlib` is `26,204` LOC, `examples` is `63,229` LOC, and
`tests` is `16,590` LOC. All 6 verified targets (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`,
`riscv32-linux`, `arm64-macos`, `x86_64-windows`) have 3-axiom / `bv_decide`-axiom headline
theorems (`CHeadline` on Linux and arm64 macOS).

Current baseline on `main`: 6-target compiler + `Backend/Pipeline/` optimiser (`FrameMem`,
`Rotate`, `Peephole`) + shared `Target/RV/` core; `Lib/Parser`, `{ℓ : Secrecy}` `Lib/Codec`,
`mp codec`, `try?` sugar, `mp_auto_loops`, and struct-field slicing; ELF 32/64-bit `Obj.WordWidth`
symmetry and width-parameterized codecs; `F4.1`/`F4.2` canonical parser non-malleability and
`Map.toAssoc`; per-field `Secret` labels in `Meta` (`Track 1D`, Core per-field followup queued);
8 promoted native Linux `mp extern syscall`s (`Track 1C-Part1`); and SSH Stages 1–3.

## In flight & next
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
  - **Track 1B-Crc32 (`3b7ff7f4` -> `0d13db3a`):** landed on `main` (`Lib/Crc32.lean` extracted;
    `Gzip/`, `Lz4/`, `Tests/Programs/{CostSized,Network}.lean`, and `scripts/test-examples.sh`
    migrated; `gate: green` 28/28)
  - **Track 1D-Followup (`taskset -c 6-11`):** Core per-field `LabelCheck` + `LabelSound`
    generalization (removing `info.perField` bypass in `Compile/LabelCheck.lean`) — running
  - **Track NEXT-CostBounds (`3554f312`):** in `merge-worktree` gate (`task-1802`)
  - **Track NEXT-CostSized (`taskset -c 24-29`):** symbolic slice/struct-field loop cost bounds in
    `Core/CostSized.lean` and `Tests/Programs/CostSized.lean` (`doc/agents/NEXT.md`) — running
  - **Track NEXT-CT-Core (`taskset -c 30-35`):** `Core/Leakage.lean` + `Compile/CtSound.lean`
    proving `LabelCheck.ctCheck` preserves Core leakage traces (`D3` / `doc/agents/NEXT.md`) —
    running
  - **Track Lib-MlKemSpec (`taskset -c 36-41`):** FIPS 203 pure spec & refinement for
    `Lib/Crypto/MlKem.lean` (`mlKem{KeyGen,Encaps,Decaps}Internal`, `ek` modulus check, FO
    implicit rejection; Section 4 #9) — running
  - **Post-Land Hygiene Cleanup (`00822598` -> `084e17ac`):** landed on `main` (`gate: green` 28/28)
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
  - **SIMD (`doc/plans/simd.md`):** remains deferred per `DECISIONS.md` item 39.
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
