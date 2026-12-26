# Curated Shopping List of Unproved, Unplanned End-to-End Theorems in Millipede

Surveyed against `main` ([Millipede/Examples/Ssh/](../../Millipede/Examples/Ssh), [Millipede/Examples/Wg/](../../Millipede/Examples/Wg), [Millipede/Examples/Crypto/](../../Millipede/Examples/Crypto), [Millipede/Lib/Crypto/](../../Millipede/Lib/Crypto), [Millipede/Lib/](../../Millipede/Lib), [Millipede/Meta/](../../Millipede/Meta), [Millipede/Link/](../../Millipede/Link), [Millipede/Compile/](../../Millipede/Compile), [scripts/examples/sys.c](../../scripts/examples/sys.c), [doc/plans/ssh.md](../../doc/plans/ssh.md), [doc/agents/NEXT.md](../../doc/agents/NEXT.md), [doc/agents/WORKLIST.md](../../doc/agents/WORKLIST.md), and `doc/claims/*`).

---

## 0. Grounding: Verification Primitives, TCB Boundaries & What Is Already Proved / Planned

### What the compiler headline carries to machine bytes
- **`Link.Headline.Holds`** ([Millipede/Link/Headline.lean](../../Millipede/Link/Headline.lean)), proved via `Compose.x64_headline` / `a64_headline` / `rv64_headline` / `a64_macos_headline` / `x64_windows_headline` and **`Headline.CStatement`** ([Millipede/Link/CTable.lean](../../Millipede/Link/CTable.lean), proved for `X64.link`, `A64.link`, `RV64.link`, `A64.macos` — *not* `X64.windows`):
  - Machine never gets stuck; exact finite prefix trace equivalence with source reactor under every oracle (`Headline.Holds.traces`); stack pointer within `built.stackBound`; step count within `built.stepBound`.
  - **`Headline.Holds.prefixTraces_of_invariant`** ([Millipede/Link/Traces.lean](../../Millipede/Link/Traces.lean)) lifts any `Trace.Gives` / `Trace.Monitor.Accepts` invariant of a `mp program` directly to compiled machine trace prefixes.
- **Other `Meta/` / `Compile/` primitives:**
  - `mp guard` ([Millipede/Meta/Guard.lean](../../Millipede/Meta/Guard.lean)): `ops ... rel R`, `step P`, `once`, `frozen`, generating `f.keeps` and `Steps.recall` / `Runs.recall`.
  - `Trace.Monitor` & `Monitor.project` / `project_coupled` ([Millipede/Meta/Trace.lean](../../Millipede/Meta/Trace.lean), [Millipede/Meta/TwoParty.lean](../../Millipede/Meta/TwoParty.lean)).
  - `Cap c` / `effects [...]` ([Millipede/Meta/Capability.lean](../../Millipede/Meta/Capability.lean)): compile-time authority gating + `Core.Fn.meaning_appendsOnly` (erased before Core).
  - **`LabelSound.statement`** ([Millipede/Compile/LabelSound.lean](../../Millipede/Compile/LabelSound.lean), [doc/claims/front.md](../../doc/claims/front.md)): **ALREADY PROVED** at Core for *information-flow noninterference* (public trace, public result, public finals do not depend on secret inputs, modulo `declassify`, trusting extern labels and assuming no secret local array slice-length leak).
  - **NOT proved at compiler level:** *Constant-time leakage noninterference* (branches, memory addresses, `ctVariableLatency = [.div, .mod]` preserved down to machine bytes) — explicitly noted as a compiler gap in [doc/agents/NEXT.md](../../doc/agents/NEXT.md).

### Key TCB boundaries & real-world gaps found in `sys.c` / `Lib/Sys.lean`
Every theorem invoking `Headline.CStatement` trusts:
1. Lean kernel/compiler, target ISA/syscall/ELF-loader models, and declared contracts/cost/stack of every `mp extern c` unit.
2. **[scripts/examples/sys.c](../../scripts/examples/sys.c) raw-syscall shims** (no Lean proof links C body to [Millipede/Lib/Sys.lean](../../Millipede/Lib/Sys.lean) contracts):
   - `mp_open`: calls `openat(AT_FDCWD, name, flags, mode)` — **no `O_NOFOLLOW`, no `openat2(RESOLVE_BENEATH)`** (intermediate or final symlinks inside SFTP root escape the jail!).
   - `mp_lstat_path`: uses `AT_SYMLINK_NOFOLLOW` on the final component only (not intermediate directory symlinks).
   - `mp_getrandom`: returns raw kernel byte count (`syscall 318`); cryptographic entropy/unpredictability is strictly an oracle assumption.
   - `mp_mkdirat`, `mp_unlinkat`, `mp_renameat`, `mp_pread`, `mp_pwrite`, `mp_fstat_size`, `mp_getdents64`: all operate relative to `AT_FDCWD` with 255-byte NUL-terminated copies.
   - `mp_clock_gettime`, `mp_poll`, `mp_ioctl`, `mp_nonblock`, `mp_recvfrom`, `mp_send`, `mp_listen`, `mp_accept`, `mp_setsockopt_reuseaddr`.
3. `declassify` / `endorse` ([Millipede/Meta/Labeled.lean](../../Millipede/Meta/Labeled.lean)): bypass label flow; `LabelCheck` trusts extern labels.

### Explicitly EXCLUDED (already proved or already planned)
- **Already proved (SSH):**
  - Pure format round-trips: `Base64` (`decode_encode`, etc.), `Channel` (`decodeChannelRequest_encode`, `decodeTermModes_encode`, `chanReqValid_toSpec`), `Keys` (`decodeAuthLine_encodeAuthLine`, `decodeOpenSshEnvelope_encode`, `decodeOpenSshUnencryptedEd25519_encode`), `Sftp` (`decodeSftp_encodeSftp`, `decodeSftp_wf`, `decodeSftp_bound`, `decodeChanMsg_encodeChanMsg`, `jailedPath_confined`, `checkNoNul`, `checkNoDotDot`, `validateAndJoinJailedPath`), `Transport` (`bannerSpec_encodeBannerSpec`, `packetWireSpec_encodePacketSpec`, `encodePacket_decodePacket`, pure `transportMonitor` lemmas), `KexAuth` (`parseEd25519Blob_encode`, `tokPosAux_spec`, `pick3_client_first`, `kex_det`), `Session` (`sessionStep_implies_Step`, `sessionStep_mono`, `sessionMonitor_refines_transport`, `sessionStep_rejects_sftp_before_subsystem`, `sessionStep_rejects_channel_before_auth`, `sshGlobal_oneSpeaker_kex_sftp` on handshake/auth-init phases only).
  - Reactor invariants: `ServerRoot.Inv` / `ClientRoot.Inv` coupling `phase` to `transport.state`, `auth.phase`, `chan.phase`, `cipher.active`, transcript lengths; per-helper `Trace.Always (fun e => e.call.name ≠ .cfn "mp_open")` on `serverStageBanner` / `serverExchangeKexInit` / `serverKexExchange` / `serverStageKex` / `serverStageAuth` (**not** yet lifted to `serverStep` / `sshServer`!).
- **Already proved (WireGuard):**
  - `WgReplay`: `fresh` (`↔ ¬w.Blocked c`), `mark` (`w'.Blocked c ∧ ∀ d, w.Blocked d → w'.Blocked d`), `clearFrom`.
  - `WgRoute`: `lookup` longest-prefix match against `Routes.toList` (`Longest.unique`, `lookup_of_scanned`).
  - `Wg`: `wg_traceObligations`, `wg_conforms` (compiled trace accepted by `WgProto.protocol`: initiation→response→session start, response/cookie only on init, transport counters strictly increasing `< rejectAfterMessages`).
- **Already proved (Crypto):**
  - `Examples/Crypto`: ChaCha20-Poly1305 (`Aead`, `Poly1305`, `AeadProof.aeadSeal_opens` vs `Rfc8439`), `Blake2s` & `Hkdf` (`blake2s`, `hash`, `mixHash`, `mac`, `hmac`, `kdf1/2/3` vs `Rfc7693`), `X25519` (`x25519`, `publicKey`, `isZero` vs `Rfc7748` — *functional equivalence only, no DH commutativity!*).
  - `Lib/Crypto`: `Sha256`/`hmacSha256` (FIPS 180-4 / RFC 2104), `Sha512` (FIPS 180-4), `Sha3` (`sha3_256`, `sha3_512`, `shake128`, `shake256` vs FIPS 202), `Aes` (`aes256Expand`, `aes256Encrypt`, `aes256CtrXor` vs FIPS 197 / SP 800-38A), `Ed25519` (`edDerivePk`, `edSign`, `edVerify` vs pure specs — *no algebraic sign/verify soundness or group law!*), `MlKemNtt` (`ntt`, `invNtt`, `mulNtts`, `invNttSpec_nttSpec`, `nttSpec_negacyclicConv`, `invNttSpec_mulNttsSpec`).
  - `MlDsa`: arithmetic/rounding/hint/NTT sub-lemmas (`montgomeryReduce_correct`, `decompose_correct`, `useHint_makeHint`, `invNttSpec_nttSpec`, `unpackBitsSpec_packBitsSpec`) — *no full FIPS 204 `mlDsaVerify` spec refinement*.
- **Already proved (Other examples):**
  - `Kv`: `kv_conforms`, `kvClient_conforms`, `kv_coupled`, `kv_session`, `kv_ends_quit_sync`, `kv_coupled_ends`, `kv_session_ends`, `kv_serves`.
  - `Gzip`: `gunzip_decodes`, `gzip_encodes`.
  - `Lz4`: `pack_unpack_frame`, `pack_unpack_frame_runtime` (`Lz4RoundTrip.lean`), frame header/trailer/CRC-32 lemmas.
  - `Lru`: `lru_refines_state`, `lru_refines`, `lruDemo_correct`.
  - `Net`: `crcRecords_correct`, `udpEcho_correct`, `udpEcho_protocol`.
- **Already planned / in flight (excluded as new items, noted where adjacent):**
  - `doc/plans/ssh.md` Stage 4 (running): PTY/shell forwarding (`fork`/`execve`/`poll`). Note: Stage 3 lists pre-auth `Trace` confinement as landed, **but only per-helper postconditions exist; `mp program sshServer` has NO `trace` clause**.
  - `doc/agents/NEXT.md`: tighter compiler cost bounds, fixed-address C symbols, `keeps` without `invariant`, eliminating `x < 2^32` / ghost-field bounds, secret local array lengths in `LabelCheck`, **compiler-level CT leakage-trace preservation**, generic `inline` writers.
  - `doc/agents/WORKLIST.md`: 32-bit Stage 5 (`RV32.CHeadline`), SSH Stage 3+4 hygiene cleanup, deferred SIMD (`doc/plans/simd.md`).

---

## 1. Shopping List of Candidate End-to-End Theorems

### Theme A — SSH-2.0 Authentication Binding, Transcript Security & Transport Hardening

*(Concrete gaps observed in [SshServer.lean](../../Millipede/Examples/Ssh/SshServer.lean), [SshClient.lean](../../Millipede/Examples/Ssh/SshClient.lean), [Session.lean](../../Millipede/Examples/Ssh/Session.lean), [Crypto.lean](../../Millipede/Examples/Ssh/Crypto.lean), [UserAuthCrypto.lean](../../Millipede/Examples/Ssh/UserAuthCrypto.lean), [AeadCipher.lean](../../Millipede/Examples/Ssh/AeadCipher.lean): `mp program sshServer` and `sshClient` have no `trace` clause; `sessionNegotiateKex` has `ensures True` and discards `NegotiatedKex`; no `strict-kex` / Terrapin protection; `serverInitDefaultKeys` silently falls back to hardcoded keys `0x31`/`0x42`; `sealStreamPacket` uses all-zero padding and plaintext 4-byte length header; `serverStageKex` accepts any `msgServiceRequest` byte without checking `"ssh-userauth"`; `sshAeadSeal`/`sshAeadOpen` have `ensures True`.)*

#### A1. End-to-End Pre-Auth Filesystem & Syscall-Trace Confinement (lifting Stage 3 to `sshServer`'s binary trace)
- **Sketch:** Add a `trace` clause to `mp program sshServer` (`SshServer.lean`) using a proof-only monitor `sshServerTraceMon` over `Event` that tracks `(inInit, phase, authSucceeded)` and forbids **all** filesystem shims (`mp_open` post-init, `mp_lstat_path`, `mp_mkdirat`, `mp_unlinkat`, `mp_renameat`, `mp_pread`, `mp_pwrite`, `mp_getdents64`) whenever `authSucceeded = false`, and only flips `authSucceeded := true` on an event/step witnessing `verifyPubkeyAuthCrypto = true`:
  ```lean
  public theorem sshServer_no_fs_before_auth
    (holds : Headline.Holds ... sshServer ...) (obs : SourceObligations ...) :
    ∀ trace, machine.PrefixTraces start trace →
      ∀ pref e, pref ++ [e] <+: trace →
        isFsEventAfterInit e →
        ∃ (transcript : ...), ValidAuthenticatedSession transcript pref
  ```
  (Minimal version: lift the existing per-helper `≠ .cfn "mp_open"` to cover **all 7 FS externs** across `serverStep` and `sshServer` as a `Trace.Gives` invariant, plus forbid `mp_open` of any path other than `/proc/self/cmdline`, `--host-key`, `--authorized-keys` during `serverInit`.)
- **Value:** Prevents pre-authentication arbitrary file read/write/stat/unlink (OpenSSH-style pre-auth attack surface, CVE-2006-5051 / RegreSSHion-adjacent impact class) and closes the gap where `WORKLIST.md` lists Stage 3 confinement as landed even though `mp program sshServer` has no trace theorem.
- **Difficulty:** **Low–Medium** (~150–300 LOC for the `sshServer` FS-shim monitor lift; **High** if tied to the full cryptographic signature predicate on raw `syscall 0` bytes).
- **Infrastructure:** Existing `Link.Headline.Holds.prefixTraces_of_invariant`, `ServerRoot.Inv`, per-helper postconditions in `SshServer.lean`. Missing: widen `ensures` on `serverStageBanner`/`Kex`/`Auth` to exclude all 7 FS externs (`mp_lstat_path`, `mp_mkdirat`, `mp_unlinkat`, `mp_renameat`, `mp_pread`, `mp_pwrite`, `mp_getdents64`), add `trace` clause to `sshServer`.
- **Composability:** Direct foundation for **B1**, **B2**, **A2**.

#### A2. Cryptographic Session-Bound Authentication & Host-Key Pinning (`serverStageAuth` + `clientKexFinish`)
- **Sketch:** Strengthen `computeExchangeHash`, `serverKexRespond`, `clientKexFinish` (`Ssh/Crypto.lean`), `verifyPubkeyAuthCrypto` (`Ssh/UserAuthCrypto.lean`), and `ServerRoot.Inv` / `ClientRoot.Inv` to carry ghost fields `vc, vs, ic, is, qc, qs, rawK, h` proving:
  ```lean
  -- Server side: reaching authenticated requires a valid RFC 4252 §7 Ed25519 signature over H
  (r.phase.rank ≥ SessionPhase.authenticated.rank ∧ r.phase ≠ .rejected ∧ r.phase ≠ .closed) →
    Ed25519.edVerifySpec r.expectedUserPk.toList
      (userAuthSignDataSpec r.sessionId.toList user service (encodeEd25519PubBlob r.expectedUserPk.toList))
      sigBytes = true ∧
    bytes8 r.sessionId = Sha256.sha256Spec (bytes8 (exchangeTranscript .mlkem768x25519 r.vc r.vs r.ic r.is ...))
  -- Client side: reaching .userAuth requires a valid Ed25519 host signature over H by expectedHostPk
  -- AND derived keys match RFC 4253 §7.2 tags 'C' (67) / 'D' (68)
  ```
  Paired with removing/gating `serverInitDefaultKeys` fallback so `r.cfg.keysLoaded = true` is required before accepting TCP connections (no silent fallback to hardcoded `0x31`/`0x42` keys!).
- **Value:** Prevents authentication bypass, cross-session signature replay (binding user-auth signature to exact transcript hash `H`), MITM / host-key confusion, wrong-service acceptance (also checking `service = "ssh-userauth"` in `serverStageKex`), and accidental production deployment with hardcoded test keys.
- **Difficulty:** **Medium–High** (~400–700 LOC; main friction is threading ghost transcript fields across `ServerRoot`/`ClientRoot` and bridging `Codec.writeLengthPrefixed` + `KexAuth.buildHybridKexTranscript` to `KexAuth.Spec.exchangeTranscript`).
- **Infrastructure:** `Sha256.sha256`, `Ed25519.edVerify`, `KexAuth.Spec.exchangeTranscript`, `KexAuth.Spec.deriveKey` already exist! Missing: pure `userAuthSignDataSpec`, postconditions on `computeHybridSharedSecret`, `buildExchangeTranscript`, `deriveKeyChar`, `serverKexRespond`, `clientKexFinish`, `verifyPubkeyAuthCrypto` (currently `ensures True` or only `authSt'.phase = .succeeded`), plus `keysLoaded` flag in `ServerConfig`/`ClientConfig`.
- **Composability:** Depends on **E1** (for algebraic meaning of Ed25519 sigs) & **E2** (for ML-KEM hybrid KEX soundness); upgrades **A1** from "no FS before `auth.phase = .succeeded`" to "no FS without a genuine Ed25519 signature over this exact session's ML-KEM-768+X25519 transcript".

#### A3. Terrapin Mitigation (`strict-kex`), Algorithm Downgrade Resistance & Canonical Non-Malleability
- **Sketch:**
  1. Add `kex-strict-c-v00@openssh.com` / `kex-strict-s-v00@openssh.com` negotiation and sequence-number reset/strict ordering to `KexAuth.lean`, `Session.lean`, and `SshServer.lean`/`SshClient.lean`.
  2. Prove `strictKex_prefix_truncation_impossible`: under `strictKex = true`, any injected/dropped `SSH_MSG_IGNORE` / `SSH_MSG_DEBUG` / out-of-order message before `NEWKEYS` forces `sessionStep` to `.rejected`, and the first post-`NEWKEYS` packet is encrypted/opened strictly at `seq = 0`.
  3. Prove `negotiatedKex_no_downgrade`: strengthen `sessionNegotiateKex` (`Session.lean`, currently `ensures True`) to expose `NegotiatedKex`, prove it returns only `mlkem768x25519` + `sshEd25519` + `chacha20Poly1305` (refusing weak/unlisted suites, checking `kex_det` and `pick3_client_first`), and prove `first_kex_packet_follows` misguess handling skips exactly one wrong optimistic packet.
  4. Prove **canonical parser non-malleability** (injectivity of wire decoding) for `Transport.packetWireSpec`, `Keys.decodeOpenSshEnvelope`, `KexAuth.parseKexInit`, and `Sftp.decodeSftp`:
     ```lean
     decode b1 = some x → decode b2 = some x → b1 = b2
     ```
     (Checking non-minimal lengths, trailing bytes, duplicate KEX tokens, non-strict `Bool` bytes `∉ {0, 1}`, and non-canonical `mpint` leading zeros.)
- **Value:** Directly prevents **Terrapin (CVE-2023-48795)** prefix-truncation attacks, algorithm downgrade / bid-down attacks (Logjam/FREAK class), and parser-differential / malleability bugs between OpenSSH and Millipede.
- **Difficulty:** **Medium** (~350–600 LOC across `KexAuth.lean`, `Session.lean`, `Transport.lean`, `Sftp.lean`, `SshServer.lean`). Note: `strict-kex` itself requires a small protocol enhancement in `SshServer`/`SshClient`.
- **Infrastructure:** `KexAuth.Spec.kex`, `kex_det`, `pick3_client_first`, `Transport.packetWireSpec`, `Sftp.decodeSftp_encodeSftp` exist. Missing: `strict-kex` state bits & reset rule, `first_kex_packet_follows` skip branch, `encode`/`decode` canonical-form lemmas.
- **Composability:** Feeds into **A4** (AEAD sequence binding), **A5** (full two-party coupling), and **A2** (transcript uniqueness).

#### A4. SSH Transport AEAD Integrity, Nonce Uniqueness & Bounded Rekey Safety (Trace-Level)
- **Sketch:**
  1. Expose `Aead.aeadSeal.Post` / `aeadOpen.Post` through `sshAeadSeal` / `sshAeadOpen` (`AeadCipher.lean`, currently `ensures True`), `sealStreamPacket`, and `openStreamAead` (`Session.lean`).
  2. Strengthen `CipherState.Step` (`AeadCipher.lean`, currently `abbrev := True`!) to enforce monotone `sendSeq`/`recvSeq` (`a.sendSeq ≤ b.sendSeq ∧ a.recvSeq ≤ b.recvSeq`), `install` only once per KEX epoch, and `active = true → kexCompleted`.
  3. Add a trace-level SSH monitor proving across all `syscall 1` writes after `NEWKEYS`:
     - Every transmitted AEAD frame uses a strictly increasing `seq` in `[0, sshSeqMax)` under the current key epoch (never reusing a ChaCha20-Poly1305 nonce — analogous to `Wg.wg_conforms`).
     - No plaintext fallback after `NEWKEYS` (`cipher.active` stays `true` until `.closed`/`.rejected` zeroization).
     - Optional: implement OpenSSH-compatible **length encryption** (dual ChaCha20 keys `K_1`/`K_2` + big-endian `seq`, fixing the current plaintext length header and LE nonce mismatch with `chacha20-poly1305@openssh.com`), and prove real RFC/OpenSSH packet-codec conformance + random padding (fixing the all-zero `padBuf`).
     - Optional: implement **rekeying** (`SSH_MSG_KEXINIT` after `N` packets / `sshSeqMax`), proving key epoch monotonicity + zeroization of old keys + reset of `seq` to `0`.
- **Value:** Prevents catastrophic ChaCha20-Poly1305 nonce reuse (plaintext XOR recovery + Poly1305 key recovery), silent downgrade to unencrypted packets post-`NEWKEYS`, length-oracle/traffic-analysis leaks from plaintext packet length, and 32-bit sequence-number wraparound bugs. Also unblocks genuine OpenSSH interop for `chacha20-poly1305@openssh.com`.
- **Difficulty:** **Medium** (~300 LOC for exposing `Aead` posts + `CipherState.Step` + trace nonce monotonicity); **High** (~600–900 LOC) if adding dual-key `chacha20-poly1305@openssh.com` length encryption + full rekeying.
- **Infrastructure:** `Aead.aeadSeal`, `aeadOpen`, `AeadProof.aeadSeal_opens`, `CipherState.nextSendSeq`/`nextRecvSeq` already exist. Missing: non-trivial `CipherState.Step`, `ensures` threading through `AeadCipher`/`Session`, `sshServer`/`sshClient` trace monitor.
- **Composability:** Depends on `AeadProof` (proved); complements **A3** (`strict-kex` reset) and **D2** (old-key zeroization on rekey).

#### A5. Full Two-Party SSH + SFTP Protocol Coupling (`sshServer` ↔ `sshClient`) Down to Machine Traces
- **Sketch:** Generalize `Session.sshGlobal_oneSpeaker_kex_sftp` (currently proved only on 6 handshake phases, excluding `userAuth` retries, `channelOpen`, `sftpReady`, `sftpOpen`, `sftpHandleOpen`) to a complete `OneSpeaker` + `EndsFinal` global protocol `sshGlobalFull` covering `Sftp.fxpRead`/`fxpWrite`/`fxpLstat`/`fxpReaddir`/`fxpRealpath`/`fxpData`/`fxpName`/`fxpAttrs`, instantiate `Trace.Monitor.project_coupled` (`Meta/TwoParty.lean`) on `sshServer` and `sshClient` (mirroring `Kv.kv_session` / `Kv.kv_session_ends`), and prove:
  ```lean
  public theorem ssh_session_coupled
    (srvHolds : Headline.Holds ... sshServer ...) (cliHolds : Headline.Holds ... sshClient ...)
    (inOrder : Trace.InOrder (sshData .server srvT) (sshData .client cliT)) :
    ∃ merged, Trace.Merges merged ... ∧ sshGlobalFull.Accepts merged
  ```
  Plus **wire-level round-trip coupling**: server-side `SshServer.encodeSftp*` / `SshClient.encodeSftp*` functions refined to `Sftp.encodeSftp` / `Sftp.decodeSftp` (currently `SshServer.lean` hand-encodes `encodeSftpStatusBuf2`, `encodeSftpHandleBuf2`, `encodeSftpDataBuf`, `encodeSftpReaddirName`, `encodeSftpRealpathName` with no spec proof!).
- **Value:** Eliminates client/server framing desynchronization, state-machine deadlocks/races (turn violations), and malformed SFTP reply encoding bugs across both compiled binaries simultaneously.
- **Difficulty:** **Medium–High** (~500–800 LOC; `Kv/KvSession.lean` provides a direct blueprint).
- **Infrastructure:** `Meta/TwoParty.lean` (`project_coupled`), `Session.sshGlobal`, `Sftp.decodeSftp_encodeSftp` already exist. Missing: `sshServer`/`sshClient` `mp program` trace clauses, `sshPort` mapping `syscall 0`/`1` packet boundaries to `SessionMsg`, refinement of hand-encoded SFTP helpers in `SshServer`/`SshClient` to `Sftp.lean` specs.
- **Composability:** Capstone theorem combining **A1**, **A3**, **A4**, and **B2**.

---

### Theme B — SFTP v3 Filesystem Confinement, Handle Soundness & Syscall-Trace Safety

*(Concrete bugs/gaps found in [SshServer.lean](../../Millipede/Examples/Ssh/SshServer.lean), [Sftp.lean](../../Millipede/Examples/Ssh/Sftp.lean), and [scripts/examples/sys.c](../../scripts/examples/sys.c): `mp_open` uses `AT_FDCWD` without `O_NOFOLLOW`/`openat2(RESOLVE_BENEATH)`, so symlinks escape the jail; `HandleTable` does not track `canRead`/`canWrite` mode or bind `handles.active[i]` to open `handleFds[i]`; `serverSftpCloseAllHandles` is NOT called on error paths in `serverStep`/`serverStepSftp`; `serverSftpHandleOpen` checks `validateAndJoinJailedPath`, yet no trace theorem asserts every `mp_open`/`mp_lstat_path` event in `serverStep` passed `JailedPathOk`. Also `mp_mkdirat`/`mp_unlinkat`/`mp_renameat` aren't wired into `serverSftpDispatch` yet — adding them should be proved confined from day one.)*

#### B1. Syscall-Trace Path-Jail Confinement & Symlink-Escape Elimination
- **Sketch:**
  1. **Trace-level jail theorem (existing `mp_open` / `mp_lstat_path`):** Prove over `sshServer`'s compiled machine trace that *every* `mp_open` or `mp_lstat_path` event emitted during `serverStep` satisfies:
     ```lean
     ∃ rel, JailedPathOk rootCfg rel ∧ e.call.bytesIn = resolveJailedPathPure rootCfg rel
     ```
     (where `rootCfg` equals the frozen `r.cfg.rootPath[0...<r.cfg.rootLen]`, enforced by `ServerConfig`'s `mp guard`).
  2. **Symlink-safe upgrade (`sys.c` + `Lib/Sys.lean`):** Replace `openat(AT_FDCWD, ...)` in `scripts/examples/sys.c` with Linux `openat2(dirfd, rel, { flags, mode, resolve = RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS })` (or component-wise `openat(..., O_NOFOLLOW | O_DIRECTORY)` starting from an opened `rootFd` stored in `ServerRoot`), and prove that `e.call.bytesIn` is strictly relative (no leading `/`, no `..`, no NUL) and `e.call.args[0] = rootFd` (never `AT_FDCWD`). Extend `mp_lstat_path` / future `mkdirat`/`unlinkat`/`renameat` similarly.
  3. **Canonical path equivalence:** Note that `checkNoDotDot` rejects *every* `..` component, which is sound and conservative; optionally normalize redundant `.` / trailing `/`.
- **Value:** Prevents **arbitrary filesystem escape** (CVE-class directory traversal and symlink-following attacks) down to the exact `bytesIn` passed to the OS kernel in the compiled binary. Note the **TCB boundary**: kernel path resolution & `openat2` / `O_NOFOLLOW` semantics in `sys.c` remain trusted, so switching `sys.c` to `openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` closes the real TOCTOU/symlink escape hole that pure `jailedPath_confined` cannot catch.
- **Difficulty:** **Medium** (~200–350 LOC for the trace theorem over `sshServer` + ~100 LOC C/Lean shim for `rootFd` + `openat2` / `O_NOFOLLOW`).
- **Infrastructure:** `Sftp.validateAndJoinJailedPath`, `Sftp.jailedPath_confined`, `mp guard ServerConfig`, `Lib/Sys.tryOpen` (already records `e.call.bytesIn = path.toList`). Missing: trace-level `ensures` threading through `serverSftpHandleOpen` / `serverSftpHandleStatDir` / `serverSftpDispatch` / `serverStep`, plus `rootFd` + `openat2` C shim.
- **Composability:** Builds on **A1** (which ensures no FS event at all pre-auth) and `ServerConfig` `frozen` guard; composes with **B2**.

#### B2. SFTP Handle-Table Ownership, Mode Enforcement, No FD Leak & No Use-After-Close (Trace-Level)
- **Sketch:** Define a proof-only OS-fd monitor `FdTracker` over `Event` tracking the set of currently open `(fd, kind : file | dir, mode : ro | wo | rw)` returned by `mp_open` (excluding `stdin/stdout/stderr` and `listenFd`/`outFd`), removed by `syscall 3` (`close`). Couple it to `ServerRoot` via `ServerRoot.Inv`:
  - `∀ i < 16, r.handles.active[i] = true ↔ (r.handleFds[i], kind_i, mode_i) ∈ openFds`
  - **Injectivity (no aliasing / double-close):** `i ≠ j → active[i] → active[j] → handleFds[i] ≠ handleFds[j]`
  - **No use-after-close / unowned FD access:** Every `mp_pread`, `mp_pwrite`, `mp_fstat_size`, `mp_getdents64` event targets an `fd ∈ openFds` (never `listenFd`, `outFd`, `stdinFd`, or a closed FD!).
  - **Open-mode discipline:** `HandleTable` stores `canRead`/`canWrite` flags; every `mp_pread` requires `kind = file ∧ mode ∈ {ro, rw}`, every `mp_pwrite` requires `kind = file ∧ mode ∈ {wo, rw}`, every `mp_getdents64` requires `kind = dir`.
  - **Leak freedom on exit:** Before `syscall 60` (`sysExit`), every FD opened during the session has a matching `syscall 3` (`close`) — fixing the real bug where `serverStep` error paths skip `serverSftpCloseAllHandles`.
- **Value:** Prevents FD confusion (reading/writing the SSH TCP socket or `host_key` FD via a forged SFTP handle), double-close races/EBADF bugs, read-only handle write bypasses, and file-descriptor exhaustion DoS.
- **Difficulty:** **Medium** (~300–450 LOC).
- **Infrastructure:** `Sftp.HandleTable` (`alloc`, `close`, `checkIo`), `Lib/Sys.tryOpen`/`tryClose`/`tryPread`/`tryPwrite`/`tryGetdents64` (note: `tryPread`/`tryPwrite`/`tryFstatSize`/`tryGetdents64` need `e.call.args` exposed in their `ensures` so the fd word is visible to the monitor).
- **Composability:** Builds on **A1** and **B1**; ensures SFTP handles are strictly bounded capabilities referencing jailed files.

#### B3. `getdents64` Record Parsing Safety & SFTP `FXP_NAME` Functional Refinement
- **Sketch:** In `SshServer.lean`, `encodeSftpReaddirName` parses a single `linux_dirent64` at hardcoded offset `19` (`dentBuf[19...<nb]`), skipping subsequent entries in the buffer and assuming `d_reclen` / NUL termination without refining against a pure `LinuxDirent64` spec. Add a pure `parseDirents64 : List UInt8 → Option (List Dirent64)` using `Lib/Parser.lean`, verify `d_reclen ≥ 20 ∧ d_reclen ≤ remaining`, reject malformed/non-NUL-terminated records, and prove `encodeSftpReaddirName` refines `Sftp.encodeSftp` for `FXP_NAME` and never truncates or leaks adjacent kernel buffer bytes (`dentBuf` stale memory beyond `d_reclen`).
- **Value:** Prevents directory-listing info leaks (reading past `d_reclen` into stale stack bytes), missing directory entries on multi-entry `getdents64` buffers, and malformed `FXP_NAME` framing bugs.
- **Difficulty:** **Low–Medium** (~150–250 LOC).
- **Infrastructure:** [Millipede/Lib/Parser.lean](../../Millipede/Lib/Parser.lean), `Sftp.lean` `FXP_NAME` spec.

---

### Theme C — WireGuard `Noise_IKpsk2`, CryptoKey Routing, Replay & DoS Amplification

*(Concrete gaps found in [Millipede/Examples/Wg/](../../Millipede/Examples/Wg): [WgCookie.lean](../../Millipede/Examples/Wg/WgCookie.lean) explicitly states "Nothing here is proved"; responder never checks `mac2Ok` or sends cookie replies under load; [WgRecv.lean](../../Millipede/Examples/Wg/WgRecv.lean) calls `stampAfter`, `mac1Ok`, and `lookup`, yet NONE of those are carried to `wg_conforms` / `Headline.Holds`; [WgNoise.lean](../../Millipede/Examples/Wg/WgNoise.lean) has no refinement to a pure `Noise_IKpsk2` symbolic spec; `storeKey` releases all session keys into public `Arr UInt8 32`.)*

#### C1. WireGuard `Noise_IKpsk2` Functional Refinement & Symbolic Key-Agreement Soundness
- **Sketch:**
  1. Write a pure Lean `NoiseIKpsk2` spec (`initMsgSpec`, `consumeInitSpec`, `respMsgSpec`, `consumeRespSpec`) matching WireGuard whitepaper §5.4 over `Rfc7748.x25519`, `Rfc7693.{hash,hmac,kdf}`, and `Rfc8439.{aeadSeal,aeadOpen}` (zero `mp` / buffer syntax).
  2. Prove `WgHandshake.initiation`, `WgHandshake.consume`, `WgResponder.consumeInit`, and `WgResponder.respond` refine the pure spec byte-for-byte.
  3. **End-to-end handshake agreement theorem** (assuming **E3** X25519 DH commutativity + `AeadProof.aeadOpen_aeadSeal`):
     ```lean
     public theorem noise_ikpsk2_roundtrip (s_i s_r e_i e_r psk : Bytes32) (ts : Bytes12)
       (h_nonzero : allDHOutputsNonZero s_i s_r e_i e_r) :
       let (msg1, ck1, h1) := initMsgSpec s_i s_r e_i ts
       ∃ stR, consumeInitSpec s_r msg1 = some stR ∧
         let (msg2, tR_send, tR_recv) := respMsgSpec psk e_r stR
         consumeRespSpec s_i psk e_i ck1 h1 msg2 = some (tR_recv, tR_send)
     ```
     (Initiator's sending key equals responder's receiving key and vice versa; plus an injective transcript/key-schedule lemma showing that altering `msg1`, `s_i`, `s_r`, `psk`, or `ts` changes the AEAD `aad` / `tau` / keys unless a hash collision occurs.)
- **Value:** Guarantees exact WireGuard wire/crypto conformance (eliminating swapped-key, wrong-DH-order, wrong-PSK-mixing, or subtle transcript-desync bugs between initiator and responder).
- **Difficulty:** **High** (~600–1,000 LOC; relies on **E3** X25519 DH commutativity).
- **Infrastructure:** `Blake2s`, `Hkdf`, `AeadProof`, `X25519` specs **already exist**. Missing: pure `NoiseIKpsk2` spec, `WgHandshake`/`WgResponder` `ensures` clauses, **E3**.
- **Composability:** Depends on **E3** + `AeadProof` + `Hkdf` + `Blake2s`; enables **C5** (two-peer WireGuard trace coupling).

#### C2. End-to-End Trace-Level CryptoKey Routing (`AllowedIPs`) Enforcement (Inbound & Outbound)
- **Sketch:** Lift `WgRoute.lookup`'s already-proved longest-prefix contract into `Wg`'s `mp program` trace theorem (`wg_conforms`):
  - **Outbound (`syscall 44` / `mp_send` of type 4):** Every IP packet read from the TUN device and forwarded inside a type-4 transport message to peer slot `s` has `Longest routes (dstKey pkt) i ∧ routes[i].peer = s` (and **never** drops/misroutes across peers, or falls through when `lookup = noPeer`).
  - **Inbound (`fdWrite` to TUN device in `WgRecv.onTransport`):** Every IP packet written to the TUN device came from a freshly authenticated transport message from peer slot `s` such that `Longest routes (srcKey pkt) i ∧ routes[i].peer = s` (reverse-path filtering / anti-spoofing).
  - Plus **missing sub-proof in `WgRoute.lean`**: prove `addRoute` computes the exact RFC CIDR prefix mask (`(k.hi &&& mhi, k.lo &&& mlo)` equals bit-prefix agreement on the top `bits` bits) and prove `dstKey` / `srcKey` match RFC 791 (IPv4) / RFC 8200 (IPv6) header offsets (currently doc comment notes these were tested against `boringtun`, not proved).
- **Value:** Prevents **cross-tenant / cross-peer traffic hijacking, IP source-address spoofing, and accidental plaintext leak to the wrong peer** (the core security promise of WireGuard's CryptoKey Routing).
- **Difficulty:** **Medium** (~300–450 LOC).
- **Infrastructure:** `WgRoute.lookup`, `Longest.unique`, `WgRecv.onTransport` check, `Wg.lean` check already exist. Missing: `addRoute`/`dstKey`/`srcKey` bit-level proofs, extending `WgProto.protocol` / `PeerPhase` to observe TUN `fdWrite` events with source-peer attribution.
- **Composability:** Builds directly on `Wg.wg_conforms` and `WgRoute.lookup`.

#### C3. End-to-End Anti-Replay Window & Handshake TAI64N Timestamp Monotonicity (Trace-Level)
- **Sketch:**
  1. **Transport anti-replay down to `fdWrite`:** Extend `WgProto.protocol` with per-session accepted-counter sets (tracking authenticated type-4 `mp_recvfrom` events and TUN `fdWrite` events) and lift `WgReplay.{fresh, mark}` to prove: for any peer slot `s` and session epoch `e`, **no transport counter `c` ever causes two TUN writes** (`∀ t1 < t2, writeFrom(s, e, c)` at `t1` and `t2` is impossible), *and* `mark` is only called **after** `openMsg` succeeds (preventing DoS window-poisoning by forged packets).
  2. **Handshake initiation anti-replay (`TAI64N`):** Prove `WgResponder.stampAfter` implements strict lexicographic big-endian ordering on 12-byte timestamps (`stampAfter a b = true ↔ beNat a > beNat b`), and lift it to a trace theorem: for each peer `s`, accepted type-1 initiations that trigger a type-2 response have **strictly increasing TAI64N timestamps**, preventing handshake-initiation replay attacks.
- **Value:** Prevents **packet replay attacks**, **forged-packet replay-window poisoning DoS** (a classic VPN implementation bug when `mark` precedes AEAD verification), and **handshake initiation replay**.
- **Difficulty:** **Medium** (~250–400 LOC).
- **Infrastructure:** `WgReplay.fresh`/`mark` contracts already proved; `WgResponder.stampAfter` exists without `ensures`. Missing: `stampAfter` functional contract, extending `WgProto.protocol` / `WgRecv.onTransport` / `onInit` postconditions.
- **Composability:** Composes cleanly with `Wg.wg_conforms` and **C2**.

#### C4. WireGuard Cookie Cryptography, Load-Shedding & Anti-Amplification DoS Bound
- **Sketch:**
  1. **Prove `WgCookie.lean` ("Nothing here is proved"):**
     - Prove `hchacha20` matches `draft-irtf-cfrg-xchacha-03` pure spec, and `xaeadSeal`/`xaeadOpen` satisfy `xaeadOpen_xaeadSeal` round-trip via `AeadProof`.
     - Prove `cookieKey`, `makeCookie`, `sealCookie`, `openCookie`, `mac1Ok`, `mac2Ok` refine `Rfc7693` BLAKE2s specs, and fix `sameAt` to use `Codec.ctEqMask` (if cookie/MAC tags ever become `Secret`).
  2. **Add responder-side cookie defense & prove anti-amplification trace bound:** Wire `makeCookie`, `sealCookie`, and `mac2Ok` into `WgResponder`/`WgRecv` under load, and prove over `wg`'s compiled trace:
     - **No unauthenticated crypto amplification:** No `mp_send` of type 2 (92 bytes, expensive DH) occurs for an initiation lacking a valid `mac1` (and when under load, a valid `mac2` matching the sender's IP:port cookie).
     - **Strict byte-amplification bound:** Every `mp_recvfrom` of size `n` triggers at most one reply, and **never** replies with bytes `> n` unless `mac1` (and under load `mac2`) holds — e.g., cookie reply is `64 B ≤ 148 B` initiation (`amplification factor ≤ 64/148 < 0.44`), and a type-2 response is `92 B ≤ 148 B` initiation (`< 0.63`).
     - **Zero-response on invalid `mac1`:** An initiation with invalid `mac1` causes **zero** `mp_send` events and **zero** X25519 scalar multiplications.
- **Value:** Prevents **UDP amplification DDoS** and **unauthenticated CPU-exhaustion DoS** (the signature DoS defense of the WireGuard protocol).
- **Difficulty:** **Medium** (~350–550 LOC for `WgCookie` proofs + responder cookie wiring + trace amplification theorem).
- **Infrastructure:** `Blake2s`, `AeadProof`, `CtA`, `WgCookie` implementations already exist. Missing: pure HChaCha20/XChaCha20-Poly1305 spec, `WgCookie` proofs, responder-side cookie-reply path + load state in `WgRecv`/`Wg.lean`.
- **Composability:** Composes with `Wg.wg_conforms`, **C1**, and **F1** (step-cost DoS bound).

#### C5. Two-Peer WireGuard Coupling & Session-Key Expiry / Rekey Safety
- **Sketch:**
  1. **Session-key expiry enforcement:** Extend `WgProto.protocol` with `clock_gettime` timestamps (`rejectAfterTime = 180_000 ms`, already defined in `WgIo.lean:37`) and prove over the compiled trace that no type-4 transport message is sent in a session whose age `now - born ≥ rejectAfterTime` (or `sendNext ≥ rejectAfterMessages`), *and* once expired/replaced, `prev`/`cur` key material is zeroized (connecting to **D2**).
  2. **Two-peer WireGuard protocol coupling:** Mirror `Kv.kv_session` / **A5** for two instances of compiled `wg` communicating over an adversarial/reordering UDP network (dropping `InOrder` for type-4 data), proving every accepted transport packet matches a packet actually sent by the peer under a matching handshake index & counter.
- **Value:** Prevents stale-key reuse past WireGuard's 180-second lifetime bound (forward-secrecy window guarantee) and cross-session packet confusion between two real compiled `wg` peers.
- **Difficulty:** **Medium** for expiry (~200–300 LOC); **High** for two-peer coupling under UDP reordering (~500–800 LOC).
- **Infrastructure:** `Wg.wg_conforms`, `rejectAfterTime`, `canSend` already exist. Missing: clock-event tracking in `WgProto.protocol`, key-zeroization on expiry/rekey in `WgRecv`/`WgTimers`.
- **Composability:** Depends on **C1**, **C3**, **D2**.

---

### Theme D — End-to-End `Secret`, Zeroization, Information-Flow & No-Plaintext-Leakage

*(Recall: `LabelSound.statement` is ALREADY proved at Core for information-flow noninterference, whereas compiler-level CT leakage preservation is already in `doc/agents/NEXT.md`. The candidates below are **program-level** theorems — closing real gaps where `sshServer`, `sshClient`, and `wg` currently call `releaseArr32`/`storeKey` to put secret keys into PUBLIC fields of their reactor roots.)*

#### D1. End-to-End Zero-Key-Leakage (`LabelSound.statement` Instantiated on `sshServer` / `sshClient` / `wg`)
- **Sketch:**
  1. Refactor `ServerRoot.hostSk` / `encKeyBytes` / `decKeyBytes` (and `ClientRoot.userSk` / `encKeyBytes` / `decKeyBytes`, and `Wg.Peer.{cur,prev,next}.keys`) — or isolate key custody behind a tiny `KeyVault` module — so long-term private keys and derived AEAD keys stay typed `Secret UInt8` (never calling `releaseArr32`/`storeKey` into public root arrays).
  2. Explicitly enumerate the **only** permitted `declassify` sites (ciphertext bytes, AEAD tag check bit, public keys, public signature bytes, decrypted verified plaintext post-`aeadOpen`), and prove an **idealized-declassification noninterference theorem** over the compiled machine trace using `LabelSound.statement` + `Headline.Holds.traces`:
     - Two runs starting with distinct secret keys `(sk₁, sk₂)` (or distinct unauthenticated secret buffers) whose permitted declassifications agree produce **byte-identical** observable OS traces (`syscall 1`, `mp_send`, `mp_pwrite`, error messages, exit codes) on the compiled x86-64/AArch64/RV64 executable.
     - Specifically for SSH: **no plaintext leak before AEAD seal** (every byte written to `outFd` after `NEWKEYS` is produced solely by `sshAeadSeal` or is the 4-byte framing header, never raw `r.sftpOutBuf` / `r.io.pkt`).
     - Specifically for WireGuard: **no plaintext TUN packet written to `mp_send`** (every byte past header of type-4 `mp_send` is `aeadSeal` output).
- **Value:** Directly rules out **Heartbleed-class memory disclosure of keys/plaintext**, accidental logging of secret keys to stderr/stdout, unencrypted-data fallback bugs, and oracle leaks via error messages.
- **Difficulty:** **High** (~500–900 LOC; main engineering work is eliminating `releaseArr32`/`storeKey` — note `WgNoise.lean` comments that a struct variable in `mp` has one label, so keeping `Secret` fields in `ServerRoot`/`WgRoot` requires either struct-field label support in `Meta/Label.lean` or splitting secret state into a second `&mut SecretRoot` parameter).
- **Infrastructure:** `Compile/LabelSound.statement` and `Headline.Holds.traces` **already exist**. Missing: field-level secrecy or separate secret root handling (`Meta/Label.lean` currently merges labels per struct), removing `releaseArr32`/`storeKey`, instantiating `LabelSound.statement` on reactor `step`.
- **Composability:** Builds on `LabelSound.statement`; strengthens **A4** (AEAD integrity → confidentiality/no-plaintext-on-wire) and enables **D2**.

#### D2. Provable Key & Scratch-Buffer Zeroization (Forward Secrecy / Ephemeral Erasure)
- **Sketch:**
  1. Add explicit postconditions `∀ i < 32, buf'[i] = 0` to `zeroizeBytes32` (`SshServer.lean`), `clientZeroizeBytes32` (`SshClient.lean`), and `CipherKeys.zeroize` (`AeadCipher.lean`) — currently none of them prove they actually write zeros.
  2. Strengthen `ServerRoot.Inv` / `ClientRoot.Inv`:
     ```lean
     (r.phase = .closed ∨ r.phase = .rejected ∨ r.phase = .init) →
       r.cipher.active = false ∧
       (∀ i < 32, r.encKeyBytes[i] = 0) ∧ (∀ i < 32, r.decKeyBytes[i] = 0)
     ```
     AND **forward secrecy hygiene**: zeroize ephemeral KEX secrets (`dk`, `xSkC`, `xSkS`, `m`, `rawK`, `kPq`, `kCl`, and `trBuf` — note `serverKexExchange` currently copies `r.trPub` into local `trBuf` containing `rawK` and never scrubs it before return) and `r.hostSk`/`r.userSk` on shutdown, plus add a `zeroize` transition to `Wg`'s `Peer.{cur,prev,next}.keys` on rekey/180s expiry/exit.
  3. *(Bonus, compiler-boundary)* Note that `Link.Headline`'s contract model requires every write to `out` to be reflected in memory, so **no dead-store elimination** (`gcc -O2` bug class where `memset(key, 0, 32)` gets silently deleted) can drop `zeroizeBytes32` because Millipede has no dead-store pass — audit/prove that `Compile/` preserves the zero writes on `&mut` root fields. (For local stack frames containing ephemeral `dk`/`rawK`, a separate Core/Flat stack-scrub theorem would be needed since local frames are not visible in `f.contract`.)
- **Value:** Prevents **post-compromise key recovery** (loss of forward secrecy via retained ephemeral KEX secrets/old session keys in memory, core dumps, or swap) and avoids the classic C `memset`-optimized-away bug.
- **Difficulty:** **Low–Medium** (~150–250 LOC for root-field zeroization in SSH + WireGuard; **High** for local-stack-frame ephemeral erasure theorem at machine level in `Compile/`/`Backend/`).
- **Infrastructure:** `zeroizeBytes32`, `clientZeroizeBytes32`, `CipherKeys.zeroize`, `CipherState.zeroize`, `mp guard` already exist. Missing: `ensures` clauses on zeroizers, `ServerRoot.Inv` / `ClientRoot.Inv` / `Wg.Peer.Inv` conjuncts, scrubbing `trBuf`/`dk`/`xSkS`/`rawK` on return paths.
- **Composability:** Directly strengthens **A4**, **C5**, and **D1**.

#### D3. Program-Level `mp.constantTime` Audit & Declassification-Minimization Theorem (Complementing `NEXT.md`)
- **Sketch:** *Note:* Compiler preservation of timing/cache-address leakage traces is already listed in `doc/agents/NEXT.md`. Independently, at the **source/Core** level, we can check/prove a **zero-unexpected-declassification** theorem over the module call graphs of `sshServer`, `sshClient`, and `wg`:
  - Eliminate the `declassify` calls that aren't cryptographically necessary (e.g., `SshServer.lean`'s `hostSk` / `encKeyBytes` / `decKeyBytes`, `Wg`'s `storeKey`, `WgCookie.lean`'s `openCookie` / non-CT `sameAt`).
  - Prove a static call-graph invariant (checked over Core declarations + `LabelInfo`): the **only** functions in the transitive closure of `sshServer`/`wg` that release secret data are the audited boundary wrappers (e.g., `releasePubKey`, `releaseSignature`, `releaseTagResult`, `aeadSeal` output), and every function touching `Secret` values is compiled under `set_option mp.constantTime true` (no `div`/`mod`/secret-branch/secret-index — *note:* `SshServer.lean` and `SshClient.lean` currently do **not** set `mp.constantTime true`).
- **Value:** Prevents silent regression where a contributor adds a `declassify` or moves a comparison outside `mp.constantTime true` (e.g. `WgCookie.sameAt` or `Ssh`'s former `Session.eqPubKey32`), catching Lucky13 / Marvin / KyberSlash-class timing side channels at the source.
- **Difficulty:** **Low–Medium** (~150–300 LOC as a static Lean/Meta audit + theorem on `Core.Module` declarations; **does not** wait on compiler leakage preservation).
- **Infrastructure:** `LabelCheck`, `Meta/Label.lean` `FnDecl.labels`, `Tests/MetaLabels.lean`.
- **Composability:** Bridges toward `NEXT.md`'s future compiler CT leakage theorem; pairs with **D1**.

---

### Theme E — Mathematical Functional Correctness of `Millipede/Lib/Crypto/` & `Examples/Crypto/`

*(Many primitives are ALREADY proved against pure specs — SHA-256, SHA-512, SHA-3/SHAKE, AES-256-CTR, ChaCha20-Poly1305, BLAKE2s, HMAC/HKDF, X25519, Ed25519, ML-KEM NTT. What is **missing** are the highest-leverage top-level specs and algebraic laws.)*

#### E1. Ed25519 Algebraic Group Law, Sign/Verify Soundness & Non-Malleability ([Lib/Crypto/Ed25519.lean](../../Millipede/Lib/Crypto/Ed25519.lean))
- **Sketch:** Currently `Ed25519.lean` proves `edDerivePk`/`edSign`/`edVerify` match `edDerivePkSpec`/`edSignSpec`/`edVerifySpec`, plus only 9 tiny base/neutral lemmas (`edNeutral_onCurve`, `edBase_onCurve`, `edAdd_neutral_left`, etc.). Prove:
  1. **Complete twisted Edwards group law** on `edOnCurve` (closure of `edAdd`/`edDbl`/`edNeg`, commutativity, associativity, inverse law, `edEq` congruence, `edMul_add`, `edMul_mul`, `orderL • edBase = edNeutral`).
  2. **RFC 8032 encode/decode round-trip** for *all* `pt` with `edOnCurve pt` (`edDecode (edEncode pt) = some pt' ∧ edEq pt pt' = true`) and canonical encoding uniqueness (`edDecode bs = some pt → edEncode pt = bs`).
  3. **Sign-verify soundness (completeness):**
     ```lean
     public theorem edVerifySpec_edSignSpec (sk msg : List UInt8) (hsk : sk.length = 32) :
       match edDerivePkSpec sk, edSignSpec sk msg with
       | some pk, some sig => edVerifySpec pk msg sig = true
       | _, _ => False
     ```
  4. **Signature `S`-malleability & canonical-encoding rejection** (note: `edVerifySpec` already checks `s < orderL` and canonical `y < prime` and rejects `x = 0 ∧ sign = 1` — prove no two distinct `S` values accept the same `(pk, msg, R)`).
  5. **Cofactored vs un-cofactored / ZIP-215 / OpenSSH edge-case characterization:** Document and prove exact behavior on small-order `A`/`R` (critical for OpenSSH/TLS/blockchain consensus mismatches).
- **Value:** Upgrades `Ed25519` from "matches an unproved Lean formula" to "mathematically guaranteed valid signatures always verify, `S`-malleability is impossible, and small-order behavior is explicit" — directly backing SSH host-key & user-auth verification.
- **Difficulty:** **High** (~800–1,500 LOC; standard algebraic geometry in `ZMod prime`, e.g., Hisil–Wong–Carter–Dawson completeness of `a = -1` twisted Edwards with `d` non-square).
- **Infrastructure:** `Lib/Crypto/Field25519.lean` (`fmul_comm`, `powBits_lt_prime`, etc.) already exists; if Mathlib is not used, `Field25519` field axioms like `finv` + `fpow` correctness need proving first (~200 LOC sub-task).
- **Composability:** Directly backs **A2** (SSH host/user auth) and **E2**.

#### E2. FIPS 203 ML-KEM-768 Full Functional Spec & Decapsulation Correctness ([Lib/Crypto/MlKem.lean](../../Millipede/Lib/Crypto/MlKem.lean))
- **Sketch:** Currently `mlKemKeyGenInternal`, `mlKemEncapsInternal`, and `mlKemDecapsInternal` **all have `ensures True`**. Build:
  1. Pure FIPS 203 specification (`kPkeKeyGenSpec`, `kPkeEncryptSpec`, `kPkeDecryptSpec`, `mlKemKeyGenInternalSpec`, `mlKemEncapsInternalSpec`, `mlKemDecapsInternalSpec`) over `Sha3.{sha3_256Spec, sha3_512Spec, shake128Spec, shake256Spec}` and `MlKemNtt.{nttSpec, invNttSpec, mulNttsSpec}` (all **already proved**).
  2. Functional refinement: prove `mlKemKeyGenInternal`, `mlKemEncapsInternal`, `mlKemDecapsInternal` match those specs byte-for-byte.
  3. **Input validation (FIPS 203 §7.2/§7.3):** prove `mlKemEncapsInternal` accepts `ek` iff modulus check `ByteEncode_12(ByteDecode_12(ek)) = ek` holds (rejecting non-canonical coefficients `≥ 3329`).
  4. **FO-transform implicit-rejection check:** prove `mlKemDecapsInternal` computes re-encapsulation and returns `K' = J(z || ct)` (never leaking a decryption-failure oracle) in constant time when `ct ≠ ct'`.
  5. **Correctness (no-failure / bounded-noise theorem):** for valid K-PKE noise vectors satisfying the `ℓ_∞` error bound `‖e_total‖_∞ < ⌊q/4⌋`, prove `mlKemDecapsInternalSpec dk (encaps ek m).ct = (encaps ek m).k` (using `MlKemNtt.invNttSpec_mulNttsSpec` and `MlKem.compress_decompress_id`, **already proved**).
- **Value:** Eliminates silent post-quantum KEM bugs (wrong compression rounding, missed modulus check, broken implicit rejection enabling chosen-ciphertext key recovery / KyberSlash-class flaws, `c`/`c'` comparison bug) — directly protecting SSH's `mlkem768x25519-sha256` KEX.
- **Difficulty:** **High** (~900–1,500 LOC for full spec refinement; **+400–600 LOC** for noise-bound decapsulation correctness).
- **Infrastructure:** `Sha3`, `MlKemNtt` (`invNttSpec_nttSpec`, `nttSpec_negacyclicConv`, `invNttSpec_mulNttsSpec`), and `MlKem.compress_decompress_id` **already exist**.
- **Composability:** Directly upgrades **A2** (`mlkem768x25519-sha256` SSH KEX); shares FIPS 203/204 NTT/packing proof patterns with **E4**.

#### E3. X25519 Diffie–Hellman Commutativity & Low-Order Twist Safety ([Examples/Crypto/X25519.lean](../../Millipede/Examples/Crypto/X25519.lean))
- **Sketch:** Currently `X25519.lean` proves `x25519` matches `Rfc7748.x25519`, which is a recursive Montgomery ladder spec. Prove:
  1. **Montgomery ladder computes scalar multiplication** on Curve25519 (`y^2 = x^3 + 486662 x^2 + x` over `GF(2^255 - 19)` and its quadratic twist, using x-coordinate differential addition).
  2. **DH commutativity:**
     ```lean
     public theorem x25519_comm (a b : List UInt8) (ha : a.length = 32) (hb : b.length = 32) :
       Rfc7748.x25519 a (Rfc7748.x25519 b Rfc7748.basePoint) =
       Rfc7748.x25519 b (Rfc7748.x25519 a Rfc7748.basePoint)
     ```
  3. **All-zero output characterization (RFC 7748 §6.1):** `isZero(x25519 a u) = true` iff `u` lies in the small-order subgroup (order dividing 8) or equivalent degenerate points, justifying `X25519.isZero` checks in both `Ssh/Crypto.lean` and `Wg/WgNoise.lean`.
  4. **Equivalence check (bonus):** relate `Examples/Crypto/Field25519.lean` and `Lib/Crypto/Field25519.lean` (two separate Field25519 implementations currently exist) to a single `GF(2^255 - 19)` spec.
- **Value:** The mathematical keystone proving **both** SSH `mlkem768x25519-sha256` **and** WireGuard `Noise_IKpsk2` actually derive the same shared secret on both endpoints, and that contributory-behavior checks reject all low-order Curve25519 points.
- **Difficulty:** **High / Research-grade** (~700–1,200 LOC; Montgomery x-only group law & twist completeness is nontrivial without Mathlib elliptic curves, though far shorter than Weierstrass because `u`-only formulas work projectively on `P^1`).
- **Infrastructure:** `Examples/Crypto/Field25519.lean`, `Rfc7748.lean`, `Lib/Crypto/Field25519.lean` exist. Missing: `ZMod prime` field inversion proof (`pow (p-2)`) and Curve25519 Montgomery differential addition theorems.
- **Composability:** Shared keystone for **C1** (WireGuard `Noise_IKpsk2` round-trip) and **A2** (SSH hybrid KEX round-trip).

#### E4. FIPS 204 ML-DSA-44/65/87 Full `mlDsaVerify` Functional Refinement ([Lib/Crypto/MlDsa.lean](../../Millipede/Lib/Crypto/MlDsa.lean))
- **Sketch:** `MlDsa.lean` (4,789 LOC) already proves `montgomeryReduce_correct`, `barrettReduce_correct`, `power2Round_correct`, `decompose_correct`, `useHint_makeHint`, `invNttSpec_nttSpec`, `unpackBitsSpec_packBitsSpec`, **yet** `mlDsaVerify`, `mlDsaVerify44`, `mlDsaVerify65`, `mlDsaVerify87` have no functional contract against a pure FIPS 204 `mlDsaVerifySpec` (nor is `mlDsa65` wired into SSH even though `KexAuth.HostKeyAlg` already has a `.mldsa65` variant). Prove `mlDsaVerify{44,65,87}` refine `mlDsaVerifySpec` (including norm check `‖z‖_∞ < γ₁ - β`, hint-count check `≤ ω`, and canonical hint-ordering check — classic ML-DSA verification bugs).
- **Value:** Eliminates post-quantum signature-forgery/malleability bugs (non-canonical hint indices, off-by-one `z`-norm bounds, wrong `μ`/domain-separator encoding) and prepares `HostKeyAlg.mldsa65` for PQ SSH host-key auth.
- **Difficulty:** **High** (~800–1,400 LOC).
- **Infrastructure:** `MlDsa.lean` sub-lemmas and `Lib/Crypto/Sha3.lean` (`shake128`/`shake256`) already exist.
- **Composability:** Enables a future PQ-signed SSH variant (`mldsa65` + `mlkem768x25519-sha256`) building on **A2** and **E2**.

#### E5. AEAD Additional Security Property: Tag Uniqueness & `aeadOpen` Exact-Failure Spec ([Examples/Crypto/Aead.lean](../../Millipede/Examples/Crypto/Aead.lean) & [Lib/Crypto/Aes.lean](../../Millipede/Lib/Crypto/Aes.lean))
- **Sketch:**
  1. Prove the **converse** direction in `AeadProof.lean`: `aeadOpen_some_iff` — `aeadOpen key nonce aad ct tag = some pt` **iff** `tag = poly1305(otk, aad, ct) ∧ pt = decrypt(key, nonce, ct)` (right now `aeadSeal_opens` proves seal→open completeness, not that `aeadOpen` refuses *every* mismatched tag and leaves `out` unmodified on failure).
  2. Prove `Poly1305` pure **differential / universal-hash bound** (ε-almost-Δ-universal property over `GF(2^130 - 5)`): for distinct `(aad₁, ct₁) ≠ (aad₂, ct₂)` of length `≤ L`, the number of `r` values causing a Poly1305 tag collision modulo `2^128` is bounded by `O(L / 2^106)` (classic polynomial-root-counting bound — turns Poly1305 into a mathematically proved one-time MAC).
  3. *(Optional)* Add & verify **AES-256-GCM** (`GHASH` over `GF(2^128)` + `Lib/Crypto/Aes.aes256CtrXor`) for OpenSSH `aes256-gcm@openssh.com` (mentioned as alternative in `doc/plans/ssh.md`).
- **Value:** Proves Poly1305 authentication integrity mathematically (no subtle clamping/padding/length-encoding collision flaws, e.g., `(aad = "ab", ct = "")` vs `(aad = "a", ct = "b")`), and guarantees `aeadOpen` never writes unauthenticated plaintext to `out` on tag mismatch (preventing release of unverified plaintext).
- **Difficulty:** **Low** for `aeadOpen_some_iff` + `out' = out` on failure (~100–200 LOC); **Medium–High** for Poly1305 ε-ADU bound (~400–600 LOC) and AES-256-GCM (~700 LOC).
- **Infrastructure:** `AeadFacts.lean`, `Poly1305.lean`, `Rfc8439.lean`, `Lib/Crypto/Aes.lean`.
- **Composability:** Strengthens **A4**, **C1**, and **D1** (no unauthenticated plaintext release).

---

### Theme F — Adversarial Resource Bounds & Cross-Cutting / Other Examples

#### F1. Adversarial Per-Packet Termination, Bounded Amplification & Concrete Step/Stack Bounds for `sshServer` and `wg`
- **Sketch:** Millipede's headline theorem already guarantees *some* finite `built.stepBound` and `built.stackBound` for every reactor step (no unbounded loops, no heap, no recursion). State and prove **concrete, tight, parameterized adversarial bounds** directly over `sshServer` and `wg`:
  - **No unbounded parsing/CPU blowup:** Every `serverStep` processes at most 1 framed packet (`≤ 2028 B` wire) and makes bounded syscall invocations (`≤ K_read` `read`s, `≤ K_write` `write`s, `≤ 1` `mp_open` post-auth), and **pre-auth** `serverStep` makes **zero** X25519/ML-KEM/Ed25519 calls on malformed `KEXINIT` / wrong-length `Q_C` / invalid `mac1`.
  - **WireGuard per-datagram bound:** Any malformed UDP datagram of length `n` causes `wgStep` to exit cleanly with `0` sends and without mutating any peer's `cur`/`prev`/`window`/`mon` state (non-interference of invalid packets with valid sessions).
  - **No crash / silent drop on `maxPayloadLen` / `maxHandles` exhaustion:** When all 16 SFTP handles or 64 WireGuard routes or 16 peer slots are full, the server returns clean `SSH_FX_FAILURE` / drops cleanly without disturbing any existing handle/route/peer.
- **Value:** Prevents algorithmic-complexity / resource-exhaustion DoS (CVE-class zip-bomb / regex-backtrack / huge-`KEXINIT`-allocation / malformed-packet state-corruption crashes) — leveraging Millipede's strongest unique property (no heap + static step/stack bounds).
- **Difficulty:** **Low–Medium** (~200–350 LOC per program; pairs well with `NEXT.md`'s tighter cost bounds when those land, though invalid-packet non-mutation & syscall-count bounds need zero compiler changes).
- **Infrastructure:** `Headline.Holds.stack`/`steps`, `Sftp.HandleTable`, `WgRoute`, `WgReplay`.
- **Composability:** Complements **C4** (WireGuard amplification) and **A1** (SSH pre-auth confinement).

#### F2. `Lz4` End-to-End Compiled Binary Theorems (`lz4c_encodes` & `lz4d_decodes` + `lz4c ∘ lz4d` Round-Trip)
- **Sketch:** [Lz4RoundTrip.lean](../../Millipede/Examples/Lz4/Lz4RoundTrip.lean) proved `pack_unpack_frame_runtime` at the function level, **yet [Lz4.lean](../../Millipede/Examples/Lz4/Lz4.lean) has zero `TraceObligations` or `Headline.Holds` theorems**. Mirror [GzipTool.lean](../../Millipede/Examples/Gzip/GzipTool.lean) (`gzip_encodes`, `gunzip_decodes`):
  1. Prove `lz4c_traceObligations` / `lz4c_encodes` and `lz4d_traceObligations` / `lz4d_decodes` down to compiled machine traces (`Headline.Holds`).
  2. Prove **compiled-binary round-trip composition** (for both **Lz4** and **Gzip**, where `gzip_encodes` + `gunzip_decodes` are already proved separately but not composed): feeding any valid `lz4c`/`gzip` stdout trace into `lz4d`/`gunzip` yields the exact original input bytes, and corrupting any byte in the header/payload/CRC-32/XXH32 trailer causes `lz4d`/`gunzip` to exit non-zero (integrity detection).
- **Value:** Closes the gap between function-level compression proofs and actual compiled CLI executables (`lz4c`, `lz4d`, `gzip`, `gunzip`), preventing streaming chunk-boundary, truncation, or trailer-bypass bugs.
- **Difficulty:** **Low–Medium** (~250–400 LOC for `Lz4`, ~100 LOC for `Gzip` composition theorem).
- **Infrastructure:** `Lz4RoundTrip.lean`, `GzipTool.lean`, `Link/Traces.lean`.
- **Composability:** Reuses the exact `GzipTool.lean` pattern.

#### F3. `Kv` Crash/Truncation Integrity, Input-Bounds & Server+Client End-to-End Request/Response Soundness
- **Sketch:** `Kv` currently proves `kv_serves` (server trace matches `KvModel` store) and `kv_session` (turn-taking coupling of server and client). It does **not** couple `kvClient`'s decoded response values back to `kv`'s `KvStore` model. Prove:
  1. **End-to-end linearizable KV semantics:** Every `GET k` response observed by `kvClient` equals the last `PUT k v` (if no subsequent `DEL k` / `PUT k v'`) sent by `kvClient` along the merged global transcript.
  2. **Truncated-stream / framing-injection rejection:** A partial frame or trailing garbage after `QUIT` yields an explicit error / no partial state mutation in `KvStore`.
- **Value:** Demonstrates full-stack application-level functional correctness across two independently compiled verified binaries (a clean template for **A5** and **C5**).
- **Difficulty:** **Low–Medium** (~200–300 LOC).
- **Infrastructure:** `KvSession.lean`, `KvServes.lean`, `KvStore.lean`, `KvClient.lean`.

#### F4. Cross-Cutting `Lib/Codec.lean` Declarative Non-Malleability & `Lib/Map.lean` Refinement
- **Sketch:**
  1. **`Lib/Parser.lean` / `Lib/Codec.lean` canonical-codec law:** Prove a generic combinator theorem `canonical_unique` for `Parser`/`Format` (`lengthPrefixed`, `framed`, `takeLine`, `be4`/`le4`, etc.): any parser satisfying `Canonical p fmt` (`p b = some (v, r) → b = fmt v ++ r`) automatically yields **round-trip injectivity, non-malleability, and trailing-byte rejection** for every protocol built via `mp codec` (`Meta/Codec.lean`).
  2. **`Lib/Map.lean` functional model** (currently **0** `public theorem`s in [Lib/Map.lean](../../Millipede/Lib/Map.lean) — compare `Ring`, `SortedVec`, `Links`, `Pool`): prove `insert`/`lookup`/`delete` refine `List.lookup` / association-list semantics + no silent eviction/collision loss (upgrades `Lru` and any future SSH/WG session table).
  3. **`Lru/LruServer.lean` trace lift:** Lift `lru_refines_state` / `lru_refines` onto `Headline.Holds` (currently only `lruDemo_correct` is lifted to `Headline.Holds`).
- **Value:** Leverage across *every* Millipede protocol (SSH, SFTP, WireGuard, KV, LZ4, Gzip): proves canonical parsing once instead of per protocol, and closes the verification gap in `Lib/Map.lean`.
- **Difficulty:** **Low–Medium** (~200–400 LOC total).
- **Infrastructure:** `Lib/Parser.lean`, `Lib/Codec.lean`, `Meta/Codec.lean`, `Lib/Map.lean`.

#### F5. Generic `mp extern c` Syscall-Shim Audit / Specification Model (Reducing Trust in `sys.c`)
- **Sketch:** Right now `scripts/examples/sys.c` has 16 hand-written C wrappers over Linux raw syscalls (`mp_open`, `mp_getrandom`, `mp_lstat_path`, `mp_pread`, `mp_pwrite`, `mp_getdents64`, ...). Because `mp extern c` accepts any contract, define a **single formal Linux-shim spec** `SysShimSpec : ExternName → ... → Prop` specifying exact ABI/errno/length/NUL-termination/fd-ownership behavior for every function in `sys.c`, eliminate `mp_open`'s `AT_FDCWD` / symlink gap (switch to `openat2`), and add a **differential/property-test harness** checking `sys.c` against `SysShimSpec` (or better: move pure-slice syscalls like `getrandom`, `listen`, `accept`, `lseek`, `pread64`, `pwrite64`, `mkdirat`, `unlinkat`, `renameat`, `getdents64` directly into `Target/{X64,A64,RV64}/Syscall.lean` as verified `mp extern syscall`s, **removing them from the C TCB completely**).
- **Value:** Dramatically shrinks the TCB of `sshServer`, `sshClient`, and `wg` — removing C pointer/buffer bugs (note `mp_open`, `mp_lstat_path`, `mp_mkdirat`, `mp_unlinkat`, `mp_renameat` currently copy bytes without checking for embedded NUL bytes inside C).
- **Difficulty:** **Medium** (~400–600 LOC across `Target/*/Syscall.lean` and `Lib/Sys.lean` for promoting direct syscalls; low for `SysShimSpec` + embedded-NUL guard in `sys.c`).
- **Infrastructure:** `Target/{X64,A64,RV64}/Syscall.lean`, `Lib/Sys.lean`, `scripts/examples/sys.c`.

---

## 2. Dependency & Composability Map

```
  [Layer 0: Compiler & Library Foundations]
  ┌──────────────────┐  ┌──────────────────┐  ┌──────────────────┐  ┌───────────────────┐
  │ Headline/CHeadln │  │ LabelSound.stmt  │  │ F4: Canonical    │  │ F5: Syscall model │
  │ (PROVED)         │  │ (PROVED, Core IF)│  │ Codec & Lib.Map  │  │ shrink sys.c TCB  │
  └────────┬─────────┘  └────────┬─────────┘  └────────┬─────────┘  └─────────┬─────────┘
           │                     │                     │                      │
  [Layer 1: Crypto Math]         │                     │                      │
  ┌────────┴───┐  ┌──────────────┴┐  ┌───────────────┐ │ ┌────────────────┐  │
  │ E1: Ed25519│  │ E2: ML-KEM-768│  │ E3: X25519 DH │ │ │ E5: aeadOpen   │  │
  │ Group+Sound│  │ Spec+FO+Decap │  │ Commutativity │ │ │ iff + Poly1305 │  │
  └─────┬──────┘  └───────┬───────┘  └───┬───────┬───┘ │ └───────┬────────┘  │
        │  ┌──────────────┘              │       │     │         │           │
        │  │    ┌───────────────┐        │       │     │   ┌─────┴────────┐  │
        │  │    │ E4: ML-DSA    │        │       │     │   │ AeadProof    │  │
        │  │    │ verify spec   │        │       │     │   │ (PROVED)     │  │
        │  │    └───────────────┘        │       │     │   └─────┬────────┘  │
        ▼  ▼                             ▼       ▼     ▼         ▼           ▼
  [Layer 2: Protocol Subsystems]
  ┌──────────────────────────────┐     ┌─────────────────────────────┐  ┌──────────┐
  │ SSH:                         │     │ WireGuard:                  │  │ Other:   │
  │  A1: Pre-auth FS confinement │◄────┤  C1: Noise_IKpsk2 roundtrip │  │ F2: LZ4/ │
  │  A2: Session-bound auth/keys │     │  C2: CryptoKey routing trace│  │   Gzip   │
  │  A3: strict-kex + non-mall.  │     │  C3: Anti-replay + TAI64N   │  │ F3: KV   │
  │  A4: AEAD nonce/rekey trace  │     │  C4: Cookie + amplification │  │   lin.   │
  │  B1: Jail + symlink-safe fd  │     └──────────────┬──────────────┘  └──────────┘
  │  B2: Handle/FD ownership     │                    │
  │  B3: getdents64 refinement   │                    │
  └──────────────┬───────────────┘                    │
                 │        ┌───────────────────────────┤
                 ▼        ▼                           ▼
  [Layer 3: Cross-Cutting Security & Liveness]
  ┌─────────────────────────────────────────────────────────────────────┐
  │  D1: Zero-Key-Leakage & No-Plaintext-On-Wire (LabelSound + traces)  │
  │  D2: Key & Ephemeral Zeroization (forward-secrecy hygiene)          │
  │  D3: Declassification-Minimization & CT Call-Graph Audit            │
  │  F1: Adversarial Per-Packet Non-Mutation & Resource Bounds          │
  └──────────────┬────────────────────────────────────┬─────────────────┘
                 ▼                                    ▼
  [Layer 4: Headline End-to-End Binary Theorems]
  ┌──────────────────────────────┐     ┌────────────────────────────────┐
  │ A5: sshServer ↔ sshClient    │     │ C5: wg expiry/zeroize +        │
  │     coupled SFTP/SSH session │     │     two-peer UDP coupling      │
  └──────────────────────────────┘     └────────────────────────────────┘
```

*(Note: **A1**, **B1** (trace jail), **B2**, **B3**, **C2**, **C3**, **C4**, **D2**, **D3**, **F1**, **F2**, **F3**, **F4** do **NOT** block on the hard algebraic crypto proofs E1/E2/E3 — they can deliver immediate compiled-binary theorems right away.)*

---

## 3. Three Suggested "Starter Bundles" (Vertical Slices)

### Bundle 1 — **"Hardened Jailed SFTP Binary"** *(Fastest high-impact real-world win; zero algebraic-crypto blockers)*
- **Items:** **A1** (all-7-FS pre-auth confinement on `sshServer` trace) + **B1** (trace-level jail + `openat2`/`rootFd` symlink-escape fix in `sys.c`) + **B2** (Handle/FD ownership, mode flags, close-all-on-error) + **D2** (key zeroization postconditions + `trBuf` scrub) + **F1** (remove hardcoded fallback keys / handle-exhaustion check).
- **Headline guarantee:** *"Every compiled `sshServer` binary trace executes zero filesystem calls prior to authentication, accesses only symlink-free jailed paths inside `--root` via uniquely owned mode-checked FDs (closing all FDs on exit), and zeroizes session keys on close/error."*
- **Effort:** ~1–1.5K LOC across `SshServer.lean`, `Sftp.lean`, `AeadCipher.lean`, `Lib/Sys.lean`, `sys.c`.

### Bundle 2 — **"Production-Grade WireGuard Peer"** *(Best showcase of Millipede's unique trace + crypto-proof strengths)*
- **Items:** **C2** (trace-level CryptoKey `AllowedIPs` inbound/outbound routing + `addRoute`/`dstKey`/`srcKey` bit proofs) + **C3** (trace-level anti-replay + TAI64N monotonicity + `mark`-after-`openMsg`) + **C4** (`WgCookie` proofs + responder cookie load-shedding + UDP amplification bound `< 1×`) + **F1** (invalid-datagram non-mutation).
- **Follow-on upgrade:** Add **E3** (X25519 DH commutativity) + **C1** (`Noise_IKpsk2` round-trip) + **D2** (zeroize expired keys at `rejectAfterTime`).
- **Headline guarantee:** *"Every compiled `wg` binary enforces strict CryptoKey routing on every TUN packet, accepts each transport counter and handshake timestamp at most once (only after AEAD authentication), never amplifies unauthenticated UDP packets, and leaves peer state untouched on invalid datagrams."*
- **Effort:** ~1.1–1.7K LOC (without E3/C1); ~2.5–3.5K LOC (with E3/C1).

### Bundle 3 — **"Unconditional Post-Quantum SSH-2.0 End-to-End Assurance"** *(Flagship research-grade showcase)*
- **Items:** **E1** (Ed25519 group law + sign/verify soundness + `S`-non-malleability) + **E2** (FIPS 203 ML-KEM-768 spec + implicit rejection + decapsulation correctness) + **E3** (X25519 DH commutativity) → **A2** (session-bound Ed25519 auth & host-key pinning) + **A3** (`strict-kex`/Terrapin + no-downgrade + canonical non-malleability) + **A4** (trace-level AEAD nonce uniqueness + `chacha20-poly1305@openssh.com` length encryption) + **D1** (zero-key-leakage via `LabelSound.statement`) + **A5** (two-party `sshServer ↔ sshClient` coupling).
- **Headline guarantee:** *"Compiled `sshServer` and `sshClient` execute a mathematically verified `mlkem768x25519-sha256` + `ssh-ed25519` + `chacha20-poly1305` session immune to Terrapin prefix truncation, algorithm downgrade, signature replay/malleability, nonce reuse, and key leakage — and compose into a single accepted global SSH+SFTP transcript."*
- **Effort:** Multi-month / flagship milestone (~4–7K LOC), naturally decomposed across the Layer 1 → Layer 2 → Layer 4 dependency chain.

*(Quick bonus pick for immediate low-cost polish alongside any bundle: **F2** `lz4c_encodes`/`lz4d_decodes` + `gzip`/`gunzip` round-trip, ~350 LOC, and **F4** `Lib/Parser` canonical-codec theorem + `Lib/Map` functional model, ~300 LOC.)*

---

## 4. Notable Concrete Bugs & Discrepancies Spotted During Survey

1. **`SshServer.lean` / `sys.c` symlink escape:** `validateAndJoinJailedPath` rejects `..`, NUL, and leading `/`, but `mp_open` calls `openat(AT_FDCWD, ...)` with **no `O_NOFOLLOW` or `openat2(RESOLVE_BENEATH)`**.
2. **`SshServer.lean` pre-auth trace gap vs `WORKLIST.md`:** Stage 3 lists pre-auth `Trace` confinement as landed, but `mp program sshServer` has **no `trace` clause**, and per-helper postconditions only exclude `mp_open` (not `mp_lstat_path`, `mp_mkdirat`, `mp_unlinkat`, `mp_renameat`, `mp_pread`, `mp_pwrite`, `mp_getdents64`).
3. **`SshServer.lean` default keys fallback:** `serverInitDefaultKeys` runs before `serverInitFromArgs`; omitting `--host-key` / `--authorized-keys` silently falls back to hardcoded seeds `0x31` / `0x42`.
4. **`SshServer.lean` FD leak on error & missing handle mode tracking:** `serverSftpCloseAllHandles` is not called on `serverStep`/`serverStepSftp` error paths, and `HandleTable` does not record read/write mode (delegating entirely to the kernel).
5. **`Ssh/Session.lean` SSH framing & `strict-kex` gaps:** `sealStreamPacket` uses all-zero `padBuf` and sends the 4-byte `packet_length` in plaintext as AAD (non-standard vs OpenSSH `chacha20-poly1305@openssh.com`); `sshNonceOf` is little-endian; `serverExchangeKexInit` discards `NegotiatedKex`; `serverStageKex` does not check `"ssh-userauth"` service name or `strict-kex`.
6. **`Ssh/Crypto.lean` & `SshServer.lean` secret handling:** `r.hostSk`, `r.encKeyBytes`, `r.decKeyBytes` live as public `Arr UInt8 32` in `ServerRoot`; `serverKexExchange` copies `r.trPub` into local `trBuf` containing `rawK` and never scrubs it; `SshServer.lean` / `SshClient.lean` do not set `mp.constantTime true`; `CipherState.Step`/`CipherKeys.Step` are `abbrev := True`.
7. **`sys.c` embedded-NUL check:** `mp_open`, `mp_lstat_path`, `mp_mkdirat`, `mp_unlinkat`, `mp_renameat` copy `len` bytes into a C buffer and NUL-terminate without rejecting embedded `0x00` bytes inside the C shim (safe only for callers that prove `checkNoNul` first).
8. **`Wg/` unproved/unwired parts:** `WgCookie.lean` has zero proofs, `sameAt` is non-CT, and the responder never calls `makeCookie`/`sealCookie`/`mac2Ok`; `storeKey` releases session keys into public `Arr UInt8 32`; `WgRoute` comments that `addRoute`/`dstKey`/`srcKey` are untested by proof.
9. **`Lib/Crypto/` gaps:** `MlKem.{KeyGen,Encaps,Decaps}Internal` all have `ensures True`; `Ed25519` lacks group law and `edVerifySpec_edSignSpec`; `X25519` lacks DH commutativity; `MlDsa` lacks top-level `mlDsaVerify` spec; two separate `Field25519.lean` files exist (`Examples/Crypto/Field25519.lean` and `Lib/Crypto/Field25519.lean`).
10. **`Lib/Map.lean` & `Examples/Lz4/Lz4.lean`:** `Lib/Map.lean` has 0 `public theorem`s; `Lz4.lean` has no `TraceObligations` / `Headline.Holds` theorem despite `Lz4RoundTrip.lean` proving `pack_unpack_frame_runtime`.
