# SSH Modularity, Abstraction, and OpenSSH 10.0 Interop Plan

`Millipede/Examples/Ssh/` spans 29,579 LOC across 13 files. `SshServer.lean` (133 `mp def`s,
2,707 LOC) and `SshClient.lean` (111 `mp def`s, 2,207 LOC) currently compile as monolithic `mp unit`s
(~3–4 min recheck each), pass 8–19 scratch-buffer parameters per helper, duplicate 14+ framing and
zeroization helpers, and reject stock `OpenSSH_10.0p2` right after banner exchange because
OpenSSH's `KEXINIT` (~550–1,400 bytes) overflows `icBuf : Arr UInt8 300`.

This plan runs in four stages in parallel with `doc/plans/proof_abstraction_roadmap.md`.

## Stage 1: Fast-Iteration Submodule Split and Shared Wire/Bundle Layer

- Extract `SshWire.lean` shared by server and client: `PacketPipe` (3 fields), `PacketSec` (2
  guarded secret fields), `KeyFileScratch` (4 fields), `closeQuietly`, and the 14+ duplicated
  framing, zeroization, banner, random-cookie, and SFTP unwrap helpers. Delete dead code
  (`serverAcceptSftp`, `clientCopySecret32`, duplicate `encodeSftp*Buf`).
- Split `SshServer.lean` into `ServerTypes`, `ServerArgs`, `ServerHandshake`, `ServerSftp`,
  `ServerPty`, and thin `SshServer` (12–28 `mp def`s per unit, 4-way parallel fan-out above
  `ServerTypes`, preserving `namespace Millipede.Examples.Ssh.Server`).
- Split `SshClient.lean` into `ClientTypes`, `ClientArgs`, `ClientHandshake`, `ClientSftp`,
  `ClientPty`, and thin `SshClient` (4-way parallel fan-out above `ClientTypes`, preserving
  `namespace Millipede.Examples.Ssh.Client`).
- Collapse 11–19 parameter helpers (`serverInitFromArgs`, `clientInitFromArgs`,
  `serverHandleChannelReqIo`, `serverTrySpawnPtyShell`, `sftpReply*`) onto `PacketPipe`,
  `PacketSec`, `KeyFileScratch`, `&mut r.pty`, and `&mut r.sftp`, and flatten nested `match`
  ladders (`clientHandleShellPacket`, `Session.tcpListen`).
- Wire all new `mp unit`s in `mp program`, `scripts/examples/ssh/run.sh`,
  `scripts/test-examples.sh`, and `Millipede/Examples.lean`.
- **Gate:** `Theorems.lean` builds green, `scripts/examples/ssh/run.sh` passes all self-to-self
  tests, and single-submodule edit/recheck drops to ≤ 60 s.

## Stage 2: OpenSSH 10.0 `ssh` Interop (KEXINIT, Auth Loop, Channels, PTY/Exec)

- Widen wire and transcript buffers (`icBuf` 2048 B, `isBuf` 512 B, `vcBuf`/`vsBuf` 256 B,
  `sessionPayloadMax` 4096 B, `sessionWireMax` 4160 B, `trPub` 6144 B); fix client 1-byte
  `NEWKEYS`; track pre-`NEWKEYS` sequence numbers and enforce `strict-kex` seq 0; add central
  `recvAppPkt` skipping `IGNORE`/`DEBUG`/`EXT_INFO` post-`NEWKEYS` and replying `REQUEST_FAILURE`
  (82) to `GLOBAL_REQUEST` (80).
- Implement full RFC 4252 userauth loop in `ServerHandshake` + `UserAuthCrypto`: `"none"` →
  `USERAUTH_FAILURE("publickey")`, unsigned `"publickey"` query → `SSH_MSG_USERAUTH_PK_OK` (60),
  signed `"publickey"` checking `"ssh-connection"` → `USERAUTH_SUCCESS` (52), up to 10 attempts.
- Parse `SSH_MSG_CHANNEL_OPEN` properly (verify `"session"`, store and use `r.chan.remoteId`), add
  `SSH_MSG_CHANNEL_WINDOW_ADJUST` (93), widen `Channel.maxModesLen` to 512 / `maxChanReqWireLen`
  to 1024, reply `CHANNEL_FAILURE` (100) to unknown `CHANNEL_REQUEST`s, send `"exit-status"` on
  child exit, and honor `want_reply` and non-PTY `exec`.
- **Gate:** Stock `OpenSSH_10.0p2` `/usr/bin/ssh` (`exec` and `-tt` interactive PTY) passes as a
  hard assertion in `scripts/examples/ssh/run.sh`.

## Stage 3: OpenSSH 10.0 `sftp` Full Interop

- Canonicalize SFTP paths relative to the jail root (`FXP_REALPATH`, leading `'/'`, `"."`) while
  preserving proved `JailedPathOk` (`..`-free, NUL-free, `tryOpenBeneath rootFd`).
- Walk all `linux_dirent64` records in `encodeSftpReaddirName` (linking to `Sftp.parseDirents64`).
- Advertise safe `maxPacket` (3584 B) and add SFTP byte-stream reassembly over `CHANNEL_DATA`
  (supporting default `sftp put` chunks).
- Wire `FXP_REMOVE`, `FXP_MKDIR`, `FXP_RMDIR`, `FXP_RENAME`, `FXP_SETSTAT`/`FSETSTAT`,
  `O_APPEND`/`O_EXCL`, and `FX_BAD_MESSAGE` recovery without disconnecting.
- **Gate:** Stock `OpenSSH_10.0p2` `/usr/bin/sftp` batch session (`ls`, `put`, `get`, `mkdir`,
  `rename`, `rm`, `rmdir`, `cd`, plus `get ../etc/passwd` rejection) passes as a hard assertion in
  `scripts/examples/ssh/run.sh`.

## Stage 4: Codec Proof Compression and High-Level Protocol Theorems

- Extract shared `Window`/`Slice`/`Parser` lemmas and `WireCodec` combinators (`seq`, `tag`,
  `lengthPrefixed`, `taggedSum`) to compress `Keys.lean`, `Channel.lean`, `Sftp.lean`,
  `Transport.lean`, and `KexAuth.lean` (~4,000–6,500 LOC reduction, 0 `unusedSimpArgs` warnings).
- Replace raw tuple `ServerRoot.Inv` / `ClientRoot.Inv` projections with named invariant structures.
- Lift whole-trace `Headline.Holds` confinement theorems (`sshServer_headline_preAuth_no_fs`,
  `sshServer_headline_jailed_fs_only`), high-level `SshServerSpec` state-machine refinement
  (`serverStep_refines_spec`), reactor-connected `HybridKexHandshake` agreement, and SFTP
  functional laws (`sftp_readdir_complete`, `sftp_open_write_read_roundtrip`,
  `sftp_handle_no_leak`) in `Millipede/Examples/Ssh/Theorems.lean`.

## Stage 5: Stock OpenSSH `sshd` Client Interop (`sshClient.run` → `sshd`)

- Widen client incoming `KEXINIT` buffer/cap in `ClientHandshake.lean` (from 512 B to ≥ 2,048 B)
  and handle OpenSSH `sshd` server behaviors (`SSH_MSG_EXT_INFO`, `SSH_MSG_GLOBAL_REQUEST`
  `"hostkeys-00@openssh.com"`, `SSH_MSG_DEBUG`/`IGNORE`, `SSH_MSG_USERAUTH_PK_OK`, large server
  window/packet sizes, and SFTP `sftp-server` subsystem framing).
- Add `--user <name>` CLI option to `ClientArgs.lean` (defaulting to current/configured username)
  so unprivileged `sshd` accepts authentication cleanly.
- **Gate:** Launch an isolated unprivileged stock `OpenSSH_10.0p2` `/usr/sbin/sshd -D -e -f <tmp>`
  on `127.0.0.1:<port>` in `scripts/examples/ssh/run.sh` (with `StrictModes no`, temporary host key
  and `authorized_keys`, `Subsystem sftp internal-sftp`, and `trap` cleanup) and verify
  `sshClient.run` end-to-end against stock `sshd` for `--exec`, interactive PTY `--shell`, and SFTP
  roundtrip (`OPEN`/`WRITE`/`READ`/`STAT`/`READDIR`/`CLOSE`), plus host-key mismatch rejection.

## Stage 6: SSH Contract & Proof Readability Pass (`requires`/`ensures` ≤ 4 Conjuncts)

- Refactor `Millipede/Examples/Ssh/` reactor, handshake, SFTP, PTY, and session modules
  (`Client{Handshake,Sftp,Pty,Args,Types}`, `Server{Handshake,Sftp,Pty,Args,Types}`, `Session`,
  `SshWire`, `Crypto`, `UserAuthCrypto`, `AeadCipher`, `SshClient`, `SshServer`) so every
  `requires` and `ensures` clause has at most 4 top-level conjuncts using named domain predicates
  (`TranscriptBounds`, `PreAuthFrame`, `SessionFrame`, `SftpReady`, `ServerRoot.Inv`,
  `ClientRoot.Inv`), and bring all `Millipede/Examples/Ssh/*.lean` files to 0 findings under
  `lean-readability.py` and 100% `lean-fmt`.
- Add client-side whole-trace `Headline.Holds` security theorems (host-key pinning before auth,
  pre-auth no-channel-data, post-auth AEAD active) alongside server confinement theorems in
  `Millipede/Examples/Ssh/Theorems.lean`.
