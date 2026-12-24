# Real, minimal, high-integrity SSH client and server

`Millipede/Examples/Ssh/` already contains verified codecs, parsers, and protocol state machines across `Base64.lean`, `Transport.lean`, `KexAuth.lean`, `Channel.lean`, `Keys.lean`, `Sftp.lean`, and `Session.lean`, plus pipe-based smoke-test executables (`SshServer.lean`, `SshClient.lean`). This plan turns those building blocks into real, locked-down, production-capable verified SSH-2.0 / SFTP v3 client and server executables.

## Design goals

- **Real protocols and OS interfaces:** real TCP sockets (`listen`/`accept4`/`connect`), real config and OpenSSH key-file loading (`openssh-key-v1` private keys, `ssh-ed25519` public keys / `authorized_keys`), real cryptography (`mlkem768x25519-sha256` / `curve25519-sha256`, `ssh-ed25519`, `chacha20-poly1305@openssh.com` / `aes256-gcm@openssh.com`), real jailed filesystem SFTP v3, and interactive PTY / shell forwarding.
- **High-integrity proofs:** replace `ensures True` reactor wrappers with `mp guard` state-machine enforcement, coupled `mp program` invariants, `Trace`-level pre-auth confinement, path-jail confinement, and end-to-end `Secret UInt8` + `mp.constantTime true` non-interference.
- **Zero redundancy:** eliminate duplicated constants, byte-comparison helpers, wire primitives, and client/server boilerplate across `Millipede/Examples/Ssh/`.

## Stages

### Stage 1 — Cleanup, deduplication, constants, and `mp guard` state-machine proofs

- Replace magic literal numbers (SSH message IDs, SFTP packet types, buffer/window/payload bounds, banner bytes) in `Session.lean`, `SshServer.lean`, `SshClient.lean`, `KexAuth.lean`, and `Sftp.lean` with named constants.
- Deduplicate shared helpers:
  - Unify constant-time byte comparison (eliminate non-CT `Session.eqPubKey32` and redundant `ctEq*` copies where clean without breaking exported test APIs).
  - Move shared banner and `negotiateKex` helpers from `SshServer.lean` and `SshClient.lean` into `Session.lean`.
  - Wire `SshClient.lean` through `Channel.encodeChannelRequestExec` instead of hand-encoding `SSH_MSG_CHANNEL_REQUEST`.
- Add `mp guard SessionPhase step SessionPhase.Step` (or equivalent monotone/valid phase guard) and strengthen `SshServer` / `SshClient` `mp def` contracts and `mp program` invariants so `r.phase` is coupled to `r.transport.state`, `r.auth.phase`, and `r.chan` (proving channel open and SFTP steps require `r.auth.phase = .succeeded` and `r.transport.state = .connected`, and connecting `serverStep` / `clientStep` transitions to `SessionPhase.Step` / `sessionMonitor`).

### Stage 2 — End-to-end verified cryptography (`mp.constantTime`)

- Add `getrandom` support (`mp extern syscall` or thin C shim) for ephemeral KEX key generation and `KEXINIT` cookies.
- Wire real `mlkem768x25519-sha256` (and/or `curve25519-sha256`) KEX using `Millipede/Lib/Crypto/{MlKem,Sha256,Sha512,Ed25519}` and `Millipede/Examples/Crypto/{X25519,Aead,Poly1305}`, RFC 4253 exchange-hash `H` + directional key derivation + `NEWKEYS`.
- Wire `chacha20-poly1305@openssh.com` (or `aes256-gcm@openssh.com`) AEAD packet framing with sequence-number monotonicity and `mp guard` on cipher state / zeroization.
- Wire real Ed25519 host-key signing/verification and `publickey` user-authentication signature verification, keeping private keys, shared secrets, and AEAD keys typed as `Secret UInt8` under `set_option mp.constantTime true`.

### Stage 3 — Real TCP, config/key-file loading, jailed filesystem SFTP, and OpenSSH interop

- Add minimal socket and filesystem wrappers (`listen`, `accept4`, `setsockopt`, `pread`/`pwrite`/`lseek`, `fstat`/`lstat`, `getdents64`, `unlinkat`/`mkdirat`/`renameat`).
- Load CLI arguments, server/client configuration, `openssh-key-v1` host/client keys, and `authorized_keys` (`ssh-ed25519`) via `Keys.lean` and `Millipede/Lib/Args.lean`, keeping config/keys `frozen` via `mp guard`.
- Implement real SFTP v3 (`OPEN`/`READ`/`WRITE`/`STAT`/`READDIR`/`CLOSE`) over a configured root directory with a proved path-confinement normalizer (no `..` escape, no NUL bytes) and pre-auth `Trace` confinement (no filesystem `openAt` before authentication).
- Add automated live interop tests against system OpenSSH (`ssh`, `sftp`, `sshd`) when available.

### Stage 4 — Interactive PTY and shell forwarding

- Add PTY and process syscall wrappers (`/dev/ptmx`, `TIOCGPTN`/`TIOCSPTLCK`/`TIOCSWINSZ`, raw tty `TCGETS`/`TCSETS`, `fork`/`setsid`/`execve`/`waitpid`).
- Implement a `poll`-based multiplexing loop for interactive SSH sessions (client raw-tty ↔ encrypted TCP, server encrypted TCP ↔ PTY master).
