module

public import Millipede.Examples.Ssh.Crypto
public import Millipede.Examples.Ssh.Session
public import Millipede.Examples.Ssh.UserAuthCrypto

/-!
# End-to-end SSH-2.0 / SFTP v3 / PTY server reactor

`sshServer` serves SSH-2.0 and SFTP v3 / PTY shell & exec sessions over stdio or `--listen` TCP:
version banner exchange, `KEXINIT` algorithm negotiation (`mlkem768x25519-sha256` with OpenSSH
`strict-kex`), Ed25519 public-key user authentication, session channel open (`"sftp"` subsystem
with `--root` `openat2` confinement, or PTY `"shell"`/`"exec"`), and `chacha20-poly1305@openssh.com`
AEAD framing with dual-key length encryption.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux"
set_option mp.constantTime true

namespace Millipede.Examples.Ssh.Server

open Millipede Millipede.Lib Millipede.Lib.Io Millipede.Lib.Sys Millipede.Lib.Ssh
open Millipede.Lib.Crypto
open Millipede.Examples.Ssh.Base64 Millipede.Examples.Ssh.KexAuth
open Millipede.Examples.Ssh.Channel Millipede.Examples.Ssh.Keys Millipede.Examples.Ssh.Sftp
open Millipede.Examples.Ssh.Crypto
open Millipede.Examples.Ssh.Session

/-- Default PTY width in columns when `pty-req` or `window-change` specifies `0`. -/
public abbrev ptyDefaultCols : UInt64 := 80

/-- Default PTY height in rows when `pty-req` or `window-change` specifies `0`. -/
public abbrev ptyDefaultRows : UInt64 := 24

/-- Poll timeout in milliseconds for PTY/socket multiplexing. -/
public abbrev pollTimeoutMs : UInt64 := 50

/-- Trace predicate excluding all filesystem externs (`mp_open`, `mp_open_beneath`, `mp_lstat_path`,
`mp_mkdirat`, `mp_unlinkat`, `mp_renameat`, `mp_pread`, `mp_pwrite`, `mp_getdents64`). -/
@[expose]
public def PreAuthFsSafe (e : Event) : Prop :=
  e.call.name ≠ .cfn "mp_open" ∧
  e.call.name ≠ .cfn "mp_open_beneath" ∧
  e.call.name ≠ .cfn "mp_lstat_path" ∧
  e.call.name ≠ .cfn "mp_mkdirat" ∧
  e.call.name ≠ .cfn "mp_unlinkat" ∧
  e.call.name ≠ .cfn "mp_renameat" ∧
  e.call.name ≠ .cfn "mp_pread" ∧
  e.call.name ≠ .cfn "mp_pwrite" ∧
  e.call.name ≠ .cfn "mp_getdents64"

/-- Immutable server configuration loaded at `serverInit` and frozen thereafter. This is data. -/
public structure ServerConfig where
  /-- whether to listen on TCP (`127.0.0.1:<listenPort>`) instead of stdio -/
  tcpMode : Bool
  /-- TCP listen port when `tcpMode` is true -/
  listenPort : UInt64
  /-- whether a jailed SFTP root directory is configured -/
  hasRoot : Bool
  /-- SFTP root directory path bytes -/
  rootPath : Arr UInt8 256
  /-- length of `rootPath` (at most 255) -/
  rootLen : UInt64
  /-- whether host and authorized user keys were loaded or explicitly enabled via `--test-keys` -/
  keysLoaded : Bool
  /-- whether `--test-keys` was passed on the command line -/
  testKeys : Bool
  /-- 32-byte Ed25519 host public key (frozen after `serverInit`) -/
  hostPk : Arr UInt8 32
  /-- 32-byte authorized client Ed25519 public key (frozen after `serverInit`) -/
  expectedUserPk : Arr UInt8 32
  deriving Data

public abbrev ServerConfig.Step (_a _b : ServerConfig) : Prop := True

/- Initialize `ServerConfig` (sole mutating operation for frozen config fields). -/
public mp def ServerConfig.init (cfg : &mut ServerConfig) (tcpModeByte : UInt8) (listenPort : UInt64)
  (hasRootByte : UInt8) (rootPath : &Arr UInt8 256) (rootLen : UInt64)
  (keysMode : UInt8) (hostPk expectedUserPk : &Arr UInt8 32)
  requires rootLen ≤ 255 ensures cfg'.rootLen ≤ 255 : Unit := do
  cfg.tcpMode := tcpModeByte != 0
  cfg.listenPort := listenPort
  cfg.hasRoot := hasRootByte != 0
  for i in 0...<256 do
    cfg.rootPath[i] := rootPath[i]
  cfg.rootLen := rootLen
  cfg.keysLoaded := keysMode != 0
  cfg.testKeys := keysMode == 2
  for i in 0...<32 do
    cfg.hostPk[i] := hostPk[i]
    cfg.expectedUserPk[i] := expectedUserPk[i]

mp guard ServerConfig ops [ServerConfig.init] rel ServerConfig.Step

@[grind =]
private theorem channel_wf_init :
    Sftp.Channel.Wf (Sftp.Channel.mk 0 0 0 sessionChannelInitWin 0 sessionChannelMaxPkt false false) = True := by
  simp [Sftp.Channel.Wf, sessionChannelMaxPkt]

@[grind =]
private theorem user_auth_wf_init :
    Spec.UserAuthWf { phase := AuthPhase.ready, attempts := 0, maxAttempts := sessionAuthMaxAttempts, allowNone := false } = True := by
  simp [Spec.UserAuthWf, sessionAuthMaxAttempts]

@[grind =]
private theorem trace_always_singleton_eq (P : Event → Prop) (e : Event) :
    Trace.Always P [e] = P e :=
  propext ⟨fun h => h e (by simp), fun h x hx => by simp at hx; subst hx; exact h⟩

@[grind →]
private theorem preAuthFsSafe_of_syscall (n : Nat) (e : Event) (h : e.call.name = .syscall n) :
    PreAuthFsSafe e := by
  simp [PreAuthFsSafe, h]

@[grind ->]
private theorem trace_always_preAuthFsSafe_of_syscall (n : Nat) (w : List Event)
    (h : Trace.Always (Trace.Calls (.syscall n)) w) :
    Trace.Always PreAuthFsSafe w :=
  Trace.Always.mono h fun _ he => by simp [Trace.Calls] at he; simp [PreAuthFsSafe, he]

@[grind ->]
private theorem trace_always_preAuthFsSafe_of_isSyscall (w : List Event)
    (h : Trace.Always IsSyscallEvent w) :
    Trace.Always PreAuthFsSafe w :=
  Trace.Always.mono h fun _ he => by
    rcases he with ⟨n, hn⟩ | hn | hn <;> simp [PreAuthFsSafe, hn]

/-- Secret server key material and plaintext packet staging buffer (zeroized on close/error). -/
public structure ServerSecret where
  /-- 32-byte Ed25519 host secret seed (zeroized on close/error) -/
  hostSk : Arr (Secret UInt8) 32
  /-- 4 x 32-byte AEAD + length-encryption keys (zeroized on close/error) -/
  cipherKeys : CipherKeys
  /-- plaintext packet staging buffer for AEAD seal/open (zeroized on close/error) -/
  ptSec : Arr (Secret UInt8) sessionWireMax
  deriving Data

mp guard ServerSecret

/-- SSH handshake transcript, session identifier, and `strict-kex` negotiation flags. -/
public structure ServerTranscript where
  /-- 32-byte session identifier `H` -/
  sessionId : Arr UInt8 32
  /-- client banner `V_C` (without CR/LF) -/
  vcBuf : Arr UInt8 64
  /-- length of `vcBuf` -/
  vcLen : usize
  /-- server banner `V_S` (without CR/LF) -/
  vsBuf : Arr UInt8 64
  /-- length of `vsBuf` -/
  vsLen : usize
  /-- client `KEXINIT` payload `I_C` -/
  icBuf : Arr UInt8 300
  /-- length of `icBuf` -/
  icLen : usize
  /-- server `KEXINIT` payload `I_S` -/
  isBuf : Arr UInt8 300
  /-- length of `isBuf` -/
  isLen : usize
  /-- whether OpenSSH `strict-kex` was negotiated -/
  strictKex : Bool
  /-- whether client's `first_kex_packet_follows` guess matched -/
  kexGuessOk : Bool
  deriving Data

/-- Key-exchange scratch buffers (public wire/transcript staging). -/
public structure ServerKexBufs where
  /-- ML-KEM-768 encapsulation key scratch -/
  ekBuf : Arr UInt8 1184
  /-- ML-KEM-768 ciphertext scratch -/
  ctBuf : Arr UInt8 1088
  /-- hybrid client ephemeral public key `Q_C` -/
  qcBuf : Arr UInt8 1216
  /-- hybrid server ephemeral public key `Q_S` -/
  qsBuf : Arr UInt8 1120
  /-- KEX reply output buffer -/
  kexOutBuf : Arr UInt8 1920
  /-- 3360-byte scratch backing exchange hash transcript -/
  trPub : Arr UInt8 3360
  /-- CSPRNG scratch buffer -/
  randBuf : Arr UInt8 96
  deriving Data

/-- General-purpose command-line, key-parsing, and framing scratch buffers. -/
public structure ServerScratchBufs where
  /-- 256-byte scratch buffer A -/
  bufA : Arr UInt8 256
  /-- 256-byte scratch buffer B -/
  bufB : Arr UInt8 256
  /-- 256-byte scratch buffer C -/
  bufC : Arr UInt8 sessionBannerMax
  /-- 4096-byte `/proc/self/cmdline` buffer -/
  cmdBuf : Arr UInt8 4096
  /-- 1024-byte key-file scratch buffer A -/
  keyScratchA : Arr UInt8 1024
  /-- 1024-byte key-file scratch buffer B -/
  keyScratchB : Arr UInt8 1024
  /-- 768-byte Base64-decoded key scratch buffer -/
  keyScratchBin : Arr UInt8 768
  /-- 512-byte private key section scratch buffer -/
  keyScratchPriv : Arr UInt8 512
  /-- user-auth signature input scratch -/
  signDataBuf : Arr UInt8 512
  deriving Data

/-- Jailed SFTP handle table, OS file descriptors, root directory fd, and SFTP packet buffers. -/
public structure ServerSftpState where
  /-- SFTP open handle table -/
  handles : Sftp.HandleTable
  /-- OS file descriptors corresponding to `handles` slots -/
  handleFds : Arr UInt64 16
  /-- active SFTP handle slot -/
  handleSlot : UInt32
  /-- opened `--root` directory fd for `tryOpenBeneath` confinement -/
  rootFd : UInt64
  /-- 1024-byte SFTP incoming payload buffer -/
  sftpBuf : Arr UInt8 1024
  /-- 1024-byte SFTP outgoing payload buffer -/
  sftpOutBuf : Arr UInt8 1024
  deriving Data

/-- PTY/shell/exec channel state and multiplexing buffers. -/
public structure ServerPtyState where
  /-- whether a PTY master descriptor is currently open -/
  ptyOpen : Bool
  /-- PTY master file descriptor -/
  ptyMasterFd : UInt64
  /-- spawned child shell PID -/
  childPid : UInt64
  /-- whether `pty-req` was received -/
  hasPty : Bool
  /-- PTY terminal rows -/
  ptyRows : UInt64
  /-- PTY terminal columns -/
  ptyCols : UInt64
  /-- `exec` command bytes (empty for interactive `shell`) -/
  ptyCmd : Arr UInt8 256
  /-- length of `ptyCmd` -/
  ptyCmdLen : usize
  /-- `/dev/pts/<N>` scratch buffer -/
  ptsNameBuf : Arr UInt8 32
  /-- PTY/shell outgoing packet staging buffer -/
  shellOutBuf : Arr UInt8 sessionPayloadMax
  /-- PTY/shell incoming data buffer -/
  shellInBuf : Arr UInt8 1024
  /-- whether `SSH_MSG_CHANNEL_EOF` was received from peer -/
  remoteEof : Bool
  /-- whether `SSH_MSG_CHANNEL_EOF` was sent to peer -/
  localEof : Bool
  deriving Data

/-- Mutable state of the SSH/SFTP server reactor. This is data. -/
public structure ServerRoot where
  /-- frozen server configuration -/
  cfg : ServerConfig
  /-- whether the reactor has finished and is ready to exit -/
  closed : Bool
  /-- whether the session ended with an error or auth rejection -/
  failed : Bool
  /-- current session phase -/
  phase : SessionPhase
  /-- transport state and sequence numbers -/
  transport : TransportSession
  /-- user authentication state -/
  auth : UserAuthState
  /-- SFTP channel state -/
  chan : Sftp.Channel
  /-- AEAD cipher state (active after `NEWKEYS`) -/
  cipher : CipherState
  /-- output file descriptor (`stdoutFd` in stdio mode, accepted socket in TCP mode) -/
  outFd : UInt64
  /-- listening socket file descriptor in TCP mode -/
  listenFd : UInt64
  /-- buffered input and packet framing buffers -/
  io : IoStream
  /-- secret key material and plaintext staging buffer -/
  sec : ServerSecret
  /-- handshake transcript and strict-kex flags -/
  tr : ServerTranscript
  /-- key-exchange scratch buffers -/
  kex : ServerKexBufs
  /-- command-line and framing scratch buffers -/
  scratch : ServerScratchBufs
  /-- jailed SFTP handle and directory-fd state -/
  sftp : ServerSftpState
  /-- PTY shell/exec state -/
  pty : ServerPtyState
  deriving Data

mp guard ServerRoot

/-- Level-1 abstract protocol model of `ServerRoot`, isolating protocol state from
concrete scratch-buffer layouts. This is proof-only data. -/
public structure SshServerModel where
  phase : SessionPhase
  closed : Bool
  failed : Bool
  transportState : TransportState
  cipherActive : Bool
  cipherEpoch : UInt64
  seqSend : UInt64
  seqRecv : UInt64
  auth : UserAuthState
  chan : Sftp.Channel
  ptyOpen : Bool
  rootLen : Nat
  keysLoaded : Bool
  vc : List UInt8
  vs : List UInt8
  ic : List UInt8
  is : List UInt8
  sessionId : List UInt8
  hostPk : List UInt8
  expectedUserPk : List UInt8

/-- Project concrete `ServerRoot` onto its abstract `SshServerModel`. -/
@[expose]
public def ServerRoot.model (r : ServerRoot) : SshServerModel :=
  { phase := r.phase
    closed := r.closed
    failed := r.failed
    transportState := r.transport.state
    cipherActive := r.cipher.active
    cipherEpoch := r.cipher.epoch
    seqSend := r.cipher.sendSeq
    seqRecv := r.cipher.recvSeq
    auth := r.auth
    chan := r.chan
    ptyOpen := r.pty.ptyOpen
    rootLen := r.cfg.rootLen.toNat
    keysLoaded := r.cfg.keysLoaded
    vc := r.tr.vcBuf.toList.take r.tr.vcLen
    vs := r.tr.vsBuf.toList.take r.tr.vsLen
    ic := r.tr.icBuf.toList.take r.tr.icLen
    is := r.tr.isBuf.toList.take r.tr.isLen
    sessionId := r.tr.sessionId.toList
    hostPk := r.cfg.hostPk.toList
    expectedUserPk := r.cfg.expectedUserPk.toList }

/-- Concrete buffer-length well-formedness on `ServerRoot`. -/
public abbrev ServerRoot.BufWf (r : ServerRoot) : Prop :=
  r.cfg.rootLen ≤ 255 ∧
  r.tr.vcLen ≤ 64 ∧
  r.tr.vsLen ≤ 64 ∧
  r.tr.icLen ≤ 300 ∧
  r.tr.isLen ≤ 300 ∧
  r.pty.ptyCmdLen ≤ 256

/-- Protocol-level invariant on the abstract `SshServerModel` (independent of concrete buffer
layouts), including `A2` session-bound Ed25519 user-authentication binding. -/
public abbrev SshServerModel.Inv (m : SshServerModel) : Prop :=
  Spec.UserAuthWf m.auth ∧
  0 < m.auth.maxAttempts ∧
  Sftp.Channel.Wf m.chan ∧
  (m.ptyOpen = true → m.phase = .shellActive) ∧
  (m.phase = .init → m.transportState = .init ∧ m.cipherActive = false) ∧
  (m.phase = .bannerExchanged → m.transportState = .bannerSent ∧ m.cipherActive = false) ∧
  (m.phase = .userAuth → m.transportState = .userAuth ∧ m.cipherActive = true) ∧
  (m.phase.rank < SessionPhase.authenticated.rank → m.auth.phase ≠ .succeeded) ∧
  (m.phase.rank ≥ SessionPhase.authenticated.rank ∧ m.phase ≠ .rejected ∧ m.phase ≠ .closed →
    m.auth.phase = .succeeded ∧ m.transportState = .connected ∧ m.cipherActive = true ∧
    ∃ (user service pkBlob sig64 : List UInt8),
      user.length ≤ 64 ∧ service.length ≤ 64 ∧ pkBlob.length ≤ 128 ∧ sig64.length = 64 ∧
      Ed25519.edVerifySpec m.expectedUserPk
        (userAuthSignDataSpec m.sessionId user service pkBlob) sig64 = true) ∧
  (m.phase = .channelOpen → m.chan.phase.toNat = 1) ∧
  (m.phase.rank ≥ SessionPhase.sftpReady.rank ∧ m.phase ≠ .rejected ∧ m.phase ≠ .closed →
    m.chan.phase.toNat ≥ 2)

/-- Coupled invariant relating `ServerRoot.phase` to `transport.state`, `auth.phase`, `chan`,
transcript lengths, PTY confinement, AEAD cipher activation, and `A2` Ed25519 user-auth binding. -/
public abbrev ServerRoot.Inv (r : ServerRoot) : Prop :=
  Spec.UserAuthWf r.auth ∧
  0 < r.auth.maxAttempts ∧
  Sftp.Channel.Wf r.chan ∧
  r.cfg.rootLen ≤ 255 ∧
  r.tr.vcLen ≤ 64 ∧
  r.tr.vsLen ≤ 64 ∧
  r.tr.icLen ≤ 300 ∧
  r.tr.isLen ≤ 300 ∧
  r.pty.ptyCmdLen ≤ 256 ∧
  (r.pty.ptyOpen = true → r.phase = .shellActive) ∧
  (r.phase = .init → r.transport.state = .init ∧ r.cipher.active = false) ∧
  (r.phase = .bannerExchanged → r.transport.state = .bannerSent ∧ r.cipher.active = false) ∧
  (r.phase = .userAuth → r.transport.state = .userAuth ∧ r.cipher.active = true) ∧
  (r.phase.rank ≥ SessionPhase.authenticated.rank ∧ r.phase ≠ .rejected ∧ r.phase ≠ .closed →
    r.auth.phase = .succeeded ∧ r.transport.state = .connected ∧ r.cipher.active = true) ∧
  (r.phase = .channelOpen → r.chan.phase.toNat = 1) ∧
  (r.phase.rank ≥ SessionPhase.sftpReady.rank ∧ r.phase ≠ .rejected ∧ r.phase ≠ .closed →
    r.chan.phase.toNat ≥ 2) ∧
  (r.phase.rank < SessionPhase.authenticated.rank → r.auth.phase ≠ .succeeded) ∧
  (r.phase.rank ≥ SessionPhase.authenticated.rank ∧ r.phase ≠ .rejected ∧ r.phase ≠ .closed →
    ∃ (user service pkBlob sig64 : List UInt8),
      user.length ≤ 64 ∧ service.length ≤ 64 ∧ pkBlob.length ≤ 128 ∧ sig64.length = 64 ∧
      Ed25519.edVerifySpec r.cfg.expectedUserPk.toList
        (userAuthSignDataSpec r.tr.sessionId.toList user service pkBlob) sig64 = true)

/-- `ServerRoot.Inv` factors cleanly into the abstract `SshServerModel.Inv` and concrete
`ServerRoot.BufWf`. -/
public theorem ServerRoot.Inv_iff_model (r : ServerRoot) :
    ServerRoot.Inv r ↔ r.model.Inv ∧ r.BufWf := by
  constructor
  · intro h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
    refine ⟨⟨h1, h2, h3, h10, h11, h12, h13, h17, fun hp => ?_, h15, h16⟩,
      ⟨h4, h5, h6, h7, h8, h9⟩⟩
    obtain ⟨ha, hb, hc⟩ := h14 hp
    exact ⟨ha, hb, hc, h18 hp⟩
  · rintro ⟨⟨h1, h2, h3, h10, h11, h12, h13, h17, h14, h15, h16⟩, ⟨h4, h5, h6, h7, h8, h9⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      fun hp => ⟨(h14 hp).1, (h14 hp).2.1, (h14 hp).2.2.1⟩,
      h15, h16, h17, fun hp => (h14 hp).2.2.2⟩

/- Zeroize a 32-byte `Secret UInt8` buffer. -/
public mp def zeroizeSec32 (buf : &mut Arr (Secret UInt8) 32) : Unit := do
  for i in 0...<32 do
    buf[i] := 0

/- Zeroize 32 bytes at `off` in a `sessionWireMax` `Secret UInt8` buffer. -/
set_option mp.autoProve false in
mp def zeroizeSecretWire32At (buf : &mut Arr (Secret UInt8) sessionWireMax) (off : usize)
  requires off + 32 ≤ sessionWireMax : Unit := do
  for j in 0...<32 invariant _ _ => True do
    buf[off + j] := 0

mp prove zeroizeSecretWire32At by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [zeroizeSecretWire32At.Pre, sizeMax_eq]
  all_goals first | trivial | omega

/- Zeroize a `Secret UInt8` wire buffer on close or error. -/
set_option mp.autoProve false in
public mp def zeroizeSecretWire (buf : &mut Arr (Secret UInt8) sessionWireMax)
  ensures True : Unit := do
  for c in 0...<64 invariant _ _ => True do
    let base := c * 32
    zeroizeSecretWire32At (&mut buf) base

mp prove zeroizeSecretWire by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [zeroizeSecretWire.Pre, zeroizeSecretWire.Post, zeroizeSecretWire32At.Pre, sizeMax_eq]
  all_goals first | trivial | omega

/- Send a packet through `Session.sendStreamPacket` using `CipherKeys` and `ptSec`. -/
public mp def serverSendPkt (outFd : UInt64) (payload : &[UInt8]) (io : &mut IoStream)
  (cs : &mut CipherState) (ck : &CipherKeys)
  (ptSec : &mut Arr (Secret UInt8) sessionWireMax) requires
  1 ≤ payload.len ∧ payload.len ≤ sessionPayloadMax ensures
  cs'.active = cs.active ∧ cs'.epoch = cs.epoch ∧
  (cs.active = true → cs.sendSeq.toNat ≤ cs'.sendSeq.toNat) ∧
  Trace.Always (Trace.Calls (.syscall 1)) events : Result Unit Unit := do
  return sendStreamPacket outFd payload (&mut io) (&mut cs) (&ck) (&mut ptSec)

/- Receive a packet through `Session.recvStreamPacket` using `CipherKeys` and `ptSec`. -/
public mp def serverRecvPkt (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax) ensures
  cs'.active = cs.active ∧ cs'.epoch = cs.epoch ∧
  (cs.active = true → cs.recvSeq.toNat ≤ cs'.recvSeq.toNat) ∧
  (∀ n, result = ok n → n ≤ sessionPayloadMax) ∧
  Trace.Always (Trace.Calls (.syscall 0)) events : Result Unit usize := do
  return recvStreamPacket (&mut io) (&mut cs) (&ck) (&mut ptSec)

/- Copy banner bytes up to CR/LF/NUL (max 64 bytes) into `dst`. -/
public mp def extractBannerId (src : &Arr UInt8 sessionBannerMax) (dst : &mut Arr UInt8 64)
  ensures result ≤ 64 : usize := do
  let mut len : usize := 0
  let mut done := false
  for i in 0...<64
      invariant _ _ => len' ≤ 64 do
    if !done then
      let b := src[i]
      if b == 13 then
        done := true
      else if b == 10 then
        done := true
      else if b == 0 then
        done := true
      else
        if len < 64 then
          dst[len] := b
          len := len + 1
  return len

/- Copy `src` (`src.len ≤ 300`) into `dst`. -/
public mp def copyU8Arr300 (src : &[UInt8]) (dst : &mut Arr UInt8 300) requires
  src.len ≤ 300 ensures result ≤ 300 : usize := do
  let mut i : usize := 0
  for idx in 0...<300
      invariant _ _ => i' ≤ src.len do
    if idx < src.len then
      dst[idx] := src[idx]
      i := idx + 1
  return i

/- Check whether `hay` contains `needle` as a contiguous subslice. -/
public mp def sliceContains (hay needle : &[UInt8]) requires
  hay.len ≤ 2048 ∧ needle.len ≤ 64 ensures True : Bool := do
  if needle.len == 0 then
    return true
  if hay.len < needle.len then
    return false
  let mut found := false
  let limit := hay.len - needle.len + 1
  for i in 0...<2048 invariant _ _ => True do
    if !found && i < limit then
      if sliceEq (&hay[i...<i + needle.len]) needle then
        found := true
  return found

/- Check whether a `KEXINIT` payload advertises `tok` in its `kex_algorithms` namelist. -/
public mp def kexInitHasToken (pkt tok : &[UInt8]) requires
  tok.len ≤ 64 ∧ pkt.len ≤ sessionPayloadMax ensures True : Bool := do
  if pkt.len < sessionKexInitMin then
    return false
  let mut r := pkt.reader
  match Codec.readU8 (&mut r) with
  | err _ => return false
  | ok _ =>
    for _ in 0...<16 invariant _ _ => True do
      match Codec.readU8 (&mut r) with
      | ok _ => let _ := 0
      | err _ => return false
    match Codec.readBE4 (&mut r) with
    | err _ => return false
    | ok klen =>
      let rem := r.restSlice
      if klen > 1024 || klen.toUsize > rem.len then
        return false
      return sliceContains (&rem[0...<klen.toUsize]) tok

/- Read `len` random bytes into `randBuf[0...<len]` via `getRandom`. -/
public mp def readRandomBytes (randBuf : &mut Arr UInt8 96) (len : usize) requires len ≤ 96
  ensures Trace.Always PreAuthFsSafe events : Bool := do
  return getRandom (&mut randBuf[0...<len]) 0 == len.toInt64

/- Read 16 random bytes via `readRandomBytes` and unpack four 32-bit cookie words. -/
public mp def getRandomCookie (randBuf : &mut Arr UInt8 96) (c0 c1 c2 c3 : &mut UInt64)
  requires c0 < 4294967296 ∧ c1 < 4294967296 ∧ c2 < 4294967296 ∧ c3 < 4294967296
  ensures c0' < 4294967296 ∧ c1' < 4294967296 ∧ c2' < 4294967296 ∧ c3' < 4294967296 ∧
    Trace.Always PreAuthFsSafe events :
  Result Unit Unit := do
  if !readRandomBytes (&mut randBuf) 16 then
    return err ()
  let s := &randBuf[0...<16]
  let mut rr := s.reader
  let v0 := try? Codec.readBE4 (&mut rr)
  let v1 := try? Codec.readBE4 (&mut rr)
  let v2 := try? Codec.readBE4 (&mut rr)
  let v3 := try? Codec.readBE4 (&mut rr)
  if v0 ≥ 4294967296 then return err ()
  if v1 ≥ 4294967296 then return err ()
  if v2 ≥ 4294967296 then return err ()
  if v3 ≥ 4294967296 then return err ()
  c0 := v0
  c1 := v1
  c2 := v2
  c3 := v3
  return ok ()

/- Stage 1: exchange SSH-2.0 banners, record `V_S` and `V_C`, and step transport. -/
public mp def serverStageBanner (r : &mut ServerRoot)
  requires r.transport.state = .init ∧ r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧
    r.tr.icLen ≤ 300 ∧ r.tr.isLen ≤ 300 ensures
  r'.tr.vcLen ≤ 64 ∧ r'.tr.vsLen ≤ 64 ∧ r'.tr.icLen = r.tr.icLen ∧ r'.tr.isLen = r.tr.isLen ∧
  r'.phase = r.phase ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧ r'.cfg = r.cfg ∧
  r'.pty.ptyCmdLen = r.pty.ptyCmdLen ∧ r'.pty.ptyOpen = r.pty.ptyOpen ∧
  r'.cipher.active = r.cipher.active ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .bannerSent) : Result Unit Unit := do
  try? sessionSendBanner r.outFd true (&mut r.scratch.bufB)
  r.tr.vsLen := extractBannerId (&r.scratch.bufB) (&mut r.tr.vsBuf)
  try? sessionReadBanner (&mut r.io) (&mut r.scratch.bufA)
  r.tr.vcLen := extractBannerId (&r.scratch.bufA) (&mut r.tr.vcBuf)
  let _ := try? stepSession (&mut r.transport) true 0
  match r.transport.state with
  | .bannerSent => return ok ()
  | _ => return err ()

/- Send server `KEXINIT` with random cookie, receive client `KEXINIT`, record `I_S`/`I_C`,
and negotiate algorithms (including OpenSSH `strict-kex` and `first_kex_packet_follows`). -/
public mp def serverExchangeKexInit (r : &mut ServerRoot) requires
  r.transport.state = .bannerSent ∧ r.cipher.active = false ∧
  r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧ r.tr.icLen ≤ 300 ∧ r.tr.isLen ≤ 300 ensures
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen ≤ 300 ∧ r'.tr.isLen ≤ 300 ∧
  r'.phase = r.phase ∧ r'.cipher.active = r.cipher.active ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧
  r'.sec.hostSk = r.sec.hostSk ∧ r'.cfg = r.cfg ∧
  r'.pty.ptyCmdLen = r.pty.ptyCmdLen ∧ r'.pty.ptyOpen = r.pty.ptyOpen ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .kexInit) : Result Unit Unit := do
  let mut c0 : UInt64 := 0
  let mut c1 : UInt64 := 0
  let mut c2 : UInt64 := 0
  let mut c3 : UInt64 := 0
  try? getRandomCookie (&mut r.kex.randBuf) (&mut c0) (&mut c1) (&mut c2) (&mut c3)
  let sLen := buildKexInitPayloadParty true c0 c1 c2 c3 (&mut r.scratch.bufA)
  if sLen < sessionKexInitMin then return err ()
  if sLen > sessionBannerMax then return err ()
  r.tr.isLen := copyU8Arr300 (&r.scratch.bufA[0...<sLen]) (&mut r.tr.isBuf)
  try? serverSendPkt r.outFd (&r.scratch.bufA[0...<sLen]) (&mut r.io) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  let cLen := try? serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  if cLen < sessionKexInitMin then return err ()
  if cLen > 300 then return err ()
  r.tr.icLen := copyU8Arr300 (&r.io.pkt[0...<cLen]) (&mut r.tr.icBuf)
  let nk := try? sessionNegotiateKex (&r.io.pkt[0...<cLen]) (&r.scratch.bufA[0...<sLen])
  r.tr.kexGuessOk := nk.guessOk
  r.tr.strictKex := kexInitHasToken (&r.io.pkt[0...<cLen]) (&"kex-strict-c-v00@openssh.com")
  let _ := try? stepSession (&mut r.transport) false KexAuth.msgKexInit
  match r.transport.state with
  | .kexInit => return ok ()
  | _ => return err ()

/- Copy first 64 bytes of `randBuf` into `rand64`. -/
public mp def copyRand64 (randBuf : &Arr UInt8 96) (rand64 : &mut Arr UInt8 64) : Unit := do
  for i in 0...<64 do
    rand64[i] := randBuf[i]

/- Receive `KEXDH_INIT` (skipping one misguessed packet first if `!r.tr.kexGuessOk`). -/
public mp def serverRecvKexDhInit (r : &mut ServerRoot) requires
  r.cipher.active = false ensures
  r'.tr = r.tr ∧ r'.phase = r.phase ∧ r'.cipher.active = false ∧
  r'.auth = r.auth ∧ r'.chan = r.chan ∧ r'.cfg = r.cfg ∧
  r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty ∧
  (∀ n, result = ok n → n ≤ sessionPayloadMax) ∧
  Trace.Always PreAuthFsSafe events : Result Unit usize := do
  if !r.tr.kexGuessOk then
    let _ := try? serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
    return serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  else
    return serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)

/- Run `mlkem768x25519-sha256` KEX exchange and derive directional AEAD + length-encryption keys. -/
public mp def serverKexExchange (r : &mut ServerRoot) requires
  r.transport.state = .kexInit ∧ r.cipher.active = false ∧
  r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧ r.tr.icLen ≤ 300 ∧ r.tr.isLen ≤ 300 ensures
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen = r.tr.icLen ∧
  r'.tr.isLen = r.tr.isLen ∧ r'.phase = r.phase ∧ r'.cipher.active = false ∧
  r'.auth = r.auth ∧ r'.chan = r.chan ∧ r'.cfg = r.cfg ∧
  r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty.ptyCmdLen = r.pty.ptyCmdLen ∧ r'.pty.ptyOpen = r.pty.ptyOpen ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .kexExchange) : Result Unit Unit := do
  let klen := try? serverRecvKexDhInit (&mut r)
  if klen < 1 then return err ()
  if klen > sessionPayloadMax then return err ()
  if r.io.pkt[0] != msgKexDhInit then return err ()
  let _ := try? stepSession (&mut r.transport) false msgKexDhInit
  if !readRandomBytes (&mut r.kex.randBuf) 64 then
    return err ()
  let mut rand64 : Arr UInt8 64 := .replicate _ 0
  copyRand64 (&r.kex.randBuf) (&mut rand64)
  let mut trBuf : Arr (Secret UInt8) 3360 := r.kex.trPub
  let mut encSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut decSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut encLenSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut decLenSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let rlen := try? serverKexRespond (&r.tr.vcBuf[0...<r.tr.vcLen]) (&r.tr.vsBuf[0...<r.tr.vsLen])
    (&r.tr.icBuf[0...<r.tr.icLen]) (&r.tr.isBuf[0...<r.tr.isLen]) (&r.sec.hostSk) (&r.cfg.hostPk)
    (&r.io.pkt[0...<klen]) (&rand64) (&mut r.kex.ekBuf) (&mut r.kex.ctBuf) (&mut r.kex.qcBuf)
    (&mut r.kex.qsBuf) (&mut trBuf) (&mut r.kex.kexOutBuf)
    (&mut encSec) (&mut decSec) (&mut encLenSec) (&mut decLenSec) (&mut r.tr.sessionId)
  if rlen < 1 || rlen > sessionPayloadMax then
    zeroizeSec32 (&mut encSec)
    zeroizeSec32 (&mut decSec)
    zeroizeSec32 (&mut encLenSec)
    zeroizeSec32 (&mut decLenSec)
    return err ()
  match serverSendPkt r.outFd (&r.kex.kexOutBuf[0...<rlen]) (&mut r.io) (&mut r.cipher)
      (&r.sec.cipherKeys) (&mut r.sec.ptSec) with
  | err _ =>
    zeroizeSec32 (&mut encSec)
    zeroizeSec32 (&mut decSec)
    zeroizeSec32 (&mut encLenSec)
    zeroizeSec32 (&mut decLenSec)
    return err ()
  | ok _ =>
    CipherKeys.install (&mut r.sec.cipherKeys) (&encSec) (&decSec) (&encLenSec) (&decLenSec)
    zeroizeSec32 (&mut encSec)
    zeroizeSec32 (&mut decSec)
    zeroizeSec32 (&mut encLenSec)
    zeroizeSec32 (&mut decLenSec)
    match r.transport.state with
    | .kexExchange => return ok ()
    | _ => return err ()

/- Exchange `SSH_MSG_NEWKEYS` and install AEAD keys. -/
public mp def serverExchangeNewKeys (r : &mut ServerRoot) requires
  r.transport.state = .kexExchange ∧ r.cipher.active = false ∧
  r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧ r.tr.icLen ≤ 300 ∧ r.tr.isLen ≤ 300 ensures
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen = r.tr.icLen ∧
  r'.tr.isLen = r.tr.isLen ∧ r'.phase = r.phase ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧
  r'.cfg = r.cfg ∧ r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty.ptyCmdLen = r.pty.ptyCmdLen ∧ r'.pty.ptyOpen = r.pty.ptyOpen ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .newKeys ∧ r'.cipher.active = true) :
  Result Unit Unit := do
  let nlen := try? serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  if nlen < 1 then return err ()
  if nlen > sessionPayloadMax then return err ()
  if r.io.pkt[0] != msgNewKeys then return err ()
  r.scratch.bufB[0] := msgNewKeys
  try? serverSendPkt r.outFd (&r.scratch.bufB[0...<1]) (&mut r.io) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  let _ := try? stepSession (&mut r.transport) false msgNewKeys
  try? CipherState.install (&mut r.cipher)
  match r.transport.state with
  | .newKeys => return ok ()
  | _ => return err ()

/- Encode `SSH_MSG_SERVICE_ACCEPT` for `"ssh-userauth"` into `bufB`. -/
public mp def encodeServiceAcceptBuf (bufB : &mut Arr UInt8 sessionBannerMax) ensures
  result ≤ sessionBannerMax : usize := do
  let mut aw := bufB.writer
  Codec.writeU8 (&mut aw) 6
  Codec.writeLengthPrefixed (&mut aw) (&"ssh-userauth")
  return aw.pos

/- Check that `pkt[1...<slen]` is the length-prefixed string `"ssh-userauth"`. -/
public mp def isServiceReqUserauth (pkt : &[UInt8]) (slen : usize)
  (bufA : &mut Arr UInt8 256) requires 1 ≤ slen ∧ slen ≤ pkt.len ensures True : Bool := do
  let srSlice := &pkt[1...<slen]
  let mut sr := srSlice.reader
  match Codec.readLengthPrefixed (&mut sr) 64 (&mut bufA[0...<64]) with
  | err _ => return false
  | ok svcLen =>
    if svcLen != 12 then return false
    let svcSlice := &bufA[0...<12]
    let mut svcr := svcSlice.reader
    return Codec.readerEq (&mut svcr) (&"ssh-userauth")

/- Exchange `SSH_MSG_SERVICE_REQUEST` / `SSH_MSG_SERVICE_ACCEPT` (`"ssh-userauth"`) under AEAD. -/
public mp def serverExchangeServiceReq (r : &mut ServerRoot) requires
  r.transport.state = .newKeys ∧ r.cipher.active = true ∧
  r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧ r.tr.icLen ≤ 300 ∧ r.tr.isLen ≤ 300 ensures
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen = r.tr.icLen ∧
  r'.tr.isLen = r.tr.isLen ∧ r'.phase = r.phase ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧
  r'.cfg = r.cfg ∧ r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty.ptyCmdLen = r.pty.ptyCmdLen ∧ r'.pty.ptyOpen = r.pty.ptyOpen ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .userAuth ∧ r'.cipher.active = true) :
  Result Unit Unit := do
  let slen := try? serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  if slen < 1 then return err ()
  if slen > sessionPayloadMax then return err ()
  if r.io.pkt[0] != msgServiceRequest then return err ()
  if !isServiceReqUserauth (&r.io.pkt) slen (&mut r.scratch.bufA) then return err ()
  let _ := try? stepSession (&mut r.transport) false msgServiceRequest
  let alen := encodeServiceAcceptBuf (&mut r.scratch.bufB)
  if alen < 1 || alen > sessionBannerMax then return err ()
  try? serverSendPkt r.outFd (&r.scratch.bufB[0...<alen]) (&mut r.io) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  match r.transport.state with
  | .userAuth => return ok ()
  | _ => return err ()

/- Stage 2: exchange `KEXINIT`, run `mlkem768x25519-sha256` KEX, install AEAD keys on `NEWKEYS`,
and exchange `SSH_MSG_SERVICE_REQUEST` / `SSH_MSG_SERVICE_ACCEPT` (`"ssh-userauth"`) under AEAD. -/
public mp def serverStageKex (r : &mut ServerRoot) requires
  r.transport.state = .bannerSent ∧ r.cipher.active = false ∧
  r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧ r.tr.icLen ≤ 300 ∧ r.tr.isLen ≤ 300 ensures
  r'.tr.vcLen ≤ 64 ∧ r'.tr.vsLen ≤ 64 ∧ r'.tr.icLen ≤ 300 ∧ r'.tr.isLen ≤ 300 ∧
  r'.phase = r.phase ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧ r'.cfg = r.cfg ∧
  r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty.ptyCmdLen = r.pty.ptyCmdLen ∧ r'.pty.ptyOpen = r.pty.ptyOpen ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .userAuth ∧ r'.cipher.active = true) :
  Result Unit Unit := do
  try? serverExchangeKexInit (&mut r)
  try? serverKexExchange (&mut r)
  try? serverExchangeNewKeys (&mut r)
  return serverExchangeServiceReq (&mut r)

/- Encode `SSH_MSG_USERAUTH_FAILURE` into `bufB`. -/
public mp def encodeAuthFailureBuf (bufB : &mut Arr UInt8 sessionBannerMax) ensures
  result ≤ sessionBannerMax : usize := do
  let mut fw := bufB.writer
  encodeUserAuthFailure (&"publickey") false (&mut fw)
  return fw.pos

/- Send `SSH_MSG_USERAUTH_FAILURE` on rejected authentication. -/
public mp def serverSendAuthFailure (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (bufB : &mut Arr UInt8 sessionBannerMax) ensures
  cs'.active = cs.active ∧ Trace.Always (Trace.Calls (.syscall 1)) events : Result Unit Unit := do
  let flen := encodeAuthFailureBuf (&mut bufB)
  if flen < 1 then
    return ok ()
  if flen > sessionBannerMax then
    return ok ()
  try? serverSendPkt outFd (&bufB[0...<flen]) (&mut io) (&mut cs) (&ck) (&mut ptSec)
  return ok ()

/- Send `SSH_MSG_USERAUTH_SUCCESS` and advance `tr`. -/
public mp def serverSendAuthSuccess (outFd : UInt64) (io : &mut IoStream) (tr : &mut TransportSession)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (bufB : &mut Arr UInt8 sessionBannerMax) requires tr.state = .userAuth ensures
  cs'.active = cs.active ∧ Trace.Always (Trace.Calls (.syscall 1)) events ∧
  (result = ok () → tr'.state = .connected) : Result Unit Unit := do
  bufB[0] := msgUserauthSuccess
  try? serverSendPkt outFd (&bufB[0...<1]) (&mut io) (&mut cs) (&ck) (&mut ptSec)
  let _ := try? stepSession (&mut tr) false msgUserauthSuccess
  match tr.state with
  | .connected => return ok ()
  | _ => return err ()

/- Stage 3: verify Ed25519 public-key `SSH_MSG_USERAUTH_REQUEST` (with session-bound signature)
against `expectedUserPk` and send `SSH_MSG_USERAUTH_SUCCESS` or `SSH_MSG_USERAUTH_FAILURE`. -/
public mp def serverStageAuth (outFd : UInt64) (io : &mut IoStream) (tr : &mut TransportSession)
  (auth : &mut UserAuthState) (cs : &mut CipherState) (ck : &CipherKeys)
  (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (sessionId expectedUserPk : &Arr UInt8 32)
  (signDataBuf : &mut Arr UInt8 512) (bufB : &mut Arr UInt8 sessionBannerMax) requires
  tr.state = .userAuth ∧ Spec.UserAuthWf auth ∧ 0 < auth.maxAttempts ensures
  Spec.UserAuthWf auth' ∧ auth'.maxAttempts = auth.maxAttempts ∧ cs'.active = cs.active ∧
    Trace.Always PreAuthFsSafe events ∧
    (result = ok () → auth'.phase = .succeeded ∧ tr'.state = .connected ∧
      (auth.phase ≠ .succeeded →
        ∃ (user service pkBlob sig64 : List UInt8),
          user.length ≤ 64 ∧ service.length ≤ 64 ∧ pkBlob.length ≤ 128 ∧ sig64.length = 64 ∧
          Ed25519.edVerifySpec expectedUserPk.toList
            (userAuthSignDataSpec sessionId.toList user service pkBlob) sig64 = true)) :
  Result Unit Unit := do
  let n := try? serverRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  let authed := verifyPubkeyAuthCrypto (&sessionId) (&io.pkt[0...<n]) (&expectedUserPk)
    (&mut signDataBuf) (&mut auth)
  if !authed then
    try? serverSendAuthFailure outFd (&mut io) (&mut cs) (&ck) (&mut ptSec) (&mut bufB)
    return err ()
  return serverSendAuthSuccess outFd (&mut io) (&mut tr) (&mut cs) (&ck) (&mut ptSec) (&mut bufB)

/- Encode `SSH_MSG_CHANNEL_OPEN_CONFIRMATION` into `conf`. -/
public mp def encodeChannelOpenConfirm (conf : &mut Arr UInt8 sessionChannelOpenConfLen) ensures
  True : Unit := do
  let mut cw := conf.writer
  Codec.writeU8 (&mut cw) sshMsgChannelOpenConfirm
  Codec.writeBE4 (&mut cw) 0
  Codec.writeBE4 (&mut cw) 0
  Codec.writeBE4 (&mut cw) sessionChannelInitWin.toUInt64
  Codec.writeBE4 (&mut cw) sessionChannelMaxPkt.toUInt64

/- Stage 4a: receive `SSH_MSG_CHANNEL_OPEN` and send `SSH_MSG_CHANNEL_OPEN_CONFIRMATION`. -/
public mp def serverOpenChannel (outFd : UInt64) (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 1) :
  Result Unit Unit := do
  let n := try? serverRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec)
  if n < 1 || n > sessionPayloadMax || io.pkt[0] != sshMsgChannelOpen then
    return err ()
  let mut okFlag := false
  let mut c := Sftp.Channel.openInit 0 sessionChannelInitWin sessionChannelMaxPkt (&mut okFlag)
  if !okFlag then
    return err ()
  Sftp.Channel.confirmOpen (&mut c) 0 sessionChannelInitWin sessionChannelMaxPkt (&mut okFlag)
  if !okFlag then
    return err ()
  ch := c
  let mut conf : Arr UInt8 sessionChannelOpenConfLen := .replicate _ 0
  encodeChannelOpenConfirm (&mut conf)
  return serverSendPkt outFd (&conf[0...<sessionChannelOpenConfLen]) (&mut io)
    (&mut cs) (&ck) (&mut ptSec)

/- Encode `SSH_MSG_CHANNEL_SUCCESS` into `succ`. -/
public mp def encodeChannelSuccessBuf (succ : &mut Arr UInt8 sessionChannelCtrlLen) ensures
  True : Unit := do
  encodeChannelCtrl sshMsgChannelSuccess (&mut succ)

/- Transition `ch` to SFTP-ready and send `SSH_MSG_CHANNEL_SUCCESS`. -/
public mp def serverSendChannelSuccess (outFd : UInt64) (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  let mut okFlag := false
  Sftp.Channel.acceptSftp (&mut ch) (&mut okFlag)
  if !okFlag then
    return err ()
  let mut succ : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelSuccessBuf (&mut succ)
  return serverSendPkt outFd (&succ[0...<sessionChannelCtrlLen]) (&mut io)
    (&mut cs) (&ck) (&mut ptSec)

/- Parse `SSH_MSG_CHANNEL_REQUEST` for `"sftp"` subsystem. -/
public mp def parseSftpSubsysReq (pkt : &[UInt8])
  (bufA bufB : &mut Arr UInt8 sessionBannerMax) ensures True : Result Unit Unit := do
  let mut reqR := pkt.reader
  let d :=
    try? decodeChannelRequestExec (&mut reqR) (&mut bufA[0...<sessionBannerMax])
      (&mut bufB[0...<sessionBannerMax])
  if d.kind != reqKindSubsystem || d.str1Len != 4 then
    return err ()
  let sSlice := &bufA[0...<4]
  let mut sr := sSlice.reader
  if !Codec.readerEq (&mut sr) (&"sftp") then
    return err ()
  return ok ()

/- Stage 4b: receive `SSH_MSG_CHANNEL_REQUEST` for `"sftp"` and send `SSH_MSG_CHANNEL_SUCCESS`. -/
public mp def serverAcceptSftp (outFd : UInt64) (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (bufA bufB : &mut Arr UInt8 sessionBannerMax) requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  let n := try? serverRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec)
  if n < 1 then return err ()
  if n > sessionPayloadMax then return err ()
  try? parseSftpSubsysReq (&io.pkt[0...<n]) (&mut bufA) (&mut bufB)
  return serverSendChannelSuccess outFd (&mut io) (&mut ch) (&mut cs) (&ck) (&mut ptSec)

/- Parse `SftpHdr` from an `SSH_MSG_CHANNEL_DATA` packet payload. -/
public mp def parseSftpHdrFromPkt (pkt : &[UInt8]) (bufC : &mut Arr UInt8 sessionBannerMax)
  (minLen : usize) requires sftpHdrLen ≤ minLen ∧ minLen ≤ sessionBannerMax ensures True :
  Result Unit SftpHdr := do
  let sl := try? parseChannelDataPayload pkt (&mut bufC)
  if sl < minLen || sl > sessionBannerMax then
    return err ()
  let hrSlice := &bufC[0...<sl]
  let mut hr := hrSlice.reader
  return parseSftpHdr (&mut hr)

/- Receive an SFTP packet inside `SSH_MSG_CHANNEL_DATA` and parse its `SftpHdr`. -/
public mp def serverRecvSftpHdr (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (bufC : &mut Arr UInt8 sessionBannerMax)
  (minLen : usize) requires sftpHdrLen ≤ minLen ∧ minLen ≤ sessionBannerMax ensures
  cs'.active = cs.active : Result Unit SftpHdr := do
  let n := try? serverRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  return parseSftpHdrFromPkt (&io.pkt[0...<n]) (&mut bufC) minLen

/- Wrap an SFTP reply of length `sLen` from `bufA` in `SSH_MSG_CHANNEL_DATA` and send it. -/
public mp def serverSendSftpPkt (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (bufA bufB : &mut Arr UInt8 sessionBannerMax) (sLen : usize) requires
  sLen ≤ sessionSftpDataMax ensures cs'.active = cs.active : Result Unit Unit := do
  let dl := buildChannelDataPayload (&bufA[0...<sLen]) (&mut bufB)
  if dl == 0 || dl > sessionBannerMax then
    return err ()
  return serverSendPkt outFd (&bufB[0...<dl]) (&mut io) (&mut cs) (&ck) (&mut ptSec)

/- Encode SFTP v3 `VERSION` reply into `bufA`. -/
public mp def encodeSftpVersionBuf (bufA : &mut Arr UInt8 sessionBannerMax) ensures True :
  Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  return putSftpHdr (&mut sw) fxpVersion sftpVersion.toUInt32 0

/- Stage 5a: process SFTP v3 `INIT` and reply with `VERSION`. -/
public mp def serverSftpInit (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) ensures cs'.active = cs.active :
  Result Unit Unit := do
  let h := try? serverRecvSftpHdr (&mut io) (&mut cs) (&ck) (&mut ptSec) (&mut bufC) sftpHdrLen
  if h.pktType != fxpInit then
    return err ()
  try? encodeSftpVersionBuf (&mut bufA)
  return serverSendSftpPkt outFd (&mut io) (&mut cs) (&ck) (&mut ptSec) (&mut bufA) (&mut bufB)
    sftpHdrLen

/- Encode SFTP v3 `HANDLE` reply into `bufA`. -/
public mp def encodeSftpHandleBuf (reqId slot : UInt32) (bufA : &mut Arr UInt8 sessionBannerMax)
  ensures True : Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  try? putSftpHdr (&mut sw) fxpHandle reqId 8
  Codec.stickyBE4 (&mut sw) 4
  Codec.stickyBE4 (&mut sw) slot.toUInt64
  return ok ()

/- Stage 5b (stdio mode): process SFTP v3 `OPEN`, allocate handle, and reply with `HANDLE`. -/
public mp def serverSftpOpen (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax) (handles : &mut HandleTable)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) (handleSlot : &mut UInt32) ensures
  cs'.active = cs.active : Result Unit Unit := do
  let h := try? serverRecvSftpHdr (&mut io) (&mut cs) (&ck) (&mut ptSec) (&mut bufC) sftpHdrLen
  if h.pktType != fxpOpen then
    return err ()
  let mut okAlloc := false
  let slot := HandleTable.alloc (&mut handles) false (&mut okAlloc)
  if !okAlloc then
    return err ()
  handleSlot := slot
  try? encodeSftpHandleBuf h.reqId slot (&mut bufA)
  return serverSendSftpPkt outFd (&mut io) (&mut cs) (&ck) (&mut ptSec) (&mut bufA) (&mut bufB)
    sftpHandleFrameLen

/- Receive `SSH_MSG_CHANNEL_CLOSE` and send `SSH_MSG_CHANNEL_CLOSE` reply. -/
public mp def serverCloseChannel (outFd : UInt64) (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 3) :
  Result Unit Unit := do
  let n := try? serverRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec)
  if n < 1 || n > sessionPayloadMax || io.pkt[0] != sshMsgChannelClose then
    return err ()
  Sftp.Channel.closeChan (&mut ch)
  let mut cl : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelClose (&mut cl)
  return serverSendPkt outFd (&cl[0...<sessionChannelCtrlLen]) (&mut io)
    (&mut cs) (&ck) (&mut ptSec)

/- Encode SFTP v3 `STATUS` OK reply into `bufA`. -/
public mp def encodeSftpStatusBuf (reqId : UInt32) (bufA : &mut Arr UInt8 sessionBannerMax)
  ensures True : Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  try? putSftpHdr (&mut sw) fxpStatus reqId 4
  Codec.stickyBE4 (&mut sw) sftpStatusCodeOk
  return ok ()

/- Stage 5c (stdio mode): process SFTP v3 `CLOSE`, release handle, reply `STATUS`, and close
channel. -/
public mp def serverSftpClose (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax) (handles : &mut HandleTable)
  (ch : &mut Sftp.Channel) (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) (slot : UInt32)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 3) :
  Result Unit Unit := do
  let h := try? serverRecvSftpHdr (&mut io) (&mut cs) (&ck) (&mut ptSec) (&mut bufC)
    sftpHandleFrameLen
  if h.pktType != fxpClose then
    return err ()
  let mut okClose := false
  HandleTable.close (&mut handles) slot (&mut okClose)
  if !okClose then
    return err ()
  try? encodeSftpStatusBuf h.reqId (&mut bufA)
  try? serverSendSftpPkt outFd (&mut io) (&mut cs) (&ck) (&mut ptSec) (&mut bufA) (&mut bufB)
    sftpStatusLen
  return serverCloseChannel outFd (&mut io) (&mut ch) (&mut cs) (&ck) (&mut ptSec)

/-! ## Jailed filesystem SFTP v3 dispatcher -/

/-- SFTP v3 status codes (`SSH_FX_*`). -/
public abbrev sftpFxEof : UInt64 := 1
public abbrev sftpFxNoSuchFile : UInt64 := 2
public abbrev sftpFxPermDenied : UInt64 := 3
public abbrev sftpFxFailure : UInt64 := 4
public abbrev sftpFxOpUnsupported : UInt64 := 8

/-- SFTP v3 `FXP_OPEN` pflags (`SSH_FXF_*`). -/
public abbrev sftpFxfRead : UInt64 := 1
public abbrev sftpFxfWrite : UInt64 := 2
public abbrev sftpFxfCreat : UInt64 := 8
public abbrev sftpFxfTrunc : UInt64 := 16

/- Build `SSH_MSG_CHANNEL_DATA` wrapping `sftpPayload` in `kexOutBuf`. -/
public mp def serverBuildLargeChannelDataPayload (sftpPayload : &[UInt8])
  (kexOutBuf : &mut Arr UInt8 1920) requires sftpPayload.len ≤ 1024 ensures
  result ≤ 1920 : usize := do
  return buildChannelDataSlice sftpPayload (&mut kexOutBuf[0...<1920])

/- Wrap `sftpPayload` in `SSH_MSG_CHANNEL_DATA` and send it over `outFd`. -/
public mp def sftpSendLarge (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax) (sftpPayload : &[UInt8])
  (kexOutBuf : &mut Arr UInt8 1920) requires sftpPayload.len ≤ 1024 ensures
  cs'.active = cs.active : Result Unit Unit := do
  let dl := serverBuildLargeChannelDataPayload sftpPayload (&mut kexOutBuf)
  if dl == 0 || dl > sessionPayloadMax then
    return err ()
  return serverSendPkt outFd (&kexOutBuf[0...<dl]) (&mut io) (&mut cs) (&ck) (&mut ptSec)

private theorem u64_land_ffff_lt (x : UInt64) : (x &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by
  have h : (x &&& 0xFFFFFFFF).toNat = x.toNat &&& (2 ^ 32 - 1) := by rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem land_ffff_mod (n : Nat) : n &&& 4294967295 = n % 4294967296 &&& 4294967295 := by
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    show (4294967296 : Nat) = 2 ^ 32 from rfl, Nat.mod_mod]

/- Encode an SFTP `FXP_STATUS` reply into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpStatusBuf2 (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt32) (code : UInt64)
  ensures result ≤ 1024 ∧
    sftpOutBuf'.toList.take result =
      Sftp.encodeSftp (.status (UInt32.ofNat reqId) (UInt32.ofNat (code &&& 0xFFFFFFFF)) [] []) :
  usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) 17
  Codec.writeU8 (&mut w) fxpStatus
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeBE4 (&mut w) (code &&& 0xFFFFFFFF)
  Codec.writeBE4 (&mut w) 0
  Codec.writeBE4 (&mut w) 0
  return w.pos

mp prove encodeSftpStatusBuf2 by
  mp_vcgen
  all_goals try have := u64_land_ffff_lt code
  all_goals try simp only [encodeSftpStatusBuf2.Pre, encodeSftpStatusBuf2.Post,
    Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
    Window.pos, Window.end, Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Nat.sub_zero, Nat.zero_add, sizeMax, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  · have hpos := Window.inside ‹Window 0 1024›
    refine ⟨by omega, ?_⟩
    rcases h_writeBE4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeU8 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_2 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_3 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_5 with ⟨⟨_, _, _⟩, _⟩
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
      Sftp.fxpStatus, Parser.fmtLengthPrefixed, Parser.fmtU8] at *
    have hlt : (code &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by omega
    simp_all [UInt32.toNat_toUInt64, land_ffff_mod, List.append_assoc]

/- Send an SFTP `FXP_STATUS` reply with status `code`. -/
public mp def sftpReplyStatus (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (sftpOutBuf : &mut Arr UInt8 1024)
  (kexOutBuf : &mut Arr UInt8 1920) (reqId : UInt32) (code : UInt64) ensures
  cs'.active = cs.active : Result Unit Unit := do
  let sLen := encodeSftpStatusBuf2 (&mut sftpOutBuf) reqId code
  if sLen > 1024 then
    return err ()
  return sftpSendLarge outFd (&mut io) (&mut cs) (&ck) (&mut ptSec)
    (&sftpOutBuf[0...<sLen]) (&mut kexOutBuf)

/- Decode little-endian 64-bit integer from `b[off...<off+8]`. -/
public mp def readLE8 (b : &[UInt8]) (off : usize) requires off + 8 ≤ b.len : UInt64 := do
  b[off].toUInt64 ||| (b[off + 1].toUInt64 <<< 8) ||| (b[off + 2].toUInt64 <<< 16) |||
    (b[off + 3].toUInt64 <<< 24) ||| (b[off + 4].toUInt64 <<< 32) |||
    (b[off + 5].toUInt64 <<< 40) ||| (b[off + 6].toUInt64 <<< 48) |||
    (b[off + 7].toUInt64 <<< 56)

/- Decode little-endian 32-bit integer from `b[off...<off+4]`. -/
public mp def readLE4 (b : &[UInt8]) (off : usize) requires off + 4 ≤ b.len : UInt64 := do
  b[off].toUInt64 ||| (b[off + 1].toUInt64 <<< 8) ||| (b[off + 2].toUInt64 <<< 16) |||
    (b[off + 3].toUInt64 <<< 24)

/- Encode an SFTP `FXP_ATTRS` reply into `sftpOutBuf`. -/
public mp def encodeSftpAttrsBuf (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt32)
  (sz mode mtime : UInt64) ensures result ≤ 1024 : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) 29
  Codec.writeU8 (&mut w) fxpAttrs
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeBE4 (&mut w) 0x0D
  Codec.writeBE8 (&mut w) sz
  Codec.writeBE4 (&mut w) (mode &&& 0xFFFFFFFF)
  Codec.writeBE4 (&mut w) (mtime &&& 0xFFFFFFFF)
  Codec.writeBE4 (&mut w) (mtime &&& 0xFFFFFFFF)
  return w.pos

/- Send an SFTP `FXP_ATTRS` reply from a 16-byte `pack_stat16` buffer. -/
public mp def sftpReplyAttrs (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (sftpOutBuf : &mut Arr UInt8 1024)
  (kexOutBuf : &mut Arr UInt8 1920) (reqId : UInt32) (st16 : &Arr UInt8 16) ensures
  cs'.active = cs.active : Result Unit Unit := do
  let sz := readLE8 (&st16[0...<16]) 0
  let mode := readLE4 (&st16[0...<16]) 8
  let mtime := readLE4 (&st16[0...<16]) 12
  let sLen := encodeSftpAttrsBuf (&mut sftpOutBuf) reqId sz mode mtime
  if sLen > 1024 then
    return err ()
  return sftpSendLarge outFd (&mut io) (&mut cs) (&ck) (&mut ptSec)
    (&sftpOutBuf[0...<sLen]) (&mut kexOutBuf)

/- Encode an SFTP `FXP_HANDLE` reply into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpHandleBuf2 (sftpOutBuf : &mut Arr UInt8 1024) (reqId slot : UInt32)
  ensures result ≤ 1024 ∧
    sftpOutBuf'.toList.take result =
      Sftp.encodeSftp (.handle (UInt32.ofNat reqId) (Parser.fmtBE 4 slot)) : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) 13
  Codec.writeU8 (&mut w) fxpHandle
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeBE4 (&mut w) 4
  Codec.writeBE4 (&mut w) slot.toUInt64
  return w.pos

mp prove encodeSftpHandleBuf2 by
  mp_vcgen
  all_goals try simp only [encodeSftpHandleBuf2.Pre, encodeSftpHandleBuf2.Post,
    Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
    Window.pos, Window.end, Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Scalar.toNat_usize, Scalar.bound_usize, Nat.sub_zero, Nat.zero_add, sizeMax,
    and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  · have hpos := Window.inside ‹Window 0 1024›
    refine ⟨by omega, ?_⟩
    rcases h_writeBE4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeU8 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_2 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_3 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_4 with ⟨⟨_, _, _⟩, _⟩
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
      Sftp.fxpHandle, Parser.fmtLengthPrefixed, Parser.fmtU8] at *
    simp_all [UInt32.toNat_toUInt64, List.append_assoc]

/- Send an SFTP `FXP_HANDLE` reply for 4-byte handle `slot`. -/
public mp def sftpReplyHandle (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (sftpOutBuf : &mut Arr UInt8 1024)
  (kexOutBuf : &mut Arr UInt8 1920) (reqId slot : UInt32) ensures
  cs'.active = cs.active : Result Unit Unit := do
  let sLen := encodeSftpHandleBuf2 (&mut sftpOutBuf) reqId slot
  if sLen > 1024 then
    return err ()
  return sftpSendLarge outFd (&mut io) (&mut cs) (&ck) (&mut ptSec)
    (&sftpOutBuf[0...<sLen]) (&mut kexOutBuf)

/- Encode an SFTP `FXP_DATA` reply into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpDataBuf (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt32)
  (dataBuf : &[UInt8]) requires dataBuf.len ≤ 512 ensures result ≤ 1024 ∧
    sftpOutBuf'.toList.take result =
      Sftp.encodeSftp (.data (UInt32.ofNat reqId) dataBuf.toList) : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) (9 + dataBuf.len).toUInt64
  Codec.writeU8 (&mut w) fxpData
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeLengthPrefixed (&mut w) dataBuf
  return w.pos

mp prove encodeSftpDataBuf by
  mp_vcgen
  all_goals try have := dataBuf.bounded
  all_goals try simp only [encodeSftpDataBuf.Pre, encodeSftpDataBuf.Post,
    Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
    Codec.writeLengthPrefixed.Pre, Codec.writeLengthPrefixed.Post,
    Window.pos, Window.end, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
    Vector.length_toList, Scalar.toNat_usize, Scalar.bound_usize,
    Nat.sub_zero, Nat.zero_add, sizeMax, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  · have hpos := Window.inside ‹Window 0 1024›
    refine ⟨by omega, ?_⟩
    rcases h_writeBE4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeU8 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_2 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeLengthPrefixed with ⟨⟨_, _, _⟩, _⟩
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
      Sftp.fxpData, Parser.fmtLengthPrefixed, Parser.fmtU8] at *
    have hmod : (9 + dataBuf.toList.length) % 18446744073709551616 = 9 + dataBuf.toList.length :=
      Nat.mod_eq_of_lt (by omega)
    simp_all [UInt32.toNat_toUInt64, List.append_assoc]
    exact congrArg (Parser.fmtBE 4) (by omega)

/- Send an SFTP `FXP_DATA` reply with `n` bytes from `dataBuf`. -/
public mp def sftpReplyData (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (sftpOutBuf : &mut Arr UInt8 1024)
  (kexOutBuf : &mut Arr UInt8 1920) (reqId : UInt32) (dataBuf : &[UInt8]) requires
  dataBuf.len ≤ 512 ensures cs'.active = cs.active : Result Unit Unit := do
  let sLen := encodeSftpDataBuf (&mut sftpOutBuf) reqId dataBuf
  if sLen > 1024 then
    return err ()
  return sftpSendLarge outFd (&mut io) (&mut cs) (&ck) (&mut ptSec)
    (&sftpOutBuf[0...<sLen]) (&mut kexOutBuf)

/- Unwrap `SSH_MSG_CHANNEL_DATA` SFTP payload into `sftpBuf`, returning its length `sl`. -/
public mp def serverUnwrapSftpReq (pkt : &[UInt8]) (sftpBuf : &mut Arr UInt8 1024)
  ensures (∀ sl, result = ok sl → sftpHdrLen ≤ sl ∧ sl ≤ 1024) : Result Unit usize := do
  let sl := try? parseChannelDataSlice pkt 1024 (&mut sftpBuf[0...<1024])
  if sl < sftpHdrLen || sl > 1024 then
    return err ()
  return ok sl

/- Decode SFTP `FXP_OPEN` / `FXP_OPENDIR` / `FXP_LSTAT` path into `relBuf` and `pflags`. -/
public mp def decodeSftpPathReq (body : &[UInt8])
  (relBuf : &mut Arr UInt8 256) (pflagsOut : &mut UInt64) (withFlags : Bool)
  ensures (∀ relLen, result = ok relLen → relLen ≤ 255) : Result Unit usize := do
  let mut sr := body.reader
  let relLen := try? Codec.readLengthPrefixed (&mut sr) 255 (&mut relBuf[0...<256])
  if relLen > 255 then
    return err ()
  if withFlags then
    let pf := try? Codec.readBE4 (&mut sr)
    pflagsOut := pf
  return ok relLen

/- Decode SFTP handle slot from request body. -/
public mp def decodeSftpSlotReq (body : &[UInt8]) : Result Unit UInt64 := do
  let mut sr := body.reader
  let _ := try? Codec.readBE4 (&mut sr)
  return Codec.readBE4 (&mut sr)

/- Decode SFTP `FXP_READ` `(slot, offset, reqLen)` from request body. -/
public mp def decodeSftpReadReq (body : &[UInt8])
  (offsetOut reqLenOut : &mut UInt64) : Result Unit UInt64 := do
  let mut sr := body.reader
  let _ := try? Codec.readBE4 (&mut sr)
  let slot64 := try? Codec.readBE4 (&mut sr)
  let off := try? Codec.readBE8 (&mut sr)
  let rl := try? Codec.readBE4 (&mut sr)
  offsetOut := off
  reqLenOut := rl
  return ok slot64

/- Decode SFTP `FXP_WRITE` `(slot, offset, data)` from request body. -/
public mp def decodeSftpWriteReq (body : &[UInt8])
  (offsetOut : &mut UInt64) (dataBuf : &mut Arr UInt8 512) (dLenOut : &mut UInt64)
  ensures (∀ s, result = ok s → dLenOut' ≤ 512) : Result Unit UInt64 := do
  let mut sr := body.reader
  let _ := try? Codec.readBE4 (&mut sr)
  let slot64 := try? Codec.readBE4 (&mut sr)
  let off := try? Codec.readBE8 (&mut sr)
  offsetOut := off
  let dLen := try? Codec.readLengthPrefixed (&mut sr) 512 (&mut dataBuf[0...<512])
  if dLen > 512 then
    return err ()
  dLenOut := dLen.toUInt64
  return ok slot64

/- Encode SFTP `FXP_NAME` reply from a single `getdents64` record in `dentBuf[0...<nb]`. -/
public mp def encodeSftpReaddirName (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt32)
  (dentBuf : &Arr UInt8 512) (nb : usize) ensures result ≤ 1024 : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) 0
  Codec.writeU8 (&mut w) fxpName
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeBE4 (&mut w) 1
  let mut nameEnd : usize := dirent64HeaderLen
  if dirent64HeaderLen < nb && nb ≤ 512 then
    let mut foundNul := false
    for idx in dirent64HeaderLen...<512 invariant _ _ => nameEnd' ≤ 512 do
      if idx < nb && !foundNul && dentBuf[idx] == 0 then
        nameEnd := idx
        foundNul := true
  let nameLen := if nameEnd > dirent64HeaderLen && nameEnd ≤ 512 then nameEnd - dirent64HeaderLen else 0
  Codec.writeLengthPrefixed (&mut w) (&dentBuf[dirent64HeaderLen...<dirent64HeaderLen + nameLen])
  Codec.writeLengthPrefixed (&mut w) (&dentBuf[dirent64HeaderLen...<dirent64HeaderLen + nameLen])
  Codec.writeBE4 (&mut w) 0
  let total := w.pos
  if total ≥ 4 then
    let bodyLen := (total - 4).toUInt64
    sftpOutBuf[0] := ((bodyLen >>> 24) % 256).toUInt8
    sftpOutBuf[1] := ((bodyLen >>> 16) % 256).toUInt8
    sftpOutBuf[2] := ((bodyLen >>> 8) % 256).toUInt8
    sftpOutBuf[3] := (bodyLen % 256).toUInt8
  return total

/- Encode SFTP `FXP_NAME` reply for `FXP_REALPATH` `"."`. -/
set_option mp.autoProve false in
public mp def encodeSftpRealpathName (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt32)
  ensures result ≤ 1024 ∧
    sftpOutBuf'.toList.take result =
      Sftp.encodeSftp (.name (UInt32.ofNat reqId) [⟨[46], [46], {}⟩]) : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) 23
  Codec.writeU8 (&mut w) fxpName
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeBE4 (&mut w) 1
  Codec.writeLengthPrefixed (&mut w) (&".")
  Codec.writeLengthPrefixed (&mut w) (&".")
  Codec.writeBE4 (&mut w) 0
  return w.pos

mp prove encodeSftpRealpathName by
  mp_vcgen
  all_goals try simp only [encodeSftpRealpathName.Pre, encodeSftpRealpathName.Post,
    Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
    Codec.writeLengthPrefixed.Pre, Codec.writeLengthPrefixed.Post,
    Window.pos, Window.end, Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Nat.sub_zero, Nat.zero_add, sizeMax, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  · have hpos := Window.inside ‹Window 0 1024›
    refine ⟨by omega, ?_⟩
    rcases h_writeBE4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeU8 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_2 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_3 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeLengthPrefixed with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeLengthPrefixed_2 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_4 with ⟨⟨_, _, _⟩, _⟩
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeEntries,
      Sftp.encodeSshBytes, Sftp.encodeAttrs, Sftp.FileAttrs.flags, Sftp.flagsOf, Sftp.encOpt,
      Sftp.fxpName, Parser.fmtLengthPrefixed] at *
    simp_all [UInt32.toNat_toUInt64, List.append_assoc]

/- Open a jailed SFTP path using `tryOpenBeneath` when `hasRoot`, or `tryOpen` otherwise. -/
public mp def serverOpenJailedPath (hasRoot : Bool) (rootFd : UInt64) (rootLen : UInt64)
  (joined : &Arr UInt8 256) (jLen : usize) (openFlags mode : UInt64)
  requires rootLen ≤ 255 ∧ jLen ≤ 256 ensures True : Result Unit UInt64 := do
  if hasRoot then
    let rLen := rootLen.toUsize
    if jLen > rLen + 1 then
      match tryOpenBeneath rootFd (&joined[rLen + 1...<jLen]) openFlags mode with
      | ok fd => return ok fd
      | err _ => return err ()
    else
      match tryOpenBeneath rootFd (&".") openFlags mode with
      | ok fd => return ok fd
      | err _ => return err ()
  else
    match tryOpen (&joined[0...<jLen]) openFlags mode with
    | ok fd => return ok fd
    | err _ => return err ()

/- Handle SFTP `FXP_OPEN` and `FXP_OPENDIR` in jailed filesystem mode. -/
set_option maxRecDepth 2048 in
public mp def serverSftpHandleOpen (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧
  sl64 ≤ 1024 ensures Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty = r.pty : Result Unit Bool := do
  let sl := sl64.toUsize
  let mut relBuf : Arr UInt8 256 := .replicate _ 0
  let mut pflags : UInt64 := 0
  let relLen := try? decodeSftpPathReq (&r.sftp.sftpBuf[sftpHdrLen...<sl]) (&mut relBuf) (&mut pflags)
    (pktType == fxpOpen)
  let mut joined : Arr UInt8 256 := .replicate _ 0
  match validateAndJoinJailedPath (&r.cfg.rootPath[0...<r.cfg.rootLen.toUsize])
      (&relBuf[0...<relLen]) (&mut joined) with
  | err _ =>
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
      (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxPermDenied
    return ok false
  | ok jLen =>
    if jLen > 256 then
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
        (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxPermDenied
      return ok false
    let isDir := pktType == fxpOpendir
    let mut openFlags : UInt64 := oRdonly ||| oDirectory
    let mut rwMode : UInt8 := 1
    if !isDir then
      let wantRead := (pflags &&& sftpFxfRead) != 0
      let wantWrite := (pflags &&& sftpFxfWrite) != 0 ||
        (pflags &&& sftpFxfCreat) != 0 || (pflags &&& sftpFxfTrunc) != 0
      let mut rwFlag : UInt64 := oRdonly
      if wantRead && wantWrite then
        rwFlag := oRdwr
        rwMode := 3
      else if wantWrite then
        rwFlag := oWronly
        rwMode := 2
      let cFlag : UInt64 := if (pflags &&& sftpFxfCreat) != 0 then oCreat else 0
      let tFlag : UInt64 := if (pflags &&& sftpFxfTrunc) != 0 then oTrunc else 0
      openFlags := rwFlag ||| cFlag ||| tFlag
    let createMode : UInt64 := if !isDir && (openFlags &&& oCreat) != 0 then 0o644 else 0
    match serverOpenJailedPath r.cfg.hasRoot r.sftp.rootFd r.cfg.rootLen (&joined) jLen
        openFlags createMode with
    | err _ =>
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
        (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxNoSuchFile
      return ok false
    | ok fd =>
      let mut okAlloc := false
      let slot := HandleTable.allocMode (&mut r.sftp.handles) isDir rwMode (&mut okAlloc)
      if !okAlloc || slot ≥ maxHandles then
        match tryClose fd with
        | ok _ =>
          try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
            (&mut r.sec.ptSec) (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
          return ok false
        | err _ =>
          try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
            (&mut r.sec.ptSec) (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
          return ok false
      r.sftp.handleFds[slot.toUsize] := fd
      try? sftpReplyHandle r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
        (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId slot
      return ok false

/- Handle SFTP `FXP_WRITE` in jailed filesystem mode. -/
set_option maxRecDepth 2048 in
public mp def serverSftpHandleWrite (r : &mut ServerRoot) (reqId : UInt32) (sl64 : UInt64)
  requires Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧ sl64 ≤ 1024 ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty : Result Unit Bool := do
  let sl := sl64.toUsize
  let mut offset : UInt64 := 0
  let mut dataBuf : Arr UInt8 512 := .replicate _ 0
  let mut dLen64 : UInt64 := 0
  let slot64 := try? decodeSftpWriteReq (&r.sftp.sftpBuf[sftpHdrLen...<sl]) (&mut offset)
    (&mut dataBuf) (&mut dLen64)
  let dLen := dLen64.toUsize
  if slot64 ≥ maxHandles || dLen > 512 then
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
      (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  let slot := slot64.toUInt32
  let mut okIo := false
  HandleTable.checkIoMode (&mut r.sftp.handles) slot offset dLen.toUInt32 2 false (&mut okIo)
  if !okIo then
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
      (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  match tryPwrite r.sftp.handleFds[slot.toUsize] (&dataBuf[0...<dLen]) offset with
  | err _ =>
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
      (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  | ok _ =>
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
      (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpStatusCodeOk
    return ok false

/- Handle SFTP `FXP_READ` in jailed filesystem mode. -/
set_option maxRecDepth 2048 in
public mp def serverSftpHandleRead (r : &mut ServerRoot) (reqId : UInt32) (sl64 : UInt64)
  requires Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧ sl64 ≤ 1024 ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty : Result Unit Bool := do
  let sl := sl64.toUsize
  let mut offset : UInt64 := 0
  let mut reqLen64 : UInt64 := 0
  let slot64 := try? decodeSftpReadReq (&r.sftp.sftpBuf[sftpHdrLen...<sl]) (&mut offset) (&mut reqLen64)
  if slot64 ≥ maxHandles then
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
      (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  let slot := slot64.toUInt32
  let wantLen : usize := if reqLen64 > 512 then 512 else reqLen64.toUsize
  let mut okIo := false
  HandleTable.checkIoMode (&mut r.sftp.handles) slot offset wantLen.toUInt32 1 false (&mut okIo)
  if !okIo then
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
      (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  let mut dataBuf : Arr UInt8 512 := .replicate _ 0
  match tryPread r.sftp.handleFds[slot.toUsize] (&mut dataBuf) wantLen offset with
  | err _ =>
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
      (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  | ok nr =>
    if nr == 0 || nr > 512 then
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
        (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxEof
      return ok false
    try? sftpReplyData r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
      (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId (&dataBuf[0...<nr])
    return ok false

/- Handle SFTP `FXP_CLOSE`, `FXP_READ`, and `FXP_WRITE`. -/
public mp def serverSftpHandleIo (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧ sl64 ≤ 1024 ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty : Result Unit Bool := do
  if pktType == fxpClose then
    let sl := sl64.toUsize
    let slot64 := try? decodeSftpSlotReq (&r.sftp.sftpBuf[sftpHdrLen...<sl])
    if slot64 ≥ maxHandles then
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
        (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
      return ok false
    let slot := slot64.toUInt32
    let fd := r.sftp.handleFds[slot.toUsize]
    let mut okClose := false
    HandleTable.close (&mut r.sftp.handles) slot (&mut okClose)
    if !okClose then
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
        (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
      return ok false
    match tryClose fd with
    | ok _ =>
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
        (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpStatusCodeOk
      return ok false
    | err _ =>
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
        (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpStatusCodeOk
      return ok false
  if pktType == fxpRead then
    return serverSftpHandleRead (&mut r) reqId sl64
  return serverSftpHandleWrite (&mut r) reqId sl64

/- Send an SFTP `FXP_NAME` reply for a `getdents64` record in `dentBuf[0...<nb]`. -/
public mp def sftpReplyReaddir (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (sftpOutBuf : &mut Arr UInt8 1024)
  (kexOutBuf : &mut Arr UInt8 1920) (reqId : UInt32) (dentBuf : &Arr UInt8 512) (nb64 : UInt64)
  ensures cs'.active = cs.active : Result Unit Unit := do
  if nb64 > 512 then
    return err ()
  let total := encodeSftpReaddirName (&mut sftpOutBuf) reqId (&dentBuf) nb64.toUsize
  if total > 1024 then
    return err ()
  return sftpSendLarge outFd (&mut io) (&mut cs) (&ck) (&mut ptSec)
    (&sftpOutBuf[0...<total]) (&mut kexOutBuf)

/- Send an SFTP `FXP_NAME` reply for `FXP_REALPATH` (`"."`). -/
public mp def sftpReplyRealpath (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (sftpOutBuf : &mut Arr UInt8 1024)
  (kexOutBuf : &mut Arr UInt8 1920) (reqId : UInt32)
  ensures cs'.active = cs.active : Result Unit Unit := do
  let total := encodeSftpRealpathName (&mut sftpOutBuf) reqId
  if total > 1024 then
    return err ()
  return sftpSendLarge outFd (&mut io) (&mut cs) (&ck) (&mut ptSec)
    (&sftpOutBuf[0...<total]) (&mut kexOutBuf)

/- Read directory entries from `r.sftp.handleFds[slot]` and send `FXP_NAME` or `FXP_EOF`. -/
set_option maxRecDepth 2048 in
public mp def serverSftpDoReaddirSend (r : &mut ServerRoot) (reqId : UInt32) (slot64 : UInt64)
  requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ slot64 < maxHandles ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty = r.pty : Result Unit Bool := do
  let mut dentBuf : Arr UInt8 512 := .replicate _ 0
  match tryGetdents64 r.sftp.handleFds[slot64.toUsize] (&mut dentBuf) with
  | err _ =>
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
      (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  | ok nb =>
    if nb == 0 || nb > 512 then
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
        (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxEof
      return ok false
    try? sftpReplyReaddir r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
      (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId (&dentBuf) nb.toUInt64
    return ok false

/- Handle SFTP `FXP_READDIR` in jailed filesystem mode. -/
public mp def serverSftpDoReaddir (r : &mut ServerRoot) (reqId : UInt32) (sl64 : UInt64)
  requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧ sl64 ≤ 1024
  ensures Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty = r.pty : Result Unit Bool := do
  let sl := sl64.toUsize
  let slot64 := try? decodeSftpSlotReq (&r.sftp.sftpBuf[sftpHdrLen...<sl])
  if slot64 ≥ maxHandles || !r.sftp.handles.active[slot64.toUsize] ||
      !r.sftp.handles.isDir[slot64.toUsize] then
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
      (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  return serverSftpDoReaddirSend (&mut r) reqId slot64

/- Handle SFTP `FXP_READDIR` and `FXP_REALPATH`. -/
public mp def serverSftpHandleReaddir (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧
  sl64 ≤ 1024 ensures Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty = r.pty : Result Unit Bool := do
  if pktType == fxpReaddir then
    return serverSftpDoReaddir (&mut r) reqId sl64
  if pktType == fxpRealpath then
    try? sftpReplyRealpath r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
      (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId
    return ok false
  try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
    (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxOpUnsupported
  return ok false

/- Handle SFTP `FXP_LSTAT`/`FXP_STAT`, `FXP_FSTAT`, `FXP_READDIR`, and `FXP_REALPATH`. -/
set_option maxRecDepth 2048 in
public mp def serverSftpHandleStatDir (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧
  sl64 ≤ 1024 ensures Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty = r.pty : Result Unit Bool := do
  let sl := sl64.toUsize
  if pktType == 7 || pktType == 17 then
    let mut relBuf : Arr UInt8 256 := .replicate _ 0
    let mut unusedFlags : UInt64 := 0
    let relLen := try? decodeSftpPathReq (&r.sftp.sftpBuf[sftpHdrLen...<sl]) (&mut relBuf)
      (&mut unusedFlags) false
    let mut joined : Arr UInt8 256 := .replicate _ 0
    match validateAndJoinJailedPath (&r.cfg.rootPath[0...<r.cfg.rootLen.toUsize])
        (&relBuf[0...<relLen]) (&mut joined) with
    | err _ =>
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
        (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxPermDenied
      return ok false
    | ok jLen =>
      let mut st16 : Arr UInt8 16 := .replicate _ 0
      match tryLstatPath (&joined[0...<jLen]) (&mut st16) with
      | err _ =>
        try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
          (&mut r.sec.ptSec) (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxNoSuchFile
        return ok false
      | ok _ =>
        try? sftpReplyAttrs r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
          (&mut r.sec.ptSec) (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId (&st16)
        return ok false
  if pktType == fxpFstat then
    let slot64 := try? decodeSftpSlotReq (&r.sftp.sftpBuf[sftpHdrLen...<sl])
    if slot64 ≥ maxHandles || !r.sftp.handles.active[slot64.toUsize] then
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
        (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
      return ok false
    let mut st16 : Arr UInt8 16 := .replicate _ 0
    match tryFstatSize r.sftp.handleFds[slot64.toUsize] (&mut st16) with
    | err _ =>
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
        (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
      return ok false
    | ok _ =>
      try? sftpReplyAttrs r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
        (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId (&st16)
      return ok false
  return serverSftpHandleReaddir (&mut r) pktType reqId sl64

/- Close all active SFTP file/directory handles on channel close or error. -/
public mp def serverSftpCloseAllHandles (handles : &mut Sftp.HandleTable)
  (handleFds : &Arr UInt64 16) ensures Trace.Always PreAuthFsSafe events : Unit := do
  for i in 0...<16 invariant _ _ => Trace.Always PreAuthFsSafe events do
    if handles.active[i] then
      match tryClose handleFds[i] with
      | ok _ => handles.active[i] := false
      | err _ => handles.active[i] := false

/- Close all handles and send `SSH_MSG_CHANNEL_CLOSE` reply. -/
public mp def serverSftpHandleClose (r : &mut ServerRoot) requires
  r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  (result = ok false → r'.chan = r.chan) ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty ∧
  (r.chan.phase.toNat ≥ 2 → r'.chan.phase.toNat ≥ 2) ∧
  (result = ok true → r'.chan.phase.toNat = 3) : Result Unit Bool := do
  serverSftpCloseAllHandles (&mut r.sftp.handles) (&r.sftp.handleFds)
  Sftp.Channel.closeChan (&mut r.chan)
  let mut cl : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelClose (&mut cl)
  try? serverSendPkt r.outFd (&cl[0...<sessionChannelCtrlLen]) (&mut r.io) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  return ok true

/- Dispatch a parsed SFTP request `(pktType, reqId, sl64)` in jailed SFTP mode. -/
public mp def serverSftpDispatchPkt (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧
  sl64 ≤ 1024 ensures Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty = r.pty : Result Unit Bool := do
  if pktType == fxpOpen || pktType == fxpOpendir then
    return serverSftpHandleOpen (&mut r) pktType reqId sl64
  if pktType == fxpClose || pktType == fxpRead || pktType == fxpWrite then
    return serverSftpHandleIo (&mut r) pktType reqId sl64
  return serverSftpHandleStatDir (&mut r) pktType reqId sl64

/- Receive an SSH channel packet and, if it is `SSH_MSG_CHANNEL_DATA`, unwrap its
SFTP payload into `r.sftp.sftpBuf` and return its length. -/
public mp def serverRecvSftpPkt (r : &mut ServerRoot) (msgTypeOut : &mut UInt8) requires
  r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty ∧
  (∀ sl, result = ok sl → (msgTypeOut' = sshMsgChannelData.toNat → 9 ≤ sl) ∧ sl ≤ 1024) :
  Result Unit UInt64 := do
  let n := try? serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  let msgType := r.io.pkt[0]
  msgTypeOut := msgType
  if msgType != sshMsgChannelData then
    return ok 0
  let sl := try? serverUnwrapSftpReq (&r.io.pkt[0...<n]) (&mut r.sftp.sftpBuf)
  return ok sl.toUInt64

/- Dispatch a received SSH channel message `(msgType, pktType, reqId, sl64)` in jailed SFTP mode. -/
public mp def serverSftpDispatchBody (r : &mut ServerRoot) (msgType : UInt8)
  (pktType : UInt8) (reqId : UInt32) (sl64 : UInt64) requires
  r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ sl64 ≤ 1024 ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  (result = ok false → r'.chan = r.chan) ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty ∧
  (r.chan.phase.toNat ≥ 2 → r'.chan.phase.toNat ≥ 2) ∧
  (result = ok true → r'.chan.phase.toNat = 3) : Result Unit Bool := do
  if msgType == sshMsgChannelClose then
    return serverSftpHandleClose (&mut r)
  if msgType == 96 then
    return ok false
  if msgType != sshMsgChannelData then
    return ok false
  if sl64 < 9 || sl64 > 1024 then
    return err ()
  let _ := try? serverSftpDispatchPkt (&mut r) pktType reqId sl64
  return ok false

/- Parse `SftpHdr` from `sftpBuf[0...<sl64]`. -/
public mp def serverParseSftpHdrFromBuf (sftpBuf : &Arr UInt8 1024) (sl64 : UInt64)
  requires 9 ≤ sl64 ∧ sl64 ≤ 1024 ensures True : Result Unit SftpHdr := do
  let srSlice := &sftpBuf[0...<sl64.toUsize]
  let mut sr := srSlice.reader
  return parseSftpHdr (&mut sr)

/- Handle one SFTP packet or `SSH_MSG_CHANNEL_CLOSE` in jailed filesystem mode.
Returns `ok true` when the channel is closed, `ok false` to continue serving. -/
public mp def serverSftpDispatch (r : &mut ServerRoot) requires
  r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  (result = ok false → r'.chan = r.chan) ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty ∧
  (r.chan.phase.toNat ≥ 2 → r'.chan.phase.toNat ≥ 2) ∧
  (result = ok true → r'.chan.phase.toNat = 3) : Result Unit Bool := do
  let mut msgType : UInt8 := 0
  let sl64 := try? serverRecvSftpPkt (&mut r) (&mut msgType)
  if msgType == sshMsgChannelData then
    if sl64 < 9 || sl64 > 1024 then
      return err ()
    let hdr := try? serverParseSftpHdrFromBuf (&r.sftp.sftpBuf) sl64
    return serverSftpDispatchBody (&mut r) msgType hdr.pktType hdr.reqId sl64
  return serverSftpDispatchBody (&mut r) msgType 0 0 sl64

/- Fill a 32-byte `Secret UInt8` key buffer with `val`. -/
public mp def fillSecretKey32 (val : UInt8) (out : &mut Arr (Secret UInt8) 32) : Unit := do
  for i in 0...<32 do
    out[i] := val

/- Check whether `flag` is present in `cmdBuf[0...<cmdLen]`. -/
public mp def serverHasFlag (cmdBuf : &Arr UInt8 4096) (cmdLen : usize) (flag : &[UInt8])
  requires cmdLen ≤ 4096 ∧ flag.len ≤ 256 ensures True : Bool := do
  let mut found := false
  for idx in 1...<32 invariant _ _ => True do
    if !found then
      let s := Args.argStart (&cmdBuf) cmdLen idx.toUInt64
      if s < cmdLen then
        let e := Args.argEnd (&cmdBuf) cmdLen s
        if sliceEq (&cmdBuf[s...<e]) flag then
          found := true
  return found

/- Load server host key from `--host-key` CLI flag; returns `ok true` if loaded, `ok false` if absent. -/
set_option maxRecDepth 2048 in
public mp def serverInitHostKey (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (keyScratchA keyScratchB : &mut Arr UInt8 1024) (keyScratchBin : &mut Arr UInt8 768)
  (keyScratchPriv : &mut Arr UInt8 512) (hostSk : &mut Arr (Secret UInt8) 32)
  (hostPk : &mut Arr UInt8 32) requires cmdLen ≤ 4096 ensures True : Result Unit Bool := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--host-key") (&mut valBuf) with
  | ok klen =>
    if klen ≤ 255 then
      let mut skTmp : Arr UInt8 32 := .replicate _ 0
      try? loadOpenSshEd25519Key (&valBuf[0...<klen]) (&mut keyScratchA) (&mut keyScratchB)
        (&mut keyScratchBin) (&mut keyScratchPriv) (&mut skTmp) (&mut hostPk)
      for i in 0...<32 do
        hostSk[i] := skTmp[i]
        skTmp[i] := 0
      return ok true
    else
      return err ()
  | err _ =>
    return ok false

/- Load `authorized_keys` from `--authorized-keys` CLI flag; returns `ok true` if loaded, `ok false` if absent. -/
set_option maxRecDepth 2048 in
public mp def serverInitAuthKeys (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (keyScratchA : &mut Arr UInt8 1024) (expectedUserPk : &mut Arr UInt8 32)
  requires cmdLen ≤ 4096 ensures True : Result Unit Bool := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--authorized-keys") (&mut valBuf) with
  | ok alen =>
    if alen ≤ 255 then
      try? loadAuthorizedEd25519Key (&valBuf[0...<alen]) (&mut keyScratchA) (&mut expectedUserPk)
      return ok true
    else
      return err ()
  | err _ =>
    return ok false

/- Load server host key and authorized_keys from CLI flags (or `--test-keys` fallback). -/
public mp def serverInitLoadKeys (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (keyScratchA keyScratchB : &mut Arr UInt8 1024) (keyScratchBin : &mut Arr UInt8 768)
  (keyScratchPriv : &mut Arr UInt8 512) (hostSk : &mut Arr (Secret UInt8) 32)
  (hostPk expectedUserPk : &mut Arr UInt8 32) (testKeys : Bool)
  requires cmdLen ≤ 4096 ensures True : Result Unit Bool := do
  let gotHost := try? serverInitHostKey (&cmdBuf) cmdLen (&mut keyScratchA) (&mut keyScratchB)
    (&mut keyScratchBin) (&mut keyScratchPriv) (&mut hostSk) (&mut hostPk)
  let gotAuth := try? serverInitAuthKeys (&cmdBuf) cmdLen (&mut keyScratchA) (&mut expectedUserPk)
  return ok ((gotHost && gotAuth) || testKeys)

/- Parse `--listen` port from `cmdBuf`. -/
set_option maxRecDepth 2048 in
public mp def serverInitListenPort (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (tcpMode : &mut Bool) (listenPort : &mut UInt64)
  requires cmdLen ≤ 4096 ensures True : Result Unit Unit := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--listen") (&mut valBuf) with
  | ok plen =>
    if plen ≤ 255 then
      match parsePortArg (&valBuf[0...<plen]) with
      | ok port =>
        tcpMode := true
        listenPort := port
        return ok ()
      | err _ =>
        return err ()
    else
      return err ()
  | err _ =>
    return ok ()

/- Parse `--root` directory path from `cmdBuf`, returning the path length. -/
public mp def serverInitRootPath (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (hasRoot : &mut Bool) (rootPath : &mut Arr UInt8 256)
  requires cmdLen ≤ 4096 ensures ∀ l, result = ok l → l ≤ 255 : Result Unit usize := do
  match findFlagValue (&cmdBuf) cmdLen (&"--root") (&mut rootPath) with
  | ok rlen =>
    if rlen ≤ 255 then
      hasRoot := true
      return ok rlen
    else
      return err ()
  | err _ =>
    return ok 0

/- Bind, listen, and accept one TCP connection on `127.0.0.1:<r.cfg.listenPort>` when TCP mode is active. -/
public mp def serverInitTcpAccept (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .init ensures
  ServerRoot.Inv r' ∧ r'.phase = r.phase ∧ r'.pty.ptyOpen = r.pty.ptyOpen ∧
  r'.auth = r.auth ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.phase = .init) : Result Unit Unit := do
  if !r.cfg.tcpMode || r.outFd != stdoutFd then
    return ok ()
  if r.cfg.listenPort < 1 || r.cfg.listenPort ≥ 65536 then
    return err ()
  match tcpListen r.cfg.listenPort with
  | err _ => return err ()
  | ok lfd =>
    r.listenFd := lfd
    match tcpAccept lfd with
    | err _ =>
      match tryClose lfd with
      | ok _ => return err ()
      | err _ => return err ()
    | ok cfd =>
      Input.start (&mut r.io.inp) cfd
      r.outFd := cfd
      return ok ()

/- Derive deterministic test host and expected user Ed25519 keypairs (only when `--test-keys`). -/
public mp def serverInitDefaultKeys (hostSk : &mut Arr (Secret UInt8) 32)
  (hostPk expectedUserPk : &mut Arr UInt8 32) ensures True : Unit := do
  fillSecretKey32 0x31 (&mut hostSk)
  let mut hostPkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  Ed25519.edDerivePk (&mut hostPkSec) (&hostSk)
  releaseArr32 (&hostPkSec) (&mut hostPk)
  let mut userSkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  fillSecretKey32 0x42 (&mut userSkSec)
  let mut userPkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  Ed25519.edDerivePk (&mut userPkSec) (&userSkSec)
  releaseArr32 (&userPkSec) (&mut expectedUserPk)
  zeroizeSec32 (&mut userSkSec)

/- Parse CLI flags `--listen`, `--root`, `--host-key`, `--authorized-keys`, `--test-keys`. -/
public mp def serverInitFromArgs (cmdBuf : &mut Arr UInt8 4096)
  (keyScratchA keyScratchB : &mut Arr UInt8 1024) (keyScratchBin : &mut Arr UInt8 768)
  (keyScratchPriv : &mut Arr UInt8 512) (hostSk : &mut Arr (Secret UInt8) 32)
  (hostPk expectedUserPk : &mut Arr UInt8 32)
  (tcpMode : &mut Bool) (listenPort : &mut UInt64) (hasRoot : &mut Bool)
  (rootPath : &mut Arr UInt8 256) (keysLoaded testKeys : &mut Bool)
  ensures ∀ l, result = ok l → l ≤ 255 : Result Unit usize := do
  let cmdLen := Args.readCmdline (&mut cmdBuf)
  let useTestKeys := serverHasFlag (&cmdBuf) cmdLen (&"--test-keys")
  testKeys := useTestKeys
  if useTestKeys then
    serverInitDefaultKeys (&mut hostSk) (&mut hostPk) (&mut expectedUserPk)
  try? serverInitListenPort (&cmdBuf) cmdLen (&mut tcpMode) (&mut listenPort)
  let rlen := try? serverInitRootPath (&cmdBuf) cmdLen (&mut hasRoot) (&mut rootPath)
  let kl := try? serverInitLoadKeys (&cmdBuf) cmdLen (&mut keyScratchA) (&mut keyScratchB)
    (&mut keyScratchBin) (&mut keyScratchPriv) (&mut hostSk) (&mut hostPk) (&mut expectedUserPk)
    useTestKeys
  keysLoaded := kl
  if !kl then
    return err ()
  return ok rlen

/- Close `--root` directory fd if open. -/
public mp def serverCloseRootFd (hasRoot : Bool) (rootFd : &mut UInt64)
  requires True ensures Trace.Always PreAuthFsSafe events : Unit := do
  if hasRoot && rootFd != 0 then
    match tryClose rootFd with
    | ok _ => rootFd := 0
    | err _ => rootFd := 0

/- Scrub all secret key material and close open SFTP handles and root directory fd. -/
public mp def serverZeroizeSecrets (r : &mut ServerRoot) ensures
  r'.cfg = r.cfg ∧ r'.phase = r.phase ∧ r'.closed = r.closed ∧ r'.failed = r.failed ∧
  r'.transport = r.transport ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧ r'.tr = r.tr ∧
  r'.pty = r.pty ∧ r'.cipher.active = false ∧
  Trace.Always PreAuthFsSafe events : Unit := do
  serverSftpCloseAllHandles (&mut r.sftp.handles) (&r.sftp.handleFds)
  serverCloseRootFd r.cfg.hasRoot (&mut r.sftp.rootFd)
  CipherKeys.zeroize (&mut r.sec.cipherKeys)
  zeroizeSec32 (&mut r.sec.hostSk)
  zeroizeSecretWire (&mut r.sec.ptSec)
  CipherState.zeroize (&mut r.cipher)

/- Close PTY master fd if open. -/
public mp def serverClosePtyIfOpen (ptyOpen : Bool) (ptyMasterFd : UInt64)
  requires True ensures Trace.Always PreAuthFsSafe events : Unit := do
  if ptyOpen then
    match tryClose ptyMasterFd with
    | ok _ => return ()
    | err _ => return ()

/- Close handles, PTY if open, zeroize all secret material, and transition `r` to `.rejected` / `closed`. -/
public mp def serverFailReject (r : &mut ServerRoot) requires
  Spec.UserAuthWf r.auth ∧ r.auth.maxAttempts > 0 ∧ Sftp.Channel.Wf r.chan ∧
  r.cfg.rootLen ≤ 255 ∧ r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧ r.tr.icLen ≤ 300 ∧
  r.tr.isLen ≤ 300 ∧ r.pty.ptyCmdLen ≤ 256 ensures
  ServerRoot.Inv r' ∧ r'.closed = true ∧ r'.failed = true ∧ r'.phase = .rejected ∧
  Trace.Always PreAuthFsSafe events : Unit := do
  serverZeroizeSecrets (&mut r)
  serverClosePtyIfOpen r.pty.ptyOpen r.pty.ptyMasterFd
  r.pty.ptyOpen := false
  r.pty.childPid := 0
  r.phase := .rejected
  r.failed := true
  r.closed := true

/- Close handles, PTY if open, zeroize all secret material, and transition `r` to `.closed`. -/
public mp def serverCloseClean (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧
  (r.phase = .sftpOpen ∨ r.phase = .sftpHandleOpen ∨ r.phase = .shellActive ∨ r.phase = .closed)
  ensures ServerRoot.Inv r' ∧ r'.closed = true ∧ r'.phase = .closed : Unit := do
  serverZeroizeSecrets (&mut r)
  serverClosePtyIfOpen r.pty.ptyOpen r.pty.ptyMasterFd
  r.pty.ptyOpen := false
  r.pty.childPid := 0
  r.phase := .closed
  r.closed := true

/- Initialise `ServerRoot` from CLI arguments and OpenSSH key files. -/
set_option maxRecDepth 2048 in
public mp def serverInit (r : &mut ServerRoot) ensures
  ServerRoot.Inv r' : Unit := do
  HandleTable.reset (&mut r.sftp.handles)
  Input.start (&mut r.io.inp) stdinFd
  CipherState.init (&mut r.cipher)
  CipherKeys.init (&mut r.sec.cipherKeys)
  zeroizeSec32 (&mut r.sec.hostSk)
  zeroizeSecretWire (&mut r.sec.ptSec)
  let mut tcpMode := false
  let mut listenPort : UInt64 := 0
  let mut hasRoot := false
  let mut rootPath : Arr UInt8 256 := .replicate _ 0
  let mut rootLen : usize := 0
  let mut keysLoaded := false
  let mut testKeys := false
  let mut hostPk : Arr UInt8 32 := .replicate _ 0
  let mut expectedUserPk : Arr UInt8 32 := .replicate _ 0
  let mut initOk := true
  let mut rootFd : UInt64 := 0
  match serverInitFromArgs (&mut r.scratch.cmdBuf) (&mut r.scratch.keyScratchA)
      (&mut r.scratch.keyScratchB) (&mut r.scratch.keyScratchBin) (&mut r.scratch.keyScratchPriv)
      (&mut r.sec.hostSk) (&mut hostPk) (&mut expectedUserPk)
      (&mut tcpMode) (&mut listenPort) (&mut hasRoot) (&mut rootPath)
      (&mut keysLoaded) (&mut testKeys) with
  | ok rl =>
    rootLen := rl
    initOk := true
  | err _ => initOk := false
  if initOk && hasRoot then
    match tryOpen (&rootPath[0...<rootLen]) (oRdonly ||| oDirectory) 0 with
    | ok rfd => rootFd := rfd
    | err _ => initOk := false
  let tcpModeByte : UInt8 := if tcpMode then 1 else 0
  let hasRootByte : UInt8 := if hasRoot then 1 else 0
  let keysMode : UInt8 := if !initOk || !keysLoaded then 0 else if testKeys then 2 else 1
  ServerConfig.init (&mut r.cfg) tcpModeByte listenPort hasRootByte (&rootPath) rootLen.toUInt64
    keysMode (&hostPk) (&expectedUserPk)
  r.closed := false
  r.failed := false
  r.phase := .init
  r.outFd := stdoutFd
  r.listenFd := 0
  r.transport := ⟨.init, 0, 0⟩
  r.auth := ⟨.ready, 0, sessionAuthMaxAttempts, false⟩
  r.chan := Sftp.Channel.mk 0 0 0 sessionChannelInitWin 0 sessionChannelMaxPkt false false
  r.sftp.handleSlot := 0
  r.sftp.rootFd := rootFd
  r.tr.vcLen := 0
  r.tr.vsLen := 0
  r.tr.icLen := 0
  r.tr.isLen := 0
  r.tr.strictKex := false
  r.tr.kexGuessOk := true
  r.pty.ptyOpen := false
  r.pty.ptyMasterFd := 0
  r.pty.childPid := 0
  r.pty.hasPty := false
  r.pty.ptyRows := ptyDefaultRows
  r.pty.ptyCols := ptyDefaultCols
  r.pty.ptyCmdLen := 0
  r.pty.remoteEof := false
  r.pty.localEof := false
  if !initOk then
    r.phase := .rejected
    r.failed := true
    r.closed := true

/- Inner helper for stdio `serverSftpOpen`. -/
public mp def serverSftpOpenInner (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .sftpOpen ensures
  ServerRoot.Inv r' ∧ r'.phase = .sftpOpen : Result Unit Unit := do
  return serverSftpOpen r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
    (&mut r.sftp.handles) (&mut r.scratch.bufA) (&mut r.scratch.bufB) (&mut r.scratch.bufC)
    (&mut r.sftp.handleSlot)

/- Run `.sftpOpen` step of the SSH/SFTP server reactor. -/
public mp def serverStepSftpOpen (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .sftpOpen ensures ServerRoot.Inv r' : Unit := do
  if r.cfg.hasRoot then
    match serverSftpDispatch (&mut r) with
    | err _ => serverFailReject (&mut r)
    | ok done =>
      if done then
        serverCloseClean (&mut r)
      else
        r.phase := .sftpOpen
  else
    match serverSftpOpenInner (&mut r) with
    | err _ => serverFailReject (&mut r)
    | ok _ =>
      r.phase := .sftpHandleOpen

/- Send `SSH_MSG_CHANNEL_EOF` on channel 0. -/
public mp def serverSendChannelEof (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  ensures cs'.active = cs.active : Result Unit Unit := do
  let mut eofBuf : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelEof (&mut eofBuf)
  return serverSendPkt outFd (&eofBuf[0...<sessionChannelCtrlLen]) (&mut io)
    (&mut cs) (&ck) (&mut ptSec)

/- Send `SSH_MSG_CHANNEL_CLOSE` on channel 0 without mutating `Sftp.Channel`. -/
public mp def serverSendChannelCloseOnly (outFd : UInt64) (io : &mut IoStream)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  ensures cs'.active = cs.active : Result Unit Unit := do
  let mut cl : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelClose (&mut cl)
  return serverSendPkt outFd (&cl[0...<sessionChannelCtrlLen]) (&mut io)
    (&mut cs) (&ck) (&mut ptSec)

/- Close PTY master, reap child process, and zeroize keys without mutating `ServerRoot`. -/
public mp def serverFinishShellCleanup (outFd : UInt64) (io : &mut IoStream)
  (cs : &mut CipherState) (ck : &mut CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (hostSk : &mut Arr (Secret UInt8) 32)
  (ptyOpen : Bool) (ptyMasterFd childPid : UInt64) (isFailure localEof : Bool)
  ensures cs'.active = false : Unit := do
  if !isFailure then
    if !localEof then
      match serverSendChannelEof outFd (&mut io) (&mut cs) (&ck) (&mut ptSec) with
      | ok _ => let _ := 0
      | err _ => let _ := 0
    match serverSendChannelCloseOnly outFd (&mut io) (&mut cs) (&ck) (&mut ptSec) with
    | ok _ => let _ := 0
    | err _ => let _ := 0
  if ptyOpen then
    match tryClose ptyMasterFd with
    | ok _ => let _ := 0
    | err _ => let _ := 0
  if childPid != 0 then
    let mut waitSt : Arr UInt8 4 := .replicate _ 0
    match tryWaitPid childPid (&mut waitSt) 0 with
    | ok _ => let _ := 0
    | err _ => let _ := 0
  CipherKeys.zeroize (&mut ck)
  zeroizeSec32 (&mut hostSk)
  zeroizeSecretWire (&mut ptSec)
  CipherState.zeroize (&mut cs)

/- Close PTY master, reap child process, zeroize keys, and transition to `.closed` or `.rejected`. -/
public mp def serverFinishShell (r : &mut ServerRoot) (isFailure : Bool)
  requires ServerRoot.Inv r ∧ (isFailure = false → r.phase = .shellActive)
  ensures ServerRoot.Inv r' : Unit := do
  serverFinishShellCleanup r.outFd (&mut r.io) (&mut r.cipher) (&mut r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&mut r.sec.hostSk)
    r.pty.ptyOpen r.pty.ptyMasterFd r.pty.childPid isFailure r.pty.localEof
  r.pty.ptyOpen := false
  r.pty.childPid := 0
  if !isFailure then
    r.pty.localEof := true
  if isFailure then
    r.phase := .rejected
    r.failed := true
  else
    r.phase := .closed
  r.closed := true

/- Open PTY master, fork/exec `/bin/sh` on slave PTY, and set master non-blocking. -/
public mp def serverSpawnPtyIo (ptsNameBuf : &mut Arr UInt8 32) (cmd : &[UInt8])
  (ptyRows ptyCols : UInt64) (mfdOut pidOut : &mut UInt64) ensures True : Result Unit Unit := do
  match tryOpenPtyMaster (&mut ptsNameBuf) with
  | err _ => return err ()
  | ok mfd =>
    match tryForkExecPty mfd cmd ptyRows ptyCols with
    | err _ =>
      match tryClose mfd with
      | ok _ => return err ()
      | err _ => return err ()
    | ok pid =>
      match tryNonblock mfd with
      | ok _ =>
        mfdOut := mfd
        pidOut := pid
        return ok ()
      | err _ =>
        mfdOut := mfd
        pidOut := pid
        return ok ()

/- Send `SSH_MSG_CHANNEL_SUCCESS` if `wantReply`, then open PTY master and fork/exec `/bin/sh`. -/
public mp def serverSpawnPtyReplyAndExec (outFd : UInt64) (io : &mut IoStream)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (ptsNameBuf : &mut Arr UInt8 32) (cmd : &[UInt8])
  (ptyRows ptyCols : UInt64) (wantReply : Bool) (mfdOut pidOut : &mut UInt64)
  ensures cs'.active = cs.active : Result Unit Unit := do
  if wantReply then
    let mut succ : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
    encodeChannelSuccessBuf (&mut succ)
    match serverSendPkt outFd (&succ[0...<sessionChannelCtrlLen]) (&mut io)
        (&mut cs) (&ck) (&mut ptSec) with
    | err _ => return err ()
    | ok _ =>
      return serverSpawnPtyIo (&mut ptsNameBuf) cmd ptyRows ptyCols (&mut mfdOut) (&mut pidOut)
  return serverSpawnPtyIo (&mut ptsNameBuf) cmd ptyRows ptyCols (&mut mfdOut) (&mut pidOut)

/- Spawn a PTY and `/bin/sh` (`shell` when `ptyCmdLen == 0`, or `/bin/sh -c <cmd>`) without
mutating `ServerRoot`. -/
public mp def serverTrySpawnPtyShell (outFd : UInt64) (io : &mut IoStream)
  (chan : &mut Sftp.Channel) (cipher : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (ptsNameBuf : &mut Arr UInt8 32)
  (ptyCmd : &Arr UInt8 256) (ptyCmdLen : UInt64) (ptyRows ptyCols : UInt64)
  (wantReply : Bool) (mfdOut pidOut : &mut UInt64)
  requires Sftp.Channel.Wf chan ∧ chan.phase.toNat = 1 ∧ ptyCmdLen ≤ 255
  ensures Sftp.Channel.Wf chan' ∧ cipher'.active = cipher.active ∧
    (result = ok () → chan'.phase.toNat = 2) : Result Unit Unit := do
  let mut okFlag := false
  Sftp.Channel.acceptSftp (&mut chan) (&mut okFlag)
  if !okFlag then
    return err ()
  else
    let clen := ptyCmdLen.toUsize
    return serverSpawnPtyReplyAndExec outFd (&mut io) (&mut cipher) (&ck) (&mut ptSec)
      (&mut ptsNameBuf) (&ptyCmd[0...<clen]) ptyRows ptyCols
      wantReply (&mut mfdOut) (&mut pidOut)

/- Decode one `SSH_MSG_CHANNEL_REQUEST` packet without mutating `ServerRoot` or `CipherState`,
returning `str1Len` as `UInt64`. -/
public mp def serverDecodeChannelReq (pkt : &[UInt8])
  (ptyCmd : &mut Arr UInt8 256) (bufB : &mut Arr UInt8 sessionBannerMax)
  (kindOut : &mut UInt8) (wantReplyOut : &mut Bool)
  (colsOut rowsOut : &mut UInt32)
  requires True
  ensures (∀ l, result = ok l → l ≤ 256) : Result Unit UInt64 := do
  let mut reqR := pkt.reader
  match decodeChannelRequestExec (&mut reqR) (&mut ptyCmd[0...<256])
      (&mut bufB[0...<sessionBannerMax]) with
  | err _ =>
    return err ()
  | ok d =>
    if d.str1Len > 256 then
      return err ()
    else
      kindOut := d.kind
      wantReplyOut := d.wantReply
      colsOut := d.cols
      rowsOut := d.rows
      return ok d.str1Len.toUInt64

/- Send an `SSH_MSG_CHANNEL_SUCCESS` packet without mutating `ServerRoot`. -/
public mp def serverReplyChannelSuccess (outFd : UInt64) (io : &mut IoStream)
  (cipher : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  requires True
  ensures cipher'.active = cipher.active : Result Unit Unit := do
  let mut succ : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelSuccessBuf (&mut succ)
  serverSendPkt outFd (&succ[0...<sessionChannelCtrlLen]) (&mut io) (&mut cipher)
    (&ck) (&mut ptSec)

/- Check whether `ptyCmd[0..<4]` equals `"sftp"`. -/
public mp def serverIsSftpSubsystem (ptyCmd : &Arr UInt8 256)
  requires True ensures True : Bool := do
  let sSlice := &ptyCmd[0...<4]
  let mut sr := sSlice.reader
  return Codec.readerEq (&mut sr) (&"sftp")

/- Handle a decoded `SSH_MSG_CHANNEL_REQUEST` without mutating `ServerRoot`.
Returns `0` (stay `.channelOpen`), `1` (`.sftpReady`), `2` (`.shellActive`), or `3` (reject). -/
public mp def serverHandleChannelReqIo (outFd : UInt64) (io : &mut IoStream)
  (chan : &mut Sftp.Channel) (cipher : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (ptsNameBuf : &mut Arr UInt8 32)
  (ptyCmd : &Arr UInt8 256) (kind : UInt8) (wantReply : Bool)
  (cols rows : UInt32) (str1Len : UInt64)
  (hasPty : &mut Bool) (ptyRows ptyCols : &mut UInt64)
  (ptyOpen : &mut Bool) (ptyMasterFd childPid : &mut UInt64)
  requires Sftp.Channel.Wf chan ∧ chan.phase.toNat = 1 ∧ str1Len ≤ 256 ∧ ptyOpen = false
  ensures Sftp.Channel.Wf chan' ∧ cipher'.active = cipher.active ∧
    (result = 0 → chan'.phase.toNat = 1 ∧ ptyOpen' = false) ∧
    (result = 1 → chan'.phase.toNat ≥ 2 ∧ ptyOpen' = false) ∧
    (result = 2 → chan'.phase.toNat ≥ 2) ∧
    (result ≠ 2 → ptyOpen' = false) : UInt8 := do
  if kind == reqKindPtyReq then
    hasPty := true
    ptyCols := if cols == 0 then ptyDefaultCols else cols.toUInt64
    ptyRows := if rows == 0 then ptyDefaultRows else rows.toUInt64
    if wantReply then
      match serverReplyChannelSuccess outFd (&mut io) (&mut cipher) (&ck) (&mut ptSec) with
      | err _ => return 3
      | ok _ => return 0
    else
      return 0
  else if kind == reqKindSubsystem then
    if str1Len != 4 then
      return 3
    else if !serverIsSftpSubsystem (&ptyCmd) then
      return 3
    else
      match serverSendChannelSuccess outFd (&mut io) (&mut chan) (&mut cipher)
          (&ck) (&mut ptSec) with
      | err _ => return 3
      | ok _ => return 1
  else if kind == reqKindShell then
    let mut mfd : UInt64 := 0
    let mut pid : UInt64 := 0
    match serverTrySpawnPtyShell outFd (&mut io) (&mut chan) (&mut cipher)
        (&ck) (&mut ptSec) (&mut ptsNameBuf) (&ptyCmd) 0
        ptyRows ptyCols wantReply (&mut mfd) (&mut pid) with
    | err _ => return 3
    | ok _ =>
      ptyMasterFd := mfd
      ptyOpen := true
      childPid := pid
      return 2
  else if kind == reqKindExec then
    if str1Len == 0 || str1Len > 255 then
      return 3
    else
      let mut mfd : UInt64 := 0
      let mut pid : UInt64 := 0
      match serverTrySpawnPtyShell outFd (&mut io) (&mut chan) (&mut cipher)
          (&ck) (&mut ptSec) (&mut ptsNameBuf) (&ptyCmd) str1Len
          ptyRows ptyCols wantReply (&mut mfd) (&mut pid) with
      | err _ => return 3
      | ok _ =>
        ptyMasterFd := mfd
        ptyOpen := true
        childPid := pid
        return 2
  else if kind == reqKindEnv then
    if wantReply then
      match serverReplyChannelSuccess outFd (&mut io) (&mut cipher) (&ck) (&mut ptSec) with
      | err _ => return 3
      | ok _ => return 0
    else
      return 0
  else
    return 3

/- Receive and decode one `SSH_MSG_CHANNEL_REQUEST` in `.channelOpen` without touching `r.chan`. -/
public mp def serverRecvAndDecodeChannelReq (r : &mut ServerRoot)
  (kind : &mut UInt8) (wantReply : &mut Bool) (cols rows : &mut UInt32)
  requires ServerRoot.Inv r ∧ r.phase = .channelOpen ensures
  r'.tr = r.tr ∧ r'.cfg = r.cfg ∧ r'.auth = r.auth ∧ r'.transport = r.transport ∧
  r'.phase = r.phase ∧ r'.cipher.active = r.cipher.active ∧ r'.chan = r.chan ∧
  r'.pty.ptyOpen = r.pty.ptyOpen ∧ r'.pty.ptyCmdLen = r.pty.ptyCmdLen ∧
  (∀ str1Len, result = ok str1Len → str1Len ≤ 256) : Result Unit UInt64 := do
  let n := try? serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  let str1Len := try? serverDecodeChannelReq (&r.io.pkt[0...<n]) (&mut r.pty.ptyCmd)
    (&mut r.scratch.bufB) (&mut kind) (&mut wantReply) (&mut cols) (&mut rows)
  if str1Len > 256 then
    return err ()
  return ok str1Len

/- Receive and dispatch one `SSH_MSG_CHANNEL_REQUEST` in `.channelOpen`. -/
public mp def serverChannelOpenInner (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .channelOpen ensures
  r'.tr = r.tr ∧ r'.cfg = r.cfg ∧ r'.auth = r.auth ∧ r'.transport = r.transport ∧
  r'.phase = r.phase ∧ r'.cipher.active = r.cipher.active ∧ r'.pty.ptyCmdLen ≤ 256 ∧
  Sftp.Channel.Wf r'.chan ∧
  (result = ok 0 → r'.chan.phase.toNat = 1 ∧ r'.pty.ptyOpen = false) ∧
  (result = ok 1 → r'.chan.phase.toNat ≥ 2 ∧ r'.pty.ptyOpen = false) ∧
  (result = ok 2 → r'.chan.phase.toNat ≥ 2) ∧
  (result ≠ ok 2 → r'.pty.ptyOpen = false) : Result Unit UInt8 := do
  let mut kind : UInt8 := 0
  let mut wantReply := false
  let mut cols : UInt32 := 0
  let mut rows : UInt32 := 0
  let str1Len := try? serverRecvAndDecodeChannelReq (&mut r) (&mut kind) (&mut wantReply)
    (&mut cols) (&mut rows)
  let next := serverHandleChannelReqIo r.outFd (&mut r.io) (&mut r.chan) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec) (&mut r.pty.ptsNameBuf) (&r.pty.ptyCmd)
    kind wantReply cols rows str1Len (&mut r.pty.hasPty) (&mut r.pty.ptyRows)
    (&mut r.pty.ptyCols) (&mut r.pty.ptyOpen) (&mut r.pty.ptyMasterFd) (&mut r.pty.childPid)
  if next == 2 then
    if kind == reqKindExec then
      r.pty.ptyCmdLen := str1Len.toUsize
    else
      r.pty.ptyCmdLen := 0
  return ok next

/- Handle an `SSH_MSG_CHANNEL_REQUEST` in `.channelOpen` (`"pty-req"`, `"sftp"`, `"shell"`,
`"exec"`, `"env"`). -/
public mp def serverStepChannelOpen (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .channelOpen ensures ServerRoot.Inv r' : Unit := do
  match serverChannelOpenInner (&mut r) with
  | err _ => serverFailReject (&mut r)
  | ok next =>
    if next == 0 then
      r.phase := .channelOpen
    else if next == 1 then
      r.phase := .sftpReady
    else if next == 2 then
      r.phase := .shellActive
    else
      serverFailReject (&mut r)

/- Process one decrypted SSH packet received during `.shellActive`.
Returns `ok 0` to continue, `ok 1` on `EOF`, `ok 2` on close, or `err ()` on protocol error. -/
public mp def serverHandleShellPacket (pkt : &[UInt8]) (ptyOpen : Bool) (ptyMasterFd : UInt64)
  (shellInBuf : &mut Arr UInt8 1024) (bufA bufB : &mut Arr UInt8 sessionBannerMax)
  requires 1 ≤ pkt.len ∧ pkt.len ≤ sessionPayloadMax ensures True : Result Unit UInt64 := do
  let msg := pkt[0]
  if msg == sshMsgChannelData then
    match parseChannelData1024 pkt (&mut shellInBuf) with
    | err _ =>
      return err ()
    | ok dlen =>
      if dlen > 0 && dlen ≤ 1024 && ptyOpen then
        if !Io.writeAll ptyMasterFd (&shellInBuf[0...<dlen]) then
          return ok 2
      return ok 0
  else if msg == Sftp.sshMsgChannelRequest then
    let mut reqR := pkt.reader
    match decodeChannelRequestExec (&mut reqR) (&mut bufA[0...<sessionBannerMax])
        (&mut bufB[0...<sessionBannerMax]) with
    | ok d =>
      if d.kind == reqKindWindowChange && ptyOpen then
        let rows := if d.rows == 0 then ptyDefaultRows else d.rows.toUInt64
        let cols := if d.cols == 0 then ptyDefaultCols else d.cols.toUInt64
        match trySetWinsize ptyMasterFd rows cols with
        | ok _ => return ok 0
        | err _ => return ok 0
      return ok 0
    | err _ =>
      return ok 0
  else if msg == sshMsgChannelEof then
    return ok 1
  else if msg == sshMsgChannelClose then
    return ok 2
  return ok 0

/- Handle `revPty` readiness during `serverStepShellPoll`. -/
public mp def serverPollReadPty (r : &mut ServerRoot) (revPty : UInt64) (doneOut : &mut Bool)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive
  ensures ServerRoot.Inv r' ∧ r'.phase = r.phase : Unit := do
  if !doneOut && (revPty &&& pollIn) != 0 then
    let n := fdRead r.pty.ptyMasterFd (&mut r.pty.shellInBuf[0...<1024])
    if n > 0 && n ≤ 1024 then
      let dlen := n.toUsize
      let plen := buildChannelData1024 (&r.pty.shellInBuf[0...<dlen]) (&mut r.pty.shellOutBuf)
      if plen ≥ 1 && plen ≤ sessionPayloadMax then
        match serverSendPkt r.outFd (&r.pty.shellOutBuf[0...<plen]) (&mut r.io)
            (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec) with
        | err _ => doneOut := true
        | ok _ => let _ := 0
    else if n == 0 || (n < 0 && n != errAgain) then
      doneOut := true
  else if !doneOut && (revPty &&& (pollHup ||| pollErr)) != 0 then
    doneOut := true

/- Receive and process one SSH packet during `.shellActive` (shared by poll & drain). -/
public mp def serverStepShellDrain (r : &mut ServerRoot)
  (doneOut failOut : &mut Bool)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive
  ensures ServerRoot.Inv r' ∧ r'.phase = r.phase : Unit := do
  match serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec) with
  | err _ =>
    doneOut := true
  | ok n =>
    if n < 1 || n > sessionPayloadMax then
      doneOut := true
      failOut := true
    else
      match serverHandleShellPacket (&r.io.pkt[0...<n]) r.pty.ptyOpen r.pty.ptyMasterFd
          (&mut r.pty.shellInBuf) (&mut r.scratch.bufA) (&mut r.scratch.bufB) with
      | err _ =>
        doneOut := true
        failOut := true
      | ok code =>
        if code == 1 then
          r.pty.remoteEof := true
        else if code == 2 then
          doneOut := true

/- Handle `revSock` readiness during `serverStepShellPoll`. -/
public mp def serverPollReadSock (r : &mut ServerRoot)
  (revSock : UInt64) (doneOut failOut : &mut Bool)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive
  ensures ServerRoot.Inv r' ∧ r'.phase = r.phase : Unit := do
  if !doneOut && (revSock &&& pollIn) != 0 then
    serverStepShellDrain (&mut r) (&mut doneOut) (&mut failOut)
  else if !doneOut && (revSock &&& (pollHup ||| pollErr)) != 0 then
    doneOut := true

/- Poll two descriptors, returning `true` on success or `false` on error. -/
public mp def serverPollTwoOk (fd0 ev0 fd1 ev1 timeout : UInt64) (rev0 rev1 : &mut UInt64)
  ensures True : Bool := do
  match pollTwo fd0 ev0 fd1 ev1 timeout (&mut rev0) (&mut rev1) with
  | ok _ => return true
  | err _ => return false

/- One `pollTwo` iteration between encrypted SSH TCP socket and PTY master fd. -/
public mp def serverStepShellPoll (r : &mut ServerRoot)
  (doneOut failOut : &mut Bool)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive
  ensures ServerRoot.Inv r' ∧ r'.phase = r.phase : Unit := do
  let mut done := false
  let mut fail := false
  let mut revSock : UInt64 := 0
  let mut revPty : UInt64 := 0
  if !serverPollTwoOk r.io.inp.fd pollIn r.pty.ptyMasterFd pollIn pollTimeoutMs (&mut revSock) (&mut revPty) then
    done := true
  serverPollReadPty (&mut r) revPty (&mut done)
  serverPollReadSock (&mut r) revSock (&mut done) (&mut fail)
  doneOut := done
  failOut := fail

/- Drain one buffered SSH packet during `.shellActive` and finish if `done`. -/
public mp def serverStepShellDrainAndFinish (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive ensures ServerRoot.Inv r' : Unit := do
  let mut done := false
  let mut fail := false
  serverStepShellDrain (&mut r) (&mut done) (&mut fail)
  if done then
    serverFinishShell (&mut r) fail

/- Poll socket and PTY during `.shellActive` and finish if `done`. -/
public mp def serverStepShellPollAndFinish (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive ensures ServerRoot.Inv r' : Unit := do
  let mut done := false
  let mut fail := false
  serverStepShellPoll (&mut r) (&mut done) (&mut fail)
  if done then
    serverFinishShell (&mut r) fail

/- Poll-based multiplexing step between encrypted SSH TCP socket and PTY master fd. -/
public mp def serverStepShell (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive ensures ServerRoot.Inv r' : Unit := do
  if !r.pty.ptyOpen then
    serverFinishShell (&mut r) true
  else if r.io.inp.pos < r.io.inp.len then
    serverStepShellDrainAndFinish (&mut r)
  else
    serverStepShellPollAndFinish (&mut r)

/- Inner helper for `serverSftpInit` in `.sftpReady`. -/
public mp def serverSftpInitInner (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .sftpReady ensures
  ServerRoot.Inv r' ∧ r'.phase = .sftpReady : Result Unit Unit := do
  return serverSftpInit r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
    (&mut r.scratch.bufA) (&mut r.scratch.bufB) (&mut r.scratch.bufC)

/- Inner helper for stdio `serverSftpClose` in `.sftpHandleOpen`. -/
public mp def serverSftpCloseInner (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .sftpHandleOpen ensures
  Spec.UserAuthWf r'.auth ∧ r'.auth.maxAttempts > 0 ∧ Sftp.Channel.Wf r'.chan ∧
  r'.cfg.rootLen ≤ 255 ∧ r'.tr.vcLen ≤ 64 ∧ r'.tr.vsLen ≤ 64 ∧ r'.tr.icLen ≤ 300 ∧
  r'.tr.isLen ≤ 300 ∧ r'.pty.ptyCmdLen ≤ 256 ∧ r'.phase = .sftpHandleOpen ∧
  (result = ok () → ServerRoot.Inv r') : Result Unit Unit := do
  return serverSftpClose r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
    (&mut r.sftp.handles) (&mut r.chan) (&mut r.scratch.bufA) (&mut r.scratch.bufB)
    (&mut r.scratch.bufC) r.sftp.handleSlot

/- Run one SFTP-phase step of the SSH/SFTP server reactor. -/
public mp def serverStepSftp (r : &mut ServerRoot) requires ServerRoot.Inv r ensures
  ServerRoot.Inv r' ∧
  (r.phase.rank < SessionPhase.authenticated.rank → Trace.Always PreAuthFsSafe events) :
  Unit := do
  match r.phase with
  | .channelOpen =>
    serverStepChannelOpen (&mut r)
  | .shellActive =>
    serverStepShell (&mut r)
  | .sftpReady =>
    match serverSftpInitInner (&mut r) with
    | err _ => serverFailReject (&mut r)
    | ok _ =>
      r.phase := .sftpOpen
  | .sftpOpen =>
    serverStepSftpOpen (&mut r)
  | .sftpHandleOpen =>
    match serverSftpCloseInner (&mut r) with
    | err _ => serverFailReject (&mut r)
    | ok _ => serverCloseClean (&mut r)
  | .closed => serverCloseClean (&mut r)
  | _ => serverFailReject (&mut r)

/- Close a file descriptor when `cond` is true, ignoring errors. -/
public mp def serverCloseFdIf (cond : Bool) (fd : UInt64) requires True ensures
  Trace.Always PreAuthFsSafe events : Unit := do
  if cond then
    match tryClose fd with
    | ok _ => return
    | err _ => return

/- Close TCP sockets (if `tcpMode`) and call `sysExit`. -/
public mp def serverCloseSocketsAndExit (tcpMode : Bool) (outFd listenFd : UInt64)
  (failed : Bool) requires True ensures Trace.Always PreAuthFsSafe events : Unit := do
  serverCloseFdIf tcpMode outFd
  serverCloseFdIf (tcpMode && listenFd != 0) listenFd
  let _ := sysExit (if failed then 1 else 0)
  return

/- Inner helper for TCP accept + banner exchange. -/
public mp def serverBannerInner (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .init ensures
  Spec.UserAuthWf r'.auth ∧ r'.auth.maxAttempts > 0 ∧ Sftp.Channel.Wf r'.chan ∧
  r'.cfg.rootLen ≤ 255 ∧ r'.tr.vcLen ≤ 64 ∧ r'.tr.vsLen ≤ 64 ∧ r'.tr.icLen ≤ 300 ∧
  r'.tr.isLen ≤ 300 ∧ r'.pty.ptyCmdLen ≤ 256 ∧ r'.pty.ptyOpen = false ∧ r'.phase = .init ∧
  r'.auth = r.auth ∧
  r'.cipher.active = false ∧ Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .bannerSent) : Result Unit Unit := do
  try? serverInitTcpAccept (&mut r)
  return serverStageBanner (&mut r)

/- Run `.init` banner exchange step of the SSH/SFTP server reactor. -/
public mp def serverStepBanner (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .init ensures
  ServerRoot.Inv r' ∧ Trace.Always PreAuthFsSafe events : Unit := do
  match serverBannerInner (&mut r) with
  | err _ => serverFailReject (&mut r)
  | ok _ => r.phase := .bannerExchanged

/- Run `.bannerExchanged` KEX step of the SSH/SFTP server reactor. -/
public mp def serverStepKex (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .bannerExchanged ensures
  ServerRoot.Inv r' ∧ Trace.Always PreAuthFsSafe events : Unit := do
  match serverStageKex (&mut r) with
  | err _ => serverFailReject (&mut r)
  | ok _ => r.phase := .userAuth

/- Inner helper for `.userAuth` stage. -/
public mp def serverStageAuthInner (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .userAuth ensures
  Spec.UserAuthWf r'.auth ∧ r'.auth.maxAttempts > 0 ∧ Sftp.Channel.Wf r'.chan ∧
  r'.cfg.rootLen ≤ 255 ∧ r'.tr.vcLen ≤ 64 ∧ r'.tr.vsLen ≤ 64 ∧ r'.tr.icLen ≤ 300 ∧
  r'.tr.isLen ≤ 300 ∧ r'.pty.ptyCmdLen ≤ 256 ∧ r'.pty.ptyOpen = false ∧ r'.phase = .userAuth ∧
  r'.cipher.active = true ∧ r'.tr.sessionId = r.tr.sessionId ∧
  r'.cfg.expectedUserPk = r.cfg.expectedUserPk ∧ Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .connected ∧ r'.auth.phase = .succeeded ∧
    ∃ (user service pkBlob sig64 : List UInt8),
      user.length ≤ 64 ∧ service.length ≤ 64 ∧ pkBlob.length ≤ 128 ∧ sig64.length = 64 ∧
      Ed25519.edVerifySpec r.cfg.expectedUserPk.toList
        (userAuthSignDataSpec r.tr.sessionId.toList user service pkBlob) sig64 = true) :
  Result Unit Unit := do
  return serverStageAuth r.outFd (&mut r.io) (&mut r.transport) (&mut r.auth) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec) (&r.tr.sessionId) (&r.cfg.expectedUserPk)
    (&mut r.scratch.signDataBuf) (&mut r.scratch.bufB)

/- Run `.userAuth` step of the SSH/SFTP server reactor. -/
public mp def serverStepUserAuth (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .userAuth ensures
  ServerRoot.Inv r' ∧ Trace.Always PreAuthFsSafe events : Unit := do
  match serverStageAuthInner (&mut r) with
  | err _ => serverFailReject (&mut r)
  | ok _ => r.phase := .authenticated

/- Inner helper for `.authenticated` channel open. -/
public mp def serverOpenChannelInner (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .authenticated ensures
  Spec.UserAuthWf r'.auth ∧ r'.auth.maxAttempts > 0 ∧ Sftp.Channel.Wf r'.chan ∧
  r'.cfg.rootLen ≤ 255 ∧ r'.tr.vcLen ≤ 64 ∧ r'.tr.vsLen ≤ 64 ∧ r'.tr.icLen ≤ 300 ∧
  r'.tr.isLen ≤ 300 ∧ r'.pty.ptyCmdLen ≤ 256 ∧ r'.phase = .authenticated ∧
  r'.transport = r.transport ∧ r'.cipher.active = true ∧ r'.auth = r.auth ∧
  r'.tr.sessionId = r.tr.sessionId ∧ r'.cfg.expectedUserPk = r.cfg.expectedUserPk ∧
  (result = ok () → r'.chan.phase.toNat = 1 ∧ r'.pty.ptyOpen = false) : Result Unit Unit := do
  return serverOpenChannel r.outFd (&mut r.io) (&mut r.chan) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec)

/- Run `.authenticated` channel open step of the SSH/SFTP server reactor. -/
public mp def serverStepAuthenticated (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .authenticated ensures ServerRoot.Inv r' : Unit := do
  match serverOpenChannelInner (&mut r) with
  | err _ => serverFailReject (&mut r)
  | ok _ => r.phase := .channelOpen

/- Run one step of the SSH/SFTP server reactor. -/
public mp def serverStep (r : &mut ServerRoot) requires ServerRoot.Inv r ensures
  ServerRoot.Inv r' ∧
  (r.phase.rank < SessionPhase.authenticated.rank → Trace.Always PreAuthFsSafe events) :
  Unit := do
  if r.closed then
    serverClosePtyIfOpen r.pty.ptyOpen r.pty.ptyMasterFd
    r.pty.ptyOpen := false
    serverCloseSocketsAndExit r.cfg.tcpMode r.outFd r.listenFd r.failed
    return
  match r.phase with
  | .init =>
    serverStepBanner (&mut r)
  | .bannerExchanged =>
    serverStepKex (&mut r)
  | .userAuth =>
    serverStepUserAuth (&mut r)
  | .authenticated =>
    serverStepAuthenticated (&mut r)
  | _ =>
    serverStepSftp (&mut r)

mp program sshServer units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args,
  Millipede.Lib.Crypto.Sha256, Millipede.Lib.Crypto.Field25519, Millipede.Lib.Crypto.Ed25519,
  Millipede.Lib.Crypto.MlKemNtt, Millipede.Lib.Crypto.MlKem,
  Millipede.Lib.Crypto.CtA,
  Millipede.Lib.Crypto.X25519, Millipede.Lib.Crypto.Poly1305,
  Millipede.Lib.Crypto.Aead,
  Millipede.Examples.Ssh.Base64, Millipede.Examples.Ssh.Transport, Millipede.Examples.Ssh.KexAuth,
  Millipede.Examples.Ssh.Channel, Millipede.Examples.Ssh.Keys, Millipede.Examples.Ssh.Sftp,
  Millipede.Examples.Ssh.AeadCipher, Millipede.Examples.Ssh.Crypto,
  Millipede.Examples.Ssh.UserAuthCrypto, Millipede.Examples.Ssh.Session](root :
  ServerRoot) init serverInit step serverStep invariant ServerRoot.Inv

end Millipede.Examples.Ssh.Server

mp unit
