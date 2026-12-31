module

public import Millipede.Examples.Ssh.SshWire

/-!
# SSH Server State Types, Invariants, and Cleanup Helpers

This module defines the `ServerRoot` reactor state, its frozen configuration (`ServerConfig`),
guarded secret storage (`ServerSecret`), handshake transcript and scratch sub-structs, abstract
protocol model (`SshServerModel`), coupled invariant (`ServerRoot.Inv`), and shared cleanup and
zeroization routines used by `ServerArgs`, `ServerHandshake`, `ServerSftp`, `ServerPty`, and
`SshServer`.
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
open Millipede.Examples.Ssh.SshWire

/-- Default PTY width in columns when `pty-req` or `window-change` specifies `0`. -/
public abbrev ptyDefaultCols : UInt64 := 80

/-- Default PTY height in rows when `pty-req` or `window-change` specifies `0`. -/
public abbrev ptyDefaultRows : UInt64 := 24

/-- Poll timeout in milliseconds for PTY/socket multiplexing. -/
public abbrev pollTimeoutMs : UInt64 := 50

/-- Capacity in bytes of the incoming SFTP byte-stream reassembly buffer. -/
public abbrev sftpRxBufCap : usize := 8192

/-- Trace predicate excluding all filesystem externs (`mp_open`, `mp_open_beneath`, `mp_lstat_path`,
`mp_lstat_beneath`, `mp_mkdirat`, `mp_mkdir_beneath`, `mp_unlinkat`, `mp_unlink_beneath`,
`mp_renameat`, `mp_rename_beneath`, `mp_pread`, `mp_pwrite`, `mp_getdents64`). -/
@[expose]
public def PreAuthFsSafe (e : Event) : Prop :=
  e.call.name ≠ .cfn "mp_open" ∧
  e.call.name ≠ .cfn "mp_open_beneath" ∧
  e.call.name ≠ .cfn "mp_lstat_path" ∧
  e.call.name ≠ .cfn "mp_lstat_beneath" ∧
  e.call.name ≠ .cfn "mp_mkdirat" ∧
  e.call.name ≠ .cfn "mp_mkdir_beneath" ∧
  e.call.name ≠ .cfn "mp_unlinkat" ∧
  e.call.name ≠ .cfn "mp_unlink_beneath" ∧
  e.call.name ≠ .cfn "mp_renameat" ∧
  e.call.name ≠ .cfn "mp_rename_beneath" ∧
  e.call.name ≠ .cfn "mp_pread" ∧
  e.call.name ≠ .cfn "mp_pwrite" ∧
  e.call.name ≠ .cfn "mp_getdents64"

/-- Trace predicate excluding all five unjailed path-based filesystem externs (`mp_open`,
`mp_lstat_path`, `mp_mkdirat`, `mp_unlinkat`, `mp_renameat`), permitting only kernel-enforced
`*_beneath` operations, handle-fd syscalls (`pread`, `pwrite`, `getdents64`), and non-FS events. -/
@[expose]
public def JailedFsEvent (e : Event) : Prop :=
  e.call.name ≠ .cfn "mp_open" ∧
  e.call.name ≠ .cfn "mp_lstat_path" ∧
  e.call.name ≠ .cfn "mp_mkdirat" ∧
  e.call.name ≠ .cfn "mp_unlinkat" ∧
  e.call.name ≠ .cfn "mp_renameat"

/-- Every `PreAuthFsSafe` event is also `JailedFsEvent`. -/
@[grind ->]
public theorem jailedFsEvent_of_preAuthFsSafe (e : Event) (h : PreAuthFsSafe e) :
    JailedFsEvent e := by
  grind [PreAuthFsSafe, JailedFsEvent]

/-- Every `Trace.Always PreAuthFsSafe` trace is also `Trace.Always JailedFsEvent`. -/
@[grind ->]
public theorem trace_always_jailedFsEvent_of_preAuthFsSafe (w : List Event)
    (h : Trace.Always PreAuthFsSafe w) :
    Trace.Always JailedFsEvent w :=
  Trace.Always.mono h jailedFsEvent_of_preAuthFsSafe

/-- Every raw Linux syscall event satisfies `JailedFsEvent`. -/
@[grind →]
public theorem jailedFsEvent_of_syscall (n : Nat) (e : Event) (h : e.call.name = .syscall n) :
    JailedFsEvent e := by
  simp [JailedFsEvent, h]

/-- Every `*_beneath` or `mp_fstat_size` filesystem extern satisfies `JailedFsEvent`. -/
@[grind →]
public theorem jailedFsEvent_of_beneath (e : Event)
    (h : e.call.name = .cfn "mp_open_beneath" ∨ e.call.name = .cfn "mp_lstat_beneath" ∨
      e.call.name = .cfn "mp_mkdir_beneath" ∨ e.call.name = .cfn "mp_unlink_beneath" ∨
      e.call.name = .cfn "mp_rename_beneath" ∨ e.call.name = .cfn "mp_fstat_size") :
    JailedFsEvent e := by
  rcases h with h | h | h | h | h | h <;> simp [JailedFsEvent, h]

/-- Predicate recognizing `mp_open` exclusively on the PTY master (`/dev/ptmx`) or slave
(`/dev/pts/<N>`) device paths during interactive shell/exec spawn. -/
@[expose]
public def OpensPtyDevice (e : Event) : Prop :=
  e.call.name = .cfn "mp_open" ∧
    (e.call.bytesIn = Sys.devPtmxPath ∨ e.call.bytesIn.take 9 = Sys.devPtsPrefix)

/-- Trace predicate permitting jailed `*_beneath` filesystem operations, handle-fd syscalls,
non-FS syscalls, and PTY device opens (`/dev/ptmx`, `/dev/pts/<N>`), while strictly forbidding
`mp_lstat_path`, `mp_mkdirat`, `mp_unlinkat`, `mp_renameat`, and every non-PTY `mp_open`. -/
@[expose]
public def JailedFsOrPtyEvent (e : Event) : Prop :=
  JailedFsEvent e ∨ OpensPtyDevice e

/-- Every `JailedFsEvent` is also `JailedFsOrPtyEvent`. -/
@[grind ->]
public theorem jailedFsOrPtyEvent_of_jailedFsEvent (e : Event) (h : JailedFsEvent e) :
    JailedFsOrPtyEvent e :=
  Or.inl h

/-- Every `Trace.Always JailedFsEvent` trace is also `Trace.Always JailedFsOrPtyEvent`. -/
@[grind ->]
public theorem trace_always_jailedFsOrPtyEvent_of_jailedFsEvent (w : List Event)
    (h : Trace.Always JailedFsEvent w) :
    Trace.Always JailedFsOrPtyEvent w :=
  Trace.Always.mono h jailedFsOrPtyEvent_of_jailedFsEvent

/-- Every `Trace.Always PreAuthFsSafe` trace is also `Trace.Always JailedFsOrPtyEvent`. -/
@[grind ->]
public theorem trace_always_jailedFsOrPtyEvent_of_preAuthFsSafe (w : List Event)
    (h : Trace.Always PreAuthFsSafe w) :
    Trace.Always JailedFsOrPtyEvent w :=
  trace_always_jailedFsOrPtyEvent_of_jailedFsEvent w
    (trace_always_jailedFsEvent_of_preAuthFsSafe w h)

/-- Every `Sys.PtySpawnEvent` satisfies `JailedFsOrPtyEvent`. -/
@[grind ->]
public theorem jailedFsOrPtyEvent_of_ptySpawnEvent (e : Event) (h : Sys.PtySpawnEvent e) :
    JailedFsOrPtyEvent e := by
  rcases h with hopen | h | h | h | h | h | h | h | h
  · exact Or.inr hopen
  all_goals exact Or.inl (by simp [JailedFsEvent, h])

/-- Every `Trace.Always Sys.PtySpawnEvent` trace satisfies `Trace.Always JailedFsOrPtyEvent`. -/
@[grind ->]
public theorem trace_always_jailedFsOrPtyEvent_of_ptySpawnEvent (w : List Event)
    (h : Trace.Always Sys.PtySpawnEvent w) :
    Trace.Always JailedFsOrPtyEvent w :=
  Trace.Always.mono h jailedFsOrPtyEvent_of_ptySpawnEvent

/-- Non-FS process/TTY control externs (`mp_ioctl`, `mp_poll`, `mp_wait4`, `mp_nonblock`) satisfy
`PreAuthFsSafe`. -/
@[grind →]
public theorem preAuthFsSafe_of_ctrl_cfn (e : Event)
    (h : e.call.name = .cfn "mp_ioctl" ∨ e.call.name = .cfn "mp_poll" ∨
      e.call.name = .cfn "mp_wait4" ∨ e.call.name = .cfn "mp_nonblock") :
    PreAuthFsSafe e := by
  rcases h with h | h | h | h <;> simp [PreAuthFsSafe, h]

/-- Every `mp_ioctl` trace satisfies `Trace.Always PreAuthFsSafe`. -/
@[grind →]
public theorem trace_always_preAuthFsSafe_of_ioctl (w : List Event)
    (h : Trace.Always (fun e => e.call.name = .cfn "mp_ioctl") w) :
    Trace.Always PreAuthFsSafe w :=
  Trace.Always.mono h fun e he => preAuthFsSafe_of_ctrl_cfn e (Or.inl he)

/-- Immutable server configuration loaded at `serverInit` and frozen thereafter. This is data. -/
public structure ServerConfig where
  /-- Whether to listen on TCP (`127.0.0.1:<listenPort>`) instead of stdio. -/
  tcpMode : Bool
  /-- TCP listen port when `tcpMode` is true. -/
  listenPort : UInt64
  /-- Whether a jailed SFTP root directory is configured. -/
  hasRoot : Bool
  /-- SFTP root directory path bytes. -/
  rootPath : Arr UInt8 256
  /-- Length of `rootPath` (at most 255). -/
  rootLen : UInt64
  /-- Whether host and authorized user keys were loaded or enabled via `--test-keys`. -/
  keysLoaded : Bool
  /-- Whether `--test-keys` was passed on the command line. -/
  testKeys : Bool
  /-- 32-byte Ed25519 host public key (frozen after `serverInit`). -/
  hostPk : Arr UInt8 32
  /-- 32-byte authorized client Ed25519 public key (frozen after `serverInit`). -/
  expectedUserPk : Arr UInt8 32
  deriving Data

/-- Guard transition relation for `ServerConfig`. -/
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

/-- Initial `Sftp.Channel` value satisfies `Sftp.Channel.Wf`.
Unfolds `Sftp.Channel.Wf` and `sessionChannelMaxPkt`. -/
@[grind =]
public theorem channel_wf_init :
    Sftp.Channel.Wf
      (Sftp.Channel.mk 0 0 0 sessionChannelInitWin 0 sessionChannelMaxPkt false false) = True := by
  simp [Sftp.Channel.Wf, sessionChannelMaxPkt, Sftp.sshMaxPacket]

/-- Initial `UserAuthState` value satisfies `Spec.UserAuthWf`.
Unfolds `Spec.UserAuthWf` and `sessionAuthMaxAttempts`. -/
@[grind =]
public theorem user_auth_wf_init :
    Spec.UserAuthWf
      { phase := AuthPhase.ready
        attempts := 0
        maxAttempts := sessionAuthMaxAttempts
        allowNone := false } = True := by
  simp [Spec.UserAuthWf, sessionAuthMaxAttempts]

/-- Any raw Linux syscall event satisfies `PreAuthFsSafe`.
Unfolds `PreAuthFsSafe` on a `.syscall n` call name. -/
@[grind →]
public theorem preAuthFsSafe_of_syscall (n : Nat) (e : Event) (h : e.call.name = .syscall n) :
    PreAuthFsSafe e := by
  simp [PreAuthFsSafe, h]

/-- A trace consisting solely of calls to syscall `n` satisfies `Trace.Always PreAuthFsSafe`.
Applies `Trace.Always.mono` pointwise. -/
@[grind ->]
public theorem trace_always_preAuthFsSafe_of_syscall (n : Nat) (w : List Event)
    (h : Trace.Always (Trace.Calls (.syscall n)) w) :
    Trace.Always PreAuthFsSafe w := by
  refine Trace.Always.mono h fun _ he => ?_
  simp [Trace.Calls] at he
  simp [PreAuthFsSafe, he]

/-- A trace consisting solely of `IsSyscallEvent` entries satisfies `Trace.Always PreAuthFsSafe`.
Splits each disjunct of `IsSyscallEvent` and simplifies `PreAuthFsSafe`. -/
@[grind ->]
public theorem trace_always_preAuthFsSafe_of_isSyscall (w : List Event)
    (h : Trace.Always IsSyscallEvent w) :
    Trace.Always PreAuthFsSafe w := by
  refine Trace.Always.mono h fun _ he => ?_
  rcases he with ⟨n, hn⟩ | hn | hn
  · simp [PreAuthFsSafe, hn]
  · simp [PreAuthFsSafe, hn]
  · simp [PreAuthFsSafe, hn]

/-- Every `Trace.Calls (.syscall n)` trace satisfies `Trace.Always JailedFsEvent`. -/
@[grind ->]
public theorem trace_always_jailedFsEvent_of_syscall (n : Nat) (w : List Event)
    (h : Trace.Always (Trace.Calls (.syscall n)) w) :
    Trace.Always JailedFsEvent w :=
  trace_always_jailedFsEvent_of_preAuthFsSafe w (trace_always_preAuthFsSafe_of_syscall n w h)

/-- Every `IsSyscallEvent` trace satisfies `Trace.Always JailedFsEvent`. -/
@[grind ->]
public theorem trace_always_jailedFsEvent_of_isSyscall (w : List Event)
    (h : Trace.Always IsSyscallEvent w) :
    Trace.Always JailedFsEvent w :=
  trace_always_jailedFsEvent_of_preAuthFsSafe w (trace_always_preAuthFsSafe_of_isSyscall w h)

/-- Long-term host secret key material (zeroized on close or error). This is data. -/
public structure ServerSecret where
  /-- 32-byte Ed25519 host secret seed (zeroized on close or error). -/
  hostSk : Arr (Secret UInt8) 32
  deriving Data

/-- SSH handshake transcript, session identifier, and `strict-kex` negotiation flags. This is data. -/
public structure ServerTranscript where
  /-- 32-byte session identifier `H`. -/
  sessionId : Arr UInt8 32
  /-- Client banner `V_C` (without CR/LF, up to 253 bytes). -/
  vcBuf : Arr UInt8 256
  /-- Length of `vcBuf`. -/
  vcLen : usize
  /-- Server banner `V_S` (without CR/LF, up to 253 bytes). -/
  vsBuf : Arr UInt8 256
  /-- Length of `vsBuf`. -/
  vsLen : usize
  /-- Client `KEXINIT` payload `I_C` (up to 2048 bytes for OpenSSH 10.0). -/
  icBuf : Arr UInt8 2048
  /-- Length of `icBuf`. -/
  icLen : usize
  /-- Server `KEXINIT` payload `I_S` (up to 512 bytes). -/
  isBuf : Arr UInt8 512
  /-- Length of `isBuf`. -/
  isLen : usize
  /-- Whether OpenSSH `strict-kex` was negotiated. -/
  strictKex : Bool
  /-- Whether client's `first_kex_packet_follows` guess matched. -/
  kexGuessOk : Bool
  deriving Data

/-- Key-exchange scratch buffers (public wire/transcript staging). This is data. -/
public structure ServerKexBufs where
  /-- ML-KEM-768 encapsulation key scratch. -/
  ekBuf : Arr UInt8 1184
  /-- ML-KEM-768 ciphertext scratch. -/
  ctBuf : Arr UInt8 1088
  /-- Hybrid client ephemeral public key `Q_C`. -/
  qcBuf : Arr UInt8 1216
  /-- Hybrid server ephemeral public key `Q_S`. -/
  qsBuf : Arr UInt8 1120
  /-- KEX reply output buffer. -/
  kexOutBuf : Arr UInt8 1920
  /-- 6144-byte scratch backing exchange hash transcript. -/
  trPub : Arr UInt8 6144
  /-- CSPRNG scratch buffer. -/
  randBuf : Arr UInt8 96
  deriving Data

/-- General-purpose command-line, key-parsing, and framing scratch buffers. This is data. -/
public structure ServerScratchBufs where
  /-- 256-byte scratch buffer A. -/
  bufA : Arr UInt8 256
  /-- 256-byte scratch buffer B. -/
  bufB : Arr UInt8 256
  /-- 256-byte scratch buffer C. -/
  bufC : Arr UInt8 sessionBannerMax
  /-- 4096-byte `/proc/self/cmdline` buffer. -/
  cmdBuf : Arr UInt8 4096
  /-- OpenSSH key-file decoding scratch buffers. -/
  keyScratch : KeyFileScratch
  /-- User-auth signature input scratch. -/
  signDataBuf : Arr UInt8 512
  deriving Data

/-- Jailed SFTP handle table, OS file descriptors, root directory fd, and SFTP packet buffers.
This is data. -/
public structure ServerSftpState where
  /-- SFTP open handle table. -/
  handles : Sftp.HandleTable
  /-- OS file descriptors corresponding to `handles` slots. -/
  handleFds : Arr UInt64 16
  /-- Active SFTP handle slot. -/
  handleSlot : UInt32
  /-- Opened `--root` directory fd for `tryOpenBeneath` confinement. -/
  rootFd : UInt64
  /-- 1024-byte SFTP incoming payload buffer. -/
  sftpBuf : Arr UInt8 1024
  /-- 1024-byte SFTP outgoing payload buffer. -/
  sftpOutBuf : Arr UInt8 1024
  /-- 8192-byte incoming SFTP byte-stream reassembly buffer. -/
  rxBuf : Arr UInt8 sftpRxBufCap
  /-- Number of unread bytes buffered in `rxBuf[0..<rxLen]`. -/
  rxLen : UInt64
  /-- Received `SSH_MSG_CHANNEL_DATA` bytes since the last `WINDOW_ADJUST`. -/
  winConsumed : UInt32
  /-- Whether peer sent `SSH_MSG_CHANNEL_EOF` on the SFTP channel. -/
  remoteEof : Bool
  /-- Whether peer sent `SSH_MSG_CHANNEL_CLOSE` on the SFTP channel. -/
  remoteClose : Bool
  deriving Data

/-- Scalar PTY process and geometry state (no `usize` or array fields). This is data. -/
public structure PtyProcState where
  /-- Whether a PTY master descriptor is currently open. -/
  ptyOpen : Bool
  /-- PTY master file descriptor. -/
  ptyMasterFd : UInt64
  /-- Spawned child shell PID. -/
  childPid : UInt64
  /-- Whether `pty-req` was received. -/
  hasPty : Bool
  /-- PTY terminal rows. -/
  ptyRows : UInt64
  /-- PTY terminal columns. -/
  ptyCols : UInt64
  deriving Data

/-- PTY/shell/exec channel state and multiplexing buffers. This is data. -/
public structure ServerPtyState where
  /-- Scalar PTY process and window-size state. -/
  proc : PtyProcState
  /-- `exec` command bytes (empty for interactive `shell`). -/
  ptyCmd : Arr UInt8 256
  /-- Length of `ptyCmd`. -/
  ptyCmdLen : usize
  /-- `/dev/pts/<N>` scratch buffer. -/
  ptsNameBuf : Arr UInt8 32
  /-- 512-byte terminal modes / secondary channel-request string buffer. -/
  modesBuf : Arr UInt8 512
  /-- PTY/shell outgoing packet staging buffer. -/
  shellOutBuf : Arr UInt8 sessionPayloadMax
  /-- PTY/shell incoming data buffer. -/
  shellInBuf : Arr UInt8 sessionPayloadMax
  /-- Whether `SSH_MSG_CHANNEL_EOF` was received from peer. -/
  remoteEof : Bool
  /-- Whether `SSH_MSG_CHANNEL_EOF` was sent to peer. -/
  localEof : Bool
  /-- Whether `SSH_MSG_CHANNEL_CLOSE` was received from peer. -/
  remoteClose : Bool
  deriving Data

/-- Mutable state of the SSH/SFTP server reactor. This is data. -/
public structure ServerRoot where
  /-- Frozen server configuration. -/
  cfg : ServerConfig
  /-- Whether the reactor has finished and is ready to exit. -/
  closed : Bool
  /-- Whether the session ended with an error or auth rejection. -/
  failed : Bool
  /-- Current session phase. -/
  phase : SessionPhase
  /-- Transport state and sequence numbers. -/
  transport : TransportSession
  /-- User authentication state. -/
  auth : UserAuthState
  /-- SFTP channel state. -/
  chan : Sftp.Channel
  /-- Listening socket file descriptor in TCP mode. -/
  listenFd : UInt64
  /-- Transport output fd, buffered `IoStream`, and AEAD `CipherState`. -/
  pipe : PacketPipe
  /-- Guarded AEAD keys and secret plaintext wire staging buffer. -/
  pipeSec : PacketSec
  /-- Guarded long-term Ed25519 host secret key. -/
  sec : ServerSecret
  /-- Handshake transcript and strict-kex flags. -/
  tr : ServerTranscript
  /-- Key-exchange scratch buffers. -/
  kex : ServerKexBufs
  /-- Command-line and framing scratch buffers. -/
  scratch : ServerScratchBufs
  /-- Jailed SFTP handle and directory-fd state. -/
  sftp : ServerSftpState
  /-- PTY shell/exec state. -/
  pty : ServerPtyState
  deriving Data

mp guard ServerRoot

/-- Projection accessor for `r.pipe.cipher` preserving compatibility with downstream theorems. -/
public abbrev ServerRoot.cipher (r : ServerRoot) : CipherState :=
  r.pipe.cipher

/-- Level-1 abstract protocol model of `ServerRoot`, isolating protocol state from
concrete scratch-buffer layouts. This is proof-only data. -/
public structure SshServerModel where
  /-- Current session phase. -/
  phase : SessionPhase
  /-- Whether the reactor has closed. -/
  closed : Bool
  /-- Whether the session terminated with an error. -/
  failed : Bool
  /-- Transport protocol state. -/
  transportState : TransportState
  /-- Whether post-`NEWKEYS` AEAD framing is active. -/
  cipherActive : Bool
  /-- Current rekey epoch counter. -/
  cipherEpoch : UInt64
  /-- Outgoing packet sequence number. -/
  seqSend : UInt64
  /-- Incoming packet sequence number. -/
  seqRecv : UInt64
  /-- User authentication state machine. -/
  auth : UserAuthState
  /-- Active session channel state. -/
  chan : Sftp.Channel
  /-- Whether a PTY master descriptor is currently open. -/
  ptyOpen : Bool
  /-- Byte length of the configured jailed SFTP root path. -/
  rootLen : Nat
  /-- Whether server identity and authorized keys were loaded. -/
  keysLoaded : Bool
  /-- Recorded client version banner `V_C`. -/
  vc : List UInt8
  /-- Recorded server version banner `V_S`. -/
  vs : List UInt8
  /-- Recorded client `KEXINIT` payload `I_C`. -/
  ic : List UInt8
  /-- Recorded server `KEXINIT` payload `I_S`. -/
  is : List UInt8
  /-- 32-byte exchange hash / session identifier `H`. -/
  sessionId : List UInt8
  /-- 32-byte Ed25519 host public key. -/
  hostPk : List UInt8
  /-- 32-byte authorized client Ed25519 public key. -/
  expectedUserPk : List UInt8

/-- Project concrete `ServerRoot` onto its abstract `SshServerModel`. -/
public abbrev ServerRoot.model (r : ServerRoot) : SshServerModel :=
  { phase := r.phase
    closed := r.closed
    failed := r.failed
    transportState := r.transport.state
    cipherActive := r.pipe.cipher.active
    cipherEpoch := r.pipe.cipher.epoch
    seqSend := r.pipe.cipher.sendSeq
    seqRecv := r.pipe.cipher.recvSeq
    auth := r.auth
    chan := r.chan
    ptyOpen := r.pty.proc.ptyOpen
    rootLen := r.cfg.rootLen.toNat
    keysLoaded := r.cfg.keysLoaded
    vc := r.tr.vcBuf.toList.take r.tr.vcLen
    vs := r.tr.vsBuf.toList.take r.tr.vsLen
    ic := r.tr.icBuf.toList.take r.tr.icLen
    is := r.tr.isBuf.toList.take r.tr.isLen
    sessionId := r.tr.sessionId.toList
    hostPk := r.cfg.hostPk.toList
    expectedUserPk := r.cfg.expectedUserPk.toList }

/-- Session-bound Ed25519 user-authentication witness over `sessionId`. -/
@[expose, grind =]
public def AuthBinding (expectedUserPk sessionId : List UInt8) : Prop :=
  ∃ (user service pkBlob sig64 : List UInt8),
    user.length ≤ 64 ∧ service.length ≤ 64 ∧ pkBlob.length ≤ 128 ∧ sig64.length = 64 ∧
    Ed25519.edVerifySpec expectedUserPk
      (userAuthSignDataSpec sessionId user service pkBlob) sig64 = true

/-- Concrete buffer-length well-formedness on `ServerRoot`. This is proof-only evidence. -/
public structure ServerRoot.BufWf (r : ServerRoot) : Prop where
  /-- SFTP root path length fits in 255 bytes. -/
  rootLenLe : r.cfg.rootLen ≤ 255
  /-- Client banner length fits in 256 bytes. -/
  vcLenLe : r.tr.vcLen ≤ 256
  /-- Server banner length fits in 256 bytes. -/
  vsLenLe : r.tr.vsLen ≤ 256
  /-- Client `KEXINIT` payload length fits in 2048 bytes. -/
  icLenLe : r.tr.icLen ≤ 2048
  /-- Server `KEXINIT` payload length fits in 512 bytes. -/
  isLenLe : r.tr.isLen ≤ 512
  /-- PTY `exec` command length fits in 256 bytes. -/
  ptyCmdLenLe : r.pty.ptyCmdLen ≤ 256

/-- Unfolding equivalence for `ServerRoot.BufWf` used by `mp.autoProve`. -/
@[grind =]
public theorem ServerRoot.BufWf.iff (r : ServerRoot) :
    r.BufWf ↔
      r.cfg.rootLen ≤ 255 ∧ r.tr.vcLen ≤ 256 ∧ r.tr.vsLen ≤ 256 ∧
      r.tr.icLen ≤ 2048 ∧ r.tr.isLen ≤ 512 ∧ r.pty.ptyCmdLen ≤ 256 := by
  constructor
  · intro h
    cases h
    grind
  · intro h
    constructor <;> grind

/-- Active post-auth phase predicate (`≥ .authenticated`, neither `.rejected` nor `.closed`). -/
@[expose, grind =]
public def IsActivePostAuth (p : SessionPhase) : Prop :=
  p.rank ≥ SessionPhase.authenticated.rank ∧ p ≠ .rejected ∧ p ≠ .closed

/-- Active SFTP phase predicate (`≥ .sftpReady`, neither `.rejected` nor `.closed`). -/
@[expose, grind =]
public def IsActiveSftpPhase (p : SessionPhase) : Prop :=
  p.rank ≥ SessionPhase.sftpReady.rank ∧ p ≠ .rejected ∧ p ≠ .closed

/-- Protocol-level invariant on the abstract `SshServerModel` (independent of concrete buffer
layouts), including `A2` session-bound Ed25519 user-authentication binding. This is proof-only
evidence. -/
public structure SshServerModel.Inv (m : SshServerModel) : Prop where
  /-- User-authentication state machine is well-formed. -/
  authWf : Spec.UserAuthWf m.auth
  /-- Positive retry limit on authentication attempts. -/
  maxAttemptsPos : 0 < m.auth.maxAttempts
  /-- Active session channel state is well-formed. -/
  chanWf : Sftp.Channel.Wf m.chan
  /-- A PTY master descriptor can only be open in `.shellActive`. -/
  ptyOnlyInShell : m.ptyOpen = true → m.phase = .shellActive
  /-- `.init` starts with `.init` transport state. -/
  initTransport : m.phase = .init → m.transportState = .init
  /-- `.init` starts with inactive AEAD cipher. -/
  initCipher : m.phase = .init → m.cipherActive = false
  /-- `.bannerExchanged` has `.bannerSent` transport state. -/
  bannerTransport : m.phase = .bannerExchanged → m.transportState = .bannerSent
  /-- `.bannerExchanged` has inactive AEAD cipher. -/
  bannerCipher : m.phase = .bannerExchanged → m.cipherActive = false
  /-- `.userAuth` has `.userAuth` transport state. -/
  userAuthTransport : m.phase = .userAuth → m.transportState = .userAuth
  /-- `.userAuth` has active AEAD cipher. -/
  userAuthCipher : m.phase = .userAuth → m.cipherActive = true
  /-- Pre-auth phases never mark user authentication as succeeded. -/
  preAuthNotSucceeded : m.phase.rank < SessionPhase.authenticated.rank → m.auth.phase ≠ .succeeded
  /-- Active post-auth phases have `.succeeded` user authentication. -/
  postAuthSucceeded : IsActivePostAuth m.phase → m.auth.phase = .succeeded
  /-- Active post-auth phases have `.connected` transport state. -/
  postAuthTransport : IsActivePostAuth m.phase → m.transportState = .connected
  /-- Active post-auth phases have active AEAD cipher. -/
  postAuthCipher : IsActivePostAuth m.phase → m.cipherActive = true
  /-- Active post-auth phases carry a verified session-bound Ed25519 signature (`AuthBinding`). -/
  postAuthBinding : IsActivePostAuth m.phase → AuthBinding m.expectedUserPk m.sessionId
  /-- `.channelOpen` requires channel phase 1 (confirmed open). -/
  channelOpenPhase : m.phase = .channelOpen → m.chan.phase.toNat = 1
  /-- Active SFTP phases require channel phase ≥ 2. -/
  sftpReadyPhase : IsActiveSftpPhase m.phase → m.chan.phase.toNat ≥ 2

/-- Unfolding equivalence for `SshServerModel.Inv` used by `mp.autoProve`. -/
@[grind =]
public theorem SshServerModel.Inv.iff (m : SshServerModel) :
    m.Inv ↔
      Spec.UserAuthWf m.auth ∧ 0 < m.auth.maxAttempts ∧ Sftp.Channel.Wf m.chan ∧
      (m.ptyOpen = true → m.phase = .shellActive) ∧
      (m.phase = .init → m.transportState = .init ∧ m.cipherActive = false) ∧
      (m.phase = .bannerExchanged → m.transportState = .bannerSent ∧ m.cipherActive = false) ∧
      (m.phase = .userAuth → m.transportState = .userAuth ∧ m.cipherActive = true) ∧
      (m.phase.rank < SessionPhase.authenticated.rank → m.auth.phase ≠ .succeeded) ∧
      (m.phase.rank ≥ SessionPhase.authenticated.rank ∧ m.phase ≠ .rejected ∧ m.phase ≠ .closed →
        m.auth.phase = .succeeded ∧ m.transportState = .connected ∧ m.cipherActive = true ∧
        AuthBinding m.expectedUserPk m.sessionId) ∧
      (m.phase = .channelOpen → m.chan.phase.toNat = 1) ∧
      (m.phase.rank ≥ SessionPhase.sftpReady.rank ∧ m.phase ≠ .rejected ∧ m.phase ≠ .closed →
        m.chan.phase.toNat ≥ 2) := by
  constructor
  · intro h
    cases h
    grind
  · intro h
    constructor <;> grind

/-- Permitted single-step phase transitions for `serverStep`. -/
@[expose, grind =]
public def ServerPhaseStep (p p' : SessionPhase) : Prop :=
  match p with
  | .init => p' = .init ∨ p' = .bannerExchanged ∨ p' = .rejected
  | .bannerExchanged => p' = .bannerExchanged ∨ p' = .userAuth ∨ p' = .rejected
  | .kexInit => p' = .kexInit ∨ p' = .rejected
  | .kexDone => p' = .kexDone ∨ p' = .rejected
  | .newKeys => p' = .newKeys ∨ p' = .rejected
  | .userAuth => p' = .userAuth ∨ p' = .authenticated ∨ p' = .rejected
  | .authenticated => p' = .authenticated ∨ p' = .channelOpen ∨ p' = .rejected
  | .channelOpen => p' = .channelOpen ∨ p' = .sftpReady ∨ p' = .shellActive ∨ p' = .rejected
  | .shellActive => p' = .shellActive ∨ p' = .closed ∨ p' = .rejected
  | .sftpReady => p' = .sftpReady ∨ p' = .sftpOpen ∨ p' = .rejected
  | .sftpOpen => p' = .sftpOpen ∨ p' = .sftpHandleOpen ∨ p' = .closed ∨ p' = .rejected
  | .sftpHandleOpen => p' = .sftpHandleOpen ∨ p' = .closed ∨ p' = .rejected
  | .closed => p' = .closed
  | .rejected => p' = .rejected

/-- Permitted single-step phase transitions for `serverStepSftp`. -/
@[expose, grind =]
public def ServerSftpPhaseStep (p p' : SessionPhase) : Prop :=
  match p with
  | .channelOpen => p' = .channelOpen ∨ p' = .sftpReady ∨ p' = .shellActive ∨ p' = .rejected
  | .shellActive => p' = .shellActive ∨ p' = .closed ∨ p' = .rejected
  | .sftpReady => p' = .sftpOpen ∨ p' = .rejected
  | .sftpOpen => p' = .sftpOpen ∨ p' = .sftpHandleOpen ∨ p' = .closed ∨ p' = .rejected
  | .sftpHandleOpen => p' = .closed ∨ p' = .rejected
  | .closed => p' = .closed
  | .rejected => p' = .rejected
  | _ => p' = .rejected

/-- Frame preservation and closed-state stability across one `serverStep`. This is proof-only
evidence. -/
public structure ServerStepFrame (r r' : ServerRoot) (events : List Event) : Prop where
  /-- Server configuration loaded at `serverInit` is frozen across every step. -/
  cfgEq : r'.cfg = r.cfg
  /-- Once closed, the reactor stays closed. -/
  closedStaysClosed : r.closed = true → r'.closed = true
  /-- Once closed, the reactor stays in its terminal phase. -/
  closedStaysPhase : r.closed = true → r'.phase = r.phase
  /-- A closed reactor emits only `PreAuthFsSafe` cleanup/exit events. -/
  closedFsSafe : r.closed = true → Trace.Always PreAuthFsSafe events

/-- Unfolding equivalence for `ServerStepFrame` used by `mp.autoProve`. -/
@[grind =]
public theorem ServerStepFrame.iff (r r' : ServerRoot) (events : List Event) :
    ServerStepFrame r r' events ↔
      r'.cfg = r.cfg ∧
      (r.closed = true → r'.closed = true ∧ r'.phase = r.phase ∧ Trace.Always PreAuthFsSafe events) := by
  constructor
  · intro h
    cases h
    grind
  · intro h
    constructor <;> grind

/-- Per-step filesystem confinement obligations for `serverStep` / `serverStepSftp`. This is
proof-only evidence. -/
public structure ServerStepFsSafe (r : ServerRoot) (events : List Event) : Prop where
  /-- Pre-auth, `.authenticated`, `.shellActive`, `.rejected`, and `.closed` steps emit only
  `PreAuthFsSafe` events (excluding all 13 FS externs). -/
  preAuthAndShell :
    r.phase.rank < SessionPhase.authenticated.rank ∨ r.phase = .authenticated ∨
      r.phase = .shellActive ∨ r.phase = .rejected ∨ r.phase = .closed →
      Trace.Always PreAuthFsSafe events
  /-- Whenever `--root` is active and not spawning a PTY in `.channelOpen`, every event satisfies
  `JailedFsEvent` (excluding all 5 unjailed path-based FS externs). -/
  jailedNonChannel :
    r.cfg.hasRoot = true → r.phase ≠ .channelOpen → Trace.Always JailedFsEvent events
  /-- Whenever `--root` is active, EVERY step across ALL 14 phases emits only
  `JailedFsOrPtyEvent` events. -/
  jailedOrPtyAll :
    r.cfg.hasRoot = true → Trace.Always JailedFsOrPtyEvent events

/-- Unfolding equivalence for `ServerStepFsSafe` used by `mp.autoProve`. -/
@[grind =]
public theorem ServerStepFsSafe.iff (r : ServerRoot) (events : List Event) :
    ServerStepFsSafe r events ↔
      (r.phase.rank < SessionPhase.authenticated.rank ∨ r.phase = .authenticated ∨
        r.phase = .shellActive ∨ r.phase = .rejected ∨ r.phase = .closed →
        Trace.Always PreAuthFsSafe events) ∧
      (r.cfg.hasRoot = true → r.phase ≠ .channelOpen → Trace.Always JailedFsEvent events) ∧
      (r.cfg.hasRoot = true → Trace.Always JailedFsOrPtyEvent events) := by
  constructor
  · intro h
    cases h
    grind
  · intro h
    constructor <;> grind

/-- Coupled invariant relating `ServerRoot.phase` to `transport.state`, `auth.phase`, `chan`,
transcript lengths, PTY confinement, AEAD cipher activation, and `A2` Ed25519 user-auth binding.
This is proof-only evidence. -/
public structure ServerRoot.Inv (r : ServerRoot) : Prop where
  /-- Abstract protocol-level invariant on `r.model`. -/
  modelInv : r.model.Inv
  /-- Concrete buffer-length well-formedness on `r`. -/
  bufWf : r.BufWf

/-- `ServerRoot.Inv` factors cleanly into the abstract `SshServerModel.Inv` and concrete
`ServerRoot.BufWf`. -/
@[grind =]
public theorem ServerRoot.Inv_iff_model (r : ServerRoot) :
    ServerRoot.Inv r ↔ r.model.Inv ∧ r.BufWf :=
  ⟨fun h => ⟨h.modelInv, h.bufWf⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Bounds on recorded banner and `KEXINIT` transcript lengths in `ServerTranscript`. -/
@[expose, grind =]
public def ServerTranscriptWf (tr : ServerTranscript) : Prop :=
  tr.vcLen ≤ 256 ∧ tr.vsLen ≤ 256 ∧ tr.icLen ≤ 2048 ∧ tr.isLen ≤ 512

/-- Exact preservation of all four recorded handshake transcript lengths. -/
@[expose, grind =]
public def ServerTranscriptLensEq (t t' : ServerTranscript) : Prop :=
  t'.vcLen = t.vcLen ∧ t'.vsLen = t.vsLen ∧ t'.icLen = t.icLen ∧ t'.isLen = t.isLen

/-- Core well-formedness predicates required for safe rejection and handshake framing. -/
@[expose, grind =]
public def ServerBaseWf (r : ServerRoot) : Prop :=
  Spec.UserAuthWf r.auth ∧ 0 < r.auth.maxAttempts ∧ Sftp.Channel.Wf r.chan ∧ r.BufWf

/-- Non-secret reactor state preserved by `serverZeroizeSecrets`. -/
@[expose, grind =]
public def ServerZeroizeFrame (r r' : ServerRoot) : Prop :=
  r'.cfg = r.cfg ∧ r'.phase = r.phase ∧ r'.closed = r.closed ∧ r'.failed = r.failed ∧
  r'.transport = r.transport ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧ r'.tr = r.tr ∧
  r'.pty = r.pty

/-- Terminal-state postcondition shared by rejected and cleanly closed server sessions. -/
@[expose, grind =]
public def ServerTerminalPost (r r' : ServerRoot) (phase : SessionPhase) : Prop :=
  r'.cfg = r.cfg ∧ r'.closed = true ∧ r'.phase = phase ∧
  ∀ i < 16, r'.sftp.handles.active[i]! = false

/-- Reactor fields preserved unchanged across server handshake stages. -/
@[expose, grind =]
public def ServerHandshakeFrame (r r' : ServerRoot) : Prop :=
  r'.phase = r.phase ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧ r'.cfg = r.cfg ∧
  r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty.ptyCmdLen = r.pty.ptyCmdLen ∧ r'.pty.proc.ptyOpen = r.pty.proc.ptyOpen

/-- Pre-`NEWKEYS` framing invariant combining `ServerHandshakeFrame` with unchanged
`pipe.cipher.active`. -/
@[expose, grind =]
public def ServerPreNewKeysFrame (r r' : ServerRoot) : Prop :=
  ServerHandshakeFrame r r' ∧ r'.pipe.cipher.active = r.pipe.cipher.active

/-- Non-channel server state preserved across SFTP stream, filesystem, and teardown operations. -/
@[expose, grind =]
public def ServerSftpCoreFrame (r r' : ServerRoot) : Prop :=
  Sftp.Channel.Wf r'.chan ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty

/-- Full server state preserved across non-closing SFTP operations. -/
@[expose, grind =]
public def ServerSftpFrame (r r' : ServerRoot) : Prop :=
  ServerSftpCoreFrame r r' ∧ r'.chan = r.chan

/-- Channel-phase outcome contract for SFTP dispatch and teardown routines. -/
@[expose, grind =]
public def ServerSftpCloseOutcome (r r' : ServerRoot) (result : Result Unit Bool) : Prop :=
  (result = ok false → r'.chan = r.chan) ∧
  (r.chan.phase.toNat ≥ 2 → r'.chan.phase.toNat ≥ 2) ∧
  (result = ok true → r'.chan.phase.toNat = 3)

/- Close all active SFTP file/directory handles on channel close or error. -/
public mp def serverSftpCloseAllHandles (handles : &mut Sftp.HandleTable)
  (handleFds : &Arr UInt64 16) ensures
  Trace.Always PreAuthFsSafe events ∧ ∀ i < 16, handles'.active[i]! = false : Unit := do
  for i in 0...<16 invariant _ _ => Trace.Always PreAuthFsSafe events do
    if handles.active[i] then
      closeQuietly handleFds[i]
      handles.active[i] := false
  HandleTable.reset (&mut handles)

/- Close `--root` directory fd if open. -/
public mp def serverCloseRootFd (hasRoot : Bool) (rootFd : &mut UInt64)
  requires True ensures Trace.Always PreAuthFsSafe events : Unit := do
  if hasRoot && rootFd != 0 then
    closeQuietly rootFd
    rootFd := 0

/- Scrub all secret key material and close open SFTP handles and root directory fd. -/
public mp def serverZeroizeSecrets (r : &mut ServerRoot) ensures
  ServerZeroizeFrame r r' ∧ r'.pipe.cipher.active = false ∧
  (∀ i < 16, r'.sftp.handles.active[i]! = false) ∧
  Trace.Always PreAuthFsSafe events : Unit := do
  serverSftpCloseAllHandles (&mut r.sftp.handles) (&r.sftp.handleFds)
  serverCloseRootFd r.cfg.hasRoot (&mut r.sftp.rootFd)
  PacketSec.zeroize (&mut r.pipeSec)
  zeroizeSec32 (&mut r.sec.hostSk)
  CipherState.zeroize (&mut r.pipe.cipher)

/- Close PTY master fd if open. -/
public mp def serverClosePtyIfOpen (ptyOpen : Bool) (ptyMasterFd : UInt64)
  requires True ensures Trace.Always PreAuthFsSafe events : Unit := do
  if ptyOpen then
    closeQuietly ptyMasterFd

/- Close handles, PTY if open, zeroize all secret material, and transition `r` to `.rejected` /
`closed`. -/
public mp def serverFailReject (r : &mut ServerRoot) requires
  ServerBaseWf r ensures
  ServerRoot.Inv r' ∧ ServerTerminalPost r r' .rejected ∧ r'.failed = true ∧
  Trace.Always PreAuthFsSafe events : Unit := do
  serverZeroizeSecrets (&mut r)
  serverClosePtyIfOpen r.pty.proc.ptyOpen r.pty.proc.ptyMasterFd
  r.pty.proc.ptyOpen := false
  r.pty.proc.childPid := 0
  r.phase := .rejected
  r.failed := true
  r.closed := true

/- Close handles, PTY if open, zeroize all secret material, and transition `r` to `.closed`. -/
public mp def serverCloseClean (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧
  (r.phase = .sftpOpen ∨ r.phase = .sftpHandleOpen ∨ r.phase = .shellActive ∨ r.phase = .closed)
  ensures ServerRoot.Inv r' ∧ ServerTerminalPost r r' .closed ∧
  Trace.Always PreAuthFsSafe events : Unit := do
  serverZeroizeSecrets (&mut r)
  serverClosePtyIfOpen r.pty.proc.ptyOpen r.pty.proc.ptyMasterFd
  r.pty.proc.ptyOpen := false
  r.pty.proc.childPid := 0
  r.phase := .closed
  r.closed := true

end Millipede.Examples.Ssh.Server

mp unit
