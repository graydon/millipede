module

public import Millipede.Examples.Ssh.SshWire

/-!
# SSH Client State Types, Invariants, and Shared Channel/Cleanup Helpers

This module defines the `ClientRoot` reactor state, frozen configuration (`ClientConfig`), guarded
secret storage (`ClientSecret`), handshake transcript and scratch sub-structs, abstract protocol
model (`SshClientModel`), coupled invariant (`ClientRoot.Inv`), and shared channel-open and
cleanup helpers used by `ClientArgs`, `ClientHandshake`, `ClientSftp`, `ClientPty`, and
`SshClient`.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux"
set_option mp.constantTime true

namespace Millipede.Examples.Ssh.Client

open Millipede Millipede.Lib Millipede.Lib.Io Millipede.Lib.Sys Millipede.Lib.Ssh
open Millipede.Lib.Crypto
open Millipede.Examples.Ssh.Base64 Millipede.Examples.Ssh.KexAuth
open Millipede.Examples.Ssh.Channel Millipede.Examples.Ssh.Keys Millipede.Examples.Ssh.Sftp
open Millipede.Examples.Ssh.Crypto
open Millipede.Examples.Ssh.Session
open Millipede.Examples.Ssh.SshWire

/-- Default client PTY width in columns. -/
public abbrev clientPtyDefaultCols : UInt64 :=
  80

/-- Default client PTY height in rows. -/
public abbrev clientPtyDefaultRows : UInt64 :=
  24

/-- Poll timeout in milliseconds for client TTY/socket multiplexing. -/
public abbrev clientPollTimeoutMs : UInt64 :=
  50

/-- Byte length of `"xterm-256color"` terminal name. -/
public abbrev clientTermNameLen : usize :=
  14

/-- Byte length of `SSH_MSG_SERVICE_ACCEPT` for `"ssh-userauth"`. -/
public abbrev sshServiceAcceptUserauthLen : usize :=
  17

/-- Minimum byte length of an SFTP `FXP_ATTRS` reply with size/perms/times. -/
public abbrev sftpAttrsMinLen : usize :=
  21

/-- Minimum byte length of an SFTP `FXP_DATA` reply. -/
public abbrev sftpDataMinLen : usize :=
  13

/-- Expected byte length of `"hello from millipede sftp\n"` in TCP SFTP tests. -/
public abbrev sftpTestHelloLen : UInt64 :=
  26

/-- Immutable client configuration loaded at `clientInit` and frozen thereafter. This is data. -/
public structure ClientConfig where
  /-- Whether to connect over TCP (`127.0.0.1:<connectPort>`) instead of stdio. -/
  tcpMode : Bool
  /-- TCP port to connect to when `tcpMode` is true. -/
  connectPort : UInt64
  /-- SFTP test mode: `0` = default, `1` = `--path`, `2` = `--bad-path` (expect reject). -/
  testMode : UInt64
  /-- SFTP test path bytes. -/
  testPath : Arr UInt8 256
  /-- Length of `testPath` (at most 255). -/
  testPathLen : UInt64
  /-- Session mode: `0` = SFTP, `1` = `--shell`, `2` = `--exec`. -/
  sessionMode : UInt64
  /-- Command bytes for `--exec`. -/
  execCmd : Arr UInt8 256
  /-- Length of `execCmd` (at most 255). -/
  execCmdLen : UInt64
  /-- SSH username bytes for `SSH_MSG_USERAUTH_REQUEST`, defaulting to `"alice"`. -/
  userName : Arr UInt8 64
  /-- Byte length of `userName`, from 1 to 64. -/
  userNameLen : UInt64
  /-- Whether valid keys (`--key`/`--host-pub` or `--test-keys`) were loaded. -/
  keysLoaded : Bool
  /-- Whether `--test-keys` was explicitly passed on the CLI. -/
  testKeys : Bool
  deriving Data

/-- Guard transition relation for `ClientConfig`. -/
public abbrev ClientConfig.Step (_a _b : ClientConfig) : Prop :=
  True

/- Initialize `ClientConfig` (sole mutating operation for frozen config fields). -/
public mp def ClientConfig.init (cfg : &mut ClientConfig) (tcpMode : Bool) (connectPort : UInt64)
  (testMode : UInt64) (testPath : &Arr UInt8 256) (testPathLen : UInt64) (sessionMode : UInt64)
  (execCmd : &Arr UInt8 256) (execCmdLen : UInt64) (userName : &Arr UInt8 64) (userNameLen : UInt64)
  (keysMode : UInt8) requires
  testPathLen ≤ 255 ∧ execCmdLen ≤ 255 ∧ 1 ≤ userNameLen ∧ userNameLen ≤ 64 ensures
  cfg'.testPathLen ≤ 255 ∧ cfg'.execCmdLen ≤ 255 ∧ 1 ≤ cfg'.userNameLen ∧ cfg'.userNameLen ≤ 64 :
  Unit := do
  cfg.tcpMode := tcpMode
  cfg.connectPort := connectPort
  cfg.testMode := testMode
  cfg.sessionMode := sessionMode
  for i in 0...<256 do
    cfg.testPath[i] := testPath[i]
  for i in 0...<256 do
    cfg.execCmd[i] := execCmd[i]
  for i in 0...<64 do
    cfg.userName[i] := userName[i]
  cfg.testPathLen := testPathLen
  cfg.execCmdLen := execCmdLen
  cfg.userNameLen := userNameLen
  cfg.keysLoaded := keysMode != 0
  cfg.testKeys := keysMode == 2

mp guard ClientConfig ops [ClientConfig.init] rel ClientConfig.Step

/-- Initial `Sftp.Channel` value satisfies `Sftp.Channel.Wf`.
Unfolds `Sftp.Channel.Wf` and `sessionChannelMaxPkt`. -/
@[grind =]
public theorem channel_wf_init :
    Sftp.Channel.Wf
        (Sftp.Channel.mk 0 0 0 sessionChannelInitWin 0 sessionChannelMaxPkt false false) =
      True := by
  simp [Sftp.Channel.Wf, sessionChannelMaxPkt, Sftp.sshMaxPacket]

/-- Long-term user secret key material for the SSH/SFTP client. This is data. -/
public structure ClientSecret where
  /-- 32-byte client Ed25519 user secret seed. -/
  userSk : Arr (Secret UInt8) 32
  deriving Data

/-- KEX transcript and public-key identity state for the SSH/SFTP client. This is data. -/
public structure ClientTranscript where
  /-- 32-byte session identifier `H`. -/
  sessionId : Arr UInt8 32
  /-- 32-byte expected Ed25519 host public key. -/
  expectedHostPk : Arr UInt8 32
  /-- 32-byte client Ed25519 user public key. -/
  userPk : Arr UInt8 32
  /-- Client banner `V_C` (without CR/LF). -/
  vcBuf : Arr UInt8 256
  /-- Length of `vcBuf`. -/
  vcLen : usize
  /-- Server banner `V_S` (without CR/LF). -/
  vsBuf : Arr UInt8 256
  /-- Length of `vsBuf`. -/
  vsLen : usize
  /-- Client `KEXINIT` payload `I_C`. -/
  icBuf : Arr UInt8 512
  /-- Length of `icBuf`. -/
  icLen : usize
  /-- Server `KEXINIT` payload `I_S`, holding up to 2048 bytes for OpenSSH `sshd`. -/
  isBuf : Arr UInt8 2048
  /-- Length of `isBuf`. -/
  isLen : usize
  /-- Whether OpenSSH `kex-strict` was negotiated. -/
  strictKex : Bool
  /-- Whether peer's `first_kex_packet_follows` guess matched. -/
  kexGuessOk : Bool
  deriving Data

/-- Ephemeral KEX scratch buffers for the SSH/SFTP client. This is data. -/
public structure ClientKexBufs where
  /-- ML-KEM-768 encapsulation key scratch. -/
  ekBuf : Arr UInt8 1184
  /-- Hybrid client ephemeral public key `Q_C`. -/
  qcBuf : Arr UInt8 1216
  /-- ML-KEM-768 ciphertext scratch. -/
  ctBuf : Arr UInt8 1088
  /-- Hybrid server ephemeral public key `Q_S`. -/
  qsBuf : Arr UInt8 1120
  /-- KEX init output buffer. -/
  kexOutBuf : Arr UInt8 1920
  /-- 2400-byte scratch backing ML-KEM-768 decapsulation key. -/
  dkPub : Arr UInt8 2400
  /-- 6144-byte scratch backing exchange hash transcript. -/
  trPub : Arr UInt8 6144
  /-- CSPRNG scratch buffer. -/
  randBuf : Arr UInt8 96
  deriving Data

/-- General-purpose scratch and key-loading buffers for the SSH/SFTP client. This is data. -/
public structure ClientScratchBufs where
  /-- 256-byte scratch buffer A. -/
  bufA : Arr UInt8 256
  /-- 256-byte scratch buffer B. -/
  bufB : Arr UInt8 256
  /-- 256-byte scratch buffer C. -/
  bufC : Arr UInt8 sessionBannerMax
  /-- 1024-byte SFTP incoming payload buffer. -/
  sftpBuf : Arr UInt8 1024
  /-- 1024-byte SFTP outgoing payload buffer. -/
  sftpOutBuf : Arr UInt8 1024
  /-- 4096-byte `/proc/self/cmdline` buffer. -/
  cmdBuf : Arr UInt8 4096
  /-- OpenSSH key-file decoding scratch buffers. -/
  keyScratch : KeyFileScratch
  /-- 1024-byte channel request buffer. -/
  reqBuf : Arr UInt8 sessionChannelReqMax
  /-- User-auth signature input scratch (public). -/
  signDataBuf : Arr UInt8 512
  /-- User-auth request output buffer. -/
  authOutBuf : Arr UInt8 512
  deriving Data

/-- Local TTY and shell/exec multiplexing state for the SSH/SFTP client. This is data. -/
public structure ClientPtyState where
  /-- Whether local stdin TTY was switched to raw mode. -/
  ttyRawActive : Bool
  /-- Saved local `termios` for restoring on exit. -/
  savedTermios : Arr UInt8 64
  /-- Whether `SSH_MSG_CHANNEL_EOF` was sent to server. -/
  localEofSent : Bool
  /-- Outgoing shell/exec channel data buffer. -/
  shellOutBuf : Arr UInt8 sessionPayloadMax
  /-- Incoming shell/exec channel data buffer holding up to `sessionPayloadMax` bytes. -/
  shellInBuf : Arr UInt8 sessionPayloadMax
  deriving Data

/-- Mutable state of the SSH/SFTP client reactor. This is data. -/
public structure ClientRoot where
  /-- Frozen client configuration. -/
  cfg : ClientConfig
  /-- Whether the reactor has finished and is ready to exit. -/
  closed : Bool
  /-- Whether the session ended with an error or auth rejection. -/
  failed : Bool
  /-- Current session phase. -/
  phase : SessionPhase
  /-- Transport state and sequence numbers. -/
  transport : TransportSession
  /-- SFTP channel state. -/
  chan : Sftp.Channel
  /-- SFTP handle slot allocated by the server. -/
  handleSlot : UInt32
  /-- Transport output fd, buffered `IoStream`, and AEAD `CipherState`. -/
  pipe : PacketPipe
  /-- Guarded AEAD keys and secret plaintext wire staging buffer. -/
  pipeSec : PacketSec
  /-- Guarded long-term Ed25519 user secret key. -/
  sec : ClientSecret
  /-- KEX transcript and public-key state. -/
  tr : ClientTranscript
  /-- Ephemeral KEX scratch buffers. -/
  kex : ClientKexBufs
  /-- General-purpose scratch buffers. -/
  scratch : ClientScratchBufs
  /-- Local TTY and shell/exec multiplexing state. -/
  pty : ClientPtyState
  deriving Data

mp guard ClientRoot

/-- Projection accessor for `r.pipe.cipher` preserving compatibility with downstream theorems. -/
public abbrev ClientRoot.cipher (r : ClientRoot) : CipherState :=
  r.pipe.cipher

/-- Level-1 abstract protocol model of `ClientRoot`, isolating protocol state from
concrete scratch-buffer layouts. This is proof-only data. -/
public structure SshClientModel where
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
  /-- Active session channel state. -/
  chan : Sftp.Channel
  /-- Byte length of the configured SFTP test path. -/
  testPathLen : Nat
  /-- Byte length of the configured `--exec` command. -/
  execCmdLen : Nat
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
  /-- 32-byte expected server Ed25519 host public key. -/
  expectedHostPk : List UInt8
  /-- 32-byte client Ed25519 user public key. -/
  userPk : List UInt8
  /-- Whether local stdin TTY was switched to raw mode. -/
  ttyRawActive : Bool

/-- Project concrete `ClientRoot` onto its abstract `SshClientModel`. -/
public abbrev ClientRoot.model (r : ClientRoot) : SshClientModel :=
  { phase := r.phase
    closed := r.closed
    failed := r.failed
    transportState := r.transport.state
    cipherActive := r.pipe.cipher.active
    cipherEpoch := r.pipe.cipher.epoch
    seqSend := r.pipe.cipher.sendSeq
    seqRecv := r.pipe.cipher.recvSeq
    chan := r.chan
    testPathLen := r.cfg.testPathLen.toNat
    execCmdLen := r.cfg.execCmdLen.toNat
    vc := r.tr.vcBuf.toList.take r.tr.vcLen
    vs := r.tr.vsBuf.toList.take r.tr.vsLen
    ic := r.tr.icBuf.toList.take r.tr.icLen
    is := r.tr.isBuf.toList.take r.tr.isLen
    sessionId := r.tr.sessionId.toList
    expectedHostPk := r.tr.expectedHostPk.toList
    userPk := r.tr.userPk.toList
    ttyRawActive := r.pty.ttyRawActive }

/-- Verified Ed25519 host-key pinning witness over `sessionId`. -/
@[expose, grind =]
public def HostKeyPin (expectedHostPk sessionId : List UInt8) : Prop :=
  ∃ (sig64 : List UInt8),
    sig64.length = 64 ∧ Ed25519.edVerifySpec expectedHostPk sessionId sig64 = true

/-- Concrete buffer-length well-formedness on `ClientRoot`. This is proof-only evidence. -/
public structure ClientRoot.BufWf (r : ClientRoot) : Prop where
  /-- SFTP test path length fits in 255 bytes. -/
  testPathLenLe : r.cfg.testPathLen ≤ 255
  /-- `--exec` command length fits in 255 bytes. -/
  execCmdLenLe : r.cfg.execCmdLen ≤ 255
  /-- SSH username length is at least 1 byte. -/
  userNameLenGe : 1 ≤ r.cfg.userNameLen
  /-- SSH username length fits in 64 bytes. -/
  userNameLenLe : r.cfg.userNameLen ≤ 64
  /-- Client banner length fits in 256 bytes. -/
  vcLenLe : r.tr.vcLen ≤ 256
  /-- Server banner length fits in 256 bytes. -/
  vsLenLe : r.tr.vsLen ≤ 256
  /-- Client `KEXINIT` payload length fits in 512 bytes. -/
  icLenLe : r.tr.icLen ≤ 512
  /-- Server `KEXINIT` payload length fits in 2048 bytes. -/
  isLenLe : r.tr.isLen ≤ 2048

/-- Unfolding equivalence for `ClientRoot.BufWf` used by `mp.autoProve`. -/
@[grind =]
public theorem ClientRoot.BufWf.iff (r : ClientRoot) :
    r.BufWf ↔
      r.cfg.testPathLen ≤ 255 ∧
        r.cfg.execCmdLen ≤ 255 ∧
        1 ≤ r.cfg.userNameLen ∧
        r.cfg.userNameLen ≤ 64 ∧
        r.tr.vcLen ≤ 256 ∧ r.tr.vsLen ≤ 256 ∧ r.tr.icLen ≤ 512 ∧ r.tr.isLen ≤ 2048 := by
  constructor
  · intro h
    cases h
    grind
  · intro h
    constructor <;> grind

/-- Bounded client transcript lengths for `V_C`, `V_S`, `I_C`, and `I_S`. -/
@[expose, grind =]
public def ClientTranscriptWf (tr : ClientTranscript) : Prop :=
  tr.vcLen ≤ 256 ∧ tr.vsLen ≤ 256 ∧ tr.icLen ≤ 512 ∧ tr.isLen ≤ 2048

/-- Preservation of packet-pipe fd, cipher activation, and guarded AEAD keys. -/
@[expose, grind =]
public def PipeActiveFrame (pipe pipe' : PacketPipe) (psec psec' : PacketSec) : Prop :=
  pipe'.outFd = pipe.outFd ∧
    pipe'.cipher.active = pipe.cipher.active ∧ psec'.cipherKeys = psec.cipherKeys

/-- Preservation of core client reactor phase, channel, config, expected host key, raw-TTY flag,
and cipher activation. -/
@[expose, grind =]
public def ClientFrame (r r' : ClientRoot) : Prop :=
  r'.phase = r.phase ∧
    r'.chan = r.chan ∧ r'.cfg = r.cfg ∧ r'.tr.expectedHostPk = r.tr.expectedHostPk ∧
    r'.pty.ttyRawActive = r.pty.ttyRawActive ∧ r'.pipe.cipher.active = r.pipe.cipher.active

/-- Preservation of transcript bounds, phase, channel, config, expected host key, and raw-TTY
flag across KEX. -/
@[expose, grind =]
public def ClientKexFrame (r r' : ClientRoot) : Prop :=
  ClientTranscriptWf r'.tr ∧
    r'.phase = r.phase ∧
    r'.chan = r.chan ∧ r'.cfg = r.cfg ∧ r'.tr.expectedHostPk = r.tr.expectedHostPk ∧
    r'.pty.ttyRawActive = r.pty.ttyRawActive

/-- Preservation of client reactor invariants across TCP SFTP request helpers. -/
@[expose, grind =]
public def ClientSftpTcpFrame (r r' : ClientRoot) : Prop :=
  Sftp.Channel.Wf r'.chan ∧
    r'.pipe.cipher.active = r.pipe.cipher.active ∧
    r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.phase = r.phase ∧ r'.transport = r.transport

/-- Preservation of authenticated client state across channel open and subsystem/shell setup. -/
@[expose, grind =]
public def ClientAuthChannelFrame (r r' : ClientRoot) : Prop :=
  Sftp.Channel.Wf r'.chan ∧
    r'.cfg = r.cfg ∧
    r'.tr = r.tr ∧
    r'.pipe.cipher.active = true ∧ r'.transport = r.transport ∧ r'.phase = .authenticated

/-- Preservation of `.userAuth` invariants across user authentication exchange. -/
@[expose, grind =]
public def ClientUserAuthFrame (r r' : ClientRoot) : Prop :=
  Sftp.Channel.Wf r'.chan ∧
    r'.BufWf ∧
    r'.cfg = r.cfg ∧
    r'.tr.expectedHostPk = r.tr.expectedHostPk ∧
    r'.tr.sessionId = r.tr.sessionId ∧ r'.phase = .userAuth ∧
    r'.pty.ttyRawActive = false ∧ r'.pipe.cipher.active = true

/-- Preservation of `.init` invariants across TCP connect and banner exchange. -/
@[expose, grind =]
public def ClientBannerFrame (r r' : ClientRoot) : Prop :=
  Sftp.Channel.Wf r'.chan ∧ r'.BufWf ∧ r'.cfg = r.cfg ∧
    r'.tr.expectedHostPk = r.tr.expectedHostPk ∧ r'.phase = .init ∧
    r'.pty.ttyRawActive = false ∧ r'.pipe.cipher.active = false

/-- Preserves frozen config and expected host key across pre-KEX client reactor steps. -/
@[expose, grind =]
public def ClientPreKexFrame (r r' : ClientRoot) : Prop :=
  r'.cfg = r.cfg ∧ r'.tr.expectedHostPk = r.tr.expectedHostPk

/-- Preserves frozen config, expected host key, and inactive raw TTY across pre-auth steps. -/
@[expose, grind =]
public def ClientPreAuthFrame (r r' : ClientRoot) : Prop :=
  ClientPreKexFrame r r' ∧ r'.pty.ttyRawActive = false

/-- Preserves frozen config, expected host key, and post-KEX session identifier across post-KEX
client reactor steps. -/
@[expose, grind =]
public def ClientPostKexFrame (r r' : ClientRoot) : Prop :=
  ClientPreKexFrame r r' ∧ r'.tr.sessionId = r.tr.sessionId

/-- Pre-channel userauth step safety: raw TTY remains off and only raw syscalls are emitted. -/
@[expose, grind =]
public def ClientUserAuthIoSafe (r' : ClientRoot) (events : List Event) : Prop :=
  r'.pty.ttyRawActive = false ∧ Trace.Always IsSyscallEvent events

/-- Every raw Linux syscall event satisfies `IsSyscallEvent`.
Wraps the syscall number witness in the left disjunct of `IsSyscallEvent`. -/
@[grind →]
public theorem client_isSyscallEvent_of_syscall (n : Nat) (e : Event)
    (h : e.call.name = .syscall n) : IsSyscallEvent e :=
  Or.inl ⟨n, h⟩

/-- Every trace calling only a single raw Linux syscall satisfies `Trace.Always IsSyscallEvent`.
Wraps each syscall event witness in the left disjunct of `IsSyscallEvent`. -/
@[grind →]
public theorem client_trace_isSyscall_of_syscall {n : Nat} {es : List Event}
    (h : Trace.Always (Trace.Calls (.syscall n)) es) :
    Trace.Always IsSyscallEvent es := by
  intro e he
  exact Or.inl ⟨n, h e he⟩

/-- Terminal-state postcondition shared by rejected and cleanly closed client sessions. -/
@[expose, grind =]
public def ClientTerminalPost (r r' : ClientRoot) (phase : SessionPhase) : Prop :=
  ClientPostKexFrame r r' ∧ r'.closed = true ∧ r'.phase = phase ∧ r'.pty.ttyRawActive = false

/-- Active client post-auth phase predicate (`≥ .authenticated`, neither `.rejected` nor
`.closed`). -/
@[expose, grind =]
public def IsClientActivePostAuth (p : SessionPhase) : Prop :=
  p.rank ≥ SessionPhase.authenticated.rank ∧ p ≠ .rejected ∧ p ≠ .closed

/-- Active client post-KEX phase predicate (`≥ .userAuth`, neither `.rejected` nor `.closed`). -/
@[expose, grind =]
public def IsClientActivePostKex (p : SessionPhase) : Prop :=
  p.rank ≥ SessionPhase.userAuth.rank ∧ p ≠ .rejected ∧ p ≠ .closed

/-- Active client SFTP phase predicate (`≥ .sftpReady`, neither `.rejected` nor `.closed`). -/
@[expose, grind =]
public def IsClientActiveSftp (p : SessionPhase) : Prop :=
  p.rank ≥ SessionPhase.sftpReady.rank ∧ p ≠ .rejected ∧ p ≠ .closed

/-- Protocol-level invariant on the abstract `SshClientModel`, including `A2` Ed25519
host-key pinning over `sessionId`. This is proof-only evidence. -/
public structure SshClientModel.Inv (m : SshClientModel) : Prop where
  /-- Active session channel state is well-formed. -/
  chanWf : Sftp.Channel.Wf m.chan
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
  /-- Active post-auth phases have `.connected` transport state. -/
  postAuthTransport : IsClientActivePostAuth m.phase → m.transportState = .connected
  /-- Active post-auth phases have active AEAD cipher. -/
  postAuthCipher : IsClientActivePostAuth m.phase → m.cipherActive = true
  /-- Active SFTP phases require channel phase ≥ 2. -/
  sftpReadyPhase : IsClientActiveSftp m.phase → m.chan.phase.toNat ≥ 2
  /-- Post-KEX active phases carry a verified Ed25519 host-key signature over `sessionId`. -/
  hostKeyPinned : IsClientActivePostKex m.phase → HostKeyPin m.expectedHostPk m.sessionId
  /-- Pre-auth phases never enable raw local TTY mode. -/
  preAuthNoTtyRaw : m.phase.rank < SessionPhase.authenticated.rank → m.ttyRawActive = false

/-- Unfolding equivalence for `SshClientModel.Inv` used by `mp.autoProve`. -/
@[grind =]
public theorem SshClientModel.Inv.iff (m : SshClientModel) :
    m.Inv ↔
      Sftp.Channel.Wf m.chan ∧
        (m.phase = .init → m.transportState = .init ∧ m.cipherActive = false) ∧
        (m.phase = .bannerExchanged → m.transportState = .bannerSent ∧ m.cipherActive = false) ∧
        (m.phase = .userAuth → m.transportState = .userAuth ∧ m.cipherActive = true) ∧
        (m.phase.rank ≥ SessionPhase.authenticated.rank ∧ m.phase ≠ .rejected ∧ m.phase ≠ .closed →
          m.transportState = .connected ∧ m.cipherActive = true) ∧
        (m.phase.rank ≥ SessionPhase.sftpReady.rank ∧ m.phase ≠ .rejected ∧ m.phase ≠ .closed →
          m.chan.phase.toNat ≥ 2) ∧
        (m.phase.rank ≥ SessionPhase.userAuth.rank ∧ m.phase ≠ .rejected ∧ m.phase ≠ .closed →
          HostKeyPin m.expectedHostPk m.sessionId) ∧
        (m.phase.rank < SessionPhase.authenticated.rank → m.ttyRawActive = false) := by
  constructor
  · intro h
    cases h
    grind
  · intro h
    constructor <;> grind

/-- Permitted single-step phase transitions for `clientStep`. -/
@[expose, grind =]
public def ClientPhaseStep (p p' : SessionPhase) : Prop :=
  match p with
  | .init => p' = .init ∨ p' = .bannerExchanged ∨ p' = .rejected
  | .bannerExchanged => p' = .bannerExchanged ∨ p' = .userAuth ∨ p' = .rejected
  | .kexInit => p' = .kexInit ∨ p' = .rejected
  | .kexDone => p' = .kexDone ∨ p' = .rejected
  | .newKeys => p' = .newKeys ∨ p' = .rejected
  | .userAuth => p' = .userAuth ∨ p' = .authenticated ∨ p' = .rejected
  | .authenticated => p' = .authenticated ∨ p' = .sftpReady ∨ p' = .shellActive ∨ p' = .rejected
  | .channelOpen => p' = .channelOpen ∨ p' = .rejected
  | .shellActive => p' = .shellActive ∨ p' = .closed ∨ p' = .rejected
  | .sftpReady => p' = .sftpReady ∨ p' = .sftpOpen ∨ p' = .rejected
  | .sftpOpen => p' = .sftpOpen ∨ p' = .sftpHandleOpen ∨ p' = .closed ∨ p' = .rejected
  | .sftpHandleOpen => p' = .sftpHandleOpen ∨ p' = .closed ∨ p' = .rejected
  | .closed => p' = .closed
  | .rejected => p' = .rejected

/-- Permitted single-step phase transitions for `clientStepSftp`. -/
@[expose, grind =]
public def ClientSftpPhaseStep (p p' : SessionPhase) : Prop :=
  match p with
  | .shellActive => p' = .shellActive ∨ p' = .closed ∨ p' = .rejected
  | .sftpReady => p' = .sftpOpen ∨ p' = .rejected
  | .sftpOpen => p' = .sftpHandleOpen ∨ p' = .closed ∨ p' = .rejected
  | .sftpHandleOpen => p' = .closed ∨ p' = .rejected
  | .closed => p' = .closed
  | .rejected => p' = .rejected
  | _ => p' = .rejected

/-- Frame preservation and closed-state stability across one `clientStep`. This is proof-only
evidence. -/
public structure ClientStepFrame (r r' : ClientRoot) (events : List Event) : Prop where
  /-- Client configuration loaded at `clientInit` is frozen across every step. -/
  cfgEq : r'.cfg = r.cfg
  /-- Expected server Ed25519 host key loaded at `clientInit` is frozen across every step. -/
  hostPkEq : r'.tr.expectedHostPk = r.tr.expectedHostPk
  /-- Once past KEX into an active post-KEX phase, the verified exchange hash `sessionId` is
  frozen across all subsequent steps. -/
  postKexSidEq : IsClientActivePostKex r.phase → r'.tr.sessionId = r.tr.sessionId
  /-- Once closed, the reactor stays closed. -/
  closedStaysClosed : r.closed = true → r'.closed = true
  /-- Once closed, the reactor stays in its terminal phase. -/
  closedStaysPhase : r.closed = true → r'.phase = r.phase
  /-- A closed reactor with inactive raw TTY emits only raw syscall cleanup/exit events. -/
  closedSyscallOnly :
    r.closed = true → r.pty.ttyRawActive = false → Trace.Always IsSyscallEvent events
  /-- Pre-auth and terminal steps never enable local raw TTY mode. -/
  preAuthTtyFalse :
    r.pty.ttyRawActive = false →
      (r.phase.rank < SessionPhase.authenticated.rank ∨ r.phase = .rejected ∨ r.phase = .closed) →
      r'.pty.ttyRawActive = false

/-- Unfolding equivalence for `ClientStepFrame` used by `mp.autoProve`. -/
@[grind =]
public theorem ClientStepFrame.iff (r r' : ClientRoot) (events : List Event) :
    ClientStepFrame r r' events ↔
      r'.cfg = r.cfg ∧ r'.tr.expectedHostPk = r.tr.expectedHostPk ∧
      (IsClientActivePostKex r.phase → r'.tr.sessionId = r.tr.sessionId) ∧
      (r.closed = true →
        r'.closed = true ∧ r'.phase = r.phase ∧
          (r.pty.ttyRawActive = false → Trace.Always IsSyscallEvent events)) ∧
      (r.pty.ttyRawActive = false →
        (r.phase.rank < SessionPhase.authenticated.rank ∨ r.phase = .rejected ∨ r.phase = .closed) →
        r'.pty.ttyRawActive = false) := by
  constructor
  · intro h
    cases h
    grind
  · intro h
    constructor <;> grind

/-- Per-step I/O confinement obligations for `clientStep` / `clientStepSftp`. This is proof-only
evidence. -/
public structure ClientStepIoSafe (r : ClientRoot) (events : List Event) : Prop where
  /-- Pre-auth steps (`.init`, `.bannerExchanged`, `.userAuth`, or any unauthenticated phase)
  emit only `IsSyscallEvent` wire/socket syscalls, excluding all TTY/poll/FS externs. -/
  preAuthSyscallOnly :
    r.phase.rank < SessionPhase.authenticated.rank → Trace.Always IsSyscallEvent events
  /-- Terminal steps with inactive raw TTY emit only `IsSyscallEvent` events. -/
  terminalSyscallOnly :
    (r.phase = .rejected ∨ r.phase = .closed) → r.pty.ttyRawActive = false →
      Trace.Always IsSyscallEvent events

/-- Unfolding equivalence for `ClientStepIoSafe` used by `mp.autoProve`. -/
@[grind =]
public theorem ClientStepIoSafe.iff (r : ClientRoot) (events : List Event) :
    ClientStepIoSafe r events ↔
      (r.phase.rank < SessionPhase.authenticated.rank → Trace.Always IsSyscallEvent events) ∧
      ((r.phase = .rejected ∨ r.phase = .closed) → r.pty.ttyRawActive = false →
        Trace.Always IsSyscallEvent events) := by
  constructor
  · intro h
    cases h
    grind
  · intro h
    constructor <;> grind

/-- Coupled invariant relating `ClientRoot.phase` to `transport.state`, `chan`,
transcript lengths, AEAD cipher activation, and `A2` Ed25519 host-key pinning. This is proof-only
evidence. -/
public structure ClientRoot.Inv (r : ClientRoot) : Prop where
  /-- Abstract protocol-level invariant on `r.model`. -/
  modelInv : r.model.Inv
  /-- Concrete buffer-length well-formedness on `r`. -/
  bufWf : r.BufWf

/-- `ClientRoot.Inv` factors cleanly into the abstract `SshClientModel.Inv` and concrete
`ClientRoot.BufWf`. -/
@[grind =]
public theorem ClientRoot.Inv_iff_model (r : ClientRoot) :
    ClientRoot.Inv r ↔ r.model.Inv ∧ r.BufWf :=
  ⟨fun h => ⟨h.modelInv, h.bufWf⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/- Encode `SSH_MSG_CHANNEL_OPEN` for `"session"` into `openBuf`. -/
public mp def encodeChannelOpen (openBuf : &mut Arr UInt8 sessionChannelOpenLen) ensures
  result ≤ sessionChannelOpenLen : usize := do
  let mut ow := openBuf.writer
  Codec.writeU8 (&mut ow) sshMsgChannelOpen
  Codec.writeLengthPrefixed (&mut ow) (&"session")
  Codec.writeBE4 (&mut ow) 0
  Codec.writeBE4 (&mut ow) sessionChannelInitWin.toUInt64
  Codec.writeBE4 (&mut ow) sessionChannelMaxPkt.toUInt64
  return ow.pos

/- Parse `SSH_MSG_CHANNEL_OPEN_CONFIRMATION` (91), verifying `recipient_channel == 0` and
non-zero peer `maxPacket`, into `remoteIdOut`, `remoteWinOut`, and capped `effMaxPktOut`. -/
private mp def parseChannelOpenConfirm (pkt : &[UInt8])
  (remoteIdOut remoteWinOut effMaxPktOut : &mut UInt32) ensures
  result = ok () → 1 ≤ effMaxPktOut' ∧ effMaxPktOut' ≤ sessionChannelMaxPkt.toNat :
  Result Unit Unit := do
  if pkt.len < sessionChannelOpenConfLen || pkt[0] != sshMsgChannelOpenConfirm then
    return err ()
  let s := &pkt[1...<sessionChannelOpenConfLen]
  let mut r := s.reader
  let recip := try? Codec.readBE4 (&mut r)
  let senderChan := try? Codec.readBE4 (&mut r)
  let initWin := try? Codec.readBE4 (&mut r)
  let maxPkt := try? Codec.readBE4 (&mut r)
  if recip != 0 || senderChan > u32Mask || initWin > u32Mask || maxPkt > u32Mask then
    return err ()
  let rawMax := maxPkt.toUInt32
  if rawMax == 0 then
    return err ()
  let effMax : UInt32 :=
    if rawMax > sessionChannelMaxPkt then sessionChannelMaxPkt else rawMax
  remoteIdOut := senderChan.toUInt32
  remoteWinOut := initWin.toUInt32
  effMaxPktOut := effMax
  return ok ()

/- Await `SSH_MSG_CHANNEL_OPEN_CONFIRMATION`, parse peer channel id/window/maxPacket, and
confirm `ch`. -/
public mp def clientRecvOpenConfirm (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (ch : &mut Sftp.Channel) requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧
    PipeActiveFrame pipe pipe' psec psec' ∧ (result = ok () → ch'.phase.toNat = 1) :
  Result Unit Unit := do
  let n := try? recvAppPkt (&mut pipe) (&mut psec)
  if n < sessionChannelOpenConfLen || n > sessionPayloadMax then
    return err ()
  let mut remoteId : UInt32 := 0
  let mut remoteWin : UInt32 := 0
  let mut effMaxPkt : UInt32 := 1
  try?
      parseChannelOpenConfirm (&pipe.io.pkt[0...<n]) (&mut remoteId) (&mut remoteWin)
        (&mut effMaxPkt)
  let mut okFlag := false
  Sftp.Channel.confirmOpen (&mut ch) remoteId remoteWin effMaxPkt (&mut okFlag)
  if !okFlag then
    return err ()
  return ok ()

/- Stage 4a: send `SSH_MSG_CHANNEL_OPEN` and await `SSH_MSG_CHANNEL_OPEN_CONFIRMATION`. -/
public mp def clientOpenChannel (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (ch : &mut Sftp.Channel) requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧
    PipeActiveFrame pipe pipe' psec psec' ∧ (result = ok () → ch'.phase.toNat = 1) :
  Result Unit Unit := do
  let mut okFlag := false
  let c := Sftp.Channel.openInit 0 sessionChannelInitWin sessionChannelMaxPkt (&mut okFlag)
  if !okFlag then
    return err ()
  ch := c
  let mut openBuf : Arr UInt8 sessionChannelOpenLen := .replicate _ 0
  let olen := encodeChannelOpen (&mut openBuf)
  if olen == 0 || olen > sessionChannelOpenLen then
    return err ()
  try? sendPkt (&openBuf[0...<olen]) (&mut pipe) (&mut psec)
  return clientRecvOpenConfirm (&mut pipe) (&mut psec) (&mut ch)

/- Await `SSH_MSG_CHANNEL_SUCCESS` and transition `ch` to active subsystem/shell phase. -/
public mp def clientRecvChannelSuccess (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (ch : &mut Sftp.Channel) requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧
    PipeActiveFrame pipe pipe' psec psec' ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  let n := try? recvAppPkt (&mut pipe) (&mut psec)
  if n < 1 || n > sessionPayloadMax || pipe.io.pkt[0] != sshMsgChannelSuccess then
    return err ()
  let mut okFlag := false
  Sftp.Channel.acceptSftp (&mut ch) (&mut okFlag)
  if !okFlag then
    return err ()
  return ok ()

attribute [local grind =] Trace.always_append Trace.always_cons
attribute [local grind .] Trace.always_nil

/- Restore local stdin TTY if `ttyRawActive` is set. -/
public mp def clientRestoreTtyIfActive (ttyRawActive : Bool) (savedTermios : &Arr UInt8 64) requires
  True ensures ttyRawActive = false → events = [] : Unit := do
  if ttyRawActive then
    match tryTtyRestore stdinFd (&savedTermios) with
    | ok _ =>
      return ()
    | err _ =>
      return ()

/- Restore local TTY if active, zeroize all secrets, and transition `r` to `.rejected` /
`closed`. -/
public mp def clientFailReject (r : &mut ClientRoot) requires
  Sftp.Channel.Wf r.chan ∧ r.BufWf ensures
  ClientRoot.Inv r' ∧ ClientTerminalPost r r' .rejected ∧ r'.failed = true ∧
    (r.pty.ttyRawActive = false → Trace.Always IsSyscallEvent events) : Unit := do
  clientRestoreTtyIfActive r.pty.ttyRawActive (&r.pty.savedTermios)
  zeroizeSec32 (&mut r.sec.userSk)
  PacketSec.zeroize (&mut r.pipeSec)
  CipherState.zeroize (&mut r.pipe.cipher)
  r.pty.ttyRawActive := false
  r.phase := .rejected
  r.failed := true
  r.closed := true

/- Restore local TTY if active, zeroize all secrets, and transition `r` to `.closed`. -/
public mp def clientCloseClean (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧
    (r.phase = .sftpOpen ∨
      r.phase = .sftpHandleOpen ∨ r.phase = .shellActive ∨ r.phase = .closed) ensures
  ClientRoot.Inv r' ∧ ClientTerminalPost r r' .closed ∧
    (r.pty.ttyRawActive = false → Trace.Always IsSyscallEvent events) : Unit := do
  clientRestoreTtyIfActive r.pty.ttyRawActive (&r.pty.savedTermios)
  zeroizeSec32 (&mut r.sec.userSk)
  PacketSec.zeroize (&mut r.pipeSec)
  CipherState.zeroize (&mut r.pipe.cipher)
  r.pty.ttyRawActive := false
  r.phase := .closed
  r.closed := true

end Millipede.Examples.Ssh.Client

mp unit
