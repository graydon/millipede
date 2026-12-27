module

public import Millipede.Examples.Ssh.Session
public import Millipede.Examples.Ssh.Crypto
public import Millipede.Examples.Ssh.UserAuthCrypto

/-!
# End-to-end SSH-2.0 / SFTP v3 server reactor

`sshServer` serves the five-stage SSH-2.0 and SFTP v3 session over standard input and output:
version banner exchange, `KEXINIT` algorithm negotiation, Ed25519 public-key user authentication,
session channel open and `"sftp"` subsystem request, and SFTP v3 `INIT` / `OPEN` / `CLOSE`.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux"

namespace Millipede.Examples.Ssh.Server

open Millipede Millipede.Lib Millipede.Lib.Io Millipede.Lib.Sys Millipede.Lib.Ssh
open Millipede.Lib.Crypto
open Millipede.Examples.Ssh.Base64 Millipede.Examples.Ssh.KexAuth
open Millipede.Examples.Ssh.Channel Millipede.Examples.Ssh.Keys Millipede.Examples.Ssh.Sftp
open Millipede.Examples.Ssh.Crypto
open Millipede.Examples.Ssh.Session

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
  deriving Data

public abbrev ServerConfig.Step (_a _b : ServerConfig) : Prop := True

/- Initialize `ServerConfig` (sole mutating operation for frozen config fields). -/
public mp def ServerConfig.init (cfg : &mut ServerConfig) (tcpMode : Bool) (listenPort : UInt64)
  (hasRoot : Bool) (rootPath : &Arr UInt8 256) (rootLen : UInt64) requires rootLen ≤ 255
  ensures cfg'.rootLen ≤ 255 : Unit := do
  cfg.tcpMode := tcpMode
  cfg.listenPort := listenPort
  cfg.hasRoot := hasRoot
  for i in 0...<256 do
    cfg.rootPath[i] := rootPath[i]
  cfg.rootLen := rootLen

mp guard ServerConfig ops [ServerConfig.init] rel ServerConfig.Step

@[grind =]
private theorem channel_wf_init :
    Sftp.Channel.Wf (Sftp.Channel.mk 0 0 0 sessionChannelInitWin 0 sessionChannelMaxPkt false false) = True := by
  simp [Sftp.Channel.Wf, sessionChannelMaxPkt]

@[grind =]
private theorem user_auth_wf_init :
    Spec.UserAuthWf { phase := AuthPhase.ready, attempts := 0, maxAttempts := sessionAuthMaxAttempts, allowNone := false } = True := by
  simp [Spec.UserAuthWf, sessionAuthMaxAttempts]

@[grind ->]
private theorem trace_always_no_open_of_syscall (n : Nat) (w : List Event)
    (h : Trace.Always (Trace.Calls (.syscall n)) w) :
    Trace.Always (fun e => e.call.name ≠ .cfn "mp_open") w :=
  Trace.Always.mono h fun _ he => by rw [he]; intro hbad; cases hbad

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
  /-- SFTP open handle table -/
  handles : Sftp.HandleTable
  /-- OS file descriptors corresponding to `handles` slots -/
  handleFds : Arr UInt64 16
  /-- active SFTP handle slot -/
  handleSlot : UInt32
  /-- output file descriptor (`stdoutFd` in stdio mode, accepted socket in TCP mode) -/
  outFd : UInt64
  /-- listening socket file descriptor in TCP mode -/
  listenFd : UInt64
  /-- buffered input and packet framing buffers -/
  io : IoStream
  /-- 256-byte scratch buffer A -/
  bufA : Arr UInt8 256
  /-- 256-byte scratch buffer B -/
  bufB : Arr UInt8 256
  /-- 256-byte scratch buffer C -/
  bufC : Arr UInt8 sessionBannerMax
  /-- 1024-byte SFTP incoming payload buffer -/
  sftpBuf : Arr UInt8 1024
  /-- 1024-byte SFTP outgoing payload buffer -/
  sftpOutBuf : Arr UInt8 1024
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
  /-- AEAD cipher state (active after `NEWKEYS`) -/
  cipher : CipherState
  /-- 32-byte AEAD encryption key bytes (zeroized on close/error) -/
  encKeyBytes : Arr UInt8 32
  /-- 32-byte AEAD decryption key bytes (zeroized on close/error) -/
  decKeyBytes : Arr UInt8 32
  /-- 32-byte session identifier `H` -/
  sessionId : Arr UInt8 32
  /-- 32-byte Ed25519 host secret seed (frozen after `serverInit`) -/
  hostSk : Arr UInt8 32
  /-- 32-byte Ed25519 host public key (frozen after `serverInit`) -/
  hostPk : Arr UInt8 32
  /-- 32-byte authorized client Ed25519 public key (frozen after `serverInit`) -/
  expectedUserPk : Arr UInt8 32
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
  /-- user-auth signature input scratch -/
  signDataBuf : Arr UInt8 512
  /-- CSPRNG scratch buffer -/
  randBuf : Arr UInt8 96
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

mp guard ServerRoot

/-- Coupled invariant relating `ServerRoot.phase` to `transport.state`, `auth.phase`, `chan`,
transcript lengths, PTY confinement, and AEAD cipher activation. -/
public abbrev ServerRoot.Inv (r : ServerRoot) : Prop :=
  Spec.UserAuthWf r.auth ∧
  0 < r.auth.maxAttempts ∧
  Sftp.Channel.Wf r.chan ∧
  r.cfg.rootLen ≤ 255 ∧
  r.vcLen ≤ 64 ∧
  r.vsLen ≤ 64 ∧
  r.icLen ≤ 300 ∧
  r.isLen ≤ 300 ∧
  r.ptyCmdLen ≤ 256 ∧
  (r.ptyOpen = true → r.phase = .shellActive) ∧
  (r.phase = .init → r.transport.state = .init ∧ r.cipher.active = false) ∧
  (r.phase = .bannerExchanged → r.transport.state = .bannerSent ∧ r.cipher.active = false) ∧
  (r.phase = .userAuth → r.transport.state = .userAuth ∧ r.cipher.active = true) ∧
  (r.phase.rank ≥ SessionPhase.authenticated.rank ∧ r.phase ≠ .rejected ∧ r.phase ≠ .closed →
    r.auth.phase = .succeeded ∧ r.transport.state = .connected ∧ r.cipher.active = true) ∧
  (r.phase = .channelOpen → r.chan.phase.toNat = 1) ∧
  (r.phase.rank ≥ SessionPhase.sftpReady.rank ∧ r.phase ≠ .rejected ∧ r.phase ≠ .closed →
    r.chan.phase.toNat ≥ 2)

/- Zeroize a 32-byte key buffer on close or error. -/
public mp def zeroizeBytes32 (buf : &mut Arr UInt8 32) : Unit := do
  for i in 0...<32 do
    buf[i] := 0

/- Send a packet through `Session.sendStreamPacket` using widened `CipherKeys`. -/
public mp def serverSendPkt (outFd : UInt64) (payload : &[UInt8]) (io : &mut IoStream)
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32) requires
  1 ≤ payload.len ∧ payload.len ≤ sessionPayloadMax ensures
  cs'.active = cs.active ∧ Trace.Always (Trace.Calls (.syscall 1)) events : Result Unit Unit := do
  let ck := CipherKeys.fromBytes (&encBytes) (&decBytes)
  let mut ptSec : Arr (Secret UInt8) sessionWireMax := io.wire
  return sendStreamPacket outFd payload (&mut io) (&mut cs) (&ck) (&mut ptSec)

/- Receive a packet through `Session.recvStreamPacket` using widened `CipherKeys`. -/
public mp def serverRecvPkt (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) ensures
  cs'.active = cs.active ∧ (∀ n, result = ok n → n ≤ sessionPayloadMax) ∧
    Trace.Always (Trace.Calls (.syscall 0)) events :
  Result Unit usize := do
  let ck := CipherKeys.fromBytes (&encBytes) (&decBytes)
  let mut ptSec : Arr (Secret UInt8) sessionWireMax := io.wire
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

/- Read `len` random bytes into `randBuf[0...<len]` via `getRandom`. -/
public mp def readRandomBytes (randBuf : &mut Arr UInt8 96) (len : usize) requires len ≤ 96
  ensures Trace.Always (fun e => e.call.name ≠ .cfn "mp_open") events :
  Bool := do
  return getRandom (&mut randBuf[0...<len]) 0 == len.toInt64

/- Read 16 random bytes via `readRandomBytes` and unpack four 32-bit cookie words. -/
public mp def getRandomCookie (randBuf : &mut Arr UInt8 96) (c0 c1 c2 c3 : &mut UInt64)
  requires c0 < 4294967296 ∧ c1 < 4294967296 ∧ c2 < 4294967296 ∧ c3 < 4294967296
  ensures c0' < 4294967296 ∧ c1' < 4294967296 ∧ c2' < 4294967296 ∧ c3' < 4294967296 ∧
    Trace.Always (fun e => e.call.name ≠ .cfn "mp_open") events :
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
  requires r.transport.state = .init ∧ r.vcLen ≤ 64 ∧ r.vsLen ≤ 64 ∧
    r.icLen ≤ 300 ∧ r.isLen ≤ 300 ensures
  r'.vcLen ≤ 64 ∧ r'.vsLen ≤ 64 ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧
  r'.phase = r.phase ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧ r'.cfg = r.cfg ∧
  r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen ∧
  r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  Trace.Always (fun e => e.call.name ≠ .cfn "mp_open") events ∧
  (result = ok () → r'.transport.state = .bannerSent) : Result Unit Unit := do
  try? sessionSendBanner r.outFd true (&mut r.bufB)
  r.vsLen := extractBannerId (&r.bufB) (&mut r.vsBuf)
  try? sessionReadBanner (&mut r.io) (&mut r.bufA)
  r.vcLen := extractBannerId (&r.bufA) (&mut r.vcBuf)
  let _ := try? stepSession (&mut r.transport) true 0
  match r.transport.state with
  | .bannerSent => return ok ()
  | _ => return err ()

/- Send server `KEXINIT` with random cookie, receive client `KEXINIT`, record `I_S`/`I_C`,
and negotiate algorithms. -/
public mp def serverExchangeKexInit (r : &mut ServerRoot) requires
  r.transport.state = .bannerSent ∧ r.cipher.active = false ∧
  r.vcLen ≤ 64 ∧ r.vsLen ≤ 64 ∧ r.icLen ≤ 300 ∧ r.isLen ≤ 300 ensures
  r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen ≤ 300 ∧ r'.isLen ≤ 300 ∧
  r'.phase = r.phase ∧ r'.cipher.active = r.cipher.active ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧
  r'.encKeyBytes = r.encKeyBytes ∧ r'.decKeyBytes = r.decKeyBytes ∧ r'.hostPk = r.hostPk ∧ r'.cfg = r.cfg ∧
  r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen ∧
  Trace.Always (fun e => e.call.name ≠ .cfn "mp_open") events ∧
  (result = ok () → r'.transport.state = .kexInit) : Result Unit Unit := do
  let mut c0 : UInt64 := 0
  let mut c1 : UInt64 := 0
  let mut c2 : UInt64 := 0
  let mut c3 : UInt64 := 0
  try? getRandomCookie (&mut r.randBuf) (&mut c0) (&mut c1) (&mut c2) (&mut c3)
  let sLen := buildKexInitPayload c0 c1 c2 c3 (&mut r.bufA)
  if sLen < sessionKexInitMin then return err ()
  if sLen > sessionBannerMax then return err ()
  r.isLen := copyU8Arr300 (&r.bufA[0...<sLen]) (&mut r.isBuf)
  try? serverSendPkt r.outFd (&r.bufA[0...<sLen]) (&mut r.io) (&mut r.cipher)
    (&r.encKeyBytes) (&r.decKeyBytes)
  let cLen := try? serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
  if cLen < sessionKexInitMin then return err ()
  if cLen > 300 then return err ()
  r.icLen := copyU8Arr300 (&r.io.pkt[0...<cLen]) (&mut r.icBuf)
  try? sessionNegotiateKex (&r.io.pkt[0...<cLen]) (&r.bufA[0...<sLen])
  let _ := try? stepSession (&mut r.transport) false KexAuth.msgKexInit
  match r.transport.state with
  | .kexInit => return ok ()
  | _ => return err ()

/- Copy first 64 bytes of `randBuf` into `rand64`. -/
public mp def copyRand64 (randBuf : &Arr UInt8 96) (rand64 : &mut Arr UInt8 64) : Unit := do
  for i in 0...<64 do
    rand64[i] := randBuf[i]

/- Run `mlkem768x25519-sha256` KEX exchange and derive directional AEAD key bytes. -/
public mp def serverKexExchange (r : &mut ServerRoot) requires
  r.transport.state = .kexInit ∧ r.cipher.active = false ∧
  r.vcLen ≤ 64 ∧ r.vsLen ≤ 64 ∧ r.icLen ≤ 300 ∧ r.isLen ≤ 300 ensures
  r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧ r'.phase = r.phase ∧
  r'.phase = r.phase ∧ r'.cipher.active = false ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧ r'.cfg = r.cfg ∧
  r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen ∧
  Trace.Always (fun e => e.call.name ≠ .cfn "mp_open") events ∧
  (result = ok () → r'.transport.state = .kexExchange) : Result Unit Unit := do
  let klen := try? serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
  if klen < 1 then return err ()
  if klen > sessionPayloadMax then return err ()
  if r.io.pkt[0] != msgKexDhInit then return err ()
  let _ := try? stepSession (&mut r.transport) false msgKexDhInit
  if !readRandomBytes (&mut r.randBuf) 64 then
    return err ()
  let mut rand64 : Arr UInt8 64 := .replicate _ 0
  copyRand64 (&r.randBuf) (&mut rand64)
  let mut hostSkSec : Arr (Secret UInt8) 32 := r.hostSk
  let mut trBuf : Arr (Secret UInt8) 3360 := r.trPub
  let mut encSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut decSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let rlen := try? serverKexRespond (&r.vcBuf[0...<r.vcLen]) (&r.vsBuf[0...<r.vsLen])
    (&r.icBuf[0...<r.icLen]) (&r.isBuf[0...<r.isLen]) (&hostSkSec) (&r.hostPk)
    (&r.io.pkt[0...<klen]) (&rand64) (&mut r.ekBuf) (&mut r.ctBuf) (&mut r.qcBuf) (&mut r.qsBuf)
    (&mut trBuf) (&mut r.kexOutBuf) (&mut encSec) (&mut decSec) (&mut r.sessionId)
  if rlen < 1 then return err ()
  if rlen > sessionPayloadMax then return err ()
  try? serverSendPkt r.outFd (&r.kexOutBuf[0...<rlen]) (&mut r.io) (&mut r.cipher)
    (&r.encKeyBytes) (&r.decKeyBytes)
  releaseArr32 (&encSec) (&mut r.encKeyBytes)
  releaseArr32 (&decSec) (&mut r.decKeyBytes)
  match r.transport.state with
  | .kexExchange => return ok ()
  | _ => return err ()

/- Stage 2: exchange `KEXINIT`, run `mlkem768x25519-sha256` KEX, install AEAD keys on `NEWKEYS`,
and exchange `SSH_MSG_SERVICE_REQUEST` / `SSH_MSG_SERVICE_ACCEPT` under AEAD. -/
public mp def serverStageKex (r : &mut ServerRoot) requires
  r.transport.state = .bannerSent ∧ r.cipher.active = false ∧
  r.vcLen ≤ 64 ∧ r.vsLen ≤ 64 ∧ r.icLen ≤ 300 ∧ r.isLen ≤ 300 ensures
  r'.vcLen ≤ 64 ∧ r'.vsLen ≤ 64 ∧ r'.icLen ≤ 300 ∧ r'.isLen ≤ 300 ∧
  r'.phase = r.phase ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧ r'.cfg = r.cfg ∧
  r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen ∧
  Trace.Always (fun e => e.call.name ≠ .cfn "mp_open") events ∧
  (result = ok () → r'.transport.state = .userAuth ∧ r'.cipher.active = true) :
  Result Unit Unit := do
  try? serverExchangeKexInit (&mut r)
  try? serverKexExchange (&mut r)
  let nlen := try? serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
  if nlen < 1 then return err ()
  if nlen > sessionPayloadMax then return err ()
  if r.io.pkt[0] != msgNewKeys then return err ()
  r.bufB[0] := msgNewKeys
  r.bufB[1] := 0
  try? serverSendPkt r.outFd (&r.bufB[0...<2]) (&mut r.io) (&mut r.cipher)
    (&r.encKeyBytes) (&r.decKeyBytes)
  let _ := try? stepSession (&mut r.transport) false msgNewKeys
  try? CipherState.install (&mut r.cipher)
  let slen := try? serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
  if slen < 1 then return err ()
  if slen > sessionPayloadMax then return err ()
  if r.io.pkt[0] != msgServiceRequest then return err ()
  let _ := try? stepSession (&mut r.transport) false msgServiceRequest
  r.bufB[0] := 6
  r.bufB[1] := 0
  try? serverSendPkt r.outFd (&r.bufB[0...<2]) (&mut r.io) (&mut r.cipher)
    (&r.encKeyBytes) (&r.decKeyBytes)
  match r.transport.state with
  | .userAuth => return ok ()
  | _ => return err ()

/- Encode `SSH_MSG_USERAUTH_FAILURE` into `bufB`. -/
public mp def encodeAuthFailureBuf (bufB : &mut Arr UInt8 sessionBannerMax) ensures
  result ≤ sessionBannerMax : usize := do
  let mut fw := bufB.writer
  encodeUserAuthFailure (&"publickey") false (&mut fw)
  return fw.pos

/- Send `SSH_MSG_USERAUTH_FAILURE` on rejected authentication. -/
public mp def serverSendAuthFailure (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) (bufB : &mut Arr UInt8 sessionBannerMax) ensures
  cs'.active = cs.active ∧ Trace.Always (Trace.Calls (.syscall 1)) events : Result Unit Unit := do
  let flen := encodeAuthFailureBuf (&mut bufB)
  if flen < 1 then
    return ok ()
  if flen > sessionBannerMax then
    return ok ()
  try? serverSendPkt outFd (&bufB[0...<flen]) (&mut io) (&mut cs) (&encBytes) (&decBytes)
  return ok ()

/- Send `SSH_MSG_USERAUTH_SUCCESS` and advance `tr`. -/
public mp def serverSendAuthSuccess (outFd : UInt64) (io : &mut IoStream) (tr : &mut TransportSession)
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  (bufB : &mut Arr UInt8 sessionBannerMax) requires tr.state = .userAuth ensures
  cs'.active = cs.active ∧ Trace.Always (Trace.Calls (.syscall 1)) events ∧
  (result = ok () → tr'.state = .connected) : Result Unit Unit := do
  bufB[0] := msgUserauthSuccess
  try? serverSendPkt outFd (&bufB[0...<1]) (&mut io) (&mut cs) (&encBytes) (&decBytes)
  let _ := try? stepSession (&mut tr) false msgUserauthSuccess
  match tr.state with
  | .connected => return ok ()
  | _ => return err ()

/- Stage 3: verify Ed25519 public-key `SSH_MSG_USERAUTH_REQUEST` (with session-bound signature)
against `expectedUserPk` and send `SSH_MSG_USERAUTH_SUCCESS` or `SSH_MSG_USERAUTH_FAILURE`. -/
public mp def serverStageAuth (outFd : UInt64) (io : &mut IoStream) (tr : &mut TransportSession)
  (auth : &mut UserAuthState) (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  (sessionId expectedUserPk : &Arr UInt8 32)
  (signDataBuf : &mut Arr UInt8 512) (bufB : &mut Arr UInt8 sessionBannerMax) requires
  tr.state = .userAuth ∧ Spec.UserAuthWf auth ∧ 0 < auth.maxAttempts ensures
  Spec.UserAuthWf auth' ∧ auth'.maxAttempts = auth.maxAttempts ∧ cs'.active = cs.active ∧
    Trace.Always (fun e => e.call.name ≠ .cfn "mp_open") events ∧
    (result = ok () → auth'.phase = .succeeded ∧ tr'.state = .connected) : Result Unit Unit := do
  let n := try? serverRecvPkt (&mut io) (&mut cs) (&encBytes) (&decBytes)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  let authed := verifyPubkeyAuthCrypto (&sessionId) (&io.pkt[0...<n]) (&expectedUserPk)
    (&mut signDataBuf) (&mut auth)
  if !authed then
    try? serverSendAuthFailure outFd (&mut io) (&mut cs) (&encBytes) (&decBytes) (&mut bufB)
    return err ()
  return serverSendAuthSuccess outFd (&mut io) (&mut tr) (&mut cs) (&encBytes) (&decBytes) (&mut bufB)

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
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 1) :
  Result Unit Unit := do
  let n := try? serverRecvPkt (&mut io) (&mut cs) (&encBytes) (&decBytes)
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
    (&mut cs) (&encBytes) (&decBytes)

/- Encode `SSH_MSG_CHANNEL_SUCCESS` into `succ`. -/
public mp def encodeChannelSuccessBuf (succ : &mut Arr UInt8 sessionChannelCtrlLen) ensures
  True : Unit := do
  let mut sw := succ.writer
  Codec.writeU8 (&mut sw) sshMsgChannelSuccess
  Codec.writeBE4 (&mut sw) 0

/- Transition `ch` to SFTP-ready and send `SSH_MSG_CHANNEL_SUCCESS`. -/
public mp def serverSendChannelSuccess (outFd : UInt64) (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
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
    (&mut cs) (&encBytes) (&decBytes)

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
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  (bufA bufB : &mut Arr UInt8 sessionBannerMax) requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  let n := try? serverRecvPkt (&mut io) (&mut cs) (&encBytes) (&decBytes)
  if n < 1 then return err ()
  if n > sessionPayloadMax then return err ()
  try? parseSftpSubsysReq (&io.pkt[0...<n]) (&mut bufA) (&mut bufB)
  return serverSendChannelSuccess outFd (&mut io) (&mut ch) (&mut cs) (&encBytes) (&decBytes)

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
  (encBytes decBytes : &Arr UInt8 32) (bufC : &mut Arr UInt8 sessionBannerMax)
  (minLen : usize) requires sftpHdrLen ≤ minLen ∧ minLen ≤ sessionBannerMax ensures
  cs'.active = cs.active : Result Unit SftpHdr := do
  let n := try? serverRecvPkt (&mut io) (&mut cs) (&encBytes) (&decBytes)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  return parseSftpHdrFromPkt (&io.pkt[0...<n]) (&mut bufC) minLen

/- Wrap an SFTP reply of length `sLen` from `bufA` in `SSH_MSG_CHANNEL_DATA` and send it. -/
public mp def serverSendSftpPkt (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32)
  (bufA bufB : &mut Arr UInt8 sessionBannerMax) (sLen : usize) requires
  sLen ≤ sessionSftpDataMax ensures cs'.active = cs.active : Result Unit Unit := do
  let dl := buildChannelDataPayload (&bufA[0...<sLen]) (&mut bufB)
  if dl == 0 || dl > sessionBannerMax then
    return err ()
  return serverSendPkt outFd (&bufB[0...<dl]) (&mut io) (&mut cs) (&encBytes) (&decBytes)

/- Encode SFTP v3 `VERSION` reply into `bufA`. -/
public mp def encodeSftpVersionBuf (bufA : &mut Arr UInt8 sessionBannerMax) ensures True :
  Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  return putSftpHdr (&mut sw) fxpVersion sftpVersion.toUInt32 0

/- Stage 5a: process SFTP v3 `INIT` and reply with `VERSION`. -/
public mp def serverSftpInit (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) ensures cs'.active = cs.active :
  Result Unit Unit := do
  let h := try? serverRecvSftpHdr (&mut io) (&mut cs) (&encBytes) (&decBytes) (&mut bufC) sftpHdrLen
  if h.pktType != fxpInit then
    return err ()
  try? encodeSftpVersionBuf (&mut bufA)
  return serverSendSftpPkt outFd (&mut io) (&mut cs) (&encBytes) (&decBytes) (&mut bufA) (&mut bufB)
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
  (encBytes decBytes : &Arr UInt8 32) (handles : &mut HandleTable)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) (handleSlot : &mut UInt32) ensures
  cs'.active = cs.active : Result Unit Unit := do
  let h := try? serverRecvSftpHdr (&mut io) (&mut cs) (&encBytes) (&decBytes) (&mut bufC) sftpHdrLen
  if h.pktType != fxpOpen then
    return err ()
  let mut okAlloc := false
  let slot := HandleTable.alloc (&mut handles) false (&mut okAlloc)
  if !okAlloc then
    return err ()
  handleSlot := slot
  try? encodeSftpHandleBuf h.reqId slot (&mut bufA)
  return serverSendSftpPkt outFd (&mut io) (&mut cs) (&encBytes) (&decBytes) (&mut bufA) (&mut bufB)
    sftpHandleFrameLen

/- Receive `SSH_MSG_CHANNEL_CLOSE` and send `SSH_MSG_CHANNEL_CLOSE` reply. -/
public mp def serverCloseChannel (outFd : UInt64) (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 3) :
  Result Unit Unit := do
  let n := try? serverRecvPkt (&mut io) (&mut cs) (&encBytes) (&decBytes)
  if n < 1 || n > sessionPayloadMax || io.pkt[0] != sshMsgChannelClose then
    return err ()
  Sftp.Channel.closeChan (&mut ch)
  let mut cl : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelClose (&mut cl)
  return serverSendPkt outFd (&cl[0...<sessionChannelCtrlLen]) (&mut io)
    (&mut cs) (&encBytes) (&decBytes)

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
  (encBytes decBytes : &Arr UInt8 32) (handles : &mut HandleTable)
  (ch : &mut Sftp.Channel) (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) (slot : UInt32)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 3) :
  Result Unit Unit := do
  let h := try? serverRecvSftpHdr (&mut io) (&mut cs) (&encBytes) (&decBytes) (&mut bufC)
    sftpHandleFrameLen
  if h.pktType != fxpClose then
    return err ()
  let mut okClose := false
  HandleTable.close (&mut handles) slot (&mut okClose)
  if !okClose then
    return err ()
  try? encodeSftpStatusBuf h.reqId (&mut bufA)
  try? serverSendSftpPkt outFd (&mut io) (&mut cs) (&encBytes) (&decBytes) (&mut bufA) (&mut bufB)
    sftpStatusLen
  return serverCloseChannel outFd (&mut io) (&mut ch) (&mut cs) (&encBytes) (&decBytes)

/-! ## Jailed filesystem SFTP v3 dispatcher -/

/-- SFTP v3 status codes (`SSH_FX_*`). -/
public abbrev sftpFxEof : UInt64 := 1
public abbrev sftpFxNoSuchFile : UInt64 := 2
public abbrev sftpFxPermDenied : UInt64 := 3
public abbrev sftpFxFailure : UInt64 := 4
public abbrev sftpFxBadMessage : UInt64 := 5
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
  let mut w := kexOutBuf.writer
  Codec.writeU8 (&mut w) sshMsgChannelData
  Codec.writeBE4 (&mut w) 0
  Codec.writeLengthPrefixed (&mut w) sftpPayload
  return w.pos

/- Wrap `sftpPayload` in `SSH_MSG_CHANNEL_DATA` and send it over `outFd`. -/
public mp def sftpSendLarge (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) (sftpPayload : &[UInt8])
  (kexOutBuf : &mut Arr UInt8 1920) requires sftpPayload.len ≤ 1024 ensures
  cs'.active = cs.active : Result Unit Unit := do
  let dl := serverBuildLargeChannelDataPayload sftpPayload (&mut kexOutBuf)
  if dl == 0 || dl > sessionPayloadMax then
    return err ()
  return serverSendPkt outFd (&kexOutBuf[0...<dl]) (&mut io) (&mut cs) (&encBytes) (&decBytes)

/- Encode an SFTP `FXP_STATUS` reply into `sftpOutBuf`. -/
public mp def encodeSftpStatusBuf2 (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt32) (code : UInt64)
  ensures result ≤ 1024 : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) 9
  Codec.writeU8 (&mut w) fxpStatus
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeBE4 (&mut w) (code &&& 0xFFFFFFFF)
  return w.pos

/- Send an SFTP `FXP_STATUS` reply with status `code`. -/
public mp def sftpReplyStatus (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) (sftpOutBuf : &mut Arr UInt8 1024)
  (kexOutBuf : &mut Arr UInt8 1920) (reqId : UInt32) (code : UInt64) ensures
  cs'.active = cs.active : Result Unit Unit := do
  let sLen := encodeSftpStatusBuf2 (&mut sftpOutBuf) reqId code
  if sLen > 1024 then
    return err ()
  return sftpSendLarge outFd (&mut io) (&mut cs) (&encBytes) (&decBytes)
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
  (encBytes decBytes : &Arr UInt8 32) (sftpOutBuf : &mut Arr UInt8 1024)
  (kexOutBuf : &mut Arr UInt8 1920) (reqId : UInt32) (st16 : &Arr UInt8 16) ensures
  cs'.active = cs.active : Result Unit Unit := do
  let sz := readLE8 (&st16[0...<16]) 0
  let mode := readLE4 (&st16[0...<16]) 8
  let mtime := readLE4 (&st16[0...<16]) 12
  let sLen := encodeSftpAttrsBuf (&mut sftpOutBuf) reqId sz mode mtime
  if sLen > 1024 then
    return err ()
  return sftpSendLarge outFd (&mut io) (&mut cs) (&encBytes) (&decBytes)
    (&sftpOutBuf[0...<sLen]) (&mut kexOutBuf)

/- Encode an SFTP `FXP_HANDLE` reply into `sftpOutBuf`. -/
public mp def encodeSftpHandleBuf2 (sftpOutBuf : &mut Arr UInt8 1024) (reqId slot : UInt32)
  ensures result ≤ 1024 : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) 13
  Codec.writeU8 (&mut w) fxpHandle
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeBE4 (&mut w) 4
  Codec.writeBE4 (&mut w) slot.toUInt64
  return w.pos

/- Send an SFTP `FXP_HANDLE` reply for 4-byte handle `slot`. -/
public mp def sftpReplyHandle (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) (sftpOutBuf : &mut Arr UInt8 1024)
  (kexOutBuf : &mut Arr UInt8 1920) (reqId slot : UInt32) ensures
  cs'.active = cs.active : Result Unit Unit := do
  let sLen := encodeSftpHandleBuf2 (&mut sftpOutBuf) reqId slot
  if sLen > 1024 then
    return err ()
  return sftpSendLarge outFd (&mut io) (&mut cs) (&encBytes) (&decBytes)
    (&sftpOutBuf[0...<sLen]) (&mut kexOutBuf)

/- Encode an SFTP `FXP_DATA` reply into `sftpOutBuf`. -/
public mp def encodeSftpDataBuf (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt32)
  (dataBuf : &[UInt8]) requires dataBuf.len ≤ 512 ensures result ≤ 1024 : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) (9 + dataBuf.len).toUInt64
  Codec.writeU8 (&mut w) fxpData
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeLengthPrefixed (&mut w) dataBuf
  return w.pos

/- Send an SFTP `FXP_DATA` reply with `n` bytes from `dataBuf`. -/
public mp def sftpReplyData (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) (sftpOutBuf : &mut Arr UInt8 1024)
  (kexOutBuf : &mut Arr UInt8 1920) (reqId : UInt32) (dataBuf : &[UInt8]) requires
  dataBuf.len ≤ 512 ensures cs'.active = cs.active : Result Unit Unit := do
  let sLen := encodeSftpDataBuf (&mut sftpOutBuf) reqId dataBuf
  if sLen > 1024 then
    return err ()
  return sftpSendLarge outFd (&mut io) (&mut cs) (&encBytes) (&decBytes)
    (&sftpOutBuf[0...<sLen]) (&mut kexOutBuf)

/- Handle one SFTP packet or `SSH_MSG_CHANNEL_CLOSE` in jailed filesystem mode.
Returns `ok true` when the channel is closed, `ok false` to continue serving. -/
/- Unwrap `SSH_MSG_CHANNEL_DATA` SFTP payload into `sftpBuf`, returning its length `sl`. -/
public mp def serverUnwrapSftpReq (pkt : &[UInt8]) (sftpBuf : &mut Arr UInt8 1024)
  ensures (∀ sl, result = ok sl → sftpHdrLen ≤ sl ∧ sl ≤ 1024) : Result Unit usize := do
  let crSlice := pkt
  let mut cr := crSlice.reader
  let _ := try? Codec.readU8 (&mut cr)
  let _ := try? Codec.readBE4 (&mut cr)
  let sl := try? Codec.readLengthPrefixed (&mut cr) 1024 (&mut sftpBuf[0...<1024])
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
  let mut nameEnd : usize := 19
  if 19 < nb && nb ≤ 512 then
    let mut foundNul := false
    for idx in 19...<512 invariant _ _ => nameEnd' ≤ 512 do
      if idx < nb && !foundNul && dentBuf[idx] == 0 then
        nameEnd := idx
        foundNul := true
  let nameLen := if nameEnd > 19 && nameEnd ≤ 512 then nameEnd - 19 else 0
  Codec.writeLengthPrefixed (&mut w) (&dentBuf[19...<19 + nameLen])
  Codec.writeLengthPrefixed (&mut w) (&dentBuf[19...<19 + nameLen])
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
public mp def encodeSftpRealpathName (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt32)
  ensures result ≤ 1024 : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) 23
  Codec.writeU8 (&mut w) fxpName
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeBE4 (&mut w) 1
  Codec.writeLengthPrefixed (&mut w) (&".")
  Codec.writeLengthPrefixed (&mut w) (&".")
  Codec.writeBE4 (&mut w) 0
  return w.pos

/- Handle SFTP `FXP_OPEN` and `FXP_OPENDIR` in jailed filesystem mode. -/
set_option maxRecDepth 2048 in
public mp def serverSftpHandleOpen (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧
  sl64 ≤ 1024 ensures Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.auth = r.auth ∧ r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.hostSk = r.hostSk ∧ r'.hostPk = r.hostPk ∧
  r'.expectedUserPk = r.expectedUserPk ∧ r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen : Result Unit Bool := do
  let sl := sl64.toUsize
  let mut relBuf : Arr UInt8 256 := .replicate _ 0
  let mut pflags : UInt64 := 0
  let relLen := try? decodeSftpPathReq (&r.sftpBuf[sftpHdrLen...<sl]) (&mut relBuf) (&mut pflags)
    (pktType == fxpOpen)
  let mut joined : Arr UInt8 256 := .replicate _ 0
  match validateAndJoinJailedPath (&r.cfg.rootPath[0...<r.cfg.rootLen.toUsize])
      (&relBuf[0...<relLen]) (&mut joined) with
  | err _ =>
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxPermDenied
    return ok false
  | ok jLen =>
    let isDir := pktType == fxpOpendir
    let mut openFlags : UInt64 := oRdonly ||| oDirectory
    if !isDir then
      let mut rwFlag : UInt64 := oRdonly
      if (pflags &&& sftpFxfRead) != 0 && (pflags &&& sftpFxfWrite) != 0 then
        rwFlag := oRdwr
      else if (pflags &&& sftpFxfWrite) != 0 then
        rwFlag := oWronly
      let cFlag : UInt64 := if (pflags &&& sftpFxfCreat) != 0 then oCreat else 0
      let tFlag : UInt64 := if (pflags &&& sftpFxfTrunc) != 0 then oTrunc else 0
      openFlags := rwFlag ||| cFlag ||| tFlag
    match tryOpen (&joined[0...<jLen]) openFlags (if isDir then 0 else 0o644) with
    | err _ =>
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxNoSuchFile
      return ok false
    | ok fd =>
      let mut okAlloc := false
      let slot := HandleTable.alloc (&mut r.handles) isDir (&mut okAlloc)
      if !okAlloc || slot ≥ 16 then
        match tryClose fd with
        | ok _ =>
          try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
            (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxFailure
          return ok false
        | err _ =>
          try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
            (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxFailure
          return ok false
      r.handleFds[slot.toUsize] := fd
      try? sftpReplyHandle r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId slot
      return ok false

/- Handle SFTP `FXP_WRITE` in jailed filesystem mode. -/
set_option maxRecDepth 2048 in
public mp def serverSftpHandleWrite (r : &mut ServerRoot) (reqId : UInt32) (sl64 : UInt64)
  requires Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧ sl64 ≤ 1024 ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.auth = r.auth ∧ r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧ r'.chan = r.chan ∧
  r'.hostSk = r.hostSk ∧ r'.hostPk = r.hostPk ∧
  r'.expectedUserPk = r.expectedUserPk ∧ r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen : Result Unit Bool := do
  let sl := sl64.toUsize
  let mut offset : UInt64 := 0
  let mut dataBuf : Arr UInt8 512 := .replicate _ 0
  let mut dLen64 : UInt64 := 0
  let slot64 := try? decodeSftpWriteReq (&r.sftpBuf[sftpHdrLen...<sl]) (&mut offset) (&mut dataBuf) (&mut dLen64)
  let dLen := dLen64.toUsize
  if slot64 ≥ 16 || dLen > 512 then
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxFailure
    return ok false
  let slot := slot64.toUInt32
  let mut okIo := false
  HandleTable.checkIo (&mut r.handles) slot offset dLen.toUInt32 false (&mut okIo)
  if !okIo then
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxFailure
    return ok false
  match tryPwrite r.handleFds[slot.toUsize] (&dataBuf[0...<dLen]) offset with
  | err _ =>
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxFailure
    return ok false
  | ok _ =>
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpStatusCodeOk
    return ok false

/- Handle SFTP `FXP_READ` in jailed filesystem mode. -/
set_option maxRecDepth 2048 in
public mp def serverSftpHandleRead (r : &mut ServerRoot) (reqId : UInt32) (sl64 : UInt64)
  requires Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧ sl64 ≤ 1024 ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.auth = r.auth ∧ r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧ r'.chan = r.chan ∧
  r'.hostSk = r.hostSk ∧ r'.hostPk = r.hostPk ∧
  r'.expectedUserPk = r.expectedUserPk ∧ r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen : Result Unit Bool := do
  let sl := sl64.toUsize
  let mut offset : UInt64 := 0
  let mut reqLen64 : UInt64 := 0
  let slot64 := try? decodeSftpReadReq (&r.sftpBuf[sftpHdrLen...<sl]) (&mut offset) (&mut reqLen64)
  if slot64 ≥ 16 then
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxFailure
    return ok false
  let slot := slot64.toUInt32
  let wantLen : usize := if reqLen64 > 512 then 512 else reqLen64.toUsize
  let mut okIo := false
  HandleTable.checkIo (&mut r.handles) slot offset wantLen.toUInt32 false (&mut okIo)
  if !okIo then
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxFailure
    return ok false
  let mut dataBuf : Arr UInt8 512 := .replicate _ 0
  match tryPread r.handleFds[slot.toUsize] (&mut dataBuf) wantLen offset with
  | err _ =>
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxFailure
    return ok false
  | ok nr =>
    if nr == 0 || nr > 512 then
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxEof
      return ok false
    try? sftpReplyData r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId (&dataBuf[0...<nr])
    return ok false

/- Handle SFTP `FXP_CLOSE`, `FXP_READ`, and `FXP_WRITE`. -/
public mp def serverSftpHandleIo (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧ sl64 ≤ 1024 ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.auth = r.auth ∧ r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧ r'.chan = r.chan ∧
  r'.hostSk = r.hostSk ∧ r'.hostPk = r.hostPk ∧
  r'.expectedUserPk = r.expectedUserPk ∧ r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen : Result Unit Bool := do
  if pktType == fxpClose then
    let sl := sl64.toUsize
    let slot64 := try? decodeSftpSlotReq (&r.sftpBuf[sftpHdrLen...<sl])
    if slot64 ≥ 16 then
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxFailure
      return ok false
    let slot := slot64.toUInt32
    let fd := r.handleFds[slot.toUsize]
    let mut okClose := false
    HandleTable.close (&mut r.handles) slot (&mut okClose)
    if !okClose then
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxFailure
      return ok false
    match tryClose fd with
    | ok _ =>
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpStatusCodeOk
      return ok false
    | err _ =>
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpStatusCodeOk
      return ok false
  if pktType == fxpRead then
    return serverSftpHandleRead (&mut r) reqId sl64
  return serverSftpHandleWrite (&mut r) reqId sl64

/- Send an SFTP `FXP_NAME` reply for a `getdents64` record in `dentBuf[0...<nb]`. -/
public mp def sftpReplyReaddir (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) (sftpOutBuf : &mut Arr UInt8 1024)
  (kexOutBuf : &mut Arr UInt8 1920) (reqId : UInt32) (dentBuf : &Arr UInt8 512) (nb64 : UInt64)
  ensures cs'.active = cs.active : Result Unit Unit := do
  if nb64 > 512 then
    return err ()
  let total := encodeSftpReaddirName (&mut sftpOutBuf) reqId (&dentBuf) nb64.toUsize
  if total > 1024 then
    return err ()
  return sftpSendLarge outFd (&mut io) (&mut cs) (&encBytes) (&decBytes)
    (&sftpOutBuf[0...<total]) (&mut kexOutBuf)

/- Send an SFTP `FXP_NAME` reply for `FXP_REALPATH` (`"."`). -/
public mp def sftpReplyRealpath (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) (sftpOutBuf : &mut Arr UInt8 1024)
  (kexOutBuf : &mut Arr UInt8 1920) (reqId : UInt32)
  ensures cs'.active = cs.active : Result Unit Unit := do
  let total := encodeSftpRealpathName (&mut sftpOutBuf) reqId
  if total > 1024 then
    return err ()
  return sftpSendLarge outFd (&mut io) (&mut cs) (&encBytes) (&decBytes)
    (&sftpOutBuf[0...<total]) (&mut kexOutBuf)

/- Read directory entries from `r.handleFds[slot]` and send `FXP_NAME` or `FXP_EOF`. -/
set_option maxRecDepth 2048 in
public mp def serverSftpDoReaddirSend (r : &mut ServerRoot) (reqId : UInt32) (slot64 : UInt64)
  requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ slot64 < 16 ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.auth = r.auth ∧ r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.hostSk = r.hostSk ∧ r'.hostPk = r.hostPk ∧
  r'.expectedUserPk = r.expectedUserPk ∧ r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen : Result Unit Bool := do
  let mut dentBuf : Arr UInt8 512 := .replicate _ 0
  match tryGetdents64 r.handleFds[slot64.toUsize] (&mut dentBuf) with
  | err _ =>
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxFailure
    return ok false
  | ok nb =>
    if nb == 0 then
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxEof
      return ok false
    if nb > 512 then
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxEof
      return ok false
    try? sftpReplyReaddir r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId (&dentBuf) nb.toUInt64
    return ok false

/- Handle SFTP `FXP_READDIR` in jailed filesystem mode. -/
public mp def serverSftpDoReaddir (r : &mut ServerRoot) (reqId : UInt32) (sl64 : UInt64)
  requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧ sl64 ≤ 1024
  ensures Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.auth = r.auth ∧ r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.hostSk = r.hostSk ∧ r'.hostPk = r.hostPk ∧
  r'.expectedUserPk = r.expectedUserPk ∧ r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen : Result Unit Bool := do
  let sl := sl64.toUsize
  let slot64 := try? decodeSftpSlotReq (&r.sftpBuf[sftpHdrLen...<sl])
  if slot64 ≥ 16 || !r.handles.active[slot64.toUsize] || !r.handles.isDir[slot64.toUsize] then
    try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxFailure
    return ok false
  return serverSftpDoReaddirSend (&mut r) reqId slot64

/- Handle SFTP `FXP_READDIR` and `FXP_REALPATH`. -/
public mp def serverSftpHandleReaddir (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧
  sl64 ≤ 1024 ensures Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.auth = r.auth ∧ r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.hostSk = r.hostSk ∧ r'.hostPk = r.hostPk ∧
  r'.expectedUserPk = r.expectedUserPk ∧ r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen : Result Unit Bool := do
  if pktType == fxpReaddir then
    return serverSftpDoReaddir (&mut r) reqId sl64
  if pktType == fxpRealpath then
    try? sftpReplyRealpath r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId
    return ok false
  try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
    (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxOpUnsupported
  return ok false

/- Handle SFTP `FXP_LSTAT`/`FXP_STAT`, `FXP_FSTAT`, `FXP_READDIR`, and `FXP_REALPATH`. -/
set_option maxRecDepth 2048 in
public mp def serverSftpHandleStatDir (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧
  sl64 ≤ 1024 ensures Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.auth = r.auth ∧ r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.hostSk = r.hostSk ∧ r'.hostPk = r.hostPk ∧
  r'.expectedUserPk = r.expectedUserPk ∧ r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen : Result Unit Bool := do
  let sl := sl64.toUsize
  if pktType == 7 || pktType == 17 then
    let mut relBuf : Arr UInt8 256 := .replicate _ 0
    let mut unusedFlags : UInt64 := 0
    let relLen := try? decodeSftpPathReq (&r.sftpBuf[sftpHdrLen...<sl]) (&mut relBuf) (&mut unusedFlags) false
    let mut joined : Arr UInt8 256 := .replicate _ 0
    match validateAndJoinJailedPath (&r.cfg.rootPath[0...<r.cfg.rootLen.toUsize])
        (&relBuf[0...<relLen]) (&mut joined) with
    | err _ =>
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxPermDenied
      return ok false
    | ok jLen =>
      let mut st16 : Arr UInt8 16 := .replicate _ 0
      match tryLstatPath (&joined[0...<jLen]) (&mut st16) with
      | err _ =>
        try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
          (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxNoSuchFile
        return ok false
      | ok _ =>
        try? sftpReplyAttrs r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
          (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId (&st16)
        return ok false
  if pktType == fxpFstat then
    let slot64 := try? decodeSftpSlotReq (&r.sftpBuf[sftpHdrLen...<sl])
    if slot64 ≥ 16 || !r.handles.active[slot64.toUsize] then
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxFailure
      return ok false
    let mut st16 : Arr UInt8 16 := .replicate _ 0
    match tryFstatSize r.handleFds[slot64.toUsize] (&mut st16) with
    | err _ =>
      try? sftpReplyStatus r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId sftpFxFailure
      return ok false
    | ok _ =>
      try? sftpReplyAttrs r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.sftpOutBuf) (&mut r.kexOutBuf) reqId (&st16)
      return ok false
  return serverSftpHandleReaddir (&mut r) pktType reqId sl64

/- Unwrap `SSH_MSG_CHANNEL_DATA` SFTP payload into `sftpBuf` and parse its `SftpHdr`. -/
public mp def serverParseSftpReq (pkt : &[UInt8]) (sftpBuf : &mut Arr UInt8 1024)
  (slOut : &mut UInt64) ensures
  (∀ h, result = ok h → sftpHdrLen ≤ slOut' ∧ slOut' ≤ 1024) : Result Unit SftpHdr := do
  let sl := try? serverUnwrapSftpReq pkt (&mut sftpBuf)
  slOut := sl.toUInt64
  let srSlice := &sftpBuf[0...<sl]
  let mut sr := srSlice.reader
  return parseSftpHdr (&mut sr)

/- Close all active SFTP file/directory handles on channel close. -/
public mp def serverSftpCloseAllHandles (handles : &mut Sftp.HandleTable)
  (handleFds : &Arr UInt64 16) ensures True : Unit := do
  for i in 0...<16 invariant _ _ => True do
    if handles.active[i] then
      match tryClose handleFds[i] with
      | ok _ => handles.active[i] := false
      | err _ => handles.active[i] := false

/- Close all handles and send `SSH_MSG_CHANNEL_CLOSE` reply. -/
public mp def serverSftpHandleClose (r : &mut ServerRoot) requires
  r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  Sftp.Channel.Wf r'.chan ∧
  r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧ r'.auth = r.auth ∧
  r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ (result = ok false → r'.chan = r.chan) ∧
  r'.hostSk = r.hostSk ∧ r'.hostPk = r.hostPk ∧ r'.expectedUserPk = r.expectedUserPk ∧
  r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen ∧
  (result = ok true → r'.chan.phase.toNat = 3) : Result Unit Bool := do
  serverSftpCloseAllHandles (&mut r.handles) (&r.handleFds)
  Sftp.Channel.closeChan (&mut r.chan)
  let mut cl : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelClose (&mut cl)
  try? serverSendPkt r.outFd (&cl[0...<sessionChannelCtrlLen]) (&mut r.io) (&mut r.cipher)
    (&r.encKeyBytes) (&r.decKeyBytes)
  return ok true

/- Dispatch a parsed SFTP request `(pktType, reqId, sl64)` in jailed SFTP mode. -/
public mp def serverSftpDispatchPkt (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧
  sl64 ≤ 1024 ensures Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.auth = r.auth ∧ r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.hostSk = r.hostSk ∧ r'.hostPk = r.hostPk ∧
  r'.expectedUserPk = r.expectedUserPk ∧ r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen : Result Unit Bool := do
  if pktType == fxpOpen || pktType == fxpOpendir then
    return serverSftpHandleOpen (&mut r) pktType reqId sl64
  if pktType == fxpClose || pktType == fxpRead || pktType == fxpWrite then
    return serverSftpHandleIo (&mut r) pktType reqId sl64
  return serverSftpHandleStatDir (&mut r) pktType reqId sl64

/- Receive an SSH channel packet and, if it is `SSH_MSG_CHANNEL_DATA`, unwrap its
SFTP payload into `r.sftpBuf` and return its length. -/
public mp def serverRecvSftpPkt (r : &mut ServerRoot) (msgTypeOut : &mut UInt8) requires
  r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.auth = r.auth ∧ r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧ r'.chan = r.chan ∧
  r'.hostSk = r.hostSk ∧ r'.hostPk = r.hostPk ∧ r'.expectedUserPk = r.expectedUserPk ∧
  r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen ∧
  (∀ sl, result = ok sl → (msgTypeOut' = sshMsgChannelData.toNat → 9 ≤ sl) ∧ sl ≤ 1024) :
  Result Unit UInt64 := do
  let n := try? serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  let msgType := r.io.pkt[0]
  msgTypeOut := msgType
  if msgType != sshMsgChannelData then
    return ok 0
  let sl := try? serverUnwrapSftpReq (&r.io.pkt[0...<n]) (&mut r.sftpBuf)
  return ok sl.toUInt64

/- Dispatch a received SSH channel message `(msgType, pktType, reqId, sl64)` in jailed SFTP mode. -/
public mp def serverSftpDispatchBody (r : &mut ServerRoot) (msgType : UInt8)
  (pktType : UInt8) (reqId : UInt32) (sl64 : UInt64) requires
  r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ sl64 ≤ 1024 ensures
  Sftp.Channel.Wf r'.chan ∧
  r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧ r'.auth = r.auth ∧
  r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ (result = ok false → r'.chan = r.chan) ∧
  r'.hostSk = r.hostSk ∧ r'.hostPk = r.hostPk ∧ r'.expectedUserPk = r.expectedUserPk ∧
  r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen ∧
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
  Sftp.Channel.Wf r'.chan ∧
  r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧ r'.auth = r.auth ∧
  r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ (result = ok false → r'.chan = r.chan) ∧
  r'.hostSk = r.hostSk ∧ r'.hostPk = r.hostPk ∧ r'.expectedUserPk = r.expectedUserPk ∧
  r'.ptyCmdLen = r.ptyCmdLen ∧ r'.ptyOpen = r.ptyOpen ∧
  (result = ok true → r'.chan.phase.toNat = 3) : Result Unit Bool := do
  let mut msgType : UInt8 := 0
  let sl64 := try? serverRecvSftpPkt (&mut r) (&mut msgType)
  if msgType == sshMsgChannelData then
    if sl64 < 9 || sl64 > 1024 then
      return err ()
    let hdr := try? serverParseSftpHdrFromBuf (&r.sftpBuf) sl64
    return serverSftpDispatchBody (&mut r) msgType hdr.pktType hdr.reqId sl64
  return serverSftpDispatchBody (&mut r) msgType 0 0 sl64

/- Fill a 32-byte `Secret UInt8` key buffer with `val`. -/
public mp def fillSecretKey32 (val : UInt8) (out : &mut Arr (Secret UInt8) 32) : Unit := do
  for i in 0...<32 do
    out[i] := val

/- Load server host key from `--host-key` CLI flag. -/
set_option maxRecDepth 2048 in
public mp def serverInitHostKey (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (keyScratchA keyScratchB : &mut Arr UInt8 1024) (keyScratchBin : &mut Arr UInt8 768)
  (keyScratchPriv : &mut Arr UInt8 512) (hostSk hostPk : &mut Arr UInt8 32)
  requires cmdLen ≤ 4096 ensures True : Result Unit Unit := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--host-key") (&mut valBuf) with
  | ok klen =>
    if klen ≤ 255 then
      return loadOpenSshEd25519Key (&valBuf[0...<klen]) (&mut keyScratchA) (&mut keyScratchB)
        (&mut keyScratchBin) (&mut keyScratchPriv) (&mut hostSk) (&mut hostPk)
    else
      return err ()
  | err _ =>
    return ok ()

/- Load `authorized_keys` from `--authorized-keys` CLI flag. -/
set_option maxRecDepth 2048 in
public mp def serverInitAuthKeys (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (keyScratchA : &mut Arr UInt8 1024) (expectedUserPk : &mut Arr UInt8 32)
  requires cmdLen ≤ 4096 ensures True : Result Unit Unit := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--authorized-keys") (&mut valBuf) with
  | ok alen =>
    if alen ≤ 255 then
      return loadAuthorizedEd25519Key (&valBuf[0...<alen]) (&mut keyScratchA) (&mut expectedUserPk)
    else
      return err ()
  | err _ =>
    return ok ()

/- Load server host key and authorized_keys from CLI flags. -/
public mp def serverInitLoadKeys (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (keyScratchA keyScratchB : &mut Arr UInt8 1024) (keyScratchBin : &mut Arr UInt8 768)
  (keyScratchPriv : &mut Arr UInt8 512) (hostSk hostPk expectedUserPk : &mut Arr UInt8 32)
  requires cmdLen ≤ 4096 ensures True : Result Unit Unit := do
  try? serverInitHostKey (&cmdBuf) cmdLen (&mut keyScratchA) (&mut keyScratchB)
    (&mut keyScratchBin) (&mut keyScratchPriv) (&mut hostSk) (&mut hostPk)
  return serverInitAuthKeys (&cmdBuf) cmdLen (&mut keyScratchA) (&mut expectedUserPk)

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
  ServerRoot.Inv r' ∧ r'.phase = r.phase ∧ r'.ptyOpen = r.ptyOpen ∧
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

/- Parse CLI flags `--listen`, `--root`, `--host-key`, `--authorized-keys`, returning `rootLen`. -/
public mp def serverInitFromArgs (cmdBuf : &mut Arr UInt8 4096)
  (keyScratchA keyScratchB : &mut Arr UInt8 1024) (keyScratchBin : &mut Arr UInt8 768)
  (keyScratchPriv : &mut Arr UInt8 512) (hostSk hostPk expectedUserPk : &mut Arr UInt8 32)
  (tcpMode : &mut Bool) (listenPort : &mut UInt64) (hasRoot : &mut Bool)
  (rootPath : &mut Arr UInt8 256)
  ensures ∀ l, result = ok l → l ≤ 255 : Result Unit usize := do
  let cmdLen := Args.readCmdline (&mut cmdBuf)
  try? serverInitListenPort (&cmdBuf) cmdLen (&mut tcpMode) (&mut listenPort)
  let rlen := try? serverInitRootPath (&cmdBuf) cmdLen (&mut hasRoot) (&mut rootPath)
  try? serverInitLoadKeys (&cmdBuf) cmdLen (&mut keyScratchA) (&mut keyScratchB)
    (&mut keyScratchBin) (&mut keyScratchPriv) (&mut hostSk) (&mut hostPk) (&mut expectedUserPk)
  return ok rlen

/- Derive default host and expected user Ed25519 keypairs. -/
public mp def serverInitDefaultKeys (hostSk hostPk expectedUserPk : &mut Arr UInt8 32)
  ensures True : Unit := do
  let mut hostSkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  fillSecretKey32 0x31 (&mut hostSkSec)
  releaseArr32 (&hostSkSec) (&mut hostSk)
  let mut hostPkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  Ed25519.edDerivePk (&mut hostPkSec) (&hostSkSec)
  releaseArr32 (&hostPkSec) (&mut hostPk)
  let mut userSkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  fillSecretKey32 0x42 (&mut userSkSec)
  let mut userPkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  Ed25519.edDerivePk (&mut userPkSec) (&userSkSec)
  releaseArr32 (&userPkSec) (&mut expectedUserPk)

/- Initialise `ServerRoot` from CLI arguments and OpenSSH key files. -/
set_option maxRecDepth 2048 in
public mp def serverInit (r : &mut ServerRoot) ensures
  ServerRoot.Inv r' : Unit := do
  r.closed := false
  r.failed := false
  r.phase := .init
  r.outFd := stdoutFd
  r.listenFd := 0
  r.transport := ⟨.init, 0, 0⟩
  r.auth := ⟨.ready, 0, sessionAuthMaxAttempts, false⟩
  r.chan := Sftp.Channel.mk 0 0 0 sessionChannelInitWin 0 sessionChannelMaxPkt false false
  r.handleSlot := 0
  r.vcLen := 0
  r.vsLen := 0
  r.icLen := 0
  r.isLen := 0
  r.ptyOpen := false
  r.ptyMasterFd := 0
  r.childPid := 0
  r.hasPty := false
  r.ptyRows := 24
  r.ptyCols := 80
  r.ptyCmdLen := 0
  r.remoteEof := false
  r.localEof := false
  HandleTable.reset (&mut r.handles)
  Input.start (&mut r.io.inp) stdinFd
  CipherState.init (&mut r.cipher)
  zeroizeBytes32 (&mut r.encKeyBytes)
  zeroizeBytes32 (&mut r.decKeyBytes)
  serverInitDefaultKeys (&mut r.hostSk) (&mut r.hostPk) (&mut r.expectedUserPk)
  let mut tcpMode := false
  let mut listenPort : UInt64 := 0
  let mut hasRoot := false
  let mut rootPath : Arr UInt8 256 := .replicate _ 0
  let mut rootLen : usize := 0
  let mut initOk := true
  match serverInitFromArgs (&mut r.cmdBuf) (&mut r.keyScratchA) (&mut r.keyScratchB)
      (&mut r.keyScratchBin) (&mut r.keyScratchPriv) (&mut r.hostSk) (&mut r.hostPk)
      (&mut r.expectedUserPk) (&mut tcpMode) (&mut listenPort) (&mut hasRoot)
      (&mut rootPath) with
  | ok rl =>
    rootLen := rl
    initOk := true
  | err _ => initOk := false
  if !initOk then
    tcpMode := true
    listenPort := 0
  ServerConfig.init (&mut r.cfg) tcpMode listenPort hasRoot (&rootPath) rootLen.toUInt64

/- Run `.sftpOpen` step of the SSH/SFTP server reactor. -/
public mp def serverStepSftpOpen (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .sftpOpen ensures ServerRoot.Inv r' : Unit := do
  if r.cfg.hasRoot then
    match serverSftpDispatch (&mut r) with
    | err _ =>
      zeroizeBytes32 (&mut r.encKeyBytes);
      zeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok done =>
      if done then
        zeroizeBytes32 (&mut r.encKeyBytes);
        zeroizeBytes32 (&mut r.decKeyBytes);
        CipherState.zeroize (&mut r.cipher);
        r.phase := .closed;
        r.closed := true
      else
        r.phase := .sftpOpen
  else
    match
      serverSftpOpen r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.handles) (&mut r.bufA) (&mut r.bufB) (&mut r.bufC) (&mut r.handleSlot) with
    | err _ =>
      zeroizeBytes32 (&mut r.encKeyBytes);
      zeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .sftpHandleOpen

/- Send `SSH_MSG_CHANNEL_EOF` on channel 0. -/
public mp def serverSendChannelEof (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) ensures cs'.active = cs.active : Result Unit Unit := do
  let mut eofBuf : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelEof (&mut eofBuf)
  return serverSendPkt outFd (&eofBuf[0...<sessionChannelCtrlLen]) (&mut io)
    (&mut cs) (&encBytes) (&decBytes)

/- Send `SSH_MSG_CHANNEL_CLOSE` on channel 0 without mutating `Sftp.Channel`. -/
public mp def serverSendChannelCloseOnly (outFd : UInt64) (io : &mut IoStream)
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32) ensures
  cs'.active = cs.active : Result Unit Unit := do
  let mut cl : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelClose (&mut cl)
  return serverSendPkt outFd (&cl[0...<sessionChannelCtrlLen]) (&mut io)
    (&mut cs) (&encBytes) (&decBytes)

/- Close PTY master, reap child process, and zeroize keys without mutating `ServerRoot`. -/
public mp def serverFinishShellCleanup (outFd : UInt64) (io : &mut IoStream)
  (cs : &mut CipherState) (encKeyBytes decKeyBytes : &mut Arr UInt8 32)
  (ptyOpen : Bool) (ptyMasterFd childPid : UInt64) (isFailure localEof : Bool)
  ensures cs'.active = false : Unit := do
  if !isFailure then
    if !localEof then
      match serverSendChannelEof outFd (&mut io) (&mut cs) (&encKeyBytes) (&decKeyBytes) with
      | ok _ => let _ := 0
      | err _ => let _ := 0
    match serverSendChannelCloseOnly outFd (&mut io) (&mut cs) (&encKeyBytes) (&decKeyBytes) with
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
  zeroizeBytes32 (&mut encKeyBytes)
  zeroizeBytes32 (&mut decKeyBytes)
  CipherState.zeroize (&mut cs)

/- Close PTY master, reap child process, zeroize keys, and transition to `.closed` or `.rejected`. -/
public mp def serverFinishShell (r : &mut ServerRoot) (isFailure : Bool)
  requires ServerRoot.Inv r ∧ (isFailure = false → r.phase = .shellActive)
  ensures ServerRoot.Inv r' : Unit := do
  serverFinishShellCleanup r.outFd (&mut r.io) (&mut r.cipher) (&mut r.encKeyBytes)
    (&mut r.decKeyBytes) r.ptyOpen r.ptyMasterFd r.childPid isFailure r.localEof
  r.ptyOpen := false
  r.childPid := 0
  if !isFailure then
    r.localEof := true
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
  (cs : &mut CipherState) (encKeyBytes decKeyBytes : &Arr UInt8 32)
  (ptsNameBuf : &mut Arr UInt8 32) (cmd : &[UInt8])
  (ptyRows ptyCols : UInt64) (wantReply : Bool) (mfdOut pidOut : &mut UInt64)
  ensures cs'.active = cs.active : Result Unit Unit := do
  if wantReply then
    let mut succ : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
    encodeChannelSuccessBuf (&mut succ)
    match serverSendPkt outFd (&succ[0...<sessionChannelCtrlLen]) (&mut io)
        (&mut cs) (&encKeyBytes) (&decKeyBytes) with
    | err _ => return err ()
    | ok _ =>
      return serverSpawnPtyIo (&mut ptsNameBuf) cmd ptyRows ptyCols (&mut mfdOut) (&mut pidOut)
  return serverSpawnPtyIo (&mut ptsNameBuf) cmd ptyRows ptyCols (&mut mfdOut) (&mut pidOut)

/- Spawn a PTY and `/bin/sh` (`shell` when `ptyCmdLen == 0`, or `/bin/sh -c <cmd>`) without
mutating `ServerRoot`. -/
public mp def serverTrySpawnPtyShell (outFd : UInt64) (io : &mut IoStream)
  (chan : &mut Sftp.Channel) (cipher : &mut CipherState)
  (encKeyBytes decKeyBytes : &Arr UInt8 32) (ptsNameBuf : &mut Arr UInt8 32)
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
    return serverSpawnPtyReplyAndExec outFd (&mut io) (&mut cipher) (&encKeyBytes)
      (&decKeyBytes) (&mut ptsNameBuf) (&ptyCmd[0...<clen]) ptyRows ptyCols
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
  (cipher : &mut CipherState) (encKeyBytes decKeyBytes : &Arr UInt8 32)
  requires True
  ensures cipher'.active = cipher.active : Result Unit Unit := do
  let mut succ : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelSuccessBuf (&mut succ)
  serverSendPkt outFd (&succ[0...<sessionChannelCtrlLen]) (&mut io) (&mut cipher)
    (&encKeyBytes) (&decKeyBytes)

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
  (encKeyBytes decKeyBytes : &Arr UInt8 32) (ptsNameBuf : &mut Arr UInt8 32)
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
    ptyCols := if cols == 0 then 80 else cols.toUInt64
    ptyRows := if rows == 0 then 24 else rows.toUInt64
    if wantReply then
      match serverReplyChannelSuccess outFd (&mut io) (&mut cipher)
          (&encKeyBytes) (&decKeyBytes) with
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
          (&encKeyBytes) (&decKeyBytes) with
      | err _ => return 3
      | ok _ => return 1
  else if kind == reqKindShell then
    let mut mfd : UInt64 := 0
    let mut pid : UInt64 := 0
    match serverTrySpawnPtyShell outFd (&mut io) (&mut chan) (&mut cipher)
        (&encKeyBytes) (&decKeyBytes) (&mut ptsNameBuf) (&ptyCmd) 0
        ptyRows ptyCols wantReply (&mut mfd) (&mut pid) with
    | err _ => return 3
    | ok _ =>
      ptyMasterFd := mfd
      ptyOpen := true
      childPid := pid
      return 2
  else if kind == reqKindExec then
    if str1Len == 0 then
      return 3
    else if str1Len > 255 then
      return 3
    else
      let mut mfd : UInt64 := 0
      let mut pid : UInt64 := 0
      match serverTrySpawnPtyShell outFd (&mut io) (&mut chan) (&mut cipher)
          (&encKeyBytes) (&decKeyBytes) (&mut ptsNameBuf) (&ptyCmd) str1Len
          ptyRows ptyCols wantReply (&mut mfd) (&mut pid) with
      | err _ => return 3
      | ok _ =>
        ptyMasterFd := mfd
        ptyOpen := true
        childPid := pid
        return 2
  else if kind == reqKindEnv then
    if wantReply then
      match serverReplyChannelSuccess outFd (&mut io) (&mut cipher)
          (&encKeyBytes) (&decKeyBytes) with
      | err _ => return 3
      | ok _ => return 0
    else
      return 0
  else
    return 3

/- Handle an `SSH_MSG_CHANNEL_REQUEST` in `.channelOpen` (`"pty-req"`, `"sftp"`, `"shell"`,
`"exec"`, `"env"`). -/
public mp def serverStepChannelOpen (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .channelOpen ensures ServerRoot.Inv r' : Unit := do
  let mut kind : UInt8 := 0
  let mut wantReply := false
  let mut cols : UInt32 := 0
  let mut rows : UInt32 := 0
  match serverRecvPkt (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes) with
  | err _ =>
    zeroizeBytes32 (&mut r.encKeyBytes)
    zeroizeBytes32 (&mut r.decKeyBytes)
    CipherState.zeroize (&mut r.cipher)
    r.phase := .rejected
    r.failed := true
    r.closed := true
  | ok n =>
    if n < 1 then
      zeroizeBytes32 (&mut r.encKeyBytes)
      zeroizeBytes32 (&mut r.decKeyBytes)
      CipherState.zeroize (&mut r.cipher)
      r.phase := .rejected
      r.failed := true
      r.closed := true
    else if n > sessionPayloadMax then
      zeroizeBytes32 (&mut r.encKeyBytes)
      zeroizeBytes32 (&mut r.decKeyBytes)
      CipherState.zeroize (&mut r.cipher)
      r.phase := .rejected
      r.failed := true
      r.closed := true
    else
      match serverDecodeChannelReq (&r.io.pkt[0...<n]) (&mut r.ptyCmd) (&mut r.bufB)
          (&mut kind) (&mut wantReply) (&mut cols) (&mut rows) with
      | err _ =>
        zeroizeBytes32 (&mut r.encKeyBytes)
        zeroizeBytes32 (&mut r.decKeyBytes)
        CipherState.zeroize (&mut r.cipher)
        r.phase := .rejected
        r.failed := true
        r.closed := true
      | ok str1Len =>
        if str1Len > 256 then
          zeroizeBytes32 (&mut r.encKeyBytes)
          zeroizeBytes32 (&mut r.decKeyBytes)
          CipherState.zeroize (&mut r.cipher)
          r.phase := .rejected
          r.failed := true
          r.closed := true
        else
          let next := serverHandleChannelReqIo r.outFd (&mut r.io) (&mut r.chan) (&mut r.cipher)
            (&r.encKeyBytes) (&r.decKeyBytes) (&mut r.ptsNameBuf) (&r.ptyCmd) kind wantReply
            cols rows str1Len (&mut r.hasPty) (&mut r.ptyRows) (&mut r.ptyCols)
            (&mut r.ptyOpen) (&mut r.ptyMasterFd) (&mut r.childPid)
          if next == 0 then
            r.phase := .channelOpen
          else if next == 1 then
            r.phase := .sftpReady
          else if next == 2 then
            if kind == reqKindExec then
              r.ptyCmdLen := str1Len.toUsize
            else
              r.ptyCmdLen := 0
            r.phase := .shellActive
          else
            zeroizeBytes32 (&mut r.encKeyBytes)
            zeroizeBytes32 (&mut r.decKeyBytes)
            CipherState.zeroize (&mut r.cipher)
            r.phase := .rejected
            r.failed := true
            r.closed := true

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
        let rows := if d.rows == 0 then 24 else d.rows.toUInt64
        let cols := if d.cols == 0 then 80 else d.cols.toUInt64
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
public mp def serverPollReadPty (outFd : UInt64) (io : &mut IoStream)
  (cs : &mut CipherState) (encKeyBytes decKeyBytes : &Arr UInt8 32)
  (shellInBuf : &mut Arr UInt8 1024) (shellOutBuf : &mut Arr UInt8 sessionPayloadMax)
  (ptyMasterFd revPty : UInt64) (doneOut : &mut Bool)
  ensures cs'.active = cs.active : Unit := do
  if !doneOut && (revPty &&& pollIn) != 0 then
    let n := fdRead ptyMasterFd (&mut shellInBuf[0...<1024])
    if n > 0 && n ≤ 1024 then
      let dlen := n.toUsize
      let plen := buildChannelData1024 (&shellInBuf[0...<dlen]) (&mut shellOutBuf)
      if plen ≥ 1 && plen ≤ sessionPayloadMax then
        match serverSendPkt outFd (&shellOutBuf[0...<plen]) (&mut io)
            (&mut cs) (&encKeyBytes) (&decKeyBytes) with
        | err _ => doneOut := true
        | ok _ => let _ := 0
    else if n == 0 || (n < 0 && n != errAgain) then
      doneOut := true
  else if !doneOut && (revPty &&& (pollHup ||| pollErr)) != 0 then
    doneOut := true

/- Handle `revSock` readiness during `serverStepShellPoll`. -/
public mp def serverPollReadSock (io : &mut IoStream)
  (cs : &mut CipherState) (encKeyBytes decKeyBytes : &Arr UInt8 32)
  (shellInBuf : &mut Arr UInt8 1024) (bufA bufB : &mut Arr UInt8 sessionBannerMax)
  (ptyOpen : Bool) (ptyMasterFd revSock : UInt64)
  (remoteEof doneOut failOut : &mut Bool)
  ensures cs'.active = cs.active : Unit := do
  if !doneOut && (revSock &&& pollIn) != 0 then
    match serverRecvPkt (&mut io) (&mut cs) (&encKeyBytes) (&decKeyBytes) with
    | err _ =>
      doneOut := true
    | ok n =>
      if n < 1 || n > sessionPayloadMax then
        doneOut := true
        failOut := true
      else
        match serverHandleShellPacket (&io.pkt[0...<n]) ptyOpen ptyMasterFd
            (&mut shellInBuf) (&mut bufA) (&mut bufB) with
        | err _ =>
          doneOut := true
          failOut := true
        | ok code =>
          if code == 1 then
            remoteEof := true
          else if code == 2 then
            doneOut := true
  else if !doneOut && (revSock &&& (pollHup ||| pollErr)) != 0 then
    doneOut := true

/- Poll two descriptors, returning `true` on success or `false` on error. -/
public mp def serverPollTwoOk (fd0 ev0 fd1 ev1 timeout : UInt64) (rev0 rev1 : &mut UInt64)
  ensures True : Bool := do
  match pollTwo fd0 ev0 fd1 ev1 timeout (&mut rev0) (&mut rev1) with
  | ok _ => return true
  | err _ => return false

/- One `pollTwo` iteration between encrypted SSH TCP socket and PTY master fd. -/
public mp def serverStepShellPoll (outFd : UInt64) (io : &mut IoStream)
  (cs : &mut CipherState) (encKeyBytes decKeyBytes : &Arr UInt8 32)
  (shellInBuf : &mut Arr UInt8 1024) (shellOutBuf : &mut Arr UInt8 sessionPayloadMax)
  (bufA bufB : &mut Arr UInt8 sessionBannerMax)
  (ptyOpen : Bool) (ptyMasterFd : UInt64)
  (remoteEof doneOut failOut : &mut Bool)
  ensures cs'.active = cs.active : Unit := do
  let mut done := false
  let mut fail := false
  let mut revSock : UInt64 := 0
  let mut revPty : UInt64 := 0
  if !serverPollTwoOk io.inp.fd pollIn ptyMasterFd pollIn 50 (&mut revSock) (&mut revPty) then
    done := true
  serverPollReadPty outFd (&mut io) (&mut cs) (&encKeyBytes) (&decKeyBytes)
    (&mut shellInBuf) (&mut shellOutBuf) ptyMasterFd revPty (&mut done)
  serverPollReadSock (&mut io) (&mut cs) (&encKeyBytes) (&decKeyBytes)
    (&mut shellInBuf) (&mut bufA) (&mut bufB) ptyOpen ptyMasterFd revSock
    (&mut remoteEof) (&mut done) (&mut fail)
  doneOut := done
  failOut := fail

/- Drain one buffered SSH packet from `io` during `.shellActive`. -/
public mp def serverStepShellDrain (io : &mut IoStream)
  (cs : &mut CipherState) (encKeyBytes decKeyBytes : &Arr UInt8 32)
  (shellInBuf : &mut Arr UInt8 1024) (bufA bufB : &mut Arr UInt8 sessionBannerMax)
  (ptyOpen : Bool) (ptyMasterFd : UInt64)
  (remoteEof doneOut failOut : &mut Bool)
  ensures cs'.active = cs.active : Unit := do
  match serverRecvPkt (&mut io) (&mut cs) (&encKeyBytes) (&decKeyBytes) with
  | err _ =>
    doneOut := true
  | ok n =>
    if n < 1 || n > sessionPayloadMax then
      doneOut := true
      failOut := true
    else
      match serverHandleShellPacket (&io.pkt[0...<n]) ptyOpen ptyMasterFd
          (&mut shellInBuf) (&mut bufA) (&mut bufB) with
      | err _ =>
        doneOut := true
        failOut := true
      | ok code =>
        if code == 1 then
          remoteEof := true
        else if code == 2 then
          doneOut := true

/- Poll-based multiplexing step between encrypted SSH TCP socket and PTY master fd. -/
public mp def serverStepShell (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive ensures ServerRoot.Inv r' : Unit := do
  if !r.ptyOpen then
    serverFinishShell (&mut r) true
  else if r.io.inp.pos < r.io.inp.len then
    let mut done := false
    let mut fail := false
    serverStepShellDrain (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.shellInBuf) (&mut r.bufA) (&mut r.bufB) r.ptyOpen r.ptyMasterFd
      (&mut r.remoteEof) (&mut done) (&mut fail)
    if done then
      serverFinishShellCleanup r.outFd (&mut r.io) (&mut r.cipher) (&mut r.encKeyBytes)
        (&mut r.decKeyBytes) r.ptyOpen r.ptyMasterFd r.childPid fail r.localEof
      r.ptyOpen := false
      r.childPid := 0
      if !fail then r.localEof := true
      r.phase := if fail then .rejected else .closed
      r.failed := fail
      r.closed := true
  else
    let mut done := false
    let mut fail := false
    serverStepShellPoll r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
      (&mut r.shellInBuf) (&mut r.shellOutBuf) (&mut r.bufA) (&mut r.bufB)
      r.ptyOpen r.ptyMasterFd (&mut r.remoteEof) (&mut done) (&mut fail)
    if done then
      serverFinishShellCleanup r.outFd (&mut r.io) (&mut r.cipher) (&mut r.encKeyBytes)
        (&mut r.decKeyBytes) r.ptyOpen r.ptyMasterFd r.childPid fail r.localEof
      r.ptyOpen := false
      r.childPid := 0
      if !fail then r.localEof := true
      r.phase := if fail then .rejected else .closed
      r.failed := fail
      r.closed := true

/- Run one SFTP-phase step of the SSH/SFTP server reactor. -/
public mp def serverStepSftp (r : &mut ServerRoot) requires ServerRoot.Inv r ensures
  ServerRoot.Inv r' : Unit := do
  match r.phase with
  | .channelOpen =>
    serverStepChannelOpen (&mut r)
  | .shellActive =>
    serverStepShell (&mut r)
  | .sftpReady =>
    match
      serverSftpInit r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.bufA) (&mut r.bufB) (&mut r.bufC) with
    | err _ =>
      zeroizeBytes32 (&mut r.encKeyBytes);
      zeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .sftpOpen
  | .sftpOpen =>
    serverStepSftpOpen (&mut r)
  | .sftpHandleOpen =>
    match
      serverSftpClose r.outFd (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.handles) (&mut r.chan) (&mut r.bufA) (&mut r.bufB) (&mut r.bufC)
        r.handleSlot with
    | err _ =>
      zeroizeBytes32 (&mut r.encKeyBytes);
      zeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      zeroizeBytes32 (&mut r.encKeyBytes);
      zeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .closed;
      r.closed := true
  | .closed =>
    zeroizeBytes32 (&mut r.encKeyBytes);
    zeroizeBytes32 (&mut r.decKeyBytes);
    CipherState.zeroize (&mut r.cipher);
    r.closed := true
  | _ =>
    zeroizeBytes32 (&mut r.encKeyBytes);
    zeroizeBytes32 (&mut r.decKeyBytes);
    CipherState.zeroize (&mut r.cipher);
    r.phase := .rejected;
    r.closed := true

/- Close PTY master fd if open. -/
public mp def serverClosePtyIfOpen (ptyOpen : Bool) (ptyMasterFd : UInt64)
  requires True ensures True : Unit := do
  if ptyOpen then
    match tryClose ptyMasterFd with
    | ok _ => return ()
    | err _ => return ()

/- Run one step of the SSH/SFTP server reactor. -/
public mp def serverStep (r : &mut ServerRoot) requires ServerRoot.Inv r ensures
  ServerRoot.Inv r' : Unit := do
  if r.closed then
    serverClosePtyIfOpen r.ptyOpen r.ptyMasterFd
    r.ptyOpen := false
    if r.cfg.tcpMode then
      match tryClose r.outFd with
      | ok _ =>
        if r.listenFd != 0 then
          match tryClose r.listenFd with
          | ok _ =>
            let _ := sysExit (if r.failed then 1 else 0)
            return
          | err _ =>
            let _ := sysExit (if r.failed then 1 else 0)
            return
        let _ := sysExit (if r.failed then 1 else 0)
        return
      | err _ =>
        if r.listenFd != 0 then
          match tryClose r.listenFd with
          | ok _ =>
            let _ := sysExit (if r.failed then 1 else 0)
            return
          | err _ =>
            let _ := sysExit (if r.failed then 1 else 0)
            return
        let _ := sysExit (if r.failed then 1 else 0)
        return
    let _ := sysExit (if r.failed then 1 else 0)
    return
  match r.phase with
  | .init =>
    match serverInitTcpAccept (&mut r) with
    | err _ =>
      zeroizeBytes32 (&mut r.encKeyBytes);
      zeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      match serverStageBanner (&mut r) with
      | err _ =>
        zeroizeBytes32 (&mut r.encKeyBytes);
        zeroizeBytes32 (&mut r.decKeyBytes);
        CipherState.zeroize (&mut r.cipher);
        r.phase := .rejected;
        r.failed := true;
        r.closed := true
      | ok _ =>
        r.phase := .bannerExchanged
  | .bannerExchanged =>
    match serverStageKex (&mut r) with
    | err _ =>
      zeroizeBytes32 (&mut r.encKeyBytes);
      zeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .userAuth
  | .userAuth =>
    match
      serverStageAuth r.outFd (&mut r.io) (&mut r.transport) (&mut r.auth) (&mut r.cipher)
        (&r.encKeyBytes) (&r.decKeyBytes) (&r.sessionId) (&r.expectedUserPk)
        (&mut r.signDataBuf) (&mut r.bufB) with
    | err _ =>
      zeroizeBytes32 (&mut r.encKeyBytes);
      zeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .authenticated
  | .authenticated =>
    match
      serverOpenChannel r.outFd (&mut r.io) (&mut r.chan) (&mut r.cipher)
        (&r.encKeyBytes) (&r.decKeyBytes) with
    | err _ =>
      zeroizeBytes32 (&mut r.encKeyBytes);
      zeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .channelOpen
  | _ =>
    serverStepSftp (&mut r)

mp program sshServer units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args,
  Millipede.Lib.Crypto.Sha256, Millipede.Lib.Crypto.Field25519, Millipede.Lib.Crypto.Ed25519,
  Millipede.Lib.Crypto.MlKemNtt, Millipede.Lib.Crypto.MlKem,
  Millipede.Examples.Crypto.CtA, Millipede.Examples.Crypto.Field25519,
  Millipede.Examples.Crypto.X25519, Millipede.Examples.Crypto.Poly1305,
  Millipede.Examples.Crypto.Aead,
  Millipede.Examples.Ssh.Base64, Millipede.Examples.Ssh.Transport, Millipede.Examples.Ssh.KexAuth,
  Millipede.Examples.Ssh.Channel, Millipede.Examples.Ssh.Keys, Millipede.Examples.Ssh.Sftp,
  Millipede.Examples.Ssh.AeadCipher, Millipede.Examples.Ssh.Crypto,
  Millipede.Examples.Ssh.UserAuthCrypto, Millipede.Examples.Ssh.Session](root :
  ServerRoot) init serverInit step serverStep invariant ServerRoot.Inv

end Millipede.Examples.Ssh.Server

mp unit
