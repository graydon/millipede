module

public import Millipede.Examples.Ssh.Crypto
public import Millipede.Examples.Ssh.Session
public import Millipede.Examples.Ssh.UserAuthCrypto

/-!
# End-to-end SSH-2.0 / SFTP v3 client reactor

`sshClient` drives an SSH-2.0 and SFTP v3 / PTY shell/exec session over standard input/output or
TCP: version banner exchange, `KEXINIT` algorithm negotiation, `mlkem768x25519-sha256` KEX with
Ed25519 host key verification and `chacha20-poly1305@openssh.com` AEAD, Ed25519 public-key
user authentication, and SFTP v3 or interactive/exec PTY channel multiplexing.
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

private abbrev clientPtyDefaultCols : UInt64 := 80
private abbrev clientPtyDefaultRows : UInt64 := 24
private abbrev clientPollTimeoutMs : UInt64 := 50

/-- Immutable client configuration loaded at `clientInit` and frozen thereafter. This is data. -/
public structure ClientConfig where
  /-- whether to connect over TCP (`127.0.0.1:<connectPort>`) instead of stdio -/
  tcpMode : Bool
  /-- TCP port to connect to when `tcpMode` is true -/
  connectPort : UInt64
  /-- SFTP test mode: `0` = default, `1` = `--path`, `2` = `--bad-path` (expect reject) -/
  testMode : UInt64
  /-- SFTP test path bytes -/
  testPath : Arr UInt8 256
  /-- length of `testPath` (at most 255) -/
  testPathLen : UInt64
  /-- session mode: `0` = SFTP, `1` = `--shell`, `2` = `--exec` -/
  sessionMode : UInt64
  /-- command bytes for `--exec` -/
  execCmd : Arr UInt8 256
  /-- length of `execCmd` (at most 255) -/
  execCmdLen : UInt64
  /-- whether valid keys (`--key`/`--host-pub` or `--test-keys`) were loaded -/
  keysLoaded : Bool
  /-- whether `--test-keys` was explicitly passed on the CLI -/
  testKeys : Bool
  deriving Data

public abbrev ClientConfig.Step (_a _b : ClientConfig) : Prop := True

/- Initialize `ClientConfig` (sole mutating operation for frozen config fields). -/
public mp def ClientConfig.init (cfg : &mut ClientConfig) (tcpMode : Bool) (connectPort : UInt64)
  (testMode : UInt64) (testPath : &Arr UInt8 256) (testPathLen : UInt64)
  (sessionMode : UInt64) (execCmd : &Arr UInt8 256) (execCmdLen : UInt64)
  (keysMode : UInt8)
  requires testPathLen ≤ 255 ∧ execCmdLen ≤ 255
  ensures cfg'.testPathLen ≤ 255 ∧ cfg'.execCmdLen ≤ 255 : Unit := do
  cfg.tcpMode := tcpMode
  cfg.connectPort := connectPort
  cfg.testMode := testMode
  cfg.sessionMode := sessionMode
  for i in 0...<256 do
    cfg.testPath[i] := testPath[i]
  for i in 0...<256 do
    cfg.execCmd[i] := execCmd[i]
  cfg.testPathLen := testPathLen
  cfg.execCmdLen := execCmdLen
  cfg.keysLoaded := keysMode != 0
  cfg.testKeys := keysMode == 2

mp guard ClientConfig ops [ClientConfig.init] rel ClientConfig.Step

@[grind =]
private theorem channel_wf_init :
    Sftp.Channel.Wf (Sftp.Channel.mk 0 0 0 sessionChannelInitWin 0 sessionChannelMaxPkt false false) = True := by
  simp [Sftp.Channel.Wf, sessionChannelMaxPkt]

/-- Guarded secret state for the SSH/SFTP client (user private key, AEAD keys, plaintext wire). -/
public structure ClientSecret where
  /-- 32-byte client Ed25519 user secret seed -/
  userSk : Arr (Secret UInt8) 32
  /-- 4x32-byte AEAD keys (`encKey`, `decKey`, `encLenKey`, `decLenKey`) -/
  cipherKeys : CipherKeys
  /-- secret plaintext wire scratch buffer for AEAD seal/open -/
  ptSec : Arr (Secret UInt8) sessionWireMax
  deriving Data

mp guard ClientSecret

/-- KEX transcript and public-key identity state for the SSH/SFTP client. -/
public structure ClientTranscript where
  /-- 32-byte session identifier `H` -/
  sessionId : Arr UInt8 32
  /-- 32-byte expected Ed25519 host public key -/
  expectedHostPk : Arr UInt8 32
  /-- 32-byte client Ed25519 user public key -/
  userPk : Arr UInt8 32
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
  /-- whether OpenSSH `kex-strict` was negotiated -/
  strictKex : Bool
  /-- whether peer's `first_kex_packet_follows` guess matched -/
  kexGuessOk : Bool
  deriving Data

/-- Ephemeral KEX scratch buffers for the SSH/SFTP client. -/
public structure ClientKexBufs where
  /-- ML-KEM-768 encapsulation key scratch -/
  ekBuf : Arr UInt8 1184
  /-- hybrid client ephemeral public key `Q_C` -/
  qcBuf : Arr UInt8 1216
  /-- ML-KEM-768 ciphertext scratch -/
  ctBuf : Arr UInt8 1088
  /-- hybrid server ephemeral public key `Q_S` -/
  qsBuf : Arr UInt8 1120
  /-- KEX init output buffer -/
  kexOutBuf : Arr UInt8 1920
  /-- 2400-byte scratch backing ML-KEM-768 decapsulation key -/
  dkPub : Arr UInt8 2400
  /-- 3360-byte scratch backing exchange hash transcript -/
  trPub : Arr UInt8 3360
  /-- CSPRNG scratch buffer -/
  randBuf : Arr UInt8 96
  deriving Data

/-- General-purpose scratch and key-loading buffers for the SSH/SFTP client. -/
public structure ClientScratchBufs where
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
  /-- 512-byte channel request buffer -/
  reqBuf : Arr UInt8 sessionChannelReqMax
  /-- user-auth signature input scratch (public) -/
  signDataBuf : Arr UInt8 512
  /-- user-auth request output buffer -/
  authOutBuf : Arr UInt8 512
  deriving Data

/-- Local TTY and shell/exec multiplexing state for the SSH/SFTP client. -/
public structure ClientPtyState where
  /-- whether local stdin TTY was switched to raw mode -/
  ttyRawActive : Bool
  /-- saved local `termios` for restoring on exit -/
  savedTermios : Arr UInt8 64
  /-- whether `SSH_MSG_CHANNEL_EOF` was sent to server -/
  localEofSent : Bool
  /-- outgoing shell/exec channel data buffer -/
  shellOutBuf : Arr UInt8 sessionPayloadMax
  /-- incoming shell/exec channel data buffer -/
  shellInBuf : Arr UInt8 1024
  deriving Data

/-- Mutable state of the SSH/SFTP client reactor. This is data. -/
public structure ClientRoot where
  /-- frozen client configuration -/
  cfg : ClientConfig
  /-- whether the reactor has finished and is ready to exit -/
  closed : Bool
  /-- whether the session ended with an error or auth rejection -/
  failed : Bool
  /-- current session phase -/
  phase : SessionPhase
  /-- transport state and sequence numbers -/
  transport : TransportSession
  /-- SFTP channel state -/
  chan : Sftp.Channel
  /-- SFTP handle slot allocated by the server -/
  handleSlot : UInt32
  /-- output file descriptor (`stdoutFd` in stdio mode, connected socket in TCP mode) -/
  outFd : UInt64
  /-- buffered input and packet framing buffers -/
  io : IoStream
  /-- AEAD cipher state (active after `NEWKEYS`) -/
  cipher : CipherState
  /-- guarded secret material (`userSk`, `cipherKeys`, `ptSec`) -/
  sec : ClientSecret
  /-- KEX transcript and public-key state -/
  tr : ClientTranscript
  /-- ephemeral KEX scratch buffers -/
  kex : ClientKexBufs
  /-- general-purpose scratch buffers -/
  scratch : ClientScratchBufs
  /-- local TTY and shell/exec multiplexing state -/
  pty : ClientPtyState
  deriving Data

mp guard ClientRoot

/-- Level-1 abstract protocol model of `ClientRoot`, isolating protocol state from
concrete scratch-buffer layouts. This is proof-only data. -/
public structure SshClientModel where
  phase : SessionPhase
  closed : Bool
  failed : Bool
  transportState : TransportState
  cipherActive : Bool
  cipherEpoch : UInt64
  seqSend : UInt64
  seqRecv : UInt64
  chan : Sftp.Channel
  testPathLen : Nat
  execCmdLen : Nat
  vc : List UInt8
  vs : List UInt8
  ic : List UInt8
  is : List UInt8
  sessionId : List UInt8
  expectedHostPk : List UInt8
  userPk : List UInt8

/-- Project concrete `ClientRoot` onto its abstract `SshClientModel`. -/
@[expose]
public def ClientRoot.model (r : ClientRoot) : SshClientModel :=
  { phase := r.phase
    closed := r.closed
    failed := r.failed
    transportState := r.transport.state
    cipherActive := r.cipher.active
    cipherEpoch := r.cipher.epoch
    seqSend := r.cipher.sendSeq
    seqRecv := r.cipher.recvSeq
    chan := r.chan
    testPathLen := r.cfg.testPathLen.toNat
    execCmdLen := r.cfg.execCmdLen.toNat
    vc := r.tr.vcBuf.toList.take r.tr.vcLen
    vs := r.tr.vsBuf.toList.take r.tr.vsLen
    ic := r.tr.icBuf.toList.take r.tr.icLen
    is := r.tr.isBuf.toList.take r.tr.isLen
    sessionId := r.tr.sessionId.toList
    expectedHostPk := r.tr.expectedHostPk.toList
    userPk := r.tr.userPk.toList }

/-- Concrete buffer-length well-formedness on `ClientRoot`. -/
public abbrev ClientRoot.BufWf (r : ClientRoot) : Prop :=
  r.cfg.testPathLen ≤ 255 ∧
  r.cfg.execCmdLen ≤ 255 ∧
  r.tr.vcLen ≤ 64 ∧
  r.tr.vsLen ≤ 64 ∧
  r.tr.icLen ≤ 300 ∧
  r.tr.isLen ≤ 300

/-- Protocol-level invariant on the abstract `SshClientModel`, including `A2` Ed25519
host-key pinning over `sessionId`. -/
public abbrev SshClientModel.Inv (m : SshClientModel) : Prop :=
  Sftp.Channel.Wf m.chan ∧
  (m.phase = .init → m.transportState = .init ∧ m.cipherActive = false) ∧
  (m.phase = .bannerExchanged → m.transportState = .bannerSent ∧ m.cipherActive = false) ∧
  (m.phase = .userAuth → m.transportState = .userAuth ∧ m.cipherActive = true) ∧
  (m.phase.rank ≥ SessionPhase.authenticated.rank ∧ m.phase ≠ .rejected ∧ m.phase ≠ .closed →
    m.transportState = .connected ∧ m.cipherActive = true) ∧
  (m.phase.rank ≥ SessionPhase.sftpReady.rank ∧ m.phase ≠ .rejected ∧ m.phase ≠ .closed →
    m.chan.phase.toNat ≥ 2) ∧
  (m.phase.rank ≥ SessionPhase.userAuth.rank ∧ m.phase ≠ .rejected ∧ m.phase ≠ .closed →
    ∃ (sig64 : List UInt8), sig64.length = 64 ∧
      Ed25519.edVerifySpec m.expectedHostPk m.sessionId sig64 = true)

/-- Coupled invariant relating `ClientRoot.phase` to `transport.state`, `chan`,
transcript lengths, AEAD cipher activation, and `A2` Ed25519 host-key pinning. -/
public abbrev ClientRoot.Inv (r : ClientRoot) : Prop :=
  Sftp.Channel.Wf r.chan ∧
  r.cfg.testPathLen ≤ 255 ∧
  r.cfg.execCmdLen ≤ 255 ∧
  r.tr.vcLen ≤ 64 ∧
  r.tr.vsLen ≤ 64 ∧
  r.tr.icLen ≤ 300 ∧
  r.tr.isLen ≤ 300 ∧
  (r.phase = .init → r.transport.state = .init ∧ r.cipher.active = false) ∧
  (r.phase = .bannerExchanged → r.transport.state = .bannerSent ∧ r.cipher.active = false) ∧
  (r.phase = .userAuth → r.transport.state = .userAuth ∧ r.cipher.active = true) ∧
  (r.phase.rank ≥ SessionPhase.authenticated.rank ∧ r.phase ≠ .rejected ∧ r.phase ≠ .closed →
    r.transport.state = .connected ∧ r.cipher.active = true) ∧
  (r.phase.rank ≥ SessionPhase.sftpReady.rank ∧ r.phase ≠ .rejected ∧ r.phase ≠ .closed →
    r.chan.phase.toNat ≥ 2) ∧
  (r.phase.rank ≥ SessionPhase.userAuth.rank ∧ r.phase ≠ .rejected ∧ r.phase ≠ .closed →
    ∃ (sig64 : List UInt8), sig64.length = 64 ∧
      Ed25519.edVerifySpec r.tr.expectedHostPk.toList r.tr.sessionId.toList sig64 = true)

/-- `ClientRoot.Inv` factors cleanly into the abstract `SshClientModel.Inv` and concrete
`ClientRoot.BufWf`. -/
public theorem ClientRoot.Inv_iff_model (r : ClientRoot) :
    ClientRoot.Inv r ↔ r.model.Inv ∧ r.BufWf := by
  constructor
  · intro h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨⟨h1, h8, h9, h10, h11, h12, h13⟩, ⟨h2, h3, h4, h5, h6, h7⟩⟩
  · rintro ⟨⟨h1, h8, h9, h10, h11, h12, h13⟩, ⟨h2, h3, h4, h5, h6, h7⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/- Zeroize a 32-byte `Secret UInt8` buffer. -/
public mp def clientZeroizeSec32 (buf : &mut Arr (Secret UInt8) 32) : Unit := do
  for i in 0...<32 do
    buf[i] := 0

set_option mp.autoProve false in
mp def clientZeroizeSecretWire32At (buf : &mut Arr (Secret UInt8) sessionWireMax) (off : usize)
  requires off + 32 ≤ sessionWireMax : Unit := do
  for i in 0...<32 invariant _ _ => True do
    buf[off + i] := 0

mp prove clientZeroizeSecretWire32At by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [clientZeroizeSecretWire32At.Pre, sizeMax_eq]
  all_goals first | trivial | omega

/- Zeroize the secret plaintext wire buffer `ptSec`. -/
set_option mp.autoProve false in
public mp def clientZeroizeSecretWire (buf : &mut Arr (Secret UInt8) sessionWireMax) : Unit := do
  for i in 0...<64 invariant _ _ => True do
    let base : usize := i * 32
    clientZeroizeSecretWire32At (&mut buf) base

mp prove clientZeroizeSecretWire by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [clientZeroizeSecretWire.Pre, clientZeroizeSecretWire.Post,
    clientZeroizeSecretWire32At.Pre, sizeMax_eq]
  all_goals first | trivial | omega

/- Copy a 32-byte `Secret UInt8` array. -/
public mp def clientCopySecret32 (src : &Arr (Secret UInt8) 32)
  (dst : &mut Arr (Secret UInt8) 32) : Unit := do
  for i in 0...<32 do
    dst[i] := src[i]

/- Send a packet through `Session.sendStreamPacket` using `CipherKeys` and `ptSec`. -/
public mp def clientSendPkt (outFd : UInt64) (payload : &[UInt8]) (io : &mut IoStream)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  requires 1 ≤ payload.len ∧ payload.len ≤ sessionPayloadMax ensures
  cs'.active = cs.active : Result Unit Unit := do
  return sendStreamPacket outFd payload (&mut io) (&mut cs) (&ck) (&mut ptSec)

/- Receive a packet through `Session.recvStreamPacket` using `CipherKeys` and `ptSec`. -/
public mp def clientRecvPkt (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax) ensures
  cs'.active = cs.active ∧ (∀ n, result = ok n → n ≤ sessionPayloadMax) :
  Result Unit usize := do
  return recvStreamPacket (&mut io) (&mut cs) (&ck) (&mut ptSec)

/- Copy banner bytes up to CR/LF/NUL (max 64 bytes) into `dst`. -/
public mp def clientExtractBannerId (src : &Arr UInt8 sessionBannerMax) (dst : &mut Arr UInt8 64)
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
public mp def clientCopyU8Arr300 (src : &[UInt8]) (dst : &mut Arr UInt8 300) requires
  src.len ≤ 300 ensures result ≤ 300 : usize := do
  let mut i : usize := 0
  for idx in 0...<300
      invariant _ _ => i' ≤ src.len do
    if idx < src.len then
      dst[idx] := src[idx]
      i := idx + 1
  return i

/- Read `len` random bytes into `randBuf[0...<len]` via `getRandom`. -/
public mp def clientReadRandomBytes (randBuf : &mut Arr UInt8 96) (len : usize) requires
  len ≤ 96 : Bool := do
  return getRandom (&mut randBuf[0...<len]) 0 == len.toInt64

/- Read 16 random bytes via `clientReadRandomBytes` and unpack four 32-bit cookie words. -/
public mp def clientGetRandomCookie (randBuf : &mut Arr UInt8 96) (c0 c1 c2 c3 : &mut UInt64)
  requires c0 < 4294967296 ∧ c1 < 4294967296 ∧ c2 < 4294967296 ∧ c3 < 4294967296
  ensures c0' < 4294967296 ∧ c1' < 4294967296 ∧ c2' < 4294967296 ∧ c3' < 4294967296 :
  Result Unit Unit := do
  if !clientReadRandomBytes (&mut randBuf) 16 then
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
public mp def clientStageBanner (r : &mut ClientRoot)
  requires r.transport.state = .init ∧ r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧
    r.tr.icLen ≤ 300 ∧ r.tr.isLen ≤ 300 ensures
  r'.tr.vcLen ≤ 64 ∧ r'.tr.vsLen ≤ 64 ∧ r'.tr.icLen = r.tr.icLen ∧ r'.tr.isLen = r.tr.isLen ∧
  r'.phase = r.phase ∧ r'.chan = r.chan ∧ r'.cfg = r.cfg ∧ r'.cipher.active = r.cipher.active ∧
  (result = ok () → r'.transport.state = .bannerSent) : Result Unit Unit := do
  try? sessionReadBanner (&mut r.io) (&mut r.scratch.bufA)
  r.tr.vsLen := clientExtractBannerId (&r.scratch.bufA) (&mut r.tr.vsBuf)
  try? sessionSendBanner r.outFd false (&mut r.scratch.bufB)
  r.tr.vcLen := clientExtractBannerId (&r.scratch.bufB) (&mut r.tr.vcBuf)
  let _ := try? stepSession (&mut r.transport) true 0
  match r.transport.state with
  | .bannerSent => return ok ()
  | _ => return err ()

/- Check whether `needle` appears in `hay`. -/
public mp def clientSliceContains (hay needle : &[UInt8]) requires
  needle.len ≤ 64 ∧ hay.len ≤ sessionPayloadMax ensures True : Bool := do
  if needle.len == 0 || hay.len < needle.len then
    return false
  let mut found := false
  let limit := hay.len - needle.len + 1
  for i in 0...<2048 invariant _ _ => True do
    if !found && i < limit then
      if sliceEq (&hay[i...<i + needle.len]) needle then
        found := true
  return found

/- Check whether a `KEXINIT` payload advertises `tok` in its `kex_algorithms` namelist. -/
public mp def clientKexInitHasToken (pkt tok : &[UInt8]) requires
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
      return clientSliceContains (&rem[0...<klen.toUsize]) tok

/- Receive server `KEXINIT`, send client `KEXINIT` with random cookie, record `I_S`/`I_C`,
and negotiate algorithms (including `strict-kex` and `first_kex_packet_follows`). -/
public mp def clientExchangeKexInit (r : &mut ClientRoot) requires
  r.transport.state = .bannerSent ∧ r.cipher.active = false ∧
  r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧ r.tr.icLen ≤ 300 ∧ r.tr.isLen ≤ 300 ensures
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen ≤ 300 ∧ r'.tr.isLen ≤ 300 ∧
  r'.phase = r.phase ∧ r'.cipher.active = r.cipher.active ∧ r'.chan = r.chan ∧
  r'.sec.userSk = r.sec.userSk ∧ r'.sec.cipherKeys = r.sec.cipherKeys ∧
  r'.tr.expectedHostPk = r.tr.expectedHostPk ∧ r'.cfg = r.cfg ∧
  (result = ok () → r'.transport.state = .kexInit) : Result Unit Unit := do
  let sLen := try? clientRecvPkt (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  if sLen < sessionKexInitMin then return err ()
  if sLen > 300 then return err ()
  r.tr.isLen := clientCopyU8Arr300 (&r.io.pkt[0...<sLen]) (&mut r.tr.isBuf)
  let mut c0 : UInt64 := 0
  let mut c1 : UInt64 := 0
  let mut c2 : UInt64 := 0
  let mut c3 : UInt64 := 0
  try? clientGetRandomCookie (&mut r.kex.randBuf) (&mut c0) (&mut c1) (&mut c2) (&mut c3)
  let cLen := buildKexInitPayloadParty false c0 c1 c2 c3 (&mut r.scratch.bufA)
  if cLen < sessionKexInitMin then return err ()
  if cLen > sessionBannerMax then return err ()
  r.tr.icLen := clientCopyU8Arr300 (&r.scratch.bufA[0...<cLen]) (&mut r.tr.icBuf)
  try? clientSendPkt r.outFd (&r.scratch.bufA[0...<cLen]) (&mut r.io) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  let nk := try? sessionNegotiateKex (&r.scratch.bufA[0...<cLen]) (&r.io.pkt[0...<sLen])
  let isStrict := clientKexInitHasToken (&r.io.pkt[0...<sLen]) (&"kex-strict-s-v00@openssh.com")
  if isStrict && r.cipher.recvSeq != 0 then
    return err ()
  r.tr.strictKex := isStrict
  r.tr.kexGuessOk := nk.guessOk
  let _ := try? stepSession (&mut r.transport) false KexAuth.msgKexInit
  match r.transport.state with
  | .kexInit => return ok ()
  | _ => return err ()

/- Skip one misguessed `first_kex_packet_follows` packet if `!kexGuessOk`. -/
public mp def clientSkipMisguessedKex (kexGuessOk : Bool) (io : &mut IoStream)
  (cs : &mut CipherState) (ck : &CipherKeys)
  (ptSec : &mut Arr (Secret UInt8) sessionWireMax) requires
  cs.active = false ensures cs'.active = false : Result Unit Unit := do
  if !kexGuessOk then
    let _ := try? clientRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec)
  return ok ()

/- Run `mlkem768x25519-sha256` KEX exchange, verify host signature, and derive AEAD keys. -/
public mp def clientKexExchange (r : &mut ClientRoot) requires
  r.transport.state = .kexInit ∧ r.cipher.active = false ∧
  r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧ r.tr.icLen ≤ 300 ∧ r.tr.isLen ≤ 300 ensures
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen = r.tr.icLen ∧
  r'.tr.isLen = r.tr.isLen ∧ r'.phase = r.phase ∧ r'.cipher.active = false ∧
  r'.chan = r.chan ∧ r'.cfg = r.cfg ∧ r'.tr.expectedHostPk = r.tr.expectedHostPk ∧
  (result = ok () → r'.transport.state = .kexExchange ∧
    ∃ (sig64 : List UInt8), sig64.length = 64 ∧
      Ed25519.edVerifySpec r'.tr.expectedHostPk.toList r'.tr.sessionId.toList sig64 = true) :
  Result Unit Unit := do
  try? clientSkipMisguessedKex r.tr.kexGuessOk (&mut r.io) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  if !clientReadRandomBytes (&mut r.kex.randBuf) 96 then
    return err ()
  let mut dkBuf : Arr (Secret UInt8) 2400 := r.kex.dkPub
  let mut xSkBuf : Arr (Secret UInt8) 32 := .replicate _ 0
  let initLen := try? clientKexInit (&r.kex.randBuf) (&mut r.kex.ekBuf) (&mut dkBuf)
    (&mut xSkBuf) (&mut r.kex.qcBuf) (&mut r.kex.kexOutBuf)
  if initLen < 1 then return err ()
  if initLen > sessionPayloadMax then return err ()
  try? clientSendPkt r.outFd (&r.kex.kexOutBuf[0...<initLen]) (&mut r.io) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  let _ := try? stepSession (&mut r.transport) false msgKexDhInit
  let rlen := try? clientRecvPkt (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  if rlen < 1 then return err ()
  if rlen > sessionPayloadMax then return err ()
  if r.io.pkt[0] != 31 then return err ()
  let mut trBuf : Arr (Secret UInt8) 3360 := r.kex.trPub
  let mut encSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut decSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut encLenSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut decLenSec : Arr (Secret UInt8) 32 := .replicate _ 0
  try? clientKexFinish (&r.tr.vcBuf[0...<r.tr.vcLen]) (&r.tr.vsBuf[0...<r.tr.vsLen])
    (&r.tr.icBuf[0...<r.tr.icLen]) (&r.tr.isBuf[0...<r.tr.isLen]) (&r.tr.expectedHostPk) (&dkBuf)
    (&xSkBuf) (&r.kex.qcBuf) (&r.io.pkt[0...<rlen]) (&mut r.kex.ctBuf) (&mut r.kex.qsBuf)
    (&mut trBuf) (&mut encSec) (&mut decSec) (&mut encLenSec) (&mut decLenSec)
    (&mut r.tr.sessionId)
  CipherKeys.install (&mut r.sec.cipherKeys) (&encSec) (&decSec) (&encLenSec) (&decLenSec)
  clientZeroizeSec32 (&mut encSec)
  clientZeroizeSec32 (&mut decSec)
  clientZeroizeSec32 (&mut encLenSec)
  clientZeroizeSec32 (&mut decLenSec)
  match r.transport.state with
  | .kexExchange => return ok ()
  | _ => return err ()

/- Encode `SSH_MSG_SERVICE_REQUEST` for `"ssh-userauth"` into `bufB`. -/
public mp def clientEncodeServiceReqBuf (bufB : &mut Arr UInt8 sessionBannerMax) ensures
  result ≤ sessionBannerMax : usize := do
  let mut sw := bufB.writer
  Codec.writeU8 (&mut sw) msgServiceRequest
  Codec.writeLengthPrefixed (&mut sw) (&"ssh-userauth")
  return sw.pos

/- Check that `pkt[1...<slen]` is `"ssh-userauth"` for `SSH_MSG_SERVICE_ACCEPT`. -/
public mp def clientIsServiceAcceptUserauth (pkt : &[UInt8]) (slen : usize)
  requires 1 ≤ slen ∧ slen ≤ pkt.len ensures True : Bool := do
  if slen != 17 then return false
  if pkt[1] != 0 || pkt[2] != 0 || pkt[3] != 0 || pkt[4] != 12 then return false
  let accSlice := &pkt[5...<slen]
  let mut ar := accSlice.reader
  return Codec.readerEq (&mut ar) (&"ssh-userauth")

/- Exchange `SSH_MSG_NEWKEYS` and install AEAD keys. -/
public mp def clientExchangeNewKeys (r : &mut ClientRoot) requires
  r.transport.state = .kexExchange ∧ r.cipher.active = false ∧
  r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧ r.tr.icLen ≤ 300 ∧ r.tr.isLen ≤ 300 ensures
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen = r.tr.icLen ∧
  r'.tr.isLen = r.tr.isLen ∧ r'.phase = r.phase ∧ r'.chan = r.chan ∧ r'.cfg = r.cfg ∧
  r'.tr.expectedHostPk = r.tr.expectedHostPk ∧ r'.tr.sessionId = r.tr.sessionId ∧
  (result = ok () → r'.transport.state = .newKeys ∧ r'.cipher.active = true) :
  Result Unit Unit := do
  r.scratch.bufB[0] := msgNewKeys
  r.scratch.bufB[1] := 0
  try? clientSendPkt r.outFd (&r.scratch.bufB[0...<2]) (&mut r.io) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  let nlen := try? clientRecvPkt (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  if nlen < 1 then return err ()
  if nlen > sessionPayloadMax then return err ()
  if r.io.pkt[0] != msgNewKeys then return err ()
  let _ := try? stepSession (&mut r.transport) false msgNewKeys
  try? CipherState.install (&mut r.cipher)
  match r.transport.state with
  | .newKeys => return ok ()
  | _ => return err ()

/- Exchange `SSH_MSG_SERVICE_REQUEST` / `SSH_MSG_SERVICE_ACCEPT` (`"ssh-userauth"`) under AEAD. -/
public mp def clientExchangeServiceReq (r : &mut ClientRoot) requires
  r.transport.state = .newKeys ∧ r.cipher.active = true ∧
  r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧ r.tr.icLen ≤ 300 ∧ r.tr.isLen ≤ 300 ensures
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen = r.tr.icLen ∧
  r'.tr.isLen = r.tr.isLen ∧ r'.phase = r.phase ∧ r'.chan = r.chan ∧ r'.cfg = r.cfg ∧
  r'.tr.expectedHostPk = r.tr.expectedHostPk ∧ r'.tr.sessionId = r.tr.sessionId ∧
  (result = ok () → r'.transport.state = .userAuth ∧ r'.cipher.active = true) :
  Result Unit Unit := do
  let reqLen := clientEncodeServiceReqBuf (&mut r.scratch.bufB)
  if reqLen < 5 || reqLen > sessionBannerMax then return err ()
  try? clientSendPkt r.outFd (&r.scratch.bufB[0...<reqLen]) (&mut r.io) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  let slen := try? clientRecvPkt (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  if slen < 5 then return err ()
  if slen > sessionPayloadMax then return err ()
  if r.io.pkt[0] != msgServiceAccept then return err ()
  if !clientIsServiceAcceptUserauth (&r.io.pkt) slen then return err ()
  let _ := try? stepSession (&mut r.transport) false msgServiceRequest
  match r.transport.state with
  | .userAuth => return ok ()
  | _ => return err ()

/- Stage 2: exchange `KEXINIT`, run `mlkem768x25519-sha256` KEX, verify host signature,
install AEAD keys on `NEWKEYS`, and exchange `SSH_MSG_SERVICE_REQUEST` / `SSH_MSG_SERVICE_ACCEPT`
(`"ssh-userauth"`) under AEAD. -/
public mp def clientStageKex (r : &mut ClientRoot) requires
  r.transport.state = .bannerSent ∧ r.cipher.active = false ∧
  r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧ r.tr.icLen ≤ 300 ∧ r.tr.isLen ≤ 300 ensures
  r'.tr.vcLen ≤ 64 ∧ r'.tr.vsLen ≤ 64 ∧ r'.tr.icLen ≤ 300 ∧ r'.tr.isLen ≤ 300 ∧
  r'.phase = r.phase ∧ r'.chan = r.chan ∧ r'.cfg = r.cfg ∧
  (result = ok () → r'.transport.state = .userAuth ∧ r'.cipher.active = true ∧
    ∃ (sig64 : List UInt8), sig64.length = 64 ∧
      Ed25519.edVerifySpec r'.tr.expectedHostPk.toList r'.tr.sessionId.toList sig64 = true) :
  Result Unit Unit := do
  try? clientExchangeKexInit (&mut r)
  try? clientKexExchange (&mut r)
  try? clientExchangeNewKeys (&mut r)
  return clientExchangeServiceReq (&mut r)

/- Stage 3: send session-bound Ed25519 `SSH_MSG_USERAUTH_REQUEST` and await
`SSH_MSG_USERAUTH_SUCCESS`. -/
public mp def clientStageAuth (outFd : UInt64) (io : &mut IoStream) (tr : &mut TransportSession)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (sessionId : &Arr UInt8 32) (userSkSec : &Arr (Secret UInt8) 32) (userPk : &Arr UInt8 32)
  (signDataBuf : &mut Arr UInt8 512) (authOutBuf : &mut Arr UInt8 512)
  requires tr.state = .userAuth ensures
  cs'.active = cs.active ∧ (result = ok () → tr'.state = .connected) : Result Unit Unit := do
  let mut sdSecBuf : Arr (Secret UInt8) 512 := signDataBuf
  let rlen := try? signPubkeyAuthPayload (&sessionId) (&userSkSec) (&userPk)
    (&mut signDataBuf) (&mut sdSecBuf) (&mut authOutBuf)
  if rlen == 0 || rlen > 512 then
    return err ()
  try? clientSendPkt outFd (&authOutBuf[0...<rlen]) (&mut io) (&mut cs) (&ck) (&mut ptSec)
  let n := try? clientRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec)
  if n < 1 || n > sessionPayloadMax || io.pkt[0] != msgUserauthSuccess then
    return err ()
  let _ := try? stepSession (&mut tr) false msgUserauthSuccess
  match tr.state with
  | .connected => return ok ()
  | _ => return err ()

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

/- Await `SSH_MSG_CHANNEL_OPEN_CONFIRMATION` and confirm `ch`. -/
public mp def clientRecvOpenConfirm (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 1) :
  Result Unit Unit := do
  let n := try? clientRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec)
  if n < 1 || n > sessionPayloadMax || io.pkt[0] != sshMsgChannelOpenConfirm then
    return err ()
  let mut okFlag := false
  Sftp.Channel.confirmOpen (&mut ch) 0 sessionChannelInitWin sessionChannelMaxPkt (&mut okFlag)
  if !okFlag then
    return err ()
  return ok ()

/- Stage 4a: send `SSH_MSG_CHANNEL_OPEN` and await `SSH_MSG_CHANNEL_OPEN_CONFIRMATION`. -/
public mp def clientOpenChannel (outFd : UInt64) (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 1) :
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
  try? clientSendPkt outFd (&openBuf[0...<olen]) (&mut io) (&mut cs) (&ck) (&mut ptSec)
  return clientRecvOpenConfirm (&mut io) (&mut ch) (&mut cs) (&ck) (&mut ptSec)

private theorem _root_.Millipede.Examples.Ssh.Channel.encodeChannelRequestExec.admits_mp
    (width : Core.Width) (w_data : Slice UInt8) (w : Window 0 w_data.len) (d : ChannelReqData)
    (str1 str2 : Slice UInt8) (hpre : encodeChannelRequestExec.Pre w_data w d str1 str2) :
    Core.Sig.admitsArgs encodeChannelRequestExec.sig width
        [Data.toVal w_data, Data.toVal w, Data.toVal d, Data.toVal str1, Data.toVal str2] =
      true := by
  have hw := Effect.pow_bits_ge width
  have hsm := sizeMax_eq
  have hwd := w_data.bounded
  have hwi := w.inside
  have hs1 := str1.bounded
  have hs2 := str2.bounded
  simp [encodeChannelRequestExec.Pre, Slice.len, Window.pos, Window.end] at hpre
  simp [encodeChannelRequestExec.sig, Core.Sig.admitsArgs, Core.admitsArgList, Core.Ty.admitsPassed,
    Core.Ty.admits, Core.TyList.admitsAll, Core.Scalar.size, Data.toVal_usize, Data.toVal_bool,
    Data.toVal_u32, List.all_map, List.all_eq_true, Millipede.toNat_lt_u8, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals
    exact
      decide_eq_true
        (by
          first
          | omega
          | (cases d.wantReply <;> decide)
          | (have := d.recipientChannel.toNat_lt; omega)
          | (have := d.cols.toNat_lt; omega)
          | (have := d.rows.toNat_lt; omega)
          | (have := d.xpixel.toNat_lt; omega)
          | (have := d.ypixel.toNat_lt; omega))

/- Stage 4b: encode `SSH_MSG_CHANNEL_REQUEST` for `"sftp"` into `reqBuf` via
`Channel.encodeChannelRequestExec`. -/
set_option mp.autoProve false in
public mp def encodeSftpSubsysReq (reqBuf : &mut Arr UInt8 sessionChannelReqMax) ensures
  result ≤ sessionChannelReqMax : usize := do
  let d : ChannelReqData := ⟨0, reqKindSubsystem, true, 0, 0, 0, 0, 4, 0⟩
  let empty : Arr UInt8 1 := .replicate _ 0
  let mut rw := reqBuf.writer
  encodeChannelRequestExec (&mut rw) (&d) (&"sftp") (&empty[0...<0])
  return rw.pos

mp prove encodeSftpSubsysReq by
  mp_vcgen
  all_goals
    simp_all [encodeSftpSubsysReq.Pre, encodeSftpSubsysReq.Post, encodeChannelRequestExec.Pre,
      encodeChannelRequestExec.Post, chanReqValid, reqKindSubsystem, maxSubsysLen,
      Slice.len, Window.pos, sizeMax]
  all_goals try omega
  all_goals try decide

/- Await `SSH_MSG_CHANNEL_SUCCESS` and transition `ch` to SFTP-ready. -/
public mp def clientRecvChannelSuccess (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  let n := try? clientRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec)
  if n < 1 || n > sessionPayloadMax || io.pkt[0] != sshMsgChannelSuccess then
    return err ()
  let mut okFlag := false
  Sftp.Channel.acceptSftp (&mut ch) (&mut okFlag)
  if !okFlag then
    return err ()
  return ok ()

public mp def clientRequestSftp (outFd : UInt64) (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (reqBuf : &mut Arr UInt8 sessionChannelReqMax) requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  let reqLen := encodeSftpSubsysReq (&mut reqBuf)
  if reqLen == 0 || reqLen > sessionChannelReqMax then
    return err ()
  try? clientSendPkt outFd (&reqBuf[0...<reqLen]) (&mut io) (&mut cs) (&ck) (&mut ptSec)
  return clientRecvChannelSuccess (&mut io) (&mut ch) (&mut cs) (&ck) (&mut ptSec)

/- Encode `SSH_MSG_CHANNEL_REQUEST` for `"pty-req"` (`xterm-256color`, 80x24) via
`Channel.encodeChannelRequestExec`. -/
set_option mp.autoProve false in
public mp def encodePtyReq (reqBuf : &mut Arr UInt8 sessionChannelReqMax) ensures
  result ≤ sessionChannelReqMax : usize := do
  let d : ChannelReqData :=
    ⟨0, reqKindPtyReq, true, clientPtyDefaultCols.toUInt32, clientPtyDefaultRows.toUInt32, 0, 0, 14, 1⟩
  let modes : Arr UInt8 1 := .replicate _ 0
  let mut rw := reqBuf.writer
  encodeChannelRequestExec (&mut rw) (&d) (&"xterm-256color") (&modes[0...<1])
  return rw.pos

mp prove encodePtyReq by
  mp_vcgen
  all_goals
    simp_all [encodePtyReq.Pre, encodePtyReq.Post, encodeChannelRequestExec.Pre,
      encodeChannelRequestExec.Post, chanReqValid, reqKindPtyReq, maxTermLen, maxModesLen,
      Slice.len, Window.pos, sizeMax]
  all_goals try omega
  all_goals try decide

/- Encode `SSH_MSG_CHANNEL_REQUEST` for `"shell"` via `Channel.encodeChannelRequestExec`. -/
set_option mp.autoProve false in
public mp def encodeShellReq (reqBuf : &mut Arr UInt8 sessionChannelReqMax) ensures
  result ≤ sessionChannelReqMax : usize := do
  let d : ChannelReqData := ⟨0, reqKindShell, true, 0, 0, 0, 0, 0, 0⟩
  let empty : Arr UInt8 1 := .replicate _ 0
  let mut rw := reqBuf.writer
  encodeChannelRequestExec (&mut rw) (&d) (&empty[0...<0]) (&empty[0...<0])
  return rw.pos

mp prove encodeShellReq by
  mp_vcgen
  all_goals
    simp_all [encodeShellReq.Pre, encodeShellReq.Post, encodeChannelRequestExec.Pre,
      encodeChannelRequestExec.Post, chanReqValid, reqKindShell,
      Slice.len, Window.pos, sizeMax]
  all_goals try omega
  all_goals try decide

private theorem encodeExecReq_len (cmd : List UInt8) (h1 : 1 ≤ cmd.length) (h2 : cmd.length ≤ 255) :
    (encodeChannelRequest
      ((ChannelReqData.mk 0 4 true 0 0 0 0 cmd.length 0).toSpec cmd [])).length ≤ 512 := by
  have hwf : ((ChannelReqData.mk 0 4 true 0 0 0 0 cmd.length 0).toSpec cmd []).WellFormed := by
    simp [ChannelReqData.toSpec, ChannelReqPacket.WellFormed, reqKindPtyReq,
      reqKindWindowChange, reqKindShell, reqKindExec, maxCmdLen]
    omega
  exact length_encodeChannelRequest hwf

/- Encode `SSH_MSG_CHANNEL_REQUEST` for `"exec"` via `Channel.encodeChannelRequestExec`. -/
set_option mp.autoProve false in
public mp def encodeExecReq (cmd : &[UInt8])
  (reqBuf : &mut Arr UInt8 sessionChannelReqMax)
  requires 1 ≤ cmd.len ∧ cmd.len ≤ 255 ensures result ≤ sessionChannelReqMax : usize := do
  let empty : Arr UInt8 1 := .replicate _ 0
  let mut rw := reqBuf.writer
  let d : ChannelReqData := ⟨0, reqKindExec, true, 0, 0, 0, 0, cmd.len, 0⟩
  encodeChannelRequestExec (&mut rw) (&d) cmd (&empty[0...<0])
  return rw.pos

mp prove encodeExecReq by
  mp_vcgen
  all_goals
    simp_all [encodeExecReq.Pre, encodeExecReq.Post, encodeChannelRequestExec.Pre,
      encodeChannelRequestExec.Post, chanReqValid, reqKindExec, maxCmdLen,
      Slice.len, Window.pos, sizeMax]
  all_goals try omega
  all_goals try decide
  all_goals try (have hle := encodeExecReq_len cmd.toList (by omega) (by omega); omega)

/- Encode `SSH_MSG_CHANNEL_REQUEST` for `"shell"` or `"exec"` via `Channel.encodeChannelRequestExec`. -/
public mp def encodeShellOrExecReq (isExec : Bool) (cmd : &[UInt8])
  (reqBuf : &mut Arr UInt8 sessionChannelReqMax)
  requires (isExec = true → 1 ≤ cmd.len ∧ cmd.len ≤ 255)
  ensures result ≤ sessionChannelReqMax : usize := do
  if isExec then
    return encodeExecReq cmd (&mut reqBuf)
  else
    return encodeShellReq (&mut reqBuf)

/- Open channel, request PTY (`"pty-req"`), and start `"shell"` or `"exec"`. -/
public mp def clientStagePtyShell (outFd : UInt64) (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (reqBuf : &mut Arr UInt8 sessionChannelReqMax) (isExec : Bool) (cmd : &[UInt8])
  (ttyRawActive : &mut Bool) (savedTermios : &mut Arr UInt8 64)
  requires Sftp.Channel.Wf ch ∧ (isExec = true → 1 ≤ cmd.len ∧ cmd.len ≤ 255) ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  try? clientOpenChannel outFd (&mut io) (&mut ch) (&mut cs) (&ck) (&mut ptSec)
  if isTty stdinFd then
    match tryTtyRaw stdinFd (&mut savedTermios) with
    | ok _ => ttyRawActive := true
    | err _ => let _ := 0
  let ptyLen := encodePtyReq (&mut reqBuf)
  if ptyLen == 0 || ptyLen > sessionChannelReqMax then
    return err ()
  try? clientSendPkt outFd (&reqBuf[0...<ptyLen]) (&mut io) (&mut cs) (&ck) (&mut ptSec)
  let n1 := try? clientRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec)
  if n1 < 1 || n1 > sessionPayloadMax || io.pkt[0] != sshMsgChannelSuccess then
    return err ()
  let reqLen := encodeShellOrExecReq isExec cmd (&mut reqBuf)
  if reqLen == 0 || reqLen > sessionChannelReqMax then
    return err ()
  try? clientSendPkt outFd (&reqBuf[0...<reqLen]) (&mut io) (&mut cs) (&ck) (&mut ptSec)
  return clientRecvChannelSuccess (&mut io) (&mut ch) (&mut cs) (&ck) (&mut ptSec)

/- Open channel and request `"sftp"` subsystem. -/
public mp def clientStageChannel (outFd : UInt64) (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (reqBuf : &mut Arr UInt8 sessionChannelReqMax) requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  try? clientOpenChannel outFd (&mut io) (&mut ch) (&mut cs) (&ck) (&mut ptSec)
  return clientRequestSftp outFd (&mut io) (&mut ch) (&mut cs) (&ck) (&mut ptSec) (&mut reqBuf)

/- Send an SFTP packet of length `sLen` from `bufA` wrapped in `SSH_MSG_CHANNEL_DATA`. -/
public mp def clientSftpSend (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (bufA bufB : &mut Arr UInt8 sessionBannerMax)
  (sLen : usize) requires sLen ≤ sessionSftpDataMax ensures cs'.active = cs.active :
  Result Unit Unit := do
  let dl := buildChannelDataPayload (&bufA[0...<sLen]) (&mut bufB)
  if dl == 0 || dl > sessionBannerMax then
    return err ()
  return clientSendPkt outFd (&bufB[0...<dl]) (&mut io) (&mut cs) (&ck) (&mut ptSec)

/- Parse SFTP packet type from `SSH_MSG_CHANNEL_DATA` payload. -/
public mp def clientParseSftpType (pkt : &[UInt8]) (bufC : &mut Arr UInt8 sessionBannerMax)
  (minReplyLen : usize) requires sftpHdrLen ≤ minReplyLen ∧ minReplyLen ≤ sessionBannerMax ensures
  True : Result Unit UInt8 := do
  let sl := try? parseChannelDataPayload pkt (&mut bufC)
  if sl < minReplyLen || sl > sessionBannerMax then
    return err ()
  let hrSlice := &bufC[0...<sl]
  let mut hr := hrSlice.reader
  let hdr := try? parseSftpHdr (&mut hr)
  return ok hdr.pktType

/- Receive an SFTP reply inside `SSH_MSG_CHANNEL_DATA` into `bufC` and return its `pktType`. -/
public mp def clientSftpRecv (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (bufC : &mut Arr UInt8 sessionBannerMax)
  (minReplyLen : usize) requires sftpHdrLen ≤ minReplyLen ∧ minReplyLen ≤ sessionBannerMax ensures
  cs'.active = cs.active ∧ (∀ pt, result = ok pt → True) : Result Unit UInt8 := do
  let n := try? clientRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  return clientParseSftpType (&io.pkt[0...<n]) (&mut bufC) minReplyLen

/- Send an SFTP packet of length `sLen` from `bufA` wrapped in `SSH_MSG_CHANNEL_DATA` and
receive the SFTP reply header into `bufC`. -/
public mp def clientSftpRpc (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax)
  (sLen : usize) (minReplyLen : usize) requires
  sLen ≤ sessionSftpDataMax ∧ sftpHdrLen ≤ minReplyLen ∧ minReplyLen ≤ sessionBannerMax ensures
  cs'.active = cs.active ∧ (∀ pt, result = ok pt → True) : Result Unit UInt8 := do
  try? clientSftpSend outFd (&mut io) (&mut cs) (&ck) (&mut ptSec) (&mut bufA) (&mut bufB) sLen
  return clientSftpRecv (&mut io) (&mut cs) (&ck) (&mut ptSec) (&mut bufC) minReplyLen

/- Encode SFTP v3 `INIT` packet into `bufA`. -/
public mp def clientEncodeSftpInitBuf (bufA : &mut Arr UInt8 sessionBannerMax) ensures True :
  Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  return putSftpHdr (&mut sw) fxpInit sftpVersion.toUInt32 0

/- SFTP `INIT` -> `VERSION`. -/
public mp def clientSftpInit (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) ensures cs'.active = cs.active :
  Result Unit Unit := do
  try? clientEncodeSftpInitBuf (&mut bufA)
  let pt := try? clientSftpRpc outFd (&mut io) (&mut cs) (&ck) (&mut ptSec)
    (&mut bufA) (&mut bufB) (&mut bufC) sftpHdrLen sftpHdrLen
  if pt != fxpVersion then
    return err ()
  return ok ()

/- Encode an SFTP v3 `OPEN` packet for `"/test.txt"` into `bufA`. -/
public mp def encodeSftpOpen (bufA : &mut Arr UInt8 sessionBannerMax) ensures True :
  Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  try? putSftpHdr (&mut sw) fxpOpen 1 sftpStatusLen.toUInt32
  Codec.stickyLengthPrefixed (&mut sw) (&"/test.txt")
  return ok ()

/- Stdio mode: SFTP `OPEN` -> `HANDLE`. -/
public mp def clientSftpOpen (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) (handleSlot : &mut UInt32) ensures
  cs'.active = cs.active : Result Unit Unit := do
  try? encodeSftpOpen (&mut bufA)
  let pt :=
    try? clientSftpRpc outFd (&mut io) (&mut cs) (&ck) (&mut ptSec)
      (&mut bufA) (&mut bufB) (&mut bufC) sftpOpenPktLen sftpHandleFrameLen
  if pt != fxpHandle then
    return err ()
  handleSlot := 0
  return ok ()

/- Send `SSH_MSG_CHANNEL_CLOSE` and await the server's `SSH_MSG_CHANNEL_CLOSE`. -/
public mp def clientCloseChannel (outFd : UInt64) (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 3) :
  Result Unit Unit := do
  Sftp.Channel.closeChan (&mut ch)
  let mut cl : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelCtrl sshMsgChannelClose (&mut cl)
  try? clientSendPkt outFd (&cl[0...<sessionChannelCtrlLen]) (&mut io) (&mut cs) (&ck) (&mut ptSec)
  let n := try? clientRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec)
  if n < 1 || n > sessionPayloadMax || io.pkt[0] != sshMsgChannelClose then
    return err ()
  return ok ()

/- Encode SFTP v3 `CLOSE` packet into `bufA`. -/
public mp def clientEncodeSftpCloseBuf (slot : UInt32) (bufA : &mut Arr UInt8 sessionBannerMax)
  ensures True : Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  try? putSftpHdr (&mut sw) fxpClose 2 8
  Codec.stickyBE4 (&mut sw) 4
  Codec.stickyBE4 (&mut sw) slot.toUInt64
  return ok ()

/- Stdio mode: SFTP `CLOSE` -> `STATUS`, then `SSH_MSG_CHANNEL_CLOSE`. -/
public mp def clientSftpClose (outFd : UInt64) (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) (slot : UInt32) requires
  Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 3) :
  Result Unit Unit := do
  try? clientEncodeSftpCloseBuf slot (&mut bufA)
  let pt :=
    try? clientSftpRpc outFd (&mut io) (&mut cs) (&ck) (&mut ptSec)
      (&mut bufA) (&mut bufB) (&mut bufC) sftpHandleFrameLen sftpStatusLen
  if pt != fxpStatus then
    return err ()
  return clientCloseChannel outFd (&mut io) (&mut ch) (&mut cs) (&ck) (&mut ptSec)

/-! ## Real TCP SFTP v3 operations (`OPEN`, `WRITE`, `READ`, `STAT`, `OPENDIR`, `READDIR`, `CLOSE`) -/

/- Unwrap `SSH_MSG_CHANNEL_DATA` SFTP payload into `sftpBuf`, returning its length `sl`. -/
public mp def clientUnwrapSftpChannelData (pkt : &[UInt8]) (sftpBuf : &mut Arr UInt8 1024)
  ensures (∀ sl, result = ok sl → sftpHdrLen ≤ sl ∧ sl ≤ 1024) : Result Unit usize := do
  let mut cr := pkt.reader
  let _ := try? Codec.readU8 (&mut cr)
  let _ := try? Codec.readBE4 (&mut cr)
  let sl := try? Codec.readLengthPrefixed (&mut cr) 1024 (&mut sftpBuf[0...<1024])
  if sl < sftpHdrLen || sl > 1024 then
    return err ()
  return ok sl

/- Parse an `SSH_MSG_CHANNEL_DATA` SFTP reply packet into `sftpBuf[0...<replyLen]`. -/
public mp def clientParseLargeSftpReply (pkt : &[UInt8]) (sftpBuf : &mut Arr UInt8 1024)
  (replyLen : &mut UInt64) ensures
  (∀ h, result = ok h → replyLen' ≤ 1024) : Result Unit SftpHdr := do
  let sl := try? clientUnwrapSftpChannelData pkt (&mut sftpBuf)
  replyLen := sl.toUInt64
  let srSlice := &sftpBuf[0...<sl]
  let mut sr := srSlice.reader
  return parseSftpHdr (&mut sr)

/- Send an SFTP packet `sftpPayload` and receive the SFTP reply into
`sftpBuf[0...<rLen]`, returning `(pktType, reqId, bodyLen)`. -/
public mp def clientSftpLargeRpc (outFd : UInt64) (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax) (sftpPayload : &[UInt8])
  (sftpBuf : &mut Arr UInt8 1024) (kexOutBuf : &mut Arr UInt8 1920)
  (replyLen : &mut UInt64) requires sftpPayload.len ≤ 1024 ensures
  cs'.active = cs.active ∧ (∀ h, result = ok h → replyLen' ≤ 1024) : Result Unit SftpHdr := do
  let dl := buildChannelDataSlice sftpPayload (&mut kexOutBuf[0...<1536])
  if dl == 0 || dl > sessionPayloadMax then
    return err ()
  try? clientSendPkt outFd (&kexOutBuf[0...<dl]) (&mut io) (&mut cs) (&ck) (&mut ptSec)
  let n := try? clientRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec)
  if n < 1 || n > sessionPayloadMax || io.pkt[0] != sshMsgChannelData then
    return err ()
  return clientParseLargeSftpReply (&io.pkt[0...<n]) (&mut sftpBuf) (&mut replyLen)

private theorem u64_land_ffff_lt (x : UInt64) : (x &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by
  have h : (x &&& 0xFFFFFFFF).toNat = x.toNat &&& (2 ^ 32 - 1) := by rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem land_ffff_mod (n : Nat) : n &&& 4294967295 = n % 4294967296 &&& 4294967295 := by
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    show (4294967296 : Nat) = 2 ^ 32 from rfl, Nat.mod_mod]

/- Encode `FXP_OPEN` packet into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpOpenPkt (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt64)
  (path : &[UInt8]) (pflags : UInt64) requires path.len ≤ 255 ensures
  result ≤ 1024 ∧
    sftpOutBuf'.toList.take result =
      Sftp.encodeSftp
        (.openFile (UInt32.ofNat (reqId &&& 0xFFFFFFFF)) path.toList
          (UInt32.ofNat (pflags &&& 0xFFFFFFFF)) {}) : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) (17 + path.len).toUInt64
  Codec.writeU8 (&mut w) fxpOpen
  Codec.writeBE4 (&mut w) (reqId &&& 0xFFFFFFFF)
  Codec.writeLengthPrefixed (&mut w) path
  Codec.writeBE4 (&mut w) (pflags &&& 0xFFFFFFFF)
  Codec.writeBE4 (&mut w) 0
  return w.pos

mp prove encodeSftpOpenPkt by
  mp_vcgen
  all_goals try have := path.bounded
  all_goals try have := u64_land_ffff_lt reqId
  all_goals try have := u64_land_ffff_lt pflags
  all_goals try simp only [encodeSftpOpenPkt.Pre, encodeSftpOpenPkt.Post,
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
    rcases h_writeBE4_3 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_4 with ⟨⟨_, _, _⟩, _⟩
    have hlt1 : (reqId &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by omega
    have hlt2 : (pflags &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by omega
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes, Sftp.encodeAttrs,
      Sftp.FileAttrs.flags, Sftp.flagsOf, Sftp.encOpt, Sftp.fxpOpen,
      Parser.fmtLengthPrefixed, Parser.fmtU8] at *
    have hmod : (17 + path.toList.length) % 18446744073709551616 = 17 + path.toList.length :=
      Nat.mod_eq_of_lt (by omega)
    simp_all [Nat.mod_eq_of_lt, land_ffff_mod, List.append_assoc]
    try exact congrArg (Parser.fmtBE 4) (by omega)

/- Encode `FXP_WRITE` packet into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpWritePkt (sftpOutBuf : &mut Arr UInt8 1024) (reqId slot : UInt64)
  (payload : &[UInt8]) requires payload.len ≤ 512 ensures
  result ≤ 1024 ∧
    sftpOutBuf'.toList.take result =
      Sftp.encodeSftp
        (.write (UInt32.ofNat (reqId &&& 0xFFFFFFFF))
          (Parser.fmtBE 4 (slot &&& 0xFFFFFFFF)) 0 payload.toList) : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) (25 + payload.len).toUInt64
  Codec.writeU8 (&mut w) fxpWrite
  Codec.writeBE4 (&mut w) (reqId &&& 0xFFFFFFFF)
  Codec.writeBE4 (&mut w) 4
  Codec.writeBE4 (&mut w) (slot &&& 0xFFFFFFFF)
  Codec.writeBE8 (&mut w) 0
  Codec.writeLengthPrefixed (&mut w) payload
  return w.pos

mp prove encodeSftpWritePkt by
  mp_vcgen
  all_goals try have := payload.bounded
  all_goals try have := u64_land_ffff_lt reqId
  all_goals try have := u64_land_ffff_lt slot
  all_goals try simp only [encodeSftpWritePkt.Pre, encodeSftpWritePkt.Post,
    Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeBE8.Pre, Codec.writeBE8.Post,
    Codec.writeU8.Pre, Codec.writeU8.Post,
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
    rcases h_writeBE4_3 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE8 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeLengthPrefixed with ⟨⟨_, _, _⟩, _⟩
    have hlt1 : (reqId &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by omega
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
      Sftp.fxpWrite, Parser.fmtLengthPrefixed, Parser.fmtU8] at *
    have hmod : (25 + payload.toList.length) % 18446744073709551616 = 25 + payload.toList.length :=
      Nat.mod_eq_of_lt (by omega)
    simp_all [Nat.mod_eq_of_lt, land_ffff_mod, List.append_assoc]
    try exact congrArg (Parser.fmtBE 4) (by omega)

/- Encode `FXP_CLOSE` / `FXP_READDIR` (single-handle) packet into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpHandleCmdPkt (sftpOutBuf : &mut Arr UInt8 1024) (pktType : UInt8)
  (reqId slot : UInt64) ensures
  result ≤ 1024 ∧
    (pktType = fxpClose.toNat →
      sftpOutBuf'.toList.take result =
        Sftp.encodeSftp
          (.close (UInt32.ofNat (reqId &&& 0xFFFFFFFF))
            (Parser.fmtBE 4 (slot &&& 0xFFFFFFFF)))) ∧
    (pktType = fxpReaddir.toNat →
      sftpOutBuf'.toList.take result =
        Sftp.encodeSftp
          (.readdir (UInt32.ofNat (reqId &&& 0xFFFFFFFF))
            (Parser.fmtBE 4 (slot &&& 0xFFFFFFFF)))) ∧
    (pktType = fxpFstat.toNat →
      sftpOutBuf'.toList.take result =
        Sftp.encodeSftp
          (.fstat (UInt32.ofNat (reqId &&& 0xFFFFFFFF))
            (Parser.fmtBE 4 (slot &&& 0xFFFFFFFF)))) : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) 13
  Codec.writeU8 (&mut w) pktType
  Codec.writeBE4 (&mut w) (reqId &&& 0xFFFFFFFF)
  Codec.writeBE4 (&mut w) 4
  Codec.writeBE4 (&mut w) (slot &&& 0xFFFFFFFF)
  return w.pos

mp prove encodeSftpHandleCmdPkt by
  mp_vcgen
  all_goals try have := u64_land_ffff_lt reqId
  all_goals try have := u64_land_ffff_lt slot
  all_goals try simp only [encodeSftpHandleCmdPkt.Pre, encodeSftpHandleCmdPkt.Post,
    Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
    Window.pos, Window.end, Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Scalar.toNat_usize, Scalar.bound_usize, Nat.sub_zero, Nat.zero_add, sizeMax,
    and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  · have hpos := Window.inside ‹Window 0 1024›
    rcases h_writeBE4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeU8 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_2 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_3 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_4 with ⟨⟨_, _, _⟩, _⟩
    have hlt1 : (reqId &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by omega
    refine ⟨by omega, ?_, ?_, ?_⟩ <;> {
      intro hpt
      have hpt' : pktType = fxpClose ∨ pktType = fxpReaddir ∨ pktType = fxpFstat := by
        simp [fxpClose, fxpReaddir, fxpFstat] at hpt ⊢
        first
        | exact Or.inl (UInt8.toNat_inj.mp hpt)
        | exact Or.inr (Or.inl (UInt8.toNat_inj.mp hpt))
        | exact Or.inr (Or.inr (UInt8.toNat_inj.mp hpt))
      rcases hpt' with rfl | rfl | rfl <;> {
        simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
          Sftp.fxpClose, Sftp.fxpReaddir, Sftp.fxpFstat,
          Parser.fmtLengthPrefixed, Parser.fmtU8] at *
        simp_all [land_ffff_mod, List.append_assoc] } }

/- Encode `FXP_STAT` / `FXP_OPENDIR` (single-path) packet into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpPathCmdPkt (sftpOutBuf : &mut Arr UInt8 1024) (pktType : UInt8)
  (reqId : UInt64) (path : &[UInt8]) requires path.len ≤ 255 ensures
  result ≤ 1024 ∧
    (pktType = fxpOpendir.toNat →
      sftpOutBuf'.toList.take result =
        Sftp.encodeSftp (.opendir (UInt32.ofNat (reqId &&& 0xFFFFFFFF)) path.toList)) ∧
    (pktType = fxpRealpath.toNat →
      sftpOutBuf'.toList.take result =
        Sftp.encodeSftp (.realpath (UInt32.ofNat (reqId &&& 0xFFFFFFFF)) path.toList)) :
  usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) (9 + path.len).toUInt64
  Codec.writeU8 (&mut w) pktType
  Codec.writeBE4 (&mut w) (reqId &&& 0xFFFFFFFF)
  Codec.writeLengthPrefixed (&mut w) path
  return w.pos

mp prove encodeSftpPathCmdPkt by
  mp_vcgen
  all_goals try have := path.bounded
  all_goals try have := u64_land_ffff_lt reqId
  all_goals try simp only [encodeSftpPathCmdPkt.Pre, encodeSftpPathCmdPkt.Post,
    Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
    Codec.writeLengthPrefixed.Pre, Codec.writeLengthPrefixed.Post,
    Window.pos, Window.end, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
    Vector.length_toList, Scalar.toNat_usize, Scalar.bound_usize,
    Nat.sub_zero, Nat.zero_add, sizeMax, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  · have hpos := Window.inside ‹Window 0 1024›
    rcases h_writeBE4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeU8 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_2 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeLengthPrefixed with ⟨⟨_, _, _⟩, _⟩
    have hlt1 : (reqId &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by omega
    refine ⟨by omega, ?_, ?_⟩ <;> {
      intro hpt
      have hpt' : pktType = fxpOpendir ∨ pktType = fxpRealpath := by
        simp [fxpOpendir, fxpRealpath] at hpt ⊢
        first
        | exact Or.inl (UInt8.toNat_inj.mp hpt)
        | exact Or.inr (UInt8.toNat_inj.mp hpt)
      rcases hpt' with rfl | rfl <;> {
        simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
          Sftp.fxpOpendir, Sftp.fxpRealpath, Parser.fmtLengthPrefixed, Parser.fmtU8] at *
        have hmod : (9 + path.toList.length) % 18446744073709551616 = 9 + path.toList.length :=
          Nat.mod_eq_of_lt (by omega)
        simp_all [Nat.mod_eq_of_lt, land_ffff_mod, List.append_assoc]
        try exact congrArg (Parser.fmtBE 4) (by omega) } }

/- Encode `FXP_READ` packet into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpReadPkt (sftpOutBuf : &mut Arr UInt8 1024) (reqId slot offset maxLen : UInt64)
  ensures result ≤ 1024 ∧
    sftpOutBuf'.toList.take result =
      Sftp.encodeSftp
        (.read (UInt32.ofNat (reqId &&& 0xFFFFFFFF))
          (Parser.fmtBE 4 (slot &&& 0xFFFFFFFF)) (UInt64.ofNat offset)
          (UInt32.ofNat (maxLen &&& 0xFFFFFFFF))) : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) 25
  Codec.writeU8 (&mut w) fxpRead
  Codec.writeBE4 (&mut w) (reqId &&& 0xFFFFFFFF)
  Codec.writeBE4 (&mut w) 4
  Codec.writeBE4 (&mut w) (slot &&& 0xFFFFFFFF)
  Codec.writeBE8 (&mut w) offset
  Codec.writeBE4 (&mut w) (maxLen &&& 0xFFFFFFFF)
  return w.pos

mp prove encodeSftpReadPkt by
  mp_vcgen
  all_goals try have := u64_land_ffff_lt reqId
  all_goals try have := u64_land_ffff_lt slot
  all_goals try have := u64_land_ffff_lt maxLen
  all_goals try simp only [encodeSftpReadPkt.Pre, encodeSftpReadPkt.Post,
    Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeBE8.Pre, Codec.writeBE8.Post,
    Codec.writeU8.Pre, Codec.writeU8.Post,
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
    rcases h_writeBE8 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_5 with ⟨⟨_, _, _⟩, _⟩
    have hlt1 : (reqId &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by omega
    have hlt2 : (maxLen &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by omega
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
      Sftp.fxpRead, Parser.fmtLengthPrefixed, Parser.fmtU8] at *
    simp_all [UInt64.ofNat_toNat, Nat.mod_eq_of_lt, land_ffff_mod, List.append_assoc]

/- Decode 4-byte handle from `FXP_HANDLE` reply body. -/
public mp def decodeSftpHandleReply (body : &[UInt8]) : Result Unit UInt64 := do
  let mut sr := body.reader
  let _ := try? Codec.readBE4 (&mut sr)
  return Codec.readBE4 (&mut sr)

/- Decode 4-byte status code from `FXP_STATUS` reply body. -/
public mp def decodeSftpStatusReply (body : &[UInt8]) : Result Unit UInt64 := do
  let mut sr := body.reader
  return Codec.readBE4 (&mut sr)

/- Decode file size from `FXP_ATTRS` reply body. -/
public mp def decodeSftpAttrsSizeReply (body : &[UInt8]) : Result Unit UInt64 := do
  let mut sr := body.reader
  let _ := try? Codec.readBE4 (&mut sr)
  return Codec.readBE8 (&mut sr)

/- Decode `FXP_DATA` reply and check equality with `"hello from millipede sftp\n"`. -/
public mp def verifySftpReadHello (body : &[UInt8]) : Result Unit Unit := do
  let mut sr := body.reader
  let mut gotBuf : Arr UInt8 64 := .replicate _ 0
  let gotLen := try? Codec.readLengthPrefixed (&mut sr) 64 (&mut gotBuf[0...<64])
  if !sliceEq (&gotBuf[0...<gotLen]) (&"hello from millipede sftp\n") then
    return err ()
  return ok ()

/- TCP SFTP part 1a: `OPEN` (write|creat|trunc) → `WRITE` → `CLOSE`. -/
public mp def clientSftpTcpWrite (r : &mut ClientRoot) requires
  Sftp.Channel.Wf r.chan ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.sec.userSk = r.sec.userSk ∧ r'.sec.cipherKeys = r.sec.cipherKeys ∧ r'.tr.expectedHostPk = r.tr.expectedHostPk ∧ r'.tr.sessionId = r.tr.sessionId ∧ r'.tr.userPk = r.tr.userPk ∧
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen = r.tr.icLen ∧
  r'.tr.isLen = r.tr.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport : Result Unit Unit := do
  let mut rLen64 : UInt64 := 0
  let len1 := encodeSftpOpenPkt (&mut r.scratch.sftpOutBuf) 1 (&"hello.txt") 0x1A
  if len1 > 1024 then return err ()
  let h1 := try? clientSftpLargeRpc r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&r.scratch.sftpOutBuf[0...<len1]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  let rLen1 := rLen64.toUsize
  if h1.pktType != fxpHandle || rLen1 < sftpHandleFrameLen || rLen1 > 1024 then
    return err ()
  let slot1 := try? decodeSftpHandleReply (&r.scratch.sftpBuf[sftpHdrLen...<rLen1])
  let len2 := encodeSftpWritePkt (&mut r.scratch.sftpOutBuf) 2 slot1 (&"hello from millipede sftp\n")
  if len2 > 1024 then return err ()
  let h2 := try? clientSftpLargeRpc r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&r.scratch.sftpOutBuf[0...<len2]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  let rLen2 := rLen64.toUsize
  if h2.pktType != fxpStatus || rLen2 < sftpStatusLen || rLen2 > 1024 then
    return err ()
  let c2 := try? decodeSftpStatusReply (&r.scratch.sftpBuf[sftpHdrLen...<rLen2])
  if c2 != 0 then
    return err ()
  let len3 := encodeSftpHandleCmdPkt (&mut r.scratch.sftpOutBuf) fxpClose 3 slot1
  if len3 > 1024 then return err ()
  let h3 := try? clientSftpLargeRpc r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&r.scratch.sftpOutBuf[0...<len3]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  if h3.pktType != fxpStatus then
    return err ()
  return ok ()

/- TCP SFTP part 1b: `STAT` `"hello.txt"` and verify size `26`. -/
public mp def clientSftpTcpStat (r : &mut ClientRoot) requires
  Sftp.Channel.Wf r.chan ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.sec.userSk = r.sec.userSk ∧ r'.sec.cipherKeys = r.sec.cipherKeys ∧ r'.tr.expectedHostPk = r.tr.expectedHostPk ∧ r'.tr.sessionId = r.tr.sessionId ∧ r'.tr.userPk = r.tr.userPk ∧
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen = r.tr.icLen ∧
  r'.tr.isLen = r.tr.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport : Result Unit Unit := do
  let mut rLen64 : UInt64 := 0
  let len4 := encodeSftpPathCmdPkt (&mut r.scratch.sftpOutBuf) 17 4 (&"hello.txt")
  if len4 > 1024 then return err ()
  let h4 := try? clientSftpLargeRpc r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&r.scratch.sftpOutBuf[0...<len4]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  let rLen4 := rLen64.toUsize
  if h4.pktType != fxpAttrs || rLen4 < 21 || rLen4 > 1024 then
    return err ()
  let sz := try? decodeSftpAttrsSizeReply (&r.scratch.sftpBuf[sftpHdrLen...<rLen4])
  if sz != 26 then
    return err ()
  return ok ()

/- TCP SFTP part 1: `OPEN` (write|creat|trunc) → `WRITE` → `CLOSE` → `STAT`. -/
public mp def clientSftpTcpPart1 (r : &mut ClientRoot) requires
  Sftp.Channel.Wf r.chan ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.sec.userSk = r.sec.userSk ∧ r'.sec.cipherKeys = r.sec.cipherKeys ∧ r'.tr.expectedHostPk = r.tr.expectedHostPk ∧ r'.tr.sessionId = r.tr.sessionId ∧ r'.tr.userPk = r.tr.userPk ∧
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen = r.tr.icLen ∧
  r'.tr.isLen = r.tr.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport : Result Unit Unit := do
  try? clientSftpTcpWrite (&mut r)
  return clientSftpTcpStat (&mut r)

/- TCP SFTP part 2a: `OPEN` (read) → `READ` → `CLOSE`. -/
public mp def clientSftpTcpRead (r : &mut ClientRoot) requires
  Sftp.Channel.Wf r.chan ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.sec.userSk = r.sec.userSk ∧ r'.sec.cipherKeys = r.sec.cipherKeys ∧ r'.tr.expectedHostPk = r.tr.expectedHostPk ∧ r'.tr.sessionId = r.tr.sessionId ∧ r'.tr.userPk = r.tr.userPk ∧
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen = r.tr.icLen ∧
  r'.tr.isLen = r.tr.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport : Result Unit Unit := do
  let mut rLen64 : UInt64 := 0
  let len5 := encodeSftpOpenPkt (&mut r.scratch.sftpOutBuf) 5 (&"hello.txt") 1
  if len5 > 1024 then return err ()
  let h5 := try? clientSftpLargeRpc r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&r.scratch.sftpOutBuf[0...<len5]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  let rLen5 := rLen64.toUsize
  if h5.pktType != fxpHandle || rLen5 < sftpHandleFrameLen || rLen5 > 1024 then
    return err ()
  let slot2 := try? decodeSftpHandleReply (&r.scratch.sftpBuf[sftpHdrLen...<rLen5])
  let len6 := encodeSftpReadPkt (&mut r.scratch.sftpOutBuf) 6 slot2 0 64
  if len6 > 1024 then return err ()
  let h6 := try? clientSftpLargeRpc r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&r.scratch.sftpOutBuf[0...<len6]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  let rLen6 := rLen64.toUsize
  if h6.pktType != fxpData || rLen6 < 13 || rLen6 > 1024 then
    return err ()
  try? verifySftpReadHello (&r.scratch.sftpBuf[sftpHdrLen...<rLen6])
  let len7 := encodeSftpHandleCmdPkt (&mut r.scratch.sftpOutBuf) fxpClose 7 slot2
  if len7 > 1024 then return err ()
  let h7 := try? clientSftpLargeRpc r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&r.scratch.sftpOutBuf[0...<len7]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  if h7.pktType != fxpStatus then
    return err ()
  return ok ()

/- TCP SFTP part 2b: `OPENDIR` → `READDIR` → `CLOSE`. -/
public mp def clientSftpTcpDir (r : &mut ClientRoot) requires
  Sftp.Channel.Wf r.chan ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.sec.userSk = r.sec.userSk ∧ r'.sec.cipherKeys = r.sec.cipherKeys ∧ r'.tr.expectedHostPk = r.tr.expectedHostPk ∧ r'.tr.sessionId = r.tr.sessionId ∧ r'.tr.userPk = r.tr.userPk ∧
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen = r.tr.icLen ∧
  r'.tr.isLen = r.tr.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport : Result Unit Unit := do
  let mut rLen64 : UInt64 := 0
  let len8 := encodeSftpPathCmdPkt (&mut r.scratch.sftpOutBuf) fxpOpendir 8 (&".")
  if len8 > 1024 then return err ()
  let h8 := try? clientSftpLargeRpc r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&r.scratch.sftpOutBuf[0...<len8]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  let rLen8 := rLen64.toUsize
  if h8.pktType != fxpHandle || rLen8 < sftpHandleFrameLen || rLen8 > 1024 then
    return err ()
  let dslot := try? decodeSftpHandleReply (&r.scratch.sftpBuf[sftpHdrLen...<rLen8])
  let len9 := encodeSftpHandleCmdPkt (&mut r.scratch.sftpOutBuf) fxpReaddir 9 dslot
  if len9 > 1024 then return err ()
  let h9 := try? clientSftpLargeRpc r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&r.scratch.sftpOutBuf[0...<len9]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  if h9.pktType != fxpName then
    return err ()
  let len10 := encodeSftpHandleCmdPkt (&mut r.scratch.sftpOutBuf) fxpClose 10 dslot
  if len10 > 1024 then return err ()
  let h10 := try? clientSftpLargeRpc r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&r.scratch.sftpOutBuf[0...<len10]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  if h10.pktType != fxpStatus then
    return err ()
  return ok ()

/- TCP SFTP part 2: `OPEN` (read) → `READ` → `CLOSE` → `OPENDIR` → `READDIR` → `CLOSE`. -/
public mp def clientSftpTcpPart2 (r : &mut ClientRoot) requires
  Sftp.Channel.Wf r.chan ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.sec.userSk = r.sec.userSk ∧ r'.sec.cipherKeys = r.sec.cipherKeys ∧ r'.tr.expectedHostPk = r.tr.expectedHostPk ∧ r'.tr.sessionId = r.tr.sessionId ∧ r'.tr.userPk = r.tr.userPk ∧
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen = r.tr.icLen ∧
  r'.tr.isLen = r.tr.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport : Result Unit Unit := do
  try? clientSftpTcpRead (&mut r)
  return clientSftpTcpDir (&mut r)

/- Run TCP SFTP test: either verify path-traversal rejection (`expectReject`) or perform full
`OPEN`/`WRITE`/`CLOSE`/`STAT`/`OPEN`/`READ`/`CLOSE`/`OPENDIR`/`READDIR`/`CLOSE` roundtrip. -/
public mp def clientSftpTcpRun (r : &mut ClientRoot) requires
  r.cfg.testPathLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cipher.active = r.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.sec.userSk = r.sec.userSk ∧ r'.sec.cipherKeys = r.sec.cipherKeys ∧
  r'.tr.expectedHostPk = r.tr.expectedHostPk ∧ r'.tr.sessionId = r.tr.sessionId ∧ r'.tr.userPk = r.tr.userPk ∧
  r'.tr.vcLen = r.tr.vcLen ∧ r'.tr.vsLen = r.tr.vsLen ∧ r'.tr.icLen = r.tr.icLen ∧
  r'.tr.isLen = r.tr.isLen ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  (result = ok () → r'.chan.phase.toNat = 3) :
  Result Unit Unit := do
  let mut rLen64 : UInt64 := 0
  if r.cfg.testMode == 2 then
    let len0 := encodeSftpOpenPkt (&mut r.scratch.sftpOutBuf) 10
      (&r.cfg.testPath[0...<r.cfg.testPathLen.toUsize]) 1
    if len0 > 1024 then return err ()
    let hdr := try? clientSftpLargeRpc r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys)
      (&mut r.sec.ptSec) (&r.scratch.sftpOutBuf[0...<len0]) (&mut r.scratch.sftpBuf)
      (&mut r.kex.kexOutBuf) (&mut rLen64)
    let rLen0 := rLen64.toUsize
    if hdr.pktType != fxpStatus || rLen0 < sftpStatusLen || rLen0 > 1024 then
      return err ()
    let code := try? decodeSftpStatusReply (&r.scratch.sftpBuf[sftpHdrLen...<rLen0])
    if code == 0 then
      return err ()
    return clientCloseChannel r.outFd (&mut r.io) (&mut r.chan) (&mut r.cipher)
      (&r.sec.cipherKeys) (&mut r.sec.ptSec)
  try? clientSftpTcpPart1 (&mut r)
  try? clientSftpTcpPart2 (&mut r)
  return clientCloseChannel r.outFd (&mut r.io) (&mut r.chan) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec)

/- Fill a 32-byte `Secret UInt8` key buffer with `val`. -/
public mp def clientFillSecretKey32 (val : UInt8) (out : &mut Arr (Secret UInt8) 32) : Unit := do
  for i in 0...<32 do
    out[i] := val

/- Load client OpenSSH private key from `--key` CLI flag; returns `ok true` if loaded, `ok false` if absent. -/
set_option maxRecDepth 2048 in
public mp def clientInitUserKey (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (keyScratchA keyScratchB : &mut Arr UInt8 1024) (keyScratchBin : &mut Arr UInt8 768)
  (keyScratchPriv : &mut Arr UInt8 512) (userSk : &mut Arr (Secret UInt8) 32)
  (userPk : &mut Arr UInt8 32) requires cmdLen ≤ 4096 ensures True : Result Unit Bool := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--key") (&mut valBuf) with
  | ok klen =>
    if klen ≤ 255 then
      let mut skTmp : Arr UInt8 32 := .replicate _ 0
      try? loadOpenSshEd25519Key (&valBuf[0...<klen]) (&mut keyScratchA) (&mut keyScratchB)
        (&mut keyScratchBin) (&mut keyScratchPriv) (&mut skTmp) (&mut userPk)
      for i in 0...<32 do
        userSk[i] := skTmp[i]
        skTmp[i] := 0
      return ok true
    else
      return err ()
  | err _ =>
    return ok false

/- Load expected server host public key from `--host-pub` CLI flag; returns `ok true` if loaded, `ok false` if absent. -/
set_option maxRecDepth 2048 in
public mp def clientInitHostPub (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (keyScratchA : &mut Arr UInt8 1024) (expectedHostPk : &mut Arr UInt8 32)
  requires cmdLen ≤ 4096 ensures True : Result Unit Bool := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--host-pub") (&mut valBuf) with
  | ok hlen =>
    if hlen ≤ 255 then
      try? loadAuthorizedEd25519Key (&valBuf[0...<hlen]) (&mut keyScratchA) (&mut expectedHostPk)
      return ok true
    else
      return err ()
  | err _ =>
    return ok false

/- Load client OpenSSH key and host public key from CLI flags; returns `ok true` if both loaded. -/
public mp def clientInitLoadKeys (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (keyScratchA keyScratchB : &mut Arr UInt8 1024) (keyScratchBin : &mut Arr UInt8 768)
  (keyScratchPriv : &mut Arr UInt8 512) (userSk : &mut Arr (Secret UInt8) 32)
  (userPk expectedHostPk : &mut Arr UInt8 32)
  requires cmdLen ≤ 4096 ensures True : Result Unit Bool := do
  let hasUser := try? clientInitUserKey (&cmdBuf) cmdLen (&mut keyScratchA) (&mut keyScratchB)
    (&mut keyScratchBin) (&mut keyScratchPriv) (&mut userSk) (&mut userPk)
  let hasHost := try? clientInitHostPub (&cmdBuf) cmdLen (&mut keyScratchA) (&mut expectedHostPk)
  return ok (hasUser && hasHost)

/- Parse `--connect` port from `cmdBuf`. -/
set_option maxRecDepth 2048 in
public mp def clientInitConnectPort (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (tcpMode : &mut Bool) (connectPort : &mut UInt64)
  requires cmdLen ≤ 4096 ensures True : Result Unit Unit := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--connect") (&mut valBuf) with
  | ok plen =>
    if plen ≤ 255 then
      match parsePortArg (&valBuf[0...<plen]) with
      | ok port =>
        tcpMode := true
        connectPort := port
        return ok ()
      | err _ =>
        return err ()
    else
      return err ()
  | err _ =>
    return ok ()

/- Parse `--bad-path` or `--path` from `cmdBuf`, returning the path length. -/
public mp def clientInitTestPath (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (testMode : &mut UInt64) (testPath : &mut Arr UInt8 256)
  requires cmdLen ≤ 4096 ensures ∀ l, result = ok l → l ≤ 255 : Result Unit usize := do
  match findFlagValue (&cmdBuf) cmdLen (&"--bad-path") (&mut testPath) with
  | ok tlen =>
    if tlen ≤ 255 then
      testMode := 2
      return ok tlen
    else
      return err ()
  | err _ =>
    match findFlagValue (&cmdBuf) cmdLen (&"--path") (&mut testPath) with
    | ok tlen =>
      if tlen ≤ 255 then
        testMode := 1
        return ok tlen
      else
        return err ()
    | err _ =>
      return ok 0

/- Parse `--shell` or `--exec <cmd>` from `cmdBuf`, returning `execCmdLen`. -/
public mp def clientInitSessionMode (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (sessionMode : &mut UInt64) (execCmd : &mut Arr UInt8 256)
  requires cmdLen ≤ 4096 ensures ∀ l, result = ok l → l ≤ 255 : Result Unit usize := do
  if hasFlag (&cmdBuf) cmdLen (&"--shell") then
    sessionMode := 1
    return ok 0
  match findFlagValue (&cmdBuf) cmdLen (&"--exec") (&mut execCmd) with
  | ok clen =>
    if clen ≥ 1 && clen ≤ 255 then
      sessionMode := 2
      return ok clen
    else
      return err ()
  | err _ =>
    sessionMode := 0
    return ok 0

/- Derive deterministic test keys (only used when `--test-keys` is passed). -/
public mp def clientInitDefaultKeys (expectedHostPk : &mut Arr UInt8 32)
  (userSk : &mut Arr (Secret UInt8) 32) (userPk : &mut Arr UInt8 32)
  ensures True : Unit := do
  let mut hostSkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  clientFillSecretKey32 0x31 (&mut hostSkSec)
  let mut hostPkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  Ed25519.edDerivePk (&mut hostPkSec) (&hostSkSec)
  releaseArr32 (&hostPkSec) (&mut expectedHostPk)
  clientZeroizeSec32 (&mut hostSkSec)
  clientFillSecretKey32 0x42 (&mut userSk)
  let mut userPkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  Ed25519.edDerivePk (&mut userPkSec) (&userSk)
  releaseArr32 (&userPkSec) (&mut userPk)

/- Parse CLI args and load OpenSSH client key / host public key (or `--test-keys`), returning `testPathLen`. -/
public mp def clientInitFromArgs (cmdBuf : &mut Arr UInt8 4096)
  (keyScratchA keyScratchB : &mut Arr UInt8 1024) (keyScratchBin : &mut Arr UInt8 768)
  (keyScratchPriv : &mut Arr UInt8 512) (userSk : &mut Arr (Secret UInt8) 32)
  (userPk expectedHostPk : &mut Arr UInt8 32)
  (tcpMode : &mut Bool) (connectPort : &mut UInt64) (testMode : &mut UInt64)
  (testPath : &mut Arr UInt8 256) (sessionMode : &mut UInt64) (execCmd : &mut Arr UInt8 256)
  (execCmdLen : &mut usize) (keysLoaded testKeys : &mut Bool)
  ensures (∀ l, result = ok l → l ≤ 255) ∧ execCmdLen' ≤ 255 : Result Unit usize := do
  let cmdLen := Args.readCmdline (&mut cmdBuf)
  execCmdLen := 0
  keysLoaded := false
  testKeys := hasFlag (&cmdBuf) cmdLen (&"--test-keys")
  try? clientInitConnectPort (&cmdBuf) cmdLen (&mut tcpMode) (&mut connectPort)
  let tlen := try? clientInitTestPath (&cmdBuf) cmdLen (&mut testMode) (&mut testPath)
  let clen := try? clientInitSessionMode (&cmdBuf) cmdLen (&mut sessionMode) (&mut execCmd)
  execCmdLen := clen
  if testKeys then
    clientInitDefaultKeys (&mut expectedHostPk) (&mut userSk) (&mut userPk)
    keysLoaded := true
  else
    let loaded := try? clientInitLoadKeys (&cmdBuf) cmdLen (&mut keyScratchA) (&mut keyScratchB)
      (&mut keyScratchBin) (&mut keyScratchPriv) (&mut userSk) (&mut userPk) (&mut expectedHostPk)
    keysLoaded := loaded
  return ok tlen

/- Connect TCP socket to `127.0.0.1:<r.cfg.connectPort>` when TCP mode is active. -/
public mp def clientInitTcpConnect (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .init ensures
  ClientRoot.Inv r' ∧ r'.phase = r.phase ∧ r'.cipher.active = r.cipher.active : Result Unit Unit := do
  if !r.cfg.tcpMode || r.outFd != stdoutFd then
    return ok ()
  if r.cfg.connectPort < 1 || r.cfg.connectPort ≥ 65536 then
    return err ()
  match tcpConnect 127 0 0 1 r.cfg.connectPort with
  | err _ => return err ()
  | ok cfd =>
    Input.start (&mut r.io.inp) cfd
    r.outFd := cfd
    return ok ()

/- Initialise `ClientRoot` from CLI arguments and OpenSSH key files. -/
set_option maxRecDepth 2048 in
public mp def clientInit (r : &mut ClientRoot) ensures
  ClientRoot.Inv r' : Unit := do
  Input.start (&mut r.io.inp) stdinFd
  CipherState.init (&mut r.cipher)
  clientZeroizeSec32 (&mut r.sec.userSk)
  CipherKeys.init (&mut r.sec.cipherKeys)
  clientZeroizeSecretWire (&mut r.sec.ptSec)
  let mut tcpMode := false
  let mut connectPort : UInt64 := 0
  let mut testMode : UInt64 := 0
  let mut testPath : Arr UInt8 256 := .replicate _ 0
  let mut testPathLen : usize := 0
  let mut sessionMode : UInt64 := 0
  let mut execCmd : Arr UInt8 256 := .replicate _ 0
  let mut execCmdLen : usize := 0
  let mut keysLoaded := false
  let mut testKeys := false
  let mut initOk := true
  match clientInitFromArgs (&mut r.scratch.cmdBuf) (&mut r.scratch.keyScratchA)
      (&mut r.scratch.keyScratchB) (&mut r.scratch.keyScratchBin) (&mut r.scratch.keyScratchPriv)
      (&mut r.sec.userSk) (&mut r.tr.userPk) (&mut r.tr.expectedHostPk) (&mut tcpMode)
      (&mut connectPort) (&mut testMode) (&mut testPath) (&mut sessionMode) (&mut execCmd)
      (&mut execCmdLen) (&mut keysLoaded) (&mut testKeys) with
  | ok tl =>
    testPathLen := tl
    initOk := true
  | err _ => initOk := false
  let keysMode : UInt8 := if !initOk || !keysLoaded then 0 else if testKeys then 2 else 1
  if !initOk then
    tcpMode := true
    connectPort := 0
  ClientConfig.init (&mut r.cfg) tcpMode connectPort testMode (&testPath) testPathLen.toUInt64
    sessionMode (&execCmd) execCmdLen.toUInt64 keysMode
  r.closed := false
  r.failed := false
  r.phase := .init
  r.outFd := stdoutFd
  r.transport := ⟨.init, 0, 0⟩
  r.chan := Sftp.Channel.mk 0 0 0 sessionChannelInitWin 0 sessionChannelMaxPkt false false
  r.handleSlot := 0
  r.tr.vcLen := 0
  r.tr.vsLen := 0
  r.tr.icLen := 0
  r.tr.isLen := 0
  r.tr.strictKex := false
  r.tr.kexGuessOk := true
  r.pty.ttyRawActive := false
  r.pty.localEofSent := false

/- Send channel control message (`SSH_MSG_CHANNEL_EOF` or `SSH_MSG_CHANNEL_CLOSE`) on channel 0. -/
public mp def clientSendChannelCtrl (msgType : UInt8) (outFd : UInt64) (io : &mut IoStream)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  ensures cs'.active = cs.active : Result Unit Unit := do
  let mut buf : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelCtrl msgType (&mut buf)
  return clientSendPkt outFd (&buf[0...<sessionChannelCtrlLen]) (&mut io) (&mut cs) (&ck)
    (&mut ptSec)

/- Restore local stdin TTY if `ttyRawActive` is set. -/
public mp def clientRestoreTtyIfActive (ttyRawActive : Bool) (savedTermios : &Arr UInt8 64)
  requires True ensures True : Unit := do
  if ttyRawActive then
    match tryTtyRestore stdinFd (&savedTermios) with
    | ok _ => return ()
    | err _ => return ()

/- Restore local TTY if active, zeroize all secrets, and transition `r` to `.rejected` / `closed`. -/
public mp def clientFailReject (r : &mut ClientRoot) requires
  Sftp.Channel.Wf r.chan ∧ r.cfg.testPathLen ≤ 255 ∧ r.cfg.execCmdLen ≤ 255 ∧
  r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧ r.tr.icLen ≤ 300 ∧ r.tr.isLen ≤ 300 ensures
  ClientRoot.Inv r' ∧ r'.closed = true ∧ r'.failed = true ∧ r'.phase = .rejected : Unit := do
  clientRestoreTtyIfActive r.pty.ttyRawActive (&r.pty.savedTermios)
  clientZeroizeSec32 (&mut r.sec.userSk)
  CipherKeys.zeroize (&mut r.sec.cipherKeys)
  clientZeroizeSecretWire (&mut r.sec.ptSec)
  CipherState.zeroize (&mut r.cipher)
  r.pty.ttyRawActive := false
  r.phase := .rejected
  r.failed := true
  r.closed := true

/- Restore local TTY if active, zeroize all secrets, and transition `r` to `.closed`. -/
public mp def clientCloseClean (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧
  (r.phase = .sftpOpen ∨ r.phase = .sftpHandleOpen ∨ r.phase = .shellActive ∨ r.phase = .closed)
  ensures ClientRoot.Inv r' ∧ r'.closed = true ∧ r'.phase = .closed : Unit := do
  clientRestoreTtyIfActive r.pty.ttyRawActive (&r.pty.savedTermios)
  clientZeroizeSec32 (&mut r.sec.userSk)
  CipherKeys.zeroize (&mut r.sec.cipherKeys)
  clientZeroizeSecretWire (&mut r.sec.ptSec)
  CipherState.zeroize (&mut r.cipher)
  r.pty.ttyRawActive := false
  r.phase := .closed
  r.closed := true

/- Process one decrypted SSH packet received during `.shellActive`.
Returns `ok true` if `SSH_MSG_CHANNEL_CLOSE` was received, `ok false` otherwise. -/
public mp def clientHandleShellPacket (pkt : &[UInt8]) (shellInBuf : &mut Arr UInt8 1024)
  requires 1 ≤ pkt.len ∧ pkt.len ≤ sessionPayloadMax ensures True : Result Unit Bool := do
  let msg := pkt[0]
  if msg == sshMsgChannelData then
    match parseChannelData1024 pkt (&mut shellInBuf) with
    | err _ =>
      return err ()
    | ok dlen =>
      if dlen > 0 && dlen ≤ 1024 then
        let _ := Io.writeAll stdoutFd (&shellInBuf[0...<dlen])
      return ok false
  else if msg == sshMsgChannelExtData then
    let mut er := pkt.reader
    match Codec.readU8 (&mut er) with
    | err _ => return ok false
    | ok _ =>
      match Codec.readBE4 (&mut er) with
      | err _ => return ok false
      | ok _ =>
        match Codec.readBE4 (&mut er) with
        | err _ => return ok false
        | ok _ =>
          match Codec.readLengthPrefixed (&mut er) 1024 (&mut shellInBuf[0...<1024]) with
          | ok dlen =>
            if dlen > 0 && dlen ≤ 1024 then
              let _ := Io.writeAll stdoutFd (&shellInBuf[0...<dlen])
            return ok false
          | err _ =>
            return ok false
  else if msg == sshMsgChannelClose then
    return ok true
  return ok false

/- Handle `revIn` readiness during `clientStepShellPoll`. -/
public mp def clientPollReadStdin (outFd : UInt64) (io : &mut IoStream)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (shellInBuf : &mut Arr UInt8 1024) (shellOutBuf : &mut Arr UInt8 sessionPayloadMax)
  (revIn : UInt64) (localEofSent doneOut : &mut Bool)
  ensures cs'.active = cs.active : Unit := do
  if !doneOut && !localEofSent && (revIn &&& (pollIn ||| pollHup)) != 0 then
    let n := fdRead stdinFd (&mut shellInBuf[0...<1024])
    if n > 0 && n ≤ 1024 then
      let dlen := n.toUsize
      let plen := buildChannelData1024 (&shellInBuf[0...<dlen]) (&mut shellOutBuf)
      if plen ≥ 1 && plen ≤ sessionPayloadMax then
        match clientSendPkt outFd (&shellOutBuf[0...<plen]) (&mut io)
            (&mut cs) (&ck) (&mut ptSec) with
        | err _ => doneOut := true
        | ok _ => let _ := 0
    else if n == 0 || (n < 0 && n != errAgain) then
      match clientSendChannelCtrl sshMsgChannelEof outFd (&mut io) (&mut cs) (&ck) (&mut ptSec) with
      | ok _ => localEofSent := true
      | err _ => localEofSent := true

/- Handle `revSock` readiness during `clientStepShellPoll`. -/
public mp def clientPollReadSock (io : &mut IoStream)
  (cs : &mut CipherState) (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (shellInBuf : &mut Arr UInt8 1024) (revSock : UInt64)
  (doneOut failOut : &mut Bool)
  ensures cs'.active = cs.active : Unit := do
  if !doneOut && (revSock &&& pollIn) != 0 then
    match clientRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec) with
    | err _ =>
      doneOut := true
    | ok n =>
      if n < 1 || n > sessionPayloadMax then
        doneOut := true
        failOut := true
      else
        match clientHandleShellPacket (&io.pkt[0...<n]) (&mut shellInBuf) with
        | err _ =>
          doneOut := true
          failOut := true
        | ok closed =>
          if closed then
            doneOut := true
  else if !doneOut && (revSock &&& (pollHup ||| pollErr)) != 0 then
    doneOut := true

/- Poll stdin+socket (when `!localEofSent`) or socket only (when `localEofSent`),
returning `true` on success or `false` on error. -/
public mp def clientPollTwoOrOneOk (localEofSent : Bool) (sockFd : UInt64)
  (revIn revSock : &mut UInt64) ensures True : Bool := do
  if !localEofSent then
    match pollTwo stdinFd pollIn sockFd pollIn clientPollTimeoutMs (&mut revIn) (&mut revSock) with
    | ok _ => return true
    | err _ => return false
  else
    revIn := 0
    match pollOne sockFd pollIn clientPollTimeoutMs (&mut revSock) with
    | ok _ => return true
    | err _ => return false

/- Send `SSH_MSG_CHANNEL_CLOSE` on shell exit without exposing sub-field mutations. -/
public mp def clientSendCloseShellInner (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .shellActive ensures
  ClientRoot.Inv r' ∧ r'.phase = .shellActive : Result Unit Unit := do
  return clientSendChannelCtrl sshMsgChannelClose r.outFd (&mut r.io) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec)

/- Finish shell step on `done`: send `SSH_MSG_CHANNEL_CLOSE` if not failed, then close/reject. -/
public mp def clientFinishShellStep (r : &mut ClientRoot) (fail : Bool)
  requires ClientRoot.Inv r ∧ r.phase = .shellActive ensures ClientRoot.Inv r' : Unit := do
  if !fail then
    match clientSendCloseShellInner (&mut r) with
    | ok _ => clientCloseClean (&mut r)
    | err _ => clientCloseClean (&mut r)
  else
    clientFailReject (&mut r)

/- One `pollTwo`/`pollOne` iteration between local stdin/stdout and encrypted SSH TCP socket. -/
public mp def clientStepShellPollInner (r : &mut ClientRoot) (failOut : &mut Bool)
  requires ClientRoot.Inv r ∧ r.phase = .shellActive ensures
  ClientRoot.Inv r' ∧ r'.phase = .shellActive : Bool := do
  let mut done := false
  let mut fail := false
  let mut revIn : UInt64 := 0
  let mut revSock : UInt64 := 0
  if !clientPollTwoOrOneOk r.pty.localEofSent r.io.inp.fd (&mut revIn) (&mut revSock) then
    done := true
  clientPollReadStdin r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
    (&mut r.pty.shellInBuf) (&mut r.pty.shellOutBuf) revIn (&mut r.pty.localEofSent) (&mut done)
  clientPollReadSock (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
    (&mut r.pty.shellInBuf) revSock (&mut done) (&mut fail)
  failOut := fail
  return done

/- One `pollTwo`/`pollOne` iteration between local stdin/stdout and encrypted SSH TCP socket. -/
public mp def clientStepShellPollAndFinish (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .shellActive ensures ClientRoot.Inv r' : Unit := do
  let mut fail := false
  let done := clientStepShellPollInner (&mut r) (&mut fail)
  if done then
    clientFinishShellStep (&mut r) fail

/- Drain one buffered SSH packet from `io` without mutating `ClientRoot`. -/
public mp def clientDrainOnePkt (io : &mut IoStream) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax)
  (shellInBuf : &mut Arr UInt8 1024) (failOut : &mut Bool)
  ensures cs'.active = cs.active : Bool := do
  match clientRecvPkt (&mut io) (&mut cs) (&ck) (&mut ptSec) with
  | err _ =>
    return true
  | ok n =>
    if n < 1 || n > sessionPayloadMax then
      failOut := true
      return true
    else
      match clientHandleShellPacket (&io.pkt[0...<n]) (&mut shellInBuf) with
      | err _ =>
        failOut := true
        return true
      | ok closed =>
        return closed

/- Drain one buffered SSH packet from `io` during `.shellActive`. -/
public mp def clientStepShellDrainInner (r : &mut ClientRoot) (failOut : &mut Bool)
  requires ClientRoot.Inv r ∧ r.phase = .shellActive ensures
  ClientRoot.Inv r' ∧ r'.phase = .shellActive : Bool := do
  return clientDrainOnePkt (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
    (&mut r.pty.shellInBuf) (&mut failOut)

/- Drain one buffered SSH packet from `io` during `.shellActive`. -/
public mp def clientStepShellDrainAndFinish (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .shellActive ensures ClientRoot.Inv r' : Unit := do
  let mut fail := false
  let done := clientStepShellDrainInner (&mut r) (&mut fail)
  if done then
    clientFinishShellStep (&mut r) fail

/- Poll-based multiplexing step between local stdin/stdout and encrypted SSH TCP socket. -/
public mp def clientStepShell (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .shellActive ensures ClientRoot.Inv r' : Unit := do
  if r.io.inp.pos < r.io.inp.len then
    clientStepShellDrainAndFinish (&mut r)
  else
    clientStepShellPollAndFinish (&mut r)

/- Inner helper for stdio `clientSftpOpen`. -/
public mp def clientSftpOpenInner (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .sftpOpen ensures
  ClientRoot.Inv r' ∧ r'.phase = .sftpOpen : Result Unit Unit := do
  return clientSftpOpen r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
    (&mut r.scratch.bufA) (&mut r.scratch.bufB) (&mut r.scratch.bufC) (&mut r.handleSlot)

/- Run `.sftpOpen` step of the SSH/SFTP client reactor. -/
public mp def clientStepSftpOpen (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .sftpOpen ensures ClientRoot.Inv r' : Unit := do
  if r.cfg.tcpMode then
    match clientSftpTcpRun (&mut r) with
    | err _ => clientFailReject (&mut r)
    | ok _ => clientCloseClean (&mut r)
  else
    match clientSftpOpenInner (&mut r) with
    | err _ => clientFailReject (&mut r)
    | ok _ => r.phase := .sftpHandleOpen

/- Inner helper for stdio `clientSftpClose`. -/
public mp def clientSftpCloseInner (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .sftpHandleOpen ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.phase = .sftpHandleOpen ∧
  r'.transport = r.transport ∧ r'.cipher.active = r.cipher.active ∧
  (result = ok () → r'.chan.phase.toNat = 3) : Result Unit Unit := do
  return clientSftpClose r.outFd (&mut r.io) (&mut r.chan) (&mut r.cipher) (&r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&mut r.scratch.bufA) (&mut r.scratch.bufB) (&mut r.scratch.bufC)
    r.handleSlot

/- Run `.sftpHandleOpen` step of the SSH/SFTP client reactor. -/
public mp def clientStepSftpHandle (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .sftpHandleOpen ensures ClientRoot.Inv r' : Unit := do
  match clientSftpCloseInner (&mut r) with
  | err _ => clientFailReject (&mut r)
  | ok _ => clientCloseClean (&mut r)

/- Inner helper for `clientSftpInit` in `.sftpReady`. -/
public mp def clientSftpInitInner (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .sftpReady ensures
  ClientRoot.Inv r' ∧ r'.phase = .sftpReady : Result Unit Unit := do
  return clientSftpInit r.outFd (&mut r.io) (&mut r.cipher) (&r.sec.cipherKeys) (&mut r.sec.ptSec)
    (&mut r.scratch.bufA) (&mut r.scratch.bufB) (&mut r.scratch.bufC)

/- Run one SFTP-phase step of the SSH/SFTP client reactor. -/
public mp def clientStepSftp (r : &mut ClientRoot) requires ClientRoot.Inv r ensures
  ClientRoot.Inv r' : Unit := do
  match r.phase with
  | .shellActive =>
    clientStepShell (&mut r)
  | .sftpReady =>
    match clientSftpInitInner (&mut r) with
    | err _ => clientFailReject (&mut r)
    | ok _ =>
      r.phase := .sftpOpen
  | .sftpOpen =>
    clientStepSftpOpen (&mut r)
  | .sftpHandleOpen =>
    clientStepSftpHandle (&mut r)
  | .closed =>
    clientCloseClean (&mut r)
  | _ =>
    clientFailReject (&mut r)

/- Inner helper for TCP connect + banner exchange. -/
public mp def clientBannerInner (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .init ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cfg.testPathLen ≤ 255 ∧ r'.cfg.execCmdLen ≤ 255 ∧
  r'.tr.vcLen ≤ 64 ∧ r'.tr.vsLen ≤ 64 ∧ r'.tr.icLen ≤ 300 ∧ r'.tr.isLen ≤ 300 ∧
  r'.phase = .init ∧ r'.cipher.active = false ∧
  (result = ok () → r'.transport.state = .bannerSent) : Result Unit Unit := do
  try? clientInitTcpConnect (&mut r)
  return clientStageBanner (&mut r)

/- Run `.init` banner exchange step of the SSH/SFTP client reactor. -/
public mp def clientStepBanner (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .init ensures ClientRoot.Inv r' : Unit := do
  if !r.cfg.keysLoaded then
    clientFailReject (&mut r)
  else
    match clientBannerInner (&mut r) with
    | err _ => clientFailReject (&mut r)
    | ok _ => r.phase := .bannerExchanged

/- Run `.bannerExchanged` key-exchange step of the SSH/SFTP client reactor. -/
public mp def clientStepKex (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .bannerExchanged ensures ClientRoot.Inv r' : Unit := do
  match clientStageKex (&mut r) with
  | err _ => clientFailReject (&mut r)
  | ok _ => r.phase := .userAuth

/- Inner helper for `clientStepAuthSftp`. -/
public mp def clientAuthSftpInner (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .authenticated ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cfg = r.cfg ∧ r'.tr = r.tr ∧
  r'.cipher.active = true ∧ r'.transport = r.transport ∧ r'.phase = .authenticated ∧
  (result = ok () → r'.chan.phase.toNat ≥ 2) : Result Unit Unit := do
  return clientStageChannel r.outFd (&mut r.io) (&mut r.chan) (&mut r.cipher) (&r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&mut r.scratch.reqBuf)

/- Start SFTP channel from `.authenticated`. -/
public mp def clientStepAuthSftp (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .authenticated ensures ClientRoot.Inv r' : Unit := do
  match clientAuthSftpInner (&mut r) with
  | err _ => clientFailReject (&mut r)
  | ok _ => r.phase := .sftpReady

/- Inner helper for `clientStepAuthExec`. -/
public mp def clientAuthExecInner (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .authenticated ∧ 1 ≤ r.cfg.execCmdLen ∧
    r.cfg.execCmdLen ≤ 255 ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cfg = r.cfg ∧ r'.tr = r.tr ∧
  r'.cipher.active = true ∧ r'.transport = r.transport ∧ r'.phase = .authenticated ∧
  (result = ok () → r'.chan.phase.toNat ≥ 2) : Result Unit Unit := do
  let clen := r.cfg.execCmdLen.toUsize
  return clientStagePtyShell r.outFd (&mut r.io) (&mut r.chan) (&mut r.cipher) (&r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&mut r.scratch.reqBuf) true (&r.cfg.execCmd[0...<clen])
    (&mut r.pty.ttyRawActive) (&mut r.pty.savedTermios)

/- Start PTY + exec session from `.authenticated`. -/
public mp def clientStepAuthExec (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .authenticated ensures ClientRoot.Inv r' : Unit := do
  if r.cfg.execCmdLen == 0 || r.cfg.execCmdLen > 255 then
    clientFailReject (&mut r)
  else
    match clientAuthExecInner (&mut r) with
    | err _ => clientFailReject (&mut r)
    | ok _ => r.phase := .shellActive

/- Inner helper for `clientStepAuthShell`. -/
public mp def clientAuthShellInner (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .authenticated ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cfg = r.cfg ∧ r'.tr = r.tr ∧
  r'.cipher.active = true ∧ r'.transport = r.transport ∧ r'.phase = .authenticated ∧
  (result = ok () → r'.chan.phase.toNat ≥ 2) : Result Unit Unit := do
  let empty : Arr UInt8 1 := .replicate _ 0
  return clientStagePtyShell r.outFd (&mut r.io) (&mut r.chan) (&mut r.cipher) (&r.sec.cipherKeys)
    (&mut r.sec.ptSec) (&mut r.scratch.reqBuf) false (&empty[0...<0])
    (&mut r.pty.ttyRawActive) (&mut r.pty.savedTermios)

/- Start PTY + interactive shell session from `.authenticated`. -/
public mp def clientStepAuthShell (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .authenticated ensures ClientRoot.Inv r' : Unit := do
  match clientAuthShellInner (&mut r) with
  | err _ => clientFailReject (&mut r)
  | ok _ => r.phase := .shellActive

/- Run `.authenticated` channel-open step of the SSH/SFTP client reactor. -/
public mp def clientStepAuthenticated (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .authenticated ensures ClientRoot.Inv r' : Unit := do
  if r.cfg.sessionMode == 0 then
    clientStepAuthSftp (&mut r)
  else if r.cfg.sessionMode == 2 then
    clientStepAuthExec (&mut r)
  else
    clientStepAuthShell (&mut r)

/- Inner helper for `.userAuth` stage. -/
public mp def clientStageAuthInner (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .userAuth ensures
  Sftp.Channel.Wf r'.chan ∧ r'.cfg.testPathLen ≤ 255 ∧ r'.cfg.execCmdLen ≤ 255 ∧
  r'.tr.vcLen ≤ 64 ∧ r'.tr.vsLen ≤ 64 ∧ r'.tr.icLen ≤ 300 ∧ r'.tr.isLen ≤ 300 ∧
  r'.tr.expectedHostPk = r.tr.expectedHostPk ∧ r'.tr.sessionId = r.tr.sessionId ∧
  r'.phase = .userAuth ∧ r'.cipher.active = true ∧
  (result = ok () → r'.transport.state = .connected) : Result Unit Unit := do
  return clientStageAuth r.outFd (&mut r.io) (&mut r.transport) (&mut r.cipher)
    (&r.sec.cipherKeys) (&mut r.sec.ptSec) (&r.tr.sessionId) (&r.sec.userSk) (&r.tr.userPk)
    (&mut r.scratch.signDataBuf) (&mut r.scratch.authOutBuf)

/- Run `.userAuth` step of the SSH/SFTP client reactor. -/
public mp def clientStepUserAuth (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .userAuth ensures ClientRoot.Inv r' : Unit := do
  match clientStageAuthInner (&mut r) with
  | err _ => clientFailReject (&mut r)
  | ok _ => r.phase := .authenticated

/- Run one step of the SSH/SFTP client reactor. -/
public mp def clientStep (r : &mut ClientRoot) requires ClientRoot.Inv r ensures
  ClientRoot.Inv r' : Unit := do
  if r.closed then
    clientRestoreTtyIfActive r.pty.ttyRawActive (&r.pty.savedTermios)
    r.pty.ttyRawActive := false
    let _ := sysExit (if r.failed then 1 else 0)
    return
  match r.phase with
  | .init =>
    clientStepBanner (&mut r)
  | .bannerExchanged =>
    clientStepKex (&mut r)
  | .userAuth =>
    clientStepUserAuth (&mut r)
  | .authenticated =>
    clientStepAuthenticated (&mut r)
  | _ =>
    clientStepSftp (&mut r)

mp program sshClient units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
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
  ClientRoot) init clientInit step clientStep invariant ClientRoot.Inv

end Millipede.Examples.Ssh.Client

mp unit
