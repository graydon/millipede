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

/-- Mutable state of the SSH/SFTP server reactor. This is data. -/
public structure ServerRoot where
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
  /-- active SFTP handle slot -/
  handleSlot : UInt32
  /-- buffered standard input and packet framing buffers -/
  io : IoStream
  /-- 256-byte scratch buffer A -/
  bufA : Arr UInt8 256
  /-- 256-byte scratch buffer B -/
  bufB : Arr UInt8 256
  /-- 256-byte scratch buffer C -/
  bufC : Arr UInt8 sessionBannerMax
  /-- AEAD cipher state (active after `NEWKEYS`) -/
  cipher : CipherState
  /-- 32-byte AEAD encryption key bytes (zeroized on close/error) -/
  encKeyBytes : Arr UInt8 32
  /-- 32-byte AEAD decryption key bytes (zeroized on close/error) -/
  decKeyBytes : Arr UInt8 32
  /-- 32-byte session identifier `H` -/
  sessionId : Arr UInt8 32
  /-- 32-byte Ed25519 host public key -/
  hostPk : Arr UInt8 32
  /-- 32-byte authorized client Ed25519 public key -/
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
  deriving Data

mp guard ServerRoot

/-- Coupled invariant relating `ServerRoot.phase` to `transport.state`, `auth.phase`, `chan`,
transcript lengths, and AEAD cipher activation. -/
public abbrev ServerRoot.Inv (r : ServerRoot) : Prop :=
  Spec.UserAuthWf r.auth ∧
  0 < r.auth.maxAttempts ∧
  Sftp.Channel.Wf r.chan ∧
  r.vcLen ≤ 64 ∧
  r.vsLen ≤ 64 ∧
  r.icLen ≤ 300 ∧
  r.isLen ≤ 300 ∧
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
public mp def serverSendPkt (payload : &[UInt8]) (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) requires
  1 ≤ payload.len ∧ payload.len ≤ sessionPayloadMax ensures
  cs'.active = cs.active : Result Unit Unit := do
  let ck := CipherKeys.fromBytes (&encBytes) (&decBytes)
  let mut ptSec : Arr (Secret UInt8) sessionWireMax := io.wire
  return sendStreamPacket stdoutFd payload (&mut io) (&mut cs) (&ck) (&mut ptSec)

/- Receive a packet through `Session.recvStreamPacket` using widened `CipherKeys`. -/
public mp def serverRecvPkt (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) ensures
  cs'.active = cs.active ∧ (∀ n, result = ok n → n ≤ sessionPayloadMax) :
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
public mp def readRandomBytes (randBuf : &mut Arr UInt8 96) (len : usize) requires len ≤ 96 :
  Bool := do
  return getRandom (&mut randBuf[0...<len]) 0 == len.toInt64

/- Read 16 random bytes via `readRandomBytes` and unpack four 32-bit cookie words. -/
public mp def getRandomCookie (randBuf : &mut Arr UInt8 96) (c0 c1 c2 c3 : &mut UInt64)
  requires c0 < 4294967296 ∧ c1 < 4294967296 ∧ c2 < 4294967296 ∧ c3 < 4294967296
  ensures c0' < 4294967296 ∧ c1' < 4294967296 ∧ c2' < 4294967296 ∧ c3' < 4294967296 :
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
  r'.phase = r.phase ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧
  r'.cipher.active = r.cipher.active ∧
  (result = ok () → r'.transport.state = .bannerSent) : Result Unit Unit := do
  try? sessionSendBanner stdoutFd true (&mut r.bufB)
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
  r'.encKeyBytes = r.encKeyBytes ∧ r'.decKeyBytes = r.decKeyBytes ∧ r'.hostPk = r.hostPk ∧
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
  try? serverSendPkt (&r.bufA[0...<sLen]) (&mut r.io) (&mut r.cipher)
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

/- Fill a 32-byte `Secret UInt8` key buffer with `val`. -/
public mp def fillHostKey32 (out : &mut Arr (Secret UInt8) 32) : Unit := do
  for i in 0...<32 do
    out[i] := 0x31

/- Run `mlkem768x25519-sha256` KEX exchange and derive directional AEAD key bytes. -/
public mp def serverKexExchange (r : &mut ServerRoot) requires
  r.transport.state = .kexInit ∧ r.cipher.active = false ∧
  r.vcLen ≤ 64 ∧ r.vsLen ≤ 64 ∧ r.icLen ≤ 300 ∧ r.isLen ≤ 300 ensures
  r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧
  r'.phase = r.phase ∧ r'.cipher.active = false ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧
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
  let mut hostSk : Arr (Secret UInt8) 32 := .replicate _ 0
  fillHostKey32 (&mut hostSk)
  let mut trBuf : Arr (Secret UInt8) 3360 := r.trPub
  let mut encSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut decSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let rlen := try? serverKexRespond (&r.vcBuf[0...<r.vcLen]) (&r.vsBuf[0...<r.vsLen])
    (&r.icBuf[0...<r.icLen]) (&r.isBuf[0...<r.isLen]) (&hostSk) (&r.hostPk)
    (&r.io.pkt[0...<klen]) (&rand64) (&mut r.ekBuf) (&mut r.ctBuf) (&mut r.qcBuf) (&mut r.qsBuf)
    (&mut trBuf) (&mut r.kexOutBuf) (&mut encSec) (&mut decSec) (&mut r.sessionId)
  if rlen < 1 then return err ()
  if rlen > sessionPayloadMax then return err ()
  try? serverSendPkt (&r.kexOutBuf[0...<rlen]) (&mut r.io) (&mut r.cipher)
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
  r'.phase = r.phase ∧ r'.auth = r.auth ∧ r'.chan = r.chan ∧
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
  try? serverSendPkt (&r.bufB[0...<2]) (&mut r.io) (&mut r.cipher)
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
  try? serverSendPkt (&r.bufB[0...<2]) (&mut r.io) (&mut r.cipher)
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
public mp def serverSendAuthFailure (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) (bufB : &mut Arr UInt8 sessionBannerMax) ensures
  cs'.active = cs.active : Result Unit Unit := do
  let flen := encodeAuthFailureBuf (&mut bufB)
  if flen < 1 then
    return ok ()
  if flen > sessionBannerMax then
    return ok ()
  try? serverSendPkt (&bufB[0...<flen]) (&mut io) (&mut cs) (&encBytes) (&decBytes)
  return ok ()

/- Send `SSH_MSG_USERAUTH_SUCCESS` and advance `tr`. -/
public mp def serverSendAuthSuccess (io : &mut IoStream) (tr : &mut TransportSession)
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  (bufB : &mut Arr UInt8 sessionBannerMax) requires tr.state = .userAuth ensures
  cs'.active = cs.active ∧ (result = ok () → tr'.state = .connected) : Result Unit Unit := do
  bufB[0] := msgUserauthSuccess
  try? serverSendPkt (&bufB[0...<1]) (&mut io) (&mut cs) (&encBytes) (&decBytes)
  let _ := try? stepSession (&mut tr) false msgUserauthSuccess
  match tr.state with
  | .connected => return ok ()
  | _ => return err ()

/- Stage 3: verify Ed25519 public-key `SSH_MSG_USERAUTH_REQUEST` (with session-bound signature)
against `expectedUserPk` and send `SSH_MSG_USERAUTH_SUCCESS` or `SSH_MSG_USERAUTH_FAILURE`. -/
public mp def serverStageAuth (io : &mut IoStream) (tr : &mut TransportSession)
  (auth : &mut UserAuthState) (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  (sessionId expectedUserPk : &Arr UInt8 32)
  (signDataBuf : &mut Arr UInt8 512) (bufB : &mut Arr UInt8 sessionBannerMax) requires
  tr.state = .userAuth ∧ Spec.UserAuthWf auth ∧ 0 < auth.maxAttempts ensures
  Spec.UserAuthWf auth' ∧ auth'.maxAttempts = auth.maxAttempts ∧ cs'.active = cs.active ∧
    (result = ok () → auth'.phase = .succeeded ∧ tr'.state = .connected) : Result Unit Unit := do
  let n := try? serverRecvPkt (&mut io) (&mut cs) (&encBytes) (&decBytes)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  let authed := verifyPubkeyAuthCrypto (&sessionId) (&io.pkt[0...<n]) (&expectedUserPk)
    (&mut signDataBuf) (&mut auth)
  if !authed then
    try? serverSendAuthFailure (&mut io) (&mut cs) (&encBytes) (&decBytes) (&mut bufB)
    return err ()
  return serverSendAuthSuccess (&mut io) (&mut tr) (&mut cs) (&encBytes) (&decBytes) (&mut bufB)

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
public mp def serverOpenChannel (io : &mut IoStream) (ch : &mut Sftp.Channel)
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
  return serverSendPkt (&conf[0...<sessionChannelOpenConfLen]) (&mut io)
    (&mut cs) (&encBytes) (&decBytes)

/- Encode `SSH_MSG_CHANNEL_SUCCESS` into `succ`. -/
public mp def encodeChannelSuccessBuf (succ : &mut Arr UInt8 sessionChannelCtrlLen) ensures
  True : Unit := do
  let mut sw := succ.writer
  Codec.writeU8 (&mut sw) sshMsgChannelSuccess
  Codec.writeBE4 (&mut sw) 0

/- Transition `ch` to SFTP-ready and send `SSH_MSG_CHANNEL_SUCCESS`. -/
public mp def serverSendChannelSuccess (io : &mut IoStream) (ch : &mut Sftp.Channel)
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
  return serverSendPkt (&succ[0...<sessionChannelCtrlLen]) (&mut io)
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
public mp def serverAcceptSftp (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  (bufA bufB : &mut Arr UInt8 sessionBannerMax) requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  let n := try? serverRecvPkt (&mut io) (&mut cs) (&encBytes) (&decBytes)
  if n < 1 then return err ()
  if n > sessionPayloadMax then return err ()
  try? parseSftpSubsysReq (&io.pkt[0...<n]) (&mut bufA) (&mut bufB)
  return serverSendChannelSuccess (&mut io) (&mut ch) (&mut cs) (&encBytes) (&decBytes)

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
public mp def serverSendSftpPkt (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32)
  (bufA bufB : &mut Arr UInt8 sessionBannerMax) (sLen : usize) requires
  sLen ≤ sessionSftpDataMax ensures cs'.active = cs.active : Result Unit Unit := do
  let dl := buildChannelDataPayload (&bufA[0...<sLen]) (&mut bufB)
  if dl == 0 || dl > sessionBannerMax then
    return err ()
  return serverSendPkt (&bufB[0...<dl]) (&mut io) (&mut cs) (&encBytes) (&decBytes)

/- Encode SFTP v3 `VERSION` reply into `bufA`. -/
public mp def encodeSftpVersionBuf (bufA : &mut Arr UInt8 sessionBannerMax) ensures True :
  Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  return putSftpHdr (&mut sw) fxpVersion sftpVersion.toUInt32 0

/- Stage 5a: process SFTP v3 `INIT` and reply with `VERSION`. -/
public mp def serverSftpInit (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) ensures cs'.active = cs.active :
  Result Unit Unit := do
  let h := try? serverRecvSftpHdr (&mut io) (&mut cs) (&encBytes) (&decBytes) (&mut bufC) sftpHdrLen
  if h.pktType != fxpInit then
    return err ()
  try? encodeSftpVersionBuf (&mut bufA)
  return serverSendSftpPkt (&mut io) (&mut cs) (&encBytes) (&decBytes) (&mut bufA) (&mut bufB)
    sftpHdrLen

/- Encode SFTP v3 `HANDLE` reply into `bufA`. -/
public mp def encodeSftpHandleBuf (reqId slot : UInt32) (bufA : &mut Arr UInt8 sessionBannerMax)
  ensures True : Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  try? putSftpHdr (&mut sw) fxpHandle reqId 8
  Codec.stickyBE4 (&mut sw) 4
  Codec.stickyBE4 (&mut sw) slot.toUInt64
  return ok ()

/- Stage 5b: process SFTP v3 `OPEN`, allocate handle, and reply with `HANDLE`. -/
public mp def serverSftpOpen (io : &mut IoStream) (cs : &mut CipherState)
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
  return serverSendSftpPkt (&mut io) (&mut cs) (&encBytes) (&decBytes) (&mut bufA) (&mut bufB)
    sftpHandleFrameLen

/- Receive `SSH_MSG_CHANNEL_CLOSE` and send `SSH_MSG_CHANNEL_CLOSE` reply. -/
public mp def serverCloseChannel (io : &mut IoStream) (ch : &mut Sftp.Channel)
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
  return serverSendPkt (&cl[0...<sessionChannelCtrlLen]) (&mut io)
    (&mut cs) (&encBytes) (&decBytes)

/- Encode SFTP v3 `STATUS` OK reply into `bufA`. -/
public mp def encodeSftpStatusBuf (reqId : UInt32) (bufA : &mut Arr UInt8 sessionBannerMax)
  ensures True : Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  try? putSftpHdr (&mut sw) fxpStatus reqId 4
  Codec.stickyBE4 (&mut sw) sftpStatusCodeOk
  return ok ()

/- Stage 5c: process SFTP v3 `CLOSE`, release handle, reply `STATUS`, and close channel. -/
public mp def serverSftpClose (io : &mut IoStream) (cs : &mut CipherState)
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
  try? serverSendSftpPkt (&mut io) (&mut cs) (&encBytes) (&decBytes) (&mut bufA) (&mut bufB)
    sftpStatusLen
  return serverCloseChannel (&mut io) (&mut ch) (&mut cs) (&encBytes) (&decBytes)

/- Fill a 32-byte `Secret UInt8` key buffer with `val`. -/
public mp def fillSecretKey32 (val : UInt8) (out : &mut Arr (Secret UInt8) 32) : Unit := do
  for i in 0...<32 do
    out[i] := val

/- Initialise `ServerRoot` with `HandleTable.reset`, `Input.start`, cipher state, and Ed25519 keys. -/
set_option mp.autoProve false in
public mp def serverInit (r : &mut ServerRoot) ensures
  r'.closed = false ∧ r'.failed = false ∧ ServerRoot.Inv r' : Unit := do
  r.closed := false
  r.failed := false
  r.phase := .init
  r.transport := ⟨.init, 0, 0⟩
  r.auth := ⟨.ready, 0, sessionAuthMaxAttempts, false⟩
  r.chan := Sftp.Channel.mk 0 0 0 sessionChannelInitWin 0 sessionChannelMaxPkt false false
  r.handleSlot := 0
  r.vcLen := 0
  r.vsLen := 0
  r.icLen := 0
  r.isLen := 0
  HandleTable.reset (&mut r.handles)
  Input.start (&mut r.io.inp) stdinFd
  CipherState.init (&mut r.cipher)
  zeroizeBytes32 (&mut r.encKeyBytes)
  zeroizeBytes32 (&mut r.decKeyBytes)
  let mut hostSkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  fillSecretKey32 0x31 (&mut hostSkSec)
  let mut hostPkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  Ed25519.edDerivePk (&mut hostPkSec) (&hostSkSec)
  releaseArr32 (&hostPkSec) (&mut r.hostPk)
  let mut userSkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  fillSecretKey32 0x42 (&mut userSkSec)
  let mut userPkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  Ed25519.edDerivePk (&mut userPkSec) (&userSkSec)
  releaseArr32 (&userPkSec) (&mut r.expectedUserPk)

mp prove serverInit by
  mp_vcgen
  all_goals
    simp_all [serverInit.Pre, serverInit.Post, ServerRoot.Inv, HandleTable.reset.Pre,
      Input.start.Pre, CipherState.init.Pre, CipherState.init.Post, zeroizeBytes32.Pre,
      fillSecretKey32.Pre, Ed25519.edDerivePk.Pre, releaseArr32.Pre,
      Spec.UserAuthWf, Sftp.Channel.Wf, SessionPhase.rank, SessionPhase.Step.reset]
  all_goals try omega

/- Run one SFTP-phase step of the SSH/SFTP server reactor. -/
public mp def serverStepSftp (r : &mut ServerRoot) requires ServerRoot.Inv r ensures
  ServerRoot.Inv r' : Unit := do
  match r.phase with
  | .channelOpen =>
    match
      serverAcceptSftp (&mut r.io) (&mut r.chan) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.bufA) (&mut r.bufB) with
    | err _ =>
      zeroizeBytes32 (&mut r.encKeyBytes);
      zeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .sftpReady
  | .sftpReady =>
    match
      serverSftpInit (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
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
    match
      serverSftpOpen (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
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
  | .sftpHandleOpen =>
    match
      serverSftpClose (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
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

/- Run one step of the SSH/SFTP server reactor. -/
public mp def serverStep (r : &mut ServerRoot) requires ServerRoot.Inv r ensures
  ServerRoot.Inv r' : Unit := do
  if r.closed then
    let _ := sysExit (if r.failed then 1 else 0)
    return
  match r.phase with
  | .init =>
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
      serverStageAuth (&mut r.io) (&mut r.transport) (&mut r.auth) (&mut r.cipher)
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
      serverOpenChannel (&mut r.io) (&mut r.chan) (&mut r.cipher)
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
  Millipede.Lib.Sys, Millipede.Lib.Io,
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
