module

public import Millipede.Examples.Ssh.Session
public import Millipede.Examples.Ssh.Crypto
public import Millipede.Examples.Ssh.UserAuthCrypto

/-!
# End-to-end SSH-2.0 / SFTP v3 client reactor

`sshClient` drives the five-stage SSH-2.0 and SFTP v3 session over standard input and output:
version banner exchange, `KEXINIT` algorithm negotiation, Ed25519 public-key user authentication,
session channel open and `"sftp"` subsystem request, and SFTP v3 `INIT` / `OPEN` / `CLOSE`.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux"

namespace Millipede.Examples.Ssh.Client

open Millipede Millipede.Lib Millipede.Lib.Io Millipede.Lib.Sys Millipede.Lib.Ssh
open Millipede.Lib.Crypto
open Millipede.Examples.Ssh.Base64 Millipede.Examples.Ssh.KexAuth
open Millipede.Examples.Ssh.Channel Millipede.Examples.Ssh.Keys Millipede.Examples.Ssh.Sftp
open Millipede.Examples.Ssh.Crypto
open Millipede.Examples.Ssh.Session

/-- Mutable state of the SSH/SFTP client reactor. This is data. -/
public structure ClientRoot where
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
  /-- buffered standard input and packet framing buffers -/
  io : IoStream
  /-- 256-byte scratch buffer A -/
  bufA : Arr UInt8 256
  /-- 256-byte scratch buffer B -/
  bufB : Arr UInt8 256
  /-- 256-byte scratch buffer C -/
  bufC : Arr UInt8 sessionBannerMax
  /-- 512-byte channel request buffer -/
  reqBuf : Arr UInt8 sessionChannelReqMax
  /-- AEAD cipher state (active after `NEWKEYS`) -/
  cipher : CipherState
  /-- 32-byte AEAD encryption key bytes (zeroized on close/error) -/
  encKeyBytes : Arr UInt8 32
  /-- 32-byte AEAD decryption key bytes (zeroized on close/error) -/
  decKeyBytes : Arr UInt8 32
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
  /-- user-auth signature input scratch (public) -/
  signDataBuf : Arr UInt8 512
  /-- user-auth request output buffer -/
  authOutBuf : Arr UInt8 512
  /-- CSPRNG scratch buffer -/
  randBuf : Arr UInt8 96
  deriving Data

mp guard ClientRoot

/-- Coupled invariant relating `ClientRoot.phase` to `transport.state`, `chan`,
transcript lengths, and AEAD cipher activation. -/
public abbrev ClientRoot.Inv (r : ClientRoot) : Prop :=
  Sftp.Channel.Wf r.chan ∧
  r.vcLen ≤ 64 ∧
  r.vsLen ≤ 64 ∧
  r.icLen ≤ 300 ∧
  r.isLen ≤ 300 ∧
  (r.phase = .init → r.transport.state = .init ∧ r.cipher.active = false) ∧
  (r.phase = .bannerExchanged → r.transport.state = .bannerSent ∧ r.cipher.active = false) ∧
  (r.phase = .userAuth → r.transport.state = .userAuth ∧ r.cipher.active = true) ∧
  (r.phase.rank ≥ SessionPhase.authenticated.rank ∧ r.phase ≠ .rejected ∧ r.phase ≠ .closed →
    r.transport.state = .connected ∧ r.cipher.active = true) ∧
  (r.phase.rank ≥ SessionPhase.sftpReady.rank ∧ r.phase ≠ .rejected ∧ r.phase ≠ .closed →
    r.chan.phase.toNat ≥ 2)

/- Zeroize a 32-byte key buffer on close or error. -/
public mp def clientZeroizeBytes32 (buf : &mut Arr UInt8 32) : Unit := do
  for i in 0...<32 do
    buf[i] := 0

/- Send a packet through `Session.sendStreamPacket` using widened `CipherKeys`. -/
public mp def clientSendPkt (payload : &[UInt8]) (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) requires
  1 ≤ payload.len ∧ payload.len ≤ sessionPayloadMax ensures
  cs'.active = cs.active : Result Unit Unit := do
  let ck := CipherKeys.fromBytes (&encBytes) (&decBytes)
  let mut ptSec : Arr (Secret UInt8) sessionWireMax := io.wire
  return sendStreamPacket stdoutFd payload (&mut io) (&mut cs) (&ck) (&mut ptSec)

/- Receive a packet through `Session.recvStreamPacket` using widened `CipherKeys`. -/
public mp def clientRecvPkt (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) ensures
  cs'.active = cs.active ∧ (∀ n, result = ok n → n ≤ sessionPayloadMax) :
  Result Unit usize := do
  let ck := CipherKeys.fromBytes (&encBytes) (&decBytes)
  let mut ptSec : Arr (Secret UInt8) sessionWireMax := io.wire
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
  requires r.transport.state = .init ∧ r.vcLen ≤ 64 ∧ r.vsLen ≤ 64 ∧
    r.icLen ≤ 300 ∧ r.isLen ≤ 300 ensures
  r'.vcLen ≤ 64 ∧ r'.vsLen ≤ 64 ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧
  r'.phase = r.phase ∧ r'.chan = r.chan ∧ r'.cipher.active = r.cipher.active ∧
  (result = ok () → r'.transport.state = .bannerSent) : Result Unit Unit := do
  try? sessionReadBanner (&mut r.io) (&mut r.bufA)
  r.vsLen := clientExtractBannerId (&r.bufA) (&mut r.vsBuf)
  try? sessionSendBanner stdoutFd false (&mut r.bufB)
  r.vcLen := clientExtractBannerId (&r.bufB) (&mut r.vcBuf)
  let _ := try? stepSession (&mut r.transport) true 0
  match r.transport.state with
  | .bannerSent => return ok ()
  | _ => return err ()

/- Receive server `KEXINIT`, send client `KEXINIT` with random cookie, record `I_S`/`I_C`,
and negotiate algorithms. -/
public mp def clientExchangeKexInit (r : &mut ClientRoot) requires
  r.transport.state = .bannerSent ∧ r.cipher.active = false ∧
  r.vcLen ≤ 64 ∧ r.vsLen ≤ 64 ∧ r.icLen ≤ 300 ∧ r.isLen ≤ 300 ensures
  r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen ≤ 300 ∧ r'.isLen ≤ 300 ∧
  r'.phase = r.phase ∧ r'.cipher.active = r.cipher.active ∧ r'.chan = r.chan ∧
  r'.encKeyBytes = r.encKeyBytes ∧ r'.decKeyBytes = r.decKeyBytes ∧
  r'.expectedHostPk = r.expectedHostPk ∧
  (result = ok () → r'.transport.state = .kexInit) : Result Unit Unit := do
  let sLen := try? clientRecvPkt (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
  if sLen < sessionKexInitMin then return err ()
  if sLen > 300 then return err ()
  r.isLen := clientCopyU8Arr300 (&r.io.pkt[0...<sLen]) (&mut r.isBuf)
  let mut c0 : UInt64 := 0
  let mut c1 : UInt64 := 0
  let mut c2 : UInt64 := 0
  let mut c3 : UInt64 := 0
  try? clientGetRandomCookie (&mut r.randBuf) (&mut c0) (&mut c1) (&mut c2) (&mut c3)
  let cLen := buildKexInitPayload c0 c1 c2 c3 (&mut r.bufA)
  if cLen < sessionKexInitMin then return err ()
  if cLen > sessionBannerMax then return err ()
  r.icLen := clientCopyU8Arr300 (&r.bufA[0...<cLen]) (&mut r.icBuf)
  try? clientSendPkt (&r.bufA[0...<cLen]) (&mut r.io) (&mut r.cipher)
    (&r.encKeyBytes) (&r.decKeyBytes)
  try? sessionNegotiateKex (&r.bufA[0...<cLen]) (&r.io.pkt[0...<sLen])
  let _ := try? stepSession (&mut r.transport) false KexAuth.msgKexInit
  match r.transport.state with
  | .kexInit => return ok ()
  | _ => return err ()

/- Run `mlkem768x25519-sha256` KEX exchange, verify host signature, and derive AEAD key bytes. -/
public mp def clientKexExchange (r : &mut ClientRoot) requires
  r.transport.state = .kexInit ∧ r.cipher.active = false ∧
  r.vcLen ≤ 64 ∧ r.vsLen ≤ 64 ∧ r.icLen ≤ 300 ∧ r.isLen ≤ 300 ensures
  r'.vcLen = r.vcLen ∧ r'.vsLen = r.vsLen ∧ r'.icLen = r.icLen ∧ r'.isLen = r.isLen ∧
  r'.phase = r.phase ∧ r'.cipher.active = false ∧ r'.chan = r.chan ∧
  (result = ok () → r'.transport.state = .kexExchange) : Result Unit Unit := do
  if !clientReadRandomBytes (&mut r.randBuf) 96 then
    return err ()
  let mut dkBuf : Arr (Secret UInt8) 2400 := r.dkPub
  let mut xSkBuf : Arr (Secret UInt8) 32 := .replicate _ 0
  let initLen := try? clientKexInit (&r.randBuf) (&mut r.ekBuf) (&mut dkBuf)
    (&mut xSkBuf) (&mut r.qcBuf) (&mut r.kexOutBuf)
  if initLen < 1 then return err ()
  if initLen > sessionPayloadMax then return err ()
  try? clientSendPkt (&r.kexOutBuf[0...<initLen]) (&mut r.io) (&mut r.cipher)
    (&r.encKeyBytes) (&r.decKeyBytes)
  let _ := try? stepSession (&mut r.transport) false msgKexDhInit
  let rlen := try? clientRecvPkt (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
  if rlen < 1 then return err ()
  if rlen > sessionPayloadMax then return err ()
  if r.io.pkt[0] != 31 then return err ()
  let mut trBuf : Arr (Secret UInt8) 3360 := r.trPub
  let mut encSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut decSec : Arr (Secret UInt8) 32 := .replicate _ 0
  try? clientKexFinish (&r.vcBuf[0...<r.vcLen]) (&r.vsBuf[0...<r.vsLen])
    (&r.icBuf[0...<r.icLen]) (&r.isBuf[0...<r.isLen]) (&r.expectedHostPk) (&dkBuf)
    (&xSkBuf) (&r.qcBuf) (&r.io.pkt[0...<rlen]) (&mut r.ctBuf) (&mut r.qsBuf) (&mut trBuf)
    (&mut encSec) (&mut decSec) (&mut r.sessionId)
  releaseArr32 (&encSec) (&mut r.encKeyBytes)
  releaseArr32 (&decSec) (&mut r.decKeyBytes)
  match r.transport.state with
  | .kexExchange => return ok ()
  | _ => return err ()

/- Stage 2: exchange `KEXINIT`, run `mlkem768x25519-sha256` KEX, verify host signature,
install AEAD keys on `NEWKEYS`, and exchange `SSH_MSG_SERVICE_REQUEST` / `SSH_MSG_SERVICE_ACCEPT`
under AEAD. -/
public mp def clientStageKex (r : &mut ClientRoot) requires
  r.transport.state = .bannerSent ∧ r.cipher.active = false ∧
  r.vcLen ≤ 64 ∧ r.vsLen ≤ 64 ∧ r.icLen ≤ 300 ∧ r.isLen ≤ 300 ensures
  r'.vcLen ≤ 64 ∧ r'.vsLen ≤ 64 ∧ r'.icLen ≤ 300 ∧ r'.isLen ≤ 300 ∧
  r'.phase = r.phase ∧ r'.chan = r.chan ∧
  (result = ok () → r'.transport.state = .userAuth ∧ r'.cipher.active = true) :
  Result Unit Unit := do
  try? clientExchangeKexInit (&mut r)
  try? clientKexExchange (&mut r)
  r.bufB[0] := msgNewKeys
  r.bufB[1] := 0
  try? clientSendPkt (&r.bufB[0...<2]) (&mut r.io) (&mut r.cipher)
    (&r.encKeyBytes) (&r.decKeyBytes)
  let nlen := try? clientRecvPkt (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
  if nlen < 1 then return err ()
  if nlen > sessionPayloadMax then return err ()
  if r.io.pkt[0] != msgNewKeys then return err ()
  let _ := try? stepSession (&mut r.transport) false msgNewKeys
  try? CipherState.install (&mut r.cipher)
  r.bufB[0] := msgServiceRequest
  r.bufB[1] := 0
  try? clientSendPkt (&r.bufB[0...<2]) (&mut r.io) (&mut r.cipher)
    (&r.encKeyBytes) (&r.decKeyBytes)
  let slen := try? clientRecvPkt (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
  if slen < 1 then return err ()
  if slen > sessionPayloadMax then return err ()
  if r.io.pkt[0] != 6 then return err ()
  let _ := try? stepSession (&mut r.transport) false msgServiceRequest
  match r.transport.state with
  | .userAuth => return ok ()
  | _ => return err ()

/- Stage 3: send session-bound Ed25519 `SSH_MSG_USERAUTH_REQUEST` and await
`SSH_MSG_USERAUTH_SUCCESS`. -/
public mp def clientStageAuth (io : &mut IoStream) (tr : &mut TransportSession)
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  (sessionId userPk : &Arr UInt8 32)
  (signDataBuf : &mut Arr UInt8 512) (authOutBuf : &mut Arr UInt8 512)
  requires tr.state = .userAuth ensures
  cs'.active = cs.active ∧ (result = ok () → tr'.state = .connected) : Result Unit Unit := do
  let mut userSk : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 do
    userSk[i] := 0x42
  let mut sdSecBuf : Arr (Secret UInt8) 512 := signDataBuf
  let rlen := try? signPubkeyAuthPayload (&sessionId) (&userSk) (&userPk)
    (&mut signDataBuf) (&mut sdSecBuf) (&mut authOutBuf)
  if rlen == 0 || rlen > 512 then
    return err ()
  try? clientSendPkt (&authOutBuf[0...<rlen]) (&mut io) (&mut cs) (&encBytes) (&decBytes)
  let n := try? clientRecvPkt (&mut io) (&mut cs) (&encBytes) (&decBytes)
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
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 1) :
  Result Unit Unit := do
  let n := try? clientRecvPkt (&mut io) (&mut cs) (&encBytes) (&decBytes)
  if n < 1 || n > sessionPayloadMax || io.pkt[0] != sshMsgChannelOpenConfirm then
    return err ()
  let mut okFlag := false
  Sftp.Channel.confirmOpen (&mut ch) 0 sessionChannelInitWin sessionChannelMaxPkt (&mut okFlag)
  if !okFlag then
    return err ()
  return ok ()

/- Stage 4a: send `SSH_MSG_CHANNEL_OPEN` and await `SSH_MSG_CHANNEL_OPEN_CONFIRMATION`. -/
public mp def clientOpenChannel (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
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
  try? clientSendPkt (&openBuf[0...<olen]) (&mut io) (&mut cs) (&encBytes) (&decBytes)
  return clientRecvOpenConfirm (&mut io) (&mut ch) (&mut cs) (&encBytes) (&decBytes)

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
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  let n := try? clientRecvPkt (&mut io) (&mut cs) (&encBytes) (&decBytes)
  if n < 1 || n > sessionPayloadMax || io.pkt[0] != sshMsgChannelSuccess then
    return err ()
  let mut okFlag := false
  Sftp.Channel.acceptSftp (&mut ch) (&mut okFlag)
  if !okFlag then
    return err ()
  return ok ()

public mp def clientRequestSftp (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  (reqBuf : &mut Arr UInt8 sessionChannelReqMax) requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  let reqLen := encodeSftpSubsysReq (&mut reqBuf)
  if reqLen == 0 || reqLen > sessionChannelReqMax then
    return err ()
  try? clientSendPkt (&reqBuf[0...<reqLen]) (&mut io) (&mut cs) (&encBytes) (&decBytes)
  return clientRecvChannelSuccess (&mut io) (&mut ch) (&mut cs) (&encBytes) (&decBytes)

/- Stage 4: open channel and request `"sftp"` subsystem. -/
public mp def clientStageChannel (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  (reqBuf : &mut Arr UInt8 sessionChannelReqMax) requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  try? clientOpenChannel (&mut io) (&mut ch) (&mut cs) (&encBytes) (&decBytes)
  return clientRequestSftp (&mut io) (&mut ch) (&mut cs) (&encBytes) (&decBytes) (&mut reqBuf)

/- Send an SFTP packet of length `sLen` from `bufA` wrapped in `SSH_MSG_CHANNEL_DATA`. -/
public mp def clientSftpSend (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32) (bufA bufB : &mut Arr UInt8 sessionBannerMax)
  (sLen : usize) requires sLen ≤ sessionSftpDataMax ensures cs'.active = cs.active :
  Result Unit Unit := do
  let dl := buildChannelDataPayload (&bufA[0...<sLen]) (&mut bufB)
  if dl == 0 || dl > sessionBannerMax then
    return err ()
  return clientSendPkt (&bufB[0...<dl]) (&mut io) (&mut cs) (&encBytes) (&decBytes)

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
  (encBytes decBytes : &Arr UInt8 32) (bufC : &mut Arr UInt8 sessionBannerMax)
  (minReplyLen : usize) requires sftpHdrLen ≤ minReplyLen ∧ minReplyLen ≤ sessionBannerMax ensures
  cs'.active = cs.active ∧ (∀ pt, result = ok pt → True) : Result Unit UInt8 := do
  let n := try? clientRecvPkt (&mut io) (&mut cs) (&encBytes) (&decBytes)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  return clientParseSftpType (&io.pkt[0...<n]) (&mut bufC) minReplyLen

/- Send an SFTP packet of length `sLen` from `bufA` wrapped in `SSH_MSG_CHANNEL_DATA` and
receive the SFTP reply header into `bufC`. -/
public mp def clientSftpRpc (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax)
  (sLen : usize) (minReplyLen : usize) requires
  sLen ≤ sessionSftpDataMax ∧ sftpHdrLen ≤ minReplyLen ∧ minReplyLen ≤ sessionBannerMax ensures
  cs'.active = cs.active ∧ (∀ pt, result = ok pt → True) : Result Unit UInt8 := do
  try? clientSftpSend (&mut io) (&mut cs) (&encBytes) (&decBytes) (&mut bufA) (&mut bufB) sLen
  return clientSftpRecv (&mut io) (&mut cs) (&encBytes) (&decBytes) (&mut bufC) minReplyLen

/- Encode SFTP v3 `INIT` packet into `bufA`. -/
public mp def clientEncodeSftpInitBuf (bufA : &mut Arr UInt8 sessionBannerMax) ensures True :
  Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  return putSftpHdr (&mut sw) fxpInit sftpVersion.toUInt32 0

/- Stage 5a: SFTP `INIT` -> `VERSION`. -/
public mp def clientSftpInit (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) ensures cs'.active = cs.active :
  Result Unit Unit := do
  try? clientEncodeSftpInitBuf (&mut bufA)
  let pt := try? clientSftpRpc (&mut io) (&mut cs) (&encBytes) (&decBytes)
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

/- Stage 5b: SFTP `OPEN` -> `HANDLE`. -/
public mp def clientSftpOpen (io : &mut IoStream) (cs : &mut CipherState)
  (encBytes decBytes : &Arr UInt8 32)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) (handleSlot : &mut UInt32) ensures
  cs'.active = cs.active : Result Unit Unit := do
  try? encodeSftpOpen (&mut bufA)
  let pt :=
    try? clientSftpRpc (&mut io) (&mut cs) (&encBytes) (&decBytes)
      (&mut bufA) (&mut bufB) (&mut bufC) sftpOpenPktLen sftpHandleFrameLen
  if pt != fxpHandle then
    return err ()
  handleSlot := 0
  return ok ()

/- Send `SSH_MSG_CHANNEL_CLOSE` and await the server's `SSH_MSG_CHANNEL_CLOSE`. -/
public mp def clientCloseChannel (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 3) :
  Result Unit Unit := do
  Sftp.Channel.closeChan (&mut ch)
  let mut cl : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelClose (&mut cl)
  try? clientSendPkt (&cl[0...<sessionChannelCtrlLen]) (&mut io) (&mut cs) (&encBytes) (&decBytes)
  let n := try? clientRecvPkt (&mut io) (&mut cs) (&encBytes) (&decBytes)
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

/- Stage 5c: SFTP `CLOSE` -> `STATUS`, then `SSH_MSG_CHANNEL_CLOSE`. -/
public mp def clientSftpClose (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (cs : &mut CipherState) (encBytes decBytes : &Arr UInt8 32)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) (slot : UInt32) requires
  Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ cs'.active = cs.active ∧ (result = ok () → ch'.phase.toNat = 3) :
  Result Unit Unit := do
  try? clientEncodeSftpCloseBuf slot (&mut bufA)
  let pt :=
    try? clientSftpRpc (&mut io) (&mut cs) (&encBytes) (&decBytes)
      (&mut bufA) (&mut bufB) (&mut bufC) sftpHandleFrameLen sftpStatusLen
  if pt != fxpStatus then
    return err ()
  return clientCloseChannel (&mut io) (&mut ch) (&mut cs) (&encBytes) (&decBytes)

/- Fill a 32-byte `Secret UInt8` key buffer with `val`. -/
public mp def clientFillSecretKey32 (val : UInt8) (out : &mut Arr (Secret UInt8) 32) : Unit := do
  for i in 0...<32 do
    out[i] := val

/- Initialise `ClientRoot` with `Input.start`, cipher state, and Ed25519 keys. -/
set_option mp.autoProve false in
public mp def clientInit (r : &mut ClientRoot) ensures
  r'.closed = false ∧ r'.failed = false ∧ ClientRoot.Inv r' : Unit := do
  r.closed := false
  r.failed := false
  r.phase := .init
  r.transport := ⟨.init, 0, 0⟩
  r.chan := Sftp.Channel.mk 0 0 0 sessionChannelInitWin 0 sessionChannelMaxPkt false false
  r.handleSlot := 0
  r.vcLen := 0
  r.vsLen := 0
  r.icLen := 0
  r.isLen := 0
  Input.start (&mut r.io.inp) stdinFd
  CipherState.init (&mut r.cipher)
  clientZeroizeBytes32 (&mut r.encKeyBytes)
  clientZeroizeBytes32 (&mut r.decKeyBytes)
  let mut hostSkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  clientFillSecretKey32 0x31 (&mut hostSkSec)
  let mut hostPkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  Ed25519.edDerivePk (&mut hostPkSec) (&hostSkSec)
  releaseArr32 (&hostPkSec) (&mut r.expectedHostPk)
  let mut userSkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  clientFillSecretKey32 0x42 (&mut userSkSec)
  let mut userPkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  Ed25519.edDerivePk (&mut userPkSec) (&userSkSec)
  releaseArr32 (&userPkSec) (&mut r.userPk)

mp prove clientInit by
  mp_vcgen
  all_goals
    simp_all [clientInit.Pre, clientInit.Post, ClientRoot.Inv, Input.start.Pre,
      CipherState.init.Pre, CipherState.init.Post, clientZeroizeBytes32.Pre,
      clientFillSecretKey32.Pre, Ed25519.edDerivePk.Pre, releaseArr32.Pre,
      Sftp.Channel.Wf, SessionPhase.rank, SessionPhase.Step.reset]
  all_goals try omega

/- Run one SFTP-phase step of the SSH/SFTP client reactor. -/
public mp def clientStepSftp (r : &mut ClientRoot) requires ClientRoot.Inv r ensures
  ClientRoot.Inv r' : Unit := do
  match r.phase with
  | .sftpReady =>
    match
      clientSftpInit (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.bufA) (&mut r.bufB) (&mut r.bufC) with
    | err _ =>
      clientZeroizeBytes32 (&mut r.encKeyBytes);
      clientZeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .sftpOpen
  | .sftpOpen =>
    match
      clientSftpOpen (&mut r.io) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.bufA) (&mut r.bufB) (&mut r.bufC) (&mut r.handleSlot) with
    | err _ =>
      clientZeroizeBytes32 (&mut r.encKeyBytes);
      clientZeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .sftpHandleOpen
  | .sftpHandleOpen =>
    match
      clientSftpClose (&mut r.io) (&mut r.chan) (&mut r.cipher) (&r.encKeyBytes) (&r.decKeyBytes)
        (&mut r.bufA) (&mut r.bufB) (&mut r.bufC) r.handleSlot with
    | err _ =>
      clientZeroizeBytes32 (&mut r.encKeyBytes);
      clientZeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      clientZeroizeBytes32 (&mut r.encKeyBytes);
      clientZeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .closed;
      r.closed := true
  | .closed =>
    clientZeroizeBytes32 (&mut r.encKeyBytes);
    clientZeroizeBytes32 (&mut r.decKeyBytes);
    CipherState.zeroize (&mut r.cipher);
    r.closed := true
  | _ =>
    clientZeroizeBytes32 (&mut r.encKeyBytes);
    clientZeroizeBytes32 (&mut r.decKeyBytes);
    CipherState.zeroize (&mut r.cipher);
    r.phase := .rejected;
    r.closed := true

/- Run one step of the SSH/SFTP client reactor. -/
public mp def clientStep (r : &mut ClientRoot) requires ClientRoot.Inv r ensures
  ClientRoot.Inv r' : Unit := do
  if r.closed then
    let _ := sysExit (if r.failed then 1 else 0)
    return
  match r.phase with
  | .init =>
    match clientStageBanner (&mut r) with
    | err _ =>
      clientZeroizeBytes32 (&mut r.encKeyBytes);
      clientZeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .bannerExchanged
  | .bannerExchanged =>
    match clientStageKex (&mut r) with
    | err _ =>
      clientZeroizeBytes32 (&mut r.encKeyBytes);
      clientZeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .userAuth
  | .userAuth =>
    match
      clientStageAuth (&mut r.io) (&mut r.transport) (&mut r.cipher) (&r.encKeyBytes)
        (&r.decKeyBytes) (&r.sessionId) (&r.userPk)
        (&mut r.signDataBuf) (&mut r.authOutBuf) with
    | err _ =>
      clientZeroizeBytes32 (&mut r.encKeyBytes);
      clientZeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .authenticated
  | .authenticated =>
    match
      clientStageChannel (&mut r.io) (&mut r.chan) (&mut r.cipher) (&r.encKeyBytes)
        (&r.decKeyBytes) (&mut r.reqBuf) with
    | err _ =>
      clientZeroizeBytes32 (&mut r.encKeyBytes);
      clientZeroizeBytes32 (&mut r.decKeyBytes);
      CipherState.zeroize (&mut r.cipher);
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .sftpReady
  | _ =>
    clientStepSftp (&mut r)

mp program sshClient units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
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
  ClientRoot) init clientInit step clientStep invariant ClientRoot.Inv

end Millipede.Examples.Ssh.Client

mp unit
