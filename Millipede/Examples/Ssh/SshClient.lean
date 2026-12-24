module

public import Millipede.Examples.Ssh.Session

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
open Millipede.Examples.Ssh.Base64 Millipede.Examples.Ssh.KexAuth
open Millipede.Examples.Ssh.Channel Millipede.Examples.Ssh.Keys Millipede.Examples.Ssh.Sftp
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
  deriving Data

mp guard ClientRoot

/-- Coupled invariant relating `ClientRoot.phase` to `transport.state` and `chan`. -/
public abbrev ClientRoot.Inv (r : ClientRoot) : Prop :=
  Sftp.Channel.Wf r.chan ∧
  (r.phase = .init → r.transport.state = .init) ∧
  (r.phase = .bannerExchanged → r.transport.state = .bannerSent) ∧
  (r.phase = .userAuth → r.transport.state = .userAuth) ∧
  (r.phase.rank ≥ SessionPhase.authenticated.rank ∧ r.phase ≠ .rejected →
    r.transport.state = .connected) ∧
  (r.phase.rank ≥ SessionPhase.sftpReady.rank ∧ r.phase ≠ .rejected →
    r.chan.phase.toNat ≥ 2)

/- Stage 1: exchange SSH-2.0 banners and step transport. -/
public mp def clientStageBanner (io : &mut IoStream) (tr : &mut TransportSession)
  (bufA bufB : &mut Arr UInt8 sessionBannerMax) requires tr.state = .init ensures
  (result = ok () → tr'.state = .bannerSent) : Result Unit Unit := do
  try? sessionReadBanner (&mut io) (&mut bufA)
  try? sessionSendBanner stdoutFd false (&mut bufB)
  let _ := try? stepSession (&mut tr) true 0
  match tr.state with
  | .bannerSent => return ok ()
  | _ => return err ()

/- Send a 2-byte transport control packet and advance `transport`. -/
public mp def clientSendCtrl (io : &mut IoStream) (tr : &mut TransportSession)
  (bufB : &mut Arr UInt8 sessionBannerMax) (msgType subType : UInt8) ensures True :
  Result Unit Unit := do
  bufB[0] := msgType
  bufB[1] := subType
  try? sendStreamPacket stdoutFd (&bufB[0...<2]) (&mut io)
  let _ := try? stepSession (&mut tr) false msgType
  return ok ()

/- Receive server `KEXINIT`, send client `KEXINIT`, and negotiate algorithms. -/
public mp def clientExchangeKexInit (io : &mut IoStream) (tr : &mut TransportSession)
  (bufA : &mut Arr UInt8 sessionBannerMax) requires tr.state = .bannerSent ensures
  (result = ok () → tr'.state = .kexInit) : Result Unit Unit := do
  let sLen := try? recvStreamPacket (&mut io)
  if sLen < sessionKexInitMin || sLen > sessionPayloadMax then
    return err ()
  let cLen := buildKexInitPayload (&mut bufA)
  if cLen < sessionKexInitMin || cLen > sessionBannerMax then
    return err ()
  try? sendStreamPacket stdoutFd (&bufA[0...<cLen]) (&mut io)
  try? sessionNegotiateKex (&bufA[0...<cLen]) (&io.pkt[0...<sLen])
  let _ := try? stepSession (&mut tr) false KexAuth.msgKexInit
  match tr.state with
  | .kexInit => return ok ()
  | _ => return err ()

/- Stage 2: exchange `KEXINIT` and send KEX, `NEWKEYS`, and `SSH_MSG_SERVICE_REQUEST`. -/
public mp def clientStageKex (io : &mut IoStream) (tr : &mut TransportSession)
  (bufA bufB : &mut Arr UInt8 sessionBannerMax) requires tr.state = .bannerSent ensures
  (result = ok () → tr'.state = .userAuth) : Result Unit Unit := do
  try? clientExchangeKexInit (&mut io) (&mut tr) (&mut bufA)
  try? clientSendCtrl (&mut io) (&mut tr) (&mut bufB) msgKexDhInit 0
  try? clientSendCtrl (&mut io) (&mut tr) (&mut bufB) msgNewKeys 0
  try? clientSendCtrl (&mut io) (&mut tr) (&mut bufB) msgServiceRequest 0
  match tr.state with
  | .userAuth => return ok ()
  | _ => return err ()

/- Stage 3: send Ed25519 `SSH_MSG_USERAUTH_REQUEST` and await `SSH_MSG_USERAUTH_SUCCESS`. -/
public mp def clientStageAuth (io : &mut IoStream) (tr : &mut TransportSession)
  (bufA : &mut Arr UInt8 sessionBannerMax) requires tr.state = .userAuth ensures
  (result = ok () → tr'.state = .connected) : Result Unit Unit := do
  let mut pk : Arr UInt8 ed25519PubKeyLen := .replicate _ 0
  for i in 0...<ed25519PubKeyLen do
    pk[i] := authKeyByte
  let rlen := buildPubkeyAuthPayload (&pk[0...<ed25519PubKeyLen]) (&mut bufA)
  if rlen == 0 || rlen > sessionBannerMax then
    return err ()
  try? sendStreamPacket stdoutFd (&bufA[0...<rlen]) (&mut io)
  let n := try? recvStreamPacket (&mut io)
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
public mp def clientRecvOpenConfirm (io : &mut IoStream) (ch : &mut Sftp.Channel) requires
  Sftp.Channel.Wf ch ensures Sftp.Channel.Wf ch' ∧ (result = ok () → ch'.phase.toNat = 1) :
  Result Unit Unit := do
  let n := try? recvStreamPacket (&mut io)
  if n < 1 || n > sessionPayloadMax || io.pkt[0] != sshMsgChannelOpenConfirm then
    return err ()
  let mut okFlag := false
  Sftp.Channel.confirmOpen (&mut ch) 0 sessionChannelInitWin sessionChannelMaxPkt (&mut okFlag)
  if !okFlag then
    return err ()
  return ok ()

/- Stage 4a: send `SSH_MSG_CHANNEL_OPEN` and await `SSH_MSG_CHANNEL_OPEN_CONFIRMATION`. -/
public mp def clientOpenChannel (io : &mut IoStream) (ch : &mut Sftp.Channel) requires
  Sftp.Channel.Wf ch ensures Sftp.Channel.Wf ch' ∧ (result = ok () → ch'.phase.toNat = 1) :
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
  try? sendStreamPacket stdoutFd (&openBuf[0...<olen]) (&mut io)
  return clientRecvOpenConfirm (&mut io) (&mut ch)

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
public mp def clientRecvChannelSuccess (io : &mut IoStream) (ch : &mut Sftp.Channel) requires
  Sftp.Channel.Wf ch ensures Sftp.Channel.Wf ch' ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  let n := try? recvStreamPacket (&mut io)
  if n < 1 || n > sessionPayloadMax || io.pkt[0] != sshMsgChannelSuccess then
    return err ()
  let mut okFlag := false
  Sftp.Channel.acceptSftp (&mut ch) (&mut okFlag)
  if !okFlag then
    return err ()
  return ok ()

public mp def clientRequestSftp (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (reqBuf : &mut Arr UInt8 sessionChannelReqMax) requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ (result = ok () → ch'.phase.toNat = 2) : Result Unit Unit := do
  let reqLen := encodeSftpSubsysReq (&mut reqBuf)
  if reqLen == 0 || reqLen > sessionChannelReqMax then
    return err ()
  try? sendStreamPacket stdoutFd (&reqBuf[0...<reqLen]) (&mut io)
  return clientRecvChannelSuccess (&mut io) (&mut ch)

/- Stage 4: open channel and request `"sftp"` subsystem. -/
public mp def clientStageChannel (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (reqBuf : &mut Arr UInt8 sessionChannelReqMax) requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ (result = ok () → ch'.phase.toNat = 2) : Result Unit Unit := do
  try? clientOpenChannel (&mut io) (&mut ch)
  return clientRequestSftp (&mut io) (&mut ch) (&mut reqBuf)

/- Send an SFTP packet of length `sLen` from `bufA` wrapped in `SSH_MSG_CHANNEL_DATA`. -/
public mp def clientSftpSend (io : &mut IoStream) (bufA bufB : &mut Arr UInt8 sessionBannerMax)
  (sLen : usize) requires sLen ≤ sessionSftpDataMax ensures True : Result Unit Unit := do
  let dl := buildChannelDataPayload (&bufA[0...<sLen]) (&mut bufB)
  if dl == 0 || dl > sessionBannerMax then
    return err ()
  return sendStreamPacket stdoutFd (&bufB[0...<dl]) (&mut io)

/- Receive an SFTP reply inside `SSH_MSG_CHANNEL_DATA` into `bufC` and return its `pktType`. -/
public mp def clientSftpRecv (io : &mut IoStream) (bufC : &mut Arr UInt8 sessionBannerMax)
  (minReplyLen : usize) requires sftpHdrLen ≤ minReplyLen ∧ minReplyLen ≤ sessionBannerMax ensures
  (∀ pt, result = ok pt → True) : Result Unit UInt8 := do
  let n := try? recvStreamPacket (&mut io)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  let sl := try? parseChannelDataPayload (&io.pkt[0...<n]) (&mut bufC)
  if sl < minReplyLen || sl > sessionBannerMax then
    return err ()
  let hrSlice := &bufC[0...<sl]
  let mut hr := hrSlice.reader
  let hdr := try? parseSftpHdr (&mut hr)
  return ok hdr.pktType

/- Send an SFTP packet of length `sLen` from `bufA` wrapped in `SSH_MSG_CHANNEL_DATA` and
receive the SFTP reply header into `bufC`. -/
public mp def clientSftpRpc (io : &mut IoStream) (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax)
  (sLen : usize) (minReplyLen : usize) requires
  sLen ≤ sessionSftpDataMax ∧ sftpHdrLen ≤ minReplyLen ∧ minReplyLen ≤ sessionBannerMax ensures
  (∀ pt, result = ok pt → True) : Result Unit UInt8 := do
  try? clientSftpSend (&mut io) (&mut bufA) (&mut bufB) sLen
  return clientSftpRecv (&mut io) (&mut bufC) minReplyLen

/- Stage 5a: SFTP `INIT` -> `VERSION`. -/
public mp def clientSftpInit (io : &mut IoStream)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) ensures True : Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  try? putSftpHdr (&mut sw) fxpInit sftpVersion.toUInt32 0
  let pt := try? clientSftpRpc (&mut io) (&mut bufA) (&mut bufB) (&mut bufC) sftpHdrLen sftpHdrLen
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
public mp def clientSftpOpen (io : &mut IoStream)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) (handleSlot : &mut UInt32) ensures True :
  Result Unit Unit := do
  try? encodeSftpOpen (&mut bufA)
  let pt :=
    try? clientSftpRpc (&mut io) (&mut bufA) (&mut bufB) (&mut bufC) sftpOpenPktLen
      sftpHandleFrameLen
  if pt != fxpHandle then
    return err ()
  handleSlot := 0
  return ok ()

/- Send `SSH_MSG_CHANNEL_CLOSE` and await the server's `SSH_MSG_CHANNEL_CLOSE`. -/
public mp def clientCloseChannel (io : &mut IoStream) (ch : &mut Sftp.Channel) requires
  Sftp.Channel.Wf ch ensures Sftp.Channel.Wf ch' ∧ (result = ok () → ch'.phase.toNat = 3) :
  Result Unit Unit := do
  Sftp.Channel.closeChan (&mut ch)
  let mut cl : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelClose (&mut cl)
  try? sendStreamPacket stdoutFd (&cl[0...<sessionChannelCtrlLen]) (&mut io)
  let n := try? recvStreamPacket (&mut io)
  if n < 1 || n > sessionPayloadMax || io.pkt[0] != sshMsgChannelClose then
    return err ()
  return ok ()

/- Stage 5c: SFTP `CLOSE` -> `STATUS`, then `SSH_MSG_CHANNEL_CLOSE`. -/
public mp def clientSftpClose (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) (slot : UInt32) requires
  Sftp.Channel.Wf ch ensures Sftp.Channel.Wf ch' ∧ (result = ok () → ch'.phase.toNat = 3) :
  Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  try? putSftpHdr (&mut sw) fxpClose 2 8
  Codec.stickyBE4 (&mut sw) 4
  Codec.stickyBE4 (&mut sw) slot.toUInt64
  let pt :=
    try? clientSftpRpc (&mut io) (&mut bufA) (&mut bufB) (&mut bufC) sftpHandleFrameLen
      sftpStatusLen
  if pt != fxpStatus then
    return err ()
  return clientCloseChannel (&mut io) (&mut ch)

/- Initialise `ClientRoot` with `Input.start`. -/
set_option mp.autoProve false in
public mp def clientInit (r : &mut ClientRoot) ensures
  r'.closed = false ∧ r'.failed = false ∧ ClientRoot.Inv r' : Unit := do
  r.closed := false
  r.failed := false
  r.phase := .init
  r.transport := ⟨.init, 0, 0⟩
  r.chan := Sftp.Channel.mk 0 0 0 sessionChannelInitWin 0 sessionChannelMaxPkt false false
  r.handleSlot := 0
  Input.start (&mut r.io.inp) stdinFd

mp prove clientInit by
  mp_vcgen
  all_goals
    simp_all [clientInit.Pre, clientInit.Post, ClientRoot.Inv, Input.start.Pre, Sftp.Channel.Wf,
      SessionPhase.rank, SessionPhase.Step.reset]

/- Run one SFTP-phase step of the SSH/SFTP client reactor. -/
public mp def clientStepSftp (r : &mut ClientRoot) requires ClientRoot.Inv r ensures
  ClientRoot.Inv r' : Unit := do
  match r.phase with
  | .sftpReady =>
    match clientSftpInit (&mut r.io) (&mut r.bufA) (&mut r.bufB) (&mut r.bufC) with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .sftpOpen
  | .sftpOpen =>
    match
      clientSftpOpen (&mut r.io) (&mut r.bufA) (&mut r.bufB) (&mut r.bufC) (&mut r.handleSlot) with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .sftpHandleOpen
  | .sftpHandleOpen =>
    match
      clientSftpClose (&mut r.io) (&mut r.chan) (&mut r.bufA) (&mut r.bufB) (&mut r.bufC)
        r.handleSlot with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .closed;
      r.closed := true
  | _ =>
    r.closed := true

/- Run one step of the SSH/SFTP client reactor. -/
public mp def clientStep (r : &mut ClientRoot) requires ClientRoot.Inv r ensures
  ClientRoot.Inv r' : Unit := do
  if r.closed then
    let _ := sysExit (if r.failed then 1 else 0)
    return
  match r.phase with
  | .init =>
    match clientStageBanner (&mut r.io) (&mut r.transport) (&mut r.bufA) (&mut r.bufB) with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .bannerExchanged
  | .bannerExchanged =>
    match clientStageKex (&mut r.io) (&mut r.transport) (&mut r.bufA) (&mut r.bufB) with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .userAuth
  | .userAuth =>
    match clientStageAuth (&mut r.io) (&mut r.transport) (&mut r.bufA) with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .authenticated
  | .authenticated =>
    match clientStageChannel (&mut r.io) (&mut r.chan) (&mut r.reqBuf) with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .sftpReady
  | _ =>
    clientStepSftp (&mut r)

mp program sshClient units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Examples.Ssh.Base64,
  Millipede.Examples.Ssh.Transport, Millipede.Examples.Ssh.KexAuth, Millipede.Examples.Ssh.Channel,
  Millipede.Examples.Ssh.Keys, Millipede.Examples.Ssh.Sftp, Millipede.Examples.Ssh.Session](root :
  ClientRoot) init clientInit step clientStep invariant ClientRoot.Inv

end Millipede.Examples.Ssh.Client

mp unit
