module

public import Millipede.Examples.Ssh.Session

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
open Millipede.Examples.Ssh.Base64 Millipede.Examples.Ssh.KexAuth
open Millipede.Examples.Ssh.Channel Millipede.Examples.Ssh.Keys Millipede.Examples.Ssh.Sftp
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
  deriving Data

mp guard ServerRoot

/-- Coupled invariant relating `ServerRoot.phase` to `transport.state`, `auth.phase`, and `chan`.
-/
public abbrev ServerRoot.Inv (r : ServerRoot) : Prop :=
  Spec.UserAuthWf r.auth ∧
  0 < r.auth.maxAttempts ∧
  Sftp.Channel.Wf r.chan ∧
  (r.phase = .init → r.transport.state = .init) ∧
  (r.phase = .bannerExchanged → r.transport.state = .bannerSent) ∧
  (r.phase = .userAuth → r.transport.state = .userAuth) ∧
  (r.phase.rank ≥ SessionPhase.authenticated.rank ∧ r.phase ≠ .rejected →
    r.auth.phase = .succeeded ∧ r.transport.state = .connected) ∧
  (r.phase = .channelOpen → r.chan.phase.toNat = 1) ∧
  (r.phase.rank ≥ SessionPhase.sftpReady.rank ∧ r.phase ≠ .rejected →
    r.chan.phase.toNat ≥ 2)

/- Stage 1: exchange SSH-2.0 banners and step transport. -/
public mp def serverStageBanner (io : &mut IoStream) (tr : &mut TransportSession)
  (bufA bufB : &mut Arr UInt8 sessionBannerMax) requires tr.state = .init ensures
  (result = ok () → tr'.state = .bannerSent) : Result Unit Unit := do
  try? sessionSendBanner stdoutFd true (&mut bufB)
  try? sessionReadBanner (&mut io) (&mut bufA)
  let _ := try? stepSession (&mut tr) true 0
  match tr.state with
  | .bannerSent => return ok ()
  | _ => return err ()

/- Receive one transport control packet and advance `tr`. -/
public mp def serverRecvCtrl (io : &mut IoStream) (tr : &mut TransportSession) ensures True :
  Result Unit Unit := do
  let n := try? recvStreamPacket (&mut io)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  let _ := try? stepSession (&mut tr) false io.pkt[0]
  return ok ()

/- Send server `KEXINIT`, receive client `KEXINIT`, and negotiate algorithms. -/
public mp def serverExchangeKexInit (io : &mut IoStream) (tr : &mut TransportSession)
  (bufA : &mut Arr UInt8 sessionBannerMax) requires tr.state = .bannerSent ensures
  (result = ok () → tr'.state = .kexInit) : Result Unit Unit := do
  let sLen := buildKexInitPayload (&mut bufA)
  if sLen < sessionKexInitMin || sLen > sessionBannerMax then
    return err ()
  try? sendStreamPacket stdoutFd (&bufA[0...<sLen]) (&mut io)
  let cLen := try? recvStreamPacket (&mut io)
  if cLen < sessionKexInitMin || cLen > sessionPayloadMax then
    return err ()
  try? sessionNegotiateKex (&io.pkt[0...<cLen]) (&bufA[0...<sLen])
  let _ := try? stepSession (&mut tr) false KexAuth.msgKexInit
  match tr.state with
  | .kexInit => return ok ()
  | _ => return err ()

/- Stage 2: exchange `KEXINIT` and receive KEX, `NEWKEYS`, and `SSH_MSG_SERVICE_REQUEST`. -/
public mp def serverStageKex (io : &mut IoStream) (tr : &mut TransportSession)
  (bufA : &mut Arr UInt8 sessionBannerMax) requires tr.state = .bannerSent ensures
  (result = ok () → tr'.state = .userAuth) : Result Unit Unit := do
  try? serverExchangeKexInit (&mut io) (&mut tr) (&mut bufA)
  try? serverRecvCtrl (&mut io) (&mut tr)
  try? serverRecvCtrl (&mut io) (&mut tr)
  try? serverRecvCtrl (&mut io) (&mut tr)
  match tr.state with
  | .userAuth => return ok ()
  | _ => return err ()

/- Send `SSH_MSG_USERAUTH_FAILURE` on rejected authentication. -/
public mp def serverSendAuthFailure (io : &mut IoStream)
  (bufB : &mut Arr UInt8 sessionBannerMax) ensures True : Result Unit Unit := do
  let mut fw := bufB.writer
  encodeUserAuthFailure (&"publickey") false (&mut fw)
  let flen := fw.pos
  if 1 ≤ flen && flen ≤ sessionBannerMax then
    try? sendStreamPacket stdoutFd (&bufB[0...<flen]) (&mut io)
  return ok ()

/- Send `SSH_MSG_USERAUTH_SUCCESS` and advance `tr`. -/
public mp def serverSendAuthSuccess (io : &mut IoStream) (tr : &mut TransportSession)
  (bufB : &mut Arr UInt8 sessionBannerMax) requires tr.state = .userAuth ensures
  (result = ok () → tr'.state = .connected) : Result Unit Unit := do
  let mut sw := bufB.writer
  encodeUserAuthSuccess (&mut sw)
  try? sendStreamPacket stdoutFd (&bufB[0...<1]) (&mut io)
  let _ := try? stepSession (&mut tr) false msgUserauthSuccess
  match tr.state with
  | .connected => return ok ()
  | _ => return err ()

/- Stage 3: verify Ed25519 public-key `SSH_MSG_USERAUTH_REQUEST` against Base64-decoded
authorized key and send `SSH_MSG_USERAUTH_SUCCESS` or `SSH_MSG_USERAUTH_FAILURE`. -/
public mp def serverStageAuth (io : &mut IoStream) (tr : &mut TransportSession)
  (auth : &mut UserAuthState) (bufB : &mut Arr UInt8 sessionBannerMax) requires
  tr.state = .userAuth ∧ Spec.UserAuthWf auth ∧ 0 < auth.maxAttempts ensures
  Spec.UserAuthWf auth' ∧ auth'.maxAttempts = auth.maxAttempts ∧
    (result = ok () → auth'.phase = .succeeded ∧ tr'.state = .connected) : Result Unit Unit := do
  let mut expectedPk : Arr UInt8 36 := .replicate _ 0
  try? decodeAuthorizedKey (&"QkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkI=") (&mut expectedPk)
  let n := try? recvStreamPacket (&mut io)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  let authed := verifyPubkeyAuth (&io.pkt[0...<n]) (&expectedPk[0...<ed25519PubKeyLen]) (&mut auth)
  if !authed then
    try? serverSendAuthFailure (&mut io) (&mut bufB)
    return err ()
  return serverSendAuthSuccess (&mut io) (&mut tr) (&mut bufB)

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
public mp def serverOpenChannel (io : &mut IoStream) (ch : &mut Sftp.Channel) requires
  Sftp.Channel.Wf ch ensures Sftp.Channel.Wf ch' ∧ (result = ok () → ch'.phase.toNat = 1) :
  Result Unit Unit := do
  let n := try? recvStreamPacket (&mut io)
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
  return sendStreamPacket stdoutFd (&conf[0...<sessionChannelOpenConfLen]) (&mut io)

/- Transition `ch` to SFTP-ready and send `SSH_MSG_CHANNEL_SUCCESS`. -/
public mp def serverSendChannelSuccess (io : &mut IoStream) (ch : &mut Sftp.Channel) requires
  Sftp.Channel.Wf ch ensures Sftp.Channel.Wf ch' ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  let mut okFlag := false
  Sftp.Channel.acceptSftp (&mut ch) (&mut okFlag)
  if !okFlag then
    return err ()
  let mut succ : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  let mut sw := succ.writer
  Codec.writeU8 (&mut sw) sshMsgChannelSuccess
  Codec.writeBE4 (&mut sw) 0
  return sendStreamPacket stdoutFd (&succ[0...<sessionChannelCtrlLen]) (&mut io)

/- Stage 4b: receive `SSH_MSG_CHANNEL_REQUEST` for `"sftp"` and send `SSH_MSG_CHANNEL_SUCCESS`. -/
public mp def serverAcceptSftp (io : &mut IoStream) (ch : &mut Sftp.Channel)
  (bufA bufB : &mut Arr UInt8 sessionBannerMax) requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ (result = ok () → ch'.phase.toNat = 2) : Result Unit Unit := do
  let n := try? recvStreamPacket (&mut io)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  let reqSlice := &io.pkt[0...<n]
  let mut reqR := reqSlice.reader
  let d :=
    try? decodeChannelRequestExec (&mut reqR) (&mut bufA[0...<sessionBannerMax])
      (&mut bufB[0...<sessionBannerMax])
  if d.kind != reqKindSubsystem || d.str1Len != 4 then
    return err ()
  let sSlice := &bufA[0...<4]
  let mut sr := sSlice.reader
  if !Codec.readerEq (&mut sr) (&"sftp") then
    return err ()
  return serverSendChannelSuccess (&mut io) (&mut ch)

/- Receive an SFTP packet inside `SSH_MSG_CHANNEL_DATA` and parse its `SftpHdr`. -/
public mp def serverRecvSftpHdr (io : &mut IoStream) (bufC : &mut Arr UInt8 sessionBannerMax)
  (minLen : usize) requires sftpHdrLen ≤ minLen ∧ minLen ≤ sessionBannerMax ensures True :
  Result Unit SftpHdr := do
  let n := try? recvStreamPacket (&mut io)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  let sl := try? parseChannelDataPayload (&io.pkt[0...<n]) (&mut bufC)
  if sl < minLen || sl > sessionBannerMax then
    return err ()
  let hrSlice := &bufC[0...<sl]
  let mut hr := hrSlice.reader
  return parseSftpHdr (&mut hr)

/- Wrap an SFTP reply of length `sLen` from `bufA` in `SSH_MSG_CHANNEL_DATA` and send it. -/
public mp def serverSendSftpPkt (io : &mut IoStream)
  (bufA bufB : &mut Arr UInt8 sessionBannerMax) (sLen : usize) requires
  sLen ≤ sessionSftpDataMax ensures True : Result Unit Unit := do
  let dl := buildChannelDataPayload (&bufA[0...<sLen]) (&mut bufB)
  if dl == 0 || dl > sessionBannerMax then
    return err ()
  return sendStreamPacket stdoutFd (&bufB[0...<dl]) (&mut io)

/- Stage 5a: process SFTP v3 `INIT` and reply with `VERSION`. -/
public mp def serverSftpInit (io : &mut IoStream)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) ensures True : Result Unit Unit := do
  let h := try? serverRecvSftpHdr (&mut io) (&mut bufC) sftpHdrLen
  if h.pktType != fxpInit then
    return err ()
  let mut sw := bufA.stickyWriter
  try? putSftpHdr (&mut sw) fxpVersion sftpVersion.toUInt32 0
  return serverSendSftpPkt (&mut io) (&mut bufA) (&mut bufB) sftpHdrLen

/- Stage 5b: process SFTP v3 `OPEN`, allocate handle, and reply with `HANDLE`. -/
public mp def serverSftpOpen (io : &mut IoStream) (handles : &mut HandleTable)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) (handleSlot : &mut UInt32) ensures True :
  Result Unit Unit := do
  let h := try? serverRecvSftpHdr (&mut io) (&mut bufC) sftpHdrLen
  if h.pktType != fxpOpen then
    return err ()
  let mut okAlloc := false
  let slot := HandleTable.alloc (&mut handles) false (&mut okAlloc)
  if !okAlloc then
    return err ()
  handleSlot := slot
  let mut sw := bufA.stickyWriter
  try? putSftpHdr (&mut sw) fxpHandle h.reqId 8
  Codec.stickyBE4 (&mut sw) 4
  Codec.stickyBE4 (&mut sw) slot.toUInt64
  return serverSendSftpPkt (&mut io) (&mut bufA) (&mut bufB) sftpHandleFrameLen

/- Receive `SSH_MSG_CHANNEL_CLOSE` and send `SSH_MSG_CHANNEL_CLOSE` reply. -/
public mp def serverCloseChannel (io : &mut IoStream) (ch : &mut Sftp.Channel) requires
  Sftp.Channel.Wf ch ensures Sftp.Channel.Wf ch' ∧ (result = ok () → ch'.phase.toNat = 3) :
  Result Unit Unit := do
  let n := try? recvStreamPacket (&mut io)
  if n < 1 || n > sessionPayloadMax || io.pkt[0] != sshMsgChannelClose then
    return err ()
  Sftp.Channel.closeChan (&mut ch)
  let mut cl : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelClose (&mut cl)
  return sendStreamPacket stdoutFd (&cl[0...<sessionChannelCtrlLen]) (&mut io)

/- Stage 5c: process SFTP v3 `CLOSE`, release handle, reply `STATUS`, and close channel. -/
public mp def serverSftpClose (io : &mut IoStream) (handles : &mut HandleTable)
  (ch : &mut Sftp.Channel) (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) (slot : UInt32)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ (result = ok () → ch'.phase.toNat = 3) : Result Unit Unit := do
  let h := try? serverRecvSftpHdr (&mut io) (&mut bufC) sftpHandleFrameLen
  if h.pktType != fxpClose then
    return err ()
  let mut okClose := false
  HandleTable.close (&mut handles) slot (&mut okClose)
  if !okClose then
    return err ()
  let mut sw := bufA.stickyWriter
  try? putSftpHdr (&mut sw) fxpStatus h.reqId 4
  Codec.stickyBE4 (&mut sw) sftpStatusCodeOk
  try? serverSendSftpPkt (&mut io) (&mut bufA) (&mut bufB) sftpStatusLen
  return serverCloseChannel (&mut io) (&mut ch)

/- Initialise `ServerRoot` with `HandleTable.reset` and `Input.start`. -/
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
  HandleTable.reset (&mut r.handles)
  Input.start (&mut r.io.inp) stdinFd

mp prove serverInit by
  mp_vcgen
  all_goals
    simp_all [serverInit.Pre, serverInit.Post, ServerRoot.Inv, HandleTable.reset.Pre,
      Input.start.Pre, Spec.UserAuthWf, Sftp.Channel.Wf, SessionPhase.rank, SessionPhase.Step.reset]

/- Run one SFTP-phase step of the SSH/SFTP server reactor. -/
public mp def serverStepSftp (r : &mut ServerRoot) requires ServerRoot.Inv r ensures
  ServerRoot.Inv r' : Unit := do
  match r.phase with
  | .channelOpen =>
    match serverAcceptSftp (&mut r.io) (&mut r.chan) (&mut r.bufA) (&mut r.bufB) with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .sftpReady
  | .sftpReady =>
    match serverSftpInit (&mut r.io) (&mut r.bufA) (&mut r.bufB) (&mut r.bufC) with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .sftpOpen
  | .sftpOpen =>
    match
      serverSftpOpen (&mut r.io) (&mut r.handles) (&mut r.bufA) (&mut r.bufB) (&mut r.bufC)
        (&mut r.handleSlot) with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .sftpHandleOpen
  | .sftpHandleOpen =>
    match
      serverSftpClose (&mut r.io) (&mut r.handles) (&mut r.chan) (&mut r.bufA) (&mut r.bufB)
        (&mut r.bufC) r.handleSlot with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .closed;
      r.closed := true
  | _ =>
    r.closed := true

/- Run one step of the SSH/SFTP server reactor. -/
public mp def serverStep (r : &mut ServerRoot) requires ServerRoot.Inv r ensures
  ServerRoot.Inv r' : Unit := do
  if r.closed then
    let _ := sysExit (if r.failed then 1 else 0)
    return
  match r.phase with
  | .init =>
    match serverStageBanner (&mut r.io) (&mut r.transport) (&mut r.bufA) (&mut r.bufB) with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .bannerExchanged
  | .bannerExchanged =>
    match serverStageKex (&mut r.io) (&mut r.transport) (&mut r.bufA) with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .userAuth
  | .userAuth =>
    match serverStageAuth (&mut r.io) (&mut r.transport) (&mut r.auth) (&mut r.bufB) with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .authenticated
  | .authenticated =>
    match serverOpenChannel (&mut r.io) (&mut r.chan) with
    | err _ =>
      r.phase := .rejected;
      r.failed := true;
      r.closed := true
    | ok _ =>
      r.phase := .channelOpen
  | _ =>
    serverStepSftp (&mut r)

mp program sshServer units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Examples.Ssh.Base64,
  Millipede.Examples.Ssh.Transport, Millipede.Examples.Ssh.KexAuth, Millipede.Examples.Ssh.Channel,
  Millipede.Examples.Ssh.Keys, Millipede.Examples.Ssh.Sftp, Millipede.Examples.Ssh.Session](root :
  ServerRoot) init serverInit step serverStep invariant ServerRoot.Inv

end Millipede.Examples.Ssh.Server

mp unit
