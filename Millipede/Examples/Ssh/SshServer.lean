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
  bufC : Arr UInt8 256
  deriving Data

private theorem serverBanner_wf :
    ∃ b : BannerSpec, b.Wf ∧
      [109, 105, 108, 108, 105, 112, 101, 100, 101, 115, 115, 104, 100, 49, 46, 48] =
        bannerBodyBytes b := by
  refine ⟨⟨[109, 105, 108, 108, 105, 112, 101, 100, 101, 115, 115, 104, 100, 49, 46, 48],
    none⟩, ?_, rfl⟩
  simp [BannerSpec.Wf, bannerBodyBytes, isSoftwareByte, bannerBodyMax]

/- Format the server's SSH-2.0 banner into `bufB`. -/
set_option mp.autoProve false in
public mp def serverFormatBanner (bufB : &mut Arr UInt8 256)
    ensures (∀ n, result = ok n → n ≤ 256) : Result Unit usize :=
  formatBanner (&"millipedesshd1.0") (&mut bufB[0...<256])

mp prove serverFormatBanner by
  mp_vcgen
  all_goals simp_all [serverFormatBanner.Pre, serverFormatBanner.Post,
    formatBanner.Pre, formatBanner.Post, Slice.len, sizeMax]
  all_goals try omega
  · exact serverBanner_wf
  · intro n hn
    have := (h_formatBanner.1.1 n hn).1
    omega

/- Format and write the server's SSH-2.0 banner. -/
public mp def serverSendBanner (bufB : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  match serverFormatBanner (&mut bufB) with
  | err _ => return err ()
  | ok n =>
    if n > 256 then return err ()
    if !writeAll stdoutFd (&bufB[0...<n]) then return err ()
    return ok ()

/- Read and parse the client's SSH-2.0 banner. -/
public mp def serverReadBanner (io : &mut IoStream) (bufA : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  let rlen := readStreamBanner (&mut io) (&mut bufA)
  if rlen == 0 || rlen > 256 then return err ()
  let mut span : BannerSpan := ⟨1, 1, false⟩
  match parseBanner (&bufA[0...<rlen]) (&mut span) with
  | err _ => return err ()
  | ok _ => return ok ()

/- Stage 1: exchange SSH-2.0 banners and step transport. -/
public mp def serverStageBanner (io : &mut IoStream) (tr : &mut TransportSession)
    (bufA bufB : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  match serverSendBanner (&mut bufB) with
  | err _ => return err ()
  | ok _ =>
    match serverReadBanner (&mut io) (&mut bufA) with
    | err _ => return err ()
    | ok _ =>
      match stepSession (&mut tr) true 0 with
      | err _ => return err ()
      | ok _ => return ok ()

private theorem _root_.Millipede.Examples.Ssh.KexAuth.negotiateKex.admits_mp
    (width : Core.Width) (cPkt sPkt : Slice UInt8) (cv sv : KexInitView)
    (hpre : negotiateKex.Pre cPkt sPkt cv sv) :
    Core.Sig.admitsArgs negotiateKex.sig width
      [Data.toVal cPkt, Data.toVal sPkt, Data.toVal cv, Data.toVal sv] = true := by
  have hc := Slice.bounded cPkt
  have hs := Slice.bounded sPkt
  have hw := Effect.pow_bits_ge width
  have hsm := sizeMax_eq
  simp [negotiateKex.Pre, Spec.KexInitOk, Spec.OkSpan, Slice.len] at hpre
  simp [negotiateKex.sig, Core.Sig.admitsArgs, Core.admitsArgList, Core.Ty.admitsPassed,
    Core.Ty.admits, Core.TyList.admitsAll, Core.Scalar.size, Data.toVal_usize, Data.toVal_bool,
    List.all_map, List.all_eq_true, Millipede.toNat_lt_u8, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals exact decide_eq_true (by
    first | omega | (cases cv.firstFollows <;> decide) | (cases sv.firstFollows <;> decide))

/- Negotiate `KEXINIT` payloads `cPkt` and `sPkt`. -/
set_option mp.autoProve false in
public mp def serverNegotiateKex (cPkt sPkt : &[UInt8])
    requires 17 ≤ cPkt.len ∧ cPkt.len ≤ 960 ∧ 17 ≤ sPkt.len ∧ sPkt.len ≤ 256
    ensures True : Result Unit Unit := do
  match parseKexInit cPkt with
  | err _ => return err ()
  | ok cv =>
    match parseKexInit sPkt with
    | err _ => return err ()
    | ok sv =>
      match negotiateKex cPkt sPkt (&cv) (&sv) with
      | err _ => return err ()
      | ok _ => return ok ()

mp prove serverNegotiateKex by
  all_goals try (intro cPkt sPkt; have := Slice.bounded cPkt; have := Slice.bounded sPkt)
  mp_vcgen
  all_goals try (have := Effect.pow_bits_ge ‹Core.Width›)
  all_goals simp_all [serverNegotiateKex.Pre, serverNegotiateKex.Post,
    parseKexInit.Pre, parseKexInit.Post, negotiateKex.Pre, Spec.KexInitOk,
    Spec.OkSpan, Slice.len, sizeMax]
  all_goals try omega

/- Receive one transport control packet and advance `tr`. -/
public mp def serverRecvCtrl (io : &mut IoStream) (tr : &mut TransportSession)
    ensures True : Result Unit Unit := do
  match recvStreamPacket (&mut io) with
  | err _ => return err ()
  | ok n =>
    if n < 1 || n > 960 then return err ()
    match stepSession (&mut tr) false io.pkt[0] with
    | err _ => return err ()
    | ok _ => return ok ()

/- Send server `KEXINIT`, receive client `KEXINIT`, and negotiate algorithms. -/
public mp def serverExchangeKexInit (io : &mut IoStream) (tr : &mut TransportSession)
    (bufA : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  let sLen := buildKexInitPayload (&mut bufA)
  if sLen < 17 || sLen > 256 then return err ()
  match sendStreamPacket stdoutFd (&bufA[0...<sLen]) (&mut io) with
  | err _ => return err ()
  | ok _ =>
    match recvStreamPacket (&mut io) with
    | err _ => return err ()
    | ok cLen =>
      if cLen < 17 || cLen > 960 then return err ()
      match serverNegotiateKex (&io.pkt[0...<cLen]) (&bufA[0...<sLen]) with
      | err _ => return err ()
      | ok _ =>
        match stepSession (&mut tr) false KexAuth.msgKexInit with
        | err _ => return err ()
        | ok _ => return ok ()

/- Stage 2: exchange `KEXINIT` and receive KEX, `NEWKEYS`, and `SSH_MSG_SERVICE_REQUEST`. -/
public mp def serverStageKex (io : &mut IoStream) (tr : &mut TransportSession)
    (bufA : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  match serverExchangeKexInit (&mut io) (&mut tr) (&mut bufA) with
  | err _ => return err ()
  | ok _ =>
    match serverRecvCtrl (&mut io) (&mut tr) with
    | err _ => return err ()
    | ok _ =>
      match serverRecvCtrl (&mut io) (&mut tr) with
      | err _ => return err ()
      | ok _ => return serverRecvCtrl (&mut io) (&mut tr)

/- Send `SSH_MSG_USERAUTH_FAILURE` on rejected authentication. -/
public mp def serverSendAuthFailure (io : &mut IoStream) (bufB : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  let mut fw := bufB.writer
  encodeUserAuthFailure (&"publickey") false (&mut fw)
  let flen := fw.pos
  if 1 ≤ flen && flen ≤ 256 then
    match sendStreamPacket stdoutFd (&bufB[0...<flen]) (&mut io) with
    | err _ => return err ()
    | ok _ => return ok ()
  return ok ()

/- Send `SSH_MSG_USERAUTH_SUCCESS` and advance `tr`. -/
public mp def serverSendAuthSuccess (io : &mut IoStream) (tr : &mut TransportSession)
    (bufB : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  let mut sw := bufB.writer
  encodeUserAuthSuccess (&mut sw)
  match sendStreamPacket stdoutFd (&bufB[0...<1]) (&mut io) with
  | err _ => return err ()
  | ok _ =>
    match stepSession (&mut tr) false msgUserauthSuccess with
    | err _ => return err ()
    | ok _ => return ok ()

/- Stage 3: verify Ed25519 public-key `SSH_MSG_USERAUTH_REQUEST` against Base64-decoded
authorized key and send `SSH_MSG_USERAUTH_SUCCESS` or `SSH_MSG_USERAUTH_FAILURE`. -/
public mp def serverStageAuth (io : &mut IoStream) (tr : &mut TransportSession)
    (auth : &mut UserAuthState) (bufB : &mut Arr UInt8 256)
    requires Spec.UserAuthWf auth ∧ 0 < auth.maxAttempts
    ensures Spec.UserAuthWf auth' ∧ auth'.maxAttempts = auth.maxAttempts :
    Result Unit Unit := do
  let mut expectedPk : Arr UInt8 36 := .replicate _ 0
  match decodeAuthorizedKey (&"QkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkI=")
      (&mut expectedPk) with
  | err _ => return err ()
  | ok _ =>
    match recvStreamPacket (&mut io) with
    | err _ => return err ()
    | ok n =>
      if n < 1 || n > 960 then return err ()
      let authed := verifyPubkeyAuth (&io.pkt[0...<n]) (&expectedPk[0...<32]) (&mut auth)
      if !authed then
        match serverSendAuthFailure (&mut io) (&mut bufB) with
        | err _ => return err ()
        | ok _ => return err ()
      return serverSendAuthSuccess (&mut io) (&mut tr) (&mut bufB)

/- Encode `SSH_MSG_CHANNEL_OPEN_CONFIRMATION` into `conf`. -/
public mp def encodeChannelOpenConfirm (conf : &mut Arr UInt8 17)
    ensures True : Unit := do
  let mut cw := conf.writer
  Codec.writeU8 (&mut cw) sshMsgChannelOpenConfirm
  Codec.writeBE4 (&mut cw) 0
  Codec.writeBE4 (&mut cw) 0
  Codec.writeBE4 (&mut cw) 65536
  Codec.writeBE4 (&mut cw) 32768

/- Stage 4a: receive `SSH_MSG_CHANNEL_OPEN` and send `SSH_MSG_CHANNEL_OPEN_CONFIRMATION`. -/
public mp def serverOpenChannel (io : &mut IoStream) (ch : &mut Sftp.Channel)
    requires Sftp.Channel.Wf ch
    ensures Sftp.Channel.Wf ch' : Result Unit Unit := do
  match recvStreamPacket (&mut io) with
  | err _ => return err ()
  | ok n =>
    if n < 1 || n > 960 || io.pkt[0] != sshMsgChannelOpen then return err ()
    let mut okFlag := false
    let mut c := Sftp.Channel.openInit 0 65536 32768 (&mut okFlag)
    if !okFlag then return err ()
    Sftp.Channel.confirmOpen (&mut c) 0 65536 32768 (&mut okFlag)
    if !okFlag then return err ()
    ch := c
    let mut conf : Arr UInt8 17 := .replicate _ 0
    encodeChannelOpenConfirm (&mut conf)
    return sendStreamPacket stdoutFd (&conf[0...<17]) (&mut io)

/- Transition `ch` to SFTP-ready and send `SSH_MSG_CHANNEL_SUCCESS`. -/
public mp def serverSendChannelSuccess (io : &mut IoStream) (ch : &mut Sftp.Channel)
    requires Sftp.Channel.Wf ch
    ensures Sftp.Channel.Wf ch' : Result Unit Unit := do
  let mut okFlag := false
  Sftp.Channel.acceptSftp (&mut ch) (&mut okFlag)
  if !okFlag then return err ()
  let mut succ : Arr UInt8 5 := .replicate _ 0
  let mut sw := succ.writer
  Codec.writeU8 (&mut sw) sshMsgChannelSuccess
  Codec.writeBE4 (&mut sw) 0
  return sendStreamPacket stdoutFd (&succ[0...<5]) (&mut io)

/- Stage 4b: receive `SSH_MSG_CHANNEL_REQUEST` for `"sftp"` and send `SSH_MSG_CHANNEL_SUCCESS`. -/
public mp def serverAcceptSftp (io : &mut IoStream) (ch : &mut Sftp.Channel)
    (bufA bufB : &mut Arr UInt8 256)
    requires Sftp.Channel.Wf ch
    ensures Sftp.Channel.Wf ch' : Result Unit Unit := do
  match recvStreamPacket (&mut io) with
  | err _ => return err ()
  | ok n =>
    if n < 1 || n > 960 then return err ()
    let reqSlice := &io.pkt[0...<n]
    let mut reqR := reqSlice.reader
    match decodeChannelRequestExec (&mut reqR) (&mut bufA[0...<256]) (&mut bufB[0...<256]) with
    | err _ => return err ()
    | ok d =>
      if d.kind != reqKindSubsystem || d.str1Len != 4 then return err ()
      let sSlice := &bufA[0...<4]
      let mut sr := sSlice.reader
      if !Codec.readerEq (&mut sr) (&"sftp") then return err ()
      return serverSendChannelSuccess (&mut io) (&mut ch)

/- Receive an SFTP packet inside `SSH_MSG_CHANNEL_DATA` and parse its `SftpHdr`. -/
public mp def serverRecvSftpHdr (io : &mut IoStream) (bufC : &mut Arr UInt8 256) (minLen : usize)
    requires 9 ≤ minLen ∧ minLen ≤ 256
    ensures True : Result Unit SftpHdr := do
  match recvStreamPacket (&mut io) with
  | err _ => return err ()
  | ok n =>
    if n < 1 || n > 960 then return err ()
    match parseChannelDataPayload (&io.pkt[0...<n]) (&mut bufC) with
    | err _ => return err ()
    | ok sl =>
      if sl < minLen || sl > 256 then return err ()
      let hrSlice := &bufC[0...<sl]
      let mut hr := hrSlice.reader
      return parseSftpHdr (&mut hr)

/- Wrap an SFTP reply of length `sLen` from `bufA` in `SSH_MSG_CHANNEL_DATA` and send it. -/
public mp def serverSendSftpPkt (io : &mut IoStream) (bufA bufB : &mut Arr UInt8 256)
    (sLen : usize)
    requires sLen ≤ 200
    ensures True : Result Unit Unit := do
  let dl := buildChannelDataPayload (&bufA[0...<sLen]) (&mut bufB)
  if dl == 0 || dl > 256 then return err ()
  return sendStreamPacket stdoutFd (&bufB[0...<dl]) (&mut io)

/- Stage 5a: process SFTP v3 `INIT` and reply with `VERSION`. -/
public mp def serverSftpInit (io : &mut IoStream) (bufA bufB bufC : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  match serverRecvSftpHdr (&mut io) (&mut bufC) 9 with
  | err _ => return err ()
  | ok h =>
    if h.pktType != fxpInit then return err ()
    let mut sw := bufA.stickyWriter
    match putSftpHdr (&mut sw) fxpVersion 3 0 with
    | err _ => return err ()
    | ok _ => return serverSendSftpPkt (&mut io) (&mut bufA) (&mut bufB) 9

/- Stage 5b: process SFTP v3 `OPEN`, allocate handle, and reply with `HANDLE`. -/
public mp def serverSftpOpen (io : &mut IoStream) (handles : &mut HandleTable)
    (bufA bufB bufC : &mut Arr UInt8 256) (handleSlot : &mut UInt32)
    ensures True : Result Unit Unit := do
  match serverRecvSftpHdr (&mut io) (&mut bufC) 9 with
  | err _ => return err ()
  | ok h =>
    if h.pktType != fxpOpen then return err ()
    let mut okAlloc := false
    let slot := HandleTable.alloc (&mut handles) false (&mut okAlloc)
    if !okAlloc then return err ()
    handleSlot := slot
    let mut sw := bufA.stickyWriter
    match putSftpHdr (&mut sw) fxpHandle h.reqId 8 with
    | err _ => return err ()
    | ok _ =>
      Codec.stickyBE4 (&mut sw) 4
      Codec.stickyBE4 (&mut sw) slot.toUInt64
      return serverSendSftpPkt (&mut io) (&mut bufA) (&mut bufB) 17

/- Encode `SSH_MSG_CHANNEL_CLOSE` into `cl`. -/
public mp def encodeChannelClose (cl : &mut Arr UInt8 5)
    ensures True : Unit := do
  let mut clw := cl.writer
  Codec.writeU8 (&mut clw) sshMsgChannelClose
  Codec.writeBE4 (&mut clw) 0

/- Receive `SSH_MSG_CHANNEL_CLOSE` and send `SSH_MSG_CHANNEL_CLOSE` reply. -/
public mp def serverCloseChannel (io : &mut IoStream) (ch : &mut Sftp.Channel)
    requires Sftp.Channel.Wf ch
    ensures Sftp.Channel.Wf ch' : Result Unit Unit := do
  match recvStreamPacket (&mut io) with
  | err _ => return err ()
  | ok n =>
    if n < 1 || n > 960 || io.pkt[0] != sshMsgChannelClose then return err ()
    Sftp.Channel.closeChan (&mut ch)
    let mut cl : Arr UInt8 5 := .replicate _ 0
    encodeChannelClose (&mut cl)
    return sendStreamPacket stdoutFd (&cl[0...<5]) (&mut io)

/- Stage 5c: process SFTP v3 `CLOSE`, release handle, reply `STATUS`, and close channel. -/
public mp def serverSftpClose (io : &mut IoStream) (handles : &mut HandleTable)
    (ch : &mut Sftp.Channel) (bufA bufB bufC : &mut Arr UInt8 256) (slot : UInt32)
    requires Sftp.Channel.Wf ch
    ensures Sftp.Channel.Wf ch' : Result Unit Unit := do
  match serverRecvSftpHdr (&mut io) (&mut bufC) 17 with
  | err _ => return err ()
  | ok h =>
    if h.pktType != fxpClose then return err ()
    let mut okClose := false
    HandleTable.close (&mut handles) slot (&mut okClose)
    if !okClose then return err ()
    let mut sw := bufA.stickyWriter
    match putSftpHdr (&mut sw) fxpStatus h.reqId 4 with
    | err _ => return err ()
    | ok _ =>
      Codec.stickyBE4 (&mut sw) 0
      match serverSendSftpPkt (&mut io) (&mut bufA) (&mut bufB) 13 with
      | err _ => return err ()
      | ok _ => return serverCloseChannel (&mut io) (&mut ch)

/- Initialise `ServerRoot` with `HandleTable.reset` and `Input.start`. -/
set_option mp.autoProve false in
public mp def serverInit (r : &mut ServerRoot)
    ensures r'.closed = false ∧ r'.failed = false ∧
      Spec.UserAuthWf r'.auth ∧ 0 < r'.auth.maxAttempts ∧ Sftp.Channel.Wf r'.chan : Unit := do
  r.closed := false
  r.failed := false
  r.phase := .init
  r.transport := ⟨.init, 0, 0⟩
  r.auth := ⟨.ready, 0, 3, false⟩
  r.chan := Sftp.Channel.mk 0 0 0 65536 0 32768 false false
  r.handleSlot := 0
  HandleTable.reset (&mut r.handles)
  Input.start (&mut r.io.inp) stdinFd

mp prove serverInit by
  mp_vcgen
  all_goals simp_all [serverInit.Pre, serverInit.Post, HandleTable.reset.Pre,
    Input.start.Pre, Spec.UserAuthWf, Sftp.Channel.Wf]

/- Run one SFTP-phase step of the SSH/SFTP server reactor. -/
public mp def serverStepSftp (r : &mut ServerRoot)
    requires Spec.UserAuthWf r.auth ∧ 0 < r.auth.maxAttempts ∧ Sftp.Channel.Wf r.chan
    ensures Spec.UserAuthWf r'.auth ∧ r'.auth.maxAttempts = r.auth.maxAttempts ∧
      Sftp.Channel.Wf r'.chan : Unit := do
  match r.phase with
  | .channelOpen =>
    match serverAcceptSftp (&mut r.io) (&mut r.chan) (&mut r.bufA) (&mut r.bufB) with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.phase := .sftpReady
  | .sftpReady =>
    match serverSftpInit (&mut r.io) (&mut r.bufA) (&mut r.bufB) (&mut r.bufC) with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.phase := .sftpOpen
  | .sftpOpen =>
    match serverSftpOpen (&mut r.io) (&mut r.handles)
        (&mut r.bufA) (&mut r.bufB) (&mut r.bufC) (&mut r.handleSlot) with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.phase := .sftpHandleOpen
  | _ =>
    match serverSftpClose (&mut r.io) (&mut r.handles) (&mut r.chan)
        (&mut r.bufA) (&mut r.bufB) (&mut r.bufC) r.handleSlot with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.closed := true

/- Run one step of the SSH/SFTP server reactor. -/
public mp def serverStep (r : &mut ServerRoot)
    requires Spec.UserAuthWf r.auth ∧ 0 < r.auth.maxAttempts ∧ Sftp.Channel.Wf r.chan
    ensures Spec.UserAuthWf r'.auth ∧ r'.auth.maxAttempts = r.auth.maxAttempts ∧
      Sftp.Channel.Wf r'.chan : Unit := do
  if r.closed then
    let _ := sysExit (if r.failed then 1 else 0)
    return
  match r.phase with
  | .init =>
    match serverStageBanner (&mut r.io) (&mut r.transport) (&mut r.bufA) (&mut r.bufB) with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.phase := .bannerExchanged
  | .bannerExchanged =>
    match serverStageKex (&mut r.io) (&mut r.transport) (&mut r.bufA) with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.phase := .userAuth
  | .userAuth =>
    match serverStageAuth (&mut r.io) (&mut r.transport) (&mut r.auth) (&mut r.bufB) with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.phase := .authenticated
  | .authenticated =>
    match serverOpenChannel (&mut r.io) (&mut r.chan) with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.phase := .channelOpen
  | _ => serverStepSftp (&mut r)

mp program sshServer units [
    Millipede.Lib.Bytes,
    Millipede.Lib.Writer,
    Millipede.Lib.Codec,
    Millipede.Lib.Sys,
    Millipede.Lib.Io,
    Millipede.Examples.Ssh.Base64,
    Millipede.Examples.Ssh.Transport,
    Millipede.Examples.Ssh.KexAuth,
    Millipede.Examples.Ssh.Channel,
    Millipede.Examples.Ssh.Keys,
    Millipede.Examples.Ssh.Sftp,
    Millipede.Examples.Ssh.Session]
  (root : ServerRoot) init serverInit step serverStep
  invariant fun r => Spec.UserAuthWf r.auth ∧ 0 < r.auth.maxAttempts ∧ Sftp.Channel.Wf r.chan

end Millipede.Examples.Ssh.Server

mp unit
