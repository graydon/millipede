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
  bufC : Arr UInt8 256
  /-- 512-byte channel request buffer -/
  reqBuf : Arr UInt8 512
  deriving Data

/- Read and parse the server's SSH-2.0 banner. -/
public mp def clientReadBanner (io : &mut IoStream) (bufA : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  let rlen := readStreamBanner (&mut io) (&mut bufA)
  if rlen == 0 || rlen > 256 then return err ()
  let mut span : BannerSpan := ⟨1, 1, false⟩
  match parseBanner (&bufA[0...<rlen]) (&mut span) with
  | err _ => return err ()
  | ok _ => return ok ()

private theorem clientBanner_wf :
    ∃ b : BannerSpec, b.Wf ∧
      [109, 105, 108, 108, 105, 112, 101, 100, 101, 115, 115, 104, 99, 49, 46, 48] =
        bannerBodyBytes b := by
  refine ⟨⟨[109, 105, 108, 108, 105, 112, 101, 100, 101, 115, 115, 104, 99, 49, 46, 48],
    none⟩, ?_, rfl⟩
  simp [BannerSpec.Wf, bannerBodyBytes, isSoftwareByte, bannerBodyMax]

/- Format the client's SSH-2.0 banner into `bufB`. -/
set_option mp.autoProve false in
public mp def clientFormatBanner (bufB : &mut Arr UInt8 256)
    ensures (∀ n, result = ok n → n ≤ 256) : Result Unit usize :=
  formatBanner (&"millipedesshc1.0") (&mut bufB[0...<256])

mp prove clientFormatBanner by
  mp_vcgen
  all_goals simp_all [clientFormatBanner.Pre, clientFormatBanner.Post,
    formatBanner.Pre, formatBanner.Post, Slice.len, sizeMax]
  all_goals try omega
  · exact clientBanner_wf
  · intro n hn
    have := (h_formatBanner.1.1 n hn).1
    omega

/- Format and write the client's SSH-2.0 banner. -/
public mp def clientSendBanner (bufB : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  match clientFormatBanner (&mut bufB) with
  | err _ => return err ()
  | ok n =>
    if n > 256 then return err ()
    if !writeAll stdoutFd (&bufB[0...<n]) then return err ()
    return ok ()

/- Stage 1: exchange SSH-2.0 banners and step transport. -/
public mp def clientStageBanner (io : &mut IoStream) (tr : &mut TransportSession)
    (bufA bufB : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  match clientReadBanner (&mut io) (&mut bufA) with
  | err _ => return err ()
  | ok _ =>
    match clientSendBanner (&mut bufB) with
    | err _ => return err ()
    | ok _ =>
      match stepSession (&mut tr) true 0 with
      | err _ => return err ()
      | ok _ => return ok ()

/- Send a 2-byte transport control packet and advance `transport`. -/
public mp def clientSendCtrl (io : &mut IoStream) (tr : &mut TransportSession)
    (bufB : &mut Arr UInt8 256) (msgType subType : UInt8)
    ensures True : Result Unit Unit := do
  bufB[0] := msgType
  bufB[1] := subType
  match sendStreamPacket stdoutFd (&bufB[0...<2]) (&mut io) with
  | err _ => return err ()
  | ok _ =>
    match stepSession (&mut tr) false msgType with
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
public mp def clientNegotiateKex (cPkt sPkt : &[UInt8])
    requires 17 ≤ cPkt.len ∧ 17 ≤ sPkt.len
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

mp prove clientNegotiateKex by
  all_goals try (intro cPkt sPkt; have := Slice.bounded cPkt; have := Slice.bounded sPkt)
  mp_vcgen
  all_goals try (have := Effect.pow_bits_ge ‹Core.Width›)
  all_goals simp_all [clientNegotiateKex.Pre, clientNegotiateKex.Post,
    parseKexInit.Pre, parseKexInit.Post, negotiateKex.Pre, Spec.KexInitOk,
    Spec.OkSpan, Slice.len, sizeMax]
  all_goals try omega

/- Receive server `KEXINIT`, send client `KEXINIT`, and negotiate algorithms. -/
public mp def clientExchangeKexInit (io : &mut IoStream) (tr : &mut TransportSession)
    (bufA : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  match recvStreamPacket (&mut io) with
  | err _ => return err ()
  | ok sLen =>
    if sLen < 17 || sLen > 960 then return err ()
    let cLen := buildKexInitPayload (&mut bufA)
    if cLen < 17 || cLen > 256 then return err ()
    match sendStreamPacket stdoutFd (&bufA[0...<cLen]) (&mut io) with
    | err _ => return err ()
    | ok _ =>
      match clientNegotiateKex (&bufA[0...<cLen]) (&io.pkt[0...<sLen]) with
      | err _ => return err ()
      | ok _ =>
        match stepSession (&mut tr) false KexAuth.msgKexInit with
        | err _ => return err ()
        | ok _ => return ok ()

/- Stage 2: exchange `KEXINIT` and send KEX, `NEWKEYS`, and `SSH_MSG_SERVICE_REQUEST`. -/
public mp def clientStageKex (io : &mut IoStream) (tr : &mut TransportSession)
    (bufA bufB : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  match clientExchangeKexInit (&mut io) (&mut tr) (&mut bufA) with
  | err _ => return err ()
  | ok _ =>
    match clientSendCtrl (&mut io) (&mut tr) (&mut bufB) 30 0 with
    | err _ => return err ()
    | ok _ =>
      match clientSendCtrl (&mut io) (&mut tr) (&mut bufB) msgNewKeys 0 with
      | err _ => return err ()
      | ok _ => return clientSendCtrl (&mut io) (&mut tr) (&mut bufB) 5 0

/- Stage 3: send Ed25519 `SSH_MSG_USERAUTH_REQUEST` and await `SSH_MSG_USERAUTH_SUCCESS`. -/
public mp def clientStageAuth (io : &mut IoStream) (tr : &mut TransportSession)
    (bufA : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  let mut pk : Arr UInt8 32 := .replicate _ 0x42
  let rlen := buildPubkeyAuthPayload (&pk[0...<32]) (&mut bufA)
  if rlen == 0 || rlen > 256 then return err ()
  match sendStreamPacket stdoutFd (&bufA[0...<rlen]) (&mut io) with
  | err _ => return err ()
  | ok _ =>
    match recvStreamPacket (&mut io) with
    | err _ => return err ()
    | ok n =>
      if n < 1 || n > 960 || io.pkt[0] != msgUserauthSuccess then return err ()
      match stepSession (&mut tr) false msgUserauthSuccess with
      | err _ => return err ()
      | ok _ => return ok ()

/- Encode `SSH_MSG_CHANNEL_OPEN` for `"session"` into `openBuf`. -/
public mp def encodeChannelOpen (openBuf : &mut Arr UInt8 24)
    ensures result ≤ 24 : usize := do
  let mut ow := openBuf.writer
  Codec.writeU8 (&mut ow) sshMsgChannelOpen
  Codec.writeLengthPrefixed (&mut ow) (&"session")
  Codec.writeBE4 (&mut ow) 0
  Codec.writeBE4 (&mut ow) 65536
  Codec.writeBE4 (&mut ow) 32768
  return ow.pos

/- Await `SSH_MSG_CHANNEL_OPEN_CONFIRMATION` and confirm `ch`. -/
public mp def clientRecvOpenConfirm (io : &mut IoStream) (ch : &mut Sftp.Channel)
    requires Sftp.Channel.Wf ch
    ensures Sftp.Channel.Wf ch' : Result Unit Unit := do
  match recvStreamPacket (&mut io) with
  | err _ => return err ()
  | ok n =>
    if n < 1 || n > 960 || io.pkt[0] != sshMsgChannelOpenConfirm then return err ()
    let mut okFlag := false
    Sftp.Channel.confirmOpen (&mut ch) 0 65536 32768 (&mut okFlag)
    if !okFlag then return err ()
    return ok ()

/- Stage 4a: send `SSH_MSG_CHANNEL_OPEN` and await `SSH_MSG_CHANNEL_OPEN_CONFIRMATION`. -/
public mp def clientOpenChannel (io : &mut IoStream) (ch : &mut Sftp.Channel)
    requires Sftp.Channel.Wf ch
    ensures Sftp.Channel.Wf ch' : Result Unit Unit := do
  let mut okFlag := false
  let c := Sftp.Channel.openInit 0 65536 32768 (&mut okFlag)
  if !okFlag then return err ()
  ch := c
  let mut openBuf : Arr UInt8 24 := .replicate _ 0
  let olen := encodeChannelOpen (&mut openBuf)
  if olen == 0 || olen > 24 then return err ()
  match sendStreamPacket stdoutFd (&openBuf[0...<olen]) (&mut io) with
  | err _ => return err ()
  | ok _ => return clientRecvOpenConfirm (&mut io) (&mut ch)

/- Stage 4b: encode `SSH_MSG_CHANNEL_REQUEST` for `"sftp"` into `reqBuf`. -/
public mp def encodeSftpSubsysReq (reqBuf : &mut Arr UInt8 512)
    ensures result ≤ 512 : usize := do
  let mut rw := reqBuf.writer
  Codec.writeU8 (&mut rw) Channel.sshMsgChannelRequest
  Codec.writeBE4 (&mut rw) 0
  Codec.writeLengthPrefixed (&mut rw) (&"subsystem")
  Codec.writeU8 (&mut rw) 1
  Codec.writeLengthPrefixed (&mut rw) (&"sftp")
  return rw.pos

/- Await `SSH_MSG_CHANNEL_SUCCESS` and transition `ch` to SFTP-ready. -/
public mp def clientRecvChannelSuccess (io : &mut IoStream) (ch : &mut Sftp.Channel)
    requires Sftp.Channel.Wf ch
    ensures Sftp.Channel.Wf ch' : Result Unit Unit := do
  match recvStreamPacket (&mut io) with
  | err _ => return err ()
  | ok n =>
    if n < 1 || n > 960 || io.pkt[0] != sshMsgChannelSuccess then return err ()
    let mut okFlag := false
    Sftp.Channel.acceptSftp (&mut ch) (&mut okFlag)
    if !okFlag then return err ()
    return ok ()

public mp def clientRequestSftp (io : &mut IoStream) (ch : &mut Sftp.Channel)
    (reqBuf : &mut Arr UInt8 512)
    requires Sftp.Channel.Wf ch
    ensures Sftp.Channel.Wf ch' : Result Unit Unit := do
  let reqLen := encodeSftpSubsysReq (&mut reqBuf)
  if reqLen == 0 || reqLen > 512 then return err ()
  match sendStreamPacket stdoutFd (&reqBuf[0...<reqLen]) (&mut io) with
  | err _ => return err ()
  | ok _ => return clientRecvChannelSuccess (&mut io) (&mut ch)

/- Stage 4: open channel and request `"sftp"` subsystem. -/
public mp def clientStageChannel (r : &mut ClientRoot)
    requires Sftp.Channel.Wf r.chan
    ensures Sftp.Channel.Wf r'.chan : Result Unit Unit := do
  match clientOpenChannel (&mut r.io) (&mut r.chan) with
  | err _ => return err ()
  | ok _ => return clientRequestSftp (&mut r.io) (&mut r.chan) (&mut r.reqBuf)

/- Send an SFTP packet of length `sLen` from `bufA` wrapped in `SSH_MSG_CHANNEL_DATA`. -/
public mp def clientSftpSend (io : &mut IoStream) (bufA bufB : &mut Arr UInt8 256) (sLen : usize)
    requires sLen ≤ 200
    ensures True : Result Unit Unit := do
  let dl := buildChannelDataPayload (&bufA[0...<sLen]) (&mut bufB)
  if dl == 0 || dl > 256 then return err ()
  return sendStreamPacket stdoutFd (&bufB[0...<dl]) (&mut io)

/- Receive an SFTP reply inside `SSH_MSG_CHANNEL_DATA` into `bufC` and return its `pktType`. -/
public mp def clientSftpRecv (io : &mut IoStream) (bufC : &mut Arr UInt8 256) (minReplyLen : usize)
    requires 9 ≤ minReplyLen ∧ minReplyLen ≤ 256
    ensures (∀ pt, result = ok pt → True) : Result Unit UInt8 := do
  match recvStreamPacket (&mut io) with
  | err _ => return err ()
  | ok n =>
    if n < 1 || n > 960 then return err ()
    match parseChannelDataPayload (&io.pkt[0...<n]) (&mut bufC) with
    | err _ => return err ()
    | ok sl =>
      if sl < minReplyLen || sl > 256 then return err ()
      let hrSlice := &bufC[0...<sl]
      let mut hr := hrSlice.reader
      match parseSftpHdr (&mut hr) with
      | err _ => return err ()
      | ok hdr => return ok hdr.pktType

/- Send an SFTP packet of length `sLen` from `bufA` wrapped in `SSH_MSG_CHANNEL_DATA` and
receive the SFTP reply header into `bufC`. -/
public mp def clientSftpRpc (io : &mut IoStream)
    (bufA bufB bufC : &mut Arr UInt8 256) (sLen : usize) (minReplyLen : usize)
    requires sLen ≤ 200 ∧ 9 ≤ minReplyLen ∧ minReplyLen ≤ 256
    ensures (∀ pt, result = ok pt → True) : Result Unit UInt8 := do
  match clientSftpSend (&mut io) (&mut bufA) (&mut bufB) sLen with
  | err _ => return err ()
  | ok _ => return clientSftpRecv (&mut io) (&mut bufC) minReplyLen

/- Stage 5a: SFTP `INIT` -> `VERSION`. -/
public mp def clientSftpInit (io : &mut IoStream) (bufA bufB bufC : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  match putSftpHdr (&mut sw) fxpInit 3 0 with
  | err _ => return err ()
  | ok _ =>
    match clientSftpRpc (&mut io) (&mut bufA) (&mut bufB) (&mut bufC) 9 9 with
    | err _ => return err ()
    | ok pt =>
      if pt != fxpVersion then return err ()
      return ok ()

/- Encode an SFTP v3 `OPEN` packet for `"/test.txt"` into `bufA`. -/
public mp def encodeSftpOpen (bufA : &mut Arr UInt8 256)
    ensures True : Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  match putSftpHdr (&mut sw) fxpOpen 1 13 with
  | err _ => return err ()
  | ok _ =>
    Codec.stickyLengthPrefixed (&mut sw) (&"/test.txt")
    return ok ()

/- Stage 5b: SFTP `OPEN` -> `HANDLE`. -/
public mp def clientSftpOpen (io : &mut IoStream) (bufA bufB bufC : &mut Arr UInt8 256)
    (handleSlot : &mut UInt32)
    ensures True : Result Unit Unit := do
  match encodeSftpOpen (&mut bufA) with
  | err _ => return err ()
  | ok _ =>
    match clientSftpRpc (&mut io) (&mut bufA) (&mut bufB) (&mut bufC) 22 17 with
    | err _ => return err ()
    | ok pt =>
      if pt != fxpHandle then return err ()
      handleSlot := 0
      return ok ()

/- Encode `SSH_MSG_CHANNEL_CLOSE` into `cl`. -/
public mp def encodeChannelClose (cl : &mut Arr UInt8 5)
    ensures True : Unit := do
  let mut clw := cl.writer
  Codec.writeU8 (&mut clw) sshMsgChannelClose
  Codec.writeBE4 (&mut clw) 0

/- Send `SSH_MSG_CHANNEL_CLOSE` and await the server's `SSH_MSG_CHANNEL_CLOSE`. -/
public mp def clientCloseChannel (io : &mut IoStream) (ch : &mut Sftp.Channel)
    requires Sftp.Channel.Wf ch
    ensures Sftp.Channel.Wf ch' : Result Unit Unit := do
  Sftp.Channel.closeChan (&mut ch)
  let mut cl : Arr UInt8 5 := .replicate _ 0
  encodeChannelClose (&mut cl)
  match sendStreamPacket stdoutFd (&cl[0...<5]) (&mut io) with
  | err _ => return err ()
  | ok _ =>
    match recvStreamPacket (&mut io) with
    | err _ => return err ()
    | ok n =>
      if n < 1 || n > 960 || io.pkt[0] != sshMsgChannelClose then return err ()
      return ok ()

/- Stage 5c: SFTP `CLOSE` -> `STATUS`, then `SSH_MSG_CHANNEL_CLOSE`. -/
public mp def clientSftpClose (io : &mut IoStream) (ch : &mut Sftp.Channel)
    (bufA bufB bufC : &mut Arr UInt8 256) (slot : UInt32)
    requires Sftp.Channel.Wf ch
    ensures Sftp.Channel.Wf ch' : Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  match putSftpHdr (&mut sw) fxpClose 2 8 with
  | err _ => return err ()
  | ok _ =>
    Codec.stickyBE4 (&mut sw) 4
    Codec.stickyBE4 (&mut sw) slot.toUInt64
    match clientSftpRpc (&mut io) (&mut bufA) (&mut bufB) (&mut bufC) 17 13 with
    | err _ => return err ()
    | ok pt =>
      if pt != fxpStatus then return err ()
      return clientCloseChannel (&mut io) (&mut ch)

/- Initialise `ClientRoot` with `Input.start`. -/
set_option mp.autoProve false in
public mp def clientInit (r : &mut ClientRoot)
    ensures r'.closed = false ∧ r'.failed = false ∧ Sftp.Channel.Wf r'.chan : Unit := do
  r.closed := false
  r.failed := false
  r.phase := .init
  r.transport := ⟨.init, 0, 0⟩
  r.chan := Sftp.Channel.mk 0 0 0 65536 0 32768 false false
  r.handleSlot := 0
  Input.start (&mut r.io.inp) stdinFd

mp prove clientInit by
  mp_vcgen
  all_goals simp_all [clientInit.Pre, clientInit.Post, Input.start.Pre, Sftp.Channel.Wf]

/- Run one SFTP-phase step of the SSH/SFTP client reactor. -/
public mp def clientStepSftp (r : &mut ClientRoot)
    requires Sftp.Channel.Wf r.chan
    ensures Sftp.Channel.Wf r'.chan : Unit := do
  match r.phase with
  | .sftpReady =>
    match clientSftpInit (&mut r.io) (&mut r.bufA) (&mut r.bufB) (&mut r.bufC) with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.phase := .sftpOpen
  | .sftpOpen =>
    match clientSftpOpen (&mut r.io)
        (&mut r.bufA) (&mut r.bufB) (&mut r.bufC) (&mut r.handleSlot) with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.phase := .sftpHandleOpen
  | _ =>
    match clientSftpClose (&mut r.io) (&mut r.chan) (&mut r.bufA) (&mut r.bufB) (&mut r.bufC) r.handleSlot with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.closed := true

/- Run one step of the SSH/SFTP client reactor. -/
public mp def clientStep (r : &mut ClientRoot)
    requires Sftp.Channel.Wf r.chan
    ensures Sftp.Channel.Wf r'.chan : Unit := do
  if r.closed then
    let _ := sysExit (if r.failed then 1 else 0)
    return
  match r.phase with
  | .init =>
    match clientStageBanner (&mut r.io) (&mut r.transport) (&mut r.bufA) (&mut r.bufB) with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.phase := .bannerExchanged
  | .bannerExchanged =>
    match clientStageKex (&mut r.io) (&mut r.transport) (&mut r.bufA) (&mut r.bufB) with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.phase := .userAuth
  | .userAuth =>
    match clientStageAuth (&mut r.io) (&mut r.transport) (&mut r.bufA) with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.phase := .authenticated
  | .authenticated =>
    match clientStageChannel (&mut r) with
    | err _ => r.failed := true; r.closed := true
    | ok _ => r.phase := .sftpReady
  | _ => clientStepSftp (&mut r)

mp program sshClient units [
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
  (root : ClientRoot) init clientInit step clientStep
  invariant fun r => Sftp.Channel.Wf r.chan

end Millipede.Examples.Ssh.Client

mp unit
