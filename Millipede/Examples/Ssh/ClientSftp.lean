module

public import Millipede.Examples.Ssh.ClientTypes

/-!
# SSH Client SFTP v3 Subsystem, Encoders, and Roundtrip Driver

This module implements the client `"sftp"` subsystem channel setup, proved SFTP v3 packet
encoders (`encodeSftpOpenPkt`, `encodeSftpWritePkt`, `encodeSftpHandleCmdPkt`,
`encodeSftpPathCmdPkt`, `encodeSftpReadPkt`), reply decoders, stdio-mode SFTP steps, and the
TCP SFTP v3 roundtrip driver.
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

/-- Encoded `"sftp"` subsystem channel request fits inside the 1024-byte channel request buffer
for any recipient channel ID. -/
private theorem encodeSftpSubsysReq_len (remoteId : UInt32) :
    (encodeChannelRequest
      ((ChannelReqData.mk remoteId reqKindSubsystem true 0 0 0 0 4 0).toSpec
        (#b"sftp").toList [])).length ≤ 1024 := by
  have hwf :
      ((ChannelReqData.mk remoteId reqKindSubsystem true 0 0 0 0 4 0).toSpec
        (#b"sftp").toList []).WellFormed := by
    simp [ChannelReqData.toSpec, ChannelReqPacket.WellFormed, reqKindPtyReq,
      reqKindWindowChange, reqKindShell, reqKindExec, reqKindSubsystem, maxSubsysLen]
  exact length_encodeChannelRequest hwf

/- Stage 4b: encode `SSH_MSG_CHANNEL_REQUEST` for `"sftp"` addressed to `remoteId` into `reqBuf`
via `Channel.encodeChannelRequestExec`. -/
set_option mp.autoProve false in
public mp def encodeSftpSubsysReq (remoteId : UInt32)
  (reqBuf : &mut Arr UInt8 sessionChannelReqMax) ensures
  result ≤ sessionChannelReqMax : usize := do
  let d : ChannelReqData := ⟨remoteId, reqKindSubsystem, true, 0, 0, 0, 0, 4, 0⟩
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
  all_goals try exact encodeSftpSubsysReq_len remoteId

/- Request the `"sftp"` subsystem and wait for `SSH_MSG_CHANNEL_SUCCESS`. -/
public mp def clientRequestSftp (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (ch : &mut Sftp.Channel) (reqBuf : &mut Arr UInt8 sessionChannelReqMax)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ pipe'.cipher.active = pipe.cipher.active ∧
  (result = ok () → ch'.phase.toNat = 2) : Result Unit Unit := do
  let reqLen := encodeSftpSubsysReq ch.remoteId (&mut reqBuf)
  if reqLen == 0 || reqLen > sessionChannelReqMax then
    return err ()
  try? sendPkt (&reqBuf[0...<reqLen]) (&mut pipe) (&mut psec)
  return clientRecvChannelSuccess (&mut pipe) (&mut psec) (&mut ch)

/- Open channel and request `"sftp"` subsystem. -/
public mp def clientStageChannel (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (ch : &mut Sftp.Channel) (reqBuf : &mut Arr UInt8 sessionChannelReqMax)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ pipe'.cipher.active = pipe.cipher.active ∧
  (result = ok () → ch'.phase.toNat = 2) : Result Unit Unit := do
  try? clientOpenChannel (&mut pipe) (&mut psec) (&mut ch)
  return clientRequestSftp (&mut pipe) (&mut psec) (&mut ch) (&mut reqBuf)

/- Send an SFTP packet of length `sLen` from `bufA` wrapped in `SSH_MSG_CHANNEL_DATA`. -/
public mp def clientSftpSend (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (bufA bufB : &mut Arr UInt8 sessionBannerMax) (sLen : usize)
  requires sLen ≤ sessionSftpDataMax ensures pipe'.cipher.active = pipe.cipher.active :
  Result Unit Unit := do
  let dl := buildChannelDataPayload (&bufA[0...<sLen]) (&mut bufB)
  if dl == 0 || dl > sessionBannerMax then
    return err ()
  return sendPkt (&bufB[0...<dl]) (&mut pipe) (&mut psec)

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
public mp def clientSftpRecv (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (bufC : &mut Arr UInt8 sessionBannerMax) (minReplyLen : usize)
  requires sftpHdrLen ≤ minReplyLen ∧ minReplyLen ≤ sessionBannerMax ensures
  pipe'.cipher.active = pipe.cipher.active ∧ (∀ pt, result = ok pt → True) : Result Unit UInt8 := do
  let n := try? recvAppPkt (&mut pipe) (&mut psec)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  return clientParseSftpType (&pipe.io.pkt[0...<n]) (&mut bufC) minReplyLen

/- Send an SFTP packet of length `sLen` from `bufA` wrapped in `SSH_MSG_CHANNEL_DATA` and
receive the SFTP reply header into `bufC`. -/
public mp def clientSftpRpc (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax)
  (sLen : usize) (minReplyLen : usize) requires
  sLen ≤ sessionSftpDataMax ∧ sftpHdrLen ≤ minReplyLen ∧ minReplyLen ≤ sessionBannerMax ensures
  pipe'.cipher.active = pipe.cipher.active ∧ (∀ pt, result = ok pt → True) : Result Unit UInt8 := do
  try? clientSftpSend (&mut pipe) (&mut psec) (&mut bufA) (&mut bufB) sLen
  return clientSftpRecv (&mut pipe) (&mut psec) (&mut bufC) minReplyLen

/- Encode SFTP v3 `INIT` packet into `bufA`. -/
public mp def clientEncodeSftpInitBuf (bufA : &mut Arr UInt8 sessionBannerMax) ensures True :
  Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  return putSftpHdr (&mut sw) fxpInit sftpVersion.toUInt32 0

/- SFTP `INIT` -> `VERSION`. -/
public mp def clientSftpInit (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) ensures
  pipe'.cipher.active = pipe.cipher.active : Result Unit Unit := do
  try? clientEncodeSftpInitBuf (&mut bufA)
  let pt := try? clientSftpRpc (&mut pipe) (&mut psec)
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
public mp def clientSftpOpen (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) (handleSlot : &mut UInt32) ensures
  pipe'.cipher.active = pipe.cipher.active : Result Unit Unit := do
  try? encodeSftpOpen (&mut bufA)
  let pt := try? clientSftpRpc (&mut pipe) (&mut psec)
    (&mut bufA) (&mut bufB) (&mut bufC) sftpOpenPktLen sftpHandleFrameLen
  if pt != fxpHandle then
    return err ()
  handleSlot := 0
  return ok ()

/- Send `SSH_MSG_CHANNEL_CLOSE` to `ch.remoteId` and await the peer's `SSH_MSG_CHANNEL_CLOSE`,
skipping trailing `CHANNEL_EOF`, `CHANNEL_REQUEST` (e.g. `"exit-status"`), and data frames. -/
public mp def clientCloseChannel (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (ch : &mut Sftp.Channel)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ PipeActiveFrame pipe pipe' psec psec' ∧
  (result = ok () → ch'.phase.toNat = 3) :
  Result Unit Unit := do
  let rid := ch.remoteId
  Sftp.Channel.closeChan (&mut ch)
  try? sendChannelCtrlTo sshMsgChannelClose rid (&mut pipe) (&mut psec)
  let mut gotClose := false
  let mut failed := false
  for _ in 0...<16
      invariant _ _ => PipeActiveFrame pipe pipe' psec psec' do
    if !gotClose && !failed then
      match recvAppPkt (&mut pipe) (&mut psec) with
      | err _ => failed := true
      | ok n =>
        if n < 1 || n > sessionPayloadMax then
          failed := true
        else
          let msg := pipe.io.pkt[0]
          if msg == sshMsgChannelClose then
            gotClose := true
          else if msg == sshMsgChannelEof || msg == Sftp.sshMsgChannelRequest ||
              msg == sshMsgChannelData || msg == sshMsgChannelExtData then
            let _ := 0
          else
            failed := true
  if gotClose && !failed then
    return ok ()
  return err ()

/- Encode SFTP v3 `CLOSE` packet into `bufA`. -/
public mp def clientEncodeSftpCloseBuf (slot : UInt32) (bufA : &mut Arr UInt8 sessionBannerMax)
  ensures True : Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  try? putSftpHdr (&mut sw) fxpClose 2 8
  Codec.stickyBE4 (&mut sw) 4
  Codec.stickyBE4 (&mut sw) slot.toUInt64
  return ok ()

/- Stdio mode: SFTP `CLOSE` -> `STATUS`, then `SSH_MSG_CHANNEL_CLOSE`. -/
public mp def clientSftpClose (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (ch : &mut Sftp.Channel) (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) (slot : UInt32)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ pipe'.cipher.active = pipe.cipher.active ∧
  (result = ok () → ch'.phase.toNat = 3) : Result Unit Unit := do
  try? clientEncodeSftpCloseBuf slot (&mut bufA)
  let pt := try? clientSftpRpc (&mut pipe) (&mut psec)
    (&mut bufA) (&mut bufB) (&mut bufC) sftpHandleFrameLen sftpStatusLen
  if pt != fxpStatus then
    return err ()
  return clientCloseChannel (&mut pipe) (&mut psec) (&mut ch)

/-! ## Real TCP SFTP v3 operations (`OPEN`, `WRITE`, `READ`, `STAT`, `OPENDIR`, `READDIR`, `CLOSE`) -/

/- Parse an `SSH_MSG_CHANNEL_DATA` SFTP reply packet into `sftpBuf[0...<replyLen]`. -/
public mp def clientParseLargeSftpReply (pkt : &[UInt8]) (sftpBuf : &mut Arr UInt8 1024)
  (replyLen : &mut UInt64) ensures
  (∀ h, result = ok h → replyLen' ≤ 1024) : Result Unit SftpHdr := do
  let sl := try? unwrapSftpChannelData pkt (&mut sftpBuf)
  replyLen := sl.toUInt64
  let srSlice := &sftpBuf[0...<sl]
  let mut sr := srSlice.reader
  return parseSftpHdr (&mut sr)

/- Send an SFTP packet `sftpPayload` on channel `remoteId` and receive the SFTP reply into
`sftpBuf[0...<replyLen]`, returning `(pktType, reqId, bodyLen)`. -/
public mp def clientSftpLargeRpc (remoteId : UInt32) (pipe : &mut PacketPipe)
  (psec : &mut PacketSec) (sftpPayload : &[UInt8]) (sftpBuf : &mut Arr UInt8 1024)
  (kexOutBuf : &mut Arr UInt8 1920) (replyLen : &mut UInt64) requires sftpPayload.len ≤ 1024 ensures
  PipeActiveFrame pipe pipe' psec psec' ∧
  (∀ h, result = ok h → replyLen' ≤ 1024) : Result Unit SftpHdr := do
  let dl := buildChannelDataTo remoteId sftpPayload (&mut kexOutBuf[0...<1536])
  if dl == 0 || dl > sessionPayloadMax then
    return err ()
  try? sendPkt (&kexOutBuf[0...<dl]) (&mut pipe) (&mut psec)
  let n := try? recvAppPkt (&mut pipe) (&mut psec)
  if n < 1 || n > sessionPayloadMax || pipe.io.pkt[0] != sshMsgChannelData then
    return err ()
  return clientParseLargeSftpReply (&pipe.io.pkt[0...<n]) (&mut sftpBuf) (&mut replyLen)

/- SFTP `INIT` -> `VERSION` using `sftpBuf` (1024 B) so OpenSSH `internal-sftp` extension
advertisements in `FXP_VERSION` succeed cleanly. -/
public mp def clientSftpInitLarge (remoteId : UInt32) (pipe : &mut PacketPipe)
  (psec : &mut PacketSec) (bufA : &mut Arr UInt8 sessionBannerMax)
  (sftpBuf : &mut Arr UInt8 1024) (kexOutBuf : &mut Arr UInt8 1920) ensures
  PipeActiveFrame pipe pipe' psec psec' : Result Unit Unit := do
  try? clientEncodeSftpInitBuf (&mut bufA)
  let mut rLen64 : UInt64 := 0
  let hdr := try? clientSftpLargeRpc remoteId (&mut pipe) (&mut psec)
    (&bufA[0...<sftpHdrLen]) (&mut sftpBuf) (&mut kexOutBuf) (&mut rLen64)
  if hdr.pktType != fxpVersion then
    return err ()
  return ok ()

/- Encode `FXP_OPEN` packet into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpOpenPkt (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt64)
  (path : &[UInt8]) (pflags : UInt64) requires path.len ≤ 255 ensures
  result ≤ 1024 ∧
    sftpOutBuf'.toList.take result =
      Sftp.encodeSftp
        (.openFile (UInt32.ofNat (reqId &&& u32Mask.toNat)) path.toList
          (UInt32.ofNat (pflags &&& u32Mask.toNat)) {}) : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) (sftpOpenBaseBodyLen + path.len).toUInt64
  Codec.writeU8 (&mut w) fxpOpen
  Codec.writeBE4 (&mut w) (reqId &&& u32Mask)
  Codec.writeLengthPrefixed (&mut w) path
  Codec.writeBE4 (&mut w) (pflags &&& u32Mask)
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
    have _hlt1 : (reqId &&& u32Mask).toNat < 2 ^ 32 := by omega
    have _hlt2 : (pflags &&& u32Mask).toNat < 2 ^ 32 := by omega
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes, Sftp.encodeAttrs,
      Sftp.FileAttrs.flags, Sftp.flagsOf, Sftp.encOpt, Sftp.fxpOpen,
      Parser.fmtLengthPrefixed] at *
    have hmod : (17 + path.toList.length) % 18446744073709551616 = 17 + path.toList.length :=
      Nat.mod_eq_of_lt (by omega)
    simp_all [land_ffff_mod, List.append_assoc]
    try exact congrArg (Parser.fmtBE 4) (by omega)

/- Encode `FXP_WRITE` packet into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpWritePkt (sftpOutBuf : &mut Arr UInt8 1024) (reqId slot : UInt64)
  (payload : &[UInt8]) requires payload.len ≤ 512 ensures
  result ≤ 1024 ∧
    sftpOutBuf'.toList.take result =
      Sftp.encodeSftp
        (.write (UInt32.ofNat (reqId &&& u32Mask.toNat))
          (Parser.fmtBE 4 (slot &&& u32Mask.toNat)) 0 payload.toList) : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) (sftpWriteBaseBodyLen + payload.len).toUInt64
  Codec.writeU8 (&mut w) fxpWrite
  Codec.writeBE4 (&mut w) (reqId &&& u32Mask)
  Codec.writeBE4 (&mut w) 4
  Codec.writeBE4 (&mut w) (slot &&& u32Mask)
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
    have _hlt1 : (reqId &&& u32Mask).toNat < 2 ^ 32 := by omega
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
      Sftp.fxpWrite, Parser.fmtLengthPrefixed] at *
    have hmod : (25 + payload.toList.length) % 18446744073709551616 = 25 + payload.toList.length :=
      Nat.mod_eq_of_lt (by omega)
    simp_all [land_ffff_mod, List.append_assoc]
    try exact congrArg (Parser.fmtBE 4) (by omega)

/- Encode `FXP_CLOSE` / `FXP_READDIR` / `FXP_FSTAT` (single-handle) packet into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpHandleCmdPkt (sftpOutBuf : &mut Arr UInt8 1024) (pktType : UInt8)
  (reqId slot : UInt64) ensures
  result ≤ 1024 ∧
    (pktType = fxpClose.toNat →
      sftpOutBuf'.toList.take result =
        Sftp.encodeSftp
          (.close (UInt32.ofNat (reqId &&& u32Mask.toNat))
            (Parser.fmtBE 4 (slot &&& u32Mask.toNat)))) ∧
    (pktType = fxpReaddir.toNat →
      sftpOutBuf'.toList.take result =
        Sftp.encodeSftp
          (.readdir (UInt32.ofNat (reqId &&& u32Mask.toNat))
            (Parser.fmtBE 4 (slot &&& u32Mask.toNat)))) ∧
    (pktType = fxpFstat.toNat →
      sftpOutBuf'.toList.take result =
        Sftp.encodeSftp
          (.fstat (UInt32.ofNat (reqId &&& u32Mask.toNat))
            (Parser.fmtBE 4 (slot &&& u32Mask.toNat)))) : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) sftpHandleBodyLen
  Codec.writeU8 (&mut w) pktType
  Codec.writeBE4 (&mut w) (reqId &&& u32Mask)
  Codec.writeBE4 (&mut w) 4
  Codec.writeBE4 (&mut w) (slot &&& u32Mask)
  return w.pos

mp prove encodeSftpHandleCmdPkt by
  mp_vcgen
  all_goals try have := u64_land_ffff_lt reqId
  all_goals try have := u64_land_ffff_lt slot
  all_goals try simp only [encodeSftpHandleCmdPkt.Pre, encodeSftpHandleCmdPkt.Post,
    Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
    Window.pos, Window.end, Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Nat.sub_zero, Nat.zero_add, sizeMax,
    and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  · have _hpos := Window.inside ‹Window 0 1024›
    rcases h_writeBE4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeU8 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_2 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_3 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_4 with ⟨⟨_, _, _⟩, _⟩
    have _hlt1 : (reqId &&& u32Mask).toNat < 2 ^ 32 := by omega
    refine ⟨by omega, ?_, ?_, ?_⟩ <;> {
      intro hpt
      have hpt' : pktType = fxpClose ∨ pktType = fxpReaddir ∨ pktType = fxpFstat := by
        simp [fxpClose, fxpReaddir, fxpFstat] at hpt ⊢
        first
        | exact Or.inl (UInt8.toNat_inj.mp hpt)
        | exact Or.inr (Or.inl (UInt8.toNat_inj.mp hpt))
        | exact Or.inr (Or.inr (UInt8.toNat_inj.mp hpt))
      rcases hpt' with rfl | rfl | rfl
      · simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
          Sftp.fxpClose, Parser.fmtLengthPrefixed] at *
        simp_all [land_ffff_mod, List.append_assoc]
      · simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
          Sftp.fxpReaddir, Parser.fmtLengthPrefixed] at *
        simp_all [land_ffff_mod, List.append_assoc]
      · simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
          Sftp.fxpFstat, Parser.fmtLengthPrefixed] at *
        simp_all [land_ffff_mod, List.append_assoc] }

/- Encode `FXP_STAT` / `FXP_OPENDIR` / `FXP_REALPATH` (single-path) packet into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpPathCmdPkt (sftpOutBuf : &mut Arr UInt8 1024) (pktType : UInt8)
  (reqId : UInt64) (path : &[UInt8]) requires path.len ≤ 255 ensures
  result ≤ 1024 ∧
    (pktType = fxpOpendir.toNat →
      sftpOutBuf'.toList.take result =
        Sftp.encodeSftp (.opendir (UInt32.ofNat (reqId &&& u32Mask.toNat)) path.toList)) ∧
    (pktType = fxpRealpath.toNat →
      sftpOutBuf'.toList.take result =
        Sftp.encodeSftp (.realpath (UInt32.ofNat (reqId &&& u32Mask.toNat)) path.toList)) :
  usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) (sftpDataBaseBodyLen + path.len).toUInt64
  Codec.writeU8 (&mut w) pktType
  Codec.writeBE4 (&mut w) (reqId &&& u32Mask)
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
    have _hlt1 : (reqId &&& u32Mask).toNat < 2 ^ 32 := by omega
    refine ⟨by omega, ?_, ?_⟩ <;> {
      intro hpt
      have hpt' : pktType = fxpOpendir ∨ pktType = fxpRealpath := by
        simp [fxpOpendir, fxpRealpath] at hpt ⊢
        first
        | exact Or.inl (UInt8.toNat_inj.mp hpt)
        | exact Or.inr (UInt8.toNat_inj.mp hpt)
      rcases hpt' with rfl | rfl
      · simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
          Sftp.fxpOpendir, Parser.fmtLengthPrefixed] at *
        have hmod : (9 + path.toList.length) % 18446744073709551616 = 9 + path.toList.length :=
          Nat.mod_eq_of_lt (by omega)
        simp_all [land_ffff_mod, List.append_assoc]
        try exact congrArg (Parser.fmtBE 4) (by omega)
      · simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
          Sftp.fxpRealpath, Parser.fmtLengthPrefixed] at *
        have hmod : (9 + path.toList.length) % 18446744073709551616 = 9 + path.toList.length :=
          Nat.mod_eq_of_lt (by omega)
        simp_all [land_ffff_mod, List.append_assoc]
        try exact congrArg (Parser.fmtBE 4) (by omega) }

/- Encode `FXP_READ` packet into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpReadPkt (sftpOutBuf : &mut Arr UInt8 1024) (reqId slot offset maxLen : UInt64)
  ensures result ≤ 1024 ∧
    sftpOutBuf'.toList.take result =
      Sftp.encodeSftp
        (.read (UInt32.ofNat (reqId &&& u32Mask.toNat))
          (Parser.fmtBE 4 (slot &&& u32Mask.toNat)) (UInt64.ofNat offset)
          (UInt32.ofNat (maxLen &&& u32Mask.toNat))) : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) sftpReadBodyLen
  Codec.writeU8 (&mut w) fxpRead
  Codec.writeBE4 (&mut w) (reqId &&& u32Mask)
  Codec.writeBE4 (&mut w) 4
  Codec.writeBE4 (&mut w) (slot &&& u32Mask)
  Codec.writeBE8 (&mut w) offset
  Codec.writeBE4 (&mut w) (maxLen &&& u32Mask)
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
    Nat.sub_zero, Nat.zero_add, sizeMax,
    and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  · have _hpos := Window.inside ‹Window 0 1024›
    refine ⟨by omega, ?_⟩
    rcases h_writeBE4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeU8 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_2 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_3 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE8 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_5 with ⟨⟨_, _, _⟩, _⟩
    have _hlt1 : (reqId &&& u32Mask).toNat < 2 ^ 32 := by omega
    have _hlt2 : (maxLen &&& u32Mask).toNat < 2 ^ 32 := by omega
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
      Sftp.fxpRead, Parser.fmtLengthPrefixed] at *
    simp_all [UInt64.ofNat_toNat, land_ffff_mod, List.append_assoc]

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

/- Build the target SFTP test file path (`<testPath>/hello.txt` when `--path` is set, else
`"hello.txt"`). -/
private mp def clientBuildSftpFilePath (cfg : &ClientConfig) (out : &mut Arr UInt8 256)
  requires cfg.testPathLen ≤ 255 ensures
  ∀ l, result = ok l → 1 ≤ l ∧ l ≤ 255 : Result Unit usize := do
  let mut w := out.writer
  if cfg.testMode == 1 then
    let tlen := cfg.testPathLen.toUsize
    if tlen < 1 || tlen > 245 then
      return err ()
    Codec.writeBytes (&mut w) (&cfg.testPath[0...<tlen])
    Codec.writeU8 (&mut w) 47
    Codec.writeBytes (&mut w) (&"hello.txt")
    let total := w.pos
    if total < 1 || total > 255 then
      return err ()
    return ok total
  Codec.writeBytes (&mut w) (&"hello.txt")
  let total := w.pos
  if total < 1 || total > 255 then
    return err ()
  return ok total

/- Build the target SFTP directory path (`<testPath>` when `--path` is set, else `"."`). -/
private mp def clientBuildSftpDirPath (cfg : &ClientConfig) (out : &mut Arr UInt8 256)
  requires cfg.testPathLen ≤ 255 ensures
  ∀ l, result = ok l → 1 ≤ l ∧ l ≤ 255 : Result Unit usize := do
  let mut w := out.writer
  if cfg.testMode == 1 then
    let tlen := cfg.testPathLen.toUsize
    if tlen < 1 || tlen > 255 then
      return err ()
    Codec.writeBytes (&mut w) (&cfg.testPath[0...<tlen])
    let total := w.pos
    if total < 1 || total > 255 then
      return err ()
    return ok total
  Codec.writeU8 (&mut w) 46
  return ok 1

/- TCP SFTP part 1a: `OPEN` (write|creat|trunc) → `WRITE` → `CLOSE`. -/
public mp def clientSftpTcpWrite (r : &mut ClientRoot) requires
  r.cfg.testPathLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  ClientSftpTcpFrame r r' : Result Unit Unit := do
  let plen := try? clientBuildSftpFilePath (&r.cfg) (&mut r.scratch.bufA)
  let mut rLen64 : UInt64 := 0
  let len1 := encodeSftpOpenPkt (&mut r.scratch.sftpOutBuf) 1 (&r.scratch.bufA[0...<plen])
    sftpFxfWriteCreatTrunc
  if len1 > 1024 then return err ()
  let h1 := try? clientSftpLargeRpc r.chan.remoteId (&mut r.pipe) (&mut r.pipeSec)
    (&r.scratch.sftpOutBuf[0...<len1]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  let rLen1 := rLen64.toUsize
  if h1.pktType != fxpHandle || rLen1 < sftpHandleFrameLen || rLen1 > 1024 then
    return err ()
  let slot1 := try? decodeSftpSlot (&r.scratch.sftpBuf[sftpHdrLen...<rLen1])
  let len2 := encodeSftpWritePkt (&mut r.scratch.sftpOutBuf) 2 slot1 (&"hello from millipede sftp\n")
  if len2 > 1024 then return err ()
  let h2 := try? clientSftpLargeRpc r.chan.remoteId (&mut r.pipe) (&mut r.pipeSec)
    (&r.scratch.sftpOutBuf[0...<len2]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  let rLen2 := rLen64.toUsize
  if h2.pktType != fxpStatus || rLen2 < sftpStatusLen || rLen2 > 1024 then
    return err ()
  let c2 := try? decodeSftpStatusReply (&r.scratch.sftpBuf[sftpHdrLen...<rLen2])
  if c2 != 0 then
    return err ()
  let len3 := encodeSftpHandleCmdPkt (&mut r.scratch.sftpOutBuf) fxpClose 3 slot1
  if len3 > 1024 then return err ()
  let h3 := try? clientSftpLargeRpc r.chan.remoteId (&mut r.pipe) (&mut r.pipeSec)
    (&r.scratch.sftpOutBuf[0...<len3]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  if h3.pktType != fxpStatus then
    return err ()
  return ok ()

/- TCP SFTP part 1b: `STAT` target file and verify size `26`. -/
public mp def clientSftpTcpStat (r : &mut ClientRoot) requires
  r.cfg.testPathLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  ClientSftpTcpFrame r r' : Result Unit Unit := do
  let plen := try? clientBuildSftpFilePath (&r.cfg) (&mut r.scratch.bufA)
  let mut rLen64 : UInt64 := 0
  let len4 := encodeSftpPathCmdPkt (&mut r.scratch.sftpOutBuf) fxpStat 4
    (&r.scratch.bufA[0...<plen])
  if len4 > 1024 then return err ()
  let h4 := try? clientSftpLargeRpc r.chan.remoteId (&mut r.pipe) (&mut r.pipeSec)
    (&r.scratch.sftpOutBuf[0...<len4]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  let rLen4 := rLen64.toUsize
  if h4.pktType != fxpAttrs || rLen4 < sftpAttrsMinLen || rLen4 > 1024 then
    return err ()
  let sz := try? decodeSftpAttrsSizeReply (&r.scratch.sftpBuf[sftpHdrLen...<rLen4])
  if sz != sftpTestHelloLen then
    return err ()
  return ok ()

/- TCP SFTP part 1: `OPEN` (write|creat|trunc) → `WRITE` → `CLOSE` → `STAT`. -/
public mp def clientSftpTcpPart1 (r : &mut ClientRoot) requires
  r.cfg.testPathLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  ClientSftpTcpFrame r r' : Result Unit Unit := do
  try? clientSftpTcpWrite (&mut r)
  return clientSftpTcpStat (&mut r)

/- TCP SFTP part 2a: `OPEN` (read) → `READ` → `CLOSE`. -/
public mp def clientSftpTcpRead (r : &mut ClientRoot) requires
  r.cfg.testPathLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  ClientSftpTcpFrame r r' : Result Unit Unit := do
  let plen := try? clientBuildSftpFilePath (&r.cfg) (&mut r.scratch.bufA)
  let mut rLen64 : UInt64 := 0
  let len5 := encodeSftpOpenPkt (&mut r.scratch.sftpOutBuf) 5 (&r.scratch.bufA[0...<plen])
    sftpFxfRead
  if len5 > 1024 then return err ()
  let h5 := try? clientSftpLargeRpc r.chan.remoteId (&mut r.pipe) (&mut r.pipeSec)
    (&r.scratch.sftpOutBuf[0...<len5]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  let rLen5 := rLen64.toUsize
  if h5.pktType != fxpHandle || rLen5 < sftpHandleFrameLen || rLen5 > 1024 then
    return err ()
  let slot2 := try? decodeSftpSlot (&r.scratch.sftpBuf[sftpHdrLen...<rLen5])
  let len6 := encodeSftpReadPkt (&mut r.scratch.sftpOutBuf) 6 slot2 0 64
  if len6 > 1024 then return err ()
  let h6 := try? clientSftpLargeRpc r.chan.remoteId (&mut r.pipe) (&mut r.pipeSec)
    (&r.scratch.sftpOutBuf[0...<len6]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  let rLen6 := rLen64.toUsize
  if h6.pktType != fxpData || rLen6 < sftpDataMinLen || rLen6 > 1024 then
    return err ()
  try? verifySftpReadHello (&r.scratch.sftpBuf[sftpHdrLen...<rLen6])
  let len7 := encodeSftpHandleCmdPkt (&mut r.scratch.sftpOutBuf) fxpClose 7 slot2
  if len7 > 1024 then return err ()
  let h7 := try? clientSftpLargeRpc r.chan.remoteId (&mut r.pipe) (&mut r.pipeSec)
    (&r.scratch.sftpOutBuf[0...<len7]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  if h7.pktType != fxpStatus then
    return err ()
  return ok ()

/- TCP SFTP part 2b: `OPENDIR` → `READDIR` → `CLOSE`. -/
public mp def clientSftpTcpDir (r : &mut ClientRoot) requires
  r.cfg.testPathLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  ClientSftpTcpFrame r r' : Result Unit Unit := do
  let dlen := try? clientBuildSftpDirPath (&r.cfg) (&mut r.scratch.bufA)
  let mut rLen64 : UInt64 := 0
  let len8 := encodeSftpPathCmdPkt (&mut r.scratch.sftpOutBuf) fxpOpendir 8
    (&r.scratch.bufA[0...<dlen])
  if len8 > 1024 then return err ()
  let h8 := try? clientSftpLargeRpc r.chan.remoteId (&mut r.pipe) (&mut r.pipeSec)
    (&r.scratch.sftpOutBuf[0...<len8]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  let rLen8 := rLen64.toUsize
  if h8.pktType != fxpHandle || rLen8 < sftpHandleFrameLen || rLen8 > 1024 then
    return err ()
  let dslot := try? decodeSftpSlot (&r.scratch.sftpBuf[sftpHdrLen...<rLen8])
  let len9 := encodeSftpHandleCmdPkt (&mut r.scratch.sftpOutBuf) fxpReaddir 9 dslot
  if len9 > 1024 then return err ()
  let h9 := try? clientSftpLargeRpc r.chan.remoteId (&mut r.pipe) (&mut r.pipeSec)
    (&r.scratch.sftpOutBuf[0...<len9]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  if h9.pktType != fxpName then
    return err ()
  let len10 := encodeSftpHandleCmdPkt (&mut r.scratch.sftpOutBuf) fxpClose 10 dslot
  if len10 > 1024 then return err ()
  let h10 := try? clientSftpLargeRpc r.chan.remoteId (&mut r.pipe) (&mut r.pipeSec)
    (&r.scratch.sftpOutBuf[0...<len10]) (&mut r.scratch.sftpBuf)
    (&mut r.kex.kexOutBuf) (&mut rLen64)
  if h10.pktType != fxpStatus then
    return err ()
  return ok ()

/- TCP SFTP part 2: `OPEN` (read) → `READ` → `CLOSE` → `OPENDIR` → `READDIR` → `CLOSE`. -/
public mp def clientSftpTcpPart2 (r : &mut ClientRoot) requires
  r.cfg.testPathLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  ClientSftpTcpFrame r r' : Result Unit Unit := do
  try? clientSftpTcpRead (&mut r)
  return clientSftpTcpDir (&mut r)

/- Run TCP SFTP test: either verify path-traversal rejection (`expectReject`) or perform full
`OPEN`/`WRITE`/`CLOSE`/`STAT`/`OPEN`/`READ`/`CLOSE`/`OPENDIR`/`READDIR`/`CLOSE` roundtrip. -/
public mp def clientSftpTcpRun (r : &mut ClientRoot) requires
  r.cfg.testPathLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  ClientSftpTcpFrame r r' ∧
  (result = ok () → r'.chan.phase.toNat = 3) : Result Unit Unit := do
  let mut rLen64 : UInt64 := 0
  if r.cfg.testMode == 2 then
    let len0 := encodeSftpOpenPkt (&mut r.scratch.sftpOutBuf) 10
      (&r.cfg.testPath[0...<r.cfg.testPathLen.toUsize]) sftpFxfRead
    if len0 > 1024 then return err ()
    let hdr := try? clientSftpLargeRpc r.chan.remoteId (&mut r.pipe) (&mut r.pipeSec)
      (&r.scratch.sftpOutBuf[0...<len0]) (&mut r.scratch.sftpBuf)
      (&mut r.kex.kexOutBuf) (&mut rLen64)
    let rLen0 := rLen64.toUsize
    if hdr.pktType != fxpStatus || rLen0 < sftpStatusLen || rLen0 > 1024 then
      return err ()
    let code := try? decodeSftpStatusReply (&r.scratch.sftpBuf[sftpHdrLen...<rLen0])
    if code == 0 then
      return err ()
    return clientCloseChannel (&mut r.pipe) (&mut r.pipeSec) (&mut r.chan)
  try? clientSftpTcpPart1 (&mut r)
  try? clientSftpTcpPart2 (&mut r)
  return clientCloseChannel (&mut r.pipe) (&mut r.pipeSec) (&mut r.chan)

/- Inner helper for `clientSftpInitLarge` in `.sftpReady`. -/
public mp def clientSftpInitInner (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .sftpReady ensures
  ClientRoot.Inv r' ∧ r'.phase = .sftpReady : Result Unit Unit := do
  return clientSftpInitLarge r.chan.remoteId (&mut r.pipe) (&mut r.pipeSec)
    (&mut r.scratch.bufA) (&mut r.scratch.sftpBuf) (&mut r.kex.kexOutBuf)

/- Inner helper for stdio `clientSftpOpen`. -/
public mp def clientSftpOpenInner (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .sftpOpen ensures
  ClientRoot.Inv r' ∧ r'.phase = .sftpOpen : Result Unit Unit := do
  return clientSftpOpen (&mut r.pipe) (&mut r.pipeSec)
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
  ClientSftpTcpFrame r r' ∧
  (result = ok () → r'.chan.phase.toNat = 3) : Result Unit Unit := do
  return clientSftpClose (&mut r.pipe) (&mut r.pipeSec) (&mut r.chan)
    (&mut r.scratch.bufA) (&mut r.scratch.bufB) (&mut r.scratch.bufC) r.handleSlot

/- Run `.sftpHandleOpen` step of the SSH/SFTP client reactor. -/
public mp def clientStepSftpHandle (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .sftpHandleOpen ensures ClientRoot.Inv r' : Unit := do
  match clientSftpCloseInner (&mut r) with
  | err _ => clientFailReject (&mut r)
  | ok _ => clientCloseClean (&mut r)

/- Inner helper for `clientStepAuthSftp`. -/
public mp def clientAuthSftpInner (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .authenticated ensures
  ClientAuthChannelFrame r r' ∧
  (result = ok () → r'.chan.phase.toNat ≥ 2) : Result Unit Unit := do
  return clientStageChannel (&mut r.pipe) (&mut r.pipeSec) (&mut r.chan) (&mut r.scratch.reqBuf)

/- Start SFTP channel from `.authenticated`. -/
public mp def clientStepAuthSftp (r : &mut ClientRoot)
  requires ClientRoot.Inv r ∧ r.phase = .authenticated ensures ClientRoot.Inv r' : Unit := do
  match clientAuthSftpInner (&mut r) with
  | err _ => clientFailReject (&mut r)
  | ok _ => r.phase := .sftpReady

end Millipede.Examples.Ssh.Client

mp unit
