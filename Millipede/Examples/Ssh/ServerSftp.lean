module

public import Millipede.Examples.Ssh.ServerTypes

/-!
# SSH Server SFTP v3 Encoders, Decoders, and Jailed Filesystem Dispatcher

This module implements SFTP v3 packet encoders (proved to refine `Sftp.encodeSftp`), request
decoders, jailed filesystem handlers (`openat2` confinement under `--root`), stdio-mode SFTP
helpers, and the `.sftpReady`/`.sftpOpen`/`.sftpHandleOpen` reactor steps.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux"
set_option mp.constantTime true

namespace Millipede.Examples.Ssh.Server

open Millipede Millipede.Lib Millipede.Lib.Io Millipede.Lib.Sys Millipede.Lib.Ssh
open Millipede.Lib.Crypto
open Millipede.Examples.Ssh.Base64 Millipede.Examples.Ssh.KexAuth
open Millipede.Examples.Ssh.Channel Millipede.Examples.Ssh.Keys Millipede.Examples.Ssh.Sftp
open Millipede.Examples.Ssh.Crypto
open Millipede.Examples.Ssh.Session
open Millipede.Examples.Ssh.SshWire

/-- SFTP v3 status code `SSH_FX_EOF`. -/
public abbrev sftpFxEof : UInt64 := 1

/-- SFTP v3 status code `SSH_FX_NO_SUCH_FILE`. -/
public abbrev sftpFxNoSuchFile : UInt64 := 2

/-- SFTP v3 status code `SSH_FX_PERMISSION_DENIED`. -/
public abbrev sftpFxPermDenied : UInt64 := 3

/-- SFTP v3 status code `SSH_FX_FAILURE`. -/
public abbrev sftpFxFailure : UInt64 := 4

/-- SFTP v3 status code `SSH_FX_OP_UNSUPPORTED`. -/
public abbrev sftpFxOpUnsupported : UInt64 := 8

/-- Handle access-mode bitmask for read-only SFTP handles. -/
private abbrev sftpHandleModeRead : UInt8 := 1

/-- Handle access-mode bitmask for write-only SFTP handles. -/
private abbrev sftpHandleModeWrite : UInt8 := 2

/-- Handle access-mode bitmask for read-write SFTP handles. -/
private abbrev sftpHandleModeRdwr : UInt8 := 3

/-- Default POSIX creation mode for newly created SFTP files (`0644`). -/
private abbrev sftpDefaultFileMode : UInt64 := 0o644

/-- Byte length of an `FXP_NAME` reply body for `FXP_REALPATH` `"."`. -/
private abbrev sftpRealpathNameBodyLen : UInt64 := 23

/-- Single-dot path (`"."`) used in `FXP_REALPATH` replies. -/
public abbrev sftpRealpathDot : List UInt8 :=
  [('.').toNat.toUInt8]

/- Build `SSH_MSG_CHANNEL_DATA` wrapping `sftpPayload` addressed to `remoteId` in `kexOutBuf`. -/
public mp def serverBuildLargeChannelDataPayload (remoteId : UInt32) (sftpPayload : &[UInt8])
  (kexOutBuf : &mut Arr UInt8 1920) requires sftpPayload.len ≤ 1024 ensures
  result ≤ 1920 : usize := do
  return buildChannelDataTo remoteId sftpPayload (&mut kexOutBuf[0...<1920])

/- Wrap `sftpPayload` in `SSH_MSG_CHANNEL_DATA` addressed to `remoteId` and send it over `pipe`. -/
public mp def sftpSendLarge (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId : UInt32) (sftpPayload : &[UInt8]) (kexOutBuf : &mut Arr UInt8 1920)
  requires sftpPayload.len ≤ 1024 ensures
  pipe'.cipher.active = pipe.cipher.active : Result Unit Unit := do
  let dl := serverBuildLargeChannelDataPayload remoteId sftpPayload (&mut kexOutBuf)
  if dl == 0 || dl > sessionPayloadMax then
    return err ()
  return sendPkt (&kexOutBuf[0...<dl]) (&mut pipe) (&mut psec)

/- Encode an SFTP `FXP_STATUS` reply into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpStatusBuf2 (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt32) (code : UInt64)
  ensures result ≤ 1024 ∧
    sftpOutBuf'.toList.take result =
      Sftp.encodeSftp (.status (UInt32.ofNat reqId) (UInt32.ofNat (code &&& u32Mask.toNat)) [] []) :
  usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) sftpStatusBodyLen
  Codec.writeU8 (&mut w) fxpStatus
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeBE4 (&mut w) (code &&& u32Mask)
  Codec.writeBE4 (&mut w) 0
  Codec.writeBE4 (&mut w) 0
  return w.pos

mp prove encodeSftpStatusBuf2 by
  mp_vcgen
  all_goals try have := u64_land_ffff_lt code
  all_goals try simp only [encodeSftpStatusBuf2.Pre, encodeSftpStatusBuf2.Post,
    Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
    Window.pos, Window.end, Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Nat.sub_zero, Nat.zero_add, sizeMax, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  · have _hpos := Window.inside ‹Window 0 1024›
    refine ⟨by omega, ?_⟩
    rcases h_writeBE4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeU8 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_2 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_3 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_5 with ⟨⟨_, _, _⟩, _⟩
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
      Sftp.fxpStatus, Parser.fmtLengthPrefixed] at *
    have _hlt : (code &&& u32Mask).toNat < 2 ^ 32 := by omega
    simp_all [UInt32.toNat_toUInt64, land_ffff_mod, List.append_assoc]

/- Send an SFTP `FXP_STATUS` reply with status `code`. -/
public mp def sftpReplyStatus (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId : UInt32) (sftpOutBuf : &mut Arr UInt8 1024) (kexOutBuf : &mut Arr UInt8 1920)
  (reqId : UInt32) (code : UInt64) ensures
  pipe'.cipher.active = pipe.cipher.active : Result Unit Unit := do
  let sLen := encodeSftpStatusBuf2 (&mut sftpOutBuf) reqId code
  if sLen > 1024 then
    return err ()
  return sftpSendLarge (&mut pipe) (&mut psec) remoteId (&sftpOutBuf[0...<sLen]) (&mut kexOutBuf)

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
  Codec.writeBE4 (&mut w) sftpAttrsBodyLen
  Codec.writeU8 (&mut w) fxpAttrs
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeBE4 (&mut w) sftpAttrFlagsSizePermsTime
  Codec.writeBE8 (&mut w) sz
  Codec.writeBE4 (&mut w) (mode &&& u32Mask)
  Codec.writeBE4 (&mut w) (mtime &&& u32Mask)
  Codec.writeBE4 (&mut w) (mtime &&& u32Mask)
  return w.pos

/- Send an SFTP `FXP_ATTRS` reply from a 16-byte `pack_stat16` buffer. -/
public mp def sftpReplyAttrs (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId : UInt32) (sftpOutBuf : &mut Arr UInt8 1024) (kexOutBuf : &mut Arr UInt8 1920)
  (reqId : UInt32) (st16 : &Arr UInt8 16) ensures
  pipe'.cipher.active = pipe.cipher.active : Result Unit Unit := do
  let sz := readLE8 (&st16[0...<16]) 0
  let mode := readLE4 (&st16[0...<16]) 8
  let mtime := readLE4 (&st16[0...<16]) 12
  let sLen := encodeSftpAttrsBuf (&mut sftpOutBuf) reqId sz mode mtime
  if sLen > 1024 then
    return err ()
  return sftpSendLarge (&mut pipe) (&mut psec) remoteId (&sftpOutBuf[0...<sLen]) (&mut kexOutBuf)

/- Encode an SFTP `FXP_HANDLE` reply into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpHandleBuf2 (sftpOutBuf : &mut Arr UInt8 1024) (reqId slot : UInt32)
  ensures result ≤ 1024 ∧
    sftpOutBuf'.toList.take result =
      Sftp.encodeSftp (.handle (UInt32.ofNat reqId) (Parser.fmtBE 4 slot)) : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) sftpHandleBodyLen
  Codec.writeU8 (&mut w) fxpHandle
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeBE4 (&mut w) 4
  Codec.writeBE4 (&mut w) slot.toUInt64
  return w.pos

mp prove encodeSftpHandleBuf2 by
  mp_vcgen
  all_goals try simp only [encodeSftpHandleBuf2.Pre, encodeSftpHandleBuf2.Post,
    Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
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
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
      Sftp.fxpHandle, Parser.fmtLengthPrefixed] at *
    simp_all [UInt32.toNat_toUInt64, List.append_assoc]

/- Send an SFTP `FXP_HANDLE` reply for 4-byte handle `slot`. -/
public mp def sftpReplyHandle (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId : UInt32) (sftpOutBuf : &mut Arr UInt8 1024) (kexOutBuf : &mut Arr UInt8 1920)
  (reqId slot : UInt32) ensures
  pipe'.cipher.active = pipe.cipher.active : Result Unit Unit := do
  let sLen := encodeSftpHandleBuf2 (&mut sftpOutBuf) reqId slot
  if sLen > 1024 then
    return err ()
  return sftpSendLarge (&mut pipe) (&mut psec) remoteId (&sftpOutBuf[0...<sLen]) (&mut kexOutBuf)

/- Encode an SFTP `FXP_DATA` reply into `sftpOutBuf`. -/
set_option mp.autoProve false in
public mp def encodeSftpDataBuf (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt32)
  (dataBuf : &[UInt8]) requires dataBuf.len ≤ 512 ensures result ≤ 1024 ∧
    sftpOutBuf'.toList.take result =
      Sftp.encodeSftp (.data (UInt32.ofNat reqId) dataBuf.toList) : usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) (sftpDataBaseBodyLen + dataBuf.len).toUInt64
  Codec.writeU8 (&mut w) fxpData
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeLengthPrefixed (&mut w) dataBuf
  return w.pos

mp prove encodeSftpDataBuf by
  mp_vcgen
  all_goals try have := dataBuf.bounded
  all_goals try simp only [encodeSftpDataBuf.Pre, encodeSftpDataBuf.Post,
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
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeSshBytes,
      Sftp.fxpData, Parser.fmtLengthPrefixed] at *
    have hmod : (9 + dataBuf.toList.length) % 18446744073709551616 = 9 + dataBuf.toList.length :=
      Nat.mod_eq_of_lt (by omega)
    simp_all [UInt32.toNat_toUInt64, List.append_assoc]
    exact congrArg (Parser.fmtBE 4) (by omega)

/- Send an SFTP `FXP_DATA` reply with `dataBuf`. -/
public mp def sftpReplyData (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId : UInt32) (sftpOutBuf : &mut Arr UInt8 1024) (kexOutBuf : &mut Arr UInt8 1920)
  (reqId : UInt32) (dataBuf : &[UInt8]) requires
  dataBuf.len ≤ 512 ensures pipe'.cipher.active = pipe.cipher.active : Result Unit Unit := do
  let sLen := encodeSftpDataBuf (&mut sftpOutBuf) reqId dataBuf
  if sLen > 1024 then
    return err ()
  return sftpSendLarge (&mut pipe) (&mut psec) remoteId (&sftpOutBuf[0...<sLen]) (&mut kexOutBuf)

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
public mp def serverRecvSftpHdr (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (bufC : &mut Arr UInt8 sessionBannerMax) (minLen : usize)
  requires sftpHdrLen ≤ minLen ∧ minLen ≤ sessionBannerMax ensures
  pipe'.cipher.active = pipe.cipher.active : Result Unit SftpHdr := do
  let n := try? recvAppPkt (&mut pipe) (&mut psec)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  return parseSftpHdrFromPkt (&pipe.io.pkt[0...<n]) (&mut bufC) minLen

/- Wrap an SFTP reply of length `sLen` from `bufA` in `SSH_MSG_CHANNEL_DATA` addressed to
`remoteId` and send it. -/
public mp def serverSendSftpPkt (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId : UInt32) (bufA bufB : &mut Arr UInt8 sessionBannerMax) (sLen : usize) requires
  sLen ≤ sessionSftpDataMax ensures pipe'.cipher.active = pipe.cipher.active : Result Unit Unit := do
  let dl := buildChannelDataTo remoteId (&bufA[0...<sLen]) (&mut bufB[0...<sessionBannerMax])
  if dl == 0 || dl > sessionBannerMax then
    return err ()
  return sendPkt (&bufB[0...<dl]) (&mut pipe) (&mut psec)

/- Encode SFTP v3 `VERSION` reply into `bufA`. -/
public mp def encodeSftpVersionBuf (bufA : &mut Arr UInt8 sessionBannerMax) ensures True :
  Result Unit Unit := do
  let mut sw := bufA.stickyWriter
  return putSftpHdr (&mut sw) fxpVersion sftpVersion.toUInt32 0

/- Stage 5a: process SFTP v3 `INIT` and reply with `VERSION`. -/
public mp def serverSftpInit (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId : UInt32) (bufA bufB bufC : &mut Arr UInt8 sessionBannerMax) ensures
  pipe'.cipher.active = pipe.cipher.active : Result Unit Unit := do
  let h := try? serverRecvSftpHdr (&mut pipe) (&mut psec) (&mut bufC) sftpHdrLen
  if h.pktType != fxpInit then
    return err ()
  try? encodeSftpVersionBuf (&mut bufA)
  return serverSendSftpPkt (&mut pipe) (&mut psec) remoteId (&mut bufA) (&mut bufB) sftpHdrLen

/- Stage 5b (stdio mode): process SFTP v3 `OPEN`, allocate handle, and reply with `HANDLE`. -/
public mp def serverSftpOpen (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId : UInt32) (sftp : &mut ServerSftpState) (bufC : &mut Arr UInt8 sessionBannerMax)
  (kexOutBuf : &mut Arr UInt8 1920) ensures
  pipe'.cipher.active = pipe.cipher.active : Result Unit Unit := do
  let h := try? serverRecvSftpHdr (&mut pipe) (&mut psec) (&mut bufC) sftpHdrLen
  if h.pktType != fxpOpen then
    return err ()
  let mut okAlloc := false
  let slot := HandleTable.alloc (&mut sftp.handles) false (&mut okAlloc)
  if !okAlloc then
    return err ()
  sftp.handleSlot := slot
  return sftpReplyHandle (&mut pipe) (&mut psec) remoteId (&mut sftp.sftpOutBuf) (&mut kexOutBuf)
    h.reqId slot

/- Receive `SSH_MSG_CHANNEL_CLOSE` and send `SSH_MSG_CHANNEL_CLOSE` reply. -/
public mp def serverCloseChannel (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (ch : &mut Sftp.Channel)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ pipe'.cipher.active = pipe.cipher.active ∧
  (result = ok () → ch'.phase.toNat = 3) : Result Unit Unit := do
  let n := try? recvAppPkt (&mut pipe) (&mut psec)
  if n < 1 || n > sessionPayloadMax || pipe.io.pkt[0] != sshMsgChannelClose then
    return err ()
  Sftp.Channel.closeChan (&mut ch)
  return sendChannelCtrlTo sshMsgChannelClose ch.remoteId (&mut pipe) (&mut psec)

/- Stage 5c (stdio mode): process SFTP v3 `CLOSE`, release handle, reply `STATUS`, and close
channel. -/
public mp def serverSftpClose (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (sftp : &mut ServerSftpState) (ch : &mut Sftp.Channel)
  (bufC : &mut Arr UInt8 sessionBannerMax) (kexOutBuf : &mut Arr UInt8 1920)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ pipe'.cipher.active = pipe.cipher.active ∧
  (result = ok () → ch'.phase.toNat = 3) : Result Unit Unit := do
  let h := try? serverRecvSftpHdr (&mut pipe) (&mut psec) (&mut bufC) sftpHandleFrameLen
  if h.pktType != fxpClose then
    return err ()
  let mut okClose := false
  HandleTable.close (&mut sftp.handles) sftp.handleSlot (&mut okClose)
  if !okClose then
    return err ()
  try? sftpReplyStatus (&mut pipe) (&mut psec) ch.remoteId (&mut sftp.sftpOutBuf) (&mut kexOutBuf)
    h.reqId sftpStatusCodeOk
  return serverCloseChannel (&mut pipe) (&mut psec) (&mut ch)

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
  let mut nameEnd : usize := dirent64HeaderLen
  if dirent64HeaderLen < nb && nb ≤ 512 then
    let mut foundNul := false
    for idx in dirent64HeaderLen...<512 invariant _ _ => nameEnd' ≤ 512 do
      if idx < nb && !foundNul && dentBuf[idx] == 0 then
        nameEnd := idx
        foundNul := true
  let nameLen :=
    if nameEnd > dirent64HeaderLen && nameEnd ≤ 512 then nameEnd - dirent64HeaderLen else 0
  Codec.writeLengthPrefixed (&mut w) (&dentBuf[dirent64HeaderLen...<dirent64HeaderLen + nameLen])
  Codec.writeLengthPrefixed (&mut w) (&dentBuf[dirent64HeaderLen...<dirent64HeaderLen + nameLen])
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
set_option mp.autoProve false in
public mp def encodeSftpRealpathName (sftpOutBuf : &mut Arr UInt8 1024) (reqId : UInt32)
  ensures result ≤ 1024 ∧
    sftpOutBuf'.toList.take result =
      Sftp.encodeSftp (.name (UInt32.ofNat reqId) [⟨sftpRealpathDot, sftpRealpathDot, {}⟩]) :
  usize := do
  let mut w := sftpOutBuf.writer
  Codec.writeBE4 (&mut w) sftpRealpathNameBodyLen
  Codec.writeU8 (&mut w) fxpName
  Codec.writeBE4 (&mut w) reqId.toUInt64
  Codec.writeBE4 (&mut w) 1
  Codec.writeLengthPrefixed (&mut w) (&".")
  Codec.writeLengthPrefixed (&mut w) (&".")
  Codec.writeBE4 (&mut w) 0
  return w.pos

mp prove encodeSftpRealpathName by
  mp_vcgen
  all_goals try simp only [encodeSftpRealpathName.Pre, encodeSftpRealpathName.Post,
    Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
    Codec.writeLengthPrefixed.Pre, Codec.writeLengthPrefixed.Post,
    Window.pos, Window.end, Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Nat.sub_zero, Nat.zero_add, sizeMax, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  · have hpos := Window.inside ‹Window 0 1024›
    refine ⟨by omega, ?_⟩
    rcases h_writeBE4 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeU8 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_2 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_3 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeLengthPrefixed with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeLengthPrefixed_2 with ⟨⟨_, _, _⟩, _⟩
    rcases h_writeBE4_4 with ⟨⟨_, _, _⟩, _⟩
    simp only [written, Sftp.encodeSftp, Sftp.encodeSftpBody, Sftp.encodeEntries,
      Sftp.encodeSshBytes, Sftp.encodeAttrs, Sftp.FileAttrs.flags, Sftp.flagsOf, Sftp.encOpt,
      Sftp.fxpName, Parser.fmtLengthPrefixed] at *
    simp_all [UInt32.toNat_toUInt64, List.append_assoc]

/- Send an SFTP `FXP_NAME` reply for a `getdents64` record in `dentBuf[0...<nb64]`. -/
public mp def sftpReplyReaddir (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId : UInt32) (sftpOutBuf : &mut Arr UInt8 1024) (kexOutBuf : &mut Arr UInt8 1920)
  (reqId : UInt32) (dentBuf : &Arr UInt8 512) (nb64 : UInt64)
  ensures pipe'.cipher.active = pipe.cipher.active : Result Unit Unit := do
  if nb64 > 512 then
    return err ()
  let total := encodeSftpReaddirName (&mut sftpOutBuf) reqId (&dentBuf) nb64.toUsize
  if total > 1024 then
    return err ()
  return sftpSendLarge (&mut pipe) (&mut psec) remoteId (&sftpOutBuf[0...<total]) (&mut kexOutBuf)

/- Send an SFTP `FXP_NAME` reply for `FXP_REALPATH` (`"."`). -/
public mp def sftpReplyRealpath (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId : UInt32) (sftpOutBuf : &mut Arr UInt8 1024) (kexOutBuf : &mut Arr UInt8 1920)
  (reqId : UInt32)
  ensures pipe'.cipher.active = pipe.cipher.active : Result Unit Unit := do
  let total := encodeSftpRealpathName (&mut sftpOutBuf) reqId
  if total > 1024 then
    return err ()
  return sftpSendLarge (&mut pipe) (&mut psec) remoteId (&sftpOutBuf[0...<total]) (&mut kexOutBuf)

/- Open a jailed SFTP path using `tryOpenBeneath` when `hasRoot`, or `tryOpen` otherwise. -/
public mp def serverOpenJailedPath (hasRoot : Bool) (rootFd : UInt64) (rootLen : UInt64)
  (joined : &Arr UInt8 256) (jLen : usize) (openFlags mode : UInt64)
  requires rootLen ≤ 255 ∧ jLen ≤ 256 ensures True : Result Unit UInt64 := do
  if hasRoot then
    let rLen := rootLen.toUsize
    if jLen > rLen + 1 then
      match tryOpenBeneath rootFd (&joined[rLen + 1...<jLen]) openFlags mode with
      | ok fd => return ok fd
      | err _ => return err ()
    else
      match tryOpenBeneath rootFd (&".") openFlags mode with
      | ok fd => return ok fd
      | err _ => return err ()
  else
    match tryOpen (&joined[0...<jLen]) openFlags mode with
    | ok fd => return ok fd
    | err _ => return err ()

/- Handle SFTP `FXP_OPEN` and `FXP_OPENDIR` in jailed filesystem mode. -/
set_option maxRecDepth 2048 in
public mp def serverSftpHandleOpen (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧
  sl64 ≤ 1024 ensures Sftp.Channel.Wf r'.chan ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty = r.pty : Result Unit Bool := do
  let sl := sl64.toUsize
  let mut relBuf : Arr UInt8 256 := .replicate _ 0
  let mut pflags : UInt64 := 0
  let relLen := try? decodeSftpPathReq (&r.sftp.sftpBuf[sftpHdrLen...<sl]) (&mut relBuf)
    (&mut pflags) (pktType == fxpOpen)
  let mut joined : Arr UInt8 256 := .replicate _ 0
  match validateAndJoinJailedPath (&r.cfg.rootPath[0...<r.cfg.rootLen.toUsize])
      (&relBuf[0...<relLen]) (&mut joined) with
  | err _ =>
    try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
      (&mut r.kex.kexOutBuf) reqId sftpFxPermDenied
    return ok false
  | ok jLen =>
    if jLen > 256 then
      try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
        (&mut r.kex.kexOutBuf) reqId sftpFxPermDenied
      return ok false
    let isDir := pktType == fxpOpendir
    let mut openFlags : UInt64 := oRdonly ||| oDirectory
    let mut rwMode : UInt8 := sftpHandleModeRead
    if !isDir then
      let wantRead := (pflags &&& sftpFxfRead) != 0
      let wantWrite := (pflags &&& sftpFxfWrite) != 0 ||
        (pflags &&& sftpFxfCreat) != 0 || (pflags &&& sftpFxfTrunc) != 0
      let mut rwFlag : UInt64 := oRdonly
      if wantRead && wantWrite then
        rwFlag := oRdwr
        rwMode := sftpHandleModeRdwr
      else if wantWrite then
        rwFlag := oWronly
        rwMode := sftpHandleModeWrite
      let cFlag : UInt64 := if (pflags &&& sftpFxfCreat) != 0 then oCreat else 0
      let tFlag : UInt64 := if (pflags &&& sftpFxfTrunc) != 0 then oTrunc else 0
      openFlags := rwFlag ||| cFlag ||| tFlag
    let createMode : UInt64 :=
      if !isDir && (openFlags &&& oCreat) != 0 then sftpDefaultFileMode else 0
    match serverOpenJailedPath r.cfg.hasRoot r.sftp.rootFd r.cfg.rootLen (&joined) jLen
        openFlags createMode with
    | err _ =>
      try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
        (&mut r.kex.kexOutBuf) reqId sftpFxNoSuchFile
      return ok false
    | ok fd =>
      let mut okAlloc := false
      let slot := HandleTable.allocMode (&mut r.sftp.handles) isDir rwMode (&mut okAlloc)
      if !okAlloc || slot ≥ maxHandles then
        closeQuietly fd
        try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId
          (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxFailure
        return ok false
      r.sftp.handleFds[slot.toUsize] := fd
      try? sftpReplyHandle (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
        (&mut r.kex.kexOutBuf) reqId slot
      return ok false

/- Handle SFTP `FXP_WRITE` in jailed filesystem mode. -/
set_option maxRecDepth 2048 in
public mp def serverSftpHandleWrite (r : &mut ServerRoot) (reqId : UInt32) (sl64 : UInt64)
  requires Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧ sl64 ≤ 1024 ensures
  Sftp.Channel.Wf r'.chan ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty : Result Unit Bool := do
  let sl := sl64.toUsize
  let mut offset : UInt64 := 0
  let mut dataBuf : Arr UInt8 512 := .replicate _ 0
  let mut dLen64 : UInt64 := 0
  let slot64 := try? decodeSftpWriteReq (&r.sftp.sftpBuf[sftpHdrLen...<sl]) (&mut offset)
    (&mut dataBuf) (&mut dLen64)
  let dLen := dLen64.toUsize
  if slot64 ≥ maxHandles || dLen > 512 then
    try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
      (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  let slot := slot64.toUInt32
  let mut okIo := false
  HandleTable.checkIoMode (&mut r.sftp.handles) slot offset dLen.toUInt32 sftpHandleModeWrite false
    (&mut okIo)
  if !okIo then
    try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
      (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  match tryPwrite r.sftp.handleFds[slot.toUsize] (&dataBuf[0...<dLen]) offset with
  | err _ =>
    try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
      (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  | ok _ =>
    try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
      (&mut r.kex.kexOutBuf) reqId sftpStatusCodeOk
    return ok false

/- Handle SFTP `FXP_READ` in jailed filesystem mode. -/
set_option maxRecDepth 2048 in
public mp def serverSftpHandleRead (r : &mut ServerRoot) (reqId : UInt32) (sl64 : UInt64)
  requires Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧ sl64 ≤ 1024 ensures
  Sftp.Channel.Wf r'.chan ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty : Result Unit Bool := do
  let sl := sl64.toUsize
  let mut offset : UInt64 := 0
  let mut reqLen64 : UInt64 := 0
  let slot64 := try? decodeSftpReadReq (&r.sftp.sftpBuf[sftpHdrLen...<sl]) (&mut offset)
    (&mut reqLen64)
  if slot64 ≥ maxHandles then
    try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
      (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  let slot := slot64.toUInt32
  let wantLen : usize := if reqLen64 > 512 then 512 else reqLen64.toUsize
  let mut okIo := false
  HandleTable.checkIoMode (&mut r.sftp.handles) slot offset wantLen.toUInt32 sftpHandleModeRead
    false (&mut okIo)
  if !okIo then
    try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
      (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  let mut dataBuf : Arr UInt8 512 := .replicate _ 0
  match tryPread r.sftp.handleFds[slot.toUsize] (&mut dataBuf) wantLen offset with
  | err _ =>
    try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
      (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  | ok nr =>
    if nr == 0 || nr > 512 then
      try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
        (&mut r.kex.kexOutBuf) reqId sftpFxEof
      return ok false
    try? sftpReplyData (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
      (&mut r.kex.kexOutBuf) reqId (&dataBuf[0...<nr])
    return ok false

/- Handle SFTP `FXP_CLOSE`, `FXP_READ`, and `FXP_WRITE`. -/
public mp def serverSftpHandleIo (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧ sl64 ≤ 1024 ensures
  Sftp.Channel.Wf r'.chan ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty : Result Unit Bool := do
  if pktType == fxpClose then
    let sl := sl64.toUsize
    let slot64 := try? decodeSftpSlot (&r.sftp.sftpBuf[sftpHdrLen...<sl])
    if slot64 ≥ maxHandles then
      try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
        (&mut r.kex.kexOutBuf) reqId sftpFxFailure
      return ok false
    let slot := slot64.toUInt32
    let fd := r.sftp.handleFds[slot.toUsize]
    let mut okClose := false
    HandleTable.close (&mut r.sftp.handles) slot (&mut okClose)
    if !okClose then
      try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
        (&mut r.kex.kexOutBuf) reqId sftpFxFailure
      return ok false
    closeQuietly fd
    try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
      (&mut r.kex.kexOutBuf) reqId sftpStatusCodeOk
    return ok false
  if pktType == fxpRead then
    return serverSftpHandleRead (&mut r) reqId sl64
  return serverSftpHandleWrite (&mut r) reqId sl64

/- Read directory entries from `r.sftp.handleFds[slot]` and send `FXP_NAME` or `FXP_EOF`. -/
set_option maxRecDepth 2048 in
public mp def serverSftpDoReaddirSend (r : &mut ServerRoot) (reqId : UInt32) (slot64 : UInt64)
  requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ slot64 < maxHandles ensures
  Sftp.Channel.Wf r'.chan ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty = r.pty : Result Unit Bool := do
  let mut dentBuf : Arr UInt8 512 := .replicate _ 0
  match tryGetdents64 r.sftp.handleFds[slot64.toUsize] (&mut dentBuf) with
  | err _ =>
    try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
      (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  | ok nb =>
    if nb == 0 || nb > 512 then
      try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
        (&mut r.kex.kexOutBuf) reqId sftpFxEof
      return ok false
    try? sftpReplyReaddir (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
      (&mut r.kex.kexOutBuf) reqId (&dentBuf) nb.toUInt64
    return ok false

/- Handle SFTP `FXP_READDIR` in jailed filesystem mode. -/
public mp def serverSftpDoReaddir (r : &mut ServerRoot) (reqId : UInt32) (sl64 : UInt64)
  requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧ sl64 ≤ 1024
  ensures Sftp.Channel.Wf r'.chan ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty = r.pty : Result Unit Bool := do
  let sl := sl64.toUsize
  let slot64 := try? decodeSftpSlot (&r.sftp.sftpBuf[sftpHdrLen...<sl])
  if slot64 ≥ maxHandles || !r.sftp.handles.active[slot64.toUsize] ||
      !r.sftp.handles.isDir[slot64.toUsize] then
    try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
      (&mut r.kex.kexOutBuf) reqId sftpFxFailure
    return ok false
  return serverSftpDoReaddirSend (&mut r) reqId slot64

/- Handle SFTP `FXP_READDIR` and `FXP_REALPATH`. -/
public mp def serverSftpHandleReaddir (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧
  sl64 ≤ 1024 ensures Sftp.Channel.Wf r'.chan ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty = r.pty : Result Unit Bool := do
  if pktType == fxpReaddir then
    return serverSftpDoReaddir (&mut r) reqId sl64
  if pktType == fxpRealpath then
    try? sftpReplyRealpath (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
      (&mut r.kex.kexOutBuf) reqId
    return ok false
  try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
    (&mut r.kex.kexOutBuf) reqId sftpFxOpUnsupported
  return ok false

/- Handle SFTP `FXP_LSTAT`/`FXP_STAT`, `FXP_FSTAT`, `FXP_READDIR`, and `FXP_REALPATH`. -/
set_option maxRecDepth 2048 in
public mp def serverSftpHandleStatDir (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧
  sl64 ≤ 1024 ensures Sftp.Channel.Wf r'.chan ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty = r.pty : Result Unit Bool := do
  let sl := sl64.toUsize
  if pktType == fxpLstat || pktType == fxpStat then
    let mut relBuf : Arr UInt8 256 := .replicate _ 0
    let mut unusedFlags : UInt64 := 0
    let relLen := try? decodeSftpPathReq (&r.sftp.sftpBuf[sftpHdrLen...<sl]) (&mut relBuf)
      (&mut unusedFlags) false
    let mut joined : Arr UInt8 256 := .replicate _ 0
    match validateAndJoinJailedPath (&r.cfg.rootPath[0...<r.cfg.rootLen.toUsize])
        (&relBuf[0...<relLen]) (&mut joined) with
    | err _ =>
      try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
        (&mut r.kex.kexOutBuf) reqId sftpFxPermDenied
      return ok false
    | ok jLen =>
      let mut st16 : Arr UInt8 16 := .replicate _ 0
      match tryLstatPath (&joined[0...<jLen]) (&mut st16) with
      | err _ =>
        try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId
          (&mut r.sftp.sftpOutBuf) (&mut r.kex.kexOutBuf) reqId sftpFxNoSuchFile
        return ok false
      | ok _ =>
        try? sftpReplyAttrs (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
          (&mut r.kex.kexOutBuf) reqId (&st16)
        return ok false
  if pktType == fxpFstat then
    let slot64 := try? decodeSftpSlot (&r.sftp.sftpBuf[sftpHdrLen...<sl])
    if slot64 ≥ maxHandles || !r.sftp.handles.active[slot64.toUsize] then
      try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
        (&mut r.kex.kexOutBuf) reqId sftpFxFailure
      return ok false
    let mut st16 : Arr UInt8 16 := .replicate _ 0
    match tryFstatSize r.sftp.handleFds[slot64.toUsize] (&mut st16) with
    | err _ =>
      try? sftpReplyStatus (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
        (&mut r.kex.kexOutBuf) reqId sftpFxFailure
      return ok false
    | ok _ =>
      try? sftpReplyAttrs (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp.sftpOutBuf)
        (&mut r.kex.kexOutBuf) reqId (&st16)
      return ok false
  return serverSftpHandleReaddir (&mut r) pktType reqId sl64

/- Close all handles and send `SSH_MSG_CHANNEL_CLOSE` reply. -/
public mp def serverSftpHandleClose (r : &mut ServerRoot) requires
  r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  Sftp.Channel.Wf r'.chan ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  (result = ok false → r'.chan = r.chan) ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty ∧
  (r.chan.phase.toNat ≥ 2 → r'.chan.phase.toNat ≥ 2) ∧
  (result = ok true → r'.chan.phase.toNat = 3) : Result Unit Bool := do
  serverSftpCloseAllHandles (&mut r.sftp.handles) (&r.sftp.handleFds)
  Sftp.Channel.closeChan (&mut r.chan)
  try? sendChannelCtrlTo sshMsgChannelClose r.chan.remoteId (&mut r.pipe) (&mut r.pipeSec)
  return ok true

/- Dispatch a parsed SFTP request `(pktType, reqId, sl64)` in jailed SFTP mode. -/
public mp def serverSftpDispatchPkt (r : &mut ServerRoot) (pktType : UInt8) (reqId : UInt32)
  (sl64 : UInt64) requires r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ 9 ≤ sl64 ∧
  sl64 ≤ 1024 ensures Sftp.Channel.Wf r'.chan ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧
  r'.cfg = r.cfg ∧ r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧
  r'.transport = r.transport ∧ r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧
  r'.pty = r.pty : Result Unit Bool := do
  if pktType == fxpOpen || pktType == fxpOpendir then
    return serverSftpHandleOpen (&mut r) pktType reqId sl64
  if pktType == fxpClose || pktType == fxpRead || pktType == fxpWrite then
    return serverSftpHandleIo (&mut r) pktType reqId sl64
  return serverSftpHandleStatDir (&mut r) pktType reqId sl64

/- Receive an SSH channel packet and, if it is `SSH_MSG_CHANNEL_DATA`, unwrap its
SFTP payload into `r.sftp.sftpBuf` and return its length. -/
public mp def serverRecvSftpPkt (r : &mut ServerRoot) (msgTypeOut : &mut UInt8) requires
  r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ensures
  Sftp.Channel.Wf r'.chan ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  r'.chan = r.chan ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty ∧
  (∀ sl, result = ok sl → (msgTypeOut' = sshMsgChannelData.toNat → 9 ≤ sl) ∧ sl ≤ 1024) :
  Result Unit UInt64 := do
  let n := try? recvAppPkt (&mut r.pipe) (&mut r.pipeSec)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  let msgType := r.pipe.io.pkt[0]
  msgTypeOut := msgType
  if msgType != sshMsgChannelData then
    return ok 0
  let sl := try? unwrapSftpChannelData (&r.pipe.io.pkt[0...<n]) (&mut r.sftp.sftpBuf)
  return ok sl.toUInt64

/- Dispatch a received SSH channel message `(msgType, pktType, reqId, sl64)` in jailed SFTP mode. -/
public mp def serverSftpDispatchBody (r : &mut ServerRoot) (msgType : UInt8)
  (pktType : UInt8) (reqId : UInt32) (sl64 : UInt64) requires
  r.cfg.rootLen ≤ 255 ∧ Sftp.Channel.Wf r.chan ∧ sl64 ≤ 1024 ensures
  Sftp.Channel.Wf r'.chan ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  (result = ok false → r'.chan = r.chan) ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty ∧
  (r.chan.phase.toNat ≥ 2 → r'.chan.phase.toNat ≥ 2) ∧
  (result = ok true → r'.chan.phase.toNat = 3) : Result Unit Bool := do
  if msgType == sshMsgChannelClose then
    return serverSftpHandleClose (&mut r)
  if msgType == sshMsgChannelEof then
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
  Sftp.Channel.Wf r'.chan ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧ r'.cfg = r.cfg ∧
  r'.tr = r.tr ∧ r'.auth = r.auth ∧ r'.phase = r.phase ∧ r'.transport = r.transport ∧
  (result = ok false → r'.chan = r.chan) ∧ r'.sec.hostSk = r.sec.hostSk ∧ r'.pty = r.pty ∧
  (r.chan.phase.toNat ≥ 2 → r'.chan.phase.toNat ≥ 2) ∧
  (result = ok true → r'.chan.phase.toNat = 3) : Result Unit Bool := do
  let mut msgType : UInt8 := 0
  let sl64 := try? serverRecvSftpPkt (&mut r) (&mut msgType)
  if msgType == sshMsgChannelData then
    if sl64 < 9 || sl64 > 1024 then
      return err ()
    let hdr := try? serverParseSftpHdrFromBuf (&r.sftp.sftpBuf) sl64
    return serverSftpDispatchBody (&mut r) msgType hdr.pktType hdr.reqId sl64
  return serverSftpDispatchBody (&mut r) msgType 0 0 sl64

/- Inner helper for `serverSftpInit` in `.sftpReady`. -/
public mp def serverSftpInitInner (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .sftpReady ensures
  ServerRoot.Inv r' ∧ r'.phase = .sftpReady : Result Unit Unit := do
  return serverSftpInit (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId
    (&mut r.scratch.bufA) (&mut r.scratch.bufB) (&mut r.scratch.bufC)

/- Inner helper for stdio `serverSftpOpen`. -/
public mp def serverSftpOpenInner (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .sftpOpen ensures
  ServerRoot.Inv r' ∧ r'.phase = .sftpOpen : Result Unit Unit := do
  return serverSftpOpen (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId (&mut r.sftp)
    (&mut r.scratch.bufC) (&mut r.kex.kexOutBuf)

/- Run `.sftpOpen` step of the SSH/SFTP server reactor. -/
public mp def serverStepSftpOpen (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .sftpOpen ensures ServerRoot.Inv r' : Unit := do
  if r.cfg.hasRoot then
    match serverSftpDispatch (&mut r) with
    | err _ => serverFailReject (&mut r)
    | ok done =>
      if done then
        serverCloseClean (&mut r)
      else
        r.phase := .sftpOpen
  else
    match serverSftpOpenInner (&mut r) with
    | err _ => serverFailReject (&mut r)
    | ok _ =>
      r.phase := .sftpHandleOpen

/- Inner helper for stdio `serverSftpClose` in `.sftpHandleOpen`. -/
public mp def serverSftpCloseInner (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .sftpHandleOpen ensures
  Spec.UserAuthWf r'.auth ∧ r'.auth.maxAttempts > 0 ∧ Sftp.Channel.Wf r'.chan ∧
  r'.cfg.rootLen ≤ 255 ∧ r'.tr.vcLen ≤ 256 ∧ r'.tr.vsLen ≤ 256 ∧ r'.tr.icLen ≤ 2048 ∧
  r'.tr.isLen ≤ 512 ∧ r'.pty.ptyCmdLen ≤ 256 ∧ r'.phase = .sftpHandleOpen ∧
  (result = ok () → ServerRoot.Inv r') : Result Unit Unit := do
  return serverSftpClose (&mut r.pipe) (&mut r.pipeSec) (&mut r.sftp) (&mut r.chan)
    (&mut r.scratch.bufC) (&mut r.kex.kexOutBuf)

end Millipede.Examples.Ssh.Server

mp unit
