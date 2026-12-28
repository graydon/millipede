module

public import Millipede.Examples.Ssh.Sftp

/-!
# Tests for the SSH channel and SFTP v3 protocol layer

Exercises byte-exact wire framing (`uint32 length`, `byte type`, `uint32 reqId` / `version`),
kernel-checked round-trip tests (`rfl`, `decide`) for all 15 `SSH_FXP_*` SFTP v3 packet types and
all 11 RFC 4254 `ChanMsg` channel message types (`90..100`) including the `"sftp"` subsystem
request, negative validation checks for malformed/oversize/out-of-bounds inputs, and theorem/spec
instantiations for the Millipede `HandleTable`, `Channel`, and reader/writer codecs.
-/

namespace Millipede.Tests.SshSftp

open Millipede Millipede.Lib Millipede.Lib.Parser Millipede.Examples.Ssh.Sftp

private def bH0 : List UInt8 := [104, 48]                                              -- "h0"
private def bH : List UInt8 := [104]                                                   -- "h"
private def bOk : List UInt8 := [111, 107]                                             -- "ok"
private def bEn : List UInt8 := [101, 110]                                             -- "en"
private def bFd0 : List UInt8 := [102, 100, 45, 48]                                    -- "fd-0"
private def bDir0 : List UInt8 := [100, 105, 114, 45, 48]                              -- "dir-0"
private def bVarLog : List UInt8 := [47, 118, 97, 114, 47, 108, 111, 103]              -- "/var/log"
private def bTmpBin : List UInt8 := [47, 116, 109, 112, 47, 100, 97, 116, 97]          -- "/tmp/data"
private def bRelPath : List UInt8 := [46, 47, 115, 117, 98, 47, 102]                   -- "./sub/f"
private def bDenied : List UInt8 := [100, 101, 110, 105, 101, 100]                     -- "denied"
private def bHandle01 : List UInt8 := [104, 45, 48, 49]                                -- "h-01"
private def bExtK : List UInt8 := [112, 111, 115, 105, 120, 45, 114, 101, 110]         -- "posix-ren"
private def bExtV : List UInt8 := [49]                                                 -- "1"
private def bHello : List UInt8 := [104, 101, 108, 108, 111, 46, 116, 120, 116]        -- "hello.txt"
private def bLongHello : List UInt8 := [45, 114, 119, 45, 32, 104, 101, 108, 108, 111] -- "-rw- hello"
private def bSession : List UInt8 := [115, 101, 115, 115, 105, 111, 110]               -- "session"
private def bRejected : List UInt8 := [114, 101, 106, 101, 99, 116, 101, 100]          -- "rejected"
private def bStderr : List UInt8 := [115, 116, 100, 101, 114, 114]                     -- "stderr"
private def bExec : List UInt8 := [101, 120, 101, 99]                                  -- "exec"

private def fxfRead : UInt32 := 0x00000001
private def fxfWrite : UInt32 := 0x00000002
private def fxfCreat : UInt32 := 0x00000008
private def fxOk : UInt32 := 0
private def fxPermissionDenied : UInt32 := 3

private def sampleAttrs : FileAttrs :=
  { size := some 0x0000000100000400
    uidGid := some (1000, 100)
    permissions := some 0o100644
    acmodtime := some (1700000000, 1700000123)
    extended := [(bExtK, bExtV)] }

private def sampleNameEntry : NameEntry :=
  { filename := bHello
    longname := bLongHello
    attrs := sampleAttrs }

/-! ## Exact wire framing and endianness checks -/

example : encodeSftp (.close 7 bH0) =
    [0, 0, 0, 11, 4, 0, 0, 0, 7, 0, 0, 0, 2, 104, 48] := by rfl

example : fmtBE 8 0x0102030405060708 = [1, 2, 3, 4, 5, 6, 7, 8] := by rfl

section
set_option maxRecDepth 4096

example : decodeSftp [0, 0, 0, 11, 4, 0, 0, 0, 7, 0, 0, 0, 2, 104, 48] =
    some (.close 7 bH0) := by rfl

/-! ## Kernel round-trips for all 15 SFTP v3 `SSH_FXP_*` packet types -/

example : let p := SftpPacket.init 3 []; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.init 3 [(bExtK, bExtV)]; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.version 3 [(bExtK, bExtV)]; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.openFile 10 bTmpBin (fxfRead ||| fxfWrite ||| fxfCreat) sampleAttrs
    decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.close 11 bFd0; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.read 12 bFd0 0x0000000300001000 4096; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.write 13 bFd0 0x0000000200000200 [1, 2, 3, 4]; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.fstat 14 bFd0; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.opendir 15 bVarLog; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.readdir 16 bDir0; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.realpath 17 bRelPath; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.status 18 fxOk bOk bEn; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.status 19 fxPermissionDenied bDenied []; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.handle 20 bHandle01; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.data 21 [0xDE, 0xAD, 0xBE, 0xEF]; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.name 22 [sampleNameEntry]; decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.attrs 23 ({} : FileAttrs); decodeSftp (encodeSftp p) = some p := by rfl
example : let p := SftpPacket.attrs 24 sampleAttrs; decodeSftp (encodeSftp p) = some p := by rfl

end

/-! ## Kernel round-trips for RFC 4254 `ChanMsg` (`90..100`) and SFTP subsystem -/

example : let m := ChanMsg.openChan bSession 0 65536 32768; decodeChanMsg (encodeChanMsg m) = some m := by rfl
example : let m := ChanMsg.openConfirm 0 7 65536 32768; decodeChanMsg (encodeChanMsg m) = some m := by rfl
example : let m := ChanMsg.openFailure 0 2 bRejected bEn; decodeChanMsg (encodeChanMsg m) = some m := by rfl
example : let m := ChanMsg.windowAdjust 7 16384; decodeChanMsg (encodeChanMsg m) = some m := by rfl
example : let m := ChanMsg.data 7 [0, 0, 0, 5, 1, 0, 0, 0, 3]; decodeChanMsg (encodeChanMsg m) = some m := by rfl
example : let m := ChanMsg.extData 7 1 bStderr; decodeChanMsg (encodeChanMsg m) = some m := by rfl
example : let m := ChanMsg.eof 7; decodeChanMsg (encodeChanMsg m) = some m := by rfl
example : let m := ChanMsg.close 7; decodeChanMsg (encodeChanMsg m) = some m := by rfl
example : let m := sftpSubsystemRequest 7 true; decodeChanMsg (encodeChanMsg m) = some m := by rfl
example : decodeSubsystemName (sftpSubsystemRequest 7 true) = some (7, true, sftpNameBytes) := by rfl
example : let m := ChanMsg.success 7; decodeChanMsg (encodeChanMsg m) = some m := by rfl
example : let m := ChanMsg.failure 7; decodeChanMsg (encodeChanMsg m) = some m := by rfl

/-! ## Negative and bounds-rejection tests -/

-- Truncated, length < 5, length > maxSftpPacketLen, unknown packet type, trailing bytes
example : decodeSftp [] = none := by decide
example : decodeSftp [0, 0, 0] = none := by decide
example : decodeSftp [0, 0, 0, 4, 1, 0, 0, 0] = none := by decide
example : decodeSftp [0, 1, 0, 1, 1] = none := by decide
example : decodeSftp [0, 0, 0, 5, 255, 0, 0, 0, 1] = none := by decide
example : decodeSftp [0, 0, 0, 5, 1, 0, 0, 0, 0] = none := by decide
example : decodeSftp [0, 0, 0, 12, 4, 0, 0, 0, 7, 0, 0, 0, 2, 104, 48, 99] = none := by decide
example : decodeSftp (encodeSftp (.close 7 bH) ++ [0]) = none := by decide

-- Path validation: empty, NUL byte, and oversize length > maxPathLen
example : validPathB [] = false := by decide
example : validPathB [97, 0, 98] = false := by decide

example : ¬ ValidPath (List.replicate 4097 (97 : UInt8)) := by
  intro h
  have hl : (List.replicate 4097 (97 : UInt8)).length = 4097 := List.length_replicate
  have hle := h.2.1
  rw [hl] at hle
  exact absurd hle (by decide)

example : decodeSftp (encodeSftp (.opendir 1 [])) = none := by decide
example : decodeSftp (encodeSftp (.realpath 2 [47, 0, 97])) = none := by decide
example : decodeSftp [0, 0, 0, 9, 11, 0, 0, 0, 1, 0, 0, 16, 1] = none := by decide

-- Handle validation & read/write maxIoLen rejection
example : decodeSftp (encodeSftp (.close 1 [])) = none := by decide
example : decodeSftp (encodeSftp (.fstat 2 (List.replicate 65 97))) = none := by decide
example : decodeSftp (encodeSftp (.read 3 bH 0 32769)) = none := by decide
example : decodeSftp [0, 0, 0, 9, 103, 0, 0, 0, 1, 0, 0, 128, 1] = none := by decide

-- FileAttrs flag & extended count bounds
example : takeAttrs (fmtBE 4 0x00000010) = none := by decide
example : takeAttrs (fmtBE 4 attrFlagExt.toNat ++ fmtBE 4 0) = none := by decide
example : takeAttrs (fmtBE 4 attrFlagExt.toNat ++ fmtBE 4 9) = none := by decide

-- RFC 4254 channel message bounds & non-sftp subsystem rejection
example : decodeChanMsg (encodeChanMsg (.openChan bSession 0 65536 0)) = none := by decide
example : decodeChanMsg (encodeChanMsg (.openChan bSession 0 65536 32769)) = none := by decide
example : decodeChanMsg (encodeChanMsg (.openConfirm 0 1 65536 0)) = none := by decide
example : decodeChanMsg (encodeChanMsg (.request 1 [] true [])) = none := by decide
example : decodeSubsystemName (.request 7 bExec true (encodeSshBytes sftpNameBytes)) = none := by decide

/-! ## Pure theorem instantiations and Millipede state-machine contracts -/

example (id : UInt32) (h : List UInt8) (off : UInt64) (len : UInt32)
    (hv : ValidHandle h) (hlen : len.toNat ≤ maxIoLen) (hf : (encodeSftpBody (.read id h off len)).length ≤ maxSftpPacketLen) :
    decodeSftp (encodeSftp (.read id h off len)) = some (.read id h off len) :=
  decodeSftp_encodeSftp (.read id h off len) ⟨hv, hlen⟩ hf

example {bytes : List UInt8} {pkt : SftpPacket} (h : decodeSftp bytes = some pkt) :
    pkt.WellFormed ∧ 9 ≤ bytes.length ∧ bytes.length ≤ 4 + maxSftpPacketLen :=
  ⟨decodeSftp_wf h, decodeSftp_bound h⟩

example (id : UInt32) (want : Bool) :
    decodeSubsystemName (sftpSubsystemRequest id want) = some (id, want, sftpNameBytes) :=
  decodeSubsystemName_sftp id want

example (msg : ChanMsg) (hw : msg.WellFormed) : decodeChanMsg (encodeChanMsg msg) = some msg :=
  decodeChanMsg_encodeChanMsg msg hw

-- Handle allocation returns a slot in `0..maxHandles-1`, marks it active, sets dir flag, and zeroes offset
example (t t' : HandleTable) (dir ok : Bool) (slot : UInt32)
    (hpost : HandleTable.alloc.Post t dir ok slot t' true) :
    slot.toNat < maxHandles ∧ t.active[slot.toNat]! = false ∧ t'.active[slot.toNat]! = true ∧
      t'.isDir[slot.toNat]! = dir ∧ t'.offsets[slot.toNat]! = 0 :=
  hpost rfl

-- Closed and out-of-range handles are rejected without mutating the handle table
example (t t' : HandleTable) (slot : UInt32) (ok ok' : Bool)
    (hpost : HandleTable.close.Post t slot ok PUnit.unit t' ok')
    (hbad : slot.toNat ≥ maxHandles ∨ t.active[slot.toNat]! = false) :
    ok' = false ∧ t' = t :=
  hpost.2 hbad

-- Read/write validation rejects directory handles, closed handles, > maxIoLen, and uint64 overflow
example (t t' : HandleTable) (slot : UInt32) (offset : UInt64) (len : UInt32) (adv ok : Bool)
    (hpost : HandleTable.checkIo.Post t slot offset len adv ok PUnit.unit t' true) :
    slot.toNat < maxHandles ∧ t.active[slot.toNat]! = true ∧ t.isDir[slot.toNat]! = false ∧
      len.toNat ≤ maxIoLen ∧ offset.toNat + len.toNat ≤ maxU64.toNat :=
  hpost.2 rfl

-- Channel consume and adjust preserve Wf and forbid window underflow or overflow beyond sshMaxWindow
example (ch ch' : Channel) (bytes : UInt32) (ok : Bool)
    (hpost : Channel.consume.Post ch true bytes ok PUnit.unit ch' true) :
    Channel.Wf ch' ∧ !ch.eofRemote ∧ bytes.toNat ≤ ch.localWin.toNat ∧
      ch'.localWin.toNat = ch.localWin.toNat - bytes.toNat :=
  ⟨hpost.1, (hpost.2 rfl).2.2.2.1 rfl |>.1, (hpost.2 rfl).2.2.2.1 rfl |>.2.1, (hpost.2 rfl).2.2.2.1 rfl |>.2.2.1⟩

example (ch ch' : Channel) (add : UInt32) (ok : Bool)
    (hpost : Channel.adjust.Post ch false add ok PUnit.unit ch' true) :
    Channel.Wf ch' ∧ ch.remoteWin.toNat + add.toNat ≤ sshMaxWindow ∧
      ch'.remoteWin.toNat = ch.remoteWin.toNat + add.toNat :=
  ⟨hpost.1, (hpost.2 rfl).2.2.2 rfl |>.1, (hpost.2 rfl).2.2.2 rfl |>.2.1⟩

-- All verified Millipede functions and state transitions expose sealed Hoare triples
example : True := by
  have _ := @Millipede.Examples.Ssh.Sftp.putU32.spec
  have _ := @Millipede.Examples.Ssh.Sftp.putU64.spec
  have _ := @Millipede.Examples.Ssh.Sftp.putSliceBounded.spec
  have _ := @Millipede.Examples.Ssh.Sftp.putSshBytes.spec
  have _ := @Millipede.Examples.Ssh.Sftp.putSftpHdr.spec
  have _ := @Millipede.Examples.Ssh.Sftp.takeU32BE.spec
  have _ := @Millipede.Examples.Ssh.Sftp.takeU64BE.spec
  have _ := @Millipede.Examples.Ssh.Sftp.parseSftpHdr.spec
  have _ := @Millipede.Examples.Ssh.Sftp.checkPath.spec
  have _ := @Millipede.Examples.Ssh.Sftp.HandleTable.reset.spec
  have _ := @Millipede.Examples.Ssh.Sftp.HandleTable.alloc.spec
  have _ := @Millipede.Examples.Ssh.Sftp.HandleTable.close.spec
  have _ := @Millipede.Examples.Ssh.Sftp.HandleTable.checkIo.spec
  have _ := @Millipede.Examples.Ssh.Sftp.Channel.openInit.spec
  have _ := @Millipede.Examples.Ssh.Sftp.Channel.confirmOpen.spec
  have _ := @Millipede.Examples.Ssh.Sftp.Channel.acceptSftp.spec
  have _ := @Millipede.Examples.Ssh.Sftp.Channel.consume.spec
  have _ := @Millipede.Examples.Ssh.Sftp.Channel.adjust.spec
  have _ := @Millipede.Examples.Ssh.Sftp.Channel.closeChan.spec
  trivial

end Millipede.Tests.SshSftp
