module

public import Millipede.Examples.Ssh.Crypto
public import Millipede.Examples.Ssh.Session
public import Millipede.Examples.Ssh.UserAuthCrypto

/-!
# Shared SSH Wire Bundles and Packet Helpers

This module defines the shared wire-state bundles and packet helpers used by both the SSH server
and client reactors.

- `PacketPipe` groups the output file descriptor, buffered `IoStream`, and `CipherState`.
- `PacketSec` groups the guarded AEAD `CipherKeys` and secret plaintext wire staging buffer `ptSec`
  separately from long-term identity keys so both can be borrowed concurrently.
- `KeyFileScratch` groups the four scratch buffers required to parse OpenSSH Ed25519 key files.
- `sendPkt`, `recvPkt`, `recvAppPkt`, `sendChannelCtrlTo`, `sendWindowAdjust`,
  `unwrapSftpChannelData`, `decodeSftpSlot`, `closeQuietly`, zeroization routines, banner/KEXINIT
  helpers, and random cookie helpers unify shared server and client logic in one `mp unit`.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux"
set_option mp.constantTime true

namespace Millipede.Examples.Ssh.SshWire

open Millipede Millipede.Lib Millipede.Lib.Io Millipede.Lib.Sys Millipede.Lib.Ssh
open Millipede.Lib.Crypto
open Millipede.Examples.Ssh.Base64 Millipede.Examples.Ssh.KexAuth
open Millipede.Examples.Ssh.Channel Millipede.Examples.Ssh.Keys Millipede.Examples.Ssh.Sftp
open Millipede.Examples.Ssh.Crypto
open Millipede.Examples.Ssh.Session

/-- RFC 8308 `SSH_MSG_EXT_INFO` (7). -/
public abbrev sshMsgExtInfo : UInt8 :=
  7

/-- RFC 4254 §4 `SSH_MSG_GLOBAL_REQUEST` (80). -/
public abbrev sshMsgGlobalRequest : UInt8 :=
  80

/-- RFC 4254 §4 `SSH_MSG_REQUEST_FAILURE` (82). -/
public abbrev sshMsgRequestFailure : UInt8 :=
  82

/-- Wire length of `SSH_MSG_CHANNEL_WINDOW_ADJUST` (9 bytes). -/
public abbrev sessionWindowAdjustLen : usize :=
  9

/-- Public transport pipe bundling the output descriptor, buffered `IoStream`, and `CipherState`.
This is data. -/
public structure PacketPipe where
  /-- Output file descriptor (`stdoutFd` in stdio mode, connected or accepted socket in TCP mode). -/
  outFd : UInt64
  /-- Buffered input stream and packet framing buffers. -/
  io : IoStream
  /-- AEAD cipher state active after `NEWKEYS`. -/
  cipher : CipherState
  deriving Data

mp guard PacketPipe

/-- Guarded secret packet state keeping AEAD keys and plaintext staging separate from identity
keys so callers can borrow `PacketSec` alongside `&r.sec.hostSk` or `&r.sec.userSk`. This is data. -/
public structure PacketSec where
  /-- Four 32-byte AEAD and packet-length encryption keys. -/
  cipherKeys : CipherKeys
  /-- Secret plaintext wire staging buffer for AEAD seal and open. -/
  ptSec : Arr (Secret UInt8) sessionWireMax
  deriving Data

mp guard PacketSec

/-- Scratch buffers used when reading and decoding OpenSSH Ed25519 key files. This is data. -/
public structure KeyFileScratch where
  /-- 1024-byte raw file read scratch buffer. -/
  raw : Arr UInt8 1024
  /-- 1024-byte Base64 body extraction buffer. -/
  b64 : Arr UInt8 1024
  /-- 768-byte Base64-decoded binary key blob buffer. -/
  bin : Arr UInt8 768
  /-- 512-byte private key section scratch buffer. -/
  priv : Arr UInt8 512
  deriving Data

/-- Masking a `UInt64` with `0xFFFFFFFF` yields a value strictly below `2 ^ 32`.
Reduces the bitmask to `Nat.mod_lt`. -/
public theorem u64_land_ffff_lt (x : UInt64) : (x &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by
  have h : (x &&& 0xFFFFFFFF).toNat = x.toNat &&& (2 ^ 32 - 1) := by rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

/-- Taking `n % 2 ^ 32` before masking with `2 ^ 32 - 1` leaves the masked natural unchanged.
Rewrites both masks to modulo `2 ^ 32` and applies `Nat.mod_mod`. -/
public theorem land_ffff_mod (n : Nat) : n &&& 4294967295 = n % 4294967296 &&& 4294967295 := by
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    show (4294967296 : Nat) = 2 ^ 32 from rfl, Nat.mod_mod]

/-- `Trace.Always P [e]` reduces to `P e` on a singleton event list.
Splits both directions by membership in `[e]`. -/
@[grind =]
public theorem trace_always_singleton_eq (P : Event → Prop) (e : Event) :
    Trace.Always P [e] = P e := by
  apply propext
  refine ⟨fun h => h e (by simp), fun h x hx => ?_⟩
  simp at hx
  subst hx
  exact h

/-- `Trace.Calls name e` reduces to `e.call.name = name`.
Holds by `rfl`. -/
@[grind =]
public theorem trace_calls_eq (name : ExternName) (e : Event) :
    Trace.Calls name e = (e.call.name = name) :=
  rfl

/-- Any trace consisting solely of calls to syscall `n` satisfies `Trace.Always IsSyscallEvent`.
Applies `Trace.Always.mono` pointwise. -/
@[grind ->]
public theorem trace_always_isSyscall_of_calls (n : Nat) (w : List Event)
    (h : Trace.Always (Trace.Calls (.syscall n)) w) :
    Trace.Always IsSyscallEvent w :=
  Trace.Always.mono h fun _ he => Or.inl ⟨n, he⟩

/- Close a file descriptor, ignoring any close error. -/
public mp def closeQuietly (fd : UInt64)
  ensures Trace.Always (Trace.Calls (.syscall 3)) events : Unit := do
  match tryClose fd with
  | ok _ => return ()
  | err _ => return ()

/- Zeroize a 32-byte `Secret UInt8` buffer. -/
public mp def zeroizeSec32 (buf : &mut Arr (Secret UInt8) 32) : Unit := do
  for i in 0...<32 do
    buf[i] := 0

/- Zeroize 32 bytes at `off` in a `sessionWireMax` `Secret UInt8` buffer. -/
set_option mp.autoProve false in
mp def zeroizeSecretWire32At (buf : &mut Arr (Secret UInt8) sessionWireMax) (off : usize)
  requires off + 32 ≤ sessionWireMax : Unit := do
  for j in 0...<32 invariant _ _ => True do
    buf[off + j] := 0

mp prove zeroizeSecretWire32At by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [zeroizeSecretWire32At.Pre, sizeMax_eq]
  all_goals first | trivial | omega

/- Zeroize a `sessionWireMax` (`130 * 32 = 4160`) `Secret UInt8` wire buffer on close or error. -/
set_option mp.autoProve false in
public mp def zeroizeSecretWire (buf : &mut Arr (Secret UInt8) sessionWireMax)
  ensures True : Unit := do
  for c in 0...<130 invariant _ _ => True do
    let base : usize := c * 32
    zeroizeSecretWire32At (&mut buf) base

mp prove zeroizeSecretWire by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [zeroizeSecretWire.Pre, zeroizeSecretWire.Post, zeroizeSecretWire32At.Pre,
    sizeMax_eq]
  all_goals first | trivial | omega

/- Initialize `PacketSec` by clearing AEAD keys and plaintext staging bytes. -/
public mp def PacketSec.init (psec : &mut PacketSec) ensures True : Unit := do
  CipherKeys.init (&mut psec.cipherKeys)
  zeroizeSecretWire (&mut psec.ptSec)

/- Zeroize AEAD keys and plaintext staging bytes in `PacketSec`. -/
public mp def PacketSec.zeroize (psec : &mut PacketSec) ensures True : Unit := do
  CipherKeys.zeroize (&mut psec.cipherKeys)
  zeroizeSecretWire (&mut psec.ptSec)

/- Fill a 32-byte `Secret UInt8` key buffer with `val`. -/
public mp def fillSecretKey32 (val : UInt8) (out : &mut Arr (Secret UInt8) 32) : Unit := do
  for i in 0...<32 do
    out[i] := val

/- Copy banner bytes up to CR/LF/NUL (at most 253 bytes per RFC 4253 §4.2) into `dst`. -/
public mp def extractBannerId (src : &Arr UInt8 sessionBannerMax) (dst : &mut Arr UInt8 256)
  ensures result ≤ 256 : usize := do
  let mut len : usize := 0
  let mut done := false
  for i in 0...<253
      invariant _ _ => len' ≤ 253 do
    if !done then
      let b := src[i]
      if b == crByte then
        done := true
      else if b == lfByte then
        done := true
      else if b == 0 then
        done := true
      else
        if len < 253 then
          dst[len] := b
          len := len + 1
  return len

/- Copy `src` (`src.len ≤ 2048`) into `dst`. -/
public mp def copyU8Arr2048 (src : &[UInt8]) (dst : &mut Arr UInt8 2048) requires
  src.len ≤ 2048 ensures result ≤ 2048 : usize := do
  let mut i : usize := 0
  for idx in 0...<2048
      invariant _ _ => i' ≤ src.len do
    if idx < src.len then
      dst[idx] := src[idx]
      i := idx + 1
  return i

/- Copy `src` (`src.len ≤ 512`) into `dst`. -/
public mp def copyU8Arr512 (src : &[UInt8]) (dst : &mut Arr UInt8 512) requires
  src.len ≤ 512 ensures result ≤ 512 : usize := do
  let mut i : usize := 0
  for idx in 0...<512
      invariant _ _ => i' ≤ src.len do
    if idx < src.len then
      dst[idx] := src[idx]
      i := idx + 1
  return i

/- Check whether `hay` contains `needle` as a contiguous subslice. -/
public mp def sliceContains (hay needle : &[UInt8]) requires
  hay.len ≤ 4096 ∧ needle.len ≤ 64 ensures True : Bool := do
  if needle.len == 0 then
    return true
  if hay.len < needle.len then
    return false
  let mut found := false
  let limit := hay.len - needle.len + 1
  for i in 0...<4096 invariant _ _ => True do
    if !found && i < limit then
      if sliceEq (&hay[i...<i + needle.len]) needle then
        found := true
  return found

/- Check whether a `KEXINIT` payload advertises `tok` in its `kex_algorithms` namelist. -/
public mp def kexInitHasToken (pkt tok : &[UInt8]) requires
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
      if klen > 2048 || klen.toUsize > rem.len then
        return false
      return sliceContains (&rem[0...<klen.toUsize]) tok

/- Read `len` random bytes into `randBuf[0...<len]` via `getRandom`. -/
public mp def readRandomBytes (randBuf : &mut Arr UInt8 96) (len : usize) requires len ≤ 96
  ensures Trace.Always (Trace.Calls (.syscall 318)) events : Bool := do
  return getRandom (&mut randBuf[0...<len]) 0 == len.toInt64

/- Read 16 random bytes via `readRandomBytes` and unpack four 32-bit cookie words. -/
public mp def getRandomCookie (randBuf : &mut Arr UInt8 96) (c0 c1 c2 c3 : &mut UInt64)
  requires c0 < 4294967296 ∧ c1 < 4294967296 ∧ c2 < 4294967296 ∧ c3 < 4294967296
  ensures c0' < 4294967296 ∧ c1' < 4294967296 ∧ c2' < 4294967296 ∧ c3' < 4294967296 ∧
    Trace.Always (Trace.Calls (.syscall 318)) events :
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

/- Send a framed SSH packet over `pipe` using the AEAD keys and staging buffer in `psec`. -/
public mp def sendPkt (payload : &[UInt8]) (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  requires 1 ≤ payload.len ∧ payload.len ≤ sessionPayloadMax ensures
  pipe'.outFd = pipe.outFd ∧ pipe'.cipher.active = pipe.cipher.active ∧
  pipe'.cipher.epoch = pipe.cipher.epoch ∧
  (pipe.cipher.active = true → pipe.cipher.sendSeq.toNat ≤ pipe'.cipher.sendSeq.toNat) ∧
  psec'.cipherKeys = psec.cipherKeys ∧
  Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : Result Unit Unit := do
  return sendStreamPacket pipe.outFd payload (&mut pipe.io) (&mut pipe.cipher)
    (&psec.cipherKeys) (&mut psec.ptSec)

/- Receive a framed SSH packet from `pipe` using the AEAD keys and staging buffer in `psec`. -/
public mp def recvPkt (pipe : &mut PacketPipe) (psec : &mut PacketSec) ensures
  pipe'.outFd = pipe.outFd ∧ pipe'.cipher.active = pipe.cipher.active ∧
  pipe'.cipher.epoch = pipe.cipher.epoch ∧
  (pipe.cipher.active = true → pipe.cipher.recvSeq.toNat ≤ pipe'.cipher.recvSeq.toNat) ∧
  psec'.cipherKeys = psec.cipherKeys ∧
  (∀ n, result = ok n → n ≤ sessionPayloadMax) ∧
  Trace.Always (Trace.Calls (.syscall sysReadNr)) events : Result Unit usize := do
  return recvStreamPacket (&mut pipe.io) (&mut pipe.cipher) (&psec.cipherKeys) (&mut psec.ptSec)

/- Parse the `want_reply` byte of an `SSH_MSG_GLOBAL_REQUEST` (80) packet. -/
private mp def parseGlobalReqWantReply (pkt : &[UInt8]) (n : usize)
  requires 1 ≤ n ∧ n ≤ pkt.len ensures True : Bool := do
  if n < 6 then
    return false
  let s := &pkt[1...<n]
  let mut r := s.reader
  match Codec.readBE4 (&mut r) with
  | err _ => return false
  | ok nameLen64 =>
    if nameLen64 > 256 then
      return false
    let wrOff := 5 + nameLen64.toUsize
    if wrOff ≥ n then
      return false
    return pkt[wrOff] != 0

/- Receive the next application-level SSH packet post-`NEWKEYS`: skips `SSH_MSG_IGNORE` (2),
`SSH_MSG_DEBUG` (4), `SSH_MSG_EXT_INFO` (7), and `SSH_MSG_CHANNEL_WINDOW_ADJUST` (93), and
replies `SSH_MSG_REQUEST_FAILURE` (82) to `SSH_MSG_GLOBAL_REQUEST` (80) when `want_reply != 0`. -/
public mp def recvAppPkt (pipe : &mut PacketPipe) (psec : &mut PacketSec) ensures
  pipe'.outFd = pipe.outFd ∧ pipe'.cipher.active = pipe.cipher.active ∧
  pipe'.cipher.epoch = pipe.cipher.epoch ∧
  psec'.cipherKeys = psec.cipherKeys ∧
  (∀ n, result = ok n → 1 ≤ n ∧ n ≤ sessionPayloadMax) ∧
  Trace.Always IsSyscallEvent events : Result Unit usize := do
  let mut done := false
  let mut failed := false
  let mut outLen : usize := 0
  for _ in 0...<32
      invariant _ _ =>
        pipe'.outFd = pipe.outFd ∧ pipe'.cipher.active = pipe.cipher.active ∧
        pipe'.cipher.epoch = pipe.cipher.epoch ∧ psec'.cipherKeys = psec.cipherKeys ∧
        (done' = true → 1 ≤ outLen' ∧ outLen' ≤ sessionPayloadMax) ∧
        Trace.Always IsSyscallEvent events do
    if !done && !failed then
      match recvPkt (&mut pipe) (&mut psec) with
      | err _ => failed := true
      | ok n =>
        if n < 1 || n > sessionPayloadMax then
          failed := true
        else if pipe.cipher.active then
          let msg := pipe.io.pkt[0]
          if msg == sshMsgIgnore || msg == sshMsgDebug || msg == sshMsgExtInfo ||
              msg == sshMsgChannelWindowAdjust then
            let _ := 0
          else if msg == sshMsgGlobalRequest then
            if parseGlobalReqWantReply (&pipe.io.pkt) n then
              let mut failPkt : Arr UInt8 1 := .replicate _ 0
              failPkt[0] := sshMsgRequestFailure
              match sendPkt (&failPkt[0...<1]) (&mut pipe) (&mut psec) with
              | ok _ => let _ := 0
              | err _ => failed := true
          else
            outLen := n
            done := true
        else
          outLen := n
          done := true
  if done && !failed then
    return ok outLen
  return err ()

/- Encode and send a 5-byte channel control message (`CHANNEL_SUCCESS`, `CHANNEL_FAILURE`,
`CHANNEL_EOF`, or `CHANNEL_CLOSE`) addressed to `recipientId`. -/
public mp def sendChannelCtrlTo (msgType : UInt8) (recipientId : UInt32)
  (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  ensures pipe'.outFd = pipe.outFd ∧ pipe'.cipher.active = pipe.cipher.active ∧
  pipe'.cipher.epoch = pipe.cipher.epoch ∧
  psec'.cipherKeys = psec.cipherKeys ∧
  Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : Result Unit Unit := do
  let mut buf : Arr UInt8 sessionChannelCtrlLen := .replicate _ 0
  encodeChannelCtrlTo msgType recipientId (&mut buf)
  return sendPkt (&buf[0...<sessionChannelCtrlLen]) (&mut pipe) (&mut psec)

/- Encode and send a 5-byte channel control message on channel 0. -/
public mp def sendChannelCtrl (msgType : UInt8) (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  ensures pipe'.outFd = pipe.outFd ∧ pipe'.cipher.active = pipe.cipher.active ∧
  pipe'.cipher.epoch = pipe.cipher.epoch ∧
  psec'.cipherKeys = psec.cipherKeys ∧
  Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : Result Unit Unit := do
  return sendChannelCtrlTo msgType 0 (&mut pipe) (&mut psec)

/- Encode and send `SSH_MSG_CHANNEL_WINDOW_ADJUST` (93) to `recipientId`. -/
public mp def sendWindowAdjust (recipientId bytesToAdd : UInt32)
  (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  ensures pipe'.outFd = pipe.outFd ∧ pipe'.cipher.active = pipe.cipher.active ∧
  pipe'.cipher.epoch = pipe.cipher.epoch ∧
  psec'.cipherKeys = psec.cipherKeys ∧
  Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : Result Unit Unit := do
  let mut buf : Arr UInt8 sessionWindowAdjustLen := .replicate _ 0
  let mut w := buf.writer
  Codec.writeU8 (&mut w) sshMsgChannelWindowAdjust
  Codec.writeBE4 (&mut w) recipientId.toUInt64
  Codec.writeBE4 (&mut w) bytesToAdd.toUInt64
  return sendPkt (&buf[0...<sessionWindowAdjustLen]) (&mut pipe) (&mut psec)

/- Unwrap an SFTP packet from an `SSH_MSG_CHANNEL_DATA` payload into `sftpBuf`, returning its
byte length. -/
public mp def unwrapSftpChannelData (pkt : &[UInt8]) (sftpBuf : &mut Arr UInt8 1024)
  ensures (∀ sl, result = ok sl → sftpHdrLen ≤ sl ∧ sl ≤ 1024) : Result Unit usize := do
  let sl := try? parseChannelDataSlice pkt 1024 (&mut sftpBuf[0...<1024])
  if sl < sftpHdrLen || sl > 1024 then
    return err ()
  return ok sl

/- Decode a 4-byte SFTP handle slot from an SFTP request or `FXP_HANDLE` reply body. -/
public mp def decodeSftpSlot (body : &[UInt8]) : Result Unit UInt64 := do
  let mut sr := body.reader
  let _ := try? Codec.readBE4 (&mut sr)
  return Codec.readBE4 (&mut sr)

/- Load an OpenSSH Ed25519 keypair from `path` using `ks`, moving the secret seed into
`Secret UInt8` storage and scrubbing the temporary buffer. -/
set_option maxRecDepth 2048 in
public mp def loadOpenSshKeySec (path : &[UInt8]) (ks : &mut KeyFileScratch)
  (skOut : &mut Arr (Secret UInt8) 32) (pkOut : &mut Arr UInt8 32)
  requires path.len ≤ 255 ensures Trace.Always Args.ReadsFile events : Result Unit Unit := do
  let mut skTmp : Arr UInt8 32 := .replicate _ 0
  try? loadOpenSshEd25519Key path (&mut ks.raw) (&mut ks.b64) (&mut ks.bin) (&mut ks.priv)
    (&mut skTmp) (&mut pkOut)
  for i in 0...<32 do
    skOut[i] := skTmp[i]
    skTmp[i] := 0
  return ok ()

end Millipede.Examples.Ssh.SshWire

mp unit
