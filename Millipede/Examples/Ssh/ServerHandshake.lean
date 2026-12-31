module

public import Millipede.Examples.Ssh.ServerTypes

/-!
# SSH Server Handshake: Banner, KEX, NEWKEYS, User Authentication, and Channel Open

This module implements the pre-channel server protocol stages: version banner exchange, `KEXINIT`
negotiation (`mlkem768x25519-sha256` with OpenSSH `strict-kex`), hybrid KEX key derivation,
`NEWKEYS` cipher activation, `SERVICE_REQUEST`/`SERVICE_ACCEPT`, full RFC 4252 userauth loop
(`"none"` rejection, unsigned `"publickey"` → `SSH_MSG_USERAUTH_PK_OK`, signed `"publickey"` →
`SSH_MSG_USERAUTH_SUCCESS`), and `SSH_MSG_CHANNEL_OPEN` parsing with remote channel ID tracking.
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

/- Stage 1: exchange SSH-2.0 banners, record `V_S` and `V_C`, and step transport. -/
public mp def serverStageBanner (r : &mut ServerRoot)
  requires r.transport.state = .init ∧ ServerTranscriptWf r.tr ensures
  ServerTranscriptWf r'.tr ∧ ServerPreNewKeysFrame r r' ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .bannerSent) : Result Unit Unit := do
  try? sessionSendBanner r.pipe.outFd true (&mut r.scratch.bufB)
  r.tr.vsLen := extractBannerId (&r.scratch.bufB) (&mut r.tr.vsBuf)
  try? sessionReadBanner (&mut r.pipe.io) (&mut r.scratch.bufA)
  r.tr.vcLen := extractBannerId (&r.scratch.bufA) (&mut r.tr.vcBuf)
  let _ := try? stepSession (&mut r.transport) true 0
  match r.transport.state with
  | .bannerSent => return ok ()
  | _ => return err ()

/- Send server `KEXINIT` with random cookie, receive client `KEXINIT` (up to 2048 B), record
`I_S`/`I_C`, and negotiate algorithms (including OpenSSH `strict-kex` and
`first_kex_packet_follows`). -/
public mp def serverExchangeKexInit (r : &mut ServerRoot) requires
  r.transport.state = .bannerSent ∧ r.pipe.cipher.active = false ∧
  ServerTranscriptWf r.tr ensures
  ServerTranscriptWf r'.tr ∧ ServerPreNewKeysFrame r r' ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .kexInit) : Result Unit Unit := do
  let mut c0 : UInt64 := 0
  let mut c1 : UInt64 := 0
  let mut c2 : UInt64 := 0
  let mut c3 : UInt64 := 0
  try? getRandomCookie (&mut r.kex.randBuf) (&mut c0) (&mut c1) (&mut c2) (&mut c3)
  let sLen := buildKexInitPayloadParty true c0 c1 c2 c3 (&mut r.scratch.bufA)
  if sLen < sessionKexInitMin then return err ()
  if sLen > sessionBannerMax then return err ()
  r.tr.isLen := copyU8Arr512 (&r.scratch.bufA[0...<sLen]) (&mut r.tr.isBuf)
  try? sendPkt (&r.scratch.bufA[0...<sLen]) (&mut r.pipe) (&mut r.pipeSec)
  let cLen := try? recvPkt (&mut r.pipe) (&mut r.pipeSec)
  if cLen < sessionKexInitMin then return err ()
  if cLen > 2048 then return err ()
  if r.pipe.io.pkt[0] != KexAuth.msgKexInit then return err ()
  r.tr.icLen := copyU8Arr2048 (&r.pipe.io.pkt[0...<cLen]) (&mut r.tr.icBuf)
  let nk := try? sessionNegotiateKex (&r.pipe.io.pkt[0...<cLen]) (&r.scratch.bufA[0...<sLen])
  let isStrict := kexInitHasToken (&r.pipe.io.pkt[0...<cLen]) (&"kex-strict-c-v00@openssh.com")
  if isStrict && r.pipe.cipher.recvSeq != 0 then return err ()
  r.tr.kexGuessOk := nk.guessOk
  r.tr.strictKex := isStrict
  let _ := try? stepSession (&mut r.transport) false KexAuth.msgKexInit
  match r.transport.state with
  | .kexInit => return ok ()
  | _ => return err ()

/- Copy first 64 bytes of `randBuf` into `rand64`. -/
public mp def copyRand64 (randBuf : &Arr UInt8 96) (rand64 : &mut Arr UInt8 64) : Unit := do
  for i in 0...<64 do
    rand64[i] := randBuf[i]

/- Receive `KEXDH_INIT` (skipping one misguessed packet first if `!r.tr.kexGuessOk`). -/
public mp def serverRecvKexDhInit (r : &mut ServerRoot) requires
  r.pipe.cipher.active = false ensures
  ServerPreNewKeysFrame r r' ∧ r'.tr = r.tr ∧
  (∀ n, result = ok n → n ≤ sessionPayloadMax) ∧
  Trace.Always PreAuthFsSafe events : Result Unit usize := do
  if !r.tr.kexGuessOk then
    let _ := try? recvPkt (&mut r.pipe) (&mut r.pipeSec)
    return recvPkt (&mut r.pipe) (&mut r.pipeSec)
  else
    return recvPkt (&mut r.pipe) (&mut r.pipeSec)

/- Run `mlkem768x25519-sha256` KEX exchange and derive directional AEAD + length-encryption keys. -/
public mp def serverKexExchange (r : &mut ServerRoot) requires
  r.transport.state = .kexInit ∧ r.pipe.cipher.active = false ∧
  ServerTranscriptWf r.tr ensures
  ServerTranscriptLensEq r.tr r'.tr ∧ ServerPreNewKeysFrame r r' ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .kexExchange) : Result Unit Unit := do
  let klen := try? serverRecvKexDhInit (&mut r)
  if klen < 1 then return err ()
  if klen > sessionPayloadMax then return err ()
  if r.pipe.io.pkt[0] != msgKexDhInit then return err ()
  let _ := try? stepSession (&mut r.transport) false msgKexDhInit
  if !readRandomBytes (&mut r.kex.randBuf) 64 then
    return err ()
  let mut rand64 : Arr UInt8 64 := .replicate _ 0
  copyRand64 (&r.kex.randBuf) (&mut rand64)
  let mut trBuf : Arr (Secret UInt8) 6144 := r.kex.trPub
  let mut encSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut decSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut encLenSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut decLenSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let rlen := try? serverKexRespond (&r.tr.vcBuf[0...<r.tr.vcLen]) (&r.tr.vsBuf[0...<r.tr.vsLen])
    (&r.tr.icBuf[0...<r.tr.icLen]) (&r.tr.isBuf[0...<r.tr.isLen]) (&r.sec.hostSk) (&r.cfg.hostPk)
    (&r.pipe.io.pkt[0...<klen]) (&rand64) (&mut r.kex.ekBuf) (&mut r.kex.ctBuf) (&mut r.kex.qcBuf)
    (&mut r.kex.qsBuf) (&mut trBuf) (&mut r.kex.kexOutBuf)
    (&mut encSec) (&mut decSec) (&mut encLenSec) (&mut decLenSec) (&mut r.tr.sessionId)
  if rlen < 1 || rlen > sessionPayloadMax then
    zeroizeSec32 (&mut encSec)
    zeroizeSec32 (&mut decSec)
    zeroizeSec32 (&mut encLenSec)
    zeroizeSec32 (&mut decLenSec)
    return err ()
  match sendPkt (&r.kex.kexOutBuf[0...<rlen]) (&mut r.pipe) (&mut r.pipeSec) with
  | err _ =>
    zeroizeSec32 (&mut encSec)
    zeroizeSec32 (&mut decSec)
    zeroizeSec32 (&mut encLenSec)
    zeroizeSec32 (&mut decLenSec)
    return err ()
  | ok _ =>
    CipherKeys.install (&mut r.pipeSec.cipherKeys) (&encSec) (&decSec) (&encLenSec) (&decLenSec)
    zeroizeSec32 (&mut encSec)
    zeroizeSec32 (&mut decSec)
    zeroizeSec32 (&mut encLenSec)
    zeroizeSec32 (&mut decLenSec)
    match r.transport.state with
    | .kexExchange => return ok ()
    | _ => return err ()

/- Send server `SSH_MSG_NEWKEYS` immediately after `KEX_HYBRID_REPLY`, receive client
`SSH_MSG_NEWKEYS` (strictly disallowing `IGNORE`/`DEBUG` before `NEWKEYS`), and install AEAD
keys with sequence numbers reset to 0. -/
public mp def serverExchangeNewKeys (r : &mut ServerRoot) requires
  r.transport.state = .kexExchange ∧ r.pipe.cipher.active = false ∧
  ServerTranscriptWf r.tr ensures
  ServerTranscriptLensEq r.tr r'.tr ∧ ServerHandshakeFrame r r' ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .newKeys ∧ r'.pipe.cipher.active = true) :
  Result Unit Unit := do
  r.scratch.bufB[0] := msgNewKeys
  try? sendPkt (&r.scratch.bufB[0...<1]) (&mut r.pipe) (&mut r.pipeSec)
  let nlen := try? recvPkt (&mut r.pipe) (&mut r.pipeSec)
  if nlen < 1 then return err ()
  if nlen > sessionPayloadMax then return err ()
  if r.pipe.io.pkt[0] != msgNewKeys then return err ()
  let _ := try? stepSession (&mut r.transport) false msgNewKeys
  try? CipherState.install (&mut r.pipe.cipher)
  match r.transport.state with
  | .newKeys => return ok ()
  | _ => return err ()

/- Encode `SSH_MSG_SERVICE_ACCEPT` for `"ssh-userauth"` into `bufB`. -/
public mp def encodeServiceAcceptBuf (bufB : &mut Arr UInt8 sessionBannerMax) ensures
  result ≤ sessionBannerMax : usize := do
  let mut aw := bufB.writer
  Codec.writeU8 (&mut aw) msgServiceAccept
  Codec.writeLengthPrefixed (&mut aw) (&"ssh-userauth")
  return aw.pos

/- Check that `pkt[1...<slen]` is the length-prefixed string `"ssh-userauth"`. -/
public mp def isServiceReqUserauth (pkt : &[UInt8]) (slen : usize)
  (bufA : &mut Arr UInt8 256) requires 1 ≤ slen ∧ slen ≤ pkt.len ensures True : Bool := do
  let srSlice := &pkt[1...<slen]
  let mut sr := srSlice.reader
  match Codec.readLengthPrefixed (&mut sr) 64 (&mut bufA[0...<64]) with
  | err _ => return false
  | ok svcLen =>
    if svcLen != sshUserauthServiceLen then return false
    let svcSlice := &bufA[0...<sshUserauthServiceLen]
    let mut svcr := svcSlice.reader
    return Codec.readerEq (&mut svcr) (&"ssh-userauth")

/- Exchange `SSH_MSG_SERVICE_REQUEST` / `SSH_MSG_SERVICE_ACCEPT` (`"ssh-userauth"`) under AEAD. -/
public mp def serverExchangeServiceReq (r : &mut ServerRoot) requires
  r.transport.state = .newKeys ∧ r.pipe.cipher.active = true ∧
  ServerTranscriptWf r.tr ensures
  ServerTranscriptLensEq r.tr r'.tr ∧ ServerHandshakeFrame r r' ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .userAuth ∧ r'.pipe.cipher.active = true) :
  Result Unit Unit := do
  let slen := try? recvAppPkt (&mut r.pipe) (&mut r.pipeSec)
  if slen < 1 then return err ()
  if slen > sessionPayloadMax then return err ()
  if r.pipe.io.pkt[0] != msgServiceRequest then return err ()
  if !isServiceReqUserauth (&r.pipe.io.pkt) slen (&mut r.scratch.bufA) then return err ()
  let _ := try? stepSession (&mut r.transport) false msgServiceRequest
  let alen := encodeServiceAcceptBuf (&mut r.scratch.bufB)
  if alen < 1 || alen > sessionBannerMax then return err ()
  try? sendPkt (&r.scratch.bufB[0...<alen]) (&mut r.pipe) (&mut r.pipeSec)
  match r.transport.state with
  | .userAuth => return ok ()
  | _ => return err ()

/- Stage 2: exchange `KEXINIT`, run `mlkem768x25519-sha256` KEX, install AEAD keys on `NEWKEYS`,
and exchange `SSH_MSG_SERVICE_REQUEST` / `SSH_MSG_SERVICE_ACCEPT` (`"ssh-userauth"`) under AEAD. -/
public mp def serverStageKex (r : &mut ServerRoot) requires
  r.transport.state = .bannerSent ∧ r.pipe.cipher.active = false ∧
  ServerTranscriptWf r.tr ensures
  ServerTranscriptWf r'.tr ∧ ServerHandshakeFrame r r' ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .userAuth ∧ r'.pipe.cipher.active = true) :
  Result Unit Unit := do
  try? serverExchangeKexInit (&mut r)
  try? serverKexExchange (&mut r)
  try? serverExchangeNewKeys (&mut r)
  return serverExchangeServiceReq (&mut r)

/- Encode `SSH_MSG_USERAUTH_FAILURE` into `bufB`. -/
public mp def encodeAuthFailureBuf (bufB : &mut Arr UInt8 sessionBannerMax) ensures
  result ≤ sessionBannerMax : usize := do
  let mut fw := bufB.writer
  encodeUserAuthFailure (&"publickey") false (&mut fw)
  return fw.pos

/- Send `SSH_MSG_USERAUTH_FAILURE` on rejected authentication. -/
public mp def serverSendAuthFailure (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (bufB : &mut Arr UInt8 sessionBannerMax) ensures
  pipe'.cipher.active = pipe.cipher.active ∧ pipe'.cipher.epoch = pipe.cipher.epoch ∧
  Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : Result Unit Unit := do
  let flen := encodeAuthFailureBuf (&mut bufB)
  if flen < 1 then
    return ok ()
  if flen > sessionBannerMax then
    return ok ()
  try? sendPkt (&bufB[0...<flen]) (&mut pipe) (&mut psec)
  return ok ()

/- Send `SSH_MSG_USERAUTH_PK_OK` (60) for `ssh-ed25519` and `expectedUserPk`. -/
public mp def serverSendAuthPkOk (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (expectedUserPk : &Arr UInt8 32) (bufB : &mut Arr UInt8 sessionBannerMax) ensures
  pipe'.cipher.active = pipe.cipher.active ∧ pipe'.cipher.epoch = pipe.cipher.epoch ∧
  Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : Result Unit Unit := do
  let pkOkLen := encodeUserAuthPkOk (&expectedUserPk) (&mut bufB)
  if pkOkLen < 1 || pkOkLen > sessionBannerMax then
    return err ()
  try? sendPkt (&bufB[0...<pkOkLen]) (&mut pipe) (&mut psec)
  return ok ()

/- Send `SSH_MSG_USERAUTH_SUCCESS` and advance `tr`. -/
public mp def serverSendAuthSuccess (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (tr : &mut TransportSession) (bufB : &mut Arr UInt8 sessionBannerMax)
  requires tr.state = .userAuth ensures
  pipe'.cipher.active = pipe.cipher.active ∧ pipe'.cipher.epoch = pipe.cipher.epoch ∧
  Trace.Always (Trace.Calls (.syscall sysWriteNr)) events ∧
  (result = ok () → tr'.state = .connected) : Result Unit Unit := do
  bufB[0] := msgUserauthSuccess
  try? sendPkt (&bufB[0...<1]) (&mut pipe) (&mut psec)
  let _ := try? stepSession (&mut tr) false msgUserauthSuccess
  match tr.state with
  | .connected => return ok ()
  | _ => return err ()

/-- Preserved user-authentication state and cipher metadata across `serverStageAuth`. -/
@[expose, grind =]
public def ServerAuthStepOk (auth auth' : UserAuthState) (pipe pipe' : PacketPipe) : Prop :=
  Spec.UserAuthWf auth' ∧ auth'.maxAttempts = auth.maxAttempts ∧
  pipe.cipher.SameMeta pipe'.cipher

/-- Outcome relation for `serverStageAuth`, which either stays in `.userAuth` (`ok false`) or
reaches `.connected` with verified `AuthBinding` (`ok true`). -/
@[expose, grind =]
public def ServerAuthOutcome (tr' : TransportSession) (auth' : UserAuthState)
    (expectedUserPk sessionId : Vector UInt8 32) (result : Result Unit Bool) : Prop :=
  (result = ok false → tr'.state = .userAuth ∧ auth'.phase ≠ .succeeded) ∧
  (result = ok true → auth'.phase = .succeeded ∧ tr'.state = .connected ∧
    AuthBinding expectedUserPk.toList sessionId.toList)

/- Stage 3: process one RFC 4252 `SSH_MSG_USERAUTH_REQUEST` step. Returns `ok true` on verified
Ed25519 public-key authentication (`USERAUTH_SUCCESS` sent), `ok false` to remain in `.userAuth`
(after sending `USERAUTH_PK_OK` or `USERAUTH_FAILURE`), or `err ()` on fatal failure or exhausted
attempts. -/
public mp def serverStageAuth (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (tr : &mut TransportSession) (auth : &mut UserAuthState)
  (sessionId expectedUserPk : &Arr UInt8 32)
  (signDataBuf : &mut Arr UInt8 512) (bufB : &mut Arr UInt8 sessionBannerMax) requires
  tr.state = .userAuth ∧ Spec.UserAuthWf auth ∧ 0 < auth.maxAttempts ∧
  auth.phase ≠ .succeeded ensures
  ServerAuthStepOk auth auth' pipe pipe' ∧
  ServerAuthOutcome tr' auth' expectedUserPk sessionId result ∧
  Trace.Always PreAuthFsSafe events :
  Result Unit Bool := do
  let n := try? recvAppPkt (&mut pipe) (&mut psec)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  let phase := processUserAuthCrypto (&sessionId) (&pipe.io.pkt[0...<n]) (&expectedUserPk)
    (&mut signDataBuf) (&mut auth)
  match phase with
  | .succeeded =>
    try? serverSendAuthSuccess (&mut pipe) (&mut psec) (&mut tr) (&mut bufB)
    return ok true
  | .pkOk =>
    try? serverSendAuthPkOk (&mut pipe) (&mut psec) (&expectedUserPk) (&mut bufB)
    return ok false
  | .ready =>
    try? serverSendAuthFailure (&mut pipe) (&mut psec) (&mut bufB)
    return ok false
  | .failed =>
    try? serverSendAuthFailure (&mut pipe) (&mut psec) (&mut bufB)
    return err ()

/- Check that `pkt[5...<12]` equals `"session"`. -/
private mp def isSessionChannelType (pkt : &[UInt8]) requires 12 ≤ pkt.len ensures True : Bool := do
  return KexAuth.ctEqBytes (&pkt[5...<12]) (&"session") != 0

/- Parse `SSH_MSG_CHANNEL_OPEN` for `"session"`, extracting `(remoteId, remoteWin, remoteMaxPkt)`. -/
private mp def parseChannelOpenSession (pkt : &[UInt8])
  (remoteIdOut remoteWinOut remoteMaxPktOut : &mut UInt32) ensures True : Result Unit Unit := do
  if pkt.len < 24 then
    return err ()
  if pkt[0] != sshMsgChannelOpen then
    return err ()
  let sHdr := &pkt[1...<5]
  let mut hr := sHdr.reader
  let typeLen := try? Codec.readBE4 (&mut hr)
  if typeLen != 7 then
    return err ()
  if !isSessionChannelType pkt then
    return err ()
  let s := &pkt[12...<24]
  let mut r := s.reader
  let senderChan := try? Codec.readBE4 (&mut r)
  let initWin := try? Codec.readBE4 (&mut r)
  let maxPkt := try? Codec.readBE4 (&mut r)
  if senderChan ≥ 4294967296 || initWin ≥ 4294967296 || maxPkt ≥ 4294967296 then
    return err ()
  remoteIdOut := senderChan.toUInt32
  remoteWinOut := initWin.toUInt32
  remoteMaxPktOut := maxPkt.toUInt32
  return ok ()

/- Encode `SSH_MSG_CHANNEL_OPEN_CONFIRMATION` addressed to `remoteId` into `conf`. -/
public mp def encodeChannelOpenConfirmTo (remoteId : UInt32)
  (conf : &mut Arr UInt8 sessionChannelOpenConfLen) ensures True : Unit := do
  let mut cw := conf.writer
  Codec.writeU8 (&mut cw) sshMsgChannelOpenConfirm
  Codec.writeBE4 (&mut cw) remoteId.toUInt64
  Codec.writeBE4 (&mut cw) 0
  Codec.writeBE4 (&mut cw) sessionChannelInitWin.toUInt64
  Codec.writeBE4 (&mut cw) sessionChannelMaxPkt.toUInt64

/- Encode `SSH_MSG_CHANNEL_OPEN_CONFIRMATION` on channel 0 into `conf`. -/
public mp def encodeChannelOpenConfirm (conf : &mut Arr UInt8 sessionChannelOpenConfLen) ensures
  True : Unit := do
  encodeChannelOpenConfirmTo 0 (&mut conf)

/- Stage 4a: receive `SSH_MSG_CHANNEL_OPEN` (`"session"`), store peer's `remoteId`, `remoteWin`,
and `maxPacket`, and send `SSH_MSG_CHANNEL_OPEN_CONFIRMATION`. -/
public mp def serverOpenChannel (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (ch : &mut Sftp.Channel)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ pipe'.cipher.active = pipe.cipher.active ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → ch'.phase.toNat = 1) :
  Result Unit Unit := do
  let n := try? recvAppPkt (&mut pipe) (&mut psec)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  let mut remoteId : UInt32 := 0
  let mut remoteWin : UInt32 := 0
  let mut remoteMaxPkt : UInt32 := 0
  try? parseChannelOpenSession (&pipe.io.pkt[0...<n]) (&mut remoteId) (&mut remoteWin)
    (&mut remoteMaxPkt)
  let effMaxPkt : UInt32 :=
    if remoteMaxPkt == 0 then 1
    else if remoteMaxPkt > sessionChannelMaxPkt then sessionChannelMaxPkt
    else remoteMaxPkt
  let mut okFlag := false
  let mut c := Sftp.Channel.openInit 0 sessionChannelInitWin sessionChannelMaxPkt (&mut okFlag)
  if !okFlag then
    return err ()
  Sftp.Channel.confirmOpen (&mut c) remoteId remoteWin effMaxPkt (&mut okFlag)
  if !okFlag then
    return err ()
  ch := c
  let mut conf : Arr UInt8 sessionChannelOpenConfLen := .replicate _ 0
  encodeChannelOpenConfirmTo remoteId (&mut conf)
  return sendPkt (&conf[0...<sessionChannelOpenConfLen]) (&mut pipe) (&mut psec)

/- Run `.bannerExchanged` KEX step of the SSH/SFTP server reactor. -/
public mp def serverStepKex (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .bannerExchanged ensures
  ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧
  (r'.phase = .userAuth ∨ r'.phase = .rejected) ∧
  Trace.Always PreAuthFsSafe events : Unit := do
  match serverStageKex (&mut r) with
  | err _ => serverFailReject (&mut r)
  | ok _ => r.phase := .userAuth

/-- Frame fields preserved during `.userAuth` authentication exchanges. -/
@[expose, grind =]
public def ServerAuthFrame (r r' : ServerRoot) : Prop :=
  ServerBaseWf r' ∧ r'.cfg = r.cfg ∧ r'.phase = .userAuth ∧
  r'.pty.proc.ptyOpen = false ∧ r'.pipe.cipher.active = true ∧
  r'.pipe.cipher.epoch = r.pipe.cipher.epoch ∧ r'.tr.sessionId = r.tr.sessionId

/- Inner helper for `.userAuth` stage. -/
public mp def serverStageAuthInner (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .userAuth ensures
  ServerAuthFrame r r' ∧
  ServerAuthOutcome r'.transport r'.auth r'.cfg.expectedUserPk r'.tr.sessionId result ∧
  Trace.Always PreAuthFsSafe events :
  Result Unit Bool := do
  return serverStageAuth (&mut r.pipe) (&mut r.pipeSec) (&mut r.transport) (&mut r.auth)
    (&r.tr.sessionId) (&r.cfg.expectedUserPk) (&mut r.scratch.signDataBuf) (&mut r.scratch.bufB)

/- Run `.userAuth` step of the SSH/SFTP server reactor. -/
public mp def serverStepUserAuth (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .userAuth ensures
  ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧
  (r'.phase = .userAuth ∨ r'.phase = .authenticated ∨ r'.phase = .rejected) ∧
  Trace.Always PreAuthFsSafe events : Unit := do
  match serverStageAuthInner (&mut r) with
  | err _ => serverFailReject (&mut r)
  | ok authed =>
    if authed then
      r.phase := .authenticated

/-- Frame fields preserved during `.authenticated` channel-open exchanges. -/
@[expose, grind =]
public def ServerChanOpenFrame (r r' : ServerRoot) : Prop :=
  ServerBaseWf r' ∧ r'.cfg = r.cfg ∧ r'.phase = .authenticated ∧
  r'.transport = r.transport ∧ r'.pipe.cipher.active = true ∧
  r'.auth = r.auth ∧ r'.tr.sessionId = r.tr.sessionId ∧ r'.pty.proc.ptyOpen = false

/- Inner helper for `.authenticated` channel open. -/
public mp def serverOpenChannelInner (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .authenticated ensures
  ServerChanOpenFrame r r' ∧ Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.chan.phase.toNat = 1) : Result Unit Unit := do
  return serverOpenChannel (&mut r.pipe) (&mut r.pipeSec) (&mut r.chan)

/- Run `.authenticated` channel open step of the SSH/SFTP server reactor. -/
public mp def serverStepAuthenticated (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .authenticated ensures
  ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧
  (r'.phase = .channelOpen ∨ r'.phase = .rejected) ∧
  Trace.Always PreAuthFsSafe events : Unit := do
  match serverOpenChannelInner (&mut r) with
  | err _ => serverFailReject (&mut r)
  | ok _ => r.phase := .channelOpen

end Millipede.Examples.Ssh.Server

mp unit
