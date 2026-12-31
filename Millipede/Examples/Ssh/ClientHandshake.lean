module

public import Millipede.Examples.Ssh.ClientTypes

/-!
# SSH Client Handshake: Banner, KEX, NEWKEYS, and User Authentication

This module implements the client-side pre-channel protocol stages: version banner exchange,
`KEXINIT` negotiation (`mlkem768x25519-sha256` with OpenSSH `strict-kex`), hybrid KEX key
derivation and Ed25519 host-key verification, `NEWKEYS` cipher activation,
`SERVICE_REQUEST`/`SERVICE_ACCEPT`, and session-bound Ed25519 public-key user authentication.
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

attribute [local grind =] Trace.always_append Trace.always_cons
attribute [local grind .] Trace.always_nil

/- Stage 1: exchange SSH-2.0 banners, record `V_S` and `V_C`, and step transport. -/
public mp def clientStageBanner (r : &mut ClientRoot)
  requires r.transport.state = .init ∧ ClientTranscriptWf r.tr ensures
  ClientTranscriptWf r'.tr ∧ ClientFrame r r' ∧
  Trace.Always IsSyscallEvent events ∧
  (result = ok () → r'.transport.state = .bannerSent) : Result Unit Unit := do
  try? sessionReadBanner (&mut r.pipe.io) (&mut r.scratch.bufA)
  r.tr.vsLen := extractBannerId (&r.scratch.bufA) (&mut r.tr.vsBuf)
  try? sessionSendBanner r.pipe.outFd false (&mut r.scratch.bufB)
  r.tr.vcLen := extractBannerId (&r.scratch.bufB) (&mut r.tr.vcBuf)
  let _ := try? stepSession (&mut r.transport) true 0
  match r.transport.state with
  | .bannerSent => return ok ()
  | _ => return err ()

/- Receive server `KEXINIT` (up to 2048 B for OpenSSH `sshd`), send client `KEXINIT` with random
cookie, record `I_S`/`I_C`, and negotiate algorithms (including `strict-kex` and
`first_kex_packet_follows`). -/
public mp def clientExchangeKexInit (r : &mut ClientRoot) requires
  r.transport.state = .bannerSent ∧ r.pipe.cipher.active = false ∧ ClientTranscriptWf r.tr ensures
  ClientKexFrame r r' ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧
  Trace.Always IsSyscallEvent events ∧
  (result = ok () → r'.transport.state = .kexInit) : Result Unit Unit := do
  let sLen := try? recvPkt (&mut r.pipe) (&mut r.pipeSec)
  if sLen < sessionKexInitMin then return err ()
  if sLen > 2048 then return err ()
  r.tr.isLen := copyU8Arr2048 (&r.pipe.io.pkt[0...<sLen]) (&mut r.tr.isBuf)
  let mut c0 : UInt64 := 0
  let mut c1 : UInt64 := 0
  let mut c2 : UInt64 := 0
  let mut c3 : UInt64 := 0
  try? getRandomCookie (&mut r.kex.randBuf) (&mut c0) (&mut c1) (&mut c2) (&mut c3)
  let cLen := buildKexInitPayloadParty false c0 c1 c2 c3 (&mut r.scratch.bufA)
  if cLen < sessionKexInitMin then return err ()
  if cLen > sessionBannerMax then return err ()
  r.tr.icLen := copyU8Arr512 (&r.scratch.bufA[0...<cLen]) (&mut r.tr.icBuf)
  try? sendPkt (&r.scratch.bufA[0...<cLen]) (&mut r.pipe) (&mut r.pipeSec)
  let nk := try? sessionNegotiateKex (&r.scratch.bufA[0...<cLen]) (&r.pipe.io.pkt[0...<sLen])
  let isStrict := kexInitHasToken (&r.pipe.io.pkt[0...<sLen]) (&"kex-strict-s-v00@openssh.com")
  if isStrict && r.pipe.cipher.recvSeq != 0 then
    return err ()
  r.tr.strictKex := isStrict
  r.tr.kexGuessOk := nk.guessOk
  let _ := try? stepSession (&mut r.transport) false KexAuth.msgKexInit
  match r.transport.state with
  | .kexInit => return ok ()
  | _ => return err ()

/- Skip one misguessed `first_kex_packet_follows` packet if `!kexGuessOk`. -/
public mp def clientSkipMisguessedKex (kexGuessOk : Bool) (pipe : &mut PacketPipe)
  (psec : &mut PacketSec) requires pipe.cipher.active = false ensures
  pipe'.cipher.active = false ∧ Trace.Always IsSyscallEvent events : Result Unit Unit := do
  if !kexGuessOk then
    match recvPkt (&mut pipe) (&mut psec) with
    | err _ => return err ()
    | ok _ => return ok ()
  else
    return ok ()

/- Run `mlkem768x25519-sha256` KEX exchange, verify host signature, and derive AEAD keys. -/
public mp def clientKexExchange (r : &mut ClientRoot) requires
  r.transport.state = .kexInit ∧ r.pipe.cipher.active = false ∧ ClientTranscriptWf r.tr ensures
  ClientKexFrame r r' ∧ r'.pipe.cipher.active = false ∧
  Trace.Always IsSyscallEvent events ∧
  (result = ok () → r'.transport.state = .kexExchange ∧
    HostKeyPin r'.tr.expectedHostPk.toList r'.tr.sessionId.toList) :
  Result Unit Unit := do
  try? clientSkipMisguessedKex r.tr.kexGuessOk (&mut r.pipe) (&mut r.pipeSec)
  if !readRandomBytes (&mut r.kex.randBuf) 96 then
    return err ()
  let mut dkBuf : Arr (Secret UInt8) 2400 := r.kex.dkPub
  let mut xSkBuf : Arr (Secret UInt8) 32 := .replicate _ 0
  let initLen := try? clientKexInit (&r.kex.randBuf) (&mut r.kex.ekBuf) (&mut dkBuf)
    (&mut xSkBuf) (&mut r.kex.qcBuf) (&mut r.kex.kexOutBuf)
  if initLen < 1 then return err ()
  if initLen > sessionPayloadMax then return err ()
  try? sendPkt (&r.kex.kexOutBuf[0...<initLen]) (&mut r.pipe) (&mut r.pipeSec)
  let _ := try? stepSession (&mut r.transport) false msgKexDhInit
  let rlen := try? recvPkt (&mut r.pipe) (&mut r.pipeSec)
  if rlen < 1 then return err ()
  if rlen > sessionPayloadMax then return err ()
  if r.pipe.io.pkt[0] != KexAuth.msgKexHybridReply then return err ()
  let mut trBuf : Arr (Secret UInt8) 6144 := r.kex.trPub
  let mut encSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut decSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut encLenSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut decLenSec : Arr (Secret UInt8) 32 := .replicate _ 0
  try? clientKexFinish (&r.tr.vcBuf[0...<r.tr.vcLen]) (&r.tr.vsBuf[0...<r.tr.vsLen])
    (&r.tr.icBuf[0...<r.tr.icLen]) (&r.tr.isBuf[0...<r.tr.isLen]) (&r.tr.expectedHostPk) (&dkBuf)
    (&xSkBuf) (&r.kex.qcBuf) (&r.pipe.io.pkt[0...<rlen]) (&mut r.kex.ctBuf) (&mut r.kex.qsBuf)
    (&mut trBuf) (&mut encSec) (&mut decSec) (&mut encLenSec) (&mut decLenSec)
    (&mut r.tr.sessionId)
  CipherKeys.install (&mut r.pipeSec.cipherKeys) (&encSec) (&decSec) (&encLenSec) (&decLenSec)
  zeroizeSec32 (&mut encSec)
  zeroizeSec32 (&mut decSec)
  zeroizeSec32 (&mut encLenSec)
  zeroizeSec32 (&mut decLenSec)
  match r.transport.state with
  | .kexExchange => return ok ()
  | _ => return err ()

/- Encode `SSH_MSG_SERVICE_REQUEST` for `"ssh-userauth"` into `bufB`. -/
public mp def clientEncodeServiceReqBuf (bufB : &mut Arr UInt8 sessionBannerMax) ensures
  result ≤ sessionBannerMax : usize := do
  let mut sw := bufB.writer
  Codec.writeU8 (&mut sw) msgServiceRequest
  Codec.writeLengthPrefixed (&mut sw) (&"ssh-userauth")
  return sw.pos

/- Check that `pkt[1...<slen]` is `"ssh-userauth"` for `SSH_MSG_SERVICE_ACCEPT`. -/
public mp def clientIsServiceAcceptUserauth (pkt : &[UInt8]) (slen : usize)
  requires 1 ≤ slen ∧ slen ≤ pkt.len ensures True : Bool := do
  if slen != sshServiceAcceptUserauthLen then return false
  if pkt[1] != 0 || pkt[2] != 0 || pkt[3] != 0 || pkt[4] != sshUserauthServiceLen.toUInt8 then
    return false
  let accSlice := &pkt[5...<slen]
  let mut ar := accSlice.reader
  return Codec.readerEq (&mut ar) (&"ssh-userauth")

/- Exchange `SSH_MSG_NEWKEYS` and install AEAD keys. -/
public mp def clientExchangeNewKeys (r : &mut ClientRoot) requires
  r.transport.state = .kexExchange ∧ r.pipe.cipher.active = false ∧ ClientTranscriptWf r.tr ensures
  ClientKexFrame r r' ∧ r'.tr.sessionId = r.tr.sessionId ∧
  Trace.Always IsSyscallEvent events ∧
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

/- Exchange `SSH_MSG_SERVICE_REQUEST` / `SSH_MSG_SERVICE_ACCEPT` (`"ssh-userauth"`) under AEAD. -/
public mp def clientExchangeServiceReq (r : &mut ClientRoot) requires
  r.transport.state = .newKeys ∧ r.pipe.cipher.active = true ∧ ClientTranscriptWf r.tr ensures
  ClientKexFrame r r' ∧ r'.tr.sessionId = r.tr.sessionId ∧
  Trace.Always IsSyscallEvent events ∧
  (result = ok () → r'.transport.state = .userAuth ∧ r'.pipe.cipher.active = true) :
  Result Unit Unit := do
  let reqLen := clientEncodeServiceReqBuf (&mut r.scratch.bufB)
  if reqLen < 5 || reqLen > sessionBannerMax then return err ()
  try? sendPkt (&r.scratch.bufB[0...<reqLen]) (&mut r.pipe) (&mut r.pipeSec)
  let slen := try? recvAppPkt (&mut r.pipe) (&mut r.pipeSec)
  if slen < 5 then return err ()
  if slen > sessionPayloadMax then return err ()
  if r.pipe.io.pkt[0] != msgServiceAccept then return err ()
  if !clientIsServiceAcceptUserauth (&r.pipe.io.pkt) slen then return err ()
  let _ := try? stepSession (&mut r.transport) false msgServiceRequest
  match r.transport.state with
  | .userAuth => return ok ()
  | _ => return err ()

/- Stage 2: exchange `KEXINIT`, run `mlkem768x25519-sha256` KEX, verify host signature,
install AEAD keys on `NEWKEYS`, and exchange `SSH_MSG_SERVICE_REQUEST` / `SSH_MSG_SERVICE_ACCEPT`
(`"ssh-userauth"`) under AEAD. -/
public mp def clientStageKex (r : &mut ClientRoot) requires
  r.transport.state = .bannerSent ∧ r.pipe.cipher.active = false ∧ ClientTranscriptWf r.tr ensures
  ClientKexFrame r r' ∧ Trace.Always IsSyscallEvent events ∧
  (result = ok () → r'.transport.state = .userAuth ∧ r'.pipe.cipher.active = true ∧
    HostKeyPin r'.tr.expectedHostPk.toList r'.tr.sessionId.toList) :
  Result Unit Unit := do
  try? clientExchangeKexInit (&mut r)
  try? clientKexExchange (&mut r)
  try? clientExchangeNewKeys (&mut r)
  return clientExchangeServiceReq (&mut r)

/-- RFC 4252 §5.4 `SSH_MSG_USERAUTH_BANNER` message code 53. -/
private abbrev msgUserauthBanner : UInt8 :=
  53

/- Await `SSH_MSG_USERAUTH_SUCCESS` (52), skipping optional `SSH_MSG_USERAUTH_BANNER` (53) and
`SSH_MSG_USERAUTH_PK_OK` (60) packets. -/
private mp def clientAwaitAuthSuccess (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  ensures pipe'.cipher.active = pipe.cipher.active ∧
    Trace.Always IsSyscallEvent events : Result Unit Unit := do
  let mut done := false
  let mut failed := false
  for _ in 0...<8
      invariant _ _ => pipe'.cipher.active = pipe.cipher.active ∧
        Trace.Always IsSyscallEvent events do
    if !done && !failed then
      match recvAppPkt (&mut pipe) (&mut psec) with
      | err _ => failed := true
      | ok n =>
        if n < 1 || n > sessionPayloadMax then
          failed := true
        else
          let msg := pipe.io.pkt[0]
          if msg == msgUserauthSuccess then
            done := true
          else if msg == msgUserauthBanner || msg == msgUserAuthPkOk then
            let _ := 0
          else
            failed := true
  if done && !failed then
    return ok ()
  return err ()

/- Stage 3: send session-bound Ed25519 `SSH_MSG_USERAUTH_REQUEST` for `user` and await
`SSH_MSG_USERAUTH_SUCCESS`. -/
public mp def clientStageAuth (user : &[UInt8]) (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (tr : &mut TransportSession) (sessionId : &Arr UInt8 32)
  (userSkSec : &Arr (Secret UInt8) 32) (userPk : &Arr UInt8 32)
  (signDataBuf : &mut Arr UInt8 512) (authOutBuf : &mut Arr UInt8 512)
  requires tr.state = .userAuth ∧ 1 ≤ user.len ∧ user.len ≤ 64 ensures
  pipe'.cipher.active = pipe.cipher.active ∧ Trace.Always IsSyscallEvent events ∧
  (result = ok () → tr'.state = .connected) : Result Unit Unit := do
  let mut sdSecBuf : Arr (Secret UInt8) 512 := signDataBuf
  let rlen := try? signPubkeyAuthPayloadFor user (&sessionId) (&userSkSec) (&userPk)
    (&mut signDataBuf) (&mut sdSecBuf) (&mut authOutBuf)
  if rlen == 0 || rlen > 512 then
    return err ()
  try? sendPkt (&authOutBuf[0...<rlen]) (&mut pipe) (&mut psec)
  try? clientAwaitAuthSuccess (&mut pipe) (&mut psec)
  let _ := try? stepSession (&mut tr) false msgUserauthSuccess
  match tr.state with
  | .connected => return ok ()
  | _ => return err ()

/- Run `.bannerExchanged` key-exchange step of the SSH/SFTP client reactor. -/
public mp def clientStepKex (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .bannerExchanged ensures
  ClientRoot.Inv r' ∧ ClientPreAuthFrame r r' ∧
  (r'.phase = .userAuth ∨ r'.phase = .rejected) ∧
  Trace.Always IsSyscallEvent events : Unit := do
  match clientStageKex (&mut r) with
  | err _ => clientFailReject (&mut r)
  | ok _ => r.phase := .userAuth

/- Inner helper for `.userAuth` stage. -/
public mp def clientStageAuthInner (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .userAuth ensures
  ClientUserAuthFrame r r' ∧ Trace.Always IsSyscallEvent events ∧
  (result = ok () → r'.transport.state = .connected) : Result Unit Unit := do
  let ulen := r.cfg.userNameLen.toUsize
  return clientStageAuth (&r.cfg.userName[0...<ulen]) (&mut r.pipe) (&mut r.pipeSec)
    (&mut r.transport) (&r.tr.sessionId) (&r.sec.userSk) (&r.tr.userPk)
    (&mut r.scratch.signDataBuf) (&mut r.scratch.authOutBuf)

/- Run `.userAuth` step of the SSH/SFTP client reactor. -/
public mp def clientStepUserAuth (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .userAuth ensures
  ClientRoot.Inv r' ∧ ClientPostKexFrame r r' ∧
  (r'.phase = .authenticated ∨ r'.phase = .rejected) ∧
  ClientUserAuthIoSafe r' events : Unit := do
  match clientStageAuthInner (&mut r) with
  | err _ => clientFailReject (&mut r)
  | ok _ => r.phase := .authenticated

end Millipede.Examples.Ssh.Client

mp unit
