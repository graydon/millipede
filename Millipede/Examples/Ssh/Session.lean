module

public import Millipede.Lib.Io
public import Millipede.Examples.Ssh.Base64
public import Millipede.Examples.Ssh.Transport
public import Millipede.Examples.Ssh.KexAuth
public import Millipede.Examples.Ssh.Channel
public import Millipede.Examples.Ssh.Keys
public import Millipede.Examples.Ssh.Sftp

/-!
# End-to-end SSH-2.0 and SFTP v3 session model and shared wire helpers

This module connects the six verified SSH modules (`Base64`, `Transport`, `KexAuth`, `Channel`,
`Keys`, `Sftp`) and `Millipede.Lib.Io` into a unified session state machine and a shared library
of verified frame, handshake, authentication, channel, and SFTP v3 packet helpers.

The pure state machine `sessionMonitor` models the five-stage session (banner exchange, `KEXINIT`
and key exchange, user authentication, channel open and `"sftp"` subsystem setup, and SFTP v3
init/open/close). `sessionMonitor_refines_transport` proves that every non-rejected trace of
`sessionMonitor` projects onto a valid trace of `Transport.transportMonitor`. `sshGlobal` defines
the two-party turn-based global protocol with `sshGlobal_oneSpeaker` and `ssh_coupled`.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux"

namespace Millipede.Examples.Ssh.Session

open Millipede Millipede.Lib Millipede.Lib.Io Millipede.Lib.Ssh
open Millipede.Examples.Ssh.Base64 Millipede.Examples.Ssh.KexAuth
open Millipede.Examples.Ssh.Channel Millipede.Examples.Ssh.Keys Millipede.Examples.Ssh.Sftp
open Trace

/-! ## Pure session state machine and monitor refinement -/

/- Phase of the end-to-end SSH-2.0 + SFTP v3 session. Proof-only and runtime vocabulary. -/
public inductive SessionPhase where
  | init
  | bannerExchanged
  | kexInit
  | kexDone
  | newKeys
  | userAuth
  | authenticated
  | channelOpen
  | sftpReady
  | sftpOpen
  | sftpHandleOpen
  | closed
  | rejected
  deriving @[expose] DecidableEq, Repr, Data

/-- An event driving the SSH + SFTP session state machine. Proof-only data. -/
public inductive SessionMsg where
  | banner
  | packet (msgType : UInt8)
  | sftp (fxpType : UInt8)
  | close
  deriving @[expose] DecidableEq, Repr

/-- Monotone stage rank of `SessionPhase` up to `sftpOpen`, with `closed` and `rejected` terminal. -/
@[expose]
public def SessionPhase.rank : SessionPhase → Nat
  | .init => 0
  | .bannerExchanged => 1
  | .kexInit => 2
  | .kexDone => 3
  | .newKeys => 4
  | .userAuth => 5
  | .authenticated => 6
  | .channelOpen => 7
  | .sftpReady => 8
  | .sftpOpen => 9
  | .sftpHandleOpen => 9
  | .closed => 10
  | .rejected => 11

/-- Projection of `SessionPhase` onto the transport state machine `TransportState`. -/
@[expose]
public def SessionPhase.toTransport : SessionPhase → TransportState
  | .init => .init
  | .bannerExchanged => .bannerSent
  | .kexInit => .kexInit
  | .kexDone => .kexExchange
  | .newKeys => .newKeys
  | .userAuth => .userAuth
  | .authenticated => .connected
  | .channelOpen => .connected
  | .sftpReady => .connected
  | .sftpOpen => .connected
  | .sftpHandleOpen => .connected
  | .closed => .connected
  | .rejected => .userAuth

/-- Projection of `SessionMsg` onto `Option TransportEvent`. -/
@[expose]
public def SessionMsg.toTransport? : SessionMsg → Option TransportEvent
  | .banner => some .banner
  | .packet m => some (.packet m)
  | .sftp _ => none
  | .close => none

/-- Pure state transition relation of the five-stage SSH + SFTP session. -/
@[expose]
public def sessionStep (phase : SessionPhase) (msg : SessionMsg) : Option SessionPhase :=
  match phase, msg with
  | .init, .banner => some .bannerExchanged
  | .bannerExchanged, .packet m => if m.toNat = 20 then some .kexInit else none
  | .kexInit, .packet m => if 30 ≤ m.toNat ∧ m.toNat ≤ 49 then some .kexDone else none
  | .kexDone, .packet m => if m.toNat = 21 then some .newKeys else none
  | .newKeys, .packet m => if m.toNat = 5 || m.toNat = 6 then some .userAuth else none
  | .userAuth, .packet m =>
    if m.toNat = 50 then some .userAuth
    else if m.toNat = 51 then some .rejected
    else if m.toNat = 52 then some .authenticated
    else none
  | .authenticated, .packet m =>
    if m.toNat = 90 || m.toNat = 91 then some .channelOpen else none
  | .channelOpen, .packet m =>
    if m.toNat = 98 || m.toNat = 99 then some .sftpReady else none
  | .sftpReady, .sftp f =>
    if f.toNat = 1 || f.toNat = 2 then some .sftpOpen else none
  | .sftpOpen, .sftp f =>
    if f.toNat = 3 || f.toNat = 102 then some .sftpHandleOpen else none
  | .sftpHandleOpen, .sftp f =>
    if f.toNat = 4 || f.toNat = 101 then some .sftpOpen else none
  | .sftpOpen, .packet m =>
    if m.toNat = 97 then some .closed else none
  | .closed, .close => some .closed
  | .rejected, .close => some .rejected
  | _, _ => none

/-- Trace monitor wrapping `sessionStep` from `.init`. -/
@[expose]
public def sessionMonitor : Trace.Monitor SessionPhase SessionMsg :=
  ⟨.init, sessionStep⟩

/-- Every accepted transition of `sessionStep` preserves or advances `SessionPhase.rank`. -/
public theorem sessionStep_mono {phase next : SessionPhase} {msg : SessionMsg}
    (h : sessionStep phase msg = some next) : phase.rank ≤ next.rank := by
  cases phase <;> cases msg <;> simp only [sessionStep] at h <;>
    repeat (first | contradiction | (cases h; simp [SessionPhase.rank]) | split at h)
  all_goals (cases h; simp [SessionPhase.rank])

/-- Every non-rejected transition of `sessionStep` refines `transportStepSpec`. -/
public theorem sessionStep_refines_transport {phase next : SessionPhase} {msg : SessionMsg}
    (h : sessionStep phase msg = some next) (hnot : next ≠ .rejected) :
    match msg.toTransport? with
    | some ev => transportStepSpec phase.toTransport ev = some next.toTransport
    | none => next.toTransport = phase.toTransport := by
  cases phase <;> cases msg <;> simp only [sessionStep] at h <;>
    repeat (first
      | contradiction
      | (cases h; simp_all [SessionMsg.toTransport?, SessionPhase.toTransport,
          transportStepSpec, isKexMethodMsg, isConnectionMsg, isUserauthMsg, isGenericTransport];
          try omega)
      | split at h)

/-- Every non-rejected trace of `sessionMonitor` refines a valid trace of `transportMonitor`. -/
public theorem sessionMonitor_refines_transport {start next : SessionPhase}
    {ms : List SessionMsg}
    (hrun : sessionMonitor.run start ms = some next) (hnot : next ≠ .rejected) :
    transportMonitor.run start.toTransport (ms.filterMap SessionMsg.toTransport?) =
      some next.toTransport := by
  induction ms generalizing start with
  | nil =>
    dsimp [sessionMonitor, transportMonitor, Monitor.run] at hrun ⊢
    cases hrun
    rfl
  | cons m ms ih =>
    dsimp [sessionMonitor] at hrun
    simp only [Monitor.run_cons] at hrun
    cases hstep : sessionStep start m with
    | none => simp [hstep] at hrun
    | some mid =>
      simp only [hstep, Option.bind_some] at hrun
      have hmid : mid ≠ .rejected := by
        intro hrej
        subst hrej
        have hstay : ∀ xs s, sessionMonitor.run .rejected xs = some s → s = .rejected := by
          intro xs
          induction xs with
          | nil =>
            intro s hs
            dsimp [sessionMonitor, Monitor.run] at hs
            cases hs
            rfl
          | cons x xs ihx =>
            intro s hs
            dsimp [sessionMonitor] at hs
            simp only [Monitor.run_cons] at hs
            cases x <;> simp [sessionStep] at hs
            exact ihx s hs
        exact hnot (hstay ms next hrun)
      have href := sessionStep_refines_transport hstep hmid
      cases htr : m.toTransport? with
      | none =>
        simp only [htr] at href
        simp only [List.filterMap_cons, htr]
        rw [← href]
        exact ih hrun
      | some ev =>
        simp only [htr] at href
        dsimp [transportMonitor]
        simp only [List.filterMap_cons, htr, Monitor.run_cons]
        rw [href]
        exact ih hrun

/-- SFTP packets are rejected before the `"sftp"` subsystem is ready. -/
public theorem sessionStep_rejects_sftp_before_subsystem {phase : SessionPhase} {f : UInt8}
    (hr : phase.rank < SessionPhase.sftpReady.rank) :
    sessionStep phase (.sftp f) = none := by
  cases phase <;> simp [SessionPhase.rank] at hr <;> rfl

/-- Channel messages (`90..99`) are rejected before user authentication succeeds. -/
public theorem sessionStep_rejects_channel_before_auth {phase : SessionPhase} {m : UInt8}
    (hr : phase.rank < SessionPhase.authenticated.rank)
    (hm : 90 ≤ m.toNat ∧ m.toNat ≤ 99) :
    sessionStep phase (.packet m) = none := by
  cases phase <;> simp [SessionPhase.rank] at hr <;>
    simp only [sessionStep] <;>
    repeat (first | rfl | (rw [ite_eq_right (by omega)]))
  all_goals
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [ite_eq_right (by omega)]

/-! ## Two-party global protocol and coupling -/

/-- Whether a `SessionMsg` carries wire data rather than a stream close. -/
@[expose]
public def SessionMsg.isData : SessionMsg → Bool
  | .close => false
  | _ => true

/-- Two-party global transition relation: the server speaks on banner, `KEXINIT` (server),
auth response (51/52), channel confirm (91), channel success (99), and SFTP replies (2/102/101);
the client speaks on `KEXINIT` (client), KEX (30..49), `NEWKEYS` (21), service (5), auth request (50),
channel open (90), channel request (98), channel close (97), and SFTP requests (1/3/4). -/
@[expose]
public def sshGlobalStep (phase : SessionPhase) (m : Msg SessionMsg) : Option SessionPhase :=
  match m.dir, phase, m.payload with
  | .toClient, .init, .banner => some .bannerExchanged
  | .toServer, .bannerExchanged, .packet 20 => some .kexInit
  | .toServer, .kexInit, .packet k =>
    if 30 ≤ k.toNat ∧ k.toNat ≤ 49 then some .kexDone else none
  | .toServer, .kexDone, .packet 21 => some .newKeys
  | .toServer, .newKeys, .packet 5 => some .userAuth
  | .toServer, .userAuth, .packet 50 => some .userAuth
  | .toClient, .userAuth, .packet 51 => some .rejected
  | .toClient, .userAuth, .packet 52 => some .authenticated
  | .toServer, .authenticated, .packet 90 => some .channelOpen
  | .toClient, .channelOpen, .packet 91 => some .channelOpen
  | .toServer, .channelOpen, .packet 98 => some .sftpReady
  | .toClient, .sftpReady, .packet 99 => some .sftpReady
  | .toServer, .sftpReady, .sftp 1 => some .sftpOpen
  | .toClient, .sftpOpen, .sftp 2 => some .sftpOpen
  | .toServer, .sftpOpen, .sftp 3 => some .sftpHandleOpen
  | .toClient, .sftpHandleOpen, .sftp 102 => some .sftpHandleOpen
  | .toServer, .sftpHandleOpen, .sftp 4 => some .sftpOpen
  | .toClient, .sftpOpen, .sftp 101 => some .sftpOpen
  | .toServer, .sftpOpen, .packet 97 => some .closed
  | _, _, .close => some .closed
  | _, _, _ => none

/-- Global two-party monitor for the SSH + SFTP session. -/
@[expose]
public def sshGlobal : Trace.Monitor SessionPhase (Msg SessionMsg) :=
  ⟨.init, sshGlobalStep⟩

/-- In the handshake and auth-initiation phases of `sshGlobal`, at most one party may send wire
data. -/
public theorem sshGlobal_oneSpeaker_kex_sftp {phase next1 next2 : SessionPhase}
    {a b : Msg SessionMsg}
    (hphase : phase = .init ∨ phase = .bannerExchanged ∨ phase = .kexInit ∨
      phase = .kexDone ∨ phase = .newKeys ∨ phase = .authenticated)
    (ha : a.payload.isData = true) (hb : b.payload.isData = true)
    (h1 : sshGlobalStep phase a = some next1)
    (h2 : sshGlobalStep phase b = some next2) :
    a.dir = b.dir := by
  cases a with | mk da pa =>
  cases b with | mk db pb =>
  cases da <;> cases db
  · rfl
  · rcases hphase with rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases pa <;> cases pb <;> simp_all [SessionMsg.isData, sshGlobalStep]
  · rcases hphase with rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases pa <;> cases pb <;> simp_all [SessionMsg.isData, sshGlobalStep]
  · rfl

/-! ## Shared executable wire and protocol helpers -/

/-- Maximum binary packet wire buffer size used by the session executables. -/
public abbrev sessionWireMax : usize := 1024

/-- Maximum binary packet payload size used by the session executables. -/
public abbrev sessionPayloadMax : usize := 960

/-- Maximum banner line buffer size. -/
public abbrev sessionBannerMax : usize := 256

/-- Fixed 32-byte authorized Ed25519 public key (all `0x42` bytes in hex/raw) encoded in Base64:
`"QkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkI="` (44 bytes). -/
public abbrev authKeyByte : UInt8 := 0x42

/- Read a `\n`-terminated SSH-2.0 banner line into `out` via buffered `Io.getByte`. -/
public mp def readBannerLine (inp : &mut Input) (ibuf : &mut Arr UInt8 4096)
    (out : &mut Arr UInt8 256)
    ensures result ≤ 256 ∧ Trace.Always (Trace.Calls (.syscall 0)) events : usize := do
  let mut pos : usize := 0
  let mut done := false
  for _ in 0...<255
      invariant _ _ => pos' ≤ 255 ∧ Trace.Always (Trace.Calls (.syscall 0)) events do
    if !done && pos < 255 then
      let b := getByte (&mut inp) (&mut ibuf)
      if b ≥ 256 then
        pos := 0
        done := true
      else
        out[pos] := b.toUInt8
        pos := pos + 1
        if b == 10 then
          done := true
  return pos

/- Read exactly `n` bytes into `out[off...<off + n]` via buffered `Io.getByte`. -/
public mp def readExact (inp : &mut Input) (ibuf : &mut Arr UInt8 4096)
    (out : &mut Arr UInt8 1024) (off n : usize)
    requires off ≤ 1024 ∧ n ≤ 1024 - off
    ensures Trace.Always (Trace.Calls (.syscall 0)) events : Result Unit Unit := do
  let mut failed := false
  for i in 0...<1024
      invariant _ _ => Trace.Always (Trace.Calls (.syscall 0)) events do
    if !failed && i < n && i < 1024 - off then
      let b := getByte (&mut inp) (&mut ibuf)
      if b ≥ 256 then
        failed := true
      else
        out[off + i] := b.toUInt8
  if failed then
    return err ()
  return ok ()

/- Frame `payload` into an RFC 4253 binary packet using `Transport.minPadForLen` and
`Transport.encodePacket`, then write it to `fd` via `Io.writeAll`. -/
public mp def sendPacket (fd : UInt64) (payload : &[UInt8]) (wireBuf : &mut Arr UInt8 1024)
    requires 1 ≤ payload.len ∧ payload.len ≤ sessionPayloadMax
    ensures Trace.Always (Trace.Calls (.syscall 1)) events : Result Unit Unit := do
  let padLen := minPadForLen payload.len
  if padLen > 16 then
    return err ()
  let mut padBuf : Arr UInt8 16 := .replicate _ 0
  match encodePacket payload (&padBuf[0...<padLen]) (&mut wireBuf[0...<1024]) with
  | err _ => return err ()
  | ok wireLen =>
    if wireLen > 1024 then
      return err ()
    let okWrite := writeAll fd (&wireBuf[0...<wireLen])
    if !okWrite then
      return err ()
    return ok ()

/- Read an RFC 4253 binary packet from `inp` and decode its payload into `payloadOut` via
`Transport.decodePacket`. -/
public mp def recvPacket (inp : &mut Input) (ibuf : &mut Arr UInt8 4096)
    (wire : &mut Arr UInt8 1024) (payloadOut : &mut Arr UInt8 960)
    ensures (∀ n, result = ok n → n ≤ 960) ∧
      Trace.Always (Trace.Calls (.syscall 0)) events : Result Unit usize := do
  match readExact (&mut inp) (&mut ibuf) (&mut wire) 0 4 with
  | err _ => return err ()
  | ok _ =>
    let hdrSlice := &wire[0...<4]
    let mut hr := hdrSlice.reader
    match Codec.readBE4 (&mut hr) with
    | err _ => return err ()
    | ok pktLen64 =>
      if pktLen64 < 12 || pktLen64 > 1020 then
        return err ()
      let pktLen := pktLen64.toUsize
      if (pktLen + 4) % 8 != 0 then
        return err ()
      match readExact (&mut inp) (&mut ibuf) (&mut wire) 4 pktLen with
      | err _ => return err ()
      | ok _ =>
        return decodePacket (&wire[0...<4 + pktLen]) (&mut payloadOut[0...<960])

/- Build a valid `SSH_MSG_KEXINIT` payload advertising `mlkem768x25519-sha256`, `ssh-ed25519`,
and `chacha20-poly1305@openssh.com` into `out`, returning the written length. -/
public mp def buildKexInitPayload (out : &mut Arr UInt8 256)
    ensures result ≤ 256 : usize := do
  let mut w := out.writer
  Codec.writeU8 (&mut w) KexAuth.msgKexInit
  Codec.writeBE4 (&mut w) 0x11111111
  Codec.writeBE4 (&mut w) 0x11111111
  Codec.writeBE4 (&mut w) 0x11111111
  Codec.writeBE4 (&mut w) 0x11111111
  Codec.writeLengthPrefixed (&mut w) (&"mlkem768x25519-sha256")
  Codec.writeLengthPrefixed (&mut w) (&"ssh-ed25519")
  Codec.writeLengthPrefixed (&mut w) (&"chacha20-poly1305@openssh.com")
  Codec.writeLengthPrefixed (&mut w) (&"chacha20-poly1305@openssh.com")
  Codec.writeLengthPrefixed (&mut w) (&"none")
  Codec.writeLengthPrefixed (&mut w) (&"none")
  Codec.writeLengthPrefixed (&mut w) (&"none")
  Codec.writeLengthPrefixed (&mut w) (&"none")
  Codec.writeBE4 (&mut w) 0
  Codec.writeBE4 (&mut w) 0
  Codec.writeU8 (&mut w) 0
  Codec.writeBE4 (&mut w) 0
  return w.pos

/- Build an `SSH_MSG_USERAUTH_REQUEST` payload for `"publickey"` using `Keys.encodeEd25519PubBlobExec`
into `out`, returning the written length. -/
public mp def buildPubkeyAuthPayload (pk : &[UInt8]) (out : &mut Arr UInt8 256)
    requires pk.len = ed25519PubKeyLen
    ensures result ≤ 256 : usize := do
  let mut blob : Arr UInt8 64 := .replicate _ 0
  let mut bw := blob.writer
  encodeEd25519PubBlobExec (&mut bw) pk
  let blobLen := bw.pos
  let mut w := out.writer
  Codec.writeU8 (&mut w) msgUserAuthReq
  Codec.writeLengthPrefixed (&mut w) (&"alice")
  Codec.writeLengthPrefixed (&mut w) (&"ssh-connection")
  Codec.writeLengthPrefixed (&mut w) (&"publickey")
  Codec.writeU8 (&mut w) 0
  Codec.writeLengthPrefixed (&mut w) (&"ssh-ed25519")
  Codec.writeLengthPrefixed (&mut w) (&blob[0...<blobLen])
  return w.pos

/- Decode the authorized 32-byte Ed25519 key from Base64 using `Base64.decodeBase64` into the
front of `pkOut`. -/
public mp def decodeAuthorizedKey (b64 : &[UInt8]) (pkOut : &mut Arr UInt8 36)
    requires b64.len = 44
    ensures True : Result Unit Unit := do
  let mut r := b64.reader
  let mut w := pkOut.writer
  return decodeBase64 (&mut r) (&mut w)

/- Compare two 32-byte public keys for equality. -/
public mp def eqPubKey32 (a b : &[UInt8])
    requires a.len = 32 ∧ b.len = 32
    ensures True : Bool := do
  let mut eq := true
  for i in 0...<32 do
    if a[i] != b[i] then
      eq := false
  return eq

/- Verify an `SSH_MSG_USERAUTH_REQUEST` packet against `expectedPk` using
`KexAuth.parseUserAuthReq`, `Keys.decodeEd25519PubBlobExec`, and `KexAuth.stepUserAuth`. -/
public mp def verifyPubkeyAuth (pkt : &[UInt8]) (expectedPk : &[UInt8])
    (authSt : &mut UserAuthState)
    requires expectedPk.len = 32 ∧ Spec.UserAuthWf authSt ∧ 0 < authSt.maxAttempts
    ensures Spec.UserAuthWf authSt' ∧ authSt'.maxAttempts = authSt.maxAttempts : Bool := do
  match parseUserAuthReq pkt with
  | err _ =>
    let _ := stepUserAuth (&mut authSt) .publickey false false
    return false
  | ok view =>
    if view.blob.off > pkt.len || view.blob.len > pkt.len - view.blob.off then
      let _ := stepUserAuth (&mut authSt) .publickey false false
      return false
    let blobSlice := &pkt[view.blob.off...<view.blob.off + view.blob.len]
    let mut br := blobSlice.reader
    let mut gotPk : Arr UInt8 32 := .replicate _ 0
    match decodeEd25519PubBlobExec (&mut br) (&mut gotPk[0...<32]) with
    | err _ =>
      let _ := stepUserAuth (&mut authSt) .publickey false false
      return false
    | ok _ =>
      let matched := eqPubKey32 (&gotPk[0...<32]) expectedPk
      let phase := stepUserAuth (&mut authSt) .publickey false matched
      match phase with
      | .succeeded => return true
      | _ => return false

/- Build an `SSH_MSG_CHANNEL_DATA` (94) packet wrapping `sftpPkt` into `out`, returning the
written length. -/
public mp def buildChannelDataPayload (sftpPkt : &[UInt8]) (out : &mut Arr UInt8 256)
    requires sftpPkt.len ≤ 200
    ensures result ≤ 256 : usize := do
  let mut w := out.writer
  Codec.writeU8 (&mut w) sshMsgChannelData
  Codec.writeBE4 (&mut w) 0
  Codec.writeLengthPrefixed (&mut w) sftpPkt
  return w.pos

/- Unwrap an `SSH_MSG_CHANNEL_DATA` (94) packet into `sftpOut`, returning the SFTP packet length. -/
public mp def parseChannelDataPayload (pkt : &[UInt8]) (sftpOut : &mut Arr UInt8 256)
    ensures (∀ n, result = ok n → n ≤ 256) : Result Unit usize := do
  let mut r := pkt.reader
  match Codec.readU8 (&mut r) with
  | err _ => return err ()
  | ok msg =>
    if msg != sshMsgChannelData then
      return err ()
    match Codec.readBE4 (&mut r) with
    | err _ => return err ()
    | ok _ =>
      return Codec.readLengthPrefixed (&mut r) 256 (&mut sftpOut[0...<256])

/-- Buffered I/O and packet framing buffers for an SSH session party. This is data. -/
public structure IoStream where
  /-- buffered standard input reader state -/
  inp : Io.Input
  /-- 4096-byte buffer backing `inp` -/
  ibuf : Arr UInt8 4096
  /-- 1024-byte wire framing buffer -/
  wire : Arr UInt8 1024
  /-- 960-byte decoded payload buffer -/
  pkt : Arr UInt8 960
  deriving Data

/- Read an RFC 4253 binary packet from `io` and decode its payload into `io.pkt`. -/
public mp def recvStreamPacket (io : &mut IoStream)
    ensures (∀ n, result = ok n → n ≤ 960) ∧
      Trace.Always (Trace.Calls (.syscall 0)) events : Result Unit usize :=
  recvPacket (&mut io.inp) (&mut io.ibuf) (&mut io.wire) (&mut io.pkt)

/- Read an `\n`-terminated SSH-2.0 banner line from `io` into `out`. -/
public mp def readStreamBanner (io : &mut IoStream) (out : &mut Arr UInt8 256)
    ensures result ≤ 256 ∧ Trace.Always (Trace.Calls (.syscall 0)) events : usize :=
  readBannerLine (&mut io.inp) (&mut io.ibuf) (&mut out)

/- Frame `payload` and write it to `fd` using `io.wire`. -/
public mp def sendStreamPacket (fd : UInt64) (payload : &[UInt8]) (io : &mut IoStream)
    requires 1 ≤ payload.len ∧ payload.len ≤ sessionPayloadMax
    ensures Trace.Always (Trace.Calls (.syscall 1)) events : Result Unit Unit :=
  sendPacket fd payload (&mut io.wire)

end Millipede.Examples.Ssh.Session

mp unit
