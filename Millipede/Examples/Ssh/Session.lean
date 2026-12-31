module

public import Millipede.Examples.Ssh.AeadCipher
public import Millipede.Examples.Ssh.Base64
public import Millipede.Examples.Ssh.Channel
public import Millipede.Examples.Ssh.KexAuth
public import Millipede.Examples.Ssh.Keys
public import Millipede.Examples.Ssh.Sftp
public import Millipede.Examples.Ssh.Transport
public import Millipede.Lib.Args
public import Millipede.Lib.Io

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
open Millipede.Examples.Ssh.Crypto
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
  | shellActive
  | closed
  | rejected
  deriving @[expose]DecidableEq, Repr, Data

/-- Valid state transitions of `SessionPhase`. Allows single-step protocol moves, batched
handshake/channel stage moves used by the reactor, re-authentication, and initialization reset,
while forbidding skipping handshake or authentication stages. -/
public inductive SessionPhase.Step : SessionPhase → SessionPhase → Prop where
  /-- initialize or reset to `.init` -/
  | reset (s : SessionPhase) : Step s .init
  /-- protocol error or rejection from any phase -/
  | fail (s : SessionPhase) : Step s .rejected
  /-- exchange SSH-2.0 version banners -/
  | banner : Step .init .bannerExchanged
  /-- exchange `KEXINIT` -/
  | kexInit : Step .bannerExchanged .kexInit
  /-- complete key exchange -/
  | kexDone : Step .kexInit .kexDone
  /-- activate new keys -/
  | newKeys : Step .kexDone .newKeys
  /-- enter user authentication after `NEWKEYS` + service request -/
  | userAuth : Step .newKeys .userAuth
  /-- batched KEX + `NEWKEYS` + service request stage transition -/
  | kexStage : Step .bannerExchanged .userAuth
  /-- retry user authentication -/
  | authRetry : Step .userAuth .userAuth
  /-- user authentication rejected -/
  | authReject : Step .userAuth .rejected
  /-- user authentication succeeded -/
  | authSuccess : Step .userAuth .authenticated
  /-- open session channel -/
  | channelOpen : Step .authenticated .channelOpen
  /-- `"sftp"` subsystem ready -/
  | sftpReady : Step .channelOpen .sftpReady
  /-- `"pty-req"` or `"env"` channel request in `channelOpen` -/
  | ptyReq : Step .channelOpen .channelOpen
  /-- `"shell"` or `"exec"` channel active -/
  | shellActive : Step .channelOpen .shellActive
  /-- interactive shell/exec data loop in `shellActive` -/
  | shellLoop : Step .shellActive .shellActive
  /-- channel closed from interactive shell/exec -/
  | closeFromShell : Step .shellActive .closed
  /-- batched channel open + `"sftp"` subsystem stage transition -/
  | channelStage : Step .authenticated .sftpReady
  /-- batched channel open + PTY + `"shell"`/`"exec"` stage transition -/
  | shellStage : Step .authenticated .shellActive
  /-- SFTP `INIT` / `VERSION` completed -/
  | sftpOpen : Step .sftpReady .sftpOpen
  /-- SFTP request/response loop in `sftpOpen` -/
  | sftpLoop : Step .sftpOpen .sftpOpen
  /-- SFTP handle opened -/
  | sftpHandleOpen : Step .sftpOpen .sftpHandleOpen
  /-- SFTP handle closed -/
  | sftpHandleClose : Step .sftpHandleOpen .sftpOpen
  /-- channel closed from SFTP open -/
  | closeFromOpen : Step .sftpOpen .closed
  /-- channel closed from SFTP handle open -/
  | closeFromHandle : Step .sftpHandleOpen .closed
  /-- stay closed -/
  | stayClosed : Step .closed .closed
  /-- stay rejected -/
  | stayRejected : Step .rejected .rejected

mp guard SessionPhase step SessionPhase.Step

/-- An event driving the SSH + SFTP session state machine. Proof-only data. -/
public inductive SessionMsg where
  | banner
  | packet (msgType : UInt8)
  | sftp (fxpType : UInt8)
  | close
  deriving @[expose]DecidableEq, Repr

/-- Monotone stage rank of `SessionPhase` up to `sftpOpen`, with `closed` and `rejected` terminal. -/
public abbrev SessionPhase.rank : SessionPhase → Nat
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
  | .shellActive => 9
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
  | .shellActive => .connected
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
  | .bannerExchanged, .packet m => if m = KexAuth.msgKexInit then some .kexInit else none
  | .kexInit, .packet m =>
    if msgKexMin.toNat ≤ m.toNat ∧ m.toNat ≤ msgKexMax.toNat then some .kexDone else none
  | .kexDone, .packet m => if m = msgNewKeys then some .newKeys else none
  | .newKeys, .packet m =>
    if m = msgServiceRequest || m = msgServiceAccept then some .userAuth else none
  | .userAuth, .packet m =>
    if m = msgUserAuthReq then some .userAuth
    else if m = msgUserAuthFailure then some .rejected
    else if m = KexAuth.msgUserAuthSuccess then some .authenticated
    else none
  | .authenticated, .packet m =>
    if m = sshMsgChannelOpen || m = sshMsgChannelOpenConfirm then some .channelOpen else none
  | .channelOpen, .packet m =>
    if m = Sftp.sshMsgChannelRequest || m = sshMsgChannelSuccess then some .sftpReady else none
  | .sftpReady, .sftp f => if f = fxpInit || f = fxpVersion then some .sftpOpen else none
  | .sftpOpen, .sftp f => if f = fxpOpen || f = fxpHandle then some .sftpHandleOpen else none
  | .sftpHandleOpen, .sftp f => if f = fxpClose || f = fxpStatus then some .sftpOpen else none
  | .sftpOpen, .packet m => if m = sshMsgChannelClose then some .closed else none
  | .shellActive, .packet m =>
    if m = sshMsgChannelClose then some .closed
    else if m = sshMsgChannelData then some .shellActive
    else none
  | .closed, .close => some .closed
  | .rejected, .close => some .rejected
  | _, _ => none

/-- Trace monitor wrapping `sessionStep` from `.init`. -/
@[expose]
public def sessionMonitor : Trace.Monitor SessionPhase SessionMsg :=
  ⟨.init, sessionStep⟩

/-- Every accepted transition of `sessionStep` is a valid `SessionPhase.Step`. -/
public theorem sessionStep_implies_Step {phase next : SessionPhase} {msg : SessionMsg}
    (h : sessionStep phase msg = some next) : SessionPhase.Step phase next := by
  cases phase <;> cases msg <;> simp only [sessionStep] at h <;>
    repeat
      (first
        | contradiction
        | (cases h
           first | exact SessionPhase.Step.fail _ | constructor)
        | split at h)
  all_goals
    cases h
    first | exact SessionPhase.Step.fail _ | constructor

/-- Every accepted transition of `sessionStep` preserves or advances `SessionPhase.rank`.
Case-splits on `phase` and `msg`, simplifying each transition's rank inequality. -/
public theorem sessionStep_mono {phase next : SessionPhase} {msg : SessionMsg}
    (h : sessionStep phase msg = some next) : phase.rank ≤ next.rank := by
  cases phase <;> cases msg <;> simp only [sessionStep] at h <;>
    repeat
      (first
        | contradiction
        | (cases h
           simp [SessionPhase.rank])
        | split at h)
  all_goals
    cases h
    simp [SessionPhase.rank]

/-- Every non-rejected transition of `sessionStep` refines `transportStepSpec`. -/
public theorem sessionStep_refines_transport {phase next : SessionPhase} {msg : SessionMsg}
    (h : sessionStep phase msg = some next) (hnot : next ≠ .rejected) :
    match msg.toTransport? with
    | some ev => transportStepSpec phase.toTransport ev = some next.toTransport
    | none => next.toTransport = phase.toTransport := by
  cases phase <;> cases msg <;> simp only [sessionStep] at h <;>
    repeat
      (first
        | contradiction
        |
          (cases h;
           simp_all [SessionMsg.toTransport?, SessionPhase.toTransport, transportStepSpec,
             isKexMethodMsg, isConnectionMsg, isUserauthMsg, isGenericTransport,
             ← UInt8.toNat_inj, UInt8.toNat_ofNat,
             KexAuth.msgKexInit, msgKexMin, msgKexMax, msgNewKeys, msgServiceRequest,
             msgServiceAccept, msgUserAuthReq, msgUserAuthFailure, KexAuth.msgUserAuthSuccess,
             sshMsgChannelOpen, sshMsgChannelOpenConfirm, Sftp.sshMsgChannelRequest,
             sshMsgChannelSuccess, sshMsgChannelClose, sshMsgChannelData, fxpInit, fxpVersion, fxpOpen, fxpHandle,
             fxpClose, fxpStatus];
           try omega)
        | split at h)

/-- Every non-rejected trace of `sessionMonitor` refines a valid trace of `transportMonitor`. -/
public theorem sessionMonitor_refines_transport {start next : SessionPhase} {ms : List SessionMsg}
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
    (hr : phase.rank < SessionPhase.sftpReady.rank) : sessionStep phase (.sftp f) = none := by
  cases phase <;> simp [SessionPhase.rank] at hr <;> rfl

/-- Channel messages (`90..99`) are rejected before user authentication succeeds. -/
public theorem sessionStep_rejects_channel_before_auth {phase : SessionPhase} {m : UInt8}
    (hr : phase.rank < SessionPhase.authenticated.rank) (hm : 90 ≤ m.toNat ∧ m.toNat ≤ 99) :
    sessionStep phase (.packet m) = none := by
  cases phase <;> simp [SessionPhase.rank] at hr <;> simp only [sessionStep] <;>
    repeat
      (first
        | rfl
        | (rw [ite_eq_right (by omega)]))
  all_goals
    simp only [Bool.or_eq_true, decide_eq_true_eq, ← UInt8.toNat_inj, UInt8.toNat_ofNat,
      KexAuth.msgKexInit, msgKexMin, msgKexMax, msgNewKeys, msgServiceRequest, msgServiceAccept,
      msgUserAuthReq, msgUserAuthFailure, KexAuth.msgUserAuthSuccess]
    repeat (rw [ite_eq_right (by omega)])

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
  | .toServer, .bannerExchanged, .packet k =>
    if k = KexAuth.msgKexInit then some .kexInit else none
  | .toServer, .kexInit, .packet k =>
    if msgKexMin.toNat ≤ k.toNat ∧ k.toNat ≤ msgKexMax.toNat then some .kexDone else none
  | .toServer, .kexDone, .packet k => if k = msgNewKeys then some .newKeys else none
  | .toServer, .newKeys, .packet k => if k = msgServiceRequest then some .userAuth else none
  | .toServer, .userAuth, .packet k => if k = msgUserAuthReq then some .userAuth else none
  | .toClient, .userAuth, .packet k =>
    if k = msgUserAuthFailure then some .rejected
    else if k = KexAuth.msgUserAuthSuccess then some .authenticated
    else none
  | .toServer, .authenticated, .packet k =>
    if k = sshMsgChannelOpen then some .channelOpen else none
  | .toClient, .channelOpen, .packet k =>
    if k = sshMsgChannelOpenConfirm then some .channelOpen else none
  | .toServer, .channelOpen, .packet k =>
    if k = Sftp.sshMsgChannelRequest then some .sftpReady else none
  | .toClient, .sftpReady, .packet k => if k = sshMsgChannelSuccess then some .sftpReady else none
  | .toServer, .sftpReady, .sftp f => if f = fxpInit then some .sftpOpen else none
  | .toClient, .sftpOpen, .sftp f =>
    if f = fxpVersion || f = fxpStatus then some .sftpOpen else none
  | .toServer, .sftpOpen, .sftp f => if f = fxpOpen then some .sftpHandleOpen else none
  | .toClient, .sftpHandleOpen, .sftp f => if f = fxpHandle then some .sftpHandleOpen else none
  | .toServer, .sftpHandleOpen, .sftp f => if f = fxpClose then some .sftpOpen else none
  | .toServer, .sftpOpen, .packet k => if k = sshMsgChannelClose then some .closed else none
  | _, _, .close => some .closed
  | _, _, _ => none

/-- Global two-party monitor for the SSH + SFTP session. -/
@[expose]
public def sshGlobal : Trace.Monitor SessionPhase (Msg SessionMsg) :=
  ⟨.init, sshGlobalStep⟩

/-- Hypotheses that two data messages both step `sshGlobalStep` from `phase`.
This is a predicate. -/
public structure GlobalDataStepPair (phase next1 next2 : SessionPhase)
    (a b : Msg SessionMsg) : Prop where
  /-- Message `a` carries wire data. -/
  aData : a.payload.isData = true
  /-- Message `b` carries wire data. -/
  bData : b.payload.isData = true
  /-- Message `a` steps `sshGlobalStep` to `next1`. -/
  stepA : sshGlobalStep phase a = some next1
  /-- Message `b` steps `sshGlobalStep` to `next2`. -/
  stepB : sshGlobalStep phase b = some next2

/-- In the handshake and auth-initiation phases of `sshGlobal`, at most one party may send wire
data.
Splits on message directions and checks that opposing directions cannot both step. -/
public theorem sshGlobal_oneSpeaker_kex_sftp {phase next1 next2 : SessionPhase}
    {a b : Msg SessionMsg}
    (hphase :
      phase = .init ∨
        phase = .bannerExchanged ∨
        phase = .kexInit ∨ phase = .kexDone ∨ phase = .newKeys ∨ phase = .authenticated)
    (h : GlobalDataStepPair phase next1 next2 a b) :
    a.dir = b.dir := by
  have ha := h.aData
  have hb := h.bData
  have h1 := h.stepA
  have h2 := h.stepB
  cases a with
  | mk da pa =>
    cases b with
    | mk db pb =>
      cases da <;> cases db
      · rfl
      · rcases hphase with rfl | rfl | rfl | rfl | rfl | rfl <;> cases pa <;> cases pb <;>
          simp_all [SessionMsg.isData, sshGlobalStep]
      · rcases hphase with rfl | rfl | rfl | rfl | rfl | rfl <;> cases pa <;> cases pb <;>
          simp_all [SessionMsg.isData, sshGlobalStep]
      · rfl

/-! ## Level-2 SSH domain events (`SshEvent`) and full two-party coupling (`A5`) -/

/-- Validated relative path for jailed SFTP filesystem operations. This is proof-only data. -/
public structure RelPath where
  /-- Raw relative path bytes (NUL-free and `..`-free when validated). -/
  bytes : List UInt8
  deriving @[expose] DecidableEq, Repr

/-- Filesystem access mode for SFTP open events. This is proof-only data. -/
public inductive AccessMode where
  | readOnly
  | writeOnly
  | readWrite
  | dir
  deriving @[expose] DecidableEq, Repr

/-- Typed SSH/SFTP wire message decoded through `WireCodec`s. This is proof-only data. -/
public inductive SshWireMsg where
  | banner (b : BannerSpec)
  | kexInit (k : Spec.KexInitSpec)
  | kexReply (r : Spec.KexReplySpec)
  | sftp (p : SftpPacket)
  deriving @[expose] DecidableEq

/-- Decode a wire byte buffer into a typed `SshWireMsg` using the SSH `WireCodec`s. -/
@[expose]
public def SshWireMsg.decode (bs : List UInt8) : Option SshWireMsg :=
  match bannerCodec.parse bs with
  | some (b, []) => some (.banner b)
  | _ =>
    match Spec.kexInitCodec.parse bs with
    | some (k, []) => some (.kexInit k)
    | _ =>
      match Spec.kexReplyCodec.parse bs with
      | some (r, []) => some (.kexReply r)
      | _ =>
        match sftpCodec.parse bs with
        | some (p, []) => some (.sftp p)
        | _ => none

/-- Level-2 domain event projected from a raw extern `Event`. This is proof-only data. -/
public inductive SshEvent where
  | netSend (msg : Option SshWireMsg)
  | netRecv (msg : Option SshWireMsg)
  | fsOpenBeneath (dirFd : UInt64) (path : RelPath) (mode : AccessMode)
  | fsOpen (path : List UInt8) (mode : AccessMode)
  | fsRead (fd : UInt64) (bytes : List UInt8)
  | fsWrite (fd : UInt64) (bytes : List UInt8)
  | fsStat (path : RelPath)
  | fsMutate (op : String) (path : RelPath)
  | ptySpawn (cmd : List UInt8)
  | other (e : Event)
  deriving @[expose] DecidableEq

/-- Project a raw extern `Event` into a domain-level `SshEvent`. -/
@[expose]
public def SshEvent.ofEvent (e : Event) : SshEvent :=
  let decodeFirstU64 : List Nat → UInt64
    | w :: _ => UInt64.ofNat w
    | [] => 0
  let accessModeOfFlags (modeFlags : Nat) : AccessMode :=
    if modeFlags % 4 = 0 then .readOnly
    else if modeFlags % 4 = 1 then .writeOnly
    else .readWrite
  match e.call.name with
  | .syscall n =>
    if n == sysWriteNr then .netSend (SshWireMsg.decode e.call.bytesIn)
    else if n == sysReadNr then .netRecv (SshWireMsg.decode e.answer.bytesOut)
    else .other e
  | .cfn "mp_send" => .netSend (SshWireMsg.decode e.call.bytesIn)
  | .cfn "mp_recvfrom" => .netRecv (SshWireMsg.decode e.answer.bytesOut)
  | .cfn "mp_open_beneath" =>
    .fsOpenBeneath (decodeFirstU64 e.call.args) ⟨e.call.bytesIn⟩
      (accessModeOfFlags (e.call.args.getD 1 0))
  | .cfn "mp_open" =>
    .fsOpen e.call.bytesIn (accessModeOfFlags (e.call.args.getD 1 0))
  | .cfn "mp_pread" => .fsRead (decodeFirstU64 e.call.args) e.answer.bytesOut
  | .cfn "mp_getdents64" => .fsRead (decodeFirstU64 e.call.args) e.answer.bytesOut
  | .cfn "mp_pwrite" => .fsWrite (decodeFirstU64 e.call.args) e.call.bytesIn
  | .cfn "mp_lstat_path" => .fsStat ⟨e.call.bytesIn⟩
  | .cfn "mp_lstat_beneath" => .fsStat ⟨e.call.bytesIn⟩
  | .cfn "mp_mkdirat" => .fsMutate "mkdirat" ⟨e.call.bytesIn⟩
  | .cfn "mp_mkdir_beneath" => .fsMutate "mkdir_beneath" ⟨e.call.bytesIn⟩
  | .cfn "mp_unlinkat" => .fsMutate "unlinkat" ⟨e.call.bytesIn⟩
  | .cfn "mp_unlink_beneath" => .fsMutate "unlink_beneath" ⟨e.call.bytesIn⟩
  | .cfn "mp_renameat" => .fsMutate "renameat" ⟨e.call.bytesIn⟩
  | .cfn "mp_rename_beneath" => .fsMutate "rename_beneath" ⟨e.call.bytesIn⟩
  | .cfn "mp_exec_pty" => .ptySpawn e.call.bytesIn
  | _ => .other e

/-- Whether a Level-2 `SshEvent` is free of filesystem and PTY-spawn side effects. -/
@[expose]
public def SshEvent.isPreAuthFsSafe : SshEvent → Bool
  | .fsOpenBeneath _ _ _ | .fsOpen _ _ | .fsRead _ _ | .fsWrite _ _
  | .fsStat _ | .fsMutate _ _ => false
  | _ => true

/-- Turn-separated phases of the full SSH-2.0 + SFTP v3 global protocol (`sshGlobalFull`). -/
public inductive SshFullPhase where
  | init
  | bannerExchanged
  | kexInit
  | kexWaitReply
  | kexDone
  | newKeys
  | serviceWaitAccept
  | userAuth
  | userAuthWaitReply
  | authenticated
  | channelWaitConfirm
  | channelOpen
  | channelWaitSuccess
  | sftpReady
  | sftpWaitVersion
  | sftpOpen
  | sftpWaitHandle
  | sftpWaitData
  | sftpWaitAttrs
  | sftpWaitName
  | sftpWaitStatus
  | closed
  deriving @[expose] DecidableEq, Repr

/-- The unique speaker direction for data messages in each `SshFullPhase`. -/
@[expose]
public def SshFullPhase.speakerDir : SshFullPhase → Dir
  | .init | .kexWaitReply | .serviceWaitAccept | .userAuthWaitReply
  | .channelWaitConfirm | .channelWaitSuccess | .sftpWaitVersion
  | .sftpWaitHandle | .sftpWaitData | .sftpWaitAttrs | .sftpWaitName
  | .sftpWaitStatus => .toClient
  | _ => .toServer

/-- Turn-based global transition function for `sshGlobalFull` covering banner, KEX, service,
user-auth (with retries), channel setup, and full SFTP v3 request/response pairs. -/
@[expose]
public def sshGlobalFullStep (phase : SshFullPhase) (m : Msg SessionMsg) : Option SshFullPhase :=
  if m.payload = .close then some .closed
  else match phase with
  | .init =>
    if m.dir = .toClient ∧ m.payload = .banner then some .bannerExchanged else none
  | .bannerExchanged =>
    if m.dir = .toServer ∧ m.payload = .packet KexAuth.msgKexInit then some .kexInit else none
  | .kexInit =>
    match m.dir, m.payload with
    | .toServer, .packet k =>
      if msgKexMin.toNat ≤ k.toNat ∧ k.toNat ≤ msgKexMax.toNat then some .kexWaitReply else none
    | _, _ => none
  | .kexWaitReply =>
    if m.dir = .toClient ∧ m.payload = .packet KexAuth.msgKexHybridReply then some .kexDone else none
  | .kexDone =>
    if m.dir = .toServer ∧ m.payload = .packet Ssh.msgNewKeys then some .newKeys else none
  | .newKeys =>
    if m.dir = .toServer ∧ m.payload = .packet msgServiceRequest then some .serviceWaitAccept
    else none
  | .serviceWaitAccept =>
    if m.dir = .toClient ∧ m.payload = .packet msgServiceAccept then some .userAuth else none
  | .userAuth =>
    if m.dir = .toServer ∧ m.payload = .packet msgUserAuthReq then some .userAuthWaitReply else none
  | .userAuthWaitReply =>
    if m.dir = .toClient ∧ m.payload = .packet msgUserAuthFailure then some .userAuth
    else if m.dir = .toClient ∧ m.payload = .packet msgUserAuthSuccess then some .authenticated
    else none
  | .authenticated =>
    if m.dir = .toServer ∧ m.payload = .packet sshMsgChannelOpen then some .channelWaitConfirm
    else none
  | .channelWaitConfirm =>
    if m.dir = .toClient ∧ m.payload = .packet sshMsgChannelOpenConfirm then some .channelOpen
    else none
  | .channelOpen =>
    if m.dir = .toServer ∧ m.payload = .packet Sftp.sshMsgChannelRequest then some .channelWaitSuccess
    else none
  | .channelWaitSuccess =>
    if m.dir = .toClient ∧ m.payload = .packet sshMsgChannelSuccess then some .sftpReady else none
  | .sftpReady =>
    if m.dir = .toServer ∧ m.payload = .sftp fxpInit then some .sftpWaitVersion else none
  | .sftpWaitVersion =>
    if m.dir = .toClient ∧ m.payload = .sftp fxpVersion then some .sftpOpen else none
  | .sftpOpen =>
    if m.dir = .toServer ∧ (m.payload = .sftp fxpOpen ∨ m.payload = .sftp fxpOpendir) then
      some .sftpWaitHandle
    else if m.dir = .toServer ∧ m.payload = .sftp fxpRead then some .sftpWaitData
    else if m.dir = .toServer ∧ m.payload = .sftp fxpFstat then some .sftpWaitAttrs
    else if m.dir = .toServer ∧ (m.payload = .sftp fxpReaddir ∨ m.payload = .sftp fxpRealpath) then
      some .sftpWaitName
    else if m.dir = .toServer ∧ (m.payload = .sftp fxpClose ∨ m.payload = .sftp fxpWrite) then
      some .sftpWaitStatus
    else if m.dir = .toServer ∧ m.payload = .packet sshMsgChannelClose then some .closed
    else none
  | .sftpWaitHandle =>
    if m.dir = .toClient ∧ (m.payload = .sftp fxpHandle ∨ m.payload = .sftp fxpStatus) then
      some .sftpOpen
    else none
  | .sftpWaitData =>
    if m.dir = .toClient ∧ (m.payload = .sftp fxpData ∨ m.payload = .sftp fxpStatus) then
      some .sftpOpen
    else none
  | .sftpWaitAttrs =>
    if m.dir = .toClient ∧ (m.payload = .sftp fxpAttrs ∨ m.payload = .sftp fxpStatus) then
      some .sftpOpen
    else none
  | .sftpWaitName =>
    if m.dir = .toClient ∧ (m.payload = .sftp fxpName ∨ m.payload = .sftp fxpStatus) then
      some .sftpOpen
    else none
  | .sftpWaitStatus =>
    if m.dir = .toClient ∧ m.payload = .sftp fxpStatus then some .sftpOpen
    else none
  | .closed => none

/-- Full two-party global monitor for the SSH-2.0 + SFTP v3 session. -/
@[expose]
public def sshGlobalFull : Trace.Monitor SshFullPhase (Msg SessionMsg) :=
  ⟨.init, sshGlobalFullStep⟩

private theorem sshGlobalFullStep_dir {phase next : SshFullPhase} {m : Msg SessionMsg}
    (hd : m.payload.isData = true) (h : sshGlobalFullStep phase m = some next) :
    m.dir = phase.speakerDir := by
  have hnc : m.payload ≠ .close := fun hc => by simp [hc, SessionMsg.isData] at hd
  unfold sshGlobalFullStep at h
  simp only [hnc, ↓reduceIte] at h
  cases phase <;> simp only [SshFullPhase.speakerDir] <;>
    try (split at h <;> simp_all)
  · rcases m with ⟨d, p⟩
    cases d <;> cases p <;> simp_all
  · split at h
    · simp_all
    · split at h <;> simp_all
  · split at h
    · simp_all
    · split at h
      · simp_all
      · split at h
        · simp_all
        · split at h
          · simp_all
          · split at h
            · simp_all
            · split at h <;> simp_all

/-- In every state of `sshGlobalFull`, at most one party may send wire data. -/
public theorem sshGlobalFull_oneSpeaker : sshGlobalFull.OneSpeaker SessionMsg.isData := by
  intro phase a b _ _ ha hb h1 h2
  rw [sshGlobalFullStep_dir ha h1, sshGlobalFullStep_dir hb h2]

/-- After `.close`, `sshGlobalFull` stays `.closed` and accepts no wire data. -/
public theorem sshGlobalFull_endsFinal :
    sshGlobalFull.EndsFinal SessionMsg.isData (· = .closed) where
  enters _ m _ hnd hstep := by
    have hc : m.payload = .close := by
      cases hp : m.payload <;> simp_all [SessionMsg.isData]
    simp [sshGlobalFull, sshGlobalFullStep, hc] at hstep
    exact hstep.symm
  stays state m next hended hstep := by
    subst hended
    by_cases hc : m.payload = .close
    · simp [sshGlobalFull, sshGlobalFullStep, hc] at hstep
      exact ⟨hstep.symm, by simp [hc, SessionMsg.isData]⟩
    · simp [sshGlobalFull, sshGlobalFullStep, hc] at hstep

/-- Full two-party coupling theorem for `sshGlobalFull`: any server and client traces conforming
to their `Monitor.project` views over an in-order channel merge into a global transcript accepted
by `sshGlobalFull`. -/
public theorem sshGlobalFull_coupled (port : Event → Option (List (Port SessionMsg)))
    {server client : List Event}
    (conforms :
      (sshGlobalFull.project port .server).Accepts server ∧
        (sshGlobalFull.project port .client).Accepts client)
    (inOrder :
      InOrder (Monitor.dataOf SessionMsg.isData (Monitor.view port .server server))
        (Monitor.dataOf SessionMsg.isData (Monitor.view port .client client))) :
    ∃ merged,
      Merges merged (Monitor.dataOf SessionMsg.isData (Monitor.view port .server server))
          (Monitor.dataOf SessionMsg.isData (Monitor.view port .client client)) ∧
        sshGlobalFull.Accepts merged :=
  Monitor.project_coupled sshGlobalFull_oneSpeaker sshGlobalFull_endsFinal conforms inOrder

/-! ## Shared executable wire and protocol helpers -/

/-- Maximum binary packet wire buffer size used by the session executables. -/
public abbrev sessionWireMax : usize :=
  4160

/-- Maximum `packet_length` wire body size (`sessionWireMax - 4 - 16` for AEAD tag). -/
public abbrev sessionWireBodyMax : UInt64 :=
  4140

/-- Maximum binary packet payload size used by the session executables. -/
public abbrev sessionPayloadMax : usize :=
  4096

/-- Maximum banner line buffer size. -/
public abbrev sessionBannerMax : usize :=
  256

/-- Minimum `SSH_MSG_KEXINIT` payload length (1 message byte + 16 cookie bytes). -/
public abbrev sessionKexInitMin : usize :=
  17

/-- Buffered `Io.Input` buffer size. -/
public abbrev sessionIoBufMax : usize :=
  4096

/-- Initial SSH channel window size. -/
public abbrev sessionChannelInitWin : UInt32 :=
  65536

/-- Maximum SSH channel packet size (fits cleanly inside `sessionPayloadMax`). -/
public abbrev sessionChannelMaxPkt : UInt32 :=
  3584

/-- Wire length of `SSH_MSG_CHANNEL_OPEN_CONFIRMATION`. -/
public abbrev sessionChannelOpenConfLen : usize :=
  17

/-- Buffer size for encoding `SSH_MSG_CHANNEL_OPEN`. -/
public abbrev sessionChannelOpenLen : usize :=
  24

/-- Buffer size for encoding `SSH_MSG_CHANNEL_REQUEST`. -/
public abbrev sessionChannelReqMax : usize :=
  1024

/-- Wire length of `SSH_MSG_CHANNEL_CLOSE` and `SSH_MSG_CHANNEL_SUCCESS`. -/
public abbrev sessionChannelCtrlLen : usize :=
  5

/-- Maximum SFTP payload length wrapped in `buildChannelDataPayload`. -/
public abbrev sessionSftpDataMax : usize :=
  200

/-- Fixed 4-byte cookie word used in Stage 1 `SSH_MSG_KEXINIT`. -/
public abbrev sessionKexCookieWord : UInt64 :=
  0x11111111

/-- Maximum authentication attempts before `UserAuthState` transitions to `.failed`. -/
public abbrev sessionAuthMaxAttempts : UInt64 :=
  10

/-- Base64-encoded length of a 32-byte Ed25519 public key (`"QkJC...="`). -/
public abbrev sessionAuthKeyB64Len : usize :=
  44

/-- Fixed 32-byte authorized Ed25519 public key (all `0x42` bytes in hex/raw) encoded in Base64:
`"QkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkI="` (44 bytes). -/
public abbrev authKeyByte : UInt8 :=
  0x42

/-- Deterministic 32-byte host Ed25519 secret seed byte used when `--test-keys` is passed. -/
public abbrev testHostKeyByte : UInt8 :=
  0x31

/-- Byte length of the `"ssh-userauth"` service name string. -/
public abbrev sshUserauthServiceLen : usize :=
  12

/-- Byte length of the `"ssh-ed25519"` algorithm name string. -/
private abbrev sshEd25519AlgNameLen : usize :=
  11

/-- Byte length of the `"sftp"` subsystem name string. -/
public abbrev sftpSubsysNameLen : usize :=
  4

/-- SFTP v3 `SSH_FXP_LSTAT` (7). -/
public abbrev fxpLstat : UInt8 :=
  7

/-- SFTP v3 `SSH_FXP_STAT` (17). -/
public abbrev fxpStat : UInt8 :=
  17

/-- SFTP v3 `SSH_FXF_READ` (0x01). -/
public abbrev sftpFxfRead : UInt64 :=
  1

/-- SFTP v3 `SSH_FXF_WRITE` (0x02). -/
public abbrev sftpFxfWrite : UInt64 :=
  2

/-- SFTP v3 `SSH_FXF_CREAT` (0x08). -/
public abbrev sftpFxfCreat : UInt64 :=
  8

/-- SFTP v3 `SSH_FXF_TRUNC` (0x10). -/
public abbrev sftpFxfTrunc : UInt64 :=
  16

/-- Combined SFTP v3 `FXP_OPEN` pflags for write + create + truncate (`0x1A`). -/
public abbrev sftpFxfWriteCreatTrunc : UInt64 :=
  sftpFxfWrite ||| sftpFxfCreat ||| sftpFxfTrunc

/-- SFTP v3 attribute flags bitmask for size + permissions + acmodtime (`0x0D`). -/
public abbrev sftpAttrFlagsSizePermsTime : UInt64 :=
  (attrFlagSize ||| attrFlagPerms ||| attrFlagAcmodtime).toUInt64

/-- Wire body length of an `FXP_STATUS` reply with empty message and language tags. -/
public abbrev sftpStatusBodyLen : UInt64 :=
  17

/-- Wire body length of an `FXP_ATTRS` reply with size, permissions, and timestamps. -/
public abbrev sftpAttrsBodyLen : UInt64 :=
  29

/-- Wire body length of a 4-byte-handle `FXP_HANDLE` or single-handle command packet. -/
public abbrev sftpHandleBodyLen : UInt64 :=
  13

/-- Wire body length of an `FXP_READ` request with a 4-byte handle. -/
public abbrev sftpReadBodyLen : UInt64 :=
  25

/-- Base wire body length of an `FXP_OPEN` request before the path bytes. -/
public abbrev sftpOpenBaseBodyLen : usize :=
  17

/-- Base wire body length of an `FXP_WRITE` request before the data bytes. -/
public abbrev sftpWriteBaseBodyLen : usize :=
  25

/-- Base wire body length of `FXP_DATA` and single-path SFTP packets before payload bytes. -/
public abbrev sftpDataBaseBodyLen : usize :=
  9

/-- Low 32-bit mask for narrowing `UInt64` fields to SSH `uint32` wire values. -/
public abbrev u32Mask : UInt64 :=
  0xFFFFFFFF

/-- ASCII digit `'0'` (`0x30`). -/
public abbrev asciiZero : UInt8 :=
  0x30

/-- ASCII digit `'9'` (`0x39`). -/
public abbrev asciiNine : UInt8 :=
  0x39

/-- ASCII colon `':'` (`0x3a`). -/
private abbrev asciiColon : UInt8 :=
  0x3a

/-- Maximum valid TCP port number (`65535`). -/
private abbrev maxTcpPort : usize :=
  65535

/-- Exclusive upper bound on valid TCP port numbers (`65536`). -/
public abbrev tcpPortBound : UInt64 :=
  65536

/-- Server SSH-2.0 software banner body (`"millipedesshd1.0"`). -/
@[expose]
public def serverBannerBytes : List UInt8 :=
  [('m').toNat.toUInt8, ('i').toNat.toUInt8, ('l').toNat.toUInt8, ('l').toNat.toUInt8,
    ('i').toNat.toUInt8, ('p').toNat.toUInt8, ('e').toNat.toUInt8, ('d').toNat.toUInt8,
    ('e').toNat.toUInt8, ('s').toNat.toUInt8, ('s').toNat.toUInt8, ('h').toNat.toUInt8,
    ('d').toNat.toUInt8, ('1').toNat.toUInt8, ('.').toNat.toUInt8, ('0').toNat.toUInt8]

/-- Client SSH-2.0 software banner body (`"millipedesshc1.0"`). -/
@[expose]
public def clientBannerBytes : List UInt8 :=
  [('m').toNat.toUInt8, ('i').toNat.toUInt8, ('l').toNat.toUInt8, ('l').toNat.toUInt8,
    ('i').toNat.toUInt8, ('p').toNat.toUInt8, ('e').toNat.toUInt8, ('d').toNat.toUInt8,
    ('e').toNat.toUInt8, ('s').toNat.toUInt8, ('s').toNat.toUInt8, ('h').toNat.toUInt8,
    ('c').toNat.toUInt8, ('1').toNat.toUInt8, ('.').toNat.toUInt8, ('0').toNat.toUInt8]

/-- Well-formedness witness for `serverBannerBytes`. -/
public theorem serverBanner_wf :
    ∃ b : BannerSpec, b.Wf ∧ serverBannerBytes = bannerBodyBytes b := by
  refine ⟨⟨serverBannerBytes, none⟩, ?_, rfl⟩
  simp [serverBannerBytes, BannerSpec.Wf, bannerBodyBytes, isSoftwareByte, bannerBodyMax,
    asciiExclam, asciiTilde, asciiHyphen]

/-- Well-formedness witness for `clientBannerBytes`. -/
public theorem clientBanner_wf :
    ∃ b : BannerSpec, b.Wf ∧ clientBannerBytes = bannerBodyBytes b := by
  refine ⟨⟨clientBannerBytes, none⟩, ?_, rfl⟩
  simp [clientBannerBytes, BannerSpec.Wf, bannerBodyBytes, isSoftwareByte, bannerBodyMax,
    asciiExclam, asciiTilde, asciiHyphen]

/- Read a `\n`-terminated SSH-2.0 banner line into `out` via buffered `Io.getByte`. -/
public mp def readBannerLine (inp : &mut Input) (ibuf : &mut Arr UInt8 sessionIoBufMax)
  (out : &mut Arr UInt8 sessionBannerMax) ensures
  result ≤ sessionBannerMax ∧ Trace.Always (Trace.Calls (.syscall sysReadNr)) events : usize := do
  let mut pos : usize := 0
  let mut done := false
  for _ in 0...<bannerMaxLen
      invariant _ _ => pos' ≤ bannerMaxLen ∧ Trace.Always (Trace.Calls (.syscall sysReadNr)) events do
    if !done && pos < bannerMaxLen then
      let b := getByte (&mut inp) (&mut ibuf)
      if b ≥ sessionBannerMax.toUInt64 then
        pos := 0
        done := true
      else
        out[pos] := b.toUInt8
        pos := pos + 1
        if b == lfByte.toUInt64 then
          done := true
  return pos

/- Read exactly `n` bytes into `out[off...<off + n]` via buffered `Io.getByte`. -/
public mp def readExact (inp : &mut Input) (ibuf : &mut Arr UInt8 sessionIoBufMax)
  (out : &mut Arr UInt8 sessionWireMax) (off n : usize) requires
  off ≤ sessionWireMax ∧ n ≤ sessionWireMax - off ensures
  Trace.Always (Trace.Calls (.syscall sysReadNr)) events : Result Unit Unit := do
  let mut failed := false
  for i in 0...<sessionWireMax
      invariant _ _ => Trace.Always (Trace.Calls (.syscall sysReadNr)) events do
    if !failed && i < n && i < sessionWireMax - off then
      let b := getByte (&mut inp) (&mut ibuf)
      if b ≥ sessionBannerMax.toUInt64 then
        failed := true
      else
        out[off + i] := b.toUInt8
  if failed then
    return err ()
  return ok ()

/- Frame `payload` into an RFC 4253 binary packet using `Transport.minPadForLen` and
`Transport.encodePacket`, then write it to `fd` via `Io.writeAll`. -/
public mp def sendPacket (fd : UInt64) (payload : &[UInt8])
  (wireBuf : &mut Arr UInt8 sessionWireMax) requires
  1 ≤ payload.len ∧ payload.len ≤ sessionPayloadMax ensures
  Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : Result Unit Unit := do
  let padLen := minPadForLen payload.len
  if padLen > 16 then
    return err ()
  let mut padBuf : Arr UInt8 16 := .replicate _ 0
  let wireLen := try? encodePacket payload (&padBuf[0...<padLen])
    (&mut wireBuf[0...<sessionWireMax])
  if wireLen > sessionWireMax then
    return err ()
  let okWrite := writeAll fd (&wireBuf[0...<wireLen])
  if !okWrite then
    return err ()
  return ok ()

/- Read an RFC 4253 binary packet from `inp` and decode its payload into `payloadOut` via
`Transport.decodePacket`. -/
public mp def recvPacket (inp : &mut Input) (ibuf : &mut Arr UInt8 sessionIoBufMax)
  (wire : &mut Arr UInt8 sessionWireMax) (payloadOut : &mut Arr UInt8 sessionPayloadMax) ensures
  (∀ n, result = ok n → n ≤ sessionPayloadMax) ∧
    Trace.Always (Trace.Calls (.syscall sysReadNr)) events :
  Result Unit usize := do
  try? readExact (&mut inp) (&mut ibuf) (&mut wire) 0 4
  let hdrSlice := &wire[0...<4]
  let mut hr := hdrSlice.reader
  let pktLen64 := try? Codec.readBE4 (&mut hr)
  if pktLen64 < minPacketBodyLen.toUInt64 || pktLen64 > sessionWireBodyMax then
    return err ()
  let pktLen := pktLen64.toUsize
  if (pktLen + 4) % packetBlockSize != 0 then
    return err ()
  try? readExact (&mut inp) (&mut ibuf) (&mut wire) 4 pktLen
  return decodePacket (&wire[0...<4 + pktLen]) (&mut payloadOut[0...<sessionPayloadMax])

/-- Bounds four 32-bit `KEXINIT` cookie words to `< 2 ^ 32`. -/
public abbrev CookieWordsOk (c0 c1 c2 c3 : Nat) : Prop :=
  c0 < 4294967296 ∧ c1 < 4294967296 ∧ c2 < 4294967296 ∧ c3 < 4294967296

/- Build a valid `SSH_MSG_KEXINIT` payload with `kexAlgs` and random 16-byte cookie `c0..c3` into
`out`, returning the written length. -/
public mp def buildKexInitPayloadWith (kexAlgs : &[UInt8]) (c0 c1 c2 c3 : UInt64)
  (out : &mut Arr UInt8 sessionBannerMax)
  requires kexAlgs.len ≤ 64 ∧ CookieWordsOk c0 c1 c2 c3
  ensures result ≤ sessionBannerMax : usize := do
  let mut w := out.writer
  Codec.writeU8 (&mut w) KexAuth.msgKexInit
  Codec.writeBE4 (&mut w) c0
  Codec.writeBE4 (&mut w) c1
  Codec.writeBE4 (&mut w) c2
  Codec.writeBE4 (&mut w) c3
  Codec.writeLengthPrefixed (&mut w) kexAlgs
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

/- Build a valid `SSH_MSG_KEXINIT` payload advertising `mlkem768x25519-sha256` (plus OpenSSH
`strict-kex` pseudo-algorithm), `ssh-ed25519`, and `chacha20-poly1305@openssh.com` with random
16-byte cookie `c0..c3` into `out`, returning the written length. -/
public mp def buildKexInitPayloadParty (isServer : Bool) (c0 c1 c2 c3 : UInt64)
  (out : &mut Arr UInt8 sessionBannerMax)
  requires c0 < 4294967296 ∧ c1 < 4294967296 ∧ c2 < 4294967296 ∧ c3 < 4294967296
  ensures result ≤ sessionBannerMax : usize := do
  if isServer then
    return buildKexInitPayloadWith (&"mlkem768x25519-sha256,kex-strict-s-v00@openssh.com")
      c0 c1 c2 c3 (&mut out)
  else
    return buildKexInitPayloadWith (&"mlkem768x25519-sha256,kex-strict-c-v00@openssh.com")
      c0 c1 c2 c3 (&mut out)

/- Build a valid client `SSH_MSG_KEXINIT` payload into `out`, returning the written length. -/
public mp def buildKexInitPayload (c0 c1 c2 c3 : UInt64) (out : &mut Arr UInt8 sessionBannerMax)
  requires c0 < 4294967296 ∧ c1 < 4294967296 ∧ c2 < 4294967296 ∧ c3 < 4294967296
  ensures result ≤ sessionBannerMax : usize := do
  return buildKexInitPayloadParty false c0 c1 c2 c3 (&mut out)

/- Build an `SSH_MSG_USERAUTH_REQUEST` payload for `"publickey"` using `Keys.encodeEd25519PubBlobExec`
into `out`, returning the written length. -/
public mp def buildPubkeyAuthPayload (pk : &[UInt8])
  (out : &mut Arr UInt8 sessionBannerMax) requires
  pk.len = ed25519PubKeyLen ensures result ≤ sessionBannerMax : usize := do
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
public mp def decodeAuthorizedKey (b64 : &[UInt8]) (pkOut : &mut Arr UInt8 36) requires
  b64.len = sessionAuthKeyB64Len ensures True : Result Unit Unit := do
  let mut r := b64.reader
  let mut w := pkOut.writer
  return decodeBase64 (&mut r) (&mut w)

/- Verify an `SSH_MSG_USERAUTH_REQUEST` packet against `expectedPk` using
`KexAuth.parseUserAuthReq`, `Keys.decodeEd25519PubBlobExec`, `KexAuth.ctEqBytes`, and
`KexAuth.stepUserAuth`. -/
public mp def verifyPubkeyAuth (pkt : &[UInt8]) (expectedPk : &[UInt8])
  (authSt : &mut UserAuthState) requires
  expectedPk.len = ed25519PubKeyLen ∧ Spec.UserAuthWf authSt ∧ 0 < authSt.maxAttempts ensures
  Spec.UserAuthWf authSt' ∧ authSt'.maxAttempts = authSt.maxAttempts ∧
    (result = true → authSt'.phase = .succeeded) : Bool := do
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
    let mut gotPk : Arr UInt8 ed25519PubKeyLen := .replicate _ 0
    match decodeEd25519PubBlobExec (&mut br) (&mut gotPk[0...<ed25519PubKeyLen]) with
    | err _ =>
      let _ := stepUserAuth (&mut authSt) .publickey false false
      return false
    | ok _ =>
      let matched := ctEqBytes (&gotPk[0...<ed25519PubKeyLen]) expectedPk != 0
      let phase := stepUserAuth (&mut authSt) .publickey false matched
      match phase with
      | .succeeded =>
        return true
      | _ =>
        return false

/- Wrap `data` into an `SSH_MSG_CHANNEL_DATA` (94) packet addressed to `recipientId` inside `out`,
returning the written length. -/
public mp def buildChannelDataTo (recipientId : UInt32) (data : &[UInt8]) (out : &mut [UInt8])
  requires data.len + 9 ≤ out.len ∧ out.len ≤ sessionPayloadMax ensures result ≤ out.len :
  usize := do
  let mut w := out.writer
  Codec.writeU8 (&mut w) sshMsgChannelData
  Codec.writeBE4 (&mut w) recipientId.toUInt64
  Codec.writeLengthPrefixed (&mut w) data
  return w.pos

/- Wrap `data` into an `SSH_MSG_CHANNEL_DATA` (94) packet on channel 0 inside `out`, returning the
written length. -/
public mp def buildChannelDataSlice (data : &[UInt8]) (out : &mut [UInt8]) requires
  data.len + 9 ≤ out.len ∧ out.len ≤ sessionPayloadMax ensures result ≤ out.len : usize := do
  return buildChannelDataTo 0 data out

/- Build an `SSH_MSG_CHANNEL_DATA` (94) packet wrapping `sftpPkt` into `out`, returning the
written length. -/
public mp def buildChannelDataPayload (sftpPkt : &[UInt8])
  (out : &mut Arr UInt8 sessionBannerMax) requires
  sftpPkt.len ≤ sessionSftpDataMax ensures result ≤ sessionBannerMax : usize := do
  return buildChannelDataSlice sftpPkt (&mut out[0...<sessionBannerMax])

/- Unwrap an `SSH_MSG_CHANNEL_DATA` (94) packet into `out` (up to `maxOut` bytes), returning the
extracted byte count. -/
public mp def parseChannelDataSlice (pkt : &[UInt8]) (maxOut : usize) (out : &mut [UInt8]) requires
  maxOut ≤ out.len ensures (∀ n, result = ok n → n ≤ maxOut) : Result Unit usize := do
  let mut r := pkt.reader
  let msg := try? Codec.readU8 (&mut r)
  if msg != sshMsgChannelData then
    return err ()
  let _ := try? Codec.readBE4 (&mut r)
  return Codec.readLengthPrefixed (&mut r) maxOut (&mut out[0...<maxOut])

/- Unwrap an `SSH_MSG_CHANNEL_DATA` (94) packet into `sftpOut`, returning the SFTP packet length. -/
public mp def parseChannelDataPayload (pkt : &[UInt8])
  (sftpOut : &mut Arr UInt8 sessionBannerMax) ensures
  (∀ n, result = ok n → n ≤ sessionBannerMax) : Result Unit usize := do
  return parseChannelDataSlice pkt sessionBannerMax (&mut sftpOut[0...<sessionBannerMax])

/-- Buffered I/O and packet framing buffers for an SSH session party. This is data. -/
public structure IoStream where
  /-- buffered standard input reader state -/
  inp : Io.Input
  /-- `sessionIoBufMax`-byte buffer backing `inp` -/
  ibuf : Arr UInt8 sessionIoBufMax
  /-- `sessionWireMax`-byte wire framing buffer -/
  wire : Arr UInt8 sessionWireMax
  /-- `sessionPayloadMax`-byte decoded payload buffer -/
  pkt : Arr UInt8 sessionPayloadMax
  /-- `sessionWireMax`-byte AEAD wire staging buffer -/
  aeadBuf : Arr UInt8 sessionWireMax
  deriving Data

set_option mp.constantTime true

/- Read 4 AEAD header bytes into `io.aeadBuf`, decrypt length into `io.wire[0...<4]`. -/
public mp def readStreamHdr4Aead (io : &mut IoStream)
  (decLenKey : &Arr (Secret UInt8) 32) (recvSeq : UInt64) ensures
  Trace.Always (Trace.Calls (.syscall sysReadNr)) events : Result Unit Unit := do
  try? readExact (&mut io.inp) (&mut io.ibuf) (&mut io.aeadBuf) 0 4
  let mut lenOut : Arr UInt8 4 := .replicate _ 0
  sshChaChaCryptLength (&decLenKey) recvSeq (&io.aeadBuf[0...<4]) (&mut lenOut)
  io.wire[0] := lenOut[0]
  io.wire[1] := lenOut[1]
  io.wire[2] := lenOut[2]
  io.wire[3] := lenOut[3]
  return ok ()

/- Read 4 header bytes into `io.wire[0...<4]`, decrypting under `decLenKey` and `recvSeq` when `useAead`. -/
public mp def readStreamHdr4 (io : &mut IoStream) (useAead : Bool)
  (decLenKey : &Arr (Secret UInt8) 32) (recvSeq : UInt64) ensures
  Trace.Always (Trace.Calls (.syscall sysReadNr)) events : Result Unit Unit := do
  if useAead then
    return readStreamHdr4Aead (&mut io) (&decLenKey) recvSeq
  else
    return readExact (&mut io.inp) (&mut io.ibuf) (&mut io.wire) 0 4

/- Read and validate a 4-byte SSH packet length header from `io` (decrypting under `decLenKey`
and `recvSeq` when `useAead`), returning `pktLen64`. -/
public mp def recvStreamHeader (io : &mut IoStream) (useAead : Bool)
  (decLenKey : &Arr (Secret UInt8) 32) (recvSeq : UInt64) ensures
  (∀ n, result = ok n → 8 ≤ n.toNat ∧ n.toNat ≤ 4140) ∧
    Trace.Always (Trace.Calls (.syscall sysReadNr)) events :
  Result Unit UInt64 := do
  try? readStreamHdr4 (&mut io) useAead (&decLenKey) recvSeq
  let hdrSlice := &io.wire[0...<4]
  let mut hr := hdrSlice.reader
  let pktLen64 := try? Codec.readBE4 (&mut hr)
  let minLen : UInt64 :=
    if useAead then packetBlockSize.toUInt64 else minPacketBodyLen.toUInt64
  if pktLen64 < minLen || pktLen64 > sessionWireBodyMax then
    return err ()
  let pktLen := pktLen64.toUsize
  if useAead then
    if pktLen % packetBlockSize != 0 then
      return err ()
  else
    if (pktLen + 4) % packetBlockSize != 0 then
      return err ()
  return ok pktLen64

/- Read `n` bytes at `off` into `io.aeadBuf` (when `useAead`) or `io.wire` (when `!useAead`),
checking bounds dynamically so `recvStreamBody.Pre` is `True`. -/
public mp def recvStreamBody (io : &mut IoStream) (useAead : Bool) (off64 n64 : UInt64) ensures
  Trace.Always (Trace.Calls (.syscall sysReadNr)) events : Result Unit Unit := do
  if off64 > sessionWireMax.toUInt64 then
    return err ()
  if n64 > sessionWireMax.toUInt64 then
    return err ()
  if off64 + n64 > sessionWireMax.toUInt64 then
    return err ()
  let off := off64.toUsize
  let n := n64.toUsize
  if useAead then
    return readExact (&mut io.inp) (&mut io.ibuf) (&mut io.aeadBuf) off n
  else
    return readExact (&mut io.inp) (&mut io.ibuf) (&mut io.wire) off n

/- Extract the unpadded SSH payload from an AEAD-decrypted packet body in
`wire[4...<4 + pktLen]` into `pkt`. -/
private mp def decodeAeadPayload (wire : &Arr UInt8 sessionWireMax) (pktLen : usize)
  (pkt : &mut Arr UInt8 sessionPayloadMax)
  requires packetBlockSize ≤ pktLen ∧ pktLen ≤ sessionWireBodyMax.toNat
  ensures (∀ n, result = ok n → n ≤ sessionPayloadMax) : Result Unit usize := do
  let padLen := wire[4].toUsize
  if padLen < minPaddingLen || 1 + padLen ≥ pktLen then
    return err ()
  let dlen := pktLen - 1 - padLen
  if dlen > sessionPayloadMax then
    return err ()
  for i in 0...<sessionPayloadMax do
    if i < dlen then
      pkt[i] := wire[5 + i]
  return ok dlen

/- Open an OpenSSH `chacha20-poly1305@openssh.com` packet already staged in
`io.aeadBuf[0...<4 + pktLen + aeadTagLen]` and decode its payload into `io.pkt`. -/
public mp def openStreamAead (io : &mut IoStream) (pktLen : usize) (cs : &mut CipherState)
  (ck : &CipherKeys) (ptSec : &mut Arr (Secret UInt8) sessionWireMax) requires
  cs.active = true ∧ packetBlockSize ≤ pktLen ∧ pktLen ≤ sessionWireBodyMax.toNat ensures
  cs'.active = cs.active ∧ cs'.epoch = cs.epoch ∧
  cs.recvSeq.toNat ≤ cs'.recvSeq.toNat ∧
  (∀ n, result = ok n → n ≤ sessionPayloadMax) :
  Result Unit usize := do
  let seq := try? CipherState.nextRecvSeq (&mut cs)
  try? sshOpenSshOpen (&ck.decKey) seq (&io.aeadBuf) pktLen (&mut ptSec) (&mut io.wire)
  return decodeAeadPayload (&io.wire) pktLen (&mut io.pkt)

/- Read an RFC 4253 binary packet (plaintext before `NEWKEYS`, OpenSSH AEAD after `NEWKEYS`)
from `io` and decode its payload into `io.pkt`. -/
public mp def recvStreamPacket (io : &mut IoStream) (cs : &mut CipherState) (ck : &CipherKeys)
  (ptSec : &mut Arr (Secret UInt8) sessionWireMax) ensures
  cs.SameMeta cs' ∧
  (cs.active = true → cs.recvSeq.toNat ≤ cs'.recvSeq.toNat) ∧
  (∀ n, result = ok n → n ≤ sessionPayloadMax) ∧
    Trace.Always (Trace.Calls (.syscall sysReadNr)) events :
  Result Unit usize := do
  let pktLen64 := try? recvStreamHeader (&mut io) cs.active (&ck.decLenKey) cs.recvSeq
  if pktLen64 > sessionWireBodyMax then
    return err ()
  if !cs.active then
    if pktLen64 < minPacketBodyLen.toUInt64 then
      return err ()
    let pktLen := pktLen64.toUsize
    try? recvStreamBody (&mut io) false 4 pktLen64
    return decodePacket (&io.wire[0...<4 + pktLen]) (&mut io.pkt[0...<sessionPayloadMax])
  if pktLen64 < packetBlockSize.toUInt64 then
    return err ()
  let pktLen := pktLen64.toUsize
  try? recvStreamBody (&mut io) true 4 (pktLen64 + aeadTagLen.toUInt64)
  return openStreamAead (&mut io) pktLen (&mut cs) (&ck) (&mut ptSec)

/- Read an `\n`-terminated SSH-2.0 banner line from `io` into `out`. -/
public mp def readStreamBanner (io : &mut IoStream) (out : &mut Arr UInt8 sessionBannerMax) ensures
  result ≤ sessionBannerMax ∧ Trace.Always (Trace.Calls (.syscall sysReadNr)) events : usize :=
  readBannerLine (&mut io.inp) (&mut io.ibuf) (&mut out)

/- Stage an OpenSSH `chacha20-poly1305@openssh.com` packet (`pktLen % 8 == 0`, `padLen ≥ 4`)
into `wire[0...<4 + pktLen]`, returning `pktLen`. -/
private mp def stageAeadWire (payload : &[UInt8]) (wire : &mut Arr UInt8 sessionWireMax)
  requires 1 ≤ payload.len ∧ payload.len ≤ sessionPayloadMax
  ensures (∀ n, result = ok n → packetBlockSize ≤ n ∧ n ≤ sessionWireBodyMax.toNat) :
  Result Unit usize := do
  let rem := (1 + payload.len) % packetBlockSize
  let pad0 := if rem == 0 then packetBlockSize else packetBlockSize - rem
  let padLen := if pad0 < minPaddingLen then pad0 + packetBlockSize else pad0
  let pktLen := 1 + payload.len + padLen
  if pktLen < packetBlockSize || pktLen > sessionWireBodyMax.toUsize then
    return err ()
  let mut w := wire.writer
  Codec.writeBE4 (&mut w) pktLen.toUInt64
  wire[4] := padLen.toUInt8
  for i in 0...<sessionPayloadMax do
    if i < payload.len then
      wire[5 + i] := payload[i]
  for j in 0...<16 do
    if j < padLen then
      wire[5 + payload.len + j] := 'Z'
  return ok pktLen

/- Frame `payload` into `io.wire` (when `!cs.active`) or seal it with OpenSSH
`chacha20-poly1305@openssh.com` (dual-key length encryption + BE `seq` + 8-byte `pktLen`
alignment + Poly1305 over `enc_length || ct`) into `io.aeadBuf` (when `cs.active`), returning
the total byte count to write. -/
public mp def sealStreamPacket (payload : &[UInt8]) (io : &mut IoStream)
  (cs : &mut CipherState) (ck : &CipherKeys)
  (ptSec : &mut Arr (Secret UInt8) sessionWireMax) requires
  1 ≤ payload.len ∧ payload.len ≤ sessionPayloadMax ensures
  cs'.active = cs.active ∧ cs'.epoch = cs.epoch ∧
  (cs.active = true → cs.sendSeq.toNat ≤ cs'.sendSeq.toNat) ∧
  (∀ n, result = ok n → n ≤ sessionWireMax) : Result Unit usize := do
  if !cs.active then
    let padLen := minPadForLen payload.len
    if padLen > aeadTagLen then
      return err ()
    let padBuf : Arr UInt8 aeadTagLen := .replicate _ 'Z'
    let wireLen := try? encodePacket payload (&padBuf[0...<padLen])
      (&mut io.wire[0...<sessionWireMax])
    if wireLen < packetBlockSize || wireLen > sessionWireMax - aeadTagLen then
      return err ()
    return ok wireLen
  let pktLen := try? stageAeadWire payload (&mut io.wire)
  let seq := try? CipherState.nextSendSeq (&mut cs)
  let mut lenOut : Arr UInt8 4 := .replicate _ 0
  sshChaChaCryptLength (&ck.encLenKey) seq (&io.wire[0...<4]) (&mut lenOut)
  io.aeadBuf[0] := lenOut[0]
  io.aeadBuf[1] := lenOut[1]
  io.aeadBuf[2] := lenOut[2]
  io.aeadBuf[3] := lenOut[3]
  sshOpenSshSeal (&ck.encKey) seq (&io.wire[4...<4 + pktLen]) (&mut ptSec) (&mut io.aeadBuf)
  return ok (4 + pktLen + aeadTagLen)

/- Write `outLen64` bytes from `io.wire` (plaintext) or `io.aeadBuf` (AEAD) to `fd`. -/
public mp def writeStreamWire (fd : UInt64) (io : &IoStream) (useAead : Bool)
  (outLen64 : UInt64) ensures
  Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : Bool := do
  if outLen64 > sessionWireMax.toUInt64 then
    return false
  let outLen := outLen64.toUsize
  if !useAead then
    return writeAll fd (&io.wire[0...<outLen])
  return writeAll fd (&io.aeadBuf[0...<outLen])

/- Frame `payload` and write it to `fd` (plaintext before `NEWKEYS`, AEAD after `NEWKEYS`). -/
public mp def sendStreamPacket (fd : UInt64) (payload : &[UInt8]) (io : &mut IoStream)
  (cs : &mut CipherState) (ck : &CipherKeys)
  (ptSec : &mut Arr (Secret UInt8) sessionWireMax) requires
  1 ≤ payload.len ∧ payload.len ≤ sessionPayloadMax ensures
  cs'.active = cs.active ∧ cs'.epoch = cs.epoch ∧
  (cs.active = true → cs.sendSeq.toNat ≤ cs'.sendSeq.toNat) ∧
  Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : Result Unit Unit := do
  let outLen := try? sealStreamPacket payload (&mut io) (&mut cs) (&ck) (&mut ptSec)
  let okWrite := writeStreamWire fd (&io) cs.active outLen.toUInt64
  if !okWrite then
    return err ()
  return ok ()

/- Format the server or client SSH-2.0 banner into `bufB`. -/
set_option mp.autoProve false in
public mp def sessionFormatBanner (isServer : Bool)
  (bufB : &mut Arr UInt8 sessionBannerMax) ensures
  (∀ n, result = ok n → n ≤ sessionBannerMax) : Result Unit usize := do
  if isServer then
    return formatBanner (&"millipedesshd1.0") (&mut bufB[0...<sessionBannerMax])
  else
    return formatBanner (&"millipedesshc1.0") (&mut bufB[0...<sessionBannerMax])

mp prove sessionFormatBanner by
  mp_vcgen
  all_goals
    simp_all [sessionFormatBanner.Pre, sessionFormatBanner.Post, formatBanner.Pre,
      formatBanner.Post, Slice.len, sizeMax]
  all_goals try omega
  · exact serverBanner_wf
  · intro n hn
    have := (h_formatBanner.1.1 n hn).1
    omega
  · exact clientBanner_wf
  · intro n hn
    have := (h_formatBanner.1.1 n hn).1
    omega

set_option mp.constantTime false

/- Format and write the server or client SSH-2.0 banner to `fd`. -/
public mp def sessionSendBanner (fd : UInt64) (isServer : Bool)
  (bufB : &mut Arr UInt8 sessionBannerMax) ensures
  Trace.Always (Trace.Calls (.syscall sysWriteNr)) events : Result Unit Unit := do
  let n := try? sessionFormatBanner isServer (&mut bufB)
  if n > sessionBannerMax then
    return err ()
  if !writeAll fd (&bufB[0...<n]) then
    return err ()
  return ok ()

/- Read and parse the peer's SSH-2.0 banner from `io` into `bufA`. -/
public mp def sessionReadBanner (io : &mut IoStream) (bufA : &mut Arr UInt8 sessionBannerMax)
  ensures Trace.Always (Trace.Calls (.syscall sysReadNr)) events : Result Unit Unit := do
  let rlen := readStreamBanner (&mut io) (&mut bufA)
  if rlen == 0 || rlen > sessionBannerMax then
    return err ()
  let mut span : BannerSpan := ⟨1, 1, false⟩
  try? parseBanner (&bufA[0...<rlen]) (&mut span)
  return ok ()

private theorem _root_.Millipede.Examples.Ssh.KexAuth.negotiateKex.admits_mp (width : Core.Width)
    (cPkt sPkt : Slice UInt8) (cv sv : KexInitView) (hpre : negotiateKex.Pre cPkt sPkt cv sv) :
    Core.Sig.admitsArgs negotiateKex.sig width
        [Data.toVal cPkt, Data.toVal sPkt, Data.toVal cv, Data.toVal sv] =
      true := by
  have hc := Slice.bounded cPkt
  have hs := Slice.bounded sPkt
  have hw := Effect.pow_bits_ge width
  have hsm := sizeMax_eq
  simp [negotiateKex.Pre, Spec.KexInitOk, Spec.OkSpan, Slice.len] at hpre
  simp [negotiateKex.sig, Core.Sig.admitsArgs, Core.admitsArgList, Core.Ty.admitsPassed,
    Core.Ty.admits, Core.TyList.admitsAll, Core.Scalar.size, Data.toVal_usize, Data.toVal_bool,
    List.all_map, List.all_eq_true, Millipede.toNat_lt_u8, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals
    exact
      decide_eq_true
        (by
          first
          | omega
          | (cases cv.firstFollows <;> decide)
          | (cases sv.firstFollows <;> decide))

/- Negotiate `KEXINIT` payloads `cPkt` and `sPkt`, enforcing strong suite selection
(`mlkem768x25519-sha256`, `ssh-ed25519`, `chacha20-poly1305@openssh.com`). -/
set_option mp.autoProve false in
public mp def sessionNegotiateKex (cPkt sPkt : &[UInt8]) requires
  sessionKexInitMin ≤ cPkt.len ∧ cPkt.len ≤ sessionPayloadMax ∧
    sessionKexInitMin ≤ sPkt.len ∧ sPkt.len ≤ sessionPayloadMax ensures
  ∀ nk, result = ok nk →
    nk.kex = .mlkem768x25519 ∧ nk.hostKey = .sshEd25519 ∧
    nk.c2s.cipher = .chacha20Poly1305 ∧ nk.s2c.cipher = .chacha20Poly1305 :
  Result Unit NegotiatedKex := do
  let cv := try? parseKexInit cPkt
  let sv := try? parseKexInit sPkt
  let nk := try? negotiateKex cPkt sPkt (&cv) (&sv)
  match nk.kex with
  | .mlkem768x25519 =>
    match nk.hostKey with
    | .sshEd25519 =>
      match nk.c2s.cipher with
      | .chacha20Poly1305 =>
        match nk.s2c.cipher with
        | .chacha20Poly1305 => return ok nk
        | _ => return err ()
      | _ => return err ()
    | _ => return err ()
  | _ => return err ()

mp prove sessionNegotiateKex by
  all_goals try (intro cPkt sPkt; have := Slice.bounded cPkt; have := Slice.bounded sPkt)
  mp_vcgen
  all_goals try (have := Effect.pow_bits_ge ‹Core.Width›)
  all_goals
    simp_all [sessionNegotiateKex.Pre, sessionNegotiateKex.Post, parseKexInit.Pre,
      parseKexInit.Post, negotiateKex.Pre, Spec.KexInitOk, Spec.OkSpan, Slice.len, sizeMax]
  all_goals try (intro _ hn; cases hn; done)
  all_goals try omega

/- Encode a 5-byte channel control message (`SSH_MSG_CHANNEL_SUCCESS`, `FAILURE`, `EOF`, or
`CLOSE`) addressed to `recipientId`. -/
public mp def encodeChannelCtrlTo (msgType : UInt8) (recipientId : UInt32)
  (buf : &mut Arr UInt8 sessionChannelCtrlLen) ensures True : Unit := do
  let mut w := buf.writer
  Codec.writeU8 (&mut w) msgType
  Codec.writeBE4 (&mut w) recipientId.toUInt64

/- Encode a 5-byte channel control message (`SSH_MSG_CHANNEL_CLOSE` or `SSH_MSG_CHANNEL_EOF`) on
channel 0. -/
public mp def encodeChannelCtrl (msgType : UInt8) (buf : &mut Arr UInt8 sessionChannelCtrlLen)
  ensures True : Unit := do
  encodeChannelCtrlTo msgType 0 (&mut buf)

/- Encode `SSH_MSG_CHANNEL_CLOSE` into `cl`. -/
public mp def encodeChannelClose (cl : &mut Arr UInt8 sessionChannelCtrlLen) ensures True :
  Unit := do
  encodeChannelCtrl sshMsgChannelClose (&mut cl)

/- Encode `SSH_MSG_CHANNEL_EOF` into `eofBuf`. -/
public mp def encodeChannelEof (eofBuf : &mut Arr UInt8 sessionChannelCtrlLen) ensures True :
  Unit := do
  encodeChannelCtrl sshMsgChannelEof (&mut eofBuf)

/- Wrap up to 1024 bytes of channel data into `SSH_MSG_CHANNEL_DATA` (94) inside `out`,
returning the total packet payload length. -/
public mp def buildChannelData1024 (data : &[UInt8]) (out : &mut Arr UInt8 sessionPayloadMax)
  requires data.len ≤ 1024 ensures result ≤ sessionPayloadMax : usize := do
  return buildChannelDataSlice data (&mut out[0...<sessionPayloadMax])

/- Unwrap an `SSH_MSG_CHANNEL_DATA` (94) packet into `out` (up to 1024 bytes), returning the
extracted byte count. -/
public mp def parseChannelData1024 (pkt : &[UInt8]) (out : &mut Arr UInt8 1024) ensures
  (∀ n, result = ok n → n ≤ 1024) : Result Unit usize := do
  return parseChannelDataSlice pkt 1024 (&mut out[0...<1024])

/-! ## CLI argument parsing, OpenSSH key-file loading, and TCP socket helpers -/

/- Copy `src` into `dst` when `src.len ≤ 255`. -/
public mp def copySlice256 (src : &[UInt8]) (dst : &mut Arr UInt8 256) ensures
  (∀ n, result = ok n → n ≤ 255) : Result Unit usize := do
  if src.len > 255 then
    return err ()
  for i in 0...<min src.len 255 do
    dst[i] := src[i]
  return ok src.len

/- Parse an ASCII decimal port number (`1..65535`). -/
public mp def parseDecimalU64 (s : &[UInt8]) ensures
  (∀ p, result = ok p → 1 ≤ p ∧ p < tcpPortBound) : Result Unit UInt64 := do
  if s.len == 0 || s.len > 5 then
    return err ()
  let mut acc : usize := 0
  let mut overflow := false
  for i in 0...<min s.len 5 invariant _ _ => (∀ v, result = some v → v = err ()) ∧ acc' < 100000 do
    let b := s[i]
    if b < asciiZero || b > asciiNine then
      return err ()
    if acc < 10000 then
      acc := acc * 10 + (b - asciiZero).toUsize
    else
      overflow := true
  if overflow || acc == 0 || acc > maxTcpPort then
    return err ()
  return ok acc.toUInt64

/- Parse `"2222"` or `"127.0.0.1:2222"` into a port in `1..65535`. -/
public mp def parsePortArg (s : &[UInt8]) ensures
  (∀ p, result = ok p → 1 ≤ p ∧ p < tcpPortBound) : Result Unit UInt64 := do
  if s.len > bannerMaxLen then
    return err ()
  let mut colon : usize := s.len
  for i in 0...<min s.len bannerMaxLen invariant _ _ => colon' ≤ s.len do
    if s[i] == asciiColon then
      colon := i
  if colon < s.len then
    return parseDecimalU64 (&s[colon + 1...<s.len])
  return parseDecimalU64 s

/- Compare two byte slices for exact equality (`a.len ≤ 256`). -/
public mp def sliceEq (a b : &[UInt8]) : Bool := do
  if a.len != b.len || a.len > 256 then
    return false
  let mut eq := true
  for i in 0...<min a.len 256 do
    if a[i] != b[i] then
      eq := false
  return eq

/- Find `--flag <value>` in `cmdBuf[0...<cmdLen]`, copying `<value>` into `outVal`. -/
public mp def findFlagValue (cmdBuf : &Arr UInt8 4096) (cmdLen : usize) (flag : &[UInt8])
  (outVal : &mut Arr UInt8 256) requires cmdLen ≤ 4096 ∧ flag.len ≤ 256 ensures
  True : Result Unit usize := do
  let mut found := false
  let mut outLen : usize := 0
  for idx in 1...<32 invariant _ _ => True do
    if !found then
      let s := Args.argStart (&cmdBuf) cmdLen idx.toUInt64
      if s < cmdLen then
        let e := Args.argEnd (&cmdBuf) cmdLen s
        if sliceEq (&cmdBuf[s...<e]) flag then
          let s2 := Args.argStart (&cmdBuf) cmdLen (idx + 1).toUInt64
          if s2 < cmdLen then
            let e2 := Args.argEnd (&cmdBuf) cmdLen s2
            match copySlice256 (&cmdBuf[s2...<e2]) (&mut outVal) with
            | ok n =>
              outLen := n
              found := true
            | err _ =>
              let _ := 0
  if found && outLen ≤ 255 then
    return ok outLen
  return err ()

/- Check whether `flag` appears in `cmdBuf[0...<cmdLen]`. -/
public mp def hasFlag (cmdBuf : &Arr UInt8 4096) (cmdLen : usize) (flag : &[UInt8])
  requires cmdLen ≤ 4096 : Bool := do
  let mut found := false
  for idx in 1...<32 do
    if !found then
      let s := Args.argStart (&cmdBuf) cmdLen idx.toUInt64
      if s < cmdLen then
        let e := Args.argEnd (&cmdBuf) cmdLen s
        if sliceEq (&cmdBuf[s...<e]) flag then
          found := true
  return found

attribute [local grind =] Args.ReadsFile Trace.always_append Trace.always_cons
attribute [local grind .] Trace.always_nil

/- Read entire file `path` into `buf`, returning byte count or `err ()`. -/
public mp def readFileToBuf (path : &[UInt8]) (buf : &mut Arr UInt8 1024) ensures
  (∀ n, result = ok n → n ≤ 1024) ∧ Trace.Always Args.ReadsFile events : Result Unit usize := do
  match Sys.tryOpen path Sys.oRdonly 0 with
  | err _ => return err ()
  | ok fd =>
    let mut len : usize := 0
    let mut ended := false
    let mut failed := false
    for _ in 0...<2048 invariant _ _ => len' ≤ 1024 ∧ Trace.Always Args.ReadsFile events do
      if !ended && !failed && len < 1024 then
        let n := Sys.fdRead fd (&mut buf[len...<1024])
        if n < 0 || n > (1024 - len).toInt64 then
          failed := true
        else if n == 0 then
          ended := true
        else
          len := len + n.toUsize
    match Sys.tryClose fd with
    | err _ => return err ()
    | ok _ =>
      if failed then
        return err ()
      if !ended && len == 1024 then
        return err ()
      return ok len

/- Load the first `ssh-ed25519` public key from an `authorized_keys` or `.pub` file. -/
public mp def loadAuthorizedEd25519Key (path : &[UInt8]) (fbuf : &mut Arr UInt8 1024)
  (pkOut : &mut Arr UInt8 32) ensures Trace.Always Args.ReadsFile events : Result Unit Unit := do
  let flen := try? readFileToBuf path (&mut fbuf)
  if flen == 0 || flen > 1024 then
    return err ()
  let lineSlice := &fbuf[0...<flen]
  let mut r := lineSlice.reader
  try? Keys.decodeAuthEd25519LineExec (&mut r) (&mut pkOut[0...<32])
  return ok ()

/- Strip PEM armor (`-----BEGIN OPENSSH PRIVATE KEY-----` .. `-----END OPENSSH PRIVATE KEY-----`)
and whitespace into `b64Out`, returning the Base64 byte count. -/
public mp def stripOpenSshPem (raw : &[UInt8]) (b64Out : &mut Arr UInt8 1024)
  requires raw.len ≤ 1024 ensures (∀ n, result = ok n → n ≤ 1024) : Result Unit usize := do
  let mut pos : usize := 0
  let mut foundBegin := false
  for i in 0...<min raw.len 1024 invariant _ _ => pos' ≤ raw.len do
    if !foundBegin && raw[i] == lfByte then
      pos := i + 1
      foundBegin := true
  if !foundBegin || pos ≥ raw.len then
    return err ()
  let mut b64Len : usize := 0
  let mut ended := false
  let mut overflow := false
  for i in 0...<min raw.len 1024 invariant _ _ => b64Len' ≤ 1024 do
    if pos ≤ i && !ended && !overflow then
      let b := raw[i]
      if b == asciiHyphen then
        ended := true
      else if b != lfByte && b != crByte && b != spaceByte then
        if b64Len < 1024 then
          b64Out[b64Len] := b
          b64Len := b64Len + 1
        else
          overflow := true
  if overflow || !ended || b64Len == 0 then
    return err ()
  return ok b64Len

/- Parse an unencrypted `Ed25519PrivBlock` from `priv`, verify its checkints and public key
match `expectedPk`, and extract the 32-byte Ed25519 seed into `skOut`. -/
public mp def parseEd25519PrivBlock (priv : &[UInt8]) (expectedPk : &Arr UInt8 32)
  (skOut : &mut Arr UInt8 32) ensures True : Result Unit Unit := do
  let mut r := priv.reader
  let c1 := try? Codec.readBE4 (&mut r)
  let c2 := try? Codec.readBE4 (&mut r)
  if c1 != c2 then
    return err ()
  let mut algBuf : Arr UInt8 32 := .replicate _ 0
  let algLen := try? Codec.readLengthPrefixed (&mut r) 32 (&mut algBuf[0...<32])
  if algLen != sshEd25519AlgNameLen || !sliceEq (&algBuf[0...<sshEd25519AlgNameLen]) (&"ssh-ed25519") then
    return err ()
  let mut pkBuf : Arr UInt8 64 := .replicate _ 0
  let pkLen := try? Codec.readLengthPrefixed (&mut r) 64 (&mut pkBuf[0...<64])
  if pkLen != ed25519PubKeyLen || !sliceEq (&pkBuf[0...<ed25519PubKeyLen]) (&expectedPk[0...<ed25519PubKeyLen]) then
    return err ()
  let mut skBuf : Arr UInt8 64 := .replicate _ 0
  let skLen := try? Codec.readLengthPrefixed (&mut r) 64 (&mut skBuf[0...<64])
  if skLen != ed25519PrivKeyLen then
    return err ()
  for i in 0...<32 invariant _ _ => True do
    skOut[i] := skBuf[i]
    skBuf[i] := 0
  return ok ()

/- Load an unencrypted `openssh-key-v1` Ed25519 private key file from `path`. -/
public mp def loadOpenSshEd25519Key (path : &[UInt8]) (raw b64Buf : &mut Arr UInt8 1024)
  (binBuf : &mut Arr UInt8 768) (privOut : &mut Arr UInt8 512)
  (skOut : &mut Arr UInt8 32) (pkOut : &mut Arr UInt8 32)
  ensures Trace.Always Args.ReadsFile events : Result Unit Unit := do
  let rawLen := try? readFileToBuf path (&mut raw)
  let b64Len := try? stripOpenSshPem (&raw[0...<rawLen]) (&mut b64Buf)
  let b64Slice := &b64Buf[0...<b64Len]
  let mut b64R := b64Slice.reader
  let mut binW := binBuf.writer
  try? Base64.decodeBase64 (&mut b64R) (&mut binW)
  let binLen := binW.pos
  if binLen == 0 || binLen > 768 then
    return err ()
  let envSlice := &binBuf[0...<binLen]
  let mut envR := envSlice.reader
  let mut saltOut : Arr UInt8 32 := .replicate _ 0
  let mut tagOut : Arr UInt8 16 := .replicate _ 0
  let env := try? Keys.decodeOpenSshEnvelopeExec (&mut envR) (&mut saltOut[0...<32])
    (&mut pkOut[0...<32]) (&mut privOut[0...<512]) (&mut tagOut[0...<16])
  match env.cipher with
  | .none =>
    match env.kdfKind with
    | .none =>
      if env.privLen < 8 || env.privLen > 512 then
        return err ()
      return parseEd25519PrivBlock (&privOut[0...<env.privLen]) (&pkOut) (&mut skOut)
    | _ => return err ()
  | _ => return err ()

/- Open, bind, and listen on `127.0.0.1:<port>` with `SO_REUSEADDR`. -/
/-- Trace predicate holding when an event is a raw OS syscall or socket helper (`mp_setsockopt_reuseaddr`,
`mp_accept`). -/
@[expose]
public def IsSyscallEvent (e : Event) : Prop :=
  (∃ n, e.call.name = .syscall n) ∨
  e.call.name = .cfn "mp_setsockopt_reuseaddr" ∨
  e.call.name = .cfn "mp_accept"

@[grind =]
private theorem trace_always_singleton_eq (P : Event → Prop) (e : Event) :
    Trace.Always P [e] = P e := by
  apply propext
  refine ⟨fun h => h e (by simp), fun h x hx => ?_⟩
  simp at hx
  subst hx
  exact h

@[grind ->]
private theorem isSyscallEvent_of_calls (n : Nat) (w : List Event)
    (h : Trace.Always (Trace.Calls (.syscall n)) w) :
    Trace.Always IsSyscallEvent w :=
  Trace.Always.mono h fun _ he => Or.inl ⟨n, he⟩

@[grind →]
private theorem isSyscallEvent_of_syscall (n : Nat) (e : Event) (h : e.call.name = .syscall n) :
    IsSyscallEvent e :=
  Or.inl ⟨n, h⟩

@[grind →]
private theorem isSyscallEvent_of_reuseaddr (e : Event)
    (h : e.call.name = .cfn "mp_setsockopt_reuseaddr") :
    IsSyscallEvent e :=
  Or.inr (Or.inl h)

@[grind →]
private theorem isSyscallEvent_of_accept (e : Event)
    (h : e.call.name = .cfn "mp_accept") :
    IsSyscallEvent e :=
  Or.inr (Or.inr h)

/- Close a file descriptor, ignoring any close error. -/
private mp def sessionCloseFd (fd : UInt64)
  ensures Trace.Always IsSyscallEvent events : Unit := do
  match Sys.tryClose fd with
  | ok _ => return ()
  | err _ => return ()

/- Configure `SO_REUSEADDR`, bind `127.0.0.1:port`, and listen on socket `fd`. -/
private mp def tcpBindAndListen (fd port : UInt64) requires 1 ≤ port ∧ port < 65536
  ensures Trace.Always IsSyscallEvent events : Result Unit Unit := do
  match Sys.trySetsockoptReuseaddr fd with
  | err _ => return err ()
  | ok _ => let _ := 0
  let mut addr : Arr UInt8 16 := .replicate _ 0
  Sys.sockaddrIn 127 0 0 1 port (&mut addr)
  match Sys.tryBind fd (&addr[0...<16]) with
  | err _ => return err ()
  | ok _ => let _ := 0
  match Sys.tryListen fd 4 with
  | err _ => return err ()
  | ok _ => return ok ()

public mp def tcpListen (port : UInt64) requires 1 ≤ port ∧ port < 65536
  ensures Trace.Always IsSyscallEvent events : Result Unit UInt64 := do
  match Sys.trySocket Sys.afInet Sys.sockStream 0 with
  | err _ => return err ()
  | ok fd =>
    match tcpBindAndListen fd port with
    | ok _ => return ok fd
    | err _ =>
      sessionCloseFd fd
      return err ()

/- Accept one TCP connection on listening socket `lfd`. -/
public mp def tcpAccept (lfd : UInt64) ensures Trace.Always IsSyscallEvent events :
  Result Unit UInt64 := do
  let mut peer : Arr UInt8 16 := .replicate _ 0
  match Sys.tryAccept lfd (&mut peer) with
  | err _ => return err ()
  | ok fd => return ok fd

/- Connect a TCP socket to `ip0.ip1.ip2.ip3:port`. -/
public mp def tcpConnect (ip0 ip1 ip2 ip3 : UInt8) (port : UInt64)
  requires 1 ≤ port ∧ port < 65536 ensures Trace.Always IsSyscallEvent events :
  Result Unit UInt64 := do
  match Sys.trySocket Sys.afInet Sys.sockStream 0 with
  | err _ => return err ()
  | ok fd =>
    let mut addr : Arr UInt8 16 := .replicate _ 0
    Sys.sockaddrIn ip0 ip1 ip2 ip3 port (&mut addr)
    match Sys.tryConnect fd (&addr[0...<16]) with
    | ok _ => return ok fd
    | err _ =>
      sessionCloseFd fd
      return err ()

end Millipede.Examples.Ssh.Session

mp unit
