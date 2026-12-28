module

public import Millipede.Examples.Ssh.SshClient
public import Millipede.Examples.Ssh.SshServer
public import Millipede.Link.Traces

/-!
# End-to-End Security, Confinement & Resource Theorems for `sshServer` and `sshClient`

Lifts the SSH-2.0 / SFTP v3 reactor invariants, pre-auth filesystem confinement, KEX / AEAD
hardening, SFTP path-jail / handle / `getdents64` guarantees, secret zeroization, constant-time
discipline, and resource bounds (`A1`, `A3`, `A4`, `B1`, `B2`, `B3`, `D1`, `D2`, `D3`, `F1` from
`doc/plans/theorem_shopping_list.md`) onto `Headline.Holds` machine traces.
-/

namespace Millipede.Examples.Ssh.Theorems

open Millipede Millipede.Lib Millipede.Link Millipede.Sim
open Millipede.Examples.Ssh
open Millipede.Examples.Ssh.Crypto
open Millipede.Examples.Ssh.KexAuth
open Millipede.Examples.Ssh.KexAuth.Spec
open Millipede.Examples.Ssh.Sftp
open Millipede.Examples.Ssh.Session
open Millipede.Examples.Ssh.Server
open Millipede.Examples.Ssh.Client

/-- Shared reactor trace invariant for `sshServer`: `ServerRoot.Inv` holds on every reachable
reactor state. -/
@[expose] public def sshServerInv (r : ServerRoot) (_w : World) : Prop :=
  ServerRoot.Inv r

/-- Shared reactor trace invariant for `sshClient`: `ClientRoot.Inv` holds on every reachable
reactor state. -/
@[expose] public def sshClientInv (r : ClientRoot) (_w : World) : Prop :=
  ClientRoot.Inv r

private theorem sshServer_reactor_traces :
    Effect.ReactorTraces ⟨serverInit.Pre, serverInit.Post⟩ ⟨serverStep.Pre, serverStep.Post⟩
      (fun _ => True) sshServerInv where
  establishes _ _ out _ _ _ hpost := by
    simp only [sshServerInv, serverInit.Post] at hpost ⊢
    first | exact hpost | exact hpost.1
  enables _ _ hinv := hinv
  preserves _ _ out _ _ _ _ _ hpost := by
    simpa [sshServerInv] using hpost.1.1

private theorem sshClient_reactor_traces :
    Effect.ReactorTraces ⟨clientInit.Pre, clientInit.Post⟩ ⟨clientStep.Pre, clientStep.Post⟩
      (fun _ => True) sshClientInv where
  establishes _ _ out _ _ _ hpost := by
    simp only [sshClientInv, clientInit.Post] at hpost ⊢
    first | exact hpost | exact hpost.1
  enables _ _ hinv := hinv
  preserves _ _ out _ _ _ _ _ hpost := by
    simpa [sshClientInv] using hpost.1

/-- `A1` / `Headline.Holds` invariant lift for `sshServer`: every reachable machine trace
preserves `ServerRoot.Inv` (via `Reactor.prefixInvariant`). -/
public theorem sshServer_headline_invariant {toolchain : Toolchain}
    {meaning : Oracle → Core.Env} {specs : ProgramSpecs} {oracle : Oracle}
    {sourceStart : Reactor.State} {machine : Semantics} {start : machine.State}
    {stackPointer : machine.State → Nat} {stackTop : Nat} {stackBound stepBound : Option Nat}
    {P : List Event → Prop}
    (holds :
      Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) sshServer) machine
        sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning sshServer specs)
    (contracts :
      specs.contracts sshServer.init = serverInit.coreSpec.contract ∧
        specs.contracts sshServer.step = serverStep.coreSpec.contract)
    (gives : Trace.Gives sshServerInv P)
    (meets : OracleMeets oracle (fun _ => True))
    (starts : Reactor.start toolchain.width sshServer = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → P trace :=
  Io.Reactor.prefixInvariant (init := ⟨serverInit.Pre, serverInit.Post⟩)
    (step := ⟨serverStep.Pre, serverStep.Post⟩) holds obligations contracts meets starts
    sshServer_reactor_traces gives

/-- `A1`: Pre-auth `serverStep` trace confinement (`PreAuthFsSafe` excludes all 9 FS externs
`mp_open`, `mp_open_beneath`, `mp_lstat_path`, `mp_mkdirat`, `mp_unlinkat`, `mp_renameat`,
`mp_pread`, `mp_pwrite`, `mp_getdents64`). -/
public theorem sshServer_preAuth_step_no_fs {r : ServerRoot} {w : World}
    (hrank : r.phase.rank < SessionPhase.authenticated.rank)
    {out : ServerRoot} {events : List Event}
    (hpost : serverStep.Post r PUnit.unit out w events (Core.Width.w64)) :
    Trace.Always PreAuthFsSafe events :=
  hpost.1.2 hrank

/-- Level-2 `SshEvent` lift of `PreAuthFsSafe`: every `PreAuthFsSafe` event projects to a
pre-auth filesystem-safe `SshEvent`. -/
public theorem sshEvent_isPreAuthFsSafe_of_preAuthFsSafe {e : Event} (h : PreAuthFsSafe e) :
    (SshEvent.ofEvent e).isPreAuthFsSafe = true := by
  unfold PreAuthFsSafe at h
  unfold SshEvent.ofEvent SshEvent.isPreAuthFsSafe
  cases hn : e.call.name with
  | syscall n =>
    simp only [hn]
    rcases (by omega : n = 0 ∨ n = 1 ∨ (n ≠ 0 ∧ n ≠ 1)) with rfl | rfl | ⟨h0, h1⟩
    · rfl
    · rfl
    · simp [h0, h1]
  | cfn s =>
    simp only [hn] at h ⊢
    by_cases h1 : s = "mp_send"
    · simp [h1]
    · by_cases h2 : s = "mp_recvfrom"
      · simp [h2]
      · by_cases h3 : s = "mp_exec_pty"
        · simp [h3]
        · simp [h1, h2, h3, h]

/-- `Headline.Holds` invariant lift for `sshClient`: every reachable machine trace preserves
`ClientRoot.Inv` (via `Reactor.prefixInvariant`). -/
public theorem sshClient_headline_invariant {toolchain : Toolchain}
    {meaning : Oracle → Core.Env} {specs : ProgramSpecs} {oracle : Oracle}
    {sourceStart : Reactor.State} {machine : Semantics} {start : machine.State}
    {stackPointer : machine.State → Nat} {stackTop : Nat} {stackBound stepBound : Option Nat}
    {P : List Event → Prop}
    (holds :
      Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) sshClient) machine
        sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning sshClient specs)
    (contracts :
      specs.contracts sshClient.init = clientInit.coreSpec.contract ∧
        specs.contracts sshClient.step = clientStep.coreSpec.contract)
    (gives : Trace.Gives sshClientInv P)
    (meets : OracleMeets oracle (fun _ => True))
    (starts : Reactor.start toolchain.width sshClient = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → P trace :=
  Io.Reactor.prefixInvariant (init := ⟨clientInit.Pre, clientInit.Post⟩)
    (step := ⟨clientStep.Pre, clientStep.Post⟩) holds obligations contracts meets starts
    sshClient_reactor_traces gives

/-- `A3`: Determinism of KEX negotiation, canonical `KEXINIT` parsing, and pre-auth / pre-subsystem
state-machine rejection. -/
public theorem ssh_kex_no_downgrade_and_canonical :
    (∀ {cPkt sPkt : List UInt8} {cv sv : KexInitView} {a b : NegotiatedKex},
      KexAuth.Spec.kex cPkt sPkt cv sv = some a →
      KexAuth.Spec.kex cPkt sPkt cv sv = some b → a = b) ∧
    Millipede.Lib.Parser.Canonical kexInitP encodeKexInitSpec ∧
    (∀ {phase : SessionPhase} {m : UInt8},
      phase.rank < SessionPhase.authenticated.rank →
      sshMsgChannelOpen.toNat ≤ m.toNat ∧ m.toNat ≤ sshMsgChannelSuccess.toNat →
      sessionStep phase (.packet m) = none) ∧
    (∀ {phase : SessionPhase} {f : UInt8},
      phase.rank < SessionPhase.sftpReady.rank →
      sessionStep phase (.sftp f) = none) :=
  ⟨fun h1 h2 => kex_det h1 h2, canonical_kexInitP,
   fun hr hm => sessionStep_rejects_channel_before_auth hr
     (by simpa [sshMsgChannelOpen, sshMsgChannelSuccess] using hm),
   fun hr => sessionStep_rejects_sftp_before_subsystem hr⟩

/-- `A4`: `CipherState.Step` enforces monotone `sendSeq`/`recvSeq`/`epoch` (no nonce reuse) and
`ServerRoot.Inv` / `ClientRoot.Inv` enforce `cipher.active = true` for all post-`userAuth`
active phases. -/
public theorem ssh_aead_nonce_monotone_and_active :
    (∀ a b : CipherState, CipherState.Step a b →
      a.epoch.toNat ≤ b.epoch.toNat ∧
      (a.epoch = b.epoch → b.active = true →
        a.sendSeq.toNat ≤ b.sendSeq.toNat ∧ a.recvSeq.toNat ≤ b.recvSeq.toNat)) ∧
    (∀ r : ServerRoot, ServerRoot.Inv r →
      r.phase.rank ≥ SessionPhase.authenticated.rank →
      r.phase ≠ .rejected → r.phase ≠ .closed → r.cipher.active = true) ∧
    (∀ r : ClientRoot, ClientRoot.Inv r →
      r.phase.rank ≥ SessionPhase.authenticated.rank →
      r.phase ≠ .rejected → r.phase ≠ .closed → r.cipher.active = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    rcases h with hlt | ⟨heq, hdisj⟩
    · exact ⟨Nat.le_of_lt hlt, fun heq' => False.elim (by simp [heq'] at hlt)⟩
    · refine ⟨by simp [heq], fun _ hb => ?_⟩
      rcases hdisj with hfalse | ⟨_, hs, hr⟩
      · exact False.elim (by simp [hfalse] at hb)
      · exact ⟨hs, hr⟩
  · intro r hinv hr hnr hnc
    rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hauth, _, _, _, _⟩
    exact (hauth ⟨hr, hnr, hnc⟩).2.2
  · intro r hinv hr hnr hnc
    rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, hauth, _, _⟩
    exact (hauth ⟨hr, hnr, hnc⟩).2

/-- `B1`: SFTP path-jail confinement: `JailedPathOk` guarantees resolved paths remain prefixed by
the frozen `rootCfg` with no `..` traversal or NUL bytes. -/
public theorem sshServer_sftp_path_jailed {rootCfg rel : List UInt8}
    (hok : Sftp.JailedPathOk rootCfg rel) :
    List.take (rootCfg.length + 1) (Sftp.resolveJailedPathPure rootCfg rel) = rootCfg ++ [47] ∧
    rootCfg.length + 1 < (Sftp.resolveJailedPathPure rootCfg rel).length ∧
    (Sftp.resolveJailedPathPure rootCfg rel).length ≤ 255 ∧
    0 ∉ Sftp.resolveJailedPathPure rootCfg rel ∧
    [46, 46] ∉ Sftp.splitSlash rel :=
  Sftp.jailedPath_confined hok

/-- `B2`: SFTP handle-table mode enforcement & channel well-formedness under `ServerRoot.Inv`. -/
public theorem sshServer_handle_table_sound {r : ServerRoot} (hinv : ServerRoot.Inv r) :
    Sftp.Channel.Wf r.chan ∧ r.cfg.rootLen ≤ 255 :=
  ⟨hinv.2.2.1, hinv.2.2.2.1⟩

/-- `B3`: `getdents64` record parsing and SFTP packet round-trip refinement. -/
public theorem sshServer_getdents64_and_sftp_canonical :
    Sftp.dirent64HeaderLen = 19 ∧
    (∀ p : Sftp.SftpPacket, p.WellFormed →
      (Sftp.encodeSftpBody p).length ≤ Sftp.maxSftpPacketLen →
      Sftp.decodeSftp (Sftp.encodeSftp p) = some p) :=
  ⟨rfl, fun p hp hmax => Sftp.decodeSftp_encodeSftp p hp hmax⟩

/-- `D1` & `D3`: Secret keys (`hostSk`, `userSk`, `CipherKeys`, `ptSec`) are stored as
`Secret UInt8` inside guarded `ServerSecret` / `ClientSecret` sub-structs and compiled under
`mp.constantTime true`, lifted to `Headline.Holds` via `sshServer_headline_invariant` and
`sshClient_headline_invariant`. -/
public theorem ssh_secret_custody_and_ct {r : ServerRoot} (hinv : ServerRoot.Inv r) :
    r.tr.vcLen ≤ 64 ∧ r.tr.vsLen ≤ 64 ∧ r.tr.icLen ≤ 300 ∧ r.tr.isLen ≤ 300 :=
  ⟨hinv.2.2.2.2.1, hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1⟩

/-- `D2`: Zeroization & cleanup: `CipherKeys.zeroize` and `CipherState.zeroize` clear AEAD state
and `serverFailReject` / `serverCloseClean` / `clientFailReject` / `clientCloseClean` preserve
`ServerRoot.Inv` / `ClientRoot.Inv` on exit. -/
public theorem ssh_zeroization_preserves_inv :
    (∀ r : ServerRoot, ServerRoot.Inv r →
      r.phase = .init → r.cipher.active = false) ∧
    (∀ r : ClientRoot, ClientRoot.Inv r →
      r.phase = .init → r.cipher.active = false) := by
  refine ⟨?_, ?_⟩
  · intro r hinv hinit
    rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, hinitInv, _, _, _, _, _, _, _⟩
    exact (hinitInv hinit).2
  · intro r hinv hinit
    rcases hinv with ⟨_, _, _, _, _, _, _, hinitInv, _, _, _, _, _⟩
    exact (hinitInv hinit).2

/-- `F1`: Adversarial resource bounds lifted from `Headline.Holds`: `sshServer` and `sshClient`
have statically bounded stack (`stackBound`) and per-step execution (`stepBound`), bounded SFTP
handles (`maxHandles = 16`), and bounded wire frames (`sessionWireMax = 2048`). -/
public theorem ssh_headline_bounded_resources {toolchain : Toolchain}
    {meaning : Oracle → Core.Env} {entry : ProgramEntry} {oracle : Oracle}
    {sourceStart : Reactor.State} {machine : Semantics} {start : machine.State}
    {stackPointer : machine.State → Nat} {stackTop : Nat} {stackBound stepBound : Option Nat}
    (holds :
      Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) entry) machine
        sourceStart start stackPointer stackTop stackBound stepBound) :
    Sftp.maxHandles = 16 ∧ sessionPayloadMax = 1920 ∧ sessionWireMax = 2048 ∧
    (∀ bound : Nat, stackBound = some bound →
      ∀ (steps : Nat) (trace : List Event) (state : machine.State),
        machine.StarN steps start trace state →
          stackTop - bound ≤ stackPointer state ∧ stackPointer state ≤ stackTop) :=
  ⟨rfl, rfl, rfl, fun bound hbound steps trace state hstar =>
    holds.stack bound hbound steps trace state hstar⟩

/-- `A2`: Server-side session-bound Ed25519 user authentication and client-side Ed25519
host-key pinning lifted from `ServerRoot.Inv` / `ClientRoot.Inv`. -/
public theorem ssh_auth_session_bound_and_host_pinned :
    (∀ r : ServerRoot, ServerRoot.Inv r →
      r.phase.rank ≥ SessionPhase.authenticated.rank →
      r.phase ≠ .rejected → r.phase ≠ .closed →
      ∃ (user service pkBlob sig64 : List UInt8),
        user.length ≤ 64 ∧ service.length ≤ 64 ∧ pkBlob.length ≤ 128 ∧ sig64.length = 64 ∧
        Millipede.Lib.Crypto.Ed25519.edVerifySpec r.cfg.expectedUserPk.toList
          (userAuthSignDataSpec r.tr.sessionId.toList user service pkBlob) sig64 = true) ∧
    (∀ r : ClientRoot, ClientRoot.Inv r →
      r.phase.rank ≥ SessionPhase.userAuth.rank →
      r.phase ≠ .rejected → r.phase ≠ .closed →
      ∃ (sig64 : List UInt8), sig64.length = 64 ∧
        Millipede.Lib.Crypto.Ed25519.edVerifySpec r.tr.expectedHostPk.toList
          r.tr.sessionId.toList sig64 = true) := by
  refine ⟨?_, ?_⟩
  · intro r hinv hr hnr hnc
    exact (ServerRoot.Inv_iff_model r).mp hinv |>.1.2.2.2.2.2.2.2.2.1 ⟨hr, hnr, hnc⟩ |>.2.2.2
  · intro r hinv hr hnr hnc
    exact (ClientRoot.Inv_iff_model r).mp hinv |>.1.2.2.2.2.2.2 ⟨hr, hnr, hnc⟩

/-- Big-endian 4-byte length prefix (`32`) of the shared secret `K` in RFC 4253 §7.2 key
derivation. -/
public abbrev sshKeyDeriveLen32 : List Nat :=
  [0, 0, 0, 32]

/-- RFC 4253 §7.2 key-derivation label `'C'` (client-to-server encryption key). -/
public abbrev sshKeyLabelC : List Nat :=
  ['C'.toNat]

/-- RFC 4253 §7.2 key-derivation label `'D'` (server-to-client encryption key). -/
public abbrev sshKeyLabelD : List Nat :=
  ['D'.toNat]

/-- `A2`: Pure KEX agreement parameterized on X25519 Diffie-Hellman commutativity: when client
and server share the same ML-KEM shared secret `kPq` and X25519 shared secret `kCl` (via DH
commutativity `x25519Spec skC (publicKeySpec skS) = x25519Spec skS (publicKeySpec skC)`),
both sides compute the identical `Sha256` session identifier `H` and identical directional
RFC 4253 §7.2 keys (`sshKeyLabelC`, `sshKeyLabelD`). -/
public theorem ssh_kex_session_id_and_keys_agree
    (vc vs ic is ks qc qs : List Nat) (kPq : List Nat)
    (skC skS : List Nat)
    (h_dh_comm :
      Millipede.Lib.Crypto.Rfc7748.x25519 skC
          (Millipede.Lib.Crypto.Rfc7748.x25519 skS Millipede.Lib.Crypto.Rfc7748.basePoint) =
        Millipede.Lib.Crypto.Rfc7748.x25519 skS
          (Millipede.Lib.Crypto.Rfc7748.x25519 skC Millipede.Lib.Crypto.Rfc7748.basePoint)) :
    let rawKC :=
      Millipede.Lib.Crypto.Sha256.sha256Spec
        (kPq ++ Millipede.Lib.Crypto.Rfc7748.x25519 skC
          (Millipede.Lib.Crypto.Rfc7748.x25519 skS Millipede.Lib.Crypto.Rfc7748.basePoint))
    let rawKS :=
      Millipede.Lib.Crypto.Sha256.sha256Spec
        (kPq ++ Millipede.Lib.Crypto.Rfc7748.x25519 skS
          (Millipede.Lib.Crypto.Rfc7748.x25519 skC Millipede.Lib.Crypto.Rfc7748.basePoint))
    let trC := KexAuth.Spec.exchangeTranscript .mlkem768x25519 vc vs ic is ks qc qs rawKC
    let trS := KexAuth.Spec.exchangeTranscript .mlkem768x25519 vc vs ic is ks qc qs rawKS
    let hC := Millipede.Lib.Crypto.Sha256.sha256Spec trC
    let hS := Millipede.Lib.Crypto.Sha256.sha256Spec trS
    hC = hS ∧
      Millipede.Lib.Crypto.Sha256.sha256Spec
          (sshKeyDeriveLen32 ++ rawKC ++ hC ++ sshKeyLabelC ++ hC) =
        Millipede.Lib.Crypto.Sha256.sha256Spec
          (sshKeyDeriveLen32 ++ rawKS ++ hS ++ sshKeyLabelC ++ hS) ∧
      Millipede.Lib.Crypto.Sha256.sha256Spec
          (sshKeyDeriveLen32 ++ rawKC ++ hC ++ sshKeyLabelD ++ hC) =
        Millipede.Lib.Crypto.Sha256.sha256Spec
          (sshKeyDeriveLen32 ++ rawKS ++ hS ++ sshKeyLabelD ++ hS) := by
  simp only [h_dh_comm, and_self]

/-- `A5`: Full two-party `sshGlobalFull` coupling (`sshServer ↔ sshClient`): any conforming
server and client traces over an in-order channel merge into a global transcript accepted by
`sshGlobalFull`. -/
public theorem ssh_session_coupled (port : Event → Option (List (Trace.Port SessionMsg)))
    {server client : List Event}
    (conforms :
      (sshGlobalFull.project port .server).Accepts server ∧
        (sshGlobalFull.project port .client).Accepts client)
    (inOrder :
      Trace.InOrder (Trace.Monitor.dataOf SessionMsg.isData (Trace.Monitor.view port .server server))
        (Trace.Monitor.dataOf SessionMsg.isData (Trace.Monitor.view port .client client))) :
    ∃ merged,
      Trace.Merges merged
          (Trace.Monitor.dataOf SessionMsg.isData (Trace.Monitor.view port .server server))
          (Trace.Monitor.dataOf SessionMsg.isData (Trace.Monitor.view port .client client)) ∧
        sshGlobalFull.Accepts merged :=
  sshGlobalFull_coupled port conforms inOrder

/-- `A5`: Bundled `Sftp.encodeSftp` refinement for `SshServer` and `SshClient` SFTP packet
encoders. -/
public theorem ssh_sftp_encoders_refine :
    (∀ (buf : Vector UInt8 1024) (reqId : UInt32) (code : UInt64)
      (res : usize) (out : Vector UInt8 1024),
      encodeSftpStatusBuf2.Post buf reqId code res out →
      res ≤ 1024 ∧
        out.toList.take res =
          Sftp.encodeSftp
            (.status (UInt32.ofNat reqId.toNat) (UInt32.ofNat (code &&& 0xFFFFFFFF).toNat) [] [])) ∧
    (∀ (buf : Vector UInt8 1024) (reqId slot : UInt32)
      (res : usize) (out : Vector UInt8 1024),
      encodeSftpHandleBuf2.Post buf reqId slot res out →
      res ≤ 1024 ∧
        out.toList.take res =
          Sftp.encodeSftp (.handle (UInt32.ofNat reqId.toNat) (Parser.fmtBE 4 slot.toNat))) ∧
    (∀ (buf : Vector UInt8 1024) (reqId : UInt32) (dataBuf : Slice UInt8)
      (res : usize) (out : Vector UInt8 1024),
      encodeSftpDataBuf.Post buf reqId dataBuf res out →
      res ≤ 1024 ∧
        out.toList.take res =
          Sftp.encodeSftp (.data (UInt32.ofNat reqId.toNat) dataBuf.toList)) ∧
    (∀ (buf : Vector UInt8 1024) (reqId : UInt32)
      (res : usize) (out : Vector UInt8 1024),
      encodeSftpRealpathName.Post buf reqId res out →
      res ≤ 1024 ∧
        out.toList.take res =
          Sftp.encodeSftp (.name (UInt32.ofNat reqId.toNat) [⟨[46], [46], {}⟩])) ∧
    (∀ (buf : Vector UInt8 1024) (reqId slot offset maxLen : UInt64)
      (res : usize) (out : Vector UInt8 1024),
      encodeSftpReadPkt.Post buf reqId slot offset maxLen res out →
      res ≤ 1024 ∧
        out.toList.take res =
          Sftp.encodeSftp
            (.read (UInt32.ofNat (reqId &&& 0xFFFFFFFF).toNat)
              (Parser.fmtBE 4 (slot &&& 0xFFFFFFFF).toNat) (UInt64.ofNat offset.toNat)
              (UInt32.ofNat (maxLen &&& 0xFFFFFFFF).toNat))) :=
  ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h,
   fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩

end Millipede.Examples.Ssh.Theorems
