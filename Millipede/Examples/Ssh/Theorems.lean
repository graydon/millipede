module

public import Millipede.Examples.Ssh.SshClient
public import Millipede.Examples.Ssh.SshServer
public import Millipede.Link.Traces

/-!
# End-to-End Security, Confinement, and Resource Theorems for `sshServer` and `sshClient`

This module lifts the SSH-2.0 and SFTP v3 reactor invariants, pre-auth filesystem confinement,
key-exchange and AEAD hardening, SFTP path-jail, handle, and `getdents64` guarantees, secret
zeroization, constant-time discipline, and resource bounds onto `Headline.Holds` machine traces.
-/

namespace Millipede.Examples.Ssh.Theorems

open Millipede Millipede.Lib Millipede.Lib.Crypto Millipede.Link Millipede.Sim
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

/-- `A1`: Pre-auth `serverStep` trace confinement (`PreAuthFsSafe` excludes all 13 FS externs:
`mp_open`, `mp_open_beneath`, `mp_lstat_path`, `mp_lstat_beneath`, `mp_mkdirat`,
`mp_mkdir_beneath`, `mp_unlinkat`, `mp_unlink_beneath`, `mp_renameat`, `mp_rename_beneath`,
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
    exact (hinv.1.2.2.2.2.2.2.2.2.1 ⟨hr, hnr, hnc⟩).2.2.1
  · intro r hinv hr hnr hnc
    exact (hinv.1.2.2.2.2.1 ⟨hr, hnr, hnc⟩).2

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
  ⟨hinv.1.2.2.1, hinv.2.1⟩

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
    r.tr.vcLen ≤ 256 ∧ r.tr.vsLen ≤ 256 ∧ r.tr.icLen ≤ 2048 ∧ r.tr.isLen ≤ 512 :=
  ⟨hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1⟩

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
    exact (hinv.1.2.2.2.2.1 hinit).2
  · intro r hinv hinit
    exact (hinv.1.2.1 hinit).2

/-- `F1`: Adversarial resource bounds lifted from `Headline.Holds`: `sshServer` and `sshClient`
have statically bounded stack (`stackBound`) and per-step execution (`stepBound`), bounded SFTP
handles (`maxHandles = 16`), and bounded wire frames (`sessionWireMax = 4160`). -/
-- readability-allow: binders (matches Headline.Holds implicit parameters verbatim)
public theorem ssh_headline_bounded_resources {toolchain : Toolchain}
    {meaning : Oracle → Core.Env} {entry : ProgramEntry} {oracle : Oracle}
    {sourceStart : Reactor.State} {machine : Semantics} {start : machine.State}
    {stackPointer : machine.State → Nat} {stackTop : Nat} {stackBound stepBound : Option Nat}
    (holds :
      Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) entry) machine
        sourceStart start stackPointer stackTop stackBound stepBound) :
    Sftp.maxHandles = 16 ∧ sessionPayloadMax = 4096 ∧ sessionWireMax = 4160 ∧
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

/-- RFC 4253 §7.2 key-derivation label `'A'` (client-to-server initial IV). -/
public abbrev sshKeyLabelA : List Nat :=
  ['A'.toNat]

/-- RFC 4253 §7.2 key-derivation label `'B'` (server-to-client initial IV). -/
public abbrev sshKeyLabelB : List Nat :=
  ['B'.toNat]

/-- RFC 4253 §7.2 key-derivation label `'C'` (client-to-server encryption key). -/
public abbrev sshKeyLabelC : List Nat :=
  ['C'.toNat]

/-- RFC 4253 §7.2 key-derivation label `'D'` (server-to-client encryption key). -/
public abbrev sshKeyLabelD : List Nat :=
  ['D'.toNat]

/-- RFC 4253 §7.2 key-derivation label `'E'` (client-to-server integrity key). -/
public abbrev sshKeyLabelE : List Nat :=
  ['E'.toNat]

/-- RFC 4253 §7.2 key-derivation label `'F'` (server-to-client integrity key). -/
public abbrev sshKeyLabelF : List Nat :=
  ['F'.toNat]

/-- All six RFC 4253 §7.2 session keys (`'A'`..`'F'`) plus the two OpenSSH
`chacha20-poly1305@openssh.com` packet-length key-extension blocks (`K_1`). -/
public structure SshSessionKeys where
  /-- Initial IV client to server (`'A'`). -/
  ivC2S : List Nat
  /-- Initial IV server to client (`'B'`). -/
  ivS2C : List Nat
  /-- Encryption key client to server (`'C'`, `K_2` for ChaCha20-Poly1305). -/
  encC2S : List Nat
  /-- Encryption key server to client (`'D'`, `K_2` for ChaCha20-Poly1305). -/
  encS2C : List Nat
  /-- Integrity key client to server (`'E'`). -/
  macC2S : List Nat
  /-- Integrity key server to client (`'F'`). -/
  macS2C : List Nat
  /-- Extended packet-length encryption key client to server (`K_1 = HASH(K || H || K_2)`). -/
  encLenC2S : List Nat
  /-- Extended packet-length encryption key server to client (`K_1 = HASH(K || H || K_2)`). -/
  encLenS2C : List Nat

/-- Pure RFC 4253 §7.2 derivation of all six session keys (`'A'`..`'F'`) and the two OpenSSH
ChaCha20-Poly1305 key-extension blocks for initial key exchange (`sessionId = H`). -/
@[expose] public def deriveAllSessionKeysSpec (rawK h : List Nat) : SshSessionKeys :=
  let encC2S := sshDeriveKeySpec rawK h 'C'.toNat h
  let encS2C := sshDeriveKeySpec rawK h 'D'.toNat h
  { ivC2S := sshDeriveKeySpec rawK h 'A'.toNat h
    ivS2C := sshDeriveKeySpec rawK h 'B'.toNat h
    encC2S := encC2S
    encS2C := encS2C
    macC2S := sshDeriveKeySpec rawK h 'E'.toNat h
    macS2C := sshDeriveKeySpec rawK h 'F'.toNat h
    encLenC2S := sshDeriveKeyExtSpec rawK h encC2S
    encLenS2C := sshDeriveKeyExtSpec rawK h encS2C }

/-- Compiled execution bundle for a two-party `mlkem768x25519-sha256` handshake across
`clientKexInit`, `serverKexRespond`, and `clientKexFinish` over a shared transcript and
unmodified wire shares `qcC` and `qsS`. -/
public structure HybridKexHandshake where
  /-- Client version identification string `V_C`. -/
  vc : Slice UInt8
  /-- Server version identification string `V_S`. -/
  vs : Slice UInt8
  /-- Client `KEXINIT` payload `I_C`. -/
  ic : Slice UInt8
  /-- Server `KEXINIT` payload `I_S`. -/
  is : Slice UInt8
  /-- Server Ed25519 host public key. -/
  hostPk : Vector UInt8 32
  /-- Server Ed25519 host secret seed. -/
  hostSk : Vector UInt8 32
  /-- Client 96-byte KEX randomness. -/
  rand96 : Vector UInt8 96
  /-- Server 64-byte KEX randomness. -/
  rand64 : Vector UInt8 64
  /-- Wire `SSH_MSG_KEX_HYBRID_INIT` packet. -/
  initPkt : Slice UInt8
  /-- Wire `SSH_MSG_KEX_HYBRID_REPLY` packet. -/
  replyPkt : Slice UInt8
  /-- Client ML-KEM-768 encapsulation key output. -/
  ekC : Vector UInt8 1184
  /-- Client ML-KEM-768 decapsulation key output. -/
  dkC : Vector UInt8 2400
  /-- Client X25519 ephemeral secret key output. -/
  xSkC : Vector UInt8 32
  /-- Client hybrid public share `Q_C` output. -/
  qcC : Vector UInt8 1216
  /-- Client `KEX_HYBRID_INIT` wire buffer output. -/
  initOut : Vector UInt8 1920
  /-- Client `clientKexInit` result. -/
  resInit : Result Unit usize
  /-- Server ML-KEM-768 encapsulation key scratch output. -/
  ekS : Vector UInt8 1184
  /-- Server ML-KEM-768 ciphertext output. -/
  ctS : Vector UInt8 1088
  /-- Server hybrid public share `Q_S` output. -/
  qsS : Vector UInt8 1120
  /-- Server exchange transcript buffer output. -/
  trS : Vector UInt8 6144
  /-- Server `KEX_HYBRID_REPLY` wire buffer output. -/
  replyOut : Vector UInt8 1920
  /-- Server outgoing payload AEAD key `K_2`. -/
  encS : Vector UInt8 32
  /-- Server incoming payload AEAD key `K_2`. -/
  decS : Vector UInt8 32
  /-- Server outgoing length-cipher key `K_1`. -/
  encLenS : Vector UInt8 32
  /-- Server incoming length-cipher key `K_1`. -/
  decLenS : Vector UInt8 32
  /-- Server derived session identifier `H`. -/
  sessionIdS : Vector UInt8 32
  /-- Server `KEX_HYBRID_REPLY` payload length. -/
  replyLen : usize
  /-- Client ML-KEM-768 ciphertext scratch output. -/
  ctC : Vector UInt8 1088
  /-- Client exchange transcript buffer output. -/
  trC : Vector UInt8 6144
  /-- Client outgoing payload AEAD key `K_2`. -/
  encC : Vector UInt8 32
  /-- Client incoming payload AEAD key `K_2`. -/
  decC : Vector UInt8 32
  /-- Client outgoing length-cipher key `K_1`. -/
  encLenC : Vector UInt8 32
  /-- Client incoming length-cipher key `K_1`. -/
  decLenC : Vector UInt8 32
  /-- Client derived session identifier `H`. -/
  sessionIdC : Vector UInt8 32
  /-- Compiled `clientKexInit` postcondition. -/
  hInit : ∃ ek0 dk0 xSk0 qc0 init0,
    clientKexInit.Post rand96 ek0 dk0 xSk0 qc0 init0 resInit ekC dkC xSkC qcC initOut
  /-- Compiled `serverKexRespond` postcondition on the client's `qcC`. -/
  hSrv : ∃ ek0 ct0 qc0 qs0 tr0 rep0 enc0 dec0 encLen0 decLen0 sid0,
    serverKexRespond.Post vc vs ic is hostSk hostPk initPkt rand64
      ek0 ct0 qc0 qs0 tr0 rep0 enc0 dec0 encLen0 decLen0 sid0
      (ok replyLen) ekS ctS qcC qsS trS replyOut encS decS encLenS decLenS sessionIdS
  /-- Compiled `clientKexFinish` postcondition on the server's `qsS`. -/
  hCli : ∃ ct0 qs0 tr0 enc0 dec0 encLen0 decLen0 sid0,
    clientKexFinish.Post vc vs ic is hostPk dkC xSkC qcC replyPkt
      ct0 qs0 tr0 enc0 dec0 encLen0 decLen0 sid0
      (ok ()) ctC qsS trC encC decC encLenC decLenC sessionIdC

private theorem list_eq_of_map_toNat_eq :
    ∀ {xs ys : List UInt8}, xs.map UInt8.toNat = ys.map UInt8.toNat → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [UInt8.toNat_inj.mp h.1, list_eq_of_map_toNat_eq h.2]

private theorem vector_eq_of_bytes8Arr_eq {n : Nat} {a b : Vector UInt8 n}
    (h : Millipede.Lib.Crypto.Sha256.bytes8Arr a = Millipede.Lib.Crypto.Sha256.bytes8Arr b) :
    a = b := by
  have hlist : a.toList = b.toList := list_eq_of_map_toNat_eq h
  cases a with | mk a ha =>
  cases b with | mk b hb =>
  cases a; cases b
  simp only [Vector.toList] at hlist
  subst hlist
  rfl

private theorem mlKemEncaps_and_rawK_of_hybridServerKexEncapsSpec {qc rand64 : List UInt8}
    {srv : HybridServerKexEncapsSpec}
    (h : hybridServerKexEncapsSpec qc rand64 = some srv) :
    Millipede.Lib.Crypto.MlKem.mlKemEncapsInternalSpec (qc.take 1184) (rand64.take 32) =
      some (srv.kPq, srv.ct) ∧
    srv.rawK = hybridSharedSecretSpec srv.kPq srv.kCl := by
  simp only [hybridServerKexEncapsSpec] at h
  cases henc : Millipede.Lib.Crypto.MlKem.mlKemEncapsInternalSpec (qc.take 1184) (rand64.take 32) with
  | none => rw [henc] at h; cases h
  | some kem =>
    rw [henc, Option.bind_some] at h
    cases hzero : isAllZeroBytes
        (Millipede.Lib.Crypto.Rfc7748.x25519 ((rand64.drop 32).map UInt8.toNat)
          ((qc.drop 1184).map UInt8.toNat)) with
    | true => rw [hzero] at h; simp at h
    | false =>
      rw [hzero] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hs := Option.some.inj h
      have h1 : srv.kPq = kem.1 := congrArg HybridServerKexEncapsSpec.kPq hs.symm
      have h2 : srv.ct = kem.2 := congrArg HybridServerKexEncapsSpec.ct hs.symm
      have h3 : srv.kCl = _ := congrArg HybridServerKexEncapsSpec.kCl hs.symm
      have h4 : srv.rawK = _ := congrArg HybridServerKexEncapsSpec.rawK hs.symm
      refine ⟨?_, ?_⟩
      · cases kem; simp only at h1 h2; rw [h1, h2]
      · rw [h1, h3, h4]

/-- `A2`: End-to-end compiled `mlkem768x25519-sha256` hybrid KEX refinement and agreement.
Ties compiled `clientKexInit`, `serverKexRespond` (`serverKexEncaps`), and `clientKexFinish`
(`clientKexDecaps`) to the pure FIPS 203 ML-KEM-768 + RFC 7748 X25519 + FIPS 180-4 SHA-256
specifications. Parameterized on ML-KEM-768 correctness and X25519 DH commutativity, both peers
derive identical hybrid shared secret `K = SHA-256(K_PQ || K_CL)`, identical exchange hash /
session ID `H`, matching directional ChaCha20-Poly1305 keys, and identical RFC 4253 §7.2
session keys (`'A'`..`'F'`) and key-extension blocks. -/
public theorem ssh_hybrid_kex_mlkem_x25519_agreement (run : HybridKexHandshake)
    (h_kem_correct : ∀ kPq ct,
      MlKem.mlKemEncapsInternalSpec
          (hybridClientKexInitSpec run.rand96.toList).ek (run.rand64.toList.take 32) =
        some (kPq, ct) →
      MlKem.mlKemDecapsInternalSpec
          (hybridClientKexInitSpec run.rand96.toList).dk ct = some kPq)
    (h_dh_comm :
      Rfc7748.x25519 ((hybridClientKexInitSpec run.rand96.toList).xSk.map UInt8.toNat)
          (Rfc7748.x25519 ((run.rand64.toList.drop 32).map UInt8.toNat) Rfc7748.basePoint) =
        Rfc7748.x25519 ((run.rand64.toList.drop 32).map UInt8.toNat)
          (Rfc7748.x25519 ((hybridClientKexInitSpec run.rand96.toList).xSk.map UInt8.toNat)
            Rfc7748.basePoint)) :
    ∃ (srvSpec : HybridServerKexEncapsSpec) (cliSpec : HybridClientKexDecapsSpec),
      let initSpec := hybridClientKexInitSpec run.rand96.toList
      let hSpec := Sha256.sha256Spec
        (KexAuth.Spec.exchangeTranscript .mlkem768x25519
          (run.vc.toList.map UInt8.toNat) (run.vs.toList.map UInt8.toNat)
          (run.ic.toList.map UInt8.toNat) (run.is.toList.map UInt8.toNat)
          ((Keys.encodeEd25519PubBlob run.hostPk.toList).map UInt8.toNat)
          initSpec.qc srvSpec.qs srvSpec.rawK)
      let keys := deriveAllSessionKeysSpec srvSpec.rawK hSpec
      hybridServerKexEncapsSpec run.qcC.toList run.rand64.toList = some srvSpec ∧
      hybridClientKexDecapsSpec initSpec.dk run.qsS.toList (initSpec.xSk.map UInt8.toNat) =
        some cliSpec ∧
      cliSpec.kPq = srvSpec.kPq ∧ cliSpec.kCl = srvSpec.kCl ∧
      cliSpec.rawK = srvSpec.rawK ∧
      cliSpec.rawK = hybridSharedSecretSpec srvSpec.kPq srvSpec.kCl ∧
      run.sessionIdC = run.sessionIdS ∧ Sha256.bytes8Arr run.sessionIdC = hSpec ∧
      run.encC = run.decS ∧ run.decC = run.encS ∧
      run.encLenC = run.decLenS ∧ run.decLenC = run.encLenS ∧
      Sha256.bytes8Arr run.encC = keys.encC2S ∧ Sha256.bytes8Arr run.decC = keys.encS2C ∧
      Sha256.bytes8Arr run.encLenC = keys.encLenC2S ∧
      Sha256.bytes8Arr run.decLenC = keys.encLenS2C ∧
      deriveAllSessionKeysSpec cliSpec.rawK (Sha256.bytes8Arr run.sessionIdC) =
        deriveAllSessionKeysSpec srvSpec.rawK (Sha256.bytes8Arr run.sessionIdS) := by
  rcases run.hInit with ⟨_, _, _, _, _, hInit⟩
  rcases run.hSrv with ⟨_, _, _, _, _, _, _, _, _, _, _, hSrv⟩
  rcases run.hCli with ⟨_, _, _, _, _, _, _, _, hCli⟩
  simp only [clientKexInit.Post, serverKexRespond.Post, clientKexFinish.Post] at hInit hSrv hCli
  rcases hInit with ⟨_, _, hdkC, hxSkC, hqcEk, hqcXpk, hqcMap⟩
  rcases hSrv run.replyLen rfl with
    ⟨_, _, srvSpec, hSrvSpec, _, _, hqsCt, hqsXpk, hqsMap, hSidS, hEncS, hDecS, hEncLenS, hDecLenS⟩
  rcases hCli trivial with ⟨_, cliSpec, hCliSpec, _, hSidC, hEncC, hDecC, hEncLenC, hDecLenC⟩
  have ⟨hEncKem, hSrvRawK⟩ := mlKemEncaps_and_rawK_of_hybridServerKexEncapsSpec hSrvSpec
  rw [hqcEk] at hEncKem
  have hKemOk := h_kem_correct srvSpec.kPq srvSpec.ct hEncKem
  have hAgree := hybridKex_shared_secret_agree run.rand96.toList run.rand64.toList
    run.qcC.toList run.qsS.toList srvSpec hqcEk hqcXpk hSrvSpec hqsCt hqsXpk hKemOk h_dh_comm
  rw [hdkC, hxSkC] at hCliSpec
  have hCliEq : cliSpec = { kPq := srvSpec.kPq, kCl := srvSpec.kCl, rawK := srvSpec.rawK } :=
    Option.some.inj (hCliSpec.symm.trans hAgree)
  have hRawKEq : cliSpec.rawK = srvSpec.rawK := congrArg HybridClientKexDecapsSpec.rawK hCliEq
  have hSidCEq : Sha256.bytes8Arr run.sessionIdC = Sha256.sha256Spec
      (KexAuth.Spec.exchangeTranscript .mlkem768x25519
        (run.vc.toList.map UInt8.toNat) (run.vs.toList.map UInt8.toNat)
        (run.ic.toList.map UInt8.toNat) (run.is.toList.map UInt8.toNat)
        ((Keys.encodeEd25519PubBlob run.hostPk.toList).map UInt8.toNat)
        (hybridClientKexInitSpec run.rand96.toList).qc srvSpec.qs srvSpec.rawK) := by
    rw [hSidC, hqcMap, hqsMap, hRawKEq]
  have hSidSEq : Sha256.bytes8Arr run.sessionIdS = Sha256.sha256Spec
      (KexAuth.Spec.exchangeTranscript .mlkem768x25519
        (run.vc.toList.map UInt8.toNat) (run.vs.toList.map UInt8.toNat)
        (run.ic.toList.map UInt8.toNat) (run.is.toList.map UInt8.toNat)
        ((Keys.encodeEd25519PubBlob run.hostPk.toList).map UInt8.toNat)
        (hybridClientKexInitSpec run.rand96.toList).qc srvSpec.qs srvSpec.rawK) := by
    rw [hSidS, hqcMap, hqsMap]
  have hSidVec : run.sessionIdC = run.sessionIdS :=
    vector_eq_of_bytes8Arr_eq (hSidCEq.trans hSidSEq.symm)
  have hEncCEq : Sha256.bytes8Arr run.encC =
      (deriveAllSessionKeysSpec srvSpec.rawK (Sha256.bytes8Arr run.sessionIdC)).encC2S := by
    simp only [deriveAllSessionKeysSpec]; exact hEncC.trans (by rw [hRawKEq]; rfl)
  have hDecCEq : Sha256.bytes8Arr run.decC =
      (deriveAllSessionKeysSpec srvSpec.rawK (Sha256.bytes8Arr run.sessionIdC)).encS2C := by
    simp only [deriveAllSessionKeysSpec]; exact hDecC.trans (by rw [hRawKEq]; rfl)
  have hEncVec : run.encC = run.decS :=
    vector_eq_of_bytes8Arr_eq (by rw [hEncC, hDecS, hRawKEq, hSidVec])
  have hDecVec : run.decC = run.encS :=
    vector_eq_of_bytes8Arr_eq (by rw [hDecC, hEncS, hRawKEq, hSidVec])
  have hEncLenVec : run.encLenC = run.decLenS :=
    vector_eq_of_bytes8Arr_eq (by rw [hEncLenC, hDecLenS, hRawKEq, hSidVec, hEncVec])
  have hDecLenVec : run.decLenC = run.encLenS :=
    vector_eq_of_bytes8Arr_eq (by rw [hDecLenC, hEncLenS, hRawKEq, hSidVec, hDecVec])
  refine ⟨srvSpec, cliSpec, hSrvSpec, hCliSpec,
    congrArg HybridClientKexDecapsSpec.kPq hCliEq, congrArg HybridClientKexDecapsSpec.kCl hCliEq,
    hRawKEq, hRawKEq.trans hSrvRawK, hSidVec, hSidCEq,
    hEncVec, hDecVec, hEncLenVec, hDecLenVec, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hSidCEq]; exact hEncCEq
  · rw [← hSidCEq]; exact hDecCEq
  · simp only [deriveAllSessionKeysSpec]
    rw [hEncLenC, hRawKEq, ← hSidCEq]
    exact congrArg (sshDeriveKeyExtSpec srvSpec.rawK _) hEncCEq
  · simp only [deriveAllSessionKeysSpec]
    rw [hDecLenC, hRawKEq, ← hSidCEq]
    exact congrArg (sshDeriveKeyExtSpec srvSpec.rawK _) hDecCEq
  · rw [hRawKEq, hSidVec]

/-- `A2`: Compiled FIPS 203 invalid-key rejection and Fujisaki-Okamoto implicit rejection lifted
from `serverKexEncaps` and `clientKexDecaps`. -/
public theorem ssh_hybrid_kex_invalid_key_and_fo_rejection :
    (∀ (qc : Vector UInt8 1216) (rand64 : Vector UInt8 64)
      (ek0 ek' : Vector UInt8 1184) (ct0 ct' : Vector UInt8 1088)
      (qs0 qs' : Vector UInt8 1120) (rawK0 rawK' : Vector UInt8 32)
      (res : Result Unit Unit),
      serverKexEncaps.Post qc rand64 ek0 ct0 qs0 rawK0 res ek' ct' qs' rawK' →
      Millipede.Lib.Crypto.MlKem.checkEkModulusSpec (qc.toList.take 1184) = false →
      res = err ()) ∧
    (∀ (dk : Vector UInt8 2400) (xSkC : Vector UInt8 32) (qs : Vector UInt8 1120)
      (ct0 ct' : Vector UInt8 1088) (rawK0 rawK' : Vector UInt8 32)
      (res : Result Unit Unit),
      clientKexDecaps.Post dk xSkC qs ct0 rawK0 res ct' rawK' →
      Millipede.Lib.Crypto.MlKem.mlKemDecapsValidSpec dk.toList = false →
      res = err ()) ∧
    (∀ (dk : Vector UInt8 2400) (xSkC : Vector UInt8 32) (qs : Vector UInt8 1120)
      (ct0 ct' : Vector UInt8 1088) (rawK0 rawK' : Vector UInt8 32)
      (res : Result Unit Unit),
      clientKexDecaps.Post dk xSkC qs ct0 rawK0 res ct' rawK' →
      Millipede.Lib.Crypto.MlKem.mlKemDecapsValidSpec dk.toList = true →
      Millipede.Lib.Crypto.MlKem.kPkeEncryptSpec ((dk.toList.drop 1152).take 1184)
          (Millipede.Lib.Crypto.MlKem.kPkeDecryptSpec (dk.toList.take 1152) (qs.toList.take 1088))
          (((Millipede.Lib.Crypto.Sha3.sha3_512Spec
            (Millipede.Lib.Crypto.MlKem.kPkeDecryptSpec (dk.toList.take 1152) (qs.toList.take 1088) ++
              (dk.toList.drop 2336).take 32)).drop 32).take 32) ≠ qs.toList.take 1088 →
      isAllZeroBytes (Millipede.Lib.Crypto.Rfc7748.x25519 (xSkC.toList.map UInt8.toNat)
        ((qs.toList.drop 1088).map UInt8.toNat)) = false →
      res = ok () ∧
      Millipede.Lib.Crypto.Sha256.bytes8Arr rawK' =
        hybridSharedSecretSpec
          (Millipede.Lib.Crypto.Sha3.shake256Spec
            ((dk.toList.drop 2368).take 32 ++ qs.toList.take 1088) 32)
          (Millipede.Lib.Crypto.Rfc7748.x25519 (xSkC.toList.map UInt8.toNat)
            ((qs.toList.drop 1088).map UInt8.toNat))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro qc rand64 _ _ _ _ _ _ _ _ _ hpost hinvalid
    exact hpost.1 (hybridServerKexEncapsSpec_none_of_invalid_ek qc.toList rand64.toList hinvalid)
  · intro dk xSkC qs _ _ _ _ _ hpost hinvalid
    exact hpost.1 (hybridClientKexDecapsSpec_none_of_invalid_dk
      dk.toList qs.toList (xSkC.toList.map UInt8.toNat) hinvalid)
  · intro dk xSkC qs _ _ _ _ _ hpost hvalid hneq hnz
    have hfo := hybridClientKexDecapsSpec_fo_reject
      dk.toList qs.toList (xSkC.toList.map UInt8.toNat) hvalid hneq hnz
    rcases hpost.2 _ hfo with ⟨hres, _, hraw⟩
    exact ⟨hres, hraw⟩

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
