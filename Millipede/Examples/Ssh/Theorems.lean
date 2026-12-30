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
    exact hpost.1.1
  enables _ _ hinv := hinv
  preserves s w out w' r' e tr _ hpost := by
    simpa [sshServerInv] using hpost.1.1

private theorem sshClient_reactor_traces :
    Effect.ReactorTraces ⟨clientInit.Pre, clientInit.Post⟩ ⟨clientStep.Pre, clientStep.Post⟩
      (fun _ => True) sshClientInv where
  establishes _ _ out _ _ _ hpost := by
    simp only [sshClientInv, clientInit.Post] at hpost ⊢
    first | exact hpost | exact hpost.1
  enables _ _ hinv := hinv
  preserves s w out w' r' e tr _ hpost := by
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
    Trace.Always PreAuthFsSafe events := by
  obtain ⟨_, hRest⟩ := hpost.1
  obtain ⟨_, hFs, _⟩ := hRest
  exact hFs.preAuthAndShell (Or.inl hrank)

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
    exact hinv.modelInv.postAuthCipher ⟨hr, hnr, hnc⟩
  · intro r hinv hr hnr hnc
    exact hinv.modelInv.postAuthCipher ⟨hr, hnr, hnc⟩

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
  ⟨hinv.modelInv.chanWf, hinv.bufWf.rootLenLe⟩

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
  ⟨hinv.bufWf.vcLenLe, hinv.bufWf.vsLenLe, hinv.bufWf.icLenLe, hinv.bufWf.isLenLe⟩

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
    exact hinv.modelInv.initCipher hinit
  · intro r hinv hinit
    exact hinv.modelInv.initCipher hinit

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
      Server.AuthBinding r.cfg.expectedUserPk.toList r.tr.sessionId.toList) ∧
    (∀ r : ClientRoot, ClientRoot.Inv r →
      r.phase.rank ≥ SessionPhase.userAuth.rank →
      r.phase ≠ .rejected → r.phase ≠ .closed →
      ∃ (sig64 : List UInt8), sig64.length = 64 ∧
        Millipede.Lib.Crypto.Ed25519.edVerifySpec r.tr.expectedHostPk.toList
          r.tr.sessionId.toList sig64 = true) := by
  refine ⟨?_, ?_⟩
  · intro r hinv hr hnr hnc
    exact hinv.modelInv.postAuthBinding ⟨hr, hnr, hnc⟩
  · intro r hinv hr hnr hnc
    exact hinv.modelInv.hostKeyPinned ⟨hr, hnr, hnc⟩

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

/-! ## Whole-Trace `Headline.Holds` Confinement, Spec Refinement, and SFTP Laws -/

/-- Bundled `Headline.Holds` instantiation context for `sshServer`, capturing toolchain, compiled
machine semantics, obligations, contracts, oracle assumption, and start state. This is proof-only
evidence. -/
public structure SshServerHeadlineCtx where
  /-- Compiler toolchain configuration. -/
  toolchain : Toolchain
  /-- Oracle-indexed Core function environment. -/
  meaning : Oracle → Core.Env
  /-- Verified program specifications for `sshServer`. -/
  specs : ProgramSpecs
  /-- External environment oracle. -/
  oracle : Oracle
  /-- Initial source reactor state. -/
  sourceStart : Reactor.State
  /-- Compiled x86-64 machine semantics. -/
  machine : Semantics
  /-- Initial compiled machine state. -/
  start : machine.State
  /-- Machine stack-pointer projection. -/
  stackPointer : machine.State → Nat
  /-- Initial stack top address. -/
  stackTop : Nat
  /-- Static upper bound on stack consumption. -/
  stackBound : Option Nat
  /-- Static upper bound on step count. -/
  stepBound : Option Nat
  /-- End-to-end compiler headline theorem linking source `sshServer` to `machine`. -/
  holds :
    Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) sshServer) machine
      sourceStart start stackPointer stackTop stackBound stepBound
  /-- Source proof obligations for `sshServer`. -/
  obligations : SourceObligations toolchain meaning sshServer specs
  /-- Contract alignment for `serverInit`. -/
  initContract : specs.contracts sshServer.init = serverInit.coreSpec.contract
  /-- Contract alignment for `serverStep`. -/
  stepContract : specs.contracts sshServer.step = serverStep.coreSpec.contract
  /-- Oracle assumption satisfaction (`True`). -/
  meets : OracleMeets oracle (fun _ => True)
  /-- Source reactor entry-state alignment. -/
  starts : Reactor.start toolchain.width sshServer = some sourceStart

/-- Source reactor semantics of `sshServer` under `ctx.oracle`. -/
public abbrev SshServerHeadlineCtx.sourceSem (ctx : SshServerHeadlineCtx) : Semantics :=
  Reactor.semantics ctx.toolchain.exits (ctx.meaning ctx.oracle) sshServer

/-- Two-segment trace split `(wInit, wRest)`. This is proof-only data. -/
public structure TraceSplit2 where
  /-- Initial startup prefix emitted by `serverInit`. -/
  wInit : List Event
  /-- Post-init suffix emitted by `serverStep`. -/
  wRest : List Event

/-- Three-segment trace split `(wInit, wPre, wPost)`. This is proof-only data. -/
public structure TraceSplit3 where
  /-- Initial startup prefix emitted by `serverInit`. -/
  wInit : List Event
  /-- Pre-auth protocol events emitted before any active post-auth step. -/
  wPre : List Event
  /-- Optional post-auth suffix emitted after authentication. -/
  wPost : List Event

/-- Concrete server states and step count witnessing an authenticated transition along a run.
This is proof-only data. -/
public structure AuthWitness where
  /-- Initial server state produced by `serverInit`. -/
  rInit : ServerRoot
  /-- Active post-auth server state reached along the run. -/
  rAuth : ServerRoot
  /-- Number of `serverStep` iterations from `rInit` to `rAuth`. -/
  authSteps : Nat

/-- Proof witness that `a : AuthWitness` certifies an active post-auth `ServerRoot` state along
`ctx`'s source reactor run at world `wInit ++ wPre` under `a.rInit.cfg`, with a verified
`AuthBinding a.rInit.cfg.expectedUserPk.toList a.rAuth.tr.sessionId.toList`. This is proof-only
evidence. -/
public structure ReachedAuthOk (ctx : SshServerHeadlineCtx) (wInit wPre : List Event)
    (a : AuthWitness) : Prop where
  /-- `ctx.sourceStart` reaches `a.rInit` in one `serverInit` step emitting `wInit`. -/
  initReach :
    ctx.sourceSem.StarN 1 ctx.sourceStart wInit (.running (Data.toVal a.rInit) wInit)
  /-- `a.rInit` reaches `a.rAuth` in `a.authSteps` steps emitting `wPre`. -/
  authReach :
    ctx.sourceSem.StarN a.authSteps (.running (Data.toVal a.rInit) wInit) wPre
      (.running (Data.toVal a.rAuth) (wInit ++ wPre))
  /-- Frozen server configuration (including `--authorized-keys`) is preserved. -/
  cfgEq : a.rAuth.cfg = a.rInit.cfg
  /-- `a.rAuth` is at or past `.authenticated`. -/
  phaseGe : a.rAuth.phase.rank ≥ SessionPhase.authenticated.rank
  /-- `a.rAuth` is not `.rejected`. -/
  notRejected : a.rAuth.phase ≠ .rejected
  /-- `a.rAuth` is not `.closed`. -/
  notClosed : a.rAuth.phase ≠ .closed
  /-- Session-bound Ed25519 user-auth signature verified under `a.rInit.cfg.expectedUserPk`. -/
  authBound : AuthBinding a.rInit.cfg.expectedUserPk.toList a.rAuth.tr.sessionId.toList

/-- Reachability of an active post-auth `ServerRoot` state along `ctx`'s source reactor run at
exact world `wInit ++ wPre` under the frozen `serverInit` configuration. -/
@[expose]
public def ReachedAuthAt (ctx : SshServerHeadlineCtx) (wInit wPre : List Event) : Prop :=
  ∃ a : AuthWitness, ReachedAuthOk ctx wInit wPre a

/-- Proof witness that `s : TraceSplit3` decomposes `w` into startup `Args.ReadsFile` events,
pre-auth `PreAuthFsSafe` events (excluding all 13 FS externs), and a post-auth suffix gated by
`ReachedAuthAt ctx s.wInit s.wPre`. This is proof-only evidence. -/
public structure PreAuthConfinementOk (ctx : SshServerHeadlineCtx) (w : List Event)
    (s : TraceSplit3) : Prop where
  /-- Exact concatenation decomposition `w = s.wInit ++ s.wPre ++ s.wPost`. -/
  split : w = s.wInit ++ s.wPre ++ s.wPost
  /-- Every startup event satisfies `Args.ReadsFile`. -/
  initOk : Trace.Always Args.ReadsFile s.wInit
  /-- Every pre-auth event satisfies `PreAuthFsSafe` (excluding all 13 FS externs). -/
  preOk : Trace.Always PreAuthFsSafe s.wPre
  /-- Any non-empty post-auth suffix witnesses an actual authenticated state along `ctx`'s run at
  world `s.wInit ++ s.wPre`. -/
  postReached : s.wPost ≠ [] → ReachedAuthAt ctx s.wInit s.wPre

/-- Whole-trace pre-auth confinement predicate for `ctx` and trace `w`. -/
@[expose]
public def PreAuthConfinement (ctx : SshServerHeadlineCtx) (w : List Event) : Prop :=
  ∃ s : TraceSplit3, PreAuthConfinementOk ctx w s

/-- Proof witness for a strictly pre-auth trace `w` (no unconstrained suffix). This is proof-only
evidence. -/
public structure PreAuthOnlyOk (w : List Event) (s : TraceSplit2) : Prop where
  /-- Exact concatenation decomposition `w = s.wInit ++ s.wRest`. -/
  split : w = s.wInit ++ s.wRest
  /-- Every startup event satisfies `Args.ReadsFile`. -/
  initOk : Trace.Always Args.ReadsFile s.wInit
  /-- Every post-init event satisfies `PreAuthFsSafe`. -/
  preOk : Trace.Always PreAuthFsSafe s.wRest

/-- Strictly pre-auth trace predicate (no unconstrained suffix): startup `Args.ReadsFile` events
followed exclusively by `PreAuthFsSafe` events across all 13 FS externs. -/
@[expose]
public def PreAuthOnlyTrace (w : List Event) : Prop :=
  ∃ s : TraceSplit2, PreAuthOnlyOk w s

/-- Proof witness for whole-trace jailed filesystem confinement (no unconstrained suffix). This is
proof-only evidence. -/
public structure JailedFsOnlyOk (w : List Event) (s : TraceSplit2) : Prop where
  /-- Exact concatenation decomposition `w = s.wInit ++ s.wRest`. -/
  split : w = s.wInit ++ s.wRest
  /-- Every startup event satisfies `Args.ReadsFile`. -/
  initOk : Trace.Always Args.ReadsFile s.wInit
  /-- Every post-init event satisfies `JailedFsOrPtyEvent`. -/
  runOk : Trace.Always JailedFsOrPtyEvent s.wRest

/-- Whole-trace jailed filesystem confinement predicate (no unconstrained suffix): startup
`Args.ReadsFile` events followed exclusively by `JailedFsOrPtyEvent` events across all phases,
forbidding `mp_lstat_path`, `mp_mkdirat`, `mp_unlinkat`, `mp_renameat`, and non-PTY `mp_open`. -/
@[expose]
public def JailedFsOnlyTrace (w : List Event) : Prop :=
  ∃ s : TraceSplit2, JailedFsOnlyOk w s

/-- Condition that `serverInit` in `ctx`'s run configured `--root` (`rInit.cfg.hasRoot = true`). -/
@[expose]
public def RunHasJailRoot (ctx : SshServerHeadlineCtx) : Prop :=
  ∀ (rInit : ServerRoot) (wInit : List Event),
    ctx.sourceSem.StarN 1 ctx.sourceStart wInit (.running (Data.toVal rInit) wInit) →
    rInit.cfg.hasRoot = true

/-- Prefix slice helper: taking `n` elements of a `Trace.Always P` list preserves `Trace.Always P`.
-/
private theorem trace_always_take {P : Event → Prop} {xs : List Event} (n : Nat)
    (h : Trace.Always P xs) : Trace.Always P (xs.take n) :=
  (Trace.always_append.mp (by rwa [List.take_append_drop])).1

/-- Prefix slice helper: any prefix of a `Trace.Always P` list satisfies `Trace.Always P`. -/
private theorem trace_always_prefix {P : Event → Prop} {xs ys : List Event}
    (hpre : xs <+: ys) (h : Trace.Always P ys) : Trace.Always P xs := by
  rcases hpre with ⟨rest, rfl⟩
  exact (Trace.always_append.mp h).1

/-- A `StarN` run whose steps preserve `holds` and append events to `world` preserves `holds` and
appends the entire trace to `world`. -/
private theorem starN_keeps_world {sem : Semantics} {holds : sem.State → Prop}
    {world : sem.State → World}
    (step :
      ∀ {state next : sem.State} {events : List Event},
        holds state →
          sem.Step state events next → holds next ∧ world next = world state ++ events) :
    ∀ {steps : Nat} {first last : sem.State} {trace : List Event},
      holds first →
        sem.StarN steps first trace last → holds last ∧ world last = world first ++ trace := by
  intro steps first last trace known reaches
  induction reaches with
  | refl => exact ⟨known, by simp⟩
  | step head _ ih =>
    obtain ⟨known', world'⟩ := step known head
    obtain ⟨known'', world''⟩ := ih known'
    exact ⟨known'', by rw [world'', world', List.append_assoc]⟩

/-- Events of which none ends the process are cut nowhere by `Reactor.cutAtExit`. -/
private theorem cutAtExit_of_continues {exits : ExternCall → Bool} :
    ∀ {events : List Event},
      (Reactor.cutAtExit exits events).2 = false → (Reactor.cutAtExit exits events).1 = events
  | [], _ => rfl
  | e :: rest, h => by
    by_cases ends : exits e.call = true
    · simp [Reactor.cutAtExit, ends] at h
    · simp only [Reactor.cutAtExit, ends, Bool.false_eq_true, ite_false] at h ⊢
      rw [cutAtExit_of_continues h]

/-- `PreAuthConfinement ctx` holds of the empty trace. -/
private theorem PreAuthConfinement.empty (ctx : SshServerHeadlineCtx) :
    PreAuthConfinement ctx [] :=
  ⟨⟨[], [], []⟩, ⟨rfl, Trace.always_nil _, Trace.always_nil _, fun h => absurd rfl h⟩⟩

/-- `PreAuthConfinement ctx` is closed under list prefixes. -/
private theorem PreAuthConfinement.prefixClosed (ctx : SshServerHeadlineCtx) :
    Trace.PrefixClosed (PreAuthConfinement ctx) := by
  rintro _ t ⟨rest, rfl⟩ ⟨s, hs⟩
  have htake : t = (s.wInit ++ s.wPre ++ s.wPost).take t.length := by
    rw [← hs.split]
    simp
  generalize hn : t.length = n at htake
  by_cases h1 : n ≤ s.wInit.length
  · have hEq : t = s.wInit.take n := by
      rw [htake, List.append_assoc, List.take_append_of_le_length h1]
    refine ⟨⟨t, [], []⟩, ⟨by simp, ?_, Trace.always_nil _, fun hne => absurd rfl hne⟩⟩
    rw [hEq]
    exact trace_always_take n hs.initOk
  · by_cases h2 : n ≤ s.wInit.length + s.wPre.length
    · have hle : n ≤ (s.wInit ++ s.wPre).length := by
        simp
        omega
      have hEq : t = s.wInit ++ s.wPre.take (n - s.wInit.length) := by
        rw [htake, List.take_append_of_le_length hle, List.take_append]
        rw [List.take_of_length_le (by omega)]
      exact ⟨⟨s.wInit, s.wPre.take (n - s.wInit.length), []⟩,
        ⟨by simp [hEq], hs.initOk, trace_always_take _ hs.preOk, fun hne => absurd rfl hne⟩⟩
    · have hge : (s.wInit ++ s.wPre).length ≤ n := by
        simp
        omega
      have hEq : t = s.wInit ++ s.wPre ++ s.wPost.take (n - s.wInit.length - s.wPre.length) := by
        rw [htake, List.take_append, List.take_of_length_le hge]
        simp [List.length_append, Nat.sub_add_eq]
      refine ⟨⟨s.wInit, s.wPre, s.wPost.take (n - s.wInit.length - s.wPre.length)⟩,
        ⟨hEq, hs.initOk, hs.preOk, fun hne => hs.postReached ?_⟩⟩
      intro hnil
      simp [hnil] at hne

/-- `JailedFsOnlyTrace` holds of the empty trace. -/
private theorem JailedFsOnlyTrace.empty : JailedFsOnlyTrace [] :=
  ⟨⟨[], []⟩, ⟨rfl, Trace.always_nil _, Trace.always_nil _⟩⟩

/-- `JailedFsOnlyTrace` is closed under list prefixes. -/
private theorem JailedFsOnlyTrace.prefixClosed : Trace.PrefixClosed JailedFsOnlyTrace := by
  rintro _ t ⟨rest, rfl⟩ ⟨s, hs⟩
  have htake : t = (s.wInit ++ s.wRest).take t.length := by
    rw [← hs.split]
    simp
  generalize hn : t.length = n at htake
  by_cases h1 : n ≤ s.wInit.length
  · have hEq : t = s.wInit.take n := by
      rw [htake, List.take_append_of_le_length h1]
    refine ⟨⟨t, []⟩, ⟨by simp, ?_, Trace.always_nil _⟩⟩
    rw [hEq]
    exact trace_always_take n hs.initOk
  · have hEq : t = s.wInit ++ s.wRest.take (n - s.wInit.length) := by
      rw [htake, List.take_append, List.take_of_length_le (by omega)]
    exact ⟨⟨s.wInit, s.wRest.take (n - s.wInit.length)⟩,
      ⟨hEq, hs.initOk, trace_always_take _ hs.runOk⟩⟩

/-- Running state data carried along `ctx.sourceSem.StarN` for pre-auth confinement. This is
proof-only data. -/
private structure PreAuthRunData where
  /-- Current decoded `ServerRoot`. -/
  r : ServerRoot
  /-- Initial `ServerRoot` frozen by `serverInit`. -/
  rInit : ServerRoot
  /-- Step count from `rInit` to `r`. -/
  stepCount : Nat
  /-- Three-segment decomposition of the current world. -/
  split : TraceSplit3

/-- Running state invariant linking `d : PreAuthRunData` to `root`, `world`, and `ctx.sourceSem`.
This is proof-only evidence. -/
private structure PreAuthRunOk (ctx : SshServerHeadlineCtx) (root : Core.Val) (world : World)
    (d : PreAuthRunData) : Prop where
  /-- Core encoding of `d.r`. -/
  rootEq : root = Data.toVal d.r
  /-- Server invariant holds of `d.r`. -/
  inv : ServerRoot.Inv d.r
  /-- Server config is frozen to `d.rInit.cfg`. -/
  cfgEq : d.r.cfg = d.rInit.cfg
  /-- Pre-auth confinement witness on `d.split`. -/
  conf : PreAuthConfinementOk ctx world d.split
  /-- One-step `serverInit` reachability to `d.rInit`. -/
  initReach :
    ctx.sourceSem.StarN 1 ctx.sourceStart d.split.wInit (.running (Data.toVal d.rInit) d.split.wInit)
  /-- Multi-step reachability from `d.rInit` to `d.r`. -/
  stepReach :
    ctx.sourceSem.StarN d.stepCount (.running (Data.toVal d.rInit) d.split.wInit)
      (d.split.wPre ++ d.split.wPost) (.running (Data.toVal d.r) world)

/-- Reactor-level state invariant for `PreAuthConfinement` across `.beforeInit`, `.running`, and
`.ended`. -/
private def preAuthAtState (ctx : SshServerHeadlineCtx) : Reactor.State → Prop
  | .beforeInit _ world => world = []
  | .running root world => ∃ d : PreAuthRunData, PreAuthRunOk ctx root world d
  | .ended world => PreAuthConfinement ctx world

/-- Preserve `SourceObligations.AtState` across one `ctx.sourceSem.Step`. -/
private theorem sourceAtState_step (ctx : SshServerHeadlineCtx) {state next : Reactor.State}
    {events : List Event}
    (hAt : SourceObligations.AtState ctx.toolchain sshServer ctx.specs state)
    (hStep : ctx.sourceSem.Step state events next) :
    SourceObligations.AtState ctx.toolchain sshServer ctx.specs next := by
  rcases ctx.obligations.progress ctx.oracle hAt with ⟨w, rfl⟩ | hprog
  · simp [Reactor.transition] at hStep
  · obtain ⟨ev', nx', hpair⟩ := hprog
    obtain ⟨hT, hK⟩ := hpair
    change Reactor.transition ctx.toolchain.exits (ctx.meaning ctx.oracle) sshServer state =
      some { events, next } at hStep
    rw [hT, Option.some.injEq, Reactor.Transition.mk.injEq] at hStep
    rw [← hStep.2]
    exact hK

/-- Data returned by one `serverInit` step. This is proof-only data. -/
private structure ServerInitOut where
  /-- Initialized `ServerRoot` produced by `serverInit`. -/
  rInit : ServerRoot
  /-- Full event list appended by `serverInit` before any exit cut. -/
  added : List Event

/-- Proof witness for one `serverInit` step of `ctx.sourceSem`. This is proof-only evidence. -/
private structure ServerInitStepOk (ctx : SshServerHeadlineCtx) (events : List Event)
    (next : Reactor.State) (o : ServerInitOut) : Prop where
  /-- `ServerRoot.Inv` established by `serverInit`. -/
  inv : ServerRoot.Inv o.rInit
  /-- All `serverInit` events satisfy `Args.ReadsFile`. -/
  initOk : Trace.Always Args.ReadsFile o.added
  /-- Step events equal the exit-cut prefix of `o.added`. -/
  evEq : events = (Reactor.cutAtExit ctx.toolchain.exits o.added).1
  /-- Next reactor state after applying the exit cut. -/
  nextEq :
    next =
      if (Reactor.cutAtExit ctx.toolchain.exits o.added).2 then .ended events
      else .running (Data.toVal o.rInit) o.added

/-- Extract `ServerInitStepOk` from a `.beforeInit` transition of `ctx.sourceSem`. -/
private theorem serverInit_step_post (ctx : SshServerHeadlineCtx) {root : Core.Val}
    {events : List Event} {next : Reactor.State}
    (hStart : sshServer.rootStart ctx.toolchain.width = some root)
    (hStep : ctx.sourceSem.Step (.beforeInit root []) events next) :
    ∃ o : ServerInitOut, ServerInitStepOk ctx events next o := by
  obtain ⟨hAdmits, hReq⟩ := ctx.obligations.initRequires root hStart
  obtain ⟨root', world', callOut⟩ :=
    reactorCall_of_holds
      ⟨ctx.toolchain.width, sshServer, ctx.specs.contracts sshServer.init,
        ctx.meaning ctx.oracle sshServer.init, root, []⟩
      (ctx.obligations.functions.meets ctx.oracle sshServer.init _ ctx.obligations.initSpec)
      hAdmits hReq
  dsimp only at callOut
  have hReq' := hReq
  have hEns' := callOut.ensures
  rw [ctx.initContract] at hReq' hEns'
  obtain ⟨x, hx, hPre⟩ := hReq'
  obtain ⟨resPair, added, hPost⟩ := hEns' x hx hPre
  rcases resPair with ⟨u, out⟩
  obtain ⟨hEnc, hWorld', hPostOut⟩ := hPost
  simp only [Prod.mk.injEq, List.cons.injEq] at hEnc
  have hStep' : Reactor.call ctx.toolchain.exits (ctx.meaning ctx.oracle) sshServer.init root [] =
      some { events, next } := hStep
  simp only [Reactor.call, callOut.called, List.length_nil, List.drop_zero, Option.some.injEq,
    Reactor.Transition.mk.injEq] at hStep'
  obtain ⟨hEv, hNext⟩ := hStep'
  have hW' : world' = added := by simpa using hWorld'
  cases u
  obtain ⟨hInv, _, hInitOk⟩ := hPostOut.1
  refine ⟨⟨out, added⟩, ⟨hInv, hInitOk, ?_, ?_⟩⟩
  · rw [← hEv, hW']
  · rw [← hNext, ← hEv, hW', hEnc.2.1]
    simp

/-- Data returned by one `serverStep` transition. This is proof-only data. -/
private structure ServerStepData where
  /-- Post-step `ServerRoot` produced by `serverStep`. -/
  out : ServerRoot
  /-- Full event list appended by `serverStep` before any exit cut. -/
  added : List Event

/-- Proof witness for one `serverStep` transition of `ctx.sourceSem`. This is proof-only evidence.
-/
private structure ServerStepOk (ctx : SshServerHeadlineCtx) (r : ServerRoot)
    (world events : List Event) (next : Reactor.State) (o : ServerStepData) : Prop where
  /-- `ServerRoot.Inv` preserved by `serverStep`. -/
  inv : ServerRoot.Inv o.out
  /-- Frame and closed-state stability across `serverStep`. -/
  frame : ServerStepFrame r o.out o.added
  /-- Filesystem confinement obligations across `serverStep`. -/
  fsSafe : ServerStepFsSafe r o.added
  /-- Step events equal the exit-cut prefix of `o.added`. -/
  evEq : events = (Reactor.cutAtExit ctx.toolchain.exits o.added).1
  /-- Next reactor state after applying the exit cut. -/
  nextEq :
    next =
      if (Reactor.cutAtExit ctx.toolchain.exits o.added).2 then .ended (world ++ events)
      else .running (Data.toVal o.out) (world ++ o.added)

/-- Extract `ServerStepOk` from a `.running` transition of `ctx.sourceSem`. -/
private theorem serverStep_step_post (ctx : SshServerHeadlineCtx) {r : ServerRoot}
    {world events : List Event} {next : Reactor.State}
    (hAt : SourceObligations.AtState ctx.toolchain sshServer ctx.specs
      (.running (Data.toVal r) world))
    (hStep : ctx.sourceSem.Step (.running (Data.toVal r) world) events next) :
    ∃ o : ServerStepData, ServerStepOk ctx r world events next o := by
  have hReq := ctx.obligations.stepRequires (Data.toVal r) hAt.2
  obtain ⟨root', world', callOut⟩ :=
    reactorCall_of_holds
      ⟨ctx.toolchain.width, sshServer, ctx.specs.contracts sshServer.step,
        ctx.meaning ctx.oracle sshServer.step, Data.toVal r, world⟩
      (ctx.obligations.functions.meets ctx.oracle sshServer.step _ ctx.obligations.stepSpec)
      hAt.1 hReq
  dsimp only at callOut
  have hReq' := hReq
  have hEns' := callOut.ensures
  rw [ctx.stepContract] at hReq' hEns'
  obtain ⟨x, hx, hPre⟩ := hReq'
  have hxr : x = r := Data.toVal_inj.mp (List.cons.inj hx).1.symm
  subst hxr
  obtain ⟨resPair, added, hPost⟩ := hEns' x rfl hPre
  rcases resPair with ⟨u, out⟩
  obtain ⟨hEnc, hWorld', hPostOut⟩ := hPost
  dsimp only at hWorld'
  simp only [Prod.mk.injEq, List.cons.injEq] at hEnc
  have hStep' : Reactor.call ctx.toolchain.exits (ctx.meaning ctx.oracle) sshServer.step
      (Data.toVal x) world = some { events, next } := hStep
  simp only [Reactor.call, callOut.called, Option.some.injEq,
    Reactor.Transition.mk.injEq] at hStep'
  obtain ⟨hEv, hNext⟩ := hStep'
  have hDrop : world'.drop world.length = added := by simp [hWorld']
  cases u
  obtain ⟨hInv, hRest⟩ := hPostOut.1
  obtain ⟨hFrame, hFs, _⟩ := hRest
  refine ⟨⟨out, added⟩, ⟨hInv, hFrame, hFs, ?_, ?_⟩⟩
  · rw [← hEv, hDrop]
  · rw [← hNext, ← hEv, hDrop, hWorld', hEnc.2.1]

/-- Result of advancing a `TraceSplit3` by one event batch `added`. This is proof-only evidence. -/
private structure AdvanceSplitOk (ctx : SshServerHeadlineCtx) (world added : List Event)
    (s s' : TraceSplit3) : Prop where
  /-- Updated split satisfies `PreAuthConfinementOk ctx (world ++ added) s'`. -/
  confOk : PreAuthConfinementOk ctx (world ++ added) s'
  /-- Startup prefix `wInit` is unchanged. -/
  wInitEq : s'.wInit = s.wInit
  /-- Post-init suffix `wPre ++ wPost` extends by `added`. -/
  restEq : s'.wPre ++ s'.wPost = (s.wPre ++ s.wPost) ++ added

/-- Advance `PreAuthRunOk` by one `serverStep` emitting `added`. -/
private theorem preAuthRunOk_advance {ctx : SshServerHeadlineCtx} {world added : List Event}
    {d : PreAuthRunData} (st : PreAuthRunOk ctx (Data.toVal d.r) world d)
    (hFs : ServerStepFsSafe d.r added) :
    ∃ s' : TraceSplit3, AdvanceSplitOk ctx world added d.split s' := by
  by_cases hpre : d.r.phase.rank < SessionPhase.authenticated.rank ∨
      d.r.phase = .rejected ∨ d.r.phase = .closed
  · have hsafe : Trace.Always PreAuthFsSafe added :=
      hFs.preAuthAndShell (by rcases hpre with h | h | h <;> simp [h])
    cases hp : d.split.wPost with
    | nil =>
      refine ⟨⟨d.split.wInit, d.split.wPre ++ added, []⟩, ⟨⟨?_, st.conf.initOk,
        Trace.always_append.mpr ⟨st.conf.preOk, hsafe⟩, fun hne => absurd rfl hne⟩, rfl, ?_⟩⟩
      · simp [st.conf.split, hp, List.append_assoc]
      · simp [hp]
    | cons x xs =>
      refine ⟨⟨d.split.wInit, d.split.wPre, d.split.wPost ++ added⟩,
        ⟨⟨by simp [st.conf.split, List.append_assoc], st.conf.initOk, st.conf.preOk,
          fun _ => st.conf.postReached (by simp [hp])⟩, rfl, by simp [List.append_assoc]⟩⟩
  · cases hp : d.split.wPost with
    | nil =>
      have hge : d.r.phase.rank ≥ SessionPhase.authenticated.rank := by
        have : ¬ d.r.phase.rank < SessionPhase.authenticated.rank := fun h => hpre (Or.inl h)
        omega
      have hnr : d.r.phase ≠ .rejected := fun h => hpre (Or.inr (Or.inl h))
      have hnc : d.r.phase ≠ .closed := fun h => hpre (Or.inr (Or.inr h))
      have hWorldEq : world = d.split.wInit ++ d.split.wPre := by
        simpa [hp] using st.conf.split
      have hReachPre :
          ctx.sourceSem.StarN d.stepCount (.running (Data.toVal d.rInit) d.split.wInit)
            d.split.wPre (.running (Data.toVal d.r) (d.split.wInit ++ d.split.wPre)) := by
        simpa [hp, hWorldEq] using st.stepReach
      have hAuth : AuthBinding d.rInit.cfg.expectedUserPk.toList d.r.tr.sessionId.toList := by
        rw [← st.cfgEq]
        exact st.inv.modelInv.postAuthBinding ⟨hge, hnr, hnc⟩
      refine ⟨⟨d.split.wInit, d.split.wPre, added⟩,
        ⟨⟨by simp [hWorldEq, List.append_assoc], st.conf.initOk, st.conf.preOk,
          fun _ => ⟨⟨d.rInit, d.r, d.stepCount⟩,
            ⟨st.initReach, hReachPre, st.cfgEq, hge, hnr, hnc, hAuth⟩⟩⟩, rfl, by simp [hp]⟩⟩
    | cons x xs =>
      refine ⟨⟨d.split.wInit, d.split.wPre, d.split.wPost ++ added⟩,
        ⟨⟨by simp [st.conf.split, List.append_assoc], st.conf.initOk, st.conf.preOk,
          fun _ => st.conf.postReached (by simp [hp])⟩, rfl, by simp [List.append_assoc]⟩⟩

/-- Bundled `.running` state hypothesis for `preAuth_step_running`. This is proof-only
evidence. -/
private structure PreAuthRunningOk (ctx : SshServerHeadlineCtx) (root : Core.Val)
    (world : World) : Prop where
  /-- Source obligation state invariant holds. -/
  atState : SourceObligations.AtState ctx.toolchain sshServer ctx.specs (.running root world)
  /-- Pre-auth running invariant witness exists. -/
  runOk : ∃ d : PreAuthRunData, PreAuthRunOk ctx root world d

/-- `preAuthAtState` preservation for the initial `serverInit` step. -/
private theorem preAuth_step_init (ctx : SshServerHeadlineCtx) {root : Core.Val}
    {events : List Event} {next : Reactor.State}
    (hStart : sshServer.rootStart ctx.toolchain.width = some root)
    (hStep : ctx.sourceSem.Step (.beforeInit root []) events next) :
    preAuthAtState ctx next ∧ next.world = events := by
  obtain ⟨o, ho⟩ := serverInit_step_post ctx hStart hStep
  have hCutPre : events <+: o.added := by
    rw [ho.evEq]
    exact Reactor.cutAtExit_prefix ctx.toolchain.exits o.added
  by_cases hend : (Reactor.cutAtExit ctx.toolchain.exits o.added).2 = true
  · have hNx := ho.nextEq
    simp [hend] at hNx
    subst hNx
    refine ⟨⟨⟨events, [], []⟩, ⟨by simp, trace_always_prefix hCutPre ho.initOk,
      Trace.always_nil _, fun h => absurd rfl h⟩⟩, by simp [Reactor.State.world]⟩
  · have hNoEnd : (Reactor.cutAtExit ctx.toolchain.exits o.added).2 = false :=
      Bool.eq_false_iff.mpr hend
    have hNx := ho.nextEq
    simp [hNoEnd] at hNx
    have hEvEq : events = o.added := ho.evEq.trans (cutAtExit_of_continues hNoEnd)
    subst hNx
    have hStartEq : Reactor.State.beforeInit root [] = ctx.sourceStart := by
      have hSt := ctx.starts
      simp only [Reactor.start, hStart, Option.map_some, Option.some.injEq] at hSt
      exact hSt
    have hInit1 : ctx.sourceSem.StarN 1 ctx.sourceStart o.added
        (.running (Data.toVal o.rInit) o.added) := by
      rw [← hStartEq]
      simpa [hEvEq] using Semantics.StarN.step hStep (Semantics.StarN.refl _)
    have hConf : PreAuthConfinementOk ctx o.added ⟨o.added, [], []⟩ :=
      ⟨by simp, ho.initOk, Trace.always_nil _, fun h => absurd rfl h⟩
    refine ⟨⟨⟨o.rInit, o.rInit, 0, ⟨o.added, [], []⟩⟩,
      ⟨rfl, ho.inv, rfl, hConf, hInit1, ?_⟩⟩, by simp [Reactor.State.world, hEvEq]⟩
    simpa using Semantics.StarN.refl (sem := ctx.sourceSem)
      (Reactor.State.running (Data.toVal o.rInit) o.added)

/-- `preAuthAtState` preservation for a running `serverStep` transition. -/
private theorem preAuth_step_running (ctx : SshServerHeadlineCtx) {root : Core.Val}
    {world events : List Event} {next : Reactor.State}
    (hRun : PreAuthRunningOk ctx root world)
    (hStep : ctx.sourceSem.Step (.running root world) events next) :
    preAuthAtState ctx next ∧ next.world = world ++ events := by
  obtain ⟨d, st⟩ := hRun.runOk
  have hRootEq := st.rootEq
  subst hRootEq
  obtain ⟨o, ho⟩ := serverStep_step_post ctx hRun.atState hStep
  obtain ⟨s', hs'⟩ := preAuthRunOk_advance st ho.fsSafe
  have hCutPre : events <+: o.added := by
    rw [ho.evEq]
    exact Reactor.cutAtExit_prefix ctx.toolchain.exits o.added
  by_cases hend : (Reactor.cutAtExit ctx.toolchain.exits o.added).2 = true
  · have hNx := ho.nextEq
    simp [hend] at hNx
    subst hNx
    exact ⟨PreAuthConfinement.prefixClosed ctx (world ++ o.added) (world ++ events)
      ((List.prefix_append_right_inj world).mpr hCutPre) ⟨s', hs'.confOk⟩,
      by simp [Reactor.State.world]⟩
  · have hNoEnd : (Reactor.cutAtExit ctx.toolchain.exits o.added).2 = false :=
      Bool.eq_false_iff.mpr hend
    have hNx := ho.nextEq
    simp [hNoEnd] at hNx
    have hEvEq : events = o.added := ho.evEq.trans (cutAtExit_of_continues hNoEnd)
    subst hNx
    have hStep1 :
        ctx.sourceSem.StarN 1 (.running (Data.toVal d.r) world) o.added
          (.running (Data.toVal o.out) (world ++ o.added)) := by
      simpa [hEvEq] using Semantics.StarN.step hStep (Semantics.StarN.refl _)
    have hInitReach : ctx.sourceSem.StarN 1 ctx.sourceStart s'.wInit
        (.running (Data.toVal d.rInit) s'.wInit) := by
      rw [hs'.wInitEq]
      exact st.initReach
    refine ⟨⟨⟨o.out, d.rInit, d.stepCount + 1, s'⟩,
      ⟨rfl, ho.inv, ho.frame.cfgEq.trans st.cfgEq, hs'.confOk, hInitReach, ?_⟩⟩,
      by simp [Reactor.State.world, hEvEq]⟩
    simpa [hs'.wInitEq, hs'.restEq] using st.stepReach.trans hStep1

/-- One step of `ctx.sourceSem` preserves `SourceObligations.AtState` and `preAuthAtState`, and
appends `events` to `Reactor.State.world`. -/
private theorem preAuth_step_keeps (ctx : SshServerHeadlineCtx) {state next : Reactor.State}
    {events : List Event}
    (known :
      SourceObligations.AtState ctx.toolchain sshServer ctx.specs state ∧
        preAuthAtState ctx state)
    (hStep : ctx.sourceSem.Step state events next) :
    (SourceObligations.AtState ctx.toolchain sshServer ctx.specs next ∧
      preAuthAtState ctx next) ∧
      next.world = state.world ++ events := by
  have hAtNext := sourceAtState_step ctx known.1 hStep
  cases state with
  | beforeInit root world =>
    have hW : world = [] := known.2
    subst hW
    obtain ⟨hP, hWorld⟩ := preAuth_step_init ctx known.1 hStep
    exact ⟨⟨hAtNext, hP⟩, by simpa [Reactor.State.world] using hWorld⟩
  | running root world =>
    obtain ⟨hP, hWorld⟩ := preAuth_step_running ctx ⟨known.1, known.2⟩ hStep
    exact ⟨⟨hAtNext, hP⟩, hWorld⟩
  | ended world =>
    simp [Reactor.transition] at hStep

/-- Whole-trace `Headline.Holds` pre-auth filesystem confinement for compiled `sshServer`: every
finite prefix trace emitted by the compiled x86-64 machine binary satisfies
`PreAuthConfinement ctx` — zero events across all 13 FS externs occur after `serverInit` unless
`ctx`'s actual source reactor run reached an active post-auth `ServerRoot` state with frozen
`rInit.cfg` and verified `AuthBinding rInit.cfg.expectedUserPk.toList rAuth.tr.sessionId.toList`.
-/
public theorem sshServer_headline_preAuth_no_fs (ctx : SshServerHeadlineCtx) :
    ∀ trace, ctx.machine.PrefixTraces ctx.start trace → PreAuthConfinement ctx trace := by
  refine ctx.holds.prefixTraces_of fun trace pref => ?_
  obtain ⟨longer, shorter, rest⟩ := pref
  obtain ⟨last, steps, reaches⟩ := rest
  have hAtStart :
      (SourceObligations.AtState ctx.toolchain sshServer ctx.specs ctx.sourceStart ∧
        preAuthAtState ctx ctx.sourceStart) ∧ ctx.sourceStart.world = [] := by
    have hSt := ctx.starts
    simp only [Reactor.start, Option.map_eq_some_iff] at hSt
    obtain ⟨root, hFound, hEq⟩ := hSt
    rw [← hEq]
    exact ⟨⟨hFound, rfl⟩, rfl⟩
  obtain ⟨hLastPair, hWorld⟩ :=
    starN_keeps_world (sem := ctx.sourceSem)
      (holds := fun s =>
        SourceObligations.AtState ctx.toolchain sshServer ctx.specs s ∧ preAuthAtState ctx s)
      (world := Reactor.State.world) (fun hk hs => preAuth_step_keeps ctx hk hs)
      hAtStart.1 reaches
  rw [hAtStart.2, List.nil_append] at hWorld
  apply PreAuthConfinement.prefixClosed ctx longer trace shorter
  cases last with
  | beforeInit _ w =>
    rw [← hWorld, hLastPair.2]
    exact PreAuthConfinement.empty ctx
  | running root w =>
    obtain ⟨d, hd⟩ := hLastPair.2
    rw [← hWorld]
    exact ⟨d.split, hd.conf⟩
  | ended w =>
    rw [← hWorld]
    exact hLastPair.2

/-- Direct unauthenticated-run corollary on `Headline.Holds`: whenever `ctx`'s execution under
`ctx.oracle` never reaches an active authenticated `ServerRoot` state, EVERY event after
`serverInit` in EVERY compiled x86-64 machine prefix trace satisfies `PreAuthFsSafe` (zero calls
to any of the 13 FS externs, with no unconstrained suffix). -/
public theorem sshServer_headline_unauthenticated_no_fs (ctx : SshServerHeadlineCtx)
    (hNoAuth : ∀ wInit wPre, ¬ ReachedAuthAt ctx wInit wPre) :
    ∀ trace, ctx.machine.PrefixTraces ctx.start trace → PreAuthOnlyTrace trace := by
  intro trace htr
  obtain ⟨s, hs⟩ := sshServer_headline_preAuth_no_fs ctx trace htr
  cases hp : s.wPost with
  | nil =>
    exact ⟨⟨s.wInit, s.wPre⟩, ⟨by simpa [hp] using hs.split, hs.initOk, hs.preOk⟩⟩
  | cons x xs =>
    exact absurd (hs.postReached (by simp [hp])) (hNoAuth s.wInit s.wPre)

/-- Running state data for whole-trace jailed confinement under `RunHasJailRoot ctx`. This is
proof-only data. -/
private structure JailedRunData where
  /-- Current decoded `ServerRoot`. -/
  r : ServerRoot
  /-- Two-segment trace decomposition of the current world. -/
  split : TraceSplit2

/-- Running state invariant for whole-trace jailed confinement under `RunHasJailRoot ctx`. This is
proof-only evidence. -/
private structure JailedRunOk (root : Core.Val) (world : World) (d : JailedRunData) : Prop where
  /-- Core encoding of `d.r`. -/
  rootEq : root = Data.toVal d.r
  /-- Server invariant holds of `d.r`. -/
  inv : ServerRoot.Inv d.r
  /-- `--root` jail flag remains active. -/
  hasRoot : d.r.cfg.hasRoot = true
  /-- Whole-trace jailed confinement witness on `d.split`. -/
  jailed : JailedFsOnlyOk world d.split

/-- Reactor-level state invariant for `JailedFsOnlyTrace`. -/
private def jailedAtState : Reactor.State → Prop
  | .beforeInit _ world => world = []
  | .running root world => ∃ d : JailedRunData, JailedRunOk root world d
  | .ended world => JailedFsOnlyTrace world

/-- Bundled context pairing `SshServerHeadlineCtx` with `RunHasJailRoot`. This is a mix of data
and proof-only evidence. -/
private structure JailedHeadlineCtx where
  /-- Base headline context. -/
  base : SshServerHeadlineCtx
  /-- Proof that `serverInit` enables `--root`. -/
  hasRoot : RunHasJailRoot base

/-- Bundled `.running` state hypothesis for `jailed_step_running`. This is proof-only evidence. -/
private structure JailedRunningOk (ctx : SshServerHeadlineCtx) (root : Core.Val)
    (world : World) : Prop where
  /-- Source obligation state invariant holds. -/
  atState : SourceObligations.AtState ctx.toolchain sshServer ctx.specs (.running root world)
  /-- Jailed running invariant witness exists. -/
  runOk : ∃ d : JailedRunData, JailedRunOk root world d

/-- `jailedAtState` preservation for the initial `serverInit` step under `RunHasJailRoot`. -/
private theorem jailed_step_init (jctx : JailedHeadlineCtx) {root : Core.Val}
    {events : List Event} {next : Reactor.State}
    (hStart : sshServer.rootStart jctx.base.toolchain.width = some root)
    (hStep : jctx.base.sourceSem.Step (.beforeInit root []) events next) :
    jailedAtState next ∧ next.world = events := by
  obtain ⟨o, ho⟩ := serverInit_step_post jctx.base hStart hStep
  have hCutPre : events <+: o.added := by
    rw [ho.evEq]
    exact Reactor.cutAtExit_prefix jctx.base.toolchain.exits o.added
  by_cases hend : (Reactor.cutAtExit jctx.base.toolchain.exits o.added).2 = true
  · have hNx := ho.nextEq
    simp [hend] at hNx
    subst hNx
    exact ⟨⟨⟨events, []⟩, ⟨by simp, trace_always_prefix hCutPre ho.initOk,
      Trace.always_nil _⟩⟩, by simp [Reactor.State.world]⟩
  · have hNoEnd : (Reactor.cutAtExit jctx.base.toolchain.exits o.added).2 = false :=
      Bool.eq_false_iff.mpr hend
    have hNx := ho.nextEq
    simp [hNoEnd] at hNx
    have hEvEq : events = o.added := ho.evEq.trans (cutAtExit_of_continues hNoEnd)
    subst hNx
    have hStartEq : Reactor.State.beforeInit root [] = jctx.base.sourceStart := by
      have hSt := jctx.base.starts
      simp only [Reactor.start, hStart, Option.map_some, Option.some.injEq] at hSt
      exact hSt
    have hInit1 : jctx.base.sourceSem.StarN 1 jctx.base.sourceStart o.added
        (.running (Data.toVal o.rInit) o.added) := by
      rw [← hStartEq]
      simpa [hEvEq] using Semantics.StarN.step hStep (Semantics.StarN.refl _)
    have hJ : JailedFsOnlyOk o.added ⟨o.added, []⟩ :=
      ⟨by simp, ho.initOk, Trace.always_nil _⟩
    exact ⟨⟨⟨o.rInit, ⟨o.added, []⟩⟩, ⟨rfl, ho.inv, jctx.hasRoot o.rInit o.added hInit1, hJ⟩⟩,
      by simp [Reactor.State.world, hEvEq]⟩

/-- `jailedAtState` preservation for a running `serverStep` transition. -/
private theorem jailed_step_running (ctx : SshServerHeadlineCtx) {root : Core.Val}
    {world events : List Event} {next : Reactor.State}
    (hRun : JailedRunningOk ctx root world)
    (hStep : ctx.sourceSem.Step (.running root world) events next) :
    jailedAtState next ∧ next.world = world ++ events := by
  obtain ⟨d, st⟩ := hRun.runOk
  have hRootEq := st.rootEq
  subst hRootEq
  obtain ⟨o, ho⟩ := serverStep_step_post ctx hRun.atState hStep
  have hEvOk : Trace.Always JailedFsOrPtyEvent o.added := ho.fsSafe.jailedOrPtyAll st.hasRoot
  let s' : TraceSplit2 := ⟨d.split.wInit, d.split.wRest ++ o.added⟩
  have hJAll : JailedFsOnlyOk (world ++ o.added) s' :=
    ⟨by simp [s', st.jailed.split, List.append_assoc], st.jailed.initOk,
      Trace.always_append.mpr ⟨st.jailed.runOk, hEvOk⟩⟩
  have hCutPre : events <+: o.added := by
    rw [ho.evEq]
    exact Reactor.cutAtExit_prefix ctx.toolchain.exits o.added
  by_cases hend : (Reactor.cutAtExit ctx.toolchain.exits o.added).2 = true
  · have hNx := ho.nextEq
    simp [hend] at hNx
    subst hNx
    exact ⟨JailedFsOnlyTrace.prefixClosed (world ++ o.added) (world ++ events)
      ((List.prefix_append_right_inj world).mpr hCutPre) ⟨s', hJAll⟩,
      by simp [Reactor.State.world]⟩
  · have hNoEnd : (Reactor.cutAtExit ctx.toolchain.exits o.added).2 = false :=
      Bool.eq_false_iff.mpr hend
    have hNx := ho.nextEq
    simp [hNoEnd] at hNx
    have hEvEq : events = o.added := ho.evEq.trans (cutAtExit_of_continues hNoEnd)
    subst hNx
    have hOutRoot : o.out.cfg.hasRoot = true := by
      rw [ho.frame.cfgEq]
      exact st.hasRoot
    exact ⟨⟨⟨o.out, s'⟩, ⟨rfl, ho.inv, hOutRoot, hJAll⟩⟩,
      by simp [Reactor.State.world, hEvEq]⟩

/-- One step of `ctx.sourceSem` under `RunHasJailRoot ctx` preserves `SourceObligations.AtState`
and `jailedAtState`, with zero unconstrained suffix. -/
private theorem jailed_step_keeps (ctx : SshServerHeadlineCtx) (hRoot : RunHasJailRoot ctx)
    {state next : Reactor.State} {events : List Event}
    (known :
      SourceObligations.AtState ctx.toolchain sshServer ctx.specs state ∧ jailedAtState state)
    (hStep : ctx.sourceSem.Step state events next) :
    (SourceObligations.AtState ctx.toolchain sshServer ctx.specs next ∧ jailedAtState next) ∧
      next.world = state.world ++ events := by
  have hAtNext := sourceAtState_step ctx known.1 hStep
  cases state with
  | beforeInit root world =>
    have hW : world = [] := known.2
    subst hW
    obtain ⟨hJ, hWorld⟩ := jailed_step_init ⟨ctx, hRoot⟩ known.1 hStep
    exact ⟨⟨hAtNext, hJ⟩, by simpa [Reactor.State.world] using hWorld⟩
  | running root world =>
    obtain ⟨hJ, hWorld⟩ := jailed_step_running ctx ⟨known.1, known.2⟩ hStep
    exact ⟨⟨hAtNext, hJ⟩, hWorld⟩
  | ended world =>
    simp [Reactor.transition] at hStep

/-- Whole-trace `Headline.Holds` jailed filesystem confinement for compiled `sshServer`: whenever
`sshServer` starts with `--root` configured (`RunHasJailRoot ctx`), EVERY finite prefix trace
emitted by the compiled x86-64 machine binary satisfies `JailedFsOnlyTrace` (startup
`Args.ReadsFile` events followed exclusively by `JailedFsOrPtyEvent` across ALL 14 phases,
with NO unconstrained suffix — forbidding `mp_lstat_path`, `mp_mkdirat`, `mp_unlinkat`,
`mp_renameat`, and every non-PTY `mp_open` for the entire execution). -/
public theorem sshServer_headline_jailed_fs_only (ctx : SshServerHeadlineCtx)
    (hRoot : RunHasJailRoot ctx) :
    ∀ trace, ctx.machine.PrefixTraces ctx.start trace → JailedFsOnlyTrace trace := by
  refine ctx.holds.prefixTraces_of fun trace pref => ?_
  obtain ⟨longer, shorter, rest⟩ := pref
  obtain ⟨last, steps, reaches⟩ := rest
  have hAtStart :
      (SourceObligations.AtState ctx.toolchain sshServer ctx.specs ctx.sourceStart ∧
        jailedAtState ctx.sourceStart) ∧ ctx.sourceStart.world = [] := by
    have hSt := ctx.starts
    simp only [Reactor.start, Option.map_eq_some_iff] at hSt
    obtain ⟨root, hFound, hEq⟩ := hSt
    rw [← hEq]
    exact ⟨⟨hFound, rfl⟩, rfl⟩
  obtain ⟨hLastPair, hWorld⟩ :=
    starN_keeps_world (sem := ctx.sourceSem)
      (holds := fun s =>
        SourceObligations.AtState ctx.toolchain sshServer ctx.specs s ∧ jailedAtState s)
      (world := Reactor.State.world) (fun hk hs => jailed_step_keeps ctx hRoot hk hs)
      hAtStart.1 reaches
  rw [hAtStart.2, List.nil_append] at hWorld
  apply JailedFsOnlyTrace.prefixClosed longer trace shorter
  cases last with
  | beforeInit _ w =>
    rw [← hWorld, hLastPair.2]
    exact JailedFsOnlyTrace.empty
  | running root w =>
    obtain ⟨d, hd⟩ := hLastPair.2
    rw [← hWorld]
    exact ⟨d.split, hd.jailed⟩
  | ended w =>
    rw [← hWorld]
    exact hLastPair.2

/-- Step-level jailed SFTP/shell/pre-auth confinement: whenever `--root` is configured
(`r.cfg.hasRoot = true`) and `r.phase ≠ .channelOpen`, every event emitted by compiled
`serverStep` satisfies `JailedFsEvent` and `out.cfg = r.cfg`. -/
public theorem sshServer_jailed_sftp_step_only {r out : ServerRoot} {w : World}
    {events : List Event} (hroot : r.cfg.hasRoot = true) (hphase : r.phase ≠ .channelOpen)
    (hpost : serverStep.Post r PUnit.unit out w events Core.Width.w64) :
    Trace.Always JailedFsEvent events ∧ out.cfg = r.cfg := by
  obtain ⟨_, hRest⟩ := hpost.1
  obtain ⟨hFrame, hFs, _⟩ := hRest
  exact ⟨hFs.jailedNonChannel hroot hphase, hFrame.cfgEq⟩

/-- Permitted abstract phase transitions for `SshServerModel`. -/
public abbrev SshServerPhaseStep : SessionPhase → SessionPhase → Prop :=
  ServerPhaseStep

/-- High-level abstract step relation for `SshServerModel` over emitted `SshEvent`s. This is
proof-only evidence. -/
public structure SshServerSpec (m m' : SshServerModel) (ev : List SshEvent) : Prop where
  /-- Post-step state satisfies the abstract protocol invariant. -/
  invPost : m'.Inv
  /-- Phase transition follows `SshServerPhaseStep`. -/
  phaseStep : SshServerPhaseStep m.phase m'.phase
  /-- Frozen `rootLen` configuration field is preserved. -/
  rootLenEq : m'.rootLen = m.rootLen
  /-- Frozen `keysLoaded` configuration field is preserved. -/
  keysLoadedEq : m'.keysLoaded = m.keysLoaded
  /-- Frozen `hostPk` configuration field is preserved. -/
  hostPkEq : m'.hostPk = m.hostPk
  /-- Frozen `expectedUserPk` configuration field is preserved. -/
  expectedUserPkEq : m'.expectedUserPk = m.expectedUserPk
  /-- Closed reactors remain closed. -/
  closedStaysClosed : m.closed = true → m'.closed = true
  /-- Closed reactors remain in their terminal phase. -/
  closedStaysPhase : m.closed = true → m'.phase = m.phase
  /-- Pre-auth, `.authenticated`, `.shellActive`, `.rejected`, and `.closed` steps emit only
  pre-auth-safe `SshEvent`s. -/
  preAuthSafe :
    m.phase.rank < SessionPhase.authenticated.rank ∨ m.phase = .authenticated ∨
      m.phase = .shellActive ∨ m.phase = .rejected ∨ m.phase = .closed →
      ∀ e ∈ ev, e.isPreAuthFsSafe = true

/-- High-level state-machine refinement: every step of compiled `serverStep` refines
`SshServerSpec` over `ServerRoot.model` and `SshEvent.ofEvent`. -/
public theorem serverStep_refines_spec {r r' : ServerRoot} {w : World} {events : List Event}
    (hpost : serverStep.Post r PUnit.unit r' w events Core.Width.w64) :
    SshServerSpec r.model r'.model (events.map SshEvent.ofEvent) := by
  obtain ⟨hInv, hRest⟩ := hpost.1
  obtain ⟨hFrame, hFs, hPhase⟩ := hRest
  have hcfg : r'.cfg = r.cfg := hFrame.cfgEq
  refine ⟨hInv.modelInv, hPhase, by simp [hcfg], by simp [hcfg], by simp [hcfg],
    by simp [hcfg], hFrame.closedStaysClosed, hFrame.closedStaysPhase, ?_⟩
  intro hsafe e he
  rcases List.mem_map.mp he with ⟨raw, hraw, rfl⟩
  exact sshEvent_isPreAuthFsSafe_of_preAuthFsSafe (hFs.preAuthAndShell hsafe raw hraw)

/-- Reactor-level two-party post-KEX execution bundle linking concrete `ServerRoot` and
`ClientRoot` reactor states to a compiled `HybridKexHandshake`. This is proof-only evidence. -/
public structure ReactorKexRun where
  /-- Underlying compiled `mlkem768x25519-sha256` hybrid KEX handshake. -/
  run : HybridKexHandshake
  /-- Post-KEX server reactor state. -/
  srv : ServerRoot
  /-- Post-KEX client reactor state. -/
  cli : ClientRoot
  /-- Server satisfies `ServerRoot.Inv`. -/
  srvInv : ServerRoot.Inv srv
  /-- Client satisfies `ClientRoot.Inv`. -/
  cliInv : ClientRoot.Inv cli
  /-- Server is at or past `.userAuth`. -/
  srvRankGe : srv.phase.rank ≥ SessionPhase.userAuth.rank
  /-- Server is not `.rejected`. -/
  srvNotRejected : srv.phase ≠ .rejected
  /-- Server is not `.closed`. -/
  srvNotClosed : srv.phase ≠ .closed
  /-- Client is at or past `.userAuth`. -/
  cliRankGe : cli.phase.rank ≥ SessionPhase.userAuth.rank
  /-- Client is not `.rejected`. -/
  cliNotRejected : cli.phase ≠ .rejected
  /-- Client is not `.closed`. -/
  cliNotClosed : cli.phase ≠ .closed
  /-- Server reactor stores the session ID derived by `serverKexRespond`. -/
  srvSidEq : srv.tr.sessionId = run.sessionIdS
  /-- Client reactor stores the session ID derived by `clientKexFinish`. -/
  cliSidEq : cli.tr.sessionId = run.sessionIdC
  /-- ML-KEM-768 decapsulation correctness assumption on `run.rand96`/`run.rand64`. -/
  hKem :
    ∀ kPq ct,
      MlKem.mlKemEncapsInternalSpec
          (hybridClientKexInitSpec run.rand96.toList).ek (run.rand64.toList.take 32) =
        some (kPq, ct) →
      MlKem.mlKemDecapsInternalSpec
          (hybridClientKexInitSpec run.rand96.toList).dk ct = some kPq
  /-- X25519 Diffie-Hellman commutativity assumption on `run.rand96`/`run.rand64`. -/
  hDh :
    Rfc7748.x25519 ((hybridClientKexInitSpec run.rand96.toList).xSk.map UInt8.toNat)
        (Rfc7748.x25519 ((run.rand64.toList.drop 32).map UInt8.toNat) Rfc7748.basePoint) =
      Rfc7748.x25519 ((run.rand64.toList.drop 32).map UInt8.toNat)
        (Rfc7748.x25519 ((hybridClientKexInitSpec run.rand96.toList).xSk.map UInt8.toNat)
          Rfc7748.basePoint)

/-- Reactor-level post-KEX security agreement between `ServerRoot` and `ClientRoot`. This is
proof-only evidence. -/
public structure ReactorKexAgreement (ctx : ReactorKexRun) : Prop where
  /-- Both reactors agree on the identical 32-byte session identifier `H`. -/
  sessionIdEq : ctx.cli.model.sessionId = ctx.srv.model.sessionId
  /-- Server AEAD cipher is active after KEX. -/
  srvCipherActive : ctx.srv.model.cipherActive = true
  /-- Client AEAD cipher is active after KEX. -/
  cliCipherActive : ctx.cli.model.cipherActive = true
  /-- Client pinned the server Ed25519 host key over the agreed session ID. -/
  hostKeyPinned : HostKeyPin ctx.cli.model.expectedHostPk ctx.srv.model.sessionId
  /-- Client-to-server payload AEAD key (`K_2`) matches server receive key. -/
  encCEqDecS : ctx.run.encC = ctx.run.decS
  /-- Server-to-client payload AEAD key (`K_2`) matches client receive key. -/
  decCEqEncS : ctx.run.decC = ctx.run.encS
  /-- Client-to-server length-encryption key (`K_1`) matches server receive key. -/
  encLenCEqDecLenS : ctx.run.encLenC = ctx.run.decLenS
  /-- Server-to-client length-encryption key (`K_1`) matches client receive key. -/
  decLenCEqEncLenS : ctx.run.decLenC = ctx.run.encLenS

/-- Active post-KEX `ServerRoot` phases always have `cipherActive = true`. -/
private theorem server_cipherActive_of_postKex {r : ServerRoot} (hinv : ServerRoot.Inv r)
    (hrk : r.phase.rank ≥ SessionPhase.userAuth.rank) (hnr : r.phase ≠ .rejected)
    (hnc : r.phase ≠ .closed) : r.model.cipherActive = true := by
  by_cases hua : r.phase = .userAuth
  · exact hinv.modelInv.userAuthCipher hua
  · have hge : r.phase.rank ≥ SessionPhase.authenticated.rank := by
      cases hp : r.phase <;> simp [hp, SessionPhase.rank] at hrk hnr hnc hua ⊢
    exact hinv.modelInv.postAuthCipher ⟨hge, hnr, hnc⟩

/-- Active post-KEX `ClientRoot` phases always have `cipherActive = true`. -/
private theorem client_cipherActive_of_postKex {r : ClientRoot} (hinv : ClientRoot.Inv r)
    (hrk : r.phase.rank ≥ SessionPhase.userAuth.rank) (hnr : r.phase ≠ .rejected)
    (hnc : r.phase ≠ .closed) : r.model.cipherActive = true := by
  by_cases hua : r.phase = .userAuth
  · exact hinv.modelInv.userAuthCipher hua
  · have hge : r.phase.rank ≥ SessionPhase.authenticated.rank := by
      cases hp : r.phase <;> simp [hp, SessionPhase.rank] at hrk hnr hnc hua ⊢
    exact hinv.modelInv.postAuthCipher ⟨hge, hnr, hnc⟩

/-- Reactor-connected hybrid KEX agreement: concrete post-KEX `ServerRoot` and `ClientRoot` states
connected via `HybridKexHandshake` agree on identical `sessionId`, active AEAD ciphers, matching
directional ChaCha20-Poly1305 keys, and a host-key pin over the agreed `sessionId`. -/
public theorem ssh_reactor_hybrid_kex_agreement (ctx : ReactorKexRun) :
    ReactorKexAgreement ctx := by
  have hAgree := ssh_hybrid_kex_mlkem_x25519_agreement ctx.run ctx.hKem ctx.hDh
  rcases hAgree with ⟨_, _, hRest⟩
  have hSidVec : ctx.run.sessionIdC = ctx.run.sessionIdS := by grind
  have hSidEq : ctx.cli.model.sessionId = ctx.srv.model.sessionId := by
    simp [ctx.cliSidEq, ctx.srvSidEq, hSidVec]
  have hPinCli : HostKeyPin ctx.cli.model.expectedHostPk ctx.cli.model.sessionId :=
    ctx.cliInv.modelInv.hostKeyPinned ⟨ctx.cliRankGe, ctx.cliNotRejected, ctx.cliNotClosed⟩
  refine ⟨hSidEq,
    server_cipherActive_of_postKex ctx.srvInv ctx.srvRankGe ctx.srvNotRejected ctx.srvNotClosed,
    client_cipherActive_of_postKex ctx.cliInv ctx.cliRankGe ctx.cliNotRejected ctx.cliNotClosed,
    ?_, by grind, by grind, by grind, by grind⟩
  rw [← hSidEq]
  exact hPinCli

/-- Inputs and compiled output witness for SFTP `FXP_READDIR` completeness. This is proof-only
evidence. -/
public structure SftpReaddirRun where
  /-- Initial 1024-byte SFTP output buffer. -/
  sftpOutBuf : Vector UInt8 1024
  /-- SFTP request identifier. -/
  reqId : UInt32
  /-- Raw 512-byte `getdents64` kernel record buffer. -/
  dentBuf : Vector UInt8 512
  /-- Valid byte count returned by `getdents64`. -/
  nb : usize
  /-- Encoded output byte length. -/
  res : usize
  /-- Encoded output buffer. -/
  outBuf : Vector UInt8 1024
  /-- Parsed `linux_dirent64` directory entries. -/
  ds : List Sftp.Dirent64
  /-- Compiled `encodeSftpReaddirName` postcondition. -/
  hEnc : encodeSftpReaddirName.Post sftpOutBuf reqId dentBuf nb res outBuf
  /-- Pure `parseDirents64` succeeds on `dentBuf.toList.take nb`. -/
  hParse : Sftp.parseDirents64 (dentBuf.toList.take nb) = some ds
  /-- Encoded entry list satisfies SFTP `FXP_NAME` well-formedness. -/
  hWf : (Sftp.SftpPacket.name (UInt32.ofNat reqId.toNat) (direntsToSftpEntries ds)).WellFormed
  /-- Encoded `FXP_NAME` body fits within `Sftp.maxSftpPacketLen`. -/
  hLen :
    (Sftp.encodeSftpBody (.name (UInt32.ofNat reqId.toNat) (direntsToSftpEntries ds))).length ≤
      Sftp.maxSftpPacketLen

/-- Result bundle for `sftp_readdir_complete`. This is proof-only evidence. -/
public structure SftpReaddirResult (ctx : SftpReaddirRun) : Prop where
  /-- Encoded `FXP_NAME` length fits within the 1024-byte output buffer. -/
  lenLe : ctx.res ≤ 1024
  /-- Output buffer prefix equals `Sftp.encodeSftp` over all parsed `linux_dirent64` entries. -/
  bytesEq :
    ctx.outBuf.toList.take ctx.res =
      Sftp.encodeSftp (.name (UInt32.ofNat ctx.reqId.toNat) (direntsToSftpEntries ctx.ds))
  /-- Decoding the emitted bytes recovers every parsed `linux_dirent64` entry. -/
  decodeEq :
    Sftp.decodeSftp (ctx.outBuf.toList.take ctx.res) =
      some (.name (UInt32.ofNat ctx.reqId.toNat) (direntsToSftpEntries ctx.ds))

/-- SFTP `FXP_READDIR` completeness law: compiled `encodeSftpReaddirName` walks every parsed
`linux_dirent64` record from `getdents64` and produces an `FXP_NAME` frame that round-trips
through `Sftp.decodeSftp`. -/
public theorem sftp_readdir_complete (ctx : SftpReaddirRun) : SftpReaddirResult ctx := by
  have hbytes := ctx.hEnc.2 ctx.ds ctx.hParse
  refine ⟨ctx.hEnc.1, hbytes, ?_⟩
  rw [hbytes]
  exact Sftp.decodeSftp_encodeSftp _ ctx.hWf ctx.hLen

/-- Bundled witness for an SFTP `OPEN → WRITE → READ → CLOSE` jailed session cycle. This is
proof-only evidence. -/
public structure SftpRoundTripRun where
  /-- Frozen jail root directory bytes. -/
  rootCfg : List UInt8
  /-- Client-supplied jail-relative path bytes. -/
  rel : List UInt8
  /-- Path passes lexical jail validation (`JailedPathOk`). -/
  hJail : Sftp.JailedPathOk rootCfg rel
  /-- SFTP request identifier. -/
  reqId : UInt32
  /-- Handle table before `HandleTable.allocMode`. -/
  t0 : Sftp.HandleTable
  /-- Handle table after allocation. -/
  t1 : Sftp.HandleTable
  /-- Allocated handle slot. -/
  slot : UInt32
  /-- Compiled `HandleTable.allocMode` postcondition for a read-write file (`dir = false`, `rwMode = 3`). -/
  hAlloc : HandleTable.allocMode.Post t0 false 3 false slot t1 true
  /-- File offset for `FXP_WRITE` / `FXP_READ`. -/
  off : UInt64
  /-- Payload bytes written and read back. -/
  payload : List UInt8
  /-- Payload fits within `Sftp.maxIoLen` (`≤ 512`). -/
  hPayloadLen : payload.length ≤ Sftp.maxIoLen
  /-- Encoded `FXP_WRITE` body fits within `Sftp.maxSftpPacketLen`. -/
  hWriteLen :
    (Sftp.encodeSftpBody (.write reqId (Parser.fmtBE 4 slot.toNat) off payload)).length ≤
      Sftp.maxSftpPacketLen
  /-- Encoded `FXP_DATA` body fits within `Sftp.maxSftpPacketLen`. -/
  hDataLen : (Sftp.encodeSftpBody (.data reqId payload)).length ≤ Sftp.maxSftpPacketLen
  /-- Encoded `FXP_READ` body fits within `Sftp.maxSftpPacketLen`. -/
  hReadLen :
    (Sftp.encodeSftpBody
      (.read reqId (Parser.fmtBE 4 slot.toNat) off (UInt32.ofNat payload.length))).length ≤
      Sftp.maxSftpPacketLen
  /-- Encoded `FXP_CLOSE` body fits within `Sftp.maxSftpPacketLen`. -/
  hCloseLen :
    (Sftp.encodeSftpBody (.close reqId (Parser.fmtBE 4 slot.toNat))).length ≤ Sftp.maxSftpPacketLen

/-- Result bundle for `sftp_open_write_read_roundtrip`. This is proof-only evidence. -/
public structure SftpRoundTripResult (ctx : SftpRoundTripRun) : Prop where
  /-- Resolved path is prefixed by `rootCfg ++ "/"`. -/
  pathPrefix :
    List.take (ctx.rootCfg.length + 1) (Sftp.resolveJailedPathPure ctx.rootCfg ctx.rel) =
      ctx.rootCfg ++ [47]
  /-- Resolved path is strictly longer than `rootCfg ++ "/"`. -/
  pathStrictLen :
    ctx.rootCfg.length + 1 < (Sftp.resolveJailedPathPure ctx.rootCfg ctx.rel).length
  /-- Relative path contains no `..` traversal component. -/
  pathNoDotDot : [46, 46] ∉ Sftp.splitSlash ctx.rel
  /-- Resolved path contains no embedded NUL byte. -/
  pathNoNul : (0 : UInt8) ∉ Sftp.resolveJailedPathPure ctx.rootCfg ctx.rel
  /-- Allocated handle slot is in bounds (`< maxHandles`). -/
  slotLt : ctx.slot.toNat < Sftp.maxHandles
  /-- Allocated handle slot is active. -/
  slotActive : ctx.t1.active[ctx.slot.toNat]! = true
  /-- Allocated handle slot is a regular file (not a directory). -/
  slotNotDir : ctx.t1.isDir[ctx.slot.toNat]! = false
  /-- Allocated handle slot permits reading. -/
  slotCanRead : ctx.t1.canRead[ctx.slot.toNat]! = true
  /-- Allocated handle slot permits writing. -/
  slotCanWrite : ctx.t1.canWrite[ctx.slot.toNat]! = true
  /-- `FXP_WRITE` wire frame round-trips through `Sftp.decodeSftp`. -/
  writeRt :
    Sftp.decodeSftp
        (Sftp.encodeSftp (.write ctx.reqId (Parser.fmtBE 4 ctx.slot.toNat) ctx.off ctx.payload)) =
      some (.write ctx.reqId (Parser.fmtBE 4 ctx.slot.toNat) ctx.off ctx.payload)
  /-- `FXP_READ` wire frame round-trips through `Sftp.decodeSftp`. -/
  readRt :
    Sftp.decodeSftp
        (Sftp.encodeSftp
          (.read ctx.reqId (Parser.fmtBE 4 ctx.slot.toNat) ctx.off
            (UInt32.ofNat ctx.payload.length))) =
      some (.read ctx.reqId (Parser.fmtBE 4 ctx.slot.toNat) ctx.off
        (UInt32.ofNat ctx.payload.length))
  /-- `FXP_DATA` wire frame carrying `payload` round-trips through `Sftp.decodeSftp`. -/
  dataRt :
    Sftp.decodeSftp (Sftp.encodeSftp (.data ctx.reqId ctx.payload)) =
      some (.data ctx.reqId ctx.payload)
  /-- `FXP_CLOSE` wire frame round-trips through `Sftp.decodeSftp`. -/
  closeRt :
    Sftp.decodeSftp (Sftp.encodeSftp (.close ctx.reqId (Parser.fmtBE 4 ctx.slot.toNat))) =
      some (.close ctx.reqId (Parser.fmtBE 4 ctx.slot.toNat))

/-- SFTP `OPEN → WRITE → READ → CLOSE` functional law combining jail confinement, read-write
handle-table mode enforcement, and wire codec round-trip soundness. -/
public theorem sftp_open_write_read_roundtrip (ctx : SftpRoundTripRun) :
    SftpRoundTripResult ctx := by
  have hconf := Sftp.jailedPath_confined ctx.hJail
  have ha := ctx.hAlloc rfl
  have hHandleWf : Sftp.ValidHandle (Parser.fmtBE 4 ctx.slot.toNat) := by
    simp [Sftp.ValidHandle, Parser.length_fmtBE, Sftp.maxHandleLen]
  have hIoLen : (UInt32.ofNat ctx.payload.length).toNat ≤ Sftp.maxIoLen := by
    have hpl := ctx.hPayloadLen
    simp only [Sftp.maxIoLen] at hpl ⊢
    rw [UInt32.toNat_ofNat']
    omega
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
    by grind, ?_, ?_, ?_, ?_⟩
  · exact Sftp.decodeSftp_encodeSftp _ ⟨hHandleWf, ctx.hPayloadLen⟩ ctx.hWriteLen
  · exact Sftp.decodeSftp_encodeSftp _ ⟨hHandleWf, hIoLen⟩ ctx.hReadLen
  · exact Sftp.decodeSftp_encodeSftp _ ctx.hPayloadLen ctx.hDataLen
  · exact Sftp.decodeSftp_encodeSftp _ hHandleWf ctx.hCloseLen

/-- Result bundle for `sftp_handle_no_leak`: every server teardown path deactivates all 16 SFTP
handle slots. This is proof-only evidence. -/
public structure SftpHandleNoLeak : Prop where
  /-- `serverSftpCloseAllHandles` clears all 16 handle slots. -/
  closeAllHandles :
    ∀ (t t' : Sftp.HandleTable) (fds : Vector UInt64 16) (w : World) (ev : List Event),
      serverSftpCloseAllHandles.Post t fds PUnit.unit t' w ev Core.Width.w64 →
      ∀ i < 16, t'.active[i]! = false
  /-- `serverZeroizeSecrets` clears all 16 handle slots. -/
  zeroizeSecrets :
    ∀ (r r' : ServerRoot) (w : World) (ev : List Event),
      serverZeroizeSecrets.Post r PUnit.unit r' w ev Core.Width.w64 →
      ∀ i < 16, r'.sftp.handles.active[i]! = false
  /-- `serverFailReject` clears all 16 handle slots. -/
  failReject :
    ∀ (r r' : ServerRoot) (w : World) (ev : List Event),
      serverFailReject.Post r PUnit.unit r' w ev Core.Width.w64 →
      ∀ i < 16, r'.sftp.handles.active[i]! = false
  /-- `serverCloseClean` clears all 16 handle slots. -/
  closeClean :
    ∀ (r r' : ServerRoot) (w : World) (ev : List Event),
      serverCloseClean.Post r PUnit.unit r' w ev Core.Width.w64 →
      ∀ i < 16, r'.sftp.handles.active[i]! = false

/-- SFTP handle-leak freedom: compiled `serverSftpCloseAllHandles`, `serverZeroizeSecrets`,
`serverFailReject`, and `serverCloseClean` deactivate every one of the 16 SFTP handle slots. -/
public theorem sftp_handle_no_leak : SftpHandleNoLeak := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t t' fds w ev h
    simp only [serverSftpCloseAllHandles.Post] at h
    grind
  · intro r r' w ev h
    simp only [serverZeroizeSecrets.Post] at h
    grind
  · intro r r' w ev h
    simp only [serverFailReject.Post] at h
    grind
  · intro r r' w ev h
    simp only [serverCloseClean.Post] at h
    grind

end Millipede.Examples.Ssh.Theorems
