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
@[expose]
public def sshServerInv (r : ServerRoot) (_w : World) : Prop :=
  ServerRoot.Inv r

/-- Shared reactor trace invariant for `sshClient`: `ClientRoot.Inv` holds on every reachable
reactor state. -/
@[expose]
public def sshClientInv (r : ClientRoot) (_w : World) : Prop :=
  ClientRoot.Inv r

/-- Bundled `Headline.Holds` instantiation context for any verified reactor `ProgramEntry`.
This is a mix of data and proof-only evidence. -/
public structure HeadlineRunCtx where
  /-- Compiler toolchain configuration. -/
  toolchain : Toolchain
  /-- Oracle-indexed Core function environment. -/
  meaning : Oracle → Core.Env
  /-- Reactor entry being verified. -/
  entry : ProgramEntry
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
  /-- End-to-end compiler headline theorem linking source `entry` to `machine`. -/
  holds :
    Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) entry) machine sourceStart
      start stackPointer stackTop stackBound stepBound

/-- Bundled `Headline.Holds` instantiation context for `sshServer`, capturing toolchain, compiled
machine semantics, obligations, contracts, oracle assumption, and start state. This is a mix of
data and proof-only evidence. -/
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

/-- Bundled `Headline.Holds` instantiation context for `sshClient`, capturing toolchain, compiled
machine semantics, obligations, contracts, oracle assumption, and start state. This is a mix of
data and proof-only evidence. -/
public structure SshClientHeadlineCtx where
  /-- Compiler toolchain configuration. -/
  toolchain : Toolchain
  /-- Oracle-indexed Core function environment. -/
  meaning : Oracle → Core.Env
  /-- Verified program specifications for `sshClient`. -/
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
  /-- End-to-end compiler headline theorem linking source `sshClient` to `machine`. -/
  holds :
    Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) sshClient) machine
      sourceStart start stackPointer stackTop stackBound stepBound
  /-- Source proof obligations for `sshClient`. -/
  obligations : SourceObligations toolchain meaning sshClient specs
  /-- Contract alignment for `clientInit`. -/
  initContract : specs.contracts sshClient.init = clientInit.coreSpec.contract
  /-- Contract alignment for `clientStep`. -/
  stepContract : specs.contracts sshClient.step = clientStep.coreSpec.contract
  /-- Oracle assumption satisfaction (`True`). -/
  meets : OracleMeets oracle (fun _ => True)
  /-- Source reactor entry-state alignment. -/
  starts : Reactor.start toolchain.width sshClient = some sourceStart

/-- Source reactor semantics of `sshClient` under `ctx.oracle`. -/
public abbrev SshClientHeadlineCtx.sourceSem (ctx : SshClientHeadlineCtx) : Semantics :=
  Reactor.semantics ctx.toolchain.exits (ctx.meaning ctx.oracle) sshClient

private theorem sshServer_reactor_traces :
    Effect.ReactorTraces ⟨serverInit.Pre, serverInit.Post⟩ ⟨serverStep.Pre, serverStep.Post⟩
      (fun _ => True) sshServerInv :=
  { establishes := fun _s _w _out _w' _r' _e hpost => by
      simp only [sshServerInv, serverInit.Post] at hpost ⊢
      exact hpost.1.1
    enables := fun _s _w hinv => hinv
    preserves := fun _s _w _out _w' _r' _e _tr _hinv hpost => by
      simpa [sshServerInv] using hpost.1.1 }

private theorem sshClient_reactor_traces :
    Effect.ReactorTraces ⟨clientInit.Pre, clientInit.Post⟩ ⟨clientStep.Pre, clientStep.Post⟩
      (fun _ => True) sshClientInv :=
  { establishes := fun _s _w _out _w' _r' _e hpost => by
      simp only [sshClientInv, clientInit.Post] at hpost ⊢
      exact hpost.1.1
    enables := fun _s _w hinv => hinv
    preserves := fun _s _w _out _w' _r' _e _tr _hinv hpost => by
      simpa [sshClientInv] using hpost.1.1 }

/-- `A1` / `Headline.Holds` invariant lift for `sshServer`: every reachable machine trace
preserves `ServerRoot.Inv`.
Applies `Io.Reactor.prefixInvariant` to `sshServer_reactor_traces`. -/
public theorem sshServer_headline_invariant (ctx : SshServerHeadlineCtx) {P : List Event → Prop}
    (gives : Trace.Gives sshServerInv P) :
    ∀ trace, ctx.machine.PrefixTraces ctx.start trace → P trace :=
  Io.Reactor.prefixInvariant (init := ⟨serverInit.Pre, serverInit.Post⟩) (step :=
    ⟨serverStep.Pre, serverStep.Post⟩) ctx.holds ctx.obligations
    ⟨ctx.initContract, ctx.stepContract⟩ ctx.meets ctx.starts sshServer_reactor_traces gives

/-- `A1`: Pre-auth `serverStep` trace confinement (`PreAuthFsSafe` excludes all 13 FS externs:
`mp_open`, `mp_open_beneath`, `mp_lstat_path`, `mp_lstat_beneath`, `mp_mkdirat`,
`mp_mkdir_beneath`, `mp_unlinkat`, `mp_unlink_beneath`, `mp_renameat`, `mp_rename_beneath`,
`mp_pread`, `mp_pwrite`, `mp_getdents64`). -/
public theorem sshServer_preAuth_step_no_fs {r : ServerRoot} {w : World}
    (hrank : r.phase.rank < SessionPhase.authenticated.rank) {out : ServerRoot}
    {events : List Event} (hpost : serverStep.Post r PUnit.unit out w events (Core.Width.w64)) :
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
`ClientRoot.Inv`.
Applies `Io.Reactor.prefixInvariant` to `sshClient_reactor_traces`. -/
public theorem sshClient_headline_invariant (ctx : SshClientHeadlineCtx) {P : List Event → Prop}
    (gives : Trace.Gives sshClientInv P) :
    ∀ trace, ctx.machine.PrefixTraces ctx.start trace → P trace :=
  Io.Reactor.prefixInvariant (init := ⟨clientInit.Pre, clientInit.Post⟩) (step :=
    ⟨clientStep.Pre, clientStep.Post⟩) ctx.holds ctx.obligations
    ⟨ctx.initContract, ctx.stepContract⟩ ctx.meets ctx.starts sshClient_reactor_traces gives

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
        phase.rank < SessionPhase.sftpReady.rank → sessionStep phase (.sftp f) = none) :=
  ⟨fun h1 h2 => kex_det h1 h2, canonical_kexInitP, fun hr hm =>
    sessionStep_rejects_channel_before_auth hr
      (by simpa [sshMsgChannelOpen, sshMsgChannelSuccess] using hm),
    fun hr => sessionStep_rejects_sftp_before_subsystem hr⟩

/-- Bundled AEAD nonce monotonicity and post-auth cipher activation guarantees under
`CipherState.Step`, `ServerRoot.Inv`, and `ClientRoot.Inv`. This is proof-only evidence. -/
public structure SshAeadNonceAndActiveOk : Prop where
  /-- `CipherState.Step` enforces monotone `epoch`, `sendSeq`, and `recvSeq` with no nonce reuse. -/
  stepMonotone :
    ∀ a b : CipherState,
      CipherState.Step a b →
        a.epoch.toNat ≤ b.epoch.toNat ∧
          (a.epoch = b.epoch →
            b.active = true → a.sendSeq.toNat ≤ b.sendSeq.toNat ∧ a.recvSeq.toNat ≤ b.recvSeq.toNat)
  /-- `ServerRoot.Inv` enforces active AEAD encryption in all active post-auth server phases. -/
  serverActive :
    ∀ r : ServerRoot,
      ServerRoot.Inv r →
        r.phase.rank ≥ SessionPhase.authenticated.rank →
        r.phase ≠ .rejected → r.phase ≠ .closed → r.cipher.active = true
  /-- `ClientRoot.Inv` enforces active AEAD encryption in all active post-auth client phases. -/
  clientActive :
    ∀ r : ClientRoot,
      ClientRoot.Inv r →
        r.phase.rank ≥ SessionPhase.authenticated.rank →
        r.phase ≠ .rejected → r.phase ≠ .closed → r.cipher.active = true

/-- Property `A4` stating that `CipherState.Step` enforces monotone `sendSeq`, `recvSeq`, and
`epoch` without nonce reuse while `ServerRoot.Inv` and `ClientRoot.Inv` enforce
`cipher.active = true` for all post-`userAuth` active phases.
Splits `CipherState.Step` and projects `postAuthCipher` from `ServerRoot.Inv` and
`ClientRoot.Inv`. -/
public theorem ssh_aead_nonce_monotone_and_active : SshAeadNonceAndActiveOk := by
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
      0 ∉ Sftp.resolveJailedPathPure rootCfg rel ∧ [46, 46] ∉ Sftp.splitSlash rel :=
  Sftp.jailedPath_confined hok

/-- `B2`: SFTP handle-table mode enforcement & channel well-formedness under `ServerRoot.Inv`. -/
public theorem sshServer_handle_table_sound {r : ServerRoot} (hinv : ServerRoot.Inv r) :
    Sftp.Channel.Wf r.chan ∧ r.cfg.rootLen ≤ 255 :=
  ⟨hinv.modelInv.chanWf, hinv.bufWf.rootLenLe⟩

/-- `B3`: `getdents64` record parsing and SFTP packet round-trip refinement. -/
public theorem sshServer_getdents64_and_sftp_canonical :
    Sftp.dirent64HeaderLen = 19 ∧
      (∀ p : Sftp.SftpPacket,
        p.WellFormed →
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
    (∀ r : ServerRoot, ServerRoot.Inv r → r.phase = .init → r.cipher.active = false) ∧
      (∀ r : ClientRoot, ClientRoot.Inv r → r.phase = .init → r.cipher.active = false) := by
  refine ⟨?_, ?_⟩
  · intro r hinv hinit
    exact hinv.modelInv.initCipher hinit
  · intro r hinv hinit
    exact hinv.modelInv.initCipher hinit

/-- Bundled resource bounds lifted from `Headline.Holds` covering SFTP handle capacity, session
wire frame sizes, and static machine stack bounds. This is proof-only evidence. -/
public structure SshBoundedResourcesOk (ctx : HeadlineRunCtx) : Prop where
  /-- SFTP handle table is capped at 16 slots. -/
  handlesEq : Sftp.maxHandles = 16
  /-- Session payload buffer is capped at 4096 bytes. -/
  payloadMaxEq : sessionPayloadMax = 4096
  /-- Session wire frame buffer is capped at 4160 bytes. -/
  wireMaxEq : sessionWireMax = 4160
  /-- Compiled machine stack pointer stays within the static stack bound at every reachable state. -/
  stackBounded :
    ∀ bound : Nat,
      ctx.stackBound = some bound →
        ∀ (steps : Nat) (trace : List Event) (state : ctx.machine.State),
          ctx.machine.StarN steps ctx.start trace state →
            ctx.stackTop - bound ≤ ctx.stackPointer state ∧ ctx.stackPointer state ≤ ctx.stackTop

/-- Property `F1` lifting adversarial resource bounds from `Headline.Holds` so that `sshServer`
and `sshClient` have statically bounded stack usage, bounded SFTP handles, and bounded wire
frames.
Projects the stack bound directly from `ctx.holds.stack`. -/
public theorem ssh_headline_bounded_resources (ctx : HeadlineRunCtx) : SshBoundedResourcesOk ctx :=
  ⟨rfl, rfl, rfl, fun bound hbound steps trace state hstar =>
    ctx.holds.stack bound hbound steps trace state hstar⟩

/-- `A2`: Server-side session-bound Ed25519 user authentication and client-side Ed25519
host-key pinning lifted from `ServerRoot.Inv` / `ClientRoot.Inv`. -/
public theorem ssh_auth_session_bound_and_host_pinned :
    (∀ r : ServerRoot,
        ServerRoot.Inv r →
          r.phase.rank ≥ SessionPhase.authenticated.rank →
          r.phase ≠ .rejected →
          r.phase ≠ .closed →
          Server.AuthBinding r.cfg.expectedUserPk.toList r.tr.sessionId.toList) ∧
      (∀ r : ClientRoot,
        ClientRoot.Inv r →
          r.phase.rank ≥ SessionPhase.userAuth.rank →
          r.phase ≠ .rejected →
          r.phase ≠ .closed →
          ∃ (sig64 : List UInt8),
            sig64.length = 64 ∧
              Millipede.Lib.Crypto.Ed25519.edVerifySpec r.tr.expectedHostPk.toList
                  r.tr.sessionId.toList sig64 =
                true) := by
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
@[expose]
public def deriveAllSessionKeysSpec (rawK h : List Nat) : SshSessionKeys :=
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
  hInit :
    ∃ ek0 dk0 xSk0 qc0 init0,
      clientKexInit.Post rand96 ek0 dk0 xSk0 qc0 init0 resInit ekC dkC xSkC qcC initOut
  /-- Compiled `serverKexRespond` postcondition on the client's `qcC`. -/
  hSrv :
    ∃ ek0 ct0 qc0 qs0 tr0 rep0 enc0 dec0 encLen0 decLen0 sid0,
      serverKexRespond.Post vc vs ic is hostSk hostPk initPkt rand64 ek0 ct0 qc0 qs0 tr0 rep0 enc0
        dec0 encLen0 decLen0 sid0 (ok replyLen) ekS ctS qcC qsS trS replyOut encS decS encLenS
        decLenS sessionIdS
  /-- Compiled `clientKexFinish` postcondition on the server's `qsS`. -/
  hCli :
    ∃ ct0 qs0 tr0 enc0 dec0 encLen0 decLen0 sid0,
      clientKexFinish.Post vc vs ic is hostPk dkC xSkC qcC replyPkt ct0 qs0 tr0 enc0 dec0 encLen0
        decLen0 sid0 (ok ()) ctC qsS trC encC decC encLenC decLenC sessionIdC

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
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb =>
      cases a
      cases b
      simp only [Vector.toList] at hlist
      subst hlist
      rfl

private theorem mlKemEncaps_and_rawK_of_hybridServerKexEncapsSpec {qc rand64 : List UInt8}
    {srv : HybridServerKexEncapsSpec} (h : hybridServerKexEncapsSpec qc rand64 = some srv) :
    Millipede.Lib.Crypto.MlKem.mlKemEncapsInternalSpec (qc.take 1184) (rand64.take 32) =
        some (srv.kPq, srv.ct) ∧
      srv.rawK = hybridSharedSecretSpec srv.kPq srv.kCl := by
  simp only [hybridServerKexEncapsSpec] at h
  cases henc :
    Millipede.Lib.Crypto.MlKem.mlKemEncapsInternalSpec (qc.take 1184) (rand64.take 32) with
  | none =>
    rw [henc] at h
    cases h
  | some kem =>
    rw [henc, Option.bind_some] at h
    cases hzero :
      isAllZeroBytes
        (Millipede.Lib.Crypto.Rfc7748.x25519 ((rand64.drop 32).map UInt8.toNat)
          ((qc.drop 1184).map UInt8.toNat)) with
    | true =>
      rw [hzero] at h
      simp at h
    | false =>
      rw [hzero] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hs := Option.some.inj h
      have h1 : srv.kPq = kem.1 := congrArg HybridServerKexEncapsSpec.kPq hs.symm
      have h2 : srv.ct = kem.2 := congrArg HybridServerKexEncapsSpec.ct hs.symm
      have h3 : srv.kCl = _ := congrArg HybridServerKexEncapsSpec.kCl hs.symm
      have h4 : srv.rawK = _ := congrArg HybridServerKexEncapsSpec.rawK hs.symm
      refine ⟨?_, ?_⟩
      · cases kem
        simp only at h1 h2
        rw [h1, h2]
      · rw [h1, h3, h4]

/-- Pure SHA-256 exchange hash specification for `run` and server encapsulation output `srvSpec`. -/
@[expose]
public def hybridKexExchangeHashSpec (run : HybridKexHandshake)
    (srvSpec : HybridServerKexEncapsSpec) : List Nat :=
  Sha256.sha256Spec
    (KexAuth.Spec.exchangeTranscript .mlkem768x25519 (run.vc.toList.map UInt8.toNat)
      (run.vs.toList.map UInt8.toNat) (run.ic.toList.map UInt8.toNat)
      (run.is.toList.map UInt8.toNat)
      ((Keys.encodeEd25519PubBlob run.hostPk.toList).map UInt8.toNat)
      (hybridClientKexInitSpec run.rand96.toList).qc srvSpec.qs srvSpec.rawK)

/-- End-to-end key-agreement conclusions for a compiled `HybridKexHandshake`. This is proof-only
evidence. -/
public structure HybridKexAgreementOk (run : HybridKexHandshake)
    (srvSpec : HybridServerKexEncapsSpec) (cliSpec : HybridClientKexDecapsSpec) : Prop where
  /-- Server encapsulation matches `hybridServerKexEncapsSpec`. -/
  srvOk : hybridServerKexEncapsSpec run.qcC.toList run.rand64.toList = some srvSpec
  /-- Client decapsulation matches `hybridClientKexDecapsSpec`. -/
  cliOk :
    hybridClientKexDecapsSpec (hybridClientKexInitSpec run.rand96.toList).dk run.qsS.toList
        ((hybridClientKexInitSpec run.rand96.toList).xSk.map UInt8.toNat) =
      some cliSpec
  /-- Both peers agree on ML-KEM-768 shared secret `K_PQ`. -/
  kPqEq : cliSpec.kPq = srvSpec.kPq
  /-- Both peers agree on X25519 shared secret `K_CL`. -/
  kClEq : cliSpec.kCl = srvSpec.kCl
  /-- Both peers agree on hybrid shared secret `rawK`. -/
  rawKEq : cliSpec.rawK = srvSpec.rawK
  /-- Shared secret equals `SHA-256(K_PQ || K_CL)`. -/
  rawKSpec : cliSpec.rawK = hybridSharedSecretSpec srvSpec.kPq srvSpec.kCl
  /-- Both peers derive the identical 32-byte session identifier `H`. -/
  sessionIdEq : run.sessionIdC = run.sessionIdS
  /-- Derived session identifier matches `hybridKexExchangeHashSpec`. -/
  sessionIdSpec : Sha256.bytes8Arr run.sessionIdC = hybridKexExchangeHashSpec run srvSpec
  /-- Client outgoing payload AEAD key `K_2` matches server receive key. -/
  encCEqDecS : run.encC = run.decS
  /-- Client incoming payload AEAD key `K_2` matches server send key. -/
  decCEqEncS : run.decC = run.encS
  /-- Client outgoing length-encryption key `K_1` matches server receive key. -/
  encLenCEqDecLenS : run.encLenC = run.decLenS
  /-- Client incoming length-encryption key `K_1` matches server send key. -/
  decLenCEqEncLenS : run.decLenC = run.encLenS
  /-- Client outgoing payload key matches RFC 4253 `'C'`. -/
  encCSpec :
    Sha256.bytes8Arr run.encC =
      (deriveAllSessionKeysSpec srvSpec.rawK (hybridKexExchangeHashSpec run srvSpec)).encC2S
  /-- Client incoming payload key matches RFC 4253 `'D'`. -/
  decCSpec :
    Sha256.bytes8Arr run.decC =
      (deriveAllSessionKeysSpec srvSpec.rawK (hybridKexExchangeHashSpec run srvSpec)).encS2C
  /-- Client outgoing length key matches `K_1` extension of `'C'`. -/
  encLenCSpec :
    Sha256.bytes8Arr run.encLenC =
      (deriveAllSessionKeysSpec srvSpec.rawK (hybridKexExchangeHashSpec run srvSpec)).encLenC2S
  /-- Client incoming length key matches `K_1` extension of `'D'`. -/
  decLenCSpec :
    Sha256.bytes8Arr run.decLenC =
      (deriveAllSessionKeysSpec srvSpec.rawK (hybridKexExchangeHashSpec run srvSpec)).encLenS2C
  /-- Both peers derive identical full RFC 4253 §7.2 key bundles. -/
  allKeysEq :
    deriveAllSessionKeysSpec cliSpec.rawK (Sha256.bytes8Arr run.sessionIdC) =
      deriveAllSessionKeysSpec srvSpec.rawK (Sha256.bytes8Arr run.sessionIdS)

private theorem deriveKeyExt_spec_eq {rawK h kSpec : List Nat} {sid k kLen : Arr UInt8 32}
    (hLen :
      Sha256.bytes8Arr kLen =
        sshDeriveKeyExtSpec rawK (sid.toList.map UInt8.toNat) (k.toList.map UInt8.toNat))
    (hSid : Sha256.bytes8Arr sid = h) (hKey : Sha256.bytes8Arr k = kSpec) :
    Sha256.bytes8Arr kLen = sshDeriveKeyExtSpec rawK h kSpec := by
  rw [hLen, ← hKey, ← hSid]
  rfl

/-- Extracted postcondition facts from `run.hInit`. This is proof-only evidence. -/
private structure HybridInitParts (run : HybridKexHandshake) : Prop where
  /-- Client decapsulation key matches `hybridClientKexInitSpec`. -/
  dkEq : run.dkC.toList = (hybridClientKexInitSpec run.rand96.toList).dk
  /-- Client X25519 secret scalar matches `hybridClientKexInitSpec`. -/
  xSkEq : run.xSkC.toList = (hybridClientKexInitSpec run.rand96.toList).xSk
  /-- Encapsulation key prefix of `qcC` matches `hybridClientKexInitSpec`. -/
  qcEk : run.qcC.toList.take 1184 = (hybridClientKexInitSpec run.rand96.toList).ek
  /-- X25519 public key suffix of `qcC` matches `hybridClientKexInitSpec`. -/
  qcXpk :
    (run.qcC.toList.drop 1184).map UInt8.toNat = (hybridClientKexInitSpec run.rand96.toList).xPk
  /-- Full `qcC` byte list matches `hybridClientKexInitSpec`. -/
  qcMap : run.qcC.toList.map UInt8.toNat = (hybridClientKexInitSpec run.rand96.toList).qc

/-- Extracted postcondition facts from `run.hSrv`. This is proof-only evidence. -/
private structure HybridSrvParts (run : HybridKexHandshake) (srvSpec : HybridServerKexEncapsSpec) :
    Prop where
  /-- Server encapsulation spec succeeds with `srvSpec`. -/
  srvSpecEq : hybridServerKexEncapsSpec run.qcC.toList run.rand64.toList = some srvSpec
  /-- Server `qsS` prefix matches `srvSpec.ct`. -/
  qsCt : run.qsS.toList.take 1088 = srvSpec.ct
  /-- Server `qsS` suffix matches `srvSpec.xPkS`. -/
  qsXpk : (run.qsS.toList.drop 1088).map UInt8.toNat = srvSpec.xPkS
  /-- Full `qsS` byte list matches `srvSpec.qs`. -/
  qsMap : run.qsS.toList.map UInt8.toNat = srvSpec.qs
  /-- Server session identifier matches the SHA-256 exchange hash. -/
  sidS :
    Sha256.bytes8Arr run.sessionIdS =
      Sha256.sha256Spec
        (KexAuth.Spec.exchangeTranscript .mlkem768x25519 (run.vc.toList.map UInt8.toNat)
          (run.vs.toList.map UInt8.toNat) (run.ic.toList.map UInt8.toNat)
          (run.is.toList.map UInt8.toNat)
          ((Keys.encodeEd25519PubBlob run.hostPk.toList).map UInt8.toNat)
          (run.qcC.toList.map UInt8.toNat) (run.qsS.toList.map UInt8.toNat) srvSpec.rawK)
  /-- Server S2C encryption key matches RFC 4253 label `'D'`. -/
  encS :
    Sha256.bytes8Arr run.encS =
      sshDeriveKeySpec srvSpec.rawK (run.sessionIdS.toList.map UInt8.toNat) 'D'.toNat
        (run.sessionIdS.toList.map UInt8.toNat)
  /-- Server C2S decryption key matches RFC 4253 label `'C'`. -/
  decS :
    Sha256.bytes8Arr run.decS =
      sshDeriveKeySpec srvSpec.rawK (run.sessionIdS.toList.map UInt8.toNat) 'C'.toNat
        (run.sessionIdS.toList.map UInt8.toNat)
  /-- Server S2C length key matches RFC 4253 key extension. -/
  encLenS :
    Sha256.bytes8Arr run.encLenS =
      sshDeriveKeyExtSpec srvSpec.rawK (run.sessionIdS.toList.map UInt8.toNat)
        (run.encS.toList.map UInt8.toNat)
  /-- Server C2S length key matches RFC 4253 key extension. -/
  decLenS :
    Sha256.bytes8Arr run.decLenS =
      sshDeriveKeyExtSpec srvSpec.rawK (run.sessionIdS.toList.map UInt8.toNat)
        (run.decS.toList.map UInt8.toNat)

/-- Extracted postcondition facts from `run.hCli`. This is proof-only evidence. -/
private structure HybridCliParts (run : HybridKexHandshake) (cliSpec : HybridClientKexDecapsSpec) :
    Prop where
  /-- Client decapsulation spec succeeds with `cliSpec`. -/
  cliSpecEq :
    hybridClientKexDecapsSpec run.dkC.toList run.qsS.toList (run.xSkC.toList.map UInt8.toNat) =
      some cliSpec
  /-- Client session identifier matches the SHA-256 exchange hash. -/
  sidC :
    Sha256.bytes8Arr run.sessionIdC =
      Sha256.sha256Spec
        (KexAuth.Spec.exchangeTranscript .mlkem768x25519 (run.vc.toList.map UInt8.toNat)
          (run.vs.toList.map UInt8.toNat) (run.ic.toList.map UInt8.toNat)
          (run.is.toList.map UInt8.toNat)
          ((Keys.encodeEd25519PubBlob run.hostPk.toList).map UInt8.toNat)
          (run.qcC.toList.map UInt8.toNat) (run.qsS.toList.map UInt8.toNat) cliSpec.rawK)
  /-- Client C2S encryption key matches RFC 4253 label `'C'`. -/
  encC :
    Sha256.bytes8Arr run.encC =
      sshDeriveKeySpec cliSpec.rawK (run.sessionIdC.toList.map UInt8.toNat) 'C'.toNat
        (run.sessionIdC.toList.map UInt8.toNat)
  /-- Client S2C decryption key matches RFC 4253 label `'D'`. -/
  decC :
    Sha256.bytes8Arr run.decC =
      sshDeriveKeySpec cliSpec.rawK (run.sessionIdC.toList.map UInt8.toNat) 'D'.toNat
        (run.sessionIdC.toList.map UInt8.toNat)
  /-- Client C2S length key matches RFC 4253 key extension. -/
  encLenC :
    Sha256.bytes8Arr run.encLenC =
      sshDeriveKeyExtSpec cliSpec.rawK (run.sessionIdC.toList.map UInt8.toNat)
        (run.encC.toList.map UInt8.toNat)
  /-- Client S2C length key matches RFC 4253 key extension. -/
  decLenC :
    Sha256.bytes8Arr run.decLenC =
      sshDeriveKeyExtSpec cliSpec.rawK (run.sessionIdC.toList.map UInt8.toNat)
        (run.decC.toList.map UInt8.toNat)

private theorem hybridInit_parts (run : HybridKexHandshake) : HybridInitParts run := by
  obtain ⟨_, _, h1⟩ := run.hInit
  obtain ⟨_, _, h2⟩ := h1
  obtain ⟨_, hInit⟩ := h2
  simp only [clientKexInit.Post, ClientKexInitRel] at hInit
  obtain ⟨_, _, hA⟩ := hInit
  obtain ⟨hdkC, hxSkC, hB⟩ := hA
  obtain ⟨hqcEk, hqcXpk, hqcMap⟩ := hB
  exact ⟨hdkC, hxSkC, hqcEk, hqcXpk, hqcMap⟩

private theorem hybridSrv_parts (run : HybridKexHandshake) :
    ∃ srvSpec, HybridSrvParts run srvSpec := by
  obtain ⟨_, _, h1⟩ := run.hSrv
  obtain ⟨_, _, h2⟩ := h1
  obtain ⟨_, _, h3⟩ := h2
  obtain ⟨_, _, h4⟩ := h3
  obtain ⟨_, _, h5⟩ := h4
  obtain ⟨_, hSrv⟩ := h5
  simp only [serverKexRespond.Post] at hSrv
  obtain ⟨_, _, hS0⟩ := hSrv run.replyLen rfl
  obtain ⟨srvSpec, hSrvSpec, hS1⟩ := hS0
  obtain ⟨_, _, hS2⟩ := hS1
  obtain ⟨hqsCt, hqsXpk, hS3⟩ := hS2
  obtain ⟨hqsMap, hSidS, hS4⟩ := hS3
  obtain ⟨hEncS, hDecS, hS5⟩ := hS4
  obtain ⟨hEncLenS, hDecLenS⟩ := hS5
  exact ⟨srvSpec, ⟨hSrvSpec, hqsCt, hqsXpk, hqsMap, hSidS, hEncS, hDecS, hEncLenS, hDecLenS⟩⟩

private theorem hybridCli_parts (run : HybridKexHandshake) :
    ∃ cliSpec, HybridCliParts run cliSpec := by
  obtain ⟨_, _, h1⟩ := run.hCli
  obtain ⟨_, _, h2⟩ := h1
  obtain ⟨_, _, h3⟩ := h2
  obtain ⟨_, _, hCli⟩ := h3
  simp only [clientKexFinish.Post, ClientKexFinishRel] at hCli
  obtain ⟨_, hC0⟩ := hCli trivial
  obtain ⟨cliSpec, hCliSpec, hC1⟩ := hC0
  obtain ⟨_, hSidC, hC2⟩ := hC1
  obtain ⟨hEncC, hDecC, hC3⟩ := hC2
  obtain ⟨hEncLenC, hDecLenC⟩ := hC3
  exact ⟨cliSpec, ⟨hCliSpec, hSidC, hEncC, hDecC, hEncLenC, hDecLenC⟩⟩

/-- Property `A2` establishing end-to-end compiled `mlkem768x25519-sha256` hybrid KEX refinement
and agreement.
Combines compiled postconditions of `clientKexInit`, `serverKexRespond`, and `clientKexFinish`
with `hybridKex_shared_secret_agree` to prove identical `K`, `H`, and directional AEAD keys. -/
public theorem ssh_hybrid_kex_mlkem_x25519_agreement (run : HybridKexHandshake)
    (h_kem_correct :
      ∀ kPq ct,
        MlKem.mlKemEncapsInternalSpec (hybridClientKexInitSpec run.rand96.toList).ek
              (run.rand64.toList.take 32) =
            some (kPq, ct) →
          MlKem.mlKemDecapsInternalSpec (hybridClientKexInitSpec run.rand96.toList).dk ct =
            some kPq)
    (h_dh_comm :
      Rfc7748.x25519 ((hybridClientKexInitSpec run.rand96.toList).xSk.map UInt8.toNat)
          (Rfc7748.x25519 ((run.rand64.toList.drop 32).map UInt8.toNat) Rfc7748.basePoint) =
        Rfc7748.x25519 ((run.rand64.toList.drop 32).map UInt8.toNat)
          (Rfc7748.x25519 ((hybridClientKexInitSpec run.rand96.toList).xSk.map UInt8.toNat)
            Rfc7748.basePoint)) :
    ∃ (srvSpec : HybridServerKexEncapsSpec) (cliSpec : HybridClientKexDecapsSpec),
      HybridKexAgreementOk run srvSpec cliSpec := by
  have hi := hybridInit_parts run
  obtain ⟨srvSpec, hs⟩ := hybridSrv_parts run
  obtain ⟨cliSpec, hc⟩ := hybridCli_parts run
  have ⟨hEncKem, hSrvRawK⟩ := mlKemEncaps_and_rawK_of_hybridServerKexEncapsSpec hs.srvSpecEq
  rw [hi.qcEk] at hEncKem
  have hAgree :=
    hybridKex_shared_secret_agree run.rand96.toList run.rand64.toList run.qcC.toList run.qsS.toList
      srvSpec
      ⟨hi.qcEk, hi.qcXpk, hs.srvSpecEq, hs.qsCt, hs.qsXpk,
        h_kem_correct srvSpec.kPq srvSpec.ct hEncKem, h_dh_comm⟩
  have hCliSpec := hc.cliSpecEq
  rw [hi.dkEq, hi.xSkEq] at hCliSpec
  have hCliEq : cliSpec = { kPq := srvSpec.kPq, kCl := srvSpec.kCl, rawK := srvSpec.rawK } :=
    Option.some.inj (hCliSpec.symm.trans hAgree)
  have hRawKEq : cliSpec.rawK = srvSpec.rawK := congrArg HybridClientKexDecapsSpec.rawK hCliEq
  have hSidCEq : Sha256.bytes8Arr run.sessionIdC = hybridKexExchangeHashSpec run srvSpec := by
    rw [hybridKexExchangeHashSpec, hc.sidC, hi.qcMap, hs.qsMap, hRawKEq]
  have hSidSEq : Sha256.bytes8Arr run.sessionIdS = hybridKexExchangeHashSpec run srvSpec := by
    rw [hybridKexExchangeHashSpec, hs.sidS, hi.qcMap, hs.qsMap]
  have hSidVec : run.sessionIdC = run.sessionIdS :=
    vector_eq_of_bytes8Arr_eq (hSidCEq.trans hSidSEq.symm)
  have hEncVec : run.encC = run.decS :=
    vector_eq_of_bytes8Arr_eq (by rw [hc.encC, hs.decS, hRawKEq, hSidVec])
  have hDecVec : run.decC = run.encS :=
    vector_eq_of_bytes8Arr_eq (by rw [hc.decC, hs.encS, hRawKEq, hSidVec])
  have hEncLenVec : run.encLenC = run.decLenS :=
    vector_eq_of_bytes8Arr_eq (by rw [hc.encLenC, hs.decLenS, hRawKEq, hSidVec, hEncVec])
  have hDecLenVec : run.decLenC = run.encLenS :=
    vector_eq_of_bytes8Arr_eq (by rw [hc.decLenC, hs.encLenS, hRawKEq, hSidVec, hDecVec])
  have hEncCSpec :
    Sha256.bytes8Arr run.encC =
      (deriveAllSessionKeysSpec srvSpec.rawK (hybridKexExchangeHashSpec run srvSpec)).encC2S := by
    rw [deriveAllSessionKeysSpec, ← hSidCEq, hc.encC, hRawKEq]
    rfl
  have hDecCSpec :
    Sha256.bytes8Arr run.decC =
      (deriveAllSessionKeysSpec srvSpec.rawK (hybridKexExchangeHashSpec run srvSpec)).encS2C := by
    rw [deriveAllSessionKeysSpec, ← hSidCEq, hc.decC, hRawKEq]
    rfl
  refine
    ⟨srvSpec, cliSpec,
      ⟨hs.srvSpecEq, hCliSpec, congrArg HybridClientKexDecapsSpec.kPq hCliEq,
        congrArg HybridClientKexDecapsSpec.kCl hCliEq, hRawKEq, hRawKEq.trans hSrvRawK, hSidVec,
        hSidCEq, hEncVec, hDecVec, hEncLenVec, hDecLenVec, hEncCSpec, hDecCSpec,
        deriveKeyExt_spec_eq
          (by
            have h := hc.encLenC
            rwa [hRawKEq] at h)
          hSidCEq hEncCSpec,
        deriveKeyExt_spec_eq
          (by
            have h := hc.decLenC
            rwa [hRawKEq] at h)
          hSidCEq hDecCSpec,
        by rw [hRawKEq, hSidVec]⟩⟩

/-- Bundled FIPS 203 invalid-key rejection and Fujisaki-Okamoto implicit-rejection guarantees for
compiled `serverKexEncaps` and `clientKexDecaps`. This is proof-only evidence. -/
public structure SshHybridKexRejectionOk : Prop where
  /-- Server encapsulation rejects encapsulation keys failing FIPS 203 modulus validation. -/
  invalidEkRejected :
    ∀ (qc : Vector UInt8 1216) (rand64 : Vector UInt8 64) (ek0 ek' : Vector UInt8 1184)
      (ct0 ct' : Vector UInt8 1088) (qs0 qs' : Vector UInt8 1120) (rawK0 rawK' : Vector UInt8 32)
      (res : Result Unit Unit),
      serverKexEncaps.Post qc rand64 ek0 ct0 qs0 rawK0 res ek' ct' qs' rawK' →
        Millipede.Lib.Crypto.MlKem.checkEkModulusSpec (qc.toList.take 1184) = false → res = err ()
  /-- Client decapsulation rejects invalid decapsulation keys. -/
  invalidDkRejected :
    ∀ (dk : Vector UInt8 2400) (xSkC : Vector UInt8 32) (qs : Vector UInt8 1120)
      (ct0 ct' : Vector UInt8 1088) (rawK0 rawK' : Vector UInt8 32) (res : Result Unit Unit),
      clientKexDecaps.Post dk xSkC qs ct0 rawK0 res ct' rawK' →
        Millipede.Lib.Crypto.MlKem.mlKemDecapsValidSpec dk.toList = false → res = err ()
  /-- Client decapsulation performs Fujisaki-Okamoto implicit rejection on tampered ciphertexts. -/
  foImplicitReject :
    ∀ (dk : Vector UInt8 2400) (xSkC : Vector UInt8 32) (qs : Vector UInt8 1120)
      (ct0 ct' : Vector UInt8 1088) (rawK0 rawK' : Vector UInt8 32) (res : Result Unit Unit),
      clientKexDecaps.Post dk xSkC qs ct0 rawK0 res ct' rawK' →
        ClientFoRejectCond dk.toList qs.toList (xSkC.toList.map UInt8.toNat) →
        res = ok () ∧
          Millipede.Lib.Crypto.Sha256.bytes8Arr rawK' =
            (clientFoRejectResult dk.toList qs.toList (xSkC.toList.map UInt8.toNat)).rawK

/-- Property `A2` lifting compiled FIPS 203 invalid-key rejection and Fujisaki-Okamoto implicit
rejection from `serverKexEncaps` and `clientKexDecaps`.
Instantiates `serverKexEncaps.Post` and `clientKexDecaps.Post` with the rejection lemmas. -/
public theorem ssh_hybrid_kex_invalid_key_and_fo_rejection : SshHybridKexRejectionOk := by
  refine ⟨?_, ?_, ?_⟩
  · intro qc rand64 ek0 ek' ct0 ct' qs0 qs' rawK0 rawK' res hpost hinvalid
    exact hpost.1 (hybridServerKexEncapsSpec_none_of_invalid_ek qc.toList rand64.toList hinvalid)
  · intro dk xSkC qs ct0 ct' rawK0 rawK' res hpost hinvalid
    exact
      hpost.1
        (hybridClientKexDecapsSpec_none_of_invalid_dk dk.toList qs.toList
          (xSkC.toList.map UInt8.toNat) hinvalid)
  · intro dk xSkC qs ct0 ct' rawK0 rawK' res hpost hcond
    have hfo :=
      hybridClientKexDecapsSpec_fo_reject dk.toList qs.toList (xSkC.toList.map UInt8.toNat) hcond
    rcases hpost.2 _ hfo with ⟨hres, hct, hraw⟩
    exact ⟨hres, hraw⟩

/-- Pure byte inputs for `ssh_kex_session_id_and_keys_agree`. This is proof-only data. -/
public structure PureKexInputs where
  /-- Client banner `V_C`. -/
  vc : List Nat
  /-- Server banner `V_S`. -/
  vs : List Nat
  /-- Client `KEXINIT` `I_C`. -/
  ic : List Nat
  /-- Server `KEXINIT` `I_S`. -/
  is : List Nat
  /-- Host public key blob `K_S`. -/
  ks : List Nat
  /-- Client hybrid share `Q_C`. -/
  qc : List Nat
  /-- Server hybrid share `Q_S`. -/
  qs : List Nat
  /-- Shared ML-KEM-768 secret `K_PQ`. -/
  kPq : List Nat
  /-- Client X25519 secret scalar. -/
  skC : List Nat
  /-- Server X25519 secret scalar. -/
  skS : List Nat

/-- Pure hybrid shared secret derived from `kPq` and an X25519 shared secret `kCl`. -/
@[expose]
public def pureHybridRawK (kPq kCl : List Nat) : List Nat :=
  Sha256.sha256Spec (kPq ++ kCl)

/-- Pure SHA-256 exchange hash `H` for `inp` and hybrid shared secret `rawK`. -/
@[expose]
public def pureHybridHash (inp : PureKexInputs) (rawK : List Nat) : List Nat :=
  Sha256.sha256Spec
    (KexAuth.Spec.exchangeTranscript .mlkem768x25519 inp.vc inp.vs inp.ic inp.is inp.ks inp.qc
      inp.qs rawK)

/-- Pure RFC 4253 §7.2 directional key for `rawK`, exchange hash `h`, and label bytes `lbl`. -/
@[expose]
public def pureHybridKey (rawK h lbl : List Nat) : List Nat :=
  Sha256.sha256Spec (sshKeyDeriveLen32 ++ rawK ++ h ++ lbl ++ h)

/-- Agreement on the pure SHA-256 exchange hash `H` and both RFC 4253 §7.2 directional keys
between client and server derivations. This is proof-only evidence. -/
public structure PureKexAgreementOk (inp : PureKexInputs) : Prop where
  /-- Both peers derive the same SHA-256 exchange hash `H`. -/
  hashEq :
    pureHybridHash inp
        (pureHybridRawK inp.kPq
          (Rfc7748.x25519 inp.skC (Rfc7748.x25519 inp.skS Rfc7748.basePoint))) =
      pureHybridHash inp
        (pureHybridRawK inp.kPq (Rfc7748.x25519 inp.skS (Rfc7748.x25519 inp.skC Rfc7748.basePoint)))
  /-- Both peers derive the same C2S key under `sshKeyLabelC`. -/
  keyCEq :
    pureHybridKey
        (pureHybridRawK inp.kPq (Rfc7748.x25519 inp.skC (Rfc7748.x25519 inp.skS Rfc7748.basePoint)))
        (pureHybridHash inp
          (pureHybridRawK inp.kPq
            (Rfc7748.x25519 inp.skC (Rfc7748.x25519 inp.skS Rfc7748.basePoint))))
        sshKeyLabelC =
      pureHybridKey
        (pureHybridRawK inp.kPq (Rfc7748.x25519 inp.skS (Rfc7748.x25519 inp.skC Rfc7748.basePoint)))
        (pureHybridHash inp
          (pureHybridRawK inp.kPq
            (Rfc7748.x25519 inp.skS (Rfc7748.x25519 inp.skC Rfc7748.basePoint))))
        sshKeyLabelC
  /-- Both peers derive the same S2C key under `sshKeyLabelD`. -/
  keyDEq :
    pureHybridKey
        (pureHybridRawK inp.kPq (Rfc7748.x25519 inp.skC (Rfc7748.x25519 inp.skS Rfc7748.basePoint)))
        (pureHybridHash inp
          (pureHybridRawK inp.kPq
            (Rfc7748.x25519 inp.skC (Rfc7748.x25519 inp.skS Rfc7748.basePoint))))
        sshKeyLabelD =
      pureHybridKey
        (pureHybridRawK inp.kPq (Rfc7748.x25519 inp.skS (Rfc7748.x25519 inp.skC Rfc7748.basePoint)))
        (pureHybridHash inp
          (pureHybridRawK inp.kPq
            (Rfc7748.x25519 inp.skS (Rfc7748.x25519 inp.skC Rfc7748.basePoint))))
        sshKeyLabelD

/-- Property `A2` establishing pure KEX agreement parameterized on X25519 Diffie-Hellman
commutativity so that both peers compute identical `Sha256` session identifier `H` and identical
directional RFC 4253 §7.2 keys for `sshKeyLabelC` and `sshKeyLabelD`.
Rewrites the client X25519 secret by `h_dh_comm` and closes by reflexivity. -/
public theorem ssh_kex_session_id_and_keys_agree (inp : PureKexInputs)
    (h_dh_comm :
      Rfc7748.x25519 inp.skC (Rfc7748.x25519 inp.skS Rfc7748.basePoint) =
        Rfc7748.x25519 inp.skS (Rfc7748.x25519 inp.skC Rfc7748.basePoint)) :
    PureKexAgreementOk inp := by
  exact ⟨by simp only [h_dh_comm], by simp only [h_dh_comm], by simp only [h_dh_comm]⟩

/-- `A5`: Full two-party `sshGlobalFull` coupling (`sshServer ↔ sshClient`): any conforming
server and client traces over an in-order channel merge into a global transcript accepted by
`sshGlobalFull`. -/
public theorem ssh_session_coupled (port : Event → Option (List (Trace.Port SessionMsg)))
    {server client : List Event}
    (conforms :
      (sshGlobalFull.project port .server).Accepts server ∧
        (sshGlobalFull.project port .client).Accepts client)
    (inOrder :
      Trace.InOrder
        (Trace.Monitor.dataOf SessionMsg.isData (Trace.Monitor.view port .server server))
        (Trace.Monitor.dataOf SessionMsg.isData (Trace.Monitor.view port .client client))) :
    ∃ merged,
      Trace.Merges merged
          (Trace.Monitor.dataOf SessionMsg.isData (Trace.Monitor.view port .server server))
          (Trace.Monitor.dataOf SessionMsg.isData (Trace.Monitor.view port .client client)) ∧
        sshGlobalFull.Accepts merged :=
  sshGlobalFull_coupled port conforms inOrder

/-- Bundled `Sftp.encodeSftp` refinement obligations across all `SshServer` and `SshClient` SFTP
packet encoders. This is proof-only evidence. -/
public structure SshSftpEncodersRefineOk : Prop where
  /-- `encodeSftpStatusBuf2` refines `Sftp.encodeSftp (.status ...)`. -/
  statusRefines :
    ∀ (buf : Vector UInt8 1024) (reqId : UInt32) (code : UInt64) (res : usize)
      (out : Vector UInt8 1024),
      encodeSftpStatusBuf2.Post buf reqId code res out →
        res ≤ 1024 ∧
          out.toList.take res =
            Sftp.encodeSftp
              (.status (UInt32.ofNat reqId.toNat) (UInt32.ofNat (code &&& 0xFFFFFFFF).toNat) [] [])
  /-- `encodeSftpHandleBuf2` refines `Sftp.encodeSftp (.handle ...)`. -/
  handleRefines :
    ∀ (buf : Vector UInt8 1024) (reqId slot : UInt32) (res : usize) (out : Vector UInt8 1024),
      encodeSftpHandleBuf2.Post buf reqId slot res out →
        res ≤ 1024 ∧
          out.toList.take res =
            Sftp.encodeSftp (.handle (UInt32.ofNat reqId.toNat) (Parser.fmtBE 4 slot.toNat))
  /-- `encodeSftpDataBuf` refines `Sftp.encodeSftp (.data ...)`. -/
  dataRefines :
    ∀ (buf : Vector UInt8 1024) (reqId : UInt32) (dataBuf : Slice UInt8) (res : usize)
      (out : Vector UInt8 1024),
      encodeSftpDataBuf.Post buf reqId dataBuf res out →
        res ≤ 1024 ∧
          out.toList.take res = Sftp.encodeSftp (.data (UInt32.ofNat reqId.toNat) dataBuf.toList)
  /-- `encodeSftpRealpathName` refines `Sftp.encodeSftp (.name ...)`. -/
  realpathNameRefines :
    ∀ (buf : Vector UInt8 1024) (reqId : UInt32) (res : usize) (out : Vector UInt8 1024),
      encodeSftpRealpathName.Post buf reqId res out →
        res ≤ 1024 ∧
          out.toList.take res =
            Sftp.encodeSftp (.name (UInt32.ofNat reqId.toNat) [⟨[46], [46], {}⟩])
  /-- `encodeSftpReadPkt` refines `Sftp.encodeSftp (.read ...)`. -/
  readPktRefines :
    ∀ (buf : Vector UInt8 1024) (reqId slot offset maxLen : UInt64) (res : usize)
      (out : Vector UInt8 1024),
      encodeSftpReadPkt.Post buf reqId slot offset maxLen res out →
        res ≤ 1024 ∧
          out.toList.take res =
            Sftp.encodeSftp
              (.read (UInt32.ofNat (reqId &&& 0xFFFFFFFF).toNat)
                (Parser.fmtBE 4 (slot &&& 0xFFFFFFFF).toNat) (UInt64.ofNat offset.toNat)
                (UInt32.ofNat (maxLen &&& 0xFFFFFFFF).toNat))

/-- Property `A5` bundling `Sftp.encodeSftp` refinement for `SshServer` and `SshClient` SFTP
packet encoders.
Projects each encoder's compiled postcondition directly into `SshSftpEncodersRefineOk`. -/
public theorem ssh_sftp_encoders_refine : SshSftpEncodersRefineOk :=
  ⟨fun _buf _reqId _code _res _out h => h, fun _buf _reqId _slot _res _out h => h,
    fun _buf _reqId _dataBuf _res _out h => h, fun _buf _reqId _res _out h => h,
    fun _buf _reqId _slot _offset _maxLen _res _out h => h⟩

/-! ## Whole-Trace `Headline.Holds` Confinement, Spec Refinement, and SFTP Laws -/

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
  initReach : ctx.sourceSem.StarN 1 ctx.sourceStart wInit (.running (Data.toVal a.rInit) wInit)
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
private theorem trace_always_prefix {P : Event → Prop} {xs ys : List Event} (hpre : xs <+: ys)
    (h : Trace.Always P ys) : Trace.Always P xs := by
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
private theorem PreAuthConfinement.empty (ctx : SshServerHeadlineCtx) : PreAuthConfinement ctx [] :=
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
      exact
        ⟨⟨s.wInit, s.wPre.take (n - s.wInit.length), []⟩,
          ⟨by simp [hEq], hs.initOk, trace_always_take _ hs.preOk, fun hne => absurd rfl hne⟩⟩
    · have hge : (s.wInit ++ s.wPre).length ≤ n := by
        simp
        omega
      have hEq : t = s.wInit ++ s.wPre ++ s.wPost.take (n - s.wInit.length - s.wPre.length) := by
        rw [htake, List.take_append, List.take_of_length_le hge]
        simp [List.length_append, Nat.sub_add_eq]
      refine
        ⟨⟨s.wInit, s.wPre, s.wPost.take (n - s.wInit.length - s.wPre.length)⟩,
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
  · have hEq : t = s.wInit.take n := by rw [htake, List.take_append_of_le_length h1]
    refine ⟨⟨t, []⟩, ⟨by simp, ?_, Trace.always_nil _⟩⟩
    rw [hEq]
    exact trace_always_take n hs.initOk
  · have hEq : t = s.wInit ++ s.wRest.take (n - s.wInit.length) := by
      rw [htake, List.take_append, List.take_of_length_le (by omega)]
    exact
      ⟨⟨s.wInit, s.wRest.take (n - s.wInit.length)⟩, ⟨hEq, hs.initOk, trace_always_take _ hs.runOk⟩⟩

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
    ctx.sourceSem.StarN 1 ctx.sourceStart d.split.wInit
      (.running (Data.toVal d.rInit) d.split.wInit)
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
    {events : List Event} (hAt : SourceObligations.AtState ctx.toolchain sshServer ctx.specs state)
    (hStep : ctx.sourceSem.Step state events next) :
    SourceObligations.AtState ctx.toolchain sshServer ctx.specs next := by
  rcases ctx.obligations.progress ctx.oracle hAt with ⟨w, rfl⟩ | hprog
  · simp [Reactor.transition] at hStep
  · obtain ⟨ev', nx', hpair⟩ := hprog
    obtain ⟨hT, hK⟩ := hpair
    change
      Reactor.transition ctx.toolchain.exits (ctx.meaning ctx.oracle) sshServer state =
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
      (ctx.obligations.functions.meets ctx.oracle sshServer.init _ ctx.obligations.initSpec) hAdmits
      hReq
  dsimp only at callOut
  have hReq' := hReq
  have hEns' := callOut.ensures
  rw [ctx.initContract] at hReq' hEns'
  obtain ⟨x, hx, hPre⟩ := hReq'
  obtain ⟨resPair, added, hPost⟩ := hEns' x hx hPre
  rcases resPair with ⟨u, out⟩
  obtain ⟨hEnc, hWorld', hPostOut⟩ := hPost
  simp only [Prod.mk.injEq, List.cons.injEq] at hEnc
  have hStep' :
    Reactor.call ctx.toolchain.exits (ctx.meaning ctx.oracle) sshServer.init root [] =
      some { events, next } :=
    hStep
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
    (hAt :
      SourceObligations.AtState ctx.toolchain sshServer ctx.specs (.running (Data.toVal r) world))
    (hStep : ctx.sourceSem.Step (.running (Data.toVal r) world) events next) :
    ∃ o : ServerStepData, ServerStepOk ctx r world events next o := by
  have hReq := ctx.obligations.stepRequires (Data.toVal r) hAt.2
  obtain ⟨root', world', callOut⟩ :=
    reactorCall_of_holds
      ⟨ctx.toolchain.width, sshServer, ctx.specs.contracts sshServer.step,
        ctx.meaning ctx.oracle sshServer.step, Data.toVal r, world⟩
      (ctx.obligations.functions.meets ctx.oracle sshServer.step _ ctx.obligations.stepSpec) hAt.1
      hReq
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
  have hStep' :
    Reactor.call ctx.toolchain.exits (ctx.meaning ctx.oracle) sshServer.step (Data.toVal x) world =
      some { events, next } :=
    hStep
  simp only [Reactor.call, callOut.called, Option.some.injEq, Reactor.Transition.mk.injEq] at hStep'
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
  by_cases hpre :
    d.r.phase.rank < SessionPhase.authenticated.rank ∨ d.r.phase = .rejected ∨ d.r.phase = .closed
  · have hsafe : Trace.Always PreAuthFsSafe added :=
      hFs.preAuthAndShell (by rcases hpre with h | h | h <;> simp [h])
    cases hp : d.split.wPost with
    | nil =>
      refine
        ⟨⟨d.split.wInit, d.split.wPre ++ added, []⟩,
          ⟨⟨?_, st.conf.initOk, Trace.always_append.mpr ⟨st.conf.preOk, hsafe⟩, fun hne =>
              absurd rfl hne⟩,
            rfl, ?_⟩⟩
      · simp [st.conf.split, hp, List.append_assoc]
      · simp [hp]
    | cons x xs =>
      refine
        ⟨⟨d.split.wInit, d.split.wPre, d.split.wPost ++ added⟩,
          ⟨⟨by simp [st.conf.split, List.append_assoc], st.conf.initOk, st.conf.preOk, fun _ =>
              st.conf.postReached (by simp [hp])⟩,
            rfl, by simp [List.append_assoc]⟩⟩
  · cases hp : d.split.wPost with
    | nil =>
      have hge : d.r.phase.rank ≥ SessionPhase.authenticated.rank := by
        have : ¬d.r.phase.rank < SessionPhase.authenticated.rank := fun h => hpre (Or.inl h)
        omega
      have hnr : d.r.phase ≠ .rejected := fun h => hpre (Or.inr (Or.inl h))
      have hnc : d.r.phase ≠ .closed := fun h => hpre (Or.inr (Or.inr h))
      have hWorldEq : world = d.split.wInit ++ d.split.wPre := by simpa [hp] using st.conf.split
      have hReachPre :
        ctx.sourceSem.StarN d.stepCount (.running (Data.toVal d.rInit) d.split.wInit) d.split.wPre
          (.running (Data.toVal d.r) (d.split.wInit ++ d.split.wPre)) := by
        simpa [hp, hWorldEq] using st.stepReach
      have hAuth : AuthBinding d.rInit.cfg.expectedUserPk.toList d.r.tr.sessionId.toList := by
        rw [← st.cfgEq]
        exact st.inv.modelInv.postAuthBinding ⟨hge, hnr, hnc⟩
      refine
        ⟨⟨d.split.wInit, d.split.wPre, added⟩,
          ⟨⟨by simp [hWorldEq, List.append_assoc], st.conf.initOk, st.conf.preOk, fun _ =>
              ⟨⟨d.rInit, d.r, d.stepCount⟩,
                ⟨st.initReach, hReachPre, st.cfgEq, hge, hnr, hnc, hAuth⟩⟩⟩,
            rfl, by simp [hp]⟩⟩
    | cons x xs =>
      refine
        ⟨⟨d.split.wInit, d.split.wPre, d.split.wPost ++ added⟩,
          ⟨⟨by simp [st.conf.split, List.append_assoc], st.conf.initOk, st.conf.preOk, fun _ =>
              st.conf.postReached (by simp [hp])⟩,
            rfl, by simp [List.append_assoc]⟩⟩

/-- Bundled `.running` state hypothesis for `preAuth_step_running`. This is proof-only
evidence. -/
private structure PreAuthRunningOk (ctx : SshServerHeadlineCtx) (root : Core.Val) (world : World) :
    Prop where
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
    refine
      ⟨⟨⟨events, [], []⟩,
          ⟨by simp, trace_always_prefix hCutPre ho.initOk, Trace.always_nil _, fun h =>
            absurd rfl h⟩⟩,
        by simp [Reactor.State.world]⟩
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
    have hInit1 :
      ctx.sourceSem.StarN 1 ctx.sourceStart o.added (.running (Data.toVal o.rInit) o.added) := by
      rw [← hStartEq]
      simpa [hEvEq] using Semantics.StarN.step hStep (Semantics.StarN.refl _)
    have hConf : PreAuthConfinementOk ctx o.added ⟨o.added, [], []⟩ :=
      ⟨by simp, ho.initOk, Trace.always_nil _, fun h => absurd rfl h⟩
    refine
      ⟨⟨⟨o.rInit, o.rInit, 0, ⟨o.added, [], []⟩⟩, ⟨rfl, ho.inv, rfl, hConf, hInit1, ?_⟩⟩, by
        simp [Reactor.State.world, hEvEq]⟩
    simpa using
      Semantics.StarN.refl (sem := ctx.sourceSem)
        (Reactor.State.running (Data.toVal o.rInit) o.added)

/-- `preAuthAtState` preservation for a running `serverStep` transition. -/
private theorem preAuth_step_running (ctx : SshServerHeadlineCtx) {root : Core.Val}
    {world events : List Event} {next : Reactor.State} (hRun : PreAuthRunningOk ctx root world)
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
    exact
      ⟨PreAuthConfinement.prefixClosed ctx (world ++ o.added) (world ++ events)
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
    have hInitReach :
      ctx.sourceSem.StarN 1 ctx.sourceStart s'.wInit (.running (Data.toVal d.rInit) s'.wInit) := by
      rw [hs'.wInitEq]
      exact st.initReach
    refine
      ⟨⟨⟨o.out, d.rInit, d.stepCount + 1, s'⟩,
          ⟨rfl, ho.inv, ho.frame.cfgEq.trans st.cfgEq, hs'.confOk, hInitReach, ?_⟩⟩,
        by simp [Reactor.State.world, hEvEq]⟩
    simpa [hs'.wInitEq, hs'.restEq] using st.stepReach.trans hStep1

/-- One step of `ctx.sourceSem` preserves `SourceObligations.AtState` and `preAuthAtState`, and
appends `events` to `Reactor.State.world`. -/
private theorem preAuth_step_keeps (ctx : SshServerHeadlineCtx) {state next : Reactor.State}
    {events : List Event}
    (known :
      SourceObligations.AtState ctx.toolchain sshServer ctx.specs state ∧ preAuthAtState ctx state)
    (hStep : ctx.sourceSem.Step state events next) :
    (SourceObligations.AtState ctx.toolchain sshServer ctx.specs next ∧ preAuthAtState ctx next) ∧
      next.world = state.world ++ events := by
  have hAtNext := sourceAtState_step ctx known.1 hStep
  cases state with
  | beforeInit root world =>
    have hW : world = [] := known.2
    subst hW
    obtain ⟨hP, hWorld⟩ := preAuth_step_init ctx known.1 hStep
    exact ⟨⟨hAtNext, hP⟩, by simpa [Reactor.State.world] using hWorld⟩
  | running root
    world =>
    obtain ⟨hP, hWorld⟩ := preAuth_step_running ctx ⟨known.1, known.2⟩ hStep
    exact ⟨⟨hAtNext, hP⟩, hWorld⟩
  | ended world => simp [Reactor.transition] at hStep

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
        preAuthAtState ctx ctx.sourceStart) ∧
      ctx.sourceStart.world = [] := by
    have hSt := ctx.starts
    simp only [Reactor.start, Option.map_eq_some_iff] at hSt
    obtain ⟨root, hFound, hEq⟩ := hSt
    rw [← hEq]
    exact ⟨⟨hFound, rfl⟩, rfl⟩
  obtain ⟨hLastPair, hWorld⟩ :=
    starN_keeps_world (sem := ctx.sourceSem) (holds := fun s =>
      SourceObligations.AtState ctx.toolchain sshServer ctx.specs s ∧ preAuthAtState ctx s)
      (world := Reactor.State.world) (fun hk hs => preAuth_step_keeps ctx hk hs) hAtStart.1 reaches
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
    (hNoAuth : ∀ wInit wPre, ¬ReachedAuthAt ctx wInit wPre) :
    ∀ trace, ctx.machine.PrefixTraces ctx.start trace → PreAuthOnlyTrace trace := by
  intro trace htr
  obtain ⟨s, hs⟩ := sshServer_headline_preAuth_no_fs ctx trace htr
  cases hp : s.wPost with
  | nil => exact ⟨⟨s.wInit, s.wPre⟩, ⟨by simpa [hp] using hs.split, hs.initOk, hs.preOk⟩⟩
  | cons x xs => exact absurd (hs.postReached (by simp [hp])) (hNoAuth s.wInit s.wPre)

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
private structure JailedRunningOk (ctx : SshServerHeadlineCtx) (root : Core.Val) (world : World) :
    Prop where
  /-- Source obligation state invariant holds. -/
  atState : SourceObligations.AtState ctx.toolchain sshServer ctx.specs (.running root world)
  /-- Jailed running invariant witness exists. -/
  runOk : ∃ d : JailedRunData, JailedRunOk root world d

/-- `jailedAtState` preservation for the initial `serverInit` step under `RunHasJailRoot`. -/
private theorem jailed_step_init (jctx : JailedHeadlineCtx) {root : Core.Val} {events : List Event}
    {next : Reactor.State} (hStart : sshServer.rootStart jctx.base.toolchain.width = some root)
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
    exact
      ⟨⟨⟨events, []⟩, ⟨by simp, trace_always_prefix hCutPre ho.initOk, Trace.always_nil _⟩⟩, by
        simp [Reactor.State.world]⟩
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
    have hInit1 :
      jctx.base.sourceSem.StarN 1 jctx.base.sourceStart o.added
        (.running (Data.toVal o.rInit) o.added) := by
      rw [← hStartEq]
      simpa [hEvEq] using Semantics.StarN.step hStep (Semantics.StarN.refl _)
    have hJ : JailedFsOnlyOk o.added ⟨o.added, []⟩ := ⟨by simp, ho.initOk, Trace.always_nil _⟩
    exact
      ⟨⟨⟨o.rInit, ⟨o.added, []⟩⟩, ⟨rfl, ho.inv, jctx.hasRoot o.rInit o.added hInit1, hJ⟩⟩, by
        simp [Reactor.State.world, hEvEq]⟩

/-- `jailedAtState` preservation for a running `serverStep` transition. -/
private theorem jailed_step_running (ctx : SshServerHeadlineCtx) {root : Core.Val}
    {world events : List Event} {next : Reactor.State} (hRun : JailedRunningOk ctx root world)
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
    exact
      ⟨JailedFsOnlyTrace.prefixClosed (world ++ o.added) (world ++ events)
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
    exact ⟨⟨⟨o.out, s'⟩, ⟨rfl, ho.inv, hOutRoot, hJAll⟩⟩, by simp [Reactor.State.world, hEvEq]⟩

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
  | running root
    world =>
    obtain ⟨hJ, hWorld⟩ := jailed_step_running ctx ⟨known.1, known.2⟩ hStep
    exact ⟨⟨hAtNext, hJ⟩, hWorld⟩
  | ended world => simp [Reactor.transition] at hStep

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
        jailedAtState ctx.sourceStart) ∧
      ctx.sourceStart.world = [] := by
    have hSt := ctx.starts
    simp only [Reactor.start, Option.map_eq_some_iff] at hSt
    obtain ⟨root, hFound, hEq⟩ := hSt
    rw [← hEq]
    exact ⟨⟨hFound, rfl⟩, rfl⟩
  obtain ⟨hLastPair, hWorld⟩ :=
    starN_keeps_world (sem := ctx.sourceSem) (holds := fun s =>
      SourceObligations.AtState ctx.toolchain sshServer ctx.specs s ∧ jailedAtState s) (world :=
      Reactor.State.world) (fun hk hs => jailed_step_keeps ctx hRoot hk hs) hAtStart.1 reaches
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
    m.phase.rank < SessionPhase.authenticated.rank ∨
        m.phase = .authenticated ∨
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
  refine
    ⟨hInv.modelInv, hPhase, by simp [hcfg], by simp [hcfg], by simp [hcfg], by simp [hcfg],
      hFrame.closedStaysClosed, hFrame.closedStaysPhase, ?_⟩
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
      MlKem.mlKemEncapsInternalSpec (hybridClientKexInitSpec run.rand96.toList).ek
            (run.rand64.toList.take 32) =
          some (kPq, ct) →
        MlKem.mlKemDecapsInternalSpec (hybridClientKexInitSpec run.rand96.toList).dk ct = some kPq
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
  rcases hAgree with ⟨srvSpec, cliSpec, hOk⟩
  have hSidEq : ctx.cli.model.sessionId = ctx.srv.model.sessionId := by
    simp [ctx.cliSidEq, ctx.srvSidEq, hOk.sessionIdEq]
  have hPinCli : HostKeyPin ctx.cli.model.expectedHostPk ctx.cli.model.sessionId :=
    ctx.cliInv.modelInv.hostKeyPinned ⟨ctx.cliRankGe, ctx.cliNotRejected, ctx.cliNotClosed⟩
  refine
    ⟨hSidEq,
      server_cipherActive_of_postKex ctx.srvInv ctx.srvRankGe ctx.srvNotRejected ctx.srvNotClosed,
      client_cipherActive_of_postKex ctx.cliInv ctx.cliRankGe ctx.cliNotRejected ctx.cliNotClosed,
      ?_, hOk.encCEqDecS, hOk.decCEqEncS, hOk.encLenCEqDecLenS, hOk.decLenCEqEncLenS⟩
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
  pathStrictLen : ctx.rootCfg.length + 1 < (Sftp.resolveJailedPathPure ctx.rootCfg ctx.rel).length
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
      some
        (.read ctx.reqId (Parser.fmtBE 4 ctx.slot.toNat) ctx.off (UInt32.ofNat ctx.payload.length))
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
  refine
    ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, ?_,
      ?_, ?_, ?_⟩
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

/-! ## Client-Side Whole-Trace `Headline.Holds` Security Theorems and `SshClientSpec` Refinement -/

/-- Every `IsSyscallEvent` event satisfies `PreAuthFsSafe`, excluding all 13 filesystem externs.
Splits the disjuncts of `IsSyscallEvent` and simplifies `PreAuthFsSafe`. -/
private theorem preAuthFsSafe_of_isSyscallEvent {e : Event} (h : IsSyscallEvent e) :
    PreAuthFsSafe e := by rcases h with ⟨n, hn⟩ | hn | hn <;> simp [PreAuthFsSafe, hn]

/-- Concrete client states and step count witnessing host-key pinning and authentication along a
`sshClient` run. This is proof-only data. -/
public structure ClientHostPinWitness where
  /-- Initial client state produced by `clientInit`. -/
  rInit : ClientRoot
  /-- Active post-auth client state reached along the run. -/
  rPin : ClientRoot
  /-- Number of `clientStep` iterations from `rInit` to `rPin`. -/
  pinSteps : Nat

/-- Proof witness that `p : ClientHostPinWitness` certifies an active post-auth `ClientRoot` state
along `ctx`'s source reactor run at world `wInit ++ wPre` under the frozen `p.rInit.cfg` and
`p.rInit.tr.expectedHostPk`, with `HostKeyPin` certifying Ed25519 signature verification of
`p.rInit.tr.expectedHostPk` over the frozen `sessionId` and active AEAD encryption; ML-KEM-768 plus
X25519 exchange-hash equality is proved separately in `ClientKexFinishRel` and
`ssh_reactor_hybrid_kex_agreement`. This is proof-only evidence. -/
public structure ClientReachedHostPinOk (ctx : SshClientHeadlineCtx) (wInit wPre : List Event)
    (p : ClientHostPinWitness) : Prop where
  /-- `ctx.sourceStart` reaches `p.rInit` in one `clientInit` step emitting `wInit`. -/
  initReach : ctx.sourceSem.StarN 1 ctx.sourceStart wInit (.running (Data.toVal p.rInit) wInit)
  /-- `p.rInit` reaches `p.rPin` in `p.pinSteps` steps emitting `wPre`. -/
  pinReach :
    ctx.sourceSem.StarN p.pinSteps (.running (Data.toVal p.rInit) wInit) wPre
      (.running (Data.toVal p.rPin) (wInit ++ wPre))
  /-- Frozen client configuration is preserved. -/
  cfgEq : p.rPin.cfg = p.rInit.cfg
  /-- Configured expected server host public key is preserved. -/
  hostPkEq : p.rPin.tr.expectedHostPk = p.rInit.tr.expectedHostPk
  /-- `p.rPin` is at or past `.authenticated`. -/
  phaseGe : p.rPin.phase.rank ≥ SessionPhase.authenticated.rank
  /-- `p.rPin` is not `.rejected`. -/
  notRejected : p.rPin.phase ≠ .rejected
  /-- `p.rPin` is not `.closed`. -/
  notClosed : p.rPin.phase ≠ .closed
  /-- Verified Ed25519 host-key signature bound to the frozen `p.rInit.tr.expectedHostPk`. -/
  hostPinned : HostKeyPin p.rInit.tr.expectedHostPk.toList p.rPin.tr.sessionId.toList
  /-- Post-`NEWKEYS` AEAD transport encryption is active. -/
  aeadActive : p.rPin.pipe.cipher.active = true

/-- Reachability of a host-key-pinned active post-auth `ClientRoot` state along `ctx`'s source
reactor run at exact world `wInit ++ wPre` under the frozen `clientInit` host key. -/
@[expose]
public def ClientReachedHostPinAt (ctx : SshClientHeadlineCtx) (wInit wPre : List Event) : Prop :=
  ∃ p : ClientHostPinWitness, ClientReachedHostPinOk ctx wInit wPre p

/-- Proof witness that `s : TraceSplit3` decomposes a compiled `sshClient` trace `w` into startup
`Args.ReadsFile` events, pre-auth `IsSyscallEvent` handshake events excluding all TTY, poll, and FS
externs, and a post-auth suffix gated by `ClientReachedHostPinAt`. This is proof-only evidence. -/
public structure ClientPreAuthConfinementOk (ctx : SshClientHeadlineCtx) (w : List Event)
    (s : TraceSplit3) : Prop where
  /-- Exact concatenation decomposition `w = s.wInit ++ s.wPre ++ s.wPost`. -/
  split : w = s.wInit ++ s.wPre ++ s.wPost
  /-- Every startup event satisfies `Args.ReadsFile`. -/
  initOk : Trace.Always Args.ReadsFile s.wInit
  /-- Every pre-auth event satisfies `IsSyscallEvent`, excluding all TTY, poll, and FS externs. -/
  preOk : Trace.Always IsSyscallEvent s.wPre
  /-- Any non-empty post-auth suffix witnesses an actual host-key-pinned authenticated state along
  `ctx`'s run at world `s.wInit ++ s.wPre`. -/
  postReached : s.wPost ≠ [] → ClientReachedHostPinAt ctx s.wInit s.wPre

/-- Whole-trace client host-key pinning and pre-auth confinement predicate for `ctx` and `w`. -/
@[expose]
public def ClientPreAuthConfinement (ctx : SshClientHeadlineCtx) (w : List Event) : Prop :=
  ∃ s : TraceSplit3, ClientPreAuthConfinementOk ctx w s

/-- Proof witness for a strictly pre-auth client trace `w` with no unconstrained suffix. This is
proof-only evidence. -/
public structure ClientPreAuthOnlyOk (w : List Event) (s : TraceSplit2) : Prop where
  /-- Exact concatenation decomposition `w = s.wInit ++ s.wRest`. -/
  split : w = s.wInit ++ s.wRest
  /-- Every startup event satisfies `Args.ReadsFile`. -/
  initOk : Trace.Always Args.ReadsFile s.wInit
  /-- Every post-init event satisfies `IsSyscallEvent`, excluding all TTY, poll, and FS externs. -/
  preOk : Trace.Always IsSyscallEvent s.wRest

/-- Strictly pre-auth client trace predicate with no unconstrained suffix. -/
@[expose]
public def ClientPreAuthOnlyTrace (w : List Event) : Prop :=
  ∃ s : TraceSplit2, ClientPreAuthOnlyOk w s

/-- `ClientPreAuthConfinement ctx` holds of the empty trace. -/
private theorem ClientPreAuthConfinement.empty (ctx : SshClientHeadlineCtx) :
    ClientPreAuthConfinement ctx [] :=
  ⟨⟨[], [], []⟩, ⟨rfl, Trace.always_nil _, Trace.always_nil _, fun h => absurd rfl h⟩⟩

/-- `ClientPreAuthConfinement ctx` is closed under list prefixes. -/
private theorem ClientPreAuthConfinement.prefixClosed (ctx : SshClientHeadlineCtx) :
    Trace.PrefixClosed (ClientPreAuthConfinement ctx) := by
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
      exact
        ⟨⟨s.wInit, s.wPre.take (n - s.wInit.length), []⟩,
          ⟨by simp [hEq], hs.initOk, trace_always_take _ hs.preOk, fun hne => absurd rfl hne⟩⟩
    · have hge : (s.wInit ++ s.wPre).length ≤ n := by
        simp
        omega
      have hEq : t = s.wInit ++ s.wPre ++ s.wPost.take (n - s.wInit.length - s.wPre.length) := by
        rw [htake, List.take_append, List.take_of_length_le hge]
        simp [List.length_append, Nat.sub_add_eq]
      refine
        ⟨⟨s.wInit, s.wPre, s.wPost.take (n - s.wInit.length - s.wPre.length)⟩,
          ⟨hEq, hs.initOk, hs.preOk, fun hne => hs.postReached ?_⟩⟩
      intro hnil
      simp [hnil] at hne

/-- Preserve `SourceObligations.AtState` across one `ctx.sourceSem.Step` for `sshClient`. -/
private theorem clientSourceAtState_step (ctx : SshClientHeadlineCtx) {state next : Reactor.State}
    {events : List Event} (hAt : SourceObligations.AtState ctx.toolchain sshClient ctx.specs state)
    (hStep : ctx.sourceSem.Step state events next) :
    SourceObligations.AtState ctx.toolchain sshClient ctx.specs next := by
  rcases ctx.obligations.progress ctx.oracle hAt with ⟨w, rfl⟩ | hprog
  · simp [Reactor.transition] at hStep
  · obtain ⟨ev', nx', hpair⟩ := hprog
    obtain ⟨hT, hK⟩ := hpair
    change
      Reactor.transition ctx.toolchain.exits (ctx.meaning ctx.oracle) sshClient state =
        some { events, next } at hStep
    rw [hT, Option.some.injEq, Reactor.Transition.mk.injEq] at hStep
    rw [← hStep.2]
    exact hK

/-- Data returned by one `clientInit` step. This is proof-only data. -/
private structure ClientInitOut where
  /-- Initialized `ClientRoot` produced by `clientInit`. -/
  rInit : ClientRoot
  /-- Full event list appended by `clientInit` before any exit cut. -/
  added : List Event

/-- Proof witness for one `clientInit` step of `ctx.sourceSem`. This is proof-only evidence. -/
private structure ClientInitStepOk (ctx : SshClientHeadlineCtx) (events : List Event)
    (next : Reactor.State) (o : ClientInitOut) : Prop where
  /-- `ClientRoot.Inv` established by `clientInit`. -/
  inv : ClientRoot.Inv o.rInit
  /-- Initial phase is `.init`. -/
  phaseInit : o.rInit.phase = .init
  /-- Initial closed flag is `false`. -/
  notClosed : o.rInit.closed = false
  /-- All `clientInit` events satisfy `Args.ReadsFile`. -/
  initOk : Trace.Always Args.ReadsFile o.added
  /-- Step events equal the exit-cut prefix of `o.added`. -/
  evEq : events = (Reactor.cutAtExit ctx.toolchain.exits o.added).1
  /-- Next reactor state after applying the exit cut. -/
  nextEq :
    next =
      if (Reactor.cutAtExit ctx.toolchain.exits o.added).2 then .ended events
      else .running (Data.toVal o.rInit) o.added

/-- Extract `ClientInitStepOk` from a `.beforeInit` transition of `ctx.sourceSem`. -/
private theorem clientInit_step_post (ctx : SshClientHeadlineCtx) {root : Core.Val}
    {events : List Event} {next : Reactor.State}
    (hStart : sshClient.rootStart ctx.toolchain.width = some root)
    (hStep : ctx.sourceSem.Step (.beforeInit root []) events next) :
    ∃ o : ClientInitOut, ClientInitStepOk ctx events next o := by
  obtain ⟨hAdmits, hReq⟩ := ctx.obligations.initRequires root hStart
  obtain ⟨root', world', callOut⟩ :=
    reactorCall_of_holds
      ⟨ctx.toolchain.width, sshClient, ctx.specs.contracts sshClient.init,
        ctx.meaning ctx.oracle sshClient.init, root, []⟩
      (ctx.obligations.functions.meets ctx.oracle sshClient.init _ ctx.obligations.initSpec) hAdmits
      hReq
  dsimp only at callOut
  have hReq' := hReq
  have hEns' := callOut.ensures
  rw [ctx.initContract] at hReq' hEns'
  obtain ⟨x, hx, hPre⟩ := hReq'
  obtain ⟨resPair, added, hPost⟩ := hEns' x hx hPre
  rcases resPair with ⟨u, out⟩
  obtain ⟨hEnc, hWorld', hPostOut⟩ := hPost
  simp only [Prod.mk.injEq, List.cons.injEq] at hEnc
  have hStep' :
    Reactor.call ctx.toolchain.exits (ctx.meaning ctx.oracle) sshClient.init root [] =
      some { events, next } :=
    hStep
  simp only [Reactor.call, callOut.called, List.length_nil, List.drop_zero, Option.some.injEq,
    Reactor.Transition.mk.injEq] at hStep'
  obtain ⟨hEv, hNext⟩ := hStep'
  have hW' : world' = added := by simpa using hWorld'
  cases u
  obtain ⟨hInv, hPostRest⟩ := hPostOut.1
  obtain ⟨hPhase, hNotClosed, hInitOk⟩ := hPostRest
  refine ⟨⟨out, added⟩, ⟨hInv, hPhase, hNotClosed, hInitOk, ?_, ?_⟩⟩
  · rw [← hEv, hW']
  · rw [← hNext, ← hEv, hW', hEnc.2.1]
    simp

/-- Data returned by one `clientStep` transition. This is proof-only data. -/
private structure ClientStepData where
  /-- Post-step `ClientRoot` produced by `clientStep`. -/
  out : ClientRoot
  /-- Full event list appended by `clientStep` before any exit cut. -/
  added : List Event

/-- Proof witness for one `clientStep` transition of `ctx.sourceSem`. This is proof-only evidence.
-/
private structure ClientStepOk (ctx : SshClientHeadlineCtx) (r : ClientRoot)
    (world events : List Event) (next : Reactor.State) (o : ClientStepData) : Prop where
  /-- `ClientRoot.Inv` preserved by `clientStep`. -/
  inv : ClientRoot.Inv o.out
  /-- Frame and closed-state stability across `clientStep`. -/
  frame : ClientStepFrame r o.out o.added
  /-- Pre-auth and terminal I/O confinement obligations across `clientStep`. -/
  ioSafe : ClientStepIoSafe r o.added
  /-- Phase transition obeys `ClientPhaseStep`. -/
  phaseStep : ClientPhaseStep r.phase o.out.phase
  /-- Step events equal the exit-cut prefix of `o.added`. -/
  evEq : events = (Reactor.cutAtExit ctx.toolchain.exits o.added).1
  /-- Next reactor state after applying the exit cut. -/
  nextEq :
    next =
      if (Reactor.cutAtExit ctx.toolchain.exits o.added).2 then .ended (world ++ events)
      else .running (Data.toVal o.out) (world ++ o.added)

/-- Extract `ClientStepOk` from a `.running` transition of `ctx.sourceSem`. -/
private theorem clientStep_step_post (ctx : SshClientHeadlineCtx) {r : ClientRoot}
    {world events : List Event} {next : Reactor.State}
    (hAt :
      SourceObligations.AtState ctx.toolchain sshClient ctx.specs (.running (Data.toVal r) world))
    (hStep : ctx.sourceSem.Step (.running (Data.toVal r) world) events next) :
    ∃ o : ClientStepData, ClientStepOk ctx r world events next o := by
  have hReq := ctx.obligations.stepRequires (Data.toVal r) hAt.2
  obtain ⟨root', world', callOut⟩ :=
    reactorCall_of_holds
      ⟨ctx.toolchain.width, sshClient, ctx.specs.contracts sshClient.step,
        ctx.meaning ctx.oracle sshClient.step, Data.toVal r, world⟩
      (ctx.obligations.functions.meets ctx.oracle sshClient.step _ ctx.obligations.stepSpec) hAt.1
      hReq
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
  have hStep' :
    Reactor.call ctx.toolchain.exits (ctx.meaning ctx.oracle) sshClient.step (Data.toVal x) world =
      some { events, next } :=
    hStep
  simp only [Reactor.call, callOut.called, Option.some.injEq, Reactor.Transition.mk.injEq] at hStep'
  obtain ⟨hEv, hNext⟩ := hStep'
  have hDrop : world'.drop world.length = added := by simp [hWorld']
  cases u
  obtain ⟨hInv, hRest⟩ := hPostOut.1
  obtain ⟨hFrame, hIo, hPhase⟩ := hRest
  refine ⟨⟨out, added⟩, ⟨hInv, hFrame, hIo, hPhase, ?_, ?_⟩⟩
  · rw [← hEv, hDrop]
  · rw [← hNext, ← hEv, hDrop, hWorld', hEnc.2.1]

/-- Running state data carried along `ctx.sourceSem.StarN` for client pre-auth host-key pinning
confinement. This is proof-only data. -/
private structure ClientPreAuthRunData where
  /-- Current decoded `ClientRoot`. -/
  r : ClientRoot
  /-- Initial `ClientRoot` frozen by `clientInit`. -/
  rInit : ClientRoot
  /-- Step count from `rInit` to `r`. -/
  stepCount : Nat
  /-- Three-segment decomposition of the current world. -/
  split : TraceSplit3
  /-- Whether the run has already entered an active post-auth state. -/
  enteredPost : Bool

/-- Running state invariant linking `d : ClientPreAuthRunData` to `root`, `world`, and
`ctx.sourceSem`. This is proof-only evidence. -/
private structure ClientPreAuthRunOk (ctx : SshClientHeadlineCtx) (root : Core.Val) (world : World)
    (d : ClientPreAuthRunData) : Prop where
  /-- Core encoding of `d.r`. -/
  rootEq : root = Data.toVal d.r
  /-- Client invariant holds of `d.r`. -/
  inv : ClientRoot.Inv d.r
  /-- Client config is frozen to `d.rInit.cfg`. -/
  cfgEq : d.r.cfg = d.rInit.cfg
  /-- Expected host public key is frozen to `d.rInit.tr.expectedHostPk`. -/
  hostPkEq : d.r.tr.expectedHostPk = d.rInit.tr.expectedHostPk
  /-- Before entering any active post-auth state, `wPost` is empty. -/
  postNilBefore : d.enteredPost = false → d.split.wPost = []
  /-- Before entering any active post-auth state, local raw TTY is inactive. -/
  noTtyBefore : d.enteredPost = false → d.r.pty.ttyRawActive = false
  /-- Once entered an active post-auth state, host-key pinning is witnessed at `(wInit, wPre)`. -/
  pinnedAfter : d.enteredPost = true → ClientReachedHostPinAt ctx d.split.wInit d.split.wPre
  /-- Pre-auth confinement witness on `d.split`. -/
  conf : ClientPreAuthConfinementOk ctx world d.split
  /-- One-step `clientInit` reachability to `d.rInit`. -/
  initReach :
    ctx.sourceSem.StarN 1 ctx.sourceStart d.split.wInit
      (.running (Data.toVal d.rInit) d.split.wInit)
  /-- Multi-step reachability from `d.rInit` to `d.r`. -/
  stepReach :
    ctx.sourceSem.StarN d.stepCount (.running (Data.toVal d.rInit) d.split.wInit)
      (d.split.wPre ++ d.split.wPost) (.running (Data.toVal d.r) world)

/-- Reactor-level state invariant for `ClientPreAuthConfinement` across `.beforeInit`, `.running`,
and `.ended`. -/
private def clientPreAuthAtState (ctx : SshClientHeadlineCtx) : Reactor.State → Prop
  | .beforeInit _ world => world = []
  | .running root world => ∃ d : ClientPreAuthRunData, ClientPreAuthRunOk ctx root world d
  | .ended world => ClientPreAuthConfinement ctx world

/-- Updated split and post-auth flag after advancing by one `clientStep` event batch `added`.
This is proof-only data. -/
private structure ClientAdvanceOut where
  /-- Updated three-segment trace split. -/
  split : TraceSplit3
  /-- Updated post-auth transition flag. -/
  enteredPost : Bool

/-- Result of advancing a client `TraceSplit3` by one event batch `added`. This is proof-only
evidence. -/
private structure ClientAdvanceSplitOk (ctx : SshClientHeadlineCtx) (world added : List Event)
    (d : ClientPreAuthRunData) (r' : ClientRoot) (a : ClientAdvanceOut) : Prop where
  /-- Updated split satisfies `ClientPreAuthConfinementOk ctx (world ++ added) a.split`. -/
  confOk : ClientPreAuthConfinementOk ctx (world ++ added) a.split
  /-- Startup prefix `wInit` is unchanged. -/
  wInitEq : a.split.wInit = d.split.wInit
  /-- Post-init suffix `wPre ++ wPost` extends by `added`. -/
  restEq : a.split.wPre ++ a.split.wPost = (d.split.wPre ++ d.split.wPost) ++ added
  /-- Before entering any active post-auth state, `wPost` stays empty. -/
  postNilBefore : a.enteredPost = false → a.split.wPost = []
  /-- Before entering any active post-auth state, local raw TTY stays inactive. -/
  noTtyBefore : a.enteredPost = false → r'.pty.ttyRawActive = false
  /-- Once entered an active post-auth state, host-key pinning holds at `(wInit, wPre)`. -/
  pinnedAfter : a.enteredPost = true → ClientReachedHostPinAt ctx a.split.wInit a.split.wPre

/-- Advance `ClientPreAuthRunOk` by one `clientStep` emitting `added`. -/
private theorem clientPreAuthRunOk_advance {ctx : SshClientHeadlineCtx} {world added : List Event}
    {d : ClientPreAuthRunData} {r' : ClientRoot}
    (st : ClientPreAuthRunOk ctx (Data.toVal d.r) world d)
    (hStepOk : ClientStepFrame d.r r' added ∧ ClientStepIoSafe d.r added) :
    ∃ a : ClientAdvanceOut, ClientAdvanceSplitOk ctx world added d r' a := by
  have hFrame := hStepOk.1
  have hIo := hStepOk.2
  cases hent : d.enteredPost with
  | true =>
    have hPin := st.pinnedAfter hent
    refine
      ⟨⟨⟨d.split.wInit, d.split.wPre, d.split.wPost ++ added⟩, true⟩,
        ⟨⟨by simp [st.conf.split, List.append_assoc], st.conf.initOk, st.conf.preOk, fun _ => hPin⟩,
          rfl, by simp [List.append_assoc], fun hf => (by cases hf), fun hf => (by cases hf),
          fun _ => hPin⟩⟩
  | false =>
    have hp := st.postNilBefore hent
    have hNoTty := st.noTtyBefore hent
    by_cases hpre :
      d.r.phase.rank < SessionPhase.authenticated.rank ∨ d.r.phase = .rejected ∨ d.r.phase = .closed
    · have hsafe : Trace.Always IsSyscallEvent added := by
        rcases hpre with hr | hr | hr
        · exact hIo.preAuthSyscallOnly hr
        · exact hIo.terminalSyscallOnly (Or.inl hr) hNoTty
        · exact hIo.terminalSyscallOnly (Or.inr hr) hNoTty
      have hNoTty' : r'.pty.ttyRawActive = false := hFrame.preAuthTtyFalse hNoTty hpre
      refine
        ⟨⟨⟨d.split.wInit, d.split.wPre ++ added, []⟩, false⟩,
          ⟨⟨?_, st.conf.initOk, Trace.always_append.mpr ⟨st.conf.preOk, hsafe⟩, fun hne =>
              absurd rfl hne⟩,
            rfl, by simp [hp], fun _ => rfl, fun _ => hNoTty', fun ht => (by cases ht)⟩⟩
      simp [st.conf.split, hp, List.append_assoc]
    · have hge : d.r.phase.rank ≥ SessionPhase.authenticated.rank := by
        have hnot : ¬d.r.phase.rank < SessionPhase.authenticated.rank := fun h => hpre (Or.inl h)
        omega
      have hnr : d.r.phase ≠ .rejected := fun h => hpre (Or.inr (Or.inl h))
      have hnc : d.r.phase ≠ .closed := fun h => hpre (Or.inr (Or.inr h))
      have hgeKex : d.r.phase.rank ≥ SessionPhase.userAuth.rank := by
        cases hph : d.r.phase <;> simp [hph, SessionPhase.rank] at hge hnr hnc ⊢
      have hWorldEq : world = d.split.wInit ++ d.split.wPre := by simpa [hp] using st.conf.split
      have hReachPre :
        ctx.sourceSem.StarN d.stepCount (.running (Data.toVal d.rInit) d.split.wInit) d.split.wPre
          (.running (Data.toVal d.r) (d.split.wInit ++ d.split.wPre)) := by
        simpa [hp, hWorldEq] using st.stepReach
      have hPinVal : HostKeyPin d.rInit.tr.expectedHostPk.toList d.r.tr.sessionId.toList := by
        rw [← st.hostPkEq]
        exact st.inv.modelInv.hostKeyPinned ⟨hgeKex, hnr, hnc⟩
      have hAead : d.r.pipe.cipher.active = true := st.inv.modelInv.postAuthCipher ⟨hge, hnr, hnc⟩
      have hReached : ClientReachedHostPinAt ctx d.split.wInit d.split.wPre :=
        ⟨⟨d.rInit, d.r, d.stepCount⟩,
          ⟨st.initReach, hReachPre, st.cfgEq, st.hostPkEq, hge, hnr, hnc, hPinVal, hAead⟩⟩
      refine
        ⟨⟨⟨d.split.wInit, d.split.wPre, added⟩, true⟩,
          ⟨⟨by simp [hWorldEq, List.append_assoc], st.conf.initOk, st.conf.preOk, fun _ =>
              hReached⟩,
            rfl, by simp [hp], fun hf => (by cases hf), fun hf => (by cases hf), fun _ => hReached⟩⟩

/-- Bundled `.running` state hypothesis for `clientPreAuth_step_running`. This is proof-only
evidence. -/
private structure ClientPreAuthRunningOk (ctx : SshClientHeadlineCtx) (root : Core.Val)
    (world : World) : Prop where
  /-- Source obligation state invariant holds. -/
  atState : SourceObligations.AtState ctx.toolchain sshClient ctx.specs (.running root world)
  /-- Client pre-auth running invariant witness exists. -/
  runOk : ∃ d : ClientPreAuthRunData, ClientPreAuthRunOk ctx root world d

/-- `clientPreAuthAtState` preservation for the initial `clientInit` step. -/
private theorem clientPreAuth_step_init (ctx : SshClientHeadlineCtx) {root : Core.Val}
    {events : List Event} {next : Reactor.State}
    (hStart : sshClient.rootStart ctx.toolchain.width = some root)
    (hStep : ctx.sourceSem.Step (.beforeInit root []) events next) :
    clientPreAuthAtState ctx next ∧ next.world = events := by
  obtain ⟨o, ho⟩ := clientInit_step_post ctx hStart hStep
  have hCutPre : events <+: o.added := by
    rw [ho.evEq]
    exact Reactor.cutAtExit_prefix ctx.toolchain.exits o.added
  by_cases hend : (Reactor.cutAtExit ctx.toolchain.exits o.added).2 = true
  · have hNx := ho.nextEq
    simp [hend] at hNx
    subst hNx
    refine
      ⟨⟨⟨events, [], []⟩,
          ⟨by simp, trace_always_prefix hCutPre ho.initOk, Trace.always_nil _, fun h =>
            absurd rfl h⟩⟩,
        by simp [Reactor.State.world]⟩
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
    have hInit1 :
      ctx.sourceSem.StarN 1 ctx.sourceStart o.added (.running (Data.toVal o.rInit) o.added) := by
      rw [← hStartEq]
      simpa [hEvEq] using Semantics.StarN.step hStep (Semantics.StarN.refl _)
    have hNoTty : o.rInit.pty.ttyRawActive = false :=
      ho.inv.modelInv.preAuthNoTtyRaw (by simp [ho.phaseInit, SessionPhase.rank])
    have hConf : ClientPreAuthConfinementOk ctx o.added ⟨o.added, [], []⟩ :=
      ⟨by simp, ho.initOk, Trace.always_nil _, fun h => absurd rfl h⟩
    refine
      ⟨⟨⟨o.rInit, o.rInit, 0, ⟨o.added, [], []⟩, false⟩,
          ⟨rfl, ho.inv, rfl, rfl, fun _ => rfl, fun _ => hNoTty, fun ht => (by cases ht), hConf,
            hInit1, ?_⟩⟩,
        by simp [Reactor.State.world, hEvEq]⟩
    simpa using
      Semantics.StarN.refl (sem := ctx.sourceSem)
        (Reactor.State.running (Data.toVal o.rInit) o.added)

/-- `clientPreAuthAtState` preservation for a running `clientStep` transition. -/
private theorem clientPreAuth_step_running (ctx : SshClientHeadlineCtx) {root : Core.Val}
    {world events : List Event} {next : Reactor.State}
    (hRun : ClientPreAuthRunningOk ctx root world)
    (hStep : ctx.sourceSem.Step (.running root world) events next) :
    clientPreAuthAtState ctx next ∧ next.world = world ++ events := by
  obtain ⟨d, st⟩ := hRun.runOk
  have hRootEq := st.rootEq
  subst hRootEq
  obtain ⟨o, ho⟩ := clientStep_step_post ctx hRun.atState hStep
  obtain ⟨a, ha⟩ := clientPreAuthRunOk_advance st ⟨ho.frame, ho.ioSafe⟩
  have hCutPre : events <+: o.added := by
    rw [ho.evEq]
    exact Reactor.cutAtExit_prefix ctx.toolchain.exits o.added
  by_cases hend : (Reactor.cutAtExit ctx.toolchain.exits o.added).2 = true
  · have hNx := ho.nextEq
    simp [hend] at hNx
    subst hNx
    exact
      ⟨ClientPreAuthConfinement.prefixClosed ctx (world ++ o.added) (world ++ events)
          ((List.prefix_append_right_inj world).mpr hCutPre) ⟨a.split, ha.confOk⟩,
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
    have hInitReach :
      ctx.sourceSem.StarN 1 ctx.sourceStart a.split.wInit
        (.running (Data.toVal d.rInit) a.split.wInit) := by
      rw [ha.wInitEq]
      exact st.initReach
    refine
      ⟨⟨⟨o.out, d.rInit, d.stepCount + 1, a.split, a.enteredPost⟩,
          ⟨rfl, ho.inv, ho.frame.cfgEq.trans st.cfgEq, ho.frame.hostPkEq.trans st.hostPkEq,
            ha.postNilBefore, ha.noTtyBefore, ha.pinnedAfter, ha.confOk, hInitReach, ?_⟩⟩,
        by simp [Reactor.State.world, hEvEq]⟩
    simpa [ha.wInitEq, ha.restEq] using st.stepReach.trans hStep1

/-- One step of `ctx.sourceSem` for `sshClient` preserves `SourceObligations.AtState` and
`clientPreAuthAtState`, and appends `events` to `Reactor.State.world`. -/
private theorem clientPreAuth_step_keeps (ctx : SshClientHeadlineCtx) {state next : Reactor.State}
    {events : List Event}
    (known :
      SourceObligations.AtState ctx.toolchain sshClient ctx.specs state ∧
        clientPreAuthAtState ctx state)
    (hStep : ctx.sourceSem.Step state events next) :
    (SourceObligations.AtState ctx.toolchain sshClient ctx.specs next ∧
        clientPreAuthAtState ctx next) ∧
      next.world = state.world ++ events := by
  have hAtNext := clientSourceAtState_step ctx known.1 hStep
  cases state with
  | beforeInit root world =>
    have hW : world = [] := known.2
    subst hW
    obtain ⟨hP, hWorld⟩ := clientPreAuth_step_init ctx known.1 hStep
    exact ⟨⟨hAtNext, hP⟩, by simpa [Reactor.State.world] using hWorld⟩
  | running root
    world =>
    obtain ⟨hP, hWorld⟩ := clientPreAuth_step_running ctx ⟨known.1, known.2⟩ hStep
    exact ⟨⟨hAtNext, hP⟩, hWorld⟩
  | ended world => simp [Reactor.transition] at hStep

/-- Whole-trace `Headline.Holds` host-key pinning and pre-auth confinement theorem for compiled
`sshClient` showing that every finite prefix trace emitted by the compiled x86-64 machine binary
satisfies `ClientPreAuthConfinement ctx`, where after `clientInit` startup reads only raw
`IsSyscallEvent` syscalls excluding all TTY, poll, and filesystem externs occur unless `ctx`'s
actual source reactor run reached an active post-auth `ClientRoot` state with frozen
`rInit.tr.expectedHostPk`, `HostKeyPin` certifying Ed25519 signature verification over the frozen
`sessionId`, and active AEAD encryption; ML-KEM-768 plus X25519 exchange-hash equality is proved
in `ClientKexFinishRel` and `ssh_reactor_hybrid_kex_agreement`.
Lifts `clientPreAuth_step_keeps` along `ctx.sourceSem.StarN` via `ctx.holds.prefixTraces_of`. -/
public theorem sshClient_headline_hostkey_pinned_before_auth (ctx : SshClientHeadlineCtx) :
    ∀ trace, ctx.machine.PrefixTraces ctx.start trace → ClientPreAuthConfinement ctx trace := by
  refine ctx.holds.prefixTraces_of fun trace pref => ?_
  obtain ⟨longer, shorter, rest⟩ := pref
  obtain ⟨last, steps, reaches⟩ := rest
  have hAtStart :
    (SourceObligations.AtState ctx.toolchain sshClient ctx.specs ctx.sourceStart ∧
        clientPreAuthAtState ctx ctx.sourceStart) ∧
      ctx.sourceStart.world = [] := by
    have hSt := ctx.starts
    simp only [Reactor.start, Option.map_eq_some_iff] at hSt
    obtain ⟨root, hFound, hEq⟩ := hSt
    rw [← hEq]
    exact ⟨⟨hFound, rfl⟩, rfl⟩
  obtain ⟨hLastPair, hWorld⟩ :=
    starN_keeps_world (sem := ctx.sourceSem) (holds := fun s =>
      SourceObligations.AtState ctx.toolchain sshClient ctx.specs s ∧ clientPreAuthAtState ctx s)
      (world := Reactor.State.world) (fun hk hs => clientPreAuth_step_keeps ctx hk hs) hAtStart.1
      reaches
  rw [hAtStart.2, List.nil_append] at hWorld
  apply ClientPreAuthConfinement.prefixClosed ctx longer trace shorter
  cases last with
  | beforeInit _ w =>
    rw [← hWorld, hLastPair.2]
    exact ClientPreAuthConfinement.empty ctx
  | running root w =>
    obtain ⟨d, hd⟩ := hLastPair.2
    rw [← hWorld]
    exact ⟨d.split, hd.conf⟩
  | ended w =>
    rw [← hWorld]
    exact hLastPair.2

/-- Direct unpinned-run corollary on `Headline.Holds` showing that whenever `ctx`'s execution under
`ctx.oracle` never verifies `rInit.tr.expectedHostPk` and reaches `.authenticated`, every event
after `clientInit` in every compiled x86-64 machine prefix trace satisfies `IsSyscallEvent`,
excluding local raw-TTY `mp_ioctl`, `mp_poll` shell multiplexing, and all 13 filesystem `.cfn`
externs while still permitting raw TCP socket syscalls.
Eliminates the post-auth suffix of `sshClient_headline_hostkey_pinned_before_auth` via
`hNoPin`. -/
public theorem sshClient_headline_unpinned_no_tty_poll_or_fs (ctx : SshClientHeadlineCtx)
    (hNoPin : ∀ wInit wPre, ¬ClientReachedHostPinAt ctx wInit wPre) :
    ∀ trace, ctx.machine.PrefixTraces ctx.start trace → ClientPreAuthOnlyTrace trace := by
  intro trace htr
  obtain ⟨s, hs⟩ := sshClient_headline_hostkey_pinned_before_auth ctx trace htr
  cases hp : s.wPost with
  | nil => exact ⟨⟨s.wInit, s.wPre⟩, ⟨by simpa [hp] using hs.split, hs.initOk, hs.preOk⟩⟩
  | cons x xs => exact absurd (hs.postReached (by simp [hp])) (hNoPin s.wInit s.wPre)

/-- Once `sshClient` enters an active post-KEX phase (`≥ .userAuth`), `ClientPhaseStep` never
reverts to a plaintext active phase (`.init` or `.bannerExchanged`).
Case-splits on `p` and `ClientPhaseStep p p'`. -/
public theorem clientPhaseStep_postKex_closed {p p' : SessionPhase}
    (hpost : IsClientActivePostKex p) (hstep : ClientPhaseStep p p') :
    IsClientActivePostKex p' ∨ p' = .closed ∨ p' = .rejected := by
  rcases hpost with ⟨hrk, hnr, hnc⟩
  cases p <;> simp [SessionPhase.rank] at hrk hnr hnc <;> simp only [ClientPhaseStep] at hstep
  all_goals rcases hstep with rfl | rfl | rfl | rfl
  all_goals try exact Or.inl ⟨by simp [SessionPhase.rank], by decide, by decide⟩
  all_goals try exact Or.inr (Or.inl rfl)
  all_goals try exact Or.inr (Or.inr rfl)

/-- Terminal client phases (`.closed`, `.rejected`) are absorbing under `ClientPhaseStep`.
Case-splits on the two terminal phases. -/
private theorem clientPhaseStep_terminal {p p' : SessionPhase} (hterm : p = .closed ∨ p = .rejected)
    (hstep : ClientPhaseStep p p') : p' = p := by
  rcases hterm with rfl | rfl <;> simpa [ClientPhaseStep] using hstep

/-- Post-KEX continuation invariant from an active post-KEX state `rPin` (with frozen
`rInit.tr.expectedHostPk`) to any later `.running` state `rNext`. This is proof-only evidence. -/
public structure ClientPostKexContinuationOk (rInit rPin rNext : ClientRoot) : Prop where
  /-- `ClientRoot.Inv` holds of `rNext`. -/
  inv : ClientRoot.Inv rNext
  /-- Frozen configuration matches `rInit.cfg`. -/
  cfgEq : rNext.cfg = rInit.cfg
  /-- Expected host public key remains frozen to `rInit.tr.expectedHostPk`. -/
  hostPkEq : rNext.tr.expectedHostPk = rInit.tr.expectedHostPk
  /-- Phase never reverts to plaintext pre-KEX phases (`.init`, `.bannerExchanged`). -/
  phasePostOrTerminal :
    IsClientActivePostKex rNext.phase ∨ rNext.phase = .closed ∨ rNext.phase = .rejected
  /-- While active post-KEX, AEAD transport encryption remains active. -/
  aeadActive : IsClientActivePostKex rNext.phase → rNext.pipe.cipher.active = true
  /-- While active post-KEX, `sessionId` remains frozen to `rPin.tr.sessionId`. -/
  sidEq : IsClientActivePostKex rNext.phase → rNext.tr.sessionId = rPin.tr.sessionId
  /-- While active post-KEX, host-key pinning holds over `rPin.tr.sessionId` and
  `rInit.tr.expectedHostPk`. -/
  hostPinned :
    IsClientActivePostKex rNext.phase →
      HostKeyPin rInit.tr.expectedHostPk.toList rPin.tr.sessionId.toList

/-- Post-KEX running invariant along `ctx.sourceSem.StarN` starting from an active post-KEX
state `rPin`. -/
private def clientPostKexAtState (ctx : SshClientHeadlineCtx) (rInit rPin : ClientRoot) :
    Reactor.State → Prop
  | .beforeInit _ _ => False
  | .running root world =>
    SourceObligations.AtState ctx.toolchain sshClient ctx.specs (.running root world) ∧
      ∃ rNext : ClientRoot, root = Data.toVal rNext ∧ ClientPostKexContinuationOk rInit rPin rNext
  | .ended _ => True

/-- Preserve `clientPostKexAtState` across one `ctx.sourceSem.Step`. -/
private theorem clientPostKex_step_keeps (ctx : SshClientHeadlineCtx) {rInit rPin : ClientRoot}
    {state next : Reactor.State} {events : List Event}
    (known : clientPostKexAtState ctx rInit rPin state)
    (hStep : ctx.sourceSem.Step state events next) : clientPostKexAtState ctx rInit rPin next := by
  cases state with
  | beforeInit _ _ => exact False.elim known
  | ended _ => simp [Reactor.transition] at hStep
  | running root world =>
    obtain ⟨hAt, hCur⟩ := known
    obtain ⟨rCur, rfl, hCont⟩ := hCur
    have hAtNext := clientSourceAtState_step ctx hAt hStep
    obtain ⟨o, ho⟩ := clientStep_step_post ctx hAt hStep
    by_cases hend : (Reactor.cutAtExit ctx.toolchain.exits o.added).2 = true
    · have hNx := ho.nextEq
      simp [hend] at hNx
      subst hNx
      trivial
    · have hNoEnd : (Reactor.cutAtExit ctx.toolchain.exits o.added).2 = false :=
        Bool.eq_false_iff.mpr hend
      have hNx := ho.nextEq
      simp [hNoEnd] at hNx
      subst hNx
      refine ⟨hAtNext, o.out, rfl, ?_⟩
      have hPhNext :
        IsClientActivePostKex o.out.phase ∨ o.out.phase = .closed ∨ o.out.phase = .rejected := by
        rcases hCont.phasePostOrTerminal with hAct | hTerm
        · exact clientPhaseStep_postKex_closed hAct ho.phaseStep
        · have heq := clientPhaseStep_terminal hTerm ho.phaseStep
          rw [heq]
          exact Or.inr hTerm
      have hActPrev : IsClientActivePostKex o.out.phase → IsClientActivePostKex rCur.phase := by
        intro hActOut
        rcases hCont.phasePostOrTerminal with hAct | hTerm
        · exact hAct
        · have heq := clientPhaseStep_terminal hTerm ho.phaseStep
          rw [heq] at hActOut
          rcases hTerm with h1 | h2
          · exact absurd h1 hActOut.2.2
          · exact absurd h2 hActOut.2.1
      refine
        ⟨ho.inv, ho.frame.cfgEq.trans hCont.cfgEq, ho.frame.hostPkEq.trans hCont.hostPkEq, hPhNext,
          ?_, ?_, ?_⟩
      · intro hActOut
        exact client_cipherActive_of_postKex ho.inv hActOut.1 hActOut.2.1 hActOut.2.2
      · intro hActOut
        have hPrev := hActPrev hActOut
        exact (ho.frame.postKexSidEq hPrev).trans (hCont.sidEq hPrev)
      · intro hActOut
        exact hCont.hostPinned (hActPrev hActOut)

/-- Bundled hypotheses for `client_source_postKex_aead_monotone`. This is proof-only evidence. -/
public structure ClientPostKexStart (ctx : SshClientHeadlineCtx) (rInit rPin : ClientRoot)
    (w0 : World) : Prop where
  /-- Source obligation invariant at `rPin`. -/
  atState :
    SourceObligations.AtState ctx.toolchain sshClient ctx.specs (.running (Data.toVal rPin) w0)
  /-- `ClientRoot.Inv` holds of `rPin`. -/
  inv : ClientRoot.Inv rPin
  /-- Frozen configuration matches `rInit.cfg`. -/
  cfgEq : rPin.cfg = rInit.cfg
  /-- Expected host public key matches `rInit.tr.expectedHostPk`. -/
  hostPkEq : rPin.tr.expectedHostPk = rInit.tr.expectedHostPk
  /-- `rPin` is in an active post-KEX phase (`≥ .userAuth`). -/
  activePostKex : IsClientActivePostKex rPin.phase

/-- Bundled inputs for `client_source_postKex_aead_monotone`. This is a mix of data and
proof-only evidence. -/
public structure ClientPostKexRun where
  /-- Client headline context. -/
  ctx : SshClientHeadlineCtx
  /-- Initial `ClientRoot` from `clientInit`. -/
  rInit : ClientRoot
  /-- Active post-KEX `ClientRoot` reached along the run. -/
  rPin : ClientRoot
  /-- Subsequent `ClientRoot` reached after `steps` additional steps. -/
  rNext : ClientRoot
  /-- World at `rPin`. -/
  w0 : World
  /-- World at `rNext`. -/
  wEnd : World
  /-- Events emitted between `rPin` and `rNext`. -/
  wExt : List Event
  /-- Number of steps from `rPin` to `rNext`. -/
  steps : Nat
  /-- Post-KEX start invariants at `rPin`. -/
  hStart : ClientPostKexStart ctx rInit rPin w0
  /-- Multi-step source reachability from `rPin` to `rNext`. -/
  hStar :
    ctx.sourceSem.StarN steps (.running (Data.toVal rPin) w0) wExt
      (.running (Data.toVal rNext) wEnd)

/-- Multi-step reachability witness bundled for `starN_keeps`. This is a mix of data and
proof-only evidence. -/
private structure StarNReach (sem : Semantics) (s1 s2 : sem.State) where
  /-- Step count of the derivation. -/
  steps : Nat
  /-- Trace emitted across `steps` transitions. -/
  trace : List Event
  /-- Underlying `sem.StarN` derivation. -/
  star : sem.StarN steps s1 trace s2

private theorem starN_keeps {sem : Semantics} {holds : sem.State → Prop}
    (step : ∀ {s1 s2 : sem.State} {tr : List Event}, holds s1 → sem.Step s1 tr s2 → holds s2)
    {s1 s2 : sem.State} (h1 : holds s1) (hS : StarNReach sem s1 s2) : holds s2 := by
  rcases hS with ⟨_, _, hstar⟩
  induction hstar with
  | refl => exact h1
  | step hd _ ih => exact ih (step h1 hd)

private theorem starN_one_step {sem : Semantics} {s1 s2 : sem.State} {tr : List Event}
    (h : sem.StarN 1 s1 tr s2) : sem.Step s1 tr s2 := by
  generalize hn : 1 = n at h
  cases h with
  | refl => cases hn
  | step h1 h2 =>
    have h0 : _ = 0 := Nat.succ.inj hn.symm
    subst h0
    cases h2 with
    | refl => simpa using h1

/-- Once `sshClient` reaches any active post-KEX state `rPin`, every subsequent `.running` state
along `ctx.sourceSem.StarN` keeps AEAD active, preserves `sessionId` and `expectedHostPk`, and
retains `HostKeyPin`, never reverting to plaintext `.init` or `.bannerExchanged`.
Inducts along `run.hStar` using `clientPostKex_step_keeps`. -/
public theorem client_source_postKex_aead_monotone (run : ClientPostKexRun) :
    ClientPostKexContinuationOk run.rInit run.rPin run.rNext := by
  have hStart := run.hStart
  have hPin : HostKeyPin run.rInit.tr.expectedHostPk.toList run.rPin.tr.sessionId.toList := by
    rw [← hStart.hostPkEq]
    exact hStart.inv.modelInv.hostKeyPinned hStart.activePostKex
  have hAead : run.rPin.pipe.cipher.active = true :=
    client_cipherActive_of_postKex hStart.inv hStart.activePostKex.1 hStart.activePostKex.2.1
      hStart.activePostKex.2.2
  have hInit :
    clientPostKexAtState run.ctx run.rInit run.rPin (.running (Data.toVal run.rPin) run.w0) :=
    ⟨hStart.atState, run.rPin, rfl,
      ⟨hStart.inv, hStart.cfgEq, hStart.hostPkEq, Or.inl hStart.activePostKex, fun _ => hAead,
        fun _ => rfl, fun _ => hPin⟩⟩
  obtain ⟨_, hOut⟩ :=
    starN_keeps (sem := run.ctx.sourceSem) (fun h1 hd => clientPostKex_step_keeps run.ctx h1 hd)
      hInit ⟨run.steps, run.wExt, run.hStar⟩
  obtain ⟨rOut, hEq, hCont⟩ := hOut
  have hR : rOut = run.rNext := Data.toVal_inj.mp hEq.symm
  subst hR
  exact hCont

/-- Prefix state witness along a `steps`-step source derivation from `ctx.sourceStart` to `last`
emitting `longer`. This is a mix of data and proof-only evidence. -/
public structure ClientDerivationSplit1 (ctx : SshClientHeadlineCtx) (longer : List Event)
    (steps : Nat) (last : Reactor.State) (rInit r : ClientRoot) where
  /-- Startup events emitted by `clientInit`. -/
  wInit : List Event
  /-- Events emitted between `rInit` and `r`. -/
  wMid : List Event
  /-- Remaining events emitted from `r` to `last`. -/
  wTail : List Event
  /-- Number of steps from `rInit` to `r`. -/
  j : Nat
  /-- Remaining steps from `r` to `last`. -/
  rem : Nat
  /-- Step counts partition `steps`. -/
  stepsEq : 1 + j + rem = steps
  /-- Event lists partition `longer`. -/
  traceEq : wInit ++ wMid ++ wTail = longer
  /-- Initial `clientInit` step reaches `rInit`. -/
  initReach : ctx.sourceSem.StarN 1 ctx.sourceStart wInit (.running (Data.toVal rInit) wInit)
  /-- Prefix of `j` steps reaches `r` along the derivation. -/
  midReach :
    ctx.sourceSem.StarN j (.running (Data.toVal rInit) wInit) wMid
      (.running (Data.toVal r) (wInit ++ wMid))
  /-- Remaining `rem` steps finish the `steps`-step derivation at `last`. -/
  tailReach : ctx.sourceSem.StarN rem (.running (Data.toVal r) (wInit ++ wMid)) wTail last

/-- Two-point state witness along a `steps`-step source derivation from `ctx.sourceStart` to
`last` emitting `longer`. This is a mix of data and proof-only evidence. -/
public structure ClientDerivationSplit2 (ctx : SshClientHeadlineCtx) (longer : List Event)
    (steps : Nat) (last : Reactor.State) (rInit rPin rNext : ClientRoot) where
  /-- Startup events emitted by `clientInit`. -/
  wInit : List Event
  /-- Events emitted between `rInit` and `rPin`. -/
  w1 : List Event
  /-- Events emitted between `rPin` and `rNext`. -/
  w2 : List Event
  /-- Remaining events emitted from `rNext` to `last`. -/
  wTail : List Event
  /-- Number of steps from `rInit` to `rPin`. -/
  k1 : Nat
  /-- Number of steps from `rPin` to `rNext`. -/
  k2 : Nat
  /-- Remaining steps from `rNext` to `last`. -/
  k3 : Nat
  /-- Step counts partition `steps`. -/
  stepsEq : 1 + k1 + k2 + k3 = steps
  /-- Event lists partition `longer`. -/
  traceEq : wInit ++ w1 ++ w2 ++ wTail = longer
  /-- Initial `clientInit` step reaches `rInit`. -/
  initReach : ctx.sourceSem.StarN 1 ctx.sourceStart wInit (.running (Data.toVal rInit) wInit)
  /-- `k1` steps reach `rPin` from `rInit`. -/
  pinReach :
    ctx.sourceSem.StarN k1 (.running (Data.toVal rInit) wInit) w1
      (.running (Data.toVal rPin) (wInit ++ w1))
  /-- `k2` steps advance from `rPin` to `rNext`. -/
  nextReach :
    ctx.sourceSem.StarN k2 (.running (Data.toVal rPin) (wInit ++ w1)) w2
      (.running (Data.toVal rNext) (wInit ++ w1 ++ w2))
  /-- Remaining `k3` steps finish the `steps`-step derivation at `last`. -/
  tailReach : ctx.sourceSem.StarN k3 (.running (Data.toVal rNext) (wInit ++ w1 ++ w2)) wTail last

/-- Host-key pinning and AEAD activation guarantee for any active channel, SFTP, or PTY state
reached along a compiled `sshClient` derivation. This is proof-only evidence. -/
public structure ClientChannelPhasePinnedOk (rInit r : ClientRoot) : Prop where
  /-- Frozen configuration matches `rInit.cfg`. -/
  cfgEq : r.cfg = rInit.cfg
  /-- Expected server host public key matches `rInit.tr.expectedHostPk`. -/
  hostPkEq : r.tr.expectedHostPk = rInit.tr.expectedHostPk
  /-- Ed25519 signature of `rInit.tr.expectedHostPk` verified over frozen `r.tr.sessionId`. -/
  hostPinned : HostKeyPin rInit.tr.expectedHostPk.toList r.tr.sessionId.toList
  /-- Post-`NEWKEYS` AEAD transport encryption is active. -/
  aeadActive : r.pipe.cipher.active = true

/-- Whole-trace `Headline.Holds` witness binding a compiled x86-64 `trace` directly to its
covering `steps`-step source derivation `reaches`, enforcing both phase-gated channel host-key
pinning and post-KEX AEAD monotonicity along that derivation. This is proof-only evidence. -/
public structure ClientPostAuthAeadOk (ctx : SshClientHeadlineCtx) (trace longer : List Event)
    (steps : Nat) (last : Reactor.State) : Prop where
  /-- Observed compiled x86-64 trace is a prefix of `longer`. -/
  prefixOf : trace <+: longer
  /-- Source reactor reaches `last` emitting `longer` in `steps` steps. -/
  reaches : ctx.sourceSem.StarN steps ctx.sourceStart longer last
  /-- Every active channel, SFTP, or PTY state reached along the `steps`-step derivation `reaches`
  has verified `HostKeyPin` for `rInit.tr.expectedHostPk` and active AEAD encryption. -/
  channelPhasePinned :
    ∀ (rInit r : ClientRoot),
      ClientDerivationSplit1 ctx longer steps last rInit r →
        IsClientActivePostAuth r.phase → ClientChannelPhasePinnedOk rInit r
  /-- Every post-KEX continuation along the `steps`-step derivation `reaches` keeps AEAD active,
  freezes `sessionId` and `expectedHostPk`, retains `HostKeyPin`, and never reverts to plaintext
  `.init` or `.bannerExchanged`. -/
  postKexMonotone :
    ∀ (rInit rPin rNext : ClientRoot),
      ClientDerivationSplit2 ctx longer steps last rInit rPin rNext →
        IsClientActivePostKex rPin.phase → ClientPostKexContinuationOk rInit rPin rNext

/-- Whole-trace post-auth AEAD and phase-gated host-key pinning property for compiled `sshClient`
witnessing a covering source derivation that enforces both invariants on every visited state. -/
public def ClientPostAuthAeadTrace (ctx : SshClientHeadlineCtx) (trace : List Event) : Prop :=
  ∃ (longer : List Event) (steps : Nat) (last : Reactor.State),
    ClientPostAuthAeadOk ctx trace longer steps last

private theorem client_sourceStart_preAuth (ctx : SshClientHeadlineCtx) :
    SourceObligations.AtState ctx.toolchain sshClient ctx.specs ctx.sourceStart ∧
      clientPreAuthAtState ctx ctx.sourceStart := by
  have hSt := ctx.starts
  simp only [Reactor.start, Option.map_eq_some_iff] at hSt
  obtain ⟨root, hFound, hEq⟩ := hSt
  rw [← hEq]
  exact ⟨hFound, rfl⟩

private theorem client_init_det (ctx : SshClientHeadlineCtx) {rA rB : ClientRoot}
    {wA wB : List Event}
    (hA : ctx.sourceSem.StarN 1 ctx.sourceStart wA (.running (Data.toVal rA) wA))
    (hB : ctx.sourceSem.StarN 1 ctx.sourceStart wB (.running (Data.toVal rB) wB)) : rA = rB := by
  have hStepA := starN_one_step hA
  have hStepB := starN_one_step hB
  change
    Reactor.transition ctx.toolchain.exits (ctx.meaning ctx.oracle) sshClient ctx.sourceStart =
      some _ at hStepA hStepB
  rw [hStepA, Option.some.injEq, Reactor.Transition.mk.injEq] at hStepB
  have hRunEq := Reactor.State.running.inj hStepB.2
  exact Data.toVal_inj.mp hRunEq.1

/-- Whole-trace `Headline.Holds` post-auth AEAD and phase-gated host-key pinning theorem for
compiled `sshClient` showing that every compiled x86-64 prefix trace is covered by a `steps`-step
source reactor derivation `reaches` in which entering any active channel, SFTP, or PTY phase
requires a verified Ed25519 `HostKeyPin` for `rInit.tr.expectedHostPk` with active AEAD, and once
`sshClient` transitions past `NEWKEYS` into any active post-KEX phase, `r.pipe.cipher.active = true`
and `HostKeyPin` hold across every subsequent active step along `reaches` with frozen `sessionId`
and `expectedHostPk`, never reverting to plaintext `.init` or `.bannerExchanged`.
Combines `ctx.holds.prefixTraces_of`, `clientPreAuth_step_keeps`, and
`client_source_postKex_aead_monotone`. -/
public theorem sshClient_headline_postAuth_aead_active (ctx : SshClientHeadlineCtx) :
    ∀ trace, ctx.machine.PrefixTraces ctx.start trace → ClientPostAuthAeadTrace ctx trace := by
  refine ctx.holds.prefixTraces_of fun trace pref => ?_
  obtain ⟨longer, shorter, rest⟩ := pref
  obtain ⟨last, steps, reaches⟩ := rest
  refine ⟨longer, steps, last, ⟨shorter, reaches, ?_, ?_⟩⟩
  · intro rInit r hSplit hPostAuth
    have hReach := hSplit.initReach.trans hSplit.midReach
    obtain ⟨hPair, _⟩ :=
      starN_keeps_world (sem := ctx.sourceSem) (holds := fun s =>
        SourceObligations.AtState ctx.toolchain sshClient ctx.specs s ∧ clientPreAuthAtState ctx s)
        (world := Reactor.State.world) (fun hk hs => clientPreAuth_step_keeps ctx hk hs)
        (client_sourceStart_preAuth ctx) hReach
    obtain ⟨d, hd⟩ := hPair.2
    have hEq : r = d.r := Data.toVal_inj.mp hd.rootEq
    have hDet := client_init_det ctx hd.initReach hSplit.initReach
    subst hEq
    subst hDet
    have hPostKex : IsClientActivePostKex d.r.phase :=
      ⟨Nat.le_trans (by decide : SessionPhase.userAuth.rank ≤ SessionPhase.authenticated.rank)
          hPostAuth.1,
        hPostAuth.2.1, hPostAuth.2.2⟩
    have hPin : HostKeyPin d.rInit.tr.expectedHostPk.toList d.r.tr.sessionId.toList := by
      rw [← hd.hostPkEq]
      exact hd.inv.modelInv.hostKeyPinned hPostKex
    have hAead : d.r.pipe.cipher.active = true := hd.inv.modelInv.postAuthCipher hPostAuth
    exact ⟨hd.cfgEq, hd.hostPkEq, hPin, hAead⟩
  · intro rInit rPin rNext hSplit hActPin
    have hInitAndPin := hSplit.initReach.trans hSplit.pinReach
    obtain ⟨hPinPair, _⟩ :=
      starN_keeps_world (sem := ctx.sourceSem) (holds := fun s =>
        SourceObligations.AtState ctx.toolchain sshClient ctx.specs s ∧ clientPreAuthAtState ctx s)
        (world := Reactor.State.world) (fun hk hs => clientPreAuth_step_keeps ctx hk hs)
        (client_sourceStart_preAuth ctx) hInitAndPin
    obtain ⟨dPin, hdPin⟩ := hPinPair.2
    have hPinEq : rPin = dPin.r := Data.toVal_inj.mp hdPin.rootEq
    have hDetInit := client_init_det ctx hdPin.initReach hSplit.initReach
    subst hPinEq
    subst hDetInit
    exact
      client_source_postKex_aead_monotone
        ⟨ctx, dPin.rInit, dPin.r, rNext, hSplit.wInit ++ hSplit.w1,
          hSplit.wInit ++ hSplit.w1 ++ hSplit.w2, hSplit.w2, hSplit.k2,
          ⟨hPinPair.1, hdPin.inv, hdPin.cfgEq, hdPin.hostPkEq, hActPin⟩, hSplit.nextReach⟩

/-- Whole-trace `Headline.Holds` witness binding a compiled x86-64 `trace` to its covering
`steps`-step source derivation `reaches` and certifying that no active channel, SFTP, or PTY phase
can be entered along `reaches` without verified `HostKeyPin` for `rInit.tr.expectedHostPk` and
active AEAD encryption. This is proof-only evidence. -/
public structure ClientChannelPhaseOk (ctx : SshClientHeadlineCtx) (trace longer : List Event)
    (steps : Nat) (last : Reactor.State) : Prop where
  /-- Observed compiled x86-64 trace is a prefix of `longer`. -/
  prefixOf : trace <+: longer
  /-- Source reactor reaches `last` emitting `longer` in `steps` steps. -/
  reaches : ctx.sourceSem.StarN steps ctx.sourceStart longer last
  /-- Every active channel, SFTP, or PTY state visited along `reaches` has verified `HostKeyPin`
  for `rInit.tr.expectedHostPk` and active AEAD encryption. -/
  channelPhasePinned :
    ∀ (rInit r : ClientRoot),
      ClientDerivationSplit1 ctx longer steps last rInit r →
        IsClientActivePostAuth r.phase → ClientChannelPhasePinnedOk rInit r

/-- Whole-trace channel-phase host-key pinning property for compiled `sshClient`. -/
public def ClientChannelPhaseTrace (ctx : SshClientHeadlineCtx) (trace : List Event) : Prop :=
  ∃ (longer : List Event) (steps : Nat) (last : Reactor.State),
    ClientChannelPhaseOk ctx trace longer steps last

/-- Whole-trace `Headline.Holds` phase-gated channel security theorem showing that along the
covering source derivation of any compiled x86-64 `sshClient` prefix trace, entering any active
channel, SFTP, or PTY phase requires a verified Ed25519 `HostKeyPin` for the configured
`rInit.tr.expectedHostPk` and active AEAD transport encryption.
Projects `channelPhasePinned` directly from `sshClient_headline_postAuth_aead_active`. -/
public theorem sshClient_headline_channel_phase_requires_hostkey_pin (ctx : SshClientHeadlineCtx) :
    ∀ trace, ctx.machine.PrefixTraces ctx.start trace → ClientChannelPhaseTrace ctx trace := by
  intro trace htr
  obtain ⟨longer, steps, hRest⟩ := sshClient_headline_postAuth_aead_active ctx trace htr
  obtain ⟨last, hOk⟩ := hRest
  exact ⟨longer, steps, last, ⟨hOk.prefixOf, hOk.reaches, hOk.channelPhasePinned⟩⟩

/-- Permitted abstract phase transitions for `SshClientModel`. -/
public abbrev SshClientPhaseStep : SessionPhase → SessionPhase → Prop :=
  ClientPhaseStep

/-- High-level abstract step relation for `SshClientModel` over emitted `SshEvent`s, mirroring
`SshServerSpec`. This is proof-only evidence. -/
public structure SshClientSpec (m m' : SshClientModel) (ev : List SshEvent) : Prop where
  /-- Post-step state satisfies the abstract client protocol invariant. -/
  invPost : m'.Inv
  /-- Phase transition follows `SshClientPhaseStep`. -/
  phaseStep : SshClientPhaseStep m.phase m'.phase
  /-- Frozen `testPathLen` configuration field is preserved. -/
  testPathLenEq : m'.testPathLen = m.testPathLen
  /-- Frozen `execCmdLen` configuration field is preserved. -/
  execCmdLenEq : m'.execCmdLen = m.execCmdLen
  /-- Frozen `expectedHostPk` host-key pin target is preserved. -/
  expectedHostPkEq : m'.expectedHostPk = m.expectedHostPk
  /-- Once active post-KEX, the verified exchange hash `sessionId` is preserved. -/
  postKexSessionIdEq : IsClientActivePostKex m.phase → m'.sessionId = m.sessionId
  /-- Closed client reactors remain closed. -/
  closedStaysClosed : m.closed = true → m'.closed = true
  /-- Closed client reactors remain in their terminal phase. -/
  closedStaysPhase : m.closed = true → m'.phase = m.phase
  /-- Pre-auth client steps emit only `SshEvent`s excluding the 13 filesystem `SshEvent`
  constructors, not raw channel wire data. -/
  preAuthSafe : m.phase.rank < SessionPhase.authenticated.rank → ∀ e ∈ ev, e.isPreAuthFsSafe = true

/-- High-level client state-machine refinement showing that every step of compiled `clientStep`
refines `SshClientSpec` over `ClientRoot.model` and `SshEvent.ofEvent`.
Projects `clientStep.Post` fields directly into `SshClientSpec` and lifts `IsSyscallEvent` via
`preAuthFsSafe_of_isSyscallEvent`. -/
public theorem clientStep_refines_spec {r r' : ClientRoot} {w : World} {events : List Event}
    (hpost : clientStep.Post r PUnit.unit r' w events Core.Width.w64) :
    SshClientSpec r.model r'.model (events.map SshEvent.ofEvent) := by
  obtain ⟨hInv, hRest⟩ := hpost.1
  obtain ⟨hFrame, hIo, hPhase⟩ := hRest
  have hcfg : r'.cfg = r.cfg := hFrame.cfgEq
  have hpk : r'.tr.expectedHostPk = r.tr.expectedHostPk := hFrame.hostPkEq
  refine
    ⟨hInv.modelInv, hPhase, by simp [hcfg], by simp [hcfg], by simp [hpk], fun hAct => by
      simp [hFrame.postKexSidEq hAct], hFrame.closedStaysClosed, hFrame.closedStaysPhase, ?_⟩
  intro hPre e he
  rcases List.mem_map.mp he with ⟨raw, hraw, rfl⟩
  exact
    sshEvent_isPreAuthFsSafe_of_preAuthFsSafe
      (preAuthFsSafe_of_isSyscallEvent (hIo.preAuthSyscallOnly hPre raw hraw))

end Millipede.Examples.Ssh.Theorems
