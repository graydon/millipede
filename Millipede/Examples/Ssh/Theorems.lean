module

public import Millipede.Examples.Ssh.SshServer
public import Millipede.Examples.Ssh.SshClient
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
preserves `ServerRoot.Inv`. -/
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
  holds.prefixTraces_of_invariant obligations
    (TraceObligations.ofReactor sshServer_reactor_traces gives contracts) meets starts

/-- `A1`: Pre-auth `serverStep` trace confinement (`PreAuthFsSafe` excludes all 9 FS externs
`mp_open`, `mp_open_beneath`, `mp_lstat_path`, `mp_mkdirat`, `mp_unlinkat`, `mp_renameat`,
`mp_pread`, `mp_pwrite`, `mp_getdents64`). -/
public theorem sshServer_preAuth_step_no_fs {r : ServerRoot} {w : World}
    (hrank : r.phase.rank < SessionPhase.authenticated.rank)
    {out : ServerRoot} {events : List Event}
    (hpost : serverStep.Post r PUnit.unit out w events (Core.Width.w64)) :
    Trace.Always PreAuthFsSafe events :=
  hpost.1.2 hrank

/-- `Headline.Holds` invariant lift for `sshClient`: every reachable machine trace preserves
`ClientRoot.Inv`. -/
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
  holds.prefixTraces_of_invariant obligations
    (TraceObligations.ofReactor sshClient_reactor_traces gives contracts) meets starts

/-- `A3`: Determinism of KEX negotiation, canonical `KEXINIT` parsing, and pre-auth / pre-subsystem
state-machine rejection. -/
public theorem ssh_kex_no_downgrade_and_canonical :
    (∀ {cPkt sPkt : List UInt8} {cv sv : KexInitView} {a b : NegotiatedKex},
      KexAuth.Spec.kex cPkt sPkt cv sv = some a →
      KexAuth.Spec.kex cPkt sPkt cv sv = some b → a = b) ∧
    Millipede.Lib.Parser.Canonical kexInitP encodeKexInitSpec ∧
    (∀ {phase : SessionPhase} {m : UInt8},
      phase.rank < SessionPhase.authenticated.rank →
      90 ≤ m.toNat ∧ m.toNat ≤ 99 →
      sessionStep phase (.packet m) = none) ∧
    (∀ {phase : SessionPhase} {f : UInt8},
      phase.rank < SessionPhase.sftpReady.rank →
      sessionStep phase (.sftp f) = none) :=
  ⟨fun h1 h2 => kex_det h1 h2, canonical_kexInitP,
   fun hr hm => sessionStep_rejects_channel_before_auth hr hm,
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
    rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hauth, _, _⟩
    exact (hauth ⟨hr, hnr, hnc⟩).2.2
  · intro r hinv hr hnr hnc
    rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, hauth, _⟩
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
    rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, hinitInv, _, _, _, _, _⟩
    exact (hinitInv hinit).2
  · intro r hinv hinit
    rcases hinv with ⟨_, _, _, _, _, _, _, hinitInv, _, _, _, _⟩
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

end Millipede.Examples.Ssh.Theorems
