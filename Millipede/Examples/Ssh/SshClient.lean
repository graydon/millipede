module

public import Millipede.Examples.Ssh.ClientTypes
public import Millipede.Examples.Ssh.ClientArgs
public import Millipede.Examples.Ssh.ClientHandshake
public import Millipede.Examples.Ssh.ClientSftp
public import Millipede.Examples.Ssh.ClientPty

/-!
# End-to-End SSH-2.0 / SFTP v3 Client Reactor

`sshClient` is a thin reactor dispatch module composing the five separately compiled client
submodules (`ClientTypes`, `ClientArgs`, `ClientHandshake`, `ClientSftp`, `ClientPty`) over the
shared `SshWire` bundle layer.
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

/- Inner helper for TCP connect + banner exchange. -/
public mp def clientBannerInner (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .init ensures
  ClientBannerFrame r r' ∧ Trace.Always IsSyscallEvent events ∧
  (result = ok () → r'.transport.state = .bannerSent) : Result Unit Unit :=
  do
  try? clientInitTcpConnect (&mut r)
  return clientStageBanner (&mut r)

/- Run `.init` banner exchange step of the SSH/SFTP client reactor. -/
public mp def clientStepBanner (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .init ensures
  ClientRoot.Inv r' ∧ ClientPreAuthFrame r r' ∧
  (r'.phase = .bannerExchanged ∨ r'.phase = .rejected) ∧
  Trace.Always IsSyscallEvent events : Unit := do
  if !r.cfg.keysLoaded then
    clientFailReject (&mut r)
  else
    match clientBannerInner (&mut r) with
    | err _ =>
      clientFailReject (&mut r)
    | ok _ =>
      r.phase := .bannerExchanged

/- Run `.authenticated` channel-open step of the SSH/SFTP client reactor. -/
public mp def clientStepAuthenticated (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .authenticated ensures
  ClientRoot.Inv r' ∧ ClientPostKexFrame r r' ∧
  (r'.phase = .sftpReady ∨ r'.phase = .shellActive ∨ r'.phase = .rejected) : Unit := do
  if r.cfg.sessionMode == 0 then
    clientStepAuthSftp (&mut r)
  else if r.cfg.sessionMode == 2 then
    clientStepAuthExec (&mut r)
  else
    clientStepAuthShell (&mut r)

/- Run one post-channel step of the SSH/SFTP client reactor. -/
public mp def clientStepSftp (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.closed = false ensures
  ClientRoot.Inv r' ∧ ClientStepFrame r r' events ∧ ClientStepIoSafe r events ∧
  ClientSftpPhaseStep r.phase r'.phase : Unit := do
  match r.phase with
  | .shellActive =>
    clientStepShell (&mut r)
  | .sftpReady =>
    match clientSftpInitInner (&mut r) with
    | err _ =>
      clientFailReject (&mut r)
    | ok _ =>
      r.phase := .sftpOpen
  | .sftpOpen =>
    clientStepSftpOpen (&mut r)
  | .sftpHandleOpen =>
    clientStepSftpHandle (&mut r)
  | .closed =>
    clientCloseClean (&mut r)
  | _ =>
    clientFailReject (&mut r)

@[grind →]
private theorem isSyscallEvent_of_syscall (n : Nat) (e : Event)
    (h : e.call.name = .syscall n) : IsSyscallEvent e :=
  Or.inl ⟨n, h⟩

/- Run one step of the SSH/SFTP client reactor. -/
public mp def clientStep (r : &mut ClientRoot) requires ClientRoot.Inv r ensures
  ClientRoot.Inv r' ∧ ClientStepFrame r r' events ∧ ClientStepIoSafe r events ∧
  ClientPhaseStep r.phase r'.phase :
  Unit := do
  if r.closed then
    clientRestoreTtyIfActive r.pty.ttyRawActive (&r.pty.savedTermios)
    r.pty.ttyRawActive := false
    let _ := sysExit (if r.failed then 1 else 0)
    return
  match r.phase with
  | .init =>
    clientStepBanner (&mut r)
  | .bannerExchanged =>
    clientStepKex (&mut r)
  | .userAuth =>
    clientStepUserAuth (&mut r)
  | .authenticated =>
    clientStepAuthenticated (&mut r)
  | _ =>
    clientStepSftp (&mut r)

mp program sshClient units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args, Millipede.Lib.Crypto.Sha256,
  Millipede.Lib.Crypto.Sha512, Millipede.Lib.Crypto.Field25519, Millipede.Lib.Crypto.Ed25519,
  Millipede.Lib.Crypto.Sha3, Millipede.Lib.Crypto.MlKemNtt, Millipede.Lib.Crypto.MlKem,
  Millipede.Lib.Crypto.CtA, Millipede.Lib.Crypto.X25519, Millipede.Lib.Crypto.Poly1305,
  Millipede.Lib.Crypto.Aead,
  Millipede.Examples.Ssh.Base64, Millipede.Examples.Ssh.Transport, Millipede.Examples.Ssh.KexAuth,
  Millipede.Examples.Ssh.Channel, Millipede.Examples.Ssh.Keys, Millipede.Examples.Ssh.Sftp,
  Millipede.Examples.Ssh.AeadCipher, Millipede.Examples.Ssh.Crypto,
  Millipede.Examples.Ssh.UserAuthCrypto, Millipede.Examples.Ssh.Session,
  Millipede.Examples.Ssh.SshWire, Millipede.Examples.Ssh.ClientTypes,
  Millipede.Examples.Ssh.ClientArgs, Millipede.Examples.Ssh.ClientHandshake,
  Millipede.Examples.Ssh.ClientSftp, Millipede.Examples.Ssh.ClientPty](root : ClientRoot) init
  clientInit step clientStep invariant ClientRoot.Inv

end Millipede.Examples.Ssh.Client

mp unit
