module

public import Millipede.Examples.Ssh.ServerTypes
public import Millipede.Examples.Ssh.ServerArgs
public import Millipede.Examples.Ssh.ServerHandshake
public import Millipede.Examples.Ssh.ServerSftp
public import Millipede.Examples.Ssh.ServerPty

/-!
# End-to-End SSH-2.0 / SFTP v3 / PTY Server Reactor

`sshServer` is a thin reactor dispatch module composing the five separately compiled server
submodules (`ServerTypes`, `ServerArgs`, `ServerHandshake`, `ServerSftp`, `ServerPty`) over the
shared `SshWire` bundle layer.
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

/- Close a file descriptor when `cond` is true, ignoring errors. -/
public mp def serverCloseFdIf (cond : Bool) (fd : UInt64) requires True ensures
  Trace.Always PreAuthFsSafe events : Unit := do
  if cond then
    closeQuietly fd

/- Close TCP sockets (if `tcpMode`) and call `sysExit`. -/
public mp def serverCloseSocketsAndExit (tcpMode : Bool) (outFd listenFd : UInt64)
  (failed : Bool) requires True ensures Trace.Always PreAuthFsSafe events : Unit := do
  serverCloseFdIf tcpMode outFd
  serverCloseFdIf (tcpMode && listenFd != 0) listenFd
  let _ := sysExit (if failed then 1 else 0)
  return

/- Inner helper for TCP accept + banner exchange. -/
public mp def serverBannerInner (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .init ensures
  Spec.UserAuthWf r'.auth ∧ r'.auth.maxAttempts > 0 ∧ Sftp.Channel.Wf r'.chan ∧
  r'.cfg = r.cfg ∧ r'.tr.vcLen ≤ 256 ∧ r'.tr.vsLen ≤ 256 ∧ r'.tr.icLen ≤ 2048 ∧
  r'.tr.isLen ≤ 512 ∧ r'.pty.ptyCmdLen ≤ 256 ∧ r'.pty.proc.ptyOpen = false ∧ r'.phase = .init ∧
  r'.auth = r.auth ∧
  r'.pipe.cipher.active = false ∧ Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.transport.state = .bannerSent) : Result Unit Unit := do
  try? serverInitTcpAccept (&mut r)
  return serverStageBanner (&mut r)

/- Run `.init` banner exchange step of the SSH/SFTP server reactor. -/
public mp def serverStepBanner (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .init ensures
  ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧
  (r'.phase = .bannerExchanged ∨ r'.phase = .rejected) ∧
  Trace.Always PreAuthFsSafe events : Unit := do
  match serverBannerInner (&mut r) with
  | err _ => serverFailReject (&mut r)
  | ok _ => r.phase := .bannerExchanged

/- Run one post-channel step of the SSH/SFTP server reactor. -/
public mp def serverStepSftp (r : &mut ServerRoot) requires ServerRoot.Inv r ensures
  ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧
  (r.phase.rank < SessionPhase.authenticated.rank ∨ r.phase = .rejected ∨ r.phase = .closed →
    Trace.Always PreAuthFsSafe events) ∧
  (r.cfg.hasRoot = true ∧
    (r.phase = .sftpReady ∨ r.phase = .sftpOpen ∨ r.phase = .sftpHandleOpen) →
    Trace.Always JailedFsEvent events) ∧
  (r.phase = .channelOpen →
    r'.phase = .channelOpen ∨ r'.phase = .sftpReady ∨
    r'.phase = .shellActive ∨ r'.phase = .rejected) ∧
  (r.phase = .shellActive →
    r'.phase = .shellActive ∨ r'.phase = .closed ∨ r'.phase = .rejected) ∧
  (r.phase = .sftpReady → r'.phase = .sftpOpen ∨ r'.phase = .rejected) ∧
  (r.phase = .sftpOpen →
    r'.phase = .sftpOpen ∨ r'.phase = .sftpHandleOpen ∨
    r'.phase = .closed ∨ r'.phase = .rejected) ∧
  (r.phase = .sftpHandleOpen → r'.phase = .closed ∨ r'.phase = .rejected) ∧
  (r.phase = .closed → r'.phase = .closed) ∧
  (r.phase = .rejected → r'.phase = .rejected) ∧
  (r.phase = .kexInit ∨ r.phase = .kexDone ∨ r.phase = .newKeys → r'.phase = .rejected) :
  Unit := do
  match r.phase with
  | .channelOpen =>
    serverStepChannelOpen (&mut r)
  | .shellActive =>
    serverStepShell (&mut r)
  | .sftpReady =>
    match serverSftpInitInner (&mut r) with
    | err _ => serverFailReject (&mut r)
    | ok _ =>
      r.phase := .sftpOpen
  | .sftpOpen =>
    serverStepSftpOpen (&mut r)
  | .sftpHandleOpen =>
    match serverSftpCloseInner (&mut r) with
    | err _ => serverFailReject (&mut r)
    | ok _ => serverCloseClean (&mut r)
  | .closed => serverCloseClean (&mut r)
  | _ => serverFailReject (&mut r)

/- Run one step of the SSH/SFTP server reactor. -/
public mp def serverStep (r : &mut ServerRoot) requires ServerRoot.Inv r ensures
  ServerRoot.Inv r' ∧
  (r.phase.rank < SessionPhase.authenticated.rank → Trace.Always PreAuthFsSafe events) ∧
  r'.cfg = r.cfg ∧
  (r.closed = true → r'.closed = true ∧ r'.phase = r.phase ∧ Trace.Always PreAuthFsSafe events) ∧
  (r.phase = .authenticated ∨ r.phase = .rejected ∨ r.phase = .closed →
    Trace.Always PreAuthFsSafe events) ∧
  (r.cfg.hasRoot = true ∧
    (r.phase = .sftpReady ∨ r.phase = .sftpOpen ∨ r.phase = .sftpHandleOpen) →
    Trace.Always JailedFsEvent events) ∧
  (r.phase = .init → r'.phase = .init ∨ r'.phase = .bannerExchanged ∨ r'.phase = .rejected) ∧
  (r.phase = .bannerExchanged →
    r'.phase = .bannerExchanged ∨ r'.phase = .userAuth ∨ r'.phase = .rejected) ∧
  (r.phase = .userAuth →
    r'.phase = .userAuth ∨ r'.phase = .authenticated ∨ r'.phase = .rejected) ∧
  (r.phase = .authenticated →
    r'.phase = .authenticated ∨ r'.phase = .channelOpen ∨ r'.phase = .rejected) ∧
  (r.phase = .channelOpen →
    r'.phase = .channelOpen ∨ r'.phase = .sftpReady ∨
    r'.phase = .shellActive ∨ r'.phase = .rejected) ∧
  (r.phase = .shellActive →
    r'.phase = .shellActive ∨ r'.phase = .closed ∨ r'.phase = .rejected) ∧
  (r.phase = .sftpReady →
    r'.phase = .sftpReady ∨ r'.phase = .sftpOpen ∨ r'.phase = .rejected) ∧
  (r.phase = .sftpOpen →
    r'.phase = .sftpOpen ∨ r'.phase = .sftpHandleOpen ∨
    r'.phase = .closed ∨ r'.phase = .rejected) ∧
  (r.phase = .sftpHandleOpen →
    r'.phase = .sftpHandleOpen ∨ r'.phase = .closed ∨ r'.phase = .rejected) ∧
  (r.phase = .closed → r'.phase = .closed) ∧
  (r.phase = .rejected → r'.phase = .rejected) ∧
  (r.phase = .kexInit ∨ r.phase = .kexDone ∨ r.phase = .newKeys →
    r'.phase = r.phase ∨ r'.phase = .rejected) :
  Unit := do
  if r.closed then
    serverClosePtyIfOpen r.pty.proc.ptyOpen r.pty.proc.ptyMasterFd
    r.pty.proc.ptyOpen := false
    serverCloseSocketsAndExit r.cfg.tcpMode r.pipe.outFd r.listenFd r.failed
    return
  match r.phase with
  | .init =>
    serverStepBanner (&mut r)
  | .bannerExchanged =>
    serverStepKex (&mut r)
  | .userAuth =>
    serverStepUserAuth (&mut r)
  | .authenticated =>
    serverStepAuthenticated (&mut r)
  | _ =>
    serverStepSftp (&mut r)

mp program sshServer units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args,
  Millipede.Lib.Crypto.Sha256, Millipede.Lib.Crypto.Field25519, Millipede.Lib.Crypto.Ed25519,
  Millipede.Lib.Crypto.Sha3, Millipede.Lib.Crypto.MlKemNtt, Millipede.Lib.Crypto.MlKem,
  Millipede.Lib.Crypto.CtA,
  Millipede.Lib.Crypto.X25519, Millipede.Lib.Crypto.Poly1305,
  Millipede.Lib.Crypto.Aead,
  Millipede.Examples.Ssh.Base64, Millipede.Examples.Ssh.Transport, Millipede.Examples.Ssh.KexAuth,
  Millipede.Examples.Ssh.Channel, Millipede.Examples.Ssh.Keys, Millipede.Examples.Ssh.Sftp,
  Millipede.Examples.Ssh.AeadCipher, Millipede.Examples.Ssh.Crypto,
  Millipede.Examples.Ssh.UserAuthCrypto, Millipede.Examples.Ssh.Session,
  Millipede.Examples.Ssh.SshWire, Millipede.Examples.Ssh.ServerTypes,
  Millipede.Examples.Ssh.ServerArgs, Millipede.Examples.Ssh.ServerHandshake,
  Millipede.Examples.Ssh.ServerSftpCodec, Millipede.Examples.Ssh.ServerSftp,
  Millipede.Examples.Ssh.ServerPty](root :
  ServerRoot) init serverInit step serverStep invariant ServerRoot.Inv

end Millipede.Examples.Ssh.Server

mp unit
