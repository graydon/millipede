module

public import Millipede.Examples.Ssh.ServerTypes

/-!
# SSH Server CLI Argument Parsing, Key Loading, and Reactor Initialization

This module handles command-line argument parsing (`--listen`, `--root`, `--host-key`,
`--authorized-keys`, `--test-keys`), OpenSSH Ed25519 key loading via `KeyFileScratch`, TCP
listener accept (`serverInitTcpAccept`), and `serverInit`.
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

/-- Parsed server CLI options and loaded public keys collected during `serverInit`. This is data. -/
public structure ServerCliArgs where
  /-- Whether `--listen` enabled TCP mode. -/
  tcpMode : Bool
  /-- Parsed TCP listen port when `tcpMode` is true. -/
  listenPort : UInt64
  /-- Whether `--root` configured a jailed SFTP directory. -/
  hasRoot : Bool
  /-- Jailed SFTP root path bytes. -/
  rootPath : Arr UInt8 256
  /-- Whether host and authorized user keys were loaded or enabled via `--test-keys`. -/
  keysLoaded : Bool
  /-- Whether `--test-keys` was passed on the command line. -/
  testKeys : Bool
  /-- 32-byte Ed25519 host public key. -/
  hostPk : Arr UInt8 32
  /-- 32-byte authorized client Ed25519 public key. -/
  expectedUserPk : Arr UInt8 32
  deriving Data

attribute [local grind =] Args.ReadsFile Trace.always_append Trace.always_cons
attribute [local grind .] Trace.always_nil

/- Load server host key from `--host-key` CLI flag; returns `ok true` if loaded, `ok false` if
absent. -/
set_option maxRecDepth 2048 in
public mp def serverInitHostKey (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (ks : &mut KeyFileScratch) (hostSk : &mut Arr (Secret UInt8) 32)
  (hostPk : &mut Arr UInt8 32) requires cmdLen ≤ 4096 ensures
  Trace.Always Args.ReadsFile events : Result Unit Bool := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--host-key") (&mut valBuf) with
  | ok klen =>
    if klen ≤ 255 then
      try? loadOpenSshKeySec (&valBuf[0...<klen]) (&mut ks) (&mut hostSk) (&mut hostPk)
      return ok true
    else
      return err ()
  | err _ =>
    return ok false

/- Load `authorized_keys` from `--authorized-keys` CLI flag; returns `ok true` if loaded,
`ok false` if absent. -/
set_option maxRecDepth 2048 in
public mp def serverInitAuthKeys (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (ks : &mut KeyFileScratch) (expectedUserPk : &mut Arr UInt8 32)
  requires cmdLen ≤ 4096 ensures Trace.Always Args.ReadsFile events : Result Unit Bool := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--authorized-keys") (&mut valBuf) with
  | ok alen =>
    if alen ≤ 255 then
      try? loadAuthorizedEd25519Key (&valBuf[0...<alen]) (&mut ks.raw) (&mut expectedUserPk)
      return ok true
    else
      return err ()
  | err _ =>
    return ok false

/- Load server host key and authorized_keys from CLI flags (or `--test-keys` fallback). -/
public mp def serverInitLoadKeys (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (ks : &mut KeyFileScratch) (hostSk : &mut Arr (Secret UInt8) 32)
  (hostPk expectedUserPk : &mut Arr UInt8 32) (testKeys : Bool)
  requires cmdLen ≤ 4096 ensures Trace.Always Args.ReadsFile events : Result Unit Bool := do
  let gotHost := try? serverInitHostKey (&cmdBuf) cmdLen (&mut ks) (&mut hostSk) (&mut hostPk)
  let gotAuth := try? serverInitAuthKeys (&cmdBuf) cmdLen (&mut ks) (&mut expectedUserPk)
  return ok ((gotHost && gotAuth) || testKeys)

/- Parse `--listen` port from `cmdBuf`. -/
set_option maxRecDepth 2048 in
public mp def serverInitListenPort (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (tcpMode : &mut Bool) (listenPort : &mut UInt64)
  requires cmdLen ≤ 4096 ensures True : Result Unit Unit := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--listen") (&mut valBuf) with
  | ok plen =>
    if plen ≤ 255 then
      match parsePortArg (&valBuf[0...<plen]) with
      | ok port =>
        tcpMode := true
        listenPort := port
        return ok ()
      | err _ =>
        return err ()
    else
      return err ()
  | err _ =>
    return ok ()

/- Parse `--root` directory path from `cmdBuf`, returning the path length. -/
public mp def serverInitRootPath (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (hasRoot : &mut Bool) (rootPath : &mut Arr UInt8 256)
  requires cmdLen ≤ 4096 ensures ∀ l, result = ok l → l ≤ 255 : Result Unit usize := do
  match findFlagValue (&cmdBuf) cmdLen (&"--root") (&mut rootPath) with
  | ok rlen =>
    if rlen ≤ 255 then
      hasRoot := true
      return ok rlen
    else
      return err ()
  | err _ =>
    return ok 0

/- Bind, listen, and accept one TCP connection on `127.0.0.1:<r.cfg.listenPort>` when TCP mode
is active. -/
public mp def serverInitTcpAccept (r : &mut ServerRoot) requires
  ServerRoot.Inv r ∧ r.phase = .init ensures
  ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧ r'.phase = r.phase ∧
  r'.pty.proc.ptyOpen = r.pty.proc.ptyOpen ∧ r'.auth = r.auth ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → r'.phase = .init) : Result Unit Unit := do
  if !r.cfg.tcpMode || r.pipe.outFd != stdoutFd then
    return ok ()
  if r.cfg.listenPort < 1 || r.cfg.listenPort ≥ 65536 then
    return err ()
  match tcpListen r.cfg.listenPort with
  | err _ => return err ()
  | ok lfd =>
    r.listenFd := lfd
    match tcpAccept lfd with
    | err _ =>
      closeQuietly lfd
      return err ()
    | ok cfd =>
      Input.start (&mut r.pipe.io.inp) cfd
      r.pipe.outFd := cfd
      return ok ()

/- Derive deterministic test host and expected user Ed25519 keypairs (only when `--test-keys`). -/
public mp def serverInitDefaultKeys (hostSk : &mut Arr (Secret UInt8) 32)
  (hostPk expectedUserPk : &mut Arr UInt8 32) ensures True : Unit := do
  fillSecretKey32 testHostKeyByte (&mut hostSk)
  let mut hostPkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  Ed25519.edDerivePk (&mut hostPkSec) (&hostSk)
  releaseArr32 (&hostPkSec) (&mut hostPk)
  let mut userSkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  fillSecretKey32 authKeyByte (&mut userSkSec)
  let mut userPkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  Ed25519.edDerivePk (&mut userPkSec) (&userSkSec)
  releaseArr32 (&userPkSec) (&mut expectedUserPk)
  zeroizeSec32 (&mut userSkSec)

/- Open the configured `--root` jail directory when `hasRoot` is true. -/
private mp def serverInitOpenRoot (hasRoot : Bool) (rootPath : &Arr UInt8 256) (rootLen : usize)
  (rootFdOut : &mut UInt64) requires rootLen ≤ 255
  ensures Trace.Always Args.ReadsFile events : Result Unit Unit := do
  if !hasRoot then
    return ok ()
  match tryOpen (&rootPath[0...<rootLen]) (oRdonly ||| oDirectory) 0 with
  | ok rfd =>
    rootFdOut := rfd
    return ok ()
  | err _ =>
    return err ()

/- Parse CLI flags `--listen`, `--root`, `--host-key`, `--authorized-keys`, `--test-keys` into
`cli`, opening `--root` if configured and returning the configured `--root` path length. -/
public mp def serverInitFromArgs (cmdBuf : &mut Arr UInt8 4096)
  (ks : &mut KeyFileScratch) (hostSk : &mut Arr (Secret UInt8) 32)
  (cli : &mut ServerCliArgs) (rootFdOut : &mut UInt64)
  ensures (∀ l, result = ok l → l ≤ 255) ∧ Trace.Always Args.ReadsFile events :
  Result Unit usize := do
  let cmdLen := Args.readCmdline (&mut cmdBuf)
  let useTestKeys := hasFlag (&cmdBuf) cmdLen (&"--test-keys")
  cli.testKeys := useTestKeys
  if useTestKeys then
    serverInitDefaultKeys (&mut hostSk) (&mut cli.hostPk) (&mut cli.expectedUserPk)
  try? serverInitListenPort (&cmdBuf) cmdLen (&mut cli.tcpMode) (&mut cli.listenPort)
  let rlen := try? serverInitRootPath (&cmdBuf) cmdLen (&mut cli.hasRoot) (&mut cli.rootPath)
  let kl := try? serverInitLoadKeys (&cmdBuf) cmdLen (&mut ks) (&mut hostSk) (&mut cli.hostPk)
    (&mut cli.expectedUserPk) useTestKeys
  cli.keysLoaded := kl
  if !kl then
    return err ()
  try? serverInitOpenRoot cli.hasRoot (&cli.rootPath) rlen (&mut rootFdOut)
  return ok rlen

/- Initialise `ServerRoot` from CLI arguments and OpenSSH key files. -/
set_option maxRecDepth 2048 in
public mp def serverInit (r : &mut ServerRoot) ensures
  ServerRoot.Inv r' ∧ (r'.phase = .init ∨ r'.phase = .rejected) ∧
  Trace.Always Args.ReadsFile events : Unit := do
  HandleTable.reset (&mut r.sftp.handles)
  Input.start (&mut r.pipe.io.inp) stdinFd
  CipherState.init (&mut r.pipe.cipher)
  PacketSec.init (&mut r.pipeSec)
  zeroizeSec32 (&mut r.sec.hostSk)
  let mut cli : ServerCliArgs :=
    ⟨false, 0, false, .replicate _ 0, false, false, .replicate _ 0, .replicate _ 0⟩
  let mut rootLen : usize := 0
  let mut initOk := true
  let mut rootFd : UInt64 := 0
  match serverInitFromArgs (&mut r.scratch.cmdBuf) (&mut r.scratch.keyScratch)
      (&mut r.sec.hostSk) (&mut cli) (&mut rootFd) with
  | ok rl =>
    rootLen := rl
    initOk := true
  | err _ => initOk := false
  let tcpModeByte : UInt8 := if cli.tcpMode then 1 else 0
  let hasRootByte : UInt8 := if cli.hasRoot then 1 else 0
  let keysMode : UInt8 := if !initOk || !cli.keysLoaded then 0 else if cli.testKeys then 2 else 1
  ServerConfig.init (&mut r.cfg) tcpModeByte cli.listenPort hasRootByte (&cli.rootPath)
    rootLen.toUInt64 keysMode (&cli.hostPk) (&cli.expectedUserPk)
  r.closed := false
  r.failed := false
  r.phase := .init
  r.pipe.outFd := stdoutFd
  r.listenFd := 0
  r.transport := ⟨.init, 0, 0⟩
  r.auth := ⟨.ready, 0, sessionAuthMaxAttempts, false⟩
  r.chan := Sftp.Channel.mk 0 0 0 sessionChannelInitWin 0 sessionChannelMaxPkt false false
  r.sftp.handleSlot := 0
  r.sftp.rootFd := rootFd
  r.sftp.rxLen := 0
  r.sftp.winConsumed := 0
  r.sftp.remoteEof := false
  r.sftp.remoteClose := false
  r.tr.vcLen := 0
  r.tr.vsLen := 0
  r.tr.icLen := 0
  r.tr.isLen := 0
  r.tr.strictKex := false
  r.tr.kexGuessOk := true
  r.pty.proc := ⟨false, 0, 0, false, ptyDefaultRows, ptyDefaultCols⟩
  r.pty.ptyCmdLen := 0
  r.pty.remoteEof := false
  r.pty.localEof := false
  r.pty.remoteClose := false
  if !initOk then
    r.phase := .rejected
    r.failed := true
    r.closed := true

end Millipede.Examples.Ssh.Server

mp unit
