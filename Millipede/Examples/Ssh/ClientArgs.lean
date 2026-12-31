module

public import Millipede.Examples.Ssh.ClientTypes

/-!
# SSH Client CLI Argument Parsing, Key Loading, and Reactor Initialization

This module handles command-line argument parsing (`--connect`, `--user`, `--key`, `--host-pub`,
`--test-keys`, `--path`, `--bad-path`, `--shell`, `--exec`), OpenSSH Ed25519 key loading via
`KeyFileScratch`, TCP socket connect (`clientInitTcpConnect`), and `clientInit`.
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

/-- Parsed client CLI options collected during `clientInit`. This is data. -/
public structure ClientCliArgs where
  /-- Whether `--connect` enabled TCP mode. -/
  tcpMode : Bool
  /-- Parsed TCP connect port when `tcpMode` is true. -/
  connectPort : UInt64
  /-- SFTP test mode (`0` = default, `1` = `--path`, `2` = `--bad-path`). -/
  testMode : UInt64
  /-- SFTP test path bytes. -/
  testPath : Arr UInt8 256
  /-- Session mode (`0` = SFTP, `1` = `--shell`, `2` = `--exec`). -/
  sessionMode : UInt64
  /-- Command bytes for `--exec`. -/
  execCmd : Arr UInt8 256
  /-- Length of `execCmd` (at most 255). -/
  execCmdLen : UInt64
  /-- SSH username bytes for `SSH_MSG_USERAUTH_REQUEST`, defaulting to `"alice"`. -/
  userName : Arr UInt8 64
  /-- Byte length of `userName`, from 1 to 64. -/
  userNameLen : UInt64
  /-- Whether valid keys (`--key`/`--host-pub` or `--test-keys`) were loaded. -/
  keysLoaded : Bool
  /-- Whether `--test-keys` was passed on the command line. -/
  testKeys : Bool
  deriving Data

attribute [local grind =] Args.ReadsFile Trace.always_append Trace.always_cons
attribute [local grind .] Trace.always_nil

/- Load client OpenSSH private key from `--key` CLI flag; returns `ok true` if loaded, `ok false`
if absent. -/
set_option maxRecDepth 2048 in
public mp def clientInitUserKey (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (ks : &mut KeyFileScratch) (userSk : &mut Arr (Secret UInt8) 32)
  (userPk : &mut Arr UInt8 32) requires cmdLen ≤ 4096 ensures
  Trace.Always Args.ReadsFile events : Result Unit Bool := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--key") (&mut valBuf) with
  | ok klen =>
    if klen ≤ 255 then
      try? loadOpenSshKeySec (&valBuf[0...<klen]) (&mut ks) (&mut userSk) (&mut userPk)
      return ok true
    else
      return err ()
  | err _ =>
    return ok false

/- Load expected server host public key from `--host-pub` CLI flag; returns `ok true` if loaded,
`ok false` if absent. -/
set_option maxRecDepth 2048 in
public mp def clientInitHostPub (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (ks : &mut KeyFileScratch) (expectedHostPk : &mut Arr UInt8 32)
  requires cmdLen ≤ 4096 ensures Trace.Always Args.ReadsFile events : Result Unit Bool := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--host-pub") (&mut valBuf) with
  | ok hlen =>
    if hlen ≤ 255 then
      try? loadAuthorizedEd25519Key (&valBuf[0...<hlen]) (&mut ks.raw) (&mut expectedHostPk)
      return ok true
    else
      return err ()
  | err _ =>
    return ok false

/- Load client OpenSSH key and host public key from CLI flags; returns `ok true` if both loaded. -/
public mp def clientInitLoadKeys (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (ks : &mut KeyFileScratch) (userSk : &mut Arr (Secret UInt8) 32)
  (userPk expectedHostPk : &mut Arr UInt8 32)
  requires cmdLen ≤ 4096 ensures Trace.Always Args.ReadsFile events : Result Unit Bool := do
  let hasUser := try? clientInitUserKey (&cmdBuf) cmdLen (&mut ks) (&mut userSk) (&mut userPk)
  let hasHost := try? clientInitHostPub (&cmdBuf) cmdLen (&mut ks) (&mut expectedHostPk)
  return ok (hasUser && hasHost)

/- Parse `--connect` port from `cmdBuf`. -/
set_option maxRecDepth 2048 in
public mp def clientInitConnectPort (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (tcpMode : &mut Bool) (connectPort : &mut UInt64)
  requires cmdLen ≤ 4096 ensures True : Result Unit Unit := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--connect") (&mut valBuf) with
  | ok plen =>
    if plen ≤ 255 then
      match parsePortArg (&valBuf[0...<plen]) with
      | ok port =>
        tcpMode := true
        connectPort := port
        return ok ()
      | err _ =>
        return err ()
    else
      return err ()
  | err _ =>
    return ok ()

/- Parse `--bad-path` or `--path` from `cmdBuf`, returning the path length. -/
public mp def clientInitTestPath (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (testMode : &mut UInt64) (testPath : &mut Arr UInt8 256)
  requires cmdLen ≤ 4096 ensures ∀ l, result = ok l → l ≤ 255 : Result Unit usize := do
  match findFlagValue (&cmdBuf) cmdLen (&"--bad-path") (&mut testPath) with
  | ok tlen =>
    if tlen ≤ 255 then
      testMode := 2
      return ok tlen
    else
      return err ()
  | err _ =>
    match findFlagValue (&cmdBuf) cmdLen (&"--path") (&mut testPath) with
    | ok tlen =>
      if tlen ≤ 255 then
        testMode := 1
        return ok tlen
      else
        return err ()
    | err _ =>
      return ok 0

/- Parse `--shell` or `--exec <cmd>` from `cmdBuf`, returning `execCmdLen`. -/
public mp def clientInitSessionMode (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (sessionMode : &mut UInt64) (execCmd : &mut Arr UInt8 256)
  requires cmdLen ≤ 4096 ensures ∀ l, result = ok l → l ≤ 255 : Result Unit usize := do
  if hasFlag (&cmdBuf) cmdLen (&"--shell") then
    sessionMode := 1
    return ok 0
  match findFlagValue (&cmdBuf) cmdLen (&"--exec") (&mut execCmd) with
  | ok clen =>
    if clen ≥ 1 && clen ≤ 255 then
      sessionMode := 2
      return ok clen
    else
      return err ()
  | err _ =>
    sessionMode := 0
    return ok 0

/- Derive deterministic test keys (only used when `--test-keys` is passed). -/
public mp def clientInitDefaultKeys (expectedHostPk : &mut Arr UInt8 32)
  (userSk : &mut Arr (Secret UInt8) 32) (userPk : &mut Arr UInt8 32)
  ensures True : Unit := do
  let mut hostSkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  fillSecretKey32 testHostKeyByte (&mut hostSkSec)
  let mut hostPkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  Ed25519.edDerivePk (&mut hostPkSec) (&hostSkSec)
  releaseArr32 (&hostPkSec) (&mut expectedHostPk)
  zeroizeSec32 (&mut hostSkSec)
  fillSecretKey32 authKeyByte (&mut userSk)
  let mut userPkSec : Arr (Secret UInt8) 32 := .replicate _ 0
  Ed25519.edDerivePk (&mut userPkSec) (&userSk)
  releaseArr32 (&userPkSec) (&mut userPk)

/- Parse optional `--user <name>` from `cmdBuf` (`1..64` bytes), defaulting to `"alice"`. -/
set_option maxRecDepth 2048 in
private mp def clientInitUserName (cmdBuf : &Arr UInt8 4096) (cmdLen : usize)
  (userName : &mut Arr UInt8 64)
  requires cmdLen ≤ 4096 ensures ∀ l, result = ok l → 1 ≤ l ∧ l ≤ 64 : Result Unit usize := do
  let mut valBuf : Arr UInt8 256 := .replicate _ 0
  match findFlagValue (&cmdBuf) cmdLen (&"--user") (&mut valBuf) with
  | ok ulen =>
    if ulen < 1 || ulen > 64 then
      return err ()
    for i in 0...<64 do
      if i < ulen then
        userName[i] := valBuf[i]
      else
        userName[i] := 0
    return ok ulen
  | err _ =>
    let mut w := userName.writer
    Codec.writeBytes (&mut w) (&"alice")
    return ok 5

/-- Bounds on CLI string lengths produced by `clientInitFromArgs`. -/
@[expose, grind =]
public def ClientCliArgsWf (cli : ClientCliArgs) : Prop :=
  cli.execCmdLen.toNat ≤ 255 ∧ 1 ≤ cli.userNameLen.toNat ∧ cli.userNameLen.toNat ≤ 64

/- Parse CLI args and load OpenSSH client key / host public key (or `--test-keys`) into `cli`,
returning `testPathLen`. -/
public mp def clientInitFromArgs (cmdBuf : &mut Arr UInt8 4096)
  (ks : &mut KeyFileScratch) (userSk : &mut Arr (Secret UInt8) 32)
  (userPk expectedHostPk : &mut Arr UInt8 32) (cli : &mut ClientCliArgs)
  ensures (∀ l, result = ok l → l ≤ 255) ∧ ClientCliArgsWf cli' ∧
    Trace.Always Args.ReadsFile events : Result Unit usize := do
  let cmdLen := Args.readCmdline (&mut cmdBuf)
  cli.execCmdLen := 0
  cli.userNameLen := 5
  cli.keysLoaded := false
  let useTestKeys := hasFlag (&cmdBuf) cmdLen (&"--test-keys")
  cli.testKeys := useTestKeys
  try? clientInitConnectPort (&cmdBuf) cmdLen (&mut cli.tcpMode) (&mut cli.connectPort)
  let tlen := try? clientInitTestPath (&cmdBuf) cmdLen (&mut cli.testMode) (&mut cli.testPath)
  let clen := try? clientInitSessionMode (&cmdBuf) cmdLen (&mut cli.sessionMode) (&mut cli.execCmd)
  cli.execCmdLen := clen.toUInt64
  let ulen := try? clientInitUserName (&cmdBuf) cmdLen (&mut cli.userName)
  cli.userNameLen := ulen.toUInt64
  if useTestKeys then
    clientInitDefaultKeys (&mut expectedHostPk) (&mut userSk) (&mut userPk)
    cli.keysLoaded := true
    return ok tlen
  else
    match clientInitLoadKeys (&cmdBuf) cmdLen (&mut ks) (&mut userSk) (&mut userPk)
        (&mut expectedHostPk) with
    | err _ =>
      return err ()
    | ok loaded =>
      cli.keysLoaded := loaded
      return ok tlen

/- Connect TCP socket to `127.0.0.1:<r.cfg.connectPort>` when TCP mode is active. -/
public mp def clientInitTcpConnect (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .init ensures
  ClientRoot.Inv r' ∧ ClientFrame r r' ∧ Trace.Always IsSyscallEvent events :
  Result Unit Unit := do
  if !r.cfg.tcpMode || r.pipe.outFd != stdoutFd then
    return ok ()
  if r.cfg.connectPort < 1 || r.cfg.connectPort ≥ 65536 then
    return err ()
  match tcpConnect 127 0 0 1 r.cfg.connectPort with
  | err _ => return err ()
  | ok cfd =>
    Input.start (&mut r.pipe.io.inp) cfd
    r.pipe.outFd := cfd
    return ok ()

/- Initialise `ClientRoot` from CLI arguments and OpenSSH key files. -/
set_option maxRecDepth 2048 in
public mp def clientInit (r : &mut ClientRoot) ensures
  ClientRoot.Inv r' ∧ r'.phase = .init ∧ r'.closed = false ∧
    Trace.Always Args.ReadsFile events : Unit := do
  Input.start (&mut r.pipe.io.inp) stdinFd
  CipherState.init (&mut r.pipe.cipher)
  zeroizeSec32 (&mut r.sec.userSk)
  PacketSec.init (&mut r.pipeSec)
  let mut cli : ClientCliArgs :=
    ⟨false, 0, 0, .replicate _ 0, 0, .replicate _ 0, 0, .replicate _ 0, 5, false, false⟩
  let mut testPathLen : usize := 0
  let mut initOk := true
  match clientInitFromArgs (&mut r.scratch.cmdBuf) (&mut r.scratch.keyScratch)
      (&mut r.sec.userSk) (&mut r.tr.userPk) (&mut r.tr.expectedHostPk) (&mut cli) with
  | ok tl =>
    testPathLen := tl
    initOk := true
  | err _ => initOk := false
  let keysMode : UInt8 := if !initOk || !cli.keysLoaded then 0 else if cli.testKeys then 2 else 1
  if !initOk then
    cli.tcpMode := true
    cli.connectPort := 0
  ClientConfig.init (&mut r.cfg) cli.tcpMode cli.connectPort cli.testMode (&cli.testPath)
    testPathLen.toUInt64 cli.sessionMode (&cli.execCmd) cli.execCmdLen
    (&cli.userName) cli.userNameLen keysMode
  r.closed := false
  r.failed := false
  r.phase := .init
  r.pipe.outFd := stdoutFd
  r.transport := ⟨.init, 0, 0⟩
  r.chan := Sftp.Channel.mk 0 0 0 sessionChannelInitWin 0 sessionChannelMaxPkt false false
  r.handleSlot := 0
  r.tr.vcLen := 0
  r.tr.vsLen := 0
  r.tr.icLen := 0
  r.tr.isLen := 0
  r.tr.strictKex := false
  r.tr.kexGuessOk := true
  r.pty.ttyRawActive := false
  r.pty.localEofSent := false

end Millipede.Examples.Ssh.Client

mp unit
