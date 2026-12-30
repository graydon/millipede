module

public import Millipede.Examples.Ssh.ServerTypes

/-!
# SSH Server Channel Requests, PTY/Shell/Exec Spawn, and Multiplexing Loop

This module handles `SSH_MSG_CHANNEL_REQUEST` dispatch (`pty-req`, `subsystem`, `shell`, `exec`,
`env`, `window-change`, plus RFC 4254 §5.4 `CHANNEL_FAILURE` for unknown requests), PTY master
creation and `/bin/sh` child execution, poll-based socket/PTY I/O multiplexing with remote
channel ID addressing and local window replenishment, and clean child exit-status + EOF + CLOSE
teardown.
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

attribute [local grind =] Trace.always_append Trace.always_cons
attribute [local grind .] Trace.always_nil

/-- Numeric tag indicating an unrecognized `SSH_MSG_CHANNEL_REQUEST` type. -/
public abbrev reqKindUnknown : UInt8 :=
  0

/-- Wire length of `SSH_MSG_CHANNEL_REQUEST("exit-status", false, u32)` (25 bytes). -/
public abbrev exitStatusReqLen : usize :=
  25

/-- Decoded scalar fields of an incoming `SSH_MSG_CHANNEL_REQUEST`. This is data. -/
public structure DecodedChanReq where
  /-- Request kind tag (`reqKindUnknown` or `reqKindPtyReq`..`reqKindEnv`). -/
  kind : UInt8
  /-- Whether the peer requested a reply (`CHANNEL_SUCCESS`/`CHANNEL_FAILURE`). -/
  wantReply : Bool
  /-- Requested terminal width in columns. -/
  cols : UInt32
  /-- Requested terminal height in rows. -/
  rows : UInt32
  /-- Byte length of the first request string stored in `ptyCmd`. -/
  str1Len : UInt64
  deriving Data

/- Transition `ch` to active subsystem/shell phase and send `SSH_MSG_CHANNEL_SUCCESS` if
`wantReply`. -/
public mp def serverSendChannelSuccess (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (ch : &mut Sftp.Channel) (wantReply : Bool)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ pipe'.cipher.active = pipe.cipher.active ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → ch'.phase.toNat = 2) : Result Unit Unit := do
  let mut okFlag := false
  Sftp.Channel.acceptSftp (&mut ch) (&mut okFlag)
  if !okFlag then
    return err ()
  if wantReply then
    return sendChannelCtrlTo sshMsgChannelSuccess ch.remoteId (&mut pipe) (&mut psec)
  return ok ()

/- Encode and send `SSH_MSG_CHANNEL_REQUEST(remoteId, "exit-status", false, exitCode)`. -/
public mp def serverSendExitStatus (remoteId exitCode : UInt32) (pipe : &mut PacketPipe)
  (psec : &mut PacketSec) ensures pipe'.cipher.active = pipe.cipher.active ∧
  Trace.Always PreAuthFsSafe events : Result Unit Unit := do
  let mut buf : Arr UInt8 exitStatusReqLen := .replicate _ 0
  let mut w := buf.writer
  Codec.writeU8 (&mut w) Sftp.sshMsgChannelRequest
  Codec.writeBE4 (&mut w) remoteId.toUInt64
  Codec.writeLengthPrefixed (&mut w) (&"exit-status")
  Codec.writeU8 (&mut w) 0
  Codec.writeBE4 (&mut w) exitCode.toUInt64
  return sendPkt (&buf[0...<exitStatusReqLen]) (&mut pipe) (&mut psec)

/- Wait for peer's `SSH_MSG_CHANNEL_CLOSE` (skipping a preceding `CHANNEL_EOF` if any) so TCP
shuts down cleanly with FIN instead of RST. -/
private mp def serverDrainPeerClose (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  ensures pipe'.cipher.active = pipe.cipher.active ∧ Trace.Always PreAuthFsSafe events : Unit := do
  match recvAppPkt (&mut pipe) (&mut psec) with
  | err _ => return ()
  | ok n =>
    if n ≥ 1 && n ≤ sessionPayloadMax && pipe.io.pkt[0] != sshMsgChannelClose then
      match recvAppPkt (&mut pipe) (&mut psec) with
      | ok _ => return ()
      | err _ => return ()

/- Reap child process exit code via `tryWaitPid` when `childPid != 0`. -/
private mp def serverReapChildExitCode (childPid : UInt64)
  ensures Trace.Always PreAuthFsSafe events : UInt32 := do
  if childPid == 0 then
    return 0
  let mut waitSt : Arr UInt8 4 := .replicate _ 0
  match tryWaitPid childPid (&mut waitSt) 0 with
  | err _ => return 0
  | ok _ =>
    let sig := waitSt[0] &&& 0x7f
    if sig == 0 then
      return waitSt[1].toUInt32
    return (128 : UInt32) ||| sig.toUInt32

/- Send `"exit-status"`, optional `EOF`, `CLOSE`, and drain peer `CLOSE` on clean teardown
(when `!isFailure`). -/
private mp def serverSendShellTeardown (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId exitCode : UInt32) (isFailure localEof remoteClose : Bool)
  ensures pipe'.cipher.active = pipe.cipher.active ∧ Trace.Always PreAuthFsSafe events : Unit := do
  if isFailure then
    return ()
  match serverSendExitStatus remoteId exitCode (&mut pipe) (&mut psec) with
  | ok _ => let _ := 0
  | err _ => let _ := 0
  if !localEof then
    match sendChannelCtrlTo sshMsgChannelEof remoteId (&mut pipe) (&mut psec) with
    | ok _ => let _ := 0
    | err _ => let _ := 0
    match sendChannelCtrlTo sshMsgChannelClose remoteId (&mut pipe) (&mut psec) with
    | ok _ => let _ := 0
    | err _ => let _ := 0
    if !remoteClose then
      serverDrainPeerClose (&mut pipe) (&mut psec)
      return ()
    else
      return ()
  else
    match sendChannelCtrlTo sshMsgChannelClose remoteId (&mut pipe) (&mut psec) with
    | ok _ => let _ := 0
    | err _ => let _ := 0
    if !remoteClose then
      serverDrainPeerClose (&mut pipe) (&mut psec)
      return ()
    else
      return ()

/- Close PTY master descriptor if `ptyOpen` is true. -/
private mp def serverClosePtyMasterIf (ptyOpen : Bool) (ptyMasterFd : UInt64)
  ensures Trace.Always PreAuthFsSafe events : Unit := do
  if ptyOpen then
    closeQuietly ptyMasterFd
    return ()
  else
    return ()

/- Reap child process, send `"exit-status"` + `EOF` + `CLOSE` on `remoteId`, drain peer `CLOSE`,
close PTY master, and zeroize keys without mutating `ServerRoot`. -/
public mp def serverFinishShellCleanup (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (hostSk : &mut Arr (Secret UInt8) 32)
  (proc : &PtyProcState) (remoteId : UInt32) (isFailure localEof remoteClose : Bool)
  ensures pipe'.cipher.active = false ∧ Trace.Always PreAuthFsSafe events : Unit := do
  let exitCode := serverReapChildExitCode proc.childPid
  serverSendShellTeardown (&mut pipe) (&mut psec) remoteId exitCode isFailure localEof remoteClose
  serverClosePtyMasterIf proc.ptyOpen proc.ptyMasterFd
  PacketSec.zeroize (&mut psec)
  zeroizeSec32 (&mut hostSk)
  CipherState.zeroize (&mut pipe.cipher)

/- Close PTY master, reap child process, zeroize keys, and transition to `.closed` or `.rejected`. -/
public mp def serverFinishShell (r : &mut ServerRoot) (isFailure : Bool)
  requires ServerRoot.Inv r ∧ (isFailure = false → r.phase = .shellActive)
  ensures ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧
    (r'.phase = .closed ∨ r'.phase = .rejected) ∧
    Trace.Always PreAuthFsSafe events : Unit := do
  serverFinishShellCleanup (&mut r.pipe) (&mut r.pipeSec) (&mut r.sec.hostSk)
    (&r.pty.proc) r.chan.remoteId isFailure r.pty.localEof r.pty.remoteClose
  r.pty.proc.ptyOpen := false
  r.pty.proc.childPid := 0
  if !isFailure then
    r.pty.localEof := true
  if isFailure then
    r.phase := .rejected
    r.failed := true
  else
    r.phase := .closed
  r.closed := true

/- Open PTY master, fork/exec `/bin/sh` on slave PTY, and set master non-blocking. -/
public mp def serverSpawnPtyIo (ptsNameBuf : &mut Arr UInt8 32) (cmd : &[UInt8])
  (ptyRows ptyCols : UInt64) (mfdOut pidOut : &mut UInt64)
  ensures Trace.Always JailedFsOrPtyEvent events : Result Unit Unit := do
  match tryOpenPtyMaster (&mut ptsNameBuf) with
  | err _ => return err ()
  | ok mfd =>
    match tryForkExecPty mfd cmd ptyRows ptyCols with
    | err _ =>
      closeQuietly mfd
      return err ()
    | ok pid =>
      match tryNonblock mfd with
      | ok _ =>
        mfdOut := mfd
        pidOut := pid
        return ok ()
      | err _ =>
        mfdOut := mfd
        pidOut := pid
        return ok ()

/- Send `SSH_MSG_CHANNEL_SUCCESS` on `remoteId` if `wantReply`, then open PTY master and
fork/exec `/bin/sh`. -/
public mp def serverSpawnPtyReplyAndExec (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId : UInt32) (ptsNameBuf : &mut Arr UInt8 32) (cmd : &[UInt8])
  (ptyRows ptyCols : UInt64) (wantReply : Bool) (mfdOut pidOut : &mut UInt64)
  ensures pipe'.cipher.active = pipe.cipher.active ∧
    Trace.Always JailedFsOrPtyEvent events : Result Unit Unit := do
  if wantReply then
    match sendChannelCtrlTo sshMsgChannelSuccess remoteId (&mut pipe) (&mut psec) with
    | err _ => return err ()
    | ok _ =>
      return serverSpawnPtyIo (&mut ptsNameBuf) cmd ptyRows ptyCols (&mut mfdOut) (&mut pidOut)
  return serverSpawnPtyIo (&mut ptsNameBuf) cmd ptyRows ptyCols (&mut mfdOut) (&mut pidOut)

/- Spawn a PTY and `/bin/sh` (`shell` when `ptyCmdLen == 0`, or `/bin/sh -c <cmd>`) updating
`proc` directly. -/
public mp def serverTrySpawnPtyShell (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (chan : &mut Sftp.Channel) (ptsNameBuf : &mut Arr UInt8 32)
  (ptyCmd : &Arr UInt8 256) (ptyCmdLen : UInt64) (wantReply : Bool)
  (proc : &mut PtyProcState)
  requires Sftp.Channel.Wf chan ∧ chan.phase.toNat = 1 ∧ ptyCmdLen ≤ 255
  ensures Sftp.Channel.Wf chan' ∧ pipe'.cipher.active = pipe.cipher.active ∧
    Trace.Always JailedFsOrPtyEvent events ∧
    ((result = ok () → chan'.phase.toNat = 2) ∧
      (result ≠ ok () → proc'.ptyOpen = proc.ptyOpen)) : Result Unit Unit := do
  let mut okFlag := false
  Sftp.Channel.acceptSftp (&mut chan) (&mut okFlag)
  if !okFlag then
    return err ()
  let clen := ptyCmdLen.toUsize
  let mut mfd : UInt64 := 0
  let mut pid : UInt64 := 0
  try? serverSpawnPtyReplyAndExec (&mut pipe) (&mut psec) chan.remoteId (&mut ptsNameBuf)
    (&ptyCmd[0...<clen]) proc.ptyRows proc.ptyCols wantReply (&mut mfd) (&mut pid)
  proc.ptyMasterFd := mfd
  proc.childPid := pid
  proc.ptyOpen := true
  return ok ()

/- Parse generic RFC 4254 §5.4 `SSH_MSG_CHANNEL_REQUEST` header to extract `wantReply` for
unrecognized request types (e.g. `"auth-agent-req@openssh.com"`, `"eow@openssh.com"`). -/
private mp def decodeUnknownChannelReq (pkt : &[UInt8]) (wantReplyOut : &mut Bool)
  ensures True : Result Unit Unit := do
  if pkt.len < 10 || pkt[0] != Sftp.sshMsgChannelRequest then
    return err ()
  let s := &pkt[5...<pkt.len]
  let mut r := s.reader
  let typeLen64 := try? Codec.readBE4 (&mut r)
  if typeLen64 > 128 then
    return err ()
  let wrOff := 9 + typeLen64.toUsize
  if wrOff ≥ pkt.len then
    return err ()
  wantReplyOut := pkt[wrOff] != 0
  return ok ()

/- Decode one `SSH_MSG_CHANNEL_REQUEST` packet into `req`, storing its first string in `ptyCmd`
and terminal modes/secondary string in `modesBuf`. Unrecognized requests decode as
`reqKindUnknown` with their `wantReply` flag preserved. -/
public mp def serverDecodeChannelReq (pkt : &[UInt8])
  (ptyCmd : &mut Arr UInt8 256) (modesBuf : &mut Arr UInt8 512)
  (req : &mut DecodedChanReq)
  requires True
  ensures (result = ok () → req'.str1Len ≤ 256) : Result Unit Unit := do
  let mut reqR := pkt.reader
  match decodeChannelRequestExec (&mut reqR) (&mut ptyCmd[0...<256])
      (&mut modesBuf[0...<512]) with
  | ok d =>
    if d.str1Len > 256 then
      return err ()
    else
      req.kind := d.kind
      req.wantReply := d.wantReply
      req.cols := d.cols
      req.rows := d.rows
      req.str1Len := d.str1Len.toUInt64
      return ok ()
  | err _ =>
    let mut wr := false
    try? decodeUnknownChannelReq pkt (&mut wr)
    req.kind := reqKindUnknown
    req.wantReply := wr
    req.cols := 0
    req.rows := 0
    req.str1Len := 0
    return ok ()

/- Check whether `ptyCmd[0..<4]` equals `"sftp"`. -/
public mp def serverIsSftpSubsystem (ptyCmd : &Arr UInt8 256)
  requires True ensures True : Bool := do
  let sSlice := &ptyCmd[0...<sftpSubsysNameLen]
  let mut sr := sSlice.reader
  return Codec.readerEq (&mut sr) (&"sftp")

/-- Channel-request dispatch outcome invariant relating `code` (`0..3`) to channel phase and
PTY open flag. This is proof-only evidence. -/
@[expose, grind =]
public def ChannelReqOutcome (code : Nat) (chan : Sftp.Channel) (ptyOpen : Bool) : Prop :=
  if code = 0 then chan.phase.toNat = 1 ∧ ptyOpen = false
  else if code = 1 then chan.phase.toNat ≥ 2 ∧ ptyOpen = false
  else if code = 2 then chan.phase.toNat ≥ 2
  else ptyOpen = false

/-- Result-level channel-request dispatch outcome invariant for `serverChannelOpenInner`.
This is proof-only evidence. -/
@[expose, grind =]
public def ChannelReqResOutcome (res : Result Unit UInt8) (chan : Sftp.Channel)
    (ptyOpen : Bool) : Prop :=
  match res with
  | ok code => ChannelReqOutcome code.toNat chan ptyOpen
  | err _ => True

/-- Frame preserved across `.channelOpen` packet receive and decode.
This is proof-only evidence. -/
@[expose, grind =]
public def ChannelOpenRecvFrame (r r' : ServerRoot) : Prop :=
  r'.tr = r.tr ∧ r'.cfg = r.cfg ∧ r'.auth = r.auth ∧ r'.transport = r.transport ∧
  r'.phase = r.phase ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧
  r'.chan = r.chan ∧ r'.pty.proc.ptyOpen = r.pty.proc.ptyOpen ∧
  r'.pty.ptyCmdLen = r.pty.ptyCmdLen

/-- State frame preserved across `.channelOpen` request dispatch.
This is proof-only evidence. -/
@[expose, grind =]
public def ChannelOpenFrame (r r' : ServerRoot) : Prop :=
  r'.tr = r.tr ∧ r'.cfg = r.cfg ∧ r'.auth = r.auth ∧ r'.transport = r.transport ∧
  r'.phase = r.phase ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧
  r'.pty.ptyCmdLen ≤ 256 ∧ Sftp.Channel.Wf r'.chan

/- Handle a decoded `SSH_MSG_CHANNEL_REQUEST` using bundled `PacketPipe`, `PacketSec`,
`DecodedChanReq`, and `PtyProcState`. Returns `0` (stay `.channelOpen`), `1` (`.sftpReady`),
`2` (`.shellActive`), or `3` (reject). Unknown requests reply `CHANNEL_FAILURE` iff `wantReply`
and keep the channel open. -/
public mp def serverHandleChannelReqIo (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (chan : &mut Sftp.Channel) (ptsNameBuf : &mut Arr UInt8 32)
  (ptyCmd : &Arr UInt8 256) (req : &DecodedChanReq) (proc : &mut PtyProcState)
  requires Sftp.Channel.Wf chan ∧ chan.phase.toNat = 1 ∧ req.str1Len ≤ 256 ∧ proc.ptyOpen = false
  ensures Sftp.Channel.Wf chan' ∧ pipe'.cipher.active = pipe.cipher.active ∧
    Trace.Always JailedFsOrPtyEvent events ∧
    ChannelReqOutcome result chan' proc'.ptyOpen : UInt8 := do
  if req.kind == reqKindPtyReq then
    proc.hasPty := true
    proc.ptyCols := if req.cols == 0 then ptyDefaultCols else req.cols.toUInt64
    proc.ptyRows := if req.rows == 0 then ptyDefaultRows else req.rows.toUInt64
    if req.wantReply then
      match sendChannelCtrlTo sshMsgChannelSuccess chan.remoteId (&mut pipe) (&mut psec) with
      | err _ => return 3
      | ok _ => return 0
    else
      return 0
  else if req.kind == reqKindSubsystem then
    if req.str1Len != sftpSubsysNameLen then
      return 3
    else if !serverIsSftpSubsystem (&ptyCmd) then
      return 3
    else
      match serverSendChannelSuccess (&mut pipe) (&mut psec) (&mut chan) req.wantReply with
      | err _ => return 3
      | ok _ => return 1
  else if req.kind == reqKindShell then
    match serverTrySpawnPtyShell (&mut pipe) (&mut psec) (&mut chan) (&mut ptsNameBuf)
        (&ptyCmd) 0 req.wantReply (&mut proc) with
    | err _ => return 3
    | ok _ => return 2
  else if req.kind == reqKindExec then
    if req.str1Len == 0 || req.str1Len > 255 then
      return 3
    else
      match serverTrySpawnPtyShell (&mut pipe) (&mut psec) (&mut chan) (&mut ptsNameBuf)
          (&ptyCmd) req.str1Len req.wantReply (&mut proc) with
      | err _ => return 3
      | ok _ => return 2
  else if req.kind == reqKindEnv then
    if req.wantReply then
      match sendChannelCtrlTo sshMsgChannelSuccess chan.remoteId (&mut pipe) (&mut psec) with
      | err _ => return 3
      | ok _ => return 0
    else
      return 0
  else
    if req.wantReply then
      match sendChannelCtrlTo sshMsgChannelFailure chan.remoteId (&mut pipe) (&mut psec) with
      | err _ => return 3
      | ok _ => return 0
    else
      return 0

/- Receive and decode one `SSH_MSG_CHANNEL_REQUEST` in `.channelOpen` without touching `r.chan`. -/
public mp def serverRecvAndDecodeChannelReq (r : &mut ServerRoot) (req : &mut DecodedChanReq)
  requires ServerRoot.Inv r ∧ r.phase = .channelOpen ensures
  ChannelOpenRecvFrame r r' ∧
  Trace.Always PreAuthFsSafe events ∧
  (result = ok () → req'.str1Len ≤ 256) : Result Unit Unit := do
  let n := try? recvAppPkt (&mut r.pipe) (&mut r.pipeSec)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  try? serverDecodeChannelReq (&r.pipe.io.pkt[0...<n]) (&mut r.pty.ptyCmd)
    (&mut r.pty.modesBuf) (&mut req)
  if req.str1Len > 256 then
    return err ()
  return ok ()

/- Update `ptyCmdLen` when transitioning into `.shellActive`. -/
private mp def updatePtyCmdLen (ptyCmdLen : &mut usize) (kind : UInt8) (str1Len : UInt64)
  requires ptyCmdLen ≤ 256 ∧ str1Len ≤ 256
  ensures ptyCmdLen' ≤ 256 : Unit := do
  if kind == reqKindExec then
    ptyCmdLen := str1Len.toUsize
  else
    ptyCmdLen := 0

/- Receive and dispatch one `SSH_MSG_CHANNEL_REQUEST` in `.channelOpen`. -/
public mp def serverChannelOpenInner (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .channelOpen ensures
  ChannelOpenFrame r r' ∧
  Trace.Always JailedFsOrPtyEvent events ∧
  ChannelReqResOutcome result r'.chan r'.pty.proc.ptyOpen :
  Result Unit UInt8 := do
  let mut req : DecodedChanReq := ⟨0, false, 0, 0, 0⟩
  try? serverRecvAndDecodeChannelReq (&mut r) (&mut req)
  let next := serverHandleChannelReqIo (&mut r.pipe) (&mut r.pipeSec) (&mut r.chan)
    (&mut r.pty.ptsNameBuf) (&r.pty.ptyCmd) (&req) (&mut r.pty.proc)
  if next == 0 then
    return ok 0
  if next == 1 then
    return ok 1
  if next == 2 then
    updatePtyCmdLen (&mut r.pty.ptyCmdLen) req.kind req.str1Len
    return ok 2
  return ok 3

/- Handle an `SSH_MSG_CHANNEL_REQUEST` in `.channelOpen` (`"pty-req"`, `"sftp"`, `"shell"`,
`"exec"`, `"env"`, or unknown requests). -/
public mp def serverStepChannelOpen (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .channelOpen ensures
  ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧ Trace.Always JailedFsOrPtyEvent events ∧
  (r'.phase = .channelOpen ∨ r'.phase = .sftpReady ∨
    r'.phase = .shellActive ∨ r'.phase = .rejected) : Unit := do
  match serverChannelOpenInner (&mut r) with
  | err _ => serverFailReject (&mut r)
  | ok next =>
    if next == 0 then
      r.phase := .channelOpen
    else if next == 1 then
      r.phase := .sftpReady
    else if next == 2 then
      r.phase := .shellActive
    else
      serverFailReject (&mut r)

/- Write `shellInBuf[0...<dlen]` to `ptyMasterFd` when `ptyOpen` and `0 < dlen ≤ sessionPayloadMax`.
Returns `0` on success/no-op or `2` on write failure. -/
private mp def serverWritePtyData (ptyOpen : Bool) (ptyMasterFd : UInt64)
  (shellInBuf : &Arr UInt8 sessionPayloadMax) (dlen : usize)
  ensures Trace.Always PreAuthFsSafe events : UInt64 := do
  if dlen > 0 && dlen ≤ sessionPayloadMax && ptyOpen then
    if !Io.writeAll ptyMasterFd (&shellInBuf[0...<dlen]) then
      return 2
    else
      return 0
  else
    return 0

/- Resize the PTY master window, ignoring errors while preserving `PreAuthFsSafe`. -/
attribute [local grind =] Trace.Always PreAuthFsSafe in
private mp def serverSetPtyWinsize (ptyMasterFd rows cols : UInt64)
  ensures Trace.Always PreAuthFsSafe events : Unit := do
  match trySetWinsize ptyMasterFd rows cols with
  | ok _ => return ()
  | err _ => return ()

/- Process one decrypted SSH packet received during `.shellActive`.
Returns `ok 0` to continue, `ok 1` on `EOF`, `ok 2` on close, `ok 3` to send `CHANNEL_FAILURE`,
or `err ()` on protocol error. Writes received `CHANNEL_DATA` length to `dataLenOut` for window
replenishment. -/
public mp def serverHandleShellPacket (pkt : &[UInt8]) (ptyOpen : Bool) (ptyMasterFd : UInt64)
  (shellInBuf : &mut Arr UInt8 sessionPayloadMax) (bufA : &mut Arr UInt8 sessionBannerMax)
  (modesBuf : &mut Arr UInt8 512) (dataLenOut : &mut UInt32)
  requires 1 ≤ pkt.len ∧ pkt.len ≤ sessionPayloadMax
  ensures Trace.Always PreAuthFsSafe events : Result Unit UInt64 := do
  dataLenOut := 0
  let msg := pkt[0]
  if msg == sshMsgChannelData then
    match parseChannelDataSlice pkt sessionPayloadMax (&mut shellInBuf[0...<sessionPayloadMax]) with
    | err _ =>
      return err ()
    | ok dlen =>
      dataLenOut := dlen.toUInt32
      let code := serverWritePtyData ptyOpen ptyMasterFd (&shellInBuf) dlen
      return ok code
  else if msg == Sftp.sshMsgChannelRequest then
    let mut reqR := pkt.reader
    match decodeChannelRequestExec (&mut reqR) (&mut bufA[0...<sessionBannerMax])
        (&mut modesBuf[0...<512]) with
    | ok d =>
      if d.kind == reqKindWindowChange && ptyOpen then
        let rows := if d.rows == 0 then ptyDefaultRows else d.rows.toUInt64
        let cols := if d.cols == 0 then ptyDefaultCols else d.cols.toUInt64
        serverSetPtyWinsize ptyMasterFd rows cols
        return ok 0
      else if d.wantReply then
        return ok 3
      else
        return ok 0
    | err _ =>
      let mut wr := false
      match decodeUnknownChannelReq pkt (&mut wr) with
      | ok _ =>
        if wr then
          return ok 3
        else
          return ok 0
      | err _ =>
        return ok 0
  else if msg == sshMsgChannelEof then
    return ok 1
  else if msg == sshMsgChannelClose then
    return ok 2
  else
    return ok 0

/- Handle `revPty` readiness during `serverStepShellPoll`. -/
public mp def serverPollReadPty (r : &mut ServerRoot) (revPty : UInt64) (doneOut : &mut Bool)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive
  ensures ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧ r'.phase = r.phase ∧
    Trace.Always PreAuthFsSafe events : Unit := do
  if !doneOut && (revPty &&& (pollIn ||| pollHup)) != 0 then
    let n := fdRead r.pty.proc.ptyMasterFd (&mut r.pty.shellInBuf[0...<1024])
    if n > 0 && n ≤ 1024 then
      let dlen := n.toUsize
      let plen := buildChannelDataTo r.chan.remoteId (&r.pty.shellInBuf[0...<dlen])
        (&mut r.pty.shellOutBuf[0...<sessionPayloadMax])
      if plen ≥ 1 && plen ≤ sessionPayloadMax then
        match sendPkt (&r.pty.shellOutBuf[0...<plen]) (&mut r.pipe) (&mut r.pipeSec) with
        | err _ => doneOut := true
        | ok _ => let _ := 0
    else if n == 0 || (n < 0 && n != errAgain) then
      doneOut := true
    else if (revPty &&& (pollHup ||| pollErr)) != 0 then
      doneOut := true
  else if !doneOut && (revPty &&& pollErr) != 0 then
    doneOut := true

/- Replenish remote channel window when `dataLen > 0`, marking `doneOut` on send error. -/
private mp def serverMaybeWindowAdjust (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId dataLen : UInt32) (doneOut : &mut Bool)
  ensures pipe'.cipher.active = pipe.cipher.active ∧ pipe'.cipher.epoch = pipe.cipher.epoch ∧
    Trace.Always PreAuthFsSafe events : Unit := do
  if dataLen > 0 then
    match sendWindowAdjust remoteId dataLen (&mut pipe) (&mut psec) with
    | ok _ => return ()
    | err _ =>
      doneOut := true
      return ()
  else
    return ()

/- Apply a shell packet return code (`1` = EOF, `2` = close, `3` = send `CHANNEL_FAILURE`). -/
private mp def serverApplyShellCode (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId : UInt32) (code : UInt64) (remoteEof remoteClose doneOut : &mut Bool)
  ensures pipe'.cipher.active = pipe.cipher.active ∧ pipe'.cipher.epoch = pipe.cipher.epoch ∧
    Trace.Always PreAuthFsSafe events : Unit := do
  if code == 1 then
    remoteEof := true
    return ()
  else if code == 2 then
    remoteClose := true
    doneOut := true
    return ()
  else if code == 3 then
    match sendChannelCtrlTo sshMsgChannelFailure remoteId (&mut pipe) (&mut psec) with
    | ok _ => return ()
    | err _ =>
      doneOut := true
      return ()
  else
    return ()

/- Receive and process one SSH packet during `.shellActive` without mutating `ServerRoot`. -/
private mp def serverDrainOnePkt (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (remoteId : UInt32) (ptyOpen : Bool) (ptyMasterFd : UInt64)
  (shellInBuf : &mut Arr UInt8 sessionPayloadMax)
  (bufA : &mut Arr UInt8 256) (modesBuf : &mut Arr UInt8 512)
  (remoteEof remoteClose doneOut failOut : &mut Bool)
  ensures pipe'.cipher.active = pipe.cipher.active ∧ pipe'.cipher.epoch = pipe.cipher.epoch ∧
    Trace.Always PreAuthFsSafe events : Unit := do
  match recvAppPkt (&mut pipe) (&mut psec) with
  | err _ =>
    doneOut := true
    return ()
  | ok n =>
    if n < 1 || n > sessionPayloadMax then
      doneOut := true
      failOut := true
      return ()
    else
      let mut dataLen : UInt32 := 0
      match serverHandleShellPacket (&pipe.io.pkt[0...<n]) ptyOpen ptyMasterFd
          (&mut shellInBuf) (&mut bufA) (&mut modesBuf) (&mut dataLen) with
      | err _ =>
        doneOut := true
        failOut := true
        return ()
      | ok code =>
        serverMaybeWindowAdjust (&mut pipe) (&mut psec) remoteId dataLen (&mut doneOut)
        serverApplyShellCode (&mut pipe) (&mut psec) remoteId code (&mut remoteEof)
          (&mut remoteClose) (&mut doneOut)
        return ()

/- Receive and process one SSH packet during `.shellActive` (shared by poll & drain). -/
public mp def serverStepShellDrain (r : &mut ServerRoot)
  (doneOut failOut : &mut Bool)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive
  ensures ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧ r'.phase = r.phase ∧
    Trace.Always PreAuthFsSafe events : Unit := do
  serverDrainOnePkt (&mut r.pipe) (&mut r.pipeSec) r.chan.remoteId r.pty.proc.ptyOpen
    r.pty.proc.ptyMasterFd (&mut r.pty.shellInBuf) (&mut r.scratch.bufA)
    (&mut r.pty.modesBuf) (&mut r.pty.remoteEof) (&mut r.pty.remoteClose)
    (&mut doneOut) (&mut failOut)

/- Handle `revSock` readiness during `serverStepShellPoll`. -/
public mp def serverPollReadSock (r : &mut ServerRoot)
  (revSock : UInt64) (doneOut failOut : &mut Bool)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive
  ensures ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧ r'.phase = r.phase ∧
    Trace.Always PreAuthFsSafe events : Unit := do
  if !doneOut && (revSock &&& pollIn) != 0 then
    serverStepShellDrain (&mut r) (&mut doneOut) (&mut failOut)
  else if !doneOut && (revSock &&& (pollHup ||| pollErr)) != 0 then
    doneOut := true

/- Poll two descriptors, returning `true` on success or `false` on error. -/
public mp def serverPollTwoOk (fd0 ev0 fd1 ev1 timeout : UInt64) (rev0 rev1 : &mut UInt64)
  ensures Trace.Always PreAuthFsSafe events : Bool := do
  match pollTwo fd0 ev0 fd1 ev1 timeout (&mut rev0) (&mut rev1) with
  | ok _ => return true
  | err _ => return false

/- One `pollTwo` iteration between encrypted SSH TCP socket and PTY master fd. -/
public mp def serverStepShellPoll (r : &mut ServerRoot)
  (doneOut failOut : &mut Bool)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive
  ensures ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧ r'.phase = r.phase ∧
    Trace.Always PreAuthFsSafe events : Unit := do
  let mut done := false
  let mut fail := false
  let mut revSock : UInt64 := 0
  let mut revPty : UInt64 := 0
  if !serverPollTwoOk r.pipe.io.inp.fd pollIn r.pty.proc.ptyMasterFd pollIn pollTimeoutMs
      (&mut revSock) (&mut revPty) then
    done := true
  serverPollReadPty (&mut r) revPty (&mut done)
  serverPollReadSock (&mut r) revSock (&mut done) (&mut fail)
  doneOut := done
  failOut := fail

/- Drain one buffered SSH packet during `.shellActive` and finish if `done`. -/
public mp def serverStepShellDrainAndFinish (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive ensures
  ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧ Trace.Always PreAuthFsSafe events ∧
  (r'.phase = .shellActive ∨ r'.phase = .closed ∨ r'.phase = .rejected) : Unit := do
  let mut done := false
  let mut fail := false
  serverStepShellDrain (&mut r) (&mut done) (&mut fail)
  if done then
    serverFinishShell (&mut r) fail

/- Poll socket and PTY during `.shellActive` and finish if `done`. -/
public mp def serverStepShellPollAndFinish (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive ensures
  ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧ Trace.Always PreAuthFsSafe events ∧
  (r'.phase = .shellActive ∨ r'.phase = .closed ∨ r'.phase = .rejected) : Unit := do
  let mut done := false
  let mut fail := false
  serverStepShellPoll (&mut r) (&mut done) (&mut fail)
  if done then
    serverFinishShell (&mut r) fail

/- Poll-based multiplexing step between encrypted SSH TCP socket and PTY master fd. -/
public mp def serverStepShell (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive ensures
  ServerRoot.Inv r' ∧ r'.cfg = r.cfg ∧ Trace.Always PreAuthFsSafe events ∧
  (r'.phase = .shellActive ∨ r'.phase = .closed ∨ r'.phase = .rejected) : Unit := do
  if !r.pty.proc.ptyOpen then
    serverFinishShell (&mut r) true
  else if r.pipe.io.inp.pos < r.pipe.io.inp.len then
    serverStepShellDrainAndFinish (&mut r)
  else
    serverStepShellPollAndFinish (&mut r)

end Millipede.Examples.Ssh.Server

mp unit
