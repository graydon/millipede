module

public import Millipede.Examples.Ssh.ServerTypes

/-!
# SSH Server Channel Requests, PTY/Shell/Exec Spawn, and Multiplexing Loop

This module handles `SSH_MSG_CHANNEL_REQUEST` dispatch (`pty-req`, `subsystem`, `shell`, `exec`,
`env`, `window-change`), PTY master creation and `/bin/sh` child execution, poll-based socket/PTY
I/O multiplexing, and clean shell teardown.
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

/-- Decoded scalar fields of an incoming `SSH_MSG_CHANNEL_REQUEST`. This is data. -/
public structure DecodedChanReq where
  /-- Request kind tag (`reqKindPtyReq`, `reqKindSubsystem`, `reqKindShell`, `reqKindExec`, `reqKindEnv`). -/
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

/- Transition `ch` to active subsystem/shell phase and send `SSH_MSG_CHANNEL_SUCCESS`. -/
public mp def serverSendChannelSuccess (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (ch : &mut Sftp.Channel)
  requires Sftp.Channel.Wf ch ensures
  Sftp.Channel.Wf ch' ∧ pipe'.cipher.active = pipe.cipher.active ∧
  (result = ok () → ch'.phase.toNat = 2) : Result Unit Unit := do
  let mut okFlag := false
  Sftp.Channel.acceptSftp (&mut ch) (&mut okFlag)
  if !okFlag then
    return err ()
  return sendChannelCtrl sshMsgChannelSuccess (&mut pipe) (&mut psec)

/- Close PTY master, reap child process, and zeroize keys without mutating `ServerRoot`. -/
public mp def serverFinishShellCleanup (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (hostSk : &mut Arr (Secret UInt8) 32)
  (proc : &PtyProcState) (isFailure localEof : Bool)
  ensures pipe'.cipher.active = false : Unit := do
  if !isFailure then
    if !localEof then
      match sendChannelCtrl sshMsgChannelEof (&mut pipe) (&mut psec) with
      | ok _ => let _ := 0
      | err _ => let _ := 0
    match sendChannelCtrl sshMsgChannelClose (&mut pipe) (&mut psec) with
    | ok _ => let _ := 0
    | err _ => let _ := 0
  if proc.ptyOpen then
    closeQuietly proc.ptyMasterFd
  if proc.childPid != 0 then
    let mut waitSt : Arr UInt8 4 := .replicate _ 0
    match tryWaitPid proc.childPid (&mut waitSt) 0 with
    | ok _ => let _ := 0
    | err _ => let _ := 0
  PacketSec.zeroize (&mut psec)
  zeroizeSec32 (&mut hostSk)
  CipherState.zeroize (&mut pipe.cipher)

/- Close PTY master, reap child process, zeroize keys, and transition to `.closed` or `.rejected`. -/
public mp def serverFinishShell (r : &mut ServerRoot) (isFailure : Bool)
  requires ServerRoot.Inv r ∧ (isFailure = false → r.phase = .shellActive)
  ensures ServerRoot.Inv r' : Unit := do
  serverFinishShellCleanup (&mut r.pipe) (&mut r.pipeSec) (&mut r.sec.hostSk)
    (&r.pty.proc) isFailure r.pty.localEof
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
  (ptyRows ptyCols : UInt64) (mfdOut pidOut : &mut UInt64) ensures True : Result Unit Unit := do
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

/- Send `SSH_MSG_CHANNEL_SUCCESS` if `wantReply`, then open PTY master and fork/exec `/bin/sh`. -/
public mp def serverSpawnPtyReplyAndExec (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (ptsNameBuf : &mut Arr UInt8 32) (cmd : &[UInt8])
  (ptyRows ptyCols : UInt64) (wantReply : Bool) (mfdOut pidOut : &mut UInt64)
  ensures pipe'.cipher.active = pipe.cipher.active : Result Unit Unit := do
  if wantReply then
    match sendChannelCtrl sshMsgChannelSuccess (&mut pipe) (&mut psec) with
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
    (result = ok () → chan'.phase.toNat = 2) ∧
    (result ≠ ok () → proc'.ptyOpen = proc.ptyOpen) : Result Unit Unit := do
  let mut okFlag := false
  Sftp.Channel.acceptSftp (&mut chan) (&mut okFlag)
  if !okFlag then
    return err ()
  let clen := ptyCmdLen.toUsize
  let mut mfd : UInt64 := 0
  let mut pid : UInt64 := 0
  try? serverSpawnPtyReplyAndExec (&mut pipe) (&mut psec) (&mut ptsNameBuf)
    (&ptyCmd[0...<clen]) proc.ptyRows proc.ptyCols wantReply (&mut mfd) (&mut pid)
  proc.ptyMasterFd := mfd
  proc.childPid := pid
  proc.ptyOpen := true
  return ok ()

/- Decode one `SSH_MSG_CHANNEL_REQUEST` packet into `req`, storing its first string in `ptyCmd`. -/
public mp def serverDecodeChannelReq (pkt : &[UInt8])
  (ptyCmd : &mut Arr UInt8 256) (bufB : &mut Arr UInt8 sessionBannerMax)
  (req : &mut DecodedChanReq)
  requires True
  ensures (result = ok () → req'.str1Len ≤ 256) : Result Unit Unit := do
  let mut reqR := pkt.reader
  match decodeChannelRequestExec (&mut reqR) (&mut ptyCmd[0...<256])
      (&mut bufB[0...<sessionBannerMax]) with
  | err _ =>
    return err ()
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

/- Check whether `ptyCmd[0..<4]` equals `"sftp"`. -/
public mp def serverIsSftpSubsystem (ptyCmd : &Arr UInt8 256)
  requires True ensures True : Bool := do
  let sSlice := &ptyCmd[0...<sftpSubsysNameLen]
  let mut sr := sSlice.reader
  return Codec.readerEq (&mut sr) (&"sftp")

/- Handle a decoded `SSH_MSG_CHANNEL_REQUEST` using bundled `PacketPipe`, `PacketSec`,
`DecodedChanReq`, and `PtyProcState`. Returns `0` (stay `.channelOpen`), `1` (`.sftpReady`),
`2` (`.shellActive`), or `3` (reject). -/
public mp def serverHandleChannelReqIo (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (chan : &mut Sftp.Channel) (ptsNameBuf : &mut Arr UInt8 32)
  (ptyCmd : &Arr UInt8 256) (req : &DecodedChanReq) (proc : &mut PtyProcState)
  requires Sftp.Channel.Wf chan ∧ chan.phase.toNat = 1 ∧ req.str1Len ≤ 256 ∧ proc.ptyOpen = false
  ensures Sftp.Channel.Wf chan' ∧ pipe'.cipher.active = pipe.cipher.active ∧
    (result = 0 → chan'.phase.toNat = 1 ∧ proc'.ptyOpen = false) ∧
    (result = 1 → chan'.phase.toNat ≥ 2 ∧ proc'.ptyOpen = false) ∧
    (result = 2 → chan'.phase.toNat ≥ 2) ∧
    (result ≠ 2 → proc'.ptyOpen = false) : UInt8 := do
  if req.kind == reqKindPtyReq then
    proc.hasPty := true
    proc.ptyCols := if req.cols == 0 then ptyDefaultCols else req.cols.toUInt64
    proc.ptyRows := if req.rows == 0 then ptyDefaultRows else req.rows.toUInt64
    if req.wantReply then
      match sendChannelCtrl sshMsgChannelSuccess (&mut pipe) (&mut psec) with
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
      match serverSendChannelSuccess (&mut pipe) (&mut psec) (&mut chan) with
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
      match sendChannelCtrl sshMsgChannelSuccess (&mut pipe) (&mut psec) with
      | err _ => return 3
      | ok _ => return 0
    else
      return 0
  else
    return 3

/- Receive and decode one `SSH_MSG_CHANNEL_REQUEST` in `.channelOpen` without touching `r.chan`. -/
public mp def serverRecvAndDecodeChannelReq (r : &mut ServerRoot) (req : &mut DecodedChanReq)
  requires ServerRoot.Inv r ∧ r.phase = .channelOpen ensures
  r'.tr = r.tr ∧ r'.cfg = r.cfg ∧ r'.auth = r.auth ∧ r'.transport = r.transport ∧
  r'.phase = r.phase ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧ r'.chan = r.chan ∧
  r'.pty.proc.ptyOpen = r.pty.proc.ptyOpen ∧ r'.pty.ptyCmdLen = r.pty.ptyCmdLen ∧
  (result = ok () → req'.str1Len ≤ 256) : Result Unit Unit := do
  let n := try? recvPkt (&mut r.pipe) (&mut r.pipeSec)
  if n < 1 || n > sessionPayloadMax then
    return err ()
  try? serverDecodeChannelReq (&r.pipe.io.pkt[0...<n]) (&mut r.pty.ptyCmd)
    (&mut r.scratch.bufB) (&mut req)
  if req.str1Len > 256 then
    return err ()
  return ok ()

/- Receive and dispatch one `SSH_MSG_CHANNEL_REQUEST` in `.channelOpen`. -/
public mp def serverChannelOpenInner (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .channelOpen ensures
  r'.tr = r.tr ∧ r'.cfg = r.cfg ∧ r'.auth = r.auth ∧ r'.transport = r.transport ∧
  r'.phase = r.phase ∧ r'.pipe.cipher.active = r.pipe.cipher.active ∧ r'.pty.ptyCmdLen ≤ 256 ∧
  Sftp.Channel.Wf r'.chan ∧
  (result = ok 0 → r'.chan.phase.toNat = 1 ∧ r'.pty.proc.ptyOpen = false) ∧
  (result = ok 1 → r'.chan.phase.toNat ≥ 2 ∧ r'.pty.proc.ptyOpen = false) ∧
  (result = ok 2 → r'.chan.phase.toNat ≥ 2) ∧
  (result ≠ ok 2 → r'.pty.proc.ptyOpen = false) : Result Unit UInt8 := do
  let mut req : DecodedChanReq := ⟨0, false, 0, 0, 0⟩
  try? serverRecvAndDecodeChannelReq (&mut r) (&mut req)
  let next := serverHandleChannelReqIo (&mut r.pipe) (&mut r.pipeSec) (&mut r.chan)
    (&mut r.pty.ptsNameBuf) (&r.pty.ptyCmd) (&req) (&mut r.pty.proc)
  let newCmdLen : usize :=
    if next == 2 then
      if req.kind == reqKindExec then req.str1Len.toUsize else 0
    else
      r.pty.ptyCmdLen
  r.pty.ptyCmdLen := newCmdLen
  return ok next

/- Handle an `SSH_MSG_CHANNEL_REQUEST` in `.channelOpen` (`"pty-req"`, `"sftp"`, `"shell"`,
`"exec"`, `"env"`). -/
public mp def serverStepChannelOpen (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .channelOpen ensures ServerRoot.Inv r' : Unit := do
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

/- Process one decrypted SSH packet received during `.shellActive`.
Returns `ok 0` to continue, `ok 1` on `EOF`, `ok 2` on close, or `err ()` on protocol error. -/
public mp def serverHandleShellPacket (pkt : &[UInt8]) (ptyOpen : Bool) (ptyMasterFd : UInt64)
  (shellInBuf : &mut Arr UInt8 1024) (bufA bufB : &mut Arr UInt8 sessionBannerMax)
  requires 1 ≤ pkt.len ∧ pkt.len ≤ sessionPayloadMax ensures True : Result Unit UInt64 := do
  let msg := pkt[0]
  if msg == sshMsgChannelData then
    match parseChannelData1024 pkt (&mut shellInBuf) with
    | err _ =>
      return err ()
    | ok dlen =>
      if dlen > 0 && dlen ≤ 1024 && ptyOpen then
        if !Io.writeAll ptyMasterFd (&shellInBuf[0...<dlen]) then
          return ok 2
      return ok 0
  else if msg == Sftp.sshMsgChannelRequest then
    let mut reqR := pkt.reader
    match decodeChannelRequestExec (&mut reqR) (&mut bufA[0...<sessionBannerMax])
        (&mut bufB[0...<sessionBannerMax]) with
    | ok d =>
      if d.kind == reqKindWindowChange && ptyOpen then
        let rows := if d.rows == 0 then ptyDefaultRows else d.rows.toUInt64
        let cols := if d.cols == 0 then ptyDefaultCols else d.cols.toUInt64
        match trySetWinsize ptyMasterFd rows cols with
        | ok _ => return ok 0
        | err _ => return ok 0
      return ok 0
    | err _ =>
      return ok 0
  else if msg == sshMsgChannelEof then
    return ok 1
  else if msg == sshMsgChannelClose then
    return ok 2
  return ok 0

/- Handle `revPty` readiness during `serverStepShellPoll`. -/
public mp def serverPollReadPty (r : &mut ServerRoot) (revPty : UInt64) (doneOut : &mut Bool)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive
  ensures ServerRoot.Inv r' ∧ r'.phase = r.phase : Unit := do
  if !doneOut && (revPty &&& pollIn) != 0 then
    let n := fdRead r.pty.proc.ptyMasterFd (&mut r.pty.shellInBuf[0...<1024])
    if n > 0 && n ≤ 1024 then
      let dlen := n.toUsize
      let plen := buildChannelData1024 (&r.pty.shellInBuf[0...<dlen]) (&mut r.pty.shellOutBuf)
      if plen ≥ 1 && plen ≤ sessionPayloadMax then
        match sendPkt (&r.pty.shellOutBuf[0...<plen]) (&mut r.pipe) (&mut r.pipeSec) with
        | err _ => doneOut := true
        | ok _ => let _ := 0
    else if n == 0 || (n < 0 && n != errAgain) then
      doneOut := true
  else if !doneOut && (revPty &&& (pollHup ||| pollErr)) != 0 then
    doneOut := true

/- Receive and process one SSH packet during `.shellActive` (shared by poll & drain). -/
public mp def serverStepShellDrain (r : &mut ServerRoot)
  (doneOut failOut : &mut Bool)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive
  ensures ServerRoot.Inv r' ∧ r'.phase = r.phase : Unit := do
  match recvPkt (&mut r.pipe) (&mut r.pipeSec) with
  | err _ =>
    doneOut := true
  | ok n =>
    if n < 1 || n > sessionPayloadMax then
      doneOut := true
      failOut := true
    else
      match serverHandleShellPacket (&r.pipe.io.pkt[0...<n]) r.pty.proc.ptyOpen r.pty.proc.ptyMasterFd
          (&mut r.pty.shellInBuf) (&mut r.scratch.bufA) (&mut r.scratch.bufB) with
      | err _ =>
        doneOut := true
        failOut := true
      | ok code =>
        if code == 1 then
          r.pty.remoteEof := true
        else if code == 2 then
          doneOut := true

/- Handle `revSock` readiness during `serverStepShellPoll`. -/
public mp def serverPollReadSock (r : &mut ServerRoot)
  (revSock : UInt64) (doneOut failOut : &mut Bool)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive
  ensures ServerRoot.Inv r' ∧ r'.phase = r.phase : Unit := do
  if !doneOut && (revSock &&& pollIn) != 0 then
    serverStepShellDrain (&mut r) (&mut doneOut) (&mut failOut)
  else if !doneOut && (revSock &&& (pollHup ||| pollErr)) != 0 then
    doneOut := true

/- Poll two descriptors, returning `true` on success or `false` on error. -/
public mp def serverPollTwoOk (fd0 ev0 fd1 ev1 timeout : UInt64) (rev0 rev1 : &mut UInt64)
  ensures True : Bool := do
  match pollTwo fd0 ev0 fd1 ev1 timeout (&mut rev0) (&mut rev1) with
  | ok _ => return true
  | err _ => return false

/- One `pollTwo` iteration between encrypted SSH TCP socket and PTY master fd. -/
public mp def serverStepShellPoll (r : &mut ServerRoot)
  (doneOut failOut : &mut Bool)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive
  ensures ServerRoot.Inv r' ∧ r'.phase = r.phase : Unit := do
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
  requires ServerRoot.Inv r ∧ r.phase = .shellActive ensures ServerRoot.Inv r' : Unit := do
  let mut done := false
  let mut fail := false
  serverStepShellDrain (&mut r) (&mut done) (&mut fail)
  if done then
    serverFinishShell (&mut r) fail

/- Poll socket and PTY during `.shellActive` and finish if `done`. -/
public mp def serverStepShellPollAndFinish (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive ensures ServerRoot.Inv r' : Unit := do
  let mut done := false
  let mut fail := false
  serverStepShellPoll (&mut r) (&mut done) (&mut fail)
  if done then
    serverFinishShell (&mut r) fail

/- Poll-based multiplexing step between encrypted SSH TCP socket and PTY master fd. -/
public mp def serverStepShell (r : &mut ServerRoot)
  requires ServerRoot.Inv r ∧ r.phase = .shellActive ensures ServerRoot.Inv r' : Unit := do
  if !r.pty.proc.ptyOpen then
    serverFinishShell (&mut r) true
  else if r.pipe.io.inp.pos < r.pipe.io.inp.len then
    serverStepShellDrainAndFinish (&mut r)
  else
    serverStepShellPollAndFinish (&mut r)

end Millipede.Examples.Ssh.Server

mp unit
