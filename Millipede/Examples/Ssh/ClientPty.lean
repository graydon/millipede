module

public import Millipede.Examples.Ssh.ClientTypes

/-!
# SSH Client PTY, Shell, and Exec Channel Multiplexing

This module implements client-side `pty-req`/`shell`/`exec` channel request encoding, raw TTY
management, flattened `CHANNEL_DATA`/`CHANNEL_EXTENDED_DATA` decoding, and poll-based
stdin/stdout/socket multiplexing.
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

/-- Encoded `"pty-req"` channel request fits inside the 1024-byte channel request buffer for any
recipient channel ID.
Establishes `ChannelReqPacket.WellFormed` and applies `length_encodeChannelRequest`. -/
private theorem encodePtyReq_len (remoteId : UInt32) :
    (encodeChannelRequest
          ((ChannelReqData.mk remoteId reqKindPtyReq true clientPtyDefaultCols.toUInt32
                clientPtyDefaultRows.toUInt32 0 0 clientTermNameLen 1).toSpec
            (#b"xterm-256color").toList [0])).length ≤
      1024 := by
  have hwf :
    ((ChannelReqData.mk remoteId reqKindPtyReq true clientPtyDefaultCols.toUInt32
            clientPtyDefaultRows.toUInt32 0 0 clientTermNameLen 1).toSpec
        (#b"xterm-256color").toList [0]).WellFormed := by
    simp [ChannelReqData.toSpec, ChannelReqPacket.WellFormed, reqKindPtyReq, maxTermLen,
      maxModesLen]
  exact length_encodeChannelRequest hwf

/- Encode `SSH_MSG_CHANNEL_REQUEST` for `"pty-req"` (`xterm-256color`, 80x24) addressed to
`remoteId` via `Channel.encodeChannelRequestExec`. -/
set_option mp.autoProve false in
public mp def encodePtyReq (remoteId : UInt32)
  (reqBuf : &mut Arr UInt8 sessionChannelReqMax) ensures result ≤ sessionChannelReqMax : usize := do
  let d : ChannelReqData :=
    ⟨remoteId, reqKindPtyReq, true, clientPtyDefaultCols.toUInt32, clientPtyDefaultRows.toUInt32, 0,
      0, clientTermNameLen, 1⟩
  let modes : Arr UInt8 1 := .replicate _ 0
  let mut rw := reqBuf.writer
  encodeChannelRequestExec (&mut rw) (&d) (&"xterm-256color") (&modes[0...<1])
  return rw.pos

mp prove encodePtyReq by
  mp_vcgen
  all_goals
    simp_all [encodePtyReq.Pre, encodePtyReq.Post, encodeChannelRequestExec.Pre,
      encodeChannelRequestExec.Post, chanReqValid, reqKindPtyReq, maxTermLen, maxModesLen,
      Slice.len, Window.pos, sizeMax]
  all_goals try omega
  all_goals try decide
  all_goals try exact encodePtyReq_len remoteId

/-- Encoded `"shell"` channel request fits inside the 1024-byte channel request buffer for any
recipient channel ID.
Establishes `ChannelReqPacket.WellFormed` and applies `length_encodeChannelRequest`. -/
private theorem encodeShellReq_len (remoteId : UInt32) :
    (encodeChannelRequest
          ((ChannelReqData.mk remoteId reqKindShell true 0 0 0 0 0 0).toSpec [] [])).length ≤
      1024 := by
  have hwf :
    ((ChannelReqData.mk remoteId reqKindShell true 0 0 0 0 0 0).toSpec [] []).WellFormed := by
    simp [ChannelReqData.toSpec, ChannelReqPacket.WellFormed, reqKindPtyReq, reqKindWindowChange,
      reqKindShell]
  exact length_encodeChannelRequest hwf

/- Encode `SSH_MSG_CHANNEL_REQUEST` for `"shell"` addressed to `remoteId` via
`Channel.encodeChannelRequestExec`. -/
set_option mp.autoProve false in
public mp def encodeShellReq (remoteId : UInt32)
  (reqBuf : &mut Arr UInt8 sessionChannelReqMax) ensures result ≤ sessionChannelReqMax : usize := do
  let d : ChannelReqData := ⟨remoteId, reqKindShell, true, 0, 0, 0, 0, 0, 0⟩
  let empty : Arr UInt8 1 := .replicate _ 0
  let mut rw := reqBuf.writer
  encodeChannelRequestExec (&mut rw) (&d) (&empty[0...<0]) (&empty[0...<0])
  return rw.pos

mp prove encodeShellReq by
  mp_vcgen
  all_goals
    simp_all [encodeShellReq.Pre, encodeShellReq.Post, encodeChannelRequestExec.Pre,
      encodeChannelRequestExec.Post, chanReqValid, reqKindShell, Slice.len, Window.pos, sizeMax]
  all_goals try omega
  all_goals try decide
  all_goals
    try
      have hle := encodeShellReq_len remoteId
      omega

/-- Encoded `"exec"` channel request fits inside the 1024-byte channel request buffer when `cmd`
has length between 1 and 255.
Establishes `ChannelReqPacket.WellFormed` and invokes `length_encodeChannelRequest`. -/
private theorem encodeExecReq_len (remoteId : UInt32) (cmd : List UInt8) (h1 : 1 ≤ cmd.length)
    (h2 : cmd.length ≤ 255) :
    (encodeChannelRequest
      ((ChannelReqData.mk remoteId reqKindExec true 0 0 0 0 cmd.length 0).toSpec
        cmd [])).length ≤ 1024 := by
  have hwf :
      ((ChannelReqData.mk remoteId reqKindExec true 0 0 0 0 cmd.length 0).toSpec
        cmd []).WellFormed := by
    simp [ChannelReqData.toSpec, ChannelReqPacket.WellFormed, reqKindPtyReq, reqKindWindowChange,
      reqKindShell, reqKindExec, maxCmdLen]
    omega
  exact length_encodeChannelRequest hwf

/- Encode `SSH_MSG_CHANNEL_REQUEST` for `"exec"` addressed to `remoteId` via
`Channel.encodeChannelRequestExec`. -/
set_option mp.autoProve false in
public mp def encodeExecReq (remoteId : UInt32) (cmd : &[UInt8])
  (reqBuf : &mut Arr UInt8 sessionChannelReqMax) requires 1 ≤ cmd.len ∧ cmd.len ≤ 255 ensures
  result ≤ sessionChannelReqMax : usize := do
  let empty : Arr UInt8 1 := .replicate _ 0
  let mut rw := reqBuf.writer
  let d : ChannelReqData := ⟨remoteId, reqKindExec, true, 0, 0, 0, 0, cmd.len, 0⟩
  encodeChannelRequestExec (&mut rw) (&d) cmd (&empty[0...<0])
  return rw.pos

mp prove encodeExecReq by
  mp_vcgen
  all_goals
    simp_all [encodeExecReq.Pre, encodeExecReq.Post, encodeChannelRequestExec.Pre,
      encodeChannelRequestExec.Post, chanReqValid, reqKindExec, maxCmdLen, Slice.len, Window.pos,
      sizeMax]
  all_goals try omega
  all_goals try decide
  all_goals
    try
      have hle := encodeExecReq_len remoteId cmd.toList (by omega) (by omega)
      omega

/- Encode `SSH_MSG_CHANNEL_REQUEST` for `"shell"` or `"exec"` addressed to `remoteId` via
`Channel.encodeChannelRequestExec`. -/
public mp def encodeShellOrExecReq (remoteId : UInt32) (isExec : Bool) (cmd : &[UInt8])
  (reqBuf : &mut Arr UInt8 sessionChannelReqMax) requires
  (isExec = true → 1 ≤ cmd.len ∧ cmd.len ≤ 255) ensures result ≤ sessionChannelReqMax : usize := do
  if isExec then
    return encodeExecReq remoteId cmd (&mut reqBuf)
  else
    return encodeShellReq remoteId (&mut reqBuf)

/- Request a PTY (`"pty-req"`) and enable local raw TTY when starting an interactive `"shell"`. -/
private mp def clientRequestPtyIfShell (isExec : Bool) (remoteId : UInt32) (pipe : &mut PacketPipe)
  (psec : &mut PacketSec) (reqBuf : &mut Arr UInt8 sessionChannelReqMax)
  (pty : &mut ClientPtyState) ensures pipe'.cipher.active = pipe.cipher.active : Result Unit Unit :=
  do
  if isExec then
    return ok ()
  if isTty stdinFd then
    match tryTtyRaw stdinFd (&mut pty.savedTermios) with
    | ok _ =>
      pty.ttyRawActive := true
    | err _ =>
      let _ := 0
  let ptyLen := encodePtyReq remoteId (&mut reqBuf)
  if ptyLen == 0 || ptyLen > sessionChannelReqMax then
    return err ()
  try? sendPkt (&reqBuf[0...<ptyLen]) (&mut pipe) (&mut psec)
  let n1 := try? recvAppPkt (&mut pipe) (&mut psec)
  if n1 < 1 || n1 > sessionPayloadMax || pipe.io.pkt[0] != sshMsgChannelSuccess then
    return err ()
  return ok ()

/- Open channel, request PTY (`"pty-req"`) for interactive `"shell"`, and start `"shell"` or
`"exec"`. -/
public mp def clientStagePtyShell (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (ch : &mut Sftp.Channel) (reqBuf : &mut Arr UInt8 sessionChannelReqMax) (isExec : Bool)
  (cmd : &[UInt8]) (pty : &mut ClientPtyState) requires
  Sftp.Channel.Wf ch ∧ (isExec = true → 1 ≤ cmd.len ∧ cmd.len ≤ 255) ensures
  Sftp.Channel.Wf ch' ∧
    pipe'.cipher.active = pipe.cipher.active ∧ (result = ok () → ch'.phase.toNat = 2) :
  Result Unit Unit := do
  try? clientOpenChannel (&mut pipe) (&mut psec) (&mut ch)
  try? clientRequestPtyIfShell isExec ch.remoteId (&mut pipe) (&mut psec) (&mut reqBuf) (&mut pty)
  let reqLen := encodeShellOrExecReq ch.remoteId isExec cmd (&mut reqBuf)
  if reqLen == 0 || reqLen > sessionChannelReqMax then
    return err ()
  try? sendPkt (&reqBuf[0...<reqLen]) (&mut pipe) (&mut psec)
  return clientRecvChannelSuccess (&mut pipe) (&mut psec) (&mut ch)

/- Decode the payload of `SSH_MSG_CHANNEL_EXTENDED_DATA` into `shellInBuf`. -/
private mp def clientParseExtData (pkt : &[UInt8])
  (shellInBuf : &mut Arr UInt8 sessionPayloadMax) ensures
  ∀ dlen, result = ok dlen → dlen ≤ sessionPayloadMax : Result Unit usize := do
  let mut er := pkt.reader
  let _ := try? Codec.readU8 (&mut er)
  let _ := try? Codec.readBE4 (&mut er)
  let _ := try? Codec.readBE4 (&mut er)
  let dlen :=
    try?
      Codec.readLengthPrefixed (&mut er) sessionPayloadMax (&mut shellInBuf[0...<sessionPayloadMax])
  if dlen > sessionPayloadMax then
    return err ()
  return ok dlen

/- Process one decrypted SSH packet received during `.shellActive`.
Returns `ok true` if `SSH_MSG_CHANNEL_CLOSE` was received, `ok false` otherwise. -/
public mp def clientHandleShellPacket (pkt : &[UInt8])
  (shellInBuf : &mut Arr UInt8 sessionPayloadMax) requires
  1 ≤ pkt.len ∧ pkt.len ≤ sessionPayloadMax ensures
  result = ok true → ∀ h0 : 0 < pkt.toList.length, pkt.toVector[0]'h0 = sshMsgChannelClose :
  Result Unit Bool := do
  let msg := pkt[0]
  if msg == sshMsgChannelData then
    let dlen :=
      try? parseChannelDataSlice pkt sessionPayloadMax (&mut shellInBuf[0...<sessionPayloadMax])
    if dlen > 0 && dlen ≤ sessionPayloadMax then
      let _ := Io.writeAll stdoutFd (&shellInBuf[0...<dlen])
    return ok false
  else if msg == sshMsgChannelExtData then
    match clientParseExtData pkt (&mut shellInBuf) with
    | ok dlen =>
      if dlen > 0 && dlen ≤ sessionPayloadMax then
        let _ := Io.writeAll stdoutFd (&shellInBuf[0...<dlen])
      return ok false
    | err _ =>
      return ok false
  else if msg == sshMsgChannelClose then
    return ok true
  return ok false

/- Handle `revIn` readiness during `clientStepShellPoll`, capping outbound chunks to
`min(1024, maxPacket)` and addressing `remoteId`. -/
public mp def clientPollReadStdin (remoteId maxPacket : UInt32) (pipe : &mut PacketPipe)
  (psec : &mut PacketSec) (pty : &mut ClientPtyState) (revIn : UInt64) (doneOut : &mut Bool) ensures
  pipe'.cipher.active = pipe.cipher.active : Unit := do
  if !doneOut && !pty.localEofSent && (revIn &&& (pollIn ||| pollHup)) != 0 then
    let maxChunk : usize :=
      if maxPacket < 1 then 1 else if maxPacket > 1024 then 1024 else maxPacket.toUsize
    let n := fdRead stdinFd (&mut pty.shellInBuf[0...<maxChunk])
    if n > 0 && n ≤ maxChunk.toInt64 then
      let dlen := n.toUsize
      let plen :=
        buildChannelDataTo remoteId (&pty.shellInBuf[0...<dlen])
          (&mut pty.shellOutBuf[0...<sessionPayloadMax])
      if plen ≥ 1 && plen ≤ sessionPayloadMax then
        match sendPkt (&pty.shellOutBuf[0...<plen]) (&mut pipe) (&mut psec) with
        | err _ =>
          doneOut := true
        | ok _ =>
          let _ := 0
    else if n == 0 || (n < 0 && n != errAgain) then
      match sendChannelCtrlTo sshMsgChannelEof remoteId (&mut pipe) (&mut psec) with
      | ok _ =>
        pty.localEofSent := true
      | err _ =>
        pty.localEofSent := true

/- Handle `revSock` readiness during `clientStepShellPoll`. -/
public mp def clientPollReadSock (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (shellInBuf : &mut Arr UInt8 sessionPayloadMax) (revSock : UInt64)
  (doneOut failOut : &mut Bool) ensures pipe'.cipher.active = pipe.cipher.active : Unit := do
  if !doneOut && (revSock &&& pollIn) != 0 then
    match recvAppPkt (&mut pipe) (&mut psec) with
    | err _ =>
      doneOut := true
    | ok n =>
      if n < 1 || n > sessionPayloadMax then
        doneOut := true
        failOut := true
      else
        match clientHandleShellPacket (&pipe.io.pkt[0...<n]) (&mut shellInBuf) with
        | err _ =>
          doneOut := true
          failOut := true
        | ok closed =>
          if closed then
            doneOut := true
  else if !doneOut && (revSock &&& (pollHup ||| pollErr)) != 0 then
    doneOut := true

/- Poll stdin+socket (when `!localEofSent`) or socket only (when `localEofSent`),
returning `true` on success or `false` on error. -/
public mp def clientPollTwoOrOneOk (localEofSent : Bool) (sockFd : UInt64)
  (revIn revSock : &mut UInt64) ensures True : Bool := do
  if !localEofSent then
    match pollTwo stdinFd pollIn sockFd pollIn clientPollTimeoutMs (&mut revIn) (&mut revSock) with
    | ok _ =>
      return true
    | err _ =>
      return false
  else
    revIn := 0
    match pollOne sockFd pollIn clientPollTimeoutMs (&mut revSock) with
    | ok _ =>
      return true
    | err _ =>
      return false

/- Send `SSH_MSG_CHANNEL_CLOSE` on shell exit without exposing sub-field mutations. -/
public mp def clientSendCloseShellInner (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .shellActive ensures
  ClientRoot.Inv r' ∧ ClientPostKexFrame r r' ∧ r'.phase = .shellActive :
  Result Unit Unit := do
  return sendChannelCtrlTo sshMsgChannelClose r.chan.remoteId (&mut r.pipe) (&mut r.pipeSec)

/- Finish shell step on `done`: send `SSH_MSG_CHANNEL_CLOSE` if not failed, then close/reject. -/
public mp def clientFinishShellStep (r : &mut ClientRoot) (fail : Bool) requires
  ClientRoot.Inv r ∧ r.phase = .shellActive ensures
  ClientRoot.Inv r' ∧ ClientPostKexFrame r r' ∧ (r'.phase = .closed ∨ r'.phase = .rejected) :
  Unit := do
  if !fail then
    match clientSendCloseShellInner (&mut r) with
    | ok _ =>
      clientCloseClean (&mut r)
    | err _ =>
      clientCloseClean (&mut r)
  else
    clientFailReject (&mut r)

/- One `pollTwo`/`pollOne` iteration between local stdin/stdout and encrypted SSH TCP socket. -/
public mp def clientStepShellPollInner (r : &mut ClientRoot) (failOut : &mut Bool) requires
  ClientRoot.Inv r ∧ r.phase = .shellActive ensures
  ClientRoot.Inv r' ∧ ClientPostKexFrame r r' ∧ r'.phase = .shellActive :
  Bool := do
  let mut done := false
  let mut fail := false
  let mut revIn : UInt64 := 0
  let mut revSock : UInt64 := 0
  if !clientPollTwoOrOneOk r.pty.localEofSent r.pipe.io.inp.fd (&mut revIn) (&mut revSock) then
    done := true
  clientPollReadStdin r.chan.remoteId r.chan.maxPacket (&mut r.pipe) (&mut r.pipeSec) (&mut r.pty)
      revIn (&mut done)
  clientPollReadSock (&mut r.pipe) (&mut r.pipeSec) (&mut r.pty.shellInBuf) revSock (&mut done)
      (&mut fail)
  failOut := fail
  return done

/- One `pollTwo`/`pollOne` iteration between local stdin/stdout and encrypted SSH TCP socket. -/
public mp def clientStepShellPollAndFinish (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .shellActive ensures
  ClientRoot.Inv r' ∧ ClientPostKexFrame r r' ∧
  (r'.phase = .shellActive ∨ r'.phase = .closed ∨ r'.phase = .rejected) : Unit := do
  let mut fail := false
  let done := clientStepShellPollInner (&mut r) (&mut fail)
  if done then
    clientFinishShellStep (&mut r) fail

/- Drain one buffered SSH packet from `pipe` without mutating `ClientRoot`. -/
public mp def clientDrainOnePkt (pipe : &mut PacketPipe) (psec : &mut PacketSec)
  (shellInBuf : &mut Arr UInt8 sessionPayloadMax) (failOut : &mut Bool) ensures
  pipe'.cipher.active = pipe.cipher.active : Bool := do
  match recvAppPkt (&mut pipe) (&mut psec) with
  | err _ =>
    return true
  | ok n =>
    if n < 1 || n > sessionPayloadMax then
      failOut := true
      return true
    else
      match clientHandleShellPacket (&pipe.io.pkt[0...<n]) (&mut shellInBuf) with
      | err _ =>
        failOut := true
        return true
      | ok closed =>
        return closed

/- Drain one buffered SSH packet from `pipe` during `.shellActive`. -/
public mp def clientStepShellDrainInner (r : &mut ClientRoot) (failOut : &mut Bool) requires
  ClientRoot.Inv r ∧ r.phase = .shellActive ensures
  ClientRoot.Inv r' ∧ ClientPostKexFrame r r' ∧ r'.phase = .shellActive :
  Bool := do
  return clientDrainOnePkt (&mut r.pipe) (&mut r.pipeSec) (&mut r.pty.shellInBuf) (&mut failOut)

/- Drain one buffered SSH packet from `pipe` during `.shellActive`. -/
public mp def clientStepShellDrainAndFinish (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .shellActive ensures
  ClientRoot.Inv r' ∧ ClientPostKexFrame r r' ∧
  (r'.phase = .shellActive ∨ r'.phase = .closed ∨ r'.phase = .rejected) : Unit := do
  let mut fail := false
  let done := clientStepShellDrainInner (&mut r) (&mut fail)
  if done then
    clientFinishShellStep (&mut r) fail

/- Poll-based multiplexing step between local stdin/stdout and encrypted SSH TCP socket. -/
public mp def clientStepShell (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .shellActive ensures
  ClientRoot.Inv r' ∧ ClientPostKexFrame r r' ∧
  (r'.phase = .shellActive ∨ r'.phase = .closed ∨ r'.phase = .rejected) : Unit := do
  if r.pipe.io.inp.pos < r.pipe.io.inp.len then
    clientStepShellDrainAndFinish (&mut r)
  else
    clientStepShellPollAndFinish (&mut r)

/- Inner helper for `clientStepAuthExec`. -/
public mp def clientAuthExecInner (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧
    r.phase = .authenticated ∧ 1 ≤ r.cfg.execCmdLen ∧ r.cfg.execCmdLen ≤ 255 ensures
  ClientAuthChannelFrame r r' ∧ (result = ok () → r'.chan.phase.toNat ≥ 2) : Result Unit Unit := do
  let clen := r.cfg.execCmdLen.toUsize
  return clientStagePtyShell (&mut r.pipe) (&mut r.pipeSec) (&mut r.chan) (&mut r.scratch.reqBuf)
      true (&r.cfg.execCmd[0...<clen]) (&mut r.pty)

/- Start PTY + exec session from `.authenticated`. -/
public mp def clientStepAuthExec (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .authenticated ensures
  ClientRoot.Inv r' ∧ ClientPostKexFrame r r' ∧ (r'.phase = .shellActive ∨ r'.phase = .rejected) :
  Unit := do
  if r.cfg.execCmdLen == 0 || r.cfg.execCmdLen > 255 then
    clientFailReject (&mut r)
  else
    match clientAuthExecInner (&mut r) with
    | err _ =>
      clientFailReject (&mut r)
    | ok _ =>
      r.phase := .shellActive

/- Inner helper for `clientStepAuthShell`. -/
public mp def clientAuthShellInner (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .authenticated ensures
  ClientAuthChannelFrame r r' ∧ (result = ok () → r'.chan.phase.toNat ≥ 2) : Result Unit Unit := do
  let empty : Arr UInt8 1 := .replicate _ 0
  return clientStagePtyShell (&mut r.pipe) (&mut r.pipeSec) (&mut r.chan) (&mut r.scratch.reqBuf)
      false (&empty[0...<0]) (&mut r.pty)

/- Start PTY + interactive shell session from `.authenticated`. -/
public mp def clientStepAuthShell (r : &mut ClientRoot) requires
  ClientRoot.Inv r ∧ r.phase = .authenticated ensures
  ClientRoot.Inv r' ∧ ClientPostKexFrame r r' ∧ (r'.phase = .shellActive ∨ r'.phase = .rejected) :
  Unit := do
  match clientAuthShellInner (&mut r) with
  | err _ =>
    clientFailReject (&mut r)
  | ok _ =>
    r.phase := .shellActive

end Millipede.Examples.Ssh.Client

mp unit
