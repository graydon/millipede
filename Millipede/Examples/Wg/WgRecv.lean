module

public import Millipede.Examples.Wg.WgSend
public import Millipede.Examples.Wg.WgCookie
public import Millipede.Examples.Wg.WgRoute

/-!
# What the WireGuard peer does with a datagram

The functions of this module take the datagram received, `Rx`, for one peer: a response to the
peer's initiation, an initiation from the peer, or a transport message in one of its sessions.
Each states in its contract the run of the peer's monitor `peerMon` of `Examples/Wg/WgProto.lean`
over its events, with the datagrams received that the interface's count and the datagram's first
byte give, from the state `mon` holds before it to the state it holds after it, and that the peer
stays consistent with the monitor, `Peer.Inv`.

A session as initiator starts when a response to the initiation in progress holds: `install`
writes `session PP i N`, moves the current session to the previous slot, where its messages are
still received, and takes the new keys, and the first transport message of the session follows at
once. An initiation that holds and carries a later timestamp than the peer's last is answered with
a response, and its session waits in the slot `next` until its first transport message arrives,
when `confirm` writes `session PP r N` and makes it current, so the responder sends nothing in it
before. A transport message received is checked against the window of its session's counters
before it is opened, and recorded after, so each counter is accepted at most once, and the packet
it carries is written to the device when it is an IPv4 or IPv6 packet whose source the routing
table gives to this peer. An empty one is a keepalive.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys Millipede.Lib.Args Millipede.Examples.X25519

/-! ## Events -/

-- Read a packet from the device `fd` into `pkt`: its length, or a negated error number, such as
-- when none is waiting.
attribute [local grind =] Quiet in
public mp def readDev (fd : UInt64) (pkt : &mut Arr UInt8 2048) ensures Trace.Always Quiet events :
    Int64 := do
  return fdRead fd (&mut pkt[0...<2048])

/-- The first of the first `k` bytes of a list, for `k` at least 1, is its first. -/
theorem headD_take_of_pos {l : List UInt8} {k : Nat} (hk : 0 < k) :
    (l.take k).headD 0 = l.headD 0 := by
  cases l <;> cases k <;> simp_all

-- Write the IPv4 or IPv6 packet in the first `len` bytes of `pkt` to the device `fd`. Its first
-- byte, below 112, is not that of a session's start.
set_option mp.autoProve false in
mp def writeDev (fd : UInt64) (pkt : &Arr UInt8 2048) (len : usize)
    requires 1 ≤ len ∧ len ≤ 2048 ∧ pkt[0] < 112 ensures Trace.Always Quiet events : Unit := do
  let _ := fdWrite fd (&pkt[0...<len])

mp prove writeDev by
  intro ctx meets world
  have h_fdWrite := fdWrite.triple ctx
  mp_vcgen [h_fdWrite]
  all_goals try clear h_fdWrite meets
  all_goals
    (try mp_split_hyps)
    (try simp only [writeDev.Pre, writeDev.Post, sizeMax] at *)
    first | done | exact True.intro | omega |
      grind [Quiet, startsSession, headD_take_of_pos, List.drop_zero,
        Trace.always_cons, Trace.always_nil]

/-! ## Sessions -/

/-- A peer whose configuration changes stays consistent with the monitor. -/
public theorem inv_conf (p : Peer) (c : PeerConf) : ({ p with conf := c } : Peer).Inv = p.Inv :=
  rfl



-- Forget every counter received.
set_option mp.autoProve false in
mp def resetWindow (w : &mut Window) : Unit := do
  clearFrom (&mut w) 2048
  w.next := 0

mp prove resetWindow by
  mp_vcgen
  all_goals
    (try simp only [resetWindow.Pre, resetWindow.Post, clearFrom.Pre] at *)
    first | done | exact True.intro | omega

-- Start the session `s` with the keys `keys`, this peer's index `index`, the other peer's index
-- `remote` and the time `now`.
set_option mp.autoProve false in
mp def startSession (s : &mut Session) (keys : &KeyPair) (index : UInt64) (remote : UInt64)
    (now : UInt64) ensures s'.valid = true ∧ s'.sendNext = 0 : Unit := do
  s.valid := true
  s.keys := keys
  s.index := index
  s.remote := remote
  s.sendNext := 0
  s.born := now
  resetWindow (&mut s.window)

mp prove startSession by
  mp_vcgen
  all_goals
    (try simp only [startSession.Pre, startSession.Post, resetWindow.Pre] at *)
    first | done | exact True.intro | omega | simp

-- Check the response in the first 92 bytes of `d` to the initiation of `hs`, made with the private
-- key `priv` to the peer of `conf`, and keep the keys it derives in `keys`: false when it does not
-- hold.
set_option mp.autoProve false in
mp def consumeResp (priv : &Arr UInt8 32) (conf : &PeerConf) (hs : &Handshake)
    (d : &Arr UInt8 2048) (keys : &mut KeyPair) : Bool := do
  return consume (&conf.statics) (&priv) (&conf.psk) (&hs.eph) (&hs.ck) (&hs.h) (&d[0...<responseLen])
    (&mut keys.send) (&mut keys.recv)

mp prove consumeResp by
  mp_vcgen
  all_goals
    (try simp only [consumeResp.Pre, consumeResp.Post, consume.Pre, sizeMax] at *)
    first | done | exact True.intro | omega

-- Start the session of the keys in `bufs.keys` from the response in `rx`, after writing
-- `session PP i N` to standard output, and keep the session before it for receiving.
set_option mp.autoProve false in
mp def install (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (rx : &Rx) (bufs : &Bufs)
    requires slot < 16 ∧ rx.datagram[0] = 2 ∧ peer.mon.pending = true ∧
      peer.mon.sentAt.toNat < iface.recvs.toNat
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  peer.timers.sessions := peer.timers.sessions +% 1
  logSession slot 105 peer.timers.sessions
  peer.prev := peer.cur
  startSession (&mut peer.cur) (&bufs.keys) peer.hs.sender (le32At (&rx.datagram) 4) iface.now
  peer.hs.active := false
  peer.mon.pending := false
  peer.mon.live := true
  peer.mon.next := 0

mp prove install by
  intro ctx meets world
  have h_log := fun slot role count w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.logSession" logSession.coreSpec (by simp [install.specs]))
      (by intro a b _; exact Subsingleton.elim a b) (slot, role, count) w
  dsimp only at h_log
  mp_vcgen [h_log]
  all_goals try clear h_log meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Bool.and_eq_true, install.sig, logSession.sig] at *)
    (try simp only [install.Pre, install.Post, logSession.Pre, logSession.Post,
      startSession.Pre, startSession.Post, le32At.Pre] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      grind [Mon.phase, Peer.Inv, Session.Covers, ctxOf, startStep]

-- Take the datagram of `n` bytes in `rx` as a response: when it answers the initiation in progress
-- and holds, start its session and send the session's first message, empty.
set_option mp.autoProve false in
public mp def onResponse (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (rx : &Rx)
    (bufs : &mut Bufs) (n : usize) requires n ≤ 2048 ∧ slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  if rx.datagram[0] != 2 || n != responseLen || !peer.hs.active || !peer.mon.pending ||
      peer.mon.sentAt ≥ iface.recvs then
    return
  if le32At (&rx.datagram) 8 != peer.hs.sender then
    return
  if !consumeResp (&iface.priv) (&peer.conf) (&peer.hs) (&rx.datagram) (&mut bufs.keys) then
    return
  install (&iface) slot (&mut peer) (&rx) (&bufs)
  let _ := sendData (&iface) slot (&mut peer) (&mut bufs) 0

mp prove onResponse by
  intro ctx meets world
  have h_install := fun iface slot peer rx bufs w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.install" install.coreSpec
        (by simp [onResponse.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, rx, bufs) w
  have h_send := fun iface slot peer bufs len w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.sendData" sendData.coreSpec (by simp [onResponse.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, bufs, len) w
  dsimp only at h_install h_send
  mp_vcgen [h_install, h_send]
  all_goals try clear h_install h_send meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    have := Millipede.Effect.pow_bits_ge ctx.width
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, onResponse.sig, install.sig, sendData.sig] at *)
    (try simp only [onResponse.Pre, onResponse.Post, install.Pre, install.Post,
      sendData.Pre, sendData.Post, le32At.Pre, consumeResp.Pre,
      UInt64.le_iff_toNat_le, Peer.Inv] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all) |
      grind [Peer.Inv, List.append_nil, List.append_assoc]

/-! ## Initiations -/

-- Whether the two keys `a` and `b` are the same.
set_option mp.autoProve false in
public mp def sameKey (a : &Arr UInt8 32) (b : &Arr UInt8 32) : Bool := do
  let mut same := true
  for i in 0...<32 do
    if a[i] != b[i] then
      same := false
  return same

mp prove sameKey by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals
    (try simp only [sameKey.Pre, sameKey.Post, Scalar.toNat_usize] at *)
    first | done | exact True.intro | omega

-- Whether the initiation in the first 148 bytes of `d` carries the first MAC of the interface
-- whose public key is `pub`.
set_option mp.autoProve false in
public mp def initMacOk (pub : &Arr UInt8 32) (d : &Arr UInt8 2048) : Bool :=
  mac1Ok (&pub) (&d[0...<initiationLen])

mp prove initMacOk by
  mp_vcgen
  all_goals
    (try simp only [initMacOk.Pre, initMacOk.Post, mac1Ok.Pre, sizeMax] at *)
    first | done | exact True.intro | omega

-- Check the initiation in the first 148 bytes of `d` to the interface of the keys `priv` and
-- `pub`, and keep what it carries in `init`: false when it does not hold.
set_option mp.autoProve false in
public mp def takeInit (priv : &Arr UInt8 32) (pub : &Arr UInt8 32) (d : &Arr UInt8 2048)
    (init : &mut Init) : Bool :=
  consumeInit (&priv) (&pub) (&d[0...<initiationLen]) (&mut init)

mp prove takeInit by
  mp_vcgen
  all_goals
    (try simp only [takeInit.Pre, takeInit.Post, consumeInit.Pre, sizeMax] at *)
    first | done | exact True.intro | omega

-- Make the response to the initiation in `bufs.init` with a new ephemeral key and the index
-- `index`, read from `bufs.rnd`, into `bufs.hs`, and its keys into `bufs.keys`: false when a
-- shared secret is zero.
set_option mp.autoProve false in
mp def makeResponse (psk : &Arr UInt8 32) (bufs : &mut Bufs) (index : UInt64) : Bool := do
  let mut eph : Arr UInt8 32 := .replicate _ 0
  takeEph (&mut eph) (&bufs.rnd)
  return respond (&psk) (&eph) (&bufs.init) index (&mut bufs.hs) (&mut bufs.keys.send)
    (&mut bufs.keys.recv)

mp prove makeResponse by
  mp_vcgen
  all_goals
    (try simp only [makeResponse.Pre, makeResponse.Post, takeEph.Pre, respond.Pre] at *)
    first | done | exact True.intro | omega

/-- The monitor of a peer takes a response sent to it, after an initiation received, by noting
it. -/
theorem run_resp {i : Nat} {c : Ctx} {p : PeerPhase} {e : Event} (name : e.call.name = sendName)
    (kind : kindOf e = 2) (tag : tagOf e = i) (last : c.last = 1) :
    (peerMon i c).run p [e] = some { p with responded := true } := by
  simp [peerMon, name, kind, tag, sendStep, last]

-- Send the response in `bufs.hs` to the peer in slot `slot` at `addr`, note it in `mon`, and keep
-- its session, with this peer's index `index`, in `next`.
set_option mp.autoProve false in
mp def sendResponse (iface : &Iface) (slot : UInt64) (rx : &Rx) (mon : &mut Mon)
    (next : &mut Session) (bufs : &mut Bufs) (addr : &Arr UInt8 16) (index : UInt64)
    requires slot < 16 ∧ rx.datagram[0] = 1
    ensures mon'.live = mon.live ∧ mon'.next = mon.next ∧
      (peerMon slot (ctxOf iface rx)).run mon.phase events = some mon'.phase : Unit := do
  sendKind iface.udp (&mut bufs.hs) responseLen (&addr) slot 2
  mon.responded := true
  startSession (&mut next) (&bufs.keys) index bufs.init.sender iface.now

mp prove sendResponse by
  intro ctx meets world
  have h_sendKind := fun fd msg len addr slot kind w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.sendKind" sendKind.coreSpec (by simp [sendResponse.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (fd, msg, len, addr, slot, kind) w
  dsimp only at h_sendKind
  mp_vcgen [h_sendKind]
  all_goals try clear h_sendKind meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    have := Millipede.Effect.pow_bits_ge ctx.width
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, sendResponse.sig, sendKind.sig] at *)
    (try simp only [sendResponse.Pre, sendResponse.Post, sendKind.Pre, sendKind.Post,
      startSession.Pre, startSession.Post] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega | grind [Mon.phase, ctxOf, run_resp]

-- Answer the initiation from the peer in slot `slot` in `bufs.init`, received from `rx.src`, when
-- its timestamp is later than the peer's last: send the response there, which becomes the peer's
-- endpoint, and keep the session in `next`. A handshake of the peer's own in progress is no longer
-- sent again, though its response is still taken, as boringtun does when two initiations cross.
set_option mp.autoProve false in
mp def answerInit (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (rx : &Rx) (bufs : &mut Bufs)
    requires slot < 16 ∧ rx.datagram[0] = 1 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  if !stampAfter (&bufs.init.stamp) (&peer.marks.stamp) then
    return
  if !readRandom iface.rand (&mut bufs.rnd) 36 then
    return
  let index := bufs.rnd[32].toUInt64 ||| (bufs.rnd[33].toUInt64 <<< 8) |||
    (bufs.rnd[34].toUInt64 <<< 16) ||| (bufs.rnd[35].toUInt64 <<< 24)
  if !makeResponse (&peer.conf.psk) (&mut bufs) index then
    return
  peer.marks.stamp := bufs.init.stamp
  peer.conf.endpoint := rx.src
  sendResponse (&iface) slot (&rx) (&mut peer.mon) (&mut peer.next) (&mut bufs)
    (&peer.conf.endpoint) index
  peer.hs.retry := false

mp prove answerInit by
  intro ctx meets world
  have h_rand := fun rand out len w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.readRandom" readRandom.coreSpec (by simp [answerInit.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (rand, out, len) w
  have h_resp := fun iface slot rx mon next bufs addr index w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.sendResponse"
        sendResponse.coreSpec (by simp [answerInit.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, rx, mon, next, bufs, addr, index) w
  dsimp only at h_rand h_resp
  mp_vcgen [h_rand, h_resp]
  all_goals try clear h_rand h_resp meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    have := Millipede.Effect.pow_bits_ge ctx.width
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, answerInit.sig, readRandom.sig, sendResponse.sig] at *)
    (try simp only [answerInit.Pre, answerInit.Post, readRandom.Pre, readRandom.Post,
      sendResponse.Pre, sendResponse.Post, stampAfter.Pre, makeResponse.Pre,
      Peer.Inv, Session.Covers] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all) |
      grind [Peer.Inv, Session.Covers, List.append_nil, List.append_assoc]

-- Answer the initiation of `n` bytes in `rx`, checked and kept in `bufs.init`, when it is from the
-- peer in slot `slot`.
set_option mp.autoProve false in
public mp def onInit (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (rx : &Rx) (bufs : &mut Bufs)
    (n : usize) requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  if rx.datagram[0] != 1 || n != initiationLen then
    return
  if !sameKey (&bufs.init.peer) (&peer.conf.statics.peer) then
    return
  answerInit (&iface) slot (&mut peer) (&rx) (&mut bufs)

mp prove onInit by
  intro ctx meets world
  have h_ans := fun iface slot peer rx bufs w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.answerInit"
        answerInit.coreSpec (by simp [onInit.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, rx, bufs) w
  dsimp only at h_ans
  mp_vcgen [h_ans]
  all_goals try clear h_ans meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Bool.and_eq_true, onInit.sig, answerInit.sig] at *)
    (try simp only [onInit.Pre, onInit.Post, answerInit.Pre, answerInit.Post,
      sameKey.Pre, Peer.Inv, Session.Covers] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all) |
      grind [Peer.Inv, Session.Covers]

/-! ## Cookie replies -/

-- Take the datagram of `n` bytes in `d` as a cookie reply from the peer of `pc` to the initiation
-- whose first MAC `marks` keeps, and keep the cookie it carries in `marks` with the time `now`.
set_option mp.autoProve false in
public mp def onCookie (now : UInt64) (pc : &PeerConf) (marks : &mut Marks) (d : &Arr UInt8 2048)
    (n : usize) : Unit := do
  if n != cookieReplyLen then
    return
  let mut key : Arr UInt8 32 := .replicate _ 0
  cookieKey (&pc.statics.peer) (&mut key)
  if openCookie (&key) (&d[0...<64]) (&marks.mac1) (&mut marks.cookie) then
    marks.cookieAt := now

mp prove onCookie by
  mp_vcgen
  all_goals
    (try simp only [onCookie.Pre, onCookie.Post, cookieKey.Pre, openCookie.Pre, sizeMax] at *)
    first | done | exact True.intro | omega

/-! ## Transport messages -/

-- Open the transport message of `n` bytes in `d` with the counter `c` under `key` into `pkt`.
set_option mp.autoProve false in
mp def openPacket (key : &Arr UInt8 32) (c : UInt64) (d : &Arr UInt8 2048) (n : usize)
    (pkt : &mut Arr UInt8 2048) requires n ≤ 2048 ensures result ≤ 2016 ∨ result = 4096 :
    usize := do
  return openData (&key) c (&d[0...<n]) (&mut pkt)

mp prove openPacket by
  mp_vcgen
  all_goals
    (try simp only [openPacket.Pre, openPacket.Post, openData.Pre, openData.Post, sizeMax] at *)
    first | done | exact True.intro | omega

-- Open the transport message of `n` bytes in `d` in the session `s` into `pkt` when its counter
-- is fresh and the session young enough, and record the counter: the packet's length, or 4096
-- when it is refused.
set_option mp.autoProve false in
mp def receiveOn (now : UInt64) (s : &mut Session) (d : &Arr UInt8 2048)
    (pkt : &mut Arr UInt8 2048) (n : usize) requires n ≤ 2048
    ensures s'.valid = s.valid ∧ s'.sendNext = s.sendNext ∧ s'.born = s.born ∧
      (result ≤ 2016 ∨ result = 4096) : usize := do
  let c := le64At (&d) 8
  if c ≥ 0xFFFFFFFFFFFFDFFF || now -% s.born ≥ 180000 then
    return 4096
  if !fresh (&s.window) c then
    return 4096
  let got := openPacket (&s.keys.recv) c (&d) n (&mut pkt)
  if got == 4096 then
    return 4096
  mark (&mut s.window) c
  return got

mp prove receiveOn by
  mp_vcgen
  all_goals
    (try simp only [receiveOn.Pre, receiveOn.Post, le64At.Pre, fresh.Pre, openPacket.Pre,
      openPacket.Post, mark.Pre, UInt64.le_iff_toNat_le, UInt64.reduceToNat,
      decide_eq_true_eq] at *)
    first | done | exact True.intro | contradiction | assumption | omega |
      (simp only [true_and]; first | done | exact True.intro | assumption | omega) |
      grind

-- Make the session in `next`, for which a response was sent, current, after writing
-- `session PP r N`, and keep the current one for receiving.
set_option mp.autoProve false in
mp def confirm (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (rx : &Rx)
    requires slot < 16 ∧ rx.datagram[0] = 4 ∧ peer.mon.responded = true
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  peer.timers.sessions := peer.timers.sessions +% 1
  logSession slot 114 peer.timers.sessions
  peer.prev := peer.cur
  peer.cur := peer.next
  peer.next.valid := false
  peer.mon.responded := false
  peer.mon.live := true
  peer.mon.next := 0

mp prove confirm by
  intro ctx meets world
  have h_log := fun slot role count w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.logSession" logSession.coreSpec (by simp [confirm.specs]))
      (by intro a b _; exact Subsingleton.elim a b) (slot, role, count) w
  dsimp only at h_log
  mp_vcgen [h_log]
  all_goals try clear h_log meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Bool.and_eq_true, confirm.sig, logSession.sig] at *)
    (try simp only [confirm.Pre, confirm.Post, logSession.Pre, logSession.Post] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      grind [Mon.phase, Peer.Inv, Session.Covers, ctxOf, startStep]

-- Note a packet of `got` bytes received at `now` in the current session, born at `born`: owe a
-- keepalive for a packet that is not one, and ask for a new handshake when the session nears the
-- age at which its keys are used no more.
set_option mp.autoProve false in
mp def noteReceived (now : UInt64) (limits : &Limits) (timers : &mut Timers) (born : UInt64)
    (got : usize) : Unit := do
  if got != 0 && !timers.keepaliveDue then
    timers.keepaliveDue := true
    timers.keepaliveAt := now +% limits.keepaliveTimeout
  if (now -% born) +% limits.keepaliveTimeout +% limits.rekeyTimeout ≥
      180000 then
    timers.wantHandshake := true

mp prove noteReceived by
  mp_vcgen
  all_goals
    (try simp only [noteReceived.Pre, noteReceived.Post] at *)
    first | done | exact True.intro | omega

-- Open the transport message of `n` bytes in `d` in the current session `s` into `pkt`, and note
-- a packet received in `timers`: the packet's length, or 4096 when it is refused.
set_option mp.autoProve false in
mp def onCurrent (now : UInt64) (limits : &Limits) (s : &mut Session) (timers : &mut Timers)
    (d : &Arr UInt8 2048) (pkt : &mut Arr UInt8 2048) (n : usize) requires n ≤ 2048
    ensures s'.valid = s.valid ∧ s'.sendNext = s.sendNext ∧ (result ≤ 2016 ∨ result = 4096) :
    usize := do
  let got := receiveOn now (&mut s) (&d) (&mut pkt) n
  if got != 4096 then
    noteReceived now (&limits) (&mut timers) s.born got
  return got

mp prove onCurrent by
  mp_vcgen
  all_goals
    (try simp only [onCurrent.Pre, onCurrent.Post, receiveOn.Pre, receiveOn.Post,
      noteReceived.Pre] at *)
    first | done | exact True.intro | contradiction | assumption | omega |
      (refine ⟨?_, ?_, ?_⟩ <;> first | assumption | rfl | (left; omega) | (right; rfl) | omega) |
      grind

-- Whether the transport message in `d` is for the session waiting in `next`: its index is that
-- session's and neither that of `cur` nor that of `prev`.
set_option mp.autoProve false in
mp def forNext (cur : &Session) (prev : &Session) (next : &Session) (d : &Arr UInt8 2048) :
    Bool := do
  let idx := le32At (&d) 4
  return !(cur.valid && idx == cur.index) && !(prev.valid && idx == prev.index) && next.valid &&
    idx == next.index

mp prove forNext by
  mp_vcgen
  all_goals
    (try simp only [forNext.Pre, forNext.Post, le32At.Pre] at *)
    first | done | exact True.intro | omega

-- Open the transport message of `n` bytes in `rx` in the session whose index it carries, the
-- current `cur`, the previous `prev` or the waiting `next`: the packet's length, or 4096 when it is
-- refused. It takes the sessions and the timers rather than the peer, whose many `Bool` fields the
-- check of its caller's safety would split on.
set_option mp.autoProve false in
mp def takeTransport (now : UInt64) (limits : &Limits) (cur : &mut Session) (prev : &mut Session)
    (next : &mut Session) (timers : &mut Timers) (rx : &Rx) (pkt : &mut Arr UInt8 2048)
    (n : usize) requires n ≤ 2048
    ensures cur'.valid = cur.valid ∧ cur'.sendNext = cur.sendNext ∧
      (result ≤ 2016 ∨ result = 4096) : usize := do
  if n < 32 || rx.datagram[0] != 4 then
    return 4096
  let idx := le32At (&rx.datagram) 4
  if cur.valid && idx == cur.index then
    return onCurrent now (&limits) (&mut cur) (&mut timers) (&rx.datagram) (&mut pkt) n
  if prev.valid && idx == prev.index then
    return receiveOn now (&mut prev) (&rx.datagram) (&mut pkt) n
  if next.valid && idx == next.index then
    return receiveOn now (&mut next) (&rx.datagram) (&mut pkt) n
  return 4096

mp prove takeTransport by
  mp_vcgen
  all_goals
    (try simp only [takeTransport.Pre, takeTransport.Post, le32At.Pre, onCurrent.Pre,
      onCurrent.Post, receiveOn.Pre, receiveOn.Post] at *)
    first | done | exact True.intro | contradiction | assumption | omega |
      (refine ⟨?_, ?_, ?_⟩ <;> first | assumption | rfl | (left; omega) | (right; rfl) | omega) |
      grind

-- Open the transport message of `n` bytes in `rx` as `takeTransport` does, and make the waiting
-- session current when its first message holds: the packet's length, or 4096 when it is refused.
set_option mp.autoProve false in
mp def receiveTransport (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (rx : &Rx)
    (pkt : &mut Arr UInt8 2048) (n : usize) requires n ≤ 2048 ∧ slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (result ≤ 2016 ∨ result = 4096) ∧
      (peerMon slot (ctxOf iface rx)).run peer.mon.phase events = some peer'.mon.phase :
    usize := do
  let waiting := forNext (&peer.cur) (&peer.prev) (&peer.next) (&rx.datagram)
  let got := takeTransport iface.now (&iface.limits) (&mut peer.cur) (&mut peer.prev)
    (&mut peer.next) (&mut peer.timers) (&rx) (&mut pkt) n
  if rx.datagram[0] != 4 || got == 4096 || !waiting || !peer.mon.responded then
    return got
  confirm (&iface) slot (&mut peer) (&rx)
  return got

mp prove receiveTransport by
  intro ctx meets world
  have h_confirm := fun iface slot peer rx w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.confirm" confirm.coreSpec
        (by simp [receiveTransport.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, rx) w
  dsimp only at h_confirm
  mp_vcgen [h_confirm]
  all_goals try clear h_confirm meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Bool.and_eq_true, receiveTransport.sig, confirm.sig] at *)
    (try simp only [receiveTransport.Pre, receiveTransport.Post, forNext.Pre, takeTransport.Pre,
      takeTransport.Post, confirm.Pre, confirm.Post, Peer.Inv, Session.Covers,
      Bool.not_eq_true'] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all) |
      grind [Peer.Inv, Session.Covers]

-- The length of the IPv4 or IPv6 packet of at most `got` bytes in `pkt` from its header, or 0 when
-- it is neither or longer than `got`.
set_option mp.autoProve false in
mp def packetLen (pkt : &Arr UInt8 2048) (got : usize) requires got ≤ 2016
    ensures result ≤ got : usize := do
  if got < 20 || pkt[0] < 64 || pkt[0] > 111 || (pkt[0] > 79 && pkt[0] < 96) then
    return 0
  let mut len : usize := pkt[2].toUsize * 256 + pkt[3].toUsize
  if pkt[0] ≥ 96 then
    len := 40 + pkt[4].toUsize * 256 + pkt[5].toUsize
  if len < 20 || len > got then
    return 0
  return len

mp prove packetLen by
  mp_vcgen
  all_goals
    (try simp only [packetLen.Pre, packetLen.Post, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax] at *)
    first | done | exact True.intro | omega | grind only [UInt8.toNat_lt]

-- Write the packet of `got` bytes in `pkt` to the device `fd` when it is an IPv4 or IPv6 packet,
-- trimmed to the length its header gives, whose source the routing table `routes` gives to the
-- peer in slot `slot`.
set_option mp.autoProve false in
mp def deliver (fd : UInt64) (routes : &Routes) (slot : UInt64) (pkt : &Arr UInt8 2048)
    (got : usize) requires got ≤ 2016 ensures Trace.Always Quiet events : Unit := do
  let len := packetLen (&pkt) got
  if len == 0 || pkt[0] ≥ 112 then
    return
  let mut k : Key := ⟨false, 0, 0⟩
  if !srcKey (&pkt) len (&mut k) then
    return
  if lookup (&routes) (&k) != slot then
    return
  writeDev fd (&pkt) len

mp prove deliver by
  intro ctx meets world
  have h_write := fun fd pkt len w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.writeDev"
        writeDev.coreSpec (by simp [deliver.specs]))
      (by intro a b _; exact Subsingleton.elim a b) (fd, pkt, len) w
  dsimp only at h_write
  mp_vcgen [h_write]
  all_goals try clear h_write meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    have := Millipede.Effect.pow_bits_ge ctx.width
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, deliver.sig, writeDev.sig] at *)
    (try simp only [deliver.Pre, deliver.Post, packetLen.Pre, packetLen.Post, srcKey.Pre,
      lookup.Pre, writeDev.Pre, writeDev.Post, UInt8.le_iff_toNat_le, beq_iff_eq] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all [Trace.always_nil]) |
      grind [Quiet, Trace.always_nil]

-- The peer roams: a message that holds, from the IPv4 address in `rx`, moves its endpoint there.
set_option mp.autoProve false in
mp def roam (rx : &Rx) (endpoint : &mut Arr UInt8 16) : Unit := do
  if rx.src[0] == 2 then
    endpoint := rx.src

mp prove roam by
  mp_vcgen
  all_goals
    (try simp only [roam.Pre, roam.Post] at *)
    first | done | exact True.intro | omega

-- Take the datagram of `n` bytes in `rx` as a transport message for the peer in slot `slot`, take
-- the address it came from as the peer's endpoint when it holds, and deliver the packet it
-- carries.
set_option mp.autoProve false in
public mp def onTransport (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (rx : &Rx)
    (bufs : &mut Bufs) (n : usize) requires n ≤ 2048 ∧ slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  let got := receiveTransport (&iface) slot (&mut peer) (&rx) (&mut bufs.pkt) n
  if got == 4096 then
    return
  roam (&rx) (&mut peer.conf.endpoint)
  if got == 0 then
    return
  deliver iface.dev (&iface.routes) slot (&bufs.pkt) got

mp prove onTransport by
  intro ctx meets world
  have h_recv := fun iface slot peer rx pkt n w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.receiveTransport"
        receiveTransport.coreSpec (by simp [onTransport.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, rx, pkt, n) w
  have h_deliv := fun fd routes slot pkt got w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.deliver"
        deliver.coreSpec (by simp [onTransport.specs]))
      (by intro a b _; exact Subsingleton.elim a b) (fd, routes, slot, pkt, got) w
  dsimp only at h_recv h_deliv
  mp_vcgen [h_recv, h_deliv]
  all_goals try clear h_recv h_deliv meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    have := Millipede.Effect.pow_bits_ge ctx.width
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, onTransport.sig, receiveTransport.sig, deliver.sig] at *)
    (try simp only [onTransport.Pre, onTransport.Post, receiveTransport.Pre, receiveTransport.Post,
      roam.Pre, deliver.Pre, deliver.Post, Peer.Inv, beq_iff_eq] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      grind [inv_conf, Peer.Inv, List.append_nil, List.append_assoc]

end Millipede.Examples.Wg

mp unit
