module

public import Millipede.Examples.WgSend
public import Millipede.Examples.WgCookie
public import Millipede.Examples.WgRoute

/-!
# What the WireGuard peer does with a datagram

The functions of this module take the datagram received, `Rx`, for one peer: a response to the
peer's initiation, an initiation from the peer, or a transport message in one of its sessions.
Each states in its contract the run of the peer's monitor `peerMon` of `Examples/WgProto.lean`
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

-- Read a packet from the device `fd` into `pkt`: its length, or a number above 2048 on an error,
-- such as when none is waiting.
attribute [local grind =] Quiet in
mp def readDev (fd : UInt64) (pkt : &mut Arr UInt8 2048) ensures Trace.Always Quiet events :
    usize := do
  return sysRead fd (&mut pkt[0...<2048])

/-- The first of the first `k` bytes of a list, for `k` at least 1, is its first. -/
theorem headD_take_of_pos {l : List UInt8} {k : Nat} (hk : 0 < k) :
    (l.take k).headD 0 = l.headD 0 := by
  cases l <;> cases k <;> simp_all

-- Write the IPv4 or IPv6 packet in the first `len` bytes of `pkt` to the device `fd`. Its first
-- byte, below 112, is not that of a session's start.
attribute [local grind =] Quiet startsSession headD_take_of_pos List.drop_zero in
mp def writeDev (fd : UInt64) (pkt : &Arr UInt8 2048) (len : usize)
    requires 1 ≤ len ∧ len ≤ 2048 ∧ pkt[0] < 112 ensures Trace.Always Quiet events : Unit := do
  let _ := sysWrite fd (&pkt[0...<len])

/-! ## Sessions -/

/-- A peer whose configuration changes stays consistent with the monitor. -/
public theorem inv_conf (p : Peer) (c : PeerConf) : ({ p with conf := c } : Peer).Inv = p.Inv :=
  rfl



-- Forget every counter received.
mp def resetWindow (w : &mut Window) : Unit := do
  clearFrom (&mut w) 2048
  w.next := 0

-- Start the session `s` with the keys `keys`, this peer's index `index`, the other peer's index
-- `remote` and the time `now`.
mp def startSession (s : &mut Session) (keys : &KeyPair) (index : UInt64) (remote : UInt64)
    (now : UInt64) ensures s'.valid = true ∧ s'.sendNext = 0 : Unit := do
  s.valid := true
  s.keys := keys
  s.index := index
  s.remote := remote
  s.sendNext := 0
  s.born := now
  resetWindow (&mut s.window)

-- Check the response in the first 92 bytes of `d` to the initiation of `hs`, made with the private
-- key `priv` to the peer of `conf`, and keep the keys it derives in `keys`: false when it does not
-- hold.
mp def consumeResp (priv : &Arr UInt8 32) (conf : &PeerConf) (hs : &Handshake)
    (d : &Arr UInt8 2048) (keys : &mut KeyPair) : Bool := do
  return consume (&conf.statics) (&priv) (&conf.psk) (&hs.eph) (&hs.ck) (&hs.h) (&d[0...<92])
    (&mut keys.send) (&mut keys.recv)

-- Start the session of the keys in `bufs.keys` from the response in `rx`, after writing
-- `session PP i N` to standard output, and keep the session before it for receiving.
attribute [local grind =] Mon.phase Peer.Inv Session.Covers ctxOf startStep in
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

-- Take the datagram of `n` bytes in `rx` as a response: when it answers the initiation in progress
-- and holds, start its session and send the session's first message, empty.
attribute [local grind =] Peer.Inv in
mp def onResponse (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (rx : &Rx)
    (bufs : &mut Bufs) (n : usize) requires n ≤ 2048 ∧ slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  if rx.datagram[0] != 2 || n != 92 || !peer.hs.active || !peer.mon.pending ||
      peer.mon.sentAt ≥ iface.recvs then
    return
  if le32At (&rx.datagram) 8 != peer.hs.sender then
    return
  if !consumeResp (&iface.priv) (&peer.conf) (&peer.hs) (&rx.datagram) (&mut bufs.keys) then
    return
  install (&iface) slot (&mut peer) (&rx) (&bufs)
  let _ := sendData (&iface) slot (&mut peer) (&mut bufs) 0

/-! ## Initiations -/

-- Whether the two keys `a` and `b` are the same.
mp def sameKey (a : &Arr UInt8 32) (b : &Arr UInt8 32) : Bool := do
  let mut same := true
  for i in 0...<32 do
    if a[i] != b[i] then
      same := false
  return same

-- Whether the initiation in the first 148 bytes of `d` carries the first MAC of the interface
-- whose public key is `pub`.
mp def initMacOk (pub : &Arr UInt8 32) (d : &Arr UInt8 2048) : Bool :=
  mac1Ok (&pub) (&d[0...<148])

-- Check the initiation in the first 148 bytes of `d` to the interface of the keys `priv` and
-- `pub`, and keep what it carries in `init`: false when it does not hold.
mp def takeInit (priv : &Arr UInt8 32) (pub : &Arr UInt8 32) (d : &Arr UInt8 2048)
    (init : &mut Init) : Bool :=
  consumeInit (&priv) (&pub) (&d[0...<148]) (&mut init)

-- Make the response to the initiation in `bufs.init` with a new ephemeral key and the index
-- `index`, read from `bufs.rnd`, into `bufs.hs`, and its keys into `bufs.keys`: false when a
-- shared secret is zero.
mp def makeResponse (psk : &Arr UInt8 32) (bufs : &mut Bufs) (index : UInt64) : Bool := do
  let mut eph : Arr UInt8 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  takeEph (&mut eph) (&bufs.rnd)
  return respond (&psk) (&eph) (&bufs.init) index (&mut bufs.hs) (&mut bufs.keys.send)
    (&mut bufs.keys.recv)

/-- The monitor of a peer takes a response sent to it, after an initiation received, by noting
it. -/
theorem run_resp {i : Nat} {c : Ctx} {p : PeerPhase} {e : Event} (name : e.call.name = sendName)
    (kind : kindOf e = 2) (tag : tagOf e = i) (last : c.last = 1) :
    (peerMon i c).run p [e] = some { p with responded := true } := by
  simp [peerMon, name, kind, tag, sendStep, last]

-- Send the response in `bufs.hs` to the peer in slot `slot` at `addr`, note it in `mon`, and keep
-- its session, with this peer's index `index`, in `next`.
attribute [local grind =] Mon.phase ctxOf run_resp in
mp def sendResponse (iface : &Iface) (slot : UInt64) (rx : &Rx) (mon : &mut Mon)
    (next : &mut Session) (bufs : &mut Bufs) (addr : &Arr UInt8 16) (index : UInt64)
    requires slot < 16 ∧ rx.datagram[0] = 1
    ensures mon'.live = mon.live ∧ mon'.next = mon.next ∧
      (peerMon slot (ctxOf iface rx)).run mon.phase events = some mon'.phase : Unit := do
  sendKind iface.udp (&mut bufs.hs) 92 (&addr) slot 2
  mon.responded := true
  startSession (&mut next) (&bufs.keys) index bufs.init.sender iface.now

-- Answer the initiation from the peer in slot `slot` in `bufs.init`, received from `rx.src`, when
-- its timestamp is later than the peer's last: send the response there, which becomes the peer's
-- endpoint, and keep the session in `next`. A handshake of the peer's own in progress is no longer
-- sent again, though its response is still taken, as boringtun does when two initiations cross.
attribute [local grind =] Peer.Inv Session.Covers in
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

-- Answer the initiation of `n` bytes in `rx`, checked and kept in `bufs.init`, when it is from the
-- peer in slot `slot`.
mp def onInit (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (rx : &Rx) (bufs : &mut Bufs)
    (n : usize) requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  if rx.datagram[0] != 1 || n != 148 then
    return
  if !sameKey (&bufs.init.peer) (&peer.conf.statics.peer) then
    return
  answerInit (&iface) slot (&mut peer) (&rx) (&mut bufs)

/-! ## Cookie replies -/

-- Take the datagram of `n` bytes in `d` as a cookie reply from the peer of `pc` to the initiation
-- whose first MAC `marks` keeps, and keep the cookie it carries in `marks` with the time `now`.
mp def onCookie (now : UInt64) (pc : &PeerConf) (marks : &mut Marks) (d : &Arr UInt8 2048)
    (n : usize) : Unit := do
  if n != 64 then
    return
  let mut key : Arr UInt8 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  cookieKey (&pc.statics.peer) (&mut key)
  if openCookie (&key) (&d[0...<64]) (&marks.mac1) (&mut marks.cookie) then
    marks.cookieAt := now

/-! ## Transport messages -/

-- Open the transport message of `n` bytes in `d` with the counter `c` under `key` into `pkt`.
mp def openPacket (key : &Arr UInt8 32) (c : UInt64) (d : &Arr UInt8 2048) (n : usize)
    (pkt : &mut Arr UInt8 2048) requires n ≤ 2048 ensures result ≤ 2016 ∨ result = 4096 :
    usize := do
  return openData (&key) c (&d[0...<n]) (&mut pkt)

-- Open the transport message of `n` bytes in `d` in the session `s` into `pkt` when its counter
-- is fresh and the session young enough, and record the counter: the packet's length, or 4096
-- when it is refused.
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

-- Make the session in `next`, for which a response was sent, current, after writing
-- `session PP r N`, and keep the current one for receiving.
attribute [local grind =] Mon.phase Peer.Inv Session.Covers ctxOf startStep in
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

-- Note a packet of `got` bytes received at `now` in the current session, born at `born`: owe a
-- keepalive for a packet that is not one, and ask for a new handshake when the session nears the
-- age at which its keys are used no more.
mp def noteReceived (now : UInt64) (limits : &Limits) (timers : &mut Timers) (born : UInt64)
    (got : usize) : Unit := do
  if got != 0 && !timers.keepaliveDue then
    timers.keepaliveDue := true
    timers.keepaliveAt := now +% limits.keepaliveTimeout
  if (now -% born) +% limits.keepaliveTimeout +% limits.rekeyTimeout ≥
      180000 then
    timers.wantHandshake := true

-- Open the transport message of `n` bytes in `d` in the current session `s` into `pkt`, and note
-- a packet received in `timers`: the packet's length, or 4096 when it is refused.
mp def onCurrent (now : UInt64) (limits : &Limits) (s : &mut Session) (timers : &mut Timers)
    (d : &Arr UInt8 2048) (pkt : &mut Arr UInt8 2048) (n : usize) requires n ≤ 2048
    ensures s'.valid = s.valid ∧ s'.sendNext = s.sendNext ∧ (result ≤ 2016 ∨ result = 4096) :
    usize := do
  let got := receiveOn now (&mut s) (&d) (&mut pkt) n
  if got != 4096 then
    noteReceived now (&limits) (&mut timers) s.born got
  return got

-- Whether the transport message in `d` is for the session waiting in `next`: its index is that
-- session's and neither that of `cur` nor that of `prev`.
mp def forNext (cur : &Session) (prev : &Session) (next : &Session) (d : &Arr UInt8 2048) :
    Bool := do
  let idx := le32At (&d) 4
  return !(cur.valid && idx == cur.index) && !(prev.valid && idx == prev.index) && next.valid &&
    idx == next.index

-- Open the transport message of `n` bytes in `rx` in the session whose index it carries, the
-- current `cur`, the previous `prev` or the waiting `next`: the packet's length, or 4096 when it is
-- refused. It takes the sessions and the timers rather than the peer, whose many `Bool` fields the
-- check of its caller's safety would split on.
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

-- Open the transport message of `n` bytes in `rx` as `takeTransport` does, and make the waiting
-- session current when its first message holds: the packet's length, or 4096 when it is refused.
attribute [local grind =] Peer.Inv Session.Covers in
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

-- The length of the IPv4 or IPv6 packet of at most `got` bytes in `pkt` from its header, or 0 when
-- it is neither or longer than `got`.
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

-- Write the packet of `got` bytes in `pkt` to the device `fd` when it is an IPv4 or IPv6 packet,
-- trimmed to the length its header gives, whose source the routing table `routes` gives to the
-- peer in slot `slot`.
attribute [local grind =] Quiet in
attribute [local grind .] Trace.always_nil in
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

-- The peer roams: a message that holds, from the IPv4 address in `rx`, moves its endpoint there.
mp def roam (rx : &Rx) (endpoint : &mut Arr UInt8 16) : Unit := do
  if rx.src[0] == 2 then
    endpoint := rx.src

-- Take the datagram of `n` bytes in `rx` as a transport message for the peer in slot `slot`, take
-- the address it came from as the peer's endpoint when it holds, and deliver the packet it
-- carries.
attribute [local grind =] inv_conf in
mp def onTransport (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (rx : &Rx)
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

end Millipede.Examples.Wg

mp unit
