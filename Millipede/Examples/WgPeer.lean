module

public import Millipede.Examples.WgHandshake
public import Millipede.Examples.WgTransport
public import Millipede.Examples.WgIo

/-!
# What the WireGuard peer does with one datagram, one packet or one timer

The functions of this module take the interface, the peer and the buffers of the root of `wg` and
do one thing each: send a transport message, send an initiation, take a response, take a transport
message, take a packet from the device, or run the timers. Each states in its contract the run of
the monitor `protocol` over its events, from the state `mon` holds before it to the state it holds
after it, and that the peer stays consistent with the monitor, `Peer.Inv`, so that the reactor's
step in `Examples/Wg.lean` is a loop over them.

A session starts when a response to the initiation in progress holds: `install` writes
`session N` to standard output, the event at which the monitor starts a session, moves the current
session to the previous slot, where its messages are still received, and takes the new keys, and
the first transport message of the session follows at once. A transport message received is
checked against the window of its session's counters before it is opened, and recorded after, so
each counter is accepted at most once, and the packet it carries is written to the device when it
is an IPv4 packet from a network the peer may send from. An empty one is a keepalive.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys Millipede.Lib.Args Millipede.Examples.X25519

/-! ## Events -/

/-- The first byte of a buffer is the head of its bytes. -/
theorem getElem_zero_eq_2048 (v : Vector UInt8 2048) : v[0] = v.toList.headD 0 :=
  getElem_zero_eq v (by decide)

/-- Bytes laid over a buffer whose first byte is 0 begin with the first of them, or with 0 when
there are none. -/
theorem headD_layBytes {l out : List UInt8} (zero : l.headD 0 = 0) (full : l ≠ []) :
    (Core.layBytes l out).headD 0 = out.headD 0 := by
  cases l with
  | nil => exact absurd rfl full
  | cons a l => cases out <;> simp_all [Core.layBytes]

-- Send the first `len` bytes of `out` on `fd` to `addr`, in one event whose first 16 bytes are
-- those of `out`.
attribute [local grind =] take_take_append in
mp def sendOut (fd : UInt64) (out : &Arr UInt8 2048) (len : usize) (addr : &Arr UInt8 16)
    requires 16 ≤ len ∧ len ≤ 2048
    ensures ∃ e, events = [e] ∧ e.call.name = .syscall 44 ∧
      e.call.bytesIn.take 16 = out.toList.take 16 : usize := do
  return sysSendTo fd (&out[0...<len]) 0 (&addr[0...<16])

-- Send the initiation in the first 148 bytes of `msg` on `fd` to `addr`, in one event whose first
-- 16 bytes are those of `msg`.
attribute [local grind =] take_take_append in
mp def sendInit (fd : UInt64) (msg : &Arr UInt8 256) (addr : &Arr UInt8 16)
    ensures ∃ e, events = [e] ∧ e.call.name = .syscall 44 ∧
      e.call.bytesIn.take 16 = msg.toList.take 16 : usize := do
  return sysSendTo fd (&msg[0...<148]) 0 (&addr[0...<16])

-- Receive a datagram on `fd` into `d` and its sender's address into `src`: its length, or a
-- number above 2048 on an error, such as when none is waiting. The first byte of `d` is the
-- datagram's, or 0 when it is empty.
attribute [local grind =] getElem_zero_eq_2048 headD_layBytes in
mp def receive (fd : UInt64) (d : &mut Arr UInt8 2048) (src : &mut Arr UInt8 16)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_recvfrom" ∧
      d'[0] = e.answer.bytesOut.headD 0 : usize := do
  d[0] := 0
  return recvFrom fd (&mut d[0...<2048]) (&mut src[0...<16])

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

-- Write the IPv4 packet in the first `len` bytes of `pkt` to the device `fd`. Its first byte,
-- below 80, is not that of a session's start.
attribute [local grind =] Quiet startsSession headD_take_of_pos List.drop_zero in
mp def writeDev (fd : UInt64) (pkt : &Arr UInt8 2048) (len : usize)
    requires 1 ≤ len ∧ len ≤ 2048 ∧ pkt[0] < 80 ensures Trace.Always Quiet events : Unit := do
  let _ := sysWrite fd (&pkt[0...<len])

-- Write `session N` to standard output, where `N` is `count`: the event at which the monitor starts
-- a session.
attribute [local grind =] startsSession in
mp def logSession (count : UInt64)
    ensures ∃ e, events = [e] ∧ e.call.name = .syscall 1 ∧ startsSession e = true : Unit := do
  let mut buf : Arr UInt8 32 := #v['s', 'e', 's', 's', 'i', 'o', 'n', ' ', 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut digits : Arr UInt8 20 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let first := decimal count (&mut digits)
  let mut pos : usize := 8
  for k in 0...<20 invariant pref _ => 8 ≤ pos' ∧ pos' ≤ 8 + pref.length do
    if first ≤ k then
      buf[pos] := digits[k]
      pos := pos + 1
  buf[pos] := 10
  -- the first byte, `s`, stated again for the monitor
  buf[0] := 115
  let _ := sysWrite 1 (&buf[0...<pos + 1])

/-! ## The monitor's events -/

-- Note a datagram that `response` says is of a response's type, as the monitor notes it.
mp def noteType (mon : &mut Mon) (response : Bool)
    ensures mon'.answered = (mon.answered || (mon.pending && response)) ∧
      mon'.pending = mon.pending ∧ mon'.live = mon.live ∧ mon'.next = mon.next : Unit := do
  if mon.pending && response then
    mon.answered := true

-- Receive a datagram on `fd` into the buffers and note it in the peer's `mon` as the monitor
-- notes it: its length, or a number above 2048 on an error.
attribute [local grind =] Mon.phase receivesResponse Peer.Inv Session.Covers Handshake.Waits in
mp def takeDatagram (fd : UInt64) (bufs : &mut Bufs) (peer : &mut Peer) requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : usize := do
  let n := receive fd (&mut bufs.datagram) (&mut bufs.src)
  noteType (&mut peer.mon) (bufs.datagram[0] == 2)
  return n

/-! ## Sending -/

-- Zero the bytes of `pkt` after its first `len` up to the next multiple of 16: that multiple.
mp def pad (pkt : &mut Arr UInt8 2048) (len : usize) requires len ≤ 2000
    ensures len ≤ result ∧ result ≤ 2000 : usize := do
  let padded := (len + 15) / 16 * 16
  for k in 0...<16 do
    if len + k < padded then
      pkt[len + k] := 0
  return padded

-- Seal the first `len` bytes of `pkt` as the next transport message of the session `s` into
-- `out`: its length, or 0 when it does not fit.
mp def sealPacket (s : &Session) (pkt : &Arr UInt8 2048) (len : usize) (out : &mut Arr UInt8 2048)
    requires len ≤ 2016
    ensures result = 0 ∨ (32 ≤ result ∧ result ≤ 2048 ∧
      out'.toList.take 16 = header s.remote.toNat s.sendNext.toNat) : usize := do
  return sealData (&s.keys.send) s.remote s.sendNext (&pkt[0...<len]) (&mut out)

-- Send the transport message of `n` bytes in `out`, sealed in the session `s` with its next
-- counter, on `fd` to `addr`, and count it in `s` and in the monitor's state `mon`.
attribute [local grind =] Mon.phase Session.Covers kindOf counterOf decodeLE_header_u64 in
mp def sendCounted (fd : UInt64) (out : &Arr UInt8 2048) (n : usize) (addr : &Arr UInt8 16)
    (s : &mut Session) (mon : &mut Mon)
    requires 16 ≤ n ∧ n ≤ 2048 ∧ out.toList.take 16 = header s.remote.toNat s.sendNext.toNat ∧
      s.valid = true ∧ s.Covers mon ∧ s.sendNext.toNat < rejectAfterMessages
    ensures s'.Covers mon' ∧ s'.valid = s.valid ∧ mon'.pending = mon.pending ∧
      protocol.run mon.phase events = some mon'.phase : Unit := do
  let c := s.sendNext
  let _ := sendOut fd (&out) n (&addr)
  mon.next := c + 1
  s.sendNext := c + 1

-- Whether the session `s` may still send: it holds keys that have sent fewer than
-- `rejectAfterMessages` messages and are younger than 180 seconds.
mp def canSend (iface : &Iface) (s : &Session)
    ensures result = true → s.valid = true ∧ s.sendNext.toNat < rejectAfterMessages : Bool := do
  return s.valid && s.sendNext < 0xFFFFFFFFFFFFDFFF && iface.now -% s.born < 180000

-- Note in `timers` a message sent in the session `s`, and ask for a new handshake when the session
-- has sent `rekeyAfterMessages` messages or is `rekeyAfterTime` old.
mp def noteSent (iface : &Iface) (s : &Session) (timers : &mut Timers) : Unit := do
  timers.lastSent := iface.now
  timers.keepaliveDue := false
  if s.sendNext ≥ iface.limits.rekeyAfterMessages ||
      iface.now -% s.born ≥ iface.limits.rekeyAfterTime then
    timers.wantHandshake := true

-- Send the first `len` bytes of `bufs.pkt` as the next transport message of the current session:
-- false, after asking for a new handshake, when there is no session, or its keys are too old or
-- have sent too many messages.
attribute [local grind =] Peer.Inv Handshake.Waits in
mp def sendData (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) (len : usize)
    requires len ≤ 2000 ∧ peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Bool := do
  if !canSend (&iface) (&peer.cur) then
    peer.timers.wantHandshake := true
    return false
  let padded := pad (&mut bufs.pkt) len
  let n := sealPacket (&peer.cur) (&bufs.pkt) padded (&mut bufs.out)
  if n == 0 then
    return false
  sendCounted iface.udp (&bufs.out) n (&peer.conf.endpoint) (&mut peer.cur) (&mut peer.mon)
  noteSent (&iface) (&peer.cur) (&mut peer.timers)
  return true

-- Take the first 32 bytes of `rnd` as the ephemeral key `eph`.
mp def takeEph (eph : &mut Arr UInt8 32) (rnd : &Arr UInt8 64) : Unit := do
  for i in 0...<32 do
    eph[i] := rnd[i]

-- Make a new initiation to the peer of `pc` in `msg`, with a new ephemeral key, index and delay in
-- `hs` from the random bytes read into `rnd`: false, after the exit, when the random bytes or the
-- clock cannot be read or the peer's key is bad.
attribute [local grind =] Quiet Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
mp def prepare (iface : &Iface) (pc : &PeerConf) (hs : &mut Handshake) (rnd : &mut Arr UInt8 64)
    (msg : &mut Arr UInt8 256) ensures hs'.active = hs.active ∧ Trace.Always Quiet events :
    Bool := do
  let gotRandom := readRandom iface.rand (&mut rnd) 37
  let mut tsp : Arr UInt8 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let gotTime := readTimespec 0 (&mut tsp)
  if !gotRandom || !gotTime then
    let what : Arr UInt8 27 := #v['c', 'a', 'n', 'n', 'o', 't', ' ', 'r', 'e', 'a', 'd', ' ', 'r',
      'a', 'n', 'd', 'o', 'm', ' ', 'o', 'r', ' ', 'c', 'l', 'o', 'c', 'k']
    fail (&what[0...<27]) 1
    return false
  let mut ts : Arr UInt8 12 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  tai64n (&tsp) (&mut ts)
  takeEph (&mut hs.eph) (&rnd)
  let sender := rnd[32].toUInt64 ||| (rnd[33].toUInt64 <<< 8) ||| (rnd[34].toUInt64 <<< 16) |||
    (rnd[35].toUInt64 <<< 24)
  if !initiation (&pc.statics) (&iface.priv) (&hs.eph) sender (&ts) (&mut hs.ck) (&mut hs.h)
      (&mut msg) then
    let what : Arr UInt8 12 := #v['b', 'a', 'd', ' ', 'p', 'e', 'e', 'r', ' ', 'k', 'e', 'y']
    fail (&what[0...<12]) 1
    return false
  hs.sender := sender
  hs.jitter := rnd[36].toUInt64
  return true

-- Send a new initiation to the peer of `pc`, made in `bufs.hs`, and note it in `hs` and in the
-- monitor's state `mon`.
attribute [local grind =] Mon.phase Handshake.Waits kindOf in
mp def sendInitiation (iface : &Iface) (pc : &PeerConf) (hs : &mut Handshake) (mon : &mut Mon)
    (bufs : &mut Bufs) requires hs.Waits mon
    ensures hs'.Waits mon' ∧ mon'.live = mon.live ∧ mon'.next = mon.next ∧
      protocol.run mon.phase events = some mon'.phase : Unit := do
  if !prepare (&iface) (&pc) (&mut hs) (&mut bufs.rnd) (&mut bufs.hs) then
    return
  -- the initiation's type, which `initiation` wrote first, stated again for the monitor
  bufs.hs[0] := 1
  let _ := sendInit iface.udp (&bufs.hs) (&pc.endpoint)
  mon.pending := true
  mon.answered := false
  hs.active := true
  hs.sentAt := iface.now

-- Send a new initiation to the peer.
attribute [local grind =] Peer.Inv Session.Covers in
mp def initiate (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  sendInitiation (&iface) (&peer.conf) (&mut peer.hs) (&mut peer.mon) (&mut bufs)

/-! ## Receiving -/

-- Check the response in the first 92 bytes of `d` to the initiation of `hs`, made with the private
-- key `priv` to the peer of `conf`, and keep the keys it derives in `keys`: false when it does not
-- hold.
mp def consumeResp (priv : &Arr UInt8 32) (conf : &PeerConf) (hs : &Handshake)
    (d : &Arr UInt8 2048) (keys : &mut KeyPair) : Bool := do
  return consume (&conf.statics) (&priv) (&conf.psk) (&hs.eph) (&hs.ck) (&hs.h) (&d[0...<92])
    (&mut keys.send) (&mut keys.recv)

-- Forget every counter received.
mp def resetWindow (w : &mut Window) : Unit := do
  clearFrom (&mut w) 2048
  w.next := 0

-- Start the session `s` with the keys of `bufs.keys`, the index `index`, the peer's index at
-- bytes 4 to 8 of `bufs.datagram` and the time `now`.
mp def startSession (s : &mut Session) (bufs : &Bufs) (index : UInt64) (now : UInt64)
    ensures s'.valid = true ∧ s'.sendNext = 0 : Unit := do
  let remote := le32At (&bufs.datagram) 4
  s.valid := true
  s.keys := bufs.keys
  s.index := index
  s.remote := remote
  s.sendNext := 0
  s.born := now
  resetWindow (&mut s.window)

-- Start the session of the keys in `bufs.keys` from the response in `bufs.datagram`, after writing
-- `session N` to standard output, and keep the session before it for receiving.
attribute [local grind =] Mon.phase Peer.Inv Session.Covers Handshake.Waits in
mp def install (iface : &Iface) (peer : &mut Peer) (bufs : &Bufs)
    requires peer.mon.pending = true ∧ peer.mon.answered = true
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  peer.timers.sessions := peer.timers.sessions +% 1
  logSession peer.timers.sessions
  peer.prev := peer.cur
  startSession (&mut peer.cur) (&bufs) peer.hs.sender iface.now
  peer.hs.active := false
  peer.mon := ⟨false, false, true, 0⟩

-- Take the datagram of `n` bytes in `bufs.datagram` as a response: when it answers the initiation
-- in progress and holds, start its session and send the session's first message, empty.
attribute [local grind =] Peer.Inv Handshake.Waits in
mp def onResponse (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) (n : usize)
    requires n ≤ 2048 ∧ peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  if !peer.hs.active || !peer.mon.answered || n != 92 || bufs.datagram[0] != 2 then
    return
  let receiver := le32At (&bufs.datagram) 8
  if receiver != peer.hs.sender then
    return
  if !consumeResp (&iface.priv) (&peer.conf) (&peer.hs) (&bufs.datagram) (&mut bufs.keys) then
    return
  install (&iface) (&mut peer) (&bufs)
  let _ := sendData (&iface) (&mut peer) (&mut bufs) 0

-- Open the transport message of `n` bytes in `d` with the counter `c` under `key` into `pkt`.
mp def openPacket (key : &Arr UInt8 32) (c : UInt64) (d : &Arr UInt8 2048) (n : usize)
    (pkt : &mut Arr UInt8 2048) requires n ≤ 2048 ensures result ≤ 2016 ∨ result = 4096 :
    usize := do
  return openData (&key) c (&d[0...<n]) (&mut pkt)

-- Open the transport message of `n` bytes in `bufs.datagram` in the session `s` into `bufs.pkt`
-- when its counter is fresh and the session young enough, and record the counter: the packet's
-- length, or 4096 when it is refused.
mp def receiveOn (iface : &Iface) (s : &mut Session) (bufs : &mut Bufs) (n : usize)
    requires n ≤ 2048
    ensures s'.valid = s.valid ∧ s'.sendNext = s.sendNext ∧ s'.born = s.born ∧
      (result ≤ 2016 ∨ result = 4096) : usize := do
  let c := le64At (&bufs.datagram) 8
  if c ≥ 0xFFFFFFFFFFFFDFFF || iface.now -% s.born ≥ 180000 then
    return 4096
  if !fresh (&s.window) c then
    return 4096
  let got := openPacket (&s.keys.recv) c (&bufs.datagram) n (&mut bufs.pkt)
  if got == 4096 then
    return 4096
  mark (&mut s.window) c
  return got

-- Whether the IPv4 address `ip` is in one of the networks of `allowed`.
mp def allows (allowed : &Allowed) (ip : UInt64) : Bool := do
  let mut found := false
  for i in 0...<16 do
    if i.toUInt64 < allowed.count && ip &&& allowed.mask[i] == allowed.addr[i] then
      found := true
  return found

-- Write the packet of `got` bytes in `pkt` to the device `fd` when it is an IPv4 packet, trimmed to
-- the length its header gives, from a network of `allowed`.
attribute [local grind =] Quiet in
attribute [local grind .] Trace.always_nil in
mp def deliver (fd : UInt64) (allowed : &Allowed) (pkt : &Arr UInt8 2048) (got : usize)
    requires got ≤ 2016 ensures Trace.Always Quiet events : Unit := do
  if got < 20 || pkt[0] < 64 || pkt[0] > 79 then
    return
  let len := pkt[2].toUsize * 256 + pkt[3].toUsize
  if len < 20 || len > got then
    return
  let src := (pkt[12].toUInt64 <<< 24) ||| (pkt[13].toUInt64 <<< 16) |||
    (pkt[14].toUInt64 <<< 8) ||| pkt[15].toUInt64
  if !allows (&allowed) src then
    return
  writeDev fd (&pkt) len

-- Note a packet of `got` bytes received in the current session, born at `born`: owe a keepalive
-- for a packet that is not one, and ask for a new handshake when the session nears the age at
-- which its keys are used no more.
mp def noteReceived (iface : &Iface) (timers : &mut Timers) (born : UInt64) (got : usize) :
    Unit := do
  if got != 0 && !timers.keepaliveDue then
    timers.keepaliveDue := true
    timers.keepaliveAt := iface.now +% iface.limits.keepaliveTimeout
  if (iface.now -% born) +% iface.limits.keepaliveTimeout +% iface.limits.rekeyTimeout ≥
      180000 then
    timers.wantHandshake := true

-- Take the datagram of `n` bytes in `bufs.datagram` as a transport message, in the current or the
-- previous session by the index it carries, and deliver the packet it carries.
attribute [local grind =] Peer.Inv Session.Covers in
attribute [local grind .] Trace.always_nil in
mp def onTransport (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) (n : usize)
    requires n ≤ 2048 ∧ peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  if n < 32 || bufs.datagram[0] != 4 then
    return
  let idx := le32At (&bufs.datagram) 4
  let mut got : usize := 4096
  if peer.cur.valid && idx == peer.cur.index then
    got := receiveOn (&iface) (&mut peer.cur) (&mut bufs) n
    if got != 4096 then
      noteReceived (&iface) (&mut peer.timers) peer.cur.born got
  else if peer.prev.valid && idx == peer.prev.index then
    got := receiveOn (&iface) (&mut peer.prev) (&mut bufs) n
  if got == 4096 || got == 0 then
    return
  deliver iface.dev (&peer.conf.allowed) (&bufs.pkt) got

/-! ## One datagram, one packet, the timers -/

-- Take the datagram of `n` bytes in `bufs.datagram` as a response or as a transport message, by
-- its type. Each call of this module's functions on the peer is a function of its own, because
-- `grind` over a function that joins three of them took minutes, and over one that joins two takes
-- seconds.
mp def onDatagram (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) (n : usize)
    requires n ≤ 2048 ∧ peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  if bufs.datagram[0] == 2 then
    onResponse (&iface) (&mut peer) (&mut bufs) n
  else
    onTransport (&iface) (&mut peer) (&mut bufs) n

-- Receive one datagram and take it: false when none was waiting.
mp def netOnce (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Bool := do
  let n := takeDatagram iface.udp (&mut bufs) (&mut peer)
  if n > 2048 then
    return false
  onDatagram (&iface) (&mut peer) (&mut bufs) n
  return true

-- Read one packet from the device and send it to the peer, or ask for a handshake when no session
-- can carry it: false when none was waiting.
mp def devOnce (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Bool := do
  let n := readDev iface.dev (&mut bufs.pkt)
  if n > 2048 then
    return false
  if n == 0 || n > 2000 then
    return true
  let _ := sendData (&iface) (&mut peer) (&mut bufs) n
  return true

-- Resend the initiation when its response is late, or give the handshake up when it has been
-- tried for `rekeyAttemptTime`.
attribute [local grind =] Peer.Inv Handshake.Waits in
mp def resend (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  if !peer.hs.active ||
      iface.now -% peer.hs.sentAt < iface.limits.rekeyTimeout +% peer.hs.jitter then
    return
  if iface.now -% peer.hs.startedAt ≥ iface.limits.rekeyAttemptTime then
    peer.hs.active := false
    peer.timers.wantHandshake := false
    return
  initiate (&iface) (&mut peer) (&mut bufs)

-- Start a handshake that is asked for, when none is in progress.
attribute [local grind =] Peer.Inv Handshake.Waits in
mp def startWanted (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  if peer.hs.active || !peer.timers.wantHandshake then
    return
  peer.timers.wantHandshake := false
  peer.hs.startedAt := iface.now
  initiate (&iface) (&mut peer) (&mut bufs)

-- Run the timers of the handshake.
mp def retry (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  resend (&iface) (&mut peer) (&mut bufs)
  startWanted (&iface) (&mut peer) (&mut bufs)

-- Send the keepalive owed for a packet received.
attribute [local grind =] Peer.Inv Handshake.Waits in
mp def passiveKeepalive (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  if !peer.timers.keepaliveDue || peer.timers.keepaliveAt > iface.now then
    return
  peer.timers.keepaliveDue := false
  let _ := sendData (&iface) (&mut peer) (&mut bufs) 0

-- Send the persistent keepalive when nothing was sent for its interval.
mp def persistentKeepalive (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs)
    requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  if peer.conf.keepalive == 0 || !peer.cur.valid ||
      iface.now -% peer.timers.lastSent < peer.conf.keepalive then
    return
  let _ := sendData (&iface) (&mut peer) (&mut bufs) 0

-- Send the keepalives that are due.
mp def keepalives (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  passiveKeepalive (&iface) (&mut peer) (&mut bufs)
  persistentKeepalive (&iface) (&mut peer) (&mut bufs)

-- The milliseconds from `now` until `due`, or 0 when it has passed.
mp def waitFor (now : UInt64) (due : UInt64) : UInt64 := if due ≤ now then 0 else due - now

-- The milliseconds until the next timer of the handshake `hs` or of `timers` is due, at most 10
-- seconds, where `keepalive` is the persistent keepalive's interval and `current` whether a session
-- is current.
mp def wakeIn (iface : &Iface) (hs : &Handshake) (timers : &Timers) (keepalive : UInt64)
    (current : Bool) : UInt64 := do
  let mut wait : UInt64 := 10000
  if hs.active then
    let t := waitFor iface.now (hs.sentAt +% iface.limits.rekeyTimeout +% hs.jitter)
    if t < wait then
      wait := t
  if timers.keepaliveDue then
    let t := waitFor iface.now timers.keepaliveAt
    if t < wait then
      wait := t
  if keepalive != 0 && current then
    let t := waitFor iface.now (timers.lastSent +% keepalive)
    if t < wait then
      wait := t
  if timers.wantHandshake then
    wait := 0
  return wait

end Millipede.Examples.Wg

mp unit
