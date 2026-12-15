module

public import Millipede.Examples.WgSend

/-!
# The WireGuard peer's timers

The functions of this module run the timers of one peer: the initiation sent again when its
response is late, the handshake asked for when a session ages or a packet finds none, and the
keepalives. Each states in its contract the run of the peer's monitor `peerMon` of
`Examples/WgProto.lean` over its events, for any datagrams received whose count is the interface's,
and that the peer stays consistent with the monitor, `Peer.Inv`.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys

-- Resend the initiation when its response is late, or give the handshake up when it has been
-- tried for `rekeyAttemptTime` or crossed one of the peer's.
attribute [local grind =] Peer.Inv in
mp def resend (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (bufs : &mut Bufs)
    requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ ∀ c, c.recvs = iface.recvs.toNat →
      (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase : Unit := do
  if !peer.hs.active ||
      iface.now -% peer.hs.sentAt < iface.limits.rekeyTimeout +% peer.timers.jitter then
    return
  if !peer.hs.retry || iface.now -% peer.hs.startedAt ≥ iface.limits.rekeyAttemptTime then
    peer.hs.active := false
    peer.timers.wantHandshake := false
    return
  initiate (&iface) slot (&mut peer) (&mut bufs)

-- Start a handshake that is asked for, when none is in progress.
attribute [local grind =] Peer.Inv in
mp def startWanted (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (bufs : &mut Bufs)
    requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ ∀ c, c.recvs = iface.recvs.toNat →
      (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase : Unit := do
  if peer.hs.active || !peer.timers.wantHandshake then
    return
  peer.timers.wantHandshake := false
  peer.hs.startedAt := iface.now
  initiate (&iface) slot (&mut peer) (&mut bufs)

-- Write `wg: peer PP has no session; holding a packet for a handshake` to standard error, where
-- `PP` is the slot `slot` in two digits, or `has no session or endpoint` when the peer has no
-- endpoint, `reach`, to start a handshake with: a note for the reader of the log, which the
-- monitor ignores.
attribute [local grind =] Quiet startsSession Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
mp def logHeld (slot : UInt64) (reach : Bool) ensures Trace.Always Quiet events : Unit := do
  let mut buf : Arr UInt8 64 :=
    "wg: peer 00 has no session; holding a packet for a handshake\n" ++ .replicate _ 0
  let mut len : usize := 61
  if !reach then
    buf := "wg: peer 00 has no session or endpoint; holding a packet\n" ++ .replicate _ 0
    len := 57
  buf[9] := lowByte (48 + slot / 10 % 10)
  buf[10] := lowByte (48 + slot % 10)
  -- the first byte, `w`, stated again for the monitor
  buf[0] := 119
  let _ := sysWrite 2 (&buf[0...<len])

-- Copy the packet of `len` bytes in `bufs.pkt` for the peer in slot `slot` to `bufs.held`.
mp def keepPacket (bufs : &mut Bufs) (slot : UInt64) (len : usize) : Unit := do
  bufs.held := bufs.pkt
  bufs.heldLen := len.toUInt64
  bufs.heldFor := slot

-- Keep the packet of `len` bytes in `bufs.pkt`, which no session of the peer in slot `slot` can
-- carry, in `bufs.held` in place of any kept before, to send once a session can, as the kernel's
-- WireGuard keeps its staged packets. The first packet kept writes a note to standard error,
-- saying whether the peer has an endpoint, `reach`, to start a handshake with.
attribute [local grind =] Trace.always_append in
attribute [local grind .] Trace.always_nil in
mp def holdPacket (slot : UInt64) (reach : Bool) (bufs : &mut Bufs) (len : usize)
    ensures Trace.Always Quiet events : Unit := do
  if bufs.heldLen == 0 then
    logHeld slot reach
  keepPacket (&mut bufs) slot len

-- Send the packet kept in `bufs.held` for the peer in slot `slot` once its current session can
-- carry it.
attribute [local grind =] Peer.Inv in
mp def sendHeld (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (bufs : &mut Bufs)
    requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ ∀ c, (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase :
    Unit := do
  let len := bufs.heldLen
  if len == 0 || len > 2000 || bufs.heldFor != slot || !canSend (&iface) (&peer.cur) then
    return
  bufs.heldLen := 0
  bufs.pkt := bufs.held
  let _ := sendData (&iface) slot (&mut peer) (&mut bufs) len.toUsize

-- Send the keepalive owed for a packet received.
attribute [local grind =] Peer.Inv in
mp def passiveKeepalive (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (bufs : &mut Bufs)
    requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ ∀ c, (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase :
    Unit := do
  if !peer.timers.keepaliveDue || peer.timers.keepaliveAt > iface.now then
    return
  peer.timers.keepaliveDue := false
  let _ := sendData (&iface) slot (&mut peer) (&mut bufs) 0

-- Send the persistent keepalive when nothing was sent for its interval.
mp def persistentKeepalive (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (bufs : &mut Bufs)
    requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ ∀ c, (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase :
    Unit := do
  if peer.conf.keepalive == 0 || !peer.cur.valid ||
      iface.now -% peer.timers.lastSent < peer.conf.keepalive then
    return
  let _ := sendData (&iface) slot (&mut peer) (&mut bufs) 0

-- The milliseconds from `now` until `due`, or 0 when it has passed.
mp def waitFor (now : UInt64) (due : UInt64) : UInt64 := if due ≤ now then 0 else due - now

-- The milliseconds from `now` until the next timer of the handshake `hs` or of `timers` is due, at
-- most `wait`, where `rekeyTimeout` is the wait for a response, `keepalive` the persistent
-- keepalive's interval and `current` whether a session is current. It takes neither the interface
-- nor the peer, whose many `Bool` fields the check of its callers' safety would split on.
mp def wakeIn (now : UInt64) (rekeyTimeout : UInt64) (hs : &Handshake) (timers : &Timers)
    (keepalive : UInt64) (current : Bool) (wait : UInt64) : UInt64 := do
  let mut w := wait
  if hs.active then
    let t := waitFor now (hs.sentAt +% rekeyTimeout +% timers.jitter)
    if t < w then
      w := t
  if timers.keepaliveDue then
    let t := waitFor now timers.keepaliveAt
    if t < w then
      w := t
  if keepalive != 0 && current then
    let t := waitFor now (timers.lastSent +% keepalive)
    if t < w then
      w := t
  if timers.wantHandshake then
    w := 0
  return w

end Millipede.Examples.Wg

mp unit
