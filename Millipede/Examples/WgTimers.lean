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
public mp def resend (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (bufs : &mut Bufs)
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
public mp def startWanted (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (bufs : &mut Bufs)
    requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ ∀ c, c.recvs = iface.recvs.toNat →
      (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase : Unit := do
  if peer.hs.active || !peer.timers.wantHandshake then
    return
  peer.timers.wantHandshake := false
  peer.hs.startedAt := iface.now
  initiate (&iface) slot (&mut peer) (&mut bufs)

-- Keep the packet of `len` bytes in `bufs.pkt` for the peer in slot `slot`, which no session of
-- the peer can carry, in `bufs.held` in place of any kept before, to send once a session can, as
-- the kernel's WireGuard keeps its staged packets.
public mp def holdPacket (bufs : &mut Bufs) (slot : UInt64) (len : usize) : Unit := do
  bufs.held := bufs.pkt
  bufs.heldLen := len.toUInt64
  bufs.heldFor := slot

-- Send the packet kept in `bufs.held` for the peer in slot `slot` once its current session can
-- carry it.
attribute [local grind =] Peer.Inv in
public mp def sendHeld (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (bufs : &mut Bufs)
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
public mp def passiveKeepalive (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (bufs : &mut Bufs)
    requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ ∀ c, (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase :
    Unit := do
  if !peer.timers.keepaliveDue || peer.timers.keepaliveAt > iface.now then
    return
  peer.timers.keepaliveDue := false
  let _ := sendData (&iface) slot (&mut peer) (&mut bufs) 0

-- Send the persistent keepalive when nothing was sent for its interval.
public mp def persistentKeepalive (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (bufs : &mut Bufs)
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
public mp def wakeIn (now : UInt64) (rekeyTimeout : UInt64) (hs : &Handshake) (timers : &Timers)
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
