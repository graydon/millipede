module

public import Millipede.Examples.WgRecv
public import Millipede.Examples.WgTimers

/-!
# The table of WireGuard peers

`wg` keeps up to 16 peers in a table, the peer in slot `k` being the `k`th of the configuration
and the first `iface.peers` slots in use. The functions of this module find the peer a datagram
is for, by the receiver index it carries or, for an initiation, by the static key it opens to, and
run one function of `Examples/WgRecv.lean`, `Examples/WgSend.lean` or `Examples/WgTimers.lean` on
one peer of the table: they copy the peer out, run the function on the copy, and copy it back,
since a reference to an element of an array is passed only as a call's sole reference.

`view` reads the monitor's state from the table, the interface's count of datagrams received and
the latest datagram, and `view_lift` turns a run of one peer's monitor `peerMon` into a run of
`protocol` that moves that peer alone. `AllInv` says that every peer of the table is consistent
with the monitor.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys

/-- Every peer of the table is consistent with the monitor. -/
@[expose] public def AllInv (peers : Vector Peer 16) : Prop := ∀ j (h : j < 16), peers[j].Inv

/-- The state of the monitor with the interface's count of datagrams received, the latest
datagram `rx`, and the peers of the table. -/
@[expose] public def view (iface : Iface) (rx : Rx) (peers : Vector Peer 16) : Phase :=
  ⟨fun j => if h : j < 16 then peers[j].mon.phase else .idle, ctxOf iface rx⟩

/-- A run of the peer in slot `k` alone, with the datagrams received fixed, is a run of `protocol`
that moves that peer. -/
public theorem view_lift {iface : Iface} {rx : Rx} {peers : Vector Peer 16} {k : Nat} {p : Peer}
    {t : List Event} (hk : k < 16)
    (h : (peerMon k (ctxOf iface rx)).run peers[k].mon.phase t = some p.mon.phase) :
    protocol.run (view iface rx peers) t = some (view iface rx (peers.set k p hk)) := by
  have h' : (peerMon k (view iface rx peers).ctx).run ((view iface rx peers).peers k) t =
      some p.mon.phase := by simpa [view, hk] using h
  rw [run_lift h']
  simp only [view, Phase.setPeer, Phase.mk.injEq, and_true, Option.some.injEq]
  funext j
  by_cases hj : j = k
  · subst hj; simp [hk]
  · by_cases hj' : j < 16
    · simp [hj, hj', Ne.symm hj]
    · simp [hj, hj']

/-- A peer consistent with the monitor, put in the table, keeps every peer consistent. -/
public theorem allInv_set {peers : Vector Peer 16} {k : Nat} {p : Peer} (hk : k < 16)
    (all : AllInv peers) (hp : p.Inv) : AllInv (peers.set k p hk) := by
  intro j hj
  rw [Vector.getElem_set]
  split
  · subst_vars; exact hp
  · exact all j hj

/-- A slot below 16 survives its conversion to `UInt64`. -/
public theorem slot_toNat {k : Nat} (h : k < 16) : (UInt64.ofNat k).toNat = k := by
  simp; omega

/-- The count of datagrams received of what the monitor knows is the interface's. -/
public theorem ctxOf_recvs (iface : Iface) (rx : Rx) :
    (ctxOf iface rx).recvs = iface.recvs.toNat := rfl

-- Whether the session `s` is valid.
public mp def isValid (s : &Session) : Bool := do
  return s.valid

-- Whether the session `s` is valid and has this peer's index `idx`.
mp def hasIndex (s : &Session) (idx : UInt64) : Bool := do
  return s.valid && s.index == idx

/-! ## One peer of the table -/

-- Take the datagram of `n` bytes in `rx` for the peer in slot `slot`, by its type; an initiation
-- is already checked, and kept in `bufs.init`.
attribute [local grind =] Peer.Inv in
mp def onDatagram (iface : &Iface) (rx : &Rx) (slot : UInt64) (peer : &mut Peer)
    (bufs : &mut Bufs) (n : usize) requires n ≤ 2048 ∧ slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  if rx.datagram[0] == 1 then
    onInit (&iface) slot (&mut peer) (&rx) (&mut bufs) n
  else if rx.datagram[0] == 3 then
    onCookie iface.now (&peer.conf) (&mut peer.marks) (&rx.datagram) n
  else if rx.datagram[0] == 2 then
    onResponse (&iface) slot (&mut peer) (&rx) (&mut bufs) n
  else
    onTransport (&iface) slot (&mut peer) (&rx) (&mut bufs) n

-- Take the datagram of `n` bytes in `rx` for the peer in slot `k` of the table.
attribute [local grind =] AllInv slot_toNat in
attribute [local grind →] view_lift allInv_set in
mp def takeFor (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16) (k : usize)
    (bufs : &mut Bufs) (n : usize) requires k < 16 ∧ n ≤ 2048 ∧ AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') : Unit := do
  let mut p := peers[k]
  onDatagram (&iface) (&rx) k.toUInt64 (&mut p) (&mut bufs) n
  peers[k] := p

-- Take the datagram of `n` bytes in `rx` for the peer it is for: by the receiver index it carries,
-- that of a session or, for a response or a cookie reply, that of the initiation in progress, or,
-- for an initiation whose first MAC holds, by the static key it opens to, which it keeps with the
-- rest of the initiation in `bufs.init`. The peer is found here, not by a function that returns
-- its slot, because the check of a call that passes the table asks that each of its 160 `Bool`s
-- be 0 or 1, which `grind` does not finish.
public mp def takeDatagram (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16) (bufs : &mut Bufs)
    (n : usize) requires n ≤ 2048 ∧ AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') : Unit := do
  let kind := rx.datagram[0]
  let mut found : usize := 16
  if kind == 4 && n ≥ 32 then
    let idx := le32At (&rx.datagram) 4
    for j in 0...<16 do
      if hasIndex (&peers[j].cur) idx || hasIndex (&peers[j].prev) idx ||
          hasIndex (&peers[j].next) idx then
        found := j
  else if (kind == 2 && n == responseLen) || (kind == 3 && n == cookieReplyLen) then
    let mut idx := le32At (&rx.datagram) 8
    if kind == 3 then
      idx := le32At (&rx.datagram) 4
    for j in 0...<16 do
      let hs := peers[j].hs
      if hs.active && hs.sender == idx then
        found := j
  else if kind == 1 && n == initiationLen then
    if !initMacOk (&iface.pub) (&rx.datagram) then
      return
    if !takeInit (&iface.priv) (&iface.pub) (&rx.datagram) (&mut bufs.init) then
      return
    for j in 0...<16 do
      let conf := peers[j].conf
      if j.toUInt64 < iface.peers && sameKey (&conf.statics.peer) (&bufs.init.peer) then
        found := j
  if found ≥ 16 then
    return
  takeFor (&iface) (&rx) (&mut peers) found (&mut bufs) n

-- Send the first `len` bytes of `bufs.pkt` to the peer in slot `slot`, or keep them in
-- `bufs.held` until a session can carry them, when none can, for the handshake `sendData` asks
-- for.
mp def sendOn (iface : &Iface) (rx : &Rx) (slot : UInt64) (peer : &mut Peer) (bufs : &mut Bufs)
    (len : usize) requires slot < 16 ∧ len ≤ 2000 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  if !sendData (&iface) slot (&mut peer) (&mut bufs) len then
    holdPacket (&mut bufs) slot len

-- Send the first `len` bytes of `bufs.pkt` to the peer in slot `k` of the table.
attribute [local grind =] AllInv slot_toNat in
attribute [local grind →] view_lift allInv_set in
public mp def sendFor (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16) (k : usize)
    (bufs : &mut Bufs) (len : usize) requires k < 16 ∧ len ≤ 2000 ∧ AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') : Unit := do
  let mut p := peers[k]
  sendOn (&iface) (&rx) k.toUInt64 (&mut p) (&mut bufs) len
  peers[k] := p

-- Run the timers of the handshake and of the keepalives of the peer in slot `slot`.
attribute [local grind =] ctxOf_recvs in
mp def peerTimers (iface : &Iface) (rx : &Rx) (slot : UInt64) (peer : &mut Peer)
    (bufs : &mut Bufs) requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  resend (&iface) slot (&mut peer) (&mut bufs)
  startWanted (&iface) slot (&mut peer) (&mut bufs)
  sendHeld (&iface) slot (&mut peer) (&mut bufs)
  passiveKeepalive (&iface) slot (&mut peer) (&mut bufs)
  persistentKeepalive (&iface) slot (&mut peer) (&mut bufs)

-- Run the timers of the peer in slot `k` of the table.
attribute [local grind =] AllInv slot_toNat in
attribute [local grind →] view_lift allInv_set in
public mp def timersFor (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16) (k : usize)
    (bufs : &mut Bufs) requires k < 16 ∧ AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') : Unit := do
  let mut p := peers[k]
  peerTimers (&iface) (&rx) k.toUInt64 (&mut p) (&mut bufs)
  peers[k] := p

-- Send the first initiation to the peer in slot `slot`, when it has an endpoint.
attribute [local grind =] ctxOf_recvs Peer.Inv in
mp def initiateOn (iface : &Iface) (rx : &Rx) (slot : UInt64) (peer : &mut Peer)
    (bufs : &mut Bufs) requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  peer.hs.startedAt := iface.now
  initiate (&iface) slot (&mut peer) (&mut bufs)

-- Send the first initiation to the peer in slot `k` of the table, when it has an endpoint.
attribute [local grind =] AllInv slot_toNat in
attribute [local grind →] view_lift allInv_set in
public mp def initiateFor (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16) (k : usize)
    (bufs : &mut Bufs) requires k < 16 ∧ AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') : Unit := do
  let mut p := peers[k]
  initiateOn (&iface) (&rx) k.toUInt64 (&mut p) (&mut bufs)
  peers[k] := p

end Millipede.Examples.Wg

mp unit
