module

public import Millipede.Examples.Wg.WgRecv
public import Millipede.Examples.Wg.WgTimers

/-!
# The table of WireGuard peers

`wg` keeps up to 16 peers in a table, the peer in slot `k` being the `k`th of the configuration
and the first `iface.peers` slots in use. The functions of this module find the peer a datagram
is for, by the receiver index it carries or, for an initiation, by the static key it opens to, and
run one function of `Examples/Wg/WgRecv.lean`, `Examples/Wg/WgSend.lean` or `Examples/Wg/WgTimers.lean` on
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
set_option mp.autoProve false in
public mp def isValid (s : &Session) : Bool := do
  return s.valid

mp prove isValid by
  mp_vcgen
  all_goals
    (try simp only [isValid.Pre, isValid.Post] at *)
    first | done | exact True.intro | omega

-- Whether the session `s` is valid and has this peer's index `idx`.
set_option mp.autoProve false in
mp def hasIndex (s : &Session) (idx : UInt64) : Bool := do
  return s.valid && s.index == idx

mp prove hasIndex by
  mp_vcgen
  all_goals
    (try simp only [hasIndex.Pre, hasIndex.Post] at *)
    first | done | exact True.intro | omega

/-! ## One peer of the table -/

-- Take the datagram of `n` bytes in `rx` for the peer in slot `slot`, by its type; an initiation
-- is already checked, and kept in `bufs.init`.
set_option mp.autoProve false in
mp def onDatagram (iface : &Iface) (rx : &Rx) (slot : UInt64) (peer : &mut Peer)
    (pkeys : &mut (Secret PeerKeys)) (bufs : &mut Bufs) (n : usize) requires n ≤ 2048 ∧ slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  if rx.datagram[0] == 1 then
    onInit (&iface) slot (&mut peer) (&mut pkeys) (&rx) (&mut bufs) n
  else if rx.datagram[0] == 3 then
    onCookie iface.now (&peer.conf) (&mut peer.marks) (&rx.datagram) n
  else if rx.datagram[0] == 2 then
    onResponse (&iface) slot (&mut peer) (&mut pkeys) (&rx) (&mut bufs) n
  else
    onTransport (&iface) slot (&mut peer) (&mut pkeys) (&rx) (&mut bufs) n

mp prove onDatagram by
  intro ctx meets world
  have h_init := fun iface slot peer pkeys rx bufs n w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.onInit" onInit.coreSpec (by simp [onDatagram.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, pkeys, rx, bufs, n) w
  have h_resp := fun iface slot peer pkeys rx bufs n w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.onResponse" onResponse.coreSpec (by simp [onDatagram.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, pkeys, rx, bufs, n) w
  have h_tr := fun iface slot peer pkeys rx bufs n w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.onTransport" onTransport.coreSpec (by simp [onDatagram.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, pkeys, rx, bufs, n) w
  dsimp only at h_init h_resp h_tr
  mp_vcgen [h_init, h_resp, h_tr]
  all_goals try clear h_init h_resp h_tr meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, onDatagram.sig, onInit.sig, onResponse.sig, onTransport.sig] at *)
    (try simp only [onDatagram.Pre, onDatagram.Post, onInit.Pre, onInit.Post, onCookie.Pre,
      onResponse.Pre, onResponse.Post, onTransport.Pre, onTransport.Post, Peer.Inv] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all) |
      grind [Peer.Inv]

-- Take the datagram of `n` bytes in `rx` for the peer in slot `k` of the table.
set_option mp.autoProve false in
mp def takeFor (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
    (peerKeys : &mut Arr PeerKeys 16) (k : usize) (bufs : &mut Bufs) (n : usize)
    requires k < 16 ∧ n ≤ 2048 ∧ AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') : Unit := do
  let mut p := peers[k]
  let mut pk := peerKeys[k]
  onDatagram (&iface) (&rx) k.toUInt64 (&mut p) (&mut pk) (&mut bufs) n
  peers[k] := p
  peerKeys[k] := pk

mp prove takeFor by
  intro ctx meets world
  have h_dg := fun iface rx slot peer pkeys bufs n w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgTable.0.Millipede.Examples.Wg.onDatagram"
        onDatagram.coreSpec (by simp [takeFor.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, slot, peer, pkeys, bufs, n) w
  dsimp only at h_dg
  mp_vcgen [h_dg]
  all_goals try clear h_dg meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, takeFor.sig, onDatagram.sig] at *)
    (try simp only [takeFor.Pre, takeFor.Post, onDatagram.Pre, onDatagram.Post] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega | grind [AllInv, slot_toNat, view_lift, allInv_set]

private theorem view_noop {iface iface' : Iface} {rx : Rx} {peers : Vector Peer 16}
    {t : List Event} (hrecvs : iface'.recvs = iface.recvs)
    (h : (peerMon 0 (ctxOf iface rx)).run peers[0].mon.phase t = some peers[0].mon.phase) :
    protocol.run (view iface rx peers) t = some (view iface' rx peers) := by
  have hv := view_lift (iface := iface) (rx := rx) (peers := peers) (k := 0) (by omega) h
  simp only [Vector.set_getElem_self] at hv
  rwa [show view iface' rx peers = view iface rx peers by simp [view, ctxOf, hrecvs]]

-- Check `mac1`/cookie load-shedding, open an initiation, and dispatch to the matching peer.
set_option mp.autoProve false in
mp def takeInitiation (iface : &mut Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
    (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs) (n : usize)
    requires n ≤ 2048 ∧ rx.datagram[0] = 1 ∧ AllInv peers
    ensures iface'.recvs = iface.recvs ∧ AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface' rx peers') : Unit := do
  if !checkInitiationLoad (&mut iface) (&rx) (&mut bufs) then
    return
  if !takeInit (&iface.priv) (&iface.pub) (&rx.datagram) (&mut bufs.init) then
    return
  let mut found : usize := 16
  for j in 0...<16 do
    let conf := peers[j].conf
    if j.toUInt64 < iface.peers && sameKey (&conf.statics.peer) (&bufs.init.peer) then
      found := j
  if found ≥ 16 then
    return
  takeFor (&iface) (&rx) (&mut peers) (&mut peerKeys) found (&mut bufs) n

mp prove takeInitiation by
  intro ctx meets world
  have h_cl := fun iface rx bufs w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.checkInitiationLoad" checkInitiationLoad.coreSpec
        (by simp [takeInitiation.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, bufs) w
  have h_tf := fun iface rx peers peerKeys k bufs n w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgTable.0.Millipede.Examples.Wg.takeFor" takeFor.coreSpec
        (by simp [takeInitiation.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, k, bufs, n) w
  dsimp only at h_cl h_tf
  mp_vcgen [h_cl, h_tf]
  all_goals try clear h_cl h_tf meets
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    have := Millipede.Effect.pow_bits_ge ctx.width
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, takeInitiation.sig, checkInitiationLoad.sig, takeFor.sig] at *)
    (try simp only [takeInitiation.Pre, takeInitiation.Post, checkInitiationLoad.Pre,
      checkInitiationLoad.Post, takeFor.Pre, takeFor.Post, Scalar.toNat_usize,
      decide_eq_true_eq, true_and] at *)
    (try mp_split_hyps)
    first
    | done
    | exact True.intro
    | omega
    | (refine ⟨_, ‹_ = world ++ _›, ‹_ = iface.recvs›, ‹AllInv _›, ?_⟩
       first
       | exact view_noop ‹_ = iface.recvs› (‹∀ p, _› _)
       | (rw [Trace.Monitor.run_append, view_noop ‹_ = iface.recvs› (‹∀ p, _› _)]; exact ‹_›))
    | (refine ⟨_, ‹_ = world ++ _›, ‹AllInv _›, ?_⟩
       first
       | exact view_noop ‹_ = iface.recvs› (‹∀ p, _› _)
       | (rw [Trace.Monitor.run_append, view_noop ‹_ = iface.recvs› (‹∀ p, _› _)]; exact ‹_›))
    | grind [Trace.Monitor.run_append, view_noop, view, ctxOf, List.append_nil,
        List.append_assoc]

-- Take the datagram of `n` bytes in `rx` for the peer it is for: by the receiver index it carries,
-- that of a session or, for a response or a cookie reply, that of the initiation in progress, or,
-- for an initiation, checking `mac1`/cookie load-shedding and opening to the matching peer.
set_option mp.autoProve false in
public mp def takeDatagram (iface : &mut Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
    (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs) (n : usize)
    requires n ≤ 2048 ∧ AllInv peers
    ensures iface'.recvs = iface.recvs ∧ AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface' rx peers') : Unit := do
  let kind := rx.datagram[0]
  if kind == 1 && n == initiationLen then
    takeInitiation (&mut iface) (&rx) (&mut peers) (&mut peerKeys) (&mut bufs) n
    return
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
  if found ≥ 16 then
    return
  takeFor (&iface) (&rx) (&mut peers) (&mut peerKeys) found (&mut bufs) n

mp prove takeDatagram by
  intro ctx meets world
  have h_ti := fun iface rx peers peerKeys bufs n w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgTable.0.Millipede.Examples.Wg.takeInitiation"
        takeInitiation.coreSpec (by simp [takeDatagram.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, bufs, n) w
  have h_tf := fun iface rx peers peerKeys k bufs n w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgTable.0.Millipede.Examples.Wg.takeFor" takeFor.coreSpec
        (by simp [takeDatagram.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, k, bufs, n) w
  dsimp only at h_ti h_tf
  mp_vcgen [h_ti, h_tf]
  all_goals try clear h_ti h_tf meets
  all_goals try exact fun _ _ _ => True
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ((try simp only [takeFor.Pre, le32At.Pre, takeInitiation.Pre])
       first | done | exact True.intro | omega |
         ((try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›)
          (try mp_split_hyps)
          (try simp only [takeDatagram.Pre, takeDatagram.Post, takeFor.Post,
            takeInitiation.Post, Scalar.toNat_usize, decide_eq_true_eq, true_and] at *)
          (try mp_split_hyps)
          first | done | exact True.intro | omega |
            (refine ⟨[], (List.append_nil world).symm, by assumption, rfl⟩) |
            (mp_admitted_args
             have := Millipede.Effect.pow_bits_ge ctx.width
             simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
               Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
               Millipede.Core.Ty.admitsPassed, Millipede.Core.Ty.admits,
               Millipede.Core.Scalar.size, Bool.and_eq_true, Millipede.Data.toVal_usize,
               takeFor.sig, takeInitiation.sig] at *
             first | done | exact True.intro | omega |
               grind [view, ctxOf])))

-- Send the first `len` bytes of `bufs.pkt` to the peer in slot `slot`, or keep them in
-- `bufs.held` until a session can carry them, when none can, for the handshake `sendData` asks
-- for.
set_option mp.autoProve false in
mp def sendOn (iface : &Iface) (rx : &Rx) (slot : UInt64) (peer : &mut Peer)
    (pkeys : &(Secret PeerKeys)) (bufs : &mut Bufs) (len : usize) requires slot < 16 ∧ len ≤ 2000 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  if !sendData (&iface) slot (&mut peer) (&pkeys) (&mut bufs) len then
    holdPacket (&mut bufs) slot len

mp prove sendOn by
  intro ctx meets world
  have h_send := fun iface slot peer pkeys bufs len w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.sendData" sendData.coreSpec (by simp [sendOn.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, pkeys, bufs, len) w
  dsimp only at h_send
  mp_vcgen [h_send]
  all_goals try clear h_send meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, sendOn.sig, sendData.sig] at *)
    (try simp only [sendOn.Pre, sendOn.Post, sendData.Pre, sendData.Post, holdPacket.Pre,
      Peer.Inv] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega | grind [Peer.Inv]

-- Send the first `len` bytes of `bufs.pkt` to the peer in slot `k` of the table.
set_option mp.autoProve false in
public mp def sendFor (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
    (peerKeys : &Arr PeerKeys 16) (k : usize) (bufs : &mut Bufs) (len : usize)
    requires k < 16 ∧ len ≤ 2000 ∧ AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') : Unit := do
  let mut p := peers[k]
  let pk := peerKeys[k]
  sendOn (&iface) (&rx) k.toUInt64 (&mut p) (&pk) (&mut bufs) len
  peers[k] := p

mp prove sendFor by
  intro ctx meets world
  have h_so := fun iface rx slot peer pkeys bufs len w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgTable.0.Millipede.Examples.Wg.sendOn" sendOn.coreSpec
        (by simp [sendFor.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, slot, peer, pkeys, bufs, len) w
  dsimp only at h_so
  mp_vcgen [h_so]
  all_goals try clear h_so meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, sendFor.sig, sendOn.sig] at *)
    (try simp only [sendFor.Pre, sendFor.Post, sendOn.Pre, sendOn.Post] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega | grind [AllInv, slot_toNat, view_lift, allInv_set]

-- Run the timers of the handshake and of the keepalives of the peer in slot `slot`.
set_option mp.autoProve false in
mp def peerTimers (iface : &Iface) (rx : &Rx) (slot : UInt64) (peer : &mut Peer)
    (pkeys : &mut (Secret PeerKeys)) (bufs : &mut Bufs) requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  resend (&iface) slot (&mut peer) (&mut pkeys) (&mut bufs)
  startWanted (&iface) slot (&mut peer) (&mut pkeys) (&mut bufs)
  sendHeld (&iface) slot (&mut peer) (&pkeys) (&mut bufs)
  passiveKeepalive (&iface) slot (&mut peer) (&pkeys) (&mut bufs)
  persistentKeepalive (&iface) slot (&mut peer) (&pkeys) (&mut bufs)

mp prove peerTimers by
  intro ctx meets world
  have h_r := fun iface slot peer pkeys bufs w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.resend" resend.coreSpec (by simp [peerTimers.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, pkeys, bufs) w
  have h_sw := fun iface slot peer pkeys bufs w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.startWanted" startWanted.coreSpec
        (by simp [peerTimers.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, pkeys, bufs) w
  have h_sh := fun iface slot peer pkeys bufs w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.sendHeld" sendHeld.coreSpec (by simp [peerTimers.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, pkeys, bufs) w
  have h_pk := fun iface slot peer pkeys bufs w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.passiveKeepalive" passiveKeepalive.coreSpec
        (by simp [peerTimers.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, pkeys, bufs) w
  have h_psk := fun iface slot peer pkeys bufs w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.persistentKeepalive" persistentKeepalive.coreSpec
        (by simp [peerTimers.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, pkeys, bufs) w
  dsimp only at h_r h_sw h_sh h_pk h_psk
  mp_vcgen [h_r, h_sw, h_sh, h_pk, h_psk]
  all_goals try clear h_r h_sw h_sh h_pk h_psk meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Bool.and_eq_true, peerTimers.sig, resend.sig, startWanted.sig, sendHeld.sig,
      passiveKeepalive.sig, persistentKeepalive.sig] at *)
    (try simp only [peerTimers.Pre, peerTimers.Post,
      resend.Pre, resend.Post, startWanted.Pre,
      startWanted.Post, sendHeld.Pre, sendHeld.Post, passiveKeepalive.Pre, passiveKeepalive.Post,
      persistentKeepalive.Pre, persistentKeepalive.Post] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      grind [ctxOf_recvs, List.append_nil, List.append_assoc]

-- Run the timers of the peer in slot `k` of the table.
set_option mp.autoProve false in
public mp def timersFor (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
    (peerKeys : &mut Arr PeerKeys 16) (k : usize)
    (bufs : &mut Bufs) requires k < 16 ∧ AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') : Unit := do
  let mut p := peers[k]
  let mut pk := peerKeys[k]
  expireSessions iface.now (&mut p.cur) (&mut p.prev) (&mut p.next) (&mut pk)
  peerTimers (&iface) (&rx) k.toUInt64 (&mut p) (&mut pk) (&mut bufs)
  peers[k] := p
  peerKeys[k] := pk

mp prove timersFor by
  intro ctx meets world
  have h_pt := fun iface rx slot peer pkeys bufs w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgTable.0.Millipede.Examples.Wg.peerTimers"
        peerTimers.coreSpec (by simp [timersFor.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, slot, peer, pkeys, bufs) w
  dsimp only at h_pt
  mp_vcgen [h_pt]
  all_goals try clear h_pt meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Bool.and_eq_true, timersFor.sig, peerTimers.sig] at *)
    (try simp only [timersFor.Pre, timersFor.Post, expireSessions.Pre, expireSessions.Post,
      peerTimers.Pre, peerTimers.Post, Peer.Inv, Session.Covers] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      grind [AllInv, slot_toNat, view_lift, allInv_set, Peer.Inv, Session.Covers]

-- Send the first initiation to the peer in slot `slot`, when it has an endpoint.
set_option mp.autoProve false in
mp def initiateOn (iface : &Iface) (rx : &Rx) (slot : UInt64) (peer : &mut Peer)
    (pkeys : &mut (Secret PeerKeys)) (bufs : &mut Bufs) requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  peer.hs.startedAt := iface.now
  initiate (&iface) slot (&mut peer) (&mut pkeys) (&mut bufs)

mp prove initiateOn by
  intro ctx meets world
  have h_init := fun iface slot peer pkeys bufs w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.initiate" initiate.coreSpec (by simp [initiateOn.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, peer, pkeys, bufs) w
  dsimp only at h_init
  mp_vcgen [h_init]
  all_goals try clear h_init meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Bool.and_eq_true, initiateOn.sig, initiate.sig] at *)
    (try simp only [initiateOn.Pre, initiateOn.Post, initiate.Pre, initiate.Post,
      Peer.Inv] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega | grind [ctxOf_recvs, Peer.Inv]

-- Send the first initiation to the peer in slot `k` of the table, when it has an endpoint.
set_option mp.autoProve false in
public mp def initiateFor (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
    (peerKeys : &mut Arr PeerKeys 16) (k : usize)
    (bufs : &mut Bufs) requires k < 16 ∧ AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') : Unit := do
  let mut p := peers[k]
  let mut pk := peerKeys[k]
  initiateOn (&iface) (&rx) k.toUInt64 (&mut p) (&mut pk) (&mut bufs)
  peers[k] := p
  peerKeys[k] := pk

mp prove initiateFor by
  intro ctx meets world
  have h_io := fun iface rx slot peer pkeys bufs w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgTable.0.Millipede.Examples.Wg.initiateOn"
        initiateOn.coreSpec (by simp [initiateFor.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, slot, peer, pkeys, bufs) w
  dsimp only at h_io
  mp_vcgen [h_io]
  all_goals try clear h_io meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Bool.and_eq_true, initiateFor.sig, initiateOn.sig] at *)
    (try simp only [initiateFor.Pre, initiateFor.Post, initiateOn.Pre, initiateOn.Post] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega | grind [AllInv, slot_toNat, view_lift, allInv_set]

end Millipede.Examples.Wg

mp unit
