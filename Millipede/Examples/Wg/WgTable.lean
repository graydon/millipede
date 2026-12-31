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
@[expose]
public def AllInv (peers : Vector Peer 16) : Prop :=
  ∀ j (h : j < 16), peers[j].Inv

/-- The state of the monitor from a context `c` and the peers of the table. -/
@[expose]
public def viewCtx (c : Ctx) (peers : Vector Peer 16) : Phase :=
  ⟨fun j => if h : j < 16 then peers[j].mon.phase else .idle, c⟩

/-- The state of the monitor with the interface's count of datagrams received, the latest
datagram `rx`, and the peers of the table. -/
@[expose]
public def view (iface : Iface) (rx : Rx) (peers : Vector Peer 16) : Phase :=
  viewCtx (ctxOf iface rx) peers

/-- A run of the peer in slot `k` alone, with the context `c` fixed, is a run of `protocol`
that moves that peer. -/
public theorem view_lift {c : Ctx} {peers : Vector Peer 16} {k : Fin 16} {p : Peer} {t : List Event}
    (h : (peerMon k.val c).run peers[k.val].mon.phase t = some p.mon.phase) :
    protocol.run (viewCtx c peers) t = some (viewCtx c (peers.set k.val p k.isLt)) := by
  have h' :
    (peerMon k.val (viewCtx c peers).ctx).run ((viewCtx c peers).peers k.val) t =
      some p.mon.phase := by
    simpa [viewCtx, k.isLt] using h
  rw [run_lift h']
  simp only [viewCtx, Phase.setPeer, Phase.mk.injEq, and_true, Option.some.injEq]
  funext j
  by_cases hj : j = k.val
  · subst hj
    simp [k.isLt]
  · by_cases hj' : j < 16
    · simp [hj, hj', Ne.symm hj]
    · simp [hj, hj']

/-- A peer consistent with the monitor, put in the table, keeps every peer consistent. -/
public theorem allInv_set {peers : Vector Peer 16} {k : Nat} {p : Peer} (hk : k < 16)
    (all : AllInv peers) (hp : p.Inv) : AllInv (peers.set k p hk) := by
  intro j hj
  rw [Vector.getElem_set]
  split
  · subst_vars
    exact hp
  · exact all j hj

/-- An event that writes to the TUN device (`fdWrite` with first byte `< 112`) has a source
address matching a longest-prefix `AllowedIPs` route in `routes` whose peer is `< 16`. -/
@[expose]
public def TunEvent (routes : Routes) (e : Event) : Prop :=
  e.call.name = .syscall 1 ∧ (e.call.bytesIn.headD 0).toNat < 112 →
    ∃ k,
      ∃ i : Fin routes.toList.length,
        addrKeySpec 12 8 e.call.bytesIn e.call.bytesIn.length = some k ∧
          Longest routes.toList k i ∧ (routes.toList.get i).peer < 16

public theorem tunEvent_of_noTunWrite {routes : Routes} {e : Event} (h : NoTunWrite e) :
    TunEvent routes e := by
  intro ⟨h1, h2⟩
  exact absurd (h h1) (by omega)

public theorem tunEvent_of_startsSession {routes : Routes} {e : Event}
    (hs : startsSession e = true) : TunEvent routes e :=
  tunEvent_of_noTunWrite (noTunWrite_of_startsSession hs)

public theorem startsSession_false_of_lt {e : Event} (h : (e.call.bytesIn.headD 0).toNat < 112) :
    startsSession e = false := by
  simp only [startsSession, List.headD_eq_head?_getD, beq_eq_false_iff_ne]
  intro heq
  rw [List.headD_eq_head?_getD, heq] at h
  simp at h

/-- A peer's `marks.stamp` either stays equal or strictly increases under `stampAfterSpec`. -/
@[expose]
public def StampMono (p p' : Peer) : Prop :=
  p'.marks.stamp = p.marks.stamp ∨ stampAfterSpec p'.marks.stamp.toList p.marks.stamp.toList

/-- Every peer in the table has its `marks.stamp` stay equal or strictly increase. -/
@[expose]
public def AllStampMono (peers peers' : Vector Peer 16) : Prop :=
  ∀ j (h : j < 16), StampMono peers[j] peers'[j]

public theorem allStampMono_refl (peers : Vector Peer 16) : AllStampMono peers peers := fun _ _ =>
  Or.inl rfl

public theorem allStampMono_trans {a b c : Vector Peer 16} (h1 : AllStampMono a b)
    (h2 : AllStampMono b c) : AllStampMono a c := by
  intro j hj
  rcases h1 j hj with heq1 | hlt1 <;> rcases h2 j hj with heq2 | hlt2
  · exact Or.inl (heq2.trans heq1)
  · refine Or.inr ?_
    rw [← heq1]
    exact hlt2
  · refine Or.inr ?_
    rw [heq2]
    exact hlt1
  · exact Or.inr (stampAfterSpec_trans hlt1 hlt2)

public theorem allStampMono_set {peers : Vector Peer 16} {k : Nat} {p : Peer} (hk : k < 16)
    (hp : StampMono peers[k] p) : AllStampMono peers (peers.set k p hk) := by
  intro j hj
  rw [Vector.getElem_set]
  split
  · subst_vars
    exact hp
  · exact Or.inl rfl

/-- Abstract peer session, monitor, and replay-timestamp state projected for non-mutation
reasoning. This is data. -/
public structure PeerModel where
  /-- current transport session -/
  cur : Session
  /-- previous transport session -/
  prev : Session
  /-- pending responder session -/
  next : Session
  /-- protocol monitor state -/
  mon : Mon
  /-- last accepted TAI64N timestamp -/
  stamp : Arr UInt8 12

/-- Project a concrete `Peer` onto its `PeerModel`. -/
@[expose]
public def Peer.model (p : Peer) : PeerModel :=
  ⟨p.cur, p.prev, p.next, p.mon, p.marks.stamp⟩

/-- All session, monitor, and replay-timestamp state of a peer is untouched. -/
@[expose]
public def PeerStateEq (p' p : Peer) : Prop :=
  p'.model = p.model

/-- All session, monitor, and replay-timestamp state of every peer in the table is untouched. -/
@[expose]
public def AllPeerStateEq (peers' peers : Vector Peer 16) : Prop :=
  ∀ j (h : j < 16), PeerStateEq peers'[j] peers[j]

public theorem allPeerStateEq_refl (peers : Vector Peer 16) : AllPeerStateEq peers peers :=
  fun _ _ => rfl

/-- Abstract session summary for one peer slot in `WgModel`. This is data. -/
public structure SessionModel where
  /-- whether the current session is active -/
  valid : Bool
  /-- local receiver index -/
  index : UInt64
  /-- next outbound transport counter -/
  sendNext : UInt64
  /-- last accepted TAI64N timestamp bytes -/
  stamp : List UInt8

/-- Level-1/2 abstract model of `WgRoot`, projecting protocol phase, routing table, and
per-peer session summaries while hiding concrete scratch buffers. This is data. -/
public structure WgModel where
  /-- global protocol monitor phase -/
  phase : Phase
  /-- interface `AllowedIPs` routing table -/
  routes : Routes
  /-- per-slot active session summary -/
  peerSessions : Fin 16 → Option SessionModel

/-- Project a concrete `Peer` onto its `Option SessionModel`. -/
@[expose]
public def Peer.sessionModel (p : Peer) : Option SessionModel :=
  if p.cur.valid then some ⟨true, p.cur.index, p.cur.sendNext, p.marks.stamp.toList⟩ else none

/-- Project a concrete `WgRoot` onto its abstract `WgModel`. -/
@[expose]
public def WgRoot.model (r : WgRoot) : WgModel :=
  ⟨view r.iface r.rx r.peers, r.iface.routes, fun j => r.peers[j].sessionModel⟩

/-- Model-level invariant: every active peer session is live in the monitor with `next ≤ sendNext`. -/
@[expose]
public def WgModel.Inv (m : WgModel) : Prop :=
  ∀ j : Fin 16,
    ∀ s,
      m.peerSessions j = some s →
        (m.phase.peers j.val).live = true ∧ (m.phase.peers j.val).next ≤ s.sendNext.toNat

/-- Concrete `AllInv r.peers` is equivalent to the model-level invariant `r.model.Inv`. -/
public theorem allInv_iff_model_inv {r : WgRoot} : AllInv r.peers ↔ r.model.Inv := by
  constructor
  · intro hall j s hs
    simp only [WgRoot.model, Peer.sessionModel] at hs
    split at hs
    · rename_i hval
      cases hs
      have hcov := hall j.val j.isLt hval
      simpa [WgRoot.model, view, viewCtx, j.isLt, Mon.phase] using hcov
    · cases hs
  · intro hmod j hj hval
    have hcov :=
      hmod ⟨j, hj⟩
        ⟨true, r.peers[j].cur.index, r.peers[j].cur.sendNext, r.peers[j].marks.stamp.toList⟩
        (by simp [WgRoot.model, Peer.sessionModel, hval])
    simpa [WgRoot.model, view, viewCtx, hj, Mon.phase] using hcov

/-- `AllPeerStateEq` preserves `peerSessions` in `WgModel`. Proved by projecting the `cur` and
`stamp` fields of `PeerModel`. -/
public theorem wgModel_peerSessions_eq_of_allPeerStateEq {r r' : WgRoot}
    (h : AllPeerStateEq r'.peers r.peers) : r'.model.peerSessions = r.model.peerSessions := by
  funext j
  have hp : r'.peers[j.val].model = r.peers[j.val].model := h j.val j.isLt
  have hcur : r'.peers[j.val].cur = r.peers[j.val].cur := congrArg PeerModel.cur hp
  have hst : r'.peers[j.val].marks.stamp = r.peers[j.val].marks.stamp := congrArg PeerModel.stamp hp
  show r'.peers[j.val].sessionModel = r.peers[j.val].sessionModel
  simp only [Peer.sessionModel, hcur, hst]

public theorem allPeerStateEq_set {peers : Vector Peer 16} {k : Nat} {p : Peer} (hk : k < 16)
    (hp : PeerStateEq p peers[k]) : AllPeerStateEq (peers.set k p hk) peers := by
  intro j hj
  rw [Vector.getElem_set]
  split
  · subst_vars
    exact hp
  · rfl

/-- A slot below 16 survives its conversion to `UInt64`. Proved by simplifying `UInt64.toNat`. -/
public theorem slot_toNat {k : Nat} (h : k < 16) : (UInt64.ofNat k).toNat = k := by
  simp
  omega

/-- The count of datagrams received of what the monitor knows is the interface's. -/
public theorem ctxOf_recvs (iface : Iface) (rx : Rx) : (ctxOf iface rx).recvs = iface.recvs.toNat :=
  rfl

-- Whether the session `s` is valid.
set_option mp.autoProve false in
public mp def isValid (s : &Session) : Bool := do
  return s.valid

mp prove isValid by
  mp_vcgen
  all_goals try simp only [isValid.Pre, isValid.Post] at *
  all_goals try exact True.intro
  all_goals omega

-- Whether the session `s` is valid and has this peer's index `idx`.
set_option mp.autoProve false in
mp def hasIndex (s : &Session) (idx : UInt64) : Bool := do
  return s.valid && s.index == idx

mp prove hasIndex by
  mp_vcgen
  all_goals try simp only [hasIndex.Pre, hasIndex.Post] at *
  all_goals try exact True.intro
  all_goals omega

/-! ## Composable table-step predicates -/

/-- The first byte of `rx.datagram` is not any of the four WireGuard message types `{1, 2, 3, 4}`. -/
@[expose]
public def UnknownDatagram (rx : Rx) : Prop :=
  rx.datagram[0] ≠ 1 ∧ rx.datagram[0] ≠ 2 ∧ rx.datagram[0] ≠ 3 ∧ rx.datagram[0] ≠ 4

/-- An invalid, malformed, or bad-`mac1` UDP datagram of length `n`. -/
@[expose]
public def InvalidDatagram (iface : Iface) (rx : Rx) (n : Nat) : Prop :=
  UnknownDatagram rx ∨
    (rx.datagram[0] = 1 ∧
      (n ≠ initiationLen ∨ ¬initMacOkSpec iface.pub.toList rx.datagram.toList)) ∨
    (rx.datagram[0] = 2 ∧ n ≠ responseLen) ∨
    (rx.datagram[0] = 3 ∧ n ≠ cookieReplyLen) ∨ (rx.datagram[0] = 4 ∧ n < 32)

/-- Single-peer datagram step keeping `Peer.Inv`, advancing `peerMon`, enforcing `TunEvent`, and
preserving timestamp monotonicity. This is proof-only evidence. -/
private structure PeerDatagramStep (iface : Iface) (rx : Rx) (slot : Nat) (peer peer' : Peer)
    (events : List Event) : Prop where
  /-- the updated peer satisfies `Peer.Inv` -/
  inv : peer'.Inv
  /-- `peerMon slot` advances from `peer.mon.phase` to `peer'.mon.phase` -/
  run : (peerMon slot (ctxOf iface rx)).run peer.mon.phase events = some peer'.mon.phase
  /-- every emitted event respects `TunEvent iface.routes` -/
  tun : ∀ e ∈ events, TunEvent iface.routes e
  /-- the peer's handshake timestamp does not decrease -/
  stamp : StampMono peer peer'

/-- Non-mutation of peer state on unknown message types or cookie replies. -/
private def PeerRejectNoop (rx : Rx) (peer peer' : Peer) (events : List Event) : Prop :=
  (UnknownDatagram rx → PeerStateEq peer' peer ∧ events = []) ∧
    (rx.datagram[0] = 3 → PeerStateEq peer' peer ∧ events = [])

/-- Protocol-conforming table step preserving `iface.routes`, keeping `AllInv`, advancing
`protocol`, enforcing `TunEvent`, and preserving `AllStampMono`. This is proof-only evidence. -/
public structure TableStep (iface iface' : Iface) (rx rx' : Rx) (peers peers' : Vector Peer 16)
    (events : List Event) : Prop where
  /-- the routing table is unchanged -/
  routesEq : iface'.routes = iface.routes
  /-- every peer in the updated table satisfies `Peer.Inv` -/
  inv : AllInv peers'
  /-- `protocol` advances from the initial table view to the updated view -/
  run : protocol.run (view iface rx peers) events = some (view iface' rx' peers')
  /-- every emitted event respects `TunEvent iface.routes` -/
  tun : ∀ e ∈ events, TunEvent iface.routes e
  /-- no peer's handshake timestamp decreases -/
  stamp : AllStampMono peers peers'

/-- Protocol-conforming table step that emits no TUN writes and keeps `iface` and `rx` fixed. This
is proof-only evidence. -/
public structure TableNoTunStep (iface : Iface) (rx : Rx) (peers peers' : Vector Peer 16)
    (events : List Event) : Prop where
  /-- every peer in the updated table satisfies `Peer.Inv` -/
  inv : AllInv peers'
  /-- `protocol` advances from the initial table view to the updated view -/
  run : protocol.run (view iface rx peers) events = some (view iface rx peers')
  /-- no emitted event writes to the TUN device -/
  noTun : ∀ e ∈ events, NoTunWrite e
  /-- no peer's handshake timestamp decreases -/
  stamp : AllStampMono peers peers'

/-- Non-mutation of the peer table on unknown message types or cookie replies. -/
private def TableRejectNoop (rx : Rx) (peers peers' : Vector Peer 16) (events : List Event) :
    Prop :=
  (UnknownDatagram rx → AllPeerStateEq peers' peers ∧ events = []) ∧
    (rx.datagram[0] = 3 → AllPeerStateEq peers' peers ∧ events = [])

/-- Hypotheses lifting a quiet trace that preserves `recvs` and `routes` to `TableStep`. This is
proof-only evidence. -/
public structure QuietTableCtx (i1 i2 : Iface) (peers : Vector Peer 16) (e : List Event) :
    Prop where
  /-- the received-datagram counter is unchanged -/
  recvsEq : i2.recvs = i1.recvs
  /-- the routing table is unchanged -/
  routesEq : i2.routes = i1.routes
  /-- every peer satisfies `Peer.Inv` -/
  inv : AllInv peers
  /-- every event in `e` is quiet and does not write to TUN -/
  quiet : QuietStep e

/-- An empty trace is a reflexive `TableStep`. Proved by `Trace.Monitor.run_nil` and
`allStampMono_refl`. -/
public theorem TableStep.refl {iface : Iface} {rx : Rx} {peers : Vector Peer 16}
    (hinv : AllInv peers) : TableStep iface iface rx rx peers peers [] :=
  ⟨rfl, hinv, Trace.Monitor.run_nil _ _, (fun _ h => nomatch h), allStampMono_refl _⟩

/-- Two sequential `TableStep`s compose over `e1 ++ e2`. Proved by `protocol_run_append`,
`allStampMono_trans`, and case analysis on `List.mem_append`. -/
public theorem TableStep.trans {i1 i2 i3 : Iface} {r1 r2 r3 : Rx} {p1 p2 p3 : Vector Peer 16}
    {e1 e2 : List Event} (h1 : TableStep i1 i2 r1 r2 p1 p2 e1)
    (h2 : TableStep i2 i3 r2 r3 p2 p3 e2) : TableStep i1 i3 r1 r3 p1 p3 (e1 ++ e2) := by
  refine
    ⟨h2.routesEq.trans h1.routesEq, h2.inv, protocol_run_append h1.run h2.run, ?_,
      allStampMono_trans h1.stamp h2.stamp⟩
  intro e he
  rcases List.mem_append.mp he with he1 | he2
  · exact h1.tun e he1
  · rw [← h1.routesEq]
    exact h2.tun e he2

/-- Every `TableNoTunStep` is a `TableStep`. Proved by lifting `NoTunWrite` to `TunEvent` via
`tunEvent_of_noTunWrite`. -/
public theorem TableStep.ofNoTun {iface : Iface} {rx : Rx} {p1 p2 : Vector Peer 16} {e : List Event}
    (h : TableNoTunStep iface rx p1 p2 e) : TableStep iface iface rx rx p1 p2 e :=
  ⟨rfl, h.inv, h.run, fun ev hev => tunEvent_of_noTunWrite (h.noTun ev hev), h.stamp⟩

/-- A quiet trace preserving `recvs` and `routes` is a `TableStep`. Proved by rewriting `view`
using `h.recvsEq` and applying `protocol_run_quiet`. -/
public theorem TableStep.ofQuiet {i1 i2 : Iface} {rx : Rx} {peers : Vector Peer 16} {e : List Event}
    (h : QuietTableCtx i1 i2 peers e) : TableStep i1 i2 rx rx peers peers e := by
  refine
    ⟨h.routesEq, h.inv, ?_, fun ev hev => tunEvent_of_noTunWrite (h.quiet.2 ev hev),
      allStampMono_refl _⟩
  rw [show view i2 rx peers = view i1 rx peers by simp [view, viewCtx, ctxOf, h.recvsEq]]
  exact protocol_run_quiet h.quiet.1

/-- An empty trace is a reflexive `TableNoTunStep`. Proved by `Trace.Monitor.run_nil` and
`allStampMono_refl`. -/
public theorem TableNoTunStep.refl {iface : Iface} {rx : Rx} {peers : Vector Peer 16}
    (hinv : AllInv peers) : TableNoTunStep iface rx peers peers [] :=
  ⟨hinv, Trace.Monitor.run_nil _ _, (fun _ h => nomatch h), allStampMono_refl _⟩

/-- Two sequential `TableNoTunStep`s compose over `e1 ++ e2`. Proved by `protocol_run_append` and
`allStampMono_trans`. -/
public theorem TableNoTunStep.trans {iface : Iface} {rx : Rx} {p1 p2 p3 : Vector Peer 16}
    {e1 e2 : List Event} (h1 : TableNoTunStep iface rx p1 p2 e1)
    (h2 : TableNoTunStep iface rx p2 p3 e2) : TableNoTunStep iface rx p1 p3 (e1 ++ e2) := by
  refine ⟨h2.inv, protocol_run_append h1.run h2.run, ?_, allStampMono_trans h1.stamp h2.stamp⟩
  intro e he
  rcases List.mem_append.mp he with he1 | he2
  · exact h1.noTun e he1
  · exact h2.noTun e he2

/-- A quiet trace is a `TableNoTunStep`. Proved by `protocol_run_quiet` and `allStampMono_refl`. -/
public theorem TableNoTunStep.ofQuiet {iface : Iface} {rx : Rx} {peers : Vector Peer 16}
    {e : List Event} (hinv : AllInv peers) (hq : QuietStep e) :
    TableNoTunStep iface rx peers peers e :=
  ⟨hinv, protocol_run_quiet hq.1, hq.2, allStampMono_refl _⟩

/-- Context for lifting a single-peer step at one slot into the peer table. This is data. -/
private structure PeerSetCtx where
  /-- interface state -/
  iface : Iface
  /-- received datagram buffer -/
  rx : Rx
  /-- peer table before the step -/
  peers : Vector Peer 16
  /-- slot being updated -/
  slot : Fin 16

/-- Updating `u.slot` with a `PeerMonStep` and no TUN writes yields a `TableNoTunStep`. Proved by
`allInv_set`, `view_lift`, and `allStampMono_set`. -/
private theorem TableNoTunStep.ofPeerSet {u : PeerSetCtx} {p : Peer} {e : List Event}
    (hall : AllInv u.peers)
    (hstep :
      PeerMonStep u.iface u.rx (UInt64.ofNat u.slot.val).toNat u.peers[u.slot.val] p e ∧
        ∀ ev ∈ e, NoTunWrite ev) :
    TableNoTunStep u.iface u.rx u.peers (u.peers.set u.slot.val p u.slot.isLt) e := by
  obtain ⟨hmon, hnt⟩ := hstep
  exact
    ⟨allInv_set u.slot.isLt hall hmon.1,
      view_lift (k := u.slot) (by simpa [slot_toNat u.slot.isLt] using hmon.2.1), hnt,
      allStampMono_set u.slot.isLt (Or.inl hmon.2.2)⟩

/-- Updating `u.slot` with a `PeerDatagramStep` and `PeerRejectNoop` yields a `TableStep` and
`TableRejectNoop`. Proved by `allInv_set`, `view_lift`, `allStampMono_set`, and
`allPeerStateEq_set`. -/
private theorem TableStep.ofPeerSet {u : PeerSetCtx} {p : Peer} {e : List Event}
    (hall : AllInv u.peers)
    (hstep :
      PeerDatagramStep u.iface u.rx (UInt64.ofNat u.slot.val).toNat u.peers[u.slot.val] p e ∧
        PeerRejectNoop u.rx u.peers[u.slot.val] p e) :
    TableStep u.iface u.iface u.rx u.rx u.peers (u.peers.set u.slot.val p u.slot.isLt) e ∧
      TableRejectNoop u.rx u.peers (u.peers.set u.slot.val p u.slot.isLt) e :=
  ⟨⟨rfl, allInv_set u.slot.isLt hall hstep.1.inv,
      view_lift (k := u.slot) (by simpa [slot_toNat u.slot.isLt] using hstep.1.run), hstep.1.tun,
      allStampMono_set u.slot.isLt hstep.1.stamp⟩,
    ⟨fun h => ⟨allPeerStateEq_set u.slot.isLt (hstep.2.1 h).1, (hstep.2.1 h).2⟩, fun h =>
      ⟨allPeerStateEq_set u.slot.isLt (hstep.2.2 h).1, (hstep.2.2 h).2⟩⟩⟩

/-- Converts a `DeliverRouteOk` guarantee on a peer slot `< 16` into `TunEvent`. Proved by
`startsSession_false_of_lt` and rewriting the peer index. -/
private theorem tunEvent_of_deliverRouteOk {routes : Routes} {slot : Nat} {e : Event}
    (hslot : slot < 16) (hdel : DeliverRouteOk routes slot e) : TunEvent routes e := by
  intro ⟨h1, h2⟩
  obtain ⟨k, hrest⟩ := hdel ⟨h1, startsSession_false_of_lt h2⟩
  obtain ⟨i, hrest2⟩ := hrest
  obtain ⟨hk, hlong, hpeer⟩ := hrest2
  exact ⟨k, i, hk, hlong, by omega⟩

/-- Converts a `PeerMonNoRxStep` into `PeerMonStep` and `NoTunWrite`. Proved by specializing
`h.run` to `ctxOf iface rx`. -/
private theorem peerMonStep_of_noRx {iface : Iface} {rx : Rx} {slot : Nat} {p1 p2 : Peer}
    {e : List Event} (h : PeerMonNoRxStep iface slot p1 p2 e) :
    PeerMonStep iface rx slot p1 p2 e ∧ ∀ ev ∈ e, NoTunWrite ev :=
  ⟨⟨h.inv, h.run (ctxOf iface rx) (ctxOf_recvs iface rx), h.stampEq⟩, h.noTun⟩

/-- Bundled interface, datagram buffer, and peer slot for single-peer monitor helpers. This is
data. -/
private structure PeerCtx where
  /-- interface state -/
  iface : Iface
  /-- received datagram buffer -/
  rx : Rx
  /-- peer slot index -/
  slot : Nat

/-- Transfers a `PeerMonNoRxStep` across a peer with unchanged monitor and timestamp mark, lifting
to a `PeerMonStep` with `NoTunWrite`. Proved by `ctxOf_recvs`. -/
private theorem peerMonStep_of_noRx_cast {c : PeerCtx} {p0 p1 p2 : Peer} {e : List Event}
    (h : PeerMonNoRxStep c.iface c.slot p1 p2 e)
    (heq : p1.mon = p0.mon ∧ p1.marks.stamp = p0.marks.stamp) :
    PeerMonStep c.iface c.rx c.slot p0 p2 e ∧ ∀ ev ∈ e, NoTunWrite ev := by
  refine ⟨⟨h.inv, ?_, h.stampEq.trans heq.2⟩, h.noTun⟩
  rw [← heq.1]
  exact h.run (ctxOf c.iface c.rx) (ctxOf_recvs c.iface c.rx)

/-- Composes two sequential `PeerMonNoRxStep`s into one. Proved by `Trace.Monitor.run_append` and
`List.mem_append`. -/
private theorem peerMonNoRx_trans {iface : Iface} {slot : Nat} {p1 p2 p3 : Peer}
    {e1 e2 : List Event} (h1 : PeerMonNoRxStep iface slot p1 p2 e1)
    (h2 : PeerMonNoRxStep iface slot p2 p3 e2) : PeerMonNoRxStep iface slot p1 p3 (e1 ++ e2) := by
  refine ⟨h2.inv, fun c hc => ?_, fun e he => ?_, h2.stampEq.trans h1.stampEq⟩
  · rw [Trace.Monitor.run_append, h1.run c hc, Option.bind_some]
    exact h2.run c hc
  · rcases List.mem_append.mp he with he1 | he2
    · exact h1.noTun e he1
    · exact h2.noTun e he2

/-- Composes two world-threaded `PeerMonNoRxStep`s into one. Proved by `eq_append_trans` and
`peerMonNoRx_trans`. -/
private theorem peerMonNoRx_world {c : PeerCtx} {p1 p2 p3 : Peer} {w1 w2 w3 : World}
    {e1 e2 : List Event} (h1 : w2 = w1 ++ e1 ∧ PeerMonNoRxStep c.iface c.slot p1 p2 e1)
    (h2 : w3 = w2 ++ e2 ∧ PeerMonNoRxStep c.iface c.slot p2 p3 e2) :
    w3 = w1 ++ (e1 ++ e2) ∧ PeerMonNoRxStep c.iface c.slot p1 p3 (e1 ++ e2) :=
  ⟨eq_append_trans h2.1 h1.1, peerMonNoRx_trans h1.2 h2.2⟩

/-- Lifts a world-threaded `PeerMonNoRxStep` into a world-threaded `PeerMonStep` with `NoTunWrite`.
Proved by `peerMonStep_of_noRx`. -/
private theorem peerMonStep_world_of_noRx {c : PeerCtx} {p1 p2 : Peer} {w0 w1 : World}
    {e : List Event} (h : w1 = w0 ++ e ∧ PeerMonNoRxStep c.iface c.slot p1 p2 e) :
    w1 = w0 ++ e ∧ PeerMonStep c.iface c.rx c.slot p1 p2 e ∧ ∀ x ∈ e, NoTunWrite x :=
  ⟨h.1, peerMonStep_of_noRx h.2⟩

/-! ## One peer of the table -/

/-- Closes the type-3 cookie branch of `onDatagram`. Proved directly from `hinv` and `hstamp`. -/
private theorem onDatagram_cookie_post {c : PeerCtx} {peer : Peer} {m : Marks}
    (hinv : peer.cur.Covers peer.mon) (hstamp : m.stamp = peer.marks.stamp) :
    PeerDatagramStep c.iface c.rx c.slot peer { peer with marks := m } [] ∧
      PeerRejectNoop c.rx peer { peer with marks := m } [] := by
  refine ⟨⟨hinv, rfl, (fun _ h => nomatch h), Or.inl hstamp⟩, ?_⟩
  simp [PeerRejectNoop, PeerStateEq, Peer.model, hstamp]

-- Take the datagram of `n` bytes in `rx` for the peer in slot `slot`, by its type; an initiation
-- is already checked, and kept in `bufs.init`.
set_option mp.autoProve false in
mp def onDatagram (iface : &Iface) (rx : &Rx) (slot : UInt64) (peer : &mut Peer)
  (pkeys : &mut (Secret PeerKeys)) (bufs : &mut Bufs) (n : usize) requires
  n ≤ 2048 ∧ slot < 16 ∧ peer.Inv ensures
  PeerDatagramStep iface rx slot peer peer' events ∧ PeerRejectNoop rx peer peer' events : Unit :=
  do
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
    Effect.call_triple
      (meets "Millipede.Examples.Wg.onInit" onInit.coreSpec (by simp [onDatagram.specs]))
      (exact_pair (exact_pair exact_1)) (iface, slot, peer, pkeys, rx, bufs, n) w
  have h_resp := fun iface slot peer pkeys rx bufs n w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.onResponse" onResponse.coreSpec (by simp [onDatagram.specs]))
      (exact_pair (exact_pair exact_1)) (iface, slot, peer, pkeys, rx, bufs, n) w
  have h_tr := fun iface slot peer pkeys rx bufs n w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.onTransport" onTransport.coreSpec (by simp [onDatagram.specs]))
      (exact_pair (exact_pair exact_1)) (iface, slot, peer, pkeys, rx, bufs, n) w
  dsimp only at h_init h_resp h_tr
  mp_vcgen [h_init, h_resp, h_tr]
  all_goals try clear h_init h_resp h_tr meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, onDatagram.sig, onInit.sig, onResponse.sig,
        onTransport.sig] at *
    try
      simp only [onDatagram.Pre, onDatagram.Post, PeerMonStep, PeerMonMove, PeerSessionsUnchanged,
        onInit.Pre, onInit.Post, onCookie.Pre, onCookie.Post, onResponse.Pre, onResponse.Post,
        onTransport.Pre, onTransport.Post, Peer.Inv] at *
    try
      have vec_headD_zero : ∀ v : Vector UInt8 2048, v.toList.headD 0 = v[0] := fun v =>
        (getElem_zero_eq v (by omega)).symm
    try simp only [vec_headD_zero] at *
    try mp_split_hyps
    try simp only [true_and, and_true]
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try (
        simp_all
        done)
  all_goals
    try
      exact
        ⟨[], (List.append_nil world).symm,
          onDatagram_cookie_post (c := ⟨iface, rx, slot.toNat⟩) (by assumption) (by assumption)⟩
  all_goals
    simp only [PeerRejectNoop, UnknownDatagram, PeerStateEq, Peer.model] at *
    refine
      ⟨_, ‹_ = world ++ _›,
        ⟨by simp_all [Peer.Inv], by simp_all [PeerMonMove], fun e he => ?_, by
          simp_all [StampMono]⟩,
        ⟨fun _ => by simp_all, fun _ => by simp_all⟩⟩
    try exact tunEvent_of_noTunWrite ((by assumption : ∀ ev ∈ _, NoTunWrite ev) e he)
    try
      exact
        tunEvent_of_deliverRouteOk (by omega)
          ((by assumption : ∀ ev ∈ _, DeliverRouteOk _ _ ev) e he)

-- Take the datagram of `n` bytes in `rx` for the peer in slot `k` of the table.
set_option mp.autoProve false in
mp def takeFor (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
  (peerKeys : &mut Arr PeerKeys 16) (k : usize) (bufs : &mut Bufs) (n : usize) requires
  k < 16 ∧ n ≤ 2048 ∧ AllInv peers ensures
  TableStep iface iface rx rx peers peers' events ∧ TableRejectNoop rx peers peers' events : Unit :=
  do
  let mut p := peers[k]
  let mut pk := peerKeys[k]
  onDatagram (&iface) (&rx) k.toUInt64 (&mut p) (&mut pk) (&mut bufs) n
  peers[k] := p
  peerKeys[k] := pk

mp prove takeFor by
  intro ctx meets world
  have h_dg := fun iface rx slot peer pkeys bufs n w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgTable.0.Millipede.Examples.Wg.onDatagram"
        onDatagram.coreSpec (by simp [takeFor.specs]))
      (exact_pair (exact_pair exact_1)) (iface, rx, slot, peer, pkeys, bufs, n) w
  dsimp only at h_dg
  mp_vcgen [h_dg]
  all_goals try clear h_dg meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, takeFor.sig, onDatagram.sig] at *
    try
      simp only [takeFor.Pre, takeFor.Post, onDatagram.Pre, onDatagram.Post, sizeMax, true_and,
        and_true] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try
      have hk : k < 16 := by omega
      exact
        ⟨_, ‹_ = world ++ _›,
          TableStep.ofPeerSet (u := ⟨iface, rx, peers, ⟨k, hk⟩⟩) (by assumption)
            ⟨by assumption, by assumption⟩⟩
  all_goals
    try
      refine ⟨by omega, ?_, (by assumption : AllInv _) k (by omega)⟩
      simp [UInt64.lt_iff_toNat_lt, slot_toNat (by omega)]
      omega
  all_goals grind [AllInv, slot_toNat, Peer.Inv]

private theorem decide_eq_true_any {p : Prop} {d : Decidable p} (h : p) : @decide p d = true := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem view_noop {iface iface' : Iface} {rx : Rx} {peers : Vector Peer 16} {t : List Event}
    (hrecvs : iface'.recvs = iface.recvs)
    (h : (peerMon 0 (ctxOf iface rx)).run peers[0].mon.phase t = some peers[0].mon.phase) :
    protocol.run (view iface rx peers) t = some (view iface' rx peers) := by
  have hv := view_lift (c := ctxOf iface rx) (peers := peers) (k := ⟨0, by omega⟩) h
  simp only [Vector.set_getElem_self] at hv
  rwa [show view iface' rx peers = view iface rx peers by simp [view, viewCtx, ctxOf, hrecvs]]

/-- Bundled outcome of `checkInitiationLoad` for closing `takeInitiation` branches. This is
proof-only evidence. -/
private structure InitLoadStep (iface iface' : Iface) (rx : Rx) (ok : Bool) (events : List Event) :
    Prop where
  /-- interface frame is preserved -/
  frame : IfaceFrame iface iface'
  /-- no emitted event writes to TUN -/
  noTun : ∀ e ∈ events, NoTunWrite e
  /-- peer 0's monitor returns to its starting phase -/
  noop : ∀ p : PeerPhase, (peerMon 0 (ctxOf iface rx)).run p events = some p
  /-- bad type or bad `mac1` returns `false` with empty events -/
  reject :
    (rx.datagram[0] ≠ 1 ∨ ¬initMacOkSpec iface.pub.toList rx.datagram.toList) →
      ok = false ∧ events = []

/-- Bundled table-level datagram context for `takeInitiation` and `takeDatagram` postcondition
helpers. This is data. -/
private structure TakeDgCtx where
  /-- interface before the step -/
  iface : Iface
  /-- received datagram buffer -/
  rx : Rx
  /-- peer table before the step -/
  peers : Vector Peer 16
  /-- datagram length in bytes -/
  n : Nat

/-- Closes the early-return branches of `takeInitiation` after `checkInitiationLoad`. Proved by
`view_noop`, `tunEvent_of_noTunWrite`, and `allStampMono_refl`. -/
private theorem takeInitiation_early_post {c : TakeDgCtx} {iface' : Iface} {ok : Bool}
    {events : List Event} (hinv : AllInv c.peers)
    (hload : InitLoadStep c.iface iface' c.rx ok events) :
    IfaceFrame c.iface iface' ∧
      TableStep c.iface iface' c.rx c.rx c.peers c.peers events ∧
      (¬initMacOkSpec c.iface.pub.toList c.rx.datagram.toList →
        AllPeerStateEq c.peers c.peers ∧ events = []) :=
  ⟨hload.frame,
    ⟨hload.frame.2.1, hinv, view_noop hload.frame.1 (hload.noop _), fun e he =>
      tunEvent_of_noTunWrite (hload.noTun e he), allStampMono_refl _⟩,
    fun hbad => ⟨allPeerStateEq_refl _, (hload.reject (Or.inr hbad)).2⟩⟩

/-- Bundled state for the dispatch branch of `takeInitiation`. This is data. -/
private structure TakeInitDispatchCtx where
  /-- datagram context before load shedding -/
  dg : TakeDgCtx
  /-- interface after load shedding -/
  iface1 : Iface
  /-- load-shedding result flag -/
  ok : Bool

/-- Closes the dispatch branch of `takeInitiation` after `checkInitiationLoad` and `takeFor`.
Proved by composing `view_noop` with `hstep` via `protocol_run_append`. -/
private theorem takeInitiation_dispatch_post {u : TakeInitDispatchCtx} {peers' : Vector Peer 16}
    {e1 e2 : List Event} (hload : InitLoadStep u.dg.iface u.iface1 u.dg.rx u.ok e1)
    (hok : ¬(!u.ok) = true)
    (hstep : TableStep u.iface1 u.iface1 u.dg.rx u.dg.rx u.dg.peers peers' e2) :
    IfaceFrame u.dg.iface u.iface1 ∧
      TableStep u.dg.iface u.iface1 u.dg.rx u.dg.rx u.dg.peers peers' (e1 ++ e2) ∧
      (¬initMacOkSpec u.dg.iface.pub.toList u.dg.rx.datagram.toList →
        AllPeerStateEq peers' u.dg.peers ∧ e1 ++ e2 = []) := by
  refine ⟨hload.frame, ⟨hload.frame.2.1, hstep.inv, ?_, ?_, hstep.stamp⟩, fun hbad => ?_⟩
  · exact protocol_run_append (view_noop hload.frame.1 (hload.noop _)) hstep.run
  · intro e he
    rcases List.mem_append.mp he with he1 | he2
    · exact tunEvent_of_noTunWrite (hload.noTun e he1)
    · rw [← hload.frame.2.1]
      exact hstep.tun e he2
  · have htrue : u.ok = true := by
      rcases Bool.eq_false_or_eq_true u.ok with h | h
      · exact h
      · exact absurd (by simp [h]) hok
    exact absurd ((hload.reject (Or.inr hbad)).1.symm.trans htrue) (by decide)

/-- Converts a `< 2 ^ 32` bound into a `decide (< 2 ^ bits) = true` witness for `usize` args.
Proved by `Nat.lt_of_lt_of_le`. -/
private theorem decide_lt_pow {n b : Nat} {d : Decidable (n < 2 ^ b)} (hn : n < 2 ^ 32)
    (hb : 2 ^ 32 ≤ 2 ^ b) : @decide (n < 2 ^ b) d = true :=
  decide_eq_true_any (Nat.lt_of_lt_of_le hn hb)

-- Check `mac1`/cookie load-shedding, open an initiation, and dispatch to the matching peer.
set_option mp.autoProve false in
mp def takeInitiation (iface : &mut Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
  (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs) (n : usize) requires
  n ≤ 2048 ∧ rx.datagram[0] = 1 ∧ AllInv peers ensures
  IfaceFrame iface iface' ∧
    TableStep iface iface' rx rx peers peers' events ∧
    (¬initMacOkSpec iface.pub.toList rx.datagram.toList →
      AllPeerStateEq peers' peers ∧ events = []) :
  Unit := do
  if !checkInitiationLoad (&mut iface) (&rx) (&mut bufs) then
    return
  if !takeInit (&iface.priv) (&iface.pub) (&rx.datagram) (&mut bufs.init) then
    return
  let mut found : usize := 16
  for j in 0...<16
      invariant _ _ => True do
    let conf := peers[j].conf
    if j.toUInt64 < iface.peers && sameKey (&conf.statics.peer) (&bufs.init.peer) then
      found := j
  if found ≥ 16 then
    return
  takeFor (&iface) (&rx) (&mut peers) (&mut peerKeys) found (&mut bufs) n

mp prove takeInitiation by
  intro ctx meets world
  have h_cl := fun iface rx bufs w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.checkInitiationLoad" checkInitiationLoad.coreSpec
        (by simp [takeInitiation.specs]))
      (exact_pair exact_1) (iface, rx, bufs) w
  have h_tf := fun iface rx peers peerKeys k bufs n w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgTable.0.Millipede.Examples.Wg.takeFor"
        takeFor.coreSpec (by simp [takeInitiation.specs]))
      (exact_pair (exact_pair exact_1)) (iface, rx, peers, peerKeys, k, bufs, n) w
  dsimp only at h_cl h_tf
  mp_vcgen [h_cl, h_tf]
  all_goals try clear h_cl h_tf meets
  all_goals try exact fun _ _ _ => True
  all_goals
    try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
    mp_admitted_args
    try mp_split_hyps
    have := Millipede.Effect.pow_bits_ge ctx.width
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, takeInitiation.sig, checkInitiationLoad.sig, takeFor.sig] at *
    try
      simp only [takeInitiation.Pre, takeInitiation.Post, checkInitiationLoad.Pre,
        checkInitiationLoad.Post, takeFor.Pre, takeFor.Post, Scalar.toNat_usize, decide_eq_true_eq,
        true_and] at *
    try
      have vec_headD_zero : ∀ v : Vector UInt8 2048, v.toList.headD 0 = v[0] := fun v =>
        (getElem_zero_eq v (by omega)).symm
    try simp only [vec_headD_zero] at *
    try mp_split_hyps
    try simp only [beq_self_eq_true, true_and, and_true]
    try exact True.intro
    try exact PUnit.unit
    try omega
    try exact decide_lt_pow (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›
    try exact ⟨rfl, Nat.lt_of_lt_of_le (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›⟩
    try exact ⟨rfl, decide_lt_pow (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›⟩
    try (
        simp only [sizeMax] at *
        omega)
    try
      exact
        ⟨⟨by omega, by omega, by assumption, by omega, by omega⟩,
          decide_lt_pow (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›,
          decide_lt_pow (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›⟩
    try
      exact
        ⟨_, ‹_ = world ++ _›,
          takeInitiation_early_post (c := ⟨iface, rx, peers, n⟩) (by assumption)
            ⟨by assumption, by assumption, by assumption, by assumption⟩⟩
  all_goals
    exact
      ⟨_, eq_append_trans ‹_ = _ ++ _› ‹_ = world ++ _›,
        takeInitiation_dispatch_post (u := ⟨⟨iface, rx, peers, n⟩, _, _⟩)
          ⟨by assumption, by assumption, by assumption, by assumption⟩ (by assumption)
          (by assumption)⟩

/-- Closes the type-1 initiation branch of `takeDatagram`. Proved by ruling out non-type-1 cases
of `InvalidDatagram`. -/
private theorem takeDatagram_init_post {c : TakeDgCtx} {peers' : Vector Peer 16}
    {events : List Event} (hguard : (c.rx.datagram[0] == 1) = true ∧ (c.n == initiationLen) = true)
    (hbadMac :
      ¬initMacOkSpec c.iface.pub.toList c.rx.datagram.toList →
        AllPeerStateEq peers' c.peers ∧ events = []) :
    InvalidDatagram c.iface c.rx c.n → AllPeerStateEq peers' c.peers ∧ events = [] := by
  have h1 := beq_iff_eq.mp hguard.1
  have hn := beq_iff_eq.mp hguard.2
  intro hbad
  rcases hbad with ⟨ha, _⟩ | ⟨_, hb | hb⟩ | ⟨hc, _⟩ | ⟨hd, _⟩ | ⟨he, _⟩
  · exact absurd h1 ha
  · exact absurd hn hb
  · exact hbadMac hb
  · rw [h1] at hc
    exact absurd hc (by decide)
  · rw [h1] at hd
    exact absurd hd (by decide)
  · rw [h1] at he
    exact absurd he (by decide)

/-- Closes the found-peer dispatch branch of `takeDatagram` for types 2, 3, and 4. Proved by case
analysis on `InvalidDatagram` and `TableRejectNoop`. -/
private theorem takeDatagram_found_post {c : TakeDgCtx} {peers' : Vector Peer 16}
    {events : List Event}
    (hkind :
      (c.rx.datagram[0] = 4 ∧ 32 ≤ c.n) ∨
        (c.rx.datagram[0] = 2 ∧ c.n = responseLen) ∨ (c.rx.datagram[0] = 3 ∧ c.n = cookieReplyLen))
    (hnoop : TableRejectNoop c.rx c.peers peers' events) :
    InvalidDatagram c.iface c.rx c.n → AllPeerStateEq peers' c.peers ∧ events = [] := by
  intro hbad
  rcases hbad with h1 | ⟨h2, _⟩ | ⟨h3, h3n⟩ | ⟨h4, _⟩ | ⟨h5, h5n⟩
  · exact hnoop.1 h1
  · rcases hkind with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
    · rw [h2] at hk
      exact absurd hk (by decide)
    · rw [h2] at hk
      exact absurd hk (by decide)
    · rw [h2] at hk
      exact absurd hk (by decide)
  · rcases hkind with ⟨hk, _⟩ | ⟨_, hn⟩ | ⟨hk, _⟩
    · rw [h3] at hk
      exact absurd hk (by decide)
    · exact absurd hn h3n
    · rw [h3] at hk
      exact absurd hk (by decide)
  · exact hnoop.2 h4
  · rcases hkind with ⟨_, hn⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
    · omega
    · rw [h5] at hk
      exact absurd hk (by decide)
    · rw [h5] at hk
      exact absurd hk (by decide)

/-- Closes the unmatched-peer no-op return branch of `takeDatagram`. Proved by `TableStep.refl`
and `allPeerStateEq_refl`. -/
private theorem takeDatagram_none_post {c : TakeDgCtx} (hinv : AllInv c.peers) :
    TableStep c.iface c.iface c.rx c.rx c.peers c.peers [] ∧
      (InvalidDatagram c.iface c.rx c.n →
        AllPeerStateEq c.peers c.peers ∧ ([] : List Event) = []) :=
  ⟨TableStep.refl hinv, fun _ => ⟨allPeerStateEq_refl _, rfl⟩⟩

-- Take the datagram of `n` bytes in `rx` for the peer it is for: by the receiver index it carries,
-- that of a session or, for a response or a cookie reply, that of the initiation in progress, or,
-- for an initiation, checking `mac1`/cookie load-shedding and opening to the matching peer.
set_option mp.autoProve false in
public mp def takeDatagram (iface : &mut Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
  (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs) (n : usize) requires
  n ≤ 2048 ∧ AllInv peers ensures
  IfaceFrame iface iface' ∧
    TableStep iface iface' rx rx peers peers' events ∧
    (InvalidDatagram iface rx n → AllPeerStateEq peers' peers ∧ events = []) :
  Unit := do
  let kind := rx.datagram[0]
  if kind == 1 && n == initiationLen then
    takeInitiation (&mut iface) (&rx) (&mut peers) (&mut peerKeys) (&mut bufs) n
    return
  let mut found : usize := 16
  if kind == 4 && n ≥ 32 then
    let idx := le32At (&rx.datagram) 4
    for j in 0...<16
        invariant _ _ => True do
      if
          hasIndex (&peers[j].cur) idx || hasIndex (&peers[j].prev) idx ||
            hasIndex (&peers[j].next) idx then
        found := j
  else if (kind == 2 && n == responseLen) || (kind == 3 && n == cookieReplyLen) then
    let mut idx := le32At (&rx.datagram) 8
    if kind == 3 then
      idx := le32At (&rx.datagram) 4
    for j in 0...<16
        invariant _ _ => True do
      let hs := peers[j].hs
      if hs.active && hs.sender == idx then
        found := j
  if found ≥ 16 then
    return
  takeFor (&iface) (&rx) (&mut peers) (&mut peerKeys) found (&mut bufs) n

mp prove takeDatagram by
  intro ctx meets world
  have h_ti := fun iface rx peers peerKeys bufs n w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgTable.0.Millipede.Examples.Wg.takeInitiation"
        takeInitiation.coreSpec (by simp [takeDatagram.specs]))
      (exact_pair (exact_pair (exact_pair exact_1))) (iface, rx, peers, peerKeys, bufs, n) w
  have h_tf := fun iface rx peers peerKeys k bufs n w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgTable.0.Millipede.Examples.Wg.takeFor"
        takeFor.coreSpec (by simp [takeDatagram.specs]))
      (exact_pair (exact_pair exact_1)) (iface, rx, peers, peerKeys, k, bufs, n) w
  dsimp only at h_ti h_tf
  mp_vcgen [h_ti, h_tf]
  all_goals try clear h_ti h_tf meets
  all_goals try exact fun _ _ _ => True
  all_goals
    try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
    try mp_split_hyps
    try
      simp only [takeDatagram.Pre, takeDatagram.Post, takeFor.Pre, le32At.Pre, takeInitiation.Pre,
        takeFor.Post, takeInitiation.Post, IfaceFrame, Scalar.toNat_usize, decide_eq_true_eq,
        true_and] at *
    try mp_split_hyps
    try exact True.intro
    try omega
  all_goals try exact absurd ‹false = true› Bool.false_ne_true
  all_goals
    try
      exact
        ⟨[], (List.append_nil world).symm,
          takeDatagram_none_post (c := ⟨iface, rx, peers, n⟩) (by assumption)⟩
  all_goals
    try
      exact
        ⟨_, ‹_ = world ++ _›, ⟨by assumption, by assumption, by assumption⟩, by assumption,
          takeDatagram_init_post (c := ⟨iface, rx, peers, n⟩) ⟨by assumption, by assumption⟩
            (by assumption)⟩
  all_goals
    try (
        simp only [beq_iff_eq] at *
        exact
          ⟨_, ‹_ = world ++ _›, by assumption,
            takeDatagram_found_post (c := ⟨iface, rx, peers, n⟩) (by grind) (by assumption)⟩)
  all_goals
    mp_admitted_args
    have := Millipede.Effect.pow_bits_ge ctx.width
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, takeFor.sig, takeInitiation.sig]
    try simp only [beq_self_eq_true, true_and, and_true]
    try repeat' apply And.intro
  all_goals try exact True.intro
  all_goals try assumption
  all_goals try omega
  all_goals try rfl
  all_goals
    try exact decide_eq_true_any (Nat.lt_of_lt_of_le (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›)
  all_goals exact beq_iff_eq.mp ‹(rx.datagram[0] == 1) = true›

-- Send the first `len` bytes of `bufs.pkt` to the peer in slot `slot`, or keep them in
-- `bufs.held` until a session can carry them, when none can, for the handshake `sendData` asks
-- for.
set_option mp.autoProve false in
mp def sendOn (iface : &Iface) (rx : &Rx) (slot : UInt64) (peer : &mut Peer)
  (pkeys : &(Secret PeerKeys)) (bufs : &mut Bufs) (len : usize) requires
  slot < 16 ∧ len ≤ 2000 ∧ peer.Inv ensures
  PeerMonStep iface rx slot peer peer' events ∧ (∀ e ∈ events, NoTunWrite e) : Unit := do
  if !sendData (&iface) slot (&mut peer) (&pkeys) (&mut bufs) len then
    holdPacket (&mut bufs) slot len

mp prove sendOn by
  intro ctx meets world
  have h_send := fun iface slot peer pkeys bufs len w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.sendData" sendData.coreSpec (by simp [sendOn.specs]))
      (exact_pair exact_1) (iface, slot, peer, pkeys, bufs, len) w
  dsimp only at h_send
  mp_vcgen [h_send]
  all_goals try clear h_send meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, sendOn.sig, sendData.sig] at *
    try simp only [sendOn.Pre, sendOn.Post, sendData.Pre, sendData.Post, holdPacket.Pre] at *
    try mp_split_hyps
    try simp only [true_and, and_true]
    try repeat' apply And.intro
  all_goals try exact True.intro
  all_goals try assumption
  all_goals try omega
  all_goals exact ⟨_, ‹_ = world ++ _›, peerMonStep_of_noRx (by assumption)⟩

-- Send the first `len` bytes of `bufs.pkt` to the peer in slot `k` of the table.
set_option mp.autoProve false in
public mp def sendFor (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
  (peerKeys : &Arr PeerKeys 16) (k : usize) (bufs : &mut Bufs) (len : usize) requires
  k < 16 ∧ len ≤ 2000 ∧ AllInv peers ensures TableNoTunStep iface rx peers peers' events : Unit :=
  do
  let mut p := peers[k]
  let pk := peerKeys[k]
  sendOn (&iface) (&rx) k.toUInt64 (&mut p) (&pk) (&mut bufs) len
  peers[k] := p

mp prove sendFor by
  intro ctx meets world
  have h_so := fun iface rx slot peer pkeys bufs len w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgTable.0.Millipede.Examples.Wg.sendOn" sendOn.coreSpec
        (by simp [sendFor.specs]))
      (exact_pair exact_1) (iface, rx, slot, peer, pkeys, bufs, len) w
  dsimp only at h_so
  mp_vcgen [h_so]
  all_goals try clear h_so meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, sendFor.sig, sendOn.sig] at *
    try
      simp only [sendFor.Pre, sendFor.Post, sendOn.Pre, sendOn.Post, sizeMax, true_and,
        and_true] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try
      have hk : k < 16 := by omega
      exact
        ⟨_, ‹_ = world ++ _›,
          TableNoTunStep.ofPeerSet (u := ⟨iface, rx, peers, ⟨k, hk⟩⟩) (by assumption)
            ⟨by assumption, by assumption⟩⟩
  all_goals
    try
      refine ⟨?_, by omega, (by assumption : AllInv _) k (by omega)⟩
      simp [UInt64.lt_iff_toNat_lt, slot_toNat (by omega)]
      omega
  all_goals grind [AllInv, slot_toNat, Peer.Inv]

-- Run the timers of the handshake and of the keepalives of the peer in slot `slot`.
set_option mp.autoProve false in
mp def peerTimers (iface : &Iface) (rx : &Rx) (slot : UInt64) (peer : &mut Peer)
  (pkeys : &mut (Secret PeerKeys)) (bufs : &mut Bufs) requires slot < 16 ∧ peer.Inv ensures
  PeerMonStep iface rx slot peer peer' events ∧ (∀ e ∈ events, NoTunWrite e) : Unit := do
  resend (&iface) slot (&mut peer) (&mut pkeys) (&mut bufs)
  startWanted (&iface) slot (&mut peer) (&mut pkeys) (&mut bufs)
  sendHeld (&iface) slot (&mut peer) (&pkeys) (&mut bufs)
  passiveKeepalive (&iface) slot (&mut peer) (&pkeys) (&mut bufs)
  persistentKeepalive (&iface) slot (&mut peer) (&pkeys) (&mut bufs)

mp prove peerTimers by
  intro ctx meets world
  have h_r := fun iface slot peer pkeys bufs w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.resend" resend.coreSpec (by simp [peerTimers.specs]))
      (exact_pair (exact_pair exact_1)) (iface, slot, peer, pkeys, bufs) w
  have h_sw := fun iface slot peer pkeys bufs w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.startWanted" startWanted.coreSpec (by simp [peerTimers.specs]))
      (exact_pair (exact_pair exact_1)) (iface, slot, peer, pkeys, bufs) w
  have h_sh := fun iface slot peer pkeys bufs w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.sendHeld" sendHeld.coreSpec (by simp [peerTimers.specs]))
      (exact_pair exact_1) (iface, slot, peer, pkeys, bufs) w
  have h_pk := fun iface slot peer pkeys bufs w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.passiveKeepalive" passiveKeepalive.coreSpec
        (by simp [peerTimers.specs]))
      (exact_pair exact_1) (iface, slot, peer, pkeys, bufs) w
  have h_psk := fun iface slot peer pkeys bufs w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.persistentKeepalive" persistentKeepalive.coreSpec
        (by simp [peerTimers.specs]))
      (exact_pair exact_1) (iface, slot, peer, pkeys, bufs) w
  dsimp only at h_r h_sw h_sh h_pk h_psk
  mp_vcgen [h_r, h_sw, h_sh, h_pk, h_psk]
  all_goals try clear h_r h_sw h_sh h_pk h_psk meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, peerTimers.sig, resend.sig, startWanted.sig, sendHeld.sig,
        passiveKeepalive.sig, persistentKeepalive.sig] at *
    try
      simp only [peerTimers.Pre, peerTimers.Post, resend.Pre, resend.Post, startWanted.Pre,
        startWanted.Post, sendHeld.Pre, sendHeld.Post, passiveKeepalive.Pre, passiveKeepalive.Post,
        persistentKeepalive.Pre, persistentKeepalive.Post] at *
    try mp_split_hyps
    try simp only [true_and, and_true]
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact ⟨by omega, by assumption⟩
  all_goals try exact ⟨by omega, PeerMonNoRxStep.inv (by assumption)⟩
  all_goals
    apply Exists.intro
    apply peerMonStep_world_of_noRx (c := ⟨iface, rx, slot.toNat⟩)
    apply peerMonNoRx_world (c := ⟨iface, rx, slot.toNat⟩)
    · exact ⟨by assumption, by assumption⟩
    apply peerMonNoRx_world (c := ⟨iface, rx, slot.toNat⟩)
    · exact ⟨by assumption, by assumption⟩
    apply peerMonNoRx_world (c := ⟨iface, rx, slot.toNat⟩)
    · exact ⟨by assumption, by assumption⟩
    apply peerMonNoRx_world (c := ⟨iface, rx, slot.toNat⟩)
    · exact ⟨by assumption, by assumption⟩
    exact ⟨by assumption, by assumption⟩

-- Run the timers of the peer in slot `k` of the table.
set_option mp.autoProve false in
public mp def timersFor (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
  (peerKeys : &mut Arr PeerKeys 16) (k : usize) (bufs : &mut Bufs) requires
  k < 16 ∧ AllInv peers ensures TableNoTunStep iface rx peers peers' events : Unit := do
  let mut p := peers[k]
  let mut pk := peerKeys[k]
  expireSessions iface.now (&mut p.cur) (&mut p.prev) (&mut p.next) (&mut pk)
  peerTimers (&iface) (&rx) k.toUInt64 (&mut p) (&mut pk) (&mut bufs)
  peers[k] := p
  peerKeys[k] := pk

mp prove timersFor by
  intro ctx meets world
  have h_pt := fun iface rx slot peer pkeys bufs w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgTable.0.Millipede.Examples.Wg.peerTimers"
        peerTimers.coreSpec (by simp [timersFor.specs]))
      (exact_pair (exact_pair exact_1)) (iface, rx, slot, peer, pkeys, bufs) w
  dsimp only at h_pt
  mp_vcgen [h_pt]
  all_goals try clear h_pt meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, timersFor.sig, peerTimers.sig] at *
    try
      simp only [timersFor.Pre, timersFor.Post, expireSessions.Pre, expireSessions.Post,
        peerTimers.Pre, peerTimers.Post, sizeMax, true_and, and_true] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try
      have hk : k < 16 := by omega
      exact
        ⟨_, ‹_ = world ++ _›,
          TableNoTunStep.ofPeerSet (u := ⟨iface, rx, peers, ⟨k, hk⟩⟩) (by assumption)
            ⟨by assumption, by assumption⟩⟩
  all_goals grind [AllInv, slot_toNat, Peer.Inv, Session.Covers]

-- Send the first initiation to the peer in slot `slot`, when it has an endpoint.
set_option mp.autoProve false in
mp def initiateOn (iface : &Iface) (rx : &Rx) (slot : UInt64) (peer : &mut Peer)
  (pkeys : &mut (Secret PeerKeys)) (bufs : &mut Bufs) requires slot < 16 ∧ peer.Inv ensures
  PeerMonStep iface rx slot peer peer' events ∧ (∀ e ∈ events, NoTunWrite e) : Unit := do
  peer.hs.startedAt := iface.now
  initiate (&iface) slot (&mut peer) (&mut pkeys) (&mut bufs)

mp prove initiateOn by
  intro ctx meets world
  have h_init := fun iface slot peer pkeys bufs w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.initiate" initiate.coreSpec (by simp [initiateOn.specs]))
      (exact_pair (exact_pair exact_1)) (iface, slot, peer, pkeys, bufs) w
  dsimp only at h_init
  mp_vcgen [h_init]
  all_goals try clear h_init meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, initiateOn.sig, initiate.sig] at *
    try simp only [initiateOn.Pre, initiateOn.Post, initiate.Pre, initiate.Post] at *
    try mp_split_hyps
    try simp only [true_and, and_true]
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact ⟨by omega, by assumption⟩
  all_goals
    try (
        refine ⟨_, ‹_ = world ++ _›, ?_⟩
        apply peerMonStep_of_noRx_cast (c := ⟨iface, rx, slot.toNat⟩)
        · assumption
        · exact ⟨rfl, rfl⟩)
  all_goals grind [Peer.Inv]

-- Send the first initiation to the peer in slot `k` of the table, when it has an endpoint.
set_option mp.autoProve false in
public mp def initiateFor (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
  (peerKeys : &mut Arr PeerKeys 16) (k : usize) (bufs : &mut Bufs) requires
  k < 16 ∧ AllInv peers ensures TableNoTunStep iface rx peers peers' events : Unit := do
  let mut p := peers[k]
  let mut pk := peerKeys[k]
  initiateOn (&iface) (&rx) k.toUInt64 (&mut p) (&mut pk) (&mut bufs)
  peers[k] := p
  peerKeys[k] := pk

mp prove initiateFor by
  intro ctx meets world
  have h_io := fun iface rx slot peer pkeys bufs w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgTable.0.Millipede.Examples.Wg.initiateOn"
        initiateOn.coreSpec (by simp [initiateFor.specs]))
      (exact_pair (exact_pair exact_1)) (iface, rx, slot, peer, pkeys, bufs) w
  dsimp only at h_io
  mp_vcgen [h_io]
  all_goals try clear h_io meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, initiateFor.sig, initiateOn.sig] at *
    try
      simp only [initiateFor.Pre, initiateFor.Post, initiateOn.Pre, initiateOn.Post, sizeMax,
        true_and, and_true] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try
      have hk : k < 16 := by omega
      exact
        ⟨_, ‹_ = world ++ _›,
          TableNoTunStep.ofPeerSet (u := ⟨iface, rx, peers, ⟨k, hk⟩⟩) (by assumption)
            ⟨by assumption, by assumption⟩⟩
  all_goals grind [AllInv, slot_toNat, Peer.Inv]

end Millipede.Examples.Wg

mp unit
