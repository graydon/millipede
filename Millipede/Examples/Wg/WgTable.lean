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

/-- Abstract peer session, monitor, and replay-timestamp state projected for non-mutation (`F1`)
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

/-- `AllPeerStateEq` preserves `peerSessions` in `WgModel`. -/
public theorem wgModel_peerSessions_eq_of_allPeerStateEq {r r' : WgRoot}
    (h : AllPeerStateEq r'.peers r.peers) : r'.model.peerSessions = r.model.peerSessions := by
  funext j
  have hp := h j.val j.isLt
  simp only [PeerStateEq, Peer.model, PeerModel.mk.injEq] at hp
  show r'.peers[j.val].sessionModel = r.peers[j.val].sessionModel
  simp only [Peer.sessionModel, hp.1, hp.2.2.2.2]

public theorem allPeerStateEq_set {peers : Vector Peer 16} {k : Nat} {p : Peer} (hk : k < 16)
    (hp : PeerStateEq p peers[k]) : AllPeerStateEq (peers.set k p hk) peers := by
  intro j hj
  rw [Vector.getElem_set]
  split
  · subst_vars
    exact hp
  · rfl

/-- A slot below 16 survives its conversion to `UInt64`. -/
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
  all_goals
    (try simp only [isValid.Pre, isValid.Post] at *)
    first
    | done
    | exact True.intro
    | omega

-- Whether the session `s` is valid and has this peer's index `idx`.
set_option mp.autoProve false in
mp def hasIndex (s : &Session) (idx : UInt64) : Bool := do
  return s.valid && s.index == idx

mp prove hasIndex by
  mp_vcgen
  all_goals
    (try simp only [hasIndex.Pre, hasIndex.Post] at *)
    first
    | done
    | exact True.intro
    | omega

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

/-- Single-peer datagram step: keeps `Peer.Inv`, advances `peerMon`, enforces `TunEvent`, and
preserves timestamp monotonicity. -/
@[expose]
public def PeerDatagramStep (iface : Iface) (rx : Rx) (slot : Nat) (peer peer' : Peer)
    (events : List Event) : Prop :=
  peer'.Inv ∧
    (peerMon slot (ctxOf iface rx)).run peer.mon.phase events = some peer'.mon.phase ∧
    (∀ e ∈ events, TunEvent iface.routes e) ∧ StampMono peer peer'

/-- Non-mutation of peer state on unknown message types or cookie replies. -/
@[expose]
public def PeerRejectNoop (rx : Rx) (peer peer' : Peer) (events : List Event) : Prop :=
  (UnknownDatagram rx → PeerStateEq peer' peer ∧ events = []) ∧
    (rx.datagram[0] = 3 → PeerStateEq peer' peer ∧ events = [])

/-- Protocol-conforming table step: preserves `iface.routes`, keeps `AllInv`, advances `protocol`,
enforces `TunEvent`, and preserves `AllStampMono`. -/
@[expose]
public def TableStep (iface iface' : Iface) (rx rx' : Rx) (peers peers' : Vector Peer 16)
    (events : List Event) : Prop :=
  iface'.routes = iface.routes ∧
    AllInv peers' ∧
    protocol.run (view iface rx peers) events = some (view iface' rx' peers') ∧
    (∀ e ∈ events, TunEvent iface.routes e) ∧ AllStampMono peers peers'

/-- Protocol-conforming table step that emits no TUN writes and keeps `iface` and `rx` fixed. -/
@[expose]
public def TableNoTunStep (iface : Iface) (rx : Rx) (peers peers' : Vector Peer 16)
    (events : List Event) : Prop :=
  AllInv peers' ∧
    protocol.run (view iface rx peers) events = some (view iface rx peers') ∧
    (∀ e ∈ events, NoTunWrite e) ∧ AllStampMono peers peers'

/-- Non-mutation of the peer table on unknown message types or cookie replies. -/
@[expose]
public def TableRejectNoop (rx : Rx) (peers peers' : Vector Peer 16) (events : List Event) : Prop :=
  (UnknownDatagram rx → AllPeerStateEq peers' peers ∧ events = []) ∧
    (rx.datagram[0] = 3 → AllPeerStateEq peers' peers ∧ events = [])

/-- An empty trace is a reflexive `TableStep`. -/
public theorem TableStep.refl {iface : Iface} {rx : Rx} {peers : Vector Peer 16}
    (hinv : AllInv peers) : TableStep iface iface rx rx peers peers [] :=
  ⟨rfl, hinv, Trace.Monitor.run_nil _ _, (fun _ h => nomatch h), allStampMono_refl _⟩

/-- Two sequential `TableStep`s compose over `e1 ++ e2`. -/
public theorem TableStep.trans {i1 i2 i3 : Iface} {r1 r2 r3 : Rx} {p1 p2 p3 : Vector Peer 16}
    {e1 e2 : List Event} (h1 : TableStep i1 i2 r1 r2 p1 p2 e1)
    (h2 : TableStep i2 i3 r2 r3 p2 p3 e2) : TableStep i1 i3 r1 r3 p1 p3 (e1 ++ e2) := by
  refine
    ⟨h2.1.trans h1.1, h2.2.1, protocol_run_append h1.2.2.1 h2.2.2.1, ?_,
      allStampMono_trans h1.2.2.2.2 h2.2.2.2.2⟩
  intro e he
  rcases List.mem_append.mp he with he1 | he2
  · exact h1.2.2.2.1 e he1
  · rw [← h1.1]
    exact h2.2.2.2.1 e he2

/-- Every `TableNoTunStep` is a `TableStep`. -/
public theorem TableStep.ofNoTun {iface : Iface} {rx : Rx} {p1 p2 : Vector Peer 16} {e : List Event}
    (h : TableNoTunStep iface rx p1 p2 e) : TableStep iface iface rx rx p1 p2 e :=
  ⟨rfl, h.1, h.2.1, fun ev hev => tunEvent_of_noTunWrite (h.2.2.1 ev hev), h.2.2.2⟩

/-- A quiet trace preserving `recvs` and `routes` is a `TableStep`. -/
public theorem TableStep.ofQuiet {i1 i2 : Iface} {rx : Rx} {peers : Vector Peer 16} {e : List Event}
    (h : i2.recvs = i1.recvs ∧ i2.routes = i1.routes ∧ AllInv peers ∧ QuietStep e) :
    TableStep i1 i2 rx rx peers peers e := by
  refine
    ⟨h.2.1, h.2.2.1, ?_, fun ev hev => tunEvent_of_noTunWrite (h.2.2.2.2 ev hev),
      allStampMono_refl _⟩
  rw [show view i2 rx peers = view i1 rx peers by simp [view, viewCtx, ctxOf, h.1]]
  exact protocol_run_quiet h.2.2.2.1

/-- An empty trace is a reflexive `TableNoTunStep`. -/
public theorem TableNoTunStep.refl {iface : Iface} {rx : Rx} {peers : Vector Peer 16}
    (hinv : AllInv peers) : TableNoTunStep iface rx peers peers [] :=
  ⟨hinv, Trace.Monitor.run_nil _ _, (fun _ h => nomatch h), allStampMono_refl _⟩

/-- Two sequential `TableNoTunStep`s compose over `e1 ++ e2`. -/
public theorem TableNoTunStep.trans {iface : Iface} {rx : Rx} {p1 p2 p3 : Vector Peer 16}
    {e1 e2 : List Event} (h1 : TableNoTunStep iface rx p1 p2 e1)
    (h2 : TableNoTunStep iface rx p2 p3 e2) : TableNoTunStep iface rx p1 p3 (e1 ++ e2) := by
  refine ⟨h2.1, protocol_run_append h1.2.1 h2.2.1, ?_, allStampMono_trans h1.2.2.2 h2.2.2.2⟩
  intro e he
  rcases List.mem_append.mp he with he1 | he2
  · exact h1.2.2.1 e he1
  · exact h2.2.2.1 e he2

/-- A quiet trace is a `TableNoTunStep`. -/
public theorem TableNoTunStep.ofQuiet {iface : Iface} {rx : Rx} {peers : Vector Peer 16}
    {e : List Event} (hinv : AllInv peers) (hq : QuietStep e) :
    TableNoTunStep iface rx peers peers e :=
  ⟨hinv, protocol_run_quiet hq.1, hq.2, allStampMono_refl _⟩

/-- Context for lifting a single-peer step at one slot into the peer table. This is data. -/
public structure PeerSetCtx where
  /-- interface state -/
  iface : Iface
  /-- received datagram buffer -/
  rx : Rx
  /-- peer table before the step -/
  peers : Vector Peer 16
  /-- slot being updated -/
  slot : Fin 16

/-- Updating `u.slot` with a `PeerMonStep` and no TUN writes yields a `TableNoTunStep`. -/
public theorem TableNoTunStep.ofPeerSet {u : PeerSetCtx} {p : Peer} {e : List Event}
    (hall : AllInv u.peers)
    (hstep :
      PeerMonStep u.iface u.rx (UInt64.ofNat u.slot.val).toNat u.peers[u.slot.val] p e ∧
        ∀ ev ∈ e, NoTunWrite ev) :
    TableNoTunStep u.iface u.rx u.peers (u.peers.set u.slot.val p u.slot.isLt) e :=
  ⟨allInv_set u.slot.isLt hall hstep.1.1,
    view_lift (k := u.slot) (by simpa [slot_toNat u.slot.isLt] using hstep.1.2.1), hstep.2,
    allStampMono_set u.slot.isLt (Or.inl hstep.1.2.2)⟩

/-- Updating `u.slot` with a `PeerDatagramStep` and `PeerRejectNoop` yields a `TableStep` and
`TableRejectNoop`. -/
public theorem TableStep.ofPeerSet {u : PeerSetCtx} {p : Peer} {e : List Event}
    (hall : AllInv u.peers)
    (hstep :
      PeerDatagramStep u.iface u.rx (UInt64.ofNat u.slot.val).toNat u.peers[u.slot.val] p e ∧
        PeerRejectNoop u.rx u.peers[u.slot.val] p e) :
    TableStep u.iface u.iface u.rx u.rx u.peers (u.peers.set u.slot.val p u.slot.isLt) e ∧
      TableRejectNoop u.rx u.peers (u.peers.set u.slot.val p u.slot.isLt) e :=
  ⟨⟨rfl, allInv_set u.slot.isLt hall hstep.1.1,
      view_lift (k := u.slot) (by simpa [slot_toNat u.slot.isLt] using hstep.1.2.1), hstep.1.2.2.1,
      allStampMono_set u.slot.isLt hstep.1.2.2.2⟩,
    ⟨fun h => ⟨allPeerStateEq_set u.slot.isLt (hstep.2.1 h).1, (hstep.2.1 h).2⟩, fun h =>
      ⟨allPeerStateEq_set u.slot.isLt (hstep.2.2 h).1, (hstep.2.2 h).2⟩⟩⟩

/-! ## One peer of the table -/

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
    (try mp_split_hyps)
    (try
        simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
          Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
          Millipede.Core.Ty.admitsPassed, Millipede.Core.Ty.admits, Millipede.Core.Scalar.size,
          Bool.and_eq_true, Millipede.Data.toVal_usize, onDatagram.sig, onInit.sig, onResponse.sig,
          onTransport.sig] at *)
    (try
        simp only [onDatagram.Pre, onDatagram.Post, PeerDatagramStep, PeerRejectNoop,
          UnknownDatagram, PeerMonStep, PeerMonMove, PeerSessionsUnchanged, DeliverRouteOk,
          onInit.Pre, onInit.Post, onCookie.Pre, onCookie.Post, onResponse.Pre, onResponse.Post,
          onTransport.Pre, onTransport.Post, Peer.Inv, PeerStateEq, Peer.model] at *)
    (try
        have vec_headD_zero : ∀ v : Vector UInt8 2048, v.toList.headD 0 = v[0] := fun v =>
          (getElem_zero_eq v (by omega)).symm)
    (try simp only [vec_headD_zero] at *)
    (try mp_split_hyps)
    (try simp only [true_and, and_true])
    first
    | done
    | exact True.intro
    | omega
    | (simp_all; done)
    | (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all [StampMono])
    | ( refine ⟨_, ‹_ = world ++ _›, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
        · simp_all
        · simp_all
        · intro e he
          first
          | exact tunEvent_of_noTunWrite (‹∀ (e : Event), e ∈ _ → NoTunWrite e› e he)
          | ( intro ⟨h1, h2⟩
              have hsf : startsSession e = false := startsSession_false_of_lt h2
              obtain ⟨k, i, hk, hlong, hpeer⟩ :=
                ‹∀ (e : Event),
                      e ∈ _ → e.call.name = ExternName.syscall 1 ∧ startsSession e = false → _›
                  e he ⟨h1, hsf⟩
              exact ⟨k, i, hk, hlong, by omega⟩)
        · simp_all [StampMono]
        · intro hbad; simp_all
        · intro h3; simp_all)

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
          TableStep.ofPeerSet (u := ⟨iface, rx, peers, ⟨k, hk⟩⟩) ‹AllInv _›
            ⟨‹PeerDatagramStep _ _ _ _ _ _›, ‹PeerRejectNoop _ _ _ _›⟩⟩
  all_goals
    try
      refine ⟨by omega, ?_, ‹AllInv _› k (by omega)⟩
      simp [UInt64.lt_iff_toNat_lt, slot_toNat (by omega)]; omega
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
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    have := Millipede.Effect.pow_bits_ge ctx.width
    (try
        simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
          Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
          Millipede.Core.Ty.admitsPassed, Millipede.Core.Ty.admits, Millipede.Core.Scalar.size,
          Bool.and_eq_true, Millipede.Data.toVal_usize, takeInitiation.sig, checkInitiationLoad.sig,
          takeFor.sig] at *)
    (try
        simp only [takeInitiation.Pre, takeInitiation.Post, IfaceFrame, TableStep, TableRejectNoop,
          checkInitiationLoad.Pre, checkInitiationLoad.Post, takeFor.Pre, takeFor.Post,
          Scalar.toNat_usize, decide_eq_true_eq, true_and] at *)
    (try
        have vec_headD_zero : ∀ v : Vector UInt8 2048, v.toList.headD 0 = v[0] := fun v =>
          (getElem_zero_eq v (by omega)).symm)
    (try simp only [vec_headD_zero] at *)
    (try mp_split_hyps)
    (try simp only [beq_self_eq_true, true_and, and_true])
    first
    | done
    | exact True.intro
    | exact PUnit.unit
    | (exact decide_eq_true_any (Nat.lt_of_lt_of_le (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›))
    | omega
    | (exact ⟨rfl, Nat.lt_of_lt_of_le (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›⟩)
    | (exact decide_eq_true (Nat.lt_of_lt_of_le (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›))
    | (exact ⟨rfl, decide_eq_true (Nat.lt_of_lt_of_le (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›)⟩)
    | ( refine
          ⟨_, ‹_ = world ++ _›, ⟨‹_ = iface.recvs›, ‹_ = iface.routes›, ‹_ = iface.peers›⟩,
            ⟨‹_ = iface.routes›, ‹AllInv _›,
              view_noop ‹_ = iface.recvs›
                ((‹∀ p : PeerPhase, (peerMon 0 (ctxOf iface rx)).run p _ = some p›) _),
              fun e he => tunEvent_of_noTunWrite (‹∀ e ∈ _, NoTunWrite e› e he),
              allStampMono_refl _⟩,
            fun hbad => ⟨allPeerStateEq_refl _, ?_⟩⟩
        have h_r :
          (rx.datagram[0] ≠ 1 ∨ ¬initMacOkSpec iface.pub.toList rx.datagram.toList) →
            _ = false ∧ _ = ([] : List Event) :=
          ‹_›
        exact (h_r (Or.inr hbad)).2)
    | (exfalso; (try simp only [sizeMax] at *); omega)
    |
      (refine ⟨⟨by omega, by omega, ‹AllInv _›, by omega, by omega⟩, ?_, ?_⟩ <;>
          first
          | assumption
          |
            exact
              @decide_eq_true _ (Nat.decLt _ (Core.Scalar.size ctx.width Core.Scalar.usize))
                (Nat.lt_of_lt_of_le (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›))
    | ( constructor
        refine
          ⟨?_, ⟨‹_ = iface.recvs›, ‹_ = iface.routes›, ‹_ = iface.peers›⟩,
            ⟨‹_ = iface.routes›, ‹AllInv _›, ?_, ?_, ‹AllStampMono _ _›⟩, ?_⟩
        · apply eq_append_trans
          · assumption
          · assumption
        · rw [Trace.Monitor.run_append,
            view_noop ‹_ = iface.recvs›
              ((‹∀ p : PeerPhase, (peerMon 0 (ctxOf iface rx)).run p _ = some p›) _)]
          exact ‹protocol.run _ _ = some _›
        · intro e he
          rcases List.mem_append.mp he with he1 | he2
          · exact tunEvent_of_noTunWrite (‹∀ e ∈ _, NoTunWrite e› e he1)
          · have h_routes : _ = iface.routes := ‹_ = iface.routes›
            rw [← h_routes]
            solve_by_elim
        · intro hbad
          exfalso
          have h_r :
            (rx.datagram[0] ≠ 1 ∨ ¬initMacOkSpec iface.pub.toList rx.datagram.toList) →
              _ = false ∧ _ = ([] : List Event) :=
            ‹_›
          have _h_f := (h_r (Or.inr hbad)).1
          simp_all)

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
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals
    first
    | done
    | exact True.intro
    | ( (try simp only [takeFor.Pre, le32At.Pre, takeInitiation.Pre])
        first
        | done
        | exact True.intro
        | omega
        | ( (try mp_split_hyps)
            (try
                simp only [takeDatagram.Pre, takeDatagram.Post, IfaceFrame, TableStep,
                  TableRejectNoop, InvalidDatagram, UnknownDatagram, takeFor.Post,
                  takeInitiation.Post, Scalar.toNat_usize, decide_eq_true_eq, true_and] at *)
            (try mp_split_hyps)
            first
            | exact absurd ‹false = true› Bool.false_ne_true
            | ( mp_admitted_args
                have := Millipede.Effect.pow_bits_ge ctx.width
                (try
                    simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
                      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
                      Millipede.Core.Ty.admitsPassed, Millipede.Core.Ty.admits,
                      Millipede.Core.Scalar.size, Bool.and_eq_true, Millipede.Data.toVal_usize,
                      takeFor.sig, takeInitiation.sig])
                (try simp only [beq_self_eq_true, true_and, and_true])
                first
                | done
                | exact True.intro
                | omega
                | rfl
                |
                  (exact
                      decide_eq_true_any
                        (Nat.lt_of_lt_of_le (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›))
                | (exact ⟨rfl, Nat.lt_of_lt_of_le (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›⟩)
                | ( apply And.intro
                    repeat' apply And.intro
                    all_goals
                      first
                      | assumption
                      | omega
                      |
                        (exact
                            decide_eq_true_any
                              (Nat.lt_of_lt_of_le (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›))
                      |
                        (exact
                            @decide_eq_true _
                              (Nat.decLt _ (Core.Scalar.size ctx.width Core.Scalar.usize))
                              (Nat.lt_of_lt_of_le (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›))
                      | (have h_c : (rx.datagram[0] == 1) = true := ‹_›; exact beq_iff_eq.mp h_c)))
            | ( refine
                  ⟨[], (List.append_nil world).symm,
                    ⟨?_, Trace.Monitor.run_nil _ _, ?_, allStampMono_refl _⟩, fun _ =>
                    ⟨allPeerStateEq_refl _, rfl⟩⟩
                · assumption
                · intro _ h; cases h)
            | ( refine
                  ⟨_, ‹_ = world ++ _›, ⟨‹_ = iface.recvs›, ‹_ = iface.routes›, ‹_ = iface.peers›⟩,
                    ⟨‹_ = iface.routes›, ?_, ‹protocol.run _ _ = some _›, ‹∀ e ∈ _, TunEvent _ e›,
                      ‹AllStampMono _ _›⟩,
                    fun hbad => ?_⟩
                · assumption
                · have h1 : rx.datagram[0] = 1 := beq_iff_eq.mp ‹(rx.datagram[0] == 1) = true›
                  have h2 : n = 148 := beq_iff_eq.mp ‹(n == 148) = true›
                  rcases hbad with ⟨ha, _⟩ | ⟨_, hb | hb⟩ | ⟨hc, _⟩ | ⟨hd, _⟩ | ⟨he, _⟩
                  · exact absurd h1 ha
                  · exact absurd h2 hb
                  · exact ‹¬initMacOkSpec _ _ → _› hb
                  · rw [h1] at hc; exact absurd hc (by decide)
                  · rw [h1] at hd; exact absurd hd (by decide)
                  · rw [h1] at he; exact absurd he (by decide))
            | ( refine
                  ⟨_, ‹_ = world ++ _›,
                    ⟨?_, ‹protocol.run _ _ = some _›, ‹∀ e ∈ _, TunEvent _ e›, ‹AllStampMono _ _›⟩,
                    fun hbad => ?_⟩
                · assumption
                · simp only [beq_iff_eq] at *
                  rcases hbad with h1 | ⟨h2, _⟩ | ⟨h3, h3n⟩ | ⟨h4, _⟩ | ⟨_h5, _h5n⟩
                  · refine (?_ : _ → _) h1; assumption
                  · first
                    | ( have h_k : rx.datagram[0] = 4 := ‹rx.datagram[0] = 4›
                        rw [h2] at h_k; exact absurd h_k (by decide))
                    | ( have h_k : rx.datagram[0] = 2 := ‹rx.datagram[0] = 2›
                        rw [h2] at h_k; exact absurd h_k (by decide))
                    | ( have h_k : rx.datagram[0] = 3 := ‹rx.datagram[0] = 3›
                        rw [h2] at h_k; exact absurd h_k (by decide))
                  · first
                    | ( have h_k : rx.datagram[0] = 4 := ‹rx.datagram[0] = 4›
                        rw [h3] at h_k; exact absurd h_k (by decide))
                    | exact absurd ‹n = 92› h3n
                    | ( have h_k : rx.datagram[0] = 3 := ‹rx.datagram[0] = 3›
                        rw [h3] at h_k; exact absurd h_k (by decide))
                  · refine (?_ : _ → _) h4; assumption
                  · first
                    | omega
                    | ( have h_k : rx.datagram[0] = 2 := ‹rx.datagram[0] = 2›
                        rw [_h5] at h_k; exact absurd h_k (by decide))
                    | ( have h_k : rx.datagram[0] = 3 := ‹rx.datagram[0] = 3›
                        rw [_h5] at h_k; exact absurd h_k (by decide)))))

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
    try
      simp only [sendOn.Pre, sendOn.Post, PeerMonStep, PeerMonNoRxStep, sendData.Pre, sendData.Post,
        holdPacket.Pre, Peer.Inv] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals grind [ctxOf_recvs, Peer.Inv]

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
          TableNoTunStep.ofPeerSet (u := ⟨iface, rx, peers, ⟨k, hk⟩⟩) ‹AllInv _›
            ⟨‹PeerMonStep _ _ _ _ _ _›, ‹∀ e ∈ _, NoTunWrite e›⟩⟩
  all_goals
    try
      refine ⟨?_, by omega, ‹AllInv _› k (by omega)⟩
      simp [UInt64.lt_iff_toNat_lt, slot_toNat (by omega)]; omega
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
      simp only [peerTimers.Pre, peerTimers.Post, PeerMonStep, PeerMonNoRxStep, resend.Pre,
        resend.Post, startWanted.Pre, startWanted.Post, sendHeld.Pre, sendHeld.Post,
        passiveKeepalive.Pre, passiveKeepalive.Post, persistentKeepalive.Pre,
        persistentKeepalive.Post] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals grind [ctxOf_recvs, List.append_nil, List.append_assoc]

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
          TableNoTunStep.ofPeerSet (u := ⟨iface, rx, peers, ⟨k, hk⟩⟩) ‹AllInv _›
            ⟨‹PeerMonStep _ _ _ _ _ _›, ‹∀ e ∈ _, NoTunWrite e›⟩⟩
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
    try
      simp only [initiateOn.Pre, initiateOn.Post, PeerMonStep, PeerMonNoRxStep, initiate.Pre,
        initiate.Post, Peer.Inv] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals grind [ctxOf_recvs, Peer.Inv]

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
          TableNoTunStep.ofPeerSet (u := ⟨iface, rx, peers, ⟨k, hk⟩⟩) ‹AllInv _›
            ⟨‹PeerMonStep _ _ _ _ _ _›, ‹∀ e ∈ _, NoTunWrite e›⟩⟩
  all_goals grind [AllInv, slot_toNat, Peer.Inv]

end Millipede.Examples.Wg

mp unit
