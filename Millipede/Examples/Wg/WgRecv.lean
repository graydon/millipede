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

open Millipede Millipede.Lib Millipede.Lib.Proof Millipede.Lib.Sys Millipede.Lib.Args Millipede.Lib.Crypto.X25519

/-! ## Events -/

-- Read a packet from the device `fd` into `pkt`: its length, or a negated error number, such as
-- when none is waiting.
set_option mp.autoProve false in
public mp def readDev (fd : UInt64) (pkt : &mut Arr UInt8 2048) ensures QuietStep events : Int64 :=
  do
  return fdRead fd (&mut pkt[0...<2048])

mp prove readDev by
  intro ctx meets world
  have h_read := fdRead.triple ctx
  mp_vcgen [h_read]
  all_goals try clear h_read meets
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try simp only [readDev.Pre, readDev.Post, QuietStep, sizeMax] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    grind [Quiet, NoTunWrite, noTunWrite_of_ne, Trace.always_cons, Trace.always_nil, quiet_of_name]

/-- The first of the first `k` bytes of a list, for `k` at least 1, is its first. -/
theorem headD_take_of_pos {l : List UInt8} {k : Nat} (hk : 0 < k) :
    (l.take k).headD 0 = l.headD 0 := by cases l <;> cases k <;> simp_all

-- Write the IPv4 or IPv6 packet in the first `len` bytes of `pkt` to the device `fd`. Its first
-- byte, below 112, is not that of a session's start.
set_option mp.autoProve false in
mp def writeDev (fd : UInt64) (pkt : &Arr UInt8 2048) (len : usize) requires
  1 ≤ len ∧ len ≤ 2048 ∧ pkt[0] < 112 ensures
  Trace.Always Quiet events ∧
    (∀ e ∈ events,
      e.call.name = .syscall 1 ∧ startsSession e = false ∧ e.call.bytesIn = pkt.toList.take len) :
  Unit := do
  let _ := fdWrite fd (&pkt[0...<len])

mp prove writeDev by
  intro ctx meets world
  have h_fdWrite := fdWrite.triple ctx
  mp_vcgen [h_fdWrite]
  all_goals try clear h_fdWrite meets
  all_goals
    try mp_split_hyps
    try simp only [writeDev.Pre, writeDev.Post, sizeMax] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    refine ⟨_, ‹_ = world ++ _›, ?_, ?_⟩
    · grind [Quiet, startsSession, headD_take_of_pos, List.drop_zero, Trace.always_cons,
        Trace.always_nil]
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      refine ⟨?_, ?_, ?_⟩ <;> grind [startsSession, headD_take_of_pos, List.drop_zero]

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
  all_goals try simp only [resetWindow.Pre, resetWindow.Post, clearFrom.Pre] at *
  all_goals try exact True.intro
  all_goals omega

-- Start the session `s` with the keys `keys`, this peer's index `index`, the other peer's index
-- `remote` and the time `now`.
set_option mp.autoProve false in
mp def startSession (s : &mut Session) (index : UInt64) (remote : UInt64) (now : UInt64) ensures
  s'.valid = true ∧ s'.sendNext = 0 : Unit := do
  s.valid := true
  s.index := index
  s.remote := remote
  s.sendNext := 0
  s.born := now
  resetWindow (&mut s.window)

mp prove startSession by
  mp_vcgen
  all_goals try simp only [startSession.Pre, startSession.Post, resetWindow.Pre] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals simp

-- Check the response in the first 92 bytes of `d` to the initiation of `hs`, made with the private
-- key `priv` to the peer of `conf`, and keep the keys it derives in `keys`: false when it does not
-- hold.
set_option mp.autoProve false in
mp def consumeResp (priv : &Arr (Secret UInt8) 32) (conf : &PeerConf) (pkeys : &(Secret PeerKeys))
  (hs : &Handshake) (d : &Arr UInt8 2048) (keys : &mut KeyPair) : Bool := do
  return consume (&conf.statics) (&priv) (&pkeys.psk) (&pkeys.eph) (&pkeys.ck) (&hs.h)
      (&d[0...<responseLen]) (&mut keys.send) (&mut keys.recv)

mp prove consumeResp by
  mp_vcgen
  all_goals try simp only [consumeResp.Pre, consumeResp.Post, consume.Pre, sizeMax] at *
  all_goals try exact True.intro
  all_goals omega

/-- A peer keeps `Peer.Inv` and advances its peer monitor over `events`. -/
@[expose]
public def PeerMonMove (iface : Iface) (rx : Rx) (slot : Nat) (peer peer' : Peer)
    (events : List Event) : Prop :=
  peer'.Inv ∧ (peerMon slot (ctxOf iface rx)).run peer.mon.phase events = some peer'.mon.phase

/-- Sentinel length returned when a transport message is rejected. -/
private abbrev rejectLen : Nat :=
  4096

/-- A current session's validity and send counter are preserved. -/
private def CurFrame (cur cur' : Session) : Prop :=
  cur'.valid = cur.valid ∧ cur'.sendNext = cur.sendNext

/-- All three session slots `cur`, `prev`, and `next` are unchanged. -/
private def SessionsUnchanged (cur cur' prev prev' next next' : Session) : Prop :=
  cur' = cur ∧ prev' = prev ∧ next' = next

/-- Returning `rejectLen`, or receiving a non-type-4 or short datagram, leaves peer sessions and
monitor state untouched and emits no events. -/
private def TransportRejectFrame (rx : Rx) (n result : Nat) (peer peer' : Peer)
    (events : List Event) : Prop :=
  (result = rejectLen → PeerSessionsUnchanged peer' peer ∧ events = []) ∧
    ((rx.datagram[0] ≠ 4 ∨ n < 32) →
      result = rejectLen ∧ PeerSessionsUnchanged peer' peer ∧ events = [])

/-- Any TUN-write event emitted by `onTransport` carries a source IP whose longest-prefix route
in `routes` belongs to `slot`. -/
@[expose]
public def DeliverRouteOk (routes : Routes) (slot : Nat) (e : Event) : Prop :=
  e.call.name = .syscall 1 ∧ startsSession e = false →
    ∃ k,
      ∃ i : Fin routes.toList.length,
        addrKeySpec 12 8 e.call.bytesIn e.call.bytesIn.length = some k ∧
          Longest routes.toList k i ∧ (routes.toList.get i).peer = slot

-- Start the session of the keys in `bufs.keys` from the response in `rx`, after writing
-- `session PP i N` to standard output, and keep the session before it for receiving.
set_option mp.autoProve false in
mp def install (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (pkeys : &mut (Secret PeerKeys))
  (rx : &Rx) (bufs : &Bufs) requires
  slot < 16 ∧
    rx.datagram[0] = 2 ∧ peer.mon.pending = true ∧ peer.mon.sentAt.toNat < iface.recvs.toNat ensures
  PeerMonStep iface rx slot peer peer' events ∧ (∀ e ∈ events, NoTunWrite e) : Unit := do
  peer.timers.sessions := peer.timers.sessions +% 1
  logSession slot 105 peer.timers.sessions
  peer.prev := peer.cur
  pkeys.prevSend := pkeys.curSend
  pkeys.prevRecv := pkeys.curRecv
  pkeys.curSend := bufs.keys.send
  pkeys.curRecv := bufs.keys.recv
  startSession (&mut peer.cur) peer.hs.sender (le32At (&rx.datagram) 4) iface.now
  zeroizeHandshake (&mut peer.hs) (&mut pkeys.eph) (&mut pkeys.ck)
  peer.mon.pending := false
  peer.mon.live := true
  peer.mon.next := 0

mp prove install by
  intro ctx meets world
  have h_log := fun slot role count w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.logSession" logSession.coreSpec (by simp [install.specs]))
      exact_unit (slot, role, count) w
  dsimp only at h_log
  mp_vcgen [h_log]
  all_goals try clear h_log meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, install.sig, logSession.sig] at *
    try
      simp only [install.Pre, install.Post, PeerMonStep, logSession.Pre, logSession.Post,
        SessionLogEvent, startSession.Pre, startSession.Post, zeroizeHandshake.Pre,
        zeroizeHandshake.Post, le32At.Pre] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    grind [Mon.phase, Peer.Inv, Session.Covers, ctxOf, startStep, noTunWrite_of_startsSession]

-- Take the datagram of `n` bytes in `rx` as a response: when it answers the initiation in progress
-- and holds, start its session and send the session's first message, empty.
set_option mp.autoProve false in
public mp def onResponse (iface : &Iface) (slot : UInt64) (peer : &mut Peer)
  (pkeys : &mut (Secret PeerKeys)) (rx : &Rx) (bufs : &mut Bufs) (n : usize) requires
  n ≤ 2048 ∧ slot < 16 ∧ peer.Inv ensures
  PeerMonStep iface rx slot peer peer' events ∧
    (∀ e ∈ events, NoTunWrite e) ∧
    ((rx.datagram.toList.headD 0 ≠ 2 ∨ n ≠ responseLen) → peer' = peer ∧ events = []) :
  Unit := do
  if
      rx.datagram[0] != 2 || n != responseLen || !peer.hs.active || !peer.mon.pending ||
        peer.mon.sentAt ≥ iface.recvs then
    return
  if le32At (&rx.datagram) 8 != peer.hs.sender then
    return
  if
      !consumeResp (&iface.priv) (&peer.conf) (&pkeys) (&peer.hs) (&rx.datagram)
          (&mut bufs.keys) then
    return
  install (&iface) slot (&mut peer) (&mut pkeys) (&rx) (&bufs)
  let _ := sendData (&iface) slot (&mut peer) (&pkeys) (&mut bufs) 0

/-- Interface, datagram buffer, and peer slot bundled for single-peer monitor composition helpers.
This is data. -/
private structure PeerStepCtx where
  /-- interface state -/
  iface : Iface
  /-- received datagram buffer -/
  rx : Rx
  /-- peer slot index -/
  slot : Nat

/-- Combines a `PeerMonStep` from `install` with a `PeerMonNoRxStep` from `sendData` to close the
success branch of `onResponse`. Proved by `Trace.Monitor.run_append` and `ctxOf`. -/
private theorem onResponse_step {c : PeerStepCtx} {p0 p1 p2 : Peer} {e1 e2 : List Event}
    (h1 : PeerMonStep c.iface c.rx c.slot p0 p1 e1) (h1nt : ∀ e ∈ e1, NoTunWrite e)
    (h2 : PeerMonNoRxStep c.iface c.slot p1 p2 e2) :
    PeerMonStep c.iface c.rx c.slot p0 p2 (e1 ++ e2) ∧ ∀ e ∈ e1 ++ e2, NoTunWrite e := by
  refine ⟨⟨h2.inv, ?_, h2.stampEq.trans h1.2.2⟩, fun e he => ?_⟩
  · rw [Trace.Monitor.run_append, h1.2.1, Option.bind_some]
    exact h2.run (ctxOf c.iface c.rx) rfl
  · rcases List.mem_append.mp he with he1 | he2
    · exact h1nt e he1
    · exact h2.noTun e he2

mp prove onResponse by
  intro ctx meets world
  have h_install := fun iface slot peer pkeys rx bufs w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.install"
        install.coreSpec (by simp [onResponse.specs]))
      (exact_pair exact_1) (iface, slot, peer, pkeys, rx, bufs) w
  have h_send := fun iface slot peer pkeys bufs len w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.sendData" sendData.coreSpec (by simp [onResponse.specs]))
      (exact_pair exact_1) (iface, slot, peer, pkeys, bufs, len) w
  dsimp only at h_install h_send
  mp_vcgen [h_install, h_send]
  all_goals try clear h_install h_send meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    have := Millipede.Effect.pow_bits_ge ctx.width
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, onResponse.sig, install.sig, sendData.sig] at *
    try
      simp only [onResponse.Pre, onResponse.Post, install.Pre, install.Post, sendData.Pre,
        sendData.Post, le32At.Pre, consumeResp.Pre, UInt64.le_iff_toNat_le] at *
    try mp_split_hyps
    try simp only [true_and, and_true]
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try (
        refine ⟨[], (List.append_nil world).symm, ?_⟩
        simp_all [PeerMonStep, Peer.Inv]
        done)
  all_goals
    try (
        obtain ⟨hmon, hnt⟩ :=
          onResponse_step (c := ⟨iface, rx, slot.toNat⟩) (by assumption) (by assumption)
            (by assumption)
        refine ⟨_, eq_append_trans ‹_ = _ ++ _› ‹_ = world ++ _›, hmon, hnt, fun h => ?_⟩
        simp_all [getElem_zero_eq]
        done)
  all_goals grind [PeerMonStep, Peer.Inv, ctxOf, List.append_nil, List.append_assoc]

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
  all_goals try simp only [sameKey.Pre, sameKey.Post, Scalar.toNat_usize] at *
  all_goals try exact True.intro
  all_goals omega

-- Whether the initiation in the first 148 bytes of `d` carries the first MAC of the interface
-- whose public key is `pub`.
/-- Pure spec for whether the 148-byte initiation in `d` carries a valid `mac1` for `pub`. -/
@[expose]
public def initMacOkSpec (pub : List UInt8) (d : List UInt8) : Prop :=
  mac1Spec pub (d.take 116) = ((d.drop 116).take 16).map UInt8.toNat

set_option mp.autoProve false in
public mp def initMacOk (pub : &Arr UInt8 32) (d : &Arr UInt8 2048) ensures
  result = true ↔ initMacOkSpec pub.toList d.toList : Bool := mac1Ok (&pub) (&d[0...<initiationLen])

mp prove initMacOk by
  mp_vcgen
  all_goals
    try
      simp only [initMacOk.Pre, initMacOk.Post, mac1Ok.Pre, mac1Ok.Post, initMacOkSpec,
        initiationLen, Slice.len, sizeMax] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    mp_split_hyps
    have hlen : x.toList = List.take initiationLen d.toList := by simp_all
    rw [‹(_ = true) = _›, hlen, List.length_take, Vector.length_toList]
    simp [initiationLen, List.take_take, List.drop_take]

/-- An outbound event sending a type-3 cookie reply for slot 0 after receiving an initiation. This
is proof-only evidence. -/
private structure SendCookieEvent (c : Ctx) (e : Event) : Prop where
  /-- the event is a UDP send -/
  isSend : e.call.name = sendName
  /-- the WireGuard message type byte is 3 -/
  isType3 : kindOf e = 3
  /-- the peer slot tag is 0 -/
  slotZero : tagOf e = 0
  /-- the last received datagram had type 1 -/
  lastInit : c.last = 1

/-- Sending a type-3 cookie reply after an initiation keeps peer 0's monitor phase unchanged. Proved
by unfolding `peerMon` and `sendStep`. -/
private theorem run_cookie {c : Ctx} {p : PeerPhase} {e : Event} (h : SendCookieEvent c e) :
    (peerMon 0 c).run p [e] = some p := by
  simp [peerMon, h.isSend, h.isType3, h.slotZero, sendStep, h.lastInit]

-- Send a 64-byte type-3 cookie reply for an initiation that failed `mac2` under load.
set_option mp.autoProve false in
mp def sendCookieReply (iface : &Iface) (rx : &Rx) (cookie : &Arr (Secret UInt8) 16)
  (bufs : &mut Bufs) requires rx.datagram[0] = 1 ensures
  (∀ e ∈ events, NoTunWrite e) ∧
    ∀ p : PeerPhase, (peerMon 0 (ctxOf iface rx)).run p events = some p :
  Unit := do
  if !readRandom iface.rand (&mut bufs.rnd) 24 then
    return
  let mut ckey : Arr UInt8 32 := .replicate _ 0
  cookieKey (&iface.pub) (&mut ckey)
  let mut nonce : Arr UInt8 24 := .replicate _ 0
  for i in 0...<24 do
    nonce[i] := bufs.rnd[i]
  let mut mac1 : Arr UInt8 16 := .replicate _ 0
  for i in 0...<16 do
    mac1[i] := rx.datagram[116 + i]
  let mut ct : Arr UInt8 32 := .replicate _ 0
  if !sealCookie (&ckey) (&nonce) (&cookie) (&mac1) (&mut ct) then
    return
  bufs.hs[1] := 0
  bufs.hs[2] := 0
  bufs.hs[3] := 0
  for i in 0...<4 do
    bufs.hs[4 + i] := rx.datagram[4 + i]
  for i in 0...<24 do
    bufs.hs[8 + i] := nonce[i]
  for i in 0...<32 do
    bufs.hs[32 + i] := ct[i]
  sendKind iface.udp (&mut bufs.hs) cookieReplyLen (&rx.src) 0 3

mp prove sendCookieReply by
  intro ctx meets world
  have h_rand := fun rand out len w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.readRandom" readRandom.coreSpec
        (by simp [sendCookieReply.specs]))
      exact_1 (rand, out, len) w
  have h_sendKind := fun fd msg len addr slot kind w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.sendKind" sendKind.coreSpec (by simp [sendCookieReply.specs]))
      exact_1 (fd, msg, len, addr, slot, kind) w
  dsimp only at h_rand h_sendKind
  mp_vcgen [h_rand, h_sendKind]
  all_goals try clear h_rand h_sendKind meets
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals
    mp_admitted_args
    try mp_split_hyps
    have := Millipede.Effect.pow_bits_ge ctx.width
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, sendCookieReply.sig, readRandom.sig, sendKind.sig] at *
    try
      simp only [sendCookieReply.Pre, sendCookieReply.Post, readRandom.Pre, readRandom.Post,
        cookieKey.Pre, sealCookie.Pre, sendKind.Pre, sendKind.Post, Scalar.toNat_usize,
        UInt64.reduceToNat] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact ⟨[], (List.append_nil world).symm, by simp, fun _ => rfl⟩
  all_goals
    grind [Trace.Monitor.run_append, run_quiet, run_cookie, SendCookieEvent.mk, ctxOf,
      noTunWrite_of_ne, Trace.Always, List.append_nil, List.append_assoc]

-- Rotate the responder cookie secret if 120s have elapsed.
set_option mp.autoProve false in
mp def rotateCookieSecret (iface : &mut Iface) (bufs : &mut Bufs) ensures
  IfaceFrame iface iface' ∧ QuietStep events : Unit := do
  if iface.cookieSecretAt != 0 && iface.now -% iface.cookieSecretAt < 120000 then
    return
  if !readRandom iface.rand (&mut bufs.rnd) 32 then
    return
  for i in 0...<32
      invariant _ _ => IfaceFrame iface iface' do
    iface.cookieSecret[i] := bufs.rnd[i]
  iface.cookieSecretAt := iface.now

mp prove rotateCookieSecret by
  intro ctx meets world
  have h_rand := fun rand out len w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.readRandom" readRandom.coreSpec
        (by simp [rotateCookieSecret.specs]))
      exact_1 (rand, out, len) w
  dsimp only at h_rand
  mp_vcgen [h_rand]
  all_goals try clear h_rand meets
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals
    mp_admitted_args
    try mp_split_hyps
    have := Millipede.Effect.pow_bits_ge ctx.width
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, rotateCookieSecret.sig, readRandom.sig] at *
    try
      simp only [rotateCookieSecret.Pre, rotateCookieSecret.Post, IfaceFrame, QuietStep,
        readRandom.Pre, readRandom.Post, Scalar.toNat_usize, true_and] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact ⟨[], (List.append_nil world).symm, by simp [Trace.always_nil]⟩
  all_goals try exact ⟨_, ‹_ = world ++ _›, ‹Trace.Always Quiet _›, ‹Trace.Always NoTunWrite _›⟩
  all_goals grind [Trace.always_append, List.append_nil, List.append_assoc]

private theorem vec_headD_zero (v : Vector UInt8 2048) : v.toList.headD 0 = v[0] := by
  cases v with
  | mk arr h =>
    rcases arr with ⟨l⟩
    cases l with
    | nil => simp at h
    | cons x xs => rfl

-- Check `mac1` and responder cookie load-shedding for an initiation of `148` bytes:
-- returns `false` (sending a 64-byte type-3 cookie reply if `mac1` holds and load requires `mac2`,
-- or sending nothing if `mac1` fails) when the initiation must not proceed to DH.
set_option mp.autoProve false in
public mp def checkInitiationLoad (iface : &mut Iface) (rx : &Rx) (bufs : &mut Bufs) ensures
  IfaceFrame iface iface' ∧
    (∀ e ∈ events, NoTunWrite e) ∧
    (∀ p : PeerPhase, (peerMon 0 (ctxOf iface rx)).run p events = some p) ∧
    ((rx.datagram.toList.headD 0 ≠ 1 ∨ ¬initMacOkSpec iface.pub.toList rx.datagram.toList) →
      result = false ∧ events = []) :
  Bool := do
  if rx.datagram[0] != 1 then
    return false
  if !initMacOk (&iface.pub) (&rx.datagram) then
    return false
  rotateCookieSecret (&mut iface) (&mut bufs)
  if iface.loadWindowAt == 0 || iface.now -% iface.loadWindowAt ≥ 1000 then
    iface.loadWindowAt := iface.now
    iface.loadCount := 1
  else if iface.loadCount < 0xFFFFFFFFFFFFFFFF then
    iface.loadCount := iface.loadCount + 1
  if iface.loadCount ≤ iface.limits.loadLimit then
    return true
  let mut cookie : Arr (Secret UInt8) 16 := .replicate _ 0
  makeCookie (&iface.cookieSecret) (&rx.src) (&mut cookie)
  if mac2OkSecret (&cookie) (&rx.datagram[0...<initiationLen]) then
    return true
  sendCookieReply (&iface) (&rx) (&cookie) (&mut bufs)
  return false

mp prove checkInitiationLoad by
  intro ctx meets world
  have h_rot := fun iface bufs w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.rotateCookieSecret"
        rotateCookieSecret.coreSpec (by simp [checkInitiationLoad.specs]))
      (exact_pair exact_1) (iface, bufs) w
  have h_rep := fun iface rx cookie bufs w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.sendCookieReply"
        sendCookieReply.coreSpec (by simp [checkInitiationLoad.specs]))
      exact_1 (iface, rx, cookie, bufs) w
  dsimp only at h_rot h_rep
  mp_vcgen [h_rot, h_rep]
  all_goals try clear h_rot h_rep meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    have := Millipede.Effect.pow_bits_ge ctx.width
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, checkInitiationLoad.sig, rotateCookieSecret.sig, sendCookieReply.sig] at *
    try
      simp only [checkInitiationLoad.Pre, checkInitiationLoad.Post, IfaceFrame, QuietStep,
        initMacOk.Pre, initMacOk.Post, rotateCookieSecret.Pre, rotateCookieSecret.Post,
        makeCookie.Pre, mac2OkSecret.Pre, sendCookieReply.Pre, sendCookieReply.Post, initiationLen,
        sizeMax, vec_headD_zero, Scalar.toNat_u64, UInt64.reduceToNat, true_and] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact ⟨[], (List.append_nil world).symm, by simp_all⟩
  all_goals
    try
      refine ⟨_, ‹_ = world ++ _›, ?_⟩
      simp_all [run_quiet]
      try exact ‹Trace.Always NoTunWrite _›
  all_goals
    grind [Trace.Monitor.run_append, run_quiet, run_cookie, ctxOf, Trace.Always, List.append_nil,
      List.append_assoc]

-- Check the initiation in the first 148 bytes of `d` to the interface of the keys `priv` and
-- `pub`, and keep what it carries in `init`: false when it does not hold.
set_option mp.autoProve false in
public mp def takeInit (priv : &Arr (Secret UInt8) 32) (pub : &Arr UInt8 32) (d : &Arr UInt8 2048)
  (init : &mut Init) : Bool := consumeInit (&priv) (&pub) (&d[0...<initiationLen]) (&mut init)

mp prove takeInit by
  mp_vcgen
  all_goals try simp only [takeInit.Pre, takeInit.Post, consumeInit.Pre, sizeMax] at *
  all_goals try exact True.intro
  all_goals omega

-- Make the response to the initiation in `bufs.init` with a new ephemeral key and the index
-- `index`, read from `bufs.rnd`, into `bufs.hs`, and its keys into `bufs.keys`: false when a
-- shared secret is zero.
set_option mp.autoProve false in
mp def makeResponse (psk : &Arr (Secret UInt8) 32) (bufs : &mut Bufs) (index : UInt64) ensures
  bufs'.init = bufs.init : Bool := do
  let mut eph : Arr (Secret UInt8) 32 := .replicate _ 0
  takeEph (&mut eph) (&bufs.rnd)
  return respond (&psk) (&eph) (&bufs.init) index (&mut bufs.hs) (&mut bufs.keys.send)
      (&mut bufs.keys.recv)

mp prove makeResponse by
  mp_vcgen
  all_goals try simp only [makeResponse.Pre, makeResponse.Post, takeEph.Pre, respond.Pre] at *
  all_goals try exact True.intro
  all_goals omega

/-- An outbound event sending a type-2 response to slot `i` after receiving an initiation. This is
proof-only evidence. -/
private structure SendRespEvent (i : Nat) (c : Ctx) (e : Event) : Prop where
  /-- the event is a UDP send -/
  isSend : e.call.name = sendName
  /-- the WireGuard message type byte is 2 -/
  isType2 : kindOf e = 2
  /-- the peer slot tag matches `i` -/
  slotEq : tagOf e = i
  /-- the last received datagram had type 1 -/
  lastInit : c.last = 1

/-- The monitor of a peer takes a response sent to it, after an initiation received, by noting it.
Proved by unfolding `peerMon` and `sendStep`. -/
private theorem run_resp {i : Nat} {c : Ctx} {p : PeerPhase} {e : Event} (h : SendRespEvent i c e) :
    (peerMon i c).run p [e] = some { p with responded := true } := by
  simp [peerMon, h.isSend, h.isType2, h.slotEq, sendStep, h.lastInit]

-- Send the response in `bufs.hs` to the peer in slot `slot` at `addr`, note it in `mon`, and keep
-- its session, with this peer's index `index`, in `next`.
set_option mp.autoProve false in
mp def sendResponse (iface : &Iface) (slot : UInt64) (rx : &Rx) (mon : &mut Mon)
  (next : &mut Session) (nextSend nextRecv : &mut Arr (Secret UInt8) 32) (bufs : &mut Bufs)
  (addr : &Arr UInt8 16) (index : UInt64) requires slot < 16 ∧ rx.datagram[0] = 1 ensures
  mon'.live = mon.live ∧
    mon'.next = mon.next ∧
    (peerMon slot (ctxOf iface rx)).run mon.phase events = some mon'.phase ∧
    (∀ e ∈ events, NoTunWrite e) :
  Unit := do
  sendKind iface.udp (&mut bufs.hs) responseLen (&addr) slot 2
  mon.responded := true
  nextSend := bufs.keys.send
  nextRecv := bufs.keys.recv
  startSession (&mut next) index bufs.init.sender iface.now

mp prove sendResponse by
  intro ctx meets world
  have h_sendKind := fun fd msg len addr slot kind w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.sendKind" sendKind.coreSpec (by simp [sendResponse.specs]))
      exact_1 (fd, msg, len, addr, slot, kind) w
  dsimp only at h_sendKind
  mp_vcgen [h_sendKind]
  all_goals try clear h_sendKind meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    have := Millipede.Effect.pow_bits_ge ctx.width
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, sendResponse.sig, sendKind.sig] at *
    try
      simp only [sendResponse.Pre, sendResponse.Post, sendKind.Pre, sendKind.Post, startSession.Pre,
        startSession.Post] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals grind [Mon.phase, ctxOf, run_resp, SendRespEvent.mk, noTunWrite_of_ne]

-- Answer the initiation from the peer in slot `slot` in `bufs.init`, received from `rx.src`, when
-- its timestamp is later than the peer's last: send the response there, which becomes the peer's
-- endpoint, and keep the session in `next`. A handshake of the peer's own in progress is no longer
-- sent again, though its response is still taken, as boringtun does when two initiations cross.
set_option mp.autoProve false in
mp def answerInit (iface : &Iface) (slot : UInt64) (peer : &mut Peer)
  (pkeys : &mut (Secret PeerKeys)) (rx : &Rx) (bufs : &mut Bufs) requires
  slot < 16 ∧ rx.datagram[0] = 1 ∧ peer.Inv ensures
  peer'.Inv ∧
    (peerMon slot (ctxOf iface rx)).run peer.mon.phase events = some peer'.mon.phase ∧
    (∀ e ∈ events, NoTunWrite e) ∧
    (peer'.marks.stamp = peer.marks.stamp ∨
      stampAfterSpec peer'.marks.stamp.toList peer.marks.stamp.toList) :
  Unit := do
  if !stampAfter (&bufs.init.stamp) (&peer.marks.stamp) then
    return
  if !readRandom iface.rand (&mut bufs.rnd) 36 then
    return
  let index :=
    bufs.rnd[32].toUInt64 ||| (bufs.rnd[33].toUInt64 <<< 8) ||| (bufs.rnd[34].toUInt64 <<< 16) |||
      (bufs.rnd[35].toUInt64 <<< 24)
  if !makeResponse (&pkeys.psk) (&mut bufs) index then
    return
  peer.marks.stamp := bufs.init.stamp
  peer.conf.endpoint := rx.src
  sendResponse (&iface) slot (&rx) (&mut peer.mon) (&mut peer.next) (&mut pkeys.nextSend)
      (&mut pkeys.nextRecv) (&mut bufs) (&peer.conf.endpoint) index
  peer.hs.retry := false

mp prove answerInit by
  intro ctx meets world
  have h_rand := fun rand out len w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.readRandom" readRandom.coreSpec (by simp [answerInit.specs]))
      exact_1 (rand, out, len) w
  have h_resp := fun iface slot rx mon next nextSend nextRecv bufs addr index w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.sendResponse"
        sendResponse.coreSpec (by simp [answerInit.specs]))
      (exact_pair (exact_pair (exact_pair (exact_pair exact_1))))
      (iface, slot, rx, mon, next, nextSend, nextRecv, bufs, addr, index) w
  dsimp only at h_rand h_resp
  mp_vcgen [h_rand, h_resp]
  all_goals try clear h_rand h_resp meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    have := Millipede.Effect.pow_bits_ge ctx.width
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, answerInit.sig, readRandom.sig, sendResponse.sig] at *
    try
      simp only [answerInit.Pre, answerInit.Post, readRandom.Pre, readRandom.Post, sendResponse.Pre,
        sendResponse.Post, stampAfter.Pre, stampAfter.Post, makeResponse.Pre, makeResponse.Post,
        Peer.Inv, Session.Covers] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try (
        refine ⟨[], (List.append_nil world).symm, ?_⟩
        simp_all
        done)
  all_goals grind [Peer.Inv, Session.Covers, Trace.Always, List.append_nil, List.append_assoc]

-- Answer the initiation of `n` bytes in `rx`, checked and kept in `bufs.init`, when it is from the
-- peer in slot `slot`.
set_option mp.autoProve false in
public mp def onInit (iface : &Iface) (slot : UInt64) (peer : &mut Peer)
  (pkeys : &mut (Secret PeerKeys)) (rx : &Rx) (bufs : &mut Bufs) (n : usize) requires
  slot < 16 ∧ peer.Inv ensures
  PeerMonMove iface rx slot peer peer' events ∧
    (∀ e ∈ events, NoTunWrite e) ∧
    (peer'.marks.stamp = peer.marks.stamp ∨
      stampAfterSpec peer'.marks.stamp.toList peer.marks.stamp.toList) ∧
    ((rx.datagram.toList.headD 0 ≠ 1 ∨ n ≠ initiationLen) → peer' = peer ∧ events = []) :
  Unit := do
  if rx.datagram[0] != 1 || n != initiationLen then
    return
  if !sameKey (&bufs.init.peer) (&peer.conf.statics.peer) then
    return
  answerInit (&iface) slot (&mut peer) (&mut pkeys) (&rx) (&mut bufs)

mp prove onInit by
  intro ctx meets world
  have h_ans := fun iface slot peer pkeys rx bufs w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.answerInit"
        answerInit.coreSpec (by simp [onInit.specs]))
      (exact_pair (exact_pair exact_1)) (iface, slot, peer, pkeys, rx, bufs) w
  dsimp only at h_ans
  mp_vcgen [h_ans]
  all_goals try clear h_ans meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, onInit.sig, answerInit.sig] at *
    try
      simp only [onInit.Pre, onInit.Post, PeerMonMove, answerInit.Pre, answerInit.Post, sameKey.Pre,
        Peer.Inv, Session.Covers, vec_headD_zero] at *
    try mp_split_hyps
    try simp only [true_and, and_true]
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try (
        simp_all
        done)
  all_goals
    try (
        refine ⟨[], (List.append_nil world).symm, ?_⟩
        simp_all
        done)
  all_goals
    refine ⟨_, ‹_ = world ++ _›, ?_, ?_, ?_, ‹_›, fun h => ?_⟩
    · simp_all
    · simp_all
    · simp_all
    · rcases h with h1 | h2
      · simp_all
      · simp_all

/-! ## Cookie replies -/

-- Take the datagram of `n` bytes in `d` as a cookie reply from the peer of `pc` to the initiation
-- whose first MAC `marks` keeps, and keep the cookie it carries in `marks` with the time `now`.
set_option mp.autoProve false in
public mp def onCookie (now : UInt64) (pc : &PeerConf) (marks : &mut Marks) (d : &Arr UInt8 2048)
  (n : usize) ensures marks'.stamp = marks.stamp : Unit := do
  if n != cookieReplyLen then
    return
  let mut key : Arr UInt8 32 := .replicate _ 0
  cookieKey (&pc.statics.peer) (&mut key)
  if openCookie (&key) (&d[0...<64]) (&marks.mac1) (&mut marks.cookie) then
    marks.cookieAt := now

mp prove onCookie by
  mp_vcgen
  all_goals try simp only [onCookie.Pre, onCookie.Post, cookieKey.Pre, openCookie.Pre, sizeMax] at *
  all_goals try exact True.intro
  all_goals try rfl
  all_goals omega

/-! ## Transport messages -/

-- Open the transport message of `n` bytes in `d` with the counter `c` under `key` into `pkt`.
set_option mp.autoProve false in
mp def openPacket (key : &Arr (Secret UInt8) 32) (c : UInt64) (d : &Arr UInt8 2048) (n : usize)
  (pkt : &mut Arr UInt8 2048) requires n ≤ 2048 ensures result ≤ maxPacket ∨ result = rejectLen :
  usize := do
  return openData (&key) c (&d[0...<n]) (&mut pkt)

mp prove openPacket by
  mp_vcgen
  all_goals
    try simp only [openPacket.Pre, openPacket.Post, openData.Pre, openData.Post, sizeMax] at *
  all_goals try exact True.intro
  all_goals omega

-- Open the transport message of `n` bytes in `d` in the session `s` into `pkt` when its counter
-- is fresh and the session young enough, and record the counter: the packet's length, or
-- `rejectLen` when it is refused.
set_option mp.autoProve false in
mp def receiveOn (now : UInt64) (s : &mut Session) (recvKey : &Arr (Secret UInt8) 32)
  (d : &Arr UInt8 2048) (pkt : &mut Arr UInt8 2048) (n : usize) requires n ≤ 2048 ensures
  SessionFrame s s' ∧
    (result ≤ maxPacket ∨ result = rejectLen) ∧
    (result = rejectLen → s' = s) ∧
    (result ≠ rejectLen →
      ∃ c : Nat,
        ¬s.window.Blocked c ∧
          s'.window.Blocked c ∧ ∀ d', s.window.Blocked d' → s'.window.Blocked d') :
  usize := do
  let c := le64At (&d) 8
  if c ≥ 0xFFFFFFFFFFFFDFFF || now -% s.born ≥ 180000 then
    return rejectLen
  if !fresh (&s.window) c then
    return rejectLen
  let got := openPacket (&recvKey) c (&d) n (&mut pkt)
  if got == rejectLen then
    return rejectLen
  mark (&mut s.window) c
  return got

mp prove receiveOn by
  mp_vcgen
  all_goals
    try
      simp only [receiveOn.Pre, receiveOn.Post, SessionFrame, maxPacket, rejectLen, le64At.Pre,
        fresh.Pre, fresh.Post, openPacket.Pre, openPacket.Post, mark.Pre, mark.Post,
        UInt64.le_iff_toNat_le, UInt64.reduceToNat, decide_eq_true_eq, Bool.not_eq_true'] at *
    try mp_split_hyps
    try simp only [true_and, and_true]
  all_goals try exact True.intro
  all_goals try contradiction
  all_goals try assumption
  all_goals try omega
  all_goals
    try (
        simp_all
        done)
  all_goals try refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  all_goals
    try (
        left
        omega)
  all_goals
    try (
        right
        rfl)
  all_goals
    try (
        intro h
        exact absurd h (by omega))
  all_goals
    try (
        intro h
        exact absurd rfl h)
  all_goals
    try (
        intro _
        exact ⟨_, ‹¬Window.Blocked _ _›, ‹Window.Blocked _ _›, ‹∀ d : Nat, _›⟩)
  all_goals
    try (
        intro _
        cases s
        rfl)
  all_goals grind

-- Make the session in `next`, for which a response was sent, current, after writing
-- `session PP r N`, and keep the current one for receiving.
set_option mp.autoProve false in
mp def confirm (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (pkeys : &mut (Secret PeerKeys))
  (rx : &Rx) requires slot < 16 ∧ rx.datagram[0] = 4 ∧ peer.mon.responded = true ensures
  PeerMonStep iface rx slot peer peer' events ∧
    (∀ e ∈ events, e.call.name = .syscall 1 → startsSession e = true) :
  Unit := do
  peer.timers.sessions := peer.timers.sessions +% 1
  logSession slot 114 peer.timers.sessions
  peer.prev := peer.cur
  peer.cur := peer.next
  pkeys.prevSend := pkeys.curSend
  pkeys.prevRecv := pkeys.curRecv
  pkeys.curSend := pkeys.nextSend
  pkeys.curRecv := pkeys.nextRecv
  peer.next.valid := false
  zeroizeKey (&mut pkeys.nextSend)
  zeroizeKey (&mut pkeys.nextRecv)
  peer.mon.responded := false
  peer.mon.live := true
  peer.mon.next := 0

mp prove confirm by
  intro ctx meets world
  have h_log := fun slot role count w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.logSession" logSession.coreSpec (by simp [confirm.specs]))
      exact_unit (slot, role, count) w
  dsimp only at h_log
  mp_vcgen [h_log]
  all_goals try clear h_log meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, confirm.sig, logSession.sig] at *
    try
      simp only [confirm.Pre, confirm.Post, PeerMonStep, logSession.Pre, logSession.Post,
        SessionLogEvent] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    grind [Mon.phase, Peer.Inv, Session.Covers, ctxOf, startStep, noTunWrite_of_startsSession]

-- Note a packet of `got` bytes received at `now` in the current session, born at `born`: owe a
-- keepalive for a packet that is not one, and ask for a new handshake when the session nears the
-- age at which its keys are used no more.
set_option mp.autoProve false in
mp def noteReceived (now : UInt64) (limits : &Limits) (timers : &mut Timers) (born : UInt64)
  (got : usize) : Unit := do
  if got != 0 && !timers.keepaliveDue then
    timers.keepaliveDue := true
    timers.keepaliveAt := now +% limits.keepaliveTimeout
  if (now -% born) +% limits.keepaliveTimeout +% limits.rekeyTimeout ≥ 180000 then
    timers.wantHandshake := true

mp prove noteReceived by
  mp_vcgen
  all_goals try simp only [noteReceived.Pre, noteReceived.Post] at *
  all_goals try exact True.intro
  all_goals omega

-- Open the transport message of `n` bytes in `d` in the current session `s` into `pkt`, and note
-- a packet received in `timers`: the packet's length, or `rejectLen` when it is refused.
set_option mp.autoProve false in
mp def onCurrent (now : UInt64) (limits : &Limits) (s : &mut Session)
  (recvKey : &Arr (Secret UInt8) 32) (timers : &mut Timers) (d : &Arr UInt8 2048)
  (pkt : &mut Arr UInt8 2048) (n : usize) requires n ≤ 2048 ensures
  CurFrame s s' ∧ (result ≤ maxPacket ∨ result = rejectLen) ∧ (result = rejectLen → s' = s) :
  usize := do
  let got := receiveOn now (&mut s) (&recvKey) (&d) (&mut pkt) n
  if got != rejectLen then
    noteReceived now (&limits) (&mut timers) s.born got
  return got

mp prove onCurrent by
  mp_vcgen
  all_goals
    try
      simp only [onCurrent.Pre, onCurrent.Post, CurFrame, SessionFrame, receiveOn.Pre,
        receiveOn.Post, noteReceived.Pre] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals grind

-- Whether the transport message in `d` is for the session waiting in `next`: its index is that
-- session's and neither that of `cur` nor that of `prev`.
set_option mp.autoProve false in
mp def forNext (cur : &Session) (prev : &Session) (next : &Session) (d : &Arr UInt8 2048) : Bool :=
  do
  let idx := le32At (&d) 4
  return !(cur.valid && idx == cur.index) && !(prev.valid && idx == prev.index) && next.valid &&
      idx == next.index

mp prove forNext by
  mp_vcgen
  all_goals try simp only [forNext.Pre, forNext.Post, le32At.Pre] at *
  all_goals try exact True.intro
  all_goals omega

-- Open the transport message of `n` bytes in `rx` in the session whose index it carries, the
-- current `cur`, the previous `prev` or the waiting `next`: the packet's length, or `rejectLen`
-- when it is refused. It takes the sessions and the timers rather than the peer, whose many `Bool`
-- fields the check of its caller's safety would split on.
set_option mp.autoProve false in
mp def takeTransport (now : UInt64) (limits : &Limits) (cur : &mut Session) (prev : &mut Session)
  (next : &mut Session) (pkeys : &(Secret PeerKeys)) (timers : &mut Timers) (rx : &Rx)
  (pkt : &mut Arr UInt8 2048) (n : usize) requires n ≤ 2048 ensures
  CurFrame cur cur' ∧
    (result ≤ maxPacket ∨ result = rejectLen) ∧
    (result = rejectLen → SessionsUnchanged cur cur' prev prev' next next') ∧
    ((rx.datagram[0] ≠ 4 ∨ n < 32) →
      result = rejectLen ∧ SessionsUnchanged cur cur' prev prev' next next') :
  usize := do
  if n < 32 || rx.datagram[0] != 4 then
    return rejectLen
  let idx := le32At (&rx.datagram) 4
  if cur.valid && idx == cur.index then
    return onCurrent now (&limits) (&mut cur) (&pkeys.curRecv) (&mut timers) (&rx.datagram)
        (&mut pkt) n
  if prev.valid && idx == prev.index then
    return receiveOn now (&mut prev) (&pkeys.prevRecv) (&rx.datagram) (&mut pkt) n
  if next.valid && idx == next.index then
    return receiveOn now (&mut next) (&pkeys.nextRecv) (&rx.datagram) (&mut pkt) n
  return rejectLen

mp prove takeTransport by
  mp_vcgen
  all_goals
    try
      simp only [takeTransport.Pre, takeTransport.Post, CurFrame, SessionFrame, SessionsUnchanged,
        le32At.Pre, onCurrent.Pre, onCurrent.Post, receiveOn.Pre, receiveOn.Post, true_and,
        and_true, or_true, imp_true_iff] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals grind

-- Open the transport message of `n` bytes in `rx` as `takeTransport` does, and make the waiting
-- session current when its first message holds: the packet's length, or `rejectLen` when it is
-- refused.
set_option mp.autoProve false in
mp def receiveTransport (iface : &Iface) (slot : UInt64) (peer : &mut Peer)
  (pkeys : &mut (Secret PeerKeys)) (rx : &Rx) (pkt : &mut Arr UInt8 2048) (n : usize) requires
  n ≤ 2048 ∧ slot < 16 ∧ peer.Inv ensures
  PeerMonStep iface rx slot peer peer' events ∧
    (result ≤ maxPacket ∨ result = rejectLen) ∧
    TransportRejectFrame rx n result peer peer' events ∧
    (∀ e ∈ events, e.call.name = .syscall 1 → startsSession e = true) :
  usize := do
  let waiting := forNext (&peer.cur) (&peer.prev) (&peer.next) (&rx.datagram)
  let got :=
    takeTransport iface.now (&iface.limits) (&mut peer.cur) (&mut peer.prev) (&mut peer.next)
      (&pkeys) (&mut peer.timers) (&rx) (&mut pkt) n
  if rx.datagram[0] != 4 || got == rejectLen || !waiting || !peer.mon.responded then
    return got
  confirm (&iface) slot (&mut peer) (&mut pkeys) (&rx)
  return got

mp prove receiveTransport by
  intro ctx meets world
  have h_confirm := fun iface slot peer pkeys rx w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.confirm"
        confirm.coreSpec (by simp [receiveTransport.specs]))
      (exact_pair exact_1) (iface, slot, peer, pkeys, rx) w
  dsimp only at h_confirm
  mp_vcgen [h_confirm]
  all_goals try clear h_confirm meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, receiveTransport.sig, confirm.sig] at *
    try
      simp only [receiveTransport.Pre, receiveTransport.Post, PeerMonStep, TransportRejectFrame,
        PeerSessionsUnchanged, CurFrame, SessionsUnchanged, forNext.Pre, takeTransport.Pre,
        takeTransport.Post, confirm.Pre, confirm.Post, Peer.Inv, Session.Covers,
        Bool.not_eq_true'] at *
    try mp_split_hyps
    try simp only [true_and, and_true]
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try (
        refine ⟨[], (List.append_nil world).symm, ?_⟩
        simp_all [Peer.Inv, Session.Covers]
        done)
  all_goals
    try (
        refine ⟨_, ‹_ = world ++ _›, ?_⟩
        grind [Peer.Inv, Session.Covers]
        done)
  all_goals grind [Peer.Inv, Session.Covers]

-- The length of the IPv4 or IPv6 packet of at most `got` bytes in `pkt` from its header, or 0 when
-- it is neither or longer than `got`.
set_option mp.autoProve false in
mp def packetLen (pkt : &Arr UInt8 2048) (got : usize) requires got ≤ maxPacket ensures
  result ≤ got : usize := do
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
    try
      simp only [packetLen.Pre, packetLen.Post, Scalar.toNat_usize, Scalar.bound_usize,
        sizeMax] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals grind only [UInt8.toNat_lt]

-- Write the packet of `got` bytes in `pkt` to the device `fd` when it is an IPv4 or IPv6 packet,
-- trimmed to the length its header gives, whose source the routing table `routes` gives to the
-- peer in slot `slot`.
set_option mp.autoProve false in
mp def deliver (fd : UInt64) (routes : &Routes) (slot : UInt64) (pkt : &Arr UInt8 2048)
  (got : usize) requires got ≤ maxPacket ∧ slot < 16 ensures
  Trace.Always Quiet events ∧
    (∀ e ∈ events,
      e.call.name = .syscall 1 ∧
        startsSession e = false ∧
        ∃ k,
          ∃ i : Fin routes.toList.length,
            addrKeySpec 12 8 e.call.bytesIn e.call.bytesIn.length = some k ∧
              Longest routes.toList k i ∧ (routes.toList.get i).peer = slot) :
  Unit := do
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
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.writeDev"
        writeDev.coreSpec (by simp [deliver.specs]))
      exact_unit (fd, pkt, len) w
  dsimp only at h_write
  mp_vcgen [h_write]
  all_goals try clear h_write meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    have := Millipede.Effect.pow_bits_ge ctx.width
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, deliver.sig, writeDev.sig] at *
    try
      simp only [deliver.Pre, deliver.Post, packetLen.Pre, packetLen.Post, srcKey.Pre, srcKey.Post,
        lookup.Pre, lookup.Post, writeDev.Pre, writeDev.Post, UInt8.le_iff_toNat_le,
        UInt8.lt_iff_toNat_lt, beq_iff_eq] at *
    try mp_split_hyps
    try simp only [true_and, and_true]
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try (
        simp_all
        done)
  all_goals
    try (
        refine ⟨[], (List.append_nil world).symm, by simp [Trace.always_nil], fun _ h => nomatch h⟩
        done)
  · refine
      ⟨⟨by omega, by omega, by
          simp only [decide_eq_true_eq] at *
          omega, by omega⟩,
        ?_⟩
    exact decide_eq_true (Nat.lt_of_lt_of_le (by omega) ‹4294967296 ≤ 2 ^ ctx.width.bits›)
  · refine ⟨_, ‹_ = world ++ _›, ‹Trace.Always Quiet _›, fun e he => ?_⟩
    obtain ⟨hname, hss, hbytes⟩ := ‹∀ e ∈ _, _› e he
    refine ⟨hname, hss, ?_⟩
    rw [hbytes, List.length_take, Vector.length_toList, Nat.min_eq_left (by omega),
      addrKeySpec_take (v4off := 12) (v6off := 8) (by decide) (by decide)]
    have hk :=
      ‹_ = true → addrKeySpec 12 8 (Vector.toList pkt) _ = some _› (by simpa using ‹¬(!_) = true›)
    have hr : r = slot := by simpa using ‹¬(r != slot) = true›
    rcases ‹(_ ∧ _) ∨ ∃ i hi, Longest routes.toList _ i ∧ _› with ⟨hnp, _⟩ | ⟨i, hi, hlong, hpeer⟩
    · simp [hr] at hnp
      omega
    · refine ⟨_, ⟨i, hi⟩, hk, by simpa using hlong, ?_⟩
      simp_all

-- The peer roams: a message that holds, from the IPv4 address in `rx`, moves its endpoint there.
set_option mp.autoProve false in
mp def roam (rx : &Rx) (endpoint : &mut Arr UInt8 16) : Unit := do
  if rx.src[0] == 2 then
    endpoint := rx.src

mp prove roam by
  mp_vcgen
  all_goals try simp only [roam.Pre, roam.Post] at *
  all_goals try exact True.intro
  all_goals omega

/-- Combines `receiveTransport` and `deliver` events to advance `PeerMonStep` and `DeliverRouteOk`
in `onTransport`. Proved by `Trace.Monitor.run_append` and `run_quiet`. -/
private theorem onTransport_deliver_step {c : PeerStepCtx} {p0 p1 : Peer} {e1 e2 : List Event}
    (h1 : PeerMonStep c.iface c.rx c.slot p0 p1 e1)
    (h1s : ∀ e ∈ e1, e.call.name = .syscall 1 → startsSession e = true)
    (h2 :
      Trace.Always Quiet e2 ∧
        ∀ e ∈ e2,
          e.call.name = .syscall 1 ∧
            startsSession e = false ∧
            ∃ k,
              ∃ i : Fin c.iface.routes.toList.length,
                addrKeySpec 12 8 e.call.bytesIn e.call.bytesIn.length = some k ∧
                  Longest c.iface.routes.toList k i ∧ (c.iface.routes.toList.get i).peer = c.slot) :
    PeerMonStep c.iface c.rx c.slot p0 p1 (e1 ++ e2) ∧
      ∀ e ∈ e1 ++ e2, DeliverRouteOk c.iface.routes c.slot e := by
  refine ⟨⟨h1.1, ?_, h1.2.2⟩, fun e he ⟨hname, hss⟩ => ?_⟩
  · rw [Trace.Monitor.run_append, h1.2.1, Option.bind_some]
    exact run_quiet h2.1
  · rcases List.mem_append.mp he with he1 | he2
    · exact absurd (h1s e he1 hname) (by simp [hss])
    · exact (h2.2 e he2).2.2

-- Take the datagram of `n` bytes in `rx` as a transport message for the peer in slot `slot`, take
-- the address it came from as the peer's endpoint when it holds, and deliver the packet it
-- carries.
set_option mp.autoProve false in
public mp def onTransport (iface : &Iface) (slot : UInt64) (peer : &mut Peer)
  (pkeys : &mut (Secret PeerKeys)) (rx : &Rx) (bufs : &mut Bufs) (n : usize) requires
  n ≤ 2048 ∧ slot < 16 ∧ peer.Inv ensures
  PeerMonStep iface rx slot peer peer' events ∧
    (∀ e ∈ events, DeliverRouteOk iface.routes slot e) ∧
    ((rx.datagram.toList.headD 0 ≠ 4 ∨ n < 32) → PeerSessionsUnchanged peer' peer ∧ events = []) :
  Unit := do
  let got := receiveTransport (&iface) slot (&mut peer) (&mut pkeys) (&rx) (&mut bufs.pkt) n
  if got == rejectLen then
    return
  roam (&rx) (&mut peer.conf.endpoint)
  if got == 0 then
    return
  deliver iface.dev (&iface.routes) slot (&bufs.pkt) got

mp prove onTransport by
  intro ctx meets world
  have h_recv := fun iface slot peer pkeys rx pkt n w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.receiveTransport"
        receiveTransport.coreSpec (by simp [onTransport.specs]))
      (exact_pair (exact_pair exact_1)) (iface, slot, peer, pkeys, rx, pkt, n) w
  have h_deliv := fun fd routes slot pkt got w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgRecv.0.Millipede.Examples.Wg.deliver"
        deliver.coreSpec (by simp [onTransport.specs]))
      exact_unit (fd, routes, slot, pkt, got) w
  dsimp only at h_recv h_deliv
  mp_vcgen [h_recv, h_deliv]
  all_goals try clear h_recv h_deliv meets
  all_goals
    mp_admitted_args
    try mp_split_hyps
    have := Millipede.Effect.pow_bits_ge ctx.width
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, onTransport.sig, receiveTransport.sig, deliver.sig] at *
    try
      simp only [onTransport.Pre, onTransport.Post, DeliverRouteOk, TransportRejectFrame,
        PeerSessionsUnchanged, maxPacket, rejectLen, receiveTransport.Pre, receiveTransport.Post,
        roam.Pre, deliver.Pre, deliver.Post, Peer.Inv, beq_iff_eq, vec_headD_zero] at *
    try mp_split_hyps
    try simp only [true_and, and_true]
  all_goals try exact True.intro
  all_goals try rfl
  all_goals try omega
  all_goals
    try (
        simp_all
        done)
  all_goals
    try
      exact
        ⟨⟨by omega, ⟨by omega, by omega⟩⟩,
          decide_eq_true (Nat.lt_of_lt_of_le (by omega) ‹4294967296 ≤ 2 ^ ctx.width.bits›)⟩
  all_goals
    try (
        refine ⟨_, ‹_ = world ++ _›, by assumption, fun _ he ⟨h1, h2⟩ => ?_, fun _ => ?_⟩
        · exfalso
          simp_all
        · simp_all
        done)
  all_goals
    obtain ⟨hmon, hdel⟩ :=
      onTransport_deliver_step (c := ⟨iface, rx, slot.toNat⟩) (by assumption) (by assumption)
        ⟨by assumption, by assumption⟩
    refine ⟨_, eq_append_trans ‹_ = _ ++ _› ‹_ = world ++ _›, hmon, hdel, fun _ => ?_⟩
    simp_all

end Millipede.Examples.Wg

mp unit
