module

public import Millipede.Examples.Wg.WgTable
public import Millipede.Examples.Wg.WgSetup
public import Millipede.Link.Traces

/-!
# A WireGuard endpoint over UDP

`wg IFNAME CONFIG` is a WireGuard endpoint for up to 16 peers, a tunnel endpoint that runs until
it is killed or its device is closed. `CONFIG` is a configuration in the format of `wg setconf`,
which `Examples/Wg/WgConfig.lean` describes, and the device is the TUN interface `IFNAME`, or the
inherited descriptor that the configuration names for tests. `wg` sends its first initiation to
each peer with an endpoint as it starts, and answers the initiation of any peer of the
configuration, taking the address it came from as that peer's endpoint. Each IPv4 or IPv6 packet
read from the device is sealed in a transport message of the current session of the peer whose
`AllowedIPs` hold its destination with the longest prefix, and sent to that peer's endpoint; each
transport message received whose counter is fresh and whose tag holds has its packet written to
the device, when the routing table gives its source to the peer that sent it; an empty one is a
keepalive. The datagrams themselves travel over IPv4 only.

The sessions follow the limits of the WireGuard paper. A session that has sent
`rekeyAfterMessages` messages or is `rekeyAfterTime` old starts a new handshake, and its keys
are used no more once it has sent `rejectAfterMessages` messages or is 180 seconds old. An
initiation is sent again, with new keys, after `rekeyTimeout` and a random delay of up to 255
milliseconds, until `rekeyAttemptTime` has passed, and a packet that no session can carry starts
a new attempt and is kept, the latest one only, until a session can carry it. An empty message
answers a received one after `keepaliveTimeout` with nothing sent, and `PersistentKeepalive`
sends one at its interval. The previous session's messages are still
received after a new session starts. A session that `wg` answered an initiation for becomes
current only when its first transport message arrives, so `wg` sends nothing in it before. When
the two peers' initiations cross, `wg` answers the peer's and still takes the response to its own,
but does not send its own again, as boringtun does. `wg` writes `session PP i N` or
`session PP r N` to standard output as the `N`th session of the peer in slot `PP` starts, as its
initiator or its responder, and exits with 2 when the configuration cannot be read, with 1 when a
system call fails, and with 0 when the device is closed.

`wgInit` sets the peers up with `Examples/Wg/WgSetup.lean` and sends the first initiations. Each
`wgStep` waits with `poll` until the socket or the device is readable or the next timer of a peer
is due, reads the clock, takes up to 32 datagrams from the socket and 32 packets from the device,
each with one system call on a non-blocking descriptor, and runs every peer's timers, with the
functions of `Examples/Wg/WgTable.lean` on the table of peers. A cookie reply to an initiation is
taken, and gives the next initiations their second MAC, but `wg` sends none itself.

The contracts of `wgInit` and `wgStep` say that the monitor `protocol` of `Examples/Wg/WgProto.lean`
runs over the events of each call from the state that `phaseOf` reads from the root before it to
the state it reads after it, whatever the network sends, and `wg_conforms` carries this to every
prefix of the compiled program's trace: a session as initiator starts only after an initiation
and a datagram of a response's type after it, and one as responder only after a response sent and
a datagram of a transport message's type after it, each at most once for each handshake message
sent, and the counters of the transport messages of one session strictly increase from 0 and stay
below `rejectAfterMessages`, so no nonce repeats under a session's keys. The program runs on
x86-64 only, because the primitives it calls are compiled for no other target.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Proof Millipede.Lib.Sys Millipede.Lib.Args

/-- The state of the monitor, which the root holds. -/
@[expose]
public def phaseOf (r : WgRoot) : Phase :=
  view r.iface r.rx r.peers

/-- The state with nothing received, no datagram and peers that have done nothing is the
monitor's start. -/
theorem view_start {iface : Iface} {rx : Rx} {peers : Vector Peer 16} (count : iface.recvs = 0)
    (first : rx.datagram[0] = 0) (idle : ∀ j (h : j < 16), peers[j].mon.phase = .idle) :
    view iface rx peers = protocol.start := by
  simp only [view, viewCtx, ctxOf, count, first, start_eq, Phase.mk.injEq]
  refine ⟨?_, rfl⟩
  funext j
  split
  · exact idle j ‹_›
  · rfl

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

-- Receive a datagram on `fd` into `d` and its sender's address into `src`: its length, or a
-- negated error number, such as when none is waiting. The first byte of `d` is the
-- datagram's, or 0 when it is empty.
set_option mp.autoProve false in
mp def receive (fd : UInt64) (d : &mut Arr UInt8 2048) (src : &mut Arr UInt8 16) ensures
  ∃ e, events = [e] ∧ e.call.name = recvName ∧ d'[0] = e.answer.bytesOut.headD 0 : Int64 := do
  d[0] := 0
  return socketRecvFrom fd (&mut d[0...<2048]) (&mut src[0...<16])

mp prove receive by
  intro ctx meets world
  have h_recv := socketRecvFrom.triple ctx
  mp_vcgen [h_recv]
  all_goals try clear h_recv meets
  all_goals
    try simp only [receive.Post, sizeMax] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals grind [getElem_zero_eq_2048, headD_layBytes]

/-- The protocol counts a datagram received and keeps its first byte. -/
theorem protocol_run_recv {g : Phase} {e : Event} (name : e.call.name = recvName) :
    protocol.run g [e] = some { g with ctx := ⟨g.ctx.recvs + 1, lastOf e⟩ } := by
  simp [protocol, name, sendName, recvName]

/-- The count of datagrams received, below its largest value, counts one more. -/
theorem toNat_succ {x : UInt64} (h : ¬x = 0xFFFFFFFFFFFFFFFF) : (x + 1).toNat = x.toNat + 1 := by
  have : x.toNat ≠ 0xFFFFFFFFFFFFFFFF := fun e => h (UInt64.toNat_inj.mp (by simp [e]))
  have := x.toNat_lt
  simp [UInt64.toNat_add]
  omega

/-- Waiting with `poll` is quiet. -/
theorem quiet_poll {e : Event} (h : e.call.name = .cfn "mp_poll") : Quiet e :=
  quiet_of_name (by simp [h]) (by simp [h]) (by simp [h])

-- Wait until the socket or the device is readable, or `wait` milliseconds pass, with the records
-- of `poll` in `fds`.
set_option mp.autoProve false in
mp def pollBoth (iface : &Iface) (fds : &mut Arr UInt8 16) (wait : UInt64) ensures
  QuietStep events : Unit := do
  fds :=
    #v[lowByte iface.udp, lowByte (iface.udp >>> 8), lowByte (iface.udp >>> 16),
      lowByte (iface.udp >>> 24), 1, 0, 0, 0, lowByte iface.dev, lowByte (iface.dev >>> 8),
      lowByte (iface.dev >>> 16), lowByte (iface.dev >>> 24), 1, 0, 0, 0]
  let _ := fdPoll (&mut fds[0...<16]) wait

mp prove pollBoth by
  intro ctx meets world
  have h_poll := fdPoll.triple ctx
  mp_vcgen [h_poll]
  all_goals try clear h_poll meets
  all_goals
    try simp only [pollBoth.Pre, pollBoth.Post, QuietStep, sizeMax] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals grind [NoTunWrite, noTunWrite_of_ne, Trace.always_cons, Trace.always_nil, quiet_poll]

-- Receive the next datagram into `rx` and count it: its length, or a negative number when none
-- was waiting or every count is used.
set_option mp.autoProve false in
mp def receiveNext (iface : &mut Iface) (rx : &mut Rx) ensures
  iface'.routes = iface.routes ∧
    (∀ e ∈ events, NoTunWrite e) ∧
    ∀ peers, protocol.run (view iface rx peers) events = some (view iface' rx' peers) :
  Int64 := do
  if iface.recvs == 0xFFFFFFFFFFFFFFFF then
    return -1
  let n := receive iface.udp (&mut rx.datagram) (&mut rx.src)
  iface.recvs := iface.recvs + 1
  return n

mp prove receiveNext by
  intro ctx meets world
  have h_recv := fun fd d src w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.receive" receive.coreSpec
        (by simp [receiveNext.specs]))
      (exact_pair exact_1) (fd, d, src) w
  dsimp only at h_recv
  mp_vcgen [h_recv]
  all_goals try clear h_recv meets
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try
      exact
        ⟨[], (List.append_nil world).symm, rfl, fun _ h => absurd h List.not_mem_nil, fun _ => rfl⟩
  all_goals
    mp_admitted_args
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, receiveNext.sig, receive.sig] at *
    try simp only [receiveNext.Pre, receiveNext.Post, receive.Pre, receive.Post] at *
    try mp_split_hyps
    try simp only [and_true, true_and]
  all_goals try exact True.intro
  all_goals try exact PUnit.unit
  all_goals try omega
  all_goals
    try (
        refine ⟨_, ‹_ = world ++ _›, ?_, ?_⟩
        · intro _ h
          simp only [‹_ = [_]›, List.mem_singleton] at h
          subst h
          exact noTunWrite_of_ne (by simp_all)
        · intro peers
          grind [protocol_run_recv, toNat_succ, view, viewCtx, ctxOf, lastOf]
        done)
  all_goals
    exfalso
    grind

/-- Lifts `receiveNext.Post` into a `TableStep` with unchanged peers. Proved by
`tunEvent_of_noTunWrite` and `allStampMono_refl`. -/
private theorem tableStep_of_recv {iface iface' : Iface} {rx rx' : Rx} {peers : Vector Peer 16}
    {e : List Event} (hinv : AllInv peers)
    (hpost :
      iface'.routes = iface.routes ∧
        (∀ ev ∈ e, NoTunWrite ev) ∧
        ∀ p, protocol.run (view iface rx p) e = some (view iface' rx' p)) :
    TableStep iface iface' rx rx' peers peers e :=
  ⟨hpost.1, hinv, hpost.2.2 peers, fun ev hev => tunEvent_of_noTunWrite (hpost.2.1 ev hev),
    allStampMono_refl _⟩

-- Receive one datagram and take it: false when none was waiting.
set_option mp.autoProve false in
mp def netOnce (iface : &mut Iface) (rx : &mut Rx) (peers : &mut Arr Peer 16)
  (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs) requires AllInv peers ensures
  TableStep iface iface' rx rx' peers peers' events : Bool := do
  let n := receiveNext (&mut iface) (&mut rx)
  if n < 0 || n > 2048 then
    return false
  takeDatagram (&mut iface) (&rx) (&mut peers) (&mut peerKeys) (&mut bufs) n.toUsize
  return true

mp prove netOnce by
  intro ctx meets world
  have h_rn := fun iface rx w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.receiveNext"
        receiveNext.coreSpec (by simp [netOnce.specs]))
      (exact_pair exact_1) (iface, rx) w
  have h_td := fun iface rx peers peerKeys bufs n w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.takeDatagram" takeDatagram.coreSpec (by simp [netOnce.specs]))
      (exact_pair (exact_pair (exact_pair exact_1))) (iface, rx, peers, peerKeys, bufs, n) w
  dsimp only at h_rn h_td
  mp_vcgen [h_rn, h_td]
  all_goals try clear h_rn h_td meets
  all_goals
    try mp_split_hyps
    try
      simp only [netOnce.Pre, netOnce.Post, receiveNext.Pre, receiveNext.Post, takeDatagram.Pre,
        takeDatagram.Post, sizeMax] at *
    try mp_split_hyps
    mp_admitted_args
    have := Millipede.Effect.pow_bits_ge ctx.width
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, netOnce.sig, receiveNext.sig, takeDatagram.sig] at *
    try simp only [and_true, true_and]
    try repeat' apply And.intro
  all_goals try exact True.intro
  all_goals try exact PUnit.unit
  all_goals try omega
  all_goals try rfl
  all_goals try assumption
  all_goals
    try (
        have hlt : _ < 2 ^ ctx.width.bits :=
          Nat.lt_of_lt_of_le (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›
        simp [hlt]
        done)
  all_goals
    try
      exact
        ⟨_, ‹_ = world ++ _›,
          tableStep_of_recv (by assumption) ⟨by assumption, by assumption, by assumption⟩⟩
  all_goals
    try
      exact
        ⟨_, eq_append_trans ‹_ = _ ++ _› ‹_ = world ++ _›,
          (tableStep_of_recv (by assumption) ⟨by assumption, by assumption, by assumption⟩).trans
            (by assumption)⟩
  all_goals grind

-- Read one packet from the device and send it to the peer the routing table gives its destination
-- to, or ask that peer for a handshake when no session can carry it: false when none was waiting.
set_option mp.autoProve false in
mp def devOnce (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16) (peerKeys : &Arr PeerKeys 16)
  (bufs : &mut Bufs) requires AllInv peers ensures TableNoTunStep iface rx peers peers' events :
  Bool := do
  let r := readDev iface.dev (&mut bufs.pkt)
  if r < 0 || r > 2048 then
    return false
  let n := r.toUsize
  if n == 0 || n > 2000 then
    return true
  let mut k : Key := ⟨false, 0, 0⟩
  if !dstKey (&bufs.pkt) n (&mut k) then
    return true
  let slot := lookup (&iface.routes) (&k)
  if slot ≥ 16 then
    return true
  sendFor (&iface) (&rx) (&mut peers) (&peerKeys) slot.toUsize (&mut bufs) n
  return true

mp prove devOnce by
  intro ctx meets world
  have h_rd := fun fd pkt w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.readDev" readDev.coreSpec (by simp [devOnce.specs])) exact_1
      (fd, pkt) w
  have h_sf := fun iface rx peers peerKeys k bufs len w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.sendFor" sendFor.coreSpec (by simp [devOnce.specs]))
      (exact_pair exact_1) (iface, rx, peers, peerKeys, k, bufs, len) w
  dsimp only at h_rd h_sf
  mp_vcgen [h_rd, h_sf]
  all_goals try clear h_rd h_sf meets
  all_goals
    try mp_split_hyps
    try
      simp only [devOnce.Pre, devOnce.Post, readDev.Pre, readDev.Post, dstKey.Pre, sendFor.Pre,
        sendFor.Post, sizeMax] at *
    try mp_split_hyps
    mp_admitted_args
    have := Millipede.Effect.pow_bits_ge ctx.width
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, devOnce.sig, readDev.sig, sendFor.sig] at *
    try simp only [and_true, true_and]
    try repeat' apply And.intro
  all_goals try exact True.intro
  all_goals try exact PUnit.unit
  all_goals try omega
  all_goals try rfl
  all_goals try assumption
  all_goals try exact Nat.succ_le_of_lt (by omega)
  all_goals
    try (
        have hlt : _ < 2 ^ ctx.width.bits :=
          Nat.lt_of_lt_of_le (by omega) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›
        simp [hlt]
        done)
  all_goals try exact ⟨_, ‹_ = world ++ _›, TableNoTunStep.ofQuiet (by assumption) (by assumption)⟩
  all_goals
    try
      exact
        ⟨_, eq_append_trans ‹_ = _ ++ _› ‹_ = world ++ _›,
          (TableNoTunStep.ofQuiet (by assumption) (by assumption)).trans (by assumption)⟩
  all_goals grind

-- Take up to 32 datagrams from the socket when `poll` found it readable.
set_option mp.autoProve false in
mp def drainNet (iface : &mut Iface) (rx : &mut Rx) (peers : &mut Arr Peer 16)
  (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs) requires AllInv peers ensures
  TableStep iface iface' rx rx' peers peers' events : Unit := do
  let mut more := bufs.fds[6] != 0 || bufs.fds[7] != 0
  for _ in 0...<32
      invariant _ _ => TableStep iface iface' rx rx' peers peers' events do
    if more then
      more := netOnce (&mut iface) (&mut rx) (&mut peers) (&mut peerKeys) (&mut bufs)

mp prove drainNet by
  intro ctx meets world
  have h_net := fun iface rx peers peerKeys bufs w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.netOnce" netOnce.coreSpec
        (by simp [drainNet.specs]))
      (exact_pair (exact_pair (exact_pair (exact_pair exact_1)))) (iface, rx, peers, peerKeys, bufs)
      w
  dsimp only at h_net
  mp_vcgen [h_net]
  all_goals try clear h_net meets
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try mp_split_hyps
    try simp only [drainNet.Pre, drainNet.Post, netOnce.Pre, netOnce.Post, true_and] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact ⟨[], (List.append_nil world).symm, TableStep.refl (by assumption)⟩
  all_goals try exact ⟨_, ‹_ = world ++ _›, by assumption⟩
  all_goals
    mp_admitted_args
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, drainNet.sig, netOnce.sig] at *
    try simp only [and_true]
    try repeat' apply And.intro
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact TableStep.inv (by assumption)
  all_goals
    try (
        exfalso
        simp only [sizeMax_eq] at *
        omega)
  all_goals
    exact
      ⟨_, eq_append_trans ‹_ = _ ++ _› ‹_ = world ++ _›,
        TableStep.trans (by assumption) (by assumption)⟩

-- Take up to 32 packets from the device when `poll` found it readable.
set_option mp.autoProve false in
mp def drainDev (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16) (peerKeys : &Arr PeerKeys 16)
  (bufs : &mut Bufs) requires AllInv peers ensures TableNoTunStep iface rx peers peers' events :
  Unit := do
  let mut more := bufs.fds[14] != 0 || bufs.fds[15] != 0
  for _ in 0...<32
      invariant _ _ => TableNoTunStep iface rx peers peers' events do
    if more then
      more := devOnce (&iface) (&rx) (&mut peers) (&peerKeys) (&mut bufs)

mp prove drainDev by
  intro ctx meets world
  have h_dev := fun iface rx peers peerKeys bufs w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.devOnce" devOnce.coreSpec
        (by simp [drainDev.specs]))
      (exact_pair exact_1) (iface, rx, peers, peerKeys, bufs) w
  dsimp only at h_dev
  mp_vcgen [h_dev]
  all_goals try clear h_dev meets
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try mp_split_hyps
    try simp only [drainDev.Pre, drainDev.Post, devOnce.Pre, devOnce.Post] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact ⟨[], (List.append_nil world).symm, TableNoTunStep.refl (by assumption)⟩
  all_goals try exact ⟨_, ‹_ = world ++ _›, by assumption⟩
  all_goals
    mp_admitted_args
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, drainDev.sig, devOnce.sig] at *
    try repeat' apply And.intro
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact TableNoTunStep.inv (by assumption)
  all_goals
    try (
        exfalso
        simp only [sizeMax_eq] at *
        omega)
  all_goals
    exact
      ⟨_, eq_append_trans ‹_ = _ ++ _› ‹_ = world ++ _›,
        TableNoTunStep.trans (by assumption) (by assumption)⟩

-- Run the timers of the peers of the configuration.
set_option mp.autoProve false in
mp def runTimers (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
  (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs) requires AllInv peers ensures
  TableNoTunStep iface rx peers peers' events : Unit := do
  for k in 0...<16
      invariant _ _ => TableNoTunStep iface rx peers peers' events do
    if k.toUInt64 < iface.peers then
      timersFor (&iface) (&rx) (&mut peers) (&mut peerKeys) k (&mut bufs)

mp prove runTimers by
  intro ctx meets world
  have h_tf := fun iface rx peers peerKeys k bufs w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.timersFor" timersFor.coreSpec (by simp [runTimers.specs]))
      (exact_pair (exact_pair exact_1)) (iface, rx, peers, peerKeys, k, bufs) w
  dsimp only at h_tf
  mp_vcgen [h_tf]
  all_goals try clear h_tf meets
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
    try mp_split_hyps
    try
      simp only [runTimers.Pre, runTimers.Post, timersFor.Pre, timersFor.Post,
        Scalar.toNat_usize] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact ⟨[], (List.append_nil world).symm, TableNoTunStep.refl (by assumption)⟩
  all_goals try exact ⟨_, ‹_ = world ++ _›, by assumption⟩
  all_goals
    mp_admitted_args
    have := Millipede.Effect.pow_bits_ge ctx.width
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, runTimers.sig, timersFor.sig] at *
    try repeat' apply And.intro
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact TableNoTunStep.inv (by assumption)
  all_goals
    try (
        exfalso
        simp only [sizeMax_eq] at *
        omega)
  all_goals
    try (
        change _ = _
        grind)
  all_goals
    exact
      ⟨_, eq_append_trans ‹_ = _ ++ _› ‹_ = world ++ _›,
        TableNoTunStep.trans (by assumption) (by assumption)⟩

-- Exit with 0 when `poll` reports in its record of the device that the device is closed.
set_option mp.autoProve false in
mp def exitIfClosed (fds : &Arr UInt8 16) ensures QuietStep events : Unit := do
  if (fds[14] &&& 0x38) != 0 then
    let what : Arr UInt8 15 := "device closed  "
    fail (&what[0...<13]) 0

mp prove exitIfClosed by
  intro ctx meets world
  have h_fail := fun what status w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.fail" fail.coreSpec (by simp [exitIfClosed.specs])) exact_unit
      (what, status) w
  dsimp only at h_fail
  mp_vcgen [h_fail]
  all_goals try clear h_fail meets
  all_goals
    try
      simp only [exitIfClosed.Pre, exitIfClosed.Post, QuietStep, fail.Pre, fail.Post, Slice.len,
        sizeMax] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact ⟨[], (List.append_nil world).symm, by simp [Trace.always_nil]⟩
  all_goals
    mp_admitted_args
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        ↓Millipede.Effect.admitsPassed_slice, Millipede.Core.Sig.admitsArgs,
        Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed, Bool.and_eq_true,
        fail.sig] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals grind [Trace.always_append, Trace.always_nil]

-- Wait for the socket, the device or the next timer of a peer of the configuration, at most 10
-- seconds, exit when the device is closed, and read the clock. The timers are read here, not by a
-- function given the table, for the reason `takeDatagram` gives.
set_option mp.autoProve false in
mp def wake (iface : &mut Iface) (peers : &Arr Peer 16) (fds : &mut Arr UInt8 16) ensures
  iface'.recvs = iface.recvs ∧ iface'.routes = iface.routes ∧ QuietStep events : Unit := do
  let mut wait : UInt64 := 10000
  for k in 0...<16 do
    if k.toUInt64 < iface.peers then
      let hs := peers[k].hs
      let timers := peers[k].timers
      let conf := peers[k].conf
      let current := isValid (&peers[k].cur)
      wait := wakeIn iface.now iface.limits.rekeyTimeout (&hs) (&timers) conf.keepalive current wait
  pollBoth (&iface) (&mut fds) wait
  exitIfClosed (&fds)
  let _ := readClock (&mut iface.now)

mp prove wake by
  intro ctx meets world
  have h_poll := fun iface fds wait w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.pollBoth" pollBoth.coreSpec
        (by simp [wake.specs]))
      exact_1 (iface, fds, wait) w
  have h_exit := fun fds w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.exitIfClosed"
        exitIfClosed.coreSpec (by simp [wake.specs]))
      exact_unit fds w
  have h_clk := fun now w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.readClock" readClock.coreSpec (by simp [wake.specs])) exact_1
      now w
  dsimp only at h_poll h_clk
  mp_vcgen [h_poll, h_exit, h_clk]
  all_goals try clear h_poll h_exit h_clk meets
  all_goals try exact fun _ _ _ => True
  all_goals
    mp_admitted_args
    try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
    try mp_split_hyps
    try
      simp only [wake.Pre, wake.Post, QuietStep, pollBoth.Pre, pollBoth.Post, exitIfClosed.Pre,
        exitIfClosed.Post, readClock.Pre, readClock.Post, Scalar.toNat_usize] at *
    try mp_split_hyps
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, wake.sig, pollBoth.sig, exitIfClosed.sig, readClock.sig] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals grind [NoTunWrite, noTunWrite_of_ne, Trace.always_append, List.append_assoc]

-- Take what is waiting and run the timers.
set_option mp.autoProve false in
mp def serve (iface : &mut Iface) (rx : &mut Rx) (peers : &mut Arr Peer 16)
  (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs) requires AllInv peers ensures
  TableStep iface iface' rx rx' peers peers' events : Unit := do
  drainNet (&mut iface) (&mut rx) (&mut peers) (&mut peerKeys) (&mut bufs)
  drainDev (&iface) (&rx) (&mut peers) (&peerKeys) (&mut bufs)
  runTimers (&iface) (&rx) (&mut peers) (&mut peerKeys) (&mut bufs)

mp prove serve by
  intro ctx meets world
  have h_dn := fun iface rx peers peerKeys bufs w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.drainNet" drainNet.coreSpec
        (by simp [serve.specs]))
      (exact_pair (exact_pair (exact_pair (exact_pair exact_1)))) (iface, rx, peers, peerKeys, bufs)
      w
  have h_dd := fun iface rx peers peerKeys bufs w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.drainDev" drainDev.coreSpec
        (by simp [serve.specs]))
      (exact_pair exact_1) (iface, rx, peers, peerKeys, bufs) w
  have h_rt := fun iface rx peers peerKeys bufs w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.runTimers"
        runTimers.coreSpec (by simp [serve.specs]))
      (exact_pair (exact_pair exact_1)) (iface, rx, peers, peerKeys, bufs) w
  dsimp only at h_dn h_dd h_rt
  mp_vcgen [h_dn, h_dd, h_rt]
  all_goals try clear h_dn h_dd h_rt meets
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try mp_split_hyps
    try
      simp only [serve.Pre, serve.Post, drainNet.Pre, drainNet.Post, drainDev.Pre, drainDev.Post,
        runTimers.Pre, runTimers.Post] at *
    try mp_split_hyps
    mp_admitted_args
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, serve.sig, drainNet.sig, drainDev.sig, runTimers.sig] at *
    try simp only [and_true]
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact TableStep.inv (by assumption)
  all_goals try exact TableNoTunStep.inv (by assumption)
  all_goals
    exact
      ⟨_, eq_append_trans ‹_ = _ ++ _› (eq_append_trans ‹_ = _ ++ _› ‹_ = world ++ _›),
        (TableStep.trans (by assumption) (TableStep.ofNoTun (by assumption))).trans
          (TableStep.ofNoTun (by assumption))⟩

-- Wait for the socket, the device or the next timer, read the clock, take what is waiting and run
-- the timers.
set_option mp.autoProve false in
public mp def wgStep (r : &mut WgRoot) requires AllInv r.peers ensures
  TableStep r.iface r'.iface r.rx r'.rx r.peers r'.peers events : Unit := do
  wake (&mut r.iface) (&r.peers) (&mut r.bufs.fds)
  serve (&mut r.iface) (&mut r.rx) (&mut r.peers) (&mut r.peerKeys) (&mut r.bufs)

mp prove wgStep by
  intro ctx meets world
  have h_wake := fun iface peers fds w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.wake" wake.coreSpec
        (by simp [wgStep.specs]))
      (exact_pair exact_1) (iface, peers, fds) w
  have h_serve := fun iface rx peers peerKeys bufs w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.serve" serve.coreSpec
        (by simp [wgStep.specs]))
      (exact_pair (exact_pair (exact_pair (exact_pair exact_1)))) (iface, rx, peers, peerKeys, bufs)
      w
  dsimp only at h_wake h_serve
  mp_vcgen [h_wake, h_serve]
  all_goals try clear h_wake h_serve meets
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try mp_split_hyps
    try simp only [wgStep.Pre, wgStep.Post, wake.Pre, wake.Post, serve.Pre, serve.Post] at *
    try mp_split_hyps
    mp_admitted_args
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, wgStep.sig, wake.sig, serve.sig] at *
    try simp only [and_true]
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    exact
      ⟨_, eq_append_trans ‹_ = _ ++ _› ‹_ = world ++ _›,
        (TableStep.ofQuiet ⟨by assumption, by assumption, by assumption, by assumption⟩).trans
          (by assumption)⟩

-- Send the first initiation to every peer of the configuration with an endpoint.
set_option mp.autoProve false in
mp def initiateAll (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
  (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs) requires AllInv peers ensures
  TableNoTunStep iface rx peers peers' events : Unit := do
  for k in 0...<16
      invariant _ _ => TableNoTunStep iface rx peers peers' events do
    if k.toUInt64 < iface.peers then
      initiateFor (&iface) (&rx) (&mut peers) (&mut peerKeys) k (&mut bufs)

mp prove initiateAll by
  intro ctx meets world
  have h_if := fun iface rx peers peerKeys k bufs w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.initiateFor" initiateFor.coreSpec (by simp [initiateAll.specs]))
      (exact_pair (exact_pair exact_1)) (iface, rx, peers, peerKeys, k, bufs) w
  dsimp only at h_if
  mp_vcgen [h_if]
  all_goals try clear h_if meets
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
    try mp_split_hyps
    try
      simp only [initiateAll.Pre, initiateAll.Post, initiateFor.Pre, initiateFor.Post,
        Scalar.toNat_usize] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact ⟨[], (List.append_nil world).symm, TableNoTunStep.refl (by assumption)⟩
  all_goals try exact ⟨_, ‹_ = world ++ _›, by assumption⟩
  all_goals
    mp_admitted_args
    have := Millipede.Effect.pow_bits_ge ctx.width
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
        Millipede.Data.toVal_usize, initiateAll.sig, initiateFor.sig] at *
    try repeat' apply And.intro
  all_goals try exact True.intro
  all_goals try omega
  all_goals try exact TableNoTunStep.inv (by assumption)
  all_goals
    try
      exact
        decide_eq_true
          (Nat.lt_of_lt_of_le (Nat.lt_trans ‹_ < 16› (by decide : 16 < 2 ^ 32))
            ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›)
  all_goals
    try (
        exfalso
        simp only [sizeMax_eq] at *
        omega)
  all_goals
    try (
        change _ = _
        grind)
  all_goals
    exact
      ⟨_, eq_append_trans ‹_ = _ ++ _› ‹_ = world ++ _›,
        TableNoTunStep.trans (by assumption) (by assumption)⟩

/-- Initialized interface and datagram buffer passed to `start` postcondition helpers. This is
data. -/
private structure StartTarget where
  /-- initialized interface state -/
  iface : Iface
  /-- cleared datagram buffer -/
  rx : Rx

/-- Evidence that `start` reset `iface.recvs`, `rx.datagram[0]`, and every peer to idle. This is
proof-only evidence. -/
private structure StartIdle (t : StartTarget) (peers : Vector Peer 16) : Prop where
  /-- received-datagram counter is zero -/
  recvsZero : t.iface.recvs = 0
  /-- first datagram byte is zero -/
  firstZero : t.rx.datagram[0] = 0
  /-- every peer satisfies `Peer.Inv` and starts in `.idle` -/
  idle : ∀ j (hj : j < 16), peers[j].Inv ∧ peers[j].mon.phase = .idle

/-- Postcondition bundle for `start` after `setup` and optional `initiateAll`. This is proof-only
evidence. -/
private structure StartPost (iface : Iface) (rx : Rx) (peers : Vector Peer 16)
    (events : List Event) : Prop where
  /-- every peer in the table satisfies `Peer.Inv` -/
  inv : AllInv peers
  /-- `protocol` advances from `protocol.start` to `view iface rx peers` -/
  run : protocol.run protocol.start events = some (view iface rx peers)
  /-- no TUN write event was emitted -/
  noTun : ∀ e ∈ events, NoTunWrite e

/-- Closes the success branch of `start` after `setup` and `initiateAll`. Proved by rewriting
`view_start` and composing with `protocol_run_append`. -/
private theorem start_ok_post {t : StartTarget} {peers0 peers1 : Vector Peer 16}
    {e1 e2 : List Event} (hidle : StartIdle t peers0) (hq : QuietStep e1)
    (hinit : TableNoTunStep t.iface t.rx peers0 peers1 e2) :
    StartPost t.iface t.rx peers1 (e1 ++ e2) := by
  refine ⟨hinit.inv, ?_, fun e he => ?_⟩
  · have hqrun : protocol.run protocol.start e1 = some (view t.iface t.rx peers0) := by
      rw [← view_start hidle.recvsZero hidle.firstZero (fun j hj => (hidle.idle j hj).2)]
      exact protocol_run_quiet hq.1
    exact protocol_run_append hqrun hinit.run
  · rcases List.mem_append.mp he with he1 | he2
    · exact hq.2 e he1
    · exact hinit.noTun e he2

/-- Closes the early-return branch of `start` when `setup` fails. Proved by `view_start` and
`protocol_run_quiet`. -/
private theorem start_fail_post {t : StartTarget} {peers : Vector Peer 16} {e : List Event}
    (hidle : StartIdle t peers) (hq : QuietStep e) : StartPost t.iface t.rx peers e := by
  refine ⟨fun j hj => (hidle.idle j hj).1, ?_, hq.2⟩
  rw [← view_start hidle.recvsZero hidle.firstZero (fun j hj => (hidle.idle j hj).2)]
  exact protocol_run_quiet hq.1

-- Set the interface and the peers up, with nothing received, and send the first initiation to
-- each peer with an endpoint. Each peer is set up here, not by a function given the table, for the
-- reason `takeDatagram` gives.
set_option mp.autoProve false in
mp def start (iface : &mut Iface) (rx : &mut Rx) (peers : &mut Arr Peer 16)
  (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs) (input : &mut Input) ensures
  StartPost iface' rx' peers' events :
  Unit := do
  let ok := setup (&mut iface) (&mut input)
  for k in 0...<16
      invariant pref _ =>
      ∀ j (h : j < 16), j < pref.length → peers'[j].Inv ∧ peers'[j].mon.phase = .idle do
    let mut p := peers[k]
    let mut pk := peerKeys[k]
    zeroizePeerKeys (&mut pk)
    pk.psk := input.conf.psks[k]
    p.conf := input.conf.peers[k]
    p.conf.statics.pub := iface.pub
    p.hs.active := false
    p.hs.retry := false
    p.cur.valid := false
    p.prev.valid := false
    p.next.valid := false
    p.timers := ⟨false, false, 0, 0, 0, 0⟩
    p.mon := ⟨false, 0, false, false, 0⟩
    p.marks.stamp := .replicate 12 0
    p.marks.cookieAt := 0
    peers[k] := p
    peerKeys[k] := pk
  iface.recvs := 0
  rx.datagram[0] := 0
  if !ok then
    return
  initiateAll (&iface) (&rx) (&mut peers) (&mut peerKeys) (&mut bufs)

mp prove start by
  intro ctx meets world
  have h_setup := fun iface input w =>
    Effect.call_triple (meets "Millipede.Examples.Wg.setup" setup.coreSpec (by simp [start.specs]))
      (exact_pair exact_1) (iface, input) w
  have h_ia := fun iface rx peers peerKeys bufs w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.initiateAll"
        initiateAll.coreSpec (by simp [start.specs]))
      (exact_pair (exact_pair exact_1)) (iface, rx, peers, peerKeys, bufs) w
  dsimp only at h_setup h_ia
  mp_vcgen [h_setup, h_ia]
  all_goals try clear h_setup h_ia meets
  all_goals
    try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try mp_split_hyps
    try
      simp only [start.Pre, start.Post, setup.Pre, setup.Post, initiateAll.Pre, initiateAll.Post,
        Scalar.toNat_usize] at *
    try mp_split_hyps
    mp_admitted_args
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, start.sig, setup.sig, initiateAll.sig] at *
    try simp only [and_true]
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try
      exact
        ⟨_, ‹_ = world ++ _›,
          start_fail_post (t := ⟨_, _⟩)
            ⟨rfl, Vector.getElem_set_self _, fun j hj => hinv j hj (by grind [length_range_usize])⟩
            (by assumption)⟩
  all_goals
    try
      exact
        ⟨_, eq_append_trans ‹_ = _ ++ _› ‹_ = world ++ _›,
          start_ok_post (t := ⟨_, _⟩)
            ⟨rfl, Vector.getElem_set_self _, fun j hj => hinv j hj (by grind [length_range_usize])⟩
            (by assumption) (by assumption)⟩
  all_goals
    try intro j hj
    grind [AllInv, length_range_usize, List.length_nil, Peer.Inv, Session.Covers, Mon.phase,
      PeerPhase.idle, Vector.getElem_set]

-- Zeroize all secret keys on the interface and in the peer key table on exit.
set_option mp.autoProve false in
public mp def wgZeroize (r : &mut WgRoot) ensures
  (∀ j (h : j < 32), r'.iface.priv[j] = 0 ∧ r'.iface.cookieSecret[j] = 0) : Unit := do
  zeroizeKey (&mut r.iface.priv)
  zeroizeKey (&mut r.iface.cookieSecret)
  for k in 0...<16
      invariant _ _ => ∀ j (h : j < 32), r'.iface.priv[j] = 0 ∧ r'.iface.cookieSecret[j] = 0 do
    let mut pk := r.peerKeys[k]
    zeroizePeerKeys (&mut pk)
    r.peerKeys[k] := pk

mp prove wgZeroize by
  mp_vcgen
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals
    try
      simp only [wgZeroize.Pre, wgZeroize.Post, zeroizeKey.Pre, zeroizeKey.Post,
        zeroizePeerKeys.Pre, Scalar.toNat_usize] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals simp_all

-- Set the peers up and send the first initiations.
set_option mp.autoProve false in
public mp def wgInit (r : &mut WgRoot) ensures
  AllInv r'.peers ∧
    protocol.run protocol.start events = some (phaseOf r') ∧ (∀ e ∈ events, NoTunWrite e) :
  Unit := do
  start (&mut r.iface) (&mut r.rx) (&mut r.peers) (&mut r.peerKeys) (&mut r.bufs) (&mut r.input)

mp prove wgInit by
  intro ctx meets world
  have h_start := fun iface rx peers peerKeys bufs input w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.start" start.coreSpec
        (by simp [wgInit.specs]))
      (exact_pair (exact_pair (exact_pair (exact_pair (exact_pair exact_1)))))
      (iface, rx, peers, peerKeys, bufs, input) w
  dsimp only at h_start
  mp_vcgen [h_start]
  all_goals try clear h_start meets
  all_goals
    mp_admitted_args
    try
      simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, wgInit.sig, start.sig] at *
    try simp only [wgInit.Pre, wgInit.Post, start.Pre, start.Post, phaseOf] at *
    try mp_split_hyps
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try
      rename_i hw hpost
      exact ⟨_, hw, hpost.inv, hpost.run, hpost.noTun⟩
  all_goals grind

mp program wg units [Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args, Millipede.Lib.Bytes,
  Millipede.Lib.Writer, Millipede.Lib.Codec, Millipede.Lib.Crypto.CtA,
  Millipede.Lib.Crypto.Poly1305, Millipede.Lib.Crypto.Aead, Millipede.Lib.Crypto.Blake2s,
  Millipede.Lib.Crypto.Hkdf, Millipede.Lib.Crypto.Field25519, Millipede.Lib.Crypto.X25519,
  Millipede.Examples.Wg.WgNoise, Millipede.Examples.Wg.WgRoute, Millipede.Examples.Wg.WgText,
  Millipede.Examples.Wg.WgConfig, Millipede.Examples.Wg.WgCookie, Millipede.Examples.Wg.WgReplay,
  Millipede.Examples.Wg.WgHandshake, Millipede.Examples.Wg.WgResponder,
  Millipede.Examples.Wg.WgTransport, Millipede.Examples.Wg.WgIo, Millipede.Examples.Wg.WgSend,
  Millipede.Examples.Wg.WgRecv, Millipede.Examples.Wg.WgTimers, Millipede.Examples.Wg.WgTable,
  Millipede.Examples.Wg.WgSetup](root : WgRoot) init wgInit step wgStep trace
  (fun r t =>
    protocol.Conforms phaseOf r t ∧ AllInv r.peers ∧ ∀ e ∈ t, TunEvent r.iface.routes e) invariant
  fun _ => True

/-- The program's trace invariant holds, because `wgInit` moves the monitor from its start and
leaves the peers consistent with it, and each `wgStep` preserves both `AllInv` and `TunEvent`. -/
public theorem wg_traceObligations : wg.TraceObligations where
  establishes _ _ r' events _ _ post :=
    ⟨Trace.Monitor.Conforms.init post.2.1, post.1, fun e he =>
      tunEvent_of_noTunWrite (post.2.2 e he)⟩
  preserves _ r r' _ events inv _ _ post := by
    refine ⟨inv.1.step post.run, post.inv, fun e he => ?_⟩
    rcases List.mem_append.mp he with he1 | he2
    · rw [post.routesEq]
      exact inv.2.2 e he1
    · rw [post.routesEq]
      exact post.tun e he2
  enables _ _ inv := inv.2.1

open Link Sim in
/-- A compiled `wg` machine bundled with its refinement proof, source verification obligations,
reactor contract bindings, oracle assumptions, and initial reactor state. This is a mix of data and
proofs. -/
public structure CompiledWg where
  /-- target toolchain -/
  toolchain : Toolchain
  /-- oracle-indexed core environment -/
  meaning : Oracle → Core.Env
  /-- program specifications -/
  specs : ProgramSpecs
  /-- environment oracle -/
  oracle : Oracle
  /-- initial source reactor state -/
  sourceStart : Reactor.State
  /-- compiled target machine semantics -/
  machine : Semantics
  /-- initial machine state -/
  start : machine.State
  /-- machine stack-pointer accessor -/
  stackPointer : machine.State → Nat
  /-- initial stack top address -/
  stackTop : Nat
  /-- optional stack-usage bound -/
  stackBound : Option Nat
  /-- optional step-count bound -/
  stepBound : Option Nat
  /-- headline refinement theorem between source reactor and target machine -/
  holds :
    Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) wg) machine sourceStart start
      stackPointer stackTop stackBound stepBound
  /-- source verification obligations for all units of `wg` -/
  obligations : SourceObligations toolchain meaning wg specs
  /-- reactor init contract matches `wgInit` -/
  initContract : specs.contracts wg.init = wgInit.coreSpec.contract
  /-- reactor step contract matches `wgStep` -/
  stepContract : specs.contracts wg.step = wgStep.coreSpec.contract
  /-- oracle satisfies all assumed effect specifications -/
  meets : OracleMeets oracle wg.Assumed
  /-- reactor initializes to `sourceStart` -/
  starts : Reactor.start toolchain.width wg = some sourceStart

/-- Every type-4 `WgEvent.netSend` carrying a `transportData` header in `trace` has counter
strictly below `rejectAfterMessages`. -/
public def Send4Bounded (trace : List Event) : Prop :=
  ∀ slot receiver counter,
    WgEvent.netSend slot (.transportData receiver counter) ∈ trace.filterMap WgEvent.ofEvent →
      counter < rejectAfterMessages

/-- Every `WgEvent.tunWrite` in `trace` has a source IP matching a longest-prefix `AllowedIPs`
route in some routing table whose peer is `< 16`. -/
public def TunWritesRouted (trace : List Event) : Prop :=
  ∀ src dst payload,
    WgEvent.tunWrite src dst payload ∈ trace.filterMap WgEvent.ofEvent →
      ∃ routes : Routes,
        ∃ i : Fin routes.toList.length,
          Longest routes.toList src.toKey i ∧ (routes.toList.get i).peer < 16

open Link Sim in
/-- Where the headline theorem holds of `c`, the monitor accepts every prefix of the compiled
program's trace, whatever the network sends, so sessions start only after matching handshakes and
transport counters strictly increase below `rejectAfterMessages`. Proved by transferring
`wg_traceObligations` along `c.holds.prefixTraces_of_invariant`. -/
public theorem wg_conforms (c : CompiledWg) {trace : List Event}
    (htrace : c.machine.PrefixTraces c.start trace) : protocol.Accepts trace :=
  c.holds.prefixTraces_of_invariant c.obligations
    (TraceObligations.ofReactor wg_traceObligations
      ⟨protocol.accepts_prefixClosed, ⟨protocol.start, rfl⟩, fun _ _ h => h.1.accepts⟩
      ⟨c.initContract, c.stepContract⟩)
    c.meets c.starts trace htrace

open Link Sim in
/-- Every type-4 `WgEvent.netSend` carrying a `transportData` header in any prefix trace of the
compiled `wg` machine has a counter strictly below `rejectAfterMessages`. Proved by projecting the
event through `WgEvent.ofEvent_netSend_transportData` and applying `protocol_accepts_send4_bound`
to `wg_conforms`. -/
public theorem wg_conforms_send4_bound (c : CompiledWg) {trace : List Event}
    (htrace : c.machine.PrefixTraces c.start trace) : Send4Bounded trace := by
  intro slot receiver counter hev
  rw [List.mem_filterMap] at hev
  obtain ⟨e, he, hof⟩ := hev
  have htd := WgEvent.ofEvent_netSend_transportData hof
  rw [← htd.counterEq]
  exact protocol_accepts_send4_bound (wg_conforms c htrace) e he htd.isSend htd.isType4

open Link Sim in
/-- Every `WgEvent.tunWrite` in any prefix trace of the compiled `wg` machine carries a source IP
matching the longest-prefix `AllowedIPs` route in the endpoint's routing table. Proved by lifting
the `TunEvent` invariant of `wg_traceObligations` through `c.holds.prefixTraces_of_invariant`. -/
public theorem wg_routes_conforms (c : CompiledWg) {trace : List Event}
    (htrace : c.machine.PrefixTraces c.start trace) : TunWritesRouted trace :=
  c.holds.prefixTraces_of_invariant c.obligations
    (TraceObligations.ofReactor wg_traceObligations
      { closed := fun _ _ hpre h => by
          intro src dst payload hev
          exact
            h src dst payload
              (by
                rw [List.mem_filterMap] at hev ⊢
                obtain ⟨e, he, hof⟩ := hev
                exact ⟨e, List.IsPrefix.subset hpre he, hof⟩)
        empty := fun _ _ _ hev => by simp at hev
        implies := fun r _ h => by
          intro src dst payload hev
          rw [List.mem_filterMap] at hev
          obtain ⟨e, he, hof⟩ := hev
          have htw := WgEvent.ofEvent_tunWrite hof
          obtain ⟨k, i, hroute⟩ := h.2.2 e he ⟨htw.isWrite, htw.isIpHeader⟩
          have hk := hroute.1
          rw [htw.srcKeyEq, Option.some.injEq] at hk
          refine ⟨r.model.routes, i, ?_, hroute.2.2⟩
          change Longest r.iface.routes.toList src.toKey i
          rw [hk]
          exact hroute.2.1 }
      ⟨c.initContract, c.stepContract⟩)
    c.meets c.starts trace htrace

/-- A `lookup` on `routes` and destination key `k` that selects a peer slot `slot.toNat ≠ noPeer`
returns the peer of the unique longest-prefix `AllowedIPs` route matching `k`. Proved by ruling out
the `noPeer` disjunct of `lookup.Post`. -/
public theorem wg_routes_outbound_longest {routes : Routes} {k : Key} {slot : UInt64}
    (hpost : lookup.Post routes k slot) (hne : slot.toNat ≠ noPeer) :
    ∃ i,
      ∃ hi : i < routes.toList.length,
        Longest routes.toList k i ∧ slot.toNat = routes.toList[i].peer := by
  rcases hpost with ⟨hno, _⟩ | hsome
  · exact absurd hno hne
  · exact hsome

/-- Every `wgStep` transition preserves `AllStampMono` so each peer's 12-byte big-endian TAI64N
timestamp either stays equal or advances strictly in `stampAfterSpec`, which is irreflexive and
transitive. Proved by projecting `hpost.stamp` and combining `stampAfterSpec_irrefl` with
`stampAfterSpec_trans`. -/
public theorem wg_stamp_monotonic {r r' : WgRoot} {world : World} {events : List Event}
    {width : Core.Width} (hpost : wgStep.Post r () r' world events width) :
    AllStampMono r.peers r'.peers ∧
      (∀ a, ¬stampAfterSpec a a) ∧
      (∀ a b c, stampAfterSpec c b → stampAfterSpec b a → stampAfterSpec c a) :=
  ⟨hpost.stamp, stampAfterSpec_irrefl, fun _ _ _ hcb hba => stampAfterSpec_trans hba hcb⟩

/-- A `takeDatagram` transition record bundling pre-state, post-state, and emitted events.
This is data. -/
public structure DatagramTransition where
  /-- interface before `takeDatagram` -/
  iface : Iface
  /-- interface after `takeDatagram` -/
  iface' : Iface
  /-- received datagram buffer -/
  rx : Rx
  /-- peer table before `takeDatagram` -/
  peers : Arr Peer 16
  /-- peer table after `takeDatagram` -/
  peers' : Arr Peer 16
  /-- peer secret keys before `takeDatagram` -/
  peerKeys : Arr PeerKeys 16
  /-- peer secret keys after `takeDatagram` -/
  peerKeys' : Arr PeerKeys 16
  /-- scratch buffers before `takeDatagram` -/
  bufs : Bufs
  /-- scratch buffers after `takeDatagram` -/
  bufs' : Bufs
  /-- datagram byte length -/
  n : Nat
  /-- trace world before `takeDatagram` -/
  world : World
  /-- events emitted by `takeDatagram` -/
  events : List Event
  /-- target pointer width -/
  width : Core.Width

/-- Any invalid, forged, or bad-`mac1` UDP datagram passed to `takeDatagram` leaves every peer's
session, monitor, and timestamp state untouched and emits `[]` events. Proved directly from the
invalid-datagram conjunct of `takeDatagram.Post`. -/
public theorem wg_invalid_datagram_nonmutation (t : DatagramTransition)
    (hpost :
      takeDatagram.Post t.iface t.rx t.peers t.peerKeys t.bufs t.n () t.iface' t.peers' t.peerKeys'
        t.bufs' t.world t.events t.width)
    (hbad : InvalidDatagram t.iface t.rx t.n) : AllPeerStateEq t.peers' t.peers ∧ t.events = [] :=
  hpost.2.2 hbad

/-- Adding a route when `t.count.toNat ≥ maxRoutes` fails closed with `res = false` and `t' = t`.
Proved by contradicting `addRoute.Post`'s count bound when `res = true`. -/
public theorem wg_table_exhaustion_fails_closed {t t' : Routes} {v6 : Bool}
    {hi lo bits peer : UInt64} {res : Bool} (hadd : addRoute.Post t v6 hi lo bits peer res t')
    (hfull : maxRoutes ≤ t.count.toNat) : res = false ∧ t' = t := by
  have hne : res ≠ true := fun ht => by
    have hlt := UInt64.lt_iff_toNat_lt.mp (hadd.1.mp ht).1
    have hmax : (UInt64.ofNat maxRoutes).toNat = maxRoutes := rfl
    change t.count.toNat < (UInt64.ofNat maxRoutes).toNat at hlt
    rw [hmax] at hlt
    omega
  have hfalse : res = false := Bool.eq_false_iff.mpr hne
  exact ⟨hfalse, hadd.2.1 hfalse⟩

end Millipede.Examples.Wg

mp unit
