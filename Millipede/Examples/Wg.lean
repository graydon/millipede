module

public import Millipede.Examples.WgTable
public import Millipede.Examples.WgSetup
public import Millipede.Link.Traces

/-!
# A WireGuard endpoint over UDP

`wg IFNAME CONFIG` is a WireGuard endpoint for up to 16 peers, a tunnel endpoint that runs until
it is killed or its device is closed. `CONFIG` is a configuration in the format of `wg setconf`,
which `Examples/WgConfig.lean` describes, and the device is the TUN interface `IFNAME`, or the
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
a new attempt and is kept, the latest one only, until a session can carry it. An empty message answers a received one after `keepaliveTimeout` with nothing sent,
and `PersistentKeepalive` sends one at its interval. The previous session's messages are still
received after a new session starts. A session that `wg` answered an initiation for becomes
current only when its first transport message arrives, so `wg` sends nothing in it before. When
the two peers' initiations cross, `wg` answers the peer's and still takes the response to its own,
but does not send its own again, as boringtun does. `wg` writes `session PP i N` or
`session PP r N` to standard output as the `N`th session of the peer in slot `PP` starts, as its
initiator or its responder, and exits with 2 when the configuration cannot be read, with 1 when a
system call fails, and with 0 when the device is closed.

`wgInit` sets the peers up with `Examples/WgSetup.lean` and sends the first initiations. Each
`wgStep` waits with `poll` until the socket or the device is readable or the next timer of a peer
is due, reads the clock, takes up to 32 datagrams from the socket and 32 packets from the device,
each with one system call on a non-blocking descriptor, and runs every peer's timers, with the
functions of `Examples/WgTable.lean` on the table of peers. A cookie reply to an initiation is
taken, and gives the next initiations their second MAC, but `wg` sends none itself.

The contracts of `wgInit` and `wgStep` say that the monitor `protocol` of `Examples/WgProto.lean`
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

open Millipede Millipede.Lib Millipede.Lib.Sys Millipede.Lib.Args

/-- The state of the monitor, which the root holds. -/
@[expose] public def phaseOf (r : WgRoot) : Phase := view r.iface r.rx r.peers

/-- The state with nothing received, no datagram and peers that have done nothing is the
monitor's start. -/
theorem view_start {iface : Iface} {rx : Rx} {peers : Vector Peer 16} (count : iface.recvs = 0)
    (first : rx.datagram[0] = 0) (idle : ∀ j (h : j < 16), peers[j].mon.phase = .idle) :
    view iface rx peers = protocol.start := by
  simp only [view, ctxOf, count, first, start_eq, Phase.mk.injEq]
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
-- number above 2048 on an error, such as when none is waiting. The first byte of `d` is the
-- datagram's, or 0 when it is empty.
attribute [local grind =] getElem_zero_eq_2048 headD_layBytes in
mp def receive (fd : UInt64) (d : &mut Arr UInt8 2048) (src : &mut Arr UInt8 16)
    ensures ∃ e, events = [e] ∧ e.call.name = recvName ∧
      d'[0] = e.answer.bytesOut.headD 0 : usize := do
  d[0] := 0
  return recvFrom fd (&mut d[0...<2048]) (&mut src[0...<16])

/-- The protocol counts a datagram received and keeps its first byte. -/
theorem protocol_run_recv {g : Phase} {e : Event} (name : e.call.name = recvName) :
    protocol.run g [e] = some { g with ctx := ⟨g.ctx.recvs + 1, lastOf e⟩ } := by
  simp [protocol, name, sendName, recvName]

/-- The count of datagrams received, below its largest value, counts one more. -/
theorem toNat_succ {x : UInt64} (h : ¬ x = 0xFFFFFFFFFFFFFFFF) : (x + 1).toNat = x.toNat + 1 := by
  have : x.toNat ≠ 0xFFFFFFFFFFFFFFFF := fun e => h (UInt64.toNat_inj.mp (by simp [e]))
  have := x.toNat_lt
  simp [UInt64.toNat_add]; omega

/-- Waiting with `poll` is quiet. -/
theorem quiet_poll {e : Event} (h : e.call.name = .cfn "mp_poll") : Quiet e :=
  quiet_of_name (by simp [h]) (by simp [h]) (by simp [h])

-- Wait until the socket or the device is readable, or `wait` milliseconds pass, with the records
-- of `poll` in `fds`.
attribute [local grind =] Trace.always_cons in
attribute [local grind .] Trace.always_nil in
attribute [local grind →] quiet_poll in
mp def pollBoth (iface : &Iface) (fds : &mut Arr UInt8 16) (wait : UInt64)
    ensures Trace.Always Quiet events : Unit := do
  fds := #v[lowByte iface.udp, lowByte (iface.udp >>> 8), lowByte (iface.udp >>> 16),
    lowByte (iface.udp >>> 24), 1, 0, 0, 0, lowByte iface.dev, lowByte (iface.dev >>> 8),
    lowByte (iface.dev >>> 16), lowByte (iface.dev >>> 24), 1, 0, 0, 0]
  let _ := poll (&mut fds[0...<16]) wait

-- Receive the next datagram into `rx` and count it: its length, or a number above 2048 when none
-- was waiting or every count is used.
attribute [local grind =] protocol_run_recv toNat_succ view ctxOf lastOf in
mp def receiveNext (iface : &mut Iface) (rx : &mut Rx)
    ensures ∀ peers, protocol.run (view iface rx peers) events = some (view iface' rx' peers) :
    usize := do
  if iface.recvs == 0xFFFFFFFFFFFFFFFF then
    return 4096
  let n := receive iface.udp (&mut rx.datagram) (&mut rx.src)
  iface.recvs := iface.recvs + 1
  return n

-- Receive one datagram and take it: false when none was waiting.
mp def netOnce (iface : &mut Iface) (rx : &mut Rx) (peers : &mut Arr Peer 16) (bufs : &mut Bufs)
    requires AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface' rx' peers') : Bool := do
  let n := receiveNext (&mut iface) (&mut rx)
  if n > 2048 then
    return false
  takeDatagram (&iface) (&rx) (&mut peers) (&mut bufs) n
  return true

-- Read one packet from the device and send it to the peer the routing table gives its destination
-- to, or ask that peer for a handshake when no session can carry it: false when none was waiting.
attribute [local grind =] protocol_run_quiet in
mp def devOnce (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16) (bufs : &mut Bufs)
    requires AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') : Bool := do
  let n := readDev iface.dev (&mut bufs.pkt)
  if n > 2048 then
    return false
  if n == 0 || n > 2000 then
    return true
  let mut k : Key := ⟨false, 0, 0⟩
  if !dstKey (&bufs.pkt) n (&mut k) then
    return true
  let slot := lookup (&iface.routes) (&k)
  if slot ≥ 16 then
    return true
  sendFor (&iface) (&rx) (&mut peers) slot.toUsize (&mut bufs) n
  return true

-- Take up to 32 datagrams from the socket when `poll` found it readable.
mp def drainNet (iface : &mut Iface) (rx : &mut Rx) (peers : &mut Arr Peer 16) (bufs : &mut Bufs)
    requires AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface' rx' peers') : Unit := do
  let mut more := bufs.fds[6] != 0 || bufs.fds[7] != 0
  for _ in 0...<32 invariant _ _ => AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface' rx' peers') do
    if more then
      more := netOnce (&mut iface) (&mut rx) (&mut peers) (&mut bufs)

-- Take up to 32 packets from the device when `poll` found it readable.
mp def drainDev (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16) (bufs : &mut Bufs)
    requires AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') : Unit := do
  let mut more := bufs.fds[14] != 0 || bufs.fds[15] != 0
  for _ in 0...<32 invariant _ _ => AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') do
    if more then
      more := devOnce (&iface) (&rx) (&mut peers) (&mut bufs)

-- Run the timers of the peers of the configuration.
mp def runTimers (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16) (bufs : &mut Bufs)
    requires AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') : Unit := do
  for k in 0...<16 invariant _ _ => AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') do
    if k.toUInt64 < iface.peers then
      timersFor (&iface) (&rx) (&mut peers) k (&mut bufs)

-- Exit with 0 when `poll` reports in its record of the device that the device is closed.
attribute [local grind =] Trace.always_append in
mp def exitIfClosed (fds : &Arr UInt8 16) ensures Trace.Always Quiet events : Unit := do
  if (fds[14] &&& 0x38) != 0 then
    let what : Arr UInt8 15 := #v['d', 'e', 'v', 'i', 'c', 'e', ' ', 'c', 'l', 'o', 's', 'e', 'd',
      ' ', ' ']
    fail (&what[0...<13]) 0

-- Wait for the socket, the device or the next timer of a peer of the configuration, at most 10
-- seconds, exit when the device is closed, and read the clock. The timers are read here, not by a
-- function given the table, for the reason `takeDatagram` gives.
attribute [local grind =] Trace.always_append in
mp def wake (iface : &mut Iface) (peers : &Arr Peer 16) (fds : &mut Arr UInt8 16)
    ensures iface'.recvs = iface.recvs ∧ Trace.Always Quiet events : Unit := do
  let mut wait : UInt64 := 10000
  for k in 0...<16 do
    if k.toUInt64 < iface.peers then
      let hs := peers[k].hs
      let timers := peers[k].timers
      let conf := peers[k].conf
      let current := isValid (&peers[k].cur)
      wait := wakeIn iface.now iface.limits.rekeyTimeout (&hs) (&timers) conf.keepalive current
        wait
  pollBoth (&iface) (&mut fds) wait
  exitIfClosed (&fds)
  let _ := readClock (&mut iface.now)

-- Take what is waiting and run the timers.
mp def serve (iface : &mut Iface) (rx : &mut Rx) (peers : &mut Arr Peer 16) (bufs : &mut Bufs)
    requires AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface' rx' peers') : Unit := do
  drainNet (&mut iface) (&mut rx) (&mut peers) (&mut bufs)
  drainDev (&iface) (&rx) (&mut peers) (&mut bufs)
  runTimers (&iface) (&rx) (&mut peers) (&mut bufs)

-- Wait for the socket, the device or the next timer, read the clock, take what is waiting and run
-- the timers.
attribute [local grind =] phaseOf view ctxOf protocol_run_quiet in
mp def wgStep (r : &mut WgRoot) requires AllInv r.peers
    ensures AllInv r'.peers ∧ protocol.run (phaseOf r) events = some (phaseOf r') : Unit := do
  wake (&mut r.iface) (&r.peers) (&mut r.bufs.fds)
  serve (&mut r.iface) (&mut r.rx) (&mut r.peers) (&mut r.bufs)

-- Send the first initiation to every peer of the configuration with an endpoint.
mp def initiateAll (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16) (bufs : &mut Bufs)
    requires AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') : Unit := do
  for k in 0...<16 invariant _ _ => AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') do
    if k.toUInt64 < iface.peers then
      initiateFor (&iface) (&rx) (&mut peers) k (&mut bufs)

-- Set the interface and the peers up, with nothing received, and send the first initiation to
-- each peer with an endpoint. Each peer is set up here, not by a function given the table, for the
-- reason `takeDatagram` gives.
attribute [local grind =] protocol_run_quiet view_start Peer.Inv Session.Covers Mon.phase
  PeerPhase.idle Vector.getElem_set length_range_usize AllInv in
attribute [local grind →] Range.split_usize in
mp def start (iface : &mut Iface) (rx : &mut Rx) (peers : &mut Arr Peer 16) (bufs : &mut Bufs)
    (input : &mut Input)
    ensures AllInv peers' ∧
      protocol.run protocol.start events = some (view iface' rx' peers') : Unit := do
  let ok := setup (&mut iface) (&mut input)
  for k in 0...<16 invariant pref _ =>
      ∀ j (h : j < 16), j < pref.length → peers'[j].Inv ∧ peers'[j].mon.phase = .idle do
    let mut p := peers[k]
    p.conf := input.conf.peers[k]
    p.conf.statics.pub := iface.pub
    p.hs.active := false
    p.hs.retry := false
    p.cur.valid := false
    p.prev.valid := false
    p.next.valid := false
    p.timers := ⟨false, false, 0, 0, 0, 0⟩
    p.mon := ⟨false, 0, false, false, 0⟩
    p.marks.stamp := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    p.marks.cookieAt := 0
    peers[k] := p
  iface.recvs := 0
  rx.datagram[0] := 0
  if !ok then
    return
  initiateAll (&iface) (&rx) (&mut peers) (&mut bufs)

-- Set the peers up and send the first initiations.
attribute [local grind =] phaseOf in
mp def wgInit (r : &mut WgRoot)
    ensures AllInv r'.peers ∧ protocol.run protocol.start events = some (phaseOf r') :
    Unit := do
  start (&mut r.iface) (&mut r.rx) (&mut r.peers) (&mut r.bufs) (&mut r.input)

mp program wg units [Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args, Millipede.Lib.Bytes,
  Millipede.Examples.CtA, Millipede.Examples.Poly1305,
  Millipede.Examples.Aead, Millipede.Examples.Blake2s, Millipede.Examples.Hkdf,
  Millipede.Examples.Field25519, Millipede.Examples.X25519, Millipede.Examples.WgNoise,
  Millipede.Examples.WgRoute, Millipede.Examples.WgText, Millipede.Examples.WgConfig,
  Millipede.Examples.WgCookie, Millipede.Examples.WgReplay, Millipede.Examples.WgHandshake,
  Millipede.Examples.WgResponder, Millipede.Examples.WgTransport, Millipede.Examples.WgIo,
  Millipede.Examples.WgSend, Millipede.Examples.WgRecv, Millipede.Examples.WgTimers,
  Millipede.Examples.WgTable, Millipede.Examples.WgSetup]
  (root : WgRoot) init wgInit step wgStep
  trace (fun r t => protocol.Conforms phaseOf r t ∧ AllInv r.peers) invariant fun _ => True

/-- The program's trace invariant holds: `wgInit` moves the monitor from its start and leaves the
peer consistent with it, and each step moves it on and keeps the peer consistent. -/
public theorem wg_traceObligations : wg.TraceObligations where
  establishes _ _ _ _ _ _ post := ⟨Trace.Monitor.Conforms.init post.2, post.1⟩
  preserves _ _ _ _ _ inv _ _ post := ⟨inv.1.step post.2, post.1⟩
  enables _ _ inv := inv.2

open Link Sim in
/-- Where the headline theorem holds of the program, its sources meet their obligations and the
contracts of its reactor are those of `wgInit` and `wgStep`, the monitor accepts every prefix of
the compiled program's trace, whatever the network sends: a session starts only after the
handshake message that it answers or that answers it, at most once for each handshake message
sent, and the counters of the transport messages of one session strictly increase from 0 and stay
below `rejectAfterMessages`, so no nonce repeats under a session's keys. -/
public theorem wg_conforms {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) wg)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning wg specs)
    (contracts : specs.contracts wg.init = wgInit.coreSpec.contract ∧
      specs.contracts wg.step = wgStep.coreSpec.contract)
    (meets : OracleMeets oracle wg.Assumed)
    (starts : Reactor.start toolchain.width wg = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → protocol.Accepts trace :=
  holds.prefixTraces_of_invariant obligations
    (TraceObligations.ofReactor wg_traceObligations
      ⟨protocol.accepts_prefixClosed, ⟨protocol.start, rfl⟩, fun _ _ h => h.1.accepts⟩ contracts)
    meets starts

end Millipede.Examples.Wg

mp unit
