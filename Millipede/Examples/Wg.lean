module

public import Millipede.Examples.WgRecv
public import Millipede.Examples.WgTimers
public import Millipede.Examples.WgSetup
public import Millipede.Link.Traces

/-!
# A WireGuard peer over UDP

`wg IFNAME CONFIG` is a WireGuard endpoint with one peer, a tunnel endpoint that runs until it is
killed or its device is closed. `CONFIG` is a configuration in the format of `wg setconf`, which
`Examples/WgConfig.lean` describes, and the device is the TUN interface `IFNAME`, or the inherited
descriptor that the configuration names for tests. When the peer has an endpoint, `wg` sends its
first initiation as it starts; without one, it waits for the peer's initiation, answers it, and
takes the address it came from as the peer's endpoint. Each IPv4 or IPv6 packet read from the
device whose destination the routing table of `AllowedIPs` gives to the peer is sealed in a
transport message of the current session and sent to the peer's endpoint, and each transport
message received whose counter is fresh and whose tag holds has its packet written to the device,
when the routing table gives its source to the peer; an empty one is a keepalive. The datagrams
themselves travel over IPv4 only.

The sessions follow the limits of the WireGuard paper. A session that has sent
`rekeyAfterMessages` messages or is `rekeyAfterTime` old starts a new handshake, and its keys
are used no more once it has sent `rejectAfterMessages` messages or is 180 seconds old. An
initiation is sent again, with new keys, after `rekeyTimeout` and a random delay of up to 255
milliseconds, until `rekeyAttemptTime` has passed, and a packet that no session can carry starts
a new attempt. An empty message answers a received one after `keepaliveTimeout` with nothing sent,
and `PersistentKeepalive` sends one at its interval. The previous session's messages are still
received after a new session starts. A session that `wg` answered an initiation for becomes
current only when its first transport message arrives, so `wg` sends nothing in it before. When
the two peers' initiations cross, `wg` answers the peer's and still takes the response to its own,
but does not send its own again, as boringtun does. `wg` writes `session PP i N` or
`session PP r N` to standard output as the `N`th session of the peer in slot `PP` starts, as its
initiator or its responder, and exits with 2 when the configuration cannot be read, with 1 when a
system call fails, and with 0 when the device is closed.

`wgInit` sets the peer up with `Examples/WgSetup.lean` and sends the first initiation. Each
`wgStep` waits with `poll` until the socket or the device is readable or the next timer is due,
reads the clock, takes up to 32 datagrams from the socket and 32 packets from the device, each
with one system call on a non-blocking descriptor, and runs the timers, with the functions of
`Examples/WgRecv.lean`, `Examples/WgSend.lean` and `Examples/WgTimers.lean`. Cookies are not
built.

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

/-- The state of the monitor with the interface's count of datagrams received, the latest
datagram `rx`, and the peer in slot 0 holding `m`. -/
@[expose] public def view (iface : Iface) (rx : Rx) (m : Mon) : Phase :=
  ⟨fun j => if j = 0 then m.phase else .idle, ctxOf iface rx⟩

/-- The state of the monitor, which the root holds. -/
@[expose] public def phaseOf (r : WgRoot) : Phase := view r.iface r.rx r.peer.mon

/-- A run of the peer in slot 0 alone, with the datagrams received fixed, is a run of `protocol`. -/
theorem view_lift {iface : Iface} {rx : Rx} {m m' : Mon} {t : List Event}
    (h : (peerMon 0 (ctxOf iface rx)).run m.phase t = some m'.phase) :
    protocol.run (view iface rx m) t = some (view iface rx m') := by
  rw [run_lift (i := 0) (g := view iface rx m) (p := m'.phase) h]
  simp only [view, Phase.setPeer, Phase.mk.injEq, and_true, Option.some.injEq]
  funext j; split <;> simp_all

/-- The count of datagrams received of what the monitor knows is the interface's. -/
theorem ctxOf_recvs (iface : Iface) (rx : Rx) : (ctxOf iface rx).recvs = iface.recvs.toNat := rfl

/-- The state with nothing received, no datagram and a peer that has done nothing is the
monitor's start. -/
theorem view_start {iface : Iface} {rx : Rx} {m : Mon} (count : iface.recvs = 0)
    (first : rx.datagram[0] = 0) (idle : m.phase = .idle) : view iface rx m = protocol.start := by
  simp only [view, ctxOf, count, first, idle, start_eq, Phase.mk.injEq]
  exact ⟨by funext j; split <;> rfl, rfl⟩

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
    ensures ∀ m, protocol.run (view iface rx m) events = some (view iface' rx' m) : usize := do
  if iface.recvs == 0xFFFFFFFFFFFFFFFF then
    return 4096
  let n := receive iface.udp (&mut rx.datagram) (&mut rx.src)
  iface.recvs := iface.recvs + 1
  return n

-- Take the datagram of `n` bytes in `rx` for the peer in slot 0, by its type.
mp def onDatagram (iface : &Iface) (rx : &Rx) (peer : &mut Peer) (bufs : &mut Bufs) (n : usize)
    requires n ≤ 2048 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon 0 (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  if rx.datagram[0] == 1 then
    onInit (&iface) 0 (&mut peer) (&rx) (&mut bufs) n
  else if rx.datagram[0] == 2 then
    onResponse (&iface) 0 (&mut peer) (&rx) (&mut bufs) n
  else
    onTransport (&iface) 0 (&mut peer) (&rx) (&mut bufs) n

-- Take the datagram of `n` bytes in `rx`.
attribute [local grind →] view_lift in
mp def takeDatagram (iface : &Iface) (rx : &Rx) (peer : &mut Peer) (bufs : &mut Bufs) (n : usize)
    requires n ≤ 2048 ∧ peer.Inv
    ensures peer'.Inv ∧
      protocol.run (view iface rx peer.mon) events = some (view iface rx peer'.mon) : Unit := do
  onDatagram (&iface) (&rx) (&mut peer) (&mut bufs) n

-- Receive one datagram and take it: false when none was waiting.
mp def netOnce (iface : &mut Iface) (rx : &mut Rx) (peer : &mut Peer) (bufs : &mut Bufs)
    requires peer.Inv
    ensures peer'.Inv ∧
      protocol.run (view iface rx peer.mon) events = some (view iface' rx' peer'.mon) :
    Bool := do
  let n := receiveNext (&mut iface) (&mut rx)
  if n > 2048 then
    return false
  takeDatagram (&iface) (&rx) (&mut peer) (&mut bufs) n
  return true

-- Send the first `len` bytes of `bufs.pkt` to the peer in slot 0.
mp def sendOn (iface : &Iface) (rx : &Rx) (peer : &mut Peer) (bufs : &mut Bufs) (len : usize)
    requires len ≤ 2000 ∧ peer.Inv
    ensures peer'.Inv ∧ (peerMon 0 (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  let _ := sendData (&iface) 0 (&mut peer) (&mut bufs) len

-- Read one packet from the device and send it to the peer when the routing table gives its
-- destination to the peer, or ask for a handshake when no session can carry it: false when none
-- was waiting.
attribute [local grind =] protocol_run_quiet in
attribute [local grind →] view_lift in
mp def devOnce (iface : &Iface) (rx : &Rx) (peer : &mut Peer) (bufs : &mut Bufs)
    requires peer.Inv
    ensures peer'.Inv ∧
      protocol.run (view iface rx peer.mon) events = some (view iface rx peer'.mon) : Bool := do
  let n := readDev iface.dev (&mut bufs.pkt)
  if n > 2048 then
    return false
  if n == 0 || n > 2000 then
    return true
  let mut k : Key := ⟨false, 0, 0⟩
  if !dstKey (&bufs.pkt) n (&mut k) then
    return true
  if lookup (&iface.routes) (&k) != 0 then
    return true
  sendOn (&iface) (&rx) (&mut peer) (&mut bufs) n
  return true

-- Take up to 32 datagrams from the socket when `poll` found it readable.
mp def drainNet (iface : &mut Iface) (rx : &mut Rx) (peer : &mut Peer) (bufs : &mut Bufs)
    requires peer.Inv
    ensures peer'.Inv ∧
      protocol.run (view iface rx peer.mon) events = some (view iface' rx' peer'.mon) :
    Unit := do
  let mut more := bufs.fds[6] != 0 || bufs.fds[7] != 0
  for _ in 0...<32 invariant _ _ => peer'.Inv ∧
      protocol.run (view iface rx peer.mon) events = some (view iface' rx' peer'.mon) do
    if more then
      more := netOnce (&mut iface) (&mut rx) (&mut peer) (&mut bufs)

-- Take up to 32 packets from the device when `poll` found it readable.
mp def drainDev (iface : &Iface) (rx : &Rx) (peer : &mut Peer) (bufs : &mut Bufs)
    requires peer.Inv
    ensures peer'.Inv ∧
      protocol.run (view iface rx peer.mon) events = some (view iface rx peer'.mon) : Unit := do
  let mut more := bufs.fds[14] != 0 || bufs.fds[15] != 0
  for _ in 0...<32 invariant _ _ => peer'.Inv ∧
      protocol.run (view iface rx peer.mon) events = some (view iface rx peer'.mon) do
    if more then
      more := devOnce (&iface) (&rx) (&mut peer) (&mut bufs)

-- Run the timers of the handshake and of the keepalives of the peer in slot 0.
attribute [local grind =] ctxOf_recvs in
mp def peerTimers (iface : &Iface) (rx : &Rx) (peer : &mut Peer) (bufs : &mut Bufs)
    requires peer.Inv
    ensures peer'.Inv ∧ (peerMon 0 (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  resend (&iface) 0 (&mut peer) (&mut bufs)
  startWanted (&iface) 0 (&mut peer) (&mut bufs)
  passiveKeepalive (&iface) 0 (&mut peer) (&mut bufs)
  persistentKeepalive (&iface) 0 (&mut peer) (&mut bufs)

-- Run the timers.
attribute [local grind →] view_lift in
mp def runTimers (iface : &Iface) (rx : &Rx) (peer : &mut Peer) (bufs : &mut Bufs)
    requires peer.Inv
    ensures peer'.Inv ∧
      protocol.run (view iface rx peer.mon) events = some (view iface rx peer'.mon) : Unit := do
  peerTimers (&iface) (&rx) (&mut peer) (&mut bufs)

-- Exit with 0 when `poll` reports in its record of the device that the device is closed.
attribute [local grind =] Trace.always_append in
mp def exitIfClosed (fds : &Arr UInt8 16) ensures Trace.Always Quiet events : Unit := do
  if (fds[14] &&& 0x38) != 0 then
    let what : Arr UInt8 15 := #v['d', 'e', 'v', 'i', 'c', 'e', ' ', 'c', 'l', 'o', 's', 'e', 'd',
      ' ', ' ']
    fail (&what[0...<13]) 0

-- Wait for the socket, the device or the next timer of `peer`, exit when the device is closed,
-- and read the clock.
attribute [local grind =] Trace.always_append in
mp def wake (iface : &mut Iface) (peer : &Peer) (fds : &mut Arr UInt8 16)
    ensures iface'.recvs = iface.recvs ∧ Trace.Always Quiet events : Unit := do
  let wait := wakeIn iface.now iface.limits.rekeyTimeout (&peer.hs) (&peer.timers)
    peer.conf.keepalive peer.cur.valid 10000
  pollBoth (&iface) (&mut fds) wait
  exitIfClosed (&fds)
  let _ := readClock (&mut iface.now)

-- Take what is waiting and run the timers.
mp def serve (iface : &mut Iface) (rx : &mut Rx) (peer : &mut Peer) (bufs : &mut Bufs)
    requires peer.Inv
    ensures peer'.Inv ∧
      protocol.run (view iface rx peer.mon) events = some (view iface' rx' peer'.mon) :
    Unit := do
  drainNet (&mut iface) (&mut rx) (&mut peer) (&mut bufs)
  drainDev (&iface) (&rx) (&mut peer) (&mut bufs)
  runTimers (&iface) (&rx) (&mut peer) (&mut bufs)

-- Wait for the socket, the device or the next timer, read the clock, take what is waiting and run
-- the timers.
attribute [local grind =] phaseOf view ctxOf protocol_run_quiet in
mp def wgStep (r : &mut WgRoot) requires r.peer.Inv
    ensures r'.peer.Inv ∧ protocol.run (phaseOf r) events = some (phaseOf r') : Unit := do
  wake (&mut r.iface) (&r.peer) (&mut r.bufs.fds)
  serve (&mut r.iface) (&mut r.rx) (&mut r.peer) (&mut r.bufs)

-- Send the first initiation to the peer in slot 0, when it has an endpoint.
attribute [local grind =] ctxOf_recvs Peer.Inv in
mp def initiateOn (iface : &Iface) (rx : &Rx) (peer : &mut Peer) (bufs : &mut Bufs)
    requires peer.Inv
    ensures peer'.Inv ∧ (peerMon 0 (ctxOf iface rx)).run peer.mon.phase events =
      some peer'.mon.phase : Unit := do
  peer.hs.startedAt := iface.now
  initiate (&iface) 0 (&mut peer) (&mut bufs)

-- Set the interface and the peer up, with nothing received, and send the first initiation when
-- the peer has an endpoint.
attribute [local grind =] protocol_run_quiet view_start Vector.getElem_set_self Peer.Inv
  Session.Covers Mon.phase PeerPhase.idle in
attribute [local grind →] view_lift in
mp def start (iface : &mut Iface) (rx : &mut Rx) (peer : &mut Peer) (bufs : &mut Bufs)
    (input : &mut Input)
    ensures peer'.Inv ∧ protocol.run protocol.start events = some (view iface' rx' peer'.mon) :
    Unit := do
  let ok := setup (&mut iface) (&mut peer.conf) (&mut input)
  peer.mon := ⟨false, 0, false, false, 0⟩
  peer.hs.active := false
  peer.hs.retry := false
  peer.cur.valid := false
  peer.prev.valid := false
  peer.next.valid := false
  peer.timers := ⟨false, false, 0, 0, 0, 0⟩
  peer.marks.stamp := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  iface.recvs := 0
  rx.datagram[0] := 0
  if !ok then
    return
  initiateOn (&iface) (&rx) (&mut peer) (&mut bufs)

-- Set the peer up and send the first initiation.
attribute [local grind =] phaseOf in
mp def wgInit (r : &mut WgRoot)
    ensures r'.peer.Inv ∧ protocol.run protocol.start events = some (phaseOf r') : Unit := do
  start (&mut r.iface) (&mut r.rx) (&mut r.peer) (&mut r.bufs) (&mut r.input)

mp program wg units [Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args, Millipede.Lib.Bytes,
  Millipede.Examples.CtA, Millipede.Examples.Poly1305,
  Millipede.Examples.Aead, Millipede.Examples.Blake2s, Millipede.Examples.Hkdf,
  Millipede.Examples.Field25519, Millipede.Examples.X25519, Millipede.Examples.WgNoise,
  Millipede.Examples.WgRoute, Millipede.Examples.WgText, Millipede.Examples.WgConfig,
  Millipede.Examples.WgCookie, Millipede.Examples.WgReplay, Millipede.Examples.WgHandshake,
  Millipede.Examples.WgResponder, Millipede.Examples.WgTransport, Millipede.Examples.WgIo,
  Millipede.Examples.WgSend, Millipede.Examples.WgRecv, Millipede.Examples.WgTimers,
  Millipede.Examples.WgSetup]
  (root : WgRoot) init wgInit step wgStep
  trace (fun r t => protocol.Conforms phaseOf r t ∧ r.peer.Inv) invariant fun _ => True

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
