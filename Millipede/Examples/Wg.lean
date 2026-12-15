module

public import Millipede.Examples.WgPeer
public import Millipede.Examples.WgSetup
public import Millipede.Link.Traces

/-!
# A WireGuard peer over UDP

`wg IFNAME CONFIG` is the initiator of WireGuard sessions with one peer, a tunnel endpoint that
runs until it is killed. `CONFIG` is a configuration in the format of `wg setconf`, which
`Examples/WgConfig.lean` describes, and the device is the TUN interface `IFNAME`, or the inherited
descriptor that the configuration names for tests. `wg` sends its first initiation as it starts.
Each IPv4 packet read from the device is sealed in a transport message of the current session and
sent to the peer's endpoint, and each transport message received whose counter is fresh and whose
tag holds has its packet written to the device, when the packet comes from a network the peer may
send from; an empty one is a keepalive.

The sessions follow the limits of the WireGuard paper. A session that has sent
`rekeyAfterMessages` messages or is `rekeyAfterTime` old starts a new handshake, and its keys
are used no more once it has sent `rejectAfterMessages` messages or is 180 seconds old. An
initiation is sent again, with new keys, after `rekeyTimeout` and a random delay of up to 255
milliseconds, until `rekeyAttemptTime` has passed, and a packet that no session can carry starts
a new attempt. An empty message answers a received one after `keepaliveTimeout` with nothing sent,
and `PersistentKeepalive` sends one at its interval. The previous session's messages are still
received after a new session starts. `wg` writes `session N` to standard output as the `N`th
session starts, and exits with 2 when the configuration cannot be read and with 1 when a system
call fails.

`wgInit` sets the peer up with `Examples/WgSetup.lean` and sends the first initiation. Each
`wgStep` waits with `poll` until the socket or the device is readable or the next timer is due,
reads the clock, takes up to `batch` datagrams from the socket and `batch` packets from the
device, each with one system call on a non-blocking descriptor, and runs the timers, with the
functions of `Examples/WgPeer.lean`. Cookies, the responder's role and more than one peer are not
built.

The contracts of `wgInit` and `wgStep` say that the monitor `protocol` of `Examples/WgProto.lean`
runs over the events of each call from the state the root's `peer.mon` holds before it to the
state it holds after it, whatever the network sends, and `wg_conforms` carries this to every
prefix of the compiled program's trace: a session starts only after an initiation and a datagram
of a response's type after it, at most once for each initiation, and the counters of the transport
messages of one session strictly increase from 0 and stay below `rejectAfterMessages`, so no
nonce repeats under a session's keys. The program runs on x86-64 only, because the primitives it
calls are compiled for no other target.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys Millipede.Lib.Args

/-- The state of the monitor, which the root's peer holds. -/
@[expose] public def phaseOf (r : WgRoot) : Phase := r.peer.mon.phase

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

-- Take up to `batch` datagrams from the socket when `poll` found it readable.
attribute [local grind =] Peer.Inv in
mp def drainNet (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  let mut more := bufs.fds[6] != 0 || bufs.fds[7] != 0
  for _ in 0...<32 invariant _ _ =>
      peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase do
    if more then
      more := netOnce (&iface) (&mut peer) (&mut bufs)

-- Take up to `batch` packets from the device when `poll` found it readable.
attribute [local grind =] Peer.Inv in
mp def drainDev (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  let mut more := bufs.fds[14] != 0 || bufs.fds[15] != 0
  for _ in 0...<32 invariant _ _ =>
      peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase do
    if more then
      more := devOnce (&iface) (&mut peer) (&mut bufs)

-- Take what is waiting on both descriptors.
mp def drain (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  drainNet (&iface) (&mut peer) (&mut bufs)
  drainDev (&iface) (&mut peer) (&mut bufs)

-- Run the timers of the handshake and of the keepalives.
mp def runTimers (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  retry (&iface) (&mut peer) (&mut bufs)
  keepalives (&iface) (&mut peer) (&mut bufs)

-- Wait for the socket, the device or the next timer of `peer`, and read the clock.
attribute [local grind =] Trace.always_append in
mp def wake (iface : &mut Iface) (peer : &Peer) (fds : &mut Arr UInt8 16)
    ensures Trace.Always Quiet events : Unit := do
  let wait := wakeIn (&iface) (&peer.hs) (&peer.timers) peer.conf.keepalive peer.cur.valid
  pollBoth (&iface) (&mut fds) wait
  let _ := readClock (&mut iface.now)

-- Take what is waiting and run the timers.
mp def serve (iface : &Iface) (peer : &mut Peer) (bufs : &mut Bufs) requires peer.Inv
    ensures peer'.Inv ∧ protocol.run peer.mon.phase events = some peer'.mon.phase : Unit := do
  drain (&iface) (&mut peer) (&mut bufs)
  runTimers (&iface) (&mut peer) (&mut bufs)

-- Wait for the socket, the device or the next timer, read the clock, take what is waiting and run
-- the timers.
attribute [local grind =] phaseOf in
mp def wgStep (r : &mut WgRoot) requires r.peer.Inv
    ensures r'.peer.Inv ∧ protocol.run (phaseOf r) events = some (phaseOf r') : Unit := do
  wake (&mut r.iface) (&r.peer) (&mut r.bufs.fds)
  serve (&r.iface) (&mut r.peer) (&mut r.bufs)

-- Start the peer with no session, no handshake and nothing owed, set the interface and the peer
-- up, and send the first initiation.
attribute [local grind =] Peer.Inv Session.Covers Handshake.Waits Mon.phase in
mp def start (iface : &mut Iface) (peer : &mut Peer) (bufs : &mut Bufs) (input : &mut Input)
    ensures peer'.Inv ∧ protocol.run protocol.start events = some peer'.mon.phase : Unit := do
  peer.mon := ⟨false, false, false, 0⟩
  peer.hs.active := false
  peer.cur.valid := false
  peer.prev.valid := false
  peer.timers := ⟨false, false, 0, 0, 0⟩
  if !setup (&mut iface) (&mut peer.conf) (&mut input) then
    return
  peer.hs.startedAt := iface.now
  initiate (&iface) (&mut peer) (&mut bufs)

-- Set the peer up and send the first initiation.
attribute [local grind =] phaseOf in
mp def wgInit (r : &mut WgRoot)
    ensures r'.peer.Inv ∧ protocol.run protocol.start events = some (phaseOf r') : Unit := do
  start (&mut r.iface) (&mut r.peer) (&mut r.bufs) (&mut r.input)

mp program wg units [Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args, Millipede.Lib.Bytes,
  Millipede.Examples.CtA, Millipede.Examples.Poly1305,
  Millipede.Examples.Aead, Millipede.Examples.Blake2s, Millipede.Examples.Hkdf,
  Millipede.Examples.Field25519, Millipede.Examples.X25519, Millipede.Examples.WgNoise,
  Millipede.Examples.WgConfig, Millipede.Examples.WgReplay, Millipede.Examples.WgHandshake,
  Millipede.Examples.WgTransport, Millipede.Examples.WgIo, Millipede.Examples.WgPeer,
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
the compiled program's trace, whatever the network sends: a session starts only after an
initiation and a datagram of a response's type after it, at most once for each initiation, and the
counters of the transport messages of one session strictly increase from 0 and stay below
`rejectAfterMessages`, so no nonce repeats under a session's keys. -/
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
