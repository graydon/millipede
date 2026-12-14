module

public import Millipede.Examples.WgHandshake
public import Millipede.Examples.WgTransport
public import Millipede.Examples.WgIo
public import Millipede.Link.Traces

/-!
# A WireGuard peer over UDP

`wg CONFIG` is the initiator of a WireGuard session with one peer on the loopback address. The
file `CONFIG` holds 98 bytes: the peer's UDP port, big-endian, the initiator's static private key,
the peer's static public key and the pre-shared key. `wg` takes an ephemeral key and its index from
`/dev/urandom` and the time from the clock, sends the handshake's initiation, and waits for the
response. Once a response holds, it sends a small IPv4 packet in each of 20 transport messages,
with the counters 0 to 19, each after the echo of the one before, and checks that each echo is the
packet it sent. It refuses every datagram that is not a response or an echo it expects: a forged
response, a forged echo, and an echo whose counter is not above the last one it accepted. After
the twentieth echo it prints `wg: 20 echoed, N rejected`, where N counts the refusals, and exits
with status 0. It exits with 2 when the configuration cannot be read, with 1 when a system call
fails, and with 3 when an authentic echo is not the packet sent.

`wgInit` reads the configuration and the random bytes, makes the socket and sends the initiation.
Each `wgStep` receives one datagram with the C function `recvFrom` and answers it with at most one
transport message. The handshake and the transport are the functions of
`Examples/WgHandshake.lean` and `Examples/WgTransport.lean`. Cookies, rekeying and timers are not
built, and the peer never resends its initiation.

The root keeps the keys as bytes. A variable has one label, so a root holding a secret key would
make the datagrams and counters secret too, and the step could not branch on them. The
handshake's functions take the keys as secret arguments and release the keys they derive through
`storeKey`, so the label check covers those functions but not the root.

The contracts of `wgInit` and `wgStep` say that the monitor `protocol` of `Examples/WgProto.lean`
runs over the events of each call, whatever the network answers, and `wg_conforms` carries this to
every prefix of the compiled program's trace: the initiation is sent first and once, a transport
message only after a datagram of a response's type has arrived, and the counters of the transport
messages strictly increase, so no nonce repeats under the sending key. The program runs on x86-64
only, because the primitives it calls are compiled for no other target.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys Millipede.Lib.Args Millipede.Examples.X25519

/-! ## Slices of the root's arrays

A slice is taken only of an array variable or of an array behind a reference, so these functions
take the root's arrays by reference and lend their slices onwards.
-/

-- Send the first `len` bytes of `out` on `fd` to `addr`, in one event whose first 16 bytes are
-- those of `out`.
attribute [local grind =] take_take_append in
mp def sendOut (fd : UInt64) (out : &Arr UInt8 256) (len : usize) (addr : &Arr UInt8 16)
    requires 16 ≤ len ∧ len ≤ 256
    ensures ∃ e, events = [e] ∧ e.call.name = .syscall 44 ∧
      e.call.bytesIn.take 16 = out.toList.take 16 : usize := do
  return sysSendTo fd (&out[0...<len]) 0 (&addr[0...<16])

/-- The first byte of a buffer is the head of its bytes. -/
theorem getElem_zero_eq (v : Vector UInt8 256) : v[0] = v.toList.headD 0 := by
  rcases v with ⟨⟨l⟩, h⟩
  cases l with
  | nil => simp at h
  | cons a l => rfl

/-- The head of the bytes of a buffer is its first byte. -/
theorem headD_toList (v : Vector UInt8 256) : v.toList.headD 0 = v[0] := (getElem_zero_eq v).symm

/-- Bytes laid over a buffer whose first byte is 0 begin with the first of them, or with 0 when
there are none. -/
theorem headD_layBytes {l out : List UInt8} (zero : l.headD 0 = 0) (full : l ≠ []) :
    (Core.layBytes l out).headD 0 = out.headD 0 := by
  cases l with
  | nil => exact absurd rfl full
  | cons a l => cases out <;> simp_all [Core.layBytes]

-- Receive a datagram on `fd` into `d` and its sender's address into `src`: its length, or a
-- number above 256 on an error. The first byte of `d` is the datagram's, or 0 when it is empty.
attribute [local grind =] getElem_zero_eq headD_toList headD_layBytes in
mp def receive (fd : UInt64) (d : &mut Arr UInt8 256) (src : &mut Arr UInt8 16)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_recvfrom" ∧
      d'[0] = e.answer.bytesOut.headD 0 : usize := do
  d[0] := 0
  return recvFrom fd (&mut d[0...<256]) (&mut src[0...<16])

-- Seal the packet `pkt` as the transport message `c` into `out`.
mp def sealPacket (key : &Arr UInt8 32) (receiver : UInt64) (c : UInt64) (pkt : &Arr UInt8 48)
    (out : &mut Arr UInt8 256)
    ensures result = 0 ∨ (32 ≤ result ∧ result ≤ 240 ∧ out'.toList.take 16 = header receiver c) :
    usize := do
  return sealData (&key) receiver c (&pkt[0...<48]) (&mut out)

-- Open the transport message of `n` bytes in `d` with the counter `c` and compare it with `pkt`.
mp def openEcho (key : &Arr UInt8 32) (c : UInt64) (d : &Arr UInt8 256) (n : usize)
    (pkt : &Arr UInt8 48) requires n ≤ 256 : UInt64 := do
  return openData (&key) c (&d[0...<n]) (&pkt[0...<48])

-- Consume the response in the first 92 bytes of `d`.
mp def consumeResp (st : &Statics) (priv psk eph ck h : &Arr UInt8 32) (d : &Arr UInt8 256)
    (send : &mut Arr UInt8 32) (recv : &mut Arr UInt8 32) : Bool := do
  return consume (&st) (&priv) (&psk) (&eph) (&ck) (&h) (&d[0...<92]) (&mut send) (&mut recv)

/-! ## The reactor

The contract of each function of the reactor says that the monitor `protocol` runs over the
events of a call from the state `phaseOf` reads in the root before it to the state it reads after
it, and the root's progress stays consistent, `Inv`: the transport is ready only after the
initiation and a response.
-/

/-- The state of the monitor, which the root holds: whether the initiation is sent, whether a
datagram of a response's type has arrived after it, and the number of transport messages sent,
which is the least counter the next may carry. -/
@[expose] public def phaseOf (r : WgRoot) : Phase :=
  ⟨r.prog.initSent, r.prog.responded, r.prog.sent.toNat⟩

/-- The transport is ready only after the initiation and a response. -/
@[expose] public def Inv (r : WgRoot) : Prop :=
  r.prog.ready = true → r.prog.initSent = true ∧ r.prog.responded = true

attribute [local grind =] phaseOf Inv kindOf counterOf receivesResponse

-- Send the next transport message, whose counter is the number sent so far.
mp def sendNext (r : &mut WgRoot) requires r.prog.initSent = true ∧ r.prog.responded = true
    ensures r'.prog.initSent = r.prog.initSent ∧ r'.prog.responded = r.prog.responded ∧
      r'.prog.ready = r.prog.ready ∧ protocol.run (phaseOf r) events = some (phaseOf r') :
    Unit := do
  if r.prog.sent ≥ 0xFFFFFFFF then
    let _ := sysExit 1
    return
  makePacket r.prog.sent (&mut r.pkt)
  let len := sealPacket (&r.keys.send) r.receiver r.prog.sent (&r.pkt) (&mut r.net.out)
  if len == 0 then
    let _ := sysExit 1
    return
  let _ := sendOut r.net.fd (&r.net.out) len (&r.net.addr)
  r.prog.sent := r.prog.sent + 1

-- Take a datagram of `n` bytes while waiting for the response: consume it when it is a response
-- to this initiator whose checks hold, and send the first transport message, and otherwise
-- refuse it.
mp def onResponse (r : &mut WgRoot) (n : usize)
    requires n ≤ 256 ∧ r.prog.ready = false ∧
      (r.prog.initSent = true → r.net.datagram[0] = 2 → r.prog.responded = true)
    ensures Inv r' ∧ protocol.run (phaseOf r) events = some (phaseOf r') : Unit := do
  if !r.prog.initSent || n != 92 || r.net.datagram[0] != 2 ||
      le32At (&r.net.datagram) 8 != r.sender then
    r.prog.rejected := r.prog.rejected +% 1
    return
  if !consumeResp (&r.statics) (&r.keys.priv) (&r.keys.psk) (&r.keys.eph) (&r.keys.ck) (&r.h)
      (&r.net.datagram) (&mut r.keys.send) (&mut r.keys.recv) then
    r.prog.rejected := r.prog.rejected +% 1
    return
  r.receiver := le32At (&r.net.datagram) 4
  r.prog.ready := true
  sendNext (&mut r)

-- Take a datagram of `n` bytes once the transport is ready: accept it when it is an authentic echo
-- with a counter above the last one accepted, and send the next transport message or finish after
-- the last, and otherwise refuse it.
mp def onData (r : &mut WgRoot) (n : usize)
    requires n ≤ 256 ∧ r.prog.ready = true ∧ r.prog.initSent = true ∧ r.prog.responded = true
    ensures Inv r' ∧ protocol.run (phaseOf r) events = some (phaseOf r') : Unit := do
  if n < 32 || r.net.datagram[0] != 4 || le32At (&r.net.datagram) 4 != r.sender then
    r.prog.rejected := r.prog.rejected +% 1
    return
  let c := le64At (&r.net.datagram) 8
  if c < r.prog.recvNext || c ≥ 0xFFFFFFFF then
    r.prog.rejected := r.prog.rejected +% 1
    return
  let verdict := openEcho (&r.keys.recv) c (&r.net.datagram) n (&r.pkt)
  if verdict == 0 then
    r.prog.rejected := r.prog.rejected +% 1
    return
  if verdict != 1 then
    let _ := sysExit 3
    return
  r.prog.recvNext := c + 1
  r.prog.echoed := r.prog.echoed +% 1
  if r.prog.echoed ≥ 20 then
    finish (&r.prog)
    return
  sendNext (&mut r)

-- Answer a datagram of `n` bytes, by the transport once it is ready and as a response before.
mp def answer (r : &mut WgRoot) (n : usize)
    requires n ≤ 256 ∧ Inv r ∧
      (r.prog.initSent = true → r.net.datagram[0] = 2 → r.prog.responded = true)
    ensures Inv r' ∧ protocol.run (phaseOf r) events = some (phaseOf r') : Unit := do
  if r.prog.ready then
    onData (&mut r) n
  else
    onResponse (&mut r) n

-- Note a datagram after the initiation that `response` says is of a response's type.
mp def noteType (prog : &mut Progress) (response : Bool)
    ensures prog'.responded = (prog.responded || (prog.initSent && response)) ∧
      prog'.initSent = prog.initSent ∧ prog'.ready = prog.ready ∧ prog'.sent = prog.sent :
    Unit := do
  if prog.initSent && response then
    prog.responded := true

-- Receive a datagram into `net` and note it in `prog` when it is of a response's type after the
-- initiation, as the monitor notes it: its length, or a number above 256 on an error.
mp def takeDatagram (net : &mut Net) (prog : &mut Progress)
    ensures ∃ e, events = [e] ∧ e.call.name = .cfn "mp_recvfrom" ∧
      prog'.responded = (prog.responded || (prog.initSent && e.answer.bytesOut.headD 0 == 2)) ∧
      prog'.initSent = prog.initSent ∧ prog'.ready = prog.ready ∧ prog'.sent = prog.sent ∧
      (prog'.initSent = true → net'.datagram[0] = 2 → prog'.responded = true) : usize := do
  let n := receive net.fd (&mut net.datagram) (&mut net.src)
  noteType (&mut prog) (net.datagram[0] == 2)
  return n

-- Receive one datagram and answer it.
mp def wgStep (r : &mut WgRoot) requires Inv r
    ensures Inv r' ∧ protocol.run (phaseOf r) events = some (phaseOf r') : Unit := do
  let n := takeDatagram (&mut r.net) (&mut r.prog)
  if n > 256 then
    let _ := sysExit 1
    return
  answer (&mut r) n

-- Start the progress before the initiation.
mp def resetProgress (prog : &mut Progress)
    ensures prog'.initSent = false ∧ prog'.responded = false ∧ prog'.ready = false ∧
      prog'.sent = 0 : Unit := do
  prog.initSent := false
  prog.responded := false
  prog.ready := false
  prog.sent := 0
  prog.recvNext := 0
  prog.echoed := 0
  prog.rejected := 0

-- Read the configuration, the random bytes and the clock, make the socket and write the
-- initiation to `r.net.out`: false, after the exit, when one of them fails.
attribute [local grind =] Quiet Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
mp def setup (r : &mut WgRoot) ensures r'.prog = r.prog ∧ Trace.Always Quiet events : Bool := do
  if !readConfig (&mut r.line) then
    let _ := sysExit 2
    return false
  loadConfig (&mut r.line) (&mut r.net) (&mut r.statics) (&mut r.keys)
  if !readRandom (&mut r.line) (&mut r.keys) (&mut r.sender) then
    let _ := sysExit 1
    return false
  r.net.fd := sysSocket 2 2 0
  if r.net.fd ≥ 0x8000000000000000 then
    let _ := sysExit 1
    return false
  publicKey (&r.keys.priv) (&mut r.statics.pub)
  let mut tsp : Arr UInt8 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let got := clockTime 0 (&mut tsp[0...<16])
  if got != 0 then
    let _ := sysExit 1
    return false
  let mut ts : Arr UInt8 12 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  tai64n (&tsp) (&mut ts)
  if !initiation (&r.statics) (&r.keys.priv) (&r.keys.eph) r.sender (&ts) (&mut r.keys.ck)
      (&mut r.h) (&mut r.net.out) then
    let _ := sysExit 1
    return false
  return true

-- Set the peer up and send the initiation.
mp def wgInit (r : &mut WgRoot)
    ensures Inv r' ∧ protocol.run protocol.start events = some (phaseOf r') : Unit := do
  resetProgress (&mut r.prog)
  if !setup (&mut r) then
    return
  -- the initiation's type, which `initiation` wrote first, stated again for the monitor
  r.net.out[0] := 1
  let _ := sendOut r.net.fd (&r.net.out) 148 (&r.net.addr)
  r.prog.initSent := true

mp program wg units [Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args, Millipede.Lib.Bytes,
  Millipede.Examples.CtA, Millipede.Examples.Poly1305,
  Millipede.Examples.Aead, Millipede.Examples.Blake2s, Millipede.Examples.Hkdf,
  Millipede.Examples.Field25519, Millipede.Examples.X25519, Millipede.Examples.WgNoise,
  Millipede.Examples.WgHandshake, Millipede.Examples.WgTransport, Millipede.Examples.WgIo]
  (root : WgRoot) init wgInit step wgStep
  trace (fun r t => protocol.Conforms phaseOf r t ∧ Inv r) invariant fun _ => True

/-- The program's trace invariant holds: `wgInit` moves the monitor from its start and leaves the
progress consistent, and each step moves it on and keeps the progress consistent. -/
public theorem wg_traceObligations : wg.TraceObligations where
  establishes _ _ _ _ _ _ post := ⟨Trace.Monitor.Conforms.init post.2, post.1⟩
  preserves _ _ _ _ _ inv _ _ post := ⟨inv.1.step post.2, post.1⟩
  enables _ _ inv := inv.2

open Link Sim in
/-- Where the headline theorem holds of the program, its sources meet their obligations and the
contracts of its reactor are those of `wgInit` and `wgStep`, the monitor accepts every prefix of
the compiled program's trace, whatever the network sends: the initiation comes first and once, a
transport message only after a datagram of a response's type, and the counters of the transport
messages strictly increase, so no nonce repeats under the sending key. -/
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
