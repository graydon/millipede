module

public import Millipede.Examples.Kv.KvProto
public import Millipede.Link.Traces

/-!
# A client of the key-value server that conforms to the client's protocol

`kvClient` is a small load generator for the server of `KvServer`. It reads the server's greeting,
then sends eleven requests one at a time over its standard output, reading each response from its
standard input and comparing it with the response it expects: four puts, a get of each key put, a
get of a key never put, a request for statistics and a request to quit. After the last response it
exits, with status 0 when every response was the one expected and 1 otherwise. It reaches the world
through the externs of `KvProto`, so the port that reads the server's events reads its events too.

The client follows the frames in both directions as the server does. A `Frame` counts the bytes
of the frame that passes, from the length its first two bytes give, and `track` moves it by one
byte, so the client knows where a response ends from the bytes it reads and where a request ends
from the bytes it writes, whatever bytes they are. A `Conn` holds the two frames with the
bytes of the request being sent and of the response expected, and `sent` and `receive` move it by
one byte written or read. The client's phase in the protocol is then a function of its root,
`phaseOf`, and `act` says in its contract that the client's projection of the
protocol, `clientProtocol`, moves from the phase before an action to the phase after it. The
automation proves that contract, so the client conforms to its protocol in three lines, as the
server does, and `kvClient_conforms` carries that to the compiled program's traces.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Kv.Client

open Millipede Millipede.Examples.Kv

/-- The count of a frame's bytes as they pass: how many bytes of its length have passed, its first
byte, and the bytes of its body still to pass. This is data with ghost fields, the bounds. -/
public structure Frame where
  /-- how many bytes of the length have passed: 0, 1, or 2 while the body passes -/
  hdr : usize
  /-- the first byte of the length -/
  hi : usize
  /-- the bytes of the body still to pass -/
  left : usize
  /-- the count of the length's bytes -/
  hdrOk : hdr ≤ 2
  /-- a byte -/
  hiOk : hi < 256
  /-- a length of 16 bits -/
  leftOk : left < 65536
  deriving Data

/-- The client's side of the connection: the request it writes and the response it reads. This is
data with ghost fields, the bounds of the positions and of the length. -/
public structure Conn where
  /-- whether the client is writing a request rather than reading a response -/
  sending : Bool
  /-- whether a response differed from the one expected -/
  bad : Bool
  /-- the index of the next request to write -/
  next : UInt8
  /-- the bytes of the request written -/
  out : Frame
  /-- the bytes of the response read -/
  inp : Frame
  /-- the request being written -/
  tx : Arr UInt8 bufLen
  /-- the bytes of `tx` written -/
  txPos : usize
  /-- the response expected -/
  exp : Arr UInt8 bufLen
  /-- the length of the response expected -/
  expLen : usize
  /-- the bytes of the response read -/
  rxPos : usize
  /-- the value of the response expected -/
  val : Arr UInt8 valMax
  /-- the position in `tx` is in it -/
  txPosOk : txPos ≤ bufLen
  /-- the position in `exp` is in it -/
  rxPosOk : rxPos ≤ bufLen
  /-- the response expected fits `exp` -/
  expLenOk : expLen ≤ bufLen
  deriving Data

/-- The root of the client. This is data. -/
public structure Client where
  /-- whether the client has exited -/
  closed : Bool
  /-- the connection -/
  conn : Conn
  deriving Data

/-- The number of requests the client sends. -/
public abbrev requests : UInt8 := 11

/-- The phase of the protocol while the client writes a request through `f`. -/
@[expose] public def Frame.sendPhase (f : Frame) : Phase :=
  if f.hdr = 0 then .idle else if f.hdr = 1 then .lenHi f.hi else .body f.left

/-- The phase of the protocol while the client reads a response through `f`. -/
@[expose] public def Frame.recvPhase (f : Frame) : Phase :=
  if f.hdr = 0 then .owed else if f.hdr = 1 then .outHi f.hi else .outBody f.left

/-- Where the connection is in the protocol. -/
@[expose] public def Conn.phase (c : Conn) : Phase :=
  if c.sending then c.out.sendPhase else c.inp.recvPhase

/-- Where the client is in the protocol, read from the root. -/
@[expose] public def phaseOf (r : Client) : Phase := if r.closed then .closed else r.conn.phase

/-- The counts of a frame are well formed: a frame whose body passes has a byte of it left. -/
@[expose] public def Frame.Wf (f : Frame) : Prop := f.hdr = 2 → 1 ≤ f.left

/-- The connection is well formed: both counts are. -/
@[expose] public def Conn.Wf (c : Conn) : Prop := c.out.Wf ∧ c.inp.Wf

/-- The root is well formed: its connection is. -/
@[expose] public def Client.Wf (r : Client) : Prop := r.conn.Wf

-- move the count by the byte `c` of the frame, and say whether it is the frame's last
attribute [local grind =] Frame.Wf in
mp def track (f : &mut Frame) (c : UInt8) requires f.Wf
    ensures f'.Wf ∧ (result = true → f'.hdr = 0) ∧
      (f.hdr = 0 → result = false ∧ f'.hdr = 1 ∧ f'.hi = c) ∧
      (f.hdr = 1 → (f.hi * 256 + c = 0 → result = true) ∧
        (f.hi * 256 + c ≠ 0 → result = false ∧ f'.hdr = 2 ∧ f'.left = f.hi * 256 + c)) ∧
      (f.hdr = 2 → (f.left ≤ 1 → result = true) ∧
        (1 < f.left → result = false ∧ f'.hdr = 2 ∧ f'.left = f.left - 1)) : Bool := do
  let b := c.toUsize
  if f.hdr == 0 then
    f.hi := b
    f.hdr := 1
    return false
  if f.hdr == 1 then
    let len := f.hi * 256 + b
    if len == 0 then
      f.hdr := 0
      return true
    f.left := len
    f.hdr := 2
    return false
  f.left := f.left - 1
  if f.left == 0 then
    f.hdr := 0
    return true
  return false

/-- The requests before this index are puts, of the keys `A`, `B`, `C` and `D`. -/
public abbrev puts : UInt8 := 4

/-- The index of the get of a key never put, after a get of each key put. -/
public abbrev getMissing : UInt8 := 8

/-- The index of the request for statistics, which the request to quit follows. -/
public abbrev getStats : UInt8 := 9

-- write request `k` into `tx`: four puts of a key of one byte and a value of two, a get of each, a
-- get of a key never put, a request for statistics and a request to quit. The bytes are the frame's
-- length, the opcode, the identifier `k`, the lengths of the key and the value, the key and the
-- value. A writer would state this as an encoding, but the automation did not prove the run of
-- `putU16` calls that wrote the header, so the bytes are placed by index.
mp def request (tx : &mut Arr UInt8 bufLen) (k : UInt8) : Unit := do
  tx[0] := 0
  tx[3] := 0
  tx[4] := 0
  tx[5] := 0
  tx[6] := k
  tx[7] := 0
  tx[9] := 0
  if k < puts then
    tx[1] := 12
    tx[2] := opPut
    tx[8] := 1
    tx[10] := 2
    tx[11] := 'A' +% k
    tx[12] := '0' +% k
    tx[13] := 'a' +% k
    return
  if k < getStats then
    tx[1] := 10
    tx[2] := opGet
    tx[8] := 1
    tx[10] := 0
    tx[11] := if k < getMissing then 'A' +% (k -% puts) else 'Z'
    return
  tx[1] := 9
  tx[2] := if k == getStats then opStats else opQuit
  tx[8] := 0
  tx[10] := 0

-- write the response expected to request `k` into `exp`, with `val` as scratch, and give its
-- length: an empty success to a put, the value put to a get, a miss, the statistics of ten
-- requests served and four keys held, and an empty success to the request to quit
mp def expect (exp : &mut Arr UInt8 bufLen) (val : &mut Arr UInt8 valMax) (k : UInt8)
    ensures result ≤ bufLen : usize := do
  let id := k.toUInt64
  if k < puts then
    let n := respond (&mut exp) statusOk id (&val) 0
    return n
  if k < getMissing then
    val[0] := '0' +% (k -% puts)
    val[1] := 'a' +% (k -% puts)
    let n := respond (&mut exp) statusOk id (&val) 2
    return n
  if k == getMissing then
    let n := respond (&mut exp) statusMissing id (&val) 0
    return n
  if k == getStats then
    -- two big-endian words of eight bytes: ten requests served and four keys held
    let stats : Arr UInt8 valMax := .replicate 7 0 ++ #v[10] ++ .replicate 7 0 ++ #v[4] ++
      .replicate _ 0
    let n := respond (&mut exp) statusOk id (&stats) 16
    return n
  let n := respond (&mut exp) statusOk id (&val) 0
  return n

-- read the byte `b` of a response: move the count, compare the byte with the one expected, and
-- after the response's last byte start the next request
attribute [local grind =] Conn.phase Frame.sendPhase Frame.recvPhase Phase.write Conn.Wf Frame.Wf in
mp def receive (c : &mut Conn) (b : UInt8) requires c.Wf ∧ c.sending = false
    ensures c'.Wf ∧ c.phase.write b = some c'.phase : Unit := do
  let last := track (&mut c.inp) b
  let want := if c.rxPos < bufLen then c.exp[c.rxPos] else 0
  c.bad := c.bad || c.rxPos == bufLen || b != want
  c.rxPos := if c.rxPos < bufLen then c.rxPos + 1 else bufLen
  if !last then return
  c.bad := c.bad || c.rxPos != c.expLen
  request (&mut c.tx) c.next
  c.txPos := 0
  c.out.hdr := 0
  c.sending := true

-- account for the byte `b` of the request written: move the count and the position, and after the
-- request's last byte start reading its response
attribute [local grind =] Conn.phase Frame.sendPhase Frame.recvPhase Phase.read Conn.Wf Frame.Wf in
mp def sent (c : &mut Conn) (b : UInt8) requires c.Wf ∧ c.sending = true
    ensures c'.Wf ∧ c.phase.read b = some c'.phase : Unit := do
  let last := track (&mut c.out) b
  c.txPos := if c.txPos < bufLen then c.txPos + 1 else bufLen
  if !last then return
  c.expLen := expect (&mut c.exp) (&mut c.val) c.next
  c.next := c.next +% 1
  c.rxPos := 0
  c.inp.hdr := 0
  c.sending := false

-- perform one action: exit after a close; exit once every request is answered; write the next
-- byte of a request; or read the next byte of a response, where the end of input closes the client
attribute [local grind =] phaseOf Conn.phase Frame.sendPhase Frame.recvPhase Phase.read Phase.write
  Phase.exits Client.Wf Conn.Wf Frame.Wf in
mp def act (r : &mut Client) (io : &Cap "stdio") (proc : &Cap "proc") effects [stdio, proc]
    events [stdio ≤ 2, proc ≤ 2] requires r.Wf
    ensures r'.Wf ∧ (Trace.Always readByte.Assumption events →
      clientProtocol.run (phaseOf r) events = some (phaseOf r')) : Unit := do
  if r.closed then
    let _ := exit (if r.conn.bad then 1 else 0)
    return
  if r.conn.sending then
    if r.conn.out.hdr == 0 && r.conn.next >= requests then
      let _ := exit (if r.conn.bad then 1 else 0)
      r.closed := true
      return
    let b := if r.conn.txPos < bufLen then r.conn.tx[r.conn.txPos] else 0
    let _ := putByte b
    sent (&mut r.conn) b
    return
  let c := readByte stdinFd
  if c ≥ endOfInput then
    r.conn.bad := true
    r.closed := true
    return
  receive (&mut r.conn) c.toUInt8

-- expect the greeting, a response of identifier 0 whose value is `kv1`, from its first byte
mp def greet (c : &mut Conn) ensures c'.out = c.out ∧ c'.inp = c.inp ∧ c'.sending = c.sending :
    Unit := do
  c.val[0] := 'k'
  c.val[1] := 'v'
  c.val[2] := '1'
  let _ := respond (&mut c.exp) statusOk 0 (&c.val) 3
  c.expLen := 12
  c.rxPos := 0

-- empty the connection and expect the greeting
attribute [local grind =] Conn.phase Frame.recvPhase Conn.Wf Frame.Wf in
mp def setup (c : &mut Conn) ensures c'.Wf ∧ c'.sending = false ∧ c'.phase = .owed : Unit := do
  greet (&mut c)
  c.bad := false
  c.sending := false
  c.next := 0
  c.inp.hdr := 0
  c.out.hdr := 0
  c.txPos := 0

-- set the client up and read the first byte of the greeting
attribute [local grind =] phaseOf Phase.write Client.Wf Conn.Wf in
public mp def clientInit (r : &mut Client) (io : &Cap "stdio") effects [stdio] events [stdio ≤ 1]
    ensures r'.Wf ∧ (Trace.Always readByte.Assumption events →
      clientProtocol.run .owed events = some (phaseOf r')) : Unit := do
  r.closed := false
  setup (&mut r.conn)
  let c := readByte stdinFd
  if c ≥ endOfInput then
    r.conn.bad := true
    r.closed := true
    return
  receive (&mut r.conn) c.toUInt8

-- perform one action
public mp def clientStep (r : &mut Client) (io : &Cap "stdio") (proc : &Cap "proc")
    effects [stdio, proc] events [stdio ≤ 2, proc ≤ 2] requires r.Wf
    ensures r'.Wf ∧ (Trace.Always readByte.Assumption events →
      clientProtocol.run (phaseOf r) events = some (phaseOf r')) : Unit := do
  act (&mut r) (&io) (&proc)

mp program kvClient units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Examples.Features.WireA,
  Millipede.Examples.Kv.KvProto]
  (root : Client) init clientInit step clientStep
  trace (fun r t => clientProtocol.Conforms phaseOf r t ∧ r.Wf) invariant fun _ => True

/-- The program assumes of the world at least the contract of `readByte`. -/
theorem assumed_reads {t : List Event} (assumed : Trace.Always kvClient.Assumed t) :
    Trace.Always readByte.Assumption t :=
  assumed.mono fun _ h => by simpa [kvClient.Assumed] using h

/-- The program's trace invariant holds: `clientInit` leaves the monitor at its start, where the
greeting is owed, and each step moves the monitor on and keeps the root well formed. -/
public theorem kvClient_traceObligations : kvClient.TraceObligations where
  establishes _ _ _ _ _ assumed post :=
    ⟨Trace.Monitor.Conforms.init (post.2 (assumed_reads assumed)), post.1⟩
  preserves _ _ _ _ _ inv _ assumed post :=
    ⟨inv.1.step (post.2 (assumed_reads assumed)), post.1⟩
  enables _ _ inv := inv.2

open Link Sim in
/-- Where the headline theorem holds of the program, its sources meet their obligations, the
contracts of its reactor are those of `clientInit` and `clientStep`, and the oracle meets the
contract of `readByte`, the client's protocol accepts every prefix of the compiled program's
trace. -/
public theorem kvClient_conforms {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) kvClient)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning kvClient specs)
    (contracts : specs.contracts kvClient.init = clientInit.coreSpec.contract ∧
      specs.contracts kvClient.step = clientStep.coreSpec.contract)
    (meets : OracleMeets oracle kvClient.Assumed)
    (starts : Reactor.start toolchain.width kvClient = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → clientProtocol.Accepts trace :=
  holds.prefixTraces_of_invariant obligations
    (TraceObligations.ofReactor kvClient_traceObligations
      ⟨clientProtocol.accepts_prefixClosed, ⟨clientProtocol.start, rfl⟩, fun _ _ h => h.1.accepts⟩
      contracts)
    meets starts

end Millipede.Examples.Kv.Client

mp unit
